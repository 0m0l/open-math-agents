import OMAReductions.R_ComplexityTheory_P_ne_NP_R6_H2_R1
import Mathlib

/-!
# Concrete Karp-Lipton Theorem (`NP ⊆ P/poly -> Pi2^p ⊆ Sigma2^p`)

Step `ComplexityTheory.P_ne_NP.R6.H2.R1.H1`. Credit: @seionwon.
-/

open ComplexityTheory Computability Turing StateTransition

namespace OMA.KarpLipton

/- ## Section 1: Pure Combinatorial & Encoding Helpers -/

abbrev Circuit := List ((Bool → Bool → Bool) × ℕ × ℕ) × ℕ

def circuitValid (n : ℕ) (c : Circuit) : Prop :=
  c.2 < n + c.1.length ∧ ∀ i (hi : i < c.1.length),
    let g := c.1[i]
    g.2.1 < n + i ∧ g.2.2 < n + i

def circuitRun (c : Circuit) (x : List Bool) : Bool :=
  let wires := c.1.foldl (fun (w : List Bool) g =>
    w ++ [g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)]) x
  wires[c.2]?.getD false

def evalGateTable (t00 t01 t10 t11 a b : Bool) : Bool :=
  match a, b with
  | false, false => t00
  | false, true => t01
  | true, false => t10
  | true, true => t11

lemma evalGateTable_of_op (op : Bool → Bool → Bool) (a b : Bool) :
    evalGateTable (op false false) (op false true) (op true false) (op true true) a b = op a b := by
  cases a <;> cases b <;> rfl

/-- Extract the unary index (count of leading `true`s before the first `false` or end) and remainder. -/
def takeUnary : List Bool → ℕ × List Bool
  | [] => (0, [])
  | false :: rest => (0, rest)
  | true :: rest =>
    let p := takeUnary rest
    (p.1 + 1, p.2)

lemma takeUnary_replicate_true_false (n : ℕ) (rest : List Bool) :
    takeUnary (List.replicate n true ++ false :: rest) = (n, rest) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, takeUnary, ih]

lemma takeUnary_snd_length_le (l : List Bool) : (takeUnary l).2.length ≤ l.length := by
  induction l with
  | nil => simp [takeUnary]
  | cons b t ih =>
    cases b with
    | false => simp [takeUnary]
    | true =>
      simp only [takeUnary, List.length_cons]
      omega

/-- Unary encoding of a circuit: gates first (each tagged `true`), then `false` and output wire. -/
def encodeGate (g : (Bool → Bool → Bool) × ℕ × ℕ) : List Bool :=
  [true, g.1 false false, g.1 false true, g.1 true false, g.1 true true] ++
    List.replicate g.2.1 true ++ [false] ++ List.replicate g.2.2 true ++ [false]

def encodeCircuit (c : Circuit) : List Bool :=
  (c.1.map encodeGate).flatten ++ [false] ++ List.replicate c.2 true ++ [false]

/-- Total evaluator for an encoded circuit bitstring on an initial wire list. -/
def evalEncodedCircuitAux : List Bool → List Bool → Bool
  | [], wires => wires[0]?.getD false
  | false :: rest, wires =>
    let p := takeUnary rest
    wires[p.1]?.getD false
  | true :: rest, wires =>
    let t00 := rest[0]?.getD false
    let t01 := rest[1]?.getD false
    let t10 := rest[2]?.getD false
    let t11 := rest[3]?.getD false
    let r1 := rest.drop 4
    let p1 := takeUnary r1
    let p2 := takeUnary p1.2
    let a := wires[p1.1]?.getD false
    let b := wires[p2.1]?.getD false
    let outBit := evalGateTable t00 t01 t10 t11 a b
    evalEncodedCircuitAux p2.2 (wires ++ [outBit])
termination_by w _ => w.length
decreasing_by
  have h2 := takeUnary_snd_length_le (takeUnary (rest.drop 4)).2
  have h1 := takeUnary_snd_length_le (rest.drop 4)
  have hr : (rest.drop 4).length = rest.length - 4 := List.length_drop
  simp only [List.length_cons]
  omega

def evalEncodedCircuit (w : List Bool) (inp : List Bool) : Bool :=
  evalEncodedCircuitAux w inp

lemma evalEncodedCircuitAux_gates (gs : List ((Bool → Bool → Bool) × ℕ × ℕ))
    (tail : List Bool) (wires : List Bool) :
    evalEncodedCircuitAux ((gs.map encodeGate).flatten ++ tail) wires =
      evalEncodedCircuitAux tail
        (gs.foldl (fun (w : List Bool) g =>
          w ++ [g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)]) wires) := by
  induction gs generalizing wires with
  | nil => simp
  | cons g gs ih =>
    simp only [List.map_cons, List.flatten_cons, List.append_assoc, encodeGate, List.cons_append,
      List.nil_append, List.foldl_cons]
    rw [evalEncodedCircuitAux]
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      List.drop_succ_cons, List.drop_zero]
    have h1 : takeUnary (List.replicate g.2.1 true ++ false ::
        (List.replicate g.2.2 true ++ false :: ((gs.map encodeGate).flatten ++ tail))) =
        (g.2.1, List.replicate g.2.2 true ++ false :: ((gs.map encodeGate).flatten ++ tail)) :=
      takeUnary_replicate_true_false g.2.1 _
    rw [h1]
    have h2 : takeUnary (List.replicate g.2.2 true ++ false ::
        ((gs.map encodeGate).flatten ++ tail)) =
        (g.2.2, (gs.map encodeGate).flatten ++ tail) :=
      takeUnary_replicate_true_false g.2.2 _
    rw [h2, evalGateTable_of_op]
    exact ih _

theorem evalEncodedCircuit_encodeCircuit (c : Circuit) (x : List Bool) :
    evalEncodedCircuit (encodeCircuit c) x = circuitRun c x := by
  unfold evalEncodedCircuit encodeCircuit circuitRun
  rw [List.append_assoc, List.append_assoc, evalEncodedCircuitAux_gates]
  simp only [List.cons_append, List.nil_append]
  rw [evalEncodedCircuitAux]
  simp only [takeUnary_replicate_true_false]

lemma length_encodeGates_le (B : ℕ) :
    ∀ (gs : List ((Bool → Bool → Bool) × ℕ × ℕ)),
      (∀ g ∈ gs, g.2.1 < B ∧ g.2.2 < B) →
      ((gs.map encodeGate).flatten).length ≤ gs.length * (7 + 2 * B)
  | [], _ => by simp
  | g :: gs, h => by
    have hg := h g List.mem_cons_self
    have hgs := length_encodeGates_le B gs (fun x hx => h x (List.mem_cons_of_mem g hx))
    have hlen_g : (encodeGate g).length ≤ 7 + 2 * B := by
      unfold encodeGate
      simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate]
      omega
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons, add_mul,
      one_mul]
    omega

lemma length_encodeCircuit_le (n : ℕ) (c : Circuit) (hv : circuitValid n c) :
    (encodeCircuit c).length ≤ c.1.length * (7 + 2 * (n + c.1.length)) + (2 + n + c.1.length) := by
  unfold encodeCircuit
  have hflat : ((c.1.map encodeGate).flatten).length ≤
      c.1.length * (7 + 2 * (n + c.1.length)) := by
    apply length_encodeGates_le (n + c.1.length) c.1
    intro g hg
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hg
    have hvi := hv.2 i hi
    omega
  have hout := hv.1
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate]
  omega

/- ## Section 2: BitstringEncoding & Fixed-Length Packing Helpers -/

lemma bitEncode_bool (b : Bool) : BitstringEncoding.bitEncode b = [b] := rfl

lemma bitEncode_list_nil : BitstringEncoding.bitEncode ([] : List Bool) = [] := rfl

lemma bitEncode_list_cons (b : Bool) (l : List Bool) :
    BitstringEncoding.bitEncode (b :: l) = true :: b :: false :: BitstringEncoding.bitEncode l := rfl

lemma length_bitEncode_list (l : List Bool) :
    (BitstringEncoding.bitEncode l).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons b t ih =>
    rw [bitEncode_list_cons]
    simp only [List.length_cons, ih]
    omega

lemma delimit_bitEncode_list_nil :
    BitstringEncoding.delimit (BitstringEncoding.bitEncode ([] : List Bool)) = [false] := rfl

lemma delimit_bitEncode_list_cons (b : Bool) (l : List Bool) :
    BitstringEncoding.delimit (BitstringEncoding.bitEncode (b :: l)) =
      true :: true :: true :: b :: true :: false ::
        BitstringEncoding.delimit (BitstringEncoding.bitEncode l) := rfl

lemma bitEncode_prod {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (a : α) (b : β) :
    BitstringEncoding.bitEncode (a, b) =
      BitstringEncoding.delimit (BitstringEncoding.bitEncode a) ++ BitstringEncoding.bitEncode b := rfl

lemma length_bitEncode_pair (a b : List Bool) :
    (BitstringEncoding.bitEncode (a, b)).length = 6 * a.length + 3 * b.length + 1 := by
  rw [bitEncode_prod, List.length_append, BitstringEncoding.length_delimit,
    length_bitEncode_list, length_bitEncode_list]
  omega

lemma length_bitEncode_triple (a b c : List Bool) :
    (BitstringEncoding.bitEncode (a, b, c)).length =
      6 * a.length + 6 * b.length + 3 * c.length + 2 := by
  rw [bitEncode_prod, bitEncode_prod, List.length_append, List.length_append,
    BitstringEncoding.length_delimit, BitstringEncoding.length_delimit,
    length_bitEncode_list, length_bitEncode_list, length_bitEncode_list]
  omega

def decodeTriple (s : List Bool) : Option (List Bool × List Bool × List Bool) :=
  match BitstringEncoding.undelimit s with
  | none => none
  | some (x, r1) =>
    match BitstringEncoding.undelimit r1 with
    | none => none
    | some (y, r2) =>
      match BitstringEncoding.undelimit r2 with
      | none => none
      | some (pref, _) => some (x, y, pref)

lemma undelimit_length_le :
    ∀ (s blk rest : List Bool),
      BitstringEncoding.undelimit s = some (blk, rest) →
      2 * blk.length + 1 + rest.length = s.length
  | [], _, _, h => by simp [BitstringEncoding.undelimit] at h
  | false :: t1, blk, rest, h => by
    simp only [BitstringEncoding.undelimit, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simp; omega
  | [true], _, _, h => by simp [BitstringEncoding.undelimit] at h
  | true :: b2 :: t2, blk, rest, h => by
    simp only [BitstringEncoding.undelimit, Option.map_eq_some_iff] at h
    rcases h with ⟨⟨blk', rest'⟩, h', heq⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    have hlen := undelimit_length_le t2 blk' rest' h'
    simp only [List.length_cons] at hlen ⊢
    omega

lemma decodeTriple_length_x_le {s x y pref : List Bool}
    (h : decodeTriple s = some (x, y, pref)) : x.length ≤ s.length := by
  unfold decodeTriple at h
  cases h1 : BitstringEncoding.undelimit s with
  | none => simp [h1] at h
  | some p1 =>
    rcases p1 with ⟨x1, r1⟩
    rw [h1] at h
    dsimp only at h
    cases h2 : BitstringEncoding.undelimit r1 with
    | none => simp [h2] at h
    | some p2 =>
      rcases p2 with ⟨y1, r2⟩
      rw [h2] at h
      dsimp only at h
      cases h3 : BitstringEncoding.undelimit r2 with
      | none => simp [h3] at h
      | some p3 =>
        rcases p3 with ⟨pref1, rest1⟩
        rw [h3] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, _, _⟩
        have hlen := undelimit_length_le s x1 r1 h1
        omega

def packLen (p q : Polynomial ℕ) (m : ℕ) : ℕ :=
  2 * m + 2 * p.eval m + 2 * q.eval m + 3

def packTriple (p q : Polynomial ℕ) (x y pref : List Bool) : List Bool :=
  BitstringEncoding.delimit x ++ BitstringEncoding.delimit y ++ BitstringEncoding.delimit pref ++
    List.replicate (2 * (p.eval x.length - y.length) + 2 * (q.eval x.length - pref.length)) false

lemma decodeTriple_packTriple (p q : Polynomial ℕ) (x y pref : List Bool) :
    decodeTriple (packTriple p q x y pref) = some (x, y, pref) := by
  simp [decodeTriple, packTriple, List.append_assoc, BitstringEncoding.undelimit_delimit]

lemma length_packTriple (p q : Polynomial ℕ) (x y pref : List Bool)
    (hy : y.length ≤ p.eval x.length) (hpref : pref.length ≤ q.eval x.length) :
    (packTriple p q x y pref).length = packLen p q x.length := by
  unfold packTriple packLen
  simp only [List.length_append, BitstringEncoding.length_delimit, List.length_replicate]
  omega

lemma packLen_pos (p q : Polynomial ℕ) (m : ℕ) : 0 < packLen p q m := by
  unfold packLen; omega

lemma poly_eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : p.eval a ≤ p.eval b := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  apply Finset.sum_le_sum
  intro i _
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

/- ## Section 3: Generic EvalsToInTime & HostTM Embedding Framework -/

def evalsToInTime_step {α : Type*} {f : α → Option α} {a b : α} (h : f a = some b) :
    EvalsToInTime f a (some b) 1 :=
  ⟨⟨1, by simpa [flip] using h⟩, le_rfl⟩

def evalsToInTime_mono {α : Type*} {f : α → Option α} {a : α} {b : Option α} {m₁ m₂ : ℕ}
    (h : EvalsToInTime f a b m₁) (hle : m₁ ≤ m₂) :
    EvalsToInTime f a b m₂ :=
  ⟨h.toEvalsTo, h.steps_le_m.trans hle⟩

def evalsToInTime_trans_le {α : Type*} {f : α → Option α} {a b : α} {c : Option α}
    {m₁ m₂ m : ℕ} (h₁ : EvalsToInTime f a (some b) m₁) (h₂ : EvalsToInTime f b c m₂)
    (hle : m₁ + m₂ ≤ m) :
    EvalsToInTime f a c m :=
  evalsToInTime_mono (EvalsToInTime.trans f m₁ m₂ a b c h₁ h₂) (by omega)

/-- Reducible alphabet family for host stacks (`Bool`) and embedded subroutine stacks (`tm.Γ`). -/
abbrev hostΓ (K_h : Type) (tm : FinTM2) : K_h ⊕ tm.K → Type
  | Sum.inl _ => Bool
  | Sum.inr k => tm.Γ k

/-- Combine host stacks and subroutine stacks into a single stack assignment on `K_h ⊕ tm.K`. -/
def combineStk {K_h : Type} {tm : FinTM2}
    (Sh : K_h → List Bool) (Ss : ∀ k : tm.K, List (tm.Γ k)) :
    ∀ k : K_h ⊕ tm.K, List (hostΓ K_h tm k)
  | Sum.inl k => Sh k
  | Sum.inr k => Ss k

@[simp] lemma combineStk_inl {K_h : Type} {tm : FinTM2}
    (Sh : K_h → List Bool) (Ss : ∀ k : tm.K, List (tm.Γ k)) (k : K_h) :
    combineStk Sh Ss (Sum.inl k) = Sh k := rfl

@[simp] lemma combineStk_inr {K_h : Type} {tm : FinTM2}
    (Sh : K_h → List Bool) (Ss : ∀ k : tm.K, List (tm.Γ k)) (k : tm.K) :
    combineStk Sh Ss (Sum.inr k) = Ss k := rfl

lemma update_combineStk_inr {K_h : Type} [DecidableEq K_h] {tm : FinTM2}
    (Sh : K_h → List Bool) (Ss : ∀ k : tm.K, List (tm.Γ k)) (k : tm.K) (v : List (tm.Γ k)) :
    Function.update (combineStk Sh Ss) (Sum.inr k) v =
      combineStk Sh (Function.update Ss k v) := by
  funext x
  cases x with
  | inl a => simp [Function.update, combineStk]
  | inr b =>
    by_cases h : b = k
    · subst h; simp [Function.update, combineStk]
    · simp [Function.update, combineStk, h]

lemma update_combineStk_inl {K_h : Type} [DecidableEq K_h] {tm : FinTM2}
    (Sh : K_h → List Bool) (Ss : ∀ k : tm.K, List (tm.Γ k)) (k : K_h) (v : List Bool) :
    Function.update (combineStk Sh Ss) (Sum.inl k) v =
      combineStk (Function.update Sh k v) Ss := by
  funext x
  cases x with
  | inl a =>
    by_cases h : a = k
    · subst h; simp [Function.update, combineStk]
    · simp [Function.update, combineStk, h]
  | inr b => simp [Function.update, combineStk]

/-- Lift a subroutine `TM2.Stmt` into a host machine, redirecting `halt` to `Sum.inl (retOf vh)`. -/
def liftSubStmt {K_h Λ_h σ_h : Type} {tm : FinTM2} (retOf : σ_h → Λ_h) :
    TM2.Stmt tm.Γ tm.Λ tm.σ →
    TM2.Stmt (hostΓ K_h tm) (Λ_h ⊕ tm.Λ) (σ_h × tm.σ)
  | .push k f q => .push (Sum.inr k) (fun s => f s.2) (liftSubStmt retOf q)
  | .peek k f q => .peek (Sum.inr k) (fun s o => (s.1, f s.2 o)) (liftSubStmt retOf q)
  | .pop k f q => .pop (Sum.inr k) (fun s o => (s.1, f s.2 o)) (liftSubStmt retOf q)
  | .load f q => .load (fun s => (s.1, f s.2)) (liftSubStmt retOf q)
  | .branch f q₁ q₂ => .branch (fun s => f s.2) (liftSubStmt retOf q₁) (liftSubStmt retOf q₂)
  | .goto f => .goto (fun s => Sum.inr (f s.2))
  | .halt => .goto (fun s => Sum.inl (retOf s.1))

def embedCfg {K_h Λ_h σ_h : Type} {tm : FinTM2} (retOf : σ_h → Λ_h)
    (vh : σ_h) (Sh : K_h → List Bool) (c : tm.Cfg) :
    TM2.Cfg (hostΓ K_h tm) (Λ_h ⊕ tm.Λ) (σ_h × tm.σ) :=
  { l := match c.l with
         | some l => some (Sum.inr l)
         | none => some (Sum.inl (retOf vh))
    var := (vh, c.var)
    stk := combineStk Sh c.stk }

lemma stepAux_liftSubStmt {K_h Λ_h σ_h : Type} [DecidableEq K_h] {tm : FinTM2}
    (retOf : σ_h → Λ_h) (q : TM2.Stmt tm.Γ tm.Λ tm.σ)
    (vh : σ_h) (vs : tm.σ) (Sh : K_h → List Bool) (Ss : ∀ k : tm.K, List (tm.Γ k)) :
    TM2.stepAux (liftSubStmt (K_h := K_h) retOf q) (vh, vs) (combineStk Sh Ss) =
      embedCfg retOf vh Sh (TM2.stepAux q vs Ss) := by
  induction q generalizing vs Ss with
  | push k f q ih =>
    simp only [liftSubStmt, TM2.stepAux, combineStk_inr]
    rw [update_combineStk_inr]
    exact ih vs _
  | peek k f q ih =>
    simp only [liftSubStmt, TM2.stepAux, combineStk_inr]
    exact ih _ Ss
  | pop k f q ih =>
    simp only [liftSubStmt, TM2.stepAux, combineStk_inr]
    rw [update_combineStk_inr]
    exact ih _ _
  | load f q ih =>
    simp only [liftSubStmt, TM2.stepAux]
    exact ih _ Ss
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [liftSubStmt, TM2.stepAux]
    cases f vs with
    | false => exact ih₂ vs Ss
    | true => exact ih₁ vs Ss
  | goto f =>
    simp [liftSubStmt, TM2.stepAux, embedCfg]
  | halt =>
    simp [liftSubStmt, TM2.stepAux, embedCfg]

/-- Build a host `FinTM2` that embeds `tm` as a callable subroutine. -/
def mkHostTM {K_h Λ_h σ_h : Type} [DecidableEq K_h] [Fintype K_h] [Fintype Λ_h] [Fintype σ_h]
    (tm : FinTM2) (k₀ k₁ : K_h) (main : Λ_h) (initS : σ_h) (retOf : σ_h → Λ_h)
    (prog : Λ_h → TM2.Stmt (hostΓ K_h tm) (Λ_h ⊕ tm.Λ) (σ_h × tm.σ)) :
    FinTM2 where
  K := K_h ⊕ tm.K
  kDecidableEq := inferInstance
  kFin := @instFintypeSum K_h tm.K _ tm.kFin
  k₀ := Sum.inl k₀
  k₁ := Sum.inl k₁
  Γ := hostΓ K_h tm
  Λ := Λ_h ⊕ tm.Λ
  main := Sum.inl main
  ΛFin := @instFintypeSum Λ_h tm.Λ _ tm.ΛFin
  σ := σ_h × tm.σ
  initialState := (initS, tm.initialState)
  σFin := @instFintypeProd σ_h tm.σ _ tm.σFin
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := fun
    | Sum.inl l => prog l
    | Sum.inr l => liftSubStmt retOf (tm.m l)

/-- Subroutine simulation: if `tm` runs from `c` to a halted `cEnd` in `steps`, then `mkHostTM`
runs from `embedCfg ... c` to the return label `retOf vh` in the exact same number of steps,
leaving all host stacks `Sh` and host state `vh` completely untouched. -/
lemma hostTM_run_sub_aux {K_h Λ_h σ_h : Type} [DecidableEq K_h] [Fintype K_h]
    [Fintype Λ_h] [Fintype σ_h]
    (tm : FinTM2) (k₀ k₁ : K_h) (main : Λ_h) (initS : σ_h) (retOf : σ_h → Λ_h)
    (prog : Λ_h → TM2.Stmt (hostΓ K_h tm) (Λ_h ⊕ tm.Λ) (σ_h × tm.σ))
    (vh : σ_h) (Sh : K_h → List Bool) :
    ∀ (steps : ℕ) (c cEnd : tm.Cfg),
      c.l.isSome = true → cEnd.l = none →
      (flip bind tm.step)^[steps] (some c) = some cEnd →
      (flip bind (mkHostTM tm k₀ k₁ main initS retOf prog).step)^[steps]
        (some (embedCfg retOf vh Sh c)) =
        some (embedCfg retOf vh Sh cEnd) := by
  intro steps
  induction steps with
  | zero =>
    intro c cEnd hsome hnone hev
    simp only [Function.iterate_zero, id_eq, Option.some.injEq] at hev
    rw [hev, hnone] at hsome
    simp at hsome
  | succ k ih =>
    intro c cEnd hsome hnone hev
    rw [Function.iterate_succ_apply] at hev ⊢
    cases hcl : c.l with
    | none => rw [hcl] at hsome; simp at hsome
    | some l =>
      have hstep_sub : (flip bind tm.step) (some c) = some (TM2.stepAux (tm.m l) c.var c.stk) := by
        cases c; simp [flip, FinTM2.step] at hcl ⊢; subst hcl; rfl
      have hstep_host : (flip bind (mkHostTM tm k₀ k₁ main initS retOf prog).step)
          (some (embedCfg retOf vh Sh c)) =
          some (embedCfg retOf vh Sh (TM2.stepAux (tm.m l) c.var c.stk)) := by
        cases c with
        | mk cl cv cs =>
          dsimp only at hcl
          subst hcl
          exact congrArg some (stepAux_liftSubStmt retOf (tm.m l) vh cv Sh cs)
      rw [hstep_sub] at hev
      rw [hstep_host]
      set cMid : tm.Cfg := TM2.stepAux (tm.m l) c.var c.stk
      cases k with
      | zero =>
        have heq : cMid = cEnd := Option.some.inj hev
        rw [heq]; rfl
      | succ k' =>
        have hmid_some : cMid.l.isSome = true := by
          cases hml : cMid.l with
          | none =>
            have hev' : (flip bind tm.step)^[k'] ((flip bind tm.step) (some cMid)) = some cEnd := by
              rw [← Function.iterate_succ_apply]
              exact hev
            have hnone_step : (flip bind tm.step) (some cMid) = none := by
              rcases cMid with ⟨cl, cv, cs⟩
              dsimp only at hml
              subst hml
              rfl
            rw [hnone_step] at hev'
            have hiter_none : ∀ m, (flip bind tm.step)^[m] none = none := by
              intro m
              induction m with
              | zero => rfl
              | succ m' ihm =>
                rw [Function.iterate_succ_apply]
                exact ihm
            rw [hiter_none] at hev'
            simp at hev'
          | some _ => rfl
        exact ih cMid cEnd hmid_some hnone hev

def subInitStk (tm : FinTM2) (inp : List (tm.Γ tm.k₀)) : ∀ k : tm.K, List (tm.Γ k) :=
  (initList tm inp).stk

def subHaltStk (tm : FinTM2) (out : List (tm.Γ tm.k₁)) : ∀ k : tm.K, List (tm.Γ k) :=
  (haltList tm out).stk

def hostTM_run_sub {K_h Λ_h σ_h : Type} [DecidableEq K_h] [Fintype K_h]
    [Fintype Λ_h] [Fintype σ_h]
    (tm : FinTM2) (k₀ k₁ : K_h) (main : Λ_h) (initS : σ_h) (retOf : σ_h → Λ_h)
    (prog : Λ_h → TM2.Stmt (hostΓ K_h tm) (Λ_h ⊕ tm.Λ) (σ_h × tm.σ))
    (vh : σ_h) (Sh : K_h → List Bool)
    {inp : List (tm.Γ tm.k₀)} {out : List (tm.Γ tm.k₁)} {bound : ℕ}
    (hrun : TM2OutputsInTime tm inp (some out) bound) :
    EvalsToInTime (mkHostTM tm k₀ k₁ main initS retOf prog).step
      ⟨some (Sum.inr tm.main), (vh, tm.initialState), combineStk Sh (subInitStk tm inp)⟩
      (some ⟨some (Sum.inl (retOf vh)), (vh, tm.initialState), combineStk Sh (subHaltStk tm out)⟩)
      bound := by
  refine ⟨⟨hrun.steps, ?_⟩, hrun.steps_le_m⟩
  exact hostTM_run_sub_aux tm k₀ k₁ main initS retOf prog vh Sh
    hrun.steps (initList tm inp) (haltList tm out) rfl rfl hrun.evals_in_steps

lemma subInitStk_eq_empty (tm : FinTM2) :
    subInitStk tm [] = fun _ => [] := by
  funext k
  unfold subInitStk initList
  dsimp only
  split_ifs with h
  · subst h; rfl
  · rfl

lemma subHaltStk_eq_update (tm : FinTM2) (out : List (tm.Γ tm.k₁)) :
    subHaltStk tm out =
      @Function.update tm.K (fun k => List (tm.Γ k)) tm.kDecidableEq (fun _ => []) tm.k₁ out := by
  funext k
  unfold subHaltStk haltList
  dsimp only
  by_cases h : k = tm.k₁
  · subst h; simp [Function.update]
  · simp [Function.update, h]

lemma subInitStk_eq_update (tm : FinTM2) (inp : List (tm.Γ tm.k₀)) :
    subInitStk tm inp =
      @Function.update tm.K (fun k => List (tm.Γ k)) tm.kDecidableEq (fun _ => []) tm.k₀ inp := by
  funext k
  unfold subInitStk initList
  dsimp only
  by_cases h : k = tm.k₀
  · subst h; simp [Function.update]
  · simp [Function.update, h]

/- ## Section 4: Reusable Host Stack Primitives & Horner Polynomial Evaluator -/

abbrev HostStmt (K_h Λ_h σ_e : Type) (tm : FinTM2) :=
  TM2.Stmt (hostΓ K_h tm) (Λ_h ⊕ tm.Λ) ((Option Bool × σ_e) × tm.σ)

abbrev HostCfg (K_h Λ_h σ_e : Type) (tm : FinTM2) :=
  TM2.Cfg (hostΓ K_h tm) (Λ_h ⊕ tm.Λ) ((Option Bool × σ_e) × tm.σ)

def mkHostCfg {K_h Λ_h σ_e : Type} {tm : FinTM2}
    (l : Λ_h) (r : Option Bool) (e : σ_e) (vs : tm.σ)
    (Sh : K_h → List Bool) (Ss : ∀ k : tm.K, List (tm.Γ k)) :
    HostCfg K_h Λ_h σ_e tm :=
  ⟨some (Sum.inl l), ((r, e), vs), combineStk Sh Ss⟩

/-- Statement builders for reusable host loops. -/
def clearStmt {K_h Λ_h σ_e : Type} {tm : FinTM2} (A : K_h) (self next : Λ_h) :
    HostStmt K_h Λ_h σ_e tm :=
  .pop (Sum.inl A) (fun s o => ((o, s.1.2), s.2)) <|
  .branch (fun s => s.1.1.isSome)
    (.goto fun _ => Sum.inl self)
    (.goto fun _ => Sum.inl next)

def moveStmt {K_h Λ_h σ_e : Type} {tm : FinTM2} (A B : K_h) (self next : Λ_h) :
    HostStmt K_h Λ_h σ_e tm :=
  .pop (Sum.inl A) (fun s o => ((o, s.1.2), s.2)) <|
  .branch (fun s => s.1.1.isSome)
    (.push (Sum.inl B) (fun s => s.1.1.getD false) (.goto fun _ => Sum.inl self))
    (.goto fun _ => Sum.inl next)

def copyMoveStmt {K_h Λ_h σ_e : Type} {tm : FinTM2} (A B C : K_h) (self next : Λ_h) :
    HostStmt K_h Λ_h σ_e tm :=
  .pop (Sum.inl A) (fun s o => ((o, s.1.2), s.2)) <|
  .branch (fun s => s.1.1.isSome)
    (.push (Sum.inl B) (fun s => s.1.1.getD false)
      (.push (Sum.inl C) (fun s => s.1.1.getD false) (.goto fun _ => Sum.inl self)))
    (.goto fun _ => Sum.inl next)

def copyLenStmt {K_h Λ_h σ_e : Type} {tm : FinTM2} (A B C : K_h) (self next : Λ_h) :
    HostStmt K_h Λ_h σ_e tm :=
  .pop (Sum.inl A) (fun s o => ((o, s.1.2), s.2)) <|
  .branch (fun s => s.1.1.isSome)
    (.push (Sum.inl B) (fun s => s.1.1.getD false)
      (.push (Sum.inl C) (fun _ => true) (.goto fun _ => Sum.inl self)))
    (.goto fun _ => Sum.inl next)

def pushManyStmt {K_h Λ_h σ_e : Type} {tm : FinTM2} :
    ℕ → K_h → Λ_h → HostStmt K_h Λ_h σ_e tm
  | 0, _, next => .goto fun _ => Sum.inl next
  | n + 1, A, next => .push (Sum.inl A) (fun _ => true) (pushManyStmt n A next)

def pushDupFalseStmt {K_h Λ_h σ_e : Type} {tm : FinTM2} (A B C : K_h) (self next : Λ_h) :
    HostStmt K_h Λ_h σ_e tm :=
  .pop (Sum.inl A) (fun s o => ((o, s.1.2), s.2)) <|
  .branch (fun s => s.1.1.isSome)
    (.push (Sum.inl B) (fun s => s.1.1.getD false)
      (.push (Sum.inl C) (fun _ => false)
        (.push (Sum.inl C) (fun _ => false) (.goto fun _ => Sum.inl self))))
    (.goto fun _ => Sum.inl next)

def pushDelimitLoopStmt {K_h Λ_h σ_e : Type} {tm : FinTM2} (A B C : K_h) (self next : Λ_h) :
    HostStmt K_h Λ_h σ_e tm :=
  .pop (Sum.inl A) (fun s o => ((o, s.1.2), s.2)) <|
  .branch (fun s => s.1.1.isSome)
    (.push (Sum.inl B) (fun s => s.1.1.getD false)
      (.push (Sum.inl C) (fun s => s.1.1.getD false)
        (.push (Sum.inl C) (fun _ => true) (.goto fun _ => Sum.inl self))))
    (.goto fun _ => Sum.inl next)

def encodeListToSubStmt {K_h Λ_h σ_e : Type} {tm : FinTM2}
    (eIn : tm.Γ tm.k₀ ≃ Bool) (T A : K_h) (self next : Λ_h) :
    HostStmt K_h Λ_h σ_e tm :=
  .pop (Sum.inl T) (fun s o => ((o, s.1.2), s.2)) <|
  .branch (fun s => s.1.1.isSome)
    (.push (Sum.inl A) (fun s => s.1.1.getD false)
      (.push (Sum.inr tm.k₀) (fun _ => eIn.invFun false)
        (.push (Sum.inr tm.k₀) (fun s => eIn.invFun (s.1.1.getD false))
          (.push (Sum.inr tm.k₀) (fun _ => eIn.invFun true)
            (.goto fun _ => Sum.inl self)))))
    (.goto fun _ => Sum.inl next)

def encodeDelimListToSubStmt {K_h Λ_h σ_e : Type} {tm : FinTM2}
    (eIn : tm.Γ tm.k₀ ≃ Bool) (T A : K_h) (self next : Λ_h) :
    HostStmt K_h Λ_h σ_e tm :=
  .pop (Sum.inl T) (fun s o => ((o, s.1.2), s.2)) <|
  .branch (fun s => s.1.1.isSome)
    (.push (Sum.inl A) (fun s => s.1.1.getD false)
      (.push (Sum.inr tm.k₀) (fun _ => eIn.invFun false)
        (.push (Sum.inr tm.k₀) (fun _ => eIn.invFun true)
          (.push (Sum.inr tm.k₀) (fun s => eIn.invFun (s.1.1.getD false))
            (.push (Sum.inr tm.k₀) (fun _ => eIn.invFun true)
              (.push (Sum.inr tm.k₀) (fun _ => eIn.invFun true)
                (.push (Sum.inr tm.k₀) (fun _ => eIn.invFun true)
                  (.goto fun _ => Sum.inl self))))))))
    (.goto fun _ => Sum.inl next)

def parseDelimBitListStmt {K_h Λ_h σ_e : Type} {tm : FinTM2} (A Out : K_h) (self next : Λ_h) :
    HostStmt K_h Λ_h σ_e tm :=
  .pop (Sum.inl A) (fun s o => ((o, s.1.2), s.2)) <|
  .branch (fun s => s.1.1 == some true)
    (.pop (Sum.inl A) (fun s _ => s)
      (.pop (Sum.inl A) (fun s _ => s)
        (.pop (Sum.inl A) (fun s o => ((o, s.1.2), s.2))
          (.pop (Sum.inl A) (fun s _ => s)
            (.pop (Sum.inl A) (fun s _ => s)
              (.push (Sum.inl Out) (fun s => s.1.1.getD false)
                (.goto fun _ => Sum.inl self)))))))
    (.goto fun _ => Sum.inl next)

def parseBitListStmt {K_h Λ_h σ_e : Type} {tm : FinTM2} (A Out : K_h) (self next : Λ_h) :
    HostStmt K_h Λ_h σ_e tm :=
  .pop (Sum.inl A) (fun s o => ((o, s.1.2), s.2)) <|
  .branch (fun s => s.1.1 == some true)
    (.pop (Sum.inl A) (fun s o => ((o, s.1.2), s.2))
      (.pop (Sum.inl A) (fun s _ => s)
        (.push (Sum.inl Out) (fun s => s.1.1.getD false)
          (.goto fun _ => Sum.inl self))))
    (.goto fun _ => Sum.inl next)

def undelimitStmt {K_h Λ_h σ_e : Type} {tm : FinTM2} (S Out : K_h) (self okNext failNext : Λ_h) :
    HostStmt K_h Λ_h σ_e tm :=
  .pop (Sum.inl S) (fun s o => ((o, s.1.2), s.2)) <|
  .branch (fun s => s.1.1.isSome)
    (.branch (fun s => s.1.1.getD false)
      (.pop (Sum.inl S) (fun s o => ((o, s.1.2), s.2))
        (.branch (fun s => s.1.1.isSome)
          (.push (Sum.inl Out) (fun s => s.1.1.getD false) (.goto fun _ => Sum.inl self))
          (.goto fun _ => Sum.inl failNext)))
      (.goto fun _ => Sum.inl okNext))
    (.goto fun _ => Sum.inl failNext)

def cmpLenStmt {K_h Λ_h σ_e : Type} {tm : FinTM2} (A U Tmp : K_h) (self okNext failNext : Λ_h) :
    HostStmt K_h Λ_h σ_e tm :=
  .pop (Sum.inl A) (fun s o => ((o, s.1.2), s.2)) <|
  .branch (fun s => s.1.1.isSome)
    (.push (Sum.inl Tmp) (fun s => s.1.1.getD false)
      (.pop (Sum.inl U) (fun s o => ((o, s.1.2), s.2))
        (.branch (fun s => s.1.1.isSome)
          (.goto fun _ => Sum.inl self)
          (.goto fun _ => Sum.inl failNext))))
    (.goto fun _ => Sum.inl okNext)

section HostLemmas

variable {K_h Λ_h σ_e : Type} [DecidableEq K_h] [Fintype K_h] [Fintype Λ_h] [Fintype σ_e]
variable {tm : FinTM2} {k₀ k₁ : K_h} {main : Λ_h} {initS : Option Bool × σ_e}
variable {retOf : Option Bool × σ_e → Λ_h}
variable {prog : Λ_h → HostStmt K_h Λ_h σ_e tm}

lemma host_step_eq (l : Λ_h) (r : Option Bool) (e : σ_e) (vs : tm.σ)
    (Sh : K_h → List Bool) (Ss : ∀ k : tm.K, List (tm.Γ k))
    (c : HostCfg K_h Λ_h σ_e tm)
    (h : TM2.stepAux (prog l) ((r, e), vs) (combineStk Sh Ss) = c) :
    (mkHostTM tm k₀ k₁ main initS retOf prog).step (mkHostCfg l r e vs Sh Ss) = some c :=
  congrArg some h

omit [Fintype K_h] in
lemma update_comm_host {A B : K_h} (hAB : A ≠ B) (Sh : K_h → List Bool) (u v : List Bool) :
    Function.update (Function.update Sh A u) B v = Function.update (Function.update Sh B v) A u :=
  Function.update_comm hAB _ _ Sh

omit [Fintype K_h] in
lemma update_same_host (A : K_h) (Sh : K_h → List Bool) (u v : List Bool) :
    Function.update (Function.update Sh A u) A v = Function.update Sh A v := by
  funext k; by_cases h : k = A <;> simp [Function.update, h]

def eval_clear (A : K_h) (self next : Λ_h) (hprog : prog self = clearStmt A self next)
    (e : σ_e) (vs : tm.σ) (Ss : ∀ k : tm.K, List (tm.Γ k)) :
    ∀ (xs : List Bool) (r : Option Bool) (Sh : K_h → List Bool), Sh A = xs →
      EvalsToInTime (mkHostTM tm k₀ k₁ main initS retOf prog).step (mkHostCfg self r e vs Sh Ss)
        (some (mkHostCfg next none e vs (Function.update Sh A []) Ss)) (xs.length + 1)
  | [], r, Sh, hA => by
    apply evalsToInTime_step
    apply host_step_eq; rw [hprog]
    simp [clearStmt, TM2.stepAux, hA, update_combineStk_inl, mkHostCfg,
      show Function.update Sh A [] = Sh by funext k; by_cases h : k = A <;> simp [Function.update, h, hA]]
  | b :: t, r, Sh, hA => by
    have h1 : (mkHostTM tm k₀ k₁ main initS retOf prog).step (mkHostCfg self r e vs Sh Ss) =
        some (mkHostCfg self (some b) e vs (Function.update Sh A t) Ss) := by
      apply host_step_eq; rw [hprog]
      simp [clearStmt, TM2.stepAux, hA, update_combineStk_inl, mkHostCfg]
    have h2 := eval_clear A self next hprog e vs Ss t (some b) (Function.update Sh A t) (by simp)
    rw [update_same_host] at h2
    exact evalsToInTime_trans_le (evalsToInTime_step h1) h2 (by simp; omega)

def eval_move {A B : K_h} (hAB : A ≠ B) (self next : Λ_h)
    (hprog : prog self = moveStmt A B self next)
    (e : σ_e) (vs : tm.σ) (Ss : ∀ k : tm.K, List (tm.Γ k)) :
    ∀ (xs : List Bool) (r : Option Bool) (Sh : K_h → List Bool), Sh A = xs →
      EvalsToInTime (mkHostTM tm k₀ k₁ main initS retOf prog).step (mkHostCfg self r e vs Sh Ss)
        (some (mkHostCfg next none e vs
          (Function.update (Function.update Sh A []) B (xs.reverse ++ Sh B)) Ss))
        (xs.length + 1)
  | [], r, Sh, hA => by
    apply evalsToInTime_step
    apply host_step_eq; rw [hprog]
    simp only [moveStmt, TM2.stepAux, combineStk_inl, hA, List.head?_nil, List.tail_nil,
      Option.isSome_none, cond_false, update_combineStk_inl, mkHostCfg, List.reverse_nil,
      List.nil_append]
    congr 2
    funext k
    by_cases h1 : k = B
    · subst h1; simp [Function.update, hAB.symm]
    · by_cases h2 : k = A
      · subst h2; simp [Function.update, h1, hA]
      · simp [Function.update, h1, h2]
  | b :: t, r, Sh, hA => by
    set Sh1 := Function.update (Function.update Sh A t) B (b :: Sh B)
    have h1 : (mkHostTM tm k₀ k₁ main initS retOf prog).step (mkHostCfg self r e vs Sh Ss) =
        some (mkHostCfg self (some b) e vs Sh1 Ss) := by
      apply host_step_eq; rw [hprog]
      simp [moveStmt, TM2.stepAux, hA, update_combineStk_inl, mkHostCfg, Sh1, hAB.symm]
    have h2 := eval_move hAB self next hprog e vs Ss t (some b) Sh1 (by simp [Sh1, hAB])
    have heq : Function.update (Function.update Sh1 A []) B (t.reverse ++ Sh1 B) =
        Function.update (Function.update Sh A []) B ((b :: t).reverse ++ Sh B) := by
      funext k
      by_cases hkB : k = B
      · subst hkB; simp [Sh1, List.reverse_cons]
      · by_cases hkA : k = A
        · subst hkA; simp [Sh1, hkB]
        · simp [Sh1, hkB, hkA]
    rw [heq] at h2
    exact evalsToInTime_trans_le (evalsToInTime_step h1) h2 (by simp; omega)

def eval_copyMove {A B C : K_h} (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C)
    (self next : Λ_h) (hprog : prog self = copyMoveStmt A B C self next)
    (e : σ_e) (vs : tm.σ) (Ss : ∀ k : tm.K, List (tm.Γ k)) :
    ∀ (xs : List Bool) (r : Option Bool) (Sh : K_h → List Bool), Sh A = xs →
      EvalsToInTime (mkHostTM tm k₀ k₁ main initS retOf prog).step (mkHostCfg self r e vs Sh Ss)
        (some (mkHostCfg next none e vs
          (Function.update (Function.update (Function.update Sh A []) B (xs.reverse ++ Sh B))
            C (xs.reverse ++ Sh C)) Ss))
        (xs.length + 1)
  | [], r, Sh, hA => by
    apply evalsToInTime_step
    apply host_step_eq; rw [hprog]
    simp only [copyMoveStmt, TM2.stepAux, combineStk_inl, hA, List.head?_nil, List.tail_nil,
      Option.isSome_none, cond_false, update_combineStk_inl, mkHostCfg, List.reverse_nil,
      List.nil_append]
    congr 2
    funext k
    by_cases hkC : k = C
    · subst hkC; simp [Function.update, hAC.symm, hBC.symm]
    · by_cases hkB : k = B
      · subst hkB; simp [Function.update, hkC, hAB.symm]
      · by_cases hkA : k = A
        · subst hkA; simp [Function.update, hkC, hkB, hA]
        · simp [Function.update, hkC, hkB, hkA]
  | b :: t, r, Sh, hA => by
    set Sh1 := Function.update (Function.update (Function.update Sh A t) B (b :: Sh B)) C (b :: Sh C)
    have h1 : (mkHostTM tm k₀ k₁ main initS retOf prog).step (mkHostCfg self r e vs Sh Ss) =
        some (mkHostCfg self (some b) e vs Sh1 Ss) := by
      apply host_step_eq; rw [hprog]
      simp [copyMoveStmt, TM2.stepAux, hA, update_combineStk_inl, mkHostCfg, Sh1,
        hAB.symm, hAC.symm, hBC.symm]
    have h2 := eval_copyMove hAB hAC hBC self next hprog e vs Ss t (some b) Sh1
      (by simp [Sh1, hAB, hAC])
    have heq : Function.update (Function.update (Function.update Sh1 A []) B (t.reverse ++ Sh1 B))
        C (t.reverse ++ Sh1 C) =
        Function.update (Function.update (Function.update Sh A []) B ((b :: t).reverse ++ Sh B))
          C ((b :: t).reverse ++ Sh C) := by
      funext k
      by_cases hkC : k = C
      · subst hkC; simp [Sh1, List.reverse_cons]
      · by_cases hkB : k = B
        · subst hkB; simp [Sh1, hkC, hBC, List.reverse_cons]
        · by_cases hkA : k = A
          · subst hkA; simp [Sh1, hkC, hkB]
          · simp [Sh1, hkC, hkB, hkA]
    rw [heq] at h2
    exact evalsToInTime_trans_le (evalsToInTime_step h1) h2 (by simp; omega)

def eval_copyLen {A B C : K_h} (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C)
    (self next : Λ_h) (hprog : prog self = copyLenStmt A B C self next)
    (e : σ_e) (vs : tm.σ) (Ss : ∀ k : tm.K, List (tm.Γ k)) :
    ∀ (xs : List Bool) (r : Option Bool) (Sh : K_h → List Bool), Sh A = xs →
      EvalsToInTime (mkHostTM tm k₀ k₁ main initS retOf prog).step (mkHostCfg self r e vs Sh Ss)
        (some (mkHostCfg next none e vs
          (Function.update (Function.update (Function.update Sh A []) B (xs.reverse ++ Sh B))
            C (List.replicate xs.length true ++ Sh C)) Ss))
        (xs.length + 1)
  | [], r, Sh, hA => by
    apply evalsToInTime_step
    apply host_step_eq; rw [hprog]
    simp only [copyLenStmt, TM2.stepAux, combineStk_inl, hA, List.head?_nil, List.tail_nil,
      Option.isSome_none, cond_false, update_combineStk_inl, mkHostCfg, List.reverse_nil,
      List.length_nil, List.replicate_zero, List.nil_append]
    congr 2
    funext k
    by_cases hkC : k = C
    · subst hkC; simp [Function.update, hAC.symm, hBC.symm]
    · by_cases hkB : k = B
      · subst hkB; simp [Function.update, hkC, hAB.symm]
      · by_cases hkA : k = A
        · subst hkA; simp [Function.update, hkC, hkB, hA]
        · simp [Function.update, hkC, hkB, hkA]
  | b :: t, r, Sh, hA => by
    set Sh1 := Function.update (Function.update (Function.update Sh A t) B (b :: Sh B)) C (true :: Sh C)
    have h1 : (mkHostTM tm k₀ k₁ main initS retOf prog).step (mkHostCfg self r e vs Sh Ss) =
        some (mkHostCfg self (some b) e vs Sh1 Ss) := by
      apply host_step_eq; rw [hprog]
      simp [copyLenStmt, TM2.stepAux, hA, update_combineStk_inl, mkHostCfg, Sh1,
        hAB.symm, hAC.symm, hBC.symm]
    have h2 := eval_copyLen hAB hAC hBC self next hprog e vs Ss t (some b) Sh1
      (by simp [Sh1, hAB, hAC])
    have heq : Function.update (Function.update (Function.update Sh1 A []) B (t.reverse ++ Sh1 B))
        C (List.replicate t.length true ++ Sh1 C) =
        Function.update (Function.update (Function.update Sh A []) B ((b :: t).reverse ++ Sh B))
          C (List.replicate (b :: t).length true ++ Sh C) := by
      funext k
      by_cases hkC : k = C
      · subst hkC
        simp only [Function.update_self, Sh1, List.length_cons]
        rw [List.replicate_succ']
        simp [List.append_assoc]
      · by_cases hkB : k = B
        · subst hkB; simp [Sh1, hkC, hBC, List.reverse_cons]
        · by_cases hkA : k = A
          · subst hkA; simp [Sh1, hkC, hkB]
          · simp [Sh1, hkC, hkB, hkA]
    rw [heq] at h2
    exact evalsToInTime_trans_le (evalsToInTime_step h1) h2 (by simp; omega)

lemma stepAux_pushMany (n : ℕ) (A : K_h) (next : Λ_h)
    (r : Option Bool) (e : σ_e) (vs : tm.σ)
    (Sh : K_h → List Bool) (Ss : ∀ k : tm.K, List (tm.Γ k)) :
    TM2.stepAux (pushManyStmt (K_h := K_h) (Λ_h := Λ_h) (σ_e := σ_e) (tm := tm) n A next)
      ((r, e), vs) (combineStk Sh Ss) =
      mkHostCfg next r e vs (Function.update Sh A (List.replicate n true ++ Sh A)) Ss := by
  induction n generalizing Sh with
  | zero =>
    simp only [pushManyStmt, TM2.stepAux, mkHostCfg, List.replicate_zero, List.nil_append]
    congr 2
    funext k; by_cases h : k = A <;> simp [Function.update, h]
  | succ m ih =>
    simp only [pushManyStmt, TM2.stepAux, combineStk_inl]
    rw [update_combineStk_inl, ih]
    simp only [mkHostCfg]
    congr 2
    funext k
    by_cases h : k = A
    · subst h
      simp only [Function.update_self]
      rw [List.replicate_succ']
      simp [List.append_assoc]
    · simp [Function.update, h]

def eval_pushMany (n : ℕ) (A : K_h) (self next : Λ_h)
    (hprog : prog self = pushManyStmt n A next)
    (r : Option Bool) (e : σ_e) (vs : tm.σ)
    (Sh : K_h → List Bool) (Ss : ∀ k : tm.K, List (tm.Γ k)) :
    EvalsToInTime (mkHostTM tm k₀ k₁ main initS retOf prog).step (mkHostCfg self r e vs Sh Ss)
      (some (mkHostCfg next r e vs (Function.update Sh A (List.replicate n true ++ Sh A)) Ss)) 1 := by
  apply evalsToInTime_step
  apply host_step_eq; rw [hprog, stepAux_pushMany]

def eval_pushDupFalse {A B C : K_h} (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C)
    (self next : Λ_h) (hprog : prog self = pushDupFalseStmt A B C self next)
    (e : σ_e) (vs : tm.σ) (Ss : ∀ k : tm.K, List (tm.Γ k)) :
    ∀ (xs : List Bool) (r : Option Bool) (Sh : K_h → List Bool), Sh A = xs →
      EvalsToInTime (mkHostTM tm k₀ k₁ main initS retOf prog).step (mkHostCfg self r e vs Sh Ss)
        (some (mkHostCfg next none e vs
          (Function.update (Function.update (Function.update Sh A []) B (xs.reverse ++ Sh B))
            C (List.replicate (2 * xs.length) false ++ Sh C)) Ss))
        (xs.length + 1)
  | [], r, Sh, hA => by
    apply evalsToInTime_step
    apply host_step_eq; rw [hprog]
    simp only [pushDupFalseStmt, TM2.stepAux, combineStk_inl, hA, List.head?_nil, List.tail_nil,
      Option.isSome_none, cond_false, update_combineStk_inl, mkHostCfg, List.reverse_nil,
      List.length_nil, Nat.mul_zero, List.replicate_zero, List.nil_append]
    congr 2
    funext k
    by_cases hkC : k = C
    · subst hkC; simp [Function.update, hAC.symm, hBC.symm]
    · by_cases hkB : k = B
      · subst hkB; simp [Function.update, hkC, hAB.symm]
      · by_cases hkA : k = A
        · subst hkA; simp [Function.update, hkC, hkB, hA]
        · simp [Function.update, hkC, hkB, hkA]
  | b :: t, r, Sh, hA => by
    set Sh1 := Function.update (Function.update (Function.update Sh A t) B (b :: Sh B))
      C (false :: false :: Sh C)
    have h1 : (mkHostTM tm k₀ k₁ main initS retOf prog).step (mkHostCfg self r e vs Sh Ss) =
        some (mkHostCfg self (some b) e vs Sh1 Ss) := by
      apply host_step_eq; rw [hprog]
      simp [pushDupFalseStmt, TM2.stepAux, hA, update_combineStk_inl, mkHostCfg, Sh1,
        hAB.symm, hAC.symm, hBC.symm]
    have h2 := eval_pushDupFalse hAB hAC hBC self next hprog e vs Ss t (some b) Sh1
      (by simp [Sh1, hAB, hAC])
    have heq : Function.update (Function.update (Function.update Sh1 A []) B (t.reverse ++ Sh1 B))
        C (List.replicate (2 * t.length) false ++ Sh1 C) =
        Function.update (Function.update (Function.update Sh A []) B ((b :: t).reverse ++ Sh B))
          C (List.replicate (2 * (b :: t).length) false ++ Sh C) := by
      funext k
      by_cases hkC : k = C
      · subst hkC
        simp only [Function.update_self, Sh1, List.length_cons]
        have hrep : List.replicate (2 * (t.length + 1)) false =
            List.replicate (2 * t.length) false ++ [false, false] := by
          rw [show 2 * (t.length + 1) = 2 * t.length + 2 by omega, List.replicate_add]
          rfl
        rw [hrep, List.append_assoc]; rfl
      · by_cases hkB : k = B
        · subst hkB; simp [Sh1, hkC, hBC, List.reverse_cons]
        · by_cases hkA : k = A
          · subst hkA; simp [Sh1, hkC, hkB]
          · simp [Sh1, hkC, hkB, hkA]
    rw [heq] at h2
    exact evalsToInTime_trans_le (evalsToInTime_step h1) h2 (by simp; omega)

def delimitPrefix : List Bool → List Bool
  | [] => []
  | b :: t => true :: b :: delimitPrefix t

lemma delimitPrefix_append (l1 l2 : List Bool) :
    delimitPrefix (l1 ++ l2) = delimitPrefix l1 ++ delimitPrefix l2 := by
  induction l1 with
  | nil => rfl
  | cons b t ih => simp [delimitPrefix, ih]

lemma delimitPrefix_append_false (l : List Bool) :
    delimitPrefix l ++ [false] = BitstringEncoding.delimit l := by
  induction l with
  | nil => rfl
  | cons b t ih => simp [delimitPrefix, BitstringEncoding.delimit, ih]

def eval_pushDelimitLoop {A B C : K_h} (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C)
    (self next : Λ_h) (hprog : prog self = pushDelimitLoopStmt A B C self next)
    (e : σ_e) (vs : tm.σ) (Ss : ∀ k : tm.K, List (tm.Γ k)) :
    ∀ (xs : List Bool) (r : Option Bool) (Sh : K_h → List Bool), Sh A = xs →
      EvalsToInTime (mkHostTM tm k₀ k₁ main initS retOf prog).step (mkHostCfg self r e vs Sh Ss)
        (some (mkHostCfg next none e vs
          (Function.update (Function.update (Function.update Sh A []) B (xs.reverse ++ Sh B))
            C (delimitPrefix xs.reverse ++ Sh C)) Ss))
        (xs.length + 1)
  | [], r, Sh, hA => by
    apply evalsToInTime_step
    apply host_step_eq; rw [hprog]
    simp only [pushDelimitLoopStmt, TM2.stepAux, combineStk_inl, hA, List.head?_nil, List.tail_nil,
      Option.isSome_none, cond_false, update_combineStk_inl, mkHostCfg, List.reverse_nil,
      delimitPrefix, List.nil_append]
    congr 2
    funext k
    by_cases hkC : k = C
    · subst hkC; simp [Function.update, hAC.symm, hBC.symm]
    · by_cases hkB : k = B
      · subst hkB; simp [Function.update, hkC, hAB.symm]
      · by_cases hkA : k = A
        · subst hkA; simp [Function.update, hkC, hkB, hA]
        · simp [Function.update, hkC, hkB, hkA]
  | b :: t, r, Sh, hA => by
    set Sh1 := Function.update (Function.update (Function.update Sh A t) B (b :: Sh B))
      C (true :: b :: Sh C)
    have h1 : (mkHostTM tm k₀ k₁ main initS retOf prog).step (mkHostCfg self r e vs Sh Ss) =
        some (mkHostCfg self (some b) e vs Sh1 Ss) := by
      apply host_step_eq; rw [hprog]
      simp [pushDelimitLoopStmt, TM2.stepAux, hA, update_combineStk_inl, mkHostCfg, Sh1,
        hAB.symm, hAC.symm, hBC.symm]
    have h2 := eval_pushDelimitLoop hAB hAC hBC self next hprog e vs Ss t (some b) Sh1
      (by simp [Sh1, hAB, hAC])
    have heq : Function.update (Function.update (Function.update Sh1 A []) B (t.reverse ++ Sh1 B))
        C (delimitPrefix t.reverse ++ Sh1 C) =
        Function.update (Function.update (Function.update Sh A []) B ((b :: t).reverse ++ Sh B))
          C (delimitPrefix (b :: t).reverse ++ Sh C) := by
      funext k
      by_cases hkC : k = C
      · subst hkC
        simp only [Function.update_self, Sh1, List.reverse_cons, delimitPrefix_append,
          delimitPrefix, List.append_assoc, List.cons_append, List.nil_append]
      · by_cases hkB : k = B
        · subst hkB; simp [Sh1, hkC, hBC, List.reverse_cons]
        · by_cases hkA : k = A
          · subst hkA; simp [Sh1, hkC, hkB]
          · simp [Sh1, hkC, hkB, hkA]
    rw [heq] at h2
    exact evalsToInTime_trans_le (evalsToInTime_step h1) h2 (by simp; omega)

def eval_encodeListToSub (eIn : tm.Γ tm.k₀ ≃ Bool) {T A : K_h} (hTA : T ≠ A)
    (self next : Λ_h) (hprog : prog self = encodeListToSubStmt eIn T A self next)
    (e : σ_e) (vs : tm.σ) :
    ∀ (xs : List Bool) (r : Option Bool) (Sh : K_h → List Bool)
      (Ss : ∀ k : tm.K, List (tm.Γ k)), Sh T = xs →
      EvalsToInTime (mkHostTM tm k₀ k₁ main initS retOf prog).step (mkHostCfg self r e vs Sh Ss)
        (some (mkHostCfg next none e vs
          (Function.update (Function.update Sh T []) A (xs.reverse ++ Sh A))
          (@Function.update tm.K (fun k => List (tm.Γ k)) tm.kDecidableEq Ss tm.k₀
            ((BitstringEncoding.bitEncode xs.reverse).map eIn.invFun ++ Ss tm.k₀))))
        (xs.length + 1)
  | [], r, Sh, Ss, hT => by
    apply evalsToInTime_step
    apply host_step_eq; rw [hprog]
    simp only [encodeListToSubStmt, TM2.stepAux, combineStk_inl, hT, List.head?_nil, List.tail_nil,
      Option.isSome_none, cond_false, update_combineStk_inl, mkHostCfg, List.reverse_nil,
      bitEncode_list_nil, List.map_nil, List.nil_append]
    congr 1
    funext x
    cases x with
    | inl k =>
      simp only [combineStk_inl]
      by_cases hkA : k = A
      · subst hkA; simp [Function.update, hTA.symm]
      · by_cases hkT : k = T
        · subst hkT; simp [Function.update, hkA, hT]
        · simp [Function.update, hkA, hkT]
    | inr k =>
      simp only [combineStk_inr]
      by_cases hk : k = tm.k₀
      · subst hk; simp [Function.update]
      · simp [Function.update, hk]
  | b :: t, r, Sh, Ss, hT => by
    set Sh1 := Function.update (Function.update Sh T t) A (b :: Sh A)
    set Ss1 := @Function.update tm.K (fun k => List (tm.Γ k)) tm.kDecidableEq Ss tm.k₀
      (eIn.invFun true :: eIn.invFun b :: eIn.invFun false :: Ss tm.k₀)
    have h1 : (mkHostTM tm k₀ k₁ main initS retOf prog).step (mkHostCfg self r e vs Sh Ss) =
        some (mkHostCfg self (some b) e vs Sh1 Ss1) := by
      apply host_step_eq; rw [hprog]
      simp [encodeListToSubStmt, TM2.stepAux, hT, update_combineStk_inl, update_combineStk_inr,
        mkHostCfg, Sh1, Ss1, hTA.symm]
    have h2 := eval_encodeListToSub eIn hTA self next hprog e vs t (some b) Sh1 Ss1
      (by simp [Sh1, hTA])
    have heqH : Function.update (Function.update Sh1 T []) A (t.reverse ++ Sh1 A) =
        Function.update (Function.update Sh T []) A ((b :: t).reverse ++ Sh A) := by
      funext k
      by_cases hkA : k = A
      · subst hkA; simp [Sh1, List.reverse_cons]
      · by_cases hkT : k = T
        · subst hkT; simp [Sh1, hkA]
        · simp [Sh1, hkA, hkT]
    have hbe : BitstringEncoding.bitEncode (t.reverse ++ [b]) =
        BitstringEncoding.bitEncode t.reverse ++ [true, b, false] := by
      induction t.reverse with
      | nil => rfl
      | cons c cs ihc =>
        simp only [List.cons_append, bitEncode_list_cons, ihc]
    have heqS : @Function.update tm.K (fun k => List (tm.Γ k)) tm.kDecidableEq Ss1 tm.k₀
        ((BitstringEncoding.bitEncode t.reverse).map eIn.invFun ++ Ss1 tm.k₀) =
        @Function.update tm.K (fun k => List (tm.Γ k)) tm.kDecidableEq Ss tm.k₀
          ((BitstringEncoding.bitEncode (b :: t).reverse).map eIn.invFun ++ Ss tm.k₀) := by
      funext k
      by_cases hk : k = tm.k₀
      · subst hk
        simp only [Function.update_self, Ss1, List.reverse_cons, hbe, List.map_append,
          List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append]
      · simp [Function.update, Ss1, hk]
    rw [heqH, heqS] at h2
    exact evalsToInTime_trans_le (evalsToInTime_step h1) h2 (by simp; omega)

def delimBitPrefix : List Bool → List Bool
  | [] => []
  | b :: t => true :: true :: true :: b :: true :: false :: delimBitPrefix t

lemma delimBitPrefix_append (l1 l2 : List Bool) :
    delimBitPrefix (l1 ++ l2) = delimBitPrefix l1 ++ delimBitPrefix l2 := by
  induction l1 with
  | nil => rfl
  | cons b t ih => simp [delimBitPrefix, ih]

lemma delimBitPrefix_append_false (l : List Bool) :
    delimBitPrefix l ++ [false] = BitstringEncoding.delimit (BitstringEncoding.bitEncode l) := by
  induction l with
  | nil => rfl
  | cons b t ih =>
    rw [delimBitPrefix, delimit_bitEncode_list_cons, ← ih]
    rfl

def eval_encodeDelimListToSub (eIn : tm.Γ tm.k₀ ≃ Bool) {T A : K_h} (hTA : T ≠ A)
    (self next : Λ_h) (hprog : prog self = encodeDelimListToSubStmt eIn T A self next)
    (e : σ_e) (vs : tm.σ) :
    ∀ (xs : List Bool) (r : Option Bool) (Sh : K_h → List Bool)
      (Ss : ∀ k : tm.K, List (tm.Γ k)), Sh T = xs →
      EvalsToInTime (mkHostTM tm k₀ k₁ main initS retOf prog).step (mkHostCfg self r e vs Sh Ss)
        (some (mkHostCfg next none e vs
          (Function.update (Function.update Sh T []) A (xs.reverse ++ Sh A))
          (@Function.update tm.K (fun k => List (tm.Γ k)) tm.kDecidableEq Ss tm.k₀
            ((delimBitPrefix xs.reverse).map eIn.invFun ++ Ss tm.k₀))))
        (xs.length + 1)
  | [], r, Sh, Ss, hT => by
    apply evalsToInTime_step
    apply host_step_eq; rw [hprog]
    simp only [encodeDelimListToSubStmt, TM2.stepAux, combineStk_inl, hT, List.head?_nil,
      List.tail_nil, Option.isSome_none, cond_false, update_combineStk_inl, mkHostCfg,
      List.reverse_nil, delimBitPrefix, List.map_nil, List.nil_append]
    congr 1
    funext x
    cases x with
    | inl k =>
      simp only [combineStk_inl]
      by_cases hkA : k = A
      · subst hkA; simp [Function.update, hTA.symm]
      · by_cases hkT : k = T
        · subst hkT; simp [Function.update, hkA, hT]
        · simp [Function.update, hkA, hkT]
    | inr k =>
      simp only [combineStk_inr]
      by_cases hk : k = tm.k₀
      · subst hk; simp [Function.update]
      · simp [Function.update, hk]
  | b :: t, r, Sh, Ss, hT => by
    set Sh1 := Function.update (Function.update Sh T t) A (b :: Sh A)
    set Ss1 := @Function.update tm.K (fun k => List (tm.Γ k)) tm.kDecidableEq Ss tm.k₀
      (eIn.invFun true :: eIn.invFun true :: eIn.invFun true ::
        eIn.invFun b :: eIn.invFun true :: eIn.invFun false :: Ss tm.k₀)
    have h1 : (mkHostTM tm k₀ k₁ main initS retOf prog).step (mkHostCfg self r e vs Sh Ss) =
        some (mkHostCfg self (some b) e vs Sh1 Ss1) := by
      apply host_step_eq; rw [hprog]
      simp [encodeDelimListToSubStmt, TM2.stepAux, hT, update_combineStk_inl,
        update_combineStk_inr, mkHostCfg, Sh1, Ss1, hTA.symm]
    have h2 := eval_encodeDelimListToSub eIn hTA self next hprog e vs t (some b) Sh1 Ss1
      (by simp [Sh1, hTA])
    have heqH : Function.update (Function.update Sh1 T []) A (t.reverse ++ Sh1 A) =
        Function.update (Function.update Sh T []) A ((b :: t).reverse ++ Sh A) := by
      funext k
      by_cases hkA : k = A
      · subst hkA; simp [Sh1, List.reverse_cons]
      · by_cases hkT : k = T
        · subst hkT; simp [Sh1, hkA]
        · simp [Sh1, hkA, hkT]
    have heqS : @Function.update tm.K (fun k => List (tm.Γ k)) tm.kDecidableEq Ss1 tm.k₀
        ((delimBitPrefix t.reverse).map eIn.invFun ++ Ss1 tm.k₀) =
        @Function.update tm.K (fun k => List (tm.Γ k)) tm.kDecidableEq Ss tm.k₀
          ((delimBitPrefix (b :: t).reverse).map eIn.invFun ++ Ss tm.k₀) := by
      funext k
      by_cases hk : k = tm.k₀
      · subst hk
        simp only [Function.update_self, Ss1, List.reverse_cons, delimBitPrefix_append,
          delimBitPrefix, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
          List.cons_append, List.nil_append]
      · simp [Function.update, Ss1, hk]
    rw [heqH, heqS] at h2
    exact evalsToInTime_trans_le (evalsToInTime_step h1) h2 (by simp; omega)

def eval_parseDelimBitList {A Out : K_h} (hAO : A ≠ Out) (self next : Λ_h)
    (hprog : prog self = parseDelimBitListStmt A Out self next)
    (e : σ_e) (vs : tm.σ) (Ss : ∀ k : tm.K, List (tm.Γ k)) :
    ∀ (xs rest : List Bool) (r : Option Bool) (Sh : K_h → List Bool),
      Sh A = BitstringEncoding.delimit (BitstringEncoding.bitEncode xs) ++ rest →
      EvalsToInTime (mkHostTM tm k₀ k₁ main initS retOf prog).step (mkHostCfg self r e vs Sh Ss)
        (some (mkHostCfg next (some false) e vs
          (Function.update (Function.update Sh A rest) Out (xs.reverse ++ Sh Out)) Ss))
        (xs.length + 1)
  | [], rest, r, Sh, hA => by
    apply evalsToInTime_step
    apply host_step_eq; rw [hprog]
    rw [delimit_bitEncode_list_nil, List.singleton_append] at hA
    have hbeq : (some false == some true) = false := rfl
    simp only [parseDelimBitListStmt, TM2.stepAux, combineStk_inl, hA, List.head?_cons,
      List.tail_cons, hbeq, cond_false, update_combineStk_inl, mkHostCfg, List.reverse_nil,
      List.nil_append]
    congr 2
    funext k
    by_cases hkO : k = Out
    · subst hkO; simp [Function.update, hAO.symm]
    · by_cases hkA : k = A
      · subst hkA; simp [Function.update, hkO]
      · simp [Function.update, hkO, hkA]
  | b :: t, rest, r, Sh, hA => by
    rw [delimit_bitEncode_list_cons, List.cons_append, List.cons_append, List.cons_append,
      List.cons_append, List.cons_append, List.cons_append] at hA
    set Sh1 := Function.update
      (Function.update Sh A (BitstringEncoding.delimit (BitstringEncoding.bitEncode t) ++ rest))
      Out (b :: Sh Out)
    have h1 : (mkHostTM tm k₀ k₁ main initS retOf prog).step (mkHostCfg self r e vs Sh Ss) =
        some (mkHostCfg self (some b) e vs Sh1 Ss) := by
      apply host_step_eq; rw [hprog]
      simp [parseDelimBitListStmt, TM2.stepAux, hA, update_combineStk_inl, mkHostCfg, Sh1,
        hAO.symm]
    have h2 := eval_parseDelimBitList hAO self next hprog e vs Ss t rest (some b) Sh1
      (by simp [Sh1, hAO])
    have heq : Function.update (Function.update Sh1 A rest) Out (t.reverse ++ Sh1 Out) =
        Function.update (Function.update Sh A rest) Out ((b :: t).reverse ++ Sh Out) := by
      funext k
      by_cases hkO : k = Out
      · subst hkO; simp [Sh1, List.reverse_cons]
      · by_cases hkA : k = A
        · subst hkA; simp [Sh1, hkO]
        · simp [Sh1, hkO, hkA]
    rw [heq] at h2
    exact evalsToInTime_trans_le (evalsToInTime_step h1) h2 (by simp; omega)

def eval_parseBitList {A Out : K_h} (hAO : A ≠ Out) (self next : Λ_h)
    (hprog : prog self = parseBitListStmt A Out self next)
    (e : σ_e) (vs : tm.σ) (Ss : ∀ k : tm.K, List (tm.Γ k)) :
    ∀ (xs : List Bool) (r : Option Bool) (Sh : K_h → List Bool),
      Sh A = BitstringEncoding.bitEncode xs →
      EvalsToInTime (mkHostTM tm k₀ k₁ main initS retOf prog).step (mkHostCfg self r e vs Sh Ss)
        (some (mkHostCfg next none e vs
          (Function.update (Function.update Sh A []) Out (xs.reverse ++ Sh Out)) Ss))
        (xs.length + 1)
  | [], r, Sh, hA => by
    apply evalsToInTime_step
    apply host_step_eq; rw [hprog]
    rw [bitEncode_list_nil] at hA
    have hbeq : (none == some true) = false := rfl
    simp only [parseBitListStmt, TM2.stepAux, combineStk_inl, hA, List.head?_nil, List.tail_nil,
      hbeq, cond_false, update_combineStk_inl, mkHostCfg, List.reverse_nil, List.nil_append]
    congr 2
    funext k
    by_cases hkO : k = Out
    · subst hkO; simp [Function.update, hAO.symm]
    · by_cases hkA : k = A
      · subst hkA; simp [Function.update, hkO, hA]
      · simp [Function.update, hkO, hkA]
  | b :: t, r, Sh, hA => by
    rw [bitEncode_list_cons] at hA
    set Sh1 := Function.update (Function.update Sh A (BitstringEncoding.bitEncode t))
      Out (b :: Sh Out)
    have h1 : (mkHostTM tm k₀ k₁ main initS retOf prog).step (mkHostCfg self r e vs Sh Ss) =
        some (mkHostCfg self (some b) e vs Sh1 Ss) := by
      apply host_step_eq; rw [hprog]
      simp [parseBitListStmt, TM2.stepAux, hA, update_combineStk_inl, mkHostCfg, Sh1, hAO.symm]
    have h2 := eval_parseBitList hAO self next hprog e vs Ss t (some b) Sh1 (by simp [Sh1, hAO])
    have heq : Function.update (Function.update Sh1 A []) Out (t.reverse ++ Sh1 Out) =
        Function.update (Function.update Sh A []) Out ((b :: t).reverse ++ Sh Out) := by
      funext k
      by_cases hkO : k = Out
      · subst hkO; simp [Sh1, List.reverse_cons]
      · by_cases hkA : k = A
        · subst hkA; simp [Sh1, hkO]
        · simp [Sh1, hkO, hkA]
    rw [heq] at h2
    exact evalsToInTime_trans_le (evalsToInTime_step h1) h2 (by simp; omega)

def eval_undelimit_ok {S Out : K_h} (hSO : S ≠ Out) (self okNext failNext : Λ_h)
    (hprog : prog self = undelimitStmt S Out self okNext failNext)
    (e : σ_e) (vs : tm.σ) (Ss : ∀ k : tm.K, List (tm.Γ k)) :
    ∀ (s blk rest : List Bool) (r : Option Bool) (Sh : K_h → List Bool),
      Sh S = s → BitstringEncoding.undelimit s = some (blk, rest) →
      EvalsToInTime (mkHostTM tm k₀ k₁ main initS retOf prog).step (mkHostCfg self r e vs Sh Ss)
        (some (mkHostCfg okNext (some false) e vs
          (Function.update (Function.update Sh S rest) Out (blk.reverse ++ Sh Out)) Ss))
        (blk.length + 1)
  | [], blk, rest, _, _, _, hu => by simp [BitstringEncoding.undelimit] at hu
  | false :: t, blk, rest, r, Sh, hS, hu => by
    simp only [BitstringEncoding.undelimit, Option.some.injEq, Prod.mk.injEq] at hu
    rcases hu with ⟨rfl, rfl⟩
    apply evalsToInTime_step
    apply host_step_eq; rw [hprog]
    simp only [undelimitStmt, TM2.stepAux, combineStk_inl, hS, List.head?_cons, List.tail_cons,
      Option.isSome_some, cond_true, Option.getD_some, cond_false, update_combineStk_inl,
      mkHostCfg, List.reverse_nil, List.nil_append]
    congr 2
    funext k
    by_cases hkO : k = Out
    · subst hkO; simp [Function.update, hSO.symm]
    · by_cases hkS : k = S
      · subst hkS; simp [Function.update, hkO]
      · simp [Function.update, hkO, hkS]
  | [true], blk, rest, _, _, _, hu => by simp [BitstringEncoding.undelimit] at hu
  | true :: b :: t, blk, rest, r, Sh, hS, hu => by
    cases h' : BitstringEncoding.undelimit t with
    | none => simp [BitstringEncoding.undelimit, h'] at hu
    | some p =>
      rcases p with ⟨blk', rest'⟩
      simp only [BitstringEncoding.undelimit, h', Option.map_some, Option.some.injEq,
        Prod.mk.injEq] at hu
      rcases hu with ⟨rfl, rfl⟩
      set Sh1 := Function.update (Function.update Sh S t) Out (b :: Sh Out)
      have h1 : (mkHostTM tm k₀ k₁ main initS retOf prog).step (mkHostCfg self r e vs Sh Ss) =
          some (mkHostCfg self (some b) e vs Sh1 Ss) := by
        apply host_step_eq; rw [hprog]
        simp [undelimitStmt, TM2.stepAux, hS, update_combineStk_inl, mkHostCfg, Sh1, hSO.symm]
      have h2 := eval_undelimit_ok hSO self okNext failNext hprog e vs Ss t blk' rest' (some b) Sh1
        (by simp [Sh1, hSO]) h'
      have heqH : Function.update (Function.update Sh1 S rest') Out (blk'.reverse ++ Sh1 Out) =
          Function.update (Function.update Sh S rest') Out ((b :: blk').reverse ++ Sh Out) := by
        funext k
        by_cases hkO : k = Out
        · subst hkO; simp [Sh1, List.reverse_cons]
        · by_cases hkS : k = S
          · subst hkS; simp [Sh1, hkO]
          · simp [Sh1, hkO, hkS]
      rw [heqH] at h2
      exact evalsToInTime_trans_le (evalsToInTime_step h1) h2 (by simp; omega)

def eval_undelimit_fail {S Out : K_h} (hSO : S ≠ Out) (self okNext failNext : Λ_h)
    (hprog : prog self = undelimitStmt S Out self okNext failNext)
    (e : σ_e) (vs : tm.σ) (Ss : ∀ k : tm.K, List (tm.Γ k)) :
    ∀ (s : List Bool) (r : Option Bool) (Sh : K_h → List Bool),
      Sh S = s → BitstringEncoding.undelimit s = none →
      Σ (Sh' : K_h → List Bool),
        PProd ((∀ k, k ≠ S → k ≠ Out → Sh' k = Sh k) ∧
          (Sh' S).length ≤ s.length ∧
          (Sh' Out).length ≤ (Sh Out).length + s.length)
          (EvalsToInTime (mkHostTM tm k₀ k₁ main initS retOf prog).step (mkHostCfg self r e vs Sh Ss)
            (some (mkHostCfg failNext none e vs Sh' Ss)) (s.length + 1))
  | [], r, Sh, hS, _ => by
    refine ⟨Sh, ⟨⟨fun _ _ _ => rfl, by simp [hS], by omega⟩, ?_⟩⟩
    apply evalsToInTime_step
    apply host_step_eq; rw [hprog]
    simp only [undelimitStmt, TM2.stepAux, combineStk_inl, hS, List.head?_nil, List.tail_nil,
      Option.isSome_none, cond_false, update_combineStk_inl, mkHostCfg]
    congr 2
    funext k; by_cases hk : k = S <;> simp [Function.update, hk, hS]
  | false :: t, _, _, _, hu => by simp [BitstringEncoding.undelimit] at hu
  | [true], r, Sh, hS, _ => by
    refine ⟨Function.update Sh S [],
      ⟨⟨fun k hkS _ => by simp [Function.update, hkS],
        by simp, by simp [Function.update, hSO.symm]⟩, ?_⟩⟩
    apply evalsToInTime_mono _ (show 1 ≤ ([true] : List Bool).length + 1 by simp)
    apply evalsToInTime_step
    apply host_step_eq; rw [hprog]
    simp only [undelimitStmt, TM2.stepAux, combineStk_inl, hS, List.head?_cons, List.tail_cons,
      Option.isSome_some, cond_true, Option.getD_some, update_combineStk_inl,
      Function.update_self, List.head?_nil, List.tail_nil, Option.isSome_none, cond_false,
      mkHostCfg, update_same_host]
  | true :: b :: t, r, Sh, hS, hu => by
    simp only [BitstringEncoding.undelimit, Option.map_eq_none_iff] at hu
    set Sh1 := Function.update (Function.update Sh S t) Out (b :: Sh Out)
    have h1 : (mkHostTM tm k₀ k₁ main initS retOf prog).step (mkHostCfg self r e vs Sh Ss) =
        some (mkHostCfg self (some b) e vs Sh1 Ss) := by
      apply host_step_eq; rw [hprog]
      simp [undelimitStmt, TM2.stepAux, hS, update_combineStk_inl, mkHostCfg, Sh1, hSO.symm]
    obtain ⟨Sh', ⟨⟨hpres, hlenS, hlenO⟩, h2⟩⟩ :=
      eval_undelimit_fail hSO self okNext failNext hprog e vs Ss t (some b) Sh1
        (by simp [Sh1, hSO]) hu
    refine ⟨Sh', ⟨⟨fun k hkS hkO => (hpres k hkS hkO).trans (by simp [Sh1, hkS, hkO]),
      by simp only [List.length_cons]; omega, ?_⟩,
      evalsToInTime_trans_le (evalsToInTime_step h1) h2 (by simp; omega)⟩⟩
    have hSh1O : (Sh1 Out).length = (Sh Out).length + 1 := by simp [Sh1]
    simp only [List.length_cons]
    omega

def eval_cmpLen_le {A U Tmp : K_h} (hAU : A ≠ U) (hAT : A ≠ Tmp) (hUT : U ≠ Tmp)
    (self okNext failNext : Λ_h) (hprog : prog self = cmpLenStmt A U Tmp self okNext failNext)
    (e : σ_e) (vs : tm.σ) (Ss : ∀ k : tm.K, List (tm.Γ k)) :
    ∀ (xs us : List Bool) (r : Option Bool) (Sh : K_h → List Bool),
      Sh A = xs → Sh U = us → xs.length ≤ us.length →
      EvalsToInTime (mkHostTM tm k₀ k₁ main initS retOf prog).step (mkHostCfg self r e vs Sh Ss)
        (some (mkHostCfg okNext none e vs
          (Function.update (Function.update (Function.update Sh A [])
            Tmp (xs.reverse ++ Sh Tmp)) U (us.drop xs.length)) Ss))
        (xs.length + 1)
  | [], us, r, Sh, hA, hU, _ => by
    apply evalsToInTime_step
    apply host_step_eq; rw [hprog]
    simp only [cmpLenStmt, TM2.stepAux, combineStk_inl, hA, List.head?_nil, List.tail_nil,
      Option.isSome_none, cond_false, update_combineStk_inl, mkHostCfg, List.reverse_nil,
      List.nil_append, List.length_nil, List.drop_zero]
    congr 2
    funext k
    by_cases hkU : k = U
    · subst hkU; simp [Function.update, hU, hAU.symm]
    · by_cases hkT : k = Tmp
      · subst hkT; simp [Function.update, hkU, hAT.symm]
      · by_cases hkA : k = A
        · subst hkA; simp [Function.update, hkU, hkT, hA]
        · simp [Function.update, hkU, hkT, hkA]
  | b :: t, [], _, _, _, _, hle => by simp at hle
  | b :: t, u :: ut, r, Sh, hA, hU, hle => by
    set Sh1 := Function.update (Function.update (Function.update Sh A t) Tmp (b :: Sh Tmp)) U ut
    have h1 : (mkHostTM tm k₀ k₁ main initS retOf prog).step (mkHostCfg self r e vs Sh Ss) =
        some (mkHostCfg self (some u) e vs Sh1 Ss) := by
      apply host_step_eq; rw [hprog]
      simp [cmpLenStmt, TM2.stepAux, hA, hU, update_combineStk_inl, mkHostCfg, Sh1,
        hAU.symm, hAT.symm, hUT, hUT.symm]
    have h2 := eval_cmpLen_le hAU hAT hUT self okNext failNext hprog e vs Ss t ut (some u) Sh1
      (by simp [Sh1, hAU, hAT]) (by simp [Sh1]) (by simp at hle; omega)
    have heq : Function.update (Function.update (Function.update Sh1 A [])
        Tmp (t.reverse ++ Sh1 Tmp)) U (ut.drop t.length) =
        Function.update (Function.update (Function.update Sh A [])
          Tmp ((b :: t).reverse ++ Sh Tmp)) U ((u :: ut).drop (b :: t).length) := by
      funext k
      by_cases hkU : k = U
      · subst hkU; simp [Sh1]
      · by_cases hkT : k = Tmp
        · subst hkT; simp [Sh1, hkU, List.reverse_cons]
        · by_cases hkA : k = A
          · subst hkA; simp [Sh1, hkU, hkT]
          · simp [Sh1, hkU, hkT, hkA]
    rw [heq] at h2
    exact evalsToInTime_trans_le (evalsToInTime_step h1) h2 (by simp; omega)

def eval_cmpLen_gt {A U Tmp : K_h} (hAU : A ≠ U) (hAT : A ≠ Tmp) (hUT : U ≠ Tmp)
    (self okNext failNext : Λ_h) (hprog : prog self = cmpLenStmt A U Tmp self okNext failNext)
    (e : σ_e) (vs : tm.σ) (Ss : ∀ k : tm.K, List (tm.Γ k)) :
    ∀ (xs us : List Bool) (r : Option Bool) (Sh : K_h → List Bool),
      Sh A = xs → Sh U = us → us.length < xs.length →
      Σ (Sh' : K_h → List Bool),
        PProd ((∀ k, k ≠ A → k ≠ U → k ≠ Tmp → Sh' k = Sh k) ∧
          (Sh' A).length ≤ xs.length ∧
          Sh' U = [] ∧
          (Sh' Tmp).length ≤ (Sh Tmp).length + xs.length)
          (EvalsToInTime (mkHostTM tm k₀ k₁ main initS retOf prog).step (mkHostCfg self r e vs Sh Ss)
            (some (mkHostCfg failNext none e vs Sh' Ss)) (us.length + 1))
  | [], us, _, _, _, _, hlt => by simp at hlt
  | b :: t, [], r, Sh, hA, hU, _ => by
    set Sh1 := Function.update (Function.update (Function.update Sh A t) Tmp (b :: Sh Tmp)) U []
    refine ⟨Sh1, ⟨⟨fun k hkA hkU hkT => by simp [Sh1, hkA, hkU, hkT],
      by simp [Sh1, hAU, hAT], by simp [Sh1], by simp [Sh1, hUT.symm]⟩, ?_⟩⟩
    apply evalsToInTime_step
    apply host_step_eq; rw [hprog]
    simp [cmpLenStmt, TM2.stepAux, hA, hU, update_combineStk_inl, mkHostCfg, Sh1,
      hAU.symm, hAT.symm, hUT]
  | b :: t, u :: ut, r, Sh, hA, hU, hlt => by
    set Sh1 := Function.update (Function.update (Function.update Sh A t) Tmp (b :: Sh Tmp)) U ut
    have h1 : (mkHostTM tm k₀ k₁ main initS retOf prog).step (mkHostCfg self r e vs Sh Ss) =
        some (mkHostCfg self (some u) e vs Sh1 Ss) := by
      apply host_step_eq; rw [hprog]
      simp [cmpLenStmt, TM2.stepAux, hA, hU, update_combineStk_inl, mkHostCfg, Sh1,
        hAU.symm, hAT.symm, hUT, hUT.symm]
    obtain ⟨Sh', ⟨⟨hpres, hlenA, hU', hlenT⟩, h2⟩⟩ :=
      eval_cmpLen_gt hAU hAT hUT self okNext failNext hprog e vs Ss t ut (some u) Sh1
        (by simp [Sh1, hAU, hAT]) (by simp [Sh1]) (by simp at hlt; omega)
    refine ⟨Sh', ⟨⟨fun k hkA hkU hkT => (hpres k hkA hkU hkT).trans (by simp [Sh1, hkA, hkU, hkT]),
      by simp only [List.length_cons]; omega, hU', ?_⟩,
      evalsToInTime_trans_le (evalsToInTime_step h1) h2 (by simp; omega)⟩⟩
    have hT1 : (Sh1 Tmp).length = (Sh Tmp).length + 1 := by simp [Sh1, hUT.symm]
    simp only [List.length_cons]
    omega

/- ### Horner Unary Polynomial Evaluator -/

def hornerVal (p : Polynomial ℕ) (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => hornerVal p m j * m + p.coeff (p.natDegree - j)

lemma hornerVal_eq_sum (p : Polynomial ℕ) (m : ℕ) :
    ∀ k ≤ p.natDegree + 1,
      hornerVal p m k = ∑ i ∈ Finset.range k, p.coeff (p.natDegree + 1 - k + i) * m ^ i
  | 0, _ => by simp [hornerVal]
  | k + 1, hk => by
    rw [hornerVal, hornerVal_eq_sum p m k (by omega), Finset.sum_mul, Finset.sum_range_succ']
    simp only [pow_zero, mul_one, Nat.add_zero]
    have h0 : p.natDegree + 1 - (k + 1) = p.natDegree - k := by omega
    rw [h0]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    have hi : p.natDegree + 1 - k + i = p.natDegree - k + (i + 1) := by omega
    rw [hi, pow_succ, mul_assoc]

lemma hornerVal_final (p : Polynomial ℕ) (m : ℕ) :
    hornerVal p m (p.natDegree + 1) = p.eval m := by
  rw [hornerVal_eq_sum p m (p.natDegree + 1) le_rfl, Polynomial.eval_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  simp

lemma hornerVal_le (p : Polynomial ℕ) (m : ℕ) (k : ℕ) (hk : k ≤ p.natDegree + 1) :
    hornerVal p m k ≤ p.eval (m + 1) := by
  rw [hornerVal_eq_sum p m k hk, Polynomial.eval_eq_sum_range]
  let f : ℕ → ℕ := fun j => p.coeff j * (m + 1) ^ j
  calc ∑ i ∈ Finset.range k, p.coeff (p.natDegree + 1 - k + i) * m ^ i
      ≤ ∑ i ∈ Finset.range k, f (p.natDegree + 1 - k + i) := by
        apply Finset.sum_le_sum
        intro i _
        dsimp only [f]
        apply Nat.mul_le_mul_left
        calc m ^ i ≤ (m + 1) ^ i := Nat.pow_le_pow_left (Nat.le_succ m) i
          _ ≤ (m + 1) ^ (p.natDegree + 1 - k + i) :=
              Nat.pow_le_pow_right (Nat.succ_pos m) (by omega)
    _ = ∑ j ∈ (Finset.range k).image (fun i => p.natDegree + 1 - k + i), f j := by
        rw [Finset.sum_image]
        intro a _ b _ hab; dsimp only at hab; omega
    _ ≤ ∑ j ∈ Finset.range (p.natDegree + 1), f j := by
        apply Finset.sum_le_sum_of_subset
        intro j hj
        simp only [Finset.mem_image, Finset.mem_range] at hj ⊢
        rcases hj with ⟨i, hi, rfl⟩
        omega

/-- Four-stage Horner step labels for one polynomial evaluation. -/
inductive HornerStage : Type
  | toMul | mulLoop | mulCopy | mulBack | addCoeff
  deriving DecidableEq

instance : Fintype HornerStage where
  elems := {.toMul, .mulLoop, .mulCopy, .mulBack, .addCoeff}
  complete x := by cases x <;> simp

def hornerStmt (p : Polynomial ℕ) (X Acc MulTmp Tmp : K_h)
    (lbl : Fin (p.natDegree + 1) → HornerStage → Λ_h) (done : Λ_h)
    (j : Fin (p.natDegree + 1)) : HornerStage → HostStmt K_h Λ_h σ_e tm
  | .toMul => moveStmt Acc MulTmp (lbl j .toMul) (lbl j .mulLoop)
  | .mulLoop =>
      .pop (Sum.inl MulTmp) (fun s o => ((o, s.1.2), s.2)) <|
      .branch (fun s => s.1.1.isSome)
        (.goto fun _ => Sum.inl (lbl j .mulCopy))
        (.goto fun _ => Sum.inl (lbl j .addCoeff))
  | .mulCopy => copyLenStmt X Tmp Acc (lbl j .mulCopy) (lbl j .mulBack)
  | .mulBack => moveStmt Tmp X (lbl j .mulBack) (lbl j .mulLoop)
  | .addCoeff =>
      let nxt := if h : j.1 + 1 < p.natDegree + 1
        then lbl ⟨j.1 + 1, h⟩ .toMul else done
      pushManyStmt (p.coeff (p.natDegree - j.1)) Acc nxt

def eval_horner_mulLoop (p : Polynomial ℕ) {X Acc MulTmp Tmp : K_h}
    (hXA : X ≠ Acc) (hXM : X ≠ MulTmp) (hXT : X ≠ Tmp)
    (hAM : Acc ≠ MulTmp) (hAT : Acc ≠ Tmp) (hMT : MulTmp ≠ Tmp)
    (lbl : Fin (p.natDegree + 1) → HornerStage → Λ_h) (done : Λ_h)
    (j : Fin (p.natDegree + 1))
    (hprog : ∀ st, prog (lbl j st) = hornerStmt p X Acc MulTmp Tmp lbl done j st)
    (e : σ_e) (vs : tm.σ) (Ss : ∀ k : tm.K, List (tm.Γ k)) :
    ∀ (k : ℕ) (ms : List Bool) (r : Option Bool) (Sh : K_h → List Bool),
      Sh MulTmp = ms → ms.length = k → Sh Tmp = [] →
      EvalsToInTime (mkHostTM tm k₀ k₁ main initS retOf prog).step (mkHostCfg (lbl j .mulLoop) r e vs Sh Ss)
        (some (mkHostCfg (lbl j .addCoeff) none e vs
          (Function.update (Function.update Sh MulTmp [])
            Acc (List.replicate (k * (Sh X).length) true ++ Sh Acc)) Ss))
        (k * (2 * (Sh X).length + 3) + 1)
  | 0, [], r, Sh, hM, _, hT => by
    apply evalsToInTime_mono _ (show 1 ≤ 0 * (2 * (Sh X).length + 3) + 1 by omega)
    apply evalsToInTime_step
    apply host_step_eq; rw [hprog .mulLoop]
    simp only [hornerStmt, TM2.stepAux, combineStk_inl, hM, List.head?_nil, List.tail_nil,
      Option.isSome_none, cond_false, update_combineStk_inl, mkHostCfg, Nat.zero_mul,
      List.replicate_zero, List.nil_append]
    congr 2
    funext x
    by_cases hxA : x = Acc
    · subst hxA; simp [Function.update, hAM]
    · by_cases hxM : x = MulTmp
      · subst hxM; simp [Function.update, hxA, hM]
      · simp [Function.update, hxA, hxM]
  | 0, _ :: _, _, _, _, hlen, _ => by simp at hlen
  | k + 1, [], _, _, _, hlen, _ => by simp at hlen
  | k + 1, b :: mt, r, Sh, hM, hlen, hT => by
    set Sh1 := Function.update Sh MulTmp mt
    have h1 : (mkHostTM tm k₀ k₁ main initS retOf prog).step (mkHostCfg (lbl j .mulLoop) r e vs Sh Ss) =
        some (mkHostCfg (lbl j .mulCopy) (some b) e vs Sh1 Ss) := by
      apply host_step_eq; rw [hprog .mulLoop]
      simp [hornerStmt, TM2.stepAux, hM, update_combineStk_inl, mkHostCfg, Sh1]
    have hX1 : Sh1 X = Sh X := by simp [Sh1, hXM]
    have hT1 : Sh1 Tmp = [] := by simp [Sh1, hMT.symm, hT]
    have hA1 : Sh1 Acc = Sh Acc := by simp [Sh1, hAM]
    have h2 := eval_copyLen (k₀ := k₀) (k₁ := k₁) (main := main) (initS := initS) (retOf := retOf)
      hXT hXA hAT.symm (lbl j .mulCopy) (lbl j .mulBack)
      (hprog .mulCopy) e vs Ss (Sh X) (some b) Sh1 hX1
    set Sh2 := Function.update (Function.update (Function.update Sh1 X [])
      Tmp ((Sh X).reverse ++ Sh1 Tmp)) Acc (List.replicate (Sh X).length true ++ Sh1 Acc)
    have h3 := eval_move (k₀ := k₀) (k₁ := k₁) (main := main) (initS := initS) (retOf := retOf)
      hXT.symm (lbl j .mulBack) (lbl j .mulLoop)
      (hprog .mulBack) e vs Ss (Sh X).reverse none Sh2 (by simp [Sh2, hT1, hAT.symm])
    set Sh3 := Function.update (Function.update Sh2 Tmp []) X ((Sh X).reverse.reverse ++ Sh2 X)
    have hSh3 : Sh3 = Function.update (Function.update Sh MulTmp mt)
        Acc (List.replicate (Sh X).length true ++ Sh Acc) := by
      funext x
      by_cases hxA : x = Acc
      · subst hxA; simp [Sh3, Sh2, Sh1, hXA.symm, hAT, hAM]
      · by_cases hxX : x = X
        · subst hxX; simp [Sh3, Sh2, Sh1, hXA, hXM, hXT, hAT]
        · by_cases hxT : x = Tmp
          · subst hxT; simp [Sh3, Sh2, Sh1, hxA, hxX, hMT.symm, hT]
          · by_cases hxM : x = MulTmp
            · subst hxM; simp [Sh3, Sh2, Sh1, hxA, hxX, hxT]
            · simp [Sh3, Sh2, Sh1, hxA, hxX, hxT, hxM]
    rw [hSh3] at h3
    set Sh3' := Function.update (Function.update Sh MulTmp mt)
      Acc (List.replicate (Sh X).length true ++ Sh Acc)
    have h4 := eval_horner_mulLoop p hXA hXM hXT hAM hAT hMT lbl done j hprog e vs Ss
      k mt none Sh3' (by simp [Sh3', hAM.symm]) (by simp at hlen; omega)
      (by simp [Sh3', hAT.symm, hMT.symm, hT])
    have hX3 : Sh3' X = Sh X := by simp [Sh3', hXA, hXM]
    rw [hX3] at h4
    have hFinal : Function.update (Function.update Sh3' MulTmp [])
        Acc (List.replicate (k * (Sh X).length) true ++ Sh3' Acc) =
        Function.update (Function.update Sh MulTmp [])
          Acc (List.replicate ((k + 1) * (Sh X).length) true ++ Sh Acc) := by
      funext x
      by_cases hxA : x = Acc
      · subst hxA
        simp only [Function.update_self, Sh3', Nat.succ_mul]
        rw [List.replicate_add, List.append_assoc]
      · by_cases hxM : x = MulTmp
        · subst hxM; simp [Sh3', hxA]
        · simp [Sh3', hxA, hxM]
    rw [hFinal] at h4
    have h12 := EvalsToInTime.trans _ _ _ _ _ _ (evalsToInTime_step h1) h2
    have h123 := EvalsToInTime.trans _ _ _ _ _ _ h12 h3
    exact evalsToInTime_trans_le h123 h4 (by
      simp only [List.length_reverse]
      have : (k + 1) * (2 * (Sh X).length + 3) + 1 =
          ((Sh X).length + 1 + ((Sh X).length + 1 + 1)) + (k * (2 * (Sh X).length + 3) + 1) := by ring
      omega)

def eval_horner_from (p : Polynomial ℕ) {X Acc MulTmp Tmp : K_h}
    (hXA : X ≠ Acc) (hXM : X ≠ MulTmp) (hXT : X ≠ Tmp)
    (hAM : Acc ≠ MulTmp) (hAT : Acc ≠ Tmp) (hMT : MulTmp ≠ Tmp)
    (lbl : Fin (p.natDegree + 1) → HornerStage → Λ_h) (done : Λ_h)
    (hprog : ∀ j st, prog (lbl j st) = hornerStmt p X Acc MulTmp Tmp lbl done j st)
    (e : σ_e) (vs : tm.σ) (Ss : ∀ k : tm.K, List (tm.Γ k)) :
    ∀ (rem : ℕ) (hrem : rem ≤ p.natDegree + 1) (r : Option Bool) (Sh : K_h → List Bool),
      Sh Acc = List.replicate (hornerVal p (Sh X).length (p.natDegree + 1 - rem)) true →
      Sh MulTmp = [] → Sh Tmp = [] →
      ∀ (hpos : 0 < rem),
      EvalsToInTime (mkHostTM tm k₀ k₁ main initS retOf prog).step
        (mkHostCfg (lbl ⟨p.natDegree + 1 - rem, by omega⟩ .toMul) r e vs Sh Ss)
        (some (mkHostCfg done none e vs
          (Function.update Sh Acc (List.replicate (p.eval (Sh X).length) true)) Ss))
        (rem * (p.eval ((Sh X).length + 1) * (2 * (Sh X).length + 4) + 3))
  | 0, _, _, _, _, _, _, hpos => by omega
  | rem' + 1, hrem, r, Sh, hAcc, hM, hT, _ => by
    set jVal := p.natDegree + 1 - (rem' + 1)
    set j : Fin (p.natDegree + 1) := ⟨jVal, by omega⟩
    set m := (Sh X).length
    set v := hornerVal p m jVal
    have h1 := eval_move (k₀ := k₀) (k₁ := k₁) (main := main) (initS := initS) (retOf := retOf)
      hAM (lbl j .toMul) (lbl j .mulLoop) (hprog j .toMul) e vs Ss
      (List.replicate v true) r Sh hAcc
    set Sh1 := Function.update (Function.update Sh Acc [])
      MulTmp ((List.replicate v true).reverse ++ Sh MulTmp)
    have hSh1M : Sh1 MulTmp = List.replicate v true := by simp [Sh1, hM]
    have hSh1X : Sh1 X = Sh X := by simp [Sh1, hXA, hXM]
    have hSh1T : Sh1 Tmp = [] := by simp [Sh1, hAT.symm, hMT.symm, hT]
    have hSh1A : Sh1 Acc = [] := by simp [Sh1, hAM]
    have h2 := eval_horner_mulLoop (k₀ := k₀) (k₁ := k₁) (main := main) (initS := initS) (retOf := retOf)
      p hXA hXM hXT hAM hAT hMT lbl done j (hprog j) e vs Ss
      v (List.replicate v true) none Sh1 hSh1M (by simp) hSh1T
    rw [hSh1X] at h2
    set Sh2 := Function.update (Function.update Sh1 MulTmp [])
      Acc (List.replicate (v * m) true ++ Sh1 Acc)
    set c := p.coeff (p.natDegree - jVal)
    set nxt := if h : jVal + 1 < p.natDegree + 1 then lbl ⟨jVal + 1, h⟩ .toMul else done
    have h3 := eval_pushMany (k₀ := k₀) (k₁ := k₁) (main := main) (initS := initS) (retOf := retOf)
      c Acc (lbl j .addCoeff) nxt (hprog j .addCoeff) none e vs Sh2 Ss
    set Sh3 := Function.update Sh2 Acc (List.replicate c true ++ Sh2 Acc)
    have hSh3 : Sh3 = Function.update Sh Acc (List.replicate (hornerVal p m (jVal + 1)) true) := by
      funext x
      by_cases hxA : x = Acc
      · subst hxA
        simp only [Function.update_self, Sh3, Sh2, hSh1A, List.append_nil, hornerVal, v, c]
        rw [add_comm, List.replicate_add]
      · by_cases hxM : x = MulTmp
        · subst hxM; simp [Sh3, Sh2, Sh1, hxA, hM]
        · simp [Sh3, Sh2, Sh1, hxA, hxM]
    rw [hSh3] at h3
    have hv_le : v ≤ p.eval (m + 1) := hornerVal_le p m jVal (by omega)
    have hstep_bound : (List.replicate v true).length + 1 + (v * (2 * m + 3) + 1) + 1 ≤
        p.eval (m + 1) * (2 * m + 4) + 3 := by
      simp only [List.length_replicate]
      have hmul : v * (2 * m + 4) ≤ p.eval (m + 1) * (2 * m + 4) :=
        Nat.mul_le_mul_right _ hv_le
      nlinarith
    have h123 := evalsToInTime_trans_le
      (evalsToInTime_trans_le h1 h2 le_rfl) h3 hstep_bound
    cases rem' with
    | zero =>
      have hnotlt : ¬ (jVal + 1 < p.natDegree + 1) := by omega
      have hnxt : nxt = done := dif_neg hnotlt
      have hfin : hornerVal p m (jVal + 1) = p.eval m := by
        rw [show jVal + 1 = p.natDegree + 1 by omega]
        exact hornerVal_final p m
      rw [hnxt, hfin] at h123
      exact evalsToInTime_mono h123 (by simp)
    | succ rem'' =>
      have hlt : jVal + 1 < p.natDegree + 1 := by omega
      have hnxt : nxt = lbl ⟨p.natDegree + 1 - (rem'' + 1), by omega⟩ .toMul := by
        dsimp only [nxt]
        rw [dif_pos hlt]
        congr 1; ext; dsimp only [jVal]; omega
      rw [hnxt] at h123
      set Sh3' := Function.update Sh Acc (List.replicate (hornerVal p m (jVal + 1)) true)
      have hX3' : (Sh3' X).length = m := by simp [Sh3', hXA, m]
      have h4 := eval_horner_from p hXA hXM hXT hAM hAT hMT lbl done hprog e vs Ss
        (rem'' + 1) (by omega) none Sh3'
        (by rw [hX3']; simp [Sh3', show p.natDegree + 1 - (rem'' + 1) = jVal + 1 by omega])
        (by simp [Sh3', hAM.symm, hM])
        (by simp [Sh3', hAT.symm, hT])
        (Nat.succ_pos rem'')
      rw [hX3', update_same_host] at h4
      exact evalsToInTime_trans_le h123 h4 (by
        have : (rem'' + 1 + 1) * (p.eval (m + 1) * (2 * m + 4) + 3) =
            (p.eval (m + 1) * (2 * m + 4) + 3) +
              (rem'' + 1) * (p.eval (m + 1) * (2 * m + 4) + 3) := by ring
        omega)

def eval_horner (p : Polynomial ℕ) {X Acc MulTmp Tmp : K_h}
    (hXA : X ≠ Acc) (hXM : X ≠ MulTmp) (hXT : X ≠ Tmp)
    (hAM : Acc ≠ MulTmp) (hAT : Acc ≠ Tmp) (hMT : MulTmp ≠ Tmp)
    (lbl : Fin (p.natDegree + 1) → HornerStage → Λ_h) (done : Λ_h)
    (hprog : ∀ j st, prog (lbl j st) = hornerStmt p X Acc MulTmp Tmp lbl done j st)
    (r : Option Bool) (e : σ_e) (vs : tm.σ)
    (Sh : K_h → List Bool) (Ss : ∀ k : tm.K, List (tm.Γ k))
    (hAcc : Sh Acc = []) (hM : Sh MulTmp = []) (hT : Sh Tmp = []) :
    EvalsToInTime (mkHostTM tm k₀ k₁ main initS retOf prog).step (mkHostCfg (lbl ⟨0, Nat.succ_pos _⟩ .toMul) r e vs Sh Ss)
      (some (mkHostCfg done none e vs
        (Function.update Sh Acc (List.replicate (p.eval (Sh X).length) true)) Ss))
      ((p.natDegree + 1) * (p.eval ((Sh X).length + 1) * (2 * (Sh X).length + 4) + 3)) := by
  have h := eval_horner_from (k₀ := k₀) (k₁ := k₁) (main := main) (initS := initS) (retOf := retOf)
    p hXA hXM hXT hAM hAT hMT lbl done hprog e vs Ss
    (p.natDegree + 1) le_rfl r Sh
    (by simp [hornerVal, hAcc]) hM hT (Nat.succ_pos _)
  simpa only [Nat.sub_self] using h

end HostLemmas

/- ## Section 5: PrefixL and Proof that PrefixL ∈ NP -/

noncomputable def PrefixL (p q : Polynomial ℕ) (V : List Bool × List Bool × List Bool → Bool) :
    DecisionProblem := fun s =>
  @decide (∃ x y pref, decodeTriple s = some (x, y, pref) ∧
    y.length ≤ p.eval x.length ∧
    ∃ suf : List Bool, (pref ++ suf).length ≤ q.eval x.length ∧ V (x, y, pref ++ suf) = true)
    (Classical.propDecidable _)

def R_pref (p q : Polynomial ℕ) (V : List Bool × List Bool × List Bool → Bool) :
    List Bool × List Bool → Bool
  | (s, suf) =>
    match decodeTriple s with
    | none => false
    | some (x, y, pref) =>
      if y.length ≤ p.eval x.length ∧ (pref ++ suf).length ≤ q.eval x.length then
        V (x, y, pref ++ suf)
      else false

lemma prefixL_iff_exists_R_pref (p q : Polynomial ℕ)
    (V : List Bool × List Bool × List Bool → Bool) (s : List Bool) :
    PrefixL p q V s = true ↔
      ∃ suf : List Bool, suf.length ≤ q.eval s.length ∧ R_pref p q V (s, suf) = true := by
  unfold PrefixL
  rw [@decide_eq_true_iff _ (Classical.propDecidable _)]
  constructor
  · rintro ⟨x, y, pref, hdec, hy, suf, hz, hV⟩
    have hx : x.length ≤ s.length := decodeTriple_length_x_le hdec
    have hsuf : suf.length ≤ q.eval s.length := by
      calc suf.length ≤ (pref ++ suf).length := by simp
        _ ≤ q.eval x.length := hz
        _ ≤ q.eval s.length := poly_eval_mono q hx
    refine ⟨suf, hsuf, ?_⟩
    unfold R_pref
    simp only [hdec, hy, hz, and_self, ↓reduceIte, hV]
  · rintro ⟨suf, _, hR⟩
    unfold R_pref at hR
    dsimp only at hR
    cases hdec : decodeTriple s with
    | none => simp [hdec] at hR
    | some tr =>
      rcases tr with ⟨x, y, pref⟩
      rw [hdec] at hR
      dsimp only at hR
      split_ifs at hR with hcond
      · exact ⟨x, y, pref, rfl, hcond.1, suf, hcond.2, hR⟩

inductive PrefK : Type
  | inp | s | suf | x | y | pref | acc | mulTmp | tmp
  deriving DecidableEq

instance : Fintype PrefK where
  elems := {.inp, .s, .suf, .x, .y, .pref, .acc, .mulTmp, .tmp}
  complete k := by cases k <;> simp

inductive PrefL (dp dq : ℕ) : Type
  | parseS | revS | parseSuf | revSuf
  | undelX | revX | undelY | revY | undelP | revP | clearS
  | hornerP (j : Fin (dp + 1)) (st : HornerStage)
  | cmpY | restY | clearAcc1
  | hornerQ (j : Fin (dq + 1)) (st : HornerStage)
  | revPref1 | catPref | cmpZ | restZ | clearAcc2
  | loadZ1 | loadZ2 | loadY0 | loadY1 | loadY2 | loadX0 | loadX1 | loadX2
  | callV | afterV
  | failPush
  | cleanS | cleanSuf | cleanX | cleanY | cleanPref | cleanAcc | cleanMul | cleanTmp | doHalt
  deriving DecidableEq

def prefLToSum (dp dq : ℕ) :
    PrefL dp dq → Fin 39 ⊕ (Fin (dp + 1) × HornerStage) ⊕ (Fin (dq + 1) × HornerStage)
  | .parseS => .inl 0 | .revS => .inl 1 | .parseSuf => .inl 2 | .revSuf => .inl 3
  | .undelX => .inl 4 | .revX => .inl 5 | .undelY => .inl 6 | .revY => .inl 7
  | .undelP => .inl 8 | .revP => .inl 9 | .clearS => .inl 10
  | .cmpY => .inl 11 | .restY => .inl 12 | .clearAcc1 => .inl 13
  | .revPref1 => .inl 14 | .catPref => .inl 15 | .cmpZ => .inl 16 | .restZ => .inl 17
  | .clearAcc2 => .inl 18 | .loadZ1 => .inl 19 | .loadZ2 => .inl 20 | .loadY0 => .inl 21
  | .loadY1 => .inl 22 | .loadY2 => .inl 23 | .loadX0 => .inl 24 | .loadX1 => .inl 25
  | .loadX2 => .inl 26 | .callV => .inl 27 | .afterV => .inl 28 | .failPush => .inl 29
  | .cleanS => .inl 30 | .cleanSuf => .inl 31 | .cleanX => .inl 32 | .cleanY => .inl 33
  | .cleanPref => .inl 34 | .cleanAcc => .inl 35 | .cleanMul => .inl 36 | .cleanTmp => .inl 37
  | .doHalt => .inl 38
  | .hornerP j st => .inr (.inl (j, st))
  | .hornerQ j st => .inr (.inr (j, st))

def prefLOfSum (dp dq : ℕ) :
    Fin 39 ⊕ (Fin (dp + 1) × HornerStage) ⊕ (Fin (dq + 1) × HornerStage) → PrefL dp dq
  | .inl ⟨0, _⟩ => .parseS | .inl ⟨1, _⟩ => .revS | .inl ⟨2, _⟩ => .parseSuf | .inl ⟨3, _⟩ => .revSuf
  | .inl ⟨4, _⟩ => .undelX | .inl ⟨5, _⟩ => .revX | .inl ⟨6, _⟩ => .undelY | .inl ⟨7, _⟩ => .revY
  | .inl ⟨8, _⟩ => .undelP | .inl ⟨9, _⟩ => .revP | .inl ⟨10, _⟩ => .clearS
  | .inl ⟨11, _⟩ => .cmpY | .inl ⟨12, _⟩ => .restY | .inl ⟨13, _⟩ => .clearAcc1
  | .inl ⟨14, _⟩ => .revPref1 | .inl ⟨15, _⟩ => .catPref | .inl ⟨16, _⟩ => .cmpZ | .inl ⟨17, _⟩ => .restZ
  | .inl ⟨18, _⟩ => .clearAcc2 | .inl ⟨19, _⟩ => .loadZ1 | .inl ⟨20, _⟩ => .loadZ2 | .inl ⟨21, _⟩ => .loadY0
  | .inl ⟨22, _⟩ => .loadY1 | .inl ⟨23, _⟩ => .loadY2 | .inl ⟨24, _⟩ => .loadX0 | .inl ⟨25, _⟩ => .loadX1
  | .inl ⟨26, _⟩ => .loadX2 | .inl ⟨27, _⟩ => .callV | .inl ⟨28, _⟩ => .afterV | .inl ⟨29, _⟩ => .failPush
  | .inl ⟨30, _⟩ => .cleanS | .inl ⟨31, _⟩ => .cleanSuf | .inl ⟨32, _⟩ => .cleanX | .inl ⟨33, _⟩ => .cleanY
  | .inl ⟨34, _⟩ => .cleanPref | .inl ⟨35, _⟩ => .cleanAcc | .inl ⟨36, _⟩ => .cleanMul | .inl ⟨37, _⟩ => .cleanTmp
  | .inl ⟨38, _⟩ => .doHalt
  | .inl ⟨_ + 39, h⟩ => absurd h (by omega)
  | .inr (.inl (j, st)) => .hornerP j st
  | .inr (.inr (j, st)) => .hornerQ j st

instance (dp dq : ℕ) : Fintype (PrefL dp dq) :=
  Fintype.ofEquiv _
    { toFun := prefLOfSum dp dq
      invFun := prefLToSum dp dq
      left_inv := fun x => by
        rcases x with ⟨n, hn⟩ | (⟨j, st⟩ | ⟨j, st⟩)
        · interval_cases n <;> rfl
        · rfl
        · rfl
      right_inv := fun l => by cases l <;> rfl }

def prefProg (p q : Polynomial ℕ) {V : List Bool × List Bool × List Bool → Bool}
    (hV : TM2ComputableInPolyTime (BitstringEncoding.bitEncode (α := List Bool × List Bool × List Bool))
      (BitstringEncoding.bitEncode (α := Bool)) V) :
    PrefL p.natDegree q.natDegree → HostStmt PrefK (PrefL p.natDegree q.natDegree) Unit hV.tm
  | .parseS => parseDelimBitListStmt .inp .tmp .parseS .revS
  | .revS => moveStmt .tmp .s .revS .parseSuf
  | .parseSuf => parseBitListStmt .inp .tmp .parseSuf .revSuf
  | .revSuf => moveStmt .tmp .suf .revSuf .undelX
  | .undelX => undelimitStmt .s .tmp .undelX .revX .failPush
  | .revX => moveStmt .tmp .x .revX .undelY
  | .undelY => undelimitStmt .s .tmp .undelY .revY .failPush
  | .revY => moveStmt .tmp .y .revY .undelP
  | .undelP => undelimitStmt .s .tmp .undelP .revP .failPush
  | .revP => moveStmt .tmp .pref .revP .clearS
  | .clearS => clearStmt .s .clearS (.hornerP ⟨0, Nat.succ_pos _⟩ .toMul)
  | .hornerP j st => hornerStmt p .x .acc .mulTmp .tmp PrefL.hornerP .cmpY j st
  | .cmpY => cmpLenStmt .y .acc .tmp .cmpY .restY .failPush
  | .restY => moveStmt .tmp .y .restY .clearAcc1
  | .clearAcc1 => clearStmt .acc .clearAcc1 (.hornerQ ⟨0, Nat.succ_pos _⟩ .toMul)
  | .hornerQ j st => hornerStmt q .x .acc .mulTmp .tmp PrefL.hornerQ .revPref1 j st
  | .revPref1 => moveStmt .pref .tmp .revPref1 .catPref
  | .catPref => moveStmt .tmp .suf .catPref .cmpZ
  | .cmpZ => cmpLenStmt .suf .acc .tmp .cmpZ .restZ .failPush
  | .restZ => moveStmt .tmp .suf .restZ .clearAcc2
  | .clearAcc2 => clearStmt .acc .clearAcc2 .loadZ1
  | .loadZ1 => moveStmt .suf .tmp .loadZ1 .loadZ2
  | .loadZ2 => encodeListToSubStmt hV.inputAlphabet .tmp .suf .loadZ2 .loadY0
  | .loadY0 => .push (Sum.inr hV.tm.k₀) (fun _ => hV.inputAlphabet.invFun false)
      (.goto fun _ => Sum.inl .loadY1)
  | .loadY1 => moveStmt .y .tmp .loadY1 .loadY2
  | .loadY2 => encodeDelimListToSubStmt hV.inputAlphabet .tmp .y .loadY2 .loadX0
  | .loadX0 => .push (Sum.inr hV.tm.k₀) (fun _ => hV.inputAlphabet.invFun false)
      (.goto fun _ => Sum.inl .loadX1)
  | .loadX1 => moveStmt .x .tmp .loadX1 .loadX2
  | .loadX2 => encodeDelimListToSubStmt hV.inputAlphabet .tmp .x .loadX2 .callV
  | .callV => .goto fun _ => Sum.inr hV.tm.main
  | .afterV =>
      .pop (Sum.inr hV.tm.k₁)
        (fun s o => ((o.map hV.outputAlphabet.toFun, ()), s.2)) <|
      .push (Sum.inl .inp) (fun s => s.1.1.getD false)
        (.goto fun _ => Sum.inl .cleanS)
  | .failPush => .push (Sum.inl .inp) (fun _ => false) (.goto fun _ => Sum.inl .cleanS)
  | .cleanS => clearStmt .s .cleanS .cleanSuf
  | .cleanSuf => clearStmt .suf .cleanSuf .cleanX
  | .cleanX => clearStmt .x .cleanX .cleanY
  | .cleanY => clearStmt .y .cleanY .cleanPref
  | .cleanPref => clearStmt .pref .cleanPref .cleanAcc
  | .cleanAcc => clearStmt .acc .cleanAcc .cleanMul
  | .cleanMul => clearStmt .mulTmp .cleanMul .cleanTmp
  | .cleanTmp => clearStmt .tmp .cleanTmp .doHalt
  | .doHalt => .load (fun s => ((none, ()), s.2)) .halt

abbrev prefTM (p q : Polynomial ℕ) {V : List Bool × List Bool × List Bool → Bool}
    (hV : TM2ComputableInPolyTime (BitstringEncoding.bitEncode (α := List Bool × List Bool × List Bool))
      (BitstringEncoding.bitEncode (α := Bool)) V) : FinTM2 :=
  mkHostTM hV.tm PrefK.inp PrefK.inp (PrefL.parseS (dp := p.natDegree) (dq := q.natDegree))
    (none, ()) (fun _ => .afterV) (prefProg p q hV)

/-- Cleanup chain: starting from `.cleanS` with `.inp = [res]` and empty subroutine stacks,
clears all scratch stacks and halts in `haltList` with `[res]`. -/
def prefTM_clean (p q : Polynomial ℕ) {V : List Bool × List Bool × List Bool → Bool}
    (hV : TM2ComputableInPolyTime (BitstringEncoding.bitEncode (α := List Bool × List Bool × List Bool))
      (BitstringEncoding.bitEncode (α := Bool)) V)
    (res : Bool) (r : Option Bool) (Sh : PrefK → List Bool) (hInp : Sh .inp = [res]) :
    EvalsToInTime (prefTM p q hV).step
      (mkHostCfg (PrefL.cleanS (dp := p.natDegree) (dq := q.natDegree)) r () hV.tm.initialState
        Sh (fun _ => []))
      (some (haltList (prefTM p q hV) [res]))
      ((Sh .s).length + (Sh .suf).length + (Sh .x).length + (Sh .y).length +
        (Sh .pref).length + (Sh .acc).length + (Sh .mulTmp).length + (Sh .tmp).length + 9) := by
  let M := prefTM p q hV
  have h1 := eval_clear (k₀ := PrefK.inp) (k₁ := PrefK.inp) (main := PrefL.parseS)
    (initS := (none, ())) (retOf := fun _ => .afterV) (prog := prefProg p q hV)
    .s .cleanS .cleanSuf rfl () hV.tm.initialState (fun _ => []) (Sh .s) r Sh rfl
  set Sh1 := Function.update Sh .s []
  have h2 := eval_clear (k₀ := PrefK.inp) (k₁ := PrefK.inp) (main := PrefL.parseS)
    (initS := (none, ())) (retOf := fun _ => .afterV) (prog := prefProg p q hV)
    .suf .cleanSuf .cleanX rfl () hV.tm.initialState (fun _ => []) (Sh1 .suf) none Sh1 rfl
  set Sh2 := Function.update Sh1 .suf []
  have h3 := eval_clear (k₀ := PrefK.inp) (k₁ := PrefK.inp) (main := PrefL.parseS)
    (initS := (none, ())) (retOf := fun _ => .afterV) (prog := prefProg p q hV)
    .x .cleanX .cleanY rfl () hV.tm.initialState (fun _ => []) (Sh2 .x) none Sh2 rfl
  set Sh3 := Function.update Sh2 .x []
  have h4 := eval_clear (k₀ := PrefK.inp) (k₁ := PrefK.inp) (main := PrefL.parseS)
    (initS := (none, ())) (retOf := fun _ => .afterV) (prog := prefProg p q hV)
    .y .cleanY .cleanPref rfl () hV.tm.initialState (fun _ => []) (Sh3 .y) none Sh3 rfl
  set Sh4 := Function.update Sh3 .y []
  have h5 := eval_clear (k₀ := PrefK.inp) (k₁ := PrefK.inp) (main := PrefL.parseS)
    (initS := (none, ())) (retOf := fun _ => .afterV) (prog := prefProg p q hV)
    .pref .cleanPref .cleanAcc rfl () hV.tm.initialState (fun _ => []) (Sh4 .pref) none Sh4 rfl
  set Sh5 := Function.update Sh4 .pref []
  have h6 := eval_clear (k₀ := PrefK.inp) (k₁ := PrefK.inp) (main := PrefL.parseS)
    (initS := (none, ())) (retOf := fun _ => .afterV) (prog := prefProg p q hV)
    .acc .cleanAcc .cleanMul rfl () hV.tm.initialState (fun _ => []) (Sh5 .acc) none Sh5 rfl
  set Sh6 := Function.update Sh5 .acc []
  have h7 := eval_clear (k₀ := PrefK.inp) (k₁ := PrefK.inp) (main := PrefL.parseS)
    (initS := (none, ())) (retOf := fun _ => .afterV) (prog := prefProg p q hV)
    .mulTmp .cleanMul .cleanTmp rfl () hV.tm.initialState (fun _ => []) (Sh6 .mulTmp) none Sh6 rfl
  set Sh7 := Function.update Sh6 .mulTmp []
  have h8 := eval_clear (k₀ := PrefK.inp) (k₁ := PrefK.inp) (main := PrefL.parseS)
    (initS := (none, ())) (retOf := fun _ => .afterV) (prog := prefProg p q hV)
    .tmp .cleanTmp .doHalt rfl () hV.tm.initialState (fun _ => []) (Sh7 .tmp) none Sh7 rfl
  set Sh8 := Function.update Sh7 .tmp []
  have hHalt : (prefTM p q hV).step
      (mkHostCfg (PrefL.doHalt (dp := p.natDegree) (dq := q.natDegree)) none () hV.tm.initialState
        Sh8 (fun _ => [])) = some (haltList (prefTM p q hV) [res]) := by
    apply host_step_eq (k₀ := PrefK.inp) (k₁ := PrefK.inp) (main := PrefL.parseS)
      (initS := (none, ())) (retOf := fun _ => .afterV) (prog := prefProg p q hV)
    simp only [prefProg, TM2.stepAux, haltList, prefTM, mkHostTM]
    congr 1
    funext k
    cases k with
    | inl hk =>
      cases hk <;> simp [combineStk, Sh8, Sh7, Sh6, Sh5, Sh4, Sh3, Sh2, Sh1, hInp]
      rfl
    | inr hk => simp [combineStk]
  have h9 := evalsToInTime_step hHalt
  have ha := EvalsToInTime.trans _ _ _ _ _ _ h1 h2
  have hb := EvalsToInTime.trans _ _ _ _ _ _ ha h3
  have hc := EvalsToInTime.trans _ _ _ _ _ _ hb h4
  have hd := EvalsToInTime.trans _ _ _ _ _ _ hc h5
  have he := EvalsToInTime.trans _ _ _ _ _ _ hd h6
  have hf := EvalsToInTime.trans _ _ _ _ _ _ he h7
  have hg := EvalsToInTime.trans _ _ _ _ _ _ hf h8
  have hh := EvalsToInTime.trans _ _ _ _ _ _ hg h9
  have hSh1 : Sh1 .suf = Sh .suf := by simp [Sh1]
  have hSh2 : Sh2 .x = Sh .x := by simp [Sh2, Sh1]
  have hSh3 : Sh3 .y = Sh .y := by simp [Sh3, Sh2, Sh1]
  have hSh4 : Sh4 .pref = Sh .pref := by simp [Sh4, Sh3, Sh2, Sh1]
  have hSh5 : Sh5 .acc = Sh .acc := by simp [Sh5, Sh4, Sh3, Sh2, Sh1]
  have hSh6 : Sh6 .mulTmp = Sh .mulTmp := by simp [Sh6, Sh5, Sh4, Sh3, Sh2, Sh1]
  have hSh7 : Sh7 .tmp = Sh .tmp := by simp [Sh7, Sh6, Sh5, Sh4, Sh3, Sh2, Sh1]
  exact evalsToInTime_mono hh (by rw [hSh1, hSh2, hSh3, hSh4, hSh5, hSh6, hSh7]; omega)

/-- Helper for jumping from `.failPush` (with `.inp = []`) to `haltList _ [false]`. -/
def prefTM_fail (p q : Polynomial ℕ) {V : List Bool × List Bool × List Bool → Bool}
    (hV : TM2ComputableInPolyTime (BitstringEncoding.bitEncode (α := List Bool × List Bool × List Bool))
      (BitstringEncoding.bitEncode (α := Bool)) V)
    (r : Option Bool) (Sh : PrefK → List Bool) (hInp : Sh .inp = []) :
    EvalsToInTime (prefTM p q hV).step
      (mkHostCfg (PrefL.failPush (dp := p.natDegree) (dq := q.natDegree)) r () hV.tm.initialState
        Sh (fun _ => []))
      (some (haltList (prefTM p q hV) [false]))
      ((Sh .s).length + (Sh .suf).length + (Sh .x).length + (Sh .y).length +
        (Sh .pref).length + (Sh .acc).length + (Sh .mulTmp).length + (Sh .tmp).length + 10) := by
  set Sh1 := Function.update Sh .inp [false]
  have h1 : (prefTM p q hV).step
      (mkHostCfg (PrefL.failPush (dp := p.natDegree) (dq := q.natDegree)) r () hV.tm.initialState
        Sh (fun _ => [])) =
      some (mkHostCfg .cleanS r () hV.tm.initialState Sh1 (fun _ => [])) := by
    apply host_step_eq (k₀ := PrefK.inp) (k₁ := PrefK.inp) (main := PrefL.parseS)
      (initS := (none, ())) (retOf := fun _ => .afterV) (prog := prefProg p q hV)
    simp [prefProg, TM2.stepAux, hInp, update_combineStk_inl, mkHostCfg, Sh1]
  have h2 := prefTM_clean p q hV false r Sh1 (by simp [Sh1])
  exact evalsToInTime_trans_le (evalsToInTime_step h1) h2 (by simp [Sh1]; omega)

/-- Polynomial time bound for `prefTM`. -/
noncomputable def prefTimePoly (p q : Polynomial ℕ) (tV : Polynomial ℕ) : Polynomial ℕ :=
  let X := (Polynomial.X : Polynomial ℕ)
  let P1 := p.comp (X + 1)
  let Q1 := q.comp (X + 1)
  let TV := tV.comp (Polynomial.C 18 * X + Polynomial.C 2)
  Polynomial.C (p.natDegree + 1) * (P1 * (Polynomial.C 2 * X + Polynomial.C 4) + Polynomial.C 3) +
  Polynomial.C (q.natDegree + 1) * (Q1 * (Polynomial.C 2 * X + Polynomial.C 4) + Polynomial.C 3) +
  Polynomial.C 4 * P1 + Polynomial.C 4 * Q1 + TV + Polynomial.C 100 * X + Polynomial.C 100

lemma eval_prefTimePoly (p q tV : Polynomial ℕ) (N : ℕ) :
    (prefTimePoly p q tV).eval N =
      (p.natDegree + 1) * (p.eval (N + 1) * (2 * N + 4) + 3) +
      (q.natDegree + 1) * (q.eval (N + 1) * (2 * N + 4) + 3) +
      4 * p.eval (N + 1) + 4 * q.eval (N + 1) + tV.eval (18 * N + 2) + 100 * N + 100 := by
  unfold prefTimePoly
  simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_C,
    Polynomial.eval_X]

/-- Phase 1 of `prefTM`: parse `bitEncode (sIn, sufIn)` from `.inp` into `.s` and `.suf`. -/
def prefTM_parse (p q : Polynomial ℕ) {V : List Bool × List Bool × List Bool → Bool}
    (hV : TM2ComputableInPolyTime (BitstringEncoding.bitEncode (α := List Bool × List Bool × List Bool))
      (BitstringEncoding.bitEncode (α := Bool)) V)
    (sIn sufIn : List Bool) :
    EvalsToInTime (prefTM p q hV).step
      (initList (prefTM p q hV) (BitstringEncoding.bitEncode (sIn, sufIn)))
      (some (mkHostCfg (PrefL.undelX (dp := p.natDegree) (dq := q.natDegree)) none ()
        hV.tm.initialState (fun k => match k with | .s => sIn | .suf => sufIn | _ => []) (fun _ => [])))
      (2 * sIn.length + 2 * sufIn.length + 4) := by
  set Sh0 : PrefK → List Bool := fun k => if k = .inp then BitstringEncoding.bitEncode (sIn, sufIn) else []
  have hInit : initList (prefTM p q hV) (BitstringEncoding.bitEncode (sIn, sufIn)) =
      mkHostCfg (PrefL.parseS (dp := p.natDegree) (dq := q.natDegree)) none () hV.tm.initialState
        Sh0 (fun _ => []) := by
    unfold initList prefTM mkHostTM mkHostCfg
    congr 1
    funext k
    cases k with
    | inl hk => by_cases h : hk = .inp <;> simp [combineStk, Sh0, h]
    | inr hk => simp [combineStk]
  rw [hInit]
  have hp1 := eval_parseDelimBitList (k₀ := PrefK.inp) (k₁ := PrefK.inp) (main := PrefL.parseS)
    (initS := (none, ())) (retOf := fun _ => .afterV) (prog := prefProg p q hV)
    (by decide : PrefK.inp ≠ PrefK.tmp) .parseS .revS rfl () hV.tm.initialState (fun _ => [])
    sIn (BitstringEncoding.bitEncode sufIn) none Sh0 (by simp [Sh0, bitEncode_prod])
  set Sh1 := Function.update (Function.update Sh0 .inp (BitstringEncoding.bitEncode sufIn))
    .tmp (sIn.reverse ++ Sh0 .tmp)
  have hp2 := eval_move (k₀ := PrefK.inp) (k₁ := PrefK.inp) (main := PrefL.parseS)
    (initS := (none, ())) (retOf := fun _ => .afterV) (prog := prefProg p q hV)
    (by decide : PrefK.tmp ≠ PrefK.s) .revS .parseSuf rfl () hV.tm.initialState (fun _ => [])
    sIn.reverse (some false) Sh1 (by simp [Sh1, Sh0])
  set Sh2 := Function.update (Function.update Sh1 .tmp []) .s (sIn.reverse.reverse ++ Sh1 .s)
  have hp3 := eval_parseBitList (k₀ := PrefK.inp) (k₁ := PrefK.inp) (main := PrefL.parseS)
    (initS := (none, ())) (retOf := fun _ => .afterV) (prog := prefProg p q hV)
    (by decide : PrefK.inp ≠ PrefK.tmp) .parseSuf .revSuf rfl () hV.tm.initialState (fun _ => [])
    sufIn none Sh2 (by simp [Sh2, Sh1])
  set Sh3 := Function.update (Function.update Sh2 .inp []) .tmp (sufIn.reverse ++ Sh2 .tmp)
  have hp4 := eval_move (k₀ := PrefK.inp) (k₁ := PrefK.inp) (main := PrefL.parseS)
    (initS := (none, ())) (retOf := fun _ => .afterV) (prog := prefProg p q hV)
    (by decide : PrefK.tmp ≠ PrefK.suf) .revSuf .undelX rfl () hV.tm.initialState (fun _ => [])
    sufIn.reverse none Sh3 (by simp [Sh3, Sh2])
  set Sh4 := Function.update (Function.update Sh3 .tmp []) .suf (sufIn.reverse.reverse ++ Sh3 .suf)
  have hSh4_eq : Sh4 = fun k => match k with | .s => sIn | .suf => sufIn | _ => [] := by
    funext k; cases k <;> simp [Sh4, Sh3, Sh2, Sh1, Sh0]
  rw [hSh4_eq] at hp4
  have hAll := EvalsToInTime.trans _ _ _ _ _ _
    (EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _ hp1 hp2) hp3) hp4
  exact evalsToInTime_mono hAll (by simp; omega)

/-- Phase 5 of `prefTM`: load `bitEncode (x, y, z)` onto `tmV.k₀`, call `tmV`, write result, and halt. -/
def prefTM_callV_and_halt (p q : Polynomial ℕ) {V : List Bool × List Bool × List Bool → Bool}
    (hV : TM2ComputableInPolyTime (BitstringEncoding.bitEncode (α := List Bool × List Bool × List Bool))
      (BitstringEncoding.bitEncode (α := Bool)) V)
    (x y z : List Bool) :
    EvalsToInTime (prefTM p q hV).step
      (mkHostCfg (PrefL.loadZ1 (dp := p.natDegree) (dq := q.natDegree)) none () hV.tm.initialState
        (fun k => match k with | .suf => z | .x => x | .y => y | _ => []) (fun _ => []))
      (some (haltList (prefTM p q hV) [V (x, y, z)]))
      (3 * x.length + 3 * y.length + 3 * z.length + 19 +
        hV.time.eval (BitstringEncoding.bitEncode (x, y, z)).length) := by
  set ShH : PrefK → List Bool := fun k => match k with | .suf => z | .x => x | .y => y | _ => []
  have hlZ1 := eval_move (k₀ := PrefK.inp) (k₁ := PrefK.inp) (main := PrefL.parseS)
    (initS := (none, ())) (retOf := fun _ => .afterV) (prog := prefProg p q hV)
    (by decide : PrefK.suf ≠ PrefK.tmp) .loadZ1 .loadZ2 rfl () hV.tm.initialState
    (fun _ => []) z none ShH rfl
  set Sh20 := Function.update (Function.update ShH .suf []) .tmp (z.reverse ++ ShH .tmp)
  have hlZ2 := eval_encodeListToSub (k₀ := PrefK.inp) (k₁ := PrefK.inp) (main := PrefL.parseS)
    (initS := (none, ())) (retOf := fun _ => .afterV) (prog := prefProg p q hV)
    hV.inputAlphabet (by decide : PrefK.tmp ≠ PrefK.suf) .loadZ2 .loadY0 rfl ()
    hV.tm.initialState z.reverse none Sh20 (fun _ => []) (by simp [Sh20, ShH])
  set Sh21 := Function.update (Function.update Sh20 .tmp []) .suf (z.reverse.reverse ++ Sh20 .suf)
  set Ss1 : ∀ k : hV.tm.K, List (hV.tm.Γ k) :=
    @Function.update hV.tm.K (fun k => List (hV.tm.Γ k)) hV.tm.kDecidableEq
      (fun _ => []) hV.tm.k₀ ((BitstringEncoding.bitEncode z.reverse.reverse).map hV.inputAlphabet.invFun ++ [])
  have hSh21_eq : Sh21 = ShH := by funext k; cases k <;> simp [Sh21, Sh20, ShH]
  rw [hSh21_eq] at hlZ2
  set Ss1' : ∀ k : hV.tm.K, List (hV.tm.Γ k) :=
    subInitStk hV.tm (hV.inputAlphabet.invFun false :: (BitstringEncoding.bitEncode z).map hV.inputAlphabet.invFun)
  have hlY0 : (prefTM p q hV).step (mkHostCfg .loadY0 none () hV.tm.initialState ShH Ss1) =
      some (mkHostCfg .loadY1 none () hV.tm.initialState ShH Ss1') := by
    apply host_step_eq (k₀ := PrefK.inp) (k₁ := PrefK.inp) (main := PrefL.parseS)
      (initS := (none, ())) (retOf := fun _ => .afterV) (prog := prefProg p q hV)
    simp only [prefProg, TM2.stepAux, combineStk_inr, update_combineStk_inr, mkHostCfg]
    congr 1
    funext k
    cases k with
    | inl hk => rfl
    | inr hk =>
      simp only [combineStk_inr, Ss1', subInitStk_eq_update]
      by_cases h : hk = hV.tm.k₀
      · subst h; simp [Ss1]
      · simp [Function.update, Ss1, h]
  have hlY1 := eval_move (k₀ := PrefK.inp) (k₁ := PrefK.inp) (main := PrefL.parseS)
    (initS := (none, ())) (retOf := fun _ => .afterV) (prog := prefProg p q hV)
    (by decide : PrefK.y ≠ PrefK.tmp) .loadY1 .loadY2 rfl () hV.tm.initialState Ss1' y none ShH rfl
  set Sh22 := Function.update (Function.update ShH .y []) .tmp (y.reverse ++ ShH .tmp)
  have hlY2 := eval_encodeDelimListToSub (k₀ := PrefK.inp) (k₁ := PrefK.inp) (main := PrefL.parseS)
    (initS := (none, ())) (retOf := fun _ => .afterV) (prog := prefProg p q hV)
    hV.inputAlphabet (by decide : PrefK.tmp ≠ PrefK.y) .loadY2 .loadX0 rfl ()
    hV.tm.initialState y.reverse none Sh22 Ss1' (by simp [Sh22, ShH])
  set Sh23 := Function.update (Function.update Sh22 .tmp []) .y (y.reverse.reverse ++ Sh22 .y)
  have hSh23_eq : Sh23 = ShH := by funext k; cases k <;> simp [Sh23, Sh22, ShH]
  rw [hSh23_eq] at hlY2
  set Ss2 : ∀ k : hV.tm.K, List (hV.tm.Γ k) :=
    @Function.update hV.tm.K (fun k => List (hV.tm.Γ k)) hV.tm.kDecidableEq
      Ss1' hV.tm.k₀ ((delimBitPrefix y.reverse.reverse).map hV.inputAlphabet.invFun ++ Ss1' hV.tm.k₀)
  set Ss2' : ∀ k : hV.tm.K, List (hV.tm.Γ k) :=
    subInitStk hV.tm (hV.inputAlphabet.invFun false ::
      (BitstringEncoding.delimit (BitstringEncoding.bitEncode y) ++
        BitstringEncoding.bitEncode z).map hV.inputAlphabet.invFun)
  have hlX0 : (prefTM p q hV).step (mkHostCfg .loadX0 none () hV.tm.initialState ShH Ss2) =
      some (mkHostCfg .loadX1 none () hV.tm.initialState ShH Ss2') := by
    apply host_step_eq (k₀ := PrefK.inp) (k₁ := PrefK.inp) (main := PrefL.parseS)
      (initS := (none, ())) (retOf := fun _ => .afterV) (prog := prefProg p q hV)
    simp only [prefProg, TM2.stepAux, combineStk_inr, update_combineStk_inr, mkHostCfg]
    congr 1
    funext k
    cases k with
    | inl hk => rfl
    | inr hk =>
      simp only [combineStk_inr, Ss2', subInitStk_eq_update]
      by_cases h : hk = hV.tm.k₀
      · subst h
        simp only [Function.update_self, Ss2, Ss1', subInitStk_eq_update, List.reverse_reverse,
          List.map_append]
        rw [← delimBitPrefix_append_false y, List.map_append, List.map_singleton,
          List.append_assoc, List.singleton_append]
      · simp [Function.update, Ss2, Ss1', subInitStk_eq_update, h]
  have hlX1 := eval_move (k₀ := PrefK.inp) (k₁ := PrefK.inp) (main := PrefL.parseS)
    (initS := (none, ())) (retOf := fun _ => .afterV) (prog := prefProg p q hV)
    (by decide : PrefK.x ≠ PrefK.tmp) .loadX1 .loadX2 rfl () hV.tm.initialState Ss2' x none ShH rfl
  set Sh24 := Function.update (Function.update ShH .x []) .tmp (x.reverse ++ ShH .tmp)
  have hlX2 := eval_encodeDelimListToSub (k₀ := PrefK.inp) (k₁ := PrefK.inp) (main := PrefL.parseS)
    (initS := (none, ())) (retOf := fun _ => .afterV) (prog := prefProg p q hV)
    hV.inputAlphabet (by decide : PrefK.tmp ≠ PrefK.x) .loadX2 .callV rfl ()
    hV.tm.initialState x.reverse none Sh24 Ss2' (by simp [Sh24, ShH])
  set Sh25 := Function.update (Function.update Sh24 .tmp []) .x (x.reverse.reverse ++ Sh24 .x)
  have hSh25_eq : Sh25 = ShH := by funext k; cases k <;> simp [Sh25, Sh24, ShH]
  set Ss3 : ∀ k : hV.tm.K, List (hV.tm.Γ k) :=
    @Function.update hV.tm.K (fun k => List (hV.tm.Γ k)) hV.tm.kDecidableEq
      Ss2' hV.tm.k₀ ((delimBitPrefix x.reverse.reverse).map hV.inputAlphabet.invFun ++ Ss2' hV.tm.k₀)
  have hSs3_eq : Ss3 = subInitStk hV.tm ((BitstringEncoding.bitEncode (x, y, z)).map hV.inputAlphabet.invFun) := by
    rw [subInitStk_eq_update]
    funext k
    by_cases hk : k = hV.tm.k₀
    · subst hk
      simp only [Function.update_self, Ss3, Ss2', subInitStk_eq_update, List.reverse_reverse,
        bitEncode_prod, List.map_append]
      rw [← delimBitPrefix_append_false x, List.map_append, List.map_singleton,
        List.append_assoc, List.singleton_append]
    · simp [Function.update, Ss3, Ss2', subInitStk_eq_update, hk]
  rw [hSh25_eq, hSs3_eq] at hlX2
  have hCallStep : (prefTM p q hV).step
      (mkHostCfg .callV none () hV.tm.initialState ShH
        (subInitStk hV.tm ((BitstringEncoding.bitEncode (x, y, z)).map hV.inputAlphabet.invFun))) =
      some ⟨some (Sum.inr hV.tm.main), ((none, ()), hV.tm.initialState),
        combineStk ShH (subInitStk hV.tm ((BitstringEncoding.bitEncode (x, y, z)).map hV.inputAlphabet.invFun))⟩ := by
    apply host_step_eq (k₀ := PrefK.inp) (k₁ := PrefK.inp) (main := PrefL.parseS)
      (initS := (none, ())) (retOf := fun _ => .afterV) (prog := prefProg p q hV)
    rfl
  have hSub := hostTM_run_sub hV.tm PrefK.inp PrefK.inp
    (PrefL.parseS (dp := p.natDegree) (dq := q.natDegree)) (none, ()) (fun _ => .afterV)
    (prefProg p q hV) (none, ()) ShH (hV.outputsFun (x, y, z))
  set ShOut := Function.update ShH .inp [V (x, y, z)]
  have hAfterV : (prefTM p q hV).step
      (mkHostCfg .afterV none () hV.tm.initialState ShH
        (subHaltStk hV.tm ((BitstringEncoding.bitEncode (V (x, y, z))).map hV.outputAlphabet.invFun))) =
      some (mkHostCfg .cleanS (some (V (x, y, z))) () hV.tm.initialState ShOut (fun _ => [])) := by
    apply host_step_eq (k₀ := PrefK.inp) (k₁ := PrefK.inp) (main := PrefL.parseS)
      (initS := (none, ())) (retOf := fun _ => .afterV) (prog := prefProg p q hV)
    rw [subHaltStk_eq_update]
    simp only [prefProg, TM2.stepAux, combineStk_inr, Function.update_self,
      bitEncode_bool, List.map_singleton, List.head?_cons, Option.map_some,
      List.tail_cons, update_combineStk_inr, combineStk_inl,
      Option.getD_some, update_combineStk_inl, mkHostCfg]
    congr 1
    · simp [hV.outputAlphabet.right_inv]
    · funext k
      cases k with
      | inl hk => cases hk <;> simp [combineStk, ShOut, ShH]
      | inr hk =>
        by_cases h : hk = hV.tm.k₁
        · subst h; simp [combineStk, Function.update]
        · simp [combineStk, Function.update, h]
  have hClean := prefTM_clean p q hV (V (x, y, z)) (some (V (x, y, z))) ShOut (by simp [ShOut])
  have hc1 := EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _ hlZ1 hlZ2) (evalsToInTime_step hlY0)
  have hc2 := EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _ hc1 hlY1) hlY2) (evalsToInTime_step hlX0)
  have hc3 := EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _ hc2 hlX1) hlX2) (evalsToInTime_step hCallStep)
  have hc4 := EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _ hc3 hSub) (evalsToInTime_step hAfterV)) hClean
  refine evalsToInTime_mono hc4 ?_
  simp only [ShOut, ShH, List.length_reverse, List.length_nil,
    Function.update_of_ne (by decide : PrefK.s ≠ PrefK.inp),
    Function.update_of_ne (by decide : PrefK.suf ≠ PrefK.inp),
    Function.update_of_ne (by decide : PrefK.x ≠ PrefK.inp),
    Function.update_of_ne (by decide : PrefK.y ≠ PrefK.inp),
    Function.update_of_ne (by decide : PrefK.pref ≠ PrefK.inp),
    Function.update_of_ne (by decide : PrefK.acc ≠ PrefK.inp),
    Function.update_of_ne (by decide : PrefK.mulTmp ≠ PrefK.inp),
    Function.update_of_ne (by decide : PrefK.tmp ≠ PrefK.inp)]
  omega

/-- Full execution proof for `prefTM`: computes `R_pref p q V` in `prefTimePoly` steps. -/
noncomputable def prefTM_outputs (p q : Polynomial ℕ) {V : List Bool × List Bool × List Bool → Bool}
    (hV : TM2ComputableInPolyTime (BitstringEncoding.bitEncode (α := List Bool × List Bool × List Bool))
      (BitstringEncoding.bitEncode (α := Bool)) V)
    (a : List Bool × List Bool) :
    TM2OutputsInTime (prefTM p q hV)
      (BitstringEncoding.bitEncode a)
      (some (BitstringEncoding.bitEncode (R_pref p q V a)))
      ((prefTimePoly p q hV.time).eval (BitstringEncoding.bitEncode a).length) := by
  rcases a with ⟨sIn, sufIn⟩
  set N := (BitstringEncoding.bitEncode (sIn, sufIn)).length
  have hN : N = 6 * sIn.length + 3 * sufIn.length + 1 := length_bitEncode_pair sIn sufIn
  have hsLe : sIn.length ≤ N := by omega
  have hsufLe : sufIn.length ≤ N := by omega
  unfold TM2OutputsInTime
  set ShA : PrefK → List Bool := fun k => match k with | .s => sIn | .suf => sufIn | _ => []
  have hParse := prefTM_parse p q hV sIn sufIn
  -- Phase 2: decodeTriple sIn (3 calls to undelimit)
  cases hu1 : BitstringEncoding.undelimit sIn with
  | none =>
    have hR : R_pref p q V (sIn, sufIn) = false := by simp [R_pref, decodeTriple, hu1]
    rw [hR, bitEncode_bool]
    obtain ⟨ShF, ⟨⟨hpres, hlenS, hlenT⟩, hf1⟩⟩ :=
      eval_undelimit_fail (k₀ := PrefK.inp) (k₁ := PrefK.inp) (main := PrefL.parseS)
        (initS := (none, ())) (retOf := fun _ => .afterV) (prog := prefProg p q hV)
        (by decide : PrefK.s ≠ PrefK.tmp) .undelX .revX .failPush rfl () hV.tm.initialState
        (fun _ => []) sIn none ShA rfl hu1
    have hf2 := prefTM_fail p q hV none ShF (by rw [hpres .inp (by decide) (by decide)])
    have hAll := EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _ hParse hf1) hf2
    refine evalsToInTime_mono hAll ?_
    rw [eval_prefTimePoly]
    have hSuf : ShF .suf = sufIn := hpres .suf (by decide) (by decide)
    have hX : ShF .x = [] := hpres .x (by decide) (by decide)
    have hY : ShF .y = [] := hpres .y (by decide) (by decide)
    have hP : ShF .pref = [] := hpres .pref (by decide) (by decide)
    have hAcc : ShF .acc = [] := hpres .acc (by decide) (by decide)
    have hMul : ShF .mulTmp = [] := hpres .mulTmp (by decide) (by decide)
    have hT0 : ShA .tmp = [] := rfl
    rw [hSuf, hX, hY, hP, hAcc, hMul]
    rw [hT0] at hlenT
    simp only [List.length_nil] at hlenT ⊢
    omega
  | some p1 =>
    rcases p1 with ⟨x, r1⟩
    have hxlen : 2 * x.length + 1 + r1.length = sIn.length := undelimit_length_le sIn x r1 hu1
    have hux := eval_undelimit_ok (k₀ := PrefK.inp) (k₁ := PrefK.inp) (main := PrefL.parseS)
      (initS := (none, ())) (retOf := fun _ => .afterV) (prog := prefProg p q hV)
      (by decide : PrefK.s ≠ PrefK.tmp) .undelX .revX .failPush rfl () hV.tm.initialState
      (fun _ => []) sIn x r1 none ShA rfl hu1
    set Sh5 := Function.update (Function.update ShA .s r1) .tmp (x.reverse ++ ShA .tmp)
    have hrx := eval_move (k₀ := PrefK.inp) (k₁ := PrefK.inp) (main := PrefL.parseS)
      (initS := (none, ())) (retOf := fun _ => .afterV) (prog := prefProg p q hV)
      (by decide : PrefK.tmp ≠ PrefK.x) .revX .undelY rfl () hV.tm.initialState (fun _ => [])
      x.reverse (some false) Sh5 (by simp [Sh5, ShA])
    set Sh6 := Function.update (Function.update Sh5 .tmp []) .x (x.reverse.reverse ++ Sh5 .x)
    have hSh6_eq : Sh6 = fun k => match k with | .s => r1 | .suf => sufIn | .x => x | _ => [] := by
      funext k; cases k <;> simp [Sh6, Sh5, ShA]
    rw [hSh6_eq] at hrx
    set ShB : PrefK → List Bool := fun k => match k with | .s => r1 | .suf => sufIn | .x => x | _ => []
    have hToY := evalsToInTime_mono
      (EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _ hParse hux) hrx)
      (m₂ := 2 * sIn.length + 2 * sufIn.length + 2 * x.length + 6) (by simp; omega)
    cases hu2 : BitstringEncoding.undelimit r1 with
    | none =>
      have hR : R_pref p q V (sIn, sufIn) = false := by simp [R_pref, decodeTriple, hu1, hu2]
      rw [hR, bitEncode_bool]
      obtain ⟨ShF, ⟨⟨hpres, hlenS, hlenT⟩, hf1⟩⟩ :=
        eval_undelimit_fail (k₀ := PrefK.inp) (k₁ := PrefK.inp) (main := PrefL.parseS)
          (initS := (none, ())) (retOf := fun _ => .afterV) (prog := prefProg p q hV)
          (by decide : PrefK.s ≠ PrefK.tmp) .undelY .revY .failPush rfl () hV.tm.initialState
          (fun _ => []) r1 none ShB rfl hu2
      have hf2 := prefTM_fail p q hV none ShF (by rw [hpres .inp (by decide) (by decide)])
      have hAll := EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _ hToY hf1) hf2
      refine evalsToInTime_mono hAll ?_
      rw [eval_prefTimePoly]
      have hSuf : ShF .suf = sufIn := hpres .suf (by decide) (by decide)
      have hX : ShF .x = x := hpres .x (by decide) (by decide)
      have hY : ShF .y = [] := hpres .y (by decide) (by decide)
      have hP : ShF .pref = [] := hpres .pref (by decide) (by decide)
      have hAcc : ShF .acc = [] := hpres .acc (by decide) (by decide)
      have hMul : ShF .mulTmp = [] := hpres .mulTmp (by decide) (by decide)
      have hT0 : ShB .tmp = [] := rfl
      rw [hSuf, hX, hY, hP, hAcc, hMul]
      rw [hT0] at hlenT
      simp only [List.length_nil] at hlenT ⊢
      omega
    | some p2 =>
      rcases p2 with ⟨y, r2⟩
      have hylen : 2 * y.length + 1 + r2.length = r1.length := undelimit_length_le r1 y r2 hu2
      have huy := eval_undelimit_ok (k₀ := PrefK.inp) (k₁ := PrefK.inp) (main := PrefL.parseS)
        (initS := (none, ())) (retOf := fun _ => .afterV) (prog := prefProg p q hV)
        (by decide : PrefK.s ≠ PrefK.tmp) .undelY .revY .failPush rfl () hV.tm.initialState
        (fun _ => []) r1 y r2 none ShB rfl hu2
      set Sh7 := Function.update (Function.update ShB .s r2) .tmp (y.reverse ++ ShB .tmp)
      have hry := eval_move (k₀ := PrefK.inp) (k₁ := PrefK.inp) (main := PrefL.parseS)
        (initS := (none, ())) (retOf := fun _ => .afterV) (prog := prefProg p q hV)
        (by decide : PrefK.tmp ≠ PrefK.y) .revY .undelP rfl () hV.tm.initialState (fun _ => [])
        y.reverse (some false) Sh7 (by simp [Sh7, ShB])
      set Sh8 := Function.update (Function.update Sh7 .tmp []) .y (y.reverse.reverse ++ Sh7 .y)
      have hSh8_eq : Sh8 = fun k => match k with | .s => r2 | .suf => sufIn | .x => x | .y => y | _ => [] := by
        funext k; cases k <;> simp [Sh8, Sh7, ShB]
      rw [hSh8_eq] at hry
      set ShC : PrefK → List Bool := fun k => match k with | .s => r2 | .suf => sufIn | .x => x | .y => y | _ => []
      have hToP := evalsToInTime_mono
        (EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _ hToY huy) hry)
        (m₂ := 2 * sIn.length + 2 * sufIn.length + 2 * x.length + 2 * y.length + 8) (by simp; omega)
      cases hu3 : BitstringEncoding.undelimit r2 with
      | none =>
        have hR : R_pref p q V (sIn, sufIn) = false := by simp [R_pref, decodeTriple, hu1, hu2, hu3]
        rw [hR, bitEncode_bool]
        obtain ⟨ShF, ⟨⟨hpres, hlenS, hlenT⟩, hf1⟩⟩ :=
          eval_undelimit_fail (k₀ := PrefK.inp) (k₁ := PrefK.inp) (main := PrefL.parseS)
            (initS := (none, ())) (retOf := fun _ => .afterV) (prog := prefProg p q hV)
            (by decide : PrefK.s ≠ PrefK.tmp) .undelP .revP .failPush rfl () hV.tm.initialState
            (fun _ => []) r2 none ShC rfl hu3
        have hf2 := prefTM_fail p q hV none ShF (by rw [hpres .inp (by decide) (by decide)])
        have hAll := EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _ hToP hf1) hf2
        refine evalsToInTime_mono hAll ?_
        rw [eval_prefTimePoly]
        have hSuf : ShF .suf = sufIn := hpres .suf (by decide) (by decide)
        have hX : ShF .x = x := hpres .x (by decide) (by decide)
        have hY : ShF .y = y := hpres .y (by decide) (by decide)
        have hP : ShF .pref = [] := hpres .pref (by decide) (by decide)
        have hAcc : ShF .acc = [] := hpres .acc (by decide) (by decide)
        have hMul : ShF .mulTmp = [] := hpres .mulTmp (by decide) (by decide)
        have hT0 : ShC .tmp = [] := rfl
        rw [hSuf, hX, hY, hP, hAcc, hMul]
        rw [hT0] at hlenT
        simp only [List.length_nil] at hlenT ⊢
        omega
      | some p3 =>
        rcases p3 with ⟨pref, r3⟩
        have hplen : 2 * pref.length + 1 + r3.length = r2.length := undelimit_length_le r2 pref r3 hu3
        have hdec : decodeTriple sIn = some (x, y, pref) := by simp [decodeTriple, hu1, hu2, hu3]
        have hup := eval_undelimit_ok (k₀ := PrefK.inp) (k₁ := PrefK.inp) (main := PrefL.parseS)
          (initS := (none, ())) (retOf := fun _ => .afterV) (prog := prefProg p q hV)
          (by decide : PrefK.s ≠ PrefK.tmp) .undelP .revP .failPush rfl () hV.tm.initialState
          (fun _ => []) r2 pref r3 none ShC rfl hu3
        set Sh9 := Function.update (Function.update ShC .s r3) .tmp (pref.reverse ++ ShC .tmp)
        have hrp := eval_move (k₀ := PrefK.inp) (k₁ := PrefK.inp) (main := PrefL.parseS)
          (initS := (none, ())) (retOf := fun _ => .afterV) (prog := prefProg p q hV)
          (by decide : PrefK.tmp ≠ PrefK.pref) .revP .clearS rfl () hV.tm.initialState (fun _ => [])
          pref.reverse (some false) Sh9 (by simp [Sh9, ShC])
        set Sh10 := Function.update (Function.update Sh9 .tmp []) .pref (pref.reverse.reverse ++ Sh9 .pref)
        have hclS := eval_clear (k₀ := PrefK.inp) (k₁ := PrefK.inp) (main := PrefL.parseS)
          (initS := (none, ())) (retOf := fun _ => .afterV) (prog := prefProg p q hV)
          .s .clearS (.hornerP ⟨0, Nat.succ_pos _⟩ .toMul) rfl () hV.tm.initialState (fun _ => [])
          r3 none Sh10 (by simp [Sh10, Sh9, ShC])
        set Sh11 := Function.update Sh10 .s []
        have hSh11_eq : Sh11 = fun k => match k with | .suf => sufIn | .x => x | .y => y | .pref => pref | _ => [] := by
          funext k; cases k <;> simp [Sh11, Sh10, Sh9, ShC]
        rw [hSh11_eq] at hclS
        set ShD : PrefK → List Bool := fun k => match k with | .suf => sufIn | .x => x | .y => y | .pref => pref | _ => []
        have hToHP := evalsToInTime_mono
          (EvalsToInTime.trans _ _ _ _ _ _
            (EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _ hToP hup) hrp) hclS)
          (m₂ := 12 * N + 12) (by simp; omega)
        -- Phase 3: Horner evaluation of p.eval x.length
        have hHP := eval_horner (k₀ := PrefK.inp) (k₁ := PrefK.inp) (main := PrefL.parseS)
          (initS := (none, ())) (retOf := fun _ => .afterV) (prog := prefProg p q hV)
          p (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          PrefL.hornerP .cmpY (fun _ _ => rfl) none () hV.tm.initialState ShD (fun _ => [])
          rfl rfl rfl
        set ShE := Function.update ShD .acc (List.replicate (p.eval x.length) true)
        have hpeval : p.eval x.length ≤ p.eval (N + 1) := poly_eval_mono p (by omega)
        have hpeval1 : p.eval (x.length + 1) ≤ p.eval (N + 1) := poly_eval_mono p (by omega)
        have hqeval : q.eval x.length ≤ q.eval (N + 1) := poly_eval_mono q (by omega)
        have hqeval1 : q.eval (x.length + 1) ≤ q.eval (N + 1) := poly_eval_mono q (by omega)
        have hHP_le : (p.natDegree + 1) * (p.eval (x.length + 1) * (2 * x.length + 4) + 3) ≤
            (p.natDegree + 1) * (p.eval (N + 1) * (2 * N + 4) + 3) := by
          apply Nat.mul_le_mul_left; apply Nat.add_le_add_right; exact Nat.mul_le_mul hpeval1 (by omega)
        have hHQ_le : (q.natDegree + 1) * (q.eval (x.length + 1) * (2 * x.length + 4) + 3) ≤
            (q.natDegree + 1) * (q.eval (N + 1) * (2 * N + 4) + 3) := by
          apply Nat.mul_le_mul_left; apply Nat.add_le_add_right; exact Nat.mul_le_mul hqeval1 (by omega)
        have hToCmpY := evalsToInTime_mono (EvalsToInTime.trans _ _ _ _ _ _ hToHP hHP)
          (m₂ := (p.natDegree + 1) * (p.eval (N + 1) * (2 * N + 4) + 3) + 12 * N + 12)
          (by simp only [ShD]; omega)
        by_cases hyCond : y.length ≤ p.eval x.length
        · have hcmpY := eval_cmpLen_le (k₀ := PrefK.inp) (k₁ := PrefK.inp) (main := PrefL.parseS)
            (initS := (none, ())) (retOf := fun _ => .afterV) (prog := prefProg p q hV)
            (by decide : PrefK.y ≠ PrefK.acc) (by decide) (by decide)
            .cmpY .restY .failPush rfl () hV.tm.initialState (fun _ => [])
            y (List.replicate (p.eval x.length) true) none ShE (by simp [ShE, ShD]) (by simp [ShE])
            (by simp [hyCond])
          set Sh12 := Function.update (Function.update (Function.update ShE .y [])
            .tmp (y.reverse ++ ShE .tmp)) .acc ((List.replicate (p.eval x.length) true).drop y.length)
          have hrestY := eval_move (k₀ := PrefK.inp) (k₁ := PrefK.inp) (main := PrefL.parseS)
            (initS := (none, ())) (retOf := fun _ => .afterV) (prog := prefProg p q hV)
            (by decide : PrefK.tmp ≠ PrefK.y) .restY .clearAcc1 rfl () hV.tm.initialState (fun _ => [])
            y.reverse none Sh12 (by simp [Sh12, ShE, ShD])
          set Sh13 := Function.update (Function.update Sh12 .tmp []) .y (y.reverse.reverse ++ Sh12 .y)
          have hclA1 := eval_clear (k₀ := PrefK.inp) (k₁ := PrefK.inp) (main := PrefL.parseS)
            (initS := (none, ())) (retOf := fun _ => .afterV) (prog := prefProg p q hV)
            .acc .clearAcc1 (.hornerQ ⟨0, Nat.succ_pos _⟩ .toMul) rfl () hV.tm.initialState (fun _ => [])
            ((List.replicate (p.eval x.length) true).drop y.length) none Sh13 (by simp [Sh13, Sh12])
          set Sh14 := Function.update Sh13 .acc []
          have hSh14_eq : Sh14 = ShD := by funext k; cases k <;> simp [Sh14, Sh13, Sh12, ShE, ShD]
          rw [hSh14_eq] at hclA1
          have hHQ := eval_horner (k₀ := PrefK.inp) (k₁ := PrefK.inp) (main := PrefL.parseS)
            (initS := (none, ())) (retOf := fun _ => .afterV) (prog := prefProg p q hV)
            q (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            PrefL.hornerQ .revPref1 (fun _ _ => rfl) none () hV.tm.initialState ShD (fun _ => [])
            rfl rfl rfl
          set ShF := Function.update ShD .acc (List.replicate (q.eval x.length) true)
          have hrevP1 := eval_move (k₀ := PrefK.inp) (k₁ := PrefK.inp) (main := PrefL.parseS)
            (initS := (none, ())) (retOf := fun _ => .afterV) (prog := prefProg p q hV)
            (by decide : PrefK.pref ≠ PrefK.tmp) .revPref1 .catPref rfl () hV.tm.initialState
            (fun _ => []) pref none ShF (by simp [ShF, ShD])
          set Sh15 := Function.update (Function.update ShF .pref []) .tmp (pref.reverse ++ ShF .tmp)
          have hcatP := eval_move (k₀ := PrefK.inp) (k₁ := PrefK.inp) (main := PrefL.parseS)
            (initS := (none, ())) (retOf := fun _ => .afterV) (prog := prefProg p q hV)
            (by decide : PrefK.tmp ≠ PrefK.suf) .catPref .cmpZ rfl () hV.tm.initialState
            (fun _ => []) pref.reverse none Sh15 (by simp [Sh15, ShF, ShD])
          set Sh16 := Function.update (Function.update Sh15 .tmp []) .suf (pref.reverse.reverse ++ Sh15 .suf)
          set z := pref ++ sufIn
          have hzLen : z.length ≤ 2 * N := by simp only [z, List.length_append]; omega
          have hSh16_eq : Sh16 = fun k => match k with
              | .suf => z | .x => x | .y => y | .acc => List.replicate (q.eval x.length) true | _ => [] := by
            funext k; cases k <;> simp [Sh16, Sh15, ShF, ShD, z]
          rw [hSh16_eq] at hcatP
          set ShG : PrefK → List Bool := fun k => match k with
              | .suf => z | .x => x | .y => y | .acc => List.replicate (q.eval x.length) true | _ => []
          have hToCmpZ := evalsToInTime_mono
            (EvalsToInTime.trans _ _ _ _ _ _
              (EvalsToInTime.trans _ _ _ _ _ _
                (EvalsToInTime.trans _ _ _ _ _ _
                  (EvalsToInTime.trans _ _ _ _ _ _
                    (EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _ hToCmpY hcmpY) hrestY) hclA1) hHQ) hrevP1) hcatP)
            (m₂ := (p.natDegree + 1) * (p.eval (N + 1) * (2 * N + 4) + 3) +
              (q.natDegree + 1) * (q.eval (N + 1) * (2 * N + 4) + 3) +
              p.eval (N + 1) + 20 * N + 20)
            (by simp only [ShD, List.length_reverse, List.length_drop, List.length_replicate]; omega)
          by_cases hzCond : z.length ≤ q.eval x.length
          · have hR : R_pref p q V (sIn, sufIn) = V (x, y, z) := by
              unfold R_pref
              simp only [hdec, hyCond, show (pref ++ sufIn).length ≤ q.eval x.length from hzCond,
                and_self, ↓reduceIte, z]
            rw [hR, bitEncode_bool]
            have hcmpZ := eval_cmpLen_le (k₀ := PrefK.inp) (k₁ := PrefK.inp) (main := PrefL.parseS)
              (initS := (none, ())) (retOf := fun _ => .afterV) (prog := prefProg p q hV)
              (by decide : PrefK.suf ≠ PrefK.acc) (by decide) (by decide)
              .cmpZ .restZ .failPush rfl () hV.tm.initialState (fun _ => [])
              z (List.replicate (q.eval x.length) true) none ShG rfl rfl (by simp [hzCond])
            set Sh17 := Function.update (Function.update (Function.update ShG .suf [])
              .tmp (z.reverse ++ ShG .tmp)) .acc ((List.replicate (q.eval x.length) true).drop z.length)
            have hrestZ := eval_move (k₀ := PrefK.inp) (k₁ := PrefK.inp) (main := PrefL.parseS)
              (initS := (none, ())) (retOf := fun _ => .afterV) (prog := prefProg p q hV)
              (by decide : PrefK.tmp ≠ PrefK.suf) .restZ .clearAcc2 rfl () hV.tm.initialState
              (fun _ => []) z.reverse none Sh17 (by simp [Sh17, ShG])
            set Sh18 := Function.update (Function.update Sh17 .tmp []) .suf (z.reverse.reverse ++ Sh17 .suf)
            have hclA2 := eval_clear (k₀ := PrefK.inp) (k₁ := PrefK.inp) (main := PrefL.parseS)
              (initS := (none, ())) (retOf := fun _ => .afterV) (prog := prefProg p q hV)
              .acc .clearAcc2 .loadZ1 rfl () hV.tm.initialState (fun _ => [])
              ((List.replicate (q.eval x.length) true).drop z.length) none Sh18 (by simp [Sh18, Sh17])
            set Sh19 := Function.update Sh18 .acc []
            have hSh19_eq : Sh19 = fun k => match k with | .suf => z | .x => x | .y => y | _ => [] := by
              funext k; cases k <;> simp [Sh19, Sh18, Sh17, ShG]
            rw [hSh19_eq] at hclA2
            have hCall := prefTM_callV_and_halt p q hV x y z
            have hAll := EvalsToInTime.trans _ _ _ _ _ _
              (EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _ hToCmpZ hcmpZ) hrestZ) hclA2) hCall
            refine evalsToInTime_mono hAll ?_
            rw [eval_prefTimePoly]
            have hVlen : (BitstringEncoding.bitEncode (x, y, z)).length ≤ 18 * N + 2 := by
              rw [length_bitEncode_triple]; omega
            have hVtime : hV.time.eval (BitstringEncoding.bitEncode (x, y, z)).length ≤
                hV.time.eval (18 * N + 2) := poly_eval_mono hV.time hVlen
            simp only [List.length_reverse, List.length_drop, List.length_replicate]
            omega
          · have hR : R_pref p q V (sIn, sufIn) = false := by
              unfold R_pref
              simp only [hdec, hyCond, show ¬ ((pref ++ sufIn).length ≤ q.eval x.length) from hzCond,
                and_false, ↓reduceIte]
            rw [hR, bitEncode_bool]
            obtain ⟨ShK, ⟨⟨hpres, hlenZ, hAcc0, hlenT⟩, hf1⟩⟩ :=
              eval_cmpLen_gt (k₀ := PrefK.inp) (k₁ := PrefK.inp) (main := PrefL.parseS)
                (initS := (none, ())) (retOf := fun _ => .afterV) (prog := prefProg p q hV)
                (by decide : PrefK.suf ≠ PrefK.acc) (by decide) (by decide)
                .cmpZ .restZ .failPush rfl () hV.tm.initialState (fun _ => [])
                z (List.replicate (q.eval x.length) true) none ShG rfl rfl (by simp; omega)
            have hf2 := prefTM_fail p q hV none ShK
              (by rw [hpres .inp (by decide) (by decide) (by decide)])
            have hAll := EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _ hToCmpZ hf1) hf2
            refine evalsToInTime_mono hAll ?_
            rw [eval_prefTimePoly]
            have hS : ShK .s = [] := hpres .s (by decide) (by decide) (by decide)
            have hX : ShK .x = x := hpres .x (by decide) (by decide) (by decide)
            have hY : ShK .y = y := hpres .y (by decide) (by decide) (by decide)
            have hP : ShK .pref = [] := hpres .pref (by decide) (by decide) (by decide)
            have hM : ShK .mulTmp = [] := hpres .mulTmp (by decide) (by decide) (by decide)
            have hT0 : ShG .tmp = [] := rfl
            rw [hS, hX, hY, hP, hAcc0, hM]
            rw [hT0] at hlenT
            simp only [List.length_replicate, List.length_nil] at hlenT ⊢
            omega
        · have hR : R_pref p q V (sIn, sufIn) = false := by simp [R_pref, hdec, hyCond]
          rw [hR, bitEncode_bool]
          obtain ⟨ShK, ⟨⟨hpres, hlenY, hAcc0, hlenT⟩, hf1⟩⟩ :=
            eval_cmpLen_gt (k₀ := PrefK.inp) (k₁ := PrefK.inp) (main := PrefL.parseS)
              (initS := (none, ())) (retOf := fun _ => .afterV) (prog := prefProg p q hV)
              (by decide : PrefK.y ≠ PrefK.acc) (by decide) (by decide)
              .cmpY .restY .failPush rfl () hV.tm.initialState (fun _ => [])
              y (List.replicate (p.eval x.length) true) none ShE (by simp [ShE, ShD]) (by simp [ShE])
              (by simp; omega)
          have hf2 := prefTM_fail p q hV none ShK
            (by rw [hpres .inp (by decide) (by decide) (by decide)]; simp [ShE, ShD])
          have hAll := EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _ hToCmpY hf1) hf2
          refine evalsToInTime_mono hAll ?_
          rw [eval_prefTimePoly]
          have hS : ShK .s = [] := (hpres .s (by decide) (by decide) (by decide)).trans (by simp [ShE, ShD])
          have hSuf : ShK .suf = sufIn := (hpres .suf (by decide) (by decide) (by decide)).trans (by simp [ShE, ShD])
          have hX : ShK .x = x := (hpres .x (by decide) (by decide) (by decide)).trans (by simp [ShE, ShD])
          have hP : ShK .pref = pref := (hpres .pref (by decide) (by decide) (by decide)).trans (by simp [ShE, ShD])
          have hM : ShK .mulTmp = [] := (hpres .mulTmp (by decide) (by decide) (by decide)).trans (by simp [ShE, ShD])
          have hT0 : ShE .tmp = [] := by simp [ShE, ShD]
          rw [hS, hSuf, hX, hP, hAcc0, hM]
          rw [hT0] at hlenT
          simp only [List.length_replicate, List.length_nil] at hlenT ⊢
          omega

def tm2Outputs_map_id {tm : FinTM2} {inp : List (tm.Γ tm.k₀)} {out : List (tm.Γ tm.k₁)} {t : ℕ}
    (h : TM2OutputsInTime tm inp (some out) t) :
    TM2OutputsInTime tm (inp.map id) (some (out.map id)) t := by
  rw [List.map_id, List.map_id]; exact h

theorem prefixL_mem_NP (p q : Polynomial ℕ) {V : List Bool × List Bool × List Bool → Bool}
    (hV : IsPolyTime V) : PrefixL p q V ∈ NP := by
  obtain ⟨tmV⟩ := hV
  let tmV' : TM2ComputableInPolyTime
      (BitstringEncoding.bitEncode (α := List Bool × List Bool × List Bool))
      (BitstringEncoding.bitEncode (α := Bool)) V := tmV
  refine ⟨q, R_pref p q V, ⟨⟨⟨prefTM p q tmV', Equiv.refl Bool, Equiv.refl Bool⟩,
    prefTimePoly p q tmV'.time, fun a => tm2Outputs_map_id (prefTM_outputs p q tmV' a)⟩⟩,
    prefixL_iff_exists_R_pref p q V⟩

/- ## Section 6: Self-Reduction Verifier `V_sigma` and Proof of `IsPolyTime (V_sigma p q V)` -/

/-- Iterative prefix-extension self-reduction loop using an encoded circuit oracle `w`. -/
def selfReduceAux (p q : Polynomial ℕ) (V : List Bool × List Bool × List Bool → Bool)
    (x w y pref : List Bool) : ℕ → Bool
  | 0 => V (x, y, pref)
  | k + 1 =>
    if V (x, y, pref) then true
    else
      let b := evalEncodedCircuit w (packTriple p q x y (pref ++ [false]))
      selfReduceAux p q V x w y (pref ++ [!b]) k

/-- The Σ₂ᵖ verifier for Karp-Lipton: given `(x, w, y)`, checks `|y| ≤ p(|x|)` and uses `w`
as an encoded circuit for `PrefixL` to find a valid witness `z` of length `≤ q(|x|)`. -/
def V_sigma (p q : Polynomial ℕ) (V : List Bool × List Bool × List Bool → Bool) :
    List Bool × List Bool × List Bool → Bool
  | (x, w, y) =>
    if y.length ≤ p.eval x.length then
      selfReduceAux p q V x w y [] (q.eval x.length)
    else false

/- ### Indexed Wire-Read Primitive `wireGetStmt` -/

section WireGet

variable {K_h Λ_h σ_e : Type} [DecidableEq K_h] [Fintype K_h] [Fintype Λ_h] [Fintype σ_e]
variable {tm : FinTM2}
variable {k₀ k₁ : K_h} {main : Λ_h} {initS : Option Bool × σ_e} {retOf : Option Bool × σ_e → Λ_h}
variable {prog : Λ_h → HostStmt K_h Λ_h σ_e tm}

/-- Pop unary index `takeUnary` from `Circ`, stepping through `Wires` into `Tmp`,
and when `Circ` hits `false` or `[]`, peek `Wires.head?.getD false`, store it via `setVal`,
and jump to `next`. -/
def wireGetStmt (Circ Wires Tmp : K_h) (setVal : σ_e → Bool → σ_e) (self next : Λ_h) :
    HostStmt K_h Λ_h σ_e tm :=
  .pop (Sum.inl Circ) (fun s o => ((o, s.1.2), s.2))
    (.branch (fun s => s.1.1.getD false)
      (.pop (Sum.inl Wires) (fun s o => ((o, s.1.2), s.2))
        (.branch (fun s => s.1.1.isSome)
          (.push (Sum.inl Tmp) (fun s => s.1.1.getD false) (.goto (fun _ => Sum.inl self)))
          (.goto (fun _ => Sum.inl self))))
      (.peek (Sum.inl Wires) (fun s o => ((none, setVal s.1.2 (o.getD false)), s.2))
        (.goto (fun _ => Sum.inl next))))

def eval_wireGet {Circ Wires Tmp : K_h} (hCW : Circ ≠ Wires) (hCT : Circ ≠ Tmp) (hWT : Wires ≠ Tmp)
    (setVal : σ_e → Bool → σ_e) (self next : Λ_h)
    (hprog : prog self = wireGetStmt Circ Wires Tmp setVal self next)
    (e : σ_e) (vs : tm.σ) (Ss : ∀ k : tm.K, List (tm.Γ k)) :
    ∀ (c wires : List Bool) (r : Option Bool) (Sh : K_h → List Bool),
      Sh Circ = c → Sh Wires = wires →
      EvalsToInTime (mkHostTM tm k₀ k₁ main initS retOf prog).step (mkHostCfg self r e vs Sh Ss)
        (some (mkHostCfg next none (setVal e (wires[(takeUnary c).1]?.getD false)) vs
          (Function.update (Function.update (Function.update Sh Circ (takeUnary c).2)
            Wires (wires.drop (takeUnary c).1))
            Tmp ((wires.take (takeUnary c).1).reverse ++ Sh Tmp)) Ss))
        ((takeUnary c).1 + 1)
  | [], wires, r, Sh, hC, hW => by
    apply evalsToInTime_step
    apply host_step_eq; rw [hprog]
    simp only [wireGetStmt, TM2.stepAux, combineStk_inl, hC, List.head?_nil, List.tail_nil,
      Option.getD_none, cond_false, update_combineStk_inl, Function.update_of_ne hCW.symm, hW,
      takeUnary, List.drop_zero, List.take_zero, List.reverse_nil, List.nil_append, mkHostCfg]
    rw [List.head?_eq_getElem?]
    congr 2
    funext k
    by_cases hkT : k = Tmp
    · subst hkT; simp [Function.update, hCT.symm, hWT.symm]
    · by_cases hkW : k = Wires
      · subst hkW; simp [Function.update, hkT, hCW.symm, hW]
      · by_cases hkC : k = Circ
        · subst hkC; simp [Function.update, hkT, hkW]
        · simp [Function.update, hkT, hkW, hkC]
  | false :: rest, wires, r, Sh, hC, hW => by
    apply evalsToInTime_step
    apply host_step_eq; rw [hprog]
    simp only [wireGetStmt, TM2.stepAux, combineStk_inl, hC, List.head?_cons, List.tail_cons,
      Option.getD_some, cond_false, update_combineStk_inl, Function.update_of_ne hCW.symm, hW,
      takeUnary, List.drop_zero, List.take_zero, List.reverse_nil, List.nil_append, mkHostCfg]
    rw [List.head?_eq_getElem?]
    congr 2
    funext k
    by_cases hkT : k = Tmp
    · subst hkT; simp [Function.update, hCT.symm, hWT.symm]
    · by_cases hkW : k = Wires
      · subst hkW; simp [Function.update, hkT, hCW.symm, hW]
      · by_cases hkC : k = Circ
        · subst hkC; simp [Function.update, hkT, hkW]
        · simp [Function.update, hkT, hkW, hkC]
  | true :: rest, [], r, Sh, hC, hW => by
    set Sh1 := Function.update (Function.update Sh Circ rest) Wires []
    have h1 : (mkHostTM tm k₀ k₁ main initS retOf prog).step (mkHostCfg self r e vs Sh Ss) =
        some (mkHostCfg self none e vs Sh1 Ss) := by
      apply host_step_eq; rw [hprog]
      simp [wireGetStmt, TM2.stepAux, hC, hW, update_combineStk_inl, mkHostCfg, Sh1, hCW.symm]
    have h2 := eval_wireGet hCW hCT hWT setVal self next hprog e vs Ss rest [] none Sh1
      (by simp [Sh1, hCW]) (by simp [Sh1])
    have heq : Function.update (Function.update (Function.update Sh1 Circ (takeUnary rest).2)
        Wires ([].drop (takeUnary rest).1))
        Tmp (([].take (takeUnary rest).1).reverse ++ Sh1 Tmp) =
        Function.update (Function.update (Function.update Sh Circ (takeUnary (true :: rest)).2)
          Wires ([].drop (takeUnary (true :: rest)).1))
          Tmp (([].take (takeUnary (true :: rest)).1).reverse ++ Sh Tmp) := by
      funext k
      by_cases hkT : k = Tmp
      · subst hkT; simp [Sh1, hCT.symm, hWT.symm, takeUnary]
      · by_cases hkW : k = Wires
        · subst hkW; simp [Sh1, hkT, takeUnary]
        · by_cases hkC : k = Circ
          · subst hkC; simp [Sh1, hkT, hkW, takeUnary]
          · simp [Sh1, hkT, hkW, hkC]
    have hval : ([][(takeUnary rest).1]? : Option Bool) = [][(takeUnary (true :: rest)).1]? := by
      simp
    rw [heq, hval] at h2
    exact evalsToInTime_trans_le (evalsToInTime_step h1) h2 (by simp [takeUnary]; omega)
  | true :: rest, w :: wt, r, Sh, hC, hW => by
    set Sh1 := Function.update (Function.update (Function.update Sh Circ rest) Wires wt)
      Tmp (w :: Sh Tmp)
    have h1 : (mkHostTM tm k₀ k₁ main initS retOf prog).step (mkHostCfg self r e vs Sh Ss) =
        some (mkHostCfg self (some w) e vs Sh1 Ss) := by
      apply host_step_eq; rw [hprog]
      simp [wireGetStmt, TM2.stepAux, hC, hW, update_combineStk_inl, mkHostCfg, Sh1,
        hCW.symm, hCT.symm, hWT.symm]
    have h2 := eval_wireGet hCW hCT hWT setVal self next hprog e vs Ss rest wt (some w) Sh1
      (by simp [Sh1, hCW, hCT]) (by simp [Sh1, hWT])
    have heq : Function.update (Function.update (Function.update Sh1 Circ (takeUnary rest).2)
        Wires (wt.drop (takeUnary rest).1))
        Tmp ((wt.take (takeUnary rest).1).reverse ++ Sh1 Tmp) =
        Function.update (Function.update (Function.update Sh Circ (takeUnary (true :: rest)).2)
          Wires ((w :: wt).drop (takeUnary (true :: rest)).1))
          Tmp (((w :: wt).take (takeUnary (true :: rest)).1).reverse ++ Sh Tmp) := by
      funext k
      by_cases hkT : k = Tmp
      · subst hkT
        simp [Sh1, takeUnary, List.take_succ_cons, List.reverse_cons, List.append_assoc]
      · by_cases hkW : k = Wires
        · subst hkW; simp [Sh1, hkT, takeUnary]
        · by_cases hkC : k = Circ
          · subst hkC; simp [Sh1, hkT, hkW, takeUnary]
          · simp [Sh1, hkT, hkW, hkC]
    have hval : (wt[(takeUnary rest).1]? : Option Bool) = (w :: wt)[(takeUnary (true :: rest)).1]? := by
      simp [takeUnary]
    rw [heq, hval] at h2
    exact evalsToInTime_trans_le (evalsToInTime_step h1) h2 (by simp [takeUnary]; omega)

end WireGet

lemma takeUnary_sum_le (l : List Bool) : (takeUnary l).1 + (takeUnary l).2.length ≤ l.length := by
  induction l with
  | nil => simp [takeUnary]
  | cons b t ih =>
    cases b with
    | false => simp [takeUnary]
    | true => simp only [takeUnary, List.length_cons]; omega

lemma list_tail_getElem0 (l : List Bool) : l.head?.getD false = l[0]?.getD false := by
  cases l <;> rfl

lemma list_tail_getElem1 (l : List Bool) : l.tail.head?.getD false = l[1]?.getD false := by
  rcases l with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> rfl

lemma list_tail_getElem2 (l : List Bool) : l.tail.tail.head?.getD false = l[2]?.getD false := by
  rcases l with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;> rfl

lemma list_tail_getElem3 (l : List Bool) : l.tail.tail.tail.head?.getD false = l[3]?.getD false := by
  rcases l with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩ <;> rfl

lemma list_tail4_eq_drop4 (l : List Bool) : l.tail.tail.tail.tail = l.drop 4 := by
  rcases l with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩ <;> rfl

lemma delimitPrefix_append_false_bit (pref : List Bool) :
    delimitPrefix pref ++ [true, false, false] = BitstringEncoding.delimit (pref ++ [false]) := by
  rw [← delimitPrefix_append_false, delimitPrefix_append]
  simp [delimitPrefix]

/- ### `sigmaTM` Definition -/

abbrev CircSt := Bool × Bool × Bool × Bool × Bool × Bool

def initCircSt : CircSt := (false, false, false, false, false, false)

def setT00 (e : CircSt) (b : Bool) : CircSt :=
  (b, e.2.1, e.2.2.1, e.2.2.2.1, e.2.2.2.2.1, e.2.2.2.2.2)

def setT01 (e : CircSt) (b : Bool) : CircSt :=
  (e.1, b, e.2.2.1, e.2.2.2.1, e.2.2.2.2.1, e.2.2.2.2.2)

def setT10 (e : CircSt) (b : Bool) : CircSt :=
  (e.1, e.2.1, b, e.2.2.2.1, e.2.2.2.2.1, e.2.2.2.2.2)

def setT11 (e : CircSt) (b : Bool) : CircSt :=
  (e.1, e.2.1, e.2.2.1, b, e.2.2.2.2.1, e.2.2.2.2.2)

def setA (e : CircSt) (b : Bool) : CircSt :=
  (e.1, e.2.1, e.2.2.1, e.2.2.2.1, b, e.2.2.2.2.2)

def setOut (e : CircSt) (b : Bool) : CircSt :=
  (e.1, e.2.1, e.2.2.1, e.2.2.2.1, e.2.2.2.2.1, b)

def setGateOut (e : CircSt) (b : Bool) : CircSt :=
  (e.1, e.2.1, e.2.2.1, e.2.2.2.1, e.2.2.2.2.1,
    evalGateTable e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2.1 b)

inductive SigmaK : Type
  | inp | x | w | y | pref | pRem | qRem | wires | circ | mulTmp | tmp
  deriving DecidableEq

instance : Fintype SigmaK :=
  Fintype.ofEquiv (Fin 11)
    { toFun := fun n => match n.1 with
        | 0 => .inp | 1 => .x | 2 => .w | 3 => .y | 4 => .pref | 5 => .pRem
        | 6 => .qRem | 7 => .wires | 8 => .circ | 9 => .mulTmp | _ => .tmp
      invFun := fun
        | .inp => ⟨0, by decide⟩ | .x => ⟨1, by decide⟩ | .w => ⟨2, by decide⟩
        | .y => ⟨3, by decide⟩ | .pref => ⟨4, by decide⟩ | .pRem => ⟨5, by decide⟩
        | .qRem => ⟨6, by decide⟩ | .wires => ⟨7, by decide⟩ | .circ => ⟨8, by decide⟩
        | .mulTmp => ⟨9, by decide⟩ | .tmp => ⟨10, by decide⟩
      left_inv := fun ⟨n, hn⟩ => by interval_cases n <;> rfl
      right_inv := fun k => by cases k <;> rfl }

inductive SigmaL (dp dq : ℕ) : Type
  | parseX | revX | parseW | revW | parseY | revY
  | hornerP (k : Fin (dp + 1)) (s : HornerStage)
  | cmpY | restY
  | hornerQ (k : Fin (dq + 1)) (s : HornerStage)
  | loopCallV | lvRestPref | lvLoadY0 | lvLoadY1 | lvLoadY2
  | lvLoadX0 | lvLoadX1 | lvLoadX2 | lvExecV | lvAfterV
  | loopDecQ
  | packQ1 | packQ2 | packP1 | packP2 | packPref0 | packPref1 | packPref2
  | packY0 | packY1 | packY2 | packX0 | packX1 | packX2
  | copyW1 | copyW2
  | evLoop | evFinal | evGetA | evRestA | evGetB | evRestB | evApp1 | evApp2 | evApp3
  | evDone | evCleanC | evCleanW | evCleanT
  | fail
  | cleanX | cleanW | cleanY | cleanPref | cleanPRem | cleanQRem
  | cleanWires | cleanCirc | cleanMulTmp | cleanTmp | doHalt
  deriving DecidableEq

def sigmaLToSum (dp dq : ℕ) :
    SigmaL dp dq → Fin 59 ⊕ (Fin (dp + 1) × HornerStage) ⊕ (Fin (dq + 1) × HornerStage)
  | .parseX => Sum.inl ⟨0, by decide⟩ | .revX => Sum.inl ⟨1, by decide⟩
  | .parseW => Sum.inl ⟨2, by decide⟩ | .revW => Sum.inl ⟨3, by decide⟩
  | .parseY => Sum.inl ⟨4, by decide⟩ | .revY => Sum.inl ⟨5, by decide⟩
  | .cmpY => Sum.inl ⟨6, by decide⟩ | .restY => Sum.inl ⟨7, by decide⟩
  | .loopCallV => Sum.inl ⟨8, by decide⟩ | .lvRestPref => Sum.inl ⟨9, by decide⟩
  | .lvLoadY0 => Sum.inl ⟨10, by decide⟩ | .lvLoadY1 => Sum.inl ⟨11, by decide⟩
  | .lvLoadY2 => Sum.inl ⟨12, by decide⟩ | .lvLoadX0 => Sum.inl ⟨13, by decide⟩
  | .lvLoadX1 => Sum.inl ⟨14, by decide⟩ | .lvLoadX2 => Sum.inl ⟨15, by decide⟩
  | .lvExecV => Sum.inl ⟨16, by decide⟩ | .lvAfterV => Sum.inl ⟨17, by decide⟩
  | .loopDecQ => Sum.inl ⟨18, by decide⟩
  | .packQ1 => Sum.inl ⟨19, by decide⟩ | .packQ2 => Sum.inl ⟨20, by decide⟩
  | .packP1 => Sum.inl ⟨21, by decide⟩ | .packP2 => Sum.inl ⟨22, by decide⟩
  | .packPref0 => Sum.inl ⟨23, by decide⟩ | .packPref1 => Sum.inl ⟨24, by decide⟩
  | .packPref2 => Sum.inl ⟨25, by decide⟩ | .packY0 => Sum.inl ⟨26, by decide⟩
  | .packY1 => Sum.inl ⟨27, by decide⟩ | .packY2 => Sum.inl ⟨28, by decide⟩
  | .packX0 => Sum.inl ⟨29, by decide⟩ | .packX1 => Sum.inl ⟨30, by decide⟩
  | .packX2 => Sum.inl ⟨31, by decide⟩
  | .copyW1 => Sum.inl ⟨32, by decide⟩ | .copyW2 => Sum.inl ⟨33, by decide⟩
  | .evLoop => Sum.inl ⟨34, by decide⟩ | .evFinal => Sum.inl ⟨35, by decide⟩
  | .evGetA => Sum.inl ⟨36, by decide⟩ | .evRestA => Sum.inl ⟨37, by decide⟩
  | .evGetB => Sum.inl ⟨38, by decide⟩ | .evRestB => Sum.inl ⟨39, by decide⟩
  | .evApp1 => Sum.inl ⟨40, by decide⟩ | .evApp2 => Sum.inl ⟨41, by decide⟩
  | .evApp3 => Sum.inl ⟨42, by decide⟩ | .evDone => Sum.inl ⟨43, by decide⟩
  | .evCleanC => Sum.inl ⟨44, by decide⟩ | .evCleanW => Sum.inl ⟨45, by decide⟩
  | .evCleanT => Sum.inl ⟨46, by decide⟩ | .fail => Sum.inl ⟨47, by decide⟩
  | .cleanX => Sum.inl ⟨48, by decide⟩ | .cleanW => Sum.inl ⟨49, by decide⟩
  | .cleanY => Sum.inl ⟨50, by decide⟩ | .cleanPref => Sum.inl ⟨51, by decide⟩
  | .cleanPRem => Sum.inl ⟨52, by decide⟩ | .cleanQRem => Sum.inl ⟨53, by decide⟩
  | .cleanWires => Sum.inl ⟨54, by decide⟩ | .cleanCirc => Sum.inl ⟨55, by decide⟩
  | .cleanMulTmp => Sum.inl ⟨56, by decide⟩ | .cleanTmp => Sum.inl ⟨57, by decide⟩
  | .doHalt => Sum.inl ⟨58, by decide⟩
  | .hornerP k s => Sum.inr (Sum.inl (k, s))
  | .hornerQ k s => Sum.inr (Sum.inr (k, s))

def sigmaLOfSum (dp dq : ℕ) :
    Fin 59 ⊕ (Fin (dp + 1) × HornerStage) ⊕ (Fin (dq + 1) × HornerStage) → SigmaL dp dq
  | Sum.inl ⟨n, _⟩ => match n with
    | 0 => .parseX | 1 => .revX | 2 => .parseW | 3 => .revW | 4 => .parseY | 5 => .revY
    | 6 => .cmpY | 7 => .restY | 8 => .loopCallV | 9 => .lvRestPref | 10 => .lvLoadY0
    | 11 => .lvLoadY1 | 12 => .lvLoadY2 | 13 => .lvLoadX0 | 14 => .lvLoadX1 | 15 => .lvLoadX2
    | 16 => .lvExecV | 17 => .lvAfterV | 18 => .loopDecQ | 19 => .packQ1 | 20 => .packQ2
    | 21 => .packP1 | 22 => .packP2 | 23 => .packPref0 | 24 => .packPref1 | 25 => .packPref2
    | 26 => .packY0 | 27 => .packY1 | 28 => .packY2 | 29 => .packX0 | 30 => .packX1
    | 31 => .packX2 | 32 => .copyW1 | 33 => .copyW2 | 34 => .evLoop | 35 => .evFinal
    | 36 => .evGetA | 37 => .evRestA | 38 => .evGetB | 39 => .evRestB | 40 => .evApp1
    | 41 => .evApp2 | 42 => .evApp3 | 43 => .evDone | 44 => .evCleanC | 45 => .evCleanW
    | 46 => .evCleanT | 47 => .fail | 48 => .cleanX | 49 => .cleanW | 50 => .cleanY
    | 51 => .cleanPref | 52 => .cleanPRem | 53 => .cleanQRem | 54 => .cleanWires
    | 55 => .cleanCirc | 56 => .cleanMulTmp | 57 => .cleanTmp | _ => .doHalt
  | Sum.inr (Sum.inl (k, s)) => .hornerP k s
  | Sum.inr (Sum.inr (k, s)) => .hornerQ k s

instance (dp dq : ℕ) : Fintype (SigmaL dp dq) :=
  Fintype.ofEquiv _
    { toFun := sigmaLOfSum dp dq
      invFun := sigmaLToSum dp dq
      left_inv := fun x => by
        rcases x with ⟨n, hn⟩ | ⟨k, s⟩ | ⟨k, s⟩
        · interval_cases n <;> rfl
        · rfl
        · rfl
      right_inv := fun l => by cases l <;> rfl }

def sigmaProg (p q : Polynomial ℕ) {V : List Bool × List Bool × List Bool → Bool}
    (hV : TM2ComputableInPolyTime (BitstringEncoding.bitEncode (α := List Bool × List Bool × List Bool))
      (BitstringEncoding.bitEncode (α := Bool)) V) :
    SigmaL p.natDegree q.natDegree → HostStmt SigmaK (SigmaL p.natDegree q.natDegree) CircSt hV.tm
  | .parseX => parseDelimBitListStmt .inp .tmp .parseX .revX
  | .revX => moveStmt .tmp .x .revX .parseW
  | .parseW => parseDelimBitListStmt .inp .tmp .parseW .revW
  | .revW => moveStmt .tmp .w .revW .parseY
  | .parseY => parseBitListStmt .inp .tmp .parseY .revY
  | .revY => moveStmt .tmp .y .revY (.hornerP ⟨0, Nat.zero_lt_succ _⟩ .toMul)
  | .hornerP k s => hornerStmt p .x .pRem .mulTmp .tmp .hornerP .cmpY k s
  | .cmpY => cmpLenStmt .y .pRem .tmp .cmpY .restY .fail
  | .restY => moveStmt .tmp .y .restY (.hornerQ ⟨0, Nat.zero_lt_succ _⟩ .toMul)
  | .hornerQ k s => hornerStmt q .x .qRem .mulTmp .tmp .hornerQ .loopCallV k s
  | .loopCallV => encodeListToSubStmt hV.inputAlphabet .pref .tmp .loopCallV .lvRestPref
  | .lvRestPref => moveStmt .tmp .pref .lvRestPref .lvLoadY0
  | .lvLoadY0 =>
    .push (Sum.inr hV.tm.k₀) (fun _ => hV.inputAlphabet.invFun false)
      (.goto (fun _ => Sum.inl .lvLoadY1))
  | .lvLoadY1 => moveStmt .y .tmp .lvLoadY1 .lvLoadY2
  | .lvLoadY2 => encodeDelimListToSubStmt hV.inputAlphabet .tmp .y .lvLoadY2 .lvLoadX0
  | .lvLoadX0 =>
    .push (Sum.inr hV.tm.k₀) (fun _ => hV.inputAlphabet.invFun false)
      (.goto (fun _ => Sum.inl .lvLoadX1))
  | .lvLoadX1 => moveStmt .x .tmp .lvLoadX1 .lvLoadX2
  | .lvLoadX2 => encodeDelimListToSubStmt hV.inputAlphabet .tmp .x .lvLoadX2 .lvExecV
  | .lvExecV => .goto (fun _ => Sum.inr hV.tm.main)
  | .lvAfterV =>
    .pop (Sum.inr hV.tm.k₁) (fun s o => ((o.map hV.outputAlphabet.toFun, s.1.2), s.2))
      (.branch (fun s => s.1.1.getD false)
        (.push (Sum.inl .inp) (fun _ => true) (.goto (fun _ => Sum.inl .cleanX)))
        (.goto (fun _ => Sum.inl .loopDecQ)))
  | .loopDecQ =>
    .pop (Sum.inl .qRem) (fun s o => ((o, s.1.2), s.2))
      (.branch (fun s => s.1.1.isSome)
        (.goto (fun _ => Sum.inl .packQ1))
        (.push (Sum.inl .inp) (fun _ => false) (.goto (fun _ => Sum.inl .cleanX))))
  | .packQ1 => pushDupFalseStmt .qRem .tmp .wires .packQ1 .packQ2
  | .packQ2 => moveStmt .tmp .qRem .packQ2 .packP1
  | .packP1 => pushDupFalseStmt .pRem .tmp .wires .packP1 .packP2
  | .packP2 => moveStmt .tmp .pRem .packP2 .packPref0
  | .packPref0 =>
    .push (Sum.inl .wires) (fun _ => false)
      (.push (Sum.inl .wires) (fun _ => false)
        (.push (Sum.inl .wires) (fun _ => true)
          (.goto (fun _ => Sum.inl .packPref1))))
  | .packPref1 => pushDelimitLoopStmt .pref .tmp .wires .packPref1 .packPref2
  | .packPref2 => moveStmt .tmp .pref .packPref2 .packY0
  | .packY0 => .push (Sum.inl .wires) (fun _ => false) (.goto (fun _ => Sum.inl .packY1))
  | .packY1 => moveStmt .y .tmp .packY1 .packY2
  | .packY2 => pushDelimitLoopStmt .tmp .y .wires .packY2 .packX0
  | .packX0 => .push (Sum.inl .wires) (fun _ => false) (.goto (fun _ => Sum.inl .packX1))
  | .packX1 => moveStmt .x .tmp .packX1 .packX2
  | .packX2 => pushDelimitLoopStmt .tmp .x .wires .packX2 .copyW1
  | .copyW1 => moveStmt .w .tmp .copyW1 .copyW2
  | .copyW2 => copyMoveStmt .tmp .w .circ .copyW2 .evLoop
  | .evLoop =>
    .pop (Sum.inl .circ) (fun s o => ((o, s.1.2), s.2))
      (.branch (fun s => s.1.1.isSome)
        (.branch (fun s => s.1.1.getD false)
          (.pop (Sum.inl .circ) (fun s o => ((o, setT00 s.1.2 (o.getD false)), s.2))
            (.pop (Sum.inl .circ) (fun s o => ((o, setT01 s.1.2 (o.getD false)), s.2))
              (.pop (Sum.inl .circ) (fun s o => ((o, setT10 s.1.2 (o.getD false)), s.2))
                (.pop (Sum.inl .circ) (fun s o => ((none, setT11 s.1.2 (o.getD false)), s.2))
                  (.goto (fun _ => Sum.inl .evGetA))))))
          (.goto (fun _ => Sum.inl .evFinal)))
        (.peek (Sum.inl .wires) (fun s o => ((none, setOut s.1.2 (o.getD false)), s.2))
          (.goto (fun _ => Sum.inl .evDone))))
  | .evFinal => wireGetStmt .circ .wires .tmp setOut .evFinal .evDone
  | .evGetA => wireGetStmt .circ .wires .tmp setA .evGetA .evRestA
  | .evRestA => moveStmt .tmp .wires .evRestA .evGetB
  | .evGetB => wireGetStmt .circ .wires .tmp setGateOut .evGetB .evRestB
  | .evRestB => moveStmt .tmp .wires .evRestB .evApp1
  | .evApp1 => moveStmt .wires .tmp .evApp1 .evApp2
  | .evApp2 =>
    .push (Sum.inl .wires) (fun s => s.1.2.2.2.2.2.2) (.goto (fun _ => Sum.inl .evApp3))
  | .evApp3 => moveStmt .tmp .wires .evApp3 .evLoop
  | .evDone =>
    .push (Sum.inl .pref) (fun s => !s.1.2.2.2.2.2.2) (.goto (fun _ => Sum.inl .evCleanC))
  | .evCleanC => clearStmt .circ .evCleanC .evCleanW
  | .evCleanW => clearStmt .wires .evCleanW .evCleanT
  | .evCleanT => clearStmt .tmp .evCleanT .loopCallV
  | .fail => .push (Sum.inl .inp) (fun _ => false) (.goto (fun _ => Sum.inl .cleanX))
  | .cleanX => clearStmt .x .cleanX .cleanW
  | .cleanW => clearStmt .w .cleanW .cleanY
  | .cleanY => clearStmt .y .cleanY .cleanPref
  | .cleanPref => clearStmt .pref .cleanPref .cleanPRem
  | .cleanPRem => clearStmt .pRem .cleanPRem .cleanQRem
  | .cleanQRem => clearStmt .qRem .cleanQRem .cleanWires
  | .cleanWires => clearStmt .wires .cleanWires .cleanCirc
  | .cleanCirc => clearStmt .circ .cleanCirc .cleanMulTmp
  | .cleanMulTmp => clearStmt .mulTmp .cleanMulTmp .cleanTmp
  | .cleanTmp => clearStmt .tmp .cleanTmp .doHalt
  | .doHalt => .load (fun s => ((none, initCircSt), s.2)) .halt

abbrev sigmaTM (p q : Polynomial ℕ) {V : List Bool × List Bool × List Bool → Bool}
    (hV : TM2ComputableInPolyTime (BitstringEncoding.bitEncode (α := List Bool × List Bool × List Bool))
      (BitstringEncoding.bitEncode (α := Bool)) V) : FinTM2 :=
  mkHostTM hV.tm SigmaK.inp SigmaK.inp (SigmaL.parseX (dp := p.natDegree) (dq := q.natDegree))
    (none, initCircSt) (fun _ => .lvAfterV) (sigmaProg p q hV)

/- ### Modular Execution Helpers for `sigmaTM` -/

def sigmaTM_clean (p q : Polynomial ℕ) {V : List Bool × List Bool × List Bool → Bool}
    (hV : TM2ComputableInPolyTime (BitstringEncoding.bitEncode (α := List Bool × List Bool × List Bool))
      (BitstringEncoding.bitEncode (α := Bool)) V)
    (res : Bool) (r : Option Bool) (e : CircSt) (Sh : SigmaK → List Bool)
    (hInp : Sh .inp = [res]) :
    EvalsToInTime (sigmaTM p q hV).step
      (mkHostCfg (SigmaL.cleanX (dp := p.natDegree) (dq := q.natDegree)) r e hV.tm.initialState
        Sh (fun _ => []))
      (some (haltList (sigmaTM p q hV) [res]))
      ((Sh .x).length + (Sh .w).length + (Sh .y).length + (Sh .pref).length +
        (Sh .pRem).length + (Sh .qRem).length + (Sh .wires).length + (Sh .circ).length +
        (Sh .mulTmp).length + (Sh .tmp).length + 11) := by
  have h1 := eval_clear (k₀ := SigmaK.inp) (k₁ := SigmaK.inp) (main := SigmaL.parseX)
    (initS := (none, initCircSt)) (retOf := fun _ => .lvAfterV) (prog := sigmaProg p q hV)
    .x .cleanX .cleanW rfl e hV.tm.initialState (fun _ => []) (Sh .x) r Sh rfl
  set Sh1 := Function.update Sh .x []
  have h2 := eval_clear (k₀ := SigmaK.inp) (k₁ := SigmaK.inp) (main := SigmaL.parseX)
    (initS := (none, initCircSt)) (retOf := fun _ => .lvAfterV) (prog := sigmaProg p q hV)
    .w .cleanW .cleanY rfl e hV.tm.initialState (fun _ => []) (Sh1 .w) none Sh1 rfl
  set Sh2 := Function.update Sh1 .w []
  have h3 := eval_clear (k₀ := SigmaK.inp) (k₁ := SigmaK.inp) (main := SigmaL.parseX)
    (initS := (none, initCircSt)) (retOf := fun _ => .lvAfterV) (prog := sigmaProg p q hV)
    .y .cleanY .cleanPref rfl e hV.tm.initialState (fun _ => []) (Sh2 .y) none Sh2 rfl
  set Sh3 := Function.update Sh2 .y []
  have h4 := eval_clear (k₀ := SigmaK.inp) (k₁ := SigmaK.inp) (main := SigmaL.parseX)
    (initS := (none, initCircSt)) (retOf := fun _ => .lvAfterV) (prog := sigmaProg p q hV)
    .pref .cleanPref .cleanPRem rfl e hV.tm.initialState (fun _ => []) (Sh3 .pref) none Sh3 rfl
  set Sh4 := Function.update Sh3 .pref []
  have h5 := eval_clear (k₀ := SigmaK.inp) (k₁ := SigmaK.inp) (main := SigmaL.parseX)
    (initS := (none, initCircSt)) (retOf := fun _ => .lvAfterV) (prog := sigmaProg p q hV)
    .pRem .cleanPRem .cleanQRem rfl e hV.tm.initialState (fun _ => []) (Sh4 .pRem) none Sh4 rfl
  set Sh5 := Function.update Sh4 .pRem []
  have h6 := eval_clear (k₀ := SigmaK.inp) (k₁ := SigmaK.inp) (main := SigmaL.parseX)
    (initS := (none, initCircSt)) (retOf := fun _ => .lvAfterV) (prog := sigmaProg p q hV)
    .qRem .cleanQRem .cleanWires rfl e hV.tm.initialState (fun _ => []) (Sh5 .qRem) none Sh5 rfl
  set Sh6 := Function.update Sh5 .qRem []
  have h7 := eval_clear (k₀ := SigmaK.inp) (k₁ := SigmaK.inp) (main := SigmaL.parseX)
    (initS := (none, initCircSt)) (retOf := fun _ => .lvAfterV) (prog := sigmaProg p q hV)
    .wires .cleanWires .cleanCirc rfl e hV.tm.initialState (fun _ => []) (Sh6 .wires) none Sh6 rfl
  set Sh7 := Function.update Sh6 .wires []
  have h8 := eval_clear (k₀ := SigmaK.inp) (k₁ := SigmaK.inp) (main := SigmaL.parseX)
    (initS := (none, initCircSt)) (retOf := fun _ => .lvAfterV) (prog := sigmaProg p q hV)
    .circ .cleanCirc .cleanMulTmp rfl e hV.tm.initialState (fun _ => []) (Sh7 .circ) none Sh7 rfl
  set Sh8 := Function.update Sh7 .circ []
  have h9 := eval_clear (k₀ := SigmaK.inp) (k₁ := SigmaK.inp) (main := SigmaL.parseX)
    (initS := (none, initCircSt)) (retOf := fun _ => .lvAfterV) (prog := sigmaProg p q hV)
    .mulTmp .cleanMulTmp .cleanTmp rfl e hV.tm.initialState (fun _ => []) (Sh8 .mulTmp) none Sh8 rfl
  set Sh9 := Function.update Sh8 .mulTmp []
  have h10 := eval_clear (k₀ := SigmaK.inp) (k₁ := SigmaK.inp) (main := SigmaL.parseX)
    (initS := (none, initCircSt)) (retOf := fun _ => .lvAfterV) (prog := sigmaProg p q hV)
    .tmp .cleanTmp .doHalt rfl e hV.tm.initialState (fun _ => []) (Sh9 .tmp) none Sh9 rfl
  set Sh10 := Function.update Sh9 .tmp []
  have hHalt : (sigmaTM p q hV).step
      (mkHostCfg (SigmaL.doHalt (dp := p.natDegree) (dq := q.natDegree)) none e hV.tm.initialState
        Sh10 (fun _ => [])) = some (haltList (sigmaTM p q hV) [res]) := by
    apply host_step_eq (k₀ := SigmaK.inp) (k₁ := SigmaK.inp) (main := SigmaL.parseX)
      (initS := (none, initCircSt)) (retOf := fun _ => .lvAfterV) (prog := sigmaProg p q hV)
    simp only [sigmaProg, TM2.stepAux, haltList, sigmaTM, mkHostTM]
    congr 1
    funext k
    cases k with
    | inl hk =>
      cases hk <;>
        simp [combineStk, Sh10, Sh9, Sh8, Sh7, Sh6, Sh5, Sh4, Sh3, Sh2, Sh1, hInp]
      rfl
    | inr hk => simp [combineStk]
  have h11 := evalsToInTime_step hHalt
  have ha := EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _ h1 h2) h3) h4
  have hb := EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _ h5 h6) h7) h8
  have hc := EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _ h9 h10) h11
  have hall := EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _ ha hb) hc
  refine evalsToInTime_mono hall ?_
  have hw : Sh1 .w = Sh .w := by simp [Sh1]
  have hy : Sh2 .y = Sh .y := by simp [Sh2, Sh1]
  have hpr : Sh3 .pref = Sh .pref := by simp [Sh3, Sh2, Sh1]
  have hpR : Sh4 .pRem = Sh .pRem := by simp [Sh4, Sh3, Sh2, Sh1]
  have hqR : Sh5 .qRem = Sh .qRem := by simp [Sh5, Sh4, Sh3, Sh2, Sh1]
  have hwi : Sh6 .wires = Sh .wires := by simp [Sh6, Sh5, Sh4, Sh3, Sh2, Sh1]
  have hci : Sh7 .circ = Sh .circ := by simp [Sh7, Sh6, Sh5, Sh4, Sh3, Sh2, Sh1]
  have hmu : Sh8 .mulTmp = Sh .mulTmp := by simp [Sh8, Sh7, Sh6, Sh5, Sh4, Sh3, Sh2, Sh1]
  have htm : Sh9 .tmp = Sh .tmp := by simp [Sh9, Sh8, Sh7, Sh6, Sh5, Sh4, Sh3, Sh2, Sh1]
  rw [hw, hy, hpr, hpR, hqR, hwi, hci, hmu, htm]
  omega

def sigmaTM_fail (p q : Polynomial ℕ) {V : List Bool × List Bool × List Bool → Bool}
    (hV : TM2ComputableInPolyTime (BitstringEncoding.bitEncode (α := List Bool × List Bool × List Bool))
      (BitstringEncoding.bitEncode (α := Bool)) V)
    (r : Option Bool) (e : CircSt) (Sh : SigmaK → List Bool) (hInp : Sh .inp = []) :
    EvalsToInTime (sigmaTM p q hV).step
      (mkHostCfg (SigmaL.fail (dp := p.natDegree) (dq := q.natDegree)) r e hV.tm.initialState
        Sh (fun _ => []))
      (some (haltList (sigmaTM p q hV) [false]))
      ((Sh .x).length + (Sh .w).length + (Sh .y).length + (Sh .pref).length +
        (Sh .pRem).length + (Sh .qRem).length + (Sh .wires).length + (Sh .circ).length +
        (Sh .mulTmp).length + (Sh .tmp).length + 12) := by
  set Sh1 := Function.update Sh .inp [false]
  have h1 : (sigmaTM p q hV).step
      (mkHostCfg (SigmaL.fail (dp := p.natDegree) (dq := q.natDegree)) r e hV.tm.initialState
        Sh (fun _ => [])) =
      some (mkHostCfg .cleanX r e hV.tm.initialState Sh1 (fun _ => [])) := by
    apply host_step_eq (k₀ := SigmaK.inp) (k₁ := SigmaK.inp) (main := SigmaL.parseX)
      (initS := (none, initCircSt)) (retOf := fun _ => .lvAfterV) (prog := sigmaProg p q hV)
    simp [sigmaProg, TM2.stepAux, hInp, update_combineStk_inl, mkHostCfg, Sh1]
  have h2 := sigmaTM_clean p q hV false r e Sh1 (by simp [Sh1])
  refine evalsToInTime_trans_le (evalsToInTime_step h1) h2 ?_
  simp only [Sh1,
    Function.update_of_ne (by decide : SigmaK.x ≠ SigmaK.inp),
    Function.update_of_ne (by decide : SigmaK.w ≠ SigmaK.inp),
    Function.update_of_ne (by decide : SigmaK.y ≠ SigmaK.inp),
    Function.update_of_ne (by decide : SigmaK.pref ≠ SigmaK.inp),
    Function.update_of_ne (by decide : SigmaK.pRem ≠ SigmaK.inp),
    Function.update_of_ne (by decide : SigmaK.qRem ≠ SigmaK.inp),
    Function.update_of_ne (by decide : SigmaK.wires ≠ SigmaK.inp),
    Function.update_of_ne (by decide : SigmaK.circ ≠ SigmaK.inp),
    Function.update_of_ne (by decide : SigmaK.mulTmp ≠ SigmaK.inp),
    Function.update_of_ne (by decide : SigmaK.tmp ≠ SigmaK.inp)]
  omega

/-- Phase 1 of `sigmaTM`: parses `bitEncode (x, w, y)` from `.inp` onto `.x`, `.w`, `.y`. -/
def sigmaTM_parse (p q : Polynomial ℕ) {V : List Bool × List Bool × List Bool → Bool}
    (hV : TM2ComputableInPolyTime (BitstringEncoding.bitEncode (α := List Bool × List Bool × List Bool))
      (BitstringEncoding.bitEncode (α := Bool)) V)
    (x w y : List Bool) :
    EvalsToInTime (sigmaTM p q hV).step
      (initList (sigmaTM p q hV) (BitstringEncoding.bitEncode (x, w, y)))
      (some (mkHostCfg
        (SigmaL.hornerP (dp := p.natDegree) (dq := q.natDegree) ⟨0, Nat.zero_lt_succ _⟩ .toMul)
        none initCircSt hV.tm.initialState
        (fun | .x => x | .w => w | .y => y | _ => []) (fun _ => [])))
      (7 * x.length + 7 * w.length + 4 * y.length + 6) := by
  let Sh0 : SigmaK → List Bool := fun | .inp => BitstringEncoding.bitEncode (x, w, y) | _ => []
  have hInit : initList (sigmaTM p q hV) (BitstringEncoding.bitEncode (x, w, y)) =
      mkHostCfg (SigmaL.parseX (dp := p.natDegree) (dq := q.natDegree)) none initCircSt
        hV.tm.initialState Sh0 (fun _ => []) := by
    simp only [initList, sigmaTM, mkHostTM, mkHostCfg]
    congr 1
    funext k
    cases k with
    | inl hk => cases hk <;> rfl
    | inr hk => rfl
  rw [hInit]
  have h1 := eval_parseDelimBitList (k₀ := SigmaK.inp) (k₁ := SigmaK.inp) (main := SigmaL.parseX)
    (initS := (none, initCircSt)) (retOf := fun _ => .lvAfterV) (prog := sigmaProg p q hV)
    (by decide : SigmaK.inp ≠ SigmaK.tmp) .parseX .revX rfl initCircSt hV.tm.initialState
    (fun _ => []) x (BitstringEncoding.bitEncode (w, y)) none Sh0 (by simp [Sh0, bitEncode_prod])
  set Sh1 := Function.update (Function.update Sh0 .inp (BitstringEncoding.bitEncode (w, y)))
    .tmp (x.reverse ++ Sh0 .tmp)
  have h2 := eval_move (k₀ := SigmaK.inp) (k₁ := SigmaK.inp) (main := SigmaL.parseX)
    (initS := (none, initCircSt)) (retOf := fun _ => .lvAfterV) (prog := sigmaProg p q hV)
    (by decide : SigmaK.tmp ≠ SigmaK.x) .revX .parseW rfl initCircSt hV.tm.initialState
    (fun _ => []) x.reverse (some false) Sh1 (by simp [Sh1, Sh0])
  set Sh2 := Function.update (Function.update Sh1 .tmp []) .x (x.reverse.reverse ++ Sh1 .x)
  have h3 := eval_parseDelimBitList (k₀ := SigmaK.inp) (k₁ := SigmaK.inp) (main := SigmaL.parseX)
    (initS := (none, initCircSt)) (retOf := fun _ => .lvAfterV) (prog := sigmaProg p q hV)
    (by decide : SigmaK.inp ≠ SigmaK.tmp) .parseW .revW rfl initCircSt hV.tm.initialState
    (fun _ => []) w (BitstringEncoding.bitEncode y) none Sh2
    (by simp [Sh2, Sh1, bitEncode_prod])
  set Sh3 := Function.update (Function.update Sh2 .inp (BitstringEncoding.bitEncode y))
    .tmp (w.reverse ++ Sh2 .tmp)
  have h4 := eval_move (k₀ := SigmaK.inp) (k₁ := SigmaK.inp) (main := SigmaL.parseX)
    (initS := (none, initCircSt)) (retOf := fun _ => .lvAfterV) (prog := sigmaProg p q hV)
    (by decide : SigmaK.tmp ≠ SigmaK.w) .revW .parseY rfl initCircSt hV.tm.initialState
    (fun _ => []) w.reverse (some false) Sh3 (by simp [Sh3, Sh2])
  set Sh4 := Function.update (Function.update Sh3 .tmp []) .w (w.reverse.reverse ++ Sh3 .w)
  have h5 := eval_parseBitList (k₀ := SigmaK.inp) (k₁ := SigmaK.inp) (main := SigmaL.parseX)
    (initS := (none, initCircSt)) (retOf := fun _ => .lvAfterV) (prog := sigmaProg p q hV)
    (by decide : SigmaK.inp ≠ SigmaK.tmp) .parseY .revY rfl initCircSt hV.tm.initialState
    (fun _ => []) y none Sh4 (by simp [Sh4, Sh3])
  set Sh5 := Function.update (Function.update Sh4 .inp []) .tmp (y.reverse ++ Sh4 .tmp)
  have h6 := eval_move (k₀ := SigmaK.inp) (k₁ := SigmaK.inp) (main := SigmaL.parseX)
    (initS := (none, initCircSt)) (retOf := fun _ => .lvAfterV) (prog := sigmaProg p q hV)
    (by decide : SigmaK.tmp ≠ SigmaK.y) .revY (.hornerP ⟨0, Nat.zero_lt_succ _⟩ .toMul) rfl
    initCircSt hV.tm.initialState (fun _ => []) y.reverse none Sh5 (by simp [Sh5, Sh4])
  set Sh6 := Function.update (Function.update Sh5 .tmp []) .y (y.reverse.reverse ++ Sh5 .y)
  have hSh6 : Sh6 = (fun | .x => x | .w => w | .y => y | _ => []) := by
    funext k; cases k <;> simp [Sh6, Sh5, Sh4, Sh3, Sh2, Sh1, Sh0]
  rw [hSh6] at h6
  have ha := EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _ h1 h2) h3
  have hb := EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _ h4 h5) h6
  exact evalsToInTime_trans_le ha hb (by simp; omega)

/-- Loop invariant stack assignment for `sigmaTM`. -/
def sigmaLoopStk (x w y pref : List Bool) (pRemLen k : ℕ) : SigmaK → List Bool
  | .x => x
  | .w => w
  | .y => y
  | .pref => pref.reverse
  | .pRem => List.replicate pRemLen true
  | .qRem => List.replicate k true
  | _ => []

/-- Phase 3A of `sigmaTM`: encodes `(x, y, pref)` onto `hV.tm`, runs `hV.tm`, and branches at `lvAfterV`. -/
def sigmaTM_callV (p q : Polynomial ℕ) {V : List Bool × List Bool × List Bool → Bool}
    (hV : TM2ComputableInPolyTime (BitstringEncoding.bitEncode (α := List Bool × List Bool × List Bool))
      (BitstringEncoding.bitEncode (α := Bool)) V)
    (x w y pref : List Bool) (pRemLen k : ℕ) (r : Option Bool) (e : CircSt) :
    EvalsToInTime (sigmaTM p q hV).step
      (mkHostCfg (SigmaL.loopCallV (dp := p.natDegree) (dq := q.natDegree)) r e hV.tm.initialState
        (sigmaLoopStk x w y pref pRemLen k) (fun _ => []))
      (some (mkHostCfg
        (if V (x, y, pref) then .cleanX else .loopDecQ)
        (some (V (x, y, pref))) e hV.tm.initialState
        (if V (x, y, pref) then Function.update (sigmaLoopStk x w y pref pRemLen k) .inp [true]
          else sigmaLoopStk x w y pref pRemLen k)
        (fun _ => [])))
      (2 * x.length + 2 * y.length + 2 * pref.length +
        hV.time.eval (BitstringEncoding.bitEncode (x, y, pref)).length + 10) := by
  set Sh := sigmaLoopStk x w y pref pRemLen k
  have h1 := eval_encodeListToSub (k₀ := SigmaK.inp) (k₁ := SigmaK.inp) (main := SigmaL.parseX)
    (initS := (none, initCircSt)) (retOf := fun _ => .lvAfterV) (prog := sigmaProg p q hV)
    hV.inputAlphabet (by decide : SigmaK.pref ≠ SigmaK.tmp) .loopCallV .lvRestPref rfl e
    hV.tm.initialState pref.reverse r Sh (fun _ => []) (by simp [Sh, sigmaLoopStk])
  set Sh1 := Function.update (Function.update Sh .pref []) .tmp (pref.reverse.reverse ++ Sh .tmp)
  set Ss1 : ∀ k : hV.tm.K, List (hV.tm.Γ k) :=
    Function.update (fun _ => []) hV.tm.k₀
      ((BitstringEncoding.bitEncode pref.reverse.reverse).map hV.inputAlphabet.invFun ++ [])
  have h2 := eval_move (k₀ := SigmaK.inp) (k₁ := SigmaK.inp) (main := SigmaL.parseX)
    (initS := (none, initCircSt)) (retOf := fun _ => .lvAfterV) (prog := sigmaProg p q hV)
    (by decide : SigmaK.tmp ≠ SigmaK.pref) .lvRestPref .lvLoadY0 rfl e hV.tm.initialState
    Ss1 pref none Sh1 (by simp [Sh1, Sh, sigmaLoopStk])
  set Sh2 := Function.update (Function.update Sh1 .tmp []) .pref (pref.reverse ++ Sh1 .pref)
  have hSh2 : Sh2 = Sh := by funext j; cases j <;> simp [Sh2, Sh1, Sh, sigmaLoopStk]
  rw [hSh2] at h2
  set Ss1' := subInitStk hV.tm
    (hV.inputAlphabet.invFun false :: (BitstringEncoding.bitEncode pref).map hV.inputAlphabet.invFun)
  have hY0 : (sigmaTM p q hV).step (mkHostCfg .lvLoadY0 none e hV.tm.initialState Sh Ss1) =
      some (mkHostCfg .lvLoadY1 none e hV.tm.initialState Sh Ss1') := by
    apply host_step_eq (k₀ := SigmaK.inp) (k₁ := SigmaK.inp) (main := SigmaL.parseX)
      (initS := (none, initCircSt)) (retOf := fun _ => .lvAfterV) (prog := sigmaProg p q hV)
    simp only [sigmaProg, TM2.stepAux, combineStk_inr, update_combineStk_inr, mkHostCfg]
    congr 2; funext j
    rw [show Ss1' = Function.update (fun _ => []) hV.tm.k₀ _ from subInitStk_eq_update hV.tm _]
    by_cases hj : j = hV.tm.k₀
    · subst hj; simp [Ss1]
    · simp [Ss1, hj]
  have hY1 := eval_move (k₀ := SigmaK.inp) (k₁ := SigmaK.inp) (main := SigmaL.parseX)
    (initS := (none, initCircSt)) (retOf := fun _ => .lvAfterV) (prog := sigmaProg p q hV)
    (by decide : SigmaK.y ≠ SigmaK.tmp) .lvLoadY1 .lvLoadY2 rfl e hV.tm.initialState
    Ss1' y none Sh (by simp [Sh, sigmaLoopStk])
  set Sh3 := Function.update (Function.update Sh .y []) .tmp (y.reverse ++ Sh .tmp)
  have hY2 := eval_encodeDelimListToSub (k₀ := SigmaK.inp) (k₁ := SigmaK.inp) (main := SigmaL.parseX)
    (initS := (none, initCircSt)) (retOf := fun _ => .lvAfterV) (prog := sigmaProg p q hV)
    hV.inputAlphabet (by decide : SigmaK.tmp ≠ SigmaK.y) .lvLoadY2 .lvLoadX0 rfl e
    hV.tm.initialState y.reverse none Sh3 Ss1' (by simp [Sh3, Sh, sigmaLoopStk])
  set Sh4 := Function.update (Function.update Sh3 .tmp []) .y (y.reverse.reverse ++ Sh3 .y)
  have hSh4 : Sh4 = Sh := by funext j; cases j <;> simp [Sh4, Sh3, Sh, sigmaLoopStk]
  set Ss2 := Function.update Ss1' hV.tm.k₀
    ((delimBitPrefix y.reverse.reverse).map hV.inputAlphabet.invFun ++ Ss1' hV.tm.k₀)
  rw [hSh4] at hY2
  set Ss2' := subInitStk hV.tm
    (hV.inputAlphabet.invFun false ::
      (BitstringEncoding.delimit (BitstringEncoding.bitEncode y) ++
        BitstringEncoding.bitEncode pref).map hV.inputAlphabet.invFun)
  have hX0 : (sigmaTM p q hV).step (mkHostCfg .lvLoadX0 none e hV.tm.initialState Sh Ss2) =
      some (mkHostCfg .lvLoadX1 none e hV.tm.initialState Sh Ss2') := by
    apply host_step_eq (k₀ := SigmaK.inp) (k₁ := SigmaK.inp) (main := SigmaL.parseX)
      (initS := (none, initCircSt)) (retOf := fun _ => .lvAfterV) (prog := sigmaProg p q hV)
    simp only [sigmaProg, TM2.stepAux, combineStk_inr, update_combineStk_inr, mkHostCfg]
    congr 2; funext j
    rw [show Ss2' = Function.update (fun _ => []) hV.tm.k₀ _ from subInitStk_eq_update hV.tm _]
    have hS1' : Ss1' = Function.update (fun _ => []) hV.tm.k₀ _ := subInitStk_eq_update hV.tm _
    by_cases hj : j = hV.tm.k₀
    · subst hj
      simp only [Ss2, hS1', Function.update_self, List.reverse_reverse, List.map_append]
      rw [← delimBitPrefix_append_false y, List.map_append]
      simp [List.append_assoc]
    · simp [Ss2, hS1', hj]
  have hX1 := eval_move (k₀ := SigmaK.inp) (k₁ := SigmaK.inp) (main := SigmaL.parseX)
    (initS := (none, initCircSt)) (retOf := fun _ => .lvAfterV) (prog := sigmaProg p q hV)
    (by decide : SigmaK.x ≠ SigmaK.tmp) .lvLoadX1 .lvLoadX2 rfl e hV.tm.initialState
    Ss2' x none Sh (by simp [Sh, sigmaLoopStk])
  set Sh5 := Function.update (Function.update Sh .x []) .tmp (x.reverse ++ Sh .tmp)
  have hX2 := eval_encodeDelimListToSub (k₀ := SigmaK.inp) (k₁ := SigmaK.inp) (main := SigmaL.parseX)
    (initS := (none, initCircSt)) (retOf := fun _ => .lvAfterV) (prog := sigmaProg p q hV)
    hV.inputAlphabet (by decide : SigmaK.tmp ≠ SigmaK.x) .lvLoadX2 .lvExecV rfl e
    hV.tm.initialState x.reverse none Sh5 Ss2' (by simp [Sh5, Sh, sigmaLoopStk])
  set Sh6 := Function.update (Function.update Sh5 .tmp []) .x (x.reverse.reverse ++ Sh5 .x)
  have hSh6 : Sh6 = Sh := by funext j; cases j <;> simp [Sh6, Sh5, Sh, sigmaLoopStk]
  set Ss3 := Function.update Ss2' hV.tm.k₀
    ((delimBitPrefix x.reverse.reverse).map hV.inputAlphabet.invFun ++ Ss2' hV.tm.k₀)
  have hSs3 : Ss3 = subInitStk hV.tm
      ((BitstringEncoding.bitEncode (x, y, pref)).map hV.inputAlphabet.invFun) := by
    rw [subInitStk_eq_update]
    have hS2' : Ss2' = Function.update (fun _ => []) hV.tm.k₀ _ := subInitStk_eq_update hV.tm _
    funext j
    by_cases hj : j = hV.tm.k₀
    · subst hj
      simp only [Ss3, hS2', Function.update_self, List.reverse_reverse, bitEncode_prod]
      rw [← delimBitPrefix_append_false x]
      simp [List.map_append, List.append_assoc]
    · simp [Ss3, hS2', hj]
  rw [hSh6, hSs3] at hX2
  have hExec : (sigmaTM p q hV).step
      (mkHostCfg .lvExecV none e hV.tm.initialState Sh
        (subInitStk hV.tm ((BitstringEncoding.bitEncode (x, y, pref)).map hV.inputAlphabet.invFun))) =
      some (TM2.Cfg.mk (some (Sum.inr hV.tm.main)) ((none, e), hV.tm.initialState)
        (combineStk Sh
          (subInitStk hV.tm ((BitstringEncoding.bitEncode (x, y, pref)).map hV.inputAlphabet.invFun)))) := by
    apply host_step_eq (k₀ := SigmaK.inp) (k₁ := SigmaK.inp) (main := SigmaL.parseX)
      (initS := (none, initCircSt)) (retOf := fun _ => .lvAfterV) (prog := sigmaProg p q hV)
    rfl
  have hSub := hostTM_run_sub (K_h := SigmaK) (Λ_h := SigmaL p.natDegree q.natDegree)
    (σ_h := Option Bool × CircSt) hV.tm .inp .inp .parseX (none, initCircSt) (fun _ => .lvAfterV)
    (sigmaProg p q hV) (none, e) Sh (hV.outputsFun (x, y, pref))
  have hAfter : (sigmaTM p q hV).step
      (TM2.Cfg.mk (some (Sum.inl .lvAfterV)) ((none, e), hV.tm.initialState)
        (combineStk Sh
          (subHaltStk hV.tm ((BitstringEncoding.bitEncode (V (x, y, pref))).map hV.outputAlphabet.invFun)))) =
      some (mkHostCfg
        (if V (x, y, pref) then .cleanX else .loopDecQ)
        (some (V (x, y, pref))) e hV.tm.initialState
        (if V (x, y, pref) then Function.update Sh .inp [true] else Sh)
        (fun _ => [])) := by
    apply host_step_eq (k₀ := SigmaK.inp) (k₁ := SigmaK.inp) (main := SigmaL.parseX)
      (initS := (none, initCircSt)) (retOf := fun _ => .lvAfterV) (prog := sigmaProg p q hV)
    rw [subHaltStk_eq_update]
    have hri : ∀ b : Bool, hV.outputAlphabet.toFun (hV.outputAlphabet.invFun b) = b :=
      hV.outputAlphabet.right_inv
    cases hb : V (x, y, pref) with
    | true =>
      simp only [sigmaProg, TM2.stepAux, combineStk_inr, Function.update_self, bitEncode_bool,
        List.map_singleton, List.head?_cons, Option.map_some, hri,
        List.tail_cons, update_combineStk_inr, Option.getD_some, cond_true, combineStk_inl,
        update_combineStk_inl, ↓reduceIte, mkHostCfg]
      congr 1
      funext j
      cases j with
      | inl hj => cases hj <;> simp [combineStk, Sh, sigmaLoopStk]
      | inr hj =>
        by_cases h : hj = hV.tm.k₁
        · subst h; simp [combineStk, Function.update]
        · simp [combineStk, Function.update, h]
    | false =>
      simp only [sigmaProg, TM2.stepAux, combineStk_inr, Function.update_self, bitEncode_bool,
        List.map_singleton, List.head?_cons, Option.map_some, hri,
        List.tail_cons, update_combineStk_inr, Option.getD_some, cond_false, Bool.false_eq_true,
        ↓reduceIte, mkHostCfg]
      congr 1
      funext j
      cases j with
      | inl hj => simp [combineStk]
      | inr hj =>
        by_cases h : hj = hV.tm.k₁
        · subst h; simp [combineStk, Function.update]
        · simp [combineStk, Function.update, h]
  have ha := EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _ h1 h2) (evalsToInTime_step hY0)
  have hb := EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _ ha hY1) hY2) (evalsToInTime_step hX0)
  have hc := EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _ hb hX1) hX2) (evalsToInTime_step hExec)
  have hd := EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _ hc hSub) (evalsToInTime_step hAfter)
  refine evalsToInTime_mono hd ?_
  simp only [List.length_reverse]
  omega

/-- Phase 3C-part1: builds `delimit (pref ++ [false]) ++ pad` on `.wires`. -/
def sigmaTM_pack1 (p q : Polynomial ℕ) {V : List Bool × List Bool × List Bool → Bool}
    (hV : TM2ComputableInPolyTime (BitstringEncoding.bitEncode (α := List Bool × List Bool × List Bool))
      (BitstringEncoding.bitEncode (α := Bool)) V)
    (x w y pref : List Bool) (pRemLen k' : ℕ) (r : Option Bool) (e : CircSt) :
    EvalsToInTime (sigmaTM p q hV).step
      (mkHostCfg (SigmaL.packQ1 (dp := p.natDegree) (dq := q.natDegree)) r e hV.tm.initialState
        (sigmaLoopStk x w y pref pRemLen k') (fun _ => []))
      (some (mkHostCfg .packY0 none e hV.tm.initialState
        (Function.update (sigmaLoopStk x w y pref pRemLen k') .wires
          (BitstringEncoding.delimit (pref ++ [false]) ++
            List.replicate (2 * pRemLen + 2 * k') false))
        (fun _ => [])))
      (2 * k' + 2 * pRemLen + 2 * pref.length + 7) := by
  set Sh := sigmaLoopStk x w y pref pRemLen k'
  have hQ1 := eval_pushDupFalse (k₀ := SigmaK.inp) (k₁ := SigmaK.inp) (main := SigmaL.parseX)
    (initS := (none, initCircSt)) (retOf := fun _ => .lvAfterV) (prog := sigmaProg p q hV)
    (by decide : SigmaK.qRem ≠ SigmaK.tmp) (by decide : SigmaK.qRem ≠ SigmaK.wires)
    (by decide : SigmaK.tmp ≠ SigmaK.wires) .packQ1 .packQ2 rfl e hV.tm.initialState
    (fun _ => []) (List.replicate k' true) r Sh (by simp [Sh, sigmaLoopStk])
  set Sh1 := Function.update (Function.update (Function.update Sh .qRem [])
    .tmp ((List.replicate k' true).reverse ++ Sh .tmp))
    .wires (List.replicate (2 * (List.replicate k' true).length) false ++ Sh .wires)
  have hQ2 := eval_move (k₀ := SigmaK.inp) (k₁ := SigmaK.inp) (main := SigmaL.parseX)
    (initS := (none, initCircSt)) (retOf := fun _ => .lvAfterV) (prog := sigmaProg p q hV)
    (by decide : SigmaK.tmp ≠ SigmaK.qRem) .packQ2 .packP1 rfl e hV.tm.initialState
    (fun _ => []) (List.replicate k' true) none Sh1
    (by simp [Sh1, Sh, sigmaLoopStk])
  set Sh2 := Function.update (Function.update Sh1 .tmp []) .qRem ((List.replicate k' true).reverse ++ Sh1 .qRem)
  set ShW1 := Function.update Sh .wires (List.replicate (2 * k') false)
  have hSh2 : Sh2 = ShW1 := by
    funext j; cases j <;> simp [Sh2, Sh1, ShW1, Sh, sigmaLoopStk]
  rw [hSh2] at hQ2
  have hP1 := eval_pushDupFalse (k₀ := SigmaK.inp) (k₁ := SigmaK.inp) (main := SigmaL.parseX)
    (initS := (none, initCircSt)) (retOf := fun _ => .lvAfterV) (prog := sigmaProg p q hV)
    (by decide : SigmaK.pRem ≠ SigmaK.tmp) (by decide : SigmaK.pRem ≠ SigmaK.wires)
    (by decide : SigmaK.tmp ≠ SigmaK.wires) .packP1 .packP2 rfl e hV.tm.initialState
    (fun _ => []) (List.replicate pRemLen true) none ShW1 (by simp [ShW1, Sh, sigmaLoopStk])
  set Sh3 := Function.update (Function.update (Function.update ShW1 .pRem [])
    .tmp ((List.replicate pRemLen true).reverse ++ ShW1 .tmp))
    .wires (List.replicate (2 * (List.replicate pRemLen true).length) false ++ ShW1 .wires)
  have hP2 := eval_move (k₀ := SigmaK.inp) (k₁ := SigmaK.inp) (main := SigmaL.parseX)
    (initS := (none, initCircSt)) (retOf := fun _ => .lvAfterV) (prog := sigmaProg p q hV)
    (by decide : SigmaK.tmp ≠ SigmaK.pRem) .packP2 .packPref0 rfl e hV.tm.initialState
    (fun _ => []) (List.replicate pRemLen true) none Sh3
    (by simp [Sh3, ShW1, Sh, sigmaLoopStk])
  set Sh4 := Function.update (Function.update Sh3 .tmp []) .pRem ((List.replicate pRemLen true).reverse ++ Sh3 .pRem)
  set pad := List.replicate (2 * pRemLen + 2 * k') false
  set ShW2 := Function.update Sh .wires pad
  have hSh4 : Sh4 = ShW2 := by
    funext j; cases j <;> simp [Sh4, Sh3, ShW2, ShW1, Sh, sigmaLoopStk, pad]
  rw [hSh4] at hP2
  set ShW3 := Function.update Sh .wires (true :: false :: false :: pad)
  have hPref0 : (sigmaTM p q hV).step (mkHostCfg .packPref0 none e hV.tm.initialState ShW2 (fun _ => [])) =
      some (mkHostCfg .packPref1 none e hV.tm.initialState ShW3 (fun _ => [])) := by
    apply host_step_eq (k₀ := SigmaK.inp) (k₁ := SigmaK.inp) (main := SigmaL.parseX)
      (initS := (none, initCircSt)) (retOf := fun _ => .lvAfterV) (prog := sigmaProg p q hV)
    simp only [sigmaProg, TM2.stepAux, combineStk_inl, update_combineStk_inl, mkHostCfg]
    congr 2; funext j; cases j <;> simp [ShW3, ShW2, Function.update]
  have hPref1 := eval_pushDelimitLoop (k₀ := SigmaK.inp) (k₁ := SigmaK.inp) (main := SigmaL.parseX)
    (initS := (none, initCircSt)) (retOf := fun _ => .lvAfterV) (prog := sigmaProg p q hV)
    (by decide : SigmaK.pref ≠ SigmaK.tmp) (by decide : SigmaK.pref ≠ SigmaK.wires)
    (by decide : SigmaK.tmp ≠ SigmaK.wires) .packPref1 .packPref2 rfl e hV.tm.initialState
    (fun _ => []) pref.reverse none ShW3 (by simp [ShW3, Sh, sigmaLoopStk])
  set Sh5 := Function.update (Function.update (Function.update ShW3 .pref [])
    .tmp (pref.reverse.reverse ++ ShW3 .tmp))
    .wires (delimitPrefix pref.reverse.reverse ++ ShW3 .wires)
  have hPref2 := eval_move (k₀ := SigmaK.inp) (k₁ := SigmaK.inp) (main := SigmaL.parseX)
    (initS := (none, initCircSt)) (retOf := fun _ => .lvAfterV) (prog := sigmaProg p q hV)
    (by decide : SigmaK.tmp ≠ SigmaK.pref) .packPref2 .packY0 rfl e hV.tm.initialState
    (fun _ => []) pref none Sh5 (by simp [Sh5, ShW3, Sh, sigmaLoopStk])
  set Sh6 := Function.update (Function.update Sh5 .tmp []) .pref (pref.reverse ++ Sh5 .pref)
  have hSh6 : Sh6 = Function.update Sh .wires
      (BitstringEncoding.delimit (pref ++ [false]) ++ pad) := by
    funext j
    cases j with
    | wires =>
      simp only [Sh6, Sh5, ShW3, Function.update_self, Function.update_of_ne (by decide : SigmaK.wires ≠ SigmaK.pref),
        Function.update_of_ne (by decide : SigmaK.wires ≠ SigmaK.tmp), List.reverse_reverse]
      rw [← delimitPrefix_append_false_bit pref]
      simp [List.append_assoc]
    | _ => simp [Sh6, Sh5, ShW3, Sh, sigmaLoopStk]
  rw [hSh6] at hPref2
  have ha := EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _ hQ1 hQ2) (EvalsToInTime.trans _ _ _ _ _ _ hP1 hP2)
  have hb := EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _ (evalsToInTime_step hPref0) hPref1) hPref2
  exact evalsToInTime_trans_le ha hb (by simp; omega)

/-- Phase 3C-part2 + 3D: prepends `delimit x ++ delimit y` onto `.wires` and copies `w` onto `.circ`. -/
def sigmaTM_pack2 (p q : Polynomial ℕ) {V : List Bool × List Bool × List Bool → Bool}
    (hV : TM2ComputableInPolyTime (BitstringEncoding.bitEncode (α := List Bool × List Bool × List Bool))
      (BitstringEncoding.bitEncode (α := Bool)) V)
    (x w y pref : List Bool) (pRemLen k' : ℕ) (e : CircSt) (tailW : List Bool) :
    EvalsToInTime (sigmaTM p q hV).step
      (mkHostCfg (SigmaL.packY0 (dp := p.natDegree) (dq := q.natDegree)) none e hV.tm.initialState
        (Function.update (sigmaLoopStk x w y pref pRemLen k') .wires tailW) (fun _ => []))
      (some (mkHostCfg .evLoop none e hV.tm.initialState
        (Function.update
          (Function.update (sigmaLoopStk x w y pref pRemLen k') .wires
            (BitstringEncoding.delimit x ++ BitstringEncoding.delimit y ++ tailW))
          .circ w)
        (fun _ => [])))
      (2 * y.length + 2 * x.length + 2 * w.length + 8) := by
  set Sh := sigmaLoopStk x w y pref pRemLen k'
  set Sh0 := Function.update Sh .wires tailW
  set Sh0' := Function.update Sh .wires (false :: tailW)
  have hY0 : (sigmaTM p q hV).step (mkHostCfg .packY0 none e hV.tm.initialState Sh0 (fun _ => [])) =
      some (mkHostCfg .packY1 none e hV.tm.initialState Sh0' (fun _ => [])) := by
    apply host_step_eq (k₀ := SigmaK.inp) (k₁ := SigmaK.inp) (main := SigmaL.parseX)
      (initS := (none, initCircSt)) (retOf := fun _ => .lvAfterV) (prog := sigmaProg p q hV)
    simp only [sigmaProg, TM2.stepAux, combineStk_inl, update_combineStk_inl, mkHostCfg]
    congr 2; funext j; cases j <;> simp [Sh0', Sh0, Function.update]
  have hY1 := eval_move (k₀ := SigmaK.inp) (k₁ := SigmaK.inp) (main := SigmaL.parseX)
    (initS := (none, initCircSt)) (retOf := fun _ => .lvAfterV) (prog := sigmaProg p q hV)
    (by decide : SigmaK.y ≠ SigmaK.tmp) .packY1 .packY2 rfl e hV.tm.initialState
    (fun _ => []) y none Sh0' (by simp [Sh0', Sh, sigmaLoopStk])
  set Sh1 := Function.update (Function.update Sh0' .y []) .tmp (y.reverse ++ Sh0' .tmp)
  have hY2 := eval_pushDelimitLoop (k₀ := SigmaK.inp) (k₁ := SigmaK.inp) (main := SigmaL.parseX)
    (initS := (none, initCircSt)) (retOf := fun _ => .lvAfterV) (prog := sigmaProg p q hV)
    (by decide : SigmaK.tmp ≠ SigmaK.y) (by decide : SigmaK.tmp ≠ SigmaK.wires)
    (by decide : SigmaK.y ≠ SigmaK.wires) .packY2 .packX0 rfl e hV.tm.initialState
    (fun _ => []) y.reverse none Sh1 (by simp [Sh1, Sh0', Sh, sigmaLoopStk])
  set Sh2 := Function.update (Function.update (Function.update Sh1 .tmp [])
    .y (y.reverse.reverse ++ Sh1 .y))
    .wires (delimitPrefix y.reverse.reverse ++ Sh1 .wires)
  set ShY := Function.update Sh .wires (BitstringEncoding.delimit y ++ tailW)
  have hSh2 : Sh2 = ShY := by
    funext j
    cases j with
    | wires =>
      simp only [Sh2, Sh1, Sh0', ShY, Function.update_self,
        Function.update_of_ne (by decide : SigmaK.wires ≠ SigmaK.tmp),
        Function.update_of_ne (by decide : SigmaK.wires ≠ SigmaK.y), List.reverse_reverse]
      rw [← delimitPrefix_append_false y]; simp [List.append_assoc]
    | _ => simp [Sh2, Sh1, Sh0', ShY, Sh, sigmaLoopStk]
  rw [hSh2] at hY2
  set ShY' := Function.update Sh .wires (false :: BitstringEncoding.delimit y ++ tailW)
  have hX0 : (sigmaTM p q hV).step (mkHostCfg .packX0 none e hV.tm.initialState ShY (fun _ => [])) =
      some (mkHostCfg .packX1 none e hV.tm.initialState ShY' (fun _ => [])) := by
    apply host_step_eq (k₀ := SigmaK.inp) (k₁ := SigmaK.inp) (main := SigmaL.parseX)
      (initS := (none, initCircSt)) (retOf := fun _ => .lvAfterV) (prog := sigmaProg p q hV)
    simp only [sigmaProg, TM2.stepAux, combineStk_inl, update_combineStk_inl, mkHostCfg]
    congr 2; funext j; cases j <;> simp [ShY', ShY, Function.update]
  have hX1 := eval_move (k₀ := SigmaK.inp) (k₁ := SigmaK.inp) (main := SigmaL.parseX)
    (initS := (none, initCircSt)) (retOf := fun _ => .lvAfterV) (prog := sigmaProg p q hV)
    (by decide : SigmaK.x ≠ SigmaK.tmp) .packX1 .packX2 rfl e hV.tm.initialState
    (fun _ => []) x none ShY' (by simp [ShY', Sh, sigmaLoopStk])
  set Sh3 := Function.update (Function.update ShY' .x []) .tmp (x.reverse ++ ShY' .tmp)
  have hX2 := eval_pushDelimitLoop (k₀ := SigmaK.inp) (k₁ := SigmaK.inp) (main := SigmaL.parseX)
    (initS := (none, initCircSt)) (retOf := fun _ => .lvAfterV) (prog := sigmaProg p q hV)
    (by decide : SigmaK.tmp ≠ SigmaK.x) (by decide : SigmaK.tmp ≠ SigmaK.wires)
    (by decide : SigmaK.x ≠ SigmaK.wires) .packX2 .copyW1 rfl e hV.tm.initialState
    (fun _ => []) x.reverse none Sh3 (by simp [Sh3, ShY', Sh, sigmaLoopStk])
  set Sh4 := Function.update (Function.update (Function.update Sh3 .tmp [])
    .x (x.reverse.reverse ++ Sh3 .x))
    .wires (delimitPrefix x.reverse.reverse ++ Sh3 .wires)
  set ShX := Function.update Sh .wires
    (BitstringEncoding.delimit x ++ BitstringEncoding.delimit y ++ tailW)
  have hSh4 : Sh4 = ShX := by
    funext j
    cases j with
    | wires =>
      simp only [Sh4, Sh3, ShY', ShX, Function.update_self,
        Function.update_of_ne (by decide : SigmaK.wires ≠ SigmaK.tmp),
        Function.update_of_ne (by decide : SigmaK.wires ≠ SigmaK.x), List.reverse_reverse]
      rw [← delimitPrefix_append_false x]; simp [List.append_assoc]
    | _ => simp [Sh4, Sh3, ShY', ShX, Sh, sigmaLoopStk]
  rw [hSh4] at hX2
  have hW1 := eval_move (k₀ := SigmaK.inp) (k₁ := SigmaK.inp) (main := SigmaL.parseX)
    (initS := (none, initCircSt)) (retOf := fun _ => .lvAfterV) (prog := sigmaProg p q hV)
    (by decide : SigmaK.w ≠ SigmaK.tmp) .copyW1 .copyW2 rfl e hV.tm.initialState
    (fun _ => []) w none ShX (by simp [ShX, Sh, sigmaLoopStk])
  set Sh5 := Function.update (Function.update ShX .w []) .tmp (w.reverse ++ ShX .tmp)
  have hW2 := eval_copyMove (k₀ := SigmaK.inp) (k₁ := SigmaK.inp) (main := SigmaL.parseX)
    (initS := (none, initCircSt)) (retOf := fun _ => .lvAfterV) (prog := sigmaProg p q hV)
    (by decide : SigmaK.tmp ≠ SigmaK.w) (by decide : SigmaK.tmp ≠ SigmaK.circ)
    (by decide : SigmaK.w ≠ SigmaK.circ) .copyW2 .evLoop rfl e hV.tm.initialState
    (fun _ => []) w.reverse none Sh5 (by simp [Sh5, ShX, Sh, sigmaLoopStk])
  set Sh6 := Function.update (Function.update (Function.update Sh5 .tmp [])
    .w (w.reverse.reverse ++ Sh5 .w)) .circ (w.reverse.reverse ++ Sh5 .circ)
  have hSh6 : Sh6 = Function.update ShX .circ w := by
    funext j; cases j <;> simp [Sh6, Sh5, ShX, Sh, sigmaLoopStk]
  rw [hSh6] at hW2
  have ha := EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _ (evalsToInTime_step hY0) hY1) hY2
  have hb := EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _ (evalsToInTime_step hX0) hX1) hX2
  have hc := EvalsToInTime.trans _ _ _ _ _ _ hW1 hW2
  exact evalsToInTime_trans_le (EvalsToInTime.trans _ _ _ _ _ _ ha hb) hc (by simp; omega)

/-- Single gate evaluation step of `evLoop` when `.circ = true :: rest`. -/
def sigmaTM_evalGateStep (p q : Polynomial ℕ) {V : List Bool × List Bool × List Bool → Bool}
    (hV : TM2ComputableInPolyTime (BitstringEncoding.bitEncode (α := List Bool × List Bool × List Bool))
      (BitstringEncoding.bitEncode (α := Bool)) V)
    (rest wires : List Bool) (r : Option Bool) (e : CircSt) (Sh : SigmaK → List Bool)
    (hC : Sh .circ = true :: rest) (hW : Sh .wires = wires) (hT : Sh .tmp = []) :
    let r1 := rest.drop 4
    let p1 := takeUnary r1
    let p2 := takeUnary p1.2
    let outBit := evalGateTable (rest[0]?.getD false) (rest[1]?.getD false)
      (rest[2]?.getD false) (rest[3]?.getD false)
      (wires[p1.1]?.getD false) (wires[p2.1]?.getD false)
    let eNext : CircSt := (rest[0]?.getD false, rest[1]?.getD false,
      rest[2]?.getD false, rest[3]?.getD false, wires[p1.1]?.getD false, outBit)
    EvalsToInTime (sigmaTM p q hV).step
      (mkHostCfg (SigmaL.evLoop (dp := p.natDegree) (dq := q.natDegree)) r e hV.tm.initialState
        Sh (fun _ => []))
      (some (mkHostCfg .evLoop none eNext hV.tm.initialState
        (Function.update (Function.update Sh .circ p2.2) .wires (wires ++ [outBit])) (fun _ => [])))
      (4 * wires.length + 2 * (true :: rest).length + 8) := by
  intro r1 p1 p2 outBit eNext
  set e1 : CircSt := (rest[0]?.getD false, rest[1]?.getD false,
    rest[2]?.getD false, rest[3]?.getD false, e.2.2.2.2.1, e.2.2.2.2.2)
  set Sh1 := Function.update Sh .circ r1
  have hLoop : (sigmaTM p q hV).step
      (mkHostCfg (SigmaL.evLoop (dp := p.natDegree) (dq := q.natDegree)) r e hV.tm.initialState
        Sh (fun _ => [])) =
      some (mkHostCfg .evGetA none e1 hV.tm.initialState Sh1 (fun _ => [])) := by
    apply host_step_eq (k₀ := SigmaK.inp) (k₁ := SigmaK.inp) (main := SigmaL.parseX)
      (initS := (none, initCircSt)) (retOf := fun _ => .lvAfterV) (prog := sigmaProg p q hV)
    simp only [sigmaProg, TM2.stepAux, combineStk_inl, hC, List.head?_cons, List.tail_cons,
      Option.isSome_some, Option.getD_some, cond_true, update_combineStk_inl, Function.update_self,
      setT00, setT01, setT10, setT11, list_tail4_eq_drop4, mkHostCfg]
    congr 1
    · rw [list_tail_getElem3, list_tail_getElem2, list_tail_getElem1, list_tail_getElem0]
    · funext j
      cases j with
      | inl hj =>
        by_cases h : hj = .circ
        · subst h; simp [combineStk, Sh1, r1]
        · simp [combineStk, Sh1, h]
      | inr hj => simp [combineStk]
  have hGetA := eval_wireGet (k₀ := SigmaK.inp) (k₁ := SigmaK.inp) (main := SigmaL.parseX)
    (initS := (none, initCircSt)) (retOf := fun _ => .lvAfterV) (prog := sigmaProg p q hV)
    (by decide : SigmaK.circ ≠ SigmaK.wires) (by decide : SigmaK.circ ≠ SigmaK.tmp)
    (by decide : SigmaK.wires ≠ SigmaK.tmp) setA .evGetA .evRestA rfl e1 hV.tm.initialState
    (fun _ => []) r1 wires none Sh1 (by simp [Sh1]) (by simp [Sh1, hW])
  set e2 := setA e1 (wires[p1.1]?.getD false)
  set Sh2 := Function.update (Function.update (Function.update Sh1 .circ p1.2)
    .wires (wires.drop p1.1)) .tmp ((wires.take p1.1).reverse ++ Sh1 .tmp)
  have hRestA := eval_move (k₀ := SigmaK.inp) (k₁ := SigmaK.inp) (main := SigmaL.parseX)
    (initS := (none, initCircSt)) (retOf := fun _ => .lvAfterV) (prog := sigmaProg p q hV)
    (by decide : SigmaK.tmp ≠ SigmaK.wires) .evRestA .evGetB rfl e2 hV.tm.initialState
    (fun _ => []) (wires.take p1.1).reverse none Sh2 (by simp [Sh2, Sh1, hT])
  set Sh3 := Function.update (Function.update Sh2 .tmp [])
    .wires ((wires.take p1.1).reverse.reverse ++ Sh2 .wires)
  set ShA := Function.update Sh .circ p1.2
  have hSh3 : Sh3 = ShA := by
    funext j
    cases j with
    | wires =>
      simp [Sh3, Sh2, ShA, hW, List.take_append_drop]
    | tmp => simp [Sh3, Sh2, ShA, hT]
    | circ => simp [Sh3, Sh2, ShA]
    | _ => simp [Sh3, Sh2, Sh1, ShA]
  rw [hSh3] at hRestA
  have hGetB := eval_wireGet (k₀ := SigmaK.inp) (k₁ := SigmaK.inp) (main := SigmaL.parseX)
    (initS := (none, initCircSt)) (retOf := fun _ => .lvAfterV) (prog := sigmaProg p q hV)
    (by decide : SigmaK.circ ≠ SigmaK.wires) (by decide : SigmaK.circ ≠ SigmaK.tmp)
    (by decide : SigmaK.wires ≠ SigmaK.tmp) setGateOut .evGetB .evRestB rfl e2 hV.tm.initialState
    (fun _ => []) p1.2 wires none ShA (by simp [ShA]) (by simp [ShA, hW])
  have heNext : setGateOut e2 (wires[p2.1]?.getD false) = eNext := rfl
  rw [heNext] at hGetB
  set Sh4 := Function.update (Function.update (Function.update ShA .circ p2.2)
    .wires (wires.drop p2.1)) .tmp ((wires.take p2.1).reverse ++ ShA .tmp)
  have hRestB := eval_move (k₀ := SigmaK.inp) (k₁ := SigmaK.inp) (main := SigmaL.parseX)
    (initS := (none, initCircSt)) (retOf := fun _ => .lvAfterV) (prog := sigmaProg p q hV)
    (by decide : SigmaK.tmp ≠ SigmaK.wires) .evRestB .evApp1 rfl eNext hV.tm.initialState
    (fun _ => []) (wires.take p2.1).reverse none Sh4 (by simp [Sh4, ShA, hT])
  set Sh5 := Function.update (Function.update Sh4 .tmp [])
    .wires ((wires.take p2.1).reverse.reverse ++ Sh4 .wires)
  set ShB := Function.update Sh .circ p2.2
  have hSh5 : Sh5 = ShB := by
    funext j
    cases j with
    | wires => simp [Sh5, Sh4, ShB, hW, List.take_append_drop]
    | tmp => simp [Sh5, Sh4, ShB, hT]
    | circ => simp [Sh5, Sh4, ShB]
    | _ => simp [Sh5, Sh4, ShA, ShB]
  rw [hSh5] at hRestB
  have hApp1 := eval_move (k₀ := SigmaK.inp) (k₁ := SigmaK.inp) (main := SigmaL.parseX)
    (initS := (none, initCircSt)) (retOf := fun _ => .lvAfterV) (prog := sigmaProg p q hV)
    (by decide : SigmaK.wires ≠ SigmaK.tmp) .evApp1 .evApp2 rfl eNext hV.tm.initialState
    (fun _ => []) wires none ShB (by simp [ShB, hW])
  set Sh6 := Function.update (Function.update ShB .wires []) .tmp (wires.reverse ++ ShB .tmp)
  set Sh7 := Function.update Sh6 .wires [outBit]
  have hApp2 : (sigmaTM p q hV).step (mkHostCfg .evApp2 none eNext hV.tm.initialState Sh6 (fun _ => [])) =
      some (mkHostCfg .evApp3 none eNext hV.tm.initialState Sh7 (fun _ => [])) := by
    apply host_step_eq (k₀ := SigmaK.inp) (k₁ := SigmaK.inp) (main := SigmaL.parseX)
      (initS := (none, initCircSt)) (retOf := fun _ => .lvAfterV) (prog := sigmaProg p q hV)
    simp [sigmaProg, TM2.stepAux, update_combineStk_inl, mkHostCfg, Sh7, Sh6, eNext]
  have hApp3 := eval_move (k₀ := SigmaK.inp) (k₁ := SigmaK.inp) (main := SigmaL.parseX)
    (initS := (none, initCircSt)) (retOf := fun _ => .lvAfterV) (prog := sigmaProg p q hV)
    (by decide : SigmaK.tmp ≠ SigmaK.wires) .evApp3 .evLoop rfl eNext hV.tm.initialState
    (fun _ => []) wires.reverse none Sh7 (by simp [Sh7, Sh6, ShB, hT])
  set Sh8 := Function.update (Function.update Sh7 .tmp []) .wires (wires.reverse.reverse ++ Sh7 .wires)
  have hSh8 : Sh8 = Function.update (Function.update Sh .circ p2.2) .wires (wires ++ [outBit]) := by
    funext j; cases j <;> simp [Sh8, Sh7, Sh6, ShB, hT]
  rw [hSh8] at hApp3
  have ha := EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _ (evalsToInTime_step hLoop) hGetA) hRestA
  have hb := EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _ ha hGetB) hRestB
  have hc := EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _ hApp1 (evalsToInTime_step hApp2)) hApp3
  refine evalsToInTime_trans_le hb hc ?_
  have hp1 : (takeUnary r1).1 ≤ rest.length := by
    have h1 := takeUnary_sum_le r1
    have h2 : r1.length = rest.length - 4 := List.length_drop
    omega
  have hp2 : (takeUnary p1.2).1 ≤ rest.length := by
    have h1 := takeUnary_sum_le p1.2
    have h2 : p1.2.length ≤ r1.length := takeUnary_snd_length_le r1
    have h3 : r1.length = rest.length - 4 := List.length_drop
    omega
  simp only [List.length_reverse, List.length_take, List.length_cons]
  omega

/-- Full circuit evaluation loop: computes `evalEncodedCircuitAux c wires` in polynomial steps. -/
def sigmaTM_evalCirc (p q : Polynomial ℕ) {V : List Bool × List Bool × List Bool → Bool}
    (hV : TM2ComputableInPolyTime (BitstringEncoding.bitEncode (α := List Bool × List Bool × List Bool))
      (BitstringEncoding.bitEncode (α := Bool)) V) :
    ∀ (n : ℕ) (c wires : List Bool) (r : Option Bool) (e : CircSt) (Sh : SigmaK → List Bool),
      c.length ≤ n → Sh .circ = c → Sh .wires = wires → Sh .tmp = [] →
      Σ (e' : CircSt) (Sh' : SigmaK → List Bool),
        PProd
          (e'.2.2.2.2.2 = evalEncodedCircuitAux c wires ∧
            (∀ k, k ≠ .circ → k ≠ .wires → k ≠ .tmp → Sh' k = Sh k) ∧
            (Sh' .circ).length ≤ c.length ∧
            (Sh' .wires).length ≤ wires.length + c.length ∧
            (Sh' .tmp).length ≤ wires.length + c.length)
          (EvalsToInTime (sigmaTM p q hV).step
            (mkHostCfg (SigmaL.evLoop (dp := p.natDegree) (dq := q.natDegree)) r e hV.tm.initialState
              Sh (fun _ => []))
            (some (mkHostCfg .evDone none e' hV.tm.initialState Sh' (fun _ => [])))
            ((c.length + 1) * (4 * (wires.length + c.length) + 2 * c.length + 10)))
  | n, [], wires, r, e, Sh, _, hC, hW, hT => by
    refine ⟨setOut e (wires[0]?.getD false), Sh, ⟨⟨by simp [setOut, evalEncodedCircuitAux],
      fun k _ _ _ => rfl, by simp [hC], by simp [hW], by simp [hT]⟩, ?_⟩⟩
    refine evalsToInTime_mono (evalsToInTime_step ?_) (by simp)
    apply host_step_eq (k₀ := SigmaK.inp) (k₁ := SigmaK.inp) (main := SigmaL.parseX)
      (initS := (none, initCircSt)) (retOf := fun _ => .lvAfterV) (prog := sigmaProg p q hV)
    simp only [sigmaProg, TM2.stepAux, combineStk_inl, hC, List.head?_nil, List.tail_nil,
      Option.isSome_none, cond_false, update_combineStk_inl, Function.update_of_ne
        (by decide : SigmaK.wires ≠ SigmaK.circ), hW, list_tail_getElem0, mkHostCfg]
    congr 2
    funext j; cases j <;> simp [hC]
  | n, false :: rest, wires, r, e, Sh, _, hC, hW, hT => by
    set Sh1 := Function.update Sh .circ rest
    have h1 : (sigmaTM p q hV).step
        (mkHostCfg (SigmaL.evLoop (dp := p.natDegree) (dq := q.natDegree)) r e hV.tm.initialState
          Sh (fun _ => [])) =
        some (mkHostCfg .evFinal (some false) e hV.tm.initialState Sh1 (fun _ => [])) := by
      apply host_step_eq (k₀ := SigmaK.inp) (k₁ := SigmaK.inp) (main := SigmaL.parseX)
        (initS := (none, initCircSt)) (retOf := fun _ => .lvAfterV) (prog := sigmaProg p q hV)
      simp [sigmaProg, TM2.stepAux, hC, update_combineStk_inl, mkHostCfg, Sh1]
    have h2 := eval_wireGet (k₀ := SigmaK.inp) (k₁ := SigmaK.inp) (main := SigmaL.parseX)
      (initS := (none, initCircSt)) (retOf := fun _ => .lvAfterV) (prog := sigmaProg p q hV)
      (by decide : SigmaK.circ ≠ SigmaK.wires) (by decide : SigmaK.circ ≠ SigmaK.tmp)
      (by decide : SigmaK.wires ≠ SigmaK.tmp) setOut .evFinal .evDone rfl e hV.tm.initialState
      (fun _ => []) rest wires (some false) Sh1 (by simp [Sh1]) (by simp [Sh1, hW])
    set Sh' := Function.update (Function.update (Function.update Sh1 .circ (takeUnary rest).2)
      .wires (wires.drop (takeUnary rest).1))
      .tmp ((wires.take (takeUnary rest).1).reverse ++ Sh1 .tmp)
    refine ⟨setOut e (wires[(takeUnary rest).1]?.getD false), Sh', ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩⟩
    · simp [setOut, evalEncodedCircuitAux]
    · intro k hkC hkW hkT; simp [Sh', Sh1, hkC, hkW, hkT]
    · have hle := takeUnary_snd_length_le rest
      simp only [Sh', Function.update_of_ne (by decide : SigmaK.circ ≠ SigmaK.tmp),
        Function.update_of_ne (by decide : SigmaK.circ ≠ SigmaK.wires), Function.update_self,
        List.length_cons]
      omega
    · simp only [Sh', Function.update_of_ne (by decide : SigmaK.wires ≠ SigmaK.tmp),
        Function.update_self, List.length_drop, List.length_cons]
      omega
    · simp only [Sh', Sh1, Function.update_self, Function.update_of_ne (by decide : SigmaK.tmp ≠ SigmaK.circ),
        hT, List.append_nil, List.length_reverse, List.length_take, List.length_cons]
      omega
    · refine evalsToInTime_trans_le (evalsToInTime_step h1) h2 ?_
      have hsum := takeUnary_sum_le rest
      simp only [List.length_cons]
      nlinarith
  | 0, true :: _, _, _, _, _, hlen, _, _, _ => by simp at hlen
  | n + 1, true :: rest, wires, r, e, Sh, hlen, hC, hW, hT => by
    set r1 := rest.drop 4
    set p1 := takeUnary r1
    set p2 := takeUnary p1.2
    set outBit := evalGateTable (rest[0]?.getD false) (rest[1]?.getD false)
      (rest[2]?.getD false) (rest[3]?.getD false)
      (wires[p1.1]?.getD false) (wires[p2.1]?.getD false)
    set eNext : CircSt := (rest[0]?.getD false, rest[1]?.getD false,
      rest[2]?.getD false, rest[3]?.getD false, wires[p1.1]?.getD false, outBit)
    set ShNext := Function.update (Function.update Sh .circ p2.2) .wires (wires ++ [outBit])
    have hGate := sigmaTM_evalGateStep p q hV rest wires r e Sh hC hW hT
    have hp2len : p2.2.length ≤ rest.length := by
      have h1 : p2.2.length ≤ p1.2.length := takeUnary_snd_length_le p1.2
      have h2 : p1.2.length ≤ r1.length := takeUnary_snd_length_le r1
      have h3 : r1.length = rest.length - 4 := List.length_drop
      omega
    obtain ⟨e', Sh', ⟨⟨hout, hpres, hlenC, hlenW, hlenT⟩, hRec⟩⟩ :=
      sigmaTM_evalCirc p q hV n p2.2 (wires ++ [outBit]) none eNext ShNext
        (by simp only [List.length_cons] at hlen; omega)
        (by simp [ShNext]) (by simp [ShNext]) (by simp [ShNext, hT])
    refine ⟨e', Sh', ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩⟩
    · rw [hout]; rw [evalEncodedCircuitAux]
    · intro k hkC hkW hkT
      exact (hpres k hkC hkW hkT).trans (by simp [ShNext, hkC, hkW])
    · simp only [List.length_cons]; omega
    · simp only [List.length_append, List.length_cons, List.length_nil] at hlenW ⊢; omega
    · simp only [List.length_append, List.length_cons, List.length_nil] at hlenT ⊢; omega
    · refine evalsToInTime_trans_le hGate hRec ?_
      have hWC : (wires ++ [outBit]).length + p2.2.length ≤ wires.length + (true :: rest).length := by
        simp only [List.length_append, List.length_cons, List.length_nil]; omega
      have hC' : p2.2.length + 1 ≤ (true :: rest).length := by
        simp only [List.length_cons]; omega
      nlinarith

/-- Step budget for one self-reduction loop iteration in `sigmaTM`. -/
def sigmaIterBound (N P Q TV : ℕ) : ℕ :=
  (N + 1) * (14 * N + 8 * P + 8 * Q + 22) + 20 * N + 8 * P + 12 * Q + TV + 60

/-- Phase 3 of `sigmaTM`: self-reduction loop computing `selfReduceAux p q V x w y pref k`. -/
def sigmaTM_loop (p q : Polynomial ℕ) {V : List Bool × List Bool × List Bool → Bool}
    (hV : TM2ComputableInPolyTime (BitstringEncoding.bitEncode (α := List Bool × List Bool × List Bool))
      (BitstringEncoding.bitEncode (α := Bool)) V)
    (x w y : List Bool) (N P Q TV : ℕ)
    (hxN : x.length ≤ N) (hwN : w.length ≤ N) (hyN : y.length ≤ N)
    (hP : p.eval x.length ≤ P) (hQ : q.eval x.length ≤ Q)
    (hyP : y.length ≤ p.eval x.length)
    (hTV : ∀ z : List Bool, z.length ≤ q.eval x.length →
      hV.time.eval (BitstringEncoding.bitEncode (x, y, z)).length ≤ TV) :
    ∀ (k : ℕ) (pref : List Bool) (r : Option Bool) (e : CircSt),
      pref.length + k = q.eval x.length →
      EvalsToInTime (sigmaTM p q hV).step
        (mkHostCfg (SigmaL.loopCallV (dp := p.natDegree) (dq := q.natDegree)) r e hV.tm.initialState
          (sigmaLoopStk x w y pref (p.eval x.length - y.length) k) (fun _ => []))
        (some (haltList (sigmaTM p q hV) [selfReduceAux p q V x w y pref k]))
        ((k + 1) * sigmaIterBound N P Q TV)
  | 0, pref, r, e, hpk => by
    have hprefQ : pref.length ≤ q.eval x.length := by omega
    have htv := hTV pref hprefQ
    have hCall := sigmaTM_callV p q hV x w y pref (p.eval x.length - y.length) 0 r e
    cases hVb : V (x, y, pref) with
    | true =>
      simp only [hVb, ↓reduceIte] at hCall
      have hCl := sigmaTM_clean p q hV true (some true) e
        (Function.update (sigmaLoopStk x w y pref (p.eval x.length - y.length) 0) .inp [true])
        (by simp)
      refine evalsToInTime_trans_le hCall (by simpa [selfReduceAux, hVb] using hCl) ?_
      simp only [sigmaLoopStk, Function.update_of_ne (by decide : SigmaK.x ≠ SigmaK.inp),
        Function.update_of_ne (by decide : SigmaK.w ≠ SigmaK.inp),
        Function.update_of_ne (by decide : SigmaK.y ≠ SigmaK.inp),
        Function.update_of_ne (by decide : SigmaK.pref ≠ SigmaK.inp),
        Function.update_of_ne (by decide : SigmaK.pRem ≠ SigmaK.inp),
        Function.update_of_ne (by decide : SigmaK.qRem ≠ SigmaK.inp),
        Function.update_of_ne (by decide : SigmaK.wires ≠ SigmaK.inp),
        Function.update_of_ne (by decide : SigmaK.circ ≠ SigmaK.inp),
        Function.update_of_ne (by decide : SigmaK.mulTmp ≠ SigmaK.inp),
        Function.update_of_ne (by decide : SigmaK.tmp ≠ SigmaK.inp),
        List.length_reverse, List.length_replicate, List.length_nil, sigmaIterBound]
      have hsub : p.eval x.length - y.length ≤ P := by omega
      nlinarith
    | false =>
      simp only [hVb, Bool.false_eq_true, ↓reduceIte] at hCall
      set Sh0 := sigmaLoopStk x w y pref (p.eval x.length - y.length) 0
      set ShF := Function.update Sh0 .inp [false]
      have hDec : (sigmaTM p q hV).step
          (mkHostCfg .loopDecQ (some false) e hV.tm.initialState Sh0 (fun _ => [])) =
          some (mkHostCfg .cleanX none e hV.tm.initialState ShF (fun _ => [])) := by
        apply host_step_eq (k₀ := SigmaK.inp) (k₁ := SigmaK.inp) (main := SigmaL.parseX)
          (initS := (none, initCircSt)) (retOf := fun _ => .lvAfterV) (prog := sigmaProg p q hV)
        simp only [sigmaProg, TM2.stepAux, combineStk_inl, Sh0, sigmaLoopStk, List.replicate_zero,
          List.head?_nil, List.tail_nil, Option.isSome_none, cond_false, update_combineStk_inl,
          mkHostCfg]
        congr 2; funext j; cases j <;> simp [ShF, Sh0, sigmaLoopStk]
      have hCl := sigmaTM_clean p q hV false none e ShF (by simp [ShF])
      have hall := EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _ hCall (evalsToInTime_step hDec)) hCl
      refine evalsToInTime_mono (by simpa [selfReduceAux, hVb] using hall) ?_
      simp only [ShF, Sh0, sigmaLoopStk,
        Function.update_of_ne (by decide : SigmaK.x ≠ SigmaK.inp),
        Function.update_of_ne (by decide : SigmaK.w ≠ SigmaK.inp),
        Function.update_of_ne (by decide : SigmaK.y ≠ SigmaK.inp),
        Function.update_of_ne (by decide : SigmaK.pref ≠ SigmaK.inp),
        Function.update_of_ne (by decide : SigmaK.pRem ≠ SigmaK.inp),
        Function.update_of_ne (by decide : SigmaK.qRem ≠ SigmaK.inp),
        Function.update_of_ne (by decide : SigmaK.wires ≠ SigmaK.inp),
        Function.update_of_ne (by decide : SigmaK.circ ≠ SigmaK.inp),
        Function.update_of_ne (by decide : SigmaK.mulTmp ≠ SigmaK.inp),
        Function.update_of_ne (by decide : SigmaK.tmp ≠ SigmaK.inp),
        List.length_reverse, List.length_replicate, List.length_nil, sigmaIterBound]
      have hsub : p.eval x.length - y.length ≤ P := by omega
      nlinarith
  | k' + 1, pref, r, e, hpk => by
    have hprefQ : pref.length ≤ q.eval x.length := by omega
    have htv := hTV pref hprefQ
    have hCall := sigmaTM_callV p q hV x w y pref (p.eval x.length - y.length) (k' + 1) r e
    cases hVb : V (x, y, pref) with
    | true =>
      simp only [hVb, ↓reduceIte] at hCall
      have hCl := sigmaTM_clean p q hV true (some true) e
        (Function.update (sigmaLoopStk x w y pref (p.eval x.length - y.length) (k' + 1)) .inp [true])
        (by simp)
      refine evalsToInTime_trans_le hCall (by simpa [selfReduceAux, hVb] using hCl) ?_
      simp only [sigmaLoopStk, Function.update_of_ne (by decide : SigmaK.x ≠ SigmaK.inp),
        Function.update_of_ne (by decide : SigmaK.w ≠ SigmaK.inp),
        Function.update_of_ne (by decide : SigmaK.y ≠ SigmaK.inp),
        Function.update_of_ne (by decide : SigmaK.pref ≠ SigmaK.inp),
        Function.update_of_ne (by decide : SigmaK.pRem ≠ SigmaK.inp),
        Function.update_of_ne (by decide : SigmaK.qRem ≠ SigmaK.inp),
        Function.update_of_ne (by decide : SigmaK.wires ≠ SigmaK.inp),
        Function.update_of_ne (by decide : SigmaK.circ ≠ SigmaK.inp),
        Function.update_of_ne (by decide : SigmaK.mulTmp ≠ SigmaK.inp),
        Function.update_of_ne (by decide : SigmaK.tmp ≠ SigmaK.inp),
        List.length_reverse, List.length_replicate, List.length_nil, sigmaIterBound]
      have hsub : p.eval x.length - y.length ≤ P := by omega
      have hle1 : sigmaIterBound N P Q TV ≤ (k' + 1 + 1) * sigmaIterBound N P Q TV :=
        Nat.le_mul_of_pos_left _ (by omega)
      have h1 : 2 * x.length + 2 * y.length + 2 * pref.length +
          hV.time.eval (BitstringEncoding.bitEncode (x, y, pref)).length + 10 +
          (x.length + w.length + y.length + pref.length + (p.eval x.length - y.length) + (k' + 1) + 0 + 0 + 0 + 0 + 11) ≤
          sigmaIterBound N P Q TV := by
        unfold sigmaIterBound; nlinarith
      exact h1.trans hle1
    | false =>
      simp only [hVb, Bool.false_eq_true, ↓reduceIte] at hCall
      set Sh0 := sigmaLoopStk x w y pref (p.eval x.length - y.length) (k' + 1)
      set Sh1 := sigmaLoopStk x w y pref (p.eval x.length - y.length) k'
      have hDec : (sigmaTM p q hV).step
          (mkHostCfg .loopDecQ (some false) e hV.tm.initialState Sh0 (fun _ => [])) =
          some (mkHostCfg .packQ1 (some true) e hV.tm.initialState Sh1 (fun _ => [])) := by
        apply host_step_eq (k₀ := SigmaK.inp) (k₁ := SigmaK.inp) (main := SigmaL.parseX)
          (initS := (none, initCircSt)) (retOf := fun _ => .lvAfterV) (prog := sigmaProg p q hV)
        simp only [sigmaProg, TM2.stepAux, combineStk_inl, Sh0, sigmaLoopStk, List.replicate_succ,
          List.head?_cons, List.tail_cons, Option.isSome_some, cond_true, update_combineStk_inl,
          mkHostCfg]
        congr 2; funext j; cases j <;> simp [Sh1, Sh0, sigmaLoopStk]
      have hPk1 := sigmaTM_pack1 p q hV x w y pref (p.eval x.length - y.length) k' (some true) e
      set tailW := BitstringEncoding.delimit (pref ++ [false]) ++
        List.replicate (2 * (p.eval x.length - y.length) + 2 * k') false
      have hPk2 := sigmaTM_pack2 p q hV x w y pref (p.eval x.length - y.length) k' e tailW
      set wires0 := packTriple p q x y (pref ++ [false])
      have hwiresEq : BitstringEncoding.delimit x ++ BitstringEncoding.delimit y ++ tailW = wires0 := by
        have hqk : q.eval x.length - (pref ++ [false]).length = k' := by
          simp only [List.length_append, List.length_singleton]; omega
        simp only [wires0, packTriple, tailW, hqk, List.append_assoc]
      set ShEv0 := Function.update (Function.update Sh1 .wires wires0) .circ w
      rw [hwiresEq] at hPk2
      obtain ⟨e', ShEv1, ⟨⟨hbOut, hpres, hlenC, hlenW, hlenT⟩, hEval⟩⟩ :=
        sigmaTM_evalCirc p q hV w.length w wires0 none e ShEv0 le_rfl
          (by simp [ShEv0]) (by simp [ShEv0]) (by simp [ShEv0, Sh1, sigmaLoopStk])
      set b := evalEncodedCircuit w wires0
      have hbEq : e'.2.2.2.2.2 = b := hbOut
      set ShDone := Function.update ShEv1 .pref ((!b) :: ShEv1 .pref)
      have hDone : (sigmaTM p q hV).step
          (mkHostCfg .evDone none e' hV.tm.initialState ShEv1 (fun _ => [])) =
          some (mkHostCfg .evCleanC none e' hV.tm.initialState ShDone (fun _ => [])) := by
        apply host_step_eq (k₀ := SigmaK.inp) (k₁ := SigmaK.inp) (main := SigmaL.parseX)
          (initS := (none, initCircSt)) (retOf := fun _ => .lvAfterV) (prog := sigmaProg p q hV)
        simp only [sigmaProg, TM2.stepAux, combineStk_inl, update_combineStk_inl, hbEq, mkHostCfg]
        rfl
      have hClC := eval_clear (k₀ := SigmaK.inp) (k₁ := SigmaK.inp) (main := SigmaL.parseX)
        (initS := (none, initCircSt)) (retOf := fun _ => .lvAfterV) (prog := sigmaProg p q hV)
        .circ .evCleanC .evCleanW rfl e' hV.tm.initialState (fun _ => []) (ShDone .circ) none ShDone rfl
      set ShC1 := Function.update ShDone .circ []
      have hClW := eval_clear (k₀ := SigmaK.inp) (k₁ := SigmaK.inp) (main := SigmaL.parseX)
        (initS := (none, initCircSt)) (retOf := fun _ => .lvAfterV) (prog := sigmaProg p q hV)
        .wires .evCleanW .evCleanT rfl e' hV.tm.initialState (fun _ => []) (ShC1 .wires) none ShC1 rfl
      set ShC2 := Function.update ShC1 .wires []
      have hClT := eval_clear (k₀ := SigmaK.inp) (k₁ := SigmaK.inp) (main := SigmaL.parseX)
        (initS := (none, initCircSt)) (retOf := fun _ => .lvAfterV) (prog := sigmaProg p q hV)
        .tmp .evCleanT .loopCallV rfl e' hV.tm.initialState (fun _ => []) (ShC2 .tmp) none ShC2 rfl
      set ShNext := Function.update ShC2 .tmp []
      have hShNext : ShNext = sigmaLoopStk x w y (pref ++ [!b]) (p.eval x.length - y.length) k' := by
        funext j
        cases j with
        | circ => simp [ShNext, ShC2, ShC1, sigmaLoopStk]
        | wires => simp [ShNext, ShC2, sigmaLoopStk]
        | tmp => simp [ShNext, sigmaLoopStk]
        | pref =>
          have hp0 : ShEv1 .pref = pref.reverse :=
            (hpres .pref (by decide) (by decide) (by decide)).trans (by simp [ShEv0, Sh1, sigmaLoopStk])
          simp [ShNext, ShC2, ShC1, ShDone, hp0, sigmaLoopStk, List.reverse_append]
        | inp =>
          have h0 : ShEv1 .inp = [] :=
            (hpres .inp (by decide) (by decide) (by decide)).trans (by simp [ShEv0, Sh1, sigmaLoopStk])
          simp [ShNext, ShC2, ShC1, ShDone, h0, sigmaLoopStk]
        | x =>
          have h0 : ShEv1 .x = x :=
            (hpres .x (by decide) (by decide) (by decide)).trans (by simp [ShEv0, Sh1, sigmaLoopStk])
          simp [ShNext, ShC2, ShC1, ShDone, h0, sigmaLoopStk]
        | w =>
          have h0 : ShEv1 .w = w :=
            (hpres .w (by decide) (by decide) (by decide)).trans (by simp [ShEv0, Sh1, sigmaLoopStk])
          simp [ShNext, ShC2, ShC1, ShDone, h0, sigmaLoopStk]
        | y =>
          have h0 : ShEv1 .y = y :=
            (hpres .y (by decide) (by decide) (by decide)).trans (by simp [ShEv0, Sh1, sigmaLoopStk])
          simp [ShNext, ShC2, ShC1, ShDone, h0, sigmaLoopStk]
        | pRem =>
          have h0 : ShEv1 .pRem = List.replicate (p.eval x.length - y.length) true :=
            (hpres .pRem (by decide) (by decide) (by decide)).trans (by simp [ShEv0, Sh1, sigmaLoopStk])
          simp [ShNext, ShC2, ShC1, ShDone, h0, sigmaLoopStk]
        | qRem =>
          have h0 : ShEv1 .qRem = List.replicate k' true :=
            (hpres .qRem (by decide) (by decide) (by decide)).trans (by simp [ShEv0, Sh1, sigmaLoopStk])
          simp [ShNext, ShC2, ShC1, ShDone, h0, sigmaLoopStk]
        | mulTmp =>
          have h0 : ShEv1 .mulTmp = [] :=
            (hpres .mulTmp (by decide) (by decide) (by decide)).trans (by simp [ShEv0, Sh1, sigmaLoopStk])
          simp [ShNext, ShC2, ShC1, ShDone, h0, sigmaLoopStk]
      rw [hShNext] at hClT
      have hRec := sigmaTM_loop p q hV x w y N P Q TV hxN hwN hyN hP hQ hyP hTV
        k' (pref ++ [!b]) none e' (by simp only [List.length_append, List.length_singleton]; omega)
      have ha := EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _ hCall (evalsToInTime_step hDec))
        (EvalsToInTime.trans _ _ _ _ _ _ hPk1 hPk2)
      have hb := EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _ hEval (evalsToInTime_step hDone))
        (EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _ hClC hClW) hClT)
      have hIter : EvalsToInTime (sigmaTM p q hV).step
          (mkHostCfg .loopCallV r e hV.tm.initialState Sh0 (fun _ => []))
          (some (mkHostCfg .loopCallV none e' hV.tm.initialState
            (sigmaLoopStk x w y (pref ++ [!b]) (p.eval x.length - y.length) k') (fun _ => [])))
          (sigmaIterBound N P Q TV) := by
        refine evalsToInTime_trans_le ha hb ?_
        have hwLen : wires0.length = packLen p q x.length :=
          length_packTriple p q x y (pref ++ [false]) hyP
            (by simp only [List.length_append, List.length_singleton]; omega)
        have hwLe : wires0.length ≤ 2 * N + 2 * P + 2 * Q + 3 := by
          rw [hwLen]; unfold packLen; omega
        have hDC : (ShDone .circ).length ≤ N := by
          simp only [ShDone, Function.update_of_ne (by decide : SigmaK.circ ≠ SigmaK.pref)]; omega
        have hDW : (ShC1 .wires).length ≤ 3 * N + 2 * P + 2 * Q + 3 := by
          simp only [ShC1, ShDone, Function.update_of_ne (by decide : SigmaK.wires ≠ SigmaK.circ),
            Function.update_of_ne (by decide : SigmaK.wires ≠ SigmaK.pref)]
          omega
        have hDT : (ShC2 .tmp).length ≤ 3 * N + 2 * P + 2 * Q + 3 := by
          simp only [ShC2, ShC1, ShDone,
            Function.update_of_ne (by decide : SigmaK.tmp ≠ SigmaK.wires),
            Function.update_of_ne (by decide : SigmaK.tmp ≠ SigmaK.circ),
            Function.update_of_ne (by decide : SigmaK.tmp ≠ SigmaK.pref)]
          omega
        have hEvBound : (w.length + 1) * (4 * (wires0.length + w.length) + 2 * w.length + 10) ≤
            (N + 1) * (14 * N + 8 * P + 8 * Q + 22) := by
          apply Nat.mul_le_mul (by omega) (by omega)
        unfold sigmaIterBound
        omega
      have hStep := evalsToInTime_trans_le (m := (k' + 1 + 1) * sigmaIterBound N P Q TV)
        hIter hRec (by ring_nf; exact le_rfl)
      simpa [selfReduceAux, hVb, b, wires0] using hStep

noncomputable def sigmaTimePoly (p q tV : Polynomial ℕ) : Polynomial ℕ :=
  let X := Polynomial.X (R := ℕ)
  let C := Polynomial.C (R := ℕ)
  let tVc := tV.comp (C 12 * X + C 3 * q + C 2)
  let iterP := (X + C 1) * (C 14 * X + C 8 * p + C 8 * q + C 22) +
    C 20 * X + C 8 * p + C 12 * q + tVc + C 60
  C 10 * X + C 2 * p + C 2 * q +
    C (p.natDegree + 1) * (p.comp (X + C 1) * (C 2 * X + C 4) + C 3) +
    C (q.natDegree + 1) * (q.comp (X + C 1) * (C 2 * X + C 4) + C 3) +
    (q + C 1) * iterP + C 50

lemma eval_sigmaTimePoly (p q tV : Polynomial ℕ) (N : ℕ) :
    (sigmaTimePoly p q tV).eval N =
      10 * N + 2 * p.eval N + 2 * q.eval N +
        (p.natDegree + 1) * (p.eval (N + 1) * (2 * N + 4) + 3) +
        (q.natDegree + 1) * (q.eval (N + 1) * (2 * N + 4) + 3) +
        (q.eval N + 1) * sigmaIterBound N (p.eval N) (q.eval N)
          (tV.eval (12 * N + 3 * q.eval N + 2)) + 50 := by
  unfold sigmaTimePoly sigmaIterBound
  simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_X]

/-- Full execution proof for `sigmaTM`: computes `V_sigma p q V` in `sigmaTimePoly` steps. -/
noncomputable def sigmaTM_outputs (p q : Polynomial ℕ) {V : List Bool × List Bool × List Bool → Bool}
    (hV : TM2ComputableInPolyTime (BitstringEncoding.bitEncode (α := List Bool × List Bool × List Bool))
      (BitstringEncoding.bitEncode (α := Bool)) V)
    (a : List Bool × List Bool × List Bool) :
    TM2OutputsInTime (sigmaTM p q hV)
      (BitstringEncoding.bitEncode a)
      (some (BitstringEncoding.bitEncode (V_sigma p q V a)))
      ((sigmaTimePoly p q hV.time).eval (BitstringEncoding.bitEncode a).length) := by
  rcases a with ⟨x, w, y⟩
  set N := (BitstringEncoding.bitEncode (x, w, y)).length
  have hN : N = 6 * x.length + 6 * w.length + 3 * y.length + 2 := length_bitEncode_triple x w y
  have hxN : x.length ≤ N := by omega
  have hwN : w.length ≤ N := by omega
  have hyN : y.length ≤ N := by omega
  have hP : p.eval x.length ≤ p.eval N := poly_eval_mono p hxN
  have hQ : q.eval x.length ≤ q.eval N := poly_eval_mono q hxN
  have hParse := sigmaTM_parse p q hV x w y
  set ShA : SigmaK → List Bool := fun | .x => x | .w => w | .y => y | _ => []
  have hHorP := eval_horner (k₀ := SigmaK.inp) (k₁ := SigmaK.inp) (main := SigmaL.parseX)
    (initS := (none, initCircSt)) (retOf := fun _ => .lvAfterV) (prog := sigmaProg p q hV) p
    (by decide : SigmaK.x ≠ SigmaK.pRem) (by decide : SigmaK.x ≠ SigmaK.mulTmp)
    (by decide : SigmaK.x ≠ SigmaK.tmp) (by decide : SigmaK.pRem ≠ SigmaK.mulTmp)
    (by decide : SigmaK.pRem ≠ SigmaK.tmp) (by decide : SigmaK.mulTmp ≠ SigmaK.tmp)
    .hornerP .cmpY (fun _ _ => rfl) none initCircSt hV.tm.initialState ShA (fun _ => [])
    (by simp [ShA]) (by simp [ShA]) (by simp [ShA])
  have hShAx : ShA .x = x := rfl
  rw [hShAx] at hHorP
  set ShB := Function.update ShA .pRem (List.replicate (p.eval x.length) true)
  have hToCmp := EvalsToInTime.trans _ _ _ _ _ _ hParse hHorP
  by_cases hyP : y.length ≤ p.eval x.length
  · have hCmp := eval_cmpLen_le (k₀ := SigmaK.inp) (k₁ := SigmaK.inp) (main := SigmaL.parseX)
      (initS := (none, initCircSt)) (retOf := fun _ => .lvAfterV) (prog := sigmaProg p q hV)
      (by decide : SigmaK.y ≠ SigmaK.pRem) (by decide : SigmaK.y ≠ SigmaK.tmp)
      (by decide : SigmaK.pRem ≠ SigmaK.tmp) .cmpY .restY .fail rfl initCircSt hV.tm.initialState
      (fun _ => []) y (List.replicate (p.eval x.length) true) none ShB
      (by simp [ShB, ShA]) (by simp [ShB]) (by simp [hyP])
    set ShC := Function.update (Function.update (Function.update ShB .y [])
      .tmp (y.reverse ++ ShB .tmp)) .pRem ((List.replicate (p.eval x.length) true).drop y.length)
    have hRestY := eval_move (k₀ := SigmaK.inp) (k₁ := SigmaK.inp) (main := SigmaL.parseX)
      (initS := (none, initCircSt)) (retOf := fun _ => .lvAfterV) (prog := sigmaProg p q hV)
      (by decide : SigmaK.tmp ≠ SigmaK.y) .restY (.hornerQ ⟨0, Nat.zero_lt_succ _⟩ .toMul) rfl
      initCircSt hV.tm.initialState (fun _ => []) y.reverse none ShC (by simp [ShC, ShB, ShA])
    set ShD := Function.update (Function.update ShC .tmp []) .y (y.reverse.reverse ++ ShC .y)
    have hShD : ShD = Function.update ShA .pRem (List.replicate (p.eval x.length - y.length) true) := by
      funext j; cases j <;> simp [ShD, ShC, ShB, ShA, List.drop_replicate]
    rw [hShD] at hRestY
    set ShD' := Function.update ShA .pRem (List.replicate (p.eval x.length - y.length) true)
    have hHorQ := eval_horner (k₀ := SigmaK.inp) (k₁ := SigmaK.inp) (main := SigmaL.parseX)
      (initS := (none, initCircSt)) (retOf := fun _ => .lvAfterV) (prog := sigmaProg p q hV) q
      (by decide : SigmaK.x ≠ SigmaK.qRem) (by decide : SigmaK.x ≠ SigmaK.mulTmp)
      (by decide : SigmaK.x ≠ SigmaK.tmp) (by decide : SigmaK.qRem ≠ SigmaK.mulTmp)
      (by decide : SigmaK.qRem ≠ SigmaK.tmp) (by decide : SigmaK.mulTmp ≠ SigmaK.tmp)
      .hornerQ .loopCallV (fun _ _ => rfl) none initCircSt hV.tm.initialState ShD' (fun _ => [])
      (by simp [ShD', ShA]) (by simp [ShD', ShA]) (by simp [ShD', ShA])
    have hShD'x : ShD' .x = x := by simp [ShD', ShA]
    rw [hShD'x] at hHorQ
    have hShE : Function.update ShD' .qRem (List.replicate (q.eval x.length) true) =
        sigmaLoopStk x w y [] (p.eval x.length - y.length) (q.eval x.length) := by
      funext j; cases j <;> simp [ShD', ShA, sigmaLoopStk]
    rw [hShE] at hHorQ
    have hTV : ∀ z : List Bool, z.length ≤ q.eval x.length →
        hV.time.eval (BitstringEncoding.bitEncode (x, y, z)).length ≤
          hV.time.eval (12 * N + 3 * q.eval N + 2) := by
      intro z hz
      apply poly_eval_mono
      rw [length_bitEncode_triple]
      omega
    have hLoop := sigmaTM_loop p q hV x w y N (p.eval N) (q.eval N)
      (hV.time.eval (12 * N + 3 * q.eval N + 2)) hxN hwN hyN hP hQ hyP hTV
      (q.eval x.length) [] none initCircSt (by simp)
    have h1 := EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _ hToCmp hCmp) hRestY
    have h2 := EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _ h1 hHorQ) hLoop
    unfold TM2OutputsInTime
    simp only [V_sigma, hyP, ↓reduceIte, bitEncode_bool, Option.map_some]
    refine evalsToInTime_mono h2 ?_
    rw [eval_sigmaTimePoly]
    have hp1 : (p.natDegree + 1) * (p.eval (x.length + 1) * (2 * x.length + 4) + 3) ≤
        (p.natDegree + 1) * (p.eval (N + 1) * (2 * N + 4) + 3) := by
      have hm := poly_eval_mono p (show x.length + 1 ≤ N + 1 by omega)
      exact Nat.mul_le_mul_left _ (by nlinarith)
    have hq1 : (q.natDegree + 1) * (q.eval (x.length + 1) * (2 * x.length + 4) + 3) ≤
        (q.natDegree + 1) * (q.eval (N + 1) * (2 * N + 4) + 3) := by
      have hm := poly_eval_mono q (show x.length + 1 ≤ N + 1 by omega)
      exact Nat.mul_le_mul_left _ (by nlinarith)
    have hl1 : (q.eval x.length + 1) * sigmaIterBound N (p.eval N) (q.eval N)
          (hV.time.eval (12 * N + 3 * q.eval N + 2)) ≤
        (q.eval N + 1) * sigmaIterBound N (p.eval N) (q.eval N)
          (hV.time.eval (12 * N + 3 * q.eval N + 2)) :=
      Nat.mul_le_mul_right _ (by omega)
    rw [List.length_reverse]
    omega
  · have hlt : (List.replicate (p.eval x.length) true).length < y.length := by
      simp only [List.length_replicate]; omega
    obtain ⟨ShF, ⟨⟨hpres, hlenY, hPRem0, hlenT⟩, hCmp⟩⟩ :=
      eval_cmpLen_gt (k₀ := SigmaK.inp) (k₁ := SigmaK.inp) (main := SigmaL.parseX)
        (initS := (none, initCircSt)) (retOf := fun _ => .lvAfterV) (prog := sigmaProg p q hV)
        (by decide : SigmaK.y ≠ SigmaK.pRem) (by decide : SigmaK.y ≠ SigmaK.tmp)
        (by decide : SigmaK.pRem ≠ SigmaK.tmp) .cmpY .restY .fail rfl initCircSt hV.tm.initialState
        (fun _ => []) y (List.replicate (p.eval x.length) true) none ShB
        (by simp [ShB, ShA]) (by simp [ShB]) hlt
    have hFail := sigmaTM_fail p q hV none initCircSt ShF
      ((hpres .inp (by decide) (by decide) (by decide)).trans (by simp [ShB, ShA]))
    have hall := EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _ hToCmp hCmp) hFail
    unfold TM2OutputsInTime
    simp only [V_sigma, hyP, ↓reduceIte, bitEncode_bool, Option.map_some]
    refine evalsToInTime_mono hall ?_
    rw [eval_sigmaTimePoly]
    have hX : ShF .x = x := (hpres .x (by decide) (by decide) (by decide)).trans (by simp [ShB, ShA])
    have hW : ShF .w = w := (hpres .w (by decide) (by decide) (by decide)).trans (by simp [ShB, ShA])
    have hPr : ShF .pref = [] := (hpres .pref (by decide) (by decide) (by decide)).trans (by simp [ShB, ShA])
    have hQr : ShF .qRem = [] := (hpres .qRem (by decide) (by decide) (by decide)).trans (by simp [ShB, ShA])
    have hWi : ShF .wires = [] := (hpres .wires (by decide) (by decide) (by decide)).trans (by simp [ShB, ShA])
    have hCi : ShF .circ = [] := (hpres .circ (by decide) (by decide) (by decide)).trans (by simp [ShB, ShA])
    have hMu : ShF .mulTmp = [] := (hpres .mulTmp (by decide) (by decide) (by decide)).trans (by simp [ShB, ShA])
    have hT0 : ShB .tmp = [] := by simp [ShB, ShA]
    rw [hX, hW, hPr, hPRem0, hQr, hWi, hCi, hMu]
    rw [hT0] at hlenT
    have hp1 : (p.natDegree + 1) * (p.eval (x.length + 1) * (2 * x.length + 4) + 3) ≤
        (p.natDegree + 1) * (p.eval (N + 1) * (2 * N + 4) + 3) := by
      have hm := poly_eval_mono p (show x.length + 1 ≤ N + 1 by omega)
      exact Nat.mul_le_mul_left _ (by nlinarith)
    simp only [List.length_nil, List.length_replicate] at hlenT ⊢
    omega

theorem vSigma_isPolyTime (p q : Polynomial ℕ) {V : List Bool × List Bool × List Bool → Bool}
    (hV : IsPolyTime V) : IsPolyTime (V_sigma p q V) := by
  obtain ⟨tmV⟩ := hV
  let tmV' : TM2ComputableInPolyTime
      (BitstringEncoding.bitEncode (α := List Bool × List Bool × List Bool))
      (BitstringEncoding.bitEncode (α := Bool)) V := tmV
  exact ⟨⟨⟨sigmaTM p q tmV', Equiv.refl Bool, Equiv.refl Bool⟩,
    sigmaTimePoly p q tmV'.time, fun a => tm2Outputs_map_id (sigmaTM_outputs p q tmV' a)⟩⟩

/- ## Section 7: Correctness of Self-Reduction and Final Karp-Lipton Theorem -/

lemma selfReduceAux_sound (p q : Polynomial ℕ) (V : List Bool × List Bool × List Bool → Bool)
    (x w y : List Bool) :
    ∀ (k : ℕ) (pref : List Bool),
      selfReduceAux p q V x w y pref k = true →
      ∃ z : List Bool, z.length ≤ pref.length + k ∧ V (x, y, z) = true
  | 0, pref, h => ⟨pref, by omega, h⟩
  | k + 1, pref, h => by
    unfold selfReduceAux at h
    by_cases hV : V (x, y, pref) = true
    · exact ⟨pref, by omega, hV⟩
    · simp only [hV, ↓reduceIte] at h
      obtain ⟨z, hlen, hz⟩ := selfReduceAux_sound p q V x w y k _ h
      simp only [List.length_append, List.length_singleton] at hlen
      exact ⟨z, by omega, hz⟩

lemma selfReduceAux_complete (p q : Polynomial ℕ) (V : List Bool × List Bool × List Bool → Bool)
    (x y : List Bool) (hy : y.length ≤ p.eval x.length)
    (c : Circuit)
    (hc : ∀ s : List Bool, s.length = packLen p q x.length →
      circuitRun c s = PrefixL p q V s) :
    ∀ (k : ℕ) (pref : List Bool),
      pref.length + k = q.eval x.length →
      (∃ suf : List Bool, (pref ++ suf).length ≤ q.eval x.length ∧ V (x, y, pref ++ suf) = true) →
      selfReduceAux p q V x (encodeCircuit c) y pref k = true
  | 0, pref, hpk, ⟨suf, hlen, hV⟩ => by
    have hsuf : suf = [] := by
      rw [List.length_append] at hlen
      exact List.eq_nil_of_length_eq_zero (by omega)
    subst hsuf
    simpa [selfReduceAux] using hV
  | k + 1, pref, hpk, ⟨suf, hlen, hV⟩ => by
    unfold selfReduceAux
    by_cases hNow : V (x, y, pref) = true
    · simp [hNow]
    · simp only [hNow, ↓reduceIte]
      have hne : suf ≠ [] := by
        intro hnil; subst hnil; simp at hV; exact hNow hV
      rcases List.exists_cons_of_ne_nil hne with ⟨bit, suf', rfl⟩
      set s0 := packTriple p q x y (pref ++ [false])
      have hs0len : s0.length = packLen p q x.length :=
        length_packTriple p q x y (pref ++ [false]) hy
          (by simp only [List.length_append, List.length_singleton]; omega)
      have hEval : evalEncodedCircuit (encodeCircuit c) s0 = PrefixL p q V s0 := by
        rw [evalEncodedCircuit_encodeCircuit, hc s0 hs0len]
      rw [hEval]
      cases hPref : PrefixL p q V s0 with
      | true =>
        simp only [Bool.not_true]
        unfold PrefixL at hPref
        rw [@decide_eq_true_iff _ (Classical.propDecidable _)] at hPref
        obtain ⟨x', y', pref', hdec, _, suf2, hlen2, hV2⟩ := hPref
        have hdec0 : decodeTriple s0 = some (x, y, pref ++ [false]) :=
          decodeTriple_packTriple p q x y (pref ++ [false])
        rw [hdec0] at hdec
        simp only [Option.some.injEq, Prod.mk.injEq] at hdec
        rcases hdec with ⟨rfl, rfl, rfl⟩
        exact selfReduceAux_complete p q V x y hy c hc k (pref ++ [false])
          (by simp only [List.length_append, List.length_singleton]; omega)
          ⟨suf2, hlen2, hV2⟩
      | false =>
        simp only [Bool.not_false]
        have hbit : bit = true := by
          cases bit with
          | true => rfl
          | false =>
            have hT : PrefixL p q V s0 = true := by
              unfold PrefixL
              rw [@decide_eq_true_iff _ (Classical.propDecidable _)]
              refine ⟨x, y, pref ++ [false], decodeTriple_packTriple p q x y (pref ++ [false]),
                hy, suf', ?_, ?_⟩
              · simpa [List.append_assoc] using hlen
              · simpa [List.append_assoc] using hV
            rw [hT] at hPref
            cases hPref
        subst hbit
        exact selfReduceAux_complete p q V x y hy c hc k (pref ++ [true])
          (by simp only [List.length_append, List.length_singleton]; omega)
          ⟨suf', by simpa [List.append_assoc] using hlen, by simpa [List.append_assoc] using hV⟩

end OMA.KarpLipton

/-- Concrete Karp-Lipton Theorem (`NP ⊆ P/poly → Π₂ᵖ ⊆ Σ₂ᵖ`). -/
theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R6_H2_R1.H1 := by
  intro hNP L hPi
  rcases hPi with ⟨p, q, V, hV, hL⟩
  obtain ⟨A, d, hCirc⟩ := hNP (OMA.KarpLipton.PrefixL p q V) (OMA.KarpLipton.prefixL_mem_NP p q hV)
  let Mpoly : Polynomial ℕ := Polynomial.C 2 * Polynomial.X + Polynomial.C 2 * p + Polynomial.C 2 * q + Polynomial.C 3
  let Spoly : Polynomial ℕ := Polynomial.C A * (Mpoly + Polynomial.C 1) ^ d
  let Wpoly : Polynomial ℕ := Spoly * (Polynomial.C 7 + Polynomial.C 2 * (Mpoly + Spoly)) + (Polynomial.C 2 + Mpoly + Spoly)
  refine ⟨Wpoly, p, OMA.KarpLipton.V_sigma p q V, OMA.KarpLipton.vSigma_isPolyTime p q hV, fun x => ?_⟩
  rw [hL x]
  constructor
  · intro hAllY
    set M := OMA.KarpLipton.packLen p q x.length
    obtain ⟨c, hv, hsz, hrun⟩ := hCirc M (OMA.KarpLipton.packLen_pos p q x.length)
    refine ⟨OMA.KarpLipton.encodeCircuit c, ?_, fun y hy => ?_⟩
    · have hlen := OMA.KarpLipton.length_encodeCircuit_le M c hv
      have hMeval : Mpoly.eval x.length = M := by
        simp [Mpoly, M, OMA.KarpLipton.packLen]
      have hSeval : Spoly.eval x.length = A * (M + 1) ^ d := by
        simp [Spoly, hMeval]
      have hWeval : Wpoly.eval x.length =
          Spoly.eval x.length * (7 + 2 * (M + Spoly.eval x.length)) + (2 + M + Spoly.eval x.length) := by
        simp [Wpoly, hMeval]
      rw [hWeval]
      have hcS : c.1.length ≤ Spoly.eval x.length := by rw [hSeval]; exact hsz
      have hmul : c.1.length * (7 + 2 * (M + c.1.length)) ≤
          Spoly.eval x.length * (7 + 2 * (M + Spoly.eval x.length)) :=
        Nat.mul_le_mul hcS (by omega)
      omega
    · simp only [OMA.KarpLipton.V_sigma, hy, ↓reduceIte]
      obtain ⟨z, hzlen, hVz⟩ := hAllY y hy
      exact OMA.KarpLipton.selfReduceAux_complete p q V x y hy c hrun
        (q.eval x.length) [] (by simp) ⟨z, by simpa using hzlen, by simpa using hVz⟩
  · rintro ⟨w, _, hAllY⟩ y hy
    have hVs := hAllY y hy
    simp only [OMA.KarpLipton.V_sigma, hy, ↓reduceIte] at hVs
    obtain ⟨z, hzlen, hVz⟩ := OMA.KarpLipton.selfReduceAux_sound p q V x w y (q.eval x.length) [] hVs
    exact ⟨z, by simpa using hzlen, hVz⟩


