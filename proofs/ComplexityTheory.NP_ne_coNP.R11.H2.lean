import OMAReductions.R_ComplexityTheory_NP_ne_coNP_R11

-- Credit: @longvvy

/-!
# Proof of `ComplexityTheory.NP_ne_coNP.R6.H2` (Existence of an NP-Complete Language)

We prove that there exists a language `K ∈ NP` that is NP-complete under deterministic
polynomial-time many-one reductions (`ComplexityTheory.IsPolyTime`).

## Proof architecture
1. **Flat single-memory machine (`FlatTM`) & compiler (`compile_FinTM2`)**: We define a simple
   instruction-list machine operating on a flat association-list stack memory (`FlatMem`), along
   with unary/delimited bitstring encodings (`encProg`, `encInstance`, `parseInstance`) and a
   universal bounded-time evaluator `evalUniversal`. We compile any `Turing.FinTM2` into a
   fixed `FlatTM` program preserving halting and output bit with linear step overhead `C_step`.
2. **Polynomial-time reduction machine (`isPolyTime_redFn`)**: Using Horner evaluation on a
   9-stack `FinTM2`, we show that for any fixed header `hdr` and polynomials `pW pT : Polynomial ℕ`,
   the map `x ↦ hdr ++ delimit x ++ encU (pW.eval x.length) ++ replicate (pT.eval x.length) true`
   is computable in polynomial time.
3. **Universal polynomial-time verifier (`isPolyTime_evalUniversal`)**: Using a 15-stack `FinTM2`
   (`univTM`), we parse `(u, w)`, check `w.length ≤ W`, construct `initFlatMem k₀ (bitEncode (x, w))`,
   simulate `flatRun` for `T` steps, and verify `memPeek k₁ = some accSym`, all within
   `500 * (L + 1)^3 + 500` steps.
4. **NP-complete language `K`**: Defining `K u` as `∃ w, w.length ≤ u.length ∧ evalUniversal (u, w)`,
   we immediately get `K ∈ NP` (with witness bound `Polynomial.X` and verifier `evalUniversal`)
   and polynomial-time many-one reductions from every `L ∈ NP` via `compile_FinTM2` and `redFn`.
-/

namespace NPCompleteR6H2

open Computability Turing ComplexityTheory BitstringEncoding StateTransition

/- Section 1: FlatTM tagged-log multi-stack machine -/

structure Instr where
  isHalt  : Bool
  isPush  : Bool
  keep    : Bool
  k       : ℕ
  sym     : ℕ
  yesNext : ℕ
  noNext  : ℕ
deriving DecidableEq

abbrev FlatMem := List (ℕ × ℕ)

def memProj (k : ℕ) (mem : FlatMem) : List ℕ :=
  (mem.filter (fun p => p.1 == k)).map Prod.snd

def memPeek (k : ℕ) (mem : FlatMem) : Option ℕ :=
  (mem.find? (fun p => p.1 == k)).map Prod.snd

def memPop (k : ℕ) : FlatMem → Option (ℕ × FlatMem)
  | [] => none
  | (k', s) :: rest =>
    if k' == k then some (s, rest)
    else (memPop k rest).map (fun p => (p.1, (k', s) :: p.2))

lemma memProj_cons_eq (k s : ℕ) (mem : FlatMem) :
    memProj k ((k, s) :: mem) = s :: memProj k mem := by
  simp [memProj]

lemma memProj_cons_ne {k j : ℕ} (h : j ≠ k) (s : ℕ) (mem : FlatMem) :
    memProj k ((j, s) :: mem) = memProj k mem := by
  have hne : (j == k) = false := beq_false_of_ne h
  simp [memProj, hne]

lemma memPeek_eq_head? (k : ℕ) (mem : FlatMem) :
    memPeek k mem = (memProj k mem).head? := by
  induction mem with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k', s⟩
    by_cases h : k' = k
    · subst h; simp [memPeek, memProj]
    · have hne : (k' == k) = false := beq_false_of_ne h
      simp [memPeek, memProj, hne] at ih ⊢

lemma memPop_none_iff (k : ℕ) (mem : FlatMem) :
    memPop k mem = none ↔ memProj k mem = [] := by
  induction mem with
  | nil => simp [memPop, memProj]
  | cons p rest ih =>
    rcases p with ⟨k', s⟩
    by_cases h : k' = k
    · subst h; simp [memPop, memProj]
    · have hne : (k' == k) = false := beq_false_of_ne h
      simp only [memPop, hne, Bool.false_eq_true, ↓reduceIte, Option.map_eq_none_iff,
        memProj_cons_ne h]
      exact ih

lemma memPop_some_spec {k s : ℕ} {mem mem' : FlatMem}
    (h : memPop k mem = some (s, mem')) :
    memProj k mem = s :: memProj k mem' ∧ ∀ j, j ≠ k → memProj j mem' = memProj j mem := by
  induction mem generalizing mem' with
  | nil => simp [memPop] at h
  | cons p rest ih =>
    rcases p with ⟨k', s'⟩
    by_cases hk : k' = k
    · subst hk
      simp only [memPop, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨memProj_cons_eq _ _ _, fun j hj => (memProj_cons_ne hj.symm _ _).symm⟩
    · have hne : (k' == k) = false := beq_false_of_ne hk
      simp only [memPop, hne, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at h
      rcases h with ⟨⟨s₀, r'⟩, hr', hpair⟩
      simp only [Prod.mk.injEq] at hpair
      rcases hpair with ⟨rfl, rfl⟩
      obtain ⟨hk_proj, hother⟩ := ih hr'
      constructor
      · rw [memProj_cons_ne hk, memProj_cons_ne hk, hk_proj]
      · intro j hj
        by_cases hjk' : k' = j
        · subst hjk'
          rw [memProj_cons_eq, memProj_cons_eq, hother k' hk]
        · rw [memProj_cons_ne hjk', memProj_cons_ne hjk', hother j hj]

lemma memPop_of_cons {k s : ℕ} {rest : List ℕ} {mem : FlatMem}
    (h : memProj k mem = s :: rest) :
    ∃ mem', memPop k mem = some (s, mem') ∧
      memProj k mem' = rest ∧ ∀ j, j ≠ k → memProj j mem' = memProj j mem := by
  cases hpop : memPop k mem with
  | none =>
    rw [memPop_none_iff] at hpop
    rw [hpop] at h
    exact absurd h (by simp)
  | some p =>
    rcases p with ⟨s', mem'⟩
    obtain ⟨h1, h2⟩ := memPop_some_spec hpop
    rw [h] at h1
    injection h1 with hs hrest
    subst hs
    exact ⟨mem', rfl, hrest.symm, h2⟩

structure FlatCfg where
  pc  : Option ℕ
  mem : FlatMem

def flatStepInstr (i : Instr) (mem : FlatMem) : FlatCfg :=
  if i.isHalt then ⟨none, mem⟩
  else if i.isPush then ⟨some i.yesNext, (i.k, i.sym) :: mem⟩
  else
    match memPop i.k mem with
    | none =>
      if i.sym == 0 then ⟨some i.yesNext, mem⟩ else ⟨some i.noNext, mem⟩
    | some (s, mem') =>
      if s == i.sym then
        ⟨some i.yesNext, if i.keep then mem else mem'⟩
      else
        ⟨some i.noNext, mem⟩

def flatStep (prog : List Instr) (c : FlatCfg) : FlatCfg :=
  match c.pc with
  | none => c
  | some p =>
    match prog[p]? with
    | none => ⟨none, c.mem⟩
    | some instr => flatStepInstr instr c.mem

def flatRun (prog : List Instr) : ℕ → FlatCfg → FlatCfg
  | 0, c => c
  | t + 1, c => flatRun prog t (flatStep prog c)

lemma flatRun_add (prog : List Instr) (t₁ t₂ : ℕ) (c : FlatCfg) :
    flatRun prog (t₁ + t₂) c = flatRun prog t₂ (flatRun prog t₁ c) := by
  induction t₁ generalizing c with
  | zero => simp [flatRun]
  | succ t₁ ih =>
    rw [Nat.succ_add, flatRun, flatRun]
    exact ih (flatStep prog c)

lemma flatRun_halted (prog : List Instr) (t : ℕ) (mem : FlatMem) :
    flatRun prog t ⟨none, mem⟩ = ⟨none, mem⟩ := by
  induction t with
  | zero => rfl
  | succ t ih => simp [flatRun, flatStep, ih]

def initFlatMem (k₀ : ℕ) (bits : List Bool) : FlatMem :=
  bits.map (fun b => (k₀, if b then 2 else 1))

lemma memProj_initFlatMem_eq (k₀ : ℕ) (bits : List Bool) :
    memProj k₀ (initFlatMem k₀ bits) = bits.map (fun b => if b then 2 else 1) := by
  induction bits with
  | nil => rfl
  | cons b rest ih =>
    rw [initFlatMem, List.map_cons, memProj_cons_eq, ← initFlatMem, ih]
    rfl

lemma memProj_initFlatMem_ne {k₀ k : ℕ} (h : k ≠ k₀) (bits : List Bool) :
    memProj k (initFlatMem k₀ bits) = [] := by
  induction bits with
  | nil => rfl
  | cons b rest ih =>
    rw [initFlatMem, List.map_cons, memProj_cons_ne h.symm, ← initFlatMem, ih]

/- Section 2: Bitstring serialization of Universal NP instances -/

def encU (n : ℕ) : List Bool :=
  List.replicate n true ++ [false]

def parseU : List Bool → Option (ℕ × List Bool)
  | false :: rest => some (0, rest)
  | true :: rest => (parseU rest).map (fun p => (p.1 + 1, p.2))
  | [] => none

lemma parseU_encU (n : ℕ) (rest : List Bool) :
    parseU (encU n ++ rest) = some (n, rest) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [encU, List.replicate_succ, List.cons_append, parseU]
    change (parseU (encU n ++ rest)).map (fun p => (p.1 + 1, p.2)) = _
    rw [ih]
    rfl

def encInstr (i : Instr) : List Bool :=
  [true, i.isHalt, i.isPush, i.keep] ++
    encU i.k ++ encU i.sym ++ encU i.yesNext ++ encU i.noNext

def parseInstr : List Bool → Option (Instr × List Bool)
  | true :: ih :: ip :: ik :: r0 =>
    match parseU r0 with
    | none => none
    | some (k, r1) =>
      match parseU r1 with
      | none => none
      | some (sym, r2) =>
        match parseU r2 with
        | none => none
        | some (yn, r3) =>
          match parseU r3 with
          | none => none
          | some (nn, r4) =>
            some (⟨ih, ip, ik, k, sym, yn, nn⟩, r4)
  | _ => none

lemma parseInstr_encInstr (i : Instr) (rest : List Bool) :
    parseInstr (encInstr i ++ rest) = some (i, rest) := by
  rcases i with ⟨ih, ip, ik, k, sym, yn, nn⟩
  simp only [encInstr, List.append_assoc, List.cons_append, List.nil_append, parseInstr,
    parseU_encU]

def encProg (prog : List Instr) : List Bool :=
  (prog.map encInstr).flatten ++ [false]

def parseProgAux : ℕ → List Bool → Option (List Instr × List Bool)
  | _, false :: rest => some ([], rest)
  | 0, _ => none
  | fuel + 1, input =>
    match parseInstr input with
    | none => none
    | some (i, rest) =>
      (parseProgAux fuel rest).map (fun p => (i :: p.1, p.2))

def parseProg (l : List Bool) : Option (List Instr × List Bool) :=
  parseProgAux l.length l

lemma encInstr_length_pos (i : Instr) : 1 ≤ (encInstr i).length := by
  simp [encInstr]

lemma parseProgAux_encProg (prog : List Instr) (rest : List Bool) (fuel : ℕ)
    (hfuel : prog.length ≤ fuel) :
    parseProgAux fuel (encProg prog ++ rest) = some (prog, rest) := by
  induction prog generalizing fuel with
  | nil => cases fuel <;> rfl
  | cons i ps ih =>
    cases fuel with
    | zero => simp at hfuel
    | succ fuel =>
      have hlen : ps.length ≤ fuel := by simpa using hfuel
      have hrew : encProg (i :: ps) ++ rest = encInstr i ++ (encProg ps ++ rest) := by
        simp [encProg, List.append_assoc]
      rw [hrew]
      have hhead : ∃ b tl, encInstr i ++ (encProg ps ++ rest) = true :: b :: tl := by
        rcases i with ⟨ih', ip, ik, k, sym, yn, nn⟩
        exact ⟨ih', ip :: ik :: (encU k ++ encU sym ++ encU yn ++ encU nn ++ (encProg ps ++ rest)), by
          simp [encInstr, List.append_assoc]⟩
      rcases hhead with ⟨b, tl, hhd⟩
      conv_lhs => rw [hhd]
      simp only [parseProgAux]
      rw [← hhd, parseInstr_encInstr]
      simp only [ih fuel hlen, Option.map_some]

lemma length_le_encProg (prog : List Instr) (rest : List Bool) :
    prog.length ≤ (encProg prog ++ rest).length := by
  induction prog with
  | nil => simp [encProg]
  | cons i ps ih =>
    have h1 := encInstr_length_pos i
    simp only [encProg, List.map_cons, List.flatten_cons, List.append_assoc, List.length_append,
      List.length_cons] at ih ⊢
    omega

lemma parseProg_encProg (prog : List Instr) (rest : List Bool) :
    parseProg (encProg prog ++ rest) = some (prog, rest) :=
  parseProgAux_encProg prog rest _ (length_le_encProg prog rest)

/-- Canonical encoding of a Universal NP instance `(prog, k₀, k₁, accSym, x, W, T)`. -/
def encInstance (prog : List Instr) (k₀ k₁ accSym : ℕ) (x : List Bool) (W T : ℕ) : List Bool :=
  encProg prog ++ encU k₀ ++ encU k₁ ++ encU accSym ++ delimit x ++ encU W ++ List.replicate T true

structure UnivInst where
  prog   : List Instr
  k₀     : ℕ
  k₁     : ℕ
  accSym : ℕ
  x      : List Bool
  W      : ℕ
  T      : ℕ

def parseInstance (u : List Bool) : Option UnivInst :=
  match parseProg u with
  | none => none
  | some (prog, r1) =>
    match parseU r1 with
    | none => none
    | some (k₀, r2) =>
      match parseU r2 with
      | none => none
      | some (k₁, r3) =>
        match parseU r3 with
        | none => none
        | some (accSym, r4) =>
          match undelimit r4 with
          | none => none
          | some (x, r5) =>
            match parseU r5 with
            | none => none
            | some (W, r6) =>
              some ⟨prog, k₀, k₁, accSym, x, W, r6.length⟩

lemma parseInstance_encInstance (prog : List Instr) (k₀ k₁ accSym : ℕ)
    (x : List Bool) (W T : ℕ) :
    parseInstance (encInstance prog k₀ k₁ accSym x W T) =
      some ⟨prog, k₀, k₁, accSym, x, W, T⟩ := by
  unfold encInstance parseInstance
  simp only [List.append_assoc, parseProg_encProg, parseU_encU, undelimit_delimit,
    List.length_replicate]

/-- The universal polytime verifier `R_K : List Bool × List Bool → Bool`. -/
def evalUniversal (p : List Bool × List Bool) : Bool :=
  match parseInstance p.1 with
  | none => false
  | some inst =>
    if p.2.length ≤ inst.W then
      let initMem := initFlatMem inst.k₀ (bitEncode (inst.x, p.2))
      let finalCfg := flatRun inst.prog inst.T ⟨some 0, initMem⟩
      match finalCfg.pc with
      | some _ => false
      | none =>
        match memPeek inst.k₁ finalCfg.mem with
        | some s => s == inst.accSym
        | none => false
    else false

lemma W_le_length_encInstance (prog : List Instr) (k₀ k₁ accSym : ℕ)
    (x : List Bool) (W T : ℕ) :
    W ≤ (encInstance prog k₀ k₁ accSym x W T).length := by
  simp [encInstance, encU]
  omega

/- Section 3: Compiling an arbitrary `TM2ComputableInPolyTime` into `FlatTM` -/

section Compile

variable (tm : FinTM2)

/-- Finite list of symbols pushed onto stack `k` by statement `q`. -/
noncomputable def stmtPushed (k : tm.K) : tm.Stmt → Finset (tm.Γ k)
  | .halt => ∅
  | .goto _ => ∅
  | .load _ q => stmtPushed k q
  | .push k' f q =>
    if h : k' = k then
      letI := Classical.decEq (tm.Γ k)
      letI := tm.σFin
      (Finset.univ.image (fun v : tm.σ => h ▸ f v)) ∪ stmtPushed k q
    else stmtPushed k q
  | .peek _ _ q => stmtPushed k q
  | .pop _ _ q => stmtPushed k q
  | .branch _ q₁ q₂ =>
    letI := Classical.decEq (tm.Γ k)
    stmtPushed k q₁ ∪ stmtPushed k q₂

/-- All symbols that can ever appear on stack `k` during any execution from `initList tm s`. -/
noncomputable def reachSym (outputAlph : tm.Γ tm.k₁ ≃ Bool) (k : tm.K) : Finset (tm.Γ k) :=
  letI := Classical.decEq (tm.Γ k)
  letI := tm.ΛFin
  letI := tm.Γk₀Fin
  let base : Finset (tm.Γ k) :=
    (Finset.univ : Finset tm.Λ).biUnion (fun l => stmtPushed tm k (tm.m l))
  let withIn : Finset (tm.Γ k) :=
    if h : k = tm.k₀ then base ∪ (Finset.univ : Finset (tm.Γ tm.k₀)).map
      ⟨fun a => h ▸ a, fun a b hab => by subst h; exact hab⟩
    else base
  if h : k = tm.k₁ then
    withIn ∪ {h ▸ outputAlph.symm false, h ▸ outputAlph.symm true}
  else withIn

lemma mem_reachSym_of_k0 (outputAlph : tm.Γ tm.k₁ ≃ Bool) (a : tm.Γ tm.k₀) :
    a ∈ reachSym tm outputAlph tm.k₀ := by
  classical
  let _ := tm.ΛFin
  let _ := tm.Γk₀Fin
  unfold reachSym
  dsimp only
  rw [dif_pos rfl]
  split_ifs with h1
  · apply Finset.mem_union_left
    apply Finset.mem_union_right
    exact Finset.mem_map.mpr ⟨a, Finset.mem_univ a, rfl⟩
  · apply Finset.mem_union_right
    exact Finset.mem_map.mpr ⟨a, Finset.mem_univ a, rfl⟩

lemma mem_reachSym_of_k1 (outputAlph : tm.Γ tm.k₁ ≃ Bool) (b : Bool) :
    outputAlph.symm b ∈ reachSym tm outputAlph tm.k₁ := by
  classical
  unfold reachSym
  dsimp only
  rw [dif_pos rfl]
  apply Finset.mem_union_right
  cases b <;> simp

lemma stmtPushed_subset_reachSym (outputAlph : tm.Γ tm.k₁ ≃ Bool) (l : tm.Λ) (k : tm.K) :
    stmtPushed tm k (tm.m l) ⊆ reachSym tm outputAlph k := by
  classical
  let _ := tm.ΛFin
  let _ := tm.Γk₀Fin
  intro a ha
  unfold reachSym
  dsimp only
  have hbase : a ∈ (Finset.univ : Finset tm.Λ).biUnion (fun l' => stmtPushed tm k (tm.m l')) :=
    Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ l, ha⟩
  split_ifs with h1 h2
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ hbase)
  · exact Finset.mem_union_left _ hbase
  · exact Finset.mem_union_left _ hbase
  · exact hbase

lemma stepAux_preserves_reach (outputAlph : tm.Γ tm.k₁ ≃ Bool) (q : tm.Stmt)
    (hq : ∀ k, stmtPushed tm k q ⊆ reachSym tm outputAlph k)
    (v : tm.σ) (S : ∀ k, List (tm.Γ k))
    (hS : ∀ k, ∀ a ∈ S k, a ∈ reachSym tm outputAlph k) :
    ∀ k, ∀ a ∈ (TM2.stepAux q v S).stk k, a ∈ reachSym tm outputAlph k := by
  classical
  let _ := tm.σFin
  induction q generalizing v S with
  | halt => exact hS
  | goto _ => exact hS
  | load _ q ih => exact ih hq _ S hS
  | push k' f q ih =>
    apply ih
    · intro k a ha
      apply hq k
      simp only [stmtPushed]
      split_ifs with h
      · exact Finset.mem_union_right _ ha
      · exact ha
    · intro k a ha
      by_cases hk : k = k'
      · subst hk
        rw [Function.update_self] at ha
        rcases List.mem_cons.mp ha with rfl | hrest
        · apply hq k
          simp only [stmtPushed, ↓reduceDIte]
          apply Finset.mem_union_left
          exact Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩
        · exact hS k a hrest
      · rw [Function.update_of_ne hk] at ha
        exact hS k a ha
  | peek k' f q ih => exact ih hq _ S hS
  | pop k' f q ih =>
    apply ih hq
    intro k a ha
    by_cases hk : k = k'
    · subst hk
      rw [Function.update_self] at ha
      exact hS k a (List.mem_of_mem_tail ha)
    · rw [Function.update_of_ne hk] at ha
      exact hS k a ha
  | branch f q₁ q₂ ih₁ ih₂ =>
    cases hfv : f v
    · simp only [TM2.stepAux, hfv, cond_false]
      apply ih₂
      · intro k a ha
        apply hq k; simp only [stmtPushed]; exact Finset.mem_union_right _ ha
      · exact hS
    · simp only [TM2.stepAux, hfv, cond_true]
      apply ih₁
      · intro k a ha
        apply hq k; simp only [stmtPushed]; exact Finset.mem_union_left _ ha
      · exact hS

/-- Encoding of stacks and reachable symbols into `ℕ`, preserving `inputAlphabet` on `k₀`. -/
noncomputable def encK : tm.K → ℕ :=
  letI := tm.kFin
  fun k => (Fintype.equivFin tm.K k).val

lemma encK_injective : Function.Injective (encK tm) := by
  let _ := tm.kFin
  intro a b h
  exact (Fintype.equivFin tm.K).injective (Fin.ext h)

noncomputable def symList (inputAlph : tm.Γ tm.k₀ ≃ Bool) (outputAlph : tm.Γ tm.k₁ ≃ Bool)
    (k : tm.K) : List (tm.Γ k) :=
  if h : k = tm.k₀ then
    [h ▸ inputAlph.symm false, h ▸ inputAlph.symm true]
  else
    (reachSym tm outputAlph k).toList

lemma mem_symList_of_reach (inputAlph : tm.Γ tm.k₀ ≃ Bool) (outputAlph : tm.Γ tm.k₁ ≃ Bool)
    (k : tm.K) {a : tm.Γ k} (ha : a ∈ reachSym tm outputAlph k) :
    a ∈ symList tm inputAlph outputAlph k := by
  unfold symList
  split_ifs with h
  · subst h
    dsimp only
    simp only [List.mem_cons]
    cases hb : inputAlph a
    · left; exact (inputAlph.symm_apply_eq.mpr hb.symm).symm
    · right; left; exact (inputAlph.symm_apply_eq.mpr hb.symm).symm
  · exact Finset.mem_toList.mpr ha

lemma symList_nodup (inputAlph : tm.Γ tm.k₀ ≃ Bool) (outputAlph : tm.Γ tm.k₁ ≃ Bool) (k : tm.K) :
    (symList tm inputAlph outputAlph k).Nodup := by
  unfold symList
  split_ifs with h
  · subst h
    dsimp only
    simp only [List.nodup_cons, List.mem_singleton, List.nodup_nil, and_true, List.not_mem_nil,
      not_false_eq_true]
    intro heq
    exact Bool.false_ne_true (inputAlph.symm.injective heq)
  · exact Finset.nodup_toList _

noncomputable def encSym (inputAlph : tm.Γ tm.k₀ ≃ Bool) (outputAlph : tm.Γ tm.k₁ ≃ Bool)
    (k : tm.K) (a : tm.Γ k) : ℕ :=
  letI := Classical.decEq (tm.Γ k)
  (symList tm inputAlph outputAlph k).idxOf a + 1

lemma encSym_pos (inputAlph : tm.Γ tm.k₀ ≃ Bool) (outputAlph : tm.Γ tm.k₁ ≃ Bool)
    (k : tm.K) (a : tm.Γ k) :
    1 ≤ encSym tm inputAlph outputAlph k a := by
  unfold encSym; omega

lemma encSym_k0 (inputAlph : tm.Γ tm.k₀ ≃ Bool) (outputAlph : tm.Γ tm.k₁ ≃ Bool) (b : Bool) :
    encSym tm inputAlph outputAlph tm.k₀ (inputAlph.symm b) = if b then 2 else 1 := by
  classical
  unfold encSym symList
  rw [dif_pos rfl]
  cases b
  · simp
  · simp

lemma encSym_inj_on_symList (inputAlph : tm.Γ tm.k₀ ≃ Bool) (outputAlph : tm.Γ tm.k₁ ≃ Bool)
    (k : tm.K) {a b : tm.Γ k}
    (ha : a ∈ symList tm inputAlph outputAlph k) (hb : b ∈ symList tm inputAlph outputAlph k)
    (heq : encSym tm inputAlph outputAlph k a = encSym tm inputAlph outputAlph k b) :
    a = b := by
  classical
  unfold encSym at heq
  have hidx : (symList tm inputAlph outputAlph k).idxOf a =
      (symList tm inputAlph outputAlph k).idxOf b := by omega
  have hltA : (symList tm inputAlph outputAlph k).idxOf a <
      (symList tm inputAlph outputAlph k).length := List.idxOf_lt_length_iff.mpr ha
  have hltB : (symList tm inputAlph outputAlph k).idxOf b <
      (symList tm inputAlph outputAlph k).length := List.idxOf_lt_length_iff.mpr hb
  have hgetA : (symList tm inputAlph outputAlph k)[(symList tm inputAlph outputAlph k).idxOf a]'hltA = a :=
    List.getElem_idxOf hltA
  have hgetB : (symList tm inputAlph outputAlph k)[(symList tm inputAlph outputAlph k).idxOf b]'hltB = b :=
    List.getElem_idxOf hltB
  rw [← hgetA, ← hgetB]
  simp [hidx]

/-- Unconditional jump instruction in `FlatTM`. -/
def jumpInstr (target : ℕ) : Instr :=
  ⟨false, false, true, 0, 0, target, target⟩

lemma flatStepInstr_jump (target : ℕ) (mem : FlatMem) :
    flatStepInstr (jumpInstr target) mem = ⟨some target, mem⟩ := by
  simp only [flatStepInstr, jumpInstr, Bool.false_eq_true, ↓reduceIte]
  cases memPop 0 mem with
  | none => simp
  | some p =>
    rcases p with ⟨s, mem'⟩
    by_cases h : (s == 0) = true <;> simp [h]

/-- Compile a dispatch chain over a list of `(sym, target)` pairs for `peek`/`pop`. -/
def compileDispatch (keep : Bool) (k : ℕ) (base : ℕ) : List (ℕ × ℕ) → List Instr
  | [] => []
  | [(sym, target)] => [⟨false, false, keep, k, sym, target, target⟩]
  | (sym, target) :: rest =>
    ⟨false, false, keep, k, sym, target, base + 1⟩ :: compileDispatch keep k (base + 1) rest

lemma compileDispatch_length (keep : Bool) (k base : ℕ) (cases : List (ℕ × ℕ)) :
    (compileDispatch keep k base cases).length = cases.length := by
  induction cases generalizing base with
  | nil => rfl
  | cons p rest ih =>
    cases rest with
    | nil => rfl
    | cons p2 rest2 => simp [compileDispatch, ih]

/-- Generic branch block builder (avoids nested `let rec` inside `compileStmt`). -/
def buildBranchesAux {α : Type*} (encA : α → ℕ) (compileCont : α → ℕ → List Instr)
    (curBase : ℕ) : List α → List (ℕ × ℕ) × List Instr
  | [] => ([], [])
  | a :: rest =>
    let codeA := compileCont a curBase
    let (pairs, moreCode) := buildBranchesAux encA compileCont (curBase + codeA.length) rest
    ((encA a, curBase) :: pairs, codeA ++ moreCode)

/-- Compile a `TM2.Stmt` at fixed state `v : tm.σ`, starting at PC `base`, given an `entryPC` table. -/
noncomputable def compileStmt (inputAlph : tm.Γ tm.k₀ ≃ Bool) (outputAlph : tm.Γ tm.k₁ ≃ Bool)
    (entryPC : tm.Λ → tm.σ → ℕ) : tm.Stmt → tm.σ → ℕ → List Instr
  | .halt, _, _ => [⟨true, false, false, 0, 0, 0, 0⟩]
  | .goto f, v, _ => [jumpInstr (entryPC (f v) v)]
  | .load p q, v, base => compileStmt inputAlph outputAlph entryPC q (p v) base
  | .branch f q₁ q₂, v, base =>
    if f v then compileStmt inputAlph outputAlph entryPC q₁ v base
    else compileStmt inputAlph outputAlph entryPC q₂ v base
  | .push k f q, v, base =>
    ⟨false, true, false, encK tm k, encSym tm inputAlph outputAlph k (f v), base + 1, 0⟩ ::
      compileStmt inputAlph outputAlph entryPC q v (base + 1)
  | .peek k f q, v, base =>
    let syms := symList tm inputAlph outputAlph k
    let bodyBase := base + syms.length + 1
    let codeNone := compileStmt inputAlph outputAlph entryPC q (f v none) bodyBase
    let (pairs, branchCode) := buildBranchesAux (encSym tm inputAlph outputAlph k)
      (fun a b => compileStmt inputAlph outputAlph entryPC q (f v (some a)) b)
      (bodyBase + codeNone.length) syms
    let dispatch := compileDispatch true (encK tm k) base ((0, bodyBase) :: pairs)
    dispatch ++ codeNone ++ branchCode
  | .pop k f q, v, base =>
    let syms := symList tm inputAlph outputAlph k
    let bodyBase := base + syms.length + 1
    let codeNone := compileStmt inputAlph outputAlph entryPC q (f v none) bodyBase
    let (pairs, branchCode) := buildBranchesAux (encSym tm inputAlph outputAlph k)
      (fun a b => compileStmt inputAlph outputAlph entryPC q (f v (some a)) b)
      (bodyBase + codeNone.length) syms
    let dispatch := compileDispatch false (encK tm k) base ((0, bodyBase) :: pairs)
    dispatch ++ codeNone ++ branchCode

/-- Step bound for compiling `q` (independent of `v` and stack contents!). -/
noncomputable def stmtMaxSteps (inputAlph : tm.Γ tm.k₀ ≃ Bool) (outputAlph : tm.Γ tm.k₁ ≃ Bool) :
    tm.Stmt → ℕ
  | .halt => 1
  | .goto _ => 1
  | .load _ q => stmtMaxSteps inputAlph outputAlph q
  | .branch _ q₁ q₂ => max (stmtMaxSteps inputAlph outputAlph q₁) (stmtMaxSteps inputAlph outputAlph q₂)
  | .push _ _ q => 1 + stmtMaxSteps inputAlph outputAlph q
  | .peek k _ q => (symList tm inputAlph outputAlph k).length + 1 + stmtMaxSteps inputAlph outputAlph q
  | .pop k _ q => (symList tm inputAlph outputAlph k).length + 1 + stmtMaxSteps inputAlph outputAlph q

/-- A slice `code` appears in `prog` starting at `base`. -/
def SublistAt (prog code : List Instr) (base : ℕ) : Prop :=
  ∀ i (hi : i < code.length), prog[base + i]? = some (code[i]'hi)

lemma sublistAt_append_left {prog c₁ c₂ : List Instr} {base : ℕ}
    (h : SublistAt prog (c₁ ++ c₂) base) : SublistAt prog c₁ base := by
  intro i hi
  have h1 := h i (by simp; omega)
  simpa [List.getElem_append_left hi] using h1

lemma sublistAt_append_right {prog c₁ c₂ : List Instr} {base : ℕ}
    (h : SublistAt prog (c₁ ++ c₂) base) : SublistAt prog c₂ (base + c₁.length) := by
  intro i hi
  have h1 := h (c₁.length + i) (by simp; omega)
  rw [← Nat.add_assoc] at h1
  simpa [List.getElem_append_right (Nat.le_add_right c₁.length i)] using h1

lemma sublistAt_cons_head {prog : List Instr} {a : Instr} {tl : List Instr} {base : ℕ}
    (h : SublistAt prog (a :: tl) base) : prog[base]? = some a := by
  have h0 := h 0 (by simp)
  simpa using h0

lemma sublistAt_cons_tail {prog : List Instr} {a : Instr} {tl : List Instr} {base : ℕ}
    (h : SublistAt prog (a :: tl) base) : SublistAt prog tl (base + 1) := by
  intro i hi
  have h1 := h (i + 1) (by simp; omega)
  simpa [Nat.add_assoc, Nat.add_comm 1 i] using h1

/-- Dispatch execution lemma for empty stack (matches `sym = 0` at head!). -/
lemma dispatch_empty {prog : List Instr} {keep : Bool} {k base targetNone : ℕ}
    {pairs : List (ℕ × ℕ)} {mem : FlatMem}
    (hsub : SublistAt prog (compileDispatch keep k base ((0, targetNone) :: pairs)) base)
    (hempty : memProj k mem = []) :
    flatStep prog ⟨some base, mem⟩ = ⟨some targetNone, mem⟩ := by
  have hpop : memPop k mem = none := (memPop_none_iff k mem).mpr hempty
  cases pairs with
  | nil =>
    have hhd := sublistAt_cons_head hsub
    simp [flatStep, hhd, flatStepInstr, hpop]
  | cons p rest =>
    have hhd := sublistAt_cons_head hsub
    simp [flatStep, hhd, flatStepInstr, hpop]

/-- Dispatch execution lemma for nonempty stack with top symbol `s ≥ 1` matching an entry in `pairs`. -/
lemma dispatch_nonempty {prog : List Instr} {keep : Bool} {k base s : ℕ}
    {mem mem' : FlatMem} (_hs : 1 ≤ s)
    (hpop : memPop k mem = some (s, mem')) :
    ∀ (pairs : List (ℕ × ℕ)) (target : ℕ),
      SublistAt prog (compileDispatch keep k base pairs) base →
      (s, target) ∈ pairs →
      (∀ p ∈ pairs, p.1 = s → p.2 = target) →
      ∃ steps, steps ≤ pairs.length ∧
        flatRun prog steps ⟨some base, mem⟩ = ⟨some target, if keep then mem else mem'⟩ := by
  intro pairs
  induction pairs generalizing base with
  | nil => intro _ _ hmem _; simp at hmem
  | cons p rest ih =>
    intro target hsub hmem huniq
    rcases p with ⟨sym, tgt⟩
    cases rest with
    | nil =>
      have heq : (s, target) = (sym, tgt) := by simpa using hmem
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      have hhd := sublistAt_cons_head hsub
      refine ⟨1, le_rfl, ?_⟩
      simp [flatRun, flatStep, hhd, flatStepInstr, hpop]
    | cons p2 rest2 =>
      have hhd := sublistAt_cons_head hsub
      have htl := sublistAt_cons_tail hsub
      by_cases hsym : s = sym
      · subst hsym
        have htgt : tgt = target := huniq (s, tgt) (by simp) rfl
        subst htgt
        refine ⟨1, by simp, ?_⟩
        simp [flatRun, flatStep, hhd, flatStepInstr, hpop]
      · have hmem' : (s, target) ∈ p2 :: rest2 := by
          rcases List.mem_cons.mp hmem with h1 | h2
          · exact absurd (Prod.mk.inj h1).1 hsym
          · exact h2
        have huniq' : ∀ q ∈ p2 :: rest2, q.1 = s → q.2 = target :=
          fun q hq => huniq q (List.mem_cons_of_mem _ hq)
        obtain ⟨st, hst_le, hrun⟩ := ih (base := base + 1) target htl hmem' huniq'
        have hneq : (s == sym) = false := beq_false_of_ne hsym
        have hstep1 : flatStep prog ⟨some base, mem⟩ = ⟨some (base + 1), mem⟩ := by
          simp [flatStep, hhd, flatStepInstr, hpop, hneq]
        refine ⟨st + 1, by simp; omega, ?_⟩
        dsimp only [flatRun]
        rw [hstep1]
        exact hrun

/-- Representation invariant: `mem` encodes the stacks `S` of `tm`. -/
def MemRepresents (inputAlph : tm.Γ tm.k₀ ≃ Bool) (outputAlph : tm.Γ tm.k₁ ≃ Bool)
    (S : ∀ k, List (tm.Γ k)) (mem : FlatMem) : Prop :=
  (∀ k, ∀ a ∈ S k, a ∈ reachSym tm outputAlph k) ∧
  (∀ k, memProj (encK tm k) mem = (S k).map (encSym tm inputAlph outputAlph k))

lemma buildBranchesAux_spec {α : Type*} (encA : α → ℕ) (compileCont : α → ℕ → List Instr)
    (curBase : ℕ) (l : List α) :
    (buildBranchesAux encA compileCont curBase l).1.length = l.length ∧
    (buildBranchesAux encA compileCont curBase l).1.map Prod.fst = l.map encA ∧
    (∀ a ∈ l, ∃ tgt, (encA a, tgt) ∈ (buildBranchesAux encA compileCont curBase l).1 ∧
      SublistAt (buildBranchesAux encA compileCont curBase l).2 (compileCont a tgt)
        (tgt - curBase) ∧ curBase ≤ tgt ∧
      tgt - curBase + (compileCont a tgt).length ≤ (buildBranchesAux encA compileCont curBase l).2.length) := by
  induction l generalizing curBase with
  | nil => simp [buildBranchesAux]
  | cons a rest ih =>
    obtain ⟨hlen, hfst, hmem⟩ := ih (curBase + (compileCont a curBase).length)
    refine ⟨?_, ?_, ?_⟩
    · simp only [buildBranchesAux, List.length_cons, hlen]
    · simp only [buildBranchesAux, List.map_cons, hfst]
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · refine ⟨curBase, by simp [buildBranchesAux], ?_, le_rfl, ?_⟩
        · rw [Nat.sub_self]
          intro i hi
          simp only [buildBranchesAux, Nat.zero_add]
          rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
        · simp [buildBranchesAux]
      · obtain ⟨tgt, htgt_mem, htgt_sub, htgt_ge, htgt_len⟩ := hmem x hx'
        refine ⟨tgt, ?_, ?_, by omega, ?_⟩
        · simp only [buildBranchesAux]
          exact List.mem_cons_of_mem _ htgt_mem
        · intro i hi
          have h1 := htgt_sub i hi
          have hidx : tgt - curBase + i =
              (compileCont a curBase).length + (tgt - (curBase + (compileCont a curBase).length) + i) := by
            omega
          simp only [buildBranchesAux]
          rw [hidx, List.getElem?_append_right (Nat.le_add_right _ _)]
          simpa [Nat.add_sub_cancel_left] using h1
        · simp only [buildBranchesAux, List.length_append]
          omega

lemma sublistAt_shift {prog slice sub : List Instr} {base off : ℕ}
    (h1 : SublistAt prog slice base) (h2 : SublistAt slice sub off)
    (hoff : off + sub.length ≤ slice.length) :
    SublistAt prog sub (base + off) := by
  intro i hi
  have hA := h1 (off + i) (by omega)
  have hB := h2 i hi
  rw [List.getElem?_eq_getElem (by omega : off + i < slice.length)] at hB
  rw [Nat.add_assoc, hA]
  exact hB

lemma nodup_fst_snd_eq {α β : Type*} {l : List (α × β)} (hnd : (l.map Prod.fst).Nodup)
    {p q : α × β} (hp : p ∈ l) (hq : q ∈ l) (h1 : p.1 = q.1) : p.2 = q.2 := by
  induction l with
  | nil => simp at hp
  | cons x rest ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases List.mem_cons.mp hp with rfl | hp'
    · rcases List.mem_cons.mp hq with rfl | hq'
      · rfl
      · exact absurd ⟨q, hq', h1.symm⟩ hnd.1
    · rcases List.mem_cons.mp hq with rfl | hq'
      · exact absurd ⟨p, hp', h1⟩ hnd.1
      · exact ih hnd.2 hp' hq'

/-- Helper: running compiled statement `q` reproduces `TM2.stepAux q v S` in `≤ stmtMaxSteps` steps! -/
lemma compileStmt_correct (inputAlph : tm.Γ tm.k₀ ≃ Bool) (outputAlph : tm.Γ tm.k₁ ≃ Bool)
    (entryPC : tm.Λ → tm.σ → ℕ) (prog : List Instr)
    (q : tm.Stmt) (hq : ∀ k, stmtPushed tm k q ⊆ reachSym tm outputAlph k) :
    ∀ (v : tm.σ) (base : ℕ) (S : ∀ k, List (tm.Γ k)) (mem : FlatMem),
      SublistAt prog (compileStmt tm inputAlph outputAlph entryPC q v base) base →
      MemRepresents tm inputAlph outputAlph S mem →
      ∃ (steps : ℕ) (mem' : FlatMem),
        steps ≤ stmtMaxSteps tm inputAlph outputAlph q ∧
        flatRun prog steps ⟨some base, mem⟩ =
          ⟨(TM2.stepAux q v S).l.map (fun l' => entryPC l' (TM2.stepAux q v S).var), mem'⟩ ∧
        MemRepresents tm inputAlph outputAlph (TM2.stepAux q v S).stk mem' := by
  classical
  let _ := tm.σFin
  induction q with
  | halt =>
    intro v base S mem hsub hrep
    have hhd := sublistAt_cons_head hsub
    refine ⟨1, mem, le_rfl, ?_, hrep⟩
    simp [flatRun, flatStep, hhd, flatStepInstr, TM2.stepAux]
  | goto f =>
    intro v base S mem hsub hrep
    have hhd := sublistAt_cons_head hsub
    refine ⟨1, mem, le_rfl, ?_, hrep⟩
    simp [flatRun, flatStep, hhd, flatStepInstr_jump, TM2.stepAux]
  | load p q ih =>
    intro v base S mem hsub hrep
    exact ih hq (p v) base S mem hsub hrep
  | branch f q₁ q₂ ih₁ ih₂ =>
    intro v base S mem hsub hrep
    have hq₁ : ∀ k, stmtPushed tm k q₁ ⊆ reachSym tm outputAlph k := fun k a ha =>
      hq k (by simp only [stmtPushed]; exact Finset.mem_union_left _ ha)
    have hq₂ : ∀ k, stmtPushed tm k q₂ ⊆ reachSym tm outputAlph k := fun k a ha =>
      hq k (by simp only [stmtPushed]; exact Finset.mem_union_right _ ha)
    cases hfv : f v
    · simp only [compileStmt, hfv, Bool.false_eq_true, ↓reduceIte] at hsub
      obtain ⟨st, mem', hst, hrun, hrep'⟩ := ih₂ hq₂ v base S mem hsub hrep
      refine ⟨st, mem', le_trans hst (le_max_right _ _), ?_, ?_⟩
      · simpa [TM2.stepAux, hfv] using hrun
      · simpa [TM2.stepAux, hfv] using hrep'
    · simp only [compileStmt, hfv, ↓reduceIte] at hsub
      obtain ⟨st, mem', hst, hrun, hrep'⟩ := ih₁ hq₁ v base S mem hsub hrep
      refine ⟨st, mem', le_trans hst (le_max_left _ _), ?_, ?_⟩
      · simpa [TM2.stepAux, hfv] using hrun
      · simpa [TM2.stepAux, hfv] using hrep'
  | push k f q ih =>
    intro v base S mem hsub hrep
    have hq' : ∀ k', stmtPushed tm k' q ⊆ reachSym tm outputAlph k' := by
      intro k' a ha; apply hq k'; simp only [stmtPushed]
      split_ifs
      · exact Finset.mem_union_right _ ha
      · exact ha
    have hhd := sublistAt_cons_head hsub
    have htl := sublistAt_cons_tail hsub
    have hstep1 : flatStep prog ⟨some base, mem⟩ =
        ⟨some (base + 1), (encK tm k, encSym tm inputAlph outputAlph k (f v)) :: mem⟩ := by
      simp [flatStep, hhd, flatStepInstr]
    have hrep1 : MemRepresents tm inputAlph outputAlph
        (Function.update S k (f v :: S k))
        ((encK tm k, encSym tm inputAlph outputAlph k (f v)) :: mem) := by
      constructor
      · intro k' a ha
        by_cases hk : k' = k
        · subst hk; rw [Function.update_self] at ha
          rcases List.mem_cons.mp ha with rfl | hrest
          · apply hq k'; simp only [stmtPushed, ↓reduceDIte]
            exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩)
          · exact hrep.1 k' a hrest
        · rw [Function.update_of_ne hk] at ha; exact hrep.1 k' a ha
      · intro k'
        by_cases hk : k' = k
        · subst hk; rw [Function.update_self, memProj_cons_eq, hrep.2 k', List.map_cons]
        · rw [Function.update_of_ne hk,
            memProj_cons_ne (fun h => hk (encK_injective tm h).symm), hrep.2 k']
    obtain ⟨st, mem', hst, hrun, hrep'⟩ := ih hq' v (base + 1) _ _ htl hrep1
    refine ⟨st + 1, mem', by simp [stmtMaxSteps]; omega, ?_, hrep'⟩
    dsimp only [flatRun]
    rw [hstep1]
    exact hrun
  | peek k f q ih =>
    intro v base S mem hsub hrep
    simp only [compileStmt] at hsub
    set syms := symList tm inputAlph outputAlph k with hsyms_def
    set bodyBase := base + syms.length + 1
    set codeNone := compileStmt tm inputAlph outputAlph entryPC q (f v none) bodyBase
    let compileCont := fun a b => compileStmt tm inputAlph outputAlph entryPC q (f v (some a)) b
    let br := buildBranchesAux (encSym tm inputAlph outputAlph k) compileCont
      (bodyBase + codeNone.length) syms
    have hbr_spec := buildBranchesAux_spec (encSym tm inputAlph outputAlph k) compileCont
      (bodyBase + codeNone.length) syms
    have hsub_disp : SublistAt prog
        (compileDispatch true (encK tm k) base ((0, bodyBase) :: br.1)) base :=
      sublistAt_append_left (sublistAt_append_left hsub)
    have hdisp_len : (compileDispatch true (encK tm k) base ((0, bodyBase) :: br.1)).length =
        syms.length + 1 := by
      rw [compileDispatch_length, List.length_cons, hbr_spec.1]
    have hsub_none : SublistAt prog codeNone bodyBase := by
      have h1 := sublistAt_append_right (sublistAt_append_left hsub)
      rw [hdisp_len, ← Nat.add_assoc] at h1
      exact h1
    have hsub_br : SublistAt prog br.2 (bodyBase + codeNone.length) := by
      have h1 := sublistAt_append_right hsub
      rw [List.length_append, hdisp_len, ← Nat.add_assoc, ← Nat.add_assoc] at h1
      exact h1
    cases hSk : S k with
    | nil =>
      have hempty : memProj (encK tm k) mem = [] := by rw [hrep.2 k, hSk]; rfl
      have hstep1 := dispatch_empty hsub_disp hempty
      obtain ⟨st, mem', hst, hrun, hrep'⟩ := ih hq (f v none) bodyBase S mem hsub_none hrep
      refine ⟨st + 1, mem', by simp [stmtMaxSteps, ← hsyms_def]; omega, ?_, ?_⟩
      · dsimp only [flatRun]
        rw [hstep1]
        simpa [TM2.stepAux, hSk] using hrun
      · simpa [TM2.stepAux, hSk] using hrep'
    | cons a rest =>
      have ha_reach : a ∈ reachSym tm outputAlph k := hrep.1 k a (by rw [hSk]; simp)
      have ha_mem : a ∈ syms := mem_symList_of_reach tm inputAlph outputAlph k ha_reach
      have hproj : memProj (encK tm k) mem =
          encSym tm inputAlph outputAlph k a :: rest.map (encSym tm inputAlph outputAlph k) := by
        rw [hrep.2 k, hSk]; rfl
      obtain ⟨memPopped, hpop, _, _⟩ := memPop_of_cons hproj
      obtain ⟨hlen_br, hfst_br, hmem_br⟩ := hbr_spec
      obtain ⟨tgt, htgt_mem, htgt_sub, htgt_ge, htgt_len⟩ := hmem_br a ha_mem
      have huniq : ∀ p ∈ (0, bodyBase) :: br.1,
          p.1 = encSym tm inputAlph outputAlph k a → p.2 = tgt := by
        intro p hp hp1
        rcases List.mem_cons.mp hp with rfl | hp'
        · have := encSym_pos tm inputAlph outputAlph k a; omega
        · have hnodup : syms.Nodup := symList_nodup tm inputAlph outputAlph k
          have hnodup_fst : (br.1.map Prod.fst).Nodup := by
            rw [hfst_br]
            exact hnodup.map_on (fun x hx y hy hxy =>
              encSym_inj_on_symList tm inputAlph outputAlph k hx hy hxy)
          exact nodup_fst_snd_eq hnodup_fst hp' htgt_mem hp1
      obtain ⟨st1, hst1, hrun1⟩ := dispatch_nonempty (encSym_pos tm inputAlph outputAlph k a) hpop
        ((0, bodyBase) :: br.1) tgt hsub_disp (List.mem_cons_of_mem _ htgt_mem) huniq
      simp only [↓reduceIte] at hrun1
      have hsub_tgt : SublistAt prog (compileCont a tgt) tgt := by
        have hsh := sublistAt_shift hsub_br htgt_sub htgt_len
        rwa [Nat.add_sub_of_le htgt_ge] at hsh
      obtain ⟨st2, mem', hst2, hrun2, hrep'⟩ := ih hq (f v (some a)) tgt S mem hsub_tgt hrep
      have hlen_pairs : ((0, bodyBase) :: br.1).length = syms.length + 1 := by
        rw [List.length_cons, hlen_br]
      rw [hlen_pairs] at hst1
      refine ⟨st1 + st2, mem', by simp [stmtMaxSteps, ← hsyms_def]; omega, ?_, ?_⟩
      · rw [flatRun_add, hrun1]
        simpa [TM2.stepAux, hSk] using hrun2
      · simpa [TM2.stepAux, hSk] using hrep'
  | pop k f q ih =>
    intro v base S mem hsub hrep
    simp only [compileStmt] at hsub
    set syms := symList tm inputAlph outputAlph k with hsyms_def
    set bodyBase := base + syms.length + 1
    set codeNone := compileStmt tm inputAlph outputAlph entryPC q (f v none) bodyBase
    let compileCont := fun a b => compileStmt tm inputAlph outputAlph entryPC q (f v (some a)) b
    let br := buildBranchesAux (encSym tm inputAlph outputAlph k) compileCont
      (bodyBase + codeNone.length) syms
    have hbr_spec := buildBranchesAux_spec (encSym tm inputAlph outputAlph k) compileCont
      (bodyBase + codeNone.length) syms
    have hsub_disp : SublistAt prog
        (compileDispatch false (encK tm k) base ((0, bodyBase) :: br.1)) base :=
      sublistAt_append_left (sublistAt_append_left hsub)
    have hdisp_len : (compileDispatch false (encK tm k) base ((0, bodyBase) :: br.1)).length =
        syms.length + 1 := by
      rw [compileDispatch_length, List.length_cons, hbr_spec.1]
    have hsub_none : SublistAt prog codeNone bodyBase := by
      have h1 := sublistAt_append_right (sublistAt_append_left hsub)
      rw [hdisp_len, ← Nat.add_assoc] at h1
      exact h1
    have hsub_br : SublistAt prog br.2 (bodyBase + codeNone.length) := by
      have h1 := sublistAt_append_right hsub
      rw [List.length_append, hdisp_len, ← Nat.add_assoc, ← Nat.add_assoc] at h1
      exact h1
    cases hSk : S k with
    | nil =>
      have hempty : memProj (encK tm k) mem = [] := by rw [hrep.2 k, hSk]; rfl
      have hstep1 := dispatch_empty hsub_disp hempty
      have hupd : Function.update S k [] = S := by
        funext k'; by_cases hk : k' = k
        · subst hk; simp [hSk]
        · exact Function.update_of_ne hk _ _
      obtain ⟨st, mem', hst, hrun, hrep'⟩ := ih hq (f v none) bodyBase S mem hsub_none hrep
      refine ⟨st + 1, mem', by simp [stmtMaxSteps, ← hsyms_def]; omega, ?_, ?_⟩
      · dsimp only [flatRun]
        rw [hstep1]
        simpa [TM2.stepAux, hSk, hupd] using hrun
      · simpa [TM2.stepAux, hSk, hupd] using hrep'
    | cons a rest =>
      have ha_reach : a ∈ reachSym tm outputAlph k := hrep.1 k a (by rw [hSk]; simp)
      have ha_mem : a ∈ syms := mem_symList_of_reach tm inputAlph outputAlph k ha_reach
      have hproj : memProj (encK tm k) mem =
          encSym tm inputAlph outputAlph k a :: rest.map (encSym tm inputAlph outputAlph k) := by
        rw [hrep.2 k, hSk]; rfl
      obtain ⟨memPopped, hpop, hpop_k, hpop_other⟩ := memPop_of_cons hproj
      obtain ⟨hlen_br, hfst_br, hmem_br⟩ := hbr_spec
      obtain ⟨tgt, htgt_mem, htgt_sub, htgt_ge, htgt_len⟩ := hmem_br a ha_mem
      have huniq : ∀ p ∈ (0, bodyBase) :: br.1,
          p.1 = encSym tm inputAlph outputAlph k a → p.2 = tgt := by
        intro p hp hp1
        rcases List.mem_cons.mp hp with rfl | hp'
        · have := encSym_pos tm inputAlph outputAlph k a; omega
        · have hnodup : syms.Nodup := symList_nodup tm inputAlph outputAlph k
          have hnodup_fst : (br.1.map Prod.fst).Nodup := by
            rw [hfst_br]
            exact hnodup.map_on (fun x hx y hy hxy =>
              encSym_inj_on_symList tm inputAlph outputAlph k hx hy hxy)
          exact nodup_fst_snd_eq hnodup_fst hp' htgt_mem hp1
      obtain ⟨st1, hst1, hrun1⟩ := dispatch_nonempty (encSym_pos tm inputAlph outputAlph k a) hpop
        ((0, bodyBase) :: br.1) tgt hsub_disp (List.mem_cons_of_mem _ htgt_mem) huniq
      simp only [Bool.false_eq_true, ↓reduceIte] at hrun1
      have hrep_pop : MemRepresents tm inputAlph outputAlph (Function.update S k rest) memPopped := by
        constructor
        · intro k' x hx
          by_cases hk : k' = k
          · subst hk; rw [Function.update_self] at hx
            exact hrep.1 k' x (by rw [hSk]; exact List.mem_cons_of_mem _ hx)
          · rw [Function.update_of_ne hk] at hx; exact hrep.1 k' x hx
        · intro k'
          by_cases hk : k' = k
          · subst hk; rw [Function.update_self]; exact hpop_k
          · rw [Function.update_of_ne hk, hpop_other _ (fun h => hk (encK_injective tm h)), hrep.2 k']
      have hsub_tgt : SublistAt prog (compileCont a tgt) tgt := by
        have hsh := sublistAt_shift hsub_br htgt_sub htgt_len
        rwa [Nat.add_sub_of_le htgt_ge] at hsh
      obtain ⟨st2, mem', hst2, hrun2, hrep'⟩ :=
        ih hq (f v (some a)) tgt (Function.update S k rest) memPopped hsub_tgt hrep_pop
      have hlen_pairs : ((0, bodyBase) :: br.1).length = syms.length + 1 := by
        rw [List.length_cons, hlen_br]
      rw [hlen_pairs] at hst1
      refine ⟨st1 + st2, mem', by simp [stmtMaxSteps, ← hsyms_def]; omega, ?_, ?_⟩
      · rw [flatRun_add, hrun1]
        simpa [TM2.stepAux, hSk] using hrun2
      · simpa [TM2.stepAux, hSk] using hrep'

/-- Top-level helper to concatenate compiled blocks for a list of elements. -/
def buildAllAux {α : Type*} (compileOne : α → ℕ → List Instr) (curBase : ℕ) :
    List α → List ℕ × List Instr
  | [] => ([], [])
  | x :: rest =>
    let code := compileOne x curBase
    let (starts, moreCode) := buildAllAux compileOne (curBase + code.length) rest
    (curBase :: starts, code ++ moreCode)

lemma buildAllAux_spec {α : Type*} (compileOne : α → ℕ → List Instr) (curBase : ℕ) (l : List α) :
    (buildAllAux compileOne curBase l).1.length = l.length ∧
    ∀ (pos : ℕ) (hpos : pos < l.length) (hpos1 : pos < (buildAllAux compileOne curBase l).1.length),
      let st := (buildAllAux compileOne curBase l).1[pos]'hpos1
      curBase ≤ st ∧
      SublistAt (buildAllAux compileOne curBase l).2 (compileOne (l[pos]'hpos) st) (st - curBase) := by
  induction l generalizing curBase with
  | nil => simp [buildAllAux]
  | cons x rest ih =>
    obtain ⟨hlen, hspec⟩ := ih (curBase + (compileOne x curBase).length)
    refine ⟨?_, fun pos hpos hpos1 => ?_⟩
    · simp only [buildAllAux, List.length_cons, hlen]
    · cases pos with
      | zero =>
        refine ⟨?_, ?_⟩
        · simp only [buildAllAux, List.getElem_cons_zero]; exact le_rfl
        · simp only [buildAllAux, List.getElem_cons_zero, Nat.sub_self]
          intro j hj
          simp only [Nat.zero_add]
          rw [List.getElem?_append_left hj, List.getElem?_eq_getElem hj]
      | succ p =>
        have hp : p < rest.length := by simpa using hpos
        have hp1 : p < (buildAllAux compileOne (curBase + (compileOne x curBase).length) rest).1.length := by
          rw [hlen]; exact hp
        obtain ⟨hge, hsub⟩ := hspec p hp hp1
        refine ⟨?_, ?_⟩
        · simp only [buildAllAux, List.getElem_cons_succ]; omega
        · simp only [buildAllAux, List.getElem_cons_succ]
          intro j hj
          have h1 := hsub j hj
          have hidx : (buildAllAux compileOne (curBase + (compileOne x curBase).length) rest).1[p]'hp1 -
              curBase + j = (compileOne x curBase).length +
              ((buildAllAux compileOne (curBase + (compileOne x curBase).length) rest).1[p]'hp1 -
                (curBase + (compileOne x curBase).length) + j) := by omega
          rw [hidx, List.getElem?_append_right (Nat.le_add_right _ _)]
          simpa [Nat.add_sub_cancel_left] using h1

/-- Compile an entire `FinTM2` with `inputAlphabet : tm.Γ k₀ ≃ Bool`, `outputAlphabet : tm.Γ k₁ ≃ Bool`. -/
theorem compile_FinTM2 (inputAlph : tm.Γ tm.k₀ ≃ Bool) (outputAlph : tm.Γ tm.k₁ ≃ Bool) :
    ∃ (prog : List Instr) (k₀ k₁ accSym C_step : ℕ),
      1 ≤ C_step ∧
      ∀ (inp : List Bool) (out : List Bool) (steps : ℕ),
        TM2OutputsInTime tm (inp.map inputAlph.symm) (some (out.map outputAlph.symm)) steps →
        ∀ T, C_step * steps + 1 ≤ T →
          let res := flatRun prog T ⟨some 0, initFlatMem k₀ inp⟩
          res.pc = none ∧ (memPeek k₁ res.mem = some accSym ↔ out.head? = some true) := by
  classical
  let _ := tm.kFin
  let _ := tm.ΛFin
  let _ := tm.σFin
  let _ := tm.Γk₀Fin
  -- Enumerate all `(l, v) : tm.Λ × tm.σ` with `(tm.main, tm.initialState)` placed at index `0`!
  let eAll : tm.Λ × tm.σ ≃ Fin (Fintype.card (tm.Λ × tm.σ)) := Fintype.equivFin (tm.Λ × tm.σ)
  let N := Fintype.card (tm.Λ × tm.σ)
  have hNpos : 0 < N := Fintype.card_pos_iff.mpr ⟨(tm.main, tm.initialState)⟩
  let idx0 : Fin N := eAll (tm.main, tm.initialState)
  let swap0 : Equiv.Perm (Fin N) := Equiv.swap ⟨0, hNpos⟩ idx0
  let eLV : tm.Λ × tm.σ ≃ Fin N := eAll.trans swap0
  have heLV0 : (eLV (tm.main, tm.initialState)).val = 0 := by
    simp [eLV, swap0, idx0]
  let entryPC : tm.Λ → tm.σ → ℕ := fun l v => (eLV (l, v)).val
  let compileOne : Fin N → ℕ → List Instr := fun i b =>
    let lv := eLV.symm i
    compileStmt tm inputAlph outputAlph entryPC (tm.m lv.1) lv.2 b
  let built := buildAllAux compileOne N (List.finRange N)
  let starts := built.1
  let bodyCode := built.2
  let jumpTable : List Instr := starts.map jumpInstr
  let prog : List Instr := jumpTable ++ bodyCode
  have hbuild_spec := buildAllAux_spec compileOne N (List.finRange N)
  have hstarts_len : starts.length = N := by
    simpa [starts, built] using hbuild_spec.1
  have hjt_len : jumpTable.length = N := by simp [jumpTable, hstarts_len]
  -- Maximum steps per TM2.step
  let C_step : ℕ :=
    ((Finset.univ : Finset tm.Λ).sup (fun l => stmtMaxSteps tm inputAlph outputAlph (tm.m l))) + 2
  have hC_ge : 1 ≤ C_step := by dsimp [C_step]; omega
  -- Single TM2.step simulation lemma
  have hstep_sim : ∀ (l : tm.Λ) (v : tm.σ) (S : ∀ k, List (tm.Γ k)) (mem : FlatMem),
      MemRepresents tm inputAlph outputAlph S mem →
      ∃ (st : ℕ) (mem' : FlatMem),
        st ≤ C_step ∧
        flatRun prog st ⟨some (entryPC l v), mem⟩ =
          ⟨(TM2.stepAux (tm.m l) v S).l.map (fun l' => entryPC l' (TM2.stepAux (tm.m l) v S).var), mem'⟩ ∧
        MemRepresents tm inputAlph outputAlph (TM2.stepAux (tm.m l) v S).stk mem' := by
    intro l v S mem hrep
    let idx := eLV (l, v)
    have hidx_lt : idx.val < N := idx.isLt
    have hidx_st : idx.val < starts.length := by rw [hstarts_len]; exact hidx_lt
    have hjump_get : prog[idx.val]? = some (jumpInstr (starts[idx.val]'hidx_st)) := by
      rw [List.getElem?_append_left (by rw [hjt_len]; exact hidx_lt)]
      simp [jumpTable, List.getElem?_eq_getElem hidx_st]
    have hstep0 : flatStep prog ⟨some (entryPC l v), mem⟩ =
        ⟨some (starts[idx.val]'hidx_st), mem⟩ := by
      change flatStep prog ⟨some idx.val, mem⟩ = _
      simp [flatStep, hjump_get, flatStepInstr_jump]
    obtain ⟨hge, hsub_body⟩ := hbuild_spec.2 idx.val (by simp [hidx_lt]) hidx_st
    have hge' : N ≤ starts[idx.val]'hidx_st := hge
    have heq_lv : eLV.symm ((List.finRange N)[idx.val]'(by simp [hidx_lt])) = (l, v) := by
      simp [idx]
    simp only [compileOne, heq_lv] at hsub_body
    have hsub_prog : SublistAt prog
        (compileStmt tm inputAlph outputAlph entryPC (tm.m l) v (starts[idx.val]'hidx_st))
        (starts[idx.val]'hidx_st) := by
      intro j hj
      have h1 := hsub_body j hj
      have hidx2 : starts[idx.val]'hidx_st + j =
          jumpTable.length + (starts[idx.val]'hidx_st - N + j) := by
        rw [hjt_len]; omega
      rw [hidx2, List.getElem?_append_right (Nat.le_add_right _ _)]
      simpa [Nat.add_sub_cancel_left] using h1
    obtain ⟨st, mem', hst, hrun, hrep'⟩ := compileStmt_correct tm inputAlph outputAlph entryPC prog
      (tm.m l) (stmtPushed_subset_reachSym tm outputAlph l) v
      (starts[idx.val]'hidx_st) S mem hsub_prog hrep
    have hst_le : st + 1 ≤ C_step := by
      have hsup : stmtMaxSteps tm inputAlph outputAlph (tm.m l) ≤
          (Finset.univ : Finset tm.Λ).sup (fun l' => stmtMaxSteps tm inputAlph outputAlph (tm.m l')) :=
        Finset.le_sup (f := fun l' => stmtMaxSteps tm inputAlph outputAlph (tm.m l')) (Finset.mem_univ l)
      dsimp only [C_step]; omega
    refine ⟨st + 1, mem', hst_le, ?_, hrep'⟩
    dsimp only [flatRun]
    rw [hstep0]
    exact hrun
  -- Multi-step simulation by induction on iterate steps `n`
  have hiter_none : ∀ (n : ℕ), (flip bind tm.step)^[n] none = none := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply]; exact ih
  have hiter : ∀ (n : ℕ) (c c' : tm.Cfg),
      (flip bind tm.step)^[n] (some c) = some c' →
      ∀ (mem : FlatMem),
        MemRepresents tm inputAlph outputAlph c.stk mem →
        ∃ (st : ℕ) (mem' : FlatMem),
          st ≤ C_step * n ∧
          flatRun prog st ⟨c.l.map (fun l => entryPC l c.var), mem⟩ =
            ⟨c'.l.map (fun l => entryPC l c'.var), mem'⟩ ∧
          MemRepresents tm inputAlph outputAlph c'.stk mem' := by
    intro n
    induction n with
    | zero =>
      intro c c' hev mem hrep
      simp only [Function.iterate_zero, id_eq, Option.some.injEq] at hev
      subst hev
      exact ⟨0, mem, Nat.zero_le _, rfl, hrep⟩
    | succ n ih =>
      intro c c' hev mem hrep
      rw [Function.iterate_succ_apply] at hev
      cases hstep : tm.step c with
      | none =>
        change (flip bind tm.step)^[n] (tm.step c) = some c' at hev
        rw [hstep, hiter_none] at hev
        cases hev
      | some b =>
        change (flip bind tm.step)^[n] (tm.step c) = some c' at hev
        rw [hstep] at hev
        rcases c with ⟨cl, cvar, cstk⟩
        cases cl with
        | none =>
          simp [FinTM2.step, TM2.step] at hstep
        | some l =>
          simp only [FinTM2.step, TM2.step] at hstep
          injection hstep with hstep
          subst hstep
          obtain ⟨st1, mem1, hst1, hrun1, hrep1⟩ := hstep_sim l cvar cstk mem hrep
          obtain ⟨st2, mem2, hst2, hrun2, hrep2⟩ := ih _ c' hev mem1 hrep1
          refine ⟨st1 + st2, mem2, ?_, ?_, hrep2⟩
          · rw [Nat.mul_succ]; omega
          · rw [flatRun_add]
            simpa using (by rw [hrun1]; exact hrun2)
  refine ⟨prog, encK tm tm.k₀, encK tm tm.k₁,
    encSym tm inputAlph outputAlph tm.k₁ (outputAlph.symm true), C_step, hC_ge, ?_⟩
  intro inp out steps hout T hT
  have hinit_k0 : (initList tm (inp.map inputAlph.symm)).stk tm.k₀ = inp.map inputAlph.symm := by
    simp [initList]
  have hinit_rep : MemRepresents tm inputAlph outputAlph
      (initList tm (inp.map inputAlph.symm)).stk (initFlatMem (encK tm tm.k₀) inp) := by
    constructor
    · intro k a ha
      by_cases hk : k = tm.k₀
      · subst hk; exact mem_reachSym_of_k0 tm outputAlph a
      · simp [initList, hk] at ha
    · intro k
      by_cases hk : k = tm.k₀
      · subst hk
        rw [hinit_k0, memProj_initFlatMem_eq, List.map_map]
        apply List.map_congr_left
        intro b _
        exact (encSym_k0 tm inputAlph outputAlph b).symm
      · simp only [initList, hk, ↓reduceDIte]
        rw [memProj_initFlatMem_ne (fun h => hk (encK_injective tm h))]
        rfl
  obtain ⟨st, mem', hst, hrun, hrep'⟩ :=
    hiter hout.steps (initList tm (inp.map inputAlph.symm)) (haltList tm (out.map outputAlph.symm))
      hout.evals_in_steps (initFlatMem (encK tm tm.k₀) inp) hinit_rep
  have hst_le_T : st ≤ T := by
    have h1 : hout.steps ≤ steps := hout.steps_le_m
    have h2 : C_step * hout.steps ≤ C_step * steps := Nat.mul_le_mul_left C_step h1
    omega
  have hrun0 : flatRun prog st ⟨some 0, initFlatMem (encK tm tm.k₀) inp⟩ = ⟨none, mem'⟩ := by
    have he0 : entryPC tm.main tm.initialState = 0 := heLV0
    simpa [initList, haltList, he0] using hrun
  have hT_split : T = st + (T - st) := by omega
  have hfinal : flatRun prog T ⟨some 0, initFlatMem (encK tm tm.k₀) inp⟩ = ⟨none, mem'⟩ := by
    rw [hT_split, flatRun_add, hrun0, flatRun_halted]
  refine ⟨by rw [hfinal], ?_⟩
  have hhalt_k1 : (haltList tm (out.map outputAlph.symm)).stk tm.k₁ = out.map outputAlph.symm := by
    simp [haltList]
  rw [hfinal, memPeek_eq_head?, hrep'.2 tm.k₁, hhalt_k1]
  cases out with
  | nil => simp
  | cons b tl =>
    simp only [List.map_cons, List.head?_cons, Option.some.injEq]
    constructor
    · intro heq
      have ha1 : outputAlph.symm b ∈ symList tm inputAlph outputAlph tm.k₁ :=
        mem_symList_of_reach tm inputAlph outputAlph tm.k₁ (mem_reachSym_of_k1 tm outputAlph b)
      have ha2 : outputAlph.symm true ∈ symList tm inputAlph outputAlph tm.k₁ :=
        mem_symList_of_reach tm inputAlph outputAlph tm.k₁ (mem_reachSym_of_k1 tm outputAlph true)
      have hsym_eq := encSym_inj_on_symList tm inputAlph outputAlph tm.k₁ ha1 ha2 heq
      exact outputAlph.symm.injective hsym_eq
    · intro hb; subst hb; rfl

end Compile


/- Section 1: Horner evaluation for `Polynomial ℕ` -/

def coeffsDesc (p : Polynomial ℕ) : ℕ → List ℕ
  | 0 => [p.coeff 0]
  | d + 1 => p.coeff (d + 1) :: coeffsDesc p d

lemma coeffsDesc_length (p : Polynomial ℕ) (d : ℕ) :
    (coeffsDesc p d).length = d + 1 := by
  induction d with
  | zero => rfl
  | succ d ih => simp [coeffsDesc, ih]

def hornerEval (n : ℕ) : List ℕ → ℕ → ℕ
  | [], acc => acc
  | c :: cs, acc => hornerEval n cs (acc * n + c)

lemma hornerEval_coeffsDesc (p : Polynomial ℕ) (n d acc : ℕ) :
    hornerEval n (coeffsDesc p d) acc =
      acc * n ^ (d + 1) + ∑ i ∈ Finset.range (d + 1), p.coeff i * n ^ i := by
  induction d generalizing acc with
  | zero =>
    simp [coeffsDesc, hornerEval]
  | succ d ih =>
    simp only [coeffsDesc, hornerEval]
    rw [ih (acc * n + p.coeff (d + 1)), Finset.sum_range_succ (n := d + 1)]
    ring

lemma hornerEval_eq_eval (p : Polynomial ℕ) (n : ℕ) :
    hornerEval n (coeffsDesc p p.natDegree) 0 = p.eval n := by
  rw [hornerEval_coeffsDesc, zero_mul, zero_add, Polynomial.eval_eq_sum_range]

lemma hornerEval_le_eval_succ (p : Polynomial ℕ) (n d : ℕ) (hd : d ≤ p.natDegree) :
    ∀ k ≤ d, hornerEval n ((coeffsDesc p d).take k) 0 ≤ p.eval (n + 1) := by
  have htake : ∀ (a : ℕ) (cs : List ℕ), hornerEval n cs a ≤ hornerEval (n + 1) cs a := by
    intro a cs
    induction cs generalizing a with
    | nil => exact le_rfl
    | cons c rest ih =>
      simp only [hornerEval]
      have h1 : a * n + c ≤ a * (n + 1) + c := by
        have := Nat.mul_le_mul_left a (Nat.le_add_right n 1)
        omega
      have hmono : ∀ (x y : ℕ) (l : List ℕ), x ≤ y → hornerEval (n + 1) l x ≤ hornerEval (n + 1) l y := by
        intro x y l hxy
        induction l generalizing x y with
        | nil => exact hxy
        | cons c' r' ihr =>
          simp only [hornerEval]
          exact ihr _ _ (by have := Nat.mul_le_mul_right (n + 1) hxy; omega)
      exact le_trans (ih _) (hmono _ _ rest h1)
  have hprefix : ∀ (a : ℕ) (l₁ l₂ : List ℕ), hornerEval (n + 1) l₁ a ≤ hornerEval (n + 1) (l₁ ++ l₂) a := by
    intro a l₁ l₂
    induction l₁ generalizing a with
    | nil =>
      simp only [List.nil_append, hornerEval]
      induction l₂ generalizing a with
      | nil => exact le_rfl
      | cons c r ih2 =>
        simp only [hornerEval]
        have ha : a ≤ a * (n + 1) + c := by
          have : a * 1 ≤ a * (n + 1) := Nat.mul_le_mul_left a (by omega)
          omega
        exact le_trans ha (ih2 _)
    | cons c r ih1 =>
      simp only [List.cons_append, hornerEval]
      exact ih1 _
  intro k hk
  have h1 := htake 0 ((coeffsDesc p d).take k)
  have h2 := hprefix 0 ((coeffsDesc p d).take k) ((coeffsDesc p d).drop k)
  rw [List.take_append_drop] at h2
  have h3 : hornerEval (n + 1) (coeffsDesc p d) 0 ≤ p.eval (n + 1) := by
    rw [hornerEval_coeffsDesc, zero_mul, zero_add, Polynomial.eval_eq_sum_range]
    exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ hd))
  exact le_trans h1 (le_trans h2 h3)

/- Section 2: `FinTM2` construction for `redFn hdr pW pT` -/

def redEncU (n : ℕ) : List Bool :=
  List.replicate n true ++ [false]

def redFn (hdr : List Bool) (pW pT : Polynomial ℕ) (x : List Bool) : List Bool :=
  hdr ++ delimit x ++ redEncU (pW.eval x.length) ++ List.replicate (pT.eval x.length) true

section RedMachine

-- Stack indices in `Fin 9`
private abbrev kIn     : Fin 9 := 0
private abbrev kOut    : Fin 9 := 1
private abbrev kXRev   : Fin 9 := 2
private abbrev kXFwd   : Fin 9 := 3
private abbrev kNCnt   : Fin 9 := 4
private abbrev kNTmp   : Fin 9 := 5
private abbrev kAcc    : Fin 9 := 6
private abbrev kAccTmp : Fin 9 := 7
private abbrev kBuf    : Fin 9 := 8

private abbrev RedΓ : Fin 9 → Type := fun _ => Bool
private abbrev RedL (m : ℕ) : Type := Fin 8 ⊕ (Fin m × Fin 4)
private abbrev Redσ : Type := Option Bool

private abbrev lDecode  {m : ℕ} : RedL m := Sum.inl 0
private abbrev lEmitHdr {m : ℕ} : RedL m := Sum.inl 1
private abbrev lRevX    {m : ℕ} : RedL m := Sum.inl 2
private abbrev lDelimit {m : ℕ} : RedL m := Sum.inl 3
private abbrev lEmitW   {m : ℕ} : RedL m := Sum.inl 4
private abbrev lEmitT   {m : ℕ} : RedL m := Sum.inl 5
private abbrev lCleanN  {m : ℕ} : RedL m := Sum.inl 6
private abbrev lEncOut  {m : ℕ} : RedL m := Sum.inl 7

private abbrev lMulPop  {m : ℕ} (i : Fin m) : RedL m := Sum.inr (i, 0)
private abbrev lMulAdd  {m : ℕ} (i : Fin m) : RedL m := Sum.inr (i, 1)
private abbrev lMulRes  {m : ℕ} (i : Fin m) : RedL m := Sum.inr (i, 2)
private abbrev lMulBack {m : ℕ} (i : Fin m) : RedL m := Sum.inr (i, 3)

private def pushListStmt {m : ℕ} (k : Fin 9) :
    List Bool → TM2.Stmt RedΓ (RedL m) Redσ → TM2.Stmt RedΓ (RedL m) Redσ
  | [], next => next
  | b :: bs, next => .push k (fun _ => b) (pushListStmt k bs next)

private lemma stepAux_pushListStmt {m : ℕ} (k : Fin 9) (bs : List Bool)
    (next : TM2.Stmt RedΓ (RedL m) Redσ) (v : Redσ) (S : Fin 9 → List Bool) :
    TM2.stepAux (pushListStmt k bs next) v S =
      TM2.stepAux next v (Function.update S k (bs.reverse ++ S k)) := by
  induction bs generalizing S with
  | nil =>
    simp [pushListStmt, Function.update_eq_self]
  | cons b rest ih =>
    simp only [pushListStmt, TM2.stepAux, ih, Function.update_idem, Function.update_self,
      List.reverse_cons, List.append_assoc, List.singleton_append]

private def pushTruesStmt {m : ℕ} (k : Fin 9) :
    ℕ → TM2.Stmt RedΓ (RedL m) Redσ → TM2.Stmt RedΓ (RedL m) Redσ
  | 0, next => next
  | n + 1, next => .push k (fun _ => true) (pushTruesStmt k n next)

private lemma stepAux_pushTruesStmt {m : ℕ} (k : Fin 9) (n : ℕ)
    (next : TM2.Stmt RedΓ (RedL m) Redσ) (v : Redσ) (S : Fin 9 → List Bool) :
    TM2.stepAux (pushTruesStmt k n next) v S =
      TM2.stepAux next v (Function.update S k (List.replicate n true ++ S k)) := by
  induction n generalizing S with
  | zero =>
    simp [pushTruesStmt, Function.update_eq_self]
  | succ n ih =>
    simp only [pushTruesStmt, TM2.stepAux, ih, Function.update_idem, Function.update_self,
      List.replicate_succ']
    simp [List.append_assoc]

/-- The `FinTM2` computing `redFn hdr pW pT` on `bitEncode`d bitstrings. -/
def redTM (hdr : List Bool) (pW pT : Polynomial ℕ) : FinTM2 :=
  let csW := coeffsDesc pW pW.natDegree
  let csT := coeffsDesc pT pT.natDegree
  let cs := csW ++ csT
  let m := cs.length
  let hmW : 0 < csW.length := by rw [coeffsDesc_length]; omega
  let hmT : csW.length < m := by
    dsimp [m, cs]; rw [List.length_append, coeffsDesc_length, coeffsDesc_length]; omega
  { K := Fin 9
    kDecidableEq := inferInstance
    kFin := inferInstance
    k₀ := kIn
    k₁ := kOut
    Γ := RedΓ
    Λ := RedL m
    ΛFin := inferInstance
    main := lDecode
    σ := Redσ
    σFin := inferInstance
    initialState := none
    Γk₀Fin := inferInstance
    m := fun l =>
      match l with
      | Sum.inl 0 => -- lDecode: pop [true, b, false] from kIn -> push b to kXRev, true to kNCnt
        .pop kIn (fun _ o => o)
          (.branch (fun v => v.isSome)
            (.pop kIn (fun _ o => o)
              (.pop kIn (fun v _ => v)
                (.push kXRev (fun v => v.getD false)
                  (.push kNCnt (fun _ => true)
                    (.goto (fun _ => lDecode))))))
            (.goto (fun _ => lEmitHdr)))
      | Sum.inl 1 => -- lEmitHdr: push hdr onto kBuf
        pushListStmt kBuf hdr (.goto (fun _ => lRevX))
      | Sum.inl 2 => -- lRevX: reverse kXRev into kXFwd
        .pop kXRev (fun _ o => o)
          (.branch (fun v => v.isSome)
            (.push kXFwd (fun v => v.getD false) (.goto (fun _ => lRevX)))
            (.goto (fun _ => lDelimit)))
      | Sum.inl 3 => -- lDelimit: pop b from kXFwd, push true then b onto kBuf; end push false
        .pop kXFwd (fun _ o => o)
          (.branch (fun v => v.isSome)
            (.push kBuf (fun _ => true)
              (.push kBuf (fun v => v.getD false) (.goto (fun _ => lDelimit))))
            (.push kBuf (fun _ => false)
              (.goto (fun _ => lMulPop ⟨0, by omega⟩))))
      | Sum.inl 4 => -- lEmitW: flush kAcc to kBuf as trues, then push false, start pT
        .pop kAcc (fun _ o => o)
          (.branch (fun v => v.isSome)
            (.push kBuf (fun _ => true) (.goto (fun _ => lEmitW)))
            (.push kBuf (fun _ => false) (.goto (fun _ => lMulPop ⟨csW.length, hmT⟩))))
      | Sum.inl 5 => -- lEmitT: flush kAcc to kBuf as trues, goto lCleanN
        .pop kAcc (fun _ o => o)
          (.branch (fun v => v.isSome)
            (.push kBuf (fun _ => true) (.goto (fun _ => lEmitT)))
            (.goto (fun _ => lCleanN)))
      | Sum.inl 6 => -- lCleanN: empty kNCnt, goto lEncOut
        .pop kNCnt (fun _ o => o)
          (.branch (fun v => v.isSome)
            (.goto (fun _ => lCleanN))
            (.goto (fun _ => lEncOut)))
      | Sum.inl 7 => -- lEncOut: pop b from kBuf, push false, b, true onto kOut; end halt!
        .pop kBuf (fun _ o => o)
          (.branch (fun v => v.isSome)
            (.push kOut (fun _ => false)
              (.push kOut (fun v => v.getD false)
                (.push kOut (fun _ => true) (.goto (fun _ => lEncOut)))))
            .halt)
      | Sum.inr (idx, 0) => -- lMulPop
        .pop kAcc (fun _ o => o)
          (.branch (fun v => v.isSome)
            (.goto (fun _ => lMulAdd idx))
            (.goto (fun _ => lMulBack idx)))
      | Sum.inr (idx, 1) => -- lMulAdd
        .pop kNCnt (fun _ o => o)
          (.branch (fun v => v.isSome)
            (.push kNTmp (fun _ => true)
              (.push kAccTmp (fun _ => true) (.goto (fun _ => lMulAdd idx))))
            (.goto (fun _ => lMulRes idx)))
      | Sum.inr (idx, 2) => -- lMulRes
        .pop kNTmp (fun _ o => o)
          (.branch (fun v => v.isSome)
            (.push kNCnt (fun _ => true) (.goto (fun _ => lMulRes idx)))
            (.goto (fun _ => lMulPop idx)))
      | Sum.inr (idx, 3) => -- lMulBack
        .pop kAccTmp (fun _ o => o)
          (.branch (fun v => v.isSome)
            (.push kAcc (fun _ => true) (.goto (fun _ => lMulBack idx)))
            (pushTruesStmt kAcc (cs[idx.val]'idx.isLt)
              (.goto (fun _ =>
                if h1 : idx.val + 1 = csW.length then lEmitW
                else if h2 : idx.val + 1 < m then lMulPop ⟨idx.val + 1, h2⟩
                else lEmitT)))) }

/- Section 3: Helper to chain `EvalsToInTime` steps cleanly -/

private lemma cfg_eq {hdr : List Bool} {pW pT : Polynomial ℕ}
    {l₁ l₂ : Option (redTM hdr pW pT).Λ} {v₁ v₂ : Redσ}
    {s₁ s₂ : Fin 9 → List Bool} (hl : l₁ = l₂) (hv : v₁ = v₂) (hs : ∀ k : Fin 9, s₁ k = s₂ k) :
    (⟨l₁, v₁, s₁⟩ : (redTM hdr pW pT).Cfg) = ⟨l₂, v₂, s₂⟩ := by
  subst hl; subst hv; congr; funext k; exact hs k

private def evals_step {tm : FinTM2} {c c₁ : tm.Cfg} {out : Option tm.Cfg} {t : ℕ}
    (hstep : tm.step c = some c₁) (hrest : EvalsToInTime tm.step c₁ out t) :
    EvalsToInTime tm.step c out (t + 1) :=
  ⟨⟨hrest.steps + 1, by
      rw [Function.iterate_succ_apply]
      change (flip bind tm.step)^[hrest.steps] (tm.step c) = out
      rw [hstep]
      exact hrest.evals_in_steps⟩,
   Nat.add_le_add_right hrest.steps_le_m 1⟩

private def evals_trans {tm : FinTM2} {a b c : tm.Cfg} {t₁ t₂ : ℕ}
    (h1 : EvalsToInTime tm.step a (some b) t₁)
    (h2 : EvalsToInTime tm.step b (some c) t₂) :
    EvalsToInTime tm.step a (some c) (t₁ + t₂) := by
  have h := EvalsToInTime.trans tm.step t₁ t₂ a b (some c) h1 h2
  rwa [Nat.add_comm] at h

private def evals_mono {tm : FinTM2} {a : tm.Cfg} {b : Option tm.Cfg} {t₁ t₂ : ℕ}
    (h : EvalsToInTime tm.step a b t₁) (hle : t₁ ≤ t₂) :
    EvalsToInTime tm.step a b t₂ :=
  ⟨h.toEvalsTo, le_trans h.steps_le_m hle⟩

private def evals_cast {tm : FinTM2} {a : tm.Cfg} {b₁ b₂ : Option tm.Cfg} {t₁ t₂ : ℕ}
    (h : EvalsToInTime tm.step a b₁ t₁) (hb : b₁ = b₂) (ht : t₁ = t₂) :
    EvalsToInTime tm.step a b₂ t₂ := by
  subst hb; subst ht; exact h

private def mkStk (inL outL xRevL xFwdL nCntL nTmpL accL accTmpL bufL : List Bool) :
    Fin 9 → List Bool
  | ⟨0, _⟩ => inL
  | ⟨1, _⟩ => outL
  | ⟨2, _⟩ => xRevL
  | ⟨3, _⟩ => xFwdL
  | ⟨4, _⟩ => nCntL
  | ⟨5, _⟩ => nTmpL
  | ⟨6, _⟩ => accL
  | ⟨7, _⟩ => accTmpL
  | ⟨8, _⟩ => bufL

private lemma mkStk_upd0 (inL outL xRevL xFwdL nCntL nTmpL accL accTmpL bufL s : List Bool) :
    Function.update (mkStk inL outL xRevL xFwdL nCntL nTmpL accL accTmpL bufL) kIn s =
      mkStk s outL xRevL xFwdL nCntL nTmpL accL accTmpL bufL := by
  funext i; fin_cases i <;> rfl

private lemma mkStk_upd1 (inL outL xRevL xFwdL nCntL nTmpL accL accTmpL bufL s : List Bool) :
    Function.update (mkStk inL outL xRevL xFwdL nCntL nTmpL accL accTmpL bufL) kOut s =
      mkStk inL s xRevL xFwdL nCntL nTmpL accL accTmpL bufL := by
  funext i; fin_cases i <;> rfl

private lemma mkStk_upd2 (inL outL xRevL xFwdL nCntL nTmpL accL accTmpL bufL s : List Bool) :
    Function.update (mkStk inL outL xRevL xFwdL nCntL nTmpL accL accTmpL bufL) kXRev s =
      mkStk inL outL s xFwdL nCntL nTmpL accL accTmpL bufL := by
  funext i; fin_cases i <;> rfl

private lemma mkStk_upd3 (inL outL xRevL xFwdL nCntL nTmpL accL accTmpL bufL s : List Bool) :
    Function.update (mkStk inL outL xRevL xFwdL nCntL nTmpL accL accTmpL bufL) kXFwd s =
      mkStk inL outL xRevL s nCntL nTmpL accL accTmpL bufL := by
  funext i; fin_cases i <;> rfl

private lemma mkStk_upd4 (inL outL xRevL xFwdL nCntL nTmpL accL accTmpL bufL s : List Bool) :
    Function.update (mkStk inL outL xRevL xFwdL nCntL nTmpL accL accTmpL bufL) kNCnt s =
      mkStk inL outL xRevL xFwdL s nTmpL accL accTmpL bufL := by
  funext i; fin_cases i <;> rfl

private lemma mkStk_upd5 (inL outL xRevL xFwdL nCntL nTmpL accL accTmpL bufL s : List Bool) :
    Function.update (mkStk inL outL xRevL xFwdL nCntL nTmpL accL accTmpL bufL) kNTmp s =
      mkStk inL outL xRevL xFwdL nCntL s accL accTmpL bufL := by
  funext i; fin_cases i <;> rfl

private lemma mkStk_upd6 (inL outL xRevL xFwdL nCntL nTmpL accL accTmpL bufL s : List Bool) :
    Function.update (mkStk inL outL xRevL xFwdL nCntL nTmpL accL accTmpL bufL) kAcc s =
      mkStk inL outL xRevL xFwdL nCntL nTmpL s accTmpL bufL := by
  funext i; fin_cases i <;> rfl

private lemma mkStk_upd7 (inL outL xRevL xFwdL nCntL nTmpL accL accTmpL bufL s : List Bool) :
    Function.update (mkStk inL outL xRevL xFwdL nCntL nTmpL accL accTmpL bufL) kAccTmp s =
      mkStk inL outL xRevL xFwdL nCntL nTmpL accL s bufL := by
  funext i; fin_cases i <;> rfl

private lemma mkStk_upd8 (inL outL xRevL xFwdL nCntL nTmpL accL accTmpL bufL s : List Bool) :
    Function.update (mkStk inL outL xRevL xFwdL nCntL nTmpL accL accTmpL bufL) kBuf s =
      mkStk inL outL xRevL xFwdL nCntL nTmpL accL accTmpL s := by
  funext i; fin_cases i <;> rfl

/- Section 4: Phase-by-phase correctness and exact step bounds of `redTM` -/

private lemma bitEncode_listBool (l : List Bool) :
    bitEncode l = l.flatMap (fun b => [true, b, false]) := by
  induction l with
  | nil => rfl
  | cons b tl ih =>
    change delimit [b] ++ bitEncode tl = true :: b :: false :: tl.flatMap (fun b => [true, b, false])
    rw [ih]; rfl

private lemma bitEncode_listBool_length (l : List Bool) :
    (bitEncode l).length = 3 * l.length := by
  rw [bitEncode_listBool]
  induction l with
  | nil => rfl
  | cons b tl ih => simp [ih]; omega

private def redTM_decode (hdr : List Bool) (pW pT : Polynomial ℕ) :
    ∀ (x xRev nCnt : List Bool) (v : Redσ),
      EvalsToInTime (redTM hdr pW pT).step
        ⟨some lDecode, v, mkStk (bitEncode x) [] xRev [] nCnt [] [] [] []⟩
        (some ⟨some lEmitHdr, none,
          mkStk [] [] (x.reverse ++ xRev) [] (List.replicate x.length true ++ nCnt) [] [] [] []⟩)
        (x.length + 1) := by
  intro x
  induction x with
  | nil =>
    intro xRev nCnt v
    refine evals_step ?_ (EvalsToInTime.refl _ _)
    apply congrArg some; apply cfg_eq rfl rfl; intro k; fin_cases k <;> rfl
  | cons b tl ih =>
    intro xRev nCnt v
    have h1 : (redTM hdr pW pT).step
        ⟨some lDecode, v, mkStk (bitEncode (b :: tl)) [] xRev [] nCnt [] [] [] []⟩ =
        some ⟨some lDecode, some b,
          mkStk (bitEncode tl) [] (b :: xRev) [] (true :: nCnt) [] [] [] []⟩ := by
      rw [bitEncode_listBool]
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, ← bitEncode_listBool]
      apply congrArg some; apply cfg_eq rfl rfl; intro k; fin_cases k <;> rfl
    have hfull := evals_step h1 (ih (b :: xRev) (true :: nCnt) (some b))
    exact evals_cast hfull (by simp [List.reverse_cons, List.append_assoc, List.replicate_succ']) rfl

private def redTM_emitHdr (hdr : List Bool) (pW pT : Polynomial ℕ)
    (xRev nCnt : List Bool) (v : Redσ) :
    EvalsToInTime (redTM hdr pW pT).step
      ⟨some lEmitHdr, v, mkStk [] [] xRev [] nCnt [] [] [] []⟩
      (some ⟨some lRevX, v, mkStk [] [] xRev [] nCnt [] [] [] hdr.reverse⟩)
      1 := by
  refine evals_step ?_ (EvalsToInTime.refl _ _)
  change some (TM2.stepAux (pushListStmt kBuf hdr (.goto (fun _ => lRevX))) v
    (mkStk [] [] xRev [] nCnt [] [] [] [])) = _
  rw [stepAux_pushListStmt]
  apply congrArg some; apply cfg_eq rfl rfl
  intro k; fin_cases k <;> first | rfl | exact List.append_nil _

private def redTM_revX (hdr : List Bool) (pW pT : Polynomial ℕ) :
    ∀ (xRev xFwd nCnt buf : List Bool) (v : Redσ),
      EvalsToInTime (redTM hdr pW pT).step
        ⟨some lRevX, v, mkStk [] [] xRev xFwd nCnt [] [] [] buf⟩
        (some ⟨some lDelimit, none, mkStk [] [] [] (xRev.reverse ++ xFwd) nCnt [] [] [] buf⟩)
        (xRev.length + 1) := by
  intro xRev
  induction xRev with
  | nil =>
    intro xFwd nCnt buf v
    refine evals_step ?_ (EvalsToInTime.refl _ _)
    apply congrArg some; apply cfg_eq rfl rfl; intro k; fin_cases k <;> rfl
  | cons b tl ih =>
    intro xFwd nCnt buf v
    have h1 : (redTM hdr pW pT).step
        ⟨some lRevX, v, mkStk [] [] (b :: tl) xFwd nCnt [] [] [] buf⟩ =
        some ⟨some lRevX, some b, mkStk [] [] tl (b :: xFwd) nCnt [] [] [] buf⟩ := by
      apply congrArg some; apply cfg_eq rfl rfl; intro k; fin_cases k <;> rfl
    have hfull := evals_step h1 (ih (b :: xFwd) nCnt buf (some b))
    exact evals_cast hfull (by simp [List.reverse_cons, List.append_assoc]) rfl

private def redTM_delimit (hdr : List Bool) (pW pT : Polynomial ℕ) :
    ∀ (xFwd nCnt buf : List Bool) (v : Redσ),
      EvalsToInTime (redTM hdr pW pT).step
        ⟨some lDelimit, v, mkStk [] [] [] xFwd nCnt [] [] [] buf⟩
        (some ⟨some (lMulPop ⟨0, by rw [List.length_append, coeffsDesc_length]; omega⟩), none,
          mkStk [] [] [] [] nCnt [] [] [] ((delimit xFwd).reverse ++ buf)⟩)
        (xFwd.length + 1) := by
  intro xFwd
  induction xFwd with
  | nil =>
    intro nCnt buf v
    refine evals_step ?_ (EvalsToInTime.refl _ _)
    apply congrArg some; apply cfg_eq rfl rfl; intro k; fin_cases k <;> rfl
  | cons b tl ih =>
    intro nCnt buf v
    have h1 : (redTM hdr pW pT).step
        ⟨some lDelimit, v, mkStk [] [] [] (b :: tl) nCnt [] [] [] buf⟩ =
        some ⟨some lDelimit, some b, mkStk [] [] [] tl nCnt [] [] [] (b :: true :: buf)⟩ := by
      apply congrArg some; apply cfg_eq rfl rfl; intro k; fin_cases k <;> rfl
    have hfull := evals_step h1 (ih nCnt (b :: true :: buf) (some b))
    exact evals_cast hfull (by simp [delimit, List.reverse_cons, List.append_assoc]) rfl

private def redTM_mulAdd (hdr : List Bool) (pW pT : Polynomial ℕ)
    (idx : Fin ((coeffsDesc pW pW.natDegree ++ coeffsDesc pT pT.natDegree).length)) :
    ∀ (n1 n2 a atmp : ℕ) (buf : List Bool) (v : Redσ),
      EvalsToInTime (redTM hdr pW pT).step
        ⟨some (lMulAdd idx), v,
          mkStk [] [] [] [] (List.replicate n1 true) (List.replicate n2 true)
            (List.replicate a true) (List.replicate atmp true) buf⟩
        (some ⟨some (lMulRes idx), none,
          mkStk [] [] [] [] [] (List.replicate (n1 + n2) true)
            (List.replicate a true) (List.replicate (n1 + atmp) true) buf⟩)
        (n1 + 1) := by
  intro n1
  induction n1 with
  | zero =>
    intro n2 a atmp buf v
    refine evals_step ?_ (EvalsToInTime.refl _ _)
    apply congrArg some; apply cfg_eq rfl rfl
    intro k; fin_cases k <;> first | rfl | exact congrArg (fun m => List.replicate m true) (zero_add _).symm
  | succ n1 ih =>
    intro n2 a atmp buf v
    have h1 : (redTM hdr pW pT).step
        ⟨some (lMulAdd idx), v,
          mkStk [] [] [] [] (List.replicate (n1 + 1) true) (List.replicate n2 true)
            (List.replicate a true) (List.replicate atmp true) buf⟩ =
        some ⟨some (lMulAdd idx), some true,
          mkStk [] [] [] [] (List.replicate n1 true) (List.replicate (n2 + 1) true)
            (List.replicate a true) (List.replicate (atmp + 1) true) buf⟩ := by
      apply congrArg some; apply cfg_eq rfl rfl; intro k; fin_cases k <;> rfl
    have hfull := evals_step h1 (ih (n2 + 1) a (atmp + 1) buf (some true))
    exact evals_cast hfull (by
      have heq1 : n1 + (n2 + 1) = n1 + 1 + n2 := by omega
      have heq2 : n1 + (atmp + 1) = n1 + 1 + atmp := by omega
      rw [heq1, heq2]) rfl

private def redTM_mulRes (hdr : List Bool) (pW pT : Polynomial ℕ)
    (idx : Fin ((coeffsDesc pW pW.natDegree ++ coeffsDesc pT pT.natDegree).length)) :
    ∀ (n2 n1 a atmp : ℕ) (buf : List Bool) (v : Redσ),
      EvalsToInTime (redTM hdr pW pT).step
        ⟨some (lMulRes idx), v,
          mkStk [] [] [] [] (List.replicate n1 true) (List.replicate n2 true)
            (List.replicate a true) (List.replicate atmp true) buf⟩
        (some ⟨some (lMulPop idx), none,
          mkStk [] [] [] [] (List.replicate (n2 + n1) true) []
            (List.replicate a true) (List.replicate atmp true) buf⟩)
        (n2 + 1) := by
  intro n2
  induction n2 with
  | zero =>
    intro n1 a atmp buf v
    refine evals_step ?_ (EvalsToInTime.refl _ _)
    apply congrArg some; apply cfg_eq rfl rfl
    intro k; fin_cases k <;> first | rfl | exact congrArg (fun m => List.replicate m true) (zero_add _).symm
  | succ n2 ih =>
    intro n1 a atmp buf v
    have h1 : (redTM hdr pW pT).step
        ⟨some (lMulRes idx), v,
          mkStk [] [] [] [] (List.replicate n1 true) (List.replicate (n2 + 1) true)
            (List.replicate a true) (List.replicate atmp true) buf⟩ =
        some ⟨some (lMulRes idx), some true,
          mkStk [] [] [] [] (List.replicate (n1 + 1) true) (List.replicate n2 true)
            (List.replicate a true) (List.replicate atmp true) buf⟩ := by
      apply congrArg some; apply cfg_eq rfl rfl; intro k; fin_cases k <;> rfl
    have hfull := evals_step h1 (ih (n1 + 1) a atmp buf (some true))
    exact evals_cast hfull (by
      have heq : n2 + (n1 + 1) = n2 + 1 + n1 := by omega
      rw [heq]) rfl

private def redTM_mulPop (hdr : List Bool) (pW pT : Polynomial ℕ)
    (idx : Fin ((coeffsDesc pW pW.natDegree ++ coeffsDesc pT pT.natDegree).length)) :
    ∀ (a n atmp : ℕ) (buf : List Bool) (v : Redσ),
      EvalsToInTime (redTM hdr pW pT).step
        ⟨some (lMulPop idx), v,
          mkStk [] [] [] [] (List.replicate n true) []
            (List.replicate a true) (List.replicate atmp true) buf⟩
        (some ⟨some (lMulBack idx), none,
          mkStk [] [] [] [] (List.replicate n true) []
            [] (List.replicate (a * n + atmp) true) buf⟩)
        (a * (2 * n + 3) + 1) := by
  intro a
  induction a with
  | zero =>
    intro n atmp buf v
    simp only [zero_mul, zero_add]
    refine evals_step ?_ (EvalsToInTime.refl _ _)
    apply congrArg some; apply cfg_eq rfl rfl; intro k; fin_cases k <;> rfl
  | succ a ih =>
    intro n atmp buf v
    have h1 : (redTM hdr pW pT).step
        ⟨some (lMulPop idx), v,
          mkStk [] [] [] [] (List.replicate n true) []
            (List.replicate (a + 1) true) (List.replicate atmp true) buf⟩ =
        some ⟨some (lMulAdd idx), some true,
          mkStk [] [] [] [] (List.replicate n true) []
            (List.replicate a true) (List.replicate atmp true) buf⟩ := by
      apply congrArg some; apply cfg_eq rfl rfl; intro k; fin_cases k <;> rfl
    have h2 : EvalsToInTime (redTM hdr pW pT).step
        ⟨some (lMulAdd idx), some true,
          mkStk [] [] [] [] (List.replicate n true) []
            (List.replicate a true) (List.replicate atmp true) buf⟩
        (some ⟨some (lMulRes idx), none,
          mkStk [] [] [] [] [] (List.replicate n true)
            (List.replicate a true) (List.replicate (n + atmp) true) buf⟩)
        (n + 1) :=
      evals_cast (redTM_mulAdd hdr pW pT idx n 0 a atmp buf (some true)) (by simp) rfl
    have h3 : EvalsToInTime (redTM hdr pW pT).step
        ⟨some (lMulRes idx), none,
          mkStk [] [] [] [] [] (List.replicate n true)
            (List.replicate a true) (List.replicate (n + atmp) true) buf⟩
        (some ⟨some (lMulPop idx), none,
          mkStk [] [] [] [] (List.replicate n true) []
            (List.replicate a true) (List.replicate (n + atmp) true) buf⟩)
        (n + 1) :=
      evals_cast (redTM_mulRes hdr pW pT idx n 0 a (n + atmp) buf none) (by simp) rfl
    have h4 := ih n (n + atmp) buf none
    have h23 := evals_trans h2 h3
    have h234 := evals_trans h23 h4
    have hfull := evals_step h1 h234
    exact evals_cast hfull (by
      have heq_acc : a * n + (n + atmp) = (a + 1) * n + atmp := by ring
      rw [heq_acc]) (by ring)

private def redTM_mulBack (hdr : List Bool) (pW pT : Polynomial ℕ)
    (idx : Fin ((coeffsDesc pW pW.natDegree ++ coeffsDesc pT pT.natDegree).length)) :
    ∀ (atmp a n : ℕ) (buf : List Bool) (v : Redσ),
      let csW := coeffsDesc pW pW.natDegree
      let cs := csW ++ coeffsDesc pT pT.natDegree
      let nextL : RedL cs.length :=
        if _h1 : idx.val + 1 = csW.length then lEmitW
        else if h2 : idx.val + 1 < cs.length then lMulPop ⟨idx.val + 1, h2⟩
        else lEmitT
      EvalsToInTime (redTM hdr pW pT).step
        ⟨some (lMulBack idx), v,
          mkStk [] [] [] [] (List.replicate n true) []
            (List.replicate a true) (List.replicate atmp true) buf⟩
        (some ⟨some nextL, none,
          mkStk [] [] [] [] (List.replicate n true) []
            (List.replicate (cs[idx.val]'idx.isLt + (atmp + a)) true) [] buf⟩)
        (atmp + 1) := by
  intro atmp
  induction atmp with
  | zero =>
    intro a n buf v
    refine evals_step ?_ (EvalsToInTime.refl _ _)
    change some (TM2.stepAux (pushTruesStmt kAcc _ (.goto _)) none
      (Function.update (mkStk [] [] [] [] (List.replicate n true) []
        (List.replicate a true) [] buf) kAccTmp [])) = _
    rw [stepAux_pushTruesStmt]
    apply congrArg some; apply cfg_eq rfl rfl
    intro k; fin_cases k <;> first
      | rfl
      | (dsimp [Function.update, mkStk]
         rw [dif_neg (by decide : kAcc ≠ kAccTmp), zero_add, List.replicate_add])
  | succ atmp ih =>
    intro a n buf v
    have h1 : (redTM hdr pW pT).step
        ⟨some (lMulBack idx), v,
          mkStk [] [] [] [] (List.replicate n true) []
            (List.replicate a true) (List.replicate (atmp + 1) true) buf⟩ =
        some ⟨some (lMulBack idx), some true,
          mkStk [] [] [] [] (List.replicate n true) []
            (List.replicate (a + 1) true) (List.replicate atmp true) buf⟩ := by
      apply congrArg some; apply cfg_eq rfl rfl; intro k; fin_cases k <;> rfl
    have hfull := evals_step h1 (ih (a + 1) n buf (some true))
    exact evals_cast hfull (by
      have heq : atmp + (a + 1) = atmp + 1 + a := by omega
      rw [heq]) rfl

private def redTM_mulStep (hdr : List Bool) (pW pT : Polynomial ℕ)
    (idx : Fin ((coeffsDesc pW pW.natDegree ++ coeffsDesc pT pT.natDegree).length))
    (a n : ℕ) (buf : List Bool) (v : Redσ) :
    let csW := coeffsDesc pW pW.natDegree
    let cs := csW ++ coeffsDesc pT pT.natDegree
    let nextL : RedL cs.length :=
      if _h1 : idx.val + 1 = csW.length then lEmitW
      else if h2 : idx.val + 1 < cs.length then lMulPop ⟨idx.val + 1, h2⟩
      else lEmitT
    EvalsToInTime (redTM hdr pW pT).step
      ⟨some (lMulPop idx), v,
        mkStk [] [] [] [] (List.replicate n true) [] (List.replicate a true) [] buf⟩
      (some ⟨some nextL, none,
        mkStk [] [] [] [] (List.replicate n true) []
          (List.replicate (a * n + cs[idx.val]'idx.isLt) true) [] buf⟩)
      (a * (3 * n + 3) + 2) := by
  have h1 : EvalsToInTime (redTM hdr pW pT).step
      ⟨some (lMulPop idx), v,
        mkStk [] [] [] [] (List.replicate n true) [] (List.replicate a true) [] buf⟩
      (some ⟨some (lMulBack idx), none,
        mkStk [] [] [] [] (List.replicate n true) [] [] (List.replicate (a * n) true) buf⟩)
      (a * (2 * n + 3) + 1) :=
    evals_cast (redTM_mulPop hdr pW pT idx a n 0 buf v) (by simp) rfl
  have h2 := redTM_mulBack hdr pW pT idx (a * n) 0 n buf none
  have h12 := evals_trans h1 h2
  exact evals_cast h12 (by
    have hcomm : (coeffsDesc pW pW.natDegree ++ coeffsDesc pT pT.natDegree)[idx.val]'idx.isLt + (a * n + 0) =
        a * n + (coeffsDesc pW pW.natDegree ++ coeffsDesc pT pT.natDegree)[idx.val]'idx.isLt := by omega
    rw [hcomm]) (by ring)

private def redTM_hornerW (hdr : List Bool) (pW pT : Polynomial ℕ) (n : ℕ) (buf : List Bool) :
    ∀ (k : ℕ) (hk : k ≤ (coeffsDesc pW pW.natDegree).length) (v : Redσ),
      let csW := coeffsDesc pW pW.natDegree
      let cs := csW ++ coeffsDesc pT pT.natDegree
      let startL : RedL cs.length :=
        if h : k < csW.length then lMulPop ⟨k, by dsimp [cs]; rw [List.length_append]; omega⟩
        else lEmitW
      let a := hornerEval n (csW.take k) 0
      EvalsToInTime (redTM hdr pW pT).step
        ⟨some startL, v, mkStk [] [] [] [] (List.replicate n true) [] (List.replicate a true) [] buf⟩
        (some ⟨some lEmitW, if k = csW.length then v else none,
          mkStk [] [] [] [] (List.replicate n true) [] (List.replicate (pW.eval n) true) [] buf⟩)
        ((csW.length - k) * (pW.eval (n + 1) * (3 * n + 3) + 2)) := by
  intro k hk
  induction hrem : (coeffsDesc pW pW.natDegree).length - k generalizing k with
  | zero =>
    intro v
    have hkeq : k = (coeffsDesc pW pW.natDegree).length := by omega
    subst hkeq
    have htake : (coeffsDesc pW pW.natDegree).take (coeffsDesc pW pW.natDegree).length =
        coeffsDesc pW pW.natDegree := List.take_length
    simp only [lt_irrefl, ↓reduceDIte, ↓reduceIte, htake, hornerEval_eq_eval, Nat.sub_self, zero_mul]
    exact EvalsToInTime.refl _ _
  | succ r ih =>
    intro v
    have hklt : k < (coeffsDesc pW pW.natDegree).length := by omega
    have hklt_all : k < (coeffsDesc pW pW.natDegree ++ coeffsDesc pT pT.natDegree).length := by
      rw [List.length_append]; omega
    let idx : Fin (coeffsDesc pW pW.natDegree ++ coeffsDesc pT pT.natDegree).length := ⟨k, hklt_all⟩
    have hstep := redTM_mulStep hdr pW pT idx
      (hornerEval n ((coeffsDesc pW pW.natDegree).take k) 0) n buf v
    have hcoeff : (coeffsDesc pW pW.natDegree ++ coeffsDesc pT pT.natDegree)[k]'hklt_all =
        (coeffsDesc pW pW.natDegree)[k]'hklt := List.getElem_append_left hklt
    have htake_succ : hornerEval n ((coeffsDesc pW pW.natDegree).take (k + 1)) 0 =
        hornerEval n ((coeffsDesc pW pW.natDegree).take k) 0 * n +
          (coeffsDesc pW pW.natDegree)[k]'hklt := by
      rw [List.take_succ_eq_append_getElem hklt]
      have hgen : ∀ (l : List ℕ) (c a : ℕ), hornerEval n (l ++ [c]) a = hornerEval n l a * n + c := by
        intro l c a; induction l generalizing a with
        | nil => rfl
        | cons x xs ihx => simp [hornerEval, ihx]
      exact hgen _ _ _
    have ha_le : hornerEval n ((coeffsDesc pW pW.natDegree).take k) 0 ≤ pW.eval (n + 1) := by
      have hk' : k ≤ pW.natDegree := by rw [coeffsDesc_length] at hklt; omega
      exact hornerEval_le_eval_succ pW n pW.natDegree le_rfl k hk'
    have hstep_le : hornerEval n ((coeffsDesc pW pW.natDegree).take k) 0 * (3 * n + 3) + 2 ≤
        pW.eval (n + 1) * (3 * n + 3) + 2 := by
      have := Nat.mul_le_mul_right (3 * n + 3) ha_le; omega
    have hstep' := evals_mono hstep hstep_le
    dsimp only [idx] at hstep'
    have hrest := ih (k + 1) (by omega) (by omega) none
    have hne : k ≠ (coeffsDesc pW pW.natDegree).length := by omega
    simp only [hklt, ↓reduceDIte, hne, ↓reduceIte]
    have hmul : (pW.eval (n + 1) * (3 * n + 3) + 2) +
        ((coeffsDesc pW pW.natDegree).length - (k + 1)) * (pW.eval (n + 1) * (3 * n + 3) + 2) =
        ((coeffsDesc pW pW.natDegree).length - k) * (pW.eval (n + 1) * (3 * n + 3) + 2) := by
      have hsub : (coeffsDesc pW pW.natDegree).length - k =
          ((coeffsDesc pW pW.natDegree).length - (k + 1)) + 1 := by omega
      rw [hsub]; ring
    by_cases hlast : k + 1 = (coeffsDesc pW pW.natDegree).length
    · simp only [hlast, ↓reduceDIte, ↓reduceIte, lt_irrefl] at hstep' hrest
      have hstep'' : EvalsToInTime (redTM hdr pW pT).step
          ⟨some (lMulPop idx), v, mkStk [] [] [] [] (List.replicate n true) []
            (List.replicate (hornerEval n ((coeffsDesc pW pW.natDegree).take k) 0) true) [] buf⟩
          (some ⟨some lEmitW, none, mkStk [] [] [] [] (List.replicate n true) []
            (List.replicate (hornerEval n ((coeffsDesc pW pW.natDegree).take
              (coeffsDesc pW pW.natDegree).length) 0) true) [] buf⟩)
          (pW.eval (n + 1) * (3 * n + 3) + 2) :=
        evals_cast hstep' (by rw [hcoeff, ← htake_succ, hlast]) rfl
      have hmul' : (pW.eval (n + 1) * (3 * n + 3) + 2) +
          ((coeffsDesc pW pW.natDegree).length - (coeffsDesc pW pW.natDegree).length) *
            (pW.eval (n + 1) * (3 * n + 3) + 2) =
          ((coeffsDesc pW pW.natDegree).length - k) * (pW.eval (n + 1) * (3 * n + 3) + 2) := by
        rw [← hlast] at hmul ⊢; exact hmul
      exact evals_cast (evals_trans hstep'' hrest) rfl hmul'
    · have hk1lt : k + 1 < (coeffsDesc pW pW.natDegree).length := by omega
      have hk1all : k + 1 < (coeffsDesc pW pW.natDegree ++ coeffsDesc pT pT.natDegree).length := by
        rw [List.length_append]; omega
      simp only [hlast, ↓reduceDIte, hk1all, hk1lt] at hstep' hrest
      have hstep'' : EvalsToInTime (redTM hdr pW pT).step
          ⟨some (lMulPop idx), v, mkStk [] [] [] [] (List.replicate n true) []
            (List.replicate (hornerEval n ((coeffsDesc pW pW.natDegree).take k) 0) true) [] buf⟩
          (some ⟨some (lMulPop ⟨k + 1, hk1all⟩), none, mkStk [] [] [] [] (List.replicate n true) []
            (List.replicate (hornerEval n ((coeffsDesc pW pW.natDegree).take (k + 1)) 0) true) [] buf⟩)
          (pW.eval (n + 1) * (3 * n + 3) + 2) :=
        evals_cast hstep' (by rw [hcoeff, ← htake_succ]) rfl
      have hrest' : EvalsToInTime (redTM hdr pW pT).step
          ⟨some (lMulPop ⟨k + 1, hk1all⟩), none, mkStk [] [] [] [] (List.replicate n true) []
            (List.replicate (hornerEval n ((coeffsDesc pW pW.natDegree).take (k + 1)) 0) true) [] buf⟩
          (some ⟨some lEmitW, none, mkStk [] [] [] [] (List.replicate n true) []
            (List.replicate (pW.eval n) true) [] buf⟩)
          (((coeffsDesc pW pW.natDegree).length - (k + 1)) * (pW.eval (n + 1) * (3 * n + 3) + 2)) :=
        evals_cast hrest (by simp) rfl
      exact evals_cast (evals_trans hstep'' hrest') rfl hmul

private def redTM_hornerT (hdr : List Bool) (pW pT : Polynomial ℕ) (n : ℕ) (buf : List Bool) :
    ∀ (k : ℕ) (hk : k ≤ (coeffsDesc pT pT.natDegree).length) (v : Redσ),
      let csW := coeffsDesc pW pW.natDegree
      let csT := coeffsDesc pT pT.natDegree
      let cs := csW ++ csT
      let startL : RedL cs.length :=
        if h : k < csT.length then lMulPop ⟨csW.length + k, by dsimp [cs]; rw [List.length_append]; omega⟩
        else lEmitT
      let a := hornerEval n (csT.take k) 0
      EvalsToInTime (redTM hdr pW pT).step
        ⟨some startL, v, mkStk [] [] [] [] (List.replicate n true) [] (List.replicate a true) [] buf⟩
        (some ⟨some lEmitT, if k = csT.length then v else none,
          mkStk [] [] [] [] (List.replicate n true) [] (List.replicate (pT.eval n) true) [] buf⟩)
        ((csT.length - k) * (pT.eval (n + 1) * (3 * n + 3) + 2)) := by
  intro k hk
  induction hrem : (coeffsDesc pT pT.natDegree).length - k generalizing k with
  | zero =>
    intro v
    have hkeq : k = (coeffsDesc pT pT.natDegree).length := by omega
    subst hkeq
    have htake : (coeffsDesc pT pT.natDegree).take (coeffsDesc pT pT.natDegree).length =
        coeffsDesc pT pT.natDegree := List.take_length
    simp only [lt_irrefl, ↓reduceDIte, ↓reduceIte, htake, hornerEval_eq_eval, Nat.sub_self, zero_mul]
    exact EvalsToInTime.refl _ _
  | succ r ih =>
    intro v
    have hklt : k < (coeffsDesc pT pT.natDegree).length := by omega
    have hklt_all : (coeffsDesc pW pW.natDegree).length + k <
        (coeffsDesc pW pW.natDegree ++ coeffsDesc pT pT.natDegree).length := by
      rw [List.length_append]; omega
    let idx : Fin (coeffsDesc pW pW.natDegree ++ coeffsDesc pT pT.natDegree).length :=
      ⟨(coeffsDesc pW pW.natDegree).length + k, hklt_all⟩
    have hstep := redTM_mulStep hdr pW pT idx
      (hornerEval n ((coeffsDesc pT pT.natDegree).take k) 0) n buf v
    have hcoeff :
        (coeffsDesc pW pW.natDegree ++ coeffsDesc pT pT.natDegree)[(coeffsDesc pW pW.natDegree).length + k]'hklt_all =
        (coeffsDesc pT pT.natDegree)[k]'hklt := by
      rw [List.getElem_append_right (Nat.le_add_right _ _)]
      simp
    have htake_succ : hornerEval n ((coeffsDesc pT pT.natDegree).take (k + 1)) 0 =
        hornerEval n ((coeffsDesc pT pT.natDegree).take k) 0 * n +
          (coeffsDesc pT pT.natDegree)[k]'hklt := by
      rw [List.take_succ_eq_append_getElem hklt]
      have hgen : ∀ (l : List ℕ) (c a : ℕ), hornerEval n (l ++ [c]) a = hornerEval n l a * n + c := by
        intro l c a; induction l generalizing a with
        | nil => rfl
        | cons x xs ihx => simp [hornerEval, ihx]
      exact hgen _ _ _
    have ha_le : hornerEval n ((coeffsDesc pT pT.natDegree).take k) 0 ≤ pT.eval (n + 1) := by
      have hk' : k ≤ pT.natDegree := by rw [coeffsDesc_length] at hklt; omega
      exact hornerEval_le_eval_succ pT n pT.natDegree le_rfl k hk'
    have hstep_le : hornerEval n ((coeffsDesc pT pT.natDegree).take k) 0 * (3 * n + 3) + 2 ≤
        pT.eval (n + 1) * (3 * n + 3) + 2 := by
      have := Nat.mul_le_mul_right (3 * n + 3) ha_le; omega
    have hstep' := evals_mono hstep hstep_le
    dsimp only [idx] at hstep'
    have hrest := ih (k + 1) (by omega) (by omega) none
    have hne : k ≠ (coeffsDesc pT pT.natDegree).length := by omega
    have hneW : (coeffsDesc pW pW.natDegree).length + k + 1 ≠ (coeffsDesc pW pW.natDegree).length := by omega
    simp only [hklt, ↓reduceDIte, hne, ↓reduceIte]
    have hmul : (pT.eval (n + 1) * (3 * n + 3) + 2) +
        ((coeffsDesc pT pT.natDegree).length - (k + 1)) * (pT.eval (n + 1) * (3 * n + 3) + 2) =
        ((coeffsDesc pT pT.natDegree).length - k) * (pT.eval (n + 1) * (3 * n + 3) + 2) := by
      have hsub : (coeffsDesc pT pT.natDegree).length - k =
          ((coeffsDesc pT pT.natDegree).length - (k + 1)) + 1 := by omega
      rw [hsub]; ring
    by_cases hlast : k + 1 = (coeffsDesc pT pT.natDegree).length
    · have hnotlt : ¬((coeffsDesc pW pW.natDegree).length + k + 1 <
          (coeffsDesc pW pW.natDegree ++ coeffsDesc pT pT.natDegree).length) := by
        rw [List.length_append]; omega
      simp only [hneW, hnotlt, ↓reduceDIte, hlast, ↓reduceIte, lt_irrefl] at hstep' hrest
      have hstep'' : EvalsToInTime (redTM hdr pW pT).step
          ⟨some (lMulPop idx), v, mkStk [] [] [] [] (List.replicate n true) []
            (List.replicate (hornerEval n ((coeffsDesc pT pT.natDegree).take k) 0) true) [] buf⟩
          (some ⟨some lEmitT, none, mkStk [] [] [] [] (List.replicate n true) []
            (List.replicate (hornerEval n ((coeffsDesc pT pT.natDegree).take
              (coeffsDesc pT pT.natDegree).length) 0) true) [] buf⟩)
          (pT.eval (n + 1) * (3 * n + 3) + 2) :=
        evals_cast hstep' (by rw [hcoeff, ← htake_succ, hlast]) rfl
      have hmul' : (pT.eval (n + 1) * (3 * n + 3) + 2) +
          ((coeffsDesc pT pT.natDegree).length - (coeffsDesc pT pT.natDegree).length) *
            (pT.eval (n + 1) * (3 * n + 3) + 2) =
          ((coeffsDesc pT pT.natDegree).length - k) * (pT.eval (n + 1) * (3 * n + 3) + 2) := by
        rw [← hlast] at hmul ⊢; exact hmul
      exact evals_cast (evals_trans hstep'' hrest) rfl hmul'
    · have hk1lt : k + 1 < (coeffsDesc pT pT.natDegree).length := by omega
      have hk1all : (coeffsDesc pW pW.natDegree).length + k + 1 <
          (coeffsDesc pW pW.natDegree ++ coeffsDesc pT pT.natDegree).length := by
        rw [List.length_append]; omega
      simp only [hneW, hk1all, ↓reduceDIte, hlast, hk1lt] at hstep' hrest
      have hstep'' : EvalsToInTime (redTM hdr pW pT).step
          ⟨some (lMulPop idx), v, mkStk [] [] [] [] (List.replicate n true) []
            (List.replicate (hornerEval n ((coeffsDesc pT pT.natDegree).take k) 0) true) [] buf⟩
          (some ⟨some (lMulPop ⟨(coeffsDesc pW pW.natDegree).length + (k + 1), by
              rw [List.length_append]; omega⟩), none,
            mkStk [] [] [] [] (List.replicate n true) []
              (List.replicate (hornerEval n ((coeffsDesc pT pT.natDegree).take (k + 1)) 0) true) [] buf⟩)
          (pT.eval (n + 1) * (3 * n + 3) + 2) :=
        evals_cast hstep' (by
          have hfin : (⟨(coeffsDesc pW pW.natDegree).length + k + 1, hk1all⟩ :
              Fin (coeffsDesc pW pW.natDegree ++ coeffsDesc pT pT.natDegree).length) =
              ⟨(coeffsDesc pW pW.natDegree).length + (k + 1), by rw [List.length_append]; omega⟩ := by
            apply Fin.ext; dsimp; omega
          rw [hfin, hcoeff, ← htake_succ]) rfl
      have hrest' : EvalsToInTime (redTM hdr pW pT).step
          ⟨some (lMulPop ⟨(coeffsDesc pW pW.natDegree).length + (k + 1), by
              rw [List.length_append]; omega⟩), none,
            mkStk [] [] [] [] (List.replicate n true) []
              (List.replicate (hornerEval n ((coeffsDesc pT pT.natDegree).take (k + 1)) 0) true) [] buf⟩
          (some ⟨some lEmitT, none, mkStk [] [] [] [] (List.replicate n true) []
            (List.replicate (pT.eval n) true) [] buf⟩)
          (((coeffsDesc pT pT.natDegree).length - (k + 1)) * (pT.eval (n + 1) * (3 * n + 3) + 2)) :=
        evals_cast hrest (by simp) rfl
      exact evals_cast (evals_trans hstep'' hrest') rfl hmul

private def redTM_emitW (hdr : List Bool) (pW pT : Polynomial ℕ) :
    ∀ (a n : ℕ) (buf : List Bool) (v : Redσ),
      EvalsToInTime (redTM hdr pW pT).step
        ⟨some lEmitW, v, mkStk [] [] [] [] (List.replicate n true) [] (List.replicate a true) [] buf⟩
        (some ⟨some (lMulPop ⟨(coeffsDesc pW pW.natDegree).length, by
            rw [List.length_append, coeffsDesc_length, coeffsDesc_length]; omega⟩), none,
          mkStk [] [] [] [] (List.replicate n true) [] [] []
            ((redEncU a).reverse ++ buf)⟩)
        (a + 1) := by
  intro a
  induction a with
  | zero =>
    intro n buf v
    refine evals_step ?_ (EvalsToInTime.refl _ _)
    apply congrArg some; apply cfg_eq rfl rfl; intro k; fin_cases k <;> rfl
  | succ a ih =>
    intro n buf v
    have h1 : (redTM hdr pW pT).step
        ⟨some lEmitW, v, mkStk [] [] [] [] (List.replicate n true) [] (List.replicate (a + 1) true) [] buf⟩ =
        some ⟨some lEmitW, some true,
          mkStk [] [] [] [] (List.replicate n true) [] (List.replicate a true) [] (true :: buf)⟩ := by
      apply congrArg some; apply cfg_eq rfl rfl; intro k; fin_cases k <;> rfl
    have hfull := evals_step h1 (ih n (true :: buf) (some true))
    exact evals_cast hfull (by
      have hrep : List.replicate a true ++ true :: buf = true :: (List.replicate a true ++ buf) := by
        rw [← List.singleton_append (x := true) (l := buf), ← List.append_assoc,
          ← List.replicate_succ', List.replicate_succ, List.cons_append]
      simp [redEncU, List.reverse_append, List.reverse_replicate, List.replicate_succ, hrep]) rfl

private def redTM_emitT (hdr : List Bool) (pW pT : Polynomial ℕ) :
    ∀ (a n : ℕ) (buf : List Bool) (v : Redσ),
      EvalsToInTime (redTM hdr pW pT).step
        ⟨some lEmitT, v, mkStk [] [] [] [] (List.replicate n true) [] (List.replicate a true) [] buf⟩
        (some ⟨some lCleanN, none,
          mkStk [] [] [] [] (List.replicate n true) [] [] []
            (List.replicate a true ++ buf)⟩)
        (a + 1) := by
  intro a
  induction a with
  | zero =>
    intro n buf v
    refine evals_step ?_ (EvalsToInTime.refl _ _)
    apply congrArg some; apply cfg_eq rfl rfl; intro k; fin_cases k <;> rfl
  | succ a ih =>
    intro n buf v
    have h1 : (redTM hdr pW pT).step
        ⟨some lEmitT, v, mkStk [] [] [] [] (List.replicate n true) [] (List.replicate (a + 1) true) [] buf⟩ =
        some ⟨some lEmitT, some true,
          mkStk [] [] [] [] (List.replicate n true) [] (List.replicate a true) [] (true :: buf)⟩ := by
      apply congrArg some; apply cfg_eq rfl rfl; intro k; fin_cases k <;> rfl
    have hfull := evals_step h1 (ih n (true :: buf) (some true))
    exact evals_cast hfull (by simp [List.replicate_succ', List.append_assoc]) rfl

private def redTM_cleanN (hdr : List Bool) (pW pT : Polynomial ℕ) :
    ∀ (n : ℕ) (buf : List Bool) (v : Redσ),
      EvalsToInTime (redTM hdr pW pT).step
        ⟨some lCleanN, v, mkStk [] [] [] [] (List.replicate n true) [] [] [] buf⟩
        (some ⟨some lEncOut, none, mkStk [] [] [] [] [] [] [] [] buf⟩)
        (n + 1) := by
  intro n
  induction n with
  | zero =>
    intro buf v
    refine evals_step ?_ (EvalsToInTime.refl _ _)
    apply congrArg some; apply cfg_eq rfl rfl; intro k; fin_cases k <;> rfl
  | succ n ih =>
    intro buf v
    have h1 : (redTM hdr pW pT).step
        ⟨some lCleanN, v, mkStk [] [] [] [] (List.replicate (n + 1) true) [] [] [] buf⟩ =
        some ⟨some lCleanN, some true, mkStk [] [] [] [] (List.replicate n true) [] [] [] buf⟩ := by
      apply congrArg some; apply cfg_eq rfl rfl; intro k; fin_cases k <;> rfl
    exact evals_step h1 (ih buf (some true))

private def redTM_encOut (hdr : List Bool) (pW pT : Polynomial ℕ) :
    ∀ (buf out : List Bool) (v : Redσ),
      EvalsToInTime (redTM hdr pW pT).step
        ⟨some lEncOut, v, mkStk [] out [] [] [] [] [] [] buf⟩
        (some ⟨none, none, mkStk [] (bitEncode buf.reverse ++ out) [] [] [] [] [] [] []⟩)
        (buf.length + 1) := by
  intro buf
  induction buf with
  | nil =>
    intro out v
    refine evals_step ?_ (EvalsToInTime.refl _ _)
    apply congrArg some; apply cfg_eq rfl rfl; intro k; fin_cases k <;> rfl
  | cons b tl ih =>
    intro out v
    have h1 : (redTM hdr pW pT).step
        ⟨some lEncOut, v, mkStk [] out [] [] [] [] [] [] (b :: tl)⟩ =
        some ⟨some lEncOut, some b, mkStk [] (true :: b :: false :: out) [] [] [] [] [] [] tl⟩ := by
      apply congrArg some; apply cfg_eq rfl rfl; intro k; fin_cases k <;> rfl
    have hfull := evals_step h1 (ih (true :: b :: false :: out) (some b))
    exact evals_cast hfull (by
      have hbe : bitEncode (b :: tl).reverse ++ out = bitEncode tl.reverse ++ (true :: b :: false :: out) := by
        simp [bitEncode_listBool, List.reverse_cons, List.flatMap_append]
      rw [hbe]) rfl

/- Section 5: Main theorem `isPolyTime_redFn` -/

private lemma poly_eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) :
    p.eval a ≤ p.eval b := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  apply Finset.sum_le_sum
  intro i _
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

theorem isPolyTime_redFn (hdr : List Bool) (pW pT : Polynomial ℕ) :
    IsPolyTime (redFn hdr pW pT) := by
  let pW1 : Polynomial ℕ := pW.comp (Polynomial.X + 1)
  let pT1 : Polynomial ℕ := pT.comp (Polynomial.X + 1)
  let dW := pW.natDegree + 1
  let dT := pT.natDegree + 1
  let timePoly : Polynomial ℕ :=
    Polynomial.C (hdr.length + 20) +
    Polynomial.C 10 * Polynomial.X +
    Polynomial.C dW * (pW1 * (Polynomial.C 3 * Polynomial.X + Polynomial.C 3) + Polynomial.C 2) +
    Polynomial.C dT * (pT1 * (Polynomial.C 3 * Polynomial.X + Polynomial.C 3) + Polynomial.C 2) +
    Polynomial.C 2 * pW1 + Polynomial.C 2 * pT1
  refine ⟨{
    tm := redTM hdr pW pT
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := timePoly
    outputsFun := fun x => ?_ }⟩
  have hinit : initList (redTM hdr pW pT) (List.map (Equiv.refl Bool).invFun (bitEncode x)) =
      ⟨some lDecode, none, mkStk (bitEncode x) [] [] [] [] [] [] [] []⟩ := by
    apply cfg_eq rfl rfl; intro k; fin_cases k <;> first | rfl | exact List.map_id _
  have hhalt : haltList (redTM hdr pW pT)
      (List.map (Equiv.refl Bool).invFun (bitEncode (redFn hdr pW pT x))) =
      ⟨none, none, mkStk [] (bitEncode (redFn hdr pW pT x)) [] [] [] [] [] [] []⟩ := by
    apply cfg_eq rfl rfl; intro k; fin_cases k <;> first | rfl | exact List.map_id _
  change EvalsToInTime (redTM hdr pW pT).step
    (initList (redTM hdr pW pT) (List.map (Equiv.refl Bool).invFun (bitEncode x)))
    (some (haltList (redTM hdr pW pT)
      (List.map (Equiv.refl Bool).invFun (bitEncode (redFn hdr pW pT x)))))
    (timePoly.eval (bitEncode x).length)
  rw [hinit, hhalt]
  set n := x.length
  have h1 := redTM_decode hdr pW pT x [] [] none
  have h2 := redTM_emitHdr hdr pW pT x.reverse (List.replicate n true) none
  have h3 := redTM_revX hdr pW pT x.reverse [] (List.replicate n true) hdr.reverse none
  have h4 := redTM_delimit hdr pW pT x (List.replicate n true) hdr.reverse none
  have h5 := redTM_hornerW hdr pW pT n ((delimit x).reverse ++ hdr.reverse) 0 (Nat.zero_le _) none
  have h6 := redTM_emitW hdr pW pT (pW.eval n) n ((delimit x).reverse ++ hdr.reverse) none
  have h7 := redTM_hornerT hdr pW pT n
    ((redEncU (pW.eval n)).reverse ++ ((delimit x).reverse ++ hdr.reverse)) 0 (Nat.zero_le _) none
  have h8 := redTM_emitT hdr pW pT (pT.eval n) n
    ((redEncU (pW.eval n)).reverse ++ ((delimit x).reverse ++ hdr.reverse)) none
  have h9 := redTM_cleanN hdr pW pT n
    (List.replicate (pT.eval n) true ++
      ((redEncU (pW.eval n)).reverse ++ ((delimit x).reverse ++ hdr.reverse))) none
  have hbuf_eq :
      List.replicate (pT.eval n) true ++
        ((redEncU (pW.eval n)).reverse ++ ((delimit x).reverse ++ hdr.reverse)) =
      (redFn hdr pW pT x).reverse := by
    simp [redFn, List.reverse_append, List.reverse_replicate, List.append_assoc, n]
  have h10 := redTM_encOut hdr pW pT (redFn hdr pW pT x).reverse [] none
  have h1' : EvalsToInTime (redTM hdr pW pT).step
      ⟨some lDecode, none, mkStk (bitEncode x) [] [] [] [] [] [] [] []⟩
      (some ⟨some lEmitHdr, none, mkStk [] [] x.reverse [] (List.replicate n true) [] [] [] []⟩)
      (n + 1) := evals_cast h1 (by simp [n]) rfl
  have h3' : EvalsToInTime (redTM hdr pW pT).step
      ⟨some lRevX, none, mkStk [] [] x.reverse [] (List.replicate n true) [] [] [] hdr.reverse⟩
      (some ⟨some lDelimit, none, mkStk [] [] [] x (List.replicate n true) [] [] [] hdr.reverse⟩)
      (n + 1) := evals_cast h3 (by simp) (by simp [n])
  have h5' : EvalsToInTime (redTM hdr pW pT).step
      ⟨some (lMulPop ⟨0, by rw [List.length_append, coeffsDesc_length]; omega⟩), none,
        mkStk [] [] [] [] (List.replicate n true) [] [] [] ((delimit x).reverse ++ hdr.reverse)⟩
      (some ⟨some lEmitW, none,
        mkStk [] [] [] [] (List.replicate n true) [] (List.replicate (pW.eval n) true) []
          ((delimit x).reverse ++ hdr.reverse)⟩)
      (dW * (pW.eval (n + 1) * (3 * n + 3) + 2)) := by
    have hpos : 0 < (coeffsDesc pW pW.natDegree).length := by rw [coeffsDesc_length]; omega
    have hne : (0 : ℕ) ≠ (coeffsDesc pW pW.natDegree).length := by omega
    simpa [hpos, hne, hornerEval, coeffsDesc_length, dW] using h5
  have h7' : EvalsToInTime (redTM hdr pW pT).step
      ⟨some (lMulPop ⟨(coeffsDesc pW pW.natDegree).length, by
          rw [List.length_append, coeffsDesc_length, coeffsDesc_length]; omega⟩), none,
        mkStk [] [] [] [] (List.replicate n true) [] [] []
          ((redEncU (pW.eval n)).reverse ++ ((delimit x).reverse ++ hdr.reverse))⟩
      (some ⟨some lEmitT, none,
        mkStk [] [] [] [] (List.replicate n true) [] (List.replicate (pT.eval n) true) []
          ((redEncU (pW.eval n)).reverse ++ ((delimit x).reverse ++ hdr.reverse))⟩)
      (dT * (pT.eval (n + 1) * (3 * n + 3) + 2)) := by
    have hpos : 0 < (coeffsDesc pT pT.natDegree).length := by rw [coeffsDesc_length]; omega
    have hne : (0 : ℕ) ≠ (coeffsDesc pT pT.natDegree).length := by omega
    simpa [hpos, hne, hornerEval, coeffsDesc_length, dT] using h7
  have h8' : EvalsToInTime (redTM hdr pW pT).step
      ⟨some lEmitT, none,
        mkStk [] [] [] [] (List.replicate n true) [] (List.replicate (pT.eval n) true) []
          ((redEncU (pW.eval n)).reverse ++ ((delimit x).reverse ++ hdr.reverse))⟩
      (some ⟨some lCleanN, none,
        mkStk [] [] [] [] (List.replicate n true) [] [] [] (redFn hdr pW pT x).reverse⟩)
      (pT.eval n + 1) := evals_cast h8 (by rw [hbuf_eq]) rfl
  have h9' : EvalsToInTime (redTM hdr pW pT).step
      ⟨some lCleanN, none, mkStk [] [] [] [] (List.replicate n true) [] [] [] (redFn hdr pW pT x).reverse⟩
      (some ⟨some lEncOut, none, mkStk [] [] [] [] [] [] [] [] (redFn hdr pW pT x).reverse⟩)
      (n + 1) := by simpa [hbuf_eq] using h9
  have h10' : EvalsToInTime (redTM hdr pW pT).step
      ⟨some lEncOut, none, mkStk [] [] [] [] [] [] [] [] (redFn hdr pW pT x).reverse⟩
      (some ⟨none, none, mkStk [] (bitEncode (redFn hdr pW pT x)) [] [] [] [] [] [] []⟩)
      ((redFn hdr pW pT x).length + 1) := evals_cast h10 (by simp) (by simp)
  have hall := evals_trans h1' (evals_trans h2 (evals_trans h3' (evals_trans h4
    (evals_trans h5' (evals_trans h6 (evals_trans h7' (evals_trans h8' (evals_trans h9' h10'))))))))
  apply evals_mono hall
  have hn_le : n ≤ (bitEncode x).length := by
    rw [bitEncode_listBool_length]; omega
  have hpW_le : pW.eval n ≤ pW1.eval (bitEncode x).length := by
    dsimp [pW1]
    rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    exact poly_eval_mono pW (by omega)
  have hpW1_le : pW.eval (n + 1) ≤ pW1.eval (bitEncode x).length := by
    dsimp [pW1]
    rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    exact poly_eval_mono pW (by omega)
  have hpT_le : pT.eval n ≤ pT1.eval (bitEncode x).length := by
    dsimp [pT1]
    rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    exact poly_eval_mono pT (by omega)
  have hpT1_le : pT.eval (n + 1) ≤ pT1.eval (bitEncode x).length := by
    dsimp [pT1]
    rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    exact poly_eval_mono pT (by omega)
  have hred_len : (redFn hdr pW pT x).length = hdr.length + (2 * n + 1) + (pW.eval n + 1) + pT.eval n := by
    simp [redFn, redEncU, length_delimit, n]; omega
  have htermW : dW * (pW.eval (n + 1) * (3 * n + 3) + 2) ≤
      dW * (pW1.eval (bitEncode x).length * (3 * (bitEncode x).length + 3) + 2) := by
    apply Nat.mul_le_mul_left
    have := Nat.mul_le_mul hpW1_le (by omega : 3 * n + 3 ≤ 3 * (bitEncode x).length + 3)
    omega
  have htermT : dT * (pT.eval (n + 1) * (3 * n + 3) + 2) ≤
      dT * (pT1.eval (bitEncode x).length * (3 * (bitEncode x).length + 3) + 2) := by
    apply Nat.mul_le_mul_left
    have := Nat.mul_le_mul hpT1_le (by omega : 3 * n + 3 ≤ 3 * (bitEncode x).length + 3)
    omega
  have htime_eval : timePoly.eval (bitEncode x).length =
      (hdr.length + 20) + 10 * (bitEncode x).length +
      dW * (pW1.eval (bitEncode x).length * (3 * (bitEncode x).length + 3) + 2) +
      dT * (pT1.eval (bitEncode x).length * (3 * (bitEncode x).length + 3) + 2) +
      2 * pW1.eval (bitEncode x).length + 2 * pT1.eval (bitEncode x).length := by
    simp [timePoly]
  rw [hred_len, htime_eval]
  omega

end RedMachine

/-
Part 3a: Universal `FinTM2` (`univTM`), stack-update helpers, `univTM_clean`, and Phases 0–2
(Unpack `(u, w)`, Parse `parseInstance u`, Check `w.length ≤ W`, Build `initFlatMem`).
(Appended after `np_part1_flat.lean` inside `namespace NPCompleteR6H2`.)
-/

section UnivMachine

-- 15 stacks in `Fin 15`, all with alphabet `Bool`

private abbrev UnivΓ : Fin 15 → Type := fun _ => Bool
private abbrev UStk  : Type := Fin 15 → List Bool
private abbrev Univσ : Type := Bool × Bool × Bool × Option Bool
private abbrev initUσ : Univσ := (false, false, false, none)

private inductive UState : Type
  | s0  | s1  | s2  | s3  | s4  | s5  | s6  | s7  | s8  | s9
  | s10 | s11 | s12 | s13 | s14 | s15 | s16 | s17 | s18 | s19
  | s20 | s21 | s22 | s23 | s24 | s25 | s26 | s27 | s28 | s29
  | s30 | s31 | s32 | s33 | s34 | s35 | s36 | s37 | s38 | s39
  | s40 | s41 | s42 | s43 | s44 | s45 | s46 | s47 | s48 | s49
  | s50 | s51 | s52 | s53 | s54 | s55 | s56 | s57 | s58 | s59
  | s60 | s61 | s62 | s63 | s64 | s65 | s66 | s67 | s68 | s69
  deriving DecidableEq

private def uStateToFin : UState → Fin 70
  | .s0 => ⟨0, by omega⟩
  | .s1 => ⟨1, by omega⟩
  | .s2 => ⟨2, by omega⟩
  | .s3 => ⟨3, by omega⟩
  | .s4 => ⟨4, by omega⟩
  | .s5 => ⟨5, by omega⟩
  | .s6 => ⟨6, by omega⟩
  | .s7 => ⟨7, by omega⟩
  | .s8 => ⟨8, by omega⟩
  | .s9 => ⟨9, by omega⟩
  | .s10 => ⟨10, by omega⟩
  | .s11 => ⟨11, by omega⟩
  | .s12 => ⟨12, by omega⟩
  | .s13 => ⟨13, by omega⟩
  | .s14 => ⟨14, by omega⟩
  | .s15 => ⟨15, by omega⟩
  | .s16 => ⟨16, by omega⟩
  | .s17 => ⟨17, by omega⟩
  | .s18 => ⟨18, by omega⟩
  | .s19 => ⟨19, by omega⟩
  | .s20 => ⟨20, by omega⟩
  | .s21 => ⟨21, by omega⟩
  | .s22 => ⟨22, by omega⟩
  | .s23 => ⟨23, by omega⟩
  | .s24 => ⟨24, by omega⟩
  | .s25 => ⟨25, by omega⟩
  | .s26 => ⟨26, by omega⟩
  | .s27 => ⟨27, by omega⟩
  | .s28 => ⟨28, by omega⟩
  | .s29 => ⟨29, by omega⟩
  | .s30 => ⟨30, by omega⟩
  | .s31 => ⟨31, by omega⟩
  | .s32 => ⟨32, by omega⟩
  | .s33 => ⟨33, by omega⟩
  | .s34 => ⟨34, by omega⟩
  | .s35 => ⟨35, by omega⟩
  | .s36 => ⟨36, by omega⟩
  | .s37 => ⟨37, by omega⟩
  | .s38 => ⟨38, by omega⟩
  | .s39 => ⟨39, by omega⟩
  | .s40 => ⟨40, by omega⟩
  | .s41 => ⟨41, by omega⟩
  | .s42 => ⟨42, by omega⟩
  | .s43 => ⟨43, by omega⟩
  | .s44 => ⟨44, by omega⟩
  | .s45 => ⟨45, by omega⟩
  | .s46 => ⟨46, by omega⟩
  | .s47 => ⟨47, by omega⟩
  | .s48 => ⟨48, by omega⟩
  | .s49 => ⟨49, by omega⟩
  | .s50 => ⟨50, by omega⟩
  | .s51 => ⟨51, by omega⟩
  | .s52 => ⟨52, by omega⟩
  | .s53 => ⟨53, by omega⟩
  | .s54 => ⟨54, by omega⟩
  | .s55 => ⟨55, by omega⟩
  | .s56 => ⟨56, by omega⟩
  | .s57 => ⟨57, by omega⟩
  | .s58 => ⟨58, by omega⟩
  | .s59 => ⟨59, by omega⟩
  | .s60 => ⟨60, by omega⟩
  | .s61 => ⟨61, by omega⟩
  | .s62 => ⟨62, by omega⟩
  | .s63 => ⟨63, by omega⟩
  | .s64 => ⟨64, by omega⟩
  | .s65 => ⟨65, by omega⟩
  | .s66 => ⟨66, by omega⟩
  | .s67 => ⟨67, by omega⟩
  | .s68 => ⟨68, by omega⟩
  | .s69 => ⟨69, by omega⟩

private def uStateOfFin : Fin 70 → UState
  | ⟨0, _⟩ => .s0
  | ⟨1, _⟩ => .s1
  | ⟨2, _⟩ => .s2
  | ⟨3, _⟩ => .s3
  | ⟨4, _⟩ => .s4
  | ⟨5, _⟩ => .s5
  | ⟨6, _⟩ => .s6
  | ⟨7, _⟩ => .s7
  | ⟨8, _⟩ => .s8
  | ⟨9, _⟩ => .s9
  | ⟨10, _⟩ => .s10
  | ⟨11, _⟩ => .s11
  | ⟨12, _⟩ => .s12
  | ⟨13, _⟩ => .s13
  | ⟨14, _⟩ => .s14
  | ⟨15, _⟩ => .s15
  | ⟨16, _⟩ => .s16
  | ⟨17, _⟩ => .s17
  | ⟨18, _⟩ => .s18
  | ⟨19, _⟩ => .s19
  | ⟨20, _⟩ => .s20
  | ⟨21, _⟩ => .s21
  | ⟨22, _⟩ => .s22
  | ⟨23, _⟩ => .s23
  | ⟨24, _⟩ => .s24
  | ⟨25, _⟩ => .s25
  | ⟨26, _⟩ => .s26
  | ⟨27, _⟩ => .s27
  | ⟨28, _⟩ => .s28
  | ⟨29, _⟩ => .s29
  | ⟨30, _⟩ => .s30
  | ⟨31, _⟩ => .s31
  | ⟨32, _⟩ => .s32
  | ⟨33, _⟩ => .s33
  | ⟨34, _⟩ => .s34
  | ⟨35, _⟩ => .s35
  | ⟨36, _⟩ => .s36
  | ⟨37, _⟩ => .s37
  | ⟨38, _⟩ => .s38
  | ⟨39, _⟩ => .s39
  | ⟨40, _⟩ => .s40
  | ⟨41, _⟩ => .s41
  | ⟨42, _⟩ => .s42
  | ⟨43, _⟩ => .s43
  | ⟨44, _⟩ => .s44
  | ⟨45, _⟩ => .s45
  | ⟨46, _⟩ => .s46
  | ⟨47, _⟩ => .s47
  | ⟨48, _⟩ => .s48
  | ⟨49, _⟩ => .s49
  | ⟨50, _⟩ => .s50
  | ⟨51, _⟩ => .s51
  | ⟨52, _⟩ => .s52
  | ⟨53, _⟩ => .s53
  | ⟨54, _⟩ => .s54
  | ⟨55, _⟩ => .s55
  | ⟨56, _⟩ => .s56
  | ⟨57, _⟩ => .s57
  | ⟨58, _⟩ => .s58
  | ⟨59, _⟩ => .s59
  | ⟨60, _⟩ => .s60
  | ⟨61, _⟩ => .s61
  | ⟨62, _⟩ => .s62
  | ⟨63, _⟩ => .s63
  | ⟨64, _⟩ => .s64
  | ⟨65, _⟩ => .s65
  | ⟨66, _⟩ => .s66
  | ⟨67, _⟩ => .s67
  | ⟨68, _⟩ => .s68
  | ⟨69, _⟩ => .s69
  | ⟨_ + 70, h⟩ => absurd h (by omega)

private def uStateEquiv : Fin 70 ≃ UState where
  toFun := uStateOfFin
  invFun := uStateToFin
  left_inv := fun ⟨n, hn⟩ => by
    rcases n with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
                  _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
                  _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
                  _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
    all_goals first | rfl | omega
  right_inv := fun x => by cases x <;> rfl

private instance : Fintype UState := Fintype.ofEquiv (Fin 70) uStateEquiv

private abbrev UnivL : Type := UState ⊕ (Bool × Fin 15)

private abbrev luClean (res : Bool) (i : Fin 15) : UnivL := Sum.inr (res, i)

-- Phase 0: Unpack
private abbrev luUnpackU      : UnivL := Sum.inl .s0
private abbrev luUnpackW      : UnivL := Sum.inl .s1
private abbrev luRevU         : UnivL := Sum.inl .s2
private abbrev luRevW         : UnivL := Sum.inl .s3

-- Phase 1: Parse `u`
private abbrev luParseProg    : UnivL := Sum.inl .s4
private abbrev luParsePU0     : UnivL := Sum.inl .s5
private abbrev luParsePU1     : UnivL := Sum.inl .s6
private abbrev luParsePU2     : UnivL := Sum.inl .s7
private abbrev luParsePU3     : UnivL := Sum.inl .s8
private abbrev luRevProg      : UnivL := Sum.inl .s9
private abbrev luParseK0      : UnivL := Sum.inl .s10
private abbrev luParseK1      : UnivL := Sum.inl .s11
private abbrev luParseAcc     : UnivL := Sum.inl .s12
private abbrev luParseX       : UnivL := Sum.inl .s13
private abbrev luRevX         : UnivL := Sum.inl .s14
private abbrev luParseW       : UnivL := Sum.inl .s15

-- Phase 2: Check `|w| ≤ W` and build `initMem`
private abbrev luCheckW       : UnivL := Sum.inl .s16
private abbrev luDrainWLim    : UnivL := Sum.inl .s17
private abbrev luRestW        : UnivL := Sum.inl .s18
private abbrev luBuildEW_X    : UnivL := Sum.inl .s19
private abbrev luBuildEW_W    : UnivL := Sum.inl .s20
private abbrev luInitMem      : UnivL := Sum.inl .s21
private abbrev luInitCopyK0   : UnivL := Sum.inl .s22
private abbrev luInitRestK0   : UnivL := Sum.inl .s23
private abbrev luClearK0      : UnivL := Sum.inl .s24

-- Phase 3: Simulation loop
private abbrev luSimLoop      : UnivL := Sum.inl .s25
private abbrev luFetchSkip    : UnivL := Sum.inl .s26
private abbrev luSkipU0       : UnivL := Sum.inl .s27
private abbrev luSkipU1       : UnivL := Sum.inl .s28
private abbrev luSkipU2       : UnivL := Sum.inl .s29
private abbrev luSkipU3       : UnivL := Sum.inl .s30
private abbrev luFetchRead    : UnivL := Sum.inl .s31
private abbrev luReadU0       : UnivL := Sum.inl .s32
private abbrev luReadU1       : UnivL := Sum.inl .s33
private abbrev luReadU2       : UnivL := Sum.inl .s34
private abbrev luReadU3       : UnivL := Sum.inl .s35
private abbrev luRestProg     : UnivL := Sum.inl .s36
private abbrev luDispatch     : UnivL := Sum.inl .s37

-- Push instruction
private abbrev luPushSym      : UnivL := Sum.inl .s38
private abbrev luPushK        : UnivL := Sum.inl .s39

-- Pop/Peek instruction
private abbrev luScanMem      : UnivL := Sum.inl .s40
private abbrev luCmpK         : UnivL := Sum.inl .s41
private abbrev luSkipKRem     : UnivL := Sum.inl .s42
private abbrev luSkipS        : UnivL := Sum.inl .s43
private abbrev luRestKSkip    : UnivL := Sum.inl .s44
private abbrev luRestKMatch   : UnivL := Sum.inl .s45
private abbrev luCmpS         : UnivL := Sum.inl .s46
private abbrev luSkipSRem     : UnivL := Sum.inl .s47
private abbrev luRestMemNo    : UnivL := Sum.inl .s48
private abbrev luRestSMatch   : UnivL := Sum.inl .s49
private abbrev luDelS         : UnivL := Sum.inl .s50
private abbrev luDelK         : UnivL := Sum.inl .s51
private abbrev luRestMemYes   : UnivL := Sum.inl .s52
private abbrev luEmptyRestMem : UnivL := Sum.inl .s53
private abbrev luEmptyBranch  : UnivL := Sum.inl .s54

-- Post-instruction next-PC finish
private abbrev luFinYesW      : UnivL := Sum.inl .s55
private abbrev luFinYesSym    : UnivL := Sum.inl .s56
private abbrev luFinYesNn     : UnivL := Sum.inl .s57
private abbrev luFinYesPC     : UnivL := Sum.inl .s58

private abbrev luFinNoW       : UnivL := Sum.inl .s59
private abbrev luFinNoSym     : UnivL := Sum.inl .s60
private abbrev luFinNoTmp     : UnivL := Sum.inl .s61
private abbrev luFinNoYn      : UnivL := Sum.inl .s62
private abbrev luFinNoPC      : UnivL := Sum.inl .s63

-- Phase 4: Final `memPeek k₁ = some accSym` check
private abbrev luFinalScan    : UnivL := Sum.inl .s64
private abbrev luFinalCmpK    : UnivL := Sum.inl .s65
private abbrev luFinalSkipK   : UnivL := Sum.inl .s66
private abbrev luFinalSkipS   : UnivL := Sum.inl .s67
private abbrev luFinalRestK   : UnivL := Sum.inl .s68
private abbrev luFinalCmpS    : UnivL := Sum.inl .s69

-- Helper statements for common unary patterns
private def parseUStmt (src dst : Fin 15) (selfL nextL : UnivL) :
    TM2.Stmt UnivΓ UnivL Univσ :=
  .pop src (fun v o => (v.1, v.2.1, v.2.2.1, o))
    (.branch (fun v => v.2.2.2.isSome)
      (.branch (fun v => v.2.2.2.getD false)
        (.push dst (fun _ => true) (.goto (fun _ => selfL)))
        (.goto (fun _ => nextL)))
      (.goto (fun _ => luClean false 0)))

private def parseUCopyStmt (src buf : Fin 15) (selfL nextL : UnivL) :
    TM2.Stmt UnivΓ UnivL Univσ :=
  .pop src (fun v o => (v.1, v.2.1, v.2.2.1, o))
    (.branch (fun v => v.2.2.2.isSome)
      (.push buf (fun v => v.2.2.2.getD false)
        (.branch (fun v => v.2.2.2.getD false)
          (.goto (fun _ => selfL))
          (.goto (fun _ => nextL))))
      (.goto (fun _ => luClean false 0)))

private def skipUCopyStmt (src buf : Fin 15) (selfL nextL : UnivL) :
    TM2.Stmt UnivΓ UnivL Univσ :=
  .pop src (fun v o => (v.1, v.2.1, v.2.2.1, o))
    (.push buf (fun v => v.2.2.2.getD false)
      (.branch (fun v => v.2.2.2.getD false)
        (.goto (fun _ => selfL))
        (.goto (fun _ => nextL))))

private def readUCopyStmt (src buf dst : Fin 15) (selfL nextL : UnivL) :
    TM2.Stmt UnivΓ UnivL Univσ :=
  .pop src (fun v o => (v.1, v.2.1, v.2.2.1, o))
    (.push buf (fun v => v.2.2.2.getD false)
      (.branch (fun v => v.2.2.2.getD false)
        (.push dst (fun _ => true) (.goto (fun _ => selfL)))
        (.goto (fun _ => nextL))))

private def moveStkStmt (src dst : Fin 15) (selfL nextL : UnivL) :
    TM2.Stmt UnivΓ UnivL Univσ :=
  .pop src (fun v o => (v.1, v.2.1, v.2.2.1, o))
    (.branch (fun v => v.2.2.2.isSome)
      (.push dst (fun v => v.2.2.2.getD false) (.goto (fun _ => selfL)))
      (.goto (fun _ => nextL)))

private def drainStkStmt (src : Fin 15) (selfL nextL : UnivL) :
    TM2.Stmt UnivΓ UnivL Univσ :=
  .pop src (fun v o => (v.1, v.2.1, v.2.2.1, o))
    (.branch (fun v => v.2.2.2.isSome)
      (.goto (fun _ => selfL))
      (.goto (fun _ => nextL)))

private def skipUDropStmt (src : Fin 15) (selfL nextL : UnivL) :
    TM2.Stmt UnivΓ UnivL Univσ :=
  .pop src (fun v o => (v.1, v.2.1, v.2.2.1, o))
    (.branch (fun v => v.2.2.2.getD false)
      (.goto (fun _ => selfL))
      (.goto (fun _ => nextL)))

/-- Transition table of `univTM`, kept separate so `simp` never unfolds all 70 branches at once. -/
private def univM : UnivL → TM2.Stmt UnivΓ UnivL Univσ
    -- Phase 0: Unpack `bitEncode (u, w)`
  | Sum.inl .s0 => -- luUnpackU: pop 1st bit of `delimit (bitEncode u)`; if true, pop 5 more, push 4th to (5 : Fin 15)
      .pop (0 : Fin 15) (fun v o => (v.1, v.2.1, v.2.2.1, o))
        (.branch (fun v => v.2.2.2.getD false)
          (.pop (0 : Fin 15) (fun v _ => v)
            (.pop (0 : Fin 15) (fun v _ => v)
              (.pop (0 : Fin 15) (fun v o => (v.1, v.2.1, v.2.2.1, o))
                (.pop (0 : Fin 15) (fun v _ => v)
                  (.pop (0 : Fin 15) (fun v _ => v)
                    (.push (5 : Fin 15) (fun v => v.2.2.2.getD false)
                      (.goto (fun _ => luUnpackU))))))))
          (.goto (fun _ => luUnpackW)))
  | Sum.inl .s1 => -- luUnpackW: pop [true, b, false] from (0 : Fin 15), push b to (7 : Fin 15)
      .pop (0 : Fin 15) (fun v o => (v.1, v.2.1, v.2.2.1, o))
        (.branch (fun v => v.2.2.2.isSome)
          (.pop (0 : Fin 15) (fun v o => (v.1, v.2.1, v.2.2.1, o))
            (.pop (0 : Fin 15) (fun v _ => v)
              (.push (7 : Fin 15) (fun v => v.2.2.2.getD false)
                (.goto (fun _ => luUnpackW)))))
          (.goto (fun _ => luRevU)))
  | Sum.inl .s2 => moveStkStmt (5 : Fin 15) (2 : Fin 15) luRevU luRevW
  | Sum.inl .s3 => moveStkStmt (7 : Fin 15) (3 : Fin 15) luRevW luParseProg

    -- Phase 1: Parse `parseInstance u`
  | Sum.inl .s4 => -- luParseProg: pop leading bit; false -> luRevProg; true -> pop 3 flags, parse 4 unary nums
      .pop (2 : Fin 15) (fun v o => (v.1, v.2.1, v.2.2.1, o))
        (.branch (fun v => v.2.2.2.isSome)
          (.push (5 : Fin 15) (fun v => v.2.2.2.getD false)
            (.branch (fun v => v.2.2.2.getD false)
              (.pop (2 : Fin 15) (fun v o => (v.1, v.2.1, v.2.2.1, o))
                (.branch (fun v => v.2.2.2.isSome)
                  (.push (5 : Fin 15) (fun v => v.2.2.2.getD false)
                    (.pop (2 : Fin 15) (fun v o => (v.1, v.2.1, v.2.2.1, o))
                      (.branch (fun v => v.2.2.2.isSome)
                        (.push (5 : Fin 15) (fun v => v.2.2.2.getD false)
                          (.pop (2 : Fin 15) (fun v o => (v.1, v.2.1, v.2.2.1, o))
                            (.branch (fun v => v.2.2.2.isSome)
                              (.push (5 : Fin 15) (fun v => v.2.2.2.getD false)
                                (.goto (fun _ => luParsePU0)))
                              (.goto (fun _ => luClean false 0)))))
                        (.goto (fun _ => luClean false 0)))))
                  (.goto (fun _ => luClean false 0))))
              (.goto (fun _ => luRevProg))))
          (.goto (fun _ => luClean false 0)))
  | Sum.inl .s5 => parseUCopyStmt (2 : Fin 15) (5 : Fin 15) luParsePU0 luParsePU1
  | Sum.inl .s6 => parseUCopyStmt (2 : Fin 15) (5 : Fin 15) luParsePU1 luParsePU2
  | Sum.inl .s7 => parseUCopyStmt (2 : Fin 15) (5 : Fin 15) luParsePU2 luParsePU3
  | Sum.inl .s8 => parseUCopyStmt (2 : Fin 15) (5 : Fin 15) luParsePU3 luParseProg
  | Sum.inl .s9 => moveStkStmt (5 : Fin 15) (4 : Fin 15) luRevProg luParseK0
  | Sum.inl .s10 => parseUStmt (2 : Fin 15) (8 : Fin 15) luParseK0 luParseK1
  | Sum.inl .s11 => parseUStmt (2 : Fin 15) (9 : Fin 15) luParseK1 luParseAcc
  | Sum.inl .s12 => parseUStmt (2 : Fin 15) (10 : Fin 15) luParseAcc luParseX
  | Sum.inl .s13 => -- luParseX: undelimit (2 : Fin 15) -> (11 : Fin 15) (reversed)
      .pop (2 : Fin 15) (fun v o => (v.1, v.2.1, v.2.2.1, o))
        (.branch (fun v => v.2.2.2.isSome)
          (.branch (fun v => v.2.2.2.getD false)
            (.pop (2 : Fin 15) (fun v o => (v.1, v.2.1, v.2.2.1, o))
              (.branch (fun v => v.2.2.2.isSome)
                (.push (11 : Fin 15) (fun v => v.2.2.2.getD false) (.goto (fun _ => luParseX)))
                (.goto (fun _ => luClean false 0))))
            (.goto (fun _ => luRevX)))
          (.goto (fun _ => luClean false 0)))
  | Sum.inl .s14 => moveStkStmt (11 : Fin 15) (12 : Fin 15) luRevX luParseW
  | Sum.inl .s15 => parseUStmt (2 : Fin 15) (11 : Fin 15) luParseW luCheckW

    -- Phase 2: Check `w.length ≤ W` and build `initFlatMem`
  | Sum.inl .s16 => -- luCheckW: compare (3 : Fin 15) against (11 : Fin 15) (W), saving (3 : Fin 15) in (7 : Fin 15)
      .pop (3 : Fin 15) (fun v o => (v.1, v.2.1, v.2.2.1, o))
        (.branch (fun v => v.2.2.2.isSome)
          (.push (7 : Fin 15) (fun v => v.2.2.2.getD false)
            (.pop (11 : Fin 15) (fun v o => (v.1, v.2.1, v.2.2.1, o))
              (.branch (fun v => v.2.2.2.isSome)
                (.goto (fun _ => luCheckW))
                (.goto (fun _ => luClean false 0)))))
          (.goto (fun _ => luDrainWLim)))
  | Sum.inl .s17 => drainStkStmt (11 : Fin 15) luDrainWLim luRestW
  | Sum.inl .s18 => moveStkStmt (7 : Fin 15) (3 : Fin 15) luRestW luBuildEW_X
  | Sum.inl .s19 => -- luBuildEW_X: encode delimit(bitEncode x) reversed into (7 : Fin 15)
      .pop (12 : Fin 15) (fun v o => (v.1, v.2.1, v.2.2.1, o))
        (.branch (fun v => v.2.2.2.isSome)
          (.push (7 : Fin 15) (fun _ => true)
            (.push (7 : Fin 15) (fun _ => true)
              (.push (7 : Fin 15) (fun _ => true)
                (.push (7 : Fin 15) (fun v => v.2.2.2.getD false)
                  (.push (7 : Fin 15) (fun _ => true)
                    (.push (7 : Fin 15) (fun _ => false)
                      (.goto (fun _ => luBuildEW_X))))))))
          (.push (7 : Fin 15) (fun _ => false) (.goto (fun _ => luBuildEW_W))))
  | Sum.inl .s20 => -- luBuildEW_W: encode bitEncode w reversed into (7 : Fin 15)
      .pop (3 : Fin 15) (fun v o => (v.1, v.2.1, v.2.2.1, o))
        (.branch (fun v => v.2.2.2.isSome)
          (.push (7 : Fin 15) (fun _ => true)
            (.push (7 : Fin 15) (fun v => v.2.2.2.getD false)
              (.push (7 : Fin 15) (fun _ => false)
                (.goto (fun _ => luBuildEW_W)))))
          (.goto (fun _ => luInitMem)))
  | Sum.inl .s21 => -- luInitMem: pop bit b from (7 : Fin 15), prepend encU k₀ ++ encU (if b then 2 else 1) to (6 : Fin 15)
      .pop (7 : Fin 15) (fun v o => (v.1, v.2.1, v.2.2.1, o))
        (.branch (fun v => v.2.2.2.isSome)
          (.push (6 : Fin 15) (fun _ => false)
            (.push (6 : Fin 15) (fun _ => true)
              (.branch (fun v => v.2.2.2.getD false)
                (.push (6 : Fin 15) (fun _ => true)
                  (.push (6 : Fin 15) (fun _ => false) (.goto (fun _ => luInitCopyK0))))
                (.push (6 : Fin 15) (fun _ => false) (.goto (fun _ => luInitCopyK0))))))
          (.goto (fun _ => luClearK0)))
  | Sum.inl .s22 => -- luInitCopyK0: copy (8 : Fin 15) (k₀) to (6 : Fin 15) and save in (14 : Fin 15)
      .pop (8 : Fin 15) (fun v o => (v.1, v.2.1, v.2.2.1, o))
        (.branch (fun v => v.2.2.2.isSome)
          (.push (6 : Fin 15) (fun _ => true)
            (.push (14 : Fin 15) (fun _ => true) (.goto (fun _ => luInitCopyK0))))
          (.goto (fun _ => luInitRestK0)))
  | Sum.inl .s23 => moveStkStmt (14 : Fin 15) (8 : Fin 15) luInitRestK0 luInitMem
  | Sum.inl .s24 => drainStkStmt (8 : Fin 15) luClearK0 luSimLoop

    -- Phase 3: Main simulation loop
  | Sum.inl .s25 => -- luSimLoop: decrement (2 : Fin 15) (T); if empty -> timed out -> false
      .pop (2 : Fin 15) (fun v o => (v.1, v.2.1, v.2.2.1, o))
        (.branch (fun v => v.2.2.2.isSome)
          (.goto (fun _ => luFetchSkip))
          (.goto (fun _ => luClean false 0)))
  | Sum.inl .s26 => -- luFetchSkip: while (8 : Fin 15) nonempty, skip 1 instr from (4 : Fin 15) to (5 : Fin 15)
      .pop (8 : Fin 15) (fun v o => (v.1, v.2.1, v.2.2.1, o))
        (.branch (fun v => v.2.2.2.isSome)
          (.pop (4 : Fin 15) (fun v o => (v.1, v.2.1, v.2.2.1, o))
            (.push (5 : Fin 15) (fun v => v.2.2.2.getD false)
              (.branch (fun v => v.2.2.2.getD false)
                (.pop (4 : Fin 15) (fun v o => (v.1, v.2.1, v.2.2.1, o))
                  (.push (5 : Fin 15) (fun v => v.2.2.2.getD false)
                    (.pop (4 : Fin 15) (fun v o => (v.1, v.2.1, v.2.2.1, o))
                      (.push (5 : Fin 15) (fun v => v.2.2.2.getD false)
                        (.pop (4 : Fin 15) (fun v o => (v.1, v.2.1, v.2.2.1, o))
                          (.push (5 : Fin 15) (fun v => v.2.2.2.getD false)
                            (.goto (fun _ => luSkipU0))))))))
                (.goto (fun _ => luFinalScan)))))
          (.goto (fun _ => luFetchRead)))
  | Sum.inl .s27 => skipUCopyStmt (4 : Fin 15) (5 : Fin 15) luSkipU0 luSkipU1
  | Sum.inl .s28 => skipUCopyStmt (4 : Fin 15) (5 : Fin 15) luSkipU1 luSkipU2
  | Sum.inl .s29 => skipUCopyStmt (4 : Fin 15) (5 : Fin 15) luSkipU2 luSkipU3
  | Sum.inl .s30 => skipUCopyStmt (4 : Fin 15) (5 : Fin 15) luSkipU3 luFetchSkip
  | Sum.inl .s31 => -- luFetchRead: read current instr from (4 : Fin 15) (copying to (5 : Fin 15))
      .pop (4 : Fin 15) (fun v o => (v.1, v.2.1, v.2.2.1, o))
        (.push (5 : Fin 15) (fun v => v.2.2.2.getD false)
          (.branch (fun v => v.2.2.2.getD false)
            (.pop (4 : Fin 15) (fun v o => (o.getD false, v.2.1, v.2.2.1, o))
              (.push (5 : Fin 15) (fun v => v.1)
                (.pop (4 : Fin 15) (fun v o => (v.1, o.getD false, v.2.2.1, o))
                  (.push (5 : Fin 15) (fun v => v.2.1)
                    (.pop (4 : Fin 15) (fun v o => (v.1, v.2.1, o.getD false, o))
                      (.push (5 : Fin 15) (fun v => v.2.2.1)
                        (.goto (fun _ => luReadU0))))))))
            (.goto (fun _ => luFinalScan))))
  | Sum.inl .s32 => readUCopyStmt (4 : Fin 15) (5 : Fin 15) (3 : Fin 15) luReadU0 luReadU1
  | Sum.inl .s33 => readUCopyStmt (4 : Fin 15) (5 : Fin 15) (11 : Fin 15) luReadU1 luReadU2
  | Sum.inl .s34 => readUCopyStmt (4 : Fin 15) (5 : Fin 15) (12 : Fin 15) luReadU2 luReadU3
  | Sum.inl .s35 => readUCopyStmt (4 : Fin 15) (5 : Fin 15) (13 : Fin 15) luReadU3 luRestProg
  | Sum.inl .s36 => moveStkStmt (5 : Fin 15) (4 : Fin 15) luRestProg luDispatch
  | Sum.inl .s37 => -- luDispatch on (ih, ip, ik)
      .branch (fun v => v.1)
        (.goto (fun _ => luFinalScan))
        (.branch (fun v => v.2.1)
          (.push (6 : Fin 15) (fun _ => false) (.goto (fun _ => luPushSym)))
          (.goto (fun _ => luScanMem)))

    -- Push (k, sym) onto (6 : Fin 15)
  | Sum.inl .s38 => -- luPushSym: move (11 : Fin 15) to (6 : Fin 15), then push false, goto luPushK
      .pop (11 : Fin 15) (fun v o => (v.1, v.2.1, v.2.2.1, o))
        (.branch (fun v => v.2.2.2.isSome)
          (.push (6 : Fin 15) (fun _ => true) (.goto (fun _ => luPushSym)))
          (.push (6 : Fin 15) (fun _ => false) (.goto (fun _ => luPushK))))
  | Sum.inl .s39 => moveStkStmt (3 : Fin 15) (6 : Fin 15) luPushK luFinYesW

    -- Pop/Peek scan on (6 : Fin 15)
  | Sum.inl .s40 => -- luScanMem: check if (6 : Fin 15) is empty
      .peek (6 : Fin 15) (fun v o => (v.1, v.2.1, v.2.2.1, o))
        (.branch (fun v => v.2.2.2.isSome)
          (.goto (fun _ => luCmpK))
          (.goto (fun _ => luEmptyRestMem)))
  | Sum.inl .s41 => -- luCmpK: compare encU k' on (6 : Fin 15) against (3 : Fin 15) (saving (3 : Fin 15) -> (14 : Fin 15), (6 : Fin 15) -> (7 : Fin 15))
      .pop (6 : Fin 15) (fun v o => (v.1, v.2.1, v.2.2.1, o))
        (.push (7 : Fin 15) (fun v => v.2.2.2.getD false)
          (.branch (fun v => v.2.2.2.getD false)
            (.pop (3 : Fin 15) (fun v o => (v.1, v.2.1, v.2.2.1, o))
              (.branch (fun v => v.2.2.2.isSome)
                (.push (14 : Fin 15) (fun _ => true) (.goto (fun _ => luCmpK)))
                (.goto (fun _ => luSkipKRem))))
            (.pop (3 : Fin 15) (fun v o => (v.1, v.2.1, v.2.2.1, o))
              (.branch (fun v => v.2.2.2.isSome)
                (.push (14 : Fin 15) (fun _ => true) (.goto (fun _ => luSkipS)))
                (.goto (fun _ => luRestKMatch))))))
  | Sum.inl .s42 => skipUCopyStmt (6 : Fin 15) (7 : Fin 15) luSkipKRem luSkipS
  | Sum.inl .s43 => skipUCopyStmt (6 : Fin 15) (7 : Fin 15) luSkipS luRestKSkip
  | Sum.inl .s44 => moveStkStmt (14 : Fin 15) (3 : Fin 15) luRestKSkip luScanMem
  | Sum.inl .s45 => moveStkStmt (14 : Fin 15) (3 : Fin 15) luRestKMatch luCmpS
  | Sum.inl .s46 => -- luCmpS: compare encU s' on (6 : Fin 15) against (11 : Fin 15) (saving (11 : Fin 15) -> (14 : Fin 15), (6 : Fin 15) -> (7 : Fin 15))
      .pop (6 : Fin 15) (fun v o => (v.1, v.2.1, v.2.2.1, o))
        (.push (7 : Fin 15) (fun v => v.2.2.2.getD false)
          (.branch (fun v => v.2.2.2.getD false)
            (.pop (11 : Fin 15) (fun v o => (v.1, v.2.1, v.2.2.1, o))
              (.branch (fun v => v.2.2.2.isSome)
                (.push (14 : Fin 15) (fun _ => true) (.goto (fun _ => luCmpS)))
                (.goto (fun _ => luSkipSRem))))
            (.pop (11 : Fin 15) (fun v o => (v.1, v.2.1, v.2.2.1, o))
              (.branch (fun v => v.2.2.2.isSome)
                (.goto (fun _ => luRestMemNo))
                (.goto (fun _ => luRestSMatch))))))
  | Sum.inl .s47 => skipUCopyStmt (6 : Fin 15) (7 : Fin 15) luSkipSRem luRestMemNo
  | Sum.inl .s48 => moveStkStmt (7 : Fin 15) (6 : Fin 15) luRestMemNo luFinNoW
  | Sum.inl .s49 => -- luRestSMatch: restore (14 : Fin 15) -> (11 : Fin 15), then if ik -> luRestMemYes else pop 1 & luDelS
      .pop (14 : Fin 15) (fun v o => (v.1, v.2.1, v.2.2.1, o))
        (.branch (fun v => v.2.2.2.isSome)
          (.push (11 : Fin 15) (fun _ => true) (.goto (fun _ => luRestSMatch)))
          (.branch (fun v => v.2.2.1)
            (.goto (fun _ => luRestMemYes))
            (.pop (7 : Fin 15) (fun v _ => v) (.goto (fun _ => luDelS)))))
  | Sum.inl .s50 => -- luDelS: pop (11 : Fin 15).length bits from (7 : Fin 15), then pop 1 (false of k), goto luDelK
      .pop (11 : Fin 15) (fun v o => (v.1, v.2.1, v.2.2.1, o))
        (.branch (fun v => v.2.2.2.isSome)
          (.pop (7 : Fin 15) (fun v _ => v) (.goto (fun _ => luDelS)))
          (.pop (7 : Fin 15) (fun v _ => v) (.goto (fun _ => luDelK))))
  | Sum.inl .s51 => -- luDelK: pop (3 : Fin 15).length bits from (7 : Fin 15), goto luRestMemYes
      .pop (3 : Fin 15) (fun v o => (v.1, v.2.1, v.2.2.1, o))
        (.branch (fun v => v.2.2.2.isSome)
          (.pop (7 : Fin 15) (fun v _ => v) (.goto (fun _ => luDelK)))
          (.goto (fun _ => luRestMemYes)))
  | Sum.inl .s52 => moveStkStmt (7 : Fin 15) (6 : Fin 15) luRestMemYes luFinYesW
  | Sum.inl .s53 => moveStkStmt (7 : Fin 15) (6 : Fin 15) luEmptyRestMem luEmptyBranch
  | Sum.inl .s54 => -- luEmptyBranch: if (11 : Fin 15) empty (sym == 0) -> luFinYesW else luFinNoW
      .peek (11 : Fin 15) (fun v o => (v.1, v.2.1, v.2.2.1, o))
        (.branch (fun v => v.2.2.2.isSome)
          (.goto (fun _ => luFinNoW))
          (.goto (fun _ => luFinYesW)))

    -- Finish step: jump to yesNext
  | Sum.inl .s55 => drainStkStmt (3 : Fin 15) luFinYesW luFinYesSym
  | Sum.inl .s56 => drainStkStmt (11 : Fin 15) luFinYesSym luFinYesNn
  | Sum.inl .s57 => drainStkStmt (13 : Fin 15) luFinYesNn luFinYesPC
  | Sum.inl .s58 => moveStkStmt (12 : Fin 15) (8 : Fin 15) luFinYesPC luSimLoop

    -- Finish step: jump to noNext
  | Sum.inl .s59 => drainStkStmt (3 : Fin 15) luFinNoW luFinNoSym
  | Sum.inl .s60 => drainStkStmt (11 : Fin 15) luFinNoSym luFinNoTmp
  | Sum.inl .s61 => drainStkStmt (14 : Fin 15) luFinNoTmp luFinNoYn
  | Sum.inl .s62 => drainStkStmt (12 : Fin 15) luFinNoYn luFinNoPC
  | Sum.inl .s63 => moveStkStmt (13 : Fin 15) (8 : Fin 15) luFinNoPC luSimLoop

    -- Phase 4: Final check `memPeek k₁ = some accSym`
  | Sum.inl .s64 => -- luFinalScan
      .peek (6 : Fin 15) (fun v o => (v.1, v.2.1, v.2.2.1, o))
        (.branch (fun v => v.2.2.2.isSome)
          (.goto (fun _ => luFinalCmpK))
          (.goto (fun _ => luClean false 0)))
  | Sum.inl .s65 => -- luFinalCmpK: compare encU k' on (6 : Fin 15) against (9 : Fin 15) (saving (9 : Fin 15) -> (14 : Fin 15))
      .pop (6 : Fin 15) (fun v o => (v.1, v.2.1, v.2.2.1, o))
        (.branch (fun v => v.2.2.2.getD false)
          (.pop (9 : Fin 15) (fun v o => (v.1, v.2.1, v.2.2.1, o))
            (.branch (fun v => v.2.2.2.isSome)
              (.push (14 : Fin 15) (fun _ => true) (.goto (fun _ => luFinalCmpK)))
              (.goto (fun _ => luFinalSkipK))))
          (.pop (9 : Fin 15) (fun v o => (v.1, v.2.1, v.2.2.1, o))
            (.branch (fun v => v.2.2.2.isSome)
              (.push (14 : Fin 15) (fun _ => true) (.goto (fun _ => luFinalSkipS)))
              (.goto (fun _ => luFinalCmpS)))))
  | Sum.inl .s66 => skipUDropStmt (6 : Fin 15) luFinalSkipK luFinalSkipS
  | Sum.inl .s67 => skipUDropStmt (6 : Fin 15) luFinalSkipS luFinalRestK
  | Sum.inl .s68 => moveStkStmt (14 : Fin 15) (9 : Fin 15) luFinalRestK luFinalScan
  | Sum.inl .s69 => -- luFinalCmpS: compare encU s' on (6 : Fin 15) against (10 : Fin 15)
      .pop (6 : Fin 15) (fun v o => (v.1, v.2.1, v.2.2.1, o))
        (.branch (fun v => v.2.2.2.getD false)
          (.pop (10 : Fin 15) (fun v o => (v.1, v.2.1, v.2.2.1, o))
            (.branch (fun v => v.2.2.2.isSome)
              (.goto (fun _ => luFinalCmpS))
              (.goto (fun _ => luClean false 0))))
          (.pop (10 : Fin 15) (fun v o => (v.1, v.2.1, v.2.2.1, o))
            (.branch (fun v => v.2.2.2.isSome)
              (.goto (fun _ => luClean false 0))
              (.goto (fun _ => luClean true 0)))))
  | Sum.inr (res, idx) =>
    if _h : idx = (1 : Fin 15) then
      .goto (fun _ => luClean res ⟨2, by omega⟩)
    else
      .pop idx (fun v o => (v.1, v.2.1, v.2.2.1, o))
        (.branch (fun v => v.2.2.2.isSome)
          (.goto (fun _ => luClean res idx))
          (if hlt : idx.val + 1 < 15 then
            .goto (fun _ => luClean res ⟨idx.val + 1, hlt⟩)
          else
            .load (fun _ => initUσ)
              (.push (1 : Fin 15) (fun _ => res) .halt)))

/-- The Universal polytime `FinTM2` computing `evalUniversal : List Bool × List Bool → Bool`. -/
abbrev univTM : FinTM2 where
  K := Fin 15
  kDecidableEq := inferInstance
  kFin := inferInstance
  k₀ := (0 : Fin 15)
  k₁ := (1 : Fin 15)
  Γ := UnivΓ
  Λ := UnivL
  ΛFin := inferInstance
  main := luUnpackU
  σ := Univσ
  σFin := inferInstance
  initialState := initUσ
  Γk₀Fin := inferInstance
  m := univM

private lemma univTM_step_eq (l : UnivL) (v : Univσ) (S : UStk) :
    univTM.step ⟨some l, v, S⟩ = some (TM2.stepAux (univM l) v S) := rfl



/- Generic `EvalsToInTime` combinators for `univTM` -/

private lemma ucfg_eq {l₁ l₂ : Option UnivL} {v₁ v₂ : Univσ} {s₁ s₂ : UStk}
    (hl : l₁ = l₂) (hv : v₁ = v₂) (hs : ∀ k : Fin 15, s₁ k = s₂ k) :
    (⟨l₁, v₁, s₁⟩ : univTM.Cfg) = ⟨l₂, v₂, s₂⟩ := by
  subst hl; subst hv; congr; funext k; exact hs k

private def uStep {c c₁ : univTM.Cfg} {out : Option univTM.Cfg} {t : ℕ}
    (hstep : univTM.step c = some c₁) (hrest : EvalsToInTime univTM.step c₁ out t) :
    EvalsToInTime univTM.step c out (t + 1) :=
  ⟨⟨hrest.steps + 1, by
      rw [Function.iterate_succ_apply]
      change (flip bind univTM.step)^[hrest.steps] (univTM.step c) = out
      rw [hstep]
      exact hrest.evals_in_steps⟩,
   Nat.add_le_add_right hrest.steps_le_m 1⟩

private def uTrans {a b c : univTM.Cfg} {t₁ t₂ : ℕ}
    (h1 : EvalsToInTime univTM.step a (some b) t₁)
    (h2 : EvalsToInTime univTM.step b (some c) t₂) :
    EvalsToInTime univTM.step a (some c) (t₁ + t₂) := by
  have h := EvalsToInTime.trans univTM.step t₁ t₂ a b (some c) h1 h2
  rwa [Nat.add_comm] at h

private def uMono {a : univTM.Cfg} {b : Option univTM.Cfg} {t₁ t₂ : ℕ}
    (h : EvalsToInTime univTM.step a b t₁) (hle : t₁ ≤ t₂) :
    EvalsToInTime univTM.step a b t₂ :=
  ⟨h.toEvalsTo, le_trans h.steps_le_m hle⟩

private def uCast {a : univTM.Cfg} {b₁ b₂ : Option univTM.Cfg} {t₁ t₂ : ℕ}
    (h : EvalsToInTime univTM.step a b₁ t₁) (hb : b₁ = b₂) (ht : t₁ = t₂) :
    EvalsToInTime univTM.step a b₂ t₂ := by
  subst hb; subst ht; exact h

private def uCastStart {a₁ a₂ : univTM.Cfg} {b : Option univTM.Cfg} {t : ℕ}
    (h : EvalsToInTime univTM.step a₁ b t) (ha : a₁ = a₂) :
    EvalsToInTime univTM.step a₂ b t := by
  subst ha; exact h

/- Reusable generic loop runners (moveStk, drainStk, skipUCopy, skipUDrop, readUCopy, parseU, parseUCopy) -/

private def run_moveStk {src dst : Fin 15} (hne : src ≠ dst) {selfL nextL : UnivL}
    (hm : univM selfL = moveStkStmt src dst selfL nextL) :
    ∀ (xs : List Bool) (S : UStk) (v : Univσ),
      S src = xs →
      EvalsToInTime univTM.step ⟨some selfL, v, S⟩
        (some ⟨some nextL, (v.1, v.2.1, v.2.2.1, none),
          Function.update (Function.update S src []) dst (xs.reverse ++ S dst)⟩)
        (xs.length + 1) := by
  intro xs
  induction xs with
  | nil =>
    intro S v hsrc
    refine uStep ?_ (EvalsToInTime.refl _ _)
    rw [univTM_step_eq, hm]
    simp only [moveStkStmt, TM2.stepAux, hsrc, List.head?_nil, Option.isSome_none,
      cond_false, List.tail_nil]
    apply congrArg some; apply ucfg_eq rfl rfl
    intro k
    by_cases h1 : k = dst
    · subst h1; simp [hne.symm]
    · by_cases h2 : k = src
      · subst h2; simp [h1]
      · simp [h1, h2]
  | cons b tl ih =>
    intro S v hsrc
    let S1 := Function.update (Function.update S src tl) dst (b :: S dst)
    have hstep : univTM.step ⟨some selfL, v, S⟩ =
        some ⟨some selfL, (v.1, v.2.1, v.2.2.1, some b), S1⟩ := by
      rw [univTM_step_eq, hm]
      simp only [moveStkStmt, TM2.stepAux, hsrc, List.head?_cons, Option.isSome_some,
        cond_true, Option.getD_some, List.tail_cons]
      apply congrArg some; apply ucfg_eq rfl rfl
      intro k
      by_cases h1 : k = dst
      · subst h1; simp [S1, hne.symm]
      · simp [S1, h1]
    have hS1_src : S1 src = tl := by simp [S1, hne]
    have hrest := ih S1 (v.1, v.2.1, v.2.2.1, some b) hS1_src
    have hfull := uStep hstep hrest
    refine uCast hfull ?_ rfl
    apply congrArg some; apply ucfg_eq rfl rfl
    intro k
    by_cases h1 : k = dst
    · subst h1; simp [S1, List.reverse_cons, List.append_assoc]
    · by_cases h2 : k = src
      · subst h2; simp [S1, h1]
      · simp [S1, h1, h2]

private def run_drainStk {src : Fin 15} {selfL nextL : UnivL}
    (hm : univM selfL = drainStkStmt src selfL nextL) :
    ∀ (xs : List Bool) (S : UStk) (v : Univσ),
      S src = xs →
      EvalsToInTime univTM.step ⟨some selfL, v, S⟩
        (some ⟨some nextL, (v.1, v.2.1, v.2.2.1, none), Function.update S src []⟩)
        (xs.length + 1) := by
  intro xs
  induction xs with
  | nil =>
    intro S v hsrc
    refine uStep ?_ (EvalsToInTime.refl _ _)
    rw [univTM_step_eq, hm]
    simp only [drainStkStmt, TM2.stepAux, hsrc, List.head?_nil, Option.isSome_none,
      cond_false, List.tail_nil]
    rfl
  | cons b tl ih =>
    intro S v hsrc
    have hstep : univTM.step ⟨some selfL, v, S⟩ =
        some ⟨some selfL, (v.1, v.2.1, v.2.2.1, some b), Function.update S src tl⟩ := by
      rw [univTM_step_eq, hm]
      simp only [drainStkStmt, TM2.stepAux, hsrc, List.head?_cons, Option.isSome_some,
        cond_true, List.tail_cons]
      rfl
    have hrest := ih (Function.update S src tl) (v.1, v.2.1, v.2.2.1, some b) (Function.update_self _ _ _)
    refine uCast (uStep hstep hrest) ?_ rfl
    apply congrArg some; apply ucfg_eq rfl rfl
    intro k; by_cases hk : k = src <;> simp [hk]

/- Section: Universal cleanup `univTM_clean` -/

private def univTM_cleanFrom (res : Bool) :
    ∀ (rem : ℕ) (idx : Fin 15), rem = 15 - idx.val → ∀ (S : UStk),
      S (1 : Fin 15) = [] → (∀ j : Fin 15, j.val < idx.val → S j = []) → ∀ (v : Univσ),
      EvalsToInTime univTM.step ⟨some (luClean res idx), v, S⟩
        (some (haltList univTM [res]))
        ((∑ j : Fin 15, if idx.val ≤ j.val then (S j).length else 0) + (15 - idx.val)) := by
  intro rem
  induction rem with
  | zero => intro idx hrem; omega
  | succ r ih =>
    intro idx hrem S hOut hPrev v
    by_cases hout : idx = (1 : Fin 15)
    · subst hout
      have hstep : univTM.step ⟨some (luClean res (1 : Fin 15)), v, S⟩ =
          some ⟨some (luClean res ⟨2, by omega⟩), v, S⟩ := by
        rw [univTM_step_eq]
        simp only [univM, ↓reduceDIte, TM2.stepAux]
        rfl
      have hPrev2 : ∀ j : Fin 15, j.val < 2 → S j = [] := by
        intro j hj
        by_cases hj1 : j = (1 : Fin 15)
        · subst hj1; exact hOut
        · exact hPrev j (by have : j.val ≠ 1 := fun h => hj1 (Fin.ext h); omega)
      have hrest := ih ⟨2, by omega⟩ (by dsimp at hrem ⊢; omega) S hOut hPrev2 v
      refine uCast (uStep hstep hrest) rfl ?_
      have hsum : (∑ j : Fin 15, if (2 : ℕ) ≤ j.val then (S j).length else 0) =
          (∑ j : Fin 15, if (1 : ℕ) ≤ j.val then (S j).length else 0) := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj1 : j.val = 1
        · have : j = (1 : Fin 15) := Fin.ext hj1
          subst this; simp [hOut]
        · by_cases hj2 : 2 ≤ j.val
          · have : 1 ≤ j.val := by omega
            simp [hj2, this]
          · have : ¬(1 ≤ j.val) := by omega
            simp [hj2, this]
      dsimp at hrem ⊢; omega
    · have hdrain : ∀ (xs : List Bool) (S' : UStk) (v' : Univσ),
          S' idx = xs →
          (∀ j : Fin 15, j ≠ idx → S' j = S j) →
          EvalsToInTime univTM.step ⟨some (luClean res idx), v', S'⟩
            (some (haltList univTM [res]))
            (xs.length + (∑ j : Fin 15, if idx.val + 1 ≤ j.val then (S j).length else 0) + (15 - idx.val)) := by
        intro xs
        induction xs with
        | nil =>
          intro S' v' hS'idx hS'oth
          by_cases hlt : idx.val + 1 < 15
          · have hstep : univTM.step ⟨some (luClean res idx), v', S'⟩ =
                some ⟨some (luClean res ⟨idx.val + 1, hlt⟩), (v'.1, v'.2.1, v'.2.2.1, none),
                  Function.update S idx []⟩ := by
              rw [univTM_step_eq]
              simp only [univM, hout, ↓reduceDIte, hlt, TM2.stepAux, hS'idx, List.head?_nil,
                Option.isSome_none, cond_false, List.tail_nil]
              apply congrArg some; apply ucfg_eq rfl rfl
              intro k; by_cases hk : k = idx
              · subst hk; simp
              · simp [hk, hS'oth k hk]
            have hOut' : (Function.update S idx []) (1 : Fin 15) = [] := by
              rw [Function.update_of_ne (Ne.symm hout)]; exact hOut
            have hPrev' : ∀ j : Fin 15, j.val < idx.val + 1 → (Function.update S idx []) j = [] := by
              intro j hj
              by_cases hji : j = idx
              · subst hji; simp
              · rw [Function.update_of_ne hji]
                exact hPrev j (by have : j.val ≠ idx.val := fun h => hji (Fin.ext h); omega)
            have hrest := ih ⟨idx.val + 1, hlt⟩ (by dsimp; omega) (Function.update S idx []) hOut' hPrev'
              (v'.1, v'.2.1, v'.2.2.1, none)
            refine uCast (uStep hstep hrest) rfl ?_
            have hsum : (∑ j : Fin 15, if idx.val + 1 ≤ j.val then (Function.update S idx [] j).length else 0) =
                (∑ j : Fin 15, if idx.val + 1 ≤ j.val then (S j).length else 0) := by
              apply Finset.sum_congr rfl
              intro j _
              split_ifs with hle
              · have hne : j ≠ idx := fun h => by subst h; omega
                rw [Function.update_of_ne hne]
              · rfl
            dsimp at hsum ⊢; rw [hsum]; omega
          · have hidx14 : idx.val = 14 := by omega
            have hstep : univTM.step ⟨some (luClean res idx), v', S'⟩ =
                some (haltList univTM [res]) := by
              rw [univTM_step_eq]
              simp only [univM, hout, ↓reduceDIte, hlt, TM2.stepAux, hS'idx, List.head?_nil,
                Option.isSome_none, cond_false, List.tail_nil]
              apply congrArg some; apply ucfg_eq rfl rfl
              intro k
              by_cases hko : k = (1 : Fin 15)
              · subst hko
                have hne : (1 : Fin 15) ≠ idx := Ne.symm hout
                change Function.update (Function.update S' idx []) (1 : Fin 15) (res :: Function.update S' idx [] (1 : Fin 15)) (1 : Fin 15) =
                  (haltList univTM [res]).stk (1 : Fin 15)
                have hhk : (haltList univTM [res]).stk (1 : Fin 15) = [res] := by simp [haltList, univTM]
                rw [hhk]; simp [hne, hS'oth (1 : Fin 15) hne, hOut]
              · change Function.update (Function.update S' idx []) (1 : Fin 15) (res :: Function.update S' idx [] (1 : Fin 15)) k =
                  (haltList univTM [res]).stk k
                have hhk : (haltList univTM [res]).stk k = [] := by
                  simp [haltList, univTM, hko]
                rw [hhk, Function.update_of_ne hko]
                by_cases hki : k = idx
                · subst hki; simp
                · rw [Function.update_of_ne hki, hS'oth k hki]
                  exact hPrev k (by have : k.val ≠ 14 := fun h => hki (Fin.ext (by omega)); omega)
            have hsum0 : (∑ j : Fin 15, if idx.val + 1 ≤ j.val then (S j).length else 0) = 0 := by
              apply Finset.sum_eq_zero; intro j _
              split_ifs with hle
              · exact absurd hle (by have := j.isLt; omega)
              · rfl
            refine uCast (uStep hstep (EvalsToInTime.refl _ _)) rfl ?_
            rw [hsum0]; simp; omega
        | cons b tl ihx =>
          intro S' v' hS'idx hS'oth
          have hstep : univTM.step ⟨some (luClean res idx), v', S'⟩ =
              some ⟨some (luClean res idx), (v'.1, v'.2.1, v'.2.2.1, some b), Function.update S' idx tl⟩ := by
            rw [univTM_step_eq]
            simp only [univM, hout, ↓reduceDIte, TM2.stepAux, hS'idx, List.head?_cons,
              Option.isSome_some, cond_true, List.tail_cons]
            rfl
          have hrest := ihx (Function.update S' idx tl) (v'.1, v'.2.1, v'.2.2.1, some b)
            (Function.update_self _ _ _)
            (fun j hj => by rw [Function.update_of_ne hj]; exact hS'oth j hj)
          refine uCast (uStep hstep hrest) rfl ?_
          simp; omega
      have hres := hdrain (S idx) S v rfl (fun _ _ => rfl)
      refine uCast hres rfl ?_
      have hsplit : (∑ j : Fin 15, if idx.val ≤ j.val then (S j).length else 0) =
          (S idx).length + (∑ j : Fin 15, if idx.val + 1 ≤ j.val then (S j).length else 0) := by
        have h1 : ∀ j : Fin 15,
            (if idx.val ≤ j.val then (S j).length else 0) =
            (if j = idx then (S j).length else 0) +
            (if idx.val + 1 ≤ j.val then (S j).length else 0) := by
          intro j
          by_cases hji : j = idx
          · subst hji; simp
          · have hne : j.val ≠ idx.val := fun h => hji (Fin.ext h)
            by_cases hle : idx.val ≤ j.val
            · have hle1 : idx.val + 1 ≤ j.val := by omega
              simp [hji, hle, hle1]
            · have hle1 : ¬(idx.val + 1 ≤ j.val) := by omega
              simp [hji, hle, hle1]
        simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hsplit]

private def univTM_clean (res : Bool) (S : UStk) (hOut : S (1 : Fin 15) = []) (v : Univσ) :
    EvalsToInTime univTM.step ⟨some (luClean res 0), v, S⟩
      (some (haltList univTM [res])) ((∑ j : Fin 15, (S j).length) + 15) := by
  have h := univTM_cleanFrom res 15 0 rfl S hOut (fun j hj => by omega) v
  refine uCast h rfl ?_
  dsimp only [Fin.val_zero]
  simp

/- Section: `parseProgAux` fuel irrelevance -/

private lemma parseU_len_lt {l rest : List Bool} {n : ℕ} (h : parseU l = some (n, rest)) :
    rest.length + n + 1 = l.length := by
  induction l generalizing n with
  | nil => simp [parseU] at h
  | cons b tl ih =>
    cases b
    · simp only [parseU, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; simp
    · simp only [parseU, Option.map_eq_some_iff] at h
      rcases h with ⟨⟨n', r'⟩, hr', hpair⟩
      rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
      have := ih hr'
      simp; omega

private lemma parseInstr_len_lt {l rest : List Bool} {i : Instr}
    (h : parseInstr l = some (i, rest)) : rest.length + 8 ≤ l.length := by
  cases l with
  | nil => simp [parseInstr] at h
  | cons b0 r0 =>
    cases b0
    · simp [parseInstr] at h
    · cases r0 with
      | nil => simp [parseInstr] at h
      | cons ih' r1 =>
        cases r1 with
        | nil => simp [parseInstr] at h
        | cons ip r2 =>
          cases r2 with
          | nil => simp [parseInstr] at h
          | cons ik r3 =>
            simp only [parseInstr] at h
            cases h1 : parseU r3 with
            | none => simp [h1] at h
            | some p1 =>
              rcases p1 with ⟨k, r4⟩; simp only [h1] at h
              cases h2 : parseU r4 with
              | none => simp [h2] at h
              | some p2 =>
                rcases p2 with ⟨sym, r5⟩; simp only [h2] at h
                cases h3 : parseU r5 with
                | none => simp [h3] at h
                | some p3 =>
                  rcases p3 with ⟨yn, r6⟩; simp only [h3] at h
                  cases h4 : parseU r6 with
                  | none => simp [h4] at h
                  | some p4 =>
                    rcases p4 with ⟨nn, r7⟩
                    simp only [h4, Option.some.injEq, Prod.mk.injEq] at h
                    rcases h with ⟨_, rfl⟩
                    have l1 := parseU_len_lt h1
                    have l2 := parseU_len_lt h2
                    have l3 := parseU_len_lt h3
                    have l4 := parseU_len_lt h4
                    simp; omega

private lemma parseProgAux_eq_of_ge :
    ∀ (l : List Bool) (f₁ f₂ : ℕ), l.length ≤ f₁ → l.length ≤ f₂ →
      parseProgAux f₁ l = parseProgAux f₂ l := by
  intro l
  induction hlen : l.length using Nat.strong_induction_on generalizing l with
  | _ m ih =>
    intro f₁ f₂ hf₁ hf₂
    cases l with
    | nil =>
      cases f₁ <;> cases f₂ <;> simp [parseProgAux, parseInstr]
    | cons b tl =>
      cases b
      · cases f₁ <;> cases f₂ <;> rfl
      · have hf1p : 0 < f₁ := by simp at hlen; omega
        have hf2p : 0 < f₂ := by simp at hlen; omega
        obtain ⟨f1', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : f₁ ≠ 0)
        obtain ⟨f2', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : f₂ ≠ 0)
        simp only [parseProgAux]
        cases hi : parseInstr (true :: tl) with
        | none => rfl
        | some p =>
          rcases p with ⟨instr, rest⟩
          have hlt := parseInstr_len_lt hi
          have hsub : parseProgAux f1' rest = parseProgAux f2' rest :=
            ih rest.length (by simp at hlen hlt; omega) rest rfl f1' f2'
              (by rw [hlen] at hlt; simp only [Nat.succ_eq_add_one] at hf₁; omega)
              (by rw [hlen] at hlt; simp only [Nat.succ_eq_add_one] at hf₂; omega)
          dsimp only
          rw [hsub]

private lemma parseProg_false (rest : List Bool) :
    parseProg (false :: rest) = some ([], rest) := rfl

private lemma parseProg_nil : parseProg [] = none := rfl

private lemma parseProg_true_eq (tl : List Bool) :
    parseProg (true :: tl) =
      match parseInstr (true :: tl) with
      | none => none
      | some (i, rest) => (parseProg rest).map (fun p => (i :: p.1, p.2)) := by
  unfold parseProg
  simp only [List.length_cons, parseProgAux]
  cases hi : parseInstr (true :: tl) with
  | none => rfl
  | some p =>
    rcases p with ⟨i, rest⟩
    dsimp only
    have hlt := parseInstr_len_lt hi
    have heq := parseProgAux_eq_of_ge rest tl.length rest.length (by simp at hlt; omega) le_rfl
    rw [heq]

private lemma parseU_encU_rev {l rest : List Bool} {n : ℕ} (h : parseU l = some (n, rest)) :
    l = encU n ++ rest := by
  induction l generalizing n with
  | nil => simp [parseU] at h
  | cons b tl ih =>
    cases b
    · simp only [parseU, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; rfl
    · simp only [parseU, Option.map_eq_some_iff] at h
      rcases h with ⟨⟨n', r'⟩, hr', hpair⟩
      rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
      rw [ih hr']; simp [encU, List.replicate_succ]

private lemma parseInstr_encInstr_rev {l rest : List Bool} {i : Instr}
    (h : parseInstr l = some (i, rest)) : l = encInstr i ++ rest := by
  cases l with
  | nil => simp [parseInstr] at h
  | cons b0 r0 =>
    cases b0
    · simp [parseInstr] at h
    · cases r0 with
      | nil => simp [parseInstr] at h
      | cons ih' r1 =>
        cases r1 with
        | nil => simp [parseInstr] at h
        | cons ip r2 =>
          cases r2 with
          | nil => simp [parseInstr] at h
          | cons ik r3 =>
            simp only [parseInstr] at h
            cases h1 : parseU r3 with
            | none => simp [h1] at h
            | some p1 =>
              rcases p1 with ⟨k, r4⟩; simp only [h1] at h
              cases h2 : parseU r4 with
              | none => simp [h2] at h
              | some p2 =>
                rcases p2 with ⟨sym, r5⟩; simp only [h2] at h
                cases h3 : parseU r5 with
                | none => simp [h3] at h
                | some p3 =>
                  rcases p3 with ⟨yn, r6⟩; simp only [h3] at h
                  cases h4 : parseU r6 with
                  | none => simp [h4] at h
                  | some p4 =>
                    rcases p4 with ⟨nn, r7⟩
                    simp only [h4, Option.some.injEq, Prod.mk.injEq] at h
                    rcases h with ⟨rfl, rfl⟩
                    rw [parseU_encU_rev h1, parseU_encU_rev h2, parseU_encU_rev h3, parseU_encU_rev h4]
                    simp [encInstr, List.append_assoc]

private lemma parseProg_encProg_rev {l rest : List Bool} {prog : List Instr}
    (h : parseProg l = some (prog, rest)) : l = encProg prog ++ rest := by
  induction prog generalizing l with
  | nil =>
    cases l with
    | nil => simp [parseProg_nil] at h
    | cons b tl =>
      cases b
      · simp only [parseProg_false, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, rfl⟩; rfl
      · rw [parseProg_true_eq] at h
        cases hi : parseInstr (true :: tl) with
        | none => simp [hi] at h
        | some p => simp [hi] at h
  | cons i ps ih =>
    cases l with
    | nil => simp [parseProg_nil] at h
    | cons b tl =>
      cases b
      · simp [parseProg_false] at h
      · rw [parseProg_true_eq] at h
        cases hi : parseInstr (true :: tl) with
        | none => simp [hi] at h
        | some p =>
          rcases p with ⟨i', r1⟩
          simp only [hi, Option.map_eq_some_iff] at h
          rcases h with ⟨⟨ps', r2⟩, hps, hpair⟩
          rcases Prod.mk.inj hpair with ⟨hcons, rfl⟩
          injection hcons with hi' hps'
          subst hi'; subst hps'
          rw [parseInstr_encInstr_rev hi, ih hps]
          simp [encProg, List.append_assoc]

private lemma sum_lengths_le_of_upd (S : UStk) (k : Fin 15) (a : List Bool) :
    ∑ j : Fin 15, (Function.update S k a j).length ≤ (∑ j : Fin 15, (S j).length) + a.length := by
  have h1 : ∀ j : Fin 15, (Function.update S k a j).length ≤
      (S j).length + (if j = k then a.length else 0) := by
    intro j; by_cases hjk : j = k
    · subst hjk; simp
    · simp [Function.update_of_ne hjk]
  calc ∑ j : Fin 15, (Function.update S k a j).length
      ≤ ∑ j : Fin 15, ((S j).length + (if j = k then a.length else 0)) :=
        Finset.sum_le_sum (fun j _ => h1 j)
    _ = (∑ j : Fin 15, (S j).length) + a.length := by
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/- Phase 0: Unpack `bitEncode (u, w)` into `(2 : Fin 15) = u`, `(3 : Fin 15) = w` -/

private lemma bitEncode_listBool_eq (l : List Bool) :
    bitEncode l = l.flatMap (fun b => [true, b, false]) := by
  induction l with
  | nil => rfl
  | cons b tl ih =>
    change delimit [b] ++ bitEncode tl = true :: b :: false :: tl.flatMap (fun b => [true, b, false])
    rw [ih]; rfl

private lemma bitEncode_pair_eq (u w : List Bool) :
    bitEncode (u, w) = delimit (bitEncode u) ++ bitEncode w := rfl

private def univTM_unpackU :
    ∀ (u w uRev : List Bool) (S : UStk) (v : Univσ),
      S (0 : Fin 15) = delimit (bitEncode u) ++ bitEncode w →
      S (5 : Fin 15) = uRev →
      EvalsToInTime univTM.step ⟨some luUnpackU, v, S⟩
        (some ⟨some luUnpackW, (v.1, v.2.1, v.2.2.1, some false),
          Function.update (Function.update S (0 : Fin 15) (bitEncode w)) (5 : Fin 15) (u.reverse ++ uRev)⟩)
        (u.length + 1) := by
  intro u
  induction u with
  | nil =>
    intro w uRev S v hIn hPB
    refine uStep ?_ (EvalsToInTime.refl _ _)
    have hIn' : S (0 : Fin 15) = false :: bitEncode w := by simpa [bitEncode_listBool_eq, delimit] using hIn
    rw [univTM_step_eq]
    simp only [univM, TM2.stepAux, hIn', List.head?_cons, Option.getD_some,
      cond_false, List.tail_cons]
    apply congrArg some; apply ucfg_eq rfl rfl
    intro k
    by_cases h1 : k = (5 : Fin 15)
    · subst h1; simp [hPB]
    · by_cases h2 : k = (0 : Fin 15)
      · subst h2; simp [h1]
      · simp [h1, h2]
  | cons b tl ih =>
    intro w uRev S v hIn hPB
    have hIn' : S (0 : Fin 15) = true :: true :: true :: b :: true :: false :: (delimit (bitEncode tl) ++ bitEncode w) := by
      simpa [bitEncode_listBool_eq, delimit] using hIn
    let S1 := Function.update (Function.update S (0 : Fin 15) (delimit (bitEncode tl) ++ bitEncode w)) (5 : Fin 15) (b :: uRev)
    have hstep : univTM.step ⟨some luUnpackU, v, S⟩ =
        some ⟨some luUnpackU, (v.1, v.2.1, v.2.2.1, some b), S1⟩ := by
      rw [univTM_step_eq]
      simp only [univM, TM2.stepAux, hIn', List.head?_cons, Option.getD_some,
        cond_true, List.tail_cons, Function.update_self, Function.update_idem]
      apply congrArg some; apply ucfg_eq rfl rfl
      intro k
      by_cases h1 : k = (5 : Fin 15)
      · subst h1; simp [S1, hPB]
      · by_cases h2 : k = (0 : Fin 15)
        · subst h2; simp [S1, h1]
        · simp [S1, h1, h2]
    have hrest := ih w (b :: uRev) S1 (v.1, v.2.1, v.2.2.1, some b)
      (by simp [S1]) (by simp [S1])
    refine uCast (uStep hstep hrest) ?_ rfl
    apply congrArg some; apply ucfg_eq rfl rfl
    intro k
    by_cases h1 : k = (5 : Fin 15)
    · subst h1; simp [S1, List.reverse_cons, List.append_assoc]
    · by_cases h2 : k = (0 : Fin 15)
      · subst h2; simp [S1, h1]
      · simp [S1, h1, h2]

private def univTM_unpackW :
    ∀ (w wRev : List Bool) (S : UStk) (v : Univσ),
      S (0 : Fin 15) = bitEncode w →
      S (7 : Fin 15) = wRev →
      EvalsToInTime univTM.step ⟨some luUnpackW, v, S⟩
        (some ⟨some luRevU, (v.1, v.2.1, v.2.2.1, none),
          Function.update (Function.update S (0 : Fin 15) []) (7 : Fin 15) (w.reverse ++ wRev)⟩)
        (w.length + 1) := by
  intro w
  induction w with
  | nil =>
    intro wRev S v hIn hMB
    refine uStep ?_ (EvalsToInTime.refl _ _)
    have hIn' : S (0 : Fin 15) = [] := by simpa [bitEncode_listBool_eq] using hIn
    rw [univTM_step_eq]
    simp only [univM, TM2.stepAux, hIn', List.head?_nil, Option.isSome_none,
      cond_false, List.tail_nil]
    apply congrArg some; apply ucfg_eq rfl rfl
    intro k
    by_cases h1 : k = (7 : Fin 15)
    · subst h1; simp [hMB]
    · by_cases h2 : k = (0 : Fin 15)
      · subst h2; simp [h1]
      · simp [h1, h2]
  | cons b tl ih =>
    intro wRev S v hIn hMB
    have hIn' : S (0 : Fin 15) = true :: b :: false :: bitEncode tl := by
      simpa [bitEncode_listBool_eq] using hIn
    let S1 := Function.update (Function.update S (0 : Fin 15) (bitEncode tl)) (7 : Fin 15) (b :: wRev)
    have hstep : univTM.step ⟨some luUnpackW, v, S⟩ =
        some ⟨some luUnpackW, (v.1, v.2.1, v.2.2.1, some b), S1⟩ := by
      rw [univTM_step_eq]
      simp only [univM, TM2.stepAux, hIn', List.head?_cons, Option.isSome_some,
        Option.getD_some, cond_true, List.tail_cons, Function.update_self,
        Function.update_idem]
      apply congrArg some; apply ucfg_eq rfl rfl
      intro k
      by_cases h1 : k = (7 : Fin 15)
      · subst h1; simp [S1, hMB]
      · by_cases h2 : k = (0 : Fin 15)
        · subst h2; simp [S1, h1]
        · simp [S1, h1, h2]
    have hrest := ih (b :: wRev) S1 (v.1, v.2.1, v.2.2.1, some b)
      (by simp [S1]) (by simp [S1])
    refine uCast (uStep hstep hrest) ?_ rfl
    apply congrArg some; apply ucfg_eq rfl rfl
    intro k
    by_cases h1 : k = (7 : Fin 15)
    · subst h1; simp [S1, List.reverse_cons, List.append_assoc]
    · by_cases h2 : k = (0 : Fin 15)
      · subst h2; simp [S1, h1]
      · simp [S1, h1, h2]

/- Phase 1: Unary parsing runners (`parseUStmt`, `parseUCopyStmt`, `luParseProg`, `luParseX`) -/

private def run_parseU {src dst : Fin 15} (hne : src ≠ dst) (hdOut : dst ≠ (1 : Fin 15))
    {selfL nextL : UnivL} (hm : univM selfL = parseUStmt src dst selfL nextL) :
    ∀ (l : List Bool) (S : UStk) (v : Univσ),
      S src = l → S (1 : Fin 15) = [] →
      match parseU l with
      | some (n, rest) =>
        EvalsToInTime univTM.step ⟨some selfL, v, S⟩
          (some ⟨some nextL, (v.1, v.2.1, v.2.2.1, some false),
            Function.update (Function.update S src rest) dst (List.replicate n true ++ S dst)⟩)
          (n + 1)
      | none =>
        EvalsToInTime univTM.step ⟨some selfL, v, S⟩
          (some (haltList univTM [false]))
          ((∑ j : Fin 15, (S j).length) + l.length + 16) := by
  intro l
  induction l with
  | nil =>
    intro S v hsrc hOut
    simp only [parseU]
    have hstep : univTM.step ⟨some selfL, v, S⟩ =
        some ⟨some (luClean false 0), (v.1, v.2.1, v.2.2.1, none), S⟩ := by
      rw [univTM_step_eq, hm]
      simp only [parseUStmt, TM2.stepAux, hsrc, List.head?_nil, Option.isSome_none,
        cond_false, List.tail_nil]
      apply congrArg some; apply ucfg_eq rfl rfl
      intro k; by_cases hk : k = src
      · subst hk; simp [hsrc]
      · simp [hk]
    exact uCast (uStep hstep (univTM_clean false S hOut _)) rfl (by simp)
  | cons b tl ih =>
    intro S v hsrc hOut
    cases b
    · simp only [parseU]
      refine uStep ?_ (EvalsToInTime.refl _ _)
      rw [univTM_step_eq, hm]
      simp only [parseUStmt, TM2.stepAux, hsrc, List.head?_cons, Option.isSome_some,
        Option.getD_some, cond_true, cond_false, List.tail_cons]
      apply congrArg some; apply ucfg_eq rfl rfl
      intro k
      by_cases h1 : k = dst
      · subst h1; simp [hne.symm]
      · by_cases h2 : k = src
        · subst h2; simp [h1]
        · simp [h1, h2]
    · simp only [parseU]
      let S1 := Function.update (Function.update S src tl) dst (true :: S dst)
      have hstep : univTM.step ⟨some selfL, v, S⟩ =
          some ⟨some selfL, (v.1, v.2.1, v.2.2.1, some true), S1⟩ := by
        rw [univTM_step_eq, hm]
        simp only [parseUStmt, TM2.stepAux, hsrc, List.head?_cons, Option.isSome_some,
          Option.getD_some, cond_true, List.tail_cons]
        apply congrArg some; apply ucfg_eq rfl rfl
        intro k
        by_cases h1 : k = dst
        · subst h1; simp [S1, hne.symm]
        · simp [S1, h1]
      have hS1_src : S1 src = tl := by simp [S1, hne]
      have hS1_out : S1 (1 : Fin 15) = [] := by
        by_cases hso : (1 : Fin 15) = src
        · subst hso; rw [hsrc] at hOut; cases hOut
        · simp [S1, hdOut.symm, hso, hOut]
      have hrec := ih S1 (v.1, v.2.1, v.2.2.1, some true) hS1_src hS1_out
      cases hp : parseU tl with
      | none =>
        simp only [hp] at hrec ⊢
        have hsum : ∑ j : Fin 15, (S1 j).length = ∑ j : Fin 15, (S j).length := by
          have hle : ∀ j : Fin 15, (S1 j).length + (if j = src then 1 else 0) =
              (S j).length + (if j = dst then 1 else 0) := by
            intro j
            by_cases hjd : j = dst
            · subst hjd; simp [S1, hne.symm]
            · by_cases hjs : j = src
              · subst hjs; simp [S1, hjd, hsrc]
              · simp [S1, hjd, hjs]
          have hsum_eq := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl (fun j _ => hle j)
          simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum_eq
          omega
        exact uCast (uStep hstep hrec) rfl (by rw [hsum]; simp; omega)
      | some p =>
        rcases p with ⟨n, rest⟩
        simp only [hp, Option.map_some] at hrec ⊢
        refine uCast (uStep hstep hrec) ?_ rfl
        apply congrArg some; apply ucfg_eq rfl rfl
        intro k
        by_cases h1 : k = dst
        · subst h1; simp [S1, List.replicate_succ', List.append_assoc]
        · by_cases h2 : k = src
          · subst h2; simp [S1, h1]
          · simp [S1, h1, h2]

private def run_parseUCopy {src buf : Fin 15} (hne : src ≠ buf) (hbOut : buf ≠ (1 : Fin 15))
    {selfL nextL : UnivL} (hm : univM selfL = parseUCopyStmt src buf selfL nextL) :
    ∀ (l : List Bool) (S : UStk) (v : Univσ),
      S src = l → S (1 : Fin 15) = [] →
      match parseU l with
      | some (n, rest) =>
        EvalsToInTime univTM.step ⟨some selfL, v, S⟩
          (some ⟨some nextL, (v.1, v.2.1, v.2.2.1, some false),
            Function.update (Function.update S src rest) buf ((encU n).reverse ++ S buf)⟩)
          (n + 1)
      | none =>
        EvalsToInTime univTM.step ⟨some selfL, v, S⟩
          (some (haltList univTM [false]))
          ((∑ j : Fin 15, (S j).length) + l.length + 16) := by
  intro l
  induction l with
  | nil =>
    intro S v hsrc hOut
    simp only [parseU]
    have hstep : univTM.step ⟨some selfL, v, S⟩ =
        some ⟨some (luClean false 0), (v.1, v.2.1, v.2.2.1, none), S⟩ := by
      rw [univTM_step_eq, hm]
      simp only [parseUCopyStmt, TM2.stepAux, hsrc, List.head?_nil, Option.isSome_none,
        cond_false, List.tail_nil]
      apply congrArg some; apply ucfg_eq rfl rfl
      intro k; by_cases hk : k = src
      · subst hk; simp [hsrc]
      · simp [hk]
    exact uCast (uStep hstep (univTM_clean false S hOut _)) rfl (by simp)
  | cons b tl ih =>
    intro S v hsrc hOut
    cases b
    · simp only [parseU]
      refine uStep ?_ (EvalsToInTime.refl _ _)
      rw [univTM_step_eq, hm]
      simp only [parseUCopyStmt, TM2.stepAux, hsrc, List.head?_cons, Option.isSome_some,
        Option.getD_some, cond_true, cond_false, List.tail_cons]
      apply congrArg some; apply ucfg_eq rfl rfl
      intro k
      by_cases h1 : k = buf
      · subst h1; simp [hne.symm, encU]
      · by_cases h2 : k = src
        · subst h2; simp [h1]
        · simp [h1, h2]
    · simp only [parseU]
      let S1 := Function.update (Function.update S src tl) buf (true :: S buf)
      have hstep : univTM.step ⟨some selfL, v, S⟩ =
          some ⟨some selfL, (v.1, v.2.1, v.2.2.1, some true), S1⟩ := by
        rw [univTM_step_eq, hm]
        simp only [parseUCopyStmt, TM2.stepAux, hsrc, List.head?_cons, Option.isSome_some,
          Option.getD_some, cond_true, List.tail_cons]
        apply congrArg some; apply ucfg_eq rfl rfl
        intro k
        by_cases h1 : k = buf
        · subst h1; simp [S1, hne.symm]
        · simp [S1, h1]
      have hS1_src : S1 src = tl := by simp [S1, hne]
      have hS1_out : S1 (1 : Fin 15) = [] := by
        by_cases hso : (1 : Fin 15) = src
        · subst hso; rw [hsrc] at hOut; cases hOut
        · simp [S1, hbOut.symm, hso, hOut]
      have hrec := ih S1 (v.1, v.2.1, v.2.2.1, some true) hS1_src hS1_out
      cases hp : parseU tl with
      | none =>
        simp only [hp] at hrec ⊢
        have hsum : ∑ j : Fin 15, (S1 j).length = ∑ j : Fin 15, (S j).length := by
          have hle : ∀ j : Fin 15, (S1 j).length + (if j = src then 1 else 0) =
              (S j).length + (if j = buf then 1 else 0) := by
            intro j
            by_cases hjd : j = buf
            · subst hjd; simp [S1, hne.symm]
            · by_cases hjs : j = src
              · subst hjs; simp [S1, hjd, hsrc]
              · simp [S1, hjd, hjs]
          have hsum_eq := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl (fun j _ => hle j)
          simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum_eq
          omega
        exact uCast (uStep hstep hrec) rfl (by rw [hsum]; simp; omega)
      | some p =>
        rcases p with ⟨n, rest⟩
        simp only [hp, Option.map_some] at hrec ⊢
        refine uCast (uStep hstep hrec) ?_ rfl
        apply congrArg some; apply ucfg_eq rfl rfl
        intro k
        by_cases h1 : k = buf
        · subst h1
          have hrep : List.replicate n true ++ true :: S k = true :: (List.replicate n true ++ S k) := by
            rw [← List.singleton_append (x := true) (l := S k), ← List.append_assoc,
              ← List.replicate_succ', List.replicate_succ, List.cons_append]
          simp [S1, encU, List.reverse_append, List.reverse_replicate, List.replicate_succ, hrep]
        · by_cases h2 : k = src
          · subst h2; simp [S1, h1]
          · simp [S1, h1, h2]


/-
Part 3b: Phases 1–2 (`parseProg`, `parseX`, `checkW`, `buildEW`, `initMem`) and unary helpers.
(Appended inside `section UnivMachine` of `np_part3a_univ.lean`.)
-/

private def encMem : FlatMem → List Bool
  | [] => []
  | (k, s) :: rest => encU k ++ encU s ++ encMem rest

private lemma encMem_append (m₁ m₂ : FlatMem) :
    encMem (m₁ ++ m₂) = encMem m₁ ++ encMem m₂ := by
  induction m₁ with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k, s⟩
    simp [encMem, ih, List.append_assoc]

/- Additional generic unary loop runners (`skipUCopy`, `readUCopy`, `skipUDrop`) -/

private def run_skipUCopy {src buf : Fin 15} (hne : src ≠ buf) {selfL nextL : UnivL}
    (hm : univM selfL = skipUCopyStmt src buf selfL nextL) :
    ∀ (n : ℕ) (rest : List Bool) (S : UStk) (v : Univσ),
      S src = encU n ++ rest →
      EvalsToInTime univTM.step ⟨some selfL, v, S⟩
        (some ⟨some nextL, (v.1, v.2.1, v.2.2.1, some false),
          Function.update (Function.update S src rest) buf ((encU n).reverse ++ S buf)⟩)
        (n + 1) := by
  intro n
  induction n with
  | zero =>
    intro rest S v hsrc
    refine uStep ?_ (EvalsToInTime.refl _ _)
    have hsrc' : S src = false :: rest := by simpa [encU] using hsrc
    rw [univTM_step_eq, hm]
    simp only [skipUCopyStmt, TM2.stepAux, hsrc', List.head?_cons, Option.getD_some,
      cond_false, List.tail_cons]
    apply congrArg some; apply ucfg_eq rfl rfl
    intro k
    by_cases h1 : k = buf
    · subst h1; simp [hne.symm, encU]
    · by_cases h2 : k = src
      · subst h2; simp [h1]
      · simp [h1, h2]
  | succ n ih =>
    intro rest S v hsrc
    have hsrc' : S src = true :: (encU n ++ rest) := by
      simpa [encU, List.replicate_succ] using hsrc
    let S1 := Function.update (Function.update S src (encU n ++ rest)) buf (true :: S buf)
    have hstep : univTM.step ⟨some selfL, v, S⟩ =
        some ⟨some selfL, (v.1, v.2.1, v.2.2.1, some true), S1⟩ := by
      rw [univTM_step_eq, hm]
      simp only [skipUCopyStmt, TM2.stepAux, hsrc', List.head?_cons, Option.getD_some,
        cond_true, List.tail_cons]
      apply congrArg some; apply ucfg_eq rfl rfl
      intro k
      by_cases h1 : k = buf
      · subst h1; simp [S1, hne.symm]
      · simp [S1, h1]
    have hrest := ih rest S1 (v.1, v.2.1, v.2.2.1, some true) (by simp [S1, hne])
    refine uCast (uStep hstep hrest) ?_ rfl
    apply congrArg some; apply ucfg_eq rfl rfl
    intro k
    by_cases h1 : k = buf
    · subst h1
      have hrep : List.replicate n true ++ true :: S k = true :: (List.replicate n true ++ S k) := by
        rw [← List.singleton_append (x := true) (l := S k), ← List.append_assoc,
          ← List.replicate_succ', List.replicate_succ, List.cons_append]
      simp [S1, encU, List.reverse_append, List.reverse_replicate, List.replicate_succ, hrep]
    · by_cases h2 : k = src
      · subst h2; simp [S1, h1]
      · simp [S1, h1, h2]

private def run_readUCopy {src buf dst : Fin 15} (h12 : src ≠ buf) (h13 : src ≠ dst) (h23 : buf ≠ dst)
    {selfL nextL : UnivL} (hm : univM selfL = readUCopyStmt src buf dst selfL nextL) :
    ∀ (n : ℕ) (rest : List Bool) (S : UStk) (v : Univσ),
      S src = encU n ++ rest →
      EvalsToInTime univTM.step ⟨some selfL, v, S⟩
        (some ⟨some nextL, (v.1, v.2.1, v.2.2.1, some false),
          Function.update (Function.update (Function.update S src rest) buf ((encU n).reverse ++ S buf))
            dst (List.replicate n true ++ S dst)⟩)
        (n + 1) := by
  intro n
  induction n with
  | zero =>
    intro rest S v hsrc
    refine uStep ?_ (EvalsToInTime.refl _ _)
    have hsrc' : S src = false :: rest := by simpa [encU] using hsrc
    rw [univTM_step_eq, hm]
    simp only [readUCopyStmt, TM2.stepAux, hsrc', List.head?_cons, Option.getD_some,
      cond_false, List.tail_cons]
    apply congrArg some; apply ucfg_eq rfl rfl
    intro k
    by_cases h3 : k = dst
    · subst h3; simp [h23.symm, h13.symm]
    · by_cases h2 : k = buf
      · subst h2; simp [h3, h12.symm, encU]
      · by_cases h1 : k = src
        · subst h1; simp [h3, h2]
        · simp [h3, h2, h1]
  | succ n ih =>
    intro rest S v hsrc
    have hsrc' : S src = true :: (encU n ++ rest) := by
      simpa [encU, List.replicate_succ] using hsrc
    let S1 := Function.update (Function.update (Function.update S src (encU n ++ rest)) buf (true :: S buf))
      dst (true :: S dst)
    have hstep : univTM.step ⟨some selfL, v, S⟩ =
        some ⟨some selfL, (v.1, v.2.1, v.2.2.1, some true), S1⟩ := by
      rw [univTM_step_eq, hm]
      simp only [readUCopyStmt, TM2.stepAux, hsrc', List.head?_cons, Option.getD_some,
        cond_true, List.tail_cons]
      apply congrArg some; apply ucfg_eq rfl rfl
      intro k
      by_cases h3 : k = dst
      · subst h3; simp [S1, h23.symm, h13.symm]
      · by_cases h2 : k = buf
        · subst h2; simp [S1, h3, h12.symm]
        · simp [S1, h3, h2]
    have hrest := ih rest S1 (v.1, v.2.1, v.2.2.1, some true) (by simp [S1, h13, h12])
    refine uCast (uStep hstep hrest) ?_ rfl
    apply congrArg some; apply ucfg_eq rfl rfl
    intro k
    by_cases h3 : k = dst
    · subst h3; simp [S1, List.replicate_succ', List.append_assoc]
    · by_cases h2 : k = buf
      · subst h2
        have hrep : List.replicate n true ++ true :: S k = true :: (List.replicate n true ++ S k) := by
          rw [← List.singleton_append (x := true) (l := S k), ← List.append_assoc,
            ← List.replicate_succ', List.replicate_succ, List.cons_append]
        simp [S1, h3, encU, List.reverse_append, List.reverse_replicate, List.replicate_succ, hrep]
      · by_cases h1 : k = src
        · subst h1; simp [S1, h3, h2]
        · simp [S1, h3, h2, h1]

private def run_skipUDrop {src : Fin 15} {selfL nextL : UnivL}
    (hm : univM selfL = skipUDropStmt src selfL nextL) :
    ∀ (n : ℕ) (rest : List Bool) (S : UStk) (v : Univσ),
      S src = encU n ++ rest →
      EvalsToInTime univTM.step ⟨some selfL, v, S⟩
        (some ⟨some nextL, (v.1, v.2.1, v.2.2.1, some false), Function.update S src rest⟩)
        (n + 1) := by
  intro n
  induction n with
  | zero =>
    intro rest S v hsrc
    refine uStep ?_ (EvalsToInTime.refl _ _)
    have hsrc' : S src = false :: rest := by simpa [encU] using hsrc
    rw [univTM_step_eq, hm]
    simp only [skipUDropStmt, TM2.stepAux, hsrc', List.head?_cons, Option.getD_some,
      cond_false, List.tail_cons]
    rfl
  | succ n ih =>
    intro rest S v hsrc
    have hsrc' : S src = true :: (encU n ++ rest) := by
      simpa [encU, List.replicate_succ] using hsrc
    have hstep : univTM.step ⟨some selfL, v, S⟩ =
        some ⟨some selfL, (v.1, v.2.1, v.2.2.1, some true), Function.update S src (encU n ++ rest)⟩ := by
      rw [univTM_step_eq, hm]
      simp only [skipUDropStmt, TM2.stepAux, hsrc', List.head?_cons, Option.getD_some,
        cond_true, List.tail_cons]
      rfl
    have hrest := ih rest (Function.update S src (encU n ++ rest))
      (v.1, v.2.1, v.2.2.1, some true) (Function.update_self _ _ _)
    refine uCast (uStep hstep hrest) ?_ rfl
    apply congrArg some; apply ucfg_eq rfl rfl
    intro k; by_cases hk : k = src <;> simp [hk]

/- Helper: `parseProg` runner matching `parseProg l` on BOTH valid and invalid inputs! -/

private lemma sum_lengths_eq_of_move {src buf : Fin 15} (hne : src ≠ buf) (S : UStk)
    (b : Bool) (tl : List Bool) (hsrc : S src = b :: tl) :
    ∑ j : Fin 15, (Function.update (Function.update S src tl) buf (b :: S buf) j).length =
      ∑ j : Fin 15, (S j).length := by
  have hle : ∀ j : Fin 15,
      (Function.update (Function.update S src tl) buf (b :: S buf) j).length +
        (if j = src then 1 else 0) =
      (S j).length + (if j = buf then 1 else 0) := by
    intro j
    by_cases hjb : j = buf
    · subst hjb; simp [hne.symm]
    · by_cases hjs : j = src
      · subst hjs; simp [hjb, hsrc]
      · simp [hjb, hjs]
  have hsum := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl (fun j _ => hle j)
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum
  omega

private lemma sum_lengths_eq_of_move_list {src buf : Fin 15} (hne : src ≠ buf) (S : UStk)
    (pref rest : List Bool) (hsrc : S src = pref ++ rest) :
    ∑ j : Fin 15, (Function.update (Function.update S src rest) buf (pref.reverse ++ S buf) j).length =
      ∑ j : Fin 15, (S j).length := by
  have hle : ∀ j : Fin 15,
      (Function.update (Function.update S src rest) buf (pref.reverse ++ S buf) j).length +
        (if j = src then pref.length else 0) =
      (S j).length + (if j = buf then pref.length else 0) := by
    intro j
    by_cases hjb : j = buf
    · subst hjb; simp [hne.symm]; omega
    · by_cases hjs : j = src
      · subst hjs; simp [hjb, hsrc]; omega
      · simp [hjb, hjs]
  have hsum := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl (fun j _ => hle j)
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum
  omega

private def univTM_parseProgAux :
    ∀ (fuel : ℕ) (l : List Bool), l.length ≤ fuel →
      ∀ (S : UStk) (v : Univσ),
        S (2 : Fin 15) = l → S (1 : Fin 15) = [] →
        match parseProg l with
        | some (prog, rest) =>
          EvalsToInTime univTM.step ⟨some luParseProg, v, S⟩
            (some ⟨some luRevProg, (v.1, v.2.1, v.2.2.1, some false),
              Function.update (Function.update S (2 : Fin 15) rest) (5 : Fin 15) ((encProg prog).reverse ++ S (5 : Fin 15))⟩)
            ((encProg prog).length)
        | none =>
          EvalsToInTime univTM.step ⟨some luParseProg, v, S⟩
            (some (haltList univTM [false]))
            ((∑ j : Fin 15, (S j).length) + 2 * l.length + 20) := by
  intro fuel
  induction fuel with
  | zero =>
    intro l hl S v hU hOut
    have hnil : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    simp only [parseProg_nil]
    have hstep : univTM.step ⟨some luParseProg, v, S⟩ =
        some ⟨some (luClean false 0), (v.1, v.2.1, v.2.2.1, none), S⟩ := by
      rw [univTM_step_eq]
      simp only [univM, TM2.stepAux, hU, List.head?_nil, Option.isSome_none,
        cond_false, List.tail_nil]
      apply congrArg some; apply ucfg_eq rfl rfl
      intro k; by_cases hk : k = (2 : Fin 15) <;> simp [hk, hU]
    exact uMono (uStep hstep (univTM_clean false S hOut _)) (by omega)
  | succ fuel ih =>
    intro l hl S v hU hOut
    cases l with
    | nil =>
      simp only [parseProg_nil]
      have hstep : univTM.step ⟨some luParseProg, v, S⟩ =
          some ⟨some (luClean false 0), (v.1, v.2.1, v.2.2.1, none), S⟩ := by
        rw [univTM_step_eq]
        simp only [univM, TM2.stepAux, hU, List.head?_nil, Option.isSome_none,
          cond_false, List.tail_nil]
        apply congrArg some; apply ucfg_eq rfl rfl
        intro k; by_cases hk : k = (2 : Fin 15) <;> simp [hk, hU]
      exact uMono (uStep hstep (univTM_clean false S hOut _)) (by omega)
    | cons b0 r0 =>
      cases b0
      · -- false :: r0 -> empty program done!
        simp only [parseProg_false]
        refine uStep ?_ (EvalsToInTime.refl _ _)
        rw [univTM_step_eq]
        simp only [univM, TM2.stepAux, hU, List.head?_cons, Option.isSome_some,
          Option.getD_some, cond_true, cond_false, List.tail_cons]
        apply congrArg some; apply ucfg_eq rfl rfl
        intro k
        by_cases h1 : k = (5 : Fin 15)
        · subst h1; simp [encProg]
        · by_cases h2 : k = (2 : Fin 15)
          · subst h2; simp [h1]
          · simp [h1, h2]
      · -- true :: r0 -> expect 3 flag bits + 4 unary numbers
        rw [parseProg_true_eq]
        cases r0 with
        | nil =>
          simp only [parseInstr]
          let S1 := Function.update (Function.update S (2 : Fin 15) []) (5 : Fin 15) (true :: S (5 : Fin 15))
          have hstep : univTM.step ⟨some luParseProg, v, S⟩ =
              some ⟨some (luClean false 0), (v.1, v.2.1, v.2.2.1, none), S1⟩ := by
            rw [univTM_step_eq]
            simp only [univM, TM2.stepAux, hU, List.head?_cons, Option.isSome_some, Option.getD_some,
              cond_true, List.tail_cons]
            apply congrArg some; apply ucfg_eq rfl rfl
            intro k; fin_cases k <;> simp [S1]
          have hsum := sum_lengths_eq_of_move (by decide : (2 : Fin 15) ≠ (5 : Fin 15)) S true [] hU
          exact uMono (uStep hstep (univTM_clean false S1 (by simp [S1, hOut]) _))
            (by rw [hsum]; simp only [List.length_cons, List.length_nil]; omega)
        | cons ih' r1 =>
          cases r1 with
          | nil =>
            simp only [parseInstr]
            let S1 := Function.update (Function.update S (2 : Fin 15) []) (5 : Fin 15) (ih' :: true :: S (5 : Fin 15))
            have hstep : univTM.step ⟨some luParseProg, v, S⟩ =
                some ⟨some (luClean false 0), (v.1, v.2.1, v.2.2.1, none), S1⟩ := by
              rw [univTM_step_eq]
              simp only [univM, TM2.stepAux, hU, List.head?_cons, Option.isSome_some, Option.getD_some,
                cond_true, List.tail_cons, Function.update_self,
                Function.update_of_ne (by decide : (2 : Fin 15) ≠ (5 : Fin 15)),
                Function.update_of_ne (by decide : (5 : Fin 15) ≠ (2 : Fin 15)),
                List.head?_nil, Option.isSome_none, cond_false, List.tail_nil]
              apply congrArg some; apply ucfg_eq rfl rfl
              intro k; fin_cases k <;> simp [S1]
            have hsum := sum_lengths_eq_of_move_list (by decide : (2 : Fin 15) ≠ (5 : Fin 15)) S [true, ih'] [] hU
            have hS1sum : ∑ j : Fin 15, (S1 j).length = ∑ j : Fin 15, (S j).length := by
              simpa [S1] using hsum
            exact uMono (uStep hstep (univTM_clean false S1 (by simp [S1, hOut]) _))
              (by rw [hS1sum]; simp only [List.length_cons, List.length_nil]; omega)
          | cons ip r2 =>
            cases r2 with
            | nil =>
              simp only [parseInstr]
              let S1 := Function.update (Function.update S (2 : Fin 15) []) (5 : Fin 15) (ip :: ih' :: true :: S (5 : Fin 15))
              have hstep : univTM.step ⟨some luParseProg, v, S⟩ =
                  some ⟨some (luClean false 0), (v.1, v.2.1, v.2.2.1, none), S1⟩ := by
                rw [univTM_step_eq]
                simp only [univM, TM2.stepAux, hU, List.head?_cons, Option.isSome_some, Option.getD_some,
                  cond_true, List.tail_cons, Function.update_self,
                  Function.update_of_ne (by decide : (2 : Fin 15) ≠ (5 : Fin 15)),
                  Function.update_of_ne (by decide : (5 : Fin 15) ≠ (2 : Fin 15)),
                  List.head?_nil, Option.isSome_none, cond_false, List.tail_nil]
                apply congrArg some; apply ucfg_eq rfl rfl
                intro k; fin_cases k <;> simp [S1]
              have hsum := sum_lengths_eq_of_move_list (by decide : (2 : Fin 15) ≠ (5 : Fin 15)) S [true, ih', ip] [] hU
              have hS1sum : ∑ j : Fin 15, (S1 j).length = ∑ j : Fin 15, (S j).length := by
                simpa [S1] using hsum
              exact uMono (uStep hstep (univTM_clean false S1 (by simp [S1, hOut]) _))
                (by rw [hS1sum]; simp only [List.length_cons, List.length_nil]; omega)
            | cons ik r3 =>
              -- All 4 header bits present! Step into `luParsePU0`
              let S1 := Function.update (Function.update S (2 : Fin 15) r3) (5 : Fin 15)
                ([true, ih', ip, ik].reverse ++ S (5 : Fin 15))
              have hstep : univTM.step ⟨some luParseProg, v, S⟩ =
                  some ⟨some luParsePU0, (v.1, v.2.1, v.2.2.1, some ik), S1⟩ := by
                rw [univTM_step_eq]
                simp only [univM, TM2.stepAux, hU, List.head?_cons, Option.isSome_some, Option.getD_some,
                  cond_true, List.tail_cons, Function.update_self,
                  Function.update_of_ne (by decide : (2 : Fin 15) ≠ (5 : Fin 15)),
                  Function.update_of_ne (by decide : (5 : Fin 15) ≠ (2 : Fin 15))]
                apply congrArg some; apply ucfg_eq rfl rfl
                intro k; fin_cases k <;> simp [S1]
              have hS1_sum : ∑ j : Fin 15, (S1 j).length = ∑ j : Fin 15, (S j).length :=
                sum_lengths_eq_of_move_list (by decide : (2 : Fin 15) ≠ (5 : Fin 15)) S [true, ih', ip, ik] r3 hU
              have hS1_u : S1 (2 : Fin 15) = r3 := by simp [S1]
              have hS1_out : S1 (1 : Fin 15) = [] := by simp [S1, hOut]
              have hU0 := run_parseUCopy (by decide : (2 : Fin 15) ≠ (5 : Fin 15)) (by decide : (5 : Fin 15) ≠ (1 : Fin 15))
                (selfL := luParsePU0) (nextL := luParsePU1) rfl r3 S1 (v.1, v.2.1, v.2.2.1, some ik)
                hS1_u hS1_out
              simp only [parseInstr]
              cases hp0 : parseU r3 with
              | none =>
                simp only [hp0] at hU0 ⊢
                exact uMono (uStep hstep hU0) (by rw [hS1_sum]; simp; omega)
              | some p0 =>
                rcases p0 with ⟨k, r4⟩
                simp only [hp0] at hU0 ⊢
                have hlen0 := parseU_len_lt hp0
                let S2 := Function.update (Function.update S1 (2 : Fin 15) r4) (5 : Fin 15) ((encU k).reverse ++ S1 (5 : Fin 15))
                have hS2_sum : ∑ j : Fin 15, (S2 j).length = ∑ j : Fin 15, (S j).length := by
                  rw [← hS1_sum]
                  exact sum_lengths_eq_of_move_list (by decide : (2 : Fin 15) ≠ (5 : Fin 15)) S1 (encU k) r4
                    (by rw [hS1_u, parseU_encU_rev hp0])
                have hU1 := run_parseUCopy (by decide : (2 : Fin 15) ≠ (5 : Fin 15)) (by decide : (5 : Fin 15) ≠ (1 : Fin 15))
                  (selfL := luParsePU1) (nextL := luParsePU2) rfl r4 S2 (v.1, v.2.1, v.2.2.1, some false)
                  (by simp [S2]) (by simp [S2, hS1_out])
                cases hp1 : parseU r4 with
                | none =>
                  simp only [hp1] at hU1 ⊢
                  exact uMono (uStep hstep (uTrans hU0 hU1)) (by rw [hS2_sum]; simp; omega)
                | some p1 =>
                  rcases p1 with ⟨sym, r5⟩
                  simp only [hp1] at hU1 ⊢
                  have hlen1 := parseU_len_lt hp1
                  let S3 := Function.update (Function.update S2 (2 : Fin 15) r5) (5 : Fin 15) ((encU sym).reverse ++ S2 (5 : Fin 15))
                  have hS3_sum : ∑ j : Fin 15, (S3 j).length = ∑ j : Fin 15, (S j).length := by
                    rw [← hS2_sum]
                    exact sum_lengths_eq_of_move_list (by decide : (2 : Fin 15) ≠ (5 : Fin 15)) S2 (encU sym) r5
                      (by simp [S2, parseU_encU_rev hp1])
                  have hU2 := run_parseUCopy (by decide : (2 : Fin 15) ≠ (5 : Fin 15)) (by decide : (5 : Fin 15) ≠ (1 : Fin 15))
                    (selfL := luParsePU2) (nextL := luParsePU3) rfl r5 S3 (v.1, v.2.1, v.2.2.1, some false)
                    (by simp [S3]) (by simp [S3, S2, hS1_out])
                  cases hp2 : parseU r5 with
                  | none =>
                    simp only [hp2] at hU2 ⊢
                    exact uMono (uStep hstep (uTrans hU0 (uTrans hU1 hU2)))
                      (by rw [hS3_sum]; simp; omega)
                  | some p2 =>
                    rcases p2 with ⟨yn, r6⟩
                    simp only [hp2] at hU2 ⊢
                    have hlen2 := parseU_len_lt hp2
                    let S4 := Function.update (Function.update S3 (2 : Fin 15) r6) (5 : Fin 15) ((encU yn).reverse ++ S3 (5 : Fin 15))
                    have hS4_sum : ∑ j : Fin 15, (S4 j).length = ∑ j : Fin 15, (S j).length := by
                      rw [← hS3_sum]
                      exact sum_lengths_eq_of_move_list (by decide : (2 : Fin 15) ≠ (5 : Fin 15)) S3 (encU yn) r6
                        (by simp [S3, parseU_encU_rev hp2])
                    have hU3 := run_parseUCopy (by decide : (2 : Fin 15) ≠ (5 : Fin 15)) (by decide : (5 : Fin 15) ≠ (1 : Fin 15))
                      (selfL := luParsePU3) (nextL := luParseProg) rfl r6 S4 (v.1, v.2.1, v.2.2.1, some false)
                      (by simp [S4]) (by simp [S4, S3, S2, hS1_out])
                    cases hp3 : parseU r6 with
                    | none =>
                      simp only [hp3] at hU3 ⊢
                      exact uMono (uStep hstep (uTrans hU0 (uTrans hU1 (uTrans hU2 hU3))))
                        (by rw [hS4_sum]; simp; omega)
                    | some p3 =>
                      rcases p3 with ⟨nn, r7⟩
                      simp only [hp3] at hU3 ⊢
                      have hlen3 := parseU_len_lt hp3
                      let S5 := Function.update (Function.update S4 (2 : Fin 15) r7) (5 : Fin 15) ((encU nn).reverse ++ S4 (5 : Fin 15))
                      have hS5_sum : ∑ j : Fin 15, (S5 j).length = ∑ j : Fin 15, (S j).length := by
                        rw [← hS4_sum]
                        exact sum_lengths_eq_of_move_list (by decide : (2 : Fin 15) ≠ (5 : Fin 15)) S4 (encU nn) r7
                          (by simp [S4, parseU_encU_rev hp3])
                      have hrec := ih r7 (by simp at hl; omega) S5 (v.1, v.2.1, v.2.2.1, some false)
                        (by simp [S5]) (by simp [S5, S4, S3, S2, hS1_out])
                      have h0123 := uStep hstep (uTrans hU0 (uTrans hU1 (uTrans hU2 hU3)))
                      cases hpr : parseProg r7 with
                      | none =>
                        simp only [hpr, Option.map_none] at hrec ⊢
                        exact uMono (uTrans h0123 hrec) (by rw [hS5_sum]; simp; omega)
                      | some p4 =>
                        rcases p4 with ⟨ps, rest⟩
                        simp only [hpr, Option.map_some] at hrec ⊢
                        have hcomb := uTrans h0123 hrec
                        let instr : Instr := ⟨ih', ip, ik, k, sym, yn, nn⟩
                        have hpb_eq : (encProg ps).reverse ++ S5 (5 : Fin 15) =
                            (encProg (instr :: ps)).reverse ++ S (5 : Fin 15) := by
                          simp [S5, S4, S3, S2, S1, encProg, encInstr, instr, List.reverse_append,
                            List.append_assoc]
                        have hlen_eq : (k + 1 + (sym + 1 + (yn + 1 + (nn + 1))) + 1) + (encProg ps).length ≤
                            (encProg (instr :: ps)).length := by
                          simp [encProg, encInstr, instr, encU]; omega
                        refine uMono (uCast hcomb ?_ rfl) hlen_eq
                        apply congrArg some; apply ucfg_eq rfl rfl
                        intro j
                        by_cases hj1 : j = (5 : Fin 15)
                        · subst hj1; simp [hpb_eq, instr]
                        · by_cases hj2 : j = (2 : Fin 15)
                          · subst hj2; simp [hj1]
                          · simp [S5, S4, S3, S2, S1, hj1, hj2]

private def univTM_parseXAux :
    ∀ (fuel : ℕ) (l : List Bool), l.length ≤ fuel →
      ∀ (S : UStk) (v : Univσ),
        S (2 : Fin 15) = l → S (1 : Fin 15) = [] →
        match undelimit l with
        | some (x, rest) =>
          EvalsToInTime univTM.step ⟨some luParseX, v, S⟩
            (some ⟨some luRevX, (v.1, v.2.1, v.2.2.1, some false),
              Function.update (Function.update S (2 : Fin 15) rest) (11 : Fin 15) (x.reverse ++ S (11 : Fin 15))⟩)
            (x.length + 1)
        | none =>
          EvalsToInTime univTM.step ⟨some luParseX, v, S⟩
            (some (haltList univTM [false]))
            ((∑ j : Fin 15, (S j).length) + l.length + 16) := by
  intro fuel
  induction fuel with
  | zero =>
    intro l hl S v hU hOut
    have hnil : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    simp only [undelimit]
    have hstep : univTM.step ⟨some luParseX, v, S⟩ =
        some ⟨some (luClean false 0), (v.1, v.2.1, v.2.2.1, none), S⟩ := by
      rw [univTM_step_eq]
      simp only [univM, TM2.stepAux, hU, List.head?_nil, Option.isSome_none,
        cond_false, List.tail_nil]
      apply congrArg some; apply ucfg_eq rfl rfl
      intro k; by_cases hk : k = (2 : Fin 15) <;> simp [hk, hU]
    exact uMono (uStep hstep (univTM_clean false S hOut _)) (by omega)
  | succ fuel ih =>
    intro l hl S v hU hOut
    cases l with
    | nil =>
      simp only [undelimit]
      have hstep : univTM.step ⟨some luParseX, v, S⟩ =
          some ⟨some (luClean false 0), (v.1, v.2.1, v.2.2.1, none), S⟩ := by
        rw [univTM_step_eq]
        simp only [univM, TM2.stepAux, hU, List.head?_nil, Option.isSome_none,
          cond_false, List.tail_nil]
        apply congrArg some; apply ucfg_eq rfl rfl
        intro k; by_cases hk : k = (2 : Fin 15) <;> simp [hk, hU]
      exact uMono (uStep hstep (univTM_clean false S hOut _)) (by omega)
    | cons b0 r0 =>
      cases b0
      · simp only [undelimit]
        refine uStep ?_ (EvalsToInTime.refl _ _)
        rw [univTM_step_eq]
        simp only [univM, TM2.stepAux, hU, List.head?_cons, Option.isSome_some, Option.getD_some,
          cond_true, cond_false, List.tail_cons]
        apply congrArg some; apply ucfg_eq rfl rfl
        intro k
        by_cases h1 : k = (11 : Fin 15)
        · subst h1; simp
        · by_cases h2 : k = (2 : Fin 15)
          · subst h2; simp [h1]
          · simp [h1, h2]
      · cases r0 with
        | nil =>
          simp only [undelimit]
          let S1 := Function.update S (2 : Fin 15) []
          have hstep : univTM.step ⟨some luParseX, v, S⟩ =
              some ⟨some (luClean false 0), (v.1, v.2.1, v.2.2.1, none), S1⟩ := by
            rw [univTM_step_eq]
            simp only [univM, TM2.stepAux, hU, List.head?_cons, Option.isSome_some, Option.getD_some,
              cond_true, List.tail_cons]
            apply congrArg some; apply ucfg_eq rfl rfl
            intro k; by_cases hk : k = (2 : Fin 15) <;> simp [S1, hk]
          have hsum : ∑ j : Fin 15, (S1 j).length ≤ ∑ j : Fin 15, (S j).length := by
            have := sum_lengths_le_of_upd S (2 : Fin 15) []; simpa [S1] using this
          exact uMono (uStep hstep (univTM_clean false S1 (by simp [S1, hOut]) _))
            (by simp; omega)
        | cons b tl =>
          let S1 := Function.update (Function.update S (2 : Fin 15) tl) (11 : Fin 15) (b :: S (11 : Fin 15))
          have hstep : univTM.step ⟨some luParseX, v, S⟩ =
              some ⟨some luParseX, (v.1, v.2.1, v.2.2.1, some b), S1⟩ := by
            rw [univTM_step_eq]
            simp only [univM, TM2.stepAux, hU, List.head?_cons, Option.isSome_some, Option.getD_some,
              cond_true, List.tail_cons, Function.update_self, Function.update_idem]
            apply congrArg some; apply ucfg_eq rfl rfl
            intro k; fin_cases k <;> simp [S1]
          have hsum_le : ∑ j : Fin 15, (S1 j).length ≤ ∑ j : Fin 15, (S j).length := by
            have hle : ∀ j : Fin 15, (S1 j).length + (if j = (2 : Fin 15) then 2 else 0) =
                (S j).length + (if j = (11 : Fin 15) then 1 else 0) := by
              intro j
              by_cases hj1 : j = (11 : Fin 15)
              · subst hj1; simp [S1]
              · by_cases hj2 : j = (2 : Fin 15)
                · subst hj2; simp [S1, hj1, hU]
                · simp [S1, hj1, hj2]
            have hsum := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl (fun j _ => hle j)
            simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum
            omega
          have hrec := ih tl (by simp at hl; omega) S1 (v.1, v.2.1, v.2.2.1, some b)
            (by simp [S1]) (by simp [S1, hOut])
          simp only [undelimit]
          cases hu : undelimit tl with
          | none =>
            simp only [hu, Option.map_none] at hrec ⊢
            exact uMono (uStep hstep hrec) (by simp; omega)
          | some p =>
            rcases p with ⟨x, rest⟩
            simp only [hu, Option.map_some] at hrec ⊢
            refine uCast (uStep hstep hrec) ?_ rfl
            apply congrArg some; apply ucfg_eq rfl rfl
            intro k
            by_cases h1 : k = (11 : Fin 15)
            · subst h1; simp [S1, List.reverse_cons, List.append_assoc]
            · by_cases h2 : k = (2 : Fin 15)
              · subst h2; simp [S1, h1]
              · simp [S1, h1, h2]

/- Phase 2 runners: `checkW`, `buildEW_X`, `buildEW_W`, `initCopyK0`, `initMem` -/

private def univTM_checkW :
    ∀ (w : List Bool) (W : ℕ) (S : UStk) (v : Univσ),
      S (3 : Fin 15) = w → S (11 : Fin 15) = List.replicate W true → S (1 : Fin 15) = [] →
      if w.length ≤ W then
        EvalsToInTime univTM.step ⟨some luCheckW, v, S⟩
          (some ⟨some luDrainWLim, (v.1, v.2.1, v.2.2.1, none),
            Function.update (Function.update (Function.update S (3 : Fin 15) []) (11 : Fin 15)
              (List.replicate (W - w.length) true)) (7 : Fin 15) (w.reverse ++ S (7 : Fin 15))⟩)
          (w.length + 1)
      else
        EvalsToInTime univTM.step ⟨some luCheckW, v, S⟩
          (some (haltList univTM [false]))
          ((∑ j : Fin 15, (S j).length) + w.length + 16) := by
  intro w
  induction w with
  | nil =>
    intro W S v hW hSym _hOut
    simp only [List.length_nil, Nat.zero_le, ↓reduceIte, Nat.sub_zero]
    refine uStep ?_ (EvalsToInTime.refl _ _)
    rw [univTM_step_eq]
    simp only [univM, TM2.stepAux, hW, List.head?_nil, Option.isSome_none,
      cond_false, List.tail_nil]
    apply congrArg some; apply ucfg_eq rfl rfl
    intro k
    by_cases h1 : k = (7 : Fin 15)
    · subst h1; simp
    · by_cases h2 : k = (11 : Fin 15)
      · subst h2; simp [h1, hSym]
      · by_cases h3 : k = (3 : Fin 15)
        · subst h3; simp [h1, h2]
        · simp [h1, h2, h3]
  | cons b tl ih =>
    intro W S v hW hSym hOut
    cases W with
    | zero =>
      simp
      let S1 := Function.update (Function.update S (3 : Fin 15) tl) (7 : Fin 15) (b :: S (7 : Fin 15))
      have hstep : univTM.step ⟨some luCheckW, v, S⟩ =
          some ⟨some (luClean false 0), (v.1, v.2.1, v.2.2.1, none), S1⟩ := by
        rw [univTM_step_eq]
        simp only [univM, TM2.stepAux, hW, List.head?_cons, Option.isSome_some, Option.getD_some,
          cond_true, List.tail_cons, Function.update_of_ne (by decide : (11 : Fin 15) ≠ (7 : Fin 15)),
          Function.update_of_ne (by decide : (11 : Fin 15) ≠ (3 : Fin 15)), hSym, List.replicate_zero,
          List.head?_nil, Option.isSome_none, cond_false, List.tail_nil]
        apply congrArg some; apply ucfg_eq rfl rfl
        intro k
        by_cases h1 : k = (11 : Fin 15)
        · subst h1; simp [S1, hSym]
        · simp [S1, h1]
      have hsum := sum_lengths_eq_of_move (by decide : (3 : Fin 15) ≠ (7 : Fin 15)) S b tl hW
      exact uMono (uStep hstep (univTM_clean false S1 (by simp [S1, hOut]) _))
        (by rw [hsum]; omega)
    | succ W =>
      let S1 := Function.update (Function.update (Function.update S (3 : Fin 15) tl) (7 : Fin 15) (b :: S (7 : Fin 15)))
        (11 : Fin 15) (List.replicate W true)
      have hstep : univTM.step ⟨some luCheckW, v, S⟩ =
          some ⟨some luCheckW, (v.1, v.2.1, v.2.2.1, some true), S1⟩ := by
        rw [univTM_step_eq]
        simp only [univM, TM2.stepAux, hW, List.head?_cons, Option.isSome_some, Option.getD_some,
          cond_true, List.tail_cons, Function.update_of_ne (by decide : (7 : Fin 15) ≠ (3 : Fin 15)),
          Function.update_of_ne (by decide : (11 : Fin 15) ≠ (7 : Fin 15)),
          Function.update_of_ne (by decide : (11 : Fin 15) ≠ (3 : Fin 15)), hSym, List.replicate_succ]
        rfl
      have hrec := ih W S1 (v.1, v.2.1, v.2.2.1, some true)
        (by simp [S1]) (by simp [S1]) (by simp [S1, hOut])
      by_cases hle : tl.length ≤ W
      · have hle' : (b :: tl).length ≤ W + 1 := by simp; omega
        simp only [hle, hle', ↓reduceIte] at hrec ⊢
        refine uCast (uStep hstep hrec) ?_ rfl
        apply congrArg some; apply ucfg_eq rfl rfl
        intro k
        by_cases h1 : k = (7 : Fin 15)
        · subst h1; simp [S1, List.reverse_cons, List.append_assoc]
        · by_cases h2 : k = (11 : Fin 15)
          · subst h2; simp [S1, h1]
          · by_cases h3 : k = (3 : Fin 15)
            · subst h3; simp [S1, h1, h2]
            · simp [S1, h1, h2, h3]
      · have hle' : ¬((b :: tl).length ≤ W + 1) := by simp; omega
        simp only [hle, hle', ↓reduceIte] at hrec ⊢
        have hsum_le : ∑ j : Fin 15, (S1 j).length ≤ ∑ j : Fin 15, (S j).length := by
          have h1 := sum_lengths_eq_of_move (by decide : (3 : Fin 15) ≠ (7 : Fin 15)) S b tl hW
          have hle_j : ∀ j : Fin 15, (S1 j).length ≤
              (Function.update (Function.update S (3 : Fin 15) tl) (7 : Fin 15) (b :: S (7 : Fin 15)) j).length := by
            intro j; by_cases hj : j = (11 : Fin 15)
            · subst hj; simp [S1, hSym]
            · simp [S1, hj]
          exact le_trans (Finset.sum_le_sum (fun j _ => hle_j j)) (le_of_eq h1)
        exact uMono (uStep hstep hrec) (by simp; omega)

private def univTM_buildEW_X :
    ∀ (x : List Bool) (S : UStk) (v : Univσ),
      S (12 : Fin 15) = x →
      EvalsToInTime univTM.step ⟨some luBuildEW_X, v, S⟩
        (some ⟨some luBuildEW_W, (v.1, v.2.1, v.2.2.1, none),
          Function.update (Function.update S (12 : Fin 15) []) (7 : Fin 15)
            ((delimit (bitEncode x)).reverse ++ S (7 : Fin 15))⟩)
        (x.length + 1) := by
  intro x
  induction x with
  | nil =>
    intro S v hX
    refine uStep ?_ (EvalsToInTime.refl _ _)
    rw [univTM_step_eq]
    simp only [univM, TM2.stepAux, hX, List.head?_nil, Option.isSome_none,
      cond_false, List.tail_nil]
    apply congrArg some; apply ucfg_eq rfl rfl
    intro k
    by_cases h1 : k = (7 : Fin 15)
    · subst h1; simp [bitEncode_listBool_eq, delimit]
    · by_cases h2 : k = (12 : Fin 15)
      · subst h2; simp [h1]
      · simp [h1, h2]
  | cons b tl ih =>
    intro S v hX
    let S1 := Function.update (Function.update S (12 : Fin 15) tl) (7 : Fin 15)
      (false :: true :: b :: true :: true :: true :: S (7 : Fin 15))
    have hstep : univTM.step ⟨some luBuildEW_X, v, S⟩ =
        some ⟨some luBuildEW_X, (v.1, v.2.1, v.2.2.1, some b), S1⟩ := by
      rw [univTM_step_eq]
      simp only [univM, TM2.stepAux, hX, List.head?_cons, Option.isSome_some, Option.getD_some,
        cond_true, List.tail_cons, Function.update_self, Function.update_idem,
        Function.update_of_ne (by decide : (7 : Fin 15) ≠ (12 : Fin 15))]
      rfl
    have hrest := ih S1 (v.1, v.2.1, v.2.2.1, some b) (by simp [S1])
    refine uCast (uStep hstep hrest) ?_ rfl
    apply congrArg some; apply ucfg_eq rfl rfl
    intro k
    by_cases h1 : k = (7 : Fin 15)
    · subst h1
      have hdel : delimit (bitEncode (b :: tl)) =
          true :: true :: true :: b :: true :: false :: delimit (bitEncode tl) := by
        simp [bitEncode_listBool_eq, delimit]
      simp [S1, hdel, List.reverse_cons, List.append_assoc]
    · by_cases h2 : k = (12 : Fin 15)
      · subst h2; simp [S1, h1]
      · simp [S1, h1, h2]

private def univTM_buildEW_W :
    ∀ (w : List Bool) (S : UStk) (v : Univσ),
      S (3 : Fin 15) = w →
      EvalsToInTime univTM.step ⟨some luBuildEW_W, v, S⟩
        (some ⟨some luInitMem, (v.1, v.2.1, v.2.2.1, none),
          Function.update (Function.update S (3 : Fin 15) []) (7 : Fin 15)
            ((bitEncode w).reverse ++ S (7 : Fin 15))⟩)
        (w.length + 1) := by
  intro w
  induction w with
  | nil =>
    intro S v hW
    refine uStep ?_ (EvalsToInTime.refl _ _)
    rw [univTM_step_eq]
    simp only [univM, TM2.stepAux, hW, List.head?_nil, Option.isSome_none,
      cond_false, List.tail_nil]
    apply congrArg some; apply ucfg_eq rfl rfl
    intro k
    by_cases h1 : k = (7 : Fin 15)
    · subst h1; simp [bitEncode_listBool_eq]
    · by_cases h2 : k = (3 : Fin 15)
      · subst h2; simp [h1]
      · simp [h1, h2]
  | cons b tl ih =>
    intro S v hW
    let S1 := Function.update (Function.update S (3 : Fin 15) tl) (7 : Fin 15) (false :: b :: true :: S (7 : Fin 15))
    have hstep : univTM.step ⟨some luBuildEW_W, v, S⟩ =
        some ⟨some luBuildEW_W, (v.1, v.2.1, v.2.2.1, some b), S1⟩ := by
      rw [univTM_step_eq]
      simp only [univM, TM2.stepAux, hW, List.head?_cons, Option.isSome_some, Option.getD_some,
        cond_true, List.tail_cons, Function.update_self, Function.update_idem,
        Function.update_of_ne (by decide : (7 : Fin 15) ≠ (3 : Fin 15))]
      rfl
    have hrest := ih S1 (v.1, v.2.1, v.2.2.1, some b) (by simp [S1])
    refine uCast (uStep hstep hrest) ?_ rfl
    apply congrArg some; apply ucfg_eq rfl rfl
    intro k
    by_cases h1 : k = (7 : Fin 15)
    · subst h1
      have hbe : bitEncode (b :: tl) = true :: b :: false :: bitEncode tl := by
        simp [bitEncode_listBool_eq]
      simp [S1, hbe, List.reverse_cons, List.append_assoc]
    · by_cases h2 : k = (3 : Fin 15)
      · subst h2; simp [S1, h1]
      · simp [S1, h1, h2]

private def univTM_initCopyK0 :
    ∀ (k0 : ℕ) (S : UStk) (v : Univσ),
      S (8 : Fin 15) = List.replicate k0 true →
      EvalsToInTime univTM.step ⟨some luInitCopyK0, v, S⟩
        (some ⟨some luInitRestK0, (v.1, v.2.1, v.2.2.1, none),
          Function.update (Function.update (Function.update S (8 : Fin 15) [])
            (6 : Fin 15) (List.replicate k0 true ++ S (6 : Fin 15)))
            (14 : Fin 15) (List.replicate k0 true ++ S (14 : Fin 15))⟩)
        (k0 + 1) := by
  intro k0
  induction k0 with
  | zero =>
    intro S v hPC
    refine uStep ?_ (EvalsToInTime.refl _ _)
    rw [univTM_step_eq]
    simp only [univM, TM2.stepAux, hPC, List.replicate_zero, List.head?_nil, Option.isSome_none,
      cond_false, List.tail_nil]
    apply congrArg some; apply ucfg_eq rfl rfl
    intro k
    by_cases h1 : k = (14 : Fin 15)
    · subst h1; simp
    · by_cases h2 : k = (6 : Fin 15)
      · subst h2; simp [h1]
      · by_cases h3 : k = (8 : Fin 15)
        · subst h3; simp [h1, h2]
        · simp [h1, h2, h3]
  | succ k0 ih =>
    intro S v hPC
    let S1 := Function.update (Function.update (Function.update S (8 : Fin 15) (List.replicate k0 true))
      (6 : Fin 15) (true :: S (6 : Fin 15))) (14 : Fin 15) (true :: S (14 : Fin 15))
    have hstep : univTM.step ⟨some luInitCopyK0, v, S⟩ =
        some ⟨some luInitCopyK0, (v.1, v.2.1, v.2.2.1, some true), S1⟩ := by
      rw [univTM_step_eq]
      simp only [univM, TM2.stepAux, hPC, List.replicate_succ, List.head?_cons, Option.isSome_some,
        cond_true, List.tail_cons, Function.update_of_ne (by decide : (6 : Fin 15) ≠ (8 : Fin 15)),
        Function.update_of_ne (by decide : (14 : Fin 15) ≠ (6 : Fin 15)), Function.update_of_ne (by decide : (14 : Fin 15) ≠ (8 : Fin 15))]
      rfl
    have hrest := ih S1 (v.1, v.2.1, v.2.2.1, some true) (by simp [S1])
    refine uCast (uStep hstep hrest) ?_ rfl
    apply congrArg some; apply ucfg_eq rfl rfl
    intro k
    by_cases h1 : k = (14 : Fin 15)
    · subst h1; simp [S1, List.replicate_succ', List.append_assoc]
    · by_cases h2 : k = (6 : Fin 15)
      · subst h2; simp [S1, h1, List.replicate_succ', List.append_assoc]
      · by_cases h3 : k = (8 : Fin 15)
        · subst h3; simp [S1, h1, h2]
        · simp [S1, h1, h2, h3]

private def univTM_initMem (k0 : ℕ) :
    ∀ (bits : List Bool) (S : UStk) (v : Univσ),
      S (7 : Fin 15) = bits → S (8 : Fin 15) = List.replicate k0 true → S (14 : Fin 15) = [] →
      EvalsToInTime univTM.step ⟨some luInitMem, v, S⟩
        (some ⟨some luClearK0, (v.1, v.2.1, v.2.2.1, none),
          Function.update (Function.update S (7 : Fin 15) []) (6 : Fin 15)
            (encMem (initFlatMem k0 bits.reverse) ++ S (6 : Fin 15))⟩)
        (bits.length * (2 * k0 + 3) + 1) := by
  intro bits
  induction bits with
  | nil =>
    intro S v hMB _hPC _hTmp
    simp only [List.length_nil, zero_mul, zero_add]
    refine uStep ?_ (EvalsToInTime.refl _ _)
    rw [univTM_step_eq]
    simp only [univM, TM2.stepAux, hMB, List.head?_nil, Option.isSome_none,
      cond_false, List.tail_nil]
    apply congrArg some; apply ucfg_eq rfl rfl
    intro k
    by_cases h1 : k = (6 : Fin 15)
    · subst h1; simp [initFlatMem, encMem]
    · by_cases h2 : k = (7 : Fin 15)
      · subst h2; simp [h1]
      · simp [h1, h2]
  | cons b tl ih =>
    intro S v hMB hPC hTmp
    let S1 := Function.update (Function.update S (7 : Fin 15) tl) (6 : Fin 15)
      (false :: encU (if b then 2 else 1) ++ S (6 : Fin 15))
    have hstep : univTM.step ⟨some luInitMem, v, S⟩ =
        some ⟨some luInitCopyK0, (v.1, v.2.1, v.2.2.1, some b), S1⟩ := by
      rw [univTM_step_eq]
      cases b <;>
      · simp only [univM, TM2.stepAux, hMB, List.head?_cons, Option.isSome_some, Option.getD_some,
          cond_true, cond_false, List.tail_cons,
          Function.update_self, Function.update_idem, Function.update_of_ne (by decide : (6 : Fin 15) ≠ (7 : Fin 15))]
        apply congrArg some; apply ucfg_eq rfl rfl
        intro k; fin_cases k <;> simp [S1, encU]
    have hcopy := univTM_initCopyK0 k0 S1 (v.1, v.2.1, v.2.2.1, some b) (by simp [S1, hPC])
    let S2 := Function.update (Function.update (Function.update S1 (8 : Fin 15) [])
      (6 : Fin 15) (List.replicate k0 true ++ S1 (6 : Fin 15))) (14 : Fin 15) (List.replicate k0 true ++ S1 (14 : Fin 15))
    have hrestK0 := run_moveStk (by decide : (14 : Fin 15) ≠ (8 : Fin 15)) (selfL := luInitRestK0) (nextL := luInitMem)
      rfl (List.replicate k0 true) S2 (v.1, v.2.1, v.2.2.1, none) (by simp [S2, S1, hTmp])
    let S3 := Function.update (Function.update S (7 : Fin 15) tl) (6 : Fin 15)
      (encU k0 ++ encU (if b then 2 else 1) ++ S (6 : Fin 15))
    have hS3_eq : Function.update (Function.update S2 (14 : Fin 15) []) (8 : Fin 15)
        ((List.replicate k0 true).reverse ++ S2 (8 : Fin 15)) = S3 := by
      funext k
      by_cases h1 : k = (8 : Fin 15)
      · subst h1; simp [S2, S3, hPC]
      · by_cases h2 : k = (14 : Fin 15)
        · subst h2; simp [S2, S3, h1, hTmp]
        · by_cases h3 : k = (6 : Fin 15)
          · subst h3; simp [S2, S1, S3, h1, h2, encU, List.append_assoc]
          · by_cases h4 : k = (7 : Fin 15)
            · subst h4; simp [S2, S1, S3, h1, h2, h3]
            · simp [S2, S1, S3, h1, h2, h3, h4]
    have hrestK0' : EvalsToInTime univTM.step
        ⟨some luInitRestK0, (v.1, v.2.1, v.2.2.1, none), S2⟩
        (some ⟨some luInitMem, (v.1, v.2.1, v.2.2.1, none), S3⟩)
        (k0 + 1) :=
      uCast hrestK0 (by rw [hS3_eq]) (by simp)
    have hrec := ih S3 (v.1, v.2.1, v.2.2.1, none) (by simp [S3]) (by simp [S3, hPC]) (by simp [S3, hTmp])
    have hfull := uStep hstep (uTrans hcopy (uTrans hrestK0' hrec))
    refine uCast hfull ?_ (by simp; ring)
    apply congrArg some; apply ucfg_eq rfl rfl
    intro k
    by_cases h1 : k = (6 : Fin 15)
    · subst h1
      have him : initFlatMem k0 (tl.reverse ++ [b]) =
          initFlatMem k0 tl.reverse ++ [(k0, if b then 2 else 1)] := by
        simp [initFlatMem]
      simp [S3, List.reverse_cons, him, encMem_append, encMem, List.append_assoc]
    · by_cases h2 : k = (7 : Fin 15)
      · subst h2; simp [S3, h1]
      · simp [S3, h1, h2]


/-
Part 3c: Phases 3–4 (Simulation loop `univTM_fetch`, `univTM_scanMem`, `univTM_execStep`,
`univTM_simRun`, `univTM_finalScan`) and main theorem `isPolyTime_evalUniversal`.
(Appended inside `section UnivMachine` after `np_part3b_univ.lean`.)
-/

/- Helper: `encProg` splitting & field bounds -/

private lemma encProg_append_drop (prog : List Instr) (n : ℕ) :
    encProg prog = ((prog.take n).map encInstr).flatten ++ encProg (prog.drop n) := by
  calc encProg prog = encProg (prog.take n ++ prog.drop n) := by rw [List.take_append_drop]
    _ = ((prog.take n).map encInstr).flatten ++ encProg (prog.drop n) := by
      simp only [encProg, List.map_append, List.flatten_append, List.append_assoc]

private lemma encInstr_field_bounds (i : Instr) :
    i.k + i.sym + i.yesNext + i.noNext + 8 = (encInstr i).length := by
  simp [encInstr, encU]; omega

private lemma mem_prog_field_bounds {prog : List Instr} {i : Instr} (hi : i ∈ prog) :
    (encInstr i).length ≤ (encProg prog).length := by
  induction prog with
  | nil => simp at hi
  | cons hd tl ih =>
    simp only [encProg, List.map_cons, List.flatten_cons, List.length_append] at ih ⊢
    rcases List.mem_cons.mp hi with rfl | htl
    · omega
    · have := ih htl; omega

private lemma getElem?_prog_bounds {prog : List Instr} {pc : ℕ} {i : Instr}
    (h : prog[pc]? = some i) :
    i.k + i.sym + i.yesNext + i.noNext + 8 ≤ (encProg prog).length := by
  have hmem : i ∈ prog := List.mem_of_getElem? h
  have := mem_prog_field_bounds hmem
  have := encInstr_field_bounds i
  omega

/- Phase 3a: Fetch `prog[pc]?` (`univTM_fetchSkip`, `univTM_fetchRead`, `univTM_fetch`) -/

private def univTM_fetchSkip :
    ∀ (rem : ℕ) (restProg : List Instr) (S : UStk) (v : Univσ),
      S (8 : Fin 15) = List.replicate rem true →
      S (4 : Fin 15) = encProg restProg →
      S (14 : Fin 15) = [] → S (1 : Fin 15) = [] →
      match restProg.drop rem with
      | [] =>
        Σ' (S' : UStk) (v' : Univσ),
          PLift (S' (6 : Fin 15) = S (6 : Fin 15) ∧ S' (9 : Fin 15) = S (9 : Fin 15) ∧ S' (10 : Fin 15) = S (10 : Fin 15) ∧ S' (14 : Fin 15) = [] ∧ S' (1 : Fin 15) = [] ∧
            ∑ j : Fin 15, (S' j).length ≤ ∑ j : Fin 15, (S j).length) ×
          EvalsToInTime univTM.step ⟨some luFetchSkip, v, S⟩
            (some ⟨some luFinalScan, v', S'⟩) ((encProg restProg).length + rem + 2)
      | i :: ps =>
        EvalsToInTime univTM.step ⟨some luFetchSkip, v, S⟩
          (some ⟨some luFetchRead, (v.1, v.2.1, v.2.2.1, none),
            Function.update (Function.update (Function.update S (8 : Fin 15) [])
              (4 : Fin 15) (encProg (i :: ps)))
              (5 : Fin 15) ((((restProg.take rem).map encInstr).flatten).reverse ++ S (5 : Fin 15))⟩)
          ((encProg restProg).length + 1) := by
  intro rem
  induction rem with
  | zero =>
    intro restProg S v hPC hProg hTmp hOut
    cases restProg with
    | nil =>
      let S1 := Function.update (Function.update S (4 : Fin 15) []) (5 : Fin 15) (false :: S (5 : Fin 15))
      refine ⟨S1, (v.1, v.2.1, v.2.2.1, some false), ⟨⟨by simp [S1], by simp [S1], by simp [S1],
        by simp [S1, hTmp], by simp [S1, hOut], ?_⟩⟩, ?_⟩
      · exact le_of_eq (sum_lengths_eq_of_move (by decide : (4 : Fin 15) ≠ (5 : Fin 15)) S false [] hProg)
      · have hstep1 : univTM.step ⟨some luFetchSkip, v, S⟩ =
            some ⟨some luFetchRead, (v.1, v.2.1, v.2.2.1, none), S⟩ := by
          rw [univTM_step_eq]
          simp only [univM, TM2.stepAux, hPC, List.replicate_zero, List.head?_nil,
            Option.isSome_none, cond_false, List.tail_nil]
          apply congrArg some; apply ucfg_eq rfl rfl
          intro k; by_cases hk : k = (8 : Fin 15) <;> simp [hk, hPC]
        have hstep2 : univTM.step ⟨some luFetchRead, (v.1, v.2.1, v.2.2.1, none), S⟩ =
            some ⟨some luFinalScan, (v.1, v.2.1, v.2.2.1, some false), S1⟩ := by
          rw [univTM_step_eq]
          have hP : S (4 : Fin 15) = [false] := hProg
          simp only [univM, TM2.stepAux, hP, List.head?_cons, Option.getD_some, cond_false,
            List.tail_cons]
          apply congrArg some; apply ucfg_eq rfl rfl
          intro k; fin_cases k <;> simp [S1]
        exact uMono (uStep hstep1 (uStep hstep2 (EvalsToInTime.refl _ _))) (by simp [encProg])
    | cons i ps =>
      refine uMono (uStep ?_ (EvalsToInTime.refl _ _)) (by simp [encProg])
      rw [univTM_step_eq]
      simp only [univM, TM2.stepAux, hPC, List.replicate_zero, List.head?_nil,
        Option.isSome_none, cond_false, List.tail_nil]
      apply congrArg some; apply ucfg_eq rfl rfl
      intro k
      by_cases h1 : k = (5 : Fin 15)
      · subst h1; simp
      · by_cases h2 : k = (4 : Fin 15)
        · subst h2; simp [h1, hProg]
        · by_cases h3 : k = (8 : Fin 15)
          · subst h3; simp [h1, h2]
          · simp [h1, h2, h3]
  | succ rem ih =>
    intro restProg S v hPC hProg hTmp hOut
    cases restProg with
    | nil =>
      let S1 := Function.update (Function.update (Function.update S (8 : Fin 15) (List.replicate rem true))
        (4 : Fin 15) []) (5 : Fin 15) (false :: S (5 : Fin 15))
      refine ⟨S1, (v.1, v.2.1, v.2.2.1, some false),
        ⟨⟨by simp [S1], by simp [S1], by simp [S1], by simp [S1, hTmp], by simp [S1, hOut], ?_⟩⟩, ?_⟩
      · have h1 := sum_lengths_eq_of_move (by decide : (4 : Fin 15) ≠ (5 : Fin 15)) S false [] hProg
        have hle : ∀ j : Fin 15, (S1 j).length ≤
            (Function.update (Function.update S (4 : Fin 15) []) (5 : Fin 15) (false :: S (5 : Fin 15)) j).length := by
          intro j
          by_cases h1' : j = (5 : Fin 15)
          · subst h1'; simp [S1]
          · by_cases h2' : j = (4 : Fin 15)
            · subst h2'; simp [S1, h1']
            · by_cases h3' : j = (8 : Fin 15)
              · subst h3'; simp [S1, h1', h2', hPC]
              · simp [S1, h1', h2', h3']
        exact le_trans (Finset.sum_le_sum (fun j _ => hle j)) (le_of_eq h1)
      · refine uMono (uStep ?_ (EvalsToInTime.refl _ _)) (by omega)
        rw [univTM_step_eq]
        have hP : S (4 : Fin 15) = [false] := hProg
        simp only [univM, TM2.stepAux, hPC, List.replicate_succ, List.head?_cons, Option.isSome_some,
          cond_true, List.tail_cons, Function.update_of_ne (by decide : (4 : Fin 15) ≠ (8 : Fin 15)), hP,
          Option.getD_some, cond_false, Function.update_of_ne (by decide : (5 : Fin 15) ≠ (4 : Fin 15)),
          Function.update_of_ne (by decide : (5 : Fin 15) ≠ (8 : Fin 15))]
        rfl
    | cons i ps =>
      let r3 := encU i.k ++ encU i.sym ++ encU i.yesNext ++ encU i.noNext ++ encProg ps
      let S1 := Function.update (Function.update (Function.update S (8 : Fin 15) (List.replicate rem true))
        (4 : Fin 15) r3) (5 : Fin 15) ([true, i.isHalt, i.isPush, i.keep].reverse ++ S (5 : Fin 15))
      have hP' : S (4 : Fin 15) = true :: i.isHalt :: i.isPush :: i.keep :: r3 := by
        simpa [encProg, encInstr, r3, List.append_assoc] using hProg
      have hstep : univTM.step ⟨some luFetchSkip, v, S⟩ =
          some ⟨some luSkipU0, (v.1, v.2.1, v.2.2.1, some i.keep), S1⟩ := by
        rw [univTM_step_eq]
        simp only [univM, TM2.stepAux, hPC, List.replicate_succ, List.head?_cons, Option.isSome_some,
          cond_true, List.tail_cons, Function.update_of_ne (by decide : (4 : Fin 15) ≠ (8 : Fin 15)), hP',
          Option.getD_some, Function.update_self,
          Function.update_of_ne (by decide : (5 : Fin 15) ≠ (4 : Fin 15)),
          Function.update_of_ne (by decide : (5 : Fin 15) ≠ (8 : Fin 15)),
          Function.update_of_ne (by decide : (4 : Fin 15) ≠ (5 : Fin 15))]
        apply congrArg some; apply ucfg_eq rfl rfl
        intro k; fin_cases k <;> simp [S1]
      have hU0 := run_skipUCopy (by decide : (4 : Fin 15) ≠ (5 : Fin 15)) (selfL := luSkipU0) (nextL := luSkipU1)
        rfl i.k (encU i.sym ++ encU i.yesNext ++ encU i.noNext ++ encProg ps) S1 (v.1, v.2.1, v.2.2.1, some i.keep)
        (by simp [S1, r3, List.append_assoc])
      let S2 := Function.update (Function.update S1 (4 : Fin 15) (encU i.sym ++ encU i.yesNext ++ encU i.noNext ++ encProg ps))
        (5 : Fin 15) ((encU i.k).reverse ++ S1 (5 : Fin 15))
      have hU1 := run_skipUCopy (by decide : (4 : Fin 15) ≠ (5 : Fin 15)) (selfL := luSkipU1) (nextL := luSkipU2)
        rfl i.sym (encU i.yesNext ++ encU i.noNext ++ encProg ps) S2 (v.1, v.2.1, v.2.2.1, some false)
        (by simp [S2, List.append_assoc])
      let S3 := Function.update (Function.update S2 (4 : Fin 15) (encU i.yesNext ++ encU i.noNext ++ encProg ps))
        (5 : Fin 15) ((encU i.sym).reverse ++ S2 (5 : Fin 15))
      have hU2 := run_skipUCopy (by decide : (4 : Fin 15) ≠ (5 : Fin 15)) (selfL := luSkipU2) (nextL := luSkipU3)
        rfl i.yesNext (encU i.noNext ++ encProg ps) S3 (v.1, v.2.1, v.2.2.1, some false)
        (by simp [S3, List.append_assoc])
      let S4 := Function.update (Function.update S3 (4 : Fin 15) (encU i.noNext ++ encProg ps))
        (5 : Fin 15) ((encU i.yesNext).reverse ++ S3 (5 : Fin 15))
      have hU3 := run_skipUCopy (by decide : (4 : Fin 15) ≠ (5 : Fin 15)) (selfL := luSkipU3) (nextL := luFetchSkip)
        rfl i.noNext (encProg ps) S4 (v.1, v.2.1, v.2.2.1, some false) (by simp [S4])
      let S5 := Function.update (Function.update S4 (4 : Fin 15) (encProg ps))
        (5 : Fin 15) ((encU i.noNext).reverse ++ S4 (5 : Fin 15))
      have hS5_eq : S5 = Function.update (Function.update (Function.update S (8 : Fin 15) (List.replicate rem true))
          (4 : Fin 15) (encProg ps)) (5 : Fin 15) ((encInstr i).reverse ++ S (5 : Fin 15)) := by
        funext k
        by_cases h1 : k = (5 : Fin 15)
        · subst h1; simp [S5, S4, S3, S2, S1, encInstr, List.reverse_append,
            List.append_assoc]
        · by_cases h2 : k = (4 : Fin 15)
          · subst h2; simp [S5, S4, S3, S2, S1, h1]
          · by_cases h3 : k = (8 : Fin 15)
            · subst h3; simp [S5, S4, S3, S2, S1, h1, h2]
            · simp [S5, S4, S3, S2, S1, h1, h2, h3]
      have h0123 := uStep hstep (uTrans hU0 (uTrans hU1 (uTrans hU2 hU3)))
      have hrec := ih ps S5 (v.1, v.2.1, v.2.2.1, some false)
        (by rw [hS5_eq]; simp)
        (by rw [hS5_eq]; simp)
        (by rw [hS5_eq]; simp [hTmp])
        (by rw [hS5_eq]; simp [hOut])
      have hlen_i : (i.k + 1 + (i.sym + 1 + (i.yesNext + 1 + (i.noNext + 1))) + 1) ≤ (encInstr i).length := by
        have := encInstr_field_bounds i; omega
      have hlen_p : (encProg (i :: ps)).length = (encInstr i).length + (encProg ps).length := by
        simp [encProg]
      have hS5_sum : ∑ j : Fin 15, (S5 j).length ≤ ∑ j : Fin 15, (S j).length := by
        rw [hS5_eq]
        have h1 := sum_lengths_eq_of_move_list (by decide : (4 : Fin 15) ≠ (5 : Fin 15)) S (encInstr i) (encProg ps)
          (by simpa [encProg, List.append_assoc] using hProg)
        have hle : ∀ j : Fin 15,
            (Function.update (Function.update (Function.update S (8 : Fin 15) (List.replicate rem true))
              (4 : Fin 15) (encProg ps)) (5 : Fin 15) ((encInstr i).reverse ++ S (5 : Fin 15)) j).length ≤
            (Function.update (Function.update S (4 : Fin 15) (encProg ps)) (5 : Fin 15)
              ((encInstr i).reverse ++ S (5 : Fin 15)) j).length := by
          intro j
          by_cases h1' : j = (5 : Fin 15)
          · subst h1'; simp
          · by_cases h2' : j = (4 : Fin 15)
            · subst h2'; simp [h1']
            · by_cases h3' : j = (8 : Fin 15)
              · subst h3'; simp [h1', h2', hPC]
              · simp [h1', h2', h3']
        exact le_trans (Finset.sum_le_sum (fun j _ => hle j)) (le_of_eq h1)
      simp only [List.drop_succ_cons]
      cases hdrop : ps.drop rem with
      | nil =>
        simp only [hdrop] at hrec ⊢
        rcases hrec with ⟨S', v', ⟨⟨hM, hK1, hAcc, hT', hO', hSum⟩⟩, hEval⟩
        refine ⟨S', v', ⟨⟨by rw [hM, hS5_eq]; simp, by rw [hK1, hS5_eq]; simp,
          by rw [hAcc, hS5_eq]; simp, hT', hO', le_trans hSum hS5_sum⟩⟩, ?_⟩
        exact uMono (uTrans h0123 hEval) (by omega)
      | cons i' ps' =>
        simp only [hdrop] at hrec ⊢
        refine uMono (uCast (uTrans h0123 hrec) ?_ rfl) (by omega)
        apply congrArg some; apply ucfg_eq rfl rfl
        intro k
        by_cases h1 : k = (5 : Fin 15)
        · subst h1
          rw [hS5_eq]
          simp [List.reverse_append, List.append_assoc]
        · by_cases h2 : k = (4 : Fin 15)
          · subst h2; simp [h1]
          · by_cases h3 : k = (8 : Fin 15)
            · subst h3; simp [h1, h2]
            · rw [hS5_eq]; simp [h1, h2, h3]

private def univTM_fetchRead (prog : List Instr) (pc : ℕ) (i : Instr) (ps : List Instr)
    (hdrop : prog.drop pc = i :: ps) (S : UStk) (v : Univσ)
    (hProg : S (4 : Fin 15) = encProg (i :: ps))
    (hPB : S (5 : Fin 15) = (((prog.take pc).map encInstr).flatten).reverse)
    (hW : S (3 : Fin 15) = []) (hSym : S (11 : Fin 15) = []) (hYn : S (12 : Fin 15) = []) (hNn : S (13 : Fin 15) = []) :
    EvalsToInTime univTM.step ⟨some luFetchRead, v, S⟩
      (some ⟨some luDispatch, (i.isHalt, i.isPush, i.keep, none),
        Function.update (Function.update (Function.update (Function.update
          (Function.update (Function.update S (4 : Fin 15) (encProg prog)) (5 : Fin 15) [])
          (3 : Fin 15) (List.replicate i.k true)) (11 : Fin 15) (List.replicate i.sym true))
          (12 : Fin 15) (List.replicate i.yesNext true)) (13 : Fin 15) (List.replicate i.noNext true)⟩)
      (2 * (encProg prog).length + 2) := by
  let r3 := encU i.k ++ encU i.sym ++ encU i.yesNext ++ encU i.noNext ++ encProg ps
  have hP' : S (4 : Fin 15) = true :: i.isHalt :: i.isPush :: i.keep :: r3 := by
    simpa [encProg, encInstr, r3, List.append_assoc] using hProg
  let S1 := Function.update (Function.update S (4 : Fin 15) r3) (5 : Fin 15)
    ([true, i.isHalt, i.isPush, i.keep].reverse ++ S (5 : Fin 15))
  have hstep : univTM.step ⟨some luFetchRead, v, S⟩ =
      some ⟨some luReadU0, (i.isHalt, i.isPush, i.keep, some i.keep), S1⟩ := by
    rw [univTM_step_eq]
    simp only [univM, TM2.stepAux, hP', List.head?_cons, Option.getD_some, cond_true, List.tail_cons,
      Function.update_self,
      Function.update_of_ne (by decide : (4 : Fin 15) ≠ (5 : Fin 15)),
      Function.update_of_ne (by decide : (5 : Fin 15) ≠ (4 : Fin 15))]
    apply congrArg some; apply ucfg_eq rfl rfl
    intro k; fin_cases k <;> simp [S1]
  have hU0 := run_readUCopy (by decide : (4 : Fin 15) ≠ (5 : Fin 15)) (by decide : (4 : Fin 15) ≠ (3 : Fin 15))
    (by decide : (5 : Fin 15) ≠ (3 : Fin 15)) (selfL := luReadU0) (nextL := luReadU1) rfl
    i.k (encU i.sym ++ encU i.yesNext ++ encU i.noNext ++ encProg ps) S1
    (i.isHalt, i.isPush, i.keep, some i.keep)
    (by simp [S1, r3, List.append_assoc])
  let S2 := Function.update (Function.update (Function.update S1 (4 : Fin 15)
    (encU i.sym ++ encU i.yesNext ++ encU i.noNext ++ encProg ps))
    (5 : Fin 15) ((encU i.k).reverse ++ S1 (5 : Fin 15))) (3 : Fin 15) (List.replicate i.k true ++ S1 (3 : Fin 15))
  have hU1 := run_readUCopy (by decide : (4 : Fin 15) ≠ (5 : Fin 15)) (by decide : (4 : Fin 15) ≠ (11 : Fin 15))
    (by decide : (5 : Fin 15) ≠ (11 : Fin 15)) (selfL := luReadU1) (nextL := luReadU2) rfl
    i.sym (encU i.yesNext ++ encU i.noNext ++ encProg ps) S2
    (i.isHalt, i.isPush, i.keep, some false)
    (by simp [S2, List.append_assoc])
  let S3 := Function.update (Function.update (Function.update S2 (4 : Fin 15)
    (encU i.yesNext ++ encU i.noNext ++ encProg ps))
    (5 : Fin 15) ((encU i.sym).reverse ++ S2 (5 : Fin 15))) (11 : Fin 15) (List.replicate i.sym true ++ S2 (11 : Fin 15))
  have hU2 := run_readUCopy (by decide : (4 : Fin 15) ≠ (5 : Fin 15)) (by decide : (4 : Fin 15) ≠ (12 : Fin 15))
    (by decide : (5 : Fin 15) ≠ (12 : Fin 15)) (selfL := luReadU2) (nextL := luReadU3) rfl
    i.yesNext (encU i.noNext ++ encProg ps) S3
    (i.isHalt, i.isPush, i.keep, some false)
    (by simp [S3, List.append_assoc])
  let S4 := Function.update (Function.update (Function.update S3 (4 : Fin 15) (encU i.noNext ++ encProg ps))
    (5 : Fin 15) ((encU i.yesNext).reverse ++ S3 (5 : Fin 15))) (12 : Fin 15) (List.replicate i.yesNext true ++ S3 (12 : Fin 15))
  have hU3 := run_readUCopy (by decide : (4 : Fin 15) ≠ (5 : Fin 15)) (by decide : (4 : Fin 15) ≠ (13 : Fin 15))
    (by decide : (5 : Fin 15) ≠ (13 : Fin 15)) (selfL := luReadU3) (nextL := luRestProg) rfl
    i.noNext (encProg ps) S4 (i.isHalt, i.isPush, i.keep, some false)
    (by simp [S4])
  let S5 := Function.update (Function.update (Function.update S4 (4 : Fin 15) (encProg ps))
    (5 : Fin 15) ((encU i.noNext).reverse ++ S4 (5 : Fin 15))) (13 : Fin 15) (List.replicate i.noNext true ++ S4 (13 : Fin 15))
  have hS5_pb : S5 (5 : Fin 15) = (((prog.take pc).map encInstr).flatten ++ encInstr i).reverse := by
    simp [S5, S4, S3, S2, S1, hPB, encInstr, List.reverse_append, List.append_assoc]
  have hrest := run_moveStk (by decide : (5 : Fin 15) ≠ (4 : Fin 15)) (selfL := luRestProg) (nextL := luDispatch)
    rfl ((((prog.take pc).map encInstr).flatten ++ encInstr i).reverse) S5
    (i.isHalt, i.isPush, i.keep, some false) hS5_pb
  have hfull := uStep hstep (uTrans hU0 (uTrans hU1 (uTrans hU2 (uTrans hU3 hrest))))
  have henc_split : encProg prog = ((prog.take pc).map encInstr).flatten ++ encInstr i ++ encProg ps := by
    have h1 := encProg_append_drop prog pc
    rw [hdrop] at h1
    simpa [encProg, List.append_assoc] using h1
  have hlen_bound :
      (i.k + 1 + (i.sym + 1 + (i.yesNext + 1 + (i.noNext + 1 +
        (((((prog.take pc).map encInstr).flatten ++ encInstr i).reverse).length + 1)))) + 1) ≤
      2 * (encProg prog).length + 2 := by
    have h1 := encInstr_field_bounds i
    have h2 : (encProg prog).length =
        ((prog.take pc).map encInstr).flatten.length + (encInstr i).length + (encProg ps).length := by
      rw [henc_split]; simp only [List.length_append]
    simp only [List.length_reverse, List.length_append]
    omega
  refine uMono (uCast hfull ?_ rfl) hlen_bound
  apply congrArg some; apply ucfg_eq rfl rfl
  intro k
  by_cases h6 : k = (13 : Fin 15)
  · subst h6; simp [S5, S4, S3, S2, S1, hNn]
  · by_cases h5 : k = (12 : Fin 15)
    · subst h5; simp [S5, S4, S3, S2, S1, h6, hYn]
    · by_cases h4 : k = (11 : Fin 15)
      · subst h4; simp [S5, S4, S3, S2, S1, h6, h5, hSym]
      · by_cases h3 : k = (3 : Fin 15)
        · subst h3; simp [S5, S4, S3, S2, S1, h6, h5, h4, hW]
        · by_cases h2 : k = (5 : Fin 15)
          · subst h2; simp [S5, S4, S3, S2, S1, h6, h5, h4, h3]
          · by_cases h1 : k = (4 : Fin 15)
            · subst h1; simp [S5, S4, S3, S2, S1, h6, h5, h4, h3, h2,
                henc_split, List.append_assoc]
            · simp [S5, S4, S3, S2, S1, h6, h5, h4, h3, h2, h1]

/- Phase 3b: Finish-step helpers (`univTM_finYes`, `univTM_finNo`) and `univTM_push` -/

private def univTM_finYes (S : UStk) (v : Univσ) (yn : ℕ)
    (hPC : S (8 : Fin 15) = []) (hYn : S (12 : Fin 15) = List.replicate yn true) :
    EvalsToInTime univTM.step ⟨some luFinYesW, v, S⟩
      (some ⟨some luSimLoop, (v.1, v.2.1, v.2.2.1, none),
        Function.update (Function.update (Function.update (Function.update (Function.update S
          (3 : Fin 15) []) (11 : Fin 15) []) (13 : Fin 15) []) (12 : Fin 15) []) (8 : Fin 15) (List.replicate yn true)⟩)
      ((S (3 : Fin 15)).length + (S (11 : Fin 15)).length + (S (13 : Fin 15)).length + yn + 4) := by
  have h1 := run_drainStk (src := (3 : Fin 15)) (selfL := luFinYesW) (nextL := luFinYesSym) rfl (S (3 : Fin 15)) S v rfl
  let S1 := Function.update S (3 : Fin 15) []
  have h2 := run_drainStk (src := (11 : Fin 15)) (selfL := luFinYesSym) (nextL := luFinYesNn) rfl (S (11 : Fin 15)) S1 (v.1, v.2.1, v.2.2.1, none)
    (by simp [S1])
  let S2 := Function.update S1 (11 : Fin 15) []
  have h3 := run_drainStk (src := (13 : Fin 15)) (selfL := luFinYesNn) (nextL := luFinYesPC) rfl (S (13 : Fin 15)) S2 (v.1, v.2.1, v.2.2.1, none)
    (by simp [S2, S1])
  let S3 := Function.update S2 (13 : Fin 15) []
  have h4 := run_moveStk (by decide : (12 : Fin 15) ≠ (8 : Fin 15)) (selfL := luFinYesPC) (nextL := luSimLoop) rfl
    (List.replicate yn true) S3 (v.1, v.2.1, v.2.2.1, none) (by simp [S3, S2, S1, hYn])
  have hfull := uTrans h1 (uTrans h2 (uTrans h3 h4))
  refine uCast hfull ?_ (by simp; omega)
  apply congrArg some; apply ucfg_eq rfl rfl
  intro k
  by_cases h5 : k = (8 : Fin 15)
  · subst h5; simp [S3, S2, S1, hPC]
  · by_cases h4' : k = (12 : Fin 15)
    · subst h4'; simp [S3, S2, S1, h5]
    · by_cases h3' : k = (13 : Fin 15)
      · subst h3'; simp [S3, S2, S1, h5, h4']
      · by_cases h2' : k = (11 : Fin 15)
        · subst h2'; simp [S3, S2, S1, h5, h4', h3']
        · by_cases h1' : k = (3 : Fin 15)
          · subst h1'; simp [S3, S2, S1, h5, h4', h3', h2']
          · simp [S3, S2, S1, h5, h4', h3', h2', h1']

private def univTM_finNo (S : UStk) (v : Univσ) (nn : ℕ)
    (hPC : S (8 : Fin 15) = []) (hNn : S (13 : Fin 15) = List.replicate nn true) :
    EvalsToInTime univTM.step ⟨some luFinNoW, v, S⟩
      (some ⟨some luSimLoop, (v.1, v.2.1, v.2.2.1, none),
        Function.update (Function.update (Function.update (Function.update (Function.update
          (Function.update S (3 : Fin 15) []) (11 : Fin 15) []) (14 : Fin 15) []) (12 : Fin 15) []) (13 : Fin 15) [])
          (8 : Fin 15) (List.replicate nn true)⟩)
      ((S (3 : Fin 15)).length + (S (11 : Fin 15)).length + (S (14 : Fin 15)).length + (S (12 : Fin 15)).length + nn + 5) := by
  have h1 := run_drainStk (src := (3 : Fin 15)) (selfL := luFinNoW) (nextL := luFinNoSym) rfl (S (3 : Fin 15)) S v rfl
  let S1 := Function.update S (3 : Fin 15) []
  have h2 := run_drainStk (src := (11 : Fin 15)) (selfL := luFinNoSym) (nextL := luFinNoTmp) rfl (S (11 : Fin 15)) S1 (v.1, v.2.1, v.2.2.1, none)
    (by simp [S1])
  let S2 := Function.update S1 (11 : Fin 15) []
  have h3 := run_drainStk (src := (14 : Fin 15)) (selfL := luFinNoTmp) (nextL := luFinNoYn) rfl (S (14 : Fin 15)) S2 (v.1, v.2.1, v.2.2.1, none)
    (by simp [S2, S1])
  let S3 := Function.update S2 (14 : Fin 15) []
  have h4 := run_drainStk (src := (12 : Fin 15)) (selfL := luFinNoYn) (nextL := luFinNoPC) rfl (S (12 : Fin 15)) S3 (v.1, v.2.1, v.2.2.1, none)
    (by simp [S3, S2, S1])
  let S4 := Function.update S3 (12 : Fin 15) []
  have h5 := run_moveStk (by decide : (13 : Fin 15) ≠ (8 : Fin 15)) (selfL := luFinNoPC) (nextL := luSimLoop) rfl
    (List.replicate nn true) S4 (v.1, v.2.1, v.2.2.1, none) (by simp [S4, S3, S2, S1, hNn])
  have hfull := uTrans h1 (uTrans h2 (uTrans h3 (uTrans h4 h5)))
  refine uCast hfull ?_ (by simp; omega)
  apply congrArg some; apply ucfg_eq rfl rfl
  intro k
  by_cases h6 : k = (8 : Fin 15)
  · subst h6; simp [S4, S3, S2, S1, hPC]
  · by_cases h5' : k = (13 : Fin 15)
    · subst h5'; simp [S4, S3, S2, S1, h6]
    · by_cases h4' : k = (12 : Fin 15)
      · subst h4'; simp [S4, S3, S2, S1, h6, h5']
      · by_cases h3' : k = (14 : Fin 15)
        · subst h3'; simp [S4, S3, S2, S1, h6, h5', h4']
        · by_cases h2' : k = (11 : Fin 15)
          · subst h2'; simp [S4, S3, S2, S1, h6, h5', h4', h3']
          · by_cases h1' : k = (3 : Fin 15)
            · subst h1'; simp [S4, S3, S2, S1, h6, h5', h4', h3', h2']
            · simp [S4, S3, S2, S1, h6, h5', h4', h3', h2', h1']

private def univTM_pushSym :
    ∀ (sym : ℕ) (S : UStk) (v : Univσ),
      S (11 : Fin 15) = List.replicate sym true →
      EvalsToInTime univTM.step ⟨some luPushSym, v, S⟩
        (some ⟨some luPushK, (v.1, v.2.1, v.2.2.1, none),
          Function.update (Function.update S (11 : Fin 15) []) (6 : Fin 15)
            (false :: List.replicate sym true ++ S (6 : Fin 15))⟩)
        (sym + 1) := by
  intro sym
  induction sym with
  | zero =>
    intro S v hSym
    refine uStep ?_ (EvalsToInTime.refl _ _)
    rw [univTM_step_eq]
    simp only [univM, TM2.stepAux, hSym, List.replicate_zero, List.head?_nil, Option.isSome_none,
      cond_false, List.tail_nil]
    apply congrArg some; apply ucfg_eq rfl rfl
    intro k; fin_cases k <;> simp
  | succ sym ih =>
    intro S v hSym
    let S1 := Function.update (Function.update S (11 : Fin 15) (List.replicate sym true)) (6 : Fin 15) (true :: S (6 : Fin 15))
    have hstep : univTM.step ⟨some luPushSym, v, S⟩ =
        some ⟨some luPushSym, (v.1, v.2.1, v.2.2.1, some true), S1⟩ := by
      rw [univTM_step_eq]
      simp only [univM, TM2.stepAux, hSym, List.replicate_succ, List.head?_cons, Option.isSome_some,
        cond_true, List.tail_cons, Function.update_of_ne (by decide : (6 : Fin 15) ≠ (11 : Fin 15))]
      rfl
    have hrest := ih S1 (v.1, v.2.1, v.2.2.1, some true) (by simp [S1])
    refine uCast (uStep hstep hrest) ?_ rfl
    apply congrArg some; apply ucfg_eq rfl rfl
    intro k
    by_cases h1 : k = (6 : Fin 15)
    · subst h1
      have hrep : List.replicate sym true ++ true :: S (6 : Fin 15) = true :: (List.replicate sym true ++ S (6 : Fin 15)) := by
        rw [← List.singleton_append (x := true) (l := S (6 : Fin 15)), ← List.append_assoc,
          ← List.replicate_succ', List.replicate_succ, List.cons_append]
      simp [S1, List.replicate_succ, hrep]
    · by_cases h2 : k = (11 : Fin 15)
      · subst h2; simp [S1, h1]
      · simp [S1, h1, h2]

/- Phase 3c: Pop/Peek scan helpers (`univTM_delS`, `univTM_delK`, `univTM_cmpK`, `univTM_cmpS`, `univTM_scanMem`) -/

private def univTM_delS :
    ∀ (s : ℕ) (rest : List Bool) (S : UStk) (v : Univσ),
      S (11 : Fin 15) = List.replicate s true →
      S (7 : Fin 15) = List.replicate s true ++ false :: rest →
      EvalsToInTime univTM.step ⟨some luDelS, v, S⟩
        (some ⟨some luDelK, (v.1, v.2.1, v.2.2.1, none),
          Function.update (Function.update S (11 : Fin 15) []) (7 : Fin 15) rest⟩)
        (s + 1) := by
  intro s
  induction s with
  | zero =>
    intro rest S v hSym hMB
    refine uStep ?_ (EvalsToInTime.refl _ _)
    rw [univTM_step_eq]
    have hMB' : S (7 : Fin 15) = false :: rest := by simpa using hMB
    simp only [univM, TM2.stepAux, hSym, List.replicate_zero, List.head?_nil, Option.isSome_none,
      cond_false, List.tail_nil, Function.update_of_ne (by decide : (7 : Fin 15) ≠ (11 : Fin 15)), hMB',
      List.tail_cons]
    rfl
  | succ s ih =>
    intro rest S v hSym hMB
    have hMB' : S (7 : Fin 15) = true :: (List.replicate s true ++ false :: rest) := by
      simpa [List.replicate_succ] using hMB
    let S1 := Function.update (Function.update S (11 : Fin 15) (List.replicate s true))
      (7 : Fin 15) (List.replicate s true ++ false :: rest)
    have hstep : univTM.step ⟨some luDelS, v, S⟩ =
        some ⟨some luDelS, (v.1, v.2.1, v.2.2.1, some true), S1⟩ := by
      rw [univTM_step_eq]
      simp only [univM, TM2.stepAux, hSym, List.replicate_succ, List.head?_cons, Option.isSome_some,
        cond_true, List.tail_cons, Function.update_of_ne (by decide : (7 : Fin 15) ≠ (11 : Fin 15)), hMB']
      rfl
    have hrest := ih rest S1 (v.1, v.2.1, v.2.2.1, some true)
      (by simp [S1]) (by simp [S1])
    refine uCast (uStep hstep hrest) ?_ rfl
    apply congrArg some; apply ucfg_eq rfl rfl
    intro k; fin_cases k <;> simp [S1]

private def univTM_delK :
    ∀ (k0 : ℕ) (rest : List Bool) (S : UStk) (v : Univσ),
      S (3 : Fin 15) = List.replicate k0 true →
      S (7 : Fin 15) = List.replicate k0 true ++ rest →
      EvalsToInTime univTM.step ⟨some luDelK, v, S⟩
        (some ⟨some luRestMemYes, (v.1, v.2.1, v.2.2.1, none),
          Function.update (Function.update S (3 : Fin 15) []) (7 : Fin 15) rest⟩)
        (k0 + 1) := by
  intro k0
  induction k0 with
  | zero =>
    intro rest S v hW hMB
    refine uStep ?_ (EvalsToInTime.refl _ _)
    rw [univTM_step_eq]
    have hMB' : S (7 : Fin 15) = rest := by simpa using hMB
    simp only [univM, TM2.stepAux, hW, List.replicate_zero, List.head?_nil, Option.isSome_none,
      cond_false, List.tail_nil]
    apply congrArg some; apply ucfg_eq rfl rfl
    intro k; fin_cases k <;> simp [hMB']
  | succ k0 ih =>
    intro rest S v hW hMB
    have hMB' : S (7 : Fin 15) = true :: (List.replicate k0 true ++ rest) := by
      simpa [List.replicate_succ] using hMB
    let S1 := Function.update (Function.update S (3 : Fin 15) (List.replicate k0 true))
      (7 : Fin 15) (List.replicate k0 true ++ rest)
    have hstep : univTM.step ⟨some luDelK, v, S⟩ =
        some ⟨some luDelK, (v.1, v.2.1, v.2.2.1, some true), S1⟩ := by
      rw [univTM_step_eq]
      simp only [univM, TM2.stepAux, hW, List.replicate_succ, List.head?_cons, Option.isSome_some,
        cond_true, List.tail_cons, Function.update_of_ne (by decide : (7 : Fin 15) ≠ (3 : Fin 15)), hMB']
      rfl
    have hrest := ih rest S1 (v.1, v.2.1, v.2.2.1, some true)
      (by simp [S1]) (by simp [S1])
    refine uCast (uStep hstep hrest) ?_ rfl
    apply congrArg some; apply ucfg_eq rfl rfl
    intro k; fin_cases k <;> simp [S1]

private def univTM_restSMatch (keep : Bool) :
    ∀ (t : ℕ) (S : UStk) (v : Univσ),
      v.2.2.1 = keep →
      S (14 : Fin 15) = List.replicate t true →
      if keep then
        EvalsToInTime univTM.step ⟨some luRestSMatch, v, S⟩
          (some ⟨some luRestMemYes, (v.1, v.2.1, v.2.2.1, none),
            Function.update (Function.update S (14 : Fin 15) []) (11 : Fin 15)
              (List.replicate t true ++ S (11 : Fin 15))⟩)
          (t + 1)
      else
        EvalsToInTime univTM.step ⟨some luRestSMatch, v, S⟩
          (some ⟨some luDelS, (v.1, v.2.1, v.2.2.1, none),
            Function.update (Function.update (Function.update S (14 : Fin 15) []) (11 : Fin 15)
              (List.replicate t true ++ S (11 : Fin 15))) (7 : Fin 15) (S (7 : Fin 15)).tail⟩)
          (t + 1) := by
  intro t
  induction t with
  | zero =>
    intro S v hkeep hTmp
    cases keep
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine uStep ?_ (EvalsToInTime.refl _ _)
      rw [univTM_step_eq]
      simp only [univM, TM2.stepAux, hTmp, List.replicate_zero, List.head?_nil, Option.isSome_none,
        cond_false, List.tail_nil, hkeep]
      apply congrArg some; apply ucfg_eq rfl rfl
      intro k; fin_cases k <;> simp
    · simp only [↓reduceIte]
      refine uStep ?_ (EvalsToInTime.refl _ _)
      rw [univTM_step_eq]
      simp only [univM, TM2.stepAux, hTmp, List.replicate_zero, List.head?_nil, Option.isSome_none,
        cond_false, List.tail_nil, hkeep, cond_true]
      apply congrArg some; apply ucfg_eq rfl rfl
      intro k; fin_cases k <;> simp
  | succ t ih =>
    intro S v hkeep hTmp
    let S1 := Function.update (Function.update S (14 : Fin 15) (List.replicate t true)) (11 : Fin 15) (true :: S (11 : Fin 15))
    have hstep : univTM.step ⟨some luRestSMatch, v, S⟩ =
        some ⟨some luRestSMatch, (v.1, v.2.1, v.2.2.1, some true), S1⟩ := by
      rw [univTM_step_eq]
      simp only [univM, TM2.stepAux, hTmp, List.replicate_succ, List.head?_cons, Option.isSome_some,
        cond_true, List.tail_cons, Function.update_of_ne (by decide : (11 : Fin 15) ≠ (14 : Fin 15))]
      rfl
    have hrec := ih S1 (v.1, v.2.1, v.2.2.1, some true) hkeep (by simp [S1])
    cases keep
    · simp only [Bool.false_eq_true, ↓reduceIte] at hrec ⊢
      refine uCast (uStep hstep hrec) ?_ rfl
      apply congrArg some; apply ucfg_eq rfl rfl
      intro k
      by_cases h1 : k = (7 : Fin 15)
      · subst h1; simp [S1]
      · by_cases h2 : k = (11 : Fin 15)
        · subst h2; simp [S1, h1, List.replicate_succ', List.append_assoc]
        · by_cases h3 : k = (14 : Fin 15)
          · subst h3; simp [S1, h1, h2]
          · simp [S1, h1, h2, h3]
    · simp only [↓reduceIte] at hrec ⊢
      refine uCast (uStep hstep hrec) ?_ rfl
      apply congrArg some; apply ucfg_eq rfl rfl
      intro k
      by_cases h1 : k = (11 : Fin 15)
      · subst h1; simp [S1, List.replicate_succ', List.append_assoc]
      · by_cases h2 : k = (14 : Fin 15)
        · subst h2; simp [S1, h1]
        · simp [S1, h1, h2]

private def univTM_cmpK :
    ∀ (k' k t s' : ℕ) (rest : List Bool) (S : UStk) (v : Univσ),
      S (6 : Fin 15) = encU k' ++ encU s' ++ rest →
      S (3 : Fin 15) = List.replicate k true →
      S (14 : Fin 15) = List.replicate t true →
      if k' = k then
        EvalsToInTime univTM.step ⟨some luCmpK, v, S⟩
          (some ⟨some luCmpS, (v.1, v.2.1, v.2.2.1, none),
            Function.update (Function.update (Function.update (Function.update S
              (6 : Fin 15) (encU s' ++ rest)) (7 : Fin 15) ((encU k').reverse ++ S (7 : Fin 15)))
              (3 : Fin 15) (List.replicate (k + t) true)) (14 : Fin 15) []⟩)
          (2 * k' + t + 2)
      else
        EvalsToInTime univTM.step ⟨some luCmpK, v, S⟩
          (some ⟨some luScanMem, (v.1, v.2.1, v.2.2.1, none),
            Function.update (Function.update (Function.update (Function.update S
              (6 : Fin 15) rest) (7 : Fin 15) ((encU s').reverse ++ (encU k').reverse ++ S (7 : Fin 15)))
              (3 : Fin 15) (List.replicate (k + t) true)) (14 : Fin 15) []⟩)
          (2 * k' + s' + t + 4) := by
  intro k'
  induction k' with
  | zero =>
    intro k t s' rest S v hMem hW hTmp
    have hMem' : S (6 : Fin 15) = false :: (encU s' ++ rest) := by simpa [encU] using hMem
    cases k with
    | zero =>
      simp only [↓reduceIte, Nat.zero_add]
      let S1 := Function.update (Function.update S (6 : Fin 15) (encU s' ++ rest)) (7 : Fin 15) (false :: S (7 : Fin 15))
      have hstep : univTM.step ⟨some luCmpK, v, S⟩ =
          some ⟨some luRestKMatch, (v.1, v.2.1, v.2.2.1, none), S1⟩ := by
        rw [univTM_step_eq]
        simp only [univM, TM2.stepAux, hMem', List.head?_cons, Option.getD_some, cond_false,
          List.tail_cons, Function.update_of_ne (by decide : (7 : Fin 15) ≠ (6 : Fin 15)),
          Function.update_of_ne (by decide : (3 : Fin 15) ≠ (7 : Fin 15)), Function.update_of_ne (by decide : (3 : Fin 15) ≠ (6 : Fin 15)),
          hW, List.replicate_zero, List.head?_nil, Option.isSome_none, List.tail_nil]
        apply congrArg some; apply ucfg_eq rfl rfl
        intro j; fin_cases j <;> simp [S1, hW]
      have hrest := run_moveStk (by decide : (14 : Fin 15) ≠ (3 : Fin 15)) (selfL := luRestKMatch) (nextL := luCmpS) rfl
        (List.replicate t true) S1 (v.1, v.2.1, v.2.2.1, none) (by simp [S1, hTmp])
      refine uCast (uStep hstep hrest) ?_ (by simp)
      apply congrArg some; apply ucfg_eq rfl rfl
      intro j; fin_cases j <;> simp [S1, hW, encU]
    | succ k =>
      simp only [Nat.zero_ne_add_one, ↓reduceIte]
      let S1 := Function.update (Function.update (Function.update (Function.update S
        (6 : Fin 15) (encU s' ++ rest)) (7 : Fin 15) (false :: S (7 : Fin 15))) (3 : Fin 15) (List.replicate k true))
        (14 : Fin 15) (List.replicate (t + 1) true)
      have hstep : univTM.step ⟨some luCmpK, v, S⟩ =
          some ⟨some luSkipS, (v.1, v.2.1, v.2.2.1, some true), S1⟩ := by
        rw [univTM_step_eq]
        simp only [univM, TM2.stepAux, hMem', List.head?_cons, Option.getD_some, cond_false,
          List.tail_cons, Function.update_of_ne (by decide : (7 : Fin 15) ≠ (6 : Fin 15)),
          Function.update_of_ne (by decide : (3 : Fin 15) ≠ (7 : Fin 15)), Function.update_of_ne (by decide : (3 : Fin 15) ≠ (6 : Fin 15)),
          hW, List.replicate_succ, Option.isSome_some, cond_true,
          Function.update_of_ne (by decide : (14 : Fin 15) ≠ (3 : Fin 15)),
          Function.update_of_ne (by decide : (14 : Fin 15) ≠ (7 : Fin 15)),
          Function.update_of_ne (by decide : (14 : Fin 15) ≠ (6 : Fin 15)), hTmp]
        rfl
      have hskipS := run_skipUCopy (by decide : (6 : Fin 15) ≠ (7 : Fin 15)) (selfL := luSkipS) (nextL := luRestKSkip)
        rfl s' rest S1 (v.1, v.2.1, v.2.2.1, some true) (by simp [S1])
      let S2 := Function.update (Function.update S1 (6 : Fin 15) rest) (7 : Fin 15) ((encU s').reverse ++ S1 (7 : Fin 15))
      have hrestK := run_moveStk (by decide : (14 : Fin 15) ≠ (3 : Fin 15)) (selfL := luRestKSkip) (nextL := luScanMem) rfl
        (List.replicate (t + 1) true) S2 (v.1, v.2.1, v.2.2.1, some false)
        (by simp [S2, S1])
      refine uMono (uCast (uStep hstep (uTrans hskipS hrestK)) ?_ rfl) (by simp; omega)
      apply congrArg some; apply ucfg_eq rfl rfl
      intro j
      by_cases h1 : j = (14 : Fin 15)
      · subst h1; simp [S2, S1]
      · by_cases h2 : j = (3 : Fin 15)
        · subst h2
          simp only [S2, S1, Function.update_self,
            Function.update_of_ne (by decide : (3 : Fin 15) ≠ (14 : Fin 15)),
            Function.update_of_ne (by decide : (3 : Fin 15) ≠ (7 : Fin 15)),
            Function.update_of_ne (by decide : (3 : Fin 15) ≠ (6 : Fin 15)),
            List.reverse_replicate, ← List.replicate_add]
          exact congrArg (fun m => List.replicate m true) (by omega)
        · by_cases h3 : j = (7 : Fin 15)
          · subst h3; simp [S2, S1, h1, h2, encU]
          · by_cases h4 : j = (6 : Fin 15)
            · subst h4; simp [S2, S1, h1, h2, h3]
            · simp [S2, S1, h1, h2, h3, h4]
  | succ k' ih =>
    intro k t s' rest S v hMem hW hTmp
    have hMem' : S (6 : Fin 15) = true :: (encU k' ++ encU s' ++ rest) := by
      simpa [encU, List.replicate_succ, List.append_assoc] using hMem
    cases k with
    | zero =>
      simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.zero_add]
      let S1 := Function.update (Function.update S (6 : Fin 15) (encU k' ++ encU s' ++ rest))
        (7 : Fin 15) (true :: S (7 : Fin 15))
      have hstep : univTM.step ⟨some luCmpK, v, S⟩ =
          some ⟨some luSkipKRem, (v.1, v.2.1, v.2.2.1, none), S1⟩ := by
        rw [univTM_step_eq]
        simp only [univM, TM2.stepAux, hMem', List.head?_cons, Option.getD_some, cond_true,
          List.tail_cons, Function.update_of_ne (by decide : (7 : Fin 15) ≠ (6 : Fin 15)),
          Function.update_of_ne (by decide : (3 : Fin 15) ≠ (7 : Fin 15)), Function.update_of_ne (by decide : (3 : Fin 15) ≠ (6 : Fin 15)),
          hW, List.replicate_zero, List.head?_nil, Option.isSome_none, cond_false, List.tail_nil]
        apply congrArg some; apply ucfg_eq rfl rfl
        intro j; fin_cases j <;> simp [S1, hW]
      have hskipK := run_skipUCopy (by decide : (6 : Fin 15) ≠ (7 : Fin 15)) (selfL := luSkipKRem) (nextL := luSkipS)
        rfl k' (encU s' ++ rest) S1 (v.1, v.2.1, v.2.2.1, none)
        (by simp [S1, List.append_assoc])
      let S2 := Function.update (Function.update S1 (6 : Fin 15) (encU s' ++ rest))
        (7 : Fin 15) ((encU k').reverse ++ S1 (7 : Fin 15))
      have hskipS := run_skipUCopy (by decide : (6 : Fin 15) ≠ (7 : Fin 15)) (selfL := luSkipS) (nextL := luRestKSkip)
        rfl s' rest S2 (v.1, v.2.1, v.2.2.1, some false) (by simp [S2])
      let S3 := Function.update (Function.update S2 (6 : Fin 15) rest) (7 : Fin 15) ((encU s').reverse ++ S2 (7 : Fin 15))
      have hrestK := run_moveStk (by decide : (14 : Fin 15) ≠ (3 : Fin 15)) (selfL := luRestKSkip) (nextL := luScanMem) rfl
        (List.replicate t true) S3 (v.1, v.2.1, v.2.2.1, some false)
        (by simp [S3, S2, S1, hTmp])
      refine uMono (uCast (uStep hstep (uTrans hskipK (uTrans hskipS hrestK))) ?_ rfl) (by simp; omega)
      apply congrArg some; apply ucfg_eq rfl rfl
      intro j
      by_cases h1 : j = (14 : Fin 15)
      · subst h1; simp [S3, S2, S1]
      · by_cases h2 : j = (3 : Fin 15)
        · subst h2; simp [S3, S2, S1, h1, hW]
        · by_cases h3 : j = (7 : Fin 15)
          · subst h3
            have hrep : List.replicate k' true ++ true :: S (7 : Fin 15) =
                true :: (List.replicate k' true ++ S (7 : Fin 15)) := by
              rw [← List.singleton_append (x := true) (l := S (7 : Fin 15)), ← List.append_assoc,
                ← List.replicate_succ', List.replicate_succ, List.cons_append]
            simp [S3, S2, S1, h1, h2, encU, List.reverse_append,
              List.reverse_replicate, List.replicate_succ, hrep, List.append_assoc]
          · by_cases h4 : j = (6 : Fin 15)
            · subst h4; simp [S3, S2, S1, h1, h2, h3]
            · simp [S3, S2, S1, h1, h2, h3, h4]
    | succ k =>
      let S1 := Function.update (Function.update (Function.update (Function.update S
        (6 : Fin 15) (encU k' ++ encU s' ++ rest)) (7 : Fin 15) (true :: S (7 : Fin 15)))
        (3 : Fin 15) (List.replicate k true)) (14 : Fin 15) (List.replicate (t + 1) true)
      have hstep : univTM.step ⟨some luCmpK, v, S⟩ =
          some ⟨some luCmpK, (v.1, v.2.1, v.2.2.1, some true), S1⟩ := by
        rw [univTM_step_eq]
        simp only [univM, TM2.stepAux, hMem', List.head?_cons, Option.getD_some, cond_true,
          List.tail_cons, Function.update_of_ne (by decide : (7 : Fin 15) ≠ (6 : Fin 15)),
          Function.update_of_ne (by decide : (3 : Fin 15) ≠ (7 : Fin 15)), Function.update_of_ne (by decide : (3 : Fin 15) ≠ (6 : Fin 15)),
          hW, List.replicate_succ, Option.isSome_some,
          Function.update_of_ne (by decide : (14 : Fin 15) ≠ (3 : Fin 15)),
          Function.update_of_ne (by decide : (14 : Fin 15) ≠ (7 : Fin 15)),
          Function.update_of_ne (by decide : (14 : Fin 15) ≠ (6 : Fin 15)), hTmp]
        rfl
      have hrec := ih k (t + 1) s' rest S1 (v.1, v.2.1, v.2.2.1, some true)
        (by simp [S1]) (by simp [S1])
        (by simp [S1])
      have hrep : List.replicate k' true ++ true :: S (7 : Fin 15) =
          true :: (List.replicate k' true ++ S (7 : Fin 15)) := by
        rw [← List.singleton_append (x := true) (l := S (7 : Fin 15)), ← List.append_assoc,
          ← List.replicate_succ', List.replicate_succ, List.cons_append]
      by_cases heq : k' = k
      · have heq' : k' + 1 = k + 1 := by omega
        simp only [heq, ↓reduceIte] at hrec ⊢
        refine uCast (uStep hstep hrec) ?_ (by omega)
        apply congrArg some; apply ucfg_eq rfl rfl
        intro j
        by_cases h1 : j = (14 : Fin 15)
        · subst h1; simp [S1]
        · by_cases h2 : j = (3 : Fin 15)
          · subst h2; simp [S1]; omega
          · by_cases h3 : j = (7 : Fin 15)
            · subst h3
              simp [S1, h1, h2, encU, List.reverse_append,
                List.reverse_replicate, List.replicate_succ]
            · by_cases h4 : j = (6 : Fin 15)
              · subst h4; simp [S1, h1, h2, h3]
              · simp [S1, h1, h2, h3, h4]
      · have heq' : k' + 1 ≠ k + 1 := by omega
        simp only [heq, heq', ↓reduceIte] at hrec ⊢
        refine uMono (uCast (uStep hstep hrec) ?_ rfl) (by omega)
        apply congrArg some; apply ucfg_eq rfl rfl
        intro j
        by_cases h1 : j = (14 : Fin 15)
        · subst h1; simp [S1]
        · by_cases h2 : j = (3 : Fin 15)
          · subst h2; simp [S1]; omega
          · by_cases h3 : j = (7 : Fin 15)
            · subst h3
              simp [S1, h1, h2, encU, List.reverse_append,
                List.reverse_replicate, List.replicate_succ, hrep, List.append_assoc]
            · by_cases h4 : j = (6 : Fin 15)
              · subst h4; simp [S1, h1, h2, h3]
              · simp [S1, h1, h2, h3, h4]

private def univTM_cmpS (keep : Bool) (k yn nn : ℕ) (buf rest : List Bool) :
    ∀ (s' sym t : ℕ) (S : UStk) (v : Univσ),
      v.2.2.1 = keep →
      S (6 : Fin 15) = encU s' ++ rest →
      S (7 : Fin 15) = List.replicate t true ++ (encU k).reverse ++ buf →
      S (3 : Fin 15) = List.replicate k true →
      S (11 : Fin 15) = List.replicate sym true →
      S (14 : Fin 15) = List.replicate t true →
      S (8 : Fin 15) = [] → S (12 : Fin 15) = List.replicate yn true → S (13 : Fin 15) = List.replicate nn true →
      if s' = sym then
        EvalsToInTime univTM.step ⟨some luCmpS, v, S⟩
          (some ⟨some luSimLoop, (v.1, v.2.1, v.2.2.1, none),
            Function.update (Function.update (Function.update (Function.update
              (Function.update (Function.update (Function.update (Function.update S
                (6 : Fin 15) (if keep then buf.reverse ++ encU k ++ encU (s' + t) ++ rest else buf.reverse ++ rest))
                (7 : Fin 15) []) (3 : Fin 15) []) (11 : Fin 15) []) (14 : Fin 15) []) (12 : Fin 15) []) (13 : Fin 15) [])
              (8 : Fin 15) (List.replicate yn true)⟩)
          (5 * s' + 4 * t + 3 * k + buf.length + yn + nn + 15)
      else
        EvalsToInTime univTM.step ⟨some luCmpS, v, S⟩
          (some ⟨some luSimLoop, (v.1, v.2.1, v.2.2.1, none),
            Function.update (Function.update (Function.update (Function.update
              (Function.update (Function.update (Function.update (Function.update S
                (6 : Fin 15) (buf.reverse ++ encU k ++ encU (s' + t) ++ rest))
                (7 : Fin 15) []) (3 : Fin 15) []) (11 : Fin 15) []) (14 : Fin 15) []) (12 : Fin 15) []) (13 : Fin 15) [])
              (8 : Fin 15) (List.replicate nn true)⟩)
          (3 * (s' + t) + 2 * (k + sym) + buf.length + yn + nn + 15) := by
  intro s'
  induction s' with
  | zero =>
    intro sym t S v hkeep hMem hMB hW hSym hTmp hPC hYn hNn
    have hMem' : S (6 : Fin 15) = false :: rest := by simpa [encU] using hMem
    cases sym with
    | zero =>
      simp only [↓reduceIte, Nat.zero_add]
      let S1 := Function.update (Function.update S (6 : Fin 15) rest) (7 : Fin 15) (false :: S (7 : Fin 15))
      have hstep : univTM.step ⟨some luCmpS, v, S⟩ =
          some ⟨some luRestSMatch, (v.1, v.2.1, v.2.2.1, none), S1⟩ := by
        rw [univTM_step_eq]
        simp only [univM, TM2.stepAux, hMem', List.head?_cons, Option.getD_some, cond_false,
          List.tail_cons, Function.update_of_ne (by decide : (7 : Fin 15) ≠ (6 : Fin 15)),
          Function.update_of_ne (by decide : (11 : Fin 15) ≠ (7 : Fin 15)),
          Function.update_of_ne (by decide : (11 : Fin 15) ≠ (6 : Fin 15)),
          hSym, List.replicate_zero, List.head?_nil, Option.isSome_none, List.tail_nil]
        apply congrArg some; apply ucfg_eq rfl rfl
        intro j; fin_cases j <;> simp [S1, hSym]
      have hrm := univTM_restSMatch keep t S1 (v.1, v.2.1, v.2.2.1, none) hkeep
        (by simp [S1, hTmp])
      cases keep
      · simp only [Bool.false_eq_true, ↓reduceIte] at hrm ⊢
        let S2 := Function.update (Function.update (Function.update S1 (14 : Fin 15) []) (11 : Fin 15)
          (List.replicate t true ++ S1 (11 : Fin 15))) (7 : Fin 15) (S1 (7 : Fin 15)).tail
        have hS2_mb : S2 (7 : Fin 15) = List.replicate t true ++ false :: (List.replicate k true ++ buf) := by
          simp [S2, S1, hMB, encU, List.reverse_append, List.reverse_replicate,
            List.append_assoc]
        have hdelS := univTM_delS t (List.replicate k true ++ buf) S2 (v.1, v.2.1, v.2.2.1, none)
          (by simp [S2, S1, hSym]) hS2_mb
        let S3 := Function.update (Function.update S2 (11 : Fin 15) []) (7 : Fin 15) (List.replicate k true ++ buf)
        have hdelK := univTM_delK k buf S3 (v.1, v.2.1, v.2.2.1, none)
          (by simp [S3, S2, S1, hW]) (by simp [S3])
        let S4 := Function.update (Function.update S3 (3 : Fin 15) []) (7 : Fin 15) buf
        have hrestM := run_moveStk (by decide : (7 : Fin 15) ≠ (6 : Fin 15)) (selfL := luRestMemYes)
          (nextL := luFinYesW) rfl buf S4 (v.1, v.2.1, v.2.2.1, none) (by simp [S4])
        let S5 := Function.update (Function.update S4 (7 : Fin 15) []) (6 : Fin 15) (buf.reverse ++ S4 (6 : Fin 15))
        have hfin := univTM_finYes S5 (v.1, v.2.1, v.2.2.1, none) yn
          (by simp [S5, S4, S3, S2, S1, hPC])
          (by simp [S5, S4, S3, S2, S1, hYn])
        have hS5_lens : (S5 (3 : Fin 15)).length = 0 ∧ (S5 (11 : Fin 15)).length = 0 ∧ (S5 (13 : Fin 15)).length = nn := by
          simp [S5, S4, S3, S2, S1, hNn]
        have hfull := uStep hstep (uTrans hrm (uTrans hdelS (uTrans hdelK (uTrans hrestM hfin))))
        refine uMono (uCast hfull ?_ rfl) (by omega)
        apply congrArg some; apply ucfg_eq rfl rfl
        intro j
        by_cases j1 : j = (8 : Fin 15)
        · subst j1; simp [S5, S4, S3, S2, S1]
        · by_cases j2 : j = (13 : Fin 15)
          · subst j2; simp [S5, S4, S3, S2, S1, j1]
          · by_cases j3 : j = (12 : Fin 15)
            · subst j3; simp [S5, S4, S3, S2, S1, j1, j2]
            · by_cases j4 : j = (14 : Fin 15)
              · subst j4; simp [S5, S4, S3, S2, S1, j1, j2, j3]
              · by_cases j5 : j = (11 : Fin 15)
                · subst j5; simp [S5, S4, S3, S2, S1, j1, j2, j3, j4]
                · by_cases j6 : j = (3 : Fin 15)
                  · subst j6; simp [S5, S4, S3, S2, S1, j1, j2, j3, j4, j5]
                  · by_cases j7 : j = (7 : Fin 15)
                    · subst j7; simp [S5, S4, S3, S2, S1, j1, j2, j3, j4, j5, j6]
                    · by_cases j8 : j = (6 : Fin 15)
                      · subst j8; simp [S5, S4, S3, S2, S1, j1, j2, j3, j4, j5, j6, j7]
                      · simp [S5, S4, S3, S2, S1, j1, j2, j3, j4, j5, j6, j7, j8]
      · simp only [↓reduceIte] at hrm ⊢
        let S2 := Function.update (Function.update S1 (14 : Fin 15) []) (11 : Fin 15) (List.replicate t true ++ S1 (11 : Fin 15))
        have hS2_mb : S2 (7 : Fin 15) = (encU t).reverse ++ (encU k).reverse ++ buf := by
          simp [S2, S1, hMB, encU, List.reverse_append, List.reverse_replicate,
            List.append_assoc]
        have hrestM := run_moveStk (by decide : (7 : Fin 15) ≠ (6 : Fin 15)) (selfL := luRestMemYes)
          (nextL := luFinYesW) rfl ((encU t).reverse ++ (encU k).reverse ++ buf) S2
          (v.1, v.2.1, v.2.2.1, none) hS2_mb
        let S3 := Function.update (Function.update S2 (7 : Fin 15) []) (6 : Fin 15)
          (((encU t).reverse ++ (encU k).reverse ++ buf).reverse ++ S2 (6 : Fin 15))
        have hfin := univTM_finYes S3 (v.1, v.2.1, v.2.2.1, none) yn
          (by simp [S3, S2, S1, hPC])
          (by simp [S3, S2, S1, hYn])
        have hS3_lens : (S3 (3 : Fin 15)).length = k ∧ (S3 (11 : Fin 15)).length = t ∧ (S3 (13 : Fin 15)).length = nn := by
          simp [S3, S2, S1, hW, hSym, hNn]
        have hfull := uStep hstep (uTrans hrm (uTrans hrestM hfin))
        refine uMono (uCast hfull ?_ rfl) (by simp [encU]; omega)
        apply congrArg some; apply ucfg_eq rfl rfl
        intro j
        by_cases j1 : j = (8 : Fin 15)
        · subst j1; simp [S3, S2, S1]
        · by_cases j2 : j = (13 : Fin 15)
          · subst j2; simp [S3, S2, S1, j1]
          · by_cases j3 : j = (12 : Fin 15)
            · subst j3; simp [S3, S2, S1, j1, j2]
            · by_cases j4 : j = (14 : Fin 15)
              · subst j4; simp [S3, S2, S1, j1, j2, j3]
              · by_cases j5 : j = (11 : Fin 15)
                · subst j5; simp [S3, S2, S1, j1, j2, j3, j4]
                · by_cases j6 : j = (3 : Fin 15)
                  · subst j6; simp [S3, S2, S1, j1, j2, j3, j4, j5]
                  · by_cases j7 : j = (7 : Fin 15)
                    · subst j7; simp [S3, S2, S1, j1, j2, j3, j4, j5, j6]
                    · by_cases j8 : j = (6 : Fin 15)
                      · subst j8
                        simp [S3, S2, S1, j1, j2, j3, j4, j5, j6, j7,
                          List.reverse_append, List.append_assoc]
                      · simp [S3, S2, S1, j1, j2, j3, j4, j5, j6, j7, j8]
    | succ sym =>
      simp only [Nat.zero_ne_add_one, ↓reduceIte, Nat.zero_add]
      let S1 := Function.update (Function.update (Function.update S (6 : Fin 15) rest)
        (7 : Fin 15) (false :: S (7 : Fin 15))) (11 : Fin 15) (List.replicate sym true)
      have hstep : univTM.step ⟨some luCmpS, v, S⟩ =
          some ⟨some luRestMemNo, (v.1, v.2.1, v.2.2.1, some true), S1⟩ := by
        rw [univTM_step_eq]
        simp only [univM, TM2.stepAux, hMem', List.head?_cons, Option.getD_some, cond_false,
          List.tail_cons, Function.update_of_ne (by decide : (7 : Fin 15) ≠ (6 : Fin 15)),
          Function.update_of_ne (by decide : (11 : Fin 15) ≠ (7 : Fin 15)),
          Function.update_of_ne (by decide : (11 : Fin 15) ≠ (6 : Fin 15)),
          hSym, List.replicate_succ, Option.isSome_some, cond_true]
        rfl
      have hS1_mb : S1 (7 : Fin 15) = (encU t).reverse ++ (encU k).reverse ++ buf := by
        simp [S1, hMB, encU, List.reverse_append, List.reverse_replicate,
          List.append_assoc]
      have hrestM := run_moveStk (by decide : (7 : Fin 15) ≠ (6 : Fin 15)) (selfL := luRestMemNo) (nextL := luFinNoW)
        rfl ((encU t).reverse ++ (encU k).reverse ++ buf) S1 (v.1, v.2.1, v.2.2.1, some true) hS1_mb
      let S2 := Function.update (Function.update S1 (7 : Fin 15) []) (6 : Fin 15)
        (((encU t).reverse ++ (encU k).reverse ++ buf).reverse ++ S1 (6 : Fin 15))
      have hfin := univTM_finNo S2 (v.1, v.2.1, v.2.2.1, none) nn
        (by simp [S2, S1, hPC])
        (by simp [S2, S1, hNn])
      have hS2_lens : (S2 (3 : Fin 15)).length = k ∧ (S2 (11 : Fin 15)).length = sym ∧
          (S2 (14 : Fin 15)).length = t ∧ (S2 (12 : Fin 15)).length = yn := by
        simp [S2, S1, hW, hTmp, hYn]
      refine uMono (uCast (uStep hstep (uTrans hrestM hfin)) ?_ rfl) (by simp [encU]; omega)
      apply congrArg some; apply ucfg_eq rfl rfl
      intro j
      by_cases j1 : j = (8 : Fin 15)
      · subst j1; simp [S2, S1]
      · by_cases j2 : j = (13 : Fin 15)
        · subst j2; simp [S2, S1, j1]
        · by_cases j3 : j = (12 : Fin 15)
          · subst j3; simp [S2, S1, j1, j2]
          · by_cases j4 : j = (14 : Fin 15)
            · subst j4; simp [S2, S1, j1, j2, j3]
            · by_cases j5 : j = (11 : Fin 15)
              · subst j5; simp [S2, S1, j1, j2, j3, j4]
              · by_cases j6 : j = (3 : Fin 15)
                · subst j6; simp [S2, S1, j1, j2, j3, j4, j5]
                · by_cases j7 : j = (7 : Fin 15)
                  · subst j7; simp [S2, S1, j1, j2, j3, j4, j5, j6]
                  · by_cases j8 : j = (6 : Fin 15)
                    · subst j8
                      simp [S2, S1, j1, j2, j3, j4, j5, j6, j7,
                        List.reverse_append, List.append_assoc]
                    · simp [S2, S1, j1, j2, j3, j4, j5, j6, j7, j8]
  | succ s' ih =>
    intro sym t S v hkeep hMem hMB hW hSym hTmp hPC hYn hNn
    have hMem' : S (6 : Fin 15) = true :: (encU s' ++ rest) := by simpa [encU, List.replicate_succ] using hMem
    cases sym with
    | zero =>
      simp only [Nat.add_one_ne_zero, ↓reduceIte]
      let S1 := Function.update (Function.update S (6 : Fin 15) (encU s' ++ rest)) (7 : Fin 15) (true :: S (7 : Fin 15))
      have hstep : univTM.step ⟨some luCmpS, v, S⟩ =
          some ⟨some luSkipSRem, (v.1, v.2.1, v.2.2.1, none), S1⟩ := by
        rw [univTM_step_eq]
        simp only [univM, TM2.stepAux, hMem', List.head?_cons, Option.getD_some, cond_true,
          List.tail_cons, Function.update_of_ne (by decide : (7 : Fin 15) ≠ (6 : Fin 15)),
          Function.update_of_ne (by decide : (11 : Fin 15) ≠ (7 : Fin 15)),
          Function.update_of_ne (by decide : (11 : Fin 15) ≠ (6 : Fin 15)),
          hSym, List.replicate_zero, List.head?_nil, Option.isSome_none, cond_false, List.tail_nil]
        apply congrArg some; apply ucfg_eq rfl rfl
        intro j; fin_cases j <;> simp [S1, hSym]
      have hskip := run_skipUCopy (by decide : (6 : Fin 15) ≠ (7 : Fin 15)) (selfL := luSkipSRem)
        (nextL := luRestMemNo) rfl s' rest S1 (v.1, v.2.1, v.2.2.1, none)
        (by simp [S1])
      let S2 := Function.update (Function.update S1 (6 : Fin 15) rest) (7 : Fin 15) ((encU s').reverse ++ S1 (7 : Fin 15))
      have hS2_mb : S2 (7 : Fin 15) = (encU (s' + 1 + t)).reverse ++ (encU k).reverse ++ buf := by
        have hrep : List.replicate s' true ++ true :: (List.replicate t true ++ false :: (List.replicate k true ++ buf)) =
            List.replicate (s' + 1 + t) true ++ false :: (List.replicate k true ++ buf) := by
          calc List.replicate s' true ++ true :: (List.replicate t true ++ false :: (List.replicate k true ++ buf))
              = List.replicate s' true ++ ([true] ++ (List.replicate t true ++ false :: (List.replicate k true ++ buf))) := rfl
            _ = (List.replicate s' true ++ [true] ++ List.replicate t true) ++ false :: (List.replicate k true ++ buf) := by
                simp only [List.append_assoc]
            _ = List.replicate (s' + 1 + t) true ++ false :: (List.replicate k true ++ buf) := by
                rw [← List.replicate_succ', ← List.replicate_add]
        simp only [S2, S1, Function.update_self,
          hMB, encU, List.reverse_append, List.reverse_replicate, List.reverse_cons, List.reverse_nil,
          List.nil_append, List.cons_append, List.append_assoc, hrep]
      have hrestM := run_moveStk (by decide : (7 : Fin 15) ≠ (6 : Fin 15)) (selfL := luRestMemNo) (nextL := luFinNoW)
        rfl ((encU (s' + 1 + t)).reverse ++ (encU k).reverse ++ buf) S2
        (v.1, v.2.1, v.2.2.1, some false) hS2_mb
      let S3 := Function.update (Function.update S2 (7 : Fin 15) []) (6 : Fin 15)
        (((encU (s' + 1 + t)).reverse ++ (encU k).reverse ++ buf).reverse ++ S2 (6 : Fin 15))
      have hfin := univTM_finNo S3 (v.1, v.2.1, v.2.2.1, none) nn
        (by simp [S3, S2, S1, hPC])
        (by simp [S3, S2, S1, hNn])
      have hS3_lens : (S3 (3 : Fin 15)).length = k ∧ (S3 (11 : Fin 15)).length = 0 ∧
          (S3 (14 : Fin 15)).length = t ∧ (S3 (12 : Fin 15)).length = yn := by
        simp [S3, S2, S1, hW, hSym, hTmp, hYn]
      refine uMono (uCast (uStep hstep (uTrans hskip (uTrans hrestM hfin))) ?_ rfl) (by simp [encU]; omega)
      apply congrArg some; apply ucfg_eq rfl rfl
      intro j
      by_cases j1 : j = (8 : Fin 15)
      · subst j1; simp [S3, S2, S1]
      · by_cases j2 : j = (13 : Fin 15)
        · subst j2; simp [S3, S2, S1, j1]
        · by_cases j3 : j = (12 : Fin 15)
          · subst j3; simp [S3, S2, S1, j1, j2]
          · by_cases j4 : j = (14 : Fin 15)
            · subst j4; simp [S3, S2, S1, j1, j2, j3]
            · by_cases j5 : j = (11 : Fin 15)
              · subst j5; simp [S3, S2, S1, j1, j2, j3, j4]
              · by_cases j6 : j = (3 : Fin 15)
                · subst j6; simp [S3, S2, S1, j1, j2, j3, j4, j5]
                · by_cases j7 : j = (7 : Fin 15)
                  · subst j7; simp [S3, S2, S1, j1, j2, j3, j4, j5, j6]
                  · by_cases j8 : j = (6 : Fin 15)
                    · subst j8
                      simp [S3, S2, S1, j1, j2, j3, j4, j5, j6, j7,
                        List.reverse_append, List.append_assoc]
                    · simp [S3, S2, S1, j1, j2, j3, j4, j5, j6, j7, j8]
    | succ sym =>
      let S1 := Function.update (Function.update (Function.update (Function.update S
        (6 : Fin 15) (encU s' ++ rest)) (7 : Fin 15) (true :: S (7 : Fin 15)))
        (11 : Fin 15) (List.replicate sym true)) (14 : Fin 15) (List.replicate (t + 1) true)
      have hstep : univTM.step ⟨some luCmpS, v, S⟩ =
          some ⟨some luCmpS, (v.1, v.2.1, v.2.2.1, some true), S1⟩ := by
        rw [univTM_step_eq]
        simp only [univM, TM2.stepAux, hMem', List.head?_cons, Option.getD_some, cond_true,
          List.tail_cons, Function.update_of_ne (by decide : (7 : Fin 15) ≠ (6 : Fin 15)),
          Function.update_of_ne (by decide : (11 : Fin 15) ≠ (7 : Fin 15)),
          Function.update_of_ne (by decide : (11 : Fin 15) ≠ (6 : Fin 15)),
          hSym, List.replicate_succ, Option.isSome_some,
          Function.update_of_ne (by decide : (14 : Fin 15) ≠ (11 : Fin 15)),
          Function.update_of_ne (by decide : (14 : Fin 15) ≠ (7 : Fin 15)),
          Function.update_of_ne (by decide : (14 : Fin 15) ≠ (6 : Fin 15)), hTmp]
        rfl
      have hrec := ih sym (t + 1) S1 (v.1, v.2.1, v.2.2.1, some true) hkeep
        (by simp [S1])
        (by simp [S1, hMB, List.replicate_succ])
        (by simp [S1, hW])
        (by simp [S1])
        (by simp [S1])
        (by simp [S1, hPC])
        (by simp [S1, hYn])
        (by simp [S1, hNn])
      have hadd : s' + (t + 1) = s' + 1 + t := by omega
      by_cases heq : s' = sym
      · have heq' : s' + 1 = sym + 1 := by omega
        simp only [heq, ↓reduceIte] at hrec ⊢
        refine uMono (uCast (uStep hstep hrec) ?_ rfl) (by omega)
        apply congrArg some; apply ucfg_eq rfl rfl
        intro j
        by_cases j1 : j = (8 : Fin 15)
        · subst j1; simp [S1]
        · by_cases j2 : j = (13 : Fin 15)
          · subst j2; simp [S1, j1]
          · by_cases j3 : j = (12 : Fin 15)
            · subst j3; simp [S1, j1, j2]
            · by_cases j4 : j = (14 : Fin 15)
              · subst j4; simp [S1, j1, j2, j3]
              · by_cases j5 : j = (11 : Fin 15)
                · subst j5; simp [S1, j1, j2, j3, j4]
                · by_cases j6 : j = (3 : Fin 15)
                  · subst j6; simp [S1, j1, j2, j3, j4, j5]
                  · by_cases j7 : j = (7 : Fin 15)
                    · subst j7; simp [S1, j1, j2, j3, j4, j5, j6]
                    · by_cases j8 : j = (6 : Fin 15)
                      · subst j8
                        have hst : sym + (t + 1) = sym + 1 + t := by omega
                        simp [S1, j1, j2, j3, j4, j5, j6, j7, hst]
                      · simp [S1, j1, j2, j3, j4, j5, j6, j7, j8]
      · have heq' : s' + 1 ≠ sym + 1 := by omega
        simp only [heq, heq', ↓reduceIte] at hrec ⊢
        refine uMono (uCast (uStep hstep hrec) ?_ rfl) (by omega)
        apply congrArg some; apply ucfg_eq rfl rfl
        intro j
        by_cases j1 : j = (8 : Fin 15)
        · subst j1; simp [S1]
        · by_cases j2 : j = (13 : Fin 15)
          · subst j2; simp [S1, j1]
          · by_cases j3 : j = (12 : Fin 15)
            · subst j3; simp [S1, j1, j2]
            · by_cases j4 : j = (14 : Fin 15)
              · subst j4; simp [S1, j1, j2, j3]
              · by_cases j5 : j = (11 : Fin 15)
                · subst j5; simp [S1, j1, j2, j3, j4]
                · by_cases j6 : j = (3 : Fin 15)
                  · subst j6; simp [S1, j1, j2, j3, j4, j5]
                  · by_cases j7 : j = (7 : Fin 15)
                    · subst j7; simp [S1, j1, j2, j3, j4, j5, j6]
                    · by_cases j8 : j = (6 : Fin 15)
                      · subst j8; simp [S1, j1, j2, j3, j4, j5, j6, j7, hadd]
                      · simp [S1, j1, j2, j3, j4, j5, j6, j7, j8]

private lemma memPop_append_of_forall_ne {k : ℕ} {pref mem : FlatMem}
    (hpref : ∀ p ∈ pref, p.1 ≠ k) :
    memPop k (pref ++ mem) = (memPop k mem).map (fun q => (q.1, pref ++ q.2)) := by
  induction pref with
  | nil => simp
  | cons p rest ih =>
    rcases p with ⟨k', s'⟩
    have hne : k' ≠ k := hpref (k', s') (by simp)
    have hbeq : (k' == k) = false := beq_false_of_ne hne
    simp only [List.cons_append, memPop, hbeq, Bool.false_eq_true, ↓reduceIte,
      ih (fun q hq => hpref q (List.mem_cons_of_mem _ hq)), Option.map_map]
    cases memPop k mem <;> rfl

private def univTM_scanMem (keep : Bool) (k sym yn nn : ℕ) :
    ∀ (mem pref : FlatMem) (S : UStk) (v : Univσ),
      v.2.2.1 = keep →
      (∀ p ∈ pref, p.1 ≠ k) →
      S (6 : Fin 15) = encMem mem →
      S (7 : Fin 15) = (encMem pref).reverse →
      S (3 : Fin 15) = List.replicate k true →
      S (11 : Fin 15) = List.replicate sym true →
      S (12 : Fin 15) = List.replicate yn true →
      S (13 : Fin 15) = List.replicate nn true →
      S (14 : Fin 15) = [] → S (8 : Fin 15) = [] →
      let res := flatStepInstr ⟨false, false, keep, k, sym, yn, nn⟩ (pref ++ mem)
      EvalsToInTime univTM.step ⟨some luScanMem, v, S⟩
        (some ⟨some luSimLoop, (v.1, v.2.1, v.2.2.1, none),
          Function.update (Function.update (Function.update (Function.update
            (Function.update (Function.update (Function.update (Function.update S
              (6 : Fin 15) (encMem res.mem)) (7 : Fin 15) []) (3 : Fin 15) []) (11 : Fin 15) []) (14 : Fin 15) []) (12 : Fin 15) []) (13 : Fin 15) [])
            (8 : Fin 15) (List.replicate (res.pc.getD 0) true)⟩)
        (6 * (encMem mem).length + 2 * (encMem pref).length + 4 * (k + sym) + yn + nn + 30) := by
  intro mem
  induction mem with
  | nil =>
    intro pref S v _hkeep hpref hMem hMB hW hSym hYn hNn hTmp hPC
    have hpop : memPop k pref = none := by
      rw [← List.append_nil pref, memPop_append_of_forall_ne hpref]; rfl
    have hstep1 : univTM.step ⟨some luScanMem, v, S⟩ =
        some ⟨some luEmptyRestMem, (v.1, v.2.1, v.2.2.1, none), S⟩ := by
      rw [univTM_step_eq]
      have hM : S (6 : Fin 15) = [] := hMem
      simp only [univM, TM2.stepAux, hM, List.head?_nil, Option.isSome_none, cond_false]
      rfl
    have hrestM := run_moveStk (by decide : (7 : Fin 15) ≠ (6 : Fin 15)) (selfL := luEmptyRestMem)
      (nextL := luEmptyBranch) rfl (encMem pref).reverse S (v.1, v.2.1, v.2.2.1, none) hMB
    let S1 := Function.update (Function.update S (7 : Fin 15) []) (6 : Fin 15) (encMem pref ++ S (6 : Fin 15))
    have hrestM' : EvalsToInTime univTM.step
        ⟨some luEmptyRestMem, (v.1, v.2.1, v.2.2.1, none), S⟩
        (some ⟨some luEmptyBranch, (v.1, v.2.1, v.2.2.1, none), S1⟩)
        ((encMem pref).length + 1) :=
      uCast hrestM (by simp [S1]) (by simp)
    cases sym with
    | zero =>
      have hstep2 : univTM.step ⟨some luEmptyBranch, (v.1, v.2.1, v.2.2.1, none), S1⟩ =
          some ⟨some luFinYesW, (v.1, v.2.1, v.2.2.1, none), S1⟩ := by
        rw [univTM_step_eq]
        have hS1s : S1 (11 : Fin 15) = [] := by simp [S1, hSym]
        simp only [univM, TM2.stepAux, hS1s, List.head?_nil, Option.isSome_none, cond_false]
        rfl
      have hfin := univTM_finYes S1 (v.1, v.2.1, v.2.2.1, none) yn
        (by simp [S1, hPC]) (by simp [S1, hYn])
      have hS1_lens : (S1 (3 : Fin 15)).length = k ∧ (S1 (11 : Fin 15)).length = 0 ∧ (S1 (13 : Fin 15)).length = nn := by
        simp [S1, hW, hSym, hNn]
      have hfull := uStep hstep1 (uTrans hrestM' (uStep hstep2 hfin))
      have hres : flatStepInstr ⟨false, false, keep, k, 0, yn, nn⟩ (pref ++ []) =
          ⟨some yn, pref ++ []⟩ := by
        simp [flatStepInstr, hpop]
      refine uMono (uCast hfull ?_ rfl) (by simp [encMem, hS1_lens]; omega)
      rw [hres]; dsimp only
      apply congrArg some; apply ucfg_eq rfl rfl
      intro j
      by_cases j1 : j = (8 : Fin 15)
      · subst j1; simp [S1]
      · by_cases j2 : j = (13 : Fin 15)
        · subst j2; simp [S1, j1]
        · by_cases j3 : j = (12 : Fin 15)
          · subst j3; simp [S1, j1, j2]
          · by_cases j4 : j = (14 : Fin 15)
            · subst j4; simp [S1, j1, j2, j3, hTmp]
            · by_cases j5 : j = (11 : Fin 15)
              · subst j5; simp [S1, j1, j2, j3, j4]
              · by_cases j6 : j = (3 : Fin 15)
                · subst j6; simp [S1, j1, j2, j3, j4, j5]
                · by_cases j7 : j = (7 : Fin 15)
                  · subst j7; simp [S1, j1, j2, j3, j4, j5, j6]
                  · by_cases j8 : j = (6 : Fin 15)
                    · subst j8; simp [S1, j1, j2, j3, j4, j5, j6, j7, hMem, encMem]
                    · simp [S1, j1, j2, j3, j4, j5, j6, j7, j8]
    | succ sym =>
      have hstep2 : univTM.step ⟨some luEmptyBranch, (v.1, v.2.1, v.2.2.1, none), S1⟩ =
          some ⟨some luFinNoW, (v.1, v.2.1, v.2.2.1, some true), S1⟩ := by
        rw [univTM_step_eq]
        have hS1s : S1 (11 : Fin 15) = true :: List.replicate sym true := by
          simp [S1, hSym, List.replicate_succ]
        simp only [univM, TM2.stepAux, hS1s, List.head?_cons, Option.isSome_some, cond_true]
        rfl
      have hfin := univTM_finNo S1 (v.1, v.2.1, v.2.2.1, some true) nn
        (by simp [S1, hPC]) (by simp [S1, hNn])
      have hS1_lens : (S1 (3 : Fin 15)).length = k ∧ (S1 (11 : Fin 15)).length = sym + 1 ∧
          (S1 (14 : Fin 15)).length = 0 ∧ (S1 (12 : Fin 15)).length = yn := by
        simp [S1, hW, hSym, hTmp, hYn]
      have hfull := uStep hstep1 (uTrans hrestM' (uStep hstep2 hfin))
      have hres : flatStepInstr ⟨false, false, keep, k, sym + 1, yn, nn⟩ (pref ++ []) =
          ⟨some nn, pref ++ []⟩ := by
        simp [flatStepInstr, hpop]
      refine uMono (uCast hfull ?_ rfl) (by simp [encMem, hS1_lens]; omega)
      rw [hres]; dsimp only
      apply congrArg some; apply ucfg_eq rfl rfl
      intro j
      fin_cases j <;> simp [S1, hMem, encMem]
  | cons p rest ih =>
    rcases p with ⟨k', s'⟩
    intro pref S v hkeep hpref hMem hMB hW hSym hYn hNn hTmp hPC
    let hd : Bool := k' != 0
    have hMhd : (S (6 : Fin 15)).head? = some hd := by
      cases k' with
      | zero => simp [hMem, encMem, encU, hd]
      | succ k' => simp [hMem, encMem, encU, List.replicate_succ, hd]
    have hstep1 : univTM.step ⟨some luScanMem, v, S⟩ =
        some ⟨some luCmpK, (v.1, v.2.1, v.2.2.1, some hd), S⟩ := by
      rw [univTM_step_eq]
      simp only [univM, TM2.stepAux, hMhd, Option.isSome_some, cond_true]
      rfl
    have hcmpK := univTM_cmpK k' k 0 s' (encMem rest) S (v.1, v.2.1, v.2.2.1, some hd)
      hMem hW hTmp
    by_cases hk : k' = k
    · subst hk
      simp only [↓reduceIte, Nat.add_zero] at hcmpK
      let S1 := Function.update (Function.update (Function.update (Function.update S
        (6 : Fin 15) (encU s' ++ encMem rest)) (7 : Fin 15) ((encU k').reverse ++ S (7 : Fin 15)))
        (3 : Fin 15) (List.replicate k' true)) (14 : Fin 15) []
      have hcmpS := univTM_cmpS keep k' yn nn (encMem pref).reverse (encMem rest) s' sym 0 S1
        (v.1, v.2.1, v.2.2.1, none) hkeep
        (by simp [S1])
        (by simp [S1, hMB])
        (by simp [S1])
        (by simp [S1, hSym])
        (by simp [S1])
        (by simp [S1, hPC])
        (by simp [S1, hYn])
        (by simp [S1, hNn])
      have hpop : memPop k' (pref ++ (k', s') :: rest) = some (s', pref ++ rest) := by
        rw [memPop_append_of_forall_ne hpref]
        simp [memPop]
      have hlen_m : (encMem ((k', s') :: rest)).length =
          (k' + 1) + (s' + 1) + (encMem rest).length := by
        simp [encMem, encU]; omega
      by_cases hs : s' = sym
      · subst hs
        simp only [↓reduceIte, Nat.add_zero] at hcmpS
        have hres : flatStepInstr ⟨false, false, keep, k', s', yn, nn⟩ (pref ++ (k', s') :: rest) =
            ⟨some yn, if keep then pref ++ (k', s') :: rest else pref ++ rest⟩ := by
          simp only [flatStepInstr, hpop, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
        have hfull := uStep hstep1 (uTrans hcmpK hcmpS)
        refine uMono (uCast hfull ?_ rfl) (by simp only [List.length_reverse]; omega)
        rw [hres]; dsimp only
        apply congrArg some; apply ucfg_eq rfl rfl
        intro j
        by_cases j1 : j = (8 : Fin 15)
        · subst j1; simp [S1]
        · by_cases j2 : j = (13 : Fin 15)
          · subst j2; simp [S1, j1]
          · by_cases j3 : j = (12 : Fin 15)
            · subst j3; simp [S1, j1, j2]
            · by_cases j4 : j = (14 : Fin 15)
              · subst j4; simp [S1, j1, j2, j3]
              · by_cases j5 : j = (11 : Fin 15)
                · subst j5; simp [S1, j1, j2, j3, j4]
                · by_cases j6 : j = (3 : Fin 15)
                  · subst j6; simp [S1, j1, j2, j3, j4, j5]
                  · by_cases j7 : j = (7 : Fin 15)
                    · subst j7; simp [S1, j1, j2, j3, j4, j5, j6]
                    · by_cases j8 : j = (6 : Fin 15)
                      · subst j8
                        cases keep <;> simp [S1, j1, j2, j3, j4, j5, j6, j7,
                          encMem_append, encMem, List.append_assoc]
                      · simp [S1, j1, j2, j3, j4, j5, j6, j7, j8]
      · simp only [hs, ↓reduceIte, Nat.add_zero] at hcmpS
        have hbeq : (s' == sym) = false := beq_false_of_ne hs
        have hres : flatStepInstr ⟨false, false, keep, k', sym, yn, nn⟩ (pref ++ (k', s') :: rest) =
            ⟨some nn, pref ++ (k', s') :: rest⟩ := by
          simp [flatStepInstr, hpop, hbeq]
        have hfull := uStep hstep1 (uTrans hcmpK hcmpS)
        refine uMono (uCast hfull ?_ rfl) (by simp only [List.length_reverse]; omega)
        rw [hres]; dsimp only
        apply congrArg some; apply ucfg_eq rfl rfl
        intro j
        by_cases j1 : j = (8 : Fin 15)
        · subst j1; simp [S1]
        · by_cases j2 : j = (13 : Fin 15)
          · subst j2; simp [S1, j1]
          · by_cases j3 : j = (12 : Fin 15)
            · subst j3; simp [S1, j1, j2]
            · by_cases j4 : j = (14 : Fin 15)
              · subst j4; simp [S1, j1, j2, j3]
              · by_cases j5 : j = (11 : Fin 15)
                · subst j5; simp [S1, j1, j2, j3, j4]
                · by_cases j6 : j = (3 : Fin 15)
                  · subst j6; simp [S1, j1, j2, j3, j4, j5]
                  · by_cases j7 : j = (7 : Fin 15)
                    · subst j7; simp [S1, j1, j2, j3, j4, j5, j6]
                    · by_cases j8 : j = (6 : Fin 15)
                      · subst j8
                        simp [S1, j1, j2, j3, j4, j5, j6, j7,
                          encMem_append, encMem, List.append_assoc]
                      · simp [S1, j1, j2, j3, j4, j5, j6, j7, j8]
    · -- Mismatch k' ≠ k: recurse on `rest` with `pref ++ [(k', s')]`!
      simp only [hk, ↓reduceIte, Nat.add_zero] at hcmpK
      let S1 := Function.update (Function.update (Function.update (Function.update S
        (6 : Fin 15) (encMem rest)) (7 : Fin 15) ((encU s').reverse ++ (encU k').reverse ++ S (7 : Fin 15)))
        (3 : Fin 15) (List.replicate k true)) (14 : Fin 15) []
      have hpref' : ∀ q ∈ pref ++ [(k', s')], q.1 ≠ k := by
        intro q hq
        rcases List.mem_append.mp hq with h1 | h2
        · exact hpref q h1
        · simp only [List.mem_singleton] at h2; subst h2; exact hk
      have hMB' : S1 (7 : Fin 15) = (encMem (pref ++ [(k', s')])).reverse := by
        simp [S1, hMB, encMem_append, encMem, List.reverse_append,
          List.append_assoc]
      have hrec := ih (pref ++ [(k', s')]) S1 (v.1, v.2.1, v.2.2.1, none) hkeep hpref'
        (by simp [S1]) hMB'
        (by simp [S1])
        (by simp [S1, hSym])
        (by simp [S1, hYn])
        (by simp [S1, hNn])
        (by simp [S1])
        (by simp [S1, hPC])
      have hmem_eq : pref ++ [(k', s')] ++ rest = pref ++ (k', s') :: rest := by simp
      have hfull := uStep hstep1 (uTrans hcmpK hrec)
      have hlen_step :
          (2 * k' + s' + 0 + 4 + (6 * (encMem rest).length +
            2 * (encMem (pref ++ [(k', s')])).length + 4 * (k + sym) + yn + nn + 30)) + 1 ≤
          6 * (encMem ((k', s') :: rest)).length + 2 * (encMem pref).length + 4 * (k + sym) + yn + nn + 30 := by
        simp [encMem_append, encMem, encU]; omega
      refine uMono (uCast hfull ?_ rfl) hlen_step
      rw [hmem_eq]
      apply congrArg some; apply ucfg_eq rfl rfl
      intro j
      by_cases j1 : j = (8 : Fin 15)
      · subst j1; simp [S1]
      · by_cases j2 : j = (13 : Fin 15)
        · subst j2; simp [S1, j1]
        · by_cases j3 : j = (12 : Fin 15)
          · subst j3; simp [S1, j1, j2]
          · by_cases j4 : j = (14 : Fin 15)
            · subst j4; simp [S1, j1, j2, j3]
            · by_cases j5 : j = (11 : Fin 15)
              · subst j5; simp [S1, j1, j2, j3, j4]
              · by_cases j6 : j = (3 : Fin 15)
                · subst j6; simp [S1, j1, j2, j3, j4, j5]
                · by_cases j7 : j = (7 : Fin 15)
                  · subst j7; simp [S1, j1, j2, j3, j4, j5, j6]
                  · by_cases j8 : j = (6 : Fin 15)
                    · subst j8; simp [S1, j1, j2, j3, j4, j5, j6, j7]
                    · simp [S1, j1, j2, j3, j4, j5, j6, j7, j8]

/- Phase 4: Final `memPeek k₁ = some accSym` check -/

private def univTM_finalCmpS :
    ∀ (s' acc : ℕ) (rest : List Bool) (S : UStk) (v : Univσ),
      S (6 : Fin 15) = encU s' ++ rest →
      S (10 : Fin 15) = List.replicate acc true →
      S (1 : Fin 15) = [] →
      EvalsToInTime univTM.step ⟨some luFinalCmpS, v, S⟩
        (some (haltList univTM [s' == acc]))
        ((∑ j : Fin 15, (S j).length) + s' + 16) := by
  intro s'
  induction s' with
  | zero =>
    intro acc rest S v hMem hAcc hOut
    have hMem' : S (6 : Fin 15) = false :: rest := by simpa [encU] using hMem
    cases acc with
    | zero =>
      let S1 := Function.update (Function.update S (6 : Fin 15) rest) (10 : Fin 15) []
      have hstep : univTM.step ⟨some luFinalCmpS, v, S⟩ =
          some ⟨some (luClean true 0), (v.1, v.2.1, v.2.2.1, none), S1⟩ := by
        rw [univTM_step_eq]
        simp only [univM, TM2.stepAux, hMem', List.head?_cons, Option.getD_some, cond_false,
          List.tail_cons, Function.update_of_ne (by decide : (10 : Fin 15) ≠ (6 : Fin 15)), hAcc,
          List.replicate_zero, List.head?_nil, Option.isSome_none, List.tail_nil]
        rfl
      have hsum : ∑ j : Fin 15, (S1 j).length ≤ ∑ j : Fin 15, (S j).length := by
        apply Finset.sum_le_sum; intro j _
        by_cases h1 : j = (10 : Fin 15)
        · subst h1; simp [S1]
        · by_cases h2 : j = (6 : Fin 15)
          · subst h2; simp [S1, h1, hMem']
          · simp [S1, h1, h2]
      exact uMono (uStep hstep (univTM_clean true S1 (by simp [S1, hOut]) _))
        (by simp; omega)
    | succ acc =>
      let S1 := Function.update (Function.update S (6 : Fin 15) rest) (10 : Fin 15) (List.replicate acc true)
      have hstep : univTM.step ⟨some luFinalCmpS, v, S⟩ =
          some ⟨some (luClean false 0), (v.1, v.2.1, v.2.2.1, some true), S1⟩ := by
        rw [univTM_step_eq]
        simp only [univM, TM2.stepAux, hMem', List.head?_cons, Option.getD_some, cond_false,
          List.tail_cons, Function.update_of_ne (by decide : (10 : Fin 15) ≠ (6 : Fin 15)), hAcc,
          List.replicate_succ, Option.isSome_some, cond_true]
        rfl
      have hsum : ∑ j : Fin 15, (S1 j).length ≤ ∑ j : Fin 15, (S j).length := by
        apply Finset.sum_le_sum; intro j _
        by_cases h1 : j = (10 : Fin 15)
        · subst h1; simp [S1, hAcc]
        · by_cases h2 : j = (6 : Fin 15)
          · subst h2; simp [S1, h1, hMem']
          · simp [S1, h1, h2]
      exact uMono (uStep hstep (univTM_clean false S1 (by simp [S1, hOut]) _))
        (by simp; omega)
  | succ s' ih =>
    intro acc rest S v hMem hAcc hOut
    have hMem' : S (6 : Fin 15) = true :: (encU s' ++ rest) := by simpa [encU, List.replicate_succ] using hMem
    cases acc with
    | zero =>
      let S1 := Function.update (Function.update S (6 : Fin 15) (encU s' ++ rest)) (10 : Fin 15) []
      have hstep : univTM.step ⟨some luFinalCmpS, v, S⟩ =
          some ⟨some (luClean false 0), (v.1, v.2.1, v.2.2.1, none), S1⟩ := by
        rw [univTM_step_eq]
        simp only [univM, TM2.stepAux, hMem', List.head?_cons, Option.getD_some, cond_true,
          List.tail_cons, Function.update_of_ne (by decide : (10 : Fin 15) ≠ (6 : Fin 15)), hAcc,
          List.replicate_zero, List.head?_nil, Option.isSome_none, cond_false, List.tail_nil]
        rfl
      have hsum : ∑ j : Fin 15, (S1 j).length ≤ ∑ j : Fin 15, (S j).length := by
        apply Finset.sum_le_sum; intro j _
        by_cases h1 : j = (10 : Fin 15)
        · subst h1; simp [S1]
        · by_cases h2 : j = (6 : Fin 15)
          · subst h2; simp [S1, h1, hMem']
          · simp [S1, h1, h2]
      exact uMono (uStep hstep (univTM_clean false S1 (by simp [S1, hOut]) _))
        (by simp; omega)
    | succ acc =>
      let S1 := Function.update (Function.update S (6 : Fin 15) (encU s' ++ rest)) (10 : Fin 15) (List.replicate acc true)
      have hstep : univTM.step ⟨some luFinalCmpS, v, S⟩ =
          some ⟨some luFinalCmpS, (v.1, v.2.1, v.2.2.1, some true), S1⟩ := by
        rw [univTM_step_eq]
        simp only [univM, TM2.stepAux, hMem', List.head?_cons, Option.getD_some, cond_true,
          List.tail_cons, Function.update_of_ne (by decide : (10 : Fin 15) ≠ (6 : Fin 15)), hAcc,
          List.replicate_succ, Option.isSome_some]
        rfl
      have hsum : ∑ j : Fin 15, (S1 j).length ≤ ∑ j : Fin 15, (S j).length := by
        apply Finset.sum_le_sum; intro j _
        by_cases h1 : j = (10 : Fin 15)
        · subst h1; simp [S1, hAcc]
        · by_cases h2 : j = (6 : Fin 15)
          · subst h2; simp [S1, h1, hMem']
          · simp [S1, h1, h2]
      have hrec := ih acc rest S1 (v.1, v.2.1, v.2.2.1, some true)
        (by simp [S1]) (by simp [S1])
        (by simp [S1, hOut])
      have hbeq : ((s' + 1) == (acc + 1)) = (s' == acc) := by simp
      rw [hbeq]
      exact uMono (uStep hstep hrec) (by omega)

private def univTM_finalCmpK :
    ∀ (k' k1 t s' : ℕ) (rest : List Bool) (S : UStk) (v : Univσ),
      S (6 : Fin 15) = encU k' ++ encU s' ++ rest →
      S (9 : Fin 15) = List.replicate k1 true →
      S (14 : Fin 15) = List.replicate t true →
      if k' = k1 then
        Σ' (S1 : UStk) (v1 : Univσ),
          PLift (S1 (6 : Fin 15) = encU s' ++ rest ∧ S1 (10 : Fin 15) = S (10 : Fin 15) ∧ S1 (1 : Fin 15) = S (1 : Fin 15) ∧
            ∑ j : Fin 15, (S1 j).length ≤ ∑ j : Fin 15, (S j).length) ×
          EvalsToInTime univTM.step ⟨some luFinalCmpK, v, S⟩
            (some ⟨some luFinalCmpS, v1, S1⟩) (k' + 1)
      else
        EvalsToInTime univTM.step ⟨some luFinalCmpK, v, S⟩
          (some ⟨some luFinalScan, (v.1, v.2.1, v.2.2.1, none),
            Function.update (Function.update (Function.update S
              (6 : Fin 15) rest) (9 : Fin 15) (List.replicate (k1 + t) true)) (14 : Fin 15) []⟩)
          (2 * k' + s' + t + 4) := by
  intro k'
  induction k' with
  | zero =>
    intro k1 t s' rest S v hMem hK1 hTmp
    have hMem' : S (6 : Fin 15) = false :: (encU s' ++ rest) := by simpa [encU] using hMem
    cases k1 with
    | zero =>
      simp only [↓reduceIte]
      let S1 := Function.update (Function.update S (6 : Fin 15) (encU s' ++ rest)) (9 : Fin 15) []
      refine ⟨S1, (v.1, v.2.1, v.2.2.1, none),
        ⟨⟨by simp [S1], by simp [S1], by simp [S1], ?_⟩⟩, ?_⟩
      · apply Finset.sum_le_sum; intro j _
        by_cases h1 : j = (9 : Fin 15)
        · subst h1; simp [S1]
        · by_cases h2 : j = (6 : Fin 15)
          · subst h2; simp [S1, h1, hMem']
          · simp [S1, h1, h2]
      · refine uStep ?_ (EvalsToInTime.refl _ _)
        rw [univTM_step_eq]
        simp only [univM, TM2.stepAux, hMem', List.head?_cons, Option.getD_some, cond_false,
          List.tail_cons, Function.update_of_ne (by decide : (9 : Fin 15) ≠ (6 : Fin 15)), hK1,
          List.replicate_zero, List.head?_nil, Option.isSome_none, List.tail_nil]
        rfl
    | succ k1 =>
      simp only [Nat.zero_ne_add_one, ↓reduceIte]
      let S1 := Function.update (Function.update (Function.update S
        (6 : Fin 15) (encU s' ++ rest)) (9 : Fin 15) (List.replicate k1 true)) (14 : Fin 15) (List.replicate (t + 1) true)
      have hstep : univTM.step ⟨some luFinalCmpK, v, S⟩ =
          some ⟨some luFinalSkipS, (v.1, v.2.1, v.2.2.1, some true), S1⟩ := by
        rw [univTM_step_eq]
        simp only [univM, TM2.stepAux, hMem', List.head?_cons, Option.getD_some, cond_false,
          List.tail_cons, Function.update_of_ne (by decide : (9 : Fin 15) ≠ (6 : Fin 15)), hK1,
          List.replicate_succ, Option.isSome_some, cond_true,
          Function.update_of_ne (by decide : (14 : Fin 15) ≠ (9 : Fin 15)),
          Function.update_of_ne (by decide : (14 : Fin 15) ≠ (6 : Fin 15)), hTmp]
        rfl
      have hskipS := run_skipUDrop (src := (6 : Fin 15)) (selfL := luFinalSkipS) (nextL := luFinalRestK)
        rfl s' rest S1 (v.1, v.2.1, v.2.2.1, some true) (by simp [S1])
      let S2 := Function.update S1 (6 : Fin 15) rest
      have hrestK := run_moveStk (by decide : (14 : Fin 15) ≠ (9 : Fin 15)) (selfL := luFinalRestK) (nextL := luFinalScan)
        rfl (List.replicate (t + 1) true) S2 (v.1, v.2.1, v.2.2.1, some false)
        (by simp [S2, S1])
      refine uMono (uCast (uStep hstep (uTrans hskipS hrestK)) ?_ rfl) (by simp; omega)
      apply congrArg some; apply ucfg_eq rfl rfl
      intro j
      by_cases h1 : j = (14 : Fin 15)
      · subst h1; simp [S2, S1]
      · by_cases h2 : j = (9 : Fin 15)
        · subst h2
          simp only [S2, S1, Function.update_self,
            Function.update_of_ne (by decide : (9 : Fin 15) ≠ (14 : Fin 15)),
            Function.update_of_ne (by decide : (9 : Fin 15) ≠ (6 : Fin 15)),
            List.reverse_replicate, ← List.replicate_add]
          exact congrArg (fun m => List.replicate m true) (by omega)
        · by_cases h3 : j = (6 : Fin 15)
          · subst h3; simp [S2, S1, h1, h2]
          · simp [S2, S1, h1, h2, h3]
  | succ k' ih =>
    intro k1 t s' rest S v hMem hK1 hTmp
    have hMem' : S (6 : Fin 15) = true :: (encU k' ++ encU s' ++ rest) := by
      simpa [encU, List.replicate_succ, List.append_assoc] using hMem
    cases k1 with
    | zero =>
      simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.zero_add]
      let S1 := Function.update (Function.update S (6 : Fin 15) (encU k' ++ encU s' ++ rest)) (9 : Fin 15) []
      have hstep : univTM.step ⟨some luFinalCmpK, v, S⟩ =
          some ⟨some luFinalSkipK, (v.1, v.2.1, v.2.2.1, none), S1⟩ := by
        rw [univTM_step_eq]
        simp only [univM, TM2.stepAux, hMem', List.head?_cons, Option.getD_some, cond_true,
          List.tail_cons, Function.update_of_ne (by decide : (9 : Fin 15) ≠ (6 : Fin 15)), hK1,
          List.replicate_zero, List.head?_nil, Option.isSome_none, cond_false, List.tail_nil]
        rfl
      have hskipK := run_skipUDrop (src := (6 : Fin 15)) (selfL := luFinalSkipK) (nextL := luFinalSkipS)
        rfl k' (encU s' ++ rest) S1 (v.1, v.2.1, v.2.2.1, none)
        (by simp [S1, List.append_assoc])
      let S2 := Function.update S1 (6 : Fin 15) (encU s' ++ rest)
      have hskipS := run_skipUDrop (src := (6 : Fin 15)) (selfL := luFinalSkipS) (nextL := luFinalRestK)
        rfl s' rest S2 (v.1, v.2.1, v.2.2.1, some false) (by simp [S2])
      let S3 := Function.update S2 (6 : Fin 15) rest
      have hrestK := run_moveStk (by decide : (14 : Fin 15) ≠ (9 : Fin 15)) (selfL := luFinalRestK) (nextL := luFinalScan)
        rfl (List.replicate t true) S3 (v.1, v.2.1, v.2.2.1, some false)
        (by simp [S3, S2, S1, hTmp])
      refine uMono (uCast (uStep hstep (uTrans hskipK (uTrans hskipS hrestK))) ?_ rfl) (by simp; omega)
      apply congrArg some; apply ucfg_eq rfl rfl
      intro j
      by_cases h1 : j = (14 : Fin 15)
      · subst h1; simp [S3, S2, S1]
      · by_cases h2 : j = (9 : Fin 15)
        · subst h2; simp [S3, S2, S1, h1]
        · by_cases h3 : j = (6 : Fin 15)
          · subst h3; simp [S3, S2, S1, h1, h2]
          · simp [S3, S2, S1, h1, h2, h3]
    | succ k1 =>
      let S1 := Function.update (Function.update (Function.update S
        (6 : Fin 15) (encU k' ++ encU s' ++ rest)) (9 : Fin 15) (List.replicate k1 true))
        (14 : Fin 15) (List.replicate (t + 1) true)
      have hstep : univTM.step ⟨some luFinalCmpK, v, S⟩ =
          some ⟨some luFinalCmpK, (v.1, v.2.1, v.2.2.1, some true), S1⟩ := by
        rw [univTM_step_eq]
        simp only [univM, TM2.stepAux, hMem', List.head?_cons, Option.getD_some, cond_true,
          List.tail_cons, Function.update_of_ne (by decide : (9 : Fin 15) ≠ (6 : Fin 15)), hK1,
          List.replicate_succ, Option.isSome_some,
          Function.update_of_ne (by decide : (14 : Fin 15) ≠ (9 : Fin 15)),
          Function.update_of_ne (by decide : (14 : Fin 15) ≠ (6 : Fin 15)), hTmp]
        rfl
      have hS1_sum : ∑ j : Fin 15, (S1 j).length ≤ ∑ j : Fin 15, (S j).length := by
        have hle : ∀ j : Fin 15, (S1 j).length + (if j = (9 : Fin 15) then 1 else 0) ≤
            (S j).length + (if j = (14 : Fin 15) then 1 else 0) := by
          intro j
          by_cases h1 : j = (14 : Fin 15)
          · subst h1; simp [S1, hTmp]
          · by_cases h2 : j = (9 : Fin 15)
            · subst h2; simp [S1, h1, hK1]
            · by_cases h3 : j = (6 : Fin 15)
              · subst h3; simp [S1, h1, h2, hMem']
              · simp [S1, h1, h2, h3]
        have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hle j)
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum
        omega
      have hrec := ih k1 (t + 1) s' rest S1 (v.1, v.2.1, v.2.2.1, some true)
        (by simp [S1]) (by simp [S1]) (by simp [S1])
      by_cases heq : k' = k1
      · have heq' : k' + 1 = k1 + 1 := by omega
        simp only [heq, ↓reduceIte] at hrec ⊢
        rcases hrec with ⟨S2, v2, ⟨⟨hM2, hA2, hO2, hSum2⟩⟩, hEv⟩
        refine ⟨S2, v2, ⟨⟨hM2, by rw [hA2]; simp [S1],
          by rw [hO2]; simp [S1], le_trans hSum2 hS1_sum⟩⟩, uStep hstep hEv⟩
      · have heq' : k' + 1 ≠ k1 + 1 := by omega
        simp only [heq, heq', ↓reduceIte] at hrec ⊢
        refine uMono (uCast (uStep hstep hrec) ?_ rfl) (by omega)
        apply congrArg some; apply ucfg_eq rfl rfl
        intro j
        by_cases h1 : j = (14 : Fin 15)
        · subst h1; simp [S1]
        · by_cases h2 : j = (9 : Fin 15)
          · subst h2; simp [S1]; omega
          · by_cases h3 : j = (6 : Fin 15)
            · subst h3; simp [S1, h1, h2]
            · simp [S1, h1, h2, h3]

private def univTM_finalScan (k1 acc : ℕ) :
    ∀ (mem : FlatMem) (S : UStk) (v : Univσ),
      S (6 : Fin 15) = encMem mem →
      S (9 : Fin 15) = List.replicate k1 true →
      S (10 : Fin 15) = List.replicate acc true →
      S (14 : Fin 15) = [] → S (1 : Fin 15) = [] →
      let outB : Bool := match memPeek k1 mem with | some s => s == acc | none => false
      EvalsToInTime univTM.step ⟨some luFinalScan, v, S⟩
        (some (haltList univTM [outB]))
        ((∑ j : Fin 15, (S j).length) + 4 * (encMem mem).length + 20) := by
  intro mem
  induction mem with
  | nil =>
    intro S v hMem _hK1 _hAcc _hTmp hOut
    have hstep : univTM.step ⟨some luFinalScan, v, S⟩ =
        some ⟨some (luClean false 0), (v.1, v.2.1, v.2.2.1, none), S⟩ := by
      rw [univTM_step_eq]
      have hM : S (6 : Fin 15) = [] := hMem
      simp only [univM, TM2.stepAux, hM, List.head?_nil, Option.isSome_none, cond_false]
      rfl
    exact uMono (uStep hstep (univTM_clean false S hOut _)) (by simp [encMem])
  | cons p rest ih =>
    rcases p with ⟨k', s'⟩
    intro S v hMem hK1 hAcc hTmp hOut
    let hd : Bool := k' != 0
    have hMhd : (S (6 : Fin 15)).head? = some hd := by
      cases k' with
      | zero => simp [hMem, encMem, encU, hd]
      | succ k' => simp [hMem, encMem, encU, List.replicate_succ, hd]
    have hstep1 : univTM.step ⟨some luFinalScan, v, S⟩ =
        some ⟨some luFinalCmpK, (v.1, v.2.1, v.2.2.1, some hd), S⟩ := by
      rw [univTM_step_eq]
      simp only [univM, TM2.stepAux, hMhd, Option.isSome_some, cond_true]
      rfl
    have hcmpK := univTM_finalCmpK k' k1 0 s' (encMem rest) S (v.1, v.2.1, v.2.2.1, some hd)
      hMem hK1 hTmp
    by_cases hk : k' = k1
    · subst hk
      simp only [↓reduceIte] at hcmpK
      rcases hcmpK with ⟨S1, v1, ⟨⟨hM1, hA1, hO1, hSum1⟩⟩, hEvK⟩
      have hcmpS := univTM_finalCmpS s' acc (encMem rest) S1 v1 hM1 (by rw [hA1, hAcc]) (by rw [hO1, hOut])
      have hout : (match memPeek k' ((k', s') :: rest) with | some s => s == acc | none => false) =
          (s' == acc) := by simp [memPeek]
      rw [hout]
      exact uMono (uStep hstep1 (uTrans hEvK hcmpS)) (by simp [encMem, encU]; omega)
    · simp only [hk, ↓reduceIte, Nat.add_zero] at hcmpK
      let S1 := Function.update (Function.update (Function.update S
        (6 : Fin 15) (encMem rest)) (9 : Fin 15) (List.replicate k1 true)) (14 : Fin 15) []
      have hS1_sum : ∑ j : Fin 15, (S1 j).length ≤ ∑ j : Fin 15, (S j).length := by
        apply Finset.sum_le_sum; intro j _
        by_cases h1 : j = (14 : Fin 15)
        · subst h1; simp [S1]
        · by_cases h2 : j = (9 : Fin 15)
          · subst h2; simp [S1, h1, hK1]
          · by_cases h3 : j = (6 : Fin 15)
            · subst h3; simp [S1, h1, h2, hMem, encMem, encU]; omega
            · simp [S1, h1, h2, h3]
      have hrec := ih S1 (v.1, v.2.1, v.2.2.1, none)
        (by simp [S1]) (by simp [S1])
        (by simp [S1, hAcc]) (by simp [S1])
        (by simp [S1, hOut])
      have hbeq : (k' == k1) = false := beq_false_of_ne hk
      have hpeek : memPeek k1 ((k', s') :: rest) = memPeek k1 rest := by simp [memPeek, hbeq]
      have hfull := uStep hstep1 (uTrans hcmpK hrec)
      rw [hpeek]
      exact uMono hfull (by simp [encMem, encU]; omega)


/- Phase 3d: Full simulation loop `univTM_simRun` -/

private lemma encMem_pop_le {k s : ℕ} {mem mem' : FlatMem} (h : memPop k mem = some (s, mem')) :
    (encMem mem').length ≤ (encMem mem).length := by
  induction mem generalizing mem' with
  | nil => simp [memPop] at h
  | cons p rest ih =>
    rcases p with ⟨k', s'⟩
    by_cases hk : k' = k
    · subst hk
      simp only [memPop, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simp [encMem]; omega
    · have hbeq : (k' == k) = false := beq_false_of_ne hk
      simp only [memPop, hbeq, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at h
      rcases h with ⟨⟨s₀, r'⟩, hr', hpair⟩
      rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
      have := ih hr'
      simp [encMem]; omega

private def mkSimStk (tBits progBits memBits : List Bool) (pc k1 acc : ℕ) : UStk :=
  fun k =>
    if k = (2 : Fin 15) then tBits
    else if k = (4 : Fin 15) then progBits
    else if k = (6 : Fin 15) then memBits
    else if k = (8 : Fin 15) then List.replicate pc true
    else if k = (9 : Fin 15) then List.replicate k1 true
    else if k = (10 : Fin 15) then List.replicate acc true
    else []

private lemma mkSimStk_sum (tBits progBits memBits : List Bool) (pc k1 acc : ℕ) :
    ∑ j : Fin 15, (mkSimStk tBits progBits memBits pc k1 acc j).length =
      tBits.length + progBits.length + memBits.length + pc + k1 + acc := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [mkSimStk]; omega

private def univTM_simRun (prog : List Instr) (k1 acc : ℕ) :
    ∀ (tBits : List Bool) (pc : ℕ) (mem : FlatMem) (v : Univσ),
      pc ≤ (encProg prog).length →
      let finalCfg := flatRun prog tBits.length ⟨some pc, mem⟩
      let outB : Bool :=
        match finalCfg.pc with
        | some _ => false
        | none => match memPeek k1 finalCfg.mem with | some s => s == acc | none => false
      EvalsToInTime univTM.step
        ⟨some luSimLoop, v, mkSimStk tBits (encProg prog) (encMem mem) pc k1 acc⟩
        (some (haltList univTM [outB]))
        ((tBits.length + 1) * (10 * ((encMem mem).length + tBits.length * (encProg prog).length) +
          12 * (encProg prog).length + k1 + acc + tBits.length + 80)) := by
  intro tBits
  induction tBits with
  | nil =>
    intro pc mem v hpc
    let S := mkSimStk [] (encProg prog) (encMem mem) pc k1 acc
    have hstep : univTM.step ⟨some luSimLoop, v, S⟩ =
        some ⟨some (luClean false 0), (v.1, v.2.1, v.2.2.1, none), S⟩ := by
      rw [univTM_step_eq]
      have hU : S (2 : Fin 15) = [] := rfl
      simp only [univM, TM2.stepAux, hU, List.head?_nil, Option.isSome_none, cond_false, List.tail_nil]
      apply congrArg some; apply ucfg_eq rfl rfl
      intro k; by_cases hk : k = (2 : Fin 15) <;> simp [hk, hU]
    have hcl := univTM_clean false S rfl (v.1, v.2.1, v.2.2.1, none)
    have hsum := mkSimStk_sum [] (encProg prog) (encMem mem) pc k1 acc
    dsimp only; simp only [List.length_nil, flatRun]
    refine uMono (uStep hstep hcl) ?_
    simp only [S] at hsum ⊢
    rw [hsum]
    simp only [List.length_nil, zero_mul, Nat.zero_add, Nat.add_zero, one_mul]
    omega
  | cons tb trems ih =>
    intro pc mem v hpc
    set P := (encProg prog).length
    let S := mkSimStk (tb :: trems) (encProg prog) (encMem mem) pc k1 acc
    let S1 := mkSimStk trems (encProg prog) (encMem mem) pc k1 acc
    have hstep1 : univTM.step ⟨some luSimLoop, v, S⟩ =
        some ⟨some luFetchSkip, (v.1, v.2.1, v.2.2.1, some tb), S1⟩ := by
      rw [univTM_step_eq]
      have hU : S (2 : Fin 15) = tb :: trems := rfl
      simp only [univM, TM2.stepAux, hU, List.head?_cons, Option.isSome_some, cond_true, List.tail_cons]
      apply congrArg some; apply ucfg_eq rfl rfl
      intro k; by_cases hk : k = (2 : Fin 15)
      · subst hk; simp [S, S1, mkSimStk]
      · simp [S, S1, mkSimStk, hk]
    have hskip := univTM_fetchSkip pc prog S1 (v.1, v.2.1, v.2.2.1, some tb) rfl rfl rfl rfl
    have hS1_sum := mkSimStk_sum trems (encProg prog) (encMem mem) pc k1 acc
    cases hdrop : prog.drop pc with
    | nil =>
      simp only [hdrop] at hskip
      rcases hskip with ⟨Sf, vf, ⟨⟨hM, hK1, hAcc, hTmp, hOut, hSum⟩⟩, hEvSkip⟩
      have hfin := univTM_finalScan k1 acc mem Sf vf hM hK1 hAcc hTmp hOut
      have hget : prog[pc]? = none := by
        rw [List.getElem?_eq_none_iff]
        have := List.drop_eq_nil_iff.mp hdrop; omega
      have hrun : flatRun prog (tb :: trems).length ⟨some pc, mem⟩ = ⟨none, mem⟩ := by
        simp only [List.length_cons, flatRun, flatStep, hget, flatRun_halted]
      have hcomb := uStep hstep1 (uTrans hEvSkip hfin)
      dsimp only; rw [hrun]; dsimp only
      refine uMono hcomb ?_
      simp only [S1] at hS1_sum hSum
      have : (encMem mem).length + trems.length * P ≤ (encMem mem).length + (trems.length + 1) * P := by
        have := Nat.mul_le_mul_right P (Nat.le_add_right trems.length 1); omega
      have hmul_le : 1 * (10 * ((encMem mem).length + (trems.length + 1) * P) +
            12 * P + k1 + acc + (trems.length + 1) + 80) ≤
          (trems.length + 1 + 1) * (10 * ((encMem mem).length + (trems.length + 1) * P) +
            12 * P + k1 + acc + (trems.length + 1) + 80) :=
        Nat.mul_le_mul_right _ (by omega)
      simp only [List.length_cons, one_mul] at hmul_le ⊢
      dsimp only [P] at *
      omega
    | cons instr ps =>
      simp only [hdrop] at hskip
      have hget : prog[pc]? = some instr := by
        have hlt : pc < prog.length := by
          by_contra hge; push Not at hge
          have := List.drop_eq_nil_of_le hge; rw [hdrop] at this; cases this
        have h1 : prog[pc] = (prog.drop pc)[0]'(by rw [hdrop]; simp) := by simp
        rw [List.getElem?_eq_getElem hlt, h1]; simp [hdrop]
      have hfb := getElem?_prog_bounds hget
      let S2 := Function.update (Function.update (Function.update S1 (8 : Fin 15) [])
        (4 : Fin 15) (encProg (instr :: ps)))
        (5 : Fin 15) ((((prog.take pc).map encInstr).flatten).reverse ++ S1 (5 : Fin 15))
      have hread := univTM_fetchRead prog pc instr ps hdrop S2 (v.1, v.2.1, v.2.2.1, none)
        (by simp [S2])
        (by simp [S2, S1, mkSimStk])
        (by simp [S2, S1, mkSimStk])
        (by simp [S2, S1, mkSimStk])
        (by simp [S2, S1, mkSimStk])
        (by simp [S2, S1, mkSimStk])
      let S3 := Function.update (Function.update (Function.update (Function.update
        (Function.update (Function.update S2 (4 : Fin 15) (encProg prog)) (5 : Fin 15) [])
        (3 : Fin 15) (List.replicate instr.k true)) (11 : Fin 15) (List.replicate instr.sym true))
        (12 : Fin 15) (List.replicate instr.yesNext true)) (13 : Fin 15) (List.replicate instr.noNext true)
      have hfetch := uStep hstep1 (uTrans hskip hread)
      -- Dispatch on `instr.isHalt`, `instr.isPush`
      cases hh : instr.isHalt with
      | true =>
        have hstepD : univTM.step ⟨some luDispatch, (instr.isHalt, instr.isPush, instr.keep, none), S3⟩ =
            some ⟨some luFinalScan, (instr.isHalt, instr.isPush, instr.keep, none), S3⟩ := by
          rw [univTM_step_eq]; simp only [univM, TM2.stepAux, hh, cond_true]; rfl
        have hfin := univTM_finalScan k1 acc mem S3 (instr.isHalt, instr.isPush, instr.keep, none)
          (by simp [S3, S2, S1, mkSimStk])
          (by simp [S3, S2, S1, mkSimStk])
          (by simp [S3, S2, S1, mkSimStk])
          (by simp [S3, S2, S1, mkSimStk])
          (by simp [S3, S2, S1, mkSimStk])
        have hS3_sum : ∑ j : Fin 15, (S3 j).length ≤
            trems.length + P + (encMem mem).length + k1 + acc + P := by
          have h1 : ∀ j : Fin 15, (S3 j).length + (if j = (8 : Fin 15) then pc else 0) ≤
              (S1 j).length + (if j = (3 : Fin 15) then instr.k else 0) +
              (if j = (11 : Fin 15) then instr.sym else 0) +
              (if j = (12 : Fin 15) then instr.yesNext else 0) +
              (if j = (13 : Fin 15) then instr.noNext else 0) := by
            intro j
            fin_cases j <;> simp [S3, S2, S1, mkSimStk]
          have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => h1 j)
          simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum
          change ∑ j : Fin 15, (S1 j).length = _ at hS1_sum
          dsimp only [P] at *
          omega
        have hrun : flatRun prog (tb :: trems).length ⟨some pc, mem⟩ = ⟨none, mem⟩ := by
          simp only [List.length_cons, flatRun, flatStep, hget, flatStepInstr, hh, ↓reduceIte, flatRun_halted]
        dsimp only; rw [hrun]; dsimp only
        refine uMono (uTrans hfetch (uStep hstepD hfin)) ?_
        have hmul_le : 1 * (10 * ((encMem mem).length + (trems.length + 1) * P) +
              12 * P + k1 + acc + (trems.length + 1) + 80) ≤
            (trems.length + 1 + 1) * (10 * ((encMem mem).length + (trems.length + 1) * P) +
              12 * P + k1 + acc + (trems.length + 1) + 80) :=
          Nat.mul_le_mul_right _ (by omega)
        simp only [List.length_cons, one_mul] at hmul_le ⊢
        omega
      | false =>
        cases hp : instr.isPush with
        | true =>
          let S4 := Function.update S3 (6 : Fin 15) (false :: S3 (6 : Fin 15))
          have hstepD : univTM.step ⟨some luDispatch, (instr.isHalt, instr.isPush, instr.keep, none), S3⟩ =
              some ⟨some luPushSym, (instr.isHalt, instr.isPush, instr.keep, none), S4⟩ := by
            rw [univTM_step_eq]; simp only [univM, TM2.stepAux, hh, hp, cond_false, cond_true]; rfl
          have hps := univTM_pushSym instr.sym S4 (instr.isHalt, instr.isPush, instr.keep, none)
            (by simp [S4, S3])
          let S5 := Function.update (Function.update S4 (11 : Fin 15) []) (6 : Fin 15)
            (false :: List.replicate instr.sym true ++ S4 (6 : Fin 15))
          have hpk := run_moveStk (by decide : (3 : Fin 15) ≠ (6 : Fin 15)) (selfL := luPushK) (nextL := luFinYesW) rfl
            (List.replicate instr.k true) S5 (instr.isHalt, instr.isPush, instr.keep, none)
            (by simp [S5, S4, S3])
          let S6 := Function.update (Function.update S5 (3 : Fin 15) []) (6 : Fin 15)
            ((List.replicate instr.k true).reverse ++ S5 (6 : Fin 15))
          have hfin := univTM_finYes S6 (instr.isHalt, instr.isPush, instr.keep, none) instr.yesNext
            (by simp [S6, S5, S4, S3, S2])
            (by simp [S6, S5, S4, S3])
          have hS6_lens : (S6 (3 : Fin 15)).length = 0 ∧ (S6 (11 : Fin 15)).length = 0 ∧ (S6 (13 : Fin 15)).length = instr.noNext := by
            simp [S6, S5, S4, S3]
          let mem' : FlatMem := (instr.k, instr.sym) :: mem
          have hS7_eq : Function.update (Function.update (Function.update (Function.update
              (Function.update S6 (3 : Fin 15) []) (11 : Fin 15) []) (13 : Fin 15) []) (12 : Fin 15) [])
              (8 : Fin 15) (List.replicate instr.yesNext true) =
              mkSimStk trems (encProg prog) (encMem mem') instr.yesNext k1 acc := by
            funext j
            fin_cases j <;> simp [S6, S5, S4, S3, S2, S1, mkSimStk, mem', encMem, encU, List.append_assoc]
          have hrec := ih instr.yesNext mem' (instr.isHalt, instr.isPush, instr.keep, none) (by omega)
          have hstep_all := uTrans hfetch (uStep hstepD (uTrans hps (uTrans hpk (uCast hfin (by rw [hS7_eq]; rfl) rfl))))
          have hfull := uTrans hstep_all hrec
          have hrun : flatRun prog (tb :: trems).length ⟨some pc, mem⟩ =
              flatRun prog trems.length ⟨some instr.yesNext, mem'⟩ := by
            simp [flatRun, flatStep, hget, flatStepInstr, hh, hp, mem']
          rw [hrun]
          refine uMono hfull ?_
          have hmem'_le : (encMem mem').length + trems.length * P ≤
              (encMem mem).length + (trems.length + 1) * P := by
            have h1 : (encMem mem').length = instr.k + 1 + (instr.sym + 1) + (encMem mem).length := by
              simp [mem', encMem, encU]; omega
            rw [Nat.add_mul, one_mul]; omega
          have hbound_rec :
              (trems.length + 1) * (10 * ((encMem mem').length + trems.length * P) +
                12 * P + k1 + acc + trems.length + 80) ≤
              (trems.length + 1) * (10 * ((encMem mem).length + (trems.length + 1) * P) +
                12 * P + k1 + acc + (trems.length + 1) + 80) :=
            Nat.mul_le_mul_left _ (by omega)
          have hone :
              (encProg prog).length + 1 + (2 * (encProg prog).length + 2) + 1 +
                (instr.sym + 1 + (instr.k + 1 + ((S6 (3 : Fin 15)).length + (S6 (11 : Fin 15)).length + (S6 (13 : Fin 15)).length + instr.yesNext + 4)) + 1) ≤
              10 * ((encMem mem).length + (trems.length + 1) * P) +
                12 * P + k1 + acc + (trems.length + 1) + 80 := by
            simp only [hS6_lens.1, hS6_lens.2.1, hS6_lens.2.2]; omega
          have hsplit : (trems.length + 1 + 1) * (10 * ((encMem mem).length + (trems.length + 1) * P) +
                12 * P + k1 + acc + (trems.length + 1) + 80) =
              (10 * ((encMem mem).length + (trems.length + 1) * P) +
                12 * P + k1 + acc + (trems.length + 1) + 80) +
              (trems.length + 1) * (10 * ((encMem mem).length + (trems.length + 1) * P) +
                12 * P + k1 + acc + (trems.length + 1) + 80) := by ring
          simp only [List.length_cons, List.length_replicate, hS6_lens.1, hS6_lens.2.1, hS6_lens.2.2] at hsplit ⊢
          dsimp only [P] at *
          omega
        | false =>
          have hstepD : univTM.step ⟨some luDispatch, (instr.isHalt, instr.isPush, instr.keep, none), S3⟩ =
              some ⟨some luScanMem, (instr.isHalt, instr.isPush, instr.keep, none), S3⟩ := by
            rw [univTM_step_eq]; simp only [univM, TM2.stepAux, hh, hp, cond_false]; rfl
          have hscan := univTM_scanMem instr.keep instr.k instr.sym instr.yesNext instr.noNext
            mem [] S3 (instr.isHalt, instr.isPush, instr.keep, none) rfl (by simp)
            (by simp [S3, S2, S1, mkSimStk])
            (by simp [S3, S2, S1, mkSimStk, encMem])
            (by simp [S3])
            (by simp [S3])
            (by simp [S3])
            (by simp [S3])
            (by simp [S3, S2, S1, mkSimStk])
            (by simp [S3, S2])
          let res := flatStepInstr ⟨false, false, instr.keep, instr.k, instr.sym, instr.yesNext, instr.noNext⟩ ([] ++ mem)
          have hinstr_eq : instr = ⟨false, false, instr.keep, instr.k, instr.sym, instr.yesNext, instr.noNext⟩ := by
            cases instr; simp_all
          have hres_pc : res.pc = some (res.pc.getD 0) ∧ res.pc.getD 0 ≤ P ∧
              (encMem res.mem).length ≤ (encMem mem).length := by
            dsimp [res, flatStepInstr]
            cases hpop : memPop instr.k mem with
            | none =>
              cases h0 : (instr.sym == 0) <;> simp <;> omega
            | some p =>
              rcases p with ⟨s', mem'⟩
              have hle := encMem_pop_le hpop
              cases hs : (s' == instr.sym)
              · simp [hs]; omega
              · cases instr.keep <;> simp [hs] <;> omega
          have hS_next : Function.update (Function.update (Function.update (Function.update
              (Function.update (Function.update (Function.update (Function.update S3
                (6 : Fin 15) (encMem res.mem)) (7 : Fin 15) []) (3 : Fin 15) []) (11 : Fin 15) []) (14 : Fin 15) []) (12 : Fin 15) []) (13 : Fin 15) [])
              (8 : Fin 15) (List.replicate (res.pc.getD 0) true) =
              mkSimStk trems (encProg prog) (encMem res.mem) (res.pc.getD 0) k1 acc := by
            funext j
            fin_cases j <;> simp [S3, S2, S1, mkSimStk]
          have hrec := ih (res.pc.getD 0) res.mem (instr.isHalt, instr.isPush, instr.keep, none) hres_pc.2.1
          have hstep_all := uTrans hfetch (uStep hstepD (uCast hscan (by dsimp only [res] at hS_next; rw [hS_next]; rfl) rfl))
          have hfull := uTrans hstep_all hrec
          have hrun : flatRun prog (tb :: trems).length ⟨some pc, mem⟩ =
              flatRun prog trems.length ⟨some (res.pc.getD 0), res.mem⟩ := by
            have hst : flatStep prog ⟨some pc, mem⟩ = ⟨some (res.pc.getD 0), res.mem⟩ := by
              simp only [flatStep, hget]
              have : flatStepInstr instr mem = res := by
                dsimp [res]; rw [← hinstr_eq]
              rw [this]; cases hres : res with | mk rpc rmem =>
                rw [hres] at hres_pc; simp; exact hres_pc.1
            simp only [List.length_cons, flatRun, hst]
          rw [hrun]
          refine uMono hfull ?_
          have hmem'_le : (encMem res.mem).length + trems.length * P ≤
              (encMem mem).length + (trems.length + 1) * P := by
            have := Nat.mul_le_mul_right P (Nat.le_add_right trems.length 1); omega
          have hbound_rec :
              (trems.length + 1) * (10 * ((encMem res.mem).length + trems.length * P) +
                12 * P + k1 + acc + trems.length + 80) ≤
              (trems.length + 1) * (10 * ((encMem mem).length + (trems.length + 1) * P) +
                12 * P + k1 + acc + (trems.length + 1) + 80) :=
            Nat.mul_le_mul_left _ (by omega)
          have hone :
              (encProg prog).length + 1 + (2 * (encProg prog).length + 2) + 1 +
                (6 * (encMem mem).length + 2 * (encMem []).length +
                  4 * (instr.k + instr.sym) + instr.yesNext + instr.noNext + 30 + 1) ≤
              10 * ((encMem mem).length + (trems.length + 1) * P) +
                12 * P + k1 + acc + (trems.length + 1) + 80 := by
            simp only [encMem, List.length_nil]; omega
          have hsplit : (trems.length + 1 + 1) * (10 * ((encMem mem).length + (trems.length + 1) * P) +
                12 * P + k1 + acc + (trems.length + 1) + 80) =
              (10 * ((encMem mem).length + (trems.length + 1) * P) +
                12 * P + k1 + acc + (trems.length + 1) + 80) +
              (trems.length + 1) * (10 * ((encMem mem).length + (trems.length + 1) * P) +
                12 * P + k1 + acc + (trems.length + 1) + 80) := by ring
          simp only [List.length_cons] at hsplit ⊢
          omega

/- Phase 5: Main Theorem `isPolyTime_evalUniversal` -/

private lemma undelimit_len_lt {l x rest : List Bool} (h : undelimit l = some (x, rest)) :
    rest.length + 2 * x.length + 1 = l.length := by
  induction x generalizing l rest with
  | nil =>
    cases l with
    | nil => simp [undelimit] at h
    | cons b tl =>
      cases b
      · simp only [undelimit, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, rfl⟩; simp
      · cases tl with
        | nil => simp [undelimit] at h
        | cons b2 r2 => simp [undelimit] at h
  | cons b tl ih =>
    cases l with
    | nil => simp [undelimit] at h
    | cons b0 r0 =>
      cases b0
      · simp [undelimit] at h
      · cases r0 with
        | nil => simp [undelimit] at h
        | cons b1 r1 =>
          simp only [undelimit, Option.map_eq_some_iff] at h
          rcases h with ⟨⟨x', r'⟩, hx', hpair⟩
          dsimp only at hpair
          cases hpair
          have := ih hx'
          simp; omega

private lemma encMem_initFlatMem_len (k0 : ℕ) (bits : List Bool) :
    (encMem (initFlatMem k0 bits)).length ≤ bits.length * (k0 + 4) := by
  induction bits with
  | nil => simp [initFlatMem, encMem]
  | cons b tl ih =>
    cases b <;>
    · simp only [initFlatMem, List.map_cons, encMem, encU, List.length_append, List.length_replicate,
        List.length_cons, List.length_nil, Bool.false_eq_true, ↓reduceIte] at ih ⊢
      nlinarith

private lemma bitEncode_pair_len (u w : List Bool) :
    (bitEncode (u, w)).length = 6 * u.length + 1 + 3 * w.length := by
  have h1 : ∀ l : List Bool, (bitEncode l).length = 3 * l.length := by
    intro l; rw [bitEncode_listBool_eq]
    induction l with
    | nil => rfl
    | cons _ tl ih => simp [ih]; omega
  rw [bitEncode_pair_eq, List.length_append, length_delimit, h1 u, h1 w]; omega

private lemma univ_poly_bound (L : ℕ) :
    (L + 1) * (10 * (L * (L + 4) + L * L) + 15 * L + 80) + L * (2 * L + 3) + 50 * L + 400 ≤
      500 * (L + 1) ^ 3 + 500 := by
  nlinarith [sq_nonneg L]

theorem isPolyTime_evalUniversal : IsPolyTime evalUniversal := by
  let timePoly : Polynomial ℕ :=
    Polynomial.C 500 * (Polynomial.X + 1) ^ 3 + Polynomial.C 500
  refine ⟨{
    tm := univTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := timePoly
    outputsFun := fun p => ?_ }⟩
  rcases p with ⟨u, w⟩
  set L := (bitEncode (u, w)).length with hL_def
  have hL_eq : L = 6 * u.length + 1 + 3 * w.length := bitEncode_pair_len u w
  have hu_le : u.length ≤ L := by omega
  have hw_le : w.length ≤ L := by omega
  have htime : timePoly.eval L = 500 * (L + 1) ^ 3 + 500 := by simp [timePoly]
  have hpoly_lin : 50 * L + 500 ≤ timePoly.eval L := by
    rw [htime]
    have h1 : L + 1 ≤ (L + 1) ^ 3 := Nat.le_self_pow (by omega) (L + 1)
    omega
  change EvalsToInTime univTM.step
    (initList univTM (List.map (Equiv.refl Bool).invFun (bitEncode (u, w))))
    (some (haltList univTM (List.map (Equiv.refl Bool).invFun (bitEncode (evalUniversal (u, w))))))
    (timePoly.eval L)
  have hinit_map : List.map (Equiv.refl Bool).invFun (bitEncode (u, w)) = bitEncode (u, w) :=
    List.map_id _
  have hhalt_map : List.map (Equiv.refl Bool).invFun (bitEncode (evalUniversal (u, w))) =
      [evalUniversal (u, w)] := rfl
  rw [hinit_map, hhalt_map]
  -- Phase 0: Unpack `(u, w)` -> `S_uw` with `(2 : Fin 15) = u, (3 : Fin 15) = w`, all other stacks `[]`
  let S0 : UStk := (initList univTM (bitEncode (u, w))).stk
  have hS0_in : S0 (0 : Fin 15) = delimit (bitEncode u) ++ bitEncode w := by simp [S0, initList, univTM, bitEncode_pair_eq]
  have hS0_ne : ∀ k : Fin 15, k ≠ (0 : Fin 15) → S0 k = [] := fun k hk => by simp [S0, initList, univTM, hk]
  have hU := univTM_unpackU u w [] S0 initUσ hS0_in (hS0_ne (5 : Fin 15) (by decide))
  let S1 := Function.update (Function.update S0 (0 : Fin 15) (bitEncode w)) (5 : Fin 15) (u.reverse ++ [])
  have hW := univTM_unpackW w [] S1 (false, false, false, some false) (by simp [S1])
    (by simp [S1, hS0_ne (7 : Fin 15) (by decide)])
  let S2 := Function.update (Function.update S1 (0 : Fin 15) []) (7 : Fin 15) (w.reverse ++ [])
  have hRevU := run_moveStk (by decide : (5 : Fin 15) ≠ (2 : Fin 15)) (selfL := luRevU) (nextL := luRevW) rfl
    u.reverse S2 (false, false, false, none) (by simp [S2, S1])
  let S3 := Function.update (Function.update S2 (5 : Fin 15) []) (2 : Fin 15) (u.reverse.reverse ++ S2 (2 : Fin 15))
  have hRevW := run_moveStk (by decide : (7 : Fin 15) ≠ (3 : Fin 15)) (selfL := luRevW) (nextL := luParseProg) rfl
    w.reverse S3 (false, false, false, none) (by simp [S3, S2])
  let S_uw : UStk := fun k => if k = (2 : Fin 15) then u else if k = (3 : Fin 15) then w else []
  have hS_uw_eq : Function.update (Function.update S3 (7 : Fin 15) []) (3 : Fin 15) (w.reverse.reverse ++ S3 (3 : Fin 15)) = S_uw := by
    funext k
    by_cases h1 : k = (3 : Fin 15)
    · subst h1; simp [S3, S2, S1, S_uw, hS0_ne (3 : Fin 15) (by decide)]
    · by_cases h2 : k = (2 : Fin 15)
      · subst h2; simp [S3, S2, S1, S_uw, h1, hS0_ne (2 : Fin 15) (by decide)]
      · by_cases h3 : k = (7 : Fin 15)
        · subst h3; simp [S3, S2, S1, S_uw, h1, h2]
        · by_cases h4 : k = (5 : Fin 15)
          · subst h4; simp [S3, S2, S1, S_uw, h1, h2, h3]
          · by_cases h5 : k = (0 : Fin 15)
            · subst h5; simp [S3, S2, S1, S_uw, h1, h2, h3, h4]
            · simp [S3, S2, S1, S_uw, h1, h2, h3, h4, h5, hS0_ne k h5]
  have hPhase0 : EvalsToInTime univTM.step (initList univTM (bitEncode (u, w)))
      (some ⟨some luParseProg, (false, false, false, none), S_uw⟩)
      (2 * u.length + 2 * w.length + 4) := by
    have h0 := uTrans hU (uTrans hW (uTrans hRevU (uCast hRevW (by rw [hS_uw_eq]; rfl) rfl)))
    exact uCast h0 rfl (by simp; omega)
  have hS_uw_sum : ∑ j : Fin 15, (S_uw j).length = u.length + w.length := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
        Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
        Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
        Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp [S_uw]
  -- Phase 1: Parse `parseInstance u`
  have hPProg := univTM_parseProgAux u.length u le_rfl S_uw (false, false, false, none) rfl rfl
  unfold evalUniversal parseInstance
  cases hpp : parseProg u with
  | none =>
    simp only [hpp] at hPProg ⊢
    exact uMono (uTrans hPhase0 hPProg) (by rw [hS_uw_sum]; omega)
  | some pp =>
    rcases pp with ⟨prog, r1⟩
    simp only [hpp] at hPProg ⊢
    have hrevP := parseProg_encProg_rev hpp
    have hP_le : (encProg prog).length + r1.length = u.length := by
      rw [hrevP, List.length_append]
    let Sp1 := Function.update (Function.update S_uw (2 : Fin 15) r1) (5 : Fin 15) ((encProg prog).reverse ++ S_uw (5 : Fin 15))
    have hRevP := run_moveStk (by decide : (5 : Fin 15) ≠ (4 : Fin 15)) (selfL := luRevProg) (nextL := luParseK0)
      rfl (encProg prog).reverse Sp1 (false, false, false, some false) (by simp [Sp1, S_uw])
    let Sp2 := Function.update (Function.update Sp1 (5 : Fin 15) []) (4 : Fin 15) ((encProg prog).reverse.reverse ++ Sp1 (4 : Fin 15))
    have hSp2_sum : ∑ j : Fin 15, (Sp2 j).length = u.length + w.length := by
      have h1 : ∑ j : Fin 15, (Sp1 j).length = u.length + w.length := by
        rw [← hS_uw_sum]
        exact sum_lengths_eq_of_move_list (by decide : (2 : Fin 15) ≠ (5 : Fin 15)) S_uw (encProg prog) r1 hrevP
      have h2 := sum_lengths_eq_of_move_list (by decide : (5 : Fin 15) ≠ (4 : Fin 15)) Sp1 (encProg prog).reverse []
        (by simp [Sp1, S_uw])
      rw [← h1]
      simpa [Sp2, Sp1, S_uw] using h2
    have hPK0 := run_parseU (by decide : (2 : Fin 15) ≠ (8 : Fin 15)) (by decide : (8 : Fin 15) ≠ (1 : Fin 15))
      (selfL := luParseK0) (nextL := luParseK1) rfl r1 Sp2 (false, false, false, none)
      (by simp [Sp2, Sp1]) (by simp [Sp2, Sp1, S_uw])
    cases hpk0 : parseU r1 with
    | none =>
      simp only [hpk0] at hPK0 ⊢
      exact uMono (uTrans hPhase0 (uTrans hPProg (uTrans hRevP hPK0)))
        (by simp only [List.length_reverse]; rw [hSp2_sum]; omega)
    | some pk0 =>
      rcases pk0 with ⟨k0, r2⟩
      simp only [hpk0] at hPK0 ⊢
      have hk0_len := parseU_len_lt hpk0
      let Sp3 := Function.update (Function.update Sp2 (2 : Fin 15) r2) (8 : Fin 15) (List.replicate k0 true ++ Sp2 (8 : Fin 15))
      have hSp3_sum : ∑ j : Fin 15, (Sp3 j).length ≤ u.length + w.length := by
        have hle : ∀ j : Fin 15, (Sp3 j).length + (if j = (2 : Fin 15) then k0 + 1 else 0) =
            (Sp2 j).length + (if j = (8 : Fin 15) then k0 else 0) := by
          intro j
          by_cases j1 : j = (8 : Fin 15)
          · subst j1; simp [Sp3]; omega
          · by_cases j2 : j = (2 : Fin 15)
            · subst j2; simp [Sp3, Sp2, Sp1, j1]; omega
            · simp [Sp3, j1, j2]
        have hsum := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl (fun j _ => hle j)
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum
        omega
      have hPK1 := run_parseU (by decide : (2 : Fin 15) ≠ (9 : Fin 15)) (by decide : (9 : Fin 15) ≠ (1 : Fin 15))
        (selfL := luParseK1) (nextL := luParseAcc) rfl r2 Sp3 (false, false, false, some false)
        (by simp [Sp3]) (by simp [Sp3, Sp2, Sp1, S_uw])
      cases hpk1 : parseU r2 with
      | none =>
        simp only [hpk1] at hPK1 ⊢
        exact uMono (uTrans hPhase0 (uTrans hPProg (uTrans hRevP (uTrans hPK0 hPK1))))
          (by simp only [List.length_reverse]; omega)
      | some pk1 =>
        rcases pk1 with ⟨k1, r3⟩
        simp only [hpk1] at hPK1 ⊢
        have hk1_len := parseU_len_lt hpk1
        let Sp4 := Function.update (Function.update Sp3 (2 : Fin 15) r3) (9 : Fin 15) (List.replicate k1 true ++ Sp3 (9 : Fin 15))
        have hSp4_sum : ∑ j : Fin 15, (Sp4 j).length ≤ u.length + w.length := by
          have hle : ∀ j : Fin 15, (Sp4 j).length + (if j = (2 : Fin 15) then k1 + 1 else 0) =
              (Sp3 j).length + (if j = (9 : Fin 15) then k1 else 0) := by
            intro j
            by_cases j1 : j = (9 : Fin 15)
            · subst j1; simp [Sp4]; omega
            · by_cases j2 : j = (2 : Fin 15)
              · subst j2; simp [Sp4, Sp3, j1]; omega
              · simp [Sp4, j1, j2]
          have hsum := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl (fun j _ => hle j)
          simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum
          omega
        have hPAcc := run_parseU (by decide : (2 : Fin 15) ≠ (10 : Fin 15)) (by decide : (10 : Fin 15) ≠ (1 : Fin 15))
          (selfL := luParseAcc) (nextL := luParseX) rfl r3 Sp4 (false, false, false, some false)
          (by simp [Sp4]) (by simp [Sp4, Sp3, Sp2, Sp1, S_uw])
        cases hpacc : parseU r3 with
        | none =>
          simp only [hpacc] at hPAcc ⊢
          exact uMono (uTrans hPhase0 (uTrans hPProg (uTrans hRevP (uTrans hPK0 (uTrans hPK1 hPAcc)))))
            (by simp only [List.length_reverse]; omega)
        | some pacc =>
          rcases pacc with ⟨accSym, r4⟩
          simp only [hpacc] at hPAcc ⊢
          have hacc_len := parseU_len_lt hpacc
          let Sp5 := Function.update (Function.update Sp4 (2 : Fin 15) r4) (10 : Fin 15) (List.replicate accSym true ++ Sp4 (10 : Fin 15))
          have hSp5_sum : ∑ j : Fin 15, (Sp5 j).length ≤ u.length + w.length := by
            have hle : ∀ j : Fin 15, (Sp5 j).length + (if j = (2 : Fin 15) then accSym + 1 else 0) =
                (Sp4 j).length + (if j = (10 : Fin 15) then accSym else 0) := by
              intro j
              by_cases j1 : j = (10 : Fin 15)
              · subst j1; simp [Sp5]; omega
              · by_cases j2 : j = (2 : Fin 15)
                · subst j2; simp [Sp5, Sp4, j1]; omega
                · simp [Sp5, j1, j2]
            have hsum := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl (fun j _ => hle j)
            simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum
            omega
          have hPX := univTM_parseXAux r4.length r4 le_rfl Sp5 (false, false, false, some false)
            (by simp [Sp5]) (by simp [Sp5, Sp4, Sp3, Sp2, Sp1, S_uw])
          cases hpx : undelimit r4 with
          | none =>
            simp only [hpx] at hPX ⊢
            exact uMono (uTrans hPhase0 (uTrans hPProg (uTrans hRevP (uTrans hPK0
              (uTrans hPK1 (uTrans hPAcc hPX)))))) (by simp only [List.length_reverse]; omega)
          | some px =>
            rcases px with ⟨x, r5⟩
            simp only [hpx] at hPX ⊢
            have hx_len := undelimit_len_lt hpx
            let Sp6 := Function.update (Function.update Sp5 (2 : Fin 15) r5) (11 : Fin 15) (x.reverse ++ Sp5 (11 : Fin 15))
            have hRevX := run_moveStk (by decide : (11 : Fin 15) ≠ (12 : Fin 15)) (selfL := luRevX) (nextL := luParseW)
              rfl x.reverse Sp6 (false, false, false, some false) (by simp [Sp6, Sp5, Sp4, Sp3, Sp2, Sp1, S_uw])
            let Sp7 := Function.update (Function.update Sp6 (11 : Fin 15) []) (12 : Fin 15) (x.reverse.reverse ++ Sp6 (12 : Fin 15))
            have hSp7_sum : ∑ j : Fin 15, (Sp7 j).length ≤ u.length + w.length := by
              have hle : ∀ j : Fin 15, (Sp7 j).length + (if j = (2 : Fin 15) then 2 * x.length + 1 else 0) =
                  (Sp5 j).length + (if j = (12 : Fin 15) then x.length else 0) := by
                intro j
                by_cases j1 : j = (12 : Fin 15)
                · subst j1; simp [Sp7, Sp6]; omega
                · by_cases j2 : j = (11 : Fin 15)
                  · subst j2; simp [Sp7, Sp6, Sp5, Sp4, Sp3, Sp2, Sp1, S_uw, j1]
                  · by_cases j3 : j = (2 : Fin 15)
                    · subst j3; simp [Sp7, Sp6, Sp5, j1, j2]; omega
                    · simp [Sp7, Sp6, j1, j2, j3]
              have hsum := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl (fun j _ => hle j)
              simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum
              omega
            have hPW := run_parseU (by decide : (2 : Fin 15) ≠ (11 : Fin 15)) (by decide : (11 : Fin 15) ≠ (1 : Fin 15))
              (selfL := luParseW) (nextL := luCheckW) rfl r5 Sp7 (false, false, false, none)
              (by simp [Sp7, Sp6]) (by simp [Sp7, Sp6, Sp5, Sp4, Sp3, Sp2, Sp1, S_uw])
            cases hpw : parseU r5 with
            | none =>
              simp only [hpw] at hPW ⊢
              exact uMono (uTrans hPhase0 (uTrans hPProg (uTrans hRevP (uTrans hPK0
                (uTrans hPK1 (uTrans hPAcc (uTrans hPX (uTrans hRevX hPW))))))))
                (by simp only [List.length_reverse]; omega)
            | some pw =>
              rcases pw with ⟨W, r6⟩
              simp only [hpw] at hPW ⊢
              have hW_len := parseU_len_lt hpw
              let Sp8 := Function.update (Function.update Sp7 (2 : Fin 15) r6) (11 : Fin 15) (List.replicate W true ++ Sp7 (11 : Fin 15))
              have hSp8_sum : ∑ j : Fin 15, (Sp8 j).length ≤ u.length + w.length := by
                have hle : ∀ j : Fin 15, (Sp8 j).length + (if j = (2 : Fin 15) then W + 1 else 0) =
                    (Sp7 j).length + (if j = (11 : Fin 15) then W else 0) := by
                  intro j
                  by_cases j1 : j = (11 : Fin 15)
                  · subst j1; simp [Sp8]; omega
                  · by_cases j2 : j = (2 : Fin 15)
                    · subst j2; simp [Sp8, Sp7, Sp6, j1]; omega
                    · simp [Sp8, j1, j2]
                have hsum := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl (fun j _ => hle j)
                simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum
                omega
              have hP01 := uTrans hPhase0 (uTrans hPProg (uTrans hRevP (uTrans hPK0
                (uTrans hPK1 (uTrans hPAcc (uTrans hPX (uTrans hRevX hPW)))))))
              -- Phase 2: Check `w.length ≤ W`
              have hChkW := univTM_checkW w W Sp8 (false, false, false, some false)
                (by simp [Sp8, Sp7, Sp6, Sp5, Sp4, Sp3, Sp2, Sp1, S_uw])
                (by simp [Sp8, Sp7])
                (by simp [Sp8, Sp7, Sp6, Sp5, Sp4, Sp3, Sp2, Sp1, S_uw])
              by_cases hleW : w.length ≤ W
              · simp only [hleW, ↓reduceIte] at hChkW ⊢
                let Sc1 := Function.update (Function.update (Function.update Sp8 (3 : Fin 15) []) (11 : Fin 15)
                  (List.replicate (W - w.length) true)) (7 : Fin 15) (w.reverse ++ Sp8 (7 : Fin 15))
                have hDrain := run_drainStk (src := (11 : Fin 15)) (selfL := luDrainWLim) (nextL := luRestW) rfl
                  (List.replicate (W - w.length) true) Sc1 (false, false, false, none) (by simp [Sc1])
                let Sc2 := Function.update Sc1 (11 : Fin 15) []
                have hRestW := run_moveStk (by decide : (7 : Fin 15) ≠ (3 : Fin 15)) (selfL := luRestW)
                  (nextL := luBuildEW_X) rfl w.reverse Sc2 (false, false, false, none)
                  (by simp [Sc2, Sc1, Sp8, Sp7, Sp6, Sp5, Sp4, Sp3, Sp2, Sp1, S_uw])
                let Sc3 := Function.update (Function.update Sc2 (7 : Fin 15) []) (3 : Fin 15) (w.reverse.reverse ++ Sc2 (3 : Fin 15))
                have hEWX := univTM_buildEW_X x Sc3 (false, false, false, none)
                  (by simp [Sc3, Sc2, Sc1, Sp8, Sp7, Sp6, Sp5, Sp4, Sp3, Sp2, Sp1, S_uw])
                let Sc4 := Function.update (Function.update Sc3 (12 : Fin 15) []) (7 : Fin 15)
                  ((delimit (bitEncode x)).reverse ++ Sc3 (7 : Fin 15))
                have hEWW := univTM_buildEW_W w Sc4 (false, false, false, none)
                  (by simp [Sc4, Sc3, Sc2, Sc1])
                let Sc5 := Function.update (Function.update Sc4 (3 : Fin 15) []) (7 : Fin 15)
                  ((bitEncode w).reverse ++ Sc4 (7 : Fin 15))
                have hSc5_mb : Sc5 (7 : Fin 15) = (bitEncode (x, w)).reverse := by
                  simp [Sc5, Sc4, Sc3, bitEncode_pair_eq, List.reverse_append]
                have hInitM := univTM_initMem k0 (bitEncode (x, w)).reverse Sc5 (false, false, false, none) hSc5_mb
                  (by simp [Sc5, Sc4, Sc3, Sc2, Sc1, Sp8, Sp7, Sp6, Sp5, Sp4, Sp3, Sp2, Sp1, S_uw])
                  (by simp [Sc5, Sc4, Sc3, Sc2, Sc1, Sp8, Sp7, Sp6, Sp5, Sp4, Sp3, Sp2, Sp1, S_uw])
                let Sc6 := Function.update (Function.update Sc5 (7 : Fin 15) []) (6 : Fin 15)
                  (encMem (initFlatMem k0 (bitEncode (x, w)).reverse.reverse) ++ Sc5 (6 : Fin 15))
                have hClearK0 := run_drainStk (src := (8 : Fin 15)) (selfL := luClearK0) (nextL := luSimLoop) rfl
                  (List.replicate k0 true) Sc6 (false, false, false, none)
                  (by simp [Sc6, Sc5, Sc4, Sc3, Sc2, Sc1, Sp8, Sp7, Sp6, Sp5, Sp4, Sp3, Sp2, Sp1, S_uw])
                have hSimStart : Function.update Sc6 (8 : Fin 15) [] =
                    mkSimStk r6 (encProg prog) (encMem (initFlatMem k0 (bitEncode (x, w)))) 0 k1 accSym := by
                  funext j
                  fin_cases j <;> simp [Sc6, Sc5, Sc4, Sc3, Sc2, Sc1, Sp8, Sp7, Sp6, Sp5, Sp4, Sp3, Sp2, Sp1, S_uw, mkSimStk]
                have hSim := univTM_simRun prog k1 accSym r6 0 (initFlatMem k0 (bitEncode (x, w)))
                  (false, false, false, none) (Nat.zero_le _)
                have hPhase2 := uTrans hChkW (uTrans hDrain (uTrans hRestW
                  (uTrans hEWX (uTrans hEWW (uTrans hInitM (uCast hClearK0 (by rw [hSimStart]; rfl) rfl))))))
                have hAll := uTrans hP01 (uTrans hPhase2 hSim)
                refine uMono hAll ?_
                -- Polynomial bound `≤ 500 * (L + 1)^3 + 500`!
                have hxw_len : (bitEncode (x, w)).length ≤ L := by
                  rw [bitEncode_pair_len]; omega
                have hM0_le : (encMem (initFlatMem k0 (bitEncode (x, w)))).length ≤ L * (L + 4) := by
                  have h1 := encMem_initFlatMem_len k0 (bitEncode (x, w))
                  have h2 : (bitEncode (x, w)).length * (k0 + 4) ≤ L * (L + 4) :=
                    Nat.mul_le_mul hxw_len (by omega)
                  exact le_trans h1 h2
                have hP_leL : (encProg prog).length ≤ L := by omega
                have hr6_leL : r6.length ≤ L := by omega
                have hsim_le : (r6.length + 1) * (10 * ((encMem (initFlatMem k0 (bitEncode (x, w)))).length +
                    r6.length * (encProg prog).length) + 12 * (encProg prog).length + k1 + accSym +
                    r6.length + 80) ≤
                    (L + 1) * (10 * (L * (L + 4) + L * L) + 15 * L + 80) := by
                  apply Nat.mul_le_mul (by omega)
                  have hmul : r6.length * (encProg prog).length ≤ L * L := Nat.mul_le_mul hr6_leL hP_leL
                  omega
                have hinit_le : (bitEncode (x, w)).length * (2 * k0 + 3) ≤ L * (2 * L + 3) :=
                  Nat.mul_le_mul hxw_len (by omega)
                have hpoly_main := univ_poly_bound L
                rw [htime]
                simp only [List.length_reverse, List.length_replicate]
                omega
              · simp only [hleW, ↓reduceIte] at hChkW ⊢
                exact uMono (uTrans hP01 hChkW) (by simp only [List.length_reverse]; omega)

end UnivMachine


/- Section: Assembly of the NP-complete universal language `K` and proof of `H2` -/

/-- The canonical NP-complete universal bounded-halting language `K`. -/
noncomputable def univNPComplete : DecisionProblem :=
  fun u => @decide (∃ w : List Bool, w.length ≤ u.length ∧ evalUniversal (u, w) = true)
    (Classical.propDecidable _)

theorem univNPComplete_mem_NP : univNPComplete ∈ NP := by
  refine ⟨Polynomial.X, evalUniversal, isPolyTime_evalUniversal, ?_⟩
  intro u
  simp [univNPComplete]

private lemma poly_eval_mono_nat (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) :
    p.eval a ≤ p.eval b := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  apply Finset.sum_le_sum
  intro i _
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

theorem univNPComplete_hard :
    ∀ L : DecisionProblem, L ∈ NP →
      ∃ f : List Bool → List Bool, IsPolyTime f ∧ ∀ x, L x = univNPComplete (f x) := by
  intro L hL
  rcases hL with ⟨pW, R, ⟨M⟩, hLR⟩
  obtain ⟨prog, k₀, k₁, accSym, C_step, _, hsim⟩ :=
    compile_FinTM2 M.tm M.inputAlphabet M.outputAlphabet
  let hdr : List Bool := encProg prog ++ encU k₀ ++ encU k₁ ++ encU accSym
  let pIn : Polynomial ℕ := Polynomial.C 6 * Polynomial.X + Polynomial.C 1 + Polynomial.C 3 * pW
  let pT : Polynomial ℕ := Polynomial.C C_step * M.time.comp pIn + Polynomial.C 1
  let f : List Bool → List Bool := redFn hdr pW pT
  refine ⟨f, isPolyTime_redFn hdr pW pT, ?_⟩
  intro x
  have hf_eq : f x = encInstance prog k₀ k₁ accSym x (pW.eval x.length) (pT.eval x.length) := by
    simp only [f, redFn, hdr, redEncU, encInstance, encU, List.append_assoc]
  have hiff : L x = true ↔ univNPComplete (f x) = true := by
    rw [hLR x]
    simp only [univNPComplete, decide_eq_true_eq]
    constructor
    · rintro ⟨w, hwW, hR⟩
      have hW_le_f : pW.eval x.length ≤ (f x).length := by
        rw [hf_eq]; exact W_le_length_encInstance prog k₀ k₁ accSym x (pW.eval x.length) (pT.eval x.length)
      refine ⟨w, le_trans hwW hW_le_f, ?_⟩
      have hlen_pair : (bitEncode (x, w)).length ≤ pIn.eval x.length := by
        have hlen := bitEncode_pair_len x w
        simp only [pIn, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        omega
      have hT_ge : C_step * M.time.eval (bitEncode (x, w)).length + 1 ≤ pT.eval x.length := by
        have hm := poly_eval_mono_nat M.time hlen_pair
        have hmul := Nat.mul_le_mul_left C_step hm
        simp only [pT, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp]
        omega
      have hrun := hsim (bitEncode (x, w)) (bitEncode (R (x, w))) (M.time.eval (bitEncode (x, w)).length)
        (M.outputsFun (x, w)) (pT.eval x.length) hT_ge
      rw [hf_eq]
      simp only [evalUniversal, parseInstance_encInstance, hwW, ↓reduceIte]
      have hpc : (flatRun prog (pT.eval x.length) ⟨some 0, initFlatMem k₀ (bitEncode (x, w))⟩).pc = none := hrun.1
      rw [hpc]
      have hpeek : memPeek k₁ (flatRun prog (pT.eval x.length) ⟨some 0, initFlatMem k₀ (bitEncode (x, w))⟩).mem =
          some accSym := hrun.2.mpr (by rw [hR]; rfl)
      rw [hpeek]
      exact beq_self_eq_true accSym
    · rintro ⟨w, _, heval⟩
      rw [hf_eq] at heval
      simp only [evalUniversal, parseInstance_encInstance] at heval
      split_ifs at heval with hwW
      have hlen_pair : (bitEncode (x, w)).length ≤ pIn.eval x.length := by
        have hlen := bitEncode_pair_len x w
        simp only [pIn, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        omega
      have hT_ge : C_step * M.time.eval (bitEncode (x, w)).length + 1 ≤ pT.eval x.length := by
        have hm := poly_eval_mono_nat M.time hlen_pair
        have hmul := Nat.mul_le_mul_left C_step hm
        simp only [pT, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp]
        omega
      have hrun := hsim (bitEncode (x, w)) (bitEncode (R (x, w))) (M.time.eval (bitEncode (x, w)).length)
        (M.outputsFun (x, w)) (pT.eval x.length) hT_ge
      have hpc : (flatRun prog (pT.eval x.length) ⟨some 0, initFlatMem k₀ (bitEncode (x, w))⟩).pc = none := hrun.1
      rw [hpc] at heval
      dsimp only at heval
      cases hpk : memPeek k₁ (flatRun prog (pT.eval x.length) ⟨some 0, initFlatMem k₀ (bitEncode (x, w))⟩).mem with
      | none => rw [hpk] at heval; cases heval
      | some s =>
        rw [hpk] at heval
        have hs : s = accSym := beq_iff_eq.mp heval
        subst hs
        have hhd := hrun.2.mp hpk
        have hRtrue : R (x, w) = true := by
          change [R (x, w)].head? = some true at hhd
          simpa using hhd
        exact ⟨w, hwW, hRtrue⟩
  cases hLx : L x <;> cases hKx : univNPComplete (f x)
  · rfl
  · exact absurd (hiff.mpr hKx) (by rw [hLx]; decide)
  · exact absurd (hiff.mp hLx) (by rw [hKx]; decide)
  · rfl

end NPCompleteR6H2

theorem OMA.solution : OMA.R_ComplexityTheory_NP_ne_coNP_R11.H2 :=
  ⟨NPCompleteR6H2.univNPComplete, NPCompleteR6H2.univNPComplete_mem_NP, NPCompleteR6H2.univNPComplete_hard⟩
