import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H2_R1_H1_R1_H2_R1
-- Paley-17 gluing with pivot L-degree 4: r45-a4's HG proof (shared/slice-r0-hg) adapted by fleet worker r45-b2 (Pampasgras)
import Mathlib

-- Resolution checker: Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H3.R1.H4.R1.H2.R1.H1.R1.H1.lean (via LTS Wiki)
-- Clause families, unit clauses and the checker wrapper: adapted by r45-a1 (Pampasgras fleet); the gluing part by r45-a4.
-- Pivot with 4 neighbours in L, degree clauses, orbit table keyed by rotation: adapted by r45-b2 (Pampasgras fleet).
namespace OMA.R45
def g16Mask : Nat := 0xcb94e332f53ae143a3b6933356490b
def edgeBit (mask i j : Nat) : Bool :=
  mask.testBit (j * (j - 1) / 2 + i)
def symEdge (mask i j : Nat) : Bool :=
  if i < j then edgeBit mask i j else edgeBit mask j i
def bit (v : Nat) : Nat := Nat.shiftLeft 1 v
def sat (a : Nat → Bool) (p n : Nat) : Prop :=
  ∃ v, (p.testBit v = true ∧ a v = true) ∨ (n.testBit v = true ∧ a v = false)
def validCl (a : Nat → Bool) (c : Nat × Nat) : Prop :=
  (c.1 &&& c.2 = 0) ∧ sat a c.1 c.2
def allBitsBelow (nv : Nat) (c : Nat × Nat) : Prop :=
  ∀ v, (c.1.testBit v = true ∨ c.2.testBit v = true) → v < nv
private lemma testBit_bit (v w : Nat) : (bit v).testBit w = decide (v = w) := by
  change (1 <<< v).testBit w = decide (v = w)
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
private lemma testBit_lor (x y w : Nat) :
    (Nat.lor x y).testBit w = (x.testBit w || y.testBit w) :=
  Nat.testBit_or x y w
private lemma land_comm_local (x y : Nat) : x &&& y = y &&& x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_and, Bool.and_comm]
private lemma lor_comm_local (x y : Nat) : x ||| y = y ||| x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_or, Bool.or_comm]
private lemma testBit_eq_false_of_land_zero {x y : Nat} (h : x &&& y = 0) {v : Nat}
    (hx : x.testBit v = true) : y.testBit v = false := by
  have h0 : (x &&& y).testBit v = false := by rw [h]; simp
  rw [Nat.testBit_and, hx, Bool.true_and] at h0
  exact h0
private lemma exists_pow_two_of_land_pred_zero :
    ∀ d : Nat, d ≠ 0 → d &&& (d - 1) = 0 → ∃ v : Nat, d = 2 ^ v := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd hland
    by_cases h1 : d = 1
    · exact ⟨0, h1⟩
    have hmod : d % 2 = 0 := by
      by_contra hodd
      let k := d / 2
      have hdk : d = 2 * k + 1 := by omega
      have hkp : 1 ≤ k := by omega
      have hpred : d - 1 = 2 * k := by omega
      have heq : d &&& (d - 1) = 2 * k := by
        apply Nat.eq_of_testBit_eq
        intro i
        cases i with
        | zero =>
          rw [Nat.testBit_and, hpred]
          simp [Nat.testBit_zero]
        | succ j =>
          rw [Nat.testBit_and, hpred, hdk, Nat.testBit_succ, Nat.testBit_succ]
          have h1' : (2 * k + 1) / 2 = k := by omega
          have h2' : (2 * k) / 2 = k := by omega
          rw [h1', h2', Bool.and_self]
      rw [hland] at heq
      omega
    let k := d / 2
    have hdk : d = 2 * k := by omega
    have hknz : k ≠ 0 := by omega
    have hkland : k &&& (k - 1) = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      have hi : (d &&& (d - 1)).testBit (i + 1) = false := by rw [hland]; simp
      rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ] at hi
      have hd1 : d / 2 = k := by omega
      have hd2 : (d - 1) / 2 = k - 1 := by omega
      rw [hd1, hd2] at hi
      rw [Nat.testBit_and, Nat.zero_testBit]
      exact hi
    obtain ⟨v, hv⟩ := ih k (by omega) hknz hkland
    refine ⟨v + 1, ?_⟩
    rw [hdk, hv, pow_succ']
def resStep : Nat × Nat → Nat × Nat → Option (Nat × Nat)
  | (p1, n1), (p2, n2) =>
    let d1 := Nat.land p1 n2
    let d2 := Nat.land n1 p2
    match Nat.beq d2 0 with
    | true =>
      match Nat.beq d1 0 with
      | false =>
        match Nat.beq (Nat.land d1 (Nat.sub d1 1)) 0 with
        | true => some (Nat.xor (Nat.lor p1 p2) d1, Nat.xor (Nat.lor n1 n2) d1)
        | false => none
      | true => none
    | false =>
      match Nat.beq d1 0 with
      | true =>
        match Nat.beq (Nat.land d2 (Nat.sub d2 1)) 0 with
        | true => some (Nat.xor (Nat.lor p1 p2) d2, Nat.xor (Nat.lor n1 n2) d2)
        | false => none
      | false => none
private lemma resDir_sound {a : Nat → Bool} {c1 c2 : Nat × Nat}
    (h1 : validCl a c1) (h2 : validCl a c2)
    (hd2 : c1.2 &&& c2.1 = 0) (hd1ne : c1.1 &&& c2.2 ≠ 0)
    (hpow : (c1.1 &&& c2.2) &&& ((c1.1 &&& c2.2) - 1) = 0) :
    validCl a ((c1.1 ||| c2.1) ^^^ (c1.1 &&& c2.2), (c1.2 ||| c2.2) ^^^ (c1.1 &&& c2.2)) := by
  set d1 := c1.1 &&& c2.2 with hd1def
  obtain ⟨v, hv⟩ := exists_pow_two_of_land_pred_zero d1 hd1ne hpow
  have hdv : ∀ w, d1.testBit w = decide (v = w) := by
    intro w; rw [hv, Nat.testBit_two_pow]
  have hp1v : c1.1.testBit v = true := by
    have h : d1.testBit v = true := by rw [hdv]; simp
    rw [hd1def, Nat.testBit_and, Bool.and_eq_true] at h
    exact h.1
  have hn2v : c2.2.testBit v = true := by
    have h : d1.testBit v = true := by rw [hdv]; simp
    rw [hd1def, Nat.testBit_and, Bool.and_eq_true] at h
    exact h.2
  have hn1v : c1.2.testBit v = false := testBit_eq_false_of_land_zero h1.1 hp1v
  have hp2v : c2.1.testBit v = false := by
    have h0 : (c2.1 &&& c2.2).testBit v = false := by rw [h2.1]; simp
    rw [Nat.testBit_and, hn2v, Bool.and_true] at h0; exact h0
  constructor
  · apply Nat.eq_of_testBit_eq
    intro w
    rw [Nat.zero_testBit, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_xor,
        Nat.testBit_or, Nat.testBit_or, hdv]
    by_cases hvw : v = w
    · subst hvw
      simp [hp1v, hn2v, hn1v, hp2v]
    · simp only [decide_eq_false hvw, Bool.xor_false]
      have h12 : (c1.1 &&& c1.2).testBit w = false := by rw [h1.1]; simp
      have h22 : (c2.1 &&& c2.2).testBit w = false := by rw [h2.1]; simp
      have h12' : (c1.1 &&& c2.2).testBit w = false := by rw [← hd1def, hdv]; simp [hvw]
      have h21' : (c1.2 &&& c2.1).testBit w = false := by rw [hd2]; simp
      rw [Nat.testBit_and] at h12 h22 h12' h21'
      revert h12 h22 h12' h21'
      cases c1.1.testBit w <;> cases c2.1.testBit w <;>
        cases c1.2.testBit w <;> cases c2.2.testBit w <;> simp
  · cases hav : a v
    · obtain ⟨w, hw⟩ := h1.2
      have hne : v ≠ w := by
        rintro rfl
        rcases hw with ⟨_, ha⟩ | ⟨hn, _⟩
        · rw [hav] at ha; cases ha
        · rw [hn1v] at hn; cases hn
      refine ⟨w, ?_⟩
      rcases hw with ⟨hp, ha⟩ | ⟨hn, ha⟩
      · left; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hp]; simp
      · right; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hn]; simp
    · obtain ⟨w, hw⟩ := h2.2
      have hne : v ≠ w := by
        rintro rfl
        rcases hw with ⟨hp, _⟩ | ⟨_, ha⟩
        · rw [hp2v] at hp; cases hp
        · rw [hav] at ha; cases ha
      refine ⟨w, ?_⟩
      rcases hw with ⟨hp, ha⟩ | ⟨hn, ha⟩
      · left; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hp]; simp
      · right; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hn]; simp
theorem resStep_sound {a : Nat → Bool} {c1 c2 c3 : Nat × Nat}
    (h1 : validCl a c1) (h2 : validCl a c2) (hres : resStep c1 c2 = some c3) :
    validCl a c3 := by
  rcases c1 with ⟨p1, n1⟩
  rcases c2 with ⟨p2, n2⟩
  unfold resStep at hres
  dsimp only at hres
  cases he1 : Nat.beq (Nat.land n1 p2) 0 with
  | true =>
    rw [he1] at hres; dsimp only at hres
    cases he2 : Nat.beq (Nat.land p1 n2) 0 with
    | true => rw [he2] at hres; cases hres
    | false =>
      rw [he2] at hres; dsimp only at hres
      cases he3 : Nat.beq (Nat.land (Nat.land p1 n2) (Nat.sub (Nat.land p1 n2) 1)) 0 with
      | false => rw [he3] at hres; cases hres
      | true =>
        rw [he3] at hres; dsimp only at hres
        injection hres with h3; subst h3
        exact resDir_sound h1 h2 (Nat.eq_of_beq_eq_true he1)
          (Nat.ne_of_beq_eq_false he2) (Nat.eq_of_beq_eq_true he3)
  | false =>
    rw [he1] at hres; dsimp only at hres
    cases he2 : Nat.beq (Nat.land p1 n2) 0 with
    | false => rw [he2] at hres; cases hres
    | true =>
      rw [he2] at hres; dsimp only at hres
      cases he3 : Nat.beq (Nat.land (Nat.land n1 p2) (Nat.sub (Nat.land n1 p2) 1)) 0 with
      | false => rw [he3] at hres; cases hres
      | true =>
        rw [he3] at hres; dsimp only at hres
        injection hres with h3; subst h3
        have hcomm : p2 &&& n1 = n1 &&& p2 := land_comm_local _ _
        have hsym := resDir_sound h2 h1
          (by rw [land_comm_local]; exact Nat.eq_of_beq_eq_true he2)
          (by rw [hcomm]; exact Nat.ne_of_beq_eq_false he1)
          (by rw [hcomm]; exact Nat.eq_of_beq_eq_true he3)
        rw [lor_comm_local p2 p1, lor_comm_local n2 n1, hcomm] at hsym
        exact hsym
inductive BTree (α : Type) where
  | leaf (v : α)
  | node (l r : BTree α)
def BTree.mkD {α : Type} (a : α) : Nat → BTree α
  | 0 => .leaf a
  | d + 1 => let sub := BTree.mkD a d; .node sub sub
def BTree.get {α : Type} : BTree α → Nat → α
  | .leaf v, _ => v
  | .node l r, k =>
    match Nat.beq (Nat.land k 1) 0 with
    | true => l.get (Nat.shiftRight k 1)
    | false => r.get (Nat.shiftRight k 1)
def BTree.set {α : Type} : BTree α → Nat → α → BTree α
  | .leaf _, _, x => .leaf x
  | .node l r, k, x =>
    match Nat.beq (Nat.land k 1) 0 with
    | true => .node (l.set (Nat.shiftRight k 1) x) r
    | false => .node l (r.set (Nat.shiftRight k 1) x)
def BTree.All {α : Type} (P : α → Prop) : BTree α → Prop
  | .leaf v => P v
  | .node l r => l.All P ∧ r.All P
private lemma BTree.all_mkD {α : Type} {P : α → Prop} {a : α} (ha : P a) :
    ∀ d, (BTree.mkD a d).All P
  | 0 => ha
  | d + 1 => ⟨BTree.all_mkD ha d, BTree.all_mkD ha d⟩
private lemma BTree.get_all {α : Type} {P : α → Prop} :
    ∀ (t : BTree α), t.All P → ∀ k, P (t.get k)
  | .leaf v, hv, _ => hv
  | .node l r, ⟨hl, hr⟩, k => by
    unfold BTree.get
    cases Nat.beq (Nat.land k 1) 0
    · exact r.get_all hr _
    · exact l.get_all hl _
private lemma BTree.set_all {α : Type} {P : α → Prop} :
    ∀ (t : BTree α), t.All P → ∀ k x, P x → (t.set k x).All P
  | .leaf _, _, _, _, hx => hx
  | .node l r, ⟨hl, hr⟩, k, x, hx => by
    unfold BTree.set
    cases Nat.beq (Nat.land k 1) 0
    · exact ⟨hl, r.set_all hr _ _ hx⟩
    · exact ⟨l.set_all hl _ _ hx, hr⟩
def filterMaskAux {α : Type} : Nat → List α → List α → List α
  | _, [], acc => acc.reverse
  | m, c :: cs, acc =>
    match Nat.beq (Nat.land m 1) 0 with
    | true => filterMaskAux (Nat.shiftRight m 1) cs acc
    | false => filterMaskAux (Nat.shiftRight m 1) cs (c :: acc)
def filterMask {α : Type} (m : Nat) (cs : List α) : List α :=
  filterMaskAux m cs []
private lemma mem_filterMaskAux {α : Type} :
    ∀ (cs acc : List α) (m : Nat) (x : α),
      x ∈ filterMaskAux m cs acc → x ∈ cs ∨ x ∈ acc
  | [], acc, _, x, hx => by
    simp [filterMaskAux] at hx
    exact Or.inr hx
  | c :: cs, acc, m, x, hx => by
    unfold filterMaskAux at hx
    cases h : Nat.beq (Nat.land m 1) 0
    · rw [h] at hx
      rcases mem_filterMaskAux cs (c :: acc) _ x hx with h1 | h2
      · exact Or.inl (List.mem_cons_of_mem c h1)
      · rcases List.mem_cons.mp h2 with rfl | h3
        · exact Or.inl List.mem_cons_self
        · exact Or.inr h3
    · rw [h] at hx
      rcases mem_filterMaskAux cs acc _ x hx with h1 | h2
      · exact Or.inl (List.mem_cons_of_mem c h1)
      · exact Or.inr h2
private lemma mem_filterMask {α : Type} {m : Nat} {cs : List α} {x : α}
    (hx : x ∈ filterMask m cs) : x ∈ cs := by
  rcases mem_filterMaskAux cs [] m x hx with h | h
  · exact h
  · cases h
def loadTreeAux {α : Type} : BTree α → Nat → List α → BTree α
  | t, _, [] => t
  | t, idx, c :: cs => loadTreeAux (t.set idx c) (idx + 1) cs
private lemma loadTreeAux_all {α : Type} {P : α → Prop} :
    ∀ (cs : List α) (t : BTree α) (idx : Nat),
      t.All P → (∀ c ∈ cs, P c) → (loadTreeAux t idx cs).All P
  | [], _t, _, ht, _ => ht
  | c :: cs, t, idx, ht, hcs =>
    loadTreeAux_all cs (t.set idx c) (idx + 1)
      (t.set_all ht idx c (hcs c List.mem_cons_self))
      (fun x hx => hcs x (List.mem_cons_of_mem c hx))
def loadTree (depth : Nat) (cs : List (Nat × Nat)) : Option (BTree (Nat × Nat)) :=
  match cs with
  | [] => none
  | c0 :: _ => some (loadTreeAux (BTree.mkD c0 depth) 0 cs)
private lemma loadTree_all {P : (Nat × Nat) → Prop} {depth : Nat} {cs : List (Nat × Nat)}
    {t : BTree (Nat × Nat)} (hcs : ∀ c ∈ cs, P c) (hload : loadTree depth cs = some t) :
    t.All P := by
  cases cs with
  | nil => simp [loadTree] at hload
  | cons c0 rest =>
    simp only [loadTree, Option.some.injEq] at hload
    subst hload
    exact loadTreeAux_all (c0 :: rest) (BTree.mkD c0 depth) 0
      (BTree.all_mkD (hcs c0 List.mem_cons_self) depth) hcs
inductive BitStream where
  | mk (cur rem : Nat) (chunks : List Nat)
def BitStream.next (bits mask perChunkM1 : Nat) : BitStream → Option (Nat × BitStream)
  | .mk cur rem chunks =>
    match rem with
    | 0 =>
      match chunks with
      | [] => none
      | w :: ws => some (Nat.land w mask, .mk (Nat.shiftRight w bits) perChunkM1 ws)
    | r + 1 =>
      some (Nat.land cur mask, .mk (Nat.shiftRight cur bits) r chunks)
def runChain (bits mask perChunkM1 : Nat) (t : BTree (Nat × Nat)) (st : BitStream)
    (acc : Nat × Nat) (fuel : Nat) : Option ((Nat × Nat) × BitStream) :=
  match fuel with
  | 0 => none
  | f + 1 =>
    match st.next bits mask perChunkM1 with
    | none => none
    | some (tok, st1) =>
      match tok with
      | 0 => some (acc, st1)
      | sl + 1 =>
        match resStep acc (t.get sl) with
        | none => none
        | some acc' => runChain bits mask perChunkM1 t st1 acc' f
private lemma runChain_sound {a : Nat → Bool} {bits mask perChunkM1 : Nat}
    {t : BTree (Nat × Nat)} (ht : t.All (validCl a)) :
    ∀ fuel st acc res st', validCl a acc →
      runChain bits mask perChunkM1 t st acc fuel = some (res, st') → validCl a res
  | 0, _, _, _, _, _, h => by simp [runChain] at h
  | f + 1, st, acc, res, st', hacc, h => by
    unfold runChain at h
    cases hnext : st.next bits mask perChunkM1 with
    | none => rw [hnext] at h; cases h
    | some p =>
      rcases p with ⟨tok, st1⟩
      rw [hnext] at h
      cases tok with
      | zero =>
        simp only at h
        injection h with hEq
        have : acc = res := congrArg Prod.fst hEq
        exact this ▸ hacc
      | succ sl =>
        dsimp only at h
        cases hres : resStep acc (t.get sl) with
        | none => rw [hres] at h; cases h
        | some acc' =>
          rw [hres] at h
          have hacc' : validCl a acc' := resStep_sound hacc (t.get_all ht sl) hres
          exact runChain_sound ht f st1 acc' res st' hacc' h
def runSteps (bits mask perChunkM1 : Nat) (t : BTree (Nat × Nat)) (st : BitStream)
    (steps : Nat) (chainFuel : Nat) : Bool :=
  match steps with
  | 0 => false
  | s + 1 =>
    match st.next bits mask perChunkM1 with
    | none => false
    | some (dstTok, st1) =>
      match dstTok with
      | 0 => false
      | dst + 1 =>
        match st1.next bits mask perChunkM1 with
        | none => false
        | some (firstTok, st2) =>
          match firstTok with
          | 0 => false
          | h0 + 1 =>
            match runChain bits mask perChunkM1 t st2 (t.get h0) chainFuel with
            | none => false
            | some ((p, n), st3) =>
              match Nat.beq p 0, Nat.beq n 0 with
              | true, true => true
              | _, _ => runSteps bits mask perChunkM1 (t.set dst (p, n)) st3 s chainFuel
theorem runSteps_sound {a : Nat → Bool} {bits mask perChunkM1 : Nat} :
    ∀ steps t st cf, t.All (validCl a) →
      runSteps bits mask perChunkM1 t st steps cf = true → False
  | 0, _, _, _, _, h => by simp [runSteps] at h
  | s + 1, t, st, cf, ht, h => by
    unfold runSteps at h
    cases h1 : st.next bits mask perChunkM1 with
    | none => rw [h1] at h; cases h
    | some p1 =>
      rcases p1 with ⟨dstTok, st1⟩
      rw [h1] at h
      cases dstTok with
      | zero => cases h
      | succ dst =>
        dsimp only at h
        cases h2 : st1.next bits mask perChunkM1 with
        | none => rw [h2] at h; cases h
        | some p2 =>
          rcases p2 with ⟨firstTok, st2⟩
          rw [h2] at h
          cases firstTok with
          | zero => cases h
          | succ h0 =>
            dsimp only at h
            cases h3 : runChain bits mask perChunkM1 t st2 (t.get h0) cf with
            | none => rw [h3] at h; cases h
            | some p3 =>
              rcases p3 with ⟨⟨p, n⟩, st3⟩
              rw [h3] at h
              dsimp only at h
              have hcl : validCl a (p, n) := runChain_sound ht cf st2 (t.get h0) (p, n) st3 (t.get_all ht h0) h3
              cases hb1 : Nat.beq p 0 <;> cases hb2 : Nat.beq n 0
              · rw [hb1, hb2] at h; exact runSteps_sound s _ st3 cf (t.set_all ht dst (p, n) hcl) h
              · rw [hb1, hb2] at h; exact runSteps_sound s _ st3 cf (t.set_all ht dst (p, n) hcl) h
              · rw [hb1, hb2] at h; exact runSteps_sound s _ st3 cf (t.set_all ht dst (p, n) hcl) h
              · have hc1 : p = 0 := Nat.eq_of_beq_eq_true hb1
                have hc2 : n = 0 := Nat.eq_of_beq_eq_true hb2
                obtain ⟨v, hv⟩ := hcl.2
                rw [hc1, hc2] at hv
                simp at hv

def eqCl : List (Nat × Nat) → List (Nat × Nat) → Bool
  | [], [] => true
  | (p1, n1) :: r1, (p2, n2) :: r2 =>
    match Nat.beq p1 p2 with
    | false => false
    | true =>
      match Nat.beq n1 n2 with
      | false => false
      | true => eqCl r1 r2
  | _, _ => false
theorem eqCl_sound : ∀ (l1 l2 : List (Nat × Nat)), eqCl l1 l2 = true → l1 = l2
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [eqCl] at h
  | _ :: _, [], h => by simp [eqCl] at h
  | (p1, n1) :: r1, (p2, n2) :: r2, h => by
    unfold eqCl at h
    cases hp : Nat.beq p1 p2 with
    | false => rw [hp] at h; cases h
    | true =>
      rw [hp] at h
      dsimp only at h
      cases hn : Nat.beq n1 n2 with
      | false => rw [hn] at h; cases h
      | true =>
        rw [hn] at h
        dsimp only at h
        have e1 : p1 = p2 := Nat.eq_of_beq_eq_true hp
        have e2 : n1 = n2 := Nat.eq_of_beq_eq_true hn
        rw [e1, e2, eqCl_sound r1 r2 h]
def runSeg (bits mask perChunkM1 : Nat) (t : BTree (Nat × Nat)) (st : BitStream)
    (steps : Nat) (chainFuel : Nat) : Option (BTree (Nat × Nat)) :=
  match steps with
  | 0 => some t
  | s + 1 =>
    match st.next bits mask perChunkM1 with
    | none => none
    | some (dstTok, st1) =>
      match dstTok with
      | 0 => none
      | dst + 1 =>
        match st1.next bits mask perChunkM1 with
        | none => none
        | some (firstTok, st2) =>
          match firstTok with
          | 0 => none
          | h0 + 1 =>
            match runChain bits mask perChunkM1 t st2 (t.get h0) chainFuel with
            | none => none
            | some (cl, st3) => runSeg bits mask perChunkM1 (t.set dst cl) st3 s chainFuel
theorem runSeg_sound {a : Nat → Bool} {bits mask perChunkM1 : Nat} :
    ∀ steps t st cf t', t.All (validCl a) →
      runSeg bits mask perChunkM1 t st steps cf = some t' → t'.All (validCl a)
  | 0, t, _, _, t', ht, h => by
    simp only [runSeg, Option.some.injEq] at h
    exact h ▸ ht
  | s + 1, t, st, cf, t', ht, h => by
    unfold runSeg at h
    cases h1 : st.next bits mask perChunkM1 with
    | none => rw [h1] at h; cases h
    | some p1 =>
      rcases p1 with ⟨dstTok, st1⟩
      rw [h1] at h
      cases dstTok with
      | zero => cases h
      | succ dst =>
        dsimp only at h
        cases h2 : st1.next bits mask perChunkM1 with
        | none => rw [h2] at h; cases h
        | some p2 =>
          rcases p2 with ⟨firstTok, st2⟩
          rw [h2] at h
          cases firstTok with
          | zero => cases h
          | succ h0 =>
            dsimp only at h
            cases h3 : runChain bits mask perChunkM1 t st2 (t.get h0) cf with
            | none => rw [h3] at h; cases h
            | some p3 =>
              rcases p3 with ⟨cl, st3⟩
              rw [h3] at h
              dsimp only at h
              have hcl : validCl a cl :=
                runChain_sound ht cf st2 (t.get h0) cl st3 (t.get_all ht h0) h3
              exact runSeg_sound s _ st3 cf t' (t.set_all ht dst cl hcl) h
def checkSeg (depth tokBits tokMask perChunkM1 steps chainFuel fMask : Nat)
    (F Lin Lout : List (Nat × Nat)) (outSlots : List Nat) (chunks : List Nat) : Bool :=
  match loadTree depth (filterMask fMask F ++ Lin) with
  | none => false
  | some t =>
    match runSeg tokBits tokMask perChunkM1 t (.mk 0 0 chunks) steps chainFuel with
    | none => false
    | some t' => eqCl (outSlots.map t'.get) Lout
theorem seg_sound (depth tokBits tokMask perChunkM1 steps chainFuel fMask : Nat)
    (F Lin Lout : List (Nat × Nat)) (outSlots : List Nat) (chunks : List Nat)
    (h : checkSeg depth tokBits tokMask perChunkM1 steps chainFuel fMask F Lin Lout outSlots chunks = true)
    (a : Nat → Bool)
    (hF : ∀ cl ∈ F, cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false))
    (hL : ∀ cl ∈ Lin, cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false)) :
    ∀ cl ∈ Lout, cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false) := by
  unfold checkSeg at h
  have hAll : ∀ cl ∈ filterMask fMask F ++ Lin, validCl a cl := by
    intro cl hcl
    rw [List.mem_append] at hcl
    rcases hcl with h' | h'
    · exact hF cl (mem_filterMask h')
    · exact hL cl h'
  cases hload : loadTree depth (filterMask fMask F ++ Lin) with
  | none => rw [hload] at h; cases h
  | some t =>
    rw [hload] at h
    dsimp only at h
    cases hrun : runSeg tokBits tokMask perChunkM1 t (.mk 0 0 chunks) steps chainFuel with
    | none => rw [hrun] at h; cases h
    | some t' =>
      rw [hrun] at h
      dsimp only at h
      have ht' := runSeg_sound steps t _ chainFuel t' (loadTree_all hAll hload) hrun
      have heq := eqCl_sound _ _ h
      intro cl hcl
      rw [← heq] at hcl
      rcases List.mem_map.mp hcl with ⟨s, _, rfl⟩
      exact t'.get_all ht' s

def checkRef (depth tokBits tokMask perChunkM1 steps chainFuel fMask : Nat)
    (F : List (Nat × Nat)) (chunks : List Nat) : Bool :=
  match loadTree depth (filterMask fMask F) with
  | none => false
  | some t => runSteps tokBits tokMask perChunkM1 t (.mk 0 0 chunks) steps chainFuel

end OMA.R45

namespace OMA.R45

theorem checkRef_sound {depth tokBits tokMask perChunkM1 steps chainFuel fMask : Nat}
    {F : List (Nat × Nat)} {chunks : List Nat}
    (h : checkRef depth tokBits tokMask perChunkM1 steps chainFuel fMask F chunks = true)
    (a : Nat → Bool) (hF : ∀ cl ∈ F, validCl a cl) : False := by
  unfold checkRef at h
  cases hload : loadTree depth (filterMask fMask F) with
  | none => rw [hload] at h; cases h
  | some t =>
    rw [hload] at h
    exact runSteps_sound steps t _ chainFuel
      (loadTree_all (fun cl hcl => hF cl (mem_filterMask hcl)) hload) h

private lemma list_to_finset_fin {n : Nat} {L : List Nat}
    (hpw : L.Pairwise (· < ·)) (hlt : ∀ x ∈ L, x < n) :
    ∃ s : Finset (Fin n), s.card = L.length ∧ ∀ x : Fin n, x ∈ s ↔ x.val ∈ L := by
  let Lf : List (Fin n) := L.pmap (fun x hx => ⟨x, hx⟩) hlt
  have hnodupL : L.Nodup := hpw.imp (fun h => Nat.ne_of_lt h)
  have hnodupF : Lf.Nodup := by
    refine List.Nodup.pmap (fun a _ b _ h => congrArg Fin.val h) hnodupL
  refine ⟨Lf.toFinset, ?_, ?_⟩
  · rw [List.toFinset_card_of_nodup hnodupF, List.length_pmap]
  · intro x
    simp only [List.mem_toFinset, Lf, List.mem_pmap]
    constructor
    · rintro ⟨a, ha, hax⟩
      have : a = x.val := congrArg Fin.val hax
      exact this ▸ ha
    · intro hx
      exact ⟨x.val, hx, Fin.ext rfl⟩

end OMA.R45

namespace P17Glue
-- Column lemmas: Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H1.R1.H1.lean (via LTS Wiki)
def column (j : Nat) : Nat := j*(j-1)/2
theorem column_succ (j : Nat) : column (j+1) = column j + j := by
  cases j with
  | zero => decide
  | succ j =>
    change (j+1+1)*(j+1)/2 = (j+1)*j/2+(j+1)
    have h : (j+1+1)*(j+1) = (j+1)*j+2*(j+1) := by ring
    rw [h]
    omega
theorem column_mono : Monotone column := by
  apply monotone_nat_of_le_succ
  intro j
  rw [column_succ]
  omega
end P17Glue

namespace P17Glue

open Finset SimpleGraph OMA.R45

/-- All `k`-subsets of `[start, start + rem)` made of allowed vertices (bitmask), as increasing lists. -/
def subs (allowed : Nat) : Nat → Nat → Nat → List Nat → List (List Nat)
  | 0, _, _, acc => [acc.reverse]
  | _ + 1, 0, _, _ => []
  | k + 1, rem + 1, start, acc =>
    (if allowed.testBit start then subs allowed k rem (start + 1) (start :: acc) else []) ++
    subs allowed (k + 1) rem (start + 1) acc

theorem subs_spec (allowed : Nat) :
    ∀ (rem k start : Nat) (acc : List Nat),
      (∀ x ∈ acc, x < start) → acc.Pairwise (· > ·) → (∀ x ∈ acc, allowed.testBit x = true) →
      ∀ L ∈ subs allowed k rem start acc,
        L.length = acc.length + k ∧ L.Pairwise (· < ·) ∧ (∀ x ∈ L, x < start + rem) ∧
        (∀ x ∈ L, allowed.testBit x = true)
  | rem, 0, start, acc, hlt, hpw, hal, L, hL => by
    simp only [subs, List.mem_singleton] at hL
    subst hL
    refine ⟨by simp, List.pairwise_reverse.mpr (hpw.imp (fun h => h)), ?_, ?_⟩
    · intro x hx
      rw [List.mem_reverse] at hx
      exact Nat.lt_of_lt_of_le (hlt x hx) (Nat.le_add_right _ _)
    · intro x hx
      rw [List.mem_reverse] at hx
      exact hal x hx
  | 0, k + 1, start, acc, _, _, _, L, hL => by
    simp [subs] at hL
  | rem + 1, k + 1, start, acc, hlt, hpw, hal, L, hL => by
    unfold subs at hL
    rw [List.mem_append] at hL
    rcases hL with hL1 | hL2
    · split at hL1
      · rename_i hst
        have hlt' : ∀ x ∈ start :: acc, x < start + 1 := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · omega
          · exact Nat.lt_trans (hlt x hx') (Nat.lt_succ_self _)
        have hpw' : (start :: acc).Pairwise (· > ·) :=
          List.pairwise_cons.mpr ⟨fun x hx => hlt x hx, hpw⟩
        have hal' : ∀ x ∈ start :: acc, allowed.testBit x = true := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hst
          · exact hal x hx'
        have hres := subs_spec allowed rem k (start + 1) (start :: acc) hlt' hpw' hal' L hL1
        refine ⟨by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hres.1,
                hres.2.1, ?_, hres.2.2.2⟩
        intro x hx
        have := hres.2.2.1 x hx
        omega
      · cases hL1
    · have hlt' : ∀ x ∈ acc, x < start + 1 := fun x hx => Nat.lt_trans (hlt x hx) (Nat.lt_succ_self _)
      have hres := subs_spec allowed rem (k + 1) (start + 1) acc hlt' hpw hal L hL2
      refine ⟨hres.1, hres.2.1, ?_, hres.2.2.2⟩
      intro x hx
      have := hres.2.2.1 x hx
      omega

/-- Variable of the edge `{i, j}` with `i < j` (graph6 column order). -/
def ev (i j : Nat) : Nat := j * (j - 1) / 2 + i

def pairBitsAux (x : Nat) : List Nat → Nat
  | [] => 0
  | y :: ys => Nat.lor (bit (ev x y)) (pairBitsAux x ys)

/-- Bits of all pairs of an increasing list. -/
def pairBits : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.lor (pairBitsAux x xs) (pairBits xs)

theorem testBit_pairBitsAux (x : Nat) (ys : List Nat) (w : Nat) :
    (pairBitsAux x ys).testBit w = true ↔ ∃ y ∈ ys, ev x y = w := by
  induction ys with
  | nil => simp [pairBitsAux]
  | cons y ys ih => simp [pairBitsAux, Nat.testBit_or, testBit_bit, ih]


theorem pairBits_of_mem : ∀ (L : List Nat), L.Pairwise (· < ·) →
    ∀ x ∈ L, ∀ y ∈ L, x < y → (pairBits L).testBit (ev x y) = true
  | [], _, x, hx, _, _, _ => absurd hx List.not_mem_nil
  | z :: zs, hpw, x, hx, y, hy, hxy => by
    rw [List.pairwise_cons] at hpw
    unfold pairBits
    rw [testBit_lor]
    rcases List.mem_cons.mp hx with rfl | hx'
    · rcases List.mem_cons.mp hy with rfl | hy'
      · omega
      · simp [(testBit_pairBitsAux x zs _).mpr ⟨y, hy', rfl⟩]
    · have hzx := hpw.1 x hx'
      rcases List.mem_cons.mp hy with rfl | hy'
      · omega
      · simp [pairBits_of_mem zs hpw.2 x hx' y hy' hxy]

theorem ev_lt_of_lt {i j j' : Nat} (hij : i < j) (hjj : j < j') (i' : Nat) : ev i j < ev i' j' := by
  unfold ev
  have h1 : j * (j - 1) / 2 + j ≤ j' * (j' - 1) / 2 := by
    have hm := P17Glue.column_mono (show j + 1 ≤ j' by omega)
    have hs := P17Glue.column_succ j
    unfold P17Glue.column at hm hs
    simp only [Nat.add_sub_cancel] at hm hs
    omega
  omega

theorem ev_inj {i j i' j' : Nat} (hij : i < j) (hij' : i' < j') (h : ev i j = ev i' j') : i = i' ∧ j = j' := by
  rcases lt_trichotomy j j' with hj | rfl | hj
  · exact absurd h (ne_of_lt (ev_lt_of_lt hij hj i'))
  · unfold ev at h; exact ⟨by omega, rfl⟩
  · exact absurd h.symm (ne_of_lt (ev_lt_of_lt hij' hj i))

/-- The edge assignment of a graph on `Fin 24`. -/
noncomputable def asg (G : SimpleGraph (Fin 24)) (k : Nat) : Bool := by
  classical
  exact decide (∃ i j : Fin 24, i < j ∧ ev i.val j.val = k ∧ G.Adj i j)

theorem asg_ev (G : SimpleGraph (Fin 24)) {i j : Fin 24} (hij : i < j) :
    asg G (ev i.val j.val) = true ↔ G.Adj i j := by
  unfold asg
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨i', j', hlt, he, hadj⟩
    obtain ⟨e1, e2⟩ := ev_inj (Fin.lt_def.mp hlt) (Fin.lt_def.mp hij) he
    have : i' = i := Fin.ext e1
    have : j' = j := Fin.ext e2
    subst_vars
    exact hadj
  · intro h; exact ⟨i, j, hij, rfl, h⟩

/-- Clause family: for every allowed `k`-set given by `subs`, the clause saying that its pairs are not all
of colour `c` (`true` = adjacent). -/
def family (allowed k : Nat) (c : Bool) : List (Nat × Nat) :=
  (subs allowed k 24 0 []).map (fun L => if c then (0, pairBits L) else (pairBits L, 0))

theorem family_sound (G : SimpleGraph (Fin 24)) (allowed k : Nat) (c : Bool)
    (hP : ∀ S : Finset (Fin 24), S.card = k → (∀ v ∈ S, allowed.testBit v.val = true) →
      (∀ x ∈ S, ∀ y ∈ S, x < y → (G.Adj x y ↔ c = true)) → False) :
    ∀ cl ∈ family allowed k c, validCl (asg G) cl := by
  intro cl hcl
  unfold family at hcl
  obtain ⟨L, hL, rfl⟩ := List.mem_map.mp hcl
  have hspec := subs_spec allowed 24 k 0 [] (by simp) (by simp) (by simp) L hL
  have hlt : ∀ x ∈ L, x < 24 := by simpa using hspec.2.2.1
  obtain ⟨S, hScard, hSmem⟩ := list_to_finset_fin hspec.2.1 hlt
  have hcard : S.card = k := by rw [hScard, hspec.1]; simp
  have hall : ∀ v ∈ S, allowed.testBit v.val = true := fun v hv => hspec.2.2.2 v.val ((hSmem v).mp hv)
  have hnot : ¬ (∀ x ∈ S, ∀ y ∈ S, x < y → (G.Adj x y ↔ c = true)) := fun h => hP S hcard hall h
  push Not at hnot
  obtain ⟨x, hx, y, hy, hxy, hne⟩ := hnot
  have hbit : (pairBits L).testBit (ev x.val y.val) = true :=
    pairBits_of_mem L hspec.2.1 x.val ((hSmem x).mp hx) y.val ((hSmem y).mp hy) (Fin.lt_def.mp hxy)
  have ha := asg_ev G hxy
  cases c
  · -- clause (bits, 0): some pair adjacent
    have hadj : G.Adj x y := by
      rcases hne with ⟨h, _⟩ | ⟨_, h⟩
      · exact h
      · cases h
    show validCl (asg G) (pairBits L, 0)
    refine ⟨by simp, ⟨ev x.val y.val, Or.inl ⟨hbit, ha.mpr hadj⟩⟩⟩
  · have hnadj : ¬ G.Adj x y := by
      rcases hne with ⟨_, h⟩ | ⟨h, _⟩
      · exact absurd rfl h
      · exact h
    show validCl (asg G) (0, pairBits L)
    refine ⟨by simp, ⟨ev x.val y.val, Or.inr ⟨hbit, ?_⟩⟩⟩
    cases hv : asg G (ev x.val y.val)
    · rfl
    · exact absurd (ha.mp hv) hnadj

end P17Glue

namespace P17Glue

open Finset SimpleGraph OMA.R45

def p17w : Nat := 0xd18bd18ba3168c74634668da3d1d1a6b77

def blockUnits : List (Nat × Nat) :=
  (List.range 17).flatMap (fun j => (List.range j).map (fun i =>
    if p17w.testBit (ev i j) then (bit (ev (7 + i) (7 + j)), 0) else (0, bit (ev (7 + i) (7 + j)))))

/-- Units for the pivot `0`: adjacent to `1..6`, non-adjacent to the Paley block `7..23`. -/
def pUnits4 : List (Nat × Nat) :=
  (List.range 6).map (fun k => (bit (ev 0 (1 + k)), 0)) ++
    (List.range 17).map (fun k => (0, bit (ev 0 (7 + k))))

/-- `L = {0..4} ∪ M` and `R = {5..6} ∪ (block \ M)` as vertex masks (`m` = mask of `M` in the block). -/
def Tm (m : Nat) : Nat := 31 ||| (m <<< 7)
def Rm (m : Nat) : Nat := 96 ||| ((m ^^^ (2 ^ 17 - 1)) <<< 7)

/-- Lex clause for the pair `(u, w)`, depth `t`, agreement pattern `n` on the block columns `7..6+t`. -/
def lexP (u w n : Nat) : Nat → Nat
  | 0 => 0
  | s + 1 => if n.testBit s then lexP u w n s else lexP u w n s ||| bit (ev u (7 + s)) ||| bit (ev w (7 + s))
def lexN (u w n : Nat) : Nat → Nat
  | 0 => 0
  | s + 1 => if n.testBit s then lexN u w n s ||| bit (ev u (7 + s)) ||| bit (ev w (7 + s)) else lexN u w n s
def lexCl (u w t n : Nat) : Nat × Nat :=
  (lexP u w n t ||| bit (ev u (7 + t)), lexN u w n t ||| bit (ev w (7 + t)))

/-- Rows of `1..4` and of `5..6` in lexicographic order on the block columns `7..14`. -/
def symCl : List (Nat × Nat) :=
  [(1, 2), (2, 3), (3, 4), (5, 6)].flatMap (fun p =>
    (List.range 8).flatMap (fun t => (List.range (2 ^ t)).map (fun n => lexCl p.1 p.2 t n)))

theorem unit_pos (G : SimpleGraph (Fin 24)) {i j : Fin 24} (hij : i < j) (h : G.Adj i j) :
    validCl (asg G) (bit (ev i.val j.val), 0) :=
  ⟨by simp, ⟨ev i.val j.val, Or.inl ⟨by rw [testBit_bit]; simp, (asg_ev G hij).mpr h⟩⟩⟩

theorem unit_neg (G : SimpleGraph (Fin 24)) {i j : Fin 24} (hij : i < j) (h : ¬ G.Adj i j) :
    validCl (asg G) (0, bit (ev i.val j.val)) := by
  refine ⟨by simp, ⟨ev i.val j.val, Or.inr ⟨by rw [testBit_bit]; simp, ?_⟩⟩⟩
  cases hv : asg G (ev i.val j.val)
  · rfl
  · exact absurd ((asg_ev G hij).mp hv) h

theorem isClique_of_pairs {G : SimpleGraph (Fin 24)} {S : Finset (Fin 24)}
    (h : ∀ x ∈ S, ∀ y ∈ S, x < y → G.Adj x y) : G.IsClique (S : Set (Fin 24)) := by
  intro x hx y hy hxy
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · exact h x hx y hy hlt
  · exact (h y hy x hx hgt).symm

theorem fam_true {G : SimpleGraph (Fin 24)} {k : Nat} {allowed : Nat}
    (hno : ∀ S : Finset (Fin 24), (∀ v ∈ S, allowed.testBit v.val = true) → ¬ G.IsNClique k S) :
    ∀ cl ∈ family allowed k true, validCl (asg G) cl := by
  apply family_sound G allowed k true
  intro S hcard hall hpairs
  exact hno S hall ⟨isClique_of_pairs (fun x hx y hy hxy => (hpairs x hx y hy hxy).mpr rfl), hcard⟩

theorem fam_false {G : SimpleGraph (Fin 24)} {k : Nat} {allowed : Nat}
    (hno : ∀ S : Finset (Fin 24), (∀ v ∈ S, allowed.testBit v.val = true) → ¬ Gᶜ.IsNClique k S) :
    ∀ cl ∈ family allowed k false, validCl (asg G) cl := by
  apply family_sound G allowed k false
  intro S hcard hall hpairs
  refine hno S hall ⟨isClique_of_pairs (fun x hx y hy hxy => ?_), hcard⟩
  rw [SimpleGraph.compl_adj]
  refine ⟨ne_of_lt hxy, fun h => ?_⟩
  have := (hpairs x hx y hy hxy).mp h
  cases this

theorem blockUnits_sound (G : SimpleGraph (Fin 24))
    (hblock : ∀ i j : Fin 24, 7 ≤ i.val → i < j →
      (G.Adj i j ↔ p17w.testBit ((j.val - 7) * (j.val - 7 - 1) / 2 + (i.val - 7)) = true)) :
    ∀ cl ∈ blockUnits, validCl (asg G) cl := by
  intro cl hcl
  unfold blockUnits at hcl
  obtain ⟨j, hj, hcl⟩ := List.mem_flatMap.mp hcl
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hcl
  rw [List.mem_range] at hj hi
  let a : Fin 24 := ⟨7 + i, by omega⟩
  let b : Fin 24 := ⟨7 + j, by omega⟩
  have hab : a < b := by rw [Fin.lt_def]; simp [a, b]; omega
  have hb := hblock a b (by simp [a]) hab
  have e1 : (b.val - 7) * (b.val - 7 - 1) / 2 + (a.val - 7) = ev i j := by
    simp [a, b, ev]
  rw [e1] at hb
  split_ifs with ht
  · exact unit_pos G hab (hb.mpr ht)
  · exact unit_neg G hab (fun h => ht (hb.mp h))

end P17Glue

namespace P17Glue

open Finset SimpleGraph OMA.R45

/-! Explicit input clauses (r45-a4): a clause of a family is given by the vertex mask of its vertex set. -/

/-- The vertices of a vertex mask, increasing. -/
def vlist (V : Nat) : List Nat := (List.range 24).filter (fun x => V.testBit x)

theorem vlist_spec (V : Nat) :
    (vlist V).Pairwise (· < ·) ∧ ∀ x ∈ vlist V, x < 24 ∧ V.testBit x = true := by
  refine ⟨List.Pairwise.filter _ List.pairwise_lt_range, ?_⟩
  intro x hx
  simp only [vlist, List.mem_filter, List.mem_range] at hx
  exact hx

/-- The clause of the vertex set `V`: not all pairs of colour `c`. -/
def dcl (c : Bool) (V : Nat) : Nat × Nat :=
  if c then (0, pairBits (vlist V)) else (pairBits (vlist V), 0)

/-- `V` has `k` vertices, all allowed. -/
def dOK (allowed k : Nat) (V : Nat) : Bool :=
  ((vlist V).length == k) && (vlist V).all (fun x => allowed.testBit x)

theorem desc_sound (G : SimpleGraph (Fin 24)) (allowed k : Nat) (c : Bool)
    (hP : ∀ S : Finset (Fin 24), S.card = k → (∀ v ∈ S, allowed.testBit v.val = true) →
      (∀ x ∈ S, ∀ y ∈ S, x < y → (G.Adj x y ↔ c = true)) → False)
    (V : Nat) (hV : dOK allowed k V = true) : validCl (asg G) (dcl c V) := by
  simp only [dOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hV
  obtain ⟨hlen, hal⟩ := hV
  obtain ⟨hpw, hmem⟩ := vlist_spec V
  have hlt : ∀ x ∈ vlist V, x < 24 := fun x hx => (hmem x hx).1
  obtain ⟨S, hScard, hSmem⟩ := list_to_finset_fin hpw hlt
  have hcard : S.card = k := by rw [hScard, hlen]
  have hall : ∀ v ∈ S, allowed.testBit v.val = true := fun v hv => hal v.val ((hSmem v).mp hv)
  have hnot : ¬ (∀ x ∈ S, ∀ y ∈ S, x < y → (G.Adj x y ↔ c = true)) := fun h => hP S hcard hall h
  push Not at hnot
  obtain ⟨x, hx, y, hy, hxy, hne⟩ := hnot
  have hbit : (pairBits (vlist V)).testBit (ev x.val y.val) = true :=
    pairBits_of_mem (vlist V) hpw x.val ((hSmem x).mp hx) y.val ((hSmem y).mp hy) (Fin.lt_def.mp hxy)
  have ha := asg_ev G hxy
  cases c
  · have hadj : G.Adj x y := by
      rcases hne with ⟨h, _⟩ | ⟨_, h⟩
      · exact h
      · cases h
    show validCl (asg G) (pairBits (vlist V), 0)
    exact ⟨by simp, ⟨ev x.val y.val, Or.inl ⟨hbit, ha.mpr hadj⟩⟩⟩
  · have hnadj : ¬ G.Adj x y := by
      rcases hne with ⟨_, h⟩ | ⟨h, _⟩
      · exact absurd rfl h
      · exact h
    show validCl (asg G) (0, pairBits (vlist V))
    refine ⟨by simp, ⟨ev x.val y.val, Or.inr ⟨hbit, ?_⟩⟩⟩
    cases hv : asg G (ev x.val y.val)
    · rfl
    · exact absurd (ha.mp hv) hnadj

theorem desc_true {G : SimpleGraph (Fin 24)} {k allowed : Nat}
    (hno : ∀ S : Finset (Fin 24), (∀ v ∈ S, allowed.testBit v.val = true) → ¬ G.IsNClique k S)
    (V : Nat) (hV : dOK allowed k V = true) : validCl (asg G) (dcl true V) := by
  apply desc_sound G allowed k true _ V hV
  intro S hcard hall hpairs
  exact hno S hall ⟨isClique_of_pairs (fun x hx y hy hxy => (hpairs x hx y hy hxy).mpr rfl), hcard⟩

theorem desc_false {G : SimpleGraph (Fin 24)} {k allowed : Nat}
    (hno : ∀ S : Finset (Fin 24), (∀ v ∈ S, allowed.testBit v.val = true) → ¬ Gᶜ.IsNClique k S)
    (V : Nat) (hV : dOK allowed k V = true) : validCl (asg G) (dcl false V) := by
  apply desc_sound G allowed k false _ V hV
  intro S hcard hall hpairs
  refine hno S hall ⟨isClique_of_pairs (fun x hx y hy hxy => ?_), hcard⟩
  rw [SimpleGraph.compl_adj]
  refine ⟨ne_of_lt hxy, fun h => ?_⟩
  have := (hpairs x hx y hy hxy).mp h
  cases this

/-! Symmetry clauses. -/

/-- Row `u` is lexicographically at least row `w` on the block columns `7..14`. -/
def LexOK (G : SimpleGraph (Fin 24)) (u w : Fin 24) : Prop :=
  ∀ t : Nat, (ht : t < 8) →
    (∀ s : Nat, (hs : s < t) → (G.Adj u ⟨7 + s, by omega⟩ ↔ G.Adj w ⟨7 + s, by omega⟩)) →
    G.Adj w ⟨7 + t, by omega⟩ → G.Adj u ⟨7 + t, by omega⟩

def symPairs : List (Nat × Nat) := [(1, 2), (2, 3), (3, 4), (5, 6)]

/-- Bit facts about one lex clause, checked by evaluation. -/
def lexFact (u w t n : Nat) : Bool :=
  ((lexCl u w t n).1 &&& (lexCl u w t n).2 == 0) && (lexCl u w t n).1.testBit (ev u (7 + t)) &&
    (lexCl u w t n).2.testBit (ev w (7 + t)) &&
    (List.range t).all (fun s =>
      if n.testBit s then (lexCl u w t n).2.testBit (ev u (7 + s)) && (lexCl u w t n).2.testBit (ev w (7 + s))
      else (lexCl u w t n).1.testBit (ev u (7 + s)) && (lexCl u w t n).1.testBit (ev w (7 + s)))

def symFacts : Bool :=
  symPairs.all (fun p => (List.range 8).all (fun t => (List.range (2 ^ t)).all (fun n => lexFact p.1 p.2 t n)))

def symFacts_ok : symFacts = true := by decide +kernel

theorem asg_col (G : SimpleGraph (Fin 24)) (u : Nat) (hu : u < 7) (s : Nat) (hs : s < 17) :
    asg G (ev u (7 + s)) = true ↔ G.Adj ⟨u, by omega⟩ ⟨7 + s, by omega⟩ :=
  asg_ev G (i := ⟨u, by omega⟩) (j := ⟨7 + s, by omega⟩) (by rw [Fin.lt_def]; simp; omega)

theorem lexCl_valid (G : SimpleGraph (Fin 24)) (u w : Nat) (hu : u < 7) (hw : w < 7)
    (hlex : LexOK G ⟨u, by omega⟩ ⟨w, by omega⟩) (t n : Nat) (ht : t < 8)
    (hfacts : lexFact u w t n = true) :
    validCl (asg G) (lexCl u w t n) := by
  simp only [lexFact, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hfacts
  obtain ⟨⟨⟨hdis, hut⟩, hwt⟩, hs⟩ := hfacts
  refine ⟨hdis, ?_⟩
  have pos (s : Nat) (hst : s < t) (hb : n.testBit s = false) :
      (lexCl u w t n).1.testBit (ev u (7 + s)) = true ∧ (lexCl u w t n).1.testBit (ev w (7 + s)) = true := by
    have := hs s hst; rw [hb] at this; simpa using this
  have neg (s : Nat) (hst : s < t) (hb : n.testBit s = true) :
      (lexCl u w t n).2.testBit (ev u (7 + s)) = true ∧ (lexCl u w t n).2.testBit (ev w (7 + s)) = true := by
    have := hs s hst; rw [hb] at this; simpa using this
  by_cases hA : ∃ s, s < t ∧ asg G (ev u (7 + s)) ≠ n.testBit s
  · obtain ⟨s, hst, hne⟩ := hA
    cases hb : n.testBit s
    · rw [hb] at hne
      exact ⟨ev u (7 + s), Or.inl ⟨(pos s hst hb).1, by simpa using hne⟩⟩
    · rw [hb] at hne
      exact ⟨ev u (7 + s), Or.inr ⟨(neg s hst hb).1, by simpa using hne⟩⟩
  by_cases hB : ∃ s, s < t ∧ asg G (ev w (7 + s)) ≠ n.testBit s
  · obtain ⟨s, hst, hne⟩ := hB
    cases hb : n.testBit s
    · rw [hb] at hne
      exact ⟨ev w (7 + s), Or.inl ⟨(pos s hst hb).2, by simpa using hne⟩⟩
    · rw [hb] at hne
      exact ⟨ev w (7 + s), Or.inr ⟨(neg s hst hb).2, by simpa using hne⟩⟩
  push Not at hA hB
  have agree : ∀ s : Nat, (hs' : s < t) →
      (G.Adj ⟨u, by omega⟩ ⟨7 + s, by omega⟩ ↔ G.Adj ⟨w, by omega⟩ ⟨7 + s, by omega⟩) := by
    intro s hs'
    rw [← asg_col G u hu s (by omega), ← asg_col G w hw s (by omega), hA s hs', hB s hs']
  cases hua : asg G (ev u (7 + t))
  · have hnu : ¬ G.Adj ⟨u, by omega⟩ ⟨7 + t, by omega⟩ := by
      rw [← asg_col G u hu t (by omega), hua]; simp
    have hnw : ¬ G.Adj ⟨w, by omega⟩ ⟨7 + t, by omega⟩ := fun h => hnu (hlex t ht agree h)
    have hwa : asg G (ev w (7 + t)) = false := by
      cases hh : asg G (ev w (7 + t))
      · rfl
      · exact absurd ((asg_col G w hw t (by omega)).mp hh) hnw
    exact ⟨ev w (7 + t), Or.inr ⟨hwt, hwa⟩⟩
  · exact ⟨ev u (7 + t), Or.inl ⟨hut, hua⟩⟩

theorem symCl_sound (G : SimpleGraph (Fin 24))
    (hs : LexOK G 1 2 ∧ LexOK G 2 3 ∧ LexOK G 3 4 ∧ LexOK G 5 6) :
    ∀ cl ∈ symCl, validCl (asg G) cl := by
  have hf := symFacts_ok
  simp only [symFacts, List.all_eq_true, List.mem_range] at hf
  intro cl hcl
  simp only [symCl, List.mem_flatMap, List.mem_map, List.mem_range] at hcl
  obtain ⟨p, hp, t, ht, n, hn, rfl⟩ := hcl
  have hpt := hf p hp t ht n hn
  simp only [symPairs, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact lexCl_valid G 1 2 (by omega) (by omega) hs.1 t n ht hpt
  · exact lexCl_valid G 2 3 (by omega) (by omega) hs.2.1 t n ht hpt
  · exact lexCl_valid G 3 4 (by omega) (by omega) hs.2.2.1 t n ht hpt
  · exact lexCl_valid G 5 6 (by omega) (by omega) hs.2.2.2 t n ht hpt

/-! Degree clauses (r45-b2): the star of `v` over seven other vertices of `L`. -/

def starBits (v : Nat) : List Nat → Nat
  | [] => 0
  | w :: l => starBits v l ||| bit (if v < w then ev v w else ev w v)

theorem testBit_starBits (v : Nat) : ∀ (l : List Nat) (w : Nat), w ∈ l →
    (starBits v l).testBit (if v < w then ev v w else ev w v) = true
  | [], w, h => by cases h
  | a :: l, w, h => by
    rw [starBits, Nat.testBit_or]
    rcases List.mem_cons.mp h with rfl | h'
    · rw [testBit_bit]; simp
    · rw [testBit_starBits v l w h']; simp

/-- Descriptor `d = v * 2^24 + S`: the clause saying that `v` has a neighbour in the vertex set `S`. -/
def degcl (d : Nat) : Nat × Nat := (starBits (d / 2 ^ 24) (vlist (d % 2 ^ 24)), 0)

def dgOK (allowed : Nat) (d : Nat) : Bool :=
  decide (d / 2 ^ 24 < 24) && allowed.testBit (d / 2 ^ 24) && ((vlist (d % 2 ^ 24)).length == 7) &&
    (vlist (d % 2 ^ 24)).all (fun x => allowed.testBit x) && !((d % 2 ^ 24).testBit (d / 2 ^ 24))

theorem degcl_valid (G : SimpleGraph (Fin 24)) (allowed : Nat)
    (hdeg : ∀ v : Fin 24, allowed.testBit v.val = true → ∀ S : Finset (Fin 24),
      (∀ w ∈ S, allowed.testBit w.val = true) → v ∉ S → S.card = 7 → ∃ w ∈ S, G.Adj v w)
    (d : Nat) (hd : dgOK allowed d = true) : validCl (asg G) (degcl d) := by
  simp only [dgOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    Bool.not_eq_true'] at hd
  obtain ⟨⟨⟨⟨hv24, hva⟩, hlen⟩, hal⟩, hnv⟩ := hd
  obtain ⟨hpw, hmem⟩ := vlist_spec (d % 2 ^ 24)
  have hlt : ∀ x ∈ vlist (d % 2 ^ 24), x < 24 := fun x hx => (hmem x hx).1
  obtain ⟨S, hScard, hSmem⟩ := list_to_finset_fin hpw hlt
  let v : Fin 24 := ⟨d / 2 ^ 24, hv24⟩
  have hvS : v ∉ S := by
    intro h
    have h2 : (d % 2 ^ 24).testBit (d / 2 ^ 24) = true := (hmem _ ((hSmem v).mp h)).2
    rw [hnv] at h2
    cases h2
  obtain ⟨w, hwS, hadj⟩ := hdeg v hva S (fun w hw => hal w.val ((hSmem w).mp hw)) hvS
    (by rw [hScard, hlen])
  have hbit := testBit_starBits (d / 2 ^ 24) _ w.val ((hSmem w).mp hwS)
  refine ⟨by simp [degcl], ⟨_, Or.inl ⟨hbit, ?_⟩⟩⟩
  have hne : d / 2 ^ 24 ≠ w.val := fun h => hvS (by
    have hvw : v = w := Fin.ext h
    exact hvw ▸ hwS)
  by_cases hlt' : d / 2 ^ 24 < w.val
  · rw [if_pos hlt']
    exact (asg_ev G (i := v) (j := w) (Fin.lt_def.mpr hlt')).mpr hadj
  · rw [if_neg hlt']
    have hgt : w.val < d / 2 ^ 24 := by omega
    exact (asg_ev G (i := w) (j := v) (Fin.lt_def.mpr hgt)).mpr hadj.symm

/-! The core: a fixed position `m` of `M`, sorted rows, a certificate. -/

def inputs4 (d3 d4r d4k d5 dg : List Nat) : List (Nat × Nat) :=
  blockUnits ++ pUnits4 ++ symCl ++ d3.map (dcl true) ++ d4r.map (dcl false) ++
    d4k.map (dcl true) ++ d5.map (dcl false) ++ dg.map degcl

def fullMask (fm : Nat) (d3 d4r d4k d5 dg : List Nat) : Nat :=
  fm ||| ((2 ^ (d3.length + d4r.length + d4k.length + d5.length + dg.length) - 1) <<< 1179)

def descOK (m : Nat) (d3 d4r d4k d5 dg : List Nat) : Bool :=
  d3.all (dOK (Tm m) 3) && d4r.all (dOK (Rm m) 4) && d4k.all (dOK (2 ^ 24 - 1) 4) &&
    d5.all (dOK (2 ^ 24 - 1) 5) && dg.all (dgOK (Tm m))

theorem pUnits4_sound (G : SimpleGraph (Fin 24))
    (h0 : ∀ v : Fin 24, G.Adj 0 v ↔ 1 ≤ v.val ∧ v.val ≤ 6) :
    ∀ cl ∈ pUnits4, validCl (asg G) cl := by
  intro cl hcl
  unfold pUnits4 at hcl
  rcases List.mem_append.mp hcl with hcl | hcl
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hcl
    rw [List.mem_range] at hk
    exact unit_pos G (i := 0) (j := ⟨1 + k, by omega⟩) (by rw [Fin.lt_def]; simp)
      ((h0 _).mpr (by simp; omega))
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hcl
    rw [List.mem_range] at hk
    exact unit_neg G (i := 0) (j := ⟨7 + k, by omega⟩) (by rw [Fin.lt_def]; simp)
      (fun h => by have := (h0 _).mp h; simp at this; omega)

theorem core (m : Nat) (d3 d4r d4k d5 dg : List Nat) (G : SimpleGraph (Fin 24))
    (hK : G.CliqueFree 4) (hI : Gᶜ.CliqueFree 5)
    (h0 : ∀ v : Fin 24, G.Adj 0 v ↔ 1 ≤ v.val ∧ v.val ≤ 6)
    (hblock : ∀ i j : Fin 24, 7 ≤ i.val → i < j →
      (G.Adj i j ↔ p17w.testBit ((j.val - 7) * (j.val - 7 - 1) / 2 + (i.val - 7)) = true))
    (htri : ∀ S : Finset (Fin 24), (∀ v ∈ S, (Tm m).testBit v.val = true) → ¬ G.IsNClique 3 S)
    (hind : ∀ S : Finset (Fin 24), (∀ v ∈ S, (Rm m).testBit v.val = true) → ¬ Gᶜ.IsNClique 4 S)
    (hdeg : ∀ v : Fin 24, (Tm m).testBit v.val = true → ∀ S : Finset (Fin 24),
      (∀ w ∈ S, (Tm m).testBit w.val = true) → v ∉ S → S.card = 7 → ∃ w ∈ S, G.Adj v w)
    (hs : LexOK G 1 2 ∧ LexOK G 2 3 ∧ LexOK G 3 4 ∧ LexOK G 5 6)
    (hd : descOK m d3 d4r d4k d5 dg = true) {steps fuel fm : Nat} {chunks : List Nat}
    (cert : checkRef 12 12 4095 255 steps fuel (fullMask fm d3 d4r d4k d5 dg) (inputs4 d3 d4r d4k d5 dg) chunks
      = true) : False := by
  simp only [descOK, Bool.and_eq_true, List.all_eq_true] at hd
  obtain ⟨⟨⟨⟨h3, h4r⟩, h4k⟩, h5⟩, hdg⟩ := hd
  apply checkRef_sound cert (asg G)
  intro cl hcl
  simp only [inputs4, List.mem_append, List.mem_map] at hcl
  rcases hcl with (((((((hc | hc) | hc) | ⟨V, hV, rfl⟩) | ⟨V, hV, rfl⟩) | ⟨V, hV, rfl⟩) | ⟨V, hV, rfl⟩) |
    ⟨V, hV, rfl⟩)
  · exact blockUnits_sound G hblock cl hc
  · exact pUnits4_sound G h0 cl hc
  · exact symCl_sound G hs cl hc
  · exact desc_true htri V (h3 V hV)
  · exact desc_false hind V (h4r V hV)
  · exact desc_true (fun S _ => hK S) V (h4k V hV)
  · exact desc_false (fun S _ => hI S) V (h5 V hV)
  · exact degcl_valid G (Tm m) hdeg V (hdg V hV)

end P17Glue

namespace P17Glue

open Finset SimpleGraph OMA.R45

/-! Relabelling (r45-a4). -/

/-- Paley adjacency of block positions, symmetric. -/
def pal (x y : Nat) : Bool :=
  if x < y then p17w.testBit (ev x y) else if y < x then p17w.testBit (ev y x) else false

theorem mapClique {G H : SimpleGraph (Fin 24)} (e : G ↪g H) {S : Finset (Fin 24)} {k : Nat}
    (hs : G.IsNClique k S) : H.IsNClique k (S.map e.toEmbedding) := by
  refine ⟨?_, (Finset.card_map _).trans hs.card_eq⟩
  intro x hx y hy hxy
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hy
  exact e.map_adj_iff.mpr (hs.isClique hi hj (fun h => hxy (congrArg e h)))

/-- The hypotheses of the gluing part, with the block in symmetric form. -/
structure Hyp (G : SimpleGraph (Fin 24)) (M : Finset (Fin 24)) : Prop where
  hK : G.CliqueFree 4
  hI : Gᶜ.CliqueFree 5
  h0 : ∀ v : Fin 24, G.Adj 0 v ↔ 1 ≤ v.val ∧ v.val ≤ 6
  hb : ∀ v w : Fin 24, 7 ≤ v.val → 7 ≤ w.val → (G.Adj v w ↔ pal (v.val - 7) (w.val - 7) = true)
  hM : ∀ v ∈ M, 7 ≤ v.val
  hc : M.card = 5
  tri : ∀ S : Finset (Fin 24), (∀ v ∈ S, v.val < 5 ∨ v ∈ M) → ¬ G.IsNClique 3 S
  ind : ∀ S : Finset (Fin 24), (∀ v ∈ S, 5 ≤ v.val ∧ v ∉ M) → ¬ Gᶜ.IsNClique 4 S
  deg : ∀ v : Fin 24, (v.val < 5 ∨ v ∈ M) → ∀ S : Finset (Fin 24), (∀ w ∈ S, w.val < 5 ∨ w ∈ M) →
    v ∉ S → S.card = 7 → ∃ w ∈ S, G.Adj v w

theorem hb_of (G : SimpleGraph (Fin 24))
    (h : ∀ i j : Fin 17, i < j → (G.Adj (Fin.natAdd 7 i) (Fin.natAdd 7 j) ↔
      p17w.testBit (j.val * (j.val - 1) / 2 + i.val) = true)) :
    ∀ v w : Fin 24, 7 ≤ v.val → 7 ≤ w.val → (G.Adj v w ↔ pal (v.val - 7) (w.val - 7) = true) := by
  have key : ∀ v w : Fin 24, 7 ≤ v.val → v.val < w.val →
      (G.Adj v w ↔ p17w.testBit (ev (v.val - 7) (w.val - 7)) = true) := by
    intro v w hv hvw
    have hh := h ⟨v.val - 7, by omega⟩ ⟨w.val - 7, by omega⟩ (by rw [Fin.lt_def]; simp; omega)
    have e1 : (Fin.natAdd 7 (⟨v.val - 7, by omega⟩ : Fin 17) : Fin 24) = v := Fin.ext (by simp; omega)
    have e2 : (Fin.natAdd 7 (⟨w.val - 7, by omega⟩ : Fin 17) : Fin 24) = w := Fin.ext (by simp; omega)
    rw [e1, e2] at hh
    exact hh
  intro v w hv hw
  rcases lt_trichotomy v.val w.val with hlt | heq | hgt
  · rw [key v w hv hlt]
    simp [pal, hlt, show v.val - 7 < w.val - 7 by omega]
  · have : v = w := Fin.ext heq
    subst this
    simp [pal]
  · rw [G.adj_comm, key w v hw hgt]
    simp [pal, show ¬ v.val - 7 < w.val - 7 by omega, show w.val - 7 < v.val - 7 by omega]

theorem hblock_of {G : SimpleGraph (Fin 24)}
    (hb : ∀ v w : Fin 24, 7 ≤ v.val → 7 ≤ w.val → (G.Adj v w ↔ pal (v.val - 7) (w.val - 7) = true)) :
    ∀ i j : Fin 24, 7 ≤ i.val → i < j →
      (G.Adj i j ↔ p17w.testBit ((j.val - 7) * (j.val - 7 - 1) / 2 + (i.val - 7)) = true) := by
  intro i j hi hij
  have hlt := Fin.lt_def.mp hij
  rw [hb i j hi (by omega)]
  simp [pal, show i.val - 7 < j.val - 7 by omega, ev]

/-- Relabelling by a permutation that fixes `0` and respects the vertex classes and the block. -/
theorem transport {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M)
    (π : Equiv.Perm (Fin 24)) (p0 : π 0 = 0)
    (p16 : ∀ v : Fin 24, (1 ≤ (π v).val ∧ (π v).val ≤ 6) ↔ (1 ≤ v.val ∧ v.val ≤ 6))
    (p3 : ∀ v : Fin 24, (π v).val < 5 ↔ v.val < 5)
    (p7 : ∀ v : Fin 24, 7 ≤ (π v).val ↔ 7 ≤ v.val)
    (ppal : ∀ v w : Fin 24, 7 ≤ v.val → 7 ≤ w.val →
      pal ((π v).val - 7) ((π w).val - 7) = pal (v.val - 7) (w.val - 7)) :
    Hyp (G.comap π) (M.map π.symm.toEmbedding) := by
  let iso : G.comap π ≃g G := SimpleGraph.Iso.comap π G
  have hiso : ∀ v, iso v = π v := fun v => rfl
  have memM : ∀ v, v ∈ M.map π.symm.toEmbedding ↔ π v ∈ M := by
    intro v
    rw [Finset.mem_map_equiv]
    simp
  refine ⟨H.hK.comap iso.toEmbedding.isContained,
    H.hI.comap (SimpleGraph.Embedding.complEquiv iso.toEmbedding).isContained, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    change G.Adj (π 0) (π v) ↔ _
    rw [p0, H.h0, p16]
  · intro v w hv hw
    change G.Adj (π v) (π w) ↔ _
    rw [H.hb _ _ ((p7 v).mpr hv) ((p7 w).mpr hw), ppal v w hv hw]
  · intro v hv
    exact (p7 v).mp (H.hM _ ((memM v).mp hv))
  · rw [Finset.card_map]
    exact H.hc
  · intro S hS hcl
    apply H.tri (S.map iso.toEmbedding.toEmbedding) _ (mapClique iso.toEmbedding hcl)
    intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hx
    change (π v).val < 5 ∨ π v ∈ M
    rcases hS v hv with h | h
    · exact Or.inl ((p3 v).mpr h)
    · exact Or.inr ((memM v).mp h)
  · intro S hS hcl
    apply H.ind (S.map iso.toEmbedding.toEmbedding) _
      (mapClique (SimpleGraph.Embedding.complEquiv iso.toEmbedding) hcl)
    intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hx
    change 5 ≤ (π v).val ∧ π v ∉ M
    obtain ⟨h3, hnM⟩ := hS v hv
    refine ⟨?_, fun h => hnM ((memM v).mpr h)⟩
    have := p3 v
    omega
  · intro v hv S hS hvS hS7
    have inL : ∀ u : Fin 24, (u.val < 5 ∨ u ∈ M.map π.symm.toEmbedding) → ((π u).val < 5 ∨ π u ∈ M) := by
      intro u hu
      rcases hu with h | h
      · exact Or.inl ((p3 u).mpr h)
      · exact Or.inr ((memM u).mp h)
    obtain ⟨w', hw', hadj⟩ := H.deg (π v) (inL v hv) (S.map iso.toEmbedding.toEmbedding)
      (by
        intro x hx
        obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
        exact inL u (hS u hu))
      (by
        intro h
        obtain ⟨u, hu, hue⟩ := Finset.mem_map.mp h
        have hue' : π u = π v := hue
        exact hvS (π.injective hue' ▸ hu))
      (by rw [Finset.card_map, hS7])
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hw'
    exact ⟨u, hu, hadj⟩

end P17Glue

namespace P17Glue

open Finset SimpleGraph OMA.R45

/-! Sorting the rows of `1, 2` and of `3, 4, 5, 6` (r45-a4). -/

open Classical in
/-- The row of `u` on the block columns `7..14`, column `7` most significant. -/
noncomputable def key (G : SimpleGraph (Fin 24)) (u : Fin 24) : Nat :=
  (if G.Adj u ⟨7 + 0, by decide⟩ then 128 else 0) +
    (if G.Adj u ⟨7 + 1, by decide⟩ then 64 else 0) +
    (if G.Adj u ⟨7 + 2, by decide⟩ then 32 else 0) +
    (if G.Adj u ⟨7 + 3, by decide⟩ then 16 else 0) +
    (if G.Adj u ⟨7 + 4, by decide⟩ then 8 else 0) +
    (if G.Adj u ⟨7 + 5, by decide⟩ then 4 else 0) +
    (if G.Adj u ⟨7 + 6, by decide⟩ then 2 else 0) +
    (if G.Adj u ⟨7 + 7, by decide⟩ then 1 else 0)

theorem ite_le (p : Prop) [Decidable p] (c : Nat) : (if p then c else 0) ≤ c := by
  split <;> omega

theorem ite_eq_of_iff {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) (c : Nat) :
    (if p then c else 0) = (if q then c else 0) := by
  by_cases hp : p
  · rw [if_pos hp, if_pos (h.mp hp)]
  · rw [if_neg hp, if_neg (fun hq => hp (h.mpr hq))]

theorem lex_of_key (G : SimpleGraph (Fin 24)) (u w : Fin 24) (h : key G w ≤ key G u) : LexOK G u w := by
  classical
  intro t ht hag hw
  interval_cases t
  · by_contra hu
    have hX : (if G.Adj u ⟨7 + 0, by decide⟩ then 128 else 0) = 0 := if_neg hu
    have hY : (if G.Adj w ⟨7 + 0, by decide⟩ then 128 else 0) = 128 := if_pos hw
    have B1 := ite_le (G.Adj u ⟨7 + 1, by decide⟩) 64
    have B2 := ite_le (G.Adj u ⟨7 + 2, by decide⟩) 32
    have B3 := ite_le (G.Adj u ⟨7 + 3, by decide⟩) 16
    have B4 := ite_le (G.Adj u ⟨7 + 4, by decide⟩) 8
    have B5 := ite_le (G.Adj u ⟨7 + 5, by decide⟩) 4
    have B6 := ite_le (G.Adj u ⟨7 + 6, by decide⟩) 2
    have B7 := ite_le (G.Adj u ⟨7 + 7, by decide⟩) 1
    unfold key at h
    omega
  · by_contra hu
    have hX : (if G.Adj u ⟨7 + 1, by decide⟩ then 64 else 0) = 0 := if_neg hu
    have hY : (if G.Adj w ⟨7 + 1, by decide⟩ then 64 else 0) = 64 := if_pos hw
    have E0 := ite_eq_of_iff (hag 0 (by omega)) 128
    have B2 := ite_le (G.Adj u ⟨7 + 2, by decide⟩) 32
    have B3 := ite_le (G.Adj u ⟨7 + 3, by decide⟩) 16
    have B4 := ite_le (G.Adj u ⟨7 + 4, by decide⟩) 8
    have B5 := ite_le (G.Adj u ⟨7 + 5, by decide⟩) 4
    have B6 := ite_le (G.Adj u ⟨7 + 6, by decide⟩) 2
    have B7 := ite_le (G.Adj u ⟨7 + 7, by decide⟩) 1
    unfold key at h
    omega
  · by_contra hu
    have hX : (if G.Adj u ⟨7 + 2, by decide⟩ then 32 else 0) = 0 := if_neg hu
    have hY : (if G.Adj w ⟨7 + 2, by decide⟩ then 32 else 0) = 32 := if_pos hw
    have E0 := ite_eq_of_iff (hag 0 (by omega)) 128
    have E1 := ite_eq_of_iff (hag 1 (by omega)) 64
    have B3 := ite_le (G.Adj u ⟨7 + 3, by decide⟩) 16
    have B4 := ite_le (G.Adj u ⟨7 + 4, by decide⟩) 8
    have B5 := ite_le (G.Adj u ⟨7 + 5, by decide⟩) 4
    have B6 := ite_le (G.Adj u ⟨7 + 6, by decide⟩) 2
    have B7 := ite_le (G.Adj u ⟨7 + 7, by decide⟩) 1
    unfold key at h
    omega
  · by_contra hu
    have hX : (if G.Adj u ⟨7 + 3, by decide⟩ then 16 else 0) = 0 := if_neg hu
    have hY : (if G.Adj w ⟨7 + 3, by decide⟩ then 16 else 0) = 16 := if_pos hw
    have E0 := ite_eq_of_iff (hag 0 (by omega)) 128
    have E1 := ite_eq_of_iff (hag 1 (by omega)) 64
    have E2 := ite_eq_of_iff (hag 2 (by omega)) 32
    have B4 := ite_le (G.Adj u ⟨7 + 4, by decide⟩) 8
    have B5 := ite_le (G.Adj u ⟨7 + 5, by decide⟩) 4
    have B6 := ite_le (G.Adj u ⟨7 + 6, by decide⟩) 2
    have B7 := ite_le (G.Adj u ⟨7 + 7, by decide⟩) 1
    unfold key at h
    omega
  · by_contra hu
    have hX : (if G.Adj u ⟨7 + 4, by decide⟩ then 8 else 0) = 0 := if_neg hu
    have hY : (if G.Adj w ⟨7 + 4, by decide⟩ then 8 else 0) = 8 := if_pos hw
    have E0 := ite_eq_of_iff (hag 0 (by omega)) 128
    have E1 := ite_eq_of_iff (hag 1 (by omega)) 64
    have E2 := ite_eq_of_iff (hag 2 (by omega)) 32
    have E3 := ite_eq_of_iff (hag 3 (by omega)) 16
    have B5 := ite_le (G.Adj u ⟨7 + 5, by decide⟩) 4
    have B6 := ite_le (G.Adj u ⟨7 + 6, by decide⟩) 2
    have B7 := ite_le (G.Adj u ⟨7 + 7, by decide⟩) 1
    unfold key at h
    omega
  · by_contra hu
    have hX : (if G.Adj u ⟨7 + 5, by decide⟩ then 4 else 0) = 0 := if_neg hu
    have hY : (if G.Adj w ⟨7 + 5, by decide⟩ then 4 else 0) = 4 := if_pos hw
    have E0 := ite_eq_of_iff (hag 0 (by omega)) 128
    have E1 := ite_eq_of_iff (hag 1 (by omega)) 64
    have E2 := ite_eq_of_iff (hag 2 (by omega)) 32
    have E3 := ite_eq_of_iff (hag 3 (by omega)) 16
    have E4 := ite_eq_of_iff (hag 4 (by omega)) 8
    have B6 := ite_le (G.Adj u ⟨7 + 6, by decide⟩) 2
    have B7 := ite_le (G.Adj u ⟨7 + 7, by decide⟩) 1
    unfold key at h
    omega
  · by_contra hu
    have hX : (if G.Adj u ⟨7 + 6, by decide⟩ then 2 else 0) = 0 := if_neg hu
    have hY : (if G.Adj w ⟨7 + 6, by decide⟩ then 2 else 0) = 2 := if_pos hw
    have E0 := ite_eq_of_iff (hag 0 (by omega)) 128
    have E1 := ite_eq_of_iff (hag 1 (by omega)) 64
    have E2 := ite_eq_of_iff (hag 2 (by omega)) 32
    have E3 := ite_eq_of_iff (hag 3 (by omega)) 16
    have E4 := ite_eq_of_iff (hag 4 (by omega)) 8
    have E5 := ite_eq_of_iff (hag 5 (by omega)) 4
    have B7 := ite_le (G.Adj u ⟨7 + 7, by decide⟩) 1
    unfold key at h
    omega
  · by_contra hu
    have hX : (if G.Adj u ⟨7 + 7, by decide⟩ then 1 else 0) = 0 := if_neg hu
    have hY : (if G.Adj w ⟨7 + 7, by decide⟩ then 1 else 0) = 1 := if_pos hw
    have E0 := ite_eq_of_iff (hag 0 (by omega)) 128
    have E1 := ite_eq_of_iff (hag 1 (by omega)) 64
    have E2 := ite_eq_of_iff (hag 2 (by omega)) 32
    have E3 := ite_eq_of_iff (hag 3 (by omega)) 16
    have E4 := ite_eq_of_iff (hag 4 (by omega)) 8
    have E5 := ite_eq_of_iff (hag 5 (by omega)) 4
    have E6 := ite_eq_of_iff (hag 6 (by omega)) 2
    unfold key at h
    omega

/-- A permutation that fixes `0`, the block and the classes `{1..4}`, `{5..6}`, `{0..4}`. -/
structure SwapOK (π : Equiv.Perm (Fin 24)) : Prop where
  p0 : π 0 = 0
  p16 : ∀ v : Fin 24, (1 ≤ (π v).val ∧ (π v).val ≤ 6) ↔ (1 ≤ v.val ∧ v.val ≤ 6)
  p3 : ∀ v : Fin 24, (π v).val < 5 ↔ v.val < 5
  pblk : ∀ v : Fin 24, 7 ≤ v.val → π v = v
  p7 : ∀ v : Fin 24, 7 ≤ (π v).val ↔ 7 ≤ v.val

theorem key_comap (G : SimpleGraph (Fin 24)) (π : Equiv.Perm (Fin 24)) (hπ : SwapOK π) (u : Fin 24) :
    key (G.comap π) u = key G (π u) := by
  unfold key
  have e : ∀ c : Fin 24, 7 ≤ c.val → ∀ k : Nat,
      @ite ℕ ((G.comap π).Adj u c) (Classical.propDecidable _) k 0 =
        @ite ℕ (G.Adj (π u) c) (Classical.propDecidable _) k 0 := by
    intro c hc k
    exact @ite_eq_of_iff _ _ (Classical.propDecidable _) (Classical.propDecidable _)
      (by rw [SimpleGraph.comap_adj, hπ.pblk c hc]) k
  have e0 := e ⟨7 + 0, by decide⟩ (by decide) 128
  have e1 := e ⟨7 + 1, by decide⟩ (by decide) 64
  have e2 := e ⟨7 + 2, by decide⟩ (by decide) 32
  have e3 := e ⟨7 + 3, by decide⟩ (by decide) 16
  have e4 := e ⟨7 + 4, by decide⟩ (by decide) 8
  have e5 := e ⟨7 + 5, by decide⟩ (by decide) 4
  have e6 := e ⟨7 + 6, by decide⟩ (by decide) 2
  have e7 := e ⟨7 + 7, by decide⟩ (by decide) 1
  rw [e0, e1, e2, e3, e4, e5, e6, e7]

theorem transport_swap {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M)
    (π : Equiv.Perm (Fin 24)) (hπ : SwapOK π) :
    Hyp (G.comap π) (M.map π.symm.toEmbedding) ∧
      (∀ v, v ∈ M.map π.symm.toEmbedding ↔ v ∈ M) := by
  refine ⟨transport H π hπ.p0 hπ.p16 hπ.p3 hπ.p7 ?_, ?_⟩
  · intro v w hv hw
    rw [hπ.pblk v hv, hπ.pblk w hw]
  · intro v
    rw [Finset.mem_map_equiv]
    simp only [Equiv.symm_symm]
    by_cases hv : 7 ≤ v.val
    · rw [hπ.pblk v hv]
    · constructor
      · intro h; exact absurd ((hπ.p7 v).mp (H.hM _ h)) hv
      · intro h; exact absurd (H.hM _ h) hv

open Classical in
noncomputable def cswap (G : SimpleGraph (Fin 24)) (a b : Fin 24) : Equiv.Perm (Fin 24) :=
  if key G a < key G b then Equiv.swap a b else Equiv.refl _

theorem cswap_ok (G : SimpleGraph (Fin 24)) (a b : Fin 24) (h : SwapOK (Equiv.swap a b)) :
    SwapOK (cswap G a b) := by
  unfold cswap
  split_ifs
  · exact h
  · exact ⟨rfl, fun v => Iff.rfl, fun v => Iff.rfl, fun v _ => rfl, fun v => Iff.rfl⟩

theorem cswap_keys (G : SimpleGraph (Fin 24)) (a b : Fin 24) (hab : a ≠ b) (h : SwapOK (Equiv.swap a b)) :
    key (G.comap (cswap G a b)) a = max (key G a) (key G b) ∧
    key (G.comap (cswap G a b)) b = min (key G a) (key G b) ∧
    ∀ c : Fin 24, c ≠ a → c ≠ b → key (G.comap (cswap G a b)) c = key G c := by
  rw [key_comap G _ (cswap_ok G a b h), key_comap G _ (cswap_ok G a b h)]
  unfold cswap
  split_ifs with hlt
  · refine ⟨by rw [Equiv.swap_apply_left]; omega, by rw [Equiv.swap_apply_right]; omega, ?_⟩
    intro c hca hcb
    rw [key_comap G _ h, Equiv.swap_apply_of_ne_of_ne hca hcb]
  · refine ⟨by simp only [Equiv.refl_apply]; omega, by simp only [Equiv.refl_apply]; omega, ?_⟩
    intro c _ _
    rw [key_comap G _ ⟨rfl, fun v => Iff.rfl, fun v => Iff.rfl, fun v _ => rfl, fun v => Iff.rfl⟩]
    rfl

theorem swapOK12 : SwapOK (Equiv.swap (1 : Fin 24) 2) := ⟨by decide, by decide, by decide, by decide, by decide⟩
theorem swapOK23 : SwapOK (Equiv.swap (2 : Fin 24) 3) := ⟨by decide, by decide, by decide, by decide, by decide⟩
theorem swapOK34 : SwapOK (Equiv.swap (3 : Fin 24) 4) := ⟨by decide, by decide, by decide, by decide, by decide⟩
theorem swapOK56 : SwapOK (Equiv.swap (5 : Fin 24) 6) := ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- One comparator: a relabelled graph with the same block set and keys `max`/`min` at `a`/`b`. -/
theorem comparator {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M) (a b : Fin 24)
    (hab : a ≠ b) (h : SwapOK (Equiv.swap a b)) :
    ∃ G' M', Hyp G' M' ∧ (∀ v, v ∈ M' ↔ v ∈ M) ∧
      key G' a = max (key G a) (key G b) ∧ key G' b = min (key G a) (key G b) ∧
      ∀ c : Fin 24, c ≠ a → c ≠ b → key G' c = key G c := by
  obtain ⟨H', hM'⟩ := transport_swap H (cswap G a b) (cswap_ok G a b h)
  exact ⟨_, _, H', hM', cswap_keys G a b hab h⟩

theorem sort_step {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M) :
    ∃ G' M', Hyp G' M' ∧ (∀ v, v ∈ M' ↔ v ∈ M) ∧
      LexOK G' 1 2 ∧ LexOK G' 2 3 ∧ LexOK G' 3 4 ∧ LexOK G' 5 6 := by
  obtain ⟨G1, M1, H1, m1, a1, b1, c1⟩ := comparator H 1 2 (by decide) swapOK12
  obtain ⟨G2, M2, H2, m2, a2, b2, c2⟩ := comparator H1 2 3 (by decide) swapOK23
  obtain ⟨G3, M3, H3, m3, a3, b3, c3⟩ := comparator H2 3 4 (by decide) swapOK34
  obtain ⟨G4, M4, H4, m4, a4, b4, c4⟩ := comparator H3 1 2 (by decide) swapOK12
  obtain ⟨G5, M5, H5, m5, a5, b5, c5⟩ := comparator H4 2 3 (by decide) swapOK23
  obtain ⟨G6, M6, H6, m6, a6, b6, c6⟩ := comparator H5 1 2 (by decide) swapOK12
  obtain ⟨G7, M7, H7, m7, a7, b7, c7⟩ := comparator H6 5 6 (by decide) swapOK56
  refine ⟨G7, M7, H7, fun v => by rw [m7, m6, m5, m4, m3, m2, m1], ?_, ?_, ?_, ?_⟩
  · have e1_3 := c1 3 (by decide) (by decide)
    have e1_4 := c1 4 (by decide) (by decide)
    have e1_5 := c1 5 (by decide) (by decide)
    have e1_6 := c1 6 (by decide) (by decide)
    have e2_1 := c2 1 (by decide) (by decide)
    have e2_4 := c2 4 (by decide) (by decide)
    have e2_5 := c2 5 (by decide) (by decide)
    have e2_6 := c2 6 (by decide) (by decide)
    have e3_1 := c3 1 (by decide) (by decide)
    have e3_2 := c3 2 (by decide) (by decide)
    have e3_5 := c3 5 (by decide) (by decide)
    have e3_6 := c3 6 (by decide) (by decide)
    have e4_3 := c4 3 (by decide) (by decide)
    have e4_4 := c4 4 (by decide) (by decide)
    have e4_5 := c4 5 (by decide) (by decide)
    have e4_6 := c4 6 (by decide) (by decide)
    have e5_1 := c5 1 (by decide) (by decide)
    have e5_4 := c5 4 (by decide) (by decide)
    have e5_5 := c5 5 (by decide) (by decide)
    have e5_6 := c5 6 (by decide) (by decide)
    have e6_3 := c6 3 (by decide) (by decide)
    have e6_4 := c6 4 (by decide) (by decide)
    have e6_5 := c6 5 (by decide) (by decide)
    have e6_6 := c6 6 (by decide) (by decide)
    have e7_1 := c7 1 (by decide) (by decide)
    have e7_2 := c7 2 (by decide) (by decide)
    have e7_3 := c7 3 (by decide) (by decide)
    have e7_4 := c7 4 (by decide) (by decide)
    exact lex_of_key G7 1 2 (by omega)
  · have e1_3 := c1 3 (by decide) (by decide)
    have e1_4 := c1 4 (by decide) (by decide)
    have e1_5 := c1 5 (by decide) (by decide)
    have e1_6 := c1 6 (by decide) (by decide)
    have e2_1 := c2 1 (by decide) (by decide)
    have e2_4 := c2 4 (by decide) (by decide)
    have e2_5 := c2 5 (by decide) (by decide)
    have e2_6 := c2 6 (by decide) (by decide)
    have e3_1 := c3 1 (by decide) (by decide)
    have e3_2 := c3 2 (by decide) (by decide)
    have e3_5 := c3 5 (by decide) (by decide)
    have e3_6 := c3 6 (by decide) (by decide)
    have e4_3 := c4 3 (by decide) (by decide)
    have e4_4 := c4 4 (by decide) (by decide)
    have e4_5 := c4 5 (by decide) (by decide)
    have e4_6 := c4 6 (by decide) (by decide)
    have e5_1 := c5 1 (by decide) (by decide)
    have e5_4 := c5 4 (by decide) (by decide)
    have e5_5 := c5 5 (by decide) (by decide)
    have e5_6 := c5 6 (by decide) (by decide)
    have e6_3 := c6 3 (by decide) (by decide)
    have e6_4 := c6 4 (by decide) (by decide)
    have e6_5 := c6 5 (by decide) (by decide)
    have e6_6 := c6 6 (by decide) (by decide)
    have e7_1 := c7 1 (by decide) (by decide)
    have e7_2 := c7 2 (by decide) (by decide)
    have e7_3 := c7 3 (by decide) (by decide)
    have e7_4 := c7 4 (by decide) (by decide)
    exact lex_of_key G7 2 3 (by omega)
  · have e1_3 := c1 3 (by decide) (by decide)
    have e1_4 := c1 4 (by decide) (by decide)
    have e1_5 := c1 5 (by decide) (by decide)
    have e1_6 := c1 6 (by decide) (by decide)
    have e2_1 := c2 1 (by decide) (by decide)
    have e2_4 := c2 4 (by decide) (by decide)
    have e2_5 := c2 5 (by decide) (by decide)
    have e2_6 := c2 6 (by decide) (by decide)
    have e3_1 := c3 1 (by decide) (by decide)
    have e3_2 := c3 2 (by decide) (by decide)
    have e3_5 := c3 5 (by decide) (by decide)
    have e3_6 := c3 6 (by decide) (by decide)
    have e4_3 := c4 3 (by decide) (by decide)
    have e4_4 := c4 4 (by decide) (by decide)
    have e4_5 := c4 5 (by decide) (by decide)
    have e4_6 := c4 6 (by decide) (by decide)
    have e5_1 := c5 1 (by decide) (by decide)
    have e5_4 := c5 4 (by decide) (by decide)
    have e5_5 := c5 5 (by decide) (by decide)
    have e5_6 := c5 6 (by decide) (by decide)
    have e6_3 := c6 3 (by decide) (by decide)
    have e6_4 := c6 4 (by decide) (by decide)
    have e6_5 := c6 5 (by decide) (by decide)
    have e6_6 := c6 6 (by decide) (by decide)
    have e7_1 := c7 1 (by decide) (by decide)
    have e7_2 := c7 2 (by decide) (by decide)
    have e7_3 := c7 3 (by decide) (by decide)
    have e7_4 := c7 4 (by decide) (by decide)
    exact lex_of_key G7 3 4 (by omega)
  · have e1_3 := c1 3 (by decide) (by decide)
    have e1_4 := c1 4 (by decide) (by decide)
    have e1_5 := c1 5 (by decide) (by decide)
    have e1_6 := c1 6 (by decide) (by decide)
    have e2_1 := c2 1 (by decide) (by decide)
    have e2_4 := c2 4 (by decide) (by decide)
    have e2_5 := c2 5 (by decide) (by decide)
    have e2_6 := c2 6 (by decide) (by decide)
    have e3_1 := c3 1 (by decide) (by decide)
    have e3_2 := c3 2 (by decide) (by decide)
    have e3_5 := c3 5 (by decide) (by decide)
    have e3_6 := c3 6 (by decide) (by decide)
    have e4_3 := c4 3 (by decide) (by decide)
    have e4_4 := c4 4 (by decide) (by decide)
    have e4_5 := c4 5 (by decide) (by decide)
    have e4_6 := c4 6 (by decide) (by decide)
    have e5_1 := c5 1 (by decide) (by decide)
    have e5_4 := c5 4 (by decide) (by decide)
    have e5_5 := c5 5 (by decide) (by decide)
    have e5_6 := c5 6 (by decide) (by decide)
    have e6_3 := c6 3 (by decide) (by decide)
    have e6_4 := c6 4 (by decide) (by decide)
    have e6_5 := c6 5 (by decide) (by decide)
    have e6_6 := c6 6 (by decide) (by decide)
    have e7_1 := c7 1 (by decide) (by decide)
    have e7_2 := c7 2 (by decide) (by decide)
    have e7_3 := c7 3 (by decide) (by decide)
    have e7_4 := c7 4 (by decide) (by decide)
    exact lex_of_key G7 5 6 (by omega)

end P17Glue

namespace P17Glue

/-- The 68 triangles of the Paley graph on `ZMod 17`. -/
def p17tris : List (Nat × Nat × Nat) := [(0,1,2),(0,1,9),(0,1,16),(0,2,4),(0,2,15),(0,4,8),(0,4,13),(0,8,9),(0,8,16),(0,9,13),(0,13,15),(0,15,16),(1,2,3),(1,2,10),(1,3,5),(1,3,16),(1,5,9),(1,5,14),(1,9,10),(1,10,14),(1,14,16),(2,3,4),(2,3,11),(2,4,6),(2,6,10),(2,6,15),(2,10,11),(2,11,15),(3,4,5),(3,4,12),(3,5,7),(3,7,11),(3,7,16),(3,11,12),(3,12,16),(4,5,6),(4,5,13),(4,6,8),(4,8,12),(4,12,13),(5,6,7),(5,6,14),(5,7,9),(5,9,13),(5,13,14),(6,7,8),(6,7,15),(6,8,10),(6,10,14),(6,14,15),(7,8,9),(7,8,16),(7,9,11),(7,11,15),(7,15,16),(8,9,10),(8,10,12),(8,12,16),(9,10,11),(9,11,13),(10,11,12),(10,12,14),(11,12,13),(11,13,15),(12,13,14),(12,14,16),(13,14,15),(14,15,16)]

/-- The 20 orbit representatives of the triangle-free 5-subsets. -/
def repsL : List Nat := [0x5b,0x9b,0x41b,0xcb,0x14b,0x44b,0x84b,0x104b,0x204b,0x404b,0x804b,0x18b,0x408b,0x140b,0x240b,0x280b,0x833,0x893,0x4093,0x10c3]

/-- Bucket `b`: every triangle-free 5-subset `m` with smallest elements `0, b`: an affine map index `k` and a representative index `j`. -/
def orbTable : List (List (Nat × Nat × Nat)) := [[],
  [(91,0,0),(155,0,1),(1051,0,2),(2075,123,2),(16411,123,1),(32795,123,0),(203,0,3),(331,0,4),(1099,0,5),(2123,0,6),(4171,0,7),(8267,0,8),(16459,0,9),(32843,0,10),(395,0,11),(1163,61,9),(4235,92,5),(8331,18,4),(16523,0,12),(32907,18,11),(1291,76,1),(2315,76,3),(4363,76,11),(8459,47,9),(16651,105,5),(33035,76,12),(3083,54,0),(5131,0,13),(9227,0,14),(33803,61,12),(10251,0,15),(18443,105,14),(34827,102,11),(12299,71,15),(20491,105,2),(36875,120,10),(24587,105,13),(49163,14,0),(179,109,13),(1075,61,13),(2099,0,16),(4147,80,13),(32819,32,13),(211,126,3),(1107,40,11),(2131,108,6),(4179,34,14),(16467,108,15),(32851,32,2),(1171,61,7),(2195,0,17),(4243,34,8),(16531,0,18),(32915,32,14),(3091,69,10),(5139,34,15),(33811,32,5),(6163,55,4),(18451,120,18),(34835,120,12),(20499,29,15),(36883,120,9),(49171,14,1),(355,76,15),(1123,40,1),(2147,90,18),(4195,35,18),(8291,85,1),(32867,66,15),(419,127,11),(1187,61,5),(2211,22,10),(4259,109,7),(8355,35,2),(32931,120,15),(1315,61,2),(2339,76,6),(4387,97,3),(8483,35,0),(33059,120,14),(3107,90,12),(5155,61,14),(9251,85,0),(33827,90,9),(6179,35,17),(10275,85,2),(34851,102,4),(12323,35,1),(36899,120,8),(1219,61,4),(2243,41,17),(4291,0,19),(8387,85,17),(16579,82,4),(2371,76,8),(4419,23,9),(8515,76,14),(16707,86,15),(33091,120,13),(3139,40,12),(5187,114,9),(9283,40,3),(33859,61,11),(6211,11,19),(10307,28,7),(18499,86,8),(34883,45,5),(12355,85,18),(20547,86,14),(36931,120,7),(24643,57,13),(1411,61,0),(2435,76,10),(4483,97,12),(8579,47,12),(16771,51,10),(33155,83,0),(3203,61,10),(5251,61,8),(9347,61,6),(33923,61,3),(6275,96,17),(10371,115,10),(18563,120,17),(12419,47,18),(20611,29,6),(36995,120,6),(24707,13,16),(49283,14,2),(3331,76,0),(9475,76,2),(34051,61,1),(6403,76,4),(10499,76,5),(18691,76,7),(35075,76,9),(12547,97,1),(20739,97,11),(37123,120,5),(24835,76,13),(49411,120,2),(11267,10,11),(35843,120,11),(13315,61,15),(37891,120,4),(22531,11,3),(38915,120,3),(26627,28,13),(51203,120,1),(53251,120,0)],
  [(109,125,0),(301,2,10),(557,20,11),(1069,78,12),(4141,63,12),(8237,104,11),(16429,122,10),(65581,16,0),(205,17,13),(333,17,2),(589,17,14),(4173,17,5),(8269,122,12),(16461,122,9),(65613,16,1),(397,51,15),(653,122,15),(1165,122,14),(4237,92,9),(8333,104,4),(16525,122,8),(1293,122,13),(4365,63,11),(8461,47,5),(16653,122,7),(1549,68,0),(4621,63,3),(16909,122,6),(66061,16,2),(5133,63,1),(9229,78,9),(17421,122,5),(66573,122,2),(12301,122,11),(20493,122,4),(24589,122,3),(73741,122,1),(81933,122,0),(357,110,2),(613,17,15),(2149,91,14),(4197,17,6),(8293,85,11),(65637,16,3),(421,127,4),(1189,53,17),(2213,22,3),(4261,22,19),(8357,104,3),(16549,73,17),(65701,16,4),(1317,17,16),(2341,104,18),(4389,97,6),(8485,104,12),(16677,17,17),(1573,68,2),(2597,39,13),(4645,39,7),(16933,94,10),(66085,16,5),(5157,78,18),(9253,85,4),(17445,44,10),(66597,16,6),(6181,70,8),(10277,104,1),(18469,104,17),(67621,16,7),(12325,56,5),(20517,65,17),(69669,16,8),(73765,16,9),(81957,16,10),(709,6,15),(2245,91,2),(4293,17,7),(8389,104,10),(16581,82,5),(65733,16,11),(2373,110,1),(4421,17,0),(8517,110,0),(16709,17,1),(2629,91,13),(4677,17,8),(16965,36,4),(66117,60,9),(6213,17,9),(10309,28,0),(18501,17,12),(67653,91,5),(12357,17,10),(20549,17,3),(69701,17,4),(24645,36,11),(73797,16,12),(81989,17,11),(1413,7,13),(2437,41,15),(4485,51,14),(8581,104,9),(16773,51,8),(1669,53,1),(4741,68,18),(17029,60,18),(66181,75,1),(5253,53,18),(9349,104,8),(17541,99,7),(66693,75,3),(6277,70,14),(10373,104,0),(18565,41,6),(67717,75,11),(12421,104,7),(20613,17,19),(69765,46,9),(24709,104,6),(73861,104,5),(82053,75,12),(9477,47,13),(17669,99,13),(6405,97,15),(10501,28,1),(18693,17,18),(12549,47,2),(20741,116,3),(24837,47,14),(5637,68,1),(17925,53,2),(67077,53,0),(6661,131,13),(18949,26,16),(68101,16,13),(20997,68,17),(70149,16,14),(82437,60,12),(13317,132,15),(70661,16,15),(25605,104,15),(74757,104,14),(82949,118,11),(22533,11,4),(71685,70,15),(26629,28,2),(75781,104,2),(83973,119,10),(77829,104,13),(90117,13,0)],
  [(217,126,1),(601,3,9),(1113,3,12),(2137,108,5),(16473,108,14),(32857,108,2),(65625,108,13),(665,111,15),(1177,3,18),(16537,123,18),(32921,32,15),(1561,68,4),(2585,89,15),(16921,89,8),(33305,89,14),(66073,60,13),(3097,54,10),(17433,123,17),(33817,32,6),(66585,16,16),(18457,79,7),(34841,100,11),(67609,79,13),(49177,14,3),(81945,31,13),(361,125,10),(617,125,9),(1129,125,8),(2153,125,7),(4201,125,6),(8297,125,5),(32873,125,4),(65641,125,3),(1321,76,17),(2345,20,17),(4393,97,10),(8489,47,10),(16681,107,17),(33065,51,17),(1577,68,5),(2601,20,1),(4649,39,4),(16937,20,12),(33321,20,3),(66089,39,11),(3113,54,8),(5161,63,18),(9257,85,7),(17449,44,6),(33833,20,19),(66601,107,6),(10281,85,13),(18473,20,18),(34857,102,3),(67625,50,14),(12329,56,2),(20521,29,16),(36905,71,17),(73769,107,15),(49193,14,4),(81961,31,2),(713,111,14),(1225,126,18),(4297,92,8),(8393,126,17),(16585,82,7),(2377,110,17),(4425,23,12),(8521,47,6),(16713,23,18),(33097,32,16),(1609,68,7),(2633,26,18),(4681,63,19),(16969,60,19),(33353,102,18),(66121,60,7),(3145,54,6),(5193,114,8),(9289,40,19),(33865,95,6),(66633,16,17),(10313,28,8),(18505,57,19),(34889,102,12),(67657,50,8),(12361,71,6),(20553,116,18),(36937,32,17),(24649,57,7),(73801,16,18),(81993,31,14),(1417,7,14),(4489,92,0),(8585,47,3),(16777,51,6),(33161,83,2),(1673,68,9),(4745,92,4),(17033,111,8),(33417,37,13),(5257,92,7),(9353,47,19),(17545,37,19),(33929,37,7),(12425,92,3),(20617,92,6),(37001,92,10),(24713,13,17),(49289,14,5),(3337,54,3),(9481,47,7),(17673,25,8),(34057,76,18),(10505,47,4),(18697,54,19),(35081,100,4),(12553,47,0),(20745,116,12),(37129,42,10),(24841,47,8),(49417,14,6),(5641,68,3),(17929,68,6),(34313,68,8),(67081,68,10),(18953,113,18),(35337,102,1),(68105,50,15),(21001,29,17),(37385,102,17),(49673,14,7),(82441,31,5),(11273,54,9),(19465,54,7),(35849,54,5),(68617,54,4),(13321,132,14),(37897,63,17),(25609,13,18),(74761,119,18),(50185,14,8),(82953,119,12),(26633,28,14),(75785,28,15),(51209,14,9),(83977,119,9),(53257,14,10),(90121,13,1)],
  [(1201,4,8),(2225,22,4),(4273,34,9),(16561,4,14),(32945,4,15),(65713,75,15),(1585,89,1),(2609,39,2),(4657,39,0),(16945,89,0),(33329,89,2),(66097,39,1),(3121,89,17),(5169,80,14),(17457,44,3),(33841,32,7),(66609,89,18),(6193,34,12),(18481,65,6),(34865,102,10),(67633,34,18),(20529,80,2),(36913,80,5),(69681,101,1),(49201,14,11),(81969,65,15),(721,108,11),(1233,126,12),(2257,108,4),(4305,34,5),(16593,82,9),(65745,126,11),(1617,89,11),(2641,108,3),(4689,108,12),(16977,89,4),(33361,108,1),(66129,60,5),(3153,108,10),(5201,114,0),(33873,32,0),(66641,21,10),(6225,108,9),(18513,108,8),(34897,108,0),(67665,108,7),(20561,34,13),(36945,32,1),(69713,34,2),(82001,119,15),(1681,129,5),(4753,34,10),(17041,89,7),(33425,89,13),(66193,60,2),(3217,130,17),(5265,34,6),(17553,44,19),(33937,32,8),(66705,75,6),(6289,34,3),(18577,34,19),(67729,96,3),(20625,34,7),(37009,34,4),(69777,34,0),(49297,58,9),(82065,119,14),(5649,68,11),(17937,89,3),(34321,32,9),(67089,89,12),(6673,55,11),(18961,89,6),(35345,26,0),(68113,60,14),(21009,89,10),(37393,32,12),(70161,101,0),(49681,89,5),(82449,89,9),(19473,10,17),(35857,32,10),(68625,34,17),(37905,32,3),(70673,101,2),(50193,32,4),(82961,118,4),(22545,11,5),(38929,34,11),(71697,34,1),(51217,14,12),(83985,119,8),(53265,32,11)],
  [(2401,5,7),(4449,97,5),(8545,81,11),(33121,5,13),(1633,68,13),(2657,39,14),(4705,39,8),(33377,39,15),(66145,60,4),(3169,40,18),(5217,114,7),(9313,85,3),(33889,66,14),(66657,40,17),(6241,5,19),(10337,28,9),(34913,102,9),(67681,16,19),(12385,85,12),(36961,66,8),(69729,101,17),(73825,81,4),(1441,51,12),(2465,22,5),(4513,97,9),(8609,51,11),(16801,51,3),(33185,51,1),(3233,22,6),(5281,27,19),(9377,85,6),(17569,44,7),(33953,83,18),(66721,75,8),(6305,22,7),(10401,22,0),(18593,22,8),(67745,22,9),(12449,56,14),(20641,73,18),(37025,58,18),(69793,75,14),(73889,85,15),(49313,73,1),(82081,119,13),(3361,130,6),(9505,85,10),(17697,44,4),(34081,51,18),(6433,97,8),(10529,28,12),(18721,51,19),(35105,102,8),(12577,97,0),(20769,97,4),(37153,97,7),(49441,73,3),(5665,39,9),(17953,44,0),(34337,68,14),(67105,39,12),(6689,39,5),(18977,113,12),(35361,102,0),(68129,113,9),(21025,39,10),(37409,39,6),(70177,39,3),(49697,73,11),(82465,60,11),(11297,85,5),(19489,44,8),(35873,102,7),(68641,10,19),(13345,85,9),(37921,32,19),(70689,27,7),(74785,85,8),(50209,44,9),(82977,44,5),(22561,11,6),(38945,102,6),(71713,101,18),(75809,85,14),(51233,102,5),(84001,119,7),(77857,56,13),(53281,73,12)],
  [(1729,129,2),(4801,6,6),(17089,82,3),(66241,60,0),(3265,6,16),(5313,114,6),(9409,6,17),(66753,75,10),(6337,96,18),(10433,28,10),(18625,82,6),(67777,96,12),(12481,47,17),(20673,82,8),(69825,46,12),(24769,82,10),(73921,67,10),(82113,82,0),(6465,97,14),(10561,28,3),(18753,110,18),(35137,45,13),(12609,97,2),(20801,116,1),(37185,97,13),(24897,47,15),(5697,114,5),(34369,95,15),(67137,60,10),(6721,131,7),(19009,26,17),(35393,26,1),(68161,60,8),(21057,116,17),(37441,32,18),(70209,60,6),(82497,60,3),(11329,28,4),(35905,45,2),(68673,95,17),(13377,114,4),(37953,114,3),(70721,114,10),(74817,119,17),(22593,11,7),(38977,45,14),(71745,46,18),(26689,28,5),(75841,28,6),(84033,119,6),(77889,12,16),(90177,13,2)],
  [(3457,7,2),(9601,7,5),(17793,51,9),(34177,83,1),(6529,51,13),(10625,47,11),(18817,51,7),(12673,47,1),(20865,51,5),(37249,51,2),(24961,51,4),(49537,51,0),(5761,68,12),(18049,129,14),(34433,129,13),(67201,75,0),(21121,60,17),(37505,24,16),(70273,75,2),(49793,14,13),(82561,60,1),(11393,10,12),(19585,10,18),(68737,75,4),(13441,132,8),(38017,83,17),(70785,75,5),(25729,133,18),(74881,75,7),(50305,14,14),(83073,75,9),(22657,11,8),(71809,96,1),(26753,133,12),(75905,96,11),(84097,119,5),(77953,75,13),(53377,58,12),(90241,119,2)],
  [(11521,28,11),(19713,25,14),(36097,130,15),(25857,25,15),(50433,14,15),(22785,11,9),(39169,102,15),(26881,133,9),(51457,102,14),(53505,116,11)],
  [(38401,9,4),(71169,9,11),(50689,68,15),(83457,119,11),(23041,11,10),(39425,26,2),(72193,60,15),(51713,102,2),(84481,119,4),(53761,134,10)],
  [(27649,10,1),(76801,10,3),(52225,102,13),(84993,119,3),(78849,27,13),(91137,119,1)],
  [(55297,11,0),(92161,119,0)],
  [],
  [],
  [],
  [],
  []]

end P17Glue

namespace P17Glue

open Finset SimpleGraph OMA.R45

/-! Orbit step (r45-a4): an affine automorphism `x ↦ a x + b` of the Paley block moves `M` to a representative. -/

def fA (k : Nat) : Nat := [1, 2, 4, 8, 9, 13, 15, 16].getD (k / 17) 1
def fI (k : Nat) : Nat := [1, 9, 13, 15, 2, 4, 8, 16].getD (k / 17) 1
def aff (k x : Nat) : Nat := (fA k * x + k % 17) % 17
def fwd (k v : Nat) : Nat := if v < 7 then v else 7 + aff k (v - 7)
def bwd (k v : Nat) : Nat := if v < 7 then v else 7 + (fI k * (v - 7 + 17 - k % 17)) % 17

def affFacts : Bool :=
  (List.range 136).all (fun k =>
    (List.range 24).all (fun v =>
      decide (fwd k v < 24) && decide (bwd k v < 24) && (bwd k (fwd k v) == v) && (fwd k (bwd k v) == v)) &&
    (List.range 17).all (fun x => decide (aff k x < 17) &&
      (List.range 17).all (fun y => pal (aff k x) (aff k y) == pal x y)))

def affFacts_ok : affFacts = true := by decide +kernel

theorem affV (k : Nat) (hk : k < 136) (v : Nat) (hv : v < 24) :
    fwd k v < 24 ∧ bwd k v < 24 ∧ bwd k (fwd k v) = v ∧ fwd k (bwd k v) = v := by
  have h := affFacts_ok
  simp only [affFacts, List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := (h k hk).1 v hv
  exact ⟨h1, h2, h3, h4⟩

theorem affX (k : Nat) (hk : k < 136) (x : Nat) (hx : x < 17) :
    aff k x < 17 ∧ ∀ y, y < 17 → pal (aff k x) (aff k y) = pal x y := by
  have h := affFacts_ok
  simp only [affFacts, List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at h
  exact (h k hk).2 x hx

def alpha (k : Nat) (hk : k < 136) : Equiv.Perm (Fin 24) where
  toFun v := ⟨fwd k v.val, (affV k hk v.val v.isLt).1⟩
  invFun v := ⟨bwd k v.val, (affV k hk v.val v.isLt).2.1⟩
  left_inv v := Fin.ext (affV k hk v.val v.isLt).2.2.1
  right_inv v := Fin.ext (affV k hk v.val v.isLt).2.2.2

theorem alpha_val (k : Nat) (hk : k < 136) (v : Fin 24) : (alpha k hk v).val = fwd k v.val := rfl

theorem fwd_lo (k v : Nat) (hv : v < 7) : fwd k v = v := by simp [fwd, hv]
theorem fwd_hi (k v : Nat) (hv : 7 ≤ v) : fwd k v = 7 + aff k (v - 7) := by
  simp [fwd, show ¬ v < 7 by omega]

theorem transport_alpha {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M)
    (k : Nat) (hk : k < 136) :
    Hyp (G.comap (alpha k hk)) (M.map (alpha k hk).symm.toEmbedding) := by
  apply transport H (alpha k hk)
  · exact Fin.ext (by rw [alpha_val]; rfl)
  · intro v
    rw [alpha_val]
    by_cases hv : v.val < 7
    · rw [fwd_lo k _ hv]
    · rw [fwd_hi k _ (by omega)]; omega
  · intro v
    rw [alpha_val]
    by_cases hv : v.val < 7
    · rw [fwd_lo k _ hv]
    · rw [fwd_hi k _ (by omega)]; omega
  · intro v
    rw [alpha_val]
    by_cases hv : v.val < 7
    · rw [fwd_lo k _ hv]
    · rw [fwd_hi k _ (by omega)]; omega
  · intro v w hv hw
    rw [alpha_val, alpha_val, fwd_hi k _ hv, fwd_hi k _ hw]
    simp only [Nat.add_sub_cancel_left]
    exact (affX k hk (v.val - 7) (by omega)).2 (w.val - 7) (by omega)

/-! The mask of `M`. -/

noncomputable def maskOf (M : Finset (Fin 24)) : Nat := ∑ i ∈ M.image (fun v => v.val - 7), 2 ^ i

theorem testBit_maskOf (M : Finset (Fin 24)) (i : Nat) :
    (maskOf M).testBit i = true ↔ i ∈ M.image (fun v => v.val - 7) := by
  rw [← Nat.mem_bitIndices, ← List.mem_toFinset, maskOf, Finset.toFinset_bitIndices_sum_two_pow]

theorem mem_iff_bit {M : Finset (Fin 24)} (hM : ∀ v ∈ M, 7 ≤ v.val) (v : Fin 24) (hv : 7 ≤ v.val) :
    v ∈ M ↔ (maskOf M).testBit (v.val - 7) = true := by
  rw [testBit_maskOf]
  constructor
  · intro h; exact Finset.mem_image.mpr ⟨v, h, rfl⟩
  · intro h
    obtain ⟨w, hw, hwv⟩ := Finset.mem_image.mp h
    have := hM w hw
    have : w = v := Fin.ext (by omega)
    exact this ▸ hw

theorem bit_lt {M : Finset (Fin 24)} (i : Nat) (h : (maskOf M).testBit i = true) : i < 17 := by
  rw [testBit_maskOf] at h
  obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp h
  have := w.isLt
  omega

/-! The decided case split over all masks. -/

def triM (m : Nat) : Bool := p17tris.any (fun t => m.testBit t.1 && m.testBit t.2.1 && m.testBit t.2.2)

def trisOK : Bool := p17tris.all (fun t => decide (t.1 < 17) && decide (t.2.1 < 17) && decide (t.2.2 < 17) &&
  decide (t.1 < t.2.1) && decide (t.2.1 < t.2.2) && pal t.1 t.2.1 && pal t.1 t.2.2 && pal t.2.1 t.2.2)

def trisOK_ok : trisOK = true := by decide +kernel

/-- Rotation of a block mask by `a` positions (the hint for the table lookup). -/
def rot (m a : Nat) : Nat := (m >>> a) ||| ((m <<< (17 - a)) % 2 ^ 17)

def orbChk (m a b : Nat) : Bool :=
  match (orbTable.getD ((b + 17 - a) % 17) []).find? (fun e => e.1 == rot m a) with
  | some e => decide (e.2.1 / 17 * 17 + (e.2.1 % 17 + a) % 17 < 136) && decide (e.2.2 < 20) &&
      (List.range 17).all (fun x => m.testBit (aff (e.2.1 / 17 * 17 + (e.2.1 % 17 + a) % 17) x) ==
        (repsL.getD e.2.2 0).testBit x)
  | none => false

def mk5 (a0 a1 a2 a3 a4 : Nat) : Nat := 2 ^ a0 + 2 ^ a1 + 2 ^ a2 + 2 ^ a3 + 2 ^ a4

/-- `x` closes a Paley triangle with two elements of `l`. -/
def triAny (l : List Nat) (x : Nat) : Bool := l.any (fun y => l.any (fun z => pal y z && pal y x && pal z x))

theorem triAny_sound {l : List Nat} {x : Nat} (h : triAny l x = true) :
    ∃ y ∈ l, ∃ z ∈ l, pal y z = true ∧ pal y x = true ∧ pal z x = true := by
  obtain ⟨y, hy, h1⟩ := List.any_eq_true.mp h
  obtain ⟨z, hz, h2⟩ := List.any_eq_true.mp h1
  simp only [Bool.and_eq_true] at h2
  exact ⟨y, hy, z, hz, h2.1.1, h2.1.2, h2.2⟩

/-- Increasing 5-tuples with smallest element `a0`, pruned at the first Paley triangle; the triangle-free ones
must hit the orbit table. -/
def chkA (a0 : Nat) : Bool :=
  (List.range' (a0 + 1) (16 - a0)).all fun a1 =>
  (List.range' (a1 + 1) (16 - a1)).all fun a2 => triAny [a0, a1] a2 ||
  (List.range' (a2 + 1) (16 - a2)).all fun a3 => triAny [a0, a1, a2] a3 ||
  (List.range' (a3 + 1) (16 - a3)).all fun a4 => triAny [a0, a1, a2, a3] a4 ||
    orbChk (mk5 a0 a1 a2 a3 a4) a0 a1

def chkA00 : chkA 0 = true := by decide +kernel
def chkA01 : chkA 1 = true := by decide +kernel
def chkA02 : chkA 2 = true := by decide +kernel
def chkA03 : chkA 3 = true := by decide +kernel
def chkA04 : chkA 4 = true := by decide +kernel
def chkA05 : chkA 5 = true := by decide +kernel
def chkA06 : chkA 6 = true := by decide +kernel
def chkA07 : chkA 7 = true := by decide +kernel
def chkA08 : chkA 8 = true := by decide +kernel
def chkA09 : chkA 9 = true := by decide +kernel
def chkA10 : chkA 10 = true := by decide +kernel
def chkA11 : chkA 11 = true := by decide +kernel
def chkA12 : chkA 12 = true := by decide +kernel
def chkA13 : chkA 13 = true := by decide +kernel
def chkA14 : chkA 14 = true := by decide +kernel
def chkA15 : chkA 15 = true := by decide +kernel
def chkA16 : chkA 16 = true := by decide +kernel

theorem chkA_all (a0 : Nat) (h : a0 < 17) : chkA a0 = true := by
  interval_cases a0
  exacts [chkA00, chkA01, chkA02, chkA03, chkA04, chkA05, chkA06, chkA07, chkA08, chkA09, chkA10, chkA11, chkA12, chkA13, chkA14, chkA15, chkA16]

theorem tuple_case (P : Nat → Prop)
    (hP : ∀ x y z, P x → P y → P z → pal x y = true → pal x z = true → pal y z = true → False)
    (a0 a1 a2 a3 a4 : Nat) (h1 : a0 < a1) (h2 : a1 < a2) (h3 : a2 < a3) (h4 : a3 < a4) (h5 : a4 < 17)
    (p0 : P a0) (p1 : P a1) (p2 : P a2) (p3 : P a3) (p4 : P a4) :
    orbChk (mk5 a0 a1 a2 a3 a4) a0 a1 = true := by
  have tri : ∀ (l : List Nat) (x : Nat), (∀ y ∈ l, P y) → P x → triAny l x = true → False := by
    intro l x hl hx ht
    obtain ⟨y, hy, z, hz, hyz, hyx, hzx⟩ := triAny_sound ht
    exact hP y z x (hl y hy) (hl z hz) hx hyz hyx hzx
  have h := chkA_all a0 (by omega)
  simp only [chkA, List.all_eq_true, List.mem_range'_1, Bool.or_eq_true] at h
  have g1 := h a1 ⟨by omega, by omega⟩
  rcases g1 a2 ⟨by omega, by omega⟩ with t | g2
  · exact (tri _ _ (by simp [p0, p1]) p2 t).elim
  rcases g2 a3 ⟨by omega, by omega⟩ with t | g3
  · exact (tri _ _ (by simp [p0, p1, p2]) p3 t).elim
  rcases g3 a4 ⟨by omega, by omega⟩ with t | g4
  · exact (tri _ _ (by simp [p0, p1, p2, p3]) p4 t).elim
  exact g4

theorem mask_tuple {M : Finset (Fin 24)} (hM : ∀ v ∈ M, 7 ≤ v.val) (hc : M.card = 5) :
    ∃ a0 a1 a2 a3 a4 : Nat, a0 < a1 ∧ a1 < a2 ∧ a2 < a3 ∧ a3 < a4 ∧
      a4 < 17 ∧ maskOf M = mk5 a0 a1 a2 a3 a4 ∧
      ∀ x ∈ [a0, a1, a2, a3, a4], (maskOf M).testBit x = true := by
  set N := M.image (fun v : Fin 24 => v.val - 7) with hNdef
  have hN : N.card = 5 := by
    rw [hNdef, Finset.card_image_of_injOn, hc]
    intro v hv w hw hvw
    have := hM v hv; have := hM w hw
    exact Fin.ext (by simp only at hvw; omega)
  have hlt : ∀ i ∈ N, i < 17 := by
    intro i hi
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hi
    have := w.isLt; omega
  have hlen : (N.sort).length = 5 := by rw [Finset.length_sort, hN]
  have hpw := (Finset.sortedLT_sort N).pairwise
  have ht : (N.sort).toFinset = N := by rw [Finset.sort_toFinset]
  have hmask : maskOf M = ((N.sort).map (fun i => 2 ^ i)).sum := by
    rw [← List.sum_toFinset _ hpw.nodup, ht]
    rfl
  have hmem : ∀ i ∈ N.sort, i < 17 := fun i hi => hlt i ((Finset.mem_sort _).mp hi)
  have hbit : ∀ i ∈ N.sort, (maskOf M).testBit i = true :=
    fun i hi => (testBit_maskOf M i).mpr ((Finset.mem_sort _).mp hi)
  generalize N.sort = l at hlen hpw hmask hmem hbit
  rcases l with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, l⟩⟩⟩⟩⟩⟩ <;>
    simp only [List.length_cons, List.length_nil] at hlen <;> try omega
  refine ⟨a0, a1, a2, a3, a4, ?_, ?_, ?_, ?_, hmem a4 (by simp), ?_, ?_⟩
  · exact List.rel_of_pairwise_cons hpw (by simp)
  · exact List.rel_of_pairwise_cons hpw.of_cons (by simp)
  · exact List.rel_of_pairwise_cons hpw.of_cons.of_cons (by simp)
  · exact List.rel_of_pairwise_cons hpw.of_cons.of_cons.of_cons (by simp)
  · rw [hmask]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, mk5]
    ring
  · exact hbit

/-- Some affine automorphism maps `M` to a representative. -/
theorem orbit_pick {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M) :
    ∃ k, ∃ hk : k < 136, ∃ j, j < 20 ∧
      ∀ x, x < 17 → (maskOf M).testBit (aff k x) = (repsL.getD j 0).testBit x := by
  obtain ⟨a0, a1, a2, a3, a4, h1, h2, h3, h4, h5, hm, hbits⟩ := mask_tuple H.hM H.hc
  have hP : ∀ x y z, (maskOf M).testBit x = true → (maskOf M).testBit y = true →
      (maskOf M).testBit z = true → pal x y = true → pal x z = true → pal y z = true → False := by
    intro x y z hx hy hz pxy pxz pyz
    have lx := bit_lt x hx; have ly := bit_lt y hy; have lz := bit_lt z hz
    let X : Fin 24 := ⟨7 + x, by omega⟩
    let Y : Fin 24 := ⟨7 + y, by omega⟩
    let Z : Fin 24 := ⟨7 + z, by omega⟩
    have mX : X ∈ M := (mem_iff_bit H.hM X (by simp [X])).mpr (by simpa [X] using hx)
    have mY : Y ∈ M := (mem_iff_bit H.hM Y (by simp [Y])).mpr (by simpa [Y] using hy)
    have mZ : Z ∈ M := (mem_iff_bit H.hM Z (by simp [Z])).mpr (by simpa [Z] using hz)
    have aXY : G.Adj X Y := (H.hb X Y (by simp [X]) (by simp [Y])).mpr (by simpa [X, Y] using pxy)
    have aXZ : G.Adj X Z := (H.hb X Z (by simp [X]) (by simp [Z])).mpr (by simpa [X, Z] using pxz)
    have aYZ : G.Adj Y Z := (H.hb Y Z (by simp [Y]) (by simp [Z])).mpr (by simpa [Y, Z] using pyz)
    apply H.tri {X, Y, Z} _ (SimpleGraph.is3Clique_triple_iff.mpr ⟨aXY, aXZ, aYZ⟩)
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact Or.inr mX
    · exact Or.inr mY
    · exact Or.inr mZ
  have ho := tuple_case (fun x => (maskOf M).testBit x = true) hP a0 a1 a2 a3 a4
    h1 h2 h3 h4 h5 (hbits a0 (by simp)) (hbits a1 (by simp)) (hbits a2 (by simp)) (hbits a3 (by simp)) (hbits a4 (by simp))
  rw [← hm] at ho
  · unfold orbChk at ho
    split at ho
    · rename_i e _
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, beq_iff_eq] at ho
      exact ⟨_, ho.1.1, e.2.2, ho.1.2, ho.2⟩
    · cases ho

/-- After the orbit step `M` is exactly the representative `r`. -/
theorem orbit_step {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M) :
    ∃ j, j < 20 ∧ ∃ G' M', Hyp G' M' ∧
      ∀ v : Fin 24, v ∈ M' ↔ 7 ≤ v.val ∧ (repsL.getD j 0).testBit (v.val - 7) = true := by
  obtain ⟨k, hk, j, hj, hfix⟩ := orbit_pick H
  refine ⟨j, hj, _, _, transport_alpha H k hk, ?_⟩
  intro v
  rw [Finset.mem_map_equiv, Equiv.symm_symm]
  by_cases hv : 7 ≤ v.val
  · have h7 : 7 ≤ (alpha k hk v).val := by rw [alpha_val, fwd_hi k _ hv]; omega
    rw [mem_iff_bit H.hM _ h7, alpha_val, fwd_hi k _ hv, Nat.add_sub_cancel_left,
      hfix (v.val - 7) (by omega)]
    simp [hv]
  · have hlo : alpha k hk v = v := Fin.ext (by rw [alpha_val, fwd_lo k _ (by omega)])
    rw [hlo]
    constructor
    · intro h; exact absurd (H.hM _ h) hv
    · intro h; exact absurd h.1 hv

end P17Glue

namespace P17Glue

open Finset SimpleGraph OMA.R45

theorem finish (m : Nat)
    (htm : ∀ v, v < 24 → (Tm m).testBit v = true → v < 5 ∨ (7 ≤ v ∧ m.testBit (v - 7) = true))
    (hrm : ∀ v, v < 24 → (Rm m).testBit v = true → 5 ≤ v ∧ ¬ (7 ≤ v ∧ m.testBit (v - 7) = true))
    {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M)
    (hrep : ∀ v : Fin 24, v ∈ M ↔ 7 ≤ v.val ∧ m.testBit (v.val - 7) = true)
    (hs : LexOK G 1 2 ∧ LexOK G 2 3 ∧ LexOK G 3 4 ∧ LexOK G 5 6)
    (d3 d4r d4k d5 dg : List Nat) (hd : descOK m d3 d4r d4k d5 dg = true) {steps fuel fm : Nat}
    {chunks : List Nat}
    (cert : checkRef 12 12 4095 255 steps fuel (fullMask fm d3 d4r d4k d5 dg) (inputs4 d3 d4r d4k d5 dg) chunks
      = true) : False := by
  have memL : ∀ v : Fin 24, (Tm m).testBit v.val = true → v.val < 5 ∨ v ∈ M := by
    intro v hv
    rcases htm v.val v.isLt hv with h | h
    · exact Or.inl h
    · exact Or.inr ((hrep v).mpr h)
  apply core m d3 d4r d4k d5 dg G H.hK H.hI H.h0 (hblock_of H.hb) _ _ _ hs hd cert
  · intro S hS
    exact H.tri S (fun v hv => memL v (hS v hv))
  · intro S hS
    apply H.ind S
    intro v hv
    obtain ⟨h1, h2⟩ := hrm v.val v.isLt (hS v hv)
    exact ⟨h1, fun hM => h2 ((hrep v).mp hM)⟩
  · intro v hv S hS hvS hS7
    exact H.deg v (memL v hv) S (fun w hw => memL w (hS w hw)) hvS hS7

def d_0x5b_fmask : Nat := 0x440046000000000000000000000000000000000000000000000000000000000088008c00000000000000000000000000000000000000000000000000000000000008880104fffffdfffbfffd7fdf75fffffffffffbeff
def d_0x5b_d3 : List Nat := [0x7,0xb,0x13,0xd,0x15,0x19,0x182,0x882,0x184,0x884,0x504,0x2804,0x188,0x888,0x508,0xc08,0x2808,0x510,0xc10,0x2810]
def d_0x5b_d4r : List Nat := []
def d_0x5b_d4k : List Nat := [0x400282,0x18082,0x808082,0x110082,0x500082,0xc00082,0x40602,0x22202,0x60202,0x5402,0x44402,0x804402,0x880402,0x203002,0xe002,0x406002,0x222002,0x602002,0x444002,0x2a0002,0x400284,0x18084,0x808084,0x110084,0x500084,0xc00084,0x20304,0x201104,0x30104,0x220104,0xa00104,0x402204,0x5404,0x804404,0x880404,0x88804,0x203004,0x15004,0xe004,0x222004,0x602004,0x54004,0x444004,0x70004,0x2a0004,0x20308,0x201108,0x30108,0x220108,0xa00108,0x22208,0x180808,0x7008,0xe008,0x406008,0x2a008,0x602008,0x54008,0xe0008,0x700008,0x20310,0x30110,0x220110,0xa00110,0x40610,0x22210,0x402210,0x5410,0x804410,0x880410,0x203010,0x406010,0x2a010,0x222010,0x602010,0x80c010,0xa8010,0x70010,0x150010,0x700010]
def d_0x5b_d5 : List Nat := [0x21e,0x81e,0x90e,0x840e,0x80080e,0x916,0x80216,0x200216,0x800816,0x4906,0x40906,0x400906,0x108106,0x410806,0x420806,0x820806,0x409006,0x841006,0x91a,0x8021a,0x10021a,0x20021a,0x2081a,0x42040a,0x81080a,0x42080a,0x82080a,0x40900a,0x42100a,0x84100a,0x90200a,0x4912,0x40912,0x400912,0x208212,0x210812,0x420812,0x92012,0x49c,0x80021c,0x248c,0x2048c,0x20048c,0x4108c,0x8108c,0x80120c,0x21020c,0x90020c,0x41040c,0x12040c,0x42040c,0x42080c,0x82080c,0x42100c,0x90200c,0x21094,0x24094,0x204214,0x208214,0x210214,0x900214,0x208414,0x420814,0x820814,0x2498,0x20498,0x200498,0x21098,0x24098,0x208218,0x210218,0x204818,0x420818]
def d_0x5b_dg : List Nat := [0x1002d1c,0x2002d1a,0x3002c96,0x3002596,0x4002c8e,0x400298e,0x400258e,0x4000d8e,0x700241f,0xd000597,0xd00058f]
def d_0x5b_chunks : List Nat := [
0x1200c10c40cc0ab0a60aa0fe1050ea0eb1150b81160e60530f00ef13408b00005d02505605205003d05f05e04704b04009709409305304d04213c10b0f40b910a1090d905300006b03006301006806e06705a05d05602509701801509301900d03907607201707a07403b03a03700809809403e03503302c01408002202101a03d03c02a06906602006a06502709909202b02301b1471171040e80ed0f013c11510813f0af0b00b11071160f312e0cc0cf1061030a70cc00002e01005e05a0320560970940930ad0b610b10800008a08b08b0000080990980940090120950930971080a10a214214200008009409701211c08e1451460a511c0000040970800950050a008911c09c11c0000050090650620080990980940a30a411711700000901209309701100e0040950050a10a214211e08909c11e00000714709909900000114709809800000e00408308508808d14714700008108209709700008008209608000007f08209409400008008109509500007f08109309300007f080092092,
0x2e01003403202105c05601d0970e70ee13b13b00005900b07d07006e06705a02f02c00405e05500302d02403201005d05602509708009509203d03506306100214703a03700809809406b06503009909303e03802e0d60d40d70de11f0c30c00c208a1110e71310f60f30a611610f0ae11600003100a06b06503006701801500803302c01409708009502202101a06306100203201003e03802e09809209401900d07607201706906602007a07403b02b02301b14703d03c02a07807302709909313913e10c0e90e811513a0f60db0a60ad0ae13f0af0b11111130a70df10e11100001305a03205705400409505e02d05905500b03102c00a0970ec0ef12d1200d60d41390ef00005900b05e05502d03102c00a0800c10c312d12d00001202e00301002f02c03502d02405705400409505900b07d07005507e06f06300206d06104914707907309207601707b07204101801506c06803c03a03700809909809403903800606e06705e05a03206b06503008011e09d08b0c00c508c11f0d60d5,
0xe70000650620080990980920630610021470ba0861010a60860000970930800950920941470980f60860f600006506207e06f06e06705a06306100201100f00e08407407100c09708009509403202e01001801500809909809206402f06b06603109301901700d1010bf0ce0ba1491230f60c60ad0ff10d1120af0c600005004902b02301b05c05701e08005e03206705a05104c06b06402f09506e06d0600bd0bb1330cd0ce1271280e11280000050090080990980800940920a30a40fb0a400000900505705405900b05e07d07005502f00402e01003502d02403403201700d01500805b05801809703302c01408006806701901303b03604804703e04303f00a04504201f01e09509809909309209402202101a11c0a30a41441420a008909c08b1410f70ef1161200c10c30c411f0d80d50dd13b12d0e911513d12e0dc0da06a1210e01220c91070f913f0b414200001900d03c03907607201707a07403b0920af0b00b110710700003d02a06c06803c06a0640260950cf0d012606a000,
0x3206e06d06006b06603109508e0e20e30d40d70c70a50ee0f70a20a70b71491140ca0ce0cd0e112b0b700005d05802709905c05601d09402b02301b1471191180a70a700000409701206e07309307e06f06106b06503005e05a03209508001100f00e08407607201706806701a0180150080990980921360a20de0fa0bf1290cd1401480c70b50ff0c700009501100e00409702e00303502d02401207d07005505d05602508007907303009909306e06705a05f05e05004904f04a01c09809204704503402b02301b1470460440290940e70c80a514014513608e0e20e30a20d70fd1311100b70b90bd0bb1281020f20a711b11000001100e01203202e01007d07005509507907303009909302f02c00409707706f01b07b07204105c05601d05f05e0470450340400800940920e70a514513608e0a20d80d70fa1100911370bc0c80fd1300b90f20fc0c800009400302f02c00409702e01003403202103502d02405d02505c05601d08002b02301b14614308e0d31370e70ee0e31311300bb,
0x3009501100f00e08407706f01b05f14709805e05a03207b07204105c05601d04008009409204704503406c0b710110f0bf0ce0fa12a1401480a80d20870b60b21180fc0f211800006306100214706200809809206b06503009909306e06705a03202e01001100f00e0840a610110f0ce0ad14806c00003402109708009401206300214706506207e06f06104906705a07c07504e09501100f00e08406e06d06003202e01006402f06b06603109303903800601901700d03a03701801500809909809206c06803c0a50ee0f70e70a20a70a61010bf0be0ce12c1490e10ad10d1120ac0af1000ff0d007500006506200809909809207e06f06104906707c07504e09501100f00e08406e06d06005e03205a05901306b0660310930a70b71010bf0be0ce12c1490e10b60b31120a700007e06f06d0610491470ab0aa0b70b70000080990980920800940970120fb1450a50fb00002e00303502d02400b07d07005503402109909708009209401201100f00e08407c07504e09305901306705e05a,
0x1000ce0d112414700008009401100e0040970121431360900a214300005705405e05900b07d07005502f02c00402e00303502d02406300214706506200809807e06f06104907400c07c07104b06d06006e06705a0120990970930800950920941380d60d40d71370e20e30bd0f60a61010bf0be12311d1250e10f10ce1400c60a20f709007400005d02502b02301b02a02801905c01d05b0560160800770760221310bb0cb13012f0f10f100001100e00409701206e06705a05d02505004902b02301b05c05601d08004704503406300214706206b06509307e06f06103802e07907303009503a03700809909809203e03d0350751360a20de1181310bd0bb1300f20ab0a610110f0bf0ae12a1000d10bd00005608009409207e06f06d0610491470fd11b0ab0aa1100ab00006200806b06503007e06105f04705e05a03207309909509304604402909407706f01b05004902314704f04a01c09809210110f0bf0b90b60fa11b0a80a910211b00006200806b06507e06106e067099093079073,
0x9f08d14708d00009f08d08d00000100700809909809509309209e09f08809a09b0f809f00000100700507d07002f02c00400305e05502d02406300214706207e06f06104907c07104b06d06009709307907308006b06503009401203201003802e01100f00e08403a03700809909809206e06705a03e03d03505d05602509514209a09b0a40860fb08e0a00740e40e51370d30d60d508f0f60a61010bf0be1320f51430a50f713511a0a20ad0ae149]
def tm_5b : ∀ v, v < 24 → (Tm 0x5b).testBit v = true → v < 5 ∨ (7 ≤ v ∧ (0x5b : Nat).testBit (v - 7) = true) := by decide
def rm_5b : ∀ v, v < 24 → (Rm 0x5b).testBit v = true → 5 ≤ v ∧ ¬ (7 ≤ v ∧ (0x5b : Nat).testBit (v - 7) = true) := by decide
def desc_5b : descOK 0x5b d_0x5b_d3 d_0x5b_d4r d_0x5b_d4k d_0x5b_d5 d_0x5b_dg = true := by decide +kernel
def cert_5b : checkRef 12 12 4095 255 54 98 (fullMask d_0x5b_fmask d_0x5b_d3 d_0x5b_d4r d_0x5b_d4k d_0x5b_d5 d_0x5b_dg) (inputs4 d_0x5b_d3 d_0x5b_d4r d_0x5b_d4k d_0x5b_d5 d_0x5b_dg) d_0x5b_chunks = true := by
  decide +kernel

def d_0x9b_fmask : Nat := 0x46000000000000000000000000000000000000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000888020cfffffffbfbf7ffdffffffebffffffffdfff
def d_0x9b_d3 : List Nat := [0x7,0xb,0x13,0xd,0x15,0x19,0x182,0x882,0x4402,0x184,0x884,0x504,0x4404,0x188,0x888,0x508,0xc08,0x4408,0x510,0xc10,0x4410]
def d_0x9b_d4r : List Nat := []
def d_0x9b_d4k : List Nat := [0x400282,0x18082,0x808082,0x110082,0x500082,0xc00082,0x40602,0x60202,0xc0402,0x880402,0x301002,0xe002,0x602002,0x54002,0xa8002,0x70002,0xa80002,0x400284,0x18084,0x808084,0x110084,0x500084,0xc00084,0xc0404,0x880404,0x15004,0x301004,0xe004,0x406004,0x2a004,0x222004,0x602004,0x54004,0x444004,0xa8004,0x70004,0x1c0004,0x380004,0xa80004,0x20308,0x201108,0x30108,0x220108,0xa00108,0x2a08,0x402208,0x3808,0xa808,0x180808,0xe008,0x406008,0x602008,0x80c008,0x54008,0xc04008,0x150008,0x1c0008,0x700008,0x20310,0x30110,0x220110,0xa00110,0x402210,0x3810,0x88810,0x180810,0xe010,0x406010,0x2a010,0x602010,0x1c010,0x54010,0x444010,0xc04010,0xa8010,0x2a0010,0x540010,0x700010]
def d_0x9b_d5 : List Nat := [0x21e,0x41e,0x80001e,0x90e,0x80080e,0x80100e,0x8116,0x100116,0x400116,0x8216,0x10216,0x100216,0x800216,0x802016,0x4906,0x40906,0x400906,0x108106,0x900206,0x810806,0x820806,0x840806,0x40041a,0x20420a,0x20840a,0x40840a,0x41040a,0x42040a,0x41080a,0x42080a,0x108112,0x408112,0x480112,0x84212,0x104212,0x210212,0x810212,0x12412,0x410412,0x420412,0x49c,0x80021c,0x1041c,0x40041c,0x920c,0x8420c,0x10420c,0x20420c,0x20820c,0x20840c,0x40840c,0x41040c,0x84080c,0x84200c,0x90200c,0x92000c,0x82114,0x48114,0x108114,0x408114,0x480114,0x81214,0x84214,0x104214,0x204214,0x208214,0x90214,0x210214,0x408414,0x410414,0x842014,0x902014,0x490014,0x2498,0x20498,0x200498,0x41098,0x81098,0x410418]
def d_0x9b_dg : List Nat := [0x2004d1a,0x3004c96,0x3004996,0x4004c8e,0x400498e,0x400458e,0x4000d8e,0x700441f,0x800481f,0xe00099d]
def d_0x9b_chunks : List Nat := [
0x9809102c02401c09d0c70f51030ae0ac11400a0e70e60a912e1070b814700006709609208107006401801901606e06a03c03903600804b04303806f04105704f04804402005304d08306b06501d09709305404c02c02407a07201c14a07b07602809809111f0fc10a0bc0bb0991020c71030ae1140e70e60fb12e1130a90b80a81070a300008107206600207006404c06709608309414a0190160080980970910180ab0a60aa08a00a11f09d08b10209911f00008107207006404c07f07404e0910bc0bb10600a00008107206a06901b07006404c07f0780510940bc0c20bb12a0a400000500a0180830930960a30a40a51470a500001600809708700500408300a01809409209608d08f14b09c11c0a10a21451450000040960830940050a008d11c09c08d00005b0580040960050a308f13f0a008900000714a09809800000114a09709700001500408608908c08e14a14a000084085096096000083085095083000082085093093000083084094094000082084092092000082083091091,
0x6702708307105d06601106a06901b06306205701805e05a0170940e80ec0e613d13c1390d90d30d80cb09d12313c00008309108106600207006404c07a07201c14a06b01d02304804401200f00406f06504109709307105d06a06901b07504308007e06209409605f05b01f0920220200130fc0bc0b70bb0ed0a81130e80e613d1140d90d80af0b614410c0d50b600001901600801805404c02c02401c14a03e03c02b04d06b06501d09709307d07603909809105704f04402302204b04303801200f00409604604101008306601106a01b07106905d05e05a0170941471021430990ed0a90a70b30fb1131090e70e80bd13d12c0d90d30d80c51230ed00007b02806c06702702401c03c02c02b02305304d03d03601d08305704f04403f03e03406f06504109709307c07603109809104a04803310711a0b80ed0ec12e0fa12d0e70c91141080b40ed00001806e06a03c09609209403903600804b04303803700606f06504109709305704f04804402005404c14a05304d01d08307b076028,
0x7f07404e09209409109307d07803b03402e02508007305905705604b03002d05b05800409604604101008306206104a1260b80b90c11271060f613a0cf0d10ca13e13f12c0f112c00014a01901600809809709101809d08b10209908b00002001302302201b0940920960d50d71440d700005d06601106a06901b05b05800409209607107001400e02202001304d09708309309102100d05f05a01e09406305c0500d90d30d813f1440f30d40d50fb1201240c012000008106600207006404c14a09707a07201c06b01d02304804401200f00406f06504108307105d06a06901b07504308007e06209209605f05b01f0940220200130a30b60ab0a60aa08a00a1080b912f0e80e613d1300d90d80be0cc1441250d50be00007f07404e05404c07b02802c02401c14a05304d01d09304f04406f06504108305705604b04a04803303903600809707c07603109809103f03e0341060ba1070a713c1120fa0e71300ca0c81031080b510800002202c02b02304804402001200f00409606f04906c,
0xb50db11011100008007305906905d07107006307f0780510830e30eb0f313b0f300009308700507901200f00409606600207004c07a01c08107206414a06b06701f09201801901600809809709106901b06e06a03c07d07803b08314814914b0a00be0ef0ee0e913d0d70c10bc0b70bb0b20ec0a80ab10d0991020c20c713a0ee00009408007305905b05800409607106307f07805107006405404c14a06a06907b07602801901600809809709102401c01805304d01d08306b06701f09202c02b02302201b02a0270120930f60d113f0f30fb13b0aa0a90c21071020b809912e10d0ec0b11190ec00006601105b05800409607006307f07805108306a01b07106905d05e05a0170940d90d30d813f0f313b0c20c51230b200006806500809808100207006404c14a09709609401806601106a05e05a01709207a07201c02302201b07106905d0780830930911040ab0a60aa08a08b0f514309912c0d90d30d812010b0b90c10b21010c100006b01f02c02407a07201c02302201b06c067027,
0xcf00001200f06601106a01b09305204e05e05a01708305b05800401401300e04f04407006e07106905d05c00c08007305903a03504504000b09607f07805109405705604b13d0e40e90eb14613313413f0e50e70f20c50ce0d114014112a0de14100001c08107206414a00809809709101806b06701f09201200f06601106a01b01901601508809305204e05e05a01708305b05800407a07902301401300e04f04407006e07106905d05c05900c03a03504504000b09607f07805109405705604b0a80ab0b810209910d0d713d0e40e90eb14c14613313413f0da0e50e70f20c50ce14014112a0de14c00001806901b06e06a03c03903600809809703803700605b05806108007305903002d02f00303402e02509201301100901200f00407d07803b03303202205605403e01e09309102709608309402c02401c09d0c20c70f51030ac0f313f0d00d113e0e00e10f41110d213d0a41290ea0dd0fd11e0b80b800009606d03107d07603909403f03403e03c02b06c068028098092144111128,
0x14611613d0c00cb0e50e71310760000960920830940910930900f40f400008107200207006404c06601106a01b05e05a01709407106905d0bc0b70bb14c0771410d90d30d80891230f30c508900006a01b05b05800409608007305906905d0710700630c20f313f0d10d90df0a407700008107206600207006404c14a0ab0a60aa00a00a00006600207006404c14a14c0770a60aa00a14c00001806901b06e06a03c08303903600809702c02401c14a05b05803803700607b07602809800c06108007305902b02901a03002d00409607709409209102f00303402e02506305c05006005a0260930cf09d0c20c70b80f50f31030a713f0ac1070ce0d00d100a0bf13e0f90e00e10b011707700001901600809709401806b01f02c02401c14a02302206c02d00406d06703009200303402e02503f03702f02a02701207d07603909809106a06901b04b04303809309605204e04704201708305704f04410214309908b1410d710d0a70b110e0cf13e10f0e00e10ad1191090e90bd1461331320e7,
0x14a07f07404e09102f00305404c02403002d00409606c06702708303402e0251040ab0a60aa08b0f41060cd0ba13e1390e107200007a01c08107206806500809809709106400214a06906601106b06701f08302f02e00301200f03002d0040960330320220b90bc1040a611f08b0f40d31380cd13d13e0ea06b00006806506600207006404c09209401803002d02f00303402506102e05b05800408007305907a07205304d01d04e02c02401c14a07b07402603e03c02b08107906a03903600809809709108309604b04303805704f0440470420170930891040ab0a60aa08a08b0f51430990f40cd13e0e00e10e213f0d10760b90621050ff0a70fe1180c60ef1031460ae0e71150a700005404c06005a02c02401c14a06306205701e09309104904202608304a0480330ba0fe1370a70cb0fd1360f006200007f07407609809409209105404c02408107906a01100906005a02605204e01709301200f00409605c05006306201401300e05704f04404504200d0831061000f80ba0ef0d2137,
0x6400214a14509a09b0ee08f0a00a70710b708a1040a60a000007006404c08309409106709309201805b05807106905d01200f00409606b0720bb00a0e106e0f510a09d11d13f0d907813d07100008007306105902d00406d06703009302e00303f03702f07408303903600809809709108107906a04b04303809209605204e04704201709405704f0440e30e213e11b0cd0ad09011d1030dc0bd1441221210d611d00008007307107006303002d00409607c05507f07805109402f00305902e06105d03303202205f05a01e0830d00d10df13e12b12a0e00e20ea0c40c313507800001803803700601901603903600809809709106e06a03c0990ac1021030c706e00008302f00306901b06e06a03c03002d03903600809809709103402506102e05b05800408007305906c06702709601301100907d07803b09405605403e08b0f41430cd0c20c713e1030e10e213f0d10d31111420d20a41290dd0e10000690660110710700630d30df0a40d3000068065008098097081072066002070064,
0x9f08e0a50a00a500008e0a50a500009f08e08e00000100700809809709409209109e09f08c09a09b0f709f000001007005068065008098097091066]
def tm_9b : ∀ v, v < 24 → (Tm 0x9b).testBit v = true → v < 5 ∨ (7 ≤ v ∧ (0x9b : Nat).testBit (v - 7) = true) := by decide
def rm_9b : ∀ v, v < 24 → (Rm 0x9b).testBit v = true → 5 ≤ v ∧ ¬ (7 ≤ v ∧ (0x9b : Nat).testBit (v - 7) = true) := by decide
def desc_9b : descOK 0x9b d_0x9b_d3 d_0x9b_d4r d_0x9b_d4k d_0x9b_d5 d_0x9b_dg = true := by decide +kernel
def cert_9b : checkRef 12 12 4095 255 60 96 (fullMask d_0x9b_fmask d_0x9b_d3 d_0x9b_d4r d_0x9b_d4k d_0x9b_d5 d_0x9b_dg) (inputs4 d_0x9b_d3 d_0x9b_d4r d_0x9b_d4k d_0x9b_d5 d_0x9b_dg) d_0x9b_chunks = true := by
  decide +kernel

def d_0x41b_fmask : Nat := 0x1116000000000000000000000000000000000000000000000000000000000000000c00000000000000000000000000000000000000000000000000000800000088881024feffff3ffef7effffffffeffddfffdffffb
def d_0x41b_d3 : List Nat := [0x7,0xb,0x13,0xd,0x15,0x19,0x182,0x882,0x184,0x884,0x504,0x20104,0x188,0x888,0x508,0x20108,0xc08,0x510,0x20110,0xc10]
def d_0x41b_d4r : List Nat := []
def d_0x41b_d4k : List Nat := [0x400282,0x18082,0x808082,0x110082,0x500082,0xc00082,0x40602,0x22202,0x60202,0x5402,0x44402,0xc0402,0x7002,0x203002,0x301002,0xe002,0x2a002,0x222002,0xa8002,0x70002,0xe0002,0x2a0002,0x400284,0x18084,0x808084,0x110084,0x500084,0xc00084,0x201104,0xa00104,0x40604,0x2a04,0x22204,0x5404,0x44404,0xc0404,0x3804,0xa804,0x88804,0x180804,0x203004,0xe004,0x406004,0x2a004,0x222004,0x602004,0x444004,0xa8004,0x70004,0x1c0004,0x540004,0x201108,0xa00108,0x2a08,0x22208,0x60208,0x5408,0x44408,0x804408,0xc0408,0x3808,0xa808,0x88808,0x180808,0x406008,0x2a008,0x222008,0x602008,0x54008,0xc04008,0x38008,0xa8008,0x70008,0x150008,0x2a0008,0x540008,0x700008,0x22210,0x60210,0x5410,0x44410,0x3810,0x101810,0x180810,0x406010,0x2a010,0x222010,0x80c010,0x38010,0xa8010,0x70010,0xe0010,0x2a0010,0x540010]
def d_0x41b_d5 : List Nat := [0x11e,0x21e,0x80001e,0x90e,0x820e,0x840e,0x80200e,0x916,0x2116,0x8116,0x80116,0x100116,0x8216,0x80216,0x8416,0x9016,0x4906,0x40906,0x400906,0x82106,0x108106,0x480106,0x9206,0x108206,0x90206,0x208406,0x408406,0x810806,0x49006,0x409006,0x821006,0x91a,0x211a,0x811a,0x841a,0x901a,0x490a,0x4090a,0x40090a,0x4210a,0x8210a,0x10210a,0x920a,0x1240a,0x40840a,0x81080a,0x4900a,0x40900a,0x82100a,0x84100a,0x4912,0x400912,0x82112,0x104112,0x48112,0x108112,0x9212,0x208212,0x90212,0x12412,0x208412,0x812012,0x49c,0x109c,0x8009c,0x821c,0x841c,0x901c,0x248c,0x2048c,0x8208c,0x920c,0x8420c,0x10420c,0x20420c,0x10820c,0x20820c,0x9020c,0x90020c,0x10840c,0x20840c,0x40840c,0x90200c,0x2494,0x200494,0x42114,0x82114,0x102114,0x84114,0x104114,0x48114,0x108114,0x408114,0x9214,0x81214,0x108214,0x208214,0x12414,0x102414,0x2498,0x20498,0x200498,0x81098,0x42098,0x82098,0x240098,0x102118,0x48118,0x108118,0x9218,0x208218,0x90218,0x108418]
def d_0x41b_dg : List Nat := [0x1020d1c,0x2020d1a,0x2020c9a,0x3020c96,0x3020996,0x3020596,0x3000d96,0x402098e,0x402058e,0x702041f,0xa02009f,0x11000c8f]
def d_0x41b_chunks : List Nat := [
0x4204804603104304000c07f01801500709809709301901700d0a50a911a10f1190cc0fe0ae1611350f416100009709806400206d06204a17d01e09205204c01d09309101f05504e04204804603103e09607f09417416f0a50a912c10811a10f0e30cc0fe14314300003002104804603105004b04403f01009709205504e0420b50b712c12b0e412c00006606300709802301b17d04804602702501209304403f01009709203202903103002105504e04203b03405204b01c09606d06b0541360b60a60b50b712e12312b0eb0fa0e416e16f10216f00009406a06504604201f06e06805d05901e09106004805e05b03004403f01009709210811d0e30d211c0ba0b612b0b600008e08f08f00000402b02d02a00309409f0a008b09b09c14814800007f09300402b02d02a00309617c08d09f0a016716700000617d09809800000117d09709700002a00308208508a08c17d17d00008008109609600007f08109507f00007e08109309300007f08009409400007e08009209200007e07f091091,
0x709707607201707807302609809203102903b03401c09603502c03c03204904803d04704002409312812a0b00ab1270df1300eb16e0f30ff10013d07200004804603202903103002104403e03703400709809709203903300f09604904103600503d03502c0470400240930fe0fd0fa16b0e012816a0b00ab0f313d17900009200903d03502c01200309401f01100801401300e01801500709809709303a03601901700d03903300f09602001d00c07f03103002114117a1790a417b08f0da0dc0901470ca0c40c914313612a1350f50f416a1600fa17a00003a03601702202101a0390340100970920af0b412a12a00006606300c01700d03603500501801500709801c09303903401009709201a01901406a06703b03802009105204c01d07f06d06b05416113611916010f0f40ab13513912a0b110212011f1620d713600004804603103002103903304403e00f06d06b05405504e04205004b0100960fe0fa16a16b1020e416d11900006400206d06204a17d05204c02001d09105504e,
0x1120dd0ae12715700004604202101f01304403e00f0940cb0ca14914900002902307706f01b17d09102104603104403f01001105b03006005e04103605f05603309603703400709809709203c03204904803d03502c0470400240930a60a70ed1740b50b717208e12312b0f20fb0ef0e016c1280ff1000ad13d0ef00005e05b02c0110310300210e70db0e608e14408e00004804603103002104403f0100970930fe0fa13717200005e05b02c04804602903103002101200f00301301100807f09409109303500503703400709809709204904103603d03c0320470400240960c20e70db0e608e1440fe0fd0fa1560c41040ab1280e00ed1720ed00005d05805e05b03001200f00302101f01301100801d09607f0941710fb1560ca0c414414400004904103a03601801500709802202101a01901700d09609304403f01009709205e05b03004804603105905600307f05a00b07c07005707907402f0911790720e00de1270b40ae12312b0fb0b71570c10c21210c2000037041036005018015,
0x9709609207f09409109308d10310300000402b09609300904804603202901200f00307f01f00801401300e05e02c01103103002100c05d05801d09406406200217d06e06805b06702001801500709809709206a06501e09101901700d14808d10309b09c17617a0a11781220a41670ef16d0fe0fd0fa1560ca0c40c916b0e70db0e610714a14f0a50dd0d212012711d0ae0db00004403e01004103603703400703903300f09603509709809209103002c01104904803d03c03204704002409316b1230e012816a0f311a1740ac0b90b813d16b00004904103603500505304a02317d04007f09305204c01d09105504e0421790b00ab0a811011a0cc11a00004603101e07f09104403e05504e04204904803d05201c09305004b01003903300f09606204a17d06d06b05406606300709809709208e1240ec14911115716b0f810013a16d16a0a90f012916d00005e05b03001401300e05905600305a05700b00a09609402007f09309101901700d0180150070980970920fb0f61570c1142,
0x1900d03d03502c01801500709809709103a03601702202101a03903401007f12d0861040ae0f31130c70ce15815800017d03500506606303703406406200206b06904904103604702404504001609401801500709809709103c03a02801901700d03b0380200920a50ab1151140bb0d30c815014b1130e90ae13113100017d03500506606303703406400206204a06b06903a04904103600c05204c01801500709809709104403f01007f05b05a01401901700d05d05801d09406a06702009206e06d0611171070a50ab1151140bb0bf0d30c814a14e1131590cd0ae14f1320f110700001d09409209117d09710708610700005204b01c05504206204a17d04303e00a09606606304f04e00e05004d01207f05e05b03006906801a05d05901e09401801500709809709106e06d06101901700d06a0670200921751541521170e40a91691150f71650d10cf1531130f10ae13211700006d06205304a02306a06502702501207f06e06805e05b03005d05901e0940bf0be1541640e80d1153154,
0x210270250120930a60b513e13e00002902307706f01b03a01901700d03703400709809102001d00c09403603500517d0971070a60a707115c1400c70c611414a0ab08614000001803a01702101a03703400709809709107807502709304904103607707602204503f01507f1130af0b41141400c80fc15b14000005204d01e05504204303e00a04f04e00e05001006d04a17d05e05b03002c01106606300709809705d05801d07d06f06206906801a07c07005705104b01509609207f0940910930770760221751541520e41690f710e15a0a90d10c511514f0c00cf0d915c1050fc15c00002902307706f01b0780730260980910bc0bd11e07100002902307706f01b09409102702501207f0310300211070bc0bd1321751640d010700017d03500506606303703405504e04206400206d06204a03a03607b07105104c01609401801500709809709107d07606901901700d06a0670200921580a50ab1311151140e40bb0bf0c715114c1130ea0ae13213200002001d00c17d096092094093,
0x1502202101a07b05006d04a06606300709809707d06f06406200217d07509409209105d05801d09305b05a0140f20fb0f61680d90d80611690e30e41701260da0ae1130ce1550bf1150aa0a510913c0b20aa00005504e04204904803d05204b03b03401c09703603500502000c05d05801d09306105a04f0f810013a1390ab13b13c0b306100009809109202104601f01200f01105e05b03001401300e05600305d05901e05700b04303e00a09605504e04204904805204b03b03401c09706105a04f03d03502c02001d00c0931741250e20e31660f20fb0f616813f0d81690f810013a1390b30ad13b13f00004804603202903103001200f09601100802101f01401300e09809209109302d00308317d0970fe0fd0fa1660da0e20e114017417e13e08808608708700006406200203d03517d03002c01106606306a06501e09203703400709801009707f09309106e05b06906801a03a03601705c0580160940a50ad0880ac11512f11410b0d20e80e50c714d08800002902301b17d031030,
0x1e09609406400217d03500506606303703400707d06f06204904103607807302609803f09707f09309103d03c03204804603102e02d02a0840da0e20e114506014a0a50ab1151140c00c811e10d0d50b717f07300002001d00c09417d01801500709809709101901700d08614a0c60891130ae14a00006005e04803d04d01e05204b05905600309603b03401c07f05504e04204a02307c07005704904103500504704002409401801500709809709105405303c03a03601901700d07a0740380920f810110017315e16815d0e40be0d90c80c70c31501130ee0af0ae13406000002902307706f01b00f00309601100801f01401300e09404804603103002102702501204403d03c03205504e04203b03405201c09305004b01007f04904103617d06d06204a06c06303f09709110c0bc0bd13f0aa1660da0e20e11321750d40d01641590ff0f813913a15a0b00a90bf11811800002c05e03000e05905600307c07005700b04303e00a04601f05504e04200c02009601301100801901700d018,
0x3001103b01c07f03703400709809709103c03203d03502c0470400240930a310a0a40871180a60a70710d917417e0b50b70f810d1370c80f215d1140ff0ad13d06f00004e04204803d05204b03b03401c07f06d05304a02305505404903603500506606300709809704704002409106406200217d0f810015e15d0bf0be0d60c311511b0a50f800001200f02c01105e05b03001401300e05905600307c07005a05700b01f04303e00a09604e04203d05203b03405302305505404906a01c07f06606300709806906801a06400206d06204a05104b01509317d09704704002409101901700d04804603107907402f0920731660f20fb0f61680d90d805d0e31690f810015e15d0bf0be0d615f1150f90a50a913808611b0ae0b71330d900001e02009609401801503a02202101a01901700d03703400709807907402f09204904103603500504804603105d05801d07f04403f01009709105b05a0141451460c61130af0b40ae1141330c80c30b71631160cd05d00001100802101f01401300e,
0x9e08c09f08c00009e08c08c00000100600709809709409209109d09e08a09909a10609e00000100602b09409209600400900709809707f0930910db09909a10309f0a017706f1670a20a410a09f00002b00902902307706f01b17d09202d00308302104804603104403f010049041036]
def tm_41b : ∀ v, v < 24 → (Tm 0x41b).testBit v = true → v < 5 ∨ (7 ≤ v ∧ (0x41b : Nat).testBit (v - 7) = true) := by decide
def rm_41b : ∀ v, v < 24 → (Rm 0x41b).testBit v = true → 5 ≤ v ∧ ¬ (7 ≤ v ∧ (0x41b : Nat).testBit (v - 7) = true) := by decide
def desc_41b : descOK 0x41b d_0x41b_d3 d_0x41b_d4r d_0x41b_d4k d_0x41b_d5 d_0x41b_dg = true := by decide +kernel
def cert_41b : checkRef 12 12 4095 255 66 100 (fullMask d_0x41b_fmask d_0x41b_d3 d_0x41b_d4r d_0x41b_d4k d_0x41b_d5 d_0x41b_dg) (inputs4 d_0x41b_d3 d_0x41b_d4r d_0x41b_d4k d_0x41b_d5 d_0x41b_dg) d_0x41b_chunks = true := by
  decide +kernel

def d_0xcb_fmask : Nat := 0x400000000000000040046000000000000000000000000000000000000000000000000000000000400044400000000000000000000000000000000000000080000000000000008080808880104fffffffffffffffffffefffffffffffffff
def d_0xcb_d3 : List Nat := [0x7,0xb,0x13,0xd,0x15,0x19,0x182,0x4402,0x6002,0x184,0x4404,0x6004,0x188,0x508,0x4408,0x6008,0x190,0x510,0x4410,0x6010]
def d_0xcb_d4r : List Nat := []
def d_0xcb_d4k : List Nat := [0xa82,0x400282,0x8882,0x100882,0x18082,0x808082,0x110082,0x500082,0xc00082,0x40602,0x22202,0x60202,0x1c02,0x80c02,0xc0402,0x880402,0x3802,0x203002,0x15002,0x301002,0x2a002,0x222002,0x602002,0x54002,0x38002,0xa8002,0x70002,0xe0002,0x2a0002,0x1c0002,0x380002,0xa80002,0xa84,0x400284,0x8884,0x100884,0x18084,0x808084,0x110084,0x500084,0xc00084,0x60204,0x1c04,0x80c04,0xc0404,0x880404,0x3804,0x15004,0x301004,0x2a004,0x222004,0x602004,0x54004,0x444004,0xa8004,0x70004,0xe0004,0x2a0004,0x1c0004,0x380004,0xa80004,0x400288,0x8888,0x100888,0x18088,0x808088,0x110088,0x500088,0xc00088,0x20308,0x11108,0x201108,0x30108,0x220108,0xa00108,0x2a08,0x402208,0x880408,0x3808,0x101808,0xa808,0x88808,0x180808,0x301008,0x2a008,0x602008,0x1c008,0x80c008,0x54008,0x444008,0xc04008,0xa8008,0x888008,0x150008,0x1c0008,0x540008,0x380008,0x700008,0xe00008,0x808090,0xc00090,0x20310,0x11110,0x201110,0x30110,0x220110,0xa00110,0xe10,0x40610,0x2a10,0x22210,0x402210,0x440210,0x1c10,0x80c10,0xc0410,0x880410,0x3810,0xa810,0x88810,0x180810,0x203010,0x111010,0x2a010,0x222010,0x602010,0x1c010,0x80c010,0x54010,0xc04010,0xa8010,0x70010,0x150010,0x540010,0x700010,0xe00010]
def d_0xcb_d5 : List Nat := [0x11e,0x21e,0x41e,0x101e,0x801e,0x2001e,0x40001e,0x80001e,0x90e,0x410e,0x8010e,0x10010e,0x40010e,0x820e,0x80020e,0x240e,0x2040e,0x10040e,0x40040e,0x1080e,0x80080e,0x80100e,0x10200e,0x80200e,0x81000e,0x12000e,0x42000e,0x82000e,0x90000e,0x916,0x4116,0x8116,0x80116,0x100116,0x400116,0x8216,0x10216,0x800216,0x810016,0x840016,0x4906,0x40906,0x400906,0x42106,0x82106,0x102106,0x84106,0x104106,0x48106,0x108106,0x408106,0x480106,0x104206,0x108206,0x90206,0x810206,0x900206,0x12406,0x410406,0x810806,0x812006,0x842006,0x902006,0x841a,0x40041a,0x481a,0x20801a,0x40801a,0x42001a,0x490a,0x4090a,0x40090a,0x4210a,0x8410a,0x10410a,0x10810a,0x40810a,0x10820a,0x20820a,0x81020a,0x90020a,0x1240a,0x10240a,0x20840a,0x40840a,0x21040a,0x41040a,0x42040a,0x2480a,0x41080a,0x81080a,0x42080a,0x82080a,0x24080a,0x84080a,0x40900a,0x42100a,0x82100a,0x48100a,0x81200a,0x84200a,0x90200a,0x12400a,0x92000a,0x4912,0x40912,0x400912,0x84112,0x104112,0x48112,0x108112,0x408112,0x480112,0x9212,0x801212,0x204212,0x208212,0x90212,0x210212,0x12412,0x408412,0x210412,0x120412,0x420412,0x24812,0x204812,0x210812,0x810812,0x820812,0x812012,0x842012,0x248012,0x40011c,0x421c,0x821c,0x841c,0x1041c,0x80081c,0x901c,0x80101c,0x20801c,0x42001c,0x40090c,0x8410c,0x10410c,0x10810c,0x40810c,0x920c,0x80120c,0x20420c,0x10820c,0x20820c,0x81020c,0x90020c,0x1240c,0x10240c,0x20840c,0x40840c,0x21040c,0x41040c,0x12040c,0x42040c,0x2480c,0x81080c,0x82080c,0x40900c,0x42100c,0x82100c,0x48100c,0x81200c,0x84200c,0x90200c,0x92000c,0x4914,0x40914,0x400914,0x84114,0x104114,0x48114,0x108114,0x408114,0x480114,0x9214,0x801214,0x204214,0x108214,0x208214,0x90214,0x210214,0x900214,0x12414,0x108414,0x208414,0x210414,0x820814,0x2498,0x20498,0x200498,0x21098,0x81098,0x24098,0x84098,0x204098,0x240098,0x408118,0x9218,0x81218,0x408418,0x409018]
def d_0xcb_dg : List Nat := [0x100651c,0x200651a,0x3006496,0x400648e,0x400618e,0x400458e,0x400258e,0x700641d,0xd00059b,0xd000597,0xd00058f]
def d_0xcb_chunks : List Nat := [
0xce0ce00004104c04d0cd0cd0000370400410cc0cc00003604a04c0cb0cb00002d0360370ca0ca00002c03e0400c90c900006106f0770c80c80000340610650c70c70000230340360c60c60000530600680c50c500001b02a02c0c40c40000150600610c30c300000f0140150c20c200004507b0840c10c100003b04504d0c00c000000a0450460bf0bf00000a00e00f0be0be00003003a0410bd0bd0000120300340bc0bc00000603a03b0bb0bb0000690780870ba0ba00004e0690760b90b900002504e0570b80b800001d0780800b70b700001d02502d0b60b600000704e0520b50b500000701d0210b40b400000206906b0b30b30000020070090b20b200001c0b10b10000190b00b00000050af0050000010ae0ae00001c0ad0ad0000190ac0ac0000050ab0ab0000010aa0aa00001c0a90a90000190a80a80000010a70a700001c0a60a60000190a50a50000010a40a400008a08b0a30a300008908b0a208900008908a0a10a100008808b0a00a000008808a09f09f00008808909e09e,
0xc02602a0f80f800000302f0300f70f70000690780870f60f600004e0690760f504e00002504e0570f40f400001d0780800f30f300001d02502d0f20f200000704e0520f100700000701d0210f00f000000206906b0ef0020000670840860ee0ee00005a0670680ed0ed00004d05905a0ec0ec00004c0650670eb0eb00004104c04d0ea0ea0000370400410e90e900003604a04c0e80e800003e0700740e70e700002c03e0400e60e600006106f0770e50e50000340610650e40e40000230340360e30e30000530600680e20e200001b02a02c0e101b00000f0140150e00e000004507b0840df0df00003b04504d0de0de00000a0450460dd0dd00000a00e00f0dc0dc00003003a0410db0db0000690780870da0da00004e0690760d90d900002504e0570d80d800001d0780800d70d700001d02502d0d60d600000704e0520d50d500000701d0210d40d400000206906b0d30d30000020070090d20d20000670840860d10d100005a0670680d00d000004d05905a0cf0cf00004c065067,
0xe00f12300e00003a06b07412212200001206b06f12112100001203003412012000000901201411f11f00000603a03b11e11e00000600900a11d11d00005c07908611c11c00002f05c06511b02f00002602f03711a02600000c05c06011911900000c02602a11811800000302f03011711700006907808711611600001d07808011501d00007708608711411400006807607711311300005a06706811211200005907407611111100004d05905a11011000004005705910f10f00004a08008410e10e00003604a04c10d10d00007007f08710c10c00003e07007410b10b00002c03e04010a10a00002407f08010910900002402c02d10810800006106f07710710700002303403610610600005306006810510500004605205a10410400002104604a10310300001402102310210200000f05205310110100000f01401510010000004507b0840ff0ff00001206b06f0fe0fe0000090120140fd0fd00005c0790860fc0fc00002f05c0650fb0fb00002602f0370fa0fa00000c05c0600f90f9,
0x14900009e09f0a107a14814800009e09f0a101f14714700009e09f0a106a14614600009e09f0a104f14514500009e09f0a104314414400009e09f0a101714314300009e09f0a100814214200009e09f0a00a10890a314114100009e09f0a00a10890a314014000009e09f0a00a10890a313f13f00009e09f0a00a10890a313e13e00009e09f0a00a10890a313d13d00009e09f0a00a10890a313c13c00009e09f0a00a10890a313b13b00009e09f0a00a10890a313a13a00007708608713908600006807607713807600005907407613707400004005705913613600003704004113513500003604a04c13403600007007f08713307f00002c03e04013203e00002407f08013113100002402c02d13013000006106f07712f06f00003406106512e06500002303403612d12d00002a05305712c05300001506006112b01500004605205a12a04600002104604a12912900001402102312812800000f01401512700f00004507b08412604500003b04504d12504d00000a04504612400a00000a,
0x4306a07516d16d00009e01e06a07116c16c00009e01e04f05616b16b00009e01e03903f16a16a00009e01704f05516916900009e01704304916816800009e01104f05416716700009e01104304816616600009e01103903d16516500009e00806a06d16416400009e00803903c16316300009e00801701a16216200009e0a008908316116100009e0a008908116016000009e0a008907a15f15f00009e0a008902715e15e00009e0a008901f15d15d00009e0a008906a15c15c00009e0a008904f15b15b00009e0a008904315a15a00009e0a008901e15915900009e0a008901715815800009e0a008900815715700009e09f0a108515615600009e09f0a108215515500009e09f0a107315415400009e09f0a105815315300009e09f0a108115215200009e09f0a107e15115100009e09f0a105415015000009e09f0a107d14f14f00009e09f0a107c14e14e00009e09f0a102914d14d00009e09f0a106c14c14c00009e09f0a105114b14b00009e09f0a103114a14a00009e09f0a1013149,
0x19219200009f03106c07319119100009f02806c07219019000009f02805e06418f18f00009f02006c07118e18e00009f02005e06318d18d00009f01305105418c18c00009f01302802b18b18b00009f05007a08518a18a00009f02707a08118918900009f01f05d06318818800009f01f05005618718700009f01e06a07118618600009f01e04f05618518500009f01704f05518418400009f01704304918318300009f01103903d18218200009f00806a06d18118100009f00803903c18018000009f00801701a17f17f00009f0a00a307317e17e00009f0a00a307117d17d00009f0a00a306317c17c00009f0a00a301a17b17b00009f0a00a306c17a17a00009f0a00a302017917900009e05407e08517817800009e03d07e08317717700009e02b07e08117617600009e02907c08117517500009e02806c07217417400009e01302802b17317300009e05007a08517217200009e02707a08117117100009e02704404b17017000009e01f05005616f16f00009e01805005516e16e00009e,
0xa001a0320351b61b60000a003106c0731b51b50000a00310510581b41b40000a002805e0641b31b30000a002006c0711b21b20000a001302802b1b11b10000a002705d0641b01b00000a002704404b1af1af0000a001f05d0631ae1ae0000a001805d0621ad1ad0000a000d07a07d1ac1ac0000a000d01f0221ab1ab0000a004306a0751aa1aa0000a001e06a0711a91a90000a001e04f0561a81a80000a001e03903f1a71a70000a001704f0551a61a60000a00170430491a51a50000a000806a06d1a41a40000a000803903c1a31a30000a000801701a1a21a200009f0580820851a11a100009f0350550581a01a000009f05407e08519f19f00009f03d07e08319e19e00009f02b07e08119d19d00009f04706e07519c19c00009f03307d08219b19b00009f03306e07319a19a00009f02206e07119919900009f03c07c08319819800009f03c05f06619719700009f03207c08219619600009f03206d07319519500009f02907c08119419400009f02906d07219319300009f01a032035,
0x731db1db0000a10310510581da1da0000a102806c0721d90720000a102805e0641d81d80000a102006c0711d71d70000a102005e0631d61d60000a10130510541d51d50000a101302802b1d41d40000a105007a0851d31d30000a102707a0811d21d20000a101f05d0631d11d10000a101f0500561d01d00000a101805d0621cf1cf0000a100d07a07d1ce1ce0000a100d01f0221cd1cd0000a101e06a0711cc1cc0000a101e04f0561cb1cb0000a101704f0551ca1ca0000a10170430491c91c90000a100806a06d1c81c80000a10890a30731c71c70000a10890a30631c61c60000a10890a307d1c51c50000a10890a30221c41c40000a10890a307c1c31c30000a10890a30281c21c20000a10890a30201c11c10000a10890a301f1c01c00000a10890a30181bf1bf0000a10890a306a1be1be0000a003f0630661bd1bd0000a003d07e0831bc1bc0000a002b07e0811bb1bb0000a003207c0821ba1ba0000a002907c0811b91b90000a002905f0641b81b80000a001a05f0621b71b7000,
0xa300405b05e1ff05e0000a300402e0311fe1fe0000a30040100131fd1fd00008903207c0821fc1fc00008902805e0641fb1fb00008902005e0631fa1fa0000890200510561f905600008901302802b1f81f800008905007a0851f707a00008902705d0641f605d00008902704404b1f504b00008901f05d0631f41f400008901f0500561f31f300008901805d0621f201800008900d07a07d1f107d00008900d01f0221f01f000008904306a0751ef1ef00008901e06a0711ee1ee00008901e04f0561ed04f00008901e03903f1ec03900008901704f0551eb1eb0000890170430491ea1ea00008900806a06d1e91e900008900803903c1e803c00008900801701a1e701a0000a10580820851e60580000a105407e0851e507e0000a103d07e0831e403d0000a102b07e0811e31e30000a104706e0751e21e20000a103307d0821e11e10000a103306e0731e00730000a102206e0711df1df0000a103207c0821de1de0000a102907c0811dd1dd0000a101a0320351dc1dc0000a103106c,
0x450aa0ab1ef0df1d710910e2031be0000160a40a70da0d71160f610c1140950a313a0b00450ab2031ef10e0df0ee1d611400000511c09a05e0ab0950000a70a411614015c0f611400511c09a05e0ab01d00011601d11600008e0a40a400001608e08e0000160a70a70000950160990160000a708e0d70da0a40b70ba16c01e0000950160160000a70d70da1ee2100002100a30b10a30000ae01d0990aa0f30f601e01d00008d01001101321508d00008d01001101321421400008d01001101321321300008c0040100162120160000a00890a32110a30000a00890a32102100000a00890a320f20f0000a00890a320e20e00009f0a10a320d20d00009e0a108920c09e00009e09f0a020b20b0000a302206e07120a20a0000a302006c0712092090000a300d0440472082080000a300d01f02220701f0000a301e06a07120601e0000a303805b06620505b0000a301605b0622040620000a30160420492032030000a301602e0352022020000a300b0420472012010000a300b02e033200033,
0xa90e501807200008e0a70a40b40b516b1c600001608e0a70a40d901a1570e70b503c15b0741d80000160a708e0a41160a30b004513a0aa10920f0fc0ab1be1c60d60d41140ad1d808617c01a1570a80a90b507208d10a0a605b1a607417c0000a70a408e12113a0ab0b000e12817c1640b40b218e1ab0be17c0000a701608e0a40ba0b30b908f1710b61a81ab17c0740c40c81a71a520b0c017c00001608e0a70a41160a30b004513a0fc20f0aa1091c60d40d60ab1be01d1ef1e90ba0b30b911f00e12808f20a1721710f80ed0b61d81ab0a80c41581d80000a701608e0a41160a30b020f13a0fc0aa06206f06501d1e92020b311f0f708f13b11400010910e2031090000a40a713a0ab1d70a81ea0dd0de01a1281ee0390860741c61eb0ed1c60000160a40a71160d70da1be07f0861140130a313a0450ab0fc06210910c1d70a80df1ea1be0000160a70da0d70aa0f30f61cc1140000160a70da0d71141be0130aa0f31cc1be00011609a0950fc0130000160a71140da0d71160a31be0b0,
0xaa10920f0fc0ab1be17c0d30d90861970150650df11f12820a0f814d18d0a91580a50a618b0b60c417d1ab0b317c0000a70160a408e13a0f80aa0a30b00ad1002020f71c013b0d60d40b20b314d1a90b614d00001608e0a70a40a30b020f1970650d90d313a0aa1d618d0ad2020f70c00b40b50b21881671720c80d11aa0df0000a408e1a21a40a60ba0b91780c00000a40a701613a0ab0a90e51ea01a0d40dd1d61d60000a40a70160d90d30a30b020f13a0ab0aa0620ad18d0a90e50721ea11d01a0d40dd1d61970000a70160a408e13a0ab0b008d0a61581a50a81970d61d40f820a1a20b40c20bf18d1990c818d00000e12820a20a0000a70a40b008d0a61580a813a0ab1c61a211f00e1281f020a01b0f81d41970000160a40a70d90a30b020f13a0aa0450861210620ad07208d0a61580e71971c61a212804f0390740860000a70160a408e0d90a30b013a0aa0620ad0ab20f12107208d0a61580a81d51a50d60d41d41d810a0f800e05b2010741041a60d00b50cf1971970000160d3,
0x1309a0950ab0f90fb1fe11702607f20e07212d20913e0b60b41790d41c10dc1c414f00f1b80c30c51781c40000160a70a417514e0d60fd1c108d0a80a61621790000160a70a408e0da0d30d911617913e1990a50d60d40be16217514e0a80e70b80fd1c215603d10f13e00001608e0720da0d30d91161480b201f1c000f0d60d41750b80b61781990a60c31b720900013107f20907f00008e0b219419510f0bd1981980000160a708e0a40da0d30d91160aa0961861d30b40071810130000160a408e0a71be01d0130aa0f30f61870d30d90961161860b60b70b41810071d00d60d41751be00008e0ba0b30b91721160000a40160a708e0aa1461cc0ba0b30b90d60d408f1c80961710070b61871870000a40a701608e1be1160a313a0b00450aa0ab0fc20f10917c10c06220d06f0150650fe18811401d0d50d20ba0b30b917201d00001608e0a70a40a30b00d30d917d1d60c00b40b50b21881671720c80d11aa1880000a30b020f11f12801f14d17d0000160a70a408e1160a30b004513a,
0xf0151a41a21210a60721511b80000161e30da0d30d91160ae0021c414f09a0951b81c400001608e0d90d30da0b50b21721e30000160ab0050ae0aa1980f71fe0261170f90021c411c0da0d30d91161be1e314e1950d417920e1311f41b80e52141b800001608e0d40d90d30da0b112d0721b81780b81761790ca0bd0581770e917900001608e0a70a40b80d30d41b81f40da0d911615d1b00cb0c516619c0eb0dd1121da1790000bc0c615d1b80000161fe0da0d30d91160fd1031fd20d0b112d1080721e308d0d60a61f30461b70c30c719a1e300000f04620104600001608e0a70a40021c411c0050ae0da0d30d91161be1d31480b214f09a09509b0ab0f90fb1ce0ca1021fd20d0b11080721e308d01b0a609e1620dc19800001608e0a70a40b20da0d30d911614e1951980d40ca0b816b0ca0000a40aa0f018114f0000160ae0d90d30da1be0021d304e11309500200001611c0050ae0d90da1be0020fe09a0950ab0f71131fd1fe07e0b111707200200008e01611c0050ae0d90da1be,
0x1130a61a20b20c21ad19a0c707e00008e0160a70a41980b717813a0fb0f90fc0da0d30d91160aa0990a30b020f0ab12012d1591a90d60d41d800e00a2011120580e81ea15a04b0a80d10c113514b1bd0cf1ea0000160a70a417813a0f90fc0da0d30d91160aa0990a30b020f1411e304517907214e1b815112d19800e20101f1120fd07e1980000a70a401613a0aa0990a30b01571a20d40a61c008d0fd1980000a70a413a0fb0f90fc0aa0990a30b020f2020330ad00f1511a20a61510000a70a413a0fb0f90aa0990a30b020f0150650331780000a70a40160da0d30d91161e317913a0aa0990a30fc1410450b014e07210711307e14e0000a70a413a0aa0990a30b020f11d1211a41790000160a70a413a0fb1e30da0d30d91161950aa0990a30b014e0a60bc0c71ad14e0000160a408e0a713a0aa0990a30b00721e30da14e0d40fb0d30d91161950f920f0ab17808d0b80ad17620320211212d1790581350e903914e0000160a70a413a0aa0990a30b020f1e30da0d30d9116102103201,
0x1580a606500010e10319410e00008e0160a70a40da0d30d91161a90150b70b613a03d0f811e0aa0990a30b00ab14d20d1c00f717e10c19d1520a601b15817e00008e0160b40b70b60d60d41750150000a70a411e13a0aa0990a30b020f01500e00a12820103d06503310d0f701f03d0000160a70a413a0aa0990a301500a00e20111e07e0d90d30da0b020f0ab0620720ad08d0a61580a80e71d511005b03d1be10910c07a20a07403d0000a70160a411e07e0da0d30d911613a0aa0990a30b020f0151a41a206f0a606207208d0ad01500008e0160a70a411e0da0d30d911613a0aa0990a30b020f0b40b50b21c61e313b0d40f71d801a1a90a90e712d16703c0330a604d0151ad1a50d10150000a40160a70da0d30d911613a0aa0990a30b011d11e1791c60d403c01a0e711e0000a40160a70da0d30d911613a0aa0990a30b020f0f90fb1ea03300f07e11e1791c60d403c01a0e707e0000160a70a408e13a0aa0990a30b020f0f90fb1ea03300f2020ad1780fc0da0d30d911607207e08d,
0xa70910900910000a70a40ad0a91d813a0aa0990a30b020f12106f1bf0620180f70fe0f90e407311e00001608e0a70a40d50d41d813a0aa0990a30b020f0ab16708d0b90ad15c16c06f0620fb10719114c0cb0dd16d0650000a70160a413a0aa0990a30b020f0da0d30d911607e11e0651d81a41a206f0a606207208d0ad1d80000a408e0160a713a0aa0990a30b020f1d812d06503d0f811e0d90d30ab0b21c613b0d60d40f701a2020a80a90ad1d41d80000160a40a706511e0da0d30d91161d81c61f30531571a40dc0e007409e0390e71d80000a70160a40650da0d30d911613a0aa0990a30b00d40151d81a91d80000160a70a408e06511e07e0da0d30d911613a0aa0991c61f01591f31a40530b60b70861b90530000a70a401613a03d0f811e07e0d30aa0990a30b020f0ab00e1280650620720ad08d0a61580a81d40d601b1f006500001608e0a70a413a0aa0990a30b020f12800a00e03d0f811e0da0d30d911606f0651a91aa0b60b70b40cb0151f017e10e1092031520ad01b19d,
0x1e912113b0f701a0a90a806f0b40ab0a50a61731490c90c40ad0fe16506220214c0ec0fc0f912d0ba1661ae19b0ce14c00008e0160a70a415313a1eb0b208f0aa0990a30b020f1d81571e912113b0f701a0a906f0b51ad1a607403c0ec05b0fc0f91110450ad08d0c20c819b16d0d104500001608e0a70a413a0aa0990a30b01eb15701a0a920f1d81e906f1210b21ad1530b51a607403c0ec11105b0fc08f13b0f70ab20d1a00fd1121c32030450450000a70a40c70ce1661110000a70a40161530d813a0aa0990a30b01eb15701a0a90a820f1d81e906f0ab06205b0ad10a1d405b00008e0160a70a413a1eb0b208f0aa0990a30b020f1d81571e912113b0f701a0a90a806f0b50ab1c615b1670d70740a61161721ad0c70d116d0e81531db11311105b1530000160d40d51c615700001608e0a70a41d813a0aa0990a30b020f0ab1571a20d40d50d20a50a60650a90e01eb0910b315c16c17906f07411e0b60181a320d18b0e40bd0fa10a15414a05b1130dd18c16d0cf1eb0000a408e016,
0x1ee00008e0a70a401613a0aa0990a30b01580a81e900a1a520f12811f1d80d701e2101590b40cb1f404f0740390e61ac0b31640d203c14c1960460fd1021c02100000a70a40a90a81e913a0aa0990a30b020f0ab1d41d50f81040460460000160a70a413a0aa0990a30b020f1e912821006f0d700a1d80ab0fc1090621d710c14c0000a70a41e913a0aa0990a30b020f1961a110110404601a0000160a70a413a0aa0990a30b020f1e91280d72101f404f0740390e606f0a90a80ab0fb0fa0621d40ad03c00001608e0a70a41f413a0aa0990a31e900a0b01a520f1280d71590cb0b421006f01e1580a900e11f08f13b1ad0f70d01670c31ac1be19619b1a11011ac0000a701608e0a413a0aa0990a30b020f1e91280d71590b421006f00e11f1d80d51640b308f1f01f40e21f400008e0160a70a41d813a0aa0990a30b020f1eb0b40b50b21571e901a12106f0a915314c1ad1a60450740d703c16c0ec0c816620b0bf1e900001608e0a70a41530d813a1eb0b208f0aa0990a30b020f1d8157,
0x990a30b020f1e912800e11f1d81591ab0d60d70c41741710ba1740000a708e0a413a0aa0990a30b020f1e912800a00e11f1a51ef0b40b20bf1ab20b0c200a00008e0a70a401621013a0aa0990a30b015820f1e912800e11f1d801a1091ef04f0f70fa13b0b31640d40d21f01d201b1ef0000a701608e0a408f13b13b00001608e0a40a701a21013a0aa0990a31e900a0b01a520f1281d80cb0cd1591a70d60d41751641630b80b31a808f0741161ef0ec1ef00008e0a70a401601a21013a0aa0990a30b01580a81e900a20f11f1d80ab1be0fc10915f0b315c16406f0d40621d710c1090000a701608e0a408f15f15f00008e0a70a401613a0aa0990a30b020f1e91281d80b70ba1591640d401a0000a701608e0a421013a0aa0990a30b020f1e912804f0d60d40151750b81a801a04f00008e0160a70a421015513a0aa0990a30b015820f1e91281d81ee1a604f0b90d516404f00008e0a70a401613a0aa0990a30b020f1e91281d81ee19611f07401a0390b90e60db1640d50460fd1021c0,
0x1101441ce18b1900ad1071cf1ce0000a70ac0ff1cf1ca1ce1051ce0000160a40a713c0dd16d0da1730d50a81b30aa09614411018f0ac0ff1cf1ca1ce10518f00018f18b19010718f0000a70160aa0960d50d40f40f21d011000008e0a40b80cf0d01b30aa1100ac0ad18b18210a10a00013a0050ae1b309a0ab1fe0fb0fa18f1b300008e0a70a40050ae08d1670ad0b81660cf0d01100aa0ab1b31fe0fb0fa18f16600013a00502f0261b31b30000a70a41c91ca11010418011000000513a0ae0160a713c0ab09a09609713c0000160a70a408e0d50dc0e009e16701b0b817317300013a00500500013a0ae0ae0000a40a713a0aa09909313a0000160a40a708e0a30b020f1d81e911f00e12800a0a50a60930b20b31640d40d20651f00e009300008e0160a70a400a0a60a513a0aa0990a30b020f1e912800e11f1d808f0901740b60b70b40911640b91720d71f41f01670930930000a408e0160a70940930930000a408e0a701608f1751720d81720000a70a401608e08f00a0a509013a0aa,
0xad1fd1211b212812d1fc1dc00013a0ae09a0ab20d1070fe09b1cf1bf0e50b12141cf0000ae13a00509a0ab13c0a817a18e1210ad1021061dc1dc0000e30e81661b300013a0050ae09a0ab1fd08d0b106f1210e501812100008e0a40160a70b30b21731640d90da13c0aa0961420980f00071d31d00f601518e09800008e0160a70a413c0a80b30b20d40d50dd1730a61691680b80cf0d01b30aa0961101430ac19004e10b1d01800f017300001608e0a70a413c0dd0d50d40a80b30b21731661ce16b0b61b40aa11014504e0071931730000ae13a0160a70a400509a0ab07305e07d02f0da16d0cb1b51b40761b400008e0ae13a0050a70a409a0ab0b70b613c0a80fc0f90fb1fe02f1170261b10b10180720e416d0730cb1131a107300008e0a70a40160ae13a0050b213c0a80d50dd1661730b30b810a16d0da0e518f0c51ce09a0ab07d0f90fb13d1fe1181191171b10720b11ce00000513a0ae09a0ab09505e11902f07d1fe09b0f707d0000160a70a413c0dd16d0da1730d50a80aa096,
0x13a0ae09a0b70b60d31730bb0fb0f70fa09509b03e0b11bf0ad10c19d1bf00008e0050ae0b70b620e1bb1bc03e03e0000160a40a708e13a0050ae09a0ab0b30b21640d416c0b70b60d31730bb1401951fe0fb09505e06f20e1bb1bc03e06f00001608e13a0050ae0a70a409a0ab0b30b21640d416c0b70b60d31730a502f05e0f90fb0180dc0dd1df1681e20cb10319519500013a0a700502611702f09e1db0e41fa01812d1311bb01800008e0160a70a40b30b20d20d31640d30000a70a401608e13a0050ae0b30b213c0a81731621640a60da09809a0ab1dc17a1cf0bd0b60b71901c40fa1411fe0fc02f05e17300001608e0ae13a0050a70a413c0a80b30b21731641620a60981dc17a1cf09a0ab20d0d916b18e0b81061fe19102f1170260bd1b11630b10de0721660bd00001613a0a70a408e0050ae09a0ab0d90da13c0a80ad1fd12117a00210c1410b716b1b20b812d18b1fe0fa17a0000a40a708e01613a0ae00509809a0ab0b30b21731640d90da13c0a81620a60151b31dc0021cf,
0xae13a09a0ab0ea0bc0b30b21640d416c0b70d50d31db09b1921021001c01d01cd1040dc1d710709505e11902f2081ba1290950000160a40a708e0050ae13a09a0ea0bc1db09b0ad0ab0b30b21640d416c0b70d31730a509c1920fb09505e1ba02f19200008e0ad0d31730a50b20f70fd1921db00001608e13a0ae0a70a40b30b21640d416c0d31730bb0a519d0a80a908d1650ad17f09a0ab17b0f70fe0fd1921db0cb0ea16d0ea0000a40a708e00513a0ae0b30b216419d0a908d0ad17f09a0ab2140b10d31730a509b12d10217b09c17b00001608e0050ae13a0a70a40b30b216419d0a908d0ad17f09a0ab0d416c0b60b70d31730bb1650e61762140a81d71c110712d1280951d11ba0ee0cb16d12d00008e0160a70a40d50d40d31730a50b20aa09617f0f00071d017f00001608e0a70a40b30b21640d416c0b70b60d31730a519e0aa1101431460ad10c19d19d0000160a40a708e13a0050ae0b30b21640d416c0b70d31730bb09a0ab06f1bf1fe02f05e0fc10720d19e10b19e00008e,
0x12813020e0bc0000160ae13a0050a70a408e0dd1630d419409a0ab1100da0d31730bb0e00e507d0fc0f90fb1e11fe02f1170260721fb1310e914116a0b71310000160ae0a70a413a16319409a1100da0d31730a50a80dc0dd07d1680fc0c11c41410dd00008e0a70a41100d31730bb0a50b21621630e716300008e0160a70a41100d90da0d30b30aa09614f1941cb1d30150f618619400008e0a40aa0b30b204e00718119400008e0a70160d30aa0961100d90da0b30b20f314f1d304e14f00001608e0a40a70d30b30b21640d40d516c0b60b71f00aa1101460f604e1941cb0f01100000a408e0160ae0a713a0050b30b21640d40d309a0ab0951fd20d19b12800f09d11f1f00f70dc0e01fe1c109e02610801b1c21f000000513a0ae09a0ab09b09c09d09d0000160a40a708e13a0050ae09a0ab0951fd0b10ea0bc0b30b21640d416c0b70d31730a51b602f05e1b70fc0f90fb0c319b19b00001600513a0ae09a09b0ab1fd0d50d412800f1f009d0dc0e01011d509d0000160a40a708e005,
0xaa0960d10b40f20f018a04e1461c80ba0b90d518916b0b618900007d01608e08f0a40a718a1451d30b801e18918a0000a70a408e01607d0d50d81421dd0b501e18a18a00008f07d01608e0a70a40d10aa0960da1cc14704e0b70b41cb18a0d50b91640b40000a70aa0da0f30f61cc0d10000160a708f0da0d91c61160d10aa0961811cb1d30f30da0000a40aa04e00718118100001613a0050ae08f07d08e0d909a0ab09b0f71fe02f05e0fc1410b70d116f0b80d100007d0ae13a09b13b09b00008e13a08f07d0b702f11702615d1b00360d11af0d100001613a0da1c414114100007d0a408e0160a708f08f0000ae0160a700513a0d31100da19409a1630d40dd0bc0bb09e0e00e507d1fa0fc0f911c1191c507d0000ae0050160a70a408e13a0dd1100d91630d40bc05619409a0da0d31730bb0e716a0b60b71c41411610fc13607d16001b0bb0000160a70a408e13a0050ae0dd1630d419409a0ab1100da0d31730bb0b213109e0e716516a0bc0b60b71c41410fc05e07d02f01b1ba160,
0xd60000050ae13a01608e07d08f18909a0ab09b0f71fe02f1170261c60d815e05d0b60ed15d04b0360b60000ae13a08f01608e07d0a70a400518909a0ab09b0f71fe02611702f0da1c616b16f0b61b016c1640910921da1500d01af16d0360eb1fa1c60000050ae13a0a40a708f07d1c60da16c1640910a516f16b0b718909a0ab09b0f71fe02f05e0fc1691a116e0fe0c60a915015000007d0050ae13a08e18909a0ab09b0f71fe02611702f16f0b61b016b0b705e0fc0b90c816919f0fe16c0000a70a408f07d08e0da16c16f0b916f00008e0a70a40da0b70ba16c0b70000050ae13a0a70a408e18909a0ab09b0f71fe02f05e11319c16b1690b716b0000050ae13a08e07d09a0ab09b0f71fe02f05e1121130f90261170b90b81b00c50d019c19c0000050ae13a0a70a408e07d18909a0ab09b0f71fe02f05e0f902611716b0b61b01690c80c60c319a1690000050ae13a08f07d0a701608e0a416b0b618909a0ab09b0f71fe0da1670a91690180a509016900008f01607d0a70a408e0da,
0xa40150ae13a0ba0f709a1850960f30f21d20ba0000aa09b0f70f70000b608e0900a50050ae0150a40160a70d708f07d1840d91de0e30e816d0ba0ec1420bf1680a81ad1fe0aa1850960f31480ba0000a50050ae0d40a70150a41841620a81ad1fe0aa1421850f014200013a07d0a50050d602f1170261ad1f80b11ad0000d40a70a409016416d0bf16d00013a0050ae0d608f0d71841de09a1fe02f11702605e05d0fc0f90e21e11de0000150a40d40d70aa1850f30f01de1de0000a50a40ab0ac18418400001608e13a08f07d0d40d70ba0d90c815f1a111713f1110ec17114819f1de0fd0ec00007d0d608f0d40d713a0ae17111713f0cc1be1611fc12211f1c72130f60fe09a09b1710000a50a70a40ce1111680a91110000900a50a500008f07d0a701608e0a413c09009000013a0b60ae0d715f1170e30e821408d1110b10ad1a12020f30f61871a100007d0d40d70b613b15f1be1a119f0fd1de0e30e811115f0000b60d70150150000b60160d40d40000b60160d70d70000b60160d6,
0xf313a0a41160aa0151860aa0000d613a0f613a0000d613a0f30f30000960d608f0d90d71d30d600013a0d60d60000aa0a701613a08f0960960000aa0ae13a09a13a0000aa0f70aa00008f07d0a70a40050ae0d90b60a50ac16e0a80a90ab1451840aa1da1fe1d50e81ad0ad1111a00aa00007d08f0a50a40a70d913a0050ae1160ac16e0a91670a80d609a0ab1fe02f1ad05e0c30c70f911319a0ab0000160a70151160a408f0d70d60aa04e0f40961861d20f30d600008e1160b50ac19c1810ac0000a70d409008e08f07d0d60b60d70d90a50a40b80b51750c11700e81620a80581da0ff0ab0ac1830ac0000d908f0d711611600001608e0d40a70a40d90ed0ba0b90b51640d900001613a0050ae0d608f0d91c80aa0ab0f71fe02f11702605e05d0f91131120ed0e21e20ed00013a0ae0a70d409a04e0071c81c80000d60d708f0a7016]
def tm_cb : ∀ v, v < 24 → (Tm 0xcb).testBit v = true → v < 5 ∨ (7 ≤ v ∧ (0xcb : Nat).testBit (v - 7) = true) := by decide
def rm_cb : ∀ v, v < 24 → (Rm 0xcb).testBit v = true → 5 ≤ v ∧ ¬ (7 ≤ v ∧ (0xcb : Nat).testBit (v - 7) = true) := by decide
def desc_cb : descOK 0xcb d_0xcb_d3 d_0xcb_d4r d_0xcb_d4k d_0xcb_d5 d_0xcb_dg = true := by decide +kernel
def cert_cb : checkRef 12 12 4095 255 620 50 (fullMask d_0xcb_fmask d_0xcb_d3 d_0xcb_d4r d_0xcb_d4k d_0xcb_d5 d_0xcb_dg) (inputs4 d_0xcb_d3 d_0xcb_d4r d_0xcb_d4k d_0xcb_d5 d_0xcb_dg) d_0xcb_chunks = true := by
  decide +kernel

def d_0x14b_fmask : Nat := 0x100001000056000000000000000000000000000000000000000000000000000000080008008c00000000000000000000000000000000000000000000000000000000080088880120fffffffffffffffffffffffffffffffffff
def d_0x14b_d3 : List Nat := [0x7,0xb,0x13,0xd,0x15,0x19,0x182,0x8082,0x184,0x8084,0x504,0xa004,0x188,0x8088,0x508,0xa008,0x510,0xa010]
def d_0x14b_d4r : List Nat := []
def d_0x14b_d4k : List Nat := [0xa82,0x400282,0x100882,0x110082,0x500082,0xc00082,0x40602,0x22202,0x1c02,0x80c02,0x5402,0x44402,0x804402,0xc0402,0x880402,0x3802,0x7002,0x203002,0x301002,0x406002,0x222002,0x602002,0x54002,0x444002,0x70002,0xe0002,0x2a0002,0x1c0002,0x380002,0xa80002,0x400284,0x100884,0x110084,0x500084,0xc00084,0x20304,0x11104,0x201104,0x30104,0x220104,0xa00104,0x40604,0x2a04,0x22204,0x402204,0x440204,0x1c04,0x80c04,0x5404,0x44404,0x804404,0xc0404,0x3804,0x101804,0x88804,0x7004,0x15004,0x301004,0x406004,0x222004,0x602004,0x1c004,0x80c004,0x54004,0x444004,0xc04004,0xa8004,0x888004,0x70004,0xe0004,0x1c0004,0x540004,0x380004,0x700004,0x20308,0x11108,0x201108,0x30108,0x220108,0xa00108,0xe08,0x40608,0x22208,0x402208,0x440208,0x1c08,0x80c08,0x5408,0x44408,0x804408,0xc0408,0x880408,0x3808,0x88808,0x180808,0x7008,0x203008,0x111008,0x301008,0x406008,0x222008,0x602008,0x1c008,0x80c008,0x54008,0x444008,0xa8008,0x888008,0x70008,0xe0008,0x540008,0x380008,0x700008,0xe00008,0x20310,0x201110,0x220110,0xa00110,0xe10,0x40610,0x22210,0x402210,0x1c10,0x80c10,0x5410,0x44410,0x804410,0xc0410,0x880410,0x101810,0x180810,0x7010,0x203010,0x15010,0x111010,0x301010,0xe010,0x406010,0x222010,0x602010,0x1c010,0x80c010,0x54010,0x444010,0xc04010,0x38010,0xa8010,0x70010,0x150010,0xe0010,0x2a0010,0x540010,0x380010,0x700010,0xe00010]
def d_0x14b_d5 : List Nat := [0x9e,0x11e,0x21e,0x81e,0x101e,0x801e,0x1001e,0x10001e,0x80001e,0x810e,0x120e,0x420e,0x820e,0x1080e,0x4080e,0x40080e,0x40800e,0x916,0x2116,0x4116,0x8116,0x40116,0x80116,0x100116,0x8216,0x800216,0x200816,0x800816,0x801016,0x208016,0x4906,0x400906,0x84106,0x48106,0x108106,0x408106,0x9206,0x81206,0x204206,0x108206,0x208206,0x210206,0x108406,0x208406,0x408406,0x410406,0x120406,0x420406,0x204806,0x410806,0x420806,0x820806,0x240806,0x49006,0x409006,0x421006,0x821006,0x481006,0x124006,0x920006,0x91a,0x411a,0x811a,0x4011a,0x8011a,0x10011a,0x40011a,0x121a,0x421a,0x821a,0x1021a,0x8021a,0x20021a,0x80021a,0x1081a,0x80081a,0x20801a,0x490a,0x4090a,0x40090a,0x4210a,0x10210a,0x8410a,0x10410a,0x4810a,0x10810a,0x40810a,0x48010a,0x920a,0x8120a,0x80120a,0x8420a,0x10420a,0x20420a,0x20820a,0x9020a,0x21020a,0x90020a,0x20840a,0x40840a,0x41040a,0x42040a,0x20480a,0x42080a,0x82080a,0x4900a,0x40900a,0x82100a,0x84100a,0x90200a,0x24800a,0x4912,0x40912,0x400912,0x42112,0x82112,0x102112,0x84112,0x104112,0x48112,0x108112,0x408112,0x480112,0x9212,0x81212,0x801212,0x84212,0x204212,0x208212,0x90212,0x900212,0x810812,0x820812,0x409012,0x841012,0x481012,0x812012,0x248012,0x490012,0x109c,0x409c,0x2009c,0x4009c,0x8009c,0x20009c,0x1021c,0x8021c,0x80021c,0x1081c,0x248c,0x2048c,0x20048c,0x4108c,0x8208c,0x2408c,0x20408c,0x24008c,0x80120c,0x10420c,0x10820c,0x90020c,0x10840c,0x20840c,0x40840c,0x41040c,0x42040c,0x40900c,0x21094,0x41094,0x81094,0x42094,0x82094,0x24094,0x84094,0x204094,0x240094,0x400914,0x42114,0x82114,0x102114,0x84114,0x104114,0x9214,0x81214,0x801214,0x84214,0x104214,0x204214,0x108214,0x810214,0x900214,0x210814,0x810814,0x840814,0x821014,0x841014,0x812014,0x842014,0x902014,0x920014,0x2498,0x20498,0x200498,0x21098,0x41098,0x81098,0x42098,0x82098,0x24098,0x84098,0x204098,0x240098,0x4918,0x40918,0x42118,0x84118,0x104118,0x480118,0x9218,0x81218,0x801218,0x104218,0x208218,0x90218,0x210218,0x810218,0x900218,0x210818,0x840818,0x821018,0x841018,0x812018]
def d_0x14b_dg : List Nat := [0x100a51c,0x200a51a,0x200a49a,0x300a496,0x300a196,0x3008596,0x3002596,0x400a48e,0x400a18e,0x400858e,0x400258e,0xa00a09d,0xa00a09b,0xa00a08f,0xd00059d,0xd00059b,0xd000597,0xd00058f]
def d_0x14b_chunks : List Nat := [
0x850870ce0ce00005b0680690cd0cd00004e05a05b0cc0cc00004d0660680cb0cb00004204d04e0ca0ca0000370410420c90c900003f0710750c80c800002c03f0410c70c70000620700780c60c60000340620660c50c500001c0700710c40c40000540610690c30c30000150610620c20c200001501b01c0c10c100000f0140150c00c000004607c0850bf0bf00003b04604e0be0be00001907c0800bd0bd00001903b03f0bc0bc00000e01901b0bb0bb00000a0460470ba0ba00000a00e00f0b90b90000120300340b80b800000603a03b0b70b700006a0790880b60b600004f06a0770b50b500002504f0580b40b400000704f0530b30b300000206a06c0b20b20000020070090b10b10000230b00b00000050af0050000230ae0ae0000050ad0ad00001d0ac0ac0000010ab0ab0000230aa0aa0000050a90a900001d0a80a80000010a70a700001d0a60a60000010a50a500008b08c0a40a400008a08c0a308a00008a08b0a20a200008908c0a10a100008908b0a00a000008908a09f09f,
0xf90f900005a0750770f80f800004e05a05b0f70f700004204d04e0f60f60000370410420f50f500004b0810850f40f400003604b04d0f30f30000710800880f20f200003f0710750f10f100002c03f0410f00f00000240800810ef0ef00002402c02d0ee0ee0000620700780ed0ed0000340620660ec0ec00001c0700710eb0eb0000540610690ea0ea00001b02a02c0e90e900001501b01c0e80e800002104704b0e70e700000f0530540e60e600000f0140150e50e500003b04604e0e40e400001907c0800e30e300001903b03f0e20e200000e01901b0e10e100000a0460470e00e000000a00e00f0df0df00003a06c0750de0de00001206c0700dd0dd0000120300340dc0dc0000090120140db0db00000603a03b0da0da00005d07a0870d90d900002f05d0660d80d800002602f0370d70d700000c05d0610d60d600000c02602a0d50d500000302f0300d40d400006a0790880d307900004f06a0770d204f00002504f0580d102500000704f0530d000700000206a06c0cf0cf000068,
0x302f03012312300007808708812212200006907707812112100005b06806912012000005a07507711f11f00004204d04e11e11e00003704104211d11d00004b08108511c11c00003604b04d11b11b00003f07107511a11a00002c03f04111911900002408008111811800002402c02d11711700006207007811611600003406206611511500001c07007111411400005406106911311300002a05405811211200001506106211111100001501b01c11011000004705305b10f10f00002104704b10e02100000f01401510d01400004607c08510c10c00003b04604e10b10b00001907c08010a10a00001903b03f10910900000e01901b10810800000a04604710710700000a00e00f10610600003a06c07510510500001206c07010410400001203003410310300000603a03b10210200000600900a10110100005d07a08710010000002f05d0660ff0ff00002602f0370fe02600000c05d0610fd0fd00000c02602a0fc0fc00000302f0300fb0fb0000690770780fa0fa00005b068069,
0xa00a10a208a0a414d14d00009f0a00a10a208a0a414c14c00007808708814b08700006907707814a07700005b06806914914900005a07507714807500004d06606814706600004204d04e14604e00004105805a14514500003704104214414400003604b04d14303600002d03603714202d00007108008814108000003f07107514014000002c03f04113f02c00002408008113e13e00002402c02d13d13d00006207007813c07000003406206613b13b00001c07007113a01c00001c02302413902300005406106913805400002a05405813702a00001b02a02c13613600001506106213501500001501b01c13413400004705305b13304700000f05305413200f00004607c08513104600003b04604e13003b00001907c08012f01900001903b03f12e12e00000e01901b12d00e00000a04604712c00a00000a00e00f12b12b00001206c07012a12a00001203003412912900000603a03b12812800000600900a12700900005d07a08712612600002f05d06612502f00000c05d061124124,
0x17017000009f01e06b07216f16f00009f01e05005716e16e00009f01e03904016d16d00009f01704404a16c16c00009f00806b06e16b16b00009f00801701a16a16a00009f0a108a06416916900009f0a108a07e16816800009f0a108a07d16716700009f0a108a06016616600009f0a108a07b16516500009f0a108a01f16416400009f0a108a05016316300009f0a108a04416216200009f0a108a03916116100009f0a108a01e16016000009f0a108a01715f15f00009f0a108a01115e15e00009f0a108a00815d15d00009f0a00a207215c15c00009f0a00a206e15b15b00009f0a00a203c15a15a00009f0a00a202915915900009f0a00a201f15815800009f0a00a201815715700009f0a00a200d15615600009f0a00a201e15515500009f0a00a10a208a0a415415400009f0a00a10a208a0a415315300009f0a00a10a208a0a415215200009f0a00a10a208a0a415115100009f0a00a10a208a0a415015000009f0a00a10a208a0a414f14f00009f0a00a10a208a0a414e14e00009f,
0xa00a10a405e1941940000a00a10a40451931930000a00a10a40271921920000a00a10a401f1911910000a00a10a40181901900000a00a10a400d18f18f0000a00a10a406b18e18e0000a00a10a405018d18d0000a00a10a404418c18c0000a00a10a403918b18b0000a00a10a401e18a18a0000a00a10a40171891890000a00a10a400818818800009f05908308618718700009f03505605918618600009f04806f07618518500009f03307e08318418400009f03306f07418318300009f02206f07218218200009f02203d04018118100009f03c06006718018000009f03207d08317f17f00009f03206e07417e17e00009f02906e07317d17d00009f01a06006317c17c00009f03106d07417b17b00009f03105205917a17a00009f02806d07317917900009f02006d07217817800009f02005f06417717700009f02005205717617600009f02705e06517517500009f01f05e06417417400009f01f05105717317300009f01805e06317217200009f00d04504817117100009f00d01f022,
0x861b91b90000a003d07e0841b81b80000a003307e0831b71b70000a002206f0721b61b60000a002203d0401b51b50000a003207d0831b41b40000a003206e0741b31b30000a001a0600631b21b20000a003106d0741b11b10000a002806d0731b01b00000a002006d0721af1af0000a002005f0641ae1ae0000a005107b0861ad1ad0000a002705e0651ac1ac0000a002704504c1ab1ab0000a001f05e0641aa1aa0000a001805e0631a91a90000a00180510561a81a80000a001804504a1a71a70000a000d07b07e1a61a60000a000d0450481a51a50000a000d01f0221a41a40000a004406b0761a31a30000a001e06b0721a21a20000a001e0500571a11a10000a001e0390401a01a00000a001705005619f19f0000a001704404a19e19e0000a001105005519d19d0000a001103903e19c19c0000a000806b06e19b19b0000a000803903c19a19a0000a000801701a1991990000a00a10a40641981980000a00a10a407d1971970000a00a10a40291961960000a00a10a407b195195000,
0xa208a0a40271dd1dd0000a208a0a405c1dc1dc0000a208a0a40431db1db0000a208a0a40381da1da0000a208a0a402e1d91d90000a208a0a40161d81d80000a208a0a400b1d71d70000a104c0730761d61d60000a10400640671d51d50000a102b07f0821d41d40000a104806f0761d31d30000a103d07e0841d21d20000a102206f0721d11d10000a103207d0831d01d00000a102907d0821cf1cf0000a105107b0861ce1ce0000a102704504c1cd1cd0000a101f05e0641cc1cc0000a101805e0631cb1cb0000a101804504a1ca1ca0000a100d07b07e1c91c90000a100d0450481c81c80000a100d01f0221c71c70000a104406b0761c61c60000a101e06b0721c501e0000a101e0500571c41c40000a101e0390401c31c30000a10170500561c21c20000a101704404a1c11c10000a10110500551c01c00000a10110440491bf1bf0000a101103903e1be1be0000a100806b06e1bd1bd0000a100803903c1bc1bc0000a100801701a1bb1bb0000a00400640671ba1ba0000a005507f,
0x1f02220220200008a01705005620120100008a01704404a20020000008a0110500551ff1ff00008a0110440491fe1fe00008a01103903e1fd1fd00008a00806b06e1fc1fc00008a03805c0671fb1fb00008a01605c0631fa1fa00008a01604304a1f91f900008a01602e0351f81f800008a0100430491f71f700008a01003803e1f61f600008a00b0430481f51f500008a00b03803d1f41f400008a00b02e0331f31f30000a202206f0721f21f20000a203106d0741f10740000a202806d0731f00730000a202006d0721ef1ef0000a202005f0641ee1ee0000a20200520571ed0520000a205107b0861ec1ec0000a201f0510571eb1eb0000a20180510561ea1ea0000a200d07b07e1e91e90000a203805c0671e81e80000a201605c0631e71e70000a201602e0351e61e60000a20100430491e51e50000a200b03803d1e41e40000a200405c05f1e31e30000a200402e0311e21e20000a20040100131e11e10000a208a0a40291e01e00000a208a0a407b1df1df0000a208a0a40451de1de,
0x2270000a400d01f0222262260000a404406b0762250760000a40170500562240170000a401704404a22304a0000a401103903e22203e0000a400803903c2210080000a400801701a22001a0000a403805c06721f05c0000a401605c06321e0160000a401604304a21d21d0000a401602e03521c21c0000a401004304921b21b0000a401003803e21a21a0000a400b0430482192190000a400b03803d2182180000a400b02e0332172170000a400405c05f21605f0000a400402e0312152150000a400401001321421400008a05908308621305900008a05507f08621205500008a03e07f08421121100008a02b07f08221021000008a03d07e08420f20f00008a03307e08320e20e00008a03c07d08420d20d00008a02907d08220c20c00008a02906006520b20b00008a05107b08620a20a00008a02707b08220920900008a01f05105720820800008a01805e06320720700008a01805105620620600008a01804504a20520500008a00d07b07e20420400008a00d04504820320300008a00d,
0xac08f14c08f0000ac23923a0ae2390000cf0eb0ed2071550000990ac0a409a0ad10005f0ab0000ac0990990000ab0ac0940a70a808f0a50a61550ac00009910a10c21d23d00023d0a40b00a400008e01001101324508e00008e01001101324424400008e01001101324324300008e01001101324224200008d00401302024108d00008d00401302024024000008d00401302023f23f0000a108a0a423e0a40000a108a0a423d23d0000a108a0a423c23c0000a108a0a423b23b0000a00a20a423a23a0000a00a20a42392390000a00a20a42382380000a00a20a423723700009f0a208a23623600009f0a208a23523500009f0a00a12342340000a402b07f08223307f0000a403d07e08423207e0000a403307e0832310330000a403c07d08423007d0000a402906006522f0290000a405107b08622e07b0000a402707b08222d22d0000a402705e06522c05e0000a402704504c22b22b0000a401f05e06422a01f0000a40180510562290180000a400d07b07e2282280000a400d045048227,
0x14c1b90000ac0990a60a52390a410810618920d01a04a00909d1b90ae1041a01a20c804a0000990ac0a60a508f18914d0a71d820d04a17921d23923d23823a11b0b021c13b01612001707501e0b60b50c41b91b90000a50990ac14d0a90a718b1da0c70c80bc0f11791790000990ac0a60a509b23910a19518b1a21a30ae1170cc03e22d0b002a1c41a300008f0b60b21951950000a50990ac14d0a70a403b20d1da18b0a91891d80c70c80bc0f117920d0000990a60a50ac0a403b00a04614d0a90a723910b1091891d811523a0b01c30c70c80bc1790f20eb0f123620d0e71e520d0000a61781790ee1790000a62422430aa0e80eb0c40c118223a0000990ac0a60a508f23910209b1090a40460ae18a03621c11501614901711f1a20b60b20b51ce1150000a60a50ac0992391070a40ae14c1a211410401a09b09d14c0000ac08f0a50a604a0ae1a023910723d0b60b20b50c81a11c11200be0ca2340c61aa1031b71b40c014c00023910b10904a04a00008f0a60a600008f0a50a5000099,
0x1b81b80000a60ac0aa1781760ed0f81e81780000ac09908f0a523919c1070a412b1880b10b304a1b91091e91281a012123811705414507502912019d07b1c609e0ba07b0000c40c61cb07b0000a60a51a014d09e01e2420b009e0000990ac0a421800812b1e90000a60990a90a70aa1780eb0ed1fa09e0000ac09908f0a60a504a1b91a01212391090a421918c21b12b0b001519c10109e1880080b30b10ba1c41cc2340750c601e19c0000ac09908f0a50a604a1b91a012121921b0150b00a412b14d0a71db18c23811723910910a09b22b02a1c40b50cd0b30cc1cc1bb19c0b80c11b80bd1e91691660e719c0000ac0a90a70d60d80d91e41e917b0de1e90000990ac23811723910910a0a404600a03b07d21803e10710101509b1a322d05c02a12107b1210000990ac2391b910910a04a0a41141a004600a03b07d2181071011a31a000008f0990ac0a50a60ae1b91141a20b52391091a00c81c20b204a0a414c1c12190760be12b0752341bb0080c01011a41a00000990ac04a20d1b921d,
0x1771b10ad08d0a90950a80910b216f04f0790921600b00a404603b2112011521491af0920000e20eb2112110000a50a60ac08f0ad08d0a90950a80910b216f04f16e0b42340b81b11b00261b100011a11f1051ea1520000990ac0a621a05c0ae1161af1af0000990ac08f0a60a51770ad08d0a90950910b10a80a416d0e40e220000a03b1bc20000008f0a50a90900910910000990ac0a508f0a60a423914d0a70a904a1b910a1091a023812119c10711b1e91281b81d70d61782341520b10c01c71c80b02420aa1770c50ce1b71770000990ac08f0a50a617804a2391b910919c1071e91a023811b1b821714411714d0a71d70d51520b40d612110a0a919a0c70c91c21c11b40750b60ce01e1770b00aa2421520000990ac0a504a2391b910919c1071e91a023811b1b821714411714d0a71d70d51520a412812118d19a0be0c71c117800008f0b10ba0b91c818d00009908f0a60a523919c1071a01b910910a04a14d0a90a70a412b1880b307b1c41c218d0b01202422430c00c41780bc0bd,
0x23c1fd0f62420a70e00a40b30ba0b91551d80f20f11f603b1c621d0751530551200870160f20000a60ae1101141b61550000990ac08f0a60a90a71770ad0aa0eb0ed0dd1d81fa1e30960fd0ff1e20d71ff2010b30b11730f60000990ac20614905422721712002d0521dd1171ff0000990a50e00a40091281bb1bc0bc2010000ac0a60a508f1770950a816f16e0b30f61fd1ff2010eb1fd00008f0a50a60990ac1770950a816e0b316f0cf0790e00ad0a41bd12b00a0091c60be0bf0cd16d0f120515f0e40f60bb2350ed1741550b82430ae0521ee1200fd2190f600018417f0e51550000990ac0a51770950a80e00a40750771551fd2350e40e21fe15f00a0bc1bc1fd0000990ac0a51770950e00a41550eb00915f1bc0bc1550000990ac08f0a60a51770ad0a408d0a90950a81600b00910b10b216f04f16e2000cc0921621c60e00e415d0091b00750771fd1550e000008f0a50a60ac1770ad08d0a90950a80910b216f04f1600b01ff2010eb1b00000750771af1af00009908f0a50a60ac,
0x2190bb12b1bb2440000ac0a60a51fd1f91ff0ae15a0a90a70e01770ad1ec1e20ff11e1e30d60d924415c05218210f0bb1b21c10cb0cd0ce1872440000990a60aa0ee2441f70e717d17e0c50c91ba2440000ac0ae0a90a70ad0d80d41e30961001161201ef1ec0ef1ec0000a50990ac0a90a71770ad0a423724223a0e81bb12b00a1d721b0fd11b1e31e20d81ff0000990ac20115a1fd0a90a723c1770ad0a41d81f90aa15c2371f811a21a03b21b11b1e20d80dc0d71fa1e30960fd1ff1f90000990ac0a71d82371170a90730d70741f811b03621b1f80000a60ae11415c15c0000a50ac0990a71d80a90e00a42422442361101550bb0c21bb12b00a1d71f90d60e717c1f90000a50ac0991fd0a90a723c0e00a40f62422442360f215a1d81101550bb0c21bb12b00a1d71f90d60e717c15a0000990ac0a52010a90a72362420e01770ad0a40f10ee1f603b1f70e70f31e20ff0fb0261e30d615a11e21d1101552270bb12b1bb15a0000ac1e401415915a0be0c70b71ca15a00008f0a50990ac,
0x1ec0b001e12a0701772080ae1981550160fd1161b61980000990a50a60ac1771600a90a70e00ad0a40bb0b91bb1c112b0be1c30751c40cd1980fd0ff2261e20960d41980000a50a60ac0991771ec0b01600a90a701e12a0700e00ad0a41f81e10bb0b90aa1bb1c112b0be1c30751c42080cd0d41691e20d60ff0fb0261f305e1442080000ac0a60a50951600a81600000ac0990a70a91e11f80eb0ed1fa1f800008f0a50990a60ac0e01770ad1fd0a70a915a2440b30b10ba0b90591bf1ec23724221b0aa11b1731e20d41ec0000990ac0a60a90a70ad0ae1551d821d1ec1e20ff0fb1e31aa0d60c51831ec00008f0a50990ac0e02440b90b315a1fd23c1770360591c21491f824215521c0160ff0590000a60990a70aa1820d60e81fa1f80000990ac23c0360a403b0460e02440b915a1fd1770ad0bc0bd1d205915523a1f821a11a0590000990ac0a90a70ad21c0ff1e30160d80d90540590590000990a50e00a424400a03b1bb1bc0bc2440000990ac0a51fd1f91ff0e00a424421d110155,
0x17c0000ac09908f0a517707016b0a70a90ad0ff1e20d40960d70d80fd10015b1e12370e00e60e80971d81fa11717c14f0b30b10ba1a60bd1c11c21491fa0000ac0990a420114f1dd12b21713b02d23c14f0000a50990ac0e00a40bb0b91bb17c12b0c221724313b17c0000a50990ac17707016b0a90a70e00ad0a40ee0bb0b91bb12b00a1c10be0bf1f51e31000fd0ff1161d70e615b1e20f80d41800960970cb1b415b0000ac0a90a70ad0740d415b09609715b0000990a70d60f91f51f50000a60990ac0ae17707016b0a90a70e00ad1551980160540fc1e31d80d60d80f90fa1831e21851820ca0cb0fb0ba0ee1ba20107311f11e01821d1490ee0000ac0a60a50950a804f16f16b00009908f0a60ac0a51551771980160ae0700e00ad1b61041a40b10b72011b511f0180541500ea0e61e309516b04f0540000ac0a70a91e31e30000a60ae0fd1161b61980000a50990ac0a60e01770ad0a41ec0b001e07016019800a03b1c30bc1bb0b91f81550ae0160fd1161b60700000a50990ac0a6,
0xfd0ff1e20d409614e1a62010b912800008f0a50990ac0a90a70f90b50b20b60e01770ad0a41e30d60d80d91e20fb0261cb0ba0b91281c21c104600a03b14915416805c01602a11e1180291a523701412800009908f0a50a60b50b20a40bc0c41900b01c31281451911280000990a50a41be1bf03b19000009901513b1f301500009908f0ac0a60a51770a90ad0a71e30d81e20260fb0d90d60f90b50b20b60e00a42011900bc0bb0c41841cb1bc03b1451911aa0b00cb1bf1cb0000990a60a50a403b0ae11b24322b0b01451c41450000a612b00a1c71c80b00cb2431aa0ae1cb00008f0a50990ac2011770a90ad0a70d81e20fb0d90d60f90b50b20b60a41901bb12b00a1d71f31f51c11101872370cb11b1cb21b13b1900000a60990ac0a50e01770ad0a407016b0a70a915b2371e10aa0f81e30d60d80f90fa1e218211b0bb0b91db1bb00a0f90000990ac0a50a617707016b0a90ad0a715b1e10aa0e00a40fd0ff1e20d41fa1d712b17c1bb0bc0bb1811820f80f800008f0a60b10b9170,
0x1d30000a60a508f0a80cf09016f0b20cf0000ac08f0a60a50950a814e0b216b16f20a0791ca0000a60a50990ac08f0e000509a0ad23f0a90950a809c1ca16d0da0e40e22052070ff0fb05f14e1490b220616b2070000990ac08f0a60a50e000509a0ad23f0a90950a81ca16d0e40da09c0e220524021502f03604e0ab20705f1d51511640fd0ae0b216b16f16e0ed0cd0c308e16c0b80bd1b720700008f0a50a60990ac0e009c09a0050ad23f0a90950a82400be0bc0b709014e1641ca0fb0362151ca0000990ac09a0ad00512309c2150fb09c0000a50a60ac08f1770e00f90b51280950a816e1c10be16d15e0f70e00000a50a608f0ac0990a41771280950f90b50a816e00715e15d00a12b2011600b00b20901fe2052030e815e0000a608f0ac0990a50a41771280950f90b50a816e00715e15d00a12b2010b20e01c81c10bb1c10000ac08f0a60a51280f90b51770950a816e1600b00b20900e00ba17c0ea1740c615e1900e80bc15f15e00008f0ac0f90b20b60e01770ad0a70a9128100,
0x1bc0000a61ba1ba0000a61ae1ae0000a61aa1aa0000a61a41a40000a50a61a21a20000a50a61a11a10000a519f19f0000a519e19e0000a519d19d0000a519b19b0000a519a19a0000a51991990000a61911910000a518e18e0000a518c18c0000a518b18b0000a50a618a18a0000a51881880000a61821820000a61741740000a61731730000a61701700000a50a616f16f0000a50a616e16e0000a50a616d16d0000a516c16c0000a516a16a0000a61641640000a51631630000a51611610000a515d15d0000a61581580000a514d14d00020708008000020714014000020702c02c00020713e13e00020713d13d00020701c01c00020702302300020713613600020713413400020701901900020712e12e00020700e00e00008f0b60b600008f0b50b500008f0b40b400008f0b30b300008f0b20b200008f0b10b10000990ac08f0a50a60fb0ff0ad0a423f24005f0a91261240950a80cf14e1ca0b20b707714916b16f16d16e0790f10e41df1d31de0cd11c11e1ba1260000a51d30bb16c,
0x11e0b81ba1830c21ba0001260190050260fb0ff09516016b0a80cf13d16e1ca05e22d0b40771491d622b0cc0cd11c11e1ba1d60000990ac09d0990000990ac09b09b0000990ac09a09a0000ac0980980000ac0970970000ac0960960000ac0950950000a508f0930a50000a508f0900900000990a40a400009923c23c00009923b23b0000ac2382380000ac2372370000a50a62342340000ac09905c05c0000ac09921b21b0000ac09921a21a0000ac0992192190000ac0992182180000ac0992172170000ac09905f05f0000ac0992152150000ac0992142140000991fb1fb0000991f71f70000991f61f60000991f41f40000991f31f30000ac1e71e70000ac1e61e60000ac1e21e20000ac1e11e10000ac0991dc1dc0000ac0991db1db0000ac0991da1da0000ac0991d91d90000ac0991d71d70000a61d11d10000a61cc1cc0000a61c71c70000a51c61c60000a50a601e01e0000a50a61c41c40000a50a61c31c30000a51c01c00000a51bf1bf0000a51be1be0000a51bd1bd0000a51bc,
0xa816413d13e07904f1651730bf0b41cd1cd0001aa09014e0960950ec0910a816413e0b000e12e0e316b16f1730792110b31650a50bd16a2110000910a816413e0b60b51651c916e0e30bb0b900716a0e30001aa09014e0960950a816413e0b00ad23523f08d00e12e1050e916f0741ef0b60ec0ae1c91742430c20ec0000a816413d13e07904f0e91730b30e900010410521a1050002041652090e90e50bd16a0e90000a70960960000ad0900a70a90d41e20900000950900900000ad0ff0fb0261261ba14e1aa0950901aa00014e12e00e0190050a91e30d408d0d60d920e20f0de11c0b60b51c90b91671f51871910b013d19222b0c911b1be1aa0c61aa0001c31910be11b19319100000e0191c914e00a06603616701f1940db0ae0c208e16700011c03623c01e01c11c00011c0be1c61931c801c11b1bf1aa0c211c0001c30b013d1be22d22b11c1aa0c20c518311c00012612e00e0190050260fb0ff0ad0b21d60a91e308d0d60d80d90b720f20e2041c30de03602d0b022b22d1be11c,
0x10a10c1221e62190e806603618a23c0ae01c08e18e0c60b21cc08e0001aa09a0a400e14d0a72391081061111131e60991880b30b119f19d0c123a1c702319f0000ad1aa23f0cf0a91c61aa0000950cf0cf0000a70d41e21c60001aa0ad1c623f01900e2040a70961e20d81e31000fd22823f00002f0ad1c623f12e08d0b70051c30b01be0b813d00e0190b20b10951610a816f2350790f12042090e50f516a17f0bd20400002f0b20b10ad0a909516b0a816e16f0792022401b100501900e12e16020a2040b00e10df10515215d1df1af21a0471001c60ae0cd1ae1c60000a916e0b40b20b10b716d0e20e401913e08023b1342021d10df0bb16a2020000a90e40e20bf20a02c0e40000bd0bf16c0bf0000e20b70a90b100f02c1361d22040bb0df16a02c0000e20b70a90b20b12091cf0f500f2040df16a17f0bb0b81d21d41400b01d100f0001aa0ad09014e0960950a81640b013e13d0ec0912110a421521402f0360ae10405f0fd1cd16f1f20b60b50e30df1ce16e00f0250ea20b02f000,
0x23417b0b818f1ab0c01bc0b80000c90ca1ab1ab0002341aa09a14d0a400e0a72391061d70d61072190d41e60f70990190a917b0b60b20b50c61ce1c917a1490c00e616617b0001aa09a0a400e23909900a10610721909900009a0a412e14d0a90a723910110210318b0081da23800a11b18c1db0cc0be0ca0f717a0f70001aa09a14d0d40a412e00e0190a90a72390f010110218b0081da21800a0de1081e61791990b118d2340c01c91c80b60ca17b1e60001aa09a14d0a70d41d90a412e00e01923908e19f1952281081061e609913b07d1f410b0f00151dc0d921023c01e01c0f00001aa09a14d0d408e0a71d90a412e00e01923910a10c1e619f1060991880b113b1f40f00151dc1940d92101c70b90c223419f0000b013d21020c0db2100001aa09a0a42391060991880b314d0a701506623c21b13d0ae22b1a111201500009a0a401914d0a90a70d60d50e81dc23613b0ef23c21013d13b00009a0a400e14d0a71d72190d60661dc19f0001aa09a14d0a71d90a400e01923919f2281d7,
0x9b0ad0a70a91d708d0d60b70be1e31a711602123700900009c0a409515d0a80df0e52350df0000a401e0090a40000a412e12e0000a400e00e0000a401901900009c0a40a400001e09c09c0001aa09a23914d0a40a700e12e1fb1c701e14e0990b21881bd10610701c1d721821923c0d503613d1dd21711d01e0001c71aa09a0a412e00e23910110219a2181081990c819b1050b001c01e01e0001fb1aa09a0a412e00e0192390b123414e1c71c91020b00b603e1050ae1a21c70001aa09a14d0d41e60f70991fb1881e72341fb0000b90c02342340001aa09a14d0d41e60f70991fb1880b10a412e00811d23910910b00e0190a90a71c718f0b013d22b0361f30d60d52101e00db2362420ef1111e71e70001aa09a14d0d41e60f70a412e00e0a72391061071d72190d619e0b80dd0de1f61fb0b001c14901e1c40b51fb0001aa23909a0a401900e10622810a10709912e0b718f0b90bb1bc19e0be19e0000a412e0b10b71bc0b70001e61aa09a0a400e12e23910621811d10714d0d40f7099,
0x1872360000a90a70ad2361730dc1c61870ff0d91e323600009c0a409515d0a800716e1ac00001e00e12e0a409c13d0b009b0ad1bc1bd1ac21821a0fc0fd01411005c1960770b40c70c91c01b20c20fa16b1630fa00012e0a71e31da0d60d81830fa0f11860fa00012e01e09c0a401900e0b009b0ad1bc2371b10b70bc0be1750fc0fd1ac0a70a91e30d60d80d91e220e11e0361a721b1101ac00001e09c09b09516b0cf0df0a817016e0b40c31ac1ac00001e09c0a409b1b10b717509516b0cf15d0df0a80a515616f16e2350c30ed17417500001e12e0a401900e09c1bc09b1b10be0b70b00ad0a70a91d70d60d51e31000ff0331e21c60362191bf1751b30970210e51581f70f31750000c90c517517500012e01e09c0a400e13d0b009b0ad1bc11f11a0eb0a70a908d0b70bc0be1a81a70b411e2371961e21c60fc0d81571d71e30e81161e123700001e0a409c09b0ad0a908d0b70bc0be1a700901402123723700001e09c09b09516b0cf0a81ea1eb16f0ae0eb2420eb00001e00e09c0a4,
0x2340b10ad09608d0ba0ff1e30d60d80d91f40e720e1680de1290b60bd23c1821830360aa1bf1e10c51551a90ad00001e0ff1a41290ff0000a80a900e0a72362340b10ad08d0ba0961d717c1710e70980e70000a70a90a80980970980000a80a923609c12e00e2340190b10b323c13d0ad08d0ba0961000fd07e1a41a51a60ae1200bd07f1a81191a40000a80a90a90000a80a70a700009c14d0a80a800009c0b30b10a42341600cf0950b013d0a816e17016b04f0070250ea1fc20b1740770c61c00a80002362342340002360b10b10002360b30b300000e01912e09c0a42361880960951600cf15d0df1ac0a80b013d0b50b416f1051cf0791b10bd20f0b70a50f11702350c30ed1722360000a409c2362391881011880000a90ad0fb0961c609600009c01e00e09b0ad23616023c0a71290ff1e30d60d81f323600001900e1000fd0ff0330ff00012e01e09c0190a400e09b0ad1bc0b013d0fa0b60b20b51cf0c91d00361ac2361f51e31000fd1ad19721910f2360000a72360aa1f70f30f4,
0x2391010ad09c0a412e00800800023909b10223900023909b1011010000ad01e09c09b09b0000ad2392390002360a812e00e01901e09c0a90a7]
def tm_14b : ∀ v, v < 24 → (Tm 0x14b).testBit v = true → v < 5 ∨ (7 ≤ v ∧ (0x14b : Nat).testBit (v - 7) = true) := by decide
def rm_14b : ∀ v, v < 24 → (Rm 0x14b).testBit v = true → 5 ≤ v ∧ ¬ (7 ≤ v ∧ (0x14b : Nat).testBit (v - 7) = true) := by decide
def desc_14b : descOK 0x14b d_0x14b_d3 d_0x14b_d4r d_0x14b_d4k d_0x14b_d5 d_0x14b_dg = true := by decide +kernel
def cert_14b : checkRef 12 12 4095 255 743 47 (fullMask d_0x14b_fmask d_0x14b_d3 d_0x14b_d4r d_0x14b_d4k d_0x14b_d5 d_0x14b_dg) (inputs4 d_0x14b_d3 d_0x14b_d4r d_0x14b_d4k d_0x14b_d5 d_0x14b_dg) d_0x14b_chunks = true := by
  decide +kernel

def d_0x44b_fmask : Nat := 0x6000000000000000000000000000000000000000000000000000000000000004c00000000000000000000000000000000000000000000000000000800080008881124fffffffffffbffffffffffffffffffffffb
def d_0x44b_d3 : List Nat := [0x7,0xb,0x13,0xd,0x15,0x19,0x182,0x22002,0x184,0x22004,0x188,0x508,0x20108,0x190,0x510,0x20110,0x22010]
def d_0x44b_d4r : List Nat := []
def d_0x44b_d4k : List Nat := [0xa82,0x400282,0x8882,0x100882,0x18082,0x808082,0x110082,0x500082,0xc00082,0x40602,0x60202,0x1c02,0x80c02,0x5402,0x44402,0x804402,0xc0402,0x880402,0x3802,0x7002,0x203002,0x301002,0xe002,0x406002,0x602002,0x444002,0xa8002,0x70002,0xe0002,0x2a0002,0x1c0002,0x380002,0xa84,0x400284,0x8884,0x100884,0x18084,0x808084,0x110084,0x500084,0xc00084,0x1c04,0x80c04,0x5404,0x44404,0x804404,0xc0404,0x880404,0x3804,0x301004,0xe004,0x406004,0x602004,0x54004,0x444004,0xa8004,0x70004,0xe0004,0x2a0004,0x1c0004,0x380004,0x400288,0x8888,0x100888,0x18088,0x808088,0x110088,0x500088,0xc00088,0x11108,0x201108,0xa00108,0x2a08,0x402208,0x3808,0xa808,0x180808,0x7008,0xe008,0x406008,0x602008,0x54008,0x888008,0x150008,0x1c0008,0x540008,0xe10,0x40610,0x402210,0x440210,0x1c10,0x80c10,0x5410,0x44410,0x804410,0xc0410,0x880410,0xa810,0x111010,0x301010,0x406010,0x602010,0x1c010,0x80c010,0x38010,0xa8010,0x70010,0x2a0010,0x540010,0x700010,0xe00010]
def d_0x44b_d5 : List Nat := [0x11e,0x21e,0x40001e,0x80001e,0x10010e,0x40010e,0x420e,0x1020e,0x10020e,0x20080e,0x2400e,0x916,0x4116,0x8116,0x40116,0x80116,0x100116,0x400116,0x10216,0x800216,0x4906,0x40906,0x400906,0x42106,0x102106,0x84106,0x104106,0x48106,0x108106,0x408106,0x480106,0x81206,0x801206,0x204206,0x108206,0x208206,0x810206,0x900206,0x810806,0x820806,0x421006,0x920006,0x1081a,0x40101a,0x40090a,0x10810a,0x40810a,0x920a,0x10820a,0x81020a,0x90020a,0x40840a,0x42040a,0x2480a,0x21080a,0x41080a,0x81080a,0x42080a,0x82080a,0x24080a,0x40900a,0x42100a,0x12400a,0x49000a,0x4912,0x40912,0x400912,0x42112,0x82112,0x48112,0x408112,0x480112,0x84212,0x90212,0x810212,0x210812,0x810812,0x421012,0x812012,0x121c,0x421c,0x1021c,0x1081c,0x20081c,0x40090c,0x10810c,0x40810c,0x920c,0x10420c,0x20420c,0x10820c,0x81020c,0x90020c,0x40840c,0x41040c,0x12040c,0x42040c,0x2480c,0x41080c,0x42080c,0x82080c,0x82100c,0x12400c,0x4914,0x40914,0x400914,0x42114,0x82114,0x102114,0x84114,0x104114,0x48114,0x108114,0x408114,0x480114,0x81214,0x801214,0x104214,0x204214,0x900214,0x810814,0x840814,0x842014,0x20498,0x21098,0x41098,0x81098,0x24098,0x84098,0x240098,0x81218,0x420818,0x820818,0x240818,0x421018,0x481018,0x490018]
def d_0x44b_dg : List Nat := [0x102251c,0x202251a,0x3022496,0x402218e,0x402058e,0x400258e,0x702241d,0x702240f,0xa02208f,0xd000597,0x1100049f]
def d_0x44b_chunks : List Nat := [
0x18219600008407905009c07f08607706807505905604f09907006901d08806505b02402001c0061a906705f05303b03803c03700a07306f03e02902500b01401300e01901600709f02809e09b09a02c02b02313e1291210cf0d20ff13518a19a0ae0ac10d15a1960c30ef0f415914311019600006c06a06805204e0080021a905009a07006909b05604f01d09f09903a03900507505902402001c00606505b03b03806705f05307306f03e03c03700a01901600702902500b01401300e02c02b02302809e08809c12a15b0cb0d10ac0ad0aa11a12115f1291351010ff0ce0cc19a18110d0e01961800ef0f411016b18000000402e03002d00309e0a70a80980a40a519409800008809b09e0331a61a70a91a700006c06900709b05204e1a905604f01d09f09902c02402001c00608007b02808815b0ad1350ce0cc1911910000011a909f09f00002d00f00308b08f0941a91a900008908a09e09e00008808a09d08800008708a09b09b00008808909c09c00008708909a09a000087088099099,
0x12e1680c80ef13516a0ce16a00003001200308c09c08803a03900504c04a03503f03801d09f0991aa1a30b30e11341ac00002c02407f07701c1a903303e03a04904201501706f06e01200f08d04804301002301b03403101909a01400e02202001305a05204600c09e08805605001e01a01800d04c04a03505805103009c0ae0af0c41ac0a91421071991690dd1ab1840c014e0f40f50f61681730d50e117814200008408105805a05904d08803d03801009f09b07306f03e02302201b03409c09a0991311420c812715c0e00c012314200003303d03804804301008804d04c0410a21831840e313100000a09e03002d08e07206d03209b02902500b01300e03306305e02809a06705306005f01405404f01009f0991951ac1660ef0f40a214f0bf0be1311ac00002202001303603502c08809b09e10b1121a503c0001a909f09e09a08809c09909b09011a18000008607706a0021a909f09e09a09c09909b03a03900507506805204e00606c0690070881800b20ab0b109011a1011960d10cd,
0x5e03b09a05805503409c05a05904d0ef0f00f71a115417f0fe15400005f05c00b01b01a01406105d01709c1680f00f717216800000c08806d09e09b01400e01600709f09901a01800d07006b01f09a02001302302201b03403101909c1681440da12d0b714c0f50f817a16800003306b03004506907206c03100900501100800e02201307404706d09e09b09a05a05204601b01a01405605001e09c01901600709f09902001c0060a014d0b615b1521000f20f40f51801a014416a0f60bd17312d0cc0bd00001106f01b00e00d0460090050080061a907408607706a00207506804e07006901d09f09b02202001306105d01709e07606e06003e07e07a01804804301008207d03d09c09908804d04503a0fa0f30f91961041051001800aa0ab12a1600d20cb0d114215f10b03c16a1721690de1071081841311931a30d816900007303e06f06e01b04804301004604500901a01800d03b03800700c05a05904d02902500b05604f01d09f09902609e08809c02c02401c0e00dd1841ac0d40d5,
0xf217b17c0ef0a20e119f13c0a90c21ab19f00009f09e09a08809c09909b06a0680021a90cb09011b0ab11b00008606a00207506804e1a908407905605001e09907f07701c1910b20ab0b113e13b0cf19100007001d08607706800e00d00906c00705204e0061a904f08809907406904309f09b05705302908307a04512a15f0d20c610415b0ad0b612916010c10a19119100003302202003202d00a07206c03109e01401300e0c60a910b19519c0f40c600008809e04c04a03603502c07404301201000f08d03306f01b07606e06006c06900709f09b0090080051a51131121600bd1ab0a20dd0de0b615b0c61000c600000800600204604500903001200308c1a909f0aa0b61aa0910b600001301100807206c04d04106606404c03d03801003e03a04904301609f08809906d09e09b01a01800d03001200308c07006b01f09a04604500902302201b03403101909c1680f21520c60c715c1071861251541440b71aa14c0d40f817a0c600002902505f05c00b01b01a01407407104b09e065,
0x1530f210610419c1590a91130c118b1ab0d90a217919c00000900803a03900503b03807306f03e01901600709f07e07a01802c02b02308007b02809b10010115a0c315910811016514300009901301100807206c03602c06904308804b04402602809b07a04504c03502902500b07006b01f09c08107b03109a07406d04709e08307f04a11a0f219919c11311218b1621430d90c40ef1761531a00fc15300004600907406904308808007904b04402609b07a04507e04c03507006b01f09c08107b03109a02302201b08307f04a04904201509e10503c18b1631620d91110c41761530f80fc19919900007506805200605704e02406c00708007900900800507f07701c02609b09907006901d0880d10cd0d018213d1000cf12b18a03c18200007506805200605704e02400700e00d04604500900507406904309a08809b06706605a01301100807102806c03109c02902500b04c04a03507206d03209e06205d01e09903307606e06001201000f08d1910d10cd0d018210410510018b11a0e6,
0x3502902500b04804301009f09b03202d00a09e0330f61521500a00c40ef15d1950a915b00000e00d04604500907203107106c02809a04c04a03502902500b04804301009f09b03202d00a09e0331041050f61521500a00c40ef15d1950a919b00001100801400e02202001304704400c09e05605001e09c05a0520460f20f40f519b1730f60f600002c02402001c00608007b0280990ce0cc13f13f00008808607506804e07f0771a900700d04500900507406904309f09b04c04a03507206c03109a01100801400e02201304704400c09e05a05204605605001e09c02c02402001c00608007b02809916911b19c12a0d20d11910ae0af0ac15b1041051001600c41520f20f40f519b0f61730ce0cc13f16000006a00207504e02c0240200061a908407905007f01c08607706807001d09a09901301100801a01800e00d00906c03109e01901600709f09b04c04a03506f06e01b07406904308801201000f08d08307a04503307206b03009c0b20ab0b119f0ae0ac18213e0cf0d218a14311a,
0x690430991a909f07206b03009c03304d04c04103d03801008810010110215a02f0ba0b31370921790a20e31830e200008607706804e00900806e06a01103b04503e03a0390050190160070790261a909f07e07a01808007b02809909b03502c08507805c05604f03f03801d08807607506704103606505b03709e05805103009c05a04d05905704007407104b09a0d20d113f18710010110212415a1a502f0ba0b80b315913d09210816511c1120f11891881170e219a1780fe0fd1580fe00007206b09a03001200308c04103902f1a909f14d1aa0b409102f00008809901a00d01901600709b02302201b03e03a01807206b09a03001200308c04103902f1a909f19b12418d1061590c01870b814d1aa0b409118700003b00709b07505905504f01608807303e06f06e01b03d03801009f09915a1161870e00dd13018700008307a04d04507c00c07908809903b03800709f09b00e00d00903a03900503001200308c15b10a10918d12c15a0d30b31aa18d00007203107106c02809a04c04a,
0x910d718c0921330930b70d900007001f07206b03009c02302203306f06e01b03402d01509e1761790f81310a910e19817600001c05204e00608808407905007505908607706803b03807303e00709b05504f01609f09906f06e07e07a01807001f07206b03009c02001302302201b03403101909a01201000f08d0331240cc0cd12913e1160d215a0c315913310e0d71761790f50f80a214e1ab0a011000006909902001c05204e00601901600709f09b02302201b04c04a03506b03006c03101a01800d01401300e07206d03209a0fe12f0cc0cd0e219b11015b1061590c00ba0c414d1520b70f41560ba00007406909904804301009f09b04604500903307006b01f09c03402d01509e02302201b13715d0d40a91761980f80ba00008307a08007b02803b04503e01803a03900507406904309901901600709b1a909f02c02b02307206b03009c03f03801d08804d04c04110a10916515a02f0ba0b80b31371590921101791880e311000000900806e06a01103b00709b04503a039005074,
0x9907507305913f0b013112911613100003306f06e03200a03402d01509e01b01a0140a910e1951980f719500008107b03109903304104003603d03801009f09b1311400a00c515c13100006c00707006901d09f09902001c00618412f1360cc18400008607706a0020750681a900e00d04604500900509a09b01301100805200605704e02407203107106c02809c02902500b03202d00a09e03304804308801201000f08d06606404c04a03507606e06006205d01e0990b20ab0b111010410510011a0d90f20cd0d017c17b0a20ef1950a91841ab0e40e10c213c18400002c07f07702001c06a0021a900e00d04604500900509a01301100807506805200605704e02407203102608809b09907106c02809c02902500b03202d00a09e0330410400360ae0af0ac0ba0ab0b111010410510011a0f20d90d10cd0d017c12b17b0ef1950a91141310ba00009b08407905007507305907f01c08607706808304507e07a04704400c08805504f0160991a909f01a01800d12913e1160cf0d21760d9,
0x15a14019000008007b06305e02809b08608507607d16516411807d00005f05306706605a04804301009f09b03306c03107206d03209a01401300e0bf0c915d0a01521560f40c900000e00d00900800507206c03109a03301201000f08d08007d02a09b06f01b06e06007f07e02308608507606105d0170881041000f61520a01ab1670dd0de11111818f07d00000708800e00d04604500900800502202001307206c01200f08d04804301009f09b03307606e06006606404c08107b03105e09c09a09908507805c12410410510010b0f61520a01ab15d0a20de0c717d1220f10c700002001c00600700e00d04600900508307a04509e08809c09904804301009f09b01301100803307206c03109a0cc12410410510019513118602f1400bb11a15d0f20a015218600003b07306f01900709907e07a07206b09a03001200308c03304d04503d03801009f09b04904301608803e03a01812e0e012d0b914d1aa0a00d815c18610718600003a0390050b302f14000005704e0241a904f09f08809b,
0x3a01807106b02709c03e02b05905704005805503409a10a10510911511311c19215e0f10e50c30c519a1320d61770fb0fd15717700005601e08407905009907f07701c13b13e0cf15500008607707506804e0840790500990d20d113e18400008607706a00207506804e1a90840790500991840d20d11350b20ab0b113e13500005604f01d09f09905704e0241a908809b09e04c04a0351861351260b00c71551a517e11313500003306f06e02001303402d01509e01901600709f09b02302201b01406b01f07006d02109a01a01800d0a910e10b1981590f80f714c1550b715500008803603502c00d00900800507203107106c02802902500b01200f08d04804301009f09b04704200a09e03301401300e07a04508107c03209c07006b01f09a08307f04a1a51120c907d1901041000f61521500a00ef1ab15d1970a20da0bb17e14c0fc17e00006305e02807506708608505404f01008407905008807606e06003a03900506205d01e09903b03800709f09b1641171181851900de10113c,
0x801402202001300e00d00902101e00c09a0d10cd1371360e117917c0910f20f40f50b51480710000860770681a905200605704e02403306a07606006f06e01b03402d01509a08809909b00e00d00901301100807207106c02809c04003e02b08307a04d04503a08107b03106505e03b09e08507805c0b21841550cd0d00c20a910210f10e19519811a1040f217c17b0fb16110a10919d19e0f107800004308804904401709b05a05904d04c04a03507306f03e03f03801d09f0991281610e50e10c313416100009e01d04c04a03504801004309f08809b07606e06006706605a06205d01e0991a507c12611315d1280c20e613c0c200007f07701c08002604801004309f08809b01401300e06f01b07606e06006706605a04c04a03507c07900c06105d01709907206b03009c01a01800d0cf13d17715d1280bc0c10c20e60e113913a1790d507c00008307a04600904506606404c04a03508207b03b08803f03801d09b08507805c05a04d07306f04103606505b03709e04904301609f099,
0x4d04c04106505b03709e02609a09905805103009c05905704009118009210010110212915a1a50c80b813711f1591081651121891881170df0e319a1201780fd0c800007506805204e00606c06900709f0990d10cd12f1790000021a900900803a03900507506805204e00607406904309f09903b03800708805a05904d0ad0aa0b61801001011290d10cd1371810e513300004f09f08809b05009c09a09907606707507305906505b03709e1291211170ff19a12900005204e0080021a909b05605001e07505902001c00607e07a01805504f01609f09907306f03e02302201b03b00703d03801008800e00d0090ba1350ad0aa0b607807112913b1551160cc1790910b91330e00dc1811831041950dc00003001200308c1a909f1aa09109100007406904309904c04a03506b03007206c03109c1a909f01100801402202001300e00d00902101e00c09a1370e117917c0910f20f40f50b514817900007506805204e00607404307006901d09904c04a03506b03007206c03109c1a909f011,
0x6a03907507305903e03a01805404f01005505001708806f06e01b10311610718518e0dd10300006c00700607006901d09f09902c02407f07701c1a904c04a03503403101909a02202002100c05605001e09c01401300e05404f01008807305907607506706505b03709e12f0cc1360ae0af0c81370c407214e0f40f51701730da0ff18511611719a0f400002302201b01201000f08d09f09a09b03301401300e01a01800d07206d0320990c01ab1a20a20da0b714107200007406904309f09904604500903a03900503001200308c1371050d40b31aa13700003306f06e01b03402d01509e0a910e19819800000e00d04604500900800504804301009f09b03302302201b03403101909a15a1041051000f615d0a00c014e10500003b03804d04503e03a01804804301001901600709f09b02302201b15a10910715d1590c015a0001a900900803900506e06a01103b05a03a07406904301701901600709f07e07a01808007b02809b03603502c05604f03f03801d08807607506703e02b,
0x709f09a02c02401c05204e0080060021a905605001e0990af1470ea0eb0e81741450ce0ad0aa13b0af00002c02407f0771a906c06900709f09a02001c05204e00605605001e09c0ae0af0ac13f1450e80e91730af00008607706a00207506804e1a90b20ab0b118418400009f08606a00207506808405009902c1a905704e02407006901d09c08007902609a07f07701c07b11e0b20ab0b115513e1210ae0cf0ec16f14a0eb12100008608407905007506805205704e05604f09c07006901d09f09902c02402000607f07701c1a908007b02809a0ee0ed17511d0cf0b10ad0b016e1360ea0e80af15107b00009f08809909b00100402e09c09a09e07606006a01106f06e01b1190a30a40a50970951a41a71600dc0fa0f30f91981851291330f409500006a00207506804e1a903a0390050ab0b118012910112900006105d05505001709c06e06007305905404f01008806505b03709e07607506710303e1721710de0ff18519a11718500007303e06f06e01b03d0380100880e00dd18303e,
0x1191a70a40a51a40911690fa0f90f31981801a51001011241810ac0b60b50e51281381150db19a16c0ff0f51491a700008607706a00207506804e08407905009a0ee0e70ed14b07900000106c00705204e05604f09f09a07006901d0a109c02c0240200061a907f07701c0940dc0a316d0e80e914616f0ae0ac0cf13f0a300009f08809909b00402e09c09a09e0940a10970981191a70a40a51a419c0dc0dc00002005204e0080060021a907001d07f07701c06909f09900100402e09c09a09e0a10941790ac0ad0aa1360cf13311e0a30a40a51a40b60710ad00000108607706a00207506804e05604f01d09f09a08007902609c02c02401c1330a30ee0e70ed1461740ea13300006909f08809b09900402e09c09a09e07606006e06a0110940a10970981191a712a0a40a51a40fa0f31331330000010940a10a100002d00f00308b0940971a809400000108607707506804e08407905009c0950a60980a30940961210d21840af0ee0ed17509600007001d07f07702008007902609c06c069,
0x6c0690070ca0cb0a109f0990aa1a912f09f00006a0680021a90900ab1a90000080060021a90900aa0aa0000a10941a909f1a709009000006a0680020941a70cb0cb0000080060020941a70ca0ca00005205702408607700206804e00402e07606006f01b06e06a01100803a03900503b03800701c0061a909400e00d00905a04d0430a109f09b04704400c09906606404c06705f05306505b03705e09e08809c07507305902202001305605001e09a0960d10cd0d00ad0b20ab0b10a3079097098]
def tm_44b : ∀ v, v < 24 → (Tm 0x44b).testBit v = true → v < 5 ∨ (7 ≤ v ∧ (0x44b : Nat).testBit (v - 7) = true) := by decide
def rm_44b : ∀ v, v < 24 → (Rm 0x44b).testBit v = true → 5 ≤ v ∧ ¬ (7 ≤ v ∧ (0x44b : Nat).testBit (v - 7) = true) := by decide
def desc_44b : descOK 0x44b d_0x44b_d3 d_0x44b_d4r d_0x44b_d4k d_0x44b_d5 d_0x44b_dg = true := by decide +kernel
def cert_44b : checkRef 12 12 4095 255 122 108 (fullMask d_0x44b_fmask d_0x44b_d3 d_0x44b_d4r d_0x44b_d4k d_0x44b_d5 d_0x44b_dg) (inputs4 d_0x44b_d3 d_0x44b_d4r d_0x44b_d4k d_0x44b_d5 d_0x44b_dg) d_0x44b_chunks = true := by
  decide +kernel

def d_0x84b_fmask : Nat := 0x4000000040046000000000000000000000000000000000000000000000000000000000000044400000000000000000000000000000000000000000000000000000000000808882104fffbffffffffffffeffeffffbffffffffdf
def d_0x84b_d3 : List Nat := [0x7,0xb,0x13,0xd,0x15,0x19,0x182,0x40402,0x184,0x40404,0x188,0x508,0x40408,0x190,0x510,0x40410]
def d_0x84b_d4r : List Nat := []
def d_0x84b_d4k : List Nat := [0xa82,0x400282,0x8882,0x100882,0x18082,0x808082,0x110082,0x500082,0xc00082,0x22202,0x1c02,0x80c02,0x5402,0x804402,0x3802,0x7002,0x203002,0x15002,0x301002,0xe002,0x406002,0x2a002,0x222002,0x602002,0x444002,0xa8002,0x70002,0xe0002,0x1c0002,0x380002,0xa80002,0xa84,0x400284,0x8884,0x100884,0x18084,0x808084,0x110084,0x500084,0xc00084,0x1c04,0x80c04,0x5404,0x804404,0x880404,0x3804,0x7004,0x203004,0x301004,0xe004,0x406004,0x2a004,0x222004,0x602004,0x54004,0x444004,0xa8004,0x70004,0xe0004,0x2a0004,0x1c0004,0x380004,0xa80004,0x8888,0x100888,0x18088,0x808088,0x110088,0x500088,0xc00088,0x20308,0x11108,0x201108,0x30108,0x220108,0xa00108,0x2a08,0x402208,0x440208,0x3808,0xa808,0x88808,0x180808,0x7008,0x111008,0xe008,0x406008,0x2a008,0x602008,0x1c008,0x80c008,0x54008,0x444008,0xc04008,0xa8008,0x888008,0xe0008,0x540008,0x380008,0xe00008,0x808090,0xc00090,0x20310,0x11110,0x201110,0x30110,0x220110,0xa00110,0x2a10,0x22210,0x402210,0x440210,0x1c10,0x80c10,0x804410,0x880410,0x3810,0x101810,0xa810,0x180810,0x203010,0x111010,0x301010,0xe010,0x406010,0x2a010,0x222010,0x602010,0x1c010,0x80c010,0x54010,0xc04010,0x38010,0xa8010,0x888010,0x70010,0x150010,0xe0010,0x540010,0x380010,0xa80010,0x700010,0xe00010]
def d_0x84b_d5 : List Nat := [0x11e,0x21e,0x41e,0x401e,0x801e,0x20001e,0x40001e,0x80001e,0x4010e,0x10010e,0x40010e,0x820e,0x1020e,0x80020e,0x840e,0x2040e,0x40040e,0x80100e,0x41000e,0x42000e,0x916,0x4116,0x8116,0x40116,0x100116,0x400116,0x8216,0x10216,0x800216,0x10816,0x800816,0x820016,0x40906,0x400906,0x102106,0x104106,0x48106,0x108106,0x408106,0x480106,0x801206,0x208206,0x810206,0x900206,0x120406,0x810806,0x80021a,0x1081a,0x80081a,0x20801a,0x81001a,0x42001a,0x40090a,0x40810a,0x80120a,0x10820a,0x20820a,0x81020a,0x90020a,0x40840a,0x41040a,0x42040a,0x2480a,0x20480a,0x41080a,0x81080a,0x42080a,0x82080a,0x40900a,0x42100a,0x82100a,0x92000a,0x4912,0x40912,0x400912,0x48112,0x108112,0x408112,0x480112,0x204212,0x208212,0x90212,0x210212,0x810212,0x900212,0x420412,0x24812,0x210812,0x410812,0x810812,0x420812,0x820812,0x840812,0x421012,0x121c,0x421c,0x821c,0x1021c,0x8021c,0x20021c,0x80021c,0x841c,0x40041c,0x1081c,0x80081c,0x42001c,0x40090c,0x10810c,0x40810c,0x48010c,0x920c,0x8120c,0x80120c,0x10420c,0x20420c,0x10820c,0x20820c,0x9020c,0x21020c,0x81020c,0x90020c,0x20840c,0x40840c,0x41040c,0x42040c,0x41080c,0x42080c,0x82080c,0x40900c,0x42100c,0x82100c,0x4914,0x40914,0x400914,0x102114,0x84114,0x48114,0x408114,0x480114,0x9214,0x81214,0x801214,0x204214,0x108214,0x208214,0x90214,0x210214,0x810214,0x900214,0x408414,0x410414,0x24814,0x810814,0x820814,0x20498,0x200498,0x21098,0x81098,0x24098,0x84098,0x204098,0x240098,0x9218,0x801218,0x204218,0x208218,0x90218,0x810218,0x408418,0x410418,0x420418,0x210818,0x420818,0x820818,0x421018]
def d_0x84b_dg : List Nat := [0x204251a,0x3042496,0x404248e,0x404218e,0x404058e,0x400258e,0x704241d,0xd040599,0xd040595,0xd04058d,0xd040593,0xd04058b,0xd040587,0x1200219d,0x1200219b,0x12002197,0x1200218f]
def d_0x84b_chunks : List Nat := [
0x640800820c50c50000570640650c40c400004a0560570c30c300003f04904a0c20c200003503e03f0c10c10000340470490c00c000003c06d0710bf0bf00005e06c0740be0be00003205e0620bd0bd0000220320340bc0bc00001b06c06d0bb0bb00001b0220230ba0ba00005005d0650b90b900001a02902a0b80b800001405d05e0b70b700001401a01b0b60b600000e0130140b50b500001807807b0b40b400000d01801a0b30b30000090430440b20b200000900d00e0b10b100001102e0320b00b00000660750830af0af00004b0660730ae0ae00002404b0540ad0ad00001c07507c0ac0ac00001c02402b0ab0ab00000604b04f0aa0aa00000601c0200a90a90000020660680a80a80000020060080a70a70000390a60a60000050a50050000010a40a40000390a30a30000050a20a20000010a10a10000390a00a000000109f09f00003909e09e00000109d09d00008608709c09c00008508709b08500008508609a09a000084087099099000084086098098000084085097097,
0x2d0350f00f000000b05905d0ef0ef00000b0250290ee0ee00000302d02e0ed0ed0000660750830ec0ec00004b0660730eb04b00002404b0540ea0ea00001c07507c0e90e900001c02402b0e80e800000604b04f0e700600000601c0200e60e60000640800820e50e50000570640650e40e400004a0560570e30e30000490620640e20e200003f04904a0e10e100003503e03f0e00e00000340470490df0df00003c06d0710de0de00002a03c03e0dd0dd00005e06c0740dc0dc00003205e0620db0db0000220320340da0da00001b06c06d0d90d900001b0220230d80d800005005d0650d70d700001405d05e0d60d600001401a01b0d50d500000e0130140d40d40000430780800d30d300001807807b0d20d200000d01801a0d10d10000090430440d00d000000900d00e0cf0cf0000660750830ce0ce00004b0660730cd0cd00002404b0540cc0cc00001c07507c0cb0cb00001c02402b0ca0ca00000604b04f0c90c900000601c0200c80c80000020660680c70c70000020060080c60c6,
0x11b11b00004307808011a04300001807807b11901800000904304411800900000900d00e11700d00003806807111611600001106806c11511500001102e03211411400000801101311311300005907608211211200002d05906211102d00002502d03511002500000b05905d10f10f00000b02502910e10e00000302d02e10d10d00006607508310c10c00001c07507c10b01c00007408208310a10a00005706406510910900005607107310810800003f04904a10710700004707c08010610600003404704910510500006d07b08310410400003c06d07110310300002a03c03e10210200002307b07c10110100002302a02b10010000005e06c0740ff0ff0000220320340fe0fe00001b06c06d0fd0fd00001b0220230fc0fc0000290500540fb0fb00001401a01b0fa01a00004404f0570f90f90000200440470f80f80000130200220f70f700000e0130140f60f60000380680710f50f500001106806c0f40f40000080110130f30f30000590760820f20f200002d0590620f10f1000025,
0x1e14114100009709809a06714014000009709809a04c13f13f00009709809a03713e13e00009709809909a08509c13d13d00009709809909a08509c13c13c00009709809909a08509c13b13b00009709809909a08509c13a13a00009709809909a08509c13913900009709809909a08509c13813800009709809909a08509c13713700009709809909a08509c13613600007408208313508200006507307413407300006408008213308000005706406513213200005607107313107100003f04904a13004a00003e05405612f12f00003503e03f12e12e00004707c08012d04700003404704912c03400002b03403512b02b00006d07b08312a07b00002a03c03e12903c00002307b07c12812800002302a02b12712700005e06c07412606c00003205e06212506200002203203412412400001b06c06d12301b00001b02202312212200005005d06512105000002905005412002900001405d05e11f01400004404f05711e04400001302002211d11d00000e04f05011c00e00000e013014,
0x9809909c02816516500009809909c07716416400009702807907d16316300009702f04e05516216200009704d07708116116100009702607707d16016000009701e05a06015f15f00009700c07707a15e15e00009704106707215d15d00009701d06706e15c15c00009701d04c05315b15b00009701d03703d15a15a00009701604c05215915900009701004c05115815800009700706706a15715700009700703703a15615600009709908507e15515500009709908507915415400009709908502815315300009709908507715215200009709908502615115100009709908501e15015000009709908506714f14f00009709908504c14e14e00009709908503714d14d00009709908501d14c14c00009709908501614b14b00009709908500714a14a00009709809a07014914900009709809a06f14814800009709809a07a14714700009709809a06914614600009709809a02f14514500009709809a01f14414400009709809a07714314300009709809a02614214200009709809a,
0x7708118a18a00009902607707d18918900009902605a06118818800009902604204818718700009901e05a06018618600009901705a05f18518500009904106707218418400009901d06706e18318300009901d04c05318218200009901d03703d18118100009900706706a18018000009900703703a17f17f00009900701601917e17e00009805507e08117d05500009803107a07e17c17c00009803106b07017b17b00009802106b06e17a17a00009803007907e17917900009803006a07017817800009802807907d17717700009802806a06f17617600009801905c05f17517500009801903003317417400009802f06907017317300009802706906f17217200009801f06906e17117100009804d07708117017000009802607707d16f16f00009801e05a06016e16e00009801e04d05316d16d00009800c07707a16c16c00009801d06706e16b16b00009800706706a16a16a00009809909c07016916900009809909c07d16816800009809909c06016716700009809909c079166166,
0x1af00009a04d0770811ae1ae00009a02607707d1ad1ad00009a02605a0611ac1ac00009a0260420481ab1ab00009a01e05a0601aa1aa00009a01e04d0531a91a900009a01705a05f1a81a800009a01704d0521a705200009a00c07707a1a61a600009a00c0420451a51a500009a00c01e0211a41a400009a0410670721a31a300009a01d06706e1a21a200009a01d04c0531a11a100009a00706706a1a01a000009a08509c07019f19f00009a08509c07919e19e00009a08509c02819d19d00009a08509c06919c19c00009a08509c01f19b19b00009a08509c07719a19a00009a08509c05a19919900009a08509c04219819800009a08509c02619719700009a08509c01e19619600009a08509c01719519500009a08509c00c19419400009903106b07019319300009903a07907f19207f00009903007907e19119100009903006a07019019000009902807907d18f18f00009902806a06f18e18e00009902805c06118d18d00009901903003318c18c00009902f06907018b18b00009904d,
0xa0400451d31d300009c00a02c0311d21d200009c00405805b1d105b00009c00402c02f1d01d000008503007907e1cf1cf00008502807907d1ce1ce0000850190300331cd01900008502706906f1cc1cc00008501f06906e1cb1cb00008504d0770811ca1ca00008502607707d1c91c900008502605a0611c81c80000850260420481c71c700008501e05a0601c61c600008501e04d0531c51c500008501705a05f1c41c400008500c07707a1c31c300008500c0420451c21c200008500c01e0211c11c10000850410670721c01c000008501d06706e1bf01d00008501d03703d1be1be0000850160410461bd1bd00008501004c0511bc05100008500706706a1bb1bb00008500703703a1ba03a0000850070160191b91b900009a03107a07e1b81b800009a03106b0701b71b700009a02106b06e1b61b600009a03007907e1b51b500009a03006a0701b41b400009a02806a06f1b31b300009a02f0690701b21b200009a02706906f1b11b100009a01f06906e1b01b000009a01f05b0601af,
0x9f09f00008f0880880000880920880000ec10410a01510a00008a03603703b1f503b00008a03603703b1f41f400008a03603703b1f31f300008a03603703b1f21f200008900f01001203b1f108900008900f01001203b1f01f000008900f01001203b1ef1ef00008900f01001203b1ee1ee00008900f01001203b1ed1ed00008900f01001203b1ec1ec00008800400f0361eb08800009908509c1ea09c00009908509c1e91e900009908509c1e81e800009908509c1e71e700009809a09c1e61e600009709a0851e509700009c03106b0701e407000009c03007907e1e307900009c03006a0701e206a00009c02805c0611e102800009c02f0690701e002f00009c02706906f1df06f00009c01f06906e1de1de00009c02607707d1dd07700009c0260420481dc1dc00009c01e05a0601db01e00009c01705a05f1da01700009c00c07707a1d907a00009c00c01e0211d81d800009c0360580631d705800009c01505805f1d601500009c0150400461d51d500009c01502c0331d41d400009c,
0x14b0ba0bb1711b300008808b09f09d0c80ca1360a214f1bb0af0a80ae08c1611600ab11d1131821370440ed1c00df0e30c114d03b0a60f51de0e300009f08808b09d08c09e0c108d1450c10001e809c0a609c00008808b09f09d1360f20a20d210c03614f01d0af0a80ae04708c1c01610e40cc0e31af16008d0ab09e15a1af00008808b09f09d10c1360f20a20a107b08201505b10a0a61b01e80a01f41be09e11d03a0c60cf08d1b60a70a801a17e15c1f00ba03600009d09f1360f20a110110603701d07b08201510c0001280471d503700008809d09f0cb0ce10c0d208a03713601d0a20f21280471c00d30e51af1011061d50d200008a10c11201c03700008809f0ce0cb0a10e90ec1a208a00008809f10c0ce0cb07b08210a0d201c0a10e91a20d20000050930a20f205b01c00008809d09f07b10c08210a0ce0cb1360a10a20f205b0150431011b00d20d31bd0d200008809f0ce0cb0a401c10c01d10c00008808b09f09d0ce0cb0ac0af15c08f00008b09d09d00008808b08b000088,
0xc70af0a80ae16105200009f09d08b0881360a21841de18011d1131831960ab0ac0ca0c816309700008b0a90b21711de00008809f08b09d1af0cd09c1360f20a20a11e905b06c0621d00ed0f00e303b1041de06f11d12f14e0ae0aa18006f00009f08809d08b1360a20a109c05b0621d00f00ed01408006c1e90cd0c71a81ee0890370521070de09703b09e08d0a80b018b03b0000520f919705200009f0881650ca0c819711319d1b903c19700019719503c19700016511d11319616500009d08b1651390ba0bb1411800a716500008b12203c13a0ab0a916516500009d09f08b09c1360a10371d51d303c0f61dc11319d13a0ab0a91650370000880ca0c819d19d0000880c70d90dc1a81a80000880c71010fe1ee0d90dc1a80e300009f08808b09d09c1360f20a20a10d21af0c81b31011061b105b06c06214f1bb1d00a81130ed08c1371af0000180431d51b100008809f09d0c80ca09c1360f20a20a10e311501b06c01505b10a0a60581021b11b30a003a1f411d09e01e0f31ee1f00d8,
0x16b00009f09d0d21360a10f209c1af06f0a601804305219817f1b11990971390581020281141241441ee0890f301a0b51780bc0bd16716700008b0a90b517a0b500008809f09d08b09c1391360a10970cd1de1151441ee0f301a1d211b02802914e0aa0ad1760280000880c70d90dc1c414400009f09d1360a21841691de0c018018311d1de00009f09d1360a206c0621841691de0c018018311d1390000151d406209700009d09f06f1360a11011061b11b100008809d09f1360a109c06f01819817f0d21af0520430c719909719900010410a1d406217f00009f08808b09d0d21af05206f0180a60c709c1360f20a208211510a01e13719911d0a70dc17e17f0890ba09e17119900008b09f09d08806f0430180a61af0c709c1360f20a20a10ed0e313908211501e05813719911d1070a70dc14a19817e17f0890c80d00ba09e14419800008809f09d1360f21af0ed0e30d205206f0430180a60c709c0a109718410410a1a81b10140620891071f21f30de0c21391930b613900008808b0cd,
0xc40ca1871500471c800008809f09d0c61c80c815c13a0dc1441c61281c800008b09f09d0880a70c61571530ca13a0dc1441c61281c800008b0a71ed1ee0891240ff0b013a1780f713a00009d09f08b0a71570c61531c80dc1ed1ee08912411b0ff0b01780f30f71d815300008809f09d08b0c60c708c1570a70c600008809f09d08b1600ad15b0c81590c708c1570a715900008808b09f09d0ad15b0c80ca1601c81b50a71570dc1ee0890ff0b017317b09e0b81561590de15900009d09f08815b0ca1c80c81601671371610e40e21b51b80f30d61ee1b500009f09d1c81c70471860c515d0dc1ee0890ff0b70bd17b0e400009f08808b09d0cd0c90cc1570a708c1c80e415d0b213808d13800009f09d08808b1670af0a80ae08c1610cc1601c80ab0e40d71c71b80470db1860890be1600000d216b09216711201c16700009d08809f08b0a10e90ec16b0af0a80ae05208c1610900c90cc1a01600060ab16d16b00008b09d09f0880a116b1400ab0ac0a90c70cd16a0900061a90ca0c8163,
0xcb1a600008808b09f09d1120050a41670930a205b0ef0f11d010d0251a608f0cb0ce1581281241ec1ed1ef1510c615c0a90bc1571790d40f30f71a411200008b0a80bb0be18515100009f08809d08b0cb1580cc1380a808c1511500ab15800008809f09d08b0ce0cb15815b15c0ae15800008808b09f09d0ce0cb05b0ab1c20a80ae08c1881c60be1581f00db0d60ff1b715800008808b09f09d0a90ab0ce0cb08f05b0c61571c61c50e515d0c017910918d04400e1c21d30cf0f819b1c200009f09d17c0b90b70551581f01090d40f31a510900008b0880050a40930a211205b0f11d002510d0ef1671601381c80ab0ac0a91a61b80ca0c81631a600008b09f09d0a90c61671281241ec1ed1ef0ff1440bc1571780d40f31a61a600008b0a90ab0c61c51c61471b81ee0890ff0bc0b717818d0f30f700e1d81b80000db0d61b81b800008b0ac14717c0d60bc08914700008b0880ac0ab1600c61671881511610b90c40ca15e17c1870bc0470891c60d615e0000881600c61591c81b5188151,
0x15a1361c00ed0a109209c0a21671e91d006211412412e16015816000009d09f15a1360a10920a20431e91d004a04300009d08b08809f0a808c1ee1f00db0da0be15f16f0000a20a10f40f51e60f40000880ce05205200009f08808b09d0a808c0ae0af15a1360a109209c1671431371700cb0ce1131151bb01d0c912804715b1c00ab0a90d316f17e08e0fb0b316c1c000008808b09f09d1670051120a11a60af0a80ae08c0a30901431371700cb0ce11604b0ea19c16f0a008d0ab15a09e15a00008809f09d08b0a10c609013f0ea0e81a60cd0c90911570a90aa16d1a600008809f09d08b0a10c609016a13f0cd0cc09115c1420ab13f00008b09f09d13f0a90aa15b13f0000880ca0cb1ad16a00009f0880a10c609016a1ae13f0cb13f00009d0a104b00616a16a00008b08809f09d0a80a70cd0c915709100008808b09f09d0a30a108c0900910a008d13e09e0a30000050a41151161e711600008809f09d08b1a60a10901a11ae13f0e608f0ad17713f00009f0880a10900ea0e81ae1a9,
0x140620701c400009d09f0431c015a1360a109209c1141151d41de0fc1de00009f09d15a12e1c00c61360a109209c14f0821151c41760bb0f71c400009d09f15a1360a109209c1c014f1150820c60a21b21b70d60d11c41c400009d09f1360a109209c0ef01a09712e00009f09d08b15a1360a109209c1c014f1150820c60db0da15c1c60ab0a91241761d40ee1000bb17600009f08808b09d15a1360a109209c0a808c1c00ed0520f41600180be06a06211412412e1f00890f31b40db0da1c61c00001b71b40d41b400008b08809d09f1360ed0f40be0520a808c0a109209c1d41d211b01419f0f30fc06a1151510890bb1b71b40d406a0000db0da1c41b60d50bb00009f09d08b1360a109209c0be1d201411b0521f00bb15117e1150a919f16f19f00009f09d08b0521360a109209c0ef09701a1ee1f00bb14b0d812e0be06c01d19f11d16f17e0a90be00012e0be05215113b1150db19f0be00006211415112e00009d09f15a1361c00ed0a109209c0a21d01600620ef05b16000009d09f,
0x15c11d0a90ba17e14900009d08809f1141ee1441f01c015a1360a109209c0b00bc0bd15c1860c80d811d1b90ff00009d09f15a1360a109209c1c408916204312e1391d40971d50621141240ff11b0f80b50b00bc0bd18611400009d09f1c015a1360a217317817b0b10b50000b00bd18518500009f09d15a1360a109216209c1390970ff1d412411406212e1c40891c00b517a17e11b1d80f31780b00bd18511b00009f09d15a16212e0431c40891c01360a109209c0fd0fc1de0b517a13917e11b11d1d80f31780b00bd18513900009f09d1c40891c00c615a1360a109209c1670ed0f00fe16a1620fd01a0b517a17e11311d1961620000b60ba17a17a00009f09d08815a1360f00ed0f11c00c60a109209c16701506c08014f1841d50ce0cd03b1071ad0a61f31f209e0c20c30a00e016216200009f09d1c00c615a1360a10921671c40f10ed0f00fe16a1aa0d60dc1a414f01a0820151c400009d09f15a1360a109209c1c40fd0ff0971c400009d09f15a12e1360a109209c1c41de14406c,
0x1f401812807b1e918314f03c0ab0ac0a90ce0cd18e1131b80800621d00ed0f01ae1771dc0f907b00008b09d09f08815a1360a109209c1f407b1c01281830a90ab0181e903c18e11314f0cd0ce0a216705b0ef0f11b81d015e0ca0c81531b800008b09f09d1c00c615a1360a10920a21671141ee1f01e60df0d80f10ed0f016a0d914405b01715c0a61030ab0ba17214814b09e0dd1f41f400009f09d1141f00df1c00c615a1360d80ed1370b01ee0a109209c06c01406214f1930d90b614b0d900009d09f15a1360a20a11141e609209c0d80621bd1d41030d800009d09f08b0430df15a1360a20a11141e61ee1c00c60921671490ff0f51031081371951d50a70910d81a91ae0f808f1790d800008b09d09f0881141ee1c015a1360a109209c11311518014f0a90aa0cd0d915b1b90c80df00009f09d0880431141f01ee1c00c615a1360a109209c06c06214f1690dc0d90b00bc0bd1bd18315f0df11d0c80191bd00009f08b09d1141f01ee1c00c615a1360a109209c1440ff1490db0da1c6,
0xcf0ca0cb0c816a1c91ac1ca1570e30290dc0731ed1ee0890620b019019311d0b70b61d80f601a17502900008b09f09d08807b0c610e0ed1370910a70f10cf15c0ce19a1ca0e30731aa1960dc1ed08906211d0b01900cf00008b09f09d10e0ed0c60ac02b15418c10f06c0141c314f1c10050cf1cb0cf00008b07b0ac1370a710e0a21ec1ed1ef09c0d40bc00510f02d1941910f609510f00008b09f09d07b0c602b18c0ed1370a70f106c01406212211d13c03c1901040fe0b00c01951aa08915d0d50e51c31c300008b0ed1370a70f10e31aa1960dc1ed08906212211d0bc0ba18c18c00008b09f09d08807b0c60ed1370a70f11570ce0e31541aa19611d0dc1ed15400008b07b08809f09d0c60ed1370a719a02b0ce15702b00009f09d13609310e00008b07b0a90ac0ab0ed0f007717710e1ec1ee02b0140d41c102b00012702b03c02b00008807b09f0c90fe0f61a407a0d410e01405005110e00008b0a91ec1f011d0bc0ba18c03c00009f09d08b08816715a1360a10a209209c1c00c6,
0xed0f317814a00008808b07b0c816b09210e0a20f206205b0a601c09c0c60a90a703a11501b15213710a0150ed1011b31711440b40b11ee08918517b12e17b00009d09f14f18312211d1b903a0de03a00009f07b08808b09d0c616b09210e0f216102d09c06c01406214f1d20cd0ee08a1ca1321690ca0c81630a90a71831371220f402809710106200009d08b18011d1830ab0ac16316300008809d09f08b07b16b09216102d09c06c14f0cd0c608a1ca13218410e0140621d20ee0a21d00a616a18011d14c1be0ac0c01551690e10e00f41ab19610616900008b09f09d0a90aa15b16a00008808b09f09d09216102d09c06c14f0cd08a1131800a90aa15b08a00009210e0a200502d1d002d00008807b08b09d0c809216109c06c0140621131d21801cf0a90da1831ee12212e08a0001a616b1a600008a16b16b00008808b09f09d0c610e0f10ed0f002909409c06c11314f1800ce0cd0a90aa0a714e15b16113216a1840e30c516e16100008b08807b09f09d10e0f00ed0f10c61370a7091,
0xd60d600009f08816b09207f01c09c0090521131151bb01d0c80bf00009d08b08809f0090a808c16b09210e07f02d0ed13709407f00009d08b08807b09f0090a808c0520af16b09209c06c01d0cb0c81521bb11307f00008809f09d08b07b0520ae0af01d12211d1bb0c916a15b14e17e0ab0bf18f07f12f01d00008809f09d16b0920090ce10216102d09c14f06c00900008808b09f09d0090cb0ce15c0ab16b09210e0f20a201c05b09c14f0a601b05810a0151011021b01720a009e14d10200008809d09f08b14a0090a916a15c0cd00900009f09d14a16b09206201c09c10e0a20f205b0c614b14f18011311d00914c1c61840dc0c01ee0890ba1781961010fe0f71740090000ed0f40f317817800008b09f09d14a16b09210e0f20620a205b0a605801c09c11501b10a01510110217a15c1b00ab0a017214d09e14b00009d09f1441ee08901a17a17e14b11d0de1be17a00008809f09d16b09206201c09c10e0f20ca0c817b15714a16311311d01b14410a0151ee08910101a17a01e185,
0x6c18114409e0891730b00bd18609e00007b0d609f08808b09d1510c61360a109209c0a214f1660cb0c819a13d1570f40ac0aa0a70da18207118109e14608d08d00008807b0d60c80cb11d1241cf19e0da0f31ee0da00008b09f07b0d609d1360a109209c15114f01b0c615c0ac0a91570a01c511d12416617e03c0f60ba0f71a40890d416600007b08b08809f09d0d60a015115c0a91570c90ac13d1360a109209c14f06c01b0c61c51c61960710e51e915d0c01c10fe0f71791c500008b09d0a91510c61ee1f00d40ba1c117e00d1c10000d607b08b08809f09d15115c0a91570c90ac13d1360a109209c14f06c01b0c60a20ed0f40791c51c60710e51be15d0a00c01b21780db1ee0a000007b0d611d12407903c0f307900009f08b09d07b0d60881360a109209c0af0a805213d08c1640cb0ed0f401d01b06c06a1510be1241f00891c60f30db1b415100009f08b09d07b08816b09210e0f20090af0a805208c07f01c09c0bf1521370cb0ed0f401d01b01506a1510be1011240891b61c6,
0x3415b1e70cc0711cc1c70d30a100009f09d08b0050a41360a71a615c10e0ab0ac0a90a21611d010d02511d16815c0000a40051a610e0a21610f105b16100007b0d61360050a410e0a218f1680950ee07a1680000d607b0a413600509607a07a00008b13607b0d60a40050ac13d1a610e0a20a90ab0ed02d1d005b0250ef18f15811d1ec1ef1780bc11d0000880d609f09d08b0050a413607b0ca0cb0c813d0af0c61a615710e0a70a20940ed1d010d0251c90a70001360a410e1370940940001360050050001360a40a400009f09d1360a10920aa13600008809f09d09c17e1131150aa14f1bb01d0c80aa0000d608b09f09d08807b1360a109209c17e1151130ce0cd05213d1800ac0aa16a14e0ca0c81ce03a12f0aa0000880d607b09f08b09d1360a109209c0a21510c608d0ce0cd19a13d1ca0ed0f40ac09e16a15b14c0ad12211d12418017e1d406c0710b417a17210017e00009f0d608b08807b09d08d0ce13d0ac1361510c619a0f40ed0cd1ca0a109209c0a20ca0da1c918312f01b,
0x1c60a208c0dc08c00015005b0ca0520a21610ac13a0a20001240ca0c710d02d1c61c60001240ac10d0c70ca15015000019a0a212412400010e05216a19a08c0ca0ac0c71ec1ed1ef1780dc0b00bd15f19a0000ca0cd16a16a0000250880ca0ca0000250ce10d0c707b1c902500010d0ce0c70d607b19a19a0000a21360250250000a213610d10d0000a21a60a41610051d00a200002d0050a41a60a205b05b00010e0a20a20001611361a602d02d0001a60a410e10e00013d08b0ac0ac0000521611610000521a61a60000ce0d607b13d13d00008c05205200008c0880cd0cd00008c0880c70c700008c0880ce0ce00008b09d0a40880d613600509f0a715c0af0a80ae08c0a10930900a313717011610d04b00619c02f1a21a00d01051a308c00013607b0d608b09f09d0a408800515c0a808c0af13d0ae0a70a10a20940ed02d1d005b10d0250ef18a1891580ab124]
def tm_84b : ∀ v, v < 24 → (Tm 0x84b).testBit v = true → v < 5 ∨ (7 ≤ v ∧ (0x84b : Nat).testBit (v - 7) = true) := by decide
def rm_84b : ∀ v, v < 24 → (Rm 0x84b).testBit v = true → 5 ≤ v ∧ ¬ (7 ≤ v ∧ (0x84b : Nat).testBit (v - 7) = true) := by decide
def desc_84b : descOK 0x84b d_0x84b_d3 d_0x84b_d4r d_0x84b_d4k d_0x84b_d5 d_0x84b_dg = true := by decide +kernel
def cert_84b : checkRef 12 12 4095 255 571 43 (fullMask d_0x84b_fmask d_0x84b_d3 d_0x84b_d4r d_0x84b_d4k d_0x84b_d5 d_0x84b_dg) (inputs4 d_0x84b_d3 d_0x84b_d4r d_0x84b_d4k d_0x84b_d5 d_0x84b_dg) d_0x84b_chunks = true := by
  decide +kernel

def d_0x104b_fmask : Nat := 0x4004600000000000000000000000000000000000000000000000000000000000004440000000000000000000000000000000000000000000000000000000000000888412cff7bfffffffffefffffdffffbffffffffff
def d_0x104b_d3 : List Nat := [0x7,0xb,0x13,0xd,0x15,0x19,0x182,0x80402,0x184,0x80404,0x188,0x508,0x80408,0x190,0x510,0x80410]
def d_0x104b_d4r : List Nat := []
def d_0x104b_d4k : List Nat := [0xa82,0x400282,0x8882,0x100882,0x18082,0x808082,0x110082,0x500082,0xc00082,0x40602,0x22202,0x60202,0x1c02,0x5402,0x44402,0x804402,0x3802,0x7002,0x203002,0xe002,0x406002,0x2a002,0x222002,0x602002,0x54002,0x444002,0xa8002,0x70002,0x380002,0xa80002,0xa84,0x400284,0x8884,0x100884,0x18084,0x808084,0x110084,0x500084,0xc00084,0x1c04,0x5404,0x44404,0x804404,0x3804,0x7004,0x203004,0x301004,0xe004,0x406004,0x2a004,0x222004,0x602004,0x54004,0x444004,0xa8004,0x70004,0x2a0004,0xa80004,0x400288,0x8888,0x100888,0x18088,0x808088,0x500088,0xc00088,0x20308,0x11108,0x201108,0x30108,0x220108,0xa00108,0x2a08,0x402208,0x440208,0x3808,0x101808,0xa808,0x88808,0x180808,0x7008,0xe008,0x406008,0x2a008,0x602008,0x1c008,0xc04008,0xa8008,0x888008,0xe0008,0x540008,0x380008,0x700008,0xe00008,0x20310,0x201110,0x30110,0x220110,0xa00110,0xe10,0x40610,0x2a10,0x402210,0x3810,0x101810,0xa810,0x88810,0x180810,0x7010,0x203010,0xe010,0x406010,0x2a010,0x222010,0x602010,0x1c010,0xa8010,0x888010,0x150010,0xe0010,0x2a0010,0x1c0010,0x540010,0x380010,0xa80010,0x700010]
def d_0x104b_d5 : List Nat := [0x21e,0x81e,0x801e,0x2001e,0x4001e,0x40001e,0x90e,0x8010e,0x40010e,0x80080e,0x80100e,0x82000e,0x916,0x4116,0x8116,0x80116,0x100116,0x400116,0x8216,0x10216,0x200216,0x800216,0x4816,0x4906,0x40906,0x400906,0x108106,0x408106,0x480106,0x9206,0x801206,0x108206,0x90206,0x810206,0x900206,0x410406,0x810806,0x820806,0x40041a,0x481a,0x40081a,0x40801a,0x42001a,0x40090a,0x10810a,0x40810a,0x90020a,0x40840a,0x21040a,0x12040a,0x42040a,0x2480a,0x21080a,0x81080a,0x42080a,0x82080a,0x40900a,0x42100a,0x82100a,0x92000a,0x4912,0x40912,0x400912,0x48112,0x108112,0x408112,0x480112,0x9212,0x81212,0x84212,0x204212,0x108212,0x208212,0x90212,0x210212,0x208412,0x204812,0x210812,0x410812,0x810812,0x420812,0x820812,0x409012,0x421012,0x481012,0x248012,0x490012,0x421c,0x821c,0x20021c,0x80021c,0x40090c,0x10810c,0x40810c,0x10820c,0x21020c,0x81020c,0x90020c,0x10840c,0x20840c,0x40840c,0x21040c,0x12040c,0x42040c,0x20480c,0x81080c,0x42080c,0x40900c,0x42100c,0x82100c,0x92000c,0x4914,0x40914,0x400914,0x48114,0x408114,0x480114,0x9214,0x801214,0x84214,0x104214,0x204214,0x108214,0x208214,0x90214,0x210214,0x810214,0x900214,0x208414,0x408414,0x210814,0x20498,0x200498,0x21098,0x41098,0x24098,0x204098,0x240098,0x9218,0x204218,0x208218,0x408418,0x410418,0x420418,0x420818,0x421018]
def d_0x104b_dg : List Nat := [0x108251c,0x208251a,0x3082496,0x3002596,0x408248e,0x408218e,0x408058e,0x400258e,0x708241d,0x708240f,0x808201f,0xa00209f,0xd080599,0xd080595,0xd08058d,0xd080593,0xd08058b,0xd080587,0x1300219d,0x1300219b,0x13002197]
def d_0x104b_chunks : List Nat := [
0x15d16c0c90bd1a11c70da1c300005805104505404f02c02501d06202708507506d04701301101008b02302106f06c02201b01900e01400f05f05e01503403101a09806105b01f09903302f01211119e0c91a10da1c31c41c710d0f31760b40b70b915716c0b117600004201109d0891c009417a00000509806305a04407106a03009c02f00303602e02607e02708107804f08502c01d05404e01e09d09700705504d0251bf07304a07006b0290990580510450870a509414a0ec09e1b31041061a21a30c913e0aa0ad17a1721111a200004201108906f06801e09d09906305a02e04404b04903507106a03009c1c01650ec1530a611a1b308700007306804209d08509904403503306f06a02007106b03102301404904502109a09809c1661bb09e10f1161531b40f30f41b815300005c05900409c0050a50941a80a208d0000011bf09d09d00004101000408808d0901bf1bf00008608709c09c00008508709b08500008408709909900008508609a09a000084086098098000084085097097,
0xa00c718b1a40df1a400008307606705404f06105b01f08505805104507506d06205d02909904701301101008b05f05e01503503302307106c0320980cd17219e19f1110da1711c70b90bc15d1a200002c02502101d00707e07a0290970c90c714817200009a09808306900207406704d06305a07106a03009c07d0761bf02f00303602e02604b04903507006b09905805104505404f01f08502c02502101d00707e07a02909712914a0cd0c60cc1a208d0ec1761b30ab0ac0a910410611a17211119e0c90c714817600008207705a06304b06606505807106a03009c08107804f08502f02e00310811e1211b31a30e80951a200005e00c06308007d08207705a07103006f02f00303602e02607006a02802c02b02406b09902301404904502109a09809c1a20ea0ec11b1081b314d1041061b20fb1761c314c0f30f41b817600005104d00f00e00a0090070021bf05404e01e09d09707106c03209806101f09902c02501d06303306205b02708504701301101008b07506d05f0aa0b30a713e,
0xcc0da1c31c716f1c300008307606900207406704f06105b01f08505404e01e09d09705805104507506d05504d0251bf06205d02909904701301101008b05e01506305f03307106c03209814d0cd0c60cc17919e19f13e1110da0ad1711c70b90bd15d0bd00002c02502101d00706205b02708507506d04701301101008b06406103e09905e01506305f03307106c0320980c90c71a10da1c41c716f11b0fb1790b90bd15d17900004003f03603a03900607106b03109c09808509a0970990140120090c20b015a1240ee0fb00002708509907c07901903a03900601a01703b03800809d09707206e03d1721370b60b013b13c0dc11b00007106a03009806105c02009906305f03315616f0bd16f00006b00806f06801e09d09702101d00713d13f0c714d00002c02507d07602101d0071bf04404b04903507106a0300980ab0ac0a91a21a409e0c11561a200006900207406704d0c60cc1a21a200007304206b06800809d09704402101d00707106a03009a06105c02008506506304b14013d,
0x7b03209a06205d02908505f05e0150a90aa0a70c50e80ef1a71c410710410611a08d16b1361030ea1110c90ca0c70d81911a60d41910000951a20c500006906706b06800809d0970090070021bf0c50c608e13d0a70c600002e00308207705a06304b06606505807506d05f04701301101008b0350231bf03302f01200900706906700206b06800809d0971760bd0ec0e808d09510811e1211181c21c50f91a20a70b115d0c50c613d1c500006b06800809d09700707d07601d1bf01f09c08509a07f07a03109904904502117913d14d0c70ac17c17511015d00008307607406704d08107804f0850cd0cc1a31790001bf09d09c09808509a09709908e1241a200002d00409c06302f00303602e02604c04005e05a00c0090070021bf01f09902c02501d06205b02708507306804209d09704404b04903507106a03009a1a710710410611a11d08d0ea1a20bd0a708e1360c91a11c316f09e1400a00dd18b0bd00001300408a1bf09d1c108f16f00007406704d07506d05f04701301101008b,
0x9c02f02e0031040951a70e809500002e07705a06306605806b00805104d00702507d07601d1bf05401f08107804502107e02907f07a03109902c02b02404b04905304f01808504701301101008b07306804209d09707c07901903503302308208006506105c02009a1710ec08d10811e12117913d14d0c70c80ab0ac19e1a31101731751190bc0c119c1c61400d10f90e01870d100003002d00409c06303602e02604b04908205e05a00c06604701301101008b08307607406704d07506d05f08107f05609a06105b01f0850350330231a710710611a08d1030ea0fa1021c41c61710cd0cc0da19219f0d817100006b06800809d09702104d00702c02507d07601d1bf03503302305404f01f08507f07b03209805805104505f05e01506205d02909913d14d0c70c80ab0ac0bc19e15e1110b917117100004d0090021bf06d06901203002d00409c04701301101008b06302f00303602e02604b04905404f01f09909708308207505a00c05805104502c02507d07602101d00703503302307f,
0x1ae0c90c71830d41c40f11250960eb00004b04903503302309a09809c0fd0f91b80f900002101402402307106b03109901809c08509a03302f01206e06d01c04701301101008b10f11417417b0b10d71c717b00007002805705503f03a03900604704204108c07306c04604903504c04b04004401b01900e06f06a03c03700b01402402301c07206e03d01a08509706b09c09909802101d00705205100f05405002009a1b214a11c09e0b01c91ca1780fd0ff0a00b41b11aa12810f1140dc13a14c0c70f21860ff00006b06800809d02105104d00707d07601d1bf09809a09708509909c07506d05f13d14d0c70c80ac0ce1c51291ba1180ce00009909c07506d05f02201f00d06f06a02008500f00e00a0d11ba1180f51991a50ce0ce00002101402407f07a03104b04901301101008b06809d09704704204108c07306c04603503302306e06d01c04401b01900e05405002009a01a09c09909805805104510f1141750bc0c11c61b61401c91780f90f80a00b418614b0f50f500003002d004,
0x9909c03302304404b04903507106a0300980bd1ba1161a409e0c11561a400008307607406704d09909c03302302c02501d04a04302708504b04903501300408a08107f05609a04406606505804704204108c0cd0cc1050bd1ba11612f0c91a00a00dd1c119209e1011c91a000006105b01f08507506d05f01301101008b07d07601d1bf03503302307f09a09707106a03009806506304b04404704204108c19f0da1c41c71260ac0bc12f1560df09e1ca12f00001f09c08509a09709903302f01202302101407106b0310981361260b10f315a12600007406609909c04701301101008b08107f05609a07506d05f03503302306105b01f0850d10fa1021ba1c41921160da0d819f10500002f00303602608207700c06305a02e0090690021bf07606704d07b07806505807507406608307c06e02201f00d02c02502101d00706205b02705f05e04701301101008b01501400f09c09808509a0970990ec0e80eb08d1a21081051070a70a80ce0cd0cc17919a17e1211231ba0ff0fc17b0f917c,
0xaf0a80ae0c515f1420c500004b04903503302308509909c11a1161ba11a00006101f02c01d1bf08506205b02709905504d02507506d08107804f09704701301101008b08307606705e01506305f03307106c03209a14219f1360ab13716e0cb0be1461c70cd0d40d919014200007d07602100706202708507a09a09808104f02c02501d1bf01401200906605206105b01f09904701301101008b07b07800d09705f05e0150c90ca0c71a113712d1460ab0ee0d516c1c61420b914200004a04302704704204108c02c02501d1bf04401f08509909707106a03009a04b04903516d1ca0ab0a013618b0dd16d00007406604701301101008b08107f05609807506d05f03503302306105b01f0990fa1021c21c615f1160be0bc16c15f00006b06800809d09702100707d07601d1bf07506d09c04701301101008b03503302402302201f00d08507f07b03209801400f01c01b05f05e01506005d01a0991a013d14d0c70ac1a40d10fa1ba1c41c61160d20bc0ba19915e10d1120b91701a4000085,
0x4701301101008b09a09807506e06d01506305f03303000403202d00b09c00504402a02605e05a00c01f08509902101d00702402301c01a01700809d0971c21c41c61b80be0bb1381131171a71a90a50a60e90ea1871360c70d613b13b00002c02501d1bf02806205d02909c09804904502103502306305f03304209d08509909706105c02009a0440ab0bc15415812709e0f40d80d91331870a018700006109706005b01809902c0251bf05f05e01c01b01502201f00d08507d07601d16c13816a0ab0d41121990ca17213800009d0690670021bf08e0c60a808e00003002d00406303602e02608207705e05a00c02105104d00900700209702c02507d01d04400f00e00a06205b02702201f00d0830760671bf07c07901908509c04804301809901c01b0150eb1a710710608d0ed0ea11a0c50a90aa0a713616f0c90ca09e0b31a11670d50af0b60bd1911ba16911208d0000bd1c316d0bd00008107804f07b09a09809706605e05214612e0d50d500008307606900207406704d1bf1a4,
0x2304701301101008b06105b01f09907506d05f12413b0ef0ee08d1c80c719818e0ab0d81211c716c0be1c800009909706801e02c02501d06105b01f08508206504704204108c04404b0351bf09d07f07a03109806f06a02009a08007d0491361970ab0cb15819f0e01901ca1c809e0c108f15b1880fe1c800003002d05c05900409c04404c04b08207705a00c04a04302709703e03801e08507f07a03109804003f03603503302307106c03209a04701301101008b05f05e0150a616f1a71a809e11d0ed0ea14419615b0de0bc1901c70d419000007506d05f04408509909c1581180a61bd1580000050a508d08d00009909c06f06801e08507506d05f1bb19711815800008104f07e07802709705504d0251461450cb0cb00008307607406704d08107804f0970cd0cc14613800007d07601d0ca17219800005401f07d07602101d00706505807506609908107804f09708207705a07406704d07306804208507106b03109a04b04903513616b0ca0c71211231391461080cc19818e0dd121,
0x4d1bf01e09d09702101d00708509909c0440af0a80ae1381c80a916b0951320c71451bb1bd0a616b00006d06901401200906b06800808510c10b19514500009809a05404f02f02e00302c02507d07602101d00707e02707809708509c07506d01400f06105b02201f00d09905f05e01512408d13616b0e80c90ca0c714513907b1bb18e0be0b716c16711316b00004701301101008b06d06901401200903503302307106b03109a1c61c70ef0ee0d818e18e00004408006505805704c05c05900409c03e03801e09d09900f00e00a08207705e05a00c04003f03607f07b0320980a612211f16f1a81630b30ed0ea0c215e07b00009c09808509a09709902f02e0031971241c80e81c800006f06801e06d06901208509909c04409510919710c1bb1bd0a619700002100702c02501d1bf0c71981090ab1090000050a509509500000809705404e01e09d00a00900605805104508509909c1301641091111bc10900009c09808509706901401200902100707106b03109a02c02501d1bf035033,
0x9a09902f02e00307306804209d0970441240e80f014007009e0a616f14000004406506304b05605007106a03009a07206903907507406606405903709c0a00df18a18b0f01021ad0f000004704204108c04804301808504403a01903f03d02b07006a0280971ca19b09e0d00db14707000004d0090021bf06f06805404e09c09807506607407205706e02101d00702f02e00306105b03e01e09d01501402201f00d09905205100f03b03801a01700803d03a01902402301c04701301101008b09708506d06901204b04903507106a03009a0a90aa0a71651321641241231201150c70e816c16316918e0b716710e1941930d00d61c41b70ef0dd18b19400008208006505804505205104801804604300d03d03a01901501400f09d0980970991380c41c811110e1691680b50b71b616900003b03801a01700808507206e03d1941930dc1c800006d06901401200906f01e06b06800809d09902101d0071bf10c10b1651620a91bb00008509909c0441bb1bd0a61bd000083076069002074067,
0x6804209d02201f00d08504404b04903506a06205c02807106c03209906606505805e05605003009804701301101008b05205107505f06e06d01c01501400f06005d01a09a1181171131651a71a90ab0ac0a60e90ea19816619909e0c11561541770c30b91551c61c70f20f80da0d70d218c0c300006305a02f02e00308509a06105b01f09c07506d05f06f06801e09d09902c02507d07601d1bf0ec0e80f917c1b01181650ab0ac17218b00009906b06800809d09707505f06e06d01c02c0251bf02101d05104d00705404f07407205703e03801e08504406504b06305a02f02e00306105b01f09c13514d13d1181150ab0c70c819f19e1201961401110700a00df18b0ec0e80f91b019e00005605007106a03009a07506607407205706405903709c18a18b1021001ad18b00004405805104505c05900409c01a01703b03800809d09906305a02e02402301c03a00604003902f04701301101008b07106a03009807506d05f0a61111a81601610ec0ba0b00b21c61560fa11100009c098085,
0x6005b01809905f05e01509f0cd0cc1c00a10a20931bd16b17c1651321150c713010d0b219d1c41c70590791310dc13c0b116716a0b90b100003302f01203a03900607106a0300980b10b01560b100007c07901901c01b01507106a03009802201f00d09903302f0120b60b81561670b107900007505f06e06d01c06005b0180850da0d719d19d00007505f06e06d01c06005901609c0fa0f81ac05900005504d0251bf05404e08107804f07407205703e03801e09d09903a00604003902f03f03d02b07106a03009807f07a03109703503302304701301101008b1980ad1641461201630b00b20bf1561491570d81c40b200002c02507d07601d1bf06105b07506d05f04701301101008b03503302401c07106b03109801200902302101401f09c08509a0ab0ac19819f0da1c41c70bc0ba15715a0ee0f317c17c00007505f06e01c06d06901206105b01f09c03403101a0980230210140fa0f80ef1b01570f315700006303306f01e00402d00b09c02c02507d07601d1bf02a02605a00c073,
0x6a02006f06c02209a01b01900e0f70f618818f0cf18f00001a01702101d05100709006900206704d1bf06d01c06e03d08e09809a04e09f08509704701301101008b03b03800809d09901401200907407205707106b03109c1301600c70c81c70a80ae0bb0c01241341c61610ee1201b40d200001400f08e09009f04701301101008b02402301c01b01506f06c02209a1c70d219d14d0ba1c60f70f618f1c700004701301101008b02402301c01b01506f06c0220981c41c70f70f60ba0b815c1c700000509f09008e17c09317a0a208d19e17c0000010090690670021bf06b00809f09a09702101d00709008e06f06801e09d0980a10911a20a70a814f12c0e217c15117c00009f09008e17a08d19400004201109d08900109f08e0901c00a10931bd16b19419e0b119e00009009f08e08e00000109009f09f0000410100040880901be09309000008307607406704d04208900100506f06801e06d01c02101d00701400f04701301101008b01708507206e03d03b03800809d09702201f00d,
0x18514d13d0ac0c10c70c815b1800e209200008307607406704d09008107804f08e09a0cd0cc18518500009f00517c18209317a1ab0a21ab00000100906900206b00809f09702105100708307406704d06f06801e09d09805404f01f08e09a02c02507d07601d1bf0900a10911a20a70a814f12c0e20e30cd0cc1511820ab0ac17218200003503302401c02301403000403402d0160440510090021bf08e09c09809a06704d05401e04e09d08509909702101d00709007407205709f0931941bd11611410f1a71ab0a60d20a90aa0a71240d315315c0cc13e1340c71201c81ab00002101d00709001a01700809f08501400f04701301101008b02402301c01b01506f06c02209818f0c718e1930b70d61c40f70f615c15c0000830760671bf08e02101d00709006e01c07506d05f06005b0180990af13818f0c718e0bb0be16a0d300005404f05104d00709001a01700809f08504701301101008b01c01b01501400f02201f00d08e0971430c819318f1c41c60d30b714118f00002402301c015,
0x19419d19e1141c20000091bf08e09c09809a09906700206d06901204701301101008b01406f06801e09d09702101d00709002402301c01a01700809f0851b90a90a71240e10ef0931c21c41c619419e11410f16a13f0c70d61930d600006e01c07506d05f06005b0180990bb0be16a16a0000830761bf08509706700206901204701301101008b09a09809c08e09009f02402302101406e06d01c01a01700809d0990940af0a81240e10ef0931c21c61b913b19411410f0bb1601b900006b06809709f05104d00709002c02507d07601d1bf02101401a01700809d09904701301101008b02402301c13d14d0c70c80ab0ac0a009319419e1bd11410f0591601c60ba09400000108307607406704d05404e01e09f09a02c02502101d00707e07a0290980a10e70e61800e40e21590a000000501108900108307408e04400906906700204206b06800809d09707d0761bf04b04903505104d09007f07a03109805404e01e09f09a02101d0070a20a31c00a40940e70e10e60921a20a00a70a812b,
0x6305a02f02e00306101f02401c0230140090690670021bf06005b01809c09f08509701a01700809d09902101d00709019d17d18209317a0a208d0ec0e80f91bd1b01a211410f0a70a81af1301600c71c719d00000906906700206b06800809d09709f02105104d00709002c02507d07601d1bf17d0590e11a20a70a813d14d0c70c80ab0ac0a017d00000508e06305a02f02e00306105b01f09c0210140090070690670021bf01a01700809d09909009f04701301101008b02402301c09317a0a208d0ec0e80f91bd1b01a211410f0a70a805916014d1c60ba05900000509f09006305a02f02e00306101f05b08e09c08509a02402301c07506d05f04701301101008b18509317a0a208d0ec0e80f91bd1b017d1140da0591c417d00008307606900207406704d0e70e10e618518500008307607406704d1ab0920d61c219d0e70e618519d00002402301c08e04701301101008b09319419e1bd11405919d1c419d00006700206d06901204701301101008b08e02402301c0e10ef0931c21c4,
0x9d02c02501d09006901206205c02809a04701301101008b07506d05f0cd0cc1380e81a71a90a60e90ea16609e0c30a90aa0a713e12408f0c90ef1891c40da1c400006b06800809d09909008e0230210141620c310f0c300002f02e00309f0090070021bf06b06800809d09908e0900230210140e81a20a716218b10f0e800000507506d06303305f05e01508307606702f02e00309f0090070021bf06b06800809d09908e09002302101418209317a0a208d1bd1181171131b80cd1381530e81a20a716218b10f18200006a03007109c09804407304204b04903506f06801e09d0991b314e0a61660c116515315300008307606900207406704d1bf09008e0af0a80ae13813800006900207406709902302f02e00306800808506a03006b03107106c03205104d09004401401200902a02605e05a00c05404f01f08e09704701301101008b09a09809c02101d0071bf09f07506d05f1290a80ae16b12410f0e81951b31b41b50c70c80a60ee0e90ea1431c41c61b80a91870be1b800000508e,
0x1981810e40e50e215915900008307606900207406704d1bf08107804f0980e70e61850a00af0a80ae15218500006b06800809d09709f02105104d00709002c02507d07601d1bf13f13d14d0c70c80ab0ac0a00a000002105104d0071bf06f06809f09705404e01e09d09807d07609002c02501d07e07802708e09a0a90aa13f1500c90ca0e418413f00000108304201108908207705a00906906700207808e09c08509a06b06800809d09709f05104d00709002c02507d07601d1bf19d1820ef0a10e70e11851c01a21080a70a817e13d14d0ca0c80ab0ac0a017e00000507506303305f05e01500207406709c09809a02402301406901206b06809f08504701301101008b05104d09006e06d01c05404f01f08e09701a01700809d09902101d0071bf09317a0a208d1bd1181171131c41350a80ae16b12411410f0ef1951c60c70c80bb1431600a90ef00008307607406703000403202d00b02a02605e05a00c07306804204402105104d00900700205404e01e09c09808509709908e09f1bf,
0x5704c03a03900617e09509308509909c0cc1381bb1621140a90aa13e1340c71c811f10a1bc16200001401200917e1bd10b01400006d06901217e1bd10c06d0000930951bd1bd00007a09317a17e0a209509500000517a0a20a200009f07a09317a17a00007a09309300000108e08307406706b00805104d05404e09f09a06f06801e09d09802100709002c02507d07601d1bf07e07a0290970a109118512c0cd0cc1380e514f0e20e31801510c90c70ab0ac14807a00005104d1bf06f06809805404e01e09f09d09707d07602c02502101d00709007e07a02909a0a90aa15115013e0e40e50c90c718d0e500009d0980830760690020740671bf06b06800809f09a02101d05104d00709005404f01f08e09712c0af0a80ae12a0a915017f0c70c814312c00002c0251bf00809f09d09a09802101d05104d00709005404f01f08e0971590ab15012a0c70c814312a00002101d05104d00705404e01e09d0980e20e315015000009006f06801e09f09a02c02507d07602101d00707e07a029098,
0x9509308509909c05810a1bc09500003a03900617e16110a10a00005805704c13416111f05800003b03800801d09501409d09903d16116100007206e03d06d01a0c003d00001a0170080951bd01409d09901d16001a00002101d0071bf01f0a901d00002402301c1bd0a21141bd00004e05109509f09d0850990970ae13413400005404f01f08e0ae0c705109706914301f00008e07a0930a209f09017a06d16b0a200007406704d1bf06d0ae0ae0000690670021bf06d0a806900005104d0070901450c805100002101d0070901450c70c700006806d09509f09d08509909716213506d0000951bd17e09f16214514500007406706b06800806d02402301c1bd05104d1bf05401e04e09d09702101d00709001409f058]
def tm_104b : ∀ v, v < 24 → (Tm 0x104b).testBit v = true → v < 5 ∨ (7 ≤ v ∧ (0x104b : Nat).testBit (v - 7) = true) := by decide
def rm_104b : ∀ v, v < 24 → (Rm 0x104b).testBit v = true → 5 ≤ v ∧ ¬ (7 ≤ v ∧ (0x104b : Nat).testBit (v - 7) = true) := by decide
def desc_104b : descOK 0x104b d_0x104b_d3 d_0x104b_d4r d_0x104b_d4k d_0x104b_d5 d_0x104b_dg = true := by decide +kernel
def cert_104b : checkRef 12 12 4095 255 185 97 (fullMask d_0x104b_fmask d_0x104b_d3 d_0x104b_d4r d_0x104b_d4k d_0x104b_d5 d_0x104b_dg) (inputs4 d_0x104b_d3 d_0x104b_d4r d_0x104b_d4k d_0x104b_d5 d_0x104b_dg) d_0x104b_chunks = true := by
  decide +kernel

def d_0x204b_fmask : Nat := 0x10011001156000000000000000000000000000000000000000000000000000000000008008c00000000000000000000000000000000000000000000000000000000080088888120fffbffffffffffffeffdffffbffffffffff
def d_0x204b_d3 : List Nat := [0x7,0xb,0x13,0xd,0x15,0x19,0x182,0x100082,0x184,0x100084,0x504,0x188,0x100088,0x508,0x510]
def d_0x204b_d4r : List Nat := []
def d_0x204b_d4k : List Nat := [0xa82,0x400282,0x8882,0x18082,0x808082,0xc00082,0x40602,0x2a02,0x22202,0x60202,0x1c02,0x80c02,0x5402,0x44402,0x804402,0xc0402,0x880402,0x3802,0x7002,0x203002,0xe002,0x406002,0x2a002,0x222002,0x602002,0x54002,0x444002,0xa8002,0xe0002,0x2a0002,0xa80002,0xa84,0x400284,0x8884,0x18084,0x808084,0xc00084,0x20304,0x11104,0x201104,0x30104,0x220104,0xa00104,0x40604,0x2a04,0x22204,0x402204,0x440204,0x1c04,0x80c04,0x5404,0x44404,0x804404,0xc0404,0x880404,0x3804,0x101804,0xa804,0x180804,0x7004,0x203004,0xe004,0x406004,0x2a004,0x222004,0x602004,0x80c004,0x54004,0x444004,0xc04004,0xa8004,0x150004,0xe0004,0x2a0004,0x1c0004,0x540004,0x380004,0xa80004,0x700004,0x20308,0x11108,0x201108,0x30108,0x220108,0xa00108,0xe08,0x40608,0x2a08,0x22208,0x402208,0x1c08,0x80c08,0x5408,0x44408,0x804408,0xc0408,0x880408,0x3808,0x101808,0xa808,0x88808,0x180808,0x7008,0x203008,0x15008,0x111008,0x301008,0xe008,0x406008,0x2a008,0x222008,0x602008,0x1c008,0x80c008,0x54008,0xc04008,0x38008,0xa8008,0x888008,0x70008,0x150008,0xe0008,0x2a0008,0x1c0008,0x540008,0x380008,0xa80008,0x700008,0xc00090,0x20310,0x201110,0x30110,0x220110,0xa00110,0xe10,0x40610,0x2a10,0x22210,0x402210,0x60210,0x440210,0x1c10,0x80c10,0x5410,0x44410,0x804410,0xc0410,0x880410,0x3810,0x101810,0xa810,0x180810,0x7010,0x203010,0x111010,0x301010,0xe010,0x406010,0x2a010,0x222010,0x602010,0x1c010,0x80c010,0xc04010,0xa8010,0x888010,0x70010,0x150010,0xe0010,0x2a0010,0x1c0010,0x540010,0x380010,0xa80010,0x700010,0xe00010]
def d_0x204b_d5 : List Nat := [0x9e,0x11e,0x21e,0x81e,0x101e,0x801e,0x2001e,0x20001e,0x40001e,0x80001e,0x120e,0x480e,0x1080e,0x20080e,0x40080e,0x80080e,0x900e,0x40100e,0x80100e,0x916,0x40116,0x400116,0x1216,0x4216,0x80216,0x200216,0x9016,0x21016,0x401016,0x801016,0x4906,0x40906,0x400906,0x104106,0x108106,0x408106,0x9206,0x81206,0x801206,0x104206,0x204206,0x108206,0x208206,0x900206,0x108406,0x408406,0x120406,0x204806,0x210806,0x410806,0x810806,0x820806,0x240806,0x409006,0x421006,0x821006,0x841006,0x920006,0x91a,0x411a,0x811a,0x8011a,0x40011a,0x121a,0x421a,0x821a,0x20021a,0x481a,0x20081a,0x40081a,0x80081a,0x901a,0x40101a,0x80101a,0x4801a,0x20801a,0x81001a,0x490a,0x4090a,0x40090a,0x10410a,0x10810a,0x40810a,0x48010a,0x920a,0x8120a,0x80120a,0x8420a,0x10420a,0x20820a,0x81020a,0x90020a,0x20840a,0x41040a,0x2480a,0x20480a,0x21080a,0x41080a,0x81080a,0x42080a,0x82080a,0x84080a,0x4900a,0x40900a,0x42100a,0x82100a,0x84100a,0x48100a,0x92000a,0x4912,0x40912,0x400912,0x84112,0x104112,0x48112,0x108112,0x408112,0x480112,0x9212,0x801212,0x204212,0x208212,0x810212,0x900212,0x210812,0x410812,0x810812,0x240812,0x49012,0x409012,0x421012,0x841012,0x481012,0x109c,0x409c,0x8009c,0x20009c,0x821c,0x80081c,0x40101c,0x80101c,0x84001c,0x48001c,0x2048c,0x20048c,0x2108c,0x4108c,0x8108c,0x2408c,0x20408c,0x24008c,0x920c,0x80120c,0x8420c,0x20420c,0x81020c,0x20840c,0x40840c,0x21040c,0x41040c,0x42040c,0x20480c,0x21080c,0x41080c,0x81080c,0x42080c,0x82080c,0x4900c,0x40900c,0x42100c,0x82100c,0x84100c,0x48100c,0x20494,0x200494,0x21094,0x41094,0x81094,0x24094,0x84094,0x204094,0x240094,0x4914,0x40914,0x400914,0x84114,0x48114,0x408114,0x480114,0x9214,0x81214,0x801214,0x204214,0x90214,0x210214,0x810214,0x410414,0x24814,0x204814,0x210814,0x810814,0x420814,0x840814,0x409014,0x421014,0x821014,0x841014,0x248014,0x490014,0x20498,0x200498,0x21098,0x41098,0x81098,0x24098,0x84098,0x204098,0x240098,0x4918,0x40918,0x400918,0x84118,0x408118,0x480118,0x9218,0x801218,0x208218,0x90218,0x210218,0x410418,0x420418,0x210818,0x810818,0x840818,0x409018,0x421018,0x841018]
def d_0x204b_dg : List Nat := [0x110251c,0x210251a,0x210249a,0x3102496,0x3102196,0x3100596,0x3002596,0x410248e,0x410218e,0x410058e,0x400258e,0xa10209d,0xa10209b,0xa102097,0xa10208f,0xd100599,0xd100595,0xd10058d,0xd100593,0xd10058b,0xd100587,0x1400251b,0x14002517,0x1400250f]
def d_0x204b_chunks : List Nat := [
0x70090cc0cc0000650810830cb0cb00004a0630650ca0ca00004004a04b0c90c900003504804a0c80c800003d06e0720c70c700002b03d03f0c60c600005f06d0750c50c500003305f0630c40c40000230330350c30c300001c06d06e0c20c200001c0230240c10c100001505e05f0c00c000001501b01c0bf0bf00000f0140150be0be0000440790810bd0bd00003a04404b0bc0bc00001907907c0bb0bb00001903a03d0ba0ba00000e01901b0b90b900000a0440450b80b800000a00e00f0b70b700002f0390400b60b600001202f0330b50b50000090120140b40b400000603903a0b30b30000670760840b20b200001d07607d0b10b100001d02502c0b00b000000701d0210af0af0000020670690ae0ae0000020070090ad0ad0000050ac0050000050ab0ab00004c0aa04c0000010a90a90000050a80a800004c0a70a70000010a60a600004c0a50a50000010a40a40000870880a30a30000860880a20860000860870a10a10000850880a00a000008508709f09f00008508609e09e,
0xf70f700004a0630650f60f600004004a04b0f50f500003f0550570f40f400003504804a0f30f300006e07c0840f20f200003d06e0720f10f100002b03d03f0f00f000002407c07d0ef0ef00005f06d0750ee0ee00003305f0630ed0ed0000230330350ec0ec00001c06d06e0eb0eb00001c0230240ea0ea00001505e05f0e90e900001501b01c0e80e80000450500580e70e70000140210230e60e600000f0500510e50e500000f0140150e40e40000440790810e30e300003a04404b0e20e200001907907c0e10e100001903a03d0e00e000000e01901b0df0df00000a0440450de0de00000a00e00f0dd0dd0000390690720dc0dc00001206906d0db0db00001202f0330da0da0000090120140d90d900000603903a0d80d800005a0770830d70d700002e05a0630d60d600002602e0360d50d500000c05a05e0d40d400000c02602a0d30d300000302e02f0d20d20000670760840d10d100001d07607d0d00d000001d02502c0cf0cf00000701d0210ce0ce0000020670690cd0cd000002,
0x2c03503612112100006e07c08412012000002b03d03f11f11f00002407c07d11e11e00002402b02c11d11d00005f06d07511c11c00003305f06311b11b00002303303511a11a00001c06d06e11911900001c02302411811800005105e06611711700002a05105511611600001b02a02b11511500001505e05f11411400001501b01c11311300004505005811211200002104504811111100001402102311011000000f05005110f10f00000f01401510e10e00004407908110d10d00003a04404b10c10c00001907907c10b10b00001903a03d10a10a00000e01901b10910900000a04404510810800000a00e00f10710700001206906d10610600001202f03310510500000901201410410400000603903a10310300000600900a10210200005a07708310110100002e05a06310010000002602e0360ff0ff00000c05a05e0fe0fe00000c02602a0fd0fd00000302e02f0fc0fc0000660740750fb0fb0000650810830fa0fa0000580650660f90f90000570720740f80f800004b057058,
0x5f06314c14c00002303303514b14b00001c06d06e14a01c00001c02302414914900005105e06614805100002a05105514702a00001505e05f14601500001501b01c14514500004505005814404500001402102314314300000f05005114200f00000f01401514114100004407908114004400003a04404b13f03a00001907907c13e01900001903a03d13d13d00000e01901b13c00e00000a04404513b00a00000a00e00f13a13a00003906907213913900002f03904013813800001206906d13713700001202f03313613600000901201413513500000603903a13413400000600900a13313300005a07708313213200002e05a06313102e00002602e03613002600000c05a05e12f12f00000302e02f12e12e00006707608412d12d00006607407512c12c00006508108312b12b00005806506612a12a00005707207412912900004b05705812812800004a06306512712700004004a04b12612600003f05505712512500003603f04012412400004807d08112312300003504804a122122,
0xa008600817017000009e09f0a107b16f16f00009e09f0a106c16e16e00009e09f0a102216d16d00009e09f0a107a16c16c00009e09f0a106b16b16b00009e09f0a105d16a16a00009e09f0a102916916900009e09f0a101a16816800009e09f0a100d16716700009e09f0a00a10860a316616600009e09f0a00a10860a316516500009e09f0a00a10860a316416400009e09f0a00a10860a316316300009e09f0a00a10860a316216200009e09f0a00a10860a316116100009e09f0a00a10860a316016000009e09f0a00a10860a315f15f00009e09f0a00a10860a315e15e00009e09f0a00a10860a315d15d00007508308415c08300006607407515b07400006508108315a08100005806506615915900005707207415807200004b05705815704b00004a06306515606300004004a04b15515500003f05505715415400003603f04015315300004807d08115204800003504804a15103500006e07c08415007c00002407c07d14f14f00002402b02c14e14e00005f06d07514d06d000033,
0x19519500009e03207b07f19419400009e03206c07119319300009e02206c06f19219200009e03b05d06419119100009e03107a07f19019000009e02907a07e18f18f00009e02906b07018e18e00009e02905d06218d18d00009e01a05d06018c18c00009e03004f05618b18b00009e02006a06f18a18a00009e02004f05418918900009e04e07808218818800009e01f05b06118718700009e01f04e05418618600009e01805b06018518500009e01804e05318418400009e00d07807b18318300009e00d04304618218200009e00d01f02218118100009e01e06806f18018000009e01e04d05417f17f00009e01704d05317e17e00009e00806806b17d17d00009e00803803b17c17c00009e00801701a17b17b00009e0a008607b17a17a00009e0a008606c17917900009e0a008603217817800009e0a008602217717700009e0a008605b17617600009e0a008604317517500009e0a008601817417400009e0a008600d17317300009e0a008606817217200009e0a008603817117100009e,
0x9f02005c0611b91b900009f04e0780821b81b800009f02707807e1b71b700009f01f05b0611b61b600009f01804e0531b51b500009f0180430471b41b400009f00d07807b1b31b300009f00d0430461b21b200009f00d01f0221b11b100009f0420680731b01b000009f01e06806f1af1af00009f01e04d0541ae1ae00009f01704d0531ad1ad00009f00806806b1ac1ac00009f00803803b1ab1ab00009f00801701a1aa1aa00009f0a00a307e1a91a900009f0a00a30611a81a800009f0a00a303e1a71a700009f0a00a307b1a61a600009f0a00a306c1a51a500009f0a00a30221a41a400009f0a00a307a1a31a300009f0a00a306b1a21a200009f0a00a305d1a11a100009f0a00a301a1a01a000009f0a00a305b19f19f00009f0a00a301f19e19e00009f0a00a301819d19d00009f0a00a300d19c19c00009f0a00a306819b19b00009f0a00a304219a19a00009f0a00a301e19919900009f0a00a301719819800009f0a00a300819719700009e05607f08219619600009e03c07b080,
0x6f1de1de0000a002203c03e1dd1dd0000a003b05d0641dc1dc0000a002907a07e1db1db0000a002906b0701da1da0000a002905d0621d91d90000a004e0780821d81d80000a002707807e1d71d70000a001f05b0611d61d60000a001805b0601d51d50000a000d07807b1d41d40000a000d01f0221d31d30000a00420680731d21d20000a001e06806f1d11d10000a001e04d0541d00540000a001e03803e1cf1cf0000a001704d0531ce1ce0000a00170420471cd1cd0000a000806806b1cc1cc0000a000803803b1cb1cb0000a000801701a1ca1ca00009f05607f0821c905600009f04606c0731c81c800009f03c07b0801c71c700009f03207b07f1c61c600009f03206c0711c51c500009f02206c06f1c41c400009f02203c03e1c31c300009f03b07a0801c21c200009f03107a07f1c11c100009f03106b0711c01c000009f02907a07e1bf1bf00009f02906b0701be1be00009f02905d0621bd1bd00009f01a05d0601bc1bc00009f01a0310341bb1bb00009f02806a0701ba1ba000,
0xa103106b0712022020000a102907a07e2012010000a102906b0702002000000a102905d0621ff1ff0000a101a05d0601fe1fe0000a103006a0711fd1fd0000a102806a0701fc1fc0000a102805c0621fb1fb0000a102006a06f1fa1fa0000a102005c0611f91f90000a102707807e1f81f80000a101805b0601f71f70000a10180430471f61f60000a100d07807b1f51f50000a100d01f0221f41f40000a10370590641f31f30000a10160590601f21f20000a101602d0341f11f10000a100b0410461f01f00000a100b03703c1ef1ef0000a100b02d0321ee1ee0000a100405905c1ed1ed0000a100402d0301ec1ec0000a10860a30731eb1eb0000a10860a30801ea1ea0000a10860a307b1e91e90000a10860a306c1e81e80000a10860a307a1e71e70000a10860a301f1e61e60000a10860a30591e51e50000a10860a30411e41e40000a10860a30161e31e30000a10860a300b1e21e20000a004606c0731e11e10000a003c07b0801e01e00000a003206c0711df1df0000a002206c,
0x7a08022722700008603106b07122622600008602907a07e22522500008602905d06222422400008601a05d06022322300008601a03103422222200008602806a07022122100008602707807e22022000008602705b06221f21f00008602704304921e21e00008601805b06021d01800008600d07807b21c21c00008600d04304621b21b00008600d01f02221a21a00008604206807321921900008601e06806f21821800008601e03803e21721700008601704204721621600008600806806b21521500008600803803b21421400008600801701a21321300008603705906421221200008601605906021121100008601604104721021000008601602d03420f20f00008600b04104620e20e00008600b03703c20d20d00008600b02d03220c20c00008600405905c20b20b00008600402d03020a20a0000a104606c0732092090000a103c07b0802082080000a103207b07f2072070000a103206c0712062060000a102206c06f2052050000a102203c03e2042040000a103107a07f203203,
0x8624c24c00009e0a108624b24b00009e09f0a024a24a0000a303c07b08024907b0000a303206c0712480710000a302206c06f2472470000a303b07a08024607a0000a302907a07e2450290000a302905d0622440620000a303006a0712430300000a302806a0702420700000a302705b06224105b0000a30270430492402400000a301f05b06123f01f0000a300d07807b23e0780000a300d01f02223d23d0000a304206807323c0730000a301e06806f23b01e0000a301704204723a0170000a300806806b23906b0000a300803803b2380380000a300801701a23701a0000a30370590642360590000a30160590602350160000a30160410472342340000a301602d0342332330000a300b0410462322320000a300b03703c2312310000a300b02d0322302300000a300405905c22f05c0000a300402d03022e22e00008604907007322d22d00008603e06106422c22c00008603c07b08022b22b00008603207b07f22a22a00008603206c07122922900008602206c06f22822800008603b,
0x11f0b31a71a70000b00b10af0c31d91c60c01c60000a724b08a0a50a40ce0dd0cc17f1f40b10af0c31041c11f40000a724b08a0a50a42140ce17f0af0c11ca0130002132140e02140000cc0d82140d80000df0dd2132610000cd0eb0ee01804d0000ab0a60a80931ec0d209300012c11c24d04f0000d70d40d620705200015d0a504c0a409615e15e00004c09108b0a704c00008c09115d15d0000a90ab10105c0a900008b04d04f05226108b00008b04d04f05226026000008b04d04f05225f25f00008a01001101305225e08a00008a01001101305225d25d00008a01001101305225c25c00008a01001101305225b25b00008a01001101305225a25a00008a01001101305225925900008900401304f25808900008900401304f25725700008900401304f25625600008900401304f2552550000a00860a32540a30000a00860a32532530000a00860a32522520000a00860a325125100009f0a10a325025000009f0a10a324f24f00009f0a10a324e24e00009f0a10a324d24d00009e0a1,
0x2032020f211700004c0fe11411724e0fe00015d0a50a500015d0a40a400009515d15d00004c09509500009104c08c0a504c00012d15d0a512a25f07212704c1dc0ab10810c09603823100f1dc00012d15d0a508b0a725f07204c08307c24f04f0920a80520932551ec2120440d20d50f51dc25a08a13721e15f02a0ad0ae0b520e1c00e50941dc00015d0a508b0a704c24f0920522112120f10a81ec0d50d208909324d25f0ec0e81fa1e211800f02a23321f13625c1dc1b81b50bb1dc0000ce0e42051620000a50a41602020af0ec17f1f400015d0a504c00f04523201300015d0a50a72600720a32612141370de04d2090b40000ad0ae0b50b31c51dc0c01dc00012d15d0a50a726007204c0a408307c25a08a1371a704404804525622e0130261c617f0d00ce0b416011010419e0ae0b31c41dc0c01a70000a70a50a40b40b70b808d1881c80b20b400008a25a15d0a50a726004c0a423423211814102a01300525622e14b1f41c61620d01a71041602030b40b80f308d1751a700024019e,
0xb72552560a815e1000920300a72600130e70260980701251ae0ae0b31650d10cd1f50df17e0bb0b91c709800009504c15d0a415e09208d15f1ae00004c09515d0a415e0920a305613608d15f0e700009504c15d00501904423423213a0561910af0be1b11b21b31180b80b225b0891650a82610db1670b70000a40a50be0b724a0be00015d0a50a40561cc1ca0b20c21b324a0b919100015d0a40ad0ae1cc05600004c0a515d0a40fe25f08b0a71ae0ab10009204f24d0a80520930892550050440e70d50561b80b60b50ad1911cb25c11000f13314323d0b600015d0a40b20bd1d20d500015d0a409504c0a70ad0ae0b31cc1651d21c000f0f80ca1e21910e519100015d0a404c0a70920ab0a81ec0d50d225500508909315413415f21e0ad0ae0b30f50e71d21910940bd0ca1c10e700015d09504c0a40a508b0a725f0fe09624f24e15e11b11c05219b0b20ae0561b810210306b00f1e22302310d30e515313811714c25a25c0a30e80c30191e31ae1181ae0000950a820b21f0190d2211,
0x2180000a415d04c0950ab09619b0ae10806b21810c0a600f0451e20d41e51f301e25925a25c0a31050e40e80c201909c2101740f50dc20221800009504c09614314c01e07112201e00009504c0ab0960a80a609715f09b0d22530a320a00f14c1e21e50d421800004c0950ab0960a80a60730440480812530a301e1e50130d40d605206b1e220a12110202a13605b12100004c0a50950b612c12a0fe09803021515e0922180a705626001321500004c0a825504407310009321500004c0950a515d0a415e09208d0a72600132180d11880b10b21d10480d508908e2180000a515d0a409504c15e0920a708d1652150b20ce18817f2180af14f0481ca2341eb0c20e325d1fa11821800004c0950a40a515d0980b612c12a0fe00513209625525610009303009202612e0a70702601250131a208d2080d00d10e117f16517e0b10c70b91c70300000a40a51880bb17e0df0e020820800015d0a40a50a70ad0ae1651a21da0cd1040b025b17f0ee0cf21f1a200004c09515d0a40a50b612c12a0fe,
0xa80561892572530a32221971cc1911020b21451b823212904b2312220000a409504c0ab0960be0b819a1b208104b1030592220000a409504c15d1c32180ab0960a80a601904423419a2321e411925925b0151e50d70d40d60f91910af18918900009504c0a40ab0961971911021910000a515d0a40be0b816f1890b20e60ea1d122214b18900009504c15d0a42180ab0960a80a610810c1210380561970af0be13801904413401a11925925b01e0151e50d70d40d60520ee16f1220b21c31d21930c91c300004c0950a61e21d30d40e40e814b1f32222100f501e00015d0a409504c0be0af0962572530a30b804b1d20d51c70c71cd14f1451d319913812223013800004c09510c1080ab0960a80a601e00f0451e22310d30d41541e51f31210a322113514c0dc20a21e0f512100004c09501e0450ab09601913309b10625925b14c0e821020f0f512100004c0950a40a50ab0962532520191331431ce09b0540c110625d01e00009504c0ab0960a612110806b21825325213a01e1e21e50d4,
0x14c23312219919e0fc19e00025925c1130c20c51bc0480000a409504c0a82221891240a610c1d10481431d225925a25c1131e30ea0eb0e818a1920b80b90c01bc1e300015d09504c0a50a40b00b10af1bf1160fd11525f1ad24f0450c12341d224a10c0bc1ab10c0000950a415d01914f2552572530a310700f0451350d51b80ad0ae0b31d21d11c20b00c81bf1c11241240000a415d0a51071090ab1381aa0b90ba1d31c20b01031b71b81161b800015d0af0be1d313800015d0a404c0950a80a60561892550a30ab10910719706b01a0af0be14f1451d31d109713610620a25b25d0d60d20ec0c51871890000190441891890001890ab10910701a18900009504c0a80a61ed0890d40d61892180c225c25d1c311320c01614c1890000a41ca1cd0b82180000a41cc1d20b818900009504c25c25d0151130161c300009504c0a40a80a62221ed0892550d70d40050190441e20d513a16f0be0b91ca22200009504c0ab0961c322201325304413a2322220000a415d0a509504c1c32180ab096,
0x830161e50d70d40d610f2101091131150892551ec25925b25d2500441370ee0fc1391940be0b90c01ce1ca1cd1bd0721430bc0b01cf21000015d1941930b21940000b50c419f1390000a50a409504c15d10f0a619d0831e50d40d707c0160a81070521e219e0ab10a0591ef13907225326004413a0f719709d2101e40af0be10512225b16d0ea21000010708925504413a2180bb0b916f19e00009504c0a619d0831e50d40d707c0160a810710e1e222208925504413a2180bb0b916f10f00009504c0a510e10a1080591ef1f00720f72602220000a810722219d10e19d00004c0950050962550ab10700004c10710e10f24d10e00015d0a404c2221891330a81241e30ae19919e14325925c1130c219819d0fc09319d00015d0a40a50af13305413800f19e0000951331350a313300009504c15d0a40a51e30ae0b20a822218912404814313514119901608114c19e2342330b01261bf1c21160fd0c71ad19900004c0a80a61091131ed25b0d70d40ee16c2280e619900009504c0a4016234,
0x9504c0a50a415d21015e0920a72600be0bf17e1641320810510da0740b925a24b08f0ae0b50561721331430cd21b21a1d10de0f30b11900da00009504c15d0a40a515e0920a708d08e1880d508f00009504c15d0a40a515e0920a70ea0eb17f1720b10ae08d1880b900009504c0a415d0a515e0920a726005125c08a0ea0eb17f0b106d14c1722290ae0da1880da00004c0950a40bf0be21015e0ab05c0050190441ca1641331640000a40a50b90bf24a0bf00004c0950a40a515d0160be15e0920a71620fc2070bf0c017e1d51640ae0b508f25b1041191c016400009504c0a40a515d15e0920a70ea0ed17f1960b108f00025d08a11311811904d2072050ec20700004c09515d0a40160be15e0921ae0ae08f25d08a11311811904d16217d16200004c0950a40a51ae01615e0ab05c0050be0920a70bf0c01391ca1cd16413a08f1960ed25a25b14311311823d08f00009504c0a515d0a415e0920a70ab0b10bd17f0891b908f0cf11d1f808f00009504c0a515d0a40a60a810719d07c,
0x15d0af0b11111281c211100009504c25c25d11811a01623314c23300015d0a50a409504c21015e0920a70d017f0af0b10d108b0ab17e0c125d24a0ba1240e30fa2551f90190441181102341c21281240000a504c09515e0920a72600ab16c05c13208107421912400000501904421616c00009504c0a40a515e0920a70d017f08a24b0c10e117e0da00009504c15d21015e0ab0da21b05c01901610c25b11311811916f0b10b21c421b00009504c0a40a515d00515e0920a716c0ad0ae10c17f0b00b116f10e0fd1bf10c00009504c0a415e0920ce0ea21317d13304d10c00009504c15d0a40a500515e0920a708d1830b117f0ce0ea21313313a17316c00009504c0a515d0a40da21015e0920a72600ab1320810741640b917e21b08d08f1830890bb21b00009504c15d0a40a52100da13208116415e0920a726005116110e0740ad0ae0561721e11330cd0ee21b16c0ce0de17f12410c21b00016c16a0cb16c00009504c0a515d15e0920a726005107425a08a24b14c08f0ae0b51df164,
0x1914f07c05c1320510a308f14c0ae1df1de1e10c818f00004c0950a50a415e0ab0440920a70df17e0dd1240ba24a18f0c118f0000a40a509504c15e0ab0920a70df17e0dd0441240ba25600526113a0bf17f0cf18f0e925a25b1641430161181131a418f00004c09504408105c0440000a509504c15d0a415e0920a70df17e0bf0dd0ab1240c70ba0c625600526113313a18f0ad08d08e18f0000a50a726018f18e18d0cd0cb0181e107418f0000a504c09515d0a415e0920a72600ab12405c13207421608f0e20ad17c12400009504c0a50a415d15e0920a726000516c0e217c1710ad07208f12400009504c0a40a521921b21015e0920a708b0ab24b0892550e90e40e801904417e0bf0bb0ba11117f0cf1fb1161251c71110000a515d2550891070a708b0b00af11118f1f90cf1110000a40a509504c21015e0920a708b2600ab0d00d117f1240e11070892550190441111f91fa0fa12921908307205921900015d0a409504c0af0b10b02330c11ca1cd13a0bc11123423211d10e1bf111,
0x17f05c0ce0051702270d80ad0e008e17e0bb1a900009504c15d0a50a40a815e0920a708b2600d00e117f17e0b00b10c10bf24a0ba2161c71a612502a1a91a900015d0af0b10b010e0fd1bf21600015d0a40a504c0950a815e0920a70ab1660b117f0cf0ce21608f00505c12f1e910e0fd20108f00015d0a50a404c0952160a815e0920a71660b117f0ce0cf08b2600ab08f07407205c05911112812521401320110e08f00004c09515d0a40b20a815e0ab0920d517208f2560cd05613313a21c08f00015d09504c0a50a40a815e0920a71660b117f0cf0b22600ab0df17e0bb2560051112612161330e21ea0721541722200cd21600004c0a515d0950a415e0ab1660bb2560050b20920a708b1ea1711291250c61ba1ea00015d0a50a409504c0050a815e0920a71660b117f0ce0cf0b208b26000e13d11107405912812523220110e1110000a509504c0a40a815e0920a717f0cf1d117208f14e0cd05622013311100015d09504c0a50a421015e0920ab0a726021921b1110df17e0bf04418f,
0xbe0292521ce05414902900004c0950a40a50ab0511a61d410e1091330971ad10311607a02915402900009504c0a50a41a91072160a61660d71e51ed1d80ab1a31331d71aa10910a1f31c212f0740511e21a607807b0d315422113d1cd0bc0c924a1c10c010516a25b0e41d70000a52572210b30dc0f80f21842210000950a40a52531ce00e13d07b12f00004c0950a40a510e1080132322521ce1451d70000a404c0950ab1ca19710e1082321450512521a30000a515d04c0950a40ab1592532521ce00a01c1490560541d80af0971971021d80000a40a515d09504c1a910715e0920ab0a708925526008b24b08f1660d00d117f0b00af2161d71a31db11202a1a62320bf22721600009513313a01311212807b1c21540b31d71d700015d0a50a409504c15e0920a717e17f0af0b00ab08924b08f08b26010715904504b1ca1db05914e1291252171fc0f022700009504c15d0a40a515e0920a70b10bb17f17e0ea08f00004c09515d0a40a50a815e0920ab0a72601a916608f0b115904504b,
0x1c40be0bf1ca18a00015d0a409504c1a91070a325c2590f20b20b12160a62031131181191af1c40ab0be0c00891ed19f0d41a11e213a20300009504c0f22160a61a91071aa0ab0891ed0d61ec0ff0fc19f01614e06205b1332030000741590d519f00015d0950a50a41a91070a30f20b20b121619f1981ad1aa13d0be20307415918a0d51aa00009504c0a425a2590a61e50590d70d40d60ee1291921af0e611a20320300004c0951a91070a325c25a0f22160a60bf0bb08918a1e50160d70d40d60ee13d1940590b50c410319f09719f00015d0a409504c1a90891070a325a2590f20b20b12160a60741591d219b0cb10609709b05615f1b60d20db0d911a1f118a1e70ef18a00009504c2160a61a91071660d71e51ed0ab0290bf1a30740511a610e1091f20f20ef1c21d725a25c0e80c21790f20000a42280e808a0c10c21d11c20000950a40a515d0ab25f2520151a610e1091161d70540b00af1bf1a300014914301a1d700004c15d0950a40a51a92160a61660d71ed1e51071d70af0ad,
0xd50d70d40d601605114c22a07b0000a401c1491d11d100015d09504c1260f20b20b12160a61a911f0d50d41e214505101611f00009504c0a41071e51ed0740ab1d11d70d500015d09504c1260f20b20b12160a61a911925b1a10d51e207b0d30d410a11f1fb11f00015d09504c1260f20b20b12160a60511411e50d70d40ee1e71920e60d500015d0a41260f20b20b12161a910707b07204b0d51d125714914313401e05607b00015d0a41a92160f20b10b212611925d1070be0c01a10ab10a19714300f1d107b0721a100009504c0a61070892551ed19f0d41a11e213a1a100009504c0a40a61071181191af1c40ab0be0bf1ed0d41e21451411ca11900015d0a40f20b20b12161a910725925c18a2031d10741261131181191a81c40c01260000a415d09504c2160a61a91070f20b10b218a2031d10741e50d60721cf0591aa0ab0891ec0bb0bd0b30fc1261b412600015d09504c0b20b110710e18a15905119f23208910818a00009504c0a425911010e0a30a61e50d41e200f00e016119,
0x15d0920a726002a22517f0b00b10af1db2250000cf0d00ce22522500004c09515d0a40a51a91072160a60f20b10b21912532522600541d11431ce0bf0bb0890ab1d710911910a25b22210219707a0ad03a13401e0151e50d70d40fb1e71920e621600015d0a50a409504c1a90f21071910b10b22521d11ce0bb0891d71090ab24a0bf2602160a60970780151e51390d70d40d60fb19422200015d0a50a404c0951a90f21071910b10b22521d11ce0bb0890ab0540161d701510e1020780971d700015d09504c0f20b20b12160a61a91071261d107b10e1910d42221e201605119100009504c10e1e51ed15905110823219100015d04c0950b10b210e11925d25b1071d10a60d40d60520ee1e205114124d0ab1022221910970be13919322200004c0a415d10e10708925024d0bb0bd0fc1121ca0ad0be1b224d00004c0a415d1a91070f20b10b21261d12160a611f07b11310925b0891ed0bb0bd0d70d41cd0451e71ca0d90e60ad0be18107b00015d09504c1a91070f20b10b21261d12160a6,
0x23100004c09523023000009504c05c05c00004c09522e22e00009521221200009521121100009520f20f00009520e20e00009520d20d00009520c20c00009520b20b00009520a20a00004c1f21f200004c1f11f100004c1f01f000004c1ef1ef00004c1ee1ee00004c1ed1ed00004c1ec1ec00004c0951e51e500004c0951e21e20000a41cf1cf0000a50a41ce1ce0000a41cc1cc0000a41cb1cb0000a41ca1ca0000a41b01b00000a41af1af0000a50a41ad1ad0000a41ac1ac0000a41ab1ab0000a419b19b0000a419a19a0000a41981980000a41971970000a51961960000a518b18b0000a51881880000a51861860000a51841840000a41801800000a50a417f17f0000a50a417e17e0000a417d17d0000a417b17b0000a41721720000a417017000015d0b20b200015d0b10b100015d0b00b000015d0af0af00015d0ae0ae00015d0ad0ad0000a40a515d0950a72600e908a24b0da0dd0df17e0bf0c11a90ad1601430131a41231a40000a515d0a40a708d18808e0bb1a900004c0a40a5,
0x20420400008b2600951231282040ea25a25b1351431f423d1061f40002160920a708b2600bf1610dd0df1a901309511204c1a41a40001a40e925a1a40000920a708b2602160130951121230bf04c25c0c10c21fe1c412004c00021618f2160000920a708b2600130951231121f41fe12004c0000920a708b2601601701120052320a91590130000a70af0ad17f1a90d01a900008b2601430952471280722311f400015d1f415d0000950130950000950b40b400015d1c61c600004c09309300004c04f04f00009515e15e0000950a90a900009504c09b09b00009504c09a09a00009504c09909900009504c09709700009504c09609600004c09409400004c0920920000a415d0900900000a415d08e08e0000a415d08d08d0000a508b08b0000a52602600000a525f25f0000950a30a300009525325300009525225200009525125100004c25025000004c24f24f00004c24e24e0000a40a524a24a00004c09505905900004c09501601600004c09523423400004c09523223200004c095231,
0x2161fb0a80dd0df15e0920a726017e1a90e922700f0511700a90050e90001fb0a80df15e0920a717e0dd10e0fd04c0e91fe1ff1130cf25d17f0c10e90001fb0a815e0920a72600dd0df17e1a910e16000f0bf25a25b08a1431130c10c21de07401c01604c0002161071fb15e0a60d30d411204c1e510b10d0e825a25b08a24c0e512810e1ff11625f1ad0c10c20d51fb00014c06d01523223015911a10525309723d00a14905619819c0bf1280001070ab2551120920a726024b0e80e41fb22700f00e2131fb00010e04c15e0920fd0a71fb1fb0002160a60d41121f210b04c0002160ab11224b1fb0e90e41f91fe11e1fb0000a60d41ed1120000ab09224b0cf0e91fb1fb0000920a70ab11208924b08f2270e90e80e417e04c0af0ad17f08d0d018822700024b08b2601610bf17e0ea0eb1282320442272270000eb0ea1072161231282041f92310f007204b15422d0b90fa1280002160920a708b2600ab1a417e0df0e10e01610be1f41120132320ce20411200004b04422b112000123128,
0x12904500009619705613805600009621616c05c10b01614500e0a305c00015e1e50d60a805c1ec05c0000e921620510b0441e21b109615e16c0a81e505c0d61ec1b10000e90441e221620511e10b0ff0920a81071ed2550d600e13a1ee1ca0fc0af0ad0be1b11b100021620510b0ff0a60a715e22726000f0512250a904400500e2181ca0890ad08d08e0440002162050a60a715e22726000f0512250a90160192050000ff0e91e21fc0ab0920a810725516c00e01620500009619814500e0a31fc0000e92160bf1610ff09615e16c0a61e50d61ee05c10b01614500e0a30ff00009625005c10509709905c0000e90bf1612160ab2050920a81070892551ed0bb0ba00e13a0d70d61951ee0ff0fc16c01611e1201fc26024c02a0ee05b16e1340ae1cb1b10af0ff0000fb0f41fc1fc00005101525216c0000ab0e90bf1612160a60a726000f0512250a901900501611e12016c2050ea0ce24b1701a920500017f2050c10eb08a2050000050190a70a60e916c2130ce0de20524b1f90ee16c000,
0x1ec0fc0d71070e921601613911e19401f0be0bf1431ca21c00010d0ab0920a81ed1b625b0ee25d2590d61ec0fc0d72551b110e0e921600e01901c14920c21c22814c0d90ea01f13911e1940be0bf16821c00010d0920a80ab1ed0d61ec0fc1b10fd11311a0f901605b01f14e1b600010d0920a80ab1ed0d61ec0fc0d70891070e916c20c14c06325c25220e19f0f91960b50c30c41b60f900009615e0a810d2501ed2550d61ec10509709910d0000961b110e21610b10d1e51f201a01715900a25310d0001e521610b05c15e0960e90f706d14c14920c0d60d21f217713321a0ef0f321c20e0811f20000961b110e0e919706b0560af0be0971771060ea25b1770001e521610d05c0961b110e0e92592520a307415913d07320e20d1060f709708b09b1290380f700021610d10b05c15e0961b110e0e91e50160d70d604501913d20d05910309709b21c1970dc0ad0be19413813914925c1e500005c0e915e0d620c0a80961b110e2572530a313601c14905604507320e19a0f90b80bc08b1ab,
0x1507414c2291390000e90fb1391361372291390000cc0fb2161ed0a615e0a90051b111325d11e0e921a0fc1ae01f1390ad14914b1781ca0bf1390000cc1ed0a72602161200621540fb0a615e0a90051b111325d25b0ab10e0e91fd15d0d80ce21a17f14b0c316321a0000fb2161ed0a615e0a900512011e1b110e0e913314301f0fc2020ce0cc21a0cc0000fb2161ed0a615e0a90051b10fd10e0e906213314305b0fc2020ce0cc21a0620002161ed0a615e0a91b10fd0a726010e13a02a0620fb0001b110e0e921610d0ab0920fd0a81071ed2550d61b61330f90621a813613720c00e1c302a0162601ce1200fb0c21651ed00010d0920a81071b61331b10fd10e0f90620ab1ed0d61ec0d72550e925925a25c25211311a0ee02a01601914e21c17a1940b10c41a81a80001b125911325c10e0be0bf0c01bc21c00010d0920a80ab1ed0d61ec1070e916c0f920c11a14c2590f900010d0920ab0a81ed0d61070e91b625921c16c14c20c1b600021c10d0ab0920a81ed1b625b0ee25d2590d6,
0x1ed0a615e0fd0b010e0af0d10b11880ae1be1200cd1a90a70ed0eb1f717e1060c125d1f70001ed0a70a61b110e17225925a25c1131a90eb0ee17e1fe0c10ce17f1a90001720a921c25c25a1ed0a615e0ab0a70e91930b50c317f0d00ce0ea18817d17e08f1a90891a90001ed0a70a61b110e0b20ae0481880af0d017f0a90001ed0a615e0e92161391dd1322290a90fb0160051491722280b20ae0d018817200001514c2292290000a70a608d1881880001391b11ed0a615e0fd0a710e0d10cd13225d08a24a0eb0ee08f1f71fe1881060ce0ad0ae1be17f0b01320001ed0d11390a70a61ff17e0eb0f10c61320fb22b1320001ed0a72600a60e901515914c16422a1321320001b110e0be0c01bc0c60001ed0a615e0e92160a901601913d22b22b0001ed0a726007401c0161dd0001b11ed0a615e0fd0a726010e0bf0c20c117f0cf0ce1ff0ee24b1a916016900f1430c61de1dd0721ff0001b11ed0a615e0fd0a710e11325b25d1390eb0ee17e0c117f0cf0ce1ff1390001ed0a72600e9139,
0x1e80a712c08b1e80001490fe0fe0000e91b110e1ed0a60a715e0fd1bc1820cf17f0b01bd05124a0bf0c021c25d1131dd2281431491a01490000511b110e1ed0a615e0fd1820a70cf17f0b01bd1bc1a90ab0e91be0ae0480c508d17308a24a1351370ed1602280901491f923324a0000511ed0a60a70cf17f0b01821bc1b115e0fd08b26010e0e91be1791290740720591be0001ed0a72600510fb0510001821bc1a91b11ed0a615e0fd10e0cf0ce0ec20017d16025a25b1060ae1351ae0cf0001a91ed0a70a60e90af0ad0be17f08d0ec0f324b18208e0b81820001a91ed0a70a61b10e90d10cd0b30ec0f325a25b08a24b1ff1130c61bc0ad18818208e0bd1bc0000b31691a90ec25a1b125b1131dd08a1ff0c61ed0ce0a726010e1601bc00f1430c51de1bc0001ed0ce0cf1b10a615e0fd10e0b00af1691690001ed0cd0d11b10a615e0fd0ab0a710e0e921617f0b00b10af1881bd0ae1be1201f725a25b08a1ff1dd1060c30c017e1bb0f111a1950b32560051cc1431351e60b30002161b1,
0x6315520b1e82311d409710309a0830000fe1491a61e80630832320b612a08300020b2110191e80001490fe1011000931b31680000a80df15e09217e0a70df00014110717416c0a31bc0e51ce0d30d402a2242170000be0bf21717b10714b13a17b0000a80dd0df17b17b0001490fe0bf0be0ae1741bc0d30d41e80e51680e825a25b08a11b0c523018d14c14b1360b01d614b0000e50e424c0e50001490fe0bf0be18c0c525c25d11b11c23014b2471101181681680001bc0d41e80e80e418c0c525c06d01c2111e80000ae25a08a06d01c1370c51d51e80000a60a724b17e0e81740001490fe0bf0ae0b21e81741e20a60a718815e26008b17e0d010007212a12c0e12302062322091070350f52172170001490bf0ae0b214113a0050961070ab1000a822e09222512e08d18807c1740e11740001410bf0be0a31ca13a00000f14113a2511410000bf0be1e81a01bc0a81070a31ca1ce00f1e800000e1450a30a300015e0921bc0001490a60a715e2600ab10100f2152251a00000fe1491e2,
0x25d08a11b0d00a60a80971810e80152300831810000151452110150001490fe0b20ae17b1830c225c25d08a0c70d009715f0af11c11b2060d20ec1811810001490fe0b20ae17b1830c70c225d0d011c11b0d40d62060970001490fe1680a80a611b15f1411612300e808315f0001490fe0a81070a611b19710409715f19c0d20d90151451ee2230e815f0001490fe15e0921010a71881b31c708b0d010412517f0b00af1bf0d00000fe17b0ae0b21851611411ef15e0922250a708d1881a017e07c0e11831070af1ca1830000fe1491611410a60a81681071fc16c0a31ca1ce0af02a1ef2110d70d616f1ee10b11b2501ef0001490fe1610a810716c1680a61411830d21ee11b12725b2501f00d910b10a16f1ef0f00fa2241ef0001831810ef1830001490fe17b0ae0b20df1742171bc0d41850e825a25b08a11b0c523014c13620b1d41d50191850001490fe0df1741bc0d40e521717b0ae0b208323011b12725925d2320c51850d220f20a01c00a2261850001490fe1bc16810708312b232,
0x15e0920ab0a70cd08b12a1c80b808908e08e0001490fe12c18114f1d115e0920ab0a708b12a24b17d0ad0be08d1c80b808908e14f00014f1d115e0920a70e40dd24b24b00014912c0fe18116516e0be0bf13a0a60a718015e17d26008b0b00b11000ce07407212a2062090950de0f50f610722c1ca14e14f1db14f0000fe1bc1e20a813a10713a0001810a617d1800ce18000014912c11c04f24e0ab12c0001490fe0a81070a61810d30d40e518e1f125a25b08a11b11c16506d1371d10ad0be1c51c40c41101762020d21d10001490fe18111c1651371d116b1101041c40bf13a1ca23d1431d10001490fe0d30a60a80e518e0d41810e809725925c11c1f11c40be0bf0c018c1f10001490fe0e809725911c11b25c0d30a60a80e518e0d41811181101f116b0d20ec0ad0be1871c50c41f10000fe1490d30a60a80e518e0d41071810150971d121114c06d23016510012c24e0970001810b00af18e18e0001490fe01518111b11c23016514c01c2110970001490fe0b20ae17b1830c20c725c,
0x1a507417015e1ac0a60a80d30d40e520b24f1b002a2602520f801c2120ec1ce03a0e80bf23425b08a1180c11c407400014f0fe0740720952121cb2240f10dc0f80bc0c902a08918b2311020f510a1f602a00014f25f08b0720f821225f00014912a10824f24f0001490fe1740a80dd0921700a726008b09512a1700001490fe0ab08900a0920a717426008b0ba07212a1cb0951740000fe1490ab2551001010a60930e51ec0d209416014113300a0782321dc00a00012c1490fe2171cc19b1411330ab1011001a52150bf0780df0931740921a50000fe12c0ad0be08e0a81071c81a519b2170ab1680bb08921700014f14908e0d30d40a80a60e514e0f81070742120721c825f12a1c800014f0fe12c08e0d30d40a80a60e514e0f82120be0af1c41c80b82570ec13d03a0e823425b1181c800006d07425207400021121213d0ec00014914f0fe12c08e0a81070a60be0ad0af26008b24c12a0eb0db0951c81860b80ec08918b0ab0c919b0740722242231cf14e14e00014f1490fe12c0be0ad,
0xae0001610b20b20000fe07c1af0bf1611f00b50920ab1a016100014f1490fe12c1f00ab10116007c1af0bf1610a31410b52250920d119e10016c0181dc1a70b410c0ab00014912c0fe14f1af0bf1f01001c510116007c1610a316c0a61670520b521108a0eb0b500014914f0fe12c16007c1af0bf1610a316c15e19b0a601811b1ee1c50d60d225f21112a0eb1f01b008a0f30c80ca0b51871f00000fe12c16007c08e0a61e214116c0a31ca0ad16719b1980180af1af1181af00014f25925b1370eb0ee0db0180180001490fe0a613a0a80ab1000931ec1670d216700014914f0fe16015e09208e0a726008b17e12a0eb09525a1cc1ca01c08e00014914f0fe07c0050961070ab1011000a822e09208e02e0260a70d10cd26008b1f512a09516f17e0eb25b08a1041c616017f0ce16000014914f0fe0961070a80920d10050ab2561010bf0bb16f16f00014f14912c0fe0740050961070ab1011000a80df25622e0920bf0bb12e02e0d11c51881660b521507c08a04d07c00014f0fe12c217,
0xf81610ae0dc0f11841840000b21610c71610000d414f0f80f80000d414f0dc0dc0000d414f0f10f10001340b200e13d1e21e00b200013d0d10d42502120d400000e1e20a816114b1e200013420b01913400013420b13d13d00013420b00e00e0002501341340002500a80d10d420b20b0001e21bc14f0a80d10d40ae1490fe1611070b216c14b16825b0eb08323011b12725d2502320c20811d82500001071490fe16c25a25b14c11b23025b0000a81e214f0d40d11610ae20b2110e80f108a2120c50c21341d51340001e21bc0d40d40000fe0b21bc0ae16114f0d11e213a1ef0c225c08a0eb0ee0151e20000a81071070001bc0a80a80000d11bc1bc00014f0ae0b20d11880d10001610ae]
def tm_204b : ∀ v, v < 24 → (Tm 0x204b).testBit v = true → v < 5 ∨ (7 ≤ v ∧ (0x204b : Nat).testBit (v - 7) = true) := by decide
def rm_204b : ∀ v, v < 24 → (Rm 0x204b).testBit v = true → 5 ≤ v ∧ ¬ (7 ≤ v ∧ (0x204b : Nat).testBit (v - 7) = true) := by decide
def desc_204b : descOK 0x204b d_0x204b_d3 d_0x204b_d4r d_0x204b_d4k d_0x204b_d5 d_0x204b_dg = true := by decide +kernel
def cert_204b : checkRef 12 12 4095 255 925 48 (fullMask d_0x204b_fmask d_0x204b_d3 d_0x204b_d4r d_0x204b_d4k d_0x204b_d5 d_0x204b_dg) (inputs4 d_0x204b_d3 d_0x204b_d4r d_0x204b_d4k d_0x204b_d5 d_0x204b_dg) d_0x204b_chunks = true := by
  decide +kernel

def d_0x404b_fmask : Nat := 0x6000000000000000000000000000000000000000000000000000000000000004400000000000000000000000000000000000000000000000000000000080008880124ffffdffffffffffffffffffffffffffffff
def d_0x404b_d3 : List Nat := [0x7,0xb,0x13,0xd,0x15,0x19,0x182,0x202002,0x184,0x202004,0x188,0x508,0x200108,0x190,0x510,0x200110,0x202010]
def d_0x404b_d4r : List Nat := []
def d_0x404b_d4k : List Nat := [0xa82,0x400282,0x8882,0x100882,0x18082,0x808082,0x110082,0x500082,0xc00082,0x40602,0x22202,0x60202,0x1c02,0x80c02,0x5402,0x44402,0x804402,0xc0402,0x880402,0x3802,0x7002,0x15002,0x301002,0xe002,0x406002,0x2a002,0xa8002,0x70002,0xe0002,0x2a0002,0x1c0002,0x380002,0xa80002,0xa84,0x400284,0x8884,0x100884,0x18084,0x808084,0x110084,0x500084,0xc00084,0x1c04,0x80c04,0xc0404,0x880404,0x3804,0x7004,0x203004,0x15004,0x301004,0xe004,0x406004,0x2a004,0x54004,0x444004,0xa8004,0x70004,0xe0004,0x2a0004,0x1c0004,0x540004,0x380004,0xa80004,0x8888,0x100888,0x18088,0x808088,0x110088,0x500088,0xc00088,0x20308,0x11108,0x30108,0x2a08,0x402208,0x3808,0xa808,0x180808,0x7008,0xe008,0x406008,0x2a008,0x54008,0x888008,0x150008,0x540008,0xe10,0x40610,0x2a10,0x22210,0x402210,0x1c10,0x80c10,0x5410,0x44410,0x804410,0xc0410,0x880410,0xa810,0x7010,0x301010,0xe010,0x406010,0x2a010,0x1c010,0x38010,0x2a0010,0x540010,0x380010,0x700010,0xe00010]
def d_0x404b_d5 : List Nat := [0x11e,0x21e,0x1001e,0x40001e,0x80001e,0x90e,0x810e,0x820e,0x10020e,0x80020e,0x2080e,0x40080e,0x80080e,0x916,0x8116,0x80116,0x100116,0x400116,0x800216,0x40906,0x400906,0x82106,0x102106,0x84106,0x104106,0x48106,0x108106,0x408106,0x480106,0x81206,0x801206,0x204206,0x108206,0x208206,0x90206,0x810206,0x900206,0x810806,0x820806,0x840806,0x842006,0x920006,0x20081a,0x901a,0x40101a,0x20801a,0x40090a,0x10810a,0x40810a,0x920a,0x20420a,0x10820a,0x90020a,0x10840a,0x20840a,0x40840a,0x21040a,0x41040a,0x42040a,0x20480a,0x21080a,0x41080a,0x81080a,0x42080a,0x82080a,0x24080a,0x40900a,0x4912,0x40912,0x400912,0x82112,0x102112,0x84112,0x104112,0x48112,0x108112,0x408112,0x480112,0x801212,0x90212,0x900212,0x810812,0x820812,0x812012,0x842012,0x121c,0x8021c,0x20081c,0x40081c,0x901c,0x40101c,0x20801c,0x40801c,0x40810c,0x920c,0x10420c,0x20420c,0x10820c,0x20820c,0x81020c,0x90020c,0x20840c,0x40840c,0x20480c,0x21080c,0x41080c,0x81080c,0x42080c,0x40900c,0x4914,0x40914,0x400914,0x42114,0x82114,0x102114,0x104114,0x48114,0x108114,0x408114,0x480114,0x81214,0x900214,0x841014,0x812014,0x920014,0x200498,0x21098,0x81098,0x24098,0x84098,0x204098,0x240098,0x81218,0x208218,0x420818,0x409018,0x490018]
def d_0x404b_dg : List Nat := [0x120251c,0x220251a,0x3202496,0x420248e,0x420218e,0x400258e,0x720241d,0x720240f,0xa20208f,0xd000597]
def d_0x404b_chunks : List Nat := [
0x907006c01204d04b03607406e03209a08f0b00a90af0901641101260ce0cb13c0d018710110511918f0ef0f20f30e018308f00003603401406305c01609c01b01502402307107001c02200d01f09a09800f00e00a02101d00700809d08909909711010b10e19a0f70f80f908a14911f0b40cb12511000003002f00301401200907406e03209c0ef0f219e08a00005f01300408d1a809d1a909116400007206b01e09d09907107002402301c06305c01609c08f1640f910e19a08f00005d0a608b08b00009d09c09808909a09709911809609600008909706b01e09d09900506305c01609a09c01b01502402301c06f02207206d02009800f00e00a08b1a511816408f10e0a219a1a30f70f815a14f0b408f00005f05c00409c0050a50961950a208b00008909c07201e06e06b00809d0990230210141a516415d10b08f0000011a809d09d00005c01000408c08f0931a81a800008a08b09c09c00008908b09b08900008808b09909900008908a09a09a00008808a098098000088089097097,
0x15b15a00006c0021a809d09805705101f09701401200907706a05304f00706009c08907206f02209a0690610540a90af09011f1380f20d00cc16f1840da11f00008002101d00809905304f00700200f00e00a09d01f07206f02209801401200908707906a1a806009c08909a07d00d08507a0510970690610540ce0cb1250ab0a80b409014915a0f20b016f13613c0da13600001e09d08909709909806405e01f09c02101d00706201401200912614519d0cb09e0f218514500007206d02009805f01300408d06c06a0021a809d14f1a90a909109009100001a01700809906009c08909a02402301c05304f0071a804704600a04904405505001109d09706906805b14318512516f0db0ab0b512d12e0e618500000f04700a02209c09806906105401b01900e05705004a04401707707505a04e04603b04003901e09d0991041051430be0b61631601140b91621430000870021a801e09d08007902101d00708507a05107706a04f00804704600a09c09809709907606b04408903002f003014,
0x4603b04409d08909909710310f19a0f719d12516e0c91a91640d20d30a91761510ef0f20fb15719b0c21091270d200000f00e00a02302106405e01f09c01401200910410b19d12e0f219d00002d02508007902101d00708107c0290970cd0ce0cb13d11400002206409a01506906105405701e08907505a06705c03809c04103f02c07306e06506002909807706a04f1a806205505001109d0971711730d80da18d11419b0fb1551540af09e12e12e00001a02101d04f00700203f01902402301c03c03900804e04603b07707505a05605001704409d09706906806009909801401200905705101f04509c08909a05b05304712515b0cb0cc0c90b70bf15c10911412818b1401270c71420f217916e0f616e00004704600a06405f07206d02009a06208608406807507103f08307e03e0970d317d17e0a00e70df14014000006c01206305c01609c01502407107001c02302101407206f02209800f00a01b01900e01a01700809d09908f10310f19a0f70f80f909114510b13611f15a0b40b6,
0x10810e10f10c19b18c18e0e50df0d10ca11c0fc17719e10110512a1970a90f015511c00006b00809d07406e03209c06c06a0021a803403001207a08909909715d19e0a910212a19e00007006c01207707505a05605101809a0f30fe17717700001206301603f03b01902402307107001c06705c03809c04003907206b01e08907707505a06c06a00205705101f09a10b0f90f319a10710e10f19b18c18e0fe0e50ca17910b00001200900e00a02302106f02207209a02a02600c01400f01c01b01508707907306e02909806305c01609c06c06a0021a807f07b01907a0890990970d215110110410b19f1740f00f40f70d10ca15519a0a910812a10b00008906e06b00809905300900706c00207704f08507a0510971a809d08707906a07206d02009a12515d0cc0c90a90af16413c0920d117e15100007107006301601c01b01500800705f01300408d00f00e04700a06c06a0021a802201f00d09a07306d02803002f00301401200904103f02c07406e03209806705c03809c04d04b03604e,
0x1a00f01440b60bc1a10c500006c00207706a04f1a805705107606b08905a06906805b04003901e06405e01f09704e04603b06204904401109d0990a90af1381640e518f0e40e61311390b909e15e15800002507901d06c00207706a04f1a807206b01e08902a02600c04804303302e00b09c08408003702d08207c03209804c04502709904d04b0360ac0ad1a50a90af0e518e1a00f01971960fc1121581670c219600008107c02909808408004b04a04301607607304c09c02d02c0241560fc1991a01111a000001c01b01501400f06306001a09a0d70d617f17f00008707907706a04f08507a0510970d10d013c0e500007606b04409d09907406e03209804d04b0361651570c21a500005f00402d02501d00703603402106301603b07f07b01902402307001c01b01506705c03804003907206b01e07705a07507103f08707909a08408004b01401200904704600a07a08909909704804300b09c06c06a0021a802a02600c07306e0290981951a515a0ac0ad0aa11410b0fa0f80f519a107,
0x2909a06201301008e04904401108903403001204e04d04208207c0320971141240ae0e51990910b912b0df1300b61440f01800a01aa1890b20e213e18000003602402301c08408004b07406e03209804a04301609c04e04d04203403001203f03b07f07b01908307e03e0990fa0f80fc1571990c40b210710816c19900008707906c00207706a04f1a802d02502101d00707302900809d09909703702f02604704600a07406e03209a07606b04408904d04b0360b00a90af0e51960cd0cb1811250f110518318f0e018300005705101f04704600a05304f00700809d0890990971581381050cc12519600009d09c09808909a09709906c06a0021a80ca09011b0a911b00001e08908707906a1a807606b04407406e03207b04608608406809d0980970990340300121961260c50b01651570ba0c81a11640b20c500008907606b04407406e03207706a06806604d05705001e06306001a05804f0251a802a02600c06f09c01900e01c01b01509d0980970991581291651570d00c51321530ae,
0xac0ad1141a50a90af0e518e13c13b0d510a11311510516a15f0c10c100007606b04408606808407b04606405f02009702402301c06f09c08909a02a02600c18f0e70d517d1a20f817f1a01720f00d500001b01900e06906105405601705505001109d09902402301c10610d16115f0bf13b00008505108107a02709705804f02513c13b0cf13c00006b00809d09907306e02909804704600a03702f02615d1551050f11a51a500008900808707907706a00f04704600a00900607606b04405705001e09d09705804f0251a805a04e06906805b07306e02906703c03702f02a02600c04103f02c06f09c09906306001a09801b01900e18312915d0d10d01041050ff1651991801320ae0c60c71551590f10f00fb1440c51530910b60fb00002d02502101d0070cd0cb18018000007b04608608406809d09709903001203603402307406d0310980ba0c81a10911640b20fa15219900005804f0251a804603b03c03900807507103f05605001709d01b01900e06f09c09909802a02600c065060,
0x1d00707107001c06e06b00808904a04401709d00f00e00a00900607f07b01907d07a00d09911b0750aa0ab0a81640b40b50c10b00e505215815e0cb0c01871601040ff10816607500006906805b04704600a05009d09909706e06b00808905304f0071151051281870cc05200007606b04407706a04f06906805b05009d0890990971291650d01151280c100001200901500f02302101408001d08707906a1a806e00804704600a07606b04409d0990c10f20f40f50750ad0b015d19910516507500000f00e04600a00904804500d05b05304706c00206b08906f09c09907706a05101f09a02100705804f02d02501d1a802c02a01b05705202009805605001703b03a00607507103f03c03900809d0971511041050ff19c1190f60a91291440d01790cb1140ae0ac0bd14d1300b10df12b07500000809d08909909702101d0071251510cb15100002d02508007901d06c00207706a04f1a807206b01e08908407b06604d06906805b04704600a08207c03205505001109d0990360340230fb,
0xf817e0f800000805300709d09705701e05505001108905804f0251a806208107c02909906405f02009a03702d02c03603402402301c03502e01609c1250cc09212818d18a0ae0a016917d1121110fa0f819817d00006806604d04e04704600a08203203c03909703a03004204103702101d05304f00708107c02905705001e08903f03b01902d02c02401a01700809d09911310910516a15c1250b30c30cb0cc16416918d0b711115b15b00006c00207706a1a805008507a05105304f00700a00900600809d0890990970a90af1281680cc0ff12519300002100205701e05501108507a0511a807706a05300705804f02506201400f03b03a00900604704600a03c03900805b05a04e04804500d07606b04406906105407107006401f06305e01809705605001709d09908007901d01c01b01502d02c02408107e02b0890aa0ab0a816312815f1680901640d00cc0cf09e0bb1000ff0b51860e41351340da0c01391371610ce0d711119318600005304f00204704608707906a1a8049011021,
0x1a91390b113900000900706c06a00206e06b00809d0971861930f815b0c90ca12c15b00015b10415b00002101d00706e06b0080580251a807706a04f05009d0890990970cb11412c0ae0d01280f800000805300705705505804f0251a808102903702d02c02408207c03205605001708903403001207107001c04904401109907206b01e09d09704d04b0360f81041250cc12818d18a0ae16911211116a18b0b20dc15e1330c210400000f00e00a00900606e06b00809d09708707907706a04f08507a0510891040ff17e12c0d10d019110400005304f00705505008507a05101500f08707906a04804500d08906b01e09704704600a07206d02009a02302101407406e03209803403001204d04b03604904401109d0990cc18a1910d60d11901330d317e0fa0f51570b20c215e17e00000f00a00609c08907d00d08507a05109901401200908707906a01b01900e06906105406e09706306001a0981a809d02402301c07206d02009a16417d1040ff11912a1661680f20d10b60be123153092,
0x14a11609e15f0b80000860780870530090070020551a807706a04f06207f07b07201e07606b04405605001709d09908007901d06906805b05a04e03f03b01900e06305e01809703e03901108307d03d08901c01b01507511711615b0ad0b018b0ab0a812815f0901640d009e1990b81331341610ce0e60e41071061371881920d718800008007902101d00709906e06b00809d09700a00900606c00207706a04f08507a05108918b0ce0cb12512c0ff0ca0d019118b00007206b01e08707906c00207706a05501107a05105804f0251a806207107001c03b00a00900605605003c03900801b00e02d02c02401501400f08307d03d06806608508205904e04d04104a04401709d04c04502709c08909a09709907f07b01904203a03003702f02607406d0310981331260d10ca0d019912818a1910ae0a00dc1000ff18b15c1251061110d61921391131940e20e112f13a11a0b80b30f115218b00008904904401109d09904704600a06205f01300408d06405e01f09703b03a00612715e0d309e,
0x12b0e10de13e1780b20a01aa03f00007706a05304f00706e06b00809d0970d00cc12c16b00005705505001105804f0251a801806405e01f09a07107003603402101407201e06b09d08909708708607808107e02b09906202402301c06306001a09812818d18a0ae0a017817a0dc0fa0f513312911719816b09e0bf15307e00003703602d02c02403502e01609c11211119819800009c09808909a09700a00900606e06b00809d0990870860780770691641190ff15d11711617d16400006c00207706a1a809c09a03a00a00900603c03900804e04603f03b01905304f00706305e01809805008909706206906805b04904401109d0990a90af0901641191000ff15c1250b90b70cc14a12809e11515e15c00005304f0021a809d09c09809a09709904704600a00900606e06b00808902101d0070aa0ab0a80901641190b50ff0b80e51860520c11871580cb18700008708607807706911711618618600008707906a1a807f07b01906305e01809807807706906205505001109d0990b00b80c1,
0x6e00807606b04409d09908707906a00a00900604f0251a804e06906805b06703c06506002909805a05804102a02600c05701f08507a05109a04804300b09c08408004b16407e11610d11512915d1650d10ff16d0660ae0c60c70f41591540fd0f017917c1970fc15d00001500f02302101404804300b09c05705101f09a05b0530470f40f51971790f60f400005705001e09d04b03608508205907107001c04904401104704600a06806604d09a0970891320c21301410dc1890d30e31a206600005705001e09d02d02501d1a804d04b03608102908508205904204103708307c03c09704e04603b07107001c02c01b01301101008e00d09c08909a06202a02600c06505f02809803f1320ac0c213d1410e113f0b91300dc0d91aa16d09e0f015016d00005605001709d09706305e01809a02402301c06201301101008e1301780bf0a01aa13000005804f0251a805b05a04e08102903c03900809d04203704103f02c08207c03209706305e01809a03403001206201301101008e0ae0c613d,
0x5d09a09806209c07101c07006c01208007901d1a805707205505007807706906807606b09904904401108908407b05b05a05f01300408d04003901e09d09704e04603b0951a709f0960a20a31a308b11c0a71a61880f90f318715c16b0ca0db0ad19113213305e18a1161151651890ba0c61a91310d408b00006207107001c06305e01809a0a00dc17805e00008007902101d00700804704600a00900609c09809a09707606b04409d09908708607807706908507a0510890ce0cb1251050ff0e01190fa16511711619119100007b04608608406809d09906405f02003001203603402302101403209a0980970ba0c81a114e0b20fa0f51220fa00000900706c06a00206e06b00809d0970c90ca12c0ca00008007902101d00706e06b00809d05804f0251a806906805b08207c03209703403001201301101008e06202402301c06305e01809a15d0ce0cb1140f812c0ae1150e50e013e0b21aa0a00db1780db00003402304d04b0360490440110890dd0e01890e0000078077061054089097,
0x1f09707706a05804f02d0251a807206b01e09f0a109a08107c02909808007901d08b1141201380ed0ec0ac1751560eb12000009309f1a806e06b0080a109d08707907706a04f08107c02909805705101f09a02d02501d08b16b0d10ac1141460ee0ed1561790ea0d100002101d05304f00708b05705101f09a0e80e917911400009300809f09a09705802d0251a802101d05304f00708b05705001e0a109d0980cb11411d0ae0ac0e80e91470ae0001a808009300809f09702101d05304f00707206b01e0a109d09808507a05109a08707906a08b0ad0b016b0d10ce0cb11d0e80e914817c0ee17c0000a105705007206b01e09f09d09702d08002101d0070580251a808707909307306e02909808507a05109a07706a04f08b11e1321330ea0eb0e80ae0d115517c0ed0d10000050a408909909c1181a41a400005d1180a61180000051180a50050000011180a40a40000a109d09c09808909a09709909f11811800000109309f09f00008b09309300000108b0a10a100005c01008c001005,
0xee0ed17b1470ea07a00008707906a1a81210b00b000009307a0900ce09708001d08707906a05705101f0940aa0ab0a809806e0730701a409c08909a05304f00708b0e51210eb0ee14b1700e912100002101d0070930730cb07300008007901d0930730ce0ce00002d02501d0930730cd0cd0000a105705002d08002101d05300705802509307306e02909a07206b01e0aa09f09d09707704f08b08707906a1a808507a0510ab0940a809811e1320ea0eb0e80d00cc0cf1811330ed0b014c0730000140120091a41191011a400007006c0121a41191030700000900a809c09808909a09709909411911900009f0930a108b09009409400009f0931a809d0a80900900000090070021a80ca0a80a800005304f0071a80ca0ab0ab00002101d0071a80ca0aa0aa00009d09309f06c06a0021a80d10900ca0a90ca00006c0020771a809300809d09702101d05304f00707206b01e09f0a109a08507a05109808707906a08b09417c0ae0d10a90af0e51200cc11d0e80e917514c0ee0d1000057051,
0x8107c02901d0730cd0ce09a02d07918207c00002101d00708b01e0e801d00008007901d08b01e0eb07900002d02501d08b01e0ea02d00007206b01e0b00aa0a109d09807a14801e00008707907706a04f08107a0270cd0ce09009409a05705001e0aa0ab0a109d09802d02501d08b]
def tm_404b : ∀ v, v < 24 → (Tm 0x404b).testBit v = true → v < 5 ∨ (7 ≤ v ∧ (0x404b : Nat).testBit (v - 7) = true) := by decide
def rm_404b : ∀ v, v < 24 → (Rm 0x404b).testBit v = true → 5 ≤ v ∧ ¬ (7 ≤ v ∧ (0x404b : Nat).testBit (v - 7) = true) := by decide
def desc_404b : descOK 0x404b d_0x404b_d3 d_0x404b_d4r d_0x404b_d4k d_0x404b_d5 d_0x404b_dg = true := by decide +kernel
def cert_404b : checkRef 12 12 4095 255 136 109 (fullMask d_0x404b_fmask d_0x404b_d3 d_0x404b_d4r d_0x404b_d4k d_0x404b_d5 d_0x404b_dg) (inputs4 d_0x404b_d3 d_0x404b_d4r d_0x404b_d4k d_0x404b_d5 d_0x404b_dg) d_0x404b_chunks = true := by
  decide +kernel

def d_0x804b_fmask : Nat := 0x1000056000000000000000000000000000000000000000000000000000800080008008c000000000000000000000000000000000000000000000000000000000000088a012cfffffffffffffffffffffffff7fffffffff
def d_0x804b_d3 : List Nat := [0x7,0xb,0x13,0xd,0x15,0x19,0x182,0x400082,0x184,0x400084,0x504,0x402004,0x188,0x400088,0x508,0x402008,0x510,0x402010]
def d_0x804b_d4r : List Nat := []
def d_0x804b_d4k : List Nat := [0xa82,0x8882,0x100882,0x18082,0x808082,0x110082,0x40602,0x22202,0x60202,0x1c02,0x80c02,0x5402,0x44402,0x804402,0xc0402,0x880402,0x3802,0x7002,0x203002,0xe002,0x2a002,0x222002,0x54002,0xa8002,0x70002,0xe0002,0x1c0002,0xa80002,0xa84,0x8884,0x100884,0x18084,0x808084,0x20304,0x11104,0x201104,0x30104,0x220104,0xa00104,0xe04,0x2a04,0x440204,0x1c04,0x80c04,0x5404,0x44404,0xc0404,0x3804,0x101804,0xa804,0x88804,0x7004,0xe004,0x2a004,0x222004,0x1c004,0x80c004,0x54004,0x444004,0xc04004,0xa8004,0x888004,0xe0004,0x1c0004,0x380004,0x700004,0x20308,0x11108,0x201108,0x30108,0x220108,0xa00108,0xe08,0x40608,0x2a08,0x440208,0x1c08,0x80c08,0x5408,0x44408,0x804408,0xc0408,0x880408,0x3808,0x101808,0xa808,0x88808,0x180808,0x7008,0x203008,0x111008,0xe008,0x2a008,0x222008,0x1c008,0x444008,0xc04008,0x38008,0xa8008,0x150008,0xe0008,0x2a0008,0x1c0008,0x540008,0x380008,0x700008,0xe00008,0x20310,0x11110,0x30110,0x220110,0xe10,0x40610,0x2a10,0x22210,0x1c10,0x80c10,0x5410,0x44410,0x804410,0xc0410,0x880410,0x3810,0xa810,0x180810,0x7010,0x203010,0xe010,0x2a010,0x222010,0x1c010,0x444010,0xc04010,0x38010,0xa8010,0x888010,0x70010,0x150010,0x2a0010,0x540010,0x380010,0x700010,0xe00010]
def d_0x804b_d5 : List Nat := [0x21e,0x81e,0x801e,0x80001e,0x40010e,0x120e,0x420e,0x80020e,0x20080e,0x40080e,0x4100e,0x40100e,0x80100e,0x40800e,0x81000e,0x400116,0x1216,0x801016,0x400906,0x104106,0x408106,0x480106,0x801206,0x84206,0x104206,0x108406,0x208406,0x408406,0x120406,0x420406,0x410806,0x810806,0x420806,0x820806,0x409006,0x421006,0x821006,0x841006,0x812006,0x124006,0x248006,0x920006,0x91a,0x211a,0x411a,0x4011a,0x8011a,0x10011a,0x40011a,0x821a,0x80021a,0x80081a,0x80101a,0x490a,0x4090a,0x40090a,0x8210a,0x10410a,0x4810a,0x10810a,0x40810a,0x48010a,0x920a,0x8120a,0x80120a,0x8420a,0x10420a,0x20420a,0x10820a,0x20820a,0x21020a,0x2480a,0x21080a,0x41080a,0x81080a,0x42080a,0x82080a,0x24080a,0x84080a,0x40900a,0x42100a,0x84100a,0x48100a,0x4912,0x40912,0x400912,0x42112,0x82112,0x102112,0x84112,0x104112,0x48112,0x408112,0x480112,0x9212,0x81212,0x801212,0x84212,0x204212,0x90212,0x210212,0x900212,0x410812,0x810812,0x420812,0x840812,0x409012,0x421012,0x821012,0x481012,0x109c,0x409c,0x2009c,0x4009c,0x20009c,0x80021c,0x481c,0x80081c,0x81001c,0x84001c,0x248c,0x2048c,0x20048c,0x8108c,0x2408c,0x8408c,0x20408c,0x24008c,0x80120c,0x10420c,0x81020c,0x90020c,0x10840c,0x20840c,0x40840c,0x12040c,0x42040c,0x21080c,0x82080c,0x84080c,0x40900c,0x84100c,0x81200c,0x84200c,0x21094,0x41094,0x81094,0x42094,0x82094,0x24094,0x84094,0x204094,0x240094,0x4914,0x40914,0x48114,0x9214,0x81214,0x801214,0x84214,0x204214,0x410814,0x810814,0x820814,0x840814,0x841014,0x812014,0x842014,0x902014,0x2498,0x20498,0x200498,0x21098,0x41098,0x81098,0x42098,0x82098,0x84098,0x204098,0x240098,0x4918,0x40918,0x82118,0x102118,0x84118,0x104118,0x9218,0x801218,0x104218,0x204218,0x208218,0x210218,0x810218,0x204818,0x810818,0x420818,0x820818,0x840818,0x841018,0x812018,0x842018,0x902018,0x248018]
def d_0x804b_dg : List Nat := [0x140251c,0x240251a,0x240249a,0x3402496,0x3402196,0x3400596,0x3002596,0x440218e,0x440058e,0x400258e,0x700241f,0x840201f,0xa40209d,0xa40209b,0xa40208f,0xd00059d,0xd00059b,0xd000597,0xd00058f,0x1600051f]
def d_0x804b_chunks : List Nat := [
0x6c01300408e00507f01908407b0450890a407101e07506a0430a602402301c05204e00721506806705a05504f0170a50a11700ad0952030a908b2172190af0be0c021219c08c19d1300b313d19a20300006a0a60a50a40a10a009b1701700000a206001506506106c01300408e00508906a01e0a50a103503300f00e00a07306d0310a407106e0220a60a002302101420e21010a10e0950a92172190af21219c08c12c1310ba20318f10620300008901e06a0a50a106205b0160a20a400502402301c01b01506c01300408e07106e0220a60a000f00e00a1eb21219c17008c1300ad0951f220e0a910c10921918f0ba08b00005e05b0040a40050af09b1eb0ad1eb0000890a406d00807106a01e0a50a60a102302101421219519c12c08c00000504604500a06d06a0080a50a60a00ad0fe1770910000692150a60a60000012150a50a500001000408c09109409a21521500008a08b0a40a400008908b0a308900008808b0a10a100008908a0a20a200008808a0a00a000008808909f09f,
0x3402d01607407003e02402301c0a209f0890d40d61cd1d50eb0e520d1cd0000a40a105604f01e0a50a016f17b1a217b00001b01900f00e00a01a0170080a40ff0fd1f413a00001a01707407003b0380080a405905703a03900601806405d0270a104003e06205b01608902c02b02402301c08107e02a0a21f411010f1f513a1211a21a40c714a1d70e80e51ce1a200006000c06505c02e03c0a009f03402d01608904003e02b02402301c08107e02a0a20d40d614a1d50ea0e51ce14a00007106c0a605605106305e02009f07707606815b15915a0f215a00004604500a00900604704400d0a00fe0f917f0a300006c08e01301000507f01908407b0a407101e07506a0430a602402305204e00721504d04503a05504f0170a50a106806705a06000c03002d00406505c02f02e00306205b01608907d07a00d0a201c01b0150ad0950a92172191b80af0be0c021219c08c19d1300b312919a13d08a0f70f51b90d60d21d70961c00e41c000006201606605b0370a407407003e1f21f311008a,
0x1f416c0b30b11241251200be0cc19f20b0c117b00001301101008f06f07106c0200a609f07f0190a00490430170a50a107407003e08407b04d04503a08307e03d0a40ae21a0aa15b0be0c016c19911012a12920817800006f08d07106a01e0a600502102401c03503302305204e00700221504604500a00900609f0a102f02e00303401602d0a40890a20480430110a50a001501400f2030ae1c021109b21621221319c08c0a912c1301310b30b113a17b0fe0f909c1400d21d51b021d0cc1780a30c120300007b0450860840670c00cc15a0cc00002b02402301c01301101008f08107e02a0a201501400f03603502c02201f00d0a00e80e521d1ce0c111217e21d00001a01707407003e03b00803a07506a04307b04508608406709f01400f06106001504704202d00b0a407306e0320a60a104a03504d04c04103f03801e0a50a01f41101f512919d0c00cc20b15a0c11cd17b12f1ee1ec1ab1130ca17a17b00005b0a40890a207707606817b1b211a17b00006000c06505c02e08307d03c,
0x1262061c20fa0fc21011400007d07a00d0a41fb09c1c200000506c01308e01b01900e00b08307d03c02902606000c05e05b06505c03002d00402f02e00308102700a00900605905704008507a05005305200f07c0a40890a20ad0950a92171261ae2060d30d41ba0f71b90d20961b31c21201141c30e11b509711400006c01300408e00507f01904904308407b04604d04503a01a00805204e00900700221500f00e00a04f0170a50a106f08307e03d0a407707606807003e07406b0390550500180a017b0ad0950a92172190af0be0c019912a1251291930b30b10ba19a13e1170ae08a20811a1100fc18218200007102207506e0470a603503302101402402301c03002d0040a208307c03b0a402f02e00305a05904d0550500180a020e18f19210d10610c1b92050d211709618211700001108d0890050a207101e02102402301c06d06a01a0080170a405204e00700221500e04604500a00900607f07b01904704400d0a60a50a009f0a101501400f09b2162140a917820f17c10610c177,
0x5204e00900700221500f00e00a05504f0170a50a107707606806f01301101008f06505c02e03503302303002d0040a211418215d0ad0950a92172190af0be0c019912a1251291930b30b10ba19a11713e0ae08a21a0f70e61b911400006a08d00501301108f06f02401c03302302101403402d01608907407003d03704d03a0060360480420100a404604500a08207c0310a204c04a03503f03801e0a00490430170a507f07b01904003e02b07306c0300a609f04b0440270a104103902f09b2162140a91cb0ae21a2110aa0e50e60e21af1d51101ef1291211391f00fe1ca11317a21d1990be0c715d1a30b915d00008407b04504d04c04107306c0300a609f0c00ca15d21d00007106a01e0a50a60a001401a0170080160a404500a00902402301c03a03900609f04804201008907407003e04a04602108307c03b0a221020f17c10610c1f41af12512009e0e50fa20d1d40eb0e31cb1cb00003e08707f0700890a101b01900e08307d03c03a00607406b0390a20a00a413413511409b214,
0x7b0450300040a202f02e00308707f01b01900e03202d00b07d03c08906f08303d08107e02a0a407407003e04d04c04103603502c0490440180a003f03801e0a50a103a0390060ad0950f50f40a91ba2172190d40d60af0be0c01b90f31821341351261d01e52020ae20820711011513618119b0b71e500001c01b03302301501400f0710a60a009f0a107406b03903603502c07a0890a208107c0280a400a00900620e10910d10420014d1420da1361b320212020200004500a00604704200b08908107a02704a04602107406b03903603502c06d0a60a209f01f0a40a10a00090070022151171251201d21b32000e30da1361491710b120000008307c03b0a402301404a04602104d04c04109f0890490420160a207407003e1b52050e20e311520d1bd0eb11700004904304600a04d04503a01a00805204e00721505504f0170a50a107707606806205b0160a20a00a401c01b0151991251291930b319a13e08a1f220e10918200006c08e00507f01904904308407b04604d04503a01a008,
0x8007801d06f01108d00507101e00a06106003503306d06a00805204e00900700221508707f01b01900e08407b0a60a50a00a101500f07c03b0a402301404a04602104d04503a09f08307e03d0890490420160a207407003e0b52030b01141e509b2162140a91b321020f17c0ff0fd10a10d1770b30b115d1341351262080c00cc20b0c11b71b52050e20e310220d1e71bd0eb20500000a00902201f00d03a03900602c02408306605b03707707606804f0a50a10a00570530290810a408903602e02604003e02b03402d0160a212009e19e0fa1331b71f313e16f10b1b60d50ea1bc1b700007506a0a60a004d03a08307c03b0a404604500a0090060480430110a504704400d0a101501400f17d10220512512019719f0c120800015d17b15d00006f01301101008f0a20a00a400f00e00a0ae21a2110fd1b315d1781b300003e08707f07003d03701007406b03907a07c0a40890a20140120091341351ef0fc09c09e1b31b50d91b300002902605e05b06c01308e06000c06505c005084,
0x1101501400f07707606807d0a009f05b0a40890a206005c00c13a1f416a1000b21f51ab0b013f13c21b1f70c111a14c1b20d41f70000a407504307106a01e04604500a0350330230a501400f03c07d0a004d04c04105c00c07306e0320a60a106106006205b01601c01b01509f08908307e03d0a207407003e21219d19c0bb13120b0c119114c0ca0d41ab12f1d70e420d1cf0eb1ab00000604700b0480420100430a400e06f06d06a00800900700221504604500a07d07a00d0a60a50a009f0a101501400f0fd0fe0f91ee1f016e1240b01950b10bb18020b0c116e0000a208708607707101e02101d00721506d06a04904304704200b0a400f00a01a01700802402301c0a60a509f0a103e03a01b01900e08307d03c0a017021020f13f15d17c0b20911771f80fd1001ee1241930c420b0bd0bc19115d00002101402402301c01a00804904306205b01600f00e00a04d04503a06106001506806705a03c03700b05504f0170a407607405910610c1f41f81f212410210a1191ed1f913c15d,
0x1ff1cf00006a0110a508d0050890a10a406f09b2160a915c2132140b015c00008404507f07b00f00a00903a03900600b01900e0160890a20170a50a40a10a001301101008f01b01506f02402301c07106e0220a609f12a12815d0ae21116e1f712412009e0fa1cf1ae0ff1af16c17615c0b021b21a0c20aa0e516215c0000890a407106a01e0a50a60a102302101421219c12c15c00002101d00721502402301c03b0380080a60a50a009f0a103e03a0190b20c417620b0bd17600002902606005c00c0a407504302307106a01e0a60a102c02502101d00721504a03508107c02803b0380080a50a005305201501400f04503a05a05905805103009f08307e03d0a202f02e00307407003e04d04c0410490440180890d30d41ab21219d12c19c0b40b20c815f1760e10e00bf0cb15c20d1cf0d20eb0ef1df1cf00006f08708607701301101008f06205b01608901c01b0150b013f21a1d70e41ab00001a0170a50a103e03a01902101d00721503b03800806f08708607405901301008f05404f,
0x3e06106001504c04a03506606303f09f1ff0ae1f21470bc1391991240bf1ae0d41ba1d70f70e41b920d21c1d40eb0c30ed16814700007d07102206005c00c03502306205b01608907306e0320a603002d00401c01b01502e00301301101008f07a0a20a009f03302f01214c18f0d410d1d71901b90e40d221c0961470b814700001b01900f00e00a01a0170080a50a10bc0ba19313900006005c00c01c01b01506205b0160a40f51091f21f200001301101008f06f07d0a007106e0220a609f06005c02902600c02401c03503302303401608903002d0040a203a03900604104003602f02e00306405d0270a420e1b821b0aa1f716e15d14c1620f50f40e50e608a1d51b91211390f31ff1ff00001b01900e01501400f01a0170080a50a10bc0c119315d00000f00e00a00900600b0a40890a206005c00c1241201ae0f51cf08a16e00006005c00c0d41ab1f700002902605b06000c06505c0300040a203202d00b08902f02e00304104003606405d0270a40f50f41b20d40d61b91d00f3139,
0x2501d21504c04a03500e00a02902605e05b0810280a006000c06505c01500f03002d08207c03109f0130100040a202f02e00301401200920514315c0ad0950a92192170af12a1281b219d0bb08c1950b40c812415f0f50f41ba18a0d40d61041b91611b80f30990d918a00008708607702c02502101d00721506000c05b0890a00a40040a201301101008f06505c02e06f03503302307306e0320a609f0b013f1470b40b21660f51f21b220e1b821b1f70d616e0aa15d0c51631b200000f00e00a01a0170080a50a107d0a20a002402302902606005c00c08107e02a09f06205b01608901c01b01515f12413919314c0c40d30d41661d70e416600008904704200b0a402906005c00c0a008107c02809f05e05b03602605305200f06806705a03002d00402f02e00308507a0500a21ae1ee0d30d414e15f1ba0f60e11191b90d20961c315f00006f0190490430170a50a100f00e00a04d04503a00b0a400c05e06205b01606505c02e01c01b03002d0040a201301108f048042010089074070,
0x6f03503302308507e0540a406205b0160890770760680b01f720e1b821b11a0aa0e61451ab21e2091d713e14500000d0a20a007106e0220a609f00900700221502402301c01a0170080a50a11451620b10c419314500007303206e0a600d0a20a009f06f03302f01201301101008f0ae1901f714b1450aa0b821c1f70000a206205b01608902401c08708607707106e0220a608007802101d00721503503302307c0a40a10a001301101008f01501400f21e1af1d710c13f18f0b50b20c517321c0970e01f700008707f07001c01b0150a209f0890ec0e420d21e00000f00e00a00900603202d00b07d07a00d0a406f08607706205d01808707f07001c01b0150a209f0891241201ec1ae1fb1f70ae21e13f1e00ec0e420d1e00000a10a406c06a0a609006506103308707f07006205d01808921221e1320ec1e021e0000130100040a201c01b0150a10a406205b0160890650610331b81f70e42121d71321f70000a408906c08e00508407f07b01907504304604506d06a0080a50a60a102c,
0x1b01900f00e00a03b0380080a50a104503a0390060490440180a009f08408004a04d04c04102402301c07106c0200a203d03701008906f0ad0950a90d72192171ba0af0f70f51b90d20962041271281261ec1ae1fb21e1201232121d80ae18f0bc0ba1940bf0b71571460ee0ef10c1c61d30aa12300007d08007801d07f01908407b04507102207506e0470a602101402402301c06806705a05505001805305200f0090070022150a40a00890a209f0a11740b50be0c018f19210610c1191c11460e10b114118f00000401301101008f08507e0540770760680a40a20a106605b03708900900700221501501400f04604500a04d04c04107d07a00d0a004904401809f07f07b01920e1b821b11a0e020909713e1411d80b10c10bb0ef1801570be1d800008906d00801d00900700221500a07101e02201f04704400d0a007506a0430a50a60a103503302304a04602108407b04508207c0310a41e01391452121950b20b10bb19c17e17f19d13110712a2042040000a00040a201301101008f,
0x1e0a50a60a00b013f13e18e17b1742090ae10c17c20900001301101008f08507e0540a401400f06106001507707606805f0a20a009f20f21a21b2090e00c10c311a14820900008007802101d00721508307c03b0a005504f0490430170a50a105a05904d0b50b217618e19a1990cb18e0000890a10a406f2132140b021400001b01900f00e00a0160890a20a108707008007f02402101d00721506d06a0080a50a60a004d04503a0390060760740590490430170550500180a405a05204613a0ff0fd1af16c0ec0e921e2060b21761771020fa1181f809c1fc12d12d00006c02007106e0220a609f01b01900e15b1620bc2060000890a101c01b01503e07f07b01908307d03c0a403a03900621021221312e1271282061c20fa21000006f08707f07407003e0890a101b01900e08307d03c0a403a0390060b01351342141262061c20fa2100000a20a00a406f2102110ae21100008607901308e05e05b00506506005c00c03000402e00303e07f07b03202d00b07d07a00d00903302f0120a4,
0xaa09100001301101008f06f02101d00721502402301c01a0170080a50a10ae21a21b0aa1310b20c419313100004604500a04704200b0a208408004a06e02207106c0200a609f1310fe1bb0ee16215b1391310000a50a10a001a01700801501400f07407003e07106e0220a609f03d0370100a407f02408408004a04d04503a04904201608916a1f40c11101621ef0e90ee1291d613100006f06d00802101d00721506a01e0a50a103503302308707008007f02406c02007106e0220a609f00f00e00a0b01701950b219c1311160ec0e921e15b1620ba11600006203407407003e06106001503c03202d04503a04700b0a404904201608906706504d04c04106605b0370a21af1d71d511012f1ed1ec1291ee1d61160ef1bf11600000f00e04704600a04503a06204904208408004a0a106103303200b0a403402d01608906706504d04c04106605b0370a21241251ae1ee21e0fe1021af1d71d60ee2092121321ec1d51160ef1bf20900008708607707606807d0a40a106f02402301c07106a,
0x7003e08307e03d0370890a206f08708607707607405906205d01805504f0170a406806705a20d0ec0eb1e71b10b017011b1181fd1f913d17000006f02402301c01b0150aa0e50e420610c00007905c0a206205b03e01908708607707606806f03d03701004d03a03900604904201608904804301108408004a04604500a0080a50a40a005204e00900700221508507a0500a118a2100d720911621209121e1af1d710013f13e17310c0ae1ef1291211d61f60ee0fe17816a0b30b11a51730000a20a407106a01e0a50a60a002402301c20f17c10c10c00008007802101d00721507c01a01700800a00902402301c07a0a40a60a509f0a103a03900601b01900e08307d03c0a00b50b21731930f90c409c17220b0b70bc1911730000a207106a01e0a50a60a002101402402301c01a0170080a413120f09117c10610c1f409100001d00721506d06a0a60a001a0170080a50a102101404704200b02402301c08408004a01301101008f07106e0220a206f0b21770911931061bb0c40ee21c1cc,
0x1c07106a01e0a50a60a10b013019c13000008403e07f07b01b01900e0890a203c03704704200b0a406005c00c03a03900604604500a06f02402301c07106a01e0a50a60a11731031011f11271281261ae1ed1ee0d40fa12509c1fa1ec11b0b013019c1ed0000a207101e07506a04303302302103202d00b0080a404c04a03500900700221504604500a02201f00d0a60a50a009f0a101501400f20f17c17d10d1061ec16a1370b10bb19e20b0c11ec00006f08708607701301101008f06205b0160a201c01b0150ae11b21a1be0e411b00002508007801d00721508107c02806d06a0080a50a60a102c02b02406f02201f00d0230210140a00a401301101008f08708607701c01b01506205b0160a20b40b50b21a716a1951330b01fa10620f21a11b0e41be1fa0000890a204904201604608407b04d04501a0170080a400a00900608007802101d00721502402301c08307c03b0a60a50a009f0a103e03a0191af16c1f112512a1291f40f909c17010c0b50b20c41a920b0bd1f100009f07f,
0x760680a40a008507a05005404f0110a505705302901501400f04404704200b00d0890a109f04d04c04107406b0391271281261302121bd20f17c17710d10a0b30b109c16d1b11f51f312512013e16f1a519810b0c119f1be1d21500ef0da21d1b100002902606005c00c06405f02806205b01601501400f07407003e0a209f0890d30d41c91be0e00eb20d1be00004d03a03900607506a04304604500a02f02e0030a60a50a009f03401602d0a40a201501400f07d07a02201f00d0a103603502301c02c02b08007f02408107e02a0891020fa17d09c1400bb0d220b1bc1b00c11a019e0cc1360e50e80e91e609c00001308f01103d03706f04d04503a03900607607405904801000805204e00700221501500f05504f0170a50a40a007d07a02201f00d0a102f02e00301401200907f07b01904c0350490420160a207106c0200a609f08207c03108908408004a0ae21a16b1ef0aa1020fa1181f009c09e16a0b30b10c11791401a019e10c0d20d90be1371bd15b1e30ee1bd00006f024023,
0x1e31ad00001501400f02902600c07206d02808912b11d1e111d00002c02521500802101d00700f00e04604500a00900607506a0430a509f04c04a0350130100040ad09a0ab0a406f07202807306d0310a60a103602e0260b40b21520ce0db0dc0d81550c81cc0ae1e90b01221a61a811e11e00002302101200901501400f02201f00d08912c12212b1dc1220000ad0ab0a407106e0220a202101403503302307306d0310a60a020e0f41cc10610d18b1cc00002902600c0ac01501400f07206d0280a60a00f41041890f40000ab09a09a0000050ac0ad0ad0000010ac0ab0ab00000106906a0a60a50a20a009f09b0ac0940a70a81440ac00006a01108d00100501b01900f00e02101d0072150a40a101a0170080a50a000a00903a03900609a21109b2142160a70a91ed0ff0fd12d1b10b216a17512009e1760fa09b00008407b04512d18a1031f112d00003e03a07f07b01b01900e07101e06d06a0a603503302306106005204e0070022150a203b03800806605b03704604500a009006077,
0xd0a10ba0bb19f19f0000a206c0130040ad08e02301c04604500a01a01700807506a0430a608707f07407008102808307c03b08902c02b02405a05904d03f03801e0a50a105505001809f03e03a0190df20c2190e50bb1d91551351341e21e41330f019b1580bd1e200021500f04600a07506a0430a50a603b03804d04507407003e03a0390060490440180a101a01700808907f07b01b01900e07d07a00d09f0930ba0bb1550df1da1291341211a11d90be0dd1560df00000506c08e07101e02c02508007802101d06d00800900700200f00e04604500a21507506a0430a50a604c04a03501301003002d0040ad02f02e0030ac0ab09a0a40a00890a209f0a10af21721811e1540d00d10ce1520b10ba0bb0921550ed1ad1e91eb1ea0f309d1401eb00002f02e0030ab09a0a40a008909f0a106506103308607905c0ac01401200908207c0310a211f11c1eb14010e0f80fb1ca1eb00006f07504707106e0220a60a108408002302101404c04a03508207c0310890b011d1ad1aa13812c137,
0x10814b12a1391a71261331dc10800006f01301101008f02401c03302301a0170080a508707f07001b01900e06106001508207d03208107c0280a102201f00d08903603502c0ae21b0c40c51931881351260c31ac1a71dc1361ac00000e04604500a00900608901400f06f04804209a0ab0a401301101008f02402301c05c02e0ac04c04a03506001506305e0200ad0a207306e0320a609f06506103312412512009220c0e01081cc0ae1f021b1070c418c1880f71130c31c51630e71c500004c04a0350330230480430110a50a10c80c519710800004a02105a0520460560510200ad0a21071081c410700006505c03602e0260ac06405f0280a018c0f70f618818800003401a08207c0310a008707f07018718c11118c00000f00e04604500a04704400d0890db0dc1dd09200007101e02c02508007802101d06d06a0080a609f05204e00700200f00e04604500a00900606c0130040ad08e2150a51540d00d10ce1520b30b10921e212412512019f21909309300000f00e04604500a047044,
0x8f02301c01a00808707f07407008102808307c03b0a102c02b02405a05904d03f03801e08905504f0170a509f03e03a0190a70a81eb21414f0b00930b40b50b21520ce0cf0cd1c50ef0db0dc1550c81cc0ae21b0c41931351341a71a91330cb1db1530de0cb00001300408e01501400f03b03e01904503a03900601a01700807506a0430a50a609f08707f07008107c0280a102c02b02403f03801e08904d04c0410ab0a00a407102007306c0300ad0a203503302320c2190e01dc1211940bd0bf0b71931551351a71331db0ef1c720e1c61c810d0ef00006f03d03701009a0ab0a407003e06b0390760740590490440180a00580510300ad0a204d04c0410ae1ef1100fc1181811c71151c700006f01301108f02301c04804201009a0ab0a401a0170080a508407b04501b01900e08107c0280a102201f00d08902c02b0241080ae1ac21b1070c41f019312a1261a71dc1331dc0000ad0ab0a406e0a60a20a009f08407b04508107c0280a101b01900e02c02b02402201f00d08920e1cc0f4,
0x9501401200907306d0310a609f0b40b50c40c50d30960d20d91600c50000950cb0ac00f00e04604500a00921704804201009a0ab0a40a00890a209f0a103a0390062190961461241251201f014018d0b709600002902600c09501501400f07206d0280a609f0d30e015e0d300000b09a0a408905c00c05e05b06503303002d0040a206d03107306e0320a609f04d04c0410ad0a90950cb0ab0ac06106001506605f03b0a01ae0f51ba0e71b91601631150990c318d18d0000170080050a508707f01900e21708307c03b0a103d03701004503a03900621907407003e04904401809f04d04c04101c01b01503403101a0a000b09a0a40890a20ad0a90950cb0ab0ac1931351341261a91ef0bf0b71101811461150e41871ae0970991460000052170af00500006c0130040ad08e0a921721700006c0130040ad08e0a92192190000050950a90a90000ab0ac0cb09509500000106909a02508007821506d02101d05204e00900700200f00e04604500a07506a0430a604c04a03506f013011010,
0x6505c02e09505e0d605c00008607905c09505e0d707900006005c00c09505e0d400c00005e05b0040a90cb0ab0ad0a20f81ba05e00008607905c0ac1230f80f80000ab0cb09a0ac18a12312300000f00e04604500a00921704804201009a0ab0a40a00890a209f0a103a03900621903302f0121ef1241251201f01400b70b818d1f000002302101407106e0220a609f0a906101501b01900e21703b0380080050a50a103d03701000b09a0cb0ab0a40890a203a03900621907407003e06005c00c0ac06205d0180a01410e21622060c31391341261941ef1ae0b71100f51831ef0000ad0a90950cb0ab0ac0a40a00890a209f0a109714114100009501400903002d0040a90cb0ad0a207306d0310a609f00305c02e0260ac02f01206506103306301f06405d0270a004c04a03504104003604804201009a0ab0a404600a04d04503a21703b0380080050a50a10d20d91b91600f30f70f60b80c61851861130c91f01251291940d200002c02508007801d21502401c03503302302f02e003,
0xcb0ab0ac07a0b01951241251201221ae1dd0e309709812200009a0890a402e0350231b906f07707606805e01301101008f01b00e21701a0170080a50a100507f07b01921907a00d08207d03205c00c07909f03302f0122121f214121a0ae10d0e20aa0f221c1941261931390be1561640b807a00000b09a0a40a202e0ad0a90950cb0ab0ac01c01b01505704e02521507d07a00d00c03a03900621708307e03d07908903b0380080050a50a107407003e02b04104003605805503405c09f1ae0991090f40b61281de1211e71940eb0c70c916719400007f07b01921708708607706205f01a0f80a412813f2011280000cb09f08907106c0200a90ad0a202302101420d1c60e20e20000ad0ab0a20a00a401301101008f06f02e00c20e21a21b0aa0c51f021a00000f00e00a00900600b07d07a00d07908907f07b0190870860772170950a900c0cb0ac09a0ad0ab0a20a00a41241201ae1de12813f16e1f220e1f200002f02e0030ac1b90f302e00003002d0040a90cb0ab0ad0a205c1b91b9,
0x501b01900e2171221d21950b00d20ae10d19314910414b1ae13912619500006f06b03903d03701009a0cb08907407001a0170080a50a100507f07b03e03a01921908307d03c00c07909f0aa0da1d31341931390be0bd16519300000e04604500a0090062170a203202d05c04704206806705a05e0050a10a40350330231b901501400f06f06b03903c03700b00c0760740590950a90ad0ab09a0cb0ac08507e0540790890870860771241251201ae1d01d20f108c2120d20ae10d1041490aa0da1d113c1cf1e813f1d200006d0a60a20a009f0e21491490000a00a40040a90cb0ab0ad0a201301101008f06f20e1b821b0aa0c50d20d200006f02106506109a07506a0430050a50a60a106305d01f02e0f80a408007801d21504c04a0350330231b908207c03107905c09f0130100040a90cb0ab0ad0a20140120090b012c13208c19d1fe0b50c810d1611b80d908c00006f06d06a0080050a50a60a100f00e04500a00900621700b09a0a40a204704400d08904a04602102e00c0ad0a9095,
0x12820d0aa0f221c1e80c613c1691d30be0eb1670a00000a90cb0a208907102201d07306e0320ba00c05c0a609f02402301c12520d1621630e20e514b20d00000f00e04604500a0090062172190b119512412512019f12500006f12301301101008f01609a0cb0ab0a40a206506103308707001b00e21706205d01802e0b10f80a007d0ba00c0790890a109f07f07b0192190ae11121b1af0c61351261831510be07d0000ad0ab06e00c0ba0a609f02301400f01c01b01505d01f01d01a0a206103308207c03105c07908907407004804303d0380110050a50a106706504a03503e03a01921906606303f0f80a40490440180b10bb02e0a004d04c0411b920e14b10d1041091851281b40c61e313419719613b1370bd20a18111514b00004604500a2191950bb0bb00000f00e00a2191950ba0ba0000090070022151950b10b100005204e0072151950b30b300002101d0072151950b201d00006d06a0080a50a106f0350330231b901501400f06e0a60a009f00b00c09a0cb0ab0a40890a2219,
0x3a1300f809a0ab01508b08a09a0000b00cb0f809a0ab01d01508b08b0000610600150e51d012f01500003202d00b00c05c09a0cb0890351d01d000004c04a0350bb01e13703500004d04503a2170bb12903a00007106a01e01d0050a50a60a10b019c01e00007506a0430bb0050a50a60a10b019d0bb00001d0050e513013000006f0e50b00b000000509a0890a10a40130100040a90cb0ab0ad0a206f07102201d07306e0320ba00c05c0a609f02402301c2120a00ae1b80aa1621630e507d0e50000ad0ab0a20a40350231b906305d0f805605002201f00d01d0ba0b102e0a005305200f01c01b01512506f07706805e01301108f07e05406506103307605908508207903d03701009a0cb08907f07b01921907407003e0580550340b305c09f20e10d18518417e105109]
def tm_804b : ∀ v, v < 24 → (Tm 0x804b).testBit v = true → v < 5 ∨ (7 ≤ v ∧ (0x804b : Nat).testBit (v - 7) = true) := by decide
def rm_804b : ∀ v, v < 24 → (Rm 0x804b).testBit v = true → 5 ≤ v ∧ ¬ (7 ≤ v ∧ (0x804b : Nat).testBit (v - 7) = true) := by decide
def desc_804b : descOK 0x804b d_0x804b_d3 d_0x804b_d4r d_0x804b_d4k d_0x804b_d5 d_0x804b_dg = true := by decide +kernel
def cert_804b : checkRef 12 12 4095 255 206 108 (fullMask d_0x804b_fmask d_0x804b_d3 d_0x804b_d4r d_0x804b_d4k d_0x804b_d5 d_0x804b_dg) (inputs4 d_0x804b_d3 d_0x804b_d4r d_0x804b_d4k d_0x804b_d5 d_0x804b_dg) d_0x804b_chunks = true := by
  decide +kernel

def d_0x18b_fmask : Nat := 0x1000056000000000000000000000000000000000000000000000000000000000000008c00000000000000000000000000000000000000000000000000000000000088880020fffffffffffffffffffffffffffffffffff
def d_0x18b_d3 : List Nat := [0x7,0xb,0x13,0xd,0x15,0x19,0x182,0x8082,0x4402,0x184,0x8084,0x504,0x4404,0xc004,0x188,0x8088,0x508,0x4408,0xc008,0x510,0x4410,0xc010]
def d_0x18b_d4r : List Nat := []
def d_0x18b_d4k : List Nat := [0xa82,0x400282,0x100882,0x110082,0x500082,0xc00082,0x40602,0x22202,0x60202,0x1c02,0x80c02,0xc0402,0x880402,0x15002,0x406002,0x222002,0x602002,0x54002,0x444002,0x2a0002,0x1c0002,0x380002,0xa80002,0x700002,0x400284,0x100884,0x110084,0x500084,0xc00084,0x20304,0x11104,0x201104,0x30104,0x220104,0xa00104,0x2a04,0x1c04,0x80c04,0xc0404,0x101804,0x88804,0x180804,0x7004,0x15004,0x111004,0x301004,0x406004,0x2a004,0x602004,0x54004,0x444004,0xc04004,0xa8004,0xe0004,0x2a0004,0x1c0004,0x380004,0x700004,0x20308,0x11108,0x201108,0x30108,0x220108,0xa00108,0xe08,0x2a08,0x22208,0x402208,0x1c08,0x80c08,0xc0408,0x101808,0xa808,0x88808,0x7008,0x203008,0x406008,0x2a008,0x222008,0x602008,0x444008,0xc04008,0x38008,0xa8008,0x888008,0xe0008,0x540008,0x380008,0x700008,0xe00008,0x20310,0x201110,0x30110,0x220110,0xa00110,0xe10,0x40610,0x402210,0x1c10,0x80c10,0xc0410,0x880410,0x101810,0xa810,0x88810,0x203010,0x111010,0x406010,0x2a010,0x602010,0xc04010,0x38010,0xa8010,0x888010,0x150010,0x1c0010,0x540010,0x380010,0xa80010,0x700010,0xe00010]
def d_0x18b_d5 : List Nat := [0x9e,0x11e,0x21e,0x41e,0x401e,0x801e,0x40001e,0x80001e,0x810e,0x820e,0x840e,0x2040e,0x80100e,0x4800e,0x84000e,0x916,0x4116,0x80116,0x4216,0x8216,0x12016,0x802016,0x4906,0x82106,0x84106,0x48106,0x108106,0x408106,0x9206,0x208206,0x108406,0x208406,0x408406,0x120406,0x420406,0x24806,0x820806,0x49006,0x409006,0x902006,0x248006,0x211a,0x411a,0x40090a,0x920a,0x20820a,0x81020a,0x90020a,0x20840a,0x40840a,0x41040a,0x12040a,0x42040a,0x82080a,0x24080a,0x40900a,0x84100a,0x24800a,0x49000a,0x92000a,0x4912,0x40912,0x400912,0x42112,0x82112,0x102112,0x84112,0x104112,0x480112,0x801212,0x84212,0x104212,0x204212,0x90212,0x900212,0x12412,0x408412,0x410812,0x812012,0x842012,0x902012,0x49c,0x109c,0x209c,0x409c,0x2009c,0x421c,0x1021c,0x80021c,0x80201c,0x82001c,0x248c,0x2048c,0x20048c,0x2108c,0x4108c,0x8108c,0x4208c,0x8208c,0x24008c,0x80120c,0x8420c,0x20420c,0x20820c,0x20840c,0x40840c,0x2480c,0x82080c,0x84080c,0x82100c,0x81200c,0x84200c,0x90200c,0x21094,0x81094,0x82094,0x24094,0x84094,0x204094,0x240094,0x4914,0x40914,0x400914,0x42114,0x82114,0x102114,0x84114,0x104114,0x9214,0x81214,0x801214,0x84214,0x204214,0x108214,0x90214,0x210214,0x410814,0x840814,0x821014,0x812014,0x842014,0x902014,0x490014,0x2498,0x20498,0x200498,0x21098,0x81098,0x42098,0x82098,0x24098,0x84098,0x204098,0x240098,0x4918,0x801218,0x90218,0x210218,0x810218,0x204818,0x820818]
def d_0x18b_dg : List Nat := [0x100c51c,0x200c51a,0x200c49a,0x200859a,0x200459a,0x300c496,0x300c196,0x3008596,0x3004596,0x400c50e,0x400c48e,0x400c18e,0x400858e,0x400458e,0xa00809f]
def d_0x18b_chunks : List Nat := [
0x2504f0580ca02500000704f0530c900700000206a06c0c80c80000690770780c70c70000680850870c60c600005b0680690c50c500004e05a05b0c40c400004d0660680c30c300003f0710750c20c200002c03f0410c10c10000620700780c00c00000340620660bf0bf00001c0700710be0be00001b02a02c0bd0bd00004607c0850bc0bc00003b04604e0bb0bb00000a0460470ba0ba00000a00e00f0b90b900003003a0420b80b80000120300340b70b700000603a03b0b60b600006a0790880b50b500004f06a0770b40b400002504f0580b30b300000704f0530b20b200000206a06c0b10b10000020070090b00b00000240af0af0000190ae0ae0000050ad0050000240ac0ac0000190ab0ab0000050aa0aa00001d0a90a90000010a80a80000240a70a70000190a60a60000050a50a500001d0a40a40000010a30a30000190a20a200001d0a10a10000010a00a000008b08c09f09f00008a08c09e08a00008a08b09d09d00008908c09c09c00008908b09b09b00008908a09a09a,
0x460470f50f500000a00e00f0f40f400001206c0700f30f30000120300340f20f20000090120140f10f100000600900a0f00f000005d07a0870ef0ef00002f05d0660ee0ee00002602f0370ed0ed00000c05d0610ec0ec00000c02602a0eb0eb00000302f0300ea0ea0000690770780e90e900005b0680690e80e800004e05a05b0e70e700004d0660680e60e600004204d04e0e50e500003604b04d0e40e40000710800880e30e300003f0710750e20e200002c03f0410e102c0000620700780e00e00000230340360df0df00001c0700710de0de0000540610690dd0dd00002a0540580dc0dc00001b02a02c0db0db00001501b01c0da0da00004705305b0d90d900002104704b0d80d800000f0530540d70d700003b04604e0d60d600000a0460470d50d500000a00e00f0d40d40000090120140d30d300005d07a0870d20d200002f05d0660d10d100002602f0370d00d000000c05d0610cf0cf00000c02602a0ce0ce00000302f0300cd0cd00006a0790880cc07900004f06a0770cb04f,
0x12003600002d03603711f03700007108008811e08000006207007811d07000002303403611c03400001c07007111b01c00002a05405811a05400001506106211901500002104704b11804700001402102311711700000f05305411600f00004607c08511504600003b04604e11403b00000a04604711300a00000a00e00f11200e00001206c07011111100000603a03b11011000000600900a10f00900005d07a08710e10e00002f05d06610d02f00002602f03710c02600000c05d06110b10b00000302f03010a10a00007808708810910900006907707810810800005b06806910710700005a07507710610600004204d04e10510500004b08108510410400003604b04d10310300002d03603710210200007108008810110100003f07107510003f0000620700780ff0ff0000340620660fe0fe0000230340360fd0fd00001c0700710fc0fc0000150610620fb0fb00001501b01c0fa01b00002104704b0f90f90000140210230f80f800000f0530540f70f700003b04604e0f60f600000a,
0x9a01e05005714314300009a01e03904014214200009a01704404a14114100009a01104404914014000009a00801701a13f13f00009a09c08a07f13e13e00009a09c08a02b13d13d00009a09c08a01f13c13c00009a09c08a01813b13b00009a09c08a04413a13a00009a09c08a01713913900009a09c08a00813813800009a09b09d08413713700009a09b09d04013613600009a09b09d07e13513500009a09b09d03113413400009a09b09d02013313300009a09b09d01f13213200009a09b09d01e13113100009a09b09c09d08a09f13013000009a09b09c09d08a09f12f12f00009a09b09c09d08a09f12e12e00009a09b09c09d08a09f12d12d00009a09b09c09d08a09f12c12c00009a09b09c09d08a09f12b12b00009a09b09c09d08a09f12a12a00009a09b09c09d08a09f12912900007808708812808700006907707812707700006808508712608500005b06806912512500005a07507712407500004e05a05b12304e00004105805a12212200004b08108512104b00003604b04d,
0x3e16816800009c00806b06e16716700009c00803903c16616600009c00801701a16516500009b05908308616405900009b04c07307616316300009b04006406716216200009b03d07e08416116100009b02206f07216016000009b03c06006715f15f00009b03207d08315e15e00009b03106d07415d07400009b03105205915c05200009b02806d07315b15b00009b02006d07215a15a00009b02005f06415915900009b05107b08615815800009b02707b08215715700009b01f05e06415615600009b00d01f02215515500009b00806b06e15415400009b09c09f01715315300009b09c09f01115215200009a04006406715115100009a05507f08615015000009a02206f07214f14f00009a02203d04014e14e00009a03207d08314d14d00009a01a03203514c14c00009a03106d07414b14b00009a03105205914a14a00009a02006d07214914900009a02005f06414814800009a02005205714714700009a01f05e06414614600009a00d01f02214514500009a01e06b07214401e000,
0x9d03805c06718c18c00009d01004304918b18b00009d01003803e18a18a00009d00b04304818918900009d00b03803d18803d00009d00b02e03318718700009d00405c05f18618600009d00402e03118518500009d00401001318418400009d08a09f08318318300009d08a09f07f18218200009d08a09f07b18118100009d08a09f02718018000009d08a09f01817f17f00009d08a09f02e17e17e00009d08a09f01617d17d00009d08a09f01017c17c00009d08a09f00b17b17b00009d08a09f00417a17a00009c05507f08617917900009c03e07f08417817800009c02b07f08217717700009c02906e07317617600009c02006d07217517500009c01302802b17417400009c05107b08617317300009c02704504c17217200009c01805e06317117100009c01805105617017000009c01804504a16f16f00009c00d07b07e16e16e00009c04406b07616d16d00009c01705005616c16c00009c01704404a16b16b00009c01105005516a16a00009c01104404916916900009c011039,
0x6e0731b11b100008a02705e0651b01b000008a02704504c1af1af00008a01f0510571ae01f00008a01805e0631ad01800008a01804504a1ac1ac00008a00d07b07e1ab1ab00008a00d0450481aa1aa00008a00d01f0221a91a900008a0170500561a81a800008a01704404a1a71a700008a0110500551a61a600008a0110440491a51a500008a01103903e1a403900008a00806b06e1a31a300008a00803903c1a21a200008a00801701a1a11a100008a03805c0671a01a000008a01605c06319f19f00008a01604304a19e19e00008a01602e03519d19d00008a01004304919c19c00008a00b04304819b19b00008a00b02e03319a19a00009d05507f08619919900009d03e07f08419819800009d02b07f08219719700009d03307e08319619600009d03c07d08419519500009d03207d08319419400009d01a03203519319300009d02006d07219207200009d02005f06419119100009d01f05e06419019000009d01805e06318f18f00009d01804504a18e18e00009d00d07b07e18d18d,
0x8d00009c08a09f1d709f00009c08a09f1d61d600009c08a09f1d51d500009c08a09f1d41d400009c08a09f1d31d300009b09d09f1d21d200009b09d09f1d11d100009b09d09f1d01d000009b09d09f1cf1cf00009a09d08a1ce09a00009a09d08a1cd1cd00009a09d08a1cc1cc00009a09d08a1cb1cb00009a09b09c1ca1ca00009f03207d0831c907d00009f01a0600631c801a00009f02707b0821c707b00009f02705e0651c605e00009f02704504c1c51c500009f00d07b07e1c407e00009f00801701a1c301700009f03805c0671c205c00009f01605c0631c101600009f01604304a1c01c000009f01602e0351bf1bf00009f0100430491be1be00009f01003803e1bd03e00009f00b0430481bc1bc00009f00b02e0331bb03300009f00405c05f1ba05f00009f00402e0311b91b900009f0040100131b801300008a04c0730761b71b700008a05507f0861b607f00008a03e07f0841b51b500008a02b07f0821b41b400008a03307e0831b31b300008a03c07d0841b203c00008a029,
0xb91ac13f0d51ac0001290a00a10a41cb0900b109115a0181ac0ac0f80d50e61931930001290a008f0900900001290a10a10001290a00a00000951291290000a80950950000a80a90920a30a408e0a00a11310a800009508a08a0001d81290aa0ef0a00a11d30851cf10108a09f1d71d50460930a51d00cf0d118519119e1cc19d0e80d803414c0a215915a0c00c716914a0c308a00009509f1290a10a01ca16b0ba0bb16514c00e0c31be16210514c00009509f1cf1290a10a00a70721330de0a218416b01b0ba17b16500e1910000a30a412e04b1d70a61910721330e90e20a214314216b0c41d70001cb1391a70a20d615a1420c21d700009500510e00408a0000ae1d605f10e1d30001d30200850850001d10960ac1041d609f1c00461d80000ac1041c00200000aa0ef1861d00000a10a00a30a407901e0790001bc1be01b1be0000ac1040161c00ef04604b0961d31d300008e12909212900008e1291290001d11d00ab1d10000ae0af1d61d60000960aa0ef05f00400008d0040201d8,
0xa10b10b61751a60000a80950a10a012910e09f1d512a0460aa0930a41aa02501e04f1430b21a71420c413a1a61170341380d51330ac1c01bf1031380000a80a00a112a0930a402501e0e21cb1a70d61a70000a10a80950a010e09f0460251af12a0930a401e04f0c816d13a0871a60390d60e21cb1a60000de0e00181a60000391a60750390000a10a81290a012a0930a401e04f1430b20091101671381661110c413a0d51cb0de0e20391af0001290a10950a80a01aa1ca12a0930a40aa1d509f0b10b40be0c208f0901431421330250e70ac1c01031bf0340371681af1100250000950a81290a10a012a0930a41d509f0a213916b0ba0bb16514200e1170090e201e0b10b408f1430e71aa1a50da1aa0000950a80a10a012908a00510e0961d40aa09304b05f0a40ec0ee1b910a0260340130ff13b0a608d17101e04f0e21431420b30bb0b617210e0001290a00a20b50b108f17112b16f0f10ba0c315e1710001290a01930a21ac0b108f13b13b0000a10a00a212d0ac0a41cb01e1600c8,
0xb41571581700bd0a20be13513316a0f70ac01501a0540000a01290a101f17a0460050a516d1670b20ba1491470e90590001290a00a80950aa01f1d317a0051d50a50a309412b0b00b116700e05903717e0ee1860cf0d119a17e0000950a80aa0a50a317e0330d10ec18617e0001290a00a10950a801f17a0050a309412b0b10b016700e04616d0a51cc0aa08a18012f0de1841371850d11861510ec0c50c30c61bc0591070590000a10ed0fd1c51361051370001290a00a10a801f0a50a31cc18017a00504609412b0b116d0aa08a12f1490bc0e50ee0ed1861c50d210513712f0000a80a101f0a50a308a1850d11861511080c50c30590e50000a801f0a30940aa17a0460a50e202c1b71800e50ed1851800000a80951d30a50a309f17a0960aa17a0000a80950a50a30ae1d617a0960aa1d30001290a00a10a80951380ae0af0801d60960aa0931d30a40ee1b910a02613c0b00b11a601e1751420c804f0a20e201f1431cb13f0b30d417600f1a901f0001290a00a10a408f13c13c000129,
0x1290a10a80ac0a50a314a0b415a14b0fc0e018414a0000a00950a80a10aa01f1d317a0051d50460a50a31cc05e0bb1ca1330c20c10ac1491c00de1031841bf1850340370d10d018614813d0ff0bf0740bb0000a001f17a0460051d30a20bb16b0bb0000a10a00950a80aa01f1d317a0051d50a50a30521620871071330a213616500e1b00cf0d117b19a1850eb0ec0370ea05e05e0000950a80aa1d317a0051d50a50a31860ec0ee17b1850330ce0cd0371b01b00000950a801f1d317a0051d50460a50a30ac1c01031bf1850370d10cd0d01b01070001290950a00a80a101f1d317a0051d50460a50a30091101660b20b01361330ac1c01031bf1850340d10cd1681861460bf1070520520000a001f17a0460051d30a20ba16b1360000a80a10a001f0a50a31cc0aa17a0460051d308a17e0cd1850ee0ea0ed1860d20cf0541c51031051cf1331911621360a20fc02c16b1970c30bc0ba0d314d1620000a80951290a10a001f0a50a31860cf0d21d317a0051d508a03719a00e0540590b50b1,
0x460f21810f20000950a81d00201d11770000950a81d30f20941bf1d10ac0f20000460a013e1690c613e0001290950460a117a0b50b10b40c20be17913e1780750e303b12211019c1770e70d90bd16e14e00e0ce1b10ce0000a01290460a11cd17a1cc1ca0de0da1490b50b10b40c20be1791780751221101770bd16e14e14500e02c0d31b102c0000a10950a00a801f0a30a51d317a0050461d50bb1d10ac17d1d21531c00a70a20f50f601700e11715414708a0de0da14917b19b0be0e80e715218c0fb0460000a00950a80a112901f1d30bb17a0051d10ac1530a20a317d0a70a51541471d50461c01031bf0371d20f50171170f608a17c19c0e80e70d918c1950fb0e303d1490ce0b50c20be13d1610bd08a0001290a10a00950a801f1d317a0050bb1d10ac1d20461c00f50170090991d51171530a20a317d0a70a50b40b21491540de0f317c1540000950a80a10a001f1d317a0051d50460a50a30aa0bb0a717d19e0ac0d80e418519d0ee03418614c0e80a215914a0bf0c31690bb000,
0x1d50a31bf0360251a701e14204f0de1431470c40250000a80950a009612a12a0000950a80a00050ae1d51bf03603416d0391470001290a10950460a00a81331cf1cd1cc1d317a0051d50971470b40b21490e30de0e21171bf0360340371c002007f1b517c1b40f91300750d00db16d1961850c40c60fb0f615f1490000a81d11cf0aa1cf0001290a00a80950b30b20b40051d50fd10210317c18a1c011703b1671660700c40161631091061991170000a80950a11290461cd1d317a0051d51cc1331481170341bf1b30aa1d10170fd1030f40f01c009703b1d21890da0d718b0e71a003c1250e31490b50b10b41730970000a809518917b0e70151a01890000a80cf0e81891d20000a80950461d317a0051d50341bf1d20ee1860160d20cf0d10151b31b30000a10ab0ac1331330000a00a10950460a81cd1d317a0051d51cc1ca02c17c0ce1490e30e20e91b514803b11019c0d913e0bf1770fe1830371b40d00dc1871341940f41480000460f21830cd1830000a80fe0fd1861d10aa0fe000,
0xcf0ed0ea1d51cc0ac15516500e00a00919a19103710107b1910001290a10a80ac0b61cd0700a21d317a0051530aa0940ee1860cf0ea1cc0b00b915514f01b0de1841550000a80a01d11530ac1530001290a10a00950a80b61cd1d317a0051d50700a20aa1850d10cd1861d00940ec12b0091650b00ba13216b0ac0361bf0940000461290a000507e12b00e0b016512b0000a10a01290950a80700a31cb12a0aa14600508f01e0c804f0e21431420b30c40b60e70ea1b910a02613c1720360b60001290a00950a80050a312a0aa0b108f0e70ea1b902f10a00417113c0af08f0000950a80a312a0aa1b91d40360340131711710000a809509812b0e70000951290a10a00a30a21d61aa09f00a03b1650b20b00ba0b914308f14504f0070da0dd01e1a21460c00e71401460000950a80a10a01290461ca1331cf1490a31cb12a0aa12c0050ae0250ee1030161c000a03b03904f00701e1a30b50c20be0701780700001290a10a01430b40b201e1670de0e20700390390000950a80a10a00ae005,
0x1031cf0001010fc03f1981980000930a40a400012a0a50a809309300012a0aa0aa0000a512a12a0000a70a60a60000a70a50a50000e90a40a70e80a70000a00950a10a809a1d317a17d0050ab0ac1d51d11650a20150ee1861590d119d03603419e0e814a0bf0c31690e80000950a80a11290461650a20e90a40a709a1d317d0ac1d117a0051d50ab1850d10e40df19f18619e1840ec0361250ff03315a0150b50b40be1790150000a80950a01290e90a40a709a1d317d0ab17a00514c1850d10e419f19e00a12516516c0b21650000950a80e90a40a709a1d317d0ac1d117a0051d50ab0ee1860d119d03603419e14c0d814c0000a10a00461290a80700a20b61cd1cc1d317a0051530aa0940ea0ee1860d21910b50b10b413016c0200ac1011560720c00de0e91500e90000950a81cf0160201250200000950a80a10a00b61cd0700a21d317a0051530aa0940ee1860cf1cc1911cf0fd1031841c00de00a14f1650b91910000a00950a80460b61cd0700a21d317a0051530aa0940ee1860d1,
0x200ac10115a1010000a71290a40a00930a60a512a0aa0a10900b101e04f0181a80b80ef0200ac10115a0180000a01290930a50a70aa0950a80a60470900910051b902f10a0180180000a71290930a60a50a40a10a01a10900b101e04f1430911a80b80181250771a716d1420c40b80000a70931290a50a00460950a80aa09f1d50470900b10b01af0091100361671661bf07d1110b80f103e07403f0b80000a012909304612a0a80a70950a60a50900b10790911900ef0ec18118d0980d409f1a10091a10000a70931290a40a00a10a512a0900b101e0910ea0ee0470e01900470000a40a618f1900ac1900000a71290a40a00a109312a0a80950a60a50ee0ea0900b101e04f0911cf04701617f1250981a80470000a70930a51290aa0a40a104612a0a80950a00900b101e04f1430b30ed15b0ea0790910b00ac1010fc12e1811820470981111670470000a00a10a40a70931290aa0460a512a0a80950900b101e04f1430b30ed15b0ea0790911cf1011981811a70981cf0000950a81cf1c0,
0xa50900a70000930a40a11290a70a50a004612e1d60a60ac0aa0ae0950a812a0a208f07901e0c804f1430b213f0d51410bc13000410402f18e1b90ea0a200012e0ac0ac0000af0a10a412e12e0001390951d61d60001390af0af0001390ae0ae0000930a40a11290a70a50a60a00460aa0a809512a0910a213900508f07901e0c804f1430b213f0d50d41410bc13000410b02f1ab1b90980ea1390000a70a01290460950a80a50aa0930a60900b10910790471a80051d41b902f10a0360340041810130f31930910000a70931290a40a00a60a50aa0a10900b101e0180e004f0791a81011981420ac15a0ff1081991a80000a70931290950a80a40a10a00a509f1d50900b101e0180e004704f1431bf0361a71421470c41420000a71290930a60a80950a50a40a10a00900b101e04f1a81d50471431981bf0160360771a716d1420c41980000a71290a40a00930a60aa0a10a50950a80900b101e04f1a80180e00790ac15a03f1981a712504e05c1980000a70930a512912a0aa0a10900b10ef,
0x1301c0a20fd0b10aa07401c00001c0a70b701c0000950130ff0130001d60a20ae01c12917401c00002f0a80950aa0ae05f0950001b91d60261d60001b91d602f02f0000fd0a80950ae0aa1b91b900001312e0fd0fd00004f1290b312900001c0a80950ae0aa01301300004f0a00a10a40a514304f00017513901c01c00001e09304f04f0000b10ae0a10a20af1751750000b10a40a00a10a501e01e0000a71290b10b10000a20a7093]
def tm_18b : ∀ v, v < 24 → (Tm 0x18b).testBit v = true → v < 5 ∨ (7 ≤ v ∧ (0x18b : Nat).testBit (v - 7) = true) := by decide
def rm_18b : ∀ v, v < 24 → (Rm 0x18b).testBit v = true → 5 ≤ v ∧ ¬ (7 ≤ v ∧ (0x18b : Nat).testBit (v - 7) = true) := by decide
def desc_18b : descOK 0x18b d_0x18b_d3 d_0x18b_d4r d_0x18b_d4k d_0x18b_d5 d_0x18b_dg = true := by decide +kernel
def cert_18b : checkRef 12 12 4095 255 474 52 (fullMask d_0x18b_fmask d_0x18b_d3 d_0x18b_d4r d_0x18b_d4k d_0x18b_d5 d_0x18b_dg) (inputs4 d_0x18b_d3 d_0x18b_d4r d_0x18b_d4k d_0x18b_d5 d_0x18b_dg) d_0x18b_chunks = true := by
  decide +kernel

def d_0x408b_fmask : Nat := 0x6000000000000000000000000000000000000000000000000000000000000004400000000000000000000000000000000000000000000000000000000000808890204ffffdffffffffffffffffefffffff7fffff
def d_0x408b_d3 : List Nat := [0x7,0xb,0x13,0xd,0x15,0x19,0x182,0x4402,0x184,0x4404,0x188,0x508,0x200108,0x510,0x200110,0x4410]
def d_0x408b_d4r : List Nat := []
def d_0x408b_d4k : List Nat := [0xa82,0x400282,0x8882,0x100882,0x18082,0x808082,0x110082,0x500082,0xc00082,0x22202,0x60202,0x1c02,0x80c02,0xc0402,0x880402,0x3802,0x203002,0x15002,0x301002,0xe002,0x406002,0x2a002,0x222002,0x602002,0xa8002,0x70002,0x2a0002,0x1c0002,0x380002,0xa80002,0xa84,0x400284,0x8884,0x100884,0x18084,0x808084,0x110084,0x500084,0xc00084,0x2a04,0x22204,0x60204,0x1c04,0x80c04,0x880404,0x203004,0x15004,0x301004,0xe004,0x406004,0x2a004,0x222004,0x602004,0x1c004,0x444004,0xa8004,0x70004,0x150004,0x2a0004,0x1c0004,0x380004,0xa80004,0xa88,0x400288,0x8888,0x100888,0x18088,0x808088,0x110088,0x500088,0xc00088,0x20308,0x11108,0x30108,0x101808,0x88808,0x180808,0x7008,0xe008,0x406008,0x1c008,0x80c008,0x54008,0x444008,0xc04008,0xa8008,0x1c0008,0xe10,0x2a10,0x60210,0x1c10,0x80c10,0xc0410,0x880410,0xa810,0x7010,0x203010,0x15010,0x301010,0xe010,0x222010,0x602010,0x1c010,0x80c010,0x54010,0x444010,0xc04010,0x70010,0x150010,0x2a0010,0x380010,0xa80010,0x700010,0xe00010]
def d_0x408b_d5 : List Nat := [0x11e,0x101e,0x1001e,0x80001e,0x90e,0x10010e,0x40010e,0x120e,0x80020e,0x40040e,0x80080e,0x40100e,0x81000e,0x2116,0x4116,0x8116,0x40116,0x80116,0x100116,0x400116,0x800216,0x4906,0x400906,0x104106,0x108106,0x408106,0x810206,0x900206,0x408406,0x810806,0x820806,0x840806,0x821006,0x920006,0x40041a,0x40101a,0x41001a,0x42001a,0x40090a,0x10810a,0x40810a,0x10820a,0x20820a,0x81020a,0x90020a,0x20840a,0x40840a,0x21040a,0x41040a,0x21080a,0x41080a,0x81080a,0x24080a,0x84080a,0x40900a,0x42100a,0x48100a,0x81200a,0x24800a,0x4912,0x40912,0x400912,0x82112,0x102112,0x84112,0x104112,0x108112,0x408112,0x480112,0x9212,0x801212,0x820812,0x821012,0x812012,0x902012,0x920012,0x901c,0x80201c,0x40090c,0x10810c,0x40810c,0x10820c,0x20820c,0x21020c,0x81020c,0x90020c,0x1240c,0x10840c,0x20840c,0x40840c,0x21040c,0x12040c,0x81080c,0x24080c,0x40900c,0x42100c,0x84100c,0x81200c,0x24800c,0x4914,0x400914,0x42114,0x82114,0x102114,0x84114,0x104114,0x408114,0x480114,0x9214,0x801214,0x90214,0x810214,0x821014,0x812014,0x2498,0x20498,0x200498,0x21098,0x41098,0x81098,0x82098,0x9218,0x108418,0x408418,0x410418,0x421018,0x481018,0x902018]
def d_0x408b_dg : List Nat := [0x220451a,0x3204496,0x420418e,0x420058e,0x400458e,0x720441d,0x720440f,0xe200197,0x1500448f]
def d_0x408b_chunks : List Nat := [
0x7006d02109606c06900809b09502001c00719d12417e0ca0c60c918819f0bc14d12d0a70de00005f05206705907006d02109804704201107e07701c08408206607f07c02a0870d40e117517d0c811418818800003002d00409a07206d03209607506804d19d05304e09b09707606e06105d05a08c06003306606404b04704201108710e18a14e1120ac1560bc19f0d80df17d10e00000303502e02507106b02709a08507d07306f03d03301204003802f03c0370110870ec0ee19310f10e0de0cd0ce17c10e00003402206406003306205c01e0980de0d70d81690de00003c03705304e01105805603f07506804d06305c02607f07c02a08706705f05207e07701c07006d02109817c17e0de0ca16a1880d40c81750de00008709700505b05d05a00409a0a219a0940a00a118b0a200000501808709709a0a20a41990a200000119d09b09b00005a01600408a08d09119d19d00008808909a09a000087089099087000086089097097000087088098098000086088096096000086087095095,
0x1501400f07506805104d00706c06900809b09518817512417e0b40ca0c612d17500006403305f07606e06007203207006d02103502e02502c02001c00709a09608709806c06900809505604d02419d01501400f05304e01109b0970d80d20d91761750ee0c70c511912d0ab0b415617500019d08705304e01109707506805100705604d02406705f05206f06e01501400f07006d02109801901700809b09502302201b0ac1291560ca0c60c90d40b90b417512c1880d518800005f01507606e06009607006d02109808506819d07e07701c08007b03209510e0de1690d20d91221750ad0c813710e00006105d05a08c07506804d19d07606e06005304e01109b09719f1690ac0bc15616900007002107206d03219d02f00303502e02509a09608709509702c02401c06205c01e09800900706a06800214d14e0a90ec0ee1190c71690c30c417c16900007006d02109606c06900809b09502001c00719d14d12d0a717c00009705304e01108707506805105604d02406105d05a08c07606e060,
0x8c06001506705f05204704201108408206607f07c02a02b02901a06a00219d06908709707506804d06f06e01b05404e01709b09519f0b50b71241550c21600b615d12b0a612a0ca0d612e16000019d09b07808709709508e12b12b00007e01c08507706806205d01f0980740690420870820790440c80cb16f1820d115d00006d09a09608507706a06800219d07b07800d09713a0ad0a615d13a00009a09608709809509706005f01506105d05a08c1750de10e1180bb0d219f0de00002b02906705201301000409a01a02302206f01b06105d05a08c06403305f01507606e06007203206d02f02e00306a06800219d09b00d0980960951041061071890f20f30f41750de10e0bb19f0d80d20d91761220ec0a608e11e11e00006003306404b05304e04704201109b07506805604d02408408206607006d02109607f07c02a09707e07701c19d0bb0bf1561550ac0ab11414d1600aa0bb00006105d05a08c06001506705f05205304e01109b09717519f0b50b715617500009705304e011087,
0xbd15f14d00006105d05a08c06001506705f05205304e01109b0970b40d219f0b50b71560b700005304e01108707506804d17e0b40ca0b400005f01506406003302109a09808007b03208707e07701c0d20d81631870c80d200009705304e01108701501400f05104d00706c06900809b09512417e0b40c612d0b400008507707506804d19d07c05308308005705504e01d09b0970340330220ad0ac1611621590ba16200007607506705907001f07106b02704604107e07d02303502e02503f03d02b07206d03203b03600b09a04003802f06a00219d0850770680840820660740690420870de11511319219318e10c0ee0f719418d0fe13a1601860ad0a612b0cb0e218210c00006b09a07406904208507706a00207506804d07606e01804c04403907f02607b07800d01108709702c02401c02b02901a06005f01501901700809b09506505e03a09600f00e00a05905104505505001f09812a13915b0cb0c40ca0d909c0b00b21861841240c70d30b512c14b0cf0f116e18600006105d05a,
0x18a0ec0ee12612a15a0cb0c40ca0a90aa0a711a16c14a1140ef0f118e11400008506a06800207f02607809809602c02419d07e07701c01d09b0870970950ad0a608e14211f0a90c812612600002b07d01301006403307606e06002302201b03002d00409a02f02e00304b04903408506a06800207f02607809809602c02419d07e07701c01d09b0870970951920f50f60f318910910a10818a0ec0fa06d0ad0a608e14211f0a90c81260fa00007006901d09b08506a00207506804d02c02407e07702001c00719d08307804f07106c02809608709809509705205100f08408206607406d04609a12a15a0cb0c40ca0a90aa0a716c14911a0ef11419506d00001301000409a01b01a01519218914d0f219200007606e06002302201b07006b01f09a10a10819219200003f03d02c02b02303b03606b08507d06f07607506705505001f05905804c04100b09a06606407002107406d04609607e07701c19d04b04903408007b03209710c10d10b18d19210f1151910fb18e1121620b714d14f0aa,
0x4f0950a80a513214100007e07701c07001d02202001406c00805104d00900700219d04e08709506205c01e09606705908408206607406904209b0970aa15a1031540a80a51291411130c215b05c00003502e02902500c03202d00b09a0ee0ed18c17800007e07707002201406c06909705104d19d05504e01d09b09502c02402001c00707f07c02a09801901700808706f06e01b0b80aa15a1031540a812f0c70c517817a0d60b800002202001406c06900809b09705104d00900700219d08307804f0950b81031540a80a51320b800007001d02000719d07c02a07f09809606c06900802302201b02c02401c01401200901709b09709502101e00d08702b02901a15a0a90a71501231540b80c70fd1251830d30b800007d06f01301006403307606e06002302201b03002d00402f00303502e02507006901d09b08506a00207506804d02c02407e07702001c00719d08709509708307804f09807f07a02809608408206605200f05905104504604100b09a19b11e0fa0f90f418910910a108,
0xc612912f1130a71821520d109c09010a00008304f07506805100705604d06c00807f07802601200904504400a02202001402c02401c19d02101e00d07406904202b02901a06706605901709b08709709506305d0270980181320ca0c60c917b1310fd1001030a915c1820b60e112517109e15c00006907706a00207506801b01a01508507d06f02001c05104d00719d07006b01f09604e08709501804504400a06706605904804201709b09712a0cb0c40ca05c0320f20b80f90720a70a814512909c0b11131570f200000804504400a02001407404207006901d02401c19d04b04903406b07106c02807209a09605205100f02f02e00301709b08709709505504f01e01802201b02c02b02302a02701309815410010315b15a0a90bd14714913c09c0ef0ec12516809e0d50da16d07200003202d00b09a02f02e00318c1900ec03200007e07d02302201b0f60f30b805c00006c06900809b09701200902202001402101e00d09a05c1411540fd10319019000005104d00900700219d083078,
0x17b1320bc0c90f517117100008508407607506708307c05305404e01709b09706f06e01b1161151611580b90b900008307804f09507506805104d00706706605906c00807406904208704504400a0d11320ca0c60e117b18210017b00006105a08c06205d01f09807606e06002302201b01109b08709709519f19716f0bc0d51240bc00019d09b06101701608b01809e08f19e09c08f00007e01c08507706805100705604d02406c00804500a07406904208708406608207904406305d02709802c02b0230c80cb1500c60c917b1001820e20d115d1710f50d100009705504e01d09b09506705902401c19d07406904208708408206606105d05a08c07606e06002c02b07e07d02302201b07f07c02a09612912f1130a91820e219f15d0bc0f50f60f315015000006403307606e06005f01506a00207507e08507706807002201406c05104d05504e01d09506706605902001c00707406904208701901700809708207904401819d09b10910a1051780f20ad0a60ac08e15c0c80cb18110317b,
0x3709b07a03a05805603f02001c00708709507109a09709605505001f02b02901a08507d07306f03d05205100f08107b03b09814614809c12509e0db1271361110c511913b16e0d30f90f80ef1770ef00007e07701c19d0aa07907900006706605904504400a04e08709506c06900809b09705104d00719d1131001291540a811300008406608207904406205d01f0960c20b314407900002c02b07d02302201b07e07701c05100705604d02419d06c00804500a07406904209b09708406608207904406305d0270960f50f60f31020aa1210a80ab15410015b0c20b314612100008709705504e01d09b09506706605902c02401c00704704101009a07f07a02809804904502012912f1130c70c518f1730f012100008709708207904404704101009a04904507f02807a09809605604d02c02419d02001c00705504e01d09b09514111a10218f0f014a1210ab0a90c512f10200008507706a00207506819d09b08307804f09505604d02402c02b02306305d0270980ad0a60ac08e08f0b90d1,
0xdd09e0f819e14709c0ff00003302204b0490340470420110870d70dc17d03400007606e06001109b08709708308005709503302f0120d90df1241380ae06000003d02b02902500c03b03600b09a05504e01d09b02c02402001c00704a04302608707f07a02804903408308005709506606404b04003f03506506203e0960f70ed17818d1100dd12f0c70c51851340dc1380bf0be15115100019d04b04903408308005707f07a02809502c02401c04003f03506506203e0980a90bd1380df0d01340c70dd1790dd00002001c00706205d01f09801804504400a0480420170870c516f09e0d017f0d000007606e06006606404b0470420110870d90df17d0df00005604d02419d05804c06706105d05a08c07606e06005304e04704201108706606403502e03f03d02b02902500c06203e06505e03a09604604100b09a04b04903405905108007a03109505705003009804504400a0ab0c00c119f0d917e17d0df0ef0ee0f70ed15114b18e0bd0f11351720d017200005d02706305e028017018,
0x4101008307c09a05905104505401705304e01108701806f06e02302201b07006b01f0950620aa07915712809c1450f90f40f818f1960f117418017e09e0d60d513307300005104d00706706605905804c06505e03a0980c60e10e017417400007506806c00802005104d00719d06901d05404e01709b07e07701c01809a08709809509707006b01f09608507d06f0620ca0c612d0a70a81301580c809c11a1450f906200005401705304e01104d00719d01802302205505007006b06205d01f08507d06e01b07306f03d09804704101009a08408206605104504209b08709709508107a03a09605905804c12918017e0a809e0d60d516e17016f0f90f40f811a18f0e20f112814c0c006200008708507706a00207506804d07404206c06900809700f00e00a00900607804f05a08c06606404b08308005705504e01d09b09506205d01f09802c02401c19d07306f03d06101701608b07106b02709601812a0cb0c40ca12111315b0791411540ff0fc17213215106019f0bf13803412f16f0a9,
0x706f06e02302201b06c01901703a03700807006901d09501401200901807e07701c19d09b08007a03109704003802f09319c09d0a20a31170a00a11981140a410a1710ff11611517f11210010107c12918017e0a809e0d60d512d1521531300cc09c0aa09015e0af18000007506806c01900802005104d00719d07006901d05404e01709b09707e07701c02302201806b09609508507d06f06e01b07c09a0870980ca0c612d17a0a70a809e1301580c80d509c1200f90f416407c00002c02b07d02302201b04704101008307c05309a04905905804c07506805105604d02406c06900807f07a02809809b09704804201708702000719d07e07701c04504400a01807006b01f0950730f50f60f318f1960f00fb0620ca0c60c917412d17312817f0a70c80b109e13317f00009705401705304e01108705100705604d02406f06e02302201b07f07a02809607006901d09b09507e07701c19d12918017e0a80ab0d60d514a1300aa06200007e07701c19d04804209b09709608507d07303d047,
0x809d07f07a02809506a09102000900700207e01c19d08307804f09807006901d09f09b09608507706818012f10000111c0ab0cb0c70c80c512d11b1340c40e50e30aa16c13f0eb0e300005504e02c02402007f07a02806c00809f09607e01c19d06a18000900700207006901d09d09b09508307804f0980850770680911660e70e80e514a13d11b0aa0e40c313016c0cb0cb00006a00208304f08509107506805604d05504e09b09507006901d09d09f09802c02419d07e07701c18007f0780260960ad0a60ac08e13211c0920c80cb0ea0e912f1670a90e814212f00002005100900700205504e09519d07506805604d02c02409d09107006901d09f09b09607f07802609807e07701c1800a70a80a511c12f08e0ea0e90c70c809213f16b0e810000007506805104d00718006c06900809f09b0960ea0e613d00100000109109d09d00018009109100000118009f09f00005a01600408a00100505b09809609a08508407607506706606404b04500a04c04403905405304e01108705104d,
0x2001c00718016501d0e501c00007006901d0c80ca09d09f09807816701d00006c0690080c60ca09d09f09807816516500008507707506804d18008307804f0920ac06a0ad0960eb0ea14307800007e07701c09111f0c80c800009207f0780260c908e06a0ad09507e08507706802c02401c19d05504e01d0ac09b09606c0690080c60ca09d09f09805104d00718011f1310e80eb0a913e1650e611f00009d09109f18008e09209200009d09119d09b06a08e08e00007506804d19d0a80ac0ac00006a06800219d0a80a606a00008507706819d0a80ad0ad00009f06c0080c608506a07506802005104d00900700207006901d0ca09505504f01e09609d19d09b07e07709102c02401c18007f0780260c909811d12d0eb0e40ea0a70a80a513014008e0c80e716b0a800005604d0240910e30c90c900005104d0070910e30c60c600007506804d0910e30ca0ca00004e05604d02c02406c]
def tm_408b : ∀ v, v < 24 → (Tm 0x408b).testBit v = true → v < 5 ∨ (7 ≤ v ∧ (0x408b : Nat).testBit (v - 7) = true) := by decide
def rm_408b : ∀ v, v < 24 → (Rm 0x408b).testBit v = true → 5 ≤ v ∧ ¬ (7 ≤ v ∧ (0x408b : Nat).testBit (v - 7) = true) := by decide
def desc_408b : descOK 0x408b d_0x408b_d3 d_0x408b_d4r d_0x408b_d4k d_0x408b_d5 d_0x408b_dg = true := by decide +kernel
def cert_408b : checkRef 12 12 4095 255 111 102 (fullMask d_0x408b_fmask d_0x408b_d3 d_0x408b_d4r d_0x408b_d4k d_0x408b_d5 d_0x408b_dg) (inputs4 d_0x408b_d3 d_0x408b_d4r d_0x408b_d4k d_0x408b_d5 d_0x408b_dg) d_0x408b_chunks = true := by
  decide +kernel

def d_0x140b_fmask : Nat := 0x6000000000000000000000000000000000000000000000000000000000004044400000000000000000000000000000000000000000000000000000000000008880024ffffffffffffffffffffffffffffffffffb
def d_0x140b_d3 : List Nat := [0x7,0xb,0x13,0xd,0x15,0x19,0x182,0x80402,0xa0002,0x184,0x80404,0xa0004,0x188,0x508,0x20108,0xa0008,0x510,0x20110,0x80410,0xa0010]
def d_0x140b_d4r : List Nat := []
def d_0x140b_d4k : List Nat := [0xa82,0x400282,0x8882,0x100882,0x18082,0x808082,0x110082,0x500082,0xc00082,0x22202,0x60202,0x1c02,0x5402,0x44402,0x804402,0x88802,0x7002,0x2a002,0x222002,0x602002,0x444002,0x38002,0x70002,0x1c0002,0x380002,0xa84,0x400284,0x8884,0x100884,0x18084,0x808084,0x110084,0x500084,0xc00084,0x44404,0x804404,0x3804,0x7004,0x203004,0x15004,0xe004,0x406004,0x2a004,0x222004,0x602004,0x444004,0x1c0004,0x380004,0xa80004,0x8888,0x100888,0x18088,0x808088,0x110088,0x500088,0xc00088,0x11108,0x201108,0xa00108,0x402208,0x440208,0x88808,0x180808,0x111008,0x406008,0x602008,0x444008,0xc04008,0x888008,0x1c0008,0x380008,0x700008,0xe00008,0xe10,0x40610,0x22210,0x440210,0x1c10,0x5410,0x44410,0x406010,0x2a010,0x222010,0x602010,0x444010,0x38010,0x70010,0x540010,0x700010,0xe00010]
def d_0x140b_d5 : List Nat := [0x11e,0x21e,0x20001e,0x90e,0x10010e,0x40010e,0x120e,0x20020e,0x240e,0x2040e,0x20040e,0x2080e,0x24000e,0x84000e,0x916,0x8116,0x40116,0x80116,0x100116,0x400116,0x10216,0x200216,0x400906,0x42106,0x48106,0x108106,0x408106,0x480106,0x90206,0x210206,0x900206,0x208406,0x810806,0x421006,0x821006,0x40090a,0x10810a,0x40810a,0x48010a,0x10420a,0x20420a,0x10820a,0x9020a,0x81020a,0x90020a,0x10840a,0x20840a,0x21040a,0x12040a,0x42040a,0x2480a,0x21080a,0x41080a,0x81080a,0x42080a,0x82080a,0x24080a,0x4900a,0x84200a,0x90200a,0x24800a,0x40912,0x400912,0x82112,0x102112,0x84112,0x108112,0x408112,0x480112,0x81212,0x84212,0x90212,0x900212,0x10021c,0x20021c,0x2041c,0x4090c,0x40090c,0x10810c,0x40810c,0x10420c,0x20420c,0x10820c,0x81020c,0x90020c,0x10240c,0x10840c,0x20840c,0x12040c,0x42040c,0x82080c,0x24080c,0x4900c,0x84100c,0x90200c,0x12400c,0x92000c,0x40914,0x82114,0x102114,0x84114,0x104114,0x48114,0x108114,0x408114,0x480114,0x81214,0x104214,0x208214,0x90214,0x210214,0x810214,0x210814,0x810814,0x240814,0x92014,0x20498,0x41098,0x42098,0x204098,0x240098,0x420418,0x902018]
def d_0x140b_dg : List Nat := [0x10a051c,0x20a051a,0x30a0496,0x40a018e,0x408058e,0x402058e,0x70a041d,0x70a040f,0xa02009f]
def d_0x140b_chunks : List Nat := [
0x6b00207606905805103009a04605904d06806705a09d09909705200604e02418707303107206d02809805705302906605b03c03700a09c07706101a01800d05401005504f01608907006f01b1851361160a10a215e0c50cb15d0e90f00f10aa1170ae0b113b1390ea17017d17a0fe0f916816a0d418500006b04003605505001708904b04402609906f01b07407003e03301104103902f03d03801009d0970f70ff10117014c0d40d80b40b511c17000007706807607405906605b03709c10310217d0aa00003002d00308909909c04c1791840aa17900000402e03002d00309c0a70a817917e00009d09c09808909a09709910509609600000407306c03009c02e1850a70a809617e0a518500009809a09702e07506a04309d04504c08909909c1050a51361490a90aa18518500004504c07306c03009809e09f13613600000118709d09d00004202d00308c08e09118718700008a08b09c09c00008908b09b08900008808b09909900008908a09a09a00008808a098098000088089097097,
0x8207c03109a04a04602005101f05605001e00e00d00907406b03903f03c02109804104003603e03a01806405d02609704901606506103307006f01b04804301009d0990f30e40f115d0cb0da0c70ca11b0ad0ae0ab11f08f0c915f0e813212e0b60e713e0c10b81221460bd0fb14413e00007604804301009902f01106503318709d08708606806705a07706f06108507e05409c0fe1031041440b40bd08f14b0f30f10ec17f0fe00006b03907407003e04104003604901704b04402605704e02418704f09d08908507a05009906806705a07f07b01805e09a0980971150f70ff10114b14c0b111714d0da0b910f14b00006806705704e02405a05904d06405d02603809d08909909704104003610c0da0ca0d91221150c111500005805103005401004f09d08909904605a05904d05200604e02418703d03700f09c06405f02806b01107006f05705302906201705d01b01a06106001400c09a09809715d1681170e90f00ae0b117b1380e60eb0ea12d10c0bb0d110b10c00004304504c06c,
0x1770f414f00007506a04309d08909909704504c09f1491160a10a20fe13e0bd10d0aa0bd00006b06906d06a00709d0970080060021870c40c508f11b0ab14c00007403e05904d06205b01505805103007006f01b06806705a04804301009d09c09808909a0970990650610330ed0f017c15d0fb0da1441070bd0bd00003504904306201507403e08707006f06605b03709c04003604b04403301104103902f08307e03d08007818707f07b01801d09d09901209a09809702c02401c02302201b06405d02605504f01608906806705a0f70f60fb0fc14617c0ed0ee0eb17d1010c014c0b40b513f0b00b911410d0c80d317316a0da10d00005704e02418703603502c05604f01d09d0990b10c01470c000004804301002f01106506103309c09809a07406b03904104003606806705a04b04402604f09d08909909705704e0241871440b40bd1151070f71010da14c1170b10f700008708607706005c00b05803007606906806705a05702406d00705204e00800600207106a01d18708007801c,
0x3f03c02109a13d0e80e90320cd0d00d31610d300004904301608905805503409a03e03a01807006f01b03d03700f09c1691640fa0eb17b03200004504c03009a0980970a10a210e16800004304504c05805103009d09904605a05904d05204e18703109a09802001c00605601d03503302205404f01008901401300e07f07b01a01800d07306e08207d0320970870780691161800a10a214f17615d1170e90f00ae1100c616c0fc1680cf1370b90b71261270cc06e00004904301609d09903403101909803e03a01807006f01b03d03700f09c1461370fa0eb17b13700007606906806705a05702406d00702005204e00618707106a09705604f01d09d09908007801c03603502c08708607707a02608107c0280890090080050cb0da0c70ca11b0ad0ae11f1470c91001751041741760f417600005f02806405d0260890090080051751730f417500007707607406b03905805103006806705204e00605a05904d05d09c09a06605f03b0890090080051031020aa0e70f015d0da0c70d914f,
0xe615b0ff0fb0fd16a17c0cd0ce0ee11214e00004804301003d03700f09c06506103307407006609a09809705504f01608903e03a01816717b0d60ff11116a0cd0ff00005401205605101f09a03503302215a15b0d515b00007606905702406d00702001c05204e00618707106a09705604f01d09d09903302203603502c04b04802a0890cb0c70ca11b0ad0ae11f1470d50fc10017817800009a08900800218707606905204e00606d06a00709d0971810900ab0640cb0c711b06400009d09905704e02406806705a05904d06402702902500b06605f03b04a04602006305e01f08007801c18706f01b06506103305504f01608906205b01509c03e03a07b01808707f07008309a0980971170b10c30c21340e314216113d0e81330b00d30fb0fd16a17c0cd0ce0ee1120640000480430100891670d30d300007406b03905a05904d05009c08909a0e70f014e16100000900803a03900503b03800709d0990f40f514214200006605f03b09804a02005a05204603e03a01801a01402302201b,
0x904700c02b02901a08107c02809704b04402602001c00604104003603f03801d0890d11181490cc0cb09e1680eb0d40d81670f60fc1480af0b00ba1430f816f0d21251720c610116b0ba00004904301608903a01806506103306605b03709c06b03907407003e05a05904d05505001709a1690fa0eb0fd17d0e70ed0f01550eb00004804301008907706103d03700f09c06b01107006f01b06205d01709a1670d710717b0e60eb1560eb00006b03907407003e06205d01709a0e70ed15610700004507707607403e06205b01505805103007006f01b01a01800d05204e00618706806705a05904d04804301009c09809a09709906106001404704400c08906e09e16814e1030aa0ed0f017c1350fb0f90ae0c30c21671071420d116f0d100009d09904e00606806705904d06605f03b04a02005a05204606305e01f05008007801c18706b01106f01b06506103305504f01608906205b01509c03e03a07b01808707f07008309a0980970641781170ae0c30c214216113d0e80e913314e0b0,
0x9818706806705a05904d07606905204e00606d06a00709d09711609e1350ae0c30c214207d0cb0c711b0c300004804301008903502206506103306305e01f09704a04602008007801c18708207c0310980fb1671810d50d607d15b1240e80b013c07d00003d03700f09c04904301608907f07b01b01a01403e03a01808307d03c09a15517b0fa1690ce0d00cd16207d00006b03907407003e08507a05505001709a07f07b0180e70ed1591550ce15500009708908508207f07b01805805503409a07407003e1811650ce1640320ed18100003502206506103309708508205809a07f07b01808707806904901607506a04308907006f01b0fc0fd15a1711811650ce0cc16916e0fb0fb00005101208507e05409a07f07b01808707806904901607506a04308907006f01b15a1630ce0cc16916e0fb15a00003502206506103306305d01e0890d50d617117100007508707606904e04506f01b07407003e04804301002f01103503302207102c02408007818704a04606d06a00709d09900e00d,
0x9c09808909709906f01107406b03907707606805a05204606605f03b09a0a10a20da0d915e0f51060e60e707e0f20e91600e600006503305d08909909704104003606f06106605b03709c08507e0540980870860770790fd17511a1010be17d1400f307e00000900803a03900503b0380070890f40f51660f500006b01103d03700f09c03e03a01804104003602608902c02418703801d07801c08309a09708408004a08607905c06606303f05605101f09807706f06104504804301009d0991060e617b0fa1011190af04911d0c91120ef0e51411320be09e14407900007407003e04104003604904301609d0990580510300980450bf0c114613509e04900008708606005c00b06f06104c05805103009a04506905204e06705a04d07504306d06a00709d09700600218707405907707606806605f03b08900e00d00900800504704400c09918514c0bd0ba0f30e40f10ec0c30a10a216815d09e0cb0c70da0d914911b1760ab0b61021031770f80f414a0f8000043089099045058051030,
0x1050000010910a00a00001790910910000011790a30a300004202d00308c00100402e09c06b00207604e08507a05008707806905604f09702001c00618704508605805107306c03005204606806705a06305e01f09a07106a01d08908408004a08207c03109804c03503302204804301009d0990951860a00960a40a518217e1790a91830f80b30ac0b208f0771231170c90cc11e0ad0aa0a10a20db15d15e0e90f114f15c16d0ef0fc13c09f0bc14417900009d09909707506a04308904504c05805103009805904d06806705a11616e09e09f1350f00f10aa0aa00007606905205704e02407506a04504c05805103009a09805904d06806705a00900800502f01100705404f09d09904804301008902001c00618707706f03502206506103306305e01f0970cb0c70ca0e611616e09e09f09013510e0f00f10aa0660f40f61131451670ad0be0d50d612407700004b04402608908507a05009904104003608708607706605b03709c17214d10110417d06600004504c06705904d07306c030,
0xdf0e212a1570b00c80c90c612510900008507a05008706909105604f0a309a07106a01d0a009d09702c02402000617908007801c18708107c0280981590c90cc15311f0de0dc0b013a11f00000308d03002e00409c08904504c07605205704e07504308507a05008706909105604f0a309a07106a01d0a009d09702c02402000617908007801c18708107c0280980a10a209318815009e0a612f07b1090b20ae0b112b0e21590c90cc15311f0de0dc0b013a0a200007605a05904d09106d06a03b0380070a00a309d09a09708707806917907407003e05204e00800600218705501708507a05009807f07b0180cb0c70d90941521511080e20ed0ae0ab12c1310b907b00005717907504309d08707806b00204b04402609802c02401c18707606905204e00609106d06a0070a00a309a0e10dd0e012b0b30ac0b212f0af1050cb0c715212f00008507a05005604f01d0a009d09708007801c09112311e0c910500002e1050a802e0000041050a70040000a309d09c09808909a0970990a0105,
0x8107a02609a0920a21200e10dd0e00cb10a0cc0b31280ad0ae11e12a0c80df15807a00008707806b00207606904e18708507a0500970b30ac0b21230b300009d09706d00708706b00207606904e02000609107106a01d0a00a309a02c02418708007801c17908107a02609810a1520b30ac0b20c61051540af0df13010a00007606905204e00609106d06a0070a00a309a0cb0c71520cb00007605200609117904504b04402607506a0430a009d09705704e02408707806918708507a0500981090cb0c70ca07c0e20ab00409e1211200b10b313112000018709d0a00910a317903000300408d09009318800400000800606b06900218706d06a0070a009d0970ab0ac11b0ab00006d00708707606904e17905604f09d09807106a01d0a00a309a02c02402000618708007801c09108107c02809710a1520b30b20dc1291540af0ad0c912507c00004f0a007605205704e08706917907106a01d0a309d09805605001e09a18702c02408007802001c00609108107c0280971090b20ae0b111f,
0xc50c40a00ab0a00000a009118709d07a08f0a000006b06900209107a0c50c500000800600209107a0c40c400007605708706906d00702005204e00618705604f0a009707106a01d0a309d09802c02409108007801c179]
def tm_140b : ∀ v, v < 24 → (Tm 0x140b).testBit v = true → v < 5 ∨ (7 ≤ v ∧ (0x140b : Nat).testBit (v - 7) = true) := by decide
def rm_140b : ∀ v, v < 24 → (Rm 0x140b).testBit v = true → 5 ≤ v ∧ ¬ (7 ≤ v ∧ (0x140b : Nat).testBit (v - 7) = true) := by decide
def desc_140b : descOK 0x140b d_0x140b_d3 d_0x140b_d4r d_0x140b_d4k d_0x140b_d5 d_0x140b_dg = true := by decide +kernel
def cert_140b : checkRef 12 12 4095 255 92 105 (fullMask d_0x140b_fmask d_0x140b_d3 d_0x140b_d4r d_0x140b_d4k d_0x140b_d5 d_0x140b_dg) (inputs4 d_0x140b_d3 d_0x140b_d4r d_0x140b_d4k d_0x140b_d5 d_0x140b_dg) d_0x140b_chunks = true := by
  decide +kernel

def d_0x240b_fmask : Nat := 0x1000116000000000000000000000000000000000000000000000000000000000000000c00000000000000000000000000000000000000000000000000000000080008889020ffffffffffffffffffffffffffffffffffb
def d_0x240b_d3 : List Nat := [0x7,0xb,0x13,0xd,0x15,0x19,0x182,0x100082,0x184,0x100084,0x504,0x20104,0x188,0x100088,0x508,0x20108,0x190,0x100090,0x510,0x20110]
def d_0x240b_d4r : List Nat := []
def d_0x240b_d4k : List Nat := [0xa82,0x400282,0x8882,0x18082,0x808082,0xc00082,0x40602,0x22202,0x60202,0x1c02,0x80c02,0x5402,0x44402,0x804402,0xc0402,0x880402,0x3802,0x7002,0x15002,0xe002,0x406002,0x2a002,0x222002,0x602002,0x54002,0x444002,0xa8002,0x70002,0xe0002,0x2a0002,0xa84,0x400284,0x8884,0x18084,0x808084,0xc00084,0x11104,0x201104,0xa00104,0x40604,0x60204,0x1c04,0x80c04,0x5404,0x44404,0x804404,0xc0404,0x880404,0x3804,0x101804,0x180804,0x7004,0x15004,0x111004,0xe004,0x406004,0x2a004,0x1c004,0x80c004,0x54004,0x444004,0xa8004,0x888004,0x70004,0x150004,0xe0004,0x2a0004,0x1c0004,0x540004,0x380004,0x700004,0x808088,0xc00088,0x11108,0x201108,0xa00108,0xe08,0x40608,0x402208,0x60208,0x1c08,0x80c08,0x5408,0x44408,0x804408,0xc0408,0x880408,0x101808,0xa808,0x180808,0x111008,0x301008,0xe008,0x2a008,0x222008,0x602008,0x1c008,0x80c008,0x54008,0xc04008,0x38008,0xa8008,0x888008,0x70008,0x150008,0xe0008,0x2a0008,0x1c0008,0x540008,0x380008,0xa80008,0x700008,0xe00008,0x808090,0xe10,0x40610,0x402210,0x60210,0x1c10,0x80c10,0x5410,0x44410,0x804410,0xc0410,0x880410,0x3810,0x101810,0xa810,0x180810,0x203010,0x111010,0x301010,0x2a010,0x222010,0x602010,0x1c010,0x80c010,0x54010,0x444010,0xc04010,0x38010,0xa8010,0x888010,0x70010,0x150010,0x2a0010,0x1c0010,0x540010,0x380010,0xa80010,0x700010,0xe00010]
def d_0x240b_d5 : List Nat := [0x9e,0x11e,0x4001e,0x8001e,0x80001e,0x80080e,0x916,0x4116,0x40116,0x80116,0x400116,0x40816,0x801016,0x40906,0x400906,0x102106,0x104106,0x108106,0x900206,0x12406,0x208406,0x408406,0x210406,0x204806,0x840806,0x409006,0x821006,0x841006,0x481006,0x248006,0x490006,0x920006,0x91a,0x411a,0x811a,0x4011a,0x8011a,0x10011a,0x40011a,0x84001a,0x490a,0x4090a,0x4210a,0x10210a,0x8410a,0x10410a,0x4810a,0x10810a,0x40810a,0x48010a,0x41040a,0x41080a,0x81080a,0x82080a,0x84080a,0x82100a,0x84100a,0x48100a,0x49000a,0x4912,0x40912,0x400912,0x42112,0x82112,0x102112,0x84112,0x104112,0x48112,0x108112,0x408112,0x480112,0x9212,0x81212,0x801212,0x204212,0x90212,0x810212,0x900212,0x410812,0x810812,0x840812,0x409012,0x841012,0x49c,0x209c,0x409c,0x2009c,0x4009c,0x8009c,0x20009c,0x81001c,0x248c,0x2048c,0x20048c,0x2108c,0x4108c,0x8108c,0x4208c,0x8208c,0x2408c,0x8408c,0x20408c,0x24008c,0x40810c,0x20840c,0x40840c,0x41040c,0x2480c,0x21080c,0x41080c,0x82080c,0x84080c,0x82100c,0x49000c,0x2494,0x200494,0x41094,0x81094,0x42094,0x82094,0x24094,0x84094,0x204094,0x240094,0x4914,0x40914,0x82114,0x84114,0x48114,0x480114,0x9214,0x81214,0x801214,0x90214,0x810214,0x408414,0x410414,0x204814,0x210814,0x810814,0x420814,0x820814,0x840814,0x841014,0x812014,0x490014,0x20498,0x200498,0x21098,0x41098,0x81098,0x82098,0x24098,0x84098,0x204098,0x240098,0x4918,0x40918,0x82118,0x84118,0x48118,0x108118,0x480118,0x90218,0x210818,0x240818,0x840818,0x841018,0x812018,0x490018]
def d_0x240b_dg : List Nat := [0x112051c,0x212051a,0x212049a,0x3120496,0x3120196,0x3100596,0x3020596,0x412018e,0x410058e,0x402058e,0xa12009d,0xa12009b,0xa120097,0xa12008f,0x1110049d,0x1110049b,0x1110048f,0x1402051b,0x14020517,0x1402050f]
def d_0x240b_chunks : List Nat := [
0xca0ca0000360400410c90c900003504a04c0c80c800003e0700740c70c700002b03e0400c60c600006106f0770c50c50000330610650c40c40000220330350c30c300001b06f0700c20c200001b0220230c10c100001a02902b0c00c000001401a01b0bf0bf00000e0130140be0be00004507b0840bd0bd00003a04504d0bc0bc00001807b07f0bb0bb00001803a03e0ba0ba00000d01801a0b90b90000090450460b80b800000900d00e0b70b700002f0390410b60b600001102f0330b50b500000503903a0b40b40000690780870b30b300001c0780800b20b200001c02402c0b10b100000601c0200b00b000000206906b0af0af0000020060080ae0ae00002e0ad02e0000040ac00400004e0ab0ab0000010aa0aa00002e0a90a90000040a80a800004e0a70a70000010a60a600002e0a50a50000040a40a400004e0a30a30000010a20a200004e0a10a10000010a00a000008a08b09f09f00008908b09e08900008908a09d09d00008808b09c09c00008808a09b09b00008808909a09a,
0x680760770f40f400005a0670680f30f30000590740760f20f200004d05905a0f10f100004c0650670f00f000004104c04d0ef0ef0000400570590ee0ee0000360400410ed0ed00004a0800840ec0ec00003504a04c0eb0eb00003e0700740ea0ea00002b03e0400e90e900002307f0800e80e800002302b02c0e70e70000220330350e60e600001b06f0700e50e500001b0220230e40e40000290530570e30e300001a02902b0e20e200001401a01b0e10e100004605205a0e00e000000e0520530df0df00000e0130140de0de00004507b0840dd0dd00003a04504d0dc0dc00001807b07f0db0db00001803a03e0da0da00000d01801a0d90d90000090450460d80d800000900d00e0d70d700002f0390410d60d600000503903a0d50d500005c0790860d40d400000b05c0600d30d300000b0250290d20d20000690780870d10d100001c0780800d00d000001c02402c0cf0cf00000601c0200ce0ce00000206906b0cd0cd0000020060080cc0cc00004c0650670cb0cb00004104c04d,
0x7808011f07800007708608711e11e00006807607711d11d00006708408611c11c00005a06706811b11b00005907407611a11a00004d05905a11911900004c06506711811800004104c04d11711700004005705911611600003604004111511500004a08008411411400003504a04c11311300002c03503611211200007007f08711111100002b03e04011011000002307f08010f10f00002302b02c10e10e00006106f07710d10d00003306106510c10c00002203303510b10b00001b02202310a01b00005306006810910900002905305710810800004605205a10710700001302002210610600000e05205310510500004507b08410410400003a04504d10310300001807b07f10210200001803a03e10110100000d01801a1001000000090450460ff0ff00000900d00e0fe0fe00002f0390410fd0fd00001106b06f0fc0fc00000503903a0fb0fb0000050080090fa0fa00005c0790860f90f900000b05c0600f80f800000b0250290f70250000690780870f60f600001c0780800f50f5,
0x9a09b09c09d08909f14814800009a09b09c09d08909f14714700009a09b09c09d08909f14614600007708608714508600006807607714407600006708408614308400005a06706814214200005907407614107400004d05905a14004d00004c06506713f06500004005705913e13e00003604004113d13d00004a08008413c04a00003504a04c13b03500002c03503613a02c00007007f08713907f00003e07007413813800002b03e04013702b00002307f08013613600002302b02c13513500006106f07713406f00003306106513313300002203303513213200005306006813105300002905305713002900001406006112f01400004605205a12e04600001302002212d12d00000e05205312c00e00000e01301412b12b00004507b08412a04500003a04504d12903a00001807b07f12801800001803a03e12712700000d01801a12600d00000904504612500900000900d00e12412400002f03904112312300001106b06f12212200000503903a12112100000500800912000800001c,
0x9b09c09f06a16c16c00009b09c09f04f16b16b00009b09c09f04316a16a00009b09c09f03816916900009b09c09f01d16816800009b09c09f01616716700009b09c09f00716616600009a05808208516516500009a04b07207516416400009a03f06306616316300009a04706e07516216200009a03c07d08316116100009a03207d08216016000009a02106e07115f15f00009a03b07c08315e15e00009a01905f06215d15d00009a02705e06415c15c00009a01f06c07115b15b00009a01f05e06315a15a00009a01202702a15915900009a05007a08515815800009a01d04f05615715700009a01604f05515615600009a01004f05415515500009a00706a06d15415400009a00703803b15315300009a09c08907d15215200009a09c08903b15115100009a09c08906a15015000009a09c08904314f14f00009a09c08903814e14e00009a09c08901614d14d00009a09c08900714c14c00009a09b09d07c14b14b00009a09b09c09d08909f14a14a00009a09b09c09d08909f149149000,
0x4b19119100009c01705d06219005d00009c00c07a07d18f18f00009c00c04404718e18e00009c00c01e02118d18d00009c04306a07518c18c00009c01d06a07118b18b00009c01d04f05618a18a00009c01d03803f18918900009c01604f05518818800009c01604304918718700009c01004f05418605400009c01004304818518500009c01003803d18418400009c00706a06d18318300009c00703803b18218200009c00701601918118100009b04b07207518018000009b04706e07517f17f00009b03c07d08317e17e00009b03207d08217d17d00009b03b07c08317c17c00009b03107c08217b17b00009b02807c08117a17a00009b02806d07217917900009b02706c07217817800009b04306a07517717700009b01d06a07117617600009b01d04f05617517500009b01d03803f17417400009b01604f05517317300009b01604304917217200009b01004f05417117100009b01003803d17017000009b00703803b16f16f00009b00701601916e16e00009b09c09f08316d16d000,
0x9d03b07c0831b51b500009d03107c0821b41b400009d02806d0721b31b300009d02805f0641b21b200009d0190310341b11b100009d02706c0721b01b000009d01f06c0711af1af00009d01f05e0631ae1ae00009d01d06a0711ad1ad00009d03705b0661ac1ac00009d01505b0621ab1ab00009d0150420491aa1aa00009d01502d0341a91a900009d00f0420481a81a800009d00f03703d1a71a700009d00a0420471a61a600009d00a03703c1a51a500009d00a02d0321a41a400009d00305b05e1a31a300009d00302d0301a21a200009d00300f0121a11a100009d08909f0811a01a000009d08909f05b19f19f00009d08909f04219e19e00009d08909f03719d19d00009d08909f02d19c19c00009d08909f01519b19b00009d08909f00f19a19a00009d08909f00319919900009c03c07d08319819800009c02106e07119706e00009c03b07c08319619600009c02807c08119519500009c02806d07219419400009c05007a08519319300009c02607a08119219200009c026044,
0x2d0321da03200009f00305b05e1d905e00009f00302d0301d81d800008904b0720751d71d700008902a07e0811d61d600008903c07d0831d51d500008903b07c0831d41d400008903107c0821d31d300008903106d0731d21d200008902807c0811d11d100008902805f0641d01d000008901905f0621cf1cf00008902706c0721ce1ce00008901f06c0711cd07100008902607a0811cc07a00008902604404b1cb1cb00008900c07a07d1ca00c00008900c0440471c91c900008900c01e0211c801e00008904306a0751c71c700008901d03803f1c61c60000890160430491c51c50000890100430481c41c400008900703803b1c31c30000890070160191c21c200008903705b0661c11c100008901505b0621c01c00000890150420491bf1bf00008901502d0341be1be00008900f0420481bd1bd00008900f03703d1bc03d00008900a0420471bb1bb00008900a03703c1ba1ba00008900305b05e1b91b900008900300f0121b801200009d04b0720751b71b700009d03207d0821b61b6,
0x3005820003000008d02d0300581ff1ff00008d02d0300581fe1fe00008c0030300511fd08c00008c0030300511fc1fc00008c0030300511fb1fb00008c0030300511fa1fa00009c08909f1f909f00009c08909f1f81f800009c08909f1f71f700009b09d09f1f61f600009b09d09f1f51f500009b09d09f1f41f400009b09d09f1f31f300009a09d0891f21f200009a09d0891f11f100009a09b09c1f01f000009f04b0720751ef07500009f02a07e0811ee07e00009f03c07d0831ed07d00009f03b07c0831ec07c00009f03b05f0661eb1eb00009f02805f0641ea02800009f02604404b1e91e900009f04306a0751e806a00009f01d04f0561e701d00009f01d03803f1e603800009f0160430491e501600009f0100430481e41e400009f00703803b1e300700009f0070160191e201900009f03705b0661e105b00009f01505b0621e001500009f0150420491df1df00009f01502d0341de1de00009f00f0420481dd1dd00009f00a0420471dc1dc00009f00a03703c1db1db00009f00a,
0x1840e613e12301e1cb0de0ed1530e60000a709308e0a30a70000781ad1460a011e0a20a30d00d11470160db0dd1af0a60840861c71ad0000180451c51af0000781460a01470a81f101610f1111af0160000781460a01470a81fa0450180f901501d0861141c71ae0f00160000781ad1460a00f50a40a50d40ab1a110210401d1f809f05e07608413306a01619e01211e1360ec1ab0710e511e0000781460a01ad0f50a40a50ab0d41f51f61fa1a310911d11801804510c1dc01d19e1dd1a101410f0ec1c01af0e51a10000a80a91a20ab0000180451df01d0000781460a00f50a41f51f61fa08c1a311d10c1180180451dd06a16a0161220bc10f0981740fd1220000941470f50000a10a00a20a30d01570f600008f0931461460000a20a40d41b905e0000a60a80f905e0a60000041ad1ad00002e1d80960f50f60930a20d00d11ad1ad0000a60a80a91d81d80000aa0ab0780950a60a70f501d07800008e04f05105820308e00008e04f05105820220200008e04f05105820120100008d02d,
0xe514e1c413e0741211321941cb1240e201e01e0001531540ea1540000a20781460a00961470a80a61fa04501808c0a31f10f90a90a10a71ad11e1de1ff10f0f014f1af0ca0b80c81570ce1531540ea1de0000eb0f01ae0f00001460a10a700402e0961d80960000781460a10a32020a20a014712b0451420a60a60001100781460a10a71ad11e0a20a01780ca0bc1500cd12b0d81530b80ae09112b0000781460a10a32021780ca0a20a011014e13e0a71ad11e0bc1500cd0e61af1210d90e51cb1c91c40cf12b1571830b012b0000a20dc0da0e61af1100000a20781460a01470a10a32020860740a614e0dc0da1af0bc0000a10a00bc0ca1f00ca0000a20781460a01470f90a80a10a71ad11e0a320214f18c0dc07f08607418701505b14e1111100ba0c61781780000a30a20a10a00b30af15809011e0000a00ba0b915314e0b80ae12318e1650000781460a10a32020a20a01470a605309f1330860840a81fb0a71ad1c714f1c40cd0e50bd0b80bc1581561c50af0b913606e0c80c1165,
0x951460a10a004501800407811c0a20a31af14f08e0ca1071191141f008c0c80db0da1571b50ce1b50000bd0b817c1140000951460a00040f50a40a508c1f20ab1a21f51181171131071a30f40d31bb1241660b00b80b71741621870c711c0000781460a00a10a709610f0f50a40a50ab1221ad01804519e10411411c1f508c1a31071190d31bb1240191661110b00b81741761870c70780001220781460a10a710f0a00960f50a40a50ab1f81991fc10210419e04a14204604d1b90d31a60fe01916607f0b00b818b1891720c71ad0000781460a10a710f0a00960f50a40a50ab1f21ad0e00f10f31221991b91fc10408416a0ca0bd0b815e1220000781460a10a704512210210401d1220000781460a00960a10a710f0f50a40a51f20f30f10e00ab1ad1f61221a31180b20b016a15e0ca1220000780961460a10a70a00a20a31470a60a80f91f11fa01e0f010f11401d10f0001de0a20781460a00961470a80a61fa04508c0a10a71ad11e0a320214f1af0ca0b81540ce0cc1570160b10ea,
0x16818d1131231a91db10018d0000a70a00960951461470a20a419919e1030ff0a51f21fc09f1f81bb00e05302916600705e1b90ae0b80b71230740f41911621ce0b30ee1601610c905e0001460a10a10001460a00a00000950960960000951461460000a70950950000930a708f0a10a70000450180040951460a01490a81470a20a40a519e1f20ff1031b51131d21bb1240191661000b01a51740ee0f20ca1870c60c71641d20000950450041460a01490a81470a219e0181b51131181030a40a51f21bf0d20d30df0e119f1ac1bd0860f21331d71f71d213e12d0381d20000950041460a00a81470a219e1bf0a51f41fe11b1b50d30e119f1bd1331b50000950041460a00a81470a219e0ff0a51bb1a41241000191b50000951460a10a00450180040781b519e1490a20a30ca1471af08e0a911408c0bd0b81110c80f615711e0ce1541490000951460a000417b1051dc17d1240b91811110000a10a32020a20a00040db0da0d911e14e12113e0741c70cd1cb1c90cf1241571830b0114000,
0xfb06a1e911a1151f41150000950960a719d1ba1031010e106a1e41ab10d1720000a00961460950a71d21f813604a14204604d0941fa1fc0a81470a21b90d317d1660070b00b81721890ba1fc0000a00960a70a81470a20fe0ff1a617d0000a00a81031011721720000950a70a00a10961f80a40f51470a30a81fb0940ba1560da1c31c60ce0940000a70960a01460a40f51890920b00940000950a71460a00a10961d209f1f807815d0a80a91fa1fb1f30a409414f0a30ca0b80bd09200e18311e07f1c70cd18d1561c50b913606e0c817b17d1051360001460960a00a414f0ca0da0d914e1c912318d0000950a71460960a01d215d0a81fa0a414f0ca1f807f0741c514e0da07f0000a709615d1d20a81fa0a40940d10db1c71c507f1830000960a01460a418214c0740cc0921830af0920000a70951460960a01d209f1f81470a20a40a519e1991fc1f20ff10305e0d30df1b90860531330120e11bf13618d16f0ca0ba18c18515d0c515d0001460960a00950a71031470a50a20b00ae0b7,
0x1560ae0bb0901581b60000a00a10950a70960e30a40f50a308e1470a91fc0d80dd07801804517b1570eb1b41051071dc1b61240d91c21c20000a11460960a00950a70450e30a40f50a308e1fc0d80dd0780b20b014b14c1051071241dc17b0000960a00a11460a71fc0780e30a20a31471f120208e0a80a90ef0eb1fa08c1570180450b10b20b01360c817b1111070e30000960a01461870ba14e12107413e19118c0af1360000a10a00a70960951fc0f50a51f20ab0e00f10f30840451e41360861c11210741f716b13d11b1091dc1241d00e31a51a41e90fd0980e30000a10950a704501813606a2011f51f411810c01d1a71001dc1a51240530e11cf13600009611b11d06a06a0000a70960451e91f511a11b06a1360000950a710310101d1e90000960a00950a70841fc0f50a51f20f30f11a31ac10310101d1e40000a00960950a71fc0f50a51f20f30f10ab1f809f1fa1b908408605313301217212313e1151ac10d0840000a710d11b1181f410d00009606a1e410d10d0000960a7103,
0x1691db0ca00d0291771880c711d0000960a00a70a30f50d30f31a61800001580a20a40a51f21580000a108e20214204604d1eb15818015800010711911b1eb1eb0000950a70941460a10a00961470a80f508e0250f810505b02811a1581570b10b20b017919611e0c70d11561810db1351f11b01c60ed1580000a70960a11460a01470a80f50cf0d00ce1b314c1c30cd0ea0ae1581560bb08c0911580000940950a70961460a10a01470a90f520204d04608e0e90cf0d00ce11e1d114c0290b00321db03511a1161890ca17f1800b70c91f01800000940950a70961460a00a11470a90a80f520204d04608e1570b10b20b01951960290ca0321db03511a1161c618011e0c70d11560db0e91b00e90000a00960a70a10e30a40f50a32021c21b604a04604d0940940000a11460960a00950a70e30a40f50a308e2021fc0d80dd0781b60eb1570b20b014b14c10510700e1dc1b60000950a70961460a00a10e30a41470a81c21fb0f50a308e2020a91fc0d80dd0781b41051071dc1b600e0d914c,
0xa50ab09f13310d0121fa1c11720ee0f11ce1bb19e02c0df0e11030ff0381ab1b210e02c0000a00950960460a71f80a30f50a41b90760a50ab09f13310d1fa12313e1151ce1ac0ee1c10001c10460460000950960090461f80460001460960a00a10950940a703a1421580a30f50a40a50ab07c0291f51f41000fe0191730071661030fb0b00ae09717510b1710be0c215f1b91c100d0f10f218f1aa1a80bb0e415b1c10000960a00a70a30f50f40d30f315f1aa1a80e415f0000a00960950a709403503a07c1421580a30f50a40a50ab1eb10510810900719f02811a0d40f40d30f30291d51b70ee0290000a70950a10960a014603a07c1580a30f50a40a50ab1f716b03510518a1660b003500009509603a04d1f803a0000960a00a70941421580a30f50a40a50ab11d1eb1f51041030ff07c07c0000950961420651f71420000960a00a10950a71800a30f50a40a50ab1b91c119f0ee0f10f21a60df1d011d2011f51f402910c1db1a81010e11aa11d0000950a71460a00960a111d1b7116,
0xdc0da14f1c51560ca0bd1270b91980db0000960a10941460a01f20a21470a92021540081240db1560ba0bb0b91c918f1ff0ae1521530d70db0000a11460940960a01f20a22021540081240db0d911e1d500c0740cd1500db0000950a11460940960a01f809f00e02c1f20a21470a81fa1fb1541c91560db0d911e1d512307400c1500cd1540001460960a00460a21650ba0cc0d80d714e1c91231c90000960a00a11460940461f20a21470a91540300dc0da0d50ed14f1560ca0bd0b919812313e1cb1540001460940960460a00a11f20a21520d90d71561650ba0bb0b90dc0d519814f12313e0c81cb1570cf1540000941460460960a01f20a215214f0dc0dd1d511e07418c1520001460940a00a11f20a20ca0b80bd0c80f615711e1520ce0b91541561520000a00960a70f50a40a51f21f20000a00960a70460950a30f502c0d30f31bb02c0000960a00950460a70a30f50a40a50ab1fa09f1f81b907613301210d02c0f20e51ac1ab10102c0000a00950460960a71f80a30f50a41b9076,
0x14d0a30f50a40a50ab1540080fc1060990fc0001460460960a00ae0af0b60b518c16f1700c81061741700000a11460960a01542021f20a214d0910af14e07413e1c51500e214d0000a10460960a014d1f01f20910b50b60a21470a808c14e1840dc12d14f1890c814e0000961460a00a21470a808c0900910910000460960a01460a21470a808c0741271c50d80dc0dd11e15018c0cd0ca0911530ae1c50000461460960a00a10941f20a22021540081240db1f11cb1910741271c714d1c50ba0bb0b90eb18f1570ae0af0c11531501550cc0d10de00c14d0000a00a10961460461f20a214e0ca0ba0b414f1870eb1571c60b11351911910000460960a00a10941461f20a220215400807413e0e21c71500eb0b30af1571920b11c70000941540081240d10cd00c07a0e20e20001460a00a10460960950a70941f20a20db1f114708e2021540081240ef0d60ed14f1cb0ca0bd13e1980b91560ea1c70761b705b16d0f91cb00011911a1161b71b70000460960a00a11460941f20a21541240db,
0xb10b20b00c80c316a1851041030ff12d07d17a0381001121b112d0000a10a70960a014614d0a30f50a408c1f00b61ba0d20e103d1fe0b10c315915900004609514d0a31541241bb1ba0f11ba0001460460960a00940950a714d0a30f50a40a50ab15412412d1891680ca16a10410311307d1f41fe10913305b1fe0000460950a303d1bd0f103d0000a70a11460460960a014d0a30f50a408c1f00a50ab07e0e80ae0b60b505412d18a0b20c816a1041030ff17c0b60000a70a00960a114604609509415400807e0af1f713d1271881f014d0a30f50a41241930b218a12d0540c40bf18e0ca0e51bd0f10f31630e70e81d60e80000e40e515b0e50001460940a10b30af1930af0000a11460960a00460940950a715412714d0a30f50a408c1f00a50ab00812407413e11517016c0b319218f0b10c90c01741871670cb10210010e01b05d1dc07e13311319c07e0000a10461460960a00950a714d0a30f50a408c1f00a50ab16c18c0ca0c817418b12d0fc19a0e40e515b16c0000a00a7096095,
0xa00a709609514d0a30f50a40a50ab1540080fe1f60980fd1f60000960a00a70e114d0a30f50a40a50ab1541271331f41c01a31031c00000960a00460950a70e114d0a30f50a40a50ab1541241dc1331f51a31091330000a70960a004609514d0a30f51541240d30f31bb0e10000a70950461dc1df1001330000960a00a704609515412714d0a30f50a40a50ab1241c01f41ac19f0f10f206f1bb1c00000a70a00960950460f50d20e11bd13306f1f71d713e06f0000a711b1181f41f40000960a00950a70460a10a30f50a40a50ab1bf1be1c00f11331ac10d11b0762011c00000960a00460950a714d0a30f50a40a50ab15412408c1590fe15c1271bf19b0f10f31001ac1dc11b1181f419b0000a10a70960a014d0a30f50a408c0fe1f00a50ab1ba12d1690d20d31fe0c918515c0c415c0000a00460a709609514d0a30f50a40a50ab1540081241030fb1dc0990fe0fe0000460960a01461851840ca1850000a10a71460460a009409614d1ba0df1590a30f50a408c1f00a50ab154124,
0x961460a00a10941540a32020a20d80dc0dd14c1c30b013e1571d10cf1c30000950a71541460460960a01f81fa1fb0a40f509214f0d80dc0dd1c311e07418c1fb0000a70960a01461540a40f50ca0b80920920000a00960950460a81470a20a41f20fa1f802c0531b90d30f305e05e0000a70951540960a80f415a1210970070fa0fa0000951540940a71460460960a00a81470a21f20d40f40d30f31bb19e17d00d1041660191b514a0b01001130b31a51740ee0ca1621871640c00f40000961460950460a70a10a01540940a81470a21f20a50a40f219e16a0e00f10ca19d1271df1021001a50d21811f00c80cb17415a10e0ec1d31a013d15a0001461540960a00ca0b80bd18117e0b91810000a71541460940a00960a10460950a81470a21f20a41f40ff1ac19f0071660f10f21270b00ae1bf06f1bb0530140af1931881bd0e50bb0f20001540b71540000a00a704609514609612400814d0a30f50a40a50ab19b0e11c01f619d1691db0f10ca0ba0b419e18e1f40b71a30ff10016e0b7,
0x8e01411a11a0001470a80a80000a30a108e08e0000a30a12022020000a20a00961471470001030a30a30001030a20a20000a00960950460140a70f50a40a50f319e1031171a21030000941540460960a00140a70970f50a40a50ab1f20e00f10f31d40ec15116a1f41031a30f30001541460a10a00ca1510b00b81631f00cb1510000a00960a70950460140f50a40a50ab1211030fb1010971df02b1381150970000a00140a70960950f50a40a50ab1fb1a21210fd0981210000a00460a709609515405e1c50f51f20a40a50ab1a21f51270e00f10f319d1a311b10906a10c1dc1a50741dd0d21f70141d013d0140000a00950460a715409605e1c50f50a40a50ab1f51fb19e11c1071270071270000a10461461540960a005e1fb0a20a320214814f0ca14c08c0911140ae1c51821c50000960a00a10941541460ca0a32020a20b80bd14c1820ce13e1571950b114c0000a10941541460460960a00a32020a205e1c31f108c0eb0ef1570b10b20b019513e1481c60ca0ba135187148000,
0x13507411a08e04611607511a00013520213e1350001352020740740001030a80a30a00a10961460941540a22021fb04618214f1c31f108c0eb0ef1571c60b10b20b01951361351350001540960a01031460ca14c1820910ae1820000a81fb1fb00008e01411908e00008e014116116]
def tm_240b : ∀ v, v < 24 → (Tm 0x240b).testBit v = true → v < 5 ∨ (7 ≤ v ∧ (0x240b : Nat).testBit (v - 7) = true) := by decide
def rm_240b : ∀ v, v < 24 → (Rm 0x240b).testBit v = true → 5 ≤ v ∧ ¬ (7 ≤ v ∧ (0x240b : Nat).testBit (v - 7) = true) := by decide
def desc_240b : descOK 0x240b d_0x240b_d3 d_0x240b_d4r d_0x240b_d4k d_0x240b_d5 d_0x240b_dg = true := by decide +kernel
def cert_240b : checkRef 12 12 4095 255 554 49 (fullMask d_0x240b_fmask d_0x240b_d3 d_0x240b_d4r d_0x240b_d4k d_0x240b_d5 d_0x240b_dg) (inputs4 d_0x240b_d3 d_0x240b_d4r d_0x240b_d4k d_0x240b_d5 d_0x240b_dg) d_0x240b_chunks = true := by
  decide +kernel

def d_0x280b_fmask : Nat := 0x40056000000000000000000000000000000000000000000000000000800000000008c0000000000000000000000000000000000000000000000000000000008088888a02cfffffffffffffffffffffffffffffffffff
def d_0x280b_d3 : List Nat := [0x7,0xb,0x13,0xd,0x15,0x19,0x182,0x100082,0x40402,0x184,0x100084,0x504,0x40404,0x140004,0x188,0x100088,0x508,0x40408,0x140008,0x190,0x510,0x40410,0x140010]
def d_0x280b_d4r : List Nat := []
def d_0x280b_d4k : List Nat := [0xa82,0x400282,0x8882,0x18082,0x808082,0xc00082,0x22202,0x60202,0x1c02,0x80c02,0x5402,0x804402,0x880402,0x203002,0xe002,0x2a002,0x222002,0x602002,0x54002,0x444002,0x38002,0xa8002,0x70002,0xe0002,0x2a0002,0xa80002,0xa84,0x400284,0x8884,0x18084,0x808084,0xc00084,0x20304,0x201104,0x30104,0x220104,0xa00104,0x2a04,0x60204,0x440204,0x1c04,0x80c04,0x5404,0x804404,0x880404,0x3804,0x7004,0x203004,0xe004,0x406004,0x2a004,0x222004,0x602004,0x80c004,0x54004,0x444004,0xa8004,0x70004,0xe0004,0x2a0004,0xa80004,0x700004,0x20308,0x11108,0x201108,0x30108,0x220108,0xa00108,0xe08,0x2a08,0x402208,0x60208,0x440208,0x1c08,0x80c08,0x5408,0x880408,0x3808,0x101808,0xa808,0x180808,0x7008,0x111008,0x301008,0x2a008,0x602008,0x80c008,0x54008,0x444008,0xc04008,0xa8008,0x888008,0xe0008,0x380008,0x700008,0x20310,0x30110,0x220110,0xa00110,0xe10,0x402210,0x1c10,0x80c10,0x5410,0x804410,0x880410,0x101810,0xa810,0x180810,0x111010,0x301010,0xe010,0x406010,0x2a010,0x222010,0x1c010,0x38010,0xa8010,0xe0010,0x380010,0x700010]
def d_0x280b_d5 : List Nat := [0x21e,0x40001e,0x80001e,0x10010e,0x10020e,0x1040e,0x10040e,0x20040e,0x40040e,0x1080e,0x2080e,0x90000e,0x916,0x40116,0x80116,0x100116,0x400116,0x10216,0x100216,0x801016,0x90016,0x40906,0x400906,0x102106,0x104106,0x108106,0x480106,0x81206,0x104206,0x108206,0x208206,0x90206,0x900206,0x108406,0x208406,0x410406,0x120406,0x810806,0x902006,0x920006,0x411a,0x4011a,0x40011a,0x4081a,0x40101a,0x490a,0x8410a,0x48010a,0x10420a,0x10820a,0x20820a,0x9020a,0x21020a,0x90020a,0x10840a,0x20840a,0x40840a,0x21040a,0x41040a,0x12040a,0x42040a,0x2480a,0x20480a,0x21080a,0x81080a,0x42080a,0x82080a,0x24080a,0x42100a,0x84100a,0x48100a,0x84200a,0x24800a,0x49000a,0x92000a,0x4912,0x40912,0x400912,0x42112,0x82112,0x84112,0x48112,0x408112,0x480112,0x81212,0x208212,0x810212,0x120412,0x420412,0x420812,0x240812,0x840812,0x49012,0x421012,0x841012,0x481012,0x842012,0x920012,0x49c,0x109c,0x409c,0x4009c,0x8009c,0x20009c,0x121c,0x8021c,0x20021c,0x80021c,0x80101c,0x248c,0x2048c,0x20048c,0x8108c,0x20408c,0x80120c,0x8420c,0x10420c,0x20420c,0x10820c,0x21020c,0x81020c,0x90020c,0x1240c,0x10240c,0x10840c,0x40840c,0x21040c,0x41040c,0x12040c,0x42040c,0x82100c,0x84100c,0x48100c,0x81200c,0x92000c,0x21094,0x41094,0x42094,0x204094,0x240094,0x4914,0x40914,0x42114,0x82114,0x84114,0x48114,0x408114,0x480114,0x9214,0x81214,0x801214,0x208214,0x90214,0x210214,0x900214,0x408414,0x210414,0x120414,0x420414,0x810814,0x820814,0x240814,0x840814,0x821014,0x841014,0x812014,0x20498,0x200498,0x21098,0x41098,0x81098,0x42098,0x82098,0x84098,0x204098,0x240098,0x40918,0x801218,0x84218,0x208218,0x90218,0x210218,0x810218,0x210818,0x840818,0x421018,0x92018,0x812018,0x490018]
def d_0x280b_dg : List Nat := [0x114051c,0x214051a,0x214049a,0x3140496,0x3140196,0x3100596,0x3040596,0x414048e,0x414018e,0x410058e,0x404058e,0x704041f,0x814001f,0xa10009f,0x1200019f,0x1400051f]
def d_0x280b_chunks : List Nat := [
0xb50b61f61ea08d1a012f0ec0db18419e19f0c410c1691ea00000c03102e0040a406605d02f07507103f05a03d03800b0a601b01900e06906105406305c01608a0f80fa19f0db1ea0ae0ef1f00b31da11f1261bb1ea00006705c06105406905b07406f0330a607606b0440a70a306606207c04608708506803e03801008a06405f0200a10360340231bc12612f1ea18412a0c40d11ba1530ea1ea00006b0a70a60a30a209d15b15b00006605d02f0050830590a108a04203a03008607b0510a40990fa0ac1b71f00de1aa09a1f000007807706906705c03803b05a0a20a600506605d02f0a108a08305907506c04203a03008607b0510a41980f50920b71e00b20b31f30990ac0db1f01b70df0ff1aa08d0000520500a809105a06703803b08a0a305f05c0040a60051fd0b31e00b61f71d809d0b109200004f1f90a80a80000011f90a70a700003800408d09209809c1f91f900008b08c0a60a600008a08c0a508a00008908c0a30a300008a08b0a40a400008908b0a20a200008908a0a10a1,
0xfe1b61a90000a40a20a603b1f21f30b21f200000503b07206b01e0a70a306603000303702f02605f05c06105d00c07006207807706907e00d0130100040a201c01b01501400f07507103f01608007c01902d02c02407b0a60a408207d02908a00a0090060b10990ac1930b50b61f61831e70db0d80da1a009a0f810d1161a319e1f10e60e511019512012b19c1d011b19c00003102e06603000303702f02605f00406105d00c06703807507103f06305c01608007c02301c02d02c02401b01900e07e08a0a407f02b08207b02701501400f00a0090060650600290a619f0fa0f60f91a00d916a1e01101df12012712b11f19d1ec1e710511b1e81e700006105406905b03d03800b08a07606b04405a07c04608708506806505f0280a70a20a30590520310a80a104204103712612f1b91840ae0c40d116a1ee1550ce16a0000a100503b08a0a605f05c06906805b07807006206605d02f07606b0440a70a301301003102e0040a408507c04603603402307206d0200a213215b0b10990ac193,
0x1df12011f1d51941d40ae1370a91e61820bc0ba15818c0cd0c711e1841911280c700002301c02d02c02404d04b03605e02704904301000a00900601501400f0650600290a612712b12d1e61dd11b1051e81e60000040a608a0a40050b509d0b10991930ac19300006603000303702f02606706105d00c04e04d04208605107e07b00d05a06906805b03d03800b0430a60a401900e05805402a08507c04606305c01606505e02701c01b01507006c01208207f02b08a0db0d80da1981bc09a0f80ae0f21aa1a30b31151da19711f1251211bb1ca0e611c1d61a300005008e00507807706705c03808a0a40390a60a206906805b05a03b07606b0440a70a304e04d0420590520310a80a103000303702f0261ea19c09d1fa0ac1f20b31161f70b71e019615a12f0ae0a91840cf1550d80da1a91ea00008a0a30a603b1f61f70b61f700005a0690610390a70a30a203d03800b0a603b05805402a0570520200a80a107b02703603402307006c01208207f02b0a40b712615a1da0a910a1521a90ea,
0x660620860830590a80a106502703702d06405e01f0a204d04b0360340230490430100a612612f1b91b80ae12a1581801650cc16311210c1dd1dd00007807006206806604d0490440110a70a30c90d018018000005c0a407807706105406905b05a07606b0440a70a303302e00b08a0860830590a80a106204b04e04206806604d03e0380100a60670640400a203603402316f0b31e019613012612f16a0ae1841b815812a0cd0cf0d01dc17910c17900004e04207507103f07807706105406905b07606b0440a703d03803302e00b04a01605a06203408007c0520a40860830590a80490430100a607e08a0a30a104704600a06806604d01501400f01b01900e06306001a0a21f11141100c713012612f16a1841941b91b81de0ae12a1201371581dd1440c10d01050c216f16f00006305c01608007c01b01900e03d00b0a607e03308a05a0520a40a203b04003901e08107902101d0071f90860830590a80a107d03c04d04b03603402304704600a07606b0440a708407f03e0a307107001c,
0x1231b900002d02508107902101d0071f907604c07306d0280a204d04b03603b0860830590a80a103c0390080a70a305a00f00e00a03d03800b08a0bb0bc0ba17a16b0cd0a915817d0ae11d1b917a00008807906c06a00206703805a04e04d04208607b01b01900e05405300f06305c0160a608108002405705101f0a80a202101d0071f901a01703c0390080a70a307507103f0bd0b91dd1e00b311416616411f1221df10e1620ba17c17d0cb1dd00003d03803302e00b08a05a0860830590520a80a40a20a103b04003901e0a70a304d04b0361b91b80ae1581370a91641821eb12d16400002d02501d1f904d04b03604c0450270a20bb0cd16416400005705101f0a80a204003901e0a70a303702d03603402304c04902b0a616218210c12c1291eb1eb00008807906c06a0021f906703805a05605101806305c0160a607507103f08007c0a80a70a207e08a0a30a101b01900e1790bd0b91dd1e00b31101611df0cb12011f1ee1440c214400006105406906805b03d03803302e00b08a05a,
0xdc1441dd1b80b31e01961300ae13216a0ec0df1581571510be16a0000a204e04203b08001908507c04604003901e0a403302e00b08a04d04b03703602d04a0440170a70a307607304c0a60780770691f111417a1620f50a90c30c41821d11941b812d12c1811ed1e61301b800001905305802a06906105406305c01604a04401703c0390080a70a30650600290a608507c04604d04b03600f00e00a08307d03208a07606f0480a201c01b0150130100040a401401200911f1221251261df18117d1e812112d0c01d117710909b19e0dd1d10000520a806d0a40a20a10780770691371390f50f500001b01900e05300f06906105406305c0160a60090070021f901a01703c0390080a70a303b04103f02c07306d0280a21b911f1221261df1620b817c17d0a90ca16b16200008607b05705101f0a80a208108002416616210e16200003d03800b08a05a0090070021f90860830590a80a103401204203a03003e01103c00804003901e0a70a30230210141b91640ae0b81580be0bf17f17d182,
0x15e00005008e00503905a03b05903103a03004103704e04d04208807906a07507103f03d03800b01b00e06906105405300f04a04401a0170080a708504607c01902101d0071f90a60a208a0a30570520200a80a108707a05d08108002406305c0160a416a1fa1f20ac0b31f419615a0ae0a91550bf0ce0cf1600bd0cb1871da10310b10615f15915e1041200ba1331520dc0ed1a20ce00001b01900e05300f05805402a04a0440170a703c0390080a608507c04600a00900608207b0270a311f1221251811e11210fc18709e18700003c03900800f00e04704600a03d00b07606b0440a70a206105407807706906705c0380a61571e11011021da1601261161e016000000f00e04704600a03d00b07606b0440a70a306105407807706906705c0380a611d11e1da18410b1301e015700000503102e06600303702f02605f00406100c08707a05d06705c03807706905a0a60a208a0a40a307807006207506c03a08305907f05508607b0510a80a10340300120b10990ac19f0fa0f60f91a00d9,
0x7103f01c01b01501301000402302101407206d0200800240a60a208a0a40a10a308101d08807906a1f90b31f41960990ad0f20db1a00f81161150fb1da1971a111f1221261211bb1e90ef0e619e1071ae0ed1331a30bc0bd1ea1e900005008e00506605d03000303702f02605a03b03d00b01b01900e05802a06105405300f06706305c01606505e02703c03900807807706907507103f0a208a0a407306d0280a107006c01202d02501d1f903e0380100a607206b01e0a70a30230210140b10b21fa1f219615a0ac0db0d80da0ae0a914e09e1da10310a10b1061e01a21a81e11300ef1321540fe0bb1dc1831231a200005300f05802a06906105403c0390080a606505e02708a00a0090061221251261e11ca0fc09e09e00008807906c06a00207507103f08607b05601808108002405705101f0a80a102101d0071f903d03800b0a601b01900e05405300f01a0170080a70a30bd0b90cb15114d0ed14e0ba15e1da11f12217c14e00001b01900e05405300f01a0170080a70a210310615e,
0x6b0440a70a308807906c06a0021f908607b0510a80a21931f70b71f80ce1a21e91f30990ac0db0d80da1a009a0f80fa0fb1971d91f013012f12a0ae1840bd0b91661f30000a408607b0510a80a205a08107901d1f908708506803e03801008a06405e01f0a10360340231c81351660ae0bc0d11ba14f0ea0ae00003b04203a0300590520310a80a21c80a90bf16c1c80000a103e0390110a70a308507c0460340300120860830590a80a21ee17f0c40be17b1c800006703805a0510520a80a40a20a10070021f903b03c0390080a70a300a00900606502707e07b00d0a603703602d07c01906405e01f06305c01608a0810800241bc0ae1351f01370b80a917d11b1ca1e212c1201c81bb0ed1f000005300f06906105406705c03808a05a0510520a80a40a20a10090070021f903b03c0390080a70a31221261bc0ae1351370b80a917d19700005a03b04e04d04206602f05f00c07807706805b08707a05d03d03804804300b01900e05300f06906105408507c04606305c01608407d03c075,
0x4600a05705001e0a70a80a102d02501d1f907306d0280a207507103f04a0450180a406305c0160a608007c01908407e03d08a0d40e00e114a0bb16b1101a41df0e31201d50e300004704600a00900605e0450a608a0a406806604d11e11b19b19a0f30f000007807706906805b06e00806b00a00900608807906c06a00208707a05d0a70a303b03a0300860830a10590520310a80a203702f02604e04204c02704d04b03604003901e08a05705101f0a402d02c08108002404a0450180a613012f17e14111b0d70d313c0fb1ab0ad13e0a90bf15816c0f91141e519a0f01c21a712b10e1e31e500008a0510180560500170a80a70a104102c07507103f08108002401900e05705202006f0a60a30a202d02501d01c01b01506505e02702b0280130a40780700621ef1370ef1a514910f11010e0c21ad15d0d51091a81ab0ec1ab0000510a80a40a20a11f90a71350930d800005a08a00503000303702605f05c0040a406100c02f08707a05d03302e00b0a607807706906805b066062034076,
0x1708a0550500110a70a80a101c01b0151ef1370a917d11e11b12b1e519b0f80fa0fb1991e21b117b1200f20be1c11480e61990001f908504604003905701e0560500a80a104a0440170a70a302101402508107901d02301c08007c01902d02c02408207f02b08a0bc0c40c318214a1491811230d50d60e812012b1d612b00000900706c06a00206e06b0080a70a10d20d31470d30000a403001206606203404e04d04204904401108a0860830590a80a202302101408508104b06405e01f0a619b0e70be1c50f00f20eb1141c017b1231131e419b0000520310860830590a80a104e04d0420870850680450a608a0a41b11581140f419a1c50000550500a803e0390110a306101507807006202301406e06b0080a70a102201f00d08a02101d00714817f0e70ec1231471c50d40e70000a303b03a0301f90520310a206605d03702f02604e04d04203c03908a06e06b0080a708807906a0860830590a80a10ad13e0a90bf09516c0fa0f91140e31be1470f00d715809500002100700f00e047,
0x6e0320a20550520130a401401200911e11b12b13f1c61510c10d60d714a1470cd0e51721ac0fd17200000700203c0390a304704600a00900604804500d08a01501400f03603402306e06b00805705001e0a70a808807906a02d02501d1f908207d0290a10b817d11e11b12b1c610e0e50ea14714a0d70bb1561560000520130a40550500110a70a80a101400903403001207406e0320a21ac1480fd0be17210e00003908a0a30a103b0590520310a80a21f90a704203a0300ad13e0a916c0940bf1e300006c06a0020a303b03a03005903104e04d0421f905001e0a70a10570520200a80a207902101d00708603c03900808102404704600a0090060560510a404a0450180a601b00e08007c01907e07b00d08a0d80b80b90d31990ad13e0a90bf16c1140950bc14a1670d60d41aa1be10e11e11b1a51e30e21201c71670001e509509500003b03c0390080a304704600a00900606100c06602f08707a05d07e07b00d0a60520310a40860830590a208007c01904e04d04203403001204a044,
0xba0c114a13f0d60d41211d01d000008806c06a00208607b05108107904203a03005705001e02101d0071f90520a80a40a20a103c0390080a70a303b0bd0b91511350d60ff14a1e30ba13717d0a90ff00003007503a06c00207b05108a03108807906a03b04e04204103705001e05705202007306d0280a402d02502101d0071f902a02600c04c0450270a103c0390080a70a304d03604704600a0860830590a80a204804300b0a608508104b1670ff1001720bd0b90931e31511ef1371b10d60d70a90f20f114a1ad1b00bb0ba0f715017d0cd11e17b1db1131130000a70090070021f91720930d30b817200008a0a20590520310a403b04e04d04204103703c0390080a30210071f904704600a05701e07606b04408107901d07507103f08607b0510560500170a80a70a108007c0191e31ef1371b10a90f20f115617217d0ba0c114a14b0d60ef1511490c31720000060440a304804500d08a08607b05104704600a08101d08807906a05705001e0a806b0080a70a104d04b03601500f074,
0xa40a20a103e03901108a0660620341730bc14a1830d50d41231a813b1bf0eb17300008605908307d08808007103503201a0a20550500a80a103e03901108a02401c02302101407206b01e0a70a315817311116e0181481bf0c612318317300006606203407107001c06305e0180a40eb0e91a601800003c03906e06b0080a70a303b04203a03006705c0380a606605d02f07807706907406d0310a217d17e0a90bf1301e00fa11616d17e0000a700900706c06a0021f90930b80b90d30d30000a40a20a601b01900e05300f05802a0690610540080a708a0a30a10090070021f91f111311f12212512617c0d209313d0b817c00006605d03000303702f02606305c0160a60750710090070021f903c03901a0170080a70a303b04103f02c07306d0280a20ff1d00fa0f60f91df0d81100b817d17c0a90ca16b17c0000a20590520310a403b04e04d04204103703c0390081f904700a05705001e0a80440a70a30a108107902101d00708507c04608207d02908a1e31ef1371b10a90f20f117d,
0x11e1571da10a10b1061e01301410d70fe13e1ee17412b0ef0d01581490f20c21c118f12017400003b04203a03002f00307406d03107006c01203e0380100a602301407206b0a70a304003901e08a1f902d02502101d0070290a40a20a10a90bf1a810c0f616d0fe1dc1231831c20bb0d50d413a0fe0000860830590a80a108107901d1f908708506807206b01e0a70a306405f0200a202101403603402303e0380100a61731bf1580bc0d118316812310c1dc10c00002d02508107901d1f907306d02806506008207d0290a20880800710550500a70a80a103e03901108a06101506606203407406f0330a30ea0bb0bc16b1701711110181481bf0c512a18e1bf0000570500a80a107206b01e0a70a303603402302101403e03901108a14a1830ea1231bf0ea00007406d0310a216d17317300003b0750710590520310560500170a80a704203704103f02c0280a40a20a10ad0ef1551490f10ca1361a80000810791f90570500a807206b01e0a70a302d02501d00702302101406505e027032,
0x7606f0480a21c017d0ba14a0d50d60d41511be0ad0730c30c40c01490ef1411301e00f811611517707300004102c0560500170a807507103f06b0a708a0a306d0a40a20a107807706906705c0380a61ee0730ca1490ef1411391301161e007300007306d0280a40a20a107507103f02a02600c01a01700808a03d03800b0a601b01900e1541360ef0f71bd1da11f07300008a0a103c0390080a303b1f90a713d17d0a909409617d00000f00e04700a03d00b06105406705c0380a607807706908806a08607b05108107901d07c04608708507206b01e0a31f90a705f0a40a202302101404e0420590520310a80a106203406806604d04904401108a11d11e1571da10b1e01301410d71510bc0c40d11831ee0941381230cf1550eb0f31c01c000000900706c0021f904704600a00b05802a06105405300f05c0380a607807706906b08807906a03906706003c0a207507103f0680660860830590560500a80a70a104e04d04201b00e04a04401708a08407e03d0a308007c0190b80b917e11d,
0x1340af0f80fa0fb1d91b117b1180f20f10cd1451450000500a70510a80a40a20a100103000305f05c03102e0040a606605d02f0c91341350af0f61d81d71190c900004f05a03d00b06705c0380a605802a05405300f07706908707a05d0650600290a207206d02008a07807006202302101408407f03e0a30b00b31da1e010a10613011a1701cc0c91231910c900008e00505a08607b05108108807906a05705002d02501d0071f900e04700a03d00b05802a06105405300f06705c0380a60600290a207706907807006207604407206b01e08706808507c04602302101406505f0280a408a03e0390110a70a30420410370590520310a80a103b1f71fa1f80b117c0b31740730bd1510d60d714a0bb0ba17d11d11e1da10a10b1061e01701300c91c41c30f40e41231af1ef18017f0f11550a90e40001f905701e02d02508107902101d00708607b05103c03900803b08001908507c04600f00e00a0560500170a807507103f06b0a708a0a30a106705c0380a606105d00c07807706906805b,
0x6a03b05705001e0a70a802d02502101d0071f908407d03c08707a05f05c06605d05805402a02e0040a603002f00302708a0a30a104204103705905207406d0310a40780770690bd0b91510940d60d70a914514a0bb0ba09718c1ef11a1d81d90fa1251d71171420f11b11b21160bd00000104f0500a80a70a40a20a10af0b01340b000005f05c00406100c06605d03d03803302e00b0a605a03000302f0260590520310a402708a0a30a104204103709d1d80f80fa1da1d90b31171181b11420f11d900003b1f903c0390080a70a10ad09714609700005400f05b05304712212414514500005200408f1f90a71fb09409400003b0a914514500009819319300008108807906a05705001e0a802d02502101d0070a408a03c0390080a11f90a70d60d714a0bb0ba1451ef14609714500003b04f05a06906105403d03800b0a60ad0c91450b00b310b1da1450000500a700106100c06608707a05d03302e00b0a60520310a40860830590a80a202f02604e04204103704d04b03604c08a0a30a1,
0x13012f0c10c01901060000510a202e0040a60590520310a405d03000302f02604e04204103704c04502706505f02808a02d02501d1f904d04b03606603406405e01f04003d0220a30550500110a70a80a10620610151350f61d71b11191171180f20f11d91c91cd0bb12d0eb18618d1480c518600005802a06905405c00c08707a05d02e00403002f0030a60590520310a407506c03a04e04204103704c04502706505f02808a04d04b03602d02501d1f906405e01f0a30550500110a70a80a106101506606203407406f0330a21251261d80f80fa0fb1d71171310fd1f11b11000f20f11c91421cd12d0bb0eb1861480c50c81750c800005a07807706906805b04704600f00e00a07606f0480a20b31161150fd0c10c01770fd00006706003c0a60a30a20140120090810791f908007c01905701e0560500170a802101d00707507103f06e06b0080a70a118b15c0fd07f0bc0c314a1490d40ef1470fd00007e03d08407f03e0a20620610151761780c507f00006c00208607b051081088079,
0x3c0a300c05d02e0040a605903100302f02604204103706505e02708a0660500110a70a80a10550520130a403403001206101507807006207406f0330a21d818b0f80fa1d71b11171180f11ca0eb1481ac0be0c510d17507000008a03809003900805a02100704704600a05705001e08101d1f908407d03c0a305f05c0040a606602f08707a05d0a40860830590a80a208807906a04d04b03607606b0440a70a11ef1fc1460b30d40e114a0bc18c11a1d80fa0fb13c17b0d70cd14b13c00003b0390380901f904704600f00a05a05701e0a208107902101d00703002f00308607b05108407d08007c0560500170a80a705f05c0040a606706003c08a01b01900e06100c08707a05d04804500d0a108307e0330a406806604d0940a91060ad0971fc0ba0c10c00b314a1350d60d40f61511d30c311a1491d81d20e20f80fb14c1b30f30e20000a40a108a05a03d03800b06105405305f05c00403c0a60a207807706906805b04704600f00e00a07606f0480a31ef0c81860b31da10b1061d815c,
0x450a608a0a41ef1fc1461140e119a1fc0000a80a70a20a104203a03005f05c0040a607807706906605d02f07406d0310a31ee0940bf16d1d81301191890940000090070021f903b04203a03005f05c0040a607807706906605d02f07406d0310a30e20b80e80a90bf16d1d81301191890e800006605d02f0590520a807406d0310a20780770690fa16c16d11616d00003b05f05c00406706000c08707a05d05a07807706903c0a60a308407e03d0a201b01900e0620610150210140560170550500110a70a80a107507103f02402301c07206d0200a41ee13c0ad07d1d818b0700f80fb0b311615c07c17607f0c20c51071491480ef0e81ae0e80000810791f908007c01905701e0560500170a802101d00707507103f06e06b0080a70a10bc0c314a1490d40ef14707c00007807706908707a06605d02f08407d03c07406e0320a308107901d1f908007c01903403001205701e0560170550500110a70a80a102402301c13011a11918c18a0bc0c30be14a1491480e807d00005f05c067060,
0xb700003b0940b60b600000104f0b00b00000010940940000010980d30d300004f0980ab04f0000010980aa00100009809c1f30980000500390a708e00104f0941fa0af09909c0ab0d30e409400000108a04f00505405b05303b0090070021f904704600f00e00a04804500d0a303102e0040a603002f0030b40b51f51930ab0d30b009d0b10bd0e81221240940a91b10b80c10c018511709f1d70f609400005f05c06100c06605d03d03800b03102e0040a605a03000303702f0260a403c0390080a70a100f00e04704600a04804500d08a1f11d80f80fa1da1d70b31171181b11ef1460e00e11c61b100003b0590520310a404e04d04204103704c04502708a0ad1b10f20f11c91b100007807706908707a06605d02e00403002f00303b08407e03d0a301b01900e0560500170a80a70a107507103f07406d03104508a04e04d04205b0530470a40a20a613011a1191d70f609f0a01fc0ad07c18f0c21490ef1cf0f219a1141081f11f100003809003c0390080a70a104e04d04204704600a,
0x9108407e03d05a07606f0480a408807906a0980f80fb1151161b41b50d707e00003b0980b806c0b706100c08707a05d09d07807706909108407e03d05a0a202e00409c0b00a601b01900e04e04209403702f02614005605001704f0010a80a70a104102c07507103f04c0450270d309f06505f0280b608a07406d0310b10a406806604d0ad07c0f20920f80fa0fb1161761d70c212e1181490ee0ef1c91cd1b20f309200008707a06605d02f14007b05109f0d30860830a30590520310b70b608a08101d08807906a09804e04205705001e04f0a807606b04406c0010a70a104d04b03611a1191cb1921ce0d60d70f214a14b0cd0f200006c06a0021f91430b906c0000090070021f91430b80b80000510b704f0d30a808a0a30a109f14314300014003102e0040b10b609c0b00a603002f00309d11709f1d70f609f00000509d0b10b10000b009c14009d09d00005a0910b305a00005004f0010a80a708a0a30a10b714014000005205004f0a80910b71fd0910000b009c09c00005a0940b7,
0x5f05c0040b10b609c0b00a603a05d1d805f00006605d02f14005911905d00009d0a90b106c03a16d03a00005905203103a0b70b60a80a30a918805900004203a0301430a70bf03a00003b0a70a90a90000a20a403c0390080b800f00e04704600a02100705705001e08101d1f905f05c0040b10b609c0b00a608707a06605d02f14007b05109f04f0d308a0860830590b70a80a308807906a09804d04b03607606b04406c0010a70a11ee0921ef1460e00e10d414a0bc07e1d811a1191cb1920d70cd14b0a700006100c08707a05d09d06805b078077069]
def tm_280b : ∀ v, v < 24 → (Tm 0x280b).testBit v = true → v < 5 ∨ (7 ≤ v ∧ (0x280b : Nat).testBit (v - 7) = true) := by decide
def rm_280b : ∀ v, v < 24 → (Rm 0x280b).testBit v = true → 5 ≤ v ∧ ¬ (7 ≤ v ∧ (0x280b : Nat).testBit (v - 7) = true) := by decide
def desc_280b : descOK 0x280b d_0x280b_d3 d_0x280b_d4r d_0x280b_d4k d_0x280b_d5 d_0x280b_dg = true := by decide +kernel
def cert_280b : checkRef 12 12 4095 255 164 112 (fullMask d_0x280b_fmask d_0x280b_d3 d_0x280b_d4r d_0x280b_d4k d_0x280b_d5 d_0x280b_dg) (inputs4 d_0x280b_d3 d_0x280b_d4r d_0x280b_d4k d_0x280b_d5 d_0x280b_dg) d_0x280b_chunks = true := by
  decide +kernel

def d_0x833_fmask : Nat := 0x1010556000000000000000000000000000000000000000000000000000000000000088c0000000000000000000000000000000000000000000000000000000000000888200cff7ffffffbf7ffffeff5ffffff7ffffffff
def d_0x833_d3 : List Nat := [0x7,0xb,0x13,0xd,0x15,0x19,0x182,0x882,0x184,0x884,0x1104,0x188,0x888,0x1108,0x1808,0x1110,0x1810]
def d_0x833_d4r : List Nat := []
def d_0x833_d4k : List Nat := [0x400282,0x18082,0x808082,0x110082,0x500082,0xc00082,0x40602,0x60202,0x5402,0x44402,0xc0402,0x203002,0x15002,0x602002,0x54002,0x444002,0xa8002,0x70002,0xe0002,0x2a0002,0x1c0002,0x400284,0x18084,0x808084,0x110084,0x500084,0xc00084,0x704,0x20304,0x800504,0x30104,0x220104,0xa00104,0x40604,0x440204,0x5404,0x44404,0xc0404,0x88804,0x180804,0x15004,0x406004,0x2a004,0x54004,0x444004,0xc04004,0x38004,0xa8004,0x888004,0x70004,0x150004,0xe0004,0x2a0004,0x1c0004,0x540004,0x380004,0x708,0x20308,0x800508,0x30108,0x220108,0xa00108,0xe08,0x40608,0x2a08,0x60208,0x440208,0x80c08,0x5408,0x44408,0xc0408,0x88808,0x180808,0x203008,0x111008,0x301008,0x2a008,0x54008,0x444008,0xc04008,0x888008,0x70008,0x150008,0xe0008,0x1c0008,0x540008,0x380008,0xa80008,0x20310,0x800510,0x30110,0x220110,0xa00110,0xe10,0x40610,0x60210,0x440210,0x80c10,0x44410,0xc0410,0x88810,0x180810,0x203010,0x15010,0x301010,0x54010,0x444010,0xc04010,0xa8010,0x888010,0x70010,0x150010,0xe0010,0x1c0010,0x540010,0xa80010,0xe00010]
def d_0x833_d5 : List Nat := [0x21e,0x41e,0x10001e,0x90e,0x1020e,0x10020e,0x1040e,0x2040e,0x10040e,0x40040e,0x40100e,0x41000e,0x916,0x80116,0x100116,0x400116,0x1216,0x10216,0x100216,0x10416,0x4906,0x400906,0x108106,0x108206,0x90206,0x210206,0x900206,0x108406,0x408406,0x410406,0x120406,0x420406,0x410806,0x810806,0x490006,0x920006,0x91a,0x10011a,0x1021a,0x8021a,0x80021a,0x10041a,0x40041a,0x490a,0x40090a,0x10210a,0x10810a,0x48010a,0x20820a,0x9020a,0x21020a,0x21040a,0x41040a,0x42040a,0x2480a,0x42080a,0x12400a,0x49000a,0x92000a,0x4912,0x400912,0x102112,0x84112,0x104112,0x108112,0x408112,0x480112,0x104212,0x108212,0x90212,0x810212,0x410412,0x120412,0x420412,0x490012,0x49c,0x109c,0x409c,0x20009c,0x421c,0x8021c,0x10021c,0x10041c,0x40041c,0x40101c,0x41001c,0x2048c,0x20048c,0x2108c,0x8108c,0x8120c,0x80120c,0x10420c,0x9020c,0x21020c,0x81020c,0x90020c,0x10240c,0x41040c,0x12040c,0x42040c,0x81200c,0x12400c,0x20494,0x200494,0x81094,0x84094,0x204094,0x104114,0x108114,0x480114,0x801214,0x84214,0x104214,0x204214,0x108214,0x90214,0x210214,0x810214,0x900214,0x410414,0x120414,0x420414,0x124014,0x2498,0x20498,0x200498,0x21098,0x81098,0x84098,0x104118,0x480118,0x9218,0x81218,0x801218,0x84218,0x104218,0x90218,0x210218,0x900218,0x410418]
def d_0x833_dg : List Nat := [0x104191c,0x204191a,0x204189a,0x3041896,0x3041196,0x3040996,0x3001996,0x404188e,0x404118e,0x404098e,0x704101f,0x804081f,0x12001999,0x12001995,0x1200198d,0x12001993,0x1200198b,0x12001987]
def d_0x833_chunks : List Nat := [
0x6906709904704402102901b03a01906d06802809f09801609d08309b03e03d02b0cb13a1281270cf0b50ee13e16b0d413e00003a01906f06b03d06d0670270990ee0f715208200005204c01709d1a008508500007106f05705604a04504000b09b00c00f06806500809f09e0990fe0fd1770a50a614a09c00004f04405705604a09b0980830d00de1ad0d000003c03b03803708809909d05604a05704f04404504000b09b1b91ae0de0f117708400000809f04c09e09a00f05404b0241b509b09d06f06b03a01903e03d02b06d0670270991421430a60ac1af0f70ee0f615208500000b00f08309a06806500809f09e09b09907105606f06b03d05204c01709d08916a0910a61b314a1b011311b0f71a008600000b09d08309b00c0a508d16a0a208900000c00f06806500809f09e09a0a70a815a15a0000071b509f09f0000011b509e09e00003700b08608908c0901b51b500008408509d09d00008308509c08300008208509a09a00008308409b09b000082084099099000082083098098,
0x3803708800c00f06603906b01a01700809f09e02b07106f05403e04500b09b06702707006d04809804400a03d01905705604604001608304e09d09a09904a04303a1b71b91bb1b00a50891ae0a70a815a10911311b1590b20b714f0cb0d00df0db17713b1400ec0cd0bd18814710c0db00004d09d08309b0cb08e16f0cb00000600506f06603202d00b09b06e03006d06702709800302e02503902f03d02b02609d09a09905505203408303f03e0360c40c50cb17613d13b0e20e40b00d41441991170cb00005704f04404504004303a03202d00b09b00303602e02506f06606e06703009804a04903f03902f0480420260990840f11770ce0dc1760e20e41240cb13d0bb0b014f14f00005204d01808303e03d02b02709b09909818f08f0d412412400009b09909d00f1af1b00a61b000003800809e08708d0911b608d00000600500303c03b03803708809b08303e03d02b04704402107006d04809905304e02009805705604a0c413e1bc1ad0b70cf1571390bd1ad00006f06603906c020,
0x9909809a0b70b51ab0b500000c00f08309d06603906b01a01700807106f05704a05605406d06702703e03d02b02901b09f09e09909809a0a50890a70a815a1b410911311b1591800d00b11a60fe0fd0fb16b08e1791520b70b51ab1a600007807500d09b0760740050e308f1790c617900000600502f02e00302c02401d1b507006d04809904904703501609d08309b05504e06e06703009806f06b03d05705604a03c03b0380370880c40c51ad0aa1570820b916b13c13d0d50bd1bc16b00009908309809a05404b0241b503202d00b09b02f00303602e02505204d01809d1201a90ac0c51760e20e41a60821a600001b00e03d03a01909f09e09909809a0b10b21ab0b100004d09d08309b08e16f1a900004504004903f04a04303a03202d00b06102f00303602e02505201806f03e03d02b06005a02605907800d07f07504d09d07607400508007206d06702709b05e05801608308107a06b17709c0fc0ef1760c80c50c708e1a60f70f617c0e61791a90c611d1801890d618000003c03b,
0x11919b18400008005907607400505b05800409b0c90c617517500000600502f02e00303002d00401b01900e04303a04a04901a01700809f09e09904804202609d04504000b06f06b05405002903f03603c03b03803708802708309a09805505203409b03e03d02b09211e0970c40c50961850ed0ef1171191491a71870b80b10b50f30fa0d01bc1311840d40f300006806506b07106f06603900f01a00809f09e09908306d06702709a03d02b05605403e05204c01709d0db1a609115a0a614a1420f70fe0eb0a81490920861b30b10b50971651121181a008600009409709700000b00f06606b03d01a01700809f07106f05403e07006504109e05204d06d06702700a00900604604201809d09908309b09804303a04903c03b03803708803f03902f05705604a05504e03009a16a1b10a815a1b410911311b1590b108509c0fe0fd0fb0d014d16b18f0b51520820e71a511e10c1191291bc0b00bd16615a00006f06b03e03d02b06d09b0990980d50d412912900003e03d02b02901b09f09e,
0xfe0fd1770d01380c60e809211e0e800003f02f00409b07006504109d03a03900607106f05604d08309a0980ea0e81841691a110711b1300e800009a05605403e06305c05004504004a03f04402103202d00b05304c01e09e06105903602e02502c02401d1b505809d08309b04804202609808007e06204904703507f07d0550991431181111230d01770fc0f017614c0c80c70aa16c1361000b915816c00009907f07504d09803f02f08005907607400503202d00b09b05b05800403602e02503a03900606005a0260831231380ea0c90c61761860c710719312300000809f00f03f02f03a03904504000b07f07508005907607400507e07b04709d03002d00409b06305005304d01f00a00900603602e02505104c01109e09902c02401d1b500d08309a06005a02609805d05c0150a61420a81b30f30ea0e81841870d00ed1380c90c61750d91691740f40f21351060c714b0aa12e1370b417400000600502f02e00303002d00409b0c40c51740ed00004303a04a04903f03002d00409d10c,
0x1a01700809f09e09a03d03a01902b02901b09b03002d00408304404300a04a04903f04804202609d0c40c51760e40e50e21411771bb1ae0b815910b1101691850ec1191a70c500004a04903f04504000b09b0fc1770bc0d017700003a00603f03902f03002d00408310710818514100000408309b03d01904a04303a07f07d05509801a01700809f09e04209d09a06206104906005b02709911c16917510b10c1411591450bc0b10b51510bc00003d03a01907607400507509a09904804206005a02609d08007e0620ee0e319f1461a71a811c11c00009900f09a00600502e00303202d03e03603902f04504000b09b03d01904804202609d04303a04903f05705604a05504e0300830911b017416a1b10a81b40e80c40c51760fa0ea0fc0921770d00940ee19f1a710c11911a1971b100003d02b03f03e03604604001609d03002d00408304a04303a11211719f18510c19f00000409d08309b16909409400007106f05705604a04504000b07f07504d07607400509d09908309b09809a16c,
0x5504e03005304c01e08307c07702809f09803603502c12d15f0c30c20aa0ab19718b13f0d707700004903f04504000b09d05705604a0ca0fc19e17811a17800006509e08309a0980660640021b50be08a12d0a916700001b01900e01a00809f0660021b506d06702706509e09a09803e03d02b07106404b05204c0170831780cc1320b10b508b0a916512d1120c218a17800009808304504200d09b04a04303a1ac1780ce17800003c03b03803708800603a01901a01700809f09806f06b03d06e06703009a1b509e03f03902f1b91bb0ca0cd1320b80b116708b0b00ca00008107306600207106404b00c00f08309b09803a00603f03902f03002d03602506105902e05b05801506305c05001301000409d05104c01109e09a03503302307206a05d05f01f06005a02609902c02401d1b508d0a20860ae0a90ad1b10a50890a70a81b40c508e17911e10710819b0e40e519c10f11119a15b0f50b614e1500aa08900000600503200b03602506105902f02e00303c03b03803708809906f06b,
0x6a01c03d02b03c03b03803708805104e01309b04a04303a03900601401200904804202609a03403101a09f09903f03e03611f0b11321960fd0eb15d1711aa0c20d50d20f61bc17f0b30af0e91631540ba15d00006b03d06f05605204c01709a04e09d08309b1b507106404b06806500809f09e09811311b15d1700ad0c213315d00003c03b03803708803e02b04a04303a06d06702708304604101709e09a06f06b03d1b91bb0d50d40b319615c11319600003a03f06f06603900600502f02e00303002d00409d1071081091220e10e219b10900000f03202d03602e02504504000b03c03b03803708804400a09d09909b04303a01a01700809f04109e09a09806f06b03d04a04903f06e06703008309312a0a819d0e416717812219e0fc1b91bb1ae0ec11f0b10b313212b0d50dc19812200005705604a04704402106600207106408305304c01e09e09a05404b02c02401d1b502609b09909811a10d0770a90ad12c15e0c10aa12212200006c06509e09a08107106404b02407b07301d1b5,
0x18f0ad1330c30d51951b91bc1ac11d0fd0bd0d119318112b0dd07200003c03b03803708809909d05704f04405504e03009b04a04903f04109e08309a0981821b91bb1ae0f118c1811260dc12b0dc00007106404b05705604a0700650410830c20de18c18c00005705606f03905402406800809f09e06e06703007006504106d09d09b06600207106404b1b504a04903d02b02608309a09803c03b03803708803f03e0360550520340990fd0eb0690c20c113318218c1730a90ad0dc0f612f1bc0b50ba15618200005504e03009b0660640021b518112d0a906906900009807006504109e09a03c03b03803708806f06b03d04a04903f04604201808312d1601261bc0d50dc18e12d00004303a05705604a04e09b0990980b30bd12612600007104b07f07504d04e09907b08107306405304c01e06909d09b01a01700809f09e02c02401d1b502b02901b02608309a0980ae0ad1381260c00c30b11341721320aa0d112f06900001700809e09805705606608306d06702709d07106404b06f06b,
0x1680fd0bb1bb06200008305b05800409d06306205701a01700809e09803d06b06a01c03c03b03803708805104e01309b06f06604a04303a03900601401200904804202609a06e06803109f09903f03e03611f19c0b10ff1320d50d21b91bc17f0eb0b30af0e91631550ba06a00007105201806806500809f09e09808107306406f06b03d07f07504d03c03b03803708807607400505705604a04e09d08309b11311b18f1301330c30d51951b91020fd17017000006600207106404b1b504d08309a0980a90ad13013000005404b02404804206005a0260830630620570c11921930e00e000000f03202d04504000b09d03f03e03603d03a01906f05605402406806500809f09e06600207106404b1b502608309805204d01809a12a0a819d19e11715d10b0dc11b0720c20c11330a90ad12f1610b516100004c05201807104b1b506806500809f07306406f06b03d07f07504d03c03b03803708808108007205705604a02b02901b06005a02605504e03009b04109e08309a09806206104912c,
0x609d09908309b09809a0b11320d51b81b91bc0fc0af16311e0af00008106600207106404b07f04d00602f00307b07303202d00b05304c01e03602e02502c02401d1b507c07502607607400509d09909a01a01700809f09e02901b03e03d02b09b0980830ae0a90ad11e1380e10e20c019d1341030aa12f16410211f0b11320d10d41ac13400006806500809f09e0980660640021b50be08a1330a908a00000c03202d04504000b06105902e03f03e03600207104b07f04d07b08107306405304c01e09e02c02401d1b507c07504804202607607400509909809a06709d08309b04a04303a06f06603903c03b0380370881610a719d19e1041170e01700620ae0a90ad1380c00c31340aa16416310211f1710b30eb1bb16300006806508107306407607400503d03a01907800d07c07502602b02901b04604205e05a01808301a01700809f09e06206105504e03009b09909807006d04809a05705604a04903f03c03b0380370881330c306a10210b18d1940d118e1901320dd0b10b5181125,
0x9808107306400600307800d07f07504d07607400504504000b05604a05704f04409b09909d0a70910a51341330c305b0e10e31a417e10207919e0fd0f11ae07800007e07b04702200d03c03b03803708809a09d05605403e05704f04407c07502609b05304d01f08302c02401d1161a20791b71b20fb10e17d1910bf07900005705604a04903f05304d01f03202d00b09d05504e03008302c02401d03602e02503503302307c07902a09b11a11919119d1970bf0d30e40f518307900005705604a04303a07f07504d08306102e08007405905b05800409d0950da11a18410c1950e510519c05b00003c03b03803708806f06b03d04404300a01a01700809f09e09d09908309b09809a1b81b20d510a13211f0b10da00004504009909809a07607400502f00303202d00b09d02e02503c03b03803708807c07502608305705604a03f03e03605504e03009b19e0af11f1020950e219d1631031b71b81940fd0da18109500001a01700809f09e06f06b03d03c03b03803708804a04903f03a039,
0x7502201f00d09d04804202609b07e07b0470781b612a0a50a81b31ae10e10a10d11919119d1970bf0c00e40e20d817d1a217b0f91ae00004504000b03a0190660021b506800809f09808107306404a04903f03c03b03803708809b09909d06b03d05704f04405204c01708307106f05607006504109e09a0ec19e15d10b16311e0a91330c30af1810fc1b91bb1ae0d50f118a12611b1601ae00005704a05504e03004d09d08309b07106f0560f80fd18116f12d11b18100003c03b03803708806f03d03f03902f05704f04401809d08306e06703009907f07504d09b08107a06b1b91bb1ae0d50b00f116d15317e0f80f800002f02e0030e216316300006806500809f09e0660640021b509d09908309b09809a05605403e02f02e00311f0af1330a913011e1180e215d15d00000100700809f09e09b0990980a30a41210a400003808700809f09e08309a09800c00600500300f04504200d04400a04a04303a09b09909d0781b612a0a50e10a81a30ec0ef1ae0ec00000c06806500809f09e,
0x3f03902f06e0670300991b612a0e20a81b319d11711316510b18e0ce1b91bc0eb0b015311700006b03d07106f05605204d01808311311b18f11300003d03a01b01900e09b0980830cd0cc1ac01b00007104b0680650660640021b501a01700809f09e03d03a01b01900e09b0980830c21631330a908b0b11320cd0cc1ac16300000c00f00809f09e09b0990980a50a61210a500003808700809f09e09800f08309a09d0611b612a1630a81b316300000c02f00303202d00b09d06105903602e0250a70910e219d1041030e006100000500300a00900600809f09e09b0990980e10e71210e700000c02f00303202d00b04904703503602e02509d02608309805704f04402c02401d1b505304d01f09a0780a70910a50e219d1841151031b212f10e0aa16216200003808700809f09e09802f02e00300f08309a09d1b612a0e20a81841b307800003808700809f09e09800c00f09a05704f04300a04402104a03f05304d03202d00b05504e03008302c02407301d03602502f02e00304903507c,
0x5605403e02c02401d04804202609b10e10d16f1910fd0fb0bf17b10e00000c02f00303202d00b03602e02504904703503c03b03803708808309a09d06f03905704f04404300a05402406806500809f09e09806600207106404b1b50e708b0780a70910e219d1841031151b71b20eb10e10a0750c20c11330a90ad16210300005301f02c02407b07301d01a01700809f09e09805204d01807c07502608308107a06b06709d09a0991ae19113001b0bf0c013218f1940b111414807500001a01700809f09809e0640021b500c00303202d00b09d03602e02504a04303a04604201808303c03b03803708806f06603f03902f06e0670300991631ae01b1320b10b508b0a91170a70910e219d1031bc0ce18e0191b71ba0eb0b015308b00003d03a01906d06702709a11310b16501900003c03b03803708806f06603f03902f06e0670300991b91bc0eb0b01531bc00008700809f09e09802e00300f03202d00b09d03e03606d02709a03d01904604201808304a04303a03c03b03803708806f066,
0x3808c09008908900008c09009000003808c08c00000100700c03202d00b09d02f02e0030a00a108a0a40900a506e0380a709110109319d0e203800003808700809f09e09800f08309a09d1b612a1090a81b303800009109309300009a0660021b506806507106404b01a01700809f09e09803c03b03803708803902f04209d08304303a04903f05705604a06e06703009905204d01809b06f06b03d10311e0a91330c21ae01b1320b10b510e16d0191b71b81ba0ce0b016e0ef0fc0fd15317a0f706e00005401901900004604201809d08309b04a04303a03c03b03803708803e03d02b18e16d0ce1b90f608216d00003d02b05605403e05204d01808311211818f05400005705604a04303a06d06702709a05204d01808303e03d02b10e11311a10c16518f11210e00003c03b03803708804a04303a08309a09d00c1b71b80ce10e1b41b20a710e00004f04704402109d05304d01f08305704a]
def tm_833 : ∀ v, v < 24 → (Tm 0x833).testBit v = true → v < 5 ∨ (7 ≤ v ∧ (0x833 : Nat).testBit (v - 7) = true) := by decide
def rm_833 : ∀ v, v < 24 → (Rm 0x833).testBit v = true → 5 ≤ v ∧ ¬ (7 ≤ v ∧ (0x833 : Nat).testBit (v - 7) = true) := by decide
def desc_833 : descOK 0x833 d_0x833_d3 d_0x833_d4r d_0x833_d4k d_0x833_d5 d_0x833_dg = true := by decide +kernel
def cert_833 : checkRef 12 12 4095 255 129 88 (fullMask d_0x833_fmask d_0x833_d3 d_0x833_d4r d_0x833_d4k d_0x833_d5 d_0x833_dg) (inputs4 d_0x833_d3 d_0x833_d4r d_0x833_d4k d_0x833_d5 d_0x833_dg) d_0x833_chunks = true := by
  decide +kernel

def d_0x893_fmask : Nat := 0x400000044000000040446000000000000000000000000000000000000000000000000000800000808088c00000000000000000000000000000000000000000000000000000800000008882248fffffffffffffffffffffffffffffffffff
def d_0x893_d3 : List Nat := [0x7,0xb,0x13,0xd,0x15,0x19,0x182,0x882,0x44002,0x184,0x884,0x44004,0x188,0x888,0x44008,0x190,0x44010]
def d_0x893_d4r : List Nat := []
def d_0x893_d4k : List Nat := [0x400282,0x18082,0x808082,0x110082,0x500082,0xc00082,0x40602,0x22202,0x60202,0x5402,0x804402,0xc0402,0x7002,0x203002,0x15002,0x301002,0xe002,0x406002,0x2a002,0x222002,0x602002,0xa8002,0x70002,0xe0002,0x1c0002,0x400284,0x18084,0x808084,0x110084,0x500084,0xc00084,0x704,0x20304,0x1504,0x800504,0x11104,0x201104,0x30104,0x220104,0xa00104,0xe04,0x40604,0x2a04,0x402204,0x440204,0x1c04,0x80c04,0x5404,0x804404,0xc0404,0x880404,0x3804,0x101804,0xa804,0x88804,0x180804,0x7004,0x203004,0x15004,0x301004,0xe004,0x406004,0x2a004,0x222004,0x602004,0x1c004,0xc04004,0xa8004,0x70004,0x150004,0xe0004,0x2a0004,0x1c0004,0x380004,0xa80004,0x808088,0xc00088,0x708,0x20308,0x1508,0x800508,0x11108,0x201108,0x30108,0x220108,0xa00108,0x2a08,0x440208,0x80c08,0x5408,0x804408,0xc0408,0x3808,0x101808,0xa808,0x88808,0x180808,0x7008,0x111008,0xe008,0x406008,0x2a008,0x602008,0x1c008,0x80c008,0xc04008,0x888008,0x150008,0xe0008,0x1c0008,0x540008,0x380008,0x710,0x20310,0x1510,0x800510,0x11110,0x201110,0x30110,0x220110,0xa00110,0xe10,0x40610,0x2a10,0x22210,0x60210,0x440210,0x1c10,0x80c10,0x5410,0x804410,0xc0410,0x880410,0x3810,0x101810,0xa810,0x88810,0x180810,0x7010,0x203010,0x15010,0x301010,0xe010,0x406010,0x2a010,0x222010,0x602010,0x1c010,0x80c010,0xc04010,0x888010,0x70010,0x150010,0xe0010,0x540010,0xa80010,0xe00010]
def d_0x893_d5 : List Nat := [0x9e,0x21e,0x41e,0x10001e,0x40001e,0x80001e,0x8020e,0x800216,0x10416,0x401016,0x4906,0x40906,0x400906,0x9206,0x81206,0x84206,0x208206,0x900206,0x408406,0x120406,0x24806,0x210806,0x410806,0x810806,0x420806,0x820806,0x409006,0x1021a,0x80021a,0x1041a,0x1201a,0x81001a,0x90001a,0x920a,0x8420a,0x10420a,0x10820a,0x9020a,0x1240a,0x40840a,0x42040a,0x2480a,0x20480a,0x41080a,0x84080a,0x4900a,0x84100a,0x84200a,0x90200a,0x92000a,0x400912,0x42112,0x82112,0x102112,0x84112,0x48112,0x108112,0x408112,0x84212,0x49012,0x841012,0x812012,0x49c,0x109c,0x209c,0x409c,0x4009c,0x8009c,0x20009c,0x121c,0x1021c,0x8021c,0x10021c,0x80021c,0x40041c,0x80101c,0x248c,0x2048c,0x20048c,0x2108c,0x4108c,0x8108c,0x4208c,0x2408c,0x8408c,0x20408c,0x24008c,0x40810c,0x920c,0x8120c,0x80120c,0x8420c,0x10420c,0x10820c,0x20820c,0x9020c,0x21020c,0x81020c,0x90020c,0x1240c,0x10240c,0x10840c,0x40840c,0x12040c,0x42040c,0x4900c,0x40900c,0x82100c,0x84100c,0x48100c,0x81200c,0x84200c,0x90200c,0x12400c,0x92000c,0x2494,0x20494,0x200494,0x21094,0x41094,0x81094,0x42094,0x82094,0x24094,0x84094,0x9214,0x81214,0x801214,0x84214,0x104214,0x108214,0x90214,0x210214,0x810214,0x900214,0x12414,0x102414,0x108414,0x208414,0x408414,0x210414,0x410414,0x120414,0x49014,0x821014,0x841014,0x812014,0x902014,0x248014,0x2498,0x20498,0x200498,0x21098,0x41098,0x81098,0x42098,0x82098,0x84098,0x204098,0x240098,0x9218,0x801218,0x104218,0x108218,0x90218,0x210218,0x810218,0x900218,0x108418,0x408418,0x410418,0x120418,0x409018,0x821018,0x92018,0x812018,0x490018]
def d_0x893_dg : List Nat := [0x104491c,0x204491a,0x204489a,0x3044896,0x404418e,0x404098e,0x400498e,0x804481d,0x804481b,0x8044817,0x804480f,0xb04411d,0xb04411b,0xb044117,0xb04410f,0xe00099d,0xe00099b,0xe000997,0xe00098f,0x1200099d,0x1200099b,0x12000997,0x1200098f]
def d_0x893_chunks : List Nat := [
0xd30d300004f06a0770d204f00002504f0580d102500001d0790810d00d000001d02502d0cf0cf00000206a06c0ce0ce00004e05a05b0cd0cd00004204d04e0cc0cc0000370410420cb0cb00003604b04d0ca0ca0000620700780c90c90000340620660c80c80000230340360c70c700001c0700710c60c600001c0230240c50c50000540610690c40c400001b02a02c0c30c30000150610620c20c200001501b01c0c10c100003b04604e0c00c000001907c0800bf0bf00000e01901b0be0be00003003a0420bd0bd0000120300340bc0bc00000603a03b0bb0bb00006a0790880ba0ba00004f06a0770b90b900002504f0580b80b800001d0790810b70b700001d02502d0b60b600000206a06c0b50b500003f0b403f0000010b30b300003f0b20b20000070b10070000010b00b000003f0af0af0000070ae0ae0000010ad0ad00003f0ac0ac0000070ab0ab0000010aa0aa00008b08c0a90a900008a08c0a808a00008a08b0a70a700008908c0a60a600008908b0a50a500008908a0a40a4,
0x4e05a05b0fd0fd00004d0660680fc0fc00004204d04e0fb0fb00004105805a0fa0fa0000370410420f90f900003604b04d0f80f80000710800880f70f700002402c02d0f60f60000620700780f50f50000340620660f40f40000230340360f30f300001c0700710f20f200001c0230240f10f10000540610690f00f000001b02a02c0ef0ef0000150610620ee0ee00001501b01c0ed0ed00004705305b0ec0ec00002104704b0eb0eb0000140210230ea0ea00000f0530540e90e900000f0140150e80e800004607c0850e70e700003b04604e0e60e600001907c0800e50e500000e01901b0e40e400000a0460470e30e300000a00e00f0e20e200003a06c0750e10e100001206c0700e00e00000090120140df0df00000603a03b0de0de00000600900a0dd0dd00005d07a0870dc0dc00002f05d0660db0db00002602f0370da0da00000c05d0610d90d900000c02602a0d80d800000507a07c0d70d700000500c00e0d60d600000302f0300d50d50000030050060d40d400006a079088,
0x7a07c12800500000500c00e12712700000302f03012612600000300500612512500005b06806912412400005a07507712312300004e05a05b12212200004204d04e12112100004105805a12012000004b08108511f11f00007108008811e11e00002408008111d11d00002402c02d11c11c00006207007811b11b00002303403611a11a00001c07007111911900001c02302411811800002a05405811711700001501b01c11611600004705305b11511500002104704b11411400001402102311311300000f05305411211200000f01401511111100003b04604e11011000001907c08010f10f00000e01901b10e10e00000a04604710d10d00003a06c07510c10c00000901201410b10b00005d07a08710a10a00002f05d06610910900002602f03710810800000c05d06110710700000c02602a10610600000507a07c10510500000500c00e10410400000302f03010310300000300500610210200006a07908810110100001d07908110001d0000680850870ff0ff00005b0680690fe0fe,
0xa40a50a60a708a0a915215200007808708815108700006808508715008500005a07507714f07700004204d04e14e04e00004105805a14d14d00003704104214c14c00004b08108514b04b00007108008814a08000002408008114914900002402c02d14814800006207007814707000003406206614606600002303403614503600001c07007114401c00001c02302414314300005406106914205400001b02a02c14114100001506106214001500001501b01c13f13f00004705305b13e04700002104704b13d13d00001402102313c13c00000f05305413b00f00000f01401513a13a00004607c08513904600003b04604e13803b00001907c08013701900000e01901b13600e00000a04604713500a00000a00e00f13413400003a06c07513313300003003a04213213200001203003413113100000901201413013000000603a03b12f12f00000600900a12e12e00005d07a08712d12d00002f05d06612c02f00002602f03712b02600000c05d06112a12a00000c02602a129129000005,
0xa50180510561751750000a501804504a1741740000a500d01f0221731730000a50a60a90861721720000a50a60a90821711710000a50a60a902b1701700000a50a60a902816f16f0000a50a60a907b16e16e0000a50a60a902716d16d0000a402206f07216c16c0000a403207d08316b16b0000a403206e07416a16a0000a402907d0821691690000a402906e0731681680000a40290600651671670000a401a0320351661660000a40310520591651650000a402006d0721641640000a405107b0861631630000a401f05e0641621620000a401804504a1611610000a400d0450481601600000a400d01f02215f15f0000a400806b06e15e15e0000a400803903c15d15d0000a400801701a15c15c0000a40a608a06f15b15b0000a40a608a02815a15a0000a40a608a07b1591590000a40a50a70451581580000a40a50a60a708a0a91571570000a40a50a60a708a0a91561560000a40a50a60a708a0a91551550000a40a50a60a708a0a91541540000a40a50a60a708a0a9153153000,
0xa905119a19a0000a708a0a90451991990000a708a0a90271981980000a708a0a900d1971970000a708a0a905c1961960000a708a0a90431951950000a708a0a90381941940000a708a0a90161931930000a708a0a90101921920000a708a0a900b1911910000a708a0a90041901900000a602b07f08218f18f0000a603d07e08418e18e0000a602203d04018d18d0000a601804504a18c18c0000a601e06b07218b18b0000a601e05005718a0500000a601e0390401891890000a601704404a1881880000a60110500551870110000a60110440491861860000a601103903e1851850000a600806b06e1841840000a50590830861831830000a505507f0861821820000a503e07f0841811810000a503d07e0841801800000a502203d04017f17f0000a503c07d08417e07d0000a502906e07317d17d0000a501a06006317c17c0000a501a03203517b17b0000a503106d07417a17a0000a502006d0721791790000a501302802b1781780000a502704504c1771770000a501f051057176176,
0x1bf0000a703d07e0841be1be0000a703307e0831bd1bd0000a702206f0721bc1bc0000a702203d0401bb1bb0000a703106d0741ba0740000a70310520591b91b90000a702006d0721b81b80000a70200520571b71b70000a70130520551b61b60000a701302802b1b51b50000a705107b0861b41b40000a702707b0821b31b30000a702705e0651b21b20000a702704504c1b11b10000a701f05e0641b01b00000a701f0510571af1af0000a70180510561ae1ae0000a701804504a1ad1ad0000a700d07b07e1ac1ac0000a700d0450481ab1ab0000a700d01f0221aa1aa0000a701e06b0721a901e0000a703805c0671a81a80000a701605c0631a71a70000a701604304a1a61a60000a701602e0351a51a50000a701003803e1a41a40000a700b0430481a31a30000a700b03803d1a21a20000a700b02e0331a11a10000a700405c05f1a01a00000a700402e03119f19f0000a700401001319e19e0000a708a0a907e19d19d0000a708a0a906d19c19c0000a708a0a907b19b19b0000a708a,
0x3d07e0841e31e300008a03307e0831e21e200008a02203d0401e11e100008a0310520591e01e000008a02806d0731df1df00008a02805f0651de1de00008a02006d0721dd1dd00008a02005f0641dc1dc00008a0200520571db1db00008a0130520551da1da00008a01302802b1d91d900008a05107b0861d81d800008a02707b0821d71d700008a02705e0651d61d600008a02704504c1d51d500008a01f0510571d41d400008a0180510561d31d300008a01804504a1d21d200008a00d07b07e1d11d100008a00d0450481d01d000008a00d01f0221cf1cf00008a01604304a1ce1ce00008a01602e0351cd03500008a0100430491cc1cc00008a01003803e1cb1cb00008a00b0430481ca1ca00008a00b03803d1c91c900008a00b02e0331c81c800008a00405c05f1c71c700008a00402e0311c61c600008a0040100131c51c50000a70590830861c41c40000a70350560591c31c30000a705507f0861c21c20000a703e07f0841c11c10000a702b07f0821c01c00000a704806f0761bf,
0xa90000a608a0a92082080000a608a0a92072070000a50a70a92062060000a40a708a2052050000a40a708a2042040000a40a50a62032030000a904c0730762020760000a902b07f08220107f0000a902b04904c2000490000a903307e0831ff07e0000a902206f0721fe1fe0000a90310520591fd0590000a902806d0731fc06d0000a902006d0721fb1fb0000a90200520571fa1fa0000a905107b0861f907b0000a902707b0821f81f80000a902705e0651f705e0000a902704504c1f61f60000a901f0510571f501f0000a90180510561f40180000a900d07b07e1f31f30000a900d01f0221f21f20000a903805c0671f105c0000a901605c0631f00630000a901604304a1ef1ef0000a90100430491ee1ee0000a901003803e1ed03e0000a900b0430481ec1ec0000a900b03803d1eb03d0000a900b02e0331ea02e0000a900405c05f1e905f0000a900402e0311e81e80000a90040100131e701300008a0400640671e61e600008a05507f0861e505500008a02b07f0821e41e400008a,
0x9b00009509c1520ab09d09608e09909900009509c09d1061520ab0960e30e60d420508e0971121f619811f0f61af1af00020d0b009509c09d09610a10520e1960190d90db2070a912f1341911c810614c05e10309719f0d41960000b009509c00512d20e20d0000ad0911010aa0b300512d20d20e0b00b000001e09c09d10510a0dc10100512d20e01e0000960d70dc1a00dc0000ad09120c0aa1010000b001d0950ad0d00d301e10101e00020e09d20e00009d20a20b0ad0aa15209d00010510a05f20e00020e20f0ae0ab09515220f00009003803903c21903c00009003803903c21821800009003803903c21721700009003803903c21621600008f01601701a21501a00008f01601701a21421400008f01601701a21321300008f01601701a21221200008e00801a03c21108e00008e00801a03c21021000008e00801a03c20f20f00008e00801a03c20e20e00008d00801703920d20d00008d00801703920c20c00008d00801703920b20b00008d00801703920a20a0000a608a0a9209,
0x19101505401301f1951cc11f1aa0ea0f108e1ce1151491fa0b000009509c09d0960d40970d61520ab0e30e608e1a22051130b21aa0f80f11a11cb12103f1ef01f0000b009509c09d10501e1901520ab01f20d0e321008e13011101320d00001f0b009509c09d09610501e1900d619608520d1951ca11f0150540131161112061211220591fa13214920720d0000b009509c09d09610501e1900d40970d619608708520d1520ab0aa1530b518417601311611120608e0e31951ca11f12200f01801f14901f00009509c13c0150661cf1ca1c80f817600019608708520d0b009509c09d09610a10501e0192070a912f1341af1a00d60d41911ca0971060e30e61b21a82050b20f61ef1b011f01e00009509c2071520ab0aa09d0961050d90db1911ca1c81060fe06614c1af19f1031f611f12109b0b308e1111121921b70e00f119321411e1560ba0b50b90c616b1761860ca1af00009509c0eb0df1b71921121162060b300009509c09d0960db10519f1030d90990eb09b20611e1161b81920f5,
0x360c80ad0ae09110120d0ab02609221013a0a31d004704e03d10c01e1d60ee04f0f01bf1241141fa03600001e0ad0ae0910ab0921d40d01860ee0f41bd0ee0001c01c21201860000ad0ae0910ab0920250cf1d401e0000ad0ae0910ab09209c09d1091071ec1d51d01240250ef1d220403f0f903d1c30b21d000009c09d0961900d41960970c800017b09c09d12d0850151011ca0961900d61b300009c09d0b00130ce10610711611105f20620d12d0851520961900dc1950aa0ab0d60d41211221ca0971e81b40541b30fa01e03f2180ac17b17c0c80cc18617b00020701813201e00009c09d0b00ce20d0961900d41960970ce0000ae09108e0ab20d00009c09d11310b0ce1541900ad0ae0911010aa0ab09e2100920a11531f20bb13d14915d1d20af0ce00009c09d0b01960960910ae0ab0ce0ce00009c09d0b019609610109e2100a11f213d1490921971d20e40ce0000910aa0ce09215e0b50920000d70d60d41ac1960000b009509c09d1521050960ab19608501e1900d60d409720d,
0x20d11110b1ac1ac00004b0ae0910ab2100470ad09210112d00520d1990b01e002604e12601e1d60ff0fe1d41170f50f11df1d30801d300009c1da13a1b11981b411712003d11700009c09d10210b05f18610703d1b100009c09d1e01021031e81e00000ad0ae0910ab0920aa10109c09d09e1530b515e04f1d41e00f81e000009c09d0b003610410220f0ad0ae09110120d0aa0ab00509e10d0922101991ab15304704b0b501e15e1b10d304f1081b41201f20af0ed0e42161da04e13a02e19900015c1d30ac03f2171f200009c09d0361021040b01520960ab1960980d51181c61f21c70d91911a31a110d11010920f08e05c13a0df04e1cc20f0000b009c09d0361041020961960980d51181c61520ab0850661951cc10d0df08e1f200009c09d0361021040050190462070a91ce19512f1340af10d1101ca2060ed1cc1a413c1181f211800009c09d0360050190461012070a91ce09612f1341ca0d80d90e41a010710902e19f14c0d51d503600009c09d0b017b1b305f1071090ce1e8131,
0x1ec12900f1f61f212006d0000ac00512d1c009c09d0b015405f0be0bf1091801e81c40b202612012321206d08006d00009c09d10710405f1c000004b1d30ae0910ab21010112d00520d19909c09d0f80ed0ef1c00fc1ec1061041111b50fc00009c09d10d11505f1091e80261de0fc0fe1b90fc00012913a1d91c00000ad0ae0910ab0aa0af15d0ac21010112d00519909c09d0b01ac10e21303f14916300f1e10cf0f80f11c01081061bd0f80000ae0910ab21010112d0050aa0ad19909c09d0b00e615d2040ac0e41ac10e21303f14916300f1e10cf0f80f11c01081061bd04b00009c09d0b21be10710e05f10e0000ae0910ab21010112d0050aa0ad19909c09d0b004704b1d30e70e615d2040ac0e416303f2130b21be10710e05f1d30000ad0ae0910ab0aa15d16304f0fe02515e1e60ba0f816b1690cb1630000ae0ad2040910ab0920aa1860f215e0ba0b50b91631630002161ac0ae0910ab21020d10109c09d1861c20cf01e1121e109e0a21860000a21020a20000ad0ae0910ab092,
0x19919019f04612f1341091031081a00d90fe1911c816514c20303c05e0af08706619315b1160c10c317015b00012d09c0ff1520ab0aa09d0961990b01041021960980d51490190460a91341911ec10d11008e0eb0e916507d20303c0b70ba0bf0e11640e90000ac1880c00cc0cd16516500009c09d0ff0961020b01041960980d512d1520ab0aa1c61310850870661c50e00df08e10d1ec1ee0051df0d81a11080761f61191321ef1491dd0f101a0ac1891850c51490000b009c09d1040ff0961021960980d51c612d1520aa1991c70d90fe1a119110910800505e13213120720805c1c514900f0b21db0f101a0ac1891850c513100014c14120700500009c09d0ff0960b000512d1c00c810209e1960981c70d50d91c61a102610910805e12d00019909c09d0ad0ae09110120d0aa0ab00512d09221006d0d00d30e70ff15e1dc0b513c0fc10210b0130ff00009c09d09e1530fc00010100512d1c01d30ae0910ab2100ad0920aa20d19909c09d0b004b0fc20415c0fb0fd06d10210d09e1b4,
0xec0c80461341ef1911210d619f04600017a0b209c0ff0191931560e91520ab09d0961990b01061070dc0630851ef1221211c419f0fe0ec0d408e0971b21140f61b00ec0000e909c0ff1520ab09d0961990b003f0191900c81c00d60e30e608e1c91110150130190000e909c09d0ff0960b00db0d50da0970f70c81560191560000b00ff0e909c09d0960db0d50da0970f70c812d15220715612f0b51531560001061071b20f700017a0b209c0ff19312d0a920709d0960d50970db0e91990b00c819604612f1341a00991ef1970ec1220e81b61b419a11b0f70771561560000e912d09c09d0ff0961521990b01a81900192070a912f1340f50db0fb0d51a003c0970991531071090ac0b50bb0bd19121317a0e811919e17a0000ff09c0e90b01991a819012d0190a91340461520ab0aa09d09619f1091a00d90fe19116520303c0af19311619e0f515b0ba0c61810f500009c1520ab09d0960e70d60d40e30e609708e1a21121071b41a80fe1a800012d09c0a92070e90ff1520ab0aa09d096,
0x1010e710209e0fc19b0b50d315e0e700009d0950b20ae0910ab2100ad09220d1010a110310b16213a1821810e71d20af0e50e41be0e70000e70e61be2040e40e700009c00700a04e01303d13a13a00009d1010a110316220d10b0950b20ae0910ab2100aa0ad1821150fb0af15d18315e0d30f21c11820000ac0ba0b50b918c1830cc1830000ad0ae0910ab0922041d20fb0fb00009c0071251261e816200009d20d0a110b1030b20ae0910ab2100aa0ad1620af15c0ac21704e1821151b904f15e0ba0c618118100009c00700a04e1e804e00009d09c00720d0a110b1030b20ae0910ab21021616218200a04e1e816200009c0071ec1ee13a18200004600709c09d0ae0910ab21020d10109e09f1f30a10a100004620d1141150b20ad0ae0910ab0920aa1b904f15e0740ba0b50b91191571821830d00c70c91bb1620f01620000910ab0aa0ae0ad2132120ac0af15d09500000704604600000709c09d09d00000709c09c00000709520d0070000b009c09d0ff09612d0e917a0b21560190a9,
0x20e0541d812a0a92071930b21a20e60fa1d21b204e10813a00009d00709c04610f01f10a0dc1ce0960e70cf19114d1900d420e0541d812a2070db0fe1a11a31211a20af0fa0351d714c03500000709d09c09f1340a914d00009d0070960d90d61a00cf00004600709d09c1ce10f0e70c81f309f1340a901f00009d09c00710f0e709609e20712f1901ce1961ce00009d09c04600710f0e709609e20712f1900d41321e80a913001311a0d61aa19110810a0dc20e0541ce1930f10f60af0551b21a20fe1211a31ce00009d00709c10f0960e709e20712f1900d60a91300131330b211d11e1fb13d01f1a21ce0af1ce00009d0070961030970d40d519f0e700000709c09d1010950e710f0cf09e16210310f00009c0070460e709510f11d11e0940b20ae0910ab2100ad0920aa20d15915e04f1d800f04703d1d11ec14d1151d70cf0ef1b72041d20e60cf0000460ba0b51591590000ad0ae0910ab0920aa0d00d31bc15e1b80e40b515c0930be09409400009c09d0070460ad0ae0910ab0920aa,
0x13d1fa1fb12313300009d04609c00715a10410713a1c71012070a91520dc1291321300aa1571331e80130b70ba11611118b20613d1211ef13a00009c09d00704609e1290ad0ae0910aa0ab0920fc19b0b50d315e1c700009d09c0070461041070960dc19019b0d412900000709c09d15a10413a12509f13a00009c00709d0461c615a1041071061012070960dc0cf12f19b1f80d514c1e213a00009c1271340a91c600009c04609d13a1051021c61f315a1271340a915a00009d04609c00710f09613a1021051960980d51c61f31291f81081a10d90d81521c70150541d907b0ed12019321411c0ac15a18017f0b715a0000be0c315a15a00000709d09c10f09613a1021051960980d509e20712f1321c61c600009d00709c10f09613a1021051960980d51290050a91c613412900009d09c00710f0960e71ce01f10a0cf19114d20e19012a0150540d42070a901303513a0af1a20b20181221201ef1b204e0f611a1b013a00004609c00709d03510f01f10a0dc1ce0960e70cf19114d1900d4,
0x1041ef0e70ae0910ab21000a1c60ad09220d1121031011620aa0ac2142071d10d00d30e511e15e1831c600009d15a1041ef0e709511d11e1b811e00009d15a1041ef0e720d1111060e40ef0ed1b520700009c09d0071ef21309e12f2071ef00009d09c0070461ef1c613a15a10410710609f1012071520960dc0cf03b0aa0ab1d11ca0d40d51a019f1e20fe14c16505e1f61af06611f1210770b321303c08e1160e11121550b90b816a16d1700bc21300000709c09d13a15a20e13309e12a0701ef0ae0912100ab1ef00009d09c0070461041070960dc0cf1901d10d41ef00009d09c00713309e13a20e15a1040a011101313c0701ef21311d11e1fb0700002132120ac0af03c21300009d09c00715a10413309e0a011213a20e02f1e80b21210181ef0471ef00009d04609c00713a20e15a1041071061010a91520960dc0cf1900aa0ab0d41331d115901505401311611101820612312217d1ef0b80b613d05013300009d09c0070a920715a1041331321301e801311611111a2061211ef047,
0x16a1081480bc07f1731130bc0000ad0ae0911012040aa0ab15c12709e12700000709c09d09e1251261021031e809e00003f09d09c0070460ac2170ad0ae0910ab09221020d10107b19809f12700a10310b10c18d1781061201ec02e1140260941d70250f91b912700004603f09c0070ac18e0b70ba0bf18d17913c1141ee18d0000be0c10c317817800009d04603f15a0ae0910ab2100ac21707b0ad0921ef04713d01e1541d20bf0be10310818e19814119800009d15a04610410510207b1f31201411f807b00003f09d04615a0ac2170ae0910ab21020d1ef10410510210d07b1f31201411f61ef00009d04603f15a0ac2171541d20bf0be10310812118e1f61411ef00009d0461041051021f307b00f07b00004603f15a09c0070ac20d1011541e80bf0be02f18e20e1c013f0a101310b1d200015a03f03f00009d09c00715a1041ef1030e71011d21c01e802f15a00009d15a1041ef0e70ad0ae0910ab09221020d1121031011620aa00a1c615d0af1d20fb0e60fd1b91d200009d04615a,
0xe01270962080990fe0ac01a0b20dc10410203d09800e13f0df1c50dc00003f09c09d0070b219013403d1071160dc19e0df0dc00003f09c00709d0460992080e012721721807b0e719000a1340fe0dc10a1071f30fe00000709d0460dc0cf1d10dc00009d09c0070b21270960d50df0e119f19e10912111a1a71950fe0eb1b81b71230fe00009d09c00715a04603f2080e01271520ab0aa09608e0660ac21707b0e719009900a1340d519f1081211ec1f611114817818918e0b709900009d03f00709c1271520ab08e09601a0b216e0e71900991340d503d10711105c0cf03e1c806606600003f09c15a09d00704601a0b21271520ab0aa2032050e009610410510203d0981410d50e11f81661080bd0cb1a116e0d80ba16816e00003f09c15a09d0070461271520ab0aa09609e20812e1301901c51041051020980d50e00df08e10d0bc01a1662030b20bd0cb0cc03d1771411081a10d80d91681670ba0c918f0e000009c00703f09d15a0461520ab08e0aa0ac2171850b20c10c50c61a5189,
0x1a61a71210db1a512100004609d15a03f09c0071940fe0930ae0960d70dd0970e219b1d11d810510a00e20805f12a1d100009c00703f0930ae1942180b20ac01a19400003f09d09c0070fe1610ad09110120d2040aa0ab09e0de0e615c2100ac2170b207b0a111510310b10c04700a18d0be1780931061200b502e15e02604f1d51c30f909300009c00704610109e07b0a11e801302602f13c20e1c005f1d004701e1d71d60d00ee1cf0f004700003f1610910ab0ad0aa15c0ac2170b20fe2040e60de10109e20d1531ad0b511515e1ae04f11500015a09c00720d10100e13f12a01320e1c010b0a10a100009d09c00703f0fe1520962050ab0d70d60d40e608e21009709a1d812e1300131111131911a31aa00f1151fa13d1cc0f31a11212170ac1660bd0cc16116100015a0461d114100f1d71d80fa1d800003f00709c1271520ab0e00dc0fe0df21006607b0ac2170fe00000709c09d0e719009f0fe00004609d00715a09c0961041051021f309800e13f0df1c50df00003f09d00715a09c,
0xad0ae09110120d0a10ab09e1110922101971e30d00d30e51cf1b813d13c14811f04913d00009d0ea02f1061050e40ef0ed1b519700009d21609c0070af03f0460ea1051971030e710c0ad0ae0911010a10ab09e02e09221002602f20e00a1ec11f0941e31d70ef02f00009d15a03f0af09c0070ea1050e21970ad1521c90ab00e13f1901cb0130d40f11aa11f1131ab08e0e319700000709d0960ae0911010a10ab09e0921971970000ea00709c09d21810a1050cf0e40ad0ae0911010ab09e09215309f0bb1540e20002180ac0ac0002160b20b20000af03f2182180000af03f2162160000ea0af0af00003f09c0070fe0930ae0e21d109e20812e1300970131a32060ea1910fa0ea00000709d0930ae0960fe0dd09710410519609700009d03f09c0071d109e20813012e0930ae0960fe0dd0970e20e30132060c81a31aa11f1a300009d00710711611112120620600009d00715a09c03f0461d109e20800f1411301940fe0930ae0960d71e40550fa0fa00009d0070930ae0960fe0e30b2,
0x1520000460af03f09c00715a0ab15709e1c70ad0ae20d0a109210b1e30130d01431cf1cf00004616011110b1f310b0000071600e70c81c71c700015a09d03f0af09c0070461600ea0ac0b20ab0aa1012081c91900c800f13f0e51071cb0131570f10f21110b70ba17c16c0c20c40111570000ea0460af03f15a09c00709d2182160b20ac10510a02f10613d0e21530e51e300e13f1410a10131520961110ab0d408e17c0e30b505416f0c01581601220c417516000015a0b20ea03f0af04600709c0ac09d0b510a10513d0e21530e51e30a11520ab02f00e13f01311117c0960d40aa1cb0f120e05412a0b80b601115f0c205400015a0b20ea03f0af04600709c0ac09d21810a10513d0e21530e51e30a11520ab02f00e13f01311117c0aa1cb0f20f120e05412a1411060b50bb16f0b80b601116c0c20b500009d03f0af09c00715a13d0e21051530ad1c919000e15300000709c09d21813d1050960ae0911010ab09e09215309f0bb15415300009d2160460af03f0ea15a02f1061050e710c,
0x7b09e09e0000ae21610707b07b0000ae1c900f00f00003f09c0ab20821009e0ae0df0ae00016010410209d0071070df0961960df0001c915a14115a0001c915a13f13f0000461041601020aa03f0af0ea09c1f309e10120820c1c912e1300d60ed1c51c900010721611011000010709d10210200010709d10410400015a03f09c0af04616009d15400e09f1012081c90e70cf12e1f310710700015a2160ab09c00709d1600460ea15400e09e09f1030e710c0ad0ae20d09221010b00a1431ee11414810607e09402619d1d70ef09f00009d09c00716015a0460af03f14309e15400e09f0e720d10b07f0e41481e31e10d014800021609c0070ab15a09d0460af03f15409e09f0e70ae21000a00e20d10b10c14301c1060e41e31e10d01430000ea0e40ef0ed1b50e400015a09c00714301c1ec1fe11401c00021615a00709c2180ab0ea1521cf0e40ef0ed1901540ad0ae10120d0a10920bb09e10b0fc0131b510c01c12019c1b604f1540001520ab0ab0001520aa0aa00009c007091152,
0x1711721520b80b800019615a16009d0461711710001961bc00f1600461721720001520ea0f11960bb0b70ba1641960002181100b21020ac0bb0c01740bb0001bc2161231bc00011a0f10ed1040ea1bc1bc00013f10111a11a00009d13f16015a04607f13f00010109d10809d0000d50ed0071011041a110100009820c0d50d500019610200709d20c1011070980980000af0ea0f20ea0000af0ea0f10f10000af0ea0ed0ed00020c16010410219619600010113f09c0af03f1cb0af00009e0aa20c20c00009e101101]
def tm_893 : ∀ v, v < 24 → (Tm 0x893).testBit v = true → v < 5 ∨ (7 ≤ v ∧ (0x893 : Nat).testBit (v - 7) = true) := by decide
def rm_893 : ∀ v, v < 24 → (Rm 0x893).testBit v = true → 5 ≤ v ∧ ¬ (7 ≤ v ∧ (0x893 : Nat).testBit (v - 7) = true) := by decide
def desc_893 : descOK 0x893 d_0x893_d3 d_0x893_d4r d_0x893_d4k d_0x893_d5 d_0x893_dg = true := by decide +kernel
def cert_893 : checkRef 12 12 4095 255 616 54 (fullMask d_0x893_fmask d_0x893_d3 d_0x893_d4r d_0x893_d4k d_0x893_d5 d_0x893_dg) (inputs4 d_0x893_d3 d_0x893_d4r d_0x893_d4k d_0x893_d5 d_0x893_dg) d_0x893_chunks = true := by
  decide +kernel

def d_0x4093_fmask : Nat := 0x1156000000000000000000000000000000000000000000000000000000000000088c00000000000000000000000000000000000000000000000000000000000000890240fffffffffffffdff5efffefffffff7fffff
def d_0x4093_d3 : List Nat := [0x7,0xb,0x13,0xd,0x15,0x19,0x182,0x882,0x184,0x884,0x200104,0x888,0x200108,0x200110]
def d_0x4093_d4r : List Nat := []
def d_0x4093_d4k : List Nat := [0x400282,0x18082,0x808082,0x500082,0xc00082,0x40602,0x5402,0x44402,0x804402,0xc0402,0x7002,0x203002,0x15002,0x301002,0xe002,0x406002,0x2a002,0x602002,0x80c002,0x54002,0x444002,0xc04002,0xa8002,0x70002,0xe0002,0x2a0002,0x1c0002,0x380002,0xa80002,0x400284,0x18084,0x808084,0x500084,0xc00084,0x704,0x20304,0x1504,0x800504,0x11104,0x30104,0x2a04,0x1c04,0x80c04,0x5404,0x44404,0x804404,0xc0404,0x3804,0x101804,0xa804,0x88804,0x7004,0x203004,0x15004,0xe004,0x406004,0x222004,0x602004,0x1c004,0x80c004,0x54004,0x444004,0xc04004,0x70004,0x150004,0xe0004,0x1c0004,0xa80004,0x700004,0xe00004,0x708,0x20308,0x1508,0x800508,0x11108,0x30108,0xe08,0x2a08,0x60208,0x80c08,0x5408,0x44408,0x804408,0xc0408,0x3808,0x101808,0xa808,0x88808,0x180808,0x7008,0x203008,0x15008,0x301008,0xe008,0x406008,0x602008,0x1c008,0x80c008,0x54008,0x444008,0xc04008,0x38008,0x888008,0x150008,0x2a0008,0x1c0008,0x380008,0xa80008,0x700008,0xe00008,0x800510,0x11110,0xe10,0x40610,0x2a10,0x402210,0x60210,0x440210,0x1c10,0x80c10,0x5410,0x44410,0x804410,0x880410,0x3810,0x101810,0xa810,0x180810,0x7010,0x203010,0x15010,0x111010,0x301010,0xe010,0x406010,0x222010,0x602010,0x1c010,0x80c010,0x54010,0x444010,0xc04010,0x888010,0x150010,0xe0010,0x1c0010,0x540010,0xa80010,0x700010,0xe00010]
def d_0x4093_d5 : List Nat := [0x9e,0x11e,0x21e,0x41e,0x101e,0x201e,0x40001e,0x80001e,0x80020e,0x1040e,0x80080e,0x900e,0x40100e,0x80200e,0x41000e,0x81000e,0x84000e,0x2116,0x400116,0x800216,0x2416,0x400416,0x401016,0x801016,0x802016,0x410016,0x810016,0x840016,0x40906,0x400906,0x102106,0x810206,0x900206,0x12406,0x102406,0x408406,0x410406,0x810806,0x820806,0x840806,0x49006,0x409006,0x421006,0x821006,0x841006,0x812006,0x842006,0x902006,0x49a,0x211a,0x4011a,0x10011a,0x40011a,0x80021a,0x40041a,0x40101a,0x80101a,0x80201a,0x40801a,0x4090a,0x40090a,0x4210a,0x10210a,0x40810a,0x80120a,0x81020a,0x90020a,0x1240a,0x10240a,0x40840a,0x41040a,0x42040a,0x82080a,0x84080a,0x4900a,0x40900a,0x84100a,0x81200a,0x84200a,0x90200a,0x92000a,0x400912,0x42112,0x82112,0x102112,0x408112,0x480112,0x9212,0x801212,0x810212,0x900212,0x12412,0x408412,0x410412,0x420412,0x810812,0x49012,0x409012,0x421012,0x841012,0x812012,0x842012,0x902012,0x49c,0x109c,0x209c,0x8009c,0x20009c,0x80021c,0x40101c,0x80201c,0x248c,0x2048c,0x20048c,0x4108c,0x4208c,0x24008c,0x80120c,0x20820c,0x21020c,0x81020c,0x90020c,0x1240c,0x10240c,0x40840c,0x41040c,0x4900c,0x40900c,0x84100c,0x81200c,0x84200c,0x90200c,0x2494,0x20494,0x200494,0x21094,0x41094,0x81094,0x240094,0x48114,0x108114,0x480114,0x9214,0x801214,0x108214,0x900214,0x12414,0x102414,0x408414,0x410414,0x49014,0x409014,0x841014,0x481014,0x812014,0x842014,0x2498,0x20498,0x200498,0x21098,0x41098,0x81098,0x42098,0x82098,0x240098,0x102118,0x480118,0x9218,0x801218,0x208218,0x210218,0x208418,0x408418,0x410418,0x409018,0x812018,0x842018,0x902018]
def d_0x4093_dg : List Nat := [0x120491c,0x220491a,0x220489a,0x3204896,0x3204196,0x3200996,0x3004996,0x420488e,0x420418e,0x420098e,0x400498e,0xb20411b,0xb204117,0xb20410f,0xe200999,0xe200995,0xe20098d,0xe200993,0xe20098b,0xe200987,0x1500489d,0x1500489b,0x15004897,0x1500488f]
def d_0x4093_chunks : List Nat := [
0xc404a00001c07307b0c30c300001c02402c0c20c20000020640660c10c100006207f0810c00c00000550620630bf0bf0000490540550be0be0000480600620bd0bd0000400480490bc0bc00003503f0400bb0bb0000340470480ba0ba00006b07a0820b90b900003d06b06f0b80b800002b03d03f0b70b700002307a07b0b60b600005c06a0720b50b50000220330340b40b400001b06a06b0b30b300001b0220230b20b200004f05b0630b10b100001a02902b0b00b000001505b05c0af0af00001501a01b0ae0ae0000390430490ad0ad00001807607a0ac0ac00001803903d0ab0ab00000e01801a0aa0aa0000060380390a90a90000640730820a80a800004a0640710a70a700001c07307b0a60a600001c02402c0a50a50000020640660a40a40000570a30570000570a20a20000070a10070000570a00a000000709f09f00000109e09e00000709d09d00000109c09c00008508609b09b00008408609a084000084085099099000083086098098000083085097097000083084096096,
0xc0250290ee0ee0000050740760ed0ed00000500c00e0ec0ec00000302e02f0eb0eb0000030050060ea0ea0000720810820e90e90000630710720e80e800006207f0810e70e70000490540550e60e60000400480490e50e500003f0520540e40e400003503f0400e30e300006b07a0820e20e200003d06b06f0e10e100002b03d03f0e00e000002307a07b0df0df00002302b02c0de0de00005c06a0720dd0dd00003305c0600dc0dc00001b06a06b0db0db00001b0220230da0da00001a02902b0d90d900001505b05c0d80d800001501a01b0d70d70000200440470d60d60000140200220d50d500000f04e04f0d40d400000f0140150d30d30000390430490d20d200001807607a0d10d100001803903d0d00d000000e01801a0cf0cf00000a0430440ce0ce00000a00e00f0cd0cd0000090120140cc0cc00002502e0350cb0cb00000c0250290ca0ca0000050740760c90c900000500c00e0c80c800000302e02f0c70c70000030050060c60c60000640730820c507300004a064071,
0x6606f11911900002f03804011811800001206606a11711700000901201411611600000603803911511500000600900a11411400000c02502911302500000507407611200500007208108211111100006307107211011000006207f08110f10f00005506206310e10e00004905405510d10d00004806006210c10c00003f05205410b10b00004707b07f10a10a00002c03403510903500006b07a08210810800003d06b06f10710700002b03d03f10610600002307a07b10510500002302b02c10410400005c06a07210310300001b06a06b10210200001b02202310110100004f05b06310010000001a02902b0ff0ff00001505b05c0fe0fe00001501a01b0fd0fd00004404e0550fc0fc0000200440470fb0fb0000140200220fa0fa00000f04e04f0f90f900000f0140150f80f80000390430490f70f700001807607a0f60f600001803903d0f50f500000e01801a0f40f400000a0430440f30f300002f0380400f20f20000090120140f10f100000600900a0f00f000002502e0350ef02e,
0x9609709809908409b14014000009609709809908409b13f13f00009609709809908409b13e13e00009609709809908409b13d13d00009609709809908409b13c13c00009609709809908409b13b13b00009609709809908409b13a13a00007208108213908100006307107213807100006207f08113707f00005406f07113606f00004905405513504900004004804913404800003f05205413313300004707b07f13204700006b07a08213107a00003d06b06f13013000002b03d03f12f02b00002307a07b12e12e00002302b02c12d12d00005c06a07212c06a00003305c06012b06000001b06a06b12a01b00001b02202312902200004f05b06312804f00002904f05212702900001a02902b12612600001505b05c12501500001501a01b12412400004404e05512304400001402002212212200000f04e04f12100f00000f01401512012000004307607f11f04300001807607a11e01800001803903d11d11d00000e01801a11c00e00000a04304411b00a00000a00e00f11a11a000038,
0x16500009603206906e16416400009602106906c16316300009602103b03e16216200009603a07707e16116100009603107707d16016000009602807707c15f15f00009602706706d15e15e00009601f06706c15d15d00009601304d05015c15c00009601302702a15b15b00009604c07508015a15a00009602607507c15915900009601104b05015815800009600806506815715700009600803703a15615600009609808407e15515500009609808407c15415400009609808406d15315300009609808407915215200009609808407815115100009609808406915015000009609808406714f14f00009609808401314e14e00009609808407514d14d00009609808406514c14c00009609808401114b14b00009609709907e14a14a00009609709907c14914900009609709906d14814800009609709907914714700009609709906914614600009609709902114514500009609709907714414400009609709902714314300009609709907514214200009609709809908409b141141000,
0x5007908018918900009703c07907e18818800009702a07907c18718700009703b07807e18618600009702106906c18518500009702103b03e18418400009703a07707e18303a00009703107707d18218200009703006706e18118100009702706706d18018000009701f06706c17f17f00009701304d05017e17e00009701302702a17d17d00009704c07508017c17c00009702607507c17b17b00009700d07507817a17a00009701d06506c17917900009701104b05017817800009701103703c17717700009700806506817617600009700803703a17517500009709809b06c17417400009709809b07917317300009709809b07817217200009709809b06917117100009709809b06717017000009709809b07516f16f00009709809b06516e16e00009709809b04b16d16d00009709809b03716c16c00009709809b01116b16b00009709809b00416a16a00009605007908016916900009603c07907e16816800009602a07907c16716700009603b07807e16616600009603207807d165,
0x1ae1ae00009901003603c1ad1ad00009900b03603b1ac1ac0000990040560591ab1ab00009900402d0301aa1aa0000990040100131a91a900009908409b0791a81a800009908409b0691a71a700009908409b0751a61a600009908409b0561a51a500009908409b0411a41a400009908409b0101a31a300009908409b00b1a21a200009908409b0041a11a10000980500790801a01a000009803c07907e19f19f00009802a07907c19e19e00009803b07807e19d19d00009803206906e19c06e00009802106906c19b19b00009802103b03e19a19a00009802807707c19907700009803006706e19819800009802706706d19719700009801f06706c19619600009801302702a19519500009804c07508019419400009802607507c19319300009800d07507819219200009800d01e02119119100009804206507019019000009801d06506c18f18f00009801104b05018e18e00009801104204618d18d00009801103703c18c18c00009800806506818b18b00009705307d08018a053000097,
0x8403b07807e1d21d200008402106906c1d11d100008402103b03e1d01d000008402706706d1cf1cf00008401f06706c1ce1ce00008401304d0501cd1cd00008401302702a1cc1cc00008404c0750801cb1cb00008401e04c0511ca1ca00008400d0750781c91c900008400d01e0211c81c80000840420650701c71c700008401d04b0511c601d00008401d03703e1c50370000840360560611c41c400008400b0410451c31c300008400b03603b1c21c200008400b02d0321c11c10000840040560591c01c000008400402d0301bf1bf0000840040100131be1be0000990500790801bd1bd00009903c07907e1bc1bc00009902a07907c1bb1bb00009903b07807e1ba1ba00009902106906c1b91b900009902103b03e1b81b800009902706706d1b71b700009901f06706c1b61b600009901304d0501b51b500009901302702a1b41b400009904c0750801b31b300009902607507c1b21b200009902605805f1b11b100009901e05805e1b01b000009900d0750781af1af000099036056061,
0x8700801905a1f81f800008700801905a1f71f700009808409b1f609b00009808409b1f51f500009808409b1f41f400009808409b1f31f300009709909b1f21f200009709909b1f11f100009709909b1f01f000009709909b1ef1ef0000960990841ee1ee0000960990841ed1ed0000960970981ec1ec00009b0500790801eb07900009b03c07907e1ea03c00009b02a07907c1e902a00009b02106906c1e81e800009b02706706d1e706d00009b01f06706c1e61e600009b01f05905e1e505900009b02605805f1e405800009b01e05805e1e301e00009b00d0750781e207800009b00d01e0211e11e100009b0420650701e007000009b01104b0501df1df00009b0360560611de1de00009b0100410461dd1dd00009b01003603c1dc1dc00009b00b0410451db1db00009b00b03603b1da03b00009b00b02d0321d903200009b0040560591d81d800009b00402d0301d71d700009b0040100131d601300008403c07907e1d51d500008402a07907c1d41d40000840450690701d31d3000,
0x1681690e10e40d01b705900009d0071401710db0e10fd1661610cf09f1a913d00000709005a05709b0811fd1fb0591220130fd13d0aa0ab0ac16a1401850db0e10b216816a00008a1fd1fb0b316a16a00008a09d09d00008a09c09c00000709008a13a08a00005709c0a718c18e13304f13e0cf0d70d91cc16a00009000705717013d16a0b90a70b30b80cf0d009c09d18e16104f09f1a213d0000a210f0700700000070901d81f40a209108c00000709005a1e60810591f40a209105900000709009000000708c09f08a08709d00700001812e07a1e605a00005601812e07a2031fc0f61051081e605d0000d10df0e21ce2030001fa1fb0f61051080d10df0e21b605600008905605a05d20308900008905605a05d20220200008905605a05d20120100008905605a05d20020000008801601701905d1ff01900008801601701905d1fe1fe00008801601701905d1fd1fd00008801601701905d1fc1fc00008801601701905d1fb1fb00008801601701905d1fa1fa00008700801905a1f9087,
0x1ef1111d805707f16912404f0e60b20b318f16900008a09c18d18e0a70bf0890a014c14b0db0e600008a09000708810a1700b90b80a71681690e10d00e61a11c709e16900009c08a08819018f0a50a61670e00d90de1681d00ad02b1971700000ae0b20b319b10a00009000713a1fa07a12e0181fe1fc05d05a10a0bc1d81f01ef07f0fa0131241db0ee0f90881700ae0b20b319b1ef00008a0590a71401700e10ab0ac16817000017e0ab0ac0590590000d70da0db1d108800008a09c0900071fe1fc1fa0a20911f216e13b0fa0b30a709e0131781a11241000cf1a20bc00009005d0f610510805a1811f408c00513a00009009c05a1fd1fb05707f08109b16a11a08813a0b80b716e19018002e0bc18118100008801713d0d70db13a1a70ae0b00fd0ff17d13a00008801718413d13d0000b60b917f0170001680ae0b313d13d00008a0e10d00e01401b70b31060ff15b0a50b018418400008a0aa0ab0ac13d0b30a713a1680590e01060ff1671840a50880000d70da0db1661b60d013a000,
0x1600c30dc00008a00709d09c0a70b50b30570a41ec0890b80a013b08d09f1561d714b18c0d80dd02b1d11d30c20d21cf0d200008a09c09d00709005713b08d09f1f808b06011613c0ea0eb1d71d700009c05712404f18e0b300009c09d0b30b51ec0b500008a09c0570a70a40a80fe10e12404f18e10e00009c00709009d0570a213b09e1db1a210c10e0c803218917c0600f11be0870d310e00008a0a70a80fe1001890fe00008a09c0900070a70a40a81691f51111c70a216d13b00f09e0a02021c00b50c81a20fe1001891c700009000708a09c0a41690a81d82000a013b08d0ea08b1420e70e91c71c700009000708a09c0910a21d82000ea0a009313c08d08b16900009000708a09c0a70a41f504416d1d82012000b50a018e13b1160ea08d13c08b11100008a09c0900070a70a213b16d09e0a01002021c00b50c818e1a212416d00008a09000709c13a1fa01807a1690ed1f00911f213b1110700f009e0a016e07f0921c00a413c0c61f200009000709c13a1fa07a12e0181fe1fc05d,
0x371f81571d820000f07304a0c10ec0ea0dd01d1cd1af0930cf01e0581fc10401d00009d09c0900070a21f012e0181f206e09e09f1f808715707304a0c10371d80ec0ea0f31b31db04401d0931ca1e10c21b203510b0321de0481ca00009c08a09d09e09f15704a07318f01d0a50a60c215f01d00009c08a09d1f009e09f15707312e01805707f19018f0a50a60ba15f1600e30c21610370ad02b19703700009000709c0a21f012e0181f208d0a01a508905707f1900c006e0601440ce06e00009c0a20a00891900bd08f19806e0c90af0aa17001906e00008a00712e0181f20a80a40a71c705707f0b510e0b30d20dc0601d709e1f008f0c90c608e1421f000009000709e1a11bf0ea0c708f08f00009000709e1f01f10f81db1a20f30c81a11f000008a0b50a70a80fd0f91890f800009000709c18d0bd0dc09e0ce1a21441f016b0fd0dc0000900a009e0c81be0d30881ee0ce00000709009d09e1a21c30ec1a10130c90ce0f814414400000709c09d13b08d14b09f0881ed0d80dd0dc1d1,
0xb207f17716b1900ab0600ba19812e00008a09c09000712e1f003709118f0a60a513b0a009e16e1f214a1fc0191ee1020b218716b1470ff1240d31a214a00009d00708a09c09012e1f003709118f0a60a513b09e18b16e0181f21590ca0cb0e01101900ba16514a19702b1261c214a0000ad14a0aa1071fe14a00009c00709009113b0a009e07f0442001c41031100481df1c112411000000708a09c09012e1f003709118f0a60a513b0a009e16e0181f21491a41971530d60e119016607f0a91c01590c615900009000702b12608816710a1fe1070ff03b1a400009d08a09000709c12e1f003709118f0a50a615f13b0a009e16e0181f20ad1660d00e11a11c01ce1cf07f0d602b1a416c0f70d600009d08a0a50a615f14a1071fe0b20aa1671660d316600009008a09c0071f012e0181f20a21ca12412601d08d0a01a508905707f04f19018f0c00bf0a518e1970af0b20ad1fe0192030371531490e11061ae0370000ca0e016603700009d09c0070901ca1261240a21f012e0181f209e09f,
0x9b1f41fd1fb1fa1f210210714a0a20531c00be0b50ae14c09e0a01ae1a30e10d70da16314c00000709c0be0b514a12e1fa1071021fb1f208d14c0730e10db1bc14c00000709009c12e1fa1071021f21fd1f409b0531c01dc14a0a207f1fb13f18d0e60db1330be1880b90c014c0890a00be00009c0071fd1fb0b80b714c15309e0a00e01ae0be00008a09c09d09000714a12e1fa1071021f407f1fd1f20a50a60b21881870b80ee02e1900ba0be1820530fc1db1dd01505300009008a09c12e1fa10209b1f41fd1fb1f201814a0a60b216b14712201508814a00009c09000713b09e12e1fa10710209b1f41fd1fb1f21c016b1a30b50ae0d70db0da16314a00009c09000713b09e1fa10710209b1f41fd1fb0df0e20181c016b1a30b50ae0d716301800009c08a12201518f10a0a80b81881c000008a09c0900071fb0e213b0c909e1fa1071021f41fd0a50a60b218816b1870b80ab0150ff15e1a20ca01800000709009c01812e1f003709113b16e18f09e0a014a2030c91fc0191c0102107,
0xe10db10d1d502212410a19b1d20b00cf0d915b1910001fe0b60ac1fc1fa1910d10cf0d01d200e1241261d50da1630b00ae1951910001fe0b60ac1fc1fa15d0de0df0da19115615e14f0b700e19a12d0221d41910001fc10b0d71fe1fa07a01b13007f1911d20e01561511630b610b0000aa0b015e15600008a0a80b50b819f07f0001fa13001b07a1fe1fc10d0e01d412612d10b10b0001fa13001b07a1fe0de0df0da1d412612d10b19100008a10b0a80b515210b00010b1520b20ae19a0ab0b715e10b0000ac0b615e0b70b019a10b00008a0a80b50b816816800001b1301d510d00008a1401a70a70b50b30b30001b61b90cf18800012e14c1fa1fb1010f51810d10df0e21b618100009000708a12e1f407f09b1fd1f20be0a80a40a70b50b818918810d10b1dd1871220151160a50b01910be00009000709d09c14c12e09b1f41fd1fb1fa1f216e1400a20e20e10db1bc0f51061bb0d90de0be08d09f1560ab0b71800be00009000709e0a01a31ab1220151160c61c80be00009000712e,
0x1d21620d00e11cf16200019b1961fa19111d1301fc0221242031511510001961fa19102b11d1301fe1fc0cf0d70d91cf1cc0e20e112419b16819b0001fa19102b11d1301fe1fc0ac0b60b91971960b70b002215d1d21540cf0d71cc1960000df0da1d41d20001631620e11540000d90e00de16215d0001fe15d0b91911910001fe1fc1fa15515419a1d20d10df15d19d0aa0ae19f02201b0881d115b0d915d0001fc1541d20df0d11fe19a1551fa0b80ab15e15d0d90e00b21d012d02219e15d00008a1551fe1fc1fa00e12412607f1540a50b01bb1951d40d70da1631540001bb0d10df1cc1630d71950001fe1fc19e0b20ae1bb1540d10df1cc1630d71540000d90de1631bb0001551fe1fc1fa19519a15412d1bb0ae1670d70881d210b0d01d20001fe19a1fc19515515119d0cf0b80ab15e1bb0000b70b019d19a00008a1fe1fc1fa02201b08810a1670a50b019b19b0000d90e01d21950001fe1fc1fa0e20e10db15510d1d50b702212410a1d21670d91550001fe1fc1fa0ac0b61910e2,
0xd703a1860f30aa1841840001fe07a09b0e81161470050be1f30fd14700008a1561f30571690a407a09b1220151bc1471501470001fe07a09b1220150e814c0be1e81011f30000901f309b05709b0000900151201f30150001fe0e807a0fd0f40be08c0571560000e807a1fd1fb0d00e10e01501561500001fe0e807a1fb2030881fd10a1f20cf0d91b41bc0e114014f1020ac1471470001fe0fd0f40ff1b41b40001fe0e81bc05714c0be1e81011bc0000070901fe0e807a1fb2030881f21f408c0910f50ea1bc1e11011bc00008a1fe09000709d09c07a1fb1f20811f31f400509116908c0a20a40f40f50ea2001de0930a006f08d09f0871570e20e10db0e81ba1bc0cf0fa1cd01e1220e80001fa1fe07a1fe00012e07a07a00009d08a1fe1fa19113011d02b1961fc0aa0b00ae19707719e0a41161931fe00019b1961fa19102b11d1301fe1fc1511621d215d0ab0b71971fc00008a0a50b219e1d200008a15119b1961fa19102b11d1301fe1fc0b50b819e0a515d16200016215d15d000,
0x1ee1ed09e1ee0000290900071a81a30731a80001fe10210118518600009d09c09000707a1fb14717115608c14c0cf0d70d91be1cc09e09f18615704a1cd02913303b02900008a07a1fb14c0d70cf08c1711561471fd1f20a80b50b814e1860aa18600009008a09c1711561470e807a1fb1ba0e102514c1f41a714004f0a70b518e14c00008a17107a1fb1ba0d00e80e10e01cf0571690250a41500250001fe09d09000708c1711561470e807a1fb1f21ac1ba18409f2031010870470131dd0f31ba0001fe0070901711470e807a0f501308c05718108c00017115607a1fb1f21b81ba0df1840000901fe0e807a1fb1f20050be1f40fd1011811841711ba1b80df1710001fe0e80050be0fd14c07a09b11a1fd1fb0cf0d70d90431710aa0b00ae15b1710001fe00709008a09d07a1fb0d70cf18409b11a0430e80050be0fd1db1f418110114c1fd1f20a80b816803a0df0e20f31b604300000709008a09d1fe07a09b11a0430e80050be0fd1db1f418110114c1fd1fb1f20e11401a70a80b8,
0x11a1be0560000290900071fe13019e02b12619f03b0ab0f510618019f0000900071fe1fd01902b1260df03b1880f51480000070901fe08a18510d0af1570e31a31021ed1861401461fd0a51300cf0d91be14800e10603b13000009d09c09e09f15715700009c09d0ae0af1ec0af00009008a1fe02900710d0d71a20da1851631460a50b20b41081021071fd16403c1ac1260e31301530e30000900071850190b20ae1ed0d309f1a30d80d516310d00009d09c1571ee0a00d30000d80d31ee0d80001fe00709010d06d1fb01900e11d0b20ae1ed13e03b1071851051a80dd0d31850000291fe10d0e20e10db1d511d1fd0b20ae1ed1a810510818506d0000290900071fe0de1070f51060131ed1fd0190e20e10db10d1d506d02b10d0001fe00709002914c0f61050131ed1fd0190e20e10db1d502b1d40d90de1b80de0000900070291fe14c1dc1a80db0dd1fb0190d50d302b0b20ae02a14510414c00009d09c02908a1ed0191ec0e20af1411860a614c0000b20ae1861ed0000db0dd1ee0dd,
0xa208d0a00892000b105707118e1480001fe00709c13e1300d813f1021011481790a209315714008d0a00892000b105707118e09300009c1fe0291300d813f10210114817913e19f0930e20e10cf0d91d51d402b1fd0aa0b015b0930001fe09c0070900290a20d813f1011020190aa0170f60ea15c0a00e908d14b0c10931a60930000190aa0d81ee0890d40cd0b115c15c0001fe02913013f10213e1520e21fb0190b019f19f0001fe08a0291300d813f1011020a619e1520560191480e21480001fe08a0a60a51300d813f10213e0aa19f1fb0cf0d915b05600008a13005613e0d30a61631460d813e0000d70d80d80001fe0291081021731630001450d30d80d51630d30000da0d716314500008a0290a50a619e19e00008a0290560db1fb0190d813e1261450a61d213e0001fe0290560db1fb0d813e1260dd0d518614510510402a1450001fe08a02913013f1021860a50a61520560e21fb01919f0560001fe08a02909013013f1860a50a619e15210110215714819f1fb05609b0d1172,
0x9d0070901260fd0f401300e1b311400a1dd0e509f15715808707304a0c113f1a80f90fb1c90af1081b50cf1fb01911d0b217f0ac0ab19d00a0001fe0070900fd1dd0f401300e1a30d81c30e50e50000e508d0e500000708d13b08d00009000709c13b09113b0000071fe0900290fd1a30d80f401300e0a00e50c90c61c90e50001fe0290070900fd1a30d80f401300e0ff1ab10f10010c02a0791aa1330e51c20e50001fe00709009d09c1260fd0f401300e09b1f71f811d0f909f1a30d80cc0d51c21b30911df1f518b0711b30000071fe0ff0f40a208d0a008e1ab1b11b00c90e41051b31b300000e11a09b00e00009c1fe09000713013e0932011581a208909116b10210117919e1261fb0db0da1b912600009f1570dd1580001fe08a09c09313e13013f10210114019f0a61790a208909e04a14b1580570b120120100009000709c0a21a208d0a00892000b105704f18e0890001fe09000709c08a02913013f10110209313e1571401b91a21481790a619e1521260df1fb14000000709c,
0x1081071410c91c80f41a207817203b0d80ca0f00af02b03a15b1930a90a90000070900570912000a220000000709009d09c00a06a01b01510212212008d0a01a91ab0d80880a21ee0910cc0d518b1c81161c80001fe00709000a01510212212008d0a01fb15e0f409b1a91ab0880a206a0911f406a00002900a09b1161fb01512008d0c60cf0c91c909b0000901fe02900709d09c00a09b1161fd1fb01510212008d1a20d80ca0c81a90f60f50781ad0ea0f00e11750b70ab15e15e0001240150150001fe09d09c1011020fd00a12212008d0a01e81e106a0f12001760a210200002212209b1220001fe1011020fd1e81e11171e100009d1fe00a09f1f80871221201161740fd1010f11e112000002909d0900071fe09f1f81570c100a11607304a1cb0441201c91220871581741db0f30fb0fc1b51bd0cf1081fb1e801b17400009d1fe08a02900a09f1f81201570731160c11c912204a0871580f40ff0f91b51bd0cf1051081fb01901b10a1741e60a50a611d17d0aa0ab19d1740000291fe,
0xa20f60f40f50ea14117a03b07811911511803202e17b0b01fd0191c702b2030e20d11221cf1630d90b302b0000a40a80a70071fe0900a208b14b08d0a01ab0c80c90c61a215a08e0ff1b10cb0e41c11c21180a200009d0290a80a70900071fe0b509c08b09e09f1f81161141631a00131d80fd05707114b0d80dd1a714b00008a09c09d0290a40900070b50a70a81fe1941921c909e09f08b1f808713c14d0440730c301b0f11db0fb0fc17e1890aa10801918808b0001fe0b50a70fd01b1051080f917e1b60aa0d101901b00000702908d0a01ab0c80c90c61c91c90000a91fe0290b50a809d0070ff0fd1411870f81730b00871221fd01909f01b0880d11a901b0000a90b50b50000a908a0a70a70000a908a0a40a40000a908a0a80a800009d09c02900a12008d0a001506a01b20018b1160a91c80c80c90c61c90a900009d09c1fe02912008d0a020000a06a01b0a916e18b1160150f60f40ea0780a900009c08a1fe09000709d02900a12206a01b12008d0a020018f0a60a518b116015,
0x1fe09c0b502b0a71781fe00000e10010000000e1fe0fd1fe00013b00709e09000e1a200e00009113b0c813b00009100709e09016f1a109100009209000709102b16f09409509100009409000709102b09209200000e13b09e09102b16f00709008b1001a20c81a10a409409400000e09000709e1fe16f13b0290a80a408b1001921a119419a0191c203b1070f21aa1061b70c70e214d0a40001fe0a702b0b509c0fd10017810000013b00e09e0900ca0e01c21c20000a902900e0a809c09102b1fe16f00709e13b0aa0b819a16c1060f21431aa0cb19a0000a700e0290a40a819219413311d1931fd0b01940001fe0a70290a400e09002b0070a809d0f60f40f503b14119416f1330490f01931db03a1f110c0bb18216f0000a802913b1fe00e02b09100709e09009d0f41a20d80f61410c90f503b0921150f01be1f711614100013b09e09e00002b13b13b00002b09000709109100000e02b02b0000290a80a70b50a409001500e1a004f00f1691f500e0000b50a80a90a40070900291fe,
0x1fe1f100e0f91fe00010000702b1f11f1]
def tm_4093 : ∀ v, v < 24 → (Tm 0x4093).testBit v = true → v < 5 ∨ (7 ≤ v ∧ (0x4093 : Nat).testBit (v - 7) = true) := by decide
def rm_4093 : ∀ v, v < 24 → (Rm 0x4093).testBit v = true → 5 ≤ v ∧ ¬ (7 ≤ v ∧ (0x4093 : Nat).testBit (v - 7) = true) := by decide
def desc_4093 : descOK 0x4093 d_0x4093_d3 d_0x4093_d4r d_0x4093_d4k d_0x4093_d5 d_0x4093_dg = true := by decide +kernel
def cert_4093 : checkRef 12 12 4095 255 622 43 (fullMask d_0x4093_fmask d_0x4093_d3 d_0x4093_d4r d_0x4093_d4k d_0x4093_d5 d_0x4093_dg) (inputs4 d_0x4093_d3 d_0x4093_d4r d_0x4093_d4k d_0x4093_d5 d_0x4093_dg) d_0x4093_chunks = true := by
  decide +kernel

def d_0x10c3_fmask : Nat := 0x4044200000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000080888400cfffffdffffffffff76fdfeffffdfffbffff
def d_0x10c3_d3 : List Nat := [0x7,0xb,0x13,0xd,0x15,0x19,0x182,0x6002,0x184,0x6004,0x188,0x190,0x6010]
def d_0x10c3_d4r : List Nat := []
def d_0x10c3_d4k : List Nat := [0xa82,0x400282,0x8882,0x100882,0x18082,0x808082,0x110082,0x500082,0xc00082,0x40602,0x22202,0x60202,0x80c02,0x44402,0x804402,0xc0402,0x880402,0x203002,0x15002,0x301002,0x2a002,0x222002,0x444002,0xa8002,0xe0002,0x2a0002,0x1c0002,0x380002,0xa80002,0xa84,0x400284,0x8884,0x100884,0x18084,0x808084,0x110084,0x500084,0xc00084,0x1c04,0x80c04,0x5404,0xc0404,0x880404,0x3804,0x203004,0x15004,0x301004,0x2a004,0x222004,0x602004,0x444004,0xa8004,0x70004,0xe0004,0x2a0004,0x1c0004,0x380004,0xa80004,0x708,0x20308,0x1508,0x800508,0x11108,0x201108,0x30108,0x220108,0xa00108,0x2a08,0x440208,0x80c08,0x44408,0xc0408,0x3808,0x101808,0x88808,0x180808,0x2a008,0xa8008,0x888008,0x150008,0xe0008,0x1c0008,0x380008,0x710,0x20310,0x1510,0x800510,0x11110,0x201110,0x30110,0x220110,0xa00110,0xe10,0x80c10,0xc0410,0xa810,0x88810,0x180810,0x2a010,0x1c010,0x80c010,0xa8010,0x888010,0x150010,0xe0010,0x1c0010,0x380010,0x700010]
def d_0x10c3_d5 : List Nat := [0x21e,0x41e,0x81e,0x801e,0x2001e,0x20001e,0x40001e,0x80001e,0x1020e,0x80080e,0x80200e,0x20800e,0x82000e,0x90000e,0x8216,0x10216,0x800216,0x10816,0x400816,0x800816,0x810016,0x820016,0x840016,0x900016,0x4906,0x40906,0x400906,0x102106,0x104106,0x48106,0x108106,0x408106,0x208206,0x810806,0x820806,0x840806,0x812006,0x248006,0x920006,0x80021a,0x20041a,0x1081a,0x40081a,0x80081a,0x40101a,0x42001a,0x82001a,0x90001a,0x10820a,0x10840a,0x20840a,0x40840a,0x41040a,0x12040a,0x42040a,0x21080a,0x41080a,0x81080a,0x42080a,0x82080a,0x24080a,0x84080a,0x82100a,0x81200a,0x90200a,0x24800a,0x92000a,0x204212,0x108212,0x208212,0x810212,0x900212,0x208412,0x408412,0x210412,0x210812,0x410812,0x810812,0x820812,0x240812,0x840812,0x841012,0x812012,0x248012,0x920012,0x821c,0x20021c,0x80021c,0x80081c,0x81001c,0x82001c,0x84001c,0x90001c,0x80120c,0x10820c,0x20820c,0x21020c,0x81020c,0x90020c,0x10840c,0x20840c,0x41040c,0x12040c,0x81080c,0x82080c,0x24080c,0x82100c,0x81200c,0x90200c,0x24800c,0x92000c,0x801214,0x108214,0x208214,0x210214,0x810214,0x900214,0x108414,0x120414,0x210814,0x810814,0x820814,0x840814,0x20498,0x200498,0x21098,0x240098,0x801218,0x208218,0x210218,0x810218,0x900218,0x108418,0x420418,0x420818,0x820818,0x840818,0x421018,0x821018,0x812018]
def d_0x10c3_dg : List Nat := [0x108611c,0x208611a,0x3086096,0x408608e,0x708601d,0x708600f,0x808601b,0x8086017,0x808600f,0x13006199,0x13006195,0x1300618d,0x13006193,0x1300618b,0x13006187]
def d_0x10c3_chunks : List Nat := [
0x19b06c02706d03006702802400c04204100a06804404304003f08706205a04d04703e09608209109306005903909206105f04605305103d07e07b0520940881610d80d91860f31791711280a10a40c91421441340dc0fb1361a01a20b10b610f1460d40ed1780c900001301200906d03106803402d02406205a04d06c06702709609208209109304100a07006905b04404304003f08707e07704e09405404c0420e109a1931360f70b115610f0fb0cf19f1760e90c900002802400c04d04c06c06602609207e07704e09407807401801b01401300f0190160080970910dc0e713e1760ac09a0c912209a00002b02302001c00707302503402d07b08206d06803109603303202102802400c07702907a0750270940130120090bf0bd17d0f71641930cd0dc1751710e11710000580550040960060050030f108e1860d808800000119b09709700003f01501008508808c19b19b000083084096096000082084095082000081084093093000082083094094000081083092092000081082091091,
0x1a20e30e80ae13d14400005004901d09709102b02302001c00707a0750270821561280bf0bd18215600004c00705104802319b06c0670270930a10a415615600003402d02802400c06d0680310960f70f519315300004c00a04504202007e09608209406b06601f09306206105407d07404104404304003f0870ff0fb0fe1661530f00ae1a316600006206104404304003f08704904800719b05306709609309203c03601d09709105404c00a04504202004704103805004b01f0821440f019f1a11a31721280a10b81341270ff0fb0fe0c717f14400002001c00704604503307b0750300940bd0d117217200007e07b05204819b05004901d09709102001c00704604503307509608209404404304003f08705404c0421661781440a11280bd0d11621a00ff14400006d03006709609309205404c04204404304003f08704503306105f04704603e06005d03c0911441340ff1a01a20d10d40d30b70b612f14400000602e02d00305805500400e00507607300d05004901d09704c007048023,
0x3109603303202102802400c01401300f07a0770290941651290bf0bd1821620f70f51641940cd0dc0e617516500000206f06304806e06503703402d02802402f02c00407b07603100600500305a05600c07e07304a05305103d07c08209406005503509604704603e06206105404404304003f0870bc0c21611560d80e20f70f51851641940f10dd17e1051651880d31081a016500009209409306500206f06305a00c05f05602e02d06602f06803100600500306d06703009607607300d08201401300f05004901d09709104c00705104802319b1100bc0c21440c90f60f81610d80d918f1931370f11901791710e61280a10a409a0c900007309608209416108e16100006803107b09309200e00c00506d06602f00900604204100a07309608209404404304003f08705f07f07d06104704603e06005d03c0911931641370da18f0fa0fb1611a01a21710d40d30ba0b612f13700005a00c05f05602d04404304003f08700a04504202007d07404106b06601f0920dd0df14415315616619f,
0x4800900700219b05404c04100a04504202002f02c00409605004a01e09302e02d0030c911c0e21560c20be1291240a109e13b0ff0fb0fe18514e0f214e00004404304003f08707d07404104502005404c04205004b01f09219f1a01a21720ae0e80e913b13b00004404304003f08704604503307e07b05209405404c04217519f1a01630d11721780e915600005004901d09709104c04800719b1281630a116300005404c04204100a07e07304a08202f02c00409602e02d0030ff0fb17e1850f217500004404304003f08707f07d05303c03601d09709104704603e07e07b05209406206105404c04206005903909219f1a01a20ba0b81270d31780f00e914616300002b02301c07a07702903402d02403303202107b0960820940bf1631750f70cd16416400006506306706400809709100900700219b0bb0bc08912409e16500002e02d00306506309706708209309100900700219b1650d91610bb0bc08911c09e11c00006b06401d09709102b02302001c00702707503402d08207b076,
0x1631280ef0b81781270d318200005004901d09704c00704802319b05602e00303402d02404703e03305e05909105d05701e08207f07d04404304003f08704504202006105f04602709309207c07503909607e07b05209405305103d17511c1821280a10a409a0f80f20f710610315510d17b0ba1a31a40e80d41331921780ed19200002f02c00407503000e00600500304704103801301200907b03107e04a07607300d08205a05600c07006f06206005503509606e0650371851910f30f10fc0e119417e1790dd10909a1880e209a00002b02302001c00709407a07502708201301200903402d07b07603109602802400c0bf0bd1621820e10f70f51641940dc18200006f06304c00705104802306b06401d09709109407a07502708201301200903402d07b07603109602802400c0c20be0c11291621820e10f70f51641940dc11c00004204100a02f02c00409605104802302e00303402d02407a0730250820fb1751850c10f20f717d17500006e06503706f06306b01d067064008097091,
0x4003f08704604503307e05207b07503009205404c0420be0d50a30a012409f0a506d19f1a20b514c1450e906d00005404c04204100a07e07304a09302e02d02f02c0040960060050030ff0fb1510f208e1850d806d00006b06401d09108007106500206f06304819b09705404c04204100a07e07304a09302e02d02f02c0040960060050031290a609f0a50891730ff0fb1510f208e1850d80d500004404304003f08707f07d05d05701e09105f04607e07b05209206206105304705404c04206005903909419f1a01a20d70d512a0b714c0f00ef0e917317300009609208209409307901c08007100600502e02d00304404304003f08707d07404106f06306b01d06706400809709104c04800719b1110a30a61651610d80d914e19219f1a01a20ae18206d0c20be12912413b0a111100006e06503705405306d06602f09207e07b05209404703e04604503303c03601d0970911560e20ef1401780b60d30d112706d00005004905405307e07b05209403c03601d09709104704603e11c182,
0x2405e0590270821a11a30d712a0b71380f80f718118100002004c04208209409105004a01e05204604503301301200906206105402f02c00407e04e09200e00600500305f05b03207b07603105c05701709302802400c01b02b02a02207a0770290960e80e910d13a13914c1030e110818514a0f30f10980b319414d0dc09d10119514d00002b02307907102001c00719b07502703402d09307b07603109603303202102802400c01401300f07a0770290920a20a30a01351570f70f51381940b20dc0e61490e600008207d07404404304003f08704502005404c04204100a05004b01f09606d19214e0ff0fb0fe17f0c81a11a41820e80e90e318e17f00004404304003f08707d07404119f1a01a20c81820d514e00006b06405004901d09709106f06304819b1291280a519200007907102001c00719b04604503307b0750300920a30a00b514518200004502005404c04204100a05004b01f0940e80e90e316d0d500007907102001c00706706400809709106500206f06304819b044043,
0x910be0c112409f08911211200005e05902707b07503009609208209109305f04600900700204404304003f08705d05701e09407f07d06114109015810c0b70bb1a41690d716900004404304003f08704604503307f06107d07404105d05801f09419f1a00eb0d70c816e18d00008006305f05602e00303402d02502802407600d00e00c00505805500406b01d02b02307907102001c19b07a07502709206706400809709104d00f04c04800707e07309605004a01e09406206105404604503304404304003f0871110c00c31910df0d90de08e18c0f51890da08f1861311651290a20a30a01431240e70be18d1681080eb19f14300008007106506300219b0730960930920a609f13113100006b06401d08007106500206f06304c00705104802319b09707b07503009602e02d00304604503301e08209309117f0e61291920a609f0a50be0c108917318114d1910f210311819100004204100a0e314d14d00004404304003f08707f07d05d05701e09106104607b09609309205f05603402d,
0x19b09709609208209409109308910a10a00008007106319b07e07304a08206205404404304003f08704604503307404107f07d06105d05801f0921120a616517e10819f1a20eb0ae0ba13c11200006205404404304003f08704503307b08209309106105f04704603e06005d03c09216910819f1a01a20eb0ee0d111f0b70b614b11200019b02b02307907102001c00707a0750270910a20a30a011218d0bf0c00bd12b18d00006206105415e18d16910818d00006f0630480c211211200004404304003f08704503307b08209309104703e06105f04606005d03c09419f1a01a20eb0ee0b511f0d30d417718d00007304a07e08209309106f06304819b17e1211650a516900008007106306206105404404304003f0870460450330c318d10811215e0b51a30900eb16915e00007503007e07b05209304504202006f06304819b05004a01e08215815e0fe0a517a16515e00004404304003f08707d0740411a31a40d50c809000004c00705104802306706400806506300219b097025094092,
0x7c0750390930380370061921280bc0a50a10a417e17914b1080ff1071880e210d1870dc14213e0c611a15a0a714200007d07807404404304003f08704204100a01a01800e0190160080970910ae0ac1a31a40d50c50c61220c600003402d02404603307a07505e05902709609208209409109307f06107d07904504404304003f0870f710315715510d0ba0ec1a310d00004404304003f08707d07904506203601d09709106005d03c09206105f04604103805405304705204b02f09419f1a01a20ec0b90b811512714b0d40c70ef17014b00002f02c05805500409605f05602d1851860f80f600002e00303402405805500409605a00c05f05602d06500219b06b06408007106f06304807e07304a08205004901d09709104404304003f08704503304603e06206105405304706005d03c0920d90de08e08f1860f60f818d10a09f1651121290c30c217e12810819f1a20eb0ee0b90b814b0ee00002b02307907101c05e05702509407607300d08206205a04d0bf0c016a1121790cc112000,
0x16e00002b02307102001c00705603402d02402707a02504c06506300219b04404304003f08707d07904503307607300d02a02801a06209608209306105f04607b07503009104204100a05004b01f0940600590390920540530471420a20a30a016911f0f80f711e1571500ff09f19f1a01a21650ec0b51790cb15c0b90b810f0d412c0c50d516d1460ef14600007e07b05204f04901609709106105f04601b05d05701e08207a0770290930210200131301260d409817b15c0fd15c00004404304003f08707d07904503307b08209303e06105f04605801f06005d03c09404200a07c07503909104103805405304705204b02f0920bb19f1a01a20ec0b511f0d30d416e1770c50ef12d0ad0b813f11f00004c04205405304707b03007c07503900900700203e03702e0730820930910ff10711d15815a0bb0a911a0bb00005004901d09700206f06300705104802319b07e04a07600d06206104c04205405304706005503506e06503102c00b09602802400c06702706c066026092073082091,
0xc800019b09707308209309108911a11a00004200a04704103816e0fb0fc0c80c800007901c08007106319b06b06401d0970910a30a612906c00006b06401d00206f06304801e08209107e07304a04604503306206105403102c00b06005503509602802400c06e06503706c06602609407d07419b09704404304003f08704200a04704103807c0750390930a012909f0a50891181511031081871880dc0e216f0c808a1a40aa0ad15a0c800002b02302001c00719b02708206706400807c03903402d02406e06a03b07b0750300460450330320210970920910930a20a011b12415a0f70b41580b50b21960a000008006302b02307907102001c00704200a04707a02707c03903402d02407b07503004604503303202103e03702e04404304003f08707d07404109609208209409109303b03801819b0971460c31920a20a30a016e0fb0fc15715a0f71580b50b20a91a40901960890c810c0ab08b14600004404304003f08707904507f06107d07404105d05801f09419f1a00ec0d70c816e,
0x5403402d02407e05207b07603109405e05702508206205a04d0f61850e00dd0f00f717817417c0cc17400007404107f07d06105d05801f0930ae0ba15215200007205600e00c00600500302b02302000701c08007106319b07a07302503402d02404200a03807c03907b07503008204704603e04404304003f08707904507404107f07d06105d05801f0921430db0e00ee0f60f30f108f0c80bf0c00bd15b0a30a616517d0f710e0fb0fc1841830d31a11a40ec0ae0ba13c08f00004404304003f08707904507404107f07d06105d05801f09219f1a20ec0ae0ba13c10e00000900706500207502706706404204100a02319b07a07302506f06304804404304003f08703402d02407e04503305305103d09609209404704603e08207c07603a09306e06a03b02a02801a01901600809709111a09e09f11d12b1651240fb0a417d0c21a01a20f71210d110510e0b612015b0d00b012215b00006f04c05104802300900706506300219b0670640080970911460c20be0c106c0c811a09e09f124,
0x7f05605104802319b00e07407200600500307e07304a09403402d02802400c03102c00b09609919e16506c09b0c208f1280f40f90a40ae0da0db0d816c1a21540f70f518718700004404304003f08707d07904506206104103805004a01e0820600550350960540530471a21a31040f00e517a1881071a200005805502f02c00409607f07205603402d02404404304003f08707d07904506205405d05701e08207e07b05209406105f0461861850e00f71541a21a31a41040f017b1780d40ae00007404107f07d06105e0580260930ae0ba15415400000600502e02d00302f02c0040960f208e0d80d918508e00007904404304003f08704604503304107f07d06105f05602e00303402d02405809609309207a07302509407407200518a10419f1a01a20d11720ae0ba0df0d90de13216b0db18a00004404304003f08705f05602e02d00304604503305d05701e0961521a31a40d11720df0d90eb18a18a00007407200504204100a1740db0e317217200002f02c00409607f07205600c061,
0x1800c700005f05602e00303402d0240580550040f90f409c09b09607a07302509407407200519e0df0d90de18616b0db16b00008006319b09902b02307907101c08f09c09b19d08c0f90f419e08e0a30a61650ba0bf0c018a0ba00008e19d09908007106308c0ba06c0c30ba00019d19e09b09c0f408e08e00007f07205619d08f0f90f900007407200519d08f0f40f400009c09919e08c19d09b08f08f00000119e09b09b00004001601109708609919e19e00000108c09909900009c08c08c00000119d09c09c00004001601109708600103f01501008519c19d09b09908d19a19d00001601108605f02e00303402d02400106f06305004901d09709100900700205605104802319b05805500409607407200507e07304a09407f06105e05902709207d07904504204100a04404304003f08709c08c09918719e16506c0df0d90de09b0c210a08f12809e0f40f90a41860db16c1a20ba1521411040e319f0ba00003f01501008508c19a08c00004001601108600106f06305004901d097091,
0xb60f01740d10cd1a01040a10c208a12411309f0a50e114f14c1140b314f00000900700204204100a09908c19b0970f409609208209409109309e0aa08a10b08a00007704e07e01301200904c04800719b0750ba0940920911761170e10a11130a100004404304003f08707d07908f04503307b0ba09409209104703e06105f04606005d03c0f909319f1a11041060d11160b60b715d0b600008c08e07600d00900700205b01406205a04d09207a02707e07304a09405404c04205104802319b04404304003f08704e04901109909704604503303202e01207b0750300ba09110a16709e0ca0cc11312b16c0e90a41a11250d10a812c12c00007407200600500319e08e00900706500206706409409207a02706f06304808c04200a02b02301c19b04404304003f08707d07908f04503307b0750300ba06105f03903600809909709106005d03c0f909304103804603e05405304705204b02f0f40820db0d810a09e09f12411312b0c20e30a219f1a11a31040d112c0b60b712315d0c7106107,
0x8e08909303c03601d09707a07702906e06a03b03202e01209908207b0ba09409209106105f0461281920a40b80cf11912712e0d00a81971160d407700002b02301c19b03307509407b07603109204800708c06104605f03204404304003f08707a0770290ba09107d07904508f05b05a01405004a01e08908e08205e0590270f909305404c0420a20b512b1161480be0d40ce1a012e1040af17a1550ff12b00002b02302001c00708c02f02c0580550040f90f409c09b09603402d02419d07f07205a05600c19e0890bf0bd16b0c71851860f70e00dd0d10d100009708c09906506300219b08916509f08900005e0570250f908e08207a0750270ba09102b02301c19b17c12c0d108a14f12b0a20d100004404304003f0870f409c09b19e19d08e0f90460450331a31a41740d10d10000620610540f409c09b19e19d04603302104404304003f08707d07904508f08c06706400809909707506500206f06304819b01301200905d05701e0f908e09307e07b0520770ba09409209105f05b032,
0x1470a914700005805507f07205a00c05619e02f02c0040f409b09c09603402d02419d05d05701e0f908908e08204404304003f08706205406105f04607e07b0520941860e00dd0df1850f719917b0d21a31a40f00d60d41780d200005104808c05004a01e08908e08202b02301c19b04503309409105f04604404304003f08704c04205e0590270f909307e07b0520ba09206206105408a0770c10d217a0a20b51160d41a01a10ff0f015514c0b90d200007d04507907802208f03303202109c08209309610410210019919900004905104802319b05304705e0590270f909303c03601d09909709103e03d03407e07b05209406206104404304003f08707d07904508f05404c04205004a01e08908e0821280a40b90b81551270d21780f019f1040ff17a0d200005e0570250f906f04808c06206105406b06401d09909704404304003f08706506300219b07d07904508f01e08908e08209309117c12b0770c20d61291a009f10411807700005004905104802319b05405304707006905b025,
0x3f08707d07908f04604503301e08e0890c00960820940df0d91600d71a01a11040eb15f16000008007106308c0c40c307100007907101c08c0c40c00c000000c07407200600500307607300d00900700219b05619e08905e05702508e04802308c02a02801a05b05a01403402d02419d09906105f0460420470410380750ba0940920910600550350f909c09b09600f00e00a05305103d05204b02f0f40820d10d20da0db0d810a16709e0cc0df0de16b16018b0c10cb0ca0f71970d41980e30e51131880c41051800c400004404304003f08707d07904508f05004a01e08908e0820330320210540530470940920600550350f909c09b09603b03801819f10415f17a0ea1071981880e419800004404304003f08707d07904508f05d05706205a04d05004a01e08908e08207b0ba09409209104c04205405304703e03702e06105f0460600590390f909314719f1a11a310417b0cc0d417a1160ff1070a90b71590cc00004200a04704103807b03007c0750390ba09203e03702e0e30e5145,
0x580550040f90f409c09b09607405618605800007f07205619e0f70e005600007407200519e0f70db07400005805502f02c0040f409b09c16009606205408f03402d02419d05d0570f907f07d0610c404404304003f08704c00705104808c06706400807109909706506300201e0c002508e08908209309102b02301c19b1471861850f00f719917b0d71a01a408a0ff0be0c112409f1181190a20f700007109905004a01e0c008908e08202b02301c19b04604503304c04207e07b0520ba16009205e0590270f909306206105419217a0a20b50ff14c1550b90ff00000600500319e09908c08e00900700219b08f1600d810a09e14714700004404304003f08707904508f07f07d0610c405d05701e0f90c008908e08219f1a11040d717b08f00005f05602e02d00319e0570f907f0610c4044043040]
def tm_10c3 : ∀ v, v < 24 → (Tm 0x10c3).testBit v = true → v < 5 ∨ (7 ≤ v ∧ (0x10c3 : Nat).testBit (v - 7) = true) := by decide
def rm_10c3 : ∀ v, v < 24 → (Rm 0x10c3).testBit v = true → 5 ≤ v ∧ ¬ (7 ≤ v ∧ (0x10c3 : Nat).testBit (v - 7) = true) := by decide
def desc_10c3 : descOK 0x10c3 d_0x10c3_d3 d_0x10c3_d4r d_0x10c3_d4k d_0x10c3_d5 d_0x10c3_dg = true := by decide +kernel
def cert_10c3 : checkRef 12 12 4095 255 152 94 (fullMask d_0x10c3_fmask d_0x10c3_d3 d_0x10c3_d4r d_0x10c3_d4k d_0x10c3_d5 d_0x10c3_dg) (inputs4 d_0x10c3_d3 d_0x10c3_d4r d_0x10c3_d4k d_0x10c3_d5 d_0x10c3_dg) d_0x10c3_chunks = true := by
  decide +kernel

theorem hg_main : ∀ G : SimpleGraph (Fin 24), G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
    (∀ v : Fin 24, G.Adj 0 v ↔ 1 ≤ v.val ∧ v.val ≤ 6) →
    (∀ i j : Fin 17, i < j →
      (G.Adj (Fin.natAdd 7 i) (Fin.natAdd 7 j) ↔
        (0xd18bd18ba3168c74634668da3d1d1a6b77 : Nat).testBit (j.val*(j.val-1)/2+i.val) = true)) →
    ∀ M : Finset (Fin 24), (∀ v ∈ M, 7 ≤ v.val) → M.card = 5 →
    (∀ S : Finset (Fin 24), (∀ v ∈ S, v.val < 5 ∨ v ∈ M) → ¬ G.IsNClique 3 S) →
    (∀ S : Finset (Fin 24), (∀ v ∈ S, 5 ≤ v.val ∧ v ∉ M) → ¬ Gᶜ.IsNClique 4 S) →
    (∀ v : Fin 24, (v.val < 5 ∨ v ∈ M) → ∀ S : Finset (Fin 24), (∀ w ∈ S, w.val < 5 ∨ w ∈ M) →
      v ∉ S → S.card = 7 → ∃ w ∈ S, G.Adj v w) →
    False := by
  intro G hK hI h0 hblk M hM hc tri ind deg
  have H : Hyp G M := ⟨hK, hI, h0, hb_of G hblk, hM, hc, tri, ind, deg⟩
  obtain ⟨j, hj, G1, M1, H1, hrep1⟩ := orbit_step H
  obtain ⟨G2, M2, H2, hm2, s1, s2, s3, s4⟩ := sort_step H1
  have hrep : ∀ v : Fin 24, v ∈ M2 ↔ 7 ≤ v.val ∧ (repsL.getD j 0).testBit (v.val - 7) = true :=
    fun v => (hm2 v).trans (hrep1 v)
  interval_cases j
  · exact finish 0x5b tm_5b rm_5b H2 hrep ⟨s1, s2, s3, s4⟩ _ _ _ _ _ desc_5b cert_5b
  · exact finish 0x9b tm_9b rm_9b H2 hrep ⟨s1, s2, s3, s4⟩ _ _ _ _ _ desc_9b cert_9b
  · exact finish 0x41b tm_41b rm_41b H2 hrep ⟨s1, s2, s3, s4⟩ _ _ _ _ _ desc_41b cert_41b
  · exact finish 0xcb tm_cb rm_cb H2 hrep ⟨s1, s2, s3, s4⟩ _ _ _ _ _ desc_cb cert_cb
  · exact finish 0x14b tm_14b rm_14b H2 hrep ⟨s1, s2, s3, s4⟩ _ _ _ _ _ desc_14b cert_14b
  · exact finish 0x44b tm_44b rm_44b H2 hrep ⟨s1, s2, s3, s4⟩ _ _ _ _ _ desc_44b cert_44b
  · exact finish 0x84b tm_84b rm_84b H2 hrep ⟨s1, s2, s3, s4⟩ _ _ _ _ _ desc_84b cert_84b
  · exact finish 0x104b tm_104b rm_104b H2 hrep ⟨s1, s2, s3, s4⟩ _ _ _ _ _ desc_104b cert_104b
  · exact finish 0x204b tm_204b rm_204b H2 hrep ⟨s1, s2, s3, s4⟩ _ _ _ _ _ desc_204b cert_204b
  · exact finish 0x404b tm_404b rm_404b H2 hrep ⟨s1, s2, s3, s4⟩ _ _ _ _ _ desc_404b cert_404b
  · exact finish 0x804b tm_804b rm_804b H2 hrep ⟨s1, s2, s3, s4⟩ _ _ _ _ _ desc_804b cert_804b
  · exact finish 0x18b tm_18b rm_18b H2 hrep ⟨s1, s2, s3, s4⟩ _ _ _ _ _ desc_18b cert_18b
  · exact finish 0x408b tm_408b rm_408b H2 hrep ⟨s1, s2, s3, s4⟩ _ _ _ _ _ desc_408b cert_408b
  · exact finish 0x140b tm_140b rm_140b H2 hrep ⟨s1, s2, s3, s4⟩ _ _ _ _ _ desc_140b cert_140b
  · exact finish 0x240b tm_240b rm_240b H2 hrep ⟨s1, s2, s3, s4⟩ _ _ _ _ _ desc_240b cert_240b
  · exact finish 0x280b tm_280b rm_280b H2 hrep ⟨s1, s2, s3, s4⟩ _ _ _ _ _ desc_280b cert_280b
  · exact finish 0x833 tm_833 rm_833 H2 hrep ⟨s1, s2, s3, s4⟩ _ _ _ _ _ desc_833 cert_833
  · exact finish 0x893 tm_893 rm_893 H2 hrep ⟨s1, s2, s3, s4⟩ _ _ _ _ _ desc_893 cert_893
  · exact finish 0x4093 tm_4093 rm_4093 H2 hrep ⟨s1, s2, s3, s4⟩ _ _ _ _ _ desc_4093 cert_4093
  · exact finish 0x10c3 tm_10c3 rm_10c3 H2 hrep ⟨s1, s2, s3, s4⟩ _ _ _ _ _ desc_10c3 cert_10c3

end P17Glue

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := P17Glue.hg_main
