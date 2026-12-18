import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H3_R1_H2_R1_H3_R1
import Mathlib

-- Resolution checker: Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H3.R1.H4.R1.H2.R1.H1.R1.H1.lean (via LTS Wiki)
-- Clause families, unit clauses and the checker wrapper: adapted by r45-a1 (Pampasgras fleet); the gluing part by r45-a4.
-- Adapted to the degree-12 (4,2) slice (T side {0,1,2,3,4} + M, R side {5,6}) by r45-c2 (Pampasgras fleet).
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

/-- `L = {0,1,2} ∪ M` and `R = {3..6} ∪ (block \ M)` as vertex masks (`m` = mask of `M` in the block). -/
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

/-- Rows of `1, 2` and of `3, 4, 5, 6` in lexicographic order on the block columns `7..14`. -/
def symCl : List (Nat × Nat) :=
  [(1, 2), (2, 3), (3, 4), (5, 6)].flatMap (fun p =>
    (List.range 8).flatMap (fun t => (List.range (2 ^ t)).map (fun n => lexCl p.1 p.2 t n)))

def F4 (m : Nat) : List (Nat × Nat) :=
  blockUnits ++ pUnits4 ++ family (Tm m) 3 true ++ family (Rm m) 4 false ++
    family (2 ^ 24 - 1) 4 true ++ family (2 ^ 24 - 1) 5 false ++ symCl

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

/-! The core: a fixed position `m` of `M`, sorted rows, a certificate. -/

def inputs4 (d3 d4r d4k d5 : List Nat) : List (Nat × Nat) :=
  blockUnits ++ pUnits4 ++ symCl ++ d3.map (dcl true) ++ d4r.map (dcl false) ++
    d4k.map (dcl true) ++ d5.map (dcl false)

def fullMask (fm : Nat) (d3 d4r d4k d5 : List Nat) : Nat :=
  fm ||| ((2 ^ (d3.length + d4r.length + d4k.length + d5.length) - 1) <<< 1179)

def descOK (m : Nat) (d3 d4r d4k d5 : List Nat) : Bool :=
  d3.all (dOK (Tm m) 3) && d4r.all (dOK (Rm m) 4) && d4k.all (dOK (2 ^ 24 - 1) 4) &&
    d5.all (dOK (2 ^ 24 - 1) 5)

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

theorem core (m : Nat) (d3 d4r d4k d5 : List Nat) (G : SimpleGraph (Fin 24))
    (hK : G.CliqueFree 4) (hI : Gᶜ.CliqueFree 5)
    (h0 : ∀ v : Fin 24, G.Adj 0 v ↔ 1 ≤ v.val ∧ v.val ≤ 6)
    (hblock : ∀ i j : Fin 24, 7 ≤ i.val → i < j →
      (G.Adj i j ↔ p17w.testBit ((j.val - 7) * (j.val - 7 - 1) / 2 + (i.val - 7)) = true))
    (htri : ∀ S : Finset (Fin 24), (∀ v ∈ S, (Tm m).testBit v.val = true) → ¬ G.IsNClique 3 S)
    (hind : ∀ S : Finset (Fin 24), (∀ v ∈ S, (Rm m).testBit v.val = true) → ¬ Gᶜ.IsNClique 4 S)
    (hs : LexOK G 1 2 ∧ LexOK G 2 3 ∧ LexOK G 3 4 ∧ LexOK G 5 6)
    (hd : descOK m d3 d4r d4k d5 = true) {steps fuel fm : Nat} {chunks : List Nat}
    (cert : checkRef 12 12 4095 255 steps fuel (fullMask fm d3 d4r d4k d5) (inputs4 d3 d4r d4k d5) chunks
      = true) : False := by
  simp only [descOK, Bool.and_eq_true, List.all_eq_true] at hd
  obtain ⟨⟨⟨h3, h4r⟩, h4k⟩, h5⟩ := hd
  apply checkRef_sound cert (asg G)
  intro cl hcl
  simp only [inputs4, List.mem_append, List.mem_map] at hcl
  rcases hcl with ((((((hc | hc) | hc) | ⟨V, hV, rfl⟩) | ⟨V, hV, rfl⟩) | ⟨V, hV, rfl⟩) | ⟨V, hV, rfl⟩)
  · exact blockUnits_sound G hblock cl hc
  · exact pUnits4_sound G h0 cl hc
  · exact symCl_sound G hs cl hc
  · exact desc_true htri V (h3 V hV)
  · exact desc_false hind V (h4r V hV)
  · exact desc_true (fun S _ => hK S) V (h4k V hV)
  · exact desc_false (fun S _ => hI S) V (h5 V hV)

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
  hc : M.card = 7
  tri : ∀ S : Finset (Fin 24), (∀ v ∈ S, v.val < 5 ∨ v ∈ M) → ¬ G.IsNClique 3 S
  ind : ∀ S : Finset (Fin 24), (∀ v ∈ S, 5 ≤ v.val ∧ v ∉ M) → ¬ Gᶜ.IsNClique 4 S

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
    H.hI.comap (SimpleGraph.Embedding.complEquiv iso.toEmbedding).isContained, ?_, ?_, ?_, ?_, ?_, ?_⟩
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

/-- A permutation that fixes `0`, the block and the classes `{1,2}`, `{3..6}`, `{0,1,2}`. -/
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
theorem swapOK34 : SwapOK (Equiv.swap (3 : Fin 24) 4) := ⟨by decide, by decide, by decide, by decide, by decide⟩
theorem swapOK23 : SwapOK (Equiv.swap (2 : Fin 24) 3) := ⟨by decide, by decide, by decide, by decide, by decide⟩
theorem swapOK56 : SwapOK (Equiv.swap (5 : Fin 24) 6) := ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- One comparator: a relabelled graph with the same block set and keys `max`/`min` at `a`/`b`. -/
theorem comparator {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M) (a b : Fin 24)
    (hab : a ≠ b) (h : SwapOK (Equiv.swap a b)) :
    ∃ G' M', Hyp G' M' ∧ (∀ v, v ∈ M' ↔ v ∈ M) ∧
      key G' a = max (key G a) (key G b) ∧ key G' b = min (key G a) (key G b) ∧
      ∀ c : Fin 24, c ≠ a → c ≠ b → key G' c = key G c := by
  obtain ⟨H', hM'⟩ := transport_swap H (cswap G a b) (cswap_ok G a b h)
  exact ⟨_, _, H', hM', cswap_keys G a b hab h⟩

theorem swapOK13 : SwapOK (Equiv.swap (1 : Fin 24) 3) := ⟨by decide, by decide, by decide, by decide, by decide⟩
theorem swapOK24 : SwapOK (Equiv.swap (2 : Fin 24) 4) := ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem sort_step {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M) :
    ∃ G' M', Hyp G' M' ∧ (∀ v, v ∈ M' ↔ v ∈ M) ∧
      LexOK G' 1 2 ∧ LexOK G' 2 3 ∧ LexOK G' 3 4 ∧ LexOK G' 5 6 := by
  obtain ⟨G1, M1, H1, m1, a1, b1, c1⟩ := comparator H 1 2 (by decide) swapOK12
  obtain ⟨G2, M2, H2, m2, a2, b2, c2⟩ := comparator H1 3 4 (by decide) swapOK34
  obtain ⟨G3, M3, H3, m3, a3, b3, c3⟩ := comparator H2 1 3 (by decide) swapOK13
  obtain ⟨G4, M4, H4, m4, a4, b4, c4⟩ := comparator H3 2 4 (by decide) swapOK24
  obtain ⟨G5, M5, H5, m5, a5, b5, c5⟩ := comparator H4 2 3 (by decide) swapOK23
  obtain ⟨G6, M6, H6, m6, a6, b6, c6⟩ := comparator H5 5 6 (by decide) swapOK56
  refine ⟨G6, M6, H6, fun v => by rw [m6, m5, m4, m3, m2, m1], ?_, ?_, ?_, ?_⟩
  · have q1_3 := c1 3 (by decide) (by decide)
    have q1_4 := c1 4 (by decide) (by decide)
    have q1_5 := c1 5 (by decide) (by decide)
    have q1_6 := c1 6 (by decide) (by decide)
    have q2_1 := c2 1 (by decide) (by decide)
    have q2_2 := c2 2 (by decide) (by decide)
    have q2_5 := c2 5 (by decide) (by decide)
    have q2_6 := c2 6 (by decide) (by decide)
    have q3_2 := c3 2 (by decide) (by decide)
    have q3_4 := c3 4 (by decide) (by decide)
    have q3_5 := c3 5 (by decide) (by decide)
    have q3_6 := c3 6 (by decide) (by decide)
    have q4_1 := c4 1 (by decide) (by decide)
    have q4_3 := c4 3 (by decide) (by decide)
    have q4_5 := c4 5 (by decide) (by decide)
    have q4_6 := c4 6 (by decide) (by decide)
    have q5_1 := c5 1 (by decide) (by decide)
    have q5_4 := c5 4 (by decide) (by decide)
    have q5_5 := c5 5 (by decide) (by decide)
    have q5_6 := c5 6 (by decide) (by decide)
    have q6_1 := c6 1 (by decide) (by decide)
    have q6_2 := c6 2 (by decide) (by decide)
    have q6_3 := c6 3 (by decide) (by decide)
    have q6_4 := c6 4 (by decide) (by decide)
    exact lex_of_key G6 1 2 (by omega)
  · have q1_3 := c1 3 (by decide) (by decide)
    have q1_4 := c1 4 (by decide) (by decide)
    have q1_5 := c1 5 (by decide) (by decide)
    have q1_6 := c1 6 (by decide) (by decide)
    have q2_1 := c2 1 (by decide) (by decide)
    have q2_2 := c2 2 (by decide) (by decide)
    have q2_5 := c2 5 (by decide) (by decide)
    have q2_6 := c2 6 (by decide) (by decide)
    have q3_2 := c3 2 (by decide) (by decide)
    have q3_4 := c3 4 (by decide) (by decide)
    have q3_5 := c3 5 (by decide) (by decide)
    have q3_6 := c3 6 (by decide) (by decide)
    have q4_1 := c4 1 (by decide) (by decide)
    have q4_3 := c4 3 (by decide) (by decide)
    have q4_5 := c4 5 (by decide) (by decide)
    have q4_6 := c4 6 (by decide) (by decide)
    have q5_1 := c5 1 (by decide) (by decide)
    have q5_4 := c5 4 (by decide) (by decide)
    have q5_5 := c5 5 (by decide) (by decide)
    have q5_6 := c5 6 (by decide) (by decide)
    have q6_1 := c6 1 (by decide) (by decide)
    have q6_2 := c6 2 (by decide) (by decide)
    have q6_3 := c6 3 (by decide) (by decide)
    have q6_4 := c6 4 (by decide) (by decide)
    exact lex_of_key G6 2 3 (by omega)
  · have q1_3 := c1 3 (by decide) (by decide)
    have q1_4 := c1 4 (by decide) (by decide)
    have q1_5 := c1 5 (by decide) (by decide)
    have q1_6 := c1 6 (by decide) (by decide)
    have q2_1 := c2 1 (by decide) (by decide)
    have q2_2 := c2 2 (by decide) (by decide)
    have q2_5 := c2 5 (by decide) (by decide)
    have q2_6 := c2 6 (by decide) (by decide)
    have q3_2 := c3 2 (by decide) (by decide)
    have q3_4 := c3 4 (by decide) (by decide)
    have q3_5 := c3 5 (by decide) (by decide)
    have q3_6 := c3 6 (by decide) (by decide)
    have q4_1 := c4 1 (by decide) (by decide)
    have q4_3 := c4 3 (by decide) (by decide)
    have q4_5 := c4 5 (by decide) (by decide)
    have q4_6 := c4 6 (by decide) (by decide)
    have q5_1 := c5 1 (by decide) (by decide)
    have q5_4 := c5 4 (by decide) (by decide)
    have q5_5 := c5 5 (by decide) (by decide)
    have q5_6 := c5 6 (by decide) (by decide)
    have q6_1 := c6 1 (by decide) (by decide)
    have q6_2 := c6 2 (by decide) (by decide)
    have q6_3 := c6 3 (by decide) (by decide)
    have q6_4 := c6 4 (by decide) (by decide)
    exact lex_of_key G6 3 4 (by omega)
  · have q1_3 := c1 3 (by decide) (by decide)
    have q1_4 := c1 4 (by decide) (by decide)
    have q1_5 := c1 5 (by decide) (by decide)
    have q1_6 := c1 6 (by decide) (by decide)
    have q2_1 := c2 1 (by decide) (by decide)
    have q2_2 := c2 2 (by decide) (by decide)
    have q2_5 := c2 5 (by decide) (by decide)
    have q2_6 := c2 6 (by decide) (by decide)
    have q3_2 := c3 2 (by decide) (by decide)
    have q3_4 := c3 4 (by decide) (by decide)
    have q3_5 := c3 5 (by decide) (by decide)
    have q3_6 := c3 6 (by decide) (by decide)
    have q4_1 := c4 1 (by decide) (by decide)
    have q4_3 := c4 3 (by decide) (by decide)
    have q4_5 := c4 5 (by decide) (by decide)
    have q4_6 := c4 6 (by decide) (by decide)
    have q5_1 := c5 1 (by decide) (by decide)
    have q5_4 := c5 4 (by decide) (by decide)
    have q5_5 := c5 5 (by decide) (by decide)
    have q5_6 := c5 6 (by decide) (by decide)
    have q6_1 := c6 1 (by decide) (by decide)
    have q6_2 := c6 2 (by decide) (by decide)
    have q6_3 := c6 3 (by decide) (by decide)
    have q6_4 := c6 4 (by decide) (by decide)
    exact lex_of_key G6 5 6 (by omega)

end P17Glue

namespace P17Glue

/-- The 68 triangles of the Paley graph on `ZMod 17`. -/
def p17tris : List (Nat × Nat × Nat) := [(0,1,2),(0,1,9),(0,1,16),(0,2,4),(0,2,15),(0,4,8),(0,4,13),(0,8,9),(0,8,16),(0,9,13),(0,13,15),(0,15,16),(1,2,3),(1,2,10),(1,3,5),(1,3,16),(1,5,9),(1,5,14),(1,9,10),(1,10,14),(1,14,16),(2,3,4),(2,3,11),(2,4,6),(2,6,10),(2,6,15),(2,10,11),(2,11,15),(3,4,5),(3,4,12),(3,5,7),(3,7,11),(3,7,16),(3,11,12),(3,12,16),(4,5,6),(4,5,13),(4,6,8),(4,8,12),(4,12,13),(5,6,7),(5,6,14),(5,7,9),(5,9,13),(5,13,14),(6,7,8),(6,7,15),(6,8,10),(6,10,14),(6,14,15),(7,8,9),(7,8,16),(7,9,11),(7,11,15),(7,15,16),(8,9,10),(8,10,12),(8,12,16),(9,10,11),(9,11,13),(10,11,12),(10,12,14),(11,12,13),(11,13,15),(12,13,14),(12,14,16),(13,14,15),(14,15,16)]

/-- The six orbit representatives of the triangle-free 7-subsets. -/
def reps6 : List Nat := [0x4db,0xc5b,0xcb3,0x126d,0x12cd,0x18d3]

/-- For every triangle-free 7-subset `m`: an affine map index `k` and a representative index `j`. -/
def orbTable : List (Nat × Nat × Nat) := [(1243,0,0),(16603,126,0),(3163,0,1),(33883,32,1),(18523,125,3),(34907,108,1),(33947,15,3),(49307,14,0),(35867,123,1),(51227,123,0),(5323,109,4),(9419,85,5),(12491,126,5),(20683,109,3),(24779,13,2),(10571,110,5),(18763,54,5),(35147,74,2),(12619,88,3),(20811,105,0),(37195,32,2),(24907,40,4),(11339,68,3),(35915,54,1),(13387,68,4),(37963,105,2),(26699,11,4),(9611,75,3),(34187,83,0),(12683,92,0),(20875,92,1),(37259,83,1),(24971,48,2),(49547,14,1),(13451,64,4),(38027,63,2),(53387,29,1),(11531,76,0),(36107,54,0),(26891,122,4),(51467,122,3),(53515,105,1),(3251,0,2),(5299,44,4),(33971,15,4),(6323,35,2),(37043,126,4),(35891,89,2),(37939,97,4),(38963,124,2),(3283,130,2),(5331,17,3),(6355,0,5),(18643,41,5),(20691,17,4),(35923,45,1),(37971,32,0),(22611,103,4),(38995,28,3),(38035,83,5),(22675,96,5),(53395,12,3),(55315,11,0),(6499,131,5),(10595,93,3),(35171,73,4),(12643,97,0),(37219,52,4),(11363,85,0),(35939,45,0),(13411,40,0),(37987,49,3),(39011,11,5),(3491,130,1),(9635,61,1),(34211,61,0),(6563,96,2),(10659,35,1),(12707,35,0),(37283,52,3),(11427,85,1),(13475,44,3),(38051,27,5),(11555,76,1),(36131,62,3),(39203,35,5),(11459,41,2),(13507,6,5),(22723,120,5),(26819,85,2),(22851,103,3),(39235,28,4),(26947,93,4),(11651,7,1),(22915,7,2),(27011,120,2),(53635,120,1),(55555,120,0),(4461,17,1),(8557,110,1),(4717,0,3),(66157,16,0),(12397,125,1),(73837,125,0),(9517,76,2),(17709,17,2),(12589,56,1),(20781,107,2),(5677,68,0),(17965,68,1),(67117,16,1),(21037,65,2),(82477,31,1),(13357,56,0),(74797,124,3),(82989,107,1),(4813,0,4),(17101,128,4),(12493,91,2),(20685,99,4),(24781,126,2),(12621,47,1),(20813,17,0),(24909,30,3),(21069,68,5),(82509,14,3),(90189,13,0),(9613,75,4),(17805,54,4),(12685,47,0),(20877,34,3),(24973,13,5),(5773,63,0),(18061,54,3),(21133,29,5),(13453,64,3),(25741,37,5),(25869,30,4),(83469,122,1),(91149,122,0),(6501,114,3),(10597,110,0),(12645,97,1),(6757,22,4),(68197,108,4),(70245,101,5),(71781,125,5),(75877,108,3),(77925,12,2),(9637,112,2),(17829,53,2),(6565,87,4),(10661,22,0),(18853,73,5),(12709,39,3),(20901,17,5),(13477,22,5),(70821,109,5),(74917,53,5),(83109,73,2),(22693,104,5),(71845,87,3),(75941,104,0),(84133,31,2),(77989,39,4),(22821,65,5),(71205,84,3),(83493,53,1),(23077,68,2),(72229,84,4),(84517,104,2),(78885,10,4),(21189,116,5),(70341,74,3),(82629,82,0),(22725,99,3),(71877,91,0),(26821,41,1),(75973,91,1),(84165,82,1),(78021,47,2),(90309,13,1),(22853,116,0),(26949,28,0),(23109,26,2),(72261,63,4),(84549,62,2),(92229,28,1),(25989,116,4),(22917,34,4),(27013,24,3),(71301,75,0),(83589,53,0),(78981,121,4),(91269,121,3),(92293,104,1),(1753,129,0),(17113,128,3),(34393,112,3),(67161,16,2),(19033,57,5),(35417,108,0),(68185,43,4),(82521,14,4),(35929,95,1),(68697,34,2),(84057,125,4),(18073,44,5),(34457,20,4),(49817,106,4),(50329,99,5),(50713,123,5),(83481,88,2),(51737,106,3),(84505,96,4),(52249,10,2),(85017,123,2),(10601,20,2),(35177,110,2),(12649,71,1),(37225,51,2),(5737,131,4),(34409,85,4),(67177,129,2),(35433,20,0),(68201,33,3),(37481,71,5),(11369,57,4),(35945,37,3),(68713,16,5),(13417,57,3),(37993,32,5),(74857,40,5),(75881,33,4),(11561,56,2),(19753,76,5),(36137,20,5),(50473,107,5),(51497,51,5),(53545,71,2),(38441,102,5),(50729,85,3),(83497,44,1),(51753,102,0),(84521,31,0),(53801,29,2),(76841,102,4),(52265,37,4),(85033,27,3),(5833,131,3),(21193,60,5),(13513,47,5),(26953,79,5),(38473,63,5),(84553,82,5),(76873,95,5),(92233,11,3),(25993,92,5),(50569,82,3),(53641,51,1),(38537,83,2),(50825,82,4),(53897,102,2),(27913,8,3),(52489,8,4),(93193,10,0),(19633,89,5),(68785,130,5),(38065,114,5),(70833,92,3),(50353,72,3),(83121,72,4),(22705,79,3),(71857,96,0),(84145,51,4),(53425,80,0),(38449,97,3),(71217,101,0),(50737,89,0),(83505,44,0),(23089,65,1),(39473,39,1),(72241,39,0),(51761,89,1),(84529,48,3),(53809,80,1),(52273,45,2),(85041,10,5),(55345,11,1),(5841,114,1),(67281,129,1),(21201,80,2),(70353,60,1),(82641,60,0),(68817,95,2),(70865,34,1),(22737,79,4),(71889,34,0),(84177,51,3),(38481,114,0),(71249,101,1),(23121,116,2),(39505,26,0),(72273,43,3),(84561,26,5),(38545,24,2),(71313,75,1),(50833,61,4),(83601,61,3),(53905,60,2),(85137,34,5),(55825,26,1),(39265,114,4),(38497,49,4),(71265,40,2),(39521,22,3),(72289,5,5),(76897,119,5),(78945,101,2),(11681,22,1),(19873,5,3),(50593,73,0),(22945,5,4),(53665,51,0),(76961,102,3),(85153,27,4),(79009,92,4),(52513,119,4),(55585,119,3),(55841,102,1),(71361,6,1),(76993,6,2),(79041,119,2),(92353,119,1),(28033,7,0),(93313,119,0),(2486,1,0),(33206,127,0),(6326,1,1),(67766,33,1),(37046,126,3),(69814,109,1),(67894,16,3),(98614,15,0),(71734,124,1),(102454,124,0),(10646,110,4),(18838,86,5),(24982,127,5),(41366,110,3),(49558,14,2),(21142,111,5),(37526,55,5),(70294,75,2),(25238,89,3),(41622,106,0),(74390,33,2),(49814,41,4),(22678,69,3),(71830,55,1),(26774,69,4),(75926,106,2),(53398,12,4),(19222,76,3),(68374,84,0),(25366,93,0),(41750,93,1),(74518,84,1),(49942,49,2),(99094,15,1),(26902,65,4),(76054,64,2),(106774,30,1),(23062,77,0),(72214,55,0),(53782,123,4),(102934,123,3),(107030,106,1),(6502,1,2),(10598,45,4),(67942,16,4),(12646,36,2),(74086,127,4),(71782,90,2),(75878,98,4),(77926,125,2),(6566,131,2),(10662,18,3),(12710,1,5),(37286,42,5),(41382,18,4),(71846,46,1),(75942,33,0),(45222,104,4),(77990,29,3),(76070,84,5),(45350,97,5),(106790,13,3),(110630,12,0),(12998,132,5),(21190,94,3),(70342,74,4),(25286,98,0),(74438,53,4),(22726,86,0),(71878,46,0),(26822,41,0),(75974,50,3),(78022,12,5),(6982,131,1),(19270,62,1),(68422,62,0),(13126,97,2),(21318,36,1),(25414,36,0),(74566,53,3),(22854,86,1),(26950,45,3),(76102,28,5),(23110,77,1),(72262,63,3),(78406,36,5),(22918,42,2),(27014,7,5),(45446,121,5),(53638,86,2),(45702,104,3),(78470,29,4),(53894,94,4),(23302,8,1),(45830,8,2),(54022,121,2),(107270,121,1),(111110,121,0),(8922,18,1),(17114,111,1),(9434,1,3),(24794,126,1),(19034,77,2),(35418,18,2),(25178,57,1),(41562,108,2),(11354,69,0),(35930,69,1),(42074,66,2),(26714,57,0),(9626,1,4),(34202,129,4),(24986,92,2),(41370,100,4),(49562,127,2),(25242,48,1),(41626,18,0),(49818,31,3),(42138,69,5),(19226,76,4),(35610,55,4),(25370,48,0),(41754,35,3),(49946,14,5),(11546,64,0),(36122,55,3),(42266,30,5),(26906,65,3),(51482,38,5),(51738,31,4),(13002,115,3),(21194,111,0),(25290,98,1),(13514,23,4),(19274,113,2),(35658,54,2),(13130,88,4),(21322,23,0),(37706,74,5),(25418,40,3),(41802,18,5),(26954,23,5),(45386,105,5),(45642,66,5),(46154,69,2),(42378,117,5),(45450,100,3),(53642,42,1),(45706,117,0),(53898,29,0),(46218,27,2),(51978,117,4),(45834,35,4),(54026,25,3),(3506,130,0),(34226,129,3),(68786,113,3),(38066,58,5),(70834,109,0),(71858,96,1),(36146,45,5),(68914,21,4),(99634,107,4),(100658,100,5),(101426,124,5),(103474,107,3),(104498,11,2),(21202,21,2),(70354,111,2),(25298,72,1),(74450,52,2),(11474,132,4),(68818,86,4),(70866,21,0),(74962,72,5),(22738,58,4),(71890,38,3),(26834,58,3),(75986,33,5),(23122,57,2),(39506,77,5),(72274,21,5),(100946,108,5),(102994,52,5),(107090,72,2),(76882,103,5),(101458,86,3),(103506,103,0),(107602,30,2),(104530,38,4),(11666,132,3),(42386,61,5),(27026,48,5),(53906,80,5),(76946,64,5),(51986,93,5),(101138,83,3),(107282,52,1),(77074,84,2),(101650,83,4),(107794,103,2),(55826,9,3),(104978,9,4),(39266,90,5),(76130,115,5),(100706,73,3),(45410,80,3),(106850,81,0),(76898,98,3),(101474,90,0),(46178,66,1),(78946,40,1),(103522,90,1),(107618,81,1),(104546,46,2),(110690,12,1),(11682,115,1),(42402,81,2),(45474,80,4),(76962,115,0),(46242,117,2),(79010,27,0),(77090,25,2),(101666,62,4),(107810,61,2),(111650,27,1),(78530,115,4),(76994,50,4),(79042,23,3),(23362,23,1),(39746,6,3),(101186,74,0),(45890,6,4),(107330,52,0),(105026,120,4),(111170,120,3),(111682,103,1),(56066,8,0),(4972,2,0),(66412,128,0),(12652,2,1),(74092,127,3),(21292,111,4),(37676,87,5),(49964,128,5),(82732,111,3),(99116,15,2),(42284,112,5),(75052,56,5),(50476,90,3),(83244,107,0),(99628,42,4),(45356,70,3),(53548,70,4),(106796,13,4),(38444,77,3),(50732,94,0),(83500,94,1),(99884,50,2),(53804,66,4),(46124,78,0),(107564,124,4),(13004,2,2),(21196,46,4),(25292,37,2),(13132,132,2),(21324,19,3),(25420,2,5),(74572,43,5),(82764,19,4),(90444,105,4),(90700,98,5),(25996,133,5),(42380,95,3),(50572,99,0),(45452,87,0),(53644,42,0),(13964,132,1),(38540,63,1),(26252,98,2),(42636,37,1),(50828,37,0),(45708,87,1),(53900,46,3),(46220,78,1),(45836,43,2),(54028,8,5),(90892,122,5),(107276,87,2),(91404,105,3),(107788,95,4),(46604,9,1),(91660,9,2),(108044,122,2),(17844,19,1),(34228,112,1),(18868,2,3),(49588,127,1),(38068,78,2),(70836,19,2),(50356,58,1),(83124,109,2),(22708,70,0),(71860,70,1),(84148,67,2),(53428,58,0),(19252,2,4),(68404,130,4),(49972,93,2),(82740,101,4),(99124,128,2),(50484,49,1),(83252,19,0),(99636,32,3),(84276,70,5),(38452,77,4),(71220,56,4),(50740,49,0),(83508,36,3),(99892,15,5),(23092,65,0),(72244,56,3),(84532,31,5),(53812,66,3),(102964,39,5),(103476,32,4),(26004,116,3),(42388,112,0),(50580,99,1),(27028,24,4),(38548,114,2),(71316,55,2),(26260,89,4),(42644,24,0),(75412,75,5),(50836,41,3),(83604,19,5),(53908,24,5),(90772,106,5),(91284,67,5),(92308,70,2),(84756,118,5),(90900,101,3),(107284,43,1),(91412,118,0),(107796,30,0),(92436,28,2),(103956,118,4),(91668,36,4),(108052,26,3),(7012,131,0),(68452,130,3),(76132,59,5),(72292,46,5),(42404,22,2),(50596,73,1),(22948,133,4),(45476,59,4),(53668,59,3),(46244,58,2),(79012,78,5),(23332,133,3),(84772,62,5),(54052,49,5),(107812,81,5),(103972,94,5),(111652,10,3),(78532,91,5),(90820,81,3),(92356,67,1),(23364,116,1),(84804,82,2),(90948,81,4),(92484,118,2),(46724,24,1),(79492,7,3),(91780,7,4),(112132,9,0),(9944,3,0),(25304,3,1),(42584,112,4),(75352,88,5),(99928,129,5),(84568,113,5),(100952,91,3),(90712,71,3),(107096,71,4),(76888,78,3),(101464,95,0),(107608,67,4),(92248,79,0),(26008,3,2),(42392,47,4),(50584,38,2),(26264,133,2),(42648,20,3),(50840,3,5),(51992,134,5),(84760,96,3),(101144,100,0),(90904,88,0),(107288,43,0),(27928,133,1),(77080,64,1),(52504,99,2),(85272,38,1),(101656,38,0),(91416,88,1),(107800,47,3),(92440,79,1),(91672,44,2),(108056,9,5),(93208,10,1),(35688,20,1),(68456,113,1),(37736,3,3),(99176,128,1),(76136,79,2),(100712,59,1),(45416,71,0),(106856,59,0),(38504,3,4),(99944,94,2),(100968,50,1),(76904,78,4),(101480,50,0),(46184,66,0),(107624,67,3),(52008,117,3),(84776,113,0),(101160,100,1),(54056,25,4),(77096,115,2),(52520,90,4),(85288,25,0),(101672,42,3),(107816,25,5),(14024,132,0),(84808,23,2),(101192,74,1),(45896,134,4),(90952,60,4),(107336,60,3),(92488,59,2),(46664,134,3),(108104,50,5),(46728,117,1),(93448,25,1),(19888,4,0),(50608,4,1),(85168,113,4),(52016,4,2),(84784,48,4),(101168,39,2),(52528,134,2),(85296,21,3),(101680,4,5),(103984,135,5),(55856,134,1),(105008,100,2),(71376,21,1),(75472,4,3),(90832,72,0),(77008,4,4),(92368,67,0),(104016,118,3),(108112,26,4),(105040,91,4),(28048,133,0),(91792,135,4),(93328,135,3),(93456,118,1),(39776,5,0),(101216,5,1),(104032,5,2),(105056,135,2),(111712,135,1),(56096,134,0),(79552,6,0),(112192,135,0)]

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

def orbChk (m : Nat) : Bool :=
  match orbTable.find? (fun e => e.1 == m) with
  | some e => decide (e.2.1 < 136) && decide (e.2.2 < 6) &&
      (List.range 17).all (fun x => m.testBit (aff e.2.1 x) == (reps6.getD e.2.2 0).testBit x)
  | none => false

def mk7 (a0 a1 a2 a3 a4 a5 a6 : Nat) : Nat := 2 ^ a0 + 2 ^ a1 + 2 ^ a2 + 2 ^ a3 + 2 ^ a4 + 2 ^ a5 + 2 ^ a6

/-- `x` closes a Paley triangle with two elements of `l`. -/
def triAny (l : List Nat) (x : Nat) : Bool := l.any (fun y => l.any (fun z => pal y z && pal y x && pal z x))

theorem triAny_sound {l : List Nat} {x : Nat} (h : triAny l x = true) :
    ∃ y ∈ l, ∃ z ∈ l, pal y z = true ∧ pal y x = true ∧ pal z x = true := by
  obtain ⟨y, hy, h1⟩ := List.any_eq_true.mp h
  obtain ⟨z, hz, h2⟩ := List.any_eq_true.mp h1
  simp only [Bool.and_eq_true] at h2
  exact ⟨y, hy, z, hz, h2.1.1, h2.1.2, h2.2⟩

/-- Increasing 7-tuples with smallest element `a0`, pruned at the first Paley triangle; the triangle-free ones
must hit the orbit table. -/
def chkA (a0 : Nat) : Bool :=
  (List.range' (a0 + 1) (16 - a0)).all fun a1 =>
  (List.range' (a1 + 1) (16 - a1)).all fun a2 => triAny [a0, a1] a2 ||
  (List.range' (a2 + 1) (16 - a2)).all fun a3 => triAny [a0, a1, a2] a3 ||
  (List.range' (a3 + 1) (16 - a3)).all fun a4 => triAny [a0, a1, a2, a3] a4 ||
  (List.range' (a4 + 1) (16 - a4)).all fun a5 => triAny [a0, a1, a2, a3, a4] a5 ||
  (List.range' (a5 + 1) (16 - a5)).all fun a6 => triAny [a0, a1, a2, a3, a4, a5] a6 ||
    orbChk (mk7 a0 a1 a2 a3 a4 a5 a6)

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
    (a0 a1 a2 a3 a4 a5 a6 : Nat) (h1 : a0 < a1) (h2 : a1 < a2) (h3 : a2 < a3)
    (h4 : a3 < a4) (h5 : a4 < a5) (h6 : a5 < a6) (h7 : a6 < 17)
    (p0 : P a0) (p1 : P a1) (p2 : P a2) (p3 : P a3) (p4 : P a4) (p5 : P a5) (p6 : P a6) :
    orbChk (mk7 a0 a1 a2 a3 a4 a5 a6) = true := by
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
  rcases g4 a5 ⟨by omega, by omega⟩ with t | g5
  · exact (tri _ _ (by simp [p0, p1, p2, p3, p4]) p5 t).elim
  rcases g5 a6 ⟨by omega, by omega⟩ with t | g6
  · exact (tri _ _ (by simp [p0, p1, p2, p3, p4, p5]) p6 t).elim
  exact g6

theorem mask_tuple {M : Finset (Fin 24)} (hM : ∀ v ∈ M, 7 ≤ v.val) (hc : M.card = 7) :
    ∃ a0 a1 a2 a3 a4 a5 a6 : Nat, a0 < a1 ∧ a1 < a2 ∧ a2 < a3 ∧ a3 < a4 ∧ a4 < a5 ∧ a5 < a6 ∧
      a6 < 17 ∧ maskOf M = mk7 a0 a1 a2 a3 a4 a5 a6 ∧
      ∀ x ∈ [a0, a1, a2, a3, a4, a5, a6], (maskOf M).testBit x = true := by
  set N := M.image (fun v : Fin 24 => v.val - 7) with hNdef
  have hN : N.card = 7 := by
    rw [hNdef, Finset.card_image_of_injOn, hc]
    intro v hv w hw hvw
    have := hM v hv; have := hM w hw
    exact Fin.ext (by simp only at hvw; omega)
  have hlt : ∀ i ∈ N, i < 17 := by
    intro i hi
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hi
    have := w.isLt; omega
  have hlen : (N.sort).length = 7 := by rw [Finset.length_sort, hN]
  have hpw := (Finset.sortedLT_sort N).pairwise
  have ht : (N.sort).toFinset = N := by rw [Finset.sort_toFinset]
  have hmask : maskOf M = ((N.sort).map (fun i => 2 ^ i)).sum := by
    rw [← List.sum_toFinset _ hpw.nodup, ht]
    rfl
  have hmem : ∀ i ∈ N.sort, i < 17 := fun i hi => hlt i ((Finset.mem_sort _).mp hi)
  have hbit : ∀ i ∈ N.sort, (maskOf M).testBit i = true :=
    fun i hi => (testBit_maskOf M i).mpr ((Finset.mem_sort _).mp hi)
  generalize N.sort = l at hlen hpw hmask hmem hbit
  rcases l with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, l⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp only [List.length_cons, List.length_nil] at hlen <;> try omega
  refine ⟨a0, a1, a2, a3, a4, a5, a6, ?_, ?_, ?_, ?_, ?_, ?_, hmem a6 (by simp), ?_, ?_⟩
  · exact List.rel_of_pairwise_cons hpw (by simp)
  · exact List.rel_of_pairwise_cons hpw.of_cons (by simp)
  · exact List.rel_of_pairwise_cons hpw.of_cons.of_cons (by simp)
  · exact List.rel_of_pairwise_cons hpw.of_cons.of_cons.of_cons (by simp)
  · exact List.rel_of_pairwise_cons hpw.of_cons.of_cons.of_cons.of_cons (by simp)
  · exact List.rel_of_pairwise_cons hpw.of_cons.of_cons.of_cons.of_cons.of_cons (by simp)
  · rw [hmask]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, mk7]
    ring
  · exact hbit

/-- Some affine automorphism maps `M` to a representative. -/
theorem orbit_pick {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M) :
    ∃ k, ∃ hk : k < 136, ∃ j, j < 6 ∧
      ∀ x, x < 17 → (maskOf M).testBit (aff k x) = (reps6.getD j 0).testBit x := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, h1, h2, h3, h4, h5, h6, h7, hm, hbits⟩ := mask_tuple H.hM H.hc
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
  have ho := tuple_case (fun x => (maskOf M).testBit x = true) hP a0 a1 a2 a3 a4 a5 a6
    h1 h2 h3 h4 h5 h6 h7 (hbits a0 (by simp)) (hbits a1 (by simp)) (hbits a2 (by simp))
    (hbits a3 (by simp)) (hbits a4 (by simp)) (hbits a5 (by simp)) (hbits a6 (by simp))
  rw [← hm] at ho
  · unfold orbChk at ho
    split at ho
    · rename_i e _
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, beq_iff_eq] at ho
      exact ⟨e.2.1, ho.1.1, e.2.2, ho.1.2, ho.2⟩
    · cases ho

/-- After the orbit step `M` is exactly the representative `r`. -/
theorem orbit_step {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M) :
    ∃ j, j < 6 ∧ ∃ G' M', Hyp G' M' ∧
      ∀ v : Fin 24, v ∈ M' ↔ 7 ≤ v.val ∧ (reps6.getD j 0).testBit (v.val - 7) = true := by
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
    (d3 d4r d4k d5 : List Nat) (hd : descOK m d3 d4r d4k d5 = true) {steps fuel fm : Nat}
    {chunks : List Nat}
    (cert : checkRef 12 12 4095 255 steps fuel (fullMask fm d3 d4r d4k d5) (inputs4 d3 d4r d4k d5) chunks
      = true) : False := by
  apply core m d3 d4r d4k d5 G H.hK H.hI H.h0 (hblock_of H.hb) _ _ hs hd cert
  · intro S hS
    apply H.tri S
    intro v hv
    rcases htm v.val v.isLt (hS v hv) with h | h
    · exact Or.inl h
    · exact Or.inr ((hrep v).mpr h)
  · intro S hS
    apply H.ind S
    intro v hv
    obtain ⟨h3, hn⟩ := hrm v.val v.isLt (hS v hv)
    exact ⟨h3, fun hm => hn ((hrep v).mp hm)⟩

def d_0x4db_fmask : Nat := 0x6000000000000000000000000000000000000000000000000000000000000000c00000000000000000000000000000000000000000000000000000000000000080000f000000000000000000001b60000b6d82d9
def d_0x4db_d3 : List Nat := [0x7,0xb,0x13,0xd,0x15,0x19,0x182,0x882,0x6002,0x22002,0x184,0x884,0x504,0x20104,0x6004,0x22004,0x188,0x888,0x508,0x20108,0xc08,0x4408,0x2808,0x6008,0x22008,0x510,0x20110,0xc10,0x4410,0x2810,0x22010]
def d_0x4db_d4r : List Nat := []
def d_0x4db_d4k : List Nat := []
def d_0x4db_d5 : List Nat := [0x9e,0x11e,0x90e,0x2080e,0x916,0x2116,0x91a,0x211a,0x490a,0x2480a,0x4912,0x49c,0x248c,0x2048c,0x2408c,0x2480c,0x2494,0x24094,0x2498,0x20498]
def d_0x4db_chunks : List Nat := [
0x1b02902a04001a00000100400301100500600900700201800802502302101f00a00f01401501300e01a02004f02902a01e03103205104204103a03c02e05004303503602702804704f00000301101201000201803803905105100000500600900700201800a01500e01301a02202000f01400802502302101f04203a03c05003503604d04102d02804304100002501802002302201f02101e03f01e00001f00301100600a00900700202300d01501000b02200e00c00501a01400f00802501802102004b01e03f02b02c04f04403a03c04904e03402d04c04603702704504f00000a00900700202200600d00e00c00501a01501000b02300f01400802501802102003303504904a03a03b02d04804f02703d04504f00000301101c02b02c04b04b00000301101201000202203103204b04b00000401a02601a00000101a02502500001802002302201f02101a01b01d03e01a00001801902401800001701902302300001601902102100001701802202200001601802002000001601701f01f,
0x1a01d04f01d00001a01d01d00000100400501a02502202001f02f030]

theorem tm_4db : ∀ v, v < 24 → (Tm 0x4db).testBit v = true → v < 5 ∨ (7 ≤ v ∧ (0x4db : Nat).testBit (v - 7) = true) := by decide
theorem rm_4db : ∀ v, v < 24 → (Rm 0x4db).testBit v = true → 5 ≤ v ∧ ¬ (7 ≤ v ∧ (0x4db : Nat).testBit (v - 7) = true) := by decide
def desc_4db : descOK 0x4db d_0x4db_d3 d_0x4db_d4r d_0x4db_d4k d_0x4db_d5 = true := by decide +kernel
def cert_4db : checkRef 12 12 4095 255 20 45 (fullMask d_0x4db_fmask d_0x4db_d3 d_0x4db_d4r d_0x4db_d4k d_0x4db_d5) (inputs4 d_0x4db_d3 d_0x4db_d4r d_0x4db_d4k d_0x4db_d5) d_0x4db_chunks = true := by
  decide +kernel

def d_0xc5b_fmask : Nat := 0x6000000000000000000000000000000000000000000000000000000000000000c00000000000000000000000000000000000000000000000000000000000000080000f0000000000000000022d8b6000000d82d9
def d_0xc5b_d3 : List Nat := [0x7,0xb,0x13,0xd,0x15,0x19,0x182,0x882,0x22002,0x60002,0x184,0x884,0x504,0x20104,0x2804,0x22004,0x60004,0x188,0x888,0x508,0x20108,0xc08,0x40408,0x2808,0x22008,0x60008,0x510,0x20110,0xc10,0x40410,0x2810,0x22010,0x60010]
def d_0xc5b_d4r : List Nat := []
def d_0xc5b_d4k : List Nat := []
def d_0xc5b_d5 : List Nat := [0x9e,0x11e,0x90e,0x2080e,0x916,0x20816,0x91a,0x4011a,0x40912,0x42112,0x49c,0x248c,0x2048c,0x2494,0x20494,0x42114,0x2498,0x20498,0x42098]
def d_0xc5b_chunks : List Nat := [
0x2a04201a00000100400300c00501a02502101f00600a00f00d00b00201801401100802301504802902a01e03203303a04404903b03d02e02f05104f03f04800000300c00d00b00201803903a05103a00000502300600900700d00b00201800a00e01a02202001f00f01501401100802502104403b03d05005103603f04302702804904900002501802002302201f02101e04101e00000300c00500600d00b00900202301200a01401000701102501802100f01500e01a02202001f02601e04102b02c04804603b03d04a04e04d03503f02d05204703702804304800000d00b00900202200601200a01301100502501401000701801500f00e01a02302101f03403604a04c04b03b03c03802d04805202803e04504800000300c01c02b02c02602600000300c00d00b00202203203304c02600000401a02601a00000101a02502500001802002302201f02101a01b01d04001a00001801902401800001701902302300001601902102100001701802202200001601802002000001601701f01f,
0x1a01d04801d00001a01d01d00000100400501a02502202001f03003101b029]

theorem tm_c5b : ∀ v, v < 24 → (Tm 0xc5b).testBit v = true → v < 5 ∨ (7 ≤ v ∧ (0xc5b : Nat).testBit (v - 7) = true) := by decide
theorem rm_c5b : ∀ v, v < 24 → (Rm 0xc5b).testBit v = true → 5 ≤ v ∧ ¬ (7 ≤ v ∧ (0xc5b : Nat).testBit (v - 7) = true) := by decide
def desc_c5b : descOK 0xc5b d_0xc5b_d3 d_0xc5b_d4r d_0xc5b_d4k d_0xc5b_d5 = true := by decide +kernel
def cert_c5b : checkRef 12 12 4095 255 20 47 (fullMask d_0xc5b_fmask d_0xc5b_d3 d_0xc5b_d4r d_0xc5b_d4k d_0xc5b_d5) (inputs4 d_0xc5b_d3 d_0xc5b_d4r d_0xc5b_d4k d_0xc5b_d5) d_0xc5b_chunks = true := by
  decide +kernel

def d_0xcb3_fmask : Nat := 0x6000000000000000000000000000000000000000000000000000000000000000c00000000000000000000000000000000000000000000000000000800000008880000febfbdbffa65ff4c4c7fb9ff5177f6b5dff
def d_0xcb3_d3 : List Nat := [0x7,0xb,0x13,0xd,0x15,0x19,0x182,0x882,0x5002,0x44002,0x60002,0x184,0x884,0x1104,0x20104,0x5004,0x44004,0x60004,0x188,0x888,0x1108,0x20108,0x1808,0x5008,0x44008,0x60008,0x1110,0x20110,0x1810,0x5010,0x60010]
def d_0xcb3_d4r : List Nat := []
def d_0xcb3_d4k : List Nat := [0x400282,0x808082,0x110082,0x500082,0x406002,0x400284,0x18084,0x808084,0x500084,0xc00084,0x406004,0x708,0xa00108,0x2a08,0x440208,0x88808,0x180808,0x150008,0x540008,0x380008,0x2a10,0x22210,0x804410,0xa810,0x88810,0x180810,0x222010,0xc04010,0xe00010]
def d_0xcb3_d5 : List Nat := [0x9e,0x11e,0x101e,0x90e,0x916,0x40116,0x100116,0x4906,0x400906,0x810806,0x91a,0x4011a,0x121a,0x490a,0x4090a,0x2480a,0x12400a,0x4912,0x42112,0x104112,0x48112,0x109c,0x121c,0x40101c,0x2108c,0x4108c,0x2408c,0x42040c,0x2480c,0x40900c,0x81200c,0x90200c,0x12400c,0x21094,0x41094,0x24094,0x42114,0x48114,0x108114,0x9214,0x841014,0x200498,0x21098,0x41098,0x81098,0x204098]
def d_0xcb3_chunks : List Nat := [
0xd20c109409909b04309a0ca0c909f09300006206105504604402704e06507202e02a00e07305004f0160aa0a80c20cf09805500004300404504101106505c0580130d40d80a404300002b05303f03e03b02807005403706704d04a00807607506f04b04900205004f01600c06507202e02a00e07301000f00909c0a00bb0910b30930980c10cf0a20a000002200b00d01502d02900a07201401200807602f02802101107302a0750650710700320b506c07c07d0c30c008408808908b08c0c40bc07f0780ce0b608d0ce00007506507007307206f07106c06e0ac06c00000b02202602100a07207c07d0c30c300001506f06507101401200b02200d02602c02a00807607507003202d02900a07302802101107202f08308508606e0ac0b50b807c07d08b0780cc0b908d0880cd0c507f0b500000706707607600000106707507500006507007307206f07106706b06d0ab06700006506607406500006406607307300006306607107100006406507207200006306507007000006306406f06f,
0x4003903603401a03002a07507103c03801807303d03705d05606702001d01705e05901e07606f0ac0af08408b0d508d0d608705107e0b20770780b00800c70690970960cb09e0d70a70a60b10bf0d109008f0940b40b400004d04a00806f04900205004f01602e02a00e02702300f00c06507107000600500305304b02b05204c0240720760670750b308e0920680bd0a30b709909c0c606906a06900001501200802f07507106f03202802501407607005d01706205604903002a01807305104e01b07203603401a03503300a0650ad0770b207f0b00790ba0a005a0950970d00c80a609d0d705100005f05a02d04e07307204d04a00807606f06205c05005404903706704504101103e02807003b03801207507104804704003903403503300a0650d30550930c20b30a90910d80bb0be0a10a70d705a00004b00205404903705004f01602e02a00e02702301c01a01b01900c06507302001d01700600500301000f00906105704206003a05e05b01f07203f03d0310930960980cf0a30a5,
0x7606d06506500007606d06d00000100700807607507207006f08108206b07a07b0ae07600000100700b07506507007307206f0710ce07a07b08408306e0ac06500000b02602100a0650220b408908a06e0d508408400007002200d02602102d02901200801502f03202501406205404903e03b02807203503300a065]

theorem tm_cb3 : ∀ v, v < 24 → (Tm 0xcb3).testBit v = true → v < 5 ∨ (7 ≤ v ∧ (0xcb3 : Nat).testBit (v - 7) = true) := by decide
theorem rm_cb3 : ∀ v, v < 24 → (Rm 0xcb3).testBit v = true → 5 ≤ v ∧ ¬ (7 ≤ v ∧ (0xcb3 : Nat).testBit (v - 7) = true) := by decide
def desc_cb3 : descOK 0xcb3 d_0xcb3_d3 d_0xcb3_d4r d_0xcb3_d4k d_0xcb3_d5 = true := by decide +kernel
def cert_cb3 : checkRef 12 12 4095 255 26 84 (fullMask d_0xcb3_fmask d_0xcb3_d3 d_0xcb3_d4r d_0xcb3_d4k d_0xcb3_d5) (inputs4 d_0xcb3_d3 d_0xcb3_d4r d_0xcb3_d4k d_0xcb3_d5) d_0xcb3_chunks = true := by
  decide +kernel

def d_0x126d_fmask : Nat := 0x56000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000008280000ff3afe7b6bf77a7fdbf73edffffdbdfbcfb
def d_0x126d_d3 : List Nat := [0x7,0xb,0x13,0xd,0x15,0x19,0x282,0x10082,0x1402,0x80402,0x3002,0x284,0x10084,0x604,0x2204,0x1404,0x80404,0x3004,0x11004,0x288,0x10088,0x608,0x2208,0x1408,0x80408,0x3008,0x11008,0x610,0x2210,0x1410,0x80410,0x3010,0x11010]
def d_0x126d_d4r : List Nat := []
def d_0x126d_d4k : List Nat := [0x800182,0x100882,0x808082,0x500082,0xc00082,0x201102,0x406002,0x602002,0xa80002,0x800184,0x100884,0x808084,0xc00084,0x800504,0x804404,0x406004,0x602004,0xe0004,0x1c0004,0xa80004,0x800508,0x30108,0x60208,0x54008,0x38008,0x888008,0x150008,0x800510,0x60210,0x804410,0xa810,0x2a010,0x222010,0x602010,0x1c010,0x38010,0xa8010,0x888010,0x150010,0x2a0010,0xa80010,0xe00010]
def d_0x126d_d5 : List Nat := [0x9e,0x11e,0x21e,0x41e,0x101e,0x120e,0x1020e,0x1040e,0x1216,0x10216,0x90206,0x210206,0x810206,0x12406,0x410406,0x410806,0x211a,0x121a,0x920a,0x8120a,0x80120a,0x90020a,0x1240a,0x82112,0x9212,0x81212,0x801212,0x204212,0x208212,0x12412,0x208412,0x49c,0x109c,0x209c,0x211c,0x901c,0x248c,0x8108c,0x8120c,0x80120c,0x10420c,0x1240c,0x12040c,0x2494,0x4914,0x42114,0x82114,0x104114,0x480114,0x9214,0x81214,0x801214,0x204214,0x208214,0x12414,0x208414,0x408414,0x2498,0x21098,0x41098,0x81098]
def d_0x126d_chunks : List Nat := [
0x8f0910fc09100000806e07c00a07e07b07907802300b01102402100f07f07a0e30c80980800820e00e200000c00300500e00a07e07907800806e07c07b00b01102302402100f07f07a08a0930940e20ee08d08f0860890c80e30800820980e00ee00000e00b01100f00c00307c06f0e408e09108a0950970ee08a00000807c07b00a07e06e07a07902300b01102402100f07f0780e30d408a0800820d008a00000500e00300806e07b00a07e07c07a07802300b01102402100f07f0790860890c508d08e0e20950e30cb0920800820d906f00000b03a03b03900a07c0950960f50e700000f00c00307b0050e40e708d0e400000500e00f00c00306e0930940fc0c300000c00300e00a07e07a07900806e07c07b00b01102302402100f07f0780e40e709409708f0d40e308008208a0d00e400001e07007f07f00000207007e07e00006e07907c07b07807a0700730740c307000006e06f07d06e00006d06f07c07c00006c06f07a07a00006d06e07b07b00006c06e07907900006c06d078078,
0x9b0710db0be09700006100106601706b06005506a06805405104c01805b05701907c05f05904f0a20a40a50ac0be0f80fb0ba05b00002d02c01c06806603d02b02700806406200a07e02e02801f06106000107006e07907c07b07807a0b80be0fd0dd0ae0990750c40be00003a07a03e02007e07803b03900b01102402100f07f07902306100406506301406606001701b01800a02d02c02602501d01c01a01002b02703603102902e02801f03202f00806e04904703501500704604201207c0450410060870880cb0cd0f50800820d90920df0a60a70a40f40b80bb0b70fd0af0ae0fe0750bf0ef0f20a30d900006400a07c06706202007f07803d06606001707006a06805405104c01807e07a0f60cf0c10be09b0a10df0df00003a00500e00c00300806e07b00a07e07c07a07802300b01102402100f07f0790ee0850870880e20c50e708d08e0fc0970e30cb0920800820d90e300000503b03700807b03a00e00f00c00306e0930940910e80e209008e0fc0e200000b01100f00c00306e,
0xbc0cf0a40a50a70e60eb0b20a30d809c09a0d209a00003a06306100403700806e05303f03d02d00b02402100f07f07801103b03906406200a07b06606001706a06805405104d01907c0f00900ad0ff0c00bd0d50800820d00890e90ea0a40ac0fa0bd00000a07e07b07907801102402100f07c0c80d50890f90d500006e07a00b03a00a07b07903e03902007f07e07801103303000d07c0c60800810c80cd08904a0f00f000006706202007f07e0780610600010700a20710cf0990a200003f03604a04904004804402a07b0aa0ab0ed04a00006306100403700806e03b03906406200a07e07903a0900ad0ff0d60d70810d50d500007507607600006606001707006a06801b01800a07e07902b02700806e05405303f02e02d02605104d01907a09b0a10d50b10fd0c00bc0e10d500000500e00c00306e07900b03a07c03e03b03901102402100f07b02306706202007f07806100106606001707001b01800a07e07a08d08e0c30fc0cc0970d90c60800810cb0cd0dc0890ec09205b0cf099,
0xa07c00106b06005507006306100403c03800d07a05c05702106a06805405f05904f05204c02007f07e0780cf0f609909d0b40da0d10a10a90ce0da00003b03901103a02402100f06706202007f07806606001707001b01800a07e07a02d02602b02700802e02801f00d06e07c07b0cb0dc0890810ec0d00f10cf09b0db0bc0fd0ae0750e50e500005c05702106b06005507005f05904f06406200a07a05204c02007f07e07806306100406a06805403c03800d07c0a50d109d0a00dd0ce0b40ac0f10f100000500e02007f02e02801f02300a07e07b07907800b01102402100f07c0930940970910c90760ae07709a0980e00c80870890f907700000b01102402100f07f07a0800820e00e000002b02703603102903202f00804904703503402503a03b03900a00b01102402100f07a06100102e02d02606702001706b06006506301401b06e07c04601307b06806603d06906204307e07905e05504504100607005c05802207f0780fd0b50fe0b30b00bd0870880c70e90800820720e0099,
0x5702105a01605904f05001307a05204c02007f07e07806b05f06a06805405d05603807c0bc0820cb0dc0890810ec0d00750cf0dd0a50b60b40d109f0a00de0ce0c20ac0f306400006100106606001707001b01800a07e02d02c01c02b02700802e02801f06e07907c07b07807a09909b0db0b80fd0ae0750c407500000b02400f01106702007e06406200a00106b06005507006501406306100405c05702107f07907b07807a05a01605f05902e02801f05004c01307c02b02700806e05304f02c0800820ca0d00890e704e0cf0f609909d0b60b40d10c40a80a90ae0f70fd0b908200006606001706a06805401b01800a05204c02007f07e02d02c01c04e04b00902b02700802e02801f06e07907c07b07807a0a40ac0f40ce0b809e0fd0ae0750c404e00000b07b02402100f01106606001706a06805401b01800a07c05204c02007f07e07802d02604e04b00902b02700802e02801f00d06e07a0790e50800820ca0d00890e70da0a40ac0f40ce0bc09e0fd0ae0750d30bc000067064062,
0xc90740800800000c907407400000201e02007f07e07b07907808b08c0730830840c90c900000201e06e02000500e03a02307f07902402100f07b00b01100a07e07c07a0780e30830840a20770c50cc08d08e0970980960870640920ca0ec0800890cb08000000b03a0870880e708700003b03901103a07b02400f06706406200a06005506501406306100405c]

theorem tm_126d : ∀ v, v < 24 → (Tm 0x126d).testBit v = true → v < 5 ∨ (7 ≤ v ∧ (0x126d : Nat).testBit (v - 7) = true) := by decide
theorem rm_126d : ∀ v, v < 24 → (Rm 0x126d).testBit v = true → 5 ≤ v ∧ ¬ (7 ≤ v ∧ (0x126d : Nat).testBit (v - 7) = true) := by decide
def desc_126d : descOK 0x126d d_0x126d_d3 d_0x126d_d4r d_0x126d_d4k d_0x126d_d5 = true := by decide +kernel
def cert_126d : checkRef 12 12 4095 255 50 91 (fullMask d_0x126d_fmask d_0x126d_d3 d_0x126d_d4r d_0x126d_d4k d_0x126d_d5) (inputs4 d_0x126d_d3 d_0x126d_d4r d_0x126d_d4k d_0x126d_d5) d_0x126d_chunks = true := by
  decide +kernel

def d_0x12cd_fmask : Nat := 0x56000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000008280000fffefffffbfffbffffff3f9fffdfbfffc7b
def d_0x12cd_d3 : List Nat := [0x7,0xb,0x13,0xd,0x15,0x19,0x282,0x10082,0x4402,0x80402,0x6002,0x284,0x10084,0x604,0x2204,0x4404,0x80404,0x6004,0x14004,0x288,0x10088,0x608,0x2208,0x4408,0x80408,0x6008,0x14008,0x610,0x2210,0x4410,0x80410,0x6010,0x14010]
def d_0x12cd_d4r : List Nat := []
def d_0x12cd_d4k : List Nat := [0x800182,0x100882,0x808082,0x500082,0xc00082,0x1502,0x3802,0x602002,0x444002,0xa8002,0x2a0002,0x1c0002,0x380002,0xa80002,0x800184,0x100884,0x808084,0x500084,0xc00084,0xa00104,0x88804,0x301004,0x602004,0x80c004,0x444004,0xc04004,0xa8004,0xe0004,0x2a0004,0x1c0004,0x380004,0xa80004,0x800508,0x11108,0x30108,0xa00108,0x60208,0x440208,0x301008,0x38008,0x888008,0x150008,0x2a0008,0x380008,0xa80008,0x700008,0x30110,0x180810,0x203010,0x111010,0x2a010,0x222010,0x602010,0x38010,0x888010,0x70010,0x150010,0x2a0010,0x380010,0xa80010,0x700010]
def d_0x12cd_d5 : List Nat := [0x9e,0x21e,0x41e,0x401e,0x420e,0x1020e,0x1040e,0x8116,0x4216,0x8216,0x10216,0x10416,0x90206,0x210206,0x810206,0x12406,0x410406,0x410806,0x411a,0x421a,0x241a,0x8410a,0x80120a,0x8420a,0x10420a,0x20420a,0x90020a,0x1240a,0x10240a,0x42040a,0x84200a,0x90200a,0x92000a,0x84112,0x480112,0x801212,0x84212,0x204212,0x12412,0x102412,0x208412,0x204812,0x49c,0x409c,0x211c,0x411c,0x248c,0x4210c,0x4810c,0x40810c,0x48010c,0x8420c,0x10420c,0x20820c,0x90020c,0x1240c,0x10240c,0x42040c,0x48100c,0x84200c,0x92000c,0x2494,0x42114,0x82114,0x84114,0x104114,0x480114,0x84214,0x104214,0x204214,0x12414,0x102414,0x208414,0x842014,0x2498,0x20498,0x41098,0x42098,0x24098,0x84098,0x204098]
def d_0x12cd_chunks : List Nat := [
0xea12300000501501408e08b0890880950970ea09500000307e08c00e00501501408e08b08908809a11009e0950970ea11000001501702502200f08f08a09009210c07d00002601501702502200f08f08909f0a10a209a09009210111400000501500f00c00308b00e01701408e08c08a08809a0a30a508d1140960990ee09a00000501501408e08c08a0880950970ee08d00008b00f00c00307e00501500e01701408e08c08a0881101300950970a40a70ee09a00000503c04003b01408e08909d0a00fd11100001208c01501702601408e07e08a08900500e00f00c00308b11109709909a07f08d0a30f909d09e1140f900008b00f00c00308c00500e01408e07e08a08911012309d0a40f908d00001501702502200f08f0880900920f507f00000503c04003b01408e08a0a30a610a0e600001f08008f08f00000208008e08e00007e08908c08b08808a0800830840e608000007e07f08d07e00007d07f08c08c00007c07f08a08a00007d07e08b08b00007c07e08908900007c07d088088,
0x608002f02e02705905401b08c07406d01804103d01c07906f04708b06706202308f08806b05e0451360d50d40d30fe1340ac0aa0de12212e0b90bd11c0f70ba03d00005b04305d05007a07805c07907604e08b0c50c70c812212200001503c00500e01702502604003906706102207b06d05e04508006405707504c04701405a05302108f08805207a07806c06b05f03a06a06303e08b07006e00402f02902005d05604a07106f00908e08902d02801207e04b04800f08c01101000b05c05b04305004903d05805501608a09d09f0a01110e70eb0950ea0910a30a40990f10f50a813512f0f60ad0ac0b00f40fe0ff0f30bc0c80cf0d61181200c90cb0be0fc13412d0af0e20d810f10f00007b06b05e04506906503507506f02108f08e08804b04800f06d01808007a05d05c05004f04d03705905401b08a07707203408c0780740410bb0ba0c10f412d0ab0b60e30e110e12f0df12f00001502600500f00c00308c00e01701408e08b0890881140f90a50a70a807d11009d095123096099,
0xdb0d70c00f40a90ab0810f80ed0cc0c301e11e0ba0c611f1210ce0e900004f04d03706c06b05d07707203406806102b08b0690650350d20d612111f0c101e00007a07805c07407301e05905401b08c0c80c012e0c000003803202a05c05b04302902002f02e02704003a01308908007506f02108f08e08807b06507407301e06e06d00103603106605f01905004f04406c06b05d04b04800f08b0cd0d30cb0d00fb0a90f40c20c00b71161170c60d611e06600005601105b05702c07a07805c02b02800302f02902001307e08906e06d00108000a00800407106f00908e08a0d90dc0e41310cb0850f80a90ae10907100003b01400e02502200f08c02402f02902002d02801207e05b04304003a01308a06d00108000a00800407502108f08807106f00908e08905c07301e07807404107a06e05205905301a08b0e70eb0fd0a412c03d0870860ca0cb1340e21070a90ae0f40fc0c80c00d10cc11b0d100008508708700005805107a07805d05005c05b04304c01408e08902d02801207e049,
0x8a05d05007a07805c05b04307907604e0891340dc13610b0d50d40b50b60b310610b00003f03a02902002d02801203702f03000c07e03403100d08c06003206906503504404303806806102b08b1251120cb1340e01331240ce0c10c411f0c400007506f02108f08e08806e06d0010800b70810f40a90b700002d02801207e02f0290200d70851340cb08500001500f00c00307e00e01701408e08b08908811d0970e913009e0a10ea0ea00000e0170a40a708d0e900008903c04203b02108f02600c00307e02502200f08b00e01701408e08c08a0880e80910f20e90a10a213011d0a40a70990ee11d00002600c00307e02502200f08c00e01701408e08b0890880e90a70a813012c09e0990ea0e900001700c00302502200e04003b01405805102d02801202c01d02f02902007506f02108f08e00107406d01808001307e08901908c08a08807a06e05204304102e04b04800f06b05e04505004f04406806102b07707203408b0690600320e90990d109e13011d0a40f010a071136066134,
0xca00004c04701408b06b04505905401b08c06706102207401807b06d05e08007506f02108f08e08811a1220ba12e0f60b90ad0f405900000503c03b04003900e01308b02902002d02801203802f05b02c03403000c07e04f04d03704b04800f08906706102207b05e04506405707506f04c04701408c05a05302108f08e08806e06d00108006c06b05d05c05006a05f03a08a0e80ec0a30a60f00e712913508509e1130cb1340e012b0dc1330d21020ac0f60bb0ba0bf0f412a0f30a90e50b51080ec00005101207e05805301408c07a07805d05c05013612b0d50d412212b00000501501403c00e01702602500f04003903803202a05b04302f02902005805101201307e08a08903403100d08b06e06d00108006906503507506f06706102206a05f03a08c07a07805c06c06405705a05302108f08e08810f0ea0a30a50a60e60f00e708d0ee09109e0ec0990a20850f51350c410b0cd0d30cb1360f81150dd0a90c10f40f61280c80b00f30d300002d02805702c05101207e05805301408e,
0x8f04003b01401308b02902002d02805c05b02f02705805101207e01a08e08c08a08807a06e05204304102e07904b04f04d03706c06b05d07707203406806102b0890690650350f01290851130cb1340e20de1360ef0cc0b20601050d20d61041030b107200006b05e04508005004f04406806102b0770720340890690600320ac0b41031040ce06000008a02103b04003a01308c02f02902002d02805b04305805101207e07a07805d05c05007906f08e08904c04701408b06b05e08004904500606706202308f0880e70eb0871190861260cb1340e21360d50d410011a0ac0aa0b80f70d500001707f0ca09907f00001501702602502200f08f08a0a50a70a810c0a800003c02108e08903b01408b04003900500e02500802902007006e00402d02801203805c05b04302f02e02704f03703303000707e04d04a02404c04601308c04b04800f08a06b05e04508006706102208f0880ec09d0a00e70eb0871191350a30a408610c0ca0cb0c91340e00e20de0590d21320da12710d0ba0ac0f6,
0xeb0840920840000eb08408400000201f02108f08e08b08908809b09c0830930940eb0eb00000201f01501702602502200f08f0891230930940b70d30900920a808209f0a10a210109200001503c04203b06e00108007506f02108e08807401807b06d05e02502208f00500e00f07e08a08907f0970980820f20a90f40b90bb0d509d09e1010720a30a40fa082000021]

theorem tm_12cd : ∀ v, v < 24 → (Tm 0x12cd).testBit v = true → v < 5 ∨ (7 ≤ v ∧ (0x12cd : Nat).testBit (v - 7) = true) := by decide
theorem rm_12cd : ∀ v, v < 24 → (Rm 0x12cd).testBit v = true → 5 ≤ v ∧ ¬ (7 ≤ v ∧ (0x12cd : Nat).testBit (v - 7) = true) := by decide
def desc_12cd : descOK 0x12cd d_0x12cd_d3 d_0x12cd_d4r d_0x12cd_d4k d_0x12cd_d5 = true := by decide +kernel
def cert_12cd : checkRef 12 12 4095 255 56 117 (fullMask d_0x12cd_fmask d_0x12cd_d3 d_0x12cd_d4r d_0x12cd_d4k d_0x12cd_d5) (inputs4 d_0x12cd_d3 d_0x12cd_d4r d_0x12cd_d4k d_0x12cd_d5) d_0x12cd_chunks = true := by
  decide +kernel

def d_0x18d3_fmask : Nat := 0x440446000000000000000000000000000000000000000000000000000000000000088c00000000000000000000000000000000000000000000080000000800000008880000ffffffffffffffffffffffffffeffffffff
def d_0x18d3_d3 : List Nat := [0x7,0xb,0x13,0xd,0x15,0x19,0x182,0x882,0x6002,0x44002,0xc0002,0x184,0x884,0x2804,0x80804,0x6004,0x44004,0xc0004,0x188,0x888,0x2808,0x80808,0x6008,0x44008,0xc0008,0x2810,0x80810,0x6010,0x44010,0xc0010]
def d_0x18d3_d4r : List Nat := []
def d_0x18d3_d4k : List Nat := [0x400282,0x18082,0x808082,0x110082,0x500082,0xc00082,0x40602,0x60202,0x5402,0x804402,0x203002,0x222002,0x602002,0x70002,0xa80002,0x400284,0x18084,0x808084,0x110084,0x500084,0xc00084,0x20304,0x800504,0x11104,0x201104,0x220104,0xa00104,0xe04,0x40604,0x22204,0x402204,0x60204,0x5404,0x804404,0x101804,0x203004,0x15004,0x301004,0x2a004,0x222004,0x602004,0x80c004,0xc04004,0x70004,0x150004,0x2a0004,0x540004,0x380004,0xa80004,0x708,0x20308,0x1508,0x800508,0x11108,0x201108,0x30108,0x220108,0xa00108,0xe08,0x40608,0x402208,0x440208,0x5408,0x804408,0x880408,0x101808,0x203008,0x301008,0x2a008,0x222008,0x602008,0x80c008,0xc04008,0x888008,0x150008,0x2a0008,0x540008,0x380008,0xa80008,0x700008,0x710,0x20310,0x1510,0x800510,0x11110,0x201110,0x30110,0x220110,0xa00110,0xe10,0x40610,0x440210,0x5410,0x804410,0x101810,0x203010,0x15010,0x222010,0x602010,0x1c010,0x80c010,0xc04010,0xa8010,0x888010,0x2a0010,0x540010,0x380010,0xa80010]
def d_0x18d3_d5 : List Nat := [0x9e,0x21e,0x81e,0x201e,0x4001e,0x8001e,0x40001e,0x80001e,0x90e,0x80020e,0x480e,0x1080e,0x4080e,0x20080e,0x40080e,0x80080e,0x8200e,0x80200e,0x9000e,0x916,0x8216,0x10216,0x80216,0x200216,0x4816,0x40816,0x400816,0x800816,0x12016,0x82016,0x802016,0x4906,0x40906,0x400906,0x42106,0x82106,0x102106,0x84106,0x108106,0x9206,0x84206,0x408406,0x820806,0x840806,0x842006,0x411a,0x481a,0x4081a,0x40081a,0x80081a,0x4801a,0x48001a,0x90001a,0x490a,0x4090a,0x40090a,0x4210a,0x8410a,0x48010a,0x8420a,0x9020a,0x1240a,0x10240a,0x40840a,0x21040a,0x42040a,0x2480a,0x20480a,0x42080a,0x24080a,0x84080a,0x42100a,0x81200a,0x84200a,0x90200a,0x4912,0x40912,0x400912,0x42112,0x84112,0x84212,0x90212,0x900212,0x12412,0x102412,0x408412,0x24812,0x204812,0x410812,0x420812,0x240812,0x840812,0x842012,0x209c,0x409c,0x4009c,0x8009c,0x20009c,0x80021c,0x40041c,0x8401c,0x248c,0x20048c,0x8108c,0x4208c,0x8208c,0x2408c,0x8408c,0x20408c,0x24008c,0x4210c,0x4810c,0x80120c,0x8420c,0x21020c,0x90020c,0x10240c,0x40840c,0x42040c,0x2480c,0x20480c,0x21080c,0x82080c,0x24080c,0x84080c,0x82100c,0x84100c,0x48100c,0x9200c,0x81200c,0x84200c,0x90200c,0x24800c,0x92000c,0x2494,0x21094,0x41094,0x81094,0x42094,0x82094,0x84094,0x204094,0x240094,0x4914,0x42114,0x84114,0x801214,0x84214,0x208214,0x210214,0x900214,0x102414,0x408414,0x24814,0x204814,0x810814,0x820814,0x240814,0x840814,0x821014,0x841014,0x481014,0x92014,0x812014,0x842014,0x248014,0x920014,0x2498,0x20498,0x200498,0x21098,0x41098,0x81098,0x42098,0x82098,0x24098,0x84098,0x204098,0x240098,0x104218,0x90218,0x810218,0x900218,0x420418,0x24818,0x204818,0x240818,0x840818,0x821018,0x841018,0x812018,0x902018]
def d_0x18d3_chunks : List Nat := [
0x9310619812500003e04d04904201609e0b20b319008900001406a0080a106d0a209d09c04604801008307e03d03e04904201608a04d06605b03709f06000c06505c02e08207d03209e18608b1820b41721550960b00920f10ef18e0ac1a70b21d50b81b30d10d21a20a000001c06d0a209d09c01403e04801009f04904201608a04604d08307c03b09e0af0b11551830b40b50ab1b01d50a90b31a108b00001c03e09e03d03701404d06d0a208a09d09c04804201009f0460b60b71821af0af0ac1551b00b518600009e07706f06101c06d0a209d09c06205b01608a01404603e03d03704804201009f04d1860e11250af0b11551d60b40b50b71af1b00ac12500009f01401c06d0a209d09c06205b01608a04603e04804201008307e03d09e04d1820b40b61551d60b00b218e1a70ac12500000708c0a20a200000108c0a10a100008a09c09f09e09b09d08c09109512508c00008a08b0a008a00008908b09f09f00008808b09d09d00008908a09e09e00008808a09c09c00008808909b09b,
0x1c06f06b01201406d06a0080a20a109d08607905c07a08a09f09e0a80aa0d70880b41721110960920930971871e500003d03704801008a04904201609f04604d08307c03b09e1d20b81d31b10b00ac1a108800001c03e03d03701008a0b60b71d208b00003e03d03701401c04804201008a04d04608608406708307c03b09f08b0a00b60b71861d20a80aa0b30891d30ac0b51241c318600001c03e07e03d01406d06a0080a20a109d04801009e04904201608a08607905c04604d08307c03b09f1830aa0ab1821a70b40b317218e1d51110a90b81c30a000008a09d06d06a0080a20a109c0140af15515c0b40920e718608b08b00001406f06b01201a0a209c09b01601c03e03d0380110a109d08607905c07a08a09f09e0a80aa0d712f1830930a30a40b71731110971870e700006b01207706f06106203e06605b09f04d07607405903d03701008a01401c06d06a0080a20a109c04904201606806705a08507a05009e1250a00aa0d70e11b20b60b71b30ac0e70891d20af0b115c190092,
0x8608406806705a06d06a0080a20a109d08507a05008a0a00af0b10ff0f51831d60aa0ab1e50b31051d50b51241231721db0960971db00008307c03b06605b03708a09e04604d04801001406101506d06a0080a20a109d04704200b09f06005c00c1a11921840a90b81b00b41181721ae0960d10921e500004609f09e04804201008a01401c04d0a00b40b51821d30a80aa0b30880a000006a0080a101401c06d0a209d09b08a09e07706f06103e06205b01609f1720960920a00a80aa13f1830e10b21b21e50a000007607405904901608a04804201008507e05409e03e04d06806705a06605b03709f1860b20b31050a01831d518e1a80ab0b80e81b30a000007e03d03e04904804201004d04608307c03b08607906201609f06605b03708a02e06706504c06005c00c08207d03209e1a70ab0ac1b118e0b80b01e01111b21d70d10d21040ef1a218600009b01c03e09f08307e03d01404d06d0a208a09d09c04804201009e04612b1251860b10b208b1e51821a70b40ac15518e0b012b000,
0xe70e700003e04d0ab0ac0891db00001c04d08307c03b04604804201008a01406a0080a106d0a209e09c09b07706f06106605b03709f0a80aa0890ac1c30b51d30af0f515c1330920e10e71b30e700003e01401c04804201008a04d04606a0080a106d0a209d09b08307c03b07706f06108607905c06605b03709f12b1db0b60b71e50a80aa0f508b0b30891d30ac0b517213f1c30e11111b317200001407706f06b0120a209c09b06205f01a04601c03e06001506506103d0380110a109d08207c03109e03602e02503503302204b04402608a04d02b02901b03c03700b09f0af0b10ff0f512712f19d0b50a30a40dc0e017319f0960f00fd0971570b30891d90ac1191ad0f500006605b03703f09d09c08607905c02c02b02308107a02608a1d715711111c1da15700009e03d01407706f06103e04d04804201009f06605b03704608608406708307c03b08a1821af0af0ff0ab0ac0891b01d70b51241e01e500001407706106f06b01209f09e06205b01c03e04d076074059049042016046,
0x4804201009f01406205f01a09d06805a06706504c07706f06106001501c03e05505001808a06d06a0080a209c08307d03c03d0380110a109b05305200f02f02e00308508205809e1700af0b11830ab1841a10b81141220a91d51b00b411b1de1531061040ff0fb0a30a41d815c1a31470930db0ce1aa10600008307e03d01401609f04804201009e04603b08a09c03e04d01a0080a209d0490430170a109b1821a70b40ab0ac1b118e0b80b01540a40a517014a09618617000003e04901c03d06f06106603706205b01608a04804201004604c06705a03b0a209f09d09b08505404d07707606806005305905704007506a0430a109c08107e02a06505c02e02902500c08207d03209e0b20b31db0e71831d50aa0b50b81af11b1b31d60fd18e0a90e60e813e1a80a51080fc10315f1a60920f10d01a210800001407706f06101508a09f09b09d06d06a0080a20a109c04604704200b09e06005c00c0af0ff0fb12715c0a909218c0d10fd00001c03e08707f07003d03701009f0b60b711e1af,
0x8307e03d09c12e08b1700a80aa0880b413d0a30a416e12e00001c09e09b08307c03b03e0170080a101a0a208a09d09c01404604804201009f0af0b113416b0a80a90a415a09212e1530b40b51b012e00001c03e08707007f07b01901301000409f00a00900606b06900208c07a09e09c09b0b60b711e1161e51ab12b0d40b909312e12e00008001d07806908c08707f07003704d08307c03b04604804201001401a09b06d06a0080a209c01c03e06f06b01203d0380110a109d07a08a09f09e0bb0be1721081a30b60b711e08b1840af0b10ab0ac1e00b51b00a80f512f13315c0a30a40d70921730931870970d700001601407706f08a0a209d09b06205f01a09f04601c03e07f07b01906106001503d0380110a109c08307d03c04704200b09e04d1060a80aa1830b10880b411b12713d1bf0b00a30a40c20dc15d1631a318c0ac1a300002902500c01b01900e05305200f05405102a02701309c05704e02408c0ee0f70fa1631620bc16300003707c03b04d06b039076074059046049016,
0x30a80aa0fc0af0b112712f0a30a41730960920d30cf1910fe18f0ce09309409709909809400004804201004606201609e06605b03703b0a209f09d09b08608404c06705a03e04d0850540490430170a109c06806005305905704006505c02e08207d03208107e02a08a02b02901b08b0b20b31db0891d30e90b51911b313e1241211230a40a51e415e0fc1030f11e11e31190fc00001c08707007f07b01903d03709e08307c01403e04d01300404804201008a00a00900604608608406704904401809c06605f03b06b06900208c07706f06106d0a209f09d09b0d712c12e0b20b31db14f0b60b711e1161af0a81341500af0a40a51cc1d30f30b51241601c20b90e113f14f00009e04904201604604d08608406706605b03709f01401a0a208a09d09c01c03e08307e03d09b1831d50aa0b50b81241b314f0af1530a30a415114f00007e09c04804201009e01c04606704c06205f01a09d08207c0310a209b06506103313618e0a30a90e617c14f0c414f00001401a0a209f09d09b01c03e,
0xa109b06205b01609f08607905c18d0ab0ac18e1b10b00b81541e00a40a512414a1b20d31e000001c08707007b01908007f02301401301000409f04201608a00a00900604608608406706605f03b07706f06103e04d06d0a209e09c09b04904401809d06b06900208c0af0b11830aa0ab0e30da0e216b0b40b51ab0931d51120a90e90b31a01310ff0a40a51331750b91ab00001a04601c03e03d0380110a109b07905c09d08307c03b0a209c04208a09e04d08608406706605b03709f1271530a90a30a41470d314e15616b0b31850b81241b316b00008001d08707806908c07f07b01907106c02009b0bb0be0c214e14e00003d03704804201009f04d1af1b00b809300001c09e03d0370140480420460a209d09c08307c03b08a03e04d07f0190490430170a109b01301000409f07b0790050b60b70941821af0af0ab0ac1db1b00b51541e00a40a511614a1ab0cf09400001408a09f01a0a209c09b01c03e03d0380110a109d08605c07b07900506205b06506103303402d01609e02f02e,
0x4801008a01c04904201609f04d08608406706605b03709e0b40b51821d30aa0b31071b10ac0e919210400001c01404804201008608404606603706205b01609f03b0a209e09c09b06704c03e04d0490430170a109d06502e06005c00c03202d00b08a14f0941ab1e00a80aa1830b213f0b40b51b11d30ac0e90b01921b21311040a40a517409610e1100ef1cf1b200009e0a209d09b04601c03e0380110a108307e09c07f07b01908607905c06205f01a09f04d03d01003c03700b08a06106001512713d0b00a30a415d16e0920c20d31631bf16b0b81d21d011813f00004700b04804201008a0610600151d11d311816b00001401608a04804208707007b01908007f02304608608406701301000409e06605b03703b00a00900607706f06103e04d04904401809c06d0a209f09d09b06b06900208c1820b41e00b20b31db1831d518e0e30da0e20b80a90e918a16b1b313e0f311b0a40a516013f0b91e000003d03704801009e0420460a209d09c08307c03b08a03e04d084067049043017,
0x1181241d01401630c20d400003d03704804201608707007f07b01904608608406701301000409f09e06605f03b00a00900603e04d07706f06104904401809b06d0a208a09d09c06b06900208c1820cf18d0ab0ac18318e1b11010f80b01070b818a1271541df0d40a40a511b14d1550b91df00004804201009e04608307c03b0a209f09d09b08406703e04d06205b01608a0490430170a109c08607905c0b20b31db1d518e0b80a91c313e1240a40a51d615e0f20cf00004901604804207f01904d04601301000409e03b0a209f09b07b07900503e0170a108a09d09c10418b0cf0b20b31db1831d518e0da0b80a918a13e0ed0a415209615200003d03704804201609f07f01904601301000409e03b0a208a09d09c07b07900503e04d0490430170a109b18d0ab0ac18318e1b10f80b00b818a1540cf0a40a514a0cf00001401608a01a0a209f09d09b07f01901c03e03d0380110a109c08605c07b07900505e05b00409e0a80aa18313d0b20f80a30a415d0f20920d30cf18b18b000014046,
0xb70931b00ab1db1901541070a40a51911d714a0d20d11241211231ac1cb1190e51c80e500001401c04804204603b0a209d09b03e04d0490430170a109c05c07900506205b01609e01301000408a08608406706106001507f07b01b01900e08307d03c09f1330b60b708b1820b20b31db0a80aa1901d30b513e0a40a515e0f20ed1911cc0e90dc1161151c518200004801401c04608606708407b04504201609f01301000408a08707f07000a00900606605b03703b07706f06103e04d06d0a209e09c09b04904401809d06b06900208c1521640b40b51821d30a80aa0b00b31070f91831b11cc1010ac1121921310e10a40a51331750b913300001401a09d08a09e01c03e02307003d0380110a108607905c04904201609f04d08307c03b0a209b08001d08707806908c07f07b01907106c02009c1df0a80aa12713d1830a30a40b21001010f815d0f20d41b10ac1500bb0be0c216416400004d03d01006605b06106001508608406703c03700b08a07c0a209f09d09b07f07b0190b81d21d7,
0x6005c00c1840ab0ac1901b01070a81d719112f0dc0a30a41ae17310e1b000001c08404804201006603706205b01608a04606704c03b09e09b03e04d01a0080a209c0490430170a109d08607906502e06005c00c08207d03209f1831d50aa0ab0b31071b01921d60a90e61310a40a515a17409211110e1100d11c413100001404601c03e01108307e03d09b08707806908c04209f09e04d03b0380080a108607905c06205b01606503307706f06106806705a03403101a06d0a209d09c02f02e00307607405905505001808a1270a80a90e51831530ab0a30a40931471510be1ac0b31850b81710960f21d611a11b1231dd1550eb1050971d811a00003b0380080a20a109c08607906201608a06605b03709e03306101506502e06005c00c03202d00b09f15b0f21d619211a1180d20d11ac1ac00001c04801004203b0a209d09c03e04d06201609e06605b03708a0490430170a109b02e06005c00c08608406504c06806705a03202d00b08508205802b02901b05905704008107e02a09f0b6,
0xaf0b11ad1af0920b60b71841b00ab0ac0b51901541070a40a519114a0d31af00003e07f02303709f04d04904201608a08004a08406706606308607905c03f03801e09e1830ab0e21840b81d51021071a90d309219409200009e04904201608707007b01908007f02304604d01a08a09c01c03e03d0380110a109b08307c03b0a209d07905c08608406706605b03709f0b31db1af1831d50aa0e30da0e20b50b81530a30a414e1471800d31241b31af00003701009f01401a0a209c09b01c03e08406703d0380110a109d06205b01609e08607905c0b60b71af0a80aa12f0890a30a40e91731910960f21af00001404d04201004601a0a209c09b01c03e03d0380110a109d08607b07900506201609e06101503c03700b09f06005c00c01b01900e05e05b00408a11a0b40b51310b71b00b31db1851af0a90aa12f0a30a41730960f20ed1910dc1ad10e1151ce1ad00004d04904801008608406701406603708a06205b01601a0a209e09c09b06101501c03e04704200b09f03d0380110a109d,
0x6505c02e03c03700b08a03403101a09f02902500c04104003604b04802a09e12f0b41271380af0b00960f21d710e1101d01be0ee0e41a512f00009f09e09b03d0380110a109d01407905c05b03708a06605f03b0a209c0860840671281730af0960f21d716a14a0c712f00001409f09d07905c04605b03708a06d06a08707806904d01700806201a09e01c03e07706f0610480430110a109b06605f03b0a209c0860840670b60b708b0af0b112d1270f20b51d712f1460cd1420ab0ac14419d0a30a414a0e114816a0c714200006605f03b09e07706f06103801108307e03d09f08607905c1a00e11b51c911114200008707807606904e08c06201a0a201c03e07706f06105404f0110a108a09c06605f03b09e06806705a04d04809f09d09b0be0bd14a12f1680aa0ab0c51491291a00e80a514212f00001c03e08307e03d0380110a109d08607905c0a30a418117311114a00001401c03709f04604203b0a208a09d09c08406703e04d06205b01609e0490430170a109b08607905c1b2182,
0x408a06205f01a07b07900507706f06107c09f09d06d06a0080a20a109b08707806908c0b01d30b416b1ce1bf10c0e11401460be12f00008607905c07c0a209f09d09b07f07b01911116b1401630c216b00003d01006605b01406106001509c09e0080a109f09b03c03700b08a08607905c07f07b01908307c03b0a209d1d21d70b41181271381d01631110c218011800004604d0080a20a109d09b08607906205b06005c03c03700b03101a09f03402d01608a02902500c06506103303904104003602f02e00306405d02609e12f1c40b50b81380960f21d610e1101d01be1d40ee0e00d80e40eb1971c400004301704904608406705f01a09e06205b01608a03306101508607906000c06505c02e08207d03209f1b61890b010719d1d60e00dc11110e1101c41c40000480110a104d04301704904609e06605f03b0a209c06205b01608a01408406708607905c07e09f09d09b14812f0b81b61890b010712716a1d60b40c711114312f00009c0080a20a109d09b01404608607906605b060,
0x1a01701c03e06d06a08707806b06900208c04604d0080a20a109f09d09b06605b03708a08607905c0ab0ac1440a30a40d60cd1460be0b908d1141890b50b81241381d70960f218900004301704904401804608407b0450060050030a208a09c09f09e09b09d1b61891b80960b00f910909712709a18900004604d08608406708307c03b0a209d0b50b812418012400001c08707007f07b01903d0380110a109c08607905c04d04301704904401809f00600507406b03907306c03008a02f02e0030b11010f815d0f21180b81b61b810910a1140971dc0eb11400001c08707003d0380110a108605c04d04904301701409c09e04605e05b00407900e00c00507c0a209f09d09b04704200b08a07f07b0191c40b11010f815d0f21180b81b60d61280b41270b016b1ce10c10b1401d10c21630d60000a209c09b09d01401301000408a04904401809f06b06900203a03900603301202f02e00307306c03009e12f1270b41cc1131b80980c80d50d60eb19b0d600004604804201001405e05b,
0x1381d71111c30ca0cd0da19a1c30000430170a10140a209f09e09b04606603705e05b00408a04904401809d02e00306b06900208c03a00604103902f07306c03009c1741690b41270b01881d71ce1130981750eb0b90bf0c016609800008607906505c02e07706f06103403101a07509c04103902f08c04904401807c0a209d09b00600500308707806907f07b01906c08a09f09e11111011b17b1580c00be1751401090cd0da18818800003d03701300404804201008a03a00604604904401809d02e00306b06900208c04103902f07306d0310a209c1d21cc1d31130b00981750eb0b90c01691690000420490430170a104608606708407b0450a209c09f09e09b09d06205b06505c03402d01608a02f02e0030551d51740b01070f90961271d61101d40eb09709809910700004604d09c09e0080a20a109f09d09b08607906205b06805a06706504c06005c00c03402d01603c03700b02f02e00305305200f05505001808a0b50b81271380960f21d612312110e1d41d00eb0fa0971d8055,
0x7d03c08508a09d09c05305200f1440aa0ab1450a51a61c31a70cd1460be0bd16111110e1231e21590fa16100006201a0a209d06605f03b09f17c1c216116100003e05b01608a06201a0a209d06605f03b09f08607906000c05c02e04809c09b06504c06806705a08207d03208505402b02901b05905704008107e02a09e0b217b1211d617c1c20f20ef0f116116c1350e60e81a21a80dd1031a61a600006503307706f06106001506d06a0080a20a109b07306e03209c00206904e07605907406b03908507a05009e0c40c50c314616c0c80cc1050f619816c00008707806908608406706d06a0080a20480430110a109b07706f0610cd0e91461480c516100002d01608a03403101a0a209d00302e02503902f04104003604b04402609c1d417b0eb0f00c00c616117b00003e01a01701c02307003d03801104604d0080a20a109d09b06605b03708a08607905c08307c03b09f08001d08707806907f07b01907106c02009e1421891450a40a51440aa1070b11001010f81930f20980b50b8,
0x4d07b07904904401809e01301000408a0060050030a30a41281451810aa0ac10c1961cc0ea01500001c03804d06605f01a08307c03b08404a03e06205b08607906000c06505c03402d01608a02f02e00308008707806d06a0080a206b00207606904e0a101f09f09d09b08505402c02401d08c05905704008107e02a09c1610a30a41450ab0ac11017f1bf1351801201890b21d60f20ef0f11d410a0150ca0cd1460b90bd08d13916f0ba10316d10300007e09c09b06503306106001508207d03209e1360e00dc1a201500008307e03d09c18916e18900008707806908c08608406706d06a0080a20a104809e09c09b07706f0610be0c71461350e113500008607906505c06806705a03403101a08c04103906d06a0080a20a109b08707807606904e08507a05009f00600502f02e00303002d00408a1111101231241be0be0d81460cd0cc1bb1090970ea0eb1cd11000001a01701c03e03b03804d07e03d09e06d06a0080a20a109b08707807606904e08c08607906005c00c06806705a083,
0x1b90c91c000006d06a0080a20a109b06b06900208c0c808d1460b90c800001a01701c03e08307e03d09f03b0380080a109b07b07900508408004a08707f07004d01301000408a00a00904904401809c06b06900203a00604103902f07106c02007303102c02401d08c03602e02507206d0280a209d1440aa0ab1c914510c12011e0a51cc0f31600b90bf0c017a17e0ba10f17d17a00008001d06d06a08707800207606908c01a01701c03e07f0190380080a20a109b04d04904401809c02f02e07406b03901000408a00600307b07900e00508507a05009d06805a06605f03b09f08608406702902500c05305200f04b04802a05405101309e05704e0240ca0cd1460be0b90bd08d0151440aa0ab0da1450a51600ea0eb0f61cc10910c10b1771231c20e91a40ee0fa1a51990cb1a500007506e04709e03202d00b08a02b02901b06806005303602e02502609f09d05604f01e0a109b02c02401d08c1a41cf0dd0de10f13a14b0ba1a400003e09c09f03b0380080a20a109b08307e03d09d01c,
0x1300b00b31421d71340ef0c21d011510d1171781790bc13400001001401c04904401802f03403101a04104006506103304b04802a03602e02b01b03002d00404704200b08a00600307b07900502902500c07d07a00d09f0280a209e09c06806005305704e02408c05404f0110a109b1d30af0b11960ea0eb19c0e409a0e01c710f1191cd1d110910c0ee1b71300de0bc14913000006205f01a09e06005c04704200b08a01b01900e02902500c06405d02609f19d0ef1d111510d09a1ba09a00001404604804203e04904401808001d08707802f02e06d06a00801301000407606907706f06100600307b07900e00508507a05006805a06605f03b0a209d08608406708207c03109f03202d00b08a03503302204104003602902500c05604f01e0a104b09e09c09b05704e02408c1270af0b008b1281d30b21a50151960bb0be0ea0eb1461cc0cc0e110910c10b1bb12317f0c71c01c11cf0df0e40ee14b1370bc12300003602e02504c04a03508107c02806305d01f09f02c02401d10f11f1c0,
0xb010310300000600502f02e00303002d00408a10910a0970ea0eb1cd1cd00001c03e03804606d06a00807806b00207606908307e03d07b07900508002308707f07007106c02001b01900e0a202101f00d07506e04705404f0110a102c01d08c02902500c05704e02402a09f09d09b0b60b71730961230b51321340ca0cd1460be0b90bd18110c11d11e1bd08e0c108f09014c1c61490ba10d0cb14110d00008707807f07b01906d06a00807606904801009f09d04704200b08a01408608406702902506005c00e00c00506405e02705f0a209e09c05704e02408c07706f06105404f0110a109b10e14a0be0c21460cc16a1d312a1d10af0c70ee0ef0ec1651320bc0e114913200004604d03d01003c03700b08a01c06005c00c06201a09e06605f03b0a209c07706f0610860840670480430110a109b0b00b31d21d00b10ef19d16a0e10c714816a00004604d06605b07c0a209e09c09b06005c07f07b03c03700b08a01b01900e02902500c05305200f02a02705405101309d05704e02408c,
0x6303f07606908c02c02b02305404f0110a109b06405d02609f05704e02407d0ca0cd0e913c1461ca0bd11c1491ba0cb07d00008307e03d07b00508007f02304c06806705a04704200b08a05305200f05405101309f01b01900e08607906505c02e08207c03109e1c910c11d0c90e60e80ec1d11171bc0d907d0f20f119f07d00006603705e05b00408a07b07900503a03900607d07a00d09e1d71ce0ed0f419507d00006005c00e00c00505e05b00408a0ef0ec1ce0ec00006606303f02c02401d05d02609f02b01b04704200b08a02902506005c00c06405f02809e1ca0c91ba1191d10ee0ef19e0c900008707808608406706d06a0080a20a106b06900208c07706f06105d09f09d09b0cd0e91460b90c513c13c0000080a209b01404603d03801109f0490430170a109d03e1380b40b51b51740b713800001c03b0380a20a109b03e04d04904301a01700809f0460a30a41450ab0ac10d1031b61b40b50a300004904401804d0a208a09c09f09e09b09d0140460961cd1b80b50b81270af,
0x1a508a00009c09f01404604801001c04401809d04904201608a06b00208c03e06d06a0080a20a109b08307e03d09e0870780690b41270af0b01d30b61751d50b90b21461c31a70cd07e00001404401809d06b00208c06d06a0080a20a109b08707806904801004904201608a01c0b40ef1750b91460cd07c1d31d50b10b400004604d08307c03b09e0b00b31c31a107c00003e04604d03d01008307c01c08707806d06a0080a106b06900208c09f09b02f02e00308608406703403101a0a209c06605f03b09e04104003606005c00c04b04402609d03c03700b08a02b02901b0b70ee0b00b31421d21a10b10cd1460b912613b0eb0e91671a00c60ef1761d01190ef00004801009d01401c07908307e03d09f04704200b08a08707808608406702902506005c00c06d06a00806402809e06205f01a0a209c07606908c05704e02407706f06105404f0110a109b1d312a0af0b107d11110e1c91d10cd0e90ee0ef14619e1680bd0cb0c51490ee00008001d08707808608406706d06a0080a2066,
0x80ae0ad0a20a109e09c09b00100712d0a200000708a0a700700000108a0a600100008a09108a00000708a0ae0ae00000108a0ad0ad00000100701a01703b0380080a104d0a208a09c09f09e09b09d01404601c03e0951af0a60a70c80a31440aa0ab1450a51380961cd07e0b50b81270af0b01610b608b0b217a]

theorem tm_18d3 : ∀ v, v < 24 → (Tm 0x18d3).testBit v = true → v < 5 ∨ (7 ≤ v ∧ (0x18d3 : Nat).testBit (v - 7) = true) := by decide
theorem rm_18d3 : ∀ v, v < 24 → (Rm 0x18d3).testBit v = true → 5 ≤ v ∧ ¬ (7 ≤ v ∧ (0x18d3 : Nat).testBit (v - 7) = true) := by decide
def desc_18d3 : descOK 0x18d3 d_0x18d3_d3 d_0x18d3_d4r d_0x18d3_d4k d_0x18d3_d5 = true := by decide +kernel
def cert_18d3 : checkRef 12 12 4095 255 152 109 (fullMask d_0x18d3_fmask d_0x18d3_d3 d_0x18d3_d4r d_0x18d3_d4k d_0x18d3_d5) (inputs4 d_0x18d3_d3 d_0x18d3_d4r d_0x18d3_d4k d_0x18d3_d5) d_0x18d3_chunks = true := by
  decide +kernel

/-- The labelled gluing problem of the Paley-17 slice has no solution (statement `H2` of the
reduction drafts by r45-a3). -/
theorem hg_main : ∀ G : SimpleGraph (Fin 24), G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
    (∀ v : Fin 24, G.Adj 0 v ↔ 1 ≤ v.val ∧ v.val ≤ 6) →
    (∀ i j : Fin 17, i < j →
      (G.Adj (Fin.natAdd 7 i) (Fin.natAdd 7 j) ↔
        (0xd18bd18ba3168c74634668da3d1d1a6b77 : Nat).testBit (j.val*(j.val-1)/2+i.val) = true)) →
    ∀ M : Finset (Fin 24), (∀ v ∈ M, 7 ≤ v.val) → M.card = 7 →
    (∀ S : Finset (Fin 24), (∀ v ∈ S, v.val < 5 ∨ v ∈ M) → ¬ G.IsNClique 3 S) →
    (∀ S : Finset (Fin 24), (∀ v ∈ S, 5 ≤ v.val ∧ v ∉ M) → ¬ Gᶜ.IsNClique 4 S) →
    False := by
  intro G hK hI h0 hblk M hM hc tri ind
  have H : Hyp G M := ⟨hK, hI, h0, hb_of G hblk, hM, hc, tri, ind⟩
  obtain ⟨j, hj, G1, M1, H1, hrep1⟩ := orbit_step H
  obtain ⟨G2, M2, H2, hm2, s1, s2, s3, s4⟩ := sort_step H1
  have hrep : ∀ v : Fin 24, v ∈ M2 ↔ 7 ≤ v.val ∧ (reps6.getD j 0).testBit (v.val - 7) = true :=
    fun v => (hm2 v).trans (hrep1 v)
  interval_cases j
  · exact finish 0x4db tm_4db rm_4db H2 hrep ⟨s1, s2, s3, s4⟩ _ _ _ _ desc_4db cert_4db
  · exact finish 0xc5b tm_c5b rm_c5b H2 hrep ⟨s1, s2, s3, s4⟩ _ _ _ _ desc_c5b cert_c5b
  · exact finish 0xcb3 tm_cb3 rm_cb3 H2 hrep ⟨s1, s2, s3, s4⟩ _ _ _ _ desc_cb3 cert_cb3
  · exact finish 0x126d tm_126d rm_126d H2 hrep ⟨s1, s2, s3, s4⟩ _ _ _ _ desc_126d cert_126d
  · exact finish 0x12cd tm_12cd rm_12cd H2 hrep ⟨s1, s2, s3, s4⟩ _ _ _ _ desc_12cd cert_12cd
  · exact finish 0x18d3 tm_18d3 rm_18d3 H2 hrep ⟨s1, s2, s3, s4⟩ _ _ _ _ desc_18d3 cert_18d3

end P17Glue

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H3_R1_H2_R1_H3_R1.H2 :=
  P17Glue.hg_main
