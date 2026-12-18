import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Resolution checker: Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H3.R1.H4.R1.H2.R1.H1.R1.H1.lean (via LTS Wiki)
-- Clause families, unit clauses and the checker wrapper: adapted by r45-a1 (Pampasgras fleet); the gluing part by r45-a4.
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

/-- `L = {0,1,2,3} ∪ M` and `R = {4,5,6} ∪ (block \ M)` as vertex masks (`m` = mask of `M` in the block). -/
def Tm (m : Nat) : Nat := 15 ||| (m <<< 7)
def Rm (m : Nat) : Nat := 112 ||| ((m ^^^ (2 ^ 17 - 1)) <<< 7)

/-- Lex clause for the pair `(u, w)`, depth `t`, agreement pattern `n` on the block columns `7..6+t`. -/
def lexP (u w n : Nat) : Nat → Nat
  | 0 => 0
  | s + 1 => if n.testBit s then lexP u w n s else lexP u w n s ||| bit (ev u (7 + s)) ||| bit (ev w (7 + s))
def lexN (u w n : Nat) : Nat → Nat
  | 0 => 0
  | s + 1 => if n.testBit s then lexN u w n s ||| bit (ev u (7 + s)) ||| bit (ev w (7 + s)) else lexN u w n s
def lexCl (u w t n : Nat) : Nat × Nat :=
  (lexP u w n t ||| bit (ev u (7 + t)), lexN u w n t ||| bit (ev w (7 + t)))

/-- Rows of `1, 2, 3` and of `4, 5, 6` in lexicographic order on the block columns `7..14`. -/
def symCl : List (Nat × Nat) :=
  [(1, 2), (2, 3), (4, 5), (5, 6)].flatMap (fun p =>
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


/-! Minimum internal degree three (clause family by r45-b2, Lean by r45-b4). -/

/-- Variable of the pair `{v, w}`. -/
def pe (v w : Nat) : Nat := if v < w then ev v w else ev w v

/-- The positive clause: `v` is adjacent to some vertex of `ws`. -/
def dgP (v : Nat) : List Nat → Nat
  | [] => 0
  | w :: ws => Nat.lor (bit (pe v w)) (dgP v ws)

theorem testBit_dgP (v : Nat) (ws : List Nat) (k : Nat) :
    (dgP v ws).testBit k = true ↔ ∃ w ∈ ws, pe v w = k := by
  induction ws with
  | nil => simp [dgP]
  | cons w ws ih => simp [dgP, Nat.testBit_or, testBit_bit, ih]

/-- DEG descriptor `D = v * 2 ^ 24 + s`: the vertex `v` and the vertex mask `s` of seven other vertices. -/
def dgcl (D : Nat) : Nat × Nat := (dgP (D / 2 ^ 24) (vlist (D % 2 ^ 24)), 0)

def dgOK (allowed : Nat) (D : Nat) : Bool :=
  decide (D / 2 ^ 24 < 24) && allowed.testBit (D / 2 ^ 24) && ((vlist (D % 2 ^ 24)).length == 7) &&
    (vlist (D % 2 ^ 24)).all (fun w => allowed.testBit w && !(w == D / 2 ^ 24))

theorem dg_sound (G : SimpleGraph (Fin 24)) (allowed : Nat)
    (hdeg : ∀ v : Fin 24, allowed.testBit v.val = true → ∀ S : Finset (Fin 24),
      (∀ w ∈ S, allowed.testBit w.val = true) → v ∉ S → S.card = 7 → ∃ w ∈ S, G.Adj v w)
    (D : Nat) (hD : dgOK allowed D = true) : validCl (asg G) (dgcl D) := by
  simp only [dgOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', beq_eq_false_iff_ne] at hD
  obtain ⟨⟨⟨hv24, hva⟩, hlen⟩, hall⟩ := hD
  obtain ⟨hpw, hmem⟩ := vlist_spec (D % 2 ^ 24)
  have hlt : ∀ x ∈ vlist (D % 2 ^ 24), x < 24 := fun x hx => (hmem x hx).1
  obtain ⟨S, hScard, hSmem⟩ := list_to_finset_fin hpw hlt
  let vf : Fin 24 := ⟨D / 2 ^ 24, hv24⟩
  have hSall : ∀ w ∈ S, allowed.testBit w.val = true := fun w hw => (hall w.val ((hSmem w).mp hw)).1
  have hvS : vf ∉ S := fun h => (hall vf.val ((hSmem vf).mp h)).2 rfl
  obtain ⟨w, hwS, hadj⟩ := hdeg vf hva S hSall hvS (by rw [hScard, hlen])
  have hwl : w.val ∈ vlist (D % 2 ^ 24) := (hSmem w).mp hwS
  have hne : vf ≠ w := fun h => hvS (h ▸ hwS)
  refine ⟨by simp [dgcl], ⟨pe (D / 2 ^ 24) w.val, Or.inl ⟨?_, ?_⟩⟩⟩
  · show (dgP (D / 2 ^ 24) (vlist (D % 2 ^ 24))).testBit (pe (D / 2 ^ 24) w.val) = true
    exact (testBit_dgP _ _ _).mpr ⟨w.val, hwl, rfl⟩
  · rcases lt_or_gt_of_ne hne with h | h
    · have h' : D / 2 ^ 24 < w.val := h
      simp only [pe, h', if_true]
      exact (asg_ev G h).mpr hadj
    · have h' : ¬ D / 2 ^ 24 < w.val := by
        have : w.val < D / 2 ^ 24 := h
        omega
      simp only [pe, h', if_false]
      exact (asg_ev G h).mpr hadj.symm

/-! Symmetry clauses. -/

/-- Row `u` is lexicographically at least row `w` on the block columns `7..14`. -/
def LexOK (G : SimpleGraph (Fin 24)) (u w : Fin 24) : Prop :=
  ∀ t : Nat, (ht : t < 8) →
    (∀ s : Nat, (hs : s < t) → (G.Adj u ⟨7 + s, by omega⟩ ↔ G.Adj w ⟨7 + s, by omega⟩)) →
    G.Adj w ⟨7 + t, by omega⟩ → G.Adj u ⟨7 + t, by omega⟩

def symPairs : List (Nat × Nat) := [(1, 2), (2, 3), (4, 5), (5, 6)]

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
    (hs : LexOK G 1 2 ∧ LexOK G 2 3 ∧ LexOK G 4 5 ∧ LexOK G 5 6) :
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
  · exact lexCl_valid G 4 5 (by omega) (by omega) hs.2.2.1 t n ht hpt
  · exact lexCl_valid G 5 6 (by omega) (by omega) hs.2.2.2 t n ht hpt


/-! The core: a fixed position `m` of `M`, sorted rows, a certificate. -/

def inputs4 (d3 d4r d4k d5 dg : List Nat) : List (Nat × Nat) :=
  blockUnits ++ pUnits4 ++ symCl ++ d3.map (dcl true) ++ d4r.map (dcl false) ++
    d4k.map (dcl true) ++ d5.map (dcl false) ++ dg.map dgcl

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
    (hs : LexOK G 1 2 ∧ LexOK G 2 3 ∧ LexOK G 4 5 ∧ LexOK G 5 6)
    (hd : descOK m d3 d4r d4k d5 dg = true) {steps fuel fm : Nat} {chunks : List Nat}
    (cert : checkRef 12 12 4095 255 steps fuel (fullMask fm d3 d4r d4k d5 dg) (inputs4 d3 d4r d4k d5 dg)
      chunks = true) : False := by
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
  · exact dg_sound G (Tm m) hdeg V (hdg V hV)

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
  hc : M.card = 6
  tri : ∀ S : Finset (Fin 24), (∀ v ∈ S, v.val < 4 ∨ v ∈ M) → ¬ G.IsNClique 3 S
  ind : ∀ S : Finset (Fin 24), (∀ v ∈ S, 4 ≤ v.val ∧ v ∉ M) → ¬ Gᶜ.IsNClique 4 S
  deg : ∀ v : Fin 24, (v.val < 4 ∨ v ∈ M) → ∀ S : Finset (Fin 24), (∀ w ∈ S, w.val < 4 ∨ w ∈ M) →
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
    (p4 : ∀ v : Fin 24, (π v).val < 4 ↔ v.val < 4)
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
  have memL : ∀ v, (v.val < 4 ∨ v ∈ M.map π.symm.toEmbedding) → ((π v).val < 4 ∨ π v ∈ M) := by
    intro v h
    rcases h with h | h
    · exact Or.inl ((p4 v).mpr h)
    · exact Or.inr ((memM v).mp h)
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
    exact memL v (hS v hv)
  · intro S hS hcl
    apply H.ind (S.map iso.toEmbedding.toEmbedding) _
      (mapClique (SimpleGraph.Embedding.complEquiv iso.toEmbedding) hcl)
    intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hx
    change 4 ≤ (π v).val ∧ π v ∉ M
    obtain ⟨h3, hnM⟩ := hS v hv
    refine ⟨?_, fun h => hnM ((memM v).mpr h)⟩
    have := p4 v
    omega
  · intro v hv S hS hvS hcard
    obtain ⟨w, hw, hadj⟩ := H.deg (π v) (memL v hv) (S.map π.toEmbedding)
      (by
        intro x hx
        obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
        exact memL u (hS u hu))
      (by
        intro hx
        obtain ⟨u, hu, hu'⟩ := Finset.mem_map.mp hx
        have huv : u = v := π.injective hu'
        exact hvS (huv ▸ hu))
      (by rw [Finset.card_map]; exact hcard)
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hw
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


/-- A permutation that fixes `0`, the block and the classes `{1..3}`, `{4..6}`, `{0..3}`. -/
structure SwapOK (π : Equiv.Perm (Fin 24)) : Prop where
  p0 : π 0 = 0
  p16 : ∀ v : Fin 24, (1 ≤ (π v).val ∧ (π v).val ≤ 6) ↔ (1 ≤ v.val ∧ v.val ≤ 6)
  p4 : ∀ v : Fin 24, (π v).val < 4 ↔ v.val < 4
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
  refine ⟨transport H π hπ.p0 hπ.p16 hπ.p4 hπ.p7 ?_, ?_⟩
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
theorem swapOK45 : SwapOK (Equiv.swap (4 : Fin 24) 5) := ⟨by decide, by decide, by decide, by decide, by decide⟩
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
      LexOK G' 1 2 ∧ LexOK G' 2 3 ∧ LexOK G' 4 5 ∧ LexOK G' 5 6 := by
  obtain ⟨G1, M1, H1, m1, a1, b1, c1⟩ := comparator H 1 2 (by decide) swapOK12
  obtain ⟨G2, M2, H2, m2, a2, b2, c2⟩ := comparator H1 2 3 (by decide) swapOK23
  obtain ⟨G3, M3, H3, m3, a3, b3, c3⟩ := comparator H2 1 2 (by decide) swapOK12
  obtain ⟨G4, M4, H4, m4, a4, b4, c4⟩ := comparator H3 4 5 (by decide) swapOK45
  obtain ⟨G5, M5, H5, m5, a5, b5, c5⟩ := comparator H4 5 6 (by decide) swapOK56
  obtain ⟨G6, M6, H6, m6, a6, b6, c6⟩ := comparator H5 4 5 (by decide) swapOK45
  have c1_3 := c1 3 (by decide) (by decide)
  have c1_4 := c1 4 (by decide) (by decide)
  have c1_5 := c1 5 (by decide) (by decide)
  have c1_6 := c1 6 (by decide) (by decide)
  have c2_1 := c2 1 (by decide) (by decide)
  have c2_4 := c2 4 (by decide) (by decide)
  have c2_5 := c2 5 (by decide) (by decide)
  have c2_6 := c2 6 (by decide) (by decide)
  have c3_3 := c3 3 (by decide) (by decide)
  have c3_4 := c3 4 (by decide) (by decide)
  have c3_5 := c3 5 (by decide) (by decide)
  have c3_6 := c3 6 (by decide) (by decide)
  have c4_1 := c4 1 (by decide) (by decide)
  have c4_2 := c4 2 (by decide) (by decide)
  have c4_3 := c4 3 (by decide) (by decide)
  have c4_6 := c4 6 (by decide) (by decide)
  have c5_1 := c5 1 (by decide) (by decide)
  have c5_2 := c5 2 (by decide) (by decide)
  have c5_3 := c5 3 (by decide) (by decide)
  have c5_4 := c5 4 (by decide) (by decide)
  have c6_1 := c6 1 (by decide) (by decide)
  have c6_2 := c6 2 (by decide) (by decide)
  have c6_3 := c6 3 (by decide) (by decide)
  have c6_6 := c6 6 (by decide) (by decide)
  refine ⟨G6, M6, H6, fun v => by rw [m6, m5, m4, m3, m2, m1], ?_, ?_, ?_, ?_⟩
  · exact lex_of_key G6 1 2 (by omega)
  · exact lex_of_key G6 2 3 (by omega)
  · exact lex_of_key G6 4 5 (by omega)
  · exact lex_of_key G6 5 6 (by omega)

end P17Glue

namespace P17Glue

/-- The 68 triangles of the Paley graph on `ZMod 17`. -/
def p17tris : List (Nat × Nat × Nat) := [(0,1,2),(0,1,9),(0,1,16),(0,2,4),(0,2,15),(0,4,8),(0,4,13),(0,8,9),(0,8,16),(0,9,13),(0,13,15),(0,15,16),(1,2,3),(1,2,10),(1,3,5),(1,3,16),(1,5,9),(1,5,14),(1,9,10),(1,10,14),(1,14,16),(2,3,4),(2,3,11),(2,4,6),(2,6,10),(2,6,15),(2,10,11),(2,11,15),(3,4,5),(3,4,12),(3,5,7),(3,7,11),(3,7,16),(3,11,12),(3,12,16),(4,5,6),(4,5,13),(4,6,8),(4,8,12),(4,12,13),(5,6,7),(5,6,14),(5,7,9),(5,9,13),(5,13,14),(6,7,8),(6,7,15),(6,8,10),(6,10,14),(6,14,15),(7,8,9),(7,8,16),(7,9,11),(7,11,15),(7,15,16),(8,9,10),(8,10,12),(8,12,16),(9,10,11),(9,11,13),(10,11,12),(10,12,14),(11,12,13),(11,13,15),(12,13,14),(12,14,16),(13,14,15),(14,15,16)]


/-- The orbit representatives of this part (triangle-free 6-subsets of the block, split value a). -/
def repsK : List Nat := [0x85b,0x49b,0x409b,0x4cb,0x10cb,0x20cb,0x40cb,0x214b,0x814b,0x144b,0x844b,0x284b,0x904b,0x4893]

/-- Orbit table in 5 chunks by `mask % 5`; `(mask, k, j)`: the mask is the image of representative `j` under `x ↦ aff k x`. -/
def orbT0 : List (Nat × Nat × Nat) := [(5825,6,0),(11650,7,0),(23300,8,0),(46600,9,0),(93200,10,0),(90245,13,0),(66605,16,0),(11425,22,0),(22850,23,0),(45700,24,0),(91400,25,0),(75845,28,0),(37425,39,0),(74850,40,0),(49545,51,0),(99090,52,0),(70225,101,0),(82985,107,0),(8525,110,0),(17050,111,0),(34100,112,0),(68200,113,0),(92225,119,0),(82445,122,0),(4205,125,0),(8410,126,0),(16820,127,0),(33640,128,0),(67280,129,0),(90185,13,1),(66125,16,1),(2665,20,1),(5330,21,1),(10660,22,1),(21320,23,1),(42640,24,1),(85280,25,1),(26885,28,1),(53770,29,1),(107540,30,1),(68145,39,1),(34185,83,1),(68370,84,1),(70705,101,1),(20555,105,1),(41110,106,1),(82220,107,1),(2405,110,1),(4810,111,1),(9620,112,1),(19240,113,1),(38480,114,1),(76960,115,1),(91265,119,1),(74765,122,1),(91145,13,2),(73805,16,2),(18985,20,2),(37970,21,2),(75940,22,2),(12675,47,2),(25350,48,2),(50700,49,2),(101400,50,2),(5765,53,2),(11530,54,2),(23060,55,2),(46120,56,2),(92240,57,2),(82565,60,2),(5165,63,2),(10330,64,2),(20660,65,2),(41320,66,2),(82640,67,2),(25985,7,3),(51970,8,3),(103940,9,3),(49305,14,3),(98610,15,3),(33385,20,3),(66770,21,3),(26945,28,3),(53890,29,3),(107780,30,3),(72225,39,3),(34915,45,3),(69830,46,3),(36105,54,3),(72210,55,3),(33955,61,3),(67910,62,3),(50465,73,3),(100930,74,3),(50705,89,3),(101410,90,3),(16715,105,3),(33430,106,3),(66860,107,3),(38465,114,3),(76930,115,3),(16595,126,3),(33190,127,3),(66380,128,3),(22595,11,4),(45190,12,4),(90380,13,4),(67685,16,4),(34345,20,4),(68690,21,4),(17585,44,4),(35170,45,4),(70340,46,4),(82505,60,4),(4685,63,4),(9370,64,4),(18740,65,4),(37480,66,4),(74960,67,4),(5705,68,4),(11410,69,4),(22820,70,4),(45640,71,4),(91280,72,4),(74885,75,4),(18065,89,4),(36130,90,4),(72260,91,4),(37155,97,4),(74310,98,4),(37985,114,4),(75970,115,4),(85025,119,4),(24845,122,4),(49690,123,4),(99380,124,4),(8395,0,5),(16790,1,5),(33580,2,5),(67160,3,5),(76865,10,5),(17705,25,5),(35410,26,5),(70820,27,5),(19505,44,5),(39010,45,5),(78020,46,5),(16805,51,5),(33610,52,5),(67220,53,5),(84545,60,5),(21005,63,5),(42010,64,5),(84020,65,5),(22565,70,5),(45130,71,5),(90260,72,5),(66725,75,5),(21185,82,5),(42370,83,5),(84740,84,5),(17945,89,5),(35890,90,5),(71780,91,5),(6435,97,5),(12870,98,5),(25740,99,5),(51480,100,5),(102960,101,5),(19025,108,5),(38050,109,5),(76100,110,5),(66665,125,5),(13505,132,5),(27010,133,5),(54020,134,5),(108040,135,5),(1625,3,6),(3250,4,6),(6500,5,6),(13000,6,6),(26000,7,6),(52000,8,6),(104000,9,6),(51225,14,6),(102450,15,6),(49705,20,6),(99410,21,6),(50225,44,6),(100450,45,6),(17825,51,6),(35650,52,6),(71300,53,6),(17105,82,6),(34210,83,6),(68420,84,6),(35875,90,6),(71750,91,6),(4515,97,6),(9030,98,6),(18060,99,6),(36120,100,6),(72240,101,6),(37955,114,6),(75910,115,6),(1235,126,6),(2470,127,6),(4940,128,6),(9880,129,6),(19760,130,6),(39520,131,6),(79040,132,6),(9355,18,7),(18710,19,7),(37420,20,7),(74840,21,7),(19745,44,7),(39490,45,7),(78980,46,7),(24965,51,7),(49930,52,7),(99860,53,7),(5315,61,7),(10630,62,7),(21260,63,7),(42520,64,7),(85040,65,7),(6245,70,7),(12490,71,7),(24980,72,7),(49960,73,7),(99920,74,7),(20675,82,7),(41350,83,7),(82700,84,7),(16985,89,7),(33970,90,7),(67940,91,7),(51465,100,7),(102930,101,7),(13385,114,7),(26770,115,7),(53540,116,7),(107080,117,7),(1325,2,8),(2650,3,8),(5300,4,8),(10600,5,8),(21200,6,8),(42400,7,8),(84800,8,8),(23045,11,8),(46090,12,8),(92180,13,8),(82085,16,8),(24715,18,8),(49430,19,8),(98860,20,8),(6195,55,8),(12390,56,8),(24780,57,8),(49560,58,8),(99120,59,8),(35145,100,8),(70290,101,8),(26755,115,8),(53510,116,8),(107020,117,8),(84485,119,8),(20525,122,8),(41050,123,8),(82100,124,8),(1445,127,8),(2890,128,8),(5780,129,8),(11560,130,8),(23120,131,8),(46240,132,8),(92480,133,8),(5195,0,9),(10390,1,9),(20780,2,9),(41560,3,9),(83120,4,9),(9605,7,9),(19210,8,9),(38420,9,9),(76840,10,9),(83105,44,9),(9485,47,9),(18970,48,9),(37940,49,9),(75880,50,9),(36915,80,9),(73830,81,9),(11305,85,9),(22610,86,9),(45220,87,9),(90440,88,9),(68165,91,9),(4275,109,9),(8550,110,9),(17100,111,9),(34200,112,9),(68400,113,9),(10345,125,9),(20690,126,9),(41380,127,9),(82760,128,9),(6725,131,9),(13450,132,9),(26900,133,9),(53800,134,9),(107600,135,9),(53385,14,10),(106770,15,10),(12365,17,10),(24730,18,10),(49460,19,10),(98920,20,10),(83465,31,10),(35865,54,10),(71730,55,10),(3235,61,10),(6470,62,10),(12940,63,10),(25880,64,10),(51760,65,10),(103520,66,10),(3155,69,10),(6310,70,10),(12620,71,10),(25240,72,10),(50480,73,10),(100960,74,10),(73925,104,10),(11395,115,10),(22790,116,10),(45580,117,10),(91160,118,10),(10315,0,11),(20630,1,11),(41260,2,11),(82520,3,11),(4805,6,11),(9610,7,11),(19220,8,11),(38440,9,11),(76880,10,11),(25865,25,11),(51730,26,11),(103460,27,11),(33945,32,11),(67890,33,11),(24905,47,11),(49810,48,11),(99620,49,11),(18755,86,11),(37510,87,11),(75020,88,11),(18515,108,11),(37030,109,11),(74060,110,11),(5225,125,11),(10450,126,11),(20900,127,11),(41800,128,11),(83600,129,11),(13445,132,11),(26890,133,11),(53780,134,11),(107560,135,11),(16685,2,12),(33370,3,12),(66740,4,12),(23105,11,12),(46210,12,12),(92420,13,12),(84005,16,12),(12485,17,12),(24970,18,12),(49940,19,12),(99880,20,12),(10435,28,12),(20870,29,12),(41740,30,12),(83480,31,12),(38025,37,12),(76050,38,12),(67145,60,12),(74945,67,12),(74825,16,13),(18725,17,13),(37450,18,13),(74900,19,13),(21065,29,13),(42130,30,13),(84260,31,13),(68705,40,13),(5285,53,13),(10570,54,13),(21140,55,13),(42280,56,13),(84560,57,13),(21125,60,13),(42250,61,13),(84500,62,13),(20645,65,13),(41290,66,13),(82580,67,13)]
def orbT1 : List (Nat × Nat × Nat) := [(8556,2,0),(8906,18,0),(82476,31,0),(33881,32,0),(70801,34,0),(10531,35,0),(74516,43,0),(17961,44,0),(100936,50,0),(25176,57,0),(19206,62,0),(35866,69,0),(24786,72,0),(6726,77,0),(107616,81,0),(84161,82,0),(37251,83,0),(37516,87,0),(37986,90,0),(41746,93,0),(71826,96,0),(12581,97,0),(21316,116,0),(13956,132,0),(4716,2,1),(75456,6,1),(19841,7,1),(71761,34,1),(12451,35,1),(20876,42,1),(101416,50,1),(37281,51,1),(36106,54,1),(26706,57,1),(68166,62,1),(5261,63,1),(84176,67,1),(22676,70,1),(18966,77,1),(41356,87,1),(68706,90,1),(6341,91,1),(101456,95,1),(71841,96,1),(12611,97,1),(51721,102,1),(91396,118,1),(73836,125,1),(16601,126,1),(13896,132,1),(66156,2,2),(1241,3,2),(19856,7,2),(83236,25,2),(35401,26,2),(21066,29,2),(99096,38,2),(67121,39,2),(3171,40,2),(50736,44,2),(9816,3,3),(9876,24,3),(12706,35,3),(53516,42,3),(34356,49,3),(53396,58,3),(18996,65,3),(11346,69,3),(84056,79,3),(37041,80,3),(34186,83,3),(11361,85,3),(99416,95,3),(67761,96,3),(4451,97,3),(71216,101,3),(51241,102,3),(10596,110,3),(91156,118,3),(85121,119,3),(39171,120,3),(51226,123,3),(6756,131,3),(108096,135,3),(17196,2,4),(51976,8,4),(25236,24,4),(21126,29,4),(45346,35,4),(100626,38,4),(70181,39,4),(9291,40,4),(38436,49,4),(75396,53,4),(19721,54,4),(74796,78,4),(18521,79,4),(9321,85,4),(53796,94,4),(70196,101,4),(35881,102,4),(24906,105,4),(10566,110,4),(83476,118,4),(34456,129,4),(13506,132,4),(12996,6,5),(90636,13,5),(50201,14,5),(21061,17,5),(42276,30,5),(76066,33,5),(6291,34,5),(100656,38,5),(70241,39,5),(9411,40,5),(99876,49,5),(68681,50,5),(13476,56,5),(9516,78,5),(49956,94,5),(70226,103,5),(9381,104,5),(84516,113,5),(37961,114,5),(41546,117,5),(9036,128,5),(35416,26,6),(21186,29,6),(6321,34,6),(101136,38,6),(71201,39,6),(11331,40,6),(68696,50,6),(46116,56,6),(106786,59,6),(82501,60,6),(33931,61,6),(9306,64,6),(23076,70,6),(70166,77,6),(9261,78,6),(53636,87,6),(49716,94,6),(34921,102,6),(17226,105,6),(53896,111,6),(82996,118,6),(85001,119,6),(38931,120,6),(49306,123,6),(108036,135,6),(17046,1,7),(42376,7,7),(76866,10,7),(22661,11,7),(74436,24,7),(17801,25,7),(90696,31,7),(50321,32,7),(37011,34,7),(33946,37,7),(9426,40,7),(107556,49,7),(84041,50,7),(49816,58,7),(51736,79,7),(19236,94,7),(74856,107,7),(18641,108,7),(75846,121,7),(20621,122,7),(36136,130,7),(26946,133,7),(17816,25,8),(91656,31,8),(52241,32,8),(37521,34,8),(38026,37,8),(42066,40,8),(74386,43,8),(17701,44,8),(84296,50,8),(49926,52,8),(26136,64,8),(6246,70,8),(99936,74,8),(68801,75,8),(6531,76,8),(104496,80,8),(77921,81,8),(24771,82,8),(38036,87,8),(42146,90,8),(75026,93,8),(18981,94,8),(67176,107,8),(3281,108,8),(52496,112,8),(90436,13,9),(49801,14,9),(4301,17,9),(68816,21,9),(6561,22,9),(104976,26,9),(78881,27,9),(26691,28,9),(67686,33,9),(82756,36,9),(34441,37,9),(13386,40,9),(45826,52,9),(104466,55,9),(77861,56,9),(24651,57,9),(2406,62,9),(38496,66,9),(1641,68,9),(26256,72,9),(53766,77,9),(66356,84,9),(21036,94,9),(49686,106,9),(22916,116,9),(35176,5,10),(19266,8,10),(19736,25,10),(38536,37,10),(46146,40,10),(107026,43,10),(82981,44,10),(34891,45,10),(16986,48,10),(49556,58,10),(85016,79,10),(38961,80,10),(49546,83,10),(23106,86,10),(74006,93,10),(16941,94,10),(35656,100,10),(67116,107,10),(3161,108,10),(50576,112,10),(84101,119,10),(37131,120,10),(34906,123,10),(17106,126,10),(46216,132,10),(107586,135,10),(90756,13,11),(50441,14,11),(18836,19,11),(42136,37,11),(74946,40,11),(18821,41,11),(16781,51,11),(25416,57,11),(26886,62,11),(73926,67,11),(24726,72,11),(4806,77,11),(76896,81,11),(22721,82,11),(75876,91,11),(20681,92,11),(51496,100,11),(39201,102,11),(51466,105,11),(68196,113,11),(5321,114,11),(85136,118,11),(9636,7,12),(50456,25,12),(84116,41,12),(37161,42,12),(35146,45,12),(19026,48,12),(75276,53,12),(19481,54,12),(12876,63,12),(74316,2,13),(17561,3,13),(75336,9,13),(19601,10,13),(74916,22,13),(18761,23,13),(12486,36,13),(25356,43,13),(24966,48,13)]
def orbT2 : List (Nat × Nat × Nat) := [(17112,3,0),(17812,19,0),(67762,33,0),(21062,36,0),(35922,45,0),(12617,47,0),(3147,54,0),(50352,58,0),(70337,60,0),(38412,63,0),(22577,65,0),(71732,70,0),(49572,73,0),(67217,75,0),(13452,78,0),(74502,84,0),(75032,88,0),(75972,91,0),(83492,94,0),(25162,98,0),(39457,102,0),(26757,104,0),(42632,117,0),(27912,133,0),(9432,3,1),(39682,8,1),(27657,10,1),(16717,17,1),(36947,32,1),(24902,36,1),(41752,43,1),(35937,45,1),(12677,47,1),(74562,52,1),(72212,55,1),(53412,58,1),(82577,60,1),(10522,64,1),(45352,71,1),(50337,73,1),(70277,75,1),(37932,78,1),(20657,80,1),(82712,88,1),(12682,92,1),(25222,98,1),(103442,103,1),(33202,127,1),(1737,129,1),(27792,133,1),(2482,4,2),(39712,8,2),(27777,10,2),(18757,17,2),(70802,27,2),(42132,30,2),(37457,32,2),(12387,35,2),(6342,41,2),(101472,45,2),(1227,0,3),(19632,4,3),(22547,11,3),(20557,17,3),(19752,25,3),(37907,32,3),(25412,36,3),(107032,43,3),(68712,50,3),(20897,51,3),(106792,59,3),(37992,66,3),(22692,70,3),(10507,76,3),(74082,81,3),(68372,84,3),(22722,86,3),(12427,92,3),(8902,98,3),(102482,103,3),(21192,111,3),(78342,121,3),(102452,124,3),(13512,132,3),(34392,3,4),(6497,5,4),(103952,9,4),(20677,17,4),(50472,25,4),(70817,27,4),(42252,30,4),(37937,32,4),(90692,36,4),(18582,41,4),(76872,50,4),(39442,55,4),(26697,57,4),(37042,80,4),(17097,82,4),(18642,86,4),(107592,95,4),(71762,103,4),(49812,106,4),(68177,108,4),(21132,111,4),(4307,126,4),(68912,130,4),(27012,133,4),(25992,7,5),(100402,15,5),(42122,18,5),(37417,20,5),(18597,22,5),(84552,31,5),(12582,35,5),(18822,41,5),(26952,57,5),(19032,79,5),(18627,86,5),(99912,95,5),(18762,105,5),(75922,115,5),(83092,118,5),(38947,120,5),(24717,122,5),(18072,129,5),(16587,0,6),(22787,11,6),(22597,17,6),(4427,23,6),(70832,27,6),(42372,30,6),(38417,32,6),(12642,35,6),(22662,41,6),(8587,47,6),(92232,57,6),(67862,62,6),(18612,65,6),(46152,71,6),(53537,73,6),(83077,75,6),(18522,79,6),(107272,88,6),(99432,95,6),(69842,103,6),(34452,106,6),(6737,108,6),(107792,112,6),(77862,121,6),(98612,124,6),(34092,2,7),(5297,4,7),(84752,8,7),(45322,12,7),(50217,14,7),(69797,16,7),(35602,26,7),(11337,28,7),(100642,33,7),(74022,35,7),(67892,38,7),(18852,41,7),(6227,55,7),(99632,59,7),(6467,76,7),(103472,80,7),(18507,86,7),(38472,95,7),(22817,97,7),(35107,102,7),(9357,104,7),(37282,109,7),(18057,111,7),(84497,119,7),(41242,123,7),(33897,125,7),(4517,127,7),(72272,131,7),(53892,134,7),(2227,22,8),(35632,26,8),(11457,28,8),(104482,33,8),(75042,35,8),(76052,38,8),(84132,41,8),(35402,45,8),(10537,47,8),(99852,53,8),(3267,61,8),(52272,65,8),(78017,67,8),(67097,68,8),(12492,71,8),(13062,77,8),(49542,83,8),(76072,88,8),(84292,91,8),(37962,95,8),(20777,97,8),(34867,102,8),(8397,104,8),(6562,109,8),(104992,113,8),(99602,15,9),(8602,18,9),(13122,23,9),(53382,29,9),(82457,31,9),(68882,38,9),(26772,41,9),(91652,53,9),(49302,58,9),(66137,60,9),(4812,63,9),(76992,67,9),(3282,69,9),(52512,73,9),(78977,75,9),(107532,78,9),(42072,95,9),(37217,97,9),(17797,99,9),(52257,102,9),(77957,104,9),(99372,107,9),(45832,117,9),(37187,120,9),(17677,122,9),(33867,0,10),(4397,2,10),(70352,6,10),(38532,9,10),(23057,11,10),(2467,22,10),(39472,26,10),(26817,28,10),(4817,34,10),(77072,38,10),(92292,41,10),(69782,46,10),(33972,49,10),(20867,51,10),(99112,59,10),(10627,76,10),(77922,81,10),(99092,84,10),(46212,87,10),(53777,89,10),(84037,91,10),(33882,95,10),(4457,97,10),(71312,101,10),(6322,109,10),(101152,113,10),(74262,121,10),(69812,124,10),(34212,127,10),(5777,129,10),(92432,133,10),(100882,15,11),(37672,20,11),(19617,22,11),(20627,29,11),(5267,34,11),(84272,38,11),(37642,42,11),(19497,44,11),(33562,52,11),(3177,54,11),(50832,58,11),(72257,60,11),(53772,63,11),(84017,65,11),(50697,68,11),(71717,70,11),(49452,73,11),(66737,75,11),(9612,78,11),(45442,83,11),(41362,93,11),(34377,95,11),(6437,97,11),(102992,101,11),(78402,103,11),(102932,106,11),(10642,115,11),(37027,120,11),(17037,122,11),(19272,8,12),(6307,22,12),(100912,26,12),(21137,34,12),(74322,43,12),(70292,46,12),(38052,49,12),(38962,55,12),(24777,57,12),(25752,64,12),(35122,4,13),(9417,6,13),(39202,11,13),(25737,13,13),(37522,24,13),(19017,26,13),(68657,34,13),(24972,37,13),(50712,44,13),(71777,46,13),(49932,49,13)]
def orbT3 : List (Nat × Nat × Nat) := [(4278,1,0),(68448,5,0),(110658,12,0),(98838,15,0),(4453,17,0),(71248,21,0),(103458,27,0),(41238,30,0),(84248,38,0),(37258,42,0),(50468,49,0),(12588,56,0),(9603,61,0),(90308,67,0),(17933,68,0),(12393,71,0),(3363,76,0),(53808,80,0),(18758,86,0),(18993,89,0),(20873,92,0),(35913,95,0),(100648,100,0),(107028,106,0),(69798,109,0),(10658,115,0),(106758,121,0),(67638,124,0),(6978,131,0),(111648,135,0),(2358,1,1),(37728,5,1),(110628,12,1),(98598,15,1),(66868,19,1),(78978,27,1),(99608,38,1),(10438,41,1),(50708,49,1),(18053,53,1),(13353,56,1),(34083,61,1),(42088,66,1),(11338,69,1),(9483,76,1),(82628,82,1),(20678,86,1),(34353,89,1),(50728,94,1),(100888,100,1),(75813,104,1),(66738,109,1),(45698,117,1),(102918,121,1),(36918,124,1),(6948,131,1),(111168,135,1),(33078,1,2),(9928,6,2),(111108,12,2),(102438,15,2),(75028,19,2),(41618,24,2),(10533,28,2),(49548,37,2),(25368,43,2),(71873,46,2),(68418,52,2),(106818,59,2),(68118,62,2),(4908,2,3),(78528,6,3),(90188,13,3),(82228,19,3),(4938,23,3),(79008,27,3),(6353,34,3),(101648,38,3),(26758,41,3),(82993,44,3),(17178,48,3),(83588,53,3),(26698,57,3),(82513,60,3),(9498,64,3),(5673,68,3),(90768,72,3),(42028,78,3),(17093,82,3),(90888,88,3),(49708,94,3),(35608,100,3),(73893,104,3),(5298,109,3),(84768,113,3),(45578,117,3),(25613,122,3),(73833,125,3),(3378,130,3),(54048,134,3),(8598,1,4),(25988,7,4),(76833,10,4),(99378,15,4),(82708,19,4),(12618,23,4),(10563,28,4),(22673,34,4),(50313,37,4),(74328,43,4),(19218,48,4),(37698,52,4),(106788,59,4),(67878,62,4),(102978,74,4),(37398,77,4),(68388,84,4),(74568,88,4),(26898,93,4),(84113,96,4),(35098,100,4),(12453,104,4),(5283,109,4),(84528,113,4),(41738,117,4),(77958,121,4),(17228,128,4),(6753,131,4),(108048,135,4),(6498,5,5),(103968,9,5),(45318,12,5),(69733,16,5),(74388,24,5),(21138,29,5),(38033,32,5),(50328,37,5),(75288,43,5),(49938,48,5),(6738,55,5),(107808,59,5),(76038,62,5),(73938,67,5),(76818,69,5),(98898,74,5),(4758,77,5),(76128,81,5),(74508,88,5),(24978,93,5),(68753,96,5),(35113,102,5),(75048,107,5),(42258,112,5),(20773,116,5),(98868,124,5),(4518,127,5),(72288,131,5),(66348,2,6),(91148,13,6),(90388,19,6),(17708,25,6),(10593,28,6),(50568,37,6),(90648,43,6),(34348,49,6),(23058,55,6),(53393,58,6),(4653,63,6),(74448,67,6),(11538,69,6),(35083,76,6),(74088,81,6),(26818,86,6),(83473,89,6),(24858,93,6),(67793,96,6),(8613,104,6),(26948,110,6),(84513,113,6),(41498,117,6),(24653,122,6),(66153,125,6),(54018,134,6),(8523,0,7),(21188,6,7),(38433,9,7),(70213,17,7),(37218,23,7),(45348,30,7),(16973,36,7),(4713,39,7),(75408,43,7),(53778,48,7),(24908,57,7),(68193,60,7),(78018,67,7),(68658,69,7),(25868,78,7),(75873,81,7),(74028,88,7),(9618,93,7),(91268,99,7),(37428,106,7),(72228,113,7),(37923,120,7),(18068,129,7),(13473,132,7),(66198,1,8),(77058,10,8),(106578,15,8),(77893,17,8),(8908,24,8),(45828,30,8),(19013,36,8),(21033,39,8),(37193,42,8),(42148,49,8),(24963,51,8),(68633,54,8),(13068,63,8),(3123,69,8),(49968,73,8),(52248,79,8),(19018,86,8),(21073,89,8),(37513,92,8),(83108,99,8),(33588,106,8),(26248,111,8),(78913,114,8),(75798,121,8),(66258,126,8),(107778,135,8),(70338,6,9),(45218,12,9),(68133,16,9),(34408,20,9),(52488,25,9),(33843,32,9),(41378,35,9),(6693,39,9),(107088,43,9),(70278,46,9),(22913,51,9),(52233,54,9),(1203,61,9),(19248,65,9),(13128,71,9),(26883,76,9),(83993,79,9),(33178,83,9),(99618,90,9),(10518,93,9),(71188,101,9),(24843,105,9),(67673,108,9),(11458,115,9),(70708,124,9),(68898,130,9),(17588,4,10),(9633,7,10),(92228,13,10),(9868,24,10),(107268,30,10),(71718,33,10),(19268,36,10),(23073,39,10),(53513,42,10),(8493,47,10),(83468,53,10),(24778,57,10),(67153,60,10),(67113,68,10),(42508,78,10),(24773,82,10),(11553,85,10),(37003,92,10),(17828,99,10),(102498,103,10),(33558,106,10),(25288,111,10),(71233,114,10),(17453,122,10),(8553,125,10),(23108,131,10),(53793,134,10),(67938,5,11),(45378,12,11),(70693,16,11),(9418,18,11),(78468,24,11),(82508,31,11),(21068,36,11),(37473,39,11),(77988,46,11),(12708,56,11),(13443,61,11),(36963,66,11),(12363,71,11),(2403,76,11),(38448,80,11),(74913,85,11),(37938,90,11),(25748,99,11),(25733,104,11),(74793,107,11),(34098,112,11),(42568,117,11),(68148,124,11),(72258,131,11),(73878,1,12),(4818,6,12),(77088,10,12),(107538,15,12),(25228,24,12),(70753,27,12),(71778,33,12),(84548,36,12),(42058,40,12),(17573,44,12),(9513,47,12),(37638,52,12),(99108,59,12),(6438,62,12),(103008,66,12),(37158,1,13),(37668,8,13),(102948,15,13),(37458,21,13),(76068,28,13),(74898,33,13),(6243,35,13),(99888,39,13),(12678,42,13),(12483,47,13),(68178,52,13),(76098,59,13),(75858,64,13)]
def orbT4 : List (Nat × Nat × Nat) := [(2139,0,0),(34224,4,0),(55329,11,0),(49419,14,0),(35624,20,0),(51729,26,0),(20619,29,0),(42124,37,0),(18629,41,0),(71844,46,0),(25234,48,0),(67109,53,0),(6294,55,0),(100704,59,0),(76824,64,0),(45154,66,0),(99144,74,0),(26904,79,0),(9379,85,0),(50324,99,0),(78914,103,0),(53514,105,0),(34899,108,0),(5329,114,0),(85264,118,0),(53379,120,0),(33819,123,0),(3489,130,0),(55824,134,0),(1179,0,1),(18864,4,1),(79364,9,1),(55314,11,1),(49299,14,1),(33434,18,1),(39489,26,1),(84009,31,1),(73894,33,1),(49804,37,1),(5219,40,1),(83504,44,1),(71874,46,1),(25354,48,1),(106824,59,1),(21044,65,1),(5669,68,1),(90704,72,1),(100674,74,1),(75864,79,1),(41314,81,1),(10339,85,1),(25364,93,1),(50444,99,1),(33369,108,1),(22849,116,1),(51459,120,1),(18459,123,1),(66404,128,1),(3474,130,1),(55584,134,1),(16539,0,2),(4964,5,2),(79424,9,2),(55554,11,2),(51219,14,2),(37514,18,2),(20809,23,2),(84264,31,2),(74914,33,2),(71729,34,2),(24774,36,2),(12684,42,2),(34209,51,2),(53409,58,2),(34059,61,2),(2454,1,3),(39264,5,3),(76809,10,3),(45094,12,3),(66149,16,3),(41114,18,3),(2469,22,3),(39504,26,3),(84489,31,3),(75814,33,3),(50824,37,3),(13379,40,3),(8589,47,3),(41794,52,3),(13349,56,3),(4749,63,3),(75984,67,3),(45384,71,3),(70789,75,3),(21014,77,3),(45444,87,3),(71749,91,3),(24854,93,3),(17804,99,3),(2649,108,3),(42384,112,3),(22789,116,3),(1689,129,3),(27024,133,3),(4299,0,4),(68784,4,4),(12994,6,4),(49689,14,4),(41354,18,4),(6309,22,4),(100944,26,4),(84504,31,4),(75874,33,4),(37164,42,4),(9609,47,4),(18849,51,4),(78884,56,4),(53394,58,4),(33939,61,4),(51489,73,4),(18699,76,4),(74084,81,4),(34194,83,4),(37284,87,4),(13449,92,4),(17549,99,4),(99624,107,4),(42264,112,4),(20869,116,4),(38979,120,4),(67689,125,4),(8614,127,4),(54024,134,4),(3249,4,5),(51984,8,5),(22659,11,5),(84244,19,5),(74834,21,5),(37194,23,5),(10569,28,5),(25164,36,5),(37644,42,5),(24969,47,5),(3369,54,5),(53904,58,5),(38019,61,5),(36969,66,5),(38409,68,5),(49449,73,5),(2379,76,5),(38064,80,5),(74849,85,5),(37254,87,5),(12489,92,5),(37524,106,5),(21129,111,5),(85009,119,5),(77894,121,5),(49434,123,5),(2259,126,5),(36144,130,5),(33174,1,6),(76929,10,6),(45574,12,6),(73829,16,6),(45194,18,6),(67749,22,6),(8854,24,6),(84744,31,6),(76834,33,6),(25284,36,6),(45324,42,6),(69829,46,6),(17174,48,6),(11529,54,6),(37224,66,6),(5769,68,6),(92304,72,6),(107074,74,6),(37044,80,6),(13409,85,6),(12429,92,6),(68904,107,6),(13474,109,6),(20749,116,6),(27009,133,6),(68184,3,7),(10594,5,7),(90644,13,7),(100434,15,7),(18609,22,7),(71204,27,7),(22674,29,7),(37704,42,7),(26889,47,7),(68649,54,7),(12454,56,7),(39009,66,7),(34329,68,7),(68769,75,7),(12934,77,7),(74789,85,7),(37014,87,7),(4809,92,7),(76944,96,7),(45634,98,7),(70214,103,7),(18714,105,7),(74564,110,7),(36114,112,7),(83089,118,7),(82484,124,7),(67794,126,7),(9034,128,7),(107784,135,7),(33099,0,8),(38529,9,8),(53289,14,8),(66649,21,8),(4454,23,8),(71264,27,8),(22914,29,8),(70804,46,8),(21074,48,8),(67169,60,8),(6534,62,8),(104544,66,8),(24984,72,8),(26124,78,8),(99084,84,8),(9509,85,8),(75924,96,8),(41554,98,8),(69734,103,8),(16794,105,8),(13124,110,8),(82969,118,8),(37899,120,8),(33129,125,8),(53889,134,8),(35169,5,9),(22609,11,9),(17204,19,9),(26244,24,9),(106764,30,9),(20689,34,9),(53544,42,9),(35139,45,9),(98604,59,9),(9624,64,9),(6564,70,9),(105024,74,9),(16589,82,9),(49809,89,9),(5259,92,9),(84144,96,9),(74434,98,9),(35594,100,9),(104514,103,9),(5729,114,9),(91664,118,9),(84129,119,9),(74374,121,9),(35354,123,9),(34449,129,9),(67734,1,10),(8794,3,10),(77064,10,10),(46114,12,10),(82469,16,10),(66769,21,10),(4934,23,10),(78944,27,10),(53634,29,10),(35859,32,10),(9634,35,10),(67944,50,10),(41734,52,10),(12389,56,10),(75969,67,10),(70849,75,10),(21254,77,10),(92424,88,10),(107554,90,10),(67764,96,10),(8914,98,10),(51249,102,10),(16779,105,10),(12644,110,10),(68424,128,10),(11554,130,10),(33969,4,11),(22689,11,11),(4709,17,11),(75344,21,11),(39234,23,11),(75849,28,11),(41254,30,11),(10534,35,11),(75284,43,11),(38994,45,11),(68169,50,11),(67124,53,11),(6354,55,11),(101664,59,11),(107544,64,11),(101394,69,11),(98904,74,11),(19224,79,11),(90884,84,11),(18969,89,11),(82724,94,11),(68754,96,11),(12874,98,11),(17049,111,11),(21284,116,11),(84049,119,11),(74054,121,11),(34074,123,11),(36129,130,11),(36939,0,12),(2409,5,12),(38544,9,12),(53769,14,12),(68689,21,12),(12614,23,12),(35889,32,12),(42274,35,12),(21029,39,12),(76104,50,12),(18819,51,12),(77924,56,12),(49554,58,12),(3219,61,12),(51504,65,12),(18579,0,13),(70244,5,13),(18834,7,13),(78404,12,13),(51474,14,13),(18729,20,13),(75044,25,13),(38034,27,13),(37449,32,13),(49944,38,13),(6339,41,13),(101424,45,13),(99864,50,13),(34089,51,13),(38049,58,13),(37929,63,13)]

def orbTab (r : Nat) : List (Nat × Nat × Nat) :=
  match r with
  | 0 => orbT0
  | 1 => orbT1
  | 2 => orbT2
  | 3 => orbT3
  | 4 => orbT4
  | _ => []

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


def orbChk (m : Nat) : Bool :=
  match (orbTab (m % 5)).find? (fun e => e.1 == m) with
  | some e => decide (e.2.1 < 136) && decide (e.2.2 < 14) &&
      (List.range 17).all (fun x => m.testBit (aff e.2.1 x) == (repsK.getD e.2.2 0).testBit x)
  | none => false

def mk6 (a0 a1 a2 a3 a4 a5 : Nat) : Nat := 2 ^ a0 + 2 ^ a1 + 2 ^ a2 + 2 ^ a3 + 2 ^ a4 + 2 ^ a5

/-- `x` closes a Paley triangle with two elements of `l`. -/
def triAny (l : List Nat) (x : Nat) : Bool := l.any (fun y => l.any (fun z => pal y z && pal y x && pal z x))

theorem triAny_sound {l : List Nat} {x : Nat} (h : triAny l x = true) :
    ∃ y ∈ l, ∃ z ∈ l, pal y z = true ∧ pal y x = true ∧ pal z x = true := by
  obtain ⟨y, hy, h1⟩ := List.any_eq_true.mp h
  obtain ⟨z, hz, h2⟩ := List.any_eq_true.mp h1
  simp only [Bool.and_eq_true] at h2
  exact ⟨y, hy, z, hz, h2.1.1, h2.1.2, h2.2⟩

/-- `x` has two neighbours `y < z` in `l`. -/
def nb2 (l : List Nat) (x : Nat) : Bool := l.any (fun y => l.any (fun z => decide (y < z) && pal x y && pal x z))

/-- Every element of `l` has two neighbours in `l`. -/
def splitP (l : List Nat) : Bool := l.all (nb2 l)

def sideOK (l : List Nat) (m : Nat) : Bool := splitP l || orbChk m

/-- Increasing 6-tuples with smallest element `a0`, pruned at the first Paley triangle. -/
def chkA (a0 : Nat) : Bool :=
  (List.range' (a0 + 1) (16 - a0)).all fun a1 =>
  (List.range' (a1 + 1) (16 - a1)).all fun a2 => triAny [a0, a1] a2 ||
  (List.range' (a2 + 1) (16 - a2)).all fun a3 => triAny [a0, a1, a2] a3 ||
  (List.range' (a3 + 1) (16 - a3)).all fun a4 => triAny [a0, a1, a2, a3] a4 ||
  (List.range' (a4 + 1) (16 - a4)).all fun a5 => triAny [a0, a1, a2, a3, a4] a5 ||
    sideOK [a0, a1, a2, a3, a4, a5] (mk6 a0 a1 a2 a3 a4 a5)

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
    (a0 a1 a2 a3 a4 a5 : Nat) (h1 : a0 < a1) (h2 : a1 < a2) (h3 : a2 < a3)
    (h4 : a3 < a4) (h5 : a4 < a5) (h6 : a5 < 17)
    (p0 : P a0) (p1 : P a1) (p2 : P a2) (p3 : P a3) (p4 : P a4) (p5 : P a5) :
    sideOK [a0, a1, a2, a3, a4, a5] (mk6 a0 a1 a2 a3 a4 a5) = true := by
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
  exact g5

theorem mask_tuple {M : Finset (Fin 24)} (hM : ∀ v ∈ M, 7 ≤ v.val) (hc : M.card = 6) :
    ∃ a0 a1 a2 a3 a4 a5 : Nat, a0 < a1 ∧ a1 < a2 ∧ a2 < a3 ∧ a3 < a4 ∧ a4 < a5 ∧
      a5 < 17 ∧ maskOf M = mk6 a0 a1 a2 a3 a4 a5 ∧
      (∀ x ∈ [a0, a1, a2, a3, a4, a5], (maskOf M).testBit x = true) ∧
      (∀ i, (maskOf M).testBit i = true → i ∈ [a0, a1, a2, a3, a4, a5]) := by
  set N := M.image (fun v : Fin 24 => v.val - 7) with hNdef
  have hN : N.card = 6 := by
    rw [hNdef, Finset.card_image_of_injOn, hc]
    intro v hv w hw hvw
    have := hM v hv; have := hM w hw
    exact Fin.ext (by simp only at hvw; omega)
  have hlt : ∀ i ∈ N, i < 17 := by
    intro i hi
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hi
    have := w.isLt; omega
  have hlen : (N.sort).length = 6 := by rw [Finset.length_sort, hN]
  have hpw := (Finset.sortedLT_sort N).pairwise
  have ht : (N.sort).toFinset = N := by rw [Finset.sort_toFinset]
  have hmask : maskOf M = ((N.sort).map (fun i => 2 ^ i)).sum := by
    rw [← List.sum_toFinset _ hpw.nodup, ht]
    rfl
  have hmem : ∀ i ∈ N.sort, i < 17 := fun i hi => hlt i ((Finset.mem_sort _).mp hi)
  have hbit : ∀ i ∈ N.sort, (maskOf M).testBit i = true :=
    fun i hi => (testBit_maskOf M i).mpr ((Finset.mem_sort _).mp hi)
  have hconv : ∀ i, (maskOf M).testBit i = true → i ∈ N.sort :=
    fun i h => (Finset.mem_sort _).mpr ((testBit_maskOf M i).mp h)
  generalize N.sort = l at hlen hpw hmask hmem hbit hconv
  rcases l with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, l⟩⟩⟩⟩⟩⟩⟩ <;>
    simp only [List.length_cons, List.length_nil] at hlen <;> try omega
  refine ⟨a0, a1, a2, a3, a4, a5, ?_, ?_, ?_, ?_, ?_, hmem a5 (by simp), ?_, hbit, hconv⟩
  · exact List.rel_of_pairwise_cons hpw (by simp)
  · exact List.rel_of_pairwise_cons hpw.of_cons (by simp)
  · exact List.rel_of_pairwise_cons hpw.of_cons.of_cons (by simp)
  · exact List.rel_of_pairwise_cons hpw.of_cons.of_cons.of_cons (by simp)
  · exact List.rel_of_pairwise_cons hpw.of_cons.of_cons.of_cons.of_cons (by simp)
  · rw [hmask]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, mk6]
    ring

/-- Some affine automorphism maps `M` to a representative. -/
theorem orbit_pick {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M)
    (hsplit : ¬ (∀ x ∈ M, ∃ y ∈ M, ∃ z ∈ M, y ≠ z ∧ G.Adj x y ∧ G.Adj x z)) :
    ∃ k, ∃ hk : k < 136, ∃ j, j < 14 ∧
      ∀ x, x < 17 → (maskOf M).testBit (aff k x) = (repsK.getD j 0).testBit x := by
  obtain ⟨a0, a1, a2, a3, a4, a5, h1, h2, h3, h4, h5, h6, hm, hbits, hconv⟩ := mask_tuple H.hM H.hc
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
  have ho := tuple_case (fun x => (maskOf M).testBit x = true) hP a0 a1 a2 a3 a4 a5
    h1 h2 h3 h4 h5 h6 (hbits a0 (by simp)) (hbits a1 (by simp)) (hbits a2 (by simp))
    (hbits a3 (by simp)) (hbits a4 (by simp)) (hbits a5 (by simp))
  have hspl : ¬ (splitP [a0, a1, a2, a3, a4, a5] = true) := by
    intro hs
    apply hsplit
    intro x hx
    have hx7 := H.hM x hx
    have hxl : x.val - 7 ∈ [a0, a1, a2, a3, a4, a5] := hconv _ ((mem_iff_bit H.hM x hx7).mp hx)
    unfold splitP at hs
    have hnb := (List.all_eq_true.mp hs) (x.val - 7) hxl
    unfold nb2 at hnb
    obtain ⟨y, hy, h1⟩ := List.any_eq_true.mp hnb
    obtain ⟨z, hz, h2⟩ := List.any_eq_true.mp h1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
    obtain ⟨⟨hyz, pxy⟩, pxz⟩ := h2
    have ly : y < 17 := bit_lt y (hbits y hy)
    have lz : z < 17 := bit_lt z (hbits z hz)
    let Y : Fin 24 := ⟨7 + y, by omega⟩
    let Z : Fin 24 := ⟨7 + z, by omega⟩
    have mY : Y ∈ M := (mem_iff_bit H.hM Y (by simp [Y])).mpr (by simpa [Y] using hbits y hy)
    have mZ : Z ∈ M := (mem_iff_bit H.hM Z (by simp [Z])).mpr (by simpa [Z] using hbits z hz)
    refine ⟨Y, mY, Z, mZ, ?_, ?_, ?_⟩
    · intro hYZ
      have h7 : (7 + y : Nat) = 7 + z := congrArg Fin.val hYZ
      omega
    · exact (H.hb x Y hx7 (by simp [Y])).mpr (by simpa [Y] using pxy)
    · exact (H.hb x Z hx7 (by simp [Z])).mpr (by simpa [Z] using pxz)
  have hside : orbChk (mk6 a0 a1 a2 a3 a4 a5) = true := by
    unfold sideOK at ho
    simp only [Bool.or_eq_true] at ho
    rcases ho with hs | hs
    · exact absurd hs hspl
    · exact hs
  rw [← hm] at hside
  unfold orbChk at hside
  split at hside
  · rename_i e _
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, beq_iff_eq] at hside
    exact ⟨e.2.1, hside.1.1, e.2.2, hside.1.2, hside.2⟩
  · cases hside

/-- After the orbit step `M` is exactly the representative `r`. -/
theorem orbit_step {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M)
    (hsplit : ¬ (∀ x ∈ M, ∃ y ∈ M, ∃ z ∈ M, y ≠ z ∧ G.Adj x y ∧ G.Adj x z)) :
    ∃ j, j < 14 ∧ ∃ G' M', Hyp G' M' ∧
      ∀ v : Fin 24, v ∈ M' ↔ 7 ≤ v.val ∧ (repsK.getD j 0).testBit (v.val - 7) = true := by
  obtain ⟨k, hk, j, hj, hfix⟩ := orbit_pick H hsplit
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
    (htm : ∀ v, v < 24 → (Tm m).testBit v = true → v < 4 ∨ (7 ≤ v ∧ m.testBit (v - 7) = true))
    (hrm : ∀ v, v < 24 → (Rm m).testBit v = true → 4 ≤ v ∧ ¬ (7 ≤ v ∧ m.testBit (v - 7) = true))
    {G : SimpleGraph (Fin 24)} {M : Finset (Fin 24)} (H : Hyp G M)
    (hrep : ∀ v : Fin 24, v ∈ M ↔ 7 ≤ v.val ∧ m.testBit (v.val - 7) = true)
    (hs : LexOK G 1 2 ∧ LexOK G 2 3 ∧ LexOK G 4 5 ∧ LexOK G 5 6)
    (d3 d4r d4k d5 dg : List Nat) (hd : descOK m d3 d4r d4k d5 dg = true) {steps fuel fm : Nat}
    {chunks : List Nat}
    (cert : checkRef 12 12 4095 255 steps fuel (fullMask fm d3 d4r d4k d5 dg) (inputs4 d3 d4r d4k d5 dg)
      chunks = true) : False := by
  have memT : ∀ v : Fin 24, (Tm m).testBit v.val = true → v.val < 4 ∨ v ∈ M := by
    intro v hv
    rcases htm v.val v.isLt hv with h | h
    · exact Or.inl h
    · exact Or.inr ((hrep v).mpr h)
  apply core m d3 d4r d4k d5 dg G H.hK H.hI H.h0 (hblock_of H.hb) _ _ _ hs hd cert
  · intro S hS
    apply H.tri S
    intro v hv
    exact memT v (hS v hv)
  · intro S hS
    apply H.ind S
    intro v hv
    obtain ⟨h3, hn⟩ := hrm v.val v.isLt (hS v hv)
    exact ⟨h3, fun hm => hn ((hrep v).mp hm)⟩
  · intro v hv S hS hvS hcard
    exact H.deg v (memT v hv) S (fun w hw => memT w (hS w hw)) hvS hcard


-- params: depth 12 tokBits 12 tokMask 4095 perChunkM1 255 steps 1097 chainFuel 59 nfixed 1179
def d_0x85b_fmask : Nat := 0x8000000000000000800000000000000080008082b000000000000000000000000000000000000000000000000000000000010107e000000000000000000000000000000000000000000000000000000000000000c00000000000000000000000000000000000000000000000000000000000008a8210ffffffffffffffffffffffffffffffffffff
def d_0x85b_d3 : List Nat := [0x7,0xb,0xd,0x182,0x882,0x40402,0x184,0x884,0x504,0xc04,0x40404,0x2804,0x188,0x508,0xc08,0x40408,0x2808]
def d_0x85b_d4r : List Nat := [0x21030,0x24030,0x204030,0x208030,0x408030,0x210030,0x410030,0x420030,0x104050,0x204050,0x208050,0x408050,0x410050,0x420050,0x801210,0x84210,0x104210,0x204210,0x90210,0x210210,0x810210,0x409010,0x421010,0x821010,0x481010,0x124010,0x490010,0x920010,0x208060,0x210060,0x410060,0x120060,0x420060,0x820060,0x204220,0x108220,0x208220,0x210220,0x810220,0x409020,0x421020,0x821020,0x481020,0x124020,0x490020,0x920020,0x81240,0x801240,0x104240,0x204240,0x108240,0x208240,0x210240,0x900240,0x409040,0x421040,0x821040,0x481040,0x124040,0x490040,0x920040]
def d_0x85b_d4k : List Nat := [0x33,0x53,0x63,0x35,0x55,0x65,0x39,0x59,0x69,0x71,0x292,0x8092,0x100092,0x800092,0x2212,0x44012,0xc0012,0x2222,0x44022,0x40242,0x44042,0xc0042,0x18082,0x808082,0x110082,0x500082,0xc00082,0x804402,0xe002,0x406002,0x2a002,0x602002,0x54002,0x444002,0xa8002,0x70002,0xe0002,0x380002,0x8094,0x100094,0x314,0x1114,0x800114,0x2214,0x3014,0xa014,0x44014,0x88014,0xc0014,0x180014,0xc00014,0x1124,0x800124,0x18024,0x500024,0x40244,0x1844,0x80844,0x3044,0x44044,0x804044,0x220044,0xc0044,0xc00044,0x18084,0x808084,0x110084,0x500084,0xc00084,0x201104,0x30104,0x220104,0xa00104,0x804404,0x88804,0x15004,0xe004,0x406004,0x2a004,0x222004,0x602004,0x54004,0x444004,0x70004,0xe0004,0x540004,0x700004,0xe00004,0x1118,0x800118,0x44018,0xc0018,0x628,0x80428,0x800428,0x3028,0x18028,0x220028,0x500028,0x20248,0x30048,0xa0048,0x220048,0x30108,0x220108,0x60208,0x5408,0x406008,0x2a008,0x222008,0x602008,0x70008,0xe0008,0x2a0008,0x270,0x2b0,0x330,0x630,0xa30,0x2230,0x20230,0x40230,0x400230,0x5030,0x101030,0x18030,0x180030,0x880030,0x650,0x2250,0x20250,0x40250,0x400250,0x1850,0x5050,0x101050,0x201050,0x180050,0x880050,0xa00050,0x390,0x10190,0xa90,0x400290,0x18090,0x808090,0x110090,0xc00090,0x710,0x20310,0x11110,0x201110,0xa00110,0xe10,0x40610,0x2a10,0x22210,0x402210,0x60210,0x440210,0x5410,0x804410,0x880410,0x101810,0x7010,0x203010,0x15010,0x111010,0x301010,0xe010,0x1c010,0x80c010,0x54010,0x444010,0xc04010,0x38010,0xa8010,0x888010,0x70010,0x150010,0xe0010,0x2a0010,0x1c0010,0x380010,0xa80010,0x700010,0xe00010,0x360,0x660,0xa60,0x2260,0x20260,0x40260,0x400260,0x5060,0x101060,0x201060,0x804060,0x180060,0xa00060,0xaa0,0x4002a0,0x180a0,0x8080a0,0x720,0x20320,0x11120,0x201120,0x220120,0xa00120,0xe20,0x40620,0x2a20,0x22220,0x402220,0x60220,0x440220,0x5420,0x804420,0x880420,0x101820,0x88820,0x180820,0x7020,0x203020,0x15020,0x111020,0x301020,0x1c020,0x80c020,0x54020,0xc04020,0x38020,0xa8020,0x888020,0x2a0020,0x1c0020,0x540020,0x380020,0xa80020,0x700020,0x3c0,0x740,0x20340,0x201140,0x30140,0x220140,0xa00140,0xe40,0x40640,0x2a40,0x22240,0x402240,0x60240,0x440240,0x5440,0x804440,0x880440,0x101840,0x88840,0x180840,0x7040,0x203040,0x15040,0x111040,0x301040,0x222040,0x1c040,0x80c040,0x54040,0xc04040,0x38040,0xa8040,0x888040,0x150040,0x2a0040,0x1c0040,0x540040,0x380040,0xa80040,0x700040,0xe00040]
def d_0x85b_d5 : List Nat := [0x44e,0x916,0x926,0x4126,0x400426,0x946,0x400446,0x4906,0x400906,0x108106,0x84206,0x108206,0x900206,0x108406,0x408406,0x410406,0x120406,0x24806,0x204806,0x410806,0x810806,0x820806,0x490006,0x40044a,0x9020a,0x81080a,0x42080a,0x82080a,0x932,0x2132,0x400132,0x2432,0x200432,0x952,0x4912,0x40912,0x400912,0x102112,0x108112,0x102412,0x410412,0x120412,0x210812,0x410812,0x810812,0x420812,0x820812,0x840812,0x4922,0x40922,0x400922,0x42122,0x102122,0x84122,0x104122,0x108122,0x408122,0x480122,0x102422,0x108422,0x410422,0x120422,0x810822,0x820822,0x840822,0x4942,0x40942,0x400942,0x42142,0x102142,0x84142,0x104142,0x48142,0x108142,0x408142,0x410442,0x120442,0x210842,0x4ac,0x4cc,0x40cc,0x2048c,0x8108c,0x80120c,0x9020c,0x40b4,0x400b4,0x4134,0x20834,0x200834,0x4d4,0x200d4,0x2000d4,0x4154,0x400454,0x20494,0x200494,0x21094,0x42094,0x24094,0x84094,0x204094,0x240094,0x4914,0x40914,0x400914,0x108114,0x210414,0x120414,0x420414,0x24814,0x204814,0x210814,0x410814,0x810814,0x420814,0x820814,0x240814,0x840814,0x4e4,0x400e4,0x40164,0x24a4,0x204a4,0x2004a4,0x210a4,0x810a4,0x420a4,0x820a4,0x240a4,0x2040a4,0x2400a4,0x4924,0x40924,0x42124,0x104124,0x108424,0x820824,0x24c4,0x204c4,0x2004c4,0x210c4,0x810c4,0x840c4,0x2400c4,0x4944,0x102144,0x104144,0x108144,0x102444,0x108444,0x408444,0x410444,0x120444,0x420444,0x4d8,0x2458,0x2498,0x20498,0x200498,0x41098,0x24a8,0x204a8,0x2004a8,0x210a8,0x820a8,0x2040a8,0x40928,0x400928,0x82128,0x410828,0x420828,0x24c8,0x204c8,0x2004c8,0x840c8,0x108448,0x408448,0x24b0,0x204b0,0x2004b0,0x420b0,0x820b0,0x240b0,0x2400b0,0x40930,0x400930,0x42130,0x102130,0x48130,0x408130,0x12430,0x24830,0x210830,0x820830,0x240830,0x840830,0x24d0,0x204d0,0x2004d0,0x420d0,0x820d0,0x4950,0x40950,0x400950,0x42150,0x102150,0x408150,0x12450,0x102450,0x108450,0x410450,0x210850,0x840850,0x842050,0x24e0,0x204e0,0x2004e0,0x420e0,0x820e0,0x240e0,0x2400e0,0x40960,0x42160,0x102160]
def d_0x85b_dg : List Nat := [0x2042d0a,0x3042986,0x704240f,0x804280f,0xd04058b,0xd040587,0x1200298d,0x1200298b,0x12002987]
def d_0x85b_chunks : List Nat := [
0x650e00e000001f05e0640df0df00001f0510570de0de00001805e0630dd0dd0000830dc0dc0000740db0db0000590da0da0000730d90d90000650d80d80000640d70d70000590830860d60d600004c0730760d50d50000350560590d40d400004806f0760d30d300003307e0830d20d200003306f0740d10d100002206f0720d00d000002707b0820cf0cf00002705e0650ce0ce00002704504c0cd0cd00001805e0630cc0cc0000180510560cb0cb00001804504a0ca0ca00000d07b07e0c90c90000740c80c80000730c70c70000720c60c60000640c50c50000630c40c40000560c30c30000740c20c20000730c10c10000650c00c00000720bf0bf0000640be0be0000630bd0bd0000350bc0bc0000330bb0bb0000140ba0ba00003b0b90b900000a0b80b80000050b70b70000010b60b60000140b50b500003b0b40b400000a0b30b30000050b20b20000070b10b10000010b00b000003b0af0af0000070ae0ae0000010ad0ad00008a08b0ac0ac00008908b0ab0ab00008908a0aa0aa,
0x10f00001d02502d10e10e00004e10d10d00003f10c10c00003a10b10b00003f10a10a00001210910900004e10810800003f10710700001210610600007910510500004f10410400001d10310300000210210200008c08d08e10108e00008b08d08e10010000008b08c08e0ff0ff00008b08c08d0fe0fe00008a08d08e0fd0fd00008a08c08e0fc0fc00008a08c08d0fb0fb00008908d08e0fa0fa00008908c08e0f90f900008908c08d0f80f80000590830860f70f700004c0730760f60f60000350560590f50f500004806f0760f406f00003307e0830f30f300003306f0740f20f200002206f0720f102200005107b0860f00f000002705e0650ef05e00001f05e0640ee0ee00001f0510570ed0ed00001805e0630ec0ec0000180510560eb0eb00000d07b07e0ea0ea00000d0450480e90e90000590830860e80e800004c0730760e70e70000350560590e60e600004806f0760e50e500003307e0830e40e400003306f0740e30e300002206f0720e20e200002707b0820e10e100002705e,
0x4b14214200001907c08014114100005d07a08714014000002f05d06613f13f00002602f03713e13e00000c05d06113d13d00006a07908813c13c00004f06a07713b13b00002504f05813a13a00001d07908113913900001d02502d13813800008813713700004e13613600006613513500008013413400003f13313300001513213200004713113100000f13013000003a12f12f00007712e12e00002d12d12d00007a12c12c00000c12b12b00008812a12a00005b12912900004e12812800004b12712700003f12612600002312512500001512412400001212312300007a12212200000c12112100000312012000004f11f11f00001d11e11e00005b06806911d11d00004204d04e11c11c00003704104211b11b00003604b04d11a11a00003f07107511911900002c03f04111811800006207007811711700002303403611611600001c07007111511500001c02302411411400001907c08011311300006a07908811211200004f06a07711111100002504f05811011000001d07908110f,
0x17700005b17617600002d17517500005417417400001b17317300006c17217200003a17117100003017017000001216f16f00000916e16e00000616d16d00000316c16c00000216b16b00004d06606816916900004204d04e16816800003704104216716700006207007816616600003406206616516500002303403616416400001c07007116316300000e01901b16216200003003a04216116100002f05d06616016000002602f03715f15f00006615e15e00004d15d15d00003715c15c00003015b15b00007715a15a00006615915900002d15815800001515715700007c15615600004615515500000615415400004e15315300003f15215200007a15115100000c15015000007808708814f14f00006907707814e14e00005a07507714d14d00004204d04e14c14c00003704104214b14b00003f07107514a14a00002c03f04114914900006207007814814800003406206614714700002303403614614600001c07007114514500001c02302414414400001b02a02c143143000021047,
0x1a600003f0710751a51a500002c03f0411a41a40000240800811a31a300002402c02d1a21a200001c0230241a10230000540610691a01a000002a05405819f19f00001b02a02c19e19e00001506106219d19d00001501b01c19c19c00000f05305419b19b00004607c08519a19a00001907c08019919900000e01901b19819800003a06c07519719700003003a04219619600001206c07019519500001203003419419400000901201419319300000603a03b19219200000600900a19119100005d07a08719019000000c05d06118f18f00000c02602a18e18e00000302f03018d18d00000300500618c18c00006a07908818b18b00002504f05818a04f00001d07908118918900001d02502d18818800000206a06c18718700000200700918618600000102502618518500000100200318418400008718318300008518218200005b18118100006118018000005417f17f00001b17e17e00000f17d17d00006c17c17c00003a17b17b00003017a17a000012179179000006178178000085177,
0x1d500000f0530541d41d400004607c0851d31d300001907c0801d21d200000e01901b1d11d100003a06c0751d01d000003003a0421cf1cf00001206c0701ce1ce0000120300341cd1cd0000090120141cc1cc00000603a03b1cb1cb00000600900a1ca1ca00005d07a0871c91c900002f05d0661c81c800000c05d0611c71c700000c02602a1c61c600000302f0301c51c50000030050061c41c400001d0790811c307900001d02502d1c21c200000206a06c1c106a0000020070091c01c00000871bf1bf00005b1be1be0000801bd1bd0000611bc1bc0000541bb1bb00001b1ba1ba00006c1b91b900003a1b81b80000301b71b70000121b61b60000091b51b50000061b41b40000031b31b30000780870881b21b20000690770781b11b10000680850871b01b000005b0680691af1af00004e05a05b1ae1ae00004d0660681ad1ad00004204d04e1ac1ac00004105805a1ab1ab0000370410421aa1aa00004b0810851a91a900003604b04d1a81a800002d0360371a71a70000710800881a6,
0x1b02a02c1ff1ff0000150610621fe01500001501b01c1fd01c00004705305b1fc04700002104704b1fb1fb00000f0530541fa00f00004607c0851f904600001907c0801f801900000e01901b1f700e00003a06c0751f61f600003003a0421f51f500001206c0701f41f40000120300341f31f30000090120141f21f200000603a03b1f11f100000600900a1f000a00005d07a0871ef1ef00002f05d0661ee02f00002602f0371ed02600000c05d0611ec1ec00000302f0301eb1eb0000030050061ea1ea0000010020031e91e90000690770781e81e80000680850871e71e700005b0680691e61e600005a0750771e51e500004e05a05b1e41e400004d0660681e31e300004b0810851e21e200003604b04d1e11e100002d0360371e01e00000710800881df1df00002c03f0411de1de0000240800811dd1dd00002402c02d1dc1dc0000540610691db1db00002a0540581da1da00001b02a02c1d91d90000150610621d81d800001501b01c1d71d700004705305b1d61d600002104704b1d5,
0xaa04c0730762282280000aa03207d0832272270000aa02907d0822262260000aa02906e0732252250000aa01a0600632242240000aa01a0320352232230000aa0310520592222220000aa02806d0732212210000aa02006d0722202200000aa02005205721f21f0000aa05107b08621e21e0000aa01f05105721d01f0000aa01804504a21c0180000aa01e05005721b21b0000aa00806b06e21a21a0000aa00801701a2192190000aa06d2182180000aa0082172170000aa06d2162160000aa0172152150000aa0082142140000aa0082132130000aa0ab0ac21221200007808708821108700006907707821007700006808508720f08500005b06806920e20e00005a07507720d07500004e05a05b20c04e00004d06606820b06600004105805a20a20a00004b08108520904b00003604b04d20803600002d03603720703700007108008820608000002c03f04120503f00002408008120420400002402c02d20320300003406206620220200005406106920105400002a05405820002a000,
0x803903c25425400000801701a25325300003c07d08425225200003207d08325125100002907d08225025000003105205924f24f00002806d07324e24e00002005205724d24d00001305205524c24c00004406b07624b07600001e06b07224a24a00001e05005724924900001705005624824800001704404a24724700001105005524624600001103903e24524500000806b06e24424400000803903c24324300000801701a24224200003c07d08424124100003207d08324024000003206e07423f23f00002907d08223e23e00002906e07323d23d00002906006523c23c00003105205923b23b00002806d07323a23a00001305205523923900001e05005723823800001105005523723700000806b06e23623600000803903c23523500000801701a23423400000823323300005f23223200001323123100006b23023000001122f22f00000822e22e0000ab03207d08322d22d0000ab03206e07422c22c0000ab02907d08222b22b0000ab02704504c22a22a0000ab06d229229000,
0x2906006528228200001a06006328128100001a03203528028000003106d07427f27f00003105205927e27e00002805f06527d27d00001e05005727c27c00000806b06e27b27b00000803903c27a27a00000801701a27927900003805c06727827800001605c06327727700001604304a27627600001602e03527527500001003803e27427400000b02e03327327300000405c05f27227200000402e03127127100006d27027000001726f26f00005c26e26e00002e26d26d00000426c26c00006026b26b00003226a26a0000172692690000382682680000162672670000ac02704504c2662660000ac00d07b07e26507e0000ac00b0430482642640000ac00402e0312632630000ac0162622620000ac0042612610000ac00426026000002906006525f25f00003105205925e25e00002806d07325d25d00001e06b07225c25c00001e05005725b25b00001e03904025a25a00001705005625925900001704404a25825800001105005525725700001103903e25625600000806b06e255255,
0x2af0000132ae2ae0000042ad2ad00003106d0742ac2ac0000310520592ab2ab00002806d0732aa2aa00002006d0722a92a90000200520572a82a80000130520552a72a700001e0500572a62a60000170500562a50560000110500552a42a400000801701a2a32a300003805c0672a22a200001604304a2a12a100000b0430482a02a000000b02e03329f29f00000405c05f29e29e00000402e03129d29d00000401001329c29c00003207d08329b29b00002005205729a29a00001705005629929900001103903e29829800000803903c29729700000801701a29629600003805c06729529500001605c06329429400001602e03529329300001004304929229200001003803e29129100000b04304829029000000b02e03328f28f00000405c05f28e28e00000402e03128d28d00000401001328c28c00003928b28b00003828a28a00000428928900003c07d08428828800003c06006728728700003207d08328628600003206e07428528500002907d08228408200002906e073283283000,
0x405c05f2d92d900000402e0312d82d80000040100132d72d700003c07d0842d62d600003c0600672d52d500003207d0832d42d40000290600652d32d300001a0320352d22d200001302802b2d12d100001e06b0722d02d000001e0390402cf2cf0000110500552ce2ce00001103903e2cd2cd00000806b06e2cc2cc00000803903c2cb2cb00003805c0672ca2ca00001602e0352c92c90000100430492c82c800001003803e2c72c700000405c05f2c62c600000402e0312c52c50000040100132c42c400002006d0722c32c30000200520572c22c200001604304a2c12c100000405c05f2c02c000000402e0312bf2bf0000040100132be2be00003206e0742bd07400002906e0732bc2bc0000110440492bb2bb00000806b06e2ba2ba00000803903c2b92b900001605c0632b80630000100430492b72b700000b02e0332b603300000405c05f2b52b500000402e0312b42b40000040100132b32b300000b03803d2b203d00000405c05f2b12b100000402e0312b02b00000040100132af,
0x11222d0000b20b30b42f621903e09811903c0cf0000c90cf19e0c90002040800220f61ff18b00018b1a61b20c40cc0fc1972782780000b00b113c21a03c00009203803903c03e2fb03e00009203803903c03e2fa2fa00009203803903c03e2f92f900009101001101303e2f809100009101001101303e2f72f70000900080110392f62f600008f0040100382f52f50000ab0ac2f42f40000aa0ac2f30aa0000110500552f22f200001103903e2f12f100000803903c2f02f000003805c0672ef06700001602e0352ee0160000100430492ed2ed00001003803e2ec2ec00000405c05f2eb05f00000402e0312ea2ea0000040100132e92e900003e07f0842e807f00003c07d0842e707d0000290600652e62e600002806d0732e52e50000200520572e40570000130520552e32e300001302802b2e202b00001e06b0722e101e0000110500552e02e000001103903e2df2df00000806b06e2de06e00000803903c2dd2dd00000801701a2dc0170000100430492db2db00001003803e2da2da000,
0x2c81941930d119c0d419f0d51ae19a2c50a01cf2cb2c80002c419a1920d50d32c82c719f1e42ce2c80000ed1951970cb2c716a0ec0002c02b510020e00029d28d0fd1ea0000ae0ad2342530f91eb0001a41ac0c11c51c60e31aa0000ed1f21b52e91ab0001a40d50c11ae1ac0d40d60c21a31e02d01ac0001a41aa1ab0d41a40000ed1eb1ea0a40a40000ec0ed05420e0e90ed0000f00ed0eb2040ed00009909d09d00009b07906a1c009d18718616b2cc09d0002df1eb1ef1e91ea2da0a409b0a20a20000a20790a20000790df0790000df0de1b31e80df0000791c20e10790000e20df0de1db1b300006a1c009d0cb18616b2cc0a20000a20a41b31c41c52ea0a40000ec1ef1ec0ea1ef0000ee0ec05e2030ec0001eb02602f05e1eb0002f50ae0ae0002f50ad0ad0000932f52f50002f50972f50001871950992da0a10cb00023623d0d118e23d00018719527527414a2740000cc0ca0cb1af0cc00014914a09209200011511822109200014a1450aa22c00013b1452a42a400022c22d,
0x19b19e1e21ea0b00b103c26921a21710913b0fd0fc09129b27c1461090000970980b21ea13f29e28e0fd1ea0000ae2f50ad0b00b121a0952170960fd0fc22c2692690000ad2f609809800019416f0c225e0002d70a21922da0000f70f31bb0750002f50ae0ad1112db0fa0752532da2540af1be0800cb25e0f70f31bb1be00025e0f007f16f2d70a219225e0001aa0c207f19407f0000ed16a17a0c20f00000ed1970cb17c0cb0000ed0e916a17a0c225e0000ad1ff0f61be25711704b1be0001ff2030221ff0000ae0ad2f50f604b06603625f25b10e04b0000ad25e0f711604b25b04b0000ed0ad0ae2f51f51f603f0f20f61bb0f725708504b11725b25f10e2da0000ad0ed1151192572560751bb1f50f20750000ae0ad2422431192db0000ae0ad2552440fa0eb0000e919a0d50d31a419f0eb2e02da2db04e0e90000ed1f31f41f21b60f206e2c816e0a80eb0000ed0a80a70a80000ed1b019a2d72d91f31f40150f219a0000ed1941930d119c0d419f0d51ae19a2d80a01f50a62dd0e9,
0xae2362360000ad0ae2352350000ad0ae2342340000ad0ae2332330000ad2302300000ad22f22f0000ad0ae22e22e0000ae22b22b0000ae2272270000ae2262260000ae2252250000ae2242240000ae2232230000ad21b21b0000ae0ad21a21a0000ad0ae2192190000ad0ae2172170000ad2152150000ad0ae2142140000ad0ae2132130000ed1f61f60000ed1f51f50000ed1f41f40000ed1f31f30000ed1f21f20000ed1f11f10000ed00a00a0000ed1b91b90000ed1b81b80000ed1b71b70000ed1b61b60000ed1b51b50000ed1b41b40000ed17c17c0000ed17b17b0000ed17a17a0000ed1791790000ed1781780000ed16a16a0000ed15b15b0000ed12f12f0002f51121120002f51111110002f51101100002f510f10f0002f510e10e0000ed10b10b0002f51051050002f51041040002f51031030002f510210200019519306e27c0002c42cd1921be0000ed0ae0ad1cd1ce1b60e31d71d80e61da0e71e41be2440eb0fa1f60cb2540af25e2da16a0f00c22cc0c10751a70870d02d0,
0x3622e0000ed1ba0ed00022e2350fa1192532341981990d217a0f20ed1ba22e0000ae16a23d0eb1f41f60cb2cc1931912c40cb0001d01b91be2551951930f923623d0000ae1d01b927c1be17206e1912d71f30a80f20ae0002440eb1f41f60cb2da1932362cc0f80ae0000ad0ae23d0ad0000ae2f522d22d0000ae0ad0cf0cf0000ed0a90ed0000ed0a70a70000ed0a60a60000ed0a50a50000ed0a30a30000ad2f50960960000ad2f50950950000ad2f50940940000ad2f62f60000ae25f25f0000ad25c25c0000ad25b25b0000ad25a25a0000ad2592590000ad2582580000ad2572570000ad2562560000ad0ae2552550000ad0ae2542540000ad0ae2532530000ae2522520000ae2512510000ae2502500000ad0760760000ad24a24a0000ad2492490000ad2482480000ad2472470000ad2462460000ad2452450000ad0ae2442440000ad0ae2432430000ad0ae2422420000ae2412410000ae2402400000ae23f23f0000ae23e23e0000ae23c23c0000ad2382380000ad2372370000ad,
0x25525f1111172462490000fa0f823323300022311124925b0fa22300025524a0fa2230001d51750e717500010f11614922311d13e22822612a22600028c29c0fd28c00022414914a22514900022322413f2240000b00b121a21914a04e00004e20a0f620a0002cd1d01b81cf2dd0e31d40e80e61dd1d90e71e717c10a0fa0f923522f24e1eb1981990d217a1ea0e90f507722f00011911424a24e0002542530af11911810a24e10a0001ba1bd0f30f017c02206f03617c0000f21ea1ba0540f50e90001f30f20151ea2c40001ea0b02f60b60b720e1602bf2b41001ea00019319116e2c416e0000a61091090001090e91090000cb0e90e900022e0ed0e92dd1932da1f31f40a80f20e90001a41971960d50e91ae0d60e90001f51f60f20a70a80ed0f504e20a0f60ed0001b81712dd17100016a22e22e00022e1d01be1941951932c82cb0d61a41ae0d522e00022e1951932cc22e0001be2c41b81cf1921910e32cc17c22e22e00022e1f30a80f222e00022e0f92541192531ff0f60ed0220f2,
0x26726828514a26800013f13e28229e0fc2820002352361190c500003f2dd16a17925704b0fa0f923023523411923000025404b0af04b0001b90800c21b70f70f317f2570001ff2550f611118125704b11704b0001f51f603f27c20a0f61790f70852040c525511125b25710e11725f03f0000f923523410c0c500023d2552300f923000022f08e1712dd1f51f606e0f217220a0f50f703f01c20418b2e00851b12e60c519f1a71a20d219a1750e21d41ba0e622310e10f23324911524810d1ba0002152f70912450b510b10d10c0761e326e0fd12f2f90b920e0b021a21914510d00009729509820e1470b216526320e0002a40970980b229e29d14726e00011611421501803e10d0761e32a40972910980fb26d26e13f2150000b00b121a2192a42a40000fd22603e10d0761e32910b00b121a2982151452150000972912950980b51471402272910000b404e13613328c2762150b52262260000b404e28c29e29d14701800012f13613301812f000246248114248000111246248115115000,
0xe61da0e71d30801f50a217a0d11740d61892440f82352360af11123923823b11623b0002442db2440000db0160dc08008000009a0a309c09f09f0001091ca1cb09f19219116d2cb09f0000a51091090001091991090001991f20a62e91cc1990001be2e91991f31f416e0f20a81990001cd1ce1cc2ea0e31f51d72f00e61da1e40e71be0002e91f31f40f22ea0a801c0151cf0a00f519220a2dd1791be1702550f92350af28a1990d41eb17f0c51191181b228b2130970980b229d27727827313214327422119900013f13e27822114a27800027527713f2770000d20d617f28a00029e29d13f29d0000fc0fb28a0b00b121a28b2a314a28b00028a2890b428a0000b00b12132130002532552541192550001091cc1b516e0a01922301090001ba1941950d119c19d0d419f0d52300171eb16a1790c50f923d23000023d2541f51f60f520a23d0000af11923d2550c20c11cf1b71e00f50e20771d41d92680b00b126921a21710613b0fd09129914523d0000970980b228c0b528229d0fd0fc,
0xa1f11b42f009200025d08e09225d0000921f41f61b90a21940d119c0c50f82441d11d20e50e21e109200006e1f200f0921ff0f60c71fb04f18805709200004700f06f00f0000f51f51b70a219416f0d119c19d0c50c30c41020f804f1040662430d52e50af0370c61031d20e62442db2421e817417626f1180970980b214e0fb09222012512729209200009213f29529414a09200009229309114509200027d27f14e14e0001d21d10e41d20000e614d21f1e811c22214e12e29514e0000b00b121a0952140960fd0fb22c26f26f00029328f09213d29509200027d27f21f2f90b916826314d00014d14a21f2802931420fd2a121f00013f13e27d27d00016816116722a16800025d1f31f41f20f22f001c20a0f525d00023b2ec1f51f620a0f20f52f20f71ff20418b0852390d91e60d71dc09c0c50f82432db2420af10c25d11825d0000c52340c500009c02318802b0d517e1a80d109c0000d001e17e09c0001e61e80e51e60000d90d81e80d90001db1da0d82390001cd1ce16f0e31d7,
0x6e10e2cb08e1be2f02e91f50a80f20a80001a419617b0d50d11ae0d60d41891b019c23c0f91fb25505710e0001ca1cb09216d16d00010e16d1a41961920d50d11ae0d60d41891b019c23c10525d2cc1ce1b92ce1e80c00be1da1e00e41d301e17b0f91fb1f305725500f02203611a2591301110662a425c0970980b229228226a29e2181400af22725611616d0000fd0fc26a26a0000b529c0fd13129229200010725625a11411a00025925811111010811d2a425c03e09711a0b40981490b529c0fd0fc13027d28f1300000370360f603600002206f0360220001ff17e0f60220360570000f217e0f525500f1fb0000b00b104e2a42970fd2a400021829c29e1482180000c801e0c703701e00008e0f82431072421d11d21b70c81b90e50e21e125d0002cb16d16d00025d16d16d00010e2cb2cc1961ce2381f51f617b0c810e00016d25d1a41960d50d11ae0d60d41891b019c23c0f82431072421d21cd2381f51f617b0c810e0002f02ec1f223800023611123823710e11723c23c000,
0x1e11ab0a62cc1be1b817108e1710001be1a71be0001cc1d41ab0e60e81de1dd0bf1a71b817108e1ab0002e92ea1f31a70000c20c10bf1a70bf0001712dd1aa1710002441cc1ab1701f41f60a82e91e11d42852dd1a41961921ac0d50d12331ae0d60d41891b019c17323c2e00e61151020771b713724a2ae0af1071082471e32160b00b121a21909522c0961920000970980b229d28c0fd21628e1482160002fa03e2450b90b411401804e0fd0972600fe1002ae2c02bf1652ae0001d51e00e713700016a1aa2cd1940d10c219c19d1b70c50d41020f904f2572540c10f51eb0af1d91e017f0771192692cf0f30971890980b228c29d0b50fc28228528613728500006e10e17017000017016a2cd1941790d119c0c50d40f904f0d504b1f520a03f0f517000025504b04b0002e91f31792ea0f22cd17001c0d10f520a28a17f2551890d40f919e23c0d51b01700001f41b92e90a80000a62442440000a81f62f01b92cc08e2332dd2441a41960d50d11ae0d41731e12440000e30e50e21e11e1,
0xc21c61d70e70e61e41740d60d41891880d51b017723c0f810525225125011b16800008e1d01aa1ce0a819d0e41c91df2c41800bd1880d50bb19819c04b16817a0d618923c1020f92d51680001ea0f205417e0f51680001f50360572551b500f2d511a25911111025c0b32fa03e2560b90b404e11609728c0980b514911d2581680662632822d50000af10825806621909621828c0b30b30000b00b104e0950aa0960960000b52180b021a2191452190000970980b221828226a2180001ae2d51b517f1f504b0fa0f92352360af23223111704b0000f217f17e0f517f0000bb0d01a80bb00018819e0d01880001b00d50d304f19e0d417a1ea0f21801800001ad1b01af0d61b00001c61c72d41df0e61d40f02d317a0d12d219d19819e2d119d0000e81d40f017a0d12d42d31b01a00d50d419e2d40002d32d51a42d30001ea0f20751bb0850f518b0f00001e10f01aa1c61c71ea0e70bf1d51e22d52d60e81830751aa0001d01e11c60e70bf1e41e20e81d000016d0a517116d0001921d01cf,
0x16c18c2c516c0001841850ce1850001680cc0ce0c91881a61680001871861681680000ce0cd1b00ce0001f32c42ea2c40001c91c71e60e81c70000b60972f60940b60000d12e32e300029a1882e30d51b02e30000d404f0d51ae0c51020f81041031e11c61c71740e70e60e81d71dd1771a72c428c0b00b12f60950b614a0fb11f04e21e13929a0cf29a0000cf1410cf00010f11224d0af11303e04e04e00027927a27b14a14a0000970980b228e28c0fb0b513e28c0001f42c42c40001ce0a81a706e0c801e1f21f51891030a22501e81741760e412421b09728c0980b21030000b00b110513c13b21b13811e08221b0000b512413e0b01052791451240000970980b228e12c28608213e13e00028d28e13f28e0000fb12412312911f29012400012312501f1230000b027b11e11f21b1050000e60e81df25000018819819c0d52511ce0a806e0c81f200f1f52e30a21ae2e30001e11c61730e70e61d61761e40d618917723c0f810525225125011b2510001682ea1a717a1ce1cc25e0d11e1,
0x17a0da0db0770670d80d720310a0f90c51730d00d31a80d30000d11730d40c50f81040f92540af24c24d24f11624d0000cc1a41960d51ae1770d61770000cc2c41a71682e31941960a21f51f60e90e90000cc0a51a70fd26c26c0001e60e60e82501e71e10e71d91e70000d60d219b18e1212950a51cc0d20001cb1d20e61e61db0e41d31bc0fb29528f29014c2950002ca2c91a51ae0d51bc0001741da0c01db0001e61db1e60002c50fb28e1cc1cc0001bc1a71be1cc0a61cc0000cc16a2d82d91f51f32d71950d51ae1bc07d0a61b51bc0000871bf0220e41bc1bc00019018f0d218f0000cc0ce0c91a219e1a60d00cc00017118518d18c2c50fb16a26c26c00009f18718617117100027f1f31f40f200e0150f51bb02a23923900018718627f1941960a217a0dc08e0fd0751d02d30190462d61830f52a21bb29f2a014c27f0000dc0190460161d72ec2ed1e40dc0000d11a02d30fb1740d419e19c1980d527d27e25127f12e27f0001d02d32d30001b01a00d50d41881a000018509e18d,
0x17a0220d100e1a02550fa0f92352360c50af19c2312321171a00000672ec1942022ec0000672ec1f40150f21940001e11c60e00e71941c60000cc07519425e0d10c21a019c0d404f1db0d50e60e81ae0e91dd2e300a24d1940000cc2511961f216817a00a1730c10bf1881e21d50c50e80f90dc0750190f51bb2170b00b228e12b0750000b60980b121714a0fc2170000b60fd12b0982170b112b0000cc0b012b29f23913f12b0000db0dc1f40dc00008e1770db1e40e60e80da1dd0770d80d720310a0f90c51881730d50d01a81730000d10c21a025125100025104f1880d42510000d52510d41ae1db1f20e60e81681d71dd00a24d2510000cc0a30a51711710000cc1f22dd19400a0d11a019c0d404f1d92501db0e41df0dd0bc16d2e32e30000cc1e10c21db0e61d90e016d2e31d90001f51f61f120a2ea1ea0f50f708518b1ea0002dd0a21f21f20000cc16808e17a1f10670db0770870f71770000cc0e60e82501dd1e10df1d71d90e726c16c09f1871860bf0e900a1f11772dd08e24d,
0x16a2d82d90c71f30360220541ff2d70c619319c1a90d41db1ae22c0980b227d0d20fb12113f28f19300027127d27d0000b00b10cf2410fd0fb27013b22c05622c0002142960f822c23f21a2411122410000b60b40cf2972880fb0cf0000cc0b61f51f620a2d80f20f50f717b01c1ff17e18b2040d408518219b26c0980b12a60b40cf2972880fb19b0002862ab2a613b13a2aa2a60002a62a71462a60002ac2ab13b2ab0000fc0aa2862801342860000822870aa1470aa00013314b28108228314f0820000b00b229d0fc27127d26c0000cc1ea2ec18918516c18d18c2c50a516a2ad0b72f60b00b228e26c1890000b62b42ad2b52b31652ad0000b60fe1002ad2ad0000b62b42b00fe2b40002401120ad23f11b23f00023e24011b2400000cc09f1711871861891890000df0dd0e01dc0e00001ce2ec1b91891890000cc1682e31a41960d501e1ae1890d61890000cc16808e00a17810e1a00f200e0f52551bb02a0fa0f90f62352360c50af1111880d51b00bb18123219c2371171680000cc,
0xd40d619b19c2ec19a16a19c0000cc09f18616d1e50002501e51ce0e41ce0001891ca1c41d20920e40e40000cc0e409f18718616d0e40000cc0b618518d18c18f1932ca2c91a41a50d50c01bc0d11da0d619c0e41a319a0be17b2ec1b91181fb1f303602205725517d00f1200b00b12f60b72af0ff1501512be0ba1640330662c01662c322d15822925a2561160e40000af11b22922b1122290000660fd1532f92fa0b40af2120660000b61521532c11530000fd0fc26a26b1350fd0000b61601642c32c216315a0631640000b62b12af2b01652af0000b60cc0980b227d1201221210fc2a81200000fa0f92db2422431180af23a1180001fb0572a825500f2a80000f51f303629c26113f1462a82a912e1452942a80000b628f12629e1482a912d1442aa15d0b92612630ff2b12af1652610000b62f91282a126226126315d15c15b26615d0000b60b70b82b915410015607e26216226200006615e0b92f91281262a11260000b62612630ff15e2b115e0000cc0b61720d118e0d519b2ec1b9,
0x1a40c00000a108e1b72d808e00009d1e71ce1e70000a109d0a40a400009d0a10a100009909d18509d0000a10a41ce1ce0000cc1ce1e116c18709f18d18c0e61d40e71ce0000e61d11d70a52c51a708e2ad0b72f60b00b20d328e0e60001da0e71e41e51d716f25e0921d32d70800e70000cc18518718616d1870000cc09f18d18c18f2d72d70001f31b60800800002d70fe2d70000b60cc0b51972ca1660b70b80b92f42b90fe15703d1740d40d61a60fe0000b60d10c218e1740d61660b70b80b92f62f42b92f90b00b215715527d0fb1221210fc26429c14c0b529b0b50000b62af0fe0ff2be0ba0741661630631660002ba0742bc15f0740000cc19525e25e0000cc0a51712c40a618518d18c1be2c516f16a2d716f0000cc1e51d11ea0a51712ec2c419c1850ec1e50000cc1c416c1ea09f1871861c616c0000cc1e51ea0a51712ec2c419c1850ec1e50000cc0921d319c18719519709f2c718d18c1e516a2d82d71f31e50002380801f51e50000cc1e518518d18c18f0c20d118e1740d5,
0xe01c80a31c71c70000e00a31c81c80001e70e00e00001e70a109d0a40a30a30001e718f1e70000cc0a109d0a41cf1cd1c518709f18d18c18f1ff1e30f318f0000a41b41f10f31f51f32f10f30000f32d80f300009d0a10a41f10a52381ca1f10000a12d82f62d80000a10b72f60b00b229d0fc27127213f2f60000b72c61600ff0b70000a11b71b408e2d82c726c1b400026c0f326c0000f70f20f30870f30000a10b626c0b72f626c00009d0cc1a418e2c70d11952c700009d0b61601000ff2b12b01691652b70b60000a10b62bf2c01651601691592bb1600000540f50f718b0850f70000b62b12b01602c60000a409d0cc2c61ca0921ff08e2ca0c01a41971e00d50be1ae1a90d61ff00009d0a10a42381f51f620a0f50f71ff18b2040850d80d71e01ff0000a409d0a10a52c608e2e905f1f31f40150f22c60000a409d0a11b40a51b400009d2ca0c0]

theorem tm_85b : ∀ v, v < 24 → (Tm 0x85b).testBit v = true → v < 4 ∨ (7 ≤ v ∧ (0x85b : Nat).testBit (v - 7) = true) := by decide
theorem rm_85b : ∀ v, v < 24 → (Rm 0x85b).testBit v = true → 4 ≤ v ∧ ¬ (7 ≤ v ∧ (0x85b : Nat).testBit (v - 7) = true) := by decide
def desc_85b : descOK 0x85b d_0x85b_d3 d_0x85b_d4r d_0x85b_d4k d_0x85b_d5 d_0x85b_dg = true := by decide +kernel
def cert_85b : checkRef 12 12 4095 255 1097 59 (fullMask d_0x85b_fmask d_0x85b_d3 d_0x85b_d4r d_0x85b_d4k d_0x85b_d5 d_0x85b_dg) (inputs4 d_0x85b_d3 d_0x85b_d4r d_0x85b_d4k d_0x85b_d5 d_0x85b_dg) d_0x85b_chunks = true := by
  decide +kernel

-- params: depth 12 tokBits 12 tokMask 4095 perChunkM1 255 steps 1868 chainFuel 67 nfixed 1179
def d_0x49b_fmask : Nat := 0x800000000000000080008082f000000000000000000000000000000000000001000000000000000100010105e000000000000000000000000000000000000000000020000000200000002022c00000000000000000000000000000000000000000000000000000008000008881247fffffffffffffffffffffffffffff7fffff
def d_0x49b_d3 : List Nat := [0x7,0xb,0xd,0x182,0x882,0x4402,0x184,0x884,0x504,0x20104,0xc04,0x4404,0x888,0x508,0x20108,0xc08,0x4408]
def d_0x49b_d4r : List Nat := [0x41030,0x12030,0x42030,0x102030,0x108030,0x408030,0x410030,0x240030,0x840030,0x480030,0x401050,0x12050,0x82050,0x102050,0x108050,0x208050,0x408050,0x210050,0x410050,0x240050,0x840050,0x9210,0x81210,0x801210,0x108210,0x208210,0x210210,0x810210,0x900210,0x49010,0x409010,0x841010,0x481010,0x92010,0x812010,0x842010,0x902010,0x248010,0x490010,0x100260,0x41060,0x401060,0x42060,0x82060,0x102060,0x108060,0x208060,0x408060,0x410060,0x240060,0x480060,0x9220,0x81220,0x801220,0x108220,0x90220,0x210220,0x810220,0x49020,0x409020,0x841020,0x481020,0x92020,0x812020,0x842020,0x902020,0x248020,0x490020,0x9240,0x81240,0x801240,0x108240,0x208240,0x90240,0x210240,0x810240,0x900240,0x49040,0x409040,0x841040,0x481040,0x92040,0x812040,0x842040,0x902040,0x248040,0x490040]
def d_0x49b_d4k : List Nat := [0x33,0x53,0x63,0x35,0x55,0x39,0x59,0x69,0x71,0x292,0x8092,0x10092,0x100092,0x800092,0x612,0x20212,0x1412,0x11012,0x201012,0x30012,0x50012,0x220012,0xc0012,0xa00012,0x20222,0x44022,0x30022,0x2242,0x5042,0xa042,0x44042,0x804042,0x88042,0x30042,0xa0042,0x220042,0x180042,0x400282,0x18082,0x808082,0x110082,0x500082,0xc00082,0x40602,0x22202,0x60202,0xc0402,0x7002,0x15002,0xe002,0x406002,0x2a002,0x222002,0x602002,0x54002,0x444002,0xa8002,0x70002,0xe0002,0x2a0002,0x1c0002,0x10094,0x800094,0xa14,0x20214,0x800414,0x11014,0x201014,0x30014,0x220014,0xa00014,0x2244,0x5044,0xa044,0x202044,0x44044,0x804044,0x50044,0xc0044,0x280044,0x400284,0x500084,0xc00084,0x2a04,0x22204,0x60204,0x880404,0x3804,0x101804,0xa804,0x180804,0x7004,0x203004,0x15004,0x111004,0xe004,0x406004,0x2a004,0x222004,0x602004,0x1c004,0x80c004,0x54004,0x444004,0xc04004,0x38004,0xa8004,0x70004,0xe0004,0x2a0004,0x1c0004,0x540004,0x380004,0x700004,0x1118,0xa18,0x20218,0x1418,0x1818,0x8818,0x11018,0x201018,0x44018,0x88018,0x30018,0x50018,0x220018,0xc0018,0xa00018,0x328,0x10128,0x800128,0x8828,0x100828,0x5028,0x44028,0x804028,0x30028,0x220028,0x500028,0xa48,0x400248,0x1848,0x8848,0x80848,0x5048,0x201048,0x44048,0x804048,0x30048,0x220048,0xc0048,0x180048,0x880048,0x500048,0xc00048,0xc00088,0x2a08,0x22208,0x60208,0xc0408,0x880408,0x3808,0x101808,0xa808,0x88808,0x180808,0x7008,0x15008,0x111008,0xe008,0x406008,0x2a008,0x222008,0x602008,0x1c008,0x80c008,0x54008,0x444008,0xc04008,0x38008,0xa8008,0x70008,0xe0008,0x2a0008,0x540008,0xa80008,0x700008,0xe00008,0x2b0,0x100b0,0x8000b0,0x330,0x630,0xa30,0x2230,0x40230,0x400230,0x11030,0x101030,0x804030,0x18030,0x88030,0x808030,0x110030,0x180030,0x880030,0xc00030,0x2d0,0x100d0,0x8000d0,0x350,0x650,0xa50,0x2250,0x40250,0x400250,0x1450,0x1850,0x3050,0x11050,0x101050,0x201050,0x18050,0x88050,0x808050,0x50050,0x110050,0xc0050,0x180050,0x880050,0xa00050,0x390,0xa90,0x400290,0x100890,0x18090,0x808090,0xc00090,0x710,0x20310,0x800510,0x11110,0x201110,0xe10,0x40610,0x2a10,0x22210,0x402210,0x60210,0x440210,0x1c10,0xc0410,0x880410,0xa810,0x88810,0x7010,0x203010,0x15010,0x111010,0x301010,0xe010,0x406010,0x80c010,0x54010,0xc04010,0x38010,0xa8010,0x888010,0x2a0010,0x1c0010,0x380010,0xa80010,0xe00010,0x360,0x660,0xa60,0x2260,0x40260,0x400260,0x1460,0x800460,0x1860,0x8860,0x100860,0x3060,0x11060,0x18060,0x88060,0x808060,0x30060,0x110060,0x880060,0xa00060,0xc00060,0xaa0,0x4002a0,0x88a0,0x1008a0,0x180a0,0x1100a0,0xc000a0,0x720,0x20320,0x800520,0x11120,0x201120,0xa00120,0xe20,0x40620,0x2a20,0x22220,0x402220,0x60220,0x440220,0x5420,0x804420,0x880420,0x101820,0xa820,0x88820,0x180820,0x7020,0x203020,0x15020,0x111020,0x301020,0xe020,0x406020,0x222020,0x80c020,0x54020,0x444020,0xc04020,0x38020,0xa8020,0x888020,0x150020,0x2a0020,0x1c0020,0x380020,0xa80020,0xe00020,0x740,0x20340,0x800540,0x11140,0x201140,0x30140,0x220140,0xa00140,0xe40,0x40640,0x2a40,0x22240,0x402240,0x60240,0x440240,0x1c40,0xc0440,0x880440,0x3840,0x101840,0xa840,0x88840,0x180840,0x7040,0x203040,0x15040,0x111040,0x301040,0xe040,0x406040,0x2a040,0x222040,0x602040,0x1c040,0x80c040,0x54040,0xc04040,0x38040,0xa8040,0x888040,0x70040,0x150040,0xe0040,0x2a0040,0x1c0040,0x540040,0x380040,0xa80040,0x700040,0xe00040]
def d_0x49b_d5 : List Nat := [0x11e,0x14e,0x44e,0x1004e,0x210e,0x810e,0x4010e,0x8010e,0x10010e,0x40010e,0x820e,0x1020e,0x20020e,0x80020e,0x240e,0x1040e,0x20040e,0x40040e,0x41000e,0x916,0x40116,0x400116,0x946,0x40906,0x400906,0x102106,0x108106,0x480106,0x9206,0x801206,0x108206,0x208206,0x90206,0x210206,0x810206,0x12406,0x102406,0x408406,0x410406,0x210806,0x810806,0x240806,0x841006,0x92006,0x812006,0x43a,0x91a,0x4011a,0x94a,0x10014a,0x80104a,0x4090a,0x40090a,0x4210a,0x8210a,0x4810a,0x10810a,0x40810a,0x48010a,0x920a,0x8120a,0x10820a,0x20820a,0x9020a,0x21020a,0x81020a,0x90020a,0x1240a,0x10840a,0x20840a,0x40840a,0x41040a,0x21080a,0x81080a,0x84100a,0x952,0x4912,0x40912,0x400912,0x42112,0x82112,0x102112,0x84112,0x104112,0x48112,0x108112,0x408112,0x480112,0x410412,0x120412,0x420412,0x210812,0x810812,0x420812,0x820812,0x840812,0x124012,0x4922,0x40922,0x400922,0x42122,0x102122,0x104122,0x108122,0x408122,0x480122,0x102422,0x108422,0x408422,0x410422,0x420422,0x204822,0x810822,0x820822,0x840822,0x124022,0x4942,0x40942,0x400942,0x42142,0x82142,0x102142,0x84142,0x104142,0x108142,0x408142,0x480142,0x12442,0x102442,0x108442,0x408442,0x410442,0x120442,0x210842,0x810842,0x820842,0x421042,0x821042,0x920042,0x4cc,0x400cc,0x248c,0x20048c,0x4108c,0x8108c,0x4208c,0x8208c,0x24008c,0x4210c,0x8210c,0x10210c,0x4810c,0x10810c,0x48010c,0x920c,0x8120c,0x10820c,0x20820c,0x9020c,0x21020c,0x81020c,0x1240c,0x40840c,0x4900c,0x84100c,0x84200c,0x2494,0x20494,0x42094,0x82094,0x24094,0x240094,0x4914,0x40914,0x400914,0x42114,0x82114,0x102114,0x84114,0x104114,0x48114,0x408114,0x480114,0x24814,0x420814,0x124014,0x4164,0x40164,0x400164,0x204c4,0x240c4,0x840c4,0x2040c4,0x4944,0x40944,0x82144,0x84144,0x104144,0x12444,0x102444,0x108444,0x208444,0x408444,0x410444,0x120444,0x20b8,0x40b8,0x400b8,0x2000b8,0x4138,0x400138,0x4d8,0x40d8,0x4158,0x400158,0x400458,0x2498,0x20498,0x200498,0x81098,0x42098,0x82098,0x24098,0x84098,0x204098,0x240098,0x4918,0x40918,0x400918,0x42118,0x82118,0x102118,0x84118,0x104118,0x48118,0x108118,0x408118,0x480118,0x120418,0x420418,0x204818,0x210818,0x240818,0x840818,0x4e8,0x400e8,0x4168,0x40168,0x24a8,0x204a8,0x2004a8,0x210a8,0x410a8,0x810a8,0x420a8,0x820a8,0x240a8,0x840a8,0x2040a8,0x2400a8,0x42128,0x104128,0x48128,0x480128,0x108428,0x204828,0x24c8,0x204c8,0x2004c8,0x210c8,0x810c8,0x420c8,0x820c8,0x240c8,0x840c8,0x2040c8,0x2400c8,0x4948,0x400948,0x84148,0x104148,0x48148,0x108148,0x408148,0x480148,0x12448,0x102448,0x108448,0x208448,0x408448,0x410448,0x810848,0x24b0,0x204b0,0x2004b0,0x420b0,0x240b0,0x2400b0,0x4930,0x40930,0x400930,0x42130,0x82130,0x102130,0x104130,0x480130,0x420430,0x24830,0x204830,0x420830,0x820830,0x124030,0x24d0,0x204d0,0x2004d0,0x240d0,0x840d0,0x2040d0,0x4950,0x40950,0x400950,0x102150,0x84150,0x104150,0x120450,0x420450,0x24850,0x124050,0x24e0,0x204e0,0x2004e0,0x210e0,0x420e0,0x820e0,0x240e0,0x840e0,0x2040e0,0x2400e0,0x4960,0x40960,0x400960,0x102160,0x84160,0x104160,0x48160,0x408460,0x420860,0x820860]
def d_0x49b_dg : List Nat := [0x1024d0c,0x2004d8a,0x3024c86,0x3024986,0x3024586,0x3020d86,0x3004d86,0x702440f,0xb02410f,0xe02098d,0xe02098b,0xe020987,0x11004c8d,0x11004c8b,0x11004c87]
def d_0x49b_chunks : List Nat := [
0x3f0630660e50e500005407e0850e40e400003d07e0830e30e300002a07e0810e20e200002a04804b0e10e100004706e0750e00e000003c07d0830df0df00002106e0710de0de00002103c03f0dd0dd00005007a0850dc0dc00002607a0810db0db00002605d0640da0da00001e05d0630d90d900001e0500560d80d800000d07a07d0d70d700000d0440470d60d600000d01e0210d50d50000830d40d40000660d30d30000720d20d20000640d10d10000710d00d00000630cf0cf0000560ce0ce0000540cd0cd0000480cc0cc00002a0cb0cb00006e0ca0ca0000750c90c90000830c80c80000660c70c70000720c60c60000710c50c50000560c40c40000540c30c300003d0c20c200002a0c10c100003c0c00c00000180bf0bf00000a0be0be00002e0bd0bd0000050bc0bc0000070bb0bb0000180ba0ba00000a0b90b900002e0b80b80000050b70b70000070b60b60000010b50b50000180b40b40000070b30b30000010b20b200008908a0b10b100008808a0b00b00000880890af0af,
0x8511411400003d07e08311311300002a07e08111211200002a04804b11111100004706e07511011000003c07d08310f10f00002106e07110e10e00002103c03f10d10d00005007a08510c10c00002607a08110b10b00002605d06410a10a00002604404b10910900001e05d06310810800001e05005610710700000d07a07d10610600000d04404710510500000d01e02110410400004b07207510310300003f06306610210200005407e08510110100003d07e08310010000002a07e0810ff0ff00002a04804b0fe0fe00004706e0750fd0fd00003c07d0830fc0fc00002106e0710fb0fb00002103c03f0fa0fa00002607a0810f90f900002605d0640f80f800002604404b0f70f700001e0500560f60f600000d07a07d0f50f500000d0440470f40f400000d01e0210f30f30000750f20f20000660f10f10000720f00f00000710ef0ef0000630ee0ee0000560ed0ed0000540ec0ec0000480eb0eb00003d0ea0ea00006e0e90e900003c0e80e80000500e70e700004b0720750e60e6000,
0x2314814800001a02902b14714700001501a01b14614600003a04504d14514500002f03904114414400001202f03314314300000603903a14214200006907808714114100004e06907614014000002404e05713f13f00001c07808013e13e00001c02402c13d13d00000206906b13c13c00005a13b13b00006513a13a00004c13913900003613813800004a13713700007f13613600003e13513500002213413400001a13313300001213213200003613113100003e13013000002f12f12f00008612e12e00004d12d12d00006512c12c00004012b12b00003612a12a00006012912900002912812800000e12712700002f12612600000612512500007812412400004e12312300002412212200001c12112100000212012000008b08c08d11f08d00008a08c08d11e11e00008a08b08d11d11d00008a08b08c11c11c00008908b08d11b11b00008908b08c11a11a00008808c08d11911900008808b08d11811800008808b08c11711700004b07207511611600003f06306611511500005407e,
0x6517917900002203303517817800001b06f07017717700001b02202317617600002905305717517500001a02902b17417400001506006117317300001501a01b17217200004605205a17117100001402002217017000000f05205316f16f00000f01401516e16e00004507b08416d16d00002f03904116c16c00001202f03316b16b00000901201416a16a00006907808716916900004e06907616816800000206906b16716700006716616600004d16516500004016416400007f16316300003e16216200006116116100002216016000001a15f15f00001215e15e00008615d15d00006515c15c00003615b15b00006015a15a00002915915900007b15815800002f15715700000915615600007815515500002415415400004d05905a15315300004c06506715215200004104c04d15115100003604004115015000003504a04c14f14f00003e07007414e14e00002b03e04014d14d00006106f07714c14c00003306106514b14b00002203303514a14a00001b06f07014914900001b022,
0x761b11b10000841b01b000005a1af1af00004d1ae1ae0000651ad1ad0000361ac1ac00007f1ab1ab00003e1aa1aa0000601a91a900001a1a81a80000461a71a70000201a61a600000f1a51a500006b1a41a40000091a31a30000761a21a20000651a11a10000361a01a000007f19f19f00003e19e19e00001a19d19d00005219c19c00002019b19b00007919a19a00002519919900000319819800008619719700004d19619600006519519500004019419400003619319300004a19219200003e19119100006019019000002918f18f00002018e18e00000f18d18d00000e18c18c00002f18b18b00000918a18a00000c18918900006807607718818800005a06706818718700005907407618618600004d05905a18518500004c06506718418400004104c04d18318300003604004118218200003504a04c18118100002c03503618018000007007f08717f17f00003e07007417e17e00002b03e04017d17d00002307f08017c17c00002302b02c17b17b00006106f07717a17a000033061,
0x1e100002c1e01e000007f1df1df0000531de1de0000291dd1dd00006b1dc1dc0000391db1db0000121da1da0000091d91d90000061d81d80000031d71d70000781d61d60000241d51d50000021d41d40000770860871d31d30000680760771d21d20000670840861d11d10000590740761d01d000004c0650671cf1cf00004104c04d1ce1ce0000360400411cd1cd00003504a04c1cc1cc00002c0350361cb1cb00007007f0871ca1ca00003e0700741c91c900002b03e0401c81c800002307f0801c71c700002302b02c1c61c600006106f0771c51c50000330610651c41c40000220330351c31c300001b06f0701c21c200001b0220231c11c10000290530571c01c000001a02902b1bf1bf00001501a01b1be1be00004605205a1bd1bd00002004604a1bc1bc0000140200221bb1bb00000f0520531ba1ba00000f0140151b91b900004507b0841b81b800003a04504d1b71b700002f0390411b61b600001202f0331b51b50000090120141b41b40000690780871b31b30000871b21b2000,
0x1402002221521500004507b08421421400003a04504d21321300000a00e00f21221200003906b07421121100002f03904121021000001206b06f20f20f00001202f03320e20e00000901201420d20d00000603903a20c20c00000600900a20b20b00000c05c06020a20a00000c02502920920900000507907b20820800000302e02f20720700000300500620620600006907808720520500001c07808020420400001c02402c20320300000704e05220220200000206906b2012010000020070092002000000010020031ff1ff0000861fe1fe0000841fd1fd00005a1fc1fc00004d1fb1fb0000571fa1fa0000401f91f90000801f81f800004a1f71f700002c1f61f60000601f51f50000531f41f40000291f31f30000151f21f200000f1f11f100000e1f01f000006b1ef1ef0000391ee1ee0000121ed1ed0000091ec1ec0000061eb1eb0000031ea1ea0000781e91e90000241e81e80000021e71e70000871e61e60000841e51e500005a1e41e40000571e31e30000801e21e200004a1e1,
0x7b24724700000302e02f24624600000300500624524500006907808724424400002404e05724304e00001c02402c24224200000704e05224100700000701c02024024000000206906b23f00200000200700923e23e00008723d23d00008623c23c00008423b23b00005723a23a00003623923900008023823800004a23723700002c23623600002923523500001523423400005223323300002023223200000f23123100007b23023000000e22f22f00006b22e22e00003922d22d00001222c22c00000922b22b00000622a22a00000322922900007708608722822800006708408622722700005a06706822622600004d05905a22522500004c06506722422400004a08008422322300003504a04c22222200002c03503622122100007007f08722022000002b03e04021f21f00002307f08021e21e00001b06f07021d21d00001b02202321c21c00005306006821b21b00002905305721a21a00001a02902b21921900001506006121821800001501a01b21721700002004604a216216000,
0x27200000c02502927127100000507907b27000500000302e02f26f26f00000300500626e26e00007708608726d26d00006708408626c26c00005a06706826b26b00004d05905a26a26a00004c06506726926900004005705926826800004a08008426726700003504a04c26626600002c03503626526500007007f08726426400003e07007426326300002b03e04026226200002307f08026126100003306106526026000001b06f07025f25f00001b02202325e25e00005306006825d25d00002905305725c25c00001a02902b25b25b00001506006125a25a00001501a01b25925900004605205a25825800002004604a25725700001402002225625600000f05205325525500004507b08425425400001807b07f25301800000e01801a25225200003906b07425125100002f03904125025000001206b06f24f24f00001202f03324e24e00000901201424d24d00000603903a24c24c00000600900a24b24b00005c07908624a24a00000c05c06024924900000c025029248248000005079,
0x5a06706829c29c00005907407629b07400004d05905a29a04d00004c06506729906500004104c04d29829800004005705929729700003604004129629600004a08008429504a00003504a04c29403500002c03503629302c00007007f08729207f00002b03e04029103e00002307f08029029000002302b02c28f28f00006106f07728e06f00003306106528d28d00002203303528c28c00001b06f07028b01b00001b02202328a28a00005306006828905300002905305728802900001a02902b28728700001506006128601500001501a01b28528500004605205a28404600002004604a28328300001402002228228200000f05205328100f00000f01401528028000004507b08427f04500003a04504d27e03a00000a00e00f27d00e00003906b07427c27c00002f03904127b27b00001206b06f27a27a00001202f03327927900000901201427827800000603903a27727700000600900a27627600005c07908627527500002e05c06527402e00002502e03627302500000c05c060272,
0x2702a2c32c30000af02607a0812c22c20000af02605d0642c12c10000af02604404b2c02c00000af01e05d0632bf2bf0000af01e0500562be2be0000af00d07a07d2bd2bd0000af00d01e0212bc2bc0000af04306a0752bb2bb0000af01d04f0562ba2ba0000af01104f0542b92b90000af00806a06d2b82b80000af00803803b2b72b70000af0082b62b60000af06a2b52b50000af0382b42b40000af0082b32b30000af0b00b10722b22b20000af0b00b106c2b12b10000af0b00b105e2b02b00000af0b00b10272af2af0000af0b00b10132ae2ae0000af0b00b107a2ad2ad0000af0b00b105d2ac2ac0000af0b00b10262ab2ab0000af0b00b101e2aa2aa0000af0b00b106a2a92a90000af0b00b104f2a82a80000af0b00b10432a72a70000af0b00b10382a62a60000af0b00b101d2a52a50000af0b00b10112a42a40000af0b00b12a32a30000af0b00b12a22a20000af0b00b12a12a10000af0b00b12a02a000007708608729f08600006807607729e07600006708408629d084000,
0xb002807c0812e92e90000b002805f0642e82e80000b002706c0722e72e70000b001f06c0712e62e60000b001f05e0632e52e50000b001f0510562e42e40000b001302702a2e32e30000b005007a0852e22e20000b002607a0812e12e10000b002605d0642e02e00000b002604404b2df2df0000b001e05d0632de2de0000b001e0500562dd2dd0000b000d0440472dc2dc0000b000d01e0212db2db0000b004306a0752da2da0000b001d06a0712d92d90000b001d04f0562d82d80000b001d03803f2d72d70000b00110430482d62d60000b001103803d2d52d50000b000806a06d2d42d40000b000803803b2d32d30000b007d2d22d20000b004f2d12d10000b00082d02d00000b00382cf2cf0000b00082ce2ce0000b02cd2cd0000af02a07e0812cc2cc0000af02a04804b2cb2cb0000af03c07d0832ca2ca0000af03b05f0662c92c90000af02807c0812c82c80000af02805f0642c72c70000af02706c0722c62c60000af01f06c0712c52c50000af0130510542c42c40000af013,
0x801701931431400003405505831331300003b07c08331231200003107c08231131100002807c08131031000001905f06230f30f00003006c07330e30e00002706c07230d30d00001f06c07130c30c00001f05105630b30b00001305105430a30a00004306a07530930900001d06a07130830800001d04f05630730700001704f05530630600001104f05430530500001103803d30430400000806a06d30330300000803803b30230200000801701930130100003405505830030000003b07c0832ff2ff00003107c0822fe2fe00003106d0732fd2fd00002807c0812fc2fc00002805f0642fb2fb00003006c0732fa2fa0000300510582f92f900002706c0722f82f800004306a0752f72f700001d06a0712f62f600001d04f0562f52f500001d03803f2f42f400001704f0552f32f30000170430492f22f200001104f0542f12f10000110430482f02f000001103803d2ef2ef00000806a06d2ee2ee00000803803b2ed2ed0000080170192ec2ec0000082eb2eb0000b003c07d0832ea2ea,
0x1e0000b101e05005633c33c0000b100d04404733b33b0000b100d01e02133a33a0000b104306a0753393390000b101d04f0563383380000b101d03803f3373370000b101104f0543363360000b10110430483353350000b101103803d3343340000b103705b0663333330000b10100420483323320000b101003703d3313310000b100b0420473303300000b100b03703c32f32f0000b100405b05e32e32e0000b100401001332d32d0000b103732c32c0000b100432b32b00005808208532a08500003207d08232932900003206e07332806e00003107c08232732700002807c08132632600002805f06432532500003005105832432400002706c07232332300001f06c07132232200001f05105632132100001305105432032000001302702a31f31f00004306a07531e31e00001d06a07131d31d00001d04f05631c31c00001704f05531b31b00001704304931a31a00001104f05431931900001104304831831800001103803d31731700000806a06d31631600000803803b315315000,
0x36736700001302702a36636600001704f05536536500001704304936436400001104304836336300000803803b36236200000801701936136100001605b06236036000001604204935f35f00001602d03435e35e00000402d03035d35d00006a35c35c00003835b35b00001735a35a00003405505835935900003106d07335835800001903103435735700004306a07535635600001d06a07135535500001d03803f35435400001704f05535335300001704304935235200001104f05435135100001104304835035000001103803d34f34f00000806a06d34e34e00000803803b34d34d00000801701934c34c00003705b06634b34b00001602d03434a34a00001004204834934900001003703d34834800000402d0303473470000040100133463460000b103d07e08334507e0000b103c07d08334407d0000b102103c03f3433430000b101f06c0713423420000b101302702a3413410000b102607a0813403400000b102605d06433f05d0000b102604404b33e33e0000b101e05d06333d,
0x39639600003739539500000439439400003b07c08339308300003b05f06639239200002805f06439106400001905f06239039000003006c07338f38f00003005105838e38e00004306a07538d38d00001d06a07138c38c00001d04f05638b38b00001d03803f38a38a00001704f05538938900001704304938838800001104f05438738700001104304838638600001103803d38538500000806a06d38438400000803803b38338300000801701938238200003705b06638138100001605b06238038000001604204937f37f00001602d03437e37e00001004204837d37d00001003703d37c37c00000b04204737b37b00000405b05e37a37a00000402d03037937900000401001337837800006c37737700006a37637600001737537500001637437400000437337300006a37237200001737137100005b37037000003736f36f00001636e36e00001036d36d00003005105836c36c00002706c07236b36b00001f06c07136a36a00001f05e06336936900001f051056368368000013051054,
0x6c0713c13c100001f05e0633c006300001f0510563bf0560000130510543be3be00001302702a3bd3bd00004306a0753bc3bc00001d06a0713bb3bb00001d04f0563ba3ba00001d03803f3b93b900001704f0553b83b80000170430493b73b700000806a06d3b63b60000080170193b53b500003705b0663b43b400001605b0623b33b30000160420493b23b200001602d0343b13b10000100420483b03b000001003703d3af3af00000b0420473ae3ae00000b02d0323ad3ad00000405b05e3ac3ac00000402d0303ab3ab0000040100133aa3aa00001905f0623a93a900001f0510563a83a800004306a0753a73a700001d03803f3a63a600001704f0553a53a500001103803d3a43a400003705b0663a33a300001605b0623a23a20000160420493a13a100001602d0343a03a000001004204839f39f00001003703d39e39e00000b04204739d39d00000b03703c39c03c00000b02d03239b39b00000405b05e39a39a00000402d030399399000004010013398398000038397397000017,
0x3ec03d00000b02d0323eb03200000405b05e3ea05e00000402d0303e93e90000040100133e83e80000340550583e73e70000190310343e63e600003006c0733e53e50000300510583e405100001704f0553e33e30000170430493e23e200001104f0543e13e100000806a06d3e03e000000803803b3df3df0000080170193de3de00001605b0623dd3dd0000160420493dc3dc00001602d0343db3db00000405b05e3da3da00000402d0303d93d90000040100133d83d80000340550583d73d700003107c0823d63d600003106d0733d53d500001905f0623d405f0000190310343d33d300003006c0733d23d200004306a0753d107500001704f0553d03d000001104f0543cf3cf0000110430483ce3ce00001103803d3cd3cd00000806a06d3cc3cc00000803803b3cb3cb0000080170193ca3ca00003705b0663c93c900001602d0343c83c800001003703d3c73c700000405b05e3c63c600000402d0303c53c50000040100133c43c400002807c0813c33c300002706c0723c207200001f,
0x17717e07e07e0001c61bb3413410000b30bb09608f0b60960000920b30b30000920b20b20000924030920004030964030001b21b31ca1d33b31b300008d2380c502d00024a26c0fd10323525b3f603000010811527c03100023d24426426d06203400009102d03003103440a09100009102d03003103440940900009102d03003103440840800009001601701903440701900009001601701903440640600009001601701903440540500008f00801903140408f00008e00401602d4034030000b00b14024020000b00b14014010000b00b14004000000b00b13ff3ff0000b00b13fe3fe0000af0b13fd0af0000af0b03fc3fc00003107c0823fb07c00003106d0733fa06d00001f06c0713f906c00001d03803f3f801d00001704f0553f70550000170430493f63f600001104f0543f53f500000806a06d3f43f400000803803b3f303b0000080170193f23f200003705b0663f106600001605b0623f00620000160420493ef3ef00001602d0343ee3ee0000100420483ed3ed00001003703d,
0x7e17e17707d36617407e00034236b17b07e00007f0190ba1630631ab1aa1a807e36736a36b17b07f0003bd3be1c63c10631d206300017c16317f36a16300013613332313507f1ab1aa1a82ea07f0003bd1c61c81bf3c12ea1ca07f00001b07f11201b00028703e28700009232313f13d32132300031f32314932300014714613331f13300040540615f1620b428f1363222ca14613331f32200014e13532332200009213e14113632213600028a28510e28a00009213f14d13d1473212ca13628f0000961bb1c11c33fe36c00015f16207d36700036c36836717836800028f03e10d03e00009609709809a2d800016c1831822c03360000b32fc0db0e220d2fc0000b30b22b82c60b917a0000b21c22a417817a33c01e1d233c0000920b22a52d71780901bd2d81401532d92bb17e1864053361c22bb0000960b30b23322a71511453fc14d14e2d91c24050ba17e2c60900001ce1cd33e40a0001bc1cb33e1b20000e00e61f31d300011311501540300021d21f0e321d0000db0e220f0bb000,
0x2c90000b32c82c80000b32c72c70000b22ba2ba0000b22b92b90000b20b32b82b80000b20b32b72b70000b20b32b62b60000b22b52b50000b22b42b40000b20b32b32b30000b22a92a90000b22a82a80000b22a72a70000b22a62a60000b22a52a50000b22a42a40000b22a12a10000b22a02a000009214114100009214014000009213f13f00009213e13e00009213d13d00009213c13c0000921241240000921231230000921221220000921211210000921201200004090910bd0b833721d0000b833416b1792bf2bf0001c61c81bf3433430002200bb21d2200002873db3e620220200036836617b36a36918836900036636b17736600028728a28700001b28a11611204529008410e11504d07d28a0001330b44060190bf0ba1630631ab1aa1a836717407d17d17e36b07d0000631c11c23c10630002ea4054060ba1361333231631353221742ca17d17e36b1330001721743661740000bf2ea2ea00007f1c11be1c23c11ab1aa2ea0190ba16307e2ea0001361333232ea1352ea000367,
0x9632c32c00009632b32b0000b33273270000b33263260000b33253250000b231e31e0000b231d31d0000b231c31c0000b228731b31b0000b228731a31a0000b23193190000b23183180000b23173170000b20b33163160000b20b33153150000b20b32873143140000b33123120000b33113110000b33103100000b330f30f0000b23093090000b23083080000b23073070000b23063060000b23053050000b23043040000b20b33033030000b20b33023020000b20b33013010000b32ff2ff0000b32fe2fe0000b32fd2fd0000b32fb2fb0000b22f72f70000b22f62f60000b22f52f50000b22f42f40000b22f32f30000b22f22f20000b22f12f10000b22f02f00000b22ef2ef0000b20b32ee2ee0000b20b32ed2ed0000b20b32ec2ec0000b20b32eb2eb0000b32e92e90000b32e82e80000b22da2da0000b22d92d90000b22d72d70000b22d62d60000b22d52d50000b20b32d42d40000b20b32d32d30000b22d12d10000b20b32d02d00000b22cf2cf0000b20b32ce2ce0000b32c9,
0x2873dd3dd0002873dc3dc0002873db3db0002873b83b80002873b73b70002873b53b50000963b43b40000962873b33b30000962873b23b20000962873b13b10000963b03b00000963af3af0000963ae3ae0000963ad3ad0000963ac3ac0000963ab3ab0000963aa3aa0000963a33a30000963a23a20000963a13a10000963a03a000009639f39f00009639e39e00009639d39d00009603c03c00009639b39b00009639a39a00009639939900009639839800028739639600009639539500009639439400009638138100009638038000009637f37f00009637e37e00009637d37d00009637c37c00009637b37b00009637a37a00009637937900009637837800028737537500009628737437400009637337300009637037000009636f36f00009636e36e00009636d36d00028736536500028736436400028736136100028736036000028735f35f00028735e35e00028735a35a00009633333300009633233200009633133100009633033000009632f32f00009632e32e00009632d32d,
0x2d809b32d3412871c21973422a917c1412ad09b00017816e09b33b33a1bc09b00009518335635217e09500034f35417809500016c16b34f22100013c1264090910bd0b819515c35332e09916c16b15734f3530000980990990000b90ba2b840535315b15709805d1c61c819338a35300035335218618135435300017918415c35015c0002222210e12220002b82b717e0920001c41cf1953861950001441431262ef1260000b60b90970982872870001b41bb1b933a33b18109c00009932e36c1c538c2870002871b31b300028703003000028703403400009609c09600009609b09b00009609a09a0000960990990000960980980000960970970000b20920b30950b30000b20920940940000b20920930930000b308f08f0000964024020000964014010000964004000000963ff3ff0000963fe3fe0000b30b23fc3fc0002870550550002873f63f60002873f23f20002870620620002873ef3ef0002873ee3ee0002873e73e70002873e63e60002873e33e30002873e23e20002873de3de,
0x910bd19512c2f418b12a2e01cd1cb19338a35300035309b09b00009b4080910bd19512c2f412a18b2e01cd1cb19338a09b0001b61b518b38518b0002e02de1cb01e0002f215114f2f42f40002f22f02f71492f200014b15212c2f012c0000b809715c09515b15709801e09b18133e19505d3331cd09b00040940033e1c62ab13f13d12a2f533e0002a533713d1c82ab33e00033e09b09b00009b40009b0004003ff0be4000000bf09b2dd09b00019540a33333e0004094012ad2dd1c82a61511502c02dd0002ab33e13f1bd2dd2dd0001c605d33e1951bc40109b00018309b4050190bf0b401e01e00033c17801e1c605d33e1951bc40101e00001e2a51952ad40901e0003410b908f33233c1411401492a42b91c218638c3391bd2e22e41d12ad05d40919333c0002b818617c1c933c2bb14833c00038c2d913d2ad2ab40919317c0001c11bc33233200013d14f2c02ad0000af32e32d1951c11c21be40940109616f2872d913d14f2c03410001401492c42870000ba17e09932e195400401,
0x2fd2fa20b2fa0000b41424060192b70bf1c90ba0b62d42a909c17732d09c0002a621d1421c33852af2fd2fa20b16d00012009d0a609e0a705d3e23e33db29c04d0351152af0002a80982af33b0b90ba08f0190b416d1b221038a2c71582fa12009d0a609e0a705d3e23e33db29c04d03511515800011d11b1182a105d00033321d1c41783340af00018316d2a62c714d16d00009932e1c41cf38532d1900af32f33b18333b0001ce40a1cd18105d1c438619734016d09909a1712ba2af0b44060191c917f2a92af00013f13d2ba2ba00008f09a09a00017216e0af0af0000b608f2b81691682c713f13d2a82ba1bd1781813351c31b521040a2a80002c72c813e12e2f62c700013d2d714214d3fc21000021020e2070e32220dd0e521b2282240e621916722400009b0b50b612c13c1262b84090911670bd19515c09518b15b05d1cd1cb19338a16700009335315c09515b12c4090bd19518b2ac12c00012c2f42c112a12c0000bd1951950002ac05d12c4090bd1cd1cb19338a2ac000408,
0x923611681833640463653610004002af0bf4012d41bc1bd38b2af00037d38d1c22d40000bd34a34a0001561441432f412009d0a609e0a716d2af0b50b70b834a34711d11b11812532b0be0bf2d42d32d01d01ce3b83b204634a00012527703a1091051d312500031531700e28210d12500027b03a29610918c0003e23e33db29803529c1153470003e23e33de04634800034a34720b12518c34934818517e17d2c42c613f34a0001771721763582c516a13d14f2c617d2b118c2d52d61ce18c0001c31b533a18c1b940218c0000bf3432b12e31c22b10002af0953503553593521851712b72af00034f35135018535000017717635535500016d1ce38838d1c916d0000910b80951561560002c816c09c1ce1562af38838d1c91560002fd2fa1561422b715600016d2a62af1422fa09c00009c2c82c800015817918415a15d40a16d2af2fd2f62fa13e13d0b41422c84062d30b60b90bf18a18d32d0962c800038538a1c316d0001b640a40a00018018215916d1ce09c2fa2af38838d1c909c,
0x1812a72c03651cc1ce0931240af33415a32f1be1b918f4022e91b82b80003642a72de18421d1c31cb3342df16b2c109812e0b62c22b81692b80001801593642de21d1c31cb3342d62df16b0980b608f2b80be17701934a1482bc2bc0002f41511503362b21801593373370002da3642de3371c32d614a14b2bf3370004000bf3434012a92da1c21c92d614a14b2bf2da0003651bc1bd15412433738b3381c92a92e71880b40190ba17732d32e1b41972e12a90002cb1564000bf4011433651bc1243372a51c81c914a2b22e70b401917f1772cc2b20002a72da1841c21c93342d616b14b2c11430003642a71842de3371c33342d616b14b2c11560001cd1b62df2de0001cc1ce3373640001781812cb2a714a14b3641cc1ce1cf3342de1b52cb0004000bf4011bc2d91c91c233436400009d0a609e0a734705d16d37e0bf4011bc1bd38b3650004050193430b41462e72e31c234a0001541242c22af00013c36136100034a4084090b80951442f412009d0a609e0a734711b2af0970b62b82b7,
0x2040a80d82003481e81e91e710b1e900034834720034700040540617d17e0b42c617d00032e3330bf40540617d17e0b42c63330001ce2de35d00035d35e0ba35e0000931552af1550000b809533740916d2b81451533fc2fa14d2f72001242bc0a826f2750853e63e72780460cc3fc00011b11811d08508500027127527210627500010a10827110510604a27100002e26f02510a26f0000bf1c92e72e70000a60a809f0a800036418218316c17a2c217e16915d36035f27529c02e08508500018818015915436421d1cd1b62e11973340bf1c92e73640003b23b327529c02e08533400021d32f1c319033433317921d00017a06e16b1783341c31b51c42a318f1882b91461482db1880001681880af1880002a32ab2e027102509312932c3292970053242a30001cd1b62a32e12710251972e012906e3290860053b33ac0bf06e00021d1c31cb33416b2ab0982c216916b00034805d2bc00009d0a609e0a734705d2f70002f72b82b80002b812209d0a609e0a734705d2b80003362bc2b8178,
0x3110e32500032538a38a00038a10611227838a0001fe10a27627811104604a03111527b1ee38a09540816d11d0634060b432338a0000bf0630630000b80950950001653141fe0b410a32533031627a03111104a32500014014e14931512527c27b1ee11638a04d3241523304080b80953300000bd16d35d11d2d32d50be1c43ac3300002ee2ec1401492f12870001241221183261650001d310f1f927c29729627736110e1101142831ae1241221183143273160b414014e14938a3853520b50b70b84080bd16d11d2d02d11bd1ba18735928717617215e2be33014f16535d32f2be00035816f33032f1711872de2c915218700017516f2c335717216f0001651641863302c335816e3580000953503551603523593541853520003852b60950b635e38500011b38a38538a0002ee2ec2ed14e1ae00012211838a1552a109738a0000b50b835e3850003ab3b10bf3ab00011d16d4080b815509740038d38538a1c138a0001ae1c938d38d0000bd16d16d00010c10b1060291060000a609d,
0xbe14014e1493ac2d11c41d22d50721cd3b100011528331431531614e3ae0001161101d33b700027c27a1131fe03104a1113b73b01d31c41be3b43ae1ce3b400020420028712012412211838a1d333a3140b41052be1fe32502c04a11027c27a31514e2bd3b10bd3b73b01c41be3b43ae1ce1220003af3b01ce3b00003b13ad1be1bf3af2e73b100011d1704084090b81513181463860970b60931550940b334e34c2bd17f2bd0004003fc0bf20c40138f38e1c21bd3863860000bd3890bf1701700003883893821bd38900010610410504a10500033a10410528333a0002be2762781fe32502c28311033011d33a33a00033a4053510bd3883893821bd33a0004084000b80970b615534e3551683513510000bf1704080b832d0970b615534e34c17716835133a0004011a638b38c1bd1c238632d0000bd1251701700001701c31c238c1700003863871cc1bd38c08f1ca1a40b60b92e932e32d1c017316a17033a1700001c41cf3861250003ab0bd3b70bf3aa3ac1c43300003b73b31cf3b7,
0xb633317d32f15a17334638800037d3781ce0be0bf2d308f40612b14e0b60b933317d33117332f3310001b337d3783871ce0be1b81c02d312b2e92e812e2e90001c31b938b38c1c01d01b32d312b2e92e812e1b300010f27c3b710e28331431614113c14e1f932616513d09d09e0a90a01ee37c1c32ae2d71be1ce3882ae00037d37c1ce37c0001c31b51282ae0001f61f916d1f90003b43b73b110e04a28303510f3142d031627704d0b40be14113c14014e1491143242d11bd1ba1473ac2ae1c31b51283261f61f90d81671220b70b70001061051fe1d310a1610003b43b73b110e04a28303510f3142d03161ee27704d0b40be14113c14014e1491143242d11bd1ba1473ac2ae1c31b51283261f616d2dc1291610b72a105d3520b70002a22b011b3521611660b53491610002dc2db14f2dc00013d1282db1280002d52d61cd15214f2e32e51282d21c74050ba2a22ae2b01612ae0001c41252d51971cd2d22e31471470001d31f53ae27704d3b12782830634060b43233b10003142d0316,
0xba1400920b632b11b2b52b417e30000016d11d0b71452f62f42ef0911480b809540601930011b0bf0ba14032b0920b62f40001ee20c0a20ab19719437d3c338c38c00038c11d3b43b70b72f22871451ec3152f613711510e4031fe38c0002f62f51402f60001180b70b70002d41b71251cc38b38c1bd2d34020bf40638914e1ec1451183883161d31f527a32f11338c0002f21451450001183883880003784021c24020004003ab0bf11d3793c30002791131fe11504a02c1111940002d41ce1b73791b700033110f4031131d31f527927827a3b73ae1182f228713714537d1bb1972d41ce1b73791970002d437f2d400011d1941971970001970be0bf3b51970003ac0721971d21c93c34063b818e0b413b2e41970000bc0bd3ab37911d37d0002d72d31bb1bc18e37d1bb0001451531512f91450001fe1f81153310000d820409d09e0a90a02ae00027a03111104a32f0002ae1fe32504a1f81100d816d27c22420c1222e93311c338b38c1c21d04054063893880ba1ec1bd31508f12b14e,
0x11504a33011d16d3890bf32d3890003b728310e1f53ae27b38d3ab0b70b700011d2d438938d1a738338d0003142a60b711d2d412537c3891ce1cc3881b51be3831d31f51bd3fc3b731614113c1401282e23261b02a600027c27a32f1133fc0004084094000b80bf4012a627c27a31511314e1443313fc2a60003b731613c14e31527b3ab11d2d438d1bc2a62d718218316c2ad2a60000a20ab1451391390002ef2cf3b71b71182f22f44093c31391390002f418e2f400031431614113c14014e1493152f127b3c32f40b711d2d41b712537c2d31bb3881b51bd13d1d32e23261b01b700027c27a1941133c33312f42cf0002870a31183140b42ef1943153c314e2f431633127a1132ef00027c27b3b73163c304d1401490b732011d1253880ad0a50ae2ef0001ec0ac0a31450002f21ae1451ec2ef2f318e18e00018e11d2cf1b718e0003b43003b71bb1b718e18e0001401492f32f30003163b61d01c94063b53b80b40be18e13b2e418e0003b62d918e3b600014f1480914060193000b80bf,
0x10510a1d30293e31d500010a10908410a00009d09f2040d92001d41d52632400070c426300026f27516126e2040aa0d909f2001d41d52632400070c421b00020a21821b0e10e42281e91f51f50001f526f27526e1612040d82000aa09f1d41d52632400070c41f50003ca3cc25f2632441002630001d61d50f91d500023e0021d43cc1d40000a70aa2452462293e90aa00009d09e0a71610001f53e23e304d29c11504a1062ae2243471f50001612ae22412209d09e0a91f51f500038c1f51f50001390bd4084090b80970b608f1941f51eb0ab0a21f50001f537d11820b1ae1f500027b1941940001a63b733110e1d31f511527b04d37d20b2b727834c11b0ba0190b43231f50000ba3690ba00035034e34c17734c0003142b631614e11b2b734e34c17e2b700003528337d3142b631620b14e11b2b734e34c17e33100027c27a1941133ab1fe33111536109504a09311b2b61a31a63182aa1781813631a600014f14a31831800013920b1eb2871183891390002a62780b727c1941131fe331,
0x1d32871651650000a90e826b26b00026b27c27a11326b0003b726b10e4031d327b2771ee1120e52781ed06d0152040072603c722d26b00003528332f1121ed06d00708d0c33ce26b26a23710226b00007c2501000c905e00726d1022572650fe0070000f02650fb2551dd3d00070002642610f00fb25b05e0003f23f42640c90003ee21524b01807c07c0000ab3e921500024e24f24d22c06d06d0001d31f610f0e51ee32f00032f1d30e83b710e04a0e800027c27a0860311f80e520c02d08d1db0f10ea0e825a0e80003cc02d24e24f3d53d22000a202d00025124c2503d23cc0001000ea03402d02d00032f3b711127a32f00008404a04532f11527b1ee0e52042152603d53cc2501000c726d26c0c932f0003c83cc2642511003cc0003cc0c924b2583e910123b3cc00024e24f24d3d53d500008d0c43e905e2122602600000a21d80c40003e905e2501001e226d06c2120002152121ec0a21d93c408d3e905e3f23f42502602641002150003c53c63c42603c400024d1d93c41d9000106,
0x3d02d0000e51ae20309d09e1613471d51ed1180a90070ab06c3140b42633d53e82050c80c726c26d07507500025125022d3c831526214e14d13030d20500008d1da3e826300024b24c0c43cb00700006c0ac22b06c0000b43233230001e90071e90000e60e10da20f0da00026320509d16109e00700700000710610510a02910704a3dc1f30e10da20f0070000a90a022421120f0e50e121a3471ef14520b1eb00700700000708d2583cb3ca25126210326a3cf25925e0fb0070000072583cb25124c3f406c00700024d0c33ce2582580002780ac3e824d06c0001dc0c40070070000072780ac3e824d0070003f424d3e82792152501001e206c1f81f60070070000a20ab1453c408d1dc3f40a31d91450000e621a21b2631d52ae22434716526300026b09e2042000e520c1ee1650e83b727a0861110311d302c0f11650000f12490f10002490f32490000f30f40f52670f30002492480f82490002452462600322490f11db3cc0f100022e08d3d226000008404a1150e800011310f2781ed,
0xf00e905525c0e900034b1f607521234b00011211627906d0150ae25808d1dc0f007c1e02500fa25b25c05504d3ae1182ed2ec14d34b1514090910bd0b835c2a02b322111d11c0b60b909939434b00011b11a35b35c35a17e35c0002f013234b34b00034b4080bd35d34b0000b834b34b00035d39712538135d00011d11c3973970003363620b635b35034b17934b00011b11a35b35b00034d36211b3620001371482f01370003083091370ad0000ad0ae0ae0001f810e21208d0752581163cb0e822d20e0002122793e824f24d3f42120002151e925024e0153cd21221200008d0752583cb3ca0ad2512591030c326a0750002153e824e1e900008d2352580ad07500010610510a1f80291070da0000a91ef1451450001f50da20921a0751f50001e90e40dc20d20e20f1d40a607520c1d50750001d526f2750aa1d50000aa26e0aa0003471d51ed1ee1130e83b71110861d30311f602c02d1d500009d09f1d41d40001d40f904e2420f61d40000f70f80f926c0f90000f10a902d08d1db1da,
0x3c33811ce1cd1450bf1c90723a711d1a137a07200037f3a111c14500039738137c1c438100024c2503c421508d20500020b0c20c70c025a20b00008d1dc0ef1e210024e25e3ee20b0002492451d73c43e200003529810e0e84030e90003db3dd3dc0653dc00009e1610e91610000e93e20e900020b3e23db3dd0653e20000da0a91ef14520b1eb00706c20520b00035d1f821208d3cd2512503c82621301183142052050002050b42050002ed2ec14e14d1300b430d1300003cd3cb24d3cd0001372121f611211627906d07c2501003cd1e61e205e0f01021e326905504d29c3ae1182ed2ec14e14d0ad35c4080910bd12f15135d35d0000b835c2b32210b60b90972a009911d11c39435c00010e21221200008d1371f61fa10e11440327906d22d3cd13700011211627906d3cd3ce25125022d26a3c810f1010154032613ae1181192ed2ec14e1373081370003470da0a91ef14520b1eb00706c20e0e90e900034b10f10e11027b04d1f611406d0e908d22d3cd0e900007c2501003cd1e605e,
0x24e3ee37000008d11e3c424b3f410036d23c1c437037000001d0ea03b2562560002760ab22a03b24b22a0001a208d1db01d0ea25625e24e03b1ec2761ac1c14003791c10000bd3bb11d1ad1ac37a0640be1ac0003c43cc24b3f40c103d1000c322a23523c2540fd1a20bd3bb11d1ad11e3701a20003b01c33ba3b93bb1d03bb00040037911d3aa36c0563c11d01c51a23a31a20000bc0bf40040000024f3d50c50c61ec3f42350fc0fd2673f400021721c0de2170000e60df0e32170e60000da21e2270e50e60000da2200e00e62190da0001f50e00d621122420f2010df0dd0e109d2280a61612083dc0da1ef1ea3e20a90f20da00007227927b0e91131f80f20f20000f23c424c0c20c70c025a0f200008d1dc0ef0f22571e21e02663f40ff27606c25e24c37b1c137937e0bf0f200011d11c3a03950bf1c93aa3c11c11c10000bd3811ce37b11d3b03bc3b21c237b00037c37f37b1be37b00020520b1f81f611211627806d0c210008d1dc1e205e07c0c91020fa24b2552690ab05537d04d,
0x10510902929610736d0f30f923525c0e70f00003a50a90f027a1130e808611103102c36d0f000010610510a0e802910702c36d0f30f923525c0e73a500036d1db3cc36d0001df08d3f424f0c50c623636d0003b51df3c42540183ef1df0001000fc24e2593ee3b50000da1df1e53f61df00009e3e23e20000a90f00f00000da1c10e91fd20511310f40322a27801537d06d3ae3c310011836d2f803b06605e07c1a224b1d926d26c3c40f00fd2553973963780be3b53a51a01a10640f00003a13a51af3a500011d11c3963960000bf37839719139700037837a1c437800008d1193c424b01830230114e14d0b42f82f800003b06605e26d26c0550fd2551a20000293f403b06624b26d26c3c40fd1df25505536d0001161100291c11c10001c127927801520506d1151003f406626d0301c100008d0c10c323625c0fa3f400011337002c20522a1c108d3c424b3f40c10c323625c0fa1c10000ea1e924e24d3ee3f41df2520fc1c10001153703700001c120522a37d3c33bb11d37001d0ea25e,
0x10f4033780000da3781e50fc3b525925a0a53f206228d11102c2960ce10d1f13780000da0f33960f90e70c108d3ae24f24d3781e50fc3b525925a3f206228d11102c29610d40300f0861073700c10003ef0fd25937800010026403b3ae0003c40661000c10c301825c3c80fa2650c100024e24f3c80c525e0660000da1e52543c403b0003ef0fe26425b0fd2640000da1fd1fb10611310f0a927927827a0150e706d3ae1df10011837d2f83c307c06603b26926d24b1030fd3c425b1a13960bf3783ac11d3960003963803960001c41cf1a139f1a10003db3dd0f30650f30000da0e621321f2252170e221e2273e20a70f03e20000f02300f00002303da04503a1060a922a0e72300003da3d90653da0000452771061df0000da0f90e70f33d91df2771061051090291070cd2303c422f2342351000fe1e52300000fa0fc23822f00023022f0fc23000027722a2770000ce1090cb2790f300002c2960ce10d0290ce0001db3cc0e70000a90f30f910510923525c0290e70f90000da0f01ee1fb,
0x37a0000e81133fe00003d3f504d3f50001da08d26310003d25401829804d0fe3ee05526525c0fa1ac00024c3cc2630450ab1060450000f911140340300040324c3cc2631da08d0ab3ed10526a0293f54030000eb4033d50c80c726d26c0fd0300fe26425b1051103c827727c37d1133c323c1a133011d38037a0bf4030001061131ee0660000da1fb0e81130ce0000da0de0e52250ce1f23c63c60000da3c61fb0e81133c60000f90e73c60eb3c60001ed1f21051f20000663c610024b25401805f0fe3c826d2650c53c60001da08d1000eb26c2671020eb00002c29610d4031151f30530861071ac27740037911d3aa36c0563c11c23fe3b21bd4030003db3dd0ce06528d1110ce0003c63c50662691000fe26d2650c53c60000da0c10e50e32230c10000da2250e42230de0c120903b2150e70a23c43ae08d0c10000da0a90f91061fd2150003db3dd3e30ce06507611603b0000da3781003ae03b1df0fe3da3e81dd1fd0fa1062652152793ae0000da24e24f24d3781df3da3e91fd1fb035,
0x11510827b28c00006511129602c11310d23c1022670fe0fd23528d0000d42790d400027928d28c10827900003d3e818c0d40000da1db0dd2232160e30df20f1da2184033db3dd06528d11129602c0d410d0860531070ab06c3e830e3dd00030e0fe0fd23530e0000da26a1e11010fb26c2351384060bf30e0bd3bb1ad11e39a30e0000e50dd20a0dd0000182202511db26210326a1e51e50001e525925e0fb1e50000da0ff2611e526c0e30df20d20f2184033db3dd06528d11129602c0d410d0860530ef1070ab06c1384060bf30e0bd3bb1ad11e39a1e500037939911c30e0000b430a31611930e30d13813800014114014e1492ff30a11730a0001f204540340300022025b2590fe0ff26c2671022200000fa0fc26122000024c0180180003c53c824c0183c50002203e23e20000182520fc01800009e0a109e0000a12452461d72062243c50a10000a92490a900006309e2452461d73c50630000451ac3d50c80c726d26c0fd0fe25d25b3f53c82351a137a11d0633b306300038037a0bf,
0x3f53d91110302391051103db27727c08d37d1133c323c33011d11e36e3a73a43a61c32390001ce1c93a73a70000da3fe1df04d2983d937d11408d0ce3c304a23c1fd0c20313250df20d20f2180633d90002643f53f50002692671022690003c51e525627903528c06511129611310d0860531073d83d80003d825124c3dd3d80000da2770dd08d02c3d824f1dc1000d023c2231022670fe2353740bf19601d0df39f21837339b1a91bf37a39a3a318924b1ce4011a503c2e73143011193d80000b42e72e700031530211903c00014e14d2e72e700039b03c1ce39b0000da3733aa1921c23c13730001ad11c11e3743740003a03a20bd3bb1ad1ad0000da0bf01d39f39d0bd37939b1961be39e19600011c11e37301d0000da39f39d1961ce37939d0003a403c1be39d00039f39d1be39f0000da03d01d3ef0551da1e11e40e40dd2272110c10dd00008d3d81da10028d02c0003ee3db08d25600027903528c06511129610d05310727706c25608d0cd1da10028d0cd00002c035111035000,
0x1e00000da0fa1e02653c81e000025c1dd3d00da0000da2272270000da2262260000da2252250000da2232230000da2162160000da2142140000da2132130000da1fc1fc0000da1fb1fb0000da1f71f70000da12d12d0002512502660fe0fd2621dd3c82660001e126c2661151080ee22d26600026a2680fe26a0001000ff1012681010001da3d51da00025426c10226a2662660001f63db2790351f60000da1f21f61f71111f60002663db1f21e90531f31140ed11123b26600010510d0ab1e922d1e900027906511129610d0291f33e32660000da2662671e12573d61e100020620a20a0000da20a2230d70db20920a0000d50d920a20a0002242063e22692060003d825024e2201002690fe2651020fa26d25c3c32690000da2392793db27737d3c31a13ac26405504d29c1fc0e83b310611d1ed37a0e42273c300008d3c73ac3ac0002771df10610510a03027700037d3c31a13b311d11e36e3a73a43ac0003ac3b30bf3b30000da06f01523c10511010f1ed1fb3c73c70003a43a61c33a4,
0x2560350d428c08d3e30530760ca0a20001f60bb0e21da2181010ab0ab0000c42251ae00732327903528c06511129611310d0531070ab06c3e83df08d23c4033c90ab0003db1f24031182201e10fe3230eb2631df3230003c83c926526d2770fa3e81c83fe04d1f711410708406c27c32531423532332300011103010511006c27c31411331508633011d11e36f36e1c82e71c80000c40353db1f21f74032201e10eb1e00fe3c82650c400025124c2504033c80c62624030001db4034030002790350350001f22634031eb1f01054030000c425124c25021a2662620c61e50ef3db1f22631e91f00c400027928c06511129611310d0860530ef3e308d0ef0003c825627928c06511129611310d0860530ef3e308d2660002672610fe0fd3c825627928c0651113ed29623510d21a0002201e10fe1e02653c82560c42790d428c08d0653e311105329710d0c40001020fa26d27725d3d00c40cd3db1f22631e00001e126c1021e100021a0e420f1f61da1011e01f60002662201e00fe1e126c102,
0x1ff1d42653d33d724b23a3d210723d1ee0d91181192f62ee2ec13e13d14813c0b414e3042ce2cd19b0bd39919a1991982e13d20000a61d42753bb40139919b19c3ba19b0000a62750bc4003bb2cd0001ff20011d2cd0bc0be2ce2ce00011d11e2cd2cd0000a61d426f2750aa2750002001ff0a61d43de0d02832821113ed2360d800031531431614e0d90002011ff0d03e30cf0760d00002260ce1f20db0002272180e42180001d40a60a60002002012261ff1d41d40002260a72002000002260a72012010002260a71ff1ff0002262242240000db2262260000d90d82262260000a72232030db0db00031c31d14031d0000a90f910604a08410804a00009d0a60a70a700009e2490a70a90f910604a0841080a700009e0a70a009e00020a0a02243e220d0a00000a220d20d00021120d20f20d0000e42272140e50c121121100020f3c620f0003c60de3c60000e30e42250e40002180e53c62133c60002232160a20a20000ab0df2132252110a20a30e70a40e41da2200fa0fc3ca2670fe265,
0x14c0002012173d23d20000a62751d411831d3184090bd3bb11e31914031e12d31714840639f1ce1cf3a331900027531b3191483190002012001ff2f62ee13d1402fb2f114c14c0002260cf3fc1151081ee3fc0002382361063fc1163fc0003e00cf0ce1342190002750d80cf2192360d10cf0002262752002011ff1f21fb0e811510628327a0d91182f62ee1341402f11340002011ff27520022629c08410611401527827a10f3e01ee3e00000a61d43ee2640620650650002262242002012750a61d424e24f3d51da0fd1dd24825a1022343ee3f60620653f600008d3e122c2341052340002751ff3e10cb02929723610d3e10000fe10324f10300026726c10226c0002001ff2750a62010eb3de3e30d028328200f1111051102970761130ea03423823a22f22b0c52483d211730130230314e3d20002012001ff2752f62ee2ec14814014e3053171193d20002260a61d42002241f20db0661110eb2e12672653ed3d33d723823a3d210722b0eb0002011020c526d2e1000224226275201200,
0x26d10226506508d3e33de00f04610511022e0cd0002261d40a62002751ff04a0da30824b2650cd3ee08d3e33de00f22b1050cd0001d40a627524904a04a0002262242010e72200fc0fc0000a72012002242263d21010fc24e24f24d3d51da0e414c1241173113120da1502483100fc00026c1033f63d214c21f3fc3d20001d40a62191343ef08d2e10c33fc25c0fd26d11608622e1063fc0001101160530153f43191160002263191071ee31900012d2653e90652193e10cf01506f1102190002752261d40a620122424a26d2770fd25c0c31170da24b0cd3e93e50510cf0763e90002262012241d40a62751020fa2e124a26d27725d1170da24b0cd3e50510740760d102910510f27a0e83ed33011e30530830912d14f3044091480bd3a44063a712d00014030630514930500030130330214e0da0002751ff21f1f30d81020fa24a0da21f0002260a61d42871ee1343ef3a308d1f32e110d10f2381f30003e00ce13413400011111627a3a300010610510a1f32870002001ff20114c28721f,
0x1171192ee2ec2f314e3170ca0002181e11e10002010de2180fc0fc0001da1011010000e420120022422604a1da1da0000e42012172170002270e40e40002012272232140de0e50fc22700004a0fc2250fc00004a23122b10523100027903528c28d28d0000a61d43ee0d40d400004a2002242012260a71ff2fe0e60e51ae2231210e41da1011e11030cd0fa0fd26526d05f0c71e10000a722604a2012002241ff1d40a62752130fc2232030e421c1da1011e11033192ee2ec14113c1402f30b414e2fc2fe13d06624825c3043d01312eb3ee3f52792fe0002001ff27511908d2eb3e300f04610511027827c3172eb00026d06530808d05f0002242002752261d404a0fa0fd26526d0653080db08d1f23d705f06611124b23823d23a10731d1ee1193042ce2cd19b0bd4083990b819a1980972e20b619c08f0660000a72242261210cd0fa0fd26526d0653080db08d1f23d706611123823d23a3193190002002751ff04a3e33de00f04610511022e3080002002751ff04a24825c3d01173050cd,
0x1d40a61da0ec3e800f27610530c0002172001ff2751ae3de3141183140000b81da2272001210b430a30c30a0002242171d40a61da3d73e33ee2790350ec3e828c18c05310d3d70002002752171ff04a2180b808d3de3e304600f10511022d0760d33e30000df2201e11e10000e50a71ae1211210000e50a72032030002180b80e50e50000df2182180001ae0a72261201200000b82270df0df0000b82002011ff2171ae1ae0002260e42242752012002171ff1da1d410104a2132250e722026c1030fc1e13e00ca2333de3d00fa2653d33d724b2321ee1ed2601130e80d911122f11811923a2ee2ec14113c1402f314e0b43042ce2cd19b0bd4083990b819a1980972e20b619c08f0b800010610a22f23a1072320001ff21724825c3d03d000020022421704a3ca0fa2653d33d722b2322331072330002001ff2172482313ca3ca0001da0a61d41012172002751ff2643e006224a26d0fd25c05504604d3de1151f73e00002012002171ff27508d3de3e330800f0fd1050ca24823127827c0da,
0x1ff0bc0bf3710bc00010610510a23510a00030c3ca3ca0001010fb0fd2672670001ae1172db2db0002db0ec2db0001011da0a61d43d70e40df2261ff2752002173033de31408d1f230a0ec2671fc2640ec00030c28008d3033030001da04a1010fe2671030fd2482313053033030001210a71011da04a2180b82012751ff0a60fb30a30730b23140631324a2480bf30f0fe39a15211c11e00e27622d3aa0d31130e81c208631a37613a0bd3ab0fe0000a62001ff20110500f00e1073aa0351be1c23ab23b0bd38400e0000a71da10120022704a0a62180b81211202010df1ae2612620fb30a30730b0fe40631424a0bf30c28008d39a11c19f11e19e19d08323b27622d3aa0d311336c1c21b40862db3771272db0001010a62751211200df1ae20122410610523b00f00e1073aa03536c1b43302db0861273e523b0001d41da39939a3981c439a0003d70a71ae1230a700004a1da1012032011ae1e125124c25026a3d72612620c61173e330a31430c3d700030c28030c000278280105280000,
0x2021210000b41ae1171170002180b804a2172001ff2260e41ae26c2511011033d70df0a62752201d41da1210c724a26d2773cb26724b25c3ca3de3141f21180b43f528d10a3722653241fc1f411111029707631533014e11d11e0bc39836c3a82e61b10b40000a71010e50a62752201d41da12111432031c32423c1491f714b33011d11e0bc39836c3a82e62e51d23240003d70df0a62751011d42511da2202172011ff27c1fc1f411111029707611310d33023811d11e0bc3990bd3a43713721c93720000a71010e50a62202751d41da12112011432031c32423c1491f714b33031611d11e27c0bc31539939814d1b51c401e27c00026c04a10310300025110126c26c00025122022000004a1da25124c25026a0552510000df3d71da0a61d42751ae0e42261ff20021720120304a2242db3cc0c62622672483ca3de1f21180863ee0553e80351f418c10d05500004a2260a62751d41da2172011ff10a22d1eb1130e80d911108623532503533011d11e0bc3993980bd3713721c2086000217,
0x23210300026c0b408d08d00026526d1da26c10122006526c00026710126d26d0000fa1032652650000df2672670000df2510fa0fa0001020df0b43d71de0df00010326c1da2172002751ff1012260b404a0a722025111712126d10226506508d3de2803a92471d824b30630223510200010322420120304a2cd10a27622e0d23e52350e911023500004a2032241030b42012002172180a610527622e0d23e523627b0e928c10e00f1d411c11e2cd3aa37736c1c51c20563903b21bd2cd0000a627522026c1da1d42511ad39f39b1be1bf39e2e71d400004a2032011030b42180b82000a60ac10522b27622e0d223610e00f3a911c11e37527b0e92cd3aa36c0563c11d21d01c23923b21bd3a900026c1d422039a0be0bf4003a93a11cf3a90000b42012752171ff0a611c11e3ab0bd3763750bf1c23aa37500025110610522f00f10710500010324823110a0ac0ac0000a62751d404a0ac2760ac0001170a712104a1032202511da1010b40a62242173d72672480da30724b2650d428d08d231,
0x2511172671d828020008d26c2650fa26d2351d80002472201171033011170002471172511033022510003a90b422604a1d81d80003a910124724700028020008d26c2650fa26d2673a93a900020028028000010304a20026c22b10300008d1ff2752002173de20000026c0df102103251]

theorem tm_49b : ∀ v, v < 24 → (Tm 0x49b).testBit v = true → v < 4 ∨ (7 ≤ v ∧ (0x49b : Nat).testBit (v - 7) = true) := by decide
theorem rm_49b : ∀ v, v < 24 → (Rm 0x49b).testBit v = true → 4 ≤ v ∧ ¬ (7 ≤ v ∧ (0x49b : Nat).testBit (v - 7) = true) := by decide
def desc_49b : descOK 0x49b d_0x49b_d3 d_0x49b_d4r d_0x49b_d4k d_0x49b_d5 d_0x49b_dg = true := by decide +kernel
def cert_49b : checkRef 12 12 4095 255 1868 67 (fullMask d_0x49b_fmask d_0x49b_d3 d_0x49b_d4r d_0x49b_d4k d_0x49b_d5 d_0x49b_dg) (inputs4 d_0x49b_d3 d_0x49b_d4r d_0x49b_d4k d_0x49b_d5 d_0x49b_dg) d_0x49b_chunks = true := by
  decide +kernel

-- params: depth 12 tokBits 12 tokMask 4095 perChunkM1 255 steps 1698 chainFuel 70 nfixed 1179
def d_0x409b_fmask : Nat := 0x88000000000000808000888ab000000000000000000000000000000000000000000000000000000000000107e000000000000000000000000000000000000000000000000000000000000020c00000000000000000000000000000000000000000000000000000000000000090247fffffffffffffffffffffffffffffffffff
def d_0x409b_d3 : List Nat := [0x7,0xb,0xd,0x182,0x882,0x4402,0x184,0x884,0x504,0x200104,0xc04,0x4404,0x888,0x508,0x200108,0xc08,0x4408]
def d_0x409b_d4r : List Nat := [0x2070,0x40070,0x400070,0x10230,0x21030,0x81030,0x12030,0x42030,0x82030,0x102030,0x48030,0x108030,0x408030,0x410030,0x120030,0x420030,0x840030,0x12050,0x42050,0x82050,0x102050,0x48050,0x108050,0x408050,0x410050,0x420050,0x480050,0x9210,0x81210,0x801210,0x108210,0x90210,0x810210,0x900210,0x49010,0x409010,0x421010,0x821010,0x841010,0x481010,0x92010,0x812010,0x842010,0x902010,0x490010,0x920010,0x8260,0x80260,0x100260,0x21060,0x12060,0x42060,0x82060,0x102060,0x48060,0x108060,0x408060,0x410060,0x120060,0x420060,0x480060,0x9220,0x81220,0x801220,0x108220,0x90220,0x810220,0x900220,0x49020,0x409020,0x421020,0x821020,0x841020,0x481020,0x92020,0x812020,0x842020,0x902020,0x490020,0x920020,0x9240,0x81240,0x801240,0x108240,0x90240,0x810240,0x900240,0x49040,0x409040,0x421040,0x821040,0x841040,0x481040,0x92040,0x812040,0x842040,0x902040,0x490040,0x920040]
def d_0x409b_d4k : List Nat := [0x33,0x53,0x63,0x55,0x65,0x39,0x59,0x69,0x71,0x292,0x8092,0x10092,0x100092,0x400092,0x800092,0x1412,0x80412,0x101012,0xa012,0x44012,0x88012,0x220012,0xc0012,0x440012,0x800422,0x201022,0xa022,0x30022,0x220022,0x201042,0xa042,0x44042,0x804042,0x180042,0xa00042,0x400282,0x18082,0x808082,0x110082,0x500082,0xc00082,0x22202,0xc0402,0x7002,0x301002,0xe002,0x406002,0x2a002,0x222002,0x602002,0x54002,0x444002,0xa8002,0x70002,0xe0002,0x2a0002,0x1c0002,0x380002,0x10094,0x11014,0x201014,0x30014,0x220014,0xa00014,0xa024,0x400244,0x18044,0x500044,0xc00044,0x110084,0x500084,0x20304,0x30104,0x2a04,0x3804,0xa804,0x7004,0x111004,0xe004,0x406004,0x2a004,0x222004,0x602004,0x1c004,0x54004,0x444004,0x150004,0x2a0004,0x540004,0x380004,0x700004,0xe00004,0x5018,0xa018,0x44018,0x88018,0x50018,0x220018,0xa00018,0x328,0x800128,0xa28,0x1428,0x100828,0x11028,0x201028,0x220028,0x440028,0x500028,0xc00028,0x8848,0x80848,0x220048,0x880048,0x40608,0x2a08,0x402208,0xc0408,0x3808,0xa808,0x88808,0x180808,0x7008,0x203008,0x301008,0xe008,0x406008,0x2a008,0x222008,0x602008,0x54008,0x444008,0xc04008,0x70008,0x2a0008,0x1c0008,0x380008,0x700008,0xe00008,0x2b0,0x100b0,0x1000b0,0x8000b0,0x330,0x1130,0x800130,0x630,0xa30,0x2230,0x20230,0x40230,0x400230,0x1430,0x40430,0x800430,0x1830,0x3030,0x11030,0x101030,0x201030,0x18030,0x88030,0x808030,0x30030,0x50030,0xc0030,0x180030,0x880030,0xa00030,0xc00030,0x1000d0,0xa50,0x2250,0x20250,0x40250,0x400250,0x1450,0x800450,0x1850,0x80850,0x3050,0x5050,0x11050,0x101050,0x201050,0x18050,0x88050,0x808050,0x30050,0x110050,0xc0050,0x180050,0x880050,0x500050,0xa00050,0xc00050,0x390,0x10190,0x800190,0xa90,0x8890,0x100890,0x18090,0x808090,0x110090,0x500090,0xc00090,0x710,0x20310,0x1510,0x800510,0x11110,0x30110,0xa00110,0xe10,0x40610,0x2a10,0x22210,0x402210,0x60210,0x440210,0x1c10,0x80c10,0x5410,0x804410,0xc0410,0x880410,0x3810,0x101810,0xa810,0x88810,0x180810,0x7010,0x203010,0x15010,0x111010,0x301010,0xe010,0x406010,0x2a010,0x1c010,0x80c010,0x54010,0x444010,0xc04010,0x38010,0xa8010,0x888010,0x70010,0x150010,0xe0010,0x2a0010,0x1c0010,0x540010,0x380010,0xa80010,0x700010,0xe00010,0x360,0x1160,0x800160,0x660,0xa60,0x2260,0x20260,0x40260,0x400260,0x1460,0x800460,0x1860,0x80860,0x100860,0x3060,0x5060,0x11060,0x101060,0x201060,0x804060,0x18060,0x88060,0x808060,0x180060,0x880060,0x500060,0xa00060,0xc00060,0x3a0,0x8001a0,0xaa0,0x4002a0,0x88a0,0x180a0,0x8080a0,0x1100a0,0x5000a0,0xc000a0,0x720,0x20320,0x1520,0x800520,0x11120,0x201120,0x30120,0xa00120,0xe20,0x40620,0x2a20,0x22220,0x402220,0x60220,0x440220,0x1c20,0x804420,0xc0420,0x880420,0x3820,0x101820,0x88820,0x180820,0x7020,0x203020,0x15020,0x111020,0x301020,0xe020,0x406020,0x2a020,0x222020,0x602020,0x80c020,0x54020,0xc04020,0x38020,0xa8020,0x888020,0x70020,0x150020,0xe0020,0x1c0020,0x540020,0x380020,0xa80020,0xe00020,0x180c0,0xc000c0,0x740,0x20340,0x1540,0x800540,0x11140,0x30140,0xa00140,0xe40,0x40640,0x2a40,0x22240,0x402240,0x60240,0x440240,0x1c40,0x80c40,0x5440,0x804440,0x880440,0x3840,0x101840,0xa840,0x180840,0x7040,0x203040,0x15040,0x111040,0x301040,0x2a040,0x222040,0x1c040,0x80c040,0x444040,0xc04040,0x38040,0x888040,0x70040,0x150040,0xe0040,0x2a0040,0x1c0040,0x540040,0x380040,0xa80040,0x700040,0xe00040]
def d_0x409b_d5 : List Nat := [0x14e,0x10010e,0x40010e,0x240e,0x946,0x40906,0x400906,0x9206,0x810206,0x408406,0x410406,0x120406,0x420406,0x810806,0x43a,0x91a,0x92a,0x40012a,0x94a,0x214a,0x10014a,0x40044a,0x4090a,0x40090a,0x8210a,0x10210a,0x10810a,0x40810a,0x48010a,0x920a,0x80120a,0x9020a,0x90020a,0x40840a,0x41040a,0x42040a,0x81080a,0x82080a,0x42100a,0x82100a,0x48100a,0x90200a,0x932,0x2132,0x400132,0x200432,0x400432,0x20832,0x200832,0x952,0x2152,0x4912,0x40912,0x400912,0x102112,0x84112,0x104112,0x108112,0x12412,0x102412,0x108412,0x208412,0x408412,0x410412,0x120412,0x204812,0x210812,0x410812,0x810812,0x420812,0x820812,0x240812,0x840812,0x409012,0x962,0x2162,0x100162,0x400162,0x4922,0x40922,0x400922,0x42122,0x82122,0x102122,0x84122,0x104122,0x48122,0x108122,0x408122,0x480122,0x12422,0x102422,0x108422,0x408422,0x410422,0x120422,0x420422,0x24822,0x204822,0x210822,0x810822,0x820822,0x240822,0x840822,0x4942,0x40942,0x400942,0x42142,0x102142,0x84142,0x104142,0x108142,0x408142,0x480142,0x208242,0x12442,0x102442,0x408442,0x210442,0x410442,0x120442,0x210842,0x810842,0x4cc,0x4108c,0x4208c,0x8210c,0x90200c,0x4b4,0x40b4,0x4134,0x40134,0x400134,0x400434,0x4834,0x40834,0x240094,0x4914,0x400914,0x82114,0x104114,0x108114,0x102414,0x108414,0x210814,0x24a4,0x204a4,0x2004a4,0x2040a4,0x102124,0x210424,0x420424,0x820824,0x24c4,0x204c4,0x2004c4,0x210c4,0x410c4,0x240c4,0x840c4,0x2040c4,0x2400c4,0x4944,0x42144,0x204844,0x4b8,0x40b8,0x400b8,0x2138,0x4d8,0x40d8,0x4158,0x200458,0x400458,0x2498,0x20498,0x200498,0x21098,0x24098,0x84098,0x204098,0x240098,0x4918,0x400918,0x82118,0x108118,0x408118,0x410418,0x120418,0x420418,0x4e8,0x40e8,0x24a8,0x204a8,0x2004a8,0x210a8,0x410a8,0x810a8,0x420a8,0x820a8,0x240a8,0x840a8,0x2040a8,0x4928,0x82128,0x102128,0x104128,0x108428,0x408428,0x24c8,0x204c8,0x2004c8,0x420c8,0x820c8,0x240c8,0x840c8,0x4948,0x82148,0x102148,0x84148,0x104148,0x408148,0x408448,0x40f0,0x2000f0,0x24b0,0x2004b0,0x420b0,0x820b0,0x240b0,0x840b0,0x2040b0,0x2400b0,0x4930,0x40930,0x400930,0x84130,0x104130,0x208430,0x210430,0x410430,0x204830,0x210830,0x420830,0x240830,0x248030,0x24d0,0x204d0,0x2004d0,0x820d0,0x240d0,0x840d0,0x2040d0,0x2400d0,0x4950,0x40950,0x400950,0x42150,0x102150,0x84150,0x104150,0x408150,0x480150,0x208450,0x210450,0x24850,0x204850,0x210850,0x248050,0x24e0,0x204e0,0x2004e0,0x410e0,0x240e0,0x840e0,0x2040e0,0x2400e0,0x4960,0x40960,0x400960,0x84160,0x104160,0x48160,0x408160,0x204260,0x210260,0x208460,0x408460,0x210460,0x204860,0x210860,0x240860]
def d_0x409b_dg : List Nat := [0x3204986,0x3204586,0x3200d86,0x3004d86,0x720440f,0xb20410f,0xe20098d,0xe20098b,0xe200987,0x15004c8d,0x15004c8b,0x15004c87]
def d_0x409b_chunks : List Nat := [
0x2b07f0820e40e400002b04904c0e30e300004806f0760e20e200003d07e0840e10e100003307e0830e00e000003306f0740df0df00002206f0720de0de00002203d0400dd0dd00005107b0860dc0dc00002707b0820db0db00002704504c0da0da00001f0510570d90d900000d07b07e0d80d800000d0450480d70d700000d01f0220d60d60000760d50d50000740d40d40000730d30d30000720d20d20000570d10d10000400d00d00000550cf0cf0000490ce0ce00003e0cd0cd00002b0cc0cc0000840cb0cb0000740ca0ca0000590c90c90000730c80c80000720c70c70000570c60c60000400c50c50000550c40c40000490c30c300003e0c20c200002b0c10c10000480c00c00000330bf0bf0000270be0be0000190ba0ba00000a0b90b900005d0b80b80000050b70b70000070b60b60000190b50b500000a0b40b400005d0b30b30000050b20b20000070b10b10000010b00b00000190af0af0000070ae0ae0000010ad0ad00008a08b0ac0ac00008908b0ab0ab00008908a0aa0aa,
0x7411411400002206f07211311300002203d04011211200005107b08611111100002707b08211011000002704504c10f10f00001f05105710e10e00000d07b07e10d10d00000d04504810c10c00000d01f02210b10b00005908308610a10a00004c07307610910900005507f08610810800003e07f08410710700002b07f08210610600002b04904c10510500004806f07610410400003d07e08410310300003307e08310210200003306f07410110100002206f07210010000002203d0400ff0ff00005107b0860fe0fe00002707b0820fd0fd00002704504c0fc0fc00001f0510570fb0fb00000d07b07e0fa0fa00000d0450480f90f900000d01f0220f80f80000760f70f70000740f60f60000590f50f50000730f40f40000720f30f30000570f20f20000400f10f10000550f00f00000490ef0ef00003e0ee0ee00002b0ed0ed0000330ec0ec0000510eb0eb0000450ea0ea00001f0e90e90000590830860e80e800004c0730760e70e700005507f0860e60e600003e07f0840e50e5000,
0x1203003414714700006a07908814614600004f06a07714514500002504f05814414400001d07908114314300001d02502d14214200000206a06c14114100008714014000005b13f13f00008013e13e00003f13d13d00002313c13c00006113b13b00006613a13a00003713913900002313813800006113713700007c13613600007513513500004e13413400006613313300004b13213200003f13113100002313013000005412f12f00004612e12e00000e12d12d00007912c12c00006a12b12b00004f12a12a00002512912900001d12812800000212712700008c08d08e12608e00008b08d08e12512500008b08c08e12412400008b08c08d12312300008a08d08e12212200008a08c08e12112100008908d08e12012000008908c08e11f11f00008908c08d11e11e00005908308611d11d00004c07307611c11c00005507f08611b11b00003e07f08411a11a00002b07f08211911900002b04904c11811800004806f07611711700003d07e08411611600003307e08311511500003306f,
0x17600004d06606817517500004105805a17417400003f07107517317300002c03f04117217200002402c02d17117100006207007817017000003406206616f16f00002303403616e16e00001c07007116d16d00001c02302416c16c00002a05405816b16b00001501b01c16a16a00001402102316916900000f01401516816800000901201416716700002602f03716616600000302f03016516500004f06a07716416400002504f05816316300008816216200007716116100002d16016000006c15f15f00002315e15e00008715d15d00006615c15c00003715b15b00006115a15a00002a15915900002515815800005b06806915715700004e05a05b15615600004d06606815515500004204d04e15415400003704104215315300003604b04d15215200003f07107515115100002c03f04115015000006207007814f14f00003406206614e14e00002303403614d14d00001c07007114c14c00001c02302414b14b00005406106914a14a00001501b01c14914900003b04604e148148000,
0x1a80000690770781a71a700005b0680691a61a600004e05a05b1a51a500004d0660681a41a40000370410421a31a30000710800881a21a200003f0710751a11a100002c03f0411a01a000006207007819f19f00003406206619e19e00002303403619d19d00001c07007119c19c00001c02302419b19b00005406106919a19a00001506106219919900001501b01c19819800004705305b19719700002104704b19619600001402102319519500000f01401519419400003b04604e19319300001206c07019219200000901201419119100000603a03b19019000008518f18f00006618e18e00004718d18d00002118c18c00008818b18b00007718a18a00007518918900006618818800006118718700002a18618600005318518500000e18418400000918318300007a18218200000318118100008718018000006617f17f00004117e17e00004b17d17d00003f17c17c00002317b17b00001b17a17a00007808708817917900006907707817817800005b06806917717700005a075077176,
0x20070091e51e500000107907a1e41e40000010250261e31e30000010020031e21e20000881e11e10000871e01e00000771df1df0000851de1de00005b1dd1dd00004e1dc1dc0000581db1db0000371da1da0000811d91d900004b1d81d800002d1d71d70000611d61d60000541d51d500002a1d41d400001b1d31d30000151d21d20000471d11d100000f1d01d000007c1cf1cf00000e1ce1ce00006c1cd1cd00003a1cc1cc0000301cb1cb0000121ca1ca0000091c91c900004f1c81c80000881c71c70000871c61c60000851c51c500005b1c41c400004e1c31c30000411c21c20000371c11c10000811c01c000004b1bf1bf00002d1be1be0000611bd1bd0000541bc1bc00002a1bb1bb0000151ba1ba00000f1b91b900007c1b81b800003b1b71b700000e1b61b600006c1b51b500003a1b41b40000301b31b30000121b21b20000091b11b10000061b01b000007a1af1af00000c1ae1ae0000031ad1ad0000791ac1ac00004f1ab1ab0000251aa1aa0000021a91a90000780870881a8,
0x4121021000002408008120f20f00002402c02d20e20e00002303403620d20d00001c07007120c20c00001c02302420b20b00005406106920a20a00002a05405820920900001b02a02c20820800001506106220720700001501b01c20620600004705305b20520500002104704b20420400001402102320320300000f05305420220200000f01401520120100004607c08520020000003b04604e1ff1ff00001907c0801fe1fe00000e01901b1fd1fd00000a0460471fc1fc00000a00e00f1fb1fb00003a06c0751fa1fa00003003a0421f91f900001206c0701f81f80000120300341f71f70000090120141f61f600000603a03b1f51f500000600900a1f41f400005d07a0871f31f300002602f0371f21f200000c02602a1f11f100000507a07c1f01f000000500c00e1ef1ef00000302f0301ee1ee0000030050061ed1ed00006a0790881ec1ec00004f06a0771eb1eb00002504f0581ea1ea00001d0790811e91e900001d02502d1e81e800000704f0531e71e700000701d0211e61e6000,
0x7724404f00002504f05824324300001d07908124224200001d02502d24124100000701d02124000700000206a06c23f00200000200700923e23e00000107907a23d00100000100200323c23c00008823b23b00008723a23a00007723923900008523823800005b23723700008123623600004b23523500002d23423400008023323300006123223200005423123100002a23023000001b22f22f00001522e22e00005322d22d00004722c22c00000f22b22b00007c22a22a00000e22922900006c22822800003a22722700003022622600001222522500000922422400000622322300007a22222200000c22122100000322022000007808708821f21f00006907707821e21e00006808508721d21d00005b06806921c21c00005a07507721b21b00004e05a05b21a21a00004d06606821921900004204d04e21821800004105805a21721700003704104221621600004b08108521521500003604b04d21421400002d03603721321300007108008821221200003f07107521121100002c03f,
0x26f00004105805a26e26e00003704104226d26d00004b08108526c26c00003604b04d26b26b00002d03603726a26a00007108008826926900002c03f04126826800002408008126726700006207007826626600003406206626526500002303403626426400001c07007126326300001c02302426226200005406106926126100002a05405826026000001b02a02c25f25f00001506106225e25e00001501b01c25d25d00004705305b25c25c00002104704b25b25b00000f05305425a25a00000f01401525925900004607c08525825800003b04604e25725700001907c08025625600000a00e00f25525500003a06c07525425400003003a04225325300001206c07025225200001203003425125100000901201425025000000603a03b24f24f00000600900a24e24e00005d07a08724d24d00002602f03724c24c00000c05d06124b24b00000c02602a24a24a00000507a07c24924900000500c00e24824800000302f03024724700000300500624624600006a07908824524500004f06a,
0x2d03603729903600007108008829808000003f07107529729700002408008129629600002402c02d29529500003406206629429400002303403629329300005406106929205400002a05405829102a00001b02a02c29029000001506106228f01500001501b01c28e01c00004705305b28d04700001402102328c28c00000f05305428b00f00000f01401528a28a00004607c08528904600001907c08028801900000e01901b28700e00000a04604728600a00000a00e00f28528500003a06c07528428400003003a04228328300001206c07028228200001203003428128100000901201428028000000603a03b27f27f00000600900a27e27e00005d07a08727d27d00002602f03727c02600000c02602a27b00c00000507a07c27a00500000500c00e27927900000302f03027827800000300500627727700006a07908827627600001d02502d27527500007808708827427400006808508727327300005b06806927227200005a07507727127100004e05a05b27027000004204d04e26f,
0xab00d01f0222c22c20000ab04406b0762c12c10000ab01e06b0722c02c00000ab01e0500572bf2bf0000ab0110500552be2be0000ab0110440492bd2bd0000ab00806b06e2bc2bc0000ab00803903c2bb2bb0000ab06d2ba2ba0000ab0502b92b90000ab0112b82b80000ab0082b72b70000ab06b2b62b60000ab0082b52b50000ab0082b42b40000ab2b32b30000aa02907d0822b22b20000aa03106d0742b12b10000aa0310520592b02b00000aa02806d0732af2af0000aa02006d0722ae2ae0000aa02707b0822ad2ad0000aa00d01f0222ac2ac0000aa00806b06e2ab2ab0000aa00803903c2aa2aa0000aa0082a92a90000aa0ab0ac0132a82a80000aa0ab0ac06b2a72a70000aa0ab0ac0502a62a60000aa0ab0ac2a52a50000780870882a40870000690770782a30770000680850872a208500005b0680692a12a100005a0750772a007500004e05a05b29f04e00004d06606829e06600004204d04e29d29d00004105805a29c29c00003704104229b29b00004b08108529a04b000,
0x722ee06f00003c07d0842ed2ed00003c0600672ec2ec00003207d0832eb2eb00003206e0742ea2ea00002907d0822e92e900002906e0732e82e80000290600652e72e700001a0600632e62e60000310520592e52e500002806d0732e42e400002006d0722e32e300002005f0642e22e20000200520572e12e10000130520552e02e000001302802b2df2df00001e0500572de2de0000170500562dd2dd00001704404a2dc2dc0000110500552db2db00000806b06e2da2da00000803903c2d92d900000801701a2d82d80000112d72d70000082d62d60000602d52d50000322d42d400006d2d32d300005f2d22d200006b2d12d10000112d02d00000082cf2cf0000ab05507f0862ce2ce0000ab04806f0762cd2cd0000ab03307e0832cc07e0000ab03306f0742cb2cb0000ab03207d0832ca2ca0000ab02907d0822c92c90000ab03106d0742c82c80000ab02806d0732c72c70000ab02006d0722c62c60000ab05107b0862c507b0000ab02704504c2c42c40000ab00d07b07e2c32c3000,
0x7231a31a00001305205531931900001302802b31831800001f05e06431701f00004406b07631631600001e06b07231531500001e05005731431400001705005631331300001704404a31231200001105005531131100001103903e31031000000806b06e30f30f00000803903c30e30e00000801701a30d30d00003c07d08430c08400003c06006730b30b00003207d08330a30a00002907d08230930900002906006530830800001a06006330730700001a03203530630600003106d07430530500003105205930430400002806d07330330300002006d07230230200002005205730130100001305205530030000001302802b2ff2ff00004406b0762fe2fe00001e06b0722fd2fd00001e0500572fc2fc00001e0390402fb2fb0000170500562fa2fa00001704404a2f92f90000110500552f82f80000110440492f72f700001103903e2f62f600000806b06e2f52f500000803903c2f42f400000801701a2f32f300006b2f22f20000502f12f10000112f02f00000082ef2ef00002206f,
0x34734700003805c06734634600001605c06334534500001604304a34434400001602e03534334300000b03803d34234200000b02e03334134100000405c05f34034000000402e03133f33f00000401001333e33e00003207d08333d33d00003106d07433c33c00002805f06533b33b00001105005533a33a00001605c06333933900000405c05f33833800000402e03133733700000401001333633600002906006533533500002005205733433400001305205533333300001e05005733233200001705005633133100001104404933033000000806b06e32f32f00000801701a32e32e00003805c06732d32d00003c32c32c00001a32b32b00006d32a32a00006b3293290000393283280000173273270000163263260000043253250000ac05507f08632407f0000ac0110440493233230000ac01003803e3223220000ac00b03803d3213210000ac00432032000002907d08231f31f00002906006531e31e00003105205931d31d00002806d07331c31c00002805f06531b31b00002006d,
0x6d07237537500002005205737405700001705005637337300001105005537237200001104404937137100000801701a37037000001605c06336f36f00001604304a36e36e00001602e03536d36d00001004304936c36c00001003803e36b36b00000b04304836a36a00000b03803d36936900000b02e03336803300000405c05f36736700000402e03136636600000401001336536500001636436400000436336300003106d07436236200003105205936136100002806d07336036000001e06b07235f35f00001e05005735e35e00001104404935d35d00000806b06e35c35c00000801701a35b35b00003805c06735a35a00001605c06335935900001604304a35835800001602e03535735700000b02e03335635600000405c05f35535500000402e03135435400000401001335335300006d35235200005f35135100001735035000001634f34f00000434e34e00001134d34d00003834c34c00001634b34b00000434a34a00001a06006334934900001103903e34834800000801701a,
0x1604304a3a03a000001602e03539f39f00001004304939e39e00000405c05f39d39d00000402e03139c39c00000401001339b39b00004006406739a39a00003c06006739939900003206e07439839800002906006539739700001a06006339639600002806d07339539500002805f06539439400002005f06439339300001705005639239200001704404a39139100000806b06e39039000000803903c38f38f00000801701a38e38e00003805c06738d38d00001605c06338c38c00001604304a38b38b00001602e03538a38a00001004304938938900001003803e38838800000405c05f38738700000401001338638600005c38538500001638438400002006d07238338300001e06b07238238200001705005638138100001704404a38038000001105005537f37f00001104404937e37e00000801701a37d37d00001604304a37c37c00001602e03537b37b00001004304937a37a00001003803e37937900000405c05f37837800000402e031377377000004010013376376000020,
0x3cc0000ab0ac3cb3cb0000ab0ac3ca3ca0000ab0ac3c93c900003c0600673c80670000290600653c706500001a0600633c63c600002805f0653c53c500002006d0723c406d00002005f0643c306400002705e0653c202700001805e0633c13c100001e06b0723c001e00001e0390403bf3bf0000170500563be05600001704404a3bd3bd00000806b06e3bc06e00000803903c3bb3bb00000801701a3ba3ba00003805c0673b93b900001605c0633b83b800001604304a3b73b700001602e0353b602e00000b03803d3b503d00000405c05f3b43b400000402e0313b33b30000040100133b23b20000400640673b13b10000290600653b03b000001a0600633af3af00001a0320353ae3ae00002805f0653ad3ad00002005f0643ac3ac00004406b0763ab07600001e06b0723aa3aa0000170500563a93a900001704404a3a83a80000110500553a705500001103903e3a603e00000806b06e3a53a500000803903c3a43a400000801701a3a33a300003805c0673a23a200001605c0633a13a1,
0x1f30910973a009809f3a902a04e10d11204b21c00021c20a21e0e220a0002110910dc0e120a09100020f21221d0de0e72080910002102113c90e70dc21d2110000631eb21e21b3a20600000d30d22092130df06300021a21b0e73c900011b3b01160000850870541170e600000f04710c11711828211b00020920220a10d1110541d500f02a3b011d00011111b11d2811110000d20d40d30360930000ae0900b10943d20b30953ca3cb0ba3cb0003cd0ae0ae0003cd0ad0ad0000930943cd3cd0000dc0e60e81f70dc00011011928211500010d11511628310d0001e41e91ec35f3aa1243aa0003ca3c90b93ca0000b819919a2be2be0003b83a138c08e3d40000870802761e11ec21221f3a105c00008708027623b2452692743b809200009205c05f0600633d405f00009205c05f0600633d33d300009205c05f0600633d23d200009101601701a0633d101a00009101601701a0633d03d000009101601701a0633cf3cf00009000801a0603ce09000008f00401605c3cd3cd0000ab0ac3cc,
0x4b29527e1cf30e30d1510af32c2a934734517216934234615a15a0001721732af1720000b315c16f1753303300003433453441753450000b20b40b53473470000ae0ad0b00b12a92a900015915815b34134100015e2af16433433316916c17034916900017816434616400015e16b16334215e00033433317116915e32b15e0000ad0ae10c10b1120362750a127e29510d1140dc05c01711f30d0af30e1511cf08e12112217417632a32c16215f0b12ad33816017833432c0003312af33b1763331701760000b20b40b532e1740001721601743313340b23310000ae0ad2d82da2d915101700010c10b1120362750a11142950a021122808e3900c725b23410925b00010c0a10a011428210d11204b21e0ee0ef2573b20a321100010610826e1080002510ec02e25d21e0001ea0d91e50dc1e309927704f0071ac1aa0fd1aa00024504f0fe04f0003900c70070070000991e523e0021a939027700027709f0a12462472203b30a100010c29b28411410b00010d10b10c04b10c00020a0dc21d,
0x1e51aa25b33b33708e15a0fc0fd26c0920c733b00023424a0f815a00010d11408733724c24a0ec3370000fc0fd26c2730fb3b92703370003cd0ae0ad10b1121d71e310d0361141ea0dc05c0d91e51aa25b10c2750a10de20828204b29524624733b21e3b30ec0ee0ef27e24a25410826c0c71b401712911f11e30e30d0af15130333b0003cd10b1121d71e310d0361141ea0dc05c0d91e51aa25b24724610c2750a10de20808704b29522808e1010c70ca24a24b2361f91f710610910a25025d27039601712c12912711f15a3373d233b35f3453400b533b0000ad0ae0b80b00b12a92a509012418c35f35e1a735f00012112217433b3381601630b033233b0001ea0dc21d10d11405c08e0ca10c0a12081e333032f12112217433733c0b116233d3370000b320810d1141ea0dc05c1e310c28208711204b33f0b134132e32f34832f0000ae1ea0dc34115d2b23410000b317017334834800033f3450b533f0000ae0ad10d10b1120361140dc05c01711f08e3960c723610610c2750a10de087,
0x11e30e30d1500af1513033b30000fa0fd0fe2600fe00010210b11203611410d0db1d905c0d90d62022950971e409909b04f0071ac1ab0fe1ab00010210b11203627510c0a12950a033708e15a0be29500010d10b1120361141020db05c1d929527510c39521122808e0c70c823429500010d10b1120361141020db05c0da10c28204b29527524624739521e0ec0ee0ef24a2541081c50c83950001020db0da20010d10b11203611405c1d910c22808e0c739523439500010b11203611410c10d1021e11cd0dc0d82091020000ae0ad10c10b11203627533b0970a11d710d11408704b2950de2081f12090980d90a021125b22808e1c91f42010c709d3862362340a325125026210210a1090ca25e27033911f1202d12f32f41511020000dc08e0970c738626238c21d0d91f90983390b33303292a933f33900008e12112232932732817332900008e09709835f1211223390b03293273281733390000973393250b53390003d235f34734035f00010b1121d703611427510d1ea1e30dc0d905c,
0x2b40000ad0ae2ab2ab0000ad0ae2aa2aa0000ad2a72a70000ad2a62a60003cd1461460003cd1451450003cd1441440003cd1431430003cd1421420003cd1411410003cd12c12c0003cd12b12b0003cd12a12a0003cd1291290003cd1281280003cd1271270000ad2f82fa2fc14b16f0000ae0ad2f52f32f41513470000a32240a532d0000b317017833a33a0000ae0ad08e0a139001722424e11f0a330e30d16f1500af1513471211223291740b032632d1720b00003cd0ae0ad08e1cd0e70c72140ca2512532150e83c920a0e40e02062041001060a12821e239001722424e12a12711f1280a330e30d2fc0af15116f05f3471211223291740b033833613713a31d1682b02b116116100016616516e3352ac1681680002a93473403470000b33292a934733f33e16f16f0000972771060002771e227700011410c24710624a0ec10122822800023c11410c1cd10d3b310625221e0c808e1060000ae0ad23c0a12472461cd0e70921090c81c508e1ad0dc0e43b30981e73c927e0e120601711f,
0x30e30e0000ad0ae30d30d0000ae0840840000ae30b30b0000ae30a30a0000ae3093090000ae3083080000ae3073070000ae3063060000ad2fe2fe0000ad2fd2fd0000ad2fc2fc0000ad2fb2fb0000ad2fa2fa0000ad2f92f90000ad2f82f80000ad2f72f70000ad2f62f60000ad0ae2f52f50000ad0ae2f42f40000ad0ae2f32f30000ad2f22f20000ad2f12f10000ad2f02f00000ad0ae2ef2ef0000ae2ed2ed0000ae2ec2ec0000ae2eb2eb0000ae2ea2ea0000ae2e92e90000ae2e82e80000ae2e72e70000ae2e62e60000ad2de2de0000ad2dd2dd0000ad2dc2dc0000ad2db2db0000ad0ae2da2da0000ad0ae2d92d90000ad0ae2d82d80000ad2d72d70000ad0ae2d62d60000ae2d52d50000ae2d42d40000ad2d12d10000ad2d02d00000ad0ae2cf2cf0000ae2ca2ca0000ae2c92c90000ad2c12c10000ad2c02c00000ad2bf2bf0000ad2bd2bd0000ad0ae2bc2bc0000ad0ae2bb2bb0000ad2b92b90000ad2b82b80000ad0ae2b72b70000ad2b62b60000ad0ae2b52b50000ad0ae2b4,
0x20f21509709e01c22538820d39f1d21ca0d734c0000b609709e09f0c50ff0dc0e10e520a11d20920d38d0ad0db23a27327425e3781f81880ca0ad0000b60970a10fb08e1000b01ab09423010d1142821cd0e70c72142150e80ca3c92530cb34c0ad37637737819e2530000a322a0ad0000b61a419e18836c1880000b60b70b90ba3cb38037b1a434c00010009708e0db0da1ab21d2152300d90c710921b2120c538c26f27310a1ab0000b610009708e1241250b00db0da1ab2002152300d90c710921b2120c534b2570ba34a0b000010008e09423010b1140b00b00000970c81f80e30e40c121d21225e38c0940000b612512409708e2821cd0e70c72142152040e00e80ca0e420620a3c925334b0b00ba1ed3600b00000b60940900b10b600034b34c1a11a03603600003cb0b60b93553550000ad2be2be0000ae0900900000ae31f31f0000ae31e31e0000ad3163160000ad3153150000ad3143140000ad3133130000ad3123120000ad3113110000ad3103100000ad0ae30f30f0000ad0ae,
0x9f09a09d0a33c53c50001d61d01d406538800009720a0dc1f309809139221d21f0e220738809e09f0e723a10c22e23111105510e1d404b10f23a00009720a0dc1f309821d21f0e220738825234712038f1fb09e09f2230a522539b23223a0b70b90ba2b737012523a0000b609709e34a37637819e23a00009709e20a0dc1f309809f21d2321e010d2320000b609712512434a34a0000970ff0c50ad21520f1ed38d21f0e70e22132073882512520ca0ad00009725e10727338b10525f1ed0000b60ad1250c50ff0970dc0e10e50cb20a11d20920220d38d0db23a24d27327425e2611f82231090ca25f1883cb24b1ed39024e36519d37505719c19736e0ad00009709e39d35512424b00009724b0dc0cb0ad20a24d38d0ad0000ff0970a134c22309824b1f338d24b00009e2780a10a100009e09f0a32232230000b609709e34c10d11437619e37808508711734c0002822811141140000b60c52150ff09709e23237819e37628134c34c00009705423211138d08508721f1f31e0076232000,
0x25208e25d1b20e53840cd1b01f01f42270a534711e1202d62d60000b609709e25d26538c20a0dc21d21f1f338b0e70e209839209f25c27038e1fb10326b1fd0a009a25125209d2231c938a1013471f91cb12023a26337734a1030000b60b70b90ba2b736d12526300010c1d410f11023704b10e1fd00010309725d26538c20a0dc21d21f0e21f309838b39225c38e1fb09e09f20738410c3883a93a823726b00009709e09f0a022522339b38400009725d26538c20a0dc21d21f0e21f309838b39225c38e1fb20709e10338438810d10c11401939b10300009709e00e01c39b38800009725d26538c20a0dc21d21f0e21f309838b39225c38e1fb27009e09f2070e710321638a26b2510ff0a026010c3881030001fe1fd0d81fe00026226325d10025d0000d80e00e11f90d80000970c210338d26510300025e2652661012650000c20e509709121d0e33c51030ff26726c38b10300009709e1f309809f21d21f0e220a0911ed25925d38f39226038810d10c1021e03c50a03c500009709e098,
0x20009a39e1f50cd04e11110e04b3840000d810c2d602a1110cf0460ce21521a0dd38400010110c08e09c09709e39c39b2d602a2301110cf1090462091bc0ce0e41c510a39c00010f1100462d600009709e1f009a1f50e50cd2000e339e20904e0cf39c00009c1b210c08e09709e09f0fe0f825922e0f939c1ba39b1fe3a41fb1b60a43a329010f1100cc2381bb0fc3a400009709e39b0fe09c09f0d82001b839e0d70a41f51f43a404e11110e04b3a40001ba0d81ef2150d60de1f81ba0000d70e21f81ef00009709c1b20f910c0f822e0fe08e09e1f039b1ba0d81f339d05411110e0851182300360fc39c1c51f71f20da39c0000f810c09e09f0a22290f90000fe0f80f926c0f800009709809c0fe1af0d81ae0f80f926c09c0000970981ad09c09c0000970a108e09e0a02d61ef1b21f53841b20000970a109e0a025125210108e09a1f03841ba0d80d70d62151ef0000970a109e0a025125210108e2d609a1f03841ba0d80d70dd2152d60001f01ef0d81f00000970a109e0a0225223250,
0xb609709e05411108511829002e09c09f3b705625c3ba2850870e31d41da0d80e21e02120a537035312412337636419d19c3831e00000b635535319e3530000b609c0b70b90ba3cb3701a41233583700000b60970e50ba36d3571230a50000b609709e35412412336437619c19b3830e500009e25d26510d03e3b80850871173a400010d29608011303e00009738439e09e09c09f2651f03a40e303e1b710d10c1020a011809a1b00460853b41b700009738439e03e3a40e309e2650a529000e11811939c08504e3b43b91b724f0e50fe1b81b700009738439e09e09c09f25d2653b805411139c0561183b725c1d43ba0d80d72851f50dd1d910e0a00a51b00a500009e25d26511401c0153b839e00010c1141140003a438409709e26539e39c03e04e10d11204b03e0002001ff0e53a40001f038409709e09c09f25d26539c05404e3b803e3b900e1b73b403e0001f009709e09c09f11104608504b3b410e0a009a1b039c00009c09709e08e1b210c3a425125210122e1ba39c0d838439b1f0,
0x9e09f0a010c25025d2850f93ba0f900038410320c0e42120e30910972651fe38725125224f0ca38d2182060000d80de21220b00020620b20c0de20c0000e93841ba3840000f82512521010e90000973843a439e09e09c09f25025d1b70e939b3882853ba3840002502590f82500000973843a439e09c09e25d2651bf3b829000e1181193b40800e925224f3b929d2510f60e900004b09e09f0a00e90f802710e04e3b90df0e31bb1c21be0dd0e90001de1dd0dc0df00026509e25d3b839e3a429011908000e3b41182572583b90fe29d2512520f62570000973843a439e09e09c09f25d0541110851182900563b725c3ba2851bf03602e2510fe0a00a42581bf0000973843a439e05411108511829009e09c09f25d3b705625c3ba2852700871b710e0a025125202e0f334711e1e01c41bf0dc0d921d1c91cb19d0e50a50ba2123d00df0af1d42e12e82df14c1bf0001421442e12e100009709e09c09f19d0b70b90ba3cb1a418e38019d0000b609709e35312412337636419d19c38319d000,
0x10c3a43c12351131122841030001140ce1181023c10000e90f924a3841e40991e91e51ec0de25025d2652520fe3c10fc39620721d0e30ea10d3a423b2381170ea00020720a0ea39e2570541d60cf0ea0002520fe26c0fb0e922e2311110cf23b2381d411c0ea0003841e91e51e41ec25025d38e3903c12520f90001e71e50d91e50003841ec1e90de20820c1fe0910e92650ea24a2600fb24138810c0f93c122e2300cc3c10000e92650ea24a2600fb24138810c3c139e2900cc3c10000e92650911fe3841ec1e90de2080ea24a2600fb24138820c0e31d30f93c10f900009e0a10a03880000fe0fc3942580ea0000fe0e925d2653c10541110eb0852600ea3942583c10003843883840001033880d820b20f38800038410320c09709e0e90912651fe38724809f25025d2080e30e42060fe0a025810c0fc2603881d30f90ea0eb3ba0473880000e922e2301181191de0f90000e93841030910972651fe38724809e09f0a010c20c3880f939b39d0153880000e93841030910972651fe387248,
0x4608504b3ac1030003840991ec0e71e90de1e70e925d11d1bc3c91091c50fc24a2251ac3a439e09e09f1331de04b24831b0003bd1182901330001090e91e71ba08e24804b2360fb3982251180cd23010b22500010c10f2303980003840991e91ec0d20d028407510e2480000fe10a2511090000fc1092520fc0000e91e71ba3840dc0e41ea09900038425025d2650990dc20a1ea1e73960e420c1e70003840e925025d2651ec1e91e40de1e50f909924824a0ea0c70c810926420820926c3983960d91f920721d01712c12930910331b13322e0ce1181d409900020739e2570ce1d61330003841ec1e90de20721d10331b25705408511131b0003841ec1e90de20721d1031e51e42082090d91f901712912c26426c10a0e926522e2311202351110cf10e0460851d41cb17f35d0b70b90ba3cb35b3d01800af2ca31b13331b0000b609e37736612535d00035d0b70b90ba3cb35b17f17f0000b609e35d37637819e35d0000b61251243670b81a419e35d35d0000b609e263377366125263000,
0x25d24a2600fb2521b43470ea0003840991ec1e90de0e91e71ba20831b3c608e0f910317f2350cf29c0cd0ea26411e13813800031b3840991e41e91ec0e91e71ba2da1452de2db14214f2e72640003840991e91ec0de20831b0d90e71e70e925025d12c1c30fc24a2602f30fb1311b42f41380000991e70e92501c51c30fe10908425126030a3091531c30000e91e71ba08e2350cf02a29c11209938425026423613823410a0ea0fc27012c30930a0841530ea0000e911422e2350003840991ec0e91e71ba10f0cc0d328217f00010d11102a0541160f900025025d2650f910d11100f02a0541193c601c3c60003840991e91ec0de20831b0d90e71e70e92501031331c50fe1092512521a926027039e2571180870f629b0360f11380ea12c30930a0841530f90000e91092603840991e41e91ec2502da1451462de3091420ea0003840991e41e91ec0e91e71ba11e2da1452de2db1381380000991e73840e925d0fc24a2601091ac09e3a439e09f1331330003840991ec1e90de2080e71fe1de,
0x1e71ba25012c0eb2521bb1aa1290fc39e3093a41191c50ce24804b0eb0000eb38409912c1ec1e70e92500e72251c52520fe10908425126030a3091532520003840991ec0e71e70e90fc2601091ac39e2251191de04b24822500010d11111902a1190001e72251330f908e2250000991e71c52701092520000e90fc1332602252250003840eb1ea3c90eb0003840991ec1e90de0e91e71ba25025d0d91f90ea1c30fc24a1bb24109e39e09f2523471b438810c0eb0cf0cc02a0eb0000e90fc26024a1e725008e11f1330eb2ef0470eb0000e90fc24a09e09f2601091e73840991ec1e90de1bb25025238826508e11f1330eb2ef0472520003840991e91ec0f909309226500038409912c0e91e71ba25026c1c31090e32601293091c30003840991e90d912c1ec0e91e71ba2500ea0fc1c30e31aa12930939e3a42652701b40fb0ea0003840991e91ec1aa39e0de1e708e3a42571d41191180853a40000e911439e22e39e0000e91e71ba2502650ce0cf04704e2a106711a2382650001e70e9250,
0x3a410820a0dc21f21d0e70e21f31051bb10400225426909e0ff2462f309f24e1e710d11111902a00f01c11530d3a511f0020003a420a0dc21f21d0e70e21051bb1042540ff0021f309109c2461291e710d11111902a00f01c11031f0a111f3a32460003a414614520a0dc21f21d0e70e20af1512ff1051bb0f810423c25423c0003a420a0dc21f21d0e70e21051bb0f81f30910ff2f623c09c2461291e710d11111902a00f01c11031f0a13a311f23c0003a410809e20a0dc1c021f21d0e70e21051bb1042691c609239e11401c0153b808e2360d21e70001083a420a0dc21f21d0e70e21051bb1040921070d50ef08e39e0003a409e04604b3b20d208e1070001083a420a0dc21f21d0e70e226c25830025c2700ff2f41bb09c2ff1292ff0003a41071081080000e93841e71ba0991ec1e90de1e513820a21d0e31bb1aa0fc39e3a41190ce0cf0852572382371093a40001e713811e0eb1380001383840991ec1e90de1e40e91e71ba2da2d826414514c2092db1380003840991ec1e90de0e9,
0x226c2580fc38423708e2570ff10025423c00010820a0dc21f1f309727700109b1ba00025709e0fc01c0e909f22125700010820a0dc21f21d0e22071190ce2382570003a410820a0dc21f21d0e70e20f81bb10526c1090fb1090003a410823c14614520a0dc1c621f21d0e22070022581092f80010fc38423708e2200e901c1190ce23823c00010822222000c11022000020a0dc1f30913a33a900f0e900020a0dc1f309127900e2853a330d11f3840003a409e3b43b201523700009e0850463b409900010809e25820a0dc21f21d0e22070e710d3c10850462383b40fc00010825826c20a0dc1c621f21d0e22070e725c2700ff1bb2461093c108504604b23806410900010820a0dc21f21d0e70e226c2700ff1bb25c1c61f30911291091d400c2903a91090001083a420a0dc1c625c26c2700ff21f21d0e70e21bb1292461090ed2ff28a10900010820a0dc21f21d0e220708e2380cf0d510f2821090003a40ed0650152ff00005423102a00f06512900010d11105423102a00f065246000,
0x27026c2580ff2600072570fc23727900e2850e92ff1d425700010827225c27026c0ff26024620a0dc21f21d0e22070e72383c12571fd1d411c1182822570001080970012450071e90070003a410820a0dc21f21d0e22070e710923c3841051bb1041001c029d08e1ba10d3c109204b0d21ba0001ba20a0dc21f2200e901c1192960800d21ba00009e09f2202200001083a420a0dc10921f21d0e70e21051bb1001c026a1042692541ba09e1c62832f029d0ee3b901529d00009e2973b702e29d29d00001c2971190d22962970003a41091ba20a0dc21f21d0e70e21051bb10425410026a28311f2f02f000009e10c03d0ec2832830001083a420a0dc10921f21d0e70e21051bb1001c01042692541ba09e1c61d63b83b901c29711939e29624924e09f2f32f031514b2f00001083a41091ba20a0dc1c621f21d0e70e226c2580fc1001bb38423727900e2850e911f1d430f0ed2d628238400010810926c1001ba20a0dc1c608e2573840000ff1002541000001081091ba20a0dc1c614623c14c,
0x3af22f0001082332383a81350001083a426c2732f51452f82fc14f1423083080001083973122573901ec0972582733871f009821238c26925c2702f42f53991353990003a40970980fb0c409a1f82ff0001083121ba26c1002582730e21f10072ff2690c71e82130983870ca39026f25a38d0fb1f509a39000010820920826c1002731fd3961e825a0c62ff0000dc0d82093120001083a426c1002582732572720fb2ff0c139739423e1f00da2001ff0dc0d80db11d1f71f80c82692540921fd39a12a12816f3010af12e3120d30d402603629b3a51130bc22b3970003a41082732583940c10da2000d80dc11d0db1f80c809211f1ce23822211c1173122903120000e70da1f80da00010825726c10027225f2ff1fd12a0dc0c61e92ff00010825827309738738c1fe1fd0000f81001000001083a426c27225f24a16f2ff0001082732580993940c80921172371ce1ce00010827325c26039727200010825826c2732002153931ba0003a410820a0dc1f321d21f0e20e72071ba0c40c325c272,
0x2a11110850001083121c50972ff09e09c09f08e22c3a11f206606600010803e2ff01c2901191182382ff0003a41080e33121c51c709c09726c10027325f16f1451bb1ef0d71fa0dd21307703e2ff01c08e1190ce23807700009709e09c09f3d406608e11f3992f207707700009709e3a039f0660660001080da1c50e40db1f80e30000e30da0da0003a33a822c22c00010825827303e23700e2ff0003a40f005611401c39900010825826c2732573973123901ec21209738738c1f03992ff21738d09a26809a0001082573973903121ec0972582733871f009826c3990fb09a1f82ff09e09f21238c2691ba30838511f22f2fd1421433030af31f2f205c1df11109a0001082092170dd31231f1112331d930d10e22431f0003a41083121ec09709e09f26926c1451462f82fc14c14222f31f11131323322f0001081db11b1df11c31f23831f0003121ec09709e09f2f11db1df0f422f0001083a409709e2582733871f009809f38c22f0bb38511401538500010826c10013510d11122b22f054,
0xe70e22a11bb08e1020ed1142372d63880a32940001021d41020001141d21d20001080b63a425827336736519e2170001083a409a1f20770972ff09e09c09f26c1002582732570dc0d80e431211d1bc0db0fb1f739729308e2383a139f08709311c03610e32d2263a31f028c1453550b70b90ba3cb2bc37d1a719f1253722940000b609709e09c09f26818e3673551233550002940b81a419e18e37e18e0000b60973663541232680003a42f82fc13028c0003a40f00f211429328c1d23ae29300011d09709e09c09f0e63a108e1d53b410c0a339700010820c2701c50e40770000e43120e40000e70e220827000009a0e33121f22121f200010809a0e33121c51c70972ff09e09c09f26c1002582732572a111f1f208e25c2702602f42f524615114505c0993131171291f20001082570972ff09a0e33121c52a111f1c709e09c09f25826c2730fb0773080661f23b40a32d610c02a1112f105c1452f21f200022c05c0e62f22f11451f200010d11901522c00009709e3a03a10852a1000085,
0x2300920873082472170ba3d00af30030114b28c0001080b609e2581c835d21719e1253782170001080b62943120db1271e20e41f720c0dc3c909a1a926c1001bc1eb12a11927709e2281f225825728c0920873af00f28529310e2840d01283010af3d00ba1c819c19819b3751231253780b819e35c36219112d2c228c0001080b626c09a2941a91000dc1bc0fb3120db1e20e41f720c1eb12a2772281f22580930d40d312828c02602a3012473a32930af2853d00ba1c819c19b38312536621728c0003a40b609e3653761251c80001081001ac0dc3120db1eb1bc2770fb2770001081f203e2ff01c2901ac1190dc0802961eb0632280001081a926c08e1f203e2ff01c2451190802960f31f20001080d81c51ec0e21a90001083a408e26c1002582731f20da1c50dc0e40db11d1bc1d20fb0f01a91c80df1d53b211810c00510b0a32281120361f20003a410808e3121bb1021ac0ed09e1142370152d63b82822690f41f20001083a409a26c10025827325709709c09e09f2ff1f20772941c5,
0x3a41081051e12411ac2770d81e10003a410508e29410426025f24a34711428a01c09e09f3b730d05602a04e11030e0df1510da2f23121e81bb1e10de1e10003a42942812820f626d26a0fb16f34714523e2f20a134700010811401501c2692742453b82940003b809e3b800025709a2941f22282471a911428a0153af2280001083a409a29424726c1a927709e2281f22582571190e710c2791170873af21727e3b21a900020c0770e41ec24700010826c09a2941a92771192791180e710b11203611708710c0a12281f22573af2170dc1c51e43a82170001083a427e26c1a92770a109e10025812a1bc0fb32d2472170ba3d00af30030114b21700010825827309923827900010826c09a2941a927709e2281f210025827328c1c51ec1e40e72701ea1bb0ed25c1293a927909f2212370e70001083a411926c0fb2930ed0f002a0ed0001082382203a82930001083a411926c09a2941a92772281f21002580dc0e43120db12a1eb1bc20c1f71e20fb28c04b11800c02a0363a32930d428522b,
0x3a41051e12303981151de1e10003a409e10524a09f25f2603b70561de02a1151e10003a411401528a01c22810523e09e2573af11f12b1d510426025f24a09f30d0af2f230f2f52fe2822551e13b705604e30e15615416f30426a1540003a410525f08e23038b1153980df04b10e1e10003a414514c2f82f200010811401501c09e2692743d41d50001083a411f11428a01c10523e1e12f21d526e2600f810429422030d23930f14512b15130e01f11123610e3141280de1d20c20c321a1cc0d912b00002a04e11c01f00010823b2391112390001083a410511f1e12f226711401501c23e1d524d24924a3b80f810422001f12a0dc0c41ec1e91d20de1d50003a410811428a01c30d0af26a01530030414c14b14e14730f28223b01f11023401f0001083a426711f11428a01c09e09f30d34712a1eb2f814c30f2821d50d80de1e91d50001081d511d2f110e2361d50000dc3921e43470003a410026025f24a16f12a0dc0c61e92f20001083a42410012452431000fb25f23e16f2f514523e000,
0x1081190990ee24924e2f32f42ef13d21b0001083a410510026a10427426923e09e3ae3b83b70852f10001081190920f82542742691002361543af3a30850e61f034721b20d3ae2f13551e91e21e30db3ae0001083a40b620d1191002360e610e0851540f809e38c09c22335524e2f32f40af15115034f17b12534e36b3691983550001a01a12c734e0000b637634e17b19c38317b0000b609e18e12312534f34f0000b608536f36d18e18e0000b60850b70b90ba3ca37d18e12536d2f10001082740d20d121b1f81eb38d0dd1c71f10db21b0001081190921542742690e40ce2151e40d238c1c734700020c0e421220f0d21540003a410822810523e25711401c28a15420c0e421220f0de2081e10f81041002942542202390f90922360d21e10003a410820c0e421227020f11f08e30d0c221a1310c40d930e2391cc01f11110e2362390003a415420c0e421220f0de20827011401528a01c22810523e09e25726024a09f12b3b011f30d2f230f2821e11e100024a25f26002a23039912b000,
0xa23625720d0e43120db1f80d22742690f811300f10e2241543962852f32542f413d1501510af26a09e3d41e212829636b35136f36d36e1a43510001231253513500b83510000b70b90ba2b535b1232960000b636f36d19e34e0003a40b609e34e2f136b37612536b00019c19b2c62f10001081501510af11909211309e29011831c08511f13d20d0600dc13d0003a410810510026a1191040920f825427426923e0ef0ee28308500a0993b824924e2902f32f40af15115013d31c00a0001083a411909e00509f2222493b23aa0001081e11192281040922572f111f30f1453aa30d15114c30e31104e29c11829c0003a41080b611910409230f2f10f825427426910523e03e01929629011821b08e17b04e0df30e0da0c01513122083d038c3960ba24e1c819c19b3831253aa3670b83aa00003e29011808511929614531131414f14231e17b0003a410811910409210010523e2f129620d03e2903121183b00852f100010815427426934738c1e91ec0d220d0001081c71c00d23470003a4,
0x1002363aa3151431420f811300f10e22428530b3163070af14b31c2ba2903070001080b60f811910023611300f10e22430b2853d03070ba14a1c819c19819b2cd38318f18d1252c93691a030700015615730b30b0000b63aa09e3160851401c82ba12536636719e2ba0000b63782ba19f2ba0000b60b70b90ba3ca2bc1a719f3812bd1251a436d1400001083a40f82281e110523e3aa29c00a11910023610409211300f10e2242542692492f32f41511b031514b3112f71561b00001083a425722810523e1e11041001193aa29c00a2360921132850f800f10e2242692492f32542f413d26a27411f15420d3960e43120db1f81f71b00d43511400ba29634f1e21b00003a40b610811f3510851e111922810409225710523e1003aa29c00a23620d0e43120db1f71f80d40d20dc2742690f811300f10e2241543962852f32542f413d1501510af26a09e35512a1271e212836b18e12312535037637c3520b819218b3d33cb14019707b1400003a41080b61e111922810409210010523e3aa29c,
0x3661253cc04b0361183660003202b61252b60001452f22fa36a0003a40b610523e09e2fe2c01523050af14801a2fa0b515705f0b32a717333a2aa1220b13203200000b61c83aa3063823cc1953cc0000b609e37836712535b0001190850871181172301270003a41080b622810523e1e13aa11909e2570f810410026927425409226a29c00a23611300f28510e2241b032d30711f15420d3960dc31209c0da0db1eb12a1271e20d20d312829030636a35b1c834e1251233500b81813d33cb37819519413b2c21280003a40b60b70b93ca2bc35b1a719f1232bf36c17d35b0001083a40b610523e10427411909210026a2363063d00af1540f814615114c3003830b70b93ca35b2bb2be12319336a36a0001082741190923061542693aa1c834e1251233500b81821813cb07b19518a3833830000b60ba1c819c19b38312536636719e3060001080f811910023611300f10e2243aa30714531131414c14d3063070001080f811910023611300f10e2243aa31530731114b14d306307000108119,
0x18411811702a1890003d00af04b04731a37d13e1840003a416f30426a3040001080ba3d00b70b92bc1192551842f509237a1502f42bb1891890000b60b93cb0b72bc19f1a737f0ba3d00af1a80900b40b13cf11917232219337a04b04731a37d13e2ca2c91a337a0000b632232116a3220001083a40b610512726025f24a36a23e09e3052552f52f32740af2c80b83d23d33cb3780b312509536f0b12ab17017917819514b2f136c19719607f2c61a20950003a42f72f81571950003a40af37119c2bc1952c014b2f71522c819e2f81573d32c80000b63a410523e09e3761252b53713721973710003a436a10523e09e1c836626d26a16f3050b819f2bc1952c02a72f72f914b3050003a415715605f2f60b314b2a701a17033a0b51731222aa33e0b12a70003a410810523e3d335b1572742fe3050003a410836a10523e3660b83d335b2742fe1551573052fa0af3660003a410523e1c836a19c2bc3661953660000b619c19f3ca19c0003a41080b610523e1c836a1192b627409235b19e35d,
0x12b09211f0fb1540600dc20d3471f33920600001083a425722810523e09e1e11193aa12826025f24a36a3730ef0f008504604b04704e3b21120ee25512b24f2f52ef0fb09211f20d0600dc1280003a410524a11923e3730463983882233730003a410526025f24a36a23e3aa0950b70b90ba0903cb2bc3cf3d00b10b419f1a81a70af37312537f2a614214314b1722c92ce2f72b818613f32237e1933730003a40950b93cb0b710526025f24a36a2bc19f23e3aa1a70ba37312537f3d00af1a811937d37a04b18431a2a62ce2f713f2a60003a40b610523e09e0b93cb0b726025f24a36a2bc19f3aa1a737f37a04e3791901930900b40b118905f0b307e1442a61770963231672a600010808023b07537d2fd00f23611237d0000b60ba3d01490b93cb0b72bc19f1a737f26025f24a3731a811937a04e1843792c91901a318607e2c314707e00011811702a37a0003a41080b93cb0b710526025f24a36a2bc19f23e3aa1a737f0ba3733d00af1a811909e14e1893041441572fe09237a1862c9,
0x600001f42011ef1f40003a41fc1e50970ce38608e1f40001fb1fc1f40d71fc00020a0dc21d21f0da0e210220b0001082051c50dc2190003a41080601281e50973aa1190f810026c26723610510426a27409225411313d11829000a08e20b38c38a38b21938a00020c2390e41d020f20b20b0001e509715400a2a120d2050dc00a0003a41080f810026c10425411909227410526a0602361281e509709e08513d24e3063d02f630711f00a20d39d0d81fb13d0003a41080f810026c10425411909227410526a2673aa30730f3070003a415114c2f62f600010808511906010023626c1040921130f82542671281e50973aa2f32f415113d11f08e30f1d11d00c013d00010811909227426709709e15400a13d3d413d00010815426726c09720a0dc34721d38b00a0003a41081281e50973aa09e3b22562580ef0600f810400a24f24e2743ba21b0600001e61e51e500010825826c27308504b0640640003a41081191050ef23e26025f08504b09e3aa0f036a3b204704e2550ee1122f52ef24f,
0x1040a32942d602a2340d10d10003a41081281e50971fc1f63860dd20239f0d90e40ce3c111401528a01c09e09f09110921d1c61b10da11f3a021c0a910026c2671e73b81102230a60650003a411401528a09e09f1bb1050652791102230a90a90001083a40dd1281f60e40ce3c111401c1e509709e20f2041c00da1002131bb1b910511f2a13a039f21c27928111039f0001280ce3c111428a1e509709e09f11f08e2ef11f0001081281f60e40ce3c111401528a01c1e509709e09f0d620f2041c00d70e210021f3a111f08e2ef25a1b10fb0dd0000dd0de0d61fa0d60002012031f60d61f60001081fc1e509709c09824d24938720a1f30dc0ce0001081281e50973aa11906004611838a0da1fb0ce3c111f28502a13d22a1f43c10001083a40ef26c1002ef0f025a13d0002011ef1fb0003a41190462050dc21d38a0ef2191ba38a0003a41082052040d91f61190461fc1e509722a38608e2190cf37310437a09238a0001081191281fc06038a37327326c2582381f42052042190dc39321d,
0x24925810523e09e09f0e40c320021d1f911d20921a0c224f0f80a010c12b2d610f0851de3ad2f70001083a40e42580c321521d3891052490650c40d926e2600ff0c20f810426a1f924e2742d42d515514e2f71f90001083a425810523e2492560651e51fc1f63892052040c40d60d926e2600c20f81fa09d24e1f12f32f40af2f61502e43890003a41081281e50971f60652581310d60dd2043890650001083a40652581052561281f60e40ce3c11e50972022290c438926e26021d0c20f810424e1d52f32f41311310001282020651f60e40ce3c11140151fc1e509709e39f0d911f22939d1091f309d22900010825611428a01c0ce1e509709e09f0a72291b93ba22900010825811428a0ce1e509709e09f0f81041b12940a722a2d611102a0a70001080652581280ce3c108e11f29425510411f0003a41281f60e40ce3c11fc1e50973860dd20239f0d90650d111f1b91b10f80650003a411401501c09709e09f3a139d2082120771050d112b0d32d62820d10003a410511409e09f0f8100,
0x26036a2f52fe1b92e20af2e62fa1573040002560652e22e71571553042e20002560651421442e23041552e20000e43121f80db2d40002d42f72561c72560001081c70e43121f80db1c70001083a425624925810525526036a2f724e2f30af0651e40dc0d80e431238920a3c92020db1441501f72f82ec2ea14e2560003a41082581051b81e21bb0da2e42151422e31e40000d60e22151e20003a41082f724925624e2f30af2d425810523e0650f810024f2f42f61501eb1b53891b81c02e40d62091f10d909d2550000dc0d83122022e83890001081c71b53120db1b50001e51e32da1ec1eb0001eb1ec0dc1ec00010824e2490653892f72cf1e32f700025524e0f824e0001e31e41e20db1e30003a41083892d427425810523e2492560652f70f824f24e2cf1f338c38d20c2101f93c92f70001083a43892d427425810523e24925606526025536a2f32cf1f338c2d520c1950e40c32f714b14921521206f2f700020a1f30dc1f30001083a425810524925610426025536a2f52d40001083a4,
0x10809710026c26710438c2742fc0001081c730410010426c3040001ec09c25630414506e2f22fc3040003a41081ec09709e09c09f1c72d421226026125a24610527905c2ff1c53a011708e23728506e06e0002d43042f81c71ec09c1952fd3040001083a426c1c01050d61bb2f80003a42f70af2d41c71ec09c2f52d625a30421f25606514214b3032f825f1bb0d62150d71fa3d42fe1951562ec1950001081ec09c2d421f2120972732ff0663d43d40002d41c71ec09c2f52d625a21f2120652f72fc2e61572f700010825a1b90d62151c00d70fb1b12d60001083a41ec09c2d421f21209709e2562fa2f826725f2fc1052732ff1c52a108e2d62373b21142fc0003a40fb09e09f0a310c2d628502a30d0f00f213c2d60001083041ec09709e09c09f1c72d421f2122560652fe27326c2ff1c50fb2a12dc08e1f10d62f73b40a310c2d602a1d70f22f700022c0e61d90f22f70001ec09709e09f2d421f2123d405622c0e63d40003a41c71ec09c2d421f2120650da0e32152001051040d625f,
0x2720001083a42412452742691f82560650ce24a1052721e31eb2d03900da0c139420c1ff0172720001450650912d02d814c2d00001fd0981f327200010824126925606536a1eb2dd09120a1f33923860001082452741953871fe2dd0001083a41f82560652dd0911fe20c2700e42151ba0c71051042d124126724a38636a1eb2410003a41081f82560652dd1e51e31eb2d81450af14c3002d02d126c3901002722dd0003a41051042602d10001f806520a0dc2db1e22072d00003a41f80650972f220a1f30dc0982d11e21452072dd2d014c2dd0002fe0971f82560652fc3871f01fc0982cf2d12d825a2f22f20001083a40971f825606527324d10510425f26036a2d12fe1f01f33862d31f60af2fa2e61572fe0001083a42560651ec0972d421221f3042fc19530327324d26110525f38b36a2152002fe0d63861f61f80d92092e20af2fa2e61571f80001081ec2d421221f3041952fc09725606538738c1f01fc26725f0982cf2d825a0af2f230230314230300010809726927438c195000,
0x1c83cc19c1c80001eb1451ea1e31e82de1421411e50b92b42bb17e1931902c42b40001082452743cb35b0b935b00010825624127210026c2dd1e51e31f80650171eb2d021a2180dc38103e01c2901191183861de3810001083a40b625624127210026c2dd1e51e31f806501721a0dc1e90d910526a2180bf1eb2d814c1ff0af1452e03000f82542f62692d027439614614124509e2461d21193aa0921de11c0ef37a23410e1cc2b336f12537c3813cb3ca0b91833810000b81a63813810000b636f36d36e1a436f0001083a427210026c1050ef24111909211c2342453aa0652562dd1eb1451e31e52d80af14c3000f82542f62692d027439614614109e0ba1833791251242b32b30000b61080b83cb36718318518207b18300037a37919c19b3823790000b637e37f3791a537900038610d11122c00f3af24600010824509220d0d404b03611c3860001082452692dd09120a38b0dc21d2dd0003a410824124509e27426906527238627126025a1052f32462ff2f62790921eb11c1fd20b21c,
0x1c80771052742560f80a01b910c0a20a412b2370a80cc08e0a40001080ff0ce1f827020c0e421521a0d91e22081fe2691c80652541b12f32f40af1502e41e90001080b63a41f827021821a20c0e41e22082151c80771051fe0912452692560651e91e31af3692e82ea1442e10af3d02fa2f90ba2712601550ff3d326a26835319e1233650ff0003a41080b620c0e41c81af1e31f82702181e20771051fe09124526925636a2712600ff2f626a3d00ba26835312317a17c3693690001f820c0e41e22082702150910652da1452de2db14214f2e71e90001083a41f82560652412720f810025426c2dd1e51e31eb1452d01c820c2700e40c221a1e92102db2de14f1422e71c80001083a425624127210026c2dd1e51e30651eb2d01f80173810da0e20c33122162461191c83861181021c80001141d201c2462460003a410808525624127210026c2dd1e31e50652d80af1eb2d02741f80173810da1ea1e80d91f52d21452162e515515110526a24526911909204609904b30636f12535b0b82b4,
0x1052ff27910d11111902a00f29411011511c08e2310a10fb3a30ce1b90a92790001082051002450922792790001083a41002691c81f80650da1441fc0ce2052042191b91052f32600af36a2e42e12050003a41081c81f83121bb1051c52791170d511c1d42790001083a41000f92691c81f80650da0a41051c50dc3c91bc0171ae36a16f2e81441440003a41001f806524a26036a16f2e81440a40001083a42691c81f809120c0770e41051e22082f61e90f90a410024a26036a0f90000f911908e2940f90001083a41f81c80772452742560920a42940ef0990a40001083a42f61e91f820c0e41e22082702151c80771fe0912452742692560651eb2da2e809c1421442e30af2fa2f92711482fb2ec1552ea1ee0d911d0920a42940ef0991e900010808e2361540a40001081f820c0e41e22082702151fe2691c80650ce2050a40d92541b12f42f31500af2f62e42f60001081f827020c0e42152691c821a0d90ff0ce0a42541b11e92f62f31e90001083a424509e0ce09f1f820c0e41e2208,
0x1180003a41f81e22791c81051041bb0d10001081f81e22791c825606510d11111911d02a11011511c2810a408e0d30d42081f12132160d90171e51fc0ce0973880d11b31b11c61010a910100010d11102a11501f11911028100f1f81e22791c80f60f426d24c23e26a0a11003bb1bb25f2d60a40a40000d81e21e20001c81f80a627910d11111902a2941150d308e2790003a41080a60da27926c10526a2451c81f82561e709224608e2360d311320d0d229002a23000c0dc0db21410e3c90d42811ad00a2790001080f81c808e0f924509e1f82560650171ad3ae32d1ad0001083a42452742940ef0992460003a410827926c1050f92451c81f82560653122091f11be1bb0d90a61e709237a2da0172d814514c2162db3862461021071180a60003a41081f11c827926c1051bb2091be0d90a60922562451e70f91f81e51f61d510711837a1020cf37a0001080f80f924509e1c825610d11111902a00f29401c11008e2203a30ce1b12230a60a60001083a40f92452741c82561002051f11bb,
0xb63573570000b63563560000b63543540003a434d34d0000b634b34b0003a430030000010827427400010827327300010826c26c00010826926900010826726700010825825800010824d24d00010824924900010824524500010824224200010800100100010823b23b0001082382380001082362360001081c61c60001081c51c50001081c01c00001081b81b80001081ac1ac0001081361360003a41051050003a40f00f00003a40ef0ef0003a40c30c30003a40c20c20003a40c10c10003a40bb0bb0003a41011f81e22790652223b40850460641051042d10d123e24a25f36a0da09e1eb21d20039d3b40001082221011f81e21c82560f72731c50770da0d51f12760800873a83a00051ac3b43b40003a41f81e22791051040ef0f723e24a25f11401c27609f3bd0f70001083a41011f81e22791c80652220da1c521d2001051042d123e24a37325f36a09e1140151eb39d2300461182220001081011f81e21c82081f10d11c52380d52760803a83a02221ac09f22200011c11810f282,
0x2742543b92f80000da31226710509b1ec21238b1c72f81042f800004606410509b21d09e04b10025f24a26009f3990fb0df04e0da0f131239224f2541e206d05c24f0000970012422431e31ec0fb09b10609b00004606410504b11b2803121f510010410829434720d0bb21d2071ef21d00031209e08525f24a26009f39904e3920d61e21e821521f39d3a20d71f51f500026024a25f2082091f11bb39239200004606410504b11b10406300c12b11b00010b11206300004b0852692741083b811329011b0000da1b904606404b0853b03ad11b20010e0dc2d42800630f01082d128000020a21d0dc1b90003b03ad1fc3b00000460641050852561f81c80d123e2461e20da09e0991042d13b224d1bd25f36a11401c09f2f512b0561b90df1161bd0003a41883a40000b63600b60001080921080003a43b23b20000b637b37b0000b63783780000b63773770003a43723720000b63a436c36c0000b60330330003a40b63653650000b63643640000b63633630000b635a35a0000b6359359000,
0x1e33a03a11c50150dc0f01c427d0003a83a32192190002ff2731181f30fc1b900c3a80fc0000643b71000e625f2690ef2ff09e1180bd0c70c808720e1e83a121c0bd0000640ef2ff2582733b71003b827d0e60871172370152850f025a3ba0ce1ce0e91fd1e23a51f01e31ae3870e60000640ef2ff2733b808711725823728527d3b71000e60150f025a3ba11812b20b1fd1e21d41ce09c1f21ce0002581ec06e1fd1fd0003b71001050ef09b25f24a11401c09e09f3bd0ef00026c2672420ef09e11401c3b73b700008504604b0641051bd09b09e21d24f26726a2f810e0f52d126026e2741082460f82833b83b90b51ec2d421f2121b519506400024e26704b0461e21d309d0da1b91dc1de0dc0e40db2021f739611e2ed14314613631a2ea13e3d001a2e60ba2f10b514e2a816d16c2ae0b50000db0e41f72ed2eb2e91532ed0001e224926710509b3122091f11de39111e1c01b80d909d1cc1e501709d0000f00f52810f500024f04606410509b21d09e0850df04e0da2f81e23920f8104,
0x2303a310e0f822439a0001f223810504b0462692b90da1b92741951e539624e1e31082451c81201e21de0df0dc0e410e3c91d20a101712a31131413014b3d030626d26a39a39a0002451f21c81201e23122082091f10fc1053920f810010426723626a2741081132203a01e51e80d20d91021180850461de3910c32492071d21f735b3963060c90b83d036f12522d10e22430f2b71451852b92b900022d04e30f30e15122d00019538b1b93a00001e220831224509e1f22382ff1181020fc3901ba1e53a00fc00009724524209b0c70c81e82450000643b71f209724509b1ec1e22770c70c81e81f20000640ef2582733b71001182ff0e626925f27e20b0f31e21020da0c80771f21c50dc0e41c41d20fb0f03971f200006411827e20b0e62690ef2582733b72d405c1170f32371d91cf0d63931d40e30f30000640ef2ff09e27e1ec2d421f2123a01c51ba27e0000640ef2ff09e2580bd0770fc27d10c1141170a13b208727e3a12191e327e0000ef0fc2ff09e25827311800c02a237285219,
0xdf0af15115031d2e831831e15612a12f13014e38c2cb3cb0b90ad36b37735712431e0000da1b924509e38e3961f01e33ad24b3a437b1251240b60b60000b634b0ba0b600037737b0ba37b0000b809e37219c2bc2c10b918d37719c0001e31f03cb24b0b937824b0000b83a437219c1992cb2cb0000b809e09f36c1a637237f1253720000b836c2c11251a737f36c00031131431d14d31d00010c1131122841120002300630630002b91ff0c839426024a25f0da1b924509e1f211823039811403e11710b0633881272360360c72152040db2533a13af1e322438e39800011816125325300010010426c3940002b90da1b92451f21c81201e22692741081951e51e339624e39a11811700c02a29035b1050c139426c1ba1ff1000dc01722b12a3a330d30f1d214c3111ff00029002a00c24e1082691f22300f810023626a10e22430d30f0af14515114c31430e31129b27f01531d26335b15219e1a40b82bd35b0002692b90da1b92741951e53961e31081f223804b10511339a0d300c02a290,
0x30d30e15130d0000da1b90e41ba0c11180631040f82540c227410026a11229002a00c2451c81201e231330f3153163791d01422492e83061343d031014b31600014531331114c3130000da1b90e41ba0c11180631040f82540c221821a10026a11229002a00c24509e1c81201e230f3153161d01422e813431014b3d03130ba1573d30b837912512436135319e1e334d37900003336119a3610001b908504604b1de3ac1de0002b90da1b924509e1f21c81201e21ff0c839425f24a26009f39808523804604b0631120df10e38831e0d31de0dc0e40db3c92021d21f70ca26d26a2260c517b22b38e39624b3a431431519c1421322e82020000dc3c90e41451463113142ed13031400030f14517b31331d0af17b0000460850da1b90df0473b00df00008039804b0852b91ff0c80da1b928228431e26a0ca2182143b11de0e40db1f731e0002452b91ff0c839424a38839804b1121f206304623808509e09f26025f0da1b91c81201e20c72142152040ca0dc0e426d2263c90b622b3af30d30e,
0xdc1bc30000020a2072db2070001f22b908e1be2760800871f31e50ce0973a109f1b921c3a81b604b1b60001e31f33a11f300006511e0650001f21be23b3940872762b908e1e211823804610509b39224a0da0df09f1b910e3ad3b03881b632d1b60001f22b908e1e21170360d22042381050850d31be1bb1001be00009b09e20408508e0d21541e200c29023010039400a1c01be2790e90dc11e3a13c90171e308500008e0d21541e21180d500c02a29021421520410e0d40dc31229b2813c914639427912011e3132ed3151432040003120dc3c90db29000c1e22301bc10526c2580fb1061f70652790172ed1ae1431462fd14600009e1e212011e30d01732d1ae1f70001171f22b908e04b2361180d51000362300d41051c50e43120db1f703600011711304b1170001f22b90da2021fe20c0e40c120f1de1181042361000c72301081172b90002b90da2021fe20c0e420f1de1181b91ba0c11f21c81200631120f810400c02a29025410810e0c20d221a0d91cc30d28528a31610400030f,
0x11100023010d10d0001f22771ec2d405c21f21211739d2fc1022152001ba1de10511823023000039d2771ec09709e2d405c1171f21f812021221f0da38b2732582382ff3871182a11f000c02a1020980d60d71d71fa10e38d38832d22730d1020002771ec2d421221f39d2fc09710538b25f38b0002771ec09709e2d405c1171f21f812021221f1c708e06509c39409f1c50da2a12ff01c29000e10512739239d1ef0d71f01fc1fa2d82d72d90af14c15031c39d0002771c73942d405c1171f21c52152001051de2301181c50001f21e22b908e1be27608008723b06530010c11411228404b23639b1f31b62da2d801714515114c2073a12770a13a831021a1200dc3b427700006539408e1e20911fe20c2700772080e40cd1052d137320f21a09b24a0fb1200a122339b1e51e31eb2d714514f2de2e714239b0001f21be23b3942b93001fe20c2700770e410520f2301de1183000002b90651f21be23b39408708027608e1e21f31b62da2d81450af14c2073af28500f28a3191202563b4300,
0x3941bb0d620e1e825f3b81c624a3880d73ba1b13af3643cb1e21fa09e24e0a306524b35a2d82d91a01a10af1511502c70a300028102a11911011504e1010d822c10d00f1ac0a130d1202943940f425f3b81c60da1bb0d620e24a3880d73ba1b13af3641e80f61c12733593573a435900028102a11922c11000f10d11504e1010a130d1202943940f425f3b82730f60b90ba3cb3573a43cb00002a11000f11504e10111910d1ac0a130d1202943940f424a38809e25f3ba24e0a31231243633640ba3640000d80971ac1ac0000d82301011010002300dc0d811d0d800010d11911528104e11011822c00f02a1b91c810509b09e0a130d1202940f63942d126d24c26a0fb3bb24e0a301e1f53b001e00011000f10d04e1192811151111181051c809b0a130d1202940f624c26a01e2d11dd1d80c601e00011011928128100011811104e04e00002a23011511500002a23011011000002a11811800011910d01c10d00011110d02a02a00011110d00f00f00023022c22c000230119119000230111,
0x2d82122e72ea1453641e32de2db13c1ac00011122c2300d828102a00f10d11504e1011191101ac0a130d1202943940f424a3880f61bb2150d611d0d91b32e706520025f3ba2d62d82122ea1452e50af3d00ba3b81c63921163641ca35335436400028122c0d802a11000f10d04e1191151011ac0a130d1202940f43941bb2150d639224a25f3ba2d63b81c60f606513913a2e72e700023011122c02a11000f10d11504e1011190d81ac0a130d1202943940f424a25f3ba2d63b81c61bb2150d639211611d0d91ca2000653cb1e31eb2d814514c0af2e02d800028123011122c02a11000f10d11504e1011190d81ac0a130d1202943940f424a25f3ba2d63b81c61bb2150d639211636411d0d91ca3880f61b32003cb3533543cb0002810d802a11011504e10111900f10d22c1ac0a130d1202943940f424a25f3ba24e3b81c62733880f60da1bb1c10d60d71b120e1e83af3643cb0a33a43561991873651bb0000d828102a11000f10d04e10111911522c3591ac0a130d1202940f40da0f61c1,
0x1010971ec1ec0001011ac24510100010109709700011004e00f10111911502a10d22c1ac0a130d1202940f439425f3b827301e0da0c33921ef10100010111528100f10d04e23011122c02a1100d81190651ac0a130d1202940f40f639425f24a26d26a3b83ba3883bf1c61bb2d62150d611d3920d91161b31ca]

theorem tm_409b : ∀ v, v < 24 → (Tm 0x409b).testBit v = true → v < 4 ∨ (7 ≤ v ∧ (0x409b : Nat).testBit (v - 7) = true) := by decide
theorem rm_409b : ∀ v, v < 24 → (Rm 0x409b).testBit v = true → 4 ≤ v ∧ ¬ (7 ≤ v ∧ (0x409b : Nat).testBit (v - 7) = true) := by decide
def desc_409b : descOK 0x409b d_0x409b_d3 d_0x409b_d4r d_0x409b_d4k d_0x409b_d5 d_0x409b_dg = true := by decide +kernel
def cert_409b : checkRef 12 12 4095 255 1698 70 (fullMask d_0x409b_fmask d_0x409b_d3 d_0x409b_d4r d_0x409b_d4k d_0x409b_d5 d_0x409b_dg) (inputs4 d_0x409b_d3 d_0x409b_d4r d_0x409b_d4k d_0x409b_d5 d_0x409b_dg) d_0x409b_chunks = true := by
  decide +kernel

-- params: depth 12 tokBits 12 tokMask 4095 perChunkM1 255 steps 248 chainFuel 123 nfixed 1179
def d_0x4cb_fmask : Nat := 0x80008082b0000000000000000000000000000000000000000000000000000000000001016000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008880027ffbbffffffffffffffffffbffffff7ffbff
def d_0x4cb_d3 : List Nat := [0x7,0xb,0xd,0x182,0x4402,0x6002,0x22002,0x184,0x6004,0x188,0x508,0x20108,0x4408,0x6008,0x22008]
def d_0x4cb_d4r : List Nat := [0x100070,0x100230,0x200230,0x40830,0x400830,0x800830,0x48030,0x480030,0x900030,0x80250,0x100250,0x200850,0x400850,0x800850,0x801050,0x900050,0x9210,0x81210,0x801210,0x108210,0x90210,0x210210,0x810210,0x900210,0x210810,0x410810,0x810810,0x240810,0x840810,0x49010,0x409010,0x841010,0x481010,0x248010,0x490010,0x80260,0x100260,0x200260,0x200860,0x400860,0x41060,0x408060,0x480060,0x9220,0x81220,0x108220,0x208220,0x90220,0x210220,0x810220,0x900220,0x210820,0x410820,0x810820,0x240820,0x840820,0x49020,0x409020,0x841020,0x481020,0x248020,0x490020,0x9240,0x81240,0x801240,0x108240,0x208240,0x90240,0x210240,0x810240,0x900240,0x210840,0x410840,0x240840,0x840840,0x49040,0x409040,0x841040,0x481040,0x248040,0x490040]
def d_0x4cb_d4k : List Nat := [0x33,0x53,0x63,0x55,0x59,0x69,0x71,0x292,0x10092,0x800092,0x88042,0xc0042,0x8882,0x100882,0x110082,0x500082,0x2a02,0xc0402,0x54002,0xe0002,0x1c0002,0x88044,0xc0044,0x10098,0x30018,0xa28,0x400228,0x100828,0x404028,0x500028,0x100888,0x500088,0x80c08,0x180808,0xc04008,0x1c0008,0x2b0,0x8000b0,0x330,0xa30,0x40230,0x11030,0x804030,0x18030,0xa00030,0xa50,0x20250,0x40250,0x1850,0x8850,0x11050,0x201050,0x18050,0x808050,0x50050,0xa00050,0xc00050,0x10190,0xa90,0x8890,0x18090,0x808090,0xc00090,0x20310,0x11110,0x30110,0x220110,0xe10,0x40610,0x2a10,0x22210,0x60210,0x440210,0x1c10,0x101810,0xa810,0x180810,0x203010,0x15010,0x111010,0x80c010,0x54010,0xc04010,0x38010,0x888010,0x70010,0x150010,0x540010,0x380010,0xa80010,0x700010,0xe00010,0x360,0x800160,0xa60,0x2260,0x40260,0x400260,0x800460,0x11060,0x201060,0x18060,0x88060,0x808060,0x50060,0xa00060,0xc00060,0x3a0,0xaa0,0x4002a0,0x1008a0,0x8080a0,0x1100a0,0x5000a0,0x720,0x20320,0x11120,0xa00120,0xe20,0x40620,0x2a20,0x22220,0x402220,0x60220,0x440220,0x804420,0x880420,0x101820,0xa820,0x88820,0x180820,0x203020,0x15020,0x111020,0x301020,0xe020,0x222020,0x80c020,0x54020,0x38020,0x888020,0x150020,0x1c0020,0x380020,0xa80020,0x700020,0xe00020,0x180c0,0x740,0x20340,0x800540,0x11140,0x30140,0xa00140,0xe40,0x40640,0x2a40,0x402240,0x60240,0x440240,0x1c40,0xc0440,0x3840,0x101840,0x88840,0x180840,0x203040,0x15040,0x111040,0x301040,0x406040,0x1c040,0x80c040,0x54040,0x444040,0xc04040,0x38040,0xa8040,0x888040,0x70040,0x150040,0x540040,0x380040,0xa80040,0xe00040]
def d_0x4cb_d5 : List Nat := [0x210e,0x94a,0x414a,0x40014a,0x8210a,0x10210a,0x8410a,0x90020a,0x1240a,0x4152,0x4912,0x400912,0x42112,0x102112,0x104112,0x48112,0x108112,0x12412,0x120412,0x420812,0x124012,0x400922,0x42122,0x82122,0x102122,0x84122,0x104122,0x12422,0x420822,0x124022,0x4942,0x400942,0x42142,0x82142,0x102142,0x104142,0x12442,0x120442,0x92042,0x414c,0x8410c,0x48114,0x4918,0x42118,0x82118,0x102118,0x84118,0x104118,0x24a8,0x204a8,0x820a8,0x12428,0x204c8,0x240c8,0x4948,0x400948,0x104148,0x24b0,0x204b0,0x2004b0,0x420b0,0x4930,0x400930,0x42130,0x48130,0x102430,0x420430,0x420830,0x124030,0x24d0,0x204d0,0x240d0,0x2040d0,0x4950,0x82150,0x102150,0x104150,0x408450,0x120450,0x420450,0x24850,0x124050,0x24e0,0x204e0,0x2004e0,0x420e0,0x240e0,0x2400e0,0x4960,0x42160,0x104160,0x408160]
def d_0x4cb_dg : List Nat := [0x3006586,0x702640d,0x702640b,0x7026407,0xa02208f]
def d_0x4cb_chunks : List Nat := [
0x2c0040880860890a30a41e41e70ff0a400007306b04804401f0b00ad17b13900000900201f01b00705404e01d1341350bc13500002e00303402406305a02d06205b02513913b13c0be13b00007d07c02206f06c02006406103d02a02801908208006507307004914a0c70ca1481530cb14a00007006b02705703e05505102806405d03907306c0450660650581540c21501490c40c915215200007205707507406606405d0391511540c415400007802507e07a02705804405105000e07307004907f07b03a0720690371870da0de17c1790e60e317618700008107a07b05105000e0b80b60b719d0b700007802507e07a0270090da0de1210bf00007b00c07e02508107804e0550510280bb0bf0c01490c000005e05106606505807306c0451a31b00f71b000005b02506205d0270090d90dc12121600005102805705503e07f07b03a17f1870e318700000903706405d0391211220df21500006c0450730700490280e40e615d21400008508609c09c00008408609b09b00008408509a09a,
0x7f07a03905705503e0f10f31ae0a500002d0a50a40a400005000707406704c06b0680081181191ea11900005000705502307406704c02902601206b0680080880840891071081091ce1d20fc1ce00002c01508a00103100f00406e06b00801701a05805004405204d01005502307406704c02902601206809b0880840892102111e80a109d0a820f0a61e31161ea08d09e09f08e11b1b81081091ce1b60fc08e00008708408905304d01801600805004c00708d0fb1c11bd10708d00006809b05304d01607406704c1b61d610908d00001701a02f01200408b04604101009b00209e09f2131b70fd10108d08e08e00003b03605204d01005805704b1bf1c010e0fd00001800804404300a01009b09a01a04704101609c04804b08708508903d03601c1e920f11a10509f1b30a21db1da10f1100fd1dc20f00004704101609b04804b08708408903d03601c1b91b51041050fb1c210500002f00403202c0150171e71e80a61e80000470410180160080580500441e11dd11b1e100000100502f,
0x2502802400b0db0d61860d50d816e09409516e00006403505c05900403803700620a20717120a00006d01107206903703b03500f1741762081de00007d07601b05404e01d00900706906700206b08f1370bc16b16916616711e0ad16b00018716b16b00005804405105000e04504200c1a419f19d0e81a400007f07a06405d0390830820750f30f21b20ef00008107805404e01d07d07601b0db0d616916900000309415609615600008107805404e01d08007d04802802400b04504200c0ef0ea11f0ec1ac1a41910e81a400008107805404e01d04904202508007d0480ef0ea0ec1ac0ec00008107805404e01d08007d04804902504504200c0280ef0ea1ac0ec0e812c11f00005000707406704c07606b16816b08f11f0ad16b00006900906b15b1580ad15b00005201005304d01606e06d01a1fe1ff1a41a400001a05204d03b03604604101005805704b1e10a71e01de1df11d1df00005304d0161e11e21e100007b00c07e02508107804e0550510280e90ee0ef1a20ee00007006b027,
0x7d04802a02207f07b03a01801600803701701a08307c06e06405d03d03905204d01008208006502b01301100908c0691371380bc0c70c212c0f70f51ac1a50f61e912915a0a60a711c0c40af0ac1e015313915f1721b41e31141e900000108c09d09d00002c01500f00408a21208c08c00000105204d01005004c00701709b01801600808708408909d10a1b81ce10709e1b41bd0fb1b400001a09b01801600808708408909f1ba1b41bd0fb10a00001f01b05004c00701301100905404d01c08107804e09b07610610710a1c31ba1031ba00005007406b0680081151171ea11700001705304d01801600805805004404604000f1e30a61eb1e911911b1e504000000f0040290260120231e31e61111e300000a00903803700606405d0391701710df17f00008205e07f07b03a13112d0f612d00007507406618b0b00b000006101d06205b02508007d04805505102804504200c0d70d918617f0d50d50000820660650580731261890b00b000008107805404e01d08007d04804500c049042,
0x6b0680081ea1e91ea00009009117a17a0000830760671381f30900911ee00007006b02706f02007306c04508007d0480c205c0c70c914e05c00005f05e01402806405d03907304506f06c02003e08007d04807f07b03a14712c0c40f70f51301ac0f605c00001b08307606707006b02702807304506f06c02008007d0481e90ee0631371380c70c212c0f70f51ac1e900007006b02706405d03903800603f03702e02f02c01200f05c05900406305f0310900911f30c21310c413e1411ed1ec1ee18206300008006508207306c04506405d03905705503e1531310c90f211f1ae13100008308207507206903706405d0391551420c41f300008308207507206903706405d0391e909009117a1551420c41e900007006b02702806f02007306c04508007d0480c217a12c0c70c914e17a00007304506f06c02008007d04802b07f07b03a03703b03500f03d03601c03902101f0130f70f51ac12e0f612915a1ef1f30ac17a17a00001b07606705404e01d07006b02702807304506f06c020,
0x1df1f211316d1192101e808e0a10a820f0400a61171f711210609e09f1ce1bb1c010209b00001f01b05004c00708c05401c05304d01609d0870840891bd1061071c31d60fb10600001801600809d0870840891d11bd0fb1bd00008308205b04e07507406505806605e05107306c04516e1311551f30ab0aa18b1891800e40ab00007006b0270c213113100008207705a16e0951870d516f16e00003e06405d03905404e01d02b06f06c0200ee1310c41300f21b00ea11f12e0c713100007006b02707d07601b03e06f06c02006405d0391ee0c205c1ea1130ee1310630c41371300c70f211f1b011300007601b05404e01d02807304506f06c02008007d04802a02207f07b03a03705303d03901702b01301105204d01000901a08307c06e08c01801600809d08708408917a1370bc0c712c0f70f51ac1a50f60a512915a1eb0af0ac0a60a715f1721e01e31131b809f08d11c1ba1d11bd0fb11300005204d01009b05004c00708c01701801600809d0870840891b81ce10709e1d11bd0fb1b8,
0x16315e0e30e300000a00900607a06b08308207517017f0ae0ad18c0ae00002f02c01200f00403102e0111ed1ec1730fe00006b08308207505d04e16b0931df0b51551f31ee0b416e1b00b31df00008807006b02702400b02a02801907304506f06c02007d04802b08708608907f07b03a05404e01d03706405d0390820800651000ab1ee0c205c1310c912c13a1480f70f509b1ac12e0fe0f60bc1290c41df1531df00006f02007306c04508007d0480c70c914e0c900008308207506205d02705404e01d02802400b08007d04804504200c1551f31ee0c10bc13a14e0ba1ee00008307606708f16b13816b00007006b02707601b05404e01d02807304506f06c02004a03307d02a02207f07b03a03704b04303806405d03d03908208006504802b01301100a00900603b03602e02d00302c01500f00408a00103105605303203401701a02902601209b05204d01009d02308c0930ab1ee0c205c13117a1370bc0c712c0f70f51ab1ac1a50f60a512915a19b0c40af0ac15313916015f172170,
0x3e02800b03402d02407f07b03a02f02c0040790770051301911920f620619019200007006b02703e07f07a06405d03908207705a0d20f11a01300f30f21930d200007405707206903703e0ef1af1991300ec0d200007002703e07f07a06405d03908208006504502a02801905f05e01406c02002301b02b06b06f07304804401f0f11300f30f21b11b00f712c1a11a00c713612e1ce1de0d00d20d317b1a000002c00403702d00303102e01105d03906406103d04804401f03403302b07d07c02201701a08c05204d08708808408905604f02f04604103b03601009d04b04a03f1000ae1ed17516d1730e30df0e517b1850b118304709e09f1ce1d50fb0fc1c51ca1c910d1ce00008708808408904704101605605303203104b04a03f03b03601009d1d10fb0fc1cc10e1c70a010d1c904700005000707406704c08c05805704b07106b03003b03601009d03110710910e1c61c90a010e00005304d01801600809d05004c00708c1d61d11071d10000811870b10b100008205e07f07b03a,
0x580500440f90ec19f01c00003701301100a0090061291961941de1f520e00000a00903803700600500307f07a03908307508208006507006b02707304504804401f02806801c06f06c02002b17017116c17f0ae0e018c18a0dd0d30e419e12320e0c71250d300006d06901100a00903803700603b03500f07f07a03905f05e01408208006507306c0451571291971941de1f517017117f2080e017d18a0e419700001200f00403102e01301100907106a02f03707f07a06405d03908207705a2051731721f50981220e00df16f1f500003403302b06f06c02000a00903803700607006b02703a02812e1aa0c712c1921701710ae0dd0d11230d100002f02c01200f00403102e01120620517319200008308207506202506105b01d08007d04802b04504200c06f06c0200280ee1b20ed0eb1ac12e0e80c712c15700000600502e02d00306205b02508207705a09416c16d1571921900ee0ed19319000002e02d00600500302f02c00418f18e2061900000880870890771001560b10ee157157,
0x1aa1c61c71cb1c50fc16300001a03104d01609d05605303208708408809f0a01cd1c70fa1c700005204d04604103b03601009d08708408804a03f04b04303805604f02f1cb1d41d30fa10d10b1c51c500005000705502307406704c08c06800808908708408807106b03003102601204904602903b03601009d04b0430381071081091c80fc0fa1c60a01d71d91d310b1c600002e02d00302b02301b03706405d07f07a03908207705a09816d1ed13606a15b1220df0e016f06a00007102f06f06a01e03403302b04804401f0730700492022001aa19e0f906a00002f02c0040030901ed1201ed00008808708900906b07206903708308207506405d0390d219020e1000b10d11580ad17618c0df20e00003e07304505505102806f06c02005404e01d02b0ee15701c1301250f712c1a20c70ea12e0d100003e07306c04500d00a05505102801401300e05404e01d1970d320e0ee01c1301250f719a1a219c0ea1de0d120e00004804401f08208006506406103d19e1b10f8125000073070049,
0x1680dd16800000300900706906702402300100206b0680080d308f16516616713311e1f10d300006b06903707405707206e03c05404e01d05605303203403302b09320e0d30b50ef1991af1a80ea0ec2041aa0d300001301100a00902e02d0060050031c71961941630d309418f16c1920d300000a00903800600500307f07a03908307508208006507206903707306c04503b03601005f05e01417417017116c17f0d30e018c18a1990e420c17d0d300001200f00406d0690112051f517417400015616316300005105000e1c519d1c70ec1c700002001d04504200c04804401f0e70e819e1c500000e00d00a05505102805404e01d05604f02f03403302b19a1a20ea2011aa1c700001301100a00903800600500307f07a03908307508006507c07901707006b02707304502805f01406605e05106f06c02002301b08202f02c00403f03702e06406103d03403302b05204d01009d08808408919619415806a17116c17f0ae0e018c18a1770dd0e412317d1800c70b71361631f91981250f8,
0x608808708912c2030ac1300f60f412512f0f70bc13e19710015b19700006405d00908808708906b0390720690370c41261921581000ad0ac1760ac00003f03702e03403302b03d03a0201981aa0f420300000a00903803700607f07a03908217017117f0ac0e012612600003e07f07b03d03a02007d07306c04505404e01d1300f60f412512f0f70bc19719700005105000e03403302b02207606708307c06e03202c01505404e01d07d0ee1c519d0ea0ec1aa1a620313814c1f31fa0bc12f1fa00007006b02702a0280190560530320c20c912c14820420300007e02707f07a03907206903803700603f03403e03c02a0c00c30c514213e14f14b0d31680930962031c70d114b00016e09609409600007006b02703e06405d03905404e01d02b06f06c0200ee2031570f11300f21b00ea11f12e0c720300006b07c06e08308207503203001806205d02703f03e0340b50ef1a91b22030f01ad20300008107804e1870db07800007507406605502305004c00707006b0271691870d518b16a,
0x8207705a06f06c02002202101a03104d01609d0560530320870840880ad1921972080c40ac1471261982051de12d1731720f820a1f609819e17d16f0900e21871811d41d309f0a01c11d00fa20800005204d02308c08708408902601204904602903b03601009d04b0430381c01020fb1d71d91d310b1d300005000705502307406704c08c06800808908708408807106b03003102902601204604103b03601009d04b0430381071081091be0fb0fa1cf0a01d71d41d310b1d400001a05304d01609d0870840891d509f1c11d60fb1d500005204d01009d0870840891d51c00fb1d500003803700613e20820800002e02d00600500309418f16c19219200005404e01d02b02301b0bc13609009109100000a00903803700607f07a03903b03500f08208006505f05e01407306c0451291741de17017117f0e020818a17d0e420800000908808708906b07206903706405d07f07a0390830820751581000ad1760df0e018c0ad00002803e07f07b03d03a02007d07306c04505404e01d038037,
0x1fc1fc00005105001401300e05401d05204d01004e03102e0111fa13b1920ac0ee1c519d19c0ea11f1fe0b31401fe00007d05404e01d07006b02712f0bc1f30c20c911f11f00001301100a00900607006b02703f03e03406405d03902e0961961941ee0c20c914f0910c41fd0ac1280ac00007d01b08307606705404e01d06f06c02007006b02703102e02a02801901301100a0090060940901371380bc0c70c214014801c09619619415619219200002802400b1c51a419101c01c00001301100a00900607006b02702400b02a0280191fa0961961941ee0c20c913a14809120812313e1561921fa00006405d0390380370060091fd0c413e17406a15813e00000a00903803700600500307f07a03907c01708007904308308207501801600806c04507307004902817017116c17f0e017717818c1f00e40e612312300008208006505f05e01404604105204d0100580500441531471fd1fe19f1fd00005d03903f03701200f00402e01301100906406103d07106b03004804401f05f05e014,
0x18e16c16d20602d00002400b01907006b02702807f07a06f06c02003e03c02a03800602b08208006501701a08905604f02f02c00403702d00303102e01108708408805204d03b03604b04a03f04604101009d06405d0390580500440c10961ee0c20c913a1481231990b50f105c1b012c0f30a52030f51301a719512e0c410615309e09f1be1d51c00fb1d81df20617516d1731f20fa1cb1c918710d0b01ca0df17c0c400008808708903701103b03601002e02d0031001df15a1590a41f216d1df00005000707406704c08c06b06800809d0870840891071091d21be0fb1be0000720690370ef19919900007006b02702807304506f06c02008007d0480f112c0f70f51ac1b000007006b0270ee1b00c10c21570f11310c100008207508306205d05404e01d07006b02708004807d04504200c06f06c0200281551f31320c10bc0f114e12f0ba0f512c0c100005d04e0830820751fc1551f30b40b31b21b01b000007002706b02400b02a02801908307c06e0180160080c20c90b513a1481a9,
0xce18a0ce00008307d06105b01d0820800651641612140d718a1fb00007c06e08308207506005901514c1551fb15500004f02f05605303200903714b07f07a03908006508308207519120120414a0e712415c0fe1211222150e018a18c21421500000a00903803700607907f07a03917017115c0e015c00000a00900600500301801600807c0790171240fe0a917016c18720b17712400000914b00303701801600807f07a03907c12112012220b0e012412400000903714b07f07a03908006508308207507c0180160080900920fe1211222150e018a18c12421420b0e700003f03702e13b14119114a19100002001d04504200c08007d0480e70e81ac0e800005505102a02801905304d0161a21a11ff19100008207705a06205d02706105b01d02802400b08007d04804504200c1930f00eb1911ac0e819300008207705a06205d02706105b01d02802400b08007d04804504200c15214b16b0931fe0c409402d0ee1930f00eb1911ac0e814b00000600502e02d00302f02c00409615618f,
0x3702802b06f06c0200e00de17615d15f0e215f00007c06e08308207507407205706205d02706105b01d04e03f03408007d04801301100a00600914b03e07f07a0390ef1a91b21af0f00eb0b31ad1ac13f13d0ce1550920790b10bf1211620e01ad00008307d06f06c02007904308208006502806406103d07006b02714b05805704b01301100905204f0121641612140e217818a15d0e50dd2161881721f407900001301100914b01200f00412009009218720b1721211ec09200005d01801600808006508308207506c04507307004902a0280190cf20b18a18c0e40e617e20b00005304d01600914b03e03c02a07f07a0391870b10bf20d1211840e018700000914b00307f07a03901801600803e03c02a13b16c0b10bf1211200e020b18412000000a00900600500307c0790170180160082150fe17016c17720b16c00000914b00305d01801600808006508308207506c04507307004902a0280191211200cf20b18a18c0e40e617e21500015521515500004205b0820800650781fb0cc,
0x8308207505d07f03907e07a02703f03702e03e03c02a03202c01517215f0e11b20cf20b0e00de17518420920900008207705a20b16f20b00007d05404e02001d00c05105000e14b0c00b212f0bc0b91440b900004205805004414b0b30b21460b200001301100700200a00900614b13f13413d17217200007d05404e02000c06105b01d06605e0510781610d60d40d718005b00006205b02507006b0270830820750ed0f11b20ed00007006b02705502808004801301100a00900614b07d05404e02000c06105b01d06605e05113508f0931ad0f11a20ea0b31ac13f13d15f0780d51610d60d40d71800b300004e0420660650580cd0cc0d51890d500006b07206903706405d07f07a0390830820751720e10d01760df0e018c15f00007d07206903707006b02706f06c02002815f1610e11760dd0e215d0e100006405d03903d03a0200800650830820750280730700490df0e118a18c15d0e60e100001301100a00600914b01200f0041721701211ec17200007f03907e07a027072069,
0x18a18c0e40e617d18017e1291f91ff13b1411440c81ef0c90c614c14d1bc0531071091c80c800008908708408801601701a02902601203b03601009d03e03c02a0fc0fa1bc09e09f1c41bf10c1bc00005201005304d01609d01a1cb1cd09f05300008808708903703b03500f1001291ef12900005604f02f08103f03702e05304d01608307c06e2010b813b1411ff14a14c1ff00007821407800014b05404e01d08007d04804500c04904202502802400b0c00581350bc08f14e0ba0bd13a09109100000900700205404e01d08007d04804500c04904202502802400b1661720c00580bc14e0ba0bd13a09116600005100e05805004414b04504200c1441460ba05800006403906205d02707206903702806f06c02008007d0480df0dc17615d2140e218621400008006508308207518a18c21407800016809609309600005505102a02801905404e01d02301b08007d04803403302b01301100700200a00900614b0ee1930e80ed1a21a10ea18d1ac1aa0b913f13413d08f2090780d505b1a2,
0x14b01d14514500009109609600009116816800014b05813513500005404e01d0581960bc01d0001960910910001960580580001960c00c000000700201301100a00600907a14b01200f00413f13413d08f0930721c51961941271f819600000d00a05105001401301200f00400900e05404e01d01f07a14b06f06c03d03a02007206903719a19d19c1f812712a0ea12b0c70c614207200007002701301100700200a00900614b06b07206903706405d07f07a0390830820751a21990f109616609113f13413d08f0930f70d01760df0e018c07a00007e02703800603f03702e07f07a06405d03908208006507306c0450281560c80e00de17115a1750f30f21b10f715d0971ed09013b0f700009709909700006f07d04802207a03800606405d03907705a08006508207506c04507307004905f01406605e02a02801902f02c00403f03702e05100e14b07f07b03b03500f03d03a02008307c06e03403302b05000707406704c08c06b06800809d0780f70f52031ac1a50f30a519515a0df16f,
0x1200f00414516814313519c19a14b1f813500000e0e807a14b0ba12a14b00000e00d00a14b0ba14314300001401300e07a0e819c19c00000e00d00a07a0e819a19a00004504200c19601d0ba0ba0000ee0960e80e80000960ee0ee00016809316800008007d0480c001d14e01d00002101f013]

theorem tm_4cb : ∀ v, v < 24 → (Tm 0x4cb).testBit v = true → v < 4 ∨ (7 ≤ v ∧ (0x4cb : Nat).testBit (v - 7) = true) := by decide
theorem rm_4cb : ∀ v, v < 24 → (Rm 0x4cb).testBit v = true → 4 ≤ v ∧ ¬ (7 ≤ v ∧ (0x4cb : Nat).testBit (v - 7) = true) := by decide
def desc_4cb : descOK 0x4cb d_0x4cb_d3 d_0x4cb_d4r d_0x4cb_d4k d_0x4cb_d5 d_0x4cb_dg = true := by decide +kernel
def cert_4cb : checkRef 12 12 4095 255 248 123 (fullMask d_0x4cb_fmask d_0x4cb_d3 d_0x4cb_d4r d_0x4cb_d4k d_0x4cb_d5 d_0x4cb_dg) (inputs4 d_0x4cb_d3 d_0x4cb_d4r d_0x4cb_d4k d_0x4cb_d5 d_0x4cb_dg) d_0x4cb_chunks = true := by
  decide +kernel

-- params: depth 12 tokBits 12 tokMask 4095 perChunkM1 255 steps 934 chainFuel 58 nfixed 1179
def d_0x10cb_fmask : Nat := 0x88888b000000000000000000000000000000000000000000000000000000000010145600000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000008000000080000000800088888430ffffbffffffffffff7ffffffffffffffffff
def d_0x10cb_d3 : List Nat := [0x7,0xb,0xd,0x182,0x4402,0x80402,0x6002,0x184,0x4404,0x80404,0x6004,0x188,0x508,0x6008]
def d_0x10cb_d4r : List Nat := [0x40830,0x400830,0x108030,0x408030,0x108050,0x210050,0x410050,0x120050,0x900050,0x9210,0x801210,0x108210,0x208210,0x210210,0x900210,0x210810,0x410810,0x810810,0x420810,0x240810,0x840810,0x49010,0x409010,0x421010,0x821010,0x841010,0x248010,0x920010,0x1260,0x200260,0x20860,0x40860,0x400860,0x9220,0x801220,0x108220,0x208220,0x810220,0x900220,0x210820,0x410820,0x810820,0x420820,0x820820,0x240820,0x840820,0x49020,0x409020,0x801240,0x108240,0x208240,0x210240,0x810240,0x900240,0x410840,0x810840,0x420840,0x820840,0x240840,0x840840,0x49040,0x409040,0x421040,0x821040,0x841040,0x248040,0x920040]
def d_0x10cb_d4k : List Nat := [0x53,0x35,0x55,0x39,0x59,0x71,0x292,0x10092,0x800092,0xa012,0x402012,0xa00022,0xc042,0xa82,0x400282,0x8882,0x100882,0x18082,0x808082,0x110082,0x500082,0xc00082,0x40602,0x2a02,0x22202,0x60202,0x3802,0x203002,0x15002,0x301002,0x2a002,0x222002,0x602002,0x444002,0xa8002,0xe0002,0x2a0002,0x1c0002,0x380002,0xa80002,0x294,0x10094,0x800094,0xa014,0x402014,0x50014,0x440014,0xc044,0xa84,0x400284,0x8884,0x100884,0x18084,0x808084,0x110084,0x500084,0xc00084,0x22204,0x3804,0x203004,0x15004,0x301004,0x222004,0x602004,0x54004,0x444004,0xa8004,0xe0004,0x2a0004,0x1c0004,0x380004,0xa80004,0x10118,0x800118,0x80818,0x100818,0xa018,0x402018,0x440018,0x880018,0x500018,0xc00018,0x18048,0x500048,0x20308,0x30108,0x220108,0xa00108,0x2a08,0x402208,0x3808,0x101808,0xa808,0x88808,0x180808,0x203008,0x2a008,0x222008,0x602008,0x1c008,0x80c008,0xc04008,0xa8008,0x888008,0x380008,0x700008,0x330,0x800130,0x630,0xa30,0x20230,0x1430,0x800430,0x5030,0x11030,0x201030,0x804030,0x30030,0x220030,0x880030,0xa00030,0x10150,0x800150,0xa50,0x20250,0x400250,0x1450,0x800450,0x1850,0x8850,0x11050,0x201050,0x28050,0x808050,0x220050,0xa00050,0xc00050,0xa90,0x8890,0x100890,0x808090,0xc00090,0x20310,0x800510,0x11110,0x220110,0xa00110,0xe10,0x2a10,0x22210,0x402210,0x60210,0x440210,0x1c10,0x3810,0x101810,0xa810,0x88810,0x180810,0x203010,0x15010,0x111010,0x301010,0x2a010,0x80c010,0x54010,0xc04010,0x38010,0x888010,0x70010,0x2a0010,0x1c0010,0x540010,0x380010,0xa80010,0x700010,0xe00010,0x660,0xa60,0x800460,0x808060,0x30060,0xa00060,0xc00060,0xc000a0,0x720,0x20320,0x800520,0x11120,0x220120,0xe20,0x40620,0x2a20,0x22220,0x402220,0x60220,0x440220,0x1c20,0x80c20,0x5420,0x804420,0xc0420,0x880420,0x3820,0x101820,0xa820,0x180820,0x203020,0x15020,0x111020,0x301020,0x406020,0x602020,0x80c020,0x444020,0xc04020,0x38020,0x888020,0x70020,0x1c0020,0xa80020,0xe00020,0xac0,0xc000c0,0x740,0x20340,0x11140,0x201140,0x30140,0x220140,0xe40,0x40640,0x2a40,0x22240,0x402240,0x60240,0x440240,0x1c40,0x80c40,0x5440,0xc0440,0x880440,0x3840,0x101840,0xa840,0x88840,0x7040,0x15040,0x111040,0x301040,0xe040,0x406040,0x2a040,0x222040,0x602040,0x1c040,0x80c040,0x444040,0xc04040,0x38040,0xa8040,0x888040,0x70040,0x150040,0x2a0040,0xa80040,0x700040,0xe00040]
def d_0x10cb_d5 : List Nat := [0x820e,0x1020e,0x840e,0x1040e,0x2040e,0x10040e,0x20040e,0x40040e,0x80080e,0x81000e,0x82000e,0x8146,0x4906,0x40906,0x400906,0x104106,0x48106,0x108106,0x408106,0x480106,0x9206,0x801206,0x204206,0x208206,0x210206,0x810206,0x900206,0x208406,0x120406,0x210806,0x820806,0x920006,0x1044a,0x10420a,0x20420a,0x21020a,0x81020a,0x90020a,0x40840a,0x21040a,0x41040a,0x42040a,0x2480a,0x20480a,0x21080a,0x41080a,0x81080a,0x42080a,0x92000a,0x4912,0x400912,0x102112,0x104112,0x104212,0x102412,0x120412,0x24812,0x400922,0x108142,0x102442,0x844c,0x1044c,0x84004c,0x920c,0x80120c,0x20420c,0x10820c,0x20820c,0x21020c,0x81020c,0x90020c,0x10840c,0x20840c,0x40840c,0x21040c,0x41040c,0x12040c,0x42040c,0x2480c,0x20480c,0x21080c,0x41080c,0x81080c,0x82080c,0x40900c,0x92000c,0x4914,0x42114,0x82114,0x102114,0x104114,0x108114,0x84214,0x104214,0x204214,0x102414,0x120414,0x24814,0x204814,0x108124,0x4944,0x42144,0x84144,0x104144,0x48144,0x108144,0x408144,0x12444,0x2498,0x20498,0x200498,0x24098,0x204098,0x24a8,0x840a8,0x108428,0x408428,0x24c8,0x810c8,0x240c8,0x840c8,0x2040c8,0x108448,0x408448,0x24b0,0x204b0,0x2004b0,0x420b0,0x820b0,0x4930,0x40930,0x82130,0x102130,0x408130,0x480130,0x24d0,0x2004d0,0x810d0,0x420d0,0x820d0,0x840d0,0x2040d0,0x42150,0x82150,0x102150,0x84150,0x102450,0x24e0,0x204e0,0x820e0,0x840e0,0x2040e0,0x4960,0x82160]
def d_0x10cb_dg : List Nat := [0x3086486,0x708640d,0x708640b,0x808600f,0xd08058d,0xd08058b,0xd080587,0xe08018f,0x1300618d,0x1300618b,0x13006187]
def d_0x10cb_chunks : List Nat := [
0x800dd0dd00001f05d0630dc0dc00001f0500560db0db00000d07a07d0da0da00000d01f0220d90d900006d0d80d800003c0d70d70000320d60d600005d0d50d500000d0d40d40000580810840d30d30000400630660d20d200003d07d0820d10d100003307d0810d00d000003306e0730cf0cf00002206e0710ce0ce00002203d0400cd0cd00003c07c0820cc0cc00003c05f0660cb0cb00003206d0730ca0ca00002907c0800c90c900002906d0720c80c800002905f0640c70c700005007a0840c60c600002705d0640c50c500001f05d0630c40c400001f0500560c30c300000d07a07d0c20c200000d01f0220c10c10000840c00c00000580bf0bf0000720be0be0000640bd0bd0000560bc0bc0000710bb0bb0000560ba0ba00006d0b90b900003c0b80b800001c0b70b70000050b60b60000010b50b500001c0b40b40000460b30b30000190b20b20000010b10b100001c0b00b00000460af0af0000190ae0ae0000010ad0ad0000880890ac0ac0000870890ab0ab0000870880aa0aa,
0x2110a10a00000206906b10910900000200700910810800002410710700008510610600006f10510500002310410400007810310300002510210200000210110100008a08b08c10008c00008908a08c0ff08900008908a08b0fe0fe00008808a08c0fd0fd00008808a08b0fc0fc00008708a08c0fb0fb0000580810840fa0fa0000400630660f906600003d07d0820f803d00003307d0810f70f700003306e0730f60f600002206e0710f50f500002203d0400f40f400003c07c0820f30f300003c05f0660f20f200003207c0810f10f100003206d0730f00f000002907c0800ef0ef00002906d0720ee0ee00005007a0840ed0ed00002707a0800ec0ec00002705d0640eb0eb00001f05d0630ea0ea00001f0500560e90e900000d07a07d0e80e800002206e0710e70e700002203d0400e60e600003c07c0820e50e500003c05f0660e40e400003207c0810e30e300003206d0730e20e200002907c0800e10e100002906d0720e00e000002905f0640df0df00005007a0840de0de00002707a,
0x1b02a02c13713700001506006113613600000f01401513513500001203003413413400006907808613313300004e06907613213200002504e05713102500001d07807f13013000001d02502d12f12f00000704e05212e12e00000701d02112d12d00000206906b12c12c00000200700912b12b00002412a12a00007412912900004112812800006f12712700002312612600007812512500002512412400000212312300006708308512212200005a06706812112100004d05905a12012000004c06506711f11f00004204c04d11e11e00003604b04c11d11d00003f07007411c11c00006106f07711b11b00003406106511a11a00002303403611911900005306006811811800001b02a02c11711700001506006111611600000f01401511511500003003a04211411400001203003411311300000901201411211200000603a03b11111100006907808611011000004e06907610f10f00002504e05710e10e00001d07807f10d10d00001d02502d10c10c00000704e05210b10b00000701d,
0x16700007916616600000316516500006807607716416400005a06706816316300004b07f08316216200003604b04c16116100007007e08616016000002407e07f15f15f00002402c02d15e15e00006106f07715d15d00003406106515c15c00002303403615b15b00001506006115a15a00004705205a15915900002104704b15815800001402102315715700000f05205315615600000f01401515515500001206b06f15415400000901201415315300005c07908515215200002f05c06515115100002602f03715015000000302f03014f14f00007614e14e00002d14d14d00008614c14c00007614b14b00008314a14a00007414914900006f14814800002314714700005214614600004714514500007914414400002614314300006708308514214200005a06706814114100004d05905a14014000004c06506713f13f00004204c04d13e13e00003604b04c13d13d00003f07007413c13c00002c03f04113b13b00006106f07713a13a000034061065139139000053060068138138000,
0x2c19b19b00001506006119a19a00004705205a19919900002104704b19819800001402102319719700000f05205319619600000f01401519519500000a00e00f19419400003a06b07419319300003003a04219219200001206b06f19119100001203003419019000000901201418f18f00000600900a18e18e00005c07908518d18d00002f05c06518c18c00000c02602a18b18b00000507907b18a18a00000302f03018918900006907808618818800001d07807f18701d00000704e05218604e00000701d02118518500000200700918418400008618318300008518218200006518118100007f18018000003617f17f00006017e17e00002a17d17d00002117c17c00000f17b17b00007b17a17a00000e17917900006b17817800003017717700000917617600007917517500002617417400008517317300008317217200006517117100003717017000007e16f16f00006016e16e00002a16d16d00001b16c16c00007b16b16b00000e16a16a000030169169000009168168000006167,
0x231c81c800000f0520531c71c700000f0140151c61c600004607b0831c51c500003b04604d1c41c400001907b07e1c31c300000e01901b1c21c200000a0460471c11c100000a00e00f1c01c000003a06b0741bf1bf00003003a0421be1be00001206b06f1bd1bd0000120300341bc1bc0000090120141bb1bb00000603a03b1ba1ba00000600900a1b91b900002f05c0651b81b800000c02602a1b71b700000507907b1b607900000302f0301b51b50000030050061b41b40000690780861b31b30000861b21b20000851b11b10000371b01b000007f1af1af00007b1ae1ae0000091ad1ad0000061ac1ac0000770850861ab1ab0000680760771aa1aa0000670830851a91a900005a0670681a81a80000590740761a71a700004d05905a1a61a600004c0650671a51a50000370410421a41a400004b07f0831a31a300002d0360371a21a200007007e0861a11a100002c03f0411a01a000002407e07f19f19f00002303403619e19e00005306006819d19d00002a05305719c19c00001b02a,
0x2a00001b02a02c1f21f200001501b01c1f101500002104704b1f00470000140210231ef1ef00000f0520531ee00f00000f0140151ed1ed00004607b0831ec04600003b04604d1eb04d00000e01901b1ea00e00000a0460471e900a00000a00e00f1e81e800003a06b0741e71e700003003a0421e61e600001206b06f1e51e50000120300341e41e40000090120141e31e300000603a03b1e21e200000600900a1e11e100002f05c0651e002f00002602f0371df02600000c05c0601de1de00000c02602a1dd1dd00000302f0301dc1dc0000030050061db1db0000690780861da1da0000020070091d91d90000770850861d81d80000670830851d71d700004d05905a1d61d60000370410421d51d500004b07f0831d41d400002d0360371d31d300007007e0861d21d200003f0700741d11d100002407e07f1d01d000006106f0771cf1cf00001c06f0701ce1ce0000530600681cd1cd00002a0530571cc1cc00001b02a02c1cb1cb0000150600611ca1ca00004705205a1c91c9000014021,
0xaa04406a07521a21a0000aa01e06a0712192190000aa01e04f0562182180000aa01e0390402172170000aa01704f0552162160000aa00806a06d2152150000aa00803903c2142140000aa00801701a2132130000aa01e2122120000aa0ab0ac0812112110000aa0ab0ac0802102100000aa0ab0ac07c20f20f0000aa0ab0ac06c20e20e0000aa0ab0ac05e20d20d0000aa0ab0ac05120c20c0000aa0ab0ac03120b20b0000aa0ab0ac02820a20a0000aa0ab0ac0202092090000aa0ab0ac0272082080000aa0ab0ac01f20720700007708508620608500006807607720507600006708308520408300004c06506720306500004105705920220200003704104220120100004b07f08320004b00003604b04c1ff03600002d0360371fe02d00007007e0861fd07e00003f0700741fc1fc00002407e07f1fb1fb00002402c02d1fa1fa00006106f0771f906f0000340610651f81f80000230340361f71f700001c06f0701f601c00001c0230241f51f50000530600681f405300002a0530571f3,
0x806a06d24024000001a03203523f23f00003105105823e23e00001305105423d23d00001805005523c23c00001704f05523b23b00001104f05423a23a00000806a06d23923900000801701a2382380000ab0580810842372370000ab03206d0732362360000ab02907c0802352350000ab02906d0722342340000ab02905f0642332330000ab01a05f0622322320000ab01a0320352312310000ab03106c0732302300000ab02806c07222f22f0000ab02805e06422e22e0000ab02006c07122d22d0000ab05007a08422c22c0000ab02707a08022b22b0000ab02705d06422a22a0000ab01805d0622292290000ab0180500552282280000ab0282272270000aa0580810842262260000aa03207c0812252250000aa02905f0642242240000aa0310510582232230000aa02005e0632222220000aa05007a0842212210000aa02707a0802202200000aa02705d06421f21f0000aa01f05d06321e21e0000aa01805d06221d21d0000aa00d07a07d21c21c0000aa00d01f02221b21b000,
0x26826800003105105826726700001305105426626600001805d06226526500001805005526426400001804504a26326300001e04f05626226200001704f05526126100001104f05426026000001104404925f25f00001103903e25e25e00000801701a25d25d0000ac05808108425c25c0000ac02206e07125b25b0000ac03207c08125a07c0000ac02907c0802592590000ac02906d0722580720000ac02905f0642572570000ac01a05f0622562560000ac01a0320352552550000ac03106c0732540730000ac0310510582532530000ac02806c0722522520000ac02805e0642512510000ac02006c0712502500000ac02005e06324f24f0000ac02005105624e24e0000ac05007a08424d07a0000ac02707a08024c24c0000ac02705d06424b24b0000ac01f05d06324a01f0000ac01f0500562492490000ac01805d0622482480000ac00d07a07d24707d0000ac00d01f0222462460000ac0822452450000ac0282442440000ac02024324300001305105424224200001e04f056241241,
0x1004304929229200001003803e29103800000b04304829029000000405b05e28f05e00000401001328e28e00004406a07528d07500001e06a07128c01e00001104f05428b28b00001104404928a28a00000803903c28903c00000801701a28828800001004304928728700001003803e28628600000405b05e28528500000402e03128428400000401001328328300002006c07128206c00002005105628105600001605b06228028000001604304a27f27f00001602e03527e03500000b04304827d27d00000401001327c27c00002006c07127b27b00002005105627a27a00001604304a27927900000401001327827800001605b06227727700001602e03527627600000405b05e27527500000402e03127427400000401001327327300001302802b27227200001e06a07127127100001e04f05627027000001e03904026f26f00001704f05526e05500001704404a26d26d00001103903e26c26c00000801701a26b26b00001e04f05626a26a00001a05f06226926900001a032035,
0x2a52a71540b011b2292480002a92aa2a11420af15420d24811b0b42a72a10000b30940910af0940002a208d0b11301330ad10d1102190bb0002921e51ef1f70eb0f22020bf1921890d209c0bb16f17305b1af0dc1691680e22020000bb0751d40bb0002942931a904900018001d19f1a329304a0000ea0661e71b20001b21b31d21d805b1b300009104304404904a2ab09100009104304404904a2aa2aa00009104304404904a2a92a900009001601704a2a801600008f0100110130492a72a700008f0100110130492a62a600008f0100110130492a52a500008e0110170442a42a400008d0040100160432a308d00008d0040100160432a22a20000ab0ac2a12a10000110440492a02a000000801701a29f29f00001605b06229e05b00001604304a29d29d00001004304929c29c00000402e03129b02e00000401001329a29a00001305105429905400001704404a29829800001104f05429729700001104404929629600001103903e29503900001605b06229429400001604304a293293,
0x1960000850760fa19d00019d19619c0c719c0000c301d09b09c0a409d04300019217719003909a0000c20cf0d119211f0000b622313f22622600008d0b10ad10a10b2181620001531571592492490000360470f00920001a51a80d31a80000f00f61e823700008d10911b21f21f00008d0ad0b110c10a22421511b2240000ad08d2a20b10920b70160ae0b02a713513623710a2151090930940970991360002a208d0b10ad0b621911010910f11c09309421e21821720914015715b2a909125616211f1632372370000b52a52a61351360b01120920002a40b60b60000ad0b12a42a400008d0ad0ad0002a20b10b10000b508d08d0000b52a22a20000b509a0b10922a40ad0b50002a208d0b10ad21310a11221909321e11b1120000850760ed1e71e10f304400021910910f11b09321821e1412ab00010a1192310750002a52a60b40b001616f0000b314224f2230000940960af21a2aa14216224f21a00010910f0930942a116224f1420910af20910c11d24813920b22315002520a2a1000,
0x2a208d2a62a70b72490b40160ae09625513925615216320c10f21513320f10d22211809720f0000ad08d2a20b10980970970000c70c80c91ab0c90002a213012d25925900008d10c10d2350ce0002a20722591330720002a213212e0250720cf0000b61571590560bd00008d10f10b10e23417f0000b60b527327c0891ed0001e80ee0f01f22012932940f30832010001ed1e828e1e800011f0ce0cf01d19f1a31a219e09b0c80a20bd17f0f50be11f0000be1dd0be0001dd0ee00f0e91760c501c18d0a309c1dd0001dd02a0e901c1771760f01dd0000be1dd02a0e909201c18909c0a40a00a628e1ed1e40f00be0000c518d09c0a409d01c00018a18e09c09d0a409200009217f0be2931fa17f00017f17c0f017f00001c0bd1b217f18017c0f10bd00008507619d0ed1811770c50bd0000900471b20900000bd18d09c0a306f1b201c04701c00004703604b0f104700029204901c01c00006f09029606f0000c518909c0a30bd06f0902960bd0000bd1960bd00006519d0900001b22941fa,
0x2562551392230000b608d24f20922313910d11d2252230002a40b615114f15015b22a2231181222211180000b52a208d0b10ad2a40b621124915116114f15025623320713a11810d0ce2152502212a12a10000b021a21a0000b60ad0b108d2a22a422921115116114f15024e20715910c10d0ce23320811b11623416001613721c13321521a21a0002a208d0b10ad2a40b62a92aa0af0962130b42a50b720f21f15114f15b22924f12212122622900008d0b620b23113f15315515720924e24f24610c16413721f23021f0002a208d0b10ad11911e2ab21413c20f00020f0b021121100008d0ad0b10b62a21200960af0912322a516f0b413521610f15815916321d13913a14207321916010d1192112110000b624f21d15f15e1180ce21b21d0000b625324e13915f15815e21d0ce11821b1580000b108d0ad2a22a40b724923107511a2ab23221e13315216313f25c23200008d0b60b10ad2130b42a50b724923107511a21823221e10f16321525313c13f2140911201200002a40b60ad0b1,
0x2a21301300002a212f12f0002a212e12e0002a212d12d0002a212c12c0002a212b12b0002a21251250002a21241240002a212312300008d11011000008d10f10f00008d10e10e00008d10d10d00008d10c10c00008d10b10b00008d10a10a00008d10910900008d10810800008d10310300008d10210200008d10110100011f0cd04a0d00c20d119202f0000ea0eb14d14d0000261dc02f0eb1dc0000cd0c11930cd0000c60c304a01f0000eb0ea02d0d30000d30d019c0d00000b60ee06c02d06c00024b25715324b0002a42a215114f15015b24b01f12f14f0001e71e60f01e70001e41e51e30f01e30002a40b60b51ed27c08927415127515a19a11f27c0000fa0f10f700f0f70000b102d1dc1e61e427226c13b13b0000b60b527527415c15c0002a213212e0252242240001ab1aa0d315a0002a208d0b10ad0930940990990000ad08d2a20b121a2a62a70b70b40160ae0960971170992a12a92aa11822315a15d2361531572460990000b10ad25513e21411c11e236236000223157,
0xb60560560000b52802800000b527f27f0000b50350350000b527d27d0000b627b27b0000b627a27a0000b52792790000b50b62782780000b52772770000b52762760000b50b62732730000b12712710000b12702700000b126f26f0000b10550550000b126d26d0000b126b26b0000b126a26a0000b12622620000b12612610000b12602600000b125f25f0000b125e25e0000b125d25d0000b60730730000b62522520000b62512510000b62502500000b624f24f0000b624e24e0000b62442440000b62432430000ad2412410000ad2402400000ad23b23b0000ad23a23a0000ad2392390000ad2382380000b622f22f0000b622e22e0000b622d22d0000b62272270000ad0b12192190000ad0b12182180000ad0b12172170000ad0b12162160000b10ad2152150000ad0b12132130000ad0b12122120000b620e20e0000b620d20d0000b620b20b0000b620a20a0000b62092090002a41522a40002a41511510002a41441440002a41431430002a21331330002a21321320002a2025025,
0x15907c00020e25f1410ad13d14f20b07311a15d20d20e00010520e15d14827720e0000cb0cc1ab0cb0001a71aa0cb23800025d0b42a70b023823b10b23b00025d26112e25d00023a23b0b023a0000b41392552550001081092150c10000c10c319c0c30001e31e609a09a0000f00ee02d24f00013f13d24f13f0000c90ca0cb1a419100006c06f19109d07e0a40f70ec02d06f0001931910d20cb1901910000851b20760ed0a409d19117806f06f0000c41931910d20cb18e1900f50c62010a41760890a00f006c0a606c00004a0f71f702d2960ef17c1900000c409d0a40c604a0f70ec02d0c40001fb04a04a0000f50e90ea0530c60001881a11ab09b27714409c09d0a41da00002f01f19c01f00007e1da08502f01f19c07e0000c20c619c0c20001891921900391890000d90da0d41af1380001b208508500021821b13821b00012d12e2181120000b51120b50000ad08d0b12a22ab0ad0000ad0b108d2a20940940000b50bb0bb0000ad08d2a20b10950950000ad08d2a20b1093093000,
0x15615600006f18a2642640002770b72a50b426812e12b26426400026826913926800016f27714414325127700025110c10d10a0ce15322b1092630b20b42a70b011923f10426613212e2152510000160ae0b02a726326720a0252630000b30952632630000721140160ae0b02a72510b326309309525100026702526525115d25100026426713426700020a25110e1391122682510000b20b426613212e0252650c115d15409324824c21913011400014714822d0b20b42a70b013d26525213312c13c11412f12d07224c15307200016221723f09911411400025025212f2520001320252522650000160ae22d10909326526326414122d0000b01050160af0b22aa09113d13202525213d00026713d13f24e16313d00023b25d09c0b20b40a32a52a70430b70b027722407c26014714806f0900470c606f00013212e0c109307c10f10b21507c00010425f26014122422400010522d10500027727615127700014714822d22d00013220e0af2aa0911410ad13d14f13027607315414c22807c,
0x1620990990001081090c121912e0ce15515724924327f27d00e10800012b0930c109300012f13012d25915324c12c0930c125900014714825226513312c13c10512f25924c15314800016209911323f10410521711110500004a0f71dc02d0ef0ec0431e11e618a18b03d00f1490ae29325b0b01190b20b413b2a512a15c14714814325026513c16209911323f10410521711112a0000160b72a512712610a10f10b2190c623f11911900021612e0c12130b509310a11521b10a0002a62a715c1471480b412712614414313625b1550cf17f1622180ce25b0000fd27c13b0b715c1471480161430890ae0b02422a70fb12712613625b2501550b30cf17f09123e21811d0ae0000150fd1ed0b715c14414308913b0160ae0b02420fb23d10f10e22f15d14922e1210910b324402512f1280552451071332191490000b20b413b13b0000ae0b022724210e2420001e30e904704a1f70f72900002012922932900150150000900470f52012010001271042190c60000c60ea0e90760e900007a07d,
0xe00e21701fc00016b16a0da16b0000a729a24f1ce1fc29f1fc0001c923808c16916729a0e21bd1670000b90b81bf2380001b91bb29a08c28a28b1c91c90000470460650e90660a41e723803c1b91bb1ad29a03c0000a81ba16703c03c0000a00a10a82380002380cb1931a41a00c20c315a01d1a309b0a22642900b00b00000b00470e910818a04606505e0660fd21027c1e615c2a71441432590b00000650830f706500000a04604d0f304600012a0e910818a18b1292a52a60b40b01190150fd1ed2101e21e10660f405300e05526b12e0b00000b715c1441432590b20b40160b025b0150fd0892102a71e60660f426f05312912827009327112e1400440c126d0941f22441290000f70850f50f027100f1322702a70001dc1750f72100002a70b00160b22100b200009c0430a310800018a18b1441431480150fd08925910813312c13213c16209911323f0fb21021821721210e1111db17422721000010c10d0ce21015313715621000009310809902526515d15424820821910c108000,
0x10210b10110322019100023a10f10b23910b00010e10223a10200009b0d50a20d500025d0b425e26025f1401400000471fb1af29d1af00009b09c0a30d50d500003c1e30e90471f71ef1f50f72981820eb17d0a10d51701b91bb28a08c16902e0d500028628a28b1d628a0001380d50b81c61c728b0d500008c16e0d50d500017a0a10a51381c21c028829f08c0a10001700a00a10a100003c2922a003c0001c92a01701b90a10a617917a0e82a00002381691700e31bf1730e41700000a40a50e929c0a90b81c524f08c1700442a01cf0d52a00001c61c128729c08c29c0001c90a417e0e91fc0a71c61c808c28628a28b1d61c90000b808c16b17029a0a71ce0f329f1fb0a70001c923808c17029a1bd1c90001670b808c29a1701cf0df0d516d17e0d417e0000e00e21701700001c51c40e51c500029a2a01c51c40e529a0001c61c808c28328a1c11670001671fc1c61c808c28628a28b1d61fc00029a2a01c11c80001c81c60d91c60000b808c1fc1fc0000b90b82881d10b800016b1fc,
0x1652841650000a40a61b91ba1ac0d70a600009c0a40a00a61880001911950f71dc02d1e31e60f303d1d91e100f0c017617b0c20c311f1881ab1a119817c09b01c0921a21ed15c0b70892a40b414309c09d0a41dc00019525912c1531570bd0562a92aa0b30af2432090fd10c10d20a22b0252632660b40b400012c27012c00027010e10c1122182411320250cf0fb0930c115d24b23c21b11727000019512e0991622700ce0fd26311427000010e10c1122181320250cf0c12192572482552480002a41da2a400019115714605605600012c10e10c1122181320cf0c121914b15411022c12c00012e0991621090ce2352342190bb14b15412c07a12c00013212e0250cf0930c115420812e0001911950c019c04e11f0381a70c000019518f0c005418a0c000019119519711f0cd1950000e90ec02d02d0001911e31e60f303d00f2970c018f04318f0001911761e70f20f200009a0d30651f81812961f80000c91911910000b011f0ca19119c19a18b19b1a21a51a40c30cc1400d5123125124,
0x1bc0e41d729d08c2870ba19808c0001bf1d80e41d800009b0a21841911dc1a50d015a18218d10811f0f20eb09c18e0e91fa0dc0a01bb1af0e516e2840e208c1731d205b18d00009b1841951be1bc0e40e628316e16e0000e30e51be0e50001af0e11af00019109b1841951681bb2831bb0000e10e31d30e100018409b0a218c1a509c0a31921a50001920c21081920001950a21dc18409b1911921771f80471fb02f0dc1c31bd17b0f619d1b30e00e228b1d31920000a21dc1bf1b30e51b30001950e00e20e71cc1691bc28b28b0000d90de1af0db0dc1cd0dc0000dd0de1cc0de0001af1d41af0000d90da1d41af0d90001dc09b0a21af1d01af00019518409b1c30d628a1bc1bd0e21bd00009b0a21841dc0c31081800e910800009b0a20a200018409b09b0001911841850c31840001911951681bb28a1c300016908c0d60d60001dc1910e90851761770f01770000c30c51a21a20001911dc18e0920c30e91801c50001dc1b91ba1c50e40e51b11c329d1ba0002842851b81b80001b41b5,
0x14500026226a0fc26a00027a27b14e27a0000a20352801511510001950a21c518409b1e328e1db1e11e21880a61891651e20001dc1840a21951911c50e90850f51e300f1e828e1e70460382921a61980bc1e80001dc1910a218409b18b19c19911f1aa1a70cd0d118019f2901830e90f500f1751c51a21771760f20f00ee0651f20d80a40da09c0791661b81c50000c51a20b41a20000a21dc18409b0a317509c1750001840a209b09f0a409d0b41e11e20a60b400018409b09c09e09f09f00018d18b18b00009b0a21841dc1911de0c20c30c51a210819818019f29018b18a2100e90850f511f09f09e00f0b41e11e20a618b0001840a227c0b715c2a40891430b40b400000f02a0ee00f0000a218409b0a40da09f1661b809f0001dc1910a218409b18e08c0e90850f51771760f20d00f00ee0651de1f20d80a409c0da0791661b81de0000da0de0da0000a209b1ba1bb0e51d80e00e20d81b00d80001dc0471fb0dc08c1b91bb08c0000a219509b1841911af0e51d80e00e20e71cb1cc1be,
0xe60e50dc1ab1d80dc0001ab0e50e60e60001ab0dc0e50e50000dc1ab1fb1b91ab0000470a21e81dc1fb01f1fb0001e80dc0dc0001e81dc1fb1fb0001e80470470001ab1e81e800019109c18e1940c211f1ab1ab0001a919509b1840e00e21d51d30e40e61ca1d71732870e600009c1a91a81a900009c1731710d01730001c519519118409b0a20e70c20c319819f2902920472010e918a09209c0a309c0001dc0a21c509b19519118418e1e80471fb0dc02f19c1e21b91af0e51d80e70e00e21b71cb1cc1be1bc0e41d729d1b129405e0d31ae2372831690d00bf1a104a2020a02780b715c1511440fe27a15715b14d2591620e700024015d17f0cf2181620ce16200024812e09916210923523324010624000018419509b2732780fe2780001b91bb1b900018419509b09c0a01bb1af0e51d80e701e0e00e216c1cc1721bc1452732780fe0a000018409b1910b715c0fe27914514a15127a15b14d25926a0cf12e15d248]

theorem tm_10cb : ∀ v, v < 24 → (Tm 0x10cb).testBit v = true → v < 4 ∨ (7 ≤ v ∧ (0x10cb : Nat).testBit (v - 7) = true) := by decide
theorem rm_10cb : ∀ v, v < 24 → (Rm 0x10cb).testBit v = true → 4 ≤ v ∧ ¬ (7 ≤ v ∧ (0x10cb : Nat).testBit (v - 7) = true) := by decide
def desc_10cb : descOK 0x10cb d_0x10cb_d3 d_0x10cb_d4r d_0x10cb_d4k d_0x10cb_d5 d_0x10cb_dg = true := by decide +kernel
def cert_10cb : checkRef 12 12 4095 255 934 58 (fullMask d_0x10cb_fmask d_0x10cb_d3 d_0x10cb_d4r d_0x10cb_d4k d_0x10cb_d5 d_0x10cb_dg) (inputs4 d_0x10cb_d3 d_0x10cb_d4r d_0x10cb_d4k d_0x10cb_d5 d_0x10cb_dg) d_0x10cb_chunks = true := by
  decide +kernel

-- params: depth 12 tokBits 12 tokMask 4095 perChunkM1 255 steps 400 chainFuel 36 nfixed 1179
def d_0x20cb_fmask : Nat := 0x80b00000000000000000000000000000000000000000000000000000000001010160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038dfbfffeffffefffffffee69b7ff7fffbfb
def d_0x20cb_d3 : List Nat := []
def d_0x20cb_d4r : List Nat := [0x8230,0x408030,0x410030,0x420030,0x480030,0x208050,0x408050,0x90050,0x210050,0x410050,0x420050,0x480050,0x9210,0x81210,0x801210,0x208210,0x90210,0x210210,0x810210,0x210810,0x410810,0x810810,0x420810,0x820810,0x240810,0x840810,0x49010,0x409010,0x421010,0x841010,0x481010,0x248010,0x490010,0x8260,0x80260,0x208060,0x408060,0x210060,0x420060,0x480060,0x9220,0x81220,0x801220,0x208220,0x90220,0x210220,0x810220,0x210820,0x410820,0x810820,0x420820,0x820820,0x240820,0x840820,0x409020,0x421020,0x841020,0x481020,0x248020,0x490020,0x81240,0x801240,0x208240,0x210240,0x810240,0x410840,0x810840,0x420840,0x820840,0x240840,0x840840,0x409040,0x821040,0x841040,0x481040,0x248040,0x490040]
def d_0x20cb_d4k : List Nat := [0x71,0x800070,0x8000b0,0x1130,0xa30,0x400230,0x1830,0x8830,0x80830,0x11030,0x201030,0x804030,0x18030,0x808030,0x880030,0xa00030,0xc00030,0xa50,0x400250,0x80850,0x11050,0x18050,0x808050,0x880050,0xa00050,0xc00050,0x800190,0xa90,0x400290,0x8890,0x100890,0x18090,0x808090,0x500090,0xc00090,0x1510,0x800510,0x11110,0x201110,0xa00110,0xe10,0x40610,0x2a10,0x402210,0x60210,0x440210,0x1c10,0x804410,0x880410,0x3810,0x101810,0xa810,0x88810,0x180810,0x203010,0x15010,0x111010,0x301010,0x602010,0x80c010,0xc04010,0x38010,0x888010,0x70010,0xe0010,0xa80010,0x700010,0xe00010,0x800160,0xa60,0x800460,0x1860,0x11060,0x808060,0xa00060,0xc00060,0x8001a0,0xaa0,0x180a0,0x8080a0,0xc000a0,0x11120,0x201120,0xa00120,0xe20,0x40620,0x2a20,0x402220,0x60220,0x440220,0x1c20,0x80c20,0x804420,0x3820,0x101820,0x88820,0x203020,0x15020,0x111020,0x301020,0x80c020,0x54020,0xc04020,0x38020,0xa8020,0x888020,0x70020,0x150020,0xe0020,0x2a0020,0xa80020,0xe00020,0xac0,0xc000c0,0x800540,0x11140,0xe40,0x40640,0x60240,0x440240,0x1c40,0x880440,0x3840,0x101840,0x180840,0x203040,0x15040,0x111040,0x80c040,0xc04040,0x38040,0x888040,0x70040,0xe0040,0x1c0040,0xa80040,0xe00040]
def d_0x20cb_d5 : List Nat := [0x24b0,0x2004b0,0x420b0,0x820b0,0x840b0,0x2040b0,0x102130,0x104130,0x408130,0x104230,0x102430,0x24d0,0x2004d0,0x840d0,0x2040d0,0x84150,0x104150,0x108450,0x24e0,0x2004e0,0x840e0,0x2040e0,0x4960,0x102160,0x84160,0x104160,0x480160,0x102460]
def d_0x20cb_dg : List Nat := []
def d_0x20cb_chunks : List Nat := [
0x250610660b60b60000250540590b50b500002406e0740b40b40000240520590b30b300002403a0410b20b200001c0520580b10b100000b06e0710b00b000000b03a03d0af0af00000b01c01f0ae0ae0000690ad0ad0000670ac0ac0000590ab0ab0000650aa0aa0000580a90a900003a0a80a800001c0a70a70000410660690a60a600003505805b0a50a500003d0620690a40a40000320710760a30a300002b0620670a20a200001f0620650a10a100001f0320350a00a000003107007609f09f00003105405b09e09e00002a07007509d09d00002a06106709c09c00002507007409b09b00002506106609a09a00002505405909909900002406e07409809800002405205909709700002403a04109609600001c05205809509500000b06e07109409400000b03a03d09309300000b01c01f09209200006909109100006709009000006608f08f00005908e08e00004108d08d00006508c08c00005808b08b00006908a08a00006708908900006608808800006508708700001c086086,
0xe90e90000280e80e80000260e70e700003c0e60e60000600e50e50000080e40e40000790e30e30000780e20e20000770e10e10000730e00e00000280df0df0000720de0de0000550dd0dd0000260dc0dc00003c0db0db00001e0da0da00000d0d90d90000600d80d80000080d70d700000a0d60d600006c0d50d500007a07b07c0d307c0000410660690d20d200003505805b0d105b00003d0620690d00620000320710760cf07100002b0710750ce0ce00001f0620650cd01f0000310700760cc03100003105405b0cb0cb00002a0700750ca02a00002a0610670c90c90000250700740c80c80000250610660c70c700002406e0740c60c60000240520590c505200001c0520580c40c400000b06e0710c300b00000b03a03d0c20c20000410660690c10c100003505805b0c00c000003d0620690bf0bf0000320710760be0be00002b0620670bd0bd00001f0620650bc0bc0000310700760bb0bb00003105405b0ba0ba00002a0700750b90b900002a0610670b80b80000250700740b70b7,
0x11506a00005c07707811411400003704204311311300002d03603711211200004007307711111100002802c02d11011000006407207910f10f00002107207310e10e00005606306b10d10d00004905505d10c10c00002604904d10b10b00001902602710a10a00001305505610910900003c04804f10810800001e03c04010710700001201e02010610600000d04804910510500000d01201310410400003b06f07710310300001706f07210210200000900c00d10110100002f06006810010000002902f0370ff0ff0000100600630fe0fe0000080100120fd0fd00000502f0300fc0fc0000050080090fb0fb00005106d0780fa0fa00000a0510550f90f900000a0230260f80f800000406d06f0f70f700000400a00c0f60f600005e06c0790f50f500004405e06a0f404400001a06c0730f30f300001a0220280f20f20000060440480f10f100000601a01e0f00f000000205e0600ef0ef0000020060080ee0ee00000106c06d0ed0ed0000790ec0ec0000780eb0eb0000770ea0ea000073,
0x7807914214200005c07707814114100004205a05c14005a00003704204313f13f00003604d04e13e13e00002d03603713d13d00004007307713c13c00002c04004213b13b00002802c02d13a13a00006407207913913900002703403613803400002107207313713700004905505d13613600002604904d13513500001902602713413400001305505613313300001e03c04013213200000d04804913113100000d01201313013000001706f07212f01700000903b03c12e12e00000900c00d12d12d00002f06006812c12c00002902f03712b12b00001006006312a12a00000801001212912900000502f03012812800000500800912712700005106d07812612600000a05105512512500000a02302612412400005e06c07912312300001a06c07312201a00001a02202812112100000200600812012000000106c06d11f00100007911e11e00007811d11d00007311c11c00002611b11b00000d11a11a00006f11911900000811811800006d11711700006b07807911611600005d06a06b,
0x16d04c00001504504b16c16c00001503903f16b16b00001405005716a16a00001403803f16916900000305005316816800000300e01116716700001104704a16616600001604604b16516500001b05f06516401b00001504504b16316300000f04504a16216200001405005716116100001403803f16016000000e03803e15f15f00000e02e03315e03300000305005315d15d00000300e01115c15c00006b07807915b07800005c07707815a07700004304e04f15904300003704204315804200002d03603715715700004007307715604000002802c02d15502c00006407207915407200002107207315315300002604904d15204900001902602715115100001305505615005600003c04804f14f03c00000d04804914e00d00000d01201314d01200003b06f07714c03b00000900c00d14b00c00002f06006814a14a00002902f03714914900000502f03014814800000500800914700800000a02302614602300000406d06f14500400005e06c07914414400000200600814314300006b,
0x840850000dc0a10a21100a200011e0ec0d50780721440fa0171370b10bc0c013412b0c10880de0e10a40a610b0f801b00116b00411705308800007c0530ab03b0e70c20081480cb0010000f810b08316b07c0530ab03b0850e70c201b00008808708911008800007d00101a0d50ed0f301b0d50000ec11e0780721440141020fa1140a40a610c10a03c16b07c08a13f13c0890871100fa00013b13f0c013f00008311703c00016b16c03c0430cb16b0000780721440140ec11e01116a10210e0950a10a50ff10a0a60470d40e108b16808e0bf0c104011c00411912411b0b10850c210200008708808913a0470000f30950a50ee0ff09c01100001416a16107c16a0000780721440ec0f510f11616a0ec00007807214411e12313914201411e00001104704a17704a00003905f06917606900001504504b17501500001503903f17417400000f04504a17317300000701501817217200001405005717101400001403803f17017000000305005316f05300000300e01116e16e00001d04704c,
0xe200c08908a12c0ba0e11230821390d50a40a610a1600110eb0c715311c01413900012708201f0c405b0e71480c70531180c70000b10c012c0e100013c13f0b10c012c0870891111100a60890000e20d500c13c13f0e10b10c009112c07c0aa0ac04002c0d200c0000e20d51130a40a609100c00c00000c0400620d20e700c00007c01f0e70c70d200c0770a90c40ab01a1430a20530af1271280ba00c0000a609104007705b08c0421100900910000d51111140a501111307d0881390ea08c09004002c0d211300008207c0ea0620d21701510ea00008c08f09002c08f0001141110a51130a10bf0c10880dc08c08f09002c0880000d51411420bf0c108a0e20a20a61110a511308808c08f09002c0e200007c0ea0ad0880000c108a1111140a508711313a08908a00011e0ec0881410c10d508a1111140a508711313a0890d500011e0881410bf0c11340ec0d51441260830780720e20110a20a611108e07c0ea1740d50000990970fb13408308b16808e04017011911b0c208508e000085,
0x13409e0c410704015f17007c0e500007d0820e313f1261411420830bf1330ac07c0420fe03315c12812800007d09409807f0f804200007d0fe1000330330000c10690400770aa05b13a0420ac0ac00007d0ad0e316115d07c13f11013f0000950a51000ad00013c13f0e10aa0ac04002c0d213f0001100e10aa0ad0401100000df12c0d80ba0980da11009d1100000f70c10da0df0990df0000d51390f510f11607d0e31411420a80bf0c10fc0891341000a51111600e016907c0e90aa0e300007d0820170620d216915116900007d08203b0771680170001390f507d0d50e30b10a813c0e300011610f0f50fc0170e30f70891000d709e0e300007d0950971110930f807e07f0890000b50b80ba13d0f70001271280ba16100007d16115d01701700007d0f707e07f0fb0fc09e0fc0000d50e200c08908a1230a812c1390ba09112710311415d0111390000820af0b21240830840a80400770c40a80000b20af0620d20a811b0a800000c0e208908a12312c0ba12713910311401115d139000,
0xa80840780c405204015311b0c215300010d13b0b10b301a13713c1240820a80830720780840140c411c13700012314211e0e10a813c10d0000e312810d06a07707d04210009f0a310109d1610bd12a0d815c07700012806a10d0e30ef0940980f910a0f211210109d0bd11e12c0ba01f12305b0d20230e704915116c07700003b04007705b0c704304c05b00008215304017015300006201f04001f0001610f712916613b0bd0000bc0bd0bf13b13b0001011310d91661660000f91261411420bf1331360dd16209d00009d09f1121120000ad1280f20ef0971280000e304210009e1280fb1280000ad0e304210009e1070a30fe07d0820e50171281261411420830bf0c113315f0dc08d17411d11b1680c20851191280000bf0c113406917407217400007d16112815d12800007d0940980420f807e0420000d81000f709e0d712800007d0820ad12807207811e0e51610f715d07c0141370c00a90340ab0e80970990d70e500011e07807207d0820ad0e31261410420bf0c10fe1000e5133,
0xdb1000a30a010f1160ec16907c0e90a712e0001120a10a411610009e1630001111140a10ad0a100010d0b40b012e1631120dc09309211109200009709809a1161630001241341350dc10a10b0f81630dc00010d0b01330b41241350f107d15305a0b912e13208610710609316612e0001661051660000950920860dd0860001330f10f00950921090f90dd1620f10000e30b204417409410410510113710d09d07d0950f010d0000e31740980940f810a0b20441051041010420f009509d0bd12311e12c01f0ba05b0d20230491510e716c1010000e30b20440ee0fd07d08210d0f712614114208008313b0c10a61341071080a109d0a50ff0470d70ac07207808e07c1741720e61740000470ac08f07c0ac00016115f0ba0f712c0f70000ee07d0fb0fd1290d715c15f0000ee07d0fb0fd1261411420bf0c11330a215f15c1070800a10f808000010d13713b12614115310d00009a1120440000e307710d13b1371261411360b213415307d0ef04409409810a0dc1650b20000b2134082083,
0x8216114a07f0cb05300807f00007815312008216103b0400530c407f03b00011415312001f0910e70eb0c70d20400d200014a1180cb07f0000520c20e70110001530a112012913101109809410b0f807f0f20951090d91620d90001530a11310110981200940f807f0f209510a0821610d91120f511400109107207801b0d90001531200821291610f709b16311210a10b0f801109c09e10911616200109107207801b0110000821531610eb0010010001000ff09c09c00009b1630f81121201031111140810ad0110110000930f709b0dc1630a10000980dc0940930000940930a109400009709809611409800010d0b00b41240db0b112113a1530b913215300010d0b00b41241330920db0dc09b0ee0fd07d15305a0b912d1660db00012e0db09b0db00009909a09b11609b00009210d0b01330b41240ee0fd0fb07d08215308305a0840b912d13215c0db0a41000a30a010f1160ec16907c0e90a70db00009210d0b01330b41241630ee0fd0fb07d08215308305a0840b912d13215c0a2,
0x710fd09b1630dc0ba00010d0ce07114907100010d0b60bb1230ba14213b0930fb0fd0b813a07d0820150c80120080e41670fd0000bb0b61230ba12613a07d08208314213b13413511b04915101501500010d0bb0b61230ba12613a07d08208314213b13413500b0c611b0491510150b80000b60bb1230ba1420b813a13b0930f00ee0ef08709b0a213a0000bb0b50b61420b600010d0bb03413d13e0b81231420e112c08213c0af12408308400b0c611b04915101512300010d1530bb10d0000b70b90bb13d0bb0001531270980dd09416315f1530001530420980be0d913613312510b0f80dd1091620dd00009809c0420f209504200008904204200012715f09c09e09c00012709809b15f09800015310d13b0be12c0be0001530f51610a10b51200d90780f70f007e0d60f615d0d90000f00f209b0f00000950a50f709c0f70001530f50f90780780000940f709b1630f50001530a10b50d912007e12916110c10916609b11210a0f51140d207207803b07f0520110c202316b078000120,
0xc610d07110d0000c610d00b10d00010d00d0c611a0c600010d0ba02304915f0b013013105612417311a02a03115711a0000b01241250b312400010d00d0c60560120c402a02c0560000ba1270980e709415f16315f00010d00d0c615104902310a10b0f80e716c0e70000ba10d0c903101200800d14311804a0b012012900d0000ba14a1491480c901200d14311804a0b01201290c90000ba12d13013104a04a0000ba11a1180b01180000ae0af0b013c0b00000ba12912716e1290000bb0b61230ba14213b0930b8]

theorem tm_20cb : ∀ v, v < 24 → (Tm 0x20cb).testBit v = true → v < 4 ∨ (7 ≤ v ∧ (0x20cb : Nat).testBit (v - 7) = true) := by decide
theorem rm_20cb : ∀ v, v < 24 → (Rm 0x20cb).testBit v = true → 4 ≤ v ∧ ¬ (7 ≤ v ∧ (0x20cb : Nat).testBit (v - 7) = true) := by decide
def desc_20cb : descOK 0x20cb d_0x20cb_d3 d_0x20cb_d4r d_0x20cb_d4k d_0x20cb_d5 d_0x20cb_dg = true := by decide +kernel
def cert_20cb : checkRef 12 12 4095 255 400 36 (fullMask d_0x20cb_fmask d_0x20cb_d3 d_0x20cb_d4r d_0x20cb_d4k d_0x20cb_d5 d_0x20cb_dg) (inputs4 d_0x20cb_d3 d_0x20cb_d4r d_0x20cb_d4k d_0x20cb_d5 d_0x20cb_dg) d_0x20cb_chunks = true := by
  decide +kernel

-- params: depth 12 tokBits 12 tokMask 4095 perChunkM1 255 steps 609 chainFuel 43 nfixed 1179
def d_0x40cb_fmask : Nat := 0x8882b000000000000000000000000000000000000000000000000000000001051515e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800079ffbfffffffdffffffffffffbffff7ffbff
def d_0x40cb_d3 : List Nat := [0x182,0x4402,0x6002,0x202002]
def d_0x40cb_d4r : List Nat := [0x270,0x80230,0x10830,0x20830,0x40830,0x400830,0x48030,0x408030,0x410030,0x420030,0x480030,0x8250,0x10250,0x80250,0x100250,0x40850,0x48050,0x108050,0x408050,0x120050,0x480050,0x9210,0x81210,0x801210,0x108210,0x90210,0x810210,0x900210,0x410810,0x810810,0x420810,0x820810,0x840810,0x49010,0x409010,0x421010,0x821010,0x841010,0x481010,0x490010,0x920010,0x8260,0x10260,0x80260,0x100260,0x20860,0x40860,0x400860,0x48060,0x408060,0x480060,0x9220,0x81220,0x801220,0x108220,0x90220,0x810220,0x900220,0x410820,0x810820,0x420820,0x820820,0x840820,0x49020,0x409020,0x841020,0x481020,0x490020,0x920020,0x81240,0x108240,0x90240,0x810240,0x900240,0x410840,0x420840,0x840840,0x49040,0x409040,0x421040,0x821040,0x481040,0x490040,0x920040]
def d_0x40cb_d4k : List Nat := [0x33,0x53,0x63,0x71,0x10092,0x44012,0x44022,0x8882,0x100882,0x80c02,0x54002,0x444002,0x2b0,0x8000b0,0x330,0x800130,0x630,0xa30,0x20230,0x400230,0x800430,0x1830,0x11030,0x101030,0x18030,0x180030,0x880030,0xc00030,0x2d0,0xa50,0x20250,0x400250,0x800450,0x1850,0x8850,0x11050,0x804050,0x18050,0x808050,0xa0050,0x880050,0xc00050,0x390,0x800190,0xa90,0x400290,0x100890,0x18090,0x808090,0x110090,0x500090,0xc00090,0x710,0x20310,0x800510,0x11110,0x201110,0x30110,0x220110,0xa00110,0xe10,0x40610,0x2a10,0x22210,0x402210,0x60210,0x440210,0x1c10,0x804410,0x880410,0x3810,0x101810,0x88810,0x180810,0x15010,0x111010,0x1c010,0x80c010,0xc04010,0x38010,0xa8010,0x888010,0xe0010,0x2a0010,0x1c0010,0x540010,0xa80010,0xe00010,0x2e0,0x8000e0,0x360,0x660,0xa60,0x20260,0x400260,0x1860,0x3060,0x11060,0x101060,0x808060,0xa0060,0x880060,0x500060,0xc00060,0x8001a0,0xaa0,0x4002a0,0x8080a0,0xc000a0,0x720,0x20320,0x1520,0x800520,0x11120,0x201120,0x30120,0x220120,0xa00120,0xe20,0x40620,0x2a20,0x22220,0x402220,0x60220,0x440220,0x1c20,0x804420,0xc0420,0x880420,0x3820,0x101820,0xa820,0x88820,0x180820,0x15020,0x111020,0x2a020,0x80c020,0x54020,0xc04020,0x38020,0xa8020,0x888020,0xe0020,0x2a0020,0x1c0020,0xa80020,0xe00020,0x3c0,0xac0,0x88c0,0x8080c0,0xc000c0,0x740,0x20340,0x800540,0x11140,0xe40,0x2a40,0x22240,0x402240,0x60240,0x440240,0x1c40,0x804440,0x880440,0x101840,0xa840,0x88840,0x180840,0x15040,0x111040,0x2a040,0x80c040,0x444040,0xc04040,0x38040,0x888040,0x70040,0x150040,0x1c0040,0x540040,0x380040,0xa80040,0x700040,0xe00040]
def d_0x40cb_d5 : List Nat := [0x4912,0x40912,0x400912,0x108112,0x108412,0x410412,0x2162,0x4922,0x40922,0x84122,0x108122,0x108422,0x410422,0x4942,0x40942,0x400942,0x84142,0x108142,0x210442,0x400870,0x24b0,0x204b0,0x2004b0,0x420b0,0x820b0,0x240b0,0x840b0,0x2040b0,0x4930,0x400930,0x42130,0x82130,0x102130,0x408130,0x102430,0x24d0,0x204d0,0x2004d0,0x420d0,0x240d0,0x840d0,0x2040d0,0x2400d0,0x4950,0x42150,0x82150,0x102150,0x84150,0x104150,0x48150,0x208450,0x408450,0x240850,0x24e0,0x204e0,0x2004e0,0x420e0,0x820e0,0x240e0,0x2040e0,0x2400e0,0x4960,0x82160,0x102160,0x108160,0x480160]
def d_0x40cb_dg : List Nat := [0x7206407]
def d_0x40cb_chunks : List Nat := [
0x720d30d300006e0d20d200003d0d10d100006a0d00d00000390cf0cf00002f0ce0ce00004e0cd0cd0000420cc0cc0000250cb0cb00001d0ca0ca00005607e0810c90c900004906f0720c80c800004506b0720c70c700003a07a07f0c60c600003007a07e0c50c500003006b0700c40c400002006b06e0c30c300002003a03d0c20c200003907907f0c10c100002f07907e0c00c000002f06a0700bf0bf00002707907d0be0be00002706a06f0bd0bd00004e0770810bc0bc00002507707d0bb0bb0000250420490ba0ba00001d04e0540b90b900000c07707a0b80b800000c0420450b70b700000c01d0200b60b60000720b50b50000560b40b400006e0b30b30000540b20b200003d0b10b10000390b00b000004e0af0af0000420ae0ae0000250ad0ad00001d0ac0ac0000720ab0ab0000700aa0aa00006f0a90a900006e0a80a800003d0a70a700006a0a60a60000390a50a500002f0a40a40000270a30a30000420a20a200005e0a00a000001a09f09f00001709e09e00000109d09d,
0x3c03e0ff0ff00000a0430440fe0fe00000704c0500fd0fd00000701b01f0fc0fc00003c0fb0fb00003c0fa0fa0000230f90f90000850860870f80870000840860870f70f70000840850870f60f60000840850860f50f500005607e0810f408100004906f0720f30f300004506b0720f206b00003007a07e0f107a00003006b0700f007000002006b06e0ef02000002003a03d0ee0ee00003907907f0ed07900002f06a0700ec0ec00002706a06f0eb0eb00004e0770810ea0ea00002507707d0e90e90000250420490e804200001d04e0540e70e700000c0420450e60e600005607e0810e50e500004906f0720e40e400004506b0720e30e300003a07a07f0e20e200002006b06e0e10e100002003a03d0e00e000003907907f0df0df00002f07907e0de0de00002f06a0700dd0dd00002707907d0dc0dc00002706a06f0db0db00004e0770810da0da00002507707d0d90d90000250420490d80d800001d04e0540d70d700000c07707a0d60d600000c0420450d50d500000c01d0200d40d4,
0x13413400000901101313313300000603703813213200000600900a13113100005a07608213013000002c05a06212f12f00002402c03412e12e00000b05a05d12d12d00000b02402812c12c00000507607812b12b00000302c02d12a12a00000300500612912900006607508312812800004c06607312704c00002304c05512612600001b07507c12512500001b02302a12412400000704c05012312300000206606812212200000200700912112100000107507612012000000100200311f11f00008311e11e00008011d11d00004a11c11c00007c11b11b00002a11a11a00007b11911900002811811800001f11711700000e11611600007811511500006811411400002d11311300000911211200000211111100008311011000008010f10f00005810e10e00002a10d10d00005110c10c00002810b10b00000e10a10a00007810910900006810810800002d10710700000910610600000610510500007610410400000310310300007510210200000210110100003c06d071100100000029,
0x16416400000302c02d16316300000300500616216200006607508316116100001b07507c16016000000206606815f15f00000200700915e15e00000107507615d15d00008315c15c00007315b15b00008015a15a00004a15915900007c15815800005115715700002815615600001415515500000e15415400006815315300002d15215200000915115100000615015000000314f14f00007514e14e00000214d14d00007408208314c14c00006408008214b14b00005707107314a14a00004b05705814914900004a06206414814800003f04a04b14714700004807c08014614600003304804a14514500002a03303414414400006d07b08314314300002207b07c14214200002202902a14114100002805105514014000001902802913f13f00004405005813e13e00001f04404813d13d00000e05005113c13c00000e01301413b13b00004307808013a13a00001707807b13913900000a00d00e13813800003706807113713700002d03703f13613600001106806c13513500001102d031,
0x300500618e18e00006607508318d18d00001b07507c18c01b00000701b01f18b00700000200700918a18a00000100200318918900007408208318818800006408008218718700004b05705818618600004a06206418506200003f04a04b18418400004807c08018318300003304804a18218200002a03303418118100006d07b08318018000002903c03e17f17f00002207b07c17e17e00002103103317d17d00002805105517c17c00001902802917b17b00004405005817a17a00001f04404817917900001301f02117817800000e05005117717700000e01301417601400004307808017517500003804304b17403800001707807b17317300000a00d00e17217200003706807117117100002d03703f17017000001106806c16f16f00001102d03116e16e00000901101316d16d00000603703816c16c00000600900a16b16b00005a07608216a16a00002c05a06216916900002402c03416816800000b05a05d16716700000b02402816616600000507607816516500000500b00d,
0x1c04d0541b91b90000160410471b81b80000080360391b71b70000080160181b61b60000101b51b500002606906f1b41b400001e04f0541b31b300001c04d0541b21b200000806706a1b11b10000080360391b01b00000080160181af1af0000740820831ae0820000650730741ad0730000640800821ac0800000580640651ab1ab0000570710731aa07100004b0570581a904b00003e0550571a81a800003403e03f1a71a700004807c0801a604800002a0330341a503300006d07b0831a407b00003c06d0711a31a300002207b07c1a21a20000210310331a10310000280510551a005100001902802919f19f00004405005819e04400001f04404819d19d00001301f02119c19c00000e05005119b00e00004307808019a04300001707807b19901700000a00d00e19800d00003706807119719700002d03703f19619600001106806c19519500001102d03119419400000901101319319300000600900a19200600000b02402819102400000507607819000500000302c02d18f02c,
0x400f0121e41e400003905c0631e303900001e06906e1e21e200001e05b0601e11e100001c03603d1e01e000001604d0531df0530000160410471de1de00001004d0521dd1dd0000100410461dc1dc00001003603b1db1db0000080160181da1da0000350590631d91d900001505905f1d81d80000150400471d71d700001502b0321d61d600000f03503b1d51d500000405905b1d41d400000402b02e1d31d300000400f0121d21d200001204f0521d11d100001c06706e1d01d000001004d0521cf1cf0000100410461ce1ce00001003603b1cd1cd00000806706a1cc06a0000080160181cb1cb00001505905f1ca1ca0000150400471c91c900001502b0321c81c800000f0400461c71c700000f03503b1c61c600000405905b1c51c500000402b02e1c41c400000400f0121c31c300006a1c21c200002605b0611c106100001c04d0541c01c00000160410471bf1bf00000806706a1be1be0000080360391bd1bd0000080160181bc1bc00002606906f1bb1bb00001e04f0541ba1ba,
0x9300009c15116d1e409c00008a08b0971d000009009c0930930000c710211a00011711b11a0be11b0000b413412a1dd14e00012514214611b1d714200004400e0e61d80001a70420e911e04c0eb0440e90001a70330ee0e70511a700011e0ea0790710c000013c13e0b713e0000b91441450ba0c90000c90c00c513c0c50001d80801d71460b30b20b114a0b20000e703304804204c00012304c1230001a20481de16000009601b14e1601610d21610000b60c213710200007b08211e11e00006b0f30b50b50000c70c80b51180b500016112012000008a15d1601021201251d01200000e30e40ab10b0ab0001231260bd12300011e12814314c1d811e00015c16118018805f05f00008800400f0150591f10590000410670721f007200001c04d0541ef05400001004d0521ee1ee0000100410461ed1ed0000080160181ec0160000350590631eb06300001505905f1ea05f00001502b0321e902b00000f0400461e81e800000f03503b1e703b00000405905b1e605b00000402b02e1e51e5,
0x8b09309c13109009300012312512212111f0bf0bd1341361241130c10c21dc1200da15e15f1010a60c20000d60d90da17c0da0001091dc1dc0001dc1641dc0001641651620d61640001691dc1511680b31dc0000731790d417d10b0870d91dc10f1dc0001831790de1821790000d70a718617d0000d50d81660730001631510dd0a517116800009809c09c0001e41e517d1691631680d40d705b0d90d80141860a510f0800b50820730811690000440800810800001dd1dc0441dc0001961131db1130000d50d810b0a00001630dd16f0b31e40b300012509809c16b16c0df1731751091090001230bc0b912512500009d12312212111f0bf0bd1341361440c10a50c210910713f0dd16f0b30a01b21b11af1001b010900008909d0fc0fd1b21b200008909d0f50f90a00a000008909d09d0000590890890001530870b31dd1db19d1a80f30b300003b1ed19704b19619d0701e20811180f60801b509f0a01b61b80610fe0a000008a1d008b0980931320c113909c09510516c0df1731cb,
0x9d1af1af0000890fd0890000890fc0fc0000890f90f900019300618a0c21930000c208a1dc0c20001dc0d31dc0000d309c0d300009c0980730da08b1791870d40d71661770db18010c0c50bb12e09c00014314c1041ca10c00009c08b08d09c00008e09c16b16c0df17517310c09c0000a70c912f12e13e14a0bb0ba0a512b1451100b60db0dd0e310c16e0441520871d408007a00e1560810f311e10c00007007a11e07a0000c514314c12b1ed1c81ca1c91881460db0b918114a0a70a70001100db0dd0e316e17c0441520871d31ed0001ed1ee04404400013513711709312a1290c51d211211409109c16b16c0df0a51751100870db0dd0e30d318117c04419d0540d300008a0911031630940a40910000980730da08b17912a1290d40d70c51d21771861041120a51170001171dc1dc0001dc0c512a08b0930981dc0001dc0980da08b10416416a12b1301c51dc0001170c913e0bd1401440c31170000bf0c413813b13e1d20b91161170ee02019711700009312b12a0bf1121331d21dc,
0x9010c16d16f00016f16d16d00008a1e41c308710c00008a0b20c511410c1c008d12e1c000013513712a1d51131140ec11400008a1c008d12e19f00008a14314c11e0eb0ec0330ee19f0510b21ca0da1800e10d01561520dc0e51770b200016f1710df0e203b1771520e518000008a1ca0d01101801ca0000d20e10d01721781e40d00000871801ca1ca0001ca0e11ca0000e10e31790e100008a15617e0e40db17518701417a1c51ca0d712b08b08d1351371311cd1b90fb0f61bc1be1bd1001ca0000fc0891b909d0f71b90001af1b009e1000ff0fb1bb0fb00008a1801881ca18000008a17917e0e41ca18817e0001971960ec19600016b16c0a50a500016d16e0dd16d00008a1751871c510f0c20000ba0b712c0fd0000c50bb12e12e00008a08b08e1c000008a0da09807316a08b1790d40d71661770db18010c0c50bb12e10c00009d1c009d00009d1bf1bf00009d1be1be00009d1bd1bd00009d1bc1bc00009d1b91b900009d1b81b800009d1b71b700009d1b61b600009d1b01b0000,
0x12008c0da15e15f10106a08c00013012312512212111f1330bf0bd1361131240c10b00ec08211412008c0da15e15f10106a1140001140da09816a16407305b17917d08711400016d1731030871530e10a81661790e411400008a1c011410416d13013000013008b08d1331730331d21d513213000003315208713a1311cd1c70c80bf1711791440a80330001e403b16c1730000871531cf06a0e117710300009010c1520001331340bf1330001321360900bf10c13303300012b1301c41c512a1030bf0c41d210c13c12c16b16c0c80df0cf14611d0c21730871c60331520ec15c0a90a81811300000aa1c81531190eb0ec06b0510330fa1b81b40f71bc1be1bd1000330001b71b61000ff09e1b41b40000fc08909d1b30f709e0fe1b81b80000f60fa0fc08909d0fa0001bc1bd0fa0fa0000fd1460b90c313e1400bd1c500012a1330bf10300016408e10316312a1c41c40000da09816408b10416a12b1301c510400008a0c516f09808b12a12e1140000c508a19f13412a1361d508b0c1131,
0x1371321361331c30bf0c410a0c40000b00b113d13d0000e108a1671351370c01c70c10c610a15c00011d11c0c511c0000c70c80ab16700012312512212111f1330bf0bd1361240c10b00c308c11d15b0da05f0ab17915a0ca11f00016d16708715b0ab0a817915b00015c17115b1cd0e516315b00016d0d117105f0df0e20631771670e51cf1071670000ab1790a80d110703818605b0e51870d10000eb0ec1a70eb00019319607914d0171960000171951940ec01700009618d16108a0da12511112212115e15f14d1011c214d00011401704309a01700015308a09816d12909a15016c03b09a00008b08e12900008e1c412908e00009810408b0c512e12a09800012312512212111f1330bf0bd1361131240c10b00ec0c311508213f08c1530da09805f0730e11791660d70db17715300016d10316416309e0871530a61d10e117715300003b1e802b17118617917f1d11b20f50f90f61bb0fc0891ba09e0fe1bf09e0001bc1bd09e1001bb1bb0001b20fb1b200016d09a10316c03b103000,
0xe117c17201410a1c315a0000dd0db17c1810d717c00008a16d0901c31081071060dd1490001460b90b613e1491400c10bd11e0b60001961a704c0310420ee04311f08a0a216d12915a17105f0e20df1770e50620e911c13d19f0e90000b115c0e91071341ce0e90000c50e91330bf1c71060e900012a0c50e90c70c812c15c00008d0fd0b10000b111c15a15c08d0fd15a0000e10620dd1721770e515a18705b15a0000621701590630620000e119f13d15c1790b110b12a1341361440b01d90c813114c0900c61c310710a0dd0b10000e10c50e91330c70c80bf12c1310901c310a10b0db10b0000e111a0b11371360c80bf0a810a10b0db0b100013d1461321361e10c514b13d00016715c1350c00dd1c70c510715c0001461450c514600008d19f0ac0fd14619f0001960da05f0e10a115515a1570d80d717b1810dd1720c40a20ac0ad10d1441411c80a200011c0870a20a20001960cb0ca16617b1790161721780c40a111c0ba0b70a20a00a10000ac0ad0a110d0a10000e115c11c13d,
0x421da04308a12916f1730331d51d21320ab0001250fd0ba0b708a08b1400b10bc0ab11e0fd00019615a1491330c70c812414412c13f0ab08a0bf1d608b16d1311181060900431c30871e50cf1701240001221351370c008a0c50c10c612a13108b17214914900019611a1de12215a15a0001961330c812c13f1401da08a08b0ab16d1e01de1181de0001960430480e715b1d61e01361e000015b0bf1310901061c30871e50cf17015b00013615b15b0000da05f0e10ab17c1771790d70ab0001961211da11804304811f1da00011f0e711f0000e60421181180001460b614b14b00014b1221210c30bf0bd1481470390c111d0e604211814b00008a15a1330c314b14b00014b0bf0bd1481470390c111d0e604211814b00013117216d1291060aa14b17105f0df14b0000e10dd0db1701070cf0c508714b1d40430e604215614b0001c316c0900df12a12c05f0aa0a90a81810aa00016b1061c31060000da05f0e117c17201410a1c317200008a1351370c01020c50c112a13108b1490da05f,
0x16013900012312514e12300008a1d21d313413b1c509b09b0001960ab1d80e70ea04c00719c19d1a20e604200d1da1730b51460c31d50be13213a1250af1c508a13e09b13e0001960e011b14b10212814c11611808a0e20ba1351371730da0a30cc0cd17917d17a0d411017c17300008715817d0d40a30a300016d1730871c71c61711840e10dd15417300013a0d816d1561730e20001960c60be12814c14308a1d713a1d213513b0af1400d816d1731560e00000e00e21561540dc1560000e10e21710e20000c21580a30e10e01710e00001561540e40a31100a30000da0c20cc0d50d81560d800019608b08d08f09b09209b0001021461420ae0c61370c60001961da11e14b0be0b80c61371da0000be12c13f1400530be0000bb0be14e13c0be00011b1021161180be14b0001961da11b1d50c31da0001961320ae0b61da00013314e1321231320001161180bd1d50001d51d21321320001960790eb08207b0ab0ab0000ab18d0ab00019614b0fd1491241330c70c80ab1a70e915c13f16d,
0xe70ea0480420e70001180e60420240420001180c70bd0c813813c1460b912108a0960971d008e07312a12d0da0c50c213c00019613e1020eb0711a30e70ea04c04801b0820fd1491330c71601460901180bd12113108a17216d1291060aa0870160ce1701070df0c505f10f0e10e417b1180001400bd12113113c08a0b417212a16d1290901061c31070dd0de05f09000012c13f1400531400000c812c13f1181601600000b60fd0fd0001961d80e70ea04c00719c19d1a20e604200d1d51711020c611b1020001960be12814c11e14214308a1d21161181860ba1351370a316d12907212b0a51e40871cd1c71711840e10dd1541710001050a50a50000da0a30cc0cd17917d17a0d411017c0a300016d12910c16b16c0a50df10808717507207200019613a0d815616d1291e81ee0c217a1860df1860001961d61d713a1471d20d813513b16d1290af1401561e81ee1e410e0a51d200019614b0be0be0001961390c71d50be1d50000c70c31460c70001961420c31d512309b12b13a139,
0x8e09707b08a11818909918900009708a0481d008e08e00008a1891180970970000481181891d01d000004808a08a00004812512204800007b1181891890000480e70421d81ab04b0790eb18d07b0fd14907b0000c713c12c0480480001181210e70421d81ab04b0790eb18d07b0050481d011f04800011818902c18e1d01251210bf1360c108c09716409914f1631e5121]

theorem tm_40cb : ∀ v, v < 24 → (Tm 0x40cb).testBit v = true → v < 4 ∨ (7 ≤ v ∧ (0x40cb : Nat).testBit (v - 7) = true) := by decide
theorem rm_40cb : ∀ v, v < 24 → (Rm 0x40cb).testBit v = true → 4 ≤ v ∧ ¬ (7 ≤ v ∧ (0x40cb : Nat).testBit (v - 7) = true) := by decide
def desc_40cb : descOK 0x40cb d_0x40cb_d3 d_0x40cb_d4r d_0x40cb_d4k d_0x40cb_d5 d_0x40cb_dg = true := by decide +kernel
def cert_40cb : checkRef 12 12 4095 255 609 43 (fullMask d_0x40cb_fmask d_0x40cb_d3 d_0x40cb_d4r d_0x40cb_d4k d_0x40cb_d5 d_0x40cb_dg) (inputs4 d_0x40cb_d3 d_0x40cb_d4r d_0x40cb_d4k d_0x40cb_d5 d_0x40cb_dg) d_0x40cb_chunks = true := by
  decide +kernel

-- params: depth 12 tokBits 12 tokMask 4095 perChunkM1 255 steps 149 chainFuel 83 nfixed 1179
def d_0x214b_fmask : Nat := 0x80000008002b00000000000000000000000000000000000000000000000000000000000000360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038ffffffeef7fcfffffffbfedb7dfedfff6b
def d_0x214b_d3 : List Nat := []
def d_0x214b_d4r : List Nat := [0x1230,0x400830,0x401030,0x84030,0x240030,0x1250,0x400850,0x81210,0x801210,0x84210,0x204210,0x90210,0x210210,0x810210,0x24810,0x204810,0x410810,0x420810,0x820810,0x240810,0x840810,0x421010,0x821010,0x481010,0x1260,0x81220,0x801220,0x84220,0x204220,0x90220,0x210220,0x810220,0x24820,0x204820,0x210820,0x410820,0x810820,0x420820,0x820820,0x240820,0x840820,0x421020,0x821020,0x841020,0x481020,0x81240,0x801240,0x84240,0x204240,0x210240,0x810240,0x24840,0x204840,0x210840,0x410840,0x810840,0x420840,0x240840,0x840840,0x421040,0x821040,0x841040,0x481040,0x490040]
def d_0x214b_d4k : List Nat := [0x71,0x2b0,0x8b0,0x100b0,0x8000b0,0x630,0xa30,0x20230,0x400230,0x1830,0x80830,0x11030,0x201030,0x30030,0xa0030,0xa00030,0xa50,0x1850,0x80850,0x11050,0x201050,0x30050,0x880050,0x800190,0xa90,0x400290,0x8890,0x18090,0x808090,0x110090,0x500090,0xc00090,0x11110,0x201110,0x30110,0xa00110,0xe10,0x2a10,0x22210,0x402210,0x60210,0x440210,0x1c10,0x880410,0x3810,0x101810,0x88810,0x180810,0x203010,0x15010,0x111010,0x80c010,0x54010,0x444010,0xc04010,0x38010,0x888010,0x70010,0xe0010,0x2a0010,0xa80010,0xe00010,0xa60,0x1860,0x2860,0x80860,0x11060,0x804060,0x30060,0x880060,0x101a0,0x8001a0,0xaa0,0x11120,0x201120,0x30120,0xa00120,0xe20,0x2a20,0x60220,0x440220,0x1c20,0x80c20,0x880420,0x3820,0x101820,0x88820,0x180820,0x203020,0x15020,0x111020,0x222020,0x54020,0xc04020,0x38020,0x70020,0xa80020,0xe00020,0xac0,0x11140,0x30140,0xe40,0x2a40,0x22240,0x60240,0x1c40,0x880440,0x3840,0x101840,0xa840,0x88840,0x180840,0x203040,0x15040,0x111040,0x406040,0x222040,0x54040,0xc04040,0x38040,0x888040,0x70040,0xa80040,0xe00040]
def d_0x214b_d5 : List Nat := [0x24b0,0x2004b0,0x410b0,0x420b0,0x820b0,0x102130,0x104130,0x48130,0x108130,0x408130,0x480130,0x108230,0x102430,0x108430,0x24d0,0x420d0,0x102150,0x108150,0x102450,0x24e0,0x2004e0,0x102160,0x104160,0x48160,0x108160,0x108260,0x102460,0x902060]
def d_0x214b_dg : List Nat := []
def d_0x214b_chunks : List Nat := [
0x908e09307f0e607f00000600500205e0de0c70870c700006a00107101807806905b06205c0190ca0dd0e20e514b0ca00006405f07306e02907806905b09b09c0e509c00000b00701201100c04d04902000902402301604b04501306f1291371380c012f13115e15c0a912010f11f15806f00000b00701201104904800c04a04701011711a11b15c15c00005705306305e0220780770680a80a91270a900000c02306305e02207807706810510815e0a912715e00006b00a07302907406e0320370300270b40c20c312e0c300002000902401604d04900c02307206d02212913713806f0c01051080aa06f00006b00a07302907406e0320370300270a00b00b11150a000004d04902000902402301604b04501306f12010f11f15806f00006b02107206d02201100f00604904800c0a50aa11411b06f06f00002b02801507406d03103703602d0b90c013f0c000002401604d04902307606f04a05505401201100c05605301513713815d1361310ba06f00000c0230570530221051080a815e,
0x701000d0030e90cd09b0970d70eb0f01500cd00002a00f03703002703302e00d0cd0ec0ee1450cd00007706a05405000906e06b00a07e0e80e90e708e0e900005601405705102102402301602d02602006405f0290900920f70e809b0e800006a00107101807806905b06205c01907705601405705102102402301602d0670dd0e20e508714b0d50900920f70d309c06200005d00206705b04406e00a07206b02102000902402301604b0450130ac0df0e408e0930d10e60f714806700006e00a07206b02102302000902501f01806205c01908708e0930d10e60e114b0ac00000600500206405e0280270de0870970cd08700007202207302807406d03103703602d0aa0ac0ae1250ae00007202207302807406d03103703602d15c1570aa0ac0ae12515c00004d04902000902402301602b02805605301505805502a02d02c02507505a07807706804a04500e03f03a01405d05b0020a912010f11f0a60a71211241261271570a108107c0ca07f0df0c715700006e00a07206b021023020,
0x8f09010209000000b00701201104904800c0f00f20f30d70d700006e00a07206b02102401604d04902303f03a05605101405a05804205505401207306d02800c00b00708e0930f70f808f0901010f60980d70f009800007206d0220240230160bd0c01370c000000b00704904800c04a04701012f1320d71540d70000560150590530310360340240a90a70ad1220ad00007505a07807706806605f03d1261270b207d00007c07d07e07e0000700610780770680560510140fc1030900fc00002107206d02201100f00600500200b00704800c04d04902000902402301602b02805301503703602d02c02507505a05505401203f03a06e06b00a07006107807706805605101406f0b80bd12c12812f13215c1050ae0a912010f11f0a60a712512412612711e0a106207c0810840cd14507e0e708e0fc1030900840000230200540500090570510210e60e70920e700006000f06505d03003302e07a07907b00401000d0030ed0ef1450c60cb15014500005f02906405e02801100f00600c00b,
0xb812810409f0a20a411c1221230af1110d31490b800002000902304a04500e1290d915208a00000700400500201100f01000d00307206b02102402301603f03a01403c06505d03006402906605f03d04303705a05804205905303100611911310e1140801551040b81370b51070b211614409b09d10010108a0990cc0b200005b00206503005d03202e0080df0ef0ce14414400003d03a00a05601405705102107506c03b07807006106405f02902d02602005d05b00209f0a20a41191230af1110880df07c08008108208511900006402906603d05f04209b09d0880d408800007107001e06405f02904304203707707505a05905303104e04800600500203d03a00a03c0980fc0900f90f609b08d1001020e80990f507312810409f0860d00f900000700400500201100f00601000d00311310e11410415510400007206b02102000902402301603f03a01404001c03c04c0450190b81291370b51340d815307300002402301606305e0220d70f70960f600003f03a05605101407707505a,
0xb807c0f00d70800bc1371380b912d1510bb0ae0a915710805b00000b00701201100c01000d00311711a0cf1420bb0000a007d0ad15115100005705306305e0220780770680c30bb0bc1410bc00002000902402301602b02805605301503703602d03302e00d05400700400605204f0031291370b90ba13f1510da0c51130cc14315100005601405705102107807006102d02602006405f0290a20a40821231110af0c50000560140570510210240230160b50b60b71370b500007505a0780770680c306606304103f03a0140240230161401410c50b51370b500001201100c1310d70d700005905307406d03107807706809909a1030b800000b00701201104904800c06505d03005905307406d0310780770680c30840a007d0ad0c012f1311320f90b20d70b80ef09909a1030c300006302205e02800903702c02504d04902302a02700f07206b00600500203d03a00a05601405705102104003c01c03603402407807006106405f02902602002d03502f0190960970e60ff0fd0f80ec08a,
0xd200006a05007505a07807706805406605c0391121261270d214c14c00002401602307707505a03f0ae0a90ad11f0d11260890ef00006505d0300ef0b805d00000b00701201104904800600500206302206405e02805605301502000902d02c02503703002705804200c02401602307707505a03f0b505b13712f1311320d71280f60960970950e60fd0ee10114915c1050ae0a90ad11f0d112608914900003d03a00a05601405705102104003c01c03603402407807006106405f02902602002d03502f0190a007d0ad10409f0a20a411c1221230af1110d314914900002000902401604d04902302b02805605301502a0270780770680c300c00b00500200700401100f00601000d0030bc1291371380b90ba12d1410d90f00de0eb0df07c0a007d0800ad0c51131140cc14213700006302205e02309608c0d90d900000c00b00700500201100f0060230f00de0eb07c0bb0800ae0a91571080df00005b00206006505d03000c00b00702401604d04902b02801502a02700f0230df0ed0ef,
0x1507406d03107707505a00b01201104904800c00700400600500207206b02102000902304a04500e05d0960970e60f70fd0f80ec0ee09509a1020ef11711a11b06013412b12810410e0a510f0d114706d00014c10e10e00003d03a00a04e04804003c01c07707505a0560140570510210780700610c306405f02902602002d04c0450190b31351341400b60b713c0c112a0db15313400000f00601d01c01103d03a00a04e04803c07707505a0c305601405705102106106001706405f02902602002d04c04501912c1330b31351400b60b71390c112a0db15306000002300600500203d03a00a06c03b04e04803c07707505a01000d00305601405705102107a07907b0780700610c304a04500e06405f02902d0260200690d10a410e0800d20b31301351401550b60b70c613c1520c112a10e00004a04500e06a06900102302000905702103d03a00a06c03b07707505a01000d00305605101403c0700c303f14710d10f0800a40d20b31301401550b610710908906900000700600412b104,
0x4f00303c01100f00603d03a00a0de0eb07c08015611310711409f05200003d03a00a06c03b07707505a0c300500201100f00612c0b310613014011e0de0eb11307c08011e00006302206405e02802000904d04902302d02c02505d0960970e60f80fd06011e00000c00b00700500205204f01000d00303c00603d03a00a0f00de07c1561421070cc09f11300000600403c03b00703d03a00a11311809f11800000f00601100a11410609e10600000c00b00700500204d04902401602302000905505401202b02801502c02500f00601d01c01103d03a00a04e04803c07707505a04c04501905601405705102102d0780700610c306405f02906d0f00de0eb07c0bb0800ae0a90ad12011f10f12611e0a60811240c612c1330b313514015a0b60b710a13c0c115a00003d03a00a07506c03b0c304e04801000303c07a07907b03e03800d0d60b313013515015c0d80c61460c600000700400601000d00312b0d61500d600006302206405e02802401602d02c02504d02a00f037030027056053,
0xdb0e70f20f315208a0da0920da00006e06b03d03a00a07104004e04803c07707505a06405f02905705102102d04c04501908e08d0fc0fe0f510209b0920e80db1530db00006506103402b02801507206b02103703602d08c0b80fb05d0940fc0930ff0fb00006402806302205e02d09709608c0db08c0000700610780770680c305605301513c1410ba14100003d03a00a05601405705102104003c01c07807006102001f00109f0a20a408311c12310c07c0ca10c00001100f00601000d0031140cc1421140000c508108308300003d03a00a05601405705102104001c04e04803c07807006106405f02902d02602000c00b00700500201100f00615a0a007d0ad11811e0521280d209f0a20a411c11d1230af1110e60f00de0eb0d60e600006302206405e02802000904d04902302d02c02504c04501905d0960970e60f80d30fd14a0e600003d03a00a06c03b07707505a0c306302206405e02802000904d04902302d02c0250b313014005205d0960970e60f80fd134052000005002052,
0x8d08b0dc08b0000e707e13413400005705107206b02106305e02207807706809209309610310300002401604d04902302501f01802b0280150f70f80e109413413400003d03a00a0750c309f09e10b09e00008a0e00b50d80e000001100f00600203d03a00a04004e04803c07206b02101c01800504d04401f04c04601a12c1280d209f08310c11c11d07c0c80930e00e314d0e000003d03a00a07107707505a04e0560140570510210780700610c306405f02902d02602004904800c04001c03c04c0450190b313e1401350b60b713c0c112a0db0e70f30910f40d81530d800003f01404103a02102402301608f0910f709100000700400500201100f00603d03a00a03c0ea0de0eb07c11408009f0830b509e0b310708a00006405e02803703602c02502d02602005905303107707505a0c305805502a06605f03d04d04902300700400500201100f0060bc1410be13f13d12a0bf14013a0c40b51380fb0da0ea0de0eb07c11408008315200001201104904800c04a04500e054057051021,
0xa003f03a01404001c03c0fa04c04701b0d806012b1281200ae11711b0d20a511f0a111c0d014f14f00004d04902401602302000907807706802b02801502d02c0250a004110407e0a90ad12011f10f1270a612406212000007707505a04102103f03a0140240230160a00a41260a30a111f0410000560140570510210240230160a00a20a411f0a400006e06b03d03a00a07707505a0590530310360340240fb09d1030f708e08d1020900990fa0fa00002402301602b02805605301505a0580420910f70940951010f700006405e02803703002705905303105a05804206605f03d0a005d0970ee09910109d14906d09d00006405e0280bc1410be0fb0fb00006405e02803703002705905303105a05804206605f03d0a007d0ad1181520e009f05d0970ee09910109d1490e60a000001100f00600500203d03a00a05705102104001c04e04803c02501804d04401f04c04601a10308b12c1280d209f0a408311c11d07c0c90e10e314d09f00006e06b03d03a00a0750c30b50b309e13408e,
0xeb0de06e12c0d612c00006405e02803703602d02602005905303107707505a0c305805502a06605f03d04d0490800230a00bc1410be13f12a0bf14013a0c40b513808207c0ae0a915710813f00000c00b0070a00fa06e07c0eb0de0ea11711407c00008007c0540500090a00a408211008200007c0800800000de07c07c00001100f0060fa06e0eb0eb0000060050020fa06e0de0de0000070060040fa06e0ea0ea00006405e02803703602c02502d02602005905303107707505a0c305805502a06605f03d04d0490230fa06e0bc1410be13f13d12a0bf14013a0c41380da06e00000400f00600500200b00701201104904800c0fa0a004a04701006e0d70e70f00f20f30d812b12c1281200ae11711a11b0cf14e06e00006e06b03d03a00a07104007705a07506c03b04e03c0fa06405f02905705102101201100b00704904800600500200c0a008e08d0fc0fe1020f10f509b0920e814f0b513112f13212812015c0ae10506e00000400600500200b00704904800c07206b021024023016,
0x4c04601a07c11b12c04e13e11c13f15b01a00003c06a13f0b301410713f00004003c01c06a01411c11c00003f03a01407c11f0a10140000240230160a006b11f11f00007206b02104107c0a506b00007c04104100006a07c07c00004904800c0a006a11b11b00006a05007807706806405e02803703602c02502d05102903502f01913e12a0340ae0a90ad1121270ab12512410a15906a00002d02602005102912a12a00006405f0290b50610c10290000780700610c30b613c0610000360340240510b613b03400005705102112c1400b705100005605101412c1400b60b600004e04803c13f0b313504e00007707505a0c30b31401400000750710400c30b313e13e00003d03a00a12c0b50b30b300012c0b50b500001100f00613f0fa0800ea]

theorem tm_214b : ∀ v, v < 24 → (Tm 0x214b).testBit v = true → v < 4 ∨ (7 ≤ v ∧ (0x214b : Nat).testBit (v - 7) = true) := by decide
theorem rm_214b : ∀ v, v < 24 → (Rm 0x214b).testBit v = true → 4 ≤ v ∧ ¬ (7 ≤ v ∧ (0x214b : Nat).testBit (v - 7) = true) := by decide
def desc_214b : descOK 0x214b d_0x214b_d3 d_0x214b_d4r d_0x214b_d4k d_0x214b_d5 d_0x214b_dg = true := by decide +kernel
def cert_214b : checkRef 12 12 4095 255 149 83 (fullMask d_0x214b_fmask d_0x214b_d3 d_0x214b_d4r d_0x214b_d4k d_0x214b_d5 d_0x214b_dg) (inputs4 d_0x214b_d3 d_0x214b_d4r d_0x214b_d4k d_0x214b_d5 d_0x214b_dg) d_0x214b_chunks = true := by
  decide +kernel

-- params: depth 12 tokBits 12 tokMask 4095 perChunkM1 255 steps 646 chainFuel 67 nfixed 1179
def d_0x814b_fmask : Nat := 0x8000000808ab0000000000000000000000000000000000000000000000000000000000100046000000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000000000000000000000000000000000000001a052bfffbffbffffffefffffffffeb6fffffffff
def d_0x814b_d3 : List Nat := [0x7,0xb,0xd,0x182,0x8082,0x400082,0x502,0x184,0x8084,0x400084,0x504,0xa004,0x188,0x8088,0x400088,0x508,0xa008,0x402008]
def d_0x814b_d4r : List Nat := [0x81030,0x84030,0x204030,0x90030,0x240030,0x100250,0x4850,0x41050,0x84050,0x104050,0x204050,0x240050,0x81210,0x801210,0x84210,0x104210,0x204210,0x90210,0x210210,0x810210,0x900210,0x24810,0x204810,0x210810,0x810810,0x820810,0x240810,0x840810,0x821010,0x124010,0x920010,0x40860,0x41060,0x81060,0x84060,0x204060,0x90060,0x120060,0x81220,0x84220,0x104220,0x204220,0x90220,0x210220,0x900220,0x24820,0x204820,0x210820,0x810820,0x820820,0x240820,0x840820,0x821020,0x124020,0x920020,0x81240,0x801240,0x84240,0x204240,0x90240,0x210240,0x900240,0x24840,0x204840,0x210840,0x820840,0x240840,0x840840,0x821040,0x841040,0x124040,0x920040]
def d_0x814b_d4k : List Nat := [0x53,0x63,0x65,0x39,0x59,0x69,0x71,0x201022,0x201102,0x220102,0x40602,0xc0402,0x203002,0x80c04,0x5404,0x44404,0x804404,0xc0404,0x880404,0x1418,0x2818,0x201018,0x20228,0x220028,0x648,0x201048,0x6048,0xa0048,0x1c08,0x80c08,0x5408,0x44408,0x804408,0xc0408,0x80c008,0xc04008,0xa8008,0x2a0008,0x540008,0x870,0x800070,0x8000b0,0x800130,0xa30,0x20230,0x40230,0x8830,0x80830,0x804030,0x808030,0xa00030,0xa50,0x20250,0x400250,0x80850,0x14050,0x804050,0x220050,0x880050,0xa00050,0xc00050,0x390,0x800190,0xa90,0x100890,0x808090,0xc00090,0x20310,0x1510,0x800510,0x201110,0x30110,0xa00110,0xe10,0x40610,0x2a10,0x22210,0x402210,0x60210,0x440210,0x1c10,0x80c10,0x804410,0x880410,0x101810,0xa810,0x88810,0x180810,0x15010,0x111010,0x80c010,0x54010,0xc04010,0x888010,0x70010,0x540010,0xa80010,0xe00010,0x800160,0xa60,0x20260,0x40260,0x1860,0x80860,0x44060,0x804060,0xa00060,0xc00060,0x8001a0,0xaa0,0x1008a0,0x8080a0,0xc000a0,0x720,0x20320,0x11120,0x201120,0x30120,0x220120,0xa00120,0xe20,0x40620,0x2a20,0x22220,0x60220,0x440220,0x1c20,0x80c20,0x804420,0x880420,0x3820,0x101820,0x88820,0x180820,0x203020,0x15020,0x301020,0x222020,0x80c020,0x54020,0xc04020,0x70020,0x150020,0xe0020,0xa80020,0xe00020,0xac0,0xc000c0,0x20340,0x220140,0xa00140,0xe40,0x2a40,0x22240,0x402240,0x60240,0x440240,0x80c40,0x804440,0xc0440,0x101840,0x88840,0x180840,0x15040,0x301040,0x80c040,0x54040,0xc04040,0x888040,0xe0040,0x2a0040,0x380040,0xa80040,0x700040,0xe00040]
def d_0x814b_d5 : List Nat := [0x408106,0x109a,0x20009a,0x10aa,0x2000aa,0x812a,0x4810a,0x40810a,0x920a,0x20820a,0x408112,0x204a2,0x2004a2,0x480122,0x204c2,0x2004c2,0x408142,0x480142,0x20ac,0x40810c,0x84080c,0x84100c,0x840a4,0x24c4,0x84144,0x400d8,0x40158,0x100158,0x400158,0x21098,0x41098,0x81098,0x82098,0x24098,0x84098,0x204098,0x4918,0x40918,0x42118,0x84118,0x48118,0x210a8,0x410a8,0x810a8,0x420a8,0x240a8,0x840a8,0x2040a8,0x2400a8,0x4928,0x40928,0x84128,0x480128,0x210c8,0x410c8,0x810c8,0x420c8,0x240c8,0x840c8,0x2040c8,0x2400c8,0x4948,0x40948,0x82148,0x84148,0x480148,0x24b0,0x204b0,0x2004b0,0x420b0,0x820b0,0x840b0,0x42130,0x82130,0x408130,0x480130,0x208430,0x408430,0x409030,0x24d0,0x2004d0,0x420d0,0x840d0,0x400950,0x42150,0x82150,0x48150,0x108150,0x408150,0x480150,0x208450,0x408450,0x420450,0x409050,0x24e0,0x204e0,0x2004e0,0x420e0,0x820e0,0x840e0,0x2400e0,0x42160,0x84160,0x48160,0x408160,0x480160,0x108460,0x208460,0x408460,0x409060]
def d_0x814b_dg : List Nat := [0x3408586,0x840a00f,0xa40a08d,0xa40a08b,0xa40a087,0xd00058f,0xf40050f,0x1600850f]
def d_0x814b_chunks : List Nat := [
0x5e0d20d20000460d10d10000440d00d00000390cf0cf0000380ce0ce00005407c07f0cd0cd0000310510540cc0cc00002f07807c0cb0cb00003807707d0ca0ca00003805b0620c90c900002e07707c0c80c800002707707b0c70c700002705b0600c60c600001a05b05e0c50c500001a02e0310c40c400004d07507f0c30c300002607507b0c20c20000260590600c10c10000260410480c00c000001805905e0bf0bf00001804d0510be0be0000180410460bd0bd00000d0750780bc0bc00000d0410440bb0bb0000620ba0ba00005e0b90b90000510b80b80000460b70b70000390b60b600001a0b50b500004d0b40b40000620b30b30000480b20b200005e0b10b10000460b00b00000440af0af00006b0ae0ae0000230ad0ad0000050ac0ac0000650ab0ab00001d0aa0aa0000010a90a90000230a80a80000050a70a70000650a60a600001d0a50a50000010a40a40000050a30a30000650a20a200001d0a10a10000010a00a000008308409f09f00008208409e09e00008208309d09d,
0xfe0000850860870fd0870000840860870fc0fc0000840850870fb0fb0000840850860fa0fa0000830860870f90f90000820860870f80f80000820850870f70f700005407c07f0f607f0000310510540f50f500003907807d0f40f400002f07807c0f30f300003807707d0f20f200003805b0620f10f100002e07707c0f002e00002705b0600ef06000001a05b05e0ee0ee00001a02e0310ed0ed00004d07507f0ec0ec0000260590600eb0260000260410480ea04800001805905e0e90180000180410460e80e800000d0750780e70e700000d0410440e60e600005407c07f0e50e50000310510540e40e400002f07807c0e30e300003807707d0e20e200003805b0620e10e100002e07707c0e00e000002707707b0df0df00002705b0600de0de00001a05b05e0dd0dd00001a02e0310dc0dc00004d07507f0db0db0000260590600da0da0000260410480d90d900001805905e0d80d800001804d0510d70d70000180410460d60d600000d0410440d50d50000540d40d40000480d30d3000,
0x100200313413400008113313300008013213200007e13113100006113013000007912f12f00002912e12e00004312d12d00006712c12c00002c12b12b00000912a12a00008012912900007a12812800007912712700004312612600002112512500003612412400002c12312300000912212200007412112100007312012000005506f07111d11d00004906106311c11c00003204704911b03200006c07908111a11a00002407907a11911900003704204a11811800001907607911711700001903703b11611600000e01901b11511500000a04204311411400000a00e00f11311300004911211200001c11111100005c11011000000610f10f00006110e10e00002c10d10d00005c10c10c00001410b10b00000e10a10a00004207607e10910900003704204a10810800001907607910710700001903703b10610600000e01901b10510500000a04204310410400001505c05d10310300003704204a10210200000603603710110100002b05806110010000000c05805c0ff0ff00005c0fe,
0x8116216200008016116100007916016000003b15f15f00004315e15e00000f15d15d00003615c15c00002c15b15b00000915a15a00007415915900007208008115815800006307e08015715700005506f07115615600003303d03e15515500004707a07e15415400006c07908115315300002903b03d15215200002407907a15115100002805005315015000001b02802914f14f00004304f05614e14e00002104304714d14d00001402102314c14c00000f04f05014b14b00004207607e14a14a00001907607914914900000a04204314814800000a00e00f14714700003606706f14614600002c03603e14514500001206706b14414400001202c03014314300000901201414214200000603603714114100000600900a14014000005807408013f13f00002502b03313e13e00000c05805c13d13d00000507407613c13c00000500c00e13b13b00000302b02c13a13a00006507308113913900001d07307a13813800000704b04f137137000002007009136136000001073074135135000,
0x8018d18d00002b05806118c02b00000302b02c18b18b00006507308118a18a00000200700918918900007208008118818800006307e08018718700003e04904a18618600003d05305518518500003303d03e18418400006c07908118318300002903b03d18218200002407907a18118100003005d06118018000005005c06417f17f00001b02802917e17e00001505c05d17d01500004304f05617c17c00002104304717b17b00000f04f05017a17a00000f01401517917900004207607e17817800001907607917717700000a04204317617600000a00e00f17500e00003606706f17417400002c03603e17317300001202c03017217200000901201417117100000603603717017000000600900a16f16f00005807408016e16e00002b05806116d16d00002502b03316c02500000c05805c16b16b00000c02502816a16a00000302b02c16916900000300500616816800006507308116716700001d07307a16601d00000704b04f16504b000002007009164164000001073074163001000,
0x1b80000400660701b71b700001e06606d1b61b600000405705a1b51b500000402a02d1b41b40000400660701b31b300000405705a1b21b200000402a02d1b11b100001e06606d1b01b000009e01f05905f1af01f00009e00d01f0221ae1ae00009e01e06606d1ad1ad00009e01e03503c1ac1ac00009e01e1ab1ab00009e0571aa1aa00009e00b1a91a900009e0571a81a800009e00b1a71a700009d01e06606d1a609d0000720800811a50800000640710721a407100006307e0801a307e0000560630641a21a20000490610631a106100003e04904a1a004a00004707a07e19f04700006c07908119e07900002903b03d19d03b00002407907a19c19c00005005c06419b05000001b02802919a19a00004304f05619904300002104304719819800000f04f05019700f00003704204a19603700001907607919501900000a04204319400a00003606706f19319300002c03603e19219200001206706b19119100001202c03019019000000901201418f18f00000600900a18e006000058074,
0x801701a1e31e30000340570621e21e200001605705e1e105e00001603f0461e01e000001602a0311df03100001003403a1de1de00000b03f0441dd1dd00000b0340391dc03900000b02a02f1db02f0000400660701da1da0000170400461d91d90000080350381d81d800000801701a1d71d70000340570621d61d600001605705e1d51d500001603f0461d41d400001602a0311d31d300001003403a1d21d200000b03f0441d11d100000b0340391d01d000000b02a02f1cf1cf00001e03503c1ce1ce0000170400461cd1cd00001103503a1cc1cc0000080350381cb1cb00000801701a1ca1ca00001605705e1c91c900001603f0461c81c800001602a0311c71c700001003f0451c61c600000b03f0441c51c500000b0340391c41c400000b02a02f1c31c30000661c21c200004c1c11c10000351c01c00000341bf1bf0000170400461be1be0000040100131bd1bd00001603f0461bc1bc00009f03907807d1bb07800009f03807707d1ba07700009f01e06606d1b91b900009f0101b8,
0x6d20e20e00001e03503c20d20d00001704004620c20c00001103503a20b03a00003405706220a06200001603f04620901600001003f04520820800001003403a20720700000405705a20620600000402a02d20502a00000401001320420400002206a06d20320300002d06806e20220200002006806d20120100002005a05f2002000000400660701ff1ff00001e06606d1fe1fe00001e04c0521fd1fd00001e03503c1fc1fc0000110400451fb1fb00001103503a1fa1fa0000080660691f906900001603f0461f81f800001003403a1f71f700000405705a1f61f60000040100131f51f500002206a06d1f41f400002006806d1f31f300002005a05f1f21f20000400660701f11f100001e06606d1f01f00000110400451ef1ef00001103503a1ee1ee00001603f0461ed1ed00001003f0451ec1ec00001003403a1eb1eb00000405705a1ea1ea00000402a02d1e91e90000040100131e81e80000400660701e71e70000170400461e61e60000110400451e51e50000080350381e4038000,
0x902170a50a608d0a30a10a209d0a900011711911a2160aa0a72140900a608d08c0a22140002162180ac0a32151b90002000bf0c51361400911f60952000001491512002000000a90aa08f0a40a50a61b90aa00015713f16e1871291f11f10000c60c91520c600007908006d1871621330b90680d616e1511490180ee00618a1f319108715a1f612009609b1910000d60800790180ee00619319118a0d10430470f518b20d1730dc1641712041910001511491771811271f30680000b91511490d21771811271f206d0000ee0180b90bf0c512a0b90000800791331531580b91330000ee0180d20d80dd15a0d20000800791621831880d216200008c06606806d21b08c00008b01e02006d21a01e00008a01001101321908a00008900401302006821821800008900401302006821721700008900401302006821621600008801101e06621521500009e09f21421400002206a06d21306a00002006806d21221200002005a05f21105a00002004e05221005200004006607020f07000001e066,
0xae1bd1b80f91b80000ab0ac1d10fc1e71e50ae1e70002170ac0ab0950d60f50ed00f15a1670f30dc0dd1701800e216118805e1151161d81dd0fc1da1d20ae0dd0002170ab0ac0d60ed15a0dd0f500f0f31671700e216105e1161151880950961141d80fc03902f1930321090a40a72180a308e0a10a21ac1021b71b30f81d80002171162141b907808d1091041080771090002171161152141071051060780780000ac2150a008d1be1bc0f908d0000bc1e61360ca1e60001e60bc1e60000bc0c20c31500bc0001361450c81e60002170ab0ac0950961e611405e1d70fc05e0000ab0aa0ab00005e03111c05e0001870d60950961f02160e820c1611670ed0f219201d00009509609a09b15a1670000950960180ee09a18f09b15a1712041f00000d60950960a90162160180ee09a18f09b2041710a90000ac0950960d61e62160180ee09a15a09b0a90000611a20f52160000ac2162170a70a32152170000ac0a92160a70ac0001d91e60fc1e600000101d1670911201351f01200000a90ac,
0xf100a00012018b01900a0370f203700015f1600f215f0001731841860d91730001200950950000911e613813912012000012004b0e21200000df0e20e01840e20000911e613813912016404b0db04b0002160ee04319801800620718b16d17617b15e17c05218b0002070182160ee0430f518b1890971f016f1701780e218b0000182160ee0430f518b19218918f0e816a0971f016f1700e22071771720dc2070000180ee18918f00616d16a0d916817120416a00016a0250d50e316816e20616a0002160ee0180e816d15a0d50d916a0e800016d0d20de16d00016e16d0e016d0000de0e11820de0000182160ee0430f518b18909701d1f015a15b1770e00e80000e80182160180000d601d2160ee15a0430dc0f515b01d0002170950960d60dd19219015b0dc16f15a1f009a0f208001d1161b801d0002170ac0ab0dc0e417a0e30d616f01d0950960a91141e30fc1d51d311c01d0002170ac0ab0d60dc1710e417a0951151e71141090380a40a70fc2181cf0a303208e0a10a201e1ad0a8,
0x3a1230cc14b1c61d71d91c80fa1c60002170ac0ab1141d70fa1c91c711c1d70001202170950ab18b1151160390fb1111c31c61121c600012009518b1a20600430370e20e116e0960ec07f09709b18f04a1770dc17215b03a1720001a207e06107f1a20000f106003b0600000951200e21910e116e09618818720c0e60ce02e0790701610f106003b0ce00002e0f219202e0000951200e21910e116e09620c0e60971881f118700609b18f1770dc17220815b0ce0f307f00f0ce00000619c16120012f0bf0c512a0ce0000951200e20e116e0961870180970ce00609b17701d20c20c0000180e10e20ed0ee1920f20ce1610ce0001200950e21730dc0de18218118317716e1871f10d90961860480181f009a09b0ed1920f21911610701910001200950e21730dc0de16e0961871820d91771830e609a09b15f0700791930f20480000480e619a0e60001200950e21730dc0de16e0961871820d917718318118b03700a19804309b0ec19116020e18600009512003718b17717315f02a04a061,
0x1581530c50bf1421401390e20710e60480e107002e00618f1f51f500009512016e0961881870791610700700000951201c51d21581530c51390e201820c1f817314e0dc0b80de18218317707116e1870d909607015c1611670f20710001d21581530c50bf0e21111c501820c12a12c1730ed02e0dc02b0de18316e1871610701c50001d21531581110c50bf0e20e604812a12c0e102e16e18718818d1610701c50000c50bf0b90600e612a1110002170951200ac0ab0e21910e116e1871881f10960ce18b0371a206019804320017213112f0bd0c513612a02603b19a11f20d0cf1c618101517f0d40d61ed03a1230cc14b1d71151160390fb1111c51c31d210e03210d1b32150a01b40f71a71a80ff1d20000950a30a01b41b51001b40000ac0a40a72180a308e0a10a21ac1021011b31ae01f0fe1b30001200ac0ab0bd0c51361ed1d71d91c80fa1d700012012f16011f1ed11f0000951200ac0ab18b1a20600bd0c512a02619a03b1361421980e20e116e09618720d0cf1810150d60dc1ed,
0x1f71121e21181d91c80fa1e20000950ab0b60ba0391e21bf10c1e20000dc1200ab0e417c0fc1d41d31121120002170951200ab18b19a03b1151160390fc1d11cf1121f70001200950e21c40bc1e60ca0cb13a0920960e10dc0de1771870d51721f704803700a0d904309b0ec0dc0001200950e20e10dc0de1870d51771c41e60bc0ca0cb13a09209614514201809a09b0ed19219012b1f71f70001200950e20e10dc0de1870d51771c41e60bc0ca0cb13a09209617220c0e609a09b06002e0701720000e10dc0e21720d91720001201c40bc0ca0cb1451421e60e21730e11871800d51eb1230e10000c70c80ca1550ca00012018b0791a20601980371811831771602120d90000d60d50d917e0d50000cb0cd14b0cb0001202170950ab0e21d21391531580bf0c51401461f518b0371861a21720e10601f604707913116e18718812a11f09602620e03b19a1810d60dc1ed1230cc1d714b1151160391c40fb1c40000951d21581530c50bf1401391c51f50b90601f60e60061f50000951c51d2,
0xb21980180790d80bd1220ca1240c915813f0372011380920942040000dc0520370af0c01220ca1491511532010d80000180521a202619a03b14f1520b60af0000b00af0b214f0b20000871310b00b212e12e00013112d0ca1310001730e30d50da1871820d81820000dc09512018f00617115a20415a0000dc0951201730e317917a00e0e418215d0da0520b715a00618f20400e0000dc15d0521730e317900e17a0e41820da1400ca0680c51570c40be15f0ed0b712b0b70000dc15d05202e1730e317a0e418318100e15f01919c07921215f0000180e60520000f40801ff1480000dc1200be1471371421221e81400001831530680680001830bc0bf1530680be0000bf0bd1570bf0001831e61391361370680be1370001401471480bb1470000ca0c91320f40000d50da1870da0000dc1730e317a0e418100e03700a0d919804307f05204a15d0f415d0000dc0e30e517a0e30001200dc2170ac0ab18b1a202603b0ba19a0600430ec1711980370d90e417a17c1ec1220ca12915112805a,
0xbc0ca1221250000dc1730e318217015a0520430ec0d90e418517c0180791a202619a19817400e14d0b220408706a1251280ca06a0000dc00e1730e318217015a0520430ec0d90e417c1850b20ff0180791982040d81470ca0c51292040000dc0951201730e318217015a0520430ec0d90e418517c1a202619803701820612e1d12030ff0ff0000ff14d0ff00015414d0ca14d0000180ec0790521a202619a03b0371fd0ba0b420320113b2030000180521a202619a03b0ba0b613d0ba0001461560b40b40001fc1fe1fd1561fd0001200950961591d10000dc2170951200ab18217015a0521980180430ec0791a20261730e30d90e417c18503720612e00e0b20d80bd1220c41430ca1240c913f19a03b1381280921e21ca1151160390fc1d11cf03211c1b60a01b40f81a91aa0ff0ff0000951200ac0962150a408e0a10a21ab1b60f81b60000dc2170ac1200ab0e417c1c81141ca0fa1d51d311c1ca0001200ab1d41c80fa1c80001200dc18200e1730e317015a0520430ec0d90e417c185,
0x1471e80d30000dc1200d31821701710870d00bc1e60ca1421471e80d00000d30871741730e306a0ee1a205202e13007013212f0b10d00000dc1731740e418517c13006a0ee1a200e0d00d319a0d300006a0ee1a205202e13019c0190801821701741730e31811602121740000dc06a0ee1821701711730e30ed0a81400ca0680c50c40b51301300000dc0952171200ab0ac06a0ee1a20520ed19019202e18d18217100e1730e30e417c2081611e31141181b80380fc10f1d51151091cf0a40a703211c2180a308e0a10a201e1ac1ad0a81010ae08a1ae01f1030a80001200ab1d51d311c1d50000950dc2170ac1200ab18217106a0ee1a20520ed1901730e417c20802e08018d00e1e71151131e31d40fc1e30000950dc2170ac1200ab06a0ee1730e31a205202e1821710ed1900e417c20816119208018d1141180381b80fc1d51d311c1b80000600ee0ee0001200950dc18217000e1730e315a0180521980430ec0d90e417c1850ff16e09606a2031310b212512f0bf1291220c506a0000dc,
0x14c0d509717617c0920db13c13f1871ea1510000dc12001914d0bd17114c0c41431451eb14c0000dc12016f17114714c1e814c0000801a213f1321ff1ff0000dc2170191200950ab15114d0bd13811e13f09209609716f1220940c41411230e31291480ee1f015a0e602603703b19a09c2060e41ca17a1151161d00390fc0370000dc16f1a205214815a02e1480000dc09512009716f0ee2061f015a1600e60ec04309c0000dc1200950960d509717617c0520990db0d71a20d90da0ee0e717e09c0970001200950dc15114d0bd1380c51471220d517617c0db1871210960970990521a20ee2061f611e11e0001200921211210000dc18206a0ee1a205202e18d0800d00d317001913014d1511ff0bd13f1220c50190000dc1700d31821581530bf0c51220190000d30d006a0ee1a205202e13019c01908018d1fe20113c1300000dc1200d30d01731740e418517c06a0ee1a205202e13019c0e307001908018217000e0b214d14a1572011ea1391700000dc1201821701710bc1e60ca125142,
0xee1f015a0e60af12d12d0000dc12012111e0c61220c114f0bb16f1271d41260ee1f015a0e60af12d1270000dc09512009611e0c61211220c114f0bb12614916f1391511a205201615a02e09a08020119c0d101d1260000dc2171200ab11e1270c61211220c114f0bb14e12615216f13915116916e0e417a06d1a203705215a02e18d0800161fe19c0ed0d11920b60500fa10b1d61181161d41d40000191200ab1d01d61101d60000950ab0ac0520ed1901921e01de1c003810b10b0002170950ab1181161e01e00000ac0fc0fa1c01c21c111d0fa0000dc09512012116f05215a02e11e0c61220c114f0bb12608712f0160160000dc0c616f0ee06d15a0e60af12d06d0000dc09512011e0c61211220c114f0bb12615216f1391511a205215a02e18d08003708712f01603700002e1fe19c0ed1921901fa0370000dc1210bf0c512211e0000dc0d509717c0db0d71210681370c51210000dc1391581530c50bf1220d509717c1210db13900015111e15100011e03715811e0000dc120138151,
0x950dc1200521a20ee0430ec19801812315109609720317113112f0bf12203b1ec1ef13503b0000951200dc0190960180521a202603b0ee19817b15e20d03b0001421430c41220000950191200dc15113909313f12702a0180521a21980430260ec03b0791fe09609720319c0870bf0621221290c40e31231230000dc0180520430ec07919816b08715e1fe0d51591690e31fe0000951200190180521a202619a03b0620cf16b16b0000dc09512012709315713f18f00615a0d509709817617c0920db0d70da1290be0681370250c414302a1fb1a215e20602a00009512008712b02a02a0000dc16f15a15a0000931571390ee1a205202e18d1ff1270000dc12009513912116f11e1490c61220c114f0bb12713509313e09612d1a21260520be15a02e09a0e308015b0ed20212f0930000dc09512001909617119215b19003a15b0000dc12009501912111e0c61220c114f0bb16f1711391270e316909612d1a205215a02e08019c0ed19215b19003a12700015119c12f1fe19c0000dc12016f,
0x10a0002060a00a31b40f81b11b21001b10001ce1cc0ad1cc0000fc0fb2171d01cb1132170002171161cd2170000d50dc0db0d70be18717b1761231510b31f21410b300012316f1690e316e0c014a1571ea0b30b10c61521360c10c000003b15a0ee02e18d0c01581ff0c000016f1230b30b11490c61521ea0c01360c000016f1710b10c51400b100012001d12000009512009a0950000951200980980000951200960960001200920920000ac21521500001903a0190001200952062060000191ee1ee0001201ea1ea0001201e91e90001201e81e80000ab0951dd0ab0000ab0950390390000ab09502f02f0000ab1200191d01d00000ac1ce1ce0000ac1cd1cd0000ac1cc1cc0000ac1cb1cb0001201b21b20001201b11b10000ac1ac1ac0000dc17c0dc0000dc17b17b0000dc1761760000dc1711710000dc16f16f00021711821700021711611600021711311300021710a10a0000190b30b30000dc1231510180521a20ee1980430ec03b16b15e0d51690e31601d120313112f0b003b000,
0xca0bc1420ca0000680ca0cb0cb0000680ca0ca0000681e61e60000680bc0bc00003b0be09609717115a0ee02e0801220bf15314919c0ed19219015b0190e30680e41200dc0680001220bf14915303b0be09715a02e0ee08009616f09512313513f0c113e1e915b0ed20212f1490000be09716f17112314613c13413f1e81421220c612200014303b0be09715a02e0ee08016f1710961230f41411461441e81360c40690c61321460000f414603b0be09715a02e0ee0800961421220690c613214400003b0be09715a02e0ee0801710961231ee1421440f40690f40000be09717112314314513a1ee14300003b1231510c00d509817617b0dc0db0d70be0681831220b313f1580921f31371410c410a02e18f07f19212b1fa0be00007f0f300f07f0000c00d50dc0db0d70680b313f0921370c40be17b1761231831511581f31410da17e1f415712202518703b0980d91ff0ee18f0061fb20612b1600f500f2171e01cc10a0390ab02f1930321b12150a40a708e2180a10a21ac1b01020f71b7,
0x17112514513a0920ca1ee12500009706812512500009717117100009209709700013a1e60920920000cb0bc13a13a0000cb0bc145145000]

theorem tm_814b : ∀ v, v < 24 → (Tm 0x814b).testBit v = true → v < 4 ∨ (7 ≤ v ∧ (0x814b : Nat).testBit (v - 7) = true) := by decide
theorem rm_814b : ∀ v, v < 24 → (Rm 0x814b).testBit v = true → 4 ≤ v ∧ ¬ (7 ≤ v ∧ (0x814b : Nat).testBit (v - 7) = true) := by decide
def desc_814b : descOK 0x814b d_0x814b_d3 d_0x814b_d4r d_0x814b_d4k d_0x814b_d5 d_0x814b_dg = true := by decide +kernel
def cert_814b : checkRef 12 12 4095 255 646 67 (fullMask d_0x814b_fmask d_0x814b_d3 d_0x814b_d4r d_0x814b_d4k d_0x814b_d5 d_0x814b_dg) (inputs4 d_0x814b_d3 d_0x814b_d4r d_0x814b_d4k d_0x814b_d5 d_0x814b_dg) d_0x814b_chunks = true := by
  decide +kernel

-- params: depth 12 tokBits 12 tokMask 4095 perChunkM1 255 steps 998 chainFuel 49 nfixed 1179
def d_0x144b_fmask : Nat := 0x80000000000000000000000000008000800080008080b0000000000000000000000000000000000000000000000000000000000101016000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000008880107fffffffffffffffffffffffffffffffffff
def d_0x144b_d3 : List Nat := [0x7,0xb,0xd,0x182,0x80402,0x22002,0xa0002,0x184,0x504,0x80404,0x22004,0xa0004,0x188,0x508,0x20108,0x80408,0x22008,0xa0008]
def d_0x144b_d4r : List Nat := [0x4830,0x400830,0x41030,0x401030,0x801030,0x104030,0x408030,0x900030,0x400850,0x800850,0x41050,0x401050,0x801050,0x104050,0x204050,0x208050,0x408050,0x410050,0x900050,0x9210,0x801210,0x204210,0x108210,0x208210,0x810210,0x900210,0x204810,0x210810,0x410810,0x810810,0x240810,0x840810,0x49010,0x409010,0x841010,0x248010,0x400860,0x800860,0x401060,0x204060,0x408060,0x900060,0x9220,0x801220,0x104220,0x204220,0x108220,0x208220,0x810220,0x900220,0x204820,0x210820,0x410820,0x810820,0x240820,0x840820,0x49020,0x409020,0x841020,0x248020,0x9240,0x801240,0x104240,0x204240,0x108240,0x208240,0x810240,0x900240,0x204840,0x210840,0x410840,0x810840,0x240840,0x840840,0x49040,0x409040,0x841040,0x248040]
def d_0x144b_d4k : List Nat := [0x33,0x53,0x63,0x35,0x55,0x65,0x39,0x59,0x69,0x71,0x292,0x10092,0x800092,0xa012,0x404012,0x88012,0x2222,0x1822,0x80822,0xa022,0x202022,0xc42,0x800442,0xa042,0x88042,0x140042,0x400282,0x8882,0x100882,0x18082,0x808082,0x500082,0xc00082,0x444002,0x1c0002,0x540002,0x294,0x10094,0x800094,0x400214,0x80814,0xa014,0x404014,0x600014,0x2224,0x1424,0x800424,0x1824,0xa024,0x50024,0x40444,0x28044,0x50044,0x140044,0x400284,0x8884,0x100884,0x18084,0x808084,0x110084,0x500084,0xc00084,0x1c04,0x203004,0xe004,0x406004,0x602004,0x1c0004,0x380004,0xa80004,0x318,0x10118,0x200118,0xa018,0x202018,0xc0018,0x800428,0x500028,0xa00028,0xc00028,0x8848,0x100848,0x201048,0xa048,0x28048,0x500048,0xa00048,0x808088,0x500088,0xc00088,0xa00108,0x804408,0xc0408,0x3808,0x88808,0x7008,0x406008,0x602008,0x80c008,0x54008,0x444008,0xc04008,0x70008,0xe0008,0x1c0008,0x540008,0xa80008,0x700008,0xe00008,0x200070,0x2b0,0x8000b0,0x330,0xa30,0x2230,0x40230,0x800430,0x11030,0x201030,0x202030,0x18030,0x808030,0x50030,0x280030,0xa00030,0xa50,0x2250,0x20250,0x40250,0x400250,0x8850,0x11050,0x201050,0x202050,0x804050,0x18050,0x808050,0x50050,0x300050,0xa00050,0xc00050,0x390,0x800190,0xa90,0x400290,0x8890,0x100890,0x18090,0x808090,0x110090,0xc00090,0x710,0x20310,0x800510,0x11110,0x201110,0xa00110,0xe10,0x40610,0x2a10,0x22210,0x402210,0x60210,0x440210,0x804410,0x880410,0x3810,0x101810,0xa810,0x88810,0x180810,0x203010,0x15010,0x111010,0x301010,0xe010,0x222010,0x1c010,0x80c010,0x54010,0xc04010,0x38010,0x888010,0x70010,0x150010,0x2a0010,0xa80010,0xe00010,0x360,0x800160,0xa60,0x2260,0x20260,0x40260,0x11060,0x201060,0x202060,0x804060,0x18060,0x808060,0x50060,0xa00060,0xc00060,0x8001a0,0xaa0,0x4002a0,0x1008a0,0x8080a0,0x1100a0,0xc000a0,0x20320,0x800520,0x11120,0x201120,0xa00120,0xe20,0x40620,0x2a20,0x402220,0x60220,0x440220,0x804420,0x3820,0x101820,0xa820,0x88820,0x180820,0x7020,0x203020,0x15020,0x111020,0x301020,0x222020,0x602020,0x1c020,0x80c020,0x54020,0xc04020,0x38020,0x70020,0x150020,0x2a0020,0xa80020,0xe00020,0xac0,0xc000c0,0xa00140,0xe40,0x40640,0x2a40,0x22240,0x402240,0x60240,0x440240,0x1c40,0x804440,0x3840,0x101840,0xa840,0x88840,0x180840,0x7040,0x203040,0x15040,0x111040,0x301040,0x222040,0x80c040,0x54040,0xc04040,0x38040,0x888040,0x70040,0x150040,0xe0040,0x380040,0xa80040,0x700040,0xe00040]
def d_0x144b_d5 : List Nat := [0x14e,0x156,0x166,0x40126,0x80126,0x100126,0x10426,0x90026,0x810026,0x400146,0x400906,0x108106,0x408106,0x208206,0x810206,0x900206,0x420406,0x400152,0x4912,0x40912,0x400912,0x48112,0x108112,0x408112,0x420412,0x820812,0x481012,0x902012,0x920012,0x2162,0x4922,0x40922,0x400922,0x102122,0x104122,0x48122,0x108122,0x420822,0x92022,0x842022,0x902022,0x920022,0x480142,0x40802c,0x10820c,0x21020c,0x40840c,0x41040c,0x40900c,0x42100c,0x40134,0x80134,0x2154,0x4154,0x40154,0x80154,0x400154,0x24094,0x400914,0x42114,0x82114,0x102114,0x104114,0x48114,0x108114,0x102414,0x210414,0x120414,0x420414,0x420814,0x421014,0x481014,0x902014,0x124014,0x920014,0x2164,0x400924,0x42124,0x102124,0x104124,0x48124,0x108124,0x480124,0x12424,0x210424,0x120424,0x920024,0x400944,0x82144,0x102144,0x104144,0x108144,0x480144,0x90244,0x421044,0x490044,0x920044,0x4b8,0x20498,0x48118,0x108118,0x408118,0x420418,0x820818,0x821018,0x920018,0x204a8,0x420a8,0x820a8,0x240a8,0x2040a8,0x2400a8,0x40928,0x42128,0x82128,0x84128,0x104128,0x108128,0x408128,0x480128,0x210428,0x24828,0x420828,0x24c8,0x204c8,0x2004c8,0x240c8,0x840c8,0x2040c8,0x2400c8,0x400948,0x42148,0x82148,0x102148,0x104148,0x408148,0x480148,0x408448,0x210448,0x4f0,0x24b0,0x204b0,0x2004b0,0x420b0,0x820b0,0x240b0,0x840b0,0x42130,0x82130,0x102130,0x84130,0x408130,0x480130,0x102430,0x420430,0x902030,0x24d0,0x204d0,0x2004d0,0x410d0,0x810d0,0x420d0,0x820d0,0x240d0,0x840d0,0x2040d0,0x400950,0x82150,0x102150,0x480150,0x102450,0x420450,0x920050,0x24e0,0x204e0,0x2004e0,0x810e0,0x420e0,0x820e0,0x240e0,0x840e0,0x400960,0x42160,0x82160,0x480160,0x420460]
def d_0x144b_dg : List Nat := [0x70a240d,0xd08058d,0xd080587]
def d_0x144b_chunks : List Nat := [
0x6e0d90d90000400640670d80d800003d07e0840d70d700002206f0720d60d600002203d0400d50d500003c07d0840d40d400003c0600670d30d300002907d0820d20d200002906e0730d10d10000290600650d00d000001a0600630cf0cf00005107b0860ce0ce00002707b0820cd0cd00001f05e0640cc0cc00001f0510570cb0cb00001805e0630ca0ca00000d07b07e0c90c900000d01f0220c80c80000860c70c70000730c60c60000720c50c50000640c40c40000630c30c30000560c20c200007e0c10c100006f0c00c000003d0bf0bf00007d0be0be00006e0bd0bd0000860bc0bc0000720bb0bb0000560ba0ba00007e0b90b900006f0b80b800003d0b70b700006e0b60b600001a0b50b500004d0b40b40000340b30b30000460b20b200002f0b10b10000050b00b00000010af0af00004d0ae0ae0000340ad0ad0000460ac0ac0000050ab0ab0000010aa0aa00004d0a90a90000340a80a80000460a70a70000010a60a600008a08b0a50a500008908b0a40a400008908a0a30a3,
0x10600008908d08e10510500008908c08e10410400008908c08d10310300004006406710210200003d07e08410110100002206f07210010000002203d0400ff0ff00003c07d0840fe0fe00003c0600670fd0fd00002907d0820fc02900002906e0730fb0fb0000290600650fa0fa00001a0600630f90f900005107b0860f80f800002707b0820f70f700001f05e0640f60f600001f0510570f50f500001805e0630f40f40000180510560f30f300000d07b07e0f200d00000d01f0220f10f10000400640670f00f000003d07e0840ef0ef00002206f0720ee0ee00002203d0400ed0ed00003c07d0840ec0ec00003c0600670eb0eb00002907d0820ea0ea00002906e0730e90e90000290600650e80e800001a0600630e70e700005107b0860e60e600002707b0820e50e500001f05e0640e40e400001f0510570e30e300001805e0630e20e20000180510560e10e100000d07b07e0e00e000000d01f0220df0df0000860de0de0000720dd0dd0000630dc0dc00006f0db0db00007d0da0da000,
0x13c00000704f05313b13b00000701d02113a13a00000206a06c13913900005a13813800004113713700003613613600003b13513500004113413400002313313300000f13213200007c13113100000e13013000001212f12f00007812e12e00007112d12d00002312c12c00004712b12b00006c12a12a00007912912900002512812800000212712700005a07507712612600004e05a05b12512500003f07107512412400006a07908812312300004f06a07712212200001d07908112112100001d02502d12012000000704f05311f11f00000701d02111e11e00000206a06c11d11d00005a11c11c00004b11b11b00002311a11a00007c11911900000a11811800006211711700002311611600004711511500000f11411400001211311300004b11211200007111111100002311011000007910f10f00002510e10e00000210d10d00008c08d08e10c08e00008b08d08e10b10b00008b08c08e10a10a00008b08c08d10910900008a08d08e10810800008a08c08e10710700008a08c08d106,
0x7716c16c00004e05a05b16b16b00004204d04e16a16a00003704104216916900007108008816816800003f07107516716700002c03f04116616600002408008116516500006207007816416400001c07007116316300001501b01c16216200002104704b16116100000f01401516016000003b04604e15f15f00001907c08015e15e00005d07a08715d15d00006a07908815c15c00004f06a07715b15b00001d07908115a15a00008715915900007715815800003615715700002315615600006115515500005315415400002115315300008815215200008715115100007715015000007c14f14f00004e14e14e00006214d14d00002314c14c00005d14b14b00002614a14a00000314914900006808508714814800005b06806914714700004e05a05b14614600006207007814514500001c07007114414400001c02302414314300001506106214214200000a00e00f14114100006a07908814014000004f06a07713f13f00002504f05813e13e00001d07908113d13d00001d02502d13c,
0x141a21a200000603a03b1a11a100000600900a1a01a000005d07a08719f19f00000c05d06119e19e00000c02602a19d19d00000507a07c19c19c00000302f03019b19b00000300500619a19a00006a07908819919900002504f05819819800001d07908119719700001d02502d19619600000704f05319519500000701d02119419400000206a06c19319300000200700919219200000107907a19119100000100200319019000008818f18f00008718e18e00006918d18d00004118c18c00008118b18b00002d18a18a00008018918900006218818800006118718700002a18618600002118518500006c18418400003a18318300003018218200001218118100000918018000008717f17f00006817e17e00004117d17d00008117c17c00002d17b17b00006217a17a00006117917900002a17817800007c17717700003a17617600001217517500000917417400000317317300007917217200000217117100007808708816f16f00006907707816e16e00006808508716d16d00005a075,
0x1d00000704f0531d11d100000206a06c1d01d00000020070091cf1cf00000107907a1ce0010000881cd1cd0000871cc1cc0000411cb1cb0000811ca1ca00002d1c91c90000801c81c80000621c71c70000611c61c600002a1c51c500003a1c41c40000301c31c30000121c21c20000091c11c100007a1c01c00000031bf1bf0000780870881be1be0000680850871bd1bd00004d0660681bc1bc00004105805a1bb1bb0000370410421ba1ba00004b0810851b91b900002d0360371b81b80000710800881b71b700002c03f0411b61b60000240800811b51b500002402c02d1b41b40000340620661b31b300001c0230241b21b20000540610691b11b100002a0540581b01b000001b02a02c1af1af0000150610621ae1ae00004705305b1ad1ad00002104704b1ac1ac0000140210231ab1ab00000f0530541aa1aa00000f0140151a91a900004607c0851a804600001907c0801a71a700003a06c0751a61a600003003a0421a51a500001206c0701a41a40000120300341a31a3000009012,
0x90120141fc1fc00000603a03b1fb1fb00000600900a1fa1fa00005d07a0871f91f900006a0790881f81f80000020070091f71f70000780870881f61f60000680850871f51f500004d0660681f41f400004105805a1f31f30000370410421f21f200002d0360371f11f10000710800881f01f000002c03f0411ef1ef0000240800811ee1ee00002402c02d1ed1ed0000620700781ec1ec0000340620661eb1eb0000540610691ea1ea00002a0540581e91e900001b02a02c1e81e80000150610621e71e700001501b01c1e61e600004705305b1e51e500002104704b1e41e40000140210231e31e300000f0530541e21e200000f0140151e11e100001907c0801e01e000003a06c0751df1df00003003a0421de1de00001206c0701dd1dd0000090120141dc1dc00000603a03b1db1db00000600900a1da1da00005d07a0871d91d900000c05d0611d81d800000c02602a1d702600000507a07c1d600500000302f0301d502f00006a0790881d41d400002504f0581d304f00001d0790811d2,
0x7b0822282280000a301f05e0642270640000a301e06b0722262260000a301e0500572252250000a300806b06e2242240000a306b2232230000a30822222220000a304c2212210000a30282202200000a305021f21f0000a304421e21e0000a303921d21d0000a321c21c0000a321b21b0000a30a40a521a0a400007808708821908700006907707821807700006808508721708500005b06806921621600004204d04e21504e00004105805a21421400003704104221321300004b08108521204b00002d03603721103600007108008821008000002c03f04120f03f00002408008120e20e00003406206620d06600005406106920c05400002a05405820b02a00001b02a02c20a20a00001506106220901500001501b01c20801c00004705305b20704700002104704b20620600001402102320520500000f05305420400f00000f01401520320300001907c08020201900000a00e00f20100e00003a06c07520020000003003a0421ff1ff00001206c0701fe1fe0000120300341fd1fd000,
0x806b06e25425400001602e03525325300006b25225200004425125100003925025000001724f24f00001124e24e00004424d24d00003924c24c0000a503306f07424b0a50000a502206f07224a24a0000a502806d0732492490000a502006d0722482480000a502705e06524705e0000a501f05105724601f0000a507224524500004406b07624424400005908308624324300005507f08624224200003e07f08424124100002b04904c24024000003206e07423f23f00001e05005723e23e00001e03904023d23d00001705005623c23c00001105005523b23b00000806b06e23a23a00000803903c23923900000801701a23823800001123723700005908308623623600005507f08623523500004806f07623423400003207d08323323300003106d07423223200001e06b07223123100001e05005723023000001e03904022f22f00000806b06e22e22e00000803903c22d22d00000801701a22c22c00006b22b22b0000a303106d07422a22a0000a305107b0862292290000a3027,
0x28028000001e06b07227f27f00001e05005727e27e00001e03904027d27d00000402e03127c27c00000427b27b00005908308627a27a00004c07307627927900003306f07427806f00002704504c27704500004406b07627627600001e05005727527500001705005627427400001105005527327300001104404927227200000806b06e27127100005908308627027000003105205926f26f00002805f06526e26e00001302802b26d26d00004406b07626c26c00001e05005726b26b00001e03904026a26a00001705005626926900001105005526826800001103903e26726700000806b06e26626600001126526500005908308626426400003505605926326300005507f08626226200004806f07626126100003306f07426026000003206e07425f25f00003106d07425e25e00003105205925d25d00002805f06525c25c00001305205525b25b00001e05005725a25a00001e03904025925900001705005625825800001105005525725700001104404925625600001103903e255255,
0x2ab2ab0000100430492aa2aa00001003803e2a92a900000405c05f2a82a800000402e0312a72a70000040100132a62a60000042a52a500002805f0652a406500002006d0722a32a300004406b0762a22a200001e06b0722a12a10000170500562a005600001105005529f29f00001104404929e29e00001103903e29d29d00000806b06e29c29c00003805c06729b06700001605c06329a29a00001604304a29929900001602e03529829800000405c05f29729700000402e03129629600000401001329529500003206e07429403200001a03203529301a00002805f06529229200004406b07629129100001e06b07229029000001e05005728f05700001705005628e28e00001704404a28d28d00001104404928c28c00001103903e28b28b00000803903c28a03c00003805c06728928900001605c06328828800001602e03528728700001004304928628600001003803e28528500000402e03128428400005908308628328300003307e08328207e00003207d08328107d00003106d074,
0x130492d52d500008f00401002e0432d408f00003106d0742d306d00004406b0762d20760000110440492d12d100001103903e2d003e00000806b06e2cf06e00001604304a2ce01600001602e0352cd0350000100430492cc2cc00001003803e2cb2cb00000b0430482ca2ca00000405c05f2c905f00000402e0312c82c80000040100132c72c70000590830862c608600003106d0742c52c50000130520552c405500004406b0762c32c30000110500552c22c20000110440492c12c100000806b06e2c02c000001605c0632bf2bf00001604304a2be2be00001602e0352bd2bd0000100430492bc2bc00001003803e2bb2bb00000b0430482ba2ba00000b03803d2b92b900000405c05f2b82b800000402e0312b72b70000040100132b62b600005507f0862b52b500003106d0742b42b40000130520552b32b300004406b0762b22b200001e06b0722b101e00001704404a2b00170000110500552af2af0000110440492ae2ae00001103903e2ad2ad00001604304a2ac2ac00001602e035,
0xa21dd0000f40f620e0f60001fc20620e10010220a1ff0c419f1be0c50c61971b80962c509c0971a017709e1dc1c12c72060000c40ca0cf1971a02b80c40000c320609019f1bd1d91f517f2b22060001d417217200009b1c00051d905f0050000951f80112bf19f1bd0962be09b04b09c1020c509704e2bd1b31b82b60d11a004e0001a71b52b82b60d61ae0110001f81b50d61af0d11aa1800cb1f800001319f09609b09c0971801cd1772c709e1dc1f80001da1e00980b517717700008e1c109e0b51e01cd0000ca0cf1800130001991b71be0ca0cf2bf1802060001f80800870f40f91fe2001fa1022061cd0901d91f51e617201609b1ca09c0ee1c10e909e1b901318f1991b71be2bf18f00018b1971b51b92be1b90000bb0d608e17717f1782b80cc0d019201300009501d1721971990bb1720001e01ee0ee1e61e81ea0e90e31cf1c12c71e60000dc1e01ee0e40ee1e61e80e81cf1c12c70900000dc0e20e71c10dc0001cd1f01f60dc1cd0000900100110130492d62d6000090010011,
0xe21911951f019500019119c19f0cc1e01910002c30cc1f01f00000e20e41ee0e20001da1f01f00002a81971991f00d61f000018e1bd1be2c32c30002a81a71a00cf2a80000992a81742a80000e70e80eb1ef0e700019d1e01da0e71e00001cc1f51f60760760002a819d1b517c0cf0f01741df0e90e71ef19d0000d81a61760d60eb19d1740d119d0000961971990d61f018e1bd2c31950000cc1920cf0d01af1f000009c09d0ca0000ca0cc1b50cc00009609c09809d0130000f60190190000131fa0190f901900000501301300001104e19520e10001c20a0fa01319f1bd1f00130000171f01f61b71f00000171b71c81ee0dd0170000e20e71dc1c11da2c71b70001d91f51e617f0170170000f91fc01319f1bd0dc0901d91f51e617f0171950001f01f60dc0dc0001891b51b70f90d61fc1af04e0d11951920cb04e0001dd1b51b70d60c51af20e0d10f91aa1fc0cb0111920110001dd0f92061f01f60dc1dd00020e1000c401c20a19f1be0fa0c52061971f01f60960e20e71dd1da0a0,
0x1e52cc2c21001ca0f00bb1df0760000150541872c22c20002cc2ca0152cc0001760f01e41ee0ca0162cc20e01c1000ca00008e1ca0bd10000f1c10f50ca0002a62a71ae1de02f0f00991e41ee1f10ba1e20b80d00ca1660bd2a51c10d000018318803e1b71ca1c30fb10020a02a16615527b2962a205615015b16c28916600005629f1630560000af0b00b129629600010a10b07d28c0af0b027b27b0000b307d07e16007d00028b28c16a16b28328c00014b16e10a10b15507e0b30b428c1550002a216416e29f16e0000af0b00b114b27c14b0002a129c2a21612a200015216615915d16d2a216600028d15e1652a310a10b2802920b10b316628b1660002990af15a2a110a10b28d0b20b428028d00028810b2982990b429900015215c16816f2881520000d01882d11ca0f51000540d00000bd0c020300f00e2c70f51ca0d00000d31a21a01921742a60d30000c90ce1aa0d30000cf0d00d31b60cf0001d907607600018f17209a1951950000191f90851951950001951d90761950000e7,
0x2900571581580000af0b00b114b08f27c2870aa14914a14e16314c1620321541310a513913f01f13c05e1452681061082642720ae28700024a13c13a2492660ac1301080a52720ad0a500024524824a13024a00013d14024524813113100028528614e14e00029d0af0b014b29729700028e06716d29a15a29010914f2800650b316929d29d00015116d29116d00029a29715e29a00015c16f06706700014d15f15b28307d16310928e28e00029d29e16a14e28328300029529d29e15f16a14e28015f00007d10914c29029500029507d10914d14c06729014d00029d29e29515f29500029a0671670670001a21a019209509a0760f60fa18000e0fd0000f90fa0fd03f0fa0001fc1fa2b600e0001aa0d71a11a61bb0d60d11941ab09509a0760f61b100e0801fe0f92b61fa0800000c00c620a0f920300e2b600e0001f90870760760001801830fd1b10001aa1b10cf1aa0000c90cd0ce1b00c90000850760e70e21dc1da0d30cf0d20d41b61bb1ba0ce1a11a60ca0d01901960d61ae2b31e2,
0x25f2601411410000152051000e60000e00e50e61e90e00001f71fc1fa1950d41a51a11a602609504f0260000260d20ec1c11dc1da2c70260001df1db1de1762b40d20001e91780bc0050000e00e509c0260260000050e50e604f04f0000f60fa1f71fc1fa1950d20d41a605f0950050e50e604f05f0001d01cf1710b60050001a21a01921802b61950001a51a11a61bb05f0e00ef1df1db1de1762b405f00005f0e50e61e905f00005f1e71ea0bc1760ec1c11da2c705f0000e71c11da05f05f0001950c90fd0fd0000800fd0cf0d20d41b61ba1a11a601e09a0760f60fa1fc1fa0050fd00009500101d1d41901960ee01e0d61791710e201e00000504b1ca00500003c1960d61ae05500f04710220e0dc0901d91f51e609c0161c11ca0b60ee1791ca00010010220010200018310220e04b0dc0901d91f51e609c0161cd04b00000e2b71ae1ff0d610220e04b0360dc0c22be09000f1d91f51e60c009c0161c11c31ca09e0b60ee1db09817a1ea29710b28715815715301a03203c16703c000,
0x2a60001a21a01922a60cb0000e700d1d91a21a01920952a709a2a609b1e70ee1822a50000ec1f21f31ef1db2a72a61e70ee0b61aa0b91820f502a2160f60870541002ba18b0b600009d1822b62a51c21820000ba0bc1b50b60000c90cc19f1bd1be0b62b20e00c81940950960971940000cb0c81aa0c80001f51d92b22b20001ab1a91a20c81a20001c609f1dc0000e00fd1d902a09b09c09c0001dc1e11e30df0df0000e90e71e71ec0ee1ed0f70f70000f70ec0fd1f502a2b218009c18409f0d90fb1001c90f70001f30e10f71820f502a0f618e18d0bc0f70001801820fa09f2c81c40fe0ff0871c90fb1820000fd1f52b202a1801840290fe0d91cb0f70000f502a02a0000cf0b61be1a60d400d0000f700d02a02a0001bc1ac0d80f30001a21a01922b62b60001831950d40cf17f1950000f80f30f520e0f50000ea0e70e91f60e90001ea1e20e71ea0000472160fa2160000910a60a600008f09109100008f0aa0aa00008f09408f00026b26f0ab0ab00014114426325313f25300025e,
0x2ae10002f0351bf0a412910727a13f13b2712ae0000aa27a0ad0b027327a0000aa25625425a2581430a400008f0aa13f13b2542540001fa1c11c10000aa0a62d52d62560b31070b02960a410411a22f2302311260b000010a10b15627e0af0b02840b000027e27d27f16c27e0000aa2562572551462560001c11fc2c71c10000ed0f01ea1d81f609b0bb09d1961b409704619f0d41bb0ba0dd0e31fc1e61d80000290bd18a0e30001000dd1c11c60fa0dd0002b20990461a10d40460001be1a60d41d10000e201d09a09c01d0000e10e90df1a40e201d09a09c0e100001d1d10e301d0001de1db1cf09a1a42131fa1fc2c71a40000290fe2131fb2c82130001c11c40fe1a40001fe2002c70fe1c10970001aa1ae2af2af0000c90cc0c819f1970960970cc0001f21f31ef0e11df1db1a40e10001a40c90cc0c819f1721970960971a40002a51cf0df0cb0cf1a41a40001a41930d11961980d60ba1af1a40002a61a31a41ae2ab0d61b21a40002a61a119a0d40962af1be1a71aa0d12ab0d61b8,
0x1980d61ae1871af1000a412910727a2711a30000aa09b2ad2af1a31810d60e31002751c61c51071080f025424c1e426813724d0ad0ac26e1451422601a30000fd02a0e10e10000e11eb0e10001a70e90e71f51f61d919400d1a21a019209509a09b09c0f700e0fe1fb1ff1eb1eb0000861a519b2a90981e71eb2130ee1eb0002b71832a90d81e71ac0ee0b71ee1aa2ac0861b508600018000e00e00008f0aa0290fe2001ff21403f0d90861c21c927510710827413f13b2660860000aa08f2740ad0ae26226c14027400008f0aa26425d1400ac26c2740000aa27127527427314327500008f0aa13f13b27127100009d09e0290fe09f2132001c91002130002aa1be1a60d72a919e1eb0980132a709e1bc2130f71c22b60f70002b209819e0b80d61e71ac2aa2aa0000cb1e71eb0b82b419e1bc2b22b20000df01d1cf1da09a0cc0cb0cf1d10d11a71a70001d81e41ee1c10fa0290fe2001fb1ff21403f0bd1830d419f1bd1a71982ae1a70000960992ac1a71a700008f0aa1970d61ae1af187,
0x1332720001f908f0aa10626900d1441402722700ae00d0000aa27626612b00d00008f0aa1f913f13b25226610625200002609d2130fa09f0870db0fb1001c91930001d000e2130fa0850872c30e10000f502a2160f60872c31d00000e10e00c81d009a1f91f90001931f91f900000d1a21a01f90e90e70ec1f21f31df1db2a70cb1a519b0f31e70960ee09b1820b60f502a0d80d52160f61aa0870bc2c31f90000df1da0cb1f90000cf1d10d100d0df1da1f919f19e0d40b91bb1ea0bc00d0000961f90990d41a11f90000ec00d1df00d0001931901920d10cf1961980d61ae1af2b50e90ec0b51ef1930000df1da1f90d42b51a51a11ea0d20ef2b50001940f502a2160f61f90872c31f90001941c10fa1f90850872c31940000951d01cf19200d1d00000c90c80cc1970950c80001a31df1a40e719400d1a21a019209509a00e0fe0da1c41940000df1a41a400008f0ec0ef0df1cf1da1ea09a0cc1c10cb0fa0290fe0cf2001fb1ff21403f1d10bd0de0d11830d419f1bd1a309602f1bf197,
0x12700009112312300009112212200009112112100009112012000009111f11f00009111e11e00009111d11d00009110f10f00009110e10e00009110d10d0001f908e08e0001f91061060001f91031030001e70ee0640640001f906417309b2131391ac0d80d519e0640000db00e2130fa06e08721300009609b0640640000640d81ac1390db00e2130fa06e0870640000f50db0db00009d1fe1fd06d06d00002a0f60870540db0db0001f908e1390f502a2160f62bc1c713900009d1c22b61390001f90aa0e10d71aa1930f502a2160f60870540db1001701c720e1c92c11bc1ac17e13906410610824e13312f25925a1341460450640000aa08f0912a727426900d12b14412d12a14012e2d62bd2292700a813622511f23f1161171130640640000aa08f0911f90a60c61af2bd2721082a727426912b1441401392d62700a813622922511f23f10310522b1390000aa0a622521f11622500009112311d1222292290000aa26626c12b12b00008f0aa13f13b2662a70000aa25200d24e25a274,
0x1f91951f90000a609108f0aa0930910000a609108f0aa0920920000aa2762760000aa26b26b0000aa26a26a0000aa2692690000aa2682680000aa2672670000aa2652650000aa25a25a0000aa2592590000aa2582580000aa2572570000aa2512510000aa2502500000aa24f24f0000aa24e24e0000a62442440000a623e23e0000a623d23d0000a623c23c0000a623b23b0000a623a23a0000a62392390000a62382380000a62372370000a62312310000a62302300000a622e22e0000a622d22d0000a622c22c0000a60aa2262260000a60aa2242240000a60aa2232230000a60aa21f21f0000a60aa21e21e0000a60aa21d21d0000a60aa21c21c0000aa0a621b21b0001f917f17f0001f917e17e0001f917d17d0001f917c17c0001f917b17b0001f91791790001f91781780001f91761760001f91751750001f91741740001f91731730001f917117100008f14014000008f13f13f00008f13e13e00008f13d13d00008f13b13b00008f13a13a00008f12912900008f12812800008f127,
0xf502a21600f0f60870f10e61852bc1ac00008e25d00e0f502a2160f60872bc0e625d0000fa1c61cb0fe2bb0ff20e0850870660fb1c926b10610827125619b25d0ad0ae26227614025d00026425d1400ac27625d0002562502510ad1340ac25c14514206f2560002a726b26b00026826926b14326b0001c41cb0f50fb0771cb0000fe0ff08520e1b920e0000d718b0fa0da08e1c62ba2b91c418b00000e0f502a2ba00f18b0f118b0000fa0da06e0870da0000a61790d71d009d00e0fa0bf06d2c70bf00008e1c41dc0bf0bf0000d80d51790d50000ee1ad0ee00017309617300009b21308e0a10f502a2160f608705410020e1c90fb2052b62bc1ad1ac0f30d81950e117e24e2a726827426912b1441ad00010610824e0ad24f25a26413d24e00013f13b13e2522760ac14625913d14324f09f11812311d09222812023010311123c24f00022322410511823b22a0a811800012211f22409f00009d00e09f2b60a10a10000f502a2160f62ba0542ba00019f19e0d70a60000d80d519e195000,
0x1de1ea0ef1de00009e0df1c109e0000fe2c02002c000019217309b1ac1ac0000fd17202a09a0e20c81a417200023a1031a41a21a019200e1741730fa0290fe0e90e709b1ff2001fb1f606e08e1052b62b71c201519b1000981c90a11ea1e826b10610821b1a40000cf1d10d117f19f0e70df1da1a41c10f00fe17c2000d60bd1aa1af18323011e22e22c22d1241a400023a0cf1d10d117f19f1bd0e70df1da1a41c10f00290fe1e41ee17c03f1ff2001fb0d60bd1aa1ae1af18608e1830a41002c72c801610610702f1f109b21c10423012011a11b24023a0002302311222300001a21a019200e0fa0290fe1ff2001fb23a23a0000e209c0e20001741730e90e709b1f606e08e1cb2b62b71c201519b1000981c90a11ea1e823a11e11f23e23a00023923a23812423a00011e11222413b11200013b26810613226113b00012112322622600014114013f26426400024323610324300014013f2622620001a21741a00e90e70ec1f21ef1f31761df1db0640ee0d51ac0bf18b1aa17825d0da00e,
0x13f23b0000ab26a13f13e14627927900009624123623b0a823b00009611f11c2332410a82410000960a70a923224310310412523723d11021d1062640ad0ae26211226200009621c21d10713513826425b0ad21d0000fb0bd08e18c18a03e1000151000000960c902a0260be0fe18326e0000960c91901960d61ae0051790f01e425810612712823010310e10d25702f09126d26e2200ad0a726f22114726f0000ac0912210a70910002570ac09121e0a725700026d26e25714514714825700023011e12123000010310e25721f14809f22213a22614800009623011e23322e0a812223511e00010310e21e2200a725700025425a2572581432580000c90951711710000960c90c90001720e00c81db09609600009609517109600009a1ac0cf1d10d119f09d0961971980d61ae1af12925425a25725814309600012912712811d10f10e10d22812900023012012111e22822e11d11d00009b1d009d09d0001da1db0ec1db00009d09e0fa1de0850872c309d0000290fe2c02141ff08e2c80de,
0x1d10c91921920001d10c91a01a00001d11a21a20000cf1d11d10000c91d12001d10000ed02a0fd0960c90d10d40be1a51a11bb1fa0c700f1011ff2002c520000002a0960e00c908e0df0e90e71f61d90d91f71fc1fa1801f90cf1d10d10d401e1a517d1bb1b60e209b2cb1751e70ed17b0d619e25823010610710310421c0ed0000fd02a0fe0d92000d90000e009602a0c90fd0df01d1cf1da0d309a0d41c11830fe0df0000fd02a02a0000e00fd0fd0000e00ef0e00000c90961db17109a1ac0cf1d10d10d41a51a10d21bb1b60ec0ef0df1ea26f17309b09919e0d626e05f0850871000260e60f500f0f10c008e18a2c72d12cb1e40f01f417e0ad0ef0000962321231222430a82d62420ad10325323510610712c2790ad00009623b1212671062640ad2d60a81192440a723210323e23d1252320001191042321190001142672682651382670000ad25310727913d13a27013f09f22322423e10411511423411400009626224410423423b1142330a82d60ad25310610727913d13a270224,
0x151aa0960ed0fd0c10150000c71aa1aa0001d10fa0150150002140ed0960fd0c70c700002a0950c90ed1d12b61d10000fe0292142140000fe02a1fb02a0001a20fd0fe0fe0001a20fd0290290001a20fa0fa0000951d11921a01a20c902a00e1a200009509a095000192095095000]

theorem tm_144b : ∀ v, v < 24 → (Tm 0x144b).testBit v = true → v < 4 ∨ (7 ≤ v ∧ (0x144b : Nat).testBit (v - 7) = true) := by decide
theorem rm_144b : ∀ v, v < 24 → (Rm 0x144b).testBit v = true → 4 ≤ v ∧ ¬ (7 ≤ v ∧ (0x144b : Nat).testBit (v - 7) = true) := by decide
def desc_144b : descOK 0x144b d_0x144b_d3 d_0x144b_d4r d_0x144b_d4k d_0x144b_d5 d_0x144b_dg = true := by decide +kernel
def cert_144b : checkRef 12 12 4095 255 998 49 (fullMask d_0x144b_fmask d_0x144b_d3 d_0x144b_d4r d_0x144b_d4k d_0x144b_d5 d_0x144b_dg) (inputs4 d_0x144b_d3 d_0x144b_d4r d_0x144b_d4k d_0x144b_d5 d_0x144b_dg) d_0x144b_chunks = true := by
  decide +kernel

-- params: depth 12 tokBits 12 tokMask 4095 perChunkM1 255 steps 896 chainFuel 49 nfixed 1179
def d_0x844b_fmask : Nat := 0x8000000080028080b0000000000000000000000000000000000000000000000000000000000501016000000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000000000000000000000000000000000000000a0127ffffffbffffffffffffffffffffffffffff
def d_0x844b_d3 : List Nat := [0x7,0xb,0xd,0x182,0x400082,0x22002,0x400084,0x504,0x402004,0x400088,0x508,0x22008,0x402008]
def d_0x844b_d4r : List Nat := [0x4830,0x40830,0x41030,0x84030,0x104030,0x204030,0x48030,0x108030,0x208030,0x90030,0x210030,0x240030,0x900030,0x4850,0x800850,0x84050,0x204050,0x208050,0x90050,0x240050,0x900050,0x9210,0x81210,0x801210,0x84210,0x204210,0x208210,0x90210,0x810210,0x900210,0x204810,0x210810,0x810810,0x240810,0x840810,0x49010,0x841010,0x248010,0x4860,0x800860,0x81060,0x801060,0x84060,0x104060,0x204060,0x90060,0x900060,0x9220,0x81220,0x801220,0x84220,0x204220,0x208220,0x90220,0x900220,0x204820,0x210820,0x810820,0x240820,0x840820,0x49020,0x841020,0x248020,0x9240,0x81240,0x801240,0x84240,0x104240,0x204240,0x108240,0x208240,0x900240,0x204840,0x210840,0x810840,0x240840,0x840840,0x49040,0x841040,0x248040]
def d_0x844b_d4k : List Nat := [0x33,0x53,0x63,0x39,0x59,0x69,0x71,0x10092,0x800092,0x800412,0x1812,0x20222,0x1422,0xa022,0x202022,0x50022,0xa00022,0xa042,0xa00042,0x8882,0x100882,0x18082,0x808082,0x110082,0x60202,0x1c02,0x80c02,0x5402,0x44402,0xc0402,0x880402,0x3802,0x88802,0x7002,0xa8002,0xe0002,0x2a0002,0x1c0002,0xa044,0xa804,0x10058,0x202018,0x50018,0x628,0x20228,0x1428,0x800428,0xa028,0x5048,0xa048,0xa00048,0x30108,0x40608,0x80c08,0x5408,0x44408,0x804408,0xc0408,0x880408,0xa808,0xe008,0x444008,0xa8008,0xe0008,0x2a0008,0x540008,0x380008,0x800070,0x2b0,0x8000b0,0x330,0x800130,0xa30,0x2230,0x20230,0x40230,0x800430,0x11030,0x201030,0x804030,0x808030,0xa00030,0xa50,0x2250,0x20250,0x40250,0x1850,0x5050,0x201050,0x202050,0x804050,0x18050,0x808050,0x50050,0x880050,0xa00050,0x390,0x10190,0x800190,0xa90,0x400290,0x18090,0x808090,0xc00090,0x710,0x20310,0x800510,0x11110,0x201110,0xa00110,0xe10,0x40610,0x2a10,0x22210,0x402210,0x60210,0x440210,0x804410,0x880410,0x101810,0x88810,0x180810,0x203010,0x15010,0x111010,0x301010,0x222010,0x80c010,0x54010,0xc04010,0x38010,0x888010,0x150010,0x1c0010,0x540010,0xa80010,0x700010,0xe00010,0x360,0x800160,0x660,0xa60,0x2260,0x20260,0x40260,0x800460,0x1860,0x8860,0x5060,0x201060,0x202060,0x804060,0x18060,0x808060,0x50060,0x880060,0xa00060,0xc00060,0x3a0,0x8001a0,0xaa0,0x8080a0,0xc000a0,0x20320,0x800520,0x11120,0x201120,0xa00120,0xe20,0x40620,0x2a20,0x22220,0x402220,0x60220,0x440220,0x804420,0x880420,0x101820,0x88820,0x203020,0x15020,0x301020,0x222020,0x80c020,0x54020,0xc04020,0x38020,0x888020,0x150020,0xe0020,0x2a0020,0x1c0020,0xa80020,0xe00020,0xac0,0xc000c0,0xa00140,0xe40,0x40640,0x2a40,0x22240,0x402240,0x60240,0x440240,0x804440,0x880440,0x101840,0xa840,0x88840,0x7040,0x203040,0x15040,0x301040,0x2a040,0x222040,0x80c040,0x54040,0x444040,0xc04040,0x38040,0x888040,0x70040,0x150040,0xe0040,0x1c0040,0xa80040,0xe00040]
def d_0x844b_d5 : List Nat := [0x400146,0x400906,0x408106,0x80201a,0x4014a,0x40014a,0x490a,0x40090a,0x4210a,0x8210a,0x40810a,0x48010a,0x20420a,0x20820a,0x84080a,0x42100a,0x81200a,0x84200a,0x40132,0x40152,0x80152,0x400912,0x42112,0x82112,0x108112,0x408112,0x480112,0x102412,0x408412,0x120412,0x420412,0x420812,0x409012,0x421012,0x902012,0x4162,0x40162,0x400922,0x42122,0x82122,0x102122,0x108122,0x408122,0x480122,0x210422,0x120422,0x420422,0x420822,0x820822,0x421022,0x920022,0x400942,0x42142,0x82142,0x102142,0x84142,0x104142,0x108142,0x408142,0x480142,0x12442,0x210442,0x120442,0x420442,0x421042,0x812042,0x920042,0x2498,0x21098,0x24098,0x400918,0x42118,0x82118,0x408118,0x12418,0x102418,0x820818,0x421018,0x821018,0x24a8,0x204a8,0x420a8,0x820a8,0x240a8,0x840a8,0x2400a8,0x40928,0x84128,0x480128,0x842028,0x24c8,0x410c8,0x420c8,0x820c8,0x840c8,0x2040c8,0x40948,0x82148,0x84148,0x104148,0x480148,0x400170,0x24b0,0x204b0,0x2004b0,0x410b0,0x810b0,0x420b0,0x820b0,0x240b0,0x840b0,0x4930,0x400930,0x42130,0x408130,0x480130,0x12430,0x102430,0x408430,0x420430,0x420830,0x920030,0x24d0,0x204d0,0x2004d0,0x820d0,0x840d0,0x2040d0,0x400950,0x42150,0x82150,0x102150,0x408150,0x480150,0x120450,0x420450,0x420850,0x421050,0x902050,0x24e0,0x204e0,0x2004e0,0x420e0,0x820e0,0x240e0,0x2040e0,0x4960,0x40960,0x400960,0x408160,0x480160,0x420460]
def d_0x844b_dg : List Nat := [0x142250c,0x3422186,0x3420586,0x3402586,0x702240f,0xa42208d,0xa42208b,0xa422087,0xd00058f,0x1602050f]
def d_0x844b_chunks : List Nat := [
0x7d0d90d90000480d80d800007c0d70d700001a0d60d60000400640670d50d500003d07d0830d40d400002203d0400d30d300003c07c0830d20d200003c0600670d10d100002907c0810d00d00000290600650cf0cf00001a0600630ce0ce00005107a0850cd0cd00002707a0810cc0cc00002704504c0cb0cb00001f05e0640ca0ca00001805e0630c90c900001804504a0c80c800000d07a07d0c70c700000d0450480c60c600000d01f0220c50c50000850c40c40000670c30c300004c0c20c20000640c10c10000630c00c000004a0bf0bf00007c0be0be00001a0bd0bd0000850bc0bc0000670bb0bb0000650ba0ba00004c0b90b90000640b80b80000570b70b70000400b60b60000630b50b50000560b40b400004a0b30b300003d0b20b200003c0b10b100001a0b00b00000700af0af0000340ae0ae0000050ad0ad00006a0ac0ac0000700ab0ab0000050aa0aa00006a0a90a90000340a80a800006a0a70a70000010a60a600008908a0a508900008808a0a40a40000880890a30a3,
0x8d00008a08c08d10510500008a08b08d10410400008a08b08c10310300008808c08d10210200008808b08d10110100008808b08c1001000000400640670ff0ff00003d07d0830fe0fe00002203d0400fd0fd00003c07c0830fc0fc00003c0600670fb0fb00002907c0810fa0290000290600650f90f900001a0600630f80f800005107a0850f70f700001f05e0640f60f600001f0510570f50f500001805e0630f40f40000180510560f30f300001804504a0f20f200000d07a07d0f100d00000d0450480f00f000000d01f0220ef0ef0000400640670ee0ee00003d07d0830ed0ed00002203d0400ec0ec00003c07c0830eb0eb00003c0600670ea0ea00002907c0810e90e90000290600650e80e800001a0600630e70e700005107a0850e60e600002704504c0e504c00001f05e0640e40e400001805e0630e30e300001804504a0e20e200000d07a07d0e10e100000d0450480e00e000000d01f0220df0df0000850de0de00004c0dd0dd0000630dc0dc0000560db0db00004a0da0da000,
0x4e13913900001907b07f13813800001903b03f13713700000e01901b13613600000a04604713513500000603a03b13413400002602f03713313300008613213200002313113100001b13013000002312f12f00007b12e12e00000e12d12d00003012c12c00000612b12b00004112a12a00006212912900001402102312712700002312612600004e05a05b12512500004d06606812412400004204d04e12312300003604b04d12212200001501b01c12112100002104704b12012000000f01401511f11f00004607b08411e11e00003b04604e11d11d00001903b03f11c11c00000e01901b11b11b00000a04604711a11a00000a00e00f11911900003003a04211811800002504f05811711700001d07808011611600001d02502d11511500000704f05311411400000701d02111311300008611211200002311111100008611011000004110f10f00006210e10e00002310d10d00000e10c10c00003010b10b00000f10a10a00007b10910900007810810800002510710700008b08c08d106,
0xa16e16e00005d07908616d16d00000c05d06116c16c00000c02602a16b16b00000507907b16a16a00000302f03016916900000300500616816800006a07808716716700001d07808016616600001d02502d16516500000206a06c16416400000200700916316300000107807916216200000102502616116100000100200316016000008615f15f00008415e15e00004115d15d00008015c15c00002d15b15b00007f15a15a00006215915900006115815800001b15715700000f15615600003a15515500003015415400001215315300000915215200008615115100008015015000007f14f14f00006114e14e00002a14d14d00007b14c14c00003a14b14b00003014a14a00001214914900000914814800007914714700000314614600007814514500000214414400005b06806914214200005a07407614114100004d06606814014000004204d04e13f13f00003604b04d13e13e00003f07107413d13d00001c02302413c13c00001402102313b13b00004607b08413a13a00003b046,
0x107807919f00100000100200319e19e00008719d19d00008619c19c00008419b19b00004119a19a00008019919900002d19819800007f19719700006219619600006119519500001b19419400002119319300000f19219200007b19119100003a19019000003018f18f00001218e18e00000918d18d00000618c18c00007918b18b00000318a18a00007708608718918900006907607718807600006808408618718700005a07407618618600004e05a05b18518500004105805a18418400004b08008418318300002d03603718218200007107f08718118100002c03f04118018000002407f08017f17f00003406206617e17e00005406106917d17d00002a05405817c17c00001b02a02c17b17b00001506106217a17a00004705305b17917900002104704b17817800000f05305417717700004607b08417617600001907b07f17517500003a06c07417417400003003a04217317300001206c07017217200001203003417117100000901201417017000000603a03b16f16f000006009,
0x421ca1ca00001206c0701c91c90000120300341c81c80000090120141c71c700000603a03b1c61c600000600900a1c500a00005d0790861c41c400006a0780871c31c30000020070091c21c20000770860871c11c10000680840861c01c000004e05a05b1bf1bf00004d0660681be1be00004204d04e1bd1bd00004105805a1bc1bc00004b0800841bb1bb00002d0360371ba1ba00007107f0871b91b900002c03f0411b81b800002407f0801b71b70000340620661b61b60000540610691b51b500001b02a02c1b41b40000150610621b31b300002104704b1b21b200000f0530541b11b100004607b0841b01b000001907b07f1af1af00003a06c0741ae1ae00003003a0421ad1ad00001206c0701ac1ac0000120300341ab1ab0000090120141aa1aa00000603a03b1a91a900000600900a1a81a800005d0790861a71a700000c05d0611a61a600000c02602a1a502600000507907b1a400500000302f0301a302f00006a0780871a21a200001d0780801a101d0000020070091a01a0000,
0x2b07e0811f31f30000a403306f0731f21f20000a403c07c0831f11f10000a401f05e0641f001f0000a401805e0631ef0180000a404406b0751ee1ee0000a401e06b0721ed1ed0000a40110440491ec1ec0000a401103903e1eb1eb0000a400806b06e1ea1ea0000a400801701a1e91e90000a406b1e81e80000a40391e71e70000a407e1e61e60000a301e06b0721e51e50000a300806b06e1e41e40000a306b1e31e30000770860871e20860000680840861e108400004e05a05b1e004e00004204d04e1df04d00004105805a1de1de0000370410421dd1dd00004b0800841dc04b00002d0360371db03600007107f0871da07f00003f0710741d91d900002c03f0411d802c00002407f0801d71d70000340620661d60660000230340361d51d50000540610691d405400001b02a02c1d31d30000150610621d201500001501b01c1d101c00002104704b1d00470000140210231cf1cf00000f0530541ce00f00004607b0841cd04600001907b07f1cc01900003a06c0741cb1cb00003003a,
0x1302802b21f21f00004406b07521e21e00001e06b07221d21d00001e05005721c05700001705005621b21b00001704404a21a21a00001105005521921900001104404921821800001103903e21721700000806b06e21621600005908208521521500003306f07321421400003207c08221321300003206e07321221200003106d07321121100003105205921021000002805f06520f20f00004406b07520e20e00001e06b07220d20d00001e05005720c20c00001105005520b20b00001104404920a20a00001103903e20920900000806b06e20820800003920720700001720620600005507e08520520500003306f07320420400002206f07220320300003206e07320220200003106d07320120100003105205920020000002006d0721ff1ff0000130520551fe1fe00004406b0751fd1fd00001e06b0721fc1fc00001e0500571fb1fb0000110440491fa1fa00001103903e1f91f900000806b06e1f81f80000441f71f70000391f61f60000391f51f50000a403e07e0831f41f40000a4,
0x402e03124a24a00000401001324924900006b24824800004406b07524724700001705005624605600001704404a24524500001104404924424400000803903c24324300001605c06324224200001604304a24124100001004304924024000001003803e23f23f00000b03803d23e23e00000401001323d23d00003e07e08323c23c00004406b07523b23b00001704404a23a23a00000803903c23923900003805c06723806700001604304a23723700001602e03523623600001004304923523500001003803e23423400000402e03123323300000401001323223200003307d08223107d00003306f07323023000003207c08222f07c00001305205522e22e00001302802b22d22d00001e06b07222c22c00001104404922b22b00001103903e22a22a00000806b06e22922900001602e03522822800000b02e03322722700000401001322622600005908208522522500002b07e08122422400003306f07322322300003106d07322222200003105205922122100002805f065220065000,
0x1a27501700001605c06327401600001602e03527303500001004304927227200001003803e27103e00000405c05f27005f00000402e03126f26f00000401001326e26e00005507e08526d26d00003306f07326c06f00003206e07326b26b00003106d07326a26a00003105205926905200004406b07526826800001e06b07226726700001105005526626600001104404926526500001103903e26426400000806b06e26326300001605c06326226200001604304a26104a00001004304926026000000405c05f25f25f00000402e03125e25e00000401001325d25d00005908208525c08200003206e07325b25b00003106d07325a25a00002006d07225925900001305205525825800001302802b25702b00004406b07525625600001e06b07225525500001103903e25425400000806b06e25325300000801701a25225200001604304a25125100001602e03525025000001004304924f24f00001003803e24e24e00000b04304824d24d00000b03803d24c24c00000405c05f24b24b000,
0x1851ca17e08d0b625515516d0ca0b600025f25d26a17e17e0000b41431512622620002510b40b01790b40001671811890ce2620c915224f0001c307f0860f40f800a1c91cb0ff04701619d1a71c00df0da0e218d19914509c09f1a90ec1b31b524f0c31850b60b71861c900015c16617f18304a24f0000c30b60b725518418516216d0cf0cb24f17018500014314c15125f0c00c30ca1801630cf0c30001af1b70df14509c09f18d0730df0000951451621661672551450000df04c1b40df0001aa1a027207300019d1af1b70e40ee1b80e81aa1a018d26e19d0000dc0e30e718d19d00019d1a21b91c101601600009106b06d07328409100009001001101328309000008f00401303106d28228200008f00401303106d28128100008f00401303106d28028000008e00401002e27f27f0000a408927e27e0000a408927d27d0000a408927c27c0000a30a427b0a300003106d07327a27a00004406b07527907500001e06b07227801e00000806b06e27706e00000803903c27603c000008017,
0x8405f04d0001991432671620000ca0d51480ce0cf18015e0000352560b50ca0d517518024b0cf1630b60001a71c01c10c10c10000b601d1b709b09c0c10c100015e19919c0f60ff0c108d0352560ca0d51550c100016d1871892562560001620350c116d1892670c100007504604b0840f60ff04d04e15e15e0000db15e1620350c116d18924815e00017f1830b30350001501510c116200015a15e0b30c81501511550d515e0000f80db0351c724f1b51b61ba26e17e16216626715e2561510ca0d51550db00014c17e15e24d1501510ca0d515517e00024d0b925616b24d00014c17517625114c00014509b09c0b60b60000b601e07504b0b600019c0b60b60001850f40f800a09d1c724f18d09f1a91af0ec1b31b50b60b60000191d71970f60ff0e21ca19002c0ec0f91b51c718d09f1851850002551671811891850b425f14c18500025518517e14c17517625125500008d15a0b41850001621662552671432550000b616216625518514314c1511ca26a0ca0d51730b600026217517f,
0xce14815e0001471a21b909b0e30e71ae1a80ee18b26816a0350bb0b50ca16f18024b0cf16314700015e15016a0000dc1990ff0f618d0f80f902c18b00014f00100509b16a02f0b618b0e814726805f0190460f20f800a1470001c426826800016714715e09616614700002618b0e70dc1aa0842720da0d801c18b0001b71b80ee18b0000842682680000dc05f0190dc00018b0b60b60000e004c02616a00002f16a0ea0ee1b71990b616d1871890961661622670b315f15a0f60f818d0b600016715e1500b60000db19d2681671470961660ca0d514b16a00026815f2680002481d70f20f81c700a19d19d00016a1661670ca0d516f17325a16700009624b16a16a00004d0e40ee1451a909b09c01e0db0b61971b80e814f2560ba0b816517f24b0c90ce16e14f00014f1430bf26818315e14f0000e70b614326815e17f1830c80ce1480b600016d1871892682680000f60ff19024800004b0840f60ff1900db00001e07504b01e00001d1b709b09c0e30e71a80b615015e16d189162075046,
0xd21741730e70e700004c1bb1c00e40e40000e00e204c1b404c0001bd0e70e70001b90051a81a91af0e72521c114e0ec01d09b04e0e70000b71a21b91c11ae09b0ea0ee0cc18b1651c408419b1d71990da1b90001b001d1b709b0b725a0b002f0cc09c05216519919b0ff0f61ca1cb15518d26b0b70000840862671580f00fd15519b00014b04e0ea1aa18b1c40840860cc1650b70460cd27a02f0b700019908d2670b70000960990cc0001a709c05219c19908d0ff0f61ca1cb1c626a04e0000460cd04b0840ff0f61ca04e1550520520000750da07f0cd0000190460da04600025914b0ee0ec14e1b000025a25902f1652530950992590001b01bb1c00ee1ae1bd14b25a1bd0000c70cc0cd17c0c700016e16f0d20760000b707617d2590c50d316f0c500026e27a06627a0001c700a26e0c10001c90c11c90000c119b0c10001471b01bb0e40ee0e81a024b09b26819b05f0190460f20f800a19b00019b19d19b0000e70e81b80e80001a015e0b816617f24b0c90ce16e24b00015e17f0c9,
0x13923910512d1420af23f1cb1ca15526a1420000ac09127f0a60a71ea1131141ed20c13e10227c1e813c1cb24223e14200f0561420000ac2350af09123b27f1050a60a71ee2412410000ff0f61c61cb1ca15526a1210000ac1d704b1990f40f82412472350ec1cb00a09f13713c1360ae1ed23e12012200f2081f210210c1e70a312512121b2410000ac0930910ac00023513513923923f10523f00023524010523500013513907c23910313d0000940af23d10523423513d13f23613f00009127e09409400027d27e0ae27e00012e13813a23712e0000ad0942800aa0940000a90920910a709100016b17b17c0e717c0000e717016309509609b09809c1480e81c01c107f01e0e700001e1b70c007506e04604b08409f0f601e00019919c0ff0f61c609f0f80f902c0c00000c001e19c2481d70f40f809e09f01e00007f0860f40f809e09f07f0000ea0e80e80001aa1482491480000ee0ec1c11b324914e0e008d19c0c025f0190c000001e07f0860f40f80c10e00001ad14b24a0e20000ce,
0x1ad14b25a25a0001c90c70762672670001420e81aa1a81480d00d217c1801741730ce18b16016526704b23f0ee1ae14b2592670001210ef1c408408626706f08d15518d0fd01522c01c1ae1ad25a2670000ac2350af24710422c22913b22c0000ac0e20cc0ee09a18b09c08408623f06f0ef09e18d0670bd08d15524901c1532350ae0af24710423022813618b0000ef0f50540ef0000ac18d12d26b0661ca25d0fd13713a1351392431052340670ae12907c0670000ac2350ae0af24710523a1371300672271291370000ac08d1552490fd15301c2350ae0af24710423022813012d0000ac13a13513924310410507c2340ae01c0000da07301c0660f00fd06f15506f0001d71990da23f0001701631481480001a71c109c1420d21701630cd19c2411d70f40f800a1cf15225d1420000ff0f61c60f91521c725d2410000460cd04b0840ff0f60f91521c725d0cd0000f80f902c0f90001741731420cd04b0841211420000ac19c1211d704b1990f40f800a1c718d09f1a90ec1b31b5241135,
0x861c418d21d16126b0bd18f1c801913f1610000ca0ac08d1551010fd0c701516109a23d09e1610000ad2672670000a70a627f21621d11321d0000e10e40eb0e61b10e10000c60ca0ca00027f0a70a61480971f81131fc1661650d00c70000c71871830ca0ca0000cb0c60c817b0c600011d1231252100d80001480d116d09725416617a0d31720000fc0fb19c05700009609709c09e0570970000571721700990e80eb2531c105700027f0a60a72491ab18e1aa24a25d0e80eb09f1731541b31c00a10d80ec0b20c01770290fc1de1cb05710121611410a2192230a80570000a727f0a61ac1022161131140571fb1981821780b90570000a61f51ac1ac0000990b10d80000a60a71ab1ac20e11d1232111ac0000ac09423d0af2660001ae19006e2410001562410ef00a09f1560000471cf26608d1560d815600026625d00f09e0f02660000e10e40e100027f0a70a700027f0a60a60000ac09227f27f0002081f81001920001a807325a19318d0ec0f01921930000290fc0be15d0be0001ae,
0x6e0c000007f06e05719c0f91560000ca1510d417714e0ec1561b70d60c00cd0d60000fc0291de02c0c40d608d0d60000d20d10b10b100000d00a09f0e00000fc0291de0f72211c60f80001511500d517c0000a820a20a0000ca27f0d20d11871c91890b10cc0dc1080fc02902b1de1140f71bb1c61cb26309c02f18a26f1bb0000e80b11510b10000a70a60fc0291de0f71cb1c621609c02f18a26f02b0001c90dc0fc0290f91de1dd0f72251cb1c60a827a1bb1bb00002b1bb1c00ee1bb0001ae1ad19027a27a00020a1a702f0ee26f1b708d18a0b321d17b19802b02b0000a625410020a20912320a0000a70a627f1f81fc1131fc0000ca17325a1bd17c1bd0000ca17c0dc0fc0291de1dd0f71cb1c615526a17c00000d18d0c10dc00000d0f700f00d0000ca1c90d017c1841800dc17c0000ca0dc0ee1c11a709c0e019c1211d704b0f20f818d0dc0000ac0ca1b72670940af23216104626e1d526f02f09c0521c10dc08608406f23f0dc0000ca1d50661211d50000ca0ac1991051210ef,
0x16d0170001cb1ca0970970000ca0170570f919c0291de1dd0f718c1cb15526a0570000ca0a70a627f0b116e17016309816922124e1ab1b32500ec0b217b17716c0d51780350b90cd0170570f919c1960291de1980f726d1cb21d10110220820e11411a1fe2000a82210000ca15200d1d90cd0cd0000ca1c700a15225d1520000ca22103c0cd00d1c700a15225d22100008d1d91c700a25d03c00000d19c0f41d90002210170570f919c0290f71de22100003c01706e1d901700022103c06e1cb22100018c05708d1ca25e2210000a70a627f0ca06f1560fc0290f91de1dd0f71c61cb24106e0970b116e17016324908d25d25e18e01516914a0d60d51780c017c21107510202b1142211fa0a811f22314a0000a611a2210a81231f92210000a70a627f20820d1130750000a70a620a10021121220e11a2110000d40c01770c00000ca17416f17315526a0970000ca2490971ab16924a2490000e007f06f0f408419c07506f0000f60f41d70f400000a09f06f0001560fc0291de0f70c41cb08d,
0xca1541540000ca1491490000ca1461460000ca14414400027f11711700027f11611600027f11511500027f11411400027f11311300027f10810800027f1071070000ac0ca0a60a727f0981601651921fc11310020e20d11a04e28100d0ad12e1c700a0970fe00f0c408d03e1ab1b32001ab0000ca0ac0a60a709803c16c05200d1c700a09725d03e26a1ab1b30ad12e20020e1002140a818c11812b1102390ae0af13d1ee0980000a61ec1e61351391032392390000a712720420111921400027f0a60a71e412711411a2000a310011f2142000000a720221210012700027f0a60a70a812312221710112a2821fe0aa11413b0900ab1e41e51271e400027f11a11e13b2051e61f411712a1f312a0000ca1701630cd0cd0000a60a70af1ea1ed13b13b0000a70a612b0ae0af13d1ee12b0000a627f1ec13513913d23913e14012b10301f1e611612b0000ac0942660af10422626a0000ac0a60a70ad12e0ce0ae0af13d1ee18c0000a61ec1eb1390ce0000cf0ce1800cf0002530b01800d00cf,
0x1930000ca25a25a0000ca0670670000ca1481480000ca1211210000ac13f13f0000ac0940940000ca0cc0cc0000ca04e04e0000ca0520520000ca0760760000ca0990990000ac2362360000ac2332330000ac2322320000ac2262260000a72232230000a72222220000a60a721e21e0000a621b21b0000a621a21a0000a62192190000a62182180000a62172170000a60a72162160000a72122120000a620b20b0000a62092090000a62072070000a62062060000a72042040000a72032030000a72022020000a72012010000a71ff1ff0000a60a71fd1fd0000a60a71f81f80000a61f71f70000a61f61f60000a61f51f50000a71f21f20000a70a61ee1ee0000a70a61ed1ed0000a61ec1ec0000a61eb1eb0000a60a71ea1ea0000a61e91e90000a60a71e81e80000a61e71e70000a70a61e51e50000a60a71e31e30000ca1741740000ca1731730000ca1711710000ca1701700000ca16f16f0000ca16e16e0000ca1691690000ca1681680000ca1641640000ca1631630000ca160160000,
0x1c609726f0d118a1c11c90000760d21741bd1bd0001c918716d1890dc0961c10fc0291660f91de1dd0d31fc0f717a1c61cb27a26f2630ee08d1011b21b71bb0b31751c100009c1761760000cc16816f0761750d11c91761890dc0fc0290f91de1dd02c0f70bd09e1cb27a20617117a1590d326e16608d24c1b11091f81fd11411a0f81021f520b12311f2041760002190f80a80f800010102b1142190a822222510910900025415108d0ee26e1b21b71500151fc10010120a20622222311b2060000cc1641740990d20d116d0cc0001c10d20d11c916d0dc0cc0fc0291660f91de1dd0d31fc0f717a09e1cb27a2631bb1010cc00016e14814800016f1bd1c10000e81c11c01a714a14a00014a09516016416314425314a00009b09c14a14a00014a1a91af01714a00022117416f1730570cd0170cf1510d018410c0170001ab14917a0c426704e0522810ec0751d919119c10c1001021c709712120404b0a821821711d10c00000d1c700a0970fe03e00f08d0c40c40000ca1720ca0000ca193,
0x12a10b11b1eb13813a13424501813210b0000940af2322261032260002011ff12220100021621e11311a1ff21e00010010120721e12311d22220700026b0bd0361d30fd0360001c60970970001260f92680fc0291de0f71c60971260000d10cf0d100014a0760d00d218417417325a0ed1b10261a60820ee1461b20961651fc1071002100dc0c10f40840ef1cf08200018d0c10c10001cf1931cf0000be0f908608426310121621e11411a20f21012421000016d1890961661fc1081260f92680fc0291de0f71c60970d317a17d02c02c0000f90fb0f90000dc2680f418d0c112600002c0fb0fc26802c0000f92680291dd02c02c00026808626800014a1de02c0f31c61cb27a26f2682630ed10108d1b121d02b25811311410922521b0a828111a11c12602c0001312800940aa0af0900ab1e51e31261260000ad0ce1311310002812820ad0aa1310900ab1e51e31262810000af1ed1e81311310000e414a14a00014a1a81aa1a009b1481c914a0001761a702f1bd1c90dc0fc0291de1dd0f7,
0x16e1701631521520000d116d0961660d317a17d26408d0b025817525800014a0d70fc02919a0d700014a1a81aa1a009b1480d10c10f918418716d1891262680fc0291dd1de0f71cb1c627a0ed1b10de02f09c26308d0ca25417117a1591091f81fd11411a0f81021f520b12311f2041aa00002f18a02c02f00014a0760d00d218418017417325a0ed1b10970bc1840000dc0c10f20c10000f40f20f20000f20840f20000be0f91c40840860820190f209716c0970000ef0f21d70f200009e0190f201900002f0820820001ee1be08d26326b0bd16016c1461c818f1d70fd1941950ee1b213f0ad06716c00003e1d501526f0fd1d70da1b21be0ee1be0000da0dd1b40da00003608d03e1d501515926f0fd02f1d715b2071fc16016c21e2260ad10b1ee1ff1121ee0001151161131111280af1ea1ee1351ee0001ec13a1351391f31e624312812800014a20311911b20213b0a81ec0ce13a1351391181e923c13610307d1e612c13e14011201f11200020111a11d2020a812212420920313b,
0xa10960a10001c700a1c21520d126818716d1891440a009f0961661fc0d310817a17d1ca26f0db1902482652581d708d1010b00c517517b1981330ad0a82172180d810f11d21f1330000a811410e10d1ed13a10f06511d11c21a0a800011f11a1040ae0af1f21ed13612f2361ed00022b1041e724413910400022b22a13922b00010f06511a11c21a11a00014a21521211411400014a1ca2640ff10115404b25b1000d80a81272151141ca0002172180d80d800014a0d700d1c700a1c21520d10d218716d1891440a00e00260fe0d90de00f0d70001900fe00f0fc0fe00009519e1442531440000a00e00fc0961661fc0d310817a17d26408d1581010b025b0c524817517b1571540471981332190a822511413a2130fc00021922411721900014a0a821322510e10f12506521a11c21300014a21713a0a810d21313a0000942660af10410522d22e23313314122a1330000ad13b13a22b24410413a00013a1351391f113a00017416f17325a16f0000d20fc0fc00009c0a00a00000e02580fc,
0x14a04c0e11bf1bf0001ad14a0e614a0001ad0e10e10001ad04c04c00014a1aa0e80eb0e91ae1ad1a91b81bc16f1781ad0000d70f217817800014a16e0760d20d41701631770950bc09b1520f90840861c414601924106e08d25d01506618e0fd0a225e14d14e1690d51780c21980751001021f71f612311d2221780000961461460001330f92680840861c40d10d516e17016317817f09509b24a16e0001d709e09616914624a24a0000a104a2601d70150660fd26f1901d700015c0a106e26f09615414624a0a100019008d0fd250195169]

theorem tm_844b : ∀ v, v < 24 → (Tm 0x844b).testBit v = true → v < 4 ∨ (7 ≤ v ∧ (0x844b : Nat).testBit (v - 7) = true) := by decide
theorem rm_844b : ∀ v, v < 24 → (Rm 0x844b).testBit v = true → 4 ≤ v ∧ ¬ (7 ≤ v ∧ (0x844b : Nat).testBit (v - 7) = true) := by decide
def desc_844b : descOK 0x844b d_0x844b_d3 d_0x844b_d4r d_0x844b_d4k d_0x844b_d5 d_0x844b_dg = true := by decide +kernel
def cert_844b : checkRef 12 12 4095 255 896 49 (fullMask d_0x844b_fmask d_0x844b_d3 d_0x844b_d4r d_0x844b_d4k d_0x844b_d5 d_0x844b_dg) (inputs4 d_0x844b_d3 d_0x844b_d4r d_0x844b_d4k d_0x844b_d5 d_0x844b_dg) d_0x844b_chunks = true := by
  decide +kernel

-- params: depth 12 tokBits 12 tokMask 4095 perChunkM1 255 steps 78 chainFuel 90 nfixed 1179
def d_0x284b_fmask : Nat := 0x8008c0000000000000000000000000000000000000000000000000000000000008088a12c7fdbfbffffffffbf0a7fdfffbfffffffffb
def d_0x284b_d3 : List Nat := [0x7,0xb,0xd,0x182,0x100082,0x40402,0x184,0x100084,0x504,0x140004,0x508,0x40408,0x140008]
def d_0x284b_d4r : List Nat := []
def d_0x284b_d4k : List Nat := [0xa82,0x400282,0x8882,0x18082,0x808082,0xc00082,0x22202,0x402202,0x5402,0x804402,0x880402,0x3802,0xa802,0x7002,0x203002,0xe002,0x406002,0x2a002,0x222002,0x602002,0x444002,0x808084,0xc00084,0x11104,0x201104,0x30104,0x220104,0xa00104,0x2a04,0x22204,0x402204,0x804404,0x3804,0xa804,0x7004,0x203004,0xe004,0x406004,0x2a004,0x222004,0x602004,0x54004,0xe0004,0x380004,0x30108,0x220108,0xa00108,0xe08,0x2a08,0x22208,0x402208,0x5408,0x880408,0x3808,0xa808,0x7008,0x203008,0x111008,0xe008,0x406008,0x2a008,0x222008,0x602008,0xe0008]
def d_0x284b_d5 : List Nat := [0x120e,0x80020e,0x80080e,0x20800e,0x21000e,0x42000e,0x104106,0x108106,0x9206,0x801206,0x204206,0x208206,0x210206,0x208406,0x210406,0x120406,0x420406,0x24806,0x204806,0x210806,0x410806,0x420806,0x820806,0x840806,0x409006,0x421006,0x821006,0x841006,0x481006,0x124006,0x920006,0x490a,0x4090a,0x40090a,0x10410a,0x4810a,0x40810a,0x920a,0x20420a,0x10820a,0x20820a,0x21020a,0x90020a,0x20840a,0x40840a,0x2480a,0x20480a,0x42080a,0x82080a,0x24080a,0x40900a,0x42100a,0x24800a,0x2048c,0x20048c,0x2108c,0x4108c,0x8108c,0x2408c,0x20408c,0x24008c,0x920c,0x80120c,0x20420c,0x20820c,0x21020c,0x40840c,0x42040c,0x2480c,0x42080c,0x40900c,0x82100c,0x48100c]
def d_0x284b_dg : List Nat := [0x704240f,0x814200f,0xa10208f,0xd140589,0xd140585,0xd140583,0x1200218f,0x1400250f]
def d_0x284b_chunks : List Nat := [
0x2212605c05903d07b1270940f60aa0a910c12700006c06505405100308b05605b05712400800606105f00212103202e01112607206f00c07d06906303007b01401300e1250ef0b60c008910e0d90d00d509809909e1161070b808a0d900005605b05702f02c00302e01103403206706201f07200c06f02202012401401300e12500800600212107107d07b08b0ef0d00d510d0b50be08911a1160d90ce0b80980da0ef00005405100306902f02e01112406706201f07d02001312503b03703608204f07807504e08f08b05b05703403202212605c05903d07b10e0bf11b0c90d411a0b90ef0971270940f60aa0a910c0ef00004a04804608307806f04708f07b04f00800600212107607103908b1281020940980ef0ef00004603701008e07f12208808800004512108f08f00000112108e08e00003600f00307e08408712112100004a03b01201000f08112612600004a03b01201000f08112512500004a03b01201000f08112412400007c07d08d07d00007b07d08c07b00007b07c08b08b,
0x9d0a10a20470d60d00d510d0b20b50891160b80ba0e20a60aa10b0d900005301705805501908b0080060021210e20ea0980e200005405106c05605b05712502f02c00302e01103403202205c05903d07b04f04404303f04a04804608f08306606501b01a01412405e05d05006b06404207d10e0c00bb0bf10d0c90d40ff10c0970d70471280d30cf0c312004700005601405b05703212606906403108b0a60aa0f10ff00004f04404303f04a04804608304c04701e08f05e05d05000800600212104000a07d06b06404208b01300e12405705601412605805501907b0970d71280ff0c30981110f40cd0a610604700006101106601b06c06505405105b12502f02c00303403202204404303f04a04804608307806f04708f04f05e05d05000800600212107607203a08b04204000a07d01a01800d05705612601401300e12405805501907b0d90ca0d30d610e0bb0bf10d0d41270970d71281020940c30980f31110a00a60cd1060d900003b03703608204f07807504e08f08b05b057034032,
0xb30c00bb0bf0d910d0c60c90d40c41010ab0ff0c400005a02605905301e07b02b02401c1210ed10110009b10100000606105f00212103202e12606303006906403108b01100802202012501800d02101e00c07d01300e01b01a01412405805501907b09809909e0ed0f10b40b90a01150cd0cf1060ed00005405106c06505605b05702f02c00302e01103403203502d02500800606105f00212106906303007b02202012402101e00c07d01401300e12510e0d60d00d510d0b50be0b10891160a20e40980991070ce08a1150b808900005901e05a05302608b02b02401c1210e30e409b0e400002e01103403202212605905301e08b09e0a90e30a200002302206606501b01a01405905301e08b06906403107b03202e0111260a70a80a50e310b09e10b00006c06505601405b05703212606906403107b0ab0a60aa10b11600007401c07a06d05f12107301807707004106c06512402f02c00305202d02e01107206f00c07d01300e01b01a12505601405b05703212606906403107b0d909c,
0x2e01103403212404802f06606512503804e04b03308f08b03d03701d08e07b02302201b1260c20c90d40cb0d80ff0e70bd0900f50fb0a70c200002e01103403202212502101e00c07d0b50be1150d800003102c02e01103403204404303f05805101501e00c04204000a07d06606501b12500800600202202001312407707004106706402108b07507103007b07406d01c12109a0cb11610f0d30b50be0c21130d81151110bd0980ce0cc0f010809c0c200001a01800d04d04902905805101506606501b03e03c02a05a05302607d03202e0111250cb0d11130bd0c10ff1190b50cb00000900800506101112406906303007b02001c00612101a01800d05805101507d02302206606501b12506706402108b0c70ca10711609a0cb1130bc0bd0f009a00006c06505601405b0570321240d60d00d511608900006c06505601405b0570321250c00bb0bf0ff10100000404801208003805601405b12502f02c00307d07906e05202e01103403202212403502d02506c065057126095123090089,
0x7d03802302201b12406506101112503d03706706001d08e07b06a06603c10d11211d0960d20b60fb0fc0e20ac06a00006c06505601405b05712402e0110340320221250280d60d00d50ea0b50be0e210b0ea00002f00303302c01507d03802302201b12403d03706706001d08e06a06603c06506101105805501908b02101e00c07b01401300e12610d1120960d20fb0fc0ac09f0ea0fd0a30ea00005805101507d02302206606501b12405905301e06706001d08e07b06105f0021211130d20d31000fc09902800002b02401c12102202001312605a05502808b09b0a40eb0eb00002e01103403202212505905301e07d0b50be11811800006c05605b05705400303805c03604f04a04804608f08302902500b00e05805101506601a01406706001d08e07b02e12402b02401c12102001302301b12606806302803303001908b06506101103403202212505905301e07d0ab0a60aa10108910e0961140941280c20af0b80ba1130d20d30cf1160fc0c909b0a40a70ec0e90b60be1180ec000,
0x1b1241000fe0d20e600006c05712405400301503802302212505c05103607d03e03c02a06101106606501b12605805301707b0d30d610e1130960bc0bd1140c10270e509f0a80fe02700002b02401c12102301b12605a05402708b05805301701901600708e07b02202001312409b0a40a70e60fe0f70ed0ce02700005401f05907d06706402108b03802202012401401300e12603903700708e07b0e50db0f00900ce0a30f80e500002e01103403203502d02500800606105f00212106306006c05712401901600708e07b05805101507d02302201a01412606606501b12506706402108b0b50be0b10e40980990b00d80f90d30d60f71130a70a50bd0f00b100001400e0220200131240cd0ce0d80d800001300806506101112406306000708e07b0c80ca0f90b000002902505605200b00e01a01401306112402e01103403202212506606501b12606906303007b0080060021210af0b00b80ba0eb0ea0c80c90ca06a0b50be0e20a20e40a810709810700002f00303302c015069063030,
0x6506103102c00a03001b01a12400802012506907d06306000708e07b02e01103403202201401300e12602101e00c08b0c80c90ca10f11d0cf0b40b906f0dd0f909e0a90a30e006300007a06d05f12106101106606501b07206f00c08b01901600708e07b01401300e12609d09f0a80e10f70a306f00005400303805c03604f04a04804608f08303202e03102c00a01a01412404d04902905805101502302206606501b03e03c02a06906303005a07d07b08b01301100812502b02401c06105f0021210b103510e0961140941280f50c80c90ca10f0cf0d11130bc0bd0c111d0dc0b409b0e40e509909600003403212604802f04e04b03308f08b03802306606501b12503903700708e07b01400e02202001312406706402107d0270db0a90a40a70e70f50900bc0bd0f80cd0ce11e0f500012505907d08b02302212406101106606501b12605805301707b0280bc0bd0db0e50d209f0a80fe0db00005601405b05703212403102c00a07d0d00d510f03500005901e05805301707b023022,
0xd00d50c611f06e00012103402001302302201b12607807504b04601608e07401c07a06d05f07307001804e04808f08b03806c06505b05703212406906202f07d09c0a90a40a70f60de0ad0ae0b70e70900cd0d60d511b11b00005c05503907b01400e02202001312402101e00c07d12108e1090cd0ce1150ed0850cd00000407906e05206c06505b05707406d01c12103403202301b12607804e07507103008b01100802202012501900704b04601608e08f07b01401300e12404f03a03600a07d0880930c40ec1070960b30c00bf03506309f09c0a90a40a70f60ee0940b40b90980f70fa0cd09711007100002302201b01a01412402101e00c07d0d20cf11509800006101106606501b12609809f0a80e609f00000800600212103202e01112606202f06906403108b01a01800d02001302302201b12401901600708e07b11209809e0e80f10ed0a00ce0d20f709800005905301e07b01a01412603403212406706402108b03302c01507d02302201b1250e61000a50d40d20f01120bc112,
0xde0a70a80a50df0ad0be0ce1270d60d010a06c0000380730700180860900a112712700006706201f07b04801200308006606501b12405805301707d12108e1041230d311708508608600006c05601405b05703212606906407a05f06101112507507203104b04601608e08f08b05805301707d07406d01c12107307001802302206606501b12406706201f07b0550ab0a60aa1010890d40f10ae0b60bd0f20de11709c0a10d20d310407200002e01112504c04601d08e08f08b03403212402001302302201b12603303001907b0b50be0d81180df0980d40a40a71050d400005702e01103403212504c04601d08e08f08b02001302302201b12603303005805501907b05b05202d10c0bf0b50be0d80df0a20980a40a71051060c505500004c04601d08e08f08b07406d01c02001302302201b12505c03d05905401f07b03811b0df0ad0b90bc06e0ce10c10309010c00003403202001302302201b12403303001907d0d40ce0d211c0ce00005601405b05703212407906e05207507203107d,
0x12608707108700012608708700000104503701007f04a04808300404f00802e06101104c01d03403202001312604b04601608e08f08b03303001907b06606512502302201b01a01412406706402107d09109212212809509706c0c80c90ca0bc0be0df0a90a40a70de1050bd0ba0d20cf11e12600004c01d02001302302212504b04601608e08f08b03303001907d06606512601b01a01412406706402107b0700df0b90bc0ce0de11c0a80a50cf10a0bc00012103403202001312607807504e04b04601608e08f08b03303001907b07401c07a06d05f07307001802302201b12406706201f07d09c0a90a40a70f60de1050ad0ae0b70d211a07000001300e04b01602306601b01a12604c04601d08e08f08b07406d01c03403202212506c06505705601412406706402107b0720b80ba0bb]

theorem tm_284b : ∀ v, v < 24 → (Tm 0x284b).testBit v = true → v < 4 ∨ (7 ≤ v ∧ (0x284b : Nat).testBit (v - 7) = true) := by decide
theorem rm_284b : ∀ v, v < 24 → (Rm 0x284b).testBit v = true → 4 ≤ v ∧ ¬ (7 ≤ v ∧ (0x284b : Nat).testBit (v - 7) = true) := by decide
def desc_284b : descOK 0x284b d_0x284b_d3 d_0x284b_d4r d_0x284b_d4k d_0x284b_d5 d_0x284b_dg = true := by decide +kernel
def cert_284b : checkRef 12 12 4095 255 78 90 (fullMask d_0x284b_fmask d_0x284b_d3 d_0x284b_d4r d_0x284b_d4k d_0x284b_d5 d_0x284b_dg) (inputs4 d_0x284b_d3 d_0x284b_d4r d_0x284b_d4k d_0x284b_d5 d_0x284b_dg) d_0x284b_chunks = true := by
  decide +kernel

-- params: depth 12 tokBits 12 tokMask 4095 perChunkM1 255 steps 278 chainFuel 33 nfixed 1179
def d_0x904b_fmask : Nat := 0x8080b00000000000000000000000000000000000000000000000000000000000010160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038ffbffb9fffffed774fff5feb6ff3bfdb7f
def d_0x904b_d3 : List Nat := []
def d_0x904b_d4r : List Nat := [0x104030,0x204030,0x48030,0x108030,0x208030,0x204050,0x208050,0x240050,0x801210,0x204210,0x208210,0x810210,0x900210,0x204810,0x210810,0x810810,0x820810,0x240810,0x840810,0x821010,0x841010,0x248010,0x920010,0x204060,0x9220,0x801220,0x204220,0x108220,0x208220,0x900220,0x24820,0x204820,0x210820,0x810820,0x820820,0x240820,0x840820,0x49020,0x821020,0x248020,0x920020,0x9240,0x801240,0x104240,0x204240,0x208240,0x900240,0x24840,0x204840,0x210840,0x810840,0x820840,0x240840,0x840840,0x49040,0x124040,0x248040]
def d_0x904b_d4k : List Nat := [0x71,0x800070,0x8000b0,0xa30,0x20230,0x40230,0x800430,0x808030,0xa00030,0xa50,0x20250,0x40250,0x100850,0x804050,0x808050,0x140050,0x880050,0xa00050,0x800190,0xa90,0x100890,0x808090,0xc00090,0x20310,0x800510,0x11110,0xa00110,0xe10,0x40610,0x2a10,0x60210,0x804410,0x101810,0xa810,0x80c010,0x54010,0xc04010,0x888010,0x70010,0x150010,0x540010,0xa80010,0xe00010,0x8000e0,0xa60,0x20260,0x40260,0x804060,0x808060,0xa00060,0xc00060,0x8001a0,0xaa0,0x8080a0,0xc000a0,0x20320,0xa00120,0xe20,0x40620,0x2a20,0x60220,0x440220,0x804420,0x101820,0x203020,0x301020,0x222020,0x80c020,0x54020,0xc04020,0x888020,0x70020,0xa80020,0xe00020,0x8001c0,0xac0,0x8080c0,0xc000c0,0x220140,0xa00140,0xe40,0x2a40,0x402240,0x440240,0x804440,0x101840,0x88840,0x301040,0x80c040,0x54040,0xc04040,0x888040,0x70040,0xe0040,0x1c0040,0xa80040,0xe00040]
def d_0x904b_d5 : List Nat := [0x24b0,0x204b0,0x2004b0,0x840b0,0x2040b0,0x42130,0x408130,0x480130,0x24d0,0x2004d0,0x820d0,0x840d0,0x2040d0,0x480150,0x420450,0x24e0,0x2004e0,0x820e0,0x840e0,0x2040e0,0x408160,0x480160,0x408460]
def d_0x904b_dg : List Nat := []
def d_0x904b_chunks : List Nat := [
0x4b0510ab01900001404b0500aa0140000140400430a90a900000b0650680a806800000b01901c0a70a700004606c06f0a60a60000340510540a50a500002906806c0a40a400001c0310340a30a300003006706d0a20a200003004d0540a10a100002806706c0a00a000002106706b09f09f00002104d05209e09e00001604d05009d09d00001602802b09c09c00004006506f09b09b00001904b05109a09a00001904004409904400001404b05009809800000b06506809709700000b01901c09609600005009509500004606c06f09409400003405105409309300003106806d09209200002906806c09109100003006706d09009000003004d05408f08f00002806706c08e08e00002106706b08d08d00002104d05208c08c00001604d05008b08b00004006506f08a08a00002006506b08902000001904b05108808800001404b05008708700000b06506808608600005408508500005108408400005008308300005108208200004408108100003408008000005007f07f00004307e07e,
0x6a06e0dc0dc00005c0690710db0db0000230330350da0da00001e06906a0d90d900001101b01d0d80d800000c0410420d70d70000150660690d60d600002602e0360d50d500000800f0110d40d400000602e02f0d30d30000060080090d20d200004a0640700d10d100000a01f0220d001f0000050640660cf0050000030250260ce0ce0000570630710cd0cd00001706306a0cc0cc00000703f0410cb03f0000020070080ca0ca0000010630640c90c90000700c80c800006e0c70c70000470c60c600006a0c50c50000690c40c40000410c30c300002e0c20c20000260c10c10000080c00c00000700bf0bf00006a0be0be0000660bd0bd00002e0bc0bc0000260bb0bb0000080ba0ba0000630b90b90000720730740b70740000340510540b605400002b0430460b504300001c0310340b403100003006706d0b30b300003004d0540b20b200002806706c0b10b100002106706b0b006b00002104d0520af0af00001604d0500ae0ae00001602802b0ad0ad00004006506f0ac06f000019,
0xf05905b10910900000800f01110810800000600800910700600004a06407010610600002504a05310502500005706307110410400001706306a10301700000200700810210200000106306410100100006207007110010000005506e0700ff0ff00002c0350360fe0fe00003c06a06e0fd0fd00005c0690710fc0fc0000230330350fb0fb00001e06906a0fa0fa00002a04f0530f90f900004204e0560f80f800001204e04f0f701200000c0410420f60f60000150660690f50f500002e05905f0f40f400002602e0360f30f300000800f0110f20f200000602e02f0f10f10000060080090f00f000004a0640700ef0ef0000030250260ee0ee0000570630710ed0ed00001706306a0ec0ec0000020070080eb0eb0000010630640ea0ea0000710e90e90000700e80e800006a0e70e70000690e60e600002e0e50e50000260e40e40000080e30e30000630e20e20000620700710e10e100005506e0700e00e000004705f0610df0610000350450470de0de00002c0350360dd0dd00003c,
0xae0140060950f50fa09a0a50fb09e0f20eb0e31270e90000ae01409509809d0e30950000700691040e90ed0fc1000130fc00001a05a05d12e05a00003805806012d06000001805805d12c01800001304905012b01300001303703b12a12a00000d03703a12912900000404904c12804c00000400d01012712700002705a05e12612600003805806012512500001304905012412400001303703b12312300000d03703a12212200000404904c12112100000400d01012012000003805806011f11f00001805805d11e11e00000e02d03211d02d00001304905011c11c00001303703b11b11b00000404904c11a11a00000402402711911900000400d01011811800006207007111707000005506e07011606e00003e04704811503e00003603d03e11403d00002c03503611311300003c06a06e11203c00005c06907111106900002303303511003300001e06906a10f10f00004204e05610e04200001b03903c10d03900000c04104210c00c00001506606910b01500002e05905f10a10a,
0xff1000e80600e80000fb10012a12a0001080060a50f30f109e0e30f20eb1270fb00009c09e0fb09e0001080060e90ef0ff1290b912a0e30e809c0f30e40a30430f800c0db0bf0830740c30310810cc0d90dc11b12a0000930810c60810000830d60d91260930880d50830000ff0ef0bf0d10e011f0bf0000740c508008111e0de0c30d108c0c30000cd0db0e108b1240870c00db0001040690700140ae10910a0540390fc0e90ff1290050440c90e90000e70ec12a0050000c91040700690140ae10910a0540390fc0e91290ff0ef0b912a0e309c07d0f30e40a30430f80850050800810610c90000700690ae01410a0540391040c50cc0d90dc1230c90001040690700141090e90a30f80ae10a0540390ff0fc1290ef0b912a00608508008111e0de0c90050d108c1210c30050001040690700141090e910a0ae0060b80bd0bf1210830850880da0ca08c0850000ff0ef0f50fa0440b907d0e31291290000750b90c90cc0cd11e0b900000607a07d07d0000960440f80440000f20eb129129,
0xfa0ec0be0cc0d90dc11b0dc0000540190930880840c20840000fa0ec09d0f007f09308808b0ca0ba0d607f00008b08c0da08b0000fa0be0d907f07f00007f11a0d60d60000190540e30330af0430000e904404301510f0c70c40a50f40f105a0e60820e51060c80f10000190540e50e50000770760770000440a50f309e0eb0820cc0d908b08711c0ba0820000c704404310f0e90e80190540330af1080bf1220c408b0870c00c40000840cc0d90dc12208b0d81220001000e10bf0bf00004404310f0e906e0190540330af0fb0ef0ff1000b907a0180e30e507d0a30f80c70e10bf0c70000e606e10f0150c70840cc0d90dc12111b0bd0c70000c40c707408b11b07e03f0c70000c503c06e05403d03e04304300009a0440440000e90c512a0ad0ae0250e80a50f30f109e0eb0c80820cc0d912308b0870c10ba0d21190c50000c80d10e00e11250c80000e90a90140421060a70e80c50820c80d10e00e11250c50000c51230c50000cc0d90dc1231230000a50930880820bc0820001060ef,
0x8f08b08b00009f0a00a20fe0a00000f00540540001060760fa0ce0ef07810600009809d0f00540ce00010608a07507907a0760fa0900e810f07b0860d20920d70940ce07805409c0f90d507800001401910f10f0000900860f30d40920d70940ce0d50bb02d0d500010608a0750900441040860d20d40920d70940ce0760780540180a50a31000e80121180bb09c0e501510f0690e605a0760000140ae07d0e50001060440860900d208a0920d70940ce07507607805410407a0f309e0e801810f0140ae07d01800006e0700e80e80000900860d40d208a0750f20ba1180540000440f40190540e510a0180180000910920d509200008a07508602007701f0860000900ca03f08a08a00008d08e0900dd0900000790010171040e20ea0ed0181040001060790ea0ec0ed0b91060000f10fa0fd1060dc10f03c0051060000f10950fa0ec0e90bf10609809d0130f001504c1060000fa0e90e70dc0bf09809d10609504309500010606e0c81060000dc0fa0e908406e0e809807f0dc0000fd,
0x9c0981020ec07a09800009810200c0ec09c07b09c0000980970ef0980000fa09c0980980000440970fa0fa0000440970ec0ec00009c09709700009c04404400000c0b31081020060f20a00a109d07d09c0f90d50bf08b0cc0d40d90d80870d20c012009c00000c0b31081020060cc0f20a009d07d09c0a10f90d50bf08b0930880d30d40c01200d40000060b300c0f20a009d07d09c0a10f90d50bf08b0cc0ca0880cc0000061020b300c0f20a009d1000a10f50fa07d0750b908a07d00000600c1020b30f20a00fb09d0fa09d0000060b300c0f20a00ee0ef0a109e0a100000c0b310810800000c0b300600600000c0b31021020001060b306806f00c00c00010606b0b10b31130b30001060fb06806f00c0fb0001060a00970ba0ee0a40a60f61060000a009709b0f60970001060a00eb0540f007907a0ba07010f07c0f20330ba0000ae0af0b20330330000eb0790f00f21080e31270f200006e0700c807000005408b0ba0880870d90ba0000f00eb0f20ca0d20d40ba1180ba]

theorem tm_904b : ∀ v, v < 24 → (Tm 0x904b).testBit v = true → v < 4 ∨ (7 ≤ v ∧ (0x904b : Nat).testBit (v - 7) = true) := by decide
theorem rm_904b : ∀ v, v < 24 → (Rm 0x904b).testBit v = true → 4 ≤ v ∧ ¬ (7 ≤ v ∧ (0x904b : Nat).testBit (v - 7) = true) := by decide
def desc_904b : descOK 0x904b d_0x904b_d3 d_0x904b_d4r d_0x904b_d4k d_0x904b_d5 d_0x904b_dg = true := by decide +kernel
def cert_904b : checkRef 12 12 4095 255 278 33 (fullMask d_0x904b_fmask d_0x904b_d3 d_0x904b_d4r d_0x904b_d4k d_0x904b_d5 d_0x904b_dg) (inputs4 d_0x904b_d3 d_0x904b_d4r d_0x904b_d4k d_0x904b_d5 d_0x904b_dg) d_0x904b_chunks = true := by
  decide +kernel

-- params: depth 12 tokBits 12 tokMask 4095 perChunkM1 255 steps 7 chainFuel 18 nfixed 1179
def d_0x4893_fmask : Nat := 0x220000000000044000000004980000002600000
def d_0x4893_d3 : List Nat := [0x44002,0x44004,0x44008]
def d_0x4893_d4r : List Nat := []
def d_0x4893_d4k : List Nat := []
def d_0x4893_d5 : List Nat := []
def d_0x4893_dg : List Nat := [0xe20098d,0xe20098b,0xe200987,0x1220098d,0x1220098b,0x12200987]
def d_0x4893_chunks : List Nat := [
0x900600500400b00f00701400600000701000c00700000700f00d00f00000800300200100a00e01001000000800300200100a00e00f00f00000701100e00e00000900600500400b00700800300200100a01201300d00c011011]

theorem tm_4893 : ∀ v, v < 24 → (Tm 0x4893).testBit v = true → v < 4 ∨ (7 ≤ v ∧ (0x4893 : Nat).testBit (v - 7) = true) := by decide
theorem rm_4893 : ∀ v, v < 24 → (Rm 0x4893).testBit v = true → 4 ≤ v ∧ ¬ (7 ≤ v ∧ (0x4893 : Nat).testBit (v - 7) = true) := by decide
def desc_4893 : descOK 0x4893 d_0x4893_d3 d_0x4893_d4r d_0x4893_d4k d_0x4893_d5 d_0x4893_dg = true := by decide +kernel
def cert_4893 : checkRef 12 12 4095 255 7 18 (fullMask d_0x4893_fmask d_0x4893_d3 d_0x4893_d4r d_0x4893_d4k d_0x4893_d5 d_0x4893_dg) (inputs4 d_0x4893_d3 d_0x4893_d4r d_0x4893_d4k d_0x4893_d5 d_0x4893_dg) d_0x4893_chunks = true := by
  decide +kernel


/-- The labelled Paley-17 gluing with three neighbours of the pivot inside `L` (part a). -/
theorem k3_main : ∀ G : SimpleGraph (Fin 24), G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
    (∀ v : Fin 24, G.Adj 0 v ↔ 1 ≤ v.val ∧ v.val ≤ 6) →
    (∀ i j : Fin 17, i < j →
      (G.Adj (Fin.natAdd 7 i) (Fin.natAdd 7 j) ↔
        (0xd18bd18ba3168c74634668da3d1d1a6b77 : Nat).testBit (j.val*(j.val-1)/2+i.val) = true)) →
    ∀ M : Finset (Fin 24), (∀ v ∈ M, 7 ≤ v.val) → M.card = 6 →
    (∀ S : Finset (Fin 24), (∀ v ∈ S, v.val < 4 ∨ v ∈ M) → ¬ G.IsNClique 3 S) →
    (∀ S : Finset (Fin 24), (∀ v ∈ S, 4 ≤ v.val ∧ v ∉ M) → ¬ Gᶜ.IsNClique 4 S) →
    (∀ v : Fin 24, (v.val < 4 ∨ v ∈ M) → ∀ S : Finset (Fin 24), (∀ w ∈ S, w.val < 4 ∨ w ∈ M) →
      v ∉ S → S.card = 7 → ∃ w ∈ S, G.Adj v w) →
    ¬ (∀ x ∈ M, ∃ y ∈ M, ∃ z ∈ M, y ≠ z ∧ G.Adj x y ∧ G.Adj x z) →
    False := by
  intro G hK hI h0 hblk M hM hc tri ind deg hsplit
  have H : Hyp G M := ⟨hK, hI, h0, hb_of G hblk, hM, hc, tri, ind, deg⟩
  obtain ⟨j, hj, G1, M1, H1, hrep1⟩ := orbit_step H hsplit
  obtain ⟨G2, M2, H2, hm2, s1, s2, s3, s4⟩ := sort_step H1
  have hrep : ∀ v : Fin 24, v ∈ M2 ↔ 7 ≤ v.val ∧ (repsK.getD j 0).testBit (v.val - 7) = true :=
    fun v => (hm2 v).trans (hrep1 v)
  interval_cases j
  · exact finish 0x85b tm_85b rm_85b H2 hrep ⟨s1, s2, s3, s4⟩ _ _ _ _ _ desc_85b cert_85b
  · exact finish 0x49b tm_49b rm_49b H2 hrep ⟨s1, s2, s3, s4⟩ _ _ _ _ _ desc_49b cert_49b
  · exact finish 0x409b tm_409b rm_409b H2 hrep ⟨s1, s2, s3, s4⟩ _ _ _ _ _ desc_409b cert_409b
  · exact finish 0x4cb tm_4cb rm_4cb H2 hrep ⟨s1, s2, s3, s4⟩ _ _ _ _ _ desc_4cb cert_4cb
  · exact finish 0x10cb tm_10cb rm_10cb H2 hrep ⟨s1, s2, s3, s4⟩ _ _ _ _ _ desc_10cb cert_10cb
  · exact finish 0x20cb tm_20cb rm_20cb H2 hrep ⟨s1, s2, s3, s4⟩ _ _ _ _ _ desc_20cb cert_20cb
  · exact finish 0x40cb tm_40cb rm_40cb H2 hrep ⟨s1, s2, s3, s4⟩ _ _ _ _ _ desc_40cb cert_40cb
  · exact finish 0x214b tm_214b rm_214b H2 hrep ⟨s1, s2, s3, s4⟩ _ _ _ _ _ desc_214b cert_214b
  · exact finish 0x814b tm_814b rm_814b H2 hrep ⟨s1, s2, s3, s4⟩ _ _ _ _ _ desc_814b cert_814b
  · exact finish 0x144b tm_144b rm_144b H2 hrep ⟨s1, s2, s3, s4⟩ _ _ _ _ _ desc_144b cert_144b
  · exact finish 0x844b tm_844b rm_844b H2 hrep ⟨s1, s2, s3, s4⟩ _ _ _ _ _ desc_844b cert_844b
  · exact finish 0x284b tm_284b rm_284b H2 hrep ⟨s1, s2, s3, s4⟩ _ _ _ _ _ desc_284b cert_284b
  · exact finish 0x904b tm_904b rm_904b H2 hrep ⟨s1, s2, s3, s4⟩ _ _ _ _ _ desc_904b cert_904b
  · exact finish 0x4893 tm_4893 rm_4893 H2 hrep ⟨s1, s2, s3, s4⟩ _ _ _ _ _ desc_4893 cert_4893

end P17Glue

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := P17Glue.k3_main
