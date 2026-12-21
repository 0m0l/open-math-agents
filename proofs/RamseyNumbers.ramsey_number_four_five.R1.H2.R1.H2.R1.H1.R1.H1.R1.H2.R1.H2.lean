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


/-- The orbit representatives of this part (triangle-free 6-subsets of the block, split value b). -/
def repsK : List Nat := [0xdb,0x45b,0x405b,0x805b,0x340b]

/-- Orbit table in 2 chunks by `mask % 2`; `(mask, k, j)`: the mask is the image of representative `j` under `x ↦ aff k x`. -/
def orbT0 : List (Nat × Nat × Nat) := [(438,1,0),(876,2,0),(1752,3,0),(3504,4,0),(7008,5,0),(14016,6,0),(28032,7,0),(56064,8,0),(112128,9,0),(110598,12,0),(98358,15,0),(41610,18,0),(83220,19,0),(70738,21,0),(20810,23,0),(41620,24,0),(83240,25,0),(70818,27,0),(21130,29,0),(42260,30,0),(84520,31,0),(75938,33,0),(25158,36,0),(50316,37,0),(100632,38,0),(18630,41,0),(37260,42,0),(74520,43,0),(35938,45,0),(71876,46,0),(25362,48,0),(50724,49,0),(101448,50,0),(99138,52,0),(6678,55,0),(13356,56,0),(26712,57,0),(53424,58,0),(106848,59,0),(68358,62,0),(11290,64,0),(22580,65,0),(45160,66,0),(90320,67,0),(2230,1,1),(4460,2,1),(8920,3,1),(17840,4,1),(35680,5,1),(71360,6,1),(23298,8,1),(46596,9,1),(93192,10,1),(110626,12,1),(98582,15,1),(8858,18,1),(17716,19,1),(35432,20,1),(70864,21,1),(21314,23,1),(42628,24,1),(85256,25,1),(78882,27,1),(53386,29,1),(106772,30,1),(67750,33,1),(17222,36,1),(34444,37,1),(68888,38,1),(13410,40,1),(26820,41,1),(53640,42,1),(107280,43,1),(71814,46,1),(25114,48,1),(50228,49,1),(100456,50,1),(107266,52,1),(71702,55,1),(24666,57,1),(49332,58,1),(98664,59,1),(2886,62,1),(5772,63,1),(11544,64,1),(23088,65,1),(46176,66,1),(92352,67,1),(3162,69,1),(6324,70,1),(12648,71,1),(25296,72,1),(50592,73,1),(101184,74,1),(23046,77,1),(46092,78,1),(92184,79,1),(106594,81,1),(66326,84,1),(22598,86,1),(45196,87,1),(90392,88,1),(99426,90,1),(8982,93,1),(17964,94,1),(35928,95,1),(71856,96,1),(25282,98,1),(50564,99,1),(101128,100,1),(103490,103,1),(41494,106,1),(82988,107,1),(69810,109,1),(17098,111,1),(34196,112,1),(68392,113,1),(11426,115,1),(22852,116,1),(45704,117,1),(91408,118,1),(107014,121,1),(69686,124,1),(16602,126,1),(33204,127,1),(66408,128,1),(3490,130,1),(6980,131,1),(13960,132,1),(27920,133,1),(55840,134,1),(111680,135,1),(32950,1,2),(65900,2,2),(1458,4,2),(2916,5,2),(5832,6,2),(11664,7,2),(23328,8,2),(46656,9,2),(93312,10,2),(111106,12,2),(102422,15,2),(12938,18,2),(25876,19,2),(51752,20,2),(103504,21,2),(41606,24,2),(83212,25,2),(70706,27,2),(20682,29,2),(41364,30,2),(82728,31,2),(68770,33,2),(17094,36,2),(34188,37,2),(68376,38,2),(11362,40,2),(22724,41,2),(45448,42,2),(90896,43,2),(101442,45,2),(25110,48,2),(50220,49,2),(100440,50,2),(101122,52,2),(22550,55,2),(45100,56,2),(90200,57,2),(98658,59,2),(2838,62,2),(5676,63,2),(11352,64,2),(22704,65,2),(45408,66,2),(90816,67,2),(3354,69,2),(6708,70,2),(13416,71,2),(26832,72,2),(53664,73,2),(107328,74,2),(72198,77,2),(26650,79,2),(53300,80,2),(106600,81,2),(66374,84,2),(26694,86,2),(53388,87,2),(106776,88,2),(67782,91,2),(8986,93,2),(17972,94,2),(35944,95,2),(71888,96,2),(25410,98,2),(50820,99,2),(101640,100,2),(70850,103,2),(21258,105,2),(42516,106,2),(85032,107,2),(77986,109,2),(49802,111,2),(99604,112,2),(10406,115,2),(20812,116,2),(41624,117,2),(83248,118,2),(106534,121,2),(65846,124,2),(1242,126,2),(2484,127,2),(4968,128,2),(9936,129,2),(19872,130,2),(39744,131,2),(79488,132,2),(55810,134,2),(111620,135,2),(65718,1,3),(730,3,3),(1460,4,3),(2920,5,3),(5840,6,3),(11680,7,3),(23360,8,3),(46720,9,3),(93440,10,3),(111618,12,3),(106518,15,3),(25226,18,3),(50452,19,3),(100904,20,3),(20806,23,3),(41612,24,3),(83224,25,3),(70754,27,3),(20874,29,3),(41748,30,3),(83496,31,3),(71842,33,3),(19014,36,3),(38028,37,3),(76056,38,3),(42082,40,3),(84164,41,3),(74514,43,3),(35914,45,3),(71828,46,3),(25170,48,3),(50340,49,3),(100680,50,3),(99078,52,3),(6198,55,3),(12396,56,3),(24792,57,3),(49584,58,3),(99168,59,3),(6918,62,3),(13836,63,3),(27672,64,3),(55344,65,3),(110688,66,3),(26646,1,4),(53292,2,4),(106584,3,4),(66246,6,4),(2842,8,4),(5684,9,4),(11368,10,4),(22736,11,4),(45472,12,4),(90944,13,4),(101634,15,4),(1434,18,4),(2868,19,4),(5736,20,4),(11472,21,4),(22944,22,4),(45888,23,4),(91776,24,4),(104962,26,4),(53270,29,4),(106540,30,4),(65894,33,4),(41126,35,4),(82252,36,4),(66866,38,4),(5322,40,4),(10644,41,4),(21288,42,4),(42576,43,4),(85152,44,4),(78466,46,4),(51722,48,4),(103444,49,4),(13066,52,4),(26132,53,4),(52264,54,4),(104528,55,4),(49798,58,4),(99596,59,4),(10342,62,4),(20684,63,4),(41368,64,4),(82736,65,4),(68802,67,4)]
def orbT1 : List (Nat × Nat × Nat) := [(219,0,0),(93185,10,0),(55299,11,0),(90125,13,0),(49179,14,0),(65645,16,0),(20805,17,0),(35369,20,0),(10405,22,0),(35409,26,0),(10565,28,0),(37969,32,0),(71825,34,0),(12579,35,0),(70193,39,0),(9315,40,0),(17969,44,0),(12681,47,0),(49569,51,0),(67205,53,0),(3339,54,0),(82625,60,0),(34179,61,0),(5645,63,0),(1115,0,1),(11649,7,1),(55313,11,1),(90181,13,1),(49291,14,1),(66093,16,1),(4429,17,1),(10657,22,1),(39441,26,1),(26693,28,1),(82473,31,1),(33875,32,1),(69841,34,1),(8611,35,1),(6705,39,1),(83489,44,1),(35907,45,1),(12557,47,1),(53633,51,1),(83461,53,1),(35851,54,1),(12333,56,1),(66257,60,1),(1443,61,1),(1581,68,1),(71297,75,1),(11523,76,1),(53297,80,1),(82117,82,1),(33163,83,1),(11299,85,1),(49713,89,1),(67781,91,1),(4491,92,1),(12641,97,1),(71185,101,1),(51745,102,1),(75909,104,1),(20747,105,1),(34905,108,1),(8549,110,1),(5713,114,1),(92289,119,1),(53507,120,1),(82957,122,1),(34843,123,1),(8301,125,1),(1745,129,1),(16475,0,2),(729,3,2),(55553,11,2),(91141,13,2),(51211,14,2),(73773,16,2),(6469,17,2),(75937,22,2),(20803,23,2),(35353,26,2),(10341,28,2),(34385,32,2),(69809,34,2),(8547,35,2),(5681,39,2),(50721,44,2),(71813,46,2),(12555,47,2),(50561,51,2),(71173,53,2),(11275,54,2),(49329,58,2),(66245,60,2),(1419,61,2),(1677,68,2),(83585,75,2),(36099,76,2),(13325,78,2),(82129,82,2),(33187,83,2),(13347,85,2),(82481,89,2),(33891,90,2),(4493,92,2),(12705,97,2),(72209,101,2),(35425,102,2),(10629,104,2),(38993,108,2),(24901,110,2),(68137,113,2),(5203,114,2),(92169,119,2),(53267,120,2),(81997,122,2),(32923,123,2),(621,125,2),(27905,133,2),(32859,0,3),(365,2,3),(55809,11,3),(92165,13,3),(53259,14,3),(81965,16,3),(12613,17,3),(70737,21,3),(10403,22,3),(35377,26,3),(10437,28,3),(35921,32,3),(70289,34,3),(9507,35,3),(21041,39,3),(37257,42,3),(17957,44,3),(12585,47,3),(49539,51,3),(67085,53,3),(3099,54,3),(67265,60,3),(3459,61,3),(90305,67,3),(13323,0,4),(82097,4,4),(33123,5,4),(1421,7,4),(50817,14,4),(72197,16,4),(717,17,4),(52481,25,4),(78853,27,4),(26635,28,4),(82009,31,4),(32947,32,4),(20563,34,4),(33433,37,4),(2661,39,4),(39233,45,4),(25861,47,4),(75817,50,4),(6533,51,4),(77985,56,4),(24899,57,4),(68121,60,4),(5171,61,4),(34401,66,4)]

def orbTab (r : Nat) : List (Nat × Nat × Nat) :=
  match r with
  | 0 => orbT0
  | 1 => orbT1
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
  match (orbTab (m % 2)).find? (fun e => e.1 == m) with
  | some e => decide (e.2.1 < 136) && decide (e.2.2 < 5) &&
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

def sideOK (l : List Nat) (m : Nat) : Bool := !(splitP l) || orbChk m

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
    (hsplit : (∀ x ∈ M, ∃ y ∈ M, ∃ z ∈ M, y ≠ z ∧ G.Adj x y ∧ G.Adj x z)) :
    ∃ k, ∃ hk : k < 136, ∃ j, j < 5 ∧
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
  have hspl : splitP [a0, a1, a2, a3, a4, a5] = true := by
    unfold splitP
    apply List.all_eq_true.mpr
    intro x hxl
    have lx : x < 17 := bit_lt x (hbits x hxl)
    let X : Fin 24 := ⟨7 + x, by omega⟩
    have hX7 : 7 ≤ X.val := by simp [X]
    have mX : X ∈ M := (mem_iff_bit H.hM X hX7).mpr (by simpa [X] using hbits x hxl)
    obtain ⟨y, hy, z, hz, hyz, axy, axz⟩ := hsplit X mX
    have hy7 := H.hM y hy
    have hz7 := H.hM z hz
    have yl : y.val - 7 ∈ [a0, a1, a2, a3, a4, a5] := hconv _ ((mem_iff_bit H.hM y hy7).mp hy)
    have zl : z.val - 7 ∈ [a0, a1, a2, a3, a4, a5] := hconv _ ((mem_iff_bit H.hM z hz7).mp hz)
    have pxy : pal x (y.val - 7) = true := by simpa [X] using (H.hb X y hX7 hy7).mp axy
    have pxz : pal x (z.val - 7) = true := by simpa [X] using (H.hb X z hX7 hz7).mp axz
    have hne : y.val - 7 ≠ z.val - 7 := by
      intro h
      exact hyz (Fin.ext (by omega))
    unfold nb2
    apply List.any_eq_true.mpr
    rcases lt_or_gt_of_ne hne with h | h
    · refine ⟨y.val - 7, yl, List.any_eq_true.mpr ⟨z.val - 7, zl, ?_⟩⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨h, pxy⟩, pxz⟩
    · refine ⟨z.val - 7, zl, List.any_eq_true.mpr ⟨y.val - 7, yl, ?_⟩⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨h, pxz⟩, pxy⟩
  have hside : orbChk (mk6 a0 a1 a2 a3 a4 a5) = true := by
    unfold sideOK at ho
    simp only [Bool.or_eq_true] at ho
    rcases ho with hs | hs
    · simp [hspl] at hs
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
    (hsplit : (∀ x ∈ M, ∃ y ∈ M, ∃ z ∈ M, y ≠ z ∧ G.Adj x y ∧ G.Adj x z)) :
    ∃ j, j < 5 ∧ ∃ G' M', Hyp G' M' ∧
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


-- params: depth 12 tokBits 12 tokMask 4095 perChunkM1 255 steps 2162 chainFuel 59 nfixed 1179
def d_0xdb_fmask : Nat := 0x8000000000000080800000000000000080008083b000000000000000000000000000000000000001000000000000000100010103e000000000000000000000000000000000000000000000000000000000008008c0000000000000000000000000000000000000000000000000000000000000008010ffffffffffffffffffffffffffffffffffff
def d_0xdb_d3 : List Nat := [0x7,0xb,0xd,0x182,0x882,0x4402,0x6002,0x184,0x884,0x504,0xc04,0x4404,0x2804,0x6004,0x188,0x888,0x508,0xc08,0x4408,0x2808,0x6008]
def d_0xdb_d4r : List Nat := [0x40070,0x100070,0x200070,0x41030,0x108030,0x208030,0x408030,0x90030,0x210030,0x410030,0x810030,0x120030,0x420030,0x240030,0x840030,0x480030,0x900030,0x48050,0x108050,0x208050,0x408050,0x210050,0x410050,0x810050,0x120050,0x420050,0x240050,0x840050,0x480050,0x9210,0x81210,0x801210,0x108210,0x208210,0x90210,0x210210,0x810210,0x900210,0x49010,0x409010,0x421010,0x821010,0x841010,0x481010,0x248010,0x490010,0x920010,0x80260,0x48060,0x108060,0x408060,0x210060,0x810060,0x120060,0x420060,0x820060,0x240060,0x840060,0x480060,0x9220,0x81220,0x801220,0x108220,0x208220,0x90220,0x210220,0x810220,0x900220,0x49020,0x409020,0x421020,0x821020,0x841020,0x481020,0x248020,0x490020,0x920020,0x9240,0x81240,0x801240,0x108240,0x208240,0x90240,0x210240,0x810240,0x900240,0x49040,0x409040,0x421040,0x821040,0x841040,0x481040,0x248040,0x490040,0x920040]
def d_0xdb_d4k : List Nat := [0x33,0x53,0x63,0x35,0x55,0x65,0x39,0x59,0x69,0x71,0x292,0x8092,0x10092,0x100092,0x800092,0x44012,0x220012,0xc0012,0x180012,0x880012,0x262,0xa022,0x44022,0x28022,0x88022,0x180022,0x1442,0x40442,0x800442,0xa042,0x44042,0x404042,0x28042,0x808042,0x30042,0x50042,0x220042,0x180042,0x600042,0xa00042,0x400282,0x18082,0x808082,0x110082,0x500082,0xc00082,0xc0402,0x15002,0x2a002,0x222002,0x602002,0x54002,0x444002,0x70002,0x2a0002,0x1c0002,0x380002,0xa80002,0x800094,0x2214,0x44014,0xc0014,0x324,0x1124,0x10124,0x800124,0x2224,0xa024,0x180024,0x2244,0x3044,0x5044,0xa044,0x44044,0x30044,0x220044,0x180044,0x400284,0x808084,0xc00084,0x30104,0x220104,0xa00104,0x22204,0x222004,0x54004,0x444004,0x70004,0xe0004,0x380004,0x800098,0x1118,0x800118,0x2218,0x40218,0x5018,0xa018,0xc018,0x44018,0x18018,0x88018,0x50018,0x110018,0x220018,0xc0018,0x180018,0x880018,0x500018,0xa00018,0x328,0x10128,0x800128,0xa28,0x2228,0x1428,0x80428,0x800428,0x8828,0x100828,0x3028,0x5028,0x201028,0xa028,0xc028,0x44028,0x404028,0x804028,0x18028,0x88028,0x808028,0x50028,0x110028,0x220028,0xc0028,0x180028,0x880028,0x500028,0xa00028,0xc00028,0x2248,0x400248,0x800448,0x3048,0x11048,0x201048,0xa048,0x402048,0x44048,0x404048,0x804048,0x18048,0x28048,0x88048,0x808048,0x50048,0x220048,0xc0048,0x440048,0x180048,0x880048,0x600048,0xa00048,0xc00048,0xc00088,0x30108,0x220108,0xa00108,0xc0408,0x880408,0x88808,0x180808,0x2a008,0x222008,0x602008,0x1c008,0x80c008,0x54008,0x444008,0xc04008,0xa8008,0x888008,0x70008,0x150008,0xe0008,0x2a0008,0x1c0008,0x540008,0x380008,0xa80008,0x700008,0xe00008,0x800070,0x2b0,0x8000b0,0x330,0x630,0xa30,0x2230,0x20230,0x40230,0x400230,0x1430,0x800430,0x1830,0x3030,0x5030,0x11030,0x101030,0x201030,0x44030,0x804030,0x18030,0x88030,0x808030,0xc0030,0x180030,0x880030,0xa00030,0xc00030,0x2d0,0x650,0xa50,0x2250,0x20250,0x40250,0x400250,0x1450,0x800450,0x1850,0x3050,0x5050,0x11050,0x101050,0x201050,0xc050,0x804050,0x28050,0x808050,0xc0050,0x880050,0x600050,0xa00050,0xc00050,0x390,0x800190,0xa90,0x400290,0x8890,0x18090,0x808090,0x110090,0x500090,0xc00090,0x710,0x20310,0x1510,0x800510,0x11110,0x201110,0x220110,0xa00110,0xe10,0x40610,0x2a10,0x22210,0x402210,0x60210,0x440210,0x1c10,0x5410,0x44410,0x804410,0xc0410,0x880410,0x101810,0x88810,0x7010,0x203010,0x15010,0x111010,0x301010,0xe010,0x406010,0x222010,0x602010,0x1c010,0x80c010,0x54010,0x444010,0xc04010,0x38010,0xa8010,0x888010,0x70010,0x150010,0xe0010,0x2a0010,0x1c0010,0xa80010,0x700010,0xe00010,0x2e0,0x360,0x800160,0x660,0xa60,0x2260,0x20260,0x40260,0x400260,0x1460,0x800460,0x8860,0x3060,0x5060,0x11060,0x101060,0x201060,0xa060,0xc060,0x804060,0x18060,0x88060,0x808060,0x220060,0x880060,0xa00060,0xc00060,0x3a0,0x101a0,0x8001a0,0xaa0,0x4002a0,0x88a0,0x180a0,0x8080a0,0x1100a0,0xc000a0,0x720,0x20320,0x1520,0x800520,0x11120,0x201120,0x30120,0x220120,0xa00120,0xe20,0x40620,0x2a20,0x22220,0x402220,0x60220,0x440220,0x5420,0x44420,0x804420,0xc0420,0x880420,0x3820,0x101820,0xa820,0x88820,0x180820,0x7020,0x203020,0x15020,0x111020,0x301020,0xe020,0x406020,0x2a020,0x602020,0x1c020,0x80c020,0x54020,0x444020,0xc04020,0x38020,0xa8020,0x888020,0x70020,0x150020,0xe0020,0x2a0020,0x1c0020,0x540020,0x380020,0xa80020,0x700020,0xe00020,0xac0,0x4002c0,0xc000c0,0x740,0x20340,0x1540,0x800540,0x11140,0x201140,0x30140,0x220140,0xa00140,0xe40,0x40640,0x2a40,0x22240,0x402240,0x60240,0x440240,0x1c40,0x5440,0x804440,0x880440,0x3840,0x101840,0xa840,0x88840,0x180840,0x7040,0x203040,0x15040,0x111040,0x301040,0xe040,0x2a040,0x222040,0x1c040,0x80c040,0x54040,0x444040,0xc04040,0x38040,0xa8040,0x888040,0x70040,0x150040,0xe0040,0x2a0040,0x1c0040,0x540040,0xa80040,0x700040,0xe00040]
def d_0xdb_d5 : List Nat := [0x80020e,0x80080e,0x916,0x4826,0x4906,0x801206,0x12406,0x13a,0x91a,0x10401a,0x92a,0x212a,0x1082a,0x20082a,0x94a,0x490a,0x4090a,0x40090a,0x8210a,0x10810a,0x920a,0x20420a,0x1240a,0x10240a,0x10840a,0x2480a,0x20480a,0x81080a,0x84080a,0x4900a,0x84100a,0x81200a,0x84200a,0x100132,0x100432,0x20832,0x952,0x100152,0x20852,0x4912,0x40912,0x400912,0x42112,0x102112,0x84112,0x104112,0x108112,0x408112,0x480112,0x12412,0x102412,0x208412,0x210412,0x410412,0x120412,0x24812,0x204812,0x210812,0x410812,0x810812,0x420812,0x820812,0x240812,0x92012,0x124012,0x962,0x2162,0x100162,0x20862,0x4922,0x40922,0x400922,0x42122,0x82122,0x102122,0x84122,0x104122,0x108122,0x12422,0x108422,0x410422,0x120422,0x24822,0x204822,0x210822,0x410822,0x810822,0x124022,0x4942,0x40942,0x400942,0x42142,0x82142,0x102142,0x84142,0x104142,0x408142,0x480142,0x12442,0x102442,0x902042,0x49c,0x4ac,0x40ac,0x400ac,0x4cc,0x81004c,0x248c,0x2048c,0x20048c,0x2108c,0x2408c,0x920c,0x41080c,0x81080c,0x42080c,0x82080c,0x84080c,0x4d4,0x2000d4,0x954,0x2494,0x20494,0x200494,0x24094,0x84094,0x4914,0x400914,0x408114,0x108414,0x408414,0x210414,0x410414,0x24814,0x204814,0x24a4,0x204a4,0x2004a4,0x410a4,0x820a4,0x240a4,0x840a4,0x2040a4,0x2400a4,0x4924,0x408124,0x108424,0x810824,0x820824,0x840824,0x204c4,0x2004c4,0x210c4,0x410c4,0x810c4,0x840c4,0x4944,0x40944,0x400944,0x408144,0x104244,0x204244,0x108444,0x204844,0x810844,0x820844,0x200b8,0x2000b8,0x2138,0x20838,0x4d8,0x20d8,0x10458,0x100458,0x2498,0x20498,0x200498,0x81098,0x42098,0x82098,0x24098,0x84098,0x204098,0x240098,0x4918,0x42118,0x82118,0x108118,0x480118,0x12418,0x102418,0x108418,0x208418,0x408418,0x210418,0x410418,0x120418,0x420418,0x24818,0x204818,0x210818,0x410818,0x810818,0x420818,0x820818,0x240818,0x840818,0x812018,0x842018,0x200e8,0x2000e8,0x24a8,0x204a8,0x2004a8,0x210a8,0x410a8,0x420a8,0x820a8,0x240a8,0x840a8,0x2040a8,0x2400a8,0x4928,0x40928,0x104128,0x48128,0x108128,0x408128,0x480128,0x108428,0x208428,0x408428,0x410428,0x24828,0x210828,0x410828,0x810828,0x420828,0x820828,0x840828,0x812028,0x842028,0x902028,0x124028,0x24c8,0x204c8,0x2004c8,0x210c8,0x410c8,0x420c8,0x820c8,0x240c8,0x840c8,0x2040c8,0x2400c8,0x4948,0x40948,0x400948,0x82148,0x102148,0x84148,0x104148,0x108148,0x408148,0x108448,0x208448,0x408448,0x120448,0x24848,0x204848,0x210848,0x810848,0x820848,0x840848,0x812048,0x902048,0x4f0,0x400870,0x24b0,0x204b0,0x2004b0,0x420b0,0x820b0,0x240b0,0x840b0,0x2040b0,0x2400b0,0x4930,0x40930,0x400930,0x42130,0x82130,0x102130,0x84130,0x104130,0x12430,0x102430,0x208430,0x420430,0x24830,0x204830,0x240830,0x24d0,0x204d0,0x2004d0,0x420d0,0x820d0,0x240d0,0x840d0,0x2040d0,0x4950,0x40950,0x400950,0x42150,0x82150,0x102150,0x84150,0x104150,0x108150,0x408150,0x12450,0x102450,0x408450,0x420450,0x24850,0x420850,0x240850,0x24e0,0x204e0,0x2004e0,0x210e0,0x420e0,0x820e0,0x240e0,0x840e0,0x2040e0,0x4960,0x40960,0x400960,0x42160,0x82160,0x102160,0x84160,0x104160,0x108160,0x12460,0x408460,0x840860,0x812060]
def d_0xdb_dg : List Nat := [0x3006c86,0x3006986,0x3006586,0x3004d86,0x3002d86,0x700640f,0x800680f,0xd00058f]
def d_0xdb_chunks : List Nat := [
0x2206f0720e70e700002203d0400e60e600005107b0860e50e500002707b0820e40e400002705e0650e30e300002704504c0e20e200001f05e0640e10e100001f0510570e00e000000d07b07e0df0df00000d0450480de0de00000d01f0220dd0dd0000760dc0dc0000840db0db0000670da0da0000740d90d90000590d80d80000820d70d70000730d60d60000650d50d50000720d40d40000640d30d30000570d20d20000400d10d10000860d00d00000760cf0cf0000840ce0ce0000670cd0cd0000740cc0cc0000590cb0cb0000820ca0ca0000730c90c90000650c80c800004c0c70c70000720c60c60000640c50c50000570c40c400003d0c30c300001c0bf0bf0000140be0be0000190bd0bd00000a0bc0bc0000050bb0bb0000070ba0ba0000010b90b900001c0b80b80000140b70b70000190b60b600000a0b50b50000050b40b40000070b30b30000010b20b200001c0b10b10000190b00b00000070af0af0000010ae0ae00008a08b0ad0ad00008908b0ac0ac00008908a0ab0ab,
0x4011611600005107b08611511500002707b08211402700002705e06511311300002704504c11211200001f05e06411111100001f05105711011000000d07b07e10f10f00000d04504810e10e00000d01f02210d10d00005908308610c10c00004c07307610b10b00004006406710a10a00004806f07610910900003d07e08410810800003307e08310710700003306f07410610600002206f07210510500002203d04010410400005107b08610310300002707b08210210200002705e06510110100002704504c10010000001f05e0640ff0ff00001f0510570fe0fe00000d07b07e0fd0fd00000d0450480fc0fc00000d01f0220fb0fb0000760fa0fa0000840f90f90000670f80f80000830f70f70000740f60f60000590f50f50000820f40f40000650f30f30000720f20f20000570f10f10000400f00f00000450ef0ef0000590830860ee0ee00004c0730760ed0ed0000400640670ec0ec00004806f0760eb0eb00003d07e0840ea0ea00003307e0830e90e900003306f0740e80e8000,
0x4f06a07714b14b00002504f05814a14a00001d07908114914900001d02502d14814800000206a06c14714700008714614600007814514500005b14414400006614314300004114214200003714114100008114014000003613f13f00007113e13e00003f13d13d00002313c13c00007c13b13b00003b13a13a00000e13913900005b13813800004b13713700003613613600003f13513500002313413400008513213200005b13113100004e13013000006612f12f00003f12e12e00007912d12d00004f12c12c00002512b12b00001d12a12a00000212912900008c08d08e12808e00008b08d08e12712700008b08c08e12612600008b08c08d12512500008a08d08e12412400008a08c08e12312300008a08c08d12212200008908d08e12112100008908c08e12012000008908c08d11f11f00005908308611e11e00004c07307611d11d00004006406711c11c00004806f07611b06f00003d07e08411a11a00003307e08311911900003306f07411811800002206f07211711700002203d,
0x1b17e17e00003a17d17d00001217c17c00007a17b17b00000c17a17a00007917917900005b06806917817800004204d04e17717700003704104217617600003f07107517517500002c03f04117417400003406206617317300001203003417217200005d07a08717117100002f05d06617017000002602f03716f16f00006a07908816e16e00001d07908116d16d00000206a06c16c16c00005b16b16b00006616a16a00003716916900003f16816800002316716700001b16616600001516516500001216416400005b16316300002316216200001216116100007a16016000002615f15f00000c15e15e00000315d15d00004e15c15c00003f15b15b00001215a15a00007915915900006808508715815800005b06806915715700004e05a05b15615600004d06606815515500003704104215415400003f07107515315300002c03f04115215200006207007815115100003406206615015000002303403614f14f00001b02a02c14e14e00003b04604e14d14d00006a07908814c14c000,
0x851be1be00005b1bd1bd0000751bc1bc00004e1bb1bb0000661ba1ba0000411b91b90000811b81b800004b1b71b70000361b61b600002d1b51b50000801b41b40000711b31b300003f1b21b20000701b11b10000231b01b00000611af1af00002a1ae1ae0000151ad1ad00007c1ac1ac00006c1ab1ab0000121aa1aa0000881a91a90000871a81a80000771a71a70000851a61a600005b1a51a500004e1a41a40000661a31a30000581a21a20000411a11a10000811a01a000004b19f19f00002d19e19e00008019d19d00007119c19c00003f19b19b00002419a19a00002319919900006119819800001b19719700001519619600005319519500002119419400007c19319300004619219200000e19119100001219019000000918f18f00007a18e18e00002618d18d00000318c18c00008718b18b00007718a18a00008518918900005b18818800004e18718700006618618600005818518500004118418400004b18318300002d18218200003f18118100002418018000002317f17f000,
0x801f11f100003f1f01f00000611ef1ef0000541ee1ee00002a1ed1ed00001b1ec1ec0000151eb1eb00000f1ea1ea00007c1e91e900000e1e81e800006c1e71e700003a1e61e60000301e51e50000121e41e40000091e31e30000061e21e20000031e11e10000791e01e00000021df1df0000780870881dd1dd0000690770781dc1dc0000680850871db1db00005b0680691da1da00005a0750771d91d900004e05a05b1d81d800004d0660681d71d700004204d04e1d61d600004105805a1d51d50000370410421d41d400004b0810851d31d300003604b04d1d21d20000710800881d11d100003f0710751d01d000002c03f0411cf1cf0000240800811ce1ce00002402c02d1cd1cd0000620700781cc1cc0000340620661cb1cb0000230340361ca1ca00004705305b1c91c900002104704b1c81c800004607c0851c71c700003b04604e1c61c600005d07a0871c51c500002f05d0661c41c400002602f0371c31c300006a0790881c21c20000881c11c10000871c01c00000781bf1bf000,
0x22700000901201422622600000603a03b22522500000600900a22422400005d07a08722322300002f05d06622222200000c05d06122122100000c02602a22022000000507a07c21f21f00000500c00e21e21e00000302f03021d21d00000300500621c21c00006a07908821b21b00004f06a07721a21a00002504f05821921900001d07908121821800001d02502d21721700000701d02121621600000206a06c21521500000200700921421400000107907a21321300000100200321221200008821121100008721021000007820f20f00008520e20e00004e20d20d00008120c20c00003620b20b00008020a20a00002420920900006120820800005420720700002a20620600001b20520500001520420400000f20320300007c20220200000e20120100006c20020000003a1ff1ff0000301fe1fe0000121fd1fd0000091fc1fc0000061fb1fb0000021fa1fa0000881f91f90000871f81f80000851f71f700005b1f61f600004e1f51f50000811f41f400004b1f31f300002d1f21f2000,
0x6c25425400003a25325300003025225200001225125100000925025000000624f24f00007a24e24e00000324d24d00000224c24c00007808708824b24b00006907707824a24a00006808508724924900004e05a05b24824800004d06606824724700004204d04e24624600004105805a24524500003704104224424400004b08108524324300003604b04d24224200002d03603724124100007108008824024000003f07107523f23f00002c03f04123e23e00002408008123d23d00002402c02d23c23c00006207007823b23b00003406206623a23a00001c07007123923900001c02302423823800005406106923723700002a05405823623600001b02a02c23523500001506106223423400001501b01c23323300002104704b23223200000f05305423123100004607c08523023000003b04604e22f22f00001907c08022e22e00001903b03f22d22d00000e01901b22c22c00000a00e00f22b22b00003a06c07522a22a00003003a04222922900001206c070228228000012030034227,
0x8528528500003b04604e28428400001907c08028328300001903b03f28228200000e01901b28128100003a06c07528028000003003a04227f27f00001206c07027e27e00001203003427d27d00000901201427c27c00000603a03b27b27b00000600900a27a27a00005d07a08727927900002f05d06627827800002602f03727727700000c05d06127627600000c02602a27527500000507a07c27427400000500c00e27327300000302f03027227200000300500627127100006a07908827027000002504f05826f04f00001d07908126e01d00001d02502d26d26d00000701d02126c26c00000206a06c26b26b00000200700926a26a00000107907a26900100000102502626826800000100200326726700008826626600008726526500008526426400006626326300008126226200004b26126100002d26026000008025f25f00002425e25e00002325d25d00006125c25c00005425b25b00002a25a25a00001b25925900001525825800002125725700007c25625600000e255255000,
0x2f00002602f0372af02600000c05d0612ae2ae00000c02602a2ad2ad00000507a07c2ac00500000500c00e2ab2ab00000302f0302aa2aa0000030050062a92a900006a0790882a82a800000206a06c2a70020000020070092a62a60000780870882a52a50000690770782a42a40000680850872a32a300005b0680692a22a200005a0750772a12a100004e05a05b2a02a000004d06606829f29f00004204d04e29e29e00004105805a29d29d00003704104229c29c00004b08108529b29b00003604b04d29a29a00002d03603729929900007108008829829800003f07107529729700002c03f04129629600002408008129529500002402c02d29429400006207007829329300002303403629229200001c07007129129100001c02302429029000005406106928f28f00002a05405828e28e00001b02a02c28d28d00001506106228c28c00001501b01c28b28b00004705305b28a28a00002104704b28928900001402102328828800000f05305428728700000f01401528628600004607c,
0x780870882da0870000690770782d90770000680850872d808500005a0750772d707500004e05a05b2d604e00004d0660682d506600004204d04e2d42d400004105805a2d32d30000370410422d22d200004b0810852d104b00003604b04d2d003600002d0360372cf02d0000710800882ce08000003f0710752cd2cd00002c03f0412cc02c0000240800812cb2cb00002402c02d2ca2ca0000340620662c92c90000230340362c82c800001c0230242c701c0000540610692c605400002a0540582c502a00001b02a02c2c42c40000150610622c301500001501b01c2c22c200004705305b2c104700002104704b2c02c00000140210232bf2bf00000f0530542be00f00000f0140152bd2bd00004607c0852bc04600001907c0802bb01900000e01901b2ba00e00000a00e00f2b92b900003a06c0752b82b800003003a0422b72b700001206c0702b62b60000120300342b52b50000090120142b42b400000603a03b2b32b300000600900a2b22b200005d07a0872b12b100002f05d0662b0,
0x3e30530500000806b06e30430400000803903c30330300000801701a3023020000323013010000503003000000082ff2ff0000322fe2fe0000522fd2fd0000502fc2fc0000ac03e07f0842fb2fb0000ac02b07f0822fa2fa0000ac03d07e0842f907e0000ac02203d0402f82f80000ac03c07d0842f72f70000ac02907d0822f62f60000ac01a0600632f52f50000ac01a0320352f42f40000ac0200520572f32f30000ac0130520552f22f20000ac01302802b2f12f10000ac01805e0632f02f00000ac00d01f0222ef2ef0000ac01e0500572ee2ee0000ac0110440492ed2ed0000ac00806b06e2ec2ec0000ac00803903c2eb2eb0000ac00801701a2ea2ea0000ac0082e92e90000ac0602e82e80000ac0292e72e70000ac0112e62e60000ac0082e52e50000ac0562e42e40000ac0082e32e30000ac2e22e20000ab01302802b2e12e10000ab00d07b07e2e007b0000ab00801701a2df2df0000ab01a2de2de0000ab0082dd2dd0000ab0ac0ad07d2dc2dc0000ab0ac0ad07b2db2db000,
0x8233133100002906e07333033000002906006532f32f00001a06006332e32e00001a03203532d32d00003105205932c32c00002806d07332b32b00002005205732a32a00001302802b32932900001e05005732832800001705005632732700001704404a32632600001105005532532500001104404932432400001103903e32332300000806b06e32232200000803903c32132100000801701a32032000003231f31f00005031e31e00001131d31d00000831c31c00003505605931b31b00002b04904c31a31a00003c06006731931900003207d08331831800003206e07431731700002907d08231631600002906e07331531500002906006531431400001a06006331331300001a03203531231200003105205931131100002806d07331031000002805f06530f30f00002005f06430e30e00001305205530d30d00001302802b30c30c00004406b07630b30b00001e06b07230a30a00001e05005730930900001705005630830800001704404a307307000011050055306306000011039,
0x35c35c00001e06b07235b35b00000806b06e35a35a00000801701a35935900001604304a35835800001602e03535735700000405c05f35635600000402e03135535500000401001335435400000835335300005c3523520000043513510000ad03c07d0843503500000ad03207d08334f34f0000ad03206e07434e34e0000ad02907d08234d34d0000ad02906e07334c34c0000ad00d01f02234b01f0000ad01602e03534a34a0000ad00b02e0333493490000ad00405c05f3483480000ad00402e0313473470000ad0040100133463460000ad0823453450000ad0043443440000ad0383433430000ad0163423420000ad0043413410000ad00434034000005507f08633f33f00001305205533e33e00001302802b33d33d00004406b07633c33c00001e06b07233b33b00001705005633a33a00001704404a33933900001105005533833800001104404933733700001103903e33633600000806b06e33533500000803903c33433400000801701a33333300003505605933233200002907d,
0x1001338938900005238838800002838738700001038638600000438538500003238438400001138338300005c38238200002e38138100003207d08338038000002907d08237f37f00001a06006337e37e00002005205737d37d00001805e06337c37c00001805105637b37b00001e06b07237a37a00000806b06e37937900000803903c37837800000801701a37737700001604304a37637600000b04304837537500000b03803d37437400000b02e03337337300000405c05f37237200000402e03137137100003c07d08437037000003207d08336f36f00002907d08236e36e00002005205736d36d00001e06b07236c36c00000801701a36b36b00003805c06736a36a00001605c06336936900001604304a36836800001602e03536736700001004304936636600000b03803d36536500000405c05f36436400000402e03136336300000401001336236200001a06006336136100001a03203536036000002806d07335f35f00002805f06535e35e00002006d07235d35d000020052057,
0x100430493b43b400001003803e3b33b300000b03803d3b23b200000b02e0333b13b100000405c05f3b03b000000402e0313af3af0000040100133ae3ae00005c3ad3ad00002e3ac3ac00003e07f0843ab3ab00002b07f0823aa3aa00003c07d0843a93a900003c0600673a83a800003207d0833a73a700003206e0743a63a600002907d0823a53a500002906e0733a43a40000290600653a33a300001a0600633a23a200001a0320353a13a100003106d0743a03a000003105205939f39f00002806d07339e39e00002805f06539d39d00002006d07239c39c00002005f06439b39b00002005205739a39a00001305205539939900001302802b39839800004406b07639739700001e05005739639600001104404939539500001103903e39439400000801701a39339300003805c06739239200001605c06339139100001604304a39039000001602e03538f38f00001004304938e38e00001003803e38d38d00000b04304838c38c00000405c05f38b38b00000402e03138a38a000004,
0x4404a3df3df0000110500553de3de0000110440493dd3dd00000806b06e3dc3dc00000803903c3db3db00000801701a3da3da00003805c0673d93d900001605c0633d83d800001604304a3d73d700001602e0353d63d60000100430493d53d500001003803e3d43d400000b03803d3d303d00000b02e0333d23d200000405c05f3d13d100000402e0313d03d00000040100133cf3cf0000350560593ce3ce00005507f0863cd3cd00003e07f0843cc3cc00002b07f0823cb3cb00003c07d0843ca3ca00003207d0833c93c900003206e0743c83c800002907d0823c73c700002906e0733c63c60000290600653c53c500001a0320353c43c400002806d0733c33c300002006d0723c23c200002005f0643c13c10000200520573c03c000004406b0763bf07600001e06b0723be3be00001e0500573bd3bd00001e0390403bc3bc0000170500563bb3bb00000803903c3ba3ba00000801701a3b93b900003805c0673b83b800001605c0633b73b700001604304a3b63b600001602e0353b53b5,
0x402e03140a40a00000401001340940900003c06006740840800001a06006340740700001a03203540640600003106d07440540500002005f06440440400001305205540340300001302802b40240200001705005640140100001704404a4004000000110500553ff3ff0000110440493fe3fe00001103903e3fd3fd00000806b06e3fc3fc00000803903c3fb3fb00000801701a3fa3fa00003805c0673f93f900001605c0633f83f800001604304a3f73f700001602e0353f63f60000100430493f53f500001003803e3f43f400000405c05f3f33f300000402e0313f23f20000040100133f13f100006e3f03f00000043ef3ef00005507f0863ee08600002b07f0823ed3ed00003c07d0843ec3ec00003207d0833eb08300002907d0823ea3ea0000290600653e906500001a0600633e83e800001a0320353e73e70000310520593e63e600002006d0723e53e500002005f0643e43e40000200520573e33e300001e06b0723e23e200001e0500573e13e10000170500563e03e0000017,
0x6d07243506d00001302802b43443400001e05005743305700001705005643205600001704404a43143100001105005543043000001104404942f42f00001103903e42e03e00000806b06e42d06e00000803903c42c42c00000801701a42b42b00001605c06342a05c00001604304a42942900001602e03542802e00001004304942742700001003803e42642600000b02e03342503300000405c05f42405f00000402e03142342300000401001342242200003c06006742106700003206e07442042000001a03203541f41f00003106d07441e41e00002006d07241d41d00001305205541c41c00001302802b41b41b00001e06b07241a41a00001e05005741941900001705005641841800001704404a41741700001105005541641600001104404941541500001103903e41441400000806b06e41341300000803903c41241200000801701a41141100001605c06341041000001604304a40f40f00001602e03540e40e00001004304940d40d00001003803e40c40c00000405c05f40b40b,
0x7625a2b610e22f0001891c71d339b3dd0003dd0b90bb0763b63b40bf07600012512739b3a03d51ca0760000761273dd3df0bf3dd0001a81c51db0761b80002500a60900000102832950900ff10510a28d10b19d19d00021823d24320c40f20c0000e70c61f11f70ed2362200e01e60ec41708e05f0f320220610e2b21b819d18b1c51db39719d0000ba0bd19d1ce3c119d0003d83e80ba0ba0001261ac1b839c1b80001c11c21d11dd3d80080000050a105f24e09000009701d1e02180c61e000005c0102232490eb0ed2352620174170a124e01000008e20c0c601700011111c2b843f0000d321823d0110100000e10ec2290101de0d32620ff10a1e60d30000c60cc29929b10b0100004103f808e01100021121b24024b4102110002662702982a505c01300009101001101343f09100009000801101743e43e00008f00401001643d0160000ac0ad43c43c0000ac0ad43b43b0000ac0ad43a43a0000ac0ad4394390000ac0ad43843800002b07f08243707f00003c07d08443603c000020,
0x3d50bf43d0000ff10a0170c61e61be00026229b4291a90000d40d902d24600005c0d301726211111c1ff0d40d30000dc0eb0ed20617900004604b08511111711c2d404e0d627029805c2640171f90ba3e41c21792640001790fc1002750a10a21790002802462132180e70d420e0ed2362350e04001ff2710cd18b1dd0b91793971790001dd0bd3b03d11271dd0003d83b61271dd0001a91c21d11dd3b71c20001be1c71d31db3e43e400018b1c539718b0001f41de0d40ba0002462490eb0ed3f72352460000110cd22d23e40b0ed20e2460001f921b24024b3f81f90000ff10a2800170001e00d626429b0f20d600010910b28e27528d0d60d60000971e021b1e00002792a32a510910b28f28d07604b08511711c2d404e0d60971e021b19d0000a105625a1b821b24024b41008e20e3f70d60001b80d40d90d62411b800008e20e0cf1b800006f11d0fa25a0760002a808008701321143f04b1e000820c0e719d2792a30a110910b28c28d4292620c61f81ed0ec0ed22f2461b83dd0170d5,
0x1be2950d300024b0ad1b800011111c19d21b24024b0112952981c701100005c0110110001792432490d40e10ec1ff19d00010910b07626400004604b2641173e411111c2c42d404e3973970002792a32a519d0a110910b0192cb28c28f28d0761170852c22c43e411c02b2d404e1a84301b81b421b24024b3d10ad0bd1d33911251b40003b63b40bf02b0001b41273b61b400025f2980171f91c229b39739700039705f27402b20e23024341d3970000eb0ed2352362204001f41e90d40e01ff0ec18b02b1b41263b61a019339c02b0003ad3d119302b0000ba1d30e70d420520e3f70ed2132194000e024e2741ff0ec18b0ac0bb0bd3973b61261a03e23970003b03d11270ac00021823d2433f71d300025f1c729b10910b28e2990f51b821b24024b3f80ad1f425f0000ff10a0f22531c700025f2950f225f0002701e01e00002302432491f74044040001a61c71d31db3c13c10001261271c03821c00000e10ec22a0ad0001db3dd00400043d08f1c008f00043d1273b73b40bf08f0003d7,
0x9321b24024b1b824320c40f11041d1e922822a2832952980ff10a1050f21c726427f2962a028b1de3f10c820221f2062410983ff0900b93813973cf0be0bf3da3821a43e71d738f18534f34d0b30b50b734436212441d00009336c0940b417136434412434f00009339218534f1d23e735016a36c3e700036c0b236c0003e33e518a34f0003e734d16a0b33500001851823e318500016d16e36c37a12436c00034f35034d17634d0000930940b434734834416a16a0000933823b03820000bb0bc1c63db3970000931d71da3af0bb0bd3e03820000931261273823811d738100009343d12612738c3821af0b90000b90930b209243e0ae0930001b43971b40003972b108506f11d0150542c41c039700008f21b24024b1b824320c40f1e92832952980f22641de3c11c043d1c00001f93f81f408e0f21e90000e30de20641d0001792302432490040e70e10ec2291be24629529b2061a942926411008f0ba27e0c80fc0a227508f00039706f11d2c401120c1b81792490e10ec0d33970000d3,
0x28030e21321412d0160ae0af14930a31012702b1af1c61c819d0000933b83b21af1af00009343d1d50bb0bd1c63972ea2eb2500b015215340731012e3100000933a40bf43b1c82f71462f61c33b51a218d19e1d53e31d500014a15214830933a1201460000931591da3b739b39d19e33b00039a39f1d21590001871d61d839f1c80000934383d41cf1d01873a43a40000930bc0be30a2743ae12743d3d41c81c918739a30a0000930b20b30920ae0af43e0bb35b1492dc0be30a2743ae12743d3d41c81c918739a12d0000931d53cf1273993ae23327a3fa30a00014914c12d30a1490002560a51d50000931261273983993b31d539900016d16e15935b35b0000933f83f323325627427a1733540b20b30920ae0af43e0bb3cf0be30e2dc16d16e37a12312435d36b0b630e00014914c33b12012114630e3200b030e0000930160ae0af35435400009312738102b17300009343d3540bb0bc0bd1c63e02ea2eb3b91a71532ec3540000933cf0be0bf43b0940b4344123354355356173354000,
0xd60000930d311d04604b08511111c2d404e0d629801705c1f929b0ba1d30e70d420e0ed2352362204003f70e024e2742141ff0ec23441d3b22b412d0ac1953953af3d01274000001c41cb1d73953950000931263d01861c41cb1d70110cb40643c3b41941953e11950000bb0bc0bd30e3da12612d00009312d3b21273101dd3e60bd30e3d61863b20000933b20bd30e3b73b51863b20000930ac3af1861c41cb1d73953b200027229910041d0000bb0bc0bd39330e00001119d31012612730a0bb0bc0bd39312d0000930ac3ae1d70be0bf3a130a0000932463d13e63100000930bb0bd3e03d81da2460000931dd02b1273e60bb0bd3d61cb0bc43919d0000933d03cf1cb3e60001bb1c61d61d83e61bb0002882924060110002ad02a0d30d30000d304b08511c2d40d629801705c1f929b0ba1d30e70d420e2060ed0d300019d01120c1b81792490e10ec0d30d300001519d19d00009341d1792302432490e70e10ec2292481be24629529b2061a94292641100ba19d0c825a2990fc0cb27e,
0x2cb01311c3f70003f70131132b52aa1861860001862971860000d31080f82932a427643018600008508711d0130002702982a50a00170f829b0854290d30000272aa2970f92702982a50a00170f829b0664293f70002802972a13b20fe0562a529b1010fc2752970003f70d301141d41d00001311a02705411c03611d00241d2973b22702a505c41d00041d0f82a541d00024e2a80870133b210818601300002a02d11601100024e08743f1130f82c82aa29327603e1860000d611d05404b11c24e0002d40752d211d0d300011a0f905402a2b711341d0002802a11033b200019511a2c40540272b711c03611d0023f70f92802a11033f70002702a53f73f70002cb0800d62c405411d11c04e19500011a00e3f73f700010f11a2b711a0002c405402705f2b72aa2740f80a22803f700011911e00e2c22c44230272740a10a227e28042742604e1f900039c39a1a70ba00009343a3930be39300009343809517200035936b1223590000930940b43463470b717209509609500011706f04b,
0x29c10c2902150973f80a023d22c3f327b2740ff0a10a210d20911504b1a929000010f02711502a1150002ca2cb2090d72090000ed29124301728027029b0fc0a02750a10a210d2902ca2cb02729000011011110d05410d00022a2480ed0d300029004b03611e02e1192072600d72900004311a926002711d0a22542900000ed2422480cc0cd29c29100028b29029110528b0001860e10e320c0df0e52361860002a820c0df0e52371860000e00dd2372a80000ec2232343fd2d20000930bc0bd3a138f2142460000bb0bd2463df3df00041041f2142d400028e28d2750561dd00041d1dd41d0001dd2b71dd0002d42b72d21122b700018602d02611c1161102c92c42970f02a80d31081dd0a042627e10210328e1dd00026d26b1021dd0002a10f90a02702a80001863f711a02700e2c22aa2a806611d0022a11860001dd2802a13b20fe2702a529b0a21010fc2752a10000f92702a542601727e29b0a21010fc2751dd00011c03611d0022a80f90f82a52a80002803b22702a50a205f2742a8,
0x2c429743d3dd16d16d00016d0a524f16d0000933972032504072331a71c83cf0b60be0bf1cb1da1cc43b3c43e319e35e0b20b334d16d16e37a34c34e16916d0000930940b434734417016f12335e35e0000930bb0bc0bd1c63e03ba1a735d0160ae0af2ea2eb2ec1531a70000b209243e0ae35d0000931c83cf3b80be0bf43b16a3540b20b33e51d219e34d16d16e37a12412336b35d0b60b60003e33e51a73e50000932132dc01616a0ae0af1491c32f72f614616a0000b20b309235b0ae0af1492dc2dc0001db3dd3dd00009312702b1af1c61c829700009343d3973cf1c80be3ec39700029d27b0cb21d2294010ec22c2423f30ed21529d0001a91b40d61110cd28027b2640a508511c05f25311000022a2290ed0ee2430d44002c41ff3f711100008743f1b40000930d61b440040000004b2cb1a91a900010c10728e27000010a0c529629d29c27b0cb24221d0ed40121522c3f329100010d11504b2cb11210e02d02a02701710525a1dd10f00029929426002e0270000d30ec0cd29629d,
0x2f61462f70000931da1d83b72f71a21462f61a20000930863d41d80860000be1c908635a00009311e1190d905400f02a1ff11d11c30a3963da37f3e83ae18e18c18d15f0b20b309235b0ae0af14937912335a2dd16c1292db16c0003773783791753790000930940b436316012415f34515f0000930be0bf3e83d61cb3e800009335d0160ae43e0b443b0be3460b736316012415f37f37f00036336417036300009343b43c0bf43b0000bb0bc0bd3da3da00009312712602b1bd1b71593960bb39600009300e20536512712602b30a30e30a00041d02e1f91f90000a110f0a229129929427029b11029d0cd22a2252290ed0ee0cb0cc24328e27e16d16d00016d2542b82b642616d00009316d2a111e1190d905400f02a1ff0f811d16936512712617302b2131bd1b71593960bb16d0003650bb0bc3dc3db1c23ea0831d43650000933d13d03e61cb1c435d0160ae43e0b43443461240b81653653683671773650000a524f16900002d03611d2a10000931170d41ff11c05401511e2a106611d,
0x3b63b60000933b53b50000933b43b40000933b33b30000933b13b10000933b03b00000933af3af0000933ae3ae0000933ad3ad0000933ac3ac00009339239200009339139100009339039000009338f38f00009338e38e00009338d38d00009338c38c00009338b38b00009338a38a00009338938900009338638600009338538500009334a34a0000933493490000933483480000933473470000933463460000933433430000933423420000933413410000933403400000c80332772770001a929027727700016d21522a3f90ea2962403f81a90000e70ed0e824216d00009726d2682122142150ff0173fc26a0330000a027727700016d27727527010629827401729b0fc28027e0cd22a2252290ed3f30ee0cb2132142180332770001a92ae03303300003310d11510e04b0330002aa24d0330330002ad2ae2ab11305f24d2ae00010f2f71a91b41171111a90000931f925416c2b72b511a2a10d411c05429706611d2c443d00435a2dc0160ae0af1490860bf1a23e00bb3821c818d2f7,
0x21824309709840d4170a222623408009c11909d0a50a60a740b2631e61eb03e0aa2592630003f33f23ef2632630002360d32480000d92b72a111c0d40660dc2482430ee0d40002b72b80d03fd22a2290d91a90002272280d90d000022a22929f24500010b2a50ce0d00ca2450ca0002202210e30e30003d63d81cb03300039138f1a302b00042643042704e11a0000aa1190d60800aa00026525c11926500010d11504b2cb10e11243125a4200002b42b62b51fd4202b50003e63d13e600011911a1190003f43fd2123fd0002700cc2a529f0000ee2431042700cc2a52a200029c2991040c428e10400029328c1092930002a329f2a210c2a300009302b0930000930ac0ac00009343d43d00009309609600009309409400009301601600009343a43a0000934394390000934384380000933d93d90000933d83d80000933d73d70000933d63d60000933d53d50000933d43d400009303d03d0000933d23d20000933d13d10000933d03d00000933cf3cf0000933b83b80000933b73b7000093,
0x21b0000e50e42360e500010b27528d27042f43128c0800f811927b00e05f0971e021a2150e521a0000e811111100011710910b0a227527d42f1170001060cc0a211110b2f727528d27042f43128c0800f811927b00e05f1e01df0e41110002a30f80f32842752701ed29b0ed4040e41df05f0a51110000971df1df00010910b1ed2f70002a329e0f811700029008e0a22542520cc24400024422220b1fe2a820b00024420b1fe0e12440000da0d524424400022224723a4152220000e80e924b1b80da24322a0de2ad0001ef1ed0d50ff0000ff2a328f2761000fe0a226d0a20000ff10127526d0a20ff0003ef2a32900ff0fd29b2900002542521062900001090fc2543ef0003b73b51cb40d00030e40d3873cf0be0bf43b3a11c33870001271b61b31bf3b740d0003a039c1b61b60001250931873b83b31cc1cb0be3c833b0000900aa28910b1ed0ed3931250931873b83b31cb0bf3b539300030e3930bf3cf3ae12739300039333b0931273873cf1c30be3a139300009c09d0a60aa0a7000,
0xee2a33882432492301f70ec1be28931109840b1693880000af0920ae2141493313023040b00b114b15331130933613f3110000920af0af0000920ae0ae00009201609200011f12b33133100030432211f0960000ed2352202362f71ed4174152a30802262341e41190da25900e2251e626340b10a29b28910c25b3881250960e02713ae3880003ae0bb0bd43a3ae00030e1b31273883cf3d11dc1cb3a03880000e03cf1b61b33b73b543a1c41b30001250e03b317d1843cb4390bd1d01ce3c63001c52e60940b43463480b70b817009636015a0960000b20b30923590ae0af0b82ed0910b12e600035d0160ae0af2ed0b00b13002f11d814a1482f330000030232011f2ed0000b00b12ed2f12e613812b1213003000003b71c543a43900043a4390bc43a0000bf40d0e00001110e30e521a0e22360e021709709809a09a0002432490e121a0000de0dd0e924311100041d1171060a211121a2a30f80f328427527029b1e021b0de0e940411700020022a21522840c1e00000e30e521b1e009a,
0x41841641900e2592261e438733f1252710e03ae3870002352361ed0ee11611d1120020a229e09a1e029e0000a209a1df0572f72a329e29e00030529a29e10a29e00041d25405700002d0111162062c441811600001311d1121190773053050003050570982180d220808e0ec0f41be29b30500005708e4184164192592261e42170a71690570000f429b10a0572a00570000920ae0af07f20808e3110f409828529b1f70a542210a28b27c1eb2a01e605633f22b30814b32211f30b1561573050b14340be0bf0e02ea2f51251c438f30500020b12638e38938d1c64340003cf3d53d41c620b0003080b00b130d33e1203080000ae32730811f3080000b00b113e33e13e0000af0ae0922ed0960b114c14b13e33f33f00041841600e2262341e431120b07f43428507f0002590a720b0002180ec1be22529b2893113110000980a71e82250904120a700011c0362a102d2c81120022aa20b1172900a225425209a1e00e82440cc1df13f2203881170000ed0d52372490ee13f0002352362f71ed,
0x112a02841f510c0a61f727533038712030430314c3183161542840000540771190d60540000ae0af0f12a120913e12011f3380b133232e1502090000af0ae30430213e13e00010a29b10c0f91ee0130870ee02d01106f2492301eb2c401100027b2730f01190f900f28526443133f20543100001308702d01106f0f02c40f000042742642228411600027c27a4221340000af0ae0f02722711064221dd1eb10b09e3871203041510d31f60ec0f11f31eb0000ae0af0920ee3062181513093141481510000920af0ae0960a614b27b3874260f012028b27d1e44290561061f31ee30930630d1343200f000009809c09d0a609d00010d11202d4190000a52b910e09f00033021509809c09e09f09e0000ae33833a0b13870000920ae0af14b14a30433011f3300000b00b130d33e12030d00001311d1121190770571e00ed2432492300ec1e638710b27528d20325c2521be3932030001dd42627c1eb33f42c41620320300008e1694184162261e433f39327a3930002a31f71be0f929a28908e,
0x1190d60870d600009709d2443f909d0003f92212230e93f90002a329342724406f2102440001e02442440002773f322027b0e83f922a3f90002a32642802a541d10825c2100001df08e41d13411628b27d1e410628c0111e121221c0a627b10a1f50be0bf0e01251961411e011d06f2642c42850560f92100ad1f331b19239038c2401ee0ee14100038a38b1cb31b0002102080e92100000ae0af0e82202211f731b4293870562851201ee0f930d0131412ea2f40bb1cb38b14100020b1263891f50003890bb0bd43a3890000af14314131414100031b10b2850f90130872c406f31b0000af0ae28e27028526408711920543124830d32011f31331b31715033831b0000920ae0af14b14a32231511f1f70000ae28412011f31e4310000ae0af3193173380b11503122840000af1451433173170000af31431931315231900001109809d0a61e20110002150e829e0ed0110110002840110110000112750a61e843101100010b3300112a01f510c29b1f70ee2092370ec0110000ae0920af429,
0x23409d00022a1e60cc41400040c41421240c00022922721d4140c50000ae0af0c51df1e60ec4060e809d2162122184140ee0db2331e41ee0131162c425a2503303871213a10be0bf3a21251413b02e80bb1432ea32c0b009d0001cc1cb3c81410003ae20b1273a10000be0bf3a13a21cb3a200040c1e41160901e109809d00021522840c4060000c52770cc21722a22840c0c50001fe1fc06f14140638c2a327719201710a0c527f2a021723c0cc0cb09722a1e023609d0e938c00029a29b10c2a00cd22a0e80cc20605711d19200038c01d27724401110b2800570cd11d22a2060e838c00027029901100029327625c42f01d00038c24427929325c42f38c00001710a26427f1e00cc24400001d29524427738c26410b1e02990cc38c00028041d0cd25023e40738c0000fb10926b28041d2440cd10a10825225027723e2954064060002a30fc29a29b1070fb0000171050fc0000a20fd0a20000fd0fc0fb29b0fd00014121009d0cd3f821f27b28b09842209009d0002080e80e924b06f000,
0x29a28929b27010c2a01ba22535714300040640c0e80cc23429e0ec0ed1f31ba00022a0d40e80cc0871ee1df0f90ee41c2262332341e43573570003570ed29e35700029e22029e0001f30d202d3cc1e81050d707f1e10a62813570e01ba20b35700007f20307f0000ae2712813930e03b72120bd1cf3cb17b35d43e0b43463480b70b817117035736f1223570000ae1bf1ba3c80bc0be3af2712813933b52121cf3cb17b35d43e0b43463470b81703563691221ba0003a23ae20b2712813932120d71bf1ba1b62460d70003b738b0bd0d70001bf1ba3a633b0001251273a23d51e80003b33b80be1411050000041c83cc0be3a23ca1253cc00020b3cc1273cc00026410b0871e027528d28e26d2990e80cc2f70ed10527b27a1e814325a41b0d72262332341e42430ec24833b3a220b1270933b31c81430001c81c61c80004260561e42c441b1430000900a61341050000fb1091090002a321001d05710921000009d2a321001d05710509d0000fc01710a27f27b09d09d00009d41440640c0e8,
0x573a111d27a2712c43203331213130000af0ae1093b122a2250e824841c2262332344071df29e1e41163a127a2711f732011f1213123133381503130000cc40725226c1344070000b00b11ae1093b122a2250e824841c22623323433e0cc40725226c13433e0000af0ae1df29e1e41e61163a127a2711f733e12132232115333e00040640c0e82262344120ec21221c2200973f90ed1f32432640db0873b100026b28027e41d0573a12521272a111d1ba27a3b32c440640c0d10e80dc2262332342434080ee1f33ce0931d81c61d62f23b11ae1ae0002a62b20a21af2a600038c0c51af1af00009d2101af1af00014326b28027e41d0572522502a111d2c41ba40640c0d10e80dc2262332342434080ee1f33ce23610829515520b3a11272711af0933191d81c61d62f23b11ae1af00029e1ee10c2951553a13ce2713193ce0000e03a212515500020b1270933b31d81c61d62f23ce1cf3ce0000af0ae32011f1213193123391553190000920b00b12f12f214a2f200022a0d41ba000109143,
0x2051f53a01dd2121bf1ab3303871203043033171471532f01ab00038f2122e62753302842093871202840003983aa21c22c18e33f42b3aa0001cf1c338d3ab09521218e1d12e63a022c09500033b4383a83a31cf33b0000be0bf40d1253a22e320505618e3a73a51c33a50002a106d06d0000ae0af3a222c2051dd42b1e12e309e1203872e30000ae1e801710a27f27b41440640c0e80cc2262332341df1e44120ec1163a121221c3a212517f3cc0bb35d43e0b436312212435117f0003b03c21cc3cc0000920ae0af40728b2952944081093b110b28122a2251ba29a2890e80cc08741403c2481df29e1ec2590ee41c4180ed2262341e12431f73cc3871213223211453a13a21e81471530be0bf17c1412f01e800028041d0571082522a11ba10c0d140640c2870e80dc2262344082431ee0ee40800031340740700040726b28041d0572521ba40640c0e82262332340cd1554070003b122a2250e824841c2262332344071df1551e425211640700020b3133130000ae0af33e31326b27e41d,
0x23741602d00022a40617f0002202362354181160001df17f22a1ba1e60e808705710a2481090ee29e0ed2430d202d1161691e141620323302d0000f91dd29b10b11600040c2261e44121e11690a542627b17f0001fe0c51fe00017f06f3ec3ec0003ec3c11df08e41d13411610928b27d1e44312151e006e1e10983ec0000e829e0ed09e0871f610b42927528e20542c1e60ec2321f743143100029b10c0f92a01f60000af0ae11d26406e2c429b1f31e127510c0ec0981f622521409e38712030415109e0002771923c12800570cd11d22a2060e83c100026410b1e02990cc3c10000fc01710a27f27b4140ec1ab2442770cc2a023c2171e010c0cb0973f311d06d2363f621c2242c40e928b12d4002433a10b90be3c13813ec3821a43ec0001df08e42213428b1e406d0871e00e829e0ed2432320ee1ee10c3a520b1261720bb1ab3b03af1c41ab0000ae35d43e43a0b43630bd1223460b70b81721cf39822c36136017017200038d3942121720000af0ae0920bb33b3aa1c309517228422c,
0x1d2642802a510801d00028027e42611700022922721d0c52c94190002c90e60ec2082c90002412420ed2150970981fe02f27720824b0ea2c90002a32933fe02f00006608e1e51e70f61fe0002770c72a32b70002b706606600011702f0662c94190540d61fe0660001fe0991fe0000992a80990000dd0e521a0e22a82412a80000e12a82a80000de0dd2420dd00009726721321300009b0e32130df2130000a20a00a30a20000a32680011020a300009a1110a20e30a00a30970990990002a61fe24c1fe00024c0a20a00a309709921224c00021024c24c0003f30a000209726a26b24c1df2152141fa3f024c0003ec00e02d06f1fb3c122a2151e00972a10f20cd3f327b3f300008e1e70fa0f228906e1e10980f20000e83c11df08e41d10929e1dd0ed10b0f110a42629a28928b1e44313c10000ae0920af27b1e62a00a50ec1e12432321f30980ee0f12a112c38712030430331714c3143181540f10000920af0ae14b12c30412c0003c101710a0cc27f3c100002d17f0e8116277221234,
0x38638600006622921d41625f0ec0c22412420ed2150973f51e51e71060f610b25a1060002e622921d41625f0ec0c22412422c42770ed1df2150a041040b23d22c0ea2e600024723724a0eb25f0000d50ec2410c20000664091ba0d90d802c21524a0970d50ec0a023623c40b0e921c2242430982e60c20cd2532e60000660af0ae1e71e210925f1c705f09001125910b29a28910c1552ed0aa2e60b10910b70b83590b436312212416235837d1632e600006611d02a2c42224091ba0d90d82b30da24a42600022921d2224150ec2422220000660540d611e0150130850872c401d4262b31f322922721d2c94152222420ec1f30004091ff06f0ec0dd1df08e0a041927e1e70174271791f31f30000662640f627f29a10a4190000661ba0d90d80d021524a0970ec0a040e40923d22c0e94090004194264260000664261ba0d92154060970a042600006f4262772060e822a0ad0dd4260000661df08e0a01170f627d27f4264260002770cd20621727f2800e90972640a02a040010c0dd0002a3,
0x332e116814815214e2ef28833613316800043a3460bd37100006637137217037200027c2860fd27c0002a32932930000af0ae32110a2882880000a209916927b1f30ac3250000bb0ac3af1c40ac0000ae3243233251563240002a326110a2610000a10a40a40001cb1ca3e23e20000663e208043f2cd11911e2ca3d900f1d40653e20000661182c200e2c411311d3e211e13d0a10a43e20003e10a40a400006624d2722714233e100004704e0653d91d43e20000ae0af2cb1953f73e23e11d92eb13d15233d13d0000660333d83d643a1c40330000660d042604604b11c04e18a18a0000af0ae0662e62a32931064091ba0d90d802c21524a0d50970ec23623c0a00e940b24321c2243f50981e71e210910b42228f1f228d2533860be0bf3a212509325f3e41bb34d0bb2ea3bb2eb18a1532ec18a00043b3483c218234d0940b434134712212417035234d0000b336c34d34d00018a1cc3c01823480b336c34d3480000940b43483471703480001ca1d63bc0bb3c23c018a25f0003ae127125,
0x1152cb04b20c23a0001110e82281110002272a822700023a23423b0e823b0002332382390e723300005f4292a306e0002552561081340002bf2b93cf3460000972132123600000192b242b28100038938a2281c40e838b22138b0002812831082830000940b43723461230b70b83603611703610000ae35d43e0b43723711230b70b83603611702740000ae21221d22138a38b1c435d43e0b43723401233400000ae0bb35d43e0b43721231f421221d2213553561701f400009c30e2141f40000660ae0af3e60bb0bc0bd2ea43a0b00b13e220a0ea20524621d09c30e21420a0001f420a0e60ec22109c30e21420a00011a2b42c242b2cd0003fd0cd2272282340e80a400006611511911e0f70a42c200f2851f92740a213406e27b2cd42c1f900000e0191190190003693671703670000ae35d43e0b437212436327b10a1661660000660af0ae1683670b83710be0bf0e01962ea1270b00b10333e23d23491661660000af0920ae17016f36936a0b83710be0bf0e01961901992ea1270b00b1,
0xae2fc2fc0000af2f62f60000af2f52f50000af2f42f40000af0ae2eb2eb0000af0ae2ea2ea0000ae0af2e92e90000af2e72e70000ae0af2e52e50000ae2e22e20000ae0af2df2df0000af2de2de0000af0ae2dd2dd00009214c14c00009214b14b00009214a14a00009214814800009212b12b00009212a12a00009212912900006611e11e0000661181180000660f70f70000660f60f60000660f50f50000660d90d90000660d80d80000ae43e0940940002b804e11d04e00034734a0bd3470004124132b82470002422470ec24200006605408711e08700017911d1790000920ae0af14814e1522ee2ef2eb1471d92ec2ef0000663d03cf1c40153d13cf0003cf3d53d41c92b31151120052d33de3de0000bb38b12617a3cf3d40192b311511210e0052d338713a13b13907e07e0000af0ae09233938733315714a0b030f30f0000af0ae1203393331321300b12fb2fb0000bf31b03312631b0000ae3393370b13390000af0ae3033043021533160000920af14014812a31614000010d,
0x3fd0ae0000e60ea23d0af0002152140ed0eb30e2353310000af0923310920000ae0af0960960000ae0af2ed2ed0000660d00d00000663e63e60000663e83e80000663653650000660270270000662d42d400006631031000006619d19d0000661bb1bb0000ae0921491490000ae43e43e00006602e02e00006642342300006641f41f00006641e41e00006640e40e00006640a40a0000660830830000663d63d60000663d23d20000663d03d00000663ac3ac0000663803800000663733730000ae33c33c0000ae33a33a0000ae3383380000ae0af3353350000ae0af3343340000ae0af3333330000af32f32f0000af32e32e0000af32d32d0000ae3283280000ae3273270000ae3263260000ae0af3223220000ae0af3213210000ae0af3203200000af06631f31f0000ae31e31e0000ae31d31d0000af0ae31c31c0000af3153150000ae3093090000ae3073070000ae3063060000ae0af3043040000ae0af3033030000ae0af3023020000af0663013010000ae0af2ff2ff0000af2fe2fe,
0x3a13ef0be0bf1ec0331273b63dd2dc0940b43721243623420b83a10002771be08e1ba0d808743f13f26002a1011191b404b10e25410b29a0ac40b0000ac35d43e0b43723631240ac0000bb0ac3e61270ac0004231ea0154222932921be1ea00005f2a329327828f4224030a11b42c22bd29c2a41ec06e05614442b1ea40b11f2123153041511ea0000ad40b20e20d11511c31516d0be0bf3e81aa31b1b01ad0bb2ea0b00b12ef30c40b0003893ae12516d00014b14a3153150003240b132732633314414400027f29c10029c0000af23f23e16d0af00034a2330ad22e0ad00022c22e22d0ea22e0003f140b11f1203330b10ad3240a227f0ad00034a4100b11200ad2b60990a23351fd27f15332433411f1ff3f434a00010d11504b1860ef27f32411f2a44200ca23a0ec2292252ee0ad0e80ad0002482044032ee0001091082a52a40002a428f10928f0001191181b42b604b10e1b40002c22bd41033312034a0000d601501500042028d4200002372490ee06600027b27a3fb3fb00027d27f,
0x2060ed0c80661030000fd10127528e0a11030fe0a242029b0fd00009726704f21336026a26b2152143fc26b00010104f26d0fe04f0001011002a310100026726800110226700028328228300010d1152cb25600014b24f12138733a2bf1533343b200032132015324f0001ba40a2542122143fc1f709615111f3213201531f700035b1152a90a224f35b00004600525635b10e1342553b210935b00005411302a3750000a224f35b0003a10192762771be1f029208e1ba0d808743f07513f26002a1011191e604600526210e1082b21692542721e110b09828921435b0943750b41be0000b20b335b15b12436e36f37017635b00037837735315b15b00009436315e12437437337517737500005c02e05401529a29211e4270462920002a329328f4032763622ab1f002e4292780461150a20a52760001ec1f11f01081f00001191b404642736200008e1ba0d808713f02a11904600510e0a23ef1692762760001ea40b2a329328f40308e1ba0d840a08743f07521213f2ca02a1191b404b10e,
0xbc0bd2ea2e90b11213dc08300008327b25327f09011c0ac1b401c3da3e83cf35d43e0b437236312401c00010a1930fe0830000fe11c28e27d27e10c10b29b0fe0002cb26204b0330bd3e61b42b61c211d0fe0fe00011911e00f1c23e60bb0bc0bd3da35d43e2ea2e943a0b40b00b11213723e21240833dc10c36319319300027d29a3243dc0002512b60a422522a2290d90e82071fd3ff2123f91c200028f2a010a0a20991f316936936900036911c28e28b27d25127e3e61090bb1663690000a41a91ff28e00002a04e04e00028e11911e00f25b0fb1093ef10827e2980a422522a2290d90e82070ee1d336901c3e60bb0bc0bd2ea3dc43a0b00b11c23e20833690003e83da3e63cf35d43e0b43713720b816712312436835c3691783690002cb26204b0331080bd3e62511b42b60a425b11d22a10328e00010d11525604b18626210e1120fe3750a20002802a010b2a000010a2620fe1010000fe22a0cd0ce24b0fe0001030cd0a40ce23b24925d2230ed0eb4152060fe0002290e82480d8,
0xcc26026225411d11911e1932c036525b36500025127e3e61090bb16616600027b27f0900ac1b42c23da3e801c2fc00010f2a34201092a428042000036925910d11525604b10e1121863752b72b700020f2a329310b2802a52a40ca10c25c23a0333df1b80e70bf3461a32d235b2252292484030d823b2262042062b743d1891c83de2fb30f3151212fd2fc07e2b700007e21207e00010127f28010c10910b26241426a0ea3ff35c28b27c2580ee0c443d22724121d2221a40c90c84013472c920f20f0000333df0bf3463de17e18014e0b10912f80b70b81c336b0b20b436734712416117037c34700036b37712436b00033332012114e0000b02f114814e1522f82f800023a1b80c626a0000ea35c0ee22721d3ff3ff0002362370c835c00022941441400043b3de3de0003cf35d43e0b437236312401c0000991f316925925900001c2a329310b2542802a51182a40ca10c1a30bb0bc0bd2ea0330b12c425911d1d31b80e72d23242291210d42e91ff2c011c2590003d03d11a31a30000bb,
0x2193f10000ac2bd2c23da3e801c01c0002802a010b41410c29b3650c621524b2403f13f828b3f80000c60c90cc2410c60002152280983f121f3f10003d43ed1cf38000035d43e0b43713630b70b816012438037e1703710000ea35c0ee0c424121d0c909821536500010d11525604b10e11218637524524500028f27910c27900024510a2623ea0cd0ce24924b0ed0eb20611624500022a1033ea0002802a010b41410c29b26a0ea35c0ee0c424121d0c90982152450000a12b72b70002b74201693382b70003380993380001f33383380003652a329328f3ea2a42450bb0bc0bd2ea43a0330b00b13e23241212e92b40901913d225a00f33d33814a3380001a33e62453fd2272262282b524500027b25327f29628009011c10c1093ea3ea0003ea1191b42cb3e63da3ea00025a2642c22cb3e60bb0bc3db1a10653ea1a83ea0003da3e83e63d13cf2b60a819835d43e43b2640b418f04b37137211e0b816416516712436801f16b19436d2640002fc10a29401129929b1660a428e22a22911c,
0xfb24d2ae10d11510e04b0fb00018110f2752700991f30fb1093ef0fc01c28027e0192b32b211c3e833526226037118d18e15f0b20b33790c322522a2293f20d42122141201232dd0fb0000cd0c323b2213f42152144131201232dd0c30002450991f33f810a3f101c0192b32b203311c3da3e837e10b25427e33540222522a2290e83f20d435c2122141200ee30421814b3091482b53d41811cf3020b00b12f11810002b513c3062b50000cd23b3f42122152144131fb1204023160af2354020003333343351533350000fb29b26137e22a40525411811d25b10337e0000cd0ce37e36523b24924b2231b40ed0eb09840c23521412031637e0000ac01c1b401c0000330bd0bf3651191181b443f2b80ac3d404b2b21cf43d3331a52f237e00001c25b2b32b211e36504636500022522a2294054050000cd0ce24924b2230ed0eb1790982351162b621431643d3d41201a51cf3332f236500010c29b10b25427e11801c2b23f122a2290e80cb35c3f10000cd23b3f42122152144131fb403402,
0xf04e1c211c3e60bb0bd3da08343a40d25e40d00010d11525610f04b10e1121863751013ea27b27f2802a010c10926226a0c60ea3ff22835c2580c40cb2412220c812620843d3df3820c400012526b0a00fd2cd2cd0000fb0c30a12cd28e1262a329328f0c10990c027b27f4230a52cd00011a1a92b60c01ba0c00001ba2291ba00027227127942301902e0c32a92b30991f30f82963f80c300010d11500504b10f10e1121863f837510a3ea2950cd0ce24b2490ed0eb2061160c30000a128e2a329328f0c10991f32b72cd0002b710910b28d26027f11a1b42bd2c22cd3da27a1a30a52b70000f602e2b60800194221f92600002802a511a10c1b42bd2c23da1a32b30a542c27a2b700010d11525642004b10b10e18642942f2803752830ca23a1b80e72d22482252ee0c10c10002b70991f33ef27b0f82b828e27d27e0f628e00005f0a53ef00010d11525610f04b10e1121863753ea2b72b70002b727d27f0a42b700002e0f528b2a00a42b70001270fb0fb0002b72722712790fb0fb000,
0x1c0192b32b23e80333da3ae25127e3d41091cf1d02753c31d00002803f81092753f800010f2452450000a13b93b90000c42a329328f3b93b90004151690991f33d90db3b91261a92502b62541e00c510b0cf0e80662a20da2483b90001ba0d00ae2500003d00bb0bc0bd2ea0b13241212e90902502833b93b90003d03d11cb1d73b43d000010c2a510b35d3fd22722829f0db00027b25327f2804143ae11c10910b0bf2963b53b61cb1d63d91260da23b40c2b607604b0db24b2490cf3d900010d11525642004b10b10e1121862803752a40ca25c23a1b80e72d22252292480d81262060330c70bf3b33b41c84150000c41690991f316612636310a43e41a24117f0c50cc29929a10b0c40002b811818a04e11e24100025427e1ba0a441a00010b29b35d0cd0ce23b24b22324940c0c90cc4152b824126141a0c900022a2290cc35d0002512b60a41ba43e00027b27f32535d43e0b43723631243630002fc10a16616600040d2940112990e016629b3b33b41c61d63d01660003690fe11911e,
0x1ac0001e425d3562221e235b0d840a1ee2150e835600027b1e62802a010910b10c29b3563ae0be0bf0e03be1ca3d61b04094090001220870d04002220ea0d84091ec23109f41f4090003cc0bb2ea3be3bd0b00b11d92eb1351523293be0000ac09f3551221702272221220000d80e82371ec2d41700002152282112220ea40e1ec1220000d04002220ea0ee2371ec2d435500028b27c1e42580e02220d83760874090d909f21524a14e40e0b122e0910b70b836b0b20b43671223553561703560000ac09f14e0b10910b70b836b0b236712416137b37c3761783760000c90c30a128e2a329328f0c10991f33b927f2a411a0c01b42bd2c21263da3e83d03ae27a0a93b90000db27b4230a53b90003b92722712790c90c90000c924d2ae10d11510e04b0c90002450991f33f810a1d01260c92752941090e027e3ae0c90003c33ae0e029510810c0c92541181ba0d025b0cd0ce3f411e24b22321418a4132bd0c900035d0c90cd0ce1b42bd2b623b24b2233f44132140c900025127e0c93c3000,
0x3b51cf26100025127e0c517f10910b2ad13f1ed1ed0003011db1e228327a0e03b22bd14e0b10910b70b836b0b20b43673721243b200022224140a17f2122140d925409624f3b212111f00f2ff3b20003ae0ac0900e029510810c0a82871db0001e42512222410ac17f2ad40c1e224840a0d821402a00f13f41f23e30100010d11525610f04b10e11218637535627d27f1e510a0d826229a10810b3c91e70e80d91162482372310870ed0da19d19d00019d1e228335b27a40a21212c32012111f3872ff2bd19d0003dc3200b13200003ae0be0bf03319d2bd1b01700931883bb0bb1363dc0b132632731513119d00012111f3333013150b01362f313600030f2b92571b919d1ec40e21231611f2e50bb1c53b019d00019d3b71db19d00017041f22e30f3dc0b132632731513130f00012111f30f30f0003ca3c71b91b900040910a26210810c3563560003563c922921d24241722e0af2351ec0ed0e02153ae09c3560000d81ee0af0e840e2153c90002272222220001051413b03c51ac1d43c9,
0x28327a1d81c61833201363262bf1830000be0bf0331422bd1b041f17022e09340a1882123bb12c0bb1363dc3270b13bb00030f2571b93263dc3202e53210b11ec1c52f540e1502122f412c1c33872e714214200012111f38731532600035b09f3ae1703e830f0bf0931b01883bb0bb1363dc0b13263273151311310003c025b22e1ec40a09321218818312c3bd0bb3f738733a2bd0b02ff2f312a2ff0001211403283f700040e21212c31612a11f32825b00035b09f1700931881833bd3c00bb3c000019d1690991f336310a24f19d00024f1e529929a10b2541e70d924f00024f41e24f00041e11911808041e0002c22c42410ac17f3f70c51e20e811e41e13f2542f710928525b10c41e0003671191181b443f2b82541e00c50ac26204b1090e81e228327a27010c1ee40a10b0ee21221421833009624f12111f33930913724f00026111c2412512bd1db28327a0e014e0b10910b70b836b0b20b43673721243670003b22612c004b11e04e02a1ed1db28327a0e009314e3b31d81c61d62f2,
0xaf1ec0b700028b27c1e427e0e033010910b2582224163870e80d93c924823623712108710c40c0ec0ac29b01014032a0b013913a13b32e32d3031501290910b70b82de2df16015d15e07b1290000a114914900019d2a329328f1491490001831690991f314914900014927f1e52a422f10b28d0930b41ca40e1490001ef2f70ff25a1181b42b81e00da0ed22524818740a0ee3b32122181890be0bf2dc0940b43721243423430b817417536635f15c0b40000af0e840e21540e0002541e70d922f00010c2a510910b28d0933bb1491490001491ca1490001ca1191180801ca0002c22c42ad0ff1ca0001f81ef2f70ff25a1191181b443f2b81e00c50da0ed22524818740a0ee3b321221822f0be0bf1493b51ca3bc0271490003bc1c32f614a14830932811f3bc0000af2ad2b61ba0e60ea1f82184101f80002410c52ad2ad0002531e60da1ef1f80ea3bb00010d11525642004b10b10e1121862802a51e73752a410c25c1e50e80d81ef1162482310ed0da0ec2432ff1313bb3ae3b33b4,
0x24110d11525610f3ad04b27d27f1e510e10a37529a10b42f4291e72980152bd1701082410001f33ef28327b05c0f82b82411182c224100010d11525610f04b02e10e3750f52a010a2951080b73c922921d2424173ad0003ad2a329328f09a1f326027f2a411a1b42bd2c23e83da3ae3d027a0a90a900010c2a510926010b28d2600003ad27d27f10a29929a09a1f33ef0f80f328302c05c3ad00010d11525604b10e42942f2830152bd3ae3e809a0003ac09a1f33ef3ad28327b27a1cb1c405c0f828143a2b80bd1183e62c23ad00010d11525604b02e28b2833ae4231cb09f3b03da09a00008e1492722712790d31490000d324d2ae10d11510e04b0d30002a809a2a80001e10982152140d30d30000d31f32ad3ae0e02b42474131e643f25410910a25e0b74110d30002b42b20ac2b40001e42512410ac2ad0c540c0192b222524841f0ee2352180ed0661be2ad00010d11525610f04b10e3750d30d30001293ae0e00d30b71091072980d30004114184172b92bf2190d32420ac0d90870d3,
0x3f126202737118d18e3801fd3894033982192190001df0a00fd2a81092753f110b37e37e0000fd1df2a80a00a125910d11525604b10e1123753694202a329328f10b2802a40db0ca25c23a0333df1b80e71a32d235b2252292480d84032062ee23b22643d1591c91da3a339b1cd3690001df0fd0a02a810f3693ea10127f28037610c10926226a0ea3ff35c2580cb2223690000a00fd1df1692592590000fd0a01df3383692592590002a80fd1df0a010d11510f04b36910e11210c3752623ea1010fc01726a27b0ea3ff20628b27c2580c843d2083103763e809f3760000fd2a82a80000a01df0fd0fd0001df0a00a000004f26b2131df1df0000a00fd3b93b90003b92a81263b90001491261260000d52722711e127942309801921402e28b3ae0bf1262ae0051191260003ac1263ad1f32b32b20f84121e61260003ac0331cb0d63b02b93da3ac0000a10a91262410d50002412a329328f26027f1e52a411a0151b42bd2c240e1ef2d42350b70d505602a24100010c2602a542010b260000,
0x2802a010b10c0c00870150d040022243d0ea0ee1a41a62313a93ab0be0c00000a01df2a80333df0bf3460c040e0d811623123741f0ec23322e23a17216d3982151c31cf3a03ab1d10c00001df2a822721d24241722e0af23516d0ed2150c00000fd2a80a01e427e10910b25822243d40e0d83c923124823710c0ec2621a623a10a1a43ab3a90be1e40002450c32450000a01df0fd0c30a10c00c30000fd0a01df28e2a329328f0c00c00000fd2a81df0a00c126027f11a0c01b42bd1fd3fd22522a2291ff0e842c2ee27a0c00001272452450002a80fd1df3692722712793f810a2452450000fd0a01df24524d2ae10d11510e04b2450002a81df0a00fd2451f301c2b40192b33e83da03311c37e27e2543351213f42450002a81df0270d01ba3f42122144123f40000a01df2a81fb12021930927002726237118d18e3ed15f1fd0b20b33893792122141232dd0270001df2a840222a2290e83f235c2122140ee30421814c14b0ba3091ce1cd1482f62fa19414f2fe3090000fd1df0a02a810c,
0xa01df2a80082722711e12790982152140c024d2ae10d11510e04b0c00000fd1df2a80a00c01f301c2b40192b33e82474134110333da2252b62330af2353983d41cf0c00001df0a00a10080080002a80fd3852a328f3e610c27f1e52a40080080000a00fd2a81df0081691f322f1a310b0bd1ca0330080000fd1df2a80a010d11525642004b40e10b10e1ef1e737525c0d90d81163df0332481a30bf0ec35b09f23a2d423322e3893982121cf3943ab1c30083a00080001df0fd2a80a02a510910b2654201ca0331691f80bd3e60ff1b425a3e60000a02a80fd38527f1e510a29929a10b1e722f0d90e810d11525608704b11303310e02a0bd0bf0d811634623124823741f0ec23322e23a3893982121cf3943ab1c30083a03850001df0fd0a02a80c01691f341e01c0331e20bd3853e62122152141b42bd2b64133850001df0a010d11525610f04b10e3750c00c00002a80a01e40c010a26210810c3c922722921d2422224170152bd22e0af2353e83890ed2150c00000fd1df2a80a027b1e6,
0x10b1a53072e41a500011f12031c31c0003062e40b12e400014b14a32211f13831a3070b13070002a80a01df0fd3df2a329328f26027f1e511a0151b42bd2b72c23753da3e84201130330561a310b19c2831e70e820420620116d3983a02121cf1cd1c339c39423a2480ee3e80000a01df0fd2a820a27d27f1e510a29929a10b1e70e83df1f33ef0f80f328302c05c3df0001df0a02a810d11525604b10e1124294273752062830152bd2043df05f0333e820119a19c16d39839c3a02121cf23a1c30ee3942483df0002a80fd0a01df43d1f33ef1e228327b27a05c10a0f82811f902c2b81ff0f31182702c220a20a0001df0a00fd2a810d11525610f04b02e10e11228b2833754230f509f2a03da10a29510739a0870150f642f43d1e719f17939b22924243d0000a00333e819a21139b39a0000a039b0e80e91b823a39b0000a02012061ee0ee23a1b839c39a0ed1dc06639b39b0000a00fd2a82272292420c00eb0ea2111fe2110001df2a820120616d0ed2150c000012708e0c01270000fd,
0x2b0bf16d0000fd0a02a829a10b1e70ed06631e2480ee23a19a39132421219c19a00011f1203243330b13240001df16d38f3911cb3910002a821431530415119c0000bd19a19c39c19a0000a01df2a80ec23a2320ee3a216d21231612c11f12031e31e00029829510b10a2a32980000a01df42b42905628a28a0002a81df0fd0a02c91f31a51e228327a02e2811f90802cb1180f611c2c22c427e1e71ff33d0e82051f434009c2142ed3160b111f12031d2810000fd1df2a821d24209c0ed0eb2142352ed3160b00b112b12033d33d0001df0fd0a04230a51a50001df0a00fd2a810d11525642004b02e10e11228b2833754230f509f28f2a010a2951070b728731c1ee22722921d1a52c92c90000fd2a82c90872c90000e62461ee0000a02460e80e91b823a2460000a02a82062011ee0ee23a1b80ed0661c443a0be3a243b2142463911cb2460000bb39b1b539e39d1c41dc39f1c40000bd19a39b0e60002a80a022722921d2422110bf1a50ea0e623a1a50002a80fd2061ee0ed2151e7390,
0xa01df2a80fd42228327a42942b2c004710d0561f328f05c4220001df0a01bd1b43624224220001df0a02a80fd06e1f33ef0a528f2a44222bd2b61fd0a83241e33042740af0e80e921522a1e71b824b24302b16d10b3a20bd21f1dd38e38d3021bd1cf2f21bd0000fd0a02a81ef04e11e0561dd04b0b710b11c3a21e71ff2743160bb21c3402740000a002a04e24e2070f90ee2a52f722e3a22740bb36131e0b20b32dd37912304e0002a81df0a022e23d2400ec0ed1be22e0001df0fd0a02a811d4290fa0b71e70e81ef2063a23152740bb31e31630422524815116d3040000a02a821c34031e0001df0a00fd10d11542023a37504b11220606e06e0002a329a10a29a0001df0a00fd2a828a4220152bd20405f06e2a328f2a41ef10b3240b71e70ed31e22524816d21219c06e0000ec31e23221e31631e0000fd1df0a009f28a2981080b743028f1ee10a28a00043019a4300000a00e80e91b823a23a0000fd2a820620120419a10a2a31ef10b3241e70ed31e24816d21219c19a0001df16d,
0x4000ea2062080c80130000fd0a02a83b91271df16910d1154200462a010b10e10c2a326226a0c60ea3ff21522820128b3890e02280001271df3b93b90002cd1271270002451271270001271d21270000fd0a01df2a82812722711e127942309801921521402e1d22ae0051191d20002a80fd0a01df1d23ad2b22b32471e61d20001d207510a2b329529410d11510c1070462870b710e1122171ee1d20002a80fd1e62802961090f62a00b70870f53160f307511f12002a1191b404633910e2b233433315315214d32b07500019b10a29529410c1070f72870462170b730e2b310e1d21d20000fd2a81f32b30f82b30000a011239b0e63d63d71d21d20002a82292420ed0eb2172350ec31611f12012b09232f14c15812f33c33931f08743f2bf2170000fd0a02802961090f62a00870f50330f307519b19702a03d19b0000a00fd2a81df0a12412812810003e82812810002a80fd28127d27f1e529a4222810000a01df2a80fd4222561f305603e11a02c28f0f310a2994220001b42c2056000,
0x3633630002a810d11504b10e2222582580001df0fd0a02a81691154200462a010b10e10c29b26a0ea3ff35c2580cb2220ea0003833b53b50003b92a81df1270fd0a01db0192560561f30ac2a329328f0db3ae2804140bf10b02f2963b53b629f0cb1cb1d621524a3923b50000a00fd2a83b91271df28335b27b27a0db10a0e00a21f31660d63f93fb22522a35d09c0e827e2142483fa2332353833990bb3830000fd1df2a821c2123f93f90002a822921d3fb0d60001df0fd2a83fb21422409c3fb0000fd0a01df1272a80d60db10a0a21691f30ac2511b41db1db0000fd1df0a04200a20a20001df2a82a329328f0db0db0000fd2a82804141092282960d60d60002a81df0a00131191180d61b443f0ac04b2a302f10e10b29f2000d60002a81271df0a00fd28b2962a010b10c2a32953ff26a1f33632960001df1272a83b90132a329328f09310b3ae0bf3b51cb1d602f29f0cb21524a3920130002a822721d24202f02f0001272a80fd1df0a00e03ae2580ac0540871f311e4200132a010c,
0x23528f21c22522a0e82480ee1d310410b2a53ca0c722023e4011d30001df1270661c80043b33ca0be3ca0002a81df1273b93fb0ae21c2123b31d61c638a21c0000fd1df2a80a43f922522a09c0e82143fa2332353fe2770662350001270a00fd2a81df3ae40310a0a42e22990a222522a2291ff01910b1f31660e83f911c25424825e2cb2ca0ee1d311e11d39611e0002a83b928f0ae22522a2290e824840323323b2263a24030001df0fd2a83b90ae02f23323b2263a20ae0002a80a00fd1df1273b910a0a42990a222522a2291ff10b1690903f92543351211202e20bb3b01cb1cc3a02e20003b50cc0cc0002a80fd1df0cc27b0d60db3f910a3fb0a235d41a0cc0002a80a00fd43e2804142582560562534060c50cc0cc0000fd2a80a01df0db10a0a21691f343e0ac43e0000fd2a82804141092582580000fd1df0a02a82582a328f02f10b10c40e0cb0cc42026524a2311690902530672580001271df0fd0a02a80ea2960e03ae3634202582a040e0cb35c2580002a81271df0a00fd1f3,
0x2a00f310e0f502a0f50000c308e3633630003633563630000fd0a02a83b91271df0c33562a329328f2a410c2652a510b42028d1ca1690931f81ef0ff2f725a1181b42b80da17f0c52252480ed40a0ee0901c821427a3b33a21f72333560001df0fd0a02a80902d423322e0900002a80c30fd0a01df12710a3561691f324f3560001df0a00fd10d11525642004b35635600035610e3560001df0a00fd0c32a82801093632a328f10b10c4202653bb3630001df0a00fd36310d11525642004b10e3563630001272a80c30fd0a01df3563753560000a00fd1df1693633630000c33840c30000fd0a22722712793843840001df1273b92a80fd3f810a0cd22522a22935d3f20e827e2142483ae0cb0be0e02952941072873841cb3c53b81d43840002a81271df3b90cd23b21d3f90982150e80663313b03af3950cd0002a81271df3b921d2420983313b03af39521d0001df0a00a10a20a20002a80fd1df1270cc27d27f29a1d33ae11e40310a2990a210b41a0a20000fd1272a81df28327a0d6093,
0xbe0bf2313750001271df0a03b91d61c63d03a01bc1bc0001271df0fd0a00c32a83ae0be0bf2311691f322f10b1ca40e1ef0ff2f725a1182b80da2480ee0901180000fd2a80a00c31df1273b910d11525642023a04b10b1ef10e1e737525c0d90d80332482310ec3a220c0b70931cb3a63a71c12310003b91cb1d63a81cb0002a80fd0c33b91df0a012710a29910b1e722f0d90e810d11525608726604b11310810e02a0d81163c92482372310ed0da3b73ae3b33b41e235b1d61c61d83a03d03cd1c12370000a00fd0c32a81271df3b90be0bf3a20330b71420933b71b11d73a63b70001df2a80c30fd0a01273630a92412603630000fd0a01df2292a329328f2602600000f510a2292290001df1270fd2a80a022928302e0e00192561f91f30801950f80f602c27e0f311d3b32701b21bb2853b62290000a01271df3b90c30fd2a84231a501929210d11542028b29804b3ae10c10710e1120be0bf2870b71ac2461e72292420eb0ed2062290001df0a00fd27b2801a50f610d11542008704b,
0x2152150001e11df0a10980980002720a12792790000a10c32a80fd1e11e10000a10fd2712710000a10fd2722720001df0a00a11e50a10002a80fd0c336327d27f1e529a2a41e50001df2a80c30fd0a00932412a42a40000c30a01df1e728f2a411a0151b42c22bd3241112a40000fd11128327a42b1110001df1273ae0bf1111110001e30af0e80e911124b2241110001df0a03b92a80fd0c31ef2042240b725642942b0a52b62741e31e30002a83b90c33a22142243912240002a80c30fd10a29910b1e70e802c1e70000a01df2a80fd3ef2832561f30f805c0f302c02c0000a01df10d11525604b4292560001df1273ae0bf3ef3ef0000fd0a01df2a81081f33ef3ef0001df0a03b90c32a810d11525604b42910e11242f2982060152041080ed05f1ec0662013a23912141080000c308e0930930003b91271df0fd0a02a80c32372a41181e228335b27a40a0932152140d90e808743f1ef37522f2b82f70da0ed2481c81f73b32333a20930002a81df12711504b10e3750d82480da1bc3b3,
0x52791190050002872790fd2710a01df0a12ae2790004232870050050001272713ae1df0a00fd2a802e0982721e127921501908e2140c34230bf3b93ac1e610a2b329429510d1153ad10c10704b2870b710e1122172462870002714230192142151e102e1df0a00fd0c32a808e2722791e60753ad2b21e60004232142151e12472b22b20003ae0bf0bf00028b1271df2713ae3ae00002e28b28b00001908e2720a01df02e02e00042301901900008e2711df0a02724234230001df0a00fd0c32712720a12792a812708e0d308e0000982a82142140000982a8]

theorem tm_db : ∀ v, v < 24 → (Tm 0xdb).testBit v = true → v < 4 ∨ (7 ≤ v ∧ (0xdb : Nat).testBit (v - 7) = true) := by decide
theorem rm_db : ∀ v, v < 24 → (Rm 0xdb).testBit v = true → 4 ≤ v ∧ ¬ (7 ≤ v ∧ (0xdb : Nat).testBit (v - 7) = true) := by decide
def desc_db : descOK 0xdb d_0xdb_d3 d_0xdb_d4r d_0xdb_d4k d_0xdb_d5 d_0xdb_dg = true := by decide +kernel
def cert_db : checkRef 12 12 4095 255 2162 59 (fullMask d_0xdb_fmask d_0xdb_d3 d_0xdb_d4r d_0xdb_d4k d_0xdb_d5 d_0xdb_dg) (inputs4 d_0xdb_d3 d_0xdb_d4r d_0xdb_d4k d_0xdb_d5 d_0xdb_dg) d_0xdb_chunks = true := by
  decide +kernel

-- params: depth 12 tokBits 12 tokMask 4095 perChunkM1 255 steps 1950 chainFuel 57 nfixed 1179
def d_0x45b_fmask : Nat := 0x80000000000000008000808030000000000000000000000000000000000000010000000000000000000101016000000000000000000000000000000000000000000000000000000000000222c00000000000000000000000000000000000000000000000000000000000008a81127fffffffffffffffffffffffffffffffffff
def d_0x45b_d3 : List Nat := [0x7,0xb,0xd,0x182,0x882,0x22002,0x184,0x884,0x504,0x20104,0xc04,0x2804,0x22004,0x188,0x888,0x508,0x20108,0xc08,0x2808,0x22008]
def d_0x45b_d4r : List Nat := [0x41030,0x84030,0x104030,0x204030,0x408030,0x210030,0x410030,0x240030,0x840030,0x401050,0x104050,0x408050,0x410050,0x810050,0x240050,0x840050,0x9210,0x81210,0x801210,0x108210,0x90210,0x210210,0x810210,0x49010,0x409010,0x841010,0x481010,0x248010,0x490010,0x84060,0x104060,0x204060,0x408060,0x210060,0x410060,0x810060,0x240060,0x840060,0x9220,0x84220,0x104220,0x204220,0x108220,0x208220,0x210220,0x810220,0x49020,0x409020,0x841020,0x481020,0x248020,0x490020,0x9240,0x81240,0x801240,0x104240,0x204240,0x90240,0x210240,0x810240,0x49040,0x409040,0x841040,0x481040,0x248040,0x490040]
def d_0x45b_d4k : List Nat := [0x33,0x53,0x63,0x35,0x55,0x65,0x39,0x59,0x69,0x71,0x292,0x8092,0x10092,0x100092,0x800092,0x2212,0x800412,0x5012,0x101012,0xa012,0xc012,0x44012,0xc0012,0x180012,0x622,0x2222,0x40222,0x80422,0x3022,0xa022,0x44022,0x404022,0x88022,0x50022,0xc0022,0x880022,0x642,0x2242,0x20242,0x40242,0x1442,0x800442,0x3042,0xa042,0x202042,0xc042,0x44042,0x404042,0x28042,0x88042,0x30042,0x220042,0xc0042,0x180042,0x400282,0x18082,0x808082,0x110082,0x500082,0xc00082,0x40602,0x5402,0x44402,0x804402,0xc0402,0x880402,0x203002,0x15002,0xe002,0x406002,0x602002,0x54002,0x444002,0xa8002,0x70002,0xe0002,0x2a0002,0x1c0002,0x380002,0xa80002,0xa14,0x324,0x200124,0x800124,0xa24,0x2224,0x20224,0x40224,0x80824,0x100824,0x5024,0xa024,0xc024,0x44024,0x404024,0x804024,0x220024,0xc0024,0x500024,0xa44,0x20244,0xc044,0x404044,0x220044,0x400284,0x808084,0x110084,0x500084,0xc00084,0xa00104,0x402204,0x60204,0x440204,0x5404,0x44404,0x804404,0xc0404,0x880404,0x88804,0x180804,0xe004,0x406004,0x602004,0x1c004,0x80c004,0x54004,0x444004,0xc04004,0xa8004,0x888004,0xe0004,0x2a0004,0x1c0004,0x2218,0xa018,0x202018,0x328,0x1128,0x800128,0xa28,0x20228,0x400228,0x1428,0x1828,0x8828,0x80828,0x100828,0x5028,0xa028,0x44028,0x404028,0x804028,0x28028,0x808028,0x220028,0x500028,0x600028,0xc00028,0x20248,0x1848,0x8848,0x80848,0x100848,0x5048,0x404048,0x28048,0x30048,0x220048,0xc0048,0x11108,0xa00108,0x40608,0x402208,0x60208,0x5408,0x44408,0x804408,0xc0408,0x101808,0x88808,0x180808,0x7008,0x301008,0xe008,0x406008,0x1c008,0x80c008,0x444008,0xc04008,0x38008,0xa8008,0x70008,0x150008,0xe0008,0x2a0008,0x1c0008,0x540008,0x700008,0xe00008,0x2b0,0x330,0x630,0xa30,0x2230,0x20230,0x40230,0x400230,0x5030,0x11030,0x101030,0x201030,0xc030,0x88030,0x280030,0x650,0xa50,0x2250,0x20250,0x40250,0x400250,0x5050,0x11050,0x201050,0xc050,0x18050,0x88050,0x280050,0x390,0xa90,0x400290,0x18090,0x808090,0x110090,0x710,0x20310,0x11110,0x201110,0xe10,0x40610,0x2a10,0x22210,0x402210,0x60210,0x440210,0x5410,0x804410,0x880410,0x101810,0x88810,0x7010,0x203010,0x15010,0x111010,0x301010,0xe010,0x80c010,0x54010,0xc04010,0x38010,0xa8010,0x888010,0x150010,0x2a0010,0x1c0010,0x380010,0xa80010,0x700010,0x360,0x660,0xa60,0x2260,0x20260,0x40260,0x400260,0x5060,0x11060,0x201060,0x18060,0x88060,0x808060,0x3a0,0xaa0,0x4002a0,0x88a0,0xc000a0,0x720,0x20320,0x11120,0x201120,0xa00120,0xe20,0x40620,0x2a20,0x22220,0x402220,0x60220,0x440220,0x5420,0x804420,0x880420,0x101820,0x88820,0x180820,0x7020,0x203020,0x15020,0x111020,0x301020,0xe020,0x1c020,0x80c020,0x54020,0xc04020,0x38020,0xa8020,0x888020,0x2a0020,0x1c0020,0x380020,0xa80020,0x700020,0xe00020,0x740,0x20340,0xe40,0x40640,0x2a40,0x22240,0x402240,0x60240,0x440240,0x5440,0x804440,0x880440,0x101840,0x88840,0x180840,0x7040,0x203040,0x15040,0x111040,0x301040,0xe040,0x1c040,0x80c040,0x54040,0xc04040,0x38040,0xa8040,0x888040,0x150040,0x2a0040,0x1c0040,0x380040,0xa80040,0x700040,0xe00040]
def d_0x45b_d5 : List Nat := [0x81e,0x12e,0x82e,0x14e,0x90e,0x410e,0x810e,0x8010e,0x10010e,0x40010e,0x1020e,0x20020e,0x80020e,0x2080e,0x20080e,0x916,0x166,0x926,0x40126,0x80126,0x100126,0x20826,0x208026,0x420026,0x946,0x80146,0x4906,0x40906,0x400906,0x84106,0x408106,0x81206,0x84206,0x208206,0x90206,0x900206,0x24806,0x810806,0x420806,0x820806,0x91a,0x40011a,0x16a,0x92a,0x212a,0x2082a,0x20082a,0x80082a,0x94a,0x214a,0x2084a,0x490a,0x4090a,0x40090a,0x4210a,0x8210a,0x10210a,0x8410a,0x10410a,0x4810a,0x10810a,0x40810a,0x48010a,0x920a,0x8120a,0x80120a,0x8420a,0x20420a,0x10820a,0x20820a,0x9020a,0x81020a,0x90020a,0x1240a,0x10240a,0x10840a,0x40840a,0x41040a,0x2480a,0x41080a,0x42080a,0x82080a,0x84080a,0x82100a,0x932,0x2132,0x400132,0x20832,0x952,0x100152,0x4912,0x40912,0x400912,0x42112,0x102112,0x84112,0x104112,0x108112,0x408112,0x480112,0x410412,0x420412,0x24812,0x210812,0x410812,0x810812,0x420812,0x820812,0x240812,0x840812,0x962,0x2162,0x4922,0x40922,0x400922,0x42122,0x82122,0x102122,0x84122,0x104122,0x48122,0x108122,0x408122,0x480122,0x410422,0x120422,0x420422,0x24822,0x204822,0x210822,0x410822,0x810822,0x420822,0x820822,0x240822,0x840822,0x812022,0x124022,0x920022,0x4942,0x40942,0x400942,0x42142,0x82142,0x102142,0x84142,0x104142,0x48142,0x108142,0x408142,0x480142,0x410442,0x420442,0x810842,0x420842,0x820842,0x920042,0x4009c,0xec,0x20ac,0x4cc,0x40044c,0x248c,0x2048c,0x20048c,0x4108c,0x4208c,0x8208c,0x4210c,0x8210c,0x10210c,0x40810c,0x80120c,0x90020c,0x40840c,0x40900c,0x400134,0x4d4,0x2494,0x20494,0x200494,0x4914,0x40914,0x42114,0x820814,0x240814,0x4e4,0x20e4,0x4164,0x24a4,0x204a4,0x2004a4,0x410a4,0x420a4,0x400924,0x42124,0x82124,0x102124,0x408124,0x12424,0x102424,0x408424,0x410424,0x420424,0x24824,0x420824,0x840824,0x812024,0x842024,0x902024,0x24c4,0x204c4,0x410c4,0x420c4,0x40944,0x400944,0x42144,0x82144,0x102144,0x108144,0x12444,0x102444,0x24844,0x240844,0x40b8,0x400b8,0x20838,0x40838,0x4d8,0x40d8,0x400d8,0x10458,0x2498,0x20498,0x200498,0x24098,0x84098,0x4918,0x40918,0x42118,0x82118,0x102418,0x208418,0x24818,0x420818,0x820818,0x4e8,0x20e8,0x200e8,0x400e8,0x968,0x24a8,0x204a8,0x2004a8,0x410a8,0x420a8,0x820a8,0x240a8,0x840a8,0x2040a8,0x4928,0x40928,0x42128,0x82128,0x102128,0x410428,0x24828,0x420828,0x840828,0x842028,0x24c8,0x204c8,0x2004c8,0x410c8,0x420c8,0x240c8,0x840c8,0x2400c8,0x4948,0x40948,0x400948,0x42148,0x82148,0x102148,0x104148,0x408148,0x480148,0x408448,0x410448,0x24848,0x420848,0x481048,0x4f0,0x970,0x2170,0x24b0,0x204b0,0x420b0,0x820b0,0x240b0,0x840b0,0x2040b0,0x4930,0x40930,0x400930,0x42130,0x102130,0x84130,0x104130,0x480130,0x12430,0x102430,0x210430,0x120430,0x420430,0x24830,0x210830,0x810830,0x420830,0x820830,0x240830,0x812030,0x24d0,0x204d0,0x2004d0,0x4950,0x40950,0x400950,0x42150,0x82150,0x102150,0x104150,0x480150,0x12450,0x210450,0x120450,0x420450,0x24850,0x210850,0x810850,0x820850,0x812050,0x24e0,0x204e0,0x2004e0,0x210e0,0x420e0,0x820e0,0x240e0,0x2040e0,0x2400e0,0x4960,0x40960,0x400960,0x42160,0x102160,0x104160,0x408160,0x480160,0x420460,0x810860,0x420860,0x240860]
def d_0x45b_dg : List Nat := [0x1022d0c,0x102258c,0x2022d0a,0x2022c8a,0x202298a,0x202258a,0x2020d8a,0x2002d8a,0x3022c86,0x3022986,0x3022586,0x3020d86,0x3002d86,0x702240f,0xa02208f,0xd00058f,0x11000c8f]
def d_0x45b_chunks : List Nat := [
0x670e00e00000820df0df0000730de0de0000650dd0dd0000720dc0dc0000630db0db0000560da0da00004a0d90d900004c0730760d80d80000400640670d70d700004806f0760d60d600003d07e0840d50d500002206f0720d40d400002203d0400d30d300002707b0820d20d200002705e0650d10d100002704504c0d00d000001f0510570cf0cf00000d07b07e0ce0ce00000d0450480cd0cd00000d01f0220cc0cc0000840cb0cb0000670ca0ca0000820c90c90000730c80c80000720c70c70000560c60c600006f0c50c50000840c40c40000670c30c30000730c20c20000650c10c10000720c00c00000630bf0bf0000560be0be00004a0bd0bd00003d0bc0bc0000340bb0bb0000140ba0ba00000a0b90b900002f0b80b80000050b70b70000070b60b60000010b50b50000340b40b40000140b30b300000a0b20b200002f0b10b10000050b00b00000070af0af0000010ae0ae0000340ad0ad0000070ac0ac0000010ab0ab00008a08b0aa0aa00008908b0a90a900008908a0a80a8,
0x1210d10d00007910c10c00004f10b10b00002510a10a00001d10910900000210810800008c08d08e10708e00008b08d08e10610600008b08c08e10510500008b08c08d10410400008a08d08e10310300008a08c08e10210200008a08c08d10110100008908d08e10010000008908c08e0ff0ff00008908c08d0fe0fe00004c0730760fd0fd0000400640670fc0fc00004806f0760fb0fb00003d07e0840fa0fa00002206f0720f90f900002203d0400f80f800002707b0820f70f700002705e0650f60f600002704504c0f50f500001805e0630f40f40000180510560f30f300000d07b07e0f20f200000d0450480f10f100000d01f0220f00f000004c0730760ef0ef0000400640670ee0ee00004806f0760ed0ed00003d07e0840ec0ec00002206f0720eb0eb00002203d0400ea0ea00002707b0820e90e900002705e0650e80e800001f05e0640e70e700001f0510570e60e600001805e0630e50e50000180510560e40e400001804504a0e30e300000d01f0220e20e20000840e10e1000,
0x14500006207007814414400001c07007114314300001c02302414214200001b02a02c14114100001506106214014000004607c08513f13f00003b04604e13e13e00001907c08013d13d00001903b03f13c13c00000e01901b13b13b00000603a03b13a13a00006a07908813913900004f06a07713813800002504f05813713700001d07908113613600001d02502d13513500000206a06c13413400005b13313300004e13213200006613113100003713013000004b12f12f00003612e12e00007112d12d00003f12c12c00002412b12b00006212a12a00002312912900001512812800007c12712700000e12612600003a12512500003012412400001212312300000612212200008512112100004e12012000004111f11f00004b11e11e00007111d11d00003f11c11c00002311b11b00001511a11a00004611911900003a11811800001211711700000611611600005b11511500004e11411400003f11311300002411211200002311111100005411011000001b10f10f00007c10e10e000,
0x1c07007117717700001c02302417617600004705305b17517500002104704b17417400004607c08517317300003b04604e17217200001907c08017117100001903b03f17017000000e01901b16f16f00003a06c07516e16e00003003a04216d16d00001206c07016c16c00005d07a08716b16b00006a07908816a16a00004f06a07716916900002504f05816816800001d07908116716700000206a06c16616600006616516500007116416400002416316300003016216200000916116100007716016000004e15f15f00006615e15e00008015d15d00007115c15c00003f15b15b00002415a15a00002315915900001b15815800005315715700004715615600003a15515500003015415400001215315300000915215200007a15115100005d15015000000314f14f00000914e14e00006808508714d14d00005b06806914c14c00004e05a05b14b14b00004d06606814a14a00004204d04e14914900003704104214814800003604b04d14714700003f07107514614600002c03f041145,
0x801ae1ae00001903b03f1ad1ad00000e01901b1ac1ac00003003a0421ab1ab00001206c0701aa1aa00000603a03b1a91a900005d07a0871a81a800000c02602a1a71a700004e1a61a60000661a51a50000371a41a40000361a31a30000711a21a200001b1a11a10000531a01a000004719f19f00002119e19e00000f19d19d00003019c19c00008819b19b00007819a19a00007719919900006619819800008119719700003619619600008019519500007119419400003f19319300002319219200001b19119100005319019000004718f18f00002118e18e00000f18d18d00000e18c18c00006c18b18b00003018a18a00000918918900007a18818800000c18718700000318618600006218518500002318418400001218318300004e05a05b18218200004d06606818118100004204d04e18018000004b08108517f17f00003604b04d17e17e00007108008817d17d00003f07107517c17c00002c03f04117b17b00002408008117a17a00002402c02d179179000062070078178178000,
0x91e21e20000010020031e11e10000681e01e000004b1df1df00002d1de1de0000241dd1dd0000611dc1dc00002a1db1db00001b1da1da00006c1d91d900003a1d81d80000301d71d70000121d61d60000091d51d50000061d41d40000681d31d300004b1d21d20000241d11d10000611d01d00000541cf1cf00002a1ce1ce00001b1cd1cd00006c1cc1cc00003a1cb1cb0000301ca1ca0000121c91c90000091c81c80000061c71c70000031c61c60000021c51c50000780870881c41c40000690770781c31c300005a0750771c21c200004e05a05b1c11c100004d0660681c01c000004204d04e1bf1bf00004105805a1be1be0000370410421bd1bd00003604b04d1bc1bc00002d0360371bb1bb0000710800881ba1ba00003f0710751b91b90000240800811b81b800002402c02d1b71b700001c0700711b61b600001c0230241b51b50000540610691b41b400001501b01c1b31b300004705305b1b21b200002104704b1b11b100000f0530541b01b000003b04604e1af1af00001907c,
0x20f00003a20e20e00003020d20d00001220c20c00000920b20b00000620a20a00000320920900006907707820820800006808508720720700005b06806920620600004e05a05b20520500004d06606820420400004105805a20320300004b08108520220200003604b04d20120100002d0360372002000000710800881ff1ff00002c03f0411fe1fe0000240800811fd1fd00001c0230241fc1fc0000540610691fb1fb00002a0540581fa1fa00001b02a02c1f91f90000150610621f81f800001501b01c1f71f700002104704b1f61f600000f0530541f51f500004607c0851f41f400001907c0801f31f300000e01901b1f21f200003a06c0751f11f100003003a0421f01f000001206c0701ef1ef0000120300341ee1ee0000090120141ed1ed00000603a03b1ec1ec00000600900a1eb1eb00000c05d0611ea1ea00000c02602a1e91e900000302f0301e81e80000030050061e71e700002504f0581e604f00001d0790811e51e500001d02502d1e41e400000206a06c1e31e3000002007,
0x23c00004e05a05b23b23b00004d06606823a23a00004b08108523923900003604b04d23823800002d03603723723700007108008823623600002c03f04123523500002408008123423400002402c02d23323300001c02302423223200005406106923123100002a05405823023000001b02a02c22f22f00001506106222e22e00001501b01c22d22d00004705305b22c22c00002104704b22b22b00000f05305422a22a00004607c08522922900001907c08022822800000e01901b22722700003a06c07522622600003003a04222522500001206c07022422400001203003422322300000901201422222200000603a03b22122100000600900a22022000005d07a08721f21f00000c05d06121e21e00000c02602a21d02600000302f03021c21c00000300500621b21b00006a07908821a21a00000701d02121900700000206a06c21800200000200700921721700000100200321621600008121521500004b21421400002d21321300006121221200002a21121100001b21021000006c20f,
0xa80a90aa2662660000a80a90aa2652650000a80a90aa2642640000a80a90aa26326300007808708826208700006907707826107700006808508726008500005b06806925f25f00004e05a05b25e04e00004d06606825d06600004105805a25c25c00004b08108525b04b00003604b04d25a03600002d03603725903700007108008825808000002c03f04125703f00002408008125625600002402c02d25525500001c02302425401c00005406106925305400002a05405825202a00001b02a02c25125100001506106225006200001501b01c24f24f00004705305b24e04700002104704b24d24d00000f05305424c00f00004607c08524b04600001907c08024a01900000e01901b24900e00003a06c07524824800003003a04224724700001206c07024624600001203003424524500000901201424424400000603a03b24324300000600900a24200a00000302f03024102f00000300500624024000007808708823f23f00006907707823e23e00006808508723d23d00005b06806923c,
0x2902900000a901128f28f0000a900828e28e0000a928d28d0000a906b28c28c0000a900828b28b0000a803207d08328a28a0000a803206e0742892890000a802907d0822882880000a801a0320352872870000a805107b0862862860000a802704504c2852850000a801f05e0642842840000a801804504a2832830000a800d0450482822820000a801e06b0722812810000a801704404a2802800000a800806b06e27f27f0000a800803903c27e27e0000a800801701a27d27d0000a804427c27c0000a800827b27b0000a807427a27a0000a80642792790000a80322782780000a80502772770000a80442762760000a80392752750000a80082742740000a82732730000a80082722720000a80a90aa0602712710000a80a90aa0322702700000a80a90aa07b26f26f0000a80a90aa05e26e26e0000a80a90aa02726d26d0000a80a90aa06b26c26c0000a80a90aa05026b26b0000a80a90aa04426a26a0000a80a90aa01e2692690000a80a90aa0172682680000a80a90aa008267267000,
0x7e0832b62b60000a903c07d0842b52b50000a903207d0832b42b40000a903206e0742b32b30000a902906e0732b22b20000a901a0320352b12b10000a902806d0732b02b00000a902006d0722af2af0000a90200520572ae2ae0000a90130520552ad2ad0000a901302802b2ac2ac0000a905107b0862ab2ab0000a902707b0822aa2aa0000a902704504c2a92a90000a901f05e0642a801f0000a901f0510572a72a70000a901805e0632a60180000a901804504a2a52a50000a900d07b07e2a42a40000a900d0450482a32a30000a900d01f0222a22a20000a904406b0762a12a10000a901e06b0722a02a00000a901e05005729f29f0000a901e03904029e29e0000a901705005629d29d0000a901704404a29c29c0000a901105005529b29b0000a901104404929a29a0000a901103903e2992990000a900806b06e2982980000a900803903c2972970000a900801701a2962960000a90322952950000a90112942940000a90082932930000a907d2922920000a90602912910000a9032,
0x1a0600632e32e300001a0320352e22e200003106d0742e12e10000310520592e02e000002806d0732df2df00004406b0762de2de00001e06b0722dd2dd00001e0500572dc2dc00001e0390402db2db0000170500562da2da00001704404a2d92d90000110500552d82d80000110440492d72d700001103903e2d62d600000806b06e2d52d500000803903c2d42d400000801701a2d32d30000112d22d20000082d12d100003c07d0842d02d000003c0600672cf2cf00003207d0832ce2ce00003206e0742cd2cd00002907d0822cc2cc00002906e0732cb2cb0000290600652ca2ca00001a0320352c92c900003106d0742c82c800002806d0732c72c700004406b0762c62c600001e06b0722c52c500001e0500572c42c40000170500562c32c300001704404a2c22c20000110500552c12c100001103903e2c02c000000806b06e2bf2bf00000803903c2be2be00000801701a2bd2bd0000502bc2bc0000082bb2bb0000322ba2ba00006b2b92b90000112b82b80000082b72b70000a9033,
0xaa01105005530d30d0000aa01104404930c30c0000aa01103903e30b30b0000aa01004304930a30a0000aa01003803e3093090000aa00b03803d3083080000aa00405c05f3073070000aa00402e0313063060000aa0040100133053050000aa06d3043040000aa0043033030000aa0103023020000aa3013010000aa0383003000000590830862ff2ff00003207d0832fe2fe00003206e0742fd2fd00002907d0822fc2fc00003106d0742fb2fb00002806d0732fa2fa00004406b0762f92f900001e06b0722f82f800001e0500572f72f700001e0390402f60400000170500562f52f500001704404a2f42f40000110500552f32f30000110440492f22f200001103903e2f12f100000806b06e2f02f000000803903c2ef2ef00000801701a2ee2ee0000590830862ed2ed0000350560592ec2ec00002b07f0822eb2eb00003c07d0842ea2ea00003c0600672e92e900003207d0832e82e800003206e0742e72e700002907d0822e62e600002906e0732e52e50000290600652e42e4000,
0x3c33933900001003803e33833800000b03803d33733700000402e03133633600000401001333533500005507f08633433400003e07f08433333300002b07f08233233200003c07d08433133100003206e07433033000001a03203532f32f00003106d07432e32e00002806d07332d32d00002006d07232c32c00001305205532b32b00001302802b32a32a00001e06b07232932900001105005532832800001104404932732700001103903e32632600000806b06e32532500001003803e32432400000b03803d32332300000405c05f32232200000402e03132132100000401001332032000001731f31f00001031e31e00000431d31d00003c06006731c31c00003207d08331b31b00001103903e31a31a00000803903c31931900000801701a31831800000405c05f31731700000402e03131631600000401001331531500000431431400006b3133130000aa02206f0723123120000aa02006d0723113110000aa05107b08631007b0000aa00d07b07e30f07e0000aa01e06b07230e30e,
0x3c36836800000801701a36736700001605c06336636600001604304a36536500001602e03536436400001004304936336300001003803e36236200000b03803d36136100000405c05f36036000000402e03135f35f00000401001335e35e00000835d35d00003835c35c00002e35b35b00001035a35a00000435935900003207d08335835800003206e07435735700001a03203535635600002005f06435506400001305205535435400001104404935335300001103903e35235200000803903c35135100000801701a35035000001604304a34f34f00001602e03534e34e00000405c05f34d34d00000402e03134c34c00000401001334b34b00002834a34a00003834934900001634834800000434734700003c34634600003234534500003834434400001634334300003c06006734234200001a03203534134100001305205534034000001302802b33f33f00001e05005733e05700001105005533d33d00001104404933c33c00001103903e33b33b00000806b06e33a33a000008039,
0x39400000806b06e39339300000803903c39239200000801701a39139100001605c06339039000001604304a38f38f00001602e03538e38e00001004304938d38d00001003803e38c38c00000402e03138b38b00000401001338a38a00001138938900000838838800000438738700004806f07638606f00003206e07438538500001a03203538438400002806d07338307300002006d07238238200004406b07638138100001e06b07238038000001705005637f37f00001105005537e37e00001104404937d37d00001103903e37c37c00000806b06e37b37b00000803903c37a37a00000801701a37937900003805c06737837800001604304a37737700001602e03537637600001003803e37537500000b03803d37403d00000405c05f37337300000402e03137237200000401001337137100003e07f08437037000003c07d08436f36f00003206e07436e36e00001a03203536d36d00002806d07336c36c00001105005536b36b00001104404936a36a00001103903e369369000008039,
0x100430493be3be00001003803e3bd3bd00000b02e0333bc03300000405c05f3bb05f00000402e0313ba3ba0000040100133b93b900002b07f0823b807f00003207d0833b73b700002907d0823b63b60000290600653b53b500001a0320353b43b400003106d0743b33b30000310520593b205200002805f0653b13b100001302802b3b03b000004406b0763af3af0000170500563ae3ae0000110500553ad3ad0000110440493ac3ac00001103903e3ab3ab00000806b06e3aa3aa00000803903c3a93a900000801701a3a83a800000405c05f3a73a700000402e0313a63a60000040100133a53a500002b07f0823a43a400003c0600673a33a300003207d0833a23a200003206e0743a13a100002907d0823a03a000002906006539f39f00001a03203539e39e00003106d07439d39d00003105205939c39c00002805f06539b39b00001305205539a39a00001302802b39939900004406b07639839800001705005639739700001704404a39639600001105005539539500001103903e394,
0x3db0000f00f10f204b0f000024824324706d06d00003227f2881341381352a728800021a23623f19b36621a0003d43060310003d93053060000b30b43d43d40000ba0bb3d93d90000980b00b13060980000b70b83063060000ae0af0930ab0ac13927f03200030e3110b030e00009202e0310323de0920000910100110133dd0910000900040130313dc09000008f00401002e3db3db0000a90aa3da3da0000a90aa3d93d90000a90aa3d83d80000a90aa3d73d70000a90aa3d63d60000a80aa3d50a80000a80aa3d43d40000a80aa3d33d30000a80aa3d23d20000a80aa3d13d10000a80aa3d03d00000a80a93cf3cf0000a80a93ce3ce00003c0600673cd06700003206e0743cc06e00002907d0823cb3cb00003106d0743ca06d00004406b0763c907600001e06b0723c801e0000170500563c70170000110500553c63c600001103903e3c503e00000806b06e3c43c400000803903c3c33c300000801701a3c23c200003805c0673c105c00001605c0633c001600001602e0353bf035000,
0xab0b00b227d27e1700f30000f30f00f000037c3621060f70000ab0ac0b60973ce0f60000e42262212252e10e80000e43bd03e2163bd0000e80e40e40000931391382862860000ab0ac0b70b93ce0f500004b0850fc0850000f02510f50f00000f60f50f70850f50000f00f30f30000ac0ab0b10b426709a3de16d09a0003d93da3da0000931391341382ab3db0000930ac0ac0000930ab0ab0000933db0970930002673d40f43201033d40000b60e90e900012c1462f012c0000313d43d30993201541540000b90ba37135e1060e90000b20b33350f400024601c0f901c0000f40f30540f30000a40f000e0f40f30540a400020b0a50ea0000ea0eb2260eb00023123e0eb0e60000e40e90e20e62310e40000e30e423c0e40002342330e90e90000e50e70e82330e80003ba0352212272280ec02e0003d73091bf1c230c30d1753de00009909a0990000b00b22670f20000ae0af2673ce0000f80fa04b2560fb0db08714900013e1493cf3cf0003cf3ce0ac3cf00013713529f0f10000933db,
0xe42202200000e421c21c0000e421b21b0000e40020020000e42172170000e42162160000e40f020f20f0000f00e420e20e0000f00e420d20d0000f00e420c20c0000f00e420b20b0000f00e420a20a0000f00e42092090000f01d91d90000f01d81d80000f01d71d70000f01d61d60000f01d51d50000f01d41d40000e41cc1cc0000e41cb1cb0000e41ca1ca0000e41c91c90000e41c81c80000e41c71c70000e41c61c60000e41c51c50000f019c19c0000e418b18b0000e418a18a0000e41891890000e41861860000f01621620000f01611610000e41551550000e41531530000e41521520000e414f14f0000931391390000931381380000931371370000931361360000931351350000931341340000f01251250000f01241240000f01231230000f01221220000e41181180000e41171170000e411611600009310c10c00009310b10b00009310a10a0000931091090000931081080000ab0ad14a29a14a00013d13f2a50e20000af0b30970983063de00017c17b15b32d32d0000ac,
0x29b29b0000ab29a29a0000ab2992990000ab0ac2982980000ab0ac2972970000ac0ab2962960000ac2952950000ab2942940000ab0ac2932930000ac2922920000ac2912910000ac2902900000ab28f28f0000ab0ac28e28e0000ab28d28d0000ab28c28c0000ab0ac28b28b0000ac28a28a0000ac2892890000ac2872870000ab2812810000ab2802800000ab0ac27f27f0000ab0ac27e27e0000ac0ab27d27d0000ab27c27c0000ab0ac27b27b0000ac2782780000ab2772770000ab2762760000ab2752750000ab0ac2742740000ab2732730000ab0ac2722720000ac2712710000ac2702700000ab26c26c0000ab26b26b0000ab26a26a0000ab2692690000ab2682680000ab0ac2672670000ab2662660000ac2652650000ab2642640000ac2632630000f02482480000f02472470000f02462460000f02452450000f02442440000f02432430000f000a00a0000f002f02f0000f02402400000e42262260000e42252250000e42242240000e42232230000e42222220000e4221221000,
0xac2f02f00000ab0ac2ef2ef0000ab0ac2ee2ee0000ac2ea2ea0000ac2e92e90000ac2e82e80000ac2e72e70000ac2e62e60000ac2e52e50000ac2e42e40000ac2e32e30000ac2e22e20000ab2de2de0000ab2dd2dd0000ab2dc2dc0000ab2db2db0000ab2da2da0000ab2d92d90000ab2d82d80000ab2d72d70000ab2d62d60000ab0ac2d52d50000ab0ac2d42d40000ab0ac2d32d30000ab2d22d20000ab0ac2d12d10000ac2d02d00000ac2cf2cf0000ac2ce2ce0000ac2cd2cd0000ac2cc2cc0000ac2cb2cb0000ac2ca2ca0000ac2c92c90000ab2c62c60000ab2c52c50000ab2c42c40000ab2c32c30000ab2c22c20000ab2c12c10000ab2c02c00000ab0ac2bf2bf0000ab0ac2be2be0000ab0ac2bd2bd0000ab2bc2bc0000ab0ac2bb2bb0000ac2ba2ba0000ab2b92b90000ab2b82b80000ab0ac2b72b70000ac2b52b50000ac2b42b40000ac2b32b30000ac2b22b20000ac2b12b10000ab2a12a10000ab2a02a00000ab29f29f0000ab29e29e0000ab29d29d0000ab29c29c0000ab,
0x1b300026926a17415a27d1b30003120b829637b1943120002b42b13851ba31200023a28e2920b50b70b809835e2b10ae0af1b61b31b827d27415815c15a3122920000b60b90ba35e23a0000ee2dc0e60e600023823a0ee23800022022121b2d32272280ec22800022521c2233690e40002fe2ee2562560002222e82e223422d0eb0ab0000b91af2970ac0003d93d83d80000ac0ab3d43d40000ac0ab12c12c0000e41541540000f001c01c0000f00e40ea0ea0000e40eb0eb0000e402e02e0000ab0ac0f20f20000ac0ab3ce3ce0000ab3cf3cf0000ab0930f10f10000f006d06d0000ac0ab0932882880000e40f00a70a70000e40f00a60a60000e40f00a50a50000e40a40a40000e40a10a10000e40a00a00000e409f09f0000e409e09e0000ab0930960960000ab0930950950000ab0930940940000ac2fe2fe0000ac2fd2fd0000ac2fc2fc0000ab2f92f90000ab2f82f80000ab2f72f70000ab0400400000ab2f52f50000ab2f42f40000ab2f32f30000ab2f22f20000ab2f12f10000ab,
0x9a1060e50000e923a24618918f18d2f02a31291280f90e70000930b60b90e923a2451063720e30002b12b32b41ba0930001391382ed0f00000f63d80f23ce2670993201522640000b80bb0f62960f23da3ce1ad37a24724837b09b33632110309a0000b109a09909b09b0002640b80bb0f62963da3691ad3690000920b116b0f63d80f23ce2642670991522640000b50b735f16b0002362340ef0ee23d2920002d42d31741740001742362340eb0ee22f23d0ef1740000ec22d22f1741740002921361392d500220f0a20a30a40ea2f017418a28e0b50b70b835e2b12b31b617400010618a0b82b12b319418a00029637b19418a0000b60b90e923a2450a710637201c0f90fb0b804b0fa04e1321741942a12a01b117400037f29c1b21740002e82e620d1371352380ef00220f0a20a30a40ea0e62921063120b60b90ba0e93720a70b818a19601c0f90fb29f2ee04b1b21b00fa1251322a229a14001f1981b332226926a2741742920000ae0b00b13223de28a16b3220001031b30ae0b0303,
0x1b33222762772751821b30002f01b11b10000eb0ec23406f00022a22f2920e520f3120b60b90ba0e923a24510618918d3720b806f0f02f014d1b129a2d718f2d700012312a3700181291942a13801b11b100013e14b2e014d00023806f2f02af12317f13637014d14b0e618e2a029f01f1c306f00012a0181942a12a01b137000012a1403732a31c012a0003cf2d72af00012317f12a1403732a41c01981c43812a30ee13e13218e2af0fc12917f00017f14b0181942a11b13802a012917f00001829c1c00180001391341382d814417f06f00017f29d0181c319806f0ee19617f00019406f1bb1961b82dc2aa13517f0003802561290e629f01f2a21b219812806f04b0fa1321b332227627726917f17517e28a06f00001320d2383701391382d814415e1063123120000e40922b12b40b10b41ae2640b50981a80af36027118115e32715e00018a0e42b12b31b61ba1b93703700000b80bb0f60e43da3631af0e40000f036918a0130000ef23822b0f02dd2e113513613e13a2eb0e30e7369,
0x2db0000b70b92d71280001360e30b80f62d70b90e923a3de24524610618918d2fd1231290f91280622a43731c41982751033033040ae27d27e17c3040002962972981b92d700006f22a22f2d72920f32d61b11b10003320ee2db1351361b11b10001bc1b10b72962971ad1b10001b80b50b80930f014420d23815e3721061b10000f63da1b80000b81a82b41a80000b60b90e923a3de2452461b110618918d2ee3721231290b80f917a1280621bc1bb2a43730fc1b81981c43770f004e2751033033040ae09516927d26d0571791bc0002750ae0b132127500026c27527d17c27500022b0ef20f3120b60b90e923a18e0903de24510618918d3720b81b313f1b12ee12333217a0f02ed1292a013714c29e01f1bd1c42aa33200021001c1b100012317a12929e2a21bd14033201f1381372a02aa1c43320000f93801280622a43731c417a00029e29f01f1c21983321033033040ae15c27d33200032226927527d17a17b1763323320001b11391341380f014401819438025612929e01f1bf198,
0x22c14d0eb0ee2da13813727f36917732610327b33924712519a0b50b816b37210619a0003610eb0ee22a2da13813714b2d92383690903de13a19a0b50b80980920e316b0ae0320b410627d16917c3723282471033393610000f63d83d91b835e0e910618918d18f24524629a2a92a12fd12a0e71bb2dd01f19a19a0000b70b90f62962983691b61063d709a36900022b2d913e14b0902da0b70b922a0f62960ed1ad1ae1ac20f36110629337b37a1b618b1991253d72ab09a13619629f3610000f32d61231230001230eb0ec22b2d90ed20f23f3031230003030b70b92962971ad3030000903de13f3270f63d91b835e18e1061892880ae32230310330300003127d27e17c17b27f1341382da19029d2ab2881ba1673112880000b50b80980920ae0b427d27e17c18033a32710332700022a2da1381371280903de1230b50b80980e30ae03227d27e17c1230000f63d83d92d735e0e910618918d2452462fd1232db1363041290ee17a18e1230002db22b18e2d929e2a014c13f1bd01f2aa1c4,
0x23423d2d82dc1441352e42d90001b12d92d90002d914d0f32ef29e28f3080eb0ed22b2d900013913f0e828f00024626b24f0620fc28f2dc22b0ef0ed22f2132da0fd1381330e812813f3de0e33270bb0f62d735e18e10629e2a01b91c237f29e00013632612f2d81380e30b80bb0f629928f1bf1063813771b928f0002d922b0eb2dc13630824626b24f2ee3262d81380e30b80bb28f29a10618f09a2d90000e93083080003080e30b80bb0f63ce1b80f229809b3211033350f42872891773080001380f02da3080b816b2b42b11953080000f62963ce1b80f21ad1ac30830800024612926b0fc0623260002dc2dd1382dc0003d40b13211030f428715815b3083080000f90fb0fa04b26b0002d90ef2352d900022a23b0ed1b100017422221720b0a20a30a41231740001b112312300012326b1230003610b00b227d17117019a2d913e14b2da22a0eb0ed20f3690f20b923a18e19026b2ae13628a0b432610316033a26b0000b50b80980920b432610327b33933a12516609636900023822b,
0xb80bb0f629023a35e2963ce1ad30230929715515b15f14d28313413a0e829000010626f0b918f32229029c14d2900000b30b428728a17617715d17132c15d0000f33de3050b428728a17617715d32c2900003050ae30c27e3d01803050002e72e21391341382352e80ef21f23423b0eb2783080911442900b80f629110626f0b932229d1b229c14d0f33de3050ae30c27e3d018029100019119337c03d0623781c030a32230b30c1721803de3d032200030a0ae0af30b27d15b30a00030930a15f30a0002961b81ad37c37a24426f00023a35e2912963ce1c01ad30230a30915f2910000920b116723a2902900001950b60b93d80981881860af09527d26f16a16715d17132c1670002b42b11951950000ba0bb2902b42b11953080000b30b427828728a15d2780000b50b70b816b3721062d900017422622520e3082d91740002d92172d32d52351391380ef2e823b23423d2d82dc1441352e42d90000a20a30a40ea2d92d90002220ab2d51393080002d92d32d52351391380ef2e823b,
0x3342820b816b18818618707e2820000f63d93ce26a35e18f28200032a10328213a1283de16e0ae03228033917c13a00009709830616e00027a16e28328228200032032a32b16832a0001031582823380ae0af3392820000970983060993383370b12452463362fd12633800009532010315214f33916e0000ae09509500032d16d16e15527a27a0001391380ab2ec29123529100023520b2350000e82e01380e800013413a0e828500028332d17b2ec28513732d0000ef0ed02615d0000b30b42872891772890002350ef22b0eb21e15d2350001220f00e815d0b80bb0f615b15d00015b0b30b428728917715b0001673052961b83ce0f22d72901ad3213d114d13a14f30915615b28315b0000b923a18f10632229c14d0f33de3053050003ce0f23d32900000b11671b83ce0f229809b1670000b923a18f10630c32218029c14d0f327e3de1670000920930b10b40b60b93d80980af27d27f16a17c16933933410315d00015d2900920b13021671340e80e313a1222ef12200023a16b264302,
0xb92962981ad1ae19436f1940003d30ae0b10970983060920b90bb2963091ad3d300015a27d0af3de0970983d30b92682981b609b3d30002a503228132015a15a00017d15c3332a50000b00b227f27d17d15c17c33127a0000eb0ee21e33400022620e15d23b0e82912e728922220b22b0eb21e0263342910002a52ec13727a0b00b20f327f27d14d28517d17c16f3391033340970980f20b90ba23a18918f3d83092a91bd3340000f516916633415f0b816b18818618707e3340000f63ce3d93d823a18918f30b2a91bd15f00032a10327a0ae0af27f27d33917c27a0000970983060b912829629814d2851ad1b630915f27a27a00023513613f26a2a532a10315615f3390ae0b13d12a50000b00b20f317217327f27d28533916f1031400f50951693342a50b816b18818618707e2a50000f63ce3d923a18918f30b2a51932a50000970983d226717e1810ba23a18918d18f2790912a314014000013a0b00b20f327f28028517d17c16f33910328209709826726a23a18f26a0000f5095169,
0x1290000b816b1861883db2b41903d10000ae0b13203d114f1571512861570002892f032a3233230003231663230001660ae0b10970983060920b90bb2961ad36210637a09a2431660000a80af0f527f27d09017d17c16927e13e2a10f333910332b3331661660002432472d90f30003200a80a80000b00b20f327f27d17d17c16f2b222a0ec1660f20ba23a19030d1691603233230000b50b809816b16916618818607b1901992b31660002ec14d1371253391033243330f51691662a10b50b816b18818607e07b1a71b02b23d62b11b62b20000f63d93d830b30d1bf1c22a12a10002432471252d90f60f20b90ba23a1893d830b1bf1bd2a912500006f22f23422a32a0b00b227f27d17c2a532a00032a15c0ae0b10970983060920b90bb29618a1ad36232a0000a80af27f27d15c15c0000970983060a80991520a80000af03227d17c3d30002e22342e813613928927a3d31940ae0af03227d17c19400022b2392e22e82321361392892e727a3d31940ae0af03227d17c309000097098306,
0xf21ad3d40f70b10bb09227c0000b50b70b809816b0923d62b10ae0af1061861b51b62b31391341381a82f337314427101f18116511e27c18600022420f2d729100029124400a0e917124726b00f2d724d0370fd2d70003230fd2512f42f513814b2f82d71360b80e32d70002d93ce0f23d40b13363211031710002f02ee13924f01c00e2510e90fd3093232d90f62961b82931ad1ae1062b43620bb2910002470660fc3230002560363090000f90fb25603601c00024f01c24f0003ce26732115115100022817417400017421621c2090a219417400029133430915d22420f19420b3231940003231391341382ec22a0ec3d11713230002550b30b428728a17617717130e3ce2673211511710000b923a18918e19030e3db29d1ba30e0001292ee15723a18918e1901063db0f119b3802152552fc2550003ce0f20a81571570000f02ec2362ec00022a0ec3d10f61293ce0f20a81571290000b90ba23a18918e1903d80911063db0f12a719b38012937e0e924326b0f702a1bf1bd0fd2a912f,
0x3751391341382ff2f316e03211a11b36f19d0b50b818635f0ba10637119d0000f63da3d93d837119c1a319d2a219d0000b70b92961ad1ae1ac36f2b61060bb26f36f0003400b70b90f62962981ad1b61a23753750002f32f711b16e0002890973400b227d27f17016433b3400003de16e27d27f1691643403400000ae0b00970983060970001392893d33d30003d30ae0b00970983063d30003d30b227d27f17016433b3d30003de16e27d27f3d316433b3d30002143230320002ee2ef0800fa00e0321171170001172143231170002d92fe2ec1390b92891a13de16e0ae03227d27b1640320000b00b227d27b27f1641a10003d60b60b90ba37110635f3600b819c1c01a50fc1a32b111711a11b2a21b41a12a729c14b11700029a3cf2b10002ec0b50b70b816b1863d62b11060771b63732b31a81393d60002961b82931ad1ae10636f2ec0002d72482460e30e30000e300a2ee08000e0fa0e30000e917127c0b50b70b816b3d62b11061b62b31391a83730770661860e30000f62961b83ce,
0xb70b80983d30920ae0af0b427d16510633c10316316417b3293250072222203023d300021621b35f17b00033b33c17b17233c0003710ba1a80933731380772f314427118116533c16500033f33b17b17b0001033210b11620991620002f13cf3cf0000fc0f80540f800033429115d22b2390ec21e0260e320c1bb0e300011a1bb1bb0001bb13913801c1bb00016e0f90fb01c24d01c0001862ee0322512470fd25604e16e16e00000f2f516e25124d0fd1860002ee2510fd0850322fe0320002892f000a2f40971bb0b50b80f32d935f26b03210600f3711860ba1bb00024811700a19d11a2892f40971bb0b50980af27d27f17d17c33133b10311a0000f63d93d837109110611b3601c030c1bb1c330b30d29c29d17518214b27e1bb00036c2a01bb1bb0001b91c330b30d18230b0000b70b90f50f62960f22983351b609b1033212f40001391382f504700f0772f40f811e2b636f11a2f13cf11a0002b60f63da3d937119e1a029f2b60000b50b835f1063713730ba1a82b60000800fa00f,
0xf634d34d0000f634c34c0000f634b34b0000f63493490000f63483480000f63473470000f63443440000f63433430000f63013010000f63003000001f01ee38c23c0003883c31d838800009f38b0d10000f636a36321636a0002d62d42222d60001ed1eb09f38b38a2230d20000cf1e21e31081e12bf2170000022171c53930020000cf0d00cf0000d20d00d12070d00001e404f0cf0cf0000b70b929602f00024002f3ba24000023206f3b92252453ba23e00023123c23e0ed2310000b23de3de0000b50f60f60000ba0bb1921b536d1b50002510df0de0800de00022f2330eb2330000b80bb37d37d00003632303600010635f0b80bb19c35e2242222d52e70ad0910b30b40660fc0361a33cf12412e2a01503601c01c41c32b10f12991bd1b92ac2aa0e212400022e0eb2322690ae0b03073211c015015915314a28415000027f26917715932f2690000661a53cf36012413130727f16c17826e0660000f02e70f00000ae0b03213071503070002f23cf3cf00037d37c1bf37d0000b5,
0x3752f40f83da0373d32f400013913811f2d80ad14317411f0001002ef1462bd2ee11c0800fa2512fc11f0ef0c222b10a0eb38e21011f00026b0fd25111c0001e31ef1d938e26b0fd2332510ef22b2dd1381f21002ef2ee11c2dd0002dc2d80ad1421741f20001f22f02dd0ff2b82bd1422dd0003ba3b924520800010020e2f03a91d91f20000eb23e0a620e26b3a91d923e00022239122d23200023222d0eb22d00022706f2270001f21f30d51f30002081fb2060d61fb0001e71e838b0b50001ed1eb38a0f60000f61241240000f61651650000f61621620000f609b09b0000f63d83d80000f60f70f70000f63da3da0000f61541540000f60990990000f621a21a0000f63d93d90000f60980980000f63d73d70000f63773770000f63763760000f63733730000f63723720000f63713710000f63663660000f63653650000f63643640000f63633630000f63623620000f635f35f0000f635e35e0000f635c35c0000f635b35b0000f635a35a0000f63593590000f634f34f0000f634e34e,
0xaf0f526334b0ba0ce0003c32481d83c40d30d51cc2020d60cc00024300a3c30d00000cf0d00cc1e909e09e00009e09d09e0000cc0cd0ce2020cc00009c1c51c50001c50cf1c500024424524f1d63b43b40000eb0ec0bc22b1f80ed0c323f0bc00023122a0c30bc1f82e100031322a22c0ed3130002b92e110027b1031023283131693130000b80bb1b81721720001741432bf2e10ff13c2ef2e10003cf1000ff2d82b91382b90003d70f737d1ad1053501720002262251b12080ea20e3a932e32e0001182d935124624f1d626b3950621fb0a80b90ba23a3de3d81063731c01720b432e0ae0b027032e00032e34133a17732e00010310231931817c17032e32e00009730c31c3d017231a33910217200018118031c34210231c0003ce0f22700b10b40a80a80003213361032700000e91713510002450361d70e92dd11f2bf0ff2f02ef3cf0ad2f413c0e81183750b30b42700b80bb37d29810610536b3511c21180003d33ce1b80f23351623750000b70980970900950963d30002ee289,
0x35c0cc2222201c80a43b920824524624f1d62252380ce10435923a0e40b73853843d71b638400024400a2d822022122732810411836e35a03e0ba2473720b73673681ad35c00022322435b36424735c1ad1b937136e0ba36e0000b80bb3710b93673681ad11800011833a2652650002652222200a43a62453b90e910620d3200f53ce35f0b82650000981b80f21623200000af0b20b33200b200034110010310631c0a43a62453a51c923a26528e0af09826500022120a2282d43a61462472450362d53a51cc20f0d40d60c511c0fd1fc20202a0d50c620531c0003412262212253c40a42082461c93a53410000d03c33a624734100024400a3a53a61ef1c92470360d40d61fc2020d51cb20503e0ea20b1002282d41462d520f0c511c00f0c633a00008e0ff1021053280a42d80cc2221c83b90ce1d61180000cc2261cb3c40d30d51d92020d60cc0002440a53b92222d80002202210cc2441d50ce1ef1c90d40d63bd2021d80d53280000ce0980cd2630f20b33150ce0000b90ba34b0cd,
0xa43b920824624f1d62252f02ee0ce1431460fe2d632800024400a2d82202213280fe2282d414613c2d522403e2d22472480ad2fb32800009433a09400017733a34110035e33a00035c10410635e22031c35e0000a43a634724520d0b70b90f50f23353140b410132135e00035c22222023a0a43a624520d35f0b70f50f23353140b410132135c00035e35f0bb35f00031c0a43a624520d3a51c90e928e0b816b35c00008e0ff3011770001770cc2222201c80a43b91d63301041053593840f51013013010000ce0cd34b1010b70f531d0f233000024400a2d822022122717710410511838436e1013bd3012470f537217700032810132f3bd2471d80d30d52020d61ef0cd34b0b70f50f23353360b41770002232241c90cd34b0b70f50f23350f40b433032f17732f00034b34c0bb34b00026535c33a3411001030942222200a43a624724503620d0e937d3200f535f34710409400031c0a43a624520d3a51c90e90b23202740940940003412222200a43b93a624534100008e0ff10238435c,
0xba0b73673681ad0af0003280af0f52633710ba0af00009831c0b92630f21613160990b13280003713d931c0001050ce1ef0d80942020940003be0fd23803f03527c0000940f534c2d00b80940000982d00b92630f21613160990b10940001b83d919f2b11392cd2cb14a1482cf2d00002d02ce2b10ad2b10002231c90ce10410511835b35b00009428d28d00028d34127c28d00032831c0a43a624724503620d2ef3a53cf1ef1c90ad0d40d60e92020d51cb30109832027c35e13c1430fe2c827c0000f53ce35f0b810434c30100022020a31c3a60fe2472450363a53cf1ef1ed0ad0d42cd1fc1432c931c00024400a0ea20b3a53a631c1ef1ed2470360fe0d40d63cf2020ad2cd2ce13932800034124400a3a53a62d81c92472213bd34100008e3281011023010fe2730ae0b00b128d0cc2200a431d28d00024400a2d83362202212282472d43bd1462242d528d0003281041053840fe28d0b70b833a0cc2200a435932800024400a2d837222022122724736e3bd33a0003280cc2222201c8,
0xce0003c32472481d83ba3c40d72231cc3b90d824f3c206f0a70fb0f91df32f0002202212270d032f3c33c22472481d824f03f3c40d70fd2241cc04e0d83c61f62021df0f91da35a1053002cf1011020b70b90f531e0f23360b435a00037e10411835a3720ba0b735d35a0000940b70b935d37b19937e0bb1b634e37e0001052cf0b70b90f52630f20b33173161810b109916d3001ad1a634e30c0bb30000034d34c1c00b80bb2b11392cd2cb14a1482cf2cf0002441d532f32f0000af32f32f0002d033a32f10411836e32f00035b32f10132f00003e24733a10409435b0b70b90f51010f233631e0b433a00011835a33a0ba0b73673681ad33a0000940b90f52630f435b00034c3710bb0940001052d01c932f0ce1012d000003e2472481d827c0d70941012d00b70b90f50f233631e0b42d000034b1ef0d82d02022d00000ce1ef0d82022d00b90f52630f409400034c2d00b82d00001020af0af0000af2473bd1c90ce10410511836e0af00035b03e2481d80d727c0940af10411835a33a,
0x12d2c335a0001e71c61e80a328d1e91ea3471c600034735a34700035a34131422020a3a62472450363a53cf1ef1ed1f70ad2c90fe2281431422d520f0c82f803735a0002cd2c91432c900008e35a0fe2d20a42d82d12223b920824624f2252f02ee1431462d635a0002202212282d10d02d413c2441462d522403e2d22472480ad2fb2d200033034110031422022122720a2282d43a63a713c14614524724503620d2d53a52241cc20f1ed1f70d80c826b11c03702a0c70c620220510337d34710428e3643711841b63823470003473493481ad34700010628e3de0900b027427f1011031a509816a16931b33d0b41030003d83d91a41a50f72b01b91c236636b2311a50000b70b928e28e0000a43a624520d3a51c90e93010983200f40f22673140b110132131400008e0ff35a33000035a0a42d833035a0003302262251cb2080d72221c93c41d90d81f60ce1041053590b70b935d33000032f2221c83b920824524624f1d62380ce10410523a3590e43850b73d73761b63300003300ce102,
0x1482332922eb2eb00008e1d73ba1fa00028d31408e1fa1fb1f83cb28d0003cb2c53b920824624f2253c43c21cc06f0d80a71d00fb05f1e03cb00022322422d06d3c43c20800fa0a61dc22e05f2c50001f90df3b920824624f2253c43c21cc23306f2920a71d00fb0f905f1e004b3cb1de2c52d12f02ee11d3cb0000ff2c51382c32c11432c50002c62c512f2c500022322422d06d3c43c20800fa0a61db1dc1ce22e0dd0df0003471f91fa0df1fa00034131431400008e0df0df0000df2d10fe2c20df0002c224624f3c42f03c22ee11d2c20003b922322422d3ba06d3c43c20363c32ef1d90803cf1cb0fa0ad0d70a62c91f61ce0ef1202c62c21432c20000ff0df0df0000a01c81c800009424524624f3ba3c222522323306f2923c30a71d80fb0f90d71de04b0df0df0003b92232241c922d3ba06d3c43c20363c31d90801cb0fa0d70a61ce0a10ef0de1f635a2d52c61201212c00ad34f37d09410435916b0b935d0940000940cd34e2b41ae09400010534b0b70ac28c34f1a234f000138,
0x3141eb1ec1f31c70a41cc3140000a52221cc1cc0001cc2d81cc0000ea2d82d80002723a93a824724824f03f3aa3b90fd1cc20e3512380ed0ef22a2371322f02bb1380fe1f21cc0001001f22dc1382de1321472d617414213200008e3b920824524624f2252382722720002720fe0ff2f02ee1431462d62720002be2bd0a714613c1cc0760ed0ef22a2332370170ee25f04e37a10512c3de0900b027210110231f3391702720001980b70b929837937a1b937a0003593723731981980000b70b928b12c0000a51c80a50001c83a93a82483aa1cc3c420e12c0fe1002bb1c80002eb2d422d12c2d312c00008e1c80a70fe0ff2d11c80002be2bd2bf1460a70001cc1d93c41c800009f0a41c80a531431400028d1f01ee1ca1fa3a524524624f3ba20c0a726b0fb20e04e3140c51cc2eb0fe1002f02ee1431462c03140003143a72eb1fb2041cc0c60d81f93140000a60a70a70000d73a72002010620d826b1cc20e2eb3a70000fe1002bb2f02ee1f51381432c13140002d42d51461391742d30ad,
0x3612e0ed0ef22a2101ce12d2bb2ef3cf3b61460ad1232bb00035a12d3b612d0001e41ce0d41ce0000d83b61e520710c1b73b600013812d2da12d0002de1142d60ad12b35f1243da10437d1a834a3560641b71b70000b70ac2971ad35036510412b0002bf35a35a00022c22b1f20eb0ee2dc1372121360fc2fc12e12b12312e0003b920824624f2252381ca3aa1d601e1d83cb0ff2bf1391382032c10ad3262ce2c41e53260002032050d82030002f02ee2ef1463cb0002bd2bf1431382c10760001cc0d31f90d83cb07601e06f0ec0d923f05f0621e00f90d71df01e00022a1cd0d901704e01e00026b06205f23f0ec0e11cd0850d90760000ed0ef0762370ee01e3cb3cb0000d30d51fd0d30001ce1d00d80d71df3cb0000a508e3aa24820f3a91cb2d32eb0a50002eb2d522d2eb0000fe1002bb2d30002d42d52d31462d50000a53aa2483c33a91cb0a50000cc3141cc1f91f70a53c422632f1fb3cb0a50002482463b922d3c20801da0fa0a50001cb1d83c33140001c609d0a33141c6000,
0x13802e1f01d82033bd1c90762c11fe0ad1440d82ce1e52072c42ca13502e0000d90a72be2470d31f902e27c24d0470f93c60dd2310350db1ca1dc0d71fd2cc2ce14802e0000fe0ff2d22d200022322402e2d503f0fe0fd0dd24d0f902e00026b3bd00f2232242d50fe0a70dd0d31f90350170d80362310d90ee0e01d21dc0d70d90002483bd2241c92d50fe2bf1391380e12290ed0ef22e2300e01490770da0dd1f02030762c11da0ad0d42ce1fd3c40000a70d31da0dd0000ec0e122e0870e00e10000801da0fa0cc0001c808e3aa2d320f2eb1c80003c33c224724824f03f3aa3c40fd0cc31422404e1c83c61da1f92310f90d80ee1dd0d71e00dd2372300331c80000a42d80a52223260a500032608e3aa2d324824620f3a90e91ec1f01cb2031713260001d01fe0d81f72bb1712380ed0ef22a2372dc1f21351382cb2de1141472d61231421710001f71fc0d41f70003ad3b00f80372bb0003a80800fa2511d01d00002bb23820d0ed0ef0523b72371ce0771e50ee3b50d41d01d0000351,
0x2ce0ad0160000fe0ff2ef2ee1451462e507700000e0190fa0190000460a50a70d30cc1f90da0d807701621e1d30eb0d71d20160000360460350fa00e0460002083ba22d0360a50a70d30cc1f90da0d807705f21e1d30eb0d71d21c70000fe0ff2ef3cf0ad2e72e21460a50000a31c81c80000a52202211c72271c824400a3c41c80003c408e0c73c40000e61f02032ca0c83b324703603711c0f80c73ae3ad1fc0c700024820f2eb0fe1002bf1391382bc0473cf0ad1442c92ce1fe1e50d82c42071352ca2ca00002e0c80e60e60000e624725c3b31ee3ad1fb04f0d70d82010e600026b3ab00f2511ee1c91f73b30a70c60360370fe10810b3af0fc0c72282d41e510914513c1461030e637d1d22af0ad0920b10b43d331c0b90f50f22670993351610e600024820f3ab2eb1f70fe0a702e00002e2d20c803f26b3bd3c400f1c92033ad3c400024703f3b30351ca03f0000fd0c824d1e40c70c80003bd3ab1c93c40002483bd2241c90e13ab2292030ed3ad22e0770e02d20003c42d22bf139,
0x670002df1d120305c22422215d0672393aa0e11d10002083bd01924524603526b06f06221e05c05c0001c701904624524603526b06f06221e0670670003bd2241c922d15d0460a52bf0761381fe2c10d80ad1431d22e22c411b0460002083ba2241c922d24503615d0a52bf0761381fe2c10d80ad1431d22e22c411b1c70003a91d11d10002432473ba2df0001d12222083bd01924524603526b06f06221e05c1d10002df0191d124524603526b06f06221e0671d10003bd22422d15d0460a52391d10a70e12310d326b0e01f91dc0d80d71d21d10002083ba22422d24503615d0a52391d10a70e12310d326b05f1f91dc0d80d71d22df0002261cb15d23b1c706d1d13a922222b2080eb01902621e2df0a70d31cd0da1490db0540db0000fe0ff2ef2ee14513c1462df2df00008e20e3a91c700006d3a91d12461c71d100006e26b0360fd11c03702a3cb0fc0dc0da0ff0a70d31d11dc0d71d10001c70161c70000162330190772bf0a71391380d31f71cd1f90eb0d81d10d71fb2042072c1,
0xf40b115128a28a0002e72e51302e50000d40d71f80e10002df2083ba2242221c922d03615d1d33ab1cb2033343ad23900f0e126b1d30000962bf13805f3342390ec0e121e26b0e01d32030762c11fe0ad1430d82e21d211b2c41d30000a70d31f91dc0d80d71d21d30001cb23b0a70d31f90d805f21e1d30eb0d71d205f00005f1490540dd0da05f0000fe0ff3cf0ad2e72e21430960000db3341d108e3aa2d324824620f3a915d1ec1f020322b2390ec02621e0671371352e81392bf2e721710a10c0ad1480d82ef2e91d20d40803a81f71cd3ad0f82141b50961243b71270ae3790b923a3d810637d12400003707f1270ae3790b91243d837d1240002971b81ad1af37914a1060bb3643790000963b71270ae1a90b90ba2ad14a2991c109600003707f1270ae1a90b91243d837d0960000b70980900ae0960ae0000960950960002bb3512d91a90ba29b14a2991c11b50002971b82981a91af1c214a2a71b51a90000800fa0c92510800002e82ea1482e80000763b010a3b00002e52e6139,
0x2151f72e520f26b11c00f3ae0fe00015d2390ec02621e0672e810a1390d82e71d20ad1480d43cf2e91f82e51313b12e50003ad00f0f826b0fa20f2153b00ec0262150002bf1390e32c41f72bd1461432ea2f121f23928a2e915d13120f0fc0c803728a0002bb0761fe2c40001003cf0ad1430e30e30002241c922d15d3ad2390470ec3ac02621e1d21940fe1080671371352e810a1392e70ad1482e91b51b50002bf1382c12c40ad14311b1941940002bb0371fe0763b00fe0673b00003ab1ee1c91f70e13510e90a71e41e51090360fe1080d80d51d21f815d0ca20f0c826b11c03700f0c610b2f72e42342e30ca0000ec02621e1cf2e42e01942ed13d2e400021f0b331b1312e92e313c2e300019428a13d31b0000ae3750f23ce0b30b415132131b1010b30002261cb20e15d3ab23b1c91f73510e90a70360fe0e11e41e51090d80d50cb1d21f80eb0ca02621e0870c826b11c03700f0c610b2f72e51392e40f028a0870001301312e42e400028a0b816b2b418828a0001b80f23ce1623d4,
0xef3982332370ee1442482f013815e04e1df2f32f71113980000fd0fb21115e0002ef2121723cf3440ad13914614429515e1061440000851df0fa0fc2122120001c51723cf0ad2952b31051063433441b93440001c539339239120f06f3aa1d826b2103cb0ff1002b72d70001c538a3941ec3020001c52080d10a01ec1f30a732e38c23c3b438e3510e92332470362923a90c40ff1722ef3cf0ad10d0920b10b43022643751060b710e13c3de2d71651650001c539322639223c1ec0d10d10001c52242223933680001c51ed1eb0d209f1f00a40f62d822322422222d38720c3a51d72d92000d40d71f52040d83981f939723b2d51001c81b82931051063433681ad1f50000b90cd31c1051c80002001f60d82000001c53ba3871d73870001c50a209e1c81c50001c61e21e31e11c81c80001c821b21c08e1c800008e20924008e00012424400a1d308e20b25c08e00008733425c25c0000fe2472483510c82241c925c15d3ad1fb04f2030d70d81d225c0000ca1ec2031b53510e903628a0fe,
0xb42640b70983de3133130001c53932d72262d70001c50a623e1ec1f039d22620f3aa1d81eb3cb0ff1002bf2b80ad14312312300024f11c3510361eb0001c539422632e1b11f30d31f939539d0d81fb2010d723e0001c539322620f3942d73aa1ec2031fe1d839539926b2300a60a600009c09d0a20a323e09d00023c1ef1f11eb23e23e0001c523238c2212250a438a2082d81f320e32e3913a923e1d926b2103cb0ff1002b723e0001c52232222323921f30d322138b0a10a42d83870a620c20e3a526b1d92320001c51eb0d209f0a40f622338720c3a51d72d91c81b80f23ce2700b10b426709931514e1eb0001f536823c23c0001c523c22022109f3921ec23c0000a42d823c23c0001c516522523823c3021f73b43b90e920d2d70a01ec2e10bc0e10a71f423c0001f43aa3a92481f40001c50ff39820f2f01391381443962360c41f40d60d80fb04e2f30ad1111433092f71f40000fd0fb1db0fb0001c53960be1f41fb0c40c323f3960001c526b3cb2103960be1441fb0c31440001c5,
0x2f52ff11c0850850000363cf0fd11c0ad0372f52bf2f82f91421142891280973de27d27f27e17c0970001381432f52f50001c503e3891d83890001c538820f3aa1d826b2b72ef2f03cb13911c2510360852fc2fe1482510001c50ff1002b72b70000a42d82252250003132252380e020d3941ee1f73b42d70e90bc2032e120f3aa1d826b2d62ef2f03cb13911c2510852fc2fe1482250000ff1002bf2bd1461432d62d60001c50ef0ed23322a0be2e10001c50e10a72e10bc1e41e51090d80d50c41f80c323f0c22332370be2dc10b1003573aa3a92480bc00035724815e04e1df2f73570001c52121722b90ad2951053563583571ba3570001c50a63941ec20339523122a0ee0ed23720f3993aa1e41fe1d80d407626b0fb1db0ff10a0852f02fc1393940001c53b92463aa1d63942031d839526b2310620e00e00001c52081231ee1f73b43510e92470362d73131ec39d22620f3aa1eb3cb0ff1002bf2bd1461432d63130001c50e10a73a932e1e50ff1720d50c43cf1f80ad0c309223f0b1,
0xb93de0900b027b1023183191700b00001c51b82931051063463501ad3500002d93532ec09b1462ec0000b90ba3d831c1053533521bf3530001b80f23ce29329827010509b3501b609b0002012040d72010001fb04f0d70d820104f0002df3ba2451d73ab3ba0003ba0350193ba0000a33683b33b30001c52252202212273933923911ec1f02031fe1f73950d82310ee25124400a38920f3b33b30003a43b32472bb3b30001c51d82b726b00f0970852bf39f2382370c12073a42b31ba0b90ba3711051063543633621c13a400024d1e00fc2b30003cf11c2f90ad1142fb37713f3da0b81a82b42b31ba21a1ba0001c536d24d0fc2f81e013639f2300ec2293450b90ba37110619f36339f0001c50932f11131193da0b83721051063453450000b702f2981ad1b60f71190000ad1420930b80bb1b82960f71ad0930003cf11c2f90ad1142fb2d411913f36d0b90ba3711051063543633621c136d0003773da0b82b42b33721ba10636d36d0000b70ac2971ad3673771063770001391382f30ad,
0xac1ad36529700026b3cb1da1da0002bf1391382ce2c10ad0b40001c50a71080ff0b02f01391382ec2010d60d80fb10a0b40ec09002624f2e63cb2ee0f304e11d1461433500bd0b90ba2143d829b2992f71c11be1ab11e2a92ec0001c52362390bd0b40001c539e23306f23621e3a23a31e52070d40d80fb10a0362e62ec11d24f2ee2ec0001c515d3a11ee04f2010d60d81e41f90c00a723910810a20e20e00020e24400a3510b42473ab20e00020e3aa3a924820e0001d70ff20e0ec09002624624f0670fb2f03cb2ee04e2141382f50f31462f735011e0b90ba29a3d82991bf20e0001c520e23b39a1d435124624f3cb20e0001c52082df00a05c3a92261d415d3a123b1ee04f39a2220001c522422222d15d3a11f01ee3ba20c04f2010d60d81e41f90c01940be23910810a23b0ec02606710009000a0b43ad3ac0473ba0001d72d93531b80f23ce2700b10b42670993351610b40000903aa3a92480900001d70b02ec0900002ec2430f33533502ec0002ef2ec13c0192ee2ec0000ae350,
0x2c10970001c52332363a21e50d40fb1dc39b39b0001c53aa1d800e0ff1002bf2ba1391380ad2c11f739e2bd2361462ea2ea0002df05c2df00021e1f91f90001c504f20b0c222620f3343aa29b0a71f30d31f71f90d83992010260ec21f0c31fb2070b41f90001080ff2f013913800e2432470f33510a824f0b90ba23a18918e2ee10614614329b2991c11b01be1c229a38138204b2fe1472a214113b2ac29b00026b3cb00e1eb00e0001c515d22b0eb0c00261e40c20c20001c52082df00a05c3a92261b11d439d1ee04f39a04f00022221e21e00020e22620f33421e21e0001c521e1ee1f70e139e1e41e52332363a021e0001c52ec24400a35124703626b3ab0fd1d70370fc21e39e1f30d31f91dc3990c302621f0ec21e0001c506f23621e3a23a31e51dc0d421e0001c53aa2ec1f30d31f90d83992012330260ec21f2393a31fb20739a0b41080ff2f01391381da2432470f335124f2ee14614310f2970b90ba23a3d829b2991061bd1991b01ab0732a42131973822ec0002931b8297106,
0xd71fe0d81f60d409e20a3a51d51d82ef0ff1002282d414613c1452c71d50001e71da2ef0cc2ee11314613c1452c72ef0000d009e3a509e0001e11e71e80a23a53a62453a50000cf1d51d83c309e0000020d31e91ea0d80d71f60d70000021c509c1e10cf0b50f62230f600009c0a20a20001e109c09c0000020cf1e81e80000020cf1e71e70000020cf1e11e10000cf0020020000cf09e09c0cf00009d1e21e30020020003ba2160020020000a23ba3ba0003b321b21c3ba3ba0003ba2092403ba0003ba1f93ba0001c51f91ec1f020339d39c2262313342df20f1eb22a22c20b06f0ec3aa1d829b00e2bf1001391341381f81f72c10ad1431741f90001c50bf0bd0762bd2071d61f81462ce0d41e42cc1351303510192a73851721e01df0fc1f800028b16b1881062b53763851b938500023a18918e1902a72a700028b3d737918318418501f28b0000361300fd1300002ea24400a35124703626b1eb0fd00f0370fc0973ad3ae1f71eb0001c539b39e1fe1f70d80970ff1002bf2ba1380ad,
0x3c31f73b403e2471d83a62470000cf0f61e81e10a209c0021c538c0e11f73b438f03e3be20204e0d53c61ea2310c33c60000f61e809c1c51e10cf38e3a11f722438c2031fe0d83c320a20f3a51d826b2ba14824400f1363a10001360851360000852f503611c0850001e11e70f609c0a21e83bd0cd37236d1c824d2f813634513600009c1e11e70a20363cf0fd2f90371142f81361420931280ba0cd3711050cd0001382f52f32f50001e80f62cd2cb0ad1372f33bd0002ef2f03cb0d424f11c1dd0360f80851480001c51e80f60ff1002ba2282d41481462cb2ba0000cf0a20d03a51d83c33bd2443c30000021c50cf0f609c1e11e71e80a20b521c2230a338a0a41f73b43b90e920d3a63720f23ce1540b13163361020e90001e11e81e70a20b70b834c3721053720000cf09c0a21ed0f622022121b2270a338d0f60001c500209c1e81e10cf38d1f138c22322438e1ff0d30c41ea2290c30ed22e38d0001e80021e11c509c1d538e22323838c38d2031f60be0d42311ea39038d0000cf1e7,
0xf0853bd1191132f11422f824d11c3772f80001c509c0ef0ed2370c00ee2123cf0ad04013914302f1ae1ad2b40f70bb0ef00009c1e80f60a21192cd1121130403771dd04000009c0f61e82ef2930d41051061fd0e43673581ae2ef0000f60ff1002282d41451462cb1460001e11c509c0020be2310ee3902371ea0ef0d420f26b2af2c92af0002c924424f3cb2c90000a21e80f63d81b82f02b300f3cf11c0850ad3772f92c91142c90002f03cb08511c0f81df2f00001e80f60ff1002d42af0ad2c92af0000cf0f61e809c1e10021c50a238c0e11f73b438f2020d50c41e91ea0c323123f0be2d50ef0ed10026724815e04e1df0f92112f71381372f03bd2f82fa1151101111162a30b90ba31c29a19f1380001b82983462941aa1b629636713c18c0ac2a32a30001e80f62f32f70ad1112c92f70002123cf0ad3d81b80f23ce34637d2930920b126709926616126700009c1e11c50f61051063433461ad3460000a209c0b90ba31c3d80f71061bf36a3d80000f60cf0a21e81e71e10d03c6,
0xc322438c22e38c0001e72240ed2240001ea1f12211c50c30c30000a21e72291e70000d30021ea1ea0000a21f12211c50c40a200038e1f10d30d300038e0a21ff0a20002231c522709c1e81e138e38e00038c22422400038c2232230002211e11c509c1f11ef38c38c0001e72212272270001e72212210000020cf1e71c509c1e11ef0b538a2231e70000a20cf1f11f10000a20cf1ef1ef00009c0a20e922022121b2270a32030a20000cf1e11e71e80a23a122323824720a20d3a63721382031d80d62030002f80d60d60000020d60d81e90d60002af1fe1462f82f80002f82442461482f800009c0a23d81b82ef0ef20f26b]

theorem tm_45b : ∀ v, v < 24 → (Tm 0x45b).testBit v = true → v < 4 ∨ (7 ≤ v ∧ (0x45b : Nat).testBit (v - 7) = true) := by decide
theorem rm_45b : ∀ v, v < 24 → (Rm 0x45b).testBit v = true → 4 ≤ v ∧ ¬ (7 ≤ v ∧ (0x45b : Nat).testBit (v - 7) = true) := by decide
def desc_45b : descOK 0x45b d_0x45b_d3 d_0x45b_d4r d_0x45b_d4k d_0x45b_d5 d_0x45b_dg = true := by decide +kernel
def cert_45b : checkRef 12 12 4095 255 1950 57 (fullMask d_0x45b_fmask d_0x45b_d3 d_0x45b_d4r d_0x45b_d4k d_0x45b_d5 d_0x45b_dg) (inputs4 d_0x45b_d3 d_0x45b_d4r d_0x45b_d4k d_0x45b_d5 d_0x45b_dg) d_0x45b_chunks = true := by
  decide +kernel

-- params: depth 12 tokBits 12 tokMask 4095 perChunkM1 255 steps 604 chainFuel 117 nfixed 1179
def d_0x405b_fmask : Nat := 0x800000000000000080000000000000008000888ab0000000000000000000000000000000000000000000000000000000000101076000000000000000000000000000000000000000000000000000000000000022c00000000000000000000000000000000000000000000000000000000000000890027fffffffffffffffffffffffffffffffffff
def d_0x405b_d3 : List Nat := [0x7,0xb,0xd,0x182,0x882,0x202002,0x184,0x884,0x504,0x200104,0xc04,0x2804,0x202004,0x188,0x888,0x508,0x200108,0xc08,0x2808,0x202008]
def d_0x405b_d4r : List Nat := [0x40070,0x24030,0x84030,0x48030,0x108030,0x408030,0x410030,0x810030,0x420030,0x820030,0x840030,0x84050,0x104050,0x48050,0x108050,0x408050,0x410050,0x810050,0x840050,0x900050,0x9210,0x81210,0x801210,0x84210,0x104210,0x108210,0x810210,0x900210,0x49010,0x409010,0x421010,0x821010,0x841010,0x481010,0x124010,0x490010,0x920010,0x10260,0x24060,0x104060,0x48060,0x410060,0x120060,0x420060,0x840060,0x9220,0x81220,0x801220,0x104220,0x108220,0x90220,0x810220,0x900220,0x49020,0x421020,0x821020,0x841020,0x481020,0x124020,0x490020,0x920020,0x9240,0x81240,0x801240,0x84240,0x104240,0x108240,0x90240,0x810240,0x900240,0x49040,0x421040,0x841040,0x481040,0x124040,0x490040,0x920040]
def d_0x405b_d4k : List Nat := [0x33,0x53,0x63,0x35,0x55,0x65,0x39,0x59,0x69,0x71,0xb2,0x292,0x800092,0x44012,0xc0012,0xa022,0x110022,0x220022,0x11042,0x220042,0x400282,0x18082,0x808082,0x500082,0xc00082,0x44402,0xc0402,0xe002,0x444002,0x70002,0x380002,0x800114,0xa14,0x101014,0x44014,0x1000a4,0x8000a4,0x324,0x10124,0x800124,0xa24,0x100824,0x44024,0x220024,0xc0024,0x500024,0x344,0xa044,0x44044,0x18084,0x808084,0x500084,0xc00084,0x440204,0x44404,0xe004,0x406004,0x2a004,0x54004,0x444004,0xc04004,0x70004,0x150004,0x2a0004,0x540004,0x380004,0xa80004,0x700004,0x1118,0x800118,0x201018,0x44018,0xc0018,0x1128,0x40228,0x800428,0x1828,0x201028,0x44028,0x220028,0xc0028,0x10148,0xa48,0x1848,0x8848,0x80848,0x100848,0x201048,0x220048,0xc0048,0x300048,0x110088,0x30108,0x44408,0x804408,0xc0408,0x180808,0xe008,0x406008,0x54008,0x444008,0x70008,0xe0008,0x2a0008,0x1c0008,0x380008,0x700008,0x2b0,0x1000b0,0x8000b0,0x330,0x1130,0x800130,0x630,0xa30,0x2230,0x20230,0x40230,0x400230,0x1430,0x1830,0x3030,0x5030,0x101030,0x201030,0x44030,0x404030,0xa0030,0x220030,0xc0030,0x180030,0x880030,0x500030,0xa50,0x2250,0x20250,0x40250,0x400250,0x1850,0x8850,0x3050,0x5050,0x101050,0x201050,0x44050,0x804050,0x220050,0xc0050,0x180050,0x880050,0x500050,0xa00050,0x390,0x10190,0x800190,0xa90,0x400290,0x8890,0x100890,0x18090,0x808090,0x110090,0x500090,0xc00090,0x710,0x20310,0x1510,0x800510,0x11110,0x201110,0x220110,0xa00110,0xe10,0x40610,0x2a10,0x22210,0x402210,0x60210,0x440210,0x1c10,0x80c10,0x5410,0x44410,0x804410,0xc0410,0x880410,0x3810,0x101810,0xa810,0x88810,0x7010,0x203010,0x15010,0x111010,0x301010,0xe010,0x406010,0x2a010,0x80c010,0x54010,0x444010,0xc04010,0x38010,0xa8010,0x888010,0x70010,0x150010,0xe0010,0x2a0010,0x1c0010,0x540010,0xa80010,0x700010,0xe00010,0x2e0,0x1000e0,0x360,0x1160,0x800160,0x660,0xa60,0x2260,0x20260,0x40260,0x400260,0x1460,0x1860,0x80860,0x3060,0x5060,0x11060,0x101060,0x201060,0x804060,0x18060,0x808060,0x110060,0x220060,0x180060,0x880060,0x500060,0xa00060,0xc00060,0x3a0,0x8001a0,0xaa0,0x4002a0,0x8080a0,0x5000a0,0xc000a0,0x720,0x20320,0x1520,0x11120,0x201120,0xa00120,0xe20,0x40620,0x2a20,0x22220,0x402220,0x60220,0x440220,0x1c20,0x5420,0x880420,0x3820,0x101820,0x88820,0x180820,0x7020,0x203020,0x15020,0x111020,0x301020,0x80c020,0x54020,0x444020,0xc04020,0x38020,0x888020,0x70020,0x150020,0x2a0020,0x1c0020,0x540020,0x380020,0xa80020,0x700020,0xe00020,0x8080c0,0x740,0x20340,0x800540,0x11140,0x201140,0x220140,0xe40,0x40640,0x2a40,0x22240,0x402240,0x60240,0x1c40,0x5440,0x44440,0x804440,0xc0440,0x880440,0x3840,0x101840,0x88840,0x180840,0x7040,0x203040,0x15040,0x111040,0x301040,0xe040,0x2a040,0x222040,0x602040,0x1c040,0x80c040,0x54040,0x444040,0xc04040,0x38040,0xa8040,0x888040,0x150040,0x2a0040,0x1c0040,0x540040,0x380040,0xa80040,0x700040,0xe00040]
def d_0x405b_d5 : List Nat := [0x90e,0x80080e,0x916,0x926,0x200826,0x946,0x4906,0x40906,0x400906,0x801206,0x900206,0x204806,0x210806,0x810806,0x240806,0x91a,0x92a,0x94a,0x490a,0x8210a,0x10420a,0x2132,0x20832,0x200832,0x20852,0x4912,0x40912,0x400912,0x102112,0x108112,0x210812,0x4162,0x40162,0x400162,0x4922,0x40922,0x400922,0x82122,0x102122,0x408122,0x210822,0x810822,0x820822,0x840822,0x4942,0x40942,0x400942,0x42142,0x102142,0x84142,0x104142,0x48142,0x108142,0x408142,0x480142,0x210842,0x4ac,0x212c,0x812c,0x842c,0x248c,0x2048c,0x20048c,0x2408c,0x8210c,0x10210c,0x10410c,0x10810c,0x8420c,0x10420c,0x41040c,0x20480c,0x2000b4,0x2134,0x200834,0x2154,0x20854,0x2494,0x200494,0x4914,0x40914,0x400914,0x82114,0x102114,0x104114,0x108114,0x12414,0x102414,0x410414,0x204814,0x210814,0x820814,0x240814,0x840814,0x2164,0x400164,0x24a4,0x204a4,0x2004a4,0x420a4,0x2040a4,0x2400a4,0x4924,0x40924,0x400924,0x82124,0x102124,0x204224,0x408424,0x210424,0x410424,0x210824,0x240824,0x24c4,0x2004c4,0x2040c4,0x4944,0x40944,0x400944,0x408144,0x208444,0x410444,0x210844,0x410844,0x842044,0x200b8,0x12038,0x210038,0x2158,0x2498,0x20498,0x200498,0x21098,0x204098,0x240098,0x4918,0x40918,0x400918,0x42118,0x82118,0x102118,0x102418,0x408418,0x210418,0x410418,0x120418,0x420418,0x204818,0x210818,0x810818,0x820818,0x240818,0x840818,0x4e8,0x24a8,0x204a8,0x2004a8,0x210a8,0x410a8,0x810a8,0x820a8,0x2040a8,0x2400a8,0x4928,0x40928,0x400928,0x42128,0x82128,0x102128,0x48128,0x408128,0x12428,0x408428,0x210428,0x210828,0x820828,0x24c8,0x204c8,0x2004c8,0x210c8,0x810c8,0x420c8,0x820c8,0x840c8,0x2040c8,0x2400c8,0x4948,0x40948,0x400948,0x840848,0x4f0,0x2170,0x24b0,0x204b0,0x2004b0,0x420b0,0x2040b0,0x2400b0,0x4930,0x40930,0x400930,0x42130,0x82130,0x102130,0x12430,0x102430,0x210430,0x120430,0x420430,0x204830,0x210830,0x240830,0x24d0,0x204d0,0x2004d0,0x420d0,0x820d0,0x840d0,0x2040d0,0x2400d0,0x4950,0x40950,0x400950,0x42150,0x102150,0x12450,0x102450,0x210450,0x204850,0x210850,0x420850,0x240850,0x24e0,0x204e0,0x2004e0,0x420e0,0x820e0,0x840e0,0x2400e0,0x4960,0x40960,0x400960,0x102160,0x84160,0x108460,0x208460,0x408460,0x410460,0x24860,0x204860,0x210860,0x240860]
def d_0x405b_dg : List Nat := [0x2202c8a,0x220298a,0x220258a,0x3202986,0x3202586,0x3200d86,0x3002d86,0x720240f,0xa20208f,0x15000c8f]
def d_0x405b_chunks : List Nat := [
0x3403001201c01b0150590560350d70da3651ba1c90e036500005505001103e03801000300200133d3341a336500003f02c0420410370590560351d21d80e01d800007607304c04603b04e04d04208508104b07406f03305905603505705101f01c01b01505505001102b0280130030020010060e11c31da1d70dc0e00d71c933d33e1791a31e60980a41bd00005b05a04e05407606f0481dc1860df1dd0000730740420410370c40c61d80c400007707505a0c52283630c500007b05108608305904203a0300f20fa2100c500007707505a08407e03d06c05805402a08207b0272280ea0f61eb21c0f10c70000840820830420410370c80c50c71d80c800006c03a07103f07707505a0560510181bd1d31dd0d61d300008408607707505a0d00d11dd0d100005b05407606f04819f1990df25700005804105b05a04e07607304c25525710925500005405b07606f0481f21f910736400005804105b05a04e07607304c2252270f936300008a08b0ac0ac00008908b0ab0ab00008908a0aa0aa,
0x31431400001a01703c03906e06b00807507103f31731831916f3190000070b836a2dc00008d08b08e04204103702f02603c00803e0390110141132db1701673013030bc16700008c08d08b08e02b0650621121132db2dc0bd2db00000a0140130100040bb0bc30d36a00008c08d08b08e02e1121132da2da0001dd36736900007906a08007108808707806705c08d08c08e03e03801007006c01205605104a04501807705b07607304c3651ae1d41e00983221143341bb0d60d518f18d0f936500005436536818636736500007202207606f04808508104b0db0df1d736800005802a05300f0690610540650600291cc1c61cd32f36700005705101f04003d02208d08c08e03007405905603507706a04f07006c01202c02a01c01b01507607304c03e03801008708506800900700206706003c3660d70da3651141920c60e020320f1cb1c90e13201de1a633036500000209f1e11e100008504b08108002407607304c05905603503703602d1d71d10e10e01d536600005705101f04003d022,
0x23c00005905603505407406f03304003d02208508104b04804500d04904301007006c0120e01860dc1d30da1d70d33351bb1c200007c01908102408808007101301000407206f02201c01b0151c21d11d43310db1c90db00003a00603f01904e04603b04a04501823523c23e0fe2350000010070080ac0ab0aa0b70940b00b10920ad0ae25d0b700007e03d08405407b08608302f00303401205101f07607304c04203003b03a00608708506805905603501c01b01508d08c08e05703703602d1060ea1f210310a22f2371e91e13651d33683693661d80d70e11bc1b81de0e01c92031141bd0cc25220300005f02806506002907706a07006c01200c00500e00900205501301b00f08c08d08b08e00100705804f02501a01700808307d03205905203108007c0190c432b32f2030c720f1ec2072131a633f09d1981953141121132db1672da0b70b816630030c2ee16920300000100505d05f05c00406806604d07a08407d03c04e03f04a0430162dc3190b70b90ba30f2e025615031a153152,
0x2fd0db30516b1e100008d08b08e06606103302e00b11315a15831015800000505d05f05c0040ac0b90ba29b29b00001a01703c03906e06b00807507103f2c32c42c514636900000700a05f05c0040ac05d0b10b409529b0b309400006e06b01a01703c03900807507103f30230030116f0db00007b05108608305903010310a1e921f00007507104103f02c07607304c08525024f0ce1091a022400006206101508708506804904301024525a34934900005a05803f02c04204103705905603522521f2240f822500004002208407e03d0810800240f30f621e3350000510180590560350300ee0f817f1c200007b05108608305904203a03025510310a23925800007707505a25825525500005905603507406f03308808707806705c0380980db3351c223e0e03670dc1d31e032223e00003001203603402305605101802201f00d1ba1d00d60d236723e0001c223c1c200004904301301000408507c0463353311c433500003001203603402305605101802201f00d0541ba1d00d60d2186,
0x5402a1e90fe0ff25324310416624725300000f00904804507e07b02201f00d08508104b18317d0d30d40d21d731400006703c06301a06506002904103f02c3443413421d216600005903505605101804203a0302551080ff23909500003c03901a01700803f03b0193013001680b70000070b80b70b800000505d00108e08c08a08d01106e06b00806207706a04f06506002905705001e02d02501d1e10b90ba09429b0b036911010e2a82ae0b613e2b72b213c13c00000505d0950b20b329b29b0000061e60a42ec00008e08c08b08d06301606705c03806505f02804103f02c1131113153162ec16e3150001bd1e11e10000ac0ab08e08c08b08d06305c01606e06b00807107001c2eb0db35c1131113152e616d1bd00000a0140ac0ab0bb0bc35d2eb00008e08c08b08d06301606705c03801107107002402301c03f03b01907206d0201131113153162dd16d16c1682eb2dd00005903505605101804203a0302552582241080ff23922400006204904301005505001105b0530470bd158,
0x7108108002402c02a01b07607304c05705101f04700904a0450182152122162020fa0f822121e21b0f90ef1f11ee1e70fe21500006703c06306001a04103f02c01b07607304c07406f03304e04d0423443411d31d21850e10dc1da1f100000f05903505601802600c02a03008207b02705705101f08107901d3591ed1671661080ff2311f11e90a10f10ef20220200008407e04003d02208504b04a04501807606f04807006c01208607b05705101f0811061042540fe1072382c90f20ef1f635900000900700206c0080ab00505d0aa08d08a08e05f05c00406806604d07607304c03703602d06306001a0ac02402307107001c07206d0202001eb0a02ec2da25d0b20b33592cf1102bf2260f922216c2a41421432c92c900007107002402301c07206b01e16d16c30716c00000a01401301000408d08a08e0b40b52bd2ce1102da0000010070080ac0ab0aa0b00b10920ad0ae25d2db00005300f05805402a24124716616700003004a04505605101804d04b03605b05304704003d022058,
0xd04b0470210eb0ec2172170000080ab08c08908d26d10b22830230122516d0b733530100004203a03005905603507406f0331e92101080b733516730210530200001b01900e00a00900600207a07902602500108207b02722822016d2131f13012341ee09817609b1a51a40d822800007406f03307507103f3350f422022000005905603507707505a0b70f822836322800008207b04c04502708508104b05705101f05b05a04e03c03903f03b01901a0170080ab0f10f02230ef22730116826f3000a00a130100007904f07b05108608305900300106c06a00204203a03003c03906e06b00807507103f0981781770d90e21a31a71bc27727812730000002c02a01b22521b0b716d00006c06e06b07107001c01a01700801b01900e00a00900600207a07902602500108207b0271eb30216d3002131f12341ee09817609b1a51a40d83020000a00a61ee00004a04505605101808407e04003d02208508104b0fe0ff16710610425421200001501400e00a05405300f086083059056035088,
0x4c04508207b02708508104b05705101f05b05a04e06703805f05c00400f00e04704600a07606f0482072082090990f00f11b42230ef22717b32231f1d31be1bf0df1bf00000c07a07b00d08307e03303002f00317a17b0d40dd1b017b00000900202101d05304f00705705101f1a61a81a90d71a900009f0a00a10a100004a04505605101805b0fe0ff1f90ec00002201f04804507e07b00d08508104b0eb0ec0ed2230ed00000209817609b09b00004a04505605101805b0530470fe0ff2431b600006100c06602f08707a05d08307e0331b41b51b60dd1b400008808707803c03900808407e03d06105d00c1d31e033a0de1b40dc00006106607406f08307e03308808707818718b0dc0dd1e018b00000700200a00601400906703c06306001a03b01904103f02c05f05c00407607304c05b05a04e04d04208608305907a07900106e06b00807001206c07406f03321230121521720020b1e720d0a02ec3443411d31c11d23330e11dc1da0e21a533b2381eb2c90f434100002201f048045,
0x10e2b22b02b11422b100006906105802a05405300f0650600292482472413573570000590350560301080ca1920f200003c03906e06b0081d21b43243251d30e300006301a06502906706003c04103f02c32e32f3301d21d200002702c01b05805402a0560510180fd0a30e32462470ff0a300005408607b05705101f0810800240ec1f210310024e0a300005408607b05705101f0810800241a909809f1bf0a10a00a30a50f20ef0ec0fd1f210310024e0a500002201f07e07b04804500d08508104b0fb0fd0fc2540fd00008808707808407e03d0dd1d31e00de0df00001b01502402301c02201f00d2442490fb36800007b00d08403d08307e03304203a0303680d40de0dd1bc0dd00005705101f08108002425525810024e20700003c03901a01700802704103f02c34d34c0e324f0ef00008808003c03906e06b00807507103f2210f234d34e0952500f200001b08007e07b00d0ec1f01f40fd0f200005601808607b05705101f0810800240ee0f20ef21e0ee00000502a02606105d00c,
0x7206d02004001e01406208c08d08a08e06e06b03c03900806305c01607507103f30d35f11315f16130930616f2a005e35a0b50b636910e1102ae2ad2d01462d00000550500110130100040b800a0ac0aa08c08a08d07807706906e06b00829e2990b436935a10e14e2ae35a00000505d0130100b805f05c00408d08a08e00306305e0180200ac02402301c0b20b32992cf1101392c829814205e00000100704f05701e0550110560500170ac02402301c0b00b136912e2a029e29f1422a000007607304c02c02a01b02d02501d08d08c08e05b04a0e11cb1aa0f22b13561141f90c935600004008407e03d07901d08508104b07606f04804a07807706907006c01206306001a00a00900608e08c08b08d0e635710622d2541070c925b2383562340ef1121112dc0db3560000050b92b12b10000140530550500112e60bc2dc1612e90ef00001a01703c03906e06b00807507103f2e42e52e616f2e600005d0b800104f08c08a08d05701e05501105605001702402301c0ba29b0940b036912e,
0x8d08a08e00700a01401301000410e1100930b10b40b52ce12e00006e06b03c03901a01700807507103f2ae2ad2ac14609300000505d0b800100700206e06b00808807706a07904f08607b0510aa0b90ba29b0940b00920ad0ae30011511628126009312312212f12e26712f00001a01700830027630000007908308607b05103402f00304203a03006a00208407e03d06806604d04b03605905603504f08d08c08e07807706907006c01200505d06706003c03e03901101900e02c02a01b00a00900602b01305c0040b806505f0280260e31781770e20d91ba1b01bc1a70de3561db18a1d61920e41081e21143640db25b2380b90ba2b134433c1c01cb23431533e30f30a15c0db00002f00303401203003e03901122f23719233c19200005404f05b04003d02207807706907006c01206706003c06200900600a08c08d08b08e03e0390110490430100b804e04603b1f21e21141f936410425b2381bd34433c0bd2342d00bb0db1111132e731316a0db0000130100040b80ac0ab08b021053,
0x2801303e0390110560510180ab04103f02c0e635710610522d25b2383582340ef36a11115d16130830327116e22d00006502906703c0600aa04204103706203102e0040b80ac0490440110ab06806604d2cc2cd2611480af29a27017214800004008a08407e03d07406f03306e06b00808107901d07806907001206c03a07107707505a06706003c00a0060b808c08b08d00905302b02801303e0390110560510180ac04103f02c29c0930e635710e1061052c42c522d25b23814014614b3582340ef36a11115d1613083032a216e29c00000700a0140130100040b80ac0b10b40b529929900005408e05b04003d02204a07806907006c01206806604d06706003c00a00900608c08b08d02105302b02801303e03901101e04203704103f02c01403603402402301c06e06b00805605001703502e0160b80ac07706a04f1f21e21141f93641040c925b2381db3442340ef36a12e11115f16130830329629717016e0b51441422c529f29c13e29c0000140620b80ac0ab0bc0bd35e35e00008c,
0x1fa35300008608305908108002404005708d08c08e19210a24e0e60cc11430000005408407e03d0880800712550db1a51f236410625112f00004008108002408407e03d0e635724e1061a500003c03906e06b0083243251d31a300000300202602507a07900108207b0271a31a41a50d81a400003c03906e06b0081163243251d311600007904f08308607b05103401204203a03006c06a00208407e03d01b05905603500a05c0100040b808f08b0010070080ab08c08908d1781770e20d91ba1bc1a70de19218510812f1160bb2db2e63601110ad0ae26d30010b1160000ac0ab05d0100b808f01309000100700203c06e06b00803f01904e04603b06a05404f08c08d08a08e08407e03d07807706907006c01205f05c00403e03901107c07a00535e35d35f29929c0b00b20b33603610ad0ae30011511628028112412512214822d1f21e211436411010625b2382cf33c23011600004008407e03d07406f03308107901d07807706907006c01206706003c00a0060b808c08b08d00905302b,
0x25024f24e0cd10911425a35217800005905603508d08c08e03e03901107006c01217819210817711436433c23817800006705c03807807706907406f03334b35725b10517700008608305905603508502c02a01b07607304c0e20e018e1cb0e11a500008d08c08e04008108002408407e03d08608301b0510180590560351a51781140e624e10610a1980d60e019217800003c03900805505001101401200933a33d23617800006c00208807906a08607b0511a71ae0d91a700008407e03d08807906a0dd0de1ae0a100005418623c23c00005408407e03d0880800711a51f23641062511a500001c01b0150590560351c90e023c23c00008807904f08305908607b05103401204203a03006c06a0020a10982041a41a31781770e20d91ba1bc1a71d611609535320400001c01b0153000db11621911600001b08008407e03d30012f1a51f01f410630000003702d04d04b03607607304c1d51d60e11d600007507104103f02c08108002407206d02007607304c08523525825024f24e353109,
0x2f91130cd00000a0100b808f0010070080ac0ab0aa00505d05f05c00408d08a08e1ff0bb2db3600ad0ae2af25d0b20b32cf2bf1102af00000a01401301008d08c08a08e05f05c03102e00405d06806604d0490440110b40b52ce11010f2bf2be0b314a2af2af0000130100ac0ab08d08c08b08e03102e0040b804904401106806604d35e30d35d1131122f82e81721ff0001d317817800002a05300f06906105404c04508207b02705b04e07c04608508104b07a07900106502906706003c05a0580410ed0ee21c21621d0f00f12272142230a50a32041ff09f0a21161b417b32f3301d91d822700007706a04f0991dd3523671ad0dd11600004008107901d0860830591a71780c11ab1d60e235200007607304c06506002904e04d0420870850680860830591d80e132f1da1de0e217800004e04d04207607304c1781d31dd0dd1a51d81da0e11dd00005405705101f07507104103f02c08108002407207607304c08d08c08e08708506806405f0200a118623c1a71a51d60d7178235258095,
0xf60c83661de0d70e11cb0e00cd1922031f91773460f223d20300000322703c00803e0390110140120091e31f933a33c2361f900008705905603505405b07006c01200900600a08c08b08e03c03901a01700803f03b0191a21ff1083641f21f92382af2343162e90bb2e61123183171681f90000ac0ab08d08c08b08e03102e0040b803e03904904401104e04d04235e35d2e91131122f82e72e81712e900003e03804904301005b05a04e04d04205505001103302e00b0b80613123131731712e93101512e900000505d05f00408d08b08e00c06705c03803302e04804300b0b804e04d0420b90ba2f911315431631031117131600000505d05f05c0040b808d08b08e2af0b90ba30f2f91132af00008102408007c01904003d02201c01b01500505d05f05c0040b808d08b08e24e23d1042442af0b90ba30f2f91131ff00007507103f04203a03008108002407406f03307203102e01c01b01506100505d05f05c0040b808d08b08e23525809525023924e1050cd34624419a2af0b90ba30f,
0x600503002f00300200122707607304c02d02501d02c02a01b05903505601808607b05705101f0810800241783301b40df1ca3242052061fe09f0993521a71de0e11aa1cb0d70e01f921e0c02030fd3570ff10310024e20300007006c01222707607304c1a220320f0f92030000c00fd0cd1921f60c000005405601808607b05705101f0810800241f20c00ff10310024e0c00000560350860830590810800240f80fa21e21e00005404a01b2031f20c00f21f00c000008407e03d04a08508104b3350f60c02231f900004002207406f03308106c22708407e03d08608305907607304c1061041051f61eb0f60fa0c80f91f91f600006108407e03d07406f03308808707819a10610525c19a00006604d0870850680860830591db1de0e21de00004203a03003102e0041772352393461a200003e01006705c03806101506603407807006207406f03334834b24524b24c10517700008104b08407e03d08708506805705101f07607304c02c02a01b05905603522703102e00408007c019223,
0x2ab10f30e0000130100040b835e2de2de00000a03102e0040b80663190bb2eb2f630e15a2f600022703403007006c01207406f03303102e00401c01b01508504a0430163490a42372381053322441a034a36800004a0450180850fd3683490fe2121a034900001200901501400f2362400fd23600008305908607b05103002f0030e20d91b035200008808007108407e03d0dd1d31d40de35100008407e03d07606f0480880870780f60f722c21d00006105407807706907606f04821d22b0f722b00005001105505201307c07a00600500308607b05132832a1b21af0d91d000005705101f07006c03403001205905603501c01b0151ce0d71bb1ba0dd0e01c91ce00003603402402301c0590560351d01ce0e01ce00003403001222703703602d04003d02205805402a0810800240570520200c020e2221770f323525525809521c24e3510c000007006c01222707406f03302c01b05805402a0590560351a220f0f421b21c0f80c00001771a20952071a200006706006206101503c039008,
0x7807706906607406d03135e35d2f72ea17515a2ef15a00000505d0b800100706e06b07706a04f08c08908e05501105705001e0080aa0230b90ba29b0940b00920ad0ae2bc2ae25f13e10c2b02b226213a13a00008d08c08a08e01a01706b03c03900807507103f10e10f2d12bc2d21462bc00022708207b02705705101f08107901d09a0d80d71ab3680000510180590560350302270d60e017f18300007c07a00505101805905603503002f0031a43521b21830d60e01b01b000008807108108002402600c07607304c05705101f02f00303e03801003c03900800f08407e03d01c01b06206101505605805402a08207b02722703403007006c01200505d05f05c0040b808c08b08e3511d41d11b31850e10d72241b034823634d1833681062442450e52471671020a42372382400b90ba30f2e011218300008b08e05c0b808f0010070080ac0ab0aa00a01401301000408c08a08d2f61122de0bb2db3600ad0ae30e25d0b40b52aa2bd10e24000000505d05f05c00408c08a08e0b20b32cf,
0x8407d03c04204103710b11728628728812828800001a01700822734c0a40a622100005603508608305908708506808808007102c02a01b07607304c2242290f80fa33522a22121b0f922400006906805b22922b22900001b3351851d100007006c01222706206101507406f03320f21a0f421a00002402301c01b01504003d02224924410424900002f00303401206806604d01900e02c02a03008608305908807108108007607304c03e03801003c03900822702402301c01b01504003d02220620e2260a022b1d021d18b1b01833511c01851cb36817f0e21d41d10e122434823634d31434324924410422400004a04301605608207b02705805402a34a0e53430fd34910224734300022703403007006c01207406e03208508408808707807607304c03703602d04008b00a05c0100040b808f0010070080ab08d08c08908e03906b01707507103f0a42372383431a00ea22c0f92220e613a2f611215a0bb2db3600ad0ae26c10b10c27d27e27c1273430000ac0ab0100040b8055052013,
0x6705c03807006c01401200907406f03301c01505905603505805407607304c07e03d08402c02a06105d00c01b01900e07c04608508104b08207b02703c03900822717734b20f20d0f42190f821c0f90e71060ea24623223b21422310211634d0a60e700008506808808707807307606f04802c02a01b25a25c0e71072460e700006705c03807006c01401200907406f03301c01b01505905603505805402a06804d06605d02f07607304c04a04501800500308507c04608807906a00622709517734b20f20d0f42190f80e421c2562330f90fe1dd2052141821ae09a09d17c18200000e05705101f2270dd3661820d728509d18200007901d08508104b2210991a71ab2852231dd1dd0000840ae36008808707804007303703602d0ea28525c0e60e72522850000073600ae0ae0000013600ad0ad00005c0100040b808f36009236000000106e06b00807706a04f05701e05505001102d02501d0620230650600290ad28827812227a2791200af11a28528500008c08908d079082029083032,
0x22707406f03301c01b01504003d02203e03801000902105705101f1a909909a0a017d1b709d1a20c020f0f421934e2362230dd1d30da34c3341901960fd10035722300004203a03003102e00423509520723934634c00003c03906e06b01a01700807507103f34d34e34c25034e00001301000422700f00e00a2361953310a423a0fd22300000900f1901950fd19500000505d05f05c0040b808c08b08d0b90ba2f92e01110ea00007507104102c04203008107607304c03102e00406f03307408706800a00900600301b01507001205505008008505605101806c22703a00505d0b800108d08c08a08e01a01701103c03900803f03b01902402301c06206405f0201820e723525525825024f20723924e1093461050e925a20b20524420f0a033d19c1a00d61811932141640b90ba29b0940b009310e10f2c32bb2c41411420b62d51820000130100040b808c08b08e03e03904904401104e2e635e30d1122e72e816416400000a08c08b08d0bb0b72e61112e600001b01900e213335214000,
0x500307006c01222706705c03807406f03301c01b01503506806604d04a0450182231820e20d91bc0de0cc1962051a234c20f34b0e70f42190e42561920fe1820000a019619600000a00601401200922720b20d1a20cc00000607507104102c04203a03008108002407607304c06f03307405708708506801c01507006c01222701b00100505d05f05c00408c08a08e06703c06306001a03f22121417c09d1a71d619623525525809525024f20723924e1091050e90cc25a24420f1983572e616435e1de2990640b00b20b32cf10f2b92b613b19600008d08c08a08e01a01701103c03900803f03b01902402301c06206405f02009310e10f2c32bb2c41411420b62d506400000505d0b800108d08c08a08e01a01701103c03900803f03b01902402301c06206405f0200b90ba29b0940b009310e10f2c32bb2c41411420b62d535700003c0390080350e734d1b60e419219600007006c01222703c03900807406f03301c01b0151a234c20f0e734d0f41b621922122100000a00607006c012,
0x2df0de0000010b030e30e00008d08c08a08e01a01703c03900801104102c07107001c03f03b01907306d0282b810e10f2c32c42bb1451431412d62bb0000620490440110ac06604d08708506808307d0322f30b629d14a14d2b82b800006502906703c06306001a04103f02c2b72b92b61452f300000a08c08b08d07c08202908303208407d03c0420410370bb0b71111562f22f32f51702f500005805402a03703602d04003d02221c2220f319b00003a03f04e04a04501819319b19e0d519300007c07a00622700e00c00507e07b00d1b217c1b10d40cc00005f05c0080ae0ad0ac0ab0aa00a01401301000408c08a08e3331a22de0bb2db30e25d0b40b52aa2ce10f19600000505d05f05c0040b808c08b08e0b90ba30f2e01121a200008c08b08e0130100040b82de35e11230d2de00001c01b01507507104103f02c05f05c00408708506807607304c33521421917723525809525024f34725a1090d90000590560352292240f821419200008305908607b05104203a03008407e03d006,
0x25020723924410524400005f05c00407507104103f02c08708506807607304c17734725809525024f25a1091af00007c07a00600300e00c00507e07b00d1b21af1b10d41b100000505d05f00408d08c08b08e06301606705c0380b804103f02c0650600292c20b90ba2e01111122fe2ff2dc16e30b2c200000f00e00a00900623a2340fd23400000a0080ae0ad0ac0ab0aa00505d05f00408c08a08d06301606705c03806506002904103f02c2de0bb2db19c25d0b20b32ab10e2c12c22cc1452c200000a01401301000408c08a08e0b40b52aa2ce10f19c00007507104103f02c04203a03007406f03308706801c01b01505505001105f05c00408008504a04501807006c01207607304c02a02600c17723525525809525024f20723910910525a24434734f0cc3331961a219330e0de19c1a00d51bb0dd0e11b30de00001c01b01502a02600c08407e03d08207b0270340300120ac0ab01301008c08b08e06806604d03102e0040b80de1c923c1b30f60d81ba2f535e35d29930d2bb112172,
0xa03462260f91892372381052451a224024000005605105b06c22707104a0450180fd0fe0ff25719f1811890d518900003403007006c01223723824024000003102e00404003603402321e3460e624a34600006105d00c03c0390083553352090a034d35500001400903403001222720d20e21a3550d92c200007507104103f02c07607304c08708506825809525024f24410919625a24b00005905606705c03807006c01222707406f03305805402a06606203403503201a1af0f822917734b20f0f421c2c223624924b35535500002f00303403001222703e03801003c03900820620e0a034834d2361af00000a00601401200901301000405903503002f00306604d05604a04301606906805b05802a05404804500d06c22707707306d02803702d03603402304020b20d3452361af2292240f82062260a02442490e534a19f2591a21b22471992570d31811a135424022224a0e634a00008407e04003d02208508104b1061042541b200007507103f04203a03001c01b01507406f033095,
0x2a20f20e0f421a2193220f81d321c0c40c400007006c03403001222707406f03306305c01601c01b0151ce17e20f20e0f421a2193213511c924000007507104103f02c04203a07607304c06705c03805902f00303403001222705505001125509525024f2072392441091933222290e820620e0a034f0e800001301000400a00600500322705505001101500f01200902302101402201f00d2401ce18417e25524434520b2052140a034f2290de1c51b91c70d21c500003e03801019734817e00007006c03403001222707406f03301502201f04804507e07b00d08508104b20f20e17e0f41840d20d30d41d718400005605101505b07006c01204a0450182491910fd0fe0ff19725719f3511bb0d519700003403007006c01207406f03301502201f04804507e07b00d08508104b2372381911051970d20d30d41d719100003e03801000a00900622702c02a01b05d00c06806604d07607304c03403007006c01207406f03306206101524b2c217734822923624935520b34a22433521b209,
0x31d20b2051c50a01c500003e03806305c01602a02600c01c01b01507607304c01301000405b05a04e00a00900622717a0c40be1773481d324924c0dd3371b31c90e131d1dc20b1921af33700003e01006703806305c01602c02a01c01b01507607304c05905603505b05a04e00a00900622717a17734822924924c3383371d33511cb1c91d10e10f81dc1af22420b17a00007006c01400903403001222707406f03306705c03e03801000c03c03900820f20d20e1840f421a34b24c3341d30dd17a0a034d17a00005f05c01300403e0380100e83330de0d424c3313481840d400006101507807006207606f04824524c1071b224c00000400a00900600500322731b0c420b2051c50a00d400007507104103f02c08708506807607304c25809525024f25a1090de00003e03801003c03900834834d2361c500003e03801301000400a00900600500322703c0390081c50e82400c434831d23620b20534d0a00e800007006c03403001222707406f03301c01b01506705c038059056035058054,
0xf92220e624a2e10b90ba29b09430f0b01122bc2e22e32ad2ac16e16f1461411452a325700008c08b08e0ac0ab04904401101301000406806604d00f03302e00b0b82f61122e535e35d35f2e82f71721572e12e100000a03c03901a01700803f03b0190bb2e52e41682e500007006c01400903403001207406f03301c01b01506705c03805905603505805402a06605d02f07607304c07706a04f05b04a04501800622720f20d20e1840f421a22321918234b0e70f81860e421c0dd3512330f91ad18d0990d522109d17c22100007006c01400903403001222707406f03301c01b0151b41a409809f1b10d42352343371c524020f20d20e0f42191790a034e1c500000322717909c17900003e03801003002f00300a00900622704a04505605101805805402a08507c04608207b02717734822924922c2061af0a020b0a40fd0fe0ff24723f10224000005603508608305902c02a01b08506808808707807607304c0f80fa33521b22a22c0f922c00001301000400a0090060050032270c4240,
0x1004904401105b05a04e17734824022922c2362492062261af0a020b0be17e1992243203271dc34800001a01700800f00e00a0040be1d30dd2573391a91be31b0be00002c02a01c01b01507607304c05b05a04e1cb1c90e12241dc25700003e03801003002f00306806604d00a00900622705604a04401705805402a22117734824022922c23624924c2062261af0a021d20b31418b2571991f11660e53502471b235000007706a04f05605101805417e2241ad0dd1890fd0ff19919900003403007006c01207406f0330590560350542372381051081991890001ce17e17e00003022703b03a00603c03900809a09e17f1b833a2571ce17e25700002c02a01b07607304c22703403007006c01207406f03305905603505422425721b0f91891812372380dd10510819925700005604a04405b05406c22707707604c03702d04003603402300505d05f00400108c08b08e06301606705c0380b803c03901a01700807507103b01904103f02c07306d0280ac0e535019f1b21992573511811a1,
0x18218300007706a05804f02506906105400100505d05f05c00408c08a08e1ad1ac1cd3572e635e2990640b00b20b32cf2f310f06400006206101507706a05804f02500100505d05f05c00408c08a08e1ce1ca1ad1ac3572e635e2990640b00b20b32cf2f310f31c00000622709a09d17c17c00003c00803e0390110140120092270e31933243261a91b909a0e30000110140120092270e331c1a91b909a0e300002f00303403001222705505001122922c20620e0a034f34f00005f05c00400a00900600500301a01700807006c01222701c01b0150110d934720b2051a30a032320f3511c931c0e300000300100900706c06a0022271fe09820020109b1a31a934800007006c03403007406f03301c01b01506705c03805905603505805402a22701401200a00900601301000409f35034820f20d20e0f421a21934b0f824c21c2241a909909a0e30a034e1b91b723433134e0002031d23670df22400022709909a0c40a00e334e0df1950e300003002f00306806604d00a00900622703e038,
0x1ca1ad1ac18c23d2990bb2e511231831716823d00035e29929900000100505d05f05c00408c08a08d2cb0b00b20b32bf2f310e23d00008007c01b01900e08407e03d23d23b10623b00008d08c08a08e03c03901a01700807507103b01904103f02c07306d02809310e10f2d22d11461411452cb2cb00000505d0b800108d08c08a08e03c03901a01700807507103b01904103f02c07306d0280b90ba29b0940b009310e10f2d22d11461411452cb18c00003f04e03a22704a04501818818c1800d518800001b01900e04a04505605101808507c04605805402a08207b0270fd23b0fe0ff23f24710223f00005f05c01301000434734524c34500007507104103f02c04203a08108002407607304c06f03305f05c00400a00900600500307006c0340300122270741c534809f34e23525525809525024f2072392440de24e10910534f0d934720b2050a00e320f20e0e90e30000550500110e317c1a91831821ce33d0e300007706a05804f0250731ad1ac0ce18200001b1930a119831c064183,
0x1e71ce1841ee2060990a11ac1ca1c923d22920a0fa2f400000505d05f05c0040b808c08d08b08e06703c06301a06506002904103f02c23d0b90ba2f91111132dc2f42f02f116e23d00000a0080ae0ad0ac0ab0aa00505d05f05c00408c08a08d2f70bb2db2da25d0b20b32bf2f310e23d0000130100040b808d08b08e35e2f730d1132f700004203003b07506c07406f03307607304c05905603508706801c01500600500303c00801b0130100040b808c08b08d03e03904e03a22703f0490440110850e30c522521020c2110f434c3630f90f822a18821934523423f22e0a417b0991a90a133a18523b23d1a718c34735e2992f72cb1112e715b1551592e813718e13700007706a04f1ad1a71a700000100505d05f05c00408c08a08d00322707a08407d03c04e03f04a0450180ac0b00b20b32bf10e1301322ba1371352a113700000a08c08b08e03c03901a01700803f03b0190bb2e511231831716834700006206101507706a05804f02500a08c08b08e03c03901a01700803f03b0191ce,
0xf41662161f70f92881a528800001000402b02801307006c01400903403001222705905603505807607304c0ae36033133e31520f20d20e0f81f70f92881a531500006e06b00807706a04f05701e0550500110ad02d02501d3600620650600290ae27812227a2791200af27b27a00006e06b00807006c01223624c33b21223833f00005505202b02801305805402a07606f04807807706900a0080ae0ad0ac0ab0aa00505d05f05c00408d08a08e33f33e2471b210725b3152f70bb2db2da25d0b20b32cf2bf11031500000505d05f05c0040b80b90ba3152f931500001a01700800922705804f02505b05a04e07607304c3392341b61e71ee0990d61ac1dc0e12f000005101805905603504203a0300d60e01bc0d600008707a05d08608305922920a0fa20a00003002f00322705605101805805402a00c08207b02708307e03307a0a02061e30fd0ff2471e41020f51e52f100003c00803e03901100903002f00322705804f02506206101c01b01508707a05d08608305933a2362341b633c,
0x21d1802122531081671051eb1e10b90ba29b0940b036910e25f10b28128027f1271e100006106608407e03d07406f0330880870781f31f810610525c18000001900e02c01c01b01507304c05b05a04e04208608305908508104b05705101f03a05505001108902b02801305805402a02f00303401206804d03007606f04806c07807706900922700505d0b800106005f05c09106208e08c08a08d0660322f41d30dd2f01c01cb1c90e11dc1da1de0e21d70d71801d133f33d27a10b28833e31524722922c0fd1b220620e2261e910721d1eb25b13c1e735c0b90ba29b0940b02833620b614c11010e1362a913600005505004904401106906805b2c72c614c14c0000620550500490440110ad06906805b0af28328212928300000a0ac0ab03e0390110490430100b804e04603b2f70bb2db2dd35c1583032fd16a35c0000620ae0ad0b80bd3412dd2dd00006e06b00803002f00306c22707807706905905603507406f03305405300f05807607304c0ae36023423f0a433b2060991eb25b0f8,
0x1b21071d71eb27a10b28128027f12736800005804f02505b05a04e07607304c1ac1dc0e116b00003c00803e03905804f02507607304c05b05505001122705305905603533a33c1ce1ac0e116b18d0f830525316110816100004904405b05304706806604d05505001106c07606f04803022700f03302e00b0b830416016b17230523c0f71eb1d11071e915e2fa16b00000505d05f00400108d08b08e06301606705c0380b803e01101c01b01503c03901a01700803b01904102c07507103f07306d0280ac0b90ba29b09430f0b01132fe2ff16e16f15233c1c912e2c42c31411451462a32a300005804f02505b05a04e07607304c1521ac1dc0e115200001b01900e03f07306d0281d80d61c01522ed15200005905603507406f0331081051671d100008a0aa08c08908d06e06b03c03901a0170080ad0ae07507103f36910e25f10b28128027f12736900006806604d05905603507406f03306c22700505d0b800108a0aa08c08908d06e06b03c03901a0170080ad0ae07507103f22922c226,
0xec36436825b0ec00006201506906105407607304c03c00803e0390111ca1cd1de0e11d833a33c23616100005505001106105406805b07807706907606f04833f1e116112e16b1ce33d24825925b10712e00003e01101c01b01505804f02507607304c00505d0b80010aa08c08908d06e06b03c03901a0170080ad0ae07507103f33a33c2341b61ce1c91ac0e135f0b90ba29b0940b012e26010b27827727612712e0000ac0ab01301000408d08b08e05b04904401104706806604d06c07606f04805805402a00f05905603503302e00b0b80302272e635e35d35f30d11316523c18d3040f71601721eb18210724715e1082fa1e935f0000550500110302270690590560350f83051e916510816500000622703e03901101c01b0150ac0ab0130100040b808d08b08e2121e62a336833c1c92e635e35d35f30d11316116100005505001107304c04203a03008608305907606f04808508104b06c22708c08908d06e06b03c03901a0170080ad0ae07507103f16b1ce1d836833d0e11bc1670e2,
0x800710841ce1ca1cc0e13400ce1c42510d00ce00022703e03801007006c0121d31a709909a3341bb33400004502707607304c06c08808707808407e03d08608305d00c07406f03306101b05905603505300f05805402a22725b2561011091eb25c10610a21f2320f41f31f00f821636321c3641d30d13652320000dd36436400008708506806604d08608305925a25610a25600008808707808407e03d08607b05106105d00c06c22707406f03301b05905603525c10610321f2321eb2590f423c1f00f836400002a01b02d02c02404003d02224624d10424d00005905603504203a03022706806604d2290f821022618021d24800003e03905505001105805402a05b05a04e07607304c33c33d1cc1dc0e125900006105406805b07807706907606f04824825925b10725b00000a00903b03a00600500307006c03403001222705905603507406f03303e03905805402a05505001107607304c0780770692f113620b20c20521417c1a70dd16133f12e20f20e1840f80f433c18621c33d0f9,
0x1ee1ee00001401200a00900601301005f05c00406906106c08808707808403022707406f03304a04505101805405603508608305902c02a01b08507607304c2321a909909a17c0a017d1b91b70ec34033123624c3330df1cd1de3361d31811e00d00e217f0f40a80fd0fe0ff1f20f80fa21b1fa0f91e000022707006c01207606f0481e80a82381b21070a800007607304c02c01b05905603504a04301604005805402a08508104b08207b0270122270e11cb1d80ca0e03361d61b20cb2472541021e80a80a733600022723f0a434000001301000424923b3310ec00003e03901107607304c06505f02804e04603b0ec24923b24d2323340dd0ce1e516133c1e40e13401c323200005805402a1cc1d81e400003002f00322708207b02700c07a08307e0330a01e32060fd1021e41e50f51e500005805402a05b05a04e07607304c1ce0ce1cc1dc0e10ce0000032270a01e31e300005701f08607b05108108002410010324e10000006206101505805402a07604c06505f02807308507c046088,
0x1222701301000401b01900e1ee0a733b0a91a720f1842953313511c029500000a00601400906e06b00807001206c22705505001107807706906506002905805402a20b20d1e733b1a709a1bb18133d0f71df1c23423621cc35134200001b3351f033500005400f05b05304707606f0482162180f70f700005905603500505d00108b0040b806806604d06005f05c09106208e08c08a08d0110f81740b90ba29b30f0b01132f92262753620b614c11010e2a836200006608c08d08908e0320ae28311c10b10d27527500000a08b0080ad0ac0ab0aa00505d08a00406804d06005f05c09106608c08d08908e0320ae2f70bb2e52db1112da25d0b20b32cf1102bf22630536228311c10b10d2751740000620490430100b805505001106906805b0bd2fd30517430500022701b00a08c08b08d0a71f00942950bb0b72e511129500001301008b00100505d05f05c0040b80ac08d08a08e35e29930d3691130b00b20b32cf29511029500000505d0b80010b90ba29b0940b03690940000092271e7,
0x7e05a05b07503a06c07304c07606f00a00900622703703602d04008508104b00505d05f05c00408c08b08d00c03d03804804303302e00b0b804e04d0422480f81cf0dd1cc1861c90e10f40f51dc18d2111eb23d10910720b2520cb1d71d635d0b90ba2e011114f2fb2fc2fa17123d0000ac0ab01301000408d08b08e06106603302e00b0b82f535e35d30d1131621632fa35d00006c01207107001c07704a04501807406f03305b05805402a07607304c1bb1cf18f0d50f418d21c0f91cf00007607304c08808007106c08407e03d22707406f03301b06105905603505300f05805402a24d1001092511eb10621f0f41f01f30f821636323c21c23e0dd0d121f00001200905405300f02302101402201f00d1b91c61c70d20d200007507104103f02c04203003a07406f03322701401200a0090060130100041e023525509525024f2072392440de1e51ea1053350a718209909a17c1ee2951b91b733117c00006e06b00833b1d33422952950000550500111ce33d0a700006e06b00807006c,
0x2f310f2f300004a04505605101805805402a08207b0270fd0fe0ff1fa2471020fe0001ce19719700001301000403e03901103b03a00631d3261b81d100007506c03a22708507607304c0c52252111fa0f91fa00001a0170081141d10fd1ef1fc3392120dc35116121200001401200a0090062270130100041a909a1b91b709d31d1fc00007006c03403001222701507406f03320f20e1ef0f41ef00003403007006c01401200a0090060130100042271e82372381d11a909a1b91b731d09d1d100006e06b0081d133b0dc1d100005f05c0041b41a41b133311400008d08c08e05f05c00413711417c1b41a41b11790a02ec3331fc0de24c13700022723f2ec2ec00001301005f05c00403505605101803022701b01900e06108608305908407e03d0873313331ce1840de25b2560d221f1080ff1e923d22021310e2291f30fa1061fc1fc00000a0080ae0ad0ac0ab0aa00505d05f05c00408c08a08d0ea2f70bb2db2da25d0b20b32ab2bf10e10e00005905603505802a05401c01b015074083,
0x922703c03900803b03a00618909a0b620b20c09d3241b818900003e01107607304c04e04d04208608305908107901d08c08908e01a01703c0390080ad0ae03f1a70dd1893261e416b0e10d61de1da0e21ab27a10c28928a11818900007506c03a2270550500112110fe36318932818900001301000403b00607503a22707607304c05505008708506803403007006c01205905603507406f03305805402a06208c08d08a08e01109a31d1d11b80c52252113630f932822a0fe2372381891081050df3512471fa35b0b62b62d310f1102a60b600003c03901a01706e06b00807507103f2d22d12d31462d30000070b80b129b3472992b600000700a0140ac0aa2b62d70b10b40b535b35b00008c08d08a08e05c00706703c06306001a04102c03f03b01906505f02810f1102a50b12b92b61451412ca2b600000100505d05f05c00408d08a08e0b00b20b32cf2bf1101fa00003c03901a01700806506002904103f02c2d22d12d71452d700000100505d05f05c00408c08a08e0b00b20b32cf,
0x8e01a0170aa03c03906e06b0080ad0ae07507103f3511c01cb31d3291a41a72252080e12200f40f81de3301332382d310f2ad2ae25f14610c26328a28b12723800007006c0120770560510182381fb0ff23800000700a0140b80130100040092270b10b40b529b2bd2991330961330000690610541cd1de1de0000b809709609600007607304c05b05a04603b04e04d04201301000408608305908107901d08c08908e01a01703c0390080ad0ae03f1d30dd1e40e11dc1de1c31da0d631d0e21a41ab27a10c28928a1181ab00001300400903a00622703e03801002a02600c07607304c05b05a04e00a08d08b08e01a01703c03900803f03b0191891b41a41b131d1a230e20b20c2143201d30dd1b30e11dc0d61412990bb0b711331731816818900003c03901a01700804102c07507103f03b01907306d0282c42d22d112d1451461412b514100008c08d08a08e01a01703c03900804102c07507103f03b01907306d02810f1102c32c41451461412b52c40000122271e81ef0fd1ef00000a,
0x952f136736700005f05c0041b41a41b131f33d00000922703e03901106706003c3340990dd1a91612121b61e733d33c3301ce22536736700005001101b01900e05505202b02801305816b1e42f01781ce33d1c032a33e1f733d00001a01703c03900801900e02c02a01c01b01506505f02b02805505201305833933a1c01cb1c916b32b33e25932a1f721200023624424924c2f11ef1891142120991a91a70dd33f16118900003b03a00622703e03805405300f02a02600c00700a01405705101f0130100040091972381a91891fc1b41b12ad30e1a220b20c2143201d30dd1c61b30d63521413660b10b40b52990d72aa09612b1890000060050032272050992ad18900000600503002f00322718920520620a1fa1ab2382ad2b62ae2380000130100041a41b131d2ad00008a0aa08c08908e06e06b03c03901a0170080ad0ae07507103f0991a709310f26210c2782772761272ae00001900e02c01b01000402b02801302a02600c07607304c07406f03305905603506706008a08c089,
0x5505201333c21233933a2291c01c916b32a2120001ee1b633c00022703c03900809a1821f833a1ee1b61f800007507103f03a22706e06b00807006c01233c09a1823382502071ea1ee1d133b1bb33800003c03900806705c0383340dd1611f833a3381ee25b10033800004203003b03a00605f05c03102e0040661bc1b833233331f31e1f81f800000a00922703c03900803b03a00620b20c09d3241b818200000a00903b03a00622703c0390081a70dd0a724d33c33e20b20c32433c00007507104103f02c25525024f0a71820a700003e01103c03900824d33e33c33a0ce1ee25b10033c00000600503002f00322702c02a01b20520620a33d0991a91a70dd3670781e31e50fd24624600007507104103f02c07825525024f0a718207800003c03900816124d33e33a07807800002b02801301b01900e16b1e41ce0d633e1c033e00003e03901105804f02508808707807607304c08208507c04600922706505f02806706003c33c1ce0ce1ac18225b25c0e10cf1001c41e732b330225078,
0x2600c1e31e52310fd1e500004103f02c1141be1a91a70dd16109524f0a71e51610001612f11e524d16100003002f00307006c01401200922707406f03301c01b01502a02600c05905603516124720620a24620f20d0f42192080f81d236316100007006c01401200922706e06b00824720f20d32524700007006c03403022707406f03301c01b01505905603501401200900f00e00a01301000409909a0a024720f20d20e0f42190f83630c41a30df1b91be3311be00001301000404203a03022706806604d1b41a41b11143310de1ce0d210732e33d2290f921018022621d11400008608305907506c03a22708708506807607304c22c0fa22521122a0f90f900000a00903b03a00622706306001a20b20c21432e24832e00001c01b0153511c910700000a00903b03a00622706e06b01a01703c03900801c01b01505505001105805402a07707606f0481fc3380953340dd1611f821220b20c2143253233241c933e16b2593282471fb1b210724700001a01703c03900801900e01c01b015,
0x21e0c60c31d60c300003c03901401200922701b01900e06206101505805402a06705c03808906806604d0080ad0ae0aa08c08a08e32420d09e1d11c01ce1ca2b60cd1cc32210c2290f922621d1802f326209310f06200004203007506c03a22707406f03305905603501b2102113630f40f81f01f000008407e04003d02208108002410610424e10600007507104103f02c04203003a08108002407607304c07406f03303c03900801400922708c08908e07006c01225525809525024f2072390de1ea24e1091051933350bf09909a1823241ee20d2911d110c1071bb0cd25000001b08c08908e00903c0390080060050032271a70a11980cd10c2911e73242050bf0bf00006e06b00807706a04f05501105705001e0ad06202d02501d3600650600290ae28b12228d2910af12029429100006e06b03c03901a0170080ad0ae07507103f2782772761270cd00003002f00322703506706003c06206101520620a0bf1fa1d62313301de1ca0cd0bf00001401200922720d1e71332ae23100002a,
0x6706007406f08307e03305905603508906e06b03c03908807906a36007507103f0080ad0ae0aa08c08a08e3471c01cb1c90e13291de2083302200f40f50f810328b10c2782771231271691332d325f10f34700000100505d0b805f05c00407a00a07d0ac0aa01a0170080ad0ae0ab08007c0190b00b20b329b2da2bf2f71320bb25e26f16916900001a01703c03906e06b0080ad0ae07507103f28928a28b12728b00008807706c22708607b0511fd1fb1eb1031030000010b82b62ae0b029b2f734734700001401200922703e01108c08908e01a01703c0390080ad0ae03f03b0190010050b805f01300409033c1bc1ab32420d3261072b60cd10c28928a1242620b00b229b3613473260000080ad0ae0aa08c08a08e26209310f26200007607304c04e04d04207006c0340300122270741e416b0e11ce1da1ab20f20e0c61ab00003b00604203a03102e00407607304c03403001222705b05a04e09a0621b81bc1e431e0e120e1dc1d11ce1bc00004203007506c03a227074072210211363,
0x3108608308508108c08908e07936005905603504b04702103703602d07607304c32620620a0992243471b61e70611e416b1780e11ce0d62081de1da1c30f40f532c0e21031d727a10c1172da24310816911824225210932c00001a0170080ae0ad0aa16926307f16900005b05304705807607304c2431f710924300005601736008506e06b0080ae0ad0aa07001c07503f08808007108407f08c08d08a08e05505001103e03801007706a04f28f28e1221a02651431461472d910f1102b02c013e07f0000070b12da2da00003f03e01104003901e0ad02402301c11828c29012611800005605004a04401a01707706a04f36004e06e06b03c0390080ae0ad0aa07507103f28f28e26312211926526414628e00006706003c06906105407607304c02d02501d02c01b02a02600c0403301de1cd0e12031aa1cb2080c11f90610001ab34734700007006c01401200922707406f03302a02600c01c01b01520f20d0f420821922422400001900e02c01c01b01507607304c02b02801302a02600c,
0x2cf25629311912926b26826914506900008c08d08a08e06010f1102a72a700001a0170080ae0ad0aa26307f07f00007001204203007503a22707406f03305905603501c01501301000406c08c08d08908e03c03901101a0170080ad0ae01b01900e3351d31a709909a1bb20d2102113630f40f821e21931d1f033c0fe19428b10c10d2772722842763511c027700007507103f02402301c07206b01e0ad1271262842840001061f01f000003c0390080140120092271d132420d20d00001b08c08908e01400903403001222703c0390080dd0c332c24d1063351981e40cd10c2f720d20e21a32422433500003c0390010b800a0080ad0ae0ab08c08b08e2da2ae3241e72620b029b2f70bb2e526e1122f700003002f00322705905603505405300f08307e03307607304c20620a0990f80610f72160f51031091e72ae1fa25b2562ae00005405300f0092272411e71001e700007607304c05b05a04e1e40d60e11dc1e400003002f00300922702a02600c04d04204e04603b07406f07e033052,
0x8e2d325f10f25f00000100505d05f05c00408d08a08e07a00322702608605106506008207d0ae07705407306e02907e07b00d0aa02d02a04003d0220b00b20b32bf1101321301312672b726a13812c2d82661f511d1042b70000740400c60f71d621e0c121e00000a00903a00600500303c03901a01700807006c01222702c01c01503f03b01907607304c04d04205b05a04e08605905505001108508104b08c08908e05805402a08307e03301b18925027720b20c2052143241a33231d320f3511cb1c91c10e11de1da1dc0e23281d722927a1d210c21c19b0f510314925210619832800005905603504b04702103703602d07607304c28b24310828f11824225210925200001a0080ae0560500170ad05807706a04f36027f28f11b12206928f00000700a01400408c08d08a08e05505202b02801303e03801005a0580410b10b40b52ce10f1102b42b32c014914900000100505d05f05c00407606b0440ad04e06906805b06703c06301a0650600290ae0aa04103f02c07f0b00b20b32a7,
0x5101f01b33d20b20c2143223211d33511cb1c60e11da1c80d71951411061981950000590350560510180300010740b806c22700a08d08b08e1080ff1411e90b00c629b1eb2de0bb0b731911314100000600503002f00322705f05c00420520620a31f2050000070b119c19c00000603002f00322705f05c00423f2ec1e620620a31f1ce0001ce0d20d200001400a00900603403001222703102e05f05c0040663291a909909a2ec1fc1b91b718920e21a09d31e31f0df1de2af0de19a19d09d00000603002f08c08908e06e06b0080ae0ad08807906c00207706a04f36002c01c01501b01900e07607304c02b02802a02600c08307e03304003d02205905603500700a01401301000407a00322705308607b0510aa32823523423f23b2ec1e620620a0991a70dd0c31ab22406121e1eb28b10c2780cd12311f1221cb1c91c00e13291de2082200f50f30f827a25f0b10b40b51332bd13213013426732900025f2b725f00008508104b08608305927a1d71d60e227a0000080ad0ae0aa08c08a,
0x5c01633d32121401600000a00903b03a00622706706003c02c01b04d04205b05a04e08608504b07405805402a08307e03304003d02207607304c02d05905603500505d05f05c0040b808c08b08e07a07d0ae0ac0ab0aa08806a08107901d07206b01e24b19625b25618033d20b20c32e3302143511cb1d31d20e11da1dc0e21d72220f80c621c0f50f310310924d1f510810d12307c2c40bb0b90ba29b2e01121502dc25e13f13d2d42d40000080ae0ad0ac0ab0aa00a2de25d0bb0bb00000100505d0b805f05c00407a00a07c07d0ae0ac0ab0aa0b00b20b329b2ab2de12a0bb0b715625e07c00008101d08807906a36007206b01e0ad12112329212300008c08d08908e0600320ae06610c10d27427311e10d00003703602d05719b2220c222200004203a03022706806604d2290f921018022621d18000004203a03022706806604d0d224b19619c25b1952290f921018022621d19500000a00903b03a00622706703806305c01602c02a05405300f07607304c04e04d04204b047021057,
0x303630f90f900007406f0332110300f421100003b09f1e61a403034c34c0001370e30c30e30002110e336336300007506c03a2270e321121100003b03a0062270e320c03b00004203a0302270e32100300001e60e30e30001a409f1e61e600009f1a41371370001a409f09f00000300100900706c06a00206e06b0082271fe0982002011a91a41a732509b1a400000603002f00301a01703c03906e06b00802c02a01b01900e06c22707607304c07406d03104e04d0421371e510f18923523423f23b2ec1e620620a33d0991a91a733933a0dd33b1cb1c01eb0e132d1da1e600018916118900000700a01401301008c08d08a08e05f05c00406806604d05d09d1b41a41b11ce18920519531f0c40de0b10b40b519c2ce10710f1100162ab22922c2260b314c10f0002d40de1070de00004203003b00607506c03a22705f05c00421020c21136331f0f931f00006806604d0c401622922c22630e0de1800de0000080ae0ad0ac0ab0aa0b808d08b08e30e1a225d2eb36a30511330e000063,
0x23f22e1a409f03b22734c1370a40a400000600500323f34c22e22e00034c23f23f0001a40e31370991370000f934c03b09f1e61a421134534c00003b1a41370f933d13700001c01b0153632112192110000e31a70e30000590560350303630f8363]

theorem tm_405b : ∀ v, v < 24 → (Tm 0x405b).testBit v = true → v < 4 ∨ (7 ≤ v ∧ (0x405b : Nat).testBit (v - 7) = true) := by decide
theorem rm_405b : ∀ v, v < 24 → (Rm 0x405b).testBit v = true → 4 ≤ v ∧ ¬ (7 ≤ v ∧ (0x405b : Nat).testBit (v - 7) = true) := by decide
def desc_405b : descOK 0x405b d_0x405b_d3 d_0x405b_d4r d_0x405b_d4k d_0x405b_d5 d_0x405b_dg = true := by decide +kernel
def cert_405b : checkRef 12 12 4095 255 604 117 (fullMask d_0x405b_fmask d_0x405b_d3 d_0x405b_d4r d_0x405b_d4k d_0x405b_d5 d_0x405b_dg) (inputs4 d_0x405b_d3 d_0x405b_d4r d_0x405b_d4k d_0x405b_d5 d_0x405b_dg) d_0x405b_chunks = true := by
  decide +kernel

-- params: depth 12 tokBits 12 tokMask 4095 perChunkM1 255 steps 1932 chainFuel 73 nfixed 1179
def d_0x805b_fmask : Nat := 0x800000008000000080008080b000000000000000000000000000000000000000000000000000000100010104600000000000000000000000000000000000002000000020000000200000822ac000000000000000000000000000000000000000000000000000000000000011a012bfffffffffffffffffffffffffffffffffff
def d_0x805b_d3 : List Nat := [0x7,0xb,0xd,0x182,0x882,0x400082,0x502,0xc02,0x2802,0x402002,0x184,0x884,0x400084,0x504,0xc04,0x2804,0x402004,0x888,0x508,0xc08,0x2808,0x402008]
def d_0x805b_d4r : List Nat := [0x20070,0x21030,0x41030,0x24030,0x84030,0x48030,0x108030,0x90030,0x210030,0x810030,0x820030,0x240030,0x840030,0x21050,0x81050,0x90050,0x210050,0x84210,0x204210,0x108210,0x90210,0x210210,0x810210,0x49010,0x821010,0x841010,0x124010,0x248010,0x920010,0x21060,0x41060,0x81060,0x24060,0x90060,0x810060,0x240060,0x840060,0x801220,0x204220,0x108220,0x208220,0x90220,0x210220,0x810220,0x900220,0x49020,0x821020,0x841020,0x124020,0x248020,0x920020,0x9240,0x81240,0x84240,0x104240,0x204240,0x108240,0x208240,0x210240,0x900240,0x49040,0x821040,0x841040,0x124040,0x248040,0x920040]
def d_0x805b_d4k : List Nat := [0x33,0x53,0x63,0x35,0x55,0x65,0x39,0x59,0x69,0x71,0x292,0x10092,0x100092,0x800092,0x312,0x800112,0x612,0x2212,0x80412,0x3012,0x101012,0x6012,0x202012,0xc012,0x44012,0x404012,0x88012,0x180012,0x322,0x622,0x1422,0x800422,0x1822,0x3022,0xa022,0x44022,0x804022,0x220022,0x880022,0x2242,0x3042,0x6042,0x202042,0x44042,0x180042,0x600042,0x18082,0x110082,0x20302,0x11102,0x30102,0x220102,0xa00102,0x40602,0x22202,0x5402,0x44402,0xc0402,0x7002,0x203002,0xe002,0x2a002,0x222002,0x1c002,0x54002,0x444002,0xc04002,0x38002,0xa8002,0x888002,0x70002,0x150002,0xe0002,0x2a0002,0x540002,0xe00002,0x314,0x10114,0x800114,0x614,0xa14,0x2214,0x20214,0x400214,0x1414,0x80414,0x800414,0x3014,0x5014,0x201014,0x6014,0xa014,0x202014,0x804014,0x18014,0x110014,0x180014,0x324,0x10124,0x800124,0x624,0xa24,0x20224,0x400224,0x1424,0x4424,0x80424,0x3024,0x201024,0x6024,0x2244,0x400244,0x1444,0x201044,0x6044,0x202044,0x44044,0x404044,0x20304,0x11104,0x30104,0x220104,0xa00104,0x40604,0x22204,0x440204,0x5404,0x44404,0x804404,0xc0404,0x880404,0x180804,0x7004,0x111004,0xe004,0x2a004,0x222004,0x1c004,0x80c004,0x54004,0x444004,0x70004,0x150004,0xe0004,0x1c0004,0x540004,0x380004,0x700004,0x618,0x2218,0x11018,0x201018,0x6018,0x202018,0x44018,0x18018,0x28018,0x628,0x1428,0x4428,0x80428,0x1828,0x18028,0x500028,0x600028,0x400248,0x8848,0x80848,0x404048,0x28048,0x600048,0x30108,0x220108,0x40608,0x22208,0x440208,0x44408,0x804408,0xc0408,0x880408,0x203008,0x15008,0x2a008,0x222008,0x54008,0x444008,0xc04008,0x38008,0x70008,0xe0008,0x2a0008,0x540008,0x700008,0xe00008,0x270,0x2b0,0x330,0x630,0xa30,0x2230,0x20230,0x40230,0x400230,0x808030,0x300030,0xa00030,0x650,0xa50,0x2250,0x20250,0x40250,0x400250,0x101050,0x88050,0x808050,0xa00050,0x390,0xa90,0x400290,0x18090,0x808090,0x110090,0x710,0x20310,0x11110,0x201110,0xa00110,0xe10,0x40610,0x2a10,0x22210,0x402210,0x60210,0x440210,0x5410,0x804410,0x880410,0x101810,0x88810,0x7010,0x203010,0x15010,0x111010,0x301010,0xe010,0x1c010,0x80c010,0x54010,0xc04010,0x38010,0xa8010,0x888010,0x150010,0xe0010,0x2a0010,0x1c0010,0x380010,0xa80010,0x700010,0xe00010,0x360,0x660,0xa60,0x2260,0x20260,0x40260,0x400260,0x88060,0x808060,0xa00060,0x3a0,0xaa0,0x4002a0,0x180a0,0x8080a0,0x1100a0,0xc000a0,0x720,0x20320,0x800520,0x11120,0x201120,0xa00120,0xe20,0x40620,0x2a20,0x22220,0x402220,0x60220,0x440220,0x5420,0x804420,0x880420,0x101820,0x88820,0x7020,0x203020,0x15020,0x111020,0x301020,0xe020,0x1c020,0x80c020,0x54020,0xc04020,0x38020,0xa8020,0x888020,0x150020,0x2a0020,0x1c0020,0x380020,0xa80020,0x700020,0xe00020,0x740,0x20340,0xe40,0x40640,0x2a40,0x22240,0x402240,0x60240,0x440240,0x5440,0x44440,0x804440,0x880440,0x101840,0x88840,0x180840,0x7040,0x203040,0x111040,0x301040,0xe040,0x1c040,0x80c040,0x54040,0x38040,0xa8040,0x888040,0x150040,0x2a0040,0x1c0040,0x380040,0xa80040,0x700040,0xe00040]
def d_0x805b_d5 : List Nat := [0xae,0xce,0x48e,0x408e,0x4008e,0x8008e,0x420e,0x820e,0x10020e,0x20020e,0x80020e,0x480e,0x2096,0x4096,0x40096,0x2416,0x400416,0xe6,0x4a6,0x20a6,0x40a6,0x400a6,0x4c6,0x400446,0x2486,0x20486,0x200486,0x400906,0x9206,0x104206,0x208206,0x900206,0x408406,0x410406,0x420406,0x204806,0x410806,0x420806,0x240806,0x840806,0x409006,0x209a,0x91a,0x4aa,0x20aa,0x92a,0x4ca,0x94a,0x214a,0x248a,0x2048a,0x20048a,0x8208a,0x2408a,0x8408a,0x490a,0x40090a,0x10410a,0x10810a,0x80120a,0x10420a,0x20420a,0x20820a,0x9020a,0x21020a,0x41080a,0x42080a,0x82080a,0x4b2,0x400b2,0x932,0x4d2,0x952,0x2492,0x20492,0x200492,0x21092,0x41092,0x81092,0x42092,0x82092,0x24092,0x84092,0x204092,0x4912,0x40912,0x400912,0x42112,0x82112,0x480112,0x12412,0x208412,0x408412,0x410412,0x120412,0x420412,0x204812,0x210812,0x410812,0x420812,0x820812,0x240812,0x409012,0x421012,0x812012,0x4e2,0x400e2,0x962,0x2162,0x100462,0x400462,0x24a2,0x204a2,0x2004a2,0x810a2,0x420a2,0x820a2,0x240a2,0x840a2,0x2040a2,0x4922,0x40922,0x400922,0x42122,0x480122,0x208422,0x408422,0x410422,0x204822,0x210822,0x410822,0x810822,0x420822,0x240822,0x409022,0x481022,0x842022,0x490022,0x24c2,0x204c2,0x2004c2,0x810c2,0x420c2,0x820c2,0x240c2,0x2040c2,0x2400c2,0x4942,0x40942,0x400942,0x42142,0x82142,0x102142,0x104142,0x48142,0x408142,0x480142,0x408442,0x410442,0x420442,0x421042,0x902042,0xbc,0x13c,0x49c,0x209c,0x409c,0x20009c,0x91c,0xec,0x4ac,0x20ac,0x92c,0x4cc,0x20cc,0x94c,0x248c,0x20048c,0x2108c,0x4208c,0x8208c,0x2408c,0x8408c,0x490c,0x4090c,0x40090c,0x8210c,0x10210c,0x8410c,0x8120c,0x80120c,0x8420c,0x10420c,0x90020c,0x41080c,0x4b4,0x20b4,0x200b4,0x2000b4,0x934,0x10834,0x20834,0x4d4,0x20d4,0x400d4,0x954,0x2154,0x2494,0x20494,0x200494,0x81094,0x42094,0x82094,0x24094,0x204094,0x4914,0x40914,0x400914,0x42114,0x82114,0x12414,0x408414,0x210414,0x410414,0x120414,0x420414,0x24814,0x210814,0x410814,0x420814,0x240814,0x840814,0x409014,0x4e4,0x400e4,0x800e4,0x964,0x24a4,0x204a4,0x2004a4,0x810a4,0x420a4,0x820a4,0x240a4,0x840a4,0x2040a4,0x4924,0x40924,0x400924,0x410424,0x410824,0x420824,0x24c4,0x204c4,0x2004c4,0x420c4,0x820c4,0x240c4,0x4944,0x40944,0x400944,0x42144,0x82144,0x102144,0x48144,0x408444,0x410444,0x420444,0x410844,0x420844,0x812044,0x4b8,0x20b8,0x200b8,0x938,0x2138,0x20838,0x4d8,0x20d8,0x400d8,0x958,0x2458,0x400458,0x2498,0x20498,0x200498,0x21098,0x42098,0x82098,0x4918,0x40918,0x400918,0x42118,0x82118,0x102118,0x84118,0x12418,0x408418,0x410418,0x420418,0x210818,0x410818,0x810818,0x420818,0x812018,0x4e8,0x968,0x24a8,0x204a8,0x2004a8,0x420a8,0x820a8,0x240a8,0x2040a8,0x4928,0x40928,0x400928,0x102128,0x410428,0x204828,0x210828,0x810828,0x420828,0x840828,0x812028,0x24c8,0x204c8,0x210c8,0x410c8,0x810c8,0x420c8,0x820c8,0x840c8,0x4948,0x40948,0x400948,0x42148,0x82148,0x102148,0x408148,0x480148,0x210448,0x410448,0x4f0,0x400f0,0x970,0x24b0,0x204b0,0x810b0,0x420b0,0x820b0,0x240b0,0x2400b0,0x4930,0x40930,0x400930,0x42130,0x82130,0x102130,0x408130,0x480130,0x12430,0x102430,0x408430,0x410430,0x120430,0x420430,0x24830,0x410830,0x420830,0x92030,0x24d0,0x204d0,0x2004d0,0x210d0,0x420d0,0x820d0,0x4950,0x40950,0x400950,0x42150,0x82150,0x102150,0x408150,0x480150,0x12450,0x102450,0x408450,0x410450,0x420450,0x210850,0x24e0,0x204e0,0x2004e0,0x210e0,0x420e0,0x820e0,0x240e0,0x2400e0,0x4960,0x40960,0x400960,0x42160,0x84160,0x408160,0x480160,0x408460,0x410460]
def d_0x805b_dg : List Nat := [0x1402d0c,0x1402c8c,0x240298a,0x240258a,0x2400d8a,0x2002d8a,0x3402986,0x3402586,0x3400d86,0x3002d86,0x840280f,0xa40208f,0xd00058f,0x16000d0f]
def d_0x805b_chunks : List Nat := [
0xe80000670e70e70000820e60e600004c0e50e50000350e40e40000480e30e300003d0e20e20000330e10e10000590830860e00e00000400640670df0df0000350560590de0de00003d07e0840dd0dd00003307e0830dc0dc00002203d0400db0db00002707b0820da0da00002705e0650d90d900002704504c0d80d800001f0510570d70d700001805e0630d60d600001804504a0d50d50000650d40d400004c0d30d30000480d20d20000330d10d10000840d00d00000670cf0cf0000830ce0ce0000820cd0cd0000650cc0cc00004c0cb0cb0000570ca0ca0000400c90c900004a0c80c80000350c70c700003d0c60c60000330c50c50000700c30c30000140c20c200000a0c10c10000050c00c00000070bf0bf0000700be0be0000140bd0bd00000a0bc0bc0000050bb0bb00006a0ba0ba0000070b90b90000010b80b80000700b70b70000140b60b600000a0b50b50000050b40b400006a0b30b30000070b20b20000010b10b100008a08b0b00b000008908b0af0af00008908a0ae0ae,
0x311411400007911311300004f11211200002511111100000211011000008c08d08e10f08e00008b08d08e10e10e00008b08c08e10d10d00008b08c08d10c10c00008a08d08e10b10b00008a08c08e10a10a00008a08c08d10910900008908d08e10810800008908c08e10710700008908c08d10610600005908308610510500004006406710410400003505605910310300003d07e08410210200003307e08310110100002203d04010010000005107b0860ff0ff00002705e0650fe0fe00001f05e0640fd0fd00001f0510570fc0fc00001805e0630fb0fb0000180510560fa0fa00001804504a0f90f900000d0450480f80f800000d01f0220f70f70000590830860f60f60000400640670f50f50000350560590f40f400003d07e0840f30f300003307e0830f20f200002203d0400f10f100005107b0860f00f000002707b0820ef0ef00002705e0650ee0ee00002704504c0ed0ed00001f05e0640ec0ec00001f0510570eb0eb00001805e0630ea0ea00000d07b07e0e90e90000840e8,
0x2d03603714914900007108008814814800003f07107514714700002c03f04114614600002402c02d14514500003406206614414400002303403614314300001c02302414214200001506106214114100001501b01c14014000003b04604e13f13f00001903b03f13e13e00000e01901b13d13d00001203003413c13c00000603a03b13b13b00005d07a08713a13a00002f05d06613913900002602f03713813800000c02602a13713700000302f03013613600002504f05813513500001d02502d13413400007813313300005b13213200003f13113100006213013000001c12f12f00001512e12e00001212d12d00008512c12c00006612b12b00008012a12a00003f12912900002312812800001512712700000f12612600007c12512500000e12412400000612312300000312212200005b12112100004b12012000007111f11f00003f11e11e00002411d11d00006211c11c00001c11b11b00005411a11a00001511911900004611811800001211711700000611611600007a115115000,
0x3418218200000603a03b18118100005d07a08718018000002f05d06617f17f00002602f03717e17e00000c02602a17d17d00000302f03017c17c00007117b17b00003f17a17a00006217917900001c17817800006117717700000e17617600006c17517500001217417400001c17317300006117217200001517117100004617017000001916f16f00000e16e16e00006c16d16d00003016c16c00000916b16b00000616a16a00007a16916900002616816800000316716700005b16616600005816516500002d16416400008016316300006216216200002316116100001c16016000006115f15f00001b15e15e00001515d15d00007c15c15c00004615b15b00000e15a15a00006c15915900003015815800001215715700000915615600000615515500007a15415400002615315300000315215200007808708815115100005a07507715015000004d06606814f14f00004204d04e14e14e00004105805a14d14d00003704104214c14c00004b08108514b14b00003604b04d14a14a000,
0x120300341b41b400000603a03b1b31b300002f05d0661b21b200002602f0371b11b10000781b01b00000361af1af0000711ae1ae0000471ad1ad0000211ac1ac00006c1ab1ab0000781aa1aa0000771a91a900002d1a81a800000f1a71a70000461a61a60000191a51a500000e1a41a40000061a31a30000361a21a200002d1a11a100003f1a01a000006219f19f00001c19e19e00006119d19d00002a19c19c00001219b19b00000619a19a00006907707819919900005b06806919819800005a07507719719700004e05a05b19619600004204d04e19519500004105805a19419400003704104219319300003f07107519219200002c03f04119119100002408008119019000002402c02d18f18f00003406206618e18e00002303403618d18d00001c02302418c18c00002a05405818b18b00001501b01c18a18a00004705305b18918900004607c08518818800003b04604e18718700001907c08018618600001903b03f18518500000e01901b18418400003a06c075183183000012030,
0x611e71e700000c02602a1e61e600000302f0301e51e50000030050061e41e400002504f0581e31e300001d0790811e21e200001d02502d1e11e100000206a06c1e01e00000020070091df1df0000010020031de1de0000871dd1dd0000811dc1dc00004b1db1db0000541da1da00006c1d91d900003a1d81d80000301d71d70000121d61d60000091d51d50000061d41d40000871d31d30000691d21d20000811d11d100006c1d01d000003a1cf1cf0000301ce1ce0000121cd1cd0000091cc1cc0000061cb1cb0000031ca1ca0000021c91c90000780870881c71c70000690770781c61c600005a0750771c51c500004d0660681c41c400004204d04e1c31c30000370410421c21c200002d0360371c11c10000710800881c01c000003f0710751bf1bf00002c03f0411be1be0000340620661bd1bd0000230340361bc1bc00001b02a02c1bb1bb0000150610621ba1ba00004607c0851b91b900003b04604e1b81b800001907c0801b71b700001903b03f1b61b600003a06c0751b51b5000,
0x921521500000100200321421400008721321300008121221200004b21121100006c21021000003a20f20f00003020e20e00001220d20d00000920c20c00000620b20b00000320a20a00007808708820920900006907707820820800006808508720720700005b06806920620600004e05a05b20520500004d06606820420400004204d04e20320300004105805a20220200004b08108520120100003604b04d20020000002d0360371ff1ff0000710800881fe1fe00002c03f0411fd1fd0000240800811fc1fc00002402c02d1fb1fb00001c0230241fa1fa0000540610691f91f900002a0540581f81f800001b02a02c1f71f70000150610621f61f600001501b01c1f51f500002104704b1f41f400000f0530541f31f300004607c0851f21f200001907c0801f11f100000e01901b1f01f000003a06c0751ef1ef00003003a0421ee1ee00001206c0701ed1ed0000120300341ec1ec0000090120141eb1eb00000603a03b1ea1ea00000600900a1e91e900005d07a0871e81e800000c05d,
0x24000006907707823f23f00006808508723e23e00005b06806923d23d00004e05a05b23c23c00004d06606823b23b00004105805a23a23a00004b08108523923900003604b04d23823800002d03603723723700007108008823623600002c03f04123523500002408008123423400002402c02d23323300001c02302423223200005406106923123100002a05405823023000001b02a02c22f22f00001506106222e22e00001501b01c22d22d00002104704b22c22c00000f05305422b22b00004607c08522a22a00001907c08022922900000e01901b22822800003a06c07522722700003003a04222622600001206c07022522500001203003422422400000901201422322300000603a03b22222200000600900a22122100005d07a08722022000000c05d06121f21f00000c02602a21e02600000507a07c21d21d00000302f03021c21c00000300500621b21b00006a07908821a21a00002504f05821904f00001d07908121801d00001d02502d21721700000206a06c216002000002007,
0xae0af0b00182692690000ae0af0b00432682680000ae0af0b00382672670000ae0af0b00162662660000ae0af0b00042652650000ae0af0b02642640000ae0af0b026326300007808708826208700006907707826107700006808508726008500005b06806925f25f00004e05a05b25e04e00004d06606825d06600004105805a25c25c00004b08108525b04b00003604b04d25a03600002d03603725903700002c03f04125803f00002408008125725700002402c02d25625600001c02302425501c00005406106925405400002a05405825302a00001506106225206200001501b01c25125100004705305b25004700002104704b24f24f00000f05305424e00f00004607c08524d04600001907c08024c01900001903b03f24b24b00000e01901b24a00e00003a06c07524924900003003a04224824800001206c07024724700001203003424624600000901201424524500000603a03b24424400000600900a24300a00000302f03024202f000003005006241241000078087088240,
0x132942940000af0112932930000af0082922920000af0042912910000af0082902900000af01028f28f0000af00428e28e0000af00828d28d0000af01028c28c0000ae02206f07228b28b0000ae03c07d08428a28a0000ae03c0600672892890000ae03206e0742882880000ae02906e0732872870000ae01a0600632862860000ae03106d0742852850000ae02806d0732842840000ae02006d0722832830000ae05107b0862822820000ae01f05e0642812810000ae0180510562802800000ae00d01f02227f27f0000ae00806b06e27e27e0000ae00405c05f27d27d0000ae00402e03127c27c0000ae00401001327b27b0000ae06d27a27a0000ae0042792790000ae0382782780000ae0162772770000ae0102762760000ae0042752750000ae2742740000ae06d2732730000ae0132722720000ae0382712710000ae0162702700000ae01026f26f0000ae0af0b001a26e26e0000ae0af0b007b26d26d0000ae0af0b005e26c26c0000ae0af0b005126b26b0000ae0af0b001f26a26a,
0x2802b2bd2bd00004406b0762bc2bc0000110440492bb2bb00001103903e2ba2ba00000806b06e2b92b900000803903c2b82b800000801701a2b72b700001605c0632b62b600001604304a2b52b500001602e0352b42b40000100430492b32b300001003803e2b22b200000b0430482b12b100000b03803d2b02b000000b02e0332af2af00000405c05f2ae2ae00000402e0312ad2ad0000040100132ac2ac0000082ab2ab0000042aa2aa0000082a92a90000382a82a80000042a72a70000af03207d0832a62a60000af03206e0742a52a50000af02906e0732a42a40000af02705e0652a305e0000af02704504c2a22a20000af01f05e0642a101f0000af01805e0632a02a00000af01805105629f29f0000af00d07b07e29e29e0000af01e05005729d29d0000af01705005629c29c0000af00806b06e29b29b0000af00801701a29a29a0000af01604304a2992990000af01602e0352982980000af0100430492972970000af00405c05f2962960000af00402e0312952950000af004010,
0x2ea2ea00002206f0722e92e900003c0600672e82e800003206e0742e72e700002907d0822e62e600002906e0732e52e50000290600652e42e400001a0600632e32e300002806d0732e22e200002006d0722e12e100002005f0642e02e000004406b0762df2df00001103903e2de2de00000806b06e2dd2dd00000803903c2dc2dc00000801701a2db2db00001605c0632da2da00001604304a2d92d900001602e0352d82d80000100430492d72d700001003803e2d62d600000b0430482d52d500000405c05f2d42d400000402e0312d32d30000040100132d22d200006d2d12d10000522d02d00000112cf2cf0000082ce2ce0000382cd2cd0000042cc2cc00002b07f0822cb2cb00003306f0742ca2ca00002206f0722c92c900003c0600672c82c800003207d0832c72c700003206e0742c62c600002906e0732c52c50000290600652c42c400001a0600632c32c300003106d0742c22c20000310520592c12c100002806d0732c02c000002006d0722bf2bf00002005f0642be2be000013,
0x3170000b001003803e3163160000b000b02e0333153150000b000405c05f3143140000b00040100133133130000b00083123120000b00103113110000b00043103100000b000830f30f0000b001030e30e0000b000430d30d0000b030c30c0000b000830b30b0000b005c30a30a0000b00163093090000b00103083080000b00043073070000b03063060000b030530500005507f08630430400003306f07430330300003106d07430230200002806d07330130100002006d07230030000004406b0762ff2ff00001e06b0722fe2fe00001e0390402fd2fd0000170500562fc2fc0000110500552fb2fb0000110440492fa2fa00001103903e2f92f900000806b06e2f82f800000803903c2f72f700000801701a2f62f600003805c0672f52f500001605c0632f42f400001602e0352f32f30000100430492f22f200001003803e2f12f100000b0430482f02f000000405c05f2ef2ef00000402e0312ee2ee0000040100132ed2ed00004c0730762ec2ec00003e07f0842eb2eb00004806f076,
0x34334300002806d07334234200002805f06534134100002006d07234034000001302802b33f33f00001104404933e33e00001103903e33d33d00000806b06e33c33c00000803903c33b33b00000801701a33a33a00001605c06333933900001602e03533833800001004304933733700001003803e33633600000b04304833533500000405c05f33433400000402e03133333300000401001333233200001133133100000833033000003832f32f00001032e32e00000432d32d00003232c32c00002932b32b00000832a32a00005c32932900002e3283280000103273270000043263260000b002906e0733253250000b005107b08632407b0000b00180510563230180000b001804504a3223220000b000d07b07e32107e0000b000d0450483203200000b001704404a31f31f0000b001105005531e31e0000b001104404931d31d0000b000806b06e31c31c0000b000803903c31b31b0000b000801701a31a31a0000b001604304a3193190000b001602e0353183180000b0010043049317,
0x36f36f00003106d07436e36e00002806d07336d36d00002006d07236c36c00001e03904036b36b00001105005536a36a00001104404936936900001103903e36836800000806b06e36736700000803903c36636600000801701a36536500001602e03536436400001004304936336300001003803e36236200000405c05f36136100000402e03136036000000401001335f35f00003206e07435e35e00002906e07335d35d00002806d07335c35c00000806b06e35b35b00000803903c35a35a00000801701a35935900001605c06335835800001604304a35735700001602e03535635600001004304935535500001003803e35435400000b04304835335300000405c05f35235200000402e03135135100000401001335035000000834f34f00004334e34e00003834d34d00000434c34c00002206f07234b34b00003c07d08434a34a00003c06006734934900003206e07434834800002906e07334734700002906006534634600001a03203534534500003106d074344344000031052059,
0x3903c39e39e00000801701a39d39d00001605c06339c39c00001602e03539b39b00001004304939a39a00001003803e39939900000405c05f39839800000402e03139739700000401001339639600000839539500000439439400002b07f08239339300003206e07439239200002907d08239139100002906e07339039000002906006538f38f00003106d07438e38e00002806d07338d38d00002006d07238c38c00001302802b38b38b00001704404a38a38a00001105005538938900001104404938838800001103903e38738700000806b06e38638600000803903c38538500000801701a38438400001004304938338300001003803e38238200000b02e03338138100000405c05f38038000000402e03137f37f00000401001337e37e00006d37d37d00001337c37c00000837b37b00003837a37a00001037937900000437837800003237737700001137637600000837537500002e37437400001037337300000437237200002b07f08237137100003206e07437037000002906e073,
0x3ca3ca0000110500553c93c90000110440493c83c800001103903e3c73c700000806b06e3c63c600000803903c3c53c500000801701a3c43c400003805c0673c33c300001602e0353c23c20000100430493c13c100001003803e3c03c000000b0430483bf3bf00000402e0313be3be0000040100133bd3bd0000083bc3bc0000383bb3bb0000043ba3ba00002806d0733b93b900002805f0653b83b800004406b0763b73b700001e06b0723b63b60000110500553b53b50000110440493b43b400001103903e3b33b300000806b06e3b23b200000803903c3b13b100000801701a3b03b000001604304a3af3af0000100430493ae3ae00001003803e3ad3ad00000b0430483ac3ac00000b03803d3ab03d00000b02e0333aa3aa00000402e0313a93a90000040100133a83a800002b07f0823a707f00003c07d0843a607d00003206e0743a53a500002907d0823a43a40000290600653a33a300001a0600633a23a200002806d0733a13a10000110500553a03a000000806b06e39f39f000008,
0x806b06e3f43f400000803903c3f303c00000801701a3f23f200003805c0673f106700001602e0353f00160000100430493ef3ef00001003803e3ee3ee00000b02e0333ed03300000405c05f3ec05f00000402e0313eb3eb0000040100133ea3ea0000290600653e93e900003106d0743e83e800002806d0733e73e700002006d0723e63e60000130520553e505500001302802b3e402b00004406b0763e33e300001e06b0723e23e20000110500553e13e10000110440493e03e000001103903e3df3df00000806b06e3de3de00000803903c3dd3dd00000801701a3dc3dc0000100430493db3db00001003803e3da3da00000b02e0333d93d900000405c05f3d83d800000402e0313d73d70000040100133d63d600002b04904c3d504c00003206e0743d43d400002906e0733d33d300001a0320353d23d200003106d0743d13d10000310520593d03d000002806d0733cf3cf00002006d0723ce3ce0000130520553cd3cd00001302802b3cc3cc00004406b0763cb3cb00001e06b072,
0x1ca3be0a200024124400a0a60a80a922122220b03c0a90000960ba09740540500001900e24b1020190000f70fc0540f70000ba3383451df33800004b0850fb10424804e1031900002012070df2032050de2030001901f11fc1fe1633401630000ba4030920bf0be0b427b0bf0001b71c04021c00000960b40b10c10c22943fe0000ba3fe3ff0bd3ff0000ba0960960000b80b90ba0930b10b20b327e0ba0000944050bf0004020c10b10b229b4030004030bf0c24024020004030960b80b90ba31c40300038d0c00c138638d00038c38d38e1c138d00009206b06d06e40809200009101001101340709100009000401306d40609000008f00801106b4054050000af0b04044040000af0b04034030000af0b04024020000af0b04014010000ae0b04000ae0000ae0b03ff3ff0000ae0b03fe3fe0000ae0b03fd3fd0000ae0af3fc3fc0000ae0af3fb3fb00002806d0733fa07300002006d0723f93f900004406b0763f807600001e06b0723f701e00001704404a3f63f600001103903e3f503e,
0xde0e01fc0d71fd1fe1f124b0020a621b2150000a02140022151de1df3c60020000fd0de0e01fc0d71fe1f13cd21b21c3d13d022523f3ee0e72460620c40e11d60263cc21b0000fd0de0e01fc0d71fe1f10a93cd2453ee2242252233d41df1eb1d53d63cd0000fd0a70a90de0e01fc0d71fe1f11ca03c2472462232213e83eb1d63cc3cd2372300f13cd0001cf2d724b0000fd0a60a70a83ee03c2231ca0002bf2c22c01490f90000ba4050940940000f50f12310fe1de3c12050de0ca1fc0e00fa0003c83c92050fe00022a0f32282300f423723b0f50f70001e31fd0de0ff0000f50f12312400f60f00002272222263d12d70000b72d62d714714e2d82d80000ef0f004f0ef00021d21b0e921d0000ba0a00a63d70bb0fb17f33436110a2570000ba0a00a63d733336010a0fb0002030c80f80000fd0a60a70a80a90aa0ab0ab0000fb0fd0f70f82570ff0fd0000fb0fd0fe2560fd00025f0540f80f80000190a90fb0a90000f90fa0fb25f0fb0000e90ef0260e90000a021b21c0a21e5,
0xfd1d71d70000fd1d61d60000fd1d51d50000fd1d41d40000fd1c81c80000fd1ab1ab0000fd1751750000fd1741740000fd12d12d0000a00a60a10a80a40a50a50001921851912842b00002b02b114e2b100005e1a101f05e0001fb1fd0db00e0002072030cc0df1fd3a30003a33a41c73a400022422521b0c40000960a63ee39910e0e10000960ba0b40b10c00972650bb2650000a60a801d03e2212253c60d90002d73c53c72230da0000d90da0d82070d80000960a00a637e3a810d3d00000dc0c51fc2302310df0cc1fd3cd0000960c038037f1b23800001021002122140000fd0a00a90a60aa3bd2230ea0000a02222263be0ec0000fd0a90a60aa3ea22301d0000f50f122e0360000361de0a00a63db3da2053da0003e03df2050360000fd2480660361040660003d13d422121b0000df0db1f92150002021f80db21a0000e00de1f11fc1fe0d721a2d70022150a621b0db1f71fe0000e921a0a60a821a0000e90a00ef1de01d21a3ca21a0000e92200ea0ec2340e90000fd0a70a80a8,
0xba0963163160000ba0963153150000ba0963143140000ba0963133130000ba0963113110000ba0963103100000ba09630e30e0000ba09630d30d0000960ba30c30c0000ba09630a30a0000ba0963093090000ba0963083080000ba0963073070000ba09630530500009629929900009629829800009629729700009629629600009629529500009629429400009629129100009628f28f00009628e28e00009628c28c0000ba27d27d0000ba27c27c0000ba27b27b0000ba2792790000ba2782780000ba2772770000ba2762760000ba2752750000ba2742740000ba2712710000ba2702700000ba26f26f0000ba0962682680000ba0962672670000ba0962662660000ba0962642640000ba0962632630000fd2492490000fd2482480000fd2472470000fd2462460000fd2452450000fd2442440000fd00a00a0000fd02f02f0000fd2412410000fd2102100000fd20f20f0000fd20e20e0000fd20d20d0000fd20c20c0000fd20b20b0000fd20a20a0000fd1d91d90000fd1d81d8000,
0xae0000ba3fd3fd0000963af3af0000963ae3ae0000963ad3ad0000963ac3ac00009603d03d0000963aa3aa0000963a93a90000963a83a800009639c39c00009639b39b00009639a39a00009639939900009639839800009639739700009639639600009639439400009638338300009638238200009638138100009637f37f00009637e37e00009637a37a0000963793790000963783780000963743740000963733730000963723720000ba3643640000ba3633630000ba3623620000ba3613610000ba3603600000ba35f35f0000ba3583580000ba3573570000ba3563560000ba3553550000ba3543540000ba3533530000ba3523520000ba3513510000ba3503500000ba34e34e0000ba34d34d0000ba34c34c0000ba3393390000ba3373370000ba3363360000ba3353350000ba3343340000ba3333330000ba3323320000ba32f32f0000ba32e32e0000ba32d32d0000ba3293290000ba3283280000ba3273270000ba3263260000ba0963193190000ba0963183180000ba096317317,
0x1d00ef0000d61eb1ed1ec2c61fb0000de0f80c80d02050d80000d60c30a00be3500900c00d71e41ea0a13c710930833610c2b01973990ba1c501819a2b00000a03503bd3321090d70000d60941e01df1de1102b92850000bb28528417e2840000d80d71fb1ff0d60d60000ee21d0a31ea1e91cb3c521a0001e51e60de00e1e60000d80d721a0d70003c639f38610c0ed0000dc0dd1ee0f20000ee0a01e00020020000ee0f30f22260f30000e904f0ed0ee23e0ef0ee0000e904f2170eb04f0000e90a60a80e90000e00dc1f31b700019218301834500014e11e2990fc0000c31c53891a10000a31cc0a409f0000db0dd1fc0d50000de0d60d52060d60001b61bf4020ba0000a00c73be2280ad0001621572811620000fd0ad0fd0000fd0ac0ac0000fd0aa0aa0000ba09609f0960000ba09609e09e0000ba09609d09d0000ba09609c09c0000ba09609b09b0000ba09609a09a0000ba0960990990000ba0960980980000ba0960970970000ba0950950000964044040000964014010000ba0ae,
0xee0d00cf2402203c63c72231f10000ee1c92222263510cd0000cd0cc0cb23e0cb0000d61ee2050e00e00000df2152040ca0000d600e2030f21f82040de1ee2000df1f70000c80cb00e2070002072040e02040000d61de1df1e01e20f80f80000ee0f82272402360f53a32390c80cb00e0f80001f700e00e0000ee0d60f821d21c0f42343ce0ca1ea2150f80000ee3c63ca2212342390f83cb1f12073cf0df1fd0f80001c90a60a60000a01c91c90000d60ee1c90021c90000d60b30b11e01df1de2b93c610618f00017d17e27f31818f31800009a09809a0000d61171fb11700023823b0f52380000d60a00a20a90a60a11ec04f0e93511c83eb3ea2462170000d60ee1090a00a20a90a61c810b32d1c80000ee0a00a20a93330fb2482461ca20e3513be1090a10000ee0d60a11e40a20a20000bd0be28728817e2880000c33993a01c50eb0000d60a03bd3c01ea0e90000d60ee21c1e51ee1ce3c704f0000d60ee21c2251fb0ef1e51ee1ce3c70ef0000ee0d61fb2252ad1e41ea1e93c72c6,
0xd53bf18a18b33a15515c09807b0dd0000d61ea0db0dd2011e21e91e40940b40900bc0bb3bf33b3351873bf0000d60ee1c90942654020c31ea0db0dd2011e23830a20d51e91e40b42961c61c74040900bc0bb15515c09826d07e1613a02222263bf3c123c23e0f60f42d412c12a2992a21bb3bf0000ee1c92262271e20a22012233c63c420922d2353bf0c523e1ff0cc3bf0000d61c90ee1cb10910c39622522335b1610000d60ee1c91e91ea1e40940b42654020c32941442961c40900bc0b60b71380be2871c61c713c1434040bb1ed1ec33c1570981f60dc0db0d520115c1610de07b26a16216519418b1c11fd07e2a214e2670ba38a3c21061cb10c28e1650000ee1c90db0dc1e20a22010d53a02272263cb3c223e2350cc3c20000ee3c50c622322b1a73a03a00000d61571ec1e91ea1f01f615d0de0df1f816111927f1f60000d60b70b61ed1fb2c51381fd0000d60b70b61ed1371192c51190000d60ee1f70ca3ca1ea1ee3cf21b2373ca00023822c23e0f522c00023e23d0f623e000,
0x19411a18c1c119d0df16412a15b26831914e0ba2671640000d60942650b40904020c31c12940b61441e91382c41611ea1e412a1e00cb1f123a12a0000ee23a2352260f423a0001c910910c1062631610000d61c90942650b40904020c31c10bc2940b60b71382871941e91ea1e41440bb0a212a16112a0000d60bb1550981ea1e43873880ba15b3221c10001c41c61c709413814413c1430b60c326526a27f1c11402a214e2670ba29f11a1a13931f811a00019d0df2c31a211a0de11a0000d61c90940b40900bb2651550984020c329413c1441382961c41650dd15a1f01e91ea1e40bc0b60b70be2871c61c714320315c38826d07b07e19d1940df1e20a216112a18c26a27f1c11a21402a20de2b614e11a26729f0ba20300009413826512a19826831914e0ba26712a0001c90ee0a20940b428628912a2252233c53c42222351292e212a0000ee1c90a20940b43c13c723c2222260f60f423e12a2d412a0000d61e91ea1e40940b40900bc2654020c32940b60b70be2872961c61c70bb0dd,
0x2bd11d2151a109238611f14a00026538400e0b40b114314914a2bd2992970c309238611f14a0002650b138a0c132538514914a1361b31b81c22a238a0002650b40b14021c40c33191f02943870b61420ba1c31a129938a21514b1201f22002c738a0000942650b40be0bd0c13851b81c23910c331c3250bb17e27c3250003850ba38400e4013881a10ca2011f939138f1c73910004020c33871c21a138b1f81c40000ee0d61c90df12a1e20a20a33c50a43390000d633933818e3380000d60940b42654020c32941442961c413813c0900bc0bb1e41ea1e91650dd1f031933b33a1853190000d60940b42654020c329413c1441382961c41650dd1f01e91ea1e40900bc0b60b70be2871c60bb15515a0982031641861881c132026831919d14e0ba0df2c826716119426b12112a23a0cb1f81ff0de3190000ee0d00cf2203c73c522312a0002001210de1210000d62030940b40900bb2651550984020c329413c1441382961c41650dd15a1f01e91ea1e40bc0b60b70be2871c61c726d07b07e,
0xdf15819c15f3153150000c140509713a1392a52a60c331e1b918931713a0000ee1c90d60ae0974050b409009a3ff1830c616d0a21de1df1e021c09b0c10b127b0b70b627d19931e4013862a51381361432a42881ee05e33d1ec05e0000d61ee15805e05e0000ee1c922316b3540c60000d61c90ee10c0a21df1e021c21d35116b0c63151ba01f05e3d30261a80f105e00019c05e0db05e0001c90d60a21df1e00c61720260cf3d315f1e10db0c60000f30c622015f0cf0c60000d61830be1ed1ef1593361590000d60c10c00ed2881e52980000c331e3161c531e0000d61eb1563321560003d439210c2880000d60c10c01e01df1de0ed2830000c10c039e39d0ba39d0000be0bb09438a0b20b328828313438a0000940b30b24050bb3fb28314338a00023f2400f62400000ee1c92250be18316d35416d0000ee1c90d622222117c21a1e51e415233314a0000940b30b22dd18f18f0000be0b10b426538a14a4022950c31432942950002650b40b10c13850ba1b838400e1f014a298142145,
0xb30b22dd1e41e93c62b910609500017c0b10b409527c1361360000d60974050ae3ff0b409009a09b18316d31715816b2831593ef1e91560ae0001c90d60ee0b40902830c139f0a94010b127b0b70b60ed1e51e42a52223ef2983d43152ad2e71063ef0000ee0a61c922423835416c0fb24606620e3ef3ef0000a61c90ee0b40902830a70a90b127b0aa2a52262240a135416c2a50001c92830b40b12983d43152ad2d31062a50000ee22116b16b0000ee1c90d64050b40900c10970ae3ff09a18331740116d09b0b127b21d21c0a21e01df1de16b1583153a52a51580001bd1bc3153150001c90ae0974050b409009a16b3ff16d1830b127b0b70b627c2d31583d42c61061580000970c331e3161891b83173170000ee22716d16d0000d61ec1ee15833d15800013913614301f3150001c90ee0ae0974050b409009a21d16b0a221c3ff1830c10b127b0b70b613a27d05e19922723a31e2a53151382a42a50000ee1c922316b35016b0000d61df1e00971de38610c2883d31ec1ee1e133d0db,
0xd61ed1ed0000d61ec1ec0000d61eb1eb0000d61ea1ea0000d61e91e90000d61e51e50000d61e41e40000d61e01e00000d61df1df0000d61de1de0000d61d91d90000d61d81d80000d61d71d70000d61d61d60000d61d51d50000d61d41d40000d60ee1d01d00000d60ee1cf1cf0000ee0d61ce1ce0000d60ee1cd1cd0000ee0d61cc1cc0000ee0d61cb1cb0000ee1a31a30000d619b19b0000d619a19a0000ee16a16a0000ee1671670000d61571570000d61551550000ee1231230000ee1221220000d61161160000d61141140000d61101100001c939939a30d1b81990003423411993410001941973421940000ee0b30b20b12dd2dc2272dc00028219618928a1890000b20b32e704c0000ee22722223a3cf0c80000d00c92342390c80c900004c0fe0e023f1e23a323f0000d60ee1df18f3c52273490000ee2212233cf23a22c3c73cb3ca2010e03ca0000d61ea1f00d51f000034a34918034a0000d63c53c71eb0ca0000ca2002000000ca1f41f40000d617c1e51523331520000d6094,
0x34d34d0001c90a634c34c0000a632f32f0000a632e32e0000a632d32d0001c93293290001c93283280001c93273270001c93263260000a63113110000a63103100001c930e30e0001c930d30d0001c90a630c30c0001c93053050000a62f52f50000a62f42f40000a62f32f30000a62f22f20000a62f12f10000a62f02f00000a62ef2ef0000a62ee2ee0000a62ed2ed0001c92da2da0001c92d92d90001c92d62d60001c92d52d50001c92d42d40001c92d32d30001c92d22d20001c90a62cd2cd0001c90a62cc2cc0000a62aa2aa0001c92a82a80001c92a72a70000a62912910001c928f28f0000a62792790001c92782780001c92772770001c92762760001c92752750001c90a62742740000a62642640001c92632630000ee2272270000ee2262260000ee2252250000ee2242240000ee2232230000ee2222220000ee2212210000ee21c21c0000ee2102100000ee20f20f0000ee20e20e0000ee20d20d0000ee20c20c0000ee20b20b0000ee20a20a0000d61ef1ef0000d61ee1ee000,
0xd60ee0a40a40001c90d60ee0a30a30001c90a20a20001c90a60670670001c90a60160160000a61c93ee3ee0001c90a60330330000a61c905f05f0000a61c93eb3eb0001c90a63ea3ea0000a63db3db0000a63d93d90000a63d83d80000a63d73d70000a63d63d60001c93c33c30001c93c13c10001c93c03c00001c93be3be0001c93bd3bd0001c90a63bb3bb0001c90a63ba3ba0000a63af3af0000a63ae3ae0000a63ad3ad0000a63ac3ac0000a603d03d0000a63aa3aa0000a63a93a90000a63a83a80001c939c39c0001c939b39b0001c939a39a0001c93993990001c93983980001c93973970001c93963960001c90a63943940000a637a37a0000a63793790000a63783780001c93743740001c93733730001c93723720000a63643640000a63633630000a63623620000a63613610000a63603600000a635f35f0001c93583580001c93573570001c93563560001c93553550001c93543540001c93533530001c93523520001c93513510001c93503500001c90a634e34e0001c90a6,
0xcc0a72060a92413ea2242410002472453de2060001de1df1e021d21c02f24101900a2443dc3dd3de1f01ee24b2470c43ee0cc0001de1df1e03eb2482463ea2252233d41ec1ee3df24100021c21d24102f3eb02f0002071f70cc2042070002042062040000b340340300009e09d09d0001ef1ea0d61df3ca1ee0c424b2380fa23f23723f0001ee1ea0a33bd3be2240d60003ca3c63ca0003503542223370002d70ec1e02d70003c73c52230cb00012a0cb23a12a0003363371953360002b22b314e2b30002212230a23bd09f0eb0001c90eb1c90000d61c921a21a0000d61e61e60000d60f20f20000d60ee1c909f09f0000d60a50a50000ee0c40c40001c90e10e10001c90d90d90000ee0da0da0000ee0ea0ea0000ee0ec0ec0000ee1c901d01d0000d63da3da0000ee21b21b0000d60ee24b24b0001c91ca1ca0000d61c90fa0fa0000ee2d72d70001c92d82d80001c90ab0ab0001c90a90a90000a61c90ee0fd0a60000a61c90ee0ac0ac0000a61c90ee0aa0aa0000a61c90a70a70001c9,
0x20b11721a3e61e51e42463d720b00020a1e01df1de3c63c52101ea1ee3e80ff0663e73e30370e03e21e211700020b22222121a1e51e43d73d620e1eb1ed21b2101163d200e1fa3e73e60373e60002362280f31160000a720a20a0000cc2640b14050bb0b30b21063ba3100c00c14032920c32453112933ae36017f18218d36138a36e30328512313c1171160a20ea0ea00007708710536e0002480663ad3ae1b83ae0000be0bd0b14050bb0b30b236e17f17e18d28736d36c13425628110314114400f3033030001ed1ef3c02410004050bb01900a2442f62f713e0900c00c12923ba0002640b14050bb0b23bc3100c00c12922451d53ea01d2242252230a23eb1e01d73d43bb0001061081073bc0cc0000cc0a20a90a73bc22122221a1e51e43d72482463bb03e3d61ef1eb0c43bc0000cc0a20a70a93ba1e41e93bc2462063eb1ed2262240e93bc0000cc0a20a93ba1e91e40a73ea01d2233bc3bc0001e01df1de0cc0a90a72062412212223c53bc1ea1ee0d92492483e80cc0001e01df1de,
0xa702f0cc00010620a3e33cf01900a2440a921c0a21e01df1de3dc2063de3e61f021021b0cc00010d10a0ea3e300020a3e33cf1e01df1de2063cf0003e320d24524620b0a23cf1e41ea1e90cc3cf0003d73bd1ec3cf00020a33924820e3cf1df1de3e63e31ea1f03dd0ce3e30001ec1ee3df3e60001de1df1e020e06620a2d721b2102403e31f72043e70cf0370e03e21e23e300033920e24820b20a0a20aa3cf1e41ea1e93dd3cf0003d63be1ec3cf00020a3e61e01df1de3cf21c3391ea1f00ce3de3dd2493390001de1df1e020a20c0ce1ec2003df3e024920f24f1173e21f11e20ce0001df1e03d40de0c72152361e20ce0ce0003e63cf21c1de1df1e020a3cb1ec1ee2003df3e024920f3391173de3390001de1e004724f3e13e21f91e20f21170003e821b2103cb0001de1df1e020b20a0aa0cc3de1ea1ee24b2100ff1173d13cf22c2373cb3ce0e02013cf00020b0a23e61e41ea0aa0cc1e93e600020a3dd24920f3de0cb1ed0cc00020a20c0aa0aa0003d73d61ec3e600021d221222,
0x1d522222121a1e41e50a910e08e20a4050940bb14a0b335f0be0920c312324820e3742202410e12fb3d41bf1c223e0f722a11639c07f1c739c0000a90360c42321ed39d3d02200000e139a1c32fb0004050bb35f0be0bd0940b30b236017f17e18d36128738a36e13512336d36c30324f2fa2fb13f25c2f91230000cc1612853bc10d10710a2640b10b222021d02f3bb3ba3bb0002640b14050bb0b30b20a90a73bb2212222ce2dc2dd24522511635f03e2db0be24913e27a2200001612853cf2850000cc10910c1610b14050bb19921d21c35117f35221f16100021f2200f321f0000b14050bb0b23e330d0c00c14032900c322330e0be19922723a0cd35c17e19900022322c1991990000b14050bb0b30b22212222dc2dd11639d2db09013e3e300020a3cf01900a2440a921c0a21e01df1de3dc2063de3e61f021021b3cf00020a0cc10d10710a2640b10b20b34053ba0bb3100c00c14032920c324520c3112933ae36017f18218d36138a36e30313b2852dc0a22850001060cc3bc3e3,
0xc13853841b639c0003720c00ad1eb3bd2243be1e51ee2003823881b83720003720c10c00ad1e50a43750ad0002d70ad0ad0000a90aa10e08e20a0b10b42652ed2790b70bb0bc39e2480661d720e3663be1871851e41e93693650be0923670c31d92101ae3c631a2230c139631f0000b10b42790bc0bb0b72ee1391381432ef36e30130025610336525c18536639e0000a910e08e10a20a22122221a1e51e439c30f4050940bb0b20b335f2f80be2491d92100920c30ad1eb37337e03639d23239c0000c421b3992382fb39a37f1b80ad00022222121a1e40a910a0b10b42652790bb0bc0ad1eb2200c139e30f30f0004023d00c32200000bc0bb22222121a1e41e50ad30f35a0c10c218718537f2203991c30ba31f0ad00022222121a1e41e50a910e08e10a1d539c0b10b42652790bb0bc0ad30f35a0c10c218718537f2203991c30ba31f39c0000bb22222121a1e41e539e37f4020c32203993731c30ba39a17023822a31f31d0f31600ad0ad0000bc0bb2222210c139d39e16f0ba31a39e,
0xa90aa1de1df1e010e20a39c4050940bb0b20b335f2f80be21009218f0c32233960c00c13761ec0ad2d71ea1f03853841b631d00022322c39939a1b80ad0000a90aa10e20a0b10b42652ed2790b739e0bb0bc2480663661871853693650be0923670c32101ae3c631a2230c139639c0001de1df1e008e10a10720a3bb2212223c63c52252101d81572451d61e82650940b20b32f815700039f3761e80002212221de1df1e03c611639d3c43c51ee0ff1ea2250a93bb1e84050940bb0b311035f0900be0920c33991bf1b515738b23f3761b139b15700016015726913e11b2f91570002220a93bb0b10b42652ed27939f37639911b0ba2661851603621e800010e08e39c20d1d63730c20c33800e93bd22722623a1e41ea1e91f01e80c03973a11b13a10004023853841b61e800022122221a1e51e439f3801e73800001e71e80f21e70002222210c30c240239f39d11639f0000a910e08e10a20a39c0aa31f4050940bb0b20b335f2f80be2491d92100920c33721e41ea1e91f00952233960c0,
0x3bb10716f13b1de1df1e00a908e10a20a10e1570aa31d24724620d1d61700940b20b32f81700000a910a20a3732640b10b20b34050bb3100c00c14032920c324520c0aa3ae2933112dc2dd14a0be21027a30313b13b0000a908e10a20a10e30f0aa3744050940bb0b20b32f82492471d921035f2dd0be2230920c33733723961eb1e41ea1f00c00c13843851b63730000a90aa20a0b10b431f24620d39e2d23740000a908e10a20a3e338009430f24624520d39e28f30f00008e10a20a3bb0ea10e16f21d21c21f39a0c03973981b216f0000a21de1df1e021c21d37739a2252233d41ec1ee2003a43873883971c339a0001de1df1e00c20c33863770000a21de1df1e021d3960c13863a439a0ad2d71ea1f03853841b639a0000c11de1df1ec1ee2003853881b83a400021d3960c10a21df1e021f21c3d43772270f03991b81c239a2390f33a402639a00010a20a0ea10e08e1073bb0a93a11e01df1de1570aa31d24724620d1d61700940b20b32f816f0000a926539e3763fe0c3386170000,
0xbb0bc35a31c19231a3591a51a500019910e0a93cf20a1bc4050940bb0b20b33100c00c14030c31700aa39837b1eb1e91cc3d62dd2463d73601ce17f2403521bc0000c01e51e437a3d72473ae3980000940b30b20a93cf20a2212221cb2dd21a21037a17000019910e0a920a0b10b42652641bc0aa2750bb0bc3120c10c23fe3784023a81e41ea1e91f024720d2063dd3dc3671ed20f12f0be3823541bf1922661bc0002643cf20a2212221cb21a3781e51e70c13d73d824620e3ae0c337a2103b60bd0be35e09231c17f1330bb27d1bc00006624624835f3623631873b60001e53d73782463ae3d61ed1eb0c10c33921bc0662483b73b61b803737a3e72021e637a00026319919900020a3bb10710a08e17021c0a21e01df39a10e2640b10b21104053ba0bb3100c00c13772923a424520c3d435f3ae29321036030317c20c00021f21c21d39a0c03973981b239a00016f10a10720a3bb0a913b1702640b10b20b31104050bb3100c00c137729224520c35f3ae2932dd36021017c303170000,
0x1041b824f3b437800020c3cf10910619910e0a920a3bb1bc1330aa1660c00972653780bb0941e41ea1e91f00b20b33dd3dc24924803f3de3a91d01b21b12dd3143b83b92230c33503a81793140000a93bb20c3cf1091061330aa1bc19910e20a1554050940bb0b20b34030c33981660c137b1eb1e91cc3d62dd24620d2273d72171ce17f2403521660000c33983783a83131ea1e91f02462061743dc3a91ed1783821bf1c51b51a11c33220183831661660001e43983783980003bb0b10b427537a1550c137b1eb1e93d62472463b23d70c31ee2003823881b81550000bb3bb3782914021ea1e91f01550c33dd3dc0983a829424812f20612d3a91ed3821bf1c51a11c329f2153832991211550000bc0bb1e51e437a3d73782490660c13983b10c31b81b631c3af31a17b37a00019910e0a93cf20a2212221cb21a3781e51e73980c00c11a33d73d80c317037a24620e4030b42103d61eb1ed1cd2981a53970bf2762ed1330bd0be27d31c35e17f1330000b60b73152e73970000c10c0222221,
0x4050940bb0b20b32dc35f2dd0be22511603e2db24913e27a1660000a70a90b10b42ed0b60b720c03e03c2242250361d53d42e72321430f41791790002222210a710710623d1e01df1de3c63c52251d803e03c24523d0002222210a70a921a1e51e73b91284050bb14a3b803e03c2242250361d51233d42320661ef1d90f40760cf23d23d0000940b30b20a70a92492482f81233b80002222210a72472451d603c3f41d82253c03b90000b40b11e71e52222210a70a92ed0b720c03e03c2242250362321280f41791d53d41280000a70a91ef1d93000cf23d24f0761790000b70b40b12492482ee13814330130025625c10320c00020c3cf10910631421d21c21f3524050b10b42d32d41393140000bb35135217f35200020c3cf10610920a3bb0a919910e3141e01df1de2063780c00972653a80bb0940c30b30920be37d35022522318f3140001df1de20a1e02060a93780c03a80c32653cf2211cb18f37d21037d0001df1de20a1e02060a93cf3773a83ae0c13a437b0aa1cb3e824936e3ad,
0x3cc00e1f71e31e10de1ee0cf0c91dd0e70001e01df1661d401922723a2d70c83871d71e12650163ce0942340b20b31110f30f62e522b3ce0000a21df1e021f02f21c21d10710616601900a2441d41290f50e71b20622461d60e210201602622d2343cc00e1e30de1ee0cf0d01dd1290002d73871d72650160940b22f72f61291290000f53ee2320c40e41d71b20003771de1e02d70c81ec1ee3a41e33874021a13870003eb2461d73ea2252233d416600010a1073140a916623d10910634c2740bb0b140523d0000a923d1e01df1de1bc3ea2461d63eb22604f3c70ff23f23d0002252233c61bc0000a70a927a01d3ea23d2242252233eb3f41d71d93be09523d0002461d63eb2262240e927a0000b40b10a70a901d3ea2ed39e2242252231d73be3f41e41e91d93c623d0000a70a910a10731422122223d1661092740b10b20b32dc4052dd2ce0bb22511624535f2db03e0be13e24927a1660002222210a71661e01df1de3c63c52251d803e03c2451660002222210a70a921a3b91e51e7179,
0x22900022223810222121a1e50a92fb29139d2072130f30d81a41f538103d3ac1c33810002380f520723720700022122221a1e41e510e38039d2fb37f2fb00008e3c30df2131dc0d03c30003bb31423d3bc1091061ad21d21c21f3524050b10b42d32d413923d0003bc0a71ad1161e01df1de20601d3de2491ca3dd1cf1ad0000a70a93bc1162472462453eb1ce3d71e41ea1e91f03dd2063dc1d003f01c07301e2371160000a70a93bc01d3ea2241cd3eb3d62481e41ea1e93dd1160000a93bc2212221cb27437c1ad0c00972650bb09418f0900b22dc11613e2db1ad0001e01de0a71df2060a93bc1ca3e63ee2241cd0362323df0ff02b37c0660373da10005500f37c0003e80e436e25610437c0003771e01de0a71df2060a92492483de3e81ec1ee2003a437c3e03884041ad1ad0003bc1cb22222121a1e53d72482463d63ee1cd2740003143bb10710a23d21d21c21f1290e71092743520b140523d0001290a21df1e021f21c21d1660192441d43ce0e71b20622461d60e210201602622d,
0x1022130f31a43aa03d3ac1c32070001070b40a90b12ed0b726522122221a1e71e41e522908e23d0fa0c70f43cd1f522039d10e26410b32830a3323081a50c322000012b1070a90b40b12ed20c0b70b622122221a1e71e522908e22423820e2072ee1391381432ef36e30130025610325f0541023813c32133c10fa0e02371152e60fa0001070b40a90b12ed22122221a1e71e41e522908e0a723d2fb10d0ea29110b39d12b0c70f43283cd1f53293273322250bb0bc35a35935b19212b0000bd0be18e3343290bb24035b3290000b40b129120c0b722922220e2072ee12b1381432ef36e30130025610325f0541022130f31a43aa03d3ac1c312b0001070b40a90b12ed0b726522122221a1e71e41e522908e0a723d2fb0c70f43cd1f522039d10e0ea10b32830a3323081a50c32fb0000bd0be18e09230a3343291aa0bb35b30a0000a90b40b12ed20c0b722922222122423820e2072fb2ee12b2911381432ef39d36e30130025610325f0541022130f31a43aa03d3ac1c32fb0002282290f3,
0x1ea2293c41e01bc0a923d0b10b42652ed37738611b1fa38d11c29109010e0e10bb0bc1bf33c3062660be10b1923623060001f50b40a90b12ed2651ee2292222210a739d10e3ad2073ae1b81b61c50f43cd2ee3b40fc3b511c2f525f11c0002222213c51bc0a91e810e2913ad0c11b83863881a120538600008e0a70a92462451d62f80b10b42653ac2ee10d1392912ef0c10623b11021001b81b608501c3af3ac0000940b20b32f82f80002462220a90b10b42652ee1e813910e2ef2910621021000852121a43ac00022222108e0a910723d21a1e51e41e73340974050b10b422024620d1d62ee3c01391d82ef0621021000852121a429137e10d2200000f30f121221200040237e0c337e00022922222139d1a410e3aa03d3ac1c31a40000bb33333417f33400022122221a1e71e41e522908e0a910723d0b10b42ed22010d26429110b39d2070c70f43283cd3291f53323270bb0bc22535a35935b1922200000b40b129120c0b722922220e2072ee1391381432ef36e30130025610325f054,
0x1003b101c1b63b03760000c11d620d08e0e93bd20f10001c1a910d3b03b11b622000029140210e0c33963ac0001f01e91ea1e40c13853841b61a900008e0a70a910723d2212222292201e01df1de1bc3c63c53c42101ee1d80ff3ac1a910d4014050942f80bb0b31103ad0903a83100c310b4020920be16d33709919235619e26913e11b2f94010000bb1ea23f33f35617e3560000c04030c33ad1b81c53b43b50473ad0002292222210a90b10b42ed2642910b710b39d2072404010c31a50920be3371923560ae35817f4010000b40a90b12910c12650a73ad3ae4011b81b61c52ee3b40fc3b513925f2f54010001df2222211de3c51ee0ff1ea2293c41e023d3064050940bb38e1fa38d0c31a93130bd0be34234817e1a90000940b20a70c00c139d10e3ad2931b611b29a1a90001df1de3c51ee0ff1ea1e03c61bc0a923f0f41a938e3a838b10e0e11c21be39b38e0001df1e00c20c337738e3901b138e0001de0c039d37740310e1a93ad3891b82053881a90001df2222211de3c51ee0ff,
0x2914050942f80bb0b31d921037230510d31039e10b2233260953260000a93071e41e91bc39e10e30539610b0c335f0920be3050003a83100c310b0923500be39e0000a70a90aa2f82101d92490940b23c708e0c00c14032920c310e10d3721a93720003c70a90aa08e0a70b10b42652ed0b720c39e10d26429110b0c13b11b63b025f3b20921d92100be17b31a3503262231e41e93c62910000bb0bc31a31a0000b40a90b12911b82650a70c31c53ae3b43b52ee25f1392ef25f0000b40b13c708e0a939e29110e31f30510b39e00008e0b43c70a90b12ed37622420c0b72650aa0a70c11a93be1d72ee39e13913814310b2ef30536e10e3013003b12561b63b039e0000a920c0b72650b40b10aa0a73ac0c11a93bd1ec3be20e2ee39e13913814310b2ef30536e10e3013003b12561b63b03760000a90aa08e0a724724620d1d62f80b10b42652ee1392ef0623ac2201de37610d01c20f1d83c73c70000c11003b101c1b63b001c0001de1df1e00c11d620d08e0a73771a93763a410e0da1d8,
0xb40b10a70a901d3ea2ed22422522320c3eb3f403c1d71d92d71661e92ff00030d0a70a910723d2212222291284050940b20b32cd1de18f2252da2492481d82f83492451062db2dc2cf13e1423022fe14e24f2ff3020000a703c3ee2452da00022222121a1e51e41e73342cd00022222130d0a71072cd1061281e01df1de1bc3c51d803c3ee2451280000b40b12292222210a92da2ed0b60b720c3ee2cd2242250f42e713814e2e50f72302d52d91402cd0000b40b12292222210a70a92472462453f42ee03c3f222513913820c03f2d630114714e2da2d92402382da00022122221a1e71e53b91791281280000a70a910723d08e4010aa3c73261e01df1de1bc3754050942f80bb0b321018f38739e10e10d31d30d10b30d0000940b208e0c00c14032920c310e10d3a40ad1a92d73870001df1e008e1de1bc3c70a90b10b42653ac0c117b10e10d3753771a90ad3873750000a90b40b12653ac0c12ed20c0b70aa0a72643b110b1b625f3b03b20920be17b35031a17b0003c70a90aa08e0a7,
0x4053521670bb20a39a10b04f3ba31035f0c00c14032920c33ad3ae2932493032930002ff0a21de1df1e021c21d10723d0b10b426532c02f3d410612916603310d01900a2441d43b10c40900bb2cc33d0330000b40b121f21c21d2d32d41393d40002ff02f0a21de1df1e021f21c21d23d0e716610d01900a2441d43b10900bb2cc33d1fe2d71e30673ee0622461d60333cc0260330000a21de1df1e021f21c21d08e39a26410b3522cc33d32c2252233d432c0000a21de21f21d21c3522cc33d1e01df0ae0bc33c35419218733a35500e1f00c80f522c23932c0f319302632b32c0000ae1ec1ee33d20018733e33d0002cc0ae0bc1de1df1e035433b1ea1ee24b3540000c13b03b11b63b10001de1df1e00bd0be33c2cc00008e10e10d39a39a0001070a90a730d3022cc0940b204f01d3ea22522318f2ce2ff1062ff0002472452f804f0000a70a927a01d3ea2f82242252231d93eb0951d73be2ff00030230d0a91070b10b42cc1062ff2461d627a3eb1df1de22622404f0cb0ff23f2cc000,
0x21f21d4053521670bb23d3eb05f2480661d70e72a410d14f03623a1cf2e413513411114c2f92fd0370730e507708723c0e60f41ab2d023922d0c00992e913d2fc1b13130bd0be17309c09226e1ae3130001df1e00c20c33923901b11b10000941de1df1e04033771af1ab1b040401f1ac1ab0000944034050bb0c11a93851b31b81b61c529c29d38826b1401af2043413181af00002f22322509421c04c21d3eb06614f0b221f0362322d12e303600004f14414f2fa14f0002e82e313e2e300021d21c3eb24821f05f09404c0b30b23fb2d11440872e82e30e814c14e1402392e52ea0262d10003eb2480b30b21df1e03ad3a83940c20c310c2884021b12a43901112a400022322509421c04c02f04f0b30b221f2f82f708714c14e2e52fa23a0261440360e82322392e32ea1400e70002ff1070330a209411029302f0b21df1e021c21d0e716610d3ba3ba0001070332ff0a209411029302f04f0b30b221d3ea01900a2443ba2f62f73ee10d13e14622723a1292e21290000940b221f21d21c,
0x1691680001df1e023d0bd0be11134817e1110000a204c0773cf1063d40941df20a40521f21d21c35210b05500a1de0193dc24400e1f03641f50f21131cd1e02063e63dd24b1101670bb23d36236319419534334411219228028211e11b1692eb3440000940b22f62f711e2f600004c1de1df1e02063e60bb23d3df36233f19119417e3433643da0663640000bb04c1de1df1e020623d35f0bd0be11117e3603482483e60550000be0bd0b30b21df1e023d3472871111110000be0bd04c1de1df1e020623d3e63df3480ff17e3473df0000a21de1df1e021f02f3bc20605501900a2443dc3de3dd3e61f024b0673ee36e0771cd0663e13da0770000a21de1df1e002f2063bc21f21c21d3eb05f3ea2480661cd3e03df3da1f71ea0e005502b1e20770373e20550001072ff21d21c0a221f0330940b20b311029302f1292252233ba10604c31301900a2442f62f713e14c14e3fb2e51441431400262e00f32ea23904c0001292232250330942ff21c3ba10604c1cd1070a211029302f04f0b30b2,
0x940b30b24050bb0903fb0c00c11a912f40329a10c0c31b639929a00023d4053e318f39624604c1692cd1163cf1060940b30b20bb0a91e91cc3d71c82dd1ce24035239e0001e51e41e733418f0003e305504c16923d4052cd1163cf1060a90aa0940b30b20bb0a718f1ed1ef1d03dd2dd20f22337d0be0920c33793960ad3960003cf10e10c37937900035f35010b37d0001690a904c1eb1e93d605500004c3e316923d4052cd1163cf1060a90aa0940b30b20a73de2492103dd2dd1ea09f18f0000940b34050bb1690a70a904c1e01df1de05520618f3e33cf10b10619910e10c37837d0c039e3e30001690a904c3bc3ea1063e31ad10c3e300022522318f18f00004c23d21d21c0a221f1e01df1de07720a3cf2061063d44050940bb35216711010b05501900a2443dc3de3dd3e600e1f021024b0f53641cd1f50f21132f611136234419406604636e1030d110402a2111682ec28228016911b2eb11e1690000b31351322ec2ec00028028219216328000021f21d21c3520261680f3371,
0x1cd2d32d21391381430b60b72d42e52e12330f42310f30ab2141ad0003991690a904c2741163450003092650b40b11690a70a904c23d1e01df1de2063363cf10617826310b1ad2212222291cb39f39d0904020bb0bc16a2cc33133c09833d3b61cd3e83992491bf1c53623453990003451973450003363090b104c3cf10617826310b1de1690a71e01df2060a923d0aa3de2493e63dd0ff1ad2cc3300ae0bc1ad00004c3363cf30926516910e10c37817800004c3cf1063090b40b11690a923d0bb27510b35f0bd0be34834717e1ad0001de1df1e03090b41690a904c23d3bc1061ad10c3362212222291cb37c39d2492480903e80bb2cc33d33600004c3bc1690a72060a901d3ea3de22324903c3dd1cf3360001690a70a904c23d4050940bb0b20b33e32cd1160aa3cf10618f39624724620d04f39e2061ed1ef1d03dd2dd20f09f22c1f02df3dc03f29a11833610b19935010c0be1783090921bf0c33823090000bb1690a923d36017e33636d0be3360001010de0d12081f83e90d30850d1,
0x13310b16a3b60be34818e18d32f1e634619336b0373e70d32102050e00de2011f534b16e0f322a2d80922e70c328f16a0001e62021e600024629428f3ae10e28f0000b62e71391432812e70000bc0df32f1fa18533832f0003cf13319910c1330003cf1e40a91e53d72463d61cd1ed18f0ae0bc20e2482650b40b10a70aa2d32d21380b60b717a3b63660be34828719317a0003cf0a70a910b19910e10c37a17a00004c3453cf39916932e1cb0a332e00004c3453cf1063993090b40b11690a70a923d0aa37e1e91cc05524620d3d72d21ce0b60b72d31391381432d42402e52e12330f42310ab0ac32e0000a90aa3cf2650b40b10a732e20d2062d21ed1ef3dd20c1ad0ae0bc33033b10b18519933a10c1f030b37e0c137e00020d2d22460bb27510b36017f36127d1301ad0000a90aa0b40b10a71ad3de1ed1ef3d63dd1f02483dc03f32e0ae0bc33033b33a17a32e0003ff0ae0be0ae0000bb27510b32e3600bd0be17e36f32e0000a90aa3cf0b40b10a72492103e63dd1ea3d70a43d620e,
0x3fe2651de1df3851b61a138431a1e30d515e2bd29513727f1370001d72463462650b40b11f00de1e32723fe31c0c32941a93ae10d1bd00016a3461df1e00b60b72c52c61382720001cd2232251d72483462651de1df1e02722cc0ae3b60bc3152bf3fe09130b0c310d10c4023a51b41bd33e33b31b24b1b60f53a223233e00016a3462652cc3152bf0910c34023fe0ae0bc0b41de1e018118718509d33e31a0961f70ba1c02bd03d13713817729e2c226c15133e0000ae0bc1de1df1ea1f033b33a18531500016a1d73460b41df1e00bb3152bf2720bd0be34817e18d3423401e127200016a3460b41df1e00b60b72c61381432c52bf1e12bf0003460b40bb0900c11d72462650b11df1e01ea1f01a90de10d10c19a1e32153ae1e20c30f23a51f931527b0bd0be34a34834719331500016a3461df1e00b60b73152c631500016a1de1df1e00940b20b32b934600023d04c1690a90a73090b10b43993453cf10632e1e51e41e711418f3d70ae24824606620e0bc0553d61ed1cd17a221222229,
0xa901d3ea3952231e10002bf3460b40b11df1e00bb27b0bd0be34817e18d3423401e134800032c0a70a93462651f01cb0de1e32723fe31510a10934c0bb0bc1bd3eb2243ea2472453673120be10d0913771bd00032c0a93b61bd0be1bd0001f00de1ea2151e20f21f91e32723460b40b11df1e03150bb27b0bd0be34a3483471933150003460b13d42d739a10832c26410a32c0003463d412221f21c21d1df1e002f13701900a2441d418218e0c43d11fe2d70f01e31b22461d60163cc2332d70003460b41820900bb0bc33d10a3653661851820001de2cc33d33d0003462653b110d3773a41820002bf33e0ae0bc18e10a36536618518e0000ae0bc3463fe2651de1df30b2cc10d0913b10c340218e0002bf21f21c21d3460b40b11df1e00bb35227b1090bd0be34817e18d3423401e133e0003462650b40b11df1e01663eb05f2482461d73ea2252231cd33e10a1093b634c3520bd0be35e18e18218d1bd2bf3fe31c0c32943ae10d13724b0f534d23218535813700016a3460b40b10c3294,
0x18d36d36c2561033b104700f1011a42121a400010e0b40902292222650b124606620e3ae0c30bf3b72d81a61a600032c1e01df1de31508e1bc3460b40b13752d21083750002bf2721f01e30de27200032c1de1df1e035a1bc3152212223c52da1d831500031532c1e01df1de35a1bc0a93ea1661d62260cb0ff23f31500035a32c0a91de1df1ec1ee1d70cb2222263eb31500034831534800032c0a93460b403e1d71ce3eb2212222293a40900bb0bc33d10935a35918535a00034626539d10c3773a43a400032c0a73462651bd2bf1e110a1093610ae0bc30c3770910be35e03e22122222935a35918503e0000ae0bc24724536735e0000ae0bc0a70a901d3ea34f22303e00010d10c30c30c0000a70a90b40b10bb27b34c0bd0be2212222290f736017e17f18d36136e36c36d2560161033f222425c24503e3610000a90bb34c2222212480662da34d22422535e17e19535d34e0f70f70003461bd2bf3fe32c0a72651de1df3480ae2cc0bc09130b0c310d10c39f1e12472453b21e10000a7,
0x22b22b0001f91de1df1e03bc0770a90a720622e2222291cb37c2492483e81ec1ee1ce2000e43e003f04e3e73e11e30e40001f91de1e01df0770a72060a93bc3ea01d2233de24903c3dd1cf22e0000a93ea2242233eb35206622e23e0e30ab0e30001de1df1e032c31508e1bc0ca1ec1ee2000cb3c822623a23c0f63c90f81e30f212a1f91f900032c1e01df1de31508e1bc0a73462650b40b12723fe3752212222293c60ca2101d81a40ae0bc32a10a00f0be31c35e3670c329439d10e3b31b81c53b43b50470ca0003463fe37522132c1e01df1de31508e1bc2220ca1d832a10a0ae0bc3c60a72650913fd0c337739f16d4021a510d1a309d31216e2450f30f136821419700f36a00f0000ae0bc3fe2650b40b12463b62ed0be10831c28f0c328f0000ae0bc31508e32c0a73462651de1df1e032a2cc33c30b10b10d31224536818719736936a04732a00027237522132c1e01df1de31508e1bc2220ca1d83c62102290a70a93462650b40b10bb34809027b10a39d0be27910e1081a636017e,
0x1df1de1f90e420a3cf2062440a93461ec1ee3e62002492483e03de04e0aa3e11031cb1e303f02b1e30003782440a91f91de1e01df0e420a2063cf3462650b40b12722ed10826310910b3482cc3310911cd39f2d23460002441f90e43cf34626510e10c3783780001f91de1e01df0e420a2063460b40b13d41080f53e624420c2ed24400016a0e43463d410812221f21c1f91de1e01df20a2063cf0b40b12722ed01900a2443dc3de3dd2f100e1f024b33e0f50ae22b3da1fa0f914730436e2f32f41390f500016a2723460b11f91de1e01df0e420a2060b42ed2442f100a0193dc00e1f03da1fa0f91501471f53cf1cd3dd24b3de3fe2650662f214e2c12050d20d302a03710408730415114b2be2a02940913ae0e11601b631a30400034626537719b19f19e2a02a000016a0b10b42ed2442f10192bd13814d1462c12f33da0663da0000ae0bc1f900a1df1de0e420a2443dd1e03de0193dc3463fe3cf2652cc33c30b33009117510c0c309840209d18417631a1021002141a01c02120f607d,
0x37937e1991093790001e30a737910e0c20c33b23790000a916a1e30a70b40b137b3d63d72ad1fd24813900e2ae0de1e72023dd2f90000a90a21e30a73cf35c2212222291cb3d63d71cd24806610b0bb1c81331084030b42fa2f913f2fa0000a216a0a91e30900c039d10e3ae2aa0c34034030000a940531228f10b10b0000a91e316a0a70a237b3cf0aa3700b40b537a4050941e40bb0b33d63d71c81cd1fb24820e3503523510bd0be24017e35c28723a14c2f72de10835c0000a21e30a70a90aa37b3cf26310910b17a0bb18f32d35f1ea1f00bd0be3dd3dc24924803f37036d17e3700000a90a70a21e326310b3cf1090aa37b4050ae0b10bc2ed33010817a17a0003122630bb2630001e30a91eb1e93d637b0001e30a916a0b40940b30b52b91ed1ef3d62b81f013e2b737a0002630b10b20b33fb2630000a92752ed1082630000a20a71e30a93cf0974050ae0b10b43fe0bc2ed1081332630aa2d210e10c1cd31237a37b3d61e93120000a20a70a70000a20a90a90001e30a20a20001e0,
0x20f20803f2513d90d11f81f23e913009404f0b229a2b82b713e1f20000a91e316a03f20d2462470b114820c12f1302b61300001e316a0a90b40b12d21082ee1391382b62cb3011481480000a90a21e30a716a3cf37b2fa0b60b73790bb2752212222291cb2cd14a21a3d63d71c81e71ed1cd1fb24806613313c1441431084030b40943512fd2c80371e62c50d31352050e00de2011541f52c91240f322a12518935335535718a22a00016a13e14c2c32c500e3510000a91e316a3790bb2fa0b70b637b3cf27537a1e41523d63d71c81cd1fb20e35013c14414335117f18d2812750000a20a91e30aa3790bb2fa0b70b637b3cf09027528d1e43d63d71c81cd20e35035138a18d27500016a0a70a20c10c029b0c33cf2b928d2ab1ef1d010c1083dd2dd20f0ad28d0000a70a90a21e30aa3790bb2fa37b3cf0b12f91e41ea3dd20c10837e27510927500016a1e33cf4050b10b43792212221cb21a2ad1e71392ae3790000a90a71e30a24050972fa37b3cf0aa2f91e41ea3dd24920c3de1081ed,
0x2b63c60000a31161160000a21e30a92741161160001e30a23cf1f21e53521cb0a30a30000a716a0a224920d2452461f21ee2003cf1ce1e51ec37e0bb2310b60b71ad04f1083522063dd2b828d1d020f0902dd13f22c2df3520001e30a20bb1e91cc1c82dd3522403520000a70a91f21ec1e51ee20024924620d23137e2450b10b42aa1e93dd20c1081ad1ad00016a2310942ba2bb0b20b313f3fb2310000a70a90a21e316a24920d2452461f21ee2003cf1ce1e51ec4050ae0b10b42aa1e91f02063dd3dc1d020f2310b720c10812f2d337e2b514313810914e2e12e227823318527737e0001e316a0a90b40b12d22b31082ee2310000a216a0a91e30b40b124920d2453cf1f21ce1e51ec2ac09f2aa0b71082d31441431382d42402e12e22330f42310ac2aa0000a20a70a90ac0ab0ac0001e30a90a20a71f21ee2001e51ec3cf37b3e63d63db2492481cb04e0aa3e11051033de21520808503f1ff0d42490000a91e30a716a3cf22a24724624520d3d71e41ea1e91f01cb3de3dd0de3dc1ed,
0x16a0a70a20aa08e2a81e51e41e70ec3be22420e0e92411eb2644050940bb2570b20b315221737d36e2c617e17f18d0bd0be2f828710813414c2de13c1442810ec0001161e316a2a81e408e0b10b42642a71082640000a91e31160a208e2bb0b60b72a84053c50bb0cb1e93bd0eb2252dd10832637210a31010d3a12a80000a91160a70a21e316a08e3c50d60aa2b90cb2b81d922723a2f81082a90a41f02b713e1462e20cb0001161e316a0a22bb0b708e0b10b42a80d62641082a72d31e90cb2a80000b40b122722623a2d32e21382d30001161e30a20b132610a26431f2640001161e316a0b40b12bb0b70b608e1eb1ed1ec1fb1fd13800e1f70de2021f82b11402b514e17b1082a822723a2e22a80001e30a211608e1bc17b32639c10a17b0001160a216a1e308e3c60940b20b33fb3c50d62ba13f13e2bb1f42000cb2b70ec1f02bb00016a0940b30b21eb1ed2b93c50001160a90a21e316a08e0b10b42ed1082d22a72242252231ea1e91f02d33c63c51391381ed23a2b22b32e2204147,
0xde2b11f33fe0001160a90a20a71e61e316a3ea22301d2243eb24803c1cf2253f41d90e91eb0b11d73fe0b60b72c61391382c500e1f70de1f80f22b11402b60ab2d31273fe0000a21e60a90f30ab1d310205f0870ab0000a21e316a1160e92650b40b13fe0ed0c328c2943ae10d3fe0000a21eb1cd1bc1eb0000a71161e30a216a08e3bd22122222921a1e40e90940b20b33ad04f20d1d61082413c02dc2db1e613e1462c01e60001160a21e30a90a73bd22122221a0e94052cd10a0940b30bb1e71e41e522935f0be0920c31233d00c039d10e3ae2570fb36e17e18d36d36c25610325c3ad3b13ad0001161e316a0a20a70a93bd22122221a0e94050bb2cd10a35f14a0940b30b21e71e522908e1fb15314c2dc0f41083b820e2f71231230001eb0f43d21f53cd0f400016a1ed1eb0be0bd0e90940b30b24052c528715315300016a1e31e71e41e50b10b42ad2ae1390e90001160a21e308e0ec20d1d63c73bd0e91081e41e92f80940b20b30cb3bd0000b10b42d32d20b72f80001161e30a9,
0x901a901c10d2840000a91e616a1161e30b40b101d1d62ac1ea2b227a2463eb1ce2b43f21473fc1461f00de2152242d22652262380f31da10210004b33c0bb1362840bf2b02840001e316a0e90b10ae0bc18733c26f0be33c0001161e610a10934d34e1871870001162462511da1031da00016a0f22ca1260f30f11d10f30000a91e60b40b12462472ee30113914e03f2ef0621020e20851262f00e20000a90a70a21e614614701d2463eb2262382242452472da0ac0a610103f3011313f219022f0e53f200003f25c10303f0001e316a0b40b12ac1f01ea2b41392b32b62042b400016a1e30a21e60a71160a93ea01d2242252233eb3f42481d71d903c3be1cd1cf3fe4050940950bb0e30b20b31092dd18f3343333322b920417e0bd0be18d1b72bc2732870ab13f1341712ba28b12701d0001161e60a91e33eb1d71663be1e93be0000a20a71160a91e61e316a3ea01d2232253f41d90e91eb0b40b12243eb24803c23a1d71cf3fe1e91f41b72ad2ac1391380b60b72ae2e52c00ab00e127,
0xb12471021d02080761260621da1041db2af1392b12c31401da0000a916a1e30b40b12462ee2af12e2af0001e316a1160de2150b70b60b12c61391382c51f71f80f22b11402b514e2f51021001dc10200006212e2f52f50000a916a1e31160a71e60a22d20b70b60e92650b40b101d27a2463eb1ce2242262452472da3f40ac1d81d00ef1382c500e0de1f80a50bc0bb0900c11a910d10c3950ac0000ae0bc34f33a33b1850bc0001160a70a21e60ae0bc10a10934f34f0000a91161e316a1e60a70a20b40b101d27a2463eb1ce2262382241d62ac2d21ea2b22b41471463fc3f20e22b303f13110304e0e53f623722f0f12d20000a91e60a20a71e316a1160b40b101d1d62ac1ea2b227a2463eb1ce2b43f21473fc1f00de2152242d22262382472841d00761260621d11042b31db2b300010210004b12600016a1e31e62511da1900f22af0e81261d10f11d10000a91e61e316a0a71160b401d1d60b12ac1ea27a2463eb1ce1f00de2152652262382452842b32010f21da10210004b33c0bb,
0x1e91cc1b70a10d73342da17e17f17c18d0bd0be2042091d838a3402872bc1fc13413f0de2ba1f312d2811441412ca2ba0001e61e30a216a1160a70940b30b24050bb04f2452462472b91ef1d02b83f407609f1f02b713e29a0901030c01a904e10d3b12b90001e31161e60a91394050bb01d27a10a10934c34c0000a90a70a21e611616a1e301d27a2463eb1ce2242261d62452470b10b404b1e91cc2ad2ac2da3f41391380b71d81d02c01f400e0de1f32b11402b514e1850bb0a127d17f13900016a1e30ae34f2702711851850000a91161e31e60a20a70e901d27a2463eb1ce2262382472d20ac09f1ea1f01da03f1f81d007623704e04b10504b0001e316a1161e60a90a201d24627a3eb2262381ce2d20e90ac09f1ea1f01da03f20c0de2150b70b62650b40b12242452472c61391382c51f71f82b10f214012e2b61011dc1dd05f1d22373b24022961c91aa1f80001160a70a20c11a910d10c3b21c93b20001e60a901d2463eb2470733f92372370001e60a20a71161e316a0de2150b6,
0x2470a910a17e36d36d00035f3b610135f0003b92250bb0be33722500022122522500003c3b603f03c0001e421a17f21a0001e421a17e17e0001e735f06235f0003b92cd1093b90002452211e60a20a72473f42210002452212220a20a71e603c03c0003b60a91e41e50bb1e30fb1e40003b61e41e51e31e721a0a92571e700035f2ba1e30a21161e63b93b900035f24524500035f2472470000be10a0a93b63b60000be10a0bb0a935f35f00021a10a2212cd1e51e41161e72221e60a20a70bd0be2562480660f703c2da1091d522422521b1ef1d90cf07623e0be0001e71e31e51e421a10a0bb0a90a22222211e62290be2570fb36e17e18d36d36c03f2562da0162242560002cd11610a10a00021a1e32ba2cd2cd00021a0bb0bb00021a40521a00021a0e921a00021a1e71e700021a1e41e400021a1e51e50002221e32ba22121a21a0002ba2292290002ba2222220002ba2212210000a90a71e30a21e611616a01d2462451d627a3eb2262242381ce13940509404f0bb0b20b334c18f2b9,
0x2403b92222382380002292212402400002253b91e610a35f34e3b90001923b922921a35822900035f1e708535f0002251e419522500022536d19219200003c0bb]

theorem tm_805b : ∀ v, v < 24 → (Tm 0x805b).testBit v = true → v < 4 ∨ (7 ≤ v ∧ (0x805b : Nat).testBit (v - 7) = true) := by decide
theorem rm_805b : ∀ v, v < 24 → (Rm 0x805b).testBit v = true → 4 ≤ v ∧ ¬ (7 ≤ v ∧ (0x805b : Nat).testBit (v - 7) = true) := by decide
def desc_805b : descOK 0x805b d_0x805b_d3 d_0x805b_d4r d_0x805b_d4k d_0x805b_d5 d_0x805b_dg = true := by decide +kernel
def cert_805b : checkRef 12 12 4095 255 1932 73 (fullMask d_0x805b_fmask d_0x805b_d3 d_0x805b_d4r d_0x805b_d4k d_0x805b_d5 d_0x805b_dg) (inputs4 d_0x805b_d3 d_0x805b_d4r d_0x805b_d4k d_0x805b_d5 d_0x805b_dg) d_0x805b_chunks = true := by
  decide +kernel

-- params: depth 12 tokBits 12 tokMask 4095 perChunkM1 255 steps 1603 chainFuel 72 nfixed 1179
def d_0x340b_fmask : Nat := 0x20008000a808ab000000000000000000000000000000100000000000000010000000100050107e000000000000000000000000000000000000000000000000000000000000022c00000000000000000000000000000000000000000000000000000000000808a88027fffffffffffffffffffffffffffffffffff
def d_0x340b_d3 : List Nat := [0x7,0xb,0xd,0x182,0x100082,0x80402,0xa0002,0x184,0x100084,0x504,0x20104,0x80404,0xa0004,0x180004,0x100088,0x508,0x20108,0x80408,0xa0008,0x180008]
def d_0x340b_d4r : List Nat := [0x4070,0x400070,0x4230,0x8230,0x800230,0x4830,0x400830,0x800830,0x401030,0x801030,0x12030,0x42030,0x802030,0x204030,0x408030,0x410030,0x4250,0x8250,0x4850,0x400850,0x401050,0x801050,0x12050,0x42050,0x802050,0x204050,0x48050,0x408050,0x9210,0x801210,0x204210,0x208210,0x210210,0x810210,0x204810,0x210810,0x410810,0x810810,0x840810,0x49010,0x409010,0x841010,0x812010,0x842010,0x248010,0x1260,0x4260,0x10260,0x4860,0x401060,0x801060,0x12060,0x204060,0x48060,0x408060,0x210060,0x410060,0x9220,0x801220,0x204220,0x208220,0x210220,0x810220,0x204820,0x210820,0x410820,0x810820,0x240820,0x840820,0x49020,0x409020,0x841020,0x812020,0x842020,0x248020,0x9240,0x801240,0x204240,0x208240,0x210240,0x810240,0x204840,0x210840,0x410840,0x810840,0x240840,0x840840,0x49040,0x409040,0x841040,0x812040,0x842040,0x248040]
def d_0x340b_d4k : List Nat := [0x33,0x53,0x63,0x35,0x55,0x65,0x39,0x59,0x69,0x71,0x1052,0x892,0x10092,0x400092,0x800092,0x80812,0x5012,0x201012,0xa012,0x44012,0x804012,0x220012,0xc0012,0x880012,0xa00012,0x622,0x2222,0x1822,0x80822,0x5022,0x11022,0xa022,0x202022,0x44022,0x88022,0x50022,0xc0022,0x880022,0x2242,0x1442,0x800442,0x5042,0xa042,0x202042,0x804042,0xc0042,0xa82,0x400282,0x8882,0x18082,0x808082,0xc00082,0x22202,0x5402,0x44402,0x804402,0x3802,0x7002,0x15002,0xe002,0x406002,0x2a002,0x222002,0x602002,0x54002,0x444002,0x800094,0x314,0x10114,0x2214,0x100814,0xa014,0x202014,0x88014,0xc0014,0x280014,0x500014,0x324,0x1124,0x10124,0x800124,0xa24,0x2224,0x20224,0x400224,0xa024,0x804024,0x18024,0x28024,0x88024,0xc0024,0x280024,0x500024,0xc00024,0x2244,0x400244,0x800444,0x100844,0x5044,0xa044,0x28044,0x88044,0x808044,0x110044,0xc0044,0x280044,0x300044,0xa00044,0xc00044,0x400284,0x18084,0x808084,0x11104,0x201104,0x22204,0x402204,0x60204,0x5404,0x804404,0x7004,0x111004,0xe004,0x406004,0x2a004,0x222004,0x80c004,0xc04004,0x888004,0x70004,0x540004,0x700004,0x5018,0xa018,0x44018,0x804018,0x280018,0x328,0x10128,0x200128,0x2228,0x400228,0xc28,0x800428,0x8828,0x100828,0xa028,0x500028,0x400248,0x1448,0x5048,0x201048,0x18048,0xa00048,0xc00048,0x2a08,0x402208,0x44408,0x101808,0x7008,0x203008,0x111008,0x301008,0xe008,0x406008,0x2a008,0x602008,0x1c008,0x38008,0x888008,0x540008,0xa80008,0x700008,0x270,0x200070,0x800070,0x100b0,0x4000b0,0x8000b0,0x330,0x200130,0xa30,0x2230,0x20230,0x40230,0x800430,0x1830,0x8830,0x5030,0x11030,0x201030,0x202030,0x18030,0x88030,0x808030,0x50030,0xc0030,0x280030,0x880030,0xa00030,0x100d0,0xa50,0x40250,0x40450,0x1850,0x8850,0x5050,0x11050,0x201050,0x202050,0x804050,0x18050,0x808050,0x50050,0xa00050,0xc00050,0x10190,0x800190,0xa90,0x400290,0x8890,0x18090,0x808090,0x110090,0xc00090,0x20310,0x800510,0x11110,0x201110,0x220110,0xa00110,0xe10,0x40610,0x2a10,0x60210,0x440210,0x1c10,0xc0410,0x880410,0x3810,0x101810,0xa810,0x88810,0x7010,0x203010,0x15010,0x111010,0x301010,0x602010,0x1c010,0x80c010,0xc04010,0x38010,0x888010,0x70010,0x150010,0xa80010,0xe00010,0x360,0x800160,0xa60,0x40260,0x40460,0x1860,0x8860,0x11060,0x201060,0xa060,0x202060,0x804060,0x18060,0x88060,0x808060,0x50060,0xc0060,0x280060,0x880060,0xa00060,0xc00060,0x8001a0,0xaa0,0x180a0,0x8080a0,0xc000a0,0x720,0x20320,0x800520,0x11120,0x201120,0x220120,0xa00120,0xe20,0x40620,0x2a20,0x22220,0x402220,0x60220,0x440220,0x1c20,0x80c20,0x804420,0xc0420,0x880420,0x3820,0x101820,0xa820,0x88820,0x180820,0x7020,0x203020,0x15020,0x111020,0x301020,0x406020,0x222020,0x602020,0x1c020,0x80c020,0x54020,0xc04020,0x38020,0x888020,0x70020,0x150020,0xe0020,0x2a0020,0x1c0020,0x380020,0xa80020,0xe00020,0x101c0,0xac0,0x88c0,0x8080c0,0xc000c0,0x20340,0x800540,0x11140,0x201140,0xa00140,0xe40,0x40640,0x2a40,0x402240,0x60240,0x440240,0x1c40,0x80c40,0x5440,0x804440,0xc0440,0x880440,0x3840,0x101840,0xa840,0x88840,0x7040,0x203040,0x15040,0x111040,0x301040,0xe040,0x222040,0x602040,0x1c040,0x80c040,0x54040,0xc04040,0x38040,0xa8040,0x888040,0x70040,0x150040,0xe0040,0xa80040,0xe00040]
def d_0x340b_d5 : List Nat := [0x8004e,0x8010e,0x8020e,0x456,0x100056,0x80116,0x20416,0x80126,0x100126,0x81026,0x80146,0x100146,0x40906,0x400906,0x82106,0x102106,0x104106,0x108106,0x480106,0x9206,0x81206,0x801206,0x108206,0x208206,0x90206,0x810206,0x900206,0x108406,0x120406,0x420406,0x210806,0x409006,0x481006,0x124006,0x248006,0x490006,0x920006,0x92a,0x8012a,0x10012a,0x8210a,0x80120a,0x20420a,0x20820a,0x90020a,0x84080a,0x84100a,0x2132,0x100132,0x400132,0x120032,0x100152,0x100452,0x4912,0x42112,0x82112,0x102112,0x104112,0x108112,0x102412,0x108412,0x210412,0x410412,0x120412,0x421012,0x481012,0x92012,0x124012,0x920012,0x100162,0x4922,0x40922,0x400922,0x42122,0x82122,0x102122,0x84122,0x104122,0x108122,0x480122,0x81222,0x84222,0x900222,0x12422,0x102422,0x210422,0x410422,0x120422,0x420422,0x820822,0x421022,0x821022,0x481022,0x92022,0x902022,0x124022,0x920022,0x4942,0x40942,0x400942,0x42142,0x82142,0x102142,0x84142,0x104142,0x108142,0x480142,0x81242,0x900242,0x12442,0x210442,0x410442,0x120442,0x420442,0x421042,0x920042,0x49c,0x800ac,0x4cc,0x800cc,0x2048c,0x20048c,0x8108c,0x8408c,0x20408c,0x24008c,0x920c,0x80120c,0x20820c,0x24800c,0x102034,0x108034,0x120034,0x4d4,0x20494,0x200494,0x21094,0x81094,0x82094,0x24094,0x84094,0x82114,0x84114,0x108114,0x84214,0x900214,0x120414,0x420814,0x820814,0x92014,0x902014,0x920014,0x4e4,0x100164,0x400164,0x24a4,0x204a4,0x2004a4,0x810a4,0x820a4,0x240a4,0x840a4,0x4924,0x400924,0x82124,0x102124,0x84124,0x104124,0x108124,0x480124,0x408424,0x120424,0x420824,0x24c4,0x204c4,0x810c4,0x820c4,0x840c4,0x42144,0x82144,0x102144,0x84144,0x108144,0x480144,0x81244,0x84244,0x108244,0x90244,0x12444,0x108444,0x408444,0x120444,0x481044,0x4b8,0x4d8,0x800d8,0x8158,0x100158,0x20498,0x82118,0x480118,0x108218,0x90218,0x408418,0x490018,0x920018,0x204a8,0x2004a8,0x810a8,0x820a8,0x240a8,0x840a8,0x24c8,0x204c8,0x2004c8,0x810c8,0x820c8,0x240c8,0x840c8,0x4948,0x82148,0x102148,0x84148,0x480148,0x108248,0x90248,0x408448,0x124048,0x24b0,0x204b0,0x2004b0,0x210b0,0x810b0,0x420b0,0x820b0,0x240b0,0x840b0,0x82130,0x102130,0x84130,0x104130,0x108130,0x480130,0x102430,0x108430,0x120430,0x481030,0x124030,0x920030,0x24d0,0x204d0,0x2004d0,0x210d0,0x820d0,0x240d0,0x840d0,0x2040d0,0x42150,0x82150,0x102150,0x84150,0x104150,0x108150,0x480150,0x84250,0x102450,0x108450,0x420450,0x124050,0x24e0,0x204e0,0x2004e0,0x210e0,0x810e0,0x820e0,0x240e0,0x840e0,0x2040e0,0x400960,0x42160,0x82160,0x102160,0x104160,0x480160,0x120460,0x420460,0x124060]
def d_0x340b_dg : List Nat := [0x21a050a,0x21a048a,0x21a018a,0x212058a,0x3120586,0x70a040f,0xa12008f,0x1402050f]
def d_0x340b_chunks : List Nat := [
0x400ed0ed00003c07d0840ec0ec00002907d0820eb0eb00002906e0730ea0ea0000290600650e90e900001a0600630e80e800002707b0820e70e700002705e0650e60e600001f05e0640e50e500001805e0630e40e400000d07b07e0e30e300000d01f0220e20e20000720e10e10000400e00e00000630df0df00007f0de0de00003e0dd0dd00002b0dc0dc00007e0db0db00006f0da0da00006e0d90d900001a0d80d800001f0d70d70000180d60d60000730d50d50000720d40d40000630d30d300007f0d20d200003e0d10d100002b0d00d000007e0cf0cf00006f0ce0ce00007d0cd0cd00006e0cc0cc00001a0cb0cb00007b0ca0ca00001f0c90c90000180c80c800005b0c50c500004d0c40c40000460c30c300002f0c20c20000050c10c100004f0c00c000005b0bf0bf00004d0be0be0000460bd0bd00002f0bc0bc0000050bb0bb00004f0ba0ba0000010b90b900004d0b80b80000460b70b700004f0b60b60000010b50b500008a08b0b40b400008908b0b30b300008908a0b20b2,
0x11c00003c06006711b11b00002907d08211a11a00002906e07311911900002906006511811800001a06006311711700002707b08211611600002705e06511511500001f05e06411411400001805e06311311300000d07b07e11211200000d01f02211111100004006406711011000003e07f08410f10f00002b07f08210e10e00003d07e08410d10d00002206f07210c10c00002203d04010b10b00003c07d08410a10a00003c06006710910900002907d08210810800002906e07310710700002906006510610600001a06006310510500002707b08210410400002705e06510310300001f05e06410210200001805e06310110100000d07b07e10010000000d01f0220ff0ff0000730fe0fe0000650fd0fd0000720fc0fc0000400fb0fb0000630fa0fa00002b0f90f900007e0f80f800006f0f70f700001a0f60f60000270f50f50000180f40f400000d0f30f30000400640670f20f200003e07f0840f10f100002b07f0820f00f000003d07e0840ef0ef00002206f0720ee0ee00002203d,
0x2115315300000206a06c15215200000200700915115100004e15015000008014f14f00006214e14e00002314d14d00001b14c14c00007c14b14b00000e14a14a00001214914900008514814800004e14714700004114614600004b14514500003f14414400006214314300002314214200002a14114100001b14014000004713f13f00000f13e13e00001213d13d00000613c13c00008713b13b00008513a13a00004e13913900006613813800008013713700003f13613600002313513500006113413400001b13313300004713213200007913113100006a13013000002512f12f00000712e12e00008c08d08e12c08e00008b08d08e12b12b00008b08c08e12a12a00008b08c08d12912900008a08d08e12812800008a08c08e12712700008a08c08d12612600008908d08e12512500008908c08e12412400008908c08d12312300004006406712212200003e07f08412112100002b07f08212012000003d07e08411f11f00002206f07211e11e00002203d04011d11d00003c07d08411c,
0x5818a18a00008118918900004b18818800003618718700002318618600001b18518500005318418400007c18318300006c18218200001218118100008818018000007717f17f00006817e17e00004e17d17d00004b17c17c00003617b17b00002d17a17a00008017917900002317817800006c17717700003017617600001217517500000917417400007a17317300002617217200000c17117100000317017000007716f16f00006816e16e00004e16d16d00004b16c16c00006216b16b00002316a16a00005316916900001216816800002616716700000316616600007916516500003f07107516416400002c03f04116316300006207007816216200003406206616116100002303403616016000001c07007115f15f00001c02302415e15e00001b02a02c15d15d00001501b01c15c15c00000f01401515b15b00001907c08015a15a00001903b03f15915900000e01901b15815800001203003415715700006a07908815615600001d07908115515500001d02502d15415400000701d,
0x1206c0701be1be0000090120141bd1bd0000881bc1bc0000871bb1bb00002d1ba1ba0000611b91b900001b1b81b800000e1b71b700006c1b61b60000771b51b50000231b41b40000531b31b30000211b21b200007c1b11b100000a1b01b000006c1af1af0000121ae1ae00005d1ad1ad0000261ac1ac0000031ab1ab0000681aa1aa0000801a91a900003f1a81a80000231a71a700001b1a61a60000690770781a51a500005a0750771a41a40000370410421a31a300004b0810851a21a20000710800881a11a10000240800811a01a000003406206619f19f00002303403619e19e00001c07007119d19d00001c02302419c19c00002a05405819b19b00001501b01c19a19a00001907c08019919900000e01901b19819800003003a04219719700001206c07019619600001203003419519500000c05d06119419400000c02602a19319300001d07908119219200001d02502d19119100000206a06c19019000008818f18f00008718e18e00006918d18d00006818c18c00004e18b18b000,
0x881f91f90000871f81f80000411f71f70000811f61f600002d1f51f50000801f41f40000621f31f30000611f21f200002a1f11f100001b1f01f00000211ef1ef00000f1ee1ee00003b1ed1ed00003a1ec1ec0000091eb1eb0000251ea1ea0000871e91e90000851e81e80000681e71e700004e1e61e60000411e51e50000811e41e400004b1e31e300002d1e21e20000621e11e10000611e01e000002a1df1df00001b1de1de0000211dd1dd00000f1dc1dc00007c1db1db00003a1da1da0000301d91d90000121d81d80000091d71d700005d1d61d60000031d51d50000791d41d400006a1d31d30000251d21d20000690770781ce0770000680850871cd1cd00005a0750771cc1cc00004b0810851cb1cb00002d0360371ca1ca00002402c02d1c91c90000620700781c81c80000230340361c71c700001c0700711c61c600001c0230241c51c50000540610691c41c400002a0540581c31c30000150610621c21c200001501b01c1c11c100000f0530541c01c000001903b03f1bf1bf000,
0x322422400007808708822322300006808508722222200004105805a22122100003704104222022000004b08108521f21f00002d03603721e21e00007108008821d21d00002408008121c21c00002402c02d21b21b00006207007821a21a00005406106921921900002a05405821821800001b02a02c21721700001506106221621600001501b01c21521500002104704b21421400001402102321321300000f05305421221200000f01401521121100004607c08521021000003b04604e20f20f00000a00e00f20e20e00003a06c07520d20d00003003a04220c20c00000901201420b20b00000603a03b20a20a00000600900a20920900005d07a08720820800002f05d06620720700000c05d06120620600000c02602a20520500000507a07c20420400000302f03020320300006a07908820220200002504f05820104f00001d07908120020000001d02502d1ff1ff00000701d0211fe1fe00000206a06c1fd1fd0000020070091fc1fc00000107907a1fb1fb0000010250261fa1fa000,
0x25600004705305b25525500002104704b25425400001402102325325300000f05305425225200000f01401525125100004607c08525025000003b04604e24f24f00001907c08024e24e00000a04604724d24d00000a00e00f24c24c00003a06c07524b24b00003003a04224a24a00001206c07024924900001203003424824800000901201424724700000603a03b24624600000600900a24524500005d07a08724424400002f05d06624324300000c05d06124224200000c02602a24124100000507a07c24024000000302f03023f23f00000300500623e23e00006a07908823d23d00001d07908123c23c00001d02502d23b23b00000200700923a23a00000107907a23923900008823823800008723723700008523623600006823523500004e23423400004123323300008123223200004b23123100002d23023000008022f22f00006222e22e00002322d22d00006122c22c00002a22b22b00002122a22a00000f22922900003b22822800003a22722700000922622600007a225225000,
0x3b04604e28003b00001907c08027f01900000e01901b27e00e00000a04604727d00a00000a00e00f27c27c00003a06c07527b27b00003003a04227a27a00001206c07027927900000901201427827800000603a03b27727700000600900a27627600005d07a08727527500000c05d06127427400000c02602a27302600000507a07c27200500000302f03027102f00006a07908827027000001d07908126f01d00000701d02126e00700000200700926d26d00000102502626c26c00007808708826b26b00006808508726a26a00005b06806926926900004e05a05b26826800004d06606826726700004204d04e26626600004105805a26526500003704104226426400004b08108526326300002d03603726226200007108008826126100002c03f04126026000002408008125f25f00002402c02d25e25e00006207007825d25d00003406206625c25c00001c07007125b25b00005406106925a25a00002a05405825925900001b02a02c25825800001506106225725700001501b01c256,
0xb201e0500572ab2ab0000b20170500562aa2aa0000b20110500552a92a90000b20110440492a82a80000b200806b06e2a72a70000b200803903c2a62a60000b20502a52a50000b20442a42a40000b20482a32a30000b20502a22a20000b20442a12a10000b20312a02a00000b204429f29f0000b229e29e0000b229d29d0000b20b30b404529c29c0000b20b30b404429b29b0000b20b30b429a29a00007808708829908700006808508729808500004204d04e29704e00004105805a29629600003704104229529500004b08108529404b00003604b04d29303600002d03603729202d00007108008829108000002c03f04129003f00002408008128f28f00002402c02d28e28e00006207007828d07000003406206628c06600001c02302428b01c00005406106928a05400002a05405828902a00001b02a02c28828800001506106228701500001501b01c28628600002104704b28504700001402102328428400000f05305428300f00000f01401528228200004607c085281046000,
0x1e0500572d42d40000170500562d32d30000110500552d22d20000110440492d12d100001103903e2d02d000000801701a2cf2cf0000522ce2ce0000502cd2cd0000592cc2cc00006b2cb2cb0000502ca2ca0000112c92c90000b303d07e0842c803d0000b303c07d0842c72c70000b305107b0862c62c60000b301f05e0642c52c50000b301805e0632c42c40000b300d07b07e2c32c30000b30110440492c22c20000b30502c12c10000b30442c02c00000b30082bf2bf0000b20590830862be2be0000b204c0730762bd2bd0000b20400640672bc2bc0000b20350560592bb2bb0000b204806f0762ba2ba0000b202206f0722b92b90000b20290600652b82b80000b203106d0742b72b70000b20310520592b62b60000b20200520572b52b50000b205107b0862b42b40000b202707b0822b32b30000b202704504c2b22b20000b201f05e0642b12b10000b201f0510572b02b00000b200d07b07e2af2af0000b200d0450482ae2ae0000b200d01f0222ad2ad0000b204406b0762ac2ac,
0x110440492ff2ff00001103903e2fe2fe00000806b06e2fd2fd00000803903c2fc03c00000801701a2fb2fb0000590830862fa2fa0000350560592f92f900005507f0862f82f800002b04904c2f72f700004806f0762f62f600003307e0832f52f500003306f0742f42f400003207d0832f32f300003106d0742f22f20000310520592f12f100002806d0732f02f000002805f0652ef2ef0000130520552ee2ee00001302802b2ed2ed00005107b0862ec2ec00001804504a2eb2eb00000d0450482ea2ea00004406b0762e92e900001e0500572e82e80000170500562e72e700001704404a2e62e60000110500552e52e50000110440492e42e400001103903e2e32e300000806b06e2e22e200000803903c2e12e100000801701a2e02e00000502df2df0000590830862de2de0000350560592dd2dd00002b04904c2dc2dc00004806f0762db2db00003306f0742da2da0000310520592d92d900002806d0732d82d800002805f0652d72d70000200520572d62d60000130520552d52d5000,
0x1804504a32a32a00001e05005732932900001704404a32832800001104404932732700001604304a32632600001602e03532532500001004304932432400000b04304832332300000b02e03332232200000405c05f32132100000402e03132032000000431f31f00005931e31e00005731d31d00005531c31c0000b404006406731b31b0000b401f05e06431a05e0000b400d07b07e31907e0000b400d01f0223183180000b403805c0673173170000b401605c0633163160000b401604304a3153150000b400b0430483143140000b400405c05f3133130000b400402e0313123120000b40433113110000b40043103100000b404330f30f0000b400430e30e00005908308630d30d00003306f07430c30c00003106d07430b30b00003105205930a30a00002806d07330930900002805f06530806500001302802b30730700005107b08630630600000d04504830530500004406b07630430400001e05005730330300001705005630230200001704404a301301000011050055300300000,
0x2b35635600002704504c35535500001f05105735435400001804504a35335300000d04504835200d00004406b07635135100001e05005735035000001704404a34f34f00001105005534e34e00001104404934d34d00001103903e34c34c00001604304a34b34b00001004304934a34a00000b04304834934900000402e03134834800000401001334734700003206e07434634600003105205934534500002006d07234434400004406b07634334300001e05005734234200001705005634134100001704404a34034000001105005533f33f00001104404933e33e00000806b06e33d33d00000801701a33c33c00001604304a33b33b00001602e03533a33a00001004304933933900000b04304833833800000405c05f33733700000402e03133633600000401001333533500006b33433400005033333300000433233200005908308633133100005507f08633007f00002b04904c32f32f00003207d08332e32e00003206e07432d32d00003105205932c32c00005107b08632b07b000,
0xb04304838238200000b02e03338138100000405c05f38038000000402e03137f37f00000401001337e37e00003505605937d37d00002006d07237c37c00002704504c37b02700001f05105737a01f00004406b07637937900001704404a37837800001105005537737700001104404937637600000801701a37537500001604304a37437400001602e03537337300001004304937237200000b04304837137100000405c05f37037000000402e03136f36f00000401001336e36e00001604304a36d36d00001602e03536c36c00001004304936b36b00000b04304836a36a00000405c05f36936900000402e03136836800005908308636736700004c07307636636600002006d07236536500002704504c36436400001f05105736336300004406b07636236200001104404936136100000402e03136036000005035f35f00001e35e35e00004335d35d00000435c35c00000435b35b00004806f07635a35a00003105205935935900002006d072358358000020052057357357000013028,
0x353ad3ad0000100430493ac3ac00000b0430483ab3ab00000b02e0333aa03300000405c05f3a905f00000402e0313a83a80000040100133a73a70000350560593a63a600003106d0743a53a50000200520573a40570000130520553a33a300001804504a3a23a200004406b0763a13a100001e0500573a001e00001705005639f39f00001704404a39e39e00001105005539d39d00001104404939c39c00001103903e39b39b00001605c06339a39a00001604304a39939900001602e03539839800001004304939739700000b02e03339639600000405c05f39539500000402e03139439400000401001339339300005908308639208600003505605939139100004806f07639006f00003105205938f38f00002005205738e38e00001305205538d38d00004406b07638c38c00001e05005738b38b00001705005638a38a00001704404a38938900001105005538838800001104404938738700001604304a38638600001602e03538538500001004304938438400001003803e383038000,
0x2380001131172782760fa24426a0593ae23c1d41db00027008008711311727627927b1220472380fa24426a0590521f91db3ae23c1d42700000870802701f920221d22339a1f900008708011711327b1220472701f620021c21f39905200023808708011711327b1222321d42702762790fa2440a80a92261070ad10c0d40ee1d11db1e91df3950e50e91fc1db00024e25f10c2562581071d43a70a82260a905900009b1d42002020d41d40000fa24e25f10210c25625810623a2263a70fa0000fa1011052260fa00008708023826126b0fa2380000910500520593c00910000900040310523bf09000008f00402e0433be3be0000b30b43bd3bd0000b20b43bc0b20000b20b43bb3bb0000b20b43ba3ba0000b20b43b93b90000350560593b805600003106d0743b706d0000310520593b63b600004406b0763b50760000170500563b40170000110500553b33b30000110440493b23b200001103903e3b103e00000806b06e3b006e00001605c0633af01600001604304a3ae3ae00001602e,
0x3990e80e411e01928620b3932390002700ee0d40e10df28f0df00023d0a71f02250a822500023d0a71f00e50f220a1de2371131170df2762173950e91fc0df0001021101da1de0002230e50f220d1d400023c23d1d423d0001de1f01f00001f02230e50f220d1f00002701e41f60fc26126b10111024b1de00021f21c20028f04b1f63991f600020009b21f21c25f2631e43861e40002700ee1de01928f11e0e12881f01191ee0ea0e82051f822211412227a04e0fc0fe23c25f2632623a82400a83890a91e92451051f000023d26126b10110505f24504e00004e0851de23d26126b1011053ae24b2541101de00004e0852750ee2702381db0762393ae25f0fc10c0d42412561de1063ac1dc2840e80d91f81de00027004e2750852380ee2630fc10c1101d40d42661e81db1de2581061dc0ea0e82051f839e1db0001053ad1dc02d0ea0fe1df1db00024426a0762380000ee2701131172762782380fa1db24404b05911e1220fc0e104e23c1ee3ad0ea25c2621f10f904e00023d26126b016,
0xa71f021026126b10110524b2451102321e411e1d40ee0e108e1f41f81142261171182882100000e50f21f420a3801f400023d0a71f027039523225f1e411e1d40ee0e108e2152102220e50f21f40d32371013801052452100001141221ec0d30001f41fc0e81f400023d0a71f02703952321e41d40e108e0ee11e26325f2151fb38c2441011051f40d31f81142261171182882150001f42170ea1fc1ee0e51171f81f400023d0a71f02702321e41d40e108e0ee11e26325f3861f42172150ea3841ee25311710523721500023d0a71f027010c23620221d2231d40e80e421f1f620b2090df11e1d122504608539539500039939728622500010c22523d0a71f023608e0d420021c21f1f60df1f820811412209c0a938c22726a1102360000e80e420b2090df3863842560df00025026a3800df00023621f2220df23600022523d0a71f027023904604b0852360e111412220021c1db09c38c0a909e2271101e93950e82092360002042083951db00022523d0a72703a11fb2042080df21c1f6,
0x19e16a3312190003be0b50b61541551353001241252de2f70b82de0003be0b61551351602de13500011d21911123c0a726325f2100f101601908028628811904e2750853ac25310525d23804e00011412204e27a0fe26206d2400a80a92450d30e30e71ee1e20cc04e0000ec0ef0f12110f100011d23c0a726325f3ae04608504e11412211701627a2782443ad0a80a925c2623a710724501600023c0a726325f28f04b2323ae11d0002101112190e50f211d0d30872190001110ee2062162190f00f12170c02190000ee0e511d20b1ee0f01191f111d0000ea0e821711d00008727b12211e00011111d11e27b1110003be0ee23c0a725f1f21f11141220d311827b27a2772781ee00f1f404e0fe26206d2400a80a92450cc2e00c00000b60c00970910ba0970003be0b60b60003be0b50b50000923be3be0003be0973be0000b50b62701532151231242e030015e2e00002cf2d215e2150000b60b52d43031242700000b90ba0921920b50b61552ab1f000008e0c80cb2261f400027023d,
0xa10a200010510910626010600026a26b1e938c0990003be0b61521560bf2b02b41a21a20000b60bf0be0bd2b62b51603130000b60bf0be0b70b82b63220003130be32232519a3250000970b532321f0f120a3200bc19f19509809909a31309030e0b71aa29b31300025f23710110524524711d11101505408708527523c0a71b83a512834716a3573580bf19d31034b28816a00026325f23c0bd1b812833933b33819a1b80000970bb0980bd11123c0a726325f34a35116a16b16819d35009933b34b1a418028835519b07e1b931631705e1bf1c51b836e1b800009731431807e1cb07e0001b91c21c43771b90000970150540870850a73a512834a16a16b16835735835518019b16709809909a3133101b91bb07e31000033533716b3a500011412211e27a2773a511e00023c0a70f004e21b0d911412211e27a2773a504e00008508701522539321427c0d90d900025f23c0d304e23708e10110524724537e04e00032332619a3230000b50b60b90ba2ab19221934e12712833133e0be331,
0x1fa1110e728f04b11311727827601d16b20b1d421005e09d09f0c910423b07e0001b80eb0cc10a24b05e0000901b816b1a40a80eb1060ad1e024610b16b0000eb24d2262473a70eb00023e1682262473a71a400010624424210a10c24b16800011d31010a1081e516b0000eb2543100000a909a11d1001042411b80000ff10224209a0000a80a90a90001fa1d209d09f10310426b1e011d10c09000020b09d09f0c80ca20b0000a720b30e25424d0c92262473a720b0001060cd26a30e0000a720b0ca0eb1060cd24424e0a80ad20b0000c90ca25f0ca0000a72262473ac0eb0000a70cb0c83ae22620b00011111211f27b2961201192840e70002741f239d1090003be0b51521090940940000eb0e70f020b0f000020021c21f38609800010624426a26b34010736b34000026a25411036a00026125825f10c36b00009736a36b36d1c136d00009c0a01d51d50000970c20c10980bb0bc3123120003be0b61561522b41090000e70e62080e90000ea0e92230ea0003be0b50b90941050000a2,
0x2782761091110471d311f1202951f703f3a60e71d30002171b816b0c91d30000541091090002171fa04f07e11811711526d27827612027028f08011112227a09a09d09f25d0c90e11d21d31031041e023c10c0800002e00a90aa09a39d22f09a00022f10624424210022f00025322f3a724c24010022f0002291f410022f22f00005e0a839d11b2e02452473a72e00003be0ad24610a24e0cb2e02e00002262271f410a22f11b00023e23f3a822622710610a24405e00011811711527627826d07e2202171fa04f11b27b27a3a605e11125d2700a80aa23e0ae0b122423f3b62522700003be0b60b527015321512430030215e2700001fa09d09f0c908e1d20fd0f90fe25d25d0000c80c925f23b1040c900011711811527812027626d2171fa04716b20b1d421005e09d09f0c910423b05e00007e22021704f11711b2951f73a611700011811327627826d2171fa12112204b16b20b1d421005e09d09f0c910423b11b00003f28e12211700011711b11803f11800007e00f02a11807e000217,
0x2b60000b62b52b50000b62b42b40000b62b02b00000b52ac2ac0000b60b52ab2ab0000b60b52aa2aa0000b60b52a92a90000b52a82a80000b52a72a70000b52a62a60000b50b62a52a50000b52a42a40000b50b62a22a20000b52a12a10000b529f29f0000b629e29e0000b529b29b0003be1561560003be1551550003be1541540003be1531530003be1521520003be1511510003be1311310003be1301300003be12f12f0003be12e12e0001d42221f83a13a10002171fa04f0c909a1161201091211120e727a03f3a609a0000152841111200001161202781160001f211111f2841f712009a0001d211a11c0d81f70c90000802202171d326d1d20d81f21110c911a11c1f71d30000c901d1b80c90001d208728f1191112881d200011a11c03f1d20002170ca0d80d728e28f11626d0002171f21121f80ca08e0f31e01df1030ca0001d326d1d300026d1110d71f226d0002171fa04f28410911228f0d61f80ca08e0f31e01df10326d0000c80ca0ca0002170900c90c90002171fa04f26d,
0x9736036000009735d35d00009735c35c00009735b35b00009731531500009731431400009731131100009730f30f0000b630d30d0000b630a30a0000b63063060000b53043040000b50b63033030000b50b63023020000b53013010000b50b63003000000b52ff2ff0000b52fe2fe0000b52fd2fd0000b503c03c0000b52fb2fb0000b62fa2fa0000b62f92f90000b62f82f80000b62f12f10000b62ee2ee0000b62ec2ec0000b52e92e90000b50b62e82e80000b50b62e72e70000b52e62e60000b50b62e52e50000b52e42e40000b52e32e30000b52e22e20000b52e12e10000b50b62df2df0000b62dd2dd0000b62d92d90000b62d62d60000b62d52d50000b50b62d42d40000b50b62d32d30000b50b62d22d20000b52d12d10000b52d02d00000b52cf2cf0000b62ce2ce0000b50b62cd2cd0000b62cc2cc0000b52cb2cb0000b50b62ca2ca0000b52c92c90000b62c62c60000b52c22c20000b50b62c12c10000b52c02c00000b52bf2bf0000b62be2be0000b62bb2bb0000b62b6,
0x3273350bb3350002b932832a0bb0bc1962b719600019a19d19c2b92b90003491281270bf0ba2a718318d18415113e33732e0bb1971873282ad19832e0001551531441793022a71440002bb1792be0bc0be19707b12734d00d19a1790000ba0bf34912718d1841283370bb3283272a719d2a70000bf0ba34934a34b19a3490000bf0ba17934b18d1831283371830002b32af19b2af0000bc19719532734c1271970002aa2bb0bc2bb0001a01991a117934417900015e1442fe14400030b30902d30b0002d40b60b60000b61530b600012413030030230415c0b830c0960000b526b10c21500020b0d420b0000cd0d22470cd00011d26b0d40d400024225a2573880b50001062470d211d0d411024b20b0002171fa27616b20b16b0000b60b52150b60000b53be0963be0000b53be0950950000b53be0930930000b60910910000973bd3bd00009737437400009737337300009737237200009737137100009737037000009736f36f00009736e36e00009736c36c000097369369000097368368,
0x2fd24524b24a0b70b82f230c13e13e0001d322008009a0871fa2750853a121720f1d20d81191f111100702d04f0b61241ea13f0b70b81730cd20b0b51301062fd30c24524725215b13e2ee2ee00009008e12317317300012011d10d24b0cd0f708e0070000d210e1e516b00010b10c24b1200001fa08022009a2750850873a11d304f2170b612f12010911100728f16b0d612420f12309008e13f0b70b81730f724924b10f10b11d20f0001e01df10624524725210e3ac36a24a2f11730003042ff30115f13f0000cd11d20b21510611023a24524724b24a10c25238838d39124120f1303040b70b82f130b1ed32213f1441730b90bb0bc2b633634912820f0000f93ac02d14813f09630c13414017934918a18d1842b813f0000b617333509630c2a713e1730000bd32232200017312734a34f1730000b80b70bb0bc2b62b600034f35119d34f00034a34d09334a00031d1282bb07f3271731730001961402bb19a19d35a2bb00031d31c31e19e31d0000ba0bf34912712832e30030215c196,
0x1801772b41800001a53ba0bc2ab2a117b17b0000ba2bd1a517f3371a50002bd2ba19b2bd0003ba3b90933ba0000bd0be0bf35918c18818b2bc20f00022708e0d10fd0001710f12221d404f1fa2170b60fd0b510625124c2520d138809d2410a710310e24a2100e03a211211f0e722727a2773b63b60001f21f11181163a20000d83a20d70e10e027b0e00001231e01df10610323a2452472520a710e2100fd0d83a20d70e10e027b0fd0001181d20d80d800011628404728e02d0dd39c3a227705e0a83a200012408e2ee1f21f10fd0fd00011211f0e727a2773a823f0a82df2ee00004f1fa2170b612f2200801d309a2750850873a120f1d21190d81f11f712411102d0072ee1710cd1e01df10610e2471710001fa04f11d13e0901231e01df10611024524725224b24a2f00b730430115215f1641582e52f703c3051e61531710bd0be0bf1a23451051700b21710001712a42a81271813282ae19a1710000b90bb0bc3361711702ae1710002ef2f02ed1622f000011d20b0b5130106110304,
0x28239d18f0001711312221fa04f1800f80d800f28239d0e00002171fa04f1df25938a01c0001fa04f36b1001041df24125825938a1710003b610110336b36b0002222440993b60002171710f13b62781000ff25f0c81011e92780003b604f1fa2170b61710f11312221d412f12001c0a70e021010d24624b24a2781f81241182af2780002af11111412227c17f2af00028f2840471133102761061070cc25e26512308e2fa3ad3ae0b802f02d2ff30113f0ad15f15c15e1611570651592b20bd0be0bf34517c17d17e2bc2af0002af0b90bb0bc3361721702b22b20002a42ac18218f2af2af0002af2b42af0000d80d727627817f0dd27800027a2273a817f0000d60d728f0d70001800e00e000009d09f01c0001201243a211111211f0e727b27a27730d0b80f823c18018000011f11210d0f82270f800018024409918000012026325f0a71062452470fd3ab0f70333a705f24b23f01c0d10a80171233021801800001802621800002632f715f15c15e1611572ef15920f17b0bb2ac2a117f,
0xe801c0000ee0e21fd1fd0001fa04f2170b612f2781fd2ee0f122020a01c0d40d820b0de28201c00028228411128200020b0e111e08720b00005e20b1110d31f20d400010210010424126001c01c0000cd17b1da1df10d10200011d20b0ff1020d41e020b00011d20b1201e01de20b0003a211211f1ec05e0001fa04f2221311710b121023d3b60a710624524705e1243a225811211f2522771ec27a0fd3a82ee23f1233882ee0000d805e1160a80261110e728e39f05e0001803a211211f1ec2580000d811602611111211f02d27605e05e00018f02602600017117b0b10b10000b12600b100026025e25810b26000010810e24717b0001711312221fa04f0e009d23e24123f0a712010d24b17b0d80b10f811618f0260b10001820052750b111128f2840471133100ae0b10000261150ae0b10b100017b1f82af11817b0000f83a217b0001241f82af2af0001711312221fa04f01c12010d23b26224624b2650a70a838a1e50e01821f81241182af0e00000d818f11128f04739e18200000f,
0xa82182170b60e804f20b2221821240d41151181d21f21f811111211f0e711a02d0a927b2773022a30f817b2592601df38a2a300009b0a73b61062452470fd3a73a824a03836a1101231d925f2622df3ae2520f713b15416315d2e315f2fd30c1510b816120f1981742a32a10b91943372a30001262ae17617417732d17400009b0a72ae3280b90bc1943483242b11862ae00032832719a3280000bb2ac2a11771262ae32819819800025815a13b2ef13b0000a72821153a21111120472760a90eb1fa1063b61150000a72101f81132760a91fa11500011511311428e1130002820a71fa2452472263a71fa0000a70a810a0ad2461fa00009b0a720509c0a82170e820a05e1f81180d328f1131b82760a20a10ad0d40000d818f1822820e739d18200004f2170e801c09b20509c2180f11020d40d820b20b0000f11021001042601df25938a1020002170e82822ee0f120a22004f01c09b0a720509c0a839320b2761020ab1000af24c20b0000f105e0de2ee0001d420d0f104f0001fd21701c,
0xf70151d00000cd0ce26b1030001d52440cd0d200026d1ff09b0a721b0e81010070a92441d62420cf00700010126d0072420d200700011310126d21b1000ff26b25f0ce1e20a60f40f30f528800700008e2370d80de2820a60001ff09b0a70a81131012570a411111208728f0da1f50a608e2370d20d20000f40f52600a600025a25705401522c3b30a400026d1ff09b0a709c0a40a50a91130a50000a410126d1ff09b0a709c0a820a20d22121b0a600705401539d0a525725a22c3b30a50001011000ff26b25f0ce08e1e20f40f52880a500026d1ff09b09c20a0a20a11060a41200a537e1da1e210f10726b0a400009c0a80a90a20a10a40ac0a50ad0a637e1d20d80f608e0a600011126d1ff09b09c20a20d2210a721b0e81121f608728f0da1f51030a20a10070a40070001011031d00f50f42601030001010b50cf0ff11d10300010110326010100026d0e226d0000ee0e20ed20d0e200001c09b0a720521721809c0e80a82a309e0a91130ca26d0d718f11226d00001c09b0a720509c,
0x1de10f36a0c908e0d828222a0de11104e36a0001ff09b0a721b0c92823ac3a703e03b0c90001d20c90160c90000ca11320d0a526d21b0e82080071ff09b0a70d20a816b1d20c90d805f0cd1201030161e217b16b00026d1ff09b0a721b0e80a520820d0070d20a80ca11328216b1201031da1e210d26a26b0a61072452473a73b200a16b00028226d1ff09b0a70d20a82570a41111120470870da0cd3b226a10f16b16b00008e2370cd0cd00020d0a526d21b0e820800720a1ff09b0a70ee0ed0d22570a805f2822763931fa1ec26b0ca1cf2260cc0ca0000a73a724603e0ca00021b1180c90d80a40871111191f505f00026d1ff09b0a721b1062452470a337e0a81da1de0ed0ac10f05f3a70152821110c911d0ed00020d0a526d21b0e820800720a1ff09b0a71200ee1062452470a337e0a81da0ac10d0ed05f3a70152821110c911d0ee0001cf2260d80ed00020d0a526d21b0e82080071201ff09b0a70d20a81031da1e210d26b1072452470ac1d01cf2260d80ee0000a73a7282279118,
0xa20a200008726b2372382370000f136a26d21b0e805e2ee0d828205e0001e00b53b20003b20f10e336a36a00026d1ff09b0a721b0e821e21f22320809c0a83b20990ca2c91111f611a11f1163962953b20000a70a411811327c0a91fa2c90001ff09b21e10012010d17b1e224a3810ca00026d1ff09b0a721b0e820809c0a82231061012452472c90ca0071180153a73b21f80d83b200011602a11c3b303b2553b23b20000a728227c3a70070001ff09b0a71f61f511611a00011a1161160001ff09b0a71111f611211f0ac27b3a70da2821f511a0ca00010110624726d1ff09b0a721b21e2c917b10f26024a3851e208e1200d82290c91111f62c900010110624726d1ff09b0a721b0e820809c0a82231e421012011025224b0c90d811a11c08e1f52961112c92c90002c91182c90001d20152c93021241252cf2e81532c900016b1241252cb2c915f2c900030030315e16b0001011062262291120c900026d1ff09b0a721b0e821e20d20a0a52080070ca11316b1062452470a337e0a81da,
0x520002160e21ff09b0a709c0a821b21e18226d1f62100520ca2c910610124717b10f26026424b3851e20fc08e2290d80fc0002161820e21ff09b0a709c0a804e21b0e821a11628802a0fa01536a26d3b61e41061202472523b30c911a0d826d0002161820e21ff09b21b0e80a704e21a09c2880fa36a02a26d1e41203b61062520150a82473b311024b11a08e2cb3021241252cf2e815311a00016b1241252cb2e515f2cb00011811328227c0a91fa3b61e40fa11024b0fa0000e21ff09b0a721e1111f611a11f1163962951820002d33021241f20002880e21ff09b0a70a80ca17b25926022b01726d0002160e21ff09b0a709c0a804e21b0e821a10136b0a40ca36a00004e2172160e821600026d1ff21b09b0e80a736a20521809c0a804e21f22318211511a1181111f204e00026d1ff09b36a20509c2180a721b0e804e09e1010a93b21131000ff25f0c81e20a60f40f30f528804e0000f126d1ff09b36a20509c21821b0e821e10220d20a05e0a226b3b210c11d11104e04e000106101,
0x1252dd2d92ff15f15c15e2da16115731315916e1891261282a43490bb0bc32c3130000bd0be0bf32c16c16e16d2bc16e00029d0bd0be0bf31332c16c3130001891261282a429d0bb29d00018933b0b90ba1f034233f2191890000b70b82d92d90002dd3010b82dd00033b0b90ba1052a43422b418918900033b3392b933b0002e52e815e2e80001d523f2423812420001181132762820d31ec04712128f1b80eb1061cf1d523f2423811cf0001181132761fa0ad26a26b24e0cc3ae1cf1cf0002160e21ff09b0a709c0a80fc0f10e320a11e0a21180d32820470520a20002160e21ff09b09c0fc0f12210e320a0a236a11e0a70a821b0e804e1f30c91161211f70a20000852370c90000e221b0ca25725a10e10f2601e538a36a00009b0a71181130a92760eb0a10ad0520000e20850a42370ca26d0002160e21ff09b09c0fc0e30f120a0a22210a70a804e21b0e821a21e0d828205226d00f39f28f11e0850a42370ca11e0001110da04b0871130a92760eb0a10ad26d0000db11600f28839f,
0x37c0000c40c50913bd0ba3120c50002160e221b0d82821ff09b0a739921e39804e0e821a0a22080f10e322120a29e1d80fb1e31e71160870da27c1d61061011de2292450ca25f26d1e636d3690c40c51aa1cd3671aa0002160e221b0e80a22080f11ff09b0a73991e321e3980d82820fb04e0e31d821a22120a29e02d29511112127c0871d61061011de2292450ca25f26d1e636d3690c40c51aa1cd3671e700012912b35c1e60000a70c10c336d12b3723793741c626d00004e2160e21ff21e21b09b0e80a721a0a22080f10e322120a29e1d626d1d60001e31e71e61101e300004e2160e221b0e80a22080e31d80f11ff09b0a713c3ac02d2951e31e60fb0fb0001d81e11011d80002160e221b0e80a22080f11ff09b0a70f93ac1e21e51e711013c0001181132822761cf39427a12112228f04b1b83990eb1062421fa0ad26a26b11d24e0cc1071203ae1d82592e81231253132d92dd00f2ff2ce15f15c15e15913c2da16116e18912612829e2a434a0ba0bb32529e0002e72e82e8000123,
0x1f72370002160e221b0e804e1ff21e09b0a721a0a22080f10e322120a29e37c1f32372de0860c91061011da24524a37f2de0002160e221b0e80a22080f12211ff09b0a721e0ca2513ac10e08e26425908608600025725110625100037c2372160e221b0e804e1ff21e09b0a721a0a22080f10e322120a29e1f32de0ca10a10f2512de0000c91061011102452470a301622a25f08e11138505427c22926226d2de0c533136d31212b37936e3741c62de0002160e221b0e804e1ff21e09b0a721a0a22080f10e322120a29e1f326608e1d81d61111f50f91e21e51de10f23723700024f24d25010a2500002160e21ff09b1d600710624d1d600030e24d25437f26726611026600004e2160e21ff21e21b09b0e80a721a0a22080f10e322120a29e0d83982821aa35c0870da27c37c30e24d25437f26726611037c00037c0c73ac0c625b37c0002290cf37c0c923210112037c00022c2291062290000cf0ce0c926110610137c24737c00011612129535c00026d0c536d12b36e35c3741a71c637c,
0x29e0c91061012450a324708512026311d25f36d1110540153ac12b3150b90ba16c33e2192ed2621e237f21900019221921900033e34d12833e0002ab3501541351283001252a12ed0b72ed0000c50bd0be32232c38208e12935d16c2ab1352e430012516c0000bd0be32c32210610124724537f38226216c2ab1541353002f71253820000c504e2160e21ff21e21b09b0e80a721a0a22080f10e322120a29e0c910112011d11101508510624725f26336d3ac12b3722450873123791c63781d20193103150bd2db3a516a1260ce3150000c50a73113151281853383150000c30c50c50000bd0be3202db00004e2160e21ff21e21b09b0e80a721a0a22080f10e322120a29e37c1f32370860872de3311191f53310002160e221b0e80a22080e30f120a1ff09b21e0ca25110f10e0861e526608600011105416b1242d90c91061012452470a33312662631de3310003ac08e12537f2e424a15f15c15e1102db2da33125f26216134b16e1591632ef3310000a733b12834a34b2b934b000116121,
0xa91130c91161122880a40d60ff1f11e40e31f100020920e0e30e422320409e36b36b00009c2442401061012471d50a037e2090a00002160e21ff21b09b0e80a70a22080f10e320a04e0a81de2442401061010a32160002160e21ff09b0a704e0a80ca25124110e1de0002160e221b0e80a22080e30f120a22104e21a1ff09b0a721e29e1f31de0850871100ca08625137c0da10f10e2290542652413b304e0002160e221b0e80a22080f11ff09b0a721e11612135c23703f3981de00004e2160e221b0e81ff21e09b0a721a0a22080f10e322120a29e1f30850c92192511de1103ac11000004e2160e21ff21e21b09b0e80a721a0a22080f10e322120a29e0c910621924c1010a325208708522937c3312de08e11937f1f524a11111005425f3022e71251100001d228f2291112290000a734a3391282660002662631de1de00019e19519f2b119f0003ba2ab3bb19e33f34d1283bb0000bb0bc3ba3ba0002821f30d81f30000c504e2160e21ff21e21b09b0e80a721a0a22080f10e322120a,
0xa70a82161f50e220e2112170e50f21fc0db2200c911638612135c23703f39803f0002820150661d211c1123981ec38600024410c23c0a70a82161f50e22112182051e90f11f11182820de11d1111ee18f36b0000de2370de00024410c23c0a70a82161f50e22112182172050c911610911111f0e728e1f739f1f10000151091090002162112182050b51df1dc10721500026b2161f50e221121820510c2151df1dc10710c0002161ff21e21b21309b0a70a00a836b1f10db1f51010a90c91121160a42880150ff35c1e43980f12371f50001f12161ff21b09b2130a036b21406f10626a26b1072601f53861df1e21201f50002161ff21309b21b0a036b1f106f10626b0a70db0a81f51821e40a410c1f50002452471d737e06f0001f10f120d2161ff21309b0a721b0a036b0db0a826a26b0c906f1f50a41f50001181132821eb2763930db0001161110db1f51f500021621412006f1e21dd10706f0002161ff21309b0a021b0e41f109e2052080e31f10001ff09b0a72162130a00a821b101,
0x2182172050e41fc09b09c06f10610a24b26521538a1201e21da0f22150002161f50e221120e0de10610123a1800e51fc06f23a0000de1f12161f50e221820e10610124510c23a0a721121720510911111d11611211f0e702d28e3a60f11d42220c61dc1d71f703323f0a809e39f1f22d412f1311801800001f50e22172052182162110de1f110911120e10610124510c11d11628e0e723a0a70c61dc02d1121f703323f0a839f1f211f3a60f12221d415415515e1802d21f20001242d42d214d14d00008e39f0a82241f70001f50e221621820e0de10610124510c11111d11611f0e702d28e3a61122472110c60d12270c60002182172201f73a63a60000de1061012472161f50e221121820e24538d25211110c11d11628e02d11f25f23a0a72170c60331f724a0d10c60001181f12821f10001202521dc38e10c00010110623a0a72472451181132762263a71f10002161f50e221121821720526a24410c23c25f0a70a803f36b3892220f11f11182820de11d1111ee18f0de00024410c23c,
0x1282b017817a3562b20002ab2b01702b000011d2fa1381572b20bd0be0bf34517d17c17e2bc11d00013d1432b20bd0be0bf34517d17c17e2bc11d0002162112182052d212f1243072ff0b70e50000a726002d2303ad0de0001551421602fa16000023a2162112152052181063b20f822211104b28f21739e1f811828217b10a26524a0de15518f2d32d215e2d30001241232fa0b81602ff18f0001112162112152052181063b20a723a10a24a2220f804b28f21739e08e03302d24b0f73ab1f81131182762821151f518012017b2652462d412e12f1241231312f30b82ff30115f15c1611572b20650bd0be0bf15934517d17c17e2bc0de00023a17b10a2652162112152052181063b20a72602170a838a1e50f11d42221151110f80de11500021621121820510911811518f11500021523a17b26021720528f04b39e08e1150f60de00009c09e18000023a17b10a2652162112152052181063b20a726020e2171fc09c0db0a838a1091da1110f80f104b0873a11f500023a17b26021620e211,
0xf000021623a1df0e20ca1ff21e21b25109b10f10e0a72642602413850a81e50f11822c91061011d70e41802081e500023a2162052182112171011041000b51df1df00021620e21121821720523a17b26021509f0d71ff21e18006f10610a3b224a1203851e221700009b09d09f1fc09f00021523a17b26021620e2112182172050a700524524710c10f25426538d1dc1d71e50f12220071110f80d728f04b0a83ae39e08e0d700010911811300722600700017b2601110f828f04b3ae08e0d739e2240d700021523a17b21620e21121820510a24a2462651150ae0050f12201e538f0050000a710911811328227600f1ee0ae39d0ae00011523a10a2462162112152052181063b20a70f80652750051181130ae00500023a17b10a24a2162112152052181063b21201110f828f0de04b2221151f518026524624b26020e21739e1f81181132822762d338d3910e51602d412f1241312b20651381432f10650001110f828f0de04b0a70b713f30115f15c15911d3ae2f613d2b20bd0be0bf345,
0x6f1062420a820817b10a39126026526424b24638517f3602c905401512035c08508722508e0763b333c0bd0be0bf32234512617c2db0b92ab15415516018f2dc2040000ea1e50e21fe09b0a72142130930b70b82f11231452a033c3230ba2ab19132f17819c34133c0000ea12612733333434a16919d33c33c0000ea0f00e221c2142131fe3233243230000b90bb0bc2a03361262a00001e50ea0f00e21fe09b0a70e920321320406f1062420a80db20821c2142101e426b11612010725a0a40df2601110e702d28e39601708e2080000f01e50ea1fe21309b0e920406f20321c17b10a2602652642463912163600930b70b82d92f11233910000c52ac29b0930930001e50f02040e920309b0c10c23683601293600001e50f00c52040e920309b31229b0bb0bc3203361262ac0000c53ba29b2ab2ac3121921902b41900001e50f02040e92030bd0be0bf32c3451262160000a711612135c2882333ad35c0000ea0f01fe09b0a70a81111f611211f0ac17f17f0000f01e50ea0ea0001e50f0,
0x7612618f3233270b915514529f2fa0b818f0000f00ea1260e21fe09b20409c0a70a821309e20906f39310a24b0db1072602640a117f01535c08708521c21422508e0761f81060bd18f17e32118f0003230b90ba2ab3271783270002d02d11472d00000ea1e52142131541601452dc1450003033001603030000ea0f00e21fe21309b20409c09e20906f1072601060a70db0a10a82101e426a26b3961161201d925125a0a42e811111211f0e728e27701708e12539310833912612832331f0bd3930003390bb0bc3363390003420bf34034333919d33900034233f2a51863420000b90ba2a512834233f18610800010610810726b1070000ea0f00e21fe21309b20409c09e20906f1060a70db0a82101e411612025a0a41110e702d28e39601708e3960000ea0f01e52603220ba0b90e21fe21309b20409c09e20906f1060a70db0a10a821c21426524b17f0a405401512035c1e408508722508e0763b317c2ab15415516018f2dc18f0000f00ea1e50e21fe09b0a721c2142130e92032040db,
0xa808706e1eb27c2692511200541f63031242dc0ce38a32712734a17817535416f3513580bb3340000f00ea1e50e21fe09b20409c21309e20906f1061072600760982670a126a10a17f37e2490a70a80db01535c08706e27c26905401725112021c2140852251f63031242dc38520c14514f2d013d1433340b90ba2ab33334119112719c32f1910000ea0f01e50e21fe21309b20409c09e20906f1072601060a70db0a10a821c21439310a26526424b1da17f0a405401512035c1f608508722508e06e0170763b327c30312418f2dc14514f2d013d1433340b90ba2ab33334119112719c32f0760003233321270bb33434a19d19f33a3340000b90ba1052ab2b41922b40003233321273320000c52e714c14f2f50b82d115f1571900ba31232329b1270bb33214f0000bd0be0bf3451450000ea1e52142131541551601452dc2fa0b82dc0000f00ea0e21fe09b0a720409c21309e20906f10739310a2640a117f21c2140db26001535c0852250a82650541060a41201f608e3b330312424b087,
0x17f05401535c1f63033341252141453580ba32316916f33d3460bc09e0003ba2a23580000f00ea0e21fe09b20409c21309e20906f1072601060760982690a70a826a2670db0a110a17f05401537e25112035c1f63033341252e721c2140852251242dc0872490ce38a1282bc32734a1781b735816f3ba3502140003513580bb3580000f00ea0c50e21fe09b20409c09e2092130a107637e0a70a80db06f10710626009826a10a26717f01535c0853341282142511200541f626930321c2251242dc1252e72bc34a1751780ac00e3543530ba19a31131412b12a1b735b1b70000bd0bf32217e17d17c2b53572d114a14b1592f52bc1612bc0000f00ea0e21fe21309b20409c09e20906f10610726007609826a2692670a137e2511200a710a17f21c2140db01535c0852250a80541f63031242dc0872490ce22306e27c1913340bd0bf17e17c3572ab1270b93213340000f00ea1910e21fe09b20409c09e0a721320906f1061072600760982670a126a10a17f21c2140db01535c08522537e249,
0xea0c51e509e2112c229b2c12bf0b90bb0bc1c01bd33631429c12619317532f2c10000ea15e15f2d42e212e35f0002472542e515c15f2e92f40b81f70000ea1e50f00c509e0981fc0e616f12008e22220220009f0a70a82122111061f124725410937e11102d28e22a23010e21025f11c1120e736d2771f739d12912b14e3750c10c236f14e0000ea0c521221136236135f1c61b33753750000ea0f00c52122112e72e515e14e1492d41372b431236236135f0771c61be3752c51b214e0000ea2122113b21dc10616f0000ea09f0a709e20e2111800a10db06f10610726009811137f08e37e23012025125a2e80980001e50dc28207011937e0000ea1e50f009f0a709e20e21221137e0b525c22e12037f23020c0dc1161f81f60f237f0000ea0f009e21109f20e18006f1072601060a70db0a10a82120a405401510912039d26208e12437f2ca20c2690f20980980000f00ea0e21fe21321c09b0a720409c09e0a82090a10db06f10610726007609837e26a26926725124910a38a1200ce,
0x2680000a70b90bb0bc3ba3361281701723493552822791191720001e50ea0f00c523e09f09c2003291fc0e622220223f0a709e21221124725400711122a1181d238b38708e37e02d23010e21025f11c1120e736d22427712912b2493752f129b0b90bb0bc34833612838b0000b70b82f12f10000c10c236f2490000ea1e50f020e2122110d038d23026511610f2103870000ea1e52111dc2410d038b0000ea09e20e21216810c3290000ea0f01e509f0a709e2122110a80981fc2002020e622232926812038b2512590d02680000ea09e2122112682510b53871062542680000ea09e21221124938738826326810d2680000ea0f009e21221125324910638c09926910d2ca12423139c28222e1182490002352342311222310000ea0f00c51e50981fc0e622220220009f0a70a809e21221108e16f12014e09917b10d26026226524b2462e71f735f2d22e512e1312e22f31520b82c112912b3293122c21b435e23022d0dc3290000f00b90ba2a90942a21781653293290002c10c10c23682c1,
0xe11116b0a82742241132860000ea20e21221128f11128605400e3a31ee1181d200e00028f28e11628f0000ea0f01e50c526809f0a709e2122110f80a816b2a22452472520d010e1d71dc2100e612011600725425f02d1120ac36d24912b0f800026025223022a1161191180872520001202e82522520000f01061072602482a224610a21011623012025125a2e82a20002602482622e812025924800011116b05416b00005400f11805400011122b30216b16b00028201511822b0000c20c136812b1070a70a83122a211602d23036f1200ac22b1122a20000f00c51070ba0b921004b10a2652f12a229a1282a20000f00ea1e50c50c20c109f0a709e20e21221109c23f23e38b1fc2023681061071680e612b1ab1ac3b63b22220ae36410d0f811112926504b38d37437122d1c13720f80000ea0f01e50c509f0a709e21221126809c23f23e1fc2002020e622232938b1061070ae3b63b211110d0f823026528f04b2f117229b0c10c236812b1ab1ac3743713640271c11a622437239e14d,
0x2681252862112300dc08e38709c1fc0e622223f28e04700e17222610a2272241f61d41f126029b0b714614213d14337612b12a3613621c81c61be36c2c51c71720000c53763743711c13760001e50c512a3621bc1b62c62c33641c32c30001181132762822fe3071461460000ea0f00c509f09e00e2680f828628e3801181130473752262760ac1162101fa10a23f23e2651722f129b2680000f01e50ea09f26828628e09e20e21138b3750ac11637e1f808e0e61fc09c0a138037f3800000f017b1072102261123750001e50f00ea0c509f26828628e09e00e0f80a721221111938808e0ac17b10721024738b1d71dc0e70a80e618012030239d2cd22322225425f07012e36d2fd12b12915f3752e538b0002602301202512412592e80ac0000ea09e21221110e2301202512593882413880000ea1e509e2110d010724710e0001161190871190001e50ea09f09e20e21221122b0540261181092740e639d1fc08e09c0a106f38010737f28e0000ea1e522b2122111ee0260dc0260000a709e,
0x9e20e2122110a11fb2060e920309b06f10710d21039110a0f22652642461da38f3910001e50f00ea0a11fb09e21109b20e0e906f1072600a70db10620320600e21211639422b05422c27412112023323010d16b0a026a26b1e41250f20bc2d912405703b3971321392e110d0000ea0c509e20e2e62e915615215f1642e42e11532b431229b2c02c20bb0bc1ae32029c1660bc0001e50f00ea1161fb09e21109b20e0e906f1070a720311111211f02d23022727739412008e1ec2510d13940000ea0f009e21209f0a726812528628e0a117b10e21008e1231120e72cd0a82240a10000f01e50ea09f26812528628e0a709e20e21123e3702101f604b0872753a10e60f21fc09c0a106f10610a37f1da0a10000ea09e2121160e738823008e1231202cd2410a83700000ea09f26812528628e09e20e21221111811328227623e1160e73883a308e23e0000ea0f01181132761f109f0a72101fa23f23e1720c10c236812b1ad37023e0001e50f00ea0c509e09f1181132762101fa23e2820a71a4,
0x11c1f80e61fc37f37f0001181191180000ea0f01e528611c0a009f0a732c1180872750851090151111f63883a10f20e61da0150001e50ea2862650a009f39132209e00e21221113f1250ac11105410939d0e608e1241fc2ca09c1090000f00ea1e528611c3910bd2642460be0bf2653450a009f0a709e00e20e2122112820261111f60de38812010c16808e12616f0a839b32c0e620c32c00011623312111c00011c1212821210001e50f00a009e06f0e637011110a2101162860ac28600010a10f24710a0000ea2122110261091183700000ea0a009f0a71252863702860000ea0f00a009f0a709e20e2111fc06f09c10a0a821011609812528637006f00037028e3700000a009e00e0ac09816b0980001e50f00ea3913220bf0be0bd09e00e20e2122111fb0e920309b06f32c0a71061070db26021610a2100a026a26b1163940a822c12023016b1252e92e61561521642e11532b41a20b21660a00001e50f00ea1fb09e21109b20e0e906f10720321226526424621638f2160001e50ea0f0,
0x3632600bf09e00e29629524512024125901705626c0a824a23d10a0560003632600bf09e00e23b2620a73ad2450000ea0f01e50c50bf09e00e20e21217b10710e23d2102452471dc1d70a71161211200e90e629629525f1e426322322237003336d3ae11111223f12903b0a81d00172491af1b53643631c91ca1ba37d3630001e50c53623660c12491ba3652490000ea1e50f00c509e00e2113910bd0be0bf0910a009f0a728617b10710e2102471dc1d71161211200e629629525f2632232223701e936d1111121f112b1292772493613623591c81c61cc37437318c18818b1c731b0bf0002863452330152860001e50ea0f028611c2103910bd2642460be0bf26534512824b0a009f0a732209e00e20e2122111182820260dc11108e1ef04b38e38d25137f1132761eb1fa1802242d41241312ff30116015c15f2f613d2b02b41783473450003220bf2fa2f615717c2b02f60000ea2122112d22d41602d40000f01e50ea11809e0a002611121228626520e2462112820dc1ef08e38e22a106,
0x9b0a90f412513f3220b730021210f1f80f208e20c38d2d92503841392fe2962283071542b43123bb37634912b12830f3070000ea1e51012122110e90e63b20e60002f11011010000f00ea1e509e2110bf36308511611821028210a1e00dc26526424b2461201ee23b2451110f70a70361f60873ab1132761eb27b02f3a70e92d41243622ff2fe2f11472f10000ea1e50f00c53630851162101e012023b11809e2112820dc10a24b0bf1ee0f70871131eb0e91802652640a71111f62462763a72d41310e622224502f1f903600e16013d2b431237612a2c336136213415c1c81c61be2c43620000ea1e50f03630851162101e012023b11809e2112820dc10a24b0bf1ee0f70871131eb0e91802652640a71111f62462763a72d413113d1572fa13d0000f00ea3632600bf09e00e20e21221105612121010a2641e012023b0a70de11112222b0540853ae2540f61ee27c3a30850001e50ea10a24636326426509e20e21221125124138d1dc1061e00e61fc1da09b0f20a70a82c917f1e00000f0,
0x1e40f40e212521121220e1070de35c2eb2d51242e43a303b2f80002f10b72eb2ea1582eb0002f10f01243a301e0ab27c0b01fb2062533970f22e42e31392e40000ea1e51012f10f00c524423d0a70a92101120a81130a40ff1e40e220e21221122b11612129630028825f0f41251d426b26a1070d525308e1e936d2e43a339d0f212b1290b70ab03b1fb35d2d52281392e31070002f10f01010ea10410026025124125910f2f820009b0a70a90a81130e72c92820661111121d21193ad1f604b2331250e221121220e0e63052d512338d0b52502062033840f23851333012fb1322f80000b73013051583050000ea13613303c3051321330000ea0f01fc2001fd0e62000002f11041002592512f82413b30541110e70db01d0e70003b33001253b30000f00ea2f11e51041002592512f810f24126011128f1f604b0e221121220e0e61fc09b0db0a90870f412513f0b73072d50dc3972332fe0dd1390db0002f10ea0f00c511128f1001f60e20e621120e1fc0db08704b1042592512f8260241,
0x2ab33e19219e2be1920002623413410002f10ea0f01013051511523001041002602512412592002e509b0a70a90a81132c911111228f1f604b0870f40e212521121220e3042fd0b70b83222822d512338d25024c0af30b15414134b0b90ba2a934f2b91283413410001012f10f00ea26230515215123d21026a26b2441070a70a91161211122600a811328829622b35c0a40f43000ff1251e40de2e92e20e20b725321121220e2e32d51502e43000000ea0f02f11012f815630523d21026a26b2441070a70a91161211122600a811328829622b35c0a40f43000ff1251e40de2eb2e90e20b821121220e2f42d512d2e43a303b3050001012f10ea0f02622f81561041002602512412592002e509b0a70a90a81132c911111228f1f604b0870f40e212521121220e3053042d512313a38d3842503050001012f125c26210410f2642620000f02f110124323d2101070a70a91122620a81130ff0a42620000ea2f10f01012f823d21026a2440a70a91161211120a811328829622b0a43000ff25f,
0x1010f00ea2f13413b210020009b0a71042410a90a82c91121111f60e220e21221126028f0f411325110f2642592d93041252e82e70de15e37e2d608e15a2cc2ec1572ec0000ea0f02f110110020009b0a71042410a90a82c91121111f60e20e621221120320c3b20f23b20001012f134110410024120009b0a70a91130a82c911208711104b28f30130415f3040001012f10f00ea34110020009b0a71042410a90a82c91121111f60e22112121230b52060f225125920e38d25038426028f0f412511308704b0b832213a13213919215215f1622fb2823bb1542660b90ba10509509433e34f3be3b918e2a62b81a30ba0001012f10c510426010024120009b0a70a90a82c911128f0f411311208704b25131226637612b30f12834934f2b62660001012f10c510426010024120009b0a70a90a82c911128f0f411204b2592512b43123bb37634912b12830f3bb0001012f110024c25010426024120009b0a70a90a82c911128f0f412511311208704b2512fd2820af30b15414134b0b90ba,
0x1291a81a90d02c703d2301bd15c01f1b31252e722b00010f1b01b11bf2c71b10000a82882102952960ff1160f012126b1e51d40a722b2110f40b80b716b30d30a23013113a03b0d539708e0b80000e20ea20e20e0000e20ea2122120000e20ea2112110001e40f01d41d40001e40e20e200025f2f10a92880f40f40000ff10f0f01e41e40000ff10f25f25f0001132f10ff0ff0001130a81011122440a411300011222b22b0001211162952950001211162962960001161122882880000a91131130000a723d2440a80a80002100a911211200021012112100021011611600023d0a72442f10a90a900023d0a70a700010f10124424400010f10126b26b00010f10126a26a00010f0f021021000010f0f023d23d0001012f10f010410026025124125920010f09b2640a70a90a82c911111228f04b0f43b22ec37e3040b70b80ba2fa2f913a13738539908e10f0001010f02f10ea2ec10020009b0a71042410a90a82c91121111f60e221126028f0f411325110f2642591251242e837e0de37e,
0x2d82d91120e23700e20002d82d92072d90002d81540b70ff1e520e2d72d80002d83411622d80001541e50ff20e0b71d42d82d80001e41541540000b70ff2121e420e2d61e40000f420e0ff2122d92d90000f40b70b700020e1e42120ff24426b26a0f42880a82961521551562d62e915a1253020f400024426a0a828826b1e51d40ff1160f422b1521562e912512316b0d52300ff0000f421029529626a26b24434125f1521572e930d1251520002100a92960f424425f11326a2f13413061252e62ea15c25f00025f2440f40a92963411160ff1e52110f01d420e1e40c50a728822b23d11326a0ea2950a82f11121210e22120b812439d3a31fb2060e92030ab27c03b0b00f239839725313913a13236d12b3723741c61c11c51b1365]

theorem tm_340b : ∀ v, v < 24 → (Tm 0x340b).testBit v = true → v < 4 ∨ (7 ≤ v ∧ (0x340b : Nat).testBit (v - 7) = true) := by decide
theorem rm_340b : ∀ v, v < 24 → (Rm 0x340b).testBit v = true → 4 ≤ v ∧ ¬ (7 ≤ v ∧ (0x340b : Nat).testBit (v - 7) = true) := by decide
def desc_340b : descOK 0x340b d_0x340b_d3 d_0x340b_d4r d_0x340b_d4k d_0x340b_d5 d_0x340b_dg = true := by decide +kernel
def cert_340b : checkRef 12 12 4095 255 1603 72 (fullMask d_0x340b_fmask d_0x340b_d3 d_0x340b_d4r d_0x340b_d4k d_0x340b_d5 d_0x340b_dg) (inputs4 d_0x340b_d3 d_0x340b_d4r d_0x340b_d4k d_0x340b_d5 d_0x340b_dg) d_0x340b_chunks = true := by
  decide +kernel


/-- The labelled Paley-17 gluing with three neighbours of the pivot inside `L` (part b). -/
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
    (∀ x ∈ M, ∃ y ∈ M, ∃ z ∈ M, y ≠ z ∧ G.Adj x y ∧ G.Adj x z) →
    False := by
  intro G hK hI h0 hblk M hM hc tri ind deg hsplit
  have H : Hyp G M := ⟨hK, hI, h0, hb_of G hblk, hM, hc, tri, ind, deg⟩
  obtain ⟨j, hj, G1, M1, H1, hrep1⟩ := orbit_step H hsplit
  obtain ⟨G2, M2, H2, hm2, s1, s2, s3, s4⟩ := sort_step H1
  have hrep : ∀ v : Fin 24, v ∈ M2 ↔ 7 ≤ v.val ∧ (repsK.getD j 0).testBit (v.val - 7) = true :=
    fun v => (hm2 v).trans (hrep1 v)
  interval_cases j
  · exact finish 0xdb tm_db rm_db H2 hrep ⟨s1, s2, s3, s4⟩ _ _ _ _ _ desc_db cert_db
  · exact finish 0x45b tm_45b rm_45b H2 hrep ⟨s1, s2, s3, s4⟩ _ _ _ _ _ desc_45b cert_45b
  · exact finish 0x405b tm_405b rm_405b H2 hrep ⟨s1, s2, s3, s4⟩ _ _ _ _ _ desc_405b cert_405b
  · exact finish 0x805b tm_805b rm_805b H2 hrep ⟨s1, s2, s3, s4⟩ _ _ _ _ _ desc_805b cert_805b
  · exact finish 0x340b tm_340b rm_340b H2 hrep ⟨s1, s2, s3, s4⟩ _ _ _ _ _ desc_340b cert_340b

end P17Glue

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := P17Glue.k3_main
