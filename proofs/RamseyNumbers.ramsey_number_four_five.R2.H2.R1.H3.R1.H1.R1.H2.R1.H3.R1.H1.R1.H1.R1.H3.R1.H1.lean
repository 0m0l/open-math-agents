import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R2_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1

-- Step RamseyNumbers.ramsey_number_four_five.R2.H2.R1.H3.R1.H1.R1.H2.R1.H3.R1.H1.R1.H1.R1.H3.R1.H1
-- Credit: @h1neolzr7f

/-! Kernel-checked linear resolution refutation reusing the Apache-2.0 resolution checker
from RamseyNumbers.ramsey_number_four_five.R2.H2.R1.H3.R1.H1.R1.H2.R1.H3.R1.H1.R1.H3.R1.H2. -/

namespace OMA.R45L

private def g16Mask : Nat := 0xcb94e332f53ae143a3b6933356490b
private def edgeBit (mask i j : Nat) : Bool :=
  mask.testBit (j * (j - 1) / 2 + i)
private def symEdge (mask i j : Nat) : Bool :=
  if i < j then edgeBit mask i j else edgeBit mask j i
private def bit (v : Nat) : Nat := Nat.shiftLeft 1 v
private def sat (a : Nat → Bool) (p n : Nat) : Prop :=
  ∃ v, (p.testBit v = true ∧ a v = true) ∨ (n.testBit v = true ∧ a v = false)
private def validCl (a : Nat → Bool) (c : Nat × Nat) : Prop :=
  (c.1 &&& c.2 = 0) ∧ sat a c.1 c.2
private def allBitsBelow (nv : Nat) (c : Nat × Nat) : Prop :=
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
private def resStep : Nat × Nat → Nat × Nat → Option (Nat × Nat)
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
private inductive BTree (α : Type) where
  | leaf (v : α)
  | node (l r : BTree α)
private def BTree.mkD {α : Type} (a : α) : Nat → BTree α
  | 0 => .leaf a
  | d + 1 => let sub := BTree.mkD a d; .node sub sub
private def BTree.get {α : Type} : BTree α → Nat → α
  | .leaf v, _ => v
  | .node l r, k =>
    match Nat.beq (Nat.land k 1) 0 with
    | true => l.get (Nat.shiftRight k 1)
    | false => r.get (Nat.shiftRight k 1)
private def BTree.set {α : Type} : BTree α → Nat → α → BTree α
  | .leaf _, _, x => .leaf x
  | .node l r, k, x =>
    match Nat.beq (Nat.land k 1) 0 with
    | true => .node (l.set (Nat.shiftRight k 1) x) r
    | false => .node l (r.set (Nat.shiftRight k 1) x)
private def BTree.All {α : Type} (P : α → Prop) : BTree α → Prop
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
private def filterMaskAux {α : Type} : Nat → List α → List α → List α
  | _, [], acc => acc.reverse
  | m, c :: cs, acc =>
    match Nat.beq (Nat.land m 1) 0 with
    | true => filterMaskAux (Nat.shiftRight m 1) cs acc
    | false => filterMaskAux (Nat.shiftRight m 1) cs (c :: acc)
private def filterMask {α : Type} (m : Nat) (cs : List α) : List α :=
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
private def loadTreeAux {α : Type} : BTree α → Nat → List α → BTree α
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
private def loadTree (depth : Nat) (cs : List (Nat × Nat)) : Option (BTree (Nat × Nat)) :=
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
private inductive BitStream where
  | mk (cur rem : Nat) (chunks : List Nat)
private def BitStream.next (bits mask perChunkM1 : Nat) : BitStream → Option (Nat × BitStream)
  | .mk cur rem chunks =>
    match rem with
    | 0 =>
      match chunks with
      | [] => none
      | w :: ws => some (Nat.land w mask, .mk (Nat.shiftRight w bits) perChunkM1 ws)
    | r + 1 =>
      some (Nat.land cur mask, .mk (Nat.shiftRight cur bits) r chunks)
private def runChain (bits mask perChunkM1 : Nat) (t : BTree (Nat × Nat)) (st : BitStream)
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
private def runSteps (bits mask perChunkM1 : Nat) (t : BTree (Nat × Nat)) (st : BitStream)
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

private def checkCNF (depth tokBits tokMask perChunkM1 steps chainFuel m : Nat)
    (cs : List (Nat × Nat)) (chunks : List Nat) : Bool :=
  match loadTree depth (filterMask m cs) with
  | none => false
  | some t => runSteps tokBits tokMask perChunkM1 t (.mk 0 0 chunks) steps chainFuel

private theorem refute_of_checkCNF {L1 L2 : List (Nat × Nat)} {a : Nat → Bool}
    (h1 : ∀ cl ∈ L1, cl.1 &&& cl.2 = 0 ∧
      ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false))
    (h2 : ∀ cl ∈ L2, cl.1 &&& cl.2 = 0 ∧
      ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false))
    (depth tokBits tokMask perChunkM1 steps chainFuel m : Nat) (chunks : List Nat)
    (hc : checkCNF depth tokBits tokMask perChunkM1 steps chainFuel m (L1 ++ L2) chunks = true) :
    False := by
  have hall : ∀ cl ∈ filterMask m (L1 ++ L2), validCl a cl := by
    intro cl hcl
    rcases List.mem_append.mp (mem_filterMask hcl) with h | h
    · exact h1 cl h
    · exact h2 cl h
  unfold checkCNF at hc
  cases hload : loadTree depth (filterMask m (L1 ++ L2)) with
  | none => rw [hload] at hc; cases hc
  | some t =>
    rw [hload] at hc
    exact runSteps_sound steps t _ chainFuel (loadTree_all hall hload) hc

private def tok_0 : List Nat := [
0x15514d0cc0288b00224c54000a1229454184a1453a861883293dc520009f9c50c41991354344c15429e29a19805116004498a8000378704769083486b49914c00278710309428a7150a186238b0d41ad0fc52000efa09bbe,
0x17cf0465c4d1f3130c73d48aaf59ebc5343300a22c00892f0400456498e305545343885835c530001c834a288ac001b381a036748ea9f904f1540027b716a00650d08042aa0038c6fa18c0d3c17820013f38a1971353fc4c,
0x197136264574328703787071c9385505c5028cc5428d00100a22c0089315c0027b500328552815042a054a8d51a0013f45419629c542818a80013c0bd17c30861a795149e8550a8152a05470c78a6001438bb178a2054454,
0x710f045bc0789a3c93d40689862cc745700f00d0ca1c31f0003406f15029999b34038f040027b7162d05a8d08041ac352798002a90fa1d150a55be8bd038939be0700ec17453231782002293c18a62ec5e45417c30861a8d,
0x3405a3c143416c36a5e8a8001438c28a6f050d05b4be8b83a06543b1480006943a87c3785c4bef040028d783148790f931ca340027b4fce2c5a8d019500940400154e303186a0eeed0bd01a0183e1be99e15114800278,
0xdef040038a4fe3293e3891781bd4235718d16c0001e034070aec5a0009e1c44528a4000c598e31e01c0380050f14c622868b20022945417ae3540a7c0b61b4698b46ac071ab87443a19434a2e8b00022a27c712355e0c54,
0x783149c545843a85a2a06917a919408ca7140022c0d06ae1d0378614711600027c71235437b578b0001c527f1949f1c48bc0dea41ab8c67140013c3888b1148004528b6f045ea814f8329e080050ca10650c6712f05aba16,
0xe01bc34a4b3a0e310f8e00b86e40c02941ef04002464342d43a85c4f28c4513c1000e290d05c0e86e5ab81818c73dc606e714000378696aee306338a000a34518a480912a2bc0380001c00c5a7143ca2c8cb198a0546800,
0x4f62a9402211a23503824a782001c58a380900e003c18b114a12c248a81a50f85b448f5e103d6844f04002464342d0788d00b61b4cbb574bc3d43f1888a8001438c21869e85127917ca18ff0e003085229000492e2943bc1,
0x8a42a9400d116a35070a8a4989286d8df8a81a037c5803c0722d35a0060042ab06782000f89e00300a507c5800086c2b0640ecc0d88b1400b1500038c44034c3237d76806a2900000e005ea41e8b4f062b86b0d51290d21f,
0x714000378706ae92e2a0b5174a413eb8a14485dc500048d14865249718a186a8f16aec4432c52000a053e0ca8b60014228618d150002464343283a05c7188b8dc86603073e29000710f04508a41509e9c5a7b8041ac35400,
0x5003445ac5c03c0680e45a41c00c008393225707c38a001160f89e01c20a526a0e0ac059dfc5c00018c3507744a5e82b00c1f0860cf0a18a4001c58a314901003c030030022d45b179149c52491aad5cff072030e310a0cf,
0x3c005838829393174003c11422905440643300e004521963e5c618e0e40059a45a7820013d0c516ea1e2900000e3c9e0a87510331e080018831540a8220e288d019e00af04003c171500a2bc008949ec650c98a4e30550a7,
0xca5f229800718a04348d548cd5c7887d0ca5f1e080050f14c612863fc31c0c21471400146b8a80f1362f3c18af12a2628d000f04550a314e87a032190e015201c5d800f040018e00e3e450c528bc000008f28b4efd9a1f1,
0x718a05e08d542cd5c3a0610fa5e98980c7820022f8ca48d181ab86f0e48763080018d151440bc8c000140a8617917c003884f0e2a12c2478317434a1d43e171123d7840f5a1138a000918698f16af14d0ea1f0e91740007d,
0x8c318067a148ba00143a8a18d1840038c8bea19c427917e1b9ac45d0000600d81d3a45740bbc1000e2a30bdb84af6a123c18bb189ec3d68c61a4392250cc73c0c01b3a2e280021d43e8902e463000f5e103d68451880027f,
0x13c0600d81d3b8e280006b0d487e2e80071917c35388714001c58a314901003c03002f520f4008b4e284e09d7f4f062ebdb84af6a124627b0f58e91d565009d958740f41f8c43f92fcfd432bf74487282d85e42ecac0045d,
0x8c88611006a8c80002b0647231900038c50c1a831877710ed11297a03406c2b0f43e0860c58a50026623000000e005ea41e8b5175c438a7b7095ed4248c4f6112bd60c6c99c632a19433c1c034414e280038a8c033dbea14,
0x170a1840550acb811006c14c8d2328000d418c3bb88768894bd3ea03406c2b3e47d2780f82187ce06454be53e2754e20258c80023046119433e3245a00262cc70f48a8a16300006fa7822a0c60302f22a9f0414080f88a9,
0x41519dea41e8c4f61eb1d56540d1c500031663a130f40170a1cabba0c80f5101f115319c0006b8cb1940001e0351680098e016029dd15c079198001e0030066154657a907a312247b0169eb1d536409e3280031663801426,
0x8d0001f3c6777f194100d41c082a338007ae1542b3d6308755f23e58ce00112a280c818526a4a1af194003880d6e346a8db41e2fc70a944f4296300007142a2303db84af6a12464719199be9e018c34c0c42a3e1195c40cf,
0x1c031a2c28417d1700024c1aa36e2e45c000e21f53e97cf1946a0e018c82a2c0201aa7562abe57c8638ce8f38aa00232856430934508d74fd1940000700cf52303ea7d31a0799a033a032300008ce1adc68d51b683e2e0cf,
0x76800c020010c8638ca2e785e028ae0203cc79052c314310c0f20006fa780f88180527c2304557cc1ae2e42516a2ea124651c08281003d3ab089f28277c86ccc742083d1540024c49a3542b064494c0c3b0f36291940045c,
0x50e3307ca4c33a1d02d87a0fc7351918810029404b0f50e00143a8a18a30926a4a0eca1c0018e8bc3e53c287514309c50007103307ca4c31c1d03f00639a6104032b000cae01457801129c50a014ea023245503c0680e45a,
0x140002024066560004f8a8138e30038cb1e51654380050e3c85b0b731c01e2f0f985e2910e3888a50c19a1e00c229a188197687550482e02c7b05b000714004033c150e32e30a87000e30500a343ccd0f01f13e006414b2b,
0x7140062d3c150e28c5243171032e2fb8a0001b8349cf38afba29bed7d70c4003343c01c83e865032fba29beb7da718373886203e54380050e280500008951305b0008070005b01a8b5199da00114028e2f21e43817430a33,
0x302169438008a83187b2883c80010a28518e3d9440a0000a35f79e480f135958b68af00e000a050e27c5409c00e3ca2c8cb8be27c0038a1e463803c5e1f2292290a650e0780d01c8b47b0050392b8a1c002873c006143800,
0x636e28000740f41f8c518830216801a343282654680050e005e0a8d18c37869a8848c355248740b81c19724b3a006470029424a1c0036a78e0580b87a0fcb694680031663c0100c010791b53c71400583a07a0fc060c51b8,
0x340722d003008004ca18b31e26613013018020ee28d8550a11a06d0f860dc500050ef6e12bda848e2800bd483cf06313d8448f59ef9d83a4265ef1987b8e280018b31e0080600851ad5ddc0d321800c85a464f8c204a853,
0x8c2000c598f0040300445518c34d2345944814d1a09e4f8a407b45e00016e2cc59000890dc854032740b38298b80002e05f303164003570e81e83f18830200c2dc4c030074dc455000850a90e002c854e49b80531300038a,
0x492271fd3f98c834c6aa7c8bc001ab87a310fd5fb9c903a850e50e00bc92e32000448f5e313d6849096308c61a6d9d2301b0a814d25a341c0265b5c61000d5c3a07a0fc8751a1887f4265fabf97ee7240eb6b3b233c1b9f6,
0x7c6875ca8618c2000518a7136780f80188bc001c5897131011c621f807001c545e03c06a2d00400262cc780c01056a2ca248c259c0c03865ee280003907c570f28951388d0c985320091a308008bc005ea41e8c21702fa1d
]
private def tok_1 : List Nat := [
0x5102f63080031663c060088b31700022461cf5c013dc8c287d46bd41e4f59421d27c6f79f13e051a000c780c01041d469935106e5e38b703006469c5c2cee252402913a1659d28d0002904d3343c08c9ef0577c0881f10a1,
0x36f89f03de3721d03d07e4686e1390991b6764fb03751a000c780820e64d4409c4f83505a29b1448802c87c0ea8d1340990ce629dc87e0306e63280051af7e308a4134781ef3dc31666000a8d00087c2e05b48717079284,
0x152a00700d78b0e280038a80ecae01c0051a0780d01c8b400c020018c229c4d99451a001c60cb1884186c206404ee81a15c4083fa308008bce30658c420c361468a843f1851230e7ae009ee4657a83c9eb284510d9df18bd,
0x7cb1a42e21d138288cf1a000ae280022461cf5e313d6849096343705091500c0c73f11a4000f43ec31869a884f62f44e27e8d00000980c309194001e06fa062150d33e0265c542884c62ccc001714001122340ac14d10248,
0x8011285b44d7140780d01c8b4ed00180400219173c6914e26cca28d000e31104693282a10fc5d31e1e232c69000264549dc3dea000c0201a83807120b8d20022f38c7142a10fc5d0f01e5f3a208ca63c033d483c61005be4,
0xb88b1130668da00235bd78c4f5a121d83a50944ca86330f8dee3e27bcf823600044688832c6b00062cc78020183d94346952c264ca38a006f06350001b62d1aba460e51a400194772430370666ae5e83eb8a000a3601457,
0x31666000c6e0011ad8522f0a615c0117c388b801707f2ce024069807701ea3680071626140c6a002f520f3c18d8f7e36899330f72133de85074a15c217ad0b61042e7b0a19ed3db8d4000ec4217ad081ec3da7b6a185ea49,
0x111bc4cc551a69183905339e8bc33455000d5e2a86571ae547b45500031863a148e0000501e4140001dcb8a0dc1983fb8d2f692e2a8f718ce56378008ae1a831877894f9dda17a3c006c063e40330a8f83e51331b614426,
0x140000ec4217ad081ec3da7b6a1dc8a2c0cca1c0018b31f1700100c140e36348f6714a444c8a00011adebc5503006d973b40cb154004708aa005ea41e7ad188ec1d284826612998508f71f1bde7c4f822a80031663c0100c,
0x39ee280018b31e008060081ecf01430198d259d4b029132ee4370660fe5e8e807d50e0023738b8d42622abdf14006de0bb4006195dc0a00011c0500017a907943899330f72133de85074a15c217ad0b61042e7b0a11ed3db,
0x50e000cc09532e0151c24917a355433571e21c9234550001742e17f44c8e029a3800062cc78027b83d9ef2863fd1a4861fd2a4059c880050ec29113d483cf723142484aa19f18bd1ecf8924b137c01d1ef1b950e00032866,
0x3860b943a2235c1700b9c13b6001ebc627ad09212a868be7d45ea87000a1c0c01b03aed0e89dc0ca254dcb573b6354102493a0174ed800714a1defb91002f520f4557b9099ef4288570b6172863fd0946ac244931882e226,
0x62cc7c5c004f71c6bde1ec7f86d90c3fa5480b391000a1c0c01b372ed032a87000e2a3830a72af71f1be27c0f78dc8728a68b8db3eb7defb5f7287000a04ed86a0c61ddf3bb42f4031f218f626f9400bd483c1e4bf07a,
0x84cd5e140c6856dba16c2e1e2001c5470722005ea41e1e2f72133de8510ae16c2e5087f9edc251a6f6a122463f6a42310720e6271133d83a0171eb03a64e3c40019812a65c02a384931545ea845203c4788005109f078c55,
0x1178500a83b63c62b86a0c61de253e77685e80d80c7c91c0c7b137ca005ea41e0f25f83d1c305c8e02e1c102e064d6b708c509212a8817a2f0fa8a0000c29113957af189eb4248d10951c00050ef7c78818036ed176065,
0x806e2e020970002800f01a039169da003008004318650cc62cb8b8b7b825c4c18f026030edbdf8b8f79c68f62127f44b8001e26b40c3c03703d82bb8d3061b4ed8006b0b80700814966b4002811ec425e0296030265dc8f1,
0x366e5da065140001c5395614f8dee3e27c0f78dc8720fa8b931bef86228000098035169da0040021943318b31e3c4518a74662600045e50241c6d18f504005ea41e1e4a185ea7f1446800299e1391b1e089800025e00402,
0x1300018985f0b698ced80031f17083b8d1e2001409071b463d410011e4a1a170bd85a9fc511a000a6784a9987b9099ef428856280000981963106c0a003c0680e45a40c8080098f20ea21bb0b404e9f0ee09513000050018,
0x8070004c0a4150268503df1e2f71ef1e03be0704b800316660008f10008ca35b2c46615c298180321f432a19768fbc0d4317ce5ea32be48daf9450000130f7c788011e516a2f0a01963106c28820e76dc501b03a575b3817,
0x3b6000538933c07c00c0fc000e2c4809171887d122200b21f03aa4b4689250e8d11c035c5f08e4faf014b89513a0613d20a13eee81a03c07a7a0500001f842c881a113e000c61750062600009f7d0a344bc0789acac5b457,
0x8ca880ca89414000053893328a1c000fc71887e2e8780f31951008f1288753f0743b6914618d73ea0600db2f08e0e101a38000df8f68dc3ea0a0149d9426058fa8007666ec0103f5fc7d4000ca19e9edbf01803a780ef89e,
0x4bc3dcfa800766f011c4570d418c3bc4a2f43f0f000b0183d0471967109f8008bd17c3d4bf38d3481f03d09948a7d47a000372e283907d2f8918db3eb7e4fb5f73ef7e28e0000a08af1291c45a00601000a8743f1743c079,
0x47011580296000a05410df1aa3850928d000658059f551ad5ce790b0dc1fcc124b2207d40007248d14c8028d000f1ddc10b47000140a821ba35924a7f11c7d43907d0e8868bd3ef8627d4001cf4468d43707f0ae5ed25898,
0x46a7d40038b714240489f50260314b0720fa918bd3f2862fbdf88900007d40080652c1c83ec532fcfac0287a434601f787f7dc715f69f5000d5ce787f49674014a8d1a638107a0a1aa35c1e82071ae3ceb9da0f81d4471c9,
0x434fac02bef300fb83fbed38c240001f511c9fa2144152d1c1760946fc7b4ed8e005298d0a8de3b6000ce0025c01ed0c3bd7d00b9f3c3f2cef961d9c187abb0002811aa2f46b26150415c3d87c1288b14b0004467c02b894,
0x2400c01b03af00490720cb14cda1b57d61e9f6a1a7dcfbc48000372cba2b8630ee2484744a5a49f8ef81717a2f84f1d34f811c682151240007a01912115c350630ef1296917a1f802c063e432c0040317e3b61c83d453,
0x4963d0ed9ad1a83803da0a71e0e46ba0f1e80014b2824fe3844735846a1eced80037e0a4b39c98770f61fc4088310907a7f1c03d0003b37806e0490665c0d60408bf496248002d210292c5f0bf1ee83dac2d30801ed98092,
0x8005438f4716244ed892030ecde01b83eacac331710a615cdb2354620f04f1e112000169081496b4c7bb2b00011c241e33ea0003e8655a476c000630eeb487a000716244490f40ccb81ac1ad102a09258e112400169081,
0xf65b17000600467049000462861f78957dc669f680238c7203f82e30059c0732b0002822d003008004ca28712889110056140000f80fc12889110056140001118550ac8d44a1f003c069690920002804801e0340722d003,
0x2fe590b380e140001961b81480590f9d20ea2390e892000240520a87162480c01b03aeccef9e00042980f45a1e800c00a874488802b090000280350630ee5e84900b0181ca29beb015168bf1f01f87803d0940323d195857,
0x7c4f8c500620ce73ddcae03942643f0284f4369273611c22480025b140280000a811c87d0e875660000503301349e85b8dc50a34d0583407a754e70161400010f87e2fc00c0099432c2640980c344cc0003b83a000c1e829,
0x6010009946ce001c6224196310830d87aeee9870027b8280490a811ccc10fa1d440fe03a0911286e4f68287ee765fabd6324f50490001242444a1f0124001100570b28d0490920000780d01c8b518450000124065ef3e0
]
private def tok_2 : List Nat := [
0x8aa001c88020085d5c88007221f4394535c05f83700a2f4e44001cf7701fc019d02fe5d4148092cee440032c372748520728a6058db3eb370fb43d3ee434fbdb70001248900c01d6586e048857440248000a314e24c7e45a,
0x5d4bf8098d4000dc9b80fa058bf003002549c88006dc065c8c688ab17c394530051a42bb0200c670cd80f6dc001c7b0f2111a4000911287c2340008aa1f4394533b61e9703eb0dc1ecbd46501602995c5f00088d1a857,
0x1287b63700071e3685b908502ef465825488da46bc6e0006e4394530f46d9f5a1a7dafbdf746d000e44010042eb1b0003910331b03e8728a65f97000a0dc5e9c880039e1b83f9d005259e350030025481016401c028bdc6c,
0x87b0fe204418849fc658c420c3610118d42409c040e029c910100690dc715010006dc0600eb2c37029236b6e000e29b70a811d1b2368198dc1f43907a71a868838cc1b2fbdddc3104ed3db700039e1b83f87b3a00a637091,
0x8b476c020014051c40c47211e2444a21c3da649fc3f77ea2400045515023a3946f20ca593fc720011a5810578e4001d9b2c1222922a88e8de4194b27f8e2000c99960111bc001b80308083f8815c0808001ce05259ce4c3b,
0x6ae34db3a20122db80301331ed9c001792f042db70000ce1d4baa1d49200c6abb84f8271b38006946e00e1b90e89245e8be506808000971202400040082100a08c03825019c5c071240004844d16d15db38926dc0780d01c,
0x8e2019710453b222cce805220679419038e4000c798e02622d711d908b1c400406116754c719d066050029648240020800300800570152100058e71c90530440017e31019dfa9ca7ef040001d802cb68018045f7018001cf,
0x8b4d580180400304448a200eacc0e499407222cb21910148080046631e22c061092b4a0c138e0709044003670fc1d10ea497f4fe608a201231c80180400263ca901302cb88e48250500b8f3b670006216d17702c02e0909c,
0x5331cc0038b4048080001803a6e2390006ce0780d01c8b476cdc35600601000bde7b85a6088918d8165109ce0ea0a4e4c6c000e3cbc10a8d8001da18f0cc424d6a81822001c546c6ce001c621f4040600cbde7b8d9c0d01c,
0x71887d011062eef71ef1b90fc1d10e9897f402004bf934104047a208e800239c7414629c499f08e6001c621f404418bb9967b8021ef1893721d23a00031e030c708b8e628c539f08e6001c620218841883a88636a0c5a895,
0x26030d1473000e31011061b05a8cb01320e5e5418591a8380e720b0411d00047300d1d0518a7716878f81f16683c84989b8eaf7814bdc2ea5dc3080b392728ce8160ce015df9760a91cc001b802cefcea8540666da3a800,
0x39c72414a02000658ca906128a05410da8ec001c5c6c8d8000c7bb4018198c73b91171d4000a314ea1d9999431e2944d81301868a3a000405185010006cf1cc018040025480b017370f79ee47414629d439f066663c4d8a5,
0x8e80022eb8c43e350700790f09ed104658d8df80c01d3740e0239ef12a279da9f1017168cb0018e60004a0a531e680009106371b0004728e60780d01c8b46e001804002f79ee47440476cb4c758d91d8099072f0e342c875,
0x30e1ac2a2218f4000d00051e71e80b3bf3aa1542b03730eeec2a06b42f1ec004790320a56d1660f0411c6a0e1b71e8001ba59a0f4248022c91e4004748ef168f81f1030074239ba8f0000018043291dc0009311663cc700c,
0x59673c0b0170fcb6a3980012023046be17c080a2bc4a16d135404730d418c3b97a2fc02c06003008004c799650e8080047314f1e0008068b47c5bec7a030074239ba8e6000f80931171ec0619d00a3ce3d01677e1542b465,
0x2c602e3d0000b220165c7c0000080a1778f6000a98453780f4249b62c81503800e0205c23d000464cb0448870528642a07035eb2440469010024d02c90006e1db82910e7250c86f8f0001c621f20cc6cbb8890048802c880,
0x872e30539f16fa3490735b4c00a41d0491831e61c35a8681e21b21a8e60023938b43d1cc539f16687c04d8938f005964be17c11e80610733ae363d87e0e8548c4011592000d047b2a60dc22c7c8f406414bde2a0f7009177,
0x71a0a42006b0f31f9884730006823d95306e114f48a56241923f019052540090092c65dc05c7f0006f0dd83d092184b200e0206263f00071887e2e8d41c01e43c27b6fc882328871286818d9108fa001db8874f70e86a0d1,
0x680ce80c9000023d8052c91f80038c20cc6c44a200ec2010e18935efe9fabf97ef1cc002c98ae2da26a808e60600d81d374b45db8470c8224f8a2014eb240047302d1f4539f13e0df44d8938fe030cec7b2a404486150,
0x3b1c8d5ad176e11c320893e288053ac90011ce2b8b689aa023e8a73e27c04d8939011ec79c81356d1c0c82922059cbb80968e001c5a1e1e51cc539f13e026c49c808f7204d5b470320a4831672ee0263980007a1263f481,
0x6666e04382943272438347000548f801602e0804d8933705924002901c59e410003e20680e33337021d0c8703920a01c9e73d624e3980043e280a901602eccc44a2010073d7007e68e0022d2c97a907a313d87acd1c0c01b,
0x1c404b3a0a0522fcfdc830007c40e1ef11221d3d8d41a292a410760ea8864100071e86c3806f778c7c88c82000e310fc5d1a83803c8788ca9edbf20a44021c4a1a0220ee81e03d2a47bc0b473000e2d0f34714f1ce4101c,
0x1c0240915c2ec5e01e06f398d1c000560f2190b416c01121c00486126df8700e149b218001a0769200098089085e01e061399218001ba07859005484342405051fb17f214000961367aa420002a47c00b82013624cb2480,
0xc61dcbd17e7c8028018040025f0a90730e405d0b9647d0081f39c27cad1c002c900601000b4703006c0ec723746d62b8470c82d8f7c4d112a024122014eb24003478ae2da26a808e629e4148303c0680e48505259e43c86,
0x7f2d100e45a39200c02001072fdcb23f50145c0d0810688000f88293927280b0803611a5c7a2007a0085b8c51f8590b3b441ea3f548344000d1c0c01b03b1c8da86390c001a381e0351687a00443c2043fae068e001b386a,
0x125fd1727b0e0350688b54ad22c0024d71e38052a0f208408cf95200322c0048971e191178874f63446920e914000508a53d9224000d71c283e440007188d06a0874f71a40038b43ccb11901911226843a190a81c10e3fa,
0x16d135404699140780e45a00601000c859160a41c9ef2c92104380a4f668480b44001220b3c8749ae3c704896fd22c001e03e27c1bec5e1f806414c8891405a458020091ecbb99d017228001679161583248745ec2800887,
0x41d2140034414e7c05289371e1583c86444d1a40038c43f174700790f1195bf38f8d8d100021e0ba1783021c394fe9fcbf77ea620c500459200101088114f6611c8659223054344030075969e037421c1e1dd404001a2457,
0x9143f24631447221d3d9972031cc0005d0c072e460007183507027b41421c1eb379140004b8937183507020a0400f5954850012140180400322a398a79067c6398006891a453c833df228003b78d31f4438a74f6df4688d2,
0x71829cf89f00521001d09b1267804642c9010ae1442691b1d241bb710e2953d9015f067809af800000c02483906000030052ad234000d41c09ed0503a3de7c44f48a0012223988c150780f89f0032f7a44bdc71e15832485,
0x41d244001df3d8f7850bdc71e66c2b0790c804cb6490000a1c4bc8f00120c1cc842c8028c89a190440414a0a3f62fe470009188843c05c39720c0038c1a83813db7e4140e41e20f2cecdddd104132278059a18e600239c8a,
0x6010009528c000234b4414e7c4f837d13624ceac609000de3a0011e6c49b68641aa935078e06880017c01e8b400c020018e629e4708c91f2441cc842c8028d09014f621cf79df052be00048892021c4489a4f69e8688c9
]
private def tok_3 : List Nat := [
0x14ee322ea201c1195bf46c688000f89f00527823a38c8ba882364656880024434471e9363e8d41c029d3da0a41e850f8c6812c0f46ac8071a4408205c5b2b64000790c8884bf0608e60006a0e02208290783d20854634800,
0x8fa29cf89f00740a42009b1267824042c8570a21346c49a3507020a5b20007091141455880c6c000d100348e14ee310fc5d4403803c4656fd1b1a20003e27c01d029080781dec2c1171a215c808512361348e000ec82ab44,
0x59315c5b44d500be00e0168c0b64460a83c07c4f837d7bc0a5ee4886891b22f0fc33021c44a7b32e9e87f8f82026856c8007183507027b41421c199983351a00590b29e66c0346c00025e428938d0159103440011cd6cb44,
0x37eb6400328470f59843d48e6000830a03c11a1ef3dc31a6700346c000e2d7c45a006004c63dc84cf7a143708570ba16af80011c17c2f80002a04721f43a171a20006fb1a069a204f61583c86413a8a93f05d1aa9a57c000,
0x13a85c45897122882080674ce5e9318fa8e6002031d802ef6c001ca7eefd4c418a008f68002d911423455097718d123638b5f03507027b6fc27454a7e43a8805f05c0ba1882b29590a3186aa5348ef6c37bda7b11cc0d01c,
0x14658be0a80e4ee2398005b2220518a4894e310fc570be1702da1d7f4fe5ed05e8fa925258d41c082a3981c0727256c8008e6851ed8d51389f2398001963106c24348898c6b86748b1f4002498e092c6a0e01c48506aa7c,
0x4fa27649000502a085d0d7910375462496ac2742e05d02c868e90720527424980092291868a490b817510c920001cc3922177017c0197e9220012585d0bc1cd249ca48c7141d0d042b2380006a0c61dcbf17a0060040580c,
0x71629247492926e364a22111a25c4888e92a35070246414850390d53a083c1d492000a093f8d792a0002e87349291868c9400017c2d97e2f40040580c32d24c0049211a25c48c931a83812320a0e61c8e803a07a082441d7,
0x92c00249b8d1b441d89c68504418621960025f83007d4d0f1c6dc960012484408a7161a8318772fc5e8024607c80280b9642f80803987238485df2be87cf2480049214629dc59f00c61dc4997e12e0044647492400239b8a,
0x5044186a1964fa004030952fcedc3007d06e114e83004121264c00092c2a249b8d19836883b1311d25c48a8220c6580097e0c01f5221cf0dd2580021c0ba91034c31432fbe4b80092c2919a0720fa5f10c97e014fbcbd431,
0x50526848c96000418620e032c019ea0f24a4f5deb36b128264ce1a401326c002824fe250688be3da0e8148403f9268000040031da4c8009302919a0720fb14d0c97e014fbcbd43193000249b8d198368838d9626eee3427a,
0x8222464d86635ad61410e135a00249b8d1ba425411963004424d8000bc1817049600124a268b68aee2a4c49611022964c920002a851ac99300024b49815124dc68cc1b441d8988e9325f83007d442600e81cf11a169c449b,
0x35b1d84408a5926b4004769370463e90793263e3b000502e346c0e00be1702db608fb1f40038e8222344bc110002905433332226a4d800016028b202007abaa3b0008ec41d272810be1702dae08fb0440038b6ac92c440a4,
0x2aa05e131d38510b215c76000b662bc4a5002344bb7085d0b615c2884c554018012946300bb441e8b640024b0ba178301c9492ff164bf57eefe5fd3fb5b2000c418a008b24002d99240780d01c8b43d0018040032624b1ce,
0x92872564a1d7eafe9fbbf9924000e70478ec006494981c4350702460e5270489f511a8842e1c94920e85f1fb924001da2e70cc05c1027640831a4e00050237484a8231e2464c00071887c6a05c3929241d0be3f72480015d,
0x7080d018005b324a2bc4a93b270460a86e07821745a85a00c00c2b3190a2132d90011764e49c0011cc7a01e93a001c621f1a817c2e0794f68751046513a270479a031e44000bba8b411cf8c9c000e2dab0a49241742f060,
0x7eeb25fac8c00080e49003003278460a415126cef9e00142980f15c3ea0e4e748c4060024e00c20ea05c6a8320d1644698d0112780049931f2700015d2aab463b049004198e715e0ba1800498a924001c60cb20c311dd047,
0x407230460a415077cf00a68b4280fa803008004e749b0bc1803980a30a80c0048c92400c00c9c01841d40b8d1963606a0e00be1702dc938b290c328662085b9371820a92300038c43e4182f85c7747250e8477f4739fc85e,
0x7eafe5fba03000e2d402d91182a0ef9e010e0793d8f41a8e316c8008bab64318f40eeb45da17a02e0780080a2945f21349185023a15a7e8582f9b82d9000e310f8d40b81e53da1d44021c479e666e11d6c8005b31345b457,
0xb61e4e421786c25a1c27b8730ea1c0003be7804381e3bb20c1cc91001168aa9e084d0b21442b91e0016c803008004ca48f1191d2460008b4555e0c268590a215ad900080c4408a5b31345b45743c1742f06039287164bfa,
0x7eafe5fb9ad000e2d403fb7f8230efb703c021c4489a17c0793d9dd1e83501e24a6b617064a4c4f4375fe0009230b215c2884c5280b8f49072081d0482b90d21c05d0bc181fcac97eefd5fe0007f4fed3f3fc7f60011085f,
0x4422f85f86d0f8d6107a180cc0f845acc708bf87b34a0002043fae04060010f87a0da1f0dca208b42440180131e04c06183404001013df35a0600d81d4062a8518a791923c018017f91345b45743c1742f06039287164bfa,
0x7df0e40038c43e8083d07c7bcd5d103dc6dc2440301331f0e00034a032f78aebdc00601000bfc3b71d50196912292c2bb8f2f122088829778d280021f0f41f0bc220026244c7bfc000d290146d03d168020018ea24501a4b,
0x42e6b8458373b2a340034a0350e236b8a032f79ee28d0e21cc3405339ed5ce824b2d01ec1480100d220b317848a40907a0e19ad28002462e8fae1ca4b4423508087a628ef1ab891052a35468001021fce31cf7da1e9f721a,
0x20188836e7740241a1a46622721c000716a340c01b4051b40f45a3b600c020016942043f87330a918db3eb7e4fb5f73ef7e2a34002210da1f10b88b32a04c06183694001a501c02d0e236b8a032f79ee28d0e21cc34053,
0x35214c2bc6230e6d2123eb00b095f695e7dc0f5f7b6c4f6351b600071887c6a0e00f41f03c27b4411961c0180360761d475003168dd8483de7c44f43800063cca8948ea000010042ab0e80020a6fc22c528948cc63cd0214,
0x8481fc3997c7dcfac02bed3407180bc250f520c2c876458efcd7894175229414250006dc1748848a9207c4830006c42b9bb05d22122a481f1094003ef4f6fc5f93f10008850b87a116df8700bf5027f5a60db8480007a017,
0xb88174882cc9161280d1f05e124072922000c387342e22dbf1f03da3ec4e1a384a00212816915245df9aa1742d43d072490eec3d837458c9845b2600014c2b97c7dcfae41bed922000d48532f8fb8da3eb7db2280036c,
0x406d29b600043e2803d1b964c00146c578bb129404380c61dcbd00b018658008067a907a2d3f164c0600d81d6d8a3400326032f787a3dc936b8a4882e02c116441d948ae3e1289400a681930000f8885dd87604e0a0e0c9b,
0x3a07a2d1db87400c00b4a9382043f9072e2e342b86d8cadb00032684af79ee42500032c662819220006d0b71c2a3a1c8001021ccbe4397d70e00038c43e32c8306d0f8914bc90884a0019346d03c0680e45a3b70e801801,
0x8ca21db601803a7bc23848378db00020a6fc250d01107740f01e9ef3e20584e4604fc6908236c0002404608d7c2f8146c4d16d15e48c256d80600cc9f4060122d38a870a340038e4421b43e21748a22e1cc9f000db23681b,
0x7d60283d87c0acfb510b134345b0e31b40ec21c030177f26bc173f77ea628d200211c564f8849848000388730a7090d5016848001f717c7d6fb4da483906001b81e07662f87ba7e34023a1280071887c6a0e00f81e13da20
]
private def tok_4 : List Nat := [
0xe2d403fb7e3175b60630ee5e80580c7c90961201803326e4187f0e6719f717c7dafadb600044285c3d3e87cef94e11c304a0a4d74880a69152417c1f120c004240363d2450178480000f01a1e909400425848fb8be483,
0x71821c6a27b64c001b644d9222da2ba1e64c0600c9f94060122d38a8707e40038c43e3608306d0f8ee922a201b42dc44a831a83806ba0b4240f4141ef3f2058fc80064d1b44087f0e60680e21936d0e9f79857dcfadf6b26,
0x52267c7f3e2000e2d40326030065fdc250c61dcf8b7d053222124681429f85f0c272afec0028271e3887007b6c10900038c1a83810536c0391681c80400322dfd8008b07c5be83d1aaee91c07a0e291db60003c0072129df,
0x7c4001c44677d4fa54680051a220451f91182a1fdc4d16d15d0f32c4660600c87a0e2865f78877dcf883fc5338afadf69f9000e30500cb20c310f8bba61c0a41e8027b8714b21677bc1b03d80e7c0915103e21b51a1f1a47,
0x6f8058d51ab6841c41e8b569320c0007c0c8c4d8800c8ce001f18710a66ecd50257f6001f183a910921268d47c6000dbad7080406442487c60023a0067a801479a8d0da1a110be20b0efd1302004a190dba8d0005f0c3864,
0x900a3611bfb02e126111ab0af080de41e08122234a4d51a0024186d0d01b1c6a2143436c43b7c02cfec320560eced1899b235e0b80980c06e58dfd8007f6160d59b207a114dbbfb000e210bc67430fec448780b0e346d8bc,
0x3c0680e45a87400c00bfb904f8c3d864772ed049a8d0011a5bf093137201f18710d014d1e16e7102247d37c7c6001f18780aae350d0876f833884b882e41b1f18001c038526c69000240ca4747f6000f89f03c0df44989b,
0x41d22c0046949adf8710d4136921058680a60f4102173601c2418003e320e2d00451a0014681b03b0ea41be30f61f0320567686a449817040c80ae9b40180043416b352000f8c5a006006413fb90600023848378f8c0028d,
0x8b4ed002093773284004696fc26d46c9b94006414c8890720c001df3c0072500003e27bc0e49b00021c44a184361a1468003520600ca8d0532224187b0f81902b38d4421d8d7816916df40d45a76801049bb93520006a8db,
0x2f8fac7c3ed6a47185f819692d48001a9118241ecca103006c0e9df780781d9c3a134a347bc5a0f61f02b003002684b900c3520024187b0f81902b3d89427c47e1e0614064148022ce02004c87300f503b3d635f2840001a,
0xf41c44989b71a6d866107074e218986c0c272a508006a48cc3d0714322593c8cb198931a9000118a0c660da4f222d9a86c0f6915a9000716a01f89a90d5094318772f4d480c01b1e92280b9a90007c04db8842e1fc39bee,
0x6582325081e0340722d43a006005fdca20f61f02bb8d2e441dfd80094526e518710d014c3816e1f2915218d79440010c9b612c0f01c8202ce6aca5058012b80d086c1f2e225180010e2250cb8f0e24218fca20007c59a1f0,
0x87f0f4e506c0f71a6508900001c429a332d2f85ee3e07bd2900021994225a513880f43e58aca1000240ca474118240001f16687c01487a0e226e510cc7101b0e50768d32865180048e9306a4a20003646d21249034650800,
0x8b400c0096e2e23e43da4348a35c480004326d9fd8477c60802b9ab7f6000f8c9b8b421c00c778e8fec002831983693c88b12c864388684829143db52000d49fd8199460722d003008004484a443221e4d8293d859e2043b,
0x11425e361a9000878f885d0bc0a4e51a90007e4550a314e6a6268b68ae878480810fe1cd0cbef7dcd480c01b03a6da1d3ed30afac4800038afb5f5c5330a73c0245a6a4000480180360759643a118d49fd8710d014c381b9,
0x13e001c59a93f28784508d12efed9a38a3c11a03887d7bc865ee3ef7dd0c5a917a0f602c7ca45338420d480003c06a2d1db0060063bb0615215dc7b1f210fec0005e0c01cda92197dcfbcfc8007182819a07a43e230f01a9,
0x13a2a50ea7e4401702e8be0f61902bb7052b214630d54ccd843886804e708de81a13e001400d41c0df90509f03c0722d03907800c02001910eea4b00b2206858f08b1321ea4821f13e001be9f16d80f44608b775175c409f,
0x2f402cfc88a11a2a4f03de7b8634ce00613e001401f137a1c439bb842e00c458993c0669ef3dc3f2001f717c7d6fb4de81905271a4407b48a9207c1bd00078045b881f0828fd8bf37a001c609f1142344baf81a83813db7e,
0x35f0fcb3c3d8767e40005d0c07357c0009007e42d86c442e342e8601aa37d252741c07e40046742ee223485d0bc181f53e97ce6a5f23e56621e9c68d51be9d0fc800302610091a90006a62b8b689afc44f86a84a18c3b9f0,
0x37a0780d45a84a0124b1f912626dda2170c816d1088c12f20cde800772df83dc693f2000f837d3e224c4d9f90d418c3ba176201ccde9bd0007e4461e012f20c0c8290f61f0320575f085d8a06894435645a7e8b005a2010e,
0x64c5c8c880c3f20004a9df11822d0fb1d0f47e4001e0770df44608d0f4e35402211aa36c6f85d0bc180fea7417e6f40009f1546f6268b68ae8782e85e0c0870e53fa7f2fddfa98a009168f8b340741c4e289f000e2df8a80,
0x14c2f85e1dd4f40e46ea0e6300010b8961369ed8e8d41a21c5253180c20288097b630001c60e21a83813d9f90bc181370710a65c4fc8003f21b10b89593677c2388c77487c059100f4608fc8003f285c2d8688ba9b846055,
0x85b0acde8005007e6463180bc1b03da178d22584da7b544350688d2494df02e09a4427e4003180ba180c52d20c8c98388532e2c60003ee30afac0500e7da684e40960907764108c64c0018c05b0d08865108c940dc04389a,
0x1c6844a9df85822e15a4185076e130172947e4001f911a2a8f00a01400010f05d0bc180c51f96301c4299713f20010c98512c028071a1630001c60a08c2418f88497747e40038b7e26f40f4253f22284698c6e109a17428,
0x4427e400018032b80de800688e310f86d0f817c2e46543a6804e1a933c02c0280e2e014d0cb898ae3505b28089a2800009f03006c0ec8f87400c009bd89a2da2b8a03f222846bfb3c027c0021e0ba17830073314864c280a,
0x630fac0c0197da7198c0000e21cc29a17442fa03e3e77ca708e19ae04ac98003ee2f8fadf69fb4fc90c4e0f84f6c60000d117c7ecfd8000bc1ed0ba217d01e9f3be538470c2404004b220d72450a65f1240f84900002e05d,
0x85c2f85ec2d5030ae14426334bc04f03d4f685469af00003d40c0197bc3d1763dc128668f509e1ea001b81dd13c668d20f51ea000501f96311345b45743c8703989c4322800038b7e2a00354250ee18cbd3e4490c99f717c,
0x84827c002f00e21a0299d048a1ece7a2c3ea2a578000434fbc4f1df03a1141bb8a862d40be9800ae01584af0000e2d3f06a84a1dc31c422f51040580c7c8658008061eabc00c0191e8bb04a1ed05c0a1713bb0f83d400370,
0xa6ca0e80201ea001c621f0da1f02f85c8ca8810ea49122fe8511a031efe400c5a8c8354612835103cc5000013e29c540a01142344b88e6883d626c9116d15d0e05c0bae34838da932eee2d2f00300641446e92e7b43e8a9,
0x3fb0b6170f5000788e902502c05d784943a01f4ed81b05d0924431800092d0aa130e6349232f00007e5248f503c0680e45a3b70e80180160c14d230d1496178301853143f47a8001eaa0c6a8bd3fc3d4001fb1a325123071,
0x1ea0024738a87092046897122c603e9cf3a01ec14b8f910c600042491035c70828492d602e06c0f6eee32b180008843d06d0be73cbd2487c8920000f511a25c48b1803c0680e45a3b600c00b0631815e1338f63f0a08542b,
0x4427483d06d02ef1d21c7d1aadb00038e5061783007320ecc40d81d5b20064e35000073da907a7dc869f7b3100087c3687c0b89151024343a3686b8a2506c60000a01ea0600cbde7b8c600d45a3b600c0200192c63046b4a
]
private def tok_5 : List Nat := [
0x3c06a2d1db0060058349c0ae04c06107306e342db6c000e21c535011a25ce909102e78a1c0253a01e83887d71acc46d06c0f6915a80003f2d41b635000006c0ead9006005dc2e83b605dc40006d817830073662db00049f,
0x6a0001c548e9289204689712223a4a8e01a8d612320a0f61c5c79d09100e9240001eb2458c36c6a00600cb8a870e2046897122e252247d1b50912287d0f673c7a8000b61a218a1a7dee240038e4431f43687c1b4915c4000,
0x442d286b87c12ee3c48af000017830073314918c28fd4900012401803a7ec46897122238faaf0929254e80d40e2918fd8003f2925a84943f63445f22148c7f83d0531aa7413e03a040271939fb000bc1418481aa3585ea00,
0x6620e57800003006c0ec3a314614071a0932574af4760929200038e4421b43e24348a35cfd8001407ec0f01a8b476c01804002bc0468971222392424b92a351230680a65b80580c32c2800005d492921240003f29252424b,
0xe219629b8d5a641c0281032cb4c0024803d1680200193304483c7d490001c5389489254710c44c617c3eb8d39e3683db8f490000fc9fb0bc18039af003006c0ea4887404c06107314615c680d0f41b43e1833f6000e29ca,
0x32cf32261640201d4c0092000248d68907be27c440a314912a2b8f51412458c1fb11a25c4888e64f1692405d0bc18039af003006c0e9f5874578c518501c2400024803006cfaad33a09200000193d2548318d8dec9c0007a,
0x1240005005209c5f800c6002c05dab1ce93025c4f8a00006e4e83570320a44b89f5023546f8db4249785f8a0000380710d441627c0003d041061950970009d5aca831b6375ab85209c5f80180400318084c7593005c10025,
0x830ee00b017006b68500008e4f144901e0340722d1b86ac7380200105225cb24983923f84fa0a6a231c37a044ee378490001409d5ac89212e2351204b8300580b825370b6814804002724b24981fc829a88dc0de835ab8de,
0x774cdc9080b1ea5e8d688d54c465050dd19c424cac751329e8500004f916c698b458aaddd50c727c9a505000810f35020007b66444c9fb0002784a99135a001418ce2129e4ca8991ea0013b8db1a4a0d3e08d4688904f04b,
0x11a8d11232f0970609b1216c00595313b5b8d688c8035806b473a7c58a36c7380008405ced2f00000bc1a8412b4b4c0000b0186592400041827c2120a0009d45005209c4e8bf0030080063001602e481692e005e4ecdd3c9,
0x82bc05000013e25c8e17f5b8138278163630608e0002203cddd17779c0bc7b91d2385752e2c602c515df91c000f24178415a657405816637061df8ba1e6a08bf8a509eca560000490b4de4bba1c03886a1105e027c4bbbc,
0x5801482717e28a000e7b5709e4ec6d8d51be5f92f3567409c09e05817848d1222d5862349fa79558265600002391824c0166ac5140011c0a4138bf11c00073dab84f1b65f9ab05802cec88e00012428073801224b006a11c,
0x4a1d9e611c000a0c46a344486b42c8544f88c45a09151048c002c04488b446a832384489185209c5f88e00039ed5c2793b1b63546f97e4bcd593813c17848d3cac31164fd5612300012e0c01602eb696000050251400912,
0x36220027b2276824563000490ec9842d302c05c113c95b4148a28dd1b6339afa7910022d3b30721ab140025e17a9c03b07067c244c78131ecb7cbb00f28a001e29458e047001804003181240166ac48c6e8db21285626475,
0x200890258542f8b8027b27000b011208d506a016280664e1482717e58a001633c9774ca91c016044edc4f3181ba36c6735f4f220045a76772435938004bc2f5380760e0cf96f89101e5d8cf0f6630000178415a657405816,
0x4bc3dc5f8f641e0a4143016a0001408d413e9f04bac5636edc059102160ccb0b500002784aa383d0ee81a2c5000471628030080063024802e08969b290a4b804033e5c51d40991c000b744033e5bf1d409b29000a0d3e08d,
0x4149f04bac5414001dbb1b02c02d952d36a2001e2b500060063024802c05dab4981c03886a47013e851ac0971b613d3e1ad66e0d0b091061012c2a2656a00016022411ad402904e2fcd40001cf6ae6e4278192ead406d8d5,
0x1a8514032c602c05c1115d13e0bc4bbba58a9ed8c0db1ba9d9af88028a0019532858c2793dac6000921d93085a60891c09e4f65146d8dd4ecd7c40145000f25c982f082b4c5a95d4900580332858c2793db58000a04700d4,
0x19d1d4caa7a1162651a123000a0c9188d18e8d11238435a1642a0a9462470000a0238d40a28030080063024802c05c112d366ef25949ad1c43502927c5c0d68400dd6c4280002c0448235a89450a4138bf145000829ac0e0,
0x774cdd9e9da35a480110f52389f1938d412400091a5e17a301382100ec0e59f1eb14a470000e74ea48c7aa7c8b6234698b44489ddd52b70961389f17a1ea001e28926ac6e24c0272464706a09f4f80f0d6b37124000848dd,
0x17a3013fb5a11c1558191c000a06380f51a827d3e09735a8d19c08d1ea0014188d468890d684b8b6b8027a644d21ac7a8008b4b01168782fc138279b102c05d6d0a00002800f01a039168920030080052415a124b4c1b3c9,
0x894a0046a240961591b2e28ea04c738001ea48de311c414148271fb6b4514710f5000b75dc04f28b1c07126740c4f0912bf414001300bd1809fdad08e0aac0ca28002381482735a4d0302382602380016ebb809e9a238260,
0x3c069702d209e5840046002c05c738e70001e02aa2d2380017035a09e3012d8f5000a047a8e21a827d3e09735acdd698348e0584883080961517026509e25c0028311a8d1121ad0acc9d1b18d1451bc7a8001eb120110e7,
0x8e8aa6402a81e6395e73d023a25c0022b5564ec500000a4139ed97e13624c008078e825c0009288a280018040024512411c2c31807381602e25d7012309ef187a97a35a7ec3594545b1c02a2d38905f1dd44a2009ec49000,
0xa0c5008d140000018041ce12c291712dc1b8918005c013c3717a1ce001602da76e1493ba231a62793e0a00002a8518a750025e2d0030080063ba871371d00389700025ddc00322ab0111b2802c05c9015d2442804d893,
0x7900a0862645fe42d320004bc97c6dac5000829dc915132991820e01a81a536ab700013c3716b4d00004c8a531cc1141495174239d4aa927a990001712dc1b9050004ea9dc6d9fb000a04500d413e9f01009e67488c46945,
0x5e0b18002b73f6a054188d446280500001021fd6d1b102cadc002754ee280690164f86c44f04f0dcc30bf9ae00401419964140001242d35e048d603b202c4816d3b7102148a29fb4d0adc0116959a455628bd1802fd0935d,
0x17a3005fa125e0c600b0222baedc178a527ac004f910074b705000077e6c47984f2fec60003c809e4ecbfba81e6bc00009914a9e85d3a974ee489e93d000a046a09f4f85140b0333626b837145000edca289e65051400041,
0x8ca63c472964fe514000920981344b8a0008005703b202e2480045a2fc138d881602eb6850000830b000b8045c025c000971242800f45a002920918920011cdb3a64002018892c058c2802904e2fc280002b7140515628bc,
0xda5140326409a171711cd05c5140022411a9908e1cf0440bd6fae479242dae90d1c033ddca79116990002e0308008059794c8001842486085142685c8ca8a8e698f11e0b84733b28a0011208b790c1d1590d792b4ce791c,
0x1ca001e422c1c03845f87c502d892f8df4c800141a801ca1b5163091164313ca5f17839400304116f211607c3091948798f7982447280015428c53a807708ac8a893136aa5544801ca38d573d08e847479bce1c60011687c,
0x56e008b4b0211af2d4190c1b637c6ab094201f0149bb5e0001dc97152c2658206d61204c861637940d95b8005f242d40b7f1b6a58002e00045a4b43020c6e28468221ca99045b0431c1b58481302258cc803611cf29e390c
]
private def tok_6 : List Nat := [
0x6ba97c868bd4febc0002837942345483633858c05ab70009207287710273c1102f5e0c615b8022d2c094b08d64e4306d8df1aac24cb2100f8050ddbbc052394002811c0351e426d4f822e2b09e64e001aea5f17ec6000277,
0xf858ddd83664e00140a831a62353e22313a2794b1ee3c2b7c1407c794bc0002e05c40083e22c56ebc04688b4f23385e25f1bed8067b7f3fe29490b00576af08cab700088dd9921548250473005e037c6ab604fe43578000,
0x6cf283e2df77aa5852ab7000adc9e0814eebc06d8df1aaafd61a1018c9fdbfb2722c4a052b0077aa080587c19058d388360c4eed1310c11cee0940007908ad560c81384a1c31eb144081e5928000ee56e8a5218c01de80b,
0x1c0389b013d00073c1102f250c615b8db1be3550826427a318702bf6c04f0940006fe4f4528bc600a08ff8ba242ea55d91927a001e43b94c8380708bf21c2053fb863fe28814bbc4c8001408d31c027d36bc80401cc349c2,
0x27e2353213d502adc3e2e20600ba4448b6ba9ac7d8e50008b1130941172551408e56e00141a80895121322791168b03e2e204a0b90ac8b4c8000670bc1f684cfea1405322d32000446c28ce08e1288a55522c5584fc9f800,
0x232b115d8eb180afdb00c84c800115a2c1f61f03685c5491951488d31e6804e00533c3ec00281506235520fb1284a086b606ba3789f80031a670031280008ad1608e0b88a47d8001ca018944450d41dc31ae02f40088b00b,
0xd81ae8df4c80015209492a239dc2a522a4fc0013f1c8990868cf54c23445a791c800152128128a98003606ba379320004c823445a7919c2f15e2bb232504721cf54e08817894600018099961c8001522a6128a08940dd,
0xc4628e580822e5615503911c270f28e3000c1c00c5a2ba05e0d1aa839074718001241402893909438c018040025c4490008b46c40b017240574910e328a394269375c00087d8e427aa049f88d1169907090e5052004a0e3,
0xb2188c500801263e3a98211c78c3488d1f7254700d44da4fc001fb5063ec000e48b45740bc1a3550720e8e500000c009711c80007184a0970620c936836b000baac83a00c00c775a4920ca95a0260e0dd0f48e40881b2e2,
0x31c3ec000e34905681c1ba1e91c8110365483ed02ac51802fdad2761b63ec002811c03513b27c4da318d687340ace010205000a0c7dac50b2301713626b44287d80011a2a4f1aa4000b39dc0a74905681c1ba1e91c8111bb,
0x14a2653d0da16ee51d53a77244f9028005c0280020fb0002480c01b03a4961d13f1f61302785136a2480005209c140bf2d200205e0c3b227e0007284a0970620c936836b000bc1d0060056913f2483ec53a8755663c4d80c,
0x2c480aebb759aa9c528994f43685bb94754e9dc913e1f600115a2c558f204f07839e08817aa61b441c6ca0904e7ad7f82020c051e4adc102a9c002814f8418620d81c034ddd2bd1024f9352a6000391dcc5a362058903b7,
0x14eee19ca2322a2944c8938e8aa6292285503c86613e7283ec004911f63ec000e47728162d4911f2330d8add14e24c4d98e240455142a91e4e51d513e40a0000c01b03b0e872aa70003ec9e04d40a008021162eb1689c1b1,
0x20c3106c1964c601831ae239e0c15d8001c8ee62d1b15ba0580bae02ba5143b9cf0440bd02906502368838d9412a081b0a5776a583e35f56e0017c8a5132c013d10840a00102802009168501b109a0580b9202eaedc9c0fb,
0x34022c872795780014090627aa0c468a9250aec0022b458ab1e407c0daaec9e04d0ee204e782205e70cdd83654c36883bcc4d6bfc6d8d520c05108a7f052289de2a6000a055310613cbe5530008caaed408da1b29b15d800,
0x79cefc9611d23cacc7d8008e801d53000776f2883a050012455b80200845a2d1b102c05c9015d244515532bb0ee73c1102f40a4180a2811b441d410a9128680a280057636883a64578a093d1061164a15d800152250528f1,
0x3929a43a8e30003ec2504b8310660dac012e0580b8030080040c01b24b075690e314ea1e3baa613625c0024893838cad01320e0e1409ba20c31031c720440d98037612838c002a71f6514550a314e8ac4989b900a98890f2,
0x1883608f17e1c60108f00027812c7d816240ab08e8011e4575ca2522444f95e91e0009218426823a001dfbb21e43ec0017e4c6b48b08030021ba3049c610ee80b01305e38d7117805c020b38e30001582c9b83a00801489f,
0x7244f89f80012e1482705027e5f80d8045c025c004181f69a40011e1b441c6c92c8b4b00bf1751f64f0010162406557f15d5583c8911454d2e4d168c44a4af49f11e0011cdc8a690000881b20928a00000c9c25800140906,
0x25035c46a791680004c88b46845c002ac55645c4709c5109f05a0b40006495511722e0000c01b36a4740011e23a12d6000425841d40906188360718e30004fddbbc60024b08491d5024188e80014a2653d0da16ee51d53a7,
0x24025c000924d20580b92012e130278512764745a0a71c6aac4989b768a9954922002aa16022644a4f8490002484549d3b81c6002488e30a44e8bf0030080049624820e48d40906188361ad0b422e638c889411c9ea37a78,
0x148270502fc4580028211267c47a7e1a244a0c1b11681408900002c05d7d15d0400964d1fc05e0a4f7112000edc500160a46c45a000124230540e3168a948992126eecc490002244809b3b2168001dc80422d169559d8,
0x3de73c890251e4d883e0642d84480002228ad89dd87c248000f782038c7a83409c4a89fc6a912000a00700e117e438890b4000b00500b409a2244391e506a006d4915049f4830d32ee1dc40a3d4d41a4500001c03854111e,
0xee1e19092c000490e792c3de22443a7d3d434d038342aebfc13924000080129c66c41a032263258001408da20e36541089224134960145f20bce78770f0c84890005f46801288f4129fc6a8bd6bed303e0276784b000124,
0x6705189a2b322400140a82112f18848db1689842c8644802d0000c017a9fc4709c33c7987f02004a8345a000772f20010048b44599c8a7140128d881602e5745a491224418620d81c0a0c6d1072484b19a82f28abfc50000,
0x224d69a592e180a045a0001b8375d22815064486a0874f8448000b425cd689208910e9f46a0fe50668c848b40004907a0567c6d88f78222480006c0e25004b8001b84800882cb62248001418e01a8389e926e25c151d8240,
0x2682d0448874fa3507f2833464249f000040094b220d1fc4d0003383de1fc17b371680005001803607492c3a224a9c252c016800c53b1d1400002904e22cb48008175910608900054e12e0c419836b000bc1d006b498e8b4,
0x5f801804002584b42fb2a444c53817240b489f13f1b43754035a172384970c07569452f2b528244c0028150627c6a0204f82d04393f0004f940a82112f185a0ce1b6424100252688217f16418009c7f1fc27c0009735a,
0x10e0080ca2514e7c01833b100cea350292ce894000f228c7f06d2804f6351128005069f06a1fc000a046d2801c2f49bf14405eebde494828c0013ea821a6351a2a835003c883aca2a668c068282a03c8000018c0b200d141,
0x49f46a0d3194a00839065fc4b0a29ea37008013a0740e0014193f3f83804fad136a21dc202004ef18f795a28a3e93c000502a0844bb778c0100090919c36cb62fe0f09019988028a9846026a0005062d2d176e5d4d5089,
0x5002244391e4f6f49bf0d4288ebdd714823e4c9dd11e000a054193f25c3806b9b57088481426a0009a89727840e0108a27f11221d3e8d450041c621a31fc8195f92240e001e30ce268424f7afe28a9fc0045a76e5d444887,
0x36a81cb38085fc68c1380a2b44c80003907c7ad038008b4b44babb878e7c0178021a43fd08b5b5ec0e901b3a290001dbbc600847c608b94a280c3ba422640009a1ef6700883f8806c8b4c1a8fa41247c002074d43746d3c6
]
private def tok_7 : List Nat := [
0x1a69f4a4000264a00661071b29e44b11f1129f4a4003008ee17f1a3034028da95a04e4c80045a290f1c6a948000edde311f00847c002832643804f9fc75ae10100872547bd0880026422443a7d1a252001804002ee0b401a,
0x10bf8d18270145688980078c3746e3ad7084689516c6661e08d0008b4b45db9753e00bc448870040899d880484cea3507704059cdd1eb050520002112644b8a40044fe22443a7d1a834dd13a31004c80045a76ef1c44887,
0x8aec159a0926632dbf1320009888f2835022fc53bad70838d591f02544a8000c01783d97f03708a8248f0008d4900b38780500a59f91a0004748993c0a48940b91e14e38d5913229000c020017705a00d1b523421d03967,
0x1b4359400ba1c2d14fbb7e050bf80610c1ecb4ddc24f4bc29c630777923c8002831743846b9f77080a08f00023d1a88d16711221c148f267429c790000fe2009512e264479308c61b696c8f00050627c700337a4e10a2149,
0x126f1ddc4801fe024cf1670260a4173bd674200898005c0b2c2900136316879000140130278512763c825c185800580b803008475691615f629c9f93e1ba519ad12e1400008981c03a058a09162fc5d4d50020323c88f0dd,
0x132a093e8a7126f1ddc4801fe024b21670400b99d3cc1004a8002e00961487245a76eb74448871329e94127d14e325e38ff2c80819d1e84060d1ad91e0010607904c09e5062d1162eab45db9aa11221c4ca7a4fa329410a7,
0x192ed24001a264149ad133506a006c91e00030480a606221c89980023e4cc49a39406201310c1180a0c8f800504a044a0c047280c40262266001dc0a7504a044489478c47d1c8db180201309320011688b3b72ba5d444887,
0x23e5d5410a71272023d8631029085a0002264789711f76ef18019346707bc1112a09e201b13cc0a4251da01a168ee0538b4000b80258521c84a80008910e2653d27d19447c0011e09813c9500323e224438994f4a093e893,
0x25251cf79e87940d8610004749083c134000a094089423c8e989a0321804483bc96ba59d4002f17e7bcff0292640003c07c39e08817b5f52c478003c71aaa586f8db05e84161c9b25244c000b40040108b2da76e13444899,
0x28818c40a42288000990a712626de3ab133e4d1019441aa37c6dac3420500730e82529596138016a4c800283286080b210127c2e460a51288000f79e80440bc1b3647941f0a180004a0810693e000afde88c2286b0d083b0,
0x1b29852f864180000a31ef1d00bd01bc91d00001013e2c840402a802e441ca30003decfc179456fe3387400078e3546f8db5868408989356239874129584e019d0b54065012b0e6000a088989456244c0028114e24c4d99f,
0x7c4a1822102b88730006c04f0610d227cce8a1881184000792e02544f026c5a2bab74910c011221d4127d14e24de38d01fe678b210c022081419676742d4172034acf303b0c00004c8a20e614ea088f09433e3a06f8c0,
0x1aa37c6d90c4200b87309313667c0a8e80404f8b28ff1cc0019d1f13d0e001783621ceed3207c102d907400050444dd60941d6ac473000506a0453893136f1e402b102a438610c11729603e06d47639812ae209a205288c2,
0x84a8610001800080245a2ba6c4910c211221c4ca824fa29c49bc77712007f99e2180454196621c2d4172587981f06000018439853a82128ac4cf99802822d7c82f3de09495bac7a63386d93026a8215a131184001e3bb8,
0x83845a0e9aa1800005a0500a24e4250c025c47c6145a2ba6c4910e6506a006610720c9e44d88b5f26681780239eb80960b40003507009f27a4f9ae93c5f47bc6311005eaf97c8a712626cf43cf24c4b497abd75c32c73000,
0x1680700b4188c0458d884c09e144d517e2ea0087308910e2648fa7d4f4a08648a7126f1ddc1341a03fc40b114e61c05a000624468498941022008bb1b5049e91c1061942394027e47e2f83825d1cc0000b81903d0620d460,
0x1b4df1bf82f1d0001e38ea1be3546e8da420df14002f174385bfa554c824c9e2b15864a4a033a1d400141a811743846b8931369612aab10da8eca02b85723a87500076ef18018dd770a04538e8001062301b176e14473000,
0x362130278513545f9891751260094091a1ba80dd00e80003a02904e0a0458893c6008452300c22443746e0b82144809d93f50624c4d8d7900ac51cab81004617116705c3a0000e62403a028939094308ae9221d429d408dd,
0x27a961090200f80b8f7afa05e444882f95c829c40b3a1d6001dbbc61851806e8dc1704289d9205063506b89f570848101273dece1608221004f1710ea0003a00d01c8b430827851768f18498dd5023a0000e802d06230116,
0xa2f186e8dc50635c4fa12072398000e602d06230116362130278513545f9891751260088d2036368e08308e5009f86b8e60003a828051272128730c22ba488758dd1b4a005d0e127a95c9e0c657e398002831743846b89f,
0x1844596015d5b4134740da1aca013f27b1743852ba551be848170ea11d20088bbd0ec1d43123a1d0001dc33b1fe1d92133a0ef1e4148ea000a0d408ba1c235c49a554b12003a878222ef4e78301d00007412e1cc0722d0c2,
0x768404b219e622080061237929813982f1823dc381ce6b45a42a8f20005756d1750043a86e8da1aca013f0e11d63047b8f6424680bf82e11c2019d8f2000981628771d600141a7c50229c49bc79004d0690f740698075000,
0x5022e8708d714e9552c0750da8f0740001d01302793b1e41489d1160091809010a1ba3687ab5a5003206f8b95742e4002834f8a045d0e1126aea400d26b44cc850001e400c020018c0ee053a811ba3686b2804fc9ec47480,
0x9e144d517e2ea008750dd1b4359400eb1743847b8f63ee0a014b011720005c8500a21286115d1d03686b2804fc9ec5d0e14ae9546fa1205c3c847480222ef43e0620ec8e85c800770cec7f90c0f81d98ca3b0d03c800283,
0x7983200034b6b43045c8001802d07308910e2645c9fc1b4a013d8d41680005c81a039168890030080046116109813c2884b7686d4b48935023746d0d669ca00758c81823dc7b2120500a5808b90002e40b4188c0458d884c,
0x506a045389313638e403b409e4e07284a0970620c936836b000bc1d0064505c8c81743846b911570ae86927c10eac4f31292300956c2e20c4320000c81127989202508e305008c80009e8648fa4f8688438123ccb2412862,
0x1720009711f248338000510943946080019239425c1883306c0bc1d1823746d0b95002e40004c09e474648000970620cc1b83a3245c8ce1829e94109b182000448943cc49012847182804608005003306ca7924826464800,
0x2d80300415a2ce09c14b6337eb4c401ef46a2245c8005b400c022fb2c22d0000a01680600d81d24b0e8890c119239425c1883306c0bc1d5a42e4970ce6b43746e2833f83506b8874dc9d038062480ce1f18f4140000640b9,
0x9e58519b0d0961e03b96c2123d9300dc000b68018c2770130278c845e4844488755cac11711b0debf4e582e19c000f032d060224f10c8000448ae803008309dc04c2c28cc258780ee2e45c8002ba00c020011845a4279b5,
0x18020ad16704e0a41c9bf37c27c382802e04185a0000342d026852190ee119921006ab9db88946aac0a10b4000b685a0ce00630a3009409832090aae56046d7e83004a7c45a0001723705c80022457401804002309dc04c,
0x46aac0a10c8000ed0d6037050568b380c8d44080697d1001c11abc411e2e4000b403006c64c3a22439425c1883306c0bc1d5a48cd968641128d45a0001802d08915d17200c02001184ee02604f2c26d519b0d0961e03b96c,
0x1900015689355e6708c8c8000780f103017200119b2e242ab864089128ab45b0001680700e81618106230116770f1cd884c09e8ccd517e2eb1143b9210f0009570b919022450b128d00be241b316c0a2269674fc4085a000
]
private def tok_8 : List Nat := [
0x61a8cd1a8ed0c8e612d8af124001df090829059020921102285008c15038c5a0500a24e4252a718030a2d3b878ece4d8816240574910b609a4dd702ae0043204489455a240002b02363a4640873323fd3ea7b1b43145bab6,
0x17c3b5083b32d40a41c9105f8338002606b63b4cd9682d404c059722b4b4c3383446c57242010342338000580aa8786400015c2cd302951b02d8003ff827111920b400063076a60140818578c452a280000de158a1450000,
0x166a146f80060466c030de000b69ad0ee1b8000560ae7203380015d12400c020ee002f18448a5328248003b37803b4500002ba00c020ee002248ed8a01142d9ad2060a41f8578c819c061d9b4b1da248000ce188a8d4a89f,
0x10e419492951a6398002da1b83b85b0b600037c6e0520fc1f4718c80b01545523243e2687280b322688030e3000c39dd00205e7381496739202004861300394000de44800876afb72024c4d8ec31c02c061731c6000560ae,
0x2ea5dc030ec01ec3d429990ce2b44aa585142f07580077038c7180076ef18770ea00021c740e8000becf801505ebf0e60291d20004c9a15ea0400a8122c865cb916706824c3382e67c3a0000e6162a5d4a9081cc001e3260,
0xfa0080247b43e5d4550615f8730148eb00038c7780378e4583f07d1e42b476b812ea5dc758990c203c640580aa2a90e23613a19ccc8131eab85b081517ab71090291c6000138283d2724180f5000a5d4aa8516e3c800302,
0x5fa008182fb3e2264129a28c054805c781d8b6d2883d13e3e8578b11a696d480641268d87300052aa70658fa000018098e62e6398000df1b838c528a63e00bc758ef006f1dc087d15a2c96da954c041871800770bec2907e,
0x1ead845e0bd53a955388b71240014ba9518a2dd27a510c2418bb9895b60080682f2c87c41e8e6000ee05b0720fa19629a31460b682b06a002028b58b60002d82907e1903987699b00c04cb41730c202c748e816c0007319b,
0x17a7a5b08272140005b01a172f79ee19b3180187300002e0640f1d21c6000ae8ee002818c60af1da3c85b0001400600c89203438c4508910e2d87780378e4596d0c80fc1f4730ad1dae04ba977132184079971268d832067,
0x2142a91012801603c8a0061d8665dfb93514274830bc194875bea0b0c20c01017f3d244013b652140018205a2265b0b90610c80507aadc6c20a45ea12228000098113326404e9130008790bc450b511cf8a140523ed09025,
0x1de00c7945a2baf04568ed78e2e5c0899214f5c640551548809400b01e3d4763d46d4f587a800226450308671eab85b081417ab71090291ea000bf97d0281bcb20f55c254c2d02076a7381a030792e0c8835c6ca3748a000,
0x5faf708d3de8c0f7c8b11e000574020ee2304640c46092c469c1afd2284205737d1b900026c0243c46c0002204a7c48d0005dedc8769190002cc57a062300014ba95210450001e03c4088850001be38c6e04d0be181ef8e6,
0x1d2000740ef006f1c8b2da2baf7c6405f0c006c5cbde43cf7222c473e07c414966022034cc99700c24cb62200c83a0003b823606c5c91e00c04c740dc15c2cc8a0e80001342fbdf190f78b61737b8184058e91d03a00019b,
0x6dc8aa8ed2400008caef15e2c4769fa23e0007401a8b400c020ee0024607491452ea548d99b18a061ee34e7bcf7c6104f1d0000570ed1b866c300e91d20014ba953f43148d800026450570dc09a17c642212e42682d217,
0x480740f503516a129db006010770012303a47911b114061214961d0000570e916c228748001ea3bc01bc75b41f47a80077076c3e81b172370570b32423d4000f511421c740e80004507911e1144840001903c2e48f8ef,
0xca264a917702a02cd08e80004514ba951e466d7e8da16e3161180208a7e17d9523e82c870bd483c0c1cbc6290c265288fa1d0000750921d0294530891be38c6e04d0be181108aa43e1f474c5a770f1c778920000063b8e9,
0x8c419cd7921000ba0ec0061d866dc828400432049ae044019c908002320647a88a1d04848f0ad15c019c095202abf014a1217ca8c8db1c1326854e0f91d00002f2f82360017436a1d83d4000e815a3b4fc3813365d5860ec,
0x336bf4010ed08ae5d2d8990ca6891000c0ce6f57087e242000908ed3365d5860060ca630a917710e054059a129e2644d0270667ac9080072e96c328614c034c90c2310ea49481062ee624010095f65497e0937a907814a20,
0x2abf014a122363410f31c2fe82e228870ca1921bc4744086e1b0fc86865c7e000248548030ec23c2e4f91240003c0012ef3360557e02942446c6831c10ea4d49108248001741d200c478910001400649088a154ba0ec006,
0x1563b0bab0c76462c32899126880ea8640ce164138336c082c3f0b56c29d45e0da53a3f0003b822c3a0598af162485ef9221143f00c8b95de008769523e43b0740005d0748033de336f7091000244490568ed5de66c03152,
0x4403f0000a00323f0450fa15a2b876b812eac303286110e5dc0799761624d100640ce879b00540fc6bcd90281f40014ba9518a2dcfc0b21e0385cba5b70421c328294c059c7d01101a2644d1a31f40006f9d81e4da8568ed,
0x1643c070c96704e84148872ce6640692200037c719d23b03c9b50ad1da2ac763b231624c9400b01e3f03007e0fa3202aa20242264ea91304e0cca9a0b0282d4bfa750ce2ddb0a9d17844c0039e740418908002fcd8032867,
0x7be44c451220322e5b90ad1da7e0a50ec1d0000910ad15c3b4fc3811564904c9250bc181b01220008790bc450b616a23b606fa3205b9b27061149280033024ccd0fc0c01f58e3a174044092000228a5d4ab7216ef78fc3dc,
0x252343818003c2013b943c178910003a4761ef0a5128f70cc1130003e8578b11de44d7d9d8004225860fa0002944a30c5223b4898001f4225860ed72e2c8559f81f4000ec36a14a2ad863971da3e8000e81def1c8b0fa,
0x1e03e8001d86d43b1d94741905f832a200c81650f0e80002480e01d02d180740fa2482bc588ef770459ef913114224931985223b4490001291a17dc001e1009e421e0bc498003c722cf7c8988a112488cc0ed7b8dc9ef124,
0x5d4329272ee4b4003811f42c07825b772194308674c049d100cf1c06254e01101a258d192b0002c8559f8252001301066fa97a23c4524e000f83818002b4594024c0978831240003e8459a13451ec031522260017db81,
0xedc979313109c8088be2a6a8e3d906900e80499320001f864205366df5699310004ac96927116009ee0087bc7cda58ec25e54c958000fa194bf1300009809392e31296c309270000dc229e925e000624704bd11e2292e,
0x7c09202f5b64ac0046022cf80741292604ac568ae1dae04fc1752ee22c7606101644c0793210e4ce3dc8012687d1007e0c83f10f0190b2b1c898002664bc989533100449980059a0656d07e26287c140932ce67808933,
0x63e97e88b026420f4b7d5460d81a9119006844980b5fe44c00116260b68ae87e1908850f92b11624cf4c808f64c8968ed2eeb34080272c88141a2a36b6440990001642ac6ebca4b00d84037d77a4209900025a49c0492d,
0x7bc3b1ea41e0c2d2da146225e32211a726da3549a00034268a3d8062a44d0001f05f7000780028f7009e41752eebf10f0800c202d101a15a62590c8542640580b8dc3743ac998003566c014932000f1c8981602e469c1932,
0x1623bddc133008006302fb02c05c8d08b1d43717e8520fc1f46401343ec24b989310f200cf0102260008b1307c04cc4593402c05c8d0ea1b8bf43f0c800c04d0fb092e624c43c8033c0409980026802cbb8021daf70a925b,
0x9e5a5640ed4c0940622a313e2e8103a337e2009a8007c0320b48ed7b8d2def1350002b9300e21b0a8c9a0002260600d81d23a3aa1d133374195dc3c71de44c0003808e7a0f888b12ab4c2080c2ba68c0513300044c598af
]
private def tok_9 : List Nat := [
0x4069089a800268371030b026a1483f3e01908850f93611624d5348010e4dc7696a016040d119e0264d4000e977221c4021a26c1bc9b0004c0d2c623de546f708816a26e0015120718a814e63cc07810cf51360004d46104b,
0xcefe90bbf90b2fdcd79350001802fa2126e0009a817032548761f83e62b49a8005b52582fa2126a0008981e0340722d0ea006010770012304d40c34b15c3709b1ba1e876c40a422260001e0382b8568051360004d47a1db,
0x2700007d1521160187612f3447e0060ad7767cc2d81942f2589a8001d4b680b8191d10ac43c2884c4d4783813f022c7614b022034cf09343e8810e85b0cefe90bbf90b2fdcd78e80004d40880d33c68c4988b43e8810e85b,
0x3105f9fa8e802c4d4780027027e0458ac1d84bc92819296045dd85b42e8610b05e0b2fe8d7bf97ee3a00036024a1789280026a0449c01927222c979531d87e0f98ad26a000f82fe0844e4002e092c1690f21788a22e239f0,
0x7e49b8dc4ce05c0c8658c10ae14426296554032fd0600b8f89cc092494003c71d01f4980720080063045302e0289c1231d0000740031dd1807d01602e46845afd3d2e0c842a36fa4441aafc6b60804f8e8000458fc937,
0x6b6420712a324a000740b315e2c477bb826a7e49b9254e499c0b0d51a01949d0198570a21314b00c3b1ea41e5fa114fa36d0600ba119f18c4124d80e80004e07836041619c2d05e06685ce208b08ae109d00009c13533935,
0x15c7e8ff8c41c4a8c9a80092c494b084d24a000fc93743c884e5ad288b0943586407311d0ba20908494000e803006c0e8ea8744cc92c1482c449dc3c71de3a0001378570a2131550063b800bb829605c8d35a23076d7eb83,
0x4bcddc6593a0003e8458949011ec9695215a3b0fc1250003a8528893e03a4ec3db8004580b95d05e3ac75800770f1c779130010090f0813744ac758ef1d6000898e803c0680e45a0083b88c1250304d89a8dc09a4dc74000,
0x244c4001f0702492000ad2ef0092f1270108140693a06e4e80017e0c29c8c401101a4ec7847b7026804a13b000b80b20670664e8458a51287a24003d024410991877421509d8003e0761c0924347000448ad63625a01260,
0x15a3b4fc0ec24e065638c84e46205f011704e84a9c7f8f4108920002761f86413124e001c09242742b4bb87e24e0209d9392480007847b70222c4a4802780009d08b129200968ad1da7e0bb8ec016b1c9882806e114b3963,
0x16184d088b3e07620008980467d0e08f1d6000a92fb7a9078458a5128e6d4d4800c2014928370665909387e1906cc248413e249400272310410938003aa7a211c818c44c8928002524d09293c24822c52894900c4896861,
0x931f0621536c81147d0003e67e0569250003e89c8111f4000752da14a2240b9d82480000e45a1d4004528898ee474001131d60600d81d23b0e875133374194758001d605a30116260f80920b315e2c4779250051ecbb975,
0x1aa3414da9924f200cf8951f4000949223f0e04560ec1162964001424ee09d085e6c00642494c25a0009c0191f42cc578b11de9c8932fb1aa22d4dc8024e3e8001292443e8458a5900494560ec24e54951b82742a68088b7,
0x2ce6bc0480e0ec5d8758000f61fc362204302587400012423046be18583a08e9131d63e80c01b03a3a8528891d24596c8920003e8018048c0bec0b0a51d43e8001162604dcfc9882480587d0f00044b4598af1623bd39126,
0x7da24ce38423e2cc42486a4305e83b0568f802cd780607ec007580043e24e400fa190b2c7634677e2b4580b210e9454d0e023a000c29bd7d603802bed2a11f0e39b707e3e8000a02406f5018c843eb2cd909612601814480,
0x164c80021f12c24e4001402a5e42c96a68c3b0988007723ac0b91a5c080c6421f12c24e401245faef4778767064b4760055ac081c10d71c2954758002e45bc0892d000018099722480007588b23a1f432a038a63e9f5c80,
0x25e28045933000ee48e87d8a66f5f58a07da22ce392f2680010f91d12c474000eb1e0009e413243e4c44b0932352000a0152f2bf43b0591de5a9c18ec4b09546b1330001f432c537d6fb4e31c7032108f8b310921a8ab97a,
0x1906c9658281d86bda306115a2c127933000869f7bee268884998e8009180758161d60004508d15437c71a1f0fa19629c5f1e0009b01280f61fc360108ca6009a0004423a0998162683c0013c82621f629beb7da718e3819,
0x3907c4101340006f43e8c8248ef57e8ef7064e10f2190ec4b4763d47acf61eca2472025856a8a4b02f09c80088a19223b7d16e36862a53270002301330f61b10da181d02590f2200c63d03ec532f5195f580b6564d0001bd,
0x20a4f4000ac15c2cd4b91452aef46d0d80ae9649e0002724e89d0000f61b10db0f4303a00981512c60110065276001b00c868c6c8760282d06bc3093a0002b0599f82720009a11a2721ec3621b4303a04b21e4411143ec47,
0x4d0780020084ec9d0162344fc560ae1664f14b91452a195de8da18a15d29934000d806413d3e3002012197defb89f8ef706e086b8ba4249541406138e5d1f6beb27e000cdafc02a4fc0002005282d091661a03f5c1965,
0x614660308030025a8b916f0160417a97604e19102b614e240c998001da0254a96740a0a08e8008c04cccf8a011886910bef7dc4747d07d1f40007588c1400649a08a15437c9f87d0cb17c780026c04ec758004488802b93f,
0x140474568b0164a448e80023a284998ed268024b3828052b85b09f120f001cb40223a000cf803002bf0b902901059c9a000614660308030028750e16a136190059763420409980043487c4b4802663b48e8af162a448e800,
0x205180013b1da024a216f2843b0580b24a2a68701420001843b3b42805100016f1d89612a8d61aa800a100036e6f01002f3e2500002d02b01d87780325a574763d491af58103d83e2e09ec82f728a29678bc220d349d800,
0x118f8445a21900f80a13de7b85183b14715a2c059375534384702511583b05a9722df21d2e13e20e50c7d00028e3b002a584aa618ba10717a354322a34b89446a1470005c89696f90e0317a82740ad853890328e000bb179,
0x15a2c030b4805e0c0de1430012009f0ed01250c008ec6840580b91a2ba5009f0002841858996b01850c0016d2e002ca100028c018092c72d4468a200b2da4f8002fb7023bc8e8007722944a0fa02c05c8d2e00fa3209211d,
0x8cac4ddd86135202ca000600a61c9f0008ea224a20ed01251c0b017234500b39c83cc0e8a00002a45407783f24a8005d0b754651c0014659e048a2017234720e2034288000a515005e0b8f89b70745100009411f1a08ea16,
0x776c4c13c6838810ca4800288eec13828382520001400c2508a221a43e2590b08f9000480494628e000460a142c8710ec458bd11ca200043487cd009611e858a18002d65b0061400002804621a4421fd0f8962872009f0c8,
0x7c0f59f0bd8720f64d600032e184be805358298cf89423a2b45824f32e001ddb13050250b3afb01a6b000144286eeca302801259ccb80028e322329480c25e8be80b2a0468e41c404e0d171947000548a980d05059ca8000,
0x2922bc4a0ed118e549980032e030d608c14c284a20613604744a31033e4cc4d8ed012e64d224f20c2bd4a9330002b45824f3600010d21f12ced413a05358674d08941de475518ad1c0944d600000a518b20ed7b80d1ef1b3,
0x8d0e050b0ef0c26856600b05eb3c9f00002a518998001f41ec3613e0324cc3e8658a680e3297a2920290f21730002c460a6143114074473491787d00028e004030ec7a907899bd7191189eb4653085221180b0c2da8ec179,
0x434885f7bee2621f62987f7d6f20993ed14a250e31c733e1082281402a7c4ac8492620010f89627c4cca388002ef20989310012009f0940d8f209f0000284cd678800aef209896a02c46a4695d0400bcf89470012004a08f
]
private def tok_10 : List Nat := [
0xc20a5bd0d51a09989d0004348850f89627c0500a93310015c3b13a2d4468763d400a9612abd62e85945e8d57b0190102517b2e09450d41989709d00090025047bc87021b0578ef42cbf0308296f43546826627c0005008c,
0xf63ac00224792eea1010683ce58568ed702630779310003e8780020084c40c93a0fb14df593e118298cc0948d0f220007f8048787d000434885f787f7dc719f693e0004e8460a61426604a3c87021ec360af1de4cca22fc,
0x4dd200688d00287e1c10ec0925307d00030aee4c509301d2009d00092c46ce30f00040101d3c83d024c1983490055c0a0fa0003ac7d08a11a2a8548e33b03a4f80160450860015d8040bd0cbef7dc4c43ec537d6fb4e31c8,
0x11a2a8719d23c087c0b10a14c2a4f08e905e5747d0001f4230f04008048650f3ef0c01742f3ee438284850b93c474821c2336471e114207db079f594a30a0087d0004348850f9373f21784b0fa02e4e8780027904e449a74,
0x12590f44588e7c0f88292ce510534689126600b460288000a207b0d88810da1812c510001bd1904908f00d022618a20004348849b9f97de17a4b11b7dc718780287dad8102bbb7d62cd518137c49b5388d12740007d08a,
0x7063754f899320a28761220004e8461441e00108f0a6330498910ef23c0009e11e0f61b11021b4302588f0006c01806421e88b11cf882927a6c9a31af04e3b03096c0260308f160022478000162344f49e8002724f08d13c,
0x2c574730ef01e3c89e09d454184c00112cc0a0173617062f4838bc1baa7c4c9905123b073000332864098643004f0003467643b09300092cee49219b1de03c791995ac6185689d0228a8b38610740a0e036105c2f4838bc,
0x7dafbdf711e0004f8ed88c1723e8000fa032f79ee11e114234550df43e398530a1152874f80e90c2174cd00b5a6f24831220d85ec0a11d5f62b477a951cc001e43b91e04880012844002c2b87b2443c002014790d8030126,
0xd886d0b97a1342580580a3343e8001bd38c3c1f6b607dc2b859bef52e86d0c857270478000fa02f1808f05e442878464453c111c7d0002444784642c11686a15bef850fba133ed26471c9791e000788f0400087008e3a19,
0x7b8230531320bc1b10f17a88a02a239988d03e80012237a250021982640009785e442878464453c111c97800244250931e0118c4d9880c0d45e8978008010090cbef7dcfb4e31c7084498000fa032f789d3dc1184783d85e,
0x2485c8d100c23c000c2ad2014184d098a01c3e80011f24000cae8eb0003adef8e60fa19629beb1f4228468aa1c676c8f0a93e048a000300f7008e42197dafbdf70e60002e48f3de0d8f70bd128016478000fa25e065ef13a,
0x1182361621a4430adf78e87dc4780b92f0fa1806421f3562581c0473d03ac001857d6fb49018a01c0357e0485fa0189214a0af098dbc2825e000fc8619144800000e01b200d0893018c80498003b65750f8030022587d0c8,
0x8e7a0498002ba00c00972018684ad0383564689d9bc0121d8b78fa0006147d0172406280700d5f812049a1f0cb229da4281290999015802624c0009612624c001db2ba87c018961f43e80011f1de00db91551da478000eb,
0x40094b796501c3ac0009911626e501e15a6398001130a01e8388e603006c0ec3a1d64784608d85886910c2b7de24c3d85e0d81fdf1a1f3e2258f403806c6f1dd91a8ca6ac6409300024c3e86019087c920961f405cd5838,
0x240000c2ad24dc184c52741fa47c0017163a15c6431f7466148400a546398889a123c001dcae01905c4921725961c4ed80c2b43ac4c89b1cc09ce38200687bdc037f775000700d420d009368fa000684d10a5128ed0f3061,
0x6c6e901b08c940398001911123ac460a09401820021e8043ac001373563ad513a420e3ac0017163a15c640a5128614ee1e601422c2419d390040070200725449780023c47c641242e4030d10e6544310839ff7483b44619b,
0x4368f04b0e84408787a0fa0003ac730e6000228468df8ee2d8548b60004782807a1f40609b13540c2c0730e60005c4250c837ab808f13625e478000710a65c4758002404bced91f190490b900c2b43ac7319454422462107,
0x3404bc0005e0b8c78d4be4014f956b9c10724800023b62ae702f0f9140e7c464458eb11c44b7c23e0004391e1188690f89610e0005005e43c8862289a88f2808f000476c55ce05e1f2281cf88c88a86a3ac4710edf043800,
0x21c643062dc2240515c0720f09aa0642030d358f973edf20140010e001694650cc21c8fbe87ce4805008c1171d4449320160296b9a3078259dd087000568c192f26cf8cde1ef06c088a7132000bf81b03e3d859c47812,
0x7bcf70bc0138ea2249d1084d63e4ad31525e22c4380073edf2014002740002f05f476481f43e7240000460a114c4d42f21e88b11cf79ec0524e00030d7303b49a8004428683fa1f12cc55ce00c1f31d5cf88988adf22391f,
0x5c609c9780025e4784621a43e2588f00042e1785008c24002c0600a2e65f5dd8c80c20f8c39435b00489780034247c641400c25080900e0125d8900005a46a43091f00086d0c22012c3e8000fa10e0609c11f2404d5f0be0,
0x51a3e49d11e000500b98661f40004387a3b63e88f12f2b409c901381422988f8c82801850e44588e7bcf602910e0023291f29c57c1282039047c0021a43e2589c00042e4802f12000002c0600a2e65f4ae0c80c20e41e1c1,
0x7e7b04900006e09c1b1b93d80f84600012424c0f01a039168018041dc0048c0b61cc1443d86c10e1c429b062dc02c063e40145701c8fa23cfa1f3be523e4d4b488c1163b4d1a614a02545b93a10e0002f85c38247c0039c,
0x29c2d80045a2ba0740b1b1190b8078360272398000041dc390641855c0028ad038774f24801065423887026e16c00110a1f4342044f09c1268707a0630365f09f3eb1260003b1f98caeec491c404e230ddc2512600022843,
0x5eee9e49062402c469aa14da3805b0006ba97c56920000b80783606ba2cc8f0001cc010770011c83217018537a075f580a2b42d84f2191e81e5104651131d45b00016cf187a07c433195f789c7dc871f69f9390230db022,
0x29cbcc9a806688008c21790164ec0003708a7109d0002ba00c020ee2304e09785c688874d009c352678051380000623013504e710110253de4e0002fe5e62509a80059cd307692f0002d80d01b23c1e02fa1943c73c4f081,
0x3d859c4709c3406780713d000b48330674411949d95d00601000c751124e09e95a2784c82f05c3046a49900003009c9a93c0004f0990943ccbcdf183e2ce4c80000b014ee96b83c27a000c2132024250d013c0000740b13a,
0x4be2dca48000f22010f14800088232944388b88e414306801813bc97751d57f15320c2244a02034044150b87162375af9470000c01713d2ce278529a33da038471a0288000e21c83760d02e344774680059a92860001802e,
0x28e1fc332172f4fa1f23e77ca7109e94413c86c9e8002643203c05f4328784f09c102880a481c03a058d746006e0ccae135026030c180f01a6909900026a5387800200c3b0bc1f81de4d40015d0063b8009182d23b530a50,
0x3405304a08e13c86622c473da7a81703a388c05de0270fe50c7400002a61d7100e05c598a8800340be8471473887201a03a3dc5300003005c7b0a3800436880743ef13c2703321e7dc5f222beb88efb4f79ec39010074000,
0x2980016a9c469e02c1802e1f26688fb7e1164cc4a4802980017f153128018d018700a50c000e80f017d0ca1e13c2703f9473866ec4613d0527bd8082f792ee88838070e2c46eb5f1d0000f71ec06a4f40013d008b6874151,
0x7c8f9d7fbe53886b8e102e07a47cac8f0272d3da98f82b20017f15328622c030ec7a90790db0f8c427076c23734db5b48d62b2001101431e00089c94c066b5ce43530600b9090fd1a0b610a1f83f22dc99a6c3403304a384
]
private def tok_11 : List Nat := [
0x2ec3b5282614be2dc498001d005a3014c1901e02f9aa35c8650f0270662703fa202d43c001133340c044a029708de86a8d617a984740005fc54cb209400a680b50002745651014c14a224ec94c0001fc332172f85e9f400b,
0x1d44d829bba2dc02c5b0000e618d0f0e80002d80e11e0cc8809d8b600057401804002b803321f4411d4449381d414cb700b014ee8ae03c16c000498b62904c80d01b1d004c064653063203c05f1de00c08a1913c270d200f,
0x3886b8180253de51000144386b88034751123a8299382ce508381f943c6ee2282988e7bc9d800876048d008e43a4f61ec3e270000b31420e07e50f1bb88a0a6239ef264001690b60300761d15d0060047421f4411d444938,
0x68e7108f82e2700011013b008b682993213c2944493805cb880301531e239a221d3761c014bbc264000b313811c680cf00e2700010e9ed0e10010f402270000a214c05cb88031382644c80016627a2384e1a033c038a6000,
0x8c05309d9440660b8b52e202a68180b440526ec5b00014a224ec94c0004ec1996a1e04e505a121a2340949f85422dd360f9198611c2015128680a20005aa6b8058536364ec000730cc8790ba212f5115f43e488ef9d933e5,
0x87c3c21e0e08744709c26404c061831de00c08c5a2843b1ea3454a0951eb01615a3b45e3d8292598bcbd905c03d1228e51e594dd88b0740a2403872204e0001a033c03802942264002328b603406c8f1384404c80b13a,
0xea1f0a421e43a151fd09c264fe40613826e5100e01d02c6c49c0001d44edfbbf52840062d1891cc06c911cf1320be403c98f64196e9201de510001cc392b4c9d800302fd5fb9cd3960749c00016c3209b9380e61dd0f0b6,
0x112758471a033c63c028b60002d8a208e68851cdd8b60006809c1c33764f42e09c35286405c4577511c249ef288000181473de2702499e7740409c0005e50e8471433d81085b0001262d89c07343c8843c89300087d98079,
0x3080189c08e6886ec1709229c510001a02886a49c1f93764e0000410927bcb500016c06e1d16a13c294449a38ea004029a02bcd11f18b6000510471ec3dc104b50005e6799790420923b9e4bba6f8418a20008c02d84f0a5,
0x374124e10380687a81f800340678c500e1128803a87c290b24a20001d45a83e3ba28802cf713811c4e0000c826e6a85b0008ca2d8a209e14a224c53443760b82003f87457ca71a300a0fc001a031e6780298a0005a9dd00b,
0x35414c2a47b42ebf88b99700050c7800202a0509c98430eee8028412963bcfc21416e3e5361940000dc229c32700001f80c8ca1e43a87c276874c0bfa7eafe5fb83f0004e04f14411ccc1a221d4400fcd507014a22429ac6,
0x843ba3037c6fe06c62375328000058140205e87406630a4c80021f07e076301354411949c1322980fc00079290878d885926a00110138264239a20943764d4170303da4c8001a032865c2e21d3522700593263614c99000,
0x1282243192258c758be17a0fe7a92403a00aef0d100033c62844a1b1d05e9f200a64c5f8cc0002d47861642b328238f71970060063014b037098a74281246eccb8005f202c9917a5f418c2021c3767e4cb8003404c97faf9,
0x28618c780022f44e4a58ef3f08505b8f94d84e40001201c61ccc00032e278cc08e34406e1d1ab43086c4c8e83465e9f200a64c5f8cb8001282263a9a3002014af0490911d8dd9ab001180d10e82f45f9f23263440010da19,
0x2720009aa21100164d893500065c0e9388c050c9909e29886c990002642389c80b5fe690249986024c80017a30818c0338a438538181f93764e4001a0264bfc9c8412640007417a2fcf9193143000660d209c33c86d0c805,
0x3900d1e49065403586ab5f1d0000ec9d605024c0009302e0640f0b607e4c8064652f43a0318622868704e03f0004c89a81b03b0e89c89e2861cd0f2210f24c80021a4321e4a18001d45a83e07b32878510b2011c22c3b216,
0x2cc3c00101401e0a4992dc0a64c80019532c3c001004028574c10ef01e4c8298ea5b827812820386bdc13935000864bb09e28e70daf827210e11500d626400232ad532a658138f0008e122d2da2ba14c7402205c7b474000,
0x4904d40046023c198bd2d22fc920030ec5c4efc92b6605c14c598af15a849328d02640010fa2015228a31a1d7ae1705001803224c0b3d67a8920740580aa4ca2d003008608c19920243a00013502660c77803022574c9193,
0x26a002200a25d84e4000a03a64d56304927206c0e838874744ef9c213c1ccd5a1b26a0023014e13c7749c8340e67089c8003be4e1758061d8611b300b1da668a7000436774548342447082f1390004c80d81d0705756a801,
0x2ba005241958eab550c0381327849a80023c198bd2d2016f912400100cb697113905c0c0a39ed1322a50c14e0004d40c0198551808f0662f45f96900b7c8920030ec5c40b89c8936d22a50c19c1323b613092850db5cd0d6,
0x7441c6b0bc6bca31490d4364000c99920286b0000a9132860d5800244198c019700a68c010142ae6880019532c050cb8003a7180a7138776814063c55a66500015d05e77ce809e07a774a70008ca4d40b01729c0600dc3a,
0x626864d716623e14e351ae0002802f99402eb18e99d00926500019402d084d9003002920c11835a804ddd99706c6acef994000538ae9e113c6ac911a20cc04c0617b3063bc0896605c78daf8a23583b20f005840595ca254,
0x382000f5aff0400d0e11c0000920cb97b364002301ae270eececaeb0be2a4030ec61edb476b96734368d70002ba6b8549ab1d46c8030ec77aefca385313886cd70005d663c1388e386248d900024424cec86611c27013828,
0xc3b20f30f307080768ef4a06b80018f32c2389e8293a00d4113bd798421cb0ad1dac08299f20ccd75368b11a6dfcf90002f65d0081f20004897f0661e0008d93846140187641e11c5e21028b1de9405e9ea00070ce1025,
0x26030c18ef006044f51f2152ef4fa2d3044768ca00078a741028400be59d878023e8000ec8162ba5981482e6bcef5af8d7872384512a03e4000138282c07a8001ae02d084e082777617cf50a9356860753e87cef95f21f2,
0x2663ccb19511c6ad0e13d0720f8ae3bb020170af8a00523a0001350ee204ca0180360745043a0be6b9241f402660c0195d8ec05c1c14d26a001dd9958ea6acfa9df3840d8fa0000023b0ae95502e3b5b31ae0006500c9ae,
0x5e24a02280b776b4e499cf0ce650002485ccbad698ed08a0dde2b742c6420ca000764efc7615f0004883d8679266c90f8011d91cc9a8161d45384f1a227a001b336b15a4d4000e826a0780d01c8b509401804002920ad183,
0x2be1242b1d03280009e8a9328058d58013e81e50fc730ee1ec8f13d00053952025044740fa00049063c471a261215c2b0ea4382784c8623205ec0900e012664d58000b81e50e1a2001180e995f0ae158a719400c3b1b30ed,
0x13c6b0511e33bc0d0fb800010044ac158000094111d029c000e995f5a615c2b3c53a011e301cf29c19e49a0508a0dcb18470002002c8602be0580b91e0370e8ae8e43e8000ca13d036074d743a32b1d4d593d00005d631d3,
0x3fc538fb9632b006c1c1ae87478d5219214411c000790c887cbd0773fc000a71632b1164fe1e13c6a904f0a22447dc3d8ec83d081ca1073f67f86a0e053c7dc0028c6e62f4ff0005a60d0ef9dd13c7f0001220f619c7517b,
0x27a01876194152264fa00b3383b613286850e58658c46d0a101388e7768703a9f4000ed413bbb3b41d5699d03920a4fa000126dac470ad160a10ca000490bacc7827050239da9d61324f4000a03e86509e81301811c0b421,
0x23b20f0050ceb6a101820bee40778ad6ba800003b52c6264030ea0f815d84a010004883d8671d45ecd909e00a018d196302809ce020000057c2b8561d47d0061f73b4b4de29d040a0a43a9c93e8000f5027022b50fb800
]
private def tok_12 : List Nat := [
0x5243505aa86380000568ed17a62d5008e3800010000b490004030ec83d080960a93383b6133908504b0001220f619c752da2fe27896005380538b2827040708960003fc5390020104eeec3a87c4383a84709c132638cf310,
0xae5acb70620225b4b680013c264c708e438640310082f6664072000004883d8671d4279003ca40a700fd8ec83d0811308e4022b45ea8b3f6001492861a8804000759268704730a1dae59ca907160e1100000794814fd9c0,
0x3000489e800126764ca08e1d863d241f72da000fa42125804c061f73fc538fd8a92da3b20f4204024a1021653320804f09c1d48703d8622f60516e8ef6bad78568e050c4b00000501e609020001db099c8428402001000ea,
0x8508c9cb0991f2311e128404ecc0ed36706a824001f404e114b1a04000769ddad30ea740e7a1c07a19c4e2f72fe014fa0004904f4099f7400769192d378a73d028679264f40018f27abac4723204e0a0229ea43847cb1862,
0x3f874e1092c0264f454a00258000912073f619c1b3b43da2389e80032b1d4d592c00011c0c0198544b04005923c18040a2408e000960162bf1802b8562da2a49e8061d8825021f73b4db56990778a4b00000b3383b613286,
0x1d011c0f01a03916801804002920b71fe2b415c2c8ea13c4b00c03814074c9e9a206c088e02a407e000e71dd0406880045c3442389e80025809c9e8133562a50012c000ba4fdc21356000ca98f7762644707542c4f4000a0,
0x3224c68c5a006010bc1920103440014e2c6b7c138ef006044f90d1000654c79971e00080208e8b411c0c01b03a554238002441b02d0a04640644989e02c5396e029040de8f5b781a009c68b5f2c69dc840470000fc4508d,
0x5d6248141ea77af30eb905210b4dbc8d100011c6881308e0005005b0b487c910691528644f09c25824902bc55a6088e993d00078ddebcc5a6421e292c0000600e8a00b687c34a1913c77cf0ad31d00009106e0b4880500a2,
0x152881de86e29c73d698433b44f4001223281b82d421449080688004903a09e81908e2a5100690dc865f789e13834409bbd124688ed016044538f61c507211c002d38627141e1a20003440b0ea0daeec141ee3d8b4c68800,
0x4482782a21927a0002d85d43e8703489c4323440021e08e004030ec83d1689e80b018f9217be58610ca199ab140060688a977a670a70ed6d0e587c84700016c2d21f7761a50c89e138248cd3bd0042a5901ab0003a09e8d1,
0x502640006e0b419d9830a1dae59ccb95188774000a00b61690f869432fbc4f09c438188d59c01d068874000018920c017d00a700001e13a6058d58001a22800c01927a6702c0814484f4001bd23c0122d19c0001b037232,
0x7da3b5f59741320009fb3044845e3318e7ae73dea2d37ac768138432c67b00009902d084f6069432fbc4f09c3448c8f706d050eec4c800660890c7c2083c7b00015f0ae8c84f0994321a50fb308cc1d4c7c6000c810fa13b,
0x3ec32c2380013216d0f869432fbc4f09c3447b40b1ee050f29029c70727c94a29f17a264000b1164d74f90003b475c141ed000600be8103d80004c8133d81a50cbef13c271f71a24648702b86d0c457c0b1ee050814e3b96,
0x7dc3a0360ea0386e4ddad31247687400024422c4c894440689a91da3aeb181f11e1d0000c719d00c014c38990004f50f0471d00600cc2a3ba48854899016f91241287ca004763d40043b61345a402a196ec287ae3bdcb3d6,
0x30afadf69b636eb18490e63b4029699d4000774af8e80a802df242f490865f2c300022784e43234887219bf57f0751fb8e80000580b93d0350e8a4a030a887d0c86d13c3a8ee8003726ec1113d00057c64054432fbc4f09c,
0x3822c4a460132c6c058990002303b05943857c4709c02c864c50680d2030dc1ba5a6230000e80360761d1d402e524ae8541dc0050c9184902784e15a1d42303606d40a9d92f8ad118000af8c80a8865f789e138fb87506c,
0x284196e9201de11c0009902c3a84f2190a81a4381494408700d0a511c6280980c2f05e49d8ef01e0a01735f2ca58c1a3c920c97c56b841ac375380700001b03699c43e204740002be3202a19c4321b03709e13888075093,
0x2521c00007003c0680e1498743217007000073cdd9aa0610820f14a0043b56eb4c1de1c00004711af850f0d17c02300c0197bcf70740701001d82c922338870af88b1022384e0168cd200c50ea39e04c060a5044b4d803c9,
0x35410c2a06c4323a84f04300007a2d1361dc0048c14a1da97cff9fa188230001b93766a85b043090152101e74326160f08e7de279f594a7dc3a9f68ed0dad25a62051a02c54f8430001c03606e4402247501c8c0c6c908b1,
0x13c2250ca200d210c0001a0385247505413c864460008c01c037220112c6c908b12521c00019c362160380000860580b9dd27a06e2d1362923b82a1184322784e0ea3dc1b41f205794a7d2f8bd086002110700360761d08c,
0x846878688431001d82ca1c11c2710c8680d21c00c01924445e4008c8b439a3dadd39e0bc77bba7924808303f0000107208c0001c0d51b902c05cdd02f2bb0e8720700000680e45a874390380000860600c8e81181c00b0ea,
0x63b8609181924bd53c1d83306c218000e01302691e0e00003805113200c772ce6963b43800008eb34588ed698264000701deb75670020e0001aeb4c15a1c00034b59a3b4238008306aa0d41d83810c0003f7cd1742388a,
0x2402b4580f04a096d6e8ac1d82dc313862de418658115fe5144c80077af3003108240978778ed2d21c00004303c0680e45a8743b8608700990744641883306c2180036ad2c278ae1183702587000010c0b0170e006caec3a,
0x1323bd6e8022d25e003099000d74568f04a0981309241c02ddde83004a84c4c80039e088178701322cc578ef5ba3c0011752d2188030ec4aac00680d501605105a992c6080470365b8e1440906454978450be70e1c00035d,
0x2e41883b01128059c340294b4d785a86800026477add0045a4bc006132001ae8ad1e0985282dd1c22dc761200f01dd169242e422808aa12ce294173bd1320007509e14a1c03c077132190ba8021dab752d8ef160d7438000,
0x1180afb455b4b44ba8891da96d308b016e8512f03005e1dd9f0b60007c86119c24412cd88162ba1c04c87c0d02cc77add1e0008b48ec4b03552aa120ec0a014ade67e0504508d1524a04c8006ba2b4580f04a0b747612d,
0x19000c009691da9412da611582c05b8c31b89790a2120f01dc1782867a2d8002da2ea3b52825b4c22b0580b71869790a2120f01dc1782867a3200015d292d387a2d20060043c11c2d25b0448ed026c89302df20c08a380c1,
0x192000af9531140319fa682d61ad3025f188320000b602d181a297e2ea2b0760ed59096d308b016e30d2f2144241e03b82f0506cc5b0001d42d85b00015e2c477a5b1da5a4ba8011820005b0ab1dc940ba8ed16c0005b0c1,
0x90e470b388a0500a59f8ba00097ca70c5188981b3a6805e921c30891a2000df82904059d0915c4163f4648002fc5d6352d10043b4b3a504b60b8140291d8d705d0c90f01dd9f91c1142e80025f39c31017b8570c41c44c75,
0x4bc8501802f5c404c5d33e0d448ce200b06cbfc608001131d45d0001822d8558ee4a05d4768b60002d8400ba02d181a29758d43b0010ed2ce96c140291902d8000ea17400c020018c05a476a504b62b0580dc1923443c077,
0x69c504b48b01da940560c9100205309494c030c3c11c4245b044839026c88ae20b200264000990a213c5b04b830b01690160083b8008ea1b82b0570b34b62c06085610097ca70c51883653028f6ce22417b86132001308c5,
0x1920003e87e43e32000116260b690f87e1820005034b11a05a3034222c4c07621f58e1f83a18843a0200488e138510cf8990000fe0a4160860600c899098134ce03f0002640d01c8b400c020ee0024a8b09180a213c258ea
]
private def tok_13 : List Nat := [
0x29088044a9a33e3889386b0003a84f0c10023242904e1b8b48b425b0d61c89197c0141ac002601b11c12f02f77402cbd06b2d8cf4041ea0d6000640dc1921c90c9434371cc448c900087d300741c4360e5a5e0531150ac47,
0x2fc87d3006125c874c43fa11c271fabf97ee734a4220112494598d34e4a646a8890002b0760c8288224064711120014d19f24e32000052190148000990d605a3015f22c4c0450c843e9803a12e43a621fd08e7eafe5fb9cd,
0x4c03123825e0600bc2b2e267c04c5d0ba0003240b4602605f93021f0c24b90e9887f42384e3f57f2fdce68674402886414c2880dc22813018044b10c9000a68640e2190000750dc13c2cc648c9000281a588d02d1808b130,
0x182370770ae6961ac0006b1623b8948c102c1ac0006b15a2b9b00dc02d1808b1302fc3f03086743a9c8470a217a2f94d8c36c4114a63a054231035800112324271165a496c020018c02bc0b06b1d42e8391232f802835800,
0x360747695508e0004481d08ed2c018011da52c238008c04589817e08e87c30a1d3102384e08915c3b53917717a2f94d8af24a3b0a580f022678448004c0264970c828804c041582ee1148314c4bc8802b0890001ac0c01d,
0x66222c4945d42c6dc3b0470004f8e308a0d81fcbd1c01320000c01b368224001db38c51c3d9c80d60002381e0340722d1db1b8b48750ee15c1383089e696874e588e0500e4f28470001ac0b819140234238b11563b8949f3,
0x8ca880cf14c1440398e0ba0003a86089e008b802d04c112194394532f40285d00043ed103a21d396fe9fcbf77eb1640600a33c224000470a01e838a1f43419629bef13c271f5bee7da2244c81903c28046a210fe488e3926,
0x19194339433fc6bc2a21e1920018d80b19019ca19fe35e151201ca114b18640004406a45119f190000751cc08272432465440510510410002e80e0168c04589817e43ed103085b43a621fd09c7eafe5fb9cd23647c33837,
0x22420841001050894161820010fb440e816dda21d082fe9fcbf77eb164c400c01467820800182b484484e1120005d01703d1808b1302fc87da20610b6874c43fa138fd5fcbf7190324450a22beb19100568202e800144,
0x3486698980d0043b44a1526e0018760f977ad0c2b8370002e84508d58c77c5d0003f25a90e2f98ba02cbd0ba0006f8aa84284c77e1442c856264002d213206c4480017406c0e8ea13c304208650e514c9821a01416cbd041,
0x43e86832c537de2784e3eb7dcfb4448170320781b81b03a6f84c84200277ca542c84d0ae140370011805d037114235630922f5175c483700002d2419a1d83b5b3092000884fc87f438488e39268ba2481b97a42c02c0608b,
0xc2874c43fa7eafe5fbc10440244cfc128e20484e0ec5c462822b6d20e40daa8410006e48f3de0cef711009133f1c4030ec8fc5e0198ef2527e0fb3a019e104003ff88911a2483f0002d0438a71500fc290470821403d071,
0x3300496805408a764ed08b092639e58ec220495d00b10840016d01608210830a1d7f4fe608220122294a60a280c1144f2e231404c208003724788986713c880488a529824c228a25c462809842000c6d1a00b11af85f0041,
0x1da024d008d152e40ca42084211c004720823b8211b86ac0646e0ac1b0365478410000700b4600840022d17e6ce1040b8192be6e4dc0a00c22350e9887f4fe6082201221085294c7b61144f18a0265602080063667c05809,
0x5c45e803248114000af8530aecc4be06c2f4920e00061d81e97111305c598069781daf71ef3e07c2a1843a848e03104480011c245b4b9a1fa30d2d08700087d0107a0f81b489a208ca244c78061d90797118405c02cb3179,
0x4051b44500008e00c02001490224deae01d6281011b6036614469db7d6d28463ed0b2fb9f7a1a4361b63ac6508e0003607b8ca5ea3a8664402240045a2ba06c23b8a8711b44488a0e41e9989c00d85e82380023c5383607b,
0x211c0004111411c0e01d02c108af8530ae231c53315a41b23293a2f476575bbb016f90030ec0f4b89b69132b20b8468a92724a1b48ed1ac3553084100087d1007a0da2449c4653b2531758a900c67cc38051180000c81e,
0x8e001ab0921b805c0c81e29e52ca90381daba8ff906128000560d81b2a3c490008b45f9c50180360764908c00087c2d85c43afe9fc8477eafdce481d085041ed2208ca178488a23406290b9a912a02d8d847001164c4248,
0x30e995318f8132000ae899132001989cf0e429c002e205c5984a05c23ef95f3be842c85d0c0a213200110b13300234488092502500021f0b61703d07c43a44d1046511c2705118a1180002388c006010770014902500e842,
0x1c4351a984800086d0d4750b71945a00014eb800f0ac00087c2d87c8ca8823a8a80011684609903006e3b15d2aa0e00bc268510ae161ae4905344c800712e28bd00b018f91240061d829c2f07b13205c0c95f24a14c598af,
0x2f414c059c00f44e0899d03b276824ad22b223454928264f71ef041000264018041dc005240891d6614debeb1502b00d84802e078a794a0703b5751fd3fe418240003b6568b88380ae2d1f79ad7dc785bfbed11a72024380,
0x8e14028843338104002da0080046124809839c2384700057e0c0890000600d843182120000c05b4370020ee1842b8491614c013d2f25b88b1c2240470000fe2bc03800105ef8470900700e81611829dc53892be1783dc65,
0x1183c0011781de045ab9ea20ee104600013204446192144230001785be02017167132000778116ae7a8b390705c0a5c3b846be384460002be160e80293925983ac3b4410f452c3f3ad1002380008304e0a41609030044816,
0x66011c001cf8c0264400753a072414899000880488a58ea230099495be160a7099001168ae9cf08f0844c8800ea740e482908e0011009114a2652408c132000030ec83d081123937c2f81ef3dc2eedb883357132000c7813,
0xea000751b803211db3881035168e70031dc00414b56230920e48922b481908027160315028754c23b45e97870804c52aeb7980942380043e11c018041dc005ab2481246b44c81a2b4818138c47920f0f59e522e294c8a20,
0x120f4b3ae905c2a4ef0470011c82381c02c108e79b96ce57c0c8583a00a4228672eb1a80116708a001100910ea018760a704e1144cadf1ded5cfb0f908a000ec9da2982a640b1c14e000138452c6264002485ce63846117,
0x80000200061d801423825040594200003a6d989a83d1da2a4b212802811c0004702cb98e98020120f4b3ae92c8100548103bd1bc4e0400003a84f0758c011e49047000094101de1222945131335804cac075000b98e9802,
0x4a080b28750005b4549283320504e1643ae0f42380049062cc697b11c0400a1640400f4eb8400001000d01c8b50e8751ce35c00c772486ac6b502a1a07c1a4b3982012038a515c0400f80011339e741c505a080600bd80c,
0x8a000229377be1802f88d43e1d41f017032078e99d00920f8000180360761d1ae1d4738fa89114a28a3a98b3240203a80007cf79ee0750340722d0ee002d59242052b409c1f00022673ce838a0b40a42000100c5fc02847,
0x1da0f0c695c38a0402d0662f61d40011339e6e42d05e0f64dc2f9d011a87dc504500c3b20f075842096103bd44c244228002be494298ef38060c3a800490500bd8534342784e1ab07a114c6814020590228000051bcb2010,
0xb02051204000074014845122881c517b08002401167080000c598f004020b38450001140b81e1144dc3008d3a074c2481e0001140d01c8b50e8018ee0029203a88d26ed290108108a000500600be87d050534346b5b89ab,
0x721d40021f27e1f03693c30604c2480022673c3607b080235f09377c0f79ee0750b020582049116100001d042e0a4458497145ecb59b20a604cfb9763067640700302c5983a800440ff048803118b9cae81609200020060
]
private def tok_14 : List Nat := [
0x60107702723012446b4a0b03a0b7040000228248751021240005f85087dddc2641404cc618b0a615cc188e4341b9f79ad38a6881c9ee11400024a0a0ae1d476a5f4c224862a060ea000bc18d026eec36982020048ae167,
0x1231507684900060c77b571144dc3005f8507410fa0584c0a5c51ea04e5ec071c108e11c00049102e28e817b0521d4010092ce2280030a61e2443a80027e89048bd77ac5b4949f814a2b458291092001240400340722d15a,
0x11cc500f0004a86c06628e092000bc80f20c5d9c985308e0002380b0180f43005f3a087ddd8297144e04a16607a000248817147403a8290043b50096750cf5c29bd607ae56380c407a000470873ae5901e83d0004fc24979,
0x8005ca69d30700780015d2b400c1c20a3c214cd6a1a080000501b94042362d081006005a503d0000780cc2a080004030ec7a9168899cf0d81ec1e88d7c24ddf03de7b85e077b5708e205c5217116125eb8537ac5d049805,
0x5bc948028692e80f4003020043b4b8b901de4805ba610f81a02000000248d2403e0000f4008ec2bae407697509e488f907007a00124268246488f915d0e00f40003f8af00e0003e03c0600d81d8740f49b85f11a87cd7248,
0xc3bcc18400001000d45a0063b80083e2d24618411c1da97d3010607c00089840184488f915d0e01000004f16c1000022319c8903b88107d168a703d0a27c8200061d8e40568ed4ae2bc77adf0f8e506a8bc42095414862,
0x245168ae88b2267c82007710273ca702f08e0187604977ab7c528ef6febe49010602e0003e0687282cc6aa100520a19f849000920c730411c1b4c8309022020b4847000471169cf0f81b41802f67cf25dd09120c02cc7120,
0x39c0d5e4bba4700f800091316114c78020520459d1921440f4003ff07ed0225c4d06e0016d17e7b608c33bff888d05713402100780009006e220518a48091282085203d04e0a04d097058af8480860580b83d11a0f8288c2,
0x4660ddb3ad307e160200163b47601408408a0f8003b72ba2141833907a1b8331b2026430fbb0070a8e0200005b4f6c0b0843b41141403f0008d0429d86720782a8584665381b81607a8d8339752ff1a8011972ce04c14963,
0x820022223306e1000032e770f1c0183e8270516041607c001eb83e7a907a0fbd63b0210428f1468c48014736ce80d19c0080701603a4b07e2a51a86249235c5f0d0204a4d8d09d07c0019d19f052024b383f0009201f473,
0x39168750e910a10c0044483ef7519c1e7b862c4c0841224891a8670860001f0400340722d04100800474a48108214ad04531e8d1e30270520e64ea03212590e73761fcb4d0638518e0f8004130801000001c8b4cb474885,
0xda6102c03d6742a41e80088907e14a3383d0984898b0860005032e0800680e45a1d2210429dc0800001f0437ff04e2241f0808ce0f0a0054f74d3bdc0b262d1a89107c0000c32e08210c000430800f87183e00028089843,
0xa615deb84085410c7181807a0680e45a0023a442085152114f302907a001dc3c70060f4033d47ac760420851523c4cf80200a0fcc385807a0012403d467116239f08d0214548459360a41e800122114c782905004c863ca,
0x2605d5ea30e0c26300790634cf241c82d08c5702180006e225eabd4316260420910ca4891b06708e001191f010a10c000a007c38c209d202ccb4428e980c4c0ae91c65e6e017841000ffe09c4406ecb01f0004460fa2a84a,
0x82000420854688bc328490003a4ec40622c4c2108162381f91215d84016072c1e01611d02b3d7940bcf81ce6ac0a4128dd1b6115c1891090000141ea2771a830847000ffe09c4482af760bbdc08e8c9e284310a9a474bd5,
0x1081200042102c120420853b86ac1784b83d0811246b0900012418f08a04c171630686d8db8570c8888258007721ec3604832a01a0f4204481f501866308700240001ed1943ea2494416127048000104218e30923a42445a,
0x194255bb86200062cc784500404c040290500b8c92e21441619f862000891163090fa1b83d813308148003ff888f74d2bdc7d8fae299744481842bc1f34c8da0f0398d062c25800140ecde003e00438c241d2035168e88e9,
0x5c41a0002248d6188000e98b4762108162ba1480341e8408911607d0ca1ec3607f308700290004901482b8620fa1962997a0dcb819e0023d4630068520008d8310918d023e002d3804f25dd33d2628c08302804e918f70d3,
0x1083a49807a4581b03f97a380120000410a01e83884809638c2908410a3c4010620ae1b4008060d02a51b07d0cab818986c8ca1040019f01259c148280d01a00018f08a04c148280d02a51b3bd3b60b8368003cecfc17058,
0x9511c1e80007a104240380300a9ffc13889055eec1f34f05dee41e0b01642a418318634c59a500603c4201f8a661d1b01312265de295e20c0c9e48380002801f0e3036074ed95d65e0041c2482b40e0002240c41f432872,
0x1a491c208001d2ee62d15d3c0468178480fa1949806e0f41eca02e200c12c001bc3741ec240008d6888de06708200111840467112228550ac38c0c03d13621042aa69003c40080600a00a2d18707e1501e8001d3169ed9f0,
0x612020291ea0e00003f07a5b41b400205794e587b052000ffe224157baf160bbdc4d2c09eabd4096000503b37800f9928021c60582589b108215534804447725032d00c0147b84e0340881787a0e25942082030ce09c00f6,
0x1d2458258e38b47c0ec40004405a0115d05e1b5160750e21b03da3012c1c0032e20fab9005bb506ceec2917628c03cd0870000c243800c0e0000982db0161c00316306ceed02bca0a4e585e9750c29c1248db2561d400302,
0x8b5080e94210e00003a8e95d21c00b06d0e00004d88454c1d4000e95d26562d11a0260307b1e02c6f281b0700001043809b108215532229003c40084e0120140104b1c7168b39640520a24d9e88000ce0106d0a4eec20800,
0x3d0034104533904cc2c32308e0000980c022c3cc808f10e000984062ea5dc2c06101611ce633f05211c003ff8887c1e284440a1f83d074310699fabf61020001404434c59a1e43b088000503b37800f8010e30e00060f116,
0xdaedc340570660003a8e922c11c0c82b058ffe221a73e0cd5e28540fe119029a50f41d01c83b39811c000818b47c0ec11a80005a0115d0da0bc2380232a030040523d411c0018b31811c2b871460258439957760a013966,
0x7ea699fb0380000e0550a307a0cc2091608effe2232c054f74259f134ef702a1a5072fb0d33eb0c25d0198008b4f04238000023a43a8410001043804700201a0f11683f08071c5a8427604d88410a756400f100a008b2033,
0xa40012418d01e1a01b891244178d382504078cae0310d00019a85e0b469cb58250c21983392c45423c340003c11a01b9e22440942f1a70a40020cc1b07a0011585e0b469d140250406961ac342acbb4098966129222c85c,
0x1120001003934e6982e8880006961a86f868698ae02d10e0002f05d45869a2cbf67ea1c00005204869c2f12266a0dc290007a9079eac1f835070340003166317308407a0e029068146cd42f1a70406961a86f868698ae02d,
0x450080f10910a4018b280f00a0347f87012a67cd209d0a4001bc36f1762fd22070000920b5c5c0cc8b4290007ff04e2241584f05e13068316b984203d070148449e0146245241f50e069c1c0001106961a86f868698aa02d,
0xda8b5130651160022e30345a194458000e00040345a3a4740a70203c45945480533e228003068b8c0c01a2d8b4e28380001d211e2d1e03a428c0b0520da8b51607d0ca1c83f86e2f4700290007708ade39130bc168e814e,
0x218081db9650a63fd2388a0003a62d1e03a4ee1e391339e178e814e0407884898b8b863c01008218649270a213e8e92638a0e00002908410a3c65000214622c3800108f258450520001c1830470061c00008b003168e9016
]
private def tok_15 : List Nat := [
0x8b45740e82f114ce4428753562280005e0b41492416b0ccf2584238114000550a34841480005239e1300e800036074238e9108214ee01b0001c042085317170c78020272584501a038770380003a4ee1e39133a0058a7003,
0x11c1482f49667200842aee03a000d58854561302f05a4502544685f45a198471570042401b1c32c61ec0617f34601447000794bfc8609000002d1c16306ce15dd90c11c0000f2e20f62340022645a19846000764c180b003,
0xbe1704682e2cc40907a4341c3343b80045a2303b8638d0234bd02e016030b31283000243b8004902299c8848b8c0d1686311c0002605a2d619916b080b91651c1024942280008a00201a2d1d2770f1c8981d02c088ae82f,
0x9a1319cae0108214010f103a0000180160c1e4001d2770f1c89816006574470060c68ac264473c01dc31800108214789ab0052583185f0b61e4e0ae20680b8b216601a18c0022d44c18c318004561302f05a8af12e26877,
0xce42f05a383194cb07901e0d16b879000230429ab76e0bc2507084307a10070000ce42605e0b5084a742083c9203802f0f204431c59118000d91960cc8e1e487900004c861637940d83180003b1143cc5a0c628cf0447,
0xfe1b83e8723805e83800003aee0380031467820008e6722143abb783c12a1042103a0002605e804148470008b40680e0e9108214ee08c000749dc3c702c00cae8700aa1596d04a0a70861041e0f2210c78450260b971070,
0x49d288038006e4e04768f617e93848800356f25dd09521603d7b3727020805fbcb120000c62fb00422c003b97900097798b31a03c8686f05ef24394530de002341e205c598e50110de184be86f00022c420e90da8b516065,
0x7022b45d8bf488244004683c4094171ce2cc1c42b80d02314ccb19532e5f58cb230041844eaee788254813176e4e04878ad21a9344800031e1140398b026044170022c6788c90a247419830890068590079890e22447790c,
0x1d2574369168430820f24811601e228550ad11d6d0710de1782d0912f5194778660c2658c090b20492803800772f200118b31b1a00790d30f14dd310f0de0003785e0b401c4802205e2443199632e6008586679201c00372,
0xaa0012445c31e1140982e2c67881a0a9474138328550e215c493722323d9274a209c000493a520e3d86d9fd1240004f8d318c791aa29a170248003a5494354480006e44647b0f749c1bc000ea76ef1884a4e49827c2a800,
0x9c001b93811762fc56aa340a0d9041081b42dd273940c0165710450001c00388410a3c4d59dc0040be4b055491170c784509c04c170032c67888b3b70682a43885747467c328926e43b47b0f749c01c0000183c45a10421,
0x234574369168000be010451082143a89b33e3c4030050045964b02067e7a01b007000114270ef0c6eec1b0700aa654c780211e55c0a3230bc1751f0450008b1848062c62340587d5c8b6c3d87000003031863000bed77802,
0x1ac0bd4bc68070001dc3c76721782d04177609ce086703a0181c01d000075848520ac0740000c2187dde5041000eecc002700a708128202ca0e0003bb36409c339c103a0020e8381c606c461d202c074038aa146104f010a,
0xe00806fbcb208841090b2070001168650fa1c96a9c00820004599531e0081c0aa146c8c8d08102a058b300d2ca081e59e82084384b37a33223c1c00032e920c69802b4194308381de42c48038000e047810d494e95e48bd,
0x7ab0811622d0b41943e97a0680004598d02203cf50410c6cf41a1652b808c17166068000394530c6001eebde08a000b015a2c60b8208007760a01391b070019ea41e7aa05a1015d2cc8b02d04115428d919f023401417965,
0x4628c470523e11120001e0000d0033d483c235eac2004408ca71f00ee574118004901e4450530680000e9167bf0841c013018115ee03415428c8d0812c605813b3c0bc1699f820052594f596612c0398b01d0000d1ea41e,
0x3c000420851e208c003ff8271119a03703c000013dc7ba115ef84d0986f40e8001d27600e81904808609c4434e7c01b85e2440640001d0be1700f1160da1e80b1887ff111fa9a67ec074003b878e44d9c84c0bc07a1087b,
0x726941c0000680ac161d934e2202f1a54561501c000088764441a586b0d0ae02d236698d385c04aeecb28130680000c847054ffe09c4434e1802f05d34c0a1fb3f53100783d0717768b0d28130b2fb0c3beb0320008981e,
0xf6f25bfb3b0cc36c509406ca3cd4328c17c0cc001e2080298471ab0320001980703a08c748198b4ffe09c440700d0151a70c0174d33f6072fd4d29880e201c0003405869c2f3352440dc1a0000700a8d385e0ba8acd3054,
0x7920cc0018d01e8e1e48662f66b05089d3320dc002e50670820f18d01603c0a238792198f605376e268533860690f81b89d3324448424b068000c843b2050f54639d16e0dc00167204049bd99913a0d000228134669dba38,
0x2ba0bc0c83382813028c16446b000c8008430091985e0b42380ea4206617c4680631a02d1c17a7921981980006608014966022034b2806024634c02380ccf241980038409c1a0130180441bc1e8408a01989a2f666833238,
0x66000f12ee14c0c8003ff889054f01f078b05dee8260549a5ee1a73e2f54553d43186340580f20c18de48322b60501985e10012d1b0580a8284cc1ac04c001838580a86141980003cee1e39131c6f04f81d867300011016,
0x82001260372d81851f24a1423545e8f207000086107546a545f8370000cc030550684a0cd90d01ef24318340002985099a76e8a4f710d0e2184143c947a7b0e38637d6fb5f73f07e491d23107068000c618d01e43431bc9,
0x1147010d19e92d271071b43657194508a0012603708a05007bbc300080148612ca7308785749a114002db0af1a526ae44964202280008218c328720fa034b61c62cc0dc100286caef0870410000e07010d496938b9907,
0x8e1c41ba4e94411c0001401eef0b28200e00016dae30e209d1e84712c184f4a3e14211c0019b14c285dba290e21851e89608e030b19a104e438e3bcb04017c001802fa01423800318104228720fa4c0e3057040545de041,
0xa8164e32e22a208087afa7982981c0006040e02e90d2e05cc0881100022c0305533629850bb74521c43085d0ec8f4ba2e200a1f5722240162a84b1a10820001a0aa0820182a85f0e011c318720fa014e33bc0400d0002db,
0x7620e00003702843407a4c2ca0817d0a677a1d9250d517a3c81b800774b6d720710ec8f51f0961427a413ae338e0dc1024749928869b8206e000198aa070c08088600c6194393eb2d88f4e33ed06efb923bf07e404400058,
0xfab90058142f618515227154259de020052595e19667883f41a000772489e40020640d02081100c11c1c037154f25dd10d022000318720fafae04a3d38cfb6053ee816fc2063f27e70341c0380004544b847001021fa40e,
0x778441260387031a45f8e10f6a5ddb8a6082000860db1aad6d250710c27b01c0005b61ed720135c60a0b300d024591de02006e000f1032142008c900901aef0b20200640017d88b09c0080305533629850bb70e21b03dae2,
0x902982d3b71221ed7210b4980e019800064104010450161c007814026ef0c00200521849d8710d8ed98b096066f25c090b0640016d86c0f6b90098155c65ccc002808a184b338120492924a431961140003701e590103cb,
0xca1f49806e01a1ed7146500c6000a992142f30841114963bc8e91415a03400032154f25dd106216a55c08ad17e92c190000643bdc08f015a2c9b928552a0dc5b9066c8d6c3d8320000c8030330821c16dae40f60c8001e2,
0x2104152483300089182096064002033b70b0299debcc00c04c8416c72c185248bd17c931c110b04e0016dae40d8018098fa5c6160139c402a0017d88b0040182a8de2f28905300b0282a9db9a10e2259180140000d019063
]
private def tok_16 : List Nat := [
0x48ce05dbae22f83288686c0c290d2299220a09c001652c8018013020a81616b83200009c3886c4600cc2c224064258033bd2ec29850afa44e184be83422042dc1027000d91260da1ece581a0005c45f0309a9302be8533cc,
0x7f15454811000cd11985205e074d580f0003a40c91604c38de09f03b10001142102d0083695d05e0440685e0fe2002401402a02c0783204009c779317022a9c10e01c2d900680004e2a9e4a36448418858a61421542a058,
0x748f00110ae05002ad630c08037bcb1ef289b88db022000b9991018050002e400c04cc8ae306c7a01001113e92d270da1b23e4a2811000d91260da2223755081100007871bc101f114089e008111c2604d5c003c0001d,
0x5fa074922360ae0640019f0125980882f3c0cd8148190000447681503a0a414396796b8483b636c238008800232dc458815000050e91e1136044082d630c08037bcb1ef289b88db0220000e829050f2d708f7944e5883814,
0x4c0783624b49c910660260002a8548b903a1891b057064000cf8092cc098768ef6e4a55428290502ade5ae15222d4838b04de09c000143a47800f24b49c364838da198b84a28260003de513726e236c0f0000322a8548b9,
0x22c1e83883233e0240a81d7ba38de09660520a24dbcb8000bc7bc0272c0643d8266c6d906d00f0003508325d5c84201300003209c0c8000292883607b1b433122814000748f03ff800085e0c022cc098768156e43bc0a800,
0x22001de0200525900519d1368d850c893dcb4c0c800032024b382902326cf302f0220018a3bc268184100290ae714b200a5a66744db3e6642840c8003c07701082f3c226cc880b0180297196406c080f4015000bc9db80f,
0x48e34c0f00001e00c00bb802a1f83d2e04806e82640203600008bdd030044001e0036ffc0880002a075ee8e3023116239f10400a4b216701d21c0c80e000900388110f6064049670520a24dbcb3cc3dc17b9604cd8db20da,
0x1e00c00c6001c0380019f03600ddc01b00067dde0030031801280e036000e91e0214ffe00021044284548163b80bc0dc960806e8503c03781202807a0e215c3b01e33e00c0081502a0000481e60a014b21860403d9c124c,
0xae160e40140000380b04233e0fc049162ce0a64dbcb8003de013964803ec3885702806c77a8516e2d52e80e000ba07a8ec15ea100d80001c03c04967052ce99c05001c000cfb1418413c07800036024b3829936ce8f3030,
0x72c0788302618832ddd298136030003636c83680f00003c3de513961b40993101b000b81708580181884d98e0360787b8f37200300038270036c6924703c00076201036000cf8038c0ee17e11a040590051a113645c31071,
0xf81f8e580c0000380a0092ce0a41449b8000300b01b0a81602c8062a6b9c0982e5c40180000600a61c030000c46cc4d8353d006c001e605c0bc0601b0a01291180c000edd178c209e06c0042a8048c9198710181ec0d8ed,
0xca1c87b857804405cab964ba3140980033ec50018657700300001503af74718061542a43123446c15c0300000c0300496705326e0000e8041e17005109e8bc030004648cc3d00e00067c0a0030851818a3bc032ee030829,
0xd4030000650fa8dd7006e028002358130280a4e91e002cffc098003e2ce9e5bff0c61943e8f702c01517ae07805402b86e8ca0500001467004c250130000e8149d2214101968a10e41f4358140007bd9d3cb670ffe00063,
0x2638d0180c1542a40a01d8d6058318650e40551700900a0404e99300a0022aa338e6058000650fa125700570f41b8c046502a000e910a028001ffbdd3c004c00203018024b381303b09ce91e002c770179e11360502923b,
0x1083a62d3ff8271120ab2c46705c25887830080030001e267d8a00f004f70018011d2c780301c076ffe2208700c000033dd052068b3ae7010064338644640382b97200c000ef88c7fe0180000d108214118027b909808806,
0xc008010001c611815c138886a00700a000008420e98b4ffe09c440888cc071a810e0f0010001e267c013dc0023a5ee81a5e8b9c128202c8028c709b22e890298590b072001000778018160060002804603e010001de006,
0x8d02984a0ae8d8548e98b4ffe221a50880381e1a8018000010851d3169ffc1388905425a3382f060030460560b0d43bc0e8150d31a50720080004410e07c1e06d3500180000a004060153ff827110f7a3307621c01000,
0xf41f83a0590a8660c40010000280345a0300680e0030080047498c108024f3167052004003ff8271120abdd0968ce0bbdc83008c030e900c0005522401a0280600c000214530e946d1682b0570b2ffe09a3308669c1500d,
0xb6150d31427ecfd4008002b81101882d3506982e0030002320ebff8271120ac27802f160bc264d21a0118891100f5159a511d0d4c6c3420c551e48310040000400c004004428e98b4ffe09c44096019198460560b0d4336,
0x4830d01202531a198ae165016418bd831210049c31ac14200c000021c606a129db466008003ff827111198630e4facd2bec0040000080203a08c74c5a7ff04e2241578b05d34bd5110f50d2c3586800c2302b0586a0d385c,
0x44e89f14228bfd7fd03e2181710420c43007148014008020062322d01d1d208c008007ff04e2241584ef160bc264d208dea8887a86943987286a1a4d3852
]

private def toks : List Nat := tok_0 ++ tok_1 ++ tok_2 ++ tok_3 ++ tok_4 ++ tok_5 ++ tok_6 ++ tok_7 ++ tok_8 ++ tok_9 ++ tok_10 ++ tok_11 ++ tok_12 ++ tok_13 ++ tok_14 ++ tok_15 ++ tok_16

private def cmask : Nat := 0xf000000000000000000000000000000001ffa1b5a195a035200001b7a1b5a1df703120000c512000000000000000000011f7b1b5adf1a1b5200001b5a1b5a158bf7fff73e00000000000000200000000000000000000000000003808240000000e4006b63080427dc7ffebe7a884a7fff00ffff0de823f7d88ebef800407cfd08ebe012b5bfbff00ebe00685a7bf300fff0c18d6793b00000000000000000000000000000864b02a503d400000000400000100400040e26df000e316d4ffffffffff7efffffdffffea16d5fffffffffffe3ffe6f3000eb56d5fffe7000ffffd5ffff73480846d5cbfff0001cefffcbfff00014afefcb7df0000184400000000a80000a606000007f21006002090002520004608200003f0000200000009010000e600000003ba3eceffbe0669bb00000000000000a0914300020000ffffffffffffffde7bffffe16baaffffffffffffffedfffbdfffffff609763400e14c5

end OMA.R45L

set_option maxRecDepth 2000000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R2_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro a hF hC
  refine OMA.R45L.refute_of_checkCNF hF hC 11 11 2047 63 2350 50 OMA.R45L.cmask OMA.R45L.toks ?_
  decide +kernel
