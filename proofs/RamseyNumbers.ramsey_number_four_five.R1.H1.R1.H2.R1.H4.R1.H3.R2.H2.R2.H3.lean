import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H3_R2_H2_R2

-- Step RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H2.R1.H4.R1.H3.R2.H2.R2.H3

/-! Kernel-checked linear resolution refutations for weight-four first columns 210 and 216,
reusing the Apache-2.0 resolution checker and orbit symmetry framework from the parent reduction. -/

namespace OMA.R45W_H3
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
private theorem resStep_sound {a : Nat → Bool} {c1 c2 c3 : Nat × Nat}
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
private theorem runSteps_sound {a : Nat → Bool} {bits mask perChunkM1 : Nat} :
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
private def HasClique (n mask : Nat) (rows : Fin n → Fin 16 → Bool) : Prop :=
  ∃ (c : Bool) (s : Finset (Fin n)) (t : Finset (Fin 16)),
    s.card + t.card = (if c then 4 else 5) ∧
    (∀ i ∈ s, ∀ j ∈ s, i < j → edgeBit mask i.val j.val = c) ∧
    (∀ i ∈ t, ∀ j ∈ t, i < j → edgeBit g16Mask i.val j.val = c) ∧
    ∀ i ∈ s, ∀ j ∈ t, rows i j = c
private def cliquesAux (mask : Nat) (c : Bool) : Nat → Nat → Nat → List Nat → List (List Nat)
  | 0, _, _, acc => [acc.reverse]
  | _ + 1, 0, _, _ => []
  | k + 1, rem + 1, start, acc =>
    let withStart :=
      if acc.all (fun prev => edgeBit mask prev start == c) then
        cliquesAux mask c k rem (start + 1) (start :: acc)
      else []
    withStart ++ cliquesAux mask c (k + 1) rem (start + 1) acc
private lemma cliquesAux_spec (mask : Nat) (c : Bool) :
    ∀ (rem k start : Nat) (acc : List Nat),
      (∀ x ∈ acc, x < start) →
      acc.Pairwise (· > ·) →
      (∀ a ∈ acc, ∀ b ∈ acc, a < b → edgeBit mask a b = c) →
      ∀ L ∈ cliquesAux mask c k rem start acc,
        L.length = acc.length + k ∧
        L.Pairwise (· < ·) ∧
        (∀ x ∈ L, x < start + rem) ∧
        (∀ a ∈ L, ∀ b ∈ L, a < b → edgeBit mask a b = c)
  | rem, 0, start, acc, hlt, hpw, hedge, L, hL => by
    simp only [cliquesAux, List.mem_singleton] at hL
    subst hL
    refine ⟨by simp, ?_, ?_, ?_⟩
    · exact List.pairwise_reverse.mpr (hpw.imp (fun h => h))
    · intro x hx
      rw [List.mem_reverse] at hx
      exact Nat.lt_of_lt_of_le (hlt x hx) (Nat.le_add_right _ _)
    · intro a ha b hb hab
      rw [List.mem_reverse] at ha hb
      exact hedge a ha b hb hab
  | 0, k + 1, start, acc, _, _, _, L, hL => by
    simp [cliquesAux] at hL
  | rem + 1, k + 1, start, acc, hlt, hpw, hedge, L, hL => by
    unfold cliquesAux at hL
    rw [List.mem_append] at hL
    rcases hL with hL1 | hL2
    · split at hL1
      · rename_i hall
        have hall' : ∀ prev ∈ acc, edgeBit mask prev start = c := by
          intro prev hp
          exact beq_iff_eq.mp (List.all_eq_true.mp hall prev hp)
        have hlt' : ∀ x ∈ start :: acc, x < start + 1 := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · omega
          · exact Nat.lt_trans (hlt x hx') (Nat.lt_succ_self _)
        have hpw' : (start :: acc).Pairwise (· > ·) :=
          List.pairwise_cons.mpr ⟨fun x hx => hlt x hx, hpw⟩
        have hedge' : ∀ a ∈ start :: acc, ∀ b ∈ start :: acc, a < b → edgeBit mask a b = c := by
          intro a ha b hb hab
          rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
          · omega
          · have := hlt b hb'; omega
          · exact hall' a ha'
          · exact hedge a ha' b hb' hab
        have hres := cliquesAux_spec mask c rem k (start + 1) (start :: acc) hlt' hpw' hedge' L hL1
        refine ⟨by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hres.1,
                hres.2.1, ?_, hres.2.2.2⟩
        intro x hx
        have := hres.2.2.1 x hx
        omega
      · cases hL1
    · have hlt' : ∀ x ∈ acc, x < start + 1 := fun x hx => Nat.lt_trans (hlt x hx) (Nat.lt_succ_self _)
      have hres := cliquesAux_spec mask c rem (k + 1) (start + 1) acc hlt' hpw hedge L hL2
      refine ⟨hres.1, hres.2.1, ?_, hres.2.2.2⟩
      intro x hx
      have := hres.2.2.1 x hx
      omega
private def rowBits (i : Nat) : List Nat → Nat
  | [] => 0
  | j :: js => Nat.lor (bit (i * 16 + j)) (rowBits i js)
private def crossBits : List Nat → List Nat → Nat
  | [], _ => 0
  | i :: is, T => Nat.lor (rowBits i T) (crossBits is T)
private lemma testBit_rowBits (i : Nat) (T : List Nat) (w : Nat) :
    (rowBits i T).testBit w = true ↔ ∃ j ∈ T, i * 16 + j = w := by
  induction T with
  | nil => simp [rowBits]
  | cons j js ih =>
    simp [rowBits, Nat.testBit_or, testBit_bit, ih]
private lemma testBit_crossBits (S T : List Nat) (w : Nat) :
    (crossBits S T).testBit w = true ↔ ∃ i ∈ S, ∃ j ∈ T, i * 16 + j = w := by
  induction S with
  | nil => simp [crossBits]
  | cons i is ih =>
    simp [crossBits, Nat.testBit_or, testBit_rowBits, ih]
private def ramseyColorClauses (n mask : Nat) (c : Bool) (sizes : List (Nat × Nat)) : List (Nat × Nat) :=
  sizes.flatMap fun (sl, tl) =>
    let ss := cliquesAux mask c sl n 0 []
    let ts := cliquesAux g16Mask c tl 16 0 []
    ss.flatMap fun S =>
      ts.map fun T =>
        let bits := crossBits S T
        if c then (0, bits) else (bits, 0)
private def ramseyClauses (n mask : Nat) : List (Nat × Nat) :=
  ramseyColorClauses n mask true [(1, 3), (2, 2), (3, 1)] ++
  ramseyColorClauses n mask false [(1, 4), (2, 3), (3, 2), (4, 1)]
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
private lemma ramseyColorClauses_sound {n mask : Nat} {rows : Fin n → Fin 16 → Bool}
    {a : Nat → Bool} (ha : ∀ (i : Fin n) (j : Fin 16), a (i.val * 16 + j.val) = rows i j)
    (hNo : ¬ HasClique n mask rows) (c : Bool) (sizes : List (Nat × Nat))
    (hsizes : ∀ p ∈ sizes, p.1 + p.2 = if c then 4 else 5) :
    ∀ cl ∈ ramseyColorClauses n mask c sizes, validCl a cl ∧ allBitsBelow (n * 16) cl := by
  intro cl hcl
  unfold ramseyColorClauses at hcl
  rw [List.mem_flatMap] at hcl
  rcases hcl with ⟨⟨sl, tl⟩, hst, hcl1⟩
  rw [List.mem_flatMap] at hcl1
  rcases hcl1 with ⟨S, hS, hcl2⟩
  rw [List.mem_map] at hcl2
  rcases hcl2 with ⟨T, hT, rfl⟩
  have hSspec := cliquesAux_spec mask c n sl 0 [] (by simp) (by simp) (by simp) S hS
  have hTspec := cliquesAux_spec g16Mask c 16 tl 0 [] (by simp) (by simp) (by simp) T hT
  have hSlt : ∀ x ∈ S, x < n := by simpa using hSspec.2.2.1
  have hTlt : ∀ x ∈ T, x < 16 := by simpa using hTspec.2.2.1
  obtain ⟨s, hscard, hsmem⟩ := list_to_finset_fin hSspec.2.1 hSlt
  obtain ⟨t, htcard, htmem⟩ := list_to_finset_fin hTspec.2.1 hTlt
  have hcard : s.card + t.card = if c then 4 else 5 := by
    rw [hscard, htcard, hSspec.1, hTspec.1]
    simpa using hsizes (sl, tl) hst
  have hsEdge : ∀ i ∈ s, ∀ j ∈ s, i < j → edgeBit mask i.val j.val = c := by
    intro i hi j hj hij
    exact hSspec.2.2.2 i.val ((hsmem i).mp hi) j.val ((hsmem j).mp hj) hij
  have htEdge : ∀ i ∈ t, ∀ j ∈ t, i < j → edgeBit g16Mask i.val j.val = c := by
    intro i hi j hj hij
    exact hTspec.2.2.2 i.val ((htmem i).mp hi) j.val ((htmem j).mp hj) hij
  have hNotAll : ¬ (∀ i ∈ s, ∀ j ∈ t, rows i j = c) := fun hcross =>
    hNo ⟨c, s, t, hcard, hsEdge, htEdge, hcross⟩
  push Not at hNotAll
  obtain ⟨i, hi, j, hj, hne⟩ := hNotAll
  have hbit : (crossBits S T).testBit (i.val * 16 + j.val) = true :=
    (testBit_crossBits S T _).mpr ⟨i.val, (hsmem i).mp hi, j.val, (htmem j).mp hj, rfl⟩
  have hbelow : ∀ v, (crossBits S T).testBit v = true → v < n * 16 := by
    intro v hv
    obtain ⟨x, hx, y, hy, rfl⟩ := (testBit_crossBits S T v).mp hv
    have hx' := hSlt x hx
    have hy' := hTlt y hy
    omega
  cases c
  · refine ⟨⟨by simp, ⟨i.val * 16 + j.val, Or.inl ⟨hbit, ?_⟩⟩⟩, ?_⟩
    · rw [ha i j]
      cases h : rows i j
      · exact (hne h).elim
      · rfl
    · intro v hv
      rcases hv with h1 | h2
      · exact hbelow v h1
      · simp at h2
  · refine ⟨⟨by simp, ⟨i.val * 16 + j.val, Or.inr ⟨hbit, ?_⟩⟩⟩, ?_⟩
    · rw [ha i j]
      cases h : rows i j
      · rfl
      · exact (hne h).elim
    · intro v hv
      rcases hv with h1 | h2
      · simp at h1
      · exact hbelow v h2
private lemma ramseyClauses_sound {n mask : Nat} {rows : Fin n → Fin 16 → Bool}
    {a : Nat → Bool} (ha : ∀ (i : Fin n) (j : Fin 16), a (i.val * 16 + j.val) = rows i j)
    (hNo : ¬ HasClique n mask rows) :
    ∀ cl ∈ ramseyClauses n mask, validCl a cl ∧ allBitsBelow (n * 16) cl := by
  intro cl hcl
  unfold ramseyClauses at hcl
  rw [List.mem_append] at hcl
  rcases hcl with h1 | h2
  · exact ramseyColorClauses_sound ha hNo true _ (by decide) cl h1
  · exact ramseyColorClauses_sound ha hNo false _ (by decide) cl h2
private def IsAuto (n mask : Nat) (p : Fin n → Fin n) : Prop :=
  Function.Injective p ∧
  ∀ i j : Fin n, i ≠ j → symEdge mask (p i).val (p j).val = symEdge mask i.val j.val
private lemma isAuto_id (n mask : Nat) : IsAuto n mask id :=
  ⟨Function.injective_id, fun _ _ _ => rfl⟩
private lemma isAuto_comp {n mask : Nat} {p q : Fin n → Fin n}
    (hp : IsAuto n mask p) (hq : IsAuto n mask q) : IsAuto n mask (p ∘ q) :=
  ⟨hp.1.comp hq.1, fun i j hij => by
    show symEdge mask (p (q i)).val (p (q j)).val = symEdge mask i.val j.val
    rw [hp.2 (q i) (q j) (fun h => hij (hq.1 h)), hq.2 i j hij]⟩
private lemma hasClique_of_auto {n mask : Nat} {rows : Fin n → Fin 16 → Bool}
    {al : Fin n → Fin n} {ag : Fin 16 → Fin 16}
    (hal : IsAuto n mask al) (hag : IsAuto 16 g16Mask ag)
    (h : HasClique n mask (fun i j => rows (al i) (ag j))) :
    HasClique n mask rows := by
  classical
  obtain ⟨c, s, t, hcard, hs, ht, hcross⟩ := h
  refine ⟨c, s.image al, t.image ag, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hal.1, Finset.card_image_of_injective _ hag.1]
    exact hcard
  · intro x hx y hy hxy
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
    have hne : i ≠ j := fun heq => by subst heq; exact lt_irrefl _ hxy
    have h1 : edgeBit mask (al i).val (al j).val = symEdge mask (al i).val (al j).val := by
      simp [symEdge, show (al i).val < (al j).val from hxy]
    rw [h1, hal.2 i j hne]
    rcases lt_or_gt_of_ne hne with hij | hji
    · simpa [symEdge, show i.val < j.val from hij] using hs i hi j hj hij
    · have hnot : ¬ (i.val < j.val) := by omega
      simpa [symEdge, hnot] using hs j hj i hi hji
  · intro x hx y hy hxy
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
    have hne : i ≠ j := fun heq => by subst heq; exact lt_irrefl _ hxy
    have h1 : edgeBit g16Mask (ag i).val (ag j).val = symEdge g16Mask (ag i).val (ag j).val := by
      simp [symEdge, show (ag i).val < (ag j).val from hxy]
    rw [h1, hag.2 i j hne]
    rcases lt_or_gt_of_ne hne with hij | hji
    · simpa [symEdge, show i.val < j.val from hij] using ht i hi j hj hij
    · have hnot : ¬ (i.val < j.val) := by omega
      simpa [symEdge, hnot] using ht j hj i hi hji
  · intro x hx y hy
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
    exact hcross i hi j hj
private def colOrderNat (n : Nat) : List (Nat × Nat) :=
  (List.range 16).flatMap (fun j => (List.range n).map (fun i => (i, j)))
private lemma mem_colOrderNat {n : Nat} {p : Nat × Nat} (hp : p ∈ colOrderNat n) :
    p.1 < n ∧ p.2 < 16 := by
  unfold colOrderNat at hp
  rw [List.mem_flatMap] at hp
  rcases hp with ⟨j, hj, hp1⟩
  rw [List.mem_map] at hp1
  rcases hp1 with ⟨i, hi, rfl⟩
  exact ⟨List.mem_range.mp hi, List.mem_range.mp hj⟩
private def lexValNat (r : Nat → Nat → Bool) : List (Nat × Nat) → Nat
  | [] => 0
  | (i, j) :: rest => (if r i j then 2 ^ rest.length else 0) + lexValNat r rest
private lemma lexValNat_lt (r : Nat → Nat → Bool) :
    ∀ L : List (Nat × Nat), lexValNat r L < 2 ^ L.length
  | [] => by simp [lexValNat]
  | (i, j) :: rest => by
    have ih := lexValNat_lt r rest
    simp only [lexValNat, List.length_cons, pow_succ']
    cases r i j <;> simp <;> omega
private lemma lexValNat_head_ge {r1 r2 : Nat → Nat → Bool} {i j : Nat} {rest : List (Nat × Nat)}
    (hge : lexValNat r2 ((i, j) :: rest) ≤ lexValNat r1 ((i, j) :: rest)) :
    r2 i j = true → r1 i j = true := by
  intro hr2
  have h1 := lexValNat_lt r1 rest
  cases hr1 : r1 i j
  · simp [lexValNat, hr1, hr2] at hge
    omega
  · rfl
private lemma lexValNat_tail_ge {r1 r2 : Nat → Nat → Bool} {i j : Nat} {rest : List (Nat × Nat)}
    (hge : lexValNat r2 ((i, j) :: rest) ≤ lexValNat r1 ((i, j) :: rest))
    (heq : r1 i j = r2 i j) :
    lexValNat r2 rest ≤ lexValNat r1 rest := by
  simp only [lexValNat, heq] at hge
  omega
private def extendRows (n : Nat) (rows : Fin n → Fin 16 → Bool) (i j : Nat) : Bool :=
  if h : i < n ∧ j < 16 then rows ⟨i, h.1⟩ ⟨j, h.2⟩ else false
private lemma exists_lexmax_orbit (n mask : Nat) (rows : Fin n → Fin 16 → Bool) :
    ∃ rows' : Fin n → Fin 16 → Bool,
      (HasClique n mask rows' → HasClique n mask rows) ∧
      ∀ (al : Fin n → Fin n) (ag : Fin 16 → Fin 16),
        IsAuto n mask al → IsAuto 16 g16Mask ag →
        lexValNat (extendRows n (fun i j => rows' (al i) (ag j))) (colOrderNat n) ≤
        lexValNat (extendRows n rows') (colOrderNat n) := by
  classical
  let S : Finset ((Fin n → Fin n) × (Fin 16 → Fin 16)) :=
    Finset.univ.filter (fun p => IsAuto n mask p.1 ∧ IsAuto 16 g16Mask p.2)
  have hne : S.Nonempty := ⟨(id, id), Finset.mem_filter.mpr ⟨Finset.mem_univ _, isAuto_id n mask, isAuto_id 16 g16Mask⟩⟩
  let f : ((Fin n → Fin n) × (Fin 16 → Fin 16)) → Nat :=
    fun p => lexValNat (extendRows n (fun i j => rows (p.1 i) (p.2 j))) (colOrderNat n)
  obtain ⟨⟨al0, ag0⟩, hmem, hmax⟩ := Finset.exists_max_image S f hne
  have hauto0 : IsAuto n mask al0 ∧ IsAuto 16 g16Mask ag0 := (Finset.mem_filter.mp hmem).2
  refine ⟨fun i j => rows (al0 i) (ag0 j), fun hc => hasClique_of_auto hauto0.1 hauto0.2 hc, ?_⟩
  intro al ag hal hag
  have h1 : IsAuto n mask (al0 ∘ al) := isAuto_comp hauto0.1 hal
  have h2 : IsAuto 16 g16Mask (ag0 ∘ ag) := isAuto_comp hauto0.2 hag
  have hmem' : (al0 ∘ al, ag0 ∘ ag) ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩
  exact hmax (al0 ∘ al, ag0 ∘ ag) hmem'
private def getAt (p : List Nat) (i : Nat) : Nat := p.getD i 0
private def checkAuto (n mask : Nat) (p : List Nat) : Bool :=
  (List.range n).all (fun i =>
    decide (getAt p i < n) &&
    (List.range n).all (fun j =>
      if i == j then true
      else decide (getAt p i != getAt p j) && (symEdge mask (getAt p i) (getAt p j) == symEdge mask i j)))
private lemma checkAuto_lt {n mask : Nat} {p : List Nat} (hc : checkAuto n mask p = true)
    {i : Nat} (hi : i < n) : getAt p i < n := by
  unfold checkAuto at hc
  have h1 := List.all_eq_true.mp hc i (List.mem_range.mpr hi)
  rw [Bool.and_eq_true] at h1
  exact of_decide_eq_true h1.1
private lemma checkAuto_isAuto {n mask : Nat} {p : List Nat} (hc : checkAuto n mask p = true) :
    IsAuto n mask (fun i => ⟨getAt p i.val, checkAuto_lt hc i.isLt⟩) := by
  have hpair : ∀ i j : Fin n, i ≠ j →
      getAt p i.val ≠ getAt p j.val ∧
      symEdge mask (getAt p i.val) (getAt p j.val) = symEdge mask i.val j.val := by
    intro i j hij
    unfold checkAuto at hc
    have h1 := List.all_eq_true.mp hc i.val (List.mem_range.mpr i.isLt)
    rw [Bool.and_eq_true] at h1
    have h2 := List.all_eq_true.mp h1.2 j.val (List.mem_range.mpr j.isLt)
    have hne : (i.val == j.val) = false := beq_false_of_ne (fun h => hij (Fin.ext h))
    rw [hne] at h2
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq,
      beq_iff_eq] at h2
    exact h2
  refine ⟨fun i j hij => ?_, fun i j hij => (hpair i j hij).2⟩
  by_contra hne
  exact (hpair i j hne).1 (congrArg Fin.val hij)
private def diffPairsAux (al ag : List Nat) : List (Nat × Nat) → Nat → List (Nat × Nat)
  | [], _ => []
  | (i, j) :: rest, d =>
    match d with
    | 0 => []
    | d' + 1 =>
      let u := i * 16 + j
      let v := getAt al i * 16 + getAt ag j
      if u == v then diffPairsAux al ag rest (d' + 1)
      else (u, v) :: diffPairsAux al ag rest d'
private def symChainClauses : Option Nat → List (Nat × Nat) → Nat → List (Nat × Nat) × Nat
  | _, [], nv => ([], nv)
  | prev, (u, v) :: rest, nv =>
    let pneg := match prev with | none => 0 | some e => bit e
    let cIneq := (bit u, Nat.lor pneg (bit v))
    match rest with
    | [] => ([cIneq], nv)
    | _ :: _ =>
      let e := nv
      let cEq1 := (bit e, Nat.lor (Nat.lor pneg (bit u)) (bit v))
      let cEq2 := (Nat.lor (Nat.lor (bit u) (bit v)) (bit e), pneg)
      let (more, nv') := symChainClauses (some e) rest (nv + 1)
      (cIneq :: cEq1 :: cEq2 :: more, nv')
private def symClausesAux (n : Nat) (autsL autsG : List (List Nat)) :
    List (Nat × Nat × Nat) → Nat → List (Nat × Nat)
  | [], _ => []
  | (ai, gi, d) :: specs, nv =>
    let al := autsL.getD ai []
    let ag := autsG.getD gi []
    let pairs := diffPairsAux al ag (colOrderNat n) d
    let (cls, nv') := symChainClauses none pairs nv
    cls ++ symClausesAux n autsL autsG specs nv'
private lemma validCl_agree {a a' : Nat → Bool} {nv : Nat} {c : Nat × Nat}
    (hv : validCl a c) (hb : allBitsBelow nv c) (hagree : ∀ v < nv, a' v = a v) :
    validCl a' c := by
  refine ⟨hv.1, ?_⟩
  obtain ⟨v, hw⟩ := hv.2
  refine ⟨v, ?_⟩
  rcases hw with ⟨hp, ha⟩ | ⟨hn, ha⟩
  · left; exact ⟨hp, by rw [hagree v (hb v (Or.inl hp)), ha]⟩
  · right; exact ⟨hn, by rw [hagree v (hb v (Or.inr hn)), ha]⟩
private lemma land_bit_zero_of_ne {u v : Nat} (hne : u ≠ v) : bit u &&& bit v = 0 := by
  apply Nat.eq_of_testBit_eq
  intro w
  rw [Nat.testBit_and, testBit_bit, testBit_bit, Nat.zero_testBit]
  by_cases hu : u = w
  · subst hu; simp [hne.symm]
  · simp [hu]
private lemma land_bit_lor {x y z : Nat} (h1 : x &&& y = 0) (h2 : x &&& z = 0) :
    x &&& (y ||| z) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro w
  have h1' : (x &&& y).testBit w = false := by rw [h1]; simp
  have h2' : (x &&& z).testBit w = false := by rw [h2]; simp
  rw [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit]
  rw [Nat.testBit_and] at h1' h2'
  revert h1' h2'
  cases x.testBit w <;> cases y.testBit w <;> cases z.testBit w <;> simp
private lemma land_lor_bit {x y z : Nat} (h1 : x &&& z = 0) (h2 : y &&& z = 0) :
    (x ||| y) &&& z = 0 := by
  rw [land_comm_local]
  exact land_bit_lor (by rw [land_comm_local]; exact h1) (by rw [land_comm_local]; exact h2)
private lemma symChainClauses_sound {n : Nat} {al ag : List Nat}
    (hal : ∀ i < n, getAt al i < n) (hag : ∀ j < 16, getAt ag j < 16)
    {r1 r2 : Nat → Nat → Bool} :
    ∀ (L : List (Nat × Nat)) (d : Nat) (prev : Option Nat) (nv : Nat)
      (a : Nat → Bool) (prefOk : Bool),
      n * 16 ≤ nv →
      (∀ (i : Nat) (j : Nat), i < n → j < 16 →
        a (i * 16 + j) = r1 i j ∧ a (getAt al i * 16 + getAt ag j) = r2 i j) →
      (∀ p ∈ L, p.1 < n ∧ p.2 < 16) →
      (prev = none → prefOk = true) →
      (∀ p, prev = some p → p < nv ∧ n * 16 ≤ p ∧ a p = prefOk) →
      (prefOk = true → lexValNat r2 L ≤ lexValNat r1 L) →
      let res := symChainClauses prev (diffPairsAux al ag L d) nv
      nv ≤ res.2 ∧
      ∃ a' : Nat → Bool,
        (∀ v < nv, a' v = a v) ∧
        ∀ cl ∈ res.1, validCl a' cl ∧ allBitsBelow res.2 cl := by
  intro L
  induction L with
  | nil =>
    intro d prev nv a prefOk _ _ _ _ _ _
    simp only [diffPairsAux, symChainClauses]
    exact ⟨le_rfl, a, fun _ _ => rfl, by simp⟩
  | cons ij rest ih =>
    rcases ij with ⟨i, j⟩
    intro d prev nv a prefOk hnv ha hL hnone hsome hlex
    have hij : i < n ∧ j < 16 := hL (i, j) List.mem_cons_self
    have hrest : ∀ p ∈ rest, p.1 < n ∧ p.2 < 16 := fun p hp => hL p (List.mem_cons_of_mem _ hp)
    cases d with
    | zero =>
      simp only [diffPairsAux, symChainClauses]
      exact ⟨le_rfl, a, fun _ _ => rfl, by simp⟩
    | succ d' =>
      simp only [diffPairsAux]
      set u := i * 16 + j
      set v := getAt al i * 16 + getAt ag j
      have hu_lt : u < n * 16 := by have := hij.1; have := hij.2; omega
      have hv_lt : v < n * 16 := by
        have := hal i hij.1; have := hag j hij.2; omega
      have hau : a u = r1 i j := (ha i j hij.1 hij.2).1
      have hav : a v = r2 i j := (ha i j hij.1 hij.2).2
      by_cases huv : u = v
      · simp only [beq_iff_eq, huv, ↓reduceIte]
        have hreq : r1 i j = r2 i j := by rw [← hau, ← hav, huv]
        exact ih (d' + 1) prev nv a prefOk hnv ha hrest hnone hsome
          (fun hp => lexValNat_tail_ge (hlex hp) hreq)
      · have hbeq : (u == v) = false := beq_false_of_ne huv
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        unfold symChainClauses
        set pneg := match prev with | none => 0 | some e => bit e
        set cIneq := (bit u, Nat.lor pneg (bit v))
        have hpneg_lt : ∀ w, pneg.testBit w = true → w < nv := by
          intro w hw
          cases prev with
          | none => simp [pneg] at hw
          | some p =>
            simp only [pneg, testBit_bit, decide_eq_true_eq] at hw
            subst hw; exact (hsome p rfl).1
        have hpneg_u : bit u &&& pneg = 0 := by
          cases prev with
          | none => simp [pneg]
          | some p =>
            have hpge := (hsome p rfl).2.1
            exact land_bit_zero_of_ne (by omega)
        have hcIneq_below : allBitsBelow nv cIneq := by
          intro w hw
          rcases hw with h1 | h2
          · simp only [cIneq, testBit_bit, decide_eq_true_eq] at h1; omega
          · simp only [cIneq, testBit_lor, testBit_bit, Bool.or_eq_true, decide_eq_true_eq] at h2
            rcases h2 with h2a | rfl
            · exact hpneg_lt w h2a
            · omega
        have hcIneq_valid : validCl a cIneq := by
          refine ⟨land_bit_lor hpneg_u (land_bit_zero_of_ne huv), ?_⟩
          cases hpok : prefOk
          · cases prev with
            | none => have := hnone rfl; rw [hpok] at this; cases this
            | some p =>
              refine ⟨p, Or.inr ⟨?_, (hsome p rfl).2.2.trans hpok⟩⟩
              simp [cIneq, pneg, Nat.testBit_or, testBit_bit]
          · have hge := lexValNat_head_ge (hlex hpok)
            cases hrv : a v
            · exact ⟨v, Or.inr ⟨by simp [cIneq, Nat.testBit_or, testBit_bit], hrv⟩⟩
            · have hr2 : r2 i j = true := hav.symm.trans hrv
              have hr1 : r1 i j = true := hge hr2
              exact ⟨u, Or.inl ⟨by simp [cIneq, testBit_bit], hau.trans hr1⟩⟩
        cases htail : diffPairsAux al ag rest d' with
        | nil =>
          dsimp only
          refine ⟨le_rfl, a, fun _ _ => rfl, ?_⟩
          intro cl hcl
          simp only [List.mem_singleton] at hcl
          subst hcl
          exact ⟨hcIneq_valid, hcIneq_below⟩
        | cons hd tl =>
          dsimp only
          set e := nv
          set cEq1 := (bit e, Nat.lor (Nat.lor pneg (bit u)) (bit v))
          set cEq2 := (Nat.lor (Nat.lor (bit u) (bit v)) (bit e), pneg)
          let prefOk' : Bool := prefOk && (a u == a v)
          let a1 : Nat → Bool := fun w => if w = e then prefOk' else a w
          have ha1_lt : ∀ w < nv, a1 w = a w := fun w hw => if_neg (by omega)
          have ha1_e : a1 e = prefOk' := if_pos rfl
          have ha1_rows : ∀ (i' j' : Nat), i' < n → j' < 16 →
              a1 (i' * 16 + j') = r1 i' j' ∧ a1 (getAt al i' * 16 + getAt ag j') = r2 i' j' := by
            intro i' j' hi' hj'
            have h1 : i' * 16 + j' < nv := by omega
            have h2 : getAt al i' * 16 + getAt ag j' < nv := by
              have := hal i' hi'; have := hag j' hj'; omega
            rw [ha1_lt _ h1, ha1_lt _ h2]
            exact ha i' j' hi' hj'
          have hlex' : prefOk' = true → lexValNat r2 rest ≤ lexValNat r1 rest := by
            intro hp'
            simp only [prefOk', Bool.and_eq_true, beq_iff_eq] at hp'
            exact lexValNat_tail_ge (hlex hp'.1) (by rw [← hau, ← hav, hp'.2])
          have hrec := ih d' (some e) (nv + 1) a1 prefOk' (by omega) ha1_rows hrest
            (by intro h; cases h)
            (fun p hp => by
              injection hp with hpe; subst hpe
              exact ⟨Nat.lt_succ_self _, hnv, ha1_e⟩)
            hlex'
          rw [htail] at hrec
          set sub := symChainClauses (some e) (hd :: tl) (nv + 1)
          have hnv_le : nv + 1 ≤ sub.2 := hrec.1
          obtain ⟨a', ha'agree, hsub⟩ := hrec.2
          have ha'_lt : ∀ w < nv, a' w = a w := fun w hw =>
            (ha'agree w (by omega)).trans (ha1_lt w hw)
          have ha'_e : a' e = prefOk' := (ha'agree e (Nat.lt_succ_self _)).trans ha1_e
          have hpneg_e : bit e &&& pneg = 0 := by
            cases prev with
            | none => simp [pneg]
            | some p => exact land_bit_zero_of_ne (by have := (hsome p rfl).1; omega)
          have hpneg_v : bit v &&& pneg = 0 := by
            cases prev with
            | none => simp [pneg]
            | some p => exact land_bit_zero_of_ne (by have := (hsome p rfl).2.1; omega)
          have hcEq1_valid : validCl a' cEq1 := by
            refine ⟨land_bit_lor (land_bit_lor hpneg_e (land_bit_zero_of_ne (by omega)))
                     (land_bit_zero_of_ne (by omega)), ?_⟩
            cases hpok : prefOk
            · cases prev with
              | none => have := hnone rfl; rw [hpok] at this; cases this
              | some p =>
                refine ⟨p, Or.inr ⟨by simp [cEq1, pneg, Nat.testBit_or, testBit_bit],
                  (ha'_lt p (hsome p rfl).1).trans ((hsome p rfl).2.2.trans hpok)⟩⟩
            · cases h1 : a u
              · exact ⟨u, Or.inr ⟨by simp [cEq1, Nat.testBit_or, testBit_bit],
                  (ha'_lt u (by omega)).trans h1⟩⟩
              · cases h2 : a v
                · exact ⟨v, Or.inr ⟨by simp [cEq1, Nat.testBit_or, testBit_bit],
                    (ha'_lt v (by omega)).trans h2⟩⟩
                · exact ⟨e, Or.inl ⟨by simp [cEq1, testBit_bit], by simp [ha'_e, prefOk', hpok, h1, h2]⟩⟩
          have hcEq2_valid : validCl a' cEq2 := by
            refine ⟨land_lor_bit (land_lor_bit hpneg_u hpneg_v) hpneg_e, ?_⟩
            cases hpok : prefOk
            · cases prev with
              | none => have := hnone rfl; rw [hpok] at this; cases this
              | some p =>
                refine ⟨p, Or.inr ⟨by simp [cEq2, pneg, testBit_bit],
                  (ha'_lt p (hsome p rfl).1).trans ((hsome p rfl).2.2.trans hpok)⟩⟩
            · cases h1 : a u
              · cases h2 : a v
                · exact ⟨e, Or.inl ⟨by simp [cEq2, Nat.testBit_or, testBit_bit],
                    by simp [ha'_e, prefOk', hpok, h1, h2]⟩⟩
                · exact ⟨v, Or.inl ⟨by simp [cEq2, Nat.testBit_or, testBit_bit],
                    (ha'_lt v (by omega)).trans h2⟩⟩
              · exact ⟨u, Or.inl ⟨by simp [cEq2, Nat.testBit_or, testBit_bit],
                  (ha'_lt u (by omega)).trans h1⟩⟩
          have hcEq1_below : allBitsBelow sub.2 cEq1 := by
            intro w hw
            rcases hw with h1 | h2
            · simp only [cEq1, testBit_bit, decide_eq_true_eq] at h1; omega
            · simp only [cEq1, testBit_lor, testBit_bit, Bool.or_eq_true, decide_eq_true_eq] at h2
              rcases h2 with (h2a | rfl) | rfl
              · have := hpneg_lt w h2a; omega
              · omega
              · omega
          have hcEq2_below : allBitsBelow sub.2 cEq2 := by
            intro w hw
            rcases hw with h1 | h2
            · simp only [cEq2, testBit_lor, testBit_bit, Bool.or_eq_true, decide_eq_true_eq] at h1
              rcases h1 with (rfl | rfl) | rfl <;> omega
            · have := hpneg_lt w h2; omega
          refine ⟨by omega, a', ha'_lt, ?_⟩
          intro cl hcl
          rcases List.mem_cons.mp hcl with rfl | hcl1
          · exact ⟨validCl_agree hcIneq_valid hcIneq_below ha'_lt,
                   fun w hw => Nat.lt_of_lt_of_le (hcIneq_below w hw) (by omega)⟩
          · rcases List.mem_cons.mp hcl1 with rfl | hcl2
            · exact ⟨hcEq1_valid, hcEq1_below⟩
            · rcases List.mem_cons.mp hcl2 with rfl | hcl3
              · exact ⟨hcEq2_valid, hcEq2_below⟩
              · exact hsub cl hcl3
private lemma symClausesAux_sound {n mask : Nat}
    {rows : Fin n → Fin 16 → Bool}
    (hLex : ∀ (al : Fin n → Fin n) (ag : Fin 16 → Fin 16),
      IsAuto n mask al → IsAuto 16 g16Mask ag →
      lexValNat (extendRows n (fun i j => rows (al i) (ag j))) (colOrderNat n) ≤
      lexValNat (extendRows n rows) (colOrderNat n))
    {autsL autsG : List (List Nat)}
    (hAutsL : autsL.all (checkAuto n mask) = true)
    (hAutsG : autsG.all (checkAuto 16 g16Mask) = true) :
    ∀ (specs : List (Nat × Nat × Nat)) (nv : Nat) (a : Nat → Bool),
      n * 16 ≤ nv →
      (∀ (i : Fin n) (j : Fin 16), a (i.val * 16 + j.val) = rows i j) →
      (∀ sp ∈ specs, sp.1 < autsL.length ∧ sp.2.1 < autsG.length) →
      ∃ a' : Nat → Bool,
        (∀ v < nv, a' v = a v) ∧
        ∀ cl ∈ symClausesAux n autsL autsG specs nv, validCl a' cl := by
  intro specs
  induction specs with
  | nil =>
    intro nv a _ _ _
    exact ⟨a, fun _ _ => rfl, by simp [symClausesAux]⟩
  | cons sp rest ih =>
    rcases sp with ⟨ai, gi, d⟩
    intro nv a hnv ha hsp
    have hbd := hsp (ai, gi, d) List.mem_cons_self
    have hrest : ∀ s ∈ rest, s.1 < autsL.length ∧ s.2.1 < autsG.length :=
      fun s hs => hsp s (List.mem_cons_of_mem _ hs)
    have hal_mem : autsL.getD ai [] ∈ autsL := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hbd.1, Option.getD_some]
      exact List.getElem_mem hbd.1
    have hag_mem : autsG.getD gi [] ∈ autsG := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hbd.2, Option.getD_some]
      exact List.getElem_mem hbd.2
    have hal_chk : checkAuto n mask (autsL.getD ai []) = true :=
      List.all_eq_true.mp hAutsL _ hal_mem
    have hag_chk : checkAuto 16 g16Mask (autsG.getD gi []) = true :=
      List.all_eq_true.mp hAutsG _ hag_mem
    let alFn : Fin n → Fin n := fun i => ⟨getAt (autsL.getD ai []) i.val, checkAuto_lt hal_chk i.isLt⟩
    let agFn : Fin 16 → Fin 16 := fun j => ⟨getAt (autsG.getD gi []) j.val, checkAuto_lt hag_chk j.isLt⟩
    have hlex1 := hLex alFn agFn (checkAuto_isAuto hal_chk) (checkAuto_isAuto hag_chk)
    have ha_ext : ∀ i j, i < n → j < 16 →
        a (i * 16 + j) = extendRows n rows i j ∧
        a (getAt (autsL.getD ai []) i * 16 + getAt (autsG.getD gi []) j) =
          extendRows n (fun i' j' => rows (alFn i') (agFn j')) i j := by
      intro i j hi hj
      constructor
      · simp [extendRows, hi, hj, ha ⟨i, hi⟩ ⟨j, hj⟩]
      · simp only [extendRows, hi, hj, and_self, ↓reduceDIte]
        exact ha (alFn ⟨i, hi⟩) (agFn ⟨j, hj⟩)
    have hchain := symChainClauses_sound
      (fun i hi => checkAuto_lt hal_chk hi)
      (fun j hj => checkAuto_lt hag_chk hj)
      (colOrderNat n) d none nv a true hnv ha_ext
      (fun p hp => mem_colOrderNat hp)
      (fun _ => rfl) (fun p hp => by cases hp) (fun _ => hlex1)
    set res := symChainClauses none (diffPairsAux (autsL.getD ai []) (autsG.getD gi []) (colOrderNat n) d) nv
    have hnv_le : nv ≤ res.2 := hchain.1
    obtain ⟨a1, ha1_agree, hcls1⟩ := hchain.2
    have ha1_rows : ∀ (i : Fin n) (j : Fin 16), a1 (i.val * 16 + j.val) = rows i j := by
      intro i j
      have hlt : i.val * 16 + j.val < nv := by have := i.isLt; have := j.isLt; omega
      rw [ha1_agree _ hlt, ha i j]
    obtain ⟨a2, ha2_agree, hcls2⟩ := ih res.2 a1 (le_trans hnv hnv_le) ha1_rows hrest
    refine ⟨a2, fun v hv => (ha2_agree v (lt_of_lt_of_le hv hnv_le)).trans (ha1_agree v hv), ?_⟩
    intro cl hcl
    unfold symClausesAux at hcl
    rw [List.mem_append] at hcl
    rcases hcl with h1 | h2
    · exact validCl_agree (hcls1 cl h1).1 (hcls1 cl h1).2 ha2_agree
    · exact hcls2 cl h2
private def columnClauses (n col : Nat) : List (Nat × Nat) :=
  (List.finRange n).map fun i =>
    if col.testBit (n - 1 - i.val) then (bit (i.val * 16), 0)
    else (0, bit (i.val * 16))

private lemma columnClauses_sound {n col : Nat} {a : Nat → Bool}
    (ha : ∀ i : Fin n, a (i.val * 16) = col.testBit (n - 1 - i.val)) :
    ∀ cl ∈ columnClauses n col, validCl a cl := by
  intro cl hc
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
  split
  next h =>
    refine ⟨by simp, i.val * 16, Or.inl ⟨by simp [testBit_bit], (ha i).trans h⟩⟩
  next h =>
    refine ⟨by simp, i.val * 16, Or.inr ⟨by simp [testBit_bit], ?_⟩⟩
    simpa [ha i] using Bool.eq_false_iff.mpr h

private def checkColumn (n mask col depth tokBits tokMask perChunkM1 steps chainFuel : Nat)
    (autsL autsG : List (List Nat)) (symSpec : List (Nat × Nat × Nat))
    (rMask sMask : Nat) (chunks : List Nat) : Bool :=
  let rCls := filterMask rMask (ramseyClauses n mask)
  let sCls := filterMask sMask ((symClausesAux n autsL autsG symSpec (n * 16)) ++ columnClauses n col)
  match loadTree depth (rCls ++ sCls) with
  | none => false
  | some t =>
    runSteps tokBits tokMask perChunkM1 t (.mk 0 0 chunks) steps chainFuel
private theorem refute_of_checkColumn (n mask col depth tokBits tokMask perChunkM1 steps chainFuel : Nat)
    (autsL autsG : List (List Nat)) (symSpec : List (Nat × Nat × Nat))
    (rMask sMask : Nat) (chunks : List Nat)
    (hAutsL : autsL.all (checkAuto n mask) = true)
    (hAutsG : autsG.all (checkAuto 16 g16Mask) = true)
    (hSpec : symSpec.all (fun sp => decide (sp.1 < autsL.length) && decide (sp.2.1 < autsG.length)) = true)
    (hCheck : checkColumn n mask col depth tokBits tokMask perChunkM1 steps chainFuel autsL autsG symSpec rMask sMask chunks = true)
    (rows' : Fin n → Fin 16 → Bool)
    (hLex : ∀ (al : Fin n → Fin n) (ag : Fin 16 → Fin 16),
       IsAuto n mask al → IsAuto 16 g16Mask ag →
       lexValNat (extendRows n (fun i j => rows' (al i) (ag j))) (colOrderNat n) ≤
       lexValNat (extendRows n rows') (colOrderNat n))
    (hCol : ∀ i : Fin n, rows' i 0 = col.testBit (n - 1 - i.val)) :
    HasClique n mask rows' := by
  by_contra hNo
  let a0 : Nat → Bool := fun v =>
    if h : v < n * 16 then rows' ⟨v / 16, by omega⟩ ⟨v % 16, by omega⟩ else false
  have ha0 : ∀ (i : Fin n) (j : Fin 16), a0 (i.val * 16 + j.val) = rows' i j := by
    intro i j
    have hlt : i.val * 16 + j.val < n * 16 := by have := i.isLt; have := j.isLt; omega
    simp only [a0, hlt, ↓reduceDIte]
    have hdiv : (i.val * 16 + j.val) / 16 = i.val := by have := j.isLt; omega
    have hmod : (i.val * 16 + j.val) % 16 = j.val := by have := j.isLt; omega
    congr 1 <;> exact Fin.ext (by assumption)
  have hSpec' : ∀ sp ∈ symSpec, sp.1 < autsL.length ∧ sp.2.1 < autsG.length := by
    intro sp hsp
    have h1 := List.all_eq_true.mp hSpec sp hsp
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h1
    exact h1
  obtain ⟨aExt, hAgree, hSym⟩ := symClausesAux_sound hLex hAutsL hAutsG symSpec (n * 16) a0 le_rfl ha0 hSpec'
  have hRam := ramseyClauses_sound ha0 hNo
  have hAllValid : ∀ cl ∈ filterMask rMask (ramseyClauses n mask) ++
      filterMask sMask ((symClausesAux n autsL autsG symSpec (n * 16)) ++ columnClauses n col), validCl aExt cl := by
    intro cl hcl
    rw [List.mem_append] at hcl
    rcases hcl with h1 | h2
    · have hm := mem_filterMask h1
      exact validCl_agree (hRam cl hm).1 (hRam cl hm).2 hAgree
    · rcases List.mem_append.mp (mem_filterMask h2) with hs | hu
      · exact hSym cl hs
      · apply columnClauses_sound (a := aExt) (col := col) _ cl hu
        intro i
        have hi := i.isLt
        have hh := hAgree (i.val * 16) (by omega)
        rw [hh]
        simpa using (ha0 i 0).trans (hCol i)
  unfold checkColumn at hCheck
  dsimp only at hCheck
  cases hload : loadTree depth (filterMask rMask (ramseyClauses n mask) ++
      filterMask sMask ((symClausesAux n autsL autsG symSpec (n * 16)) ++ columnClauses n col)) with
  | none => rw [hload] at hCheck; cases hCheck
  | some t =>
    rw [hload] at hCheck
    exact runSteps_sound steps t _ chainFuel (loadTree_all hAllValid hload) hCheck


private def leftAuts : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6, 7], [0, 7, 6, 5, 4, 3, 2, 1], [1, 0, 7, 6, 5, 4, 3, 2], [1, 2, 3, 4, 5, 6, 7, 0], [2, 1, 0, 7, 6, 5, 4, 3], [2, 3, 4, 5, 6, 7, 0, 1], [3, 2, 1, 0, 7, 6, 5, 4], [3, 4, 5, 6, 7, 0, 1, 2], [4, 3, 2, 1, 0, 7, 6, 5], [4, 5, 6, 7, 0, 1, 2, 3], [5, 4, 3, 2, 1, 0, 7, 6], [5, 6, 7, 0, 1, 2, 3, 4], [6, 5, 4, 3, 2, 1, 0, 7], [6, 7, 0, 1, 2, 3, 4, 5], [7, 0, 1, 2, 3, 4, 5, 6], [7, 6, 5, 4, 3, 2, 1, 0]]

private def rightAuts : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [1, 5, 0, 7, 2, 6, 3, 4, 14, 15, 11, 8, 13, 10, 9, 12], [2, 0, 4, 6, 7, 1, 5, 3, 11, 14, 13, 10, 15, 12, 8, 9], [3, 7, 6, 0, 5, 4, 2, 1, 12, 10, 9, 15, 8, 14, 13, 11], [4, 2, 7, 5, 3, 0, 1, 6, 10, 8, 12, 13, 9, 15, 11, 14], [5, 6, 1, 4, 0, 3, 7, 2, 9, 12, 8, 14, 10, 11, 15, 13], [6, 3, 5, 2, 1, 7, 4, 0, 15, 13, 14, 9, 11, 8, 12, 10], [7, 4, 3, 1, 6, 2, 0, 5, 13, 11, 15, 12, 14, 9, 10, 8]]

private def specs : List (Nat × Nat × Nat) := [(0,1,12), (0,2,12), (0,3,12), (0,4,12), (0,5,12), (0,6,12), (0,7,12), (1,0,12), (1,1,12), (1,2,12), (1,3,12), (1,4,12), (1,5,12), (1,6,12), (1,7,12), (2,0,12), (2,1,12), (2,2,12), (2,3,12), (2,4,12), (2,5,12), (2,6,12), (2,7,12), (3,0,12), (3,1,12), (3,2,12), (3,3,12), (3,4,12), (3,5,12), (3,6,12), (3,7,12), (4,0,12), (4,1,12), (4,2,12), (4,3,12), (4,4,12), (4,5,12), (4,6,12), (4,7,12), (5,0,12), (5,1,12), (5,2,12), (5,3,12), (5,4,12), (5,5,12), (5,6,12), (5,7,12), (6,0,12), (6,1,12), (6,2,12), (6,3,12), (6,4,12), (6,5,12), (6,6,12), (6,7,12), (7,0,12), (7,1,12), (7,2,12), (7,3,12), (7,4,12), (7,5,12), (7,6,12), (7,7,12), (8,0,12), (8,1,12), (8,2,12), (8,3,12), (8,4,12), (8,5,12), (8,6,12), (8,7,12), (9,0,12), (9,1,12), (9,2,12), (9,3,12), (9,4,12), (9,5,12), (9,6,12), (9,7,12), (10,0,12), (10,1,12), (10,2,12), (10,3,12), (10,4,12), (10,5,12), (10,6,12), (10,7,12), (11,0,12), (11,1,12), (11,2,12), (11,3,12), (11,4,12), (11,5,12), (11,6,12), (11,7,12), (12,0,12), (12,1,12), (12,2,12), (12,3,12), (12,4,12), (12,5,12), (12,6,12), (12,7,12), (13,0,12), (13,1,12), (13,2,12), (13,3,12), (13,4,12), (13,5,12), (13,6,12), (13,7,12), (14,0,12), (14,1,12), (14,2,12), (14,3,12), (14,4,12), (14,5,12), (14,6,12), (14,7,12), (15,0,12), (15,1,12), (15,2,12), (15,3,12), (15,4,12), (15,5,12), (15,6,12), (15,7,12)]

private theorem autL_ok : leftAuts.all (checkAuto 8 59186376) = true := by decide +kernel

private theorem autG_ok : rightAuts.all (checkAuto 16 g16Mask) = true := by decide +kernel

private theorem specs_ok : specs.all (fun sp => decide (sp.1 < leftAuts.length) && decide (sp.2.1 < rightAuts.length)) = true := by decide +kernel

private abbrev Rows := Fin 8 → Fin 16 → Bool

private def Maximal (r : Rows) : Prop :=
  ∀ (p : Fin 8 → Fin 8) (q : Fin 16 → Fin 16),
    IsAuto 8 59186376 p → IsAuto 16 g16Mask q →
    lexValNat (extendRows 8 (fun i j => r (p i) (q j))) (colOrderNat 8) ≤
    lexValNat (extendRows 8 r) (colOrderNat 8)

private def firstColumn := (List.range 8).map (fun i => (i, 0))
private def word (c : Fin 8 → Bool) : Nat :=
  lexValNat (fun i _ => c (Fin.ofNat 8 i)) firstColumn

private theorem packedBits : ∀ (a b c d e f g h : Bool) (i : Fin 8),
    (![a,b,c,d,e,f,g,h] : Fin 8 → Bool) i =
      (word ![a,b,c,d,e,f,g,h]).testBit (8 - 1 - i.val) := by decide +kernel

private theorem firstColumnBits (c : Fin 8 → Bool) (i : Fin 8) :
    c i = (word c).testBit (8 - 1 - i.val) := by
  have heq : (![c 0,c 1,c 2,c 3,c 4,c 5,c 6,c 7] : Fin 8 → Bool) = c := by
    funext j
    fin_cases j <;> rfl
  simpa only [heq] using packedBits (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7) i

private def c210_0 : List Nat := [
0x9b8ce50292d6cb17f78ef4001bbc01804252cc03fb3105e69c16a7f00eafcd445f91281b79800661364149a4b1117e44a73b12818d3d8a862afc6cef200117642a06de20015c2bf1adbc00026c05669536ab725888598eef,
0x12bf778032534c939c5f9124b1033316734cd1dd347108ec002b7dde69377800de60140312ade04a7796f2001bc0d3a6d4e60a7780008bb217798290546937a6f500717e44a06de60015bab81b1bd40000925801d3f82d,
0xcedb841482a3496a55bef595c88b3aee20136c372b49ce9b8ed7ee4de3bc948dc5b5571ad5dacb8f722e4dcab5d45ed6a9100006c0c27d4de0e7790008bf22778ef1000a455c9d9522002c26f20560b0d2a3b00a01939a3b,
0xb9f742e8dd2a2f74eea5d5bad75eec278bb2a44004ae0309e81ba7802ca4d5d9d695c0022fc89401bd00008e6840dda0278261bcc000e01ccaed660160289e13d037a480029251d4c3474002ba524752570008bb215366e6,
0xaa159da294284a50004e28b80f93780d52c1cc33a9561401c17a7f52a001843420ba17c45bb28b8002d8a910560b0d2db695eadc6b9a44431724226ddc19bf6d80900fb7f376dc59b9b76e9a6dbdbd2575cbb6f732dc5ce,
0xac2cf486a060fe20111646bff80f22e01c04a56b055f5295785155bab4d781f26f01aaed4b1d6144001fad1ec8157720d5cab4d7a1983e4de034ac2bb8143a873bff7fc28851000d7baf35debad73ae1af03e4de034a0a96,
0x90c22cd6033730c3c32a92000a537a0546bca481b80d682aed498850ac165a1aa406c7b584c5e59a0e80c9a950ea5000307528e5552076610e681b88b682a50000730cca4d4900d5280022ec85de37fb23e043500a4174b2,
0x5a0b939a91000a44018042534caac8a20560b0d2a738bf2265792c00e43503294054692c4533b134d2c54335240353a2930660d13900f52ae55522a51001dc3cb58736228510000e619985295000ae9490660d082dcab9a,
0x281ad4ca930000f41c83b6689e44b80b720a7c4a9396a0a50003334f821c233344f212405a7b526001983310fe8ec00562aff6cac0581b068ec3d87c4418fc5100500c4ab78129522a499eb490542880002b0589cd49000,
0x58a11405a7b52600199b0a10ecd024a7b016031630e43b0b1d5a1310e6e4e2e00052c0f41cb344ea25c4380a71aaa02dbfe000ccd3e08766812423a7b4f202d4b0008c4c202da94666a4c43b340929ec05ac61c876163a9b,
0x6c095e2e80058c390ec2c7538a6c2f86b7144d1a3b96135170002934764a54980005e0b53fbfe0009d81682e34c8ec3ea21673375612242581fe6c8600c2a4c2c0547fd1701e8396689d44b8870140519bb8d58e16c7247c,
0x44cce56c92d95c81652cb721c4057c89e00124a2f8ff26d2526d83595c002494934af17c0012c03206e6e2c70b617c722b258a1cc05b0e53e1862f0008b802d641da53c17d4fb8a268d1e2ea056cb0c8871015f317400492,
0x6fcc350355c0016c2e45afb9372a8bdaeb5b45c004921febc57a90f226451bf55d001176572059b8c35292066cd570004b76ca41480af895c0024936020c4925bc5d00117a2e45d016b20719da53c16c2fb8a53e4d1a389e,
0x6cc94aae0004f80f41cb344fa0284f5c5b5571ad65c7ab84b00c81b9b8ce56385b0be4b4722b251ab1439835016c3d4083b3584e9ad89f720251a3a265b2b487189e001572aee76dc39d771674dc7b928bcb696e46090205,
0xb1e9f5a3d900140504aaf5928b1e6f0fa36e6b1ba44e2495880029e016b194e1d8ac2002af033068ccf0d55fc378730ee1e6c2d89af908ac0001853090b757c003348bb57102b6540d3758712d0ef1faaf0009b8c3503365,
0xc23914fac501760c004dc61a18503561b8b6a82a5c6b58c2ae3839a2f2da5b8fa4a4dfab10009243feb105b0bf605bbc9306a058994db618b199993607676238c71000418924b7b020026e30d10618030d610a8c2ac7039,
0x1179c55834faccc1cc5e0015823883306957e2e30d61616e2e0000c01522e45c000cd238e76dc39d771674dc7b92b105f40b2de2e5c5b5571ad65c7a2f1c40038ab06ccc1ca7d02917005ac853e76a2e0001244c66eac7,
0x1cab162100b02a4297789e0012487f8fcba6dde4983503aa36ea00020c4925b4421fc396225d30000cc1a333612c2c490547157480045eb8b6aae35acb8f1c73b6e140b9d771432ce9b8e8bee4ac40024936020c49219471,
0xfd6ad9ccddb544b030061ac216e2e3340660d199a7cabf60c3339353a1940aa9b13c00043888666e401c89568f1700009e8b84b26e3390b617c96dd28bd58ae2daab8d6b2e3dd4cedb8502e75dc59d371ee4a2f2d87f444,
0x714255a3839666de5bd0901240d4db355bac00238d5cb077540027c0729f5a380a59c3e6b155db07371868950c0e2ab100040b2950347e61c1dec18008e30ca1990cac40003f880673178005b1584361114d9dcdb944f07d,
0x924dc87fdd6000b35130dcac54e006dd5bad60e6e30d40d29654a52ac4002494bb9263fc7e0fe24845221444bac16c2fb8abae0e69ca7d68f4e80512f71aa049983551b758003336f22381ab4761810aeb8009b8c344b860,
0x1ff75c1ca7d015252ae83501b36d46c5f266d1e2f8006669f006c5f926491215d7bae0026e30d1062044b860714255a38396669f1856c81202489880d0cdb1d9bb98d8c0d4ec6c5503b1007ab23af7590320440715aeb000,
0xd8958aeadd6210815bc4dc61a3fc7e12410618030a067151f447092016d1d9bb042703e9cbafda85502a0c5f001295bd10ebac001b1361211754004926be3fd7b2f52483f9bd562000cd2b10d81b3756eb05b0bf60dc5492,
0xa6917a6cc5f2593719c85b0bf749c533412427d998394fa0280c81b51aac81a873502c398780d0cc0ed53b5b27576102a06950d96500fc13c0024955d42d0ca188d8bb00022f8330920d199a7cabea376400dd8e03f636c5,
0x24000c94d896cd6226c20061b1f987077c82000d30ea86a418904a2c80000809026cd8fc002f086841875435bb200186b0a0a8199c4298253760003656c44062f8007fca4c1482a349622d4a7f34c27801929a6562699d8a,
0xb2241881d9294564c90c1a83906c67ec800000c94cd8400c363f30e0ef91c0035d86269323000c8235cd222159b2f26c1a6447914919246cf0d41b9d668137d870900a936b208008bed772280086362a2fe3f8699025dac2,
0x24241881af0b1f646c95938350720d8cfc8e00320d8edb7b706bc31b158fe1a640976b08905896cd62323e41000b365e12486a3aa1a2cab2163f6e0006cb91ac563f20b0d3642cd1aeb0ac4e47b11b6c001a6bb23aac7c35,
0xdba002188d61ae69110acd979b726c33134c88c91924b1c20c9635e86a0dc750e16810d36dc38226ba1b600347f3682a30d8fc85b6d800b4091dab59e06d67d6d8034f29ec05edb000d97231058be406c7434d906b65dc35,
0x258b216300bdbe00166cbb1ae460902c286a00c94d89b113619892cdba404ff4a820e8063f6de01b1a95003c0c2a3d5500bdba00179af6015b780043435bb7483a018fc1523500d5e6bd8056dd0012a1782f220a034052f6,
0x3480d145b6322db780e81e591bd0006f1de87f900b0a9b51e035a35de684998af51064b00639f4f757c1b6f10011866c07d46b3766d066de8003703078c33610b07d8d5374336f10007f900c6adc0002544bc25a35c7a339,
0xc8fb6ec56dd1b436cd3223c810d2c81012050ec7b6f10064a6c4ca8b1041e6c3313fc804964788fc1d37a58e07963d47aaa017904006e06460341b2f651603f7a000dbe41f7a6f1b1c0f2c7a78016b44963316721f778800,
0x65084f7a0006f18ab14e28dba127788540aac3b6e800abec242b05754dbc400356681898986279b4c2c2a6dd0012d1740d73488847d2cd978cc5739a61fe4b247120dbdb6d650e01cd125738000280593d27906fb6c00641
]
private def c210_1 : List Nat := [
0x1aa3547b6dc6f8db1aedda734eb7a1a60920e5671b9dec16109c830ac165d70971273bf44e88d0fa1b4268383e63a933e73827040030d8fcc383bef6000d59a0097c644c319b8bde81582d8579bf1f0dc1b959fbd00030b,
0x6d7bdc0000c01ea1146836dee002542f45e044f7a00094a7047f8fc6da0dc1c3326de4865daf534c0300500f6dca1d469154a61026eb794348601e47d900c3c3b9c1000bd25e0fe1f444c6bb6f5e4bc22243d06c0e005538,
0x5ec3f87d00e51a0d9b836b075be80000a01ea1d4683a06cdb9b80fedf20037b80ddba3fc7e123249b787d36c6dc0df7c000950bd0898fe1f4ded7903607002946a8fdbbb74006f41fe4937baf55eca0c7f0fa01ca341b040,
0x2414e006af2a73b7805014a744977d836070d5947b4012e24c9838bdf9bf42c2130c11ea3c8426a2950c918e344685f53ea0010920e19232400186b0b0b7bf4006f69be84c2cc78df8001b836b075bec000ff2464937caf5,
0x59b2ec6b8fe1f44836e83d073bd9bf2876d6161099130140d81c2a559ca3547b6a1f2038058fcdbcbe89281488b2acdc9928f920cc705b0b3499d71582b291e0d1c1001bdc06ededba3ff6e800df1bea542f4de844c7f0fa,
0xdf1116220f9454b39a8a23124d599b247454000dcace59e3db7c0005ed2f8903799a26e77b800de83fdf528d0680d81aef650a1800638a5064b19cb36125b740000f01cbd578af6228fa8004d866220d1212c102705f51a6,
0x92b387ccd63731f24185b0ee1967a1333bf65aa0d97a85666cd59bb3907ece98e76eee68c0ae45400277e893b7a2343e86d09a0e0f98ea4d4a4ac1df0012f4ef9c82b857caa40c3900020fc1e31c722949c80011e63d042,
0x417bf0002f55ec4537d000a3002807a8751a101bc923249b787d116604bfc0aef7000bd57b0fe240dea8c000950bd25e1131fc3e9130dc6f70f57903607002aa001451bbf6afb780321843021351ee2805ef724a865151a6,
0x291e76e800dba035150ff1f9bdc1b03851bbf4078605eabda5f6fa7143f87d12087ade5c30efdf111622253448ce515000defbe80600a01ea1d46840069bd830860901bf18783770e4910b4a961482f7b8004381de54b0a,
0x9b816f802870720ea3c30f439c0000014032acb8000094ec1805eff001295c312c06f3718785b4381ce3c2b107206543efe0012a1bfaf24260e41d0148f3bf0006f45e23ff7b8005ed2a47f9261f6bd37a37f5e484c1c83a,
0x32463a931582b34a616c1a3583986356d9acb3a11d6e3723423d416338340002f697c482224a6373c00006dd01802a40287074c3c3bcdc8fa4b36e800dbbbdf800ff2003ed7a6fcdba0017a8fe1f44837e0fcdfc84f7f92c,
0x18e3fc7e2f55ed2f87f0fa2410f5c33871de6e622c444a68919c8c70012a17a4bc4263f87d2261b90f579014032a3c05f0024a86468120889be23e47a0b60e66db0c266649a898e3382084fd267d0fa4638c70012f6558f4,
0x61f05a6e47d25831c006fa5ea3f87d1142270f5bf596074c3e0b4dc2591f405afbb2f666cd59b83f078b4c2d00016c39877563058000c701a03b7ba8d0180281b2879000e9878779b91f4960c7001b741b03851b5b007ef7,
0x45400109a0053b2e8005d842c8495242d000a1e5d2fb36084d004a1530a6c1bb0f82c1958522a00041483ca8382001738032534c8e09a4a674d1c422ab1c0cf7b0610c0e2863d90b1fbd07f8fc7d4a341b42d0180294383a,
0xdfa0d381000def461bdb7a01a0587e42d454a5430edd03c0764047d42dc040028d0694a50b2120b6ac76e800614c1c2a529000c363f21652a0037b0610c08a80f01d9011f50b22a0008a80a4ba9400dd87c1652ac294e854,
0xdfb700610c08ab81a859000340b20142ca7d7deff0368a80000b03d2820b03761fc0c004dca524b2c44a58fb6240581e454a354184045400216b86dfe0dc9633966c1f449388677b80996e00013763f6f60fa805c44d8,
0x1f435e5537b5e4dfc05902b2cb1acb8f4b331265ed9ab3707e0f169e08001855290a81981aa9d50606380800382bd65f0fe1f5c0480902df52a07e702455b8252c2d0c3b740f4808fa859150002580759ca8d0fa0d198ee0,
0x12aa546f4017c137e2130c01e152efc0013777b07d0660f198a8f259c100022a25a00d9ccdd4484b3820ff1f84197aaf61fdbfe168610c0a090b2120b72015881e4540018547de021503301e53aa080c282000bd25e0fe,
0x16438a9ce1000382f0642c849527060013723e88301607947a8d06e0f38312901ae202c054551c18007076fc1023e07861f37b83095e0c00109a00531c1c0037e5f6102a047ca82162a129c73e1c7830000e81e552f05,
0xc218384a1642416e402b103dc18004dc8fa20c0581e51ea341b83c9bcc3f8570925362406d889b01602a2a8e1200384709a0284c9e37e5f6c019d18f326551238927bbc240041f83c5a7850005631e02b1a6610b08d2709,
0x78e219d237e160017b4bd20fb7e5e0f61aeb0b6f8005e8bd47ff060007057a8fe1f5bf07e106e04bdb8312c03bb826e3390facc6c4589e121820b30f074df943cba037bf0003880b015152b8b5421cc994dfe120037ff06,
0xe1c0019d37e12e4f01d337a021038447c61e1e386800978bc9bf8d7b2cb1acb8f4b33126cd70c001c2c306df20c451bfaf00720e80c4794f485019b0fe160017b6df20bb7c00705e0f1f405edf20c40dbfb840811f148058,
0xe202c20254c8080070be184188a103954bc9bfaf00160781c83adb7278198406751f09e0790f140587f0893c003870610c11f405f0ab37c307ff0fe1a0cc1e279e1800080cba5e206387800e0bc1e3e80be1a0cc1e279,
0x4484b3830fe1f52790170e67425f860600b6e404ab510720e9878730ef1e101000e17c31c5f0c0000cc1e27b4f202f87000675c2443f0c00015033298e160036f906228dfd780390740613d0336748dd010608f2c3d0a202,
0xe87864029a403c480047853080788800dbd2f47d4bb1b43db7e12c6721f5989a4583796f25e3bc578781061900a6900f10000e2151201e040013dac8349bf0004dde044b64f0005e92a87f22a0008ab7e12d006ce66e883,
0xb1136100c800c21d152202001c4389ac2583c486d1a644618430480402a694f9e1049c50966e003b37145c1642c10187b8706fc40006fc8fa3d90b44c3607927db872760de6f71400069110a7b6624b389800584b04d3711,
0x5e92f07d7071ae371794a8708b080512d206410d34be5ecce59ba8b03c07523ac894c6e78a0009bb27b7eb0b25a1f4414bc950e202b1ffdec89880b8c6f012419b5666225f88000404030052894543fc7e10693dc4094d89,
0x97dc500070be283fc7e106e2b2ed7a8da34c0300571170127c3a7162593719c86b0fbc0b81000e2c059552a94021ad4d716001b7a5e9161ece1964200442e238b0001f5c1dbe3867030b41cf114253704188148ed5b8a800,
0x42c84a3c715000a782c2008f8df1c08423fec338a0005e92f07d0d71b8bc96100a34ca2c0cf16e2802c0f28fdbfc3c81b84dbe00164714e2bc5000105208e138b00097c6e6532128f11e8faf15000a782c2008f8e10dc904,
0xb64b47d30c50ee14214be0000300f2f6e340025f00ae2816d864dbe32109c3b85e2b2f80028725ace4418936a3c64004dc53c20d0035670ce0523f14001c1a5f0fe1f5c5f8a71597c00166ac21afc60004a69a26e78b800,
0x5461a65f0009452a09091321b2a977afa06c0540a7045d57547d20200190463d8a4040d81c71097c00c94d89382a36c400f01d3617b20020d2a063800e04184306df1fe3f0837181b469911a8be352f89601d0333719cede,
0x2104257771000081909b8c8f0a602cf020012ab7e10e1fc4887b43bdbe0026eb0d25a1f77b47e0ef2f90100be08a3c1c64152b23a5b9a4404002514a824244dbde410008094aca55dc43901000259b8198834517bf585819
]
private def c210_2 : List Nat := [
0x61faa7530fe3d7aa353c535d365eccd9ab3707a0ec1f1a3c700048e96e6938d800e364b19c92d0fb2a10310e427c0b85b88954e2c2c03607024152ba2516d509bf02001b7c1b710708438869135debb97d014230bab8d800,
0x8ad322d2da6841088b0f20000e01c1837e3c002517020160338fca825ace49671b2404208c71de3dc0800206426a954c058e3e001c237d08165948037e39c7800205424a954c058e3a0023e0580f0c1d4e1a4069aa963366,
0x2a4f01e0bcb1571d8004a41fe865b3aa106fc878c800707c781bf21540859084dcbb11d84183a016d5b8caa9015c163b00002a06147f21001c821c3636cd0ecd8f200003fc7e2ebe3c0d5c2ca4b42028125a250eb06d21ae,
0x2937c00061e0b2fc0048d5da6939020621dc2dc5c7606c0d41a71901802944ac15d5794731aebc978ef15e1544a5d0b0580b3372ec47d718a8c1d07412e2409930f7441c09dbaca95526a44bfc9d93725e4ac93921da93f,
0x12fe6f8368fa02e50d2906a0d14737e06f65b8e4a1001c39b337e1fe3f2cb0400752878e4a1000a2dab36312e24c7f8fc1fce041b8386e11f4d200b03c4e1632e96a74078438c9be183871b561514e6b8540cc6c14ea83,
0x864d8c844df0012849211e6cae1a210ff06e0e2524803601dc3b2cf61e6d66f800952bf419de4bc778af0a9a0a9bc650800e36430841248edc548c4dc1072848771f018029754760012840600a5d43f9b1c386cd0ecd8ca1,
0x2ac585f9c2029b5b5de56e3a1038a680095334c7b4b921242dc071e36a4322d6f10012fe6fa0621bc2dc5b885da1600daa55421ac39aa37184ca6f8009be0d41a4a41ff0c9b31249be0014581d032a1d60de59be02d758fc,
0x162002104c82c2584004a96cc0747f8fc990badc29082135400b5a1884baaa8a85b45792a95a4bc7696f15a6b4f786d43b74b6988ba3fa3a000145d6c03bbc49211e6cae1a212eb1ff686a85a2aa3692a95a5b4d69e115a8,
0x583794730b140c43b85b8b5d424af25e3bc5785512160ed0ca6f0ff1f80dc21385162000a6d9e06c0d41a1ae3a04908f36570d109758ffb4368ad25a5b4d69e115a82c368084d9f5d4b6f428f3d09a0df925b4c4fe9fe8b1,
0x6724b43eb313482c78ac321f83f87d161e3ee181b83829a2c40000c014ba8b080097e53405afb032a341a8342c32a48a37a3a01837f14d000e202c2a59061cce8000e13c0c30161000baa4001b0ed208a68009be03005287,
0x8a6b3cf239fb97732e75cfba1744c99ce83d02c608c07d09880041d84064cc9800708cdf8b10820624db2ca69a0d447d1b08a71486b8f458c96c006df06ce138b1082133438ba020013764f12d95053400202e051d8964dc,
0x218420901186fa1023e2900b01e01bb07539c04d2034bd6b1987f0dbd97bcf5cabbdb7b8c99cea5d08cb3967000d947d37d08129a3e2902081603c03760ea726f1a40697ac4aac6674c3ef65ef0e27aef6c78a037b90a13c,
0x1c5160e8000069c393d2830306200033a12e30f85b8be1821ce80c30001802db0f7581cc618008b464cc60c139cde941d6603159d3d5683480d20540967430cc40977be304001ab321028e70002ae3060fbe818030400262,
0x71c50b380094929a56c7c1f44202c07853c02c0f2906000e096a82e1a30c004a29504b59c88325880805a5b06c59f8eb651fc3e9be8405212981b904182620e85efd4d7bb53dedd517b354debd5630f560c1000b196f0d7,
0xcc1941b8387271e5a7931310001b30fc186621011d006c0d42027b6fc02c7d3041860009687d95360f84a02000ce59d33712e740004a494dc74c40009b820c61967016c107d37e080a2dab01e12f2a59d12d1860023e836,
0x31059c1b035e1d4a4b3800516d584ba021f859c05938608c188438106e0e01e34fa034a616b0ae10804d20600cca71633938f27a4ee13159459c003656c6421010008f81603c30753c0d01980b516d5941b0a520a704b938,
0x16304003669523f00ef0982c18102b0f70c0dcb380018659d31036e1c62005a8240a85b85b23186001b2b061f8a08002021f896c1c188016c118371d4c4001c338121096c0070e900a150b2010ed2954f8183100026e083,
0x8fc1dcb3836c83c38b3800dfac2dc438c3fe169bc2a6067c101e13a68059c0030de3e819004a4bb0c1dc40350661f4e80c30005365f8c120c41c6192c9b8ce49687d662690b3ee0068a2d010191f8a1d60afdbca3ea50b04,
0xc3c4a516df29a0026eb0d93c5349687d94443880ef68fca1d7f4aa5f41dc7d1180712f9b17210660e93d0c30003048090518698a6e96725a1f77b47e97c1dc6080040c80385b88530e2c43873718988004dd93c4b43eef6,
0x258ce49687d950cc7890610c0816403650ee8047e38a70c2481bb3661e0cca6800df83d9fe906e250ec3086040a3f24018870c1dc1bb0f310002516df7fa0026e14d258534000360708092d90b1f8bfa510fa2ce00389c7d,
0x6de30c0028bdfa03c0738854c168a680094444c6180be08a3f20838186002552fa06c03545efd01ee215305a186002544a552a304007181b436cd32231623040600a186535032004c4a626e074258a78588002cfc4ca6988,
0x7117600553450f4cc1d6f96bc59c004dd61bbda3f2250ee30c96331a660d29a6fd71030c000c121c434619a60920f5668d71b85364f29594f0c8060fc1ffbfc61800954dec05901226b76218f329a00061c9e52a5341b034,
0x708092d8fc7fa000b380b018a3e5f8373100f1312168f0c8c33262001372ec30aa5220c408600a80d26f28d404d59c189501c4e07d35372ebf6a1540a82988004a96cc0387e300310000b3a169011e03a1670011f430f05,
0x40ce229a2000b015299b8b6622063b16706c0e146a8f68003c982a12ce001b7b702ce0dc05a8f2ce0025121354a03007caa5160da3b00095129486108248ff53158ab136226c2010a91e03a48064602d4798807898800036,
0xa880591c2d0010ce218fe85bb762280e1f134d6e8f585a00030874e0aa900521650f7601ccbe0012023ea169420025410e21a819c453440016299a6206ca3407aa559c84c7cc438ec001b84aa06e02d47a620009888710d,
0xdfd2a60b00e162000b39a659a35c6e47685a0d9fea8d21a81807b8859c8002c0f954b10d099670010b48710d40ce229a200a66dc1b783797ca3e5080b85a0025290c2104925f4a10160314798859c0f07cc2db15626c44d8,
0x54cb3c2d057548188eeb9f59425790b909aa7d8b38000ee1cd520c70000d81c6fd616a3da006d0d215dc613a55aa98050c300031c588032534c8619672593719cb31a674d1c406040a819c53659502487e33670c0cc1bb0f,
0x6f529ecf00b018a3d6eb069a1298d5a04364ac226d9fb4059c000c7718c384b84751ed000589027535253b8b1ec948b380a546bf906967000dc1b783740aa3da000b9a83d863b8c12025c9d25271659c052a35fc834fb000,
0x7162409838c5401653b8003ec1f494a7be1602dc5a8f10e11d9d1f6000cc66c0830b0801b836f3ec0dc26108bb0a3e3e6fb07402c051184eec04079f60013758692d0fb34998cd821c4344192c1867d8829012ce8142defd,
0x6b21323b0004f602c0627897e0dc23a7a6740604bc2d0c0c61878580a81582caa875c1ce16800e16a85c585810ee22168009a443886a063ec0d81c28f4ee1f494b3966e25c44b8c18f1882c200745235099f6001361a0054,
0xc1d8429f40a130122ee9bfbc4004d80b01525f2050b6bb98604c9be029662fed0ba1341be67c0f9c6352e001298820fb8b1148790e659eb280b4df000cbd5484c0309ea5f000e16e2d3bb8c11231e310595400609827a,
0x1760025e1672ce0019cb310fb478001f625a00d9c88385a0d81c3374f025c4980badf1dae5a060c2182e62024b773885a04ae173e6a571ba03dae8d2e443bc6fb8580a97e25f5f9bf4815775fdbf97ee04d1e2aa97e8f9f6
]
private def c210_3 : List Nat := [
0x2488595980eb3f2a57b4bdb403fcd8c38a5c00063b8c61c25c23a8f68002c4813a1389edc58bb54c02807acc546b6c731e00d61b1652b2e422ec0005a0aea9035aac73f5004ab900c8c92a0d43a89515dbbb81662ec5e3d3,
0x1f85f80052e2fc43902ca72fc002fd4a72464910b2b301cbda5e9071fe3d875370863b71694341c275ac7130d88c3a6d6c5d8db1f64eca1585f8bfbbd2fc00202c038082b056000774edcbbdfb000484932f5bf400252a05,
0x5421313d72126211d9933b10e59c004bc3ec30c004dd61a1f66c0c32ce2ef7e85f0b7678bf03708f379878920aa1660b3a49b5522a4d4ba99536a73b4a9e5d5f998c320665f28bb000a3da000b4f65f807ab3402859aeb6d,
0x5954e29cd3ba794f69f3b5a7e4fde03fba382acab3f1827054640ab0011f15084ca700359953954c24847d3b0acd029e047a7a741da3b52f45f8001670180293dacc06c0e07328f5949dc0a9304f4d50260896b259c0047c,
0x4f6c3ef5def0ac166f630c748e9ef6e9f2717bb4f2db563a734ce9bd34bfd802132ac000558c77184fdc5f0b0a84a5c40ab00021c4834006e11d9930f12a1b03b39f27e002ec3070b0151c59672525f80500f598b6c730ed,
0xac1644bba42ac00005aa95900587b4bd9a6818bf0002ac0300527b552b301b038b1e39947b40e436431927a0980e997e33c6b8db1b96740081a1a2e72ac00252b816f8458b38008f8aa0263324f5c849881507011d5b2dd,
0x6d63f9080db206640500f598a307304c074cbf19e35c6d8dcb3a0040cdb1b54341f46640047c099be23c97e40c84efd7069a3b70cc80094aff4926dc5ec3fcbf0002ac1f510d812fc9e16e83708e6ad3d4de61ece965131,
0xb1c1323d19940084e46999001295feedc425c18cc800a52c1ec70580a85589499906e0e023cde8fac3c4a80b0181596eab68f8aa1861ebc980342064b59ecff251b25b64e1c6e49c90ed5da17a2ac00147b400178ca3eaa9,
0xfa9dc2c0543329ec05a7806e11d87b3a0b21cc4bbae3320018446106e19839a8f0169ed4f836abf36c1d097126d41c99394ee0026c0580a86653d80b4f00dc23cde618c3c4a8590e7059d747a2701019f9f60000daafb0c,
0x8f4ef652ca740d7e9fd80040a859092aae0c4c36e4dab1cef4004a52ce8176e0fc4ee0026f4822727d8001990180293dacc06c0e07330c595c854f854abf6381d58fb207d903200868b9ccc80094aff4b3edc1f87d8001f6,
0x1f9918558008f484ddef06c8cfec003fb01802807acc82c399651f606e11d879f6000a3da07213ec4c1594da0d60ea381f6000fec1b8479bcc31878950b21ce0b3ae8f31e807040510cfc0a138554fec0028f68002cfb04c,
0xb1e9eac804c0751f1a800ac64b33198e6c6b8db1be38c722ed03200868b9cab0008b4e05238bb0002ec618ab0c2180ab05b3324a66c0580a87d81b03861957d47b400996381d00b4ee819003fb01403e3906b426ab9b6216,
0x8ec184301560b6c30261990a819a3089e00157ec703a6a06642c1f6014b30732cab1f6413ba064010d173999000ff61a0ff1f8e15be0fa4ee0023d3bd91d298839f60011854f873272e4ccc800a52c1ec70580a92f954f21,
0x5bae28ec08f7302ac00334ab957a493600064a69910624847a99c4294b4d06f0e47151104a92168f10c1c9156c42ac0009e0560b0d2c5e1626a4152cd1b436cd3223a3c20c960ab25a00e6ec2d1860d81c3374f025c4980b,
0xbf575c050394fa2c4000c325255830ca194b29d035fa01403d3ead451ab6cd71990013777b5d22ac002af560e1c9f06180092534887583954124588009b8c344192c102184300ab0920f63eb0a6669f0058540cd58001929,
0x51eb746f0e43b07d858800abc30c248c30004a6c4956b14664fb206bf5112229233ec001b292340a49221b604246d557cd301c7d8004929a4818cc80016266424b34abd60db0129a644189211ea67296215341bce2a68926,
0x34a889ff2939b20a4151a4b109fc5585f0b62c49633925a1f6e91563327d9b28c340d4cac4b60a676288f534884e286f0e44a71122192113c001029246c07d80036540cd808311e96d108908de88830c000c30062c40580c,
0x919118d527700134a52afc1b6462251560000295447c0281313d0b10012a10071b1560e54380a5504bda887d124cc81ba7967c4c05580094484c909187425842cc7c71825dab036080dac5580013c3506ad5859b55c6c0d9,
0x20ae203ea773a0d5819a366f0ef40003606b2aa5300c4ee00294b070b0151c58ab3529dcd303d07312949a0022684c90f1b88ce848c059890dadc622707024043b3e15600252920230df9498001625590071b91a46089c48,
0x51a0d53b8004eea34e801009329d3b80094444d09921742ef48c3fb8060d9ab09748ee31bc059066e20e807d77a002556416fe02c06033074b1b8430f3d21e15b40300111a240e71ccb1c08a8f58c0e0d5e417f60038da00,
0x87c905099187450f52a0e788e2ac004aa8fa86a020000160300828f51a0dc1a8348f81603c388538c3c3e865674e2c43c030011288992123111a240e758e04547ac60706adbdbfb001c6d001057101f53ba1a53c030084a6,
0x7a0f1a03bd0012a100262072a1c052a825ed444933206ea3d9f1304ee00251213242e842cb8c12e241ab34006c0ddb7a62664945310001560a8d24a877a6993bbfb807010248360707414787d022e21638580a88007cb8b,
0x5521643a3a18260020a837664945b73702430b40028f68002c4847d7181d02cba182a001aec05070a3da036d0164c07ea3f5f504c0036f2424990d0fd8fa02c0630480a002694a52ac36c0544a8f8aa09004c01acca5488f,
0x94a801ae8fc80adb41c2770002ac94d327114d02c054a66e2d85277352ef50041334c0e625113426486233a10b2e304822985a4808c4496d689c1c33e156001aeb6f1f40e22433e44f0b40041385a0e147b400162409838c,
0x48e459ab4991631c00041507a0e654b66526df87e11685ac00c40104f70540000b0229ed8100e85a001de837078d9e548fc826805d08748fa02c06010600aa08b00d5f7b6e0a8006e0db87f413000a3e0a80b2529edde800,
0x8fa4a50d33edf69123800077a0d81c28f0171d9aa3401124a5d148d426ef4003bd06e0f1b3c1377a0020a836070a3c058118ed1c01e8396cc59c7e4150011c1a01298e000048130718aa42c8747431d80027a07459c7e363,
0x34c0f41cc7006c0e0e828f44a1f44900b0231d99f3321269126db6a933361469a9098b6d979d54210f9d0a1377a0000780e550a2097cd8000bb577921932002380376cedc07e0ff4343fa3e80b018c123800051e02e3b27b,
0xf2a71d0ab440202975ae91f53600000b0232843a0799b0c2a380330732a543816014aa2380000a9055c41299b000185033952d980b2a8014a1c1d4ac9463fa380000a81a14ec150014a5838580a8e2d3b923249055003bd,
0x48ed523b0008fa1d03cba1745471c4054402c2b8d8332471c24c81151e0ddb38fc9b11c0003668e03f26c4700001f444b3706a0d23e33a10ee2c344150224ed47cde06f47000129a64e2299d349b400201ac858d284f6074,
0x506ef400036616159c630e12e24024b5461a0026e30d106890408ab77a0a8d24da80760638036070a3c08c156140cce807d7111d90071b93248c5580094b1da3b0000cd0560a800716c28199d06cc1f47e3882cee063b039,
0xa91526a53900c8c92fd93e28b418bf8006812931909c20edb31be36c6b8cd92541a87512a2bb876e2f0bf8b37a62cc0027b5da12483ca48e00002c87374300c000c194a6a4264d242ce843986b718c389faac73e0f40512f,
0x6f0c06a4d488ec002539264aade42604250ecfc97c700000e01b83c08ecc849253716d3d2ab706f67f9de800183294d48474a53494792342c02c08ba14241ad5639f0155004ab3277a131c5c701660f59aa8301b34cd8adb
]
private def c210_4 : List Nat := [
0xc8a3f5c384c080cc99f8959b00025134f07b1d800092120c3520b326809ecd303d508036382528ec6a62544623048514afe8904bc73b3e9ab65892d9789966476d9ab3707a0f8d233c33a0bb0d0011fa55076242e42a520e,
0xb2d578731af88d3548ad5c000b5224597b315780033f488bf9b580a20b292ae0009544852ac76a9e002539262429563b1a98946986a340275470264a670e02807a4c1faab56a2db86a780d8cdba9c001994a34a747000335,
0x7439f03b05acf6e8a0e25413f06dc80cf41d06aa70006804e84e583895472b004c6175703492655b2900555c00046090a125fce84050760b51e63d04cb060022551c1a8132ae126948e14078fd5b70d4d8d600013507b55c,
0xa75a0aa7036092c2d9ab546ac1a69ce32274ab69c00aab960d0751c7000eb1bb24c6d8cf1ab0d001570899215f35700051c0980ea5232420a499b62f94135700027ba9c94aa79a9ab86981ec4a509a04899214259fe2367e,
0x77a6a42393f51ed01c58112754eaa7036616cd434d3955b4e00555c77a0013dca724c4868e04c948e140500f1f8ab56a2db6ba78035a015635380035693c0d9aeca71f8955b6837078cc9a789277a001dea8f01604586b8b,
0x6641305983d092a1097b8b66b1c26c54a41d52581548166001c80646497ee6c00027c516834700004fc598b3000ef40580c51e0f3228fc1fec19de80077a0f424a84c8b29c7fa558e0d3e6c04777a000492418e0cca38000,
0x330a3cbf80b2fe0001b84761e6600028f2fe0f54212f67d658d7597b3366acdc1e336678cc4172fe00254b7e61e0581d2842fe0026ea250fae2201b8c61c25cbfb0d77aa5491a1608ee854786b42402c08b9f55825405540,
0x67c4be0180094a5fcbf80025221dc58540d10558401106ea3dde8000ee1cdd0b0d000e2201854718e2c4ba521205fd0b3a10d61d1cf8956640dd4780b554ab89797f0012a0d493f9a4558d3225894cdc8c21206d121d0876,
0x230848899215fce857d00a25e1d89933eb2d65eccd4e0932a8d4c48b3566ece41e83f67468d1aa3400241b0f0855380043e89435e6c0006dad747e0fd94e0d824b37124905992f926500c1d0426f320c7d80a5fd05c00288,
0xab89450b370646868598006bb2987fd5c0009894221a26320aa700027e44c90b7b27e0003b06c73f4680013f9b06989f80094edc128a620004fd3113f000a3da000b8e069a0ba52a34859d086b0e8e7d552ae25f05c004d8,
0xcce21d087e77a00040882672660000917421ac3a39f27e02c0828f51a0e01a5019524f0bf80055caa89793f00147841881166c35c609777ae202c054716240bfa0082e0e01bb321242559bd1a330c3da883c0804fea700c,
0xaa56b5dbbd04c698c0028f0231c163d4e07a0d184b8141d538004a902ca101ca936fc59e25c3e22c3bed85c86056bee4d4826d72aa4daea956b5c83ac7a07a931c00a9c001b303d068c25b1a0e82e000bfb0d7185fc00054,
0xe2ac25073637003f116000952d98991361f91a9aa16707298c004800e91e1d11a64b105c7e54e06f3783626307a0d2353096704c9074d336a8b22b22c0012a499284072a4dbf28787c02ad85c86096bee4d508e172aa8dae,
0x1257142c5aab8d6b2e3a2c01604147a8d06e0d1b3ca96763f09930054e838bf800458e30368738f0f419d83751f1c131a2c0000cc1a3097a0002548168d4aa81c8726fcef1dd20d16aedd318001208b01b03851a98c24833,
0x8f0899c41a6400b1e1f49923048e1ebfb1dc98c0025010ee21004b75dc36890c3e4a0001c633a0ee1cc3ec787106990043e5dc485280000d1055de8110eea3d8783745800252ca818248c9221677ae2cbfa500fcce5c4225,
0x2c2ad1280000ec1dd87dad0011e240074ac00019d33b1255380000b022941318877101610049924a48c8a91987b05d63ac934c39a51447426484b0caa8f46e5318001de39e23c1700128a3c2137f6001c633a0ee1cd8687d,
0x20a341adae34d0f962a13226485d13a1568ac513083143a742b2d967337b4e483d327952a2183d5a6c9969ae371157b9241ea3ca261ea000fee3c073426c3d75a181f8479b3dae000942405600e8868d34b987cb148c1ec,
0x4822426f03751e045281a6092b1d4201655a02931a9541cde1280006f449890ca68966dd318006a989b13e28c538a9bc36142d2787e2ee7004852800066ccd44ba2c001bd91638b4c6a3c1c037a9c21dc40584016b52800c,
0x7a0a55072166f044e1f4a234c2ac004b75dc36890c3e52a001dec6a716f4036b8c10ee210026334c1261f113242bb9bd923231265750144c6002b03fb8f00e109f2187d2646d123e3698c004dd8fcc2c3b0770d2e3116092,
0x6140281ca873d400146cdb01ca782a056554c2987816076a3cbf8006931e0418669b8aa83993202cc3d99a8f0762cc004d9058696c5d8cb1a2ac5982a3496a66d5b13305fcf5033068a34082504c61ddc622c10ee202a200,
0x2cc220496931e03f06666157c198b3000cd1b34a91fe3f05997f0b6815bb84551b36c9b0b3001370418972fe115bb9083d4a789498801c035c5011274aa84ab020ccd1c8c398326194b230f83d08ccb17f0001602a47c,
0x2fe002540c1246490308609422cd0b4dc106d24d3049668d9a548ff1f85fc22b773d44214f12931003806b8a0224e954895604199a391873064cb215a39b079f4194166001469d001c1f54f3300a8804d255f96c0e54997f,
0x1660a91dd1e0fa1f894cdd4f6184301cd668740ca09710e94822b336cd2a4bfa05b5addc1d0fb6fc2cc0004708812547b370222253d34a0987340033412e21d294a92fe16dd23ae0cc650003070a8aa5c68160aca3d87846,
0x61e6500005f0b6c21c6b8f0a83040019894a2cc0580c020a3c6082a08c11d1db340fa21c444dd0c0c21878540ace3459800950305469240c25fc2403c0694a42da16562c8c330c1000d987f8fc600c10842936ee100bf800,
0x4a00001f03c4f49e0089ea0007a82f85b71e221c94160e604230a7b0aa112afb0c07c154004dc60e205a48474f00453d03e666c28438557247a80033410e2219983e4f404460b073281802a30f71a158ca00071ead42b05d,
0x233265280009bbbd83e82a6606500002905c8ec3e87e4424a4ca0550c2180f552966621d31d5f0889ec058104f105823b9369223911b474a0154000540cd18531800abe1102027b64602c060774f0b1541b932629e9639b4,
0x11c2487fb473a0dc8203080000e5a38959bc0ed4780b528c1c94d327154ce9a308000a7a5ba0060e001292446e8a500023ba3c1f494887110ccd2830761016dc6a944c694000054400e36470564a4c3c1d83a51edd005811,
0x2825c1dad290013420d8d8b2711ac94dc000ccdde8920a8e29de800b5ac3e3c07393c00199d5f4820d5b8b5f6e43fdde80071424850b336940d58628d07604147a9f022c28004dc106891a4b08666c2843854416e29b8b5f,
0xb5edce6e20d6140012ba106c0dd07d0fbd975a9c06ccad7b5366ed3d9db3f686d1da56b8aa95a7b8f80c3daf001089f118ab5c001b9b75d9643c90ecc324be653cd4d9a68ac79b9d9d64767ed09b886694d0579a4fa6e000,
0xbaee29850921434e83320b6954e5cc4785640d69c6d59b626099b97b5edd57d1216140029a200a674ca4cdb0246465b9dd70012dd4a8d8b60002533776ec4826e000714c28490a14a6e35a509806aa376a93372e1adcc478,
0x3576b56948036d7f40033310eef59c9d044825c1ab90bb002c0601051eb1941c16262c3d639b4bf8001645d853e8038dc994a376000011262a3d6328536d7600034944c1f84189b673279ded8e0760e947a8701604405569,
0xeeebb620006e2d7db90ffd040006c9d85bba040006b426e5a1f0d93b0b76fe800bf80e543dfd01604147c16076c3efe000c997f5005fd0001f43f45c673170004b6b604808c374c98001c529f2680440a34751eb151303b
]
private def c210_5 : List Nat := [
0xc680eed6b0c61f05839ec5a90866a4ab4a96194328001242399cb47107b18004a66ee85f628000cb8cdc6aaac644cea654d7685d4a094779a1940033377ace4e808312e0d7412426c0ddc7d8ff2008657f00a5064ca41873,
0x95db03741f43f21f4413b092400065aa0046d69254329260b0730ef8d1a3bae26619400083136285cc35baa55471a00061f20c1d93a01cac83321371ac084ba496b6924004a66ee490903739993388c8f98876b40028f,
0xb134cec55347141940580c020a3d46c1606ac3c1db3377aa0c4808e262ce559224bfa194006c4072a1c056c60ca0d4e84db618a344fa531304cc1db4772ea3d1309b0d6e6124b739988348992194e648d119c7defa4ad065,
0x1804183304dba924005d88fb201c98774a0001981a4069bf546d5f0c2181de8100a8ce5c5224bb0924001012269059ccdd10682da4d5f34c0d11da212532d8ca0006686503086040c940151a4b10c202db0a34d172fe532,
0x13777e87d068cc12480005411d1da8f0fa4a4059cd4f673400194d04dc5af8ff1f892494d326614cc1a534dfaa343086077a041c5339d8c20c213496181242dc7d3280012487d0fc88443b399bad25120610c01252800b,
0xd0444dbab764b06500047e61c1dc2cb89166002542576cd2a47f9320ca0d41fa876fc0287d4a41560014681026d36c2d85c712aa42b05461c194000aba6f4d82a998166194e6a4940c6501983d476d243f055000cccca194,
0x16620841b491660019989110e241a4b30106690558b30c21810319406aa34082490b727a6db090821510586650ee29cc35f6e31e005133125549080ff42cd42a8b06aa0924003890a8aa58485661e10543dd70289240034a,
0x12a18730e00020c40b4977a001872571572a5b02501fe3f24f3770760d65006502cc380034910424511a5093c10543b476100d5853763823fe1f1f61b333d8700049c90dba30a000a359b933610001c4b8e0a8940004dd,
0xd71e1945af8b8001b9b75426460879215f3346555380286e69cdd753b3429d219a5341687d0d148fbc0034a51c28408b8abaefa40034910424511a5093c10543b47614c21ba8356ec49ce08ff8870f9b01f61c847a211f6,
0x4ae249b03747143fc7e0fabaec1008bef000e2554dd702943c0034a1433782083b50e029f4a8e016fa4002500b72782083b50e02ab4c5c06aa39f480b8b800146cdbdaa0404c1337d2fbd2bb606e83fc7e0fa608046ebb97,
0x40a3fc7e04160aa1dbf0160143e832ca406a1940030e3ec26d878821229424f041076a1da830a610dd41aa576eed807f9f6001172dddba7d20d5468107de1098630f93c159c4b0f000a1c0550f0b727a6d83b1304cdf7b50,
0x53f201008ab000cc0599a40c2180fb206950195a488212288d2805b93c8142083b99ea1da380a6100d547011157290e08ff24f10db31ac1ee4796837ca7045e9cb02a744cdc686500090d2737e15600055a574a12a5b349e,
0x66819414b300fa4a4438886660f860b8e72298c328004936e43287d0fc884948889bad259b8610c088c1fa8768e02855a06614dd65b581382801b04a41f80d422b048c602c328009502aec0cb66cc7047e30494802c08845,
0xaa26d2d1285aa568c97bb387e28278e89d11a1f43684d0707a0e99a182001632b51ea84269b7c264121428c10012d9768d41ec0461daeb1f82cc0005d56a0465c2ed3b24621e8ef1ce78d6832425e4c0244f176628055800,
0x3b0770dcc47328002544cfb02804918b32307d820a87183c41b18fc1fcdf177848028a146080067137b1305dc4ead714011c52bbf150fe6c67d8002870142ae6f393120306a8011970bbc7f363c558a714627c4cd52d0848,
0x692e269a05a0ad4ce992c8182904ca287082ce26f6260bb89d5ae280238a71537840286e4c8c1000028ca10d406de1b0a011ff2640881458cad554a8592e770dccc2328000ca35f6e23fd00db02472640881458cad554a85,
0x7023f124800c547ff14cb7c5045b13e2666ed5112892b4212269b93b443d517da387f3c744e88d0fa1b4268383d074cd1f6000b195b1d81bc3d61a8ff1f8c1a503042461207f5605de804ca0009bb1f985a251042482d85c,
0xb0292420a870144bc0a3473295400b1306167d9b18fc702122b020196e48d77aed1fc65000082122d41c9d51143549d9b0b000b195b194406811c0b050906d091d60970804ca0009bc24898b3790589824627c518a715363,
0x9506502dbd0ba4c302a066082e2a3c28711c23d0b00a6a133ed084850a4c54fd89b147da3d249aa168aa8da3b4954a215a5b4d69ed43bca185c0b800060aad108249000874f8cd03ec001c4d340b015299b095534c82b2c8,
0xb446ded25a5b4d088d018aa50304005344014ce994b793248d8780061216de830c0cc82c20c786bea1d0b0ff1f80298330e000e269a0544014cd54d325912dd630de24639618c991f805175ae9230c24003756e244cca000,
0xc0224b80416193782da9eb541602a5a974aaa53d13118200143b476105c00033034962019b331821843017040c6518701161ee25c529f0b62484708fb1203de830cb14199058418f0d7f413476a08587f8fc4ad68668442,
0xaff22778580b0960832800b6b6d0510010044a2ab5b313c0140312aa6a154179a70560b66cbbd0ca10d458101820a59807d0fc4a5a49ea666235a38414f40453c04850a4c66f0600bee442a8001821f43f5ab2533759b861,
0x6b8bb65c033666d7d2034918262ad084836968942da325e4c21fbb376428278e89d11a1f43684d0707a0e99a182001be3244961367a98a00120a3c84809ac90608009cc82826aa99ca4bc51000249606678d613c00001004,
0x7682e329090a1498399403c4218b0c0001f43f1703400014f20196fc41769166b80cd99b5f480d24c50a20902ad42bb22602ac000c13a61454ea0196fc4091b5c862bb4199da666d7e732401820014f20196fc4091916,
0x372766260c1000058982fd766ecacb8a144b6659c4d3c4c3d713b29b4368ad1c3fb3566e0f41d334c38004828f21210532955389c986266a8304002870143050d8ab3a6144d0330066ccd864e6104235d94ee26018d540ab,
0x254047153bdc538a0559a4442cc0558005902aecb0414f40cd998c13a614587329090a14983b20fa209864e61560031385cc4d3999b88261c0014f20196fc40919166bf28d77cb8480471a48c161ca155484837082996ce6,
0x99ed58c51161560004f0ab156001b333424887267c7f44a4e9d930e0012963da166180005587642d2966784344a35945b6366eb225be2ac4c3e0e0a01c533431400ac4ea1c20b2b0a21354d0c10011ed5a82b086ff945b63,
0x55a4bdd43aa120c380009e182304003666691fc8311e13c95c06c3260b109a48d50164e86f0919eeb49999ab3140015a80b61c10d45b63c558a7140ab2534c9985330674d199b9911e4c14284865389f1333767089441041,
0x950148279fb912c30d382b05aff8953bd1561dd0b4cf44a358c5043516d8d9b810c5589b14e28c4eca6d083c090ccd428c12534c80700f6614cec4534b136298704d493688985a3b4910ad2da6b4f6a289bbca182a454800,
0x4920013b2703480855c2c858c378c50004ff288159a56727438c0834480d86d8d49ffbbc2904f15602c062b65687e9093651820036fefc9548a87b1228762ac000a90f61f110128522a4939ef0692010953fe15200032c7e,
0x1a93fc2904f6182ac0582556cad1091fa6caf4000044090cdd94b2e12e24c34877754c300033a1824b80157fb009253b270349bd46a5845856086c2226cc629a482503c939404b606a40e4e0c10000acd2a6ddde6906a2c2,
0x34e0ad3b27f3484bac0cff6cc7edf480067220e7f9fb6ccd94923d0000305e8002afe926c02763480d019ef57089bc6a584030b0ac12c71b0366428e4210b1a2d4b702c42881ae61820013fca205669524b39e3020d120db
]
private def c210_6 : List Nat := [
0x6cc949f4800182fa5f792e0053fd249fb4ed214d2034067bd5b1a024de350841a7030b0ac0ac71b23922d2c6214059730c10009fc159a5492ce78c08344836c6a4ff0a413cfdb0c6ca4910b43b1edbf01280b56cfbc003d0,
0x16ad162ab60e61347232658e0e40c27c7a0000d222166125c002c81ca38d6345c21115ad1da2b433dd9713a0ee81633c5c00116ad18fdb4529ed08459ee2409d3335020e40527d8b8002bfa6db00692c16f5b08fbc00365,
0x52c6901a2c234b308fdbef7080093e49203042563caa1c802d630c1000d964f4c20009ed3680b005c60d2c97660a59628181c8b1d4b00066ed8d23c9e0009b6428344051700033a7a0741f4bef005c606c9a592525e2e025,
0x8e9e405a7b088125feb6348e83a7984d424ab24680a2092917a84c0229e9e800093c304220474f69e405bd0000ce9f48c10002a49680300c30510128dea69136a6c0562a4000c105a69a2f3391068927f85209ef401e849,
0x5209f14578f4300037ca8264ea1644bf790e6f00066425528ba095950aa0b3f6f89366e8008f51e4264db00036c6a4d22490ecd8adb87167ed04d9000d986092444b349f48004da009e822525a1f63dcd26604910b366,
0x59b4d6c6011a6d6369bbff246859d084d424ea449bb0a9483aa4b02a91128004d22ad1286b00aa80461093a10a413c3b4f7c8536c1ea84261431de3ffb4083acfab27fe00181d48a9352a6f3baae05c4545717ff009343ff,
0x25f432a2bb7a1e001b1a0248e83994ab375c0380787309a84956cd393d4d69b53773e2559904c9bc0f424a8466a4be4f00068129319107c66db31ae37c6d378002cd34c350750f6681b7168d8e260cd64f00093d6781b4d9,
0x12acc82650f9bc0f54200d25f43269b9d362b6ecfda08719a0e96678ab8dd04e36c6b8cf19528ab6382ad55f2b0566953d0000f661318dabe0021f10782f4a0a09424baf4a9400079f00a000b6a500019254107550d42544,
0xa6ee7c4ab320980e941c9d000ace4ea0e93a0000718856683a250006caf40018042535663da736619a8d2d8bcd2fa423a8fade02e252259a449091a1693d6781b4d959b4d6c6011a6d6369bba109a8495639f99a02aa0093,
0x12e24d23d3539ae069b1f9a6eca586869755364004a570c4b4fcb3765cca44b8930d21b5d549e0007411292d0fa19652c7b4e6cc2691fb2483fc7e4a993a0380f27b070ff547b812ce05923a0e75c135092ac014bd69ad36,
0x4fc0024e84793d3649680366e9b53c89348e02dc0a7b3f2c31973297521a64e8000cb1ed39cd99a47ec7f8fc4b6e04b3a4741ccddd707d09a849982ac014bd69ad36a6ee7c4ab320980e941b3525f364002251b236d9bacd,
0x4f4061650e61d4b335b98b8a514c8318b0016607d9f8d6d65d7c6b5b2d9f75a4eecf88fb3dbdc7ba62cc58004769d843a3734cccc1cb7e4ea3e87d80a998a0a4f00070c9e4fc80b9ee9ec9d09006c1153b3335020e40527e,
0xdf8fc2449dd278002734da00d3f00094a4b4018064dbc6c01556d5d55f57d58d61ac7596b331611c222794f602cc580067425d3f5a108c62e4ba7693c69805da259a9ed645a31b26da2d18b0006941b2cd4f636cd300c,
0x41d4a0004d260636c8b2d98906bad280092e8ec43b330720e93d01151eb1a9500c0205fe693031b236c841165b3120d75a40009ed641b6a540026c9a506cb353d8db01607a691fb1f8ec18020ea500011da7610e0e599cd9,
0xdf0fc2449dd1280033a12e94a54c9eb2d4a09480e01acc0d2d8b06d14e9ad8ca6d6369bda53f648dd83a18948390942d85a001652cd1cc3a86dacc8a765ecc4530014a2d21a5b160dac627bb1a02c085a53f63f1d8300,
0xdb765a29c2d0010b42384451f5bc05a7b252cc0d2d8b8954d6c6011a6d6369bbff3f648dd084d424ea449bb0a9483aa4b02a90ffc004d27fe36dff80059a36cd34d23f63fc7e1248956582045370a0348c212dbce8502c4a,
0xa87a447792fa89a4228d0ca8b51b47547d1afc9ff80059a69a16c4a08f4a1be59608114dc280d425b79d0a05894000fc244558e7c0505ba5d4a0004a901c03559c530d21b6cb3268940013d80c016a3d820472312a549afb,
0x93d278002cd34c9d81b27b0169e4238466749e92901893d14ecb44a0011edffa250fb349981fb1fe3f09212334a0da25535a6d4ddd084d424ab1cf80aa809104ab0466402c0884c08d43dc2b7cd266981cd41d2533a66a83,
0x51bb203b90e8ff0700f1a294effc0027a0980df6428f21c02d3df177a00013b27f05462c000a93520a817a7e0044a2ab45e33147841a247a127756d57b3c62eac3ff25a00c0344a34a9d8d349e089c394b0a9000ce9294d9,
0x7a040c19b648fe0dc0b28f7a00006c1a5e3662e2f90120a0f41c9d00facc01547e4fa148278770151fd932f802c1355a44a000b346d1a61a9c6e2f90120b63a1b8e659802a682f894c052c7d91b2564e0d98b7a00a819c7e,
0x92e62cd37181b1c6e2f90120a0f41cb347fe0a81aa7d94c029ff8004769d51b80a6c13417c4a621a051b3ac736effc0044ae30ffc6d1a61a86a46bf1b3171f8e0c5f2021dec74371cc3ab642c121a02a682f894c3e40a43c,
0x1b03664f00e01ab6d3e0e30731113e92121c498052f593c0023f83d4f8ccdb124161c135cd39811f278000d51b90ca4e8007a0ffcd2836e303686d8d4e3717c80905b1d0de2500b94e9ec8702ad90f400028f5ba6ae25000,
0x33e001868730bf1e6a30008fc14827877a511fc1e28f0174b81b4a724243b23cbb1a94a00028d65203c2daa6a5c0000700d51abe01b00c94e484874bb1a97669400092e8ec15588a669fe3f589a68698278760ef62a4eacd,
0x33e692c4589b15275668da1a90c8cf8006bb9168f10120b63841a24a506a5668db34c3521b8e6894b30052f894d4e00b58f0281329cd916854eac9095b276520dd9533f51a3f83c6804c1f2d19300ed4de84e0a548dcf9c2,
0xb217c8e502cb75f2800a3ccc04187d7a0f94248474f6a3c05bd00007419a4d94ea0297c4a602811563a7b1c802d6ebe50011f83b0773f7248de83d093759e80006693644bb266a21343489575e6f4003d02534ca4f1a5,
0x556134273e5a500017c4a6e421313d5190011f82904f3f7288909fa1f4f9653afe0153438bc9e00003005ab47ca0024b98b34dc606c0d9e3640482bd00551f83b9fb924439f2c7f07a125bdbd0000f940601e94ca341abe5,
0xb480017cef421d6900049e944704801133f4dbdf2836070be69700da8e001e81a5e30368d371b2024164f1a90554a147d19016029660e6595c853d04c70ede47e0fd074bfa369f87a00001c0374f69e80600b5f0c180a1f9,
0x6db1e8fc873652a982ddaf00043afd5a8000be17c900b4e0023f05209e1dcfdd4734cb346bda62264048aaf48864387cb6f59c0d807a8da8e002d200c016f954784d3f40e3835d607a0e5935a600169006c7f0920f5155d6,
0x1fa7e65383665216c3486d6480e91633574024ea3000b5e03005da851e11c1c0376de4157c6ff01a7e63f873a8cf940a04e557518005af01403d662db1cc3b6270ff1f64017f5af00169c06da894f3441b038df1298829fc,
0x66803806a8d4f86cc1cad764c4e826b98b4c002d35a492403005be521a7ea21ccc1b83e479adeb480013fca22427e9f2b9594e16c1b03865351c0051e47620d121a5a8e6a5668db34d5188990122adb81ba8f680db405a3f,
0x7a00027fec809e43a53836618741e80008f69cc9445e33067de8129a65518151a4b114ce3f589a68148278773f762aa39a6b4844c8accc5e910c6e0f91e643a225af94e126d347f06c0394699f00003005adeb5e00024c7f,
0x83833cd10c21a7c39efb3a12f690003d0a8e0a93d838a320281227a098e1dbc8fc1fa7e41d2fe6487e1e80009fe13cfdca224329c1b30c3a151c0026d570692a30009110de2f9281cd6399c8837a06a4152cc4f60281c519
]
private def c210_7 : List Nat := [
0x94cde4050394fb690003efa8c882a300091117c943ff07a741ff8003166978c0da1a9c6c80905a8c4a19c8837a003005da894cbe183018b483f0fcda60541313d3d00013fe510523f4f96d300086f17ec758fb2364ac9c1b,
0x5ccf400019f00401136c88348fbf7aa2033e000cf92d006f40d37181b06951171b202415ffd46250ce64b883b4803005af858a060722c733e002d202a4f6124e833a08b36653275015690004ff09e7ee4910e94ec30e8045,
0x20ab0ac20d9445609a4c855c420886cff09ef41f781f04cb8d639031c8b996301633e002682801ba0d5f781858f228dbbef0009c80f274066d8481ae60400523badd5aa6d5f7800314b20198341be395b0cd058c40c13021,
0x73368820da1652c9034da6000b7d6410120afbd715a40000400928b56aac02183f0ee1a5933ff00037c6f4d089cb180b0154e8b1c218eb1ce9c96a01a7de000cf82f34e0ac16bfe25c0080257f4d9600d26f596e35110101,
0xec1dd5932609b698005b324d3446f8de5b910808da322522ad12e6083684073245161341ab2db66002684a41ee37cdbc4491443808c3e5ba392d98005c40353a0430669c999b5f01e43886cd11be3796e44202a4c2d1c8a,
0x64c098000df1bd3422745b58c09ad182158f6893a0eb1cf68421cf74e44c00d3335aa6b4130008fc14827bffb484a699330a676229a589b15698899158876cc07a8b5b210c1fdea6689d14381c6057a6f45e7bccac09d399,
0x2c6aa605b90006a513349b6a00162a8f36d6d0004d094c6e6d980094e9ef8712121c0aa5136020d69800273524a44179a777b2c46a0d544125ed312e008d256f8822024167fae209e099640100249c95aab00860fc3b869,
0x1bf6ec0027a8f20cc28c7f53e05900af9944486dd00051e0e37e71358a378d5c37b720024bac8b4d6cc055b5b7236c6a2d486e39ad3000b6804563db90547353d1ac07530144016b72001dec7e50ece68f07744a0ce3fad4,
0x760eaec1a9054b528c80ab4c00143ca2014486684a7e2f760005b90236e81d83aba40a82651ea3220c0546d09a139d0b2d09f7480047e50e13c053249a1298349b7652b1c1b713ba40013d02a8fc1d83bdbab740021bc4e,
0xb980e01b5cb61ac9826869742ca427da600125d9a23b590b1d1bdbb358d81b390dbf4002dcc975916d2dc8008fca1c2904f0ee0299347f5f01340b2b4ba4002d31a5b17732c65cbb1b7486d8d486e3987544a86a046dd106,
0x9a12997c3060796e6e65cbbf46a41551e106c363fdfd3657f239edb0d20e5935a6000b6d6c8dbbfa000769b25a874112dfc00174946840bf40024bac63576ee2790e23ed82dc800b4c6981e839ba40aa8f27b1076e408dfa,
0x9e1d83bc7fc8602afd105c68040095fd560796d3000ba52997c03abf40580a01051ead31a051c852099a038bf40016a0ee3c4b1d55811c860001adfa26cce129b646ce40f2100052abb887634001c6c82da60200480628f,
0x8fe0e41d00d01cbe54692106d28900b1862c147220006ba0a8d20338fd276195d20ee3523f80d5f2be26012121c028d543e5a8366fd000b4c44c80c8ee366906d4b6b4c001b15a61b88906c0da6734791282a3480ce3f052,
0x518000268690d8acb3e80051f1281d9ab1b732a6611f23ad9f238008fc14827876c880f01ea8f6800472380aa812997c130a18ef33ed412f3509dbe440017619220109b38b3e80050e0e99947912a13556ba027591c005d2,
0x780f547b4002391f62596074cc84aba0728e7c9d20155b11acb9aab31121460008dac900504f94ce7c26095665b100004d09c1b33ecdb01f91c0047f01a0397caf8980484056470239f5932ac0720e83b28c8f20d828c82,
0x51b7f41a9e51d8ac16a00b014be6531265180014610524cd74151a40671fa194440ee3786fc7fb5e0357ca8c000a3008012018a3d7c03c01b1fc3b86d566a30005fab15626c451e66020cd2d8bb99632e5d8d61b910d4a8c,
0x35d28db3ad60224486f4cabf40012103451a03e670df1ef3448743e34a39199c425ba906d1a3fb453ded0dfa0011fc0680e508a36fe836366cd199cd1484439b0242000d89460dc448ce68f2250540ce3f04f0ef1fc0680e,
0x3669080024206812146b2901c1a42daad7284cd8433548290800644bf48906d339886895208ee66cb501980a8ff2980703551b7e8004321a910efd5fa0000400628d94c0d722000bf40ce3f80e51b7f41aca6014a1c1c83a,
0x6623dda62534c946113202455ae82a3494ce3f49da6813c3bdfa24db16194441be37ad7ca7484908002241b03699cc3e482952c6b36b180cec5c7f01ca36fe8353cad2958039022c9b3eec5001111210338fe03946dfd,
0x56a4c1d93990fbb1c002013feded94848d8a0019a0871204ca3f8770b2e66fd0006601f43f349446a32d30430785c23b8410229ead30006682211bb376c00fc8710d50ebe5b3814358b1ed30006662459a04366ed851b28c,
0xdcca6a89abaa7b31d93990fbb2c0009baa8d26aa882778ee8b80a816a6aa006cc0000589b13a5f0cddd980a13ea1d9c041d9600199b5f21c4357cdfa086d8481ec5d8e1db64ac6022a7d4e851d940006f0e81d30f364800,
0x6c368c07e2a5bd8a4985a2c516867bb2910589daa626b760025bac8202416ddda6d940cd9a6cb0ef74a3f83f082a349b33767020b2109f695698002b5aa1b2c1f83550e0297c47a02c1463fa9e0b3b2c0028dd971fc2ca9e,
0x1be3dcdbcd194643808c3e5ba3936500066990a3f80e51a0fc1aa8764c02826c7ac84002dd83366990a3f80d01cbe54692121c4981ab76b760003bb99138e6ce9cd121c87db0642000ccdaf90e5f3346fd0df1bc10e2128d,
0xde8909fd4ab33281a26124d3d2100004c0089424205e69c1582d8fd25dde85209effed3129a64cc299d88a69626c54321a96ec899158879082183351accc07a41d9449a688df1bcb7a215a347f68a7bda104c002674a4,
0x2063e563811029c86652875566d4d81f88936980047fb4c0340b2421b88906d339a3d331129a43f590d5a00a4840024aaf924249a515d20736980071b20b74a4f1a6073259bc816080109479d044ab752103836d25d64242,
0x51a03ee9049b76deaeb1051fa484feb716f2c1008c8206e10994b240d390800641944120fd329e42cb63c869084c92e900034c125bd5d62430f9b89a5b760038d90593cde4d30496f575b89a7b1fa485b8834998695bc44b,
0xa8f72d2a3a215e0024b5bb34c125bd12199835c6e5a62522bc57800c83748225bb0019081a044660deb20dd634b730909263fa69addc4bb97331bceb81f21035ca87d7405241037648135caebbd79af5fb3c57ee2bc57800,
0xa749083b0778f31fc1d8168ee908002b574a0593a00aa191e9de04537260e681054a92dd9bb087644a44c89b660d1e9497979c908002733311eeab6ae0ec1deabeafab1ac358eb24842bc1983da3d28841a2477a7ea4f5cc,
0x51a0d8d9b345ae0449d5a2cfb685924f7072905998af0002bcd382b05b25ddeca22427e87d2f99553457f5380289082184851acb59481a37334082cb72534c998033a6665199b78a6880c97ec77281a4578006697e999d39,
0x8fef39424950700d8e83294821a51633574024e4f00001a0593da8f070f3800330668ccc43a420011f8291fb15e1ec3e128524a45a48af0002bc8990122b288169a68f73303b8d71b92da218f388568c7ecaa9a21263f80e,
0xcfbb12dd8006db108d5dba00074239a250d2b51931aab4c0038dd288eee1c08dba0994a00033066925c3e929110b20e871b4f6114d990546f7f653377a9002887549a94ec1d69fb0eebfa3f9f8274aaea3800485732e5b0d,
0x6f33280049ea8f732e5b0d8fef3a651a6072c9826ba13f7330909135f3278004ca2264048ac8d6dc1181d47764804723cca000be6d3cc01fa498fe80aa504a4075a606d6ec1b9ab6653284a811a3520a650008eee1c08840
]
private def c210_8 : List Nat := [
0x3f54705780094e9ec7e9263fa4a5c384c6652084ad1aa8e00294113203235b6929c8e3f5a04a747e0d91633574024e9400092af3a65129c8ed01922ad2615028654176f50ea2947a88e804ba2c7925de94000e369e88284c,
0x73e24e8d3ce0284be3fb3508e112a3d1a00125542101070db68d00039a90a4f00015e6a41502f4e71ec946aea3c66357883449ac358eb293c11ce6c77b98046e5b0da8e1241b5286521a59203a4f44a599095a34e7e3cb0c,
0x44946a8e5ccb96c35d084d3f4ab1cf80a12a24e9404707aa3db681120b51dc2836098ce0578008fec99e703ab4ecc88092991d4a0001cd660cd24b87d252220e83b04f6b22a51b3a937f6a451c00127ae65cb61ae8426aac,
0x64d65acbd98a50100d74a68903fea38003a01f599095124e81165280011f94685209e7ed5a2b009a7eaf32ab944c06f39a6bd1332f48d7bd4b5c79ada02925480915887468000af09e7e63f1a90540bd39c7b251478cc083,
0x3f765d5a5983f512180ccc1cc7fe2341322b7480007d2527438d90594d340d95bb0011f82904f3f61dd5a04d3f4c9a51039b4c0028d1a908e11a4f5fd34b62ee6038b1972ec6b0da8e7e58310524a499b8547000ac034aab,
0x4c000578100254681782d8fc13dff8af0009ce3da8f250030cc547054a368d034b4d4680051e106892a383c077698d4dfdb76cc1991a5b177301c095b1972ec6b0dba413d59b9f0d351c002b00d2c9955b9f7296581c852,
0xa3c1c19f020f955821241cc068d00079ca10cf80015ea3c05816de9259421082260d9c130134c03b8c0af0000dc1c64134dc609480d665bd24b25121c405b80af00067c0312ab9a09b568af004012bfef0b00882c2582,
0x6c2131e7113202a0e46c9c01f6980019f4f71fc948770da31c39a175668167100f97abd8eb1058627580003707067d3dc7f25285d993674a351c0047e0a413d0b0778fe2be8d00b02c044cfc9606c44c8091551abb4070af,
0x8fe0795806964caac206db5076ec001d00facc928b676c8dc081da600151d479d606c7403eb40c656999484f0a18cf1ae36c6e1909833548ed85c01133ac001652aa1cc190eead4656028262830c80003485b0da83a9447f,
0x1a5075286c21308990122aa0d76b0201f698002cd1b66986a1d601603147addb500dc1c5efb4d7363f81eb7613ef5ab3bd816d075ed7437b9092ff3ac002ddab001a1a541b260816ec000c70e685c2fcfa6ce946e6800,
0x106890d28af35275a9ad36a6ec363fd470160300828f06f69ae6d1a09eacdd0a0e424c0457800b77468d3052998e850951a00049091b67b9a00239d280d36980054733ef39478360236999484f742136942ac09802941d47,
0x21ca3d636fc06e3d46f4354a4cea8250213fb100033966d51f210006687598fb3940a949b05d20007414680e3ad51d9b33548ed84899019452d8d35a60009044949602c4c947b3b06f51c00333668904994963ac0028f242,
0x22b2da1980f1f333b620006601f4948874f602df284d424aadd54b625e4064b5d2000ce68f241069755b8da60002bc151a48fc14827a160ec1de3fda606b748d2836c848936200b03cf955821241cc04578005092a80b00d,
0x34c4a40792121c49a25b325693307ca5109b33555814d880024bb33b4c0a8239cd660a3c9480b4f662c24da60011f82904f42c1ded33bd34c126e903451bb125537b7ca0780824109a9f1875a600048487126998d7c6a901,
0x776eeb0d0b2c36ed366800602b688d1b186bb30006c4560c05076c4000a37626cb07012594ca241c44db0ecb0019053da84954698948152424389344b9993607c90199ad8528a0e664ca41becb000a3c24037c829ed424aa,
0xc055820ed9600365844c829eccfa849546989492121c49a25ccc5e93607c8d5a6a4061a536c414df0fe1dc39b100accd4a2cc81becca91526a554bd9a13556b24a8143efdba0a1894914c35a1e001d7ba2a98266a6c76,
0xb144047cd896c2b216391a1f00461aadd1e9b380033966c89520dd56c246907329091906551a624249a664bb9b112c6a8dcb143e61ad891e8b1d6e811d9a0028f083a1f43c0000b018f95094a234db2c0f010976a9902ecc,
0x6037f4841aeabd578003290d216c36a0e6c2c048091591ad789480f098d014193066a8b049ba0d9a0023f05209e8583b077d9943cd2588069b35126ce24244e5536107083994d0f001288d30499992a86a90e24d0c57a44b,
0x12b530003149eb91ec1930648816fdcbca19b400067dbfac90d89ae1e512167d8db19b3c003296c283b6700099836cd36cd088a113df2125391da03242616582055ea9003ea4ca4a94416fdb6c2904fa863c75e897f66800,
0xd9c00159b0141db34006cd24244c8c2125f53517f3cee4202b670444f64a767d48a9352aa5ed034cb369ad8ca6d6369bc4674388029076c3f8770e54c2904fa8614578b868a161b769534003bc775534a20a816b531e63af,
0x6484bc49dfb2904f9e4bc72e3b48006ce65216f68800a9a13f683a1d9c13509044558e7e6627b014254d3129680ccb1904cc672931a905c6cdb31bd4d0014dd02d369794d7680007421355639f01425449b3866a13097a83,
0x9464a40784c9bdb48006d1088a10cfa7be422b089a127434dd02d36a6ab365e8d41d50d133000159529075496055205600056603f6953740b4da9aacd97abd4d31b11d43d882e476d8c92fd9484cc2b0560007421355639f,
0x56482d5a82f56e24ed316c5092ed112b2000749d2869b4c004018050005b0b60010fb69c493623821b668ccf57cac1597ba564001af82edac936d3001b3a9ba050b74d959d3559a36cd30d40c90d7908ea86844c80ae8,
0x7434dd02d36a6ab365e8d41d50d0578002b352907549605520ac80056767c07da02b34dc2fd369054d4262cd9bc698ac8007421355639f12a24d2212f664e90264de34cb3666d8ca19634ac901412da8c99552b4575ee159,
0x974d482a93d331981a62529d92e8008fd2882907734db30ac849954439b8cd82029740047f3a0758ac800cd22bed31a5b1743cd482a08f4794788344802ea6a1624848d33050da56782228433e9ef90929ab256489a12,
0x5fc02a8880001607b65d0f0011fa5128d0a41d83b9a6d993306b8dc4cc125424aa21c4987e9fd45536225d352034d9bc53741cca41bc82022051822ab01e135643a24604ee81a660011fce8642a8e0399acb648e405bc266,
0x975331a90553336851e34c20d86ecea2211d47b290161a5073801fa8b29430c0fa905a02fa2609740027b5084a498340a500019aa2c126e81160008fe7403ed0f33ef381c28f652d0034a0e2754a1c03a00983f522283,
0x3520ab6851e106c37670527cabe97f3ce0151fd532b408f63194d8d0d31222332445889ecb13074165c4bd99b3566e0f41f1a433868bed4ba001bc37b41c0e194d47000998d482a93ccc16692934c62e888006f0dc484266,
0x51fb458627b0165340047e51a9983b91320245520959944ce5861a69992da2194d01e3e4934ce29a000fd9241ff1f81551e107b4767047a6e8142da42a6cacc1c535e3467d3daf601efb40025d24248089918425446c5d47,
0x55715ea504d4a2ebd9d8973ac0024bb332b20a92133008811c94a8f4f602cac8008fc1483b959068112e964134c564002426691fc1a8903acc7d9c85b12eeb4ac8007da9746c0d934b25d9994d0554792133010611c3e929,
0x1b9ae29a8f9a6d4dceb034a3c9ef62129d720575d4cd9049441ba692613875debcd7af15fb9732e6002a7c76a193ddde09c7462652ebcb7949a5348002e22a1e2a5d0011ff2101601aa3f65b04df80dea459f0143caa4da0,
0xa9753286145261441d617b12ef20ac80099836cd3528c8ec9156d96081578054a4a907f2a4aa6a95432fd9fc0011fccf80b01807a8d5bb59a698eb0008fd904290760ee69b66284954484871261fa7f6664d845512d130d7
]
private def c210_9 : List Nat := [
0xa6bc68eb00033e9ee3fb0d82d4dd0280fa6cbda9a97b0009099804408e4a547a7b0165cc0015934b62c1b1733520ab6851e106c34eb04751e02d4219f4f7c84949fc242461094d45fce85ca80a0a41dac1ecf54d522a4d4a,
0x79db787d116e3c190002426612782392951e62c058494f65340014db3c564fd9242463f07fc7e3520aa8f0832e66941b1d650867d3d97b08ea3f908ac230849d0d3740b4db6f5351580000580c608849d0d3740a16e9b2b0,
0x664132521a659b33a66d8c1df636249b1bfb67ed0455d1da361041d2be5cc006d0742135092ac73f3336680a12a24cd3548a93529d807d6641182636c948414ac800d9d4dd0285bda14d9599242463fe9af1a59a36cd3064,
0x34b62c3259e06c564921231fe5cc0580c608849d0d3740a16e9b2b3a6bc68320004f6a10cf97b25211d47e92e43a4748173230849d0d3740b4db6f5352e6000b9d3740a16e9b2b3a6a03d7a973000e8426aac73e0284aa44,
0x39a9d8b98008fca342904f42c1dc560336691fc9b0af0720e9a4ca267026d090a17625cc0028764c02826869568eb09d0af001479983bd3400e45600015fab6abeaeab1abf586b1d642b027850d267e63f1a90554784194d,
0xb6dd9d80450ee9ee3fd0f2f600186ce68fe13687b26a381002931f2f60023f05209e8583b8af6734781983563e814bd839944d28902546ee2bc003266e6834bd80077a0f41cb348fe25c578af0005cc153300fa4a4e803d,
0x64c02909039081292469052f6000fe17b42cec03486d558c9805039081292469052f60008c2123f80e5ba20561ae842931f7ca1153d9fc0013990285b0bedd1d83af0741002927a6951e89d9fc001330d327691a414bda05,
0xe30c994390509a0295a4ce0223e563a6900048489918424bf97d00a02cad0bd8004f60e147b290d2c981c83a6809e9991392e6000b98af3520aa8f3301068903e9292f7c38220af000cd04ba522f613dd80690b61b5563a1,
0xa4859f297b7ee0003687361aca42f837656fdc0047f03c038b99730011ce4e20e7da0023f28d0a413d0b0760efb313483d07928994921226461090695fcbe9920140751e5348003a11fc3e80e2e6690bdca234c0e6664b6,
0x240461093a1a6e8142dd365674d40f2cd79cb28730ea892fb4003ed03c0393dc8d07041547b40c658cf1ae36c6ee01c2a47098ce13d1397da001fb9a6072b369ad36a6ec34b9b268e61a4b98007ef1fcb9c737da16d093a1,
0x42e849d0b149ea8583b5839f44e50b800700e0c851152464662444635485c001d00fa5cc27a1734c0e566d35a6d4dd86ba164c134b98007db1fc3687361a85e9ba050bfb429b32ba6a0e966a881a802b6e2f61fe85c003ed,
0x6573ce9a84c126b346a6dc1ffb79f687d112ea67d84e2e6001fbd3740a16f68536a6ab346a6dce0c3f00538055891c26bae7ee001d084d558e7c0509312ad519c6320998ce5263520b8d9b66377ee001948690b68399203a,
0xdb83f07ff063ac03d3d9d6000c35d084d558e7c050954d2c91930477da0001d0406652909490591a9a40047e0a48583becc9452a890a170009a4d482aa3c20cb983d078a3c05a1709efdc90118424e869ba050b617f68536,
0x20bc6b6f27b01cfb4001d60a48583b0777da0f38728f25202da03f70a21359203a6652089c9d6000cb4263328f24e5fb8008ff43d3d80ebfac076590822d1217a1ae022c9b3ebed000fb69ba050b7b429b2b32494d5668d4,
0xa6ec363fb2609a139f2ba142d330bd9d60011f94385242c1d83b80ad992aa3fb264f76a02686901cad1590118e60010b9a93ac48490113230849f685242c1d9f2afe5f40280a4db3ac001d0d3740a16f6853656648e9aefb,
0x9b5295639f01424c4abb04d21f59303c51ed031b632c6b8ccac8003ac0a8d25880671f90b85242c1dcd3039d992a9932872424389304d0153326c44b5e8ad2c50f9023625639d6001478419d634c0f41cc73352b369ad36,
0x34c0f41cccc24885d86ba164c134320002424808c2127da9a40015924885d86ba109aab1cf80a12a9a59303ce1ca3c94cde664130ac800a6e8142dd365674d5668d4db83ff8371a01e9ed0b800d9bb40acd4861ae871bd49,
0x2303c662959000ffa3f12a09eef55a81115e2083dbb26601f894a7a082d44d008d086ccd9a03b274c923f84d0b3184ac800692cf43f0af0009ce3d80225155b351988bc192c70af34a5cc1b1d609f1f8d482aa3c20d34959,
0x3f72297304101ca1d646f09320686f8d420b338b98002b24b801004afe9b3785802543506aa20b082be4bb30b0420a424ff202a3027ab502408408ac84e89b9639d307810c209ac53cc91393376a2804e893346ce0a26920,
0x8f4edcbc9790001f84db9942e000b98434e8058eb1242467edb01085c6039646f093274d00a9e2e600251121226be8eb0004e45cc90920226758919fb5cc039646f093274d00a9e2e6001332fa0660593a1d600128892123,
0x692fb41983b668c904d84d9eafb4003334d240520aed764c227753226026826d335514d031b9a7da001afb612109a4004a23ac48489918a700597f266a7350005033a74cd2fd47fa18165de2176922084e97074d50428d42,
0x64c1650ba9e6924a44eb9b2e6000bc9233f668089a69066cd2e6841076c9026bed104ec8b809b2f2001a4cf5136fb4004a3082a1cd000a7da20911bb26105c2774cd13692c26b348f40ccdbb334d24c080ad08823a0d0000,
0x761a594973000564d2173004012bfef0b0035110584b045e4d00434e8085632b53a4564002724d20cd3a01e042b21630de3400008990196c5e4003fe8fc4a82904f77aad5ff8112e64a0bc84307e0d59a2870151e82884d,
0x76d81b390d89a002269a42f2680d00004d921095101692cc1348829fecdc2904f0ee22044b347460f02db2989a001ff47e25414827bff42c1da511d624244c8c2125fd2a80a479082dcc842059ccc784107b08ac21bc4e5,
0x9fe148279730ec1dcde9a00011f15b0450169ecb980007a1254b159000190179a70560b4ac97325c0080257fde16006a220b09608d004307e9d010c4d348b18e90de590079580690dac98320004d92113c12a660cd121237,
0x26c7f00026c4ec0089402d34dc628f23b3311786c0834425659d1d04842226ca524ea028d01a952d1cdd804f42c7f2661a00001a436b268e6002311bd8f85cc2284f4f6ec00585658cc98ec04d742a58000520aeec0de800,
0x12e94a7fb6709f21c1c83b6a2c919709509a1a4363af93800199a6f26521c0018b50062812c760007f0011287fc9fd9bb393a069841a4707a5e67fa696f07ed4b000affbd6c00d4441610bcb37b049a642833210ce938487,
0x2ba0023e32e04a090055a1590b1d3e8e51c60e562b33d049f2d109021c43484132b46eb62acaba94460d7d495fc64e62d483f6554aea295b34886a95d0015ff7aa70b0035110584584ceac10d844521486c7605a6619c883,
0x742a80eec9e0013fc2904f42cf9651212938002311bd2e6aa027cff352b28ea1dc58ca58002494fc880d22b7340000d002a348a581a035938008943fe4fece99cc5e34c20d120974a4b08bccff0a413caea160ef2498fa05,
0x986e40c4fa5964e473350599506a050f0012f08710d409c78899185f4bf80c00a9b73140005209e165863aa4f6135f2c9e0007419d03612e9ec058254f20dd3d01852d270d4aca93c14827a167cbb40eeaa152c001d805b,
0x82f9bae7e6dba1745f03d93746e80047c9b61309ccfaa1e0007b50f0480293d499598130808e69f6b289b88902cac5a04bdc1c7831965640983e1b633cab84356e35d5d8db57e38d618e758c07d6497130bc580e0023e4db,
0x4f6c32038008c46e82227b0160953c8479fe148279733740019b89712691e4f4ff7526a42384d09d5093c32e74202f2bdcb0ba9eee65ce98a49091c07590885a0632c678d71b637e3c48489918a1e090051619acb3337905
]
private def c210_10 : List Nat := [
0x1ec0624f12121c7f651435249314004aa95848e4f0003a00d63e02552d28a5512180e000fddcd52c0014b1ba80e11d3c00b4f60d99b89393c13dd484d09c1a4364726561323d4fb26e6e80030c652ea434c9e0013fe4e04f,
0x4f4cd09a08813a6f59c4fe8f8114320001520983212d006018ae82b34a68001128e306619cc5e1b436cd30d41066e8151a49fe14827c0793885a511219540d9861d004c0019703806f01c19cc50160955b407000b223ea84,
0x7c9e808a7958a6acaea7ba546d86e6435a4050dd0007ca04026a8b56016d8fb1c080574004789ce1342daac752ec159933152002310640a413d5a80b0229ed3d04b07ccbd210480c80023c05109aab1d480a11accc1f1ea,
0x234459ba49c00133e6017980e002bfab8b01612c148437410cf528b68a04046ac868e37820ac54f404586000484cd01f2376c0d9c8610d99e6e80026d0c82a42904f0ee6e8f5345122235d504d7ca9ec2584865a19000242,
0x9544868780098a10cf528b68a04046b470829e808ab54f013c28048901314002426680f84409d4f40455aa7858a13c285ebbde6ae3c501bd8134db5ed756ab1645ee2680500833807f01e4e3005fe5e4fd2f7b9b31400108,
0x2621900027f00c4a857bbd10488c3db3092e1f89486434ec32628a90a413c3b0772ba10cf5345122235a3baa08213434b2b0c80012103e4f40453c2c52bab206f1b61eb43d0b4a2954480908fe876574004b799e6e8fdca2,
0x7a42e05c0009993048c014559310f04c40006e9af35c219314004d260048ee69ff826574004b799ec18828a9000190970020095fd36a6cb0069c0312a57e2bd1058466160a421ba0867a9a288d46ad1e433610828d93d338,
0xd5c460fd6af892e87586bed63aff596c07ebb0761ec21700017630560c414be8000180293dad40963b27edfd2775219c5492ec0016edef3a54aaf700c8f82a662eadd5dabf586b1d64fd85c18017cefc5c000a285f4bb3bf,
0x5a990cf104f558efc002dda5533cd58102024166044ebfa05076ad43000015ac6209e142f5df737aec2f65f8a9415af6df91708906c0da58b7bcd59d2bdc5da3e04b4f73f80809dbfa3c07617d2ba5e662124b9a3ff56b04,
0xbfa4d2a4338a93310002dda546ac06010bfa1b42904f52cf9765a120da001d80690b61b5563a96380509a2d067079c2031f0da002471801b4b17533bf0145f753ea8d53aab55eac75b528349e57517f49a548671525e9000,
0x1382b9bd558ea55993337a002474cf9948d5df8004761ed1012867aafd1112a1b4b345c0004ec9b495128668cc24ba4211021c3e87e07c9e808a78170f48368da77e02a6205209ea595a4cc4241b4003b0a941a4f2ba9,
0xc2b8cf0b635c798db1be38c738ea0163ba3e6fa963f34ca6f8002c735ef48bca69d5a7e4fc6ae6d5abc82eb06e5ac6b26b2acafd5fb2607a400269124877ab4fc9f81ffab9b56af46a7ff583728adac472eb27f0fd9303d2,
0x40a2256a34a10288dadac726039cd7c8c46a9a660b721feec0002ac75202897a8337c002315f7bf17e4de85209ecbcde80037b1f190b2f0158171f6145a8ab30363d3b6747039be112d2a7e88137a001d81e07a488daa632,
0x14a0c9812f6b62251c1be0a413e3e4f27501a43680037cec02747c37c002474a64708e0002c8370efcdebb00a413c3ba1665b34826a1275523446a3520ad29b94a426a43956afa02c6f4001be09a13834a0d8f4c79d800a,
0x942bccc06d0000440a27855d18023810080a2c3200004c6a01482c05c190d482f37a1b4010044da0980000300c9d8de8001701f43f2212529d93686d25558c941ea08eccd3c0870160453da7a096110dea241b4b1c772d4,
0x4f49edbd0110183f4be98000041483cd20da00267905400406308514261343206d4f40453c2dda54600d580c35235454ca286e3f03200007c0e81d9988c02bc055190da001213336f3254368110281914c84f0c80013d3bf,
0xa3c1b4c003e3d49e99a01111021d1b97694c5f425a7b0217f4762d4028be0809119a4d9c7e064000030052d4470134271e28c25d90054a9a4e91009760006f827a9940280269238000ab9ce86137c00199a356c4de42504b,
0xfc8843202e34d47a52c5e448415001012220f41cb343a08dcbb00b4f6b2022db36ee028872885f2058320004f2b169500c94c5f422db93f2a6c2884d6265d8002426c41253db7a0160307e97d22200131a762541906e224,
0x470c300581160e9e94f83a0c01d98d980000b153c1ab0760f203a7a6680504389d532e9c27b0c0009099984311aa2da381008318d3d0480229e11c000afec315fd801ab612c128cb480493c44d0786000026d91c4a11d87d,
0xb81802d84b53f1f02c3aa0009e0240474f62bc0800c11aa2da384060e14827ab6568c6902a16424dd5860008f0c8c28b07000b1d3d1b44700003202f34e0b5ff4cf4c64a8578824461ed984970fd2dcbca008c214426980,
0x9d1863c3aa3521318d3210c281506aaa02cd71004d29a6279df80091a585ae0fe6b8001d8058754029570619cec68263b0000ea8d484c634c863d205424dda4686d75400230c620a21cc9fa9f740181d800015ec818c998,
0x3c4b21df9b86180002904f7a402a011a9098c6990b2d0c285826a1253534a46a007a400057998096c8596a1642528a010007a46a42631a6431e83086042c8494fcd291a801e900015e66025b218f4859094a27a4001d804d,
0x7ccd13d08810ee91ce8610c016d553a78c40504e85837cd2a3e04d2773e8df000331479a4db539a8919a1d0590220439b37497f6a5548a92ea80024266621d8600b0229ed3d048088f49d804d09d1e1d51a90980296a321,
0x52d1ea3e4a2424ea8001be024040062780780ed9a08810ee91ce8610b6e9e3109d2781602b349b6b20d5b2a8162b52fedebb1e3b0eb8ed3c17b2c82dd8df7b6f79ab0817b8e804b98a5750344788c3fcae8004f6ea8f504b,
0x78cd14b4d27a41dd8fa066b81b51bb776b800246b5c230d7000462e108018fc8d40c461ae3d20002bccc1ea07ca5a511185fcbf090bbf000ea8d4bb008a12ccc1d039aea80047a8f884a46ca40daec0000af3307a82583e,
0x68e04420a7a61800136b0cb1c5742904f6b8048063e54f0ea95b0514240ec3b21691b2898c1a9401348ae8004f6ea8053bf352d702284b3a0660e6b5c000d701da7865ecb40887642c1450929f9a52350035c0009e808a78,
0x5ba1214293167022516baa7461df843bf0001843050375400116bb342d2aa5124f45a0015a2b642c84a5135c0011e028b0c6b89e808a78078cd04389d74ec300003e074d1cb808d086e9d9a09d6b80012133364612046a78,
0x9512a890c02000aa1d358f02c184289d3b209d18f461a18165de31c2f5889dd6233d18921b6253f67f5bfc020009e808a786b80f00e2969444624d2fc07e48545afe020f480024266610c4388d516d1c080415909e808a78,
0x2ba00110128de0efc0033092e1f43f15d05e69c57bbd446c302904f77f639e903e0740ed43b472e09e31088d08604808b34938b216389d35901d968458040689ab9e74a1802dab22ba00028ba642c84a514070010090b4a2,
0xde64bc4987d50ecdc2044d000028062ae6180017c2f540ca89ceb9f25e6f800276254cc24b87d0fc574d418005e9b4cc14d39a6f99a1d001822043ba473a16c30c6274e1609e47c162101441800002bd86198300000c015d,
0x64f4064a840988481099fa6cd1340048d948706620006aca2c9c495001581552ae06c051ab27a1260ea77c8c0013a991c6a06c0e1ab278e4224c9827a9deeac210996b318c0048e94a70480a13948be0df535a6d4ddceb9f,
0x9940013d83898b4d69b53773ae842884d27ee7e62800e312fc6daaae429e8263b00b01e14fcc500123a52905202802532f89a14663084c08e0e026a134f49ecdf0140217f2fe9be0013e42884d61913631c8c0169e01e038
]
private def c210_11 : List Nat := [
0xa6b4da9bb9d7435382688773ecc84a9be001c625f8db5bb7be6530d8c4ad858debbd97b6f742d230ba57da0061a00246b040db0b40030d0c1b4102b182497347e2e71ff0b50030d000e755030da9ca989930d0001603c318,
0x37c000c002b05869549198a3d17841a2489a6a4df00c4f60d81c27861b185d08580c2aab90a7a0993ee79337132225d3b402606000007d140d01d39309e4002474a54013140005109ac318680037d31405a7806e11c1c30d,
0x98884a8a00059035e88a009336a091cd4a22002693633f74440046253e1da8800055285a541d6a1e002474a598a70480c618c52997c05109a84c3b4a23f717e2683b084c4a790004f4c639083889a0013b12a692574cc1a8,
0x8c2e8a7ab284f416444899084e81a8a870d227d54130a18ef0c09837a22a9ebbd328e2a80050f02a0593d510084165a8a8744a1f5a0130a234d6865367794dcc0983746ed85009f28ef45eb8aaa2200288ef8a220023d47c,
0x666cd24e045b1c276010aa0012dce0cd01ee3e163ac80220413c2c551610c1fa4250e6ac0a4c02038fe541fb306001368aa0fc20d988aa0006f8161a58bc6628f2249e4d7005a7b06c0e1ab09312e91e8a5110c3c1428811,
0x1b6740b987642d331092b49b6044df00091d316529058c24065304d5f01313d015028a64c180015469c15bfe254cc057bbd92e5743e87e4466a0c1b5c0240456427a58e7c8208eb3e143da397050ea7c0b62111a10c2cc83,
0x1b7349d80004f536c262127613306dbb000118428a1299836dd804c4f4c60088384f0f4c0071897e36dd804c4f4f45e9815568ad90921691b349003d1000aa150a16da0f4c004620ec85a26ed0542f4400276476574e687d,
0x50e0d81c28b6ac9e04b93774618687f214f41081d3599d64c1d80008c214426a9a306000551a905e9b4c18aa0006a0162762ba4a8df0008bc660c19be34af45d847c56c13008a7a3060003b2167a6ec008ab442523666200,
0x4f660c2ccc57606a4e69a5b160e13c3d1b18046c6a7a098cb597a1242d234ab20039a0038c2cc1ccb280b7214f413196b2f09a85951ed07a20013b23b2bb25ce687d1b6b20e85b408a0453d04665acbd09216998734000af,
0x4f4b1c209f02e0a1da38430344d446b3473ce944e85b80eac9d800096e705d80110389e16328707ea2d9b810110b20c1b3436c8041e64136c0013d2c70823ac7b97089c10c80e3f9507edd80004db178cc51e01403041a24,
0x92f39c320ac07a0e4308601b25db8c012022a7cae8004c66002904f37c2a8e682f34e0adff12a15eef59815d92e2091187e36cec00881c4f0b194383f082a2d9bbd20204dc44242666b20c18480b2a1516ba3262ea855000,
0xa6b4da9bba10cc13586b9d73ebe25308e1264bc26460670100888002228ee4b86407a0e43e8d93a1c60bb012022b21639f23e0a7c320002ba6978c535a6d4ddd08510cc13586b9d73ebe25313f25e0423728d08057400111,
0x20ecd38d0494f62b0000ac2ec02c0aaaa158003409760b05cd5a205424bd6459c12ec0023129b40a8497ac8b3825d8000ac3a0c8c248ac001055638e458a02d3daaa092058e828108a5740048e98b294809052ba190d2f18,
0x37c0023e2a808a1313d93c5112040a1be00139c309b60926013d8540cc032310ac0b6041588ac000cd121252072d1d222946fc818db00007a12591980000114203272ec0038c15d158150334620b6815d72b192522c44106,
0x2222b0d2f18a6b4da9bba10a219826b9d73e4fc4a80b4f20dd9907d10ece8c00471580011dc970fa2b0a683d072cd0e80871106f82a0668c4e85d705b158001ceba40c21802dba78c41602b1be014031442c84f6aa80b5b4,
0x2f26f80022d8c45cc2c80c39a9ec24a2d0001dd0b4a82f27341e8496e2dec8722d0009098f83908ac713d84d7ca7340028d66e740440890929ec0580c020f955b073424859d1af4950818df00091d316529c12f219088800,
0x242f446bc469a8380dcc4c79c00163c3d82ef44004a8952279d800091d314e0a2d06c9ec063e594c144268406269080028d0209ec248383a09e43e81172b44028a2d0008ee4b87d2226f91686136c0f424b2242c81654371,
0x4012666c1192425851680073ce89d18920a2948483329f010943b3e4884bdbf2a940084d0b4d87a4001e72169508012a4999b04648a9202425ede8cad1af11a6a0e0373131e70005511f1e73b04009524c9232324566c120,
0x7caa6d3d811093c614c1a592e444db1110006f8d2d8be316329ad8da6d4dd2122d06c9ec0580c7ca9e55b0514240dc3b2169b0c625420037c00146a2d0201653d8490707413c87d022f484fbce66402943839084c850b4a8,
0x53e145168004f602df2a790a20dd8c14d0008ee4b94d0c81f41e8393a0ce8e6a520c28b6311730a8028062a95109ed64016b681900020542cd81ba4cc1f48b4000770b3188df00091d316529052021903200037c1520a866,
0x158148279113526f8321a5e314d69b53745a15262a424f61241b0383a08943ea8866413197a169993488c1212f6800b0c830c80004f89273ca200000b018f955b21242d331210008c41d8a684906c0e0e82790fa02c08b95,
0x2a9039ee1c345a0020f98e7c10b9f38c62220002886609ac35098aca6e81a9b5355ebc1882b5d170001ceb9f12a4fd9900b06ea3c560004761ec942914e6cf4d412a1709fcd48aa000efc5502d05c69948c5e33147841a24,
0x158002528b88f0e84d35370c218103536a6b2ed669212263546ba2d016a3c1c0376dec610022d00129d7ccd10920d81c00d51a7414780f44ab3ad9ef81e44150ca548f8db6ae4320b67e47dbae9f0bf849897260444af95c,
0xa02c1e654950785da3e20542528b835cd45a002402aa06c0e1ab28f68024d239309df3a81d3324a2e0db21fa45a002528b845a818d4cbc59a6986a4e20b09dd0005bc8cac47e0ff01efa9834db02a2e0003a10a2198268ac,
0x4330c622ef7df03c8e4483390002544a9248f48002aae433353b920231be254cad40d6a0899054330c61ec7c1fe3402db204ee000861232332ee5412024bb79e700099b358905a89529dc004780cc13586a2d016a3c1c037,
0x1aa35ce400b018a3c1c037994c619905412a944c0323072c9da884d44af956edebbdf7b2f6dee4ef6a10037045a00254293b9ac107fa770012001b038092a36b600f01cb387cbce7a481ad44bb24046109913dbcbcd3b905,
0x3c11340044d8fa0d9fe97e5ed6387fb356c691cbf00040a16d7b3a420e3fd23c31870386268000a819a71402000cc931318400f5c004d27d24907e0ff952035654531cd65966293015c19822057fa02e3ebd30008b4d32cd,
0x352b346d9a61a900a2697e40d2f0921238c0b28730ea8930d47d70615800006af620e3fd0cb5edb80dc2658e51ed023e1300b6e9e75ba4133180004d27a649023a8f68002d5500d26134cbf17e00002807b0d618b52feab1,
0x31a31210bdd48f084004bf1705f9169a959a36de9cd208e48d0b1fb62b1f10084c6bcf4c004a8248858fdab66cc02e3e836092d8dab24745a00152aa60cc0355097e0001dc2cb1762a0e05c0001594dc30860a6d4d45c22d,
0x35e310cd9968303100012342d1f18a84c402d799f0009508b49212342c7ec28c7c56d9a5ca854402aa1af037084a1df912f260cf916800a18ef210e61cce554aa662cd0fca1ac3128e2d4700e17f4fc80055f2b06fdee42b,
0xd73aeb5debcd7afc8df93e28af1462000564c0d073f2001522a4d4aa97530df8008639a0e8e67188944cb12f260d41d05a512f521d7d49a943100050c9d8ef1db89927a2dc5abcb32c001f955f25e4c0df9c06a10ae179ae,
0xb39675dcbb876e2f2158005501d9f900e9520f424c6c8420026dc7a0ec7c02647d550cc81b00d4a27426a9b883000334be908ea3c0581167d348ab2251ac36e614cc06c4808c47d8901d909482744e566d85407b1b0626b8
]
private def c210_12 : List Nat := [
0x67e514000b8189ab6ab9fbd5d56269156d5e8946b0dba81ac1214ccd624808c1fa1fdaca242b472b352b78110a90621080d95211c24c2b6f8daeb86b8ae3ae75d6bbd79af5e2bf628a9a2008c400165aa0d97a85666cd59b,
0xa2f955a3950221502c9453f6cf9f48471880026915644a36cf95409993508c0fe7d33082383628a0f5422428f81d9f954837f524a413ea94ed52ebb428a00026040664df04ab5067e935210008f4d00260406653744a89c,
0xa6ec49ca84d28a0038bcaa28a002528c4014030079453525589212342c7edb304765ec54262016bc31000156606420ab000950a354392442c7ec1b0408fad99978610a20f1cab210a8514003d3a6b6329b58da6e8b4d48c4,
0x28a0017a17e40c908001569553441b5b351a3ec072fea806fe9ad36a6ee55d10594a8cdd840976a2e82a0d4245a0025fef817120d9684937e002d40fda6adb69b200a6ee54ab0006bb17d001c19a0516d4121a6b28a9b039,
0x7caad253c040228683b48245a0025fda81712a9213e54268b00028f0165140500f50ea341b04094e484934a270e0e47ee4528a000a2a2d0a2134fd0b894469921535b194dac6d379b0800e09019c2c4a535a72601001ca2c,
0x728180a280094cbe006a2ca6b4da9bb9509ae504ab3206e1098922c0012fd7b0b840c5f91600028a0e01bb3212a8b0064a78088689090e0ed2898c1a6401360a28004594d6c6536b1b4dd1684d426e525120034d36116000,
0xd81c1569a36cc7da545fd1219b9d012625c24ba022336d941e02a872ce49e381e558004a780a5583b0379049a0004bf9782e10317e45a000a29fb6bb17d001c12024191600a01ea1d468390740da713320a21344ab18,
0xeccddce0a0138e8d818006bb17d003946242541d3324d0000e580b51ead81b876630801aeb6e6de3f492b0639600253c7d24c1da5304c904c6008a00608d747e9cb000f95caba2568165000116bb55eac15694e9a10d156,
0x484874cc88c36c732d4396000ab1fb6ba8008290120c8b0ab00045b4d6c6536b1b4dcab0510cc135098b8998698e5836070a3da000b4d0c0d0036d1fb346d98fb89039a2323f73c9519b89312ee80ab000728c544a893,
0x1a8b00022c67d29e68afe06c0e0788f21f63e8fc3159c33303b8db34cb52710e60a31398190140cdb626112458000909cb1fb3308091534cdb5b703767c001aec5f20272e53afa06c0e390b15cfa1d9343120b60ea3a22c,
0x94ed9d0d2186305140031567c43934537a6d4d566acc1a839a1a2680009a1ca84d4d000268af91e23cb90c4ccfa8193433e0008b02ca006bacfa53cd15fc0e0788f21f63e8fc36d99836d6a0e689c44a2658d40d63151aca,
0x16e2d5e59960014dd02ed0a6c3546bd35862bd0829202f64636f196000e542886609ac4981b9406c255223d79553917f03a352270052847468b4981962ac000a29a92ac0280600fbfa8b0fdb5d400414809064d00e01b847,
0x6ba0023eb3e23091106cd87403507b25286a948002fe6d7122a042b67c0026c4a434c9a0004bc2fc4200500f5fcc048c22c000c567087642c1dccb3952ac14426a1221cc4981b945e80d84a8936300e942130a18ef1db8a3,
0x30228c5abcb7d200049897740f5c003326bc945e98009b06986a0f6944d01b6435224932230e68909108cba06dc1342632d6ba002551a99a88b2c658d4a4144e9c316ba69a661202270d6230e04a4001a03f765a86026370,
0xb1b630bf22c01e6a546a52000d746a8d7862d74004d4458d7490213226461d12fa88cbfa2400da80029fb8dd3a274debc2b66efc92a04c9af20cdc35d0010c61a8e07ee001ebb376aca2024c837d3430984037e4001de3b7,
0xcdb642afd8f378552c73ec66ecd520bec00024c4cbe67d8639f60008fadac28a44744d459f8a04a4001aea52242498874d834c3525136c8626a42611f4d10d4078e1bfa47c0053740d4da9acbc1aa35e18b5d0009481b35d,
0x50e0295400de4294a9b86140d4da50d3506d6a37c4d636eb38d30d46ad0c449e6ecdb57cde1547cc634c742423e000bf58cb1afb23ea52434948000367e4135d13ec1a99a0e8e67abf9b73743d87c461f6000862fdf37434,
0x60266c002525fd1219f36ba80146cb03aa82cb6cb99fa8469accc837af332cd120b3707a0f99e336339f719b0004607da684a4001992514c504c909a69b06580066932d9cc2a0594019cb38e707a647c9212342ccbc26042,
0x3709880028d01e038bf01133e48109918956e897f04913f501ab3517af506a1252001362519a633e000cb58d21c436c64aa6e06a42622c65e1dccd80032c66c908fd9b0db0d31960012a8d484c65e1dccd80a01ebf88c116,
0x1a4344d14191a200241b2d092948004d89446991500066425528a2a242bd0cf81133e001312523528a800196a6e1869b47da6bb41151a932c0003b85962a9a0004bc9a8044cf92042644c8c3a25f511a2409f01a39ce84d5,
0x68191debb371a29525200a01ebf9809161a4001cf3a31203440028d01e038bf22a24084c8991872abe97f0544a4109b53f2ae1a26b8e88d0fa18688d787ba1341c1e83e63a1752618c318004d488d120dc8e6d09a0e0f41f,
0x1a431a9bd36a6b2f17a1a924084c8991851bbd17f00f01dc84dfaf624b3587cace34cd584989748e444ae15f8343180019f18c318001211fb361b61a61a4000631a90992f1978111a484c8c17b5fc948050c6001360d3402,
0x4004158ace10ec3490310e2ac318000d2a6fb429b1a9a6bbd17a00d2404636f0d2000e542884d424e51ebb03624bd04a8366640e942130a18ef1dba5d16ef2c6900018d6350310eb1866cbf22c06c03cd4a8d18c000cb036,
0x25155b3366a8bc66198e6510689332663158148278c428a3181c03766425528956400dc1e990e3f63485500023e184303182ac001ca39509a47c003707a648609cd834c3480028fade02c8fead3f7abb57eb0d63ac9340c6,
0x6cdc5ba4e60722b0002fa5fd2e40a49924af446d0db34c3507b2bf898584dcc7a188001bdcaa6fe0e5fdce609ea49f28ac0012dd4a9a74e6ce722254154000321291540bc1582d7fc4a857b300f6190000aa058696c5a92,
0x1fb0d069000c88a68050145f0318000ac18c126da038590dc408039603270560006f72a81c8106fec048b0c600191268caab682b00022a42644c90b95a6816299ba2a64efe5a0ac96e2a9120aa0004808c0ac18804146834,
0x28a697f28709ba634ba9bd2c13f4ac78d280b4d32c4b68514000aab1480082901b12e542884d426bd25102d34ca466644b1aa3707cac7022a3d628f415831869010018c058211a1fb0d455000534b20050141f0c124b44a,
0x9780d81c35d44c3546e28d1f534407c3d5fdbe2d9a198f91e82d9a6092b3a419d01e43e03ba541253d09995612e444aa15c2bef72071c3222001adb360733bcefe8974fa204e687223a1b41e842ac0014aa00202a7d7d015,
0x5adc5a49560661f19a0a40009cc9466a2234d69b371b1c0ce9cd8f6694eac895634c0e543b73d8c0287d43193b9a7344469a999ec90df1bd64eca2dc83909ecad0c338329db516a40290520007f6d242789b73055800492,
0x8426946b736ad5b29b038c4c4ce9ab286a32f313a53c518a7153780663406500018880080a9f53cbe80a29a5fc8346200045484c899182403117d2fe0b00514f8c400051699589a6762a9a22a42644dcd2faa700345202b,
0x1894cac4d33b154d1152132264609039a5f50f57f00d0283281582d6e2dce3c83a14800139d56014328d30491a14d9aed35aaf2f17b4bd59cf3aac2191f2722229f437320c650006e2dcc1c8d0000fee3c85209f1e9cc035,
0x4552d089d350254d9b88c496e4621e8d06e76d4d54461940006e1a71b511947ac5356310000a42424997a4a24554d4169a652362900101a6d33225d896e2341130d51b8a7c1ce2568e04543e24c4234b11e22148002550a4
]
private def c210_13 : List Nat := [
0x6badec7d0396fe2b0004921a00408c28dc880d50cbe58f813c2dab11a4001fd85209ef95cc292134d2465000194800829011a40b4d3291e3002f2253551f4d9b88d0188460560ac000fee5104f4272e9cc39a5364e469000,
0xfee515b569265027a132433503e0339cc3959a0605bafb40883b8f22a8000aaa6e184300a4158484932f49448aa9a81005aa4480d366039106811614800056532b134cec553445484c89b9a1940b54880b018a3c69038,
0x2303e9cacd16c018072db3734b7621219d8d431260b67314a508c831580026622668e4bc6511623291180ccd1c83e56eccea18865230b673ce94a09420b6ed0650009a3276d98fb194001642c7c98416d99189993387c8ac,
0x92cd0561012f244c8ad3299910e998e41f34d2209126c07e45b0fb99cddc0783551a2b0003735fc0e6a000a66750448241a84741cb03525ea0c5b0006e23417d039a70a1e9cd690140529d56abaf5ac5658901b62865213,
0x5224a05621a24249a6622616d62880d896e2b201c8e550eb740501199cb1c7c8aa0012da99533a682d9b88d00660e543b4701533ad68f906b10ce821848a955ce0b6000456218e41f3106670fd22403db028d0682d8004aa,
0x23201554a302c10a548486f8e048b0aa0012a0520d81b2696490aa0240416ea8d1ca3901a03516c2b090926602ddc8d8a400162900105b12ddc81b01426e554de8116c00222c4424a4548cb771a0482510ac0002a8169a6,
0xc3b89c8fe1c0c186dcd32009a13dcb0d0001581424a109e4c028b981940016ea8f36a2d8001fb1f958182048022df251842166001640b31580021f0da1b66986a4cf922afe189242467ec7f8fc8f0dd82886661a0d582012,
0x6810999b5f51ad8d43e1ac3c03c0762a9a78a4686281a0001bb035084a3543b7401e038198b39a6ccdb1b5fc358ab0f6291a18a07e8001ca392228d2000ce4490b602328c210ca0906e1be4458808fcdb8e76a8b4313133,
0x1a0120dc37c88b1007e24b1ce3bdb1b5f6a8b431561ec4c4cf0ee2923ed430e6280c024b0de27734c802684f72c3bc0056050a13d0b130732340000d022cc08074a90660d1998ca6c61207e3811940007e8ff4b0d81a5033,
0x2463496e8ca02402d3fa911940006502d34d2da20d321f94cdb05340932843085172a32800491692ef4560110f94ca51d33a6832820a871de4598100e9520cc1a3331a0d8c240fc702328003740660d199a8dc3403c074d3,
0x34f4ca68ccf8654cd128d91f037a9a0fd88568c8f24bb44d9ad0833068d51afa8d6c78988780ec54bf61ee2961074714396c4e13d04b201fa000fd9fa8f0444003051f847a193601bc0d16f28d01e3f4000aa1b036667924,
0x1de0020f41f34251400119a6403c075335fb4d0a12251b2cdd8443187b8988f8dd3a389c302de3a4e595b08f0a4e69900662840016ecd31d23487a9b58630f5694a03a474497a4b72c508002c858c3946f43123200252aee,
0x230d9819834666a35b1e2ac538a0779a71b0ce618c3d44a3ba229d3942120dc28f9a6044072ef1de000a10115df4c8075335fb4d06804828b66c77a251b2c221ed9ab3365ecb3506f892c778009a63bcdc59688165ecd599,
0xd82548ff03cddd468352840007782d523294941202464607e833092a16508610a2e569a533a64bbd750141de0019a2936c12a41c9fb1fe7e999b772640d6351d00a81a04939a1fa002dab4977a9fc3e1111fa48091f15,
0xe0cc118d816022185554151fa0001c842666ce04918e0004463c0510cc135552ae02c0698217b000558a1033068a340801f03cff93fa7c97e9ce5284925158999e1ec358770e61b300c890b1420004908f4a560aff809156,
0x37e0026843299e3746cc3d33e00252a8f091286b00790a0d70ce00023269c6d33951eb15129b59a666c000aa1b036667add24639221c331a8658003609527ec7f8fc6ee0d54680e77ecd09b3372f60b47e98e50edf80d1f8,
0x129547848ac013d0b2015386fc001fb1f958250048338001afb6332c3bc8791c3360388c9a71b036947c3187ab146e9b589866c002fd03466e99533a68670d399fe2a6fc245600a413dae19b00128125b996a81412539b,
0x1d4cd7ed343be3bf8ab9b140929a53576a810926967390000654a3238dd821167496d5099a4a23ee70301df000bb60af158d24c1aa4f6c4c13f13b20390000308519cc70c0019c33762ac49bf34eb21630e51ea37a1a99b,
0xcf4eab3c9b4cf10ff3b9df1440005024a66e844006893a3a2218e87ceba1b3a684d0707a161893be001aa626c4ec80278599ea13676c2b3be550ca95f2b8f6a0a1c03800020f52731277c004a567328491916124120e4532,
0x6f8104650001543286cccf24728c20b7c496d5099a4a23ed40300927383280041596eb20919165dabbe5c71553caa42c56602c4c2b3afdad1500979c0b42122a8da2ac154ad1859766285088a28570f61f8e5144000514f1,
0x154dd8268481b03655738199e06891916166288004896bed8f1556dc535bb141c834e28a9900f01d4ce9a0ca22c43e678aa1b2288002fd194122a8a85aa44c097b96730134650001943bc8e19fe2ae6d253376a824926b57,
0xb1441ec4c1516669d6419f99e3280b4d3371580682011440006c8db1f1131639b83e15814fa0133e00252ca1090328980b3c518a7153637023f059800a1eaa8650006a989b13b2009e85a7b0b3000288fd8ff1f84463c560,
0x6c72d877d6721f5b50791cad15b8cd81502c4c163afd7584bd23b399ec896d0cd3b446d6d1c3f1dcb20e999f2a857cae40c1440020f5ae33467c0011956c8900d137672a1cc719b0016d5a4bbd4fe1f19999baa0044e18a2,
0x1242cc2a0680cce68598006cd2a4fd8ff1f9580bd83651a3bc00142144418924a534f33c6c8aa2443bc510001fa0cc1a28dad8288169a65221265292850b28599d660c21e42805172ae8a9a054a66c658d5323f68050b35f,
0x660d14699b3f63f08899c8f1c78288fd16666c003638624586a0d587b0f966f15a6b4da9b8fd3361e4280513a6e55d15340a94ce34d325912e47720f9713cc0a93756c66c004a11660e14799b00020d23b561fa0019cb36,
0x33762883d893802cc060ef51a0d01ab6694844459800021c68778001de6fe508330680e1468b31fad8dc08fc1660003085172b1e1009c000066c0619c51a0d01ab661fe4465219b000078082f61ff0c46a0d559a670000ef,
0x93285428610a2e569a533a65c606e8fe5d4bbc0a0dd000d8e189d31bab225c8ee2392e226011e426d5628dd000d9a54a931fc0381cf18972ba977814022a16da1bf000a341a0366cca4e509fb3f46b830dfd742898cd800,
0xd6fadb5aeb47b7024c6967000a3d5a03726ecedd609b37e00158dfd3fe7a1802c802c044f2a8593ccbc1d99b000a34e81670700de508790a2e884fb3b6704d8b380051e59c0b0110731aa0a9670010f88c43d3366fc19834,
0x72ae882a201640e84ff8a16c63f0feb8106f2799c01126ead06e8006cd2a7569fb1f955f57558d5fac358eb2d6659c1a8369421e4280513fae55d13a1b8a89850dc6b8f722e4dca337522a4d4a37e05808a8593c0e543b7e,
0x56695494a5251558921231666986e80b018a3c1c0370a6670779070a60014683406ad9a54a961fe3f1802776084581c9fa5f6a0d5881401a83a0ac7c64414c298001bb62ac4f18a6b4da9b9670660d024a8d9421e428051,
0xaa4d52a89670000d01a967692cd051257144000d2836ac0148279fb166376c5107400702c4ca49431f40545f0eca1d4d03a53e1367d29b7304e4b38008630f86a0dd00084c90b2d94e0dd4b0b3000d25bbb4a4b0288000a2,
0x110ad9e398898e12ae367398d43c6337d266c00349386cd04da576c07ec7f8fc2231e03304d61aaa957304029540b3a0061e3606d43e2ce000b398d6a80ee51b384a659c00133130e5cc6800666c644912f0c0e71cb098
]
private def c210_14 : List Nat := [
0xb6048e508ca9320e39099b0015823c0380cc13509b0d51eaa9570dd87dc180b0111fe3f06d535948e0187d36a6e47c97933a18e759ab54b1d8c84d09bb1ed5ec819b24645a1ec171cd356238f63da8ae6b3a34aa1e1ce19b,
0x53e8454d9df4267200001102bc62ec8d44220014d84d5323180d2f53be002b047807019909b0d51eaa97aca402c0454fa189566fc6d2c8b667200044b99a6dcdf8003367ee188dd1a835509acda6b4da9bb95a6815299d32,
0x23d6c29900fa674d0efa13222e572349da6e3529b2cda6a77c000dd87c7ec7f8daac16cc1c44470046cef80033762883a002036254f1c82472850b7150711e186a8f5eb29008ca337e369641b91ed130e400039013cfd876,
0x1ba7ef83478a6a14426d36336aba9bb0823e8ac003bd666ce520b5f3f63fc7e111ac11e186b04090199c046a6418a8986296a98a313627454000e816734a77ce40610a2868e047872a7ee9a431a6674e994b939000083124,
0x266cd4510006c4d85072166411e03320e0008b091a2b42644c909112311e218b6187a1487eb39336184e9ba288a9520b99b0003761f1fb1fe3f0bd8da8f0c357b30445604587a2b0016c29900fa674d115913222d8916000,
0x19032000033092ccdafa852265e48aa411bb10e9900f672cdc6c0d91c94cc418935bb4d1a391f02a1843048294210a53ca624c66c000a251a72019a2a34a77ccdd8a400404e058953c838fdc780cc1363532055c16c8f92f,
0x336003348cb20c405b035f06632c0019b3a0cd1b012423c95ed8532a674d0640d888439072c442428692ac4343094dce0cb0010fa18a132279a1cab5fcce1801cb9a50ed1f63253266320c3bd984d094658c80010a613bdd,
0x2423ea1ec17336490919a2a681502c533a652e0b0aeae3005008aaa568140cd80072a184304a1734124e83741240e5999a20016c253af9a6403c24d3394c7429a3950c0e6849253667116c71b9b1f11ec8d92b270720d9a2,
0x53ea78088c62fb6d0052c8588788e00003363606c9c024848ce42132264847d0d2344b769a30fa6605408d325e2584cd800887104721c80016c2215321c839699c44a684850d443900860249d04aa94dce1c00010f909913,
0xb1277c30860900a794f8493a0cd1bb9c03448386c2c81ca6e62c8cb001c6225811372c116420e41c001098fa3446880000a618b10f120e00070249f1826c360c72c850f6cc0d1c0000e543304d632c6c1c9df00018430480,
0x3804908f5b0a654ce9a1a287c7209291594da080503950e32c003606ee3fce000042644c90b95d04be41c80d50e02a530ff432d823e4834ae16c3bc1668eeb8999a200041c83377336001468cb3f63fc7e19bb1441900101,
0x1ff0fa4ea1359ae569ad37a6c688000c642644c90b9594ebe69b8600714d947f21a6a0594eaf601e3180043e97712ec5101a6b6269b53772a47c2886609aa686300a266c214fac794c1e0dba88670318000cb0680d59a19b,
0x942a794d0490708580528f5540440b4cd9572b4dba0e00068907213226485caca75f34dc300360714d946a8fe434d46301653ab348300f1b9c006300087d2eec5106a6b6269b53772a14426a9a0152981aa8d18c83800107,
0xa670fa992132436c25a4b92464624c9610236d15a4a10a0288000c624848d071071ff0fa18a131aae5566d37a6b4d86300041c84c8c395a6e1869b4a1a6a0db8c6de51a0390700087d2ee25d8aa6b6269b53772a1443304d,
0x4339a5afbe506613d9a3608f095cd303950ed1c4b095268ce5150c81b1a046400051aac81a85b9fa8a800644928c181a91e51bc690700018c41c7f92624e3746c0d91a4b7465800c88bd463000144698659a518d4d02c200,
0x20e3fe99c31a68350d10cb0003f08f11d6ce348000d21968386411320e3fe9a35fa660ce993605d84786400024848d159071fe499b003451a6706c0d91a4b74690001dea341a0356ee8ac000cb42644dca860734838838ff,
0x1906941c037196490918ef20e3fcce36751a0d0510001dea341a035b9a3494b4ad60884c89918222ac4d31a2a6b4da9bb95742161002267cb1f21edfd0a01a4d73271de0037bf1801a688000cb226485bd0331a45f583532,
0xd01ab3438095cd10009a03be5b9a2242446224b11be3bc0043e9483641aabf51b610075824e80cdaf915887b28d1000b14406c4af8591bc1f78ef00044c88b5f6c00cc658001b63515f8c80009cc9466a14402c0628f,
0x41c002bf8c8b003bc9212319683ac158457eae06cd8987d628778006c00cdaf9012f30fa2180e1b2391732dd0228380020eb1203c0758a1de9d07f92624e0ce58c446be37c6f1135bd1040891e5cc3bc006f0b49612c120e,
0x6ec19826b0d554aba68014372c3e68a4672e4bd843332ce0cd220004aacdcc6a4a668e00242460008b019b5f20244e190dd1a836507244000cd1b025745800199b5f22a904e4443b4692c722dd02368a51da1082a1da8308,
0x8f019826b0d194ab98201461e59c19848666c81c0130c54d5314e26c5189c2980066859cc6b372ce00116033666d7c80a0b482374650d941c352198e45ba0449830f9463402084850ed4097a4a000910fd8ff1f844640478,
0x3730eeb00f5402b74680cb00065a1f01139128ed1a3f083689a85a11540006c8aab1441ec4c4b5903e05200020c4921f4cf1b2288000a40a6288d382b05affadab4977a70c3e1a251a04077a4424848c65a4a3f63fc7e480,
0x2231e1bb0a40a21982683599e3295728d2460680a4ce947334db8a200028855033666d7d200a2000cd1b024e154000513660660d199b5f51a234524cf2462aac5107b12dd9640cb8973387281a5baa1c08842946288000df,
0x24847ac0b338830fa4ec32a643786c9c8a673450c125a68869bb03551acdcb800f075339831b0022b523c98d09a32c004a232884c908336682a9270fa6e60fc1d28d66e0409b1d65fc05255c79430290004a8284288fd8ff,
0xa21982683551a042b02aa55c0680a30899cc3dcb9b948cb2268d89247628e443e196000683601964189211e024042194415fe3788dc44196000198346be4048ac3e8863647220e5ba5c008841946340003346c08b048906,
0x212d8c1a83f50ed1c0562194849e21ca36046b01dd485a4df2a4d0cc4b52b123bac465bca5e22788290004a54044901a3661440002988110488c3db3934e0ac16bfe144290659132222a9af8330a6000659fb1fe3f23c376,
0x823423c32b4021d94f0a400013586a9a402340004b6864038078de99d1096e12722f68c8f01188728d7eda21d610499da15a0d40980cb000cd1b310624847ac09564af10a4ec3260b4c9a48de3a435008d331231129a333,
0xa8b21555b402c46c0044388272079acd1de0013fc78386c365230406a04946a5b9005ec243d21960024492814469c16bfe1480cc1a33351ad8c0862a21042714ccf9a38a1128db1f07c99be26c4e32ec5107b133380d287,
0x34b21620ec1dd15cb380002205a0aaaa8d41841cb1b6fc7e0bd8006096d00d30d942a1c3083972ac642a167000bfd810112ac00299533a6877c30c800932a4c400e022c08a10008cc18502c800932a477d8ab13c614f0d8,
0x90c659038140659c003b04e94c89430da66cd25253406aa359b98d28400182b042464200d30223600139ca52504909190833032cd311b016031820cb00046ca11562ce0460a97b0666018c8612360025497b2f600182167,
0x66f8ab13629c5189c6584f236b7a680de20f0c88d80003403f882011a0a6c8d8008f0c80330cb000290fd8ff1f832cd382d7fd1e02886609a46c0901060abfc840a4001581572aa02846c0b1677a450a67a2523600019834,
0x9a041c939175df0ca9900e1bd4ce21534b4647ad12fdb42c219404d72c4c11faf92360000d00f50fc41638411a07c23c996000d999a25749cd24bd800248421b3363068508004cf60a8948f10b6cd344198341f07c946b63
]
private def c210_15 : List Nat := [
0x4f91aab1ebfc0a15034564d81818efb9aacb81c30ec140a24b6129e3a1b0cc41937f0554ad16445302caa8004fe446448a225069ca14cf44a36cbd833068ccd46b6366e04315109c4c46f14cd10238a07c1f2c4e32c27996,
0x14846c16a9194a288945562484208c6ad3f63f0fd557331abaac6afd61ac7591550160318001003d19a5fbd20c06001983409215199b9a124ce59b883271404520002aa0cc24ca10c2e558c8542aa00254b346fc0e599932,
0xc7c3b8598f8e540506650ec841c9550009fe513fb42644c2904f9ccc784107b06acdd46e26020bea555382360cc243786518ab13e29c5046c0033449c2449b333a734e9cf137128ad008cab0840ecb835013646c004a8,
0x5f54d100533a652e6da2ef02a620004cc44c372738522aa0d5469d02f6e548f8510cc1354418801403d4d188000622c4d8a8863e4f9cce7389504c39e31c90543afa25e620002c896c6e4e0cce3100029a200a672da9917b,
0x740525198800046c169a65224a0cc1880660d024b336f644d2097b672cdc8f8932360019a188016030c70582f684df2aa509e04146ab106a1598f98800077dca85209e5555b0350e6a340801e8ce638004aa31084c89b95,
0x4880027331e1041ec1ab3766824599a2c6c8d9d2422c0001041da872e0c204db504580018e8510cc134c420e0009cc94198669399a49c30cc1344da57310148279fb6ce6583b8597326e40031f638108cb000632aa98daae,
0x5a810913ca386e0446f2dd44e0018433750ea684a04201ee8e51877022ad92880067375520a4a0006e59a22c0a219826a463720003d87c6929200024469288c4889d2f6e99cf3970ec259ce24600026d2bb6732c1dc2cb99,
0x36ea1cb801a99c4152c3a30eee649824b5a1104741b9000ad14d80f44e002735b569270c3304d63485e9a20061e5ee998d4a650cb880ca70605020a8742e001ca08e44ecdd28a171301d9ce21700089520a699a2be497a87,
0x6aa34568ad00128653a17000740aaa8841c0e543b1c0344cc3baa8670fa54f2b6a524fa85bc615a2b400333baa9050700077a9fd0705209e7ed241b90660d199a8d49469d0b8824462444697b7281358f22702333651841,
0x9e0d15b28d0e60400f2a615a001dea7f4900414683406acd0aa83f372148279fb63c1443304d48c5540031d636134dc8004e6ce4cc00c6952912a1550006e4169a65225ec9419823ee54ef8510cc1342904f3f685c24955,
0x34ec7916035066a3534b37666d84084d15f389848e2ac538a313b280905569a200a67c429915500089c08930958e64208760eea1cb829d7460692c5899a16286fc322aa0005695505a6994897b25002c061983be639ca852,
0x1488188710d2362b5099132aa0b4d3291250661cad340a816100533a645c1f280c09ea958c810072a3558b1b06a1a63e0a4000bbd774b9230585752a5028045542b4b68858284802e0001dea7f49139888c781046602904f,
0x7077341a155000a92b030d0a219826836070aa95728d51e0500b11b4267e90111b001289fe90e21b28c568580f0865ca29f9484cec4ef86a8d5ac54d64966dc77b801b44226811b000a9839c7cdf1358dbace59e7b456800,
0x21c84d52b95a6880299d322c2bb88c0ad0012a0511fb1a0002511fb144438869550a21990b836070a35478ad01403c682ef5ddc84650ad000a879081615b28c5680054ae54055344005ed43d331b435299433864b07881af,
0xb378c2ceb123e6c5443236002540a21a03fc7e2a46087e8680002362b4d32cde314cac4d33b154d1ca8512aa43886a138863e56700f51a0da5521715a002544a57fb284aa8000c281a544a57fb2848d800236148568d0,
0x1fe3f1823001fc4440f1a6952b378c2ce1b96247cd8a88a3e2698b60a60006810d31c84d522a50a43400011b1b46986a4a29465543304d2e0148279fb542ad9ae01418f0c8bf20152e638002a0544050b80008f0a9429155,
0x66e0d6341a506fc60681a6144d7109ca5148001cfb9d5404bc5680053c31debb37068ce843b9d0a41d950a9f028290002f55d0704510000a76375f0a4056696c5a92b184a0cc0ad016031478371a081a544a514448c84124,
0x51eb199d31f0766ac1c0e510f62d6839eb188c2c6d0312d3c41cb5c94b3014a9011a00014dba20222254eb370ec0d63e0c7000e843304d73ae7c43893674cdc1a0b6001c2d4c05109aa5c050a4016a3c5685209ead863bd7,
0x9cc0d86818e16701059800950304fd98e00128e5121b1a0000638510cc1346800b020a3d5b28d0e61d81a03567520d8f8872780d81bb9ea06d3c4b4f1072d72534b738231c002c853ca68398767aea7d9b8140220d01aa83,
0x3833417c0f82f333c5b000536c780901106b0554eb580ec22044a9e674e79d1bb30661b898285650120598004e6ce4cc2241482d82904f18e0300528716614426a9a1480014dba20222260aa9d66e1d81a03565ec841d839,
0x760e53bb515288186380053ca7e4005b16619826aaa55c050598008f00b424998674eb8440b3000290d382b05affa73bbd69214827a231661443304d16c0480829c51a1cc1a03563e290002c853ca683b29f02807287cb7,
0x13c0adff09e0009cd9c80b018891478a29512944f18e0900e0e83d22fe0784f00064740419b3a7a44f0c700040c84c510a20011e0169a6522ce40580c448b194da8fbdf7acec5ece317b69a810bdd4d94697d068ce843b33,
0x53c3180002b7fc31c003394482cd036f43f685a5b90142317cd28338ba318004a894a8585980016631c3309ea6a0429b28d0680d59d087110ccdd23a70b62749e3494e80b41c80c6731f1a8a2476081909a195283184f000,
0x31c0480829c51a2cc1a206426cea5b2373828acc700053ca7d4d2c81660440a5b440c5e547ac650a6ac19839980ce9a8a9431c00063a732fe02c0629c1442ccbf80053ca7d4d0b3038288bf80053aa6c0881518e9cc6300b,
0x520a8d2588b5214c3f88025431d39b3925014c000530fa1fad5929b54efc525370c21804f04f18c1982697fa6b4d8c71a705aef5a4a2316c0414683406ace84389d80f2dce0a376ee81a543663f614c00273672891de9a6,
0x3ce993907306ac7c5b00053c629e8033068859330a4000190954979ced24bc8610c0819af89e066d80555816ea2780048420a8023084d426dd9ba976b029c9b0010078a7d3c02013c00136485348819614e744419000064,
0x58a04410a740660d1afb6121bc4081ae62f60019848440118426b100820fd3735804022044a9c7461cc100004d9214d220621a5e56170b8ca8882884d426ef5a497b96c208828a416c0cd99a8c11ae50630006749d04889d,
0x828d937338262080000654e60bcd389e0a413c6312a77b25da49791040803086040cd7c5b0336c02aac0b75040002422008c284dbad816c010c1e2724f004008a9f16c0001017b0209c81a03563c144330b6040001640de,
0xcebb8b58e74dc7acb59ee4d694544f0002ba0625755d40cdf87d9f894c5d8328008cc148279be39a14c0005325c0080257f524a47783bfb00352c25820406a014a6d4d9210179a72542bd981ba3d410d9988d46ad1db0c86,
0x709ea651d06754040c176278aa2418730ca000dea3b92e698acf183a0ce8444d96a29d44aeb70152fc29ee60c06db72cb746e1942904f2e616dd789e20a81909af50a6001b2b7ed5b55cfdeb6d5d562496b5d5f9db70eb0,
0xa2084429800628cb500042e372d173bd3442318003a07461349b95516c002611fb944e10fd0fe1fac51942ee3fe2a80027b04a02df2cbf6b8ad93cf1b0ec0dd8c200402d96511fa13c0023c30d0a213631c8c0169e41d83c,
0x3a0ce81a89775c16eb08540b0c863e0390149f44f000deb5191048567281860c5c0ca00136928aacce62f198106890299a5e30699318650a413cdf09e0700d93c35851602c4b8936a22a85b06140c31909ae8944800809fb
]
private def c210_16 : List Nat := [
0x4a574000348b87f0ae8003a00d58fc680ee16412a9e18c002330610c01949433933020c551d06742781a86609ac35408c603c4f1d3bab10e4c84aaa773816c2c47c13c001642aa1ca059628c60000ccc027c82a06055000,
0x376f95640e51c6b14600c00003198f8510b2a6063000925174fd97b000307569fbd5d24b57e76dc3ac33aee2d639d371eb2dc9454de3e81806edf309575e16d01b2f8ad686d1da21800037ad460ca8824415d18c74e5fac8,
0x13c002611fb70924a551093140018d04218c1465fbb15304dc2cba0cfa5ee611fb3fb2a8bf800808c3cbd8006452083b0c60007419d03512e5ef3b6e1cebb8b3a6e318db9830206dca307726add5dabf586b1d65454de3e8,
0x1f85fc001d006a0d983b2707430060bfb4276065236724e318001fa9452907f8c000062cd37181b03651109e0a413cae928672660418c00660d024b334f8d600c09712705563b511c8b14059302fe184630423145e503682,
0x2fe0d2611fb944e10fd0fa1fc3f5f2afee36b205580ae2d6cc558003a03041b1fb9447e855be52fe0023c0510cc135868c60660d235323196d614581809189849e2773eeaf1406092b8a54fe2a2fefed878c6001309c2381,
0x16c000bf86040d2d100105202a740c0245e25fc001557444dcbf80006a0d8c517b2fe84cfdca22f60001280b7cad7109f1b94d2888398a000b207b17b0a284e5158142f0d48717f000cb63d0370491e4300765305ecbd800,
0x4f6aa81b038030cde6127a098cb4fcb8670291c4f0000a66904f1a5341c60940da1b6699118d4673178418c60a413c5597b6b0741458971260ccbf851427288fdd8116c09405b5ce3717c298005903da1aa0616c1dc2ca9e,
0xb3c7e9542cae0c16c398ea40aa9c0f59f906b3ed01b28b0a087f8ab0009ed552ae06c0e00c0b115b3093ca7a3f413246f06948815fe9009a83da6f8ab000a92308610c01604f02501736d3c01808eaa19d05b12eeb84f000,
0x278d3159e307419d1a512e8ec438ab748e76a51d7a92b66a409e0001503370b8c4eb82d8ab0009d9319a5e3036c4f05109ac34558580f02c405a780700de6509e000aa94f8181620005580b4f00dc23a7a3a03040c170,
0x4beee8630004f60d81c3373a13093ccbe12e24deb9fb3f5b42e5cbc91ae1ae610b21573a68dcf1ed742e88c6014b317f685d09a0df33e733c318005b39be4102638318c001f2a7b06c0e19432d0989e80c024550a842d8b6,
0x674304d29fb477366660fa6fc4811bf1b13c0013b26334bc606d8d416c144268c604a02d3cab606e11d3d1d0182063569fb3f4a85656ae97972c2d8e6d5f73166452d6173b5b8fbd6373f5b304d65acee86b5ba3ad28a971,
0x4ec98cd2f181a83042904f37c2d826a1391a80082c620ec5341b03866e9e5eb80b40c60d7a80a16c0006084d426c36469055ea819510ad18200230aa440081b8dc8d5cf2f092113868fdc6080013c148279be18c698acf18,
0x546937a8d4440b0a2f2491b0196738522ba194000c70a66a41526d250ce62f1981068904f0b634c5678c1d06746944ba3b9b29d44380a156148279be2e67343b20691641787af50a600055ba473b528ebd495b352055800,
0x2f2435032df5c519783a0020a06028ccd14922812a809a06dc168006c64216f9036cc0cd99a6f11a061a8ac70823924545a214278000649ced8c4f1084061996fb202060cdb30640000d01ac76156001b1b2a4062780027e,
0xa60001312e6933e4404ff40c1998c9b90660fd9d27066e9c89b02d00119a3f20604c0001302025a00c0302d0520b0172760400002992e0055fec006505e69c1582d4d86937a8d4441611615821b288a42b491561904f1fc,
0x90ed501db676c840f880650001901a0354e0c7d8f0170461dc33851552190002720a6d25dece60fc134320334de05c09aa352e164320006689c12201703cbe880913e20e0832000100cdd1cb640829f409a7c066ce938136,
0xa60d01a83f4e005c11a7c590378e9ac60cacb6d083bb44d9ed1d815f440489c410a600026b260ee19d548650009c829b490fc19419b334de04d43841914d900a931210ad555adf0ec13480ec573414c0027066808c9b09b,
0x22ab98168009ccc643305300005c11aaa590150340de53eb180882d0009b24282905469139c8934e4348702d0a413c2992e69288810a740680cdab26f47204db22c10827463246d40c08400023042b21630de04200032206,
0x90cd7d34b610264396fa9ad8a2780010122ab80520004e8cd00b8235901946f03f082b193901126d2299bb384a6278000af4da0bc320004e7224179a715ed249747e3860b53a0340669c8082c81bcb180885340c651afd81,
0x5c48010b2e06ea4345580013c2ac1a0334e4ccc082c81bcb18088a490cd7d34b612604396fb98d8a2780027466805c11bed590379630111492197103bb9b2297d10d242dd4558000a21344f0340669c8082c81bcb18088a4,
0x9f21f2c22bf5787781680077fbc06a584b04084954970c80a4152739120b5a49a709e4b83f09e3862ac1a0334e4041640de58c044524866be9a5b081721ab7d731030420013a0ab02e08c33213590aa46f07658c0445229f,
0x148ca8333200660f199340116190006270b78a1cde290a98a9c0848078c8c520004deaf0d689e000cf5ded330674d137b330261909c39c7362382db9765413432000900ab82404d702cab15627c538a03200002e08d55066,
0x9a02795fa20b080b4000d61b23e21f4441fc278004899516087e02d4e810d390640f8882f8a489f2d595fdf20fe88aff88a0cd8986b0a45778019009e7ea6b4a0bf80c8002c22bf44a3659babbc4c1903f88a13c04d43841,
0x56616c2e2a9765202a904baa3540320dc34eb296dce3476770760570f8b4e3e4fd9f24d44304d75619000061804aa84f00057eb74e90640009cc179a78cd1f8645fe0c018432026925216c10ff05a9d021a7201ebd883124,
0x8cc191380ab4de04c5b0dc34eb311d8ec0f8b6e7c80f0a2135564026473a825848520d0098064000afc6aa20b08b32c11d190a2915620616c0001f03c684d00458ab00134972ccf2482900001701c08d3783e68422da009e,
0x9d2e9cf79e20c2a8c1680002e08d5009e13c0005b0ab08e9bda0017026231602cc558d0c7804e3c412d6dc7c01e2d80027002e03811a6f566b6c1f1e51e0d0a7188b0ae158eabb20a11f425b1fbfd7ff003f97ea50c5b000,
0x16c0018f4e208a1668009e3f68064290d6bc0ee7bc77274278004aa9244384f0009132a0fd8640000b4d402967a1fc402220c86a417a3b0f8882f8abfbe42da0109e4e0b00558471e09bda02db02623007acc68612d48130,
0x7e1905b09e18d4cc1ad349f6cb5cc03b1bc1fc4008b9f417c60b3a6a42104f000490d259a09b1bc0019ece20fe2002cd001831cd5813a680eb5d883b128d09a88a118c0015abb22743040031e9cc0d44009e13c00028865,
0x4348723a406e00899922ca58a100c10002d8fc1fb9244391d2fa6d44045b00090a4391d20370044d7d2e2402461b50b60009c00b80e0469bc4f1a80520f95fb3d684882c258290a8f1b3b5e2064097089e0009cd3902f,
0x117229a13573f60cd1cb7870444c5b0000ee1d9532ad0b6135958c10009bc1e0336811dd9488b6841059204d9c4165530c116c2d80024867aef699833a689bd99813d8e9f43b876082a995685b09acac7d800925214fd8c6,
0xbfd7ff003f9286538a7bcf1f6002594d23f62d80009e16c6a014abf67a3551007f156cc6c226f05f6080b81318c2913ead421a104e8c8a5560544f0004e60bc218644e403c070c621a3ec3f88016c04d3e841182ad5d9015,
0x8ac7c3b8597323ec0009e1b869d120d84e66a014b3d476201105f1be43ec55a6f02e04d5dad41e0b6c0790055a789d947c11812da189e0001dc2cce32000013801701c9bd6d83e1e0d0845bb20ee795d6ab0114d0c25b1f
]
private def c210_17 : List Nat := [
0x3f6be8809136dc4b80035e6ce404832fa25c0007d8d59a47ed4b2e42140015f8b61b83ec002734e40bc1f8c60c89f50310d21ca840e0fb1168e9a103b214c458804d0380002ca00638db1b51133f04617110a000d001dcac,
0x4fa9c82080f684a98458770b2e64178004dea845580f4e69c8218fb000428d40ab1f69bc6aa2002f349989fb34e290520004e61901790a0009c00b80e0469bc0e1a807cd088512e038002428c63f66a65e1410008f08712e,
0x1481fdcc88b6ae8e5bc3822260700024877accdcc9301480013801701c08d3903563ec783b8510ceaa41780067b0083fa222820705220621a4387d8170260bc55b1a09412da1370116801ccb110ee1355181c0009cc17843,
0x6a189b07e27c218a317e29c558af1662dc5cfc4e31c77e0facca82f00005c070235549c83306806ae69a50a105a0001685209e2780e0290554cd3990a18d4d10310d05e0d019a724de03c0701354c9f43b84156c056451fb,
0xcac7d03213344dd40b8008fc70c16a740680cd393330a6043188609018c02402f554c800985b50eabade04109a13adecfab7c23c50b59a5343a86978292f35e63b615c0b4006050cd8199539ac0f8382d88f124239ccb54,
0xc0f82029e0904600112a4157f21ac25820ca0031360fc4f84308e28c5efc714e12c5d8ab15e13c5a14c002bc5a4b406f82f0013988f85109a239920416ae4cd568770ceaa4118004e83780b80e046e61cca720a21dc1f835,
0xca0015b0a40a6003638770ecab4268696560bc002850900bf0506566e08ce185340c650fdc8622a44e21c3e1d03ace42dd23c045730230013988f86611c251540770ece8dce0980a600194823c1d8c42d85cc60aa702e06,
0x384aadab3d0520a8d2588a669cd2434977b6269a1a7b143201685209e4280b8340669c99980f01c0401181350e104179c30a61dc3b06540c16cca32b3f684dafc3e22a36621c8a1c80456e80400047c473577382504c3a3,
0x1005c0027f3166a4150032528ec3da202517c59edf2444b35650db1cc3a9662bb032b6c04013bfd7ff003f9286fd4ea1d554e04c002a08ca774098009c538ceeaa754016c0400004002095801afea4948d8004201094d32,
0x574e65acd893546aec502140c84e5dc3d1b766169d97040002449fa3f3326658db0420019ca25040819fda139763486a2ff57b7a6f5020001226545823f434ac249f996ae8d58200011f896b399fe1f00e0003520a966aca,
0x660f28f3426801f04788574e08c000178f0a2e3f05109a5d81b0660c0c9e4046a54f6581d5e60b6c62f3b9b34962019de80404a186b391802827e82140c84d0caf504000254365b9a0840057f4e960011020440214432b7,
0x25a00d9cf184404a15d2b71d46915d80803a02000020032074169a91af1e23f287046144268664e8aba3500b61a0e817a06426bd7830dd382080004a8042348fd0ff6080bc002cd594b307302d0011e23f2870a219a3503a,
0xbe1742bbb30ba001502a43ba14c004788fc144268668d4a8155008a6816011928016c3598833a674c85102f074a1d9381906ca2c118000a60640e8234e808c0027254e5d81b05b9fb3f8430a067214c0007b33008000020,
0x36064ea27a54e0dc2e278554088040000fa88494b394404a15b82300008cd482a59ab2816d1e1a83a80d819250aec0ba7206cd0c430856800dc23b420a61742884d3baaa95393c0b615c2b4fd74a100474f002e0023cab1,
0xb129d196cfb0f8881cd58a06e2115d0766a33f1cdd964301a10d3213566a80981bb2f22acc23287e04c0002d3e7116199f23f6b4e550220260000982c34a0801181725a00d9cf184404a15d2b71cc3a8298d7348b315d808,
0xa8350ea254576eee5dc0bc02e0019dd0413e19400288542cec0b81b26b3f43b482a064f02e80005aa5c6a8dcb136280baab427288fda9686405c00022274759cc9fb42d0c80b8009c4e554c3983496201a0351011784608b,
0x426089558650007ed4b4af864434833670ba00198c5e672692c403406ae513a01706ecbc3985d0ca1999347707408942817000a849a8d16b61940002d50ea5c6a8dc07562720d8a3f685a1905d0001743306764c1940bd40,
0x21400171cb32106b22fc9d864b346d0fb0000b5438d71b81001d0aec827ed0b45f86437c0009e1906901a01b148378006f495e7ec6e80091528cfd0c8000e6e7e88615c000168651b8290003176301d84f0004e8176511d6,
0x363746410d1480006fd32a67479a18174402142690a1bad00868c86bc06c808a490c0f052000e30adc6a0df001479a188610aec40b80002614426817440ae86e90d1bc37c0d90a5c72cc7d908358693228130007ecfd4a2,
0x25c4d4d2a2267a04c002cd05a36c0d8b61904ac9a80008c1308f836088c7c9700021a45657af03f64ac0046502e0d8520004fe190d28360274d05203723e692998dfa6404c0051e686d004291f0002906b9a459a0b40b8d4,
0x292001a112e09a4d4850c81ae371af01b0ca40555c862720f1a006500005c1b038650cb82d92e0004a41198b34a29000013032074521a54449fd9e82a026000168d51aeaec6f9f401ea98520004e404cd482aa3c401100a4,
0x1f43f8d9c542b20013f86500637c6b82d0360653d28b06e0d88f86500004c320dd2568183283723ecb81b05b652194000dc1b4b34a78004e40d13a05d944758898225eeabd0194d00007407a745760cc7564159c7ec7cc33,
0x1d4aecac80337a9e81b84c23ed0197a7865a0db3e87604414538a9f074c90ae92b401264328002bb2bd0115d0007ed194bc4b65740001357a2d93912b2b21182611f65e0d82267d4de5041d20664c5640013591528c0b9fb,
0xb1404c320c1a674d0098001a8355668d4000ae86e92b40c3041bb2e0b681594c3206a429968c10003041b0344e8074a685109a378608004e40640e80f05a9d060949090cb860800a3c401102ba0ca6a416acd0360646d8e6,
0x12a0109fb1bc0014681903aa1c328de3ad289f280b426135558650007ec60b3649490618dd9b15c62c48de0000cd4b432b14406c4c375826a8608009507ed013638750c4819165e619400065054692c427f1bf62401d32,
0x9510e90b0de0000d42128d50e064608000ca0d81a0351bc3040c80a8f4300a4a9686441c831015e2d9c8686500128b7a11321abddb39082070c8a480050e525f280b018134852ab0cc84e35ca2182304001d650a7ec60949,
0x7c0b49ab420371e63288b0ec181d90080000805201334a8893fb3d05404c0014f1a804c943316720a8d258844a4b53f86506e30596b2f09a4286f149074a1d9200a0cc84d50ca440c70618813000cd920c966c4858a4800,
0xca0500ca7a4e404c1b48002600143aae02637d3d0d61ae05498c2d598e9c0fc95bfa6b83280001a9d00983664647c1e013000a364a80fa03c19fe8130000202904f0260a4161bd4fe62cd49296621ed1012867a9bc40222,
0x50e07c2128e026001a10137f684c32cafe0d2ec7f8db1900500ca7a9469c80692322a0d8bb2746f247c1e013000a8943aae0c007d392bd06c6b98c32323eb310003c1af2d13a00d19000086a061905c032800951224888fc,
0x51a0d0bb0211800840001903aab80582f066c1c1c3fd9404797b19c3820bc000df91203488a740680cd45b0701eff7830420014783e12802600c0c27a06ed053c085260e9c098000260dc8fb4106c21546bab74e0649f930,
0x40cd6dcf1300420006f80d4e80d14581901ea8832a060840025404261a3014736502c490a12f68627041780004284c17b0d0ca435034a32e0084007065eb0c4e086500037c3280d95e9d38303401ea2c178009501098682f,
0x4e8a895608603b00830cca4e4af5573a535c4f20b4f005e00006a7408e47dc30442489c92daf601e0840027f8f0070d285109a1986a0133480849680367237c940130000841b8c105e84c2112861b1799ca8e9481950ca54
]
private def c210_18 : List Nat := [
0x74ee74308500b8ca4280004f09b80a84200062d9e80d4e811c8fb4108822d3934201e1314002f00134a448ff1f8084c582f06e1308fca070ce141b016248461392fd0320840026e68406c0a9315992817d83808e7e118b43,
0x240c04600004e40640eacc4e8aeef28e608e3d88fb4110a22c4784201f6a02853a8054e55604d09d78431aa48f536d958150b6a1a7e1b0bc494ef1de41808ca4f91389f140920ff28a65ce2d2b08400257e456c842060000,
0x12f07fb8570e460902f322200257c3786c420600006841081b11f08e9d00e80d57a37d370e2a4806c600c82224d426aa2558818210009c4ac4ea9350012f2238ff2220008091391a320004af908434829016cf1388d106,
0x5491e90304e55808400101226db0ac80095eb988694d0004d62844f24852400101226449b613500037c642781c24c0605f64657d6fa11121d142278ff248e14fd118548516e5db740d732dc2acb9c142e79c5ba102ae8850,
0x840002123270c96dc0cbc2224687f923032e157b1fa1fc096714725de7fc1280095e8082100005e696db14f59a36c1084206e1308fb4106c2153901903ab313a2bb1cc6e02800fb50a380a94929a8c8889598a03fdc29fa,
0x14804cd482aa3c1f110128be37caf982125a00cde81834a9e8a7acd1be0dc2652423ed053c03610a058982bb1ec384128c81808c82110e8a113c7fb853f4a9102a069f804c004bc2223fc0cb853f4a923905c0b6e9e7e402,
0x8e2aca7acd6823a842b430961114000f5140549834d042096fb2324677d4acb85be8dc8fd60454980eff5ffc018068de020260025794dbaa4d4128009a52c87fdf6464e15c3df52303f8905f45fa514ae16081a08400020,
0x4fe6f4d48b6042000100a4a3c0841280337a0601ba6e042000321a959a2d86d82500047da08210066f46f8361ae574108000c86a41795d06c084000133500a41627f3166f4d492901acc43da202517c59ea705817caf9a22,
0x54c300d4ca22143e8972f240c138002cd8a03a8600001bfc606bd243971402800095e13007aa640c4b95684d09c0006ff1819035e920e11801300027f05e0bc001a544462d9e92909600198d1e2520b0c5842000084d402c,
0x1909b86bd2406e9e00b2bb0983d8fdcbc8a04382600005e1381c03768605c428860a2135d989e0a00353a0470799048564542c1380027a03605555a134012342800023ed041b2720320755da74370138fda322b214007da8,
0x6ca508924316cc41f70034dbcd8c8b02500037c1280304a0002107b4404a02594f0421301782c148138800210009fcc59413524a40690e59acf417abb4e02ac7b0476822151d3432b2110605d53f60bc0000337a0606ff18,
0x5820e8733646cf0dc8d0420010c61a1c1c81b21b158e0700006f80301b6253a58a0680cd4581901e0bcfd90ac83288aa8381f444d942f26f080c1780095f0c886908baad9089837182e0997a1605e000129286724b6541fb,
0x6ed9c2629620d0c821000944dec9058e8650dec79c1207646c95938370720d0cf09800025b2f42d0ca1bb6220c3a9b3c3c35812c004310704041c0009444848983821a1081b035954cb405a138ee12c0028bbaa06419a87,
0xb1362a19431210434870500680d81a87b52c8581bb2f0700025104c6f6461b3b7f0741ec0028bbaad900c83a50e140002cd59c3e4270000180297f042001c601c10d21c1081c000b20906c7b36b1c12c000420680d81a84b,
0x7a0e4109066fc7e118cef042002dd124246df87791804200244b65250cc6c4142b130c6c50130000229c0130a413c10829054692c427f34a53c6a02505e4a19c92d0960e0fd90a944f94908fa954bf81b01951602000038,
0x14789402101a9d024b43070a90309809001527185b562eb89c0210001443318007000030a0530138c2a02f0012ee8c1fa01ea91588610b66027185404a0015d0218d47783305454938c2dab103afa95da051e916810800,
0xf63e9be37e3564822107b001104779ab246e183d8009763e8fd43d5481842804907a0d14681d01fbea8c0500009d00e80d4e4ac55d035bcc39ef3de80a00da40022600beef481bbd4af8280004f8ddc1c9206f9108d5850,
0x2475409800b70d5449fd5272c2ac002a473418060000976140fd128548ce59b060124e68558000920f41c034548a3430860a03201cd138698d60490a40009d00e80d4e4ae83dc6a4de1981b2a4562a15018226001ec00039,
0x51a0d42807b25002a2f2ce09d2fd6d0ed1e43047f0fa88004c000ef60848ea800b70d546405527facd14080d274aa9cc0661820025d8501f402a1eace09c3b56d0500002ac3d928672cd8490c00a2134fd06661a3be35304,
0x64e6b828000a3c4a010a0695f2ec7f0fa3f444c282740920f5bd8251fe0940001d01aa355885b9c68002a46a072da1b58360a000152066070a813a00d042002540133f63f07f81c04362299d89a69628520ab072a1c0d819,
0x426c348d8210012ee188fe1f47e889c3d548300308600a04a19c89213ecd81ca87036064052b1454b38271e75b41400027403a03546ab1574bc01a8e70a00e54381b5b478193836366702221200a00023527c3bc76c1b2bd,
0x32c140003186e08005580006c1158f87b000141a181710c13593039080a168213c0a00001b0454de0e543b260379f67e4fd1002119e0500012ec6ecaf3f40340ba740920940001c04b62299d89a696285205021a81952021,
0x1e06d8d28d604100843136de8001280055a065469b15aeaf6d1225b46c39a684062642880a016f64280036b6de3bc8c10a0009f01bb186e040500c961be0013a01d01aa34282060f6d0c0b88510c14426b417661d855837,
0x3583ae562bd0457a9585e9bcd7a2f38df0009f1428228eeac01bde60bb79e4b5e822710d808f3bd2b5ef50ab0014788012804a434870500920f5a181710a2182884d682eced08761be0355d8f421481855a130cc5f951837,
0xa14110df226dee431fb1be002218f33e63ac73ad75a77ab4c81b605a30845e9d35a2dbd5e8d37a2905de7d39a8af369ed3fa8350bbb768ee8590df0002ac1ca8703637c8537f3f61747d8ab0004607d43221400221b02,
0xba0017d2f70444223bc443566cd6b91100110d810eb210af6221b31be000558df072a1c0d911214dfcfd85d1f62ac004436047cc75e8c57ba2ef5699d157a74d6a2bd1a6ef3e9cbcda795969fd4019b50bbb768ee859111,
0x864434904336ce1387980a01810943a160726bdcca8566cb4c9807b0007ecfd4aa7ca1ec0027403a03546aba2563741aea521da90558364de0e54381b1be44c2eafa222089032130f6e55578770dd1785705d0007ec2e8fb,
0xbf4e61098dd0010c4fdc925e40d80ca8d15c0025d90d23603c0528d50e0d41b0394f8cd19b5fa120819cc31a0cc2ac0007b9764348711b8863bc0780a0183cd43caa0727ec692858646bc842d36040543d8002424283dc31,
0xb114cec4d34b141742483d068a3407da80f644dbd9fb8637540980097646c8687b0001749445e6728943d8ab2424285710d1ba0640784e8667ecfd2fe7ca1740028d06ccd06e83950e06c0504e88ab68d98dd000cd93e090,
0x56275d6cabd5b402c79ad805e0013e32301a150600250f84a280cb24e808d1a0a46de0bc11800672cd8490250012153a2c01f83be2092336ae181180009a19993b230720840014f046b378c1a944c35e9901304214827825,
0x20c08c0001c8cc1864002105ea1c1ca7c646150119286720943e8c00420002e81f04609a42f06046002544b20463f07fd8a6080560a929b12302c40259c73903e05b270eb811800562af4eb85d0012d8948230460000d819,
0xc2f6b2e3d17046000109a90553328f1284d84a5a188568211c232741a407406abd4de0e59e02305e4183d8a440c80270021000accebaa454013433b2614800242b744621ec000ef246436193684620bc004b24628d1b5b7e
]
private def c210_19 : List Nat := [
0x4d1c41180096408cd482a999479360fc252035378396788c5bf12420d6e9b44445a4424113000f60000e466dcc174ebee509a1995380d02c9b162cb6ba96c6d4e191c87633b6e15739d77101bce9b8d4cee4b8b862d55c6,
0x1cb4ce225342123066430d3aeac4558006ca5083d8008e375383532014c3699a87a680e46002505e002d927403a9c95e8453661ec119a90553328f26c2520353783967829017a06548a8033023001214cd8fc05e0bc00023,
0x5f9db70826cebb8a54674dc7b903dead1f83ff576afd61ac75951578b9605581903aa1e54bd207241ae9c5a04b4c872d338894d12cb9c0420014684515762ac4e5ccb796b2cbe1376ac4eba0398e2ac004b61df10699123,
0x57a0bc269fa91209886a13054acd5626c3ae06c9480d541382450670ae6582b8005481741780090a3e8fd0fe5481740c81d5e52413a2f3072124921146f408c0002109208c9451e672cd015588cba1f40e466dcc184306e5,
0xba002490570ae0001e9800700942a0c004a002389faba83fe99533a683001283950e0640528d9280d42b80004615c2483d0ba09815047a3c9b094b43682214118009643e8fd0fe05e0640eafc5fa4908a37a0ba0013a01d,
0xd42ee82bab055e199da65e16597dddbf483906cf99cf185336081660ba000110165f415c004855e87ec1180004208c9451e6720a83e81c8cc1841285704d2a03d9fa1fc3f02e81d952f488345a8883941080056275d01cc8,
0xba0000bba2762114ebd0455e4e8228000c84348705d3f62ad3e00d02d2d962a011c8a6e6684d036a642e800072a1c0db02915334841ac8890dc808ab000c066668cd3442345e9b889a2b4e105203a8b4ee9e89fa7f50660,
0x9b00b9291640026637b954898fa1012f207da29c856890920a3fb473ded15a115c0005b0643521900027257a0d0d8a6c580034558004e8075392bdd3238c2e9a90542da8f26c2520348026f072cf04204509ac998e206,
0x3520aa660b23f6144268c003e0005705109a07cfd8c0069754809c88644490b2e6644054332ab03e001366452528588032255a19860000998dee551f42f207d56a4203e000571fb1640d2ea9012f272007912568b980a8ae,
0x1644a4249004e8114068844decf01c850000318868500680d53a0510440582ba6f9867ec1ca870372ce451ac0a0001579d763e1654db952521440051e4d82c894849200140280000461748690e0920f5378ab0320756001f,
0x3e00143b7b3f685934834081479364fd252219a18500009c95e8e30a0135099fa90a4342883d0721759232608c851b38460009bc288ab4e81440003950ec900d83b9141740026f6c4058842ab5c606c288000a00aa8f26c,
0x64c8502e80020244e19301938174004928e27ec288009507ee3887b0a00013e3362657e848046097a090331f0ee165cc8460012a1e91fb86517c23000d461900f9132421180c81d4e81241eb7a0a00a8238b24d013509aad,
0xdc243503675dc59d371ee40bbab4fdeaed5fac358eb2d67455e2eb4378550b76b578fad899241860be8ab8460001743204d64cc910e03b6ce174002b47ca4e9cc5344034ce4cd320c80002e8578eeac15a03b406135b3b01,
0x541f42301903aa1c1ca7c66c140248340ba12c431fb924dec8701f000839af8860012a0fdb636ca4588d2fd0ba0019a0500a37e8482068ce1dc2cb990a00014683406acd02303950fadc0d80a5031a3736e50a16a028e76,
0x260013a01d01b7f53926f072cf04204509ac719320642608c118000421241eb434de21455b4101e11c0e4660712fd91c800a84e271bae0b60840027403a036fe82f4de0e45206654ea80eb8210000842904f03e4a28f339,
0x88805c0001dbfa75d5886654e4c80681666cb141c8e450eb1c0d81f0009d1e95566cb55c0b8000263606c9a544407c6b9a444325c3e1284d80842904f16c4001184907ad0c0ba6f10a1345580d68206407aa608eab463206,
0x89eb1cd6025000cd93e1320460013a556aae0841ca8703202946a8106a084003364f824120dfa6be81a338770b2e64108009507edb336524807c0001c8cc184cc82566807d3a017aac09aabc93248478830c388513472da8,
0x42076fea8d1c60d41183950e06c12d56cd402aabe69b511a3346e63af99f72826cedb8486a06cebb8958674dc608b724d4a2a1909f13d09aedc0f800924d80cd9248880980057f18d6008690eb04b8e4549c88962880d89,
0x961228d601700007cfda316fa07c0043a0f6d988412060207c0001c8cd05430aaa02e000098d5ab0882c20d4a3d1799c8d81b2694151a4b101f40b85209e07c2483ddc00d19b28d032175208863f7249bd90e0260019a01f,
0xe301f1101281b0364d2a224d80a8d26f2572391628170920f41a27c68a4c1ad5a1b4568c0e0c603e5e4875d56f67ec02000405168fd90870807c0001c8cc1845501c0009c00e8160449bc1cb4702e1440f97921a4382b9fb,
0x1940c40b2790100014580802c035478310775826527a0180528a287080020002a75540301128f0620ee652a80e616c35b1f2ec0200046a64605818a8f00e0002adf0cd99ac02009258014038c70100b8d30200264b401b39,
0x380015381302e3706d2d95b8796f7aa8bdc162f6b89bd84a6f5a9c026002d7ad035605c000133e23de3e433e2a706520130010ee641e63cec7e3e05b026000cdc338623906c0d95ba0480001202c3280480001007807560,
0x866654a406a0700031964601d030326ec865908730d720d86013001296543d224649003808348025478310775800800c5160d40910860004c0681c0b007d024e77101f804000539c5435ca35320500f8008f881439b1f,
0x300556050e0c41d72194608c0012521add8110000640c2b032750e04035a8b71c0d4978af690244108009491f0e09250e720d8f81601a8180948d348048002aa02003005a8b54ea3c1883b038aa03985b0d6c7cbb020,
0x8720800043186b628e0d899488494e0132554d69b537716e2043b8c3da7ad62813001b70a78f458c04c0047ce2a16e522a1383631b758d3490c4090004fe0140312a8fcef433074010fed09813040084110230252910c808,
0xb117ac09decb1a422f6d8c6017b8a7def58c04c005148f86938a86b947290e0c31b1a816c61700460015500c01607947a8b54e0c41b82006a5da6506b550080000120b1328351a4b10c9ecb013b1a422c614f8a605c7c9e7,
0x43249a3e0739060480b00d51f3101b9a40472da190da0240015500b03ca3d5383106edc0091a48652746d1e55b2048004a5950f489192400f6381001601aa3c18837ac00300f28b0260c01aa87db601c000230b13280f9a4,
0x1e802d630120011f83307400efed098120640c2b032750e0300586b51e0dc098149464948eb0400e00154219038c114691e021c69502060260000900c6195815506b0620db90a8d01ea790049924a475c2812001290e0925,
0xb7401962a771e26d2b83626c26099b5a86b2b5a1ba8356814839a44091080f800874048924a487641c750f691ab29689a41e802d6301c001288093fb9fe20dc8a1294dc6c828130010e88c1206fd0eecb0ea1ed14d688d7,
0x426a81032f55d041c090009fec944186b72208c0043a876490100001d43d9652d11ae3d005ac6038002510124276a192b7f418048002830260700f866426a825220620eba0098009fe8983f0835940b5c88ea3ba14c3986b,
0x20a0a80071524728c13000944095fd8230260c1094a6e364141280087448109118876df8f68308f804c3a0580f0a7e3100b348a41630371e92065e45203c42145c3835c094004ff9f820c098000260c81801203808011866,
0x93e42cc91622ae5a21502e0000bb8aca45da41c170008f81603c0b18c402cd2290538b1818837bd77bc7a3239472aef658e23007af6edc6fca2ef7108326630e718505c0027f82302620c18073a0026dad03704d29b8dc3a
]
private def c210_20 : List Nat := [
0xcc1d0175a84260be522f50640c086d60646c9e51aed0161acf08372029e0c91a406a55cb42c1516589ef933270d4e7f083024000929075da0bc0043a04048c920ea05c0c818560646df805d8e23045ac7ca36056401bc34,
0x4a0017943403793a40e4d27992f25649c90ed8a9940a14094005605540c54735a2600480000725a00c0371829e36c0900c0140943a30c3c2b31608d700e0027f8131061cc35d0061826cf735adf80c4128000240601282a,
0x24004dbf43b0cc1d0185961d47b5c7012016a38188376473fac7025a70062c7d39b214ee1a53c2194f655bb627854ca050a04a00229aa044c35c7a5cb0c1256e65ce04a422e7c38ba06bae8ac18a206c85c81e14550c7c0a,
0x4604d1307eb2c1cd094bca010dc4d8e63bad696603106e06c0cd976f52a93d28bb31638d24548647b88282ab1f646c9593b290720dd952ae5a067bb6850f7df89404725bd2f3c504a001502a70b60a8004a88744b509118,
0xa140e00047e25b3fc1181344c0c2cb073a0026d2bb5a0620dc175a803e0613d0263490c88090586f2b4750e686ab3086d97959663851542c148c0f80059407ceec6a03e0021d45304c06017000944096d43fb2271f896cff,
0x55418005839426819742f520e0e40043a04048c920ea3dab2965a261ae3e61990707b2901cf1571c0e400032061405bf49522c6ca1c03d000a3a524ad06246280b7e278e4c4908e11e0e1db3be2e85d45a3d4072000a0153,
0x3da0f40584051c9e0190303480d593a8b3c20656083d0000c41bb23b1d4e6c7d3bb210d0844381c21038ab8ea794f5db140782fe130040000e0e51818028a1d609ae080002b0031064a380b4837a41603c0b107a0015046a,
0x604219386b71d4f29ed3ea7f0720d41b19e07c0010705f23574014348819512c13c211c00437cf964b3dd94839654abbb628011483ec883681869bc0a3a1180048d864690228000620c9474a402a0bc20000874080918ea,
0x273fc118730d689a8030c5440b56609b0bc1707335a6597ecb5972a10fe0a503900128a542122304b57f2f2026426b038406c0940002503e1983a039a700f6d421308158191d8ed014e6c7e7fa77642c8e7e08c11e522f5,
0x20d6275cca9b11ae80728b054a9c1b38e71215a7f1ffd764f1806bc7260e08eebd11c23ddb43c872d49ad1742ea3d076c0007a002b02aa062035e94a970c4781c800e3036d1181f0140e43a30c3c2b05660d703e0023f12d,
0x51c1ac92a1902ac865183a0720025403901802c1500d7a52a61d1061ad0c8150005411a83003d7a40394582a54e0d9c73890ad3f89e3930702484708f76cef9a935a2e85d45a3d40540021d2251ac36e192cd59c13ac56b8,
0x768fc5a0b2750e724648ce12023097be709a0001883251c12c000477121cc35b2706129241a190920029a200a66dbc238005411a90358e0cabd46b9a420e0b76e0196dea2c1b03d001581550310640d94581901ea1d574a4,
0x5c0200000834b62c0392c00a53c0f8032534ca3f0660e80a9fda1307203005da807b4e00684b646126c753924763e9dd9009a1cc35b2706129241a1900e001c73899fd4f29a0584014f69f53376aeda9fb6e1750701b83a,
0x64a6c4ca894a706c410625807c22032096a2e5200b03a0657eaae41807c0056064602c1e28e682e181811d64f0f0359ad71d0dd1f81f0011f8968060273fc11a7f0e689841d9634ae496694f13636e1d35a4240de51257,
0x51c9e018003252c9d43ca851f2803581b03248c9212c71ce267f28b6822411f88f49a92c11918df67041500d25ebd9a890844b0e2699b1046001502a70c0159c982a000c08844bb86b0d0750230010e86b0db865c602758a,
0x9d4e9c1d09c1193bdc61330b73d01c80005420c9607f102d5a3e0fd126161c0b8805c69019c311973a90206a260e58170009bcc541700071ce24985346834cc150009452a012a120060663e29e0b00940056064602c1983c,
0x757506a10120018c8986339d4c541983d000e380912d0fabf5c48190b11f00900094928c83aed2534c8170730d6ab81e8830fe205ab0ad12616e778cb0740b8000393494ce18d344b6815c4080474d681e8006d8d0525930,
0x96a3d9183c046002b00328f81614f129712e21ded37a6c07c0027f34a53c0f8230901101904b51602d5501602a0949192405c8488c0121064b0408fd6ad1f1c08930b01e31ba9ec6c00c94e355fae2aa003d6b227c4cb50,
0x4f00553d03a50e018de9a5e3078560acc1ae020000cb6421a8118000240140312aa6b2965412304602c08d6055407c240440641cc35f1504ca2d574a420ebb49482507220c40bbd6ad4d9ebd3702400019cda19616c12800,
0x6460b8000130175815503208129094d324320aa3e12c02600025a8e93ec8c1811d0669e18b803a6480143a8f0360140cda860411db59160260023f01325a048000080cc1d00900c014c32b02aa0d61202203251603c11833,
0x601a7fb924fe8984189b34ab35ad14f0780b81bc6a3dc0613d1a4068a2d9605c0dea880d01954cb200f013000048330747f684c17013018c32b02aa0880c94582301e0ce46a78400a789638971c1f49835a0240001883c,
0xdee1b82605c000098747f684d8602e04602eb02aa55c1101904002aa2e5212920a4950cca30728182d8cbb1c0cec7b6c6d36408f1a5868fdc098002fc4aa6d38b7180e49809112ed501c800096a39938300460023f12d,
0x6aa2c0447d512064040000200793fc7f34a4b78c39172488c418976ac0200047800e020090730d604c3347e25a00c034ff7249fd1308313669566b5a29e7741883c06eb280c27a068a2d9605b54406ad402e22645651807,
0x140347b0340014581225ae45c908310225dab0130011ee3f81d0240000400b8fa4b1c74fc9fc4b43e8821242823fb9303a4e945b596800d40400051c0c0040032531ee3f92c01ce3a7e28b1240d5c9b4112002000278,
0x6800e8500d7a673ea7f532e30b04f70e635c0e5209d64a930d083852420f4004a8875321009089680e4000080bc0b896b917244b03f88112ee2dc789010e1bda047c06a0200047b8fe4b1c74fc0fa201c4b8c0b44c95082e,
0xbc7b95800b02c0f5009d69500b8004b497281c1e80065c1c43801306c0200600a5120c01e92d006091c8b92e304b04bc7ddf8e3cf706f8f2c841d0080011ee3f812258e3a7e2250fa208493897274d02d132120c867e82d,
0x3d3aa353aca03163e40d902650de1a10c21128c8c193318640c2bdc07a0023d92c71d3f11287d104249c4b42a681682c9a4a6604e3f812a640d78c4fd1413f81700c014a25608e635c0e520c378690d88402e0000ba3d05c,
0x583506a004f000e484bb8f0b81bdc58400180937e1ee3d11e46804924283e1c04d00127a53849000a85531320800019147db1c03005f08026e484bb8f07b1f1540350309e81e8000f41683509e538c98d26aa58daa7531ab,
0x65cd042f0d105c0001e03365cd04380907260b8000080620dc1712d006e478c0832581fc408db07a1342c8750e41b8df708530e3cd200b127bf1a88f606013c1204943e81e1a8080011f03d1f78f33e80c139596ea073542,
0x301342c8750dca75c787a126c85a8830010001c909771ed602e06f068e2c2027b0181340004806ccb9ab07112ee4824000645c381e8008f64b1c74fc0fa200410927121682c82e6420c81832250e06545834684d0c1b8a0,
0xaa23e2b605c0c03809250f4080a13c9020b80007a0b4e254e0873d2e4d65131a712069c838a76eda9e53d09a0015447c56c0c03828725e051a94812780b80001a4fe694a780805c4b401b911064b03f881091c381ec69,
0x768fc5fe3cac1d84f07e12c221480028fb840ec1707a0b5329c4a9c3481f43f087b86e4ee208e6a4134955357194de9b349446b14ec1ab0a0500a350a7f0fd453851000ed9df1742ea2d1ea0500009fcd294f58c6ac2684d
]
private def c210_21 : List Nat := [
0x6a9e53d03b0a200147a870760524081e01aa2d3d03509a001c74fe09a00c94a8f7120ec2c02e05c0002892d00c9fcd2f181b688c2905a62ee24d207e92a0d54703b09a134002a8a714e69dd3ca7b4f9db3b5a7e500a88ba,
0x6ac24c2900051e14ac4d8a8630c90310c7a50cc0684e02e36c7cc4a59405c0029c58d7aef79e9bd97b6f717d0a41480038c716e20438530014de9b535db8421033b0600078290005511f15b0300e013496803030d4449b58,
0xb1c0300582e1068903f88177a6942887a0b4c5cd25880a74dee5d36b994d6e701725a00d4e2c6bd77bcf485251c0ecd5dec5957b6c7818bdd64240c3786807884206b9ea2d7fdd0230482e8b7e326738c282e0000c01ab51,
0xa3c05aa9e420582885a53c4a5c4a240fe205de85334a0d94580f0aac5671340c658cf1ae36c6e15a533866da414288007a43f509b800ac000d2588b1362a18c3240cf482a8008f8cbd9080a0e0a1e4083a0a20019147d,
0xc0e4c288000bad6830090118e30320009fb20d9781d0e0a2c2e8361413f82880005c0c41905125a00c0327f34a0db8c28b4461580629e0b0cbc3805d106d584b937a080b80038e6b424047b930ba00025c7c0161694f056,
0x90406d438752644c5c9875000a84168a21aeb04d71e1072a683a8000e4144052870613f5978700ba208490a07273f8480366a8a2c9b8510001e82d05d7121f4390000a20c8184fe50e065458350c81f440092140d0468890,
0xea18150d38a734ee9e53d76ced45d0bf14af283a8000f72080d875252034bf38905a35c424310f8818270f995036d658201d41d4002014012a0420008630ca1990c0f80038c0db0ea1d40013c7260e04788e6a41403d800,
0x1782f45cbd8777706e0075000a7c0d931582a68731e45962180028b92a0654d2c10d4785958850001d43e882124281a14fd06a0c145a870321d400075060a1c0c81b5160d53d17e0c120a4087b0ea0027ec7a9062640ea8b,
0x712d0aa4d34108692a45338630ca99108e30b046d8e635c0e61b10eb219397558fc9a8fb25850c95927243b5174294a93cb0a00003a87a0b5329c49a40fa1f894887e30e4d1188f11cd4828085b7e2183d94090341e85150,
0x1560038c2231442105201d54629c6b9a44420b53d3422622a8002c10f878c5380014835d665fd35c290002c10f86b8f9dfd148001c4a9a530884f0ac114400145b5801e2878c35744621800482276e4dc809112021ea5357,
0x6ec8a7f58e0ea030052870601403d05a995209c49a40fc4a443f18144b05c98db4463989888535c2191add986f0d8840500010c61910840d0e0430009fa264500500c02185512901ee24420ab1ae7cc3e050000b32fe9ae,
0x870460842f20ea0014581903a1443c06054ca8c060241441d46b9a405a9e81bb5a4f04c02880058229cf19e1e2280164ca28743d89043b0ea0002e83106f3fa408240300b5130d792ab05448e6060b2e419f50a200028831,
0x2043da1d8aa0010de1b43421029c000a703720a4087b0f6000538d73480b53d01814e001608e60ea0303dc810300b565a263eb20c183518de238f0cfa14e00241289048060181ae5960b47c9f50f91e8f0a9a4028025143a,
0x6e1ec3c0600702a80501b542101528d0b1ee3109d908752789023d8770d07502e0002a86b9a405a9e80c0aa000b04550e6154000062a154c1029c038a72eda9dd3da780e0002891446b853d90b1e0b5509f30481f164a00,
0x700d9449ae14e2191a8640000c8182890a20014f29c016140002c150e0c01c00b536a64f0840000a794d12c3c2e243e87e6b02267e86a656ca01b8380000b89600571c9fcd294f0a04b401f181b688c288366453fac7064,
0xfc21c3200c01612d4dcfe3db2541a87b0362aa1d0208772889006400084e514a405e2a800020950288002c15327843d8000c81e0302981447b405019036a854592f06cd499103a1a084d0a43b0c80014f81b58228873051,
0x6ae0dc1d32f50e1c09685d0c8000170590e22a93f86434a0b8000052554d428129712e21ded37a6c2a80027f29e2e0d25880c800c94d897136289607f8653682a80da1f1a40600bb1c05c32000e3036d11850258e39c487d,
0x23c21c60917442b4588004ff2fd4c1a50180282c94fe301446da236433eec706406ca241d0ad15c69110a7a6844ec57000582398d70a7b2163c169f30f8211001020490ed648f615c0023ccfa2762b40028b26ed58418a1,
0xdc14dc60841230c67358db17630370008f2a742c884718244480879cd62c1bd8c681634d24311640001832163d1e81d58b019632c68b10e0cbc18a7b3490c4423880a6a6d1a86e8e10d1de3ba3546ac540b58002a000479,
0x93a0ea1887c210430f9b706dd1e487122216429e919360058cb242316c001c43890fe2d0000ae00a0189538b0dc6967331e104244468306a42c8000a850e0295447a0280c8590707caad93dc703480d5de28b2d9418a23ba,
0x2581c85900005c1843a07916400c94d321694d02c884a662d89538b718244484e6744d00d2d8b06f631a158d142a204b4316a23586b8306431e80500f0c8b52fe9ae05c0013fcbf34a0300500f29ea1c28a8b156c841b0d7,
0x6c2c85b0400e41000000c01612c5900053ca68961e1712b0510872000a76309a4066b05908e60800900c02d5967d4200000802c83880c0e4a7896040000c5d910331700014f29f0362d8004618f40cc1a3220800c42b071,
0x2580667e85d5161f450036686304000b96420f019a780162f44192c5529ec0a8364f4d581d09350ed44968c0000e382e92d0fa24943b420742f40047a9f619056836074a24320000641459100b0780cd3c0b90002e018832,
0x749e8570004fe6978c2230801843a07915c100000400f0180380c00642e5910b80140f0198595429e15301608000190b2f078300000400b01646000a1820c81eb222580f019b8e0ba1f449340726240200006431f01e033,
0x5161b8000bd0ba2082e8008fb1f006040000100028062542a14380a07a1843a079716aa03712f34aef6733471221f9c63890b20f40003d0641581e8000602b8308740f2e2c5431e34a2a00003d0622c947a9e02216190833,
0xfe205ded37516d59479a5a6c03c0753515036c571a4b11626c543186481a5421d2492917e90a0dc002713156818cb19e35c6d8df1c63917684d032195ea2b8002ce59a7d4540006423001e0330e21c02e92c8f810007844,
0x40d73e540a24b77410e9241d442ee8ca4214514aa15c8141b8000b9064c885c03c0661645d92c00ae39a097e12023c3039317200147c7d0162ec0047c180014388704fe3045c80050e0c03705a170e245a03108820d1212c,
0xba2040400097f1e80292a0640c15438b718a1c97891120cf19fba26802801bb51684284570000dc0285c85a170e245a0310641105904b1068909607f102ef69bdcb6acaa4d2d36b994d6e70a81b62b8d2588b1362a18c32,
0x2080d78d28b0c80020acfc1061493d27806e174000d73d2b181e8008f51f0330670c44b002cfc9fa9fc968a09fc0d94581903aab4170000100b81e8032534c8370610e81e45a5340b34cc5700c0141458f3211800f038064,
0x11f405ab60e00f4339a458c7716501482a1763d92d0ce00131a788f60dc96a7a9f806041aca6a27749a4fa0ce0014385125a00c0300b4fe694a7f181b688c2e81805a35d608e65963e47687c14e404811fe8750e18b908,
0xc6e2e06b9d4bfab28d90e102cb3c338000dd4e29ce41403235b510a17000142ddbbb81baf45e7bccac8eeaca15c1b80006e15c3a8d60a20f87590086e000b2c7c9b20f829cff0ae0017f5655eabbc6b2f4ddd0f8bdd0086e,
0xdc0024106e0dc0016704e5b46c85c80062ee241a88325820545b568fa24c9c353170000338050351f53181006aa2c338004fe694a7f181b688c3392c0360660aa8b7220d49687d62e9e81bb2e4f0d003800bc658cf1ae36
]
private def c210_22 : List Nat := [
0xcb9a009c718302514a8de96a089b7f5ee46101c3756477460000402841b636a214300000d73a97f5651b21c2035678bd0001ba9c00da731ff20a018630c88410c604429b590e1450e0d886e000a14370700c6cb99303c,
0xfcd583380005c0c8180640ce00c94d321714d02a059a6606a3da7f25806c0c9a59fce454594f44a200410b917a1b8058c0a714e720a018630c886108604429b590e216c001700015c775f28701811e41b8c0000b28570ae,
0x1fc61118721064b02447b25a04c004fd7224dc4fb566a8e4c4d8720011f4964fd9fce445006e00019c1b47d2593f5c4cfe0fa4a67e7180e41a20aa232762b41bb5a65a27038b930ce0014580fe30a78392232593edc4937,
0x7221f4240008f7c2096cfc72420c4bb560800023e92c032e267f2890fa1f8948859f90541b83a51ca140a82e0000b80600a0a204c0292a0341002a29e25203dc4a8b77a0d8098004fe694338540b21b81883665ea2c09870,
0x88494c1516ca680aac13c8b2c73067000120960568f600c2000062e6901700b51c0dc200666571e67d06a0ce20c9609592ae5c94a9b58c0f4ee2caa704c69cb4f05c001c4cfe0fd254338000904b23d84000610000389,
0x5f6140000481064b23ec7b0164b401a8ee10e48282c606e0f4ee2caa700629cc812644f1a7840000a2c1703116412c200660cee245a4021064b0d25886ac15b13589b150c61908640c423163844b78ad086296518a31382e,
0x2d4729bbd77b2f681e036b04730670300b5659f503c001439ae14e82d04c3a870bec8b067000b181edef3b8b2af753803005054d3950e2af2081e43a4925681e0002d94d067582a254729b1cc6b81b8a70ea82105a09,
0x8628dc9e1c195a1000034913ae30174319b87041700040c4218002e000e245a3bda6f4d80f0004fe694a78a81b688c1703662e692c40340801980f003252e245a12c0ab1f40680b5076380b8170010540f47d0a04b1c481e,
0x5d3f9123bd07ab1ac5d3606f7f6f79dcb194de81deeb1ae304a97d8630d0440876a2706c820b69f2918058ebb64634658fbb9a2eeee8abbf781ee98430b07417000080d2511ac5bdf7b8be82e05c002c5d36b194dec6b8c,
0x6ee4dad1390700014d8710ced59958881120dc1d3936b4d34478400001209629e8f600c1700002e0140312aa6a068555eb0e20783e87e4424a53185682aa785d8110217b145ded0680b86c1a5ac2ef5a4b8c9fc2740b800,
0x700000292aa6aa780f1290a00013f94f0704a407b895164b01b47d08000131c1553ca6b85f183484b0350db446b05c48e60fa1f82055002a0e01b1ae50a29c4303a4173ea1c13946cd69d6551aa40e000356070cac44071,
0x25a691640f63dca602f05c65ca71c783106e24da884f048a74248d040e48a1a81700004c3d05a02e0c8183171700d43e87e516d61a89330a21900601300005c0600a05c1982827f34a53c1c00350e1000b80082a09143838,
0x8f60b8000170cc1a20a8610f298f858b48f4c78d200500c4a8089a5b16a6d47f08b180c41bb8cb1a2c618a3786a0b840ba215a05c004fd15a88c4eac569c7a4ee0f5a72b4a9c02e0000682427f1068909608134b1ee31718,
0x8000143aad582aac0ea8b1566b8f4ad809e0000c81b516b241a4830714e09953969c100002ca5963e41c00005c05c0600b0701983cc7a02e0002412c0ff1ee3e29ce104b43785e718e3c5a088070000019297122d096061,
0x21c1540047a8f8188ee9ee2593f27e92d0fa200500400aa35cd22ca6860581b2ad516064200000aa0640da8b5920d81c34302c0d23f855000a1d56ac103a0594583835c1f0539fe0aa00025b4334813c0c8407181782e2b0,
0x9fa1f45009f0aa1581b3433480d1608128fe398d701614e0e5429fe0750c45210e15b2e4f7012000a2c9b81d6aeab41b8630e415800055348d0d3c0310aa0016084fbca39af08620c778856de335f7903e1fe4030d254042,
0xfa2005034334813c0ca8b06920c1c538a72d389938c0bc171580120000e03e1fe4030d21baf72100e00004001404896824722e484192c12ed61c7836df89ecf41a4582398539fe8630c8861089330e0090008f6a1c964fc,
0x65cd042f09c7180e0000481064b23dc6225a1480b80002f4d02a05a0b20693f9a529e04801929a651ee9992c9f93f4410a013ed09a183706ccb94585e01e03953012001c606da23024030058b28f51f0311dd2593f27e92d,
0x700000b85482a18531cbf1680d40292a0221f43f7086b0e30440170000693f9a529fc61118170b41641c12d722e484192c12ed60291734f617805aa50ba0f4ee81859405c0047b50e4b00c81b9f8a2c3e88006ad0d3d037,
0xbb404c0903206005c0600a0a2020000170064a69902e50f4d02a05a0b34cc0d47b4fe4b00d81934b3f1a1a8b17a53c400a01720e42f05c070cb9d9d50aa354eaa555778ee8b625d02e00152aa63ba034570390001782e2b0,
0x5c2c825a9f0220b80001a94c4149348e024690058108625f55820405c0010b20594465089920e1d0d1bbbf720a0680027f34a53f8c01342d28889a128c2a60d22058639021a017001c6e531c10260010bcaa0240000453a,
0x792100003b977054c1e80016605c955350a74dc2dd3603436009a169448494e811537a041700005c1781c81a06212d94811088a763f86b02cc91419d60748593d4a63484171a01a00006a534a724c0680000b0200e01c800,
0x31e61cc84120ac0020d41c83633c2a80009f2782780051cd689d08b54ce283788871e1480027a9586909290d22b2e5bcc34d916382780053e02d470374f46901a47f64c4f2a0d4307b514bb96a299512843f672e29843888,
0x53578435de28c378cd22c1bca39af22ea5fc4050b43709e00029a981001adc9297a8006c0ca8b06c100f705206e9e8d203464c13c2ea164252882000088870480b7986f638d51abd9015a0e41b0aa55c678d3472f7c2e800,
0xd60f5931772e8ed02900009e1782ecaa0a48586b9a48c2322479ee6f50dce0906b1c380736c85ac4340dc3c9586b0278000620d99485d0012a90b4323824048337986f638730ead90b048681b8792b0d6052000a7c0da87,
0x3ba84a1b8400000b8960054fe694a7f181b637ad40400b613c058b251c0dc291a48c29e84f06b0361794c82e0001742905e070a6c3d8190a40010b2059452d089e4086817400432382405bcc3707839a3fac103a06d45a9d,
0x51cb14bedfdbdf7b8f2ded5617b2f584f00004d0b4a2424a740884b51cb194de413d26ae9ccc1a701000027f34a53f8c0db1bc05c201a409e1490b05d944a61090170010ca1b9010a4000ee8e653ab040d84f001186620c8,
0x380680002ea7405c0292aa6a2cc0d0d802685a51113424102309a402e00031a217114dc2d81aa6c068000631b404c20216227288318002f21006e04f42d2890929d02212d472c5c826ae9ccc1a7018c004a620b8d005810,
0xd90a754590d0d60d82b4aa958418d643c05c00005a8e0760f0d5a7a902c982b41c0aa55cb4903a4a158002169448488c29d53006d02af20ba0000d01c42c176512984240b8004a68644140e00087485a51212240a761d818,
0xe3018c6dc3a05c0000b92d00ce493f9a529fc606d82e1ae69110c610c90e8318c82590dc732cc0360653d28b06e0d9a0b4313805c0021642528832000e37298828630000b82ec3a86414ad4105202398753795836380d819,
0xc804c02a7f34a53f8c0db8756a0170d73483221b8e659806c0ca7a5160dc1b28e6de02d00caa0260021905220a804808e61d4de56081b03215945caa06c0b8004a605c018098b33823706c0da91c13cd20130009fcd294f,
0x242438830339470d41722f452061a7883030001c93934a60b80022f452d380c0004fe694a7f18e3636e1d5a820a40653af89a10ddbd00b1d563b8744ad9163d9301821b64435d928f364cdb85587840c0b80002e16a3d06b
]
private def c210_23 : List Nat := [
0x4030f1c5256030001639a41c49ed6d0100ac0013d035c897637e482402769c63880fa1f84435809e0000c1b709eb1cd20e24f6b680801800036c75049e1d12a3f81609e00320dd620d0d4248004f51e72206b0937637e326,
0x1791147ac5470158004a724243a5144b868419009b71d10d54ea9f9463c03591d05cc9a2aa29e1c83da70984aae3c2b00091c6901ae3451604027800e3670480af89a10dc0a01834a13cdb8564463a857b49c881faec106,
0x21a15960acc1ae04c00019036a2c1aa7a06e6b13c43c01641a55056000dbe191a40920010b4a2230df5bf9210300000b8062542cd438181b88906c0da09e70480af8028158d227b4f402c0828fbfa0ec7804902e00163856,
0x9441d035d3740c4194fb13a6c8ac2300097f6a38c0126f436ec7680a73b22c7e7fa75c7ec8e7e9441182300094a0193f9a529fc621d0db02e000098320600600b8054fe694a7f181b70ead404920a4061bb7a1cc3aac76c8,
0x8c000230da29e0189553509e41480a0094cbe01903050e0520acba53a14e510740d74dd0310653ec4e9b22b08c00027c8e94c6910ccb68f484c27800e3618c829014000c8182f886f4e0230062554d54381482b2e94e853,
0x8c2044d204b51eb182037b3574ea1a05340c1000071fe310d61a0ea09e00059b7d00c0c13fc7a34a1685414f03436c0d00002e1186c56534bc6c31a7f20a4050003206001ab1af850f5900a4ba53b2883a06b20ca7d89a2b,
0x174320630b51e82000008c858324a22304800d11324218e3d05a432a76309a4081594d2a7f00d58c08d640968ae5501a00013c0312a08004425a8f0312a9bd83c1892b48470a0aa63c200000640c00c0630011e82d29d,
0xca193ddbbb829c100002ab5ae842f5300bd2068000130340153f9a529fc606d8408756a02303209241480a0086ede87558ed9043503056530a5c3581300011a1904534884e3d4610b4118001052032921bb79e3f63b64046,
0x70cd680591d49a4e66b046000e48200310960d9c335a4204ea97040000d0c4e09d130d69c7b5606f52af305b13d526f3aa6710856a45e801a4f150a854140f21baf164c6ad1e1aa95806e63654ca794b2881aaa1546a93a8,
0x51e0c01e04d08c0006f4a59508946b0db2590c9668a809cb3ac51c120c805130f8b12e2ac404f0800c143819036a2c5c8400012923d0460d61d0200400000c45904b06ce19ad28b23a4e40ecd65ec42c278006862781ba8e,
0x8fe0389e3927262004fb8ca080e02d09e09a000230310642c82583694c07268a8b20a35cd200e6dab376b2231edb5da06d8db5b6426a1945aa988f20686a11800329a5c16c2d38871422c2680009329ce09010172997c37a,
0x72c25a8222f98d95329e52ca394327bb777053827000682e1c9c91d4212b18903a0ac001470370786ac4f47f01c03545ad7070bc6f50f27108f26b08011406dc7aabbcc842f3de8bd2154c852d84073027800016a381b83c,
0x718138004a409a11d09c7a9c42a11184d00013655106402e28270db446398756c89c443435c3c3583a25601b598b4c7c8568b7686d1da209a0005404e59d1e83584faa01581b83caa31fd9355201a6a97890d8792b00d939,
0x9a0c143819036a2c5c8db4463ab6410d0992fc23ce26261ac0d80009c16900caa0161321e1ac1d11e56c04f0d6774d932659e0f006c77542810260002061317b84c000b622d9b209e0027106b626c981e3416482304e05e,
0x8c4b00d8310642c8258365160380ca8708e13035aad54684d034a29481965d90524a35db6b6e05ab308f01535f0d66b0f602a0023d05a1513891184c000692c4432b1362823800093628e0d5a203626adc376f5622c7343,
0x77b8cda0e3203600024b6f94e3706c0da349368058105b30c619d370b6a2c780ecd7c81a9b034d7e0e55847fd8081006ec1d85b0c0ca1d8f41ad9303d2d4fd5fc94303200251113982bdc7411787e0640027f34a53c205a8,
0x80e31c5891120d000e000a6e81a9b36908000016a1d4211e83583451606d9480e7111c0eaaad778edd3526b29702016800366112fec7f01c0d0004a23ac44c06c378fe1100db88718751c5891260d0016800a6e16e9b329,
0x36112fdc7f27c5389d50a036001c64702755d1de3b78feab6b9a6416a110a2bf351657c1a0003ad3529c00d2600d23f81b370e31c5a4c1374ea1ad39b1ad16c658b05a0002381c9a2db46b0d7c6f8db1a82d4331e909866,
0x4483600da198f484c3302d34936a18a06032001a0840718e2c4802d00006e99cdaa694ddc553605a26847b4968a20819b928fe4e80d8006b4d6c4f82d000db5a0e37ae15d719636ae35cb1ae3305a8748f47a0d6c901a05b,
0x2028057c64101a0f23f82d000dbc9092621d2898236923a0ddb701c000a3c05ca72432880dd37a6cef457b416862084e392036001c44700b4805b6a10648ef035869650ee8bd01b0012988292524c064188b20975bc0e0dc,
0x68000d258808e0d6c48d851762a1881021d29c168000360b69bd3677a2bda188213ae480d80071016816b6f0384849310eaa004638369aa26941bd52862dba3cbbc22a1acb62f8868edc069d416ee2e84b0e1240b4001c1,
0x36e0540036f0384848721a016045b4c8206e0700028f0160465392124c4390d4a29040d080a015f0e29c4313a714dc2d86ba6caca713bd678d0446933134d15c6d39a740d000369080db4d2b887184742a1bf71688c48340,
0x72427448b430622c825b416287597f05713422e3fb880885142f28b6b0550ae18d7bc7280c80002a014955351660641903050e0b40d834038704808845f0e29c4014a6e1869b09e15ecf01da2311b905bd34524295a674cd,
0x11019a666f0694844310380000c6419540cc0dcad8fe8640d80001c037852f731e6108441c84fbd0ad81b000c5a710811040650c81b0622c825b413acbf82b9301172b5c41452a8571ef3dc38406400018c820e80d800,
0x9c4d05c786bbccab6f380dbd0a140ad50aa3549d408e0325a8bb974792054003b77705380c800556068f481500004c01929a655640aa160c818e514a88f444c90918240169c5019349622c4d8a03612c2b81c95b1fd0c813,
0x4207a5c43875a6200450db71eb5ef35eabcf7a2f485531e642094228403140d8009452a89081a0000540180637a694a7f1887436c0a80094b2a0960054fe694a7c3a44a3586db92865c6166a0125203dc53435162744e098,
0x12eca78ab1af274291061d50d40e0004f63224680586841a5dc351d406c0036f94e70500901258015bca7f0746958b09e29e1ae1baad3540756628b1aeb0494b4371406ea8056aa35480c96aa0a970a1bc203200155838,
0x11e22d083888ea16c3086671a2784c83a69a06c0001a95000c031bd34a53f8c43a1b606400015034064018241909e81d37a6f24980a8000324849310e6ec6940d92901ea2c0e12aa6b4da9bb884030c46b0d7bfab50d7019,
0x740700027b1900153f9a529fc621b8e6598b046b81b00006c5981700605c0012c00a9fcd294f8748946b0db865c6100929714d0c0e03a06ea15ad3860364c045a1069ae218a0990b6199c681b000c584f074038001ad386,
0x1f0b1d6a0f90380013f9a529fc61608521cc06c0001794a0153f9a529e11e1d7181b60640000300c9fcd2f1829e36e1d0170000540c81703600c07a8b038dbc9092621cdd8d2c311ac35efead435c054001c1402405bc81c,
0xe30b521b8e60320000bca500a9fcd283629ea2e1d00f1b7c600b800512054d25880320680e81b0380180a80008f6246c14fb1401618ca721c0740001b00b29c9092621cddad81a520c4061ab798683a4751aa58712d62011,
0x63e06c0001934806c0280651ea1c0881c8658d06c01900070480b876f20e819c8102c7597c91d24328c0e0001909e00c80637a06cd28d729fc61664371cc0640028703201408c8e4f47041d3790320013f81b34a3586b94f
]
private def c210_24 : List Nat := [
0x489fd7947934a42c84037e3096c6dc3b870384d72c10060000a83102e0640180f50ea2c1b0444fe015478110360706bc9d382404cdb7921c0e97cc8101a054005fd3666b96b01c001288eb11301b2063f83a6e2de503219,
0x50ae3c1985b0dec7c0b800090a78f9015000c150829b538a64358130009e808b054f0b1818defbdd7b6f65eb00e80630a995381ac040008fd5800380000e0203b0770260300505102a858324a22304802149a2432a001806,
0x274d54040008f11f8f9066618aa835dbd53ce3adf5c5b5571ad5dc7b91726e501902205963afd1d68321bca32200640030558da3c8eec9d1d0df46a3f7c8f88ca81900001d008130220543b0778f3208359f255ae480b136,
0x26933521a4f6e939021861516e3c998170000200600b02134182ac65163dc8e84307f0f1bf0f41d37f61b9b221f290040005903e26800a0a2a1ede03f082a2c045a902e0c40ca01026054088760ef1e54f86b3e4ab5c9136,
0x94890dbf37c086a2c99b556b092c0b80000e8040f3880ec16dc509603206c07133952e3c218616b13912b24f99a0640028b5b46c80d800948d1921a4f6fd3902183c0c21799481900012d8280723a42d0081e7101d82db8a,
0x4149415538bb1e16ec73200680021b824048000859097020b4004356e46b4120005fa90c0ea0103c1d98b20c42ae5c0e8008f08310aaae03a00003a0103d3903b21562c0640028767802846cd01f03de6881702206418832,
0x8e2bc0b80c016042683055163dc8e84307f0f1bf33c487290d95fd5ae3d00400002e0c01f84151603c074d09492a47c4d149e0641881da81506a102d04964120034402079c405f0b6c590aa0a72ee34998170011e23f215,
0x1040640381706405c0021672298dc708d1220642cb8c0c0185c98ca2629e820b3c6a21f80c8000a11843a0190011e23f0070e8198188ca4f00453d04150e02a6271571c4bc9835002e0021d2251ac3646dc3238241804129,
0x1b23e21acd72ce42ce0aef06800004932097281630e51ea28a1aa2521042cb09c10684dda534b4805142a9842bd4941a0006aad612583400128dc1811210dd88c9c103a0014380a25e12c04930952d40dc225144064000af,
0xcf39e33be75ce80e0ae1542bf0301c0007c1078c4838000140240610e81e58f0370002b25b0db06c0023c47e00e1d0330310643281a38e717c550286b6ecab8e08145da0d00001907e1054581d2300d254afd3700280a0a2,
0x25f209a39b44b12d5a5550260c2c1c0000704201690b0748947c3914a07c097c8268e6d25ac3faa00589830b9aed2850b9345f3c744e88d0fa1b4268383d074cd0380000821c0f1074001b9431ace82871d6871cc6897e7a,
0xe12080881458c328ee0f55a02887c0380005e0b5507092001752fd0124661881102d209429d9066c7c2300021042c1d2e944a025c885401200143b7e01410c19c7a516a16b30145de0e08e03a44a365c8c314a07c01690b,
0x3d80240021563c81ced4310320001c031012028258115de119128d91f03adc8c315a01512802d0320fc048000400e8dc108238ddc230005d4bf404c311b20801d1b8238ddc0480007010423540015506a1049770ee45e3b7,
0xc4e0e00038ea1806431038b43546d1552b46ef1dbc3f2d852ca38e77f40640037c6488401c0009cc76641019aa3549de16c30341de197c032001be2104973d40c80006e16ad52010b36ae198362300240caef2c2045632b6,
0xc5447314e280321512812f26011ad0da2b470fccf8e72b8550afc0c032001be350420209aa626c4e0e0a426776c118005127749941c000722209a481925e4c01c5a1b4568e1f99f1ce570aa15f8180640037c6a884313329,
0x98001630f53d82895a9f208c00016b7c8628406cb2807483c168000a016ad5059b560648402d2160e9128f81d6e45281f025f209a39b496b5400b130aa3549d9a589ae67c7895c2a857e0601900046618d501b23947183a,
0x7acf205801500005cd25a95900d10b0090640c028835014a2c0ca0103c0543e87e074d611b0090010cc1b1186fc0cd428145de0650a82d08d542a8d52098e44f94150c20e9c747041e4c01c0190008944103a9cc420ed431,
0x6780b400019e2a85a3c47e00e19835832194621864a401a814e0ca96d210c12819000e269a53315e209c8a500a8234488ca6780341f8410932a40cafd230459c18190015000a541a84ee40a8079041643038c032000c116d,
0x711f80ca160100003a0798f0ad1080380000d10b20d64e0d8000190688415b0aa0b40d00047864e199542a70d40d00047e56a8400c8000124a69901905a85a3c47e0e802400389a694cc578827221d03c8614a0c7846830,
0x6f0999b8cb786f59086dc820759764dc987972873838825044ad036000570aa41b7b63341c000035905bf810066a2d930354191e81b0008fcfec0480095002092123012030058b2020a2c2183f6fd27143918600c080a036,
0xb22bda4db53494cee3532b8e0d81859607e105a528b4a82840835703475a6a13709605a3f833370999b8b7896f0dc86dc82077261e5ca1ceb56cb838b305141c00050e0281b03216412da51d69a80592a0a18fe10c199b8,
0x7ea2c080500b48023d00f2c2bb88c046000a1c050460642ca3d0500b41180001ac82dfc0858e2310dc1d538b1f4e6c8d3aa77649c753cb274f60e3b62ae56ca0146a2a118002f85ee45c1d0007221211287d1054d2e285a,
0x6412e9c01402d1fc21a8b06c9988c212a72dce3d53a40a168298360000d82d29f25211dc40af67816c4113371e0d80047a0d61303e88215ed26da9a408ea7c1b5c5b8f7181b0009dce4899b556b026c2600007084c23030,
0x66de01d0002a865691836000a1c05036426134590106fe0614583a0860515905b0d2c700c000034758190148f41694f929710819b991808e2bd9e24309a0001b0b2020dfc0c28b07410c0a3268e61ad59036000068eb031,
0x8ee028078424f0460d243758c7702686b55a1382db8c7164c82780009c209c938f26c138003496942849bb9009c0019585b9cce31c589109a000088168f32043206b55b65ecc03628a0e8238af104939c903a000bb93d103,
0x162c8083ff5baa2c3803551cd28da0a114140c0c80059126408814032b75758e51d044d680a71e4060004a2226484048460ec1dc0c030b2c0fc20a8b020068eb03109e84e3cb2b09a0440a0690a812d4d00f0120001d04b,
0x27a9868305f0001582901453e80577045242174001012261142b0005f0be493052000a2c21b268e61ad5901102812d582854205f58304724a498e0b705f20ecac846000e44242251054d1008af6934ccd253286448e19818,
0x162c8083ff4205f58312908e494931c115ecf1b5a4322e5582f80008c1749484701c2bd9e47f10488c46933086e49ac38f13616c34b55620e2c1883c402a16190141ac7524143722645666b69368b76a8470aa3549dbd13,
0xd000034036b2e176cc04701c2be3f8827241a88992149c148a28149041a000022948db8e086a000ab40706553448500aee0d00003586965619c00045948704328007221204120115f0c8d2062000a1c0501942c1d83b85f,
0xdc00032845064800038500ba1d8340000a2a1c3284108e1a82f8008fc17c1859607e105458100d048d0b39109020a9a20115ed25a51a4a662869935703a4dc90918032ba80c8000c41d83b8670d002807a9a402bb822921,
0xd04a4238af10488c370720640c19e08d4a01d83aa0608070480a0020cbe26838a630050db81b99a4cd2b2456b0dd021868000e21c58540ea0025206a382864208408f4cf03308d7161c800007065290e0a190813a273a58,
0x1f182c21b8dc18d60ede0d4adb256ed0c80d0012e05d000bb82ea000ec1402e8008f41683c21d3ec142680f23eb7f43d0140bb1e494847082e2057b3c40c16c469336e4e369cd3a0f000143ad40827918b29a08e1e80005f
]
private def c210_25 : List Nat := [
0x536168108000ca1141aa00538c4e3086b0d00023c32742619835865068084108000d044c90a1386e14a68c78a701e0190300a20502e929ab211c57b3c10423521a500eadac3b2060b670500106ab4aca68313714dd2ad933,
0x94886417c7a028198650210001454383f0820740e8000ba02c5901051610c1fa870424a423b3c15e23511a500ea1820b2060b606d09b0a564e4c9a01b000da4391c12028017c4d0630050db81b036000be8214201a109be5,
0x42c1cc37483086094128000a09429a12fa66cf02e8000a2a1c1f8410d528dc19a402242025b0900e8581a0000162c80828b0860fe4e2875fec080a03442d1e19386b05e0000b9a403a0841900742c1418785402832810800,
0x938dd10302506adad88a0000e0023d05a43a2aa568550e3c298e05338a094000500b48042a47a1940c818051028dad879a4042000178212534c81a0250640c003a160a01742a2a900e002522198f41986501401b28c2085d,
0x1104cc4db9602e00057b1010416e7738f2660240000903201c0600a50e0fc20a8b01e06d0002124605cd201d242460b0807000bb8229210420002829a0d819c0d8000364909180722648509f152311e0108b2020a2c2183f,
0x283588710d6e1334da2ddaa1432a8d52778ede898a34c34180b800042158329c120c8061b8529a18800a61f53b87435b2601269019ac8c387b9639b794643417017c37869a287e4ace280b8000a61782d9da86a8a5c6b45,
0x128d500e80050e0fc20a8b0ceab407016096aacbe81a42006c00062070064004a20be1883b07702e0c0208650d411c0b80008c05c9480e08ecf23f8af11a4cc21882446d61c938f136170378696aae201883c402a1619369,
0x620bd1402e68a6dd2b4ac012001c5393720220178004508b9a302e000e21c607d0fc221ac0250000681883209605a3f8435160940ed9608213c0e8000d61a63d3280b417988a9d08e0940004c6482082f349694e327289b,
0x4030c8d21d415ee2c488090001782d9da388ca418cac23a4360ed2130a0b8000460124a4070478fe2bd9e04310490c99b926b0e3c4d85c6aae2018a016d6024000213828066829d0d67b99300908669019ac704a1782db24,
0x42abf9752010360003a0790c31e27331e1040c02881962205c1a87704a05c000590a8e31c5891032001c4b110fc0d5ac3475164cc0b8008fc05c8992186e14a688190ec1dc0d81403a026cb03f0820dacbd9883e0b9c6025,
0x1c06c2e06f04ac78320210ac8065101a3ac4841884f0360019584e0c80240d8007221211287d104168168afa646900d80a012075009238660600c00094444c9083803a00028a876940fc2089f4a8a2dab9370131ea52118,
0x67f88711623c498940c2016d0dac87017001289bf921030001c884810416857b1f06a05c000178fc0603b077036028048630c885a3d01a3ac168378310960500b29d8fe4a421b88652178048000a2a1ecb03f082a2c33aad,
0x948d15a325800e002514d24243721d00600000cd382b18e0140312aa6b58dde80800e024060b2020a2c2183f50e05c3a0790c31e27347a0320d5888030011f9ff8390e2e318e47f27805e3986b9cc209c788871016a3d035,
0xd0da083103a0000301868669e1d123e2a06c2503004cd119e13403000003ca402241d2c28e6dcd181d81b0000c80b8180000c425b4102269c03c3a02e001d4ce70b6acdc79330120003f0889cee3c2d80800009b8a83e,
0x90720655cad43c01c000229460d4003444ac0cc1a0140a5c540d81b0012b251921068000809136dc0cc004a20347590924e24212c0a01606c51641c819572b50f02e000c6d9e05b566e3c9982b0012a9bd80b51cb74d5825,
0x58e0240006d24edba4683e252d140e89b012002514d200c939130dc876d147a03e5bb1e4088080011e03986b724ab04889d0140200489b030074d382b0616582083fb2ea2ecc01005c95c0d84b02201d3d03601c0d490945,
0x5a9238f120155b18409a9a09c0590a85c5f2e2d0500900129836a1d22e472474a72520380bafd90626ca2b452a857cd6c0e8186440b800013291bb00c014b50f10ec1dcab61c5fd09c4240705b94ebb818a014f0e2008a21,
0x8f21681f3113288140980094c4164736d2538dc0ee36c6426f1ab45c660fa9cc799034e835844716ab5dba8b0b652ddd0090000210b43a1b869c048326864a44427b71e040f2dfd01000004a4e8763c21c5fd02005c0500f,
0xa1804c049a786e05c3f12968a9e81f01300005c0c03e082d15a333c142251c53900b416e41b8b088751bc4323fe05c00481088a2c0c33c26690ca29542be571ee8180016581d018000bf956a430d6cf23c84102e0010947a,
0x94c69e1b8250260023d3160b40b80010524adc015800954be818d38026028212430300442b81755a0f83586968ce3d591370260013c12901e0359e28b55a070358691b8abd6e9e90300013d47901a1ad56817000a3808857,
0x3b4e2c0d80002e045832ab4200d80003504404419b6e20e8065237662c0300510e0d6be555aad42003664b855340c4f64a79a269c12800944938899210260c81837f486cfda387e0260000980c0162c94737b0760ac17064,
0x4f40264092934f344dc024838570ac1457c690c0480030c686928240000ac0d80c014be65381734e0461bcd15ba39474ec986a4340d80005d2997c06b34f4e01b0144f44a406cad086a2c084d10360d24134521b4e41253a,
0x6d72041e201710c482f01b000c196e91e23bb2419c370360002880b020c19082ab5601a40c00024c0ac0b80004a938899210360c4592f9a70024050170220613c5be48603407aad5176f4225bc9360240004b02205a86017,
0x6005c0c00c014144048000300901291d21ac19b480b24206c0c0006e0db89082500080480b165f01ac0a3104f416c9480d71ed0d9e48126610d4582400129cd3cd10360453d4799592089486b22ad119e2f84ac91406b45,
0xa831f2a103f092999dcd39a774f29ebb514a2fde0bd57ac2f80400072201c3b0777242444e8080268580483e094d15a32260fc26c50a5803ae28d38414030c99e09471e16ceab8bbfa7500843704244c07ca400e00004832,
0x10e86e1a701204c0c0328fa1d030b11032060000378f81600c0008f007c3a01300002c08305bfa4787843b012002514d244c3721d1202310ed7e0f4a800296e80b0229e894d3203c940168580a824446a40552cf29c030,
0xb01502ca01032aa1c736e0c0244469187264c447a7a9044a406831682cf240afd0935000ad41773508068000e8185888190360023c5600261d03304b552e38088161222353d4a39564a48c33c5fa126a0015a82ee6a1013,
0x300013d2780220540001824848e1d80d0162c80828bb7e04c0dcca56c1c10831860132c2a201032420749d871cdba1a24001a0023c0740cd32991b8e5514e29cd3ba794f5dabb614a2fc5d3ca769706e001300004c0d850,
0x1a00006d60026042dfa8b01a0001904b06a044068000100340600a0a20dc2a38e1222340c01b0b2065548607264c447a7a9044a407831678d054583f0100023c5600e80c5548152534c807b3c5160fc0e02a1b80816e8f4,
0xa016190841678d1c3f00d0000200681b0301510005903204dc70400c003048a13726aa63c931010000280aa1641c18c0180001602a2000b20655438e08018048a137271e4988130011e03a21301a030050500a28001136e,
0x9038d8226355178cddbbba29604c0021306a0340000807c1280681b0261402c054642e382088d678d1c3f0080002c80828b0261602a32171c1042189111ad2009800712c5c3f04168ed14468130011e03a066646e385908d,
0x874b750b1e99a40740027b252d0d9e09d268e4c0e8000c801a1d30540269c8ec8e024db894a4f68606000478ac01d0330730d60c4192aa55cc31470150280589480d00c09a1d0dc34ed06536322601b43ad0c6da1802de37
]
private def c210_26 : List Nat := [
0x904c600d0170228050b30604a4740b80003a0c41904b02a0b80886400d0e86e1a794c1b493b6d23d0ec78438bfa4708b80e5fb204dc1459ac550af8ee81d100ce8e08490306600e00120a653180220623d2b40601440e9a7,
0x4864299e0d70380680043a42d2897e1180300006e2d4bfa3b00b800904c61448110a80642d80e0348002021642648426ca707e0380001809a0fd3d81225203da1aaf49f2890b21060a0380000e02e0c82582e01a04406800,
0x8f01d0330730d732991b272ec08c1e31f90616c1e9772e8ed00700002606c3b07701a0282880e0620549480f5161100b8180348580e0194010c8200d72437f6689b301a0018b3884268182019b03800251213242c597f200,
0x53e4a40721287469da089a11ed140700094841db4b6c4093852588f68a0380000d01802c590105160380d876994c600c80940c800202138f40c1b4243678d1c3f00d00004d0b43a1b8024048009a40186e3e55ba7a409800,
0x272900500f02e0480012720e4712d369870d18858ec11a4c5b6ad4679334da5968a365ecc01300128a692261b8d161d091480e31b8a050200023c5600e81983986b00c0c555319618ab8118600b60500b0cb08920c2c02f,
0x8f01d03306b426c658604094841c09800944fecca21340c065888120000380d8760ee0410b43a1b869c090310260280bad401e78a4729a402038004a650612c83c8e6da4a5a0930496d140980050a0493d92968627527b93,
0x1405c2da0602c84c899216e405483a1d062bb99692901e8415936d0221064c33c486028000190a6c44330170008182037620e0580028994e1040a80002884c89c7a0b087588b7240c050004a420e8742047a6341980a000,
0x20089452fb0d4c2c3d310066a01482c37a9fc0292aa6aef45788244601c0400d07c1280500c0162c8070060240500080000c0250b21d875298d38060011e03a066646038000060211e03b806000038090130ec1dd0b014,
0x373ee8dd3bab75eecddbbbabb577af15e6bd57baf95f40202705068ebf585
]
private def c210 : List Nat := c210_0 ++ c210_1 ++ c210_2 ++ c210_3 ++ c210_4 ++ c210_5 ++ c210_6 ++ c210_7 ++ c210_8 ++ c210_9 ++ c210_10 ++ c210_11 ++ c210_12 ++ c210_13 ++ c210_14 ++ c210_15 ++ c210_16 ++ c210_17 ++ c210_18 ++ c210_19 ++ c210_20 ++ c210_21 ++ c210_22 ++ c210_23 ++ c210_24 ++ c210_25 ++ c210_26

set_option maxRecDepth 2000000 in
private theorem checked210 : checkColumn 8 59186376 210 11 11 2047 63 3342 80 leftAuts rightAuts specs 0x80208120a3b6000001000000526000000004810106000406400025df300ffff5ffd75dff00fff7373ff7d7700fffd73ddf5b7f00fff7bfbdf5a2b00fbfffffffff00000a00a014ee7ff2d0304053f9000121902371ff000000000000000c96590fa2f0ef00001f9013d1bd00000000004c48ffffffffffffff000fffffffffff000fffffffffff000fffffffffe6000fffffffff66000fffeefff7df000ffffffff69c000fdfffafb6bf000118191a80798080dffcdff5fde7980e00082c6200007f7fdf5931f7bff80bfccfffdf9a71800180516d763ce80e000eece600007ffa0c52fb79e7180fd4404a969c798042a0ec2c710798062244429f1a798060006ece600007ffffdfffffffe00e4ff7bc70e95ff44ba008ded8a0051ded3afdba600ecff7bc70e95fffffdfffffffe00e4ff7bc70e95ffe4ff7bc70e95ff 0x3fc00000000000000000000000000000000000000c51200003144800000000000000000000015120000000000a8ac5120000354480000c5120000314480a8ac5120000000000000d5120362b5448000015120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c5520000001480000c5520000355480000c5520000315480000c5120000000000000000000000000000000000000000000000000000000000000000c51200000000000000000000000000000000000000001480000000000003144800000000000000000000000520000000000000c5120000354480000005200000000000000000000000000000000520000000000000000000000000000000000000000000000000520000000000a8ad5520322b544800001512000035448000000000000001480000000000000000000000052000005548000000520000055480000c5520000315480000c55200000000000001512000005448000015120000354486d8ac5520000314480000000000000000000000052000000148000000520000001480000005218e291548000000000000000000000d5520000001480000d5520000355480000005200000014800000052f962914480000c552000000148000000520000001480000005200629154800000052000000000000015520000355480000d5520000355480000005200000014800000052 c210 = true := by decide +kernel

private theorem glue210 (r : Fin 8 → Fin 16 → Bool)
    (hm : ∀ (p : Fin 8 → Fin 8) (q : Fin 16 → Fin 16),
      IsAuto 8 59186376 p → IsAuto 16 g16Mask q →
      lexValNat (extendRows 8 (fun i j => r (p i) (q j))) (colOrderNat 8) ≤
      lexValNat (extendRows 8 r) (colOrderNat 8))
    (hw : ∀ i : Fin 8, r i 0 = (210 : Nat).testBit (8 - 1 - i.val)) :
    HasClique 8 59186376 r :=
  refute_of_checkColumn 8 59186376 210 11 11 2047 63 3342 80 leftAuts rightAuts specs 0x80208120a3b6000001000000526000000004810106000406400025df300ffff5ffd75dff00fff7373ff7d7700fffd73ddf5b7f00fff7bfbdf5a2b00fbfffffffff00000a00a014ee7ff2d0304053f9000121902371ff000000000000000c96590fa2f0ef00001f9013d1bd00000000004c48ffffffffffffff000fffffffffff000fffffffffff000fffffffffe6000fffffffff66000fffeefff7df000ffffffff69c000fdfffafb6bf000118191a80798080dffcdff5fde7980e00082c6200007f7fdf5931f7bff80bfccfffdf9a71800180516d763ce80e000eece600007ffa0c52fb79e7180fd4404a969c798042a0ec2c710798062244429f1a798060006ece600007ffffdfffffffe00e4ff7bc70e95ff44ba008ded8a0051ded3afdba600ecff7bc70e95fffffdfffffffe00e4ff7bc70e95ffe4ff7bc70e95ff 0x3fc00000000000000000000000000000000000000c51200003144800000000000000000000015120000000000a8ac5120000354480000c5120000314480a8ac5120000000000000d5120362b5448000015120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c5520000001480000c5520000355480000c5520000315480000c5120000000000000000000000000000000000000000000000000000000000000000c51200000000000000000000000000000000000000001480000000000003144800000000000000000000000520000000000000c5120000354480000005200000000000000000000000000000000520000000000000000000000000000000000000000000000000520000000000a8ad5520322b544800001512000035448000000000000001480000000000000000000000052000005548000000520000055480000c5520000315480000c55200000000000001512000005448000015120000354486d8ac5520000314480000000000000000000000052000000148000000520000001480000005218e291548000000000000000000000d5520000001480000d5520000355480000005200000014800000052f962914480000c552000000148000000520000001480000005200629154800000052000000000000015520000355480000d5520000355480000005200000014800000052 c210 autL_ok autG_ok specs_ok checked210 r hm hw

private def c216_0 : List Nat := [
0x74ef98bb322e223de060c0004849c55c9ed57aaee0a6262058a3bb2d782c0002b0585a704bbac140004088263782400081104eed8d96bc10000ccaac1daab61b93b1da0002a8565e2bc4002560560b12b924636c503fa56,
0x6540b52f46724a170304cd0ab8341a31c4b4265b536712e4a99925907319c002ec9960cc4cb1cc1a00232a5600a4889ca57992c4c1796b05a1fc4032a106f0e7d16c0b818266855c1810d8e089114d9e328005d932d7788a,
0x14cf0c41897654cc81ce120002cc5b1705e41e43338873c20c53bc3c220018c88a62e0cd932595d84a40a8186db83b06e10000e3d4093bc1e00033866521838000072469799502dc1a003044f6992ee85293977621492083,
0xb2f83f080812458263316b05a1842e3c3504e405b3c0112c70198345d89643392961adb43cc650013243085c504e4309033068c99762efc20224028060238352f60e082db599090c200018e08a112da98b3670cf845de8a5,
0x12e2b9359727b62fdcc8750f2e2233000bad75eec60b8ca0ac16169c133deb0d60abe958b4596c141fc4059899ac6ecb86124983d413904bc1700c25b066c70450896ceef433e118ca002328290545a2cb4670fe202cc4cd,
0x14c4e5dda6d10a20c1696a8cc15578af0068171772ee0011982b85c5e0e51768610660e5793282e025dde4660011981983962eca04c8976ceef0490ae795198003265d8bb53483406a1818b92a13224937cf96d4f2805094,
0x4c22244c80a632d9c2b85c5e52301d8454ca99c05e10000c59768890b8c71760494ce02d3284760c1e67eb6d2ea5e44b89172ce4c5b0b27b519c00316112c7024c6e016997070466da9a494c66000c4c1482a2d0eea7b0a5,
0x2eabb533b930c002c5a3964ca2d8590479f6189830796da24048bda8ce0013102d05d3358d8610c4493082ea5d6172338675251981e839076c5d328996d425c98b318cc0023383d62e2244cb678ce0002c8558ce0f41cb17,
0x2db8300002f05acaa65800c262258bbbe07a0f0b8a647260445d9754cce526583e0c022f0a083c18c6c2504a000ca99584dc28001deb67114c5ddf171c260018b08962eefa3385c5da0bcb582d9f4ca841e10000bb021844,
0x998f4c4184a000ef5b4083996ba82be0c07a0f0b8a64732044b8266c180018b61011215433b175251ac0882d05c12532e0e63699c23b6d0200313e097252ca138840c2000266cfb2d9334002f20745c27e39912e2d5943d3,
0x8cc19d4960c4e09a40800500c04549a73c1c1702436d5de9f84804165119800015253839b6e0c000bb02e2ed71e5ae330008cc01403139c201282a8675d6a4a3583b0220b53284a0001282e60c112c5ddf1717282a4b58a7,
0x128912ee4da9881504a0000b4176095dc00264aee0fe202cc4cd0c2188250290545a2cb597721198198b071e1730904a0002a45816b14ef4d8d8831600027c3672e02d85905c99ce3db40a912ef6f0600062c2258b834,
0x146e55cc0ab5da002652ed0b8181760368cc5a01a60a0fe2258e2ec0011983f889636c71df1248cf198003147742149208314899de980b0185a93283799c9984a090252f45388b1080e4d990ab08eef9790990ea1e5c4466,
0x6645cde88be188f505416a16af6986bbd0f2245b6aec0002244cbbd632da85b0b21660d84bbda660279768005d7321768550b8bc1758000ff3358d8610aa19c922eb8d60dd3280b4ce0d824b1963822975800990ee82a856,
0x8cc0f132b210164a04909153ea79b68798cc0018e099124da99089706ef45790b10b4e51c40758cc001deb67162255e8aed000bb17582a2d165b0507f10166266b1bb2e184338837202c1c785c5dac71df034632bbc45895,
0x112ef98e03c2e2995c980b1765d5ca3195de2541d3311224a1b6a9f0f2bb4003bd6ce265df31c2e3198004c8628ee842924106291e98a72d4bb6332ed00018030af05e0002330949f8daa670992e0ef9c98ab8cc00266862,
0x5df8283faf24ca02d33a9e06c0558c89912ac723303d9f09989403a662ba800037078bc97900077cc70b8c66000291e98a77282a858b997a25c04bcce5de001769680678283fb1b63919844aed000bb43fccd63618892466,
0x160002328010044809be0b0940ac16169c133dd7659c5e0ba975d9d2d00cecf60a5e2ef43f88072119a66b1b16026433b8f0b9844250005da1702eccc10a49041aea2d165819e0a0ff6618e597132225c860c5d400175057,
0xbe06acd65f15aefeafc5f6beeac1564381d4bb00049892d254832eb000c4c3f8802422252b31c00a0192b82f05b32c21e0d11ec652e30366404020a5861c0442904e4c81223705a7082c0ec1d9938d7d08aea0012524b9de,
0x141a84cd72e8bc00031b24820c4aa5b4bcca999006010060b5049524f4dea05209c4f4620bf528c15ce3a229a5d0a64745db77af91d83b37c0d59acbe2b5dfd5f8bed7dd582ac334bbc0049692a78d76800bbd7c8ec1d9,
0x2007d2ca6d4dc4f404bd11d45d05a13e7caa38940ea000a51478148f25edceba228719c0026d27abcaef5f23b0766f81ab3597c65135f8477e0f19034237d968df703cac1564381d43a80049592e79179000a40e8461af1,
0xb2cbf1dd0530a01fc40598112bf6cbbbe6380d58c88b5debbc002564ae0164a0005d40a8b45967741fc40598242226cbbbe6380d18cb0311614c282ef2d60b66588324623de1b322782a020a5c61c148272f05e21e5c2467,
0x1002258db1c106125954c9000bbc1796b5f814c282fd92a5a2cb0357741fc40598112c6665d9711620e84b7d78630861870745320003134ac1fc4008900b32d8e08f086cc98c841116961be8110de15d48c9500125015168,
0xb81766482f2d60b665168b2cee83fd9811365ddf31c742300bdb9f60c142640006269583f880112014034cb63983447843664970208104b0a4c088584c812183050556aa8130b03b32ce5d8f89940024a3050545a1dd07f,
0x11ef0d990a85e0e6c272ea00095a4aaf400aba829078526a44092ea00125015168b2cee83f880b302258dd9777c20d9516a7a62a45faef992170300ea5de00264b9f0bf324002ef5f81c83c39f5de00090938775328004c8,
0xbaa4a85e0c0184b439f7741fc44bbe63830021979742c302eaea0003aa640ea000c4d2b07f10022402806996ef98e60d10610e35bc34b8148270a3020a4e3386092a0017e0530a0bf57516806aee83f88063332c45883,
0x9901fc40598112c5c7516c053250b5ccb78620c750005de3a81796b05b32c21aea10623d8cd97786cc845d962781052b25800a0466485e0c0185550ea000bf02985a6fb324003137745a2640000fe2258e37d08622d8cc95,
0x2f3334005010a413a64cc9000264953194b40d266000788c5c1a049632c19828950a0170303326e33fdb84671224c1de4832e7324002fc0a6bf41ab19132255990424babaa6485a25ede94d04e5de00280b6e09cba8004ca,
0x63225664ccd0b818176b03bbd7c8ec8530a016af81acbe382c271ab708feaa41b6bdc4f6f7ca3558790e69ceab0738002a799c26c97aa9251464578bfaa153aa40e4c160028fb8b122ef05d0c47b7338003050be18988bb8,
0x305a824895116bbe6685c0c0bb581a92bbd7c83c85209d7c0d61abbe2e114a3faa906daf7402bde3195654a334311583a2298668002fc51a14c2937d60a1e577800776214920834bcca8928080305a977ccc788c5c1a049,
0xa342728c7344f8cd00062c3a8528a6bda4e52c99a052c4d2b1211d4000cd0032424e1dd92439c978cd0004ac0a8b4596334739e1bbb0fe6680008510732ce700039c1fc40598112f0ecbbc462e490418344bcca98c808,
0xa482f0615233c0940537175600028d09cde5cd37a0a61e684b042e9324003bd9b214c2819a5de2658c83606a0d19830413c1703007970e1894a02526b24d77800788c705a8b4068e798c84e12a22dce3327a9368ba2ef
]
private def c216_1 : List Nat := [
0xa9c590750003ec888f935fc1a001e9bd427a2fc6239c7445d0a660c92d779761ac3564f9fd28e36c4a2a34e930abb0001f63c67c96be0c0017ba4b1f63e52cef78003b276259dee001562668522f6e86ac00015229de9ded,
0x51a96c000ea0560b0b4cca9280a8b4596c141fc4059863765c920834bc96c9e00601006177889788c701a31912a22d994c9bdb5602e060606a48298500f214827384528bb0b50c1bdee75d113d2e69749860d92d778d6550,
0x53b5600025a6545a9778530a0a41cf1322dee198905c9920027837e0c417149b8126abbc0025b14a4e4b4a8d62f65ecc3bb10a4904ccd54bc14c2d125604c641aaec00001c0425e4ba001dd07fb30c6ecb9247369789d006,
0xc220018d883132f0456ba10ba17dc3290265560003ba0fe202cc31b63965c920831322252f5ed632ef4030359920daac0530a0a430805c0c0e19493892633240039f6245bf080009e0dfa750610c41701ca926140601204f,
0x14c4e4b4b174b58458d88524820c4cb2a4bcc65e096a0720d456b3212f84aac597b30ef0573ca124278996130a6142463b790a0906203b5d7778d6550a9d520724c90013c1c0862c260002e060713848001250fe979dd924,
0x6320181ae160a61430b8796045a70559811365dbc3bd518e68cd16e52ccc896e170012318902591aa4c1c05a60585c004d56ef82844e1600000c9093899582852b137760a49225ec2a0024a0290545a2cb0334babb2648a5,
0xa1231dc824188baeef1ab35952175800526096460539e01eb0c25a06cc281cc993b076a5ac9900125a4ca2c932000b794a4fb8680029173e52b0c8005de4d444b716ec25f0c00024b8452f13bc220018db1c10a4904ca5e,
0x2d40e6ef1d83b2cc9849ab358fea03d4836a34cc093d1530796ba6bc182b45e9e47a8d68968f596ebb400089124eeb050ad654e88b50ae79526400499b2f661dd60a14a2b5953ac2d40e5990977782b8b83ca124279c0853,
0xb81824b597b30eeb0532a5da5a81cb7e6642484bbca7782b975800932df8298505da5a41b3bdc37870b50397a64f70649696e7647d0f56b9258005ef27b861e996f162e730e00004a0914a61b00124d3e821c30001952ed,
0x9920cc21a564b80430a80062e97c450895df324004d573614c2805209ce697687592af00b72f35fe0ce4b000526e870caed0018564a4c90520a8b45960661482725dc22c6d8e61710a490418994bcc649e00606af0575875,
0x90e5dc1dcf4c380013726d5e409aef5f25297c2f881e1daac9599d03a83ca200f2000bd57b4690765dd2c51825985c004f09921881983c4ac99009011529324006150a0bb5488620a4e323583362e97c996150013c031293,
0x3152c0004973c87cd9f4b04518680061a90e0ed7392c7853d0bbae7001874bbcf4130f95739d83b2d4a5a1e33c889d742e70014628a2e73b0765a94b43c679113ae8c3a0024c49744e7cc8eae75ce0014a28f0224b00e3c2,
0xc5d2f88a11227d8cbc007e2d9993a00a4139d130918785c1a8f2c38089472e70384b65811d3b07665a3523c6790822e823a0024bc983c87cc8eb5323a0001dce9c3577af71d83b26acd613d960d4a118f720855628400,
0x7ebfe5800001201536c98000e6dd43010b430a4ab78116c641f976664f084c49700028cb43c36261fd738007761fc4012178732c9e16c14c2a091c96c2a170304c90a61403c91d06610c1e2568d6971320520200454a11d,
0x70eaa89961a0001e02e3b5c2e08808821264961c383b160c40ec8459672ec7c61a00121154aa42de519dbe170013c2440620b24f664b1c8cc10dd6b0d186171d5e150002244fe139920026a8530b525e4a84e6f022d8c843,
0x9384f410b523bd4d9321e336c0ed744094b03dc820d32a9140580006391981e3bd4c823c08b324b00eb0d000c2a14c2861a0860f18ca5c616990458100b8175c6b7f53c4a30a80062e97c4508913ec65e00b6c34e002e862,
0x27220c424c8636200b5ae778725c540ea00175eed5dcbba3a97582f2d60ac169ce5ceeec3f880b30485e1ccb2785b0530a82472608ed97b2c95a586150a413b0d08a11227e64b197001682183f4bec24585de3b17b8ec9ac,
0x2503a80031b10a49041ded6f84752c168b2ceeacbd9823a0012c48a552a68058114ce9981b042632cc84b258000031338366329e897a580011ad4836f51a5a00888b524c643c035068c49cfb046385bc44bbd23a00136cd4,
0x27332a640809aaca829850106c6cb5ae77862a2584965db34c3cc9523a002440530a03a8159699944749287f108ee9b7d076f85a02d0a0628c544292406e99590b1001610933a7506c0299b30b132259df37a16a1a9dea9d,
0x6c0d18e08977a2c858ba27a7259e0bc218625dd4b3217e5b9ef4db13d254000b8178ea64b0008d81e03caeb6320d933afb0160dd324950002644ab7a5d6002843791482570b3196380d81a3069200f005a654b00024c26d,
0xb3047400267016031322ab06e99a4b8896f1854f949d68484c7dcb75b61000c0144eb25c0049c96677f0a80077cde98e0972eaf05e10b6184e9258000774c54518a412ef05993d12e525c004952d0ee9cd2ed0f01e575b19,
0x9c4743f8844b00acb4e0a994290b431410a4928405392ac541ba6501699c1b33612abadb705a1d40004a0a06f12540026d9904e52c00023a0acb4b1b99421492083bda96029850bdd2542d2eb6320da584972d1659dd597,
0x9672d65a11f9900024b85ac2a8a50fb516b6420f230909d22822b486b877e4b8008d6148273805ecbd43c03b744998bb92c78525c0048e9113243106109cc7021a7a6320414faa30284ad4a332b2e106cb26623a00075052,
0x76f85461946434ec82e85ca428a9ac49f3bf874003bd62d19b0d00063210c1fb1c4eacc84989f014ef58b0b692f6581ad97914148275ee7001e03cba2c38c2405a7d07785a59cb520247d67344231858002293e6d0f0b000,
0x23a14c28616114ef98e0434f40430d08f6641059fd9606765f0f05209cbb63387823a0014839e0225e644b0b0f017576e1e00099808a640900f0bca730284a70e85209d7ba372a0c2a1850d4f467e8a908c9f67e00235aa9,
0x800e93eafb0785a18e3ba112ef4b796e73987cf99d8684d0d166200012ce5a901596b38f161f001322489f33e92eb0f0004f4c644a93070b8580029f546a500a33f00126136a5800c4e440598242ca841b1b2d6b9de18a8,
0x9e014827061c401671161606c99e7930a60c02c060404c92301e07563924c9ae16000c670b0951332414faa3664e158e04802826f10e160005a2cb3bab2f663110004cc9942103a67336494621000cfc0580cc2c0d985306,
0xc431981d03c77b3ae730918cc0031083806ec158705cc42002423106161082e2668ec057108008d91ac3c0750a413af760c93ad087d8ff6818819b0365ecbec1d6200002544cb1c7080f0f21f34cab600580a51f88000488,
0xc2b884275ee6820d93380b018991559f293ad087d8ff3bcd025b83c080c27100006322544cb843e6d09a0a2268200311a6706c0e310b0b0bb8840000b018aa7118006322544cb3277cc72330780c322d8893c2f2ee310800,
0x13cb2dc39e4c4e0018cb4112a2658e384066791a02cb1f6d0400290c480d01ab1c132225dee25c20c13130000f01730929270c4c7128006322544c88b664ef98e4ec08588576b9f0ba5e585e240001e02e30ec420031005a,
0x63732aaf88524820ef6e160a614310168c44eeb1305209d7b9768780b81e7063426820d81a03563826444bbdc4f8a40580cc5124c1b96f26ae727a16e12ecc88e80051f2e00511e96f8a40028e4fa02b1400068136c7d90d,
0x4ce02d3203762a2504bbbd7a22c47500066c2544cbd177c2c460bbd75aeb04a050bdc173063156852741ba1b618d00ef03a99f33c004880a614311a6706c0e19b30b9cc9f84a85d0b8f454f0b1250ef70b00023a0acb4d60
]
private def c216_2 : List Nat := [
0x1214943ca15e2d1e4bab2e933c003059241e12c00023a1fc42313a0e5a48e800636c6442924106265bdb1c0a614024e234ce474000eaac24749287f1089630502b2d3580521382d157d8a0852497b5e9e160a413a67836,
0x7744e54c853534df24a80a25e9ad8d039084bf48e800636c64429241062544cb7ba0ecc98e0530a0294531392d20e54d37c788a3637b165fa22c9789b0b49f175818c2d33cbcbb7a325d048bdb778312678000f01a953e16,
0x2e0311d5e2700136583094092ef18b8ae124f2b130006285a1dd3bb14b8800031b6322144a8999e0cc98e0620721258329900141c8e9392d2a6429a9a0149ac1c8405fa47400083108c6e6780023a5a2679250fe2113e60a,
0x11765dc5a902518ac004cea0226d2c62b7984a7059c33646b20760b0002b8b9bb77b6313158004b13d094a58000f4f113be73c2ff150005324943fc8e0c588042d1d1482a7055017741671303d072c5d9409912ec69de612,
0xc59348947782b9e53b725024954a7e62e518243b20ba17246e2d000f4ddd0a4c580018db1910a4904a899664c701c8494e699cb4596c54294531697893358b0780b98ae6760b1361898617976eec85e0b879382c00598,
0x2ee1ac0062e9200d822c8c0149ad3a806c5e0000613553a501494910af8b8004d960c2242483662f89c006270a614311e0b24a1fd3e62010a493160a52725a589968c5a0f41cb176502644bb1ac24ef0b803b624eacbd60b,
0xc5e0e599097c258c13383608b2300526b4ea0183580006b88b08630000c581b2676600d44f30470c17317800c54c7133849c54002780620c389c1e839638cc84c88912f849c43bd70347859170166279ef62f0d61618539d,
0x24e0d4229764ceeac05e234ca1402885e076e21c0d1ec5d8b80031611224989835608171c43860a18c40003d0920d189a67c4614028e27c5e0003587fc418b04286b000c6c429247a77b7160a40d614c28623c5426444bbd,
0x9e14e8e8a4c5e0f41cb174d6c218500a0c216422a6fa02cfc9a8897038b800627c4d40678059c5e0031707fc40c4c9203406ac5c4ce310729ad9400a12f2330962e000c6c9262f638265e0e31072cc9358970158494ec8c,
0xc16001a13416820018b2695fa4744c892632f284a0ae77847400317092c143aaeb6f425c93b1a4d61088e800c644770586b14a2989c969c5c1ac001212715730550162757aaee3200047705e0b00020042e20c5e00317054,
0x124279dfd0e15b8b8003164d28e84c892632f284a0ae7788e800317092c1982e0c0ea8e892cb6436d01ab9d83b24216ba3a000c644ab84682760ecad73c92d9b08182072e1ac00b01982c7f2e94328e9e523a000b3d6810b,
0x2e8a3a3c014c660180827cc660030634196e760ec8fa6b084305e3300099f1960c3e4888fb0105c98c80049d420845a03553b38c800620c584909c9696265a31723a8e447429a3a0000f41cb176502644bbbc6342b8b83ca,
0x5ae5a6b03d377cf52af8a417f831a0e32c678891d0009b7368ba39cc4499e4e93042277e57b41000c5b19168b2d65f198a6272f130626968319cec1d9016b5d471e4028d8481a116b182d6b8007a6ef9ea0bf8cee700580c,
0x73e2483c60c62edda5b04945c86dab91d000c644a8996e2c71e21300933343ae0c7092da5c1e43e64796c2d7000a67132990011c88e85323a0011d07fb30c6d8c92412a26445b326380e424b0660a14c280750f0badc2561,
0x5a2778efb425c35e47ad7a6ac3f10e20a86f0f0e68af0008ce521e46855e47d57a6ac871054378787351d00041482e31a0a0008e8019212715726527cc41828528a627203c9262e62cc4eaed5e23aa64282d7128ef0573ca,
0x9a6de0b4836116ef582cdb0eb2c10e2674e7888cd23a0000309aa9b4380031062c248294531392d2c5934b132d00d01ab17132248953ca4de2bc5700c014f3151a6b12825c29850782dc1c12fd6085caaf60c793576ae23a,
0x93b2d9098fb5d2d01ab8f78c600247c939221013ab32028b5cf91f64412e65435c3bc43d6733c1eed040049d96c7796b800638125828755d72c14c8004742258e049068c1533875018badbd29696049cb4a6b5fa1011d000,
0x272f4d4c89911334dbc3bd06cc166d8750f02799e6227342c9d1496782f78618bf7528e800267016030081354ca0dd7db418c67c8fb2e49727b1c39de59d2bdd4ba61882e28a3e147a8adac33c1eecf0000bf2eaf7a57800,
0x62d36da14b606e760ecd79278beebd33c782d044f3873a70de1e1cd678000ea9d398674c004c586f0f0764b0000c71df175682000982115c8cf0003406ae3e87bae95320011d0a4b6e5a1e9db62725a6dac684740011d006,
0xc18c594cc63000f4ef6bbe6822919e006abe042b03168c6a64f91f6444b923180093aa6508299000f0657891784309ea4633e47d8f1b4e420865674630001241b31c62c2266680060a99c3c05cc1802c0649d4caa65080fb,
0x3bc405a135a1ea8e8002cf5a24787bb424680005787f24389d8d8530a04911d56199ac143ac63112c5a6d969ac0f4ef6d5f1498319e03406b88a6d234018029478af00124e5b9354692e11a0006380d13380b01918c9c969,
0x1883160a62725a535b1362eca00516806a2644ba6f7782b9e509213c4c9c0a7f0a60ee464740ea1e3063096ed2deaf55dab88e967a344500799e4a3472791e0cb624a8a0001d923ed119e0009467911cb425c87611c800,
0x8f81142e00a96f230ed1f86848e4003770a61410e168b2c0d6cba39918a4c0621c0001d43c2ff2d2ef5cd0b2744f0a4b2390012324680c4680010e0365e6bfc2d21c00099d7b00b01816932aab6120ec3c2d79e80190e21c,
0xd2c00033c0ea1e184a3a01802a3f23a0008eacb035b2f24e5bcb00164d53fcf40768e8004b8c523e9a14b00012757b2d73bd6d4efa3a278d0adb1d8af36dce9d7a9608e8000a5bdb18c0048d01603155b3c000c298437e,
0x614c201b1e46a28e40021c47214c2823a06c1165800a9192dc3a87861334e4e968b2d65f05ad10169ff131e43e6b2c9cbbd2dee70593a27845dd0e0006847647ab5ac4c0008f0fa68582c000ff202d09ad0f59a600135a75,
0xff66090b1b638cc84c88912e871162206b68e4298503fe0d822cb06a202a460753c6bfcff8006787c8fb1d3954d700511e210d456c169abef4eb00a4ac2de0e54374007fe321ff000728e5cc33940021e43739a8e800377,
0x122d6b9e00003a80aa6609b22a5b9e01d40007548b5ae3a800121270c4f0511d00049401d224c81842c846912a740c0ea000c6d8cb1c1322bc000ea05a5aa67e2f0d61482711d15e0f41cc633fe4918de200fe1ac00228,
0x1505aa35a0024a0198dd224c41882c9de2d2d087505c7102544cbd177c2c460bad1d40007500c04899d3303809ac49b19d71d40007529d1d40016b9e0a441703fb8876d88189e0a1325a455bbe4000009280615e9881b1ff,
0x62e22844b7ec4c0028420027334c0046c3c04949e006637489140598c80000600a5468e40048c53a1340c2662d4f4cb4b134381241eb054500018e0af132224203e2a189845693e762870003776f2a5d4a9274000028eb7b,
0xb5d50aa876cebca16330014898e0af5ae2641b5176fc99c4932108c9998a81812ea71e881e2e450a3ee32000c4c3fe2763811d3280b53e99c0a84908899b0a3191178b80008a112dfb1380067e02d3284708cbec1c313,
0x6b63d7190004c4cac031394272d9e9bbd6a82d4589e47618c80004d08abee320001d4148272398c81d6698600b989b171697a62a0b563324ac6f1962777c2d460bad1d4003190474cac8405a9f5464a1bf50c12a4f9e8e32,
0x4ca11d8e0af112101c0a7626b8d80046cc6b8d82904ec4d34c306260014763596ac6c0002e06a9a78d40049d1d43a8000a6150f4f1a00008e99405a6752812408a62c660018e0af4242258b4646058c81cc690152dc7fb42
]
private def c216_3 : List Nat := [
0xa182785abbec6c0004b8947a343058e370014898e0af0b22641b3c14ce2b005a6508cc55330977a22c5debad7564a4a3e355398d800313c5c1fc2e058636a764604dc6c5a9e99394380f424b054380013126600c0500aaa3,
0x16a7d33836c701fd909287034304f0b577c8700031b6322544cbd177c2c460badc700031b07f6374898e0af0b21871388906c1702bb814ce8a11a29d26a134204914ec05114000c4182b1b63762a11932b21016a7c94381,
0x6393ac44897a18f4458a28000c4f172620b84e71c5a2b47691e0b41458226860b17b76844ba20b413aecf84d468111adb513c88a0004d3ac28702905d0c4a9a913b675e494a12a14380011ca1c2d3581e9d5f2d48a023a65,
0x9388700049dc64870000eac4c8702704fa3adecb52280ba189c452276c1ff10313c14264b48ab77c3a8002280ff88189969c6d8dc23b154cac842680b9d8a7c509287028a00031ba4418514169c700d93380b4ca11c23636,
0x6329957a96a5d62544c80b8ccf4547a941620280a01177b8324ec64c4c8416e2dbc171980032162a4c71300009a0ea3c46400099d7d80b08c995140006278cc57b1c8c82258131643878d1635467c3d5a88398d6cacf9213,
0x1ee8656e60b0002bd8e03613299d9e3c101788c558ac4caea42356162b5804bd5f7a3830b949d612c80ef9de46c4d5a147d3b05097260b0011b03c0794511982746b524a4024811638a344ce258cc0010e16906c0e1e98af,
0xc2b5d16220c5d8ca4e1df3bc7296fb5b474028201d39198b8001d83e6d0f19000c253ac268466258b800313c145a5e9e0b08e9959080b4ce0d98caeb12a266b0bd177ce12b00b118357ddebac25017185e0c93a779a1363,
0xc19274ef9de6855e4ec57a3a68eb0580015ec731703611201933b3c77b88c5a8b174cec30649d3be84b191d33948eb170004c40189cbd3c5c11d3280b02299d33044c28c6445e140002bd8e099112ef45a8b174cf6dd8097,
0x63826444b16072c257fa610158bb19e0c93a77d096323a67291d632000cf246045c6600311aa94ce11649c8c264171c362e00182edb5b7c285a5e9e2e08e99405a6706cc6575895133585e8bbe709580588c1abeeb02e30b,
0xc1613b11a67c6211c248444cac2d8806a09aa79330158cc00057b1c06c1144cb02c638b8051ff2d40e5e9a612738c40032b3fec402326626984a75c8b0c27fc0060b2d4f4c9c9696276dadbe3208e12532a6701782c000af,
0x1244a1df37d8c82d4608a1014e9292aa2174525d74640015842e56061957d6be0cc180004b8947a2ef458e3200188d338384cac4026a66c4d8980046c8d61e0272280709957a80b528a3f130150151930580063719ada85a,
0x6378c55b80008e111859a7001351be62606c1fc45b191dc002331250ff881899697a65ab0585ac4c13b1931509a119892656421e005a6706d83175c645ae7d8f91d33950f0ea1cd986ae4d38ee570adc0884d000c1c1d318,
0x90c5c4988a13ec59debc107c99808e170ba171c006b0001acb682a05f33f17c6323b8d0269246378803f84d0003a82985009a14b11a675705a824bd32d2c4c3fab70f216a3604d0011ac2d0ee0ba69d5b87f6278995c000,
0xc4eef85dbaa2e2c19818448c80019e48c0990f0003171262284fb16700f05c083e0f22dc5ddee4cce99d801156f2750933e688790822e8570000fb1f2966adc0049d96e8491a9011fecf96eae820a3a8006234ce13180b10,
0x60c02c1e2658cc0002a04f0a748a69c880b21855c33f0169942403c60d1900006b0a41395c464bdd1983c2b79861213280b022a513361507cc59a021a0d60013380b0189941e31653330c0033c098121894660008e61e635,
0x8cc78d162206a31980049d3be84d6da3e3a67291d46600189f1ac6400188c28522a10e043089f8c6f4e75bc316225dedab8000ca841bc315229e3206b0a01464404e5708e63304c09011246265c6a04581a6607c1ac00267,
0x7b61004bb1a2220021e0758c81e1145b5b6d6de3308313ef0e7a0b7176f6dd812c2227c8fb2445c84440049d3bc77d732df22287e5b9d398b310d291100118de9bc316a2c5edba676025d8d4f413c4d6498402ed1f68e014,
0x13ad9593457000291508c4e1843156f70227e31bd37862c5ed8979d6c682756e472ec6b697722299d1c8000a748a320598d8694001110a214b11911000ae0271110a189dc0c6413e4d63623453b18de9857028f0c58c7d,
0x16a2c5eda0b4588821e49c59ab30ec10567c82c001de3beb7e1e00093a779092135d0d52be104afad12bcd7a4750e505a0b00188d54a67098c055c2aa6341898d0000b81e30bab814e20de1ab8000aa830ab810627dc031a,
0x5ba3a800267020444888007a62d458bb098a0300526751c132daa0bb6d6dd05800656131338102233140032b9867ca4e4b5426cac0049d96e84e618008d8aa955b3cb6a0300504cb6d6dd0588313ee02320008c6f4d95bc3,
0x3ed270e99ca3bc3c4d31cd5723a80043d57931c788f10012765ba123bc77d7433e3b03e8e9cc498c6999f00067cd108233e0004507ab44228001ce28e0283a8f91f63c72725aa1246acf96e8fa1d40024e8ea96e8d4ec8fa,
0x8c81d5058837862dc5dbdb74cec07500c01499d4704c1e27c8f1c9c6a684a1e1141d40024ea12878778efa1f228ba0e9b54988414d34c61e20008884c1d404078c9d96e4047f8fe5cc3a8001f23ec911720f10003a99f1f2,
0x4203f96eb3d6ba3dc3580093b29d081a50013867488b2280014fbad762a8c9f1110011ac788530a0c4078800a454203105975ac105ae357a6ed0418bb7863c400317114225e0b1677a0f9330114ca5bcd2a390a0c682904e,
0xb8265db3be1561ac000b000200abc04d2d80a41602e23ac4d3107f10001403139af61acb59ce7861340006b2da3a823a6501604533a660981101f316112ef8bd8f10a4138888530a0bf58205c2284a0d29f23ec78e4e353,
0x75c108000ea132f04558ac760ea45885c77ae1c490f1000ef9c20ab12af04750008d789b118550ac99c1b03866cc2d8889912a1a82e37a1600028406b09c19dd7d2224b22d5085c76caa0a106b0011ac2ad2224b8ca45e12,
0x4ce0e035800911488b686b00188189e0a1060b0b48a3148f4cb506b0a61405805209c19c3404224a3a878899678c641b04200122c78e3262a0dd32b2160e02c1d0424ce0d98605c5d6c604912877c9c45580a784a88b9949,
0x90aa98b8111129998b03e0d600245b1100c1ac7506b00099d9e6230a4444000490702bc22ccd9180e4052611d400035a620a40e19e06b0014885816d05d3c058000a445b454cf07860b041b2a16000035a620a614311b11,
0x15e22822e2e3fe3b80026701603311a650a4138750375f64458e0af612228203c19265c89ad109e825c7500007811f0adee56e79da0111000ca93116d4504e70a3d31e23a80046c0aa2c0298502221ac1602e09898989006,
0xc4613877089114f0488b162d2f4cb6b3013ce1e8d85c17eec1d48b82280001e839612444005239e2e104abc16325d4770001d43b81c036618c643505c5d63a80032a4c45b49cbd31dc1482721c1e3850770001dc170d3b1c,
0x8d6a48750496382288a0506f6e202e045000a4008a8d0b9895c411400099c05a900a0145bda280b93c9c42a62603a8000b00a61403c8781d45a88a0496382bc454cd06c1141c91160413b1700a960984b69397a611400267,
0x7c99808ab808e0013380b01988c082650a41395285c08c20de18471122298b3bd7825bc5bbae08c00291b7d17622de084700118d953c32da11d140465d6f4d8ba667823c444b1677a5be3304600133d8dc6308a15434867,
0x8e148271a71122298b3bd7820f9330114caa802416f604eb82e14254a118003177081213280b0229994a03eb6ac5adb5bc11f6dedec636560295101634a7c8fb1d33950de1d9fd34e00180c8a6201218b889114c59debc1
]
private def c216_4 : List Nat := [
0x114e258b097072cc8230006541182904ebdcade4ecb61fe3eda0563ac4b6c0600a5b8a3c8d61508e00311d074ce1701c0366181180046c916154228000d61141602e4c40189c8460aa19e3582e0002c0298500f21e02304c,
0xf21e02384609c4443584999a2bc230004ce02c062a00d6224453bd630cc05b09e26ae1dc148f0b825e57bc274cea45c06b0013c5df38412a25d8ccaf682f085b3bd53249cf91f69508410cace0d600311d0708d8a82e089,
0x6640e534b169993c69197908a00195169c140df1125b522bb71205d0680d58e48c114091c32602641080011d9280042107f05c4f0b60a314c2a267b1b7a65b4228460aa1a433c6b7403a85b04977ac704482e00123829850,
0x684434750000d6764efacb5a041c833420d6000eb0f85c22c0004a35c8784358002d20e305622112a45dee1027e9cc23800084bb0b5045b3165d48aed0bae1c9925a4c00dc22800638f10bc846001829dd50115c159de097,
0x4a09023b2a2d41142904e0d0a4e4691161388a6697215d441de09708a0002280a9605c81cb16112249dd50170e2b82b56f778c0ab7097adb440358b03b277c75112458b35a191a08a000580ea2248b170b432342c000340,
0x1322241ab160732c00e48c0a813c29ba16145dde0bbf16c0f4000340920f58c88b08e14c2837c5da1881e800a3adec620627a8a4e791392609a53e01808e002459252780180431b9e014c283117701184cb197820d01ac8c,
0xa01443348808ea4cb5033072e81e9b1c15e3101a8367a93c98513526c13e4983d000a45768110c4a34358006f72203116a526e81e98c47a822d8c83406a0d98e4f21124d9dea7128011c0032a2d5405d007f6360f58e0af,
0x1d400077099932f04580009e1238928af000114b532a9105a7050530a01e03fa90524c6c0891451a2671231c068198005010ff3c028078520e79493a0290114000450aa1a43383d07a00000a5d08e0014903d2d38283f86b,
0x250c5dbeaa00681713e3b32841980031b1d42658c83406ac2477169c140d844bbd23a279980392dd7bef72b7738d08b7e29c5002c8e80070ee082e0977342c8b93c223a001953022221718b3871243b80031c7080d04ab19,
0x116474b54880a6141be624092001d03d37a83108e8006545a824ba023a1414839e290124004d50b818a414f29204c08e8000cc1482706815e14c2807823a4943fe0a774ca8531392d444534b16128dda818a115cf29ce092,
0x72e25e606a15ceb9db8ba34e0004a09762cca01c839000c641a0356383b98106ac24e1c4b892664c581c866000198348675245b424e0aa02ca8b50490001fc4531b63812424800228141bdb880b85b400034632124b4e0a,
0x4d2734928397982b9e53ae2502495031724e0d1bd27c0b8509d983d0003a84c892632e1c1a0350b8c08e680034e2644ab170680cd8b1ca24b8453e623c5aa69be12f34e001c24ce0d426d8604676eec85c0ad79272800066,
0x8e0f401921ab932b1060aaba2989cb2aabc5aa8085209c19c3411115f22d8b2690a01e05800d07323d513cc06849c5727c5d53fca105c7660b80003d0938882a856b2e2989c96915f661950530a01e31016a34e13888b16,
0xb2e0d019d9862c72821000770c4423099632f041a03d0a4138342ed61388acb97215d661edbbc12e0f4002ec0845a9e996915c96aac597b30ef04bb287b65c81e8002484ef1007f636f0cb60390000b81482a2d165a67c63,
0xb2d33c23a5ec2318f1a0066360f42a8690cea48102900a13aa8e96a054002780530a00f43c878084148270ea132c65e083406ac24771722d2eb9d8622180e741e8000845a71129252008021000654198b509912af4c22b17,
0xc644508bc34df447e216501041c800554e3017622736e797685d072c5ddf0342f2c2c170001142258cbc062c0d4b7b100720013146b0221593304166423f0d08a264c664784305c0031783905c4f4010044ae0a415168,
0x82c658708b0b8bb6902930a013e443850044c12e02a0013c02985005c1383403d114c642183f6120b80061a70823c1e800554bb7112624cc0441c80005c1e43c0390860fd8e48f6122284486a70ef018b13216d85dda82e,
0x61622845b1ca3e5e4613c505c0024c26d4c4aa801021b2c97ecb843066e799b259c564fde002d000136b25bb0540bcb582b05a73973bbb0fe20090bc39964f0b60a615048e4c02e0aa1a433b9b7401885b0c277a23d9403f,
0x2e1140026d4c400acb25cb2e4ad47aa254008821000a434806183d0000b43c87805c22d8c84307ec259906a130e2416800a3ee2c6108da3c0b80038c11a0b40380155495acb597736e797685d05c10d8e25f2640b400336,
0x8a148272ed0f21082183f6120b400319084229c2042000a41cf021040969490330f0965c613f250f002280005a148270450860fd8e3091121e43438c7002381680066c2304508b6380f43cb840840052b25c0664ad2caa2,
0x3b1289afa140cc000cd2fd734e90ba049000f026d8b674430cbdd2608e00181afc0b8118004ea0a61083082e116c642183f638cc8448987814785b045000e6e38d970036592b0420013c02985005a48e4c26d4c400acb597,
0xc644608a116c70248530b22c0038015da958230331600024c2625da0cc230b00000f43a84900295acb033b2e96423013518bc8ec9d86bed490a0490009b531002b2c0cecba5908c1e0238665e4a3024927664124001d9,
0x5243b8000450a4138338b00860fd8e08a112f005b0ea00e006eba564bf76acb023bb965d49ddd0eabfd792ef3b2762ef3523566b0f25489724f4228009309b531002b2c0d6eba5fb2f76976ddc0eb7757f8617443c8618ea,
0x3ae768d51ad89c124000420c2bc9d05f2bbc75c5b5f0355555e05f139f0da1c1fd084000229234da98801596b2e2c02183f63897c44821780a405b05209c3a8228006322298e0334b23b82904e0ce2c058000084a4030815,
0x8a1402884200e48c00ceabae95827067bb565aee597bba1242183f63897d7f08a112bbc168009309b531002b2d75ecbddabb97742104e0ce1242183f63897d7f08a112bbc210006329704608a116e158e12b092a31795de,
0x1642b8d91ae76482104200020441b2a08a002e6d74b9d5d6e7d76aab5dc210000940a817800bac4dc16800054204411225dc0b4b6029058f0cb5b142429892b0010540030482f2d60ade193c146298546081016609082d,
0x6d23b80033811422c5805305ce2c302ed522176b80426183a80036cc1e1e4580009309b53147124c00acb0457761fecc3c39e165c540490a01cdb660f114171b4849000a41cf570040a483007c5dae302e842620c2c1a849,
0x8425640059007964637b30b256eede5bd26f554ae1912fb522a83ec1c84e4002023308121c137000e6dcf0ea1dc14c791110b8181d002e16c5e045bc09d6e18488ea000a45c6570084444003105ee0d479000c1e2c02e08a,
0x554234471390873c6479322720019c08a1173c41751f9d80f4610c30640c1e2b324c204c95a7c9024f41085d5365109cb070c8dfe379712b25aaaaa15433269609df3acd409c8004048121c43f3965a80015ca91540ac8d5,
0x126235a902d0e6dcf1390c01f2769112d63c976b0c0ba444002927405209c80010a114228007761fc405987873c1950a61d416acb85bb2c4e43c02e1165d30905c11ae1875000750c0461030a3ccc84c174000a25c64ed,
0xe020918016544887516b9da1e03c9a71465a27dcd05e8be42985c394e1f0908d34e0004508ba4747e760ab2f4ed4e5000737405cf3a01dc170299741e45e275af911a0d1c3cf111469c0030cc425e0ba0007863a8518ea,
0x24723a68029396000538a8786738001a7394734004f09d40a491c6b396000280739f6dadb60a37373d82e08a6d2728001a72d80a5e1cfb8d6bd05493b2d648de9d228d9340298780b8be425cec116e1f0908d34e00278111
]
private def c216_5 : List Nat := [
0xe304e88d11cf1191b2417612c18bb4624160e68009e049a4448e01072c001a70084849c4caa0248891a6d34e000e59cd394200d38298d7340919a7000294533c33a6000d391110048e685012d069c001cb24c20244008,
0x4056b10599e39e6621c21c001556d5daa41600251ca4460810001e23cc75d60a02000c8de61783fe001db30d5502ec5bbc475e27427b2106299d9201f261231c497614547cfe80039a171db0bb78827673387062231921cd,
0x918c100981702a4a097a611d6686aa9b43546de963e8326fb4710e3846824001e244d28cd080039e72504c36560ae8759a15663ac003217940c6d2d7164969ab808cb50f06d49ff14547e760bd06098409a69b5c5bed6bad,
0xa3e23051612098000fe8584128a0260319dcc885109d342c8de203e154c111855539e724e8c38098000da1aa36f041180004cec90463c115947c5113664723025a280008704eda711af12d33231776941f04b78299534cee,
0xcc87516b9da1e0fe88d130e2d04800a3d3acbd1fd000c9047321a32e2cff8983a2001801cb2d80a5e1cfb1524ecb5d5ba4556893080ab32200412363c488e6d720be1782605c76c2ec5bbc475e27427b214380c456324,
0x11d3ad928785548a0453c44725652cbd94ad5550aa19934b04efb526a03d1048002e22d237bae0c8964003d92d4958002694388e4003c166c5d9140007885c5ec96a439554afd50358388e3bed4380010aa19946b04eca1c,
0x4ba001c64e6a32e2c3c05c4b28e44c25c0000040126d4b60014528725c968004eba3c5e12c8007862a5ed8b7172ed51c8008e2ea180807010004190304125b01484b7873ed308a92d604d338235371cca69447b64b5c588d,
0x64822de08bb16eec1edda125b68130d9f5320028fcec0640c1143249de9844505d026f105dbb2b9c3005a5cf7b295aaaa15433269609df6a4d407a2600013ae8f0b97b69744b6127133b42e84b9dec4018a5f00147e761fd,
0x532000248071d49800051e4ba309dba596213981903011ccd04b336c240d676a622d601c7525f000f0e7d8a92765ad2e5cd11a2392f8609da0a5312605320c8183246689844581325af054e8bb16e191d825c00123188031,
0x54a9cac8d92573554be988a4f048c0aba000660cf43a1daae4004f10785e41a4812e84bddaa6ab9605ee62b3571552262084036495dd913483c15e8f0000851124a5570000be991a5cacc0036c4b4a980026d4dc09897aa7,
0x65448904a5b4b84f0b60a34c02a49d96b9da1e02e02e4be2344c4e6a32e1d99031b217284608b060c914c8f05742ec5bdcb7bb7305ea07aa891123ab89704bca52a51e00010420140f1050380076a2d8ba03491e4b80b823,
0x4da98a388292d18882496b9da1e02e2071189114ca090920001903006acd18730b11e0ed97a44000c424502654f2241db2e126821d93b52f0824000bb28d49904000670e1c1a83411cc42454f106209849c8965e0ed03800,
0x4b80ecb7b0e76eec8bb25c000c2e420110252253384b0873a278c8f264970004d76212292205c5553b80896b912f0c2083b2d8cc99388f4880010389377ac9c1d96f4ccec808e174880027abbe2f2eddd91462eb20103800,
0x22ae8003be4c05b1e1a39176259e0aba0013c4bcbb7764518bac814c00001903065023ddeb264b89801d83c4cc0455505c0d4bfd2e000908044094894ce12cb5ce878628ddd25f26422a47b38086980003be9e25c52f800,
0x718aa8088124cc9701883b4cec982088f650124003100640c025a67650c1c4786477ac99bfa5f12c4c99c48f0869700025c602c4245244062ae82e2aa02204a44a670820ed9432611e910002ba126ef59316f076ec933617,
0x240404faaa552a949b05c6fa3c0003100640c0781224b69b53580701048c09ce64d22704e88e1d40a425b251d4000754f12d60cd920ea0018898f3ba24628e4c26d908f0c0916b4ce3c0000f02472602480624588922078,
0x525a3113bb2445ad36ced2461e122259a3d465db8b913a309d73c40d42edd90490003c00392363c489223230769a409a6106010580cec4cec909b08c9198487800011a289c5a4400126136806244c79dd0a37865ad33b24,
0x980002605a0b6124280729f6dadb613c2d828c751224b6a287805c0d51c5d430100e48c0b8230640c0feb0911a9713933a0781240016b086eec4008a670970002a66d23c0003ba9ee2282e3691d4000249261003a8188f0,
0xb46f26d117b576054940ebaaa6dcda1aa7d14b0c9bed1c438e118eb0012c65624e4292915d8007123c04b050792c35da1775740015305b60072e751cd2d87340004c0627459208e118e31c13860d4a980032162023819324,
0x13a9f0050176dadc905c57600271369a2a142750a29d947cbb2ba000c844688e778c8d920b9064c067605e1d6e255d0960b4f2586bb42ee3ac0005c6d73b6460502d80f807cea4d2c104e9a102605de226b176f06d2096,
0x4b69b4919cd1d616c2c1cb7685b05bcfb75e13c248001d60c59208e118f28ffaba0aeaec514eca3e0c1358134d20f0b7abd2d93ede08500a22f5803ad4048c2aa99833c73e1c0eb0013b58486a57a0027896c782f105dabc,
0x6a03d1010002d8308f03c51682fcb555542b268ef1df6b4d488920200013192031098001c34e2a2a235c4861750c04bb1cd0002384638634e00195080774c78b40eb00069eaf04900601090938ab9329ddd5d2442a49d96b,
0x124e489345760000b929922ae8003106160d5180000982009088a1173a9314ec71747c038080640c2e688d3fa99d308610d21e0118135e8a19bfc738de0f18597676573ae7a02786f10548b42d55550aa4a934b08efb52,
0x43292960b513acbc8003019d81844b2ee488965de3b77642e45ebc95de00275332472bb0be17d5dc23600bef362bb800259778edc612ee00149cd89b2804faea40de5d8000be1aca7cba800527a52601738002fa62294ae1,
0x71747dcd88d3fa185010007774045493b0aabbc1803561ac4c9333212ce2c46bbc5e4bc80026d4d602009a7c4d20681da9653b8858980071747d2edcd1841843c4716fe249e20bb7642cee71797264dee7aff8e75540ba15,
0x11a5a1c4b74100484454ea0a6db7078795de000e6a025e4bbc4008b9d53b1c5d1f0b4234fe8615e8e6cb4202000130149687774045485a5dec341aaef000c2c792300b4132750805e4001010292d1659182f2b3022ecbcec,
0xf6bbc18cef5e420090cea0a61e5413145f33ad8716806a2341a39e740e185f0b3290229484fd180f66cf2ba120cd1ee972727676ce26a4d209901000076cc044b6d11a2428ca392f028dc8314000c92809685e4002732f7,
0x7e2419a1cd0007344508b9d8e2e8f82e0640c2e688d18430c308690f0f1638b9b6ff3e82d597b2c98409c6f52c0717930b0780ee39a68046734000432ecbfdd95ce17e2d2e7a56aaa8550ca4a582d44eb2f20008082c87a,
0xae13014835404c0238ba80107f4bd27e0f0cdd77b3424c27535b330260ce37aef000259bf9288de0ce398214d69f095aef0001882e4ef404000d3a022d6f0c51bbb10166090cea39a1643d2ef73ce8018a592f02cd873c0,
0x750c04180356264999a33612ce2c46bbc3fa2e4610789dedfc493c45e45f58a28450605d8a8003586baa7548aa06c4628c0832c5000527a586c5790009ccc404688e0640c1778a32d0f0c2616b5de001ddd017784ecb5855,
0x2765ace88296300c01ab1366c498e88006021882e48d9184d98c0006013a830a444b2c5c001d13fe28a753e05d82dcbebdb2d8cc8be52f8026c4e880062a28cb43c30985ad8b0007774045493b2d61542b84c4040a580471,
0x95c870003c37882a4b8a1c2b25a98a555a588550c9c438cb05f69db3171210e00066c8a0bb0c2784bbc002ef062c584708c6e5465c585562e744519382d0f0de0a622765ac563184ceea0181360b89854e8133a2001dd8a9
]
private def c216_6 : List Nat := [
0x95c564003a8a3e17096a9d628001cd8f20c2cd81709662600101471750e6c038083fa1542bd970f165a77c854c299c110135091cd4dc6f28807c9694d6fe24977da4b476890e16c1849f1e293d2e2564b555542b268ef211,
0x930870004e662023447032060cd0acdb72d16d97bdb52b20010e16b7864f0b63130aa15ecbd964c4984038136287f5778c21861843c5a412c22895bc55071bd4b5a36fe512d12794f84f4109598e65c4b555542b268ef211,
0x2d8c58308620b80b9c052111622461b3676e10c1fa59666261898006020c1308138dea581e03b0391cd3402362c0010126760208c184734c20f009c6f628001cd8620b88097696b626001950eb1002958f3bb2d03ac00007,
0x62623846519716cd98b59606b65d80b180c4170b5aed2b2001313170aa15d8b0610c41712c8986325ac1fbc36645b18b0004cec14119360780ee48a9d5560558c800736185d02f92f0c5c003130aa15ecbd964c4c50b5bc3,
0x50a4ad8e0004053bd923132422353126767408cb628b4724b04c2619d80c18d8008e2a114181763400280b9b5f248707a826262358b041668984963190009959d02002a0f934b160009770908b626000e69d1b30484ac831,
0x7c01545db689fa22592800a02c842a88d6d0db449325000c6c45b8911a2619d2392d8c780050164215446d1e6dae24490969f08e45b31b000c642ab1a0c4c6cb5bbb9f44842e3134c4c701f841c42c64003344c224009b67,
0x640c18c88e118cd98f327656ea28f85c64ac64002282ec309f03de7322fd95800a2a5da8f898472cc8b6327000974feb8964aea02e31e000c06763250b8c6d8f08b6265ad9b0987860fcb63326360027d0a964a48445a81,
0x3fac6c003190536598d88d6745adddbc3b3165dd00c2a3e26045b3266c0fd8c8004bb3ae8f36d636c79d43013fac6c000620b93e8b5b3a11c249c0055a0383c90b1e000e244b08a472cca808b60821567c33a124c6c0031b,
0x3c726a52a13678001ddd01152bb0be97ca5f004d8b2b0013b28f83064e2319a0906600ed870355f21567c16f7944853131c6380019b32b64e001cdb1a0aac94002594badb5e508b112485c4b1b0b8a05b405563c001d4301,
0xb2ed9ecb0894c499e7e8232eaa2e49934682001d060f5043085b1344dccf01a49302e9aace33db3b679e02e1152d0294d3a2f832600c2036cd0400187373005a0000a894f06f0d82f8fa19f0006cea14449459facf4004c3,
0x632002751590e41cc28319063696d35a763cc943131c0b93e85496b9df234463e01773f49aa8b65615680e0f2425640036850c4a5958006382611c96c6640c1a088b776cac5c8b776ac7000336a2a0fcb932bb30485a0855,
0x11d6998a9cd62a0012c8a29d947c1826b026a193485c0765bd873932ecc940031911a2384ebbc6382e58e000600c682d31e000975b6b1b0ae1683138961aed04b0bb792f70bb96c16d2413f4f828e4a14e31c000ce990829,
0x9d947cbb31b000e244620213af298ca59636000e69d13a20018da5d9d61898e05c4040ca463040740f93581a25a9f199844404000e6b890a025986bb47922ecbbbc4648c18b6034074ccd8e00063c1858e031b4ac95e55a7,
0x4c2c6418031628c61010002b24984026d777404040a92d61558a9d10a0145800616361702ba0211a2898ccec0620c2483064d608c1d83c0272454e81c2b2001de0b9404f298ca594040004709d4048080030d7682dd8d8a2,
0x4040026805563c1850108d6320c59208c7822b05bd1f144261eda020014792e8b9404c542e05750cdb40989d4c2c6418031628c610100071223192031632275e236d176169da3150013a9ed85a12cdb5c4e1250cda009892,
0x158c91e088c3a20028f25d9d62e58a05c62ac644709d648f10190bb154c11e0bad0740f84b17b666c5000031076c198a800712ed046096176c91ee03113ac658a000404202db5b58d0a0430b130b88e5410982593b130830,
0x38a70e06318000be53383b03e9a98b0006740a57cb16628001b6e12114808004d0a025a0e88002b228c525b72705a1e1a622d6808e8880b6d3aada8508d11b0e685c2b2002681d10aa14028b009d41858a08d144c668f831,
0x76c604c1346780c025b3262e001f194b2f49a997129630001e196c1842da7c39311224094cfd664a145e03028ac598e1347cac605f3160009bd35033638001f2978c425c9ceb1ba7cc60dfb180005f0dd52b63600200d3e,
0x19302e101b662c0018b0a9172d059297d369035f58cb820fa05b090472c58001b5387522108de68200205c0c38ac940059e253676ce2694d40998c000786c58610b67c6f00bc59e253886ce835b389a53502662c0017cb17,
0xf27350108d62c5ade196c146e805b3c0120cc82083fc4256400314062c5851968472be44c0902580ed30b2e060c58003a062e0a58b09826822d1cb32a2acd8610b60605c81a26e4de05d9ea6a630b859f34017d4ea94b41,
0x1125b1e23160011c97e13d008e8d013390625be793e3118f805e8b876213940cfa0b25ae772020000c8184f25fc2302733650c0d531261026808004f02d8f0e910a939a000249590b21e83d9d110048675053504a054005c,
0xc81830a67a001bfb16062c567908c66cf818c4ee2d60fe7d30a09cc600003006a5d98552009c2ec5ba8662e5b19909024ec8d30921630001edbc412022591b17000ce4190309e4c284604e66cf827d0352d62ed90b3a,
0x66cf81a104e6145c9d88bd7c65bdbd9b67105f5f5be91a4c580032580c349c4000688600c3c176f60020fc10840325a20002fa6d0c4410686001b2e0f242d0800381a18da26c88c09cf819eb390625bd853e32dc2f5d8b40,
0x614232d702366c0fe770595dae8636572b4c30eb8da87c75c2d48be17e5bed6d0b686225e2890417448b92b9aaa789244a34040018c5ac416660e79d256082c001d73c47c161318000c602cb4062c0c58acf260cbec46168,
0x9f4a19b416b4160c58acf260d23446136078cd9f00bb16ec593726f02ec580003006ac5cb633213049d91a61242c580033a6325b045889782f105da0b00080830b1627a29054a6d7873e9dd84e242cf59c831b4b3c983490,
0x67b0de1db367c10801f97791b3c98334026c0f13726f046c580008c12ce161d8006153784b3367c1080bbc37000ec45b97278737851bbb74366090859b2f659312610264b54ec20000c281fb3a91a0a49b2fa918165a0000,
0x7865ae772fa0b10800026b026c582706350cd000033d614ce418b160007343b067404c589e8a41529b5ddbc39f422cb604e66ccf5a003f6740c6793069200f09b0234de8080030a9bd1f02201325aa79378236800018b04e,
0x2d62de77bc11190800031560c0f13781f8400fe774ef118aa0308595f6dccb43bb7945bdd6b4329ae21bdb4416e2e4c018777ef85f7890550000db388710001c64ed550178148585f6aa00036b6ca1661b8004f9208b6029,
0x669be320006d7238274205429a409c410009ac09a6984123833a9e50c08c2733d6140c598b2125ac721f8000520f991c200001483b36b680001a00306720c64802355108031aa800029054bbb87a0015406791c5b1e1baf,
0x5032500043f24c011408599dc0ca7788c66c0d5312610271980026d4d604e1f8000a6141c6b8c000e31b5850550001011261009b63943d010aa05143f061104338618c80c58cb212d65a1dda02001241830230753d191936,
0x9300024c926009314b5bc32d828d993bb5db662cbd964c49840992d53b2640048c9df2349b4c50009ae1fa9e53a4d896ce09320027d2866d05ad05c3f06201277c8d5024d82cc8c930001c64fa50c5ae330309dd0dc2c921,
0xb214d4328187e0124c00098c5ade196c146eec40121116cd9990354c49840992d53b32c004ef91a2309b29d87e4980233606a9893081398c0024c0530a013a4c8319cf370b5bc3146eeecc1215db65ecb2624c204c96a9d
]
private def c216_7 : List Nat := [
0x99a0017fcf561217014b87118229924980013ec9e16c1e0c242e03c5fb25000340404aa033c949300c2664cd06339c284fa6d082d0100060b3141d0590a61f17db422d13340016b07ef0c51bbb10022d9b4cc001260194cb,
0x9cc0023c26f0793840026d4c40126a000928141c1498078bf59705c120e1c464f499b66090cce99e0a6cb034b2f34c93c7b01186d374940011e53547503f34c002624c269409ccf0007c8f19f66a5338003242d0ef1e5178,
0x9cd0fc098044c3398004e60089ad3483b078bfe6751d03924a488239cc00137cb70472e08f0fa58f474002614ce08e7081c5173981d83c923398002fd65c9a6671265af27653be02d877cef3c358e2dcec3db6a48610bb5c,
0x99d560044b63e6791a93532023e48f2be97001011a6b922071a88004da09a4902596c7ccf24a2ab00017eb2e4d31e42e4ce24c09669ca76652d81a2183c93d5a8a1d6a20023c26e8e80f0044cea3b4bc002f66482326a008,
0x2d0f29a8c3f24c0119957304d5d00401302ea623f2760b807c1e03465ccda41890119335a8800ae80ec1e2ff99d562ba0005facba675581205e1de5740009ba3a00899d2da5b9f33c83fda92be1f35cc0052f6a20ec1e2ff,
0x24339aba4ceaea022bb82996c7ccf23526a64047cabe6a200130a6702607011d760760f248d77000cb8d2d7600098814d96a5f65f0dd75000bf57f83cae8002674b63e67925152f0009ba97d730260a530ce60010f673029,
0x258f01b38b62def09f18b8af35e09eb41a8b4acbed7a0007ccf21de68d5e4002c7972766bc0008f6c240983c08734ebb8006a214c2daf60525a27b38e243338772829280980e26b6a2001374b70107e25b494001251a8d98,
0x112db6be800ae817267577af565acbd7cafa0f27a8897802d8b7ba27c630ebd0009b49a848089026db67a84366d5eebe8003e6791a93532023e55f57c000b1e549d943cd86bd8005ec98409a6a9c20ec1e0239eb2484488a,
0xb2ea093b04366d5eda88000260726983b07924649023b520026d4d311210e7acd30009b53126eb2c09acba82b5010e7a8897813685b16f744f8c61a62000cd8335a80011ed84d770869ba4081aaee0002985b7202da7c090,
0x4da9ba6a12600809814968b2ccc98483c068cb99b0901193d266d9811365c58294c3614c0fc7b902171cd1447c7498bc8b0000d44b5bc32785b051bbb10166090b32afb5d02e4ceaef5f163a62af56a530a6b8fd65813023,
0x3ecd488135f0695ed0bb241136a6d53e3a4c5e6d580018630a92daa00146e91979b52001ae3584315ec004a796c3ecf3c9d57e0d0ecb366a4d7d0a57a000bfe4c05c0a03c24c0008e89aa6703ca3b5dc0001302ea8aba000,
0x6a20019cb510ce2c0b5bc32d828e6eb097760f12e043100db19b053118cc0485aa7c7498bc8b00002c00457493014c2d8f09f617051b8e1600024c03c65c9c93482324c01145050704242d5ca7af40a57b49d3b9260001f2,
0xb580024eca73b96b40005c99ce1e6788c65f6b00026d9a8498020290680cd9d4dd66c231978909e93344536c0a16a2d5da957e4f10847b58849e4c0005fec242e16c05212e7dcd40a0e09c388c6493d090a614ce4b011c91,
0xb85d4bb3a9bac0018cb3a100484b6029096995e1cfb5ec99c5485070546ca55acbb4232eb4f41216b000387b5c172ed000118229ecd232e3758003367c08a0baba9b5c002d646fb5a7c8fb35220cd2cee35842ecbe7a090,
0x5ed35130a677c75e4040130472da5396c096f0e488b71760818bae8a1a8f6d580087e9a64c0006a326004574b580f134a7224c4f402023544a2828382bac23095b2f1216ae7a04b99b5ea67c6f0681723ab51000cd9c3be0,
0x4ce99411c910384b27a2176b83d56da3d215178af95d8a08f40045e8be6522f0009304989e804b562319a32f1213d025b3a99b6626788ab2c0d5b6d970a16b093c7e51c9b0115ab0011d53901e2571f6d600066cf801a976,
0xa4b4035674cda2f08079549cb79808206d8dabeb47a0017b4d4af202163cb62d812de1bc11522dc5da3d100c662f2f2a582b0e0994a946500017d2fd032051c08bc001143177b6d05f1b67a1a764ec16f6a4c6490a61,
0x25920cca0008fc9b011def000f0e960a936c70611c0d386601f45dc0009b69793d2794b0db1c1847034e19807d1768003ca5ce5bed60005ed351925790104865b2614ce12c11cf49224b11e80047b350ca43f02601130994,
0xc100017b4d44c202009c6f0b933a53c9d5ae5b025bc347a6cad588c9c0cbe7a090b56001f022816e2ed8bb67a1a6b11ad2c81a6dad5800a91538e0a3d000bfc2e4ceb56650464e047a0a4b40356740ee2f4f412176af792b,
0x358230454dca593d1e21891205c694dae0012609313d0096ac14835674cc99b45e118cbc484f499a229b6e0899c55c044b63c87cda91d957e840802c458405ed5800a5e1989e2bf47b4b1081c358914cab9570011c237927,
0x6ace9c74f68bc20090b3266c3b84608a0cedb6be89065f770ca0006a219cca5ab0780cd8cb3a5ed350401212d812edaa617876d8098a9b6e8f4e19b2b5d82a9640d36c6500017e18f03305000a58fa0c4e09000a0ed7050,
0x865d97b4d44c2f8ebc813168b1e3cd263b276011b5a6a52e90ba126b04311e34968317a95a17000bff040439b6cb4465ab000c263da5c086db19b0530a023095ce86612044805cb54ea5f19796a2000ca0530b6bd814968,
0xb556b80052674c511a88009304f5a8867afb6ac2e4ce42e24044b6db5c232d560b38070ea42170014aea617ec160019b2ef06abdabcac73b2762bdb5220717295d4c2fd6b8001c038663a2e45c00136de008c66cf81b3835,
0x264ad63a853b2762bc35a27a87a5745ca566b0d5d488b80019b36706abdabcd7827af80bb60b38070ea4614000c247803c0a13a3088005ff1c01983c4b810d7b3360b623095a7c4f20854229b0a0c1c33b512e2f01d2090,
0x7465b90b8000620c99c9940002c0ca16b7864f0b60a3776202cc12166485ed705c99d84433d7dc2824044e1ab54bbc460b0000f8f05d2617e700e1d48c34001e00b6c2822a2e596b2ee8861be3a4c2d30a0005ed35130d79,
0x120bec14e1a27a9b6480080472da5ccba23985000517a225cb0d00087b45cb93b1a222f4483e36465bcb437bc28000db1b57d702cbee11000734930804db0f40448e2d8f0ddb3af16f6b8004725fc4989e9cd74a1d833b06,
0x60cce41d03cc23850930804db2421e8080469be4881f904a701fa04c405b014c205f6c9094859118f04b93b117af8e8696f904000f21f36a6810fc4f54080025b4b9974473100009e42319b37e07f85090e27af93d679859,
0xcb99803f118cdb128000a616e7db8e1478900032ec28f81e093d2789b534d74c46000b93a62ea2ec55cf17762270a000160bfc2936c7253ecb60a34b8ce81e179794f8c4488a64ecb99380042e1802e5ae0ec19d8b33d,
0x64e0c19ce246040f312e231198a9e1e262d6c9c000a3c54149b63921125e5e562a0018a0bcbca7c6226d53841218a800392752142d53821218a0004fb0a4141c15a91202267a4cdc4c0019b03fc465b1e1bc12e42edd3623,
0x390621ff62e000c9c2e6260a414c280b0704e1c1808c6738b8484f408333444cf5b536a9f1d262f2c9c006250793d44543dc578b451bbbb585ad9262e000f0e8d96b2dec9173968c5a000d59aca918ac004fb1e04f313000,
0x9ea9425b16b07eeed9b08a4a0002be1e43e6485a9bca4a05be86a50000c082985b71d8cc003c31525ad1e9c3c5cc0a7a85cc238c44608a6485a2d617d19303318800782d9f15d2c7d0704c40cba89034b78aca1b8c400325,
0x158f6d8bbe31205e1b562ba594b4c9d03000f2b1b4f60a18adb852c7cc24065d038202ce818005e46c8bebf2c6c003188530b6e45c938e1558d4003025fa0f318800c4a0f31893c2d828f19cce4a014c2dcf87202d928000
]
private def c216_8 : List Nat := [
0x2f22edf1e36c574b0e0d441c4385f68907b42e52196893a8411c356486002069b174519ca614d4dd2deb9ce101095521829026d5d7049d1f890c0036d726e58480b27b58d8005032705a2be4d4648020464b666cf04b90bb,
0x6a4d7d9b2142a00021ebbbc565ae06cb6af8790f98046a69a48f1506af0411f950000956cc1211135f1b6ac796c5ae69a6202e4a545a62000eee7b16babd2dabe579ab95752a8007862a4b5a3d38740c90889af93d5e203c,
0x9fae4df19292f252142ae828a92a5d150000f0c5496b47a70ce440ca0631c710898222edc9e3616890c002432785b0519500740f27a88987aeede5255c565acb7c0d96d040c05795f6540002622a0486be2c796c764ec03f,
0xc6733a5b4b823c46884353486001e1cfb2d6148298506322c01e03060417267387118c9014d7891e08e5c11e234421a9a43000c9c3b0671600c19ca50c6a172676112a014c2da432785b051a55720484448b61855f14136d,
0x50a0f00fd1d64e001e52504c54b2069c119708e080d0169045280003586ae11a62000810f21f3046d4e5c11e4080012acf6052bc9921ff2f8231e0b6716e2420bd3d362940005744d290cb60a37765ad8c83c61323c18023,
0x2a04984026d87a021218760ce2c018339c6a172676114a05b051a55af0eede52623c87ccb5c0d6a68107f97968d044c10b0000f0cb5a502705a133b24046231e08bb64e98a9641138308ce18d07cc94000367516da894a69,
0x64e141c109625aa619a93c5400840b26966a001e1d1b7825e45bba666a0027db921465e5e5080116cd9ef17564e001020507053a04b16c782cd5e18b72eaec1218009f6db0b60a36749710200039b1c89315000065241078,
0xcd43005c904f0cb60a3674eee6608b662da84c4820005ad05b196ce22e41000722a0d42392282cd4004820b85419ae24060bfd2183c64f2602812627ae0aeb096486002d76260a0e09c3896904000a86246051d12183c,
0x24222d1ebe06fc9959b1c33582dc5dbeb7d0f6ce09b61963744c41181b526040e2b6e2b2a25b684852059db5320a519e136295438c80009a6f0cb60a3674eee66080116bfd9b0439a60005496b63220045be016e2edd34d3,
0x27b5e2be03206abdabc9900018ae959c03875227080067ac2abe4e127af810597716ce882cd97b2c98496a6f04321e591d73c4afa52a1341600136a6b87ea7c968234df384003e075a5dd058007862a4b5a0b674c6414880,
0xaf934c003c3152cc59880067ac2983315079209b50981453c99b61a27a9b64802326c9be410001190ee7a0a2904001b54f91302885bbdb662002414d30c0170c813c2d828d9d16b998eed98880b3048445b3608682e674e1,
0x75a7fc5eb7b9a6001e1bc11522dc5dbb162ef105e9686f789de516f62e0019a8600b920a674d311825845ce06e20c26655e0b2c9014968aba956ae008ae69b41312f5112080036a1302899893c2d828d990309989565b121,
0x8df34c0043d9c2f83158b7176e9b08b41822fadf31c11a15223200067ac290bb0662b3303005cc22c5c930801449b632317000df99b3172785b051cd32435f25b1f23c6d49a9a131f2af98b80087aeede561a7c05bc4c0b7,
0x9a8bdabc808b6b6dadbd032d95e25b13d2d738673000786f04548bbc568f608c0d1a140c0057c9cc4f0b657896c4f4b5ce19cc001e1bc11525ac5b8bbc568f5edce682234096c0d4c25a273000c620c01aaff8e13501e013,
0xc715e0b64204a1261280003c87ce51b534638e0006319a60c19bc980778dc003368c848669e1199d398184ccaf98dc9e16c96d398003c378340c548b71765a315b417893519e267a58224041367d12da6d989c6e00273035,
0x16cefde00bb3200010106c0ea2c1218760ce64018c824a02304b08b6e33821e85906133318b240c05a18b8a299b3d0580008778ad76317000c5c3c0539cc498400a24db0f4046370b9846672500612601db2366e0d528000,
0x124c5c182ef5ff261d493d2eaf81218008e8c0b11c70930d449e9757c0c5c004ef2d6f0c1ea500008081803f6241d43c302c461101d4f44860018396c052f0de0af516e2ec2d3a6404001b5cfb6d21d43c05c6db3f1c9092,
0x860d26a324ae8484d2a43000c5c1803f6241d43c4ce9044f0b648699a1101a3249e93509083aae95da730009eb23c994cd000f0de08b7176ec24100060e5b014bc3782bd45b8bb0b4ec18b8004860c5280750f13d01db30,
0xc461d6904fa0b21399faed0472eb10318200470fa03f6b2afdb10f53e80027ab6d0b21399f8239744008e11857e760ed362c46001f05242ef398001cd320148270530a090e730314a01d43c4ce9053d09e16c076cc0494f1,
0x9a8e91d48132e31bf1b8006051d17e8430880d1894d46481e0041219e899e3403e07407d6bc703e47d80e35242a408833496c4b18ef0f56b588c004f27020c4190441253989e8a41530f536c7278648404061af85b2d54b9,
0x96d33c1f63c00136c1f63b27828ed550d16cf3090d7caf12d89e96b9c38ec003c37822a45be2b682fa2960dd3826daa4d032e02b286e3b000dfd280920893d71d0006dada84905c6d18e4003350a61431183006abbd7fc70,
0x8675f2b996396c58c004f40758ec494f5068c90909a54ca4a31d800c781127a892c7b6aa868b6785494bbe3c000f0de08a916f8ada0be8a586d865d037cd6dcb45b65eb6d71e8009e98ec494f50860d26a2f5648022bc921,
0x2c60c8180354a13d17acd499c12ebc808af12d89e96b9c258c0063a99d8f01fe3b0893d4494da2c64f0b60a3b552da86d7c16c485e6163000f0de08a916e2ecbbe2b47ad06875257d14b3048b330e704db422a063889c0ac,
0x2c6000b184e66a1871c96300058c18cd30c38e67a053076941984ce12582418035096bda4c4d4af24f4044b69c25acb18009ea10c1a3249a8484d2808af9274942c7420ba1ab8f7c1200269b350a734c006370c38e429850,
0x2785b0fa03006abbd013098f7351d483c0265d534be027a7d00047460410c220349dac926a0782435d27a5aa4ceea411975544f809693d9ba9a41d1f400090c3b0673e858c3a85a0e6dd490a810a6940188326245ade183d,
0x90d2848654aa801881a4dd5deba243000940224f191e4c9280009e80e9980922513c534834008c90d2a50000c1d84b328f60c41a12d648cf090a4300133021b09404000fa0750b4dd490c680525a276aed2d67d000482,
0x24202030e392d93cc273854160fc1d27e4d24a10100039a6402904e0a6140fa2020ea1a02d37524290c1fced8d80a4fa00062e0c64cccb4860024113c2d880a768780b9339218320600d67a3079a8c901dd7424269598202,
0xc6e00277cf499cc5ecc1219960a41f33099f32c0049906b3517b0085af32c0057cae72daba8089320021eb76648f8270e2b2d02de93b41362fad8b80066a13b1bcd3486002793819cc0c42209227a29054c3d4db1c9e1d98,
0x7864f0b60a3b54eec90e3799d3849ed78af80c81aaf6af332c00380a42eaddc89216c301e2e3700132c18832088c4a67637c745b1e1bc1c7a2ec493c49960019912d4dd5cc04121ab92d9bb579abd5771d0004d91e935821,
0x2702b2043e68675f261c9d2b659963a365cc76501000ae600c90d5c96cddaaf579abb5cc0057c9335ce5b5982780230dc3d9a98acb42f2ae60027a31707566090b30932248b63c3782f105db17000c4a77831c6e0026596b,
0xa433eacc121010184b65aa2ee13abe3e170a82c5b03f7578802c82367e82c002024861871c84e0a61426583007f8de67317ae65b014bc3783350548b71765dc0462b47ad05e2525a58248e09b67b2fa208d03166374658e2,
0x9e21401983c646c1c1d1f4000dd620b6b0b413a4116c1473b5dd96b3e80019b1633e81d833a020ea82c2d0736ea4854084e0a68da36468998186659630005a01aaedc6e5ad1b0009e5398188320884f4520a987a9b6393c3
]
private def c216_9 : List Nat := [
0x895e65ccb644c7c9a4b5e6c43f9058006eae02778590620c8d0b128e41c82d0506da684003c377628d010009de0c4193129dd8e1821a18412c9b1cb925047118a8653cd88111d8590684001f40d81d6ba36c9049a4b648e,
0xf0dd9b6d5e0b2e92674b63c877abcca3aba766ae2be3e80023933d0c2171bb05946c8d8003c17882ed218004168c51b0449eb3cf1c03ac409a40ba36000cdd8183a46c0027a3060748c40043f614a7d4e03103c07d37b1c,
0x5142489927e0620f198317000dac280533e85ade183d40422d1b0009df8dc191f4000734a81261009b4044410d8172d715000058c9308013a9b4042022d690cb60a37782d8611f40a41d83bb6c2c6000fa0673421b03aa36,
0x24f32ebd4cc000c098b850c570201884460ec3220afd9972da665744db6a0022bf1f63fdab4080009a6bd004998000fb1f23d8d7e658000740cd91c41000c90b4033a4ebf5979af3056ec495bc7d8fb6de8d68210200036c,
0x83e2da81800a07330b60299f6c8d9262b0974b18119332b4b5fa8b9364e9aa817b9980009e0089f73502862b2d149e963bc36432c5cd4874ceb8720b31810a6818008100c8183248e138184d5d0660d095b17ab8cbf04481,
0x87a809bb55e9993382e6260a18accad03ae7350041950005b014d2c646c90ca993a5afd45c9b2760ebaa80c032a00281b24062c313f3074a15cc0016877949c5c9b2683521f58e41b7000494f1068609863eda5c5e46b3ae,
0x9972da4e9df1f67756235f3b1330004f4a069a637b2faf44f6dd9f63e5386de352b7a8548116a8c2805029fe8c10f9215730000e81e307a06001464682565a0198344f8e6a4093d9973845cbc5a4a5ed979278df5ea66000,
0x544a80108164d2940002a59021101a25065f33d28000256a894781eae60001e5036193d0224cc0013309e008786f126a0a92d165b15d97a5986dcd29b1734969694c2c4a50b10009996d6cbdb6b2d6de6a574ae60c42230c,
0x11a2379930007d8f9352204419af8449e864df6c4d31e4180049d42277e3783e2e26267a529088841afac43b11bc005ad8df1bc004f59e612d280009e258a6705c9989409e008786f126a0bb068ecd861792c40012812b,
0x2c4003120530b9898ca80024c2004ea6d6d8022ba0504d308278d03066c8cc980032b6609088b114e11b60502c45b014bc3789350548bb0115d315d2c4a041a4e9930b8ecee70c016973d2b3d9aaa8410aac43b2761a9162,
0x46c4984ea6d9e73d40431512d8e13f4dfc400e80b269998001c0c3b1253d51b00074ae8d7e2fe2dc64c0015046c1b03a878326654b116b7868089e16cb5422c455266d93c4284e127a9b6ba269b385c6663c00b9679d259d,
0x88684004f27030ee920922f6f12933c518533c004cc0eb3bdbab800620c82c8926093b84b333074c8cb43bc172685c2bdb09c4f14327e251330001264da684041a10013302706c66ada0308926db3300033d326185bb059,
0x451da39b1c0755f00fcb69744708a9196b4b15a90f542ad890580087a80a661a109c1b21ba866d13bc940310641113fa7e9dc4bc042783420019e9930c2dd82c9a187733e770753420009309d3429b42e00841710518846,
0x100953720b0009fa5b128044c725d01f2384548cb5258a854ed362a060023919327abf0004f50f416679a0b5f95f26649496d86d058003e478da9b522023e55f4cc000bf17f03a5f80023629341602012a6e4160013f128,
0x4df5e800214422afa948003b0768ebb62416000d088024222c454f27020c41920b09c1b140cee0b2684002fc0c35f105844a07330234b60660226a20b0013b82cc6c0671d89427f4fd86e818004161d6770595031b149d03,
0xaf4112d7075998db5639d8c6ed85a92143420007c8f66c58dc004fa07a16549aed416b1e94ac56c20788e2c8b5c0002706c9f56a000061af95e83accc6db3d5639d83b4d89a9a15af40027d03d0b2a4d76a0ba52b140f01f,
0x404954b593896d5f12a80070024b1c16b9de0c41957a006021370255261642d3120a01c9b6e3a000f0d014faa4222c298c3a418e00027e250a18298506255e8001a12d6f0d0113c1462009088b1153c818832b50bf030d7c,
0x1004844588a9c349a7a93dc7933abe5784aa0017eba42e38f00063c008486ae376abd57592031c7b1d31180f4f988c004ceaf32db1e800c76bf718b02c460ce342d73ec7c9a935f2058f0004ceaf92db1d8006dacd4454ce,
0x57cef0ecb6d1253e197970c780017fc709b60ce6a3244ce04c452966a25c5d217a29b49711800c1136e6d8004aa4f0018087869b66a26e152498b4596c368f6cb9b238766293d317e83212a8004aa14c286232d6f0d015aa,
0xab8809bb16babcc92aec5c0018f0b5bc340428ed50801155f705b6d38064a70d4927a2d935ba42573382e45c4f80d4c9000c78cd711853c780026752f96c790f9b52c78229b69d957e3ec802c458405f1e0006ecc90ef168,
0x3ed4973214342002360599dcc1045c20324000d0e3a0d81d43c2550640c27a4e012d170c913c010f0d36cd41525ac9316806a8f4e1d7d99d88c4536dc5655d97ddc2ae001bb2f23654c5fa0c8c460019ae230a75f400121,
0xaf2c1036075342b1d641f23c6471a91a10000c99ecef0d95f4001920d81d57e0619995f24eac7342200454f2a48e05e20312f684132cf32500fa53a55000dda10323648164233150888d89309d4d2db4098173b0a8d37e37,
0x2ea6234000840c91bb0310b2bf66757c93ab1cefa553b0d490ab641eb8f09326987804f1f00047b8acd91c37cd8f00036d9f8274490b965cf6c4b25500064890c206eac102c9920015f52a8042431ca100614d2dd80b859,
0x10684830320973be7a07820c000c906c0ea1e0830042424e210376778bc92ac980b22e4d617c4c4bf6159b620c0031f0801162291ebc46da6b029d2c9ea41a4ea118d15f1639d93b0d7c224f407ccbb049060011a237813,
0x87add49109d75eee9df0b7154ed9de85711ee10758001d6208911ce3a696cac8b0b9a2344716320c1483b077680541b64fbc4c1b0ca87813a2289e16c0b90f5013662d70218b8305fe2c0001620ce55cb60297873505496b,
0x526155c029e25055c0025b4db3513712627a010130292d16599d1060cee0047b8509d6a14328125165d3f598278ef1ed8b92a000180061912a482a859700c104988f0660e99990600012676b6b39a5b01484e100f0e6a322,
0x11e588003000b8ed1869772c4000249cd0d81d4930804db0f5010062452395096c053209d7b24b482dc18bb664568c2e09db44de93d12b2b2002778311d65400312299455c14a658d80442a8594ccc101f150000ce93f012,
0x324018911579946480025bc755e92193c324000280533e8588001599de54019150000564b126d910488360672c62021ea0277464cb405c6480c59109d77c2ec553aa2b2001c2b8111e58c0012627b3ca921620d819dc2b81,
0x100c981d25f60e3a8282a100028c554fb77c1404eb0764c0e9508000633d19783b3420004988f708648004ef0620c8b136b9f46482ab752431b1408294b6018ab957000e0049992053350914ca9ef1b03085a6da6480033a,
0x778cb4004682793edd805075c3005a3d98d00013f02151523c28033068c3197b2d65c1704b3a6a265ee340002d80a6414d4245329328114cc12c1f32665c2004b3227082760400000c4893f4ca77a04409294c4499950bba,
0x2e0cca7e0506218f5bc30212c1119c46f000124361923430219d2a14b69b66a12627a010b459665a0c81832f6120cd968004dc09a3432d27986de1d97173661de32d0009f810a8a91ea882803306806983b2d65c9ecb988b,
0xc7200197b2e5fa5fc4b05c6d4ce1e09ac2ef543048004fd5e89101102532b11294af40012da6d042081458500a6c4033d2f5fac0819d7a001350031224fd329de8110249994a2670aa16e3788013aee9df0aa8de0019303a
]
private def c216_10 : List Nat := [
0x4dc2a49361b7b765c5cd987791bc004d400c4893f4ca6f40440963d5298240046f2d165abd13c006019e1a5b4da9b85492604d86c2a85bb2f661de2f2172f6f04833c661731c850358c42a726236d1bc0036d5178e54412e,
0x8e64f3048500a777238aff0d98240005c461770d6262a9c6daee0006db3f0451706ed3e02ae090009f8108205171cc280530b94bd1847300135132a670255e80046f12623db68500a6c40366092d165abd13c006019e1a6d,
0x5248e6cbdaab30eddde178c740026a26764801809010100cc8186090b8a92674b693a3ecf20ff69f8e4002fd60219f048006751bc190308b93d2bd16806b824031224fd888088125291bc0025b4da4989eb3267023d97833,
0x3431727a09311e0edb6d5b0a014ead559c725a2cb575060cd0930804daee89146f0018242e57500c48b1113999d2d8f21f36a6d487f8f957f5d400290272e789c8004da9b89313d04d8ea97d75279661e1bdb7782e6ba800,
0xb98e51ce3a4c4554a8000af4994190110249994a03e0b78242e57599d5e71c97fc744984032213adb6addeeab4b1eacd75000c984988f6daca0d617c8098e80052ca506db1c800621229538506d495497b3baea00237831,
0x2c4a01d3bd2e2ca53b12d65a000249cd24c20136c3d4040189148e77cee8b60291762aa7dbb677a138c90750af344ab8002a055c3c87865b1bcb60297873505480624532aba8313433d133b2412623c2583e100db429e09,
0x13517d1220aa165833150793cc2bc6f060cf59488f6d0dfc2709b910df8935750013167746f000ce8474ca77ccb7112932669f89e006c36f0d3724306a4c13c32d001352bd2658d8018190110241542ca6653d3ba46304,
0x9e63001a3e567026f1d0004b69b53734224c4f402026c364d80f84f524c290b867af8c198a83c4f73cd9608e1198ea8608fa225c95cbc2172bb5a1d553c475cf82be58ad507f1f00005b8b7b9d29af95218b6784f145de3a,
0x11eccb203a1178302a0545318380693f93e0000548b97a3900003c27442f31f800910e809e80216cd09deb4375a13c478bc180c2b0d5403186f0d9bf9378001e1a43c7c00182b260cf83847c88740cc89ebd11725cc5d3a1,
0xc740ec1e4f366623f20b3824c20136bba2447c00008c1364c2656224f49ec0102068583827b7fc82001828679104999933811e2319363a0011bc2c9f024404a653be774a44405a69ab69f1d03c65826d9c63ec7e2d9deb43,
0x88cb3208005aeceaba89b65935c2205c3c6c34f9352938d4c80d750018f851bba100ce26a85c6fc23c9433253e4f68bbd12e55d4001f02d80a71f08c13732a360599dc0cabd5753e000196831b4b236ba9683e00c19e835,
0xce1d58acf3c8a0024429291409b220008d6bec33b15c86003208292d18899d3ba1013542e6424fc4f30dbc34fa2a45db3d7681b320800266a50100114db908004d4af499403032022049332940aa166ba96c07d8f82309b,
0x9012215212627a09ad33b491569c5d8bc2ec0c1d6b282de23df2b7e137918006430525a1dd0809aa1732309bc8f9159630d06b91800033068c1986867c8e0031f3386d58fc1a03516cef447b32c8b2232213d09f86b23000,
0x1198f85b3c57842ecf80005f864c9143d9aa203240008d934490e460007c32312211c23136cd424c01014b386740d01ae454dc099494890aac54f8000994efb20831b4b9182ae220b2c198acd44ce0f1334f30240432286f,
0x60a0ec1e4f3c9200024aa80f01d4361925544884626d9a849814b389e20d15500077cef4553ba100c992f83e2e33cd550005513b5b596c05214029e3e9a826c034ee5540c899c8d550000ab9f00c21a58064809d6a1c8cf7,
0x1fed4f26800c940a4b432d0632372612211896d369266700d6378590a6d0b25000995889dd2911004cc05b420a6e323789b06ace3260009a9928914cac94000280736db92c006460b41642ab6d0a1926bd31206592800031,
0xca2001883019140c42e2074ce4db280008d619c3664d136df66749dc9d93e5b2c72d97bb1c92627a6b13154e36d934001e43e63fda9e4f0000c8182f6c9c0031f16c146eeb1f88016c309deba411f3399449d96c0c0f21f3,
0xc7c2a44db7d99d5e71cac735898af71b624d53b268002d828f1ebba9acde84003c11ec9b29000552a909b05c6fb944006500d9945e1e3e15226dbecceaf38e5639ac4c57b8db126a9d9400016c1478f719b7a5fa23cb8bbd,
0x995889dd1391016603386c9320c01ab2867023c4db266fa0cc2e4f3076ceb2128e8fe4af21000ca133a4c80696c790f9e4f6a6d495f8f99320026b2fd067940004d400c48a653bec9a15728032af499c09010ca21b3293c3,
0x523930998319cf934004d4c8c4882d4ca6fb3584de3e2d828ddd08067011182d7a0799280064bc941e5b6d5b0a756aace4d0525a2cb6422442384626d6758f893004278ce01a0359e6c0a97939b2f661de0c22f0edf21000,
0x2c43ac001f02aedad541623e00002c8553e00c818305af40f19488f130dfcf8000918c12770981444d1942660747c00015013e7c1556420c21e8348720f192814968c9a4884708c4db39c930316711bc1a95000132b11293,
0x9f4e43202a8000e824429216d9009e802656eb5a184f1783030d540a8a6ccc60e07f26cc004ef062ce848b800ce41a4402004c9fc830009193bb2200c1304d9a138509c7c0004d4c8c48a651f013e24e77b8006215475b6b,
0x5244f40102668413f213bd64c5c45932ca22260f8000b3c4a6cea71b3990800305066cb04c136116ca13763e6700180901052369ad39b35552d9b594c9744708a9195c4d48f14e7000e85d16406d6000f21f33f0d4d55000,
0x77ac999617165a002464ee0184d9a116265a0026a8613e00c81833d06b3bf1d328670cb41d88f1304c2d2bbd4f69e85a020004a45a15a609e13ad3b7f7402db1c97e2fb518db1b97ee7c0001f020ccb418da59ce19dd0488,
0x301062069ab3e000148aed045645214bab2445630c6033e7c0004cac44ee9498803e027c49cef7000c4190670d2ce8832922c44c540a7f018418003be3e0cb4190359df9319c050260a053d0023e00019687a0a6aa047898,
0x24c4f402031b213be4689f1198f99c13c0680d53746f26c0983d059524d083385309ec5582993615561551f0a22e744794da18df8b7b9c37a5f4c41b481af9cc08eb00151ce29bd80c6f4001722dcae5d694d3e0d0dc4344,
0x2ae0026a64e2ae27cde8a31553ee413b00a022a693710622617ab2e2dc55c003ba1d42004505064d208b61935433a0de8000620ed7d993000e11df098658cb8b895700055cac89f20c000758292d13b48312211a96d36b3a,
0x11a96d36cd432a498020296740c4decf161227c1832f6049b81d85cc3609a490f091e07c2802154a3c00003c068cbd9c08c37a001de9570525a1dd08064c0cd2fb091d42281816e0a6142413027384f02e16f91ee1e43132,
0xc6a1726749dc9f2d8b63c3c722a59689f126cbcab80077d8f85db2d136cb1971791238db08a6265a00197b2411e24440611c80989cb32d00004808a943e0000ace4813e185df64106390cab8000921d43619220c1e0ab922,
0x6580d59eb0e0d8cb400098116ca31f33868424708d282f94d1fcbf82e43428bcf98304f4d5c88710001deb7e16c19dd0342000c1993067910a49868262520d538b2d001350031229951ac3a86c0cf938ab8783e099018993,
0x6585e639800674245deb2606739d2da6d8e64f49e61b4dc0c01ab2867022a6b3880d918028053bb9180000063e09fa738004b69b5410202589e147c7d03d180003a0c425c1c40002b33544f8610b8efb20831c8ecb41db88,
0x2721b033ccea5f2d8f82aa3e6a3a4cabb0058a40514c990e89ce943932002d3050b4f3e708972a514d0be4e8000c98478916500c23986c6f58469417d2f9005fcbf83823420c473000e6dd02920b990094a394e23089a3e5
]
private def c216_11 : List Nat := [
0x8e60cc1dcd60b926418035651884478980d9339de96f9d169ed339c164e41d15dc2794be5b1f04a2a3a5c12c299246398007878e4549ac4c5538db5dc0018469417d2fd031fb9c03010627400065826045b28c7cce09e4e8,
0x5f8c56665588c0002653ba101661968780f318018da58e627c4988a65eef59c03306b8cc2e3310cf339b3d5bbb95689e55996c790f9e4f6a4afcecb2d0004e5d05a60a02dad3bc3c72cc7088a92fb4d8649c3818cc4003be,
0x1e0002300798e78464cd2fc369b818035664ce047898118cbeed17d2fd030e01c38471800029204c9b818035664ce31088f1180ed97c99000e6c360679a78d59c030118cca6daff0671cc00159118ce01aa6e04ca4836067,
0x72d020002d767478cfb0916a4c988903a6a1020004d75fa2605103a650cb40015913eefb20d750c20f97eaa1000124830750d81e0c9408542ce8ab8001e055c1496865a48846a5b4dace89313d0080c6300610d21e036e48,
0xd90200004920c1d43605b324cb42e2a50a0db27d8ea146cb4002a1078c99978a213edf5968005fec08182a1000996bd0120220c9331570b21555087865a17204080138c88ab8008105b01f3c364c24c47bbe4739005dddc,
0x154229dd4080005658ab0613e9981e3290ea1b19eb0a9ea2605109b9c8dfb0d12927aa7194800548c3a445a627a09ad3bb491584418176a50ca4bf098a70ca4004080f38d418460650c744031d00023c4c3788c000324300,
0x4b997300012623ddf640176e5a6980077ac99b383c8e62627a89f114c924c800650f6cb7473000a9153c800a169ad3e11a505f6040302fcca04c5388185d8e1b96a6c312040009144d006285252ef5933672800f1cccf5,
0x24041968590aac743085c6521e5730801390f5013ba6498444fd2877c2ec553934c4141521570010203657999d8f64e96c3bef0eee0a99a6ef5933679320ec1e4730609989647d5ccef84f88a648b98000aa282ee942a11,
0x5cc00024e260d8140c938737a23184b2f0600e9370269252440f825042a94ac8002b2418460559c8df98a83511e9b99961a04c1b2449060011c43a86c42e16d5083c37a23cc9332c120c10b80099588a6a0062ae0c6d2a67,
0x670c384788c076cbd048004dc09a44aa7076c744988f6648e573299412820283b57262d904800670ca4282e616ebaa069b1302fa5730009fb3e45db290013684c12f664d9d9c0505cc2dd7540d362605f4b1d001451da978,
0x146418001cd9aa188780002a03ac781572442352da6d9a84989e8292d16599d597063661012170c0170830790b65642ae114134bc9e2f22fa989733db11ed9e7c08c65e5bea35303623ac000b916ee59730004120c01ab32,
0x602488194caaf45a31139b2a0000249060a4d009136c9f61b12da6d13e4f0b62a124cce98b9590005409125b2ae1d8314712a0000248520ef898ab8009944183b0620f6c067b8320a35e91815000012429077680db27d8ea,
0x11415554c6004c52d3d3c22ec85c00209100ee8b426702404152209000ca047b2677a5bdd90acc2ee6c096224ce8240004920c1483bb40244db27d86c4b69b66a0932d855c931bd0ba1c5509590005403805d0e25643b471,
0x184ca047c606f02599c3c22ec540000eb2a00c4ac8760c41ee38b01750488184ca9ee1450487063a99e358120aaaa50b88064827c9b37d1d60019408f64cde01d83c26c85e6b2170005a31139b63a00133b248d699809010,
0x3acd64a90003c8779a334543eca4003b554e548a90009609d810a17000970b8bbe4120009581a6fcce1b3c8a086140bb3b71684fddf29e13f25c9e959a566b29b1b62a5024a900036a70e9b159000e6e6a85b0aac05d4030,
0x16cef447b320601041fb0e0b8aa02848804c0813e95200135235a640b2154090114cc1059408f64cef45b20942e54ab785c6d0dfd4f380ab62604b12d27e0584fd5a670f0a453beab35b8bb56d76e1419eb29974915629d7,
0x1172213d3be6fecb0280100785e70e9d600023d933bd6fee001da0913027e799d700075847b320820fd871d6000c99de83b4122d8b7a6661ced408e17b4d69ceb3676fc140eb00011422d963e52ec75800152c44a489cba0,
0x3ac001849cd60e1cca90009aabfd7985a2a0000249500c4184a9031b4a75b111397416985b0c2b4eef44988f77ccc82083f61cce02e08b742f9460049001352358590aa7582e0579f475d990300820fe452666700980888a,
0x168d166715958f4acec5b23b36d13149c6a56cefb153beb7e20e5f7be70dafa153000dfddc89812cce1e117668a0030acb943ed65ad91865a0019609825b3f249e18ab605af74b9ab4a78fb55958eca4004c96fccf445b2c,
0x39a3c1830673ac0026acf75e014ca98004c804808a66082ca047b2677a8245b2172a05483b0670c27c02cd792a73259e9d66581702b92d53d24c0b1520001699693d0040865d28bb5e142d85b12a68a50949c2a6001df329,
0x7219c30af05f61657800020c189948000721857dd790b4ca67d2f00a0bc00005c99cba1949296db56ead55958e760ec8f7938d61083290011e63a81065200155e3804d8565ca7c45477c0849f5e0000c90750e60e41c800,
0x1ee988aa1558a0554003be9e62609632c9611f93b4a927a00813010282884acac750b4ac7a97e4c45f56dbfe2a9071200cc89e9000030a67b3c81f89f670cb045b46000cc81804107e9999c01111422d9603c64c54ceb329,
0x658e884c096178f08a90009a854818af011ec99de83b4125bd330113ae54194b465ec1682db092aa19ca80000600fd9c08a116cb0eb8005ec16984861af275c2e4ce5d09004f88a9e8d9c964b08fd2a49e80244256563d2b,
0x1daab1591d41d91007600077c548a90000bc1817685e000549c83a206a14061b385da22f059b5a514e0bf1520013dd7f8500eabb4aa80039b3547833d0ce18664bbe2a4cc81f9d70667582317b7423c00008f64cef5048b6,
0x6a3b0f861c51c759639d83b2d687acb50384b4768ec000790f9e4f6a4afcec9d60015e163ae827a760ec8f72b2d4a95d4c2086b0b3cb48a1000c50ed0009b53757c27a09963959528762d952b03f28ada262bf16cefb5f7,
0x2a556ead5593ad5e09e959a565f0d62628046d81c8006dae40488c27ca2fcacd2ba985f064d368046d8a90009f4bc4298ed00075d9408f64cef45b1550bce41d155bb5e14c280c3ab56c176d59b621d6673092a427c45338,
0x61423c18bc06fc2d82e3a26ff86505ac758a4088a9ed6a8124002927400985b26e7800c047b321d8001805a80cebf0248000936a0a86221e00e4830760720007625c0660d1df32667023c45b32060104a98390bc3b43acce,
0x114ce0780005011c42904e0a6141462ed0f01d550a5c0660d19c06611822e94847c1219c19030b56cc823800324e11e004725666a56ca63ce11c001cd092188308ecb5019d9e9634dd5f046026670a094a04307e4d80fb32,
0x620ee5a4f442c54c003629d2854a98009ea2631fbc52a00019c0660cc000f21f3944454000300820fd370265289ec0f9060003b8282ed0ea170c90f020c0fd9c481ae63b80030960e0cc1a031670cc046106000cc9c203f,
0x7868089e16c146202cc1210724892da6d9a965acb84908e1783105d2ae0e40005e1d96a07706720ccc847bc016ce40298505da1d66711558e760ecca26b43d43304306a9b81315525b3d4a989f0bc0010ba8e2aa0026d153,
0xeacf6be4cc09202163cb60bc1041fb3608c2321dcf2702e141899412024906b769e6d7819a144232682f000664c284320c062651aca0d0bc00136a6e04c124002808e40102380005e09c140454382c04212339c74c7596b,
0x21848194672dd9834900780ecc988c0469bd9bbe029a0fcb96206f6aa8f21f336d3b9a94a46a7914da91c1f28760597d31114c760009fedc4463387c05c8758006650fc4328662c1b05800010e235bb066000a054106c
]
private def c216_12 : List Nat := [
0x6bcd84f78b0000a00021212709b64c43f274a0e808670c61a184af30661a0004f09d419c23db80c36e6dd05e006010909384dae409d0667942cc5f50c75a2c0180ec1d61b1ca2866ea5ac0b88c1119199c4ee068aab1005e,
0x85a1408780f2171c82820920801aa9066d886405ca1185e8958ec20c9d05813c030470f24a194483084ac1160001cab98b962f2e6504aa83b88e000b4a5e2d35a77caf8c53906000805029fe56c3b80021443d28476000,
0x2ae001452872aa28dcab9828a554003902a77284608a2563b0774f19609848e5540400d0615cc4e9886e59062f0ec8aa8009c584a8a88d258240a29949609863db9804c0d41a0b6184f5cb5d1d3ec78cf53502a600136cd4,
0x1dc4f410026aa89d2e6031b4a5e01ddcb73ccc0835a61202e8bd5a7626d05353252805f4da4107266dcdb8009c58484692c120651c34b04c24f4100260680d53a26fbdf3b00bdbe4d56fee034164b8b8be9b4311035fe981,
0x3ec78e519d7000f5c610c46834e6a59b93ac002582611d83b8db93d0400d01ad549d69d27a98111a24018b30bdf6fadfdc0682c94be98881affc699b7001884db8140384b095a7c0409e4bc03b73c9a8831fd3a6002580ec,
0x3a66dc0a01c2864b095ceb626a14f69f004075acf59db389a81a9fd3fc9648339e2ae002592f73de788f334e3fc000ff03b2e09f8eb16b3ac0019826a0647f8004983af670b84b6b3a5aecf1d63e0000fc1e43d0b50f6800,
0x860d0222672ae00140a89006554000b00104e8e89215021e03c85c504554ab9685f29840a01c259479c4b1328623095a853da7c0101d6b3d676ce26a3fc7f52cbe336eb1571a0d1600010a2119346dc003902af7284608a,
0x2fad687c8f6893138631d60000d7271f0000ce6be2c7418835ac9d6000e41cb39915674c0028150c0121f9570005543c0790b81b18495727800dcab985042ac5e175720e759b143b942307611c2380014528701c07ab9b38,
0xc3606136cd40924554282006acd8958ec51cd84f7ae959e4050b8003ac7c19b1fe04009904da542e05095a8542e0007628eb4d69e2f5de57eb1c7f9f35d2d7cf7a170009d13c92b41200135a7c2567f80057c3acb1eef20c,
0x390003095153a33b0469452e4651c3b147309c81e0b61853c5a1be31122f9a0c0c3914fa9d187238001990860d16e2dcdba160470308672ae1726706c42e01090c3f4d61994292b32803c073385ecc70f80b0000a090b808,
0x2741a9e50eb17c470002805056e02e049b7274d4393a02e08edd11c25ce127886c42e0e819af923800134a6a04c85c0033807e723091d12382349a3144e20c41e51d3c729509a0e57c4700006c998a3e5b01c96e3fc8f2d1,
0x21abe567b56066401aa1c80005543c079480a288e5a1b407200212127003936866720a1c9d05c794e385711c000a014105c092a1c11d7351ece09603f712720e4000006021410494800014511c0084849c00e4da199c8287,
0x21aab00033911b3ac1d04165c85d3f1284b80019c612a2a0fc46972628e1818d72ae35c0e41346780d28e9e394a83909abe4b6002761c827ad05edb2516c5f4df9b48214faa40d8390000ebcb6928790fc14b946d4c831ef,
0x5827200028f286f74e451273c300e400016c2c859bda5e0000da9c33751657480064b8b8c453a5a80000a0175c0ac8001d75598857cceb07e0d046cb6928790fc14b946d51f191820052167aac0000e820cb63c87e1a9b4f,
0x38302a0c0cf3900019c88d41b3cd7435e02a6dd0b8334b6000e8a5b11822845cec4b8ab09e82004c7202083fc42720004943ec78da94a5224464fc2b242e0e8c9ceb2d0c70468235e0722b3ae9accc956a5652fab2aef210,
0x27a0801325b074104ab32e42f69c93da651c96c006215f33ac1a12c4dea3c11a5b0000e8b997842ed068c94064a6d0dfc1fa90558ab0003918ec364ccaf81041fac766d7784617c6e222845a5b0625f57dcf42d0236009b6,
0x1a5ac46088c8cce277034555880e400071ca0c5280d71ea103c9a0000a05400780f36e02e2405056e4e9849b744e8e4086b436812de3b9995f163df2bbc832f817caa77c4d02ad56874074c3855e500748004b93b2d2aac,
0x1a970b583f66c2328237617a241eb85e0012d8f22aa3e728da98f923cb0a5c25c2e40d1a0b9d9ea2f686a1d6aedecdb40b2fa62229a5c000cd93e08c28f4112e00042ea141e00e01e9bd2d800510a2c071d0000a19c7b75,
0x5f63ac004de5ec9858b0142581990ba85c4e0f895cf39c811074800706a1dc55731600002f0b006167c8e0e9006010909384da4e8e88673416e030db90cce42dd3ca1662f8e40790d93382e0eb7262199c9942f0bece825b,
0x67275c3657c11a199ceac741aba08e08a26539537844390001ee4df2f647000287514e61ca9451d2002754cc0ea1b05857c0ceb1eef0e9110219c28b00003a4be0eb10e836793850625fd0644b1f43e1b10e9000ce4ca315,
0x7215503a0825cd2e2177b61b00a8a417c31132b9e20c720002f95f7332be19458e21eef20d2fe5f2020c719270e24c5f1eaaa80003a0825cd0bbdb0260546228e4ca4192e0004c2050a181c42ef6c1f19327a2917cafb,
0x2f8b80af8313265f6249182183ddac156000ce506ae8892080afadf8978dc7c15f0013b17c83a08285c0aa6551d694835a618969cab1560000500e12c42e0f8c9af95f6ce66657c0ceb1d42a0d256ba2728444df3cc9925c,
0x51e07d428154ca64cd0b564202c0001d15f222c20e126784d0e40004c2cd00a14303885ded83e27a2a45f2f93aef903657c11a19a89ac711647106ce55d01109926f2be000e45a14b8986cfda051e08cab4ccaf8b1eef20c,
0x271340aa8662acc84440319a41980015f0c2180aa95500011cd00780cea24af8000cce419c994794becbc156000a05400600b96e1415b9b742c03c9d31d2558440862be7226606caf819db8ac71168399b03f6792740e134,
0x9ea558000313289d0941560013500b8134c21041fb361194845828b25250191cf4732224bdcf52aa0002d0576062c000587bc5622f1d89bc954af2866000178b60299a80209d0660640c32704b5f6190369570bc00058121,
0xbc171af0866c135f0aa8292d165acbd982ac12494940274f30aa8002ac1041fb3616023145d2102e058a0a6e73253459c927960c65920d42a8655f34e69e404ab00066449ceb4a9226830882c02acc182d1df516d8495043,
0x12493916b086cd904ccb118cc04815f2ae680e45de418834beacf8923fc6344e4b80015fac43b8720002c75d0834d00002f05e5cc95f000f8df25aa2ae002754ec0b6558002890b2156774ec6fea18b5dc4729482efdc5,
0x2d165819834b2ebf64c336996aaacc0211180c59809024f3d0e415fbbc830beaac794f2c53a5c00068106acf8923fc6344e5580026a13a02e08d41a5c078aa8218444ce970003364129f010aaa0009a410a5c0621113ca5c,
0x428ba4001c83417790620d2f85fd67c4b1fe7708434f5a8000234f00aaad00038570816f04d7c9986815900007410534a7e042ab4003324b8172662883ac07984c7b256cd82184406899d2e0008e0bf97f85b8e80694425c,
0x7097790620d2f85fdaec4b1f0c00002830b95f074daaa4c514b8b935f8002780555061726657c5106800f02153eb50002690429f81fb364f24b9592b40b6ba4d02d4506172be0e9b55498a2b967262d9590003ec7c9afb52,
0x9e65ec19ab40b6ba6931a0b54e62be60956400156cf4564b502db000424ca798440671059b2e94f86dd8a2fc0aa721c25de41a830be17f6bb12c7c2b2000b1daf20d6280013f03f66c9e57492e3413cc19c4136ebf02a9c8,
0x7996a883326000c553902303d3514405c5420d19b2e994f2d8ee1e721eb41680000820fe4902303c9ed8e0005071e42e01e510c54004f060c1556a00067221c46ab202e05a6a27e2d1658b584107f65e7a27b66d660973cd
]
private def c216_13 : List Nat := [
0x59f2b0eeab200097159031b4ac719303c0772480f2880b816150a5c0018956a05b5a005c0b12a9a89ba7a968b2c0d2cbb36b302319360970824093cf454057ed35a7794f2c53b2600017297a881d2e100f01a150242492a0,
0x4ca5ad93398a443a42d85c542bf42197b66cba4e45de2ff542a69c36500002ce099995f0d03260009a13383e2d61053526962a98d850210aa0682db981d21715084366cba4461c89c1779062b22f25f5f22ac62a0019ca0d,
0x2e08d8a83132821c46b28b390819485c998a20748590ab5f1639a0bbc834109322fea7d2804466c6ddae8f41f0b7168c4baae3f21e1a82b155a2615e1f800141855b3ae6074d9e0b0a84bd9717b2f6054b290009a49e821,
0x8e0ce41d08711b3d17000042e05c09d7402aa602c855af8c9adc4cc9b4b1d9c994b72ba094dde2fb6e87b8f66b04317020c4b80a53097c8026d8e09b17e3062db5b7218001994b60820fe7a3361189700028b4b85b014cd4,
0x4c6cb0004f56124b81fb366580025c4b62344788435364c00145059af8b1e5b5de4b8ce4be83c9eb24e5d01c04c9b25c83f1ec3e59b27c89c88cadc4c62a0004388d9e8970209d64b8001420175061567805b8e8a840e03c,
0xb10ba2c48f71ecb7d06401382626054481946240005c0b0a857000010e2367a25c000b802e4cc62a05c11b266581642ad7c4b8a159c83c9ea4b99b03f3accc8eb0009e0a1c2db2c0780cc21b3966c21c46a5a9e8e102092b,
0x1d21642ab029eb6e26657cb72b1edd5de2faba137d1d02e08cb5a857c84b8b7b367260fca2c7e614e64a18be6828f6060c93ac0000e0264c25f0c4a8503e99cb583f7c8cd8b788c114e4e7a146a1a24200bef362ba000015,
0x405fe5ce371e83e1acc4b2f8bf00028450605d800005155d27805b5d00e980020265335c20330891059b2e94f86dd8a2fc39177906a0c2fe5f1aec4b1f0bf00047b612cc8223365544ad740003ac5b01483e4b8ce41e2e0,
0x21c984be1a8c6ed896f8f51f80007a0f88966a00001c56a08c99250088cd8dbb5d1e83e225d575b8560d410e899558af10e00124c2233636ed747c5573506995aab50015d074b290b8c54002fc0aac026657c58e682ef20d,
0x21897020aad4fc058860006740fc20b1c66d3d02488b26805d90c744d40cc2e4f14b4430001552ac1b03a8fc0924e886587b387581899410e2357e16c0530818a8590aac002e4ccaf8b1cd05f2bbc83410015be05fd42df1,
0x4381d03c9e93c5815b80b96e474a874b56e8518a803ccd9c3c92b1a0fc24934b1c99d93577b1f658eb9e3a2b65c9eca528a5cacc232732d05780c2686dedf940b1ac6062695500085d8e27203ca202e06a602b4087000,
0x6c2d787b232000a2d0b83a4b93d15d83c066ce99083f116cd8eb00050d3bdc00419e84a545b1c2aa00144a8a218758871550749708600002f35024b1c3ac4a9981bd074c0a4905c03ca1ceb0009e2e101a06c0d4cd94c9d6,
0x116ae26657c58ed86ef20e1ec5f0bec4c7df1386710e0018ed33d1d61c5a2cb1d73ec78ec6d9727b295a958eb308388cd8f794af8b78ff726514b9399682f6c6137b36d02cbec548ac5688c8006740fd9b621571332be2c7,
0x9e856820da7c776992cd1e76e5ced50c47b646400129268cc24983c3ac0027a041c76c4d2cb247945a0ad0004fc0fc20b364f29711912f23200141db80b96e542dba3ac4380f03a9249727a0492684e91903c2320fd9b621,
0x7f1bd32a67046a2945a840aa0542e33c50a07c87000218154aa90e23205c0b26d9a81249e968b2cc72cba7eb318c42e63b5112254cb36712234ad0a87b6f88b910c000f29f017828ae64ad000516a1024815274466d29d6,
0x66c9727a08b2691d0ad05cc423a66657c58f778be17d7df004d890c000a25430552b40014528b508154aa9190833d15d9343ac0f135119000c919e02626875e7a1a193a0f9082136ac4640010e648c8420a5c21c00045b36,
0x4c205494a6507e1059b3231164640033221c5ac1f8417294859b08b232234940929e69e4bd92f7329b8a0017516464002f0642e64b40c07964640027e6744a0870009e4cd02d05b2185b014cd421c4640b8234ce0fc20b1c,
0xd8e117e000514a102e30e0d9332be38558f778be17f7e1010d92df0009f99d08d56b3ac1d2d051605956ab500085c0aad00001b1c2ab5264085c226d0ab8ed802b5000a294263b56a0014495a0aae008c8299a805c09a8b,
0x6c85f0bf90420b60a02557b0631c649a634711663c621e63cc0026b038cf18fc2011aad40033256a0fc20b36116b7d9612f570bf02cc740b8c38364ccaf8e158a232464002782fc0b71d17e0004f89e410b2c00017310a5a,
0x514a2d420550b868d308f30820fd6fb361163cc002651e6b401d0f30000500e26a4de1119b08b840c84469a3000996c0ad002a08142ab51e70819088d1e600045b3c66c4d00fd8d9d6a7ec74ccaf963e4eac73be84eef4a3,
0xbbc83af817f94b7c4f123a6c4688d45542b068800321646234ea8000b81a82c2e06021119b08b6422359442034c001328214d3670d1855506a7cebc9d3be77963dde41c5fdb20f7aae69a624c73aa68c003151d21a8d1800,
0x2320008ca322d80a66a13a1e605c119a32d669874855506a14d104107c9853501a1e6000ea88bb6ccdadbd8d07e112c7261b1e068d108d9d73cebe4cc264680d10007c868a8a945284e65ed8be3440003657c99937163df2,
0x69e404860009dd3b42c8fc0003f0440862180c4798560b415e753810eb7114495a0b2464b5b94a4377ee2de0b8d784330b007e5dd9943f72c5b09e8b27b63cc0030421c5b01483e9a8994ea93a25022d9b4e6152e51f213f,
0xcd826be1170ae2c14403f034cc87618eaa88050299956c2c00018131d4c8c700047a596a79b63627060c1a2000a2e7a941086e653c0b2034f6c8621443d289650fd1fcd3d1f23d2cc59628917000d85af11741a8550cac0,
0x9e28350a83357ecb8efa1969c638000b0110219edb3231c1041fb364f64bc580006753b4468590aae01820922dc0cc1d3949e6b982b98e0005599c8871f85adcbd210b2155bfd2050ce52e20922502f6efdc57c5782e35e1,
0xc26cbadc92eb74f88a294673343459970165248bbbcd14e8f5a09662ca6c9ff54a84afd0e08d81ab0a86a80066c9e0974f5066cb95a2e99628350aa1957ed38efa01000e627818e068b81caa8828a68c003365d29e0974b1,
0xb70172be0bdb72431c9dba42845cd14a29408f8860007313c4bda13000c723f201000219edb32347688b93e2b484bed1a883460019b12f5109e02e06f042a10d18002ac1d43628b04268c2c8554020d27aaa15c024adc288,
0xb753d4d1178086f2d9b0871d9485b09df1aab2d67215218000f4a4c956354000b03465599c8750d821d458d50425ade690c07e0d1703095101640d4f54024b8bbbe21600019b2780344b900a130b21567a8332f736b04d26,
0x428855b0ace3be6880023d6826ca9920800029d041a2726504d10005cc5cde6b9972c2f0f4800730e11d71278fc5ce92bcc18268c003e479429c8b8008de5ac20b97664157048868f2e52dc1569b450493db9af84a9cca01,
0xd868820a0166406ae3a880b8b8318e092be0d08bb365d221ed3b30b4c49dd71c8b9177906a0cb925f6249a20009c99712a9ea57c1a3365d22325c117b4e236d31a30ab8248adb80b96e5445ba0351f8f49a279a821264a2,
0x21800144a8a01c03543a690d4b801e3213aa21c1f03a658ba021b241e60007993c0109b66a0494dc4f414968b2c096cbd981600c6d2c92076b502d05b516084861a2110219983db664104f4a720b81a8956097082c000156,
0x6485013f27f72603c230867925dd81c7f3ae682589e43df28c230002ad36abc8923409426704408c1180043f9309ad4283e0380399926f256cd8218446486880015a01b0fd4590c3aac8c189292aadfc441550000e820b04
]
private def c216_14 : List Nat := [
0x79a5bdebb9317a11800324118238443ca2ac7febc9296fccb8ebd8758f778be17d312624001770820fd91b364f84a44600f6609bc1e177000c904608e110f28ab1ffc7a4a5bf177000c84ea88711af30d11e907410534ad0,
0x72e9b8b582591a2c0000b000601090938ab89b6ae93a08c1582d4ea0eaa24ad05987e430eab2306223637b067945acb7b9408c000798590aac00aa85c3a011818a5b01b0fc099773125ac2083f6469719b129794231981d6,
0x13b98908810c1c9c0c7227a01292119278021edcd40520cd993022dc15dc9b9115a2b400289278021cbcd42d60a6769550002c02c8550c31bd436092d6e52ef8666fee00440b0001712f05c5bc371833066000a249e008,
0x3be7e96903d0008f4b29b2a9f4c4e09770013d0bd3997982d48c8008cd3185680008c2b4300789d51c83a93d1601642ae09604c0019cd408c002785222d82c0000b00625542c8550c2a1b048ad2d6e52ef8666fee00440ad,
0x4f00439872b350558bc177659e6d97b303b00008810ccd06a800a40dfc1eb34664230b63367c45d81e80024e24130968b2c0d6cbb36b30230763cd07a4643087263d6ad80335508084a092a556098a69771ab289afa3b,
0x664cd8463302ee4663c85c1d8a1d4501e2ee0026a26101004d454790467580005a0eb3a8d1800600a282e02350e99c071a2000c798006c9a8bfc19989000cc0481279e812c8c85c1d83a63d8a80d8974bb80063d82036119,
0x1213d12e84b0d8c2421b36412ba4af9c82af7790617d55855c00177312170eb02906a0cd9b4f1118968761770013500413a514689438e901c5b130cf066416c95b36086c243651fa2a5d8eb000930c18020780b675814835,
0x88c8002010973d24912c410000ff8436133c43606aa3e968bb5154020019b1fe25608543a790b81a81e2ff3fe00133b24242758004984e44f4020212d62c03c05b2ae2319b3e00865da8f86c612b80b60e92ae0019a330,
0x29c543cd7303051d800798974bc06c5d2f2a3d9273917790617d558820004d40104e94501704655d190f34ce820463360868ecb60e90d4b80ab8009e0cc90085b476002793340f016d04208000010908f31e600130a6b,
0x66565d9b55c0f016ee3d981188ed0413c0103b1cc26d0b81a9424716131c010ae90664ad9827812049cbccf4798721e517abbc831069062faeba24dc8b924180028a3fc08504a086600cd84cf10d4969040001208227a208,
0x340790ef2be59e834bb8009a88cabc81358f1e5060236b4a2cef8f6040b3cab8005af4be5b0353c87799b2be4192849581350a2b40037f50d0fc5693d0085adca5df0ccc182d03d07a000aa9a32ee55c14968b2c0d6aecf0,
0x79a305cc97a2f1499e58922ae0000b8238f29400028451655cb459606b65d9b209b30231980909e85dc53bcd182e64bd178a4cf2c49157000975e64ce2ee5dc004d44644e89625d99c55cab80004208145a08000824bc3ca,
0x15a0027533d0d896c0049860c4f40207841055cb60290973511925c274c01280130b8a2d429772593ae6757947ab1ce1ddec1455c003347b6230a13e02ee001991574a1350b459606b65d9b209b30231981191213d0bb8a7,
0x57eb1cef26b001351190ad046a213412b076cd930cceaf2b1d0635a6b23d856800a3f454bb261000a2c56835066cd93b12b028a147c8009a88c80992c50a97495cceaf22b59b2c70877790635b2fcd68800f61f2d1e2717d,
0x3af5749613a4bac8ebc83b58f2e5060f66b20ec0016c05212e6a2324b84e809a851f25dc95b364c333abca3d58e70eef60a2ee00054be417e2f9cc8f9000cc9358359a84e87c8ad15a0019b1fe4108241da5cc4317a675de,
0x6259811922a00056989066170abcce47a454d91c3a62fd0e08c8bbd15456800a3f8864017a256e65cb26c28a55c003302322412ecce47a454d91c3a62fd0e08c8bbd154568002ae6242e1776642b402121ab874136cb0,
0x2d16581ab32b2ecdacc08c15a29de68c17324542e11906655c361772f04ac0f47e07600142a880305e00028b4d806095a852ee00310c802f44ae9326c25c55c003301213d0bd526124f90599787269e0a392e8f2a2c0c119,
0x5e73797fb841e6178188320891d180b365d20684608a3906998fab2264178003344ce23021b360bc0002e0621d2118001552b41883b2f407a0002f55eb6a118190301aa4182c85507a68d2d8780764f00426d9a84f504029,
0x118cd9f017620c0003416c0523a57986a15a000aa8620ed3aa388082740f42d2813a24841e800508c680b85507a1a01483d000cc8b60299a88c80401307a1783b8799d417800046506a101185e0ec1557a05e0003a43886a,
0x2320c57411900099cb584366c7f8ffae9256820e42aabbc830beaac8bc85d3415fa8b510e01190013aa389560f016c9d0230649768f89020c46414835066cd984cf10d4968830004643cd3392c4029a0259190012619813d,
0x32821d9459c6520f8002672d610d9b2e91184ace45de4180f825a68258c8cdb957b380f0b8d9db3cf60603e441ad1dae9df1f0d701f000930cc25320842079d67b5f1ec55c004740389a01f498410ac8be979558f901f000,
0x66c54c2186c61212c000adabc418362ff8e0bf83c05b07c0a4b4596aba0d019d97ab8cd974c98b3023095a08476aa81891566024093bcc3917790617d558f28571797240f8004d41e64e811817600464b60e97300f818832,
0x7c1802e05f08ca1cb60a314c2a00f00e9e012c2d82e0d8c263db072560c59b03408699c1f000504e4056cd446412c958312a6ba03604b0002b4363098f60d095b3615a00088d0173c54c451749e20d0568009a88c93392b,
0x680cd9b2e91183b02ec702569e018da52f2cc08a91724e722d3dde418836d317d892ebae4dc807c0023885c0be3b0d3868000900342827200d42e05f618a403630951c5e4a1b9c09600031076634154342f405210c0028a,
0x3a64e5cf28202e5210bc860789667888d4b4e1c258005091c5808080b61c543a8001c10c000620f61d98083e000178435c707a0f83b8799d40f40004307c4f0018087309b66a13d0525a2cb0b00f082025d97b301a036309,
0x720a1c528ae0e2f2d8108d88211c004ea0f010c2e05f34e1788304b01090034043000a28232874b45b0518a801d3c42585b2acc40458ad062c901a04b000e1f0908d20c0019b30e25ea641d0174d42b40004107f8842f000,
0x25ee1025d7402d35024d96b2f6602f0313285ecc73cd2d6178003262d6105e68c07c668128a4f978178001c8be5779065f02f97c6a9a05874674e60ef42eab82580007e0d02226708800023a800f00109093801c03534b8e,
0x62650bfaad41a6a0eab5d36e2b4002670829a10b81c0787559c8f036e3b906d546ba6f8d40ad0000d0224d4046294000b08e44f43400050e3a40f00e2d828c530a89e0e4b19b350f016ca2c7472c3085b04466cba44625a,
0x874298001df3b8775aa8ad0004b84932c7945e453000730e485304b00135011817600722ef17c15a5b1cc0410626999cb28b38ca4208004ce105342170785c4ea84b114e102080015a4bd9627c06209933a680822b4000ad,
0x50016d8147414acd97488c052020760254db351040335fa2b55fad159e3dc148000bd706e15c30820a4b459606765d7ed98b768ec56abfbe577af817cbe2299980312f6cb1e692f2d6cb814800b7829adeb8441954d02a03,
0x861b0148600b817c1f93c010e61ca849516a20a2829000a28232872d8078074cc07f3c5c20a566cc309583c5400840b26907e0012d33670e0fc993264fc0c41f8005081a03c04b05200c0200d08e179348f35c00cc14800,
0x7a003132871d22180f00e1462a01c8364ce0d18486c2ac4754059bb340ec003362569d63da080d89f9870370720001c87d0fd654905d7bb009c14593bb21150e32ab2976c41122bba0ec1e83007c554148770f33a814800
]
private def c216_15 : List Nat := [
0x7be279923ce12e10c002804ce16c1137d4fc4d41b83c66024044b230820027dcf7150f825788e62e0fc0003e10c2627dcfcc482a0613a807c002761560e2bd81f00066c4ac4a8966589f018837078cb893a724e208c1327b,
0xb8811e504b2f20ec003329e01e01d85c0d412d84c7b07b6881b17506968ed203f10c10c40845242c904732106e0f191b2e1200ec002670460893f0370789980e0144e2114000412424e1e3b8e1503042dbe26fb4245f8c4,
0x42043da58a5000cd9c38344ce4cd5281f4e35d00a26614a002764eb1301a00029b03407096aa59d814a49049266e1c4d08c6fa178003309e82402480009c1aa76096130e24238005140ec3f08010b3edb662657a7385189d,
0x27473933081994294000a510223997090646225a89792eaf78528006fb425e989e2892bdd30a50002942f03d0681140200e01a9cd528220bc002cd59bbdb3285292b12a25a409ce65d3850103424e4f6bb1e33ec7ca5cad3,
0x12c2899bb230682940009024ec8d388340349f0528009e2c244e84e6333b28c8a24b2178003329e01e02985008ec263db070780c41b8680a41242f05c14a9c54d80d07a1141a045000070968a5134231be8a5000cd81a0a5,
0x12ee24528009d6c384b8355f216c2f5940a1655c59ce2649855292e0bc0012d0e94c22a02f0006604d533a7201a1140003bb29654229261002153ac8e39c1e0298500bc294274ec6202881bceb0760026eb0706e0f052b2e,
0x274294958ec0b941c4608d660ce81e0a5000c39440530a147dc5b0754a5dab83b20843b00033606abe42dd1f4c25d82e3e0a0e31046b8b95e141cc8a50013c584c8f0d81a8528ae06f3ac2f0980bc0013f33a2642b800099,
0x11c758778001df65029850b2ac2c781ce12a25dc48ef00147cbb17a76a3c00028a50e088070394ce0d4778009d62404b8a50d4c381aaf90b63b28f97676a308620e97a614046b8b14a000541ce1d3656ca0ec0011ec96489,
0x904e1c4f08e77d329bee347a85d49eaef1204b1dfa66ae8444fb1e3972b4d1f9150015e253a3f2220019c4812564180028a50e078070394ce0d47980014a0dd3f0ef0b81a9838505140880b27206699c90cd064216dbe081,
0x12a4ad9627c0780110428015ab3e4eabf1ec3ddae57b4186f67b8f60003ceca0530a014acab0706e0f02490606a3b04089512ee1d7789e7a949854175a2c3b0000ec22a4ac4609a54b7b66537d4ce4ce2f528a566d476000,
0x1ed6881a975b476901f843102465f04af22a21c1b9d64fc0882180014e2a09d0b5182f889e8a41f2addc70873acc91ec02224249d3f5ad078464003e095e4f45208771c759920220464853f2b74cc0f2d681422a0019c4cb,
0x1de003093a97505d4543c11d80007786c8f63b02e043b2814c28052b2ac1c1b83c0923d88a9532322044bd095de10c001ce2324640008e13cdf4a98008bd75a958a9232000e19c037701c8a800118269be8f6000a2825b35,
0xd91ec968ef0b8ea54d975782f081f8a816c141f03bf60e4f4938370789c9918232426955b83f0003cc2805260ee1c1b83c6473d09088e13c99ddf1332eaa95e0bc203d8d05b29b27aefc939a53ec7c8f1cb95a693d0834b,
0x6d82ec5709d7bc5e425800c4d38c2803570ec90470ec00010c7605c0d541dd44dd9047f44c0a305c271e50506745e425843000e26718a24c23b0004f157a277133860a010c003329e01e02f04310c2604b1955decd81a8ec,
0x9d69741b8961368c1900ef000cea8cb8b4b2288760009e323c2f09a25cc82408350bc0002186c61320851bbab376687604b0a0149838371de270474f4086001e517974cea45c0b9186e89e60a28bd4aa939b01de0014504b,
0x7c83e45a3cf7af66cbb59a2aca001f8004bd22ec983b0640fc9307e1002153ac8e32a7390107808769079e260bc3bc2806c60f3741b92b9020d5923231182684e3bab5228c1d8000d568e6eda22569f079800c4c1407609c,
0x6121b07980007e10c40897bdae24390780f8c45dc042522a915581f4ce0d7114ec10c17800570084108004ed0f0e24468901317b5e1d95bb021ec9d947302ac5e3d816a475ea1562ec10c003860e4141c4b9812e2404c0bb,
0xc800278b090c855d14035756998b78188ec55c0048c608094b7a6777a5a044bba2ae0008c85c0d4a018485b068a69338252aa00276b9710318c8c800a2c1787985009ce1d84b072ea0f29189e124cc02f0007302ecbab97,
0x3c2464001550a61403205c0d4a698482506899c320009dac4440897b200def6ceb7701902129155609533835c453b043064000e2c433c12ae0d0ba83cb531b133a6604a06155a9db5b6443222c441649d85c8b9312a24991,
0xe2bd82f000536089320370789980c2962aa14aca049b2a4d5e0d232ea554000f3500f8ad693d56e554004ed2322042985009c14af6b11613235dc0370680f0129798d899982aaba4606010022b5b856f729b45879d612c3,
0x79aa2d041310318552e8b57b01924e9df420845b0adb1fe464001f63c64496a8640001783f0859f73b71f48239c13c4e86c0da72c760500bc001994f066d71c1b05eadf5bab68642321e02e06a6120d12ba67b26094aa85b,
0xb309751d919000e564030e1762f0a2837508a2d9d59a03021ecdbcdb3022acbcf13a60ccbd2722ae6d69c17e307034af800a9b52cb21570001925995500099e358255356682e621b36e5640037bda2ac5e13028a4ad32b3a,
0x8d6a0a32b98b3417310968b2c0900c59b72a0dc8eded178ce85a8877b024a788334e257c191190013b08c8502c8a681248906ec318386a2320002e6216180dcb20008cb3edcc0322325a2cb15f57a17019a8d1eccbecb890,
0x1762ac5e05b28a3d93d28879a0800c5984f165c1883cb2ccbcd29f63e4d7e4e2110620008cda206d68cafd9ab377b5e1d95bb164eca39872a2ac5e1759e2268453cd2320014685b2aca681a8254ce57c001190b614ccaa8d,
0x3b8b730a9c81f05d00016c0785e5978adb792755fdbd2d165aef5972fb6611d91778e8349bd552d80019d16b0662b55fa0d9620880b2722d800133a650445ac000310a6140290f66180dc2403c09257c00465730e5540284,
0x3906b8e77f639c001c33806d5fd17700057e659740a6140290f660e0dc2403c09257c004659f6e61403355097642ddbbbb63daee96c0705ecba168b2c0cecb8adb30afde6dde1525fe99d503645d00026593a08904016,
0x6201a8190ef1d8000e5b080d857c003329e02544b4ed0f04643630931257ed1036b463cc298500a43d9838370781248c80072a3cc79800b34172cdded787656ec593b28e61ca8ab1785dea58e783d53465887850f905a189,
0x7bc3b0003384f44b82f0006d24184d08a068c9024000bae0ec9e00301017ad21190fc2004282f9f673a7695f32a1403c0ec0d814984cdd60e0dc2403c1de2304d3bab525a04e3230760027a32f1203bc000ec1393ac1bb07,
0x3f64640017ebbd034679838d785525ac289f158838ec0000ec0080224156417d5aab73edb613c1462a245a7591c3a805081b3766b1229b534e485706c070c266e9790783b04009d7940ec000480bd6881a175b46116d2092,
0x4a4c09e0039f6e60905d7508a2eecd9a0b8592edd9b72a17eee8ab178f34ab88a2c070cac9b59e2fe86f0e37f8638b88337b11ac4805b2ac9747618e000cbc48525188f50764ec23292e2544f43c8612935531c00259cb5,
0xfd5e85c0d40d1c9284500cd41f1750b6644545077c0ea25788d3fa0f8004fb7c42187cb7c2a623675a5d06e2d460a647b00880b59e4e7676ce1910000fc9e27550e0641f800a2c10c1f83f000ce13d0960320753ba75,
0x4f45900ca9a4ee9d41283f000128c75a207c481e1a026d84f0452756d20282e29ac480f8005d707e0fad25a33224f13aa870320f80039872a2ac5e1759e2268453cd322000019214ea8080d9d0912af41b834674c904383f
]
private def c216_16 : List Nat := [
0xfaad8530a00fcc704312d3b052920ab20bead03e00175cca82f39cf0d015931e04f0450a59e229400595bb1652c9995000af42e06a60e0dc1e4eb12026197b8b2a66380038970e2627626115073a8b12008775c21800,
0xb6c9090e153ce3c1320370783bdab9f51e60009902202cdf53988db385c6ced9e7b0f5c608c47c23c00005032ac1de1a0206e4f090a664ea06c528001e64f13aa8703210c003384f42580c81d4eaa609e3c3312482eb83f,
0x9010c001a024156417bc34055689e0a324356d3a98e036ce933037340002eb8a5086171c928466a5d47993c1462a13ab8e7c006c2dcaf31c218438f06484853326406e6800036c1d46404698e000f0df10861483e5c7087,
0x11492e7883307e10cb01c32b26d4dd3fa1c713e252522152a01f000a9753473843000a3dce957b90904e19b5b92fea250e307e0001f06c56ec241fda2068682d25a308756c52dd724156417d5a07c000c88432784813ab6c,
0x133aa4586c07c0001d8092484ec03ced2be1e01f07e1008081d80066571c1f03806cce99c27a12c0640ea7527800de192010f75ccadd8730a2d42032048062cd05c3129f6cdb0c72b3b0ab1310be2ac5e1198d674dba11d,
0x4cc06cca800240656eb991000eee651684cc55c0004a730e5c240a52400e01b0325143a59b32c0b81a80e92e6131ec1eb7a14a000518a878e428003980904806a8e90b8df1b785b14a001ddcf7156171ca84800123984126,
0x17b4528530a064417bbbc590f6651682751acca9a3648284ab37c716590ac89ea5782ddf1ac1582aa9b3cf308246134321ba36c65bf334c0001c03262068c003244ce285be38b0b84cd522a90346800048b6220241ba75,
0x72a6980048b0124ec03a7572e06c281912aec441b9570006989307ec5e9d5dd4ca2d13402d9950f0680283989ee2ac2e39532a000d1b24142df1c585c1389749d1a003206d539a0000e602404800122c9d8079f465428195,
0x32a0006a9ba2d00d1e3cfe66c8ec2d8f6374001920876440dcbcb23796250520aa79e6e80002f7745a0d305060e0dc1c03c646c904a0a077acb8553be7602684f0b18bcf52940ac30b4a8693f2818338db8007313dc5585c,
0x270e381d8003749f9909323740001b83c6461144a1ba0000bddd4ca34d8b0521680a61431932306ec1d3f3210d41b0d1b894ce25499b3436e000ca9570d8c263d9b70fc480c8ded730a287485c3740e01b32c66c4b895b7a,
0x39821ceb9686480e174041000f1d1d9d7000ce9f21793980027dbbac4873828168a0e1b26ec8260e2587b0386481040003b24a1fc4103e214654429249161e0db920322a287485c0d4c2575b3606c0d06a9ba6f4df42085b,
0x3c26541c0365d0aa835039072000b459671d65cf08002d699c1b82303c9994386a57b1ec1e179028295f20a31518d1c713d0b69c1becaf11465400087092cc0388926fa2940010a32a1043f1203237b452b985143a4362bd,
0x7c425c520bf646e39ef8370b69f9be9320820002087f10166090ded6640e42819178673b1a50727a1b029275612c1c1e037070656492720280e4000120209f152da2b476908ad2b3586ae03bfa308654003929ee4804328a,
0x2146dddd62c6643c44a8970d41b1c48a5000e4a7b9205141043fd98242cc8f089512e2199b0362d699c1b8109d6a1c363092ea0f0bc8a57bcf7c540410004287486a612bad9b0360685d46a841374df42d8715ec10400332,
0xac20e4428410a6140c8cca14a1fd9909512ecd8cab098f6c1c1e03406f3ac78e3427a6dcbabc216cefc939a53ec7ca544b942043da5839000e99d48ba170f08db8007823c4788000d41b1c4995000c24babb07522e078800,
0x60c21d9d3e42de0ec0003907621492081bda1049283e9161e41c8009e0cc83c8730b425645b1127800ddc46c5225a0212ed70e1c0208000764943f88207c4283c9570760027695f0f20ec0003b00a0189155f9160fab0078,
0x2759d037070c8e778a2134f51e08ac1e20027bba77461383b0aa74acf63e3a928923052800bdacca753c30ec19cc8886094e501d8323283f27708771ee00520aa1254201f54ba9d53c730410006d8e09c57f60f8004f2,
0xb2dfd9d089120df72486114a0019b27c25655c0004124c1f84062f994f0ddd1ce87a4ecb44d10aa164528610c43c71f3beb482ac553aa77b68ed1157c92c853292853aa7c0f8254f8294000911442419d194666c181e157,
0x1183f2be9fe0006e8273926ca2a85d8b4794f8047096afa3f0fd800614cf41c036674cd8470966ea3f0dd00066ada00127552a49caf80014a4f0518a8214202f6b329d4f4c3b06727a9d4ab8366153bc275a8094e3c43087,
0x7003f2773c5518a4cbd9272565314aa012889fc1020549c90a5eb5b3f07ec004b73b47e294ac6588d8c85a0500080d274bd9747e10200096d2dcfc2030007fe96d2c1d0706a5201000324d5d4a3fe001c91e1177919f0096,
0xf4a549593d012085d1d2452740c5b5c578b718ff2044027e11fa5188f120b395f0012da5d24e40200176dae4168fe94ac33fc001e18a9276e8d1e9fbb30484ff55b09d5698533d74b5641c036164ce99b08d11c25845524,
0x1000bce743d74e1d833a9574777cdd04e8f8e949f0a5000da21b86660ac10191ba000cca750760ce57c9019166a57c0002f39c7ec9e0a32bf56c2755a614cf4dd5590700d890b3a66c8244688e12c229c00fc9dd7109428c,
0x9dedd4191564380019d0f97c80de7589079e2d059b9942e001c91fb0cee50550b578e82c0036f6f8164fd80039d3ea7bc630c21884010a774d94b40551e2da1b68911442419d194666c141e15f000296cd922b3457c9307e,
0x154e382cb7f6fa2252b800464184312400aa164ab3946fe0c8482284ba2a12900071ea04b40078d6900005076f87849d0598d68c80010a4161843121c0cee51140323283f043b7543800277b0510ece9f216f4500010b887,
0x640040129a0140313ba520013e8903350aaa01c7938438000af87e240ccaf688643966090a520ec19dca2570c28a1c78591f8dfc190901133bf2488767457c000a31482a914036064cda7708a07d53ea754b1cc8a000392,
0x52ca7806257000948903350aaa00e89214a40012925710022df02520007461b855722cd5b40aa168004013ca5342344900a018db53b87234695c00252b30484f0e460aa1647e33506400533a9a018948001d186e1547e335,
0x6af305c8c2788bc85d9ac35c87215c3218b4c4d80cd764c2c5a0c02fa4de14d551b29252544f1b2000e21b17ea8700004a2bf66c9159a7248705493b14e2ed290760cee459addf154481c73680b295c333056080c8af800,
0x1465a05604c782230260004b291275bcc172309d32f23586b8d4c2b85a8705e88c7829780033212c261f01b77982dc5e8c25e46b0d71a985a9640016291a4d929000534a754d81726e001c60fc6fe238468922c4c912e968,
0x38f4b52c800a91540720c81cafb072800736a34b4007c8c948002023a30f49d8d926e94826259176978932447982e4613c1b482584612f792301d95a3b449e93e0081b2001993e012c978002594bc9101bbcc6205e92c800,
0x58a3788e277465d616f38e001c64ee6fe238469fd12458977da44d2f0c5493b26e99c0f82529ab5c729ac38e9669614b2f4934e349e8a0844ef1db58a7180013c186309e2a591ca4f45fa752af688bb5a37649a4001ac,
0x1b2155cda52270364000d910166090b324a565ecb1c611626177b106080dc1e1370124ec03bc35344f096a751b20009ba6725a0953aa7604c08d33137000f0c61259a909a6168c51bd4ad348001c8321f4beb30837a10a69,
0x1805bdd626a001328e36224d4200512022146dc5dbc138c001995ed7a6261e193d36e4f05fa757724b577c8c62401c0d8374cc9a8001c6100f1e6896838c001995ed7a6260521b773e2fce300071854c9b80075068e83922
]
private def c216_17 : List Nat := [
0x6a30c2abbe758c15bf97112097577e492564dc03deec2a7cd62cb943c94dad9c60012364293326e0006c8760ce138b11371367184733a06e0e182a6b1002890132366e4ec1ac6f1b20019909836e9a8548bb4bc9ac0051a,
0x14a001013c31004f051e346644f53a95706c7184d89825a5402ae2260a9ac0381b4cc0dd9d31213cbbddf3b917e5400046f91aaad77933772ead9d16f4d60017d2ed73e0d41a01b17c54249a9426a5400038c9dcf517889e,
0x5ece683c4e10693d444bc016ce8861c96752f085f88da38540005076fa19c44b781b20005295fab66442805305e73aad5591b366830862b3658a6515027718c403c72145a2688f10aaefb1f0aa136ef5c64ee1220cb24937,
0x27b5653aa6b00e06f0adee56e998f9837972ce9b19df42aaf9358004ceb5cfb2b73e52e4118133bca6c0e26b11d3d2d5037748d251fa155a69ac0033a95e0de48a6b000e467e0b638c001854ea0d857c0039b71c139851f0,
0x7f501cc226b00098676261000364a812205c156cbda8b2c9ac46890674f001ba6c168f78baa6d66b3849ea752589993449104654000001004add332755ae06d36800724ea5d34e127a9d49f14452c9b0001b738d56e70d5a,
0xf05404c1954c219d37d9a0b966db526e2a0000db9c69c24f53a92d4dc4894b29b24e505e026f0009ae95d28386700c24074dc0028f313184ea1308002a16682e59b7a830c613a20aa984bbd2b4d73f1b38902a0000d61ab,
0x2aea240030a4b60e01b33a66c8244588a9ea9c2cd59bc684f53a9574e00007b0d970248846ccf2504f54aa700013a83c261120261e051f05d3b05b6341b24f42e27576a55cbb02e0001883b4eaa0e1e0172611309bc0015f,
0x13d4b8b2e24ea5a3c81c298ab4fb2533b277e94ac9694b0c85aae0012e65423f55a0017b1f00693d5550003c2e38e333511a9b59d0375420009e8029c2cd54f0004ea55d4c80066c0d8a81500018d06ccf727a22d37275,
0xa56a6544b963586adfd1848630b86a02e0005d8bacf5512001448f6244a793aa992560d950d5b9c356aacaaab2f6595709011a4b1e032f6749b0b88374cc9a2488234d8002d54f4748ea41b8b6a4aabb059c0a95524cb2ae,
0x74a0e0590b76749b12f08013a289de3c51549b0001532a048846bc246c49a3e29527c9b0004cf46c8d8003d36fa274a8000404f0c405982424f051b324de0b833da84e01e0a808b1149b2cd05cb378d1ea3be2ee4f4610bf,
0x1d02486ebfe56a0019d19406f3d15a00036ef805daa1000975c588d4e00013659a0c4172cdbd3100f1cb426f144c8c1bb3a13aef8550bb754ed033a6c000f50563b40ce1b1d5316154275df26f000e9c3b0670d8e8d8533d,
0xa524ad461df3bcd855c0009e80dd5c00858c9e955597b2c99cb5825536ae00012b4eea600f2c6000a65555b5b2e6cadb596b6eb5e069f63e461a5cc1d3bc9362c2b80018f1bb2b6000ea5c93a6b558ac5ca3d7894b6961c3,
0xb2c99cb5825536b1c0028c55586c95a965369e00b2ce0009f8100212b8a6d4c166a9451163db5b2e6cadb596b6e99d6bc0d836535271861ae2d292a5649b556282c91eeb1c002f67345a1638005700d94c80856f7b93d2bf,
0x47a70d5c08ac46ad855391570001b6d5bc5756a96559382adacc121570b1c1c0329ea5ee928b959d6d6cb9b2b6d65adba6581a084ae0d61af06c5a256aaa85524a4a5851407bab8000bd5cd16859c0027a03758e02167597,
0x386fa0c45442de301ecab8000c90b43cab585bf15b915a4001c93a6c562e563d48386fadf40dd196621f941d11428de22d00002ec5bba659c0015088c568ad55c5aa38ce93158b6a5ab1ea454a1d0ae0001c0382fad63800,
0xaf07796f8009c024077bbf2deb6c000c216ce91690002a0f1c851942d0f05920f62a000283a704e0001995edb3648acd2b84bc2584c2ce32aae0002700ec19c362b81202359d19459cf804632f078b416908a9eb17963d48,
0xb58e44d62623570c0c22e90009f13d0084f8001e093c1469d5693cc11ace8ca3de06eb6d743bf120dc1702e00002d1d4ba62884f94b2e8000e45d255bab55656f81c289249d31796672449aae0000a594d81301aadef72bf,
0x2e3495970b9a264ae3d27525000c042b7bdcafe539df4312a938000752f12d52f3000e92d53c42f7496870b9a264ae3d27525000c042b7bdcafd621df4312a978800649380b42c64f80d01acf513ace9e52b406e2407796f,
0x3fa910002ce4e0288fe8760ceb804b09b9c00e01b0326749f04e92f6f49fc9129653605938000782f85692e0000ea2759fd06ec40fe8004e01d833950244b807b2e90700d8191944f82704eb766db3d6add5aab2bc57997b,
0xc2219d923c14c426a7eb931540b80032306ece93289d6daefb1f55b3582ec5555a77b564942700d8988d5af536c61a185493082e53e42b2b09d4042b7bdd8555fac43e677c84b5a2b0000d1a5d64826d380004e01b283a44,
0x70224a7ab7d5e733cbd8a9a4af0d692700006dd70336176201012440009768f4eb7503106103774ef0d9d050c96e484e8bb4bc5600002e1524ed3607857049840244b34172cdcca78e42b1c9682b02884e3d4674e2cca0ac,
0x9eadf66792227aa563e1274e0000dbae04882ec1b2026142003b4ea488000ac0760ce1b138050c96719c94fc722f0c598aa152b39e089a114f284ea3d38788cac000614cf41c036674911380804050f536270000cc84b0f6,
0xca00244a9a0140913aab8000cd42ab8e5004e138000488201994ea1302403b0670d8365c09581189b00020287a9b1220009d4cd83b036614560001580e419436a444e02010143d4d8194003329d42583b0f662ccf5c0892,
0xa2ae4c4d0aa77c9b00064b9d62741bb3a570001993d38c78b09ebc36264f04c2997a93b06217672c9b4002449d4201360000ca9b03c0509eee489108d6740dd38001004ae033b911682a9e538eb30484f0a664da0900c296,
0x8540b80064b6462741bb3a5e2001993d38c78b09ebc3278a6536890130ef5b3bd416c229cb399512ba40064b6d422936800488c2840036664f4e3193d786a649e2440009b02826d100745e3855c44ae05109c7a865056324,
0x1d000163d2da91528740e8000814f94b595a76a949da000f4e3193d786a649e2440018b1bb08c0ca00017065b341843105cb369b03386c48814174880404f1c852e62d18e57889c144ce9ea6112fa2b29ab96726314e08b3,
0x6cce93e09c034dd93f88e2673299f9da000cca7515f4b619c3603806c5619d09648966c9108d11966832b812422294636d25649d3e13d004025d2ba3a482c9e297b1d16a8a23c34fe084102043b4020ed0001d07fcd5d48,
0xcc8ff898409661363d37a829062390408002cd88db34ce8ca1e106ebed3600023af4c5211d0007467b62c0d85a046af6328810003666db660453366d46541b05c5ec784ff8003b4498402023a24ec3386c67ac2a3e038,
0x17e1d8360d90b8e585e52510ece98b3e42ee4f2a2a992fa6154497681c225971b27ec62174800b3648acd2704d8001e9bc71488100025d3a2164ed00005e7381707b0f4164ed053408200e8b669ec1b04e0a22d06517b02e,
0xb2c1882e396178bf0362fd2eebf8438432789d49628b51051574800674651f20372789d54c92c2eb24533492046bf80038162c21d7e8009d53b0bb6214f8a641b945010ce93228b262bf0000600f43657a000720e668f059,
0x2e03105ebaa6000019d31606e5dd91d4b2d0704db5327f633d7f800724e445aafe000dd0ab2179d61542c83210ec90b43cd182e64bd3d5124cc2869705f8001e9bd44084f4520c4b304857a390732ba42a859b2e2fc480d9,
0x2f4c04001941f285c3b0670d8c597f177a96704db3fba6c32467c0db6e5a2db2f6b6abfc002fc0ec19c362fe0b8bfc43b760b2c04bbd4b3826d8d8bee5f8001c095f4b62481b4f56060cd91b0079b49052301000305ccbd5
]
private def c216_18 : List Nat := [
0xbf3129b21eb604001ce9434eb86c8ca4b07e0fc00159a9610cdb1c5a6d4e1fe0bd1a0389c9c1c1666580030116a305ec043a4a564e19b52f44f4523faa7038ccb17e1d9034678ce30705235a6428a154942851d8001ccbd5,
0x838c440019627a3105f3d516a305ec39308779ae59c336b79ee63faa717a0718de38a0fedf5bfb810aaffdfebfac0ac6de96109d4bc58ebd563ef5d54bd86580012b24ea1584000900c2d4c92bbf986efda7d2337e925864,
0x8d65a0cb31116a305ec043b3c564e19b5b3a4f4620be7f56701fd381c637adf1c5b7f702155ffbfd7f581036068c513aa77c369f48c82249712a5e9eb07e0009381c0369c58a0007aa310a59594fb52ca41b6a6d4dc680e2,
0xec19c362fe0b83b0bbd4b3826d9fdbfa19e32606db72d16dadaa828d2bd80a03650acd89583f000561c095fc4ec201c0368f8c0c9ea08a48991800339e63b0004ea4653af095610c41701bdca115582af8ec2ad3b1411d3,
0x182f617e0007327acf5800a9639cdb3ff1b632dfdbfa7dc32490c0db6e5a2db46bb6a8c8001593866d4623fa7ecf40718de1b62c6161eb000e497f0b518219dec21710e658004ea0ec19c362fd1d80017e598242bfc4383f,
0x9b0f684053718588a983f0002941707e240645995d709571c435d9bb7775364635d22a09d03f0c01a57f02e0000fc480ec32cbf036177a966d8e0bfb7f433c64bee81a486db968b6d6d5414692580fc0021710e8c8f58b5,
0x2b137904a99004820af8003f6bf8338ec0000fc3086214a1542ccee6fe2507619109b888193236480dd9109e77c2d460bac07e000254fa7280c85ab059dee64b8087166c8de59681d8002814d12d0294001fb4161d833991,
0xc24dd27595606e0c81ab345328250420b0007ae99300300cb9978323d6001ffbfe1ce32a0ab00000f3de80c45fe0005f0b379ebf4000b1174f417480064934019156416001ddcca2d0c92358322ac658004ea2be1b01c036,
0x2ac0ddb6b0110ec89c59687962fcacd3236460e9b40c36882c0030262a2909c1682b2f3e358b50aa1658b887717514df9b4a6cc640036777c2698b800774f2c43b15000bf5cc8b517ef3d8100032c4810596879a304f5894,
0x1c4c64003006024818c8a42705a1e7b241620e01b3d14c8a65043190014c9e68cb1830561a3993d65f574b2478c0d94cb364108258c8007770f5b3bbd2d02c5923d10700d94ca0900482180800416c644a6126e93ac4d059,
0x6340018d322240249df31a0000dc1c4f463e0018e0ba17af461918166ca6504a0863c001ead4c1245f99cb1c000c8d9203706c6519b0927aa3105d3d15328250431a000c098cb151485a1e78b562e21d9154530a5f69b411,
0x66c0d193143284a21940004ed1f89ab26000a08e8320000c899c96806aee98ad3266c4805f183a982e9e8a994128218f00012421db6b1c000dd98fb1a16a305c9bcd156c68003996345a31153279a480d89b282ac718f0c4,
0x66d5305c3d1412a6504183000c8d910373f8001ccb1e06ec8cb43ba62b4c8900b317ce4d943d16522699b58d0686059312750b63ac7d5433266e1b43e3f866c003d59e62f4c139da6e6c4c2c15859030633290002e9ea89a,
0x3e47d8db0cc6bf272162231fc31a288c6000128760610c4170afa0b0ce1b0bbb19128c698e1943362d460b93156ee98ad322402fcfe18306e5e679b26134cd81ab1e28a5080d39d926164c1800510a140a31e000ce41a983,
0x4ea9eb0601941600133a630120653d19b0013a83b06775a6580032432c0e01b1940ec19c3633618c2504937677c16460b7da4856695d4d2fe3180038179e14c280b5162de17abbe7a25654cd2b600024d59ac2feb5dfd3f4,
0x6e0e191a66128f3c5a8b177cf444d09e258cd9319354ec0f1972230a61413738b4160027525b0ec88c0032213cef85a8c1156658298506fa170acd2b3594d8db432308c2c362f54160256b9f23ecd7e4e1103bcd6905800,
0x4464f45227556e9e9e30195ae50ce825b000f45e78b14460024048a25e82c000a50aa1657f3946081845a97073260c004ea9bc1d83386c702e50490b5162f486300007e60cc882f7770f6651684163183c060a100fc0020b,
0xa9b4acbf8c6000128190c63061e12d8b5182f61e6d9e1244e055b6d4c8481041284ea9e80c81a4e3672ceafe72617063000732e483105c6ec1542ca0b4b6249b6bd22402c5c9b010088213225b0009d53d14260200180920,
0x18c001024632740fc508a018c5a1dd3cd2406446a8861820e01b3c67242c430862732dd85d0550b2eac2e3936020250427e07e001923233f80e01b33612c318c882f87a0c9e8a23162249df0c132c14c281a36241b1bd159,
0x2a6ef8308621542ad3d13b00e065d5bac4c85e860933784976485eec2a7cd62cb944a77e4fa5d000995339334f40001b0324f80640d48c4b60027b8610c4318fe3221280dc1c3bd648bec5505562eda02e1830002704eb6d,
0x204d1d69d80b0557c08812b075816ed611eede9600967c2926214433a8b00003aa7461718d0006321503b4ec632001bb0595af3d5be9e32f7585d6d603ed57e5cad3436c64004d10aa1652db241433b9bf8946467f01b89d,
0x26b5cfb1e3972b4d0db2a000adf0a9f3972d8d1332900019c2acd06320019203806c0c99127c138276bf019034ef9328aa157605ded9e2509c6ce59d63414c28078346c643b04e6ecb5cf91f656f2e5af93a3bc86ebf910,
0x77c274fe3223280dd9e0530a1254d00625f6d0403ad73e47da5c9de45ad2cd000056e9996b81b6820013787609cc599e0009107ec9d0620b89bd3780077a251919fc06e275df0ab63414c28153341584275605eb57d94807,
0x580001021a03400026f15812a974003945fc2d4588617320fc4a89766cc8c1b17060c680003c67a22901f80005c4943f8822140fc9307ec5e9d61ebba9945a0c1d5bab55652eac0142c64d00780c01e99e15305c001950aa,
0x678998330882e0dde7e061340000f02209372a4ef34a0000900c29d68e0016033c1104da7ba9d0c204e7e2662e0d180033c0c2bf86cb3c000ca9e9bd4188e667e3e15124809aa8b6780009d0b54cce64b832a0000500e29d,
0x188f85cc97617a5c544c8ca4a4d412b464ecd3c002fe1b2d3800204632bf9ca0610c42d458b9907e2544bb366460d8b8305678002750760ce97427394bbe6803f9216651b04a8970b2cd81b4f291ac19a334a010095a3a9d,
0x6467ec001fb6fa1d827099758f8860e3236e7ec0033c0fe4859946c12a25c2a85966ce501b267580d1830cf769c3559e00069e3567bcfc0c4c14b84f44ccd180434a68c001a706260ad3d9534f000b01a3b4a580001e9bd4,
0x3f60005634668c0004b8a0664d3c0032306ec85890322f49e9e133412ad18001fb16a2c5df03f13225d9b32306c0dd33b214c82484f378660188b8525784528563b93f6001debab1587ec313ac182ef84c8927c4c8719037,
0x756eb17794d918d4800346694a7555816024a6d5580004a4b5a534a000df5bc08968c000852047744e8521fb0c2d41a3097c64cc8fd800756ea45ab500007eda7b2306ec853231206499d3d346756ee45a8b3294ea692862,
0x66c0d81a83491ac167a97026b3d0d0000340cf0c88530a00be6546c0aa7ec3fb3212a25d6033606c99d558610c4c15a93534cac4977bb91664fc5a14a53aefa92b4a13cf51c58a84d78e49f80006e0f18fe499224d5a9800,
0x918c10fd92d58014176e300c4aacfd8009d4974272c0000ef444bbe5561443b39f52341ca493a4eca34032ab000a4da92ab000d1a7606209cbb4ac0503f6001023ba240645433945fc2d4588610c4e641f94012a25c4328b,
0x7126541b1582d78555ba8b3e72740ab633be835ad2c42124240036a6da264fd80027e5a2cb2ab3f61a4338559d4e3c28191994bb4315072741ad4913f000165c7853580aac001a00ff66090b32b2e2544bb8f66c6441a834
]
private def c216_19 : List Nat := [
0x11f80a01c6a72de5c0fa4664796235b4308cc002204587c8fb35c6b72d48f3530012da5bcb823cd480009769ecc81f894162e4de80b8694001918374cac84fd92010e821bb10912acc99a03f24a0d858b01726cf000336,
0x8ab038db1c119efedc18009e8c7cb83399b4249b7800726d5043935672d641bb590000fd930b1726c980028b9271f40e35e0011fa4931e4660717fc93732515ac80063ece4493d0a1c2f5aa0006640fd9a12564cc78a1326,
0x6ac050427e06f3ae79e0d0672d91721b6ae354004ec9ea0d019e0d96c8b90db577140019b38932a0d81a8342b03567a9776bcc99ac8b57322cdb788726ace63f31e034d4e5bcb81f4479c197d869070db1c119efec7d000,
0xac157da51fb2403559e323006010e80372be9d40e32163c21dbb0fa06ca641f8b1284e4c6a800668255c4ab796c7ccf21de5b0d308f0fa0005a07d095132cc81f92516257dc98b81aa0e01b27e6028206a8001aacd1e838a,
0x732f558a14b8f00616ba2095326cef1420013d18f8fa5547c1aa0fa00165ecb2654ce5ad0428b02aa14a3d0ea4a5207d13a7a6f50620fa0004255be15673274f997a3be841b1d1c5a67887d0002148109d2feac21843105c,
0xabe480430fa10e57c44affa1a74dcc976b2e5d6cb35e4ce08dac8fa000aaacbd962be4e9e9bd4188a25cc95f000508bb3d47a0f54bacf306e994b5a08516adf0a81593a7cd25a106b6b110615f000ce67a8370785d5334da,
0x6a80005a9757a8d78bb34a0013d1981707334945e33c0014605b0b37be21e7a3302e0508002aab2f658afb015125d9cc8c47a64e8a108763e995041092120028c0b6188f89808007a8f545a95f000e46b085cc25581b5393,
0x73a0705ebd4274d4e5c4b741e479c197d8690721a8cf21200133af626b6d545db6b6ed29cc8b6166501aa1767a94709d1e26b3056071b13c4000be97e86ad6400265410adf0ac9d3e68f8efb635a6788f10009b4ce5af03c,
0xff66090b3212acd87d0fa0013a92e86c4ba0003c06d4ba424001952b07884334e0c43e8848fa0013ddb505c3c4001a75610b984ab036a2ef57c901091125099e0873c45a2cb03506965e6d3396a8c80e996f26a2c85b47e,
0x4660019903f24aca0a1a754109d0bec342f2c9a6fb260003e84bb4f6641fc4a2041aa3b17f8550b874c6a8001f419c2ab4a6e822c3f9e26642187d0001aa3e83f836664cd84a8fa00019c2ab7c6e98483f895664d28000d5,
0x10ccd8caaff06c2257b1680693cc1ba747aa2f45c39d4660005e39d2871fa3e9450445e13a274000f4dea0c464c000852046e8dd89d06c2ee22043aff07c6520aaf62d0c984ab3606a0d19c8379e68cc9ac7d63c50ca3b9d,
0x2fa6d1fd339a6c314438c4858dd9ea8da112fd8628006641fd0203f1627fc000d50f6164ff89769ecc83f8944083b17f85c3a6354001ff2408cc33ceb6e80dc3f9219cecc938095c247fc003910b8e4ce9b204661fd99095,
0x7d91035c6b4468ef49c3c400199125c64c8c1bb211aab5c7d036346cdb068fa000cd13d0fa000bd57b86c1aa000250d53fe2544bb363c46547d03610c1ec2caf63e05a1c7390c24c98590b61665dc1f0b57390d20a8c7,
0x212974629910a614017cca1f41fd9909512ecd8ca9e24d73af09037a0e6dc7931016a15577ba405c002941847d2fa86b1e2000429023ba274290b40fa12a25d9b32306c0dd3396b4ca354091e25ae49412a9bc258e5358fa,
0x14a4907d1382d11b07d000774e3cc88fa000cc8ff87f4083144a22377a290c8b8f728154790001e41a4628c5000e50c8bbd774290b432306ec84493be182eb0cb0510ec1697b8f200015833b7418a000170852482063193f,
0x821d839afa5f00e08480021481062ddf1f41682a8590af3a83b1093221356004e2b0cf44b4ee18a000251092482559b37e06cc1a4686650ca74061090001067d125240219bfcee0655f5830870cc7f0ad035012a6484800,
0x6fe4f53aa996105d9f0841000425c79912b44904aac05571b19b1e20e60d535b9f5daa4588070084e183800039c911e983627e1cdcf8be17eef8451e24d7479cd8612b40027507609cc289f800146290b43d38d84e89246b,
0x74214c310766f8104000550b2dfc628001f4e3c3f9212121c0000c50fe4843805a0aa1642bcea0ec104c8ac027e73922036082001ca5df0824904ab366fc0d982c8d0cca194e80c0820027d0412402189e0a8c682d9ea4ee,
0xe6694b1090004fcac33d0700d8460962573b99ca09532e009413d012e8cff109000e38519382d0a0323120276f0c790008c6104208000f21d6750700003c820897130240628fa0e01fc90991212739e1a447a80d86193f,
0x12022490ba362d4901c4eeb8af1549a8c27d718bd94c256a54ad0254027e0f9b6243285560c47c6e3dcb39668b44240027f0408152724297ad6cfc15a000809e192127828d290760cf6a1d0a8c186424398531dabb5d592d,
0x645621d8fc08200025391bbe56a7d368276198b315a000c15818362ce00141a572cc000900865063147e066064c14ad0001e556cc882f39d56aac9091524ef231687361d83384e7342e45ba5e7c0231c03752c53bebedc4,
0xe60e1851580013e9b28a70b41542bb6827e20acd922b34a55d1ba7bbe6e83b13f0013dde3e2221418884bbe13a3c4fe09427e000558aa754424000700822044159b244ccacd1090b41542c8579d41d8b395a3224fc2702f,
0x3a2e9ecd0610c566d853bac449bd9209b1446541700027e5602d0550b215c78882b3673acd3a70ec1398547c4b63c4003bac4442884bbe13a7f0510c571a250289ce1e23c4000a59a229cb41d17741d8270826ea239b9b3a,
0x13b41c9250fe20a45e22013238280536253b81b8a06460e4000419da4943f8829164289db97082000429241037b645b97278104004ed24a1fe458a52760e40003905c1049307e10021417c3d1e21e43a86f910c349d036,
0x100486f6cfa71e480b42814800143b067500be9ca036450cd845841000295b2c630fc104000413220bc1803910a49040ded9173289293c00c022780500a6c49dc48c07009533c8d2d1888293ba522a36760420ba22dc3839,
0x13e9b443d39c4ec332862cc0083b295750169c90bb7c02304b3dd7b630c210000821542ccee2181084008bbdacda7d0361113bc310769d541c2d2fe0820002107e145889918420017b5024fa7282185883f0840002087f,
0x1167859b03614a4804426c9de1683b4ea0820027d36827619a4626750c030528000844983f0a29f4da21e9ce2761989fc8c2cca55c90761762d275ae00e569097bb24f968ed1042000108900884d8a0c2d0669d4e003b042,
0x14b24d8c13faaa724e79d2560560001aa3694a09f8003c58fcd51ab77d5104f0f10004d4a63be14a001dd1689a2c642ccee218c8c510a0408738210000940c020882b3648acd0f20aa1647e391218c12ef96e084202cc121,
0x2de3c59f0983fe0005f8bc7bc73c005a72676993f5a5392001cd3774005c8448059ceef976da517f699ef5a72b400277304116cd81b1580a0e7f080bfa16ef8449580013a83b5a85f51be77c907420cc02936186801d5e10,
0x9d4e802985017c311dc8f10005603d87a0a613dd0cea67e30dea08b66c0d982cef26c568ff80740aef84489e780ce8b70b62dee7c9f8f167c2607880017e73dcfda72676993eda540a0017693f392ce8e7bbe112f00b70b6,
0x13a83b5a89df2423793600a01d000613fe5f0d5d353086da03d4118f0149989e4faef81e0bf17906dd60d0bbf00c4c4f30aedfae2066b8aa72e358eb1f11a2621940a0029418436cfa4ff800a514a8c21580003c434867,
0x87a2fc44ba1186eac7897d3566b602c243088140052ba554b8700f10013282107f10073af6bd37864f45213c1e21542c8fc218c1045b36b1a0d902a09b509acf11583fe260b9506084002838613fe1a0be1ac804fe0db209
]
private def c216_20 : List Nat := [
0x9c14e77b8070aa301c03624e4acab93d012e8cff1fe000cd81b2050a61427722827791a629680ece6d02800404f0c908a34a41d833b0574384061bab450002750760ce13a77b055f4238b433a7345b8b93a3782f79df8a9,
0x91899c9b2050007f84043d405344e89680ec19c27375734230470b77bcce9b98380a0c15d196f3fc0010288c3fc2a49de462d0e6c3b06709c589bab8070ae69d19212dca323b1273fc001013c324222c9e0a34a53b83b067,
0x4ce901e10df2e568496da074ca605f82304546b0a912878b29662151be0009a266046aef101de3f27dda6a400014792c8df2f86ba020df0014ae969c41bf0086f8007c05c9198987ba81403a665344d119800a3c9a519800,
0x9d3be3788e01201d9d266036a5c2805aa349a9d496f186eb06f8009d4ea02805a186c48e383c4664f46f88e40b4640396f17e9994d50b268225e28df00037c03a665344d0891aea9b544b00df0014ae96960224002462d7,
0x37c5493b38e2005132366eb80b40362e4ef237ad20ecbc9d3ba82f86b0d70bd85a37c003367c00d8b946f0ed3a9d405a1582f5675a0b42f75752ecb30486cba05b2c71c00202786202cc121278b499b59706d6586f876,
0x3220bc1855aab21084159b24473acd1fe0aa1647e30421837c4608b12d0f50113b9184bce39261449f1918362d11bdde076172b4a75af22f86ba9ea1c082000e387609c589c29c7000e9dd40502c41317617c3586ba021c7,
0x64cefa7e1719ea15dcb1464f8a701b1414685e0f06204567ccef34b1be0019b0363fe8d246cf22f8a189b06664cd9e7e05712ee669a17117e610db4f581227863d3c1be002754eb2ac1689a266002a194581708400020d5b,
0xae199bf0df000e3e361683c0001e9a0427a291c78550b3889ca304219232ef96e08437c2d1c706ccd84589977d3d4b88df0008d246a8604a780e39404cca2c119c70013f1cca2b2e2507101f33bcd2ce38001be22c4cbd4,
0x9d8c4976b9f1160dc31336a0e2a09d3c10d65ca44b9a0d3681825a1c60f46828bf112f10358009ee188309e00aa16711394608432465df08437c3fbba408c8c526321be0006f8a82742d5333c404c2659b03646871d4305a,
0x302568003363fe0d8d5cf2a6a61202d4113c2f1df1fe000801bc81012a9f0ad15a0012318201f29aeacb739a27e71c540c1c72f10d5899112cd9c093613d02a028c9308fe8f00007a6f509e9364f93c81b1c70013a829850,
0x9d53b045b364125680046c1f45a03f86b0ec19c27293742bb4281e00f4568540c178826444b36782dddc097227f8e44f17c357014c098482e1ac003d327a5689f9fe1162544cbd407ce15df0bd1874b0980bf85e6ad3e41b,
0x4f96881b5a34cea701294d5aeeb0b8941c407ccef1e4938d2c0991359471c0001f034a8cff00066c0da7926740a07ce394d75977cf01ff3574d4c2407a8232463c0a13cef9448576fca70331c7000ddda30660aea70f0000,
0xa686d91d00044154ccba064748180003f64625d200007a68109e87f2b41d8271c70a01698903807899c0fa7c4668d0458999ea71c0026b3fe8d0002eb4d6788ac0972e54191980038f69045895132f51bcbbeac3582af9fe,
0x40a4d191db61176dde09e22e45f0d7206a7e8140016e16a901d33be68d6804ca05269684f117ca7f4f69a0d74ae0027507609c7f951a7c06d3c902a44bbe5b92007f3c18e51d17c3c0001d5bac29a91000240b6d6dd0353d,
0x5ae0d9a5a2b3ef3d07d0005023e8908df0000be650301be1aeda8550b388a4630421871c5413a4cc071a38265ae7802805a6240e13381f4f88143fbba6462931906b000814316394885f0b723a40a001a814d4aeeb03b4ec,
0xc407ccef1e4696b28899f70013d516135974a2cf99de3c8071a5ad6226780003364f82549ebd138e0012003f2d06804a85a0aedf8d00006eede02d086110bf93839207ef46838062e2506cc1211164f43b6203c2cd8f99de,
0x3ee169029e00709940a8165160e40026704ab5cf00889e84d13328b046780000b5654e64a0205000f4d9313d7325c4a09e0c413d0f99de456d2cf00007022204399467299c1e01f04ab5cf0057c4edf98f28812a099e9141,
0x24028c521381542ae8428079ee543c0050d4a0808a6506e1043f8897c4df445842000c8db70900820001c84110a49040ded0d6480c884a06037c2a85950ce524630421977cb70661f558431061ac157cd059824365ecb042,
0x84a00518ab00a045caa650e20dc1c2fb0840010210a9a0e60360b508217074b9524a2ae7823b3122203580071c10852138157421e7a8072a1e0208050e20de738410001203fbc36d83a851848000428240480013ddc938e,
0x5041082e1d31f45cc3893c150a2943b2603c07445a679c60d8210001d20223586c0e344043071000be43607110c22dc24e31120d97eafb0bee086fd1073828c7d0002e450dcaa8e2784c9450df000c98c48a80e2001c938e,
0x36a70d863fa0be38c6f39d7f3682d087100021845ce32e5441e886c32a3e48a5a72636993eda51600019318916b8857f9751133c43880021475d8a8e972a220438be24acec580373138850b9727a21ac0006b0fe48678078,
0xfe486780712782a05b634514a1d930be03c0744308811738c1b0449e22245732fb4a2c0bbd393006220e042001455cf172b4cd0ed3d44a8b4f06f0b0000e6074b950100905e0b064c1c45a8372e6bfd9d08910f3c421834,
0x340000430886e2430000b02ef52cdb1c17f6fb9fd0d11f400075887702dd9b8890160002652026cc2804a3c065cca8c9b224c84c438800724e38521382d02a9e9b9127419e3586b000120905d70845a1c70600b8e419006b,
0xa987ac00087123410f58c11f4002683190d81c4903202183e8d003f3ee01102837074c8997087120dd8388005f6c8c1c0363284c53e27d01e814001e006ec8932087262dd8fb8005f6c8c1c194262990f00002e6ba591894,
0x2e4decc29b636afca064151a25f2159960007ac3383b2ef4caa59b619e705fd83b0000ec43b816ec2441d8006766507cb060773c9d6b931822f5ea89a66c5c9bd98430a6da0303b0013aa758fa1f285cac83fa6552c5d0cf,
0x3d621c7d3760760019dbcb1662f97e9591294c9bb4eb0ce1b1c99eb1745c99b09a7ab3ccbc9eb000e745ed4c1a233e15c152f87ac004ea0ce65843b816ec250cb000676651e5b06c8f3c8598be5fae4ccb09417b3cc4d336,
0x1104301fb760d82c45d1732862809a4ea61d2281b0342e4e4eb20fa27a3e48cda726224520a7d65f696b1da6ac4a91481ed01c00e5d4b95bc4601d8002b34caa59b6196d107d0000760dc1d33b65c21c48b760760001d996,
0x36c705fdd36193778f59e38a6d8d0c9eb000afa292103d6000f99e45972d47f9960003eaa59b6382fedfd0d11930348600036a701fdbfa1a2326068fa0006d8e0d367f632468c0d0e20010210a2741c4b43ba240c801d886,
0x9ea8ac43891086c7c60a648234980a94b8f0658c59eb316000ca33a5f60dd158005fabfe6d3e416a5c043c115f6c001b18b66d3d44520500189c7590910ef56793812962b01c5c4727716e31963d66d69b5371cc7dc0054b,
0xbb376eee98b2d0432754ec3d621cfb95936a70c623fa1bcfe2d0afc12168044ceb7aa5cc60b9d3160011904311224460b1f6227dc000f942e565e8d4b174716a61eb0011ac3390c1487dcbbd4b07c6d8e0bfba6c32502889,
0xd85dea59b63834d49d1f79e80e8b9b2f73a22460bdc40a000989344fb696d339c51c50cfb8007124c49a0e400e0209d27e73d696d31140004513eda6b4a390000e41b6ffc6d8007c4f44b91eb000c985413a39c482ebb20,
0x6d4218445129e82241d32f42e0008a2825240048a000674f78b90de0d8e710bd44a8a7006f0002fa360ff88642e001c4b9e130362a2545a783786f0002fa6d208535a683606c000786480430886413c8f58a417c3e6d3914
]
private def c216_21 : List Nat := [
0x13f83f9ce786c99ea3a2186378004ea9d814c210000940c02106bac21802e062ac074eaf83b0fe484c588b66c0d9028a31502db1a0be1bd69c8a0670d8e4cb939c73b6985e5a542e245e01206407dc9893400e9fc1d800,
0xdc1c2fb4640013221706cc3d860504560023732426685c001ce786c99ea0a3186e89028001bc1e28413d87a2bc3faf439c378000de146290b43c37a74203f8536fa62c49378780c64588b576037800194676bec1b98b,
0x3574d5028009d4e182823a00141c2726e734de4b9098784f785f205000808500a16ec7800004209c1486f0600b88143fa047744e8b418b46499115a170ce0d8f003a65cc0c4a1280a6dda3ac78266069478de0011b4f01e0,
0x7a6910288003c01fc459ce786cd9e98a306c8152085c4889b8e6cf268419c4f09160c0e97dcf3068780004ea74014c280c217cedd22000a0e1393739a9e4de4b909e130f08b9afb9e60d1208006748142e23a4dc734ffe11,
0x9ef3f02405c1f419c2cd2b0a2245e036765c5c4454f50a80019d5452fa1440003b3220be650301bc1443c0600db3aa8437927a2921e8961302bdcd07f66c19c3d17239cb801d8003c0150290516200de75af91405a0e73c3,
0x789f19714528ca2e3c1295684c13380756e659c19e0000cda04a8919c225ff32e31095c002d4c4e0f27aa41000a294394540a0006f48e51416dbe889114cb9ef14550e456a285130a62206bf6364780000670b2d386f000,
0x1b6001342660469740054b60036c6e9af83a36c00396170815d713c4b60012ba8a15c4c803a644ae00003008508990992570006507cb3a278782b085c1f5581cb5450a357cc2c0dbbc814338760b26c5209b24ae22a7aa89,
0x504a2a854d20012d8074fc5ac98a8b4bc0013326426296c000de15e16da337dac82244532e66c0eab1836ac495ed283cb4c96c8a8db27830d454cd7b15355016eb1741ac625d0364b133daa0467095bd35390616ef2ac,
0x1ec2419b1eb1b6001e9a0464cf509e87fb30485ccd9717f6582a120baf766edddd3c169c438dbac21707d56072d57c5e8b80864f1028670ed4968989165cf601d1714d2a2c9626f3e6790ef34b5948842a0009732e929a6f,
0x134780003925fc3b0bcd9d5148ee79d9c312730001ce7c83e490302baf678863925fd4206d9cc0ab6742d9e19eb672cc23b312a29420061b60009a92a4e69c804989000430c4cf0218001c92fea107302a85b9ea2251d9fc,
0x2180027bb925fc21c608b50aaf35ec07f1133c1be85b398000ca33906e36c9287f774f2c90302b3c250e605c1f411874d3263e164d8c152f85f6060c919c7805f9798570ca79972134cd86d8007322fa15c321745ca93336,
0x1585ca9333613443000392a102ac5a85b79edf4491943f8c904a0f67c436c0005415036ce605c1f44309287f7754c8900871d2f342c9b1183055cc97c3c1498492e96010b0660540002e86242c856340f000039c430905d7,
0x86000558b572ae4c3390c000e61cc8670b243043b240700d9322080862489932e5160e898b230860027ad26158e4ce632e607710bbe15b8a10ea5a3e49971873c480860001d4414b6730001943f8f9192302166241c9bd1,
0x86494f01cc124279973240740e191a5b086001df4f5a4c48043b240700d9321cc410cb981a7c56e4a16bc7803a52d459cc0006519c9fc6480dc4a3174ccbfd972fd2405001e3e550b3d4a5c9326a075339e000073890043,
0x65cf019b26e2dc735d30670b8df86d8004084290143d2741504909e65cc901d03864696c2a0003287f192094134f3d9b26e163421d785c0cedf82a0000940c0ab06c0a828c525b72705a1e9db627436c2e10c730e6433859,
0x6180d8222730121100047975a0d8281776191d69597c3566b1fd1b647cb5c0481d442884001e33e47d965b5f3bc4422da3e001856f71f3496b2110800a10df42d9e0000c929205b6fa5de95d4d2fe730003be0a81fc4488a,
0x4e80001c0366188f8002a25400880b479442001973c04be7300037d1b222a783364dc364000590a73c02a000408429dd20287a1509d0c116a2ac92bc01287f191837074990941cc266782b085cac157d1085576c16c284f5,
0x546a7c0c90e5460014ca6700e0770adee3e72e564253532001973c02e2aac002419e52413d13300e9914c8009e01411f1cc114cd9371cc0013d5c21cc1216aaa48d44e8cd9864812ae4c01e2a25409cc0b1cc000a24c242e,
0x7a84f09e8bf0a8366b085c1f558295d5f2f8144d5d3539819cdb0d411589d9b26e0860027aaab1236aaa48d44e8cd93e1305320e151850359008abaac00eb5cf19f23ecd7d6a9101a80030adeec187cc0ecb959094d56000,
0x3aee609c168156c91ca8380b81a990b7a4ae118004ea9e01b09287f70ade485046088000218780c13aa8413d1482bc3385968c811dd0ec32210c00043ab664417ccac440c2ad156ab21b0290db0881fedb1ce7876dde9b26,
0x32acbe4513407409534046000365e9d0717e1b1c25061125c997bde2dc95dc88db22b4e4d798883836400516278a294381d03c99c6d8001503045a9eb1f2f60490916f46546c800724e602e13c50ea280e81e4ce3500010a,
0x2ea1200009e65e0f24793254a0740f26708c000250480604804308808816c3c04624a1fc5020421475c748a42d0170352233f8de84904400011acc121b6c22ecbdb766d6581b0d41b21706d97240a5d49e0089e34404486c,
0x6c224b732f0900002219105f32b110300901fc500a1408429dd43d6467f19203706ccd84b223124ef8558d40b81a9bd044000ed9860501a8000e73c34047342a13c1161e02833606c9b930d07620171c3d15122119df4f1,
0x3ae0f15da5d26897a45177a966c60741c2fa9a00000704699d2f0004bc96c041d70007fdb53679f25f04c0912e54d19d61139a001ccbbe10cf4859172726730002026482206c8009eebf9c88861108128388b0d8cd9bd506,
0x18e0019d03763e73c5463495e2fd5dbde4ba51494a854d0000f58f939e0019783a9e89a09e0a8c684f45f9cf3ae0f15da5d4bc4d30ac8a3e67ca5ccb63be075a60f857cb14818f80012bce7bde576f61349cf0007ac5f8f9,
0x36303a0e17d1b20019b08b12c26d0210a27482c363852ef52ce09b136cfb9340001b2486db08bb6ecd8e61cd240218444f21f09a0489957125dc63a692e42f2898c7001461c98b64d2000f5d4b17e704d89b681d071fd0c7,
0x3114d20e1b6365008638006740f15da5d4bc4d24506c2ef43ea28d81b0001e192010c22279269b316d845d97b6e73c6cd961b20010203f1625c9c9a6900031c6c889242cbc7c03a7333d0ebafd078aed2ea5e269228bbd4b,
0x12c1b01fb851625ddc98d89e8c8cb45323626ca0a97c2ff0106c0003d25cc55b991b0001340361b228c5410ac696609088bb2e736cb12010c22063cf21123e197b99074bf4620b69e8e4cb90d8b4e75ed2da676e5de9c987,
0xa08d104b1006e364005070d89b9bc8d8000cd8458961368110143d07e4e850223416c8cfe0920d81d8b9bbe6f43043052518e000250300915843005c0c5582af8c70fe28050a042144e86c0364d2c90436220900019b20b,
0x77c262484f25a8789701360746acbad35a9324caa25d18e0003f8a16483e00020239c22de98d9a0e360360764dc26313ad45c06dc1d1759e6364000623fe366756276fcb50d5bbe0754d45f9b5308146a08912eb3cc6c800,
0xd43659b0361f0739e1bd3a0e3616913d0ec9b84c4909e4b51002e036e7889b03a2ea6ae49d35a92974aa03b00022c4b2044050f5bd0a04467f0490d900031c1b0f8404739e18d9116f4c3c0600da4f675627400b486c076,
0x242e58e99e12ea8142da679e20180402568c2254dab7c2b590f384528b2765bd633be91ab12da0900019b2eb0d81aa755071504e8219560b682c220000d6e39ca8ab0860001ddb50861102a85909064426ccac440c06385c
]
private def c216_22 : List Nat := [
0x8600102507b304844586c3c34186d97209a0002406b2ac1546f2fe408120004f00f01205413a16abf821b951d25582d806a12a10a2a8804806138d9cb3b679e793d56f2dd232545b4b90f3848000f4d02326a0ef509ed98,
0x2ac2a1c70a4156f886c000508a28030c700002011a8a09a0030aab73917787a20d2f85f624848000120430430d61557f391a0e1b2833792e42c83c3960860027807809a2a09d04372a3a42d97200d4194206c28b22944024,
0x3bab682400039e4842416b090001e72402a800e5b27eb4b6995014496e3fc8f34c39e000241d72a8000520ab7c43d0003d34084f452598242e38f0a5e0b785533ab768cdf4f393593b59044b303be776b1adaac436400507,
0x216925ac3ae3e27a4004b694e79c87cb43ae000e79216460dc1d33908a248228002d60dd9188979e1149ed6356f856b149d3ce77ceeada39e001f113d17e3115bbdfb4e2484f1326600eab1d62091576ae1c841ab3cef9dc,
0x1835907a38eabc16dbed090905ca8309708b574f0d5cb307a41b83a6722484f33008a000f4bcf5fe4f5e72b726b2e1079c857e77e599f523524a5c8183d2002cf12ab3b6713927131208812cf479c52ceb9f23ec7b25a2e2,
0x58882906cc297e6790480021e89d625de2f85f6248de000bf9c8a042dc225980d900028c7a0d800141c5413a1e87adc70bf0b6f7e450926600ea75c89268120000d808a1ac2a8de5fc810228009e031c3c0d91504e85aafe,
0x860006f598242224f0b300745b9333cf39e4f49a2b7986378002042147ac9e8bf56ef7ed3892264cc01d563ac437aaed5c390835679df3b87756d0de000c8caa00396c9fad2da654162ec60de4132cda59df1bc000f3a4b,
0xc68a1d4511d27a07845e12269229a91193ed2ee5c91a090001ba09707e9a4b9b0e08a0027bb9224175eecddbbba1101b043ade1aab72ebada11443088a0cde9bc9720f01206c38eabc366b206718e3789d204b30484f0a5e,
0x5fe220e780050a9c53901f2a8001c4ceb12a264458370745cd933397a4f445a93d5fe365428c71bc000940184fc364002714e607c63800090e54748240309c41d033c433ae7897212e26444afd7b569c988e40900009e0a8,
0x228f69ef97241e001e9d1527a2f8b9119228f689e2033ec78c324b902843569a0a00169c8a114000c98540e4122bc1c99727a2f685f209000bf511aff5d2f68625a726257d48099b4c392d28244fc390001542804a5deb30,
0x4a2918006269e2134440896a5438fb4b9976945078008d6a48b420f2407ec4ba091164d19b3696cf3e64520a1225c8543d17b42f90480064c8245430e1c80dc48b39412000240de12e73c1d62141222c9a48a4142a0f58be,
0x23ac806f1cf27a2905f0981164d01d11473cf799b2f95e017cb90347b483d25b9dacf59ab2a681124a5e928528b24f102033c87d8f52d51bc001b3d0e1109a0000bc39891811c93c407e1019e45b28b1258006a47da5ccbb,
0xb2c978d128b5ae4d0fb1e39272e4ba9de398af844a2c6ceb65070de00122904897268a9c0781f25e99d9b5964d365ecc20f0007edc488611682d34a09000e567db98240814bc02428aa2ce78003a611490a090104e800bd3,
0x7417d0788b4080fc9d17341674c2d8de0005588eb393a61145413a2e6485493d17a44f4620b57a03653881cc3673cd11f62aa83c004a796c840869e4596688000de0b655907808274005e9a0427b6609088b62765d9b515,
0x1b2f453893d038090749a23ec555370006e883cb9e219125c894e42286e54130243d07d8aa9e800129e5b1e83d00017fae916a83c90a924d18484b8e41c80004a8997a49a00003f6e825d078001bc0e01b33661cc2c4a899,
0x6e4a4098864000799b1b43573554aa8003f6e25ba0860b61541fa0b72a5c88e8002ac474e98a8274392cf59db387a090a922aae25370951c800048929c846500e0260489c86380c50e688fb1552aa000fdceb2400dcb9b39,
0x228bc1de920090828543df7b45c8240004084288e89707e2c48c9d39a05ccb44897744d090088c84191e793d0c80002d85572a5c99b20b232000e9cd06405cca1934c432288c8362e4191983954072dc0181841c7e162155,
0x5042f89a1147b4e7b212f00beef44433007558d7cd620681901184dc40aecf6914000919a939d3ec78eb39ea5ab59ab2864000192cc121116cdb0903612e1202dd979156589a26754e07c240003a71ad4916826922b212fd,
0xe3056a717d19301a9c1842280028bbdf17c390004b63c67c9162205972d65d1019724f438c15a9c5f0b2c4a1bc002750deac839024008274005e9a0427a292cc121116cdb0951506c25cb91140ab65c26d964ce120001d3,
0x66cdf8f589117c391ed1721c8000fd9206402c31391906c6519b08712ae1458000462c184383a6733cc1e119000dd8580872d06519c8fa60d91f2289966c390b939d17a4509e8be921400a3a85280d0ea3547a6033c58000,
0xae0ade5c24c28600c07b5228400147e1f03850c002f04d2bfc4491d000e55cc3871565c86085f73a390004f00c42c04bb851c82648e994232c185800010e2467eaff16a474003391d60f0b44f51f40fa0a97c2fb0048c800,
0x25491cb2b5768751aa3d3019e4000021d430b58b2800406d4a499352aa000aae1b0392d9479f33c84d659acb200b096b20c200000cb61f96c930bc4b828e554003937be2cca18005febf4a1140a002f542d7222851eb893d,
0x7080f0311545f6c7c0c1680698365b11d296099eaa7c03e03e33900000659a90042609f08e80066c390312fb63e5a01a4f323a50cb939d17a4509e8be56ee72b9571ae04000192196c508f99e49667bcaa81c01ea1571140,
0x7ec9032020021c8e86263edd8908d906ccdb0694203809947a7c03e4000019696ed8d06abf2023f9b09420013d01d1546603646c80039e3a5cab980302d538aff07424a79b842ea2559b11d0006519c8372002544ccf3,
0x23a188aada7122bfd7eae94462d41f8a44d0485ce367b4c482d2b202629fd3f61b1600019ca322d05501f0713826d85f0c47f4fee8e1bf19f070aa80082a5f0bec012a80019b1eb2e42f9ed142000e56883842e42659b11d,
0x3c87796595500124ca2a852f00346f1961bc000aa0a4b6ef4de8db62189a5ccb36174265ea9540003e8aa1c136c6c5fd3fb81c324aa0009e073dcacfb7304742d92012a3a59b1782ea5164990000074d930a81605dc80097,
0x72c2f06c1752e43ea798de2aa1c49eab737f2d8d1121ab8902ae8de00009012c9237e000f99e43bcb2cd10000e3056a717c2fa6ca0bc063081c4003d34084f6cc2b7b2eb5ecb16500189dd8a4027b5764855c26a095379f3,
0x27828c5410a64c485ccb961bc1882c9654821c4002052403a9b60de000400310592a825c4a9fb63ecd8900de2865c8aa8fa3d073c5f071228ec45e87100103a0a9b13d0000be17d855064d89cf0016dcb45b664655400399,
0x2a825d031fb96c480439a21b2740f5000a694f4db154000e645e1759ea27a89d2512e50c00396726c98588b316a73d3427e66d3e5f103624021c6215f6de4c898a8b2280008013c1462a19339972c37880000328ce41b871,
0x63e0e86cb30516248b5cf506845000396726c98588b52a89a04bb369f2c041b0872bedbcaf8002287b59b0362e47a8aa03712f3d0fd8872280004a8992a82e0afbd57a02f048b1ca4ae14b9cf42ff0120f1b23da0001b172,
0x2782a08563464cf509093d72c2e0d11652872da5cb0366c7c91111b074d8038800228291e990c2be2b1ea89913c2499b1eb7a00d84bb3c228001c9be21629a0af8001f47a0be11400657cf6b3606c5c8aa0973f648043cf4,
0x9f6474430b00001c40413a7a6811933d427a292cc121732e58e98b8b2e37acb0620b2b5cf19f216050d9b1c7444518a2b5f4a69516c8710006519c8374827da5c9de69643c89ad359404c5800016157ada8712001882c914
]
private def c216_23 : List Nat := [
0x1162919b4f97380d8c612011169aa1320b4a7046cd413ee4e88a0007bebc04a9130013c05813c14642b1a59824222c9eb366d20d89008810ca1d4538403c22533b30b2c0eacb9d36402d85f3932e4e702fcf40c84d080000,
0x1640fde8954116290be3369f27a01b0882ef3c8a10003a644c8a3363d65081b1721482fad39547385f2d31ffb4a480443201b24d098a7f2260004589b6e2450003931662c889da722844c0009710c7ec8d80007ef44aa121,
0x66c2644589b408e149d60d23f3f5dd10c218000901653e6790d10044f92cc9780e96e8391211f584d808c0376ba47c004b60065e097cb741c8915fb613be5940003f7a2550458a42f8cd8ff9e806c220bbcf22be001cb393,
0xa267d85e147972e6542a883bc93c0ab4b4ca0dc388003f6d9cff8891225f0e653417f43e9e1b42be001cb39316c508001d316ce4cb939d17873044e276ce480443206600e97dcf40684d125ab732d2d889800226508af972,
0x9256580c5974e3662ce204b3a2d6cf3436050721a0cb3026c9fe90000074d930a823ae55cc09516acd8722ff2ea24a788e40001c4800622364309e0a32158d2cc1211164f59b03622765ecb2d74ce7c8a11722be48044385,
0x1c816c8013c1462a19339972c3786f0009f6475cab9824025c4a8bc40a2ad9b00306c5c8bacf120017dc3bae10e2485a0bf7b24000010064c2d57fd9e1256759cd9c06ec7cdf98992640000525286ce5c383737f24c9aa67,
0x77412000043ac21802e560abe120360710cf3c0bb8de2362c1c213c1462a0856341323a844d982424f59b1201100d943a8a6600781d267b2d65ce9b205fa37dc3bde0be5ca7a06426810c005a72649fad2da61bee706f800,
0x82a1905e0bd2f85f45f0b38570b064c0a84e3706e0003826d9fd3ee7f6344580006e883c4a2e90e2001c98451662c85a83f4d025e7cb7610ece5191681f4190e09b67f4fb9fd8d108a0020ac342fa1900039872a3a455920,
0x1484e0b4155a2eb5c1bab74fc820388001f47a0324342f8ce53f42c10e364af28b0e2000e98710d819c228b01b8cd84a89907edc45d2e92e6681ea8942d13cd8e0fa672190bc8450009a4b90973f6dd843b394645a07d39d,
0x437570e84a7aba05591a7e06e1140003f12e254fdb362400d8438d915655456037074f559ccda12421c000fa3d0818be0d90012d8d11deab8742aea406980dd173391b221c003967262cc590b507e9a04bb369f20d890071,
0x825a020800090114500a10e21542cafeac2180315602367ed04d5f4d21b19b38523f834228000d6180313760e2000765610c018ab055f08b57ada9560aa1645807110e2c4b90b8a1acd84a0993f73d4904416078365b1a2,
0xa12120438371621200050815e4f46c8001622504bbcf604de4521150c839e1441e35e2c4003232ab575e755c174310f4d081620013f33926421c001350901c5e793d15eadc24000b3c626ced9c0e20025b4b845c1200038e,
0x6604f43256356f588e45de2fb0d60e0cf082002cf12ab3b67139271044370f91ec56e7d9710265ca42d61b581ee378004b694e86c6e0004fc8200b02256f2e25b1c82358de598b10000dc1d27e4100581127310e000ab37d,
0x2745bdcf0430001281804324a1fd0210a274116b785c0d53ddc90445fcbac900c116a0dab7564baf5b6ecddbbba1043585508200145041abd6d42c0d90f0120500a110c0fdbd0879d6c8caa915abaf3aae0ba162379e7b02,
0x4f4ce4358009e0114228001462a1933d474430c2400008a2659b5164d65c8f151012e114003849e348c4ab36a2c5d422800466bad9b0440013a8210530a0c401bceb61cbe4501680693c5dd48f1322251d3bd26427948330,
0x4669ac3fc952b0ee8db8ab0d60028393a5245b4358000d73a82185301122949024086000360520d621c3f8a0142dd8358009e011428044146428bb88b66ce1d35d283c5038c20917d2f9c658870001202287f7745a269232,
0x4d6788ac0972e4e128989e1ce002750420a61411f31006f3ad8706814037c0413a4bc8124788b078e1e8a8912e45d5983d213c3900048a9124d06f8000f01806c8de0001ac2183647cc3c2806b000170350d95d614d9b06b,
0x62141c1b93a9d637c738001c81b02904524a1fd0210a7742931932306e0e9908870a08f98616b4f523d9809277c5d460d252e60fc4aa6b2b021c003b6606ebcb90870013c0438450a02a1ea0c31ce2544cb8408a0019b387,
0x2f6a7dd693d1d80001b3069e40e8502fb64616520a7a6723b000168068eea79e27140002750420f014c2831006f3ac6f8a0274810ad08700037835e2210e170350581b2bac283361ce8cd3587f92a561dd1b71561ac00042,
0x77a0f8003391229e9dee222dc120aa6392f842c000a4212424000ec200cd81b3069e40e850323c4eefa799710785d53d3c16352bc540ec0002544db85200000763366062544c83a70aefa799710780cddea656724a13d133,
0xc82a1ef5442e46aa8783e000f05ed1720c80003203660c42c1f0a3148424f5bbe1320f8003ba1f589c1f03e000cd98189977c4247d03e672245de8b52e25b9e9cf538e4f42a13067e1900003c9ea1501f0482321904896f,
0x5aefb0d92223ec3322ec468268fc2400066d8344a864c724f0246225ae3b00017c359009fc1b60c80001f07f408ee8521682138c9df3231320e99b30606c0f8000ec12ede5c283e200cd9bf1ffc34244d58a477589ddf0bf,
0x900019b0364d6cc0ac092156ef8760009b4248943be6fa37055977161054be1ab3590adfd432340611e160d160000221770903b19b2340900004a88b0c842b1c8ec0003b11a0951321927ae39a500d09e0a30906d8c240e,
0x2e4f05700a807c003112d73e527259cb52021200004807c17175d086eede59b13d14825c1b490400ee9830060242253f6450780f8000530904943fa04214ee852168c64c8c1b83a4fcc84580a11d82544c83f77c5cc60d25,
0x4f4114000450881702200034639c2e0e4087888218009d53c0578d90d81fc9e85c214ed987baf2e41200006b10e1b02903e0f01803d2eba10de59b13d14825c1b490400ee9834f200c0483fb464fc4d81e49314a08c2439d,
0x34d3b0280a26213ac1b83e0012224700807c000385ed0764902099105f3281803e08621c3383b000378240530a010c360520881fd023ba1485a31932306e0e99084512a2657583f77c170b98c147d4953d043000cd876036,
0x12899d9232e26a0f247845000808e748227610dea0ac2a01711f3b3648269df4f12f2c853d0440002884b1fc7082742180091cebc928064052085bda476c172d1a97b449f0ff12b708db897058536104004d007c1e43c05b,
0x4c84cc942730d6001deb2e1545b9d807f000c8cfe0374f41ac000452761207c0364f80740caa208a001be89d3f8251e032e1545b9d3048000114510f86467f0db83806c8f81d0aa4cb32dde8dc2501140037d13ac88fe194,
0xc7384531045000110513233f80dc1d09d4cb1dddf128154ef4220007a82b1e0b1a154ef84e89a328c902200007c1d4361a60a4104298500884943583847cc842e09d08ade9be89607c0007c3240fe251919fc0d60dc1d007,
0x2761103c045144c8cfe03707427463265486ef82989b154c91de8362509f23c12f08a001ea0ac7836902289c18cc8ced0532a18e4be1ab358988c31b6a930acb9845000c88ca3244ce268983be4f82aad15a372614ca84ec,
0x13ac88fe0381442519206b77acb89d8070785b8b7be59101b03b3a5763240300a529b90e498590d6000558aa6341fc003223f86501b89464899ddeb2e1540f0b73be26b8811722d69a77a6806c0ece94758600d6001011ce,
0xb82504e32306e99194b7642e4cc1b28f4f8064240006447f0ca094648ef5970aa2deefa8e09a1594504a00010e27191837074995971281b87da5cca843621c003223f862cca0375aec90fb4b945c8b4ef34d10e0003fbbe
]
private def c216_24 : List Nat := [
0x994429dd43d0605a01f31908a1e43a86f9a12218685900e4e81b4ec0883e01d80008a494c186b0f014c280481443e050b233f80e0d183a13a1d9df376154ca5de8075ae994fb1289732a10d8450013b03607610e4ec03848,
0x13c5c203c120cb8228007c0231920383287544683a65c249b6cf1c5614832af32f6394e19b27cc110001cb9e01d43612659d2394b93c9053eddb5a411814ad1da24f87f895b846e24b82c29b07c0001d9260fc20042e2f,
0x96234470c6646bc59205206e0e81b23e6eccb93e4cb0ca03807a9b0880024ea653be774944a86c23ec32800672650fe324119209ef13c08a1201e16f91eefc38890722e082804b000cb8c4890536a6247b8201414025848,
0xb9dece2b180e483580065c241c10509f6e489e62a18123dee92e254b9939271b4608ed127c4f6098328009e8ef0290b36db3edc8b922785e46048f7b24b89559eb3b6713927101808f135a3b449f13d82609600022126,
0x91f575c892aab89c811ab794e770f32cf0ca0027a3bc0a42e459b6d9f73d9c93912798aaaf0c091f575e492a29357139271046adcebca70387710c2a0598798328007c16904604b08a196ce16f0d76784859d704e442804b,
0x74ce6a7d9c61804f24794925c9f2d15a350ea9400ab796c194a7c1aa766bc428006a52e0a71f123d1383280065c194464822781bc1a33708a1202400057923cc486f000194228907055c8285719f73d9c95702798aaaf0b4,
0x672651e50370964982459c0785be78895b3d675c88520a0e08484f45c02302400077eb9d70da42f821c648ca1289f09729b5300684a800b4568c4a1ab4c50c0c2094000e49730c085a2500040a818700438007793d05c852,
0x432d91b191e1feb342200021c4a0044b1bdc8990cabf6aa7744c800c5749cd91821cafb1f697b1ad3d21098d12e001974419e227425cfb0a18add72e71661ac0013c5a43085b48f6f6b9c358ae30a5f20c9af3654e825800,
0xd49c8d3a392de30dec8480013edc90a318430c5dd1e144235f03ca1182d1ec8480013b0362ce0885a02408d11cef05cba673557aaed5c0d6249b64f170992ead8520680cead31f6195666589724c9f04ca7194e07c0d218,
0xd6001d4048b3c1ac281fd0982884c08d7041a8d3a3918430ddabc916e1200036c9f6e48490a3184ce9e551e06e0e1938b41beaed5d3910469caced9c0d600024050346c40fe84c54c0dc5109811a6f46fb82794aec11817,
0xd62684b38470427435800904efc5b09a000a8715896a4f440d92d216d4e8d786b000db27db9227828e7b06b7942344709d320ef04b0b97ba25d9232f88212c258000705ec5748f12e000600b477e2304b3c97b22e4514fc,
0x64e302aec8fab8524951894e49c5e482312c4b550aa024cade53a183cc7716604b00012c280a10d628c9c1689047f1918960860ddc23dbc569945cd2c2654b54da981ac374a24107522a821800130235c10a1000ef05cb9a,
0x36ef089e0a324d6745cd9c7341bc4731f4fc4393892d5300893903647c9f2658ad01d2da53ad121a8648f3620960019d3ca070c7cbc86f0de001c23821241ac0036c9f6e48e33669f82489e0a3b3b5785cb3a7947f2ce038,
0x88000179ce87a8081813b07c1e43c624088120362ce087678258a213023450be0708ce8285a41180dc1c4fb724c9d5d93c1464a9e50c0168f75c8ae6b3b68ece5a24e49c66582326875c218000961402906b12d20950ae0,
0x5648341c1a159f2e0f71df3ead7c378007513b0610ba188219ed84b000ce8fe0372d13adc704814e2a05aa3b1f2110461c0386f599b4072e4610c6421090001e63ca17c3005a3d9118f805d84438070ea40480014e6991af,
0x1641108ada425d68d3e5a216a001eb8b672a2c08ada40de2c000532a9952c678b0000f82d206f10c29c220b6164f6c5780038070ea40a7000cb81d441ac6c8e78d62aba4c89755c0de969ca93c0de002d1da24f932c049c8,
0x10ce11eebdb2789684bda3b4532e5c4b64a21bc0002203c08ca63d91682d9d7395b4d68ed2da24f02c0003cd1785305793d1882c04338416a4f05b0443814c45bda425c9693e5a3b442bc00336a820d8c0b2416e001cad10,
0x8422dc0023b7942fc600b47b22d4000a32d03d19208c15e001c705b2ac37c4413a7942fc600b47b21bc00048b4e238378a31484e0b40aa646c91ec83742695c2400071c8eeaf05b79812c360af1524ec5d8b97c16905806f,
0x7c007812da44b568ed127c4f60985a8009d65586f86f00001c268174e41200004811ace81b83815ee38378b51182219b32e0882a45fbcb0880005b8a8794f80538b41761102200022ef885a0bb2e4110e01c3a7501cc3984,
0x703040180e65800c0017457e02026a0c07b2d968aca210304003242d9576ae0b7000cd9f017516a0019d0370701203786c0e28ec5abca17e1c40008c1101c59b4f108a0d0fe0710008ede50c02f2f367893b1764a939271,
0x3a9f0608002762ec018482782dc00036068c905300007a1201c27e21ccb10400e162722f95debe05f2f88a6090000f91f66bf2a10a1103b8b2858800090c92aed5c163696d32a041005811273090001cada3b4532c568b7,
0xbb3592dd830bb77742259eb3b670240a32705a0558f415ee55405a41180e01b06a0b15799d257182e12788860073b00180071d5782d871b4e234470924773c5e604b0d8e10430a666d6905bbcd1783040184827812000009,
0x1802d1ec84b000f785dd2b0a212000156116cd81b0442402194225e0de0dd9d25711ae10ca844000739b64fb1124f130b2f11a0e99d0df64e97a47844000a01c71201473ec218000861f8901910e13c2eba8466a129c9078,
0x56f5b4f39f569877ceeada1b20019d0b71133c4ba9790e2f7c540b7000cbc2c13c1501c45d8bc40af608a8b40a3516071883646c1fe8b7000f81ef0bf0e20007cbe21762f1ec3e4168160001ce6d82284498e6d2454240bf,
0x1b60019783aac6972b10d92782a06d8bb178815ec1151682daa69c237d526039b21c306c6c8007c0f849e8a916d8555bbd83ce7d4a634c5ba77c6d8001b22ecb91751793c5ec257169695d75a61b20006dbe2ade4f6b7615,
0x93a0c4000b572a3a4ba8081820c404000b4768860ccb93a5d0ef9dd3b81340bb616beb708d0b5000cd81b25e16f69c468d9b3c226cecf1709670ba8861b62a05a93d1538555b8f03ce991abb1f3ea218003e227a2a55b8f3,
0x24175d42335ac821ad208b1153c5c20082780c6d1036b46a1c0f01d3ac020000c107a0c6d38b50705ed32a0802c2decf59db396b458831000cb8b8bd87b22a45b8003ac5ac115a55416985a8006746501e1d603ca1e658ad,
0x6ec7c8a8901762f0248487b05bc4300074c6ddd497211a28461be0c502a5973d82dc12c0039a2e40f5d487111af0a7a173088000610c37440f4004ec3fa22c468a14741a818800094e48f08300876d42ddb6b6e1103604b,
0xad5726b5d53ad812c0008d08ace82280066d2081b13c146112cbd9609621846cf463e0ea4332f25185035be05c04f539822536a600d12d1635d803deec2a79dabb56586458220003ec7ca54210432d2458800674e1dc1071,
0xaed5a0fb24ead212dd70c016973a92a56b9e936aaac94323ddac086000a32b2d8bacd632b4569096e68518a42d02a9e1bae8d44ec60149b9d4945ba56b9e52093d558da85525219074b0a539d91eed601b23e9961ac005c8,
0x1b50b86c80030c6360bc2136436c005251ca2d92695c2d4b26aa8f7432d606c80061932ebb00918255d4c0b5000f0c5493b4ca2181b17b47c2de6592893a77ceea106beb10ec0860013d0b583a530cbd8a565b1649eb358c,
0x2f74945bad2b3c4a2ce8b5b38020004f4074cbc940b52ea364108224e63640029b5300700d565b1759ac6568ad212c6cd760124ec03ce1bdd855575293ceb0c6c8003ec2c49ee2b9c29386c8c01b74b5f6ad216c63e091b8
]
private def c216_25 : List Nat := [
0x9a0029c9af31103a0f0871941100004432214c281ce0620c4001e108616c3780700213533844000022ad9910a6140179ce06156aac8310d81482208b1153c5c25c708ac7d5a2f3b9a1aedad97b6d65adb8862792186c836,
0x4bc99c04ab7c2a1ac4312011175d9aa05bb279c8addb0897745a5450a2622ef453086001b4bc022a2d024086000cb939888282f00358009043e4900887c4cd45d9751785c9f24f11682259704438070e9d40735e61cc2417,
0x66cce81b04006e0c43604332214c2802f39ce1dc111509a2430a1b70e200c0004d0901c45a0bb780134003a636e5c850bde77ecb8b784d000e681e9727521c422000094e48f08431b01349e0a80e22ecba8bc9e323c44935,
0x37dcdd970ab6597425e530134004ea0d819c3b4d97022319b008086000901914d8100001ce0e22ecb920274ae6acc12127b65d4ba95b2c05009a66062001c93a63225c8b73bf01000001880b30484384f00f00204608e,
0xe98b73c05c22a5684ec0d022d921d1098b9cbe4017de6c42200066c0743606a70c074003a60106dc5c32e782f81ef3bf27828c9ec3db30484268670ecba022298b2e942cb5eec2aadcf9ad7972074efac5698af88181d,
0xf81e08a487a912cc121b2e976cb04d000a6d4c14408e002750670ecc1a7916e118e8d9b13d1530f4b929711362c78d8c2f954ccf99d32f0e8220000861e0298507520744632f0881b0350479d88e4458a33a30f57701d,
0xa527cd628860010f57662b0d6001193702d02241ebc409a0019b3e036ef06320a41522401e8891e25f0be9ab803504d8984830130004eb9d81a06f80704605d3959cb3aa589a49209a230459d10990f57617c3586ba02007,
0xab756aac81db3c1103606d0d413e754ec0d08e51d05011628ce8c3d5dc074003a60881e0298507522e0238070ce1d82608c63e240268866481acb40440016609088911765de24f5b2c4f01e25e4ba4a54b47904c07af7615,
0x7954106004d000cd86c0717345c8220009d41e2758441181302c86f2acea00088b4d880a1e8af7941405d8c02f22d1ecabbb3c01c038005f2e6cb404c000cd86c0717362ecba8590de559012bbb304852f597b2c11000392,
0x3e72e62b2530620014da98922070340004e0e4400d8516899b0aab7683618241f35aea60e00a72c25825cd4483a94cbe9b18ac134000441193c83c2322d0e39cd0530a01349088b1153d41e1798cf4705d04774453022000,
0x52d1e41282603f7bb0ad293e6b140080000299894a968f20300080087af28600b47b2e444806b0900019b0710622ecba9720f0809e1a9eb304849e2d2b2f65826ce117e120e01c3a8901cbe9853183820b9b10d097b0adee,
0x70ae8c1b12b27a9f00e80066c6dc1b07a0a68c40e800404f305c807000ce81b83803a01c360670ec112da8590036dc57db60020001888c9e41e18f848b304844588ab2f3d6cb03c2f2cbc24be30029b02850f08e9792e929,
0x786ab4eca53a52b25642c321e120005c7ad212c2200066c0d8b94f25c014c18800724074518a4788f0c490430f014c283a93fa2b0360767c0ad55b08b03a001cd86c0ce1d9d3007242a300e88a78af10591735a41e829cf4,
0x92000261d107422d2a8420840027507f0ce1200039b71c1b033876ab6e6aad007ab248546565b1759ac656806222c4504470a1e029cf50913d0bdd25172b49e18310000e8b9c677445314d84704a0700fba41d04f89e8a9,
0xf0140fe831000074188a31484e0b40f4154f0c9d8480f0108360670ec8f54639156c8caad853116996ad3a4ab212636a940740899729b2d44a00f94daed494fb0b149c934ae2c9aaa3dd0cb5806d1d66581d0000500e296,
0x722719b68aa786228548a747b88c258001762f1e1d255a4120003857033c81b33646c4f54aa9724e10c004ea7500c43c4fc38d3ac623c30742ed2aae0062001c93a90621b1d31b7174f144908a086f321ee3c146108004ea,
0xa4ae90bd971026530a0a730260014c0490deab65c8133e7854098003b294d612c859241c378009c229f1593b58efad32d483630606b8d67db4b47141b1802d0a48b72d555525215492b0a280f70d6001e643dc78b4826800,
0x144ae0fe81d000e9c3606774aa5d4aba327c04c000700800bce75840600044688e03b6d42a8590840c4360760861e18f8485c012eadd5aab204c518a4b6eadadb001000136cc12111622acbcf5b2c1ac9e8a97864f1695aa,
0x8166c43800057eaf8fb1089761ac005789727d8268004a0adef74a7af0afc7d84b0000d01e27c03c31d2c0430008c9b8168120f281eb2e7885b84a842000b81e288c13ac7d9d040000e49c88c61542d1e50310007442ccec,
0x21d2802302e978b74920d6a580e1d90e12ed5c9080e2b2921070000adef72bf10e0015fdee04724a5c0f7aaab3c388710009f00f4920d67665db5f2103dd6511059e1c4438702b6702028700005f4ae95e82c1c400457,
0x782c90460170001c046324abb5704413c09a7784387104605cfb2429252ed4b01c210b540b800788bc8972623586ad3e184860220000870e29400b99c33067957871000f049e04d3bc7cc3855c01b575a590f42c8bd69870,
0x7942e4603a20e00014da980349f01b0420e0234473242d0f31692f24c46b0d59848601080033a06e1a053179118f7838000080ce81ba320d00d02100011a239bb040000ea5d30471721005108d6746501b842abc05c51968,
0x1204aaae51352c510df84d3bc21c1186b3b32ec840f7594b3d21023000f05df93c2541354b1de3e61c5a5d5dab812c438239241ac0e1d99764207baca59e441b02b997d184cc84b00043d0b22f5a61c4000406748c8b439a,
0x4304096a801001276539de432d8c3580079801d692f22f86b0d5c2ba626c4038006740dc1c04b0d623192168794524600b42f2e9011823000f05ef0a32923005a17974808c358005c0c7c4604b00028a7a84b118c928755d,
0x10566c9159a0060049307e1000bce720287a0c09d8130f21e00e86c0ce1d967031ab614c2855aab205c21070abd6d41188d11c2757004b00e4e0b41556489941d03602c9f14b12f0353d59717ba4a2e68986b3ec7ca5435f,
0x6d059c330070012214a87603ace81b83860c0f0333680ea1b1c90682820740008d11c71abebc315204dc03040cc074004f09f64989e48e02e001c70f21462909c4fb50004c01007000128151910060001758ab3e0e41d881,
0x743a86c0b8cf59f82307190f23b0a2d0ee8406279ea22e721cd0540019d0c62c627899b6d4c89f4489369b33d4198230013e9b436527623c406465505a00e8009ee488038550b2e46ef81d27a009d3a6c5061d83a857,
0x9f024c94b6d046000b7140732e58a08bc4deec41d80003c7fa49839000ce8118c6920a7cb183605e2799c30377ac5c4d9719ea08c004fa6d04ec1702f06e0e13346f030050182750620019d2642500bc0029d53ea180602e,
0x7742031396377c0c49827c5380edc9972178e74118002805064883b0013e672172178e7418800674318b189e266db53e89101807ddea8250a50015000055888d10310ea1b02e33d0460dc1c266920c198503c072a700c03b,
0x13eef884bba0638893326704c078984936ce0c047b320620014164304c0c43630e9140d41880067ac2a7a8311160c40027e4c988b0da7f67a0d43630d054002440670461640e8750d8170e9b3d67e0a81b838c86c2b23968,
0xda04782f6640e01846f0840000ea820b808015038c873c8b409f720ef8a039375a2f01d80050c171428310eac35da0369e427ddf1091762f1e1bad16ce8b1126703e4c24536706023d9903100082015037070c1a7903c,
0x9f2ed1e19300d99014792b0620005d8bc786eb45b0420000c41de2208417025037070999834f204c0600a03c13eef8258757692285e03075a9d8a0831000db494bbd28324d3b0300960019d26405e821c08754f4c341b04a
]
private def c216_26 : List Nat := [
0x13eef81180002e01eb0d9a0c5582cdd5f99408c9313d004024188670ab1ad412812d00801305c7200ab0730d7680e01acf213eef9b68bbc84f0dde8b600e0001885903aa081d85c040a1415038c873c8b409f720ef821142,
0x1f826c188000943f31109b4c8ce0998369201280033f2669913e96804a4d93f4ee276015e1ba14000f45e0c073e4fc1dd2ba50348db42e7d838c2500035a6ae1983b0013bcb18361002713e2026ec7f89d8599180c40008e,
0xacd632b400d7341109f3387462021e80d0001647e46f26c4ef0f20201a976cc596b2e0340003d7344f8b9044746e90548f135a5f4d597c077092008be30835a18844000ce81888e13e08e6504a100809dd13b1465a32363e,
0xe0002d2130b469f2d107e000f0d7693c07a727103e532c4d8380006f2ddc4784b0013ba3789b26c4ec02e3e404e849e03d2422f0a63ab16c5b9e139a13065a88a6f09400011bbe78966c9108c27828ecd29552f5940a58b,
0x11e4edb5bc31783001eb9fb4c4fed38817ca26c380001685b9ce39db4c4fc5e5a710226c983254f8208d58e3382fb04400085d06cc08820018f99c03d2b00ec4080077a23db58bc180530380a97541fb1f33807a560be83b,
0x756eb06187000064cb40890942021ebbab3648acd295746668250000941c02500024332a1ed9bb34e69d196e1120003859b2442384659ac7ca554b93c07a6680a3a31522fdd0be52984db0f07000012eb0d60abe221de870,
0x9dec1a4830a13e0f2c500d0941647e46f1364ec02e3e4044f051880b304859c597b2c9980da97b3468acd9ff2fa6acbe0701685b85b41b3622245e3b14de078a0a9c0ae6c324c091303420180d0010b9e11841314d044800,
0x6c0f58330a07428048bbd1685b9ce39d27e2f01d88258e2240004a06e0e185647c8a0e67a8984f826d5d9ffc34294be9ab17ee74411720b20019d1334fa0940f9364f33d41a04a0008c99d2642660c4004ed0636941b838,
0x674ce2c5d680705cac63060882fc4417d30a6220804400020aa29c0110002653ba67e2027816309627c2e3be06216444da5070c1985647111915de88f123846941ab2f9061fc3f91a01640033a2669f41502503e4ed3cbc3,
0xb3648acd01307c2240009c13a1105187f788164003ba77966c5cd9a74a110000441462909c1680fecfd19031788ce8b189d0620002cd9b2456694ab9a52f5949f3a31530f5e1bc0100484478932c6cfc18b3211c232c5566,
0x2605800016b364884759a674a5c2481306f0f53312102c002653ba096ef82e01606e0e120a6660d2404d83c072dfb22a9c2520580033a4c84ce4829f06c0bc0b27c606ef4ff1719260580016310080a1e8596740e192622,
0xa8d8e4db1c52f90860bbfc1a0058003c37420f45b0c077af944789b366ce00b0009101399e80d0ea0c44489f02c28c5207f7880340001610080a1ebba08966c910a208b668098160013c02a016b2d88acbd9b245662cd43d,
0x7ca26c1c8006744cd3ea7e04a0c4003a7525911d0139ac366810026ac166d3ed5f77c4fed2838b4cc19855a702d924188b973a5318c555338660e92b002c001e1ba107a301f289b6706f01880002d9005c88f130ef57e8b6,
0x1120e4005a72676994883b0000e45d88108826c1e83b072000be985a502400003b64b51e941c51a4fb2170e30760031f6391365f4d69ab088110000c0168eb444800a8d0ba0d9b619aff022000786e857683d1783009f881,
0x402040033ac220e321890a514d98330a0665f0d58c9c8b06c683f97f826022000740ed0210420000e6360162d0058000541f91bc4d8366700e40029302c0c6d283860cc2a3783b07366ecd39a7465b80b000096ef848039,
0x2e2ef41500006e0e1333066140981e48ac8a1d67a89b130ce30d08100028c3fbc40fe0002259b11d6699d39a7460e18330a2dc1100004b77c1704484208969c40da507190ed33066140cdce6452dc245de8440000c415294,
0x77a110004f27034901c03606423c49b3a61b9118233277c2442b83a2f73cc1500067a58c4f8160fe1102a02ab3623acd33a74ae8c1c3066145b80b000096efb1105c102ce81527a0400d933338606c341d09b0eacca7a88f,
0x61a0da7909f77c1fc448bb084f0f1113c4ce1101bc8904009954c8a3920c0bb3e566426c47b7e01a0019d27a0880001509f0880e711030064cc8478c5136261bf057c92ce93d02a00191235a920605a013332740a7447940,
0x7ee1500064408426f1f33816c0d1decf3c841500004211eef57e8b6a8c6d8e29b97ee1080036b7a3900600ba7ca1080027e4fa4f01ae3e4f04c0150000700c93e8160000349313d0080267801609c13dd3d9ab360a8353b4,
0x27ac74100260b8059da30d9e40d44fe4477c13c5e30a7625c8278009da19c2ac8824c4f40200974f1ad49293b345a010026b36e809ce0e27e05a7909f77c0aad283707615018035664ce04789b77abf45b546c726d8dc97e,
0xf56ead55901a148e58570c401c0000d0a81fc278550ad3c0e592610013a4743d0824f006800b3648acd0570cf3c04020287a0f83f800910e9c9e857001328279261012221ebba0ce1383a8a308213c004f00cf22235a92,
0x545a17c23203a00015232c9a4edd0b9f1800a8003125f07c326b3827626de18ed0540023596863ae809c8500e60767d60f5504ec0108f526ef40600b16c05a7789f9fb92c1563e1316941b8900fc0ed8704206b1bc06800,
0x6640c0278009f4da09d92953b2359580c0840019d02a0a068d891370604ed993c30e023c5b0b468a0ec003686da244150003e93bdc0038126ceb2589103a0000ec6b01a5a0549399f4140068000ce074298502c41384fbbe,
0xc92c141c89118a26c4c338664de8321ff01a0013538c2762601cb320600e40033a4c8c4899830064cca4688f276ef5e18b6168d14210006da0a99d0370709982102a0000ec1b838c929982105009ee35bf8910760004c0df,
0x60e9a3796e2761c01c8005f40d51446f2760ec004fa722da09dddf0cc59815000994034402027744ec519688d81542d05b03a27f1f02a1361407e38d0642702264901a00006855c441682d81d13eef81d82a0a013821038,
0x9f6db0518ea03a0027680db3648acd03b03a15433b9b51a4e0068000720744009f11c2319d63e07028d693057780a85138c03a0002985b1e40ec0001d13e2384633ac7cce01b83860a0a82838c07616b2483913013d9904e,
0x7e002654f70b874c1d89377ad9c5908a774d981f968130c912d8322e0cb81d8006db3f448bbd6ce2d8590aa7873db2008b0760c9974f52e20ec0032f2e05c52dcf506a0c1c406c73a0e49612b4f60ec0047e8fa5301c800,
0x9eacc8e683f000ce81fcca9ee0ec2e09f04674db689177ad9c5b0aa136f0c9de400a80c01904406a158360668fca509603b0004c099a780cc00149480710500982720ac001974f52e21500059b11a102cd36d114e49c70d8,
0x536a58a087e0006fc0527507e0001dda506e8c8b439071d3dacd05cb36074480449fa0fc4587377abf45b0b20a8f0f1c8352fc2a7109590d9031ce5a7b4c0ec0008f9a6cc9e19520e60004988a6ce110003386ce0d41a08f,
0x18469417e818fddfe0e319906c408006749904893177a1501833201666d33a630124ec0ce15786a9cf993c284cb4ba80b00002c1128b0160027bb912442353633a0040dc1c07e0180fe490302693d42a03c2531e43f800,
0x12334d996110614a27a97c2f2fe1fcd451cc02c003bd0a8d9c5a0aa060cc89626310369c98da6124008132a90d86884ac7d078cbc9817850b2a4a021e72d2b8ba8950005040f28512a0030aa1f95526cef892000ecb0b889,
0xb341705b59b0893ef1ce2287ac90ac97f7e86c4d954e12a001b636d9fa1feb0d9a0b9582cdd5f9958884a80b0700c99d09177a15005800130cc84acd340422d9c1cd12a001deb6715422ddd09500002ed28371209984a88f
]
private def c216_27 : List Nat := [
0x45230e89a1f13c146958a000070cb09bb7fb128c389e000111b3a0287aee89dae617766c9114272ce56cd2f27b69b03f0960040300509e06c0c82f32e5305c03630e08800197a772e073cdfc929e8ce93f13113c001c9399,
0xb365a1dd03b0000ec0589f1273e04a8b41541102e06a9ee4899a87e004030052980bc506d10368f368d3bda40745ba7a49211a4d19d058140786cc202176294a717da81030dd80b00149e9518114a001921d62424ef0abe5,
0x9eee44910b4154cd43f4f6014a602209f63e2883fda425d68d3e5a20140002c14e2fb502061bb0fe00293d2a3601600036c6da1fc220005cc509cb3957262cc553ba9ed66c9126c5e56683f1cf07e0fc004fd72427ecd324,
0x7888ca35bc113ece83608a080dc5bb460076001cd83d0d8f0de20a959c27c49bc1114dc5bb3ba12c2359d50006e0e1190ef2deb85739ac35698a180d21a7031fa40b19e02c0000b24c200632026740dc1c03b1760fc2e06a,
0x114ce01b1f065e1111916f07829dce3092dc1100033a07e0cc2261b14f23e43132088000ff9ac356254c04183086da048a7001001febf61a6254001803150743f80090f24c990440003557d83a07e001d480b1464e0b40ac,
0x19e000273b729498d3381b03385864800752de0588b509cc424503763e4d1330b10006dc044606642d4000302eccc980c601620001dd9ab37329df09f126ef4220a32d08ca35b3a0d8276ee48245622854000272ee836080,
0x76aa9cbb17eb1cede9c58fb9c612e7c4c89a89c6d800a50610c33e97cf03c658da0007fcd617ea70610db4091b20027a1e22e00e8d63c2a4a2545e98a192c1c679ab83a6c46640930833a128cf000edca52634ce06c0caa7,
0x8c4f023000664c24961ff1246b0d593d836988d89848123780059102b64aaa99c330679578dc000ce9325cd26433d2d9312e00e9990981b46b04a98a1b61b0d5b0783a68aee1b1279024c226227b856f722959033c00310,
0x78a27c7100067408c46af3b546dc4ebc109cce0bb3101c20026562277cee84f893100229deb38b1a0d9978b1ac3582af8cfb200dd8f8902de0f1330dc1121b06f16e08c7fcd61ab2f82560d9b119902611184162001c3c82,
0x1c86b0d597c8046c60c41d1ac3940052a58f4b8c241819a390002758fc0100482103cb5cfb1f293877a54910478b1571b581ee38c0029a9126fc0e0262969d5da83028ca90710df65c370be9882bb059f43e71c03800031f,
0xa863940008f126cc9e20305a438846b871be1b1d30b81c86b0d597c8046c60c41d1ac3980029a1beed67a946566a92c8d92aaa670cc1a487237c000e00d86ddd308d17411c5c3877834528513c5d05bd9789f1c60c197098,
0x174e98271a3460c90700001c36401b8381ca49840202276380361b759c235e0b87278134f99de96621d17d5c69757443800535224701bf03852c49a751c40c06f8e0000ce0730e01ca1b2cb3a6b2e2e2cc43d14a988d6184,
0x1a0336180d0000c90401214cc1247308f324cc84303010c00197d0e0785ba78b324eb1f87700903cb5cf949c3bc846604c13a83980029a9126fc0e0262969d5dad9f0602e05e8df74c22ad03c9b423940033a11abcc453bc,
0x58e30cd95508470c0698e7000b85ecae71866b0d5a62a9d0c29d0d2196fc8680007884f061886b2d65ecc43d1a06b0d597d4c439a180d2144fca060ce10c002975271a060a788d00006b0d5a62aa10c0698e6000b1e97527,
0x16366c9159a75221c460e0b200dc1c31f11a394363a608e2e0430931144b997c3d6480f0739264f83a0d61ab4c50c0c208700149cd9180302fa2181c01d00006816f2dcc24739ac3565f531430836348d8c0b1ce00179527,
0x166c9159a534e916914b783224460376488c05400015157ada887146292db968786f12db09f6480e11f1a36741b04e8e059d66aee59b10e000589ac356988bfd4e8606c4693f41c0002962c7362f98e1c2386034858800,
0x1d427c0c8372f299a7994809eaa67a81f0340c1318ea000ce93d2646200240c9330609dc0c800a1c23c49a397bacc969173061669334f462122acd93440e3a8002021504ee653ba1465a1e0b244ce4c054000548a9ca40e9,
0x1d600075093114f01978b4c2eedc08820170371ee97d30a6209652b7ce9d4e198c8423ac002899eaea305d9a2b366c75000616c4018176664edc478b47802f8003b57642f8600b31d22a0405982423a8b459627365c54000,
0x1502ec558bc404f0c405982424f09cd97b2c2fac80374ccc38ba8eb13f3cc27a891d4edc5f8a8000c7c278eb27a2ff0abb75125d84988a453229e032f03985d3a811262371c397d30a62295c0d7ce70cd88cd31900a2521f,
0x1a2cbcb850d77e22c760001ab1b97d83fc9ccbc4782f12264a3c01f8ea2f8458eab37669d239a164344d61ab4c50c0c20eb000b1e9698681b092118d11a2001be9590c8fae941b61d4001e13c15a45cecd3d1b362f8001a3,
0x1d86b0d5a6286034cc31841a4ce18608b1da3b81d17c65f010478ee000cc8cd88f044cbe86c002e2150b860b83a4ec65a01a9c4f0770003e677a4e0ed0003b01d32f11e6485f0d11165cc753dbb36b4acd0ec000cc98388f,
0x29aa6c79000a58b1cd8c1830c6da0ea9b2e0536870f200024c4513265ef05eb03a07e4f0b8b071db2e914a129383c0004f44b63b8000eb1dc96c4689177acbc1d1714becc8768988c0152ee159c164f09d96b4023ac004f4,
0x60ecbc1d0f00003c07903a65e23c178913242fa3c88b0240887559bb343cc75ba41543ac005aa08ef6c798005eacc983db511f6d997db71d63cad50c311a39a305282b26d9f58f2000f0c9da672d6048791ac4c439aa71b6,
0x7385b8593327451804c0390884b1554919249ec0f06f000c9090a641dc3ac9e8a97864f0780f211e0bc48b32b540e9398120441becd59b0c94ae941b50240014c0497481bd5686f000cbde003a07e5c5990ed65a3c800192,
0x665170180be1d76a9e1bdb2765cdde525b3022ecb8ea9eb39ecdc67b34530238be0003aecd59b774190760eb000de9d21220fc3aecbd987785cc5b3db1d60008a28c3353d40d0348ea3ac004f411a2466562265eef4198b4,
0x2e03ad63be80fe1fc000f71a36a9e1bc112c3e0b80b92f4e6a7a88a5ce6b13154e30c35cd8bf51a200075ac7a5a1fcc33e884670c7c0007485c0758d11a200046c601ee000d61ab4c50c03f8d21a6ffc7580065e23c49891,
0xde3c03f93d1530f45fbc3b304849e5977382f81d3324ea23de01701d6ce1e108d8c029c0900011622895aaa4f83ac0032f11e24c48b320605cf1f88b9ea0d233a7c03f21e3c12817c0005f033074cc8478d1b3566cacbbd,
0xc7f770458eb2564f1550204f20480004a06ace03304a000a3e3c93e14e001993846f429c320a9a514acda86400054c7b88bc7e3a8003327083a9bd0641167fd9c0a70009913d1330131bb0aa2a97727cef87f000048b4596,
0x2f744e929731f40021ebba778382cdad2b343e0000150411e15bdee0492d9b1cb9182461640ea000dc48a121114cba7a82f8cf1e23a81f0940000909f11d3283f968c44ee83208f77a2d1ce0b21d412947a9414e4b0b725f,
0x5181245200009423c4b32e0940019904a146292dbbc37b62e47d3711d422825000b6a382db0fa000dc48a0649ea234bdd251d4000250ea114ee87c08d0940008008d1f03e890a664c83b4750ea000191dd1000003e045cf5,
0x1285208f12c2de7a88a1c03a86a83a094000bd8b716e0002037699496c750006640e8520e024222c450644c89992dcf5b364880a9712f76694b52574852c5200087a38051bba1f0234700006e2484450644cd66c9159a,
0x7a3005a0bf74839acd1ffb3635400504a00300250006740481b03247cce02509f11c26ca9ddc1464004785477a0480004a2d16586a8e0b2f6602500014822c454f52f62ddceba211e2c85d10074966ecd0d5000ee8200a4
]
private def c216_28 : List Nat := [
0x9066fc0c296030001191680de128908e011e260778331aa22a7acf106a3e2cd922b34a302492b4f6354004e86f03e0003871aa354003327040c06a88b1153d48003c2f366c91467a3943ecd047174531d10e0000f059c514,
0x70ecbc4503c9e24040043d648eeacd922b343807d1ac3569887317d8603020d8d236302c7000058f49cd89b27d70c2118d21f4000d61ab4c45f2184041a63e00019270ecbcde8689e24b80c0e83586ad3143030838000481,
0x116206cd922b341254c1020793d4183321240e447826a1c1f85f80065e4a54b47937e0980f5ee58b4a48100068c2403208f77a1505a0811020019c5141802d05f9795b6399df8302b024c94d9b2453d6cd13452c2fc00192,
0xc8152ee12c0604f0492630729da5493d03c878734ae58f4a2171840de001e0b382b04f0d61ab12b06e170cc19c6121226227b2e529a548a2408004f111411823000b6e5a2db3241c00007059824365ecb2662023b45f88a,
0x7080f01a3c2442998960bf0010f45f8a31543d05789b1ecef6ee19215e001dd59b11823acd3c1671451c3ad2180e887d1ac35698a1818417e0018f8d5b6a3805f86f11a245924ca120ef597a661680f0230ed20422845b7d,
0x4beecc9e47b20c4ac1aaa54cc0800a81b56e4447a000782ce06ad9b24423acd5145a43005a179784e89dfd9711f659992660604a67aa96268354000900c8560479aba142d05b41b85cf08668ce308261fe0d500064a7889a,
0x1363d84806411eef45a0540603d040ddc2782d8839093565fa0dc2e19a611fe0d5000b1e9442e30842400102c44e89ce1070793cc1c92b25920c8380014e4c099c838eaa380a1070008c87699b2612b912a1e422d2081000,
0x7e902cd88af000649978339e2c244e83a0941a0970181d06b0d5a628606100c00078228ddd59bb34b49de09c144cea8a0370702d0bcadb77e0c049cf50de000090370701bc4f8afb304846adb72d16d9195b50240006a88c,
0x11a1004ebbc1f42e5691ac356988bfc301a4fd0d8951856afcbe1df3bcd6a59a1fa264700c0006480605788d0811707d2bf3586ad311df3bd0c0690d3308fd1b08cd19c3f47f4510300019d04a1f46b0d597d4c50c0690d3,
0x78228ddd59b11d6699d5145a42d0bcbbc77e28847cf56660c0378000de060519382d0afd922370700d81923e6749f04e3761da77c58b613586ad3117f1fd0c0694b77e856c66c51030001dd59b2456680c03806c8f99d27c,
0x3818887689583632c6640930833a11c2427b2e529a548a21bc000641022600c000024498402b7bdc80a1e93b03027c3788c1363da653ba57e28cb40aa77a64b1c9ac35698a181844f84c1338386740bd622191f6d8c09000,
0x5133d46c8d50013c64793228aa9469000674e1c1bb1f0df66c9159a5a41a1d1145b2f659330ed19a1f8132b7bdd2e5629df57cd308186f000f01d208f17144c668001681f89a2897ca2c40009003024dde8b416d515d11c3,
0x1b235449b2fa1c2d05b3a2a4b888768fa3fe6b0d58951a62420d9b1199024c20ce8470909ecb94a69522886f00096c7918a27b076a842336234e048d30003de833322e43e80059b11b668240d900019047d0e16d49630098,
0x16c0c0193a265f8892f9711da33944e0b3806d6944242fc1bc000ce28a306572d748a441ad8ce0011f65d12b48b2b8670006740dc1c10110366c9159a5a43343f3a216965df2d965125193327c04c3300033806c5d4378d2,
0x4cd3ce300981bc150180ce0008f8660cc000ce81b8381982059c1759e6062cd922b34b49d1597b2c99858bc07484a544a962682040008b118204408003253c5c23c02ea5c4832211980003788a1163306c8646fa23e87054,
0xb48228975a364968873a7c4f72281306f00021c5406c0242ec558bc404f0c405982424f03789f1022383208f7802d05b3a2c443306708b1ec150180320fe0dc812662eaa2679e0b2585644913d0240019c0362ea1fc1b890,
0x1bc40da4b476884392211a11d8faf32644b93c06f001329bc62277a22c4b202774c919913b3465ba65c9d3be7751ab5510e000dbb3811a0d85ab2f1020019d38206e0e0710ef1c11801e1229e2c24340302dcf01df8a9,
0x4352a0ec9f6586b05ab9031500021e8a60b03e27a84f16a0019783c0113804c4f506ac9090a660922489e826534398720a8000ef8498b565e204001920de27c11bbe788f1678b3a2442309e0a10780e1dfa216a24f94b06f,
0x6d5bab68812443844683715024ddfb2f0105be700b5b30486cbd964cc1244913d0120996ba9a3ec3b47335aa54908ddd2b1020021e8583585f6a1d303602d4000a811ecc8180b5b30486cbd964cc4a54b13404d3d70a83c,
0x103692d1da210c24c4508787a4882392e0bc0853c0370703893d8e065ec904682607839d4d081000ef9e23c52442349e0a308ece86083707021827a9a9120980e27c4ea078070304cf3d4de84310c000dbbc16704f0518c3,
0x11e4a5992960604d0134f5c2a0f11521a6b0d5cfb06f000efc438e43566b0be8a8060020be32e131008d8c1883a358438001c69d4b793d85c988c20a800013d4d0264ea0c00432e10e0021e8583585f6a19b0376fc843000,
0x27828d9d3ba0b00dc9117d1509d424944912a596f93e324efc5a8000605f04388f325005f79b1150001dfb2e2dc21c0003c086cbc408000de2044f82377cf11e2b3a2442309e0a306e0e023b3810d66090d97b2c99824887,
0x6e8c89083414eaeca60a70003dc4c51c0de001d33a90762e85c5b50de498402022762d6d25a3b449f06633a06e0e0710a21ec381923ba24411c9701e7892489e0494ea0c040cf50760001189c13abcc6600036ef044e0a2,
0x2e229c4c332a1e5b837800a38de0619220fc1a0248264eb854b70a0a260890faa0878b296621620ad345380017e0609107e0924d0130544ea0c03780007ae88f839a74830037b322dc29c4888d65e4004f83d000cea8e370,
0xa806c03780074540060064000ce01b56eada0f43209111a3dddfd06200cc8b709f65e0f40033a06e21acc121b2f6593306f11e24c94b320c80c09129626809a7ae1507886a541d93ecb0561b57206190003bf1681bc4fb2f,
0xff3cc1b848000ce81ba660c80604f89365e3345a0a7130cca89972030002788182442c5e03a4252a254b1340300018fcf313e190003c127828d693c207a2004e0a26741902c17d0de2d0bcbbf11e24d99cf50600f400530,
0x60a6a4484304c10c004f59e20c057a9a912090130494ea29c002322d01289088b68c489460495289ec0d01e536120000f61360f40003d1762ac5e202786202cc121278b499c3a206c5d6cbd96030120468fa0300002409f,
0x6020440800b3048445d9768d65891266092a60609d62980793e0260fca5a871290fc0010143d774c909d92215610c49b2f37a1a09705e4f60994d07e1a0e902180009e284578ab00029c1e1bd2f23bcc951c790cc857847,
0x90002702c614e001ed88f65e0ccb80d1748c40bd08100068cbf9ab8606c0ddbf40fc000c93ae1802d287048000ce81b83863e122da8e00fc80a1ebba64810c9d92224c2893e0810d029c970430000f0bc8efa38f2270047,
0x34699265c9d4712dc3f0813be775afb6121a3b5aab07074120000406e2dda300810003a9331df02a080124b39737b886ac40fc000523ba2442358fbbc172b48242f23581f9924f48b82049327c14e0c01d31018ecbe65899,
0x12b5cfb1ec6bed848d21f6b829c00139518e6a658495282044c88f9c00e8b98bea4a4f4a60f81e63b04c80065e0e819ce01d63449e8990009901f82265ea6c1781a34a9f00488100080a1e93b0904e0b40aa648e901c032,
0x7a10c24080b304844588a68c48846b1f05e0ca7a8b72f623e92d13172b49e180a0013d07802f51aa304cccb0925a14a08105e002cbd964c829c1803a620cbe6582f0d6a5a3c80903e9f0178009c066c112985364ac12a7c
]
private def c216_29 : List Nat := [
0x5400ec003690b0efcbe8b40de0bc003a6752e48b7087b9156d7092eb9356aac818573110cf99d32eac40c0004f69f0930261a0a680c0009ec140253a90160480000aab6142ad5590255bee085c0d40ec0c5a4b8568ee1da2,
0x14371c0c0430916909703bb4568c250e83586ad31430308060003b57643a4250004f69f01d92604c4f14d51bc5a3007303b000e1c2c3bf2fa2d0378480013ec9e02fb484b81dda2b46e59528c2293470218004f69f096020,
0x191032181c30240004a533364204005301046bce00c87fe1ac0014c4a32e0250007934f0600430009ed3e48124c0081329a9967225b35296e5307f8f57b22d0b723f7904b16521407749e9817d076000d79b088c0ec00382,
0x78c26788302dc229e008759c10c0020287ac909dace2d0ee891012abc156ae992ab8cbc1e5636133c434562060060283929f60bc9e5a425c0eed15a350eb99cb0021842d9d42e75c2ded5b97c3092d8218980941ac408ca,
0x1282ecb93c01682082836910e264be17d0a3064e19af7fa10c003e77d2620c38cb832264003bf1685b8410506d221e955402fa250001843606320b887000e0880898258a80110211402080004c71ce6833850324e0997898,
0xc973ec6313c16e2ba478a0000e128851312e4f04a0009bac1d848960a02dc630820013d19232f0740cd84843000ce81b83863e0484059824210cb40e05f76d409000086156cb992b2ccbd3303c6133c4454826704f00448f,
0x77b32c9f16eb5a038003ba1484884685563eef0c90b9134e98218360642084a09665c0eab1d62140c30d1ccb14f56ead55901c4980246816e990340210080013e5ee2567214c00e01c0027db6d18c4f05b8ae91e29c00050,
0x2d002c0020287a4ed670041464e0b43c16480e01b0324c8038479926e21540200001c2a9de8400ab3ec6a082ab6142ad1a3ab332e4e8ad3be7741d3610fc3fe5b80e000e99d4b92788140991a308e19c031229ce35183aa2,
0x146261cd4cdc44a813312c0160002a86751b1ad8e92201c00010b3801765ecb0ee1e00e8283097245c4babbf0160000580e0160004588a6fadb0468509e83c0108001b0ce1c739a0a0c1cb717277e038003a97241401f80b,
0x460c30bb32476a484bd0ee04200271b690a0c40bb3bf76aec8598120007297ba30016000095a7008202cc12101c64805836064ce04588a9e2df45b88d5e60100032f0176941bb1f07969846b099e2ef41808a2dd20a8313c,
0x99225875b51c010c2804012223498b2f77a224b783f000e4a7db6c6d2308453b54042ec2180070e1004588a9e2df6d4922278a6872a60080001013247740d49148a1ca52c5dbb50800019d0210a13de7d88db540fc00310,
0x7e0009cc6b2d00840033a6196340586c1e06487732f77a5a31125f08802c00021016c41183b7b6a0c1920e0100cc847b2f77a97c5a08a19e02c000040c61a9d40400860fc281a30080002a80e7364e02000007f6401bb1f,
0x114ef598804000ce84893177a2d9e193b4fc0924501606acbdc4044000076ad850ab48faac80bb200dc480430d864997bbd0785bd8496e75c28ddd39c08d88805800c432241f89365eef46e16f11210c004f177c5d4bcbb2,
0x774ef05092c08b1ec18044000ce8474ca016c302e06a07adf4c9384904ce1de8981462005b3bc0160001b0340fe02c00004ac36682e560b3757e6500b0aa19e35a920425a0283ba74020136844b4a0df1084f0680d67a893,
0x67138e659261009f1013ba276b389104d77e269e123f130115ab8304544208f47b5b006822000912ea06104408c1a9c2047244a680e026540a88110154e6054003be6fa5d44c3c208e0001fb8711c1180030e6701a840384,
0x146054361927081101a23208ce1c2387e16c18c90a661042602292c0611ec2200036ef08ba882000f01dface0fc001013bc276b384c04577e2182403024ce9a3dab72224f83180077a11c5b04700008c4717508e26823000,
0xab202c1b838078112cd05cb37329df17908a0d01f9754cc1b1d99927084f051bbd7742d840046136cb8180f4016001c3d182584c5500460018867186c136649c232e77a0c0553ba1003d05dbc327841a3d8450000f71f13c,
0x2d08c80580071d891c9138154039c880a00002ab200413e02c2a8670816682e59b994efa35a920425a02864b774e80400446712004d9300e6ef42a0b6280e20193c34e44ec020000680d67ac8a2681100036c9e356c2855a,
0x64b69c0f0006740e41917b65c5c00f12c262a3d3c01603e0580032f2e25c00f12c262a3c1ca7803e0c13e8390012454a27b03c0780046b043884b4037774ce845a6d122ef45b388786cb89d8320accbc2280010031a7b33a,
0x2e019de1a5b5244ec1a9314fc9f41201e000ce02286c02c28cb43c346593b204d3674259deb2e1545c011cfd1d42280b00077422845b6d9fa1cddeafd16c2c9e1b9c73a2a72015903cce80b066528a3c96016001694485a6,
0x64a0c40033a08cef45b3c32760784f87f6da0d41c8315280780001e08a07800093122db42300077acbc5b0b22e0f0d7dcf42765a01983577422a7e8399132454a06c298e74228002629f93e824072001b509177acbdb38b6,
0x64897c4008a6700280000d0f20102985b0156682e59b3a73280e80b02c0d80f5a506e8c848168068ee832031b4e11ad33bd5fae785906c73801000611a500c5de88f126cca7e97c0e74d0459729f20c4000b65e03e44c159,
0x1c001c938e05e0580039a74c0bc2405001c0026500a0ec1ec3100e63a035a300b014001dd32414627c1ee3e01a0004008b67002c004ed03a14c28052043885876220d4649de80a13e0f5df4f14bf208550152780280032f,
0x912a68350260d09f09700e0013edc938e27957a47d5d25d57240a7b4f8af49300204c0c19aa9aac932eb1cb6ac41281dbd99f82d80b00067138c4006a404b3a4109a7844f0518a201c058280527052242612c0b11ecbe8a8,
0xb3165c07000670f08511299ea9cc1e01e0000581e92f65edfc1e06a9ea1a097016000ce1e13bf782200510a30b0cb8be96f0de058004edc48038499926d81383530e01c0000703d65e0f27888a4050f59213b2d00582930e,
0x1325f4be54080d0645d9b2196809fe88002c000260520d8e49c707e15403c0000ab3648acd00e0ec1ec2030e912a69d404c09252c12026b6a9d53e03003e03ca30161260781e92f1c13ba7a86a078a61398c125299dde596,
0x13c510150013b71200fb6a054518e0c7c27c0780002d56c28052ab4e1e44d590d41fa4113c02a27d9783c2dec241816e91421c0e0995405f4088dc02a0027883c65e0540a800724db1b489f0d4cbc3f03c2dec24b7087,
0x78a5d4178000fc0bc0ab78244a68248264ea0c02a32e010020000829e60bc003689b03142803c02b3cc4f8161702f4bb48a296070120267789d44059f03d682d0bdd153469e016f03c0003f2ce2df4680f000784f0569016,
0xc2a014352a4022370be95da5a0140007e59c5be87a1f8780880292209a788fc97c35d12c028000d0b28112cc208415a68220003701117d4ce44811000c7c4f0610080d4ed5b39760a1228a32a40220bc0a8df512020004f3,
0xb30486cbd96c2a8a418d5b0a156a87d5943f0f16521669a76cfc90358a088003356ce03043a671325f4be051a782790f831000ed443899a805f41100002c2e0bb48a2960701202628d3f1de275ab6142cc121ab565eacd96,
0x81225d404c00a28c563c100a0000f00813ecbc1e00502ade09129a09252c120264eb67c1106ab40ed5b3da11702f4a355b0a0f255255a101565ee8dc1525f4c2b1ba57034e19b18040140007e0d05bcb702228cb3901080,
0x20113a876a078560080001d8293400d93c5cb2ce11480811000912ea1da8151702f4bb4f59142280e02404c809e4a7559d686cfda003c0002638e0a403c004f3114ef192168010000028620be175c380500003c3b07b
]
private def c216_30 : List Nat := [
0xd159173ae1276b3aaecb6ac65f035d5c0955884081829e19407800912ea00f0152960d54d324244229be8310013cc4520287ac909d83503c1d8293400d8c27134fb38cb38010b61d0b84be06b10a08800489751228a581e,
0xb341882fd60b373b6af89003b56c29852ab40feac89f086014000080f78900400007acbc1e00801e5a070324b6a228264f10ec0200000fabc088188760a4d00364f1c4d3ddc94fb61222801122278b485b0304050f5922b7,
0xadedf6b7122adaa680e0264ea0c2774f50d40f0c92730189c00c1214044ed6704d10c1c4ef1f969a060006154352a0ec9f63beaf961b4c2060600002f78403c003b52ec0bc0ab7d512489c90df0a002000005b4968c04561,
0xa58f9d40a3184ef0040006756401b83801d6880288f1260880459a0c417c2ed9b07e0140004c0b6ea00c5a407b68c040c21740c5e23da9e65e404000c7c4f0518c203003c0c0000ecd003619204400244ba801005422129,
0x4d3b93e06a03ea61338c101c0001888d9eec74283243460c4004fc778140701a30620000c4f3c9668d978e00780380700011a055be8180013cf25bbc0672118808024204410030534cc84901c01c0019c08018c2704e853,
0x87a2e45b13b59cf644bb2f6480ce47b0925c178580304f72041335299601800489098c3ada85b7500f4070c203c52de18325344ec031220229f8050060000c44059824222845d9703003b25b7db2c23cd1922664a681801c,
0x17027c4989d62122997d90038090131464ea0295208701c06296be77d2374078002f86b0d74098346c40c0009daa803500e0000446e17d2bb4b405000011690030760a4d0036022c493ddc936c9f63181e88d1144f27e202,
0x4ade5b04a0040024484cb6a16dd400e03c52d4d1220233dd5485001c000468151224c6654f763aef4a9b7865e9902816f080aa44481c048038070009f956c2855aab203ed203db460c5da88a05e078003c201e2b0bb0bd,
0x11f6589132f336a680f94d04a9f09e8097b25c6788c55ae7d8f635f6c287cef1f96900200039b0424e00300000d6881b00e0ec149a006c0458927bb926d93ec6312211c2349e1909f9690450b6b4680a1e8a6c4c4edec868,
0x60cc84c4606fa100454ed024c1c350080001ef1200e000ea0040c22f4311e1b100a0e4a7d8bb080f05c8a552e0020004fc0a068d8803000d6d4045a22ecf09dada4b46020000086160f418880b304844508b66565de2b7d,
0x13aedddeb2f2df85d881320400c30ab3260e87d149a98966a0f2ac20100000103701c0203b0520453ddc936c9f63184708d2786427e08a16c80a1ebd927625c5732f64923c19802000ea00408d1382467bb1d0a068d8800d,
0x605e953bb70322cd923bd10023d9900e001224075901200fc2189f01e00242310290eddd917601c001da80e13e24c4eb2477acbc456173c46b0d70950106281b8f0075544090c9010001e2cf12ea0380048905e03c4f893,
0xb341882f85dac166e76a3eabf3280ed5b0a614aad164043566c6db5c44039da808138245de80fb200dc4803f08627c01000908c412d9310605d953b3276e0644c0b41c0c9197bbe114368d60db12a6280780001e0dd8800e,
0x2d00380033800c2345138d00c0019d31011c2341800600ecc8403bc6485a00400011e259bf807000ce00b12628c9f00300063a03405b4600a0002b9cb0c2010000070080083c8770b41d2768060c400800005b4f73401561,
0x1496552087812060e252d014002ac80cab475aad93b9f4030004f73c556d2c97cab5564052a410f024d8c1783435c0780000a4894d00806e0181e80701e03846b8d25e4d13d8080002009080b6649487e03001e001923bc,
0x4cccc89a0309140380033a6202707b8306640300000a07a01c07080116cca770300140000b0ac17a2e0bb3bc736c42454ee608202cc121b200dca3597b2c9981301c0498553a80f2440289b22a93f2ecef80a0007d006335,
0x6e64ee3780f13f8f851815a4e6c8d8c09804630078002fa5f200bef3620540059824294933597b2c0480043d648dccb401114a03cbeb929f2e44378b401e0005e8b87ba044003c114a30cd61aeaa003c004ca63a035a3460,
0x8de0dca580a3c4bc891012014000d61aeaa002800008b44028060370300380788db480f403b8db46cc84583087adcd92304022054b43b2a4e5bcd918130109804000144271c68180000389108d534e349a0986640c009202,
0xf68cfa3247645a059b9b5e4f25c89ac35c3010e3a68566a4028001582f4bb0bb59ce6d7946f7246b0d71a985a018000054f84894d00603407c97a779dc0c0028007b623c03b686fef071f3381302b05e97613ee6d8848a,
0xa110ec9104e054018004ef60a014930804f92410101003e4ec1548c09ccf4028006702327b84b09c014000040f01f0394ed3461a430ba800a169cd9382d11ac02000010b48620ba7864ec0512610006002da200c05ad203d,
0xd20f4b18060013b5a006900a1c8fa09f00c498400184f88089d808c7c0f4461300b53294980500028d693bc0100019c007136cca7703000c000028329dcc1005a0287a4edd1c8cbbe0189327c3fc07c2729f37401400338,
0x33499acbd9600c0027b84b09c0280020287a4ee8446f244cf41504e00c000028750f01b40312610080a1eace014f041e80b9eeee829168082c90348380b2ce8028002440f80980b0004f051c8e77404c9100a0013c19c076,
0x183c69552b4a6630b0c4a012000be97c1111252400c000e8dd296e01200276b409de1a58289f00c4984020287a4edd1c6fbbecf4271ba05c01800006b30484051221182381563e6741385183767b1bc0493b52aa5c3801b,
0x6ff8f84c008012000030750da024930804050f405bba01a5a0030009e01d834b06614cf67900ab140e84f83d24423b1f33a27828c1e4f50124f454c3d920a554bd982424d80a58b5373213358c3e67cacb4b996d65dcd172,
0x600d5992fa11e01c2d3686ff8f8270985a4b39e1007000f0ed44fa0e028d6900c11d8c0052fa07a16805000675468b780c0018c1df2fa0842d02d1e0120de84c1e24b26ad3141b3086c60480a0008089dc6f060cc847807,
0x24c2003a85291c80a1e93c0161040280000a0d8030780e53b5a04ef0d227d82807100061010082778fa3783d06a1697d005000024908077861c00513c1460309e88e0478c0212fa1da0df0acb945477cfd34d00e0009dc6f,
0xc0180701603c0981703607ba1746e95d3ba9754168290560b0b4d9900609c140011062109187d39c008020050c0186768010000143d6240dd3c276817
]
private def c216 : List Nat := c216_0 ++ c216_1 ++ c216_2 ++ c216_3 ++ c216_4 ++ c216_5 ++ c216_6 ++ c216_7 ++ c216_8 ++ c216_9 ++ c216_10 ++ c216_11 ++ c216_12 ++ c216_13 ++ c216_14 ++ c216_15 ++ c216_16 ++ c216_17 ++ c216_18 ++ c216_19 ++ c216_20 ++ c216_21 ++ c216_22 ++ c216_23 ++ c216_24 ++ c216_25 ++ c216_26 ++ c216_27 ++ c216_28 ++ c216_29 ++ c216_30

set_option maxRecDepth 2000000 in
private theorem checked216 : checkColumn 8 59186376 216 11 11 2047 63 4164 74 leftAuts rightAuts specs 0x400000000000af0000000000000005fff7dedf5eff00df7fffff7ffff00fffffffdeda7f00079230040040000dff77d8fffbf300fffffffffff130000000000000ac8d42808606c8fff000000000001080300c20167b000fffffeffaff000fffffffefe2000fffffffffff000fffffffffff000fffffffffe6000ffffffffefc000fdffffff7bf000fffffffffe6000fffffffffff000c00088c37bf000fffffffffff000fffffffbfdf0009fec7fb5f1e6000feec7f7ff9e79800060162861e6080179fddb1d7dff8000134000451a700179b1f21c79ff804700496861a418023a0474f69e798060006ece600007e9be0f6199987800e000eece600007fe000eece600007ffb77fffffffe00a04400a0970000d7659ef7ffee00e4ff7bcf0e01fce4ff7bc70e95fffffffffffffe00ecff7bc70e95ffe4ff7bc70e95ff 0x3fc000000000000000000000000000000000000000000000000000000000000000000000006251200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000520000001480000005200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000052000000000000000000000000000000000000018944800000000000189448000000000000000000000000019bd912480000005200000014800000052000000148000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001480000005200000014800000052000000148000000000000000000000000000000000000000000000000000000000000000000000000a51200000000001922552000000148000000520000001480000005200000014800000052000000000000000520000001480000005200000014800000000000000000000000520000000000000005200000014800000000000000000000000520000000000000005200000000000062552000000148000625520000001480000005200000014800000052 c216 = true := by decide +kernel

private theorem glue216 (r : Fin 8 → Fin 16 → Bool)
    (hm : ∀ (p : Fin 8 → Fin 8) (q : Fin 16 → Fin 16),
      IsAuto 8 59186376 p → IsAuto 16 g16Mask q →
      lexValNat (extendRows 8 (fun i j => r (p i) (q j))) (colOrderNat 8) ≤
      lexValNat (extendRows 8 r) (colOrderNat 8))
    (hw : ∀ i : Fin 8, r i 0 = (216 : Nat).testBit (8 - 1 - i.val)) :
    HasClique 8 59186376 r :=
  refute_of_checkColumn 8 59186376 216 11 11 2047 63 4164 74 leftAuts rightAuts specs 0x400000000000af0000000000000005fff7dedf5eff00df7fffff7ffff00fffffffdeda7f00079230040040000dff77d8fffbf300fffffffffff130000000000000ac8d42808606c8fff000000000001080300c20167b000fffffeffaff000fffffffefe2000fffffffffff000fffffffffff000fffffffffe6000ffffffffefc000fdffffff7bf000fffffffffe6000fffffffffff000c00088c37bf000fffffffffff000fffffffbfdf0009fec7fb5f1e6000feec7f7ff9e79800060162861e6080179fddb1d7dff8000134000451a700179b1f21c79ff804700496861a418023a0474f69e798060006ece600007e9be0f6199987800e000eece600007fe000eece600007ffb77fffffffe00a04400a0970000d7659ef7ffee00e4ff7bcf0e01fce4ff7bc70e95fffffffffffffe00ecff7bc70e95ffe4ff7bc70e95ff 0x3fc000000000000000000000000000000000000000000000000000000000000000000000006251200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000520000001480000005200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000052000000000000000000000000000000000000018944800000000000189448000000000000000000000000019bd912480000005200000014800000052000000148000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001480000005200000014800000052000000148000000000000000000000000000000000000000000000000000000000000000000000000a51200000000001922552000000148000000520000001480000005200000014800000052000000000000000520000001480000005200000014800000000000000000000000520000000000000005200000014800000000000000000000000520000000000000005200000000000062552000000148000625520000001480000005200000014800000052 c216 autL_ok autG_ok specs_ok checked216 r hm hw

private lemma lexH3_eq (f : Nat → Nat → Bool) (L : List (Nat × Nat)) :
    OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H3_R2_H2_R2.H3.lex f L = lexValNat f L := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    rcases p with ⟨u, v⟩
    simp only [OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H3_R2_H2_R2.H3.lex, lexValNat, ih]

end OMA.R45W_H3

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H3_R2_H2_R2.H3 := by
  intro r hm hw
  have hmax : OMA.R45W_H3.Maximal r := by
    intro p q hp hq
    have h := hm p q hp hq
    simp only [OMA.R45W_H3.lexH3_eq] at h
    exact h
  rw [OMA.R45W_H3.lexH3_eq] at hw
  have hb := OMA.R45W_H3.firstColumnBits (fun i => r i 0)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with h | h
  · change OMA.R45W_H3.word (fun i => r i 0) = 210 at h
    rw [h] at hb
    exact OMA.R45W_H3.glue210 r hmax hb
  · change OMA.R45W_H3.word (fun i => r i 0) = 216 at h
    rw [h] at hb
    exact OMA.R45W_H3.glue216 r hmax hb
