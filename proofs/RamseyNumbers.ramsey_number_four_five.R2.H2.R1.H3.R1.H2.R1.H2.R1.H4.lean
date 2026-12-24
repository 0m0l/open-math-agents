import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R2_H2_R1_H3_R1_H2_R1_H2_R1

/-! LRAT refutation certificates for `RamseyNumbers.ramsey_number_four_five.R2.H2.R1.H3.R1.H2.R1.H2.R1.H4` (12 Paley(17) directed-edge orbits). -/

namespace PaleyLeaf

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

private def checkRef (depth tokBits tokMask perChunkM1 steps chainFuel fMask : Nat)
    (F : List (Nat × Nat)) (chunks : List Nat) : Bool :=
  match loadTree depth (filterMask fMask F) with
  | none => false
  | some t => runSteps tokBits tokMask perChunkM1 t (.mk 0 0 chunks) steps chainFuel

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

private theorem refute_bin {orbs : List (Nat × Nat × Nat)} {cf : Nat × Nat × Nat → List (Nat × Nat)}
    (certs : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × List Nat))
    (h : orbs.all (fun o => certs.any (fun c =>
      c.1 == o.1 && c.2.1 == o.2.1 && c.2.2.1 == o.2.2 &&
      checkRef c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2.1 c.2.2.2.2.2.2.1 c.2.2.2.2.2.2.2.1
        c.2.2.2.2.2.2.2.2.1 c.2.2.2.2.2.2.2.2.2.1 (cf o) c.2.2.2.2.2.2.2.2.2.2)) = true) :
    ∀ o ∈ orbs, ∀ asg : Nat → Bool,
      (∀ cl ∈ cf o, cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ asg v = true) ∨ (cl.2.testBit v = true ∧ asg v = false)) → False := by
  intro o ho asg hF
  have h1 := List.all_eq_true.mp h o ho
  rw [List.any_eq_true] at h1
  obtain ⟨c, _, hc⟩ := h1
  simp only [Bool.and_eq_true] at hc
  exact checkRef_sound hc.2 asg hF

private def c0_0 : List Nat := [
0x85c2e000045a2d00008542a000045229000084c26000044a25000084623000044422000083e1f000043c1e00008381c00004361b000083018000042e17000082a15000042814,
0x14aa5500018a85400010a2510000ca0500001088440000c86430001082410000c8040000087a3d00004783c000087239000047038000086c36000046a35000086432000046231,
0x18e87400018e67300018d66b00010d46a0000cd26900010d0680000cce6700010c8640000cc66300010c2610000cc06000010be5f00010bc5e0000cba5d00010b65b00018ac56,
0x942a10000540a0000093e9f000053c9e000093a9d00005389c00019068300015048200019008000014fe7f00018fc7e00014fa7d00018f87c00014f67b00018f27900014f078,
0x1add6a00022d96800022d56600022d1600001acd5c00032c15a00022b9520001ab5500001aa54e00012a004000129d4c0000a980200012954a000080948a40000946a30000544a2,
0x630000ac9628000cc8620000ac7618000cc6600000ac55f0000a06622f4000661af00006602ec00065f2e800055eae400045e01000045dae000035d00c0003022e56e00022e16c00,
0x473280192cb65726546480087d621802c75caed88f0c8001a87bd4e8f378fc0406e0e81cc8648c832150db2bb0cd6a741a2d3e735d97db64f7e51638000ccc030000acb028000cca,
0x305b2bf66b18008755acb22d5690b8b6a364a9d7aaf5aaa8003dd8b10031b89c5631055c000d91dcada70f78cc0072f8badd9eef7bc3daf2b5c36658036e51c9e5f39a2d4ebf61b6,
0xf27542a58427000430958bae0704a713c0176804019dd268f3c79a9802a6c864002a643acd4c0152ab54c0152a9852a3520010ead59aed96c95f12d6aaf5d0018fb56a005e2ef72,
0xd672769c4dea7800120682586055ccb80a00219e46562eb81c12ae53989ca620010ec5d703e40139bcbe4d939a1287980bb56bf04a0021acd70a97f1940009311955d35310005225,
0x3e419399a9eab65bb048c8f3d5e91893d97c9a5f7bb4d669b419a129944a00e7f2f89c5e4f2b9c974b803841e3a73b93c8e1a70cadb328039fcbe36ff6daed468b379cd01d34dce,
0x5a2e153024e0008665deed2c5d703e41926212eb34a25006b4c432321ab4ba7d5eb341b21b66b7674e1f43949700753a297e9754d5c5e5f33a0c732803339fcf668e6620010ec5d7,
0xddf3f85cae470f9c74cd6734197c9a713adb5e3195b040080086c8b175c2f69b7d705384bf180f777bae32e17c3fe0b10a10010c1d62eb81c12ae5aa9dd29e0028d3b108a3613a00,
0x2dcad770b18b40a003ea36cd6d028008752ae0243c29b1613af7e0385ef19064989435db5dc6e576bb834ff7c0727b0588c60480205ea1944bbd170db69a5d6a5f57a7eaecb43d2,
0xc9e872f9bce680e61b00548861b188f0c76aebe3ac5d9c5d5ca055c3d6b035fbdd9ae96cb6dc86b79c36001200a910eaf5aaad7c0b77b8dc2d87db3014015221d5eb55faed56f173,
0x479baa332000d05e5aa9de4e95f98c0141781348800c8e57379acb91327901e002a443aadc2af5a02d8cf03100753a5d0eab2cd42500190f9d5e907800c93169757b3d96b4ada7,
0xaa560ee0021bfcd8763bc54191391950d80021888ab3a4e8005c18c8324c5a5d5ec775b9d923938001706320c93169757b11b1843db9e7707909700469b4a33e000860f59ae29873,
0x4f262251308a78010e87add3c001a974218f00ca4501d8a8220f1919274018f00890583094974005d00804015221d5eb55e4ee32747d3fd931182be814c177b8db2d7660bd82a35b,
0x3cbda6e073abbd3c007a41c8241000d4ba380863c029d1d86a4a280e851e90720a74000b170c8f27e7b7540e14c83273353d56c93c2328997a5bbdef0b69c8d673b4c74d06682800,
0x6a55750800d3854f000820100800835c34800138f20800d2090480086100b0b068291d884820b191e632080abedde7514800682c0b0e052104f3d082070eba85200218e0200b,
0x950c0002e1302c529d1d8688014140e64c14000c85c26058a65516140220c9d00004642e1302c5240140de552609051d4170a001e70620100000914a74520050d794e005090eb4a1,
0x4eba860071a3dde83954800020921dfc24223dbdc0a07bf547ae67aa766f358eddceb7dcb08b6cf6d4e80002ea9285c6000008985c300a0843a1393049d5250b8500032170984830,
0x1b8ee53180605c5a082abce2d473522a1e3b001a4860104850538418088f69d2e85c5bd7ee767b65d0010c02091087426a916174601716888f7d7ee767b613001a402130e8845384,
0x218240214098a4761a94974182d1ba75fe6c24845070b9317a888a49cbe668d1b80012019483010508b4cc7a6a49d113a0000826520c8c020a0558b4ce8e6a48c3cba0000824525d,
0x14e1034f32001c421d098dc4c7975b9024759b8480034140dc5000120b06e2400548037f169e0fb5d02daefd7233de43400048dc48280a04c521a8c020ab07a38d89b1689b1c2800,
0x86480101f28c3a6291098014ea1bd5d2db64b35aebf72305e4280034a9c8201c2176fe1a275920c0811140ab8cbc8c6e57db5e0819888984426000904c24000b05026003490c5024,
0x10c12129d3467ce01988401d4e9743abca0e70f21bc64ed735aed069c3a00048053c351c4a64a4e44488fe9690600f0140b000029e0484c6a3894c949c8891044fe96c00501678,
0xd2eb367bae0f239c1d1201974c496890000134e10637e33868434da72d9211a12000026950e10357f18df8cf79b95b2cd5f3d889a35010a544200008865a6d108002401705284e22,
0xbf014000900cce604e14000d2095090c8201099082d840d5fc7e3197852fb7e270302f820799ea379b95b2cd60afd6c147bac6325954c4220ae58040464391130a8b794a0d03319e,
0x2ad46a8240010c0209509a426420b612fe1a12154fe05bc8a2e658149efb95fedd9bb36deb85c2600349040243c2014358c92e202f82a8df6a977ac5c6b76cb0598520000980ce05,
0x3c5e6bb72b58b00001140d42d22268a40069539048601c20680b64121ef1988c15f463772adc6d96bb305ec151add52b0280028486010d5fc0b79b9dbad15fb0d9ab76cb6d62e417,
0xdd70791ce0e8f7abd3e872b87bcdded75da7d066993901a0846ed155bc426000084a93503927dc43700005047f032e9892d1a000844d898cc009ea90a4fe350b258848ac04382850,
0x4fac1b4160034556227888400692182402293f8c50411098b3097f0d014497e0a5e4140f0605ee551b659ac15bac5501191ca0ce5f2c4322c9d2180898545b2c15e8198cf69759b3,
0x84826293f8c504110b4be5984271151094bf8680a24bf050140f0605e421f130a8b79189e50af98cf69759b3dd70791ce0e8f7abd3e872b87bcdded769ae1a69f419a64e404349,
0x2307400011a8a1047f0bbb25aab11000249f583682c00148442c4d0983246332a04c0001348a442162690826823f8464a940a02c3584164328251098013c69bfe030896108001269,
0xbd445a35141ff097f02de6e56cb3582b758aa023239418df81e240504418261516f319ed2eb367bae0f239c1d1ef57a7d0e570f79bbdaed35c34d3e8334c9c805844a66b369d134,
0xb95b2cd60add62a8080e8f341a718df81e0cd76d779c3e4f384425e9754cbbe0e6419429ea743951a6d2945e197a8b0004304acd6c049f0a400391ef2babd0e98880069218480209,
0xbf816f372b659ac15bac550101d1e680637e07a08220c3f69f5db5de70f93ce111944bd2df7543990650a458bb621de78dc1f0bc0043009a42435c20145011120282f51169feff79,
0x88302f51169ff097f02de6e56cb3582b758aa0206631bf03c480a0994c7e1d1e6834dac17ed379c3e488b9c65e96fbabb6196bb4e34001a48201218242435c20901417a88b4507f,
0x316d0fe21d60534abd0a80012431a0ce264e24c56765519800d24300824260c0b8b46b51c20a2fe05089fef231b95fad80fb3582b758aa020663489c3c9c71a38d00069218046a28,
0xd3eb766371170f79bbda2383e001725c3190648d83e33d069f5a9ce0f239dd412f41983700668786b198003e232886fa9bbe870f941f0002468330405446512b4572065273277b12,
0x891382a004f548123409854302e1b641921f07978d06ac006f77d5e174f91d0e77283dd2e208f7a33d069f5bb406850f15db5dcaf2508ac389c6f860540018c83246c2e4b87c67a0
]
private def c0_1 : List Nat := [
0xda6f594393e0596c049a0dc00410900422281c633118302b197464992d87200208248611140e31988c181506803a1089c499ece4b0370010412340a8445038c6623077f0d050ab15,
0xd06986fd5e973f95c3de6d35bacd38b86e00219042401048546e11140e31988c18901474bf8d034142a816f373b6d9ac15bac552a207c832735a04020ccbbedb0fc26531969f5bae,
0xdeefabc2e9f23a1cee507ba5c411ef727b5cbebf39a9d10d800415390c0234089d1008314040718cc460efe1a02892c814bc82ad655b9dc6db77b35fac00fadd62a95103e41939a,
0xc20e319883f886e57915000d2366498b4bacd98a814610f09377cec270b90a40f001939a1b6834faeda8e445d432f437dbde5328542a006f389c3de9a072000c0b86c1fc8178d06a,
0xbc852e60d2a9feda28c45982183b05fab60fac552a207c832733530feab643d1cf0f69bbd61474c33d01000022e5753a03d005fc4383c408401c91173ba43b00548d241ae892d783,
0xdeef85c8e770cd5d5e908c67a0d3eb82a3f0994cf8b35c4fdfca629389c042233ca84ac09800d205c2041a8b18491800a05f38dc2d3210014e4121804540a3c1eec98cb5dc6ee21,
0xdeef85c3e41ab9dd5e908c67a0d3eb7681303311773a0980002414f1a486121b8d08005c20407a39da99f01831c633107f0a02ca060bd5d2db67b0d6eb154a881f201e2fb241c5b,
0x64838b61bddf0b91cee19ababd2118cf41a7d6ed00cc45dce80c002180482694f0d06e4007140c06702e030784bd040703dc60e7107fba052da0bb3d86b758aa5440f9064878b65f,
0xa881f201e2fb241c5b0deef85c8e770cd5d5e908c67a0d3eb7693a9fb482a004f00482692186b0810c18e31988088f4720b169e054503e99f017aba5b6cf61add62a95103e403c5f,
0xba5b6cf61add62a95103e403c5b0704c68f0739bc9f0e1a0005a781519ca0584399a00340027802413490c35840860c718cc40447a39058b4f02a281f4cf80bd5d2db67b0d6eb154,
0xc05eae96db3d86b758aa5440f900f17d920e2d86f77c2e473b866aeaf484633d069f5c1559b069e343e15cf481818dc009e21804d2410d60f0838c6620220b169e054503e99f017a,
0x3c0a81c0b281f4cf80bd5d2db67b0d6eb154a881f201e2d86f77c2e47387bc335757a4238ac39308b86108009e2180482690901835840860c718cc40447a39da82c5a7815140fa67,
0x2cbf8540034a788601169e054503e99f017aba5b6cf61add62a9510386b08380802c2630a19c4def424800d2420d61070132995c604600278860134904121ac1e10718cc4044202d,
0x848860b169e0fa1a1560f080e2819c2038c0632f588ba046da3db38e6c3b5add62a95103e41921e2d97c37bbe170f906ae7757a42319e834fae030dd4c422312468583e38166b8,
0x201d1939ad020ccbbedb0a021a7d6ebb6839def28a2cae7f4baa041a1f09e5a2e3f484002ba0624370000480c65d49264cf1a000120194c8936330000412b05b0126804001a53c41,
0xeae8077a61ceb368370029c8601108aac96b0a5c41a553f8a31010c18144840bcddc147441dcefd6d07d9ac15bac552a207c832735a0d30cc6e42170cb59d5da74873cfe50cc0012,
0xc80bd881e5d8a6753c420f9ba9a493cddd0f43b98924d2451a50d7579c21a2c00288904c6f12000f876afc9a0059335b30524800021321398b06687918004f2e43c8400130c8fc3c,
0xadd62a8081615d031316000d241218242401c60cc18171ae100a283f8c6fc0fa88a84379b95b2cd60add62a80823044480a1b84c3a2c1e6834faeda8e792221df38cbd512ef839b6,
0xd375759d2da73c73ca09800d213160c0540c0b8d5ed84141b8de2408be4140fa208c4437210e43bb51e6bb41a7178008269218071821150cc18171ad47082802844ff79b95b2cd60,
0x1504c260015107182c000e10428150014e4121804556409e30422c180bed614b8834aa7f146202183028908179bb828e883b9dfada0fb3582b758aa5440f907d324df9a7be805c32,
0xcbef7265103800422f218046010089fc803d0a5d0a0601c82edbb5b3ebac3a7add62a95103e41921e3116cbfa5d06b079b42b02c006910e10501a3f850600010de85e00160844200,
0x38c0200b44a1681393b02c00431504c5c189bbdc8e0b0000486211602f11830d0144814205e4140d2a9d1077332db77d66db5835d5bd45634554ce5440f9064e6b41a6d3eb04db4,
0xd0501a07170901418c8324e99ad069f5bb4deef99430080e795cfe97540834b25aee377bf03d1285a023d3476984f4dc6f771142cda5180a56040008426052020ce81a0a034480a,
0x3fbd20e4b2c4ee824e0680026071706060103b11de80b000b04213038b8303008623061a02850aa0b02034ec477a01000437dcd8b00d0029c422c0990c240104e23060b029010665,
0x51a982b27a289cda208ba642cce684742a0010810fe140346e3ec50b0002604089001c07170351e9aa083400130490c1607020443e6aea8c02040070b831902f06f77c2e473ba423,
0x239ce38da1d0ad472703000422f21848022a0484c087f08900c08942c80a0304b1be004f0387c5c18ba5b6cf61add62a951319b8d5d50803b205e0deef85c8e774828061b1d8e6da,
0x1a83000041682c00040b81c000406018002a2184c0e1817010227f200380c0b06ce118440200042130900454043f8500c07088d8be40301403e304b060208942c80dc6f8013c2aef,
0xa0001c0f078002d6c0a000280ebf03800160adc82c000a804621400050140a0001443790b000207f0a8002011088001c240a0001c05028001828080001869c20380007a88340004,
0x382c2c7623bcc2c0004050220b038302a090990c0a2a9bcd9188f2c51de70c270580008050440c370a0001a0804000280daa034001400d6028000a10eb61400052c014000501766,
0x1ced75da7d00f034ea371683a1a000302a17048581e130c0440c140502008050081c8e76a3a2ddc1cea8ec73b5d769f403c8095cb01d7313c34000b04d0a180005826890b800260c,
0x1086cae230008414110c02206210007c2c8b0f800361f4d884001a0a90c2e099d87c001a0b90c2a2a9c06c00130485c2a0c0c03c22060a0281007008a82c043b11e8e8b77073aa3b,
0xd702800040a69c08000202b400400010103c020003e230207408000c0847e1f000603e0f028040e2410810461104028280677398384fea874763c1ce836ba7d706000210d9604800,
0x128004a0adb02800280e070002adf09400261101022250200051d5140004465150004c11e7098001d088f43a000e8447628000742222110003bc9130003a390e80015b50e8000806,
0x1000221f0908c3cda09000220a0d0542e435db129611000744a24000443a041206824c252b55be1d00028461e0f85c2a0ca84718825000445004028a43c0012850221e088003990,
0x590040004011280400020483205000240a0b0201de2040000424200080002121382400040481486029f00800040481402029a004000c02029a204000083a0906056900c000485002,
0x8010831402000187802050147c020001878020508c6c080007034020f0401806a88880c00161206026140e08802090e86c42ce682a9f10a
]
private def chunks_0 : List Nat := List.flatten [c0_0, c0_1]

private def c1_0 : List Nat := [
0x4562b000085229000045028000084e27000044c26000084824000044623000084221000044020000083a1d00004381c00008341a000043219000082e17000042c16000042a15,
0x18984c00014964b000189048000108a450000c884400010743a0001070380000c6e37000106633000086432000046231000086030000045e2f000085c2e000045a2d00008582c,
0x18da6d00018ce6700010c8640000cc66300010c2610000cc06000010ba5d0000cb85c00010b65b0000cb45a00010b0580000cae5700010a8540000ca65300010a4520000ca251,
0x5369b00009349a00005329900005309800018fe7f00014fc7e00018f87c00014f67b00018f47a00014f27900018f07800014ee7700018ea7500014e87400018de6f00014dc6e,
0xd58aa0001956a90001554a80001152a60000d50a50000d4ca4000094a020000948a30000546010000944a20000542a10000940a0000053e9f000093c9e000053a9d00009389c,
0x32f5700002af16e00032ed6c0002ae96a00032e16800032dd660002ad96400022d40800022d1620001acc060001ac960000181162af0001160ae0000d5ead000115cac000115aab,
0xd367f3192c661ae375bcdfaff842de2b2f906100369b560802e5730edbd80001c14add74b82fc0006620180005618140006612f8000560af40006602f000055faec0005032f97400,
0x5167e150e08ca332a24d67b3899802741598ed267399b054013a9bcca693698ce46f3a0050e914fa7528f34462000bbb33c6c35ba8c816f2fa1cfe674d91d61f186000e8904e54,
0xcdb6d769b257aaf55a85707f62b44e4001cdb3042c2328cca6b389e50a914d0cdb4a6262d1dea76aad59ec162b3570f755a74d801332d170e877aadb6896a9f59c2a2629d8ab874,
0x6085a6d33a514c4c19b69fac55cab5401a290481edd70ba5e2fb84c564733a0d36b759a837e8af39bbfe4f0d8c9d002d767b45a8fc7e000736cc10b14665359c4da7ac499d28a626,
0x29858a3329ace26d3d62552b56099d28fd62ae55aa03fb35a825b2d78bb542906ce41c0903dbae174bc5f7098ac8e6675b0d999347a1cdea327aec61bf0d79bfce8002e9c83839b6,
0xb50481b3907160ba75bdecf01b0c36b71ba9cae933a9b000736cc10cdb44c530b14665359c4da7ac4aa56ac133a51fac55cab5407f66b50480e094c26c02da0080039b660866da26,
0xbfa7af4f4bb26ae29e000736cc10b4da674a29898336d3f58ab956a8036720e1619309a3c5e6f26da000736cc10cdb44c530b14665359c4da7ac4aa56ac133a51fac55cab5407f66,
0xb04ce947eb1572ad501fd9ad412c2e12fe2cbceccdfb0d62880139070736cc10b4da674a29898336d3f58ab956a80341207b75c2e978bee0f1391cce8047a7d3689459bc9e2f0b84,
0x3f58ab956a80fecd6a096cb5fab06ce41c2c3236b4ba9ceebb2a6fc6de70d7f6d00345a7d6eb353a8d1a49e800048736cc103dbae174bc5f4336d1314c2c51994d671369eb12a95a,
0xe6d98219b6898a61628cca6b389b4f58954ad582674a3f58ab956a80fecd6a0903412bb02aca20050002439b66081edd70ba5e2fa19b6898a61628cca6b389b4f58954ad582674a,
0x3db812299d160bab6d9bb760a97a5c73776c9def1980c32c800090e6d98207b75c2e8232c1d6f384bf08c0185048736cc103dbae174bc144477dbfe12f5795c5d96971732a44600,
0x9b4f58954ad582674a3f58ab956a80fecd6a09036720e11acb1793cdbd361b32eb6964000e6d98219b6898a61628cca6b389b4f58954ad582674a3f58ab956a80fecd6a09036720e,
0x62552b56099d28fd62ae55aa03fb35a8240d9c8381207b75c2e8dad9ec1e99bc9e2f0b7fbd5e6ed712ab3558a674988013907024aa6232c64aa000e6d98219b6898a61628cca6b38,
0x14ce8b05dd995760cd7a2bb36edc9a9b1971c35db017b2a8000a01593426c1cdb3040f6e29824c45d4d956eccdb8ab94ced310000a015934039b660866da2629858a3329ace26d3d,
0xb50481b39070240f6eb85d0b05d3ade7677ed8611e98bcde4cc4000280439b660866da2629858a3329ace26d3d62552b56099d28fd62ae55aa03fb35a8240d9c8380f6e04ac9a062,
0x1314c2c51994d671369eb12a95ab04ce947eb1572ad501fd9ad41206ce41c62c5b6b27b3cdec1e865000736cc10cdb44c530b14665359c4da7ac4aa56ac133a51fac55cab5407f66,
0x29858a3329ace26d3d62552b56099d28fd62ae55aa03fb35a8240d9c8380f6e0488f1465c88a45d3acc960bab6d06cf4db07a6b336bec9bc718a9c35c70176bd88c001cdb304336d,
0x70240f6eb85d0522e9d160bb79d9dfb61847a62b36c3c9e330d80bdddae20150269fafa802500a004d88c0a012ab356201004e41c1cdb3040e09552c148d74d80039b660866da26,
0xb066dd6db85d2f13699d2a720e3f58ab956a80340a6232df54583d3a7b1201c8e873201000736cc10cdb44c530b14665359c4da7ac4aa56ac133a51fac55cab5407f66b50481b39,
0xc35fef579bb1bee3ac10ec046001919365a1d7ea355aed19bf3779c9dff19860e0032591261eadf74bc62f097d0a80363add76c0fe12000167c09000042a0500024382629ed98207,
0x31002fd7fc230f1455005c2eb74b8920a600170a40e984ea85c051003359cbd1f8006e160cc0242b91300002192e6e183b70c8002f6eb85d05c29c8e6741a60e6cc25a8d166f278c,
0x96a7477dc1e2448153d66f3393d0e2f4f85d65fcdf794d801317c4d0018178bbafd300029de351a1cc98848293a856fb89c19940192c614ef1862adeaf2522c5dafb71c21331591,
0xb6d88c75c4f002e853b7db8663300262fb83c48902a7acd6672645c5dbf0b74bfdeaf3761c5c6dc15001e859b3096a7479ccae370f81bd5eefe6fc2eb317a7c9e87349d0026059b3,
0x58905944d9d242415d0e9f5010186c13bacbb044669b07116e36e03cc768c1509dd3d55a7d3a964ba34d281379d82c000500cfe8d4ba7d553c2018eeb6fb950802b760b35b2d568,
0xcee571a6f138cef37ec261b177fc997737b37a6c136000a8253d5522180335ab6d82d5660a80012743a00013540a8001201a7b1296161451a63b4a2502933ba74dc9734048001201,
0xc5e372786cd1574379d414c256ed98e874003fecb5fab3e1bc4e2e490cf4b79cf65b1e0bc426c8a5bbfe070d7bc6ddb2b71ce5b9e81ad86cd24003a82c1600171f0ffb2d7ead25a5,
0xbb19cce00008361e0753b64a4004d26049822a1484f8cc3156f253b705f138b61e12fa24001d00b4a0ad88ef5d9fd5ea350a61e68c9b00260f87fd96bd25aa30e8f39952ddf7086f,
0xa04fe77379a264ba3f01808007c262653efb7f32532005680d4aee0180025b04f278019a7a6b337a730e854200181e351a2bfe1b1b94cd66f42614f000020d878318b0b4e802f579,
0x2e9e2f7b3bb6c185ac01000127402804a56e29932e26706c3d789d3e1eb34a14f6cc2632325b765a13f6bb51a90868c2b62cd9baba0e63d5eab18a85700404a5d282c2898b668c40,
0x602ff7b369b4016131db4fd6ab159922520055abb5cab9808000028bc6277b6cfcfd62ae812a156abd70c03f001d2974aa30a008003e1e898524edb8a7713380b298dc3602fe58,
0x8c4559457000042a2d85c221a9731000a665096cc581c3166438003f546a4403dd86c56617da92200096bb67b21920c00115eadda4d17ba0c9309248000312822190c007d3a5726e,
0x8bc20c4824000ba1a1d9c5b89e000df683700617198bc30a53a0004814021508034f22d25866db6ab35848151a651a7e0a2d556b80fa015e77379a4c40f6e0e20c25b3160e8c4c6,
0x6c9c94000086adc642e999d8ef3e1ad1c1c89abcfa00008b8356e32174584d3e920cc113e0701c45763bd1f1337b94d4480006adc642ea0de0652299800013e9345c0c2e9993d07,
0xedc4cf7f4ee4f35a1d420cde1c07030650789a79151e240005c662e920942300260585dbee13141d22930461d0006adc642e998fa7c22870cc00008b81847254160e5a3bc4e1c8c,
0xd5b8a61db899efe9d320cb65afd568f380ca504eda7e160732b930763b349bc46845f81d45a9076637d86f640bb540aeb34e2ac95132413846002106d984a000045c642e86adc53,
0xb714c3b7133dfd3a48c9e6b43a8419bc2232118f8e4904ac903a00240b8c85d0d5b8a61db899efe9dc9e6b43a84184446dc938f87c001706adc643e22d066524000e801118b8cc5d
]
private def c1_1 : List Nat := [
0x605edd7104066da7eb1d7ab091a6518f23fa85a88166b0820018ac9647164c0bdc6dc3e0068735934e8c864002adfcea3200004c8321604e392444224d51e88ae8460017190ba1a,
0x1b8fd59250652aa019375b4867e4358cb55eab9980037068fd78065a47c0c002112a02a02a8000b7e309936612d468b365407dfcda0a3a9e2ed3fc26c0083ecce834dac089f3278b,
0xd36b36054bb1eb51a2cde531d883c606f6061f91c365558ab24aa3371989e431a3161a622f25da8519692468003a0147f6cb4d96bf4aa8566af52af532c67eb68acb9469f8ac0074,
0x29932e267042772599d069b59b03c1507f0c852152d0621800e8051b8041a0c171f1068b0bdb8ca0f1596a7e440cdb4fd63af562a54ca352aa040b11236653265c4ce084ee4b33a0,
0xc950f44c401c104f675358824f000ddceeb38124007a261acd4f3218001a0c171f1068b0bdb8ca0f15910f44c218d1f06b353cc680000834182e3e20d1617b71941e2b2206491b3,
0x20924000169c0c6a49000d01a0c171f1068b0bdb8ca0f159688848d994c9971338213b92cce834dacd81e0a8492193ddf064810c0037171f1068b0bdb8ca0f0683056442d0d09243,
0x2a8006e431a034182e3e20d1617b71941e2b22064f4803820a50de1a906404f0010c680d060b8f8834585edc65078acb448d994c9971338213b92cce834dacd81e0a849414522ed6,
0x2111c683b068fc6b1d270301e2b220664041941a8aacc51a82565ab69fac75eac54a9947a0cee6f3498b20041e132504b4aa8102c36ab34fe8cbd5bbde053023178003707ac5592f,
0xca63b1078c0dec0c3f1a8ee3b2027106506a2a97a5ccf5810400053a0046e48d99f05c8b4185edc6529932e267042772599d069b59b02a5d8f5a8d166f298ec41e3037b0310c921b,
0x9d00a37219243647210d01a0c171f1068b0bdb8ca0f1596a7e440cdb4fd63af562a54ca352aa040b151e833b9bcd26251246cca64cb899c109dc966741a6d66c0a9763d6a3459b,
0xbd81856442d0667f6d3f5aac762af562a54ca3d1a833bb34de6931288d086492111c364f20b70d6684648caa956628d4002958784ac813250bcbd5bbde053023008012e67ac0bc00,
0xaf58aae7ea85b4085c9f87800741fd285750291000c003a01402373e20c1a3f3d130181717121174ab76a3675029dc4cba22019c1e54cdd841176ca2771d92c466741a6d66c0f181,
0x80b6a5a8a668a8f9ba0e52778d9be1a693103db8a7713299c1026000146e01068fcf84c030585b310aaf43c522054009409fcec14b59bbca68a81280012051fdb2d20616d92ab5c,
0x870d00037068983c63030a23522449040037068983c63030a07a3b904691234000041a26030a02cdd6a9a85600028dc02023e20cf44c06838885a300667f6d021faa1632057ac558,
0x50182d31a04ee6f34018085a154c89476367c8d428cb239361c36000dc0a01260344c1e078fca440a80127e0a0305a63409dcde6803010b42a99129f068411e0d9f8350a32c8e4d,
0x9a00c042d0aa644a692132c84001b814024c068983c0f1f9488150024fc14060b4c6813b9bcd00602168553228128d9bad5111a4a0cb208006e05009301a260f03c7e5220540093f,
0x1b9301a260f03c7e5220540093f050182d31a04ee6f34018085a154c98c502520c6a442a40bb084d51c8d5971d268a8003700814980d130781e3f29102a0049f8280c1698d027737,
0x262109cec158006e05008a8980d130781e3f29102a0049f8280c1698d0277379a00c042d0aa64c628129f0f48d4717e588949b7dec182732e1c470c000542b150005634158000a01,
0x1683ca5310a902a004a04fe760a9bcd132031506056346c384444234b2dd859010006e2b0c0344c1e0781850021f9306d1b8e8d50ef91a0000a18150347e260f1488150024fc140f,
0x8e92cf27b0a8405ac3a636e8c07a04c677349b83400020b8badce429884ff714199f503206801300205ca860783fdf50784d462f4393cd00c00051b8041a4c1f8084c060f0942c28,
0x1c02b1b79c35fc06001bc8c1e0d0c08c202e0a80cf63d8e8340002d4684659abd64c4833bb5e47058b7072e245118002483d99bc4618002686e01919488151078341603c121d0189,
0x4e89000050a845062307878885a0ccfeda043f542c440120001a10138b860920a8cd067bd480c06000280c1e1e22168333fb6810fd50b110006000102c07a31d9c4e087ce3924d95,
0xd95c44469286bf55a3ce6571d88c0deeecb34e2ad9803000ece0db12800e80201834482da501aa044301003329b0db476713821ed4e393a7acc072c1e36611b7393605350de72608,
0x1fdb67e793f51b7562dc9036f5160d302c070000802091b8141a031212cf27b0c856da2db559ac240a8d328d409fcec145a9bd56695c9883c0e23b704906570e097666f3f916142c,
0xc9ea7479ccde548b8db8e18cf7f060000e010118cc0063d85420230e049065722eccde7fb88b3643ad787754813995b470cce08b2b8ec4606f77659a7156cc068000a01100bc6277,
0xbfe6cce45b882c00074c148800abe836dc250605800020b86817b3c204b1623c98c125b050834000503828bb3fd98102550119ec20150500130070114efa0d060b41615c20471683,
0xb76cc229209872da0eb5556cd5cb082400074c0086e033018ca440055f41b6e0b02c2483d99bd242c0e11474e80e9390322018013002be836dc53d488f462ece02f2b84c6e2f0d93,
0x21faa162200100002326cca83330960ea78bcec2fcf4c266f269dc58205c080000c12030000934092d974ea78d9e0825b0118b92589d66474f99d082400980101c137d058342483,
0x2903800053182400053002000040481400980103ca861320cf6612045f70604086a3459bc9a76fe67bc8e0df6eb888761acd368333911f6270829020000e050a9ec3c442d0667f6d,
0xa8001c2c0b8001e920b0001e7f098001e6f090001e11088001db3070001b6e080001683078001612070001c0406834000a0202c160005262fa0e00038080a050001c40070000a07,
0x2b81800063c87400062583c000f070741c000e042e21a000642daa0c8002a0803018001a0b83c740f000688a1c000675e19000545a1500058141002008381a0004f6419000440e15,
0x3822351b420180002032ac0400010193819000080cb309000041abb0080002095ec04000102b0202000082f8801000058e010003202ca8080019ce06400190268c3200030440e0b,
0x900c2c1c0b860ac703603214cc3586de604000101c020c848260d0b8443a0f01818ac6c66069c43c0a3d40600050342419020081c090785406062b1b198254287dfe1a000383a37,
0x10185c081c0b3cc02000081424020c92802000080cd60300004066a020000c0900810111600800080e420100004072140c0002038ec050002c1c040284014150081c0419
]
private def chunks_1 : List Nat := List.flatten [c1_0, c1_1]

private def c2_0 : List Nat := [
0x4562b000085229000045028000084e27000044c26000084824000044623000084221000044020000083a1d00004381c00008341a000043219000082e17000042c16000042a15,
0x18984c00014964b000189048000108a450000c884400010743a0001070380000c6e37000106633000086432000046231000086030000045e2f000085c2e000045a2d00008582c,
0x18da6d00018ce6700010c8640000cc66300010c2610000cc06000010ba5d0000cb85c00010b65b0000cb45a00010b0580000cae5700010a8540000ca65300010a4520000ca251,
0x5369b00009349a00005329900005309800018fe7f00014fc7e00018f87c00014f67b00018f47a00014f27900018f07800014ee7700018ea7500014e87400018de6f00014dc6e,
0xd58aa0001956a90001554a80001152a60000d50a50000d4ca4000094a020000948a30000546010000944a20000542a10000940a0000053e9f000093c9e000053a9d00009389c,
0x32f5700002af16e00032ed6c0002ae96a00032e16800032dd660002ad96400022d40800022d1620001acc060001ac960000181162af0001160ae0000d5ead000115cac000115aab,
0xd367f3192c661ae375bcdfaff842de2b2f906100369b560802e5730edbd80001c14add74b82fc0006620180005618140006612f8000560af40006602f000055faec0005032f97400,
0x5167e150e08ca332a24d67b3899802741598ed267399b054013a9bcca693698ce46f3a0050e914fa7528f34462000bbb33c6c35ba8c816f2fa1cfe674d91d61f186000e8904e54,
0xcdb6d769b257aaf55a85707f62b44e4001cdb3042c2328cca6b389e50a914d0cdb4a6262d1dea76aad59ec162b3570f755a74d801332d170e877aadb6896a9f59c2a2629d8ab874,
0x6085a6d33a514c4c19b69fac55cab5401a290481edd70ba5e2fb84c564733a0d36b759a837e8af39bbfe4f0d8c9d002d767b45a8fc7e000736cc10b14665359c4da7ac499d28a626,
0x29858a3329ace26d3d62552b56099d28fd62ae55aa03fb35a825b2d78bb542906ce41c0903dbae174bc5f7098ac8e6675b0d999347a1cdea327aec61bf0d79bfce8002e9c83839b6,
0xb50481b3907160ba75bdecf01b0c36b71ba9cae933a9b000736cc10cdb44c530b14665359c4da7ac4aa56ac133a51fac55cab5407f66b50480e094c26c02da0080039b660866da26,
0xbfa7af4f4bb26ae29e000736cc10b4da674a29898336d3f58ab956a8036720e1619309a3c5e6f26da000736cc10cdb44c530b14665359c4da7ac4aa56ac133a51fac55cab5407f66,
0xb04ce947eb1572ad501fd9ad412c2e12fe2cbceccdfb0d62880139070736cc10b4da674a29898336d3f58ab956a80341207b75c2e978bee0f1391cce8047a7d3689459bc9e2f0b84,
0x3f58ab956a80fecd6a096cb5fab06ce41c2c3236b4ba9ceebb2a6fc6de70d7f6d00345a7d6eb353a8d1a49e800048736cc103dbae174bc5f4336d1314c2c51994d671369eb12a95a,
0xe6d98219b6898a61628cca6b389b4f58954ad582674a3f58ab956a80fecd6a0903412bb02aca20050002439b66081edd70ba5e2fa19b6898a61628cca6b389b4f58954ad582674a,
0x3db812299d160bab6d9bb760a97a5c73776c9def1980c32c800090e6d98207b75c2e8232c1d6f384bf08c0185048736cc103dbae174bc144477dbfe12f5795c5d96971732a44600,
0x9b4f58954ad582674a3f58ab956a80fecd6a09036720e11acb1793cdbd361b32eb6964000e6d98219b6898a61628cca6b389b4f58954ad582674a3f58ab956a80fecd6a09036720e,
0x62552b56099d28fd62ae55aa03fb35a8240d9c8381207b75c2e8dad9ec1e99bc9e2f0b7fbd5e6ed712ab3558a674988013907024aa6232c64aa000e6d98219b6898a61628cca6b38,
0x14ce8b05dd995760cd7a2bb36edc9a9b1971c35db017b2a8000a01593426c1cdb3040f6e29824c45d4d956eccdb8ab94ced310000a015934039b660866da2629858a3329ace26d3d,
0xb50481b39070240f6eb85d0b05d3ade7677ed8611e98bcde4cc4000280439b660866da2629858a3329ace26d3d62552b56099d28fd62ae55aa03fb35a8240d9c8380f6e04ac9a062,
0x1314c2c51994d671369eb12a95ab04ce947eb1572ad501fd9ad41206ce41c62c5b6b27b3cdec1e865000736cc10cdb44c530b14665359c4da7ac4aa56ac133a51fac55cab5407f66,
0x29858a3329ace26d3d62552b56099d28fd62ae55aa03fb35a8240d9c8380f6e0488f1465c88a45d3acc960bab6d06cf4db07a6b336bec9bc718a9c35c70176bd88c001cdb304336d,
0x70240f6eb85d0522e9d160bb79d9dfb61847a62b36c3c9e330d80bdddae20150269fafa802500a004d88c0a012ab356201004e41c1cdb3040e09552c148d74d80039b660866da26,
0xb066dd6db85d2f13699d2a720e3f58ab956a80340a6232df54583d3a7b1201c8e873201000736cc10cdb44c530b14665359c4da7ac4aa56ac133a51fac55cab5407f66b50481b39,
0xc35fef579bb1bee3ac10ec046001919365a1d7ea355aed19bf3779c9dff19860e0032591261eadf74bc62f097d0a80363add76c0fe12000167c09000042a0500024382629ed98207,
0x31002fd7fc230f1455005c2eb74b8920a600170a40e984ea85c051003359cbd1f8006e160cc0242b91300002192e6e183b70c8002f6eb85d05c29c8e6741a60e6cc25a8d166f278c,
0x96a7477dc1e2448153d66f3393d0e2f4f85d65fcdf794d801317c4d0018178bbafd300029de351a1cc98848293a856fb89c19940192c614ef1862adeaf2522c5dafb71c21331591,
0xb6d88c75c4f002e853b7db8663300262fb83c48902a7acd6672645c5dbf0b74bfdeaf3761c5c6dc15001e859b3096a7479ccae370f81bd5eefe6fc2eb317a7c9e87349d0026059b3,
0x58905944d9d242415d0e9f5010186c13bacbb044669b07116e36e03cc768c1509dd3d55a7d3a964ba34d281379d82c000500cfe8d4ba7d553c2018eeb6fb950802b760b35b2d568,
0xcee571a6f138cef37ec261b177fc997737b37a6c136000a8253d5522180335ab6d82d5660a80012743a00013540a8001201a7b1296161451a63b4a2502933ba74dc9734048001201,
0xc5e372786cd1574379d414c256ed98e874003fecb5fab3e1bc4e2e490cf4b79cf65b1e0bc426c8a5bbfe070d7bc6ddb2b71ce5b9e81ad86cd24003a82c1600171f0ffb2d7ead25a5,
0xbb19cce00008361e0753b64a4004d26049822a1484f8cc3156f253b705f138b61e12fa24001d00b4a0ad88ef5d9fd5ea350a61e68c9b00260f87fd96bd25aa30e8f39952ddf7086f,
0xa04fe77379a264ba3f01808007c262653efb7f32532005680d4aee0180025b04f278019a7a6b337a730e854200181e351a2bfe1b1b94cd66f42614f000020d878318b0b4e802f579,
0x2e9e2f7b3bb6c185ac01000127402804a56e29932e26706c3d789d3e1eb34a14f6cc2632325b765a13f6bb51a90868c2b62cd9baba0e63d5eab18a85700404a5d282c2898b668c40,
0x602ff7b369b4016131db4fd6ab159922520055abb5cab9808000028bc6277b6cfcfd62ae812a156abd70c03f001d2974aa30a008003e1e898524edb8a7713380b298dc3602fe58,
0x8c4559457000042a2d85c221a9731000a665096cc581c3166438003f546a4403dd86c56617da92200096bb67b21920c00115eadda4d17ba0c9309248000312822190c007d3a5726e,
0x8bc20c4824000ba1a1d9c5b89e000df683700617198bc30a53a0004814021508034f22d25866db6ab35848151a651a7e0a2d556b80fa015e77379a4c40f6e0e20c25b3160e8c4c6,
0x6c9c94000086adc642e999d8ef3e1ad1c1c89abcfa00008b8356e32174584d3e920cc113e0701c45763bd1f1337b94d4480006adc642ea0de0652299800013e9345c0c2e9993d07,
0xedc4cf7f4ee4f35a1d420cde1c07030650789a79151e240005c662e920942300260585dbee13141d22930461d0006adc642e998fa7c22870cc00008b81847254160e5a3bc4e1c8c,
0xd5b8a61db899efe9d320cb65afd568f380ca504eda7e160732b930763b349bc46845f81d45a9076637d86f640bb540aeb34e2ac95132413846002106d984a000045c642e86adc53,
0xb714c3b7133dfd3a48c9e6b43a8419bc2232118f8e4904ac903a00240b8c85d0d5b8a61db899efe9dc9e6b43a84184446dc938f87c001706adc643e22d066524000e801118b8cc5d
]
private def c2_1 : List Nat := [
0x605edd7104066da7eb1d7ab091a6518f23fa85a88166b0820018ac9647164c0bdc6dc3e0068735934e8c864002adfcea3200004c8321604e392444224d51e88ae8460017190ba1a,
0x1b8fd59250652aa019375b4867e4358cb55eab9980037068fd78065a47c0c002112a02a02a8000b7e309936612d468b365407dfcda0a3a9e2ed3fc26c0083ecce834dac089f3278b,
0xd36b36054bb1eb51a2cde531d883c606f6061f91c365558ab24aa3371989e431a3161a622f25da8519692468003a0147f6cb4d96bf4aa8566af52af532c67eb68acb9469f8ac0074,
0x29932e267042772599d069b59b03c1507f0c852152d0621800e8051b8041a0c171f1068b0bdb8ca0f1596a7e440cdb4fd63af562a54ca352aa040b11236653265c4ce084ee4b33a0,
0xc950f44c401c104f675358824f000ddceeb38124007a261acd4f3218001a0c171f1068b0bdb8ca0f15910f44c218d1f06b353cc680000834182e3e20d1617b71941e2b2206491b3,
0x20924000169c0c6a49000d01a0c171f1068b0bdb8ca0f159688848d994c9971338213b92cce834dacd81e0a8492193ddf064810c0037171f1068b0bdb8ca0f0683056442d0d09243,
0x2a8006e431a034182e3e20d1617b71941e2b22064f4803820a50de1a906404f0010c680d060b8f8834585edc65078acb448d994c9971338213b92cce834dacd81e0a849414522ed6,
0x2111c683b068fc6b1d270301e2b220664041941a8aacc51a82565ab69fac75eac54a9947a0cee6f3498b20041e132504b4aa8102c36ab34fe8cbd5bbde053023178003707ac5592f,
0xca63b1078c0dec0c3f1a8ee3b2027106506a2a97a5ccf5810400053a0046e48d99f05c8b4185edc6529932e267042772599d069b59b02a5d8f5a8d166f298ec41e3037b0310c921b,
0x9d00a37219243647210d01a0c171f1068b0bdb8ca0f1596a7e440cdb4fd63af562a54ca352aa040b151e833b9bcd26251246cca64cb899c109dc966741a6d66c0a9763d6a3459b,
0xbd81856442d0667f6d3f5aac762af562a54ca3d1a833bb34de6931288d086492111c364f20b70d6684648caa956628d4002958784ac813250bcbd5bbde053023008012e67ac0bc00,
0xaf58aae7ea85b4085c9f87800741fd285750291000c003a01402373e20c1a3f3d130181717121174ab76a3675029dc4cba22019c1e54cdd841176ca2771d92c466741a6d66c0f181,
0x80b6a5a8a668a8f9ba0e52778d9be1a693103db8a7713299c1026000146e01068fcf84c030585b310aaf43c522054009409fcec14b59bbca68a81280012051fdb2d20616d92ab5c,
0x870d00037068983c63030a23522449040037068983c63030a07a3b904691234000041a26030a02cdd6a9a85600028dc02023e20cf44c06838885a300667f6d021faa1632057ac558,
0x50182d31a04ee6f34018085a154c89476367c8d428cb239361c36000dc0a01260344c1e078fca440a80127e0a0305a63409dcde6803010b42a99129f068411e0d9f8350a32c8e4d,
0x9a00c042d0aa644a692132c84001b814024c068983c0f1f9488150024fc14060b4c6813b9bcd00602168553228128d9bad5111a4a0cb208006e05009301a260f03c7e5220540093f,
0x1b9301a260f03c7e5220540093f050182d31a04ee6f34018085a154c98c502520c6a442a40bb084d51c8d5971d268a8003700814980d130781e3f29102a0049f8280c1698d027737,
0x262109cec158006e05008a8980d130781e3f29102a0049f8280c1698d0277379a00c042d0aa64c628129f0f48d4717e588949b7dec182732e1c470c000542b150005634158000a01,
0x1683ca5310a902a004a04fe760a9bcd132031506056346c384444234b2dd859010006e2b0c0344c1e0781850021f9306d1b8e8d50ef91a0000a18150347e260f1488150024fc140f,
0x8e92cf27b0a8405ac3a636e8c07a04c677349b83400020b8badce429884ff714199f503206801300205ca860783fdf50784d462f4393cd00c00051b8041a4c1f8084c060f0942c28,
0x1c02b1b79c35fc06001bc8c1e0d0c08c202e0a80cf63d8e8340002d4684659abd64c4833bb5e47058b7072e245118002483d99bc4618002686e01919488151078341603c121d0189,
0x4e89000050a845062307878885a0ccfeda043f542c440120001a10138b860920a8cd067bd480c06000280c1e1e22168333fb6810fd50b110006000102c07a31d9c4e087ce3924d95,
0xd95c44469286bf55a3ce6571d88c0deeecb34e2ad9803000ece0db12800e80201834482da501aa044301003329b0db476713821ed4e393a7acc072c1e36611b7393605350de72608,
0x1fdb67e793f51b7562dc9036f5160d302c070000802091b8141a031212cf27b0c856da2db559ac240a8d328d409fcec145a9bd56695c9883c0e23b704906570e097666f3f916142c,
0xc9ea7479ccde548b8db8e18cf7f060000e010118cc0063d85420230e049065722eccde7fb88b3643ad787754813995b470cce08b2b8ec4606f77659a7156cc068000a01100bc6277,
0xbfe6cce45b882c00074c148800abe836dc250605800020b86817b3c204b1623c98c125b050834000503828bb3fd98102550119ec20150500130070114efa0d060b41615c20471683,
0xb76cc229209872da0eb5556cd5cb082400074c0086e033018ca440055f41b6e0b02c2483d99bd242c0e11474e80e9390322018013002be836dc53d488f462ece02f2b84c6e2f0d93,
0x21faa162200100002326cca83330960ea78bcec2fcf4c266f269dc58205c080000c12030000934092d974ea78d9e0825b0118b92589d66474f99d082400980101c137d058342483,
0x2903800053182400053002000040481400980103ca861320cf6612045f70604086a3459bc9a76fe67bc8e0df6eb888761acd368333911f6270829020000e050a9ec3c442d0667f6d,
0xa8001c2c0b8001e920b0001e7f098001e6f090001e11088001db3070001b6e080001683078001612070001c0406834000a0202c160005262fa0e00038080a050001c40070000a07,
0x2b81800063c87400062583c000f070741c000e042e21a000642daa0c8002a0803018001a0b83c740f000688a1c000675e19000545a1500058141002008381a0004f6419000440e15,
0x3822351b420180002032ac0400010193819000080cb309000041abb0080002095ec04000102b0202000082f8801000058e010003202ca8080019ce06400190268c3200030440e0b,
0x900c2c1c0b860ac703603214cc3586de604000101c020c848260d0b8443a0f01818ac6c66069c43c0a3d40600050342419020081c090785406062b1b198254287dfe1a000383a37,
0x10185c081c0b3cc02000081424020c92802000080cd60300004066a020000c0900810111600800080e420100004072140c0002038ec050002c1c040284014150081c0419
]
private def chunks_2 : List Nat := List.flatten [c2_0, c2_1]

private def c3_0 : List Nat := [
0x4623000004602e000085c02000045a2d00008582c00004542a000044e27000084c26000044623000084221000043e1f000083a1d00004341a000042e17000042c16000042613,
0xcd26500010ce040000cca630000cc66200010c45f00010be5c0000cb85a00010b45300018a65100018a24f000149e4b0001096480000c903a0000c74390000c7233000046631,
0x56cb3000056ab20000568b1000056688000056487000056286000151085000150e83000190c06000150a8200019068000015047a00015007200018f46b00018e4690000cd667,
0xcf7233006e774c800015a40500015a2c600015a0c5000159ec4000159cc30001590bf0000d8c030000d8abd0000d88b90000d86b7000157eb60000d7ab50000d72b4000056e01,
0x198b84f65b434af23016a0b4381cf62b3791cbe57259a54d84016cb9dcada72690019c331709ecb68b65c6ef80bfde50572688019f6a680019e33b3b3c00ceb233c0161b104ec0ce,
0xb10e8c465b6e4ee98dbde17077dc5ddb256fcbda73766cf58f43601cd880030c56472b6233aa7439acf58800ce198c3419dcc89ecb681764f258ccbe0f377bcf5d3436d31d8800ce,
0xc862b2b82cd5ef3d74d0db4c639003386630d00b84f65b434af36241e732e4b31196db92ba62ef784c15f71376c85bf2b69cd59b3d63d0d807239003386630d06773227b2da05d81,
0x51d3e9e00670cc4f65b4196c22e548c0cfa1cf66b2b91c560af774b6829a579b103420d66c52ab6000683e14f3ae8e1ad5b688019c33688e71030d00b84f65b434af36241e732f92,
0xcae471582bddd2da0a695e6c40d082ae96aa65a966d4e0025d40a2a72ac00ce1989ecb6832d845ca91819f439ecd657238ac15eee96d0534af362068429f4c559dd4d375300130a1,
0x6acf15c00670cc202e13d96d0d2bc996c36206aa46067d0e7b3595c8e2b057bba5b4140f53428976eb4d9ac76003bcc714ca7425e4b8a70019c3313d96d065b08b9523033e873d9a,
0x1e32c00301709d96ae4827654ae00338662e13d96d0d2bc996c36225aa46067d0e7b3595c8e2b057bba5bad366b1d800e105c2fab2ae2b27654d5000cccb615499c60279b4e15c7e,
0xaebfd18219dc18fe4c7dc98d24c00338660f13d96d065b08b9523033e873d9acae471582bddd2da0a695e6c44bb75a6cd63b001ce8f31d894e2108534572c36ea1966d5acaf2091b,
0x62bc568d132238d2de8e155aa00670cc4f65b4196c22e548c0cfa1cf66b2b91c560af774b68281ea6aeb4400ce198b84f65b434af265b0d88966718239231c95870d200199155ab0,
0x54e873d9acae471582bddd2dd69b358ec007b68281eb36c355bab45cbc61400670cdb0b31709ecb68695e4cb61b112d523033e873d9acae471582bddd2dd69b358ec007b68281ec3,
0x8e87800ce198b84f65b434af265b0d8896a91819f439ecd657238ac15eee96eb4d9ac76003db4140d07842b6f1a52e97400670cd222e1809d1d2b33d96d0d2bc996c36225c709c64,
0xb2da1a57932d86c44b548c0cfa1cf66b2b91c560af774b75a6cd63b05b4206447246392b2715614ba5c87986290001c1edd8f4810c293d9dce0f91600aa8210f51e4ad60f000641e,
0xc15eee96d0534af362068409c5596d313c64003386627b2da0cb61172a46067d0e7b3595c8e2b057bba5b574c35cb4af36225dbad366b1d8021204f2a2392b2a8786400670cc5c27,
0xb434af265b0d8896a91819f439ecd657238ac15eee96eb4d9ac76003db4140f14a99e67b1b19064b36c355cc29000ce0b1c1e9ec00ce1989ecb6832d845ca91819f439ecd657238a,
0xb358ec007b68281a0f08299e6458c9053d4c190019c331709ecb68695e4cb61b112d523033e873d9acae471582bddd2dd69b358ec007b68281e2934a99e6153d8a400ce198b84f65,
0x25aa46067d0e7b3595c8e2b057bba5bad366b1d800e0f080c9188e48c0222403fab5fefb108b22e320033866291709ecb68695e4cb61b112d523033e873d9acae471582bddd2dd69,
0x6f2d08200670cc6457170c04e8e95870cb6114a327a782a92acb68695e6c44b5499f439ecd657238ac15eee96eb4d9ac760b684174b9618786c00670cc522e13d96d0d2bc996c362,
0x6c105cc360033866322a928ae291709ecb68695e4cb61b112d523033e873d9acae471582bddd2dd69b358ec007b68281e8c474f656780e0d966d820b7568b9788a400070530d8af1,
0x2a8a54d4c79a782b2b270d974b9618782a00670cc6457170c04e10b2da1a57932d86c40d5499f439ecd657238ac15eee96d05154534c4f4ac9c0f25dbad366b1d800ea67985494b3,
0xd9ecb6bb035ebb4dacd46a8520019854ca6738516c33b4653996ae0f0019c331709ecb68695e4cb61b112d523033e873d9acae471582bddd2dd69b358ec007b68281a0f080c8ae4a,
0xb08b9523033e873d9acae471582bddd2daba5cb0e40d2bcd88976eb4d9ac76003e8b460a0683c20280f3743a212421b48297c889d0ec4788401a5d3ea45802d5ee35bb7d7edb63b4,
0x22ab676f34608800ce1989ecb6832d845ca91819f439ecd657238ac15eee96d5d30d7215695e6c44bb75a6cd63b001c140f900866f39579fc8aad95cede68a108019c3313d96d065,
0x61b1a1632002d572038300c011e6e8bc5e001989c5c30b0ce472a99b9155ab079cad187d9d89c00299bce48aad333cc520019964bd451d999e629000cc4471374ec440019cde7279,
0xb1d800e0a0a89c4a291108566d8143758ac306d72b4ab160000e0a5a2e5e228000cce4630507050258044480f57d9f4591c1a2b5ff17288940063d09eb3d9b390e721961b00022b6,
0x1288842d8598a1ba41a7b0da2c571330693c44a2e5904a2090a8e11d800666732a4921441a0019c3332d84b565b43485d79b119f4230cf2a73595c8e2b057bba5b41e1025dbad366,
0x1437586c520bc5a22c1d8f8d8e093130861d135143cfb6634c693c0a8019c3316196c2a90796acb68690baf36233e84619ecd657238ac15eee96d25dbad366b1d802a0a038a42027,
0xba6faf7bc0b32044001520af381108033f9bce6790a1e00338665ab2da1a467d09941e10170c2c2a90ade73d9ab16541a4bc8e2b057bba5badb690559ac7600389c52221288566d8,
0xb1d80459ec4e432b9a432d176e0138019c3311d96d0d2108b7421e328571596c889400ce1988ecb6869087122dd08786196c8e40442200338667a1887cb465b2e2ad182695b443bf,
0x5a2516d340cb20941398dca9526a4aea6705f3ee38400cd454227ab0a17ad777c898828001a13ea4920a000ce1988ecb68690845ba10f65c4b92c50e8e42a4162f077bbadbed366,
0x4162f077bbadbed366b1d800e0e1102e91024924282f71b8a400ce19b30fa6111d96d0d2108b7421ecb897258a1d1c85482c5e0ef775b7da6cd63b001c459ec4e432b9a08e58200e,
0x390a9058bc1deeeb6fb4d9ac7600388b3d89c865734110702d9828148baa0f7160a000331120920a09f8b80033410b48842a08b000ce1988ecb68690845ba10f65c4b92c50e8e42a,
0x119cd2f27188019c3311d96d0d2108b7421ecb897258a1d1c85482c5e0ef775b7da6cd63b001c459ec4e432b9a0883817507b8fc5830003386623b2da1a42116e843d9712e4b143a,
0x1f0019c3311d96d0d2108b7421ecb897258a1d0a926c28e0ec00ce1988ecb68690845ba10f65c4b92c50e8e42a4162f077bbadbed366b1d80459ec4e432b9a432edbeb41a0010472,
0x690845ba10f65c4b92c50e8e42a4162f077bbadbed366b1d800f89c8658202205caea6703a3ec803e900bc38198e10000ce198b74222cf08ecb68690871225c8657341105b118d5f,
0x669512950140019c3316e843c23b2da1a421c489721960802c6230af2946200670cc542d11d96d0d210e843d9712e4b143a49c725a22410ed80be981040120178bc00ce1988ecb68,
0x3386623b2da1a42116e843d9712e4b143a390a9058bc1deeeb6fb4d9ac7600388b3d89c86573411cb0401c0b3c184fa282024e5b1c380705ec463535aef9138c60e3b5f522a527,
0xc865734110f65f258a0702d42a3a88ec00ce198b74222cf08ecb68690871225c865734110f65f258a1d038540b81c1534ad49d46568e188006622411c854235f49d28c095501842f,
0x690845ba10f65c4b92c50e8e42a4162f077bbadbed366b1d800e0e1102c62421c0ecab497c105143100260763b000cc44821688e85314990800ce198b74222cf08ecb68690871225
]
private def c3_1 : List Nat := [
0x5010c0022410a8472a98270620020889042318af85e302b152602f002f85a2a118bd128b960bc00ce1988ecb68690845ba10f65c4b92c50e8448281c147693a010400ce1988ecb68,
0x338662f1810c5ba10f08ecb68690871225c86582197c9628740e111c8169053c1e1cca5013e934b49a44be04a311000ce1988ecb68690845ba10f65c4b92c50e9047218a424f07,
0x198a0882f1810c8223b2da1a42116e843d9712e4b143a390a9058bc1deeeb6fb4d9ac76003e27219608038440b9f9b4de587d0f07f528db2831491a24d23421c55daf2390c7d0845,
0x2411084551c3e1188a968a000821688c90734cccd2e48003386623b2da1a42116e843d9712e4b143a390aa0f14449200025110a92e94a9114002812888543022115409ca911000ce,
0x210019c33298745ba1116784765b4348438912e432b9a0887b2c1005c4a1d013f10400ce1988ecb68690845ba10f65c4b92c50e8e42a4162f077bbadbed366b1d800e0e058a0822f,
0xa90c400ce198c05023b2da1a42116e843d9712e4b143a390a9058bc1deeeb6fb4d9ac7600383b1390cb02e503b8415470eb29971e68020924ac5418bf27c1b1f9bc6957ac35d3f23,
0xa495c89576bc8e431f420d00033410b470bca111000ce198c04765b4348422dd087b2e25c962874721520b1783bddd6df69b358ec007c4e432c101102cac5418cfd7c6f843e9943c,
0x12e4b140e11524aedba30fc00ce198b7421e11d96d0d210e244b90cb0401797c962874721520b1783bddd6df69b358ec0077d0c050421890c1c2236b1cb03c1fc6e2818503286908,
0x1102e1cfa278d2050416280ba2e650627f4b8417c084e238fce04491c8640840c0019c3316e84459e11d96d0d210e244b90cae683d9659b69be44003386623b2da1a42116e843d97,
0x7d9ec32ad138f9b8b358be4320014094442a1810862430c29cec9da906000ce198c050421890c4765b4348422dd087b2e25c962874721520b1783bddd6df69b358ec007c4e432c10,
0xcca077082a8e1d6f82e255e72b4030aa5487f0f03200670cc304823134482811d96d0d2108b7421ecb897258a1d1c85482c5e0ef775b7da6cd63b001f1390cb04016be64c20bc77,
0x79200502205b018528a01388e401ebf5fe74138004482390b4473099c9d2424003386618240a04765b4348422dd087b2e25c962874721520b1783bddd6df69b358ec007070881673,
0xcb0401c0b140609019121506eea0e89e103b941d0ef0f0c0019c330c0644897240dc4765b4348422dd087b2e25c962874721520b1783bddd6df69b358ec0074a4b08a922a039d45c,
0xb2da1a42116e843d9712e4b14185e8e8e42a4162f077bbadbed366b1d816807071506f560c8019c3311d96d0d2108b7421ecb897258a1d1c85482c5e0ef775b7da6cd63b001f1390,
0x11d96d0d2108b7421ecb897258a0702c74721562f077bbadbed366b1d800e185a2f5ecb126b1036e32b4fcdf89c865820fa781cdcb523aa58d4897439de853300128610003386623,
0x9a4c526270033866191208ecb68690845ba10f65c4b92c5038163a390a9058bc1deeeb6fb4d9ac7600386168bd7b2c49ac40db8cac229f8407952398c58e2f0e8019c330c8904482,
0x1d1c85482c5e0ef775b7da6cd63b001c30b45ebd988b10c8909a1b718403a271d8a182b8ab84000ce1988ecb68690845ba10f65c4b92c50e8e42a8440e2a7d140004482390b44728,
0x7315d9540838a58e0b003386623b2da1a42116e843d9712e4b14185e8e8e42a4162f077bbadbed366b1d816807070ec50551c55c3200670cc4765b4348422dd087b2e25c96281c0b,
0x1d0409030218644e0b1432a0f144682c00ce198644e1811d96d0d2108b7421ecb897258a5e83874721520b1783bddd6df69b358ec0075a04090417416c604305bd988b1110709ce4,
0xc1a6f141c000cc2fbddd0643200de6ec3200058e42a1500338660b1cc08341f1d12ecba0b4676db98ba64af58ac0860000b685c02000670cc462a169cacba1b4079a59710897258a,
0x3387b42220004066ce0addefc62319eb0da1cf086f2d2b4594b436c7623297fcd20c20000a988c7a10f65b238a3d67b0181c420f1f9aca0840033b06eac7bbb3074018bc25f2fb82,
0x541618399da1a1d0002c66ce0c8582017d08783982bddd2db68b296831078a1f030000ae5c4596c4e2b20650e00016330eda6dd74bd086de19bb684381e1165c32000ae472596,
0xc7653359e090241a07774c86e240033c1633670642c100be843c1cc15eee96db4594136bb95e7020d0c07442974ccd446006785416180c858216bb95e42fa10f073028386c415421,
0x31e873d9a088204b12512a95955138002a0b670cc3565b412c741fd06773022c5606f574b698d3297998940033670559e0b0be842c10b5dcaf21e0e6050780c3e0af774b6da2ca5a,
0x148002ace058cc744b0d596d0d2bc5ff101fd06773022c5606f574b68d81e0abc8301116849f11a899d0a0000b670cc2a3a2586acb68695e2ff88c7e503fa0cee60458ac0deae96d,
0xd0e7b3411050204a27130180429864a544020002d9c330a8a04e02130e8961ab2da1a578bfe231f940fe833b981162b037aba5b4c7a1cf668237906022352e56008000b199f11b3a,
0x14008e6068646852020002d9c330a80850760d596d04b1d07f419dcc08b1581bd5d2da63512b2aa060002d9c330a8a0744b0d596d0d2bc5ff118fca07f419dcc08b1581bd5d2da63,
0xc0deae96d31e873d9a088d81f790602164878c44db20c00008961f0d148a1300300016ce19854744b0d596d0d2bc5ff118fca07f419dcc08b1581bd5d2da63d0e7b3411055e41808,
0xc5623038fbd652e96d0518c6da10780f3d9a1900818110337036200a3b40400011340c0600008741a09918923574844000b670cc2a3a2586acb68695e2ff88c7e503fa0cee60458a,
0x80002015cb044000f05dc81e000607820000533ed60f00023420c0001c200a0000c2e080000c2c070000c0e0600008320300338661505820261a0f8e89765d05a33ad2cc5e0457f,
0x2d02c000a04824000a675941400050ced00a0002c156d05000200bba02c000f41858000f068340014c384c001303dec200007843020f0003f00140004304130003c0f7907800201c,
0x753706a120004424110000c36201204800070400830214c8ae36110002c240c0002c199e058001616cd02c001007038000b0ae5016000805310100002c278e058001611c8040000a,
0x2008040001828200e0481968b75eba00a000503c160c068257ec502cbc080008808081d26919b802000241a020401c66120c08446994b812091b949f00800018240c0e08890ac52,
0x1018240c02063b002000102910020000816010080004034300c0005
]
private def chunks_3 : List Nat := List.flatten [c3_0, c3_1]

private def c4_0 : List Nat := [
0x46030000085e2f000045a2d00008582c00004562b00008542a000044e27000084c26000044623000084422000043e1f000083c1e00004361b00008341a000042e17000042814,
0xcd86600010d2650000ccc6200010ca5900010c45800014b25500018b05200014aa510000ca44000010a2390000c8038000047201000087002000046c36000086a35000046633,
0x15268d00015228b00019208a000151c83000191a8200015167800019147600019067500019047300018f0720000cec0300010ea040000ce67000010e46f0000ce06c00010de69,
0x46a400149a25169051288011d5f488011c38add682e2da155a8950a6526914528a3800904723800901c52d2000a351c3f434800071b81c002ab4ea7d50f08e000152e05000192c06,
0xb758ad09600240a3420a50e902b3105c4f56ae586cd6cb906eff7dbdddae06641da6f962bc12d2600480e1228ea853e98663620ecb7fbe5e4a3420a50e902b315d2d96eb959ef160,
0x480e0a3424b85c2943a409ead5cb0988561bbfdf52d7c02deae96eb3838240903b2188603a38e88001c06c283c21b912e00481468414a1d2056620b89ead5cb0d9ad972bcde2e88d,
0x28d082943a41882ee77ca69c6004814684170a50e9027ab572c2621586eff7d4b5f00b7aba5bace0e0924c1207719a8826364310c074739a8003828d082943a418a887e27b8dc600,
0x7b37d106d0024ca3420a50e90623a14cdae7298012051a105c2943a409ead5cb0988561bbfdf52d7c02deae96eb383812072a1407ac5a30017905830d06800ca63b1f933b5100093,
0xbfa5af805498528748310add6e877ad4d4004814684170a50e9027ab572c2621586eff7d4b5f00b7aba5bace0e0481cd4533693c78c4298007051a106efe96be0142943a40ac4ef2,
0xbfa5af8120a50e9009038842cc944000a3420ddfd2d7c0285287483105cd488433ea02fe5b9a80038351468414a1d204e1b72b813a88000e0a3420d8528c6a359c5ca7400146841b,
0x53401c90343a4c0051a106efe96be0152614a1d2056b536a31c6ea772d118004814684170a50e9027ab570c42b0ddfefa96be016f574b75a2c40d09024ac5c2d4416a0035146841b,
0xa106efe96be0482943a40240e15120819012001b5266d00240d451a105c2943a409ead5c310ac377fbea5af805bd5d2dd68b103424092b974b7112d8007051a105287481586c2ee3,
0x15160b2d86da954c1504800701511805071406a2e39bedeeef7217872690f2e929a42a00654482e1b06c3a389a43cba4a690a8002438a604800533a1a9185b092f04a8809000da51,
0xb0d70a200bce02e774bc040232e676c0a48a32eb705aac3697179fc866b2a510004870231b0050605bfd46fb7aba5bad0150b8b773beddef45400b1d5eb95eb15611615003201226,
0xdcb64460141efb77bd35001b00b0485c66d76ca0054db0796c0012b45702b61a8d9ccc53000e02490049f9b60f2c9bc09b7da0a9bb240b86cf72cbfa6af851b75a02b51331e2cf56,
0xb86b6d3aa07694de00bcdb6e574bc5bedc8d3858ad25100240700928b60162f45558b653b69a8377fbe9b6357c3dcb82172985e0964b000486c83028aaa37a38056e969b79b40038,
0x296570590c362cca004860302d82d82c4c2c179d91556356136f5c2986f11b4bfe37637cc95e72f75cf690a210d71bef173b703f53abd6e9b61a03ae6713443a000201146acf6162,
0xbeb6cda7e2d80400384804812743f271b60f2c81248dddb9ec2e1bda5fef97932dd2dd6829856ad513c1940012bcdd70181c20419c0a329daa389abd12b853cc5bae77837e7f3d9a,
0xb15a44e004804aaf56a89e03e004804ad0530ad5aa2780480120380f89c5662dd55b72170dd70a77fb7146fb74be5e80a05000240274329f896db5183e58dd0b8040009008aafe0f,
0xd692c019fcd6545781c261b11822967b3144c9e271a73290030259026136f88da1bf3f9aca8af0d822967b3144c9e271a7325803218ac5e3ce62b000145466365fef979bc5d51b70,
0x3fa060af12b96c003802c7e267a2111a0a42000fc9a4a80bd5da9d2c800b059c4eaf1fa5cae7f34530004421b6d96b897abd2e7f359529078b182c2e26898fcc1a73bb7d1ed353b0,
0xa88aafd7bbbdc43630de6e6b1bbaf100ab64b586c001f090e00b5c04dbae627a8854557fbe5e4a378ba8411b70b55a6c80e2057ab353a6d2a8b4203e0096822c96e2b0a511880068,
0x2d70136eb989ea2151506eff7cbcdd6e169075e11b6ab257ab00b28902b353a6d2a8b4203e0096821160b0a100880b6fb5d96b8a65b86c3cc4a26196c001f090e00b5c04dbae627,
0x1c0143e12ae026dd7313d442a2a0ddfef979badc2d20ebc236d564af560165120566a74da55168407c012d0422c16142011016df6bb2d714cb6fa96974c3051e9418a5b000e03e12,
0x65f2b851348011c23bf5eeec55b059c116eb85d2d37a0a84418fc34801228e67840cb65759b0f083bfc11e77c53de59b7407dbad967b9582f08d3280080667599400c561a80c400,
0x363a6fe10be5caf378ba046dced07aedcd31561a4001211d44d2330ada6df7337dc03775bfde6f8690000d677fbc5f0de00470483f512ad82ce230a021a1272692958690780df17f,
0x4f28202fe4eadc9ce06e22444d67c0b0ca0032aad61017f3349c65001964c4d253f8ca00b7dc2e66f3a0003e3802d76b9580bd4a854da2d28e600472c940610408cab60b3db4d20a,
0x286c077fbedf0da1b00014541bbe5fc3600198d82b69b79d2e77537de4377cbf85400051c028d87841dfef979ba9cec367288406674b4d882a0d46d4af14db9d2add4507d080e65,
0xc30acb000443716e7f97b585e880060044020360b6f2fdaa7764d6d709859abc369b15a0a26651000090e00b510a9b42e2ddc9cf7761de59effbd28df37c760007c135c2886cda00,
0x1c2c50f2246000921822af52e1800014033d24a20003a50ae97c7721b3086009dcea72ba390030a2bc7e1b1272158030088271225e2f016da3a583a94b65aed5e9b4ba01ce6b0595,
0x46de2e76e0781c1a1005222702e4d28d7b25662bccf18170000a383b20cd97fbe1e0e761b39442b52a6d2a8b4203840148c672153f22440000f2f17808e4882186118ce6aa68e400,
0xe00a763c1cec367419b2ff7c28de6ea74b4d891b78b9db81e15a95369545a101c14181710e70a64d3305c001c014ec83365fef87839d86ce510ad4a9b4aa2d083179ba9d2d362,
0x58a9a546700016773a5d3f6165c27c14b0001c014ec83365fef87839d86ce5119c36f3753a5a6c48dbc5cedc0f0ad4a9b4aa2d080e0d08028b0724e8ba753921a61710e804189e2e,
0x468cc20652f950c20a4f4344257171f2369d2c060e5369a99c5c0043a159c72000e00a763c1cec367419b2ff7c28de6ea74b4d891b78b9db81e15a95369545a101c200a50ae99ccc,
0x9c90d310e804149e18000147076419b2ff7c3c1cec36728856a54da551684070802830729a99c30004419cce00028e0ec83365fef87839d86ce510ad4a9b4aa2d080f79ba9d2d362,
0x4707ec167b6dcee56f19da6b9621700070053b028d87841996fe7330950bf7cb0de6cf75289d020330ada6a562a68351b4abc516e742b701c1e2e932ad610d66884ae7c0c4e8b04e,
0xbddd8ae17464c1464954b4cf000daed36435d70d401a1d066d15953380046833b08c004e5bb70ca00232799e5800048d803a8dc2b169aed88ae00bf5eaf01bbe0ceff7401db88600,
0x89a50a3b513b4ba863c221f6f75c2b6603b0017048605fa20003a50ae98286000e00a6d0648e327c428e942ba9bbb10c607e30842850050282b142800704e244850600368b4477e,
0x31938843f253f028000f84846330a9beb9511384c003802bfc261a17811eead9045260473f041aa0400238246d16d82ce23bf5eeec57bfdf0a35dac5441579ba5b81e73040305c43,
0x46a2e2f2b149f51035006533267d36af5db10d01b6db4d9edf5e2fd6657519bd109c01b1d90d76db70106800051c08efd7b5d2e130142a8b8266dbb1e0182d2b81260601f4624533,
0x155168d39d84066d5408ece43b6dc80600028e11a8b2a8cc6c0921dcedc0f3800cec180ac3a000aa90809e5c305364540a51ee8b42038d49cb75db34e29d1a46d080300014aa18,
0x121823122279ee603e6b9f884691dd02664e210005c13368b42e23339086c4d210000acb6d0a4fe7d6019c008e1704cda2db059c477ebddd8af7fbe144e6080610c22421f929f836
]
private def c4_1 : List Nat := [
0x1c014e02a33100da510bdf3737fddef084004700ec023b38bafc4309dec226dbb0305a57bfdf0a27304109f6045c010008e028e0062e099b45b60b388efd7bbb15eff7c289cc2e5c,
0x287c842dae06ef375059c05409b75cc860e36900cc74b5592bd59a9d369545a101f004b1104460f9802996cf4270002405380a8cd51201ceb162b4108661baf5e6c975b51d08400,
0xf8e2b81bbcdd4e02a04dbae64346908160e36900cc74b5592bd59a9d369545a101f004b410882210271bce2f05c2d10f24270000a4e38198809a51b9e127e38801e8ec4d1bc0038,
0x15026dd7321846b81bbcdd41640331d2d564af566a74da55168407c012c4402411c4c0249fcdcdc9e5f43452217a884006038cfe6ea03880176b94cc08c225441c40045391bc0005,
0xc012d0422c16142011016df6bb2d714c60d1622689ece5c1c4427299165068100014706d080a8e4aa559623e7200014da10154365a81561fd06d639000701f02838842d271b42070,
0x3a5aac95eacd4e9b4aa2d080f5c04dbae6430760096823920e271f691e8c8295e21c00380287c842d271801c0bae06ef375380a8136eb990cda40331d2d564af566a74da55168407,
0xa55168407ae02c136eb990c1d8025a08de22c16142202dbed765ae2993861242e09102491e48174a138884e48726ab92ac56930052210007c0a3838108162d18100cc2a3686ef375,
0x368408066380a83779ba9d2d564af566a74da55168407ae02c136eb990c1d8025a08de11270c0c08124c8174a694084001f028e0842d368408066380a83779ba9d2d564af566a74d,
0xa101f004b4108822302caa948d22c8000a1f1c1085b5c0dde6ea0b380a8136eb990c1c6d20198e96ab257ab353a6d2a8b4203e009682081bc431e5192552d1108003e051c084842d,
0x2b13cb6599f0801d5c04dbae643c012d0422c16142202dbed765ae29989a4293fa6d7ae82818800380287c842dae06ef375059c05409b75cc860e36900cc74b5592bd59a9d369545,
0x270c2590c1013d007e2b16daa3e2ccf8886230a8164e9310007019232f64244220003e38029085a4e059b42021380aa590c40100cc1bbcdd4e96ab257ab353a6d2a8b42039f9aa3e,
0x36900cc74b5592bd59a9d369545a101f004b41040605b2caad3c44679c400380f814424216d703779ba82ce02a04dbae643071b480663a5aac95eacd4e9b4aa2d080f8025a084410,
0xa101c175c04dbae643c012d0422c16142011016df6bb2d714cc0722d964483038911a4c5149f510240013c78c43900070050f9085a4e31090b821ae06ef375059c05409b75cc860e,
0x120b05b7c2ed765ae29884c45c301c8b659120f8e2ab4f161d31f3082c00609920c33298b220fa710007c7005381085a4e31170420e20198546d0dde6ea74b5592bd59a9d369545,
0xd8001d7b07000177e070001223058000a701502d1aa804db88773048003e051c1c0546620038840b168c0135c0d9b49d6ebc842e775219d0236ab257ab353a6d2a8b4203e009622,
0x1c014aa8b39d86ce76365fef8510ad4a9b4aa2d080f804690ee76e07840140d110080d82db8af6a27d90b35d95d5e6b4da00100016092aa2ce761b39d8d97fbe144668d248f898fd,
0xdb6cf5fac0ad4a9b4aa2d080f80c08281a1e1ce134f89d063f35950f00016091c014aa8b39d86ce76365fef8510ad4a9b4aa2d080f80050374da0cd65457820f0e4a5a5030001609,
0x3808021b06a348773b703c0dab086b834758e0cc8b0c3d91dfa2020862793d1bae57b1732140d0e20f800700505824aa8b39d86ce8d21dcedc0f036acec6cbfdf0a210d7068ea02,
0x3ac708a4720c31fa202b1ec3e2126ab92acd6e0d1446b91804000b049551673b0d9cec6cbfdf0a2330c236732b52084000b1c0240a1e2aa2ce761b39d8d97fbe1442b52a6d2a8b42,
0xb9db81e1006898582fc26584fb7ce63c57b4c4e08ea39d868f5ba9068001605048e0aa8b39d86ce76365fef8510ad4a9b4aa2d080e020086d1a43b9db81e3308028300d036af5c1a,
0xa2d080e0a019bdbce470a980600058241a012aa2ce761b39d8d97fbe144668d01bf574030002c700504808aa760522ce761b39b2ff7c28856a54da55168407c06070787c66451a43,
0x680406352aa2ce761b39d8d97fbe1442b52a6d2a8b420384030842422510d6148ca32060001416091c1551673b0d9d1a43b9db81e0d036acec6cbfdf0a210d7068ea1e0ad4a9b4a,
0x1800060909818000204d9c0400008245c03000051d60010001605048e0aa8b469d8307336586ff67be10ca3730adbaa40fa6d2a8b42038081a01018d40d235d9940200058e01205,
0x857426000881ae811000400c02288400010bc844001005df0200006dfc20000681c02092b83400071681c00070b83800070603000030880c0006075d81a00031b40e000100c1643,
0x824087802000140d0801c0a0e0400c18090081876850a3518e323ea7510867d9e01e000782814000884aa20f000081e020004010080004c0f58088002202b70080010039cc2000,
0x22e942ec2e0e996da338a4fe7d3baf0dc547304800080500c0e050483808ba50bb01e116a31cfa294403c000d00a0c9a110002406060682014045d285d8601d2141ec20e83c0006,
0x3e1ea629d9c28d24a582bdc1e120002c0a0e0213c78ca07800080f020000a0e0480c1808052e874a1761801e1208cdcdc9e7e0597c4f1e3181e00018401205058380e02040281e69,
0x93b4a85f9f47c8c0f8404c24000701c12a924a8da6130002c7004070140e0f09c68d4410780004080628d4af7098002009018e00a0103034160403808100c349b93cfc2fcfa3f13,
0x8100e0b048380a0c0402806120784c28360a8f8bcd9630a02efc768651ebf07800ba255f85c00030102018137dbdd5a1500020060c0996928fb0a0001210040280601058e00869,
0x3c83df8139a32c8a472841c280008014120e349744ac75e1402600018301001030340a04058e01f1e891ecc7300904df8161e8fd7a0f0003402442504c00070283808310e1a82400,
0x9800c24030002c080e048402a3e2f4d26669038007001058100a10038241c080500c1f1e891e428163484da8ed4d80c00010201c160e9f3694816000e002080600c080b0283a3d12,
0x30480c00098040c0d03cc00c000883cf211000441e630a0001e113d84c00070281016018904400071c02c02048f03c000a0381c0003088280038058100a0d030041e078f448f663,
0x2280c000101a5402000080d5c09000240e0a0b01c000907014160a65814000905038080b9a0100009058100e019f0040010018280a0e0885026091c034d2b94caed8f06919901200,
0x101014a001000040c140980c22340080012020382018f801000080f
]
private def chunks_4 : List Nat := List.flatten [c4_0, c4_1]

private def c5_0 : List Nat := [
0x8542a000045229000085028000044e27000084a25000044824000084221000044020000083a1d00004381c00008361b00004341a000083018000042e17000082a15000042814,
0x10a84d000189a4c000149849000189247000108e460000c8c390001072380000c7035000106a33000086631000086230000046001000085e2f000045c2e000085a2d00004582c,
0x14e26e00018de6900014dc6200018d26000018c45f00010c05e0000cbe0300010bc5d0000cba5b00010b65a0000cb45900010b2580000cb05700010ae5600010ac550000caa54,
0x193a93000113692000112a9100009280200009269000009248f000092278000092077000091e7600018f07500014ee0500018ec7400014ea7300018e87200014e67100018e46f,
0xdaebf5274d09803778bd1685a2817dfb3383c96271790c2e5f019fbdea08c74000196006000195ea20001954a1000194ea000011480400011469d00011449b000114295000114094,
0x5d6e372ba0140a0017a17659dd66950a00d9ebb2d9cd269b599ed965c5ea7006808d7bc06171792cc6673e8552002f57fbf5ec8e47000d77c350052e8945a518946002f0c779b9,
0x214f80186c6e330e699d80276a3518027635a0cec013a9f4ec013a9d852733a000d67d41a2d3699471250a7f3d0016784b0000d67b4151d4aa21714ce6993ba34fe84af0007380aa,
0x518006a9206890124e27c40243137c4e0a7c3446d2600518d6745413aab7e1abb816d966b005ea358ad57ea6579ea480035556fc2e540e3d9c0e8359ac0092499dd88770045a32cc,
0xaf83825bc03de08f82068b4b45e8d61cc18edc653679bd76934dacceecb2a2f880006aaadf86aee923989ca81751d92d570ba0480e0d04c419e3774001473aa8d5ebd5dac95ea73d,
0x44220013a1a9504eaadf86aee05b65982e9239a8ec96ab85d0dd3da9d66be0e0383413109f464c07e8d414d310004e86a5413aab7e1abb816d9660ba48e6a3b25aae174374f6a759,
0xbc11cc183c41504e1abb816d9660ba48e6a3b25aae174374f6a759af838240d04968d3bdc76eb29b7cde9111a6cee5b2b9017e2b6585d6602f67735a757d016323e3400d9eb75db2,
0x898b626009d0d4a827556fc357702db2cc17491cd4764b55c2e86e9ed4eb35f070240ecc096f3737823834743c8b183071a82e24fd1316978e990da65b5d9dd3458013a1aaab7e07,
0xdbe391195d367626009d0d7105413aab7e1abb816d9660ba48e6a3b25aae174374f6a759af83825bcdc83769aed36772d132d1a77b8edd6536f9bd9693591a002481a0982e24fd90,
0xcee5b218ac2e02f67735a757cf37cb18562b004e86aaadf81ef0473060f10541386aee05b65982e9239a8ec96ab85d0dd3da9d66be0e096f373b506ebf519f8d0bce997dec4f7469,
0x16968bdaec3e9b1d9dca657362fd26cb5822004e86b16881504eaadf86aee05b65982e9239a8ec96ab85d0dd3da9d66be0e0901ef00d1207012608997b7b19dd1f11bb782a20d3a6,
0xc38b71d94cde935812de65b2b9017e276583dc18056009d0d4a827556fc357702db2cc17491cd4764b55c2e86e9ed4eb35f0704b7807bc11f040d04a4dd02229b306c3715ee27db3,
0xbb816d9660ba48e6a3b25aae174374f6a759af83825bcdc834bc2bcee9b5db3da6e0e82b004e86a5e2a09d55bf0d5dc0b6cb305d247351d92d570ba1ba7b53acd7c1c0d03de08f82,
0x51d92d570ba1ba7b53acd7c1c1215ef77474d36740f7823e0b0e22251103d3b12070122fc9e57378fc769313acc2602f67735af56af1440036fad446c76c74004e86a5413aab7e1a,
0x1580274352a09d55bf0d5dc0b6cb305d247351d92d570ba1ba7b53acd7c1c0d03de08f829de1d279bd26af63b0442200194c9e385493004e86a92069504eaadf86aee05b65982e73,
0x17e2b65b0c2eb36d80bd9dcd6be79be5dc7b0480274352a09d55bf0d5dc0b6cb305d247351d92d570ba1ba7b53acd7c1c1203de08e0d15ef77474d36772c88db1830789c7e432a2a,
0x6f38d0612004e86a5413aab7e1abb816d9660ba48e6a3b25aae174374f6a759af8382407bc11f053b06890380911078884a15958b469c1ef711ba49e3b6e74cde9b499dd5e5b2b90,
0xa107000099d4fc380004abc24001a870a8aa496fce6170d0242422353d5f6f845024003504aab7e1abba48e6272a05d4764b55c2e86e0e3adceed44888003504aab7e1a2a09038df,
0x13d86cc5b158000b6cb3d229a27b2d9ad45bb0d6c4956a7542a949ad1b8e774b80a4014db056c494eaa556b35a4257c4e00149c6a75a120006a090d2c37fc10d0003946110003835,
0xceef7079616e27206b00024c66c36c2052001a824441c0d5dc0b6c14d0e813c9c85c574ca9d64a95bad554e74ea395cdd5fba596e16a0b802cf60b0d98b654004e83967314f68e24,
0x719f0dc000b8b8201a149a9f0f77d8f0547c6d1ec001717068e26a7c3ed1477000d434de71a0ce20004ba9d8893321a286e0060a778749e6c4246de69373acda6cb5db7dc69b7460,
0x69bb06633000882e2ea9d64357700dd0b687afdc2d6543718800229d5327a6211000441c048d42e2eadd54201a15d9a994e07a1ea748a3d6a860a06d02793903de08e6b371dcf6de,
0x36028ac5aa3e0f7a27c46eacc93b5e6ee1a408eaf6db0360002b7823e0a764c230842e2e081af0e5e49ef737bad26af61b6088a5a63a1e3e0d8001a9882e2e083d5be3a361a9ce0a,
0x5158b05a349be8f81de89e77bab35aee01139edab9b0aaeae9fa4a4e728796a0642798a9ce140f7823def0780c415527aacd688dc000e18835770b806e8100a8848c4cbc11f053b,
0x2b16b07bdc46e927b6cdec349ab360002b7823e0a764c109af0e5e49ef737bad26db57b03b80066620b8b8206c373b0528908bbcd8000e0d41379be86aee05b6da2c41700dd05c10,
0xbc5f0ac5a23e0707bd9de237493db66f61a4d5874002204870661abb816da62b45882e2ea9804206c353ed068a3f3e214113998eb95aaad841c57a3d3816f20a884997823e0a7677,
0x1086aee1700dd0200a2b16a8f83de89f11ba49edf37b2d26af59b007edacc11b5dc02a001a88835770b806e81002db4c568199b1c67141a28162b125aec37007045e8150e8849877,
0xde6f462310061307802f8cc01abd5690ab9cc065b0990c489c00220d5dc0b6db405c5d5300dd2b221b35aee073ad5841c1108054ee15000704f5fa395c42000e056f047c14ec9846,
0x19000da3c6d130001c110246a171706aee05b6da2c401ba54eb221b35aee073ae5569f5ab095e9343a04f27207a3d38160e088748cd6958dc8521230006a1d0b804a2538e91801bb,
0xbb816db68b1006e953ac886cd6bb81ceb955a7d6ac257a4d0e813c9c81ef015bdd1e9c0b3711c6789c803823b8539570010d96b74d9ecc64b1785cbbd9c0ad2f8013aba62ce20432,
0x1a82438220b8043a1abb816db681754ee95910d9ad77039d6ac20e08d8ab9552bd1e9c0b0853e9343a04f2720723132565328c38c6da1d4b564bb4fba4c4001887044091a85c5c1a,
0x368003822048d42e2e0d5dc0b6db45880374a9d644366b5dc0e75caad3eb5612bd2687409e4e40f47a702c1c11219b1049e709b000350b804351f91b0cd8001acb1ae4121c8c8600,
0x39d72ab4fad584af49a1d02793903854dd47a702ef047bd8cf13900704770a72a9183a10264aca2538718db46d3165b65add3674901e1917c9434281fcd8c482114680055a594ac8,
0x2bd1e9c0b0a9ba9f49a1d02793903de08f7b19e27200e0804771b2d6e9b3d97cb676250c5b9b00035008ba4f2e5698800310e0886a090b8b8357702db6d16200dd2a75910d9ad770,
0xc004365add367b3192c5e172f96ce8748c4c95944a6488707894631917cc423283108a6c1a1fd1cc71180062350e08812171706aee05b6da2c401ba54eb221b35aee073ae556b561,
0x5b8c8f5319b994680004cda606519000621c110d412171706aee05b6da2c401ba54eb221b35aee073ae5569f5ab095e9343a04f27207bc056f747a702cdc4719e27200e08ee14e55,
0xad584af49a1d02793903de02b7ba3d38166e238cf13900704770a72ae0021b2d6e9b3d98c962f0b97cb6743a342328974b7311fc647a384c5fc44190001304879fc8c0004984b904,
0xe92c3e45231327d0328918001e22129884c000243a1717068f47c3842c3c446211800094199503111a000621c110d412230b8b8357702db6d16200dd2a75910d9ad77039d72ab4f
]
private def c5_1 : List Nat := [
0x8ee14e5e2a8767c5129c38a000188d438220488c2e2e0d5dc0b6db45880374a9d644366b5dc0e75caad6ac257a3d3816153753e9343a04f27207bc11ef633c4e401c11dc29cbc55,
0xd39646522900012501185c5c1a542d16d0d2e00062350e08812171706aee05b6da2c401ba54eb221b35aee073ae556b5612bd1e9c0b0a9ba9f49a1d02793903de08f7b19e27200e,
0x5854dd4fa4d0e813c9c81ef047bd8cf13900704770a7cb04365add367464462fae83a444e99e046390e7b2e1e62a3c9455c0663258bc2cd142fe2e08c6926219497ec29410c0035,
0x19e27200e08ee14f96086cb5ba6ceae93a1d2811046558118e69213e4d486ac533220e3e1f00062090e0886a1abb85c03741754eb221b35aee07328016db68b1572ab5ab095e8f4e,
0x4599c7c809690d18ff032863c230031a028f2180062090e0886a322317cce171706aee05b6da2c401ba54eb221b35aee073ae556b5612bd1e9c0b0a9ba9f49a1d02793903de08f7b,
0x118d00b6db458ab955a7d6ac257a4d0e813c9c81ef015bdd1e9c0b3711c6789c803823b8539570010d96b74d9ecc64b1785cbe0a778749e6b4427d86d8bdbddd65b3a322317d3aba,
0xa7838af47a4d3a860ba04f27207bc11c2a6ebd8cf1390dc6c94fad2ae9b019ecc65f258bc288cd8467e3915a0b000c43809110d43a50251103c1abb85c03741754eb221b35aee073,
0x43dc2d654ad034465324481fe2911800121705a1cb61a8a45da24211800a237273442a0018ee41c001107012311a85c5d53ac884357700dd02005b6da2cd62b5dc02273ae56aab61,
0x17152b755a751c1548a1d02793903de021b407ebaa75a0691cd77b19e272196cee9b4e85dc18148a04a1e098755c0ec2a2327c8052689505400220e854ea600b8baa61abb806e80b,
0xb82d0e5b0e868a7148ba344e001107012753006aee1700dd01687b85ac562e2a56eab4ea382aa75a06842410a149aa5423000c4440e1a82438640e8a835770b806e80b43dc2d62b,
0x928542a00070886a1c18824160f0d5dc2e01ba21ee16b158b8a95baad3a8e0aa450e813c9c81ef0470854eb40d35dec6789156432db4d76774c85dc1d43a278508d00376e08c0009,
0x48742e2e0d08c2afc8612c3e4526054001c1103812350b843680b07eb85d530d5dc037443dc2d654ad034575baad3a8e0aa450e813c9c81ef04735dec6789156432d9dd316d7118,
0x5c004000e110d4121c1886aee1700dd01687b85ac562e2a56eab4ea382a9143a04f27207bc11c2153ad0341e6bbd8cf138fda6bb4f9fcbe572390cee2c4ba5c06b30bb2306e03e00,
0xbb85c202e00dd2a61d0583cb687da6bae1a7b58aca95bad5541b4ea451e860aa04f27207bc11cd77b19e243e2a11857201e2212b2d9dd32176fb8301d549bade80808c1622821315,
0xb400c2800095943a000bdbc34000908424000a5cc2e00075f42a000084ab0120002eec140001ef20e00004920100004720d00004400b000042808000041007000881c1c1a8c4121a,
0x2cd3a8e0c0001c44010654eb41408862f047c14eef633c424f342f1507f21892c168dfa2deeab75b0db0600022008c41953ad05023b8cb2154e1f00034280b2a5aec370b95d2db77,
0xb0862d010b7028002200892b54eaa0800007c18cc717bbc07c000e0617b7a55bf174ac6fc1eeb11b6c76c32babce6903000110681a010e032a75ab08601f68b4db6c605ae5deaa2c,
0x9de1f7b9337e6b75a2db6ab601800030625d2f6f41590cbe7b4dad3a6e86075d96e014000703038070685cab7e0fe231d952f6f4ba0fc5624145637d1f0bbac01d2f7a6bc674403f,
0x888381d05852b420a9d1c5c59b55dee1740a000620e0602b70a7c80605030bf07f1189c716b2bbdce6eb49b6d66c43000188382a0cdc02b65acd26732b8ec407efc4726de3021b,
0x384430587a3e9de7a1780002351e108812115000100906b3d92531480022071a82d38a8784718027000d416b159c70480008a9556ae8388c001dd9884001118ee03a000a0442200,
0x442c361b8a98b06511306400070302201080c014182c0a2fc1fc4e432f9ed2eb363b6dd6f4277702db0561b178a8643418b4862000402db0db460c800010601c687a7b8c4000c,
0x13b220ec020c7c04000082c12161b0dd8aa2263121c4f0b000420e06044103005060b028bf07f1390cbe7b4bacd8edb75bd02008621009ddc0b6c1586f5da7cf8c852d232999b032,
0x91010002107030100d088046a0b18840600a0c160517e0fe272197cf69759b1db6eb7a13bb816d82bd769c37785267c040419058521e2213144a162c78a2796a318687c6ec904624,
0x4cc8c48001a8352a9b9288c0021070302201188a0600a0c162fc1fc4e432f9ed2eb363b6dd6f43629251135da7cf84ef0a401010204c484bdfeb933349ba533f4a43c00008d544a1,
0xcbe7b3fa5d66c76dbade84c3777bc015496c158c40404118786c3715059212f5cc624a266a8647b00808e8f51d90c189eff1209d52a86c80800080483590d0659f44e00008d52e9a,
0xc765739a3d56c36dba653397810000382a11060741402d96b34a182c67b2f90c487efc4dc0e1f1d95ce9e1281602000420e060241a0b008d42208056bb4e182c0405030bf07f1390,
0x7054220c0e82805b2d66943058cf65f21890fdf89b81c3e3b2b9d23de0542f02040ec1648810000e0a87418110682016090c1601402d96b34b9ecbe43121f23de037bdbf1370387,
0xf91ef07648df80ca0263259a53030001c15088303a0b06804120a016cb59a50c1633d97c86243f7e26e070f8ecae748f784c1d9221bdee7347aad86db750f032f09933991440c00,
0x500b65acd2e7b2f90c487c8f780ddf89afd7318c2a000e830220717860b00a016cb59a5cf65f21890f91ef01b46235fa13000383a0c08834100b04860b00a016cb59a5cf65f2189,
0x2c02805b2d66973d97c86243f7e0381820a03c25098c96694c04000e8441c080582418070c1601402d96b34b9ecbe43121fbf1345e136685514e27bba8d407000383a0c0881c3058,
0x8e40200008d207000085a04000084a030000c0404010000b6d030000c0502800077703000381a068042e2c2c80e8f691053ac761ae5a2ab6e1700c001d060441c0d0402c1218,
0x800020f008000212b3004000102db002000a0880c01068b90f53b456ac2010000b4a020000c059d01000060cca80c0003c780c000303e2406000187c0600026f408000183afc03,
0x80204dd004000118004000208ed804000087764010000762020000405ac
]
private def chunks_5 : List Nat := List.flatten [c5_0, c5_1]

private def c6_0 : List Nat := [
0x84e27000044c26000084a25000044824000084623000044422000084221000044020000083c1e00008381c00004361b000043219000082e17000042c16000082814000042613,
0x10984c0000c964b0001092490000c904800018824100014804000010783c0000c763b0000c62310000c5c2e000085a2d00004582c00008562b00004542a000085229000045028,
0x14e27100018e07000014de6f00018dc6e00014da6d00018ce6700010be5f0000cbc5e00010b65b0000cb45a00010ae570000cac5600010a6530000ca45200010a2510000ca050,
0x9349a000053299000093098000052e97000092c96000052a9500009289400005269300009249200005229100005209000018ec7600014ea7500018e87400014e67300018e472,
0x115c040000d5a030001158aa0000d56a90001154a80000d52a70001150a6000114ea40000d4ca30001948a20001546a100011449d0000d429c0000d3a9b000093802000053601,
0xd46775d963a2e401b6dbae0017abd872eeb70001978060001576050001974b60001572b50001970b4000156eb1000156cb0000196aaf0001568ae0001962ad0001960ac000155eab,
0xbad2ae544b7aec444bb55927200a5d15761b10122714a9dd0e7cbc002ec2737db4e67f3c5d802813d9c4ea79379f8c57600a4d3eaf56a89c694ba0015f6a70d96bf559529e6f45a4,
0x244e2773e9e50d74bca892c4419badcee36cb357ebb58b20dad5709f80037b85c05840489c4ee7d42a453eaa19ba92c445237d6ee562b7da2d56eb21cebb569e00178522b1b4df5d,
0xc96071986a0000533f0706f70b80b4f179512588833753adaac95eac0344a0903ddaf17cc06131590cb67747a8d7ebb5467d2e073f86cc6332540005cedf70b91d4ea000dee17016,
0x49805ac010006f70b80cdd4444b0b122713b9f4f286baae58ad0bca89d6d564af5606d6eb904b69b114eb04a0d9f8381207bb5e2f980c262b2196ced0365b52fe934daacfec33067,
0x495e52c000dee170169e2f2a24b11066ea75b5592bd5806cfc1c272fe2b4d91cfe6126000dee17019ba8889616244e2773e9e50d755cb15a179513adaac95eac0dadd720901c1290,
0xb257ab036b75c8258bc56184f81da99f65ae4d0027e0e0dee170169e2f2a24b11066ea75b5592bd58068240f76bc5f30184c4e3f2d9dd188353a8d2a6b3f98c8e2f15864b609e77e,
0x1b5bae412da6c75a0d9f8384e5f49e9f57a1d8668cf93c0e330c930069753afd76af55a644a2400090dee17007bb5e2f980c2066ea222585891389dcfa79435d572c5685e544eb6a,
0x1112c2c489c4ee7d3ca1aeab962b42f2a275b5592bd581b5bae41206825620555c4c0a000486f70b803ddaf17cc061033751112c2c489c4ee7d3ca1aeab962b42f2a275b5592bd58,
0xb5592bd581b5bae4120681eed3f07024a257372bf6aead92891379cfdfb3183c961f18f3006171786c51b9ac000486f70b803ddaf17c259230581bf2b6f2e7512ac001bdc2e03375,
0x70249c5d304709c000dee17019ba88896169e2f2a357ae58ad075b5592bd581b5bae41206cfc1cab6b3ce8093c8ed731b2cfa2556000dee17019ba88896169e2f2a357ae58ad075,
0x4eba8c0005586f70b80cdd4444b0b4f17951abd72c5683adaac95eac0dadd72090341207bb5e2f93f070140248a024f6bb244e7f31914d3592d82c0b4afd792732d4c9d73974013f,
0xbc93924987c13800602e95d560500b49964e2700037b85c01eec092e944dc169e2f2a24b11066ea75b5592bd5806cfc1d57ae58ad036b75c82457daec9139fcc64b1987c1dfaf2a8,
0xc0e31ad87c8e0d317ebca49f90046974001bdc2e033751112c2d3c5e546af5cb15a0eb6ab257ab036b75c8240d0481eed78be4fc1c5d2895cdd81dab5b6489cfe632591c661f077e,
0x129bb23844d627538fd265b3a8d0006f70b803cfc1c0951aa536d430000af404995c005da025b229a2e803244e0dee170169e2f2a24b11066ea75b5592bd581b0240f76bc5f0a26e,
0xae58ad036b75c82457daec9139fcc0240f76bc5f30184a062b22920006f70b80b4f179512588833753adaac95eac0367e0eabd72c5681b5bae4122bed76489cfe601207bb5e2f980,
0x5e54496220cdd4eb6ab257ab00d9f83aaf5cb15a06d6eb9048afb5d92273f980481eed78be2352451c0b5b21915c8a452000dee170169e2f2a24b11066ea75b5592bd5806cfc1d57,
0x3001437b85c05a78bca892c4419ba9d6d564af5601b3f0755eb962b40dadd720915f6bb244e7f305d00938520465e480f7604e31258728abf077ebca89e0ed45a2c001bdc2e02d3c,
0x2000121b10088904bdc4f27e0102ae1780e038583351bb5d6af783ad72f96ab1592d15eac0346d6eb90489c57daec9139fcc174c0290232d16255f645ad82c0df95b7972a880200,
0xa9cf42d3a9b8800005025d29550aadc2d564af5643745a654aa757ac575041b00148ad5bbad8ae568b706c0199c9b5b0d91c6660e412006cf61a9d56b857b20480009440280002bb,
0x9d5067a290009f6a25108503c3cbb6caf089be67f021211000362c37dd44075acdaabd640d8000b4aa85d2e36cb35803673ab56840522b576eb643ada8360002006a94ea2d1e9941,
0x4ebb49b2cf0782579c15f844001088b0779bf088002b1486cb45eaedd6c675b45aacb5facd60407337dbae41b00014034aa95469816a34de833a9e8ac000500d5d75520b5326f46,
0xa8d62bf65b35a5116e1b000de56badc8da52280348073cc0a4376ecf5742169b203f4809d56d7602dda0940178108944f7cdae036784d8e27598fd365b419ccd68b27a8c6e204467,
0xa9562bd64b5daacc28b054eb44b00100e629b7576d364148016eae050344ab1c9420382124e32ff86c2607157dc8de42f760b8015c0a04285d84800014ad753adacdf7236d28a428,
0x6b0b7037c270032f92c65e30d8216df2fd80bce10838acb64096000e126f381be8b40009d56d7602dda0240001a95609675ba86459ba5c5d373711ddb6bf67b3586d95a1454c5800,
0xb95d43256dd2e37229000c4816e14da4a5641057ab229000c76c3100098e375ac1d6bd64b4daadc2ab91400051bc5f302d6c81bb2f96c91071979c3dfb0641005e3499d259457390,
0x19ca2493fa3e125100154fb0135000d46919b6cc00038d60a16e2d5a6bf65280000e0b082412a997017400014a009311101002f02dc0df0ae00020a85236165169829000048029,
0x16516bf4cb309ad7753a9c80001298f05428081461e7f23a1ddc5f00004a63c1504108833e3ba584706c48a2001397c9c27000c40267049240f760c84ca2e823c641d1b1397c9c49,
0xa0cf6753703dd8444e0499cec57da61b638cd664b4d98cf8800005008c450ba9cd4454100714cb65f394546e8c47b4e1e070c981b3753d5ca3a502f8000a04142ea735139a206d58,
0x271304fb5d2e7f3394c70ab106025e7747a8d76c83d79bf60c931e922190717248000a285d4e6a2501495c00051880450ba9cd442072b7142d229b283ebf59ac54c1a40a60828c0a,
0xc800083100840403b2916a8a57089cc122ca6d328e0ba0cf6753703dd84e4eda930927020ecb3baed1ea092000081062101014a8a5a2b9cc594c05844123ba6d1e833d9d4dc0f76,
0x14064520e2fc423251148000831008a83375b90a02020248eca45a87c428a573fa3c227383024594da651c17419ecea6e07bb13899174291dee290000432262b17b74b814ee4e43b,
0xab34eba18190cc6a37b24763d153c20422eb219466d356306000110616c78a7572f594917d3f98c5100004a63c24a11067c8a4acdf124791ddcf1119d20e23000c480710d9240001,
0x650680001070a4565611c64301800010934512562bf65b51d6ea262f530582b000a4920e2b062eb6a3a8600004a92f28b51a60904800028c4025b298f2cb5fac1b4df4a15d42a213,
0x4521a6418000045249239162423000c40a01070a45656ba9bee44936d2aa156aed8ed16e089d6d565afd62a20cb206c26182d94c7919698c86e1a7e8c2247f219466cb5633b13891,
0x58ab8ee68760fc2e673b4842e00038294e9b6d144012668a5c6a0001b1a06cd4b86800052d8f01c29248acac6d37dd695723a862a16aab596bb5fb1d62d151b7030221a11bf5f28c,
0xb20406d5f0783481597dd4c7c1d1c5328d419ecea6e07bb0882e0362b0a5aae6540520797000c0010050d81a07bb088ad7537dc8a4201e1442e904cb69c0ae3cc042e000682994cd
]
private def c6_1 : List Nat := [
0x65cac768b7045fa150c08e1b196988461308920486350b80002150e87daa1500014ad753a9b69452a880ce672ac5aabf65018000a3100949755db195aea6fb91b4156e85da6d165,
0xb1b4501b04030ad75b914a955024d5abb63b45b822fd0a9d6d5640782834480b8f830ec7d2f42e004e24594180001462013680c501b2b5d4eb6a2952aa049ab576c80f241bc2c08,
0x9d76c80f0bc65a6320d000a85c7585c0001189b4a4381e8bc52d30d8b82c00028c4026da5540ad7537dc8a4030605850490dd58115db1da2dc117e85c703d17b4c0600028c4de03,
0x3694814160d1289a170dba1cc202c03c78eb0b0000a310d134941636d2aa056ba9d4a40a041006d56b5576c80f0bbae44580b8000a3100858db4aa815aea752902852490ddaaac08,
0x8e87c00633c3e4340018804ad7537dc8da520506c2028149c86c20b7034785bb4d96bf59a9d328d419ecea6e07bb0882e63759e8f0ff0b800621b083d5c8f43605c00312b5d4df72,
0xa505c80522b5d4ea36b5596bf58a8832a156aed901e080d466287c42be43400029b6941720148ad753a8dad565afd62a20ca855abb6407820341f7c996640343068003136948f869,
0xb516ac8230001414522b1b4de170d5d6957220232a036ab3c6ba11b1dbad02100014ad7537dc82e401b148db4aa855abb63b45b82275b55901e0805069d6f14521a641a00014026d,
0x15828ac6d75dd6940f3ad42d556b25745600150644175b908000212996dd62e000ecb4e9130004223148b8c621000c4484915d60775e0d88c4c75ba88c001014995dcf4370b8002b,
0xa2890462815064e575b95b8a169a6596a75fac890000410948b54511840541914dd6e457398b2980b1318ccaf4130006252118a0b43b733dcd226000845652130840005170844049,
0xda82f65aed468f3a4b2085000040d020281c0f0f02f76a288c481015064b575b915c2273048b04f4cda82f65aed468f3a4b2085c002113090da6f0b868267a3f87dc2031b8680004,
0x605084431f4480a0004044180f050617afa7f3181800040441eec79318300050860280018820781412080da1b040000814bb0f03c1c2916a8a23080a83375b915c2273048b04f4c,
0x395bad365afd66a74ca35067b3a9b81eec220661b1992129d852e37118c1e00045e7042dbf03000051885c022436d2aa06f2b5d6e4750b124376aab04ecb5d0ad7ec764ac5a2a36e,
0xb8900a3608080b60a06900da283795aeb72395bad365afd66a74ca35067b3a9b81eec220661b1992129d8ce0f18480c0340183c0031008900a3608080b60a06900da283795aeb72,
0x85c0a101229c2c290e8f95cca4c8d8806d141bcad75b91cadd69b2d7eb353a651a833d9d4dc0e202d8281b7611241c0790661b1992129db69b1d669b419ac9aa98302098006201,
0x8c42e0f23890ac051b100da2837dd6e472b75a6cb5facd4e9946a0cf675370382820033048a5c202d836ec220661b1992129db319ed26ab5fb2dab257f2f0a80252d8500500031,
0xc460efd93562da1916608540017008c40a101229c2c290e8f95cca4c8d8806d141bcad75b91cadd69b2d7eb353a651a833d9d4dc0e202d8281b7611241c07b09856551a919882600,
0x149b414039718cf08009cd26ac2018006208008900a36201b4506f2b5d6e472b75a6cb5facd4e9946a0cf6753703ddaf2101016c140d110330d8cc9094ce76da6c759a6d066b298e,
0xafd66a74ca35067b3a9b81eec220661b1992129db69b1d669b419ac9e633da4d56bf65b5bc99f298ec460efc0207aa982ce82b2026000b8541e47120146c0d1016cde56badc8e457,
0x6900da2837dd6e472b75a6cb5facd4e9946a0cf6753703dd8440cc363324253b6633da4d56bf65b564ace46150002062010181450242b040405b050d81a40369beeb72395bad365,
0x661b1992129db69b1d669b419ac9e633da4d56bf65b5bc99f298ec460efc020e8f82c5199a413cca969124a683584c2b166729004000085c620f23890ac0347c880a3608080b60a,
0x900a36069bcad75b91c8ae10050098ac29680800080b8c402051483c068e08080b624050d81a40368a0de56badc8e56eb4d96bf59a9d328d419ecea6e07bb0888e8f910d1be63,
0x2b1beeb7202840e4202b96c0602763bd8a020000462170183c8e242b23e4434028d8806d141beeb72395bad365afd66a74ca35067b3a9b81c1410300a43a3e0b29d5c6a6535d2003,
0xd0002c170e86400160b8f830000add42a00070a42c00070642a00070a82600070a02000070401e000508c1c00050128a0400008b40d00008a40a000087605000081c0300020480a,
0xe6643a000202c16000f02a8e0a00074079f0e0003804a6010001ca68780009d2874001b06828581c000441e09048002a730d8002a11088002a0d0715c2a000a84ee415000582e38,
0x78244e0900078180c00078120b0183c9c200007811790f8000f760f0000204071743a000081c0e0000cdc020000816740100074178e0500014019e804001dca074000a18d041400,
0x5000420c0e0481800108330c2200084161e2587800210562014001007812030883ce041d96775da3d408400150202c22085aac1ec04000803f7e0f80013b504800404c100003c03,
0x2c9e6501452b11cf2759008001c05024361318ad15a068f818001204ec81200090475c120007839980e000240fd4048001ec90780012d1848002205e303c000f00f3a12000283f83,
0x7054420f03a7d6ac7013700200020080c04000541c0f0408422f277b1c0c0010004060f0382c2c1a010643a1b098602e05068c40c0c0532952d0239163c614db79a8646898dbe33,
0xc875981200038341d0c8059a080002404020002008460200010093f0440008049f41e0004024aa0e0001802210888214090001822011000e3008000103a1a0c8607e39650180001,
0xe010041d4c3019e020000c24080d84c62c861c7c0e0001854201306cc4060001849000300050060705825ba030004810860a80024172285000120b8c0120001024cc0200010340e,
0x204018219001000080201000101c110780a0a0400008140c590080002052980800038080202000141a10030041e0e824389e3a7c004000c
]
private def chunks_6 : List Nat := List.flatten [c6_0, c6_1]

private def c7_0 : List Nat := [
0x46030000085c2e000045a2d00008562b00004542a000084e27000044c26000084824000044623000044020000083a1d00004381c000083018000042e17000082a15000042814,
0x10b65b00018aa5500014a85400018a45200014a251000109e4f0000c9c4e0001084420000c824100008783c00004763b000087038000046e37000086834000046633000086231,
0x19028100015008000018f47a00018ee7700018de6f00010da6d0000cd86c00010d46a0000cd26900010cc660000cca6500010c6630000cc46200010c06000010bc5e0000cba5d,
0x12cc0400012c96200012c56000012c15e00008095e01000095cae000095aad0000958ac000191e8f000151c8e00019188c00015168b000191289000151088000190a85000150884,
0x140ccc028000ccb608000cca5f8000a0664af8000662af4000660af000045f8100003022f80600022f57600022f17400022ed7000022e96c00032e16800022d96600022d16400,
0x6480194c9648019441b0328015bae082b0ca00107c041005aac764b4a019200368f3bddaeb743928ce09e83b97cc998622b1a67371a1d869f53aed1edb3dbfcd7209ec5000199a06,
0xc064ef38f2412000ca20b2d9365b2584c465425f32d93c8146ae14ac574545dc5e0f0b89bf63eee8b65002bd59ad574a25100326eccb003248371b805c5b57b5d66cb61af576b451,
0xda6ff7bb6e36bb9da7ea75743d93f9fc00ca28d5c2958ae8a8ba17135aee578bee0f1390c7e2d1785bcdfd980065146ae14ac574545d0b89ad772bc5f707890e65b2992c6e1cc484,
0xe971b9b0b001049051ab852b15d2e85df10b7e1f59a0065146ae170a562ba26b5dc8ba2a0e65b28ccc9a3b238bc2dfef20dbc5f81c12ef76bac07cbe64139cd00c4cc6dd2f4359c8,
0xbc836f17e07048ffb6efeffb9c8ec73fa87f00328a3570b852b15d135aee45d150732d946664d1d91c5e16ff7906de2fc0e091ffbfdcec7539fc8dfedb5fa2d4e9f47ad3d6d3afbd,
0xb852b15d135aee45d150732d946664d1d91c5e16ff7906de2fc0e0977bb5b5def1b9a7f1a74fabd8e7770dbdf3f8019451ab85c2958ae89ad7722e8a83996ca333268ec8e2f0b7f,
0xbfde41a120494cae5694ca400ca28d5c2e14ac5744d6bb95e0ba2a0e65b28ccc9a3b238bc2df81c0903934a03f73d640051ab8732cccc98482958ae8240e220b095d4ea00328a357,
0x33602cd001f526959b4380051ab8732cccc9a389014ac5744c178943a0f0149c040051ab852b15d1507150a68944800ca28d5c2e14ac5744d6bb9174541ccb6519993476471785,
0xd1e9cee770033653597518490b459b68c20028d5c39966664d1c480a562ba5d153edfd0052920004166ca6b2ea28d5c38143c369666730be8c20020946ae14ac5744cb43c209e878,
0x131233d9a30ab428003f9df5c2e40c2c900020946ae14ac574ba1724098f0f7851f04c0024146ae1ccb333268e0a562ba260bc360c9213000a3570a562ba2a0e29d4b113c00351a2,
0xc562f1e37c99fc002e40ed34fad3e000c39b3c00331990ae5cc200eef63b3dc47944003852773ae48000909fdce37639bd4e974f9dd752098001420d84280028d5c0e14cbd62ba09,
0x52000c39dce668a452001842841461e8220f2f1ab39c6d0ef74db53e6bb5877d3ed33c0a06062cd97cd021057fc29ff2c1cf278510920078fc488005b2e57abcdd1116d410032991,
0xc43a360d8bde0b30017cd66e98ab40061ce148bd97e6077a7df28a9c0078309eb3fa4467177aa4d0e70a427cbea831b4d96b377a5e218d4a00e2ef76ba63e6bb59a7d998f77c4,
0xd819b53a30ee5d4fa1d3ebb6bbde313f359e0483b6c0c08b311483a13354c7b48d00f6008f4b53acd001051e116695e4337799148a0020bd60e7b66800a670393d99800934847ab4,
0xcb1ff0c8fef76babce460c4f4a7d099b4faedaef78c0ec071f7fb60620acc80b5dcaf254426df61a9d18772e4fcd67812cc3d9148a003d2311fdeed7579dc7dfedd4bcce9947be31,
0x3659b0e82c00bc0032148be4c3b90894751312800284f0704d67963fe1b0082b3210f6b4149ec00090703022bc60cb23ad341800621359ad0442c821ec0014650454bcce9947be13,
0xf27872b664464ada54c75d3117bc10c0006a27838f7df28f4f986fc0618ff961d8bf2b8cc88bc001420b290567b3589015fb5dcaf20d2a292b5a2ab81f2e52cd6873c6f378002865,
0xc020acf62afd99016bb95e4a95aab81d0993c7de2fd84c48401a0a079bcf72d98aa096ec3ea4e6a6f002752a9ca11ec01268f485566f006330d873fe2d463b00104281c180ecca6c,
0x400bed772bc5fb0a6f47a4db4b65d012602f002b4b84d7ca4c0009098315caf014951e002929389a2d093cb79acf22801abd9ecb582e3e800827d49cd4f6000a328825d18658ff86,
0x4971bafbdee6d449aecd1df3c2e000519418cb94b41a53eeed14341703399d328f7c263ccb77bb5d9ea844f445e71ff43c7c369f7faedbed761bdd4f1b460e27e033482cf5981283,
0x5e2fb83c4921168ebce4eff90c2e2c90000a1ff1f85c9dfd0882b31200051e974c9045001873877d3e7b439a2165c5e000c0b86997296834a7ddda2b97d117978d46def947a7cd,
0xebf44201ccb20cc484be64f0790c4e2f1f8545dfaee0800050821ccb653258dc3e06cd6db9de0917d0be0eafe1c4d6bc488aff96c5e6b464edf8fbaa2ef683001043865f2785101c,
0xc9a13cde54400196c920df30983bf176f177b9952db5ab3d7ec45d0029115a1cb908840028f4ba7d71c771160030b2d939cd0694fbbbe272c5c0f22f378dbdda6b7582f0582049dc,
0xe768f8fa9dfebf6c110018482c9ce6834a7ddd90b982e038543b57f08bfbfad28a2f69d4e98477bce0871b8e0edfedb5c0b2ee271e88119532b93bbe472d7ec59b30a0b000711196,
0x3d6f7427c058005ddaeb74391bfdb6834bacd76d34fbdd0f18f5ceecf5022003082f2f9cd0694fbbb217305c2fcd67823df188f35ddedb76b7fc7e7753abd96282c002e28a2fa87a,
0xe8f33aea505800f02e0409c565b2f67f4bacda6f78aa7e6687a7a728ebbbfb61e6ffbdc7ed73baa080002cd46def91411cd490200061ce6834a7ddd90b980b1213fbc1118f7d1626,
0x30820c063332050bdfee044bc45ce7374292e369949d7deeb397d1da0d010003c1841063409833fa4d56c773c23377ca3d4e772b8dbd058ac699cda68759a608800cddf28a17b9d3,
0xe26f36bb4d7060ef97cf66862000a5985c271193b2b80c961f1a2700036f282b98b6da2e00052cd6c0e20f2c2db91204e001276c4c00042304800042242a00041542200040341a00,
0x40324b3a6911400110a890dbdf3522f9bc6df178622fd76d869b5de71397d1ebf70240c07e006187cb633279021000c2240a844dbdf2f670d40f051810ba1ee69bafac13843a3cb,
0x188bf5db61a6d779c4e5f47afdc096df61a90c65f359ed183170bb9f3ddc059261d0ecdf823c13c5a9c9188a6755461c4d2243199cdda7b0e92e60c86400271554290c3240001a41,
0x791490196d06400240a844826a36f7d17cde36f8bc3117ebb6c34079c8a67084c11f0a624000825f2e135f0450009028110a8341041b30b8844e0e03c4e2a36f7cd48be6f1b7c5e,
0x4ca72865400034ae569414400417c3f0f24f00052cc2e211381e4c27990a0fc260002215121a8dbdf45f378dbe2f0c45faedb06266e72213c006d35178dc6b999300014b30b8844e,
0x171089c0f138a8dbdf3522f9bc6df178622fd76d869b5de71397d1ebf702451279510e918d93c0011068902a6def9a917cde36f8bc3117ebb6c34daef389cbe8f5fb81206486508d,
0x12050820db30b8844e0e03c4e2a36f7cd48be6f1b7c5e188bf5db61a6d779c4e5f47afdc096df61a90c65f359ed1864984f6d2e1773e7bb80b2df4f4ae51194b86400110a8504966,
0xd48632f9acf68d7e065ece0a800120502a11b30b8844e0e03c4e2a36f7cd48be6f1b7c5e188bf5db61a6d779c4e5f47afdc090304a545a0885904128002a340c0d836f02a0002215,
0xd76d8312e99398944a000442a2465034d46defa2f9bc6df178622fd76d818624010ad779b915400110a890100d209b7be6a45f378dbe2f0c45faedb0d36bbce272fa3d7ee04b6fb0,
0x45f378dbe2f0c45faedb2bc1966171089c1c1a6d779c4e5f47afdc588481e271548043100f510ea735dc15e3161f078001508add84c48195800110a890d46defa2f9bc6df178622f
]
private def c7_1 : List Nat := [
0xe6f1b7c5e188bf5db61a156cc2e2113891b5de71397d1ebf70a8250cac4240f062be882715480eabb22c56287e3b3e13b3f54d0cac4a50b52a42100050221512154a8250c9a8dbdf,
0xdf178622fd76d869b5de71397d1ebf70aa54128656212078315f44138aa40755dd985c42270708a488ac50fc9d3b4fdf0a9a1a627656108799ed19207800410a0442a24351b7be8b,
0x442a2407978d46defa2f9bc6df0c45faedaedb780c0c0d389cbe8f5fb8122a1544e25150655eb1a248176750f1309f158a276672f7392c1e000a044481506904dbdf3522f9bc6,
0xa2960252809000820f198842fe110031caa04ea89d3450281400623489c42001078840000c0c30196c30ecff904764c3c00311950980cb0ef27900c8001a14655e50572b35ad0018,
0x7e101d607cbbb0a40bd0f2b4dc23eee83000208cc2f5716884bb89f088d1c88c788c00b65d52c6200068844f193625e62300009022492043c4a00208441e0d0bf84400c50275450c,
0xc000100d5faf2942a00093a68becf7fbc3c130004c0f3c0573fa5d66d379d5e771b89be53edb43aed3864000d0a8901e180f0641c4e348843810150de4d214baa54519a1cbd325b,
0xa63fcb430000541e243c0441a410c0302e330284847e11089441281d2a4611f87828565b2b8ff3fa5d66d379c3e5747ae191889b99c5df6db5da7d094b2e1deff7054da572b162e8,
0x1f910870489be426999584c001600b6802000883456090b06c3f1309c9a560c12858001506c54b62b04ab86a398a11e94308746414620c878020100020222b04838c6d50f52c4695,
0x680c122a2d8ac14624207a50510605cb419728c42601008002d960d800ca6c0e09c9c330f05800150883456098205a272b0180c000d0784536948cbf57c16000541e110696c5609,
0xb88f27901de005d66053fcb040728040009018302e331188426e92389406000b25d2d31098002a162d8243c0e10c386f2690a5c06000b034132b00c652f281ba384621139bc0200,
0xe8f5fb81704ab958b17401c00150d834820f1589b985b048389c6210f106637de64f6b90d70ef037bba5bad162afd6aae07cb94b43a6d39f417bae570806000d8502201018ac121e,
0xe2ef8061e066db5c23c9e4077801759815a7d094b2e1704ba24eb509800f0240d8501e152d8ac4dcce2ef8061e066db5c23c9e4077801759815a7d094b2e1defe7f4bacda6f387ca,
0x1641038003c0901e150d850061e0616c5623c9e407780175981419137338bbedb6bb4fa12965c3bdfcfe9759b4de70f95d1ebf7026d8048069612098003614078541a082d8ac4dcc,
0xcfe9759b4de70f95d1ebf7012bf032f24e050006c2816088903807018784793c80ef002eb30285a090084c3005092f16d313d92c89026d1440200018ac38010c0d838000a8445222,
0xf0302e23db64f5d901de005d66050674fa12965c0e1c00a4d98056d2d974b27200400781206c280f0a8201a5b1589b99c5df00c3c0cdb6b84793c80ef002eb302b4fa12965c3bdf,
0x28cc1600028b412000285c0e00028300c00018780a000a84402030783842101373389bcdaeb85e6005e8795a6e11f7740300004c39c018003614078582a11048acb626e67177c03,
0xdf038000e036d81c00070575c0e00028021117838000e05028000e0a5981c00070b81c000700f000e00038363b070001d90070001820060000a1bc9838000720f8418000288c0a00,
0x60039e0c000280fe7050001808e6830000a75028000be5c30000a093b214000403a170004fbc1400043be1000048701300040488b08000202609000200fe6040000ee2840000e,
0x9106400090585aa35568864001303004583a1b48c30000803828032085808ba5c4f008000a06346140005015a90a0002815d80500014036e028000cf0028000a03b8c0e000538e19,
0xcab43541aa274a10c0c80018030b03c2e0a569a088ec0d0002414038102c090183c2e0d029041424098040d3c5eb1e2a186d0a1da1a8a1f93b3d3dcd53698764e4971b0cb11a8d9,
0xaa079fb0c3d86400240a845509b84878000b0b0902a1109d5838a84dc243a00050181e117ec312a1c000300a532886c00060983d409d51514260009104280c018580c0f08cf17ac7,
0x9038160d6bb54361d09872a69e1000018030b10436060f4c67a700e80014060784406097ec30f60600058160d0903810196ab5e8c190010424140b0280c0f0880c133c63864361d,
0x7058060c02085aed55688db7170c08c00090181c80997708c0008090380616060240e240a844160d6bb5442060f4c4e87677c26a6491080010120702c1ad76a84c39534f0840008,
0x68148204120280221103543202118944c4076395dc224a36a7abd38ce120dc13b0190c68d0040009069069b4e6809c00080903808d76ab6e2e18130000616060689b31128001012,
0x40102627a3880341f5fb68361c0f04c00584f0704e00068581604a3869b61f100000e09028f4641f7907c000807048160d6ab5c420109962a60100040100e0785c18090380c2c14,
0xa00c124100af4e3340d80020240a84434190104c4429034253e1a0002c2c0d0d0603f470d00020040406404130d0943a016db7d7e1a0000c180d0b02c0c1e98d1cec1a000342c0b,
0x6835a100a000201805068057f274821980c863470340002061beda1089432000682c0616060902a110c07e8e2798888520684a7c30000800c2c0c0c80802130e86dbe1f0d4c40200,
0x93ca90c900552dbd347197134466dbb93e067086a9cb96835a100400050100500810300f0b82818090380c2c0d208902a110e8657f27482f4422312899b84076395dc949e86a9cb9,
0x20087402000080808010000426020004820b001004020004038181601804160da34c1aa01000442a24208343007018240801060580a14040657ebd
]
private def chunks_7 : List Nat := List.flatten [c7_0, c7_1]

private def c8_0 : List Nat := [
0x85c2e000045a2d00008562b00004542a000085028000044e27000084623000044422000084020000043e1f000083a1d00004381c00008341a000043219000082c16000042a15,
0x10b25900018a45200014a251000189e4f000109a4d0000c984c0001080400000c7e3f00008743a000047239000086e37000046c36000086a35000046834000086231000046030,
0x190c85000150a7d00018fa7a00018f47100018e26e00010dc6d0000cda0300010d46a0000cd26900010cc660000cca6500010c6630000cc46200010be5f00010ba5d0000cb85c,
0x12f57400012f172000080976010000974b80000972b70000970b5000096e94000096a9300019289100015260500019229000015208d000191a8c000151889000191288000151086,
0x334998000334596000333d9400033399200033359000033318e000232c0800023298c000232588000232186000231d7e00023197c00033117a000230d7800022fd7600012f80400,
0xde70b93cfe875948cf006cb6db5d993c9e001ffd47e00c2dfaff843eb38006d1d7cfe1ecf378121d83d07761b2330c45635daf4375c9e070b8fbce76dfadb3ef9359a000334c0c00,
0xc3e1b0227be5e6fe0032fe708001fddef6cec5e28322db9e1aeb80bcdf2ee000ffdefc00d6ea755ac02b4c0035527a7a9e3ee34801eaf2f37a7dbeef8fabe9e70d5a200eb93767b7,
0x148003c4927372ea002d9e2201e27370fe001fdfbec192e07e05088c9fc3e009d4f5cc489d0037bc4e1ef90b74005d19cce005d07f7bba0002b78ba002e9750adcc2a001fde2f77f,
0x1489a209ecdd4e69000547ebd5e2504616045d452fd6e160b70007970d203bcebe097c6990b48fbcfad33378321900016043b01581866211b8dc95e0003f3abf4e0fd000945310,
0x1775399850005b604fdc88fe652268c4cc6ddf71797d2edf8ef7eff57a7ca35eef33a97b001b4cc3111fcfe016d813ca44d3d33775ebe07978fdde6f52f6002908c40a79a49d3378,
0x3d6eb0bc00504410bd64b321cc90003c104b4a2e03f236318400e16e12cc2688412c0023bdfd3e3ee291378d8557fa7c9ddea73799c71761401c611defe9f1f77a8a44d68f978fdd,
0xdfe178085a0f1487cbe976cc3e5f1f77d3d41af30c200100589b7b9d327604f3d6eb7f85e02178a0a08b9a7a1b11fd3e3ee290215fe9f2777a9cc06472543d30cd0a6610005b604f,
0x4ca625f2a00804004d2972fa5dbf17a3cfe41af7799d434802f65211880106134a9d577858cd0149a2b432148d15498c20011defe9f1f77a82db0279489a20734f6746c502c4f5ba,
0x1771402000b6c09e7ac2eeb810a0014846209a49d349900184a4231002014012e266689a2b41802001fdfbec192e15545174c800477bfa7c50a16d813cbfbadff14d3ed088284129,
0xf8fbbd5e5f1f77d3d41af30c200240f48d0c8e2585b1423000c37b2908010019b95545310647e2e030080046200b00490b4750040023bdfd3e216d813f722000ef932a2857b65669,
0x782128b88cc79b01f000fef616d813ca44d118801001734f6741b21120227a64c2b740a42eff8a469a26a530c13972fc53fb12c32940f985b1168f0b002002694b97d2ed88ef7f4,
0x2dc00400085214f401269c0eb4112800a44d11defe9f1f71a7da6157fa7c9ddea730190a42828f411008203c2586472827e10000a44d11defe9f1f71a7da6157fa7c9ddea7301811,
0x14bf6cadc631d4003f05b2194ff34000200b5bae6244b001383d7570b88d046000fc02082496200270017d0bbae2efc4a001f804477bfa7c4106930fb41ec9850283e201292c9258,
0x857038beddd02c5de8e574bb7e2f1f9c1e103212cd0753b1fd7ec6811d400080b6c09fb912efb8bc6e06e8160111defe9f1857b49a52ba0bb95d2edf8bce10321a097e8f183c4e46,
0xf8fb8a44d041d4d2610ffb41eaf64c2bd20af2777a9cc060808d1780418fc200008ef7f4f89d4d3ed30abc4001291e162a9af080003f0088ef7f4f885b604fdcdd0a44d047184bbe,
0x3487c8ded649180023bdfd3e216d813f7374291344bbe85717da2ef3f2bc5d2ed9d4000111defe9f13498799ed07832140a230789d75713188c00100220d174c118003f0088ef7f4,
0xe2918200105990964d295d06bcae976c477bfa7c615edf478cd01e275d5c4c63f800477bfa7c42db027ee410bd64fb4d3c612efb81c5dd1a0d00011defe9f1f71489be9f2777a875,
0x8647130200008ef7f4f89184e6930fb55e2700134a416d813f7374230d795d2ed840d00111defe9f1040977d0ae2fb417e83278c960f139fdfa29b2b718c27000202db027ee44bbe,
0xf4748c910ed92eebe35fb181f0200800d00111defe9f1041a4c21ff683e140a105d578c363420140029134477bfa7c7dc6134fb55fe9f2777a9cc0609c40a7009e2bcb1850282208,
0xe8f6fb3d2f091fcfed050001001e36d44bc0ddeeb6e40d9ec02c00046d0140000ec410001f8202c232694b604fdcdd2f7f4f8804d0273b1e015c6129d77d0ae00406bc5f6eeb940b,
0xdb8afcfe9f6f8d21dbe907c000a3199be888f8fbbd5e5ee86b99d3ea76c8fe3f6fa040000b7443e000572c2c0005058502b2c9778bb8dfefae9ba31999104ffa7c761ee0d7a795e3,
0xe7797adde13803e5e8f6fbfe3e91b894000aee08f8e2e46733a82300773abcde774fa9db5208c0001d993f77badb9b840000f8042c5f319990a88ecfd3e3e1f73478fc1de08361b3,
0x44e208e0069e8f49a81b6b06c0009846773e6d11800090704d7cc4024f86e000f88381c711f8fd4d1f4f9457de678a400010f8838023f1ecc502e18edfe8253d24779f1e17bb91ea,
0x547e1fd80838027e3a47e7f014fbbe3f466fafcbdeeb73819cdea7759e09bcdf01c1109ebc6d9fcc91d0c4b2b1568f2e40a62aa4d004e678b1242d1f64b00057278ebfe071992,
0x4394e0f1482280a400479411714308003fb0107004fc7f9fc3d7e5ef75b9c0ce6f53ba0e381e4972aaaa94be003e24a8e5200030120e08b1d9846963548c000602426b5012e2644f,
0x30802291c4a97c00010fc1e16ae19c7066000a8047e1fd80838027e3f37a891f9fc053eef8fd19bebf2f741c1109ebc6d9fccf7badce0633c1379be6008e7dc3633245130948bf47,
0x268cdb8582599cc1070480002582dc04b00048ec04e29f77c7e81f107038fcdea7cfe0cdf5f97bbde67f5b9c46278dc9b752680002332f98602833f4463e961980002ae58c463e95,
0xd809c3e20e008fc62904fbc4bf3fa0e812000a8fc03b0138a7dc1f107038fcdea04523f3f87c7e81366ebfd7e5ef777accf07738120cbcdf300371b67f32473ee1b19922893c8c52,
0x8a89c003f0087f6020e008fc60948097e83af9fbfd22b4671f9ad16903827078c260fc95a6c5490b475030001fd80838023f189f8fcd049e84bf41d7cfdfea68f95a5dee77581200,
0xe071c47cdf1897e8131d7cfded10734a30984ad362a485a3ec900000a4118a94f45496000087e0f183f118003f0704d7ec40253808001fd2a9aa71b800bc796e0cc00014823162a0,
0x140007ea0588942291f8c53dc2226147d344ab640209a53aaf2f54ce99745afd46b09e001f804901f06a404e4ba504fe90512903c7b011883804d000fc021f83c04807ad8024408c,
0xee78c4a1148fc7ddeaf4f94202bef7776bd6076eb9dc0e382e282228ebb21aacbe933b9ed100f51afd6120003f008203e48268240e1d207dbe905bf282eefe058a36bbae013c47e3,
0xf937c623e06e841b5d80ac35229020490001f807e82812a412209f881c35eefb483d37e3f10d021076994fb217a144ec9e9b134003f050203eb15009c12070d077edccfa5fba977,
0x1aec0120c102414873e04478e9668c8bde3af983000011407c90403d6c012200689c97c011f8c9a131d7cfdfe9080d6baae40c74900024074623ad8027e629487bc9000040049028,
0xcce4b1bf6b0dfaf37c231f50d42a412c904d6c9d1053025801ef726113400d4685caa5535312c003fa1d155adbb9120018123e205a460004026025cdc450000087c504883918342e,
0xfb5fb9ad226d8ad6c2535c0a400561dd433f26800904d421d1052d240001daf69843484f0cb5c964b003382a3fcfe67258ac6642ff973ee7b0c5cc05e6f84f000547f4bd7b4f499f,
0x27867ed7ebcdf08c86168a409cd69164195d281547afb76084fc2819b2d914ba412ec648295cac8c2140007e1d04835203af9fbc621fd808381c76883827af6988fc7e9086909e19
]
private def c8_1 : List Nat := [
0x688381a13060a29b4a2a8a000310f8776020e071f9a09480ebe7ef68b485259141cd0681958a000151f87412901d7cfde310fec041c0e3b441c13d7b4c47e3f4843499fcc837258d,
0x23218502d19d012cec1ed18a62fe6b4859604fa393b1b71d70482c0025d4232720b0000e65b5a4618163c830006f3719648000fcac55a30cc003f0e825203af9fbc621fd808381c7,
0xa74f84cf61912c584db3bf114387180800f77d3cd5a4b0030182b6700c800151f804181d04835203af9fbc621fd808381c76883827af6988fc7e9086933f99c96349e19fb5faf37c,
0x1d0743efb762684c000a8fc501d04a4075f3f78c43fb0107038ed10704f5ed311f8fd210d267f320dc96349e19fb5faf37c232185a290203067404b0bdd8421ed18a6485c80abed6,
0x10243802511f8c36000607c261d188eb5fb004fcda62006a43dfc01488f8e59f1f35a3e9073480810d213c322d140084c421e914875a9594ce6180d92004000803430b9b68600028,
0xba8e064210a3a442001ffdafc3e25394700017b70a032000481ac76581a6a06000345048178007e0e03fdafcbb5f311ce2c001c0a733140007e1203fdafc935d2d5d6260007f6009,
0xfc7e806001ffdafd77b9e47218d28e22ed82bd5f46400d76ab499dcf68807a8d7eb006001f828101b0d733a7daf081fed7e200303e9012f8c47dbe003b75b515f9fdbf1090985806,
0xe003b75b5158b3cfedf88484c0619dd5ca3d0a0f28cdc2980c000a1f8203607fb5f835cc2007fa9dcf18942291f8fbbd5e9f284057deeeed7ac0edd73b81c7058cb2e03110e50dfb,
0x4a43de310fec041c0e3b441c13d7b4c47e3f4843499fcc837258d27867ed7ebcdf08c8616808183719a82800600028103f0607c36070d103edccbf74fb5e101835202112f8c47db,
0x1d7cc3a09487bc621fd808381c76883827af6988fc7e9086933f9906e4b1a4f0cfdafd79be1190c2d148139ad22c80818b136281e03d0a10c502f95860e608000547e03fa0ebe61d,
0x302094562aaae66280f1d85ef90c10c04001f81807f40e8241a3af9a43de310fec041c0e3b441c13d7b4c47e3f4843484f0cfdafc2d01030113c399d9e95d1e82000151f81807f4,
0x47d01200011b41000011a80c000117408000103c06000a8fc3e0c01fd0261d188e805afd8027e6d31003521c0f788f8e29f1b47d20e02043499f27e64322dc97db1b7ebcdf08c86,
0x181f49fafbfb4c180c000fc557efb064384fd7e91a60f000547e03bbde7217ccbe033d860634f5e3932ebb03abc469f1ba1c966f3394d063b4c340700007a5d26806999c66481800,
0x6700c2a0c4683c557efb064398ad7e3c6d95cf6732fa2c8ea319acbfa1818000a8fc060c46a24a379be6030c0ed78db3d97c88cb1819078007e1cc27dbf00e0003c180c000541c2d,
0xeef539bcce38b814000b050063f04818157efb0735e2a0ce332396ce689a7a4cf663248dd46b025f106f4bb7e212fb7c9e7ee8d7a9cc0b0002615bf850000c3104c000c2603c003f,
0xa0001daf090001a3fbe034000a078381c0005056f20d000fc28010200c120203028557efb01c321cd86335fb3c8b4f6f96d26733da2cc6481a8dd46b025f1f7058f4afde7a783e4,
0x8034000d02814000d46848000d08844000c0ae901800060486c0d00030079e060001998060001a130611c8ca3c6e4818000b6682c000b00f4016000574a1600049a615000342781,
0xa72428000b0fefa16000579e1400050160b0005827830b00021d50a8002a14c40500015c485800100377420000a8331c1500043c810000482d940a800220912840000c1a030000c,
0xa8002dcd0d00033e20c8002c0be385800161186400160c70781bc388580018026dc30000b0802c000b00766180001f6016000580e070005ae616000581f760b0002c0abd058000b,
0x88341615b4da160180003814123ba7d43380a80020090a92174b89282400140c6f028000b05384140002510160005813f1048002c11f6858001a0875020000c837ce16000582bce,
0x2b15666280f1cc3959049d97ec67ac0aa0450c064361a62808001603834fc437707000030784c7e0c8d40e12800d8001805095b2dc9d0d000220d058fc0a030c5a6d0b3425443200,
0x201c825a35ba03600030441615542aab01a000307e0501da829510c06400070b0350444403bc30000d95048e30a0000e0b03045e357228240012050302802058340e0f028fc064a,
0x70042c060882c2a1aa4d3136b287d60ae09000580211070fc2405040180e04014e83c49271cc38093b064340aa4d31363b591be1edd2a00800120982834180dc90f672940280006,
0x203c3c080004022080301c093a020001e050900866100000c1c3f0780821008209c1e000104cfc1601000200c0783807178f89c2c000983c06010b0441b0b86c195c1300014243f,
0x6052b6030002430180000808031fd9812090003c0c0b038407a9c7883c0004028fc0403a786400040382c20060883c240e1f808ecf1ab8f5634a02000080f270580004079242600,
0x4040f0080006090b04c1402000481c3f0106426080601406100881a94b46f80558b0b7804000102034160789be02e010000c121b06000061a028000615020002c04040600a03
]
private def chunks_8 : List Nat := List.flatten [c8_0, c8_1]

private def c9_0 : List Nat := [
0x89920008911000c890000c80f000878e000870d0004681000460c000458b000450a000448900044080004387000430600042850004204,
0x3904c064490a0a102d3bb58d989d000cf83000cf1c000ce9b000ce1a000cd99000cd18000cc97000cc160008b820008b150008a940008a13,
0x406d18ad46586445052b58bc8b452e128e2111e9100191244c06d57045051838a97b470f4ed2971623f1ce92b650c561800080daaf4e6c7,
0x9919c3d7f11cca174088074d5b391228002ae18001b208001b6040061404a024568c56a32e2c01e458b674edf3f888008048a13a51e3c02d,
0x400c403a003183000301a34aa8cb018002395a89880ec5a0a11250b01322c69654c00024cc9a6961c55790a41139527ce942e2397c50051,
0x58a4b0f001182f585c88006181046511e916ed02b05e8890f58300045c1802b1e8820d46a93040018101952e7d01886c540600101ab5ac03,
0x120009502000930c0008e0600184880449936bdeb36e040030c100c47c2990c207118f4415cb768f179184693c8b02275402007a522518ad,
0x8d840008c3f040013e060008a04000831e04001440401d1218c051aec0a758c45367e6c080080808710d283992fa181001822f08001a3,
0x20202d8080040c582
]
private def chunks_9 : List Nat := List.flatten [c9_0]

private def c10_0 : List Nat := [
0x899200089110008890000c80f000878e0004701000468d000460c000458b000450a000448900044080004387000430600042850004204,
0x285001a4a7401a1c8cd000880d003a7821c08007551c01c407ee49990156b18000cd03000cc97000cc16000cb95000cb140008a820008a13,
0x3600893510d63c62d90000838dbe128520c6af5b9162a161b00369cf97122c93738d8008386094290a2f1a2cb546b45ecd8924f004ead528,
0xc00704353502f2891087115d5184c18ad4a21804fa14c1a300d1dc486f4135a85e94e400020e682460d434d21b2f3a4a0770a1c70532a51,
0x1eba332320c023950a1c80536a52a338182005173460b14122acea17a330780088909f1e1c0231c10eca0d2213b68bca24422082982b5cb2,
0x2d51ad179361c902000932215a3a820a43c9cd4b81014a9d4020401a1c11306488438838a82af0a0181450bd60a0c007020cec28a381d214,
0x104500800215781000c7240400082360400308841800404f0100086050008483000418200449850234d8b
]
private def chunks_10 : List Nat := List.flatten [c10_0]

private def c11_0 : List Nat := [
0x899200089110008890000c80f000878e000870d0004681000460c000458b000450a000448900044080004387000430600042850004204,
0x64855a5060284c9b3c18300a182f5250a005cd1d396a55798005d3970035197003698d000cc83000cc16000cb95000cb140008a820008a13,
0x262c00d2a3dc3358984043750f55442000d1e710245054c3762a94a52285f10862000d07263c8102c61f9e925942c69ac5770603d1c45b9c,
0x60c00d16f043b6c1cfa428d420936c4eaa42942002e345bc10edb0c0c1c8555b0ea3e08e5a07003590e22715a04a910a90ec460088fe043,
0x70cc100020a301000650100067010020e88001c1d706000d1020020da81000436200030408003241c003020400314140030a10003a40c004,
0x20606101000c70300141020014203ac0c0040d54280061040d0e16b211e95eab
]
private def chunks_11 : List Nat := List.flatten [c11_0]

private def certList : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × List Nat) := [
  (483585, 2, 4, 9, 9, 511, 63, 385, 81, 0xdb7c0001e0003f0003f8003fc003fc001fc000fe0007e0003e0001e0000e01f000078000fc000be0007f0003f0003f0003f8001f8000a80005c00038040000000000000000000000000000000000000000000000400040000000004040000000000000000000000040004000000000404000000000000000000000000000000000000000000000000000000000000000000010814a0420008000000000000000100042010804a0008002050804a0008142012814a012800800080000000000084000000002000040210002804a012814a042834a052000001280020120042002810a012814800200080000000000014a052810800000000000000084021000000100800010004021000000100000240081201008100140000000004001000002448913200081000400000148010264881024020402002900044004004008122248912200804091144408102445810204081000409b142858a02040881045081222050b54a840b12440011424d0102050914244501166cd8b366cd9b166c59b167fdff, chunks_0),
  (944196, 1, 2, 9, 9, 511, 63, 338, 101, 0xdb7c0001e0003f0003f8003fc002fc001fc000fe0007e0003e0001f0000e01f000078000fc000be0007f0003f0001f0001f8001f8000e8000580003804000000000000000000000000000000000000000080000000000000000000000000000000000000001000000000000000000000000000010000000000000000000000000000000000000040000000820c0040030000000000000041800410208300180049060830409204102081840800c10200000000000000008000000000010000020490448320182089040022418004106082001800c8020030010008000000000120480608280040000000008000020000000000400000101800080000000004000000000008080008080000000000000000000c0c0e0c0c00000800080000000c00080c060c080c0000000c000c00000800000400080c0c0c0c0c0c0482060870204001021408103040a102043860c1c381020430502040810a993c60e1d30782000874a9a08186040810a1c0c40c183070c1a3878e1c303ffdff, chunks_1),
  (944204, 1, 2, 9, 9, 511, 63, 338, 101, 0xdb7c0001e0003f0003f8003fc002fc001fc000fe0007e0003e0001f0000e01f000078000fc000be0007f0003f0001f0001f8001f8000e80005800038040000000000000000000000000000000000000020000000000000000000000000000200000000000000000000400000000000000000000000000100000104300200300000000000004300104104300300124304304124104104184100304100000000000000080000000000800004124224320304224200224300104304200300320100300200200000000024120304280080000000080000400000000080000080c0004000000000010000000000000804000100800000000000000000000030180e060300000040001000000001800040300c0c04030000000030000c00000100000010000806030180c060300882060870204001021408103040a102043860c1c381020430502040810a993c60e1d30782000874a9a08186040810a1c0c40c183070c1a3878e1c303ffdff, chunks_2),
  (483585, 1, 6, 9, 9, 511, 63, 266, 72, 0x1b6c80000300000a0000140000280000500000a0000280000a0000180000200000801f000078000fc000be000ff000ff0007f0003f8001f8000a8000580003804000000000000000000000000000000000000000000000000000000000010080000001818000000000000000000000000000000000000000000000000000000000000000000000810180000000000000000000000000202180c643010000000000000000622190060018046001800600180460119046001800000000464000800300000000000000000c00300080040180444319046030804040000c6401800601100c003000c043010c00301000100040001090c24000000000000000004003000c0020000001000c002000c800000002000810004000020000001000000002000010008102040c000020008102001800008102000c081000c0030008100000c00004081020408140c183260c5831604983160c18b060c0102870893000c702062c3030620c1e245879f060c285263c983060818b0440983046081c2a68b9d3e4c81327fdff, chunks_3),
  (1714691, 1, 0, 9, 9, 511, 63, 301, 68, 0xdb7c0001e000150000b8000fc000fe0007d0003d0003d0003d0001e0000c01f000078000fc000be0007f0003f0001f0001f8001f8000a80007c000380400000000000000000000000000000000004004010110504100100000010000000000004100000000000000000000000000000000000000004000110000000000000000000548280152089000000000000001002801400a9050000014008805002a41400a001000001400000002001000000000000100080005402841520a901482a41520a805402800520a101482840520a9044802400000000002a41520084002000000000400200000000000020010008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000912244a9122440812a408912244091225ca170c5c811220819122048922c5c395265c9912244b952e4409522448912a448970e14b160e5cb972e54affdff, chunks_4),
  (1714691, 0, 1, 9, 9, 511, 63, 277, 98, 0x1b7c0001e0003f0002f8003fc003fc001fc000fe0007e0003e0001f0000e01f000078000fc000be0007f0003f0003f0003f8001f8000a80005c0003804000000000000000000000000000000000000000000200000008000000000208000000000000008000000208208000000000000000000000000000000000000000000000000200181800400004000000000007001801c04e005010008c046023011801c002003030008c00080000020000008000002001000020001808c046022011018c042027013809c00202001080940c60200100000000800031809c080000400000000000000000000000004002001000c0044000008004040400400004040004044004004000404000400400040000400004c00440004004c004040400040400408004400440008400c00400040004040004040460418130040000000c85020c200020c1183060c99020c01106040030048c1a306081822141813644d850a403830000c812448c183460d1b3660d193ffdff, chunks_5),
  (746529, 0, 1, 9, 9, 511, 63, 343, 91, 0x1b7c0001e0003f0002f8001fc000fc000fc000fc0007c0003e0001f0000e01f000078000fc000be0007f0003f0003f0003f8001f8000e800058000380400000000000000000000000000000000000000000000000000000000100104000000000000000000000000000000000000000000000000000004000000000000000000000008004032091800400040120004080240000990000004132099000820401200180c8240122000000400240000000000000012000000024132099040806013009804c8004012009008004412009004802400000009000204102000000000000000090008000000008004800401200000410000200020200001010020000040410040000000000020006060602061000040004000000060000060606040600100006000610020200000200040206060606060208122470800204081420008110244891183060c18448111200890044008d3a74e0f3870891207481f20402102040804205060c183060c1860e143877fdff, chunks_6),
  (666115, 0, 1, 9, 9, 511, 63, 339, 76, 0xdb7c0003e0003f0003f8003fc003fe001fe000fe0007e0003e0001e0000e01f000078000fc000be0007f0003f0003f0003f8001f8000a80007c000380400000000000000000000000000000000000c0020000002000400000000800000080000000000000010004080040010202040000000000000000000000000000000000000000000000000000000030084020008080000000000000023000c003000c002008c03300cc003008c00380cc02310c0003000080000000000000000100080020000230004023008c03310c002300840230004023008c0000088422000c00000880000000000008c0330000800200080000008002000000300000020008002000000004000000000810040001200409000408000040000028408000c0080200481020048014204001020001002400800004000020008102050010204c103063a1020408103040810204081831c3878f1828182162c183000850e1e3868a1c2c102043870f0508302040810e050878f1c3870f1c3c38f9c3ffdff, chunks_7),
  (483585, 4, 5, 9, 9, 511, 63, 358, 69, 0xdb7c0001e0003f0002f8003fc003fc001fc000fe0007e0003e0001e0000e01f000078000fc000be0007f0003f0001f0001f8001f8000a80005c000380400000000000000000000000000000000000c000810000804000800180010100000001000000000000000000800000000000000000000000000000000000000000400000000000c1004000000000000000000000000603300c803000c000001000400006010804601180c401180c603080c403080c202200ca03000440300000000002000000000000000000012003000c203380c203280ca03000c603000c603080c8022004e03180c80300080000000000080ca030000000000000400000048002000000000400000048012404002000008000040000004001000800000000000000081020c080000000100000010004081020408200000800208002000808002040850204083003020e181060c182c60c1830408182058b1e3c584183250e103040c1c3c7cb172858e182060b142e408140040c103c4081e1c18f170c5cf162c5c71ffdff, chunks_8),
  (1581345, 0, 1, 7, 7, 127, 63, 68, 30, 0x1e0003c001f8007e001f8007e000f8001f0003c000f0003c000701000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000008000000000000001020408100000010200000000408102040800200000020408000000000000080000408102040810000081020002a, chunks_9),
  (944196, 0, 4, 7, 7, 127, 63, 58, 22, 0x6800000000000000000000000000000000000000000000000000000000000000000f0003e000fc003f800fe003f0007c000e8001e00028000e00038080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000008102040800000000000000000040810200080000000002000000000000000400002040810204080020408100015, chunks_10),
  (483585, 0, 1, 7, 7, 127, 63, 56, 29, 0x1b400000000000000000000000000000000000000000000000000000000000f0001e000b8002e0007c000f8003d000fe003e800aa00170003808000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000008102000800000000000000000040810200080000000100040000000000000400002040810204080020408000015, chunks_11)
]

end PaleyLeaf

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R2_H2_R1_H3_R1_H2_R1_H2_R1.H4 :=
  PaleyLeaf.refute_bin PaleyLeaf.certList (by decide +kernel)
