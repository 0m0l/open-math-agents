import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R2_H2_R1_H2_R1_H2_R1_H3_R1

/-! LRAT refutation certificates for `RamseyNumbers.ramsey_number_four_five.R2.H2.R1.H2.R1.H2.R1.H3.R1.H2` (4 Paley(17) directed-edge orbits). -/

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
0x419833000008190320000041682d0000081602c0000041482900000814028000004128250000081202400000410821000008100200000040e81d0000080e01c0000040c8190000080c0180000040a8150000080a014,
0xc3586b0000103506a00000c2b0560000102a85500000c288510000102805000000c238470000102304600000421843000008210420000041f83f0000081f03e0000041c8390000081c0380000041b0360000081a835,
0xc4b8970000104b09600000c490920000104889100000c4708e0000104688d0000104508a00000c4388700001043086000010418830000143c8790000183c0780000143a07400001839873000014380700000183786f,
0x146a8d50000186a0d4000014678cf000018670ce000014658cb000018650ca000014638c7000018630c6000014608c1000018600c0000018588b1000018570ae000018520a40000184e89d00000c4d09a0000104c899,
0x26000002131252000020032604a0000012520040000125049c0000124e49800002002498010000024949280000400492124000004911220000048f11e0000048e91d0000088e11c0000048d91b0000048d11a0000088c919,
0x2d20000196c006000020032d6010000040065a8b40000085a4b080000800cb415100000cb0950000014a894f000014a814e000018a79470000180294e28c0000194728a00001946266000021452640000193326200001932,
0x5ecd9ab53300002103534e628cfafd32e000030e41c2c54288000a2f600300000c014cd805000014cd196000014cc993000018029982ec0000300532e5d40000600a658b600000c014c996b000014bb16a00001802975,
0x124f71f3800042f69ed0001321081a81c7b0905248a97cc000670b10b8189823d800094d460b35180001c0101321081a81c65e2a456a4164a9cc2799b0002641aa4b4a63a8cd0003005352a1800001081a9a53106757e199,
0x4448010e66cfb40008b15e2d5533ec00013c312937d6000032e958a2342e06257e145833ea00019c8911842001c0cbe910c25906be90000192481218cc6d67a2316cfa4000111a8bac3391223084003a4942c219f4000,
0x56efd4002c157433dfb0004ee9c06702c56efd4003f359e8600cbf4000355ef2c7066fcc000060e832d2825f1b8fc8002dd57431df88007dcd8c388220d07a9f80004aaa345abef0001f83b3653ec089f70005767e0112bb,
0x110088f73fa0004448010e668fe40037a6eede480377000035f937a4caddc803f2000fc8458b5562a6071bf2000fd5fc01119cadc0482010cfd93308e20abadfa80057e9dc37bf8000384848827ec029fabf7000fd410073,
0x50cfb06e25f7f400132a557d8fc8000581388411192872a000030097ece81d30c71242384302c7eabac4106e7e2035919051f2b3c06019756cbd0c3b10843500bbb877cfc9bbbfa72ae1c718e016ac51bb800058025fcb68,
0x15e2d4061ea7fa9f5430be6ee0006e02a5aaff4003fb7f8a18540dc1d8b8dfd800222400872e34fa2a1fe0006f49bc873fb000018473951822490800702ae6115a237343c5ce2fa73c2edd13a8758ec1db3bb782fc9f6b7a,
0x4e4439ff8001802285a8d849affc000067b4f640e819042a514d9117fc000032684aea3c5abf5000fd4103776ee0015fab719cfd4003f50120a01608310cfd84709218eddc088cf5c8b7422bf70f6e55f83fb4ca955f788b,
0x80800003377014fd9ed3d900e084048c6122234088ce4f2b697087b04e209068587ff009b10710441a0f54030001f83b3643ec08a01000800d89b20fd802000388880447aa0000000cf69ec81910e0b41080a7eaff9ffb7b,
0x19bb80a7ecf69ec81900e21c168210123186008d4f2208372da01ac94828f95761f82720c4642a0743880dc0000337718c029fb0095b403410a797b4f6403a1602e0740c82d5770119b30d17c2d5c52bb00025071ab3,
0x7fe1cd6d0915c2115ed3d900e0844686e41aba42c0114f21ee013620441a0f606e000019bb80a7ecf69ec81910e0b55d86e0dc00003377014fd9ed3d903221c1680911b00d74abb7fe1b9ff80019e3559290920a3e598abb,
0x7ecbad798cf1aa3916ebff0003846fada59e015fb0000dc3f4803675d835070ada6ee00003377014235fb0090420a4168877b4f640cbff0e61b9fa87b6c43b07e9006c8a215d86e0002b05427f0f60000337718c029fb009,
0x16a2d86cafb806000373777d40841286b0e8b75fb8e45e6b84023ff000018373ff01806419bd97b4f6df3bdd7bd009f50f35c8b74723ea0001b8708df5b4b146a402000019ecbda5d6840088cf7d4fa80006e7ea21c4b89a,
0x520b60207b7ec000370df01a3396280c80a0841482d8081ee030000dc37c70add58e3560280004221dfac040001b9ff8ce6ce400324031beb14060181e48307b36004221dfabff00033839ae911a2587926551ab146c0f6,
0x7fefd9964037d40841286b0e8b74722e15e6011960001d83f4800ac110cb06c8dd18b01962ad30222c40e03572003835a0d5eed613c3ec094cb00000c0300c81c2374fa1840406a6a0abd0684a80c00037406804031fb021,
0x5af69f6bd90ad00c0032c0dcfa86fbf66c40346736358b010923ea0000199606e7fefa80687319cba4468961e499562a8d16c2d5b73ea0000183702104a1ac3a2dd5d639008af35d204c1b2e11e4b145b0d95f4ffc0006e,
0xf6cb0004037ff018540ac0dd01c658cf0f6bad44010072039c63f958eba45d8351b22c57c407000b90722da5ba0160380000c075ee3d97b4f6dee0001502b0068731943393ea86020fb43d83680c0000336201a339b1b67,
0x5443720480058efd46f8975d702000083058024373ea7ec3b0783636d8034678e46d0439fcaa20840e5822c716d01c003ea0580a0100094fa439433682ecfd80002c050080560a84fafa80032c7d500dfb3ff7b901c1482d,
0x6ae230139ee810001960861060800486e816fcc3a4074ab02a0400c51afbc5d2727e60000306e65802605883050b90720dd5ba04812aff80e2da043f3032f75ecbdb7e6000678d55c8b747240b0000e5fac0821702800272,
0x4caf000006e6580241002805820c433f30260742189a792f71e386b0e8e656eb9c7eee7975ba1788e99e03bb76cec1d5c087d4fd9b18ec658001758114ab020510ba6cacc0844080003913eaa01b80dd32a2411a15c33312,
0xb68aa060007da1edb3c0a0000192ba8f7d82e937c080003386a2da80e00162acc1a8fdc003c065831c4908e0dd02d758e11beb756380d019009f980065831c4908e0141b80482010621a05aeb1c237d6eac70e803203bef,
0x1921459b88c16c1060687b81500dbb8ce6580000325751efb05d05b4029fc4f0840547aa0680000ccb1f9bda7b2e61cd39d73ee91d4bad7660640388705a085e00c71822480506e60c230580b67ee0e203c0a4aea3df60ba,
0xd6ffdb282c0e2088fb027082a86028000dc0a41b40b58efcc0032c0dc385e00710d100056041550f000032c8061f8802ec7800000306e65802847092182f01f982105a21ded3d900e065cc39a73ae7dd23a975aece060e4,
0x6cefb60740f09c1982eb0d8200010620111b03c000067d8c698a0e381c0019606e1c838428b9366eba44604112c3c9e02e1085031b136709c45d243c00001c4111f68180019606e58e33c6ac0b5bb014098921c8325ee008,
0xcf69ec807013054d61434530540029f8285320a80035504e098006d4e58c1414000504ea220826000033da7b20740382d66e3740fa38824000030cf022f69ec81d00e0b40488d18cba50b10503ecde0880000c35467811,
0x74802408ac50700c86a8cf03a01c4382d7e6cb0373c060ccc4464100e2088341ea54d046091055d21a84b0f25b4109708dd03edf50d8e81b016d9230d827054c24166d4528c129e6fa000033da7b201c049ac2868020b000,
0x3fe280a51784a4280000067b4f64038095dc40c8395b3488508dc112846a8ea1ff3f4488fd0006d4d64a54110000582484e3d9040000060dc33c6ab7d1603258337d00001a02bda7b2e61cd39d73ef19e13bd770ec9d6ba9,
0x2b6531058a1000019ed3d900e024500a12264bcada0b1400014fa6e35844c0017a2989f05080000cf69ec807012280a21ac4005e8a628547e44c500000127e85097a298281ac959294bb45000000cf69ec807012508d5228,
0x562e208a22a140264509c83f4654cf28546270c9891b2a05488d1301a0280000067b4f64038093fe828d11520007a4f59523283413a0d00005a8911503d25400026e4c89d4869fa000690e4264390000033da7b201c0492f,
0x82405c82a16662014a9000820830388220d07a8680005ceaf0d10a100001a028216faa55ed3d903a01c438097e6cb0370b018a32580b2b80efdc090900640e16d2165fe034398f202e229874104188c8110681507b0f70e8,
0x2d4ba5b240c80e09cb500000c54850405042df54abda7b201c438096581b870890804b686803207004821017662b84828dd4705a80000614101410b7d52af69ec81d00e21c168096581b8068ca19cb141c3c01e4ba4480d0,
0x80af69ec81d00e21c108097e6cb03737d52a280a916a11a258ca0e11210096d032070048213315c24146ea3802f040cac00806ddc50000445038ca8000dccadc80dd726b84889170cc10924194000282028216faa5404b2c,
0x750eb1d80a001cedddebc278ca54a92e96c8836038710441a00b84a1927a85000000d015ed3d9730e69ceb9f746ea1d63b0140edddebc278af21dcbb101c01c438096581b8708907eecc583032070414584121a054800006,
0x1f0abd530715ccd80330092a45480006e118254ca3ff5d28340884a52a65400009106b5989004328001960a00fc1b440c103d8088a900958ed8c6796a000ba50a8d42a40000332c0dd014048217b4f6403b98734e75cfba3,
0x1c85a8a906a01c01c0c01c7b2a65ed02758efc067995000384482b32d40000332c1401f83686e2a401c0a018038141ecbda58e044678d5526b75b18271c8089891ec1185480032c1401f8368810dc6555996a1c832420ab2,
0x55ea9838ae66c019843a48660014ca80000c6543732c1401f84086d566324b515211b040f60224160250ab6240204806bec60a82c0006e6582803f0810daacc6496a2a403963bf019e82c000060dccb05007e1021b5598c9
]
private def c0_1 : List Nat := [
0x7b41ac470f37b8b90ca80000cf65ed2eb420044252932a40000332c0dc2804086d0fc5a8a900e0d46544609562a04c0e8927b2f71ed3ff42020c2525d1400003732c1402043687e2d45484b2b31c8324caa0b082ac8820f8,
0x566000030197b2f681986b11c3cccabdb7b8391eeadd7bc654000062a42800cbd97b40319606e5d6044678d5816b156e81304039064a997e009d0580000c2800cbd97b40303709012a65575952022081629520000180cbd9,
0x19ecbda0d01b507b6300010d59ab3000018370dd140655058e12a4065ecbda066cb10c30103e2c20816a0d01b507ae600001a083d97b45a83f07641e7a81116a0005a8f60262d4000030197b2f681982518ef79edbdd,
0x80e390370005f0ca458952000018370a01b22d86fafa0520d975c0b20a0000332c0dc280060190660e5ecbda2a4655058e17ee080432b35ba861730747b6f9c6296a02ea39519051400020816a6c65a800006160315808c5,
0x2e0004c0fd208ac9058001a1042008814905a8000061961ac473dc790f79e2bdd784ef5dbbaf754e99d0b9e736e71edb9a7b2e608280000c02c14035194b84723015b4014500000dc2806f8b61b2414071520500d574af0,
0x30b74002d6012835780552d40000306b11cf70cabb902e3646ead661cf69d8bd9758e61d439a746e75cf8170000183588e7b86544b80e0dc2817c0501068cc33b0e4c0bc00684a02e1084cada192454b53f5416df1b20a8,
0x1be3843588e7b86544b86e17e179962d60120b59b80d5b4b842136400037489331024b9966216030cb00002810c905978185cc0003588e7b86544b80e0dc05c5b05e2d43906e9126620496e82810c9059781802e00106acc,
0x124f71be00000c2800b843566c55bb8df6c8000370e41ba19c502e60249057f8501400000330660232d730005ccb310b01832a0003706b11c25ccabdc02e3846fb646ee19d96017000019872d601a0256d2e1084ddc00017,
0x260741b37c5f4020108741b28402504a00012841ae16ee1280006e22ac4985a5d11a259bb827094fc1f93ea416d94250005a6bc0793770000185036460cb98068741b2df1bb80c60810969b0b13ad90002da60827582000,
0x6f8a8dec82700ed8a083390e2088341ea02e000030e40dc1285f8170bc3845002d042df19bbb375aea5ed3d9730e69ceb9f74833c0681905202446404416ff83da126c4185b10005e68402b0a00000180b8a06c838464851,
0x1980b01000019803000000197d2fa0000197caf9000019302600000192fa5f0000192f25e0000192c2580000192ba5700001928a510000192825000001927a4f0000183704a0bc2fc5808c02e390708a001208416bda,
0x19b9b70000019b936e000019b836d000019b7364000019b6b62000019a4b490000198db1b0000198d31a0000198ab150000198a31400001989b130000198730e00001986b0d0000198630c0000198330600001982b05,
0x646adc0390f10c88c87800012f680300742c8086304a0001b8250b617e1780b995012084168877b4df0030070328599603e084cdd9a97502e001b9812086acd6b0dd224654ca800430b3c0cb73000019ec806000019bab72,
0x5a43c00017124df15d07021e0000b86e17e1783390f01afc5870216f82fc0006e17e19c2f304084c2d7089d21e0000b86e094fc40690f608b685f82c10cc8c0509140acd4039124922fc00017094fc40686e0240f863218,
0x1fc8cc5015117e0004881310c080048170ca13dfc2660223f960af311c2fc000910380b01022b4e013c370000dc05c5f91822a43c06ab7058c8d9a89102e0008780d0dc2fc8c01756eb8448ab70001b85f91523043d9bae4,
0x7dcae9b2adc102b68000710441a0f52ba0002fc1000902eadc3284f0c4fe14c811018b1d5b80010c0800481721e88d330070fe8410288e56e0001400902e3b47f0a001c23919a0525043c000860500240b81c1222fd118ed,
0x5c20005000e11c8350292856e0000b809050adc0508d17e8140381903ab587b8e94662fc002b70142fc430830580a01000902e194278625829754caa102233c6a854018a1d67ad619a3b4209096f81ad6d3526aefe45f800,
0x132425472a328cb900001756e13c312e100cf68328111aaafd628910180e16b2cf6f8424042a15c80000bab704221ded00600e8080508d41a3f83fa6956e0000bab70fe3dd70a050148080a018038a655b80002a0640ea9c,
0x4e8a10ce94e00059ca29fa2ce000089eb3d26cccb07550a1d4003526aefe58580002e2fd5b86509e189708067b4b91822c1022afd7488d17e000470925e6c100001756e13c312e100cf68328fe5c8b1d6080c07224969bf7,
0x6f85380981132c1d48f0013f4a7cd399f05e0ed42adf0c63fc688bd54a5990e859638694ed320002000b32de6642a8b30001dcab4711da640598001342cc4cd369ff4c62a89a0006f804c8e9275bca7817196000044c994e,
0x58a0383508d12c0300c032070bcc5028759e04dbe0cd1daa8420b0b5b459ca71340024ecd8a353b40ecfd14f23c7a48e83a508a94860bc0ea39d90ab53b82e455b1c0020011a9da55acecee13c6421d4001a733eab41d800,
0xc400563aeb0180cc0706b5a6fdd62b7c4c0a240e035122264589973321d4008000ea29dbb13c4428c47e0750004ecd8a204603ec53800366ad5bb0a72766c5bc2301f61d4000a001c835780550760006a8cf0222fc0bae9,
0x7d49a1f78a7000db1b433a0cc29c000010500800b86509e1883aa87022b1d758330d6a243a80002e188278650022184182c0402fc668ed4aca384600c5acb1c098436f804467aa1616b3c358415b41d4000bf02e0ec3284f,
0x2a8d2936a633345309715a1f62a89aa11154000ab1b36949b93224c2944b0559374102ac00086106081f52687de2c0000a00d6df04b80e10c20c140206088cd7c007030230580b62d40cc1cab34888ec2091565204453aba,
0x4942a9b633a0cc2e427061524a34088f0510004002dc57238c5c8001b23b44302051c09c668830580a0582ba0e208a0608c3ee2043f1046242a182b240381091b8ab154694ce9875f82a8001a733e6257e8ab00024455b76,
0x42df016829808ff9f6a78510360550006f837c3fa9c1400005f8170023846f8fe0feb843a80c56686032bf704021947001000b59678430ea0005f817608004100860ea2800706b12edf0538d91da5a8060190660e5598f3,
0x188c007d80002e13c3bbda00c01c04a1604eae99c816092138f52b65b23206880002e13c3bbda00c01c0481242c09c552ba6720582484e3d4ad96c8c8154001ed006730e69ceb9f746ea1d63c878af09debb876235463819,
0xe3b51c009242558a612e5be36d1b1d02786fcf7b61244484000073e8d008d13c000cf0540d84444ec00188318c8136954268000fd156298ad486000672dadb38661fe001ed00600e0a404aba6720582484e3d4ad8578c8,
0x2186289a13b09c16d86b050cc38dc13242424886d9312364fca1a8553e30cbd1d03b654208b1c6cc458688001b65986d80037e4889100012c1a9a8b40258598001c03a0ccd1b0db1b6000e73321dc5051a92200013ded006,
0x65604467ac58140e2040db000005ed006032085be29c00e0240b8bf14013d0688d01cc54460aa12c1a83bb98734e75cf88705a0a46883e084351698321f609d988ed2028e1958cf78cf09debb8764eb5d4ba41fe1c4342a6,
0xe064500aa0c43a45b20d5f45440080002e2fc008217b40180c8a000edf04382d0520254e07709e8340706a11ac54460aa1a236d9882781a1ed9c8ff7d81742dabe7fc5d855000042df014a504be3c07f8006f805c76901,
0x1c88582103e03a0640abe812c1a85fbbc784f19759011a2ff1a08660ba97c5f80050c9d94a0d81a200000be87d2fd5fca866ce2a05f80002e3a47b862052f680300741a03846afa4042d85500002e2fc008090420a5ed006,
0x7ba3905b2185f0f78b60bf0002a80b8e91ee18800a0d01c1a846be84043904a8b642cbe80903e01632d1c03d17eb686987750e2fc000171ee3a43120d01c235010b65f42a908398734e71cf3a174eeb1d83b619630405801,
0x1c8904092da084fa1f53f96d2d953b0e02a00010801d03205403be802e88dca901582355e32da784fedde3f52440000b8e91ee1880708e466be0038b640a458000171d23dc310011542fc0385000c8400706b11cdf1eda05,
0x5f4939cf0c11961ddd0ba7758ec1db1221c8255208125b454132a5516a22d4d8dc1c6ab85f80017e0240b8621d20a0160f7106459080074700f40082010c8cc468bb5f430465a4e0eee61cd39c73ce85d3bac760ed891095,
0x2e4893b81d09e8409100017e0040bacf6e603033beb2a0000430830580a0100017d02fc0b8e4230e5560a7719e1ddfdbf2244000008170c43dc748bf0120801402c1062188b21000e0540c81d7308cd1c39a11a2ec1eb9c,
0x1060a01025b4986e0c60001060809b92e28696cb5000002460720860580a0103e817e05c9108d122ca4668f161613d0800703259df53f66bcd806c12200021841828040955a085d0b6a196431d14a59c00001230390103e8,
0x2e62f4dfa47206664cd1a12b094c9a97141040c0000710c080b0107332668d09584f4d649f1e548c6fc0000771ccf89f19a000714be9d35e86640011a27c4c0f691a0003184682c0508fd1b23120e65c001b83ce8fccb000,
0x3f632038adc39c0010800719e005f40202a01147208602e1dd6d3ee138e5481b4102c7dcfd8c80e2b70e000005046046b2918c244038cf08a39043083058081fcb8f1024116e305668088541fd46e5a8cb197366c2599989,
0x1c8461608cf08a2184182817e05d0800702a064e02877f03347888d122319f72904ac42d3999727e6389733f6822056e2401506380002c050080c628531c6e0d9b3331c000630911060b01419632e6cd84b3331c65c001f7,
0x2fa00b8200500b041886250540910e423002975a7719ef183b84f380fe89100017e0040b8121aaacd63865202461082492504a000028040005f40172a03908c04558233c9118e0b013d6d28719a488000017d0080a8122,
0x1fa40c0020503201d608112cefa9fb35e6c03609400017e005f4122250bad62ae91aa03046acf57e3909100017e0040b865230fa5b980f2504a0000bf00205c6398e0ca461b998e00031c050bf002afd628e4018b3cc7000
]
private def c0_2 : List Nat := [
0x180cdfb82010c541470111daa24788001aaacd639030004884b88e0d60385f80102e39022ac102233c6aae9050219948cd1e29a427a0500e4a081b4102c138e70f1000218278e40220a1948f100e88c4882c1aafe481b8f,
0x7d83786c2f72ce00081acf018fdc1008651c540000171e21fc7f0bf0021948c37332a048128c740a9a40380f492488000bf00205c9100e11c3c432901230dccca81240ab74038864923c4001220d62fc0b8f1206dcd6784f,
0x12230063018070f5de53d67aaf51e9bd27a2f41e7bce79af31e58084d29cc859970000045f8171e23f83f9222a0114848e40400a0160830dca393327e4ac0300508d19ab1c08b0b2ce151028154d29cc8586e000ae9af360,
0x17e05c788fe0fe488a80452123903719758eb04060330720284718e51c2c46a008028a25010cd0b07015d35d6befb06f0d85f21b8003586aa450870be6307000006e1e22fc0b8fe0fe488a810900239008bf831cb144508d,
0x7f06396288a1808141c2870b0334b3b576a8fe48a0be6341b80006e10c03c008bf02e3c47f07f244540229091c80301983958a044852c101423938008028a25010cd0b065d5d07b6a61ec0035d6befb06f0d85f265c00001,
0x22704cc24111e2000373da00c064038870420245f8170f6a402787f41a1ec0006e7b40180c8070420245f8171fc40574a0d02213d4a87b0002fc008171e23f83f9222065407210908a1b80788612c2643dac752004404015,
0x2761843305d61a3ec000bf0021b9ed0060321ec46807012808720876580386e82902e858093311fccac678c512a0841686a1b63edfb8321a8a1d808384704d0210966f8e09b38a50d0431531ac3144ec6c0e824216d9130d,
0x10ef68030190f61a86d86709ea414a8ed022b15438320020003d89611a1a80706e7b40180c807042df04382d0520245f80102e808720951bacb1fba160640482133118a3f86db2b19e3c47db3909c199700db0001c4342a6,
0xea0000b86500233839beb1e4ba46504f50e3b4668380181882c01f1baafc0508a18c1b8109502ce425aa3572284385f2fe5229b06c07b00005c0087319c329438ed52aa406a887216b3d399090dc0000b80117e1b804821,
0x7d83c562292574280000ce0e6af93b2ba1f60006f0d85f23c4003ed70ed04308660bac346d8000eaadc3db7c076b5870ab36e62fc0001504209435a184203843d800002338398170ca189f580c1e4ba43dae41c22803a870,
0x2301b80a82140a2fc000a00ea004670ca0e605c060181e4809068e41ba1ec7f07f50ea40ca88717e0003a80119c1cc0681756e1edbe0bf0520b5ed00600e065708a00eeddd06842122264070f242cc55628271184046d8fb,
0x7da995468b51bcdb4860000942a80b8f70ea004652184200488b2160a02fc0004a1541d40cab3430280000750023380b8a017eb1480918598049b9887094cb1250190940005007500205c060181e42fd0680a18c1fd0b0e4,
0x76ceec862875d61dde32da784f05de3f57db019b383b00005c250f716c3a43a8aa0763905f80741a0397d398734e71cf3a174eeb1d83b60023290b03e4700f40909611a2803db7c12a3383980d1a6fa56d3bc784f0de30d1,
0x1403c81d83b000128550171ee1d4008ca00e141081161540000b84a1ee1d50120d11a280000170943dc3a8aa0763a4008ce1941cc068e412a2d83db7c1402fc03b9841a859cd00e0240f9ce2fa470e786083d742e9dd63b0,
0x22c2d91c0a746684028afa49cbfc1e89511a3c80cb981821dc0939a5b4e71cf3a174eeb1d83b6094fa5de3c2786f1868bed4cafbc25000776df01d8095d6f19e13c17782c1fab657ec4120484a0000040b8750943dc5520d,
0xe6a49c3c0c1e0db05f8000762180080d1544107c387160001393240fc2a8000ce01ae25c78de1ec3e1920a00001283db7c076024008ca420bcc0c8e41bab3d208050ea0003db7c0762184182c012004670ca0e60340b8e9,
0x2985691fa471de66490a5362c5782500030e4d510121000004670ca6503605f90c0000ec430010e605c652331da025be2d6018a3959b7304e0341c8db19a3385833f6502fc0d0613ecae4528d10000ec04ad6018218008ce,
0x566230583ec11e3806f30054c3103a8000f6df01d8861060b00480119c3283980d02e1283a80e11c8cc668ed1bab5806039566a386db7304e2808a8d12183806f29270e1f8823055b8e5da23ec118c48210911567e8b012e,
0x420f6c0708e12e459ee88c1c83243a8a75aca65c90ed07209c503282182fc782681d10315c84a000fb4333421400001d80932afd0460000023281d80910612803a1022c2380701c0301edbe0171c832453ad66243b419839,
0x9437c7f07f1c2540329950940001d886058024008ce1941cc06817094194278627d640d4380c1e4334768dd59e6516b054026df15086b082b69abb5a6a44442500007620c0480119c3283980d02e1edbe04a00e0600e006,
0xf6000408011942a12003b10c20c160730ea91cee29f2b466529b402581d40003b10c20c008ce0e6744e399a332561298750001281d886012004398171fc1fc7ba6651c0286300c030815248155c24603706e0000ec04817,
0x12e4a13c9037dc42d398756827380b07500042c0b8cd08a25c1d8097dc4600e80119c32806bed71e204823055b8c919b0a84805a8cb0752985ccc60750000ec4187b102004650a84805a83a98726a5c504075000624d1b10,
0x760b0008ce0e65814f8bd37e2c00018726a5c5040ab00020cc63102b429c0014c2e6630500000940ec43009002035a09ce02c2300006e0940ec430090023283980d02ea39330181e4028488c6466814668155c29a48c045,
0xe694d8b15e17e0001d8096cb0305e80009c1f99f8b00001281d80910c88c0520503a3184886e0023291982702e1dc418ce0e6034463ed71e204823055b8c919b0a84805a8cb07b14029c558b048e71ccca5362c57853800,
0x58e88d19bc601424463205250e61cd39c73ce85d33aa75c2c0460a7782eedda8bd102c156e0a80442812005d3fa2fc6892e26e6304600007620c008ca32c2ac3d8d10000ec418011942fce2b0f5ea6d85f80007621841801,
0x58024008ca0e603494255124ff0580000760248187504e05c3b84a002338068a014e1983230561a2044912814e0002500119ce246f01a3fa29c0005b0bae24500000760248187504e05c3b86e094218008ca01a0300c0f2,
0x2e1dc2503b002338538b0712379619fd44efa8110a70000ec049030942c05f0b243c4005f8811c0fa9048b00001281d82c0120046500d5b82a11b80740a90c608bf0000ec04903002034580810fcc14580000940ec43083,
0x12c110281903ab583a8000ea09c0b8770dc0046700d11829c580b28182f50906b1401983237c61a09c0006e0940ec43083058024008ce1941cc06928014239fd2eb78c2c80000119c32839aec3fd030152861600003a827,
0x2e09c769016520390801d1e4234250861060b03980d7f6fbd328750001b82503b10c20c0480119405c138e922c84003a23466234138000762180487504e461b981265e9240c0270001d41d80920609db98270001b82503b,
0x5400040003b01205c138650c440c008ce0e6fac062cf09413dfc09105811420aa107a0002503b058024008ce1941cc068170dc09c7690121eca54389c01c1dd082eb00e3551c0755b41141eb7304e0003703b012004650ce,
0x51090c088074ec85463041000b390b81907a00137aa01220ec001fb3ee2bc138002284385f3526345a00b80002e004398ca19c0ec0482c106218250270ca13c313eb50efe0060f219a3b4050914ac1501e9676aed488890e,
0x2ce19d97b138001c1386230230000e41ba25557077000005be2b464052cc1aa34e0a006e87500061cc5b204509b42606e000004fd20029a1500018d3128a42500006e078220414de9f4600410002f85d0a207a02410829,
0x9b53da9e1b42c0000011161dc0388c15288d349532964b43aade46a6d83a800716e4c6f8f757629c000010ea22c0387711829854a694461a4a584f25afb16f3251766ecdb0e2126c6c4e13925e51098ab053e7703a800,
0x1529a51186909efb1928bb6361d4581cd37660ced263126270250b227cce0c297b46c1d400001164580a6b1c6d4d98880b2000d4530b562202c80013925e5114e89c00001ca11b6126a104e1932724bc98aa53f4d3461893,
0x6427000008040df16229b24824c000011442e85f03d0120841482d10ef69be00600e065cc215536cc1cd02407c108630d4208e75692015dee7c1908b01c258792e01d8ca867bc6784ef5dc3b275aea5d206e14e1dc460a6,
0x18064033da1263516582010ca61468132083b1792dc1e62700009352424c002ce042df14d8b2000270088b2018b394a0701380004e0d4022b2c0482010cb394c28d06604c822885e41ac590000500c9658a700024d49286,
0x82700037c5362ec0000c164df14d8b20000e006008042a816a80416400049811138b194a0701260001c89c010df15109c000064033da072a6009899544a34358745e4b8c7e89c0002f85d0a20801d40b09c0ea0004e0b2,
0x7203dc84b2519a001c5b9372e3e461800002d39c2869230ab05f8000180c81c0bb4fa5185e8001380581303d012084168877b4df0030070328559803e084b48192371d8b819b1751640005909c1380004e0bb0100854c2d5,
0x182344000751640884202a13c2f4618190660e51d27f0ba02035874524a6008813132ca99b28d1fa3340000117a2ec0406b0e8a60098351329f5468107dacd9490fd022ca8608c319ad3c3906954c30c00001022f9872118,
0x1c40b01f24042a02c1127f19a0003a8cd0b62d41a03b0ea0006d37c076345510070440987102c07c8541d8000200b47100702836c1d83b0008dd150c01c40001102642e36c0000802a08468810076088132171b40011d22d,
0x21e0000890c27cb9d5e1a1218000ffa0a34243000001516ab03490300046033b471da0006d111528a48bb0da000a3d469681b4000038144869f4b60cd0001d40f03719a040168e200e0506d8410820002201e06e34403815,
0x63645484b8f21e000008155280751b8ca1800d4190281fa430878ad14660d8da5822a4243494b55e40d8a97922045890a8235e6e16890c0006f0ee2ca242000b02d84281348b000002614a697b5044400038c68813c31350
]
private def c0_3 : List Nat := [
0x2a3681210c51ecb8b410c0000041c81046e0c80a8da0d4091cc39a738e79d0ba6754eb80e8ca1804454a01178c42de0bbb76a43087b44250488548895564300000113e2142e2a62500018da580a213d91922000004568a3,
0x1963041b3452504898da560a213d92922000004548895564880004403c0dc9100719a0186dbda19a0002201e06e8dc058280648e80a8194fe0881ea1510e351982c42224880004403c0dc0802d072b38110cd46e02c19243,
0x306768ddac92200009d83e0701489695e708580f39dc498a5d1e85a0a40001f038058441a692128a4bc290520000041c02c35c6d8bcad027600125a3d5541482900007c0e0162ca5a279c9c8000700b0d79b85a24d00023a,
0x9a164002fc7085c4b02d769a9302605a47a488000012f64d0818000020501c0074740cc6d06b1820d805850038cc088a92022428910ad146c6d2b1150a2425c510344ac54880520a4000008522f64d0290000020f81c02c,
0x1463e58a903000005a78720d2a985f8000020e1490ce0580f96587717e2982cb4f54c1a42c8000022a41f13b1d2c9451b194ac40c2c8590000042c94d2e69302c8002200f81c02c2424e4911e52bc9694b34d0b25811ead8,
0x2846a4e9a200a4001be103546cdc278e967811c000750880781b84116a22c5790c19a0b01c03e596088292400168e93f8470820001c0070280702823a0160cc1b0c11963683585201ea348885917e40da2b370c414800001,
0x208ba04b398734e75cf80e654f19e13bd770ec9d6ba97480844d8775880c8460a94d288c2c8521e41b9430420942fc6692d160d64e692027812800062680334001cf46cccc758bf0007351ab321d4188001443561502c800,
0x770ec9d6ba97480901f0c6402b107906e064a184b09b084084460771529a5118520b2128979312364fcfd35953e468c491f39e188fa04a0000043a81e0822e8220a207a0241b82948601d0a82407c3186a20117c21c0cb30,
0x17c2e85103d0120841482d10e90c0381942acc0630d413641100ac45d02bc1900e65433c250475c21c834aa60820000087503c1045d0441440f41b829486e61cd39d73e2f8438196604100480742a3517400e654f19e13bd,
0x56610c1f82502411c2904a08e00020ab31aa0942d85d02ca502c800088099510520001290a8090509001b8345aa128000220549fd2016c09400020ab31aa094090be1742882029458c05804a1508e0000087506e07822041,
0x20b4148210560c54004a000004390230d27a8238000823555984700e019ed04a17c2e8512c60820002380700cf680c0140b2105598d518e10c1f825024149168b509408965ac65aa21888b2e094001510da0940002c841,
0xec2bc749f80ee000008690b216400001046128250000a61b445c0f0ea000008ad042df016901224cdc370000020b4148210c42a456a800c4000438214d2a412c0b60c40000088704221444a580b2000f71ea82034c29000,
0x4221ded29400c01c3a84a0b27b83b87208e1d85787a3d813c3f901118234600c6466b64748ce710ba0820bf000ad87d88c0000042c84a7b4019cc39a73ae7c4382d05208420862748ea5d6bb30dca412c09f1462d8f5280,
0x57c22c578e308eb540981d5c083c272866aed68761126a4368000bf78cf09debb8764eb5d48d50222885d0be08202443bda00ce61cd39d73ee90310cd5d02355f08b15e11c66800208421980cd000004510ba17c10563009,
0x11a0386d0861060b0140201442fc6a8ba19ab388401117c104752564cc27c428a316c9f9f602b1ba9d97087a41e7a8298eb000004160280402a456a7e1d4000510bf1aa2e866ace2100445f041588ba01900e0d42344b0f2,
0x722e58ad98d4b647c001d93c85754f11b00083d0208e2340000381d444b544d90c000368430201442fc6a8ba19ab38088be082038468eb2069d83d0470a6d8c0381d444b544d8eb000004348230e4104458af3d440c00001,
0x3ab544310c12246c038280461c8fb07f19e209830a317c04475b281e07dc54a3818c20d1f24636a7188f9e636ebf5a3138240000008ba1443346d0862061042385317e35567108234430488831d6c3cc58230e47d816020,
0x1442fc6a8ba19ab38840be022368140eb6502184182c04033c2087a08e7d82987f104c185191a00e074862d5122318781f71528e08d92026c4b57e25a36a430000011442fc6a8ba19ab386d020058420818410f411c2991a,
0x5249d80c00a1223195c8cc1d811cfb1f70a61fc548ad2348e00a81d176a3c85b37236488ac91f3cc6dca223f2180004182c0409694f18b2440004182026c4b52d1210008f91a9d9240000a11b53c88f88d80000240c11872,
0x2d62fc000011b420c4310c0403a92b09f10a0a0160a34fc0ac8f8a217e3545d0cd59c420209ea3ee14c4d91a5aa1589100008222c579ea23e000008a217e3545d0cd59c4205f0111b40a075b28058080678410e408c8190c,
0x17c104f74100ca4052502770e1445b10c00004467ac419a081490eb000b017508e1b40003d0765b8334000011442e85f0bf02233c6a8cd59c4206d0200500b0418861d6ca0860ea4ac27c428a34fc0ac8f9220f43313b2b9,
0x74c0f5d590c1a8cb9658861d6000008bf032019ed2b30720cc060a21742f96202010ca4866874762ee1df1222180ac118315004300005317c104f741021834c86000002218418200d221444a56244000298bf566064060ba,
0x4fc0ac8600017e064033da566030510ba17c3ac862c40400a0161225244c50b91a2103ac0000108214c290470560c53f1310000446a0da208421972cb10c430000bf032019ed2b30182885d0be1d6b006d08e124e8082108,
0xee2e8002c65d403879a0c5c61385d0000822f85d0a217e0300c83300cf687588b15e40c862c4022351659081c6ba96900e0d625c79813038b8d0604e6b0a21ad8ec224d4c510000020801402c106218910ea4ac27c519ea,
0x19814c6284717400132a6f2143ac00001144105aab580622b48a9f73f631462800042f694a0060322fc000411b4085ed04a0b20180381981ea502987a0a42f8000a208222c818e01c6271690130382e9ed04a0b2018f7019,
0x17e1d4f707708e1e83b2d90ea000670111442e8048200500b043093116b006d00a0fcc884980008222c5790321822c000934faa347809300035067011144105658ba17c2045fac65800cc1cab3014ad87e8eb01005144201,
0x4918a9000004568a6000004548a30000045309f000004518930000044f88900000444885000004428770000043907200000434869000004188310000041582b000004118230003506701108224c0601858c02425059,
0x4c0163000004cc150000004c294d000004c194b000004bf149000004be13f000004bd93e000004bc93c000004ba134000004b9123000004b80c5000004b20bf000004b18be000004a68ba000004a58af000004a48ad,
0x408fe403a481c445c743342c8000160200129bd9122a0fc01c8d075000338088a20ea16c5a8700120b1600da0143d9910700003383800700cf688d2041ec0295b07000035008a0181e854050815809e038070000004cd801,
0x2e00001082d7b401803a0181e854050814e45a8000700ba350670a216a590b38002c859c1082d7b401803a0181e854050814e45900016756c8047b00723459c0000a12281003c0f42a3d88bae02ce0000482c10c1d405091,
0x11227d288700005d0b81722f20000c01c596b488b9740008547020f418544b90001a8338b90090582183a80a122811fc807032075242d522e1d4000d419c5a8b811a4080295b2012001f80a0eb2e40000381903a8556a917,
0x2e85c100a042d640c000120843181ea0122e061691030001745a88b0ea1582b0002f20482103d22e381692ef0180396aa0f0ac158001030420a42505923e2244fa510ea000510d40e0174b387520622cbc8210521282c91f,
0x3a5916a917222920b200023e0b1150c6014388048e82c8ae4ba96400047ded16a00c31803a0123e0008191f01a5901f0c6402c88038f623447c0010323e01c8d2041ec24863ae35b845c8f80040303c050f657247c00103,
0x1b25d0000cf1541f885bf52e0000b200a0200b05540f2ce00100a2a058590000070284690200a18e9d90b88123e0005105d0ac47c2b00023e0241002c2c801c8d20401431d37a1710247c0011f10c0b004a2a01431902019,
0x2425f0ae95972256d2da9f27041da310f0006d4f22fc47c4d8bf0004b4a78919d72aaa10d817c000798dba3f5fa4e0bd8006b25545d2e52aa000ae9592f2e44ada5b53e4e083b462f2000f314468c5e4000201d49f934b88,
0x10c43d391551d4d052b0890b8c74878000403b0660720467d8fb87f10428c533375cc8e08d97b2425e52d29e2462f0aaa84360554000560e0ba0100ec1d03306a8a208242d4790f6885d03902309e7d8fb882146b98bd97e,
0x14c24c8aa9149cc187491f0003184680a01208416ae84e42a84087e01ab64168000ac1c05110f0125a95f0c621e0002b0701441048f964014228468911803196020419e3540a81903aae4b38e21983a0762d507a5c174020,
0x400a0161224ec13898b2201aae4668c705a000878530ac1c05104101430016ac019eae42711f040a18660472180b40010f0142883805605ab0067ab909c3546008d11414c2d841588ba0060381fa5c00428619811daa357,
0x10a2995408960235c64a770ea00143a7e0ca455730700000e0190a314c9f82b00012c1a92725614614c000a20e0158168b51161d56200c58c355670e01c6ba04e2d501c3c80981d5c083c2702d000158380a221e0b55f009,
0x21e0002082d1082782390c294574a9ad70ea000168a211602c2088413c11d288256021ad7d109180385380107002a00aa3b06a0c83aa771ae46013a9903609c0002d13c210510890ee24d5408b0001041688413c11c510a3,
0x476e00540271624292ea662241600f8fe3dcac87428d65c1d4911493a843d4b25a3822cc989d63cec5d969912e62d1610270001041688413c11c8636a6b2530988001800c931a8c244000f29cb5da47c000ca06ab796b9e5,
0x6a22c2390c0b02553300f12c9600a8254944613b8b11a8428598b42e2c3d8407d1680001a90f5da1f45a00006a0c94b25a53c2e0598001943001a83201622c2082d1082782390c1449440a8250d6c057d0e12129c00803e
]
private def c0_4 : List Nat := [
0x7f2ca87eb343fa381219411629155693709096c240002de6e0f3aad2a6000138a31800d41908b0820b44209e08e9754c8b11b23a53ba6601e96012874636c388a8924e0c940110f0000b44f02713e1044202b3d428c650c0,
0x4b005412a4a2307953b8b12149c0a98e70907714f8805dcc40b98270004f968adf1ce39c0002705a2784f8411080acf510f1685b8db0a318011c4aa6601e16045a5804a055251e52a6288650352309dc851f70221ac5400b,
0x2d04508b0820b44209e08e28c6ea6601e9618d87921e0001388b0820b44209e08e93851a5601e9618d879168000450b14ee1200008b0820b44209e08e430190351803281389f1460acf510f0b02545a2662dc6d807896,
0x12054c0016404e22c2082d10827823a875cc54c8095300022c2082d10827823825086980b20001161041688413c11ca9a586361e4a980004e22c2082d1082782380f12e269333154c037c4802551cb981c0d34fc7a818953,
0x5f40d88780004e22c2082d108278238b40a02285895321ea1c339124820481f2e66369f86980f06288cf50951680001388b0820b44209e08e9392b0a32c8000b208b0820b44209e08e54c4f8a3056c6cf500f12e26933315,
0xe824809aa10200e14c8d91d2c94b50001622285a0271161041688413c11c512871ae4608aa7e5500401c0852a61ac3a10f4cc2654c96706c2497d3251ee43c0031561c3dcb38001161041688413c11dbe2602a600070851,
0x144249be074732e71cf3a174cea9d73b4774f25e39150903641385015004d4c83846e1740605b714f11dfb241145398f27d3d4430a791e25c530a2a0035649cf48be0064cc98803000df00982723a49c5813129649c0037c,
0x29a78a089e1352af13a14a006000138a20a00b48789f13c1045182b3ee2a01c2374fa2d0849f610811c8a848162430cf9ab346a153e10d29abb8cc8f22ccb7c3186300043c4f82d13c1045182b3ee2d0420472d4424fb0fd,
0x7000c001181c81202d8006f8e65ce39e742e99d53ae768ee83a3c978e2480982d21e27c4f0411460acfb8a8162228280b404e2102390c1445a88a9090907d86c8fd5320301c27d46e16c2eb1e714f11dfb2400618d37275,
0x8e09c01a4e14659007a5802a2d04ca5d1c827c159ea0b0894608253ee2a08c00a4ee0443590a19cfe5950a24fa2052190c2e64dd000630002d04584105a2104f04711443c5185b2a600c358740a2c54b3a6621226550a99,
0x1681041688413c11c0188b2c82652e9181c809d270a301e9600a89f0567a82c2250149dc6710a3ee044358a8182fe5950fd6680953e8814867f46a0531b21ec5f0630c6000a19961b20012db102b42f80008b0820b44209e,
0x2e62ac3db0f4b4560018002dc6d8f2aad0f6000318181681041688413c11c0188b2c82652e9181c809d270a301e9600a89f0567a82c2250149dc0886b3ee2a06090a19cfe5950a24fa14c860be2e6b45772df1ea18c000a2,
0x370658fbafd0b42a0b99372728dc138001161041688413c11c5102716800d270532c827c5182b01e264f51f74b09745401504a1ac8c0e40b0894050c14ee044670d4214fe53e9fd6542047ea4366818cb794337079cd5afd,
0xa60000182401022c2082d108278238275fe28d8ca582d009c0000301054c3502402822c2082d1082782390c144460721e704e944a90c12129cc082386fe5111fa142f409c0000301054cf38450480501689e1441044f8a3,
0x1041688413c11c018082a63740a02b13e7a82c0a311696007a23014091249184f242d3990c2967690986300014c018240288fd7e9370b4000018082a60504584105a2104f0470163012889f1460ac6e9ea4b016007a23,
0x6503f59b1fd1c090139a140f67703d8000820b44209e08e00c0415305627cf50581460501208b4b003d249181ba88c0527919edf05110b3ee044350a80a6fb5940fd66c7f4702404e6430a58636d45045580072cd0ca087b,
0x149e467b7c14442cfb8110d42a029bed6503f59b1fd1c0901cb1b62828d45580027c2ac2082d1082782390c0061cc7383801054c1589f3d41605181404822d2c00f4924606ea230149e467b7c14442cfb8110d42a029bed,
0x8e00c0415305627cf50581460501208b4b003d249181ba88c0527919edf05110b3ee044350a80a6fb5940fd66c7f47024004e5049ab741680002082d1082782380301054c1589f3d41605181404822d2c00f4924606ea23,
0x5a0ac4f04114627cfb8a810811c041533d416045a5801e9248c0dd4460293c8110d4df06790b7daca0fe8e04809cc138732184dd84b1009a1807e3173b82d0318ab0704e4738a017e4ed552824601b0268000820b44209e,
0x6020a9b7c0e61a8120141161041688413c11c5109f1460ac6e9ea3ee9602c0a801e925119180149e4088cf216fb5399fd6503807ea4066c1343d85a462770402360702809d910676a08a0935098c202600000605012053,
0x2121041688413c11c041531c894460a73020dfc0a2380b04613c90b4b03f95904d620bf4e606000014c018730d40902082d1082782390c5dcb7ce61c3708e04ee85a00000c3984105a2104f0472186c8bd2df09a00029827,
0x14c018082a61cc3502402822c2082d1082782390c14409c262ff4a2be08c0e408a0cc609094f29cc088d502042d1c37f4b0160540fe3dcac87433009a180b985a2f06c08fad704e0002982709828845803048bfc352f8,
0x5fec645182700009c488530061a80408b0820b44209e08e13528af818213026800006020a98451c82644881405a2784204113e28cf52230b013400109006020a98e42301cc4584105a2104f0474f29cc0810b6469607f04c,
0xc0000018730481041688413c11c8605a3be70d6c05a00009c5888a0a600c3986a0481041688413c11c8632757a6f8d32d80b40001388a006020a981405a2784204113e28c158dd3d488c2c04d00014c0182411609c4c84d,
0x216c19f6a731ee7edca00116a45d1ba9166c1d43005a2f45cca60634a4724a598f5ce0040002711400c3984105a2104f047218168d919e56a1680005305a5e8a6b7e0c60001388a0061cc2082d1082782390c3385e0d82b4,
0x3dc37c2eb2f52a0e06a90b46e8a9733ed812371ca3360c01683a97a2e65312917131e284008001161041688413c11c018084b026426a51196304138b111414ca9b7c0e61a812014218289118580ce07cf71524f2174260d5,
0xa600c041530d422c2082d1082782389909a944198c1002298891520983f97303f1aa9cd4a8df0020002082d1082782380301022c4c84d4a232c6083304e2c4450532a6df03986a048050860a24b00047209548219c0f952,
0x4e2c445053006020a9b7c0e61a8120141161041688413c11c860a21c83744aa414a219c0f83318232ca91ee1be1754a8d55cc3f92c00f216cbdf68387288891b917812cd03a85a0c05e8b994c4a45c4c78a10d80001388a,
0x4e2c445053006020a9b7c0e61a8120141161041688413c11c860a24b003c26a234a21603381f18232ca92793dc9cc6a85d7da3e5731fb728cbc5a9171c00e148b344641d42d0602f45cca60634a4724a598f5ce00400001,
0x182130008000d809c4500301054c0a08b0820b44209e08e0042d25801e42c26a234a219c60a790020000083f0a600c041530d422c519125cc5487f05a0001b0018081161041688413c11c008a314c945398c100200036001,
0x4e8318a2f902c3c0fa82d0001f840ad904e00000b7c4c03904bb494f233c6a90b4e6425b687e102c14018000820b44209e08e22c0180800228c26a582d00040000301054c0091804e2282986a1161041688413c11d28952,
0x14625db710411cd9186b051d24441faaf648378268000020481f04260a03465bf95c0c00f703709800000b6d3e40380b36f0a020d06041000005be02b14627da4a584c003c4b8e400602860a660280801206a0e688c2c2ba,
0x18e355bdaaf1bc130000012082043f00d19613016083606048213006683c0260000021b44087e13e0ad5d0a312edb88204d01a32c82b001e00d0f71ea188130163f9644244298000da2043f04c04e130000b20680d000001,
0x4158a36dc7d40788703c111b88501062290aa220243781e83d000004168820d2df0158a313eae8208810a61442636e3ea03c438166e21404188a42a888090de07a104000010da2043f09f056ae82636461ac1474911,
0x98135b71f501e07822037060dc5280500169011b83e09800000841098df12f82d0d20ac4c0a81fa445281ee18232c2204d6c8c14288e91aaded578de09a00000b7c4be0f47f8fd2223c12803318232c5cab91aa3794a04c,
0x18ff5670bd06014c000010e8094041041fac15868e01249bd9200209a000008b16ae9642d9114c413000001104385a40480820000082b6f80b4410414be131b69f201c0781bb6f4a014005a3205a00000b7c08297c158a3,
0x1fa445829ee08814c0000105a1ac040416da1d01282b1461404504c0d214c1e8981fa445829ee0881300000105628db71f507a03c0f04406e0c12430007c02d1b83d000004128210100ac5184d6dc7d40789a4ca3787028d,
0x760ef1db0410000045182d01009435874082131b68821c21212b05a12c265888f05f2bdcb602d0000043f08160a1300000105a1d0358250100ac518416da131a40690b43f429b0d4b801020800002db9b89680b400000898,
0x4c0dc84136d3e4414220376001740000105a4601585d6f8981b930e10413db69f201c079b7b3f0a01740000105a4548c02b1460200a86b732db5ce0821c2e78b53a1628c38328415f23c01b9f50ba00060ba744a8b9d63c3,
0x754eb9dabbb0d8c14700aa4f0f05e30600000fc6ab245283783600011c0ac4f84c5740fc6abc8566c91e28de784b19debda76e019d8398758e69d439d746e7c3180000232c82b004a01e8300000020b48c02b0ba1d065b7c,
0x6dc4107eb051c0ae5920a80209bd3e8c005a00000b720a2c54413484b22287834b60038c3180022a4601b05161c104328410000042e82d22a4605189f6f8981b9069104c54470976dc4447809b2083f5540600c694019ba5,
0x1d83318e8630000ac5189f1500a8529f70c0000008740d60940a8085f2c00261081c0104080386488b47e8f60c8e1d4910a0ba00137a7d180104000011460b48c05d0c00200a82104a1ac3a399098e71cf3a108218c4909a
]
private def c0_5 : List Nat := [
0xd6094108150100b4158a313e04c4909a0f61743a8600c646072305172ae5128d81c03209420f0929704e048080208fb013000268490b60b88943d8000021d01282114627c2e8600c6c145cab91b03218f07500028c4f8e8,
0xc8461bd05d0000043a06b04a0204985d16c3a5928100721d57cb00098420700410820001282105628c4f8600ea3a0760cc59cb54fb8440ea0000087404a085868b90ea0000087404a0845185d0c018d868b90ba00000874,
0xba0005795e2a8b5c500005beb60f309e000580ab2d81300012a25b3aa22c000ba2685fd2a0840009bc1c0f61fa191490eb1000000081504ac0035af91c04203a04c05a04c2080a0109bc080d11261dc5b0e9416e359b8eb,
0x19a21932884000004168130820283a06b04a054040930ee0ac5189f5f2c00261081c09bc0802c0700f86885d100c35c684422e15cf72761183ec5890a1d6935470351082604599213c6cc501222fa74d2d2de5a06407328a,
0x1c0c50098000021d035825042020168130820282e8600683606e3145aab8c260e00183b146b1a2d0030000010c00943b82b14627c420ec19818cfb8b606e0d1bc84001ec681a0000021d012821010c35828f008845cfb88c,
0x1281042ea175d41901a000002ae9268b150c348fbaa80601740000163403d8282b14627c260de49ab39468b1070a193e8d20607dc2080000204d8d00f60a0ac5189f6281306f24d5aaa34588bd50c0c0691f7068000008e3,
0xc6c3582ab922eae84200c0000054324d1622100005d098ae82711a0c600000a4d1142c53b1000c8995121680ba0000082b13e04d828342001055d24d50c2c41a00042eb383084100000409b0505628c4fb1a778f09e3034,
0x3ee0986dace00e0f12023707c0d0000016f897d26a501081406586622245d2ba4001e0481f34160a9f42e0d263a7dc1e021000004168930ee0ac4f80802a0841286b0e8e65ce39e7420300583306c305d3875758ec1db034,
0x14627c8b91404c2043d31f3ecbe47208211c25d3488b0000ac5189f05232c1a01207efb43aae31a4190fb86304c0d00006622e18c3a8000029017f0500c6000008cb1820a41a30d1720d0000291963341982b14627c80064,
0x18232d670b919a1842080746e0f0f51f7136278000011160486a3001961318a3282a2260000010c6bf82708361ab64ba88b0000044f82b05a1dd5d00c6f80d045b000241d431afe09c20d86ad92ea0d0000010180b44982b,
0x47e98497034000d29ae0ba16a000d295e3bc9d05a00005a1dc15c1047c4b055a843202c85a1603c09d4558007084f8d9abd60e6485a00034e67dc20b2000708d8a84156001630de650ba8a88a20000055d01207cc0014833,
0x180841a077574df04989813c18d7f04e0ae078280831142c4461ee5b24602f00d60a0fc6abc8566a8de2bc277a28814bda00ce61cd39d73ee8dd43ac760edc78acb0708ac5a0ab33a4f15e1ff320504960b534e67cc51ab,
0x4e29d6caf90c21d882a1b64a13c1a00005627c130810f47d855800018df0168931469c133010214a8d3b9180680000080c6f80b43b82b14627c1083404c2043d1ea3ec7dc410e1136c50470974d20840000113e28c1582d,
0x92b64f507a0420000080c6f80b44987705627c1080b0500c81a8ca4a0ae81a0e416c3854c8ab6000481f82714eb657c8610ec4150db3709e0300000113e0ac1687701808405a50574328600281260d0410ab6000481f8c7,
0x1c807d208bd0001a81207211227d7faf81ae32484a794e6f19e08b40001c84489f4a216400029094164538210e42244fa51094000008871fe95c538000e42252c0340004c8a39e804e0003986a0480800a2ba04e83027016,
0x760ed9dd8c103a0640a80705608c18a51500041e1bc1778f194485e4562d94829c2242f80001d02a01c3487710a9812c05812a03d118950000740c81500e0ac1183117a0411c01f036a705e80006208c1581d02a01d39aa3,
0x1b80dd2b80f6308888b8574f07a8088a557c32000398734e71cf3a102a16405ba7168eb1ddbb076c2d00000112a0800e81500e3042c8be04297d280f01b80dd2b80f4441982b9ea198294460bf000e61cd39c73ce89d43ac,
0x52a3545f8000142fc4280003a054038690ee215302580b003d2491800600c0000102a0752f86a048e61cd39c73ce852800b196e9c3aaf75fceb0701087609e0553b678ceede08d90000040a81d4be2fc5a095048080038f0,
0x76c3981a097778f09e1bc578cf202636d1ce9cc648df60ca54698c90000542c8cb1121c80c9091f2c194a8d31ce0000a859016074390894c027c428730d4298891521fc2fd39b23004398000150b232c448720323246fb06,
0x23851c9902754e498138000560541182410a2f405a5103a39d27a5e36839c0008502a1280e8c530cae1338fa3a4bc47380003a0640a8070bc8ac5b29053844873000002215cc39a738e79d081902a1c844859196e9dd63b0,
0x738e79d0ba6754eb80e8191cca24088cf78c131e0bbb76abe58a0f01b8c683d11757ce3dbd0681beaa157a9053839c9915c290b6d6687c096394dcaf13a409cc98a12f06091e2a926009c0014704e4c10fa1c43440813800,
0x4a0a00780dc4ae03c85a224f0198258000482140181d032054038c90420ac1183117a02c192515000401380f216a242f22b16ca702291265e09c00001048214018c90420c41582302a2f405a8007e0412884a0d4081cc39a,
0x2a07413a5f10a1cc350191e04446c8b16504107e86c60a38c553220041b0000010960540e8274be0904280304001c2ca501903c06e03716295c07a220cc15d5f1ea14a12c0000102a07413a5f10a0900382b0460c45e80b,
0x480bc2136d4764c239609600000885048e61cd39c73ce840e81902a09d2f84b01632dd3bac760ed83625712eef1e13c578cf20508dc0261d431b05528184138000020552b80f03a97c03a784441985080000212c6580b,
0x1802f4108d90d40540ea5f1b83c12b80f63045d3c01104042e049085d01801b8a53ece61cd39c73ce85e33c2778ed9d83ac74e7dc53280104bfc678fe64a3542501930c9c45b9d859a1b00004b26cdd09c134429050ed84b,
0x73ce85e33c2778ed9d83ac74e7dc53280104bfc508c50d81b000001730e69ce39e7420904280304e2285a0c017a0840a81d4be364782571b803d8c1174f0f19e13bc76cec1d63a749e978da0a10000041388a10a090018b4,
0x59a6e4509366e84e09a18a40e09c000a116e8bd1e0c2142000c11d94262dc0021c43e868810a10000041388a10a090018b41802f4108d90d40540ea5f1b83c12b80f63045d3c01104042e049085d01801b8a53ece61cd39c,
0x9421401827114244600b417a0852f8d91e03701ba5701e25d8c1174f0044678d578c42de1409778421db2e8760294303ac3ec7ddd38a61fca019bb251044486faff4825ecbf04b070e243614715a55c95af13506d0f19d2,
0xea4448b81207c95d82a7d01e3493289407811da934e14612800030078b381e0000021280a81d4be09c780dc4ae994b406c0000040a81d4be09c450c049a3c12ba552d012800001730e69ce39e7420740c81500e0801206a,
0x143185e80311a128039f73d4ae875049418214000011e02286300f63045c2507a10221c1b8dc1800285e8031222340e8070e411d5d049580830088cf1aa42c162b92aa1b00000104e0740c8154be29c2506c4a002c65884,
0x6e3707809111a2281381d00e2043d1f63ee2083f8a35fe9046817b2fc02416121580044678d5572554be0af2b2575c895b53e96c83938268864508000020dc780c61802282502701ec604087a0d82144489f49c1b0000c0,
0x114128038725741b83311742ac604306e0000046000a18c2f4250030e4ae8360371b83c04688a03201c50b1a6300fc6a88658085427410092c0c3f84f3dc034672330dcc91740e97103e037000180028630bd09400c392ba,
0x114234488c6006c443f081606c34ba8030000046000a18c2f40188a09409c0c8071e03701b86c0dc18850aba10ac698c0d510cb010a866006000138a10942043d08510a0006008a11227d270a1000004780c00143185e803,
0x8a07c5b0a72243992496802000013815512a4cbb0a7000254250075747a8360490dc0000089509406403872046ae83604e0921982908c0f40241608310cc60092ce60a03467b221b43e0290004028884306c0000042501d,
0x220c4331814e000138150560c40803e0849f950a700160c9288b614e4487328e2d0040000010941e84082703a0543708913e165301f53e402c890fe49c1205f84800009c0a8070560c45f0bd0160c81aa5150004150a70,
0x3ec1b80707f1b03416a9690dc000018271e03701b8520201205e8b40500b0418861d429c2d37908424d3f2a11ba1680000104e0740a88913e165301f5016449272871622f400052020254250070dcae83b06c1181985a000,
0x120b049ad5718360872c00120000082309400c4a8725741680e8190dc2f80903e63421c4bad56283a06c04c1f00359106e0000042501d00e29d0a84e61ab64ba8be0000041184a006254392ba0b40740c80704c2043d314,
0x1021205eb141b0ae8472d50c41b8000010b400c4a84a03a1c811aba0dc3b18680d0122fc2130a5c027404800002c0d6c89d17e0000081d0b41b87630d19e0341184a006254392ba03201c130810f4c50fb00e11c1fc681f0,
0x3201c130810f4c50f500e11c1243120c5aa0b06c22a1b443801800006024080950941b95d02a17a1b8000010dc1680184a03a0645f01207cc68438975aac50740d80983e006b220dc000008030120402d0950940740c826,
0x760edc78b885962d81c22b0a40000088a1803197f05a00000c2500704c2043d0e308e1482488d1808c8048000020742d06e1d82a18680d0062fc2130a5c0274018000020540e85a0dc3b1868cb0b233c540030120404a84a,
0xa40481f3000160a46589e60a334518a609cdfc3603c12811c0480000200c0485a04612834872574e61cd01900e29d0a84e8200582486617e13c291ee01a3286710160a7d46abc8126289e282910ee75e139f77ae8dd43ac,
0xe29c5fa1501a3286706660a31c6a8621441b800003090168250070a40781106c0a400004803090168080950942f45a0281d429c4f052000024250261c621424048000120080480000040184a03201c390230d2ae80485a
]
private def c0_6 : List Nat := [
0x114234602f70900000080309406403848012078110520240f98000b0528dc1e00900029d0a8520000042909401200c2405a020254250bd3d41d837012600c1465809000004250090061202d0100a42504a8bd3d41d95d019,
0x3201c5f80d19433982afe1aaf2041bc5118f08513bd052e75cfba3750eb1d83b71e2b2c792330183a55886e0000244d9110061280e81500e0984087a08e1204a8103dc7a86b8d311227c2ca605cc02c3381248214800001,
0x46ae83701e10a0481f3000160a51b83c0dc0000180742a18c52085000004118720061482d09501226c8884a08e7b83b1ec2021b80909e6005b0370000020244d8030a41684a82309411c3b1ec09e1fc392ba22209dcc39a,
0xb41b80809501226c8884a3dc188f500d0ec049803051960240000111227c6bb020c4000008030a41683701012a0244d9110940655d1ea0ec2fc068ca19cc157f0c71aa20c3108c144034000010061482d09509406403872,
0x90034080950120758a00e0f409803aba3d412506232148064000010061284084812a0240eb1401c1e8130070e408c23aba092831190a401a0000080309406403852012078110850240f98000b0528dc1e00900000401852,
0x2034048030940740380e024c00058cb130c34260646288c8a8807000034048030940744288b09c3285f80e000004048030940740a80704c2058a04801c25c4a80d020064448590687c8058fe4650400680000200c25081,
0xe00c071a04e280cdc94053404000007006bc50714001c0000380315a55c95a0e01a001f0be2012000033da00e0000180600c0000081503a09c2500301a1684a8070441c434047020ae84489f0b29818100b0b693801800,
0x600403007122228050230e445c1b8dc1e0294300473ee15c5322401e25c4d3e54aa0200a0207b69e1ee81119e35485c097c8420fb0820fe9057333764a46c2e05e2f612c1c389012f801980d020314c0a5e4e26a004800,
0xcda1e32809080900000208c1b8721e0294fb8a608e15c300090d245c6e22201e2184ca571f602012a7616242875a3821013cfb33510446d7304b2f60280000300e45c1b8dc014025022c00ae33c6a84717233004800,
0x14c070673357b01d00885003005023917714054b10c52ee4fcc0b1334009cb69aa3a86d4f214244c9a954afc27a4648e8bc3f80340001d53c2bcacaed04e000c11ba5a00740029e72c2bcc236a0320000380e5c4b507a015,
0xfeb992232366a0480683407896858296170028000af2b2bb41e0000a0060b69aa3a86d4f21425f848d648b824a0a4071a0388818fc919068000b1177302aa4148000d608c3903714a420fb00d04a1fc300825cc178781f7,
0xd208c3911706e370780090140340a0200d82302b8cc08e024000074ec044758da210034000010060241187222e0dc6e0f014a180239f70ae29805014030070282554ec03c4309619c42875a574484201286b124304fb082,
0x38609648b8074080071a0388818fc919014000018c52ee4fcc09f3472464100000d60513682923a2bc071a0388818fc9190380001a8281660f00a8000461c81b8a52107d8239177140541396d36a79014982374b2405000,
0x646cd4d514216e8a00400000200c118370e43c0529f714c11c2b860012328600350640a0059171b8050282554ec03c4b0112143ad2ba24210094358741247d84107f5cc911ec32366a1780900a072054b69aa3a86d4f2142,
0x90630d44ec024000690461c88b8371b83c0048281800200688c028330360470ae02000001006024650c006a0a0058230e445c1b8dc1e0294300473ee15c5300a44403c4b2570100953b0b12143ac841f61041fc0aa44,
0x2242d5181f08a90405800002d2449a786b03042f280470008088004ca9d8850b14fc9384980f000118282654ec938850934fc02c0000300e3701b8720461a40407a102ae82391a0ae020001171b80240400800025df280a,
0x6314c081435050116014000df12f3136181f00a00000200c058ae1225ac50a5549c5a03b8934ae8913f0790ae0e00110a3d4d5c2f23b45c0cc5b29908a4499880f0000040480b01e519be3494ae1dc498892d08882b9ea,
0x1480c8079b53c85b414982374b24078001942901a83216607499b320521f4bc2ed01e0000080722e0240596b01e118a337c69295c08b4c1262244b8cf2162d939280546420198e46a09040f9f6028038081a00f8ae005800,
0x22e025a5a654ec258b40b11d64292bb482101d0358790ee24c448b6542d3c7224403e048f51f73ec15d1209201e039711a03881f0081423547511326a23a7e48ca2816e038000ca1480d4190b303acc83eaed61e48c08000,
0x408b01a42550ae5d8678d50ee24c432e8172420662a801c0000080301045c6e0f006e2943000b1805b00704628cd252b89312ea000103f216d602f2444688ac7080b0000040180706e3c06e00814a1800596c1802901a832,
0x36a640700000201c8b8dc1e002c0706f0d45192b80f2d6b00bb10b5d09c88400b0000040380801c519a48891261dc230730de02c8b8dc57cad90097619815c6d2a821003c0000300201c0580822e3707800d1425ac468ae,
0x2905dcc08c50aa074080143508b09481526652954ad035a040002965026b40a8000d6c4d5216126652954ad035a0500012a354750fc81200001d78ad45c43d00880001e968919885da98ce301000052976ade0fa03c0001f,
0x8a8c3a06b66ee407f01400000c0380b0f424c3b868112aa01b9ea0104303008122e1540723b18232c1983645c2d94729954c4494a86b0f2e400801135078d5c20359a17c080000d64fc628a9020048d41a062604000003,
0x7c0091d8c10668b85b2991c844997968520cc43c81b00000c3000b0d02043d00822e0dc588ce1a85d927077126224f527e070008850100289051d84518232c1b22e66ea8c5b0e10d6a39c81010200004981f0361780728e,
0x49051d85b1820d9172600a21ac1280000200c3386561cd904909a09c890120000e832d2882000000c0d8771262242f1ea4fc0e01f0024828ec228c11960d99ba2e2022d870a8e4662580e0000060602a85049c24c2f27e,
0x1b83c01b8100640d4b601b040944358796dac04848e14e00091d82401c7f4080000061dc498893d40391d80207e9c150a441c806c000010c002c3407a01037078037020a1c0d81c040090128a60627d4080000069393f03e,
0x40fd15a4416c1154e010000519be07808c0a01026003e904228e42307f40f80004807c2c1ee03e000a337c0f01183b8931127a813a41470114012a305000049b7c0b807d51a9c07209c00001006180058681021e804117,
0x4762d86583306ca994ca8e52a1ac3cb9001e044d41e357080d6685f01c0009f8c515203c091a8340c4c078002905dcc081d01e05407800006180058680f40208b8dc1e00dc0804628cdf00f96c4a21643b8933d4a0013839,
0x1c00000a576341e40580000601c6e03722e0200587a1020388d0da0ae5d8862be5d02340400000601c058810f40208b8dc1e00dc34060218040b589111a2b86001f1429383b8930387a95427e50e0e0010ce2ec4280737b,
0x6a5b00d81200000449a7e0380f9438b1214c600880000200c0596812e0382307828c9218c3490ae2b83b8931120a0f516c04ea011a00207e8ad220e1020000390230d211d5d0570165a0070460f0920078000029952a8ae,
0x6e3c06e00814a180078100d0090570c0022938120000020dc780dc0102943000f0201a00902002a0741916c4a21ac3cafa6e0c69828e12d03a13832e07c0900002049c2c42828704a0900e800002298189f502a00008832,
0x408b003302400001c3a07919a07c0000b01c5a0080000060206e0f006e2943000f0201a0120460f051813a511825b00f866490890b400f00000ca337c08c1dc498890507a86016c04ea001c80207e8ad220b61c8a7013800,
0x4b895c588ae0e89d88a26f0700094c0e861ac904900f00001c008031e03700400f048c690bbbe2d0199dc02809cc1467975762b006d0bf2d6e801f3a6644eac7c2ce0100000080e0121bd8c0b115caf81400000601c638d5,
0x4ae1401c1240d6e6550238026e708a05e0b8249e4b9e63ce29e3ba1788e99d53ae768ee9dfabb050508d52283fe608140000c01c8150a515008cfb8a64700f0581825da6885a9ac33c691aca3125e0a0000010100384c968,
0x738248023c9134e79503c7742451d338a754f11d73b4774efd5d829068064a11aa3a88800c800032da8c10190002e8c2113068000a21ac0a80a4000010e40a8528a80467dc5300f1c07d83f8d80c00204c88612c5a12e298,
0x1e3601a0281c0180150a50e408c0c9f61041fd73019000004488ae4b80dc002b30f22ec1a0000640d54c0280000043902a14a2a0119f714c03c701f60fe36030008050955468b113a1401c1244702ec2f05c0d6e658f013,
0x52000008080745192e0b106e2bca482e6b298ca294f23c670b29e950864c170000100e8a3037160cc8969b046a0f0000016f897c1d0000021805400801e360140190680e02b27e4b224c0c800530a344c8340000201b8a8,
0x7920d84d0402280601c1244b8f1c239f63eeb184e8820fe28c533c45dec05223bf12c3c95dae066a0a4a11aa3a88800c0000020201d14606e9705889d14c1fd9a8290780b96f36a2744d05d1ff6b244ce4188344474179f1,
0x500d00c0564b2a443d80f00001c008080745181b86b0e83b026b0d1240101b2b94b83c44ea985deb8079029000004038030461c80403a732e71cf3a174cea9d73b47745180c8370f21ac078d81883800989c06883c49004,
0x38db93011203a0000180101e1e81306808e180540810100643b893112070f527e550a1c1c0022285d885014476304658366f6c345b0e854c0500001503a064000471960800d818000004018080745183581905203c6c013,
0x4c940a00000603c3d0260d011c300a81020200a0d803a249be0360862683a06b05c24c9427e4760080a0000020557d36e6029f87f0e1004c941700000211d8a08e0d625c0ea871625d9272790ee2245b2a603a00000847,
0x4edf0100154a2c51300c10665b1d2897754db9d711276a549dd8fe05c9cd3cbc178c050000df1c2a55830d505c0000080f0f4098340470c02a0408080280c81a8c02d80600d8154a21ac3cb145f4c044909a1c2db9380fe
]
private def c0_7 : List Nat := [
0x7824419b371ba911319d438c128af92f17456d1fa475e83bc20000080d28e418a33cbd82500047cbf09b045000620ce1a25ea100000af2465252983c0000056931113a0bc0000101e2043d0260102a03006808e05035146,
0x1325c84e8402ba4b4ac84548c3b81e15b3900bc0003c67c5109c2f42c60f00000700603c130810f408c391f602811c2491a41e5440406b6f83616aab31041fc79b0611c0e449b252480bc1a8420aa5c84e8405c63b0fb899,
0x800000180711224c3b8810f40988d0495507a88a02b1b4070bb2870780000180702803c4087a04c0203902308e7d8248820fe83c8d08e0d65446c37c5aa490198395663cd832e31263b192b373ee3752202f06a1082a891,
0x5c0544baaf25722482500000201c1781401e2043d02601024c4483c1b007476040008c516aae31e6074000010809f9508dd4e0234573110800000180708a9f81603e0801540217203a1240e8001460acfb8450000e0162d2,
0x963600e8510800118a2d509a1ac198391d81654004503a0000081401e2041300814c0c40a9f21d842426843134c6c2880000201d8a2e35aa3cc2680000601c8d04909c4302504b00001c25091008ad97197509400003aef,
0xac074000011500a85280f0101c81186908eae80581013425c47b140280000400f1020500e86f08c1a8a320c6f81382504d1b003c0001401e2043d0260100bc258d803a0c81a8a45a40740000100e020078260f42040a02f,
0x14a03c0401403a1a00901105e055270d84fc2c42803807ca1c12b2e0ce5a1b931a086044000011500500e8680c00a85280f0100c81a8c02d8060092510d61e58d04c134c50090000220641780001e020058102d0361a9034,
0x23405000007006044078080740a43a0790160416e1681b0105469240240000080f010294150a80c0044230780d4519be03a0d011c138204a2dc9868c10665b03f04e6283b44b952634db86a8fe4f20b8088000021805402a,
0x17ead86302a00001c0181d02203c0f8d805285c0b04908e07c00007022021598435aa0a40001403011c0f80000e044078080ec07dbe2e32ea2fc2101d03a00000ae06142740e80000601c0b0db40831c0c00000601c36849,
0x22e11c420880ae300b60454ecd899e9760bce0c0780001003c1d01228c0200000300e0440780803a07c0a0d805285d67016092490862d25961080780000e07c0e81101e0200a01821812c3f02a2eab71718430280000880f,
0x2028d0060e965e0100000801e0e81b8740f20381826f0760e00101a0500d14c084008fb4020000060200080f0741d01b8230e411c440453ee038530994b82c53b1144de0e0010341a2e003083661a0380000100602039044,
0x28248cc41905da71407a7a4d6648ea9c76200100011617403c001de394c98070003624f16f2d73c80240000100602034823008358048840640d46016c4ec940589760e81ac3ca5c6541108426f1d64284d8531fa7b02787f,
0x1820402e88461a44407000002021283000f20240000800200c348230081bc398460f01a8a303a4a01108b8c11965b13c1761aaca0840aa00442c712570ae14c7e9ec64413c3f9011222b919a4a44a0b45000901c2c91f2fc,
0x2d042d9703802228c1eb943f624c8c00f66e28008004000040ce9b1278ad0080000202c91f150274e116b9e0246af529134020000043851044548c23366e13c0880034a7795e3263046f59001000000c040010120d8b60cb,
0x2010080092d8210658751280f802a7d60a0c069047024000008081c038c1d06b026be41b010000020008690460102d00918232c1996c06c0383787308c1e0351460c6bf81d0571621980f3283dc9e06ab051fa18405970,
0x72824c2f00f2308b99b8a00280100001433a6c49e2b40280000a0b247c5409d3845ae78091abd4a44d00a00034a779931bd20cc800a000002020020100120d8b60331962100903a61a1ac693141bc23c6184706004800008,
0x1c210190351805b1a5a764a02c435b485f224c5b108532a0c6e80b000020008030461a4020100b4024608cb0665b01b0120de1cc230780d451831afe07415c5886603c7b9940de528355828fd0165a085b2e0220e05183d,
0x20058100125b1a70a31080f802a7d02e0380000800202c3c06a28cdf01d3494a024c608332d8d303a8b64f0a70bb0dd1c8ca141b8521002c000030100040700b22e4501d0374de1d0010d10c8c359209201600000808,
0x100103407104411d3f09302a9385605046e024000040120100000800202c0805a0123041996c01c1183c06a28cbf81d3491621d449b281bcd405b05c4e68ac010090000200080b0200241b16c196210070630ea1918680e,
0x402b19200e000004040041021a03882208e1d0358795f23040580e004c90560190ee0715600f0000040427e126bed271091621412087001c000040041021203407104411c5182b13e2ac060458001dc4831b4cc5a005800,
0x8a02c560c77bac91ef0cb01c000020680e2088238110409440c8c1158c90090000100103407104411c3b81c55804400008008204240220e20384f8450162b06383f648c88ba80e0000103407104411c0727e18e0fc49815,
0x9c0386a03e00aca005896022e093f2fb040065b20d314c0c600266120038000030100101107101e27c2280b1580fc6880f00000c040040d01c411047012044010191a22b00780000c01c020220e203dbe3db01c0080909f,
0x12000008080081a03882208e0458102049cd882d8b10a00d98738222a19412812000018038010100103407104411c719171021200703206a5b17c88e0d6df1edbdd7bc02db101b01e00004001008204240680e20882380f,
0x1620d9940132a20380000f0125b00600900002000b000180300000700cf7863879086f75ed80c0000200080f0081a03882208e0245182b13e0315d0776e00143c8435fc9812c0500b05a124809000020078120ea1981f009,
0x121a03882208e28c1589f016ae83c8430ee9618a097016000008080120103407104411c0711401e081273621621401b28761adc83384e678038000040d01c43b893112aa007800002020020810d01c41104701c04527362,
0xd01c4110475ee8c85884e65045c8a31461a03c4b8204b028c05800002020020090160306596c06cc343f04e62818c4b9511a80158d328200024000010100103407104411c40848016038190352d8d880d80b00000402081,
0x6f832c0206309cc343aafe1621a03882208e09dc2b824c046007000002020049460081a03882208e2040596c5f21644b80e1460ad2c0210ee02c00001010024020680e2088238276c4038000080020104080928cdf035046,
0x15c45c8a2010749bc32074004ae5c00c100c000020060080000080800e018388220d011c0487828cdf1ed80b018304658332d8f743184e60a3541fbdf7c6f900500e1460ac4fa580421dc0300000202004878016030b6146,
0x1960d986af209c544b92f70a000800001010be54006b0140000080800e0100824d1080184e85015c45c49a01074d8832074182ae403000006004040260f4204238496c65457ba320a00240000100e0100401049a2104e850,
0x801c0824d108274280ae22e8041d0640e8ae57189200c00000807008020030810121200124e6c42c44e83650e029793720d625c89258004000020e322eaf80500000800c03808002018048811260f13f0e30580f80100a,
0x20200380428c1a8378100749408b82418232c19ac01725d9741081fa5c003000008004040021460ac4f80604c1e8408091561200590c3d42413309912cbdd778b10140080000300202024b632a2bdd1905001600000808,
0x404007008008b60c01942900825056c1ad7c9081ec3f44010301a02400007008004040020de1cc2306a28cdf0030260f4204048480168317b84e162ad8050135c62384b8f301c28d34a904b02d80100004e08007000,
0xe020060660ea85c0280d0000181b006000018b600c0000181980b0000186580a000018608090000080600600000803002000204030060000180480600000404007008008b60c01480d57c88e2a2bbc71917014b00bb002,
0xa1040280000e02c0200a0120043f04c5723546f2c60020000400c002040a8af76502c4008000060100380a00400507aea09c355828100000300408401a0380780000402c018070080280303a5c61e42080e00001001003,
0xe0102080200002004861010000050020120105f8090000280400c00418c0400000c0340300000a5180280000a1e00500000a1cc048000020380300000203c02800002034028010000080580300e0100500601802045ae3,
0x10043540080001001405806002a500080001200805803
]
private def chunks_0 : List Nat := List.flatten [c0_0, c0_1, c0_2, c0_3, c0_4, c0_5, c0_6, c0_7]

private def c1_0 : List Nat := [
0x20c431000010c030000020b42d000010b02c000020a429000010a0280000209425000010902400002084210000108020000020741d000010701c0000206419000010601800002054150000105014,
0x619c6700005198660000418c630000318862000031384e0000412c4b000031284a000041104400002104410000110040000020f43d000010f03c000020e439000010e038000020d435000010d034,
0x624491000042388e000032348d000042288a00003224890000421886000032148500004208820000320481000041f87e000041ec7b000031e87a000041dc77000061b86e000061ac6b000051a86a,
0x8f700400004023d8f6000062f8be000052f4bd000062e8ba000052e4b9000062d8b6000052d4b5000062c8b2000052c4b1000062b8ae000052b4ad0000628ca300006280a00000625c970000525896,
0x4b1deb4aeab6018000140648005000050191f43c00014064790c000050191d42c00014064710a000050190f0100000c0443003000030110b40c0000c04428fa00005019033dc0000c043e80200001,
0x169b29fc00218827d1fd5445d9f400a1a8ca2e872b67c0012012a824800047e7f480009f27d0527b47c0012aee12800adabaafec3b22cdb52d3b3c6bb26b7b16bcb051e002eebbd1d002b8ae421ad51c,
0xa19730785d6a46bae1d46b09b0ad8f4f80f1e56062450a18002b68c656b5006b8002275945bad400128b502cab3ca0c9a0d0a3000128b502c250f5989099e2acf23420ca18000d030304c36de8200057,
0xbf17f1b06f821e8016fd000b52b4282dcaf72efc000b52b42802ca12909272dd11b0b7045a9bb8002d4ad0a1cc52448b50002b4340c028520a6331e1ae4002c8821fa0382074ae000128ad8fe820d00b,
0xc0c001298a61136c0800129124090e613010000bbfc63020ad0c01128db266a0331b000017f6a4a3bfc0012afd2d43402cbb2fe1082c5d04973bf80002c1512eeebf4682617fbf400056ee12cb50a00b,
0x8ff0729db86b8c43c2668f40012aff18c085f3008a8250841531b066c8bdc18008ff0529cdd90f070004a5f0346223d20ccc31a0890c7e29e86c1800669943ab050003c2f5946c8c6c10007e5ff54c5f,
0x80144d9e61495553c754d80018820781e53d0757d5e60006a18820021368fdfc7c1e637136001124090e61e3f00024080144e8ff4da1f5590e4d800712652adc40004abfc0818d7c8f4342b7008ab06,
0x588ad710001286a09014022ff02c290c4352b8b68159d39c1128cbe65d8b040eb5b19113cdf73a23215369023e29c806e9c4311360004a092051086a18936962561c8d385a1e334f40dd464d80018824,
0x5f5a72970c000b62b8350a5f1739eb3330b000b62b8292dc982bdcec28002387b348d57c7090021e5ec4bc2000128402361bc1c009b26630b06000a7200a270a58001a365cae8fc006619e2ae3e0016c,
0xcde5c3800128bd0f0240480bc3b0f5f5a169cabc38000c42909c237830f0003c090120a40b06c3b5b5a101c2708d58c3800048b60a40bc370c1c06d1a5ecc30002d8ae0a4b02e09973f0d0004a2f424,
0x2f100f0120c429c4426059df55c3a01d6cc4800128bd0f024699a05f0aac44000f0240882a0b9a0c40002f4240480bc2b0f698681b30bc3c0012b0a0901202ca42ed7cc2c68c3c000d4310a70e0dc2b,
0x1e4615f58966cc4c50002f7132c4ae0a714220507494c1e80757b14000b60d4310a40b795f27f8d003a29c50002d8350a40b1f490231f27f8d338c0e8a713000120d4310a40bc430bc48cf0d9e4c4800,
0xc3cbdc4d430f0122d8350c42902d4237ce5c2c9ac5315c59e57c9fe3400e98e012af140004a2c4242b8292205053007bbd49bc3160004a1002404879185836240f140f4c23150004a2f4b11002402f14,
0x63b156500f2a95f6204fc5000669b230715002f0bc6f10030ec3f0cc4b134f0bd048350a40b1f08f22f0b7f4d23880e8a314000bd2c43c090120c713c50841959b63d9503cf237a2fc4c0012b0cc3b12,
0xc3f12c4d3cbc51d01f1420c7f21e1562060038455470c00024100b102ef4bcef147407c3b0fc3312c4d3c2b829c50601154bc500012824100b102ef4bcef14740706314c3b0fc3312c4d3c2f43c2bb11,
0x128622257c6089ac4c00128831fc87c38601f30f1888960b0f0004a20c7f21f0e1f0600d43102e158008d305826e4f7c3c00128b60d4310a40b7c5fd7900e33e00c38001282902c24100b1bd30cbcf0e,
0x3dca6791b925008c4db73dc00129b707085bcaefbc5b70004a06038bbdbcbc485bcb130004ac30350c42902cf7324c6815e46e49a0221a6208d3dc00128350c40bc3b13856002349a305826e4f73dc00,
0x2da0698ea2e411042f22d829c62712a4e8845f8220901858fc6000340db6b1f818718000b60d4f43ca338ec5bc5c00c30319ca6e8f058c5800c30318ba2c40f140004a07085bcaefbc6f2000350c429,
0x2d8ae0c7179b276328db3a227c5800128f730c0bc30cc81494680ef698ea2e4110b01029b0f2d8ae0c42937f16c5e6cc61c5340c273c9b63f19435114097e714002b8350a70348dcd7554d173190004a,
0xc5c00c68d0c68001c0271d542c6c002d8ae0cf0d3094289ce8c6800c30b62b83102e679b833c34d03094289cdec5c00128f730c0b3bda62e411c30cc8149468010298317171699e6e8f0d014a0c71400,
0x30c0bc30cc81494680a6097143bda63a8b9044630542c040a1c3c317141ec5cdfc650d449848731899e6e9c8d07140002da0698ea040b64264390433c34d03093c9c58fc60edc600002f17c6e439071a,
0x9ba3c340528305c0004ac500bc3205251a0042f22d8350a4dfc6319c0e1744a1c4253b90e41624d02a67144800129311da1cc64002d8ae0a516435d07554d1705c0030c0c40b99e6e9c8d0c6000128f7,
0x12b0c3dccc02cc3814a60c42944825171df17000c3031448ef8b1af03d120003102da66d50f44800128f730c0bc30cc8149468010bc8a6284310542518f143bda6044b93a9c52045cc0912c5c1ec5a67,
0x34dc36c06179a3c000f20fce88a5f54f87926c61619c50030cacaafaae7ca4697a780ba9aa4a82a9a66ada4eb0a36b3a1c854480012b0c3dccc02cc3814a60c429170180e17168054251a67610f17000,
0x9ae297d53e03c8a308a926ea6866aa142ad57ab0216b3170009c6471c072121c353c61c580047c4ac300b814310a40805171151b52f9df250620462828c20a02831a8354480f6bcdfc61c598e70c34d0,
0x3851200187635374dc001a82040508411ea3dc0047c4ac3f0c2d8350c42902cf7330c3814a12985c02014080621a971a001e152836d67c044a32fa2877c948f0100e292c529937ea0c63163c83f3a1c5,
0x449120004ac300b5ca061498d00014c300b448f4179724480047c4a1730f08280a0c6a188140230c2d8ae0d42902e2936cc789c104496d2345206c50856064f53ec6d92678a33dd3746d16435f674193,
0x80475020ae3a0c76606a04058890858c4f4678eb28d860441b0830c0d43144946901443ccf78553746d0d7d9324b1b144800128ae0518d1880b14a011d4e8020c76606a04058890858c4f4678eb044cc,
0x3a06a2b8750219804058890858c4f41426b678eb0443d4b3162fd12448001286a0530c8f20b4f478c58004f946c3e6b0030c0c40b168e25c62e33e3c000620801453b0b7d05a4b000128520518d1880b,
0x14b0c02f17819125f4701d71b4f2011d0c922c812258ec600006c582d8ae0a70d3093c73f0f26d44514e2c5c001285814b0c1aa0c188082b80b8051231c751d0c9901120004a06c6202c52804c70518d,
0xc30b62b8081a912830c2c666b3d0f28462721410891120004ac320c2d8ae0d45011a14844a32159e3ca2789001c64001281b160522d8350a40b2fcf3c605011a757c8e21f543c357d44b180004a2fc1b,
0x12852c7ef206c58c300bc631e30a065f71c3371d844b9c600012af2140466271f0004abc8b62b8350a66b17a14844a32e71d50d3c1f30f74f1e0000bc286f69b1d001434f31b22f1c0004ac601b16052,
0x14b1f06f0c02f1e17a6b308cd81b1e0004ac6052c7ef206c582d8ae0d42985211624a32e71e30b2050d3c1f30f74f1e0004ac300bc2a05698a11b144c800012b0c2b82902e06c730a958a1249d3c7800,
0xa5cf27a27042242e71dc7400c831dc74004f142c3c6422d8ec88001280bc28a495b21000b62b8293089b73f1e0004a14b1f06f0c02f18c7b21c5f0a29205c600012b0c02e065f71cc28a495b210004a,
0x3a0c71d627c64100f6242161117a6b678ebc5a3c7a3160004a14b0c02f18c36065f470c600012852c7c1b1630c2d8ae0d42902f18c7a065f4758048122722c2b2195b1d28492335d3850a3c60002d8ae,
0xc58001281b16052c30b62b80bc60081886a83316804c2c65129ac5e3ca1189c85042244480012852163180206a1880bc5a0130b1944b0cc5f0a29205448001285814b0cc606a83112080140201b2d8ae,
0xa9aa2226a1001a35b844c8400c78108fd6e11320001a0650adc780002caec305c5c5a001c105931d0004abc9886f318040a68fc155916e2bb19001b7c4f180030c02d715502ac5c00080140982205954,
0x611dc4400bc8280c1d6785ad3bf22003122c412bc9bc6504230d73c841912c2d77e0829ab10004ac48b1048220a82ec4194c64280c0cca5173a3807a267ba127ea06ae002b1abaafac0bda9c00a86a7
]
private def c1_1 : List Nat := [
0xc281a5284a3a89c940012b122f4b104af20eb230d97301c4bbbe08bc2f12aaf375af40c3240004a2c412bcb22bbef0bc5e1bcc30bd323000070615778404c88002f4b1bcab10eb22c46f40daf36def1,
0x60c0012982608001297e5f8001297d5f4001297c5f000c48b104af2acea7aaea1c9a9b2d710bd311bcc26bc51d01d730c836c8f11003122c412abb1109b24c94320db23c98001297301e7bbbd6c9faf0,
0x8480012a118440012a108400012a0d8340012a0c8300012a0b82c0012a0781c0012a068180012a058140012a028080012a018040012a00800001298a6280012989624001298862000129846100012983,
0x47000482854800012a84a0c0012a83a000047e8047c0012a5d9740012a5b96c0012a5a9680012a599640012a569580012a1c8700012a1b86c0012a1a8680012a1785c0012a168580012a158540012a12,
0xa9eaba84122c4bdc4b11226fba10302d69bbeaaebe2f5bcef147407a16b1099730c836c8e840003ec928500310a10260fab1a1000bc8b1bd2f3bc51d01f10c48125cc320db23a100012aef12800472bd,
0x772b110409349f18c10cbbc0012954bc2bd001dc8b07aac4008157101c18abaae002ae5cd5725eae0003d104b22f96e590290c4a6791dc7607a3be2cab80002c280c154770070c9735b83da1400bcab3,
0xc44002649b709ae11b10002348d89926dc26b861c080052efb8d2363089b582fb001f114858832119385e3359e3e50253527459f385c73bec00bcb0245919666fa00036349f1bd40006285ab8320db22,
0x2f9d836431038411ea6dc0b11c41db1785b7c9db002bd062b13b1dc0a0e5024075440e8a0b955cb252e052847f2f9d836431228410f4251eaf27c6fabee6dc0b11c424e76c5bbe800bca669885e1d5b8,
0x52dd80c4d9bd6058a0b9be9dbbee52465845f8d76291900116465994640041252948008d23626cc2582fb000521620c8445e3359e949093e5028354d45a52002bd061dc0240755cb252c28814a11fd51,
0xaf407062ef0e9b7772b13bc096c90f0d9db46400bc83e109bc9480046684bcabd55c18bbc252c83a52db7ac45c3bda976c00a12f209abd01c18bbc3a772b1024281e8e53b157544250f4412c8be0388a,
0xbc9190b038088260c83678422000224643c0e02c0e8260f842c6426001dc0ea85ab83a00119040220a82ec672110b1d08800bcab3a9eaba85190882a0ba526831d2b4b5c869b0f72546400a12f246652,
0x21547a01e0c9b904c8e7ea2e37c22002f20881e0581a623186dcaa0f82e030180c04abc2f10c9df085b50d811099a6058002c6f4bcc3600025105b90c800031df0847b6d62e044e5349f47a0d809800,
0x88220002605824c5820021dc0f842784136e5bf0e432000161a862090200501a5514e108c9369487b885098000e00c05824c586a18820020220f8426e413239fa8c1af37c2200016093161a86208014,
0x16092b3ac0621a82047e809f026a4a99a82a50882e0ab16021b90d48e68daf042a98c2ad388116d432000220b82a05824c586a188140200c0c0385b01e6e41323a306bc5a37db58a10f0980009832,
0x931605008098130d1b91081e5c41e000161886a0811fa027c09a92a66a0a943a0882e0a824c5814022b30caa7ac04207b17c8410aa6abab6a60440f6d5af3bc26000220b82a05824c58080c43968c3a,
0x68c100f5c45cca612e08058000882e0a8160931602026041a36fc35098000981e068220b82a0586a188148c1c4368a6854260001e068220b82a05824c5814020130d1715b042041bf098000e8220a816,
0x3d0401a01c145cf1e3301a00010a9eaba843d0e5c45b0cc0a0302b4b55cd1fa6c4ba03258227c0906229a92ac299a82a5a9aa903ead6bc113bdb5068000580805020093160882a0b81e0682610b17,
0x1441128cba3adaf08820090621a91fac280ab67caa6a5a8299a4e920c228a34dfa1c0a0aa44798611a5c2284927382e000160f410098a971609830d00a80098e7034026001a06c83008800050186c81e,
0x37d36c2c5124832448262a4de7154fc209e098000f4390b644798611a5c20c8000402eacc1c0d0402148dbc96cac8201886a1751f6a68004687abe8daae93a9a99a802e0003d0e42d0401a13c5dbfda9,
0x1886a47eb0a02ad9f2a9a96a0a66920c22837c2a910320b8a1249ce068000583d0e42d041e0714759c14f7d45b0c800184697082e000160f4100b80b2b85c68014080621a96c13c5d6741128ceb8a191,
0x2729a0d00e8000587009c754f1527f8500c8000e42d9b6439b0753d02e7f82e0003d0e5ad8b9030a80002c5131b008a826000390b410098130d48623ab30684f176ff6a451044a32e9af0782208024,
0xb0eeab22e5b3ae2b56deb683e0001608c611a53c0c80005810c79a02d40b0f573098222f4118a8300a8df82ca103c8e0b83a0c83e1c0271853c0b800918a9279830f800041a00f42d0ca46a30de7e032,
0x9822044bd8a82a37e0b2842e10a6e0e81a000160c87009c754f152118420001a18c6b040086800b0b415ad2b6ae83dc78cc5cc5d09822044870b83e2f4300e64391a86a33060b8000f4391f886afeed,
0x1c0271d53c1194c29cc233601858340b8000f4390b5df7ac510360b098005cc470880d82c3a1444277c68088005cc477ac680c8427b268340220003d0e42d0401a0201518da0c780b0c0b5330875cc5d,
0xcc464f4330003d0e42d041df7ac51034ba88cc68a80e801f4259190003d0b4b60e8681b1eb0e800059122b83d0b432560420b8fa0e8000f4390b57311c2203882098680ba680e8d0036730880005832,
0xb86cc2c220001a0f57317447098b12f5190b8000583d0e42d0c9e01c0271d4424f00e2084653080335e58580300c000683d0b43a5cc22174472c4bd464680c8331080e2082e088000583d0b668560d0,
0x7140073c0d2e9ef750f446400082f00e80012862206f052433000390b43d7804a0346a7b2f0161550b8000581a0f42d088f31d06fc6c3200d581485806c467b13e0345e83211100220001a0f42200c68,
0x2c67ebc6b3a0436a9e830c0b5aae89a868ea6e940d8007144a0e949028852b4b1554e876c100b4395b54c464d30541d649ba3acf4765c5001985944476c001283a36cde31d49028852c555464210b598,
0x218ae031aa78a942e0431428d53dc57f98b8606490c000d84a0e84c1e2b9551fe001ee8c210251e60001621c8f515c5000164f13ebb8bf2ee0b53c000d84a0e94f55475329c5100001283a9ec240f040,
0xa1cca3a0750d9cc36c5b381e274843140113aaa863ea20229b662941f882218aea35aa2e14f715fe62e1819243002b3a9c4a0e91fa0287328e81d436656ab0206aa85cca6cdb16ce074811679b61f882,
0x16ce074811679b61f8822b8396a9c02e043142464f13e2fca42ee0b90c001283a716441307f1e1489180062e1819244000ca1d4401283a90c6a2e5d23d055626430004090c38042b3a9eac1283a47e80,
0x381d4044a369db32e0386f44314272716841307f1e14b464006221519284000164f13e2fca42ee0e9c800328e81d5980b439464db16ce0765923ae5200016328e81d4400d84a0ea4304ef20206a730db,
0x8aeb9000165194720eae000164f93ca1a8c00070679aa028b8730b8000bf290bb82e86001f875082a14000202118ef27ecf47d5f843e43000401283a1d4e832a43028852b65202015084251ad1936c5b,
0x2e6b97ec8d2143404c36bbe4f180781f21a802f026248c6eef00016a1b1b928f3bc00020c6422d5d13c4c62c771f9f86448abbc00058361283a10ccd142850a47b2e28caba86508831908b5159135882,
0x1d20b7a2f41509a5c6f500016c6cb40fd479dcb4002773be770003f06dc06d8390fc00bd0f39dc0005b1b886772d082678b4000365de1a152f4000369224abc05d3bd77bc000059191283a102437d411,
0x3ed4ac08004e526666fb0020d81d29bd400058401283a466437d4112e6b97ec130daefbe83f23434928711d2f582de84f89413601630771f9f8750c26d83936632928001c02711a8cbe8000d84a0e871,
0xbc24f2d0680fc00058401283a466437d4112e6b97ec130daefbe83f234850d24a9de484f8711d04d82de88058c2504b1dc7e7e1d4309b60e4d9702267c8c35c702bd53949afb598f80fc001283a4590d,
0x9364f36871931e7032776d43f000160da48929424f08322c785761a13ce788a2200286261a992800058601a13c920000b43979539001c06e8392d0001283a46643100367d4112e6b97ec13236efbe83f,
0x781190003f100361283a119f5044b97a458121dd3d9d96d867118000fc400d84a0e85e16dfb7a6f21a846000401283a466430fcc03c8f416c557ec130d085236f28046a730c22d027119398ccb62ea22,
0x1a8b90baf2944f13cdfac6313369dd9c4de79c000fc361283a94c401785b7a40d1a8b90baf2954f3331f4668e702997084257b1e7000460fc400d84a0e8db120e07740c465b66c0be1ede04e40008425,
0x118f3332517740c0e119aa6a403d3e07c176f5b039af00031f136ef0001631c1b51a510003f0d84a0e9397a65379e221d1e70004016d394e4001a8b9bc9f47e8f3888000fc361283a94c4679d397a40d,
0xa629e2e6f2aceb0ab42e034467740c0e2a9a96a4a800fa6a95a3e8902af533ca689af50026a708e69e627358a281af5000161003f0d84a0e9397a46abbcb59ee7ea0683a228da4e98a78b9bcab3ac2ad
]
private def c1_2 : List Nat := [
0x59e2880054bd40079c601283a119390fc367a40d2e42e428401aaefbcb021d2f0856f5bc000721ca33f02000de31dd289d0a4280079c9a25068180400fc361283a4e5e91aaef2d67b9fa81a0e88a3693,
0x9fa81a0e88a3693a629e2e6f2aceb0ab42e03446429dd03038466a9a96a4a800fa6a95a3e8902af0c189a6bd913050a0017c68094c18001003f0d84a0e9397a46abbde72e4b5182f0bd4711d1cabc000,
0x89ef5378e6268cf7766a3d82e00016c4d7c1e0942493c68f0dc340026b11c4c001f8b283f12001196440c30cc16df110007b239f2c4000084257b2f0001af644c14640079c3f0d84a0e9397a4b59ec6a,
0xb83618af2aceb02044a0ea7b9fa81a0e890fde9731ef33440000b52e4d8a3eada5aaaa72a10fc00058361283a1003f119397a40d1a8b52e42ebc9e7bbd0a178556260605ef0c4312c34609213d2c071,
0xa7539a5a8f02c4003846329e2160d029e045a84b118000c038a3eaba56a1a6d39000400b8811283a5245b121d26790f428000b83618af2aceb02044a0ea7b9fa81a0e890fccd3d14974a52ae50f11800,
0xa3c0b1000e1181508549788cd3d1d41180036c583416a524000b862bcab3a9c811283a9ee7ea0683a2436ac03f4e440555dd1610a0010a0b8811283a9ec629fa81a0e89226f2acea7ab2a8a8c36ac03f,
0x9fa81a0e890fe8ea9d39a529ba86aaab411226acaa2a3a7696a3c0b1000e334f4b518f380d38ad0a0010a0d82e18af2aceb02044a0ea7b9fa81a0e890fe8ea9d39a529ba86aaab411226acaa2a3a7696,
0xea7b85862204899faa8a06a3a0e890fe9da5a8f02d498104b0cc000d84a0ea7b0b80e18881bca7eace81a9eb0a0e890fc404e4461f886429e236c588643329c2e0010a0d82e18af2aceb02044a0ea7b,
0xa067e020625a00b525a40744bbf4230c9427f8831918b8d44f11800a3a94101682d69ba86a2aaaa8ab4ea10000a3a942243faa15ea6ea338ea1a76aaa5aada3c1102e2b10000acea7ab036ac0d036c4a,
0x3410a0b8361283a9ec465a062226f29f95eace8127aa7ac28358eaca24401000036c583410a0b83602c34526b312ea7ac204ab0932544611800204ad5a10a000163405836c2e1283a9ed6304040a2683,
0x929a9bf18d000167fa595048b55400ab2a1a8aaaaaea8ab4ea118004284a0ea7b0c168188d8bca7eace81a9e834e689100003405836c4029c4602d8d5a0cd18833bc833000d036d498104b1180036c58,
0xd00b228630b83629e1633488555808246d08cbe79d3c509fe1908b615550001636c58340400cc0e5a03429e16220cd02c630b83612ca35bc3b2795579d3c0c8bc6a955002ee6346f96de7000b5a180b,
0xcc002d6ee6346c1be0b6340036c58340400cc0e5a2372288218c2e5564a2799258032bf5550000b6916f0cafd928000d00e7f9e78de1513e370008a2086320c6422d9179c00058db160d01003303968,
0x554a36aa4a000b52b40b254a7891a40064a000b50d20c844f4554000b8361283a47e809f0db160d0102920cc0e18c822296802c342d6b3a66b0a82a58dd550403daa6ad0458d0c9aa38d9229e16c20cd,
0x1b2ff8d400928ad0d00b0b84a0e8327fab931cde58c105bc1d12e3562e4418064039fa8d40021c4f8d635000160ba4a0c9fe1a4232b40b50a3720c645a81d12d8b8104f29e35ae40002c330b83692980,
0x7353241190944009460a8361c3520a001084ed8a944000581b9453e30c7f20e188dc002b40b8d415094635d16a3a0ca5bd6300635000162d40b0cc2e0da4a08c618d686bf6ee634be5d0755aa374f4b7,
0xa3a94a6c46224520ce0c1d583844503355506e379465f168d257637000160d834aceb0a9cb50c0ad1283a9ee7ea0683a268ea529b118899dea1aaaad0440b30682784602693dbd0718620a46d16435f9,
0x2d4360ce3514a0c0d21133555aceb0a9cad0c00b1283a9ec080842518c6b9fa81a0e89a3a94a6ea1aaaabab4100462b3a2271f8868de66992572aa37000360d2b3ac2a72d4302b44a0ea7b9fa81a0e89,
0x1400cc4b28e358dd6a5a0fa8d4001d4e85b5a400637000528d4753a0ca6a9a417810846242163500201038628aef217a118d400058330d80b2d6351481b831558de4abe8757f94079e048aca350000,
0x1d4e8329985b401100000d84a0e91fa010a10168a1c62a36f2bc694acef3a6eb0bdaa1bdeaaab440001408d64a149801d601810fa8d4000b83612a37428405a00e18a04bcaf1256f35b6f6be6f7be24a,
0x5c968040755bddb2ba35001400b8361283a9ec401aaf29fab3a06b0a0c3f42895148a75b5725a0101d63776cae100008197d80475428002043fa243f001400cc361020c5c85210000059408d4ae44840,
0x3082e0ac9926c330d86220489bc95e63c52bbe0c8471c1d45ea1a8cab940000361283a9ed4010008bca7eace81a9eb0a0eac8d4812243fa26a8a3d39a8e96a744000040054085002e0d90a2545229d6d,
0x9eef29fab3a06a7ac28311a88a6e8da5694a4e8f03038a6689aaea002aa5a9aa903ead04444681c5a10781fdfa5148b680000593c4f6862dc6c6817cc18a86d5d819da000061bbd92580441100005840,
0x16800d24f53f1e53f00016100c20b82b26c33716358de00854852355e1493f504d28d4000588322d458dc00058403082e0ac9b1283a1e07f131455388b8d40005940100c20b82b2649b0cc361283a,
0x3082e0ac990cc364f5441e4612860c508e895c100b4399c1d8251d80001630998c68828aa5700016500403082e0ac9926c330d84a0e89a354d27e93d510132148d1e4612bd5e83142140e8702240064a,
0x100c226c0a1f8865798c1425f0002e18479100c226cde3c99e0287e20886865861400f57a570001650d452ccaf286059280050235680080b8400ac334fe4abd56704454145d811da96d4317600005840,
0x97d922380f0d8331e60c5004a0e91fa027c04038a4a99a819895ea628eaa632ad142b057ab3216880002e184791009b1fa5f6190397c000d8330b87983061100c2046579c0ea97c10662820002e18479,
0xb89b1e46197d831110376000058360b84026c990acc2928331283a47e809f291a5d40a79a002235760df3953d1e4618328297d9203c8ea22a49c2a995ead28eb0632b314085579a0000403082e1849b,
0x6485003d5e76000100c20b89b6806a2e6f28d479186ef76183624150940f5ec443d00a66da000016680361aaf2aceb01283a9ee7ea06830fe352e42e1009b2642b30a4a0cd3c4f4b737ef58d400100c2,
0xacd40a9eb011a9ba528ea2683a067e021d88d5fe7163785433000162d40b4f13da1aee2dc6cbfe350027b1283a680ad0c0b50d834aceb0a9d4011a9ba528ea2683a067e020403082e26c331e46197e11,
0xac230be24690016800050036102355000002c2e0d89924c69601556a8a350000058b50d0300cc2e0d9fe7163784215188896b9888b4691b31c100000b8361283a9ec331009b2642b309a00c0342b4b5,
0xd87e28da06499e03d5e86c558d4000cc2e0d879185d81f9a064a1b40dd80002e184796180f2395e63050760001f8a36499e238f43c8b4680000b8342d5a050079186111415e03d92618a0500002d40b,
0x3a269890385000005a35501d80cc2e0d84a0e89325657649b0208862b80c0e5a40ae4a9193d4f0df348e21b23d8a8a124811746570002e254938d5d80cc3603c8a2398f578b41a85507e8c91a5700033,
0xa743f000161f04a0e94e7e8451301362e001dcd27f5447c4c1365e4510000b93fbd4a10459d6a4ae9180005940760330b8368d6576180f2288e63d5e86d8c1886a07c5e9193e4f68c3889951541804a6,
0xe9c58dd391f04095c3f539fa1144c04c8d62d5e8d4485104000081215fa95c002b44076040000160b8365147f504931e64a10139000361283a9ec62226f29fab3a06a7ac283ab03fa26a8a3d39a8e96,
0x4e400059d81002e0d08d5793926a0059c92150324f94016d39000162355e0d1d81002e1283a539391513e16d404f4323484791939002f21a88d57834760400b8364ff0e1205b8d68c26493601390004a,
0xd84a0e939354ef4f93f5014e7d0112e58d800a1145cb11db56a4314e4001a092802ff42d4000016760400b93c0c8bc5013f00016760400b84a0e9397ea15268924f032264938d540600bc02e6b59c54,
0x760400b93c0c89924e3550586600ef3887b238b67c54400016760400b84a0e9394f0324fc9924e354f9866005403c7b2383152277790a64e4000584a0e8a4bb8a10fd45745392e4df72d390001676040,
0xda4617a37579038dc0097a5d1dca30d1d32bcb381646001c5178f45825b12c6f62e370001307486239601545e975c5000164e4361283a512862fcbb034b5550268145d2bd453b232898865100005939,
0x4e4008140b2d6ff82c6c9700005945504b31560586afd03d6091800058d530d458dc002b87eae17f5fc00715638dc7e2c98b9786f3d25c58c000b84a0e89515563578383a889235e17d1d131963001c5,
0xb83602cb5bf94f0c89924e356016300016760400b8368dd444f8ef3cd41814932d54f510008dd7f4e4364fc68918ef2765c068cc8fd4400016760400d84a0e9395113e4fd638dd7f970cc1bdd16750f,
0x2ba1b0fdb6804eb3a1984e40005939760400b944268985053c24d44001444e43658d3f7146862ca36343f802055f0c92fd36510000597f760400b8364f9630fe00814c92fc749003258c00059d81013e
]
private def c1_3 : List Nat := [
0xc99203c8e3013c1e58386c6a682976329e3d2a467811ab6aaaa6a60e2a0a4a99100002b4810282e0d89924e01818e830198678eb30000058400cc2e0d9d84e5442493c0c93f264938d5866000f02c31,
0x9b09e38cf08cda0000681b0b1029ce034baa19d358c0074d9d19d44000ad028b71b1a6045d3674674fc002e40d29092285f437ce573a260b4c0000160d939216b3ac081028400cc2e1283a47e809f291,
0x620211dc7b35585760002c4ad284af2ce05714002c4ad1bd63284af81563000681bc6c2c481029630242d1dc7b7a00d2e626680a43b20e106131755457c0258c007d0e5375d6030188b82e0cc412fa6a,
0x8a00837ce7645973ad3f001c558cad2040a760a424944044ba2fa35738b74fe28080da759df3d9d80000a7609271563291442e811204090842d1ed9768235001c558cb12b48502a05260b782c0d1a9ce,
0xb3ad3b22d90d6dcbb6e1baae56c8000e1b26b4ea58c002b48158dc5760bf4fc92262005f1364fc00760bf715632040a510112e93f738090842d1edf465d913953f0000a760bf71563510112b4812dd3f,
0x73c0d2ea0c845d43d25e0002e06085028d3359d87880d025cf918002c4ad204a73090a900000cc07561ec16237000ad215a16f4d68d40034cd6845d80001626c990ad4371400bb2e7b8edeb6ad5b1ecc,
0x1d71b1216034c908ae8c79e6a0002e0601401d4c1605b121d46cd0f97c000b81801c0a9194c9785b121d46cd0f9180005a460b81801d3f2c48502809084771ede277586580371c2efc7246000b12140a,
0x179927d4112e60c2e31c06c000b81401cb12b4852040a5302d1ed65580e62a616428d69ac000b80702a5f0b66a2a4525966a0001602a5f1ec2d0a4210242e060074fcb1215e2774433d1d7044b98f8b8,
0x13f02a5e64a6c00016c70709780073dd42ea460002e050b12b48142a46448002c48502a6b14a5e024210b41b37a5289e0c4301b000169ac529787b084092c4810b8142b50abbd1206d3f2140a858d6,
0x2c485029129494c024210a42d1ede2775655809010cf43a0d675d6a044b98f8b8a331b79d120001644a6a0b8180513f2c48502aef15646024210a42d1ede2775d79481f044b99b23ebe8d6c6de78ae52,
0x789dd336700001b0b8142c4ad204b02890a9b0001e809050072140a94a6a52c601e07c60a6b00085204831fc878566a000451304f622520014b57c7c448004481b06c009ac1b1601b000160b81801d3f,
0x8d95f26a340002e01df2034d98c55239a8800270026820b807560410601406e401e8b18b4ad21481428d3761f2431d8000160ba709ae6c0501b900184fc85bbd3c05c1f6e2820002e0501b900182c485,
0x24727e08a204ad34e292e6820b8070501b9013f9ac035bcb12140a8d05115e1082c5d6752f45d1a665663e12f000812b4d338c728a4b99c07a0b8142c4854be0d8493a4bc004bd056112f0002e01e34,
0x4f0000582e9c26b9b01406e400613f214816e12f328278593c2012f000850b8140601b901b8a0a709ac7a0b00901d3f2c5588b425104be79431762884be584bc0034c722b4814bcc6306624bc0038e70,
0x3362da0807025580f4c43c0be764315bce69ad3f9b088708ad204c6306627600005b1b058000594751c00059465180005945514000594350c00059425080005941504000593e4f8000593d4f4000593c,
0x2c481050ad4bcc442a7002682335580943d062401ea2d3c0be764315bce67e08a762349ad3f9b08870857216292e4518405d6751a83607870d45980045d1a665663e11a0002e0601406e409c07a2c52f,
0x215846297e35d1a0013f2c4ad214810282e01c140601b9026c9c0091ea6ba092f33488311588b5c2428250f4be3c1d90c56f399f88a48a2e5d88d05115e1082c5d6751a599084e98a06c000282e01c1b,
0x2c485aceb02040aa5e9ea91bb598ce3d59f046adaaaa9a9838a8292a65d8000b12b60d81e1c351bb000852040a85e123a4dc32ce1665930e48e6ed660001b1e49524d3f21481855fa2506070d2f000ad,
0x6cb12b4852052f4289b4ae1e626161d52f0007a760744e92f4bc0006c79254933140f028d75847a4fcad205d84bd2a3fe285e8ef760001907170deb8389476000469d81a91a0011a0811fa027ca4408,
0x28e1f4bd2f0011a03cad2140a0346a2e58a5f8c535d9305421094635845f760a387d2f834004fc1b4e83202ab4adabaafac22c4ad205d54450a255a169c10155b25bc31760002140a94a6a4493a0000f,
0x2f839741136c22f08c61978ce000c535d93760004680f2b4850298a5f8c535d934bc004680f06d3f2c4ad214810280805421094631ad8a5f93a314d70c96117d2f755d8444ea429a12545f000d703c11,
0x17e0d4687a03c1b4fcb12b485204ce85e12598dc386076c587030190c43928de3445990c9a46a8953ca066640002a6a11512664004bc140cd1a03c1b4fcb12b481029d881e02338f53a59367d99384ba,
0x370e181db161c0c0c43928de34459f0ca6a64597674ec3380006cb12b5a46a8953ca0667c004687a03c85084291dd2f61d811a89c35cd47c1990011a1e80f2160d17d990a47761d81270d7351f017c00,
0x1b4fcad2151a03c5f664ce020156297e4e832370990ad2b4f1891e45f0013f06c322c4ad2148142a4124c951e52a685c3620382a1b7370006645f4687a03c1b4fcb12b4852040a4bcce1aa1784966,
0x209460a1a40508779ed344d100021054082140a94a6a52c601e07c608dc00063084150201b4fc8526c990adc53380f60c794f25222c7c544ce0001b0ac9926c21054084fc850293a4f07911189310ce,
0x8bcd1000ad3380806cb12050a255a10b07924c630853f371c33449d394ec7d1f743cd1000380b0b1204d13851a7721a144d100063084e73c5f47dd0f4680018c250841555d5139ce1000380b06b09421,
0x1f257468003845f06d3f370d10c8d10005f2c4ad206078087638400084150213a37103370001ac25084150201b4fcb12b4852040a3390a24c951e5a1040383440f3a93a69d3cad45529d6f6e03110cf0,
0x384852040a1da17314f57d811599d51ecc50003a9ac4a664003453a4fc1b0ca6a17cb102991420455dd5f009660013f06c329a869184230280f1e91a646481912f1153a000810295f01d4e4bc0023c8b,
0x1ec0f384b1871bb270d73500d7cc9c000d13845f06d3f2c4ad214810283208c699a93a6651a71543278c5871bb35c6a2e6179490a41d428a464155916095c5a07b2500752cc50013f06c326651a17d02,
0x4ec5e5c966000d13141067c310e01b2c4ad2040a428958f9c029dae6d8f059800a4697a7aa4aaaa9a9838a8292a64f50008e03cc53441b2c4ad2040a1a8b9429a7255a104038661c029cf06b8d40008e,
0xa480c060336d9b0278f038e314ec00314d117cb1216b3ac2a72b48103c8e2707685cd43d6ad04566aaea6a8299a480c060336e9b64ec5e5c8d4000812145f1da17314d12c4ad0419f0c566050336e9b6,
0xc43529dba6c0f059800350c53441b2c485aceb02b4810293bab4f51a90a69c9568410691980c43529dba6c0f04ec00350c5344112e5bb4ec105999f0d53b000b9044c53441b216b3a9c81aaea6a8299,
0x4fc1b715660d52c4b000314d106da467c95278a3619660013f06dc5598140ccc5344b12b40a0c5b06e87d278f0661b6334be8197224c1f4f26a646481912c4b000314d106cb12b4810290a69c9569198,
0x7c5e6da2928ce04f13d4f8935a180140002b53f06dc531410599a10503d0e42d3445f2c40a8f0f13ce63464cf3dde45a00002a6a64464180454bd2f000c53441b2c4ad2040a2549e80606648ca59800,
0x4b0100e43d684141a8336c0500d5683c0e38c4500001b1f4ad315a10516d0cc6a34485205b68a4a32e8e06023124c1f9c968000d13153f06dc547e809f0d44b0392b410599a1050336c16d4bc816e850,
0x818e84b0003141b4fcb12b481714500802c429a1254500013f06dc5314d12b48547e809f0d44ed66140112e4ea684140cd6d16db66a831140001785b8c45b000d14fc1b7151fa027c3512f598c52b485,
0x2b485204100e5a1050201a8335b51a16dc36d8ec274e5045f4598004b050314d106cb12b4852040a42a01818140806a3291f46998a00109f16d3505b6487d3821107d3e4f4e23500006cb12b48125601,
0x1e4848593b0005006d3f2052c350931e5660b11f46a8070e7c3b09d3953b7d0ea350003152c34566690313500a660a70d5ba06c7924c504fcad684140816d4681f4f1660001b3507924d2c140c53453f,
0x3153f2153b6f5660813c468760001b3509b314d13845f21481028c44ad9285c9c1d85f0001b1e53b3502b26cc53453f214816f61605084101660001b3502b26450314d14fc852040a0402c6611a3113c,
0x1d8c46484003c1460c760012c4fc1b7145f0c8ce0bc994f09e254852061662484050401d8006651a17c0006d3f21481344c5140d426c990ac5f1d89585989050201011a2113c1400017c1b3502b26450,
0x3390a24c794f0c50007606d3f2c4ad2049c310889010a684930402c0e13c6911a0c5433c1b66cd0f314001d81b4fcad02998041a18d4997159217c0f4f1831e49c0001b4fc0a0bc952792c7145f0c8ce,
0x64db1320c80007606d3f2c4ad2040a469c54be01818ca3d198678eb344003142047e809f0140cc6a0201b4fcb1216b3ac08124c794f11a715434bcf003cf5ab4116d9aa0c4ce0001b4fcb12b481314dc
]
private def c1_4 : List Nat := [
0x100400001b4fcc5020143209b310403140031408080ce344141d85006d3f2c4ad2148102a01818ca3d1981019e0402d0e43d1f4e0044a33ad3e4f58038a3c0d4f13ce63464cf1d1e4854f74351b7d932,
0x1b4fc8531440020dc624931e53c10000314762144017dbd27038901b8100001d8ad214810506a0ccb40d48e690100e56d8c5b016ce06aa2943c5f000c506d3f2148126c997145f4f0798598921014,
0x506a9ddee7e85a3694b79019338004fc1b0c99947e809f0dc4692f2393a9a8b1216b3ac081028601e0c5868141a8f5ab411676773c5bf856100e4da6e4c8000601e182314001d80a0ce40148075949c,
0x3d46a9494b01ebd5386439d97320003213f06c32371994692f2388a1edc54ea6a140b12b4852040a74cce42a524394b01c1912e77792444611b768ce000c84fc1b0c8dc6651a4bc8e1ed3a9a8852040a,
0x429a1438100e09c6e04307ddb5c91701d6f0a4b6535d01584914dd56d10f0280006cc81002b2c4ad0201417c4307d7217c0006d3f2c485aceb02040a0ca6a371994693a47d2fa007b9f0c8338113aead,
0x84cb3324138561003862224d82d603948c17842c17c3210a4e560481d80012450625833585f0000a9619566cab140005f5a169cab1240006e8a100000292006c0002881214ad2c41b14076320400ac5f,
0x4f30b0ad7432000bcaef2b589254526f5b80e0b10001f1793e2b400bc8be2e8110ba37560186e1b31789c000be2e832059587b048214002f8ba045eb15c479fddf3d881000be2e8a30445a174547af0b,
0xbca52204b3324cc214c8339893519b3c9bd006b532000288ca884d40014c5809b34400028cd3d19b33800028be33af29489c2c4c85d0d63117b63d03320000c435c2de415cce002f294989924931e447,
0x15c76001f179057350001283a0d954324cc7f54e3e8c8000be0447655cb3324cc5440e082f27ea150a02c1e8a61fc5f21476000140814e080002f8111d8c8080627d0c9319d677cf61d800028762e811,
0x37000074191ec2908409370e115c476e4dc0007b0b4092f8ba28c1183a32151a03840001c330b81d064be28c1130c4f17608284510c9d69b9ba6c0303d09b994dc000be2e87601c19074c8350cc7addf,
0x9000bcb23c89543dc00324cc1380e18969b6ef2306d7786d03d8e10014e7e84e138001ec2d024be2e8070641d0dacebb6d5baae6b8edeb680e37154538c937000074092e8a3044dc324cc7d05a15213,
0xb6e4b80a3472c2b20dc086b4adebbafec4b2424044af38447168d2465d63d8f7000be2e8a30460e130547580c060300e0360b8337a0321a9b01249b384002f8ba3857a5ccd530424090003dc1409154,
0x86b4adebbafec4b24242e8e115ca6838e10000a1d8090a47b2faecba02db92e028d1cb0ac837021ad2b7aeebfb12c9090113de0828454385d611c0c0603068e2e0fef5394e100076024291ecbebb2e8,
0xafec4b2424384c9330f7360471681e759f40c03f09000028ba044d804c1c0d2320fcf17d0d8001fa785ee360d8000ba28c57304a684e0304c0e7e8f700076024291ecbebb2e80b6e4b80a3472c2b20dc,
0x1d8242f8ba045ce0242d1edd1522263c4ec01d7a36000028242f8ba28c11199ce0242d74626150f1838760000a11c5a669d1198660000a28d1cb08bebb2e804476024210a42d1eec8b92e0372b4adebb,
0xa59223004e10000a2ec6c668dc0000a448601f00f638d8002a5a7ea0a90891d800bc8ba0449c339b87c8d009000044241d8d800802000dc0243a52d1d008020000a745483880752d5f1ecdc0000a,
0x224be0c8164b25d96a093592c0000a2e811961d22aeb54b000028b32fc6f669200006abc8b52e832460421d47003882468274f08085a013111d001cf97d1a000be2e9ec5604846000bc9896e1bd2a4f7,
0x4ec00218821ecbe28d3a2521d860cc4e8001a0161ec2d0a4602f8ba4bc478c8c3332689ce7834d3a0007b0a4092f8ba28c110c8162960f87a0934d2f0000a961d2154ab2955c2940028e1503a1821835,
0x2f8ba0444c1fd5c74548120070601c9c57a33cf3785660000a008860b4092e8a30448b23e181fdd1388ec8c94d0002e060071ec092f8a30457b87855149d74fc000b8180b4092e8a3358d378a33850a9,
0x1e185534000286908c3202411535437149e599681fcaa744aa0000a008865347b084092f8a30461d5fe443c4c3745680000a534022187b0b429084092f8a30466459a1d910c33cdd1598000287b0b409,
0x2f8a30453f666095d055149d7664002d428358d37bd990002d11d685b8cf5a0005ed7426d970002d0a42171580690955b40011c714bd680007b0b55f898475980028c32534022a8822a8001ec211807c,
0x288723d5d6c400bc9b86b8f0359aa68000baeecbb44167c00ba6e4b7ee0b8c8eb9eedbad9a0000a1283a9ee7ea0683a2436bcab3ac2a70fe8f11a95a729aa6e961d8b90e2adaa43f0002802c1c06007,
0xac03f2d44a0ea7b9fa81a0e89a3830a529ba86aaab411a9c462240b0cc2e6818d0c9bb0000a0daf2aceb0a9c3f2d44a0ea7b9fa81a0e89a3830a529b118890380b949fe6c58884060191e15a4cf6d000,
0x94210daf2aceb00fcb51283a9ee7ea0683a268e0c294a6ea1aaaad046a7aac10118890380b0cc2e6e1ae3c0d62787d8ad6f380b107d3d168e2bd28c574f124d6e830cd89c7e21a516f40002836bcab3,
0x8705314c00028360fcb5a1af2aceb01283a9ee7ea0683a268e0c294a6ea1aaaad0440ba9c46039d58a889760682498282cdf760001283a0d9eb7705776000262fc754008a9735b8e773c00029b46ec6b,
0xac2a70fcb51283a9ee7ea0683a268e0c294a6c46039bd0b823185b40ca86a86aaab41102dd58a8896ec210946baac1073dd81bcb3638df4f4481c96a1a68c38d5e310e78987e72e19c07034d1315e5de,
0xd9695b8e739577094000284a0e82e0da7bbca7eace81a9eb0a0e89a383f02c302d694a6ea111aaaaac0e226ad040116d1bb084251adbd0ca867562a73dd81bcb339d8e37e2614c860840002836bcab3,
0x36084086343002c330b96e39cdd3966d715a46a8f25e400084621a84a0e91fa027ca4a99a82b3a9c08a9aab040255789a354d27b95e0000a0cc2e7155d690c127a69578001283a0d9545dc9a14c00,
0xcc2e5780f6d1cf715bd6a8100e5b0278f038e3157800268d5349ee73c000d98d02c2e715a46a89e0bc9550d552f1bd0000b0c0340d8210218d5780f1a8330b9695e4100e43d6c1b65cc9e39e3a16db4,
0x72dee331c20004a0e86a0d0086f5cf0d98d0c00b0cdb4275a311e0b1466d709a46a8f26d00002862020330b89b2642b4e5c2200ca31216708001283a0d9dc7a0576d0000d8210218d0d03002c6a1283a,
0x769bd7608b1f08f7e95e000621a84a0e91fa027c0c292a66a00d2b3a9c080cc2e04039aadb6a980f6c09e3c0e38c5da0003402c6a188081283a6f5cf6d1d83947468dd80003402e2a17454855d80000a,
0x20ce75756403c7e6151200062020208546021db13cc0f67585281db0002e0c8211a8081283a0cc365517782c6003ccf6166d1dc7e0591220d1200021021690957f20c0f57dd800034084620204a0e95e,
0x21a444480002836084086342e578327f8621a84a0e91fa027c0c292a66a00d2b3a9dd8448100f6aba980f5e9db20ce7589120003402c8b73d697600002836084086342e578327f8340c00b7611276c64,
0x2787d7257900112228820d8210218d0d0620b95e0c9e77f820854601f0876455e0003402c211a8620204a0e9da6f5cf5b97927420578000d8210218d0d06a1882e578327f9121144f8561020c5a6747e,
0xe8211a834021da6f5cf57912228820c00b188330ba157e894145a39bc47724d98c8417605e3d19777c00679aa311d8001b66c0f0724001283a1a9cf22882020330b8cc175a911dc227626365b66c0e3,
0xa9eb011a9ba500c0e1b6aaea603db07249e38e3157800084620202e0d83463512579790c9e77f84f855120015e4497979c4f77d790004a0e8211a834021da6f5cf5791202db45e5df3947468d790004a,
0x23462020366c0535c42559cae2d8e5324df898250000a1283a268535214e324530000a234130cc2e0d95d5dcb3715790c5b66e8f017a386c000691aa278953cb075e4001886aa4e99a80080cc2e0dab3,
0xa1e8da4e99a82a70dab011a9ba5038aaea603c0c0b86918423021545c57a920b2465b40000a1283a47e80a1d12a3421020330d95e04c8d094396d9ba3c05e3d17809400028211283a47e80a1d12a355e,
0x44a8d0846a18836acea7ac046a6e940e16273d675b0e5588000284a0e91fa028744a8d0846a18ab3a9c36ac046a6e940e1b46f4c939d62588001882e59c20260321e1db6f400028211886a1283a47e80,
0x44821188080cc3657577324cc2cd67081c50c9430594230648c3c78912065ca206e4770e5bf6d3035b1074c8fc4021c705386f40040910451a56d0000284a0e836c0d4a558cb5b0000284a0e91fa0287,
0x58c19230f1e172881b962c0c0e4d91ddbf6d0cb3e500705f34e059778200000a1283a0d94a5595032ccb00112084620203609562235bd14d7159ce51d0c97123f004250000a09562234130b86918423,
0x8462020330948a0815e04c8d528310e5b014d675b8e5080006e9c95280009482448211a8620d96204c8d080535c567394c937ce1080000282e1a46108c620204a0e8330d95d5dcc9330b359c2071432
]
private def c1_5 : List Nat := [
0x2cc6f644530008d04c8a2082e1a423020330d84c1144f62d1964477030d92ccc17141650e20819720950e44d028719349425000620204a0e83632cf9401c17cd38165de094000284a0e91fa028744a8d,
0x1a8081283a0d85386892285e86446c54000228821a8620204a0e82e0d825800541303250053285e86446c094002346a1283a0b8360961a13032260b77a025000130202e14c321144f095bf0940022882,
0x8fd620000a1a8620204a0e82e8005413032500a1675cb11d5d0000a1a8081283a0b836268d5349e872cb3304321304562db91dcd97c5560008d22882188080b9500c9e71304509600464390940022882,
0xa0287a3462acea70dab011a9ba500c22882021196bd91574c6464000b869184231283a0d847921c27a156000821a8080b83604c255595d79cdf0ca865dc743259d094001283a0da057a0925dc001d0c9,
0x80250b869020330d8c1171b9880396fdb4c0d6c41d323f100871c14e0fc0000a1283a47e80a1e8d1a8620b83620825acea7ac046a6e940e11973d5d79ce537c3288d77324250000a1a8255584a0e91f,
0x3f000234200846a1283a0b83646432130fc868fc0000a2bc982ddcb464000281308512080250b86908c6a020361304513e441dc7e7f4987154305942819723f19d168f188dbf004fc000982341308512,
0x21448200946a0204a0e82e0d813234fc4e032a19195b21a5dc511b22c6d4f63d8001d0c96a59d2b96c0000a1a8081304513c839121a1f8e7675bf1681088d380002144820094623f15d800ae1522a,
0x3f15d800ae1522a3f0001a8081283a0b89a355197f4321dc4c910fc0000a080211886a1283a47e80a1d12a3693a66a0020363dab355aa7ac046a6e9403038aaea603daf1445782d857987e174cc674f6,
0x1a8081283a0cc3671686541199a62a5b05186950000330d9b66e8f0178f45e172000310e5794e000081120846a1283a3d9383f013219cf574f60006a0204a0e82e0d88b37c32a19195b1774e00009462,
0x5e179394df589a3815777a0518811532d9d3e0fb3fcd9bedff871310300044515405a545400188081283a0d8cb3e0ffbedf3778596740050947a19790000a1283a0d89a3491972de8508c95e0000b89b,
0xa7d0d0009207861420002ac0d08da36a8a4ea2a669ba8294a9838aac130000a0846a188081283a47e80a1c330b83644a8d080f65781323572030310e53826c990ae2d4e4ca33550700953c98c1dc7e,
0xa1eb2abc13aceb0ab4f503ca3020830814872c661f800030110846a188081283a0d834a1919501f40d0000282e1a46108c211a8621283a47e809f00c04436a1eb2abc13aceb0ab4f503ca3020aa0c820,
0x846a1884a0e91fa027c030110da87acaaf04eb3ac2ad3d40f2f8a30202e0d07e0ca864648d5ea5cbb89228577198340000a1d0c9615d12488d0000a0d02e1a46108c211a8621283a47e809f00c04436,
0xaceb0ab4f503cbe38d7b3c8e58ee3a0048d0000a1283a0846a47e80a1c620dab203011abc130d1cf0202e19832a19407d07e0000a084621283a1a91fa02870dab203011abc1373ef523dfe854660000a,
0xd0000282e0d07e22c3237ce51283a0846a47e80a1c620dab203011abc1373eb3ac046a6e8d5de943243888ccb0000a0846a0b86908c610d8341f88ba30df4f4481884a0e91fa027c03011a1eb2abc13,
0xac99235431993c19800030110846a188081283a0da86465407d08d001a4600951f800a4e94a64381daa90e0000284a0e91fa0287084621a836ac80c046af04c080b83473c7e22c32a188d558cbbbb00,
0xa4a991daa90407e26c990ad39618c4254792d0662180292247914e5020000282e0846a1884a0e91fa027c030110da87acaaf04eb3ac2ad3d40f0203428c46a6c38a340b0c292a6476aa4101f89b61879,
0x3307f03a18084000200c0b8691842312c1d056480807803d8b6c4200004b074151304513d8b030000284a0e91fa02879f036ac8330b821020621a80c044a3abc13aceb011aada6cf503c340e28d02c30,
0xa1283a1a9190da86022fd5c474325484d89209400028210204a0e8830302052020000080544a0e82e0d8216ec321886abf6864662859c11574252ba2a084000280812c1d1283a0d80c0814853954,
0x204b0744a0e88b23c7c031481387f03a1803000028080544a0e91fa02870dab20b821081bb0c8621aafda34250d011abc13aceb011aada6c38080001283a46436a1808bf4190556c971771446c6d434,
0xcd4a5c903094000204b074151e06062d856c50308400028080544a0e82e0800c6ec321aafd46421394df5dcc958a23004200004a0e80805420031bb1a82e0c9190da86bf4620762859c113f0210000a,
0x4e5204c00028080542e714116ec2012d6d0744a0e821520c804c0002836ac825046af0800812c151283a47e80a1e7c0b8621a813aceb011aada6c38a340b0c07ea4810a66a91d811000200201d06415,
0x640004eb30600004440a401500007ad01400008070130000806011000080500c0000801c0700008054190443f6eefd0301302000028080541907433081ba0b89b0acc44e419000080542e71411bc9bb,
0x7a8200000a030290241d2242045dcd64128391ab0800004c0c1ec776297e61cd70800006c110281ca2e92a66a00769ba528da1e8047c2c1eaaba981d0001c062a111aabac03c07400062a707000052b6,
0xa529ba86ab0f206148550842030cc1784200001c0300a04c110251fa0287a3694a6ea1aac3c07489639cb33e6d784f30814608000439134098708400028110700947e80a1e8da529ba86ab0f02041108,
0x9480e224c5544290b4771ecaaafee7b0ee3b22deb36dab4ed5b66cfb72c9b86c4b94862caedba8250000c01c0a07013044161a42350c9e0ca527141d0388931551024290b4771ecaa47d695be80a1e8d,
0x1dd8a61d8135c330001404c0c0ca52adebb034250ac30314601e00f6458528030000070b8091ee2257d7a2c830000075454b2082e0000c04c871fe840ac0007018aaaabab43cac01c000130300767c32,
0x1a42350dc5adebb0388909569314ba5443421cc1784360000c0281301c112782d5bc7b1dc2372d8e57ccf2c9e18257a154213cdd6518bd0d104421ea0d0000280c0cd17735904a0e46ac34000130307b,
0x2c231a5421c81650c9e949c5139cb0b82d1dc7b2a96f57c82218b25a6095e834154213cdf4518ea8c4383e5077f16b4a80b0000c0293745d96734ac4a1ab0e0000500c01c13044300802802c160ca52,
0x21cc1784100000a0464b72ccf930a7308c78100f0001301c0a030329480b190836380f57c862c97a39d94c14103cdbf02c00030320d82b02cc51807803d91614a002c000300a04c070c8360ac3008028,
0x4551024290b4771ed690415f03c862c80d2e57a744f33c632784cf0240004c1130cc1784100000c01c0a04c112240e31551024290b4771ed690415f03c862c80d2e57a744f33c632784cf0380004c11,
0x1c110a4771ed5f2c8210a2095d052155dd75cbd0a40004cd3359ef0a0000300a01c7b57cb21dd8e9823987880288179202100007032095d055bbc174f82000007032095d052156ef71c0d0000702813,
0xb72e50fae109400af91c01806000be67ee70f6e30e0000f4be668360000a04c0704429460347a5cc7bc122f70c31158179d78acc70480001c481c9520d00001c0c02958bbc171213c730a22c2090c000,
0x4c070280c0443202e521b86b094831918e40d5f5e88639d94c14013ce326dcda02c000641301c140440c0280b19eba1ac631b83294951094601e0c50ae8440cd85e8a0218ae3cd1e80eedc56d9ba90f,
0x9a5f8890e60a40001d5fb70b221aedbaae5b8ae1b7839b6ad0b58250000a0301301d8e02c042442d1ec9708429afd5f432c32c886b217abb6cdbaad3b66dcb86e54ed740820905c48134f14f56808400,
0x482c0e83d2c8050d964b1a0cb6c94b2ed88621ab48f30fd525308431ca28b53ca20e60dd6f0e80003017bbc554f83f00007030130280b0d15805eef4f13d33c2984609310d69803a0001102852154a2,
0x8b4a23993c5be310dc030000c04c0702c3405eef4f13d33c29844ad17a467e0c700f02590f100c0002c3405ac10e90c7b0b20dac6b6ecbb5ed10e8000501104c072151eb66c5b24252396902c3402416,
0x57f10468c4818a78b5d93c0120001101c0b0d085024165a43a2815f00cb5431ecc411a0f4053108859206250a728a1a8b53c3c4f007e765bce600c000440704c0b0d0120b003561525303d0148431e0c,
0x432d3b66dcb86e54fd3b5d2091545275c400000c0280b0a017122ef0853c732092c03a000075d2390a0280000c02817122ef4f1cc2882100007046bb0580b3e88903809084850d2bc00c31c30ae2d90b,
0xb6ed709400052c1b144647ac909425000072088a57c46000070580b46003b65030942500007030601e0c536103281851140004c070441602c042442d1ec97afd5fb0cb220886b2009bb6cd536ea0e8b9,
0x1009040fa7e8cc5ce53014120000e0ac0e0001401c0c046b7aec1602c1210118af02e114460d0252815f40c030c70c2d90bc411a3110a29e2d764f000c0002c460d016b04250c4ae2dac67b2ca0dad0,
0x3969304c3096c4b26cf102e7b8edeb6ad54303a015dd7a5490940001c130b4044b12f25040000070440c25d69304c36dc0b058121ec2d24404038b22193a0eaed432eab4ee5b66e1b70250001301c97
]
private def c1_6 : List Nat := [
0x10405775e92e4b54304a8510a358c48e5d2178250000729c522a565128001206d1c95a1000001c1302c0e0597a0e8cc2e50c854a6250a583e09878d30e80067c1101c0b0581225ec3b22cd1ec2d24404,
0x1436b1adbb2ed1b5d0c83258531d41543000007030130440a02d587b017bbd0c4f0300b07a0a609844d63105e9a685890de0c000050110300702803adebb1001602c042442d1ec97afc12094823e83a,
0x5eef4313c4f4360b07a25829832112f45e919f831f0212c3a4a1218959c640ee0a40001d01420f95644b0000c6a1a25f8ac0e80001c0a04c117b10c561e9731ef2f45e75df831c360000702ec10c0b2,
0x26b7096bc00c0e2144005969304c30c0a00a43d1040512c7a2584c8320686d0c359f20a40001c1104e581294c7526f1784c000117a5dd2d50c129f246a063104b0001101c130280c30cc16dc0b561ec,
0x1303d1040512eb00b07a25a8b076922e698ab69eaa6a400c0001c0a04cfa561ec430d9075e0259e9731ef2f4c7179f51300004431c30352b8b642dec7c91a0f4c412e061e84a8b5d93c0300001401c0b,
0x7a6d54302500013bb6eab953f4ec210001301c0c25c919497408017bbc5a4f4200000a04c0725c91011cc7bcc45d2090840e0001602c4000c6bbc003000070601b044400580b00c0e094850c029208fa,
0x5d17b34c290000c05013044070949724467adebbafec3b22cd1ec2d01252038202e50cb4e0fb66dcb84212184a789d7310abad429000140440724467adebbafc971ec042c8050e2c4776deb2549b6acf,
0x1b4723416f5083b134000440a01ddd7a4b92d50c81a14308d674960178200000725c7b038485d17b34c0e0000c04c1101c292082d244049480e080b94320f129e275cc42aeb50380001c971ec250a448,
0x11dad1880004c070440c4603094a0612a2d18017bbc3f4f45a0fc0001d525bce61800004c07030114625256017122ef1313d0d85711c7a6b44f0001101c16010910b47b25c292080e104057744a08048,
0x4d427764f7ec4a0ec88965c32506a0000c04c070444f014b21043d462520c04b0b07a2586205d4c1996f8183f2a4ab3ea2d074e62e6290fc0004413310c27962da20660000c05eef4f4170000c04457,
0x571fb818e32403b2d54f1d80001c0a0307b19c2d324e71d15f63886c15bf3cc6a000130301806c1102c1600e521344f0f4b2016b00fc6d97c720d0fa1a82c1e896a2c1da48b9a62ada7aa9a900300011,
0xd8000300a20c6463864000070441300c0b0107b1a97a2c80557cc68b07620c891c0271d53c50dfb240760001101c131ec031a97a014b2104670b4910100b095dd94cfa79c4a0825b1206d1c8d025239,
0x1c4ea79871000071d836014b21043d02d1800c3012c2c1e8961907705d4c19a068d860960c111878000070455231c608b4600000c044da1c5ad1dc0001c0c0440b4600356048130361e86405cda1c5ad,
0x1c131c47009d431d47600c0b114424f0fa241fb1140004c0a20c64226437ec453364b114000440c04c7600c0b0d86e2c8051e0481b65f1c83456c8a3e9e7118e334cc6326588b1768187a30f112d5f5,
0x3b5658cc86114000301104c0725c7b0b491010039480b0a40e208fa104057744a080481b472341fb5bc3b50d3c24045000130300700c0b1d8711c0271d5431147a190424f0823e89085880bbd4c00c00,
0x97c720d2b03e83b0b07a25a8b076922e698ab69eaa6a40d8000441301ddd7ecd0128888193c42c3b5bc3b0000c044130280700e5202c040b4971147009c7550d3c242ef7ede23e9495a9ef308b9431d2,
0x70447b0106a3757a770050d800030071ec042bd1957cb92c9205e80b0000704c0c02c03948450d87009c75109434f0823e890bbe165308000c00030130601b0444500e5202c360fc3d2c8051206d,
0x1438b118db7ac9b3c453e853076b12e50c14457816132bc5d74464002dab550ca19198a9a95b0477a045000070fc971ec670b40b5b8365a4823e853118025e8a1016006340b0007b19c911a0926143f,
0x2603f0000a0106725c3f02c64284a4744b943d1972da911c0b000641ec67245858746f190000301111cb72ee7f8a90f1d80001c481c97b5a8d31c400050110280b0fc9119eb7aeebf25c7b010412c8be,
0x70440b1bc6e2c8be0158d1fd5152c6431ab11bc0003068248985f07f0000702c6f1e15155c641bc000330a42c682497c1e00001c0b0fc6455d732606f0000a030b32fc6f39d8ec14640000754569,
0xac5d62f484000b7465eb43083000762b878c2c022edf71d8001d883248981fe03bf8a38a8760000c04c837ac81431f7174a4840830000c2fd207dd0f20c0001c6f18c8a14c465e8a12bcbe016056346f,
0xb07a189eb43087214c6376232140004c5d2921021c000301300c6f18a5202c8713c23184852140004c0c01c031bc629480b09c7521461bbd5221c0001c114f53e524e39a485000111bc0b20e08144a4,
0x4a522445d02d00001c132a9144cd6b7f0ff2b00001c13031706f8ff2a80000c6f02c4f9a27826c4f0000c00c0b1bc7619081214842808d2ec877ad0c21400045d331ab1758bd234000280302c6f1d864,
0x2610313e0828c7fbf9a92587590c6109c701aca02d588948da9fd630a8bda30f43ca168c45b5956a2d0c82b0aac78cb4389f628ff49d610a80001ccb3f52d54ccb001d07b52632c0042502415ed32000,
0x1445731a0b7390c078007f5f71742a0001100c6f02c761901e1e30bc50da078000280c0440800c0b1bc76190851a0922607f2d6fe0aa0b2f704078dd07800044130300700c85248686088902c6f1d864,
0x2ec877ad0c13c000786300c533e86f02c7a25862075eb4304f0004f0a8985002a0000c13c810a82a00013174a48544f001d3284af972002f4967d02a0001100c6f02c1e1046e2c8be0158d1fc2a192b1,
0x24000440f8aa0343c517581e0000a0400f744b903c000440c00c0b1bc1e18c823e8530a85b2044f016b1634573181d7390c00c001a092260781feffbf85b0000c00c0b1bc1e18c823e8530a88113c8d,
0xc0f0d85115cc63763d5fdcb5990c03c00046b1758bd0d80039c745898503c540a80001c971ec2d0106a0d97a5b8b20415f0780004c0c01c97244040241e17454169ee622038610c0408659841838f1,
0x485d7d0b92f5dd7a4db03c0000c2d19c09208fa0124f03c4604812000ca3a19803c0004c0c25c7b19c2d2440400c090782a03c5d1505a7ba55874b933825024000440a01c042442d19c7b25c090782a,
0x43c02204867f4cc7442c258497142403c0004c1100c042442d5b4092080f078251745a7b9e1430c63762602400028120d857319d172cb909400008c91d1440480004c11024fa208670b40400e4f7e80f,
0x1e8962981d17cb90780001c130300900d519480f17454169fd84215104862e4b543089739eb3c4257141e124100b00f0001103250938e036dae094007165624c951e5c3078000280c01c110255100df7,
0x144572e4bd82c2e0001303252855fa1442c1e89617c1d2e42a00007044130300f208023e88a18c0900c2e078cc30d7a0f405ac4a68010b095b86244a0780001c03760f017a390940004c0c0ac4e8542c,
0x39c7463b05174546202a0001101c1e55cb20154bac4c60780001c0a03011324e71d14b63994218aec1401c80f36fdb71accf8c81e0000900c0f208fa0081e0a85d74cc33302e2581d8a0b903c000d9f4,
0x33a54716685f410258090001303c090782a0b85d1505a8410c7adce2c82e0000a044130300903c1e0a8819480374cb20b82c1e896189eb43223376b117cbd0b800029d10d8b915dcb0b80002813030c9,
0x2a436000862c8972440d0840d000070315f2c84600c2a07828bbcad0b8000301104c076e1ef5242a000cd10cf45181e000110a1e97745803c0004c11030030240f07a520a82e31ab1014bd0f30c140f7,
0x1c0a57cb200cbd43c0f334433d145731aa34c4f0001401c0c00c7b57c860d8b2bb6ea1189724467adebbafec3b22cd0b4040b8b92d50cb4ed9b72e1b941e0853f69cf00b80004413030670b5b8625c0,
0xb22cd0254d00d6d1ec2d0104657d692c8860d82e3ccf113cb9430ceb4e32b64cfb70a5b858008446000070440c028031ed5f218362c8092454d5b49719c0413cce0a2ef07c5e4f1b3748b014a0913c00,
0x13c282c8be094280001104c0c6e1890a84a2084f0000c02491534035b4971ec0413cce0a2ef2b4280000a00c915b4971ec67010bd43c0f334433d1cc51cb83814313c00050070309724467adebbafec3,
0x500700c915b4095342e25c67adebbafec3b22cd1ecb25e8c90a0b94300db4c0d00013030971ec6724589601863584f00007030971ec2d208865a6d90d8c1b70ceb840d0340000c915b4971ec670b404,
0x1de97754903c0001c0313c092454d5b4971ec670b404094b22180d5e8363c46a1196e304a5960b92f50f03c433d0b8a314250c8c0340004c0c0440313c971ec670b404129e20950f339d74fcf009400,
0x6cdd229c460000321836208092454d5b49719c042f50f03ccd10cf44f8b8241430b80004408028860d8822c80447e80a1c971ec670780f2f41ca869ba528d66425985aa31028000073c05e5ec2500011,
0xc042442d19c7b5b44f034532c8860b8361745416846840b90340004c0c0444a78850338467740514c0004c11129e22f50f7763e334500000313c915b47b010b221836118b90b82e000110300a33825
]
private def c1_7 : List Nat := [
0xb85740c3643cce65c25824526cc57000070280c00cae0b8822c8c52c56a5d0ca10cf463d3e1f457000b221aedbaae52b82e20adcb843e1adaa3d0250d80004c0c044076e1893dca9148015bc2e00013,
0x204cd10cf45813e1f406000070310f2e5975ec312d90b2781d684fa005b22040004c070300d02652360c50ac891a80004c0c045b8624f71280117c000641401c11031c5036ba024032c882280ae47ad9,
0x180001c1103003714571a80640c8a43cbd2c45f034095d0b642d7d24c951e5c3684940061a6084a594e78b4f09d8734390144d841cc0001c0a031032388ac0d3249190740731cc000180c01cb117ec2,
0x2e4bd43c060f4411b8730c50b2057d40c4a6b9b63c0060000317dd81ccf41cc000303142d4a5f44a2040001c0317dc57616f3c0950be0c50cbc1cc000280c15c6a00c5f7140640c73334433d18f4f87d,
0x11030037145717c6a2c4062143d1046e2f8051cd0b205a75f5033c04a6b80600007031c500d6f1cc952d57d1cc0001c110305f3397442c4969d7d004f00944a40dae214000440c00c571a8b117dc5,
0x280c15d58334433d18f4f89023000032ef2b4570000c044ae208f70a82c0a80001c11030ae2190f270243382e090000440c02adc2c886bb6ea2b8a020ae50dae10e4010f8f71acd6311c9619952a436,
0x5f48a40c4a549ae38006000070305f310cd5bdd82aced5f55560c962f0890ec8d000110eddd31c3b00019050130301101c06036ba024032c882280862b91eb64240d9033148c6e02a5250c7c88c00007,
0x1d6a2e00001d522d00004dfb2c00004e162b4000300a63cac000118b4aa00007560a600011774a50000a7489f0000a7308c000070440c034030188c17c6a15d4c334c45609c0f4411b8052350b0c081,
0x1e363b8000463d39c0001d693900001d6e36c0001d733680001c2208800031a63640001d74360000317d35c00052b734c0001d6f32c0001d493280002a233200004e1130c0001d4c30400066ba06400,
0x450000330144c000440c6b5120000c029904380001d60428000301394908000130320a41c0004e744100004e303f40004dee3f000029cb3e40004e103d80004def3d40005697054000440c02b043c800,
0xc110440019fb9d2d000117792c000075c12a000075ad28000075d52700007565260000a7352400007c0d220000aa1d2100011a511c00018ac0180001ba2c1b00011a49170001175d150000c0299b,
0x510000464c50c00045d65080001d5750000032ef4fc000280c6553b0000c69d3a0000c045b34e400031a14e000030116b9370000c60d360000c04d894cc0001c42108000440c04db84c80004c117892f,
0x500004dfc5440004e125400001d5353c0001d645380001d4b52c0001e3b53400030136294c000139e54a0001104de15240004c0c6f1480000c04d8851c0001d515180004dfa51400029d1028000462c,
0x45a003000021990200001d9701c00031204780001d1d4740001d18460000440c3dcf700007384e10000c370dc00007344d10000c338ce0000c2c4b1000070309c270000304912400030c5314000511e,
0x43cac6aa2b2787d1ace04ed3d0b05a1dce433d12511073ce1846d0d7e535499ed4b0590b8002b8a02c8d88253f07c934f152000ae0b8a02c83643cce36209094524e52000013708130001373c110000c,
0x334f42e4ac7e0e63813b2302c1dc00168a6179f8825aa1486bbc13738077000d6310ac168002b886209320a8ca431f20a800208ae034a0052d9218b201819024037142e4810331552338cd10cf42e4bd,
0x905f07c06034092f60c160e04da788bd413a8f13cc391514e36d480a90d405105310049d284a8e90a8000a8fe4b94f0a800741ed4942a0000d064032c882280ae052d90b8240d9030a877090001dcce,
0x7c5e229034f093824d74d8a32d62b3820c2f539450c70b80017cce334f443d9e18c6b8ace84ec013aa272b0e016000714241a80317cd80953f07d3c24e0935ca32d5d818c6b8ac2a4e51431c2e00003,
0x18c6b35e2b8dc962d5150a809000241a80317c06025c50bb0c0d50b35c932547970d384f0f12500107e1a40cea2146e2f8810180000c2417c2e0f46e2f8051cdd81782e00003091c51606a17cd80b93f,
0x7605e3048d0240000c0d0905f0182a1a80922903168582993f07c5e4f1d4761f82886bbc0e04d8090010f270ce0a800018030905f03409334f475009000060906a00c5f034a60953f07dd47613c310a2,
0x1d8642b8a000e099a095262fc4e0830b00d001324ccf717ca900482218ae700ca1ae330240000c0d0905f0182a02431c30b642d1a334c435ca7295d90b0ab4e006000030342417c060a86a0243d1b805,
0xb80003403024061bd0801c254fcb1760bf2ec8718dca2e4ca4e424000061bc0b2c882280ae1d8640347a40c84874920340000c090186f4205a1880d338cd10cf42e4ac21c7d4f80d0000602cb21bc82,
0x3124a09000690d72542e0000d00c090186f4200b0908a40c7616862190589a0d8260b17ac8743024000061bd0800c2e01c242c4a32fca4874240000d00c090186f420ce334433d0582e4bd26c991128c,
0x15dd42ec87310b92d53a0b80000c0602c090342a064b2208a02b8141ded940c36090000186f02c0d09031c30352d90bc287835002175d3284b38140d0000d00c09018240f46e2f8057618d3c02e26437,
0x1b8030180b0240d0a8056343d091d8178c1311a435cab1880017c0d00c090186f4200b2982e1785740cbb21c5a2e4b54e82e0002400c0602c090342a334f47505f0002400c0602c090342a1bd0829825,
0xaeed9afec3b22cdb4d0c4657f284a43e5a91b00b00003024ae218820c90822c8f39040349049d50c0180000c0602c6f0240d0a82417c2e1046e0145b634620c0312db0a97cd43105d99dd32cc030002e,
0xca02c93e9c8a42ecef430f60900000cae2090822c3f034002c886bb6eab96e22b8a020adeb6ad602c19052d9b72e10e43eb406bb24d3b16bcb040b000b221aedbaae52b8a0208040b467b84d316edc,
0x3f5014d2cc013205d000b92d50c4787f7ac3f000ae208b20fc760f80000c7b035032b882394df4f4ca2a8bd0f11e321c83183900009218a0120550b82e0021430d0c0b8002b8a02c8d8824550a800,
0x1ec3e37c3f3945b174260f14a320d52857f0980000c5b2c80b1ec3e37c3f3944500426320b30980000cae2800b1ecd3af2c1b16c9b3c5b2c83e37c3f39486bb6eab9482b867ab74d51157f0b0a132045,
0xc060246918423218a0208b202c7b40c0d0902e0f8e537d3d1c83f864950986b06887114682487f44cf28389648934499ed4b059068000fdeb2cc133202c114005345d004682614a0681a000032c80b,
0x39026000032b88237ce28a81a00003280b20181a43cba4780a0f8e537c458389201800072a1478a02c80419c5b098b50ba0e284a40280a0006c2dcbb3642e0000447e8048467a6d194717fa36ee09800,
0x40c5a548cd10cf42b22b1f4e04f443000034208b1f1461740000cd20681a00003218a0208040b45922c8f1f02686149348112a10c8c859000670b4062b8a00c84f1f8931e4374f059000032b8824208b,
0x1fdacbf806000f40a824000032c8430283e37c3f0340608c611a53d090e33d039034001ec0b43cba0280a00006208b21645d0c84343cce548c41691440c2510c0020859174322b8a0052d90640606836,
0xafec4b26cf02c320244f8f87e3100d000034208b23c7c138fab68e4b54114300b000032c8a010c0a0f8e537c0643cba47845838920180000c430283e37ce5018ae2c80b40c0d168246a86b1146824898,
0x739eb330c93d9467dc540f80000cd237ce28a83900006034240c8092d86b431d83d0f0178256483d014c4220cb2542f8313c2f02b000034207c1754b3e82b090004b406010910b4671ec97b8cd3b7abb,
0x648bc2213c0ac0000c58024250f89d268431144e1640000cd2388392c4633ba4211c44000320240626c990dcc41113c0dc0000c589a2661d0ef1514713800368e132445000030e4e48a8ef150f610c00,
0x274e53b0017dc8118c2b00006034240dc32024581542b18dd83c0256483d01488690950be0c4f0bc0ac002e4b5124d74e8012545532c5500006034240c837110580ac091643d1b805691d82542f27a0c,
0x180d090320242b229031681f42cd724c951e5c3274e53b1f7034000245a018441601f360b80f46e32c0c3781f000091693f07c5e4f62b380ca4dc1f000030180d090320dc2b0d50b35c932547970d38,
0x2153a178070000301d0b0180d0087c0c80943cce2f8370953a0ac0000c06034021f0320250f3389a274a32f80740ceb16a648249501c0000c06034021f0320250f338a32f83709407825391480700003,
0xb56da3e8c08384101613814d50c80004d193e5e8284058202f0006c2dcbb6a42b000394f4481c8b803400090042442d19ee334edeaec0bafecfb12c902c0000c06034be43c021f0320240742c2b40c5a,
0x74c87160000c8064b40b1842301c0d18cfa0ad3d120720dcb50fe010f49532c440005b07496bb9d5636fe3e4bd7d14231837000034b407018042442d19ee334c5bb7abbafec4b26cf0ac2f2e4b54311e,
0x10c22bf8f289a0b2cc440000301c320e43f0192d02c6108d3d1105b160a12bcb33da0b10cda3bcbd0f0e53c8c64f94225859159024443a110007e54f4c0ff159501580000d064c52364c59000070194b
]
private def c1_8 : List Nat := [
0xe0d316c2bb7abcb02c4b26cf048fa0dcb94311e739f1284af3be5c0480001c06b6ad543286161f7048a182c120003201c4418cfa0ac370fc44000030c8064b40b01c390fc441ac3e1a0922609d1fd47,
0x2747f16d4710c22bf86b3ca2682cb30340000c2318412228061ec240343940c8e01c58284af2ccf610e0b3bce5318bd0f0f2508960e122409110e80d000034193148d0e0e00000c0701832110411b805,
0x121ec320880001c0625f0c2d90bc2878049ce284b381412000071e0970186c2ec5c74c120000301c060488a1ec39034b92d50c0fd1e1fdcec2405286050340000c060487b0908a0e4070346824898,
0x880d024060ac633e9d80dc5e154d13102b0000704823018220900d0241f2242b1b9d80dc5e154d13102b0000301822090120341f2247a01c230fc374646b10c3e394451a09221ce70ac000e42b18c23,
0x6935433281200003018670b404348df3881a0e5a93e84736c9d7d0b92f4071404f0340001840059e901c0001807034be43ca30091e248981e2080180001812034220902b2290307c0d0000704823,
0x2c886bb6eab96e1b72d9b4d0c044430997f395a336c29144541c0271d53c4fcb80481f078cd3d09f2302b2f4220480019c2d01033435163ed244a528695273a42b00101425057a822000064bcf53281f,
0x1a4d04cf93f1e81c8ef2f64f508c604c0000c062446734ebbafc7b4b42db8ede012da0480bb12c9b3ed54301110c1f394db0a47009ccd4f13f2410a0480000c060349119cd3aeebfb0ec8b347b0b404,
0xc2d010d504149516263741000003018670b40404413275a336c4d5881e038220141300003018040447b0b4a57a4d0128481b472718ad0ec9042822000061ec041c0271d6482c13f220904281e00003,
0x4a12b02c0000c060347b19c2d244044b412208fa02c132e4b5430222749a68cdb8981e134c903841014a599c4a3402002c000182d01010088db8984d318260880000d42524ef0980000ce53b1f408800,
0x34edeaeebf02c0a08c5bb102fb24b92d50cb3d1eb56da3e8c0042058200502c0000c061ec670b4040340b0244f14cb2208462e4bd0444303d7f39562334f468cdb7a08c6a854168282242b404f841951,
0x185d1083405ca60f4412c8053044b0b07a198600340000c0b348df3881a0e4633e9a911c0d024072e4b58a0070000609057304ee3100d000063e81d25816100071300501c0000d2d010910b4671eee3,
0x2c0d02410044430485e3d00f2d0c12987a31c6e0301300003018e50240b751d83106e13845048000185e3d0a603c0503c0000c9a354110b0fd394ec7dc11000060240b064b22807705103b643604000,
0x128a5004000180b04c632088a3e82407496064097605e3d0253043d0148d04c0001882090fa0647009c754f0b04fc883041900006208243e8140f4410144b1206d97c3b064000184c298480500001807,
0x2d50c06d17a600118c82228fa46a9e01c09339d831025124d70f42c14c0100082090fa0642c1eaa4aa6ad060050507009c753353c2b48001c0001813430b52e40702c0d024103391a3104935c2c0f001,
0x34090400c2e4b54311e3387f469ce220c42bdc6030000180d040090042302c1110c12178f403cb4304a61e8c71b80c030000180b1740108c3405cb41d465299ca1b8b22ccbf16dd3034000180b04cb9,
0x815ce2840100006004ae25cb6468350c1f23340b00006004ae25cb64690bc3031024cd310d729ca57642c2ad380140002c0108c0c18c823e85b0dcb92d50c0fd1e73805284af81401000060042302c5d,
0x2c060111fa012125e9b07d1ca3408334f427c080000fa840f0000b0700f000012e80d0000128c0c0000143c0b000012f8050000600497c30ae2d90b4681b45e980140b0d0fa0769e2e407c28784782e,
0x18cd3d09f0400003006034970b4048652f328a99c40c000060340c0140100c2d1ec9719cd3aeebfb0ec8b36d3b66dcb84291c60f03c022749a36c0f0000502c0625c04218210a8d84545203c0003c01,
0x208fa0089d2685b36da30381e00c0000404020b50300a1fc02020000140602c7b0100913c460100000c0d02c0625c7b0b40403c7009c750588b394df4f13f2e0104bc0c328c221a7127d0a3b40c0000b,
0x900c2403000010fa02800010820240001063020000140401000018030040b0249c3380500001018031743446075108b405c04010000040b1b0b72ec2e37300284040000100c060142d19c9701008,
0x200415004000100aa7802000020300500c014740100002018050100b00c07010000080816c020000900c0d0191a018000240100802
]
private def chunks_1 : List Nat := List.flatten [c1_0, c1_1, c1_2, c1_3, c1_4, c1_5, c1_6, c1_7, c1_8]

private def c2_0 : List Nat := [
0x81f83f0000041f03e0000081c8390000041c0380000081a034000004198330000081702e0000041682d000008140280000041382700000811022000004108210000080e01c0000040d81b0000080b0160000040a815,
0x104408800000c438870000103706e00000c3686d0000103406800000c338670000102e85d00000c2e05c0000082b8570000042b05600000828851000004280500000082584b0000042504a0000082284500000422044,
0x10618c300000c610c20000105e0bc00000c5d8bb0000105b0b600000c5a8b5000010578af000010558ab00000c550aa000010528a50000184c0980000144b89700001849893000014490920000184688d0000144608c,
0x148690d000018849090000148410800001881903000014811020000187f0fe0000147e8fd0000187c0f80000147b8f7000018728e5000018700e00000186a0d4000014698d3000018668cd000010640c800000c638c7,
0x2d65ac000012d45a8000022d25a4000012d05a00000100459cb3800004598b3000002594b2800002008b2164000008b1963000004b1162000008b0160000008af95f000004af15e000008ae15c000004ad95b0000188710e,
0x6010c5989000010c518700000cc4985000010c3980000010c297f000018c017e000014bf97b0000140317e2f40000217b2e40000197a2e2000021722e0000019712da000018042e05b0000022da008000012d800400002,
0x34867c00006346678000053446740000500c684cc00000c67cc980000a678c880000a018ce990000018cc18f0000140319331c00002191008000019900060000180431e6340000431c6300000331a62c00003008630c5000,
0x4206a8000f770c02d2c0084e89a8089c67106a4000f7066c515d8db3500009c14162869c003c6794f41e7bcc204f1cd28007f4fec0300000a018d5005000018d49a4000014d41a3000014031a7344000029a534200002806,
0x20902c84712421c1395c076134b43290fca24a80f45044a49e23b5d41acb02041fc5acfb2b017e4a40029d5281354a0004948dc222370007a4f638828054594bc60007a4f614d7100001f0330781382a2cc70c0005b0c3,
0x5280005a8bb5d4a74000275129e80301b52800013bfc5120001f01b0f048897a1c504000f19df1889c80002606e9a91d8001b036d3516b000020ae02503e064af29408e164121294e458d162710a24a40001903e094af294,
0x2949d12c1a70502206dae381c00033c0c24c4e17680b46a9d072c0d00093d1e8e0818000338c718403d822448144e08e80849e8f47040b00019cab0750f7029fd0000cefe833800488bfc4940a0008f1848977f800055294,
0x16674d1b896403fc5c11b568ad00035681e214482a081e000338f74c25288100f81831c6141078c47076377824000eb9cf2184016c41100019c2715f4bad2c76410000d596609b2e4a82078000ce4a91a00b1ee40930811,
0x73cf20ad826000638aa5a4b30ad05a2427b1c48000ce2bd5a0b810a601a58b800019c480cf696ad00041201603e060881ee98408b1c050b8c6903e18e73cafa900b40095a3673169c9c20bf1642e11f2ec0542e000011,
0x4c24360938956802c07c0c1100458e0285c6348a50c717104c1b03c2be975480c0243050ce9a3641054a8b5b550ac0eb05306c000c58896b6d6c003626d42260a80001f0301702802cd9cc5a726f42c85386a4a081018414,
0x1622008b1c050b8c6914a20431c513c63c83008c15103ccd156162144000d19c13a0a850481e03c000a50111100f0af8250b4975052061805449e0b86c4ea0510a200068ce0aa166e78c0f0b8000278512ba1440001f0f7,
0x15406e02006804ff5ff9d0000780f213c28aca45100001f03a060880500586380b07c3dc81261022434a52e363834a093895680d83621015e2e0512902be780f213c1bcca41b00001e62dbd3410d42e00003e1ee98486b89,
0x22420a52e31a48dcafa996960f07aaea4c82e471b676d468d580000cef18510fb1c65f91ba3700019c612ed01f0304402802c31d081f80143493090829474104bc614464d2e8002bf0414820900042061409295020868c7,
0x30ae115d0000ce03e060c2154ac1710d25745f9a5b601d0ac00000f818ae8af97239eae8000674c231c610aa696d807aa99094a41418ec244944a02ba15a315752ba000d9db419112ad415d0000ce03e0608805031c610aa,
0xd8bd9080e31d82bcf20b82a20799a2ac5641040f0002be1201285a4dc0f10104e59806d0100018e2a9e30c039f0455a23700019c610365da03e0740c1100a063a5d0d8ac0c5aba4c27400890829482571a371a48240000a,
0x404d2db004a2a23d541a512443008298b5740780000a01ed9cc8b847046fc82aa820a0003397e6c0d2c74237000780f21cf18a2e0000674123081b2ed01f03a06088050058638aa0224208694a5c6349013c646e3008c121,
0x19c07c0c18e5f91bb4b21052871bc620a000338932bed2c82a5b06c38c1b00009c5a47ab6050c52897a5862a6408280054896c5983600019c07c0e81824c0b0c21540d976a0903c9857100a1fa3490806c46e2e0af848,
0x1845a4e31ec3ae2cc5c8c060e9b80006781647c2a95601f03a0601605024c0f146412960050f74208d11b86c06c974000d2202af11b800020128a52834c24bc0531541200007c0c18e3085503620a792099cf19631575036,
0x1e02206141185034490151549892c8e521c0401c84b46a6a0d3a6e73ae2cb1aac560ac8f625b0fc27c429fc5580008c2a856400196b6909a0ec29ace5600000400f3165c4c2a56558000338c71842cc5cb07550000338c7,
0x2ceac80009201097463aa82ac5489ea5964c59d560001842a9310115c4c6c6d8cc4b2041371a9180a91538fb550000602a8180000338c201f02cab05523e9740440c18c4a95826255839576a35330974000af1f08d558000,
0x9a92c8f8558000a09381842a8d41a7014965310394dc4255e39d716330832a418096c4f86510a7f083000010974610aa5582d87c2b26380457131b1b6330b58104dc6a4c99875486a4000bc014054041562a41d54b214,
0x1a03c8a32e2022c81542741f041800028110b8d900004ba31cd4810294ab00b0935689ccab07527ac9d0a8bc574000d4810558058058f7442985fd2b4000961348f73520012e8c7010054491a92705055601064c418ab106,
0x200b1a94200407c2215740015425d18e03d5d337010ad139ab400093d5600a02012d30a7b02a1c50a33700003c0894a35202127a741f0ae80025d1842a8078d01da3c8a32e2022c813da7407eaa00025d1842a8832ba,
0x229a98d81007cd41adb9b7584dc83000004010e51d76b6000088c7184e99d49ca6a00014aa8a094cdc000c701eaa13da8b27a1153501064ca54492b20000fc25a6a5500012e80f20caa15a07557493d5600a5640412c106,
0x4580900000f3165c5ad37a0002481689f12026d6c09b0004dca41455989f44814800031c613a9736eb09bb6800031c610aa1b04996e2e759e248a084a52ad880025d18e308551061d247c8eae71a0cdc042a8564a2d42045,
0x758000638c215461cf48cb15a315753a80009ec2595e6b4d78a604d50ae08001064ba31c5500f6c49ec0601c07e12d452cf1a43414b0bc49e475bd02439c5edad35e37eda00100465a8b0002960ae579af04d0a6a3023824,
0x4b0340a32bb5c6404b03c617064d16000018598b03892c00003380f4f6031278c71540b44937a758fe8b33890780ad3ea8615a544a0329604528742c55403493e800750cb5fd00001e9ec060aa2bce09ad0d058a044e0b61,
0xc096c300000a01281e04e713034004040209654b0bc816001932951250100025d4583a48312215403cab12a49e029d41d73a6430e78cc582aec8427d0004192e8c715403d1615623e4a927a7b0142d93ea610224208694a,
0x20c974389221d23b51601042a2f0303272ac9f4000c701ea552c12a0148411600020c9746380f4581c4910e91db02cab12a4fa93c050604b08502e2160000285514a5829846909281a180c9a5b70285832860000a9106987,
0x1a0519738f5000021c095f050974638aa2ac47db001121a3d50103e1eed592c1661a0b187a8000cea652504e1eaa187a8000ce57c040c7154a0d30b6007c3f5012994943d5b000018e128a528a506559c080042c24c0b008,
0x5eabbc000675e4bb4000675e0a18000675de9f4000675da92800067494924000674929200006749091000067488900000674808fc0006747e8f0000674788d80006746c8d00006746880800216010974638c21549f47ab37,
0x6ecc30000676eac2c00067696c2400067618c1c00067616c1800067612c100006760ec080006760cc0400067608bfc00067604bf000067602bec000675febe4000675f8bd8000675f6bd4000675f2bc8000675ecbc000067,
0x66ea286800c5ce5053db22130f00000c71842a92ea16010cdc681465ceefc0006781419c000677f8df0000677f6dec00067780de40006777ede0000676f8ddc000676f6dd8000676f2dd4000676f0d80000676eed2c00067,
0x45c7383a97b3acd69af14c8220006380f4f6a2c6c13808ac993516781a0006380f0181293dc04271028003c01240b4040c71842a807ae759eb50061384f6ff0000c71842a8078d05ceb3ca080c4f6fec000c71842a807a40,
0x4e84052315e6b4d84a61504e29814611348c000041ce3ac5ec73b5a48c5412300077eff1e009201030807bfb8229ed45c0d1b01155926a4e804008b5b6d0c6c1f40d000efdfe0cc780021fd80f0380fc2582452c5ac2bb7a,
0x6b4de81681542c7583fa2e1fc43927a7922a6d1133bf00031c6100f77ef000440d5fe19c9c27b6f48f40e03f1ca9183d90745c15d301ce2f6d69b295025a9e530000010579ad36508e5413ca600000211e8e515e9ec2583f,
0x7e070062164c02a816ac977e57a0891549f0307f3ac45c1fdd600007eaa1a98d02c4bb60880001e8581689281ade9df9ce2f6efc000cc1a4bc91e9071ca9d20680005a85807b5a77e53138b5e368342062ed22aefc0000f,
0x21a8b94187f77e00007a7b038030552c977e0a818018822455540d047aac1768a52c47d97a2ae164bd00000f4f60700624f8180287f0d04b08b8a507f5070440004b01ed6a0891549f030050d04b0d78dfbbf00003d3d84b
]
private def c2_1 : List Nat := [
0x2985518730e000aa0af35709a10535c110005c4bd9ce81a00141a7307ceb0002164c02a807a7b0180701fbac77eb257a41122aaa06823d5da3948127481a1fe0a353824bd0001b433a78e0a00067417d571ce13504800012,
0x15403ca0938550a10088e52124397d3ac02a0b4492d419904606b5761c44c921d274462d2b2430142f07c0a71e05ac080395c256415b31668718d207e39e860c382b000040610aa2d2e75af89f0ca0acfe02b0009ad3a8f0,
0x5c4b240880c5081f8000150569817a14e2543085500f550a10088e52124398dae20165ad1a839199035871b433a44c922564867385e0a71e0b6d709590ca5a5afb801200644d9fc0320019a32f348194002605e853895216,
0x3aebd00038d71e9acaa26b00002cb138d71e5501826b056001300c2154bd09514e0561f808bac5c40646dc110320014227407e1f80002b4c0bd0a712a42c3081687e1b6aa00ca846ae04472c0d63633005a35032000610aa,
0x7cc709c2f219903c15a57368210e71d212a224000880500582f8841127f84200005c4180426905602c63a6b368674ee9b4000020afb866ba95c001ce0500580432f2fcd7478a495e8774590a70d47d92b9933ba000a68cb,
0x2264920a0cc61476c578f06340ac0014a112064040c71842a8eb32d3825c999b5d18a37865aea3680000c8084c02a89514e20ceb00890821a225902d4270224002602540640414e758528869080224184402e15436d3480b,
0x71e7042983047c8953e0740560004481902ccb44206a0d40000415f820d58da0000105c8c0309300000c5a7c3b62c8350f04361a800106032021d610d15403c170896440316484b07e528088934d20ad2b9b43162113e26b,
0x5c46883500015403d9100c592efc3a0004c00ac8a8890320b80b00815403c690d04bac2991180018efe0796639e41435000112064170160102a807906758c880890d2940301f84b5920ac682ed6143dc579803681a8b138d,
0x4b03dc7e9803ae73cbf1101d0d75783881f63d4000082e4301aeb8830000035260056454448191260b8140160101d07ab814b00296123720a5c86035d7101d0001d739e6908280011206417016010980610aa0d41d0a3320,
0x64e1a80007f0e29001580001e9800c81605c224159560fe8b80c80011206417016010980638c215403c159150d41d0690f564403141bbf81e420a516678c9608e1141d83dd4302b0000ac3a0d20d49808a8890320207ab81,
0x16589a9b3a030600000c71843d4769345fe3d4000c718403c449220f04bd7f8e955893c0800a52a8502e0f500019e058e9112000a714927a19e058e90e80006380f0100581402e1260ad172001b0538a493d44ea5422810,
0x6bc6fcdf8003a47384a86400017c321d20be0006100f30004028a2e00e1a11023d1ee3a50a1b40009a95600b1d246525180000064350c70e83d43f8c201e3b49a40c47a4443424a45c02c810125e441cc04146a704883800,
0x35259cdd00001e3d5d598b5706e8942ae22a93e0600a1dac513094a20e0000c8c701e1a83a0f50fe41cda11524493e0600a1fc391170074286fc321680600610622f12a62d5a86400003c3218b75678c4d06400004007b5a,
0x37e0006115e0540c00c1bf20e4883c12f450589252731d23b4a51a920e0000b02805c810df8002bc41c7f10e4c444474a024e866083800060578839bf2223a50100b2c4e3c8380018e6e876a4081c6fc000c718422495180,
0x42a640ee80037e5a8e08711d23b4ed810294ab13997a2d4000d4a200b876c002ed40425ce0800016408b135302c0b9c7a272d41c57916a0004883c1bf016589a981605c89cdf80025e1e0910c24948718d8e91da054a51a9,
0xc80646380f20e6fcb5111408774388672550300402805c24c0f2d506c3488380022231c078ed26819c0f12a0110310200018e03ceec042547f80401549e850c81dd00003d2c22c014059279fe000040a51686bc0200b261,
0xc00008386403231c079222228100f07106c224b512a124de927bfa0141818a01e0004449100f3747f92794a014984b500002c0a01720045c3601b0000321909120422231c078672550300402805c24c0f2d506c3480f000,
0x4c2c9cab0190000643201e112078000890e21e0e080b1ee4097901205a43579a611ca4653a31c1102240008938202c8382e21c9d0448005e689c341070003a4768600205295600802c0b939a27330224001a93b60547ba14,
0x49e030052c53e25280aa582d40012e8c715403c7692203c4a8ab0642d493c0a80a3e24180000802c0a0440933fc7e10486400102c0b0281267c96e8bc03c0000c81e4ba4190b0711d23b49100802c24d16010294854050bc,
0x3f05183200003297457066148418dd0c715403d3da4f2d40300e00a16c519629f13f04208694a2c0aedd43c62026b0c9b8961e780510de278544df95b67ad04a20c4276ad85100065ecd0d19bf000319b11ba0002a807a7b,
0x3231c610aa4ba2b85206403cad0630c15ce0780025d148198570c71842a8079562a4b9c0f0c125eae95901e0000652e8a40cc2b8638c2154418321562a4cdd73acf0110283200003297457066148418dd0a202c0a044064,
0x224638c201e288330f2368aa13d9060010305a0ba5fe2880000f144290549c10162251ea741ca224000a214870405889010058173c044e1b0448001122a807bfc0d83183207e4f6044062c51440000b02805c80032000,
0x3c1a81b074254454360a249e290050fe3e28b8b601900003c6386a06c30855074148ff1738f51821d0000a20ce4983a0000100d8360664800d80000f1121d00401605c1a9e007f18c8b83500011231c830c60e82a5fe074,
0x144a247a8003fe7c47e8a20000540d821480a2a058ed11200004a893e4018b6074000df057066148078050fd49e8b4558073e41a80012a22a1b1be0a403c0287ea4f45a2ac039f206c0012720f0b80780000f15430863819,
0x72ab01b00014401cf92001fc5a800006144a245100038202d1aa741ca580000660f07043f00b1ca439799060001a81b0d824c3d41b0001ea198338130ac915790a501ab747a8001ea2b8338210ac018ffa891ea00044806,
0x4ec454698f136d2ced80018c498608a927a418571b414a3953a2e3016039251ba0008d5228453680007a8110d409c19a7320c001312741f03d4002e25822d4350000d40d8630a91ea4f48316015c2880a81b042a28b50ed,
0x2505444095a4642040004b07e0303401946c0b4139ef668774c79486eacb86593c0ee3d073a254e478c942b62500019a00c37ecbdcb0e7334cb8ee800026004af36500200043aff0880b40a9663b61201285a45416800087,
0x28bd99169e3ec000fb20038d780e3000914578e54c45483da9602012c3028b2444a0000193748d84908705a0d85a0ba1f8bfc0984448a9289128b096a58a905a002204ed99a6ea7692393c146bd8518000328d816815,
0x31e0007d80a4c4044168bb7c8f85ef10904e055dcbbb77ade1e08f778a248438197b6f61ea3cf794400c79e33be4eca231a6586aca804e6fce64d21000001380f8424461380015e2cad5cc780078c38cf011c65edf8b2900,
0x5a21c51c0c1904a0ab06c03c0287ba62296964a31f74943489118f03e7740604a20028c0001903c3dc0f9e43c07088e1ec03e00008b9272c708ee80003e1090f22a414470189c24c807c0001110e0b4139a41c6e993209b,
0x2ca631a7aa130a4a00009210e054ae20a6784f0a2b29446120800000cc2900f00a49e9885590957828c0001906c6e8518ae0cc2900f00a16a93c3a0ab1907c80381c3ee51897a5951652cab2620e8000dd01906c8d80a827,
0x46e63c0f8fb17652c728920944a0803e57ccf9df43e97d458c12b756fed003591b2bc595a7aa130a094002723bea84a213b236c688d8002529c8efaa528877400011384e989e14565288c128250000651b0fb818cbcf215e,
0x1564247ba4a46e63c0f827772eeddeb78782f147d94b124f29e7bd47b0f6c801c2318e98a29283c646c0f8001f6578b434f54a6149400005a054f23756fec91a00540d6774800000328d80a82d10f031310ab2120787ba4a,
0x52c9380809262807c0007403228d1b40c02a3200f80a15e83d2286c03e0000c874147030643f91860d9310e5212438a5a4562afd8361467e8fcdf93f07da07c060257d607c002620220651b02d03c2edf23e17bc05443c0c,
0x5122edff2bb7fa2481b00015c19c0984448a295742dd01c4c5252d0222094000740320d80f8ae1682e87e2360ce21c4900102611122a4a222a2c2585a52c548409db334c2ced24713e07c000740320d80f9562a502c098bb,
0x39c42ceb1520eaa59250390964456802500019c7487404ea2545006036204002dc5ceb3c980740002240328906c19d6e2e7816248840b51e4984128000e807c630c11520940f80004a2240328906c19d7386616a7c412800,
0x940989f1d234145a9609627c000bb7fc084032897fa004490870ac1100982503e929791111a4a2e0684b6caa58019523a4738eb10b13e0000f82510204c108440ac2edff006512ff4438920027dd6a0fc81ad94019d2,
0x4a0004480651302c098bb7fca59fe810124c505a00004a07c0c89f0ce3a46f8d0808cdc080380941414b02208a320b58244f7035af35a2880085c3321365214b8043a64cc9e39213e000b3002736008000b834838cf68a3,
0x94141352cf6423606080052ca2c258b400050468294112a2c0627a59225c4f80002615c642cf644590448001122d00314128c4d144b7c1a00d96780c4f6a2c640360000641289f1683406dc0c6f830c6415260a2bc72a62,
0x7c8f85ef3db7b0f51e79a57960f9e38a70004b46d0c45d8310002565803687e00008a2f0643532d644c920394acb006d0c10004548fb7c2c05381b0000320941b0250000d88e9191825044fb7c06c0005a01308b01008038,
0x1ac194b1b8e0a80c53605400002c871094ea565573a217e42c801636a80c5c71000004159798c1c67a88000025a5313a8fc000c392192d1b4000871091ca0440f8190200e4a5b0e226490e90fc0142d9e10c448629d70803,
0x296eb16a82d1a09a9af0f81e09348011324835960065000064128361be4548c91f03e538a087e5500447290921ceb00a82705a21c49411772b5206bbb6aeef5bc0c114e9a9af00b0683e07824d1b43f080113248e8960154
]
private def c2_2 : List Nat := [
0x1a019608854000064129000fc045d601f0cb034328000320948007e022eb016b210189eca58c85282496a0d01cad5daf0f049a3f0f18650ca0003f8f21b49e81f04a4d24000001505a8b46d0001902ac0f87e0223948490e,
0xfe9888494b5789646812d000a51be02d12436990ad40fe030250d04f6a118a14b014964968000e23b4302ac2ce4a00037c5284003f0117580b4494115a83408d80004a0648f91922a0d86f8545284003f0117580b4492d4,
0x40af1686bc5140024f4b2988a593c0000940f8196f84b4388ed03c0287ea4f4b28b45585100e5a86613c2b6ce5a498532214d5192d0000280f93b69ece42f93c000614c89ce276001be12d49c9e8050fd03693d168ab,
0x660cb4718b92e081c2f8000205a4b1b8b2b60002a0250324b4a315627802927027124c50082ac28a5515d8d22b20000c93c0149380fc0d6bc3fcf4263298550000bc15e3fce70bf1649347f8001fc3e0578ff1f43897c0ff,
0x29c3d40882d6282edf23e17bcf6dec3d479ef287d94b55007c2f985356748eb32d27ea044f0b93c27946285f00038cd21ec1720002a159282094952ac0206a4493141f6028d402d29c3d4a581f69e7acf305f2e22789fa13,
0x79ef282fc112bc59438a8146a115498472a09d42a0002b25042a025254ab01c94e1ea424081a9124c50052bc3503940f85f2b68d46613b81ad3c2f8002b2150a0825254ab0081a91246a013815772eeddeb78782f1443819,
0x13c0002a02503217c9512d2ac4f00524e6282482f800352180438920fec507a8f7022c6c2f80004a0642a15929c4a8a0aa85583d4080111ca52cd486002a09c16887124ee58a1a87762eddebe46f0f85e0bde78af6dec3d4,
0x25a5583b80a4c493ca58770000949512d2ac0402f85403e06527027124aec680d281852d310af13c579a63611ce1dc7a0b917064cf49ec3ce5003b80002a040b4929430838c98b9000094969564c407e068ff6c27a0f313f,
0x8d8c60fb6ea3ec0008704e0545406b1667f12888a1f6001561061ea34072a3646a21c05a4a1ea000a712a20cab06d8b9000150128100be1dc5c94e1b64183b8000ee0402f85404a4b4ab1061ea340a5c0c1720001292a,
0x1724b4ab0198188d8640fb4c4278578f82bcd31b08f44e2a7023847000066060fb46c07c728b21c4d9ce718f348578059626d4d31388f41f6000bdb4c1c439d318e2001030640c31565c5a60b269e98d280f81e8311388b2,
0x1be3a48a91f0ca46c328000a80940c8771724b4ab0f508e2780526249e17c848ab1f68dc2380049c09c492bb13c0012ca621da0454a06a0be0000c8540ee0945c92d2ac3d4690471a017d2c954014515270470000942a077,
0x10eee57131b77602c1f0441eeef4b5be46f0041f0bc27bc695edbd47b011c0001f0320942a04722a0d8748df0ca5383f011212eb00a82705a21c493b95c4c6ddd8db016ef5544112d6de206b5718229c1280008e06412836,
0x5608d843a4a0161111aaff1ca0d8ab2620ca0002392f0f01511b0874941107baff03c0d80f00024c4f49c0470a81e0329b41ca9d005a4a40421c2380008e1501b0b920c0406d8600ca000749280a80003f0117580541382d,
0x11c0f2940ca2780a8870ee29c222e71a02d1540c84f61940021c0f61f98d9a214e0013d00c07c1293da69156340792c67586884f00002a0b4438774381fc3f31b3441dc0000b07cc84ab11f1ea9d02594b4f61dc0037c,
0x2ac1fc6d0c10000641281e82211d3d8c85162ac0f87e1ca4248714b5589a81b0df1f1035af3571e09347e1e31727593a8bf1ac4916003600043c85afe172000168150ca0782383e1eec848e94655883d5407b4f61f8a5877,
0x5164552700a16a3f41b13c2ac1fd168650003c868284022439712ca28c0d80001904a11c0f03646c2780f0000320943281e08e0b41b00c550c84a30360000641286503c11d3d8ab190a2c6087e06c438a337c5943401b000,
0x3211c3282d018c842590103e134aa40d23e475af0b4190d68a61443dc2780015e6bc13542a7c2981340001904a11c0f1220ca21d4a1014f62ac640365163048aa84296550af35e6ae1341b0005288d93d00c0369ec558c8,
0x3035b0b653920900002503c4880c8470ca0b4063210960fc0e29420207c4f156168090098bc19000a06a596b4d788e94c2882e0efb321365214b80465a329460f01469a13c8fa00400072a3a33a44c518a30000940f122,
0x1a0519628110484542f8b6178b8c5589b2bcd85ad14c2a0a701200006c0300c82508e078912940043c8682c502219416b2128c4040fc0d6c268ce72721360001b00c0320942381e244a50010f21a0b140886520207d67813,
0x3c488ab1521680086427b0820000c82508e091be01e2441948081f508008a300122a9881b0af1c40d8000875fe0040080050812c1f95e4c42bda60b21e8a7d3884106c0000c82508e0789106505aa501b00c096c84010f2,
0x6c0002081904a11c0f1220ca57800b6106c0040001904a11c1237c09a5180f1220ca10400915818404a58fb0020001201904a11c0f1220cadf02080122b0300104d50852c26800002519c10b41900040001904a11c1237c,
0x508008a303623ebfc2681348cd94018020000900c82508edf02081e244a10011460ca21c1b11f5fe07c8080181ad84618c860ad942d150006ccd9698c09a0002082503c4894204b0020900c8470ca4040fa6215e388591ce,
0x60cb142a7c27e0780000a2767a1c39eb29800c000190020211b02e0504d0681464f4b28b20020000641284703c4041237c082004010e547a320a5a4522a5507d9460020000f82503c4040c84724419400c0d082091be087,
0x3e000010190020211b01603e1fc1224e42a6400f8002ac4648a9000480000080803e4648abac03e000010011260b8140160100652700a1ee9cd1bb1542a4bc3627a01800cb281e59c0a81da854f85409fb2c03e0002c853,
0x76a153e15027ecb0018000e23a50a8360000640080846c24c4402802cba0683270480285db370f03a50a8250000640080846c93874a944f4cdc0dbfe00cff41200000224c0401900407d9392f5289e99b81b176ff8033fd,
0x322094000d028cb880f80003200404236022320a581f04a079270031da3c8682940d400c000190020211b11f22a3a5d610003c0000c8010108d84982e050058050f706c9e80604a4d24550ab1546e1b03d8032ca0796702a,
0x50e10a60dd3d698cfb01803000005093050644d0b845803741500003200404236014059080750cc9e84982e04a4ed2d1eb108a8c150250002e47382a000030170282cae5012ace060a152d10f30aa8c128000542b12d2a3,
0x23e4759bae71a0060000b50320447e8bb7c8f85ef0010109e8253db7b0f507ba94036ee5de3be6f2f0de3bcb79e00c1700c6440291b0e51260a00b2100cc1d5d623703e0941501830a6ad4f8180000640080846c05908075,
0x1b63c9d6126254b744098d006000088011100a00401946c00d270ae1d237c0f2940483c8680025d004dadb646e85f8afc13004000018190020211b016014060388e942000c000bb16a00c0c8010108d8172944f403191018,
0x100609312a60019cc6818000eb10113d29c110812f9030000498080060606c3ac27a1d4a73370260842232744059c018001260b8140182704756a81800024c4402802c020fc075758498952dd1026340c0001260a004141,
0x178094000930500213080a1eeaf1398d8048000440160104bc9107827a8753999803c0004982802c0200c00303c0285d81f3e4af03a926758060000db1b0cddd614e03e000498084c25249e94e4b0cdc0801364e07800093,
0x2180c0000082e461da702a0000781201e0000080088802c020749112328080584443ac7015818000004440080223940101803c090749112328097719800400049808048524a70251b06a40831564e2f0120001260a15e2dd,
0x3a675ca010c090554ad2a70824940f00060ec907892554e120001d70200f80590d648104aab8c6d2588ce8c43ca1040000b2d0714eb38d3d62fcce913624104000f70880f80415f70cc25a726c1d81214803b00074ceb9cf,
0x43a7e0058f81b68081b1a92ce06000018002078950d804a0780001800224c0b00803c808388ed0c00418aa211f0078000010300788690800424c4402802c0200c80b0660f8220f7350aec080a91b6c55108bc0561c41503b,
0x20200f0026402218e00b4043301d84d2664958e83b000bf16f8f119e2a15204d0000040401e056bf16f8f11d02a15203b0000040413324a431a91e02be0ac00021176ff8033fd03c000008880500580401803c4bc91078,
0x60010011100200c93d270eb19031c210434548db0166a5010380943320783b05614ca895a60eb60788e8150a902980000214c211183d814c000086a4aa8b905300000800b200102218e00b40433099925056c7415800,
0x3a675c92940090a9caa85f00057dc30424d817c0014929c6a59b83803c168000010a6090840021100a0040595c6b08a080a352aec1c059000004042020a60908681812636c661a90200e02531581e028150302be109a9059,
0x1b0b756a81323a204128000020909312a1b00941200000214c120c6152094120000020200c05a0a60908690800424c440280321640583e1ee6a18e010282c545e02a0bed595897e2be74ca00480825681200007c0040c85f,
0x5aa434842f21980780c9726a41089284d74032cad23f1e2120b41c56681200009373ed7c4a884546120000330709a420800010078153371b60a80002103c0194481e00024c170285aab748e8131020a80009305c0a09312a,
0x1981042403e1ef03c2f9720a64948a04d4a832c150000020200ca764d83c4a6a3f0a6000008080480941402e1260601511f5aa36c2094e758434842f21983193484a81e1201815f084d4824000002021348100820a017093,
0x30020013201b610454bac21a2218e00b4043313484a81e0ac8403b1260b8140192e432da923f084678788a85b0568df9686bee004d08f12ab6c15800002090128180100784982e050064150c629c47dd62d52104346daf2,
0xf6094000190020200c23605005857066148938f91900480000080803c008440180480941513d270eb19031c210434548db016cdc20a024d247c6604a81e0ec15842554e38ad018000108cf1cf0840000082404a0a89e938
]
private def c2_3 : List Nat := [
0x66e06c2504e39e5f871a5b7101d4ab22d0540000c8010100611b0021a007874a7a66e0f8251154d2094000190020200c23603c0081702804a3a53d00c58cb287911f66e008000180040044982802c0200ca4e014b095e1f2,
0x2e4d64c60ad1963150829d0e2a501d8000020200c01904a93805236004340120160541c41b2100200ace797e6b2d74e002a0000400c8010100611b0021a057cb4b5d0560000080803006412a4e1fa3dd1b0021a00900f27a,
0x100580c2360480086802549c0286603b0541c41b2100200ace797e6b2d74e0001000064008080308d8010cc0760a812a4e1fa3401201e4f4cdd5001b0945f9aeb5929aac43a95645a0a8000010100600c82549c0291b016,
0x305f8afaa41e24dc0c94d2aac1c0c000020065a29762dada80c8000225a0e29f07304d80c8000161040f35224a67826aa425c3c51f8180000b80794a64400c01800002068748ed07a4a0d48160200d9108f80040000c801,
0x9e8000180005c0580101e002cdc2a8430c889c208a419802c1f8f84d20402505042b03c01b2103e4200c1726a4494cf04d25c1c11fa0d1e200c0001e002cdc2a864086058172270169a42505064207c8414e44c1060783f,
0x9e0dc0180203ca11650110122add6322086498a08740320000180203c00410075514cdc0601b06e13dfda845160184f90e190a243a32208e0600000203c0041402e006081453370180dc27aca0060001702802c00401837,
0x7c41c0902e0a29a91d8495920080001e0020080181866e10d540190fceb0d10020000042185529c4013d98a0320000180203c0047901821c1f942043018a280c00000213c0c00203c0640601c07ea291384303000079001,
0x20602a8435e4704b02a80ee53807a7b0300000180212421c138080022d0098c85f2bfc9c27b018aa1678320300000109205a09c0a80106e12427ac93feb501f0205daff09337c0060000081e0049002a84304070405833,
0x21c89c139ff476040520f7124d10b81775621e98baaa22807c00011030008439c672ce989b81a00000c010080020f42a01800000843815010004018180340f4c00100a28803000b08846483aff23e00c0000300424816808,
0x1483311d8117c8f08083e134af79ea3db7b007dc31c672c4dd728de04a09042a761ae794f098b288a8c0c8005540906b82400002c010082f6675a9825000794c5b67048000008550400081681544c02c0c008006aa00c87e,
0x24c9ec098000300084908702a0215401916804c228c84d49ec0840408e4e09e9ba14e1f81f0f76a0da00d004394ac49991c62e06400002010aa00c41100609c0abb9776ef5bc08705a0042a820032898ff87e0160f8220f7,
0x26000010031d0430882f60100002503e036a80e784e0060002503e03675d5884e004000008020100541382d12400c0c01306e13cffac95a8080063fb516224238010000600109204e020008190860c85a013190b3d6e00c,
0x11407c0002d124b500d0000ac0796a0920320000d8067721281f08716a3089801e778ff5f23be006de5f0bc47bcf25edbcd7b0f45ea8180003f6003ff006000018022184415c802000c017d05702a000032891501ac599f4,
0x3e37d6081f0000041f0185c42700c81b00c069fe8030945fdb9b702aa5694caea114080000010220617110921c2716a8ab018c88a081b07c0640301a7fa00cff8140723957d0860940298a8df0045fdb9b702aa5694ca9d,
0x1da7fd8a8071788b99394e0480016a10801a394872d55f40e45581f5921c4748ed3fec540380a1788b960b2729c07c0001b03e7fc3a81f0000040d8060220601f10e2123957109c10cb557d019034ff4019ff02808038802,
0x4ab541c8a55f43a476ac162a64012000048b508410201a1447f0255da4458a86a268094002d4204034120511fc0957691162aaf0a48a51560543f9ff4205b0120001fc144748ed62a094002d401ab541c8a5156be8388e9,
0x1be3d976802000031630ab0724200c2e201ab058a94104ee61ca14c2a04fd96027000594db1ab3cc09c00001048b240d9ff0b60516a10803e031630200042ac52839030b8806afa64437ca0ac162a640128005a842006824,
0x60aba0048395b81d0068ed64e094000010c2499138200002a8610c75d407c00057190c280a8005a8034122c901806cff8020ea1fc0a8a55a0b282b802000004122c90367fc0a05b01807d6a108204b181000204a15c7f027,
0x4430820b6088070b605001c109f21742b97f82200001813a890500000088610416cfc0070440197428917409cf88b50440001401602c0000088802c16c410863f0058000010b6208431f704e0005e0b615e498950d8,
0x2e0a417a0306600108a193ea370190002244690f82e0003a87725e05a0000f28e50e9f8a782b000fddfc3f90ae0a8003d57b2f61eb0c2042001e9c067aef6dec8090000041100910c2082d80e05001c10ae718c2e8d5007,
0x7f5658a109e000008470440dc0b85e0c41c81d89139a264472ef57e4482700003c0ac16a384888f0958480000040328904c0b00a1ff08e00101ad12401080000112c22d6a841000178311d10760006100e0640b81b800,
0x7bcf49ee009042f6e0384e7ad025ed04e000079f2006512ff401be17ff00a01bde772ef1df379788f25e73d2042f6c08405012034298470440386104809c150470830527342700058eb44278800a80000089112c22c01053,
0x11c20c149cd0c0000032890a611c110370b205c2f06239abd44c85f0000782a8595101d879a984b88888b05a0001c8750ee42e1640001e4709111e12b0aa0000f3e400ca25fe8037c2ee5de3be6f2f11e4bff80500de7405,
0xa611c1100e1844c00c3ee0221683005f0a20cc322c859a55c50ade3fa1f02f80004411c032890a61802c8640bc188e6af51321900002e3ea1900002a04411c032890a6181fa8c27e6fc46405f590b4ca78802ae8c02f800,
0xd21d932a771c2458938d939aa616c852054000330d11b28903380000ca25669f53f44783300003c8e122241256194003d07a8f7deebda7b0f59edbd17bc420320007caf99f3be87d2fa82700c7d6fb025006512ff40f003,
0x7b6085e880d7dafbdf885308e088328594fe0a8288670d21d932a771c2458938d939aa616c852054000330d11b28883380005416403289772ef1df379788f25e681e7c8ff401be17bcf6c10bd101a14c238227e6fd487067,
0x79af91f082209c1282f8643a0f79ed8217a2034150600ce05c2f06239aafc4c8f95de3841500000ca25009fa14219c0001e7c801944bfd006f85dcbbc77cde5e23c979a1382505f0c803df2be67cefa1f4bea018face83de,
0x57e2647caef0d8000191fd2341b0000c200ca25fe81e7fe00e0104e0be1654886b0300454407629e55d1806b00100c1586b0000402502d8060ac2f80003c9111e23425613800006512ff40f0030a611ddcbbc77cde5e23c9,
0x440386106b0c01b0381300300443bad359053cab8804601ac0002208e019448530c01643a0170bc188e6af51321dc001f53fa4683a000806f39ef3d27b60843800004411c032890a61800804a806150360170bc188391cd,
0xc803ce807e0c019c0b85e0c47355f8991f23857782a0001ec2ca914fe53c95a770fc0000f2444689049587b00012a01bce80af79e900980ef71eb4097b41e000006512ff40f0030a611df23e1772ef1df379788f25ffc02,
0x200881b8170bc188391cd5ea2641b80003c154240100961654727e05653c08a880d60002a81e0900b408a8e4fc53c95a7809000003289772ef1df379788ff40f3ff044f9001c02792f85e68470a60a81f8452061ac3c070,
0xc023c00001044019448590ee048198810c42115e88904c0b00a2001140000086007624444800224469788840000b83a2174223704080001c088032890a011c2986006e1516884f596044401205880dc0000651214029847,
0x13e2241302c0288004500058eb444009f0001780b80651211c2988939ab2c4c89e0000041f02200ca244781212a268300260580510009b0000048100b12225845adc5764546faf3134000fa84212a0001100651211c2984f,
0x7c43600c0514e0001100651211c298a319c298689cd06a16137a2b0a2290000065127d5009201460000781e02052816a8751c53c3b0f34aa8908b09b0000041510207c02c1101e00ca24070c20d60dc4509b02e2780910d,
0x812f681500000ca24238530c019c0b85e0c47356b89915200045006512ee5de3be6f2f11e402a07cf30813d104202dfe81e7fe089f206b01f0243289b7b70202ca8e14ef8423853148f78348230ec044e6a664f03e454000,
0x7fe00e013e47c2ee5de3be6f2f11e4870018f343205a0306882d0000201283c403184154158ea1dc94932a9a29e22800006512ee5de3be6f2f11e43fd03cffc113e47c40a81f102798f44453d61502a42810d14ef82043dd,
0x1081895e854000088032890a611c300337c8f8601bce80af782a00901a1f82f0620e47357e8990120000328905c7cc3f00003cf90032897fa00df0bb9778ef9bcbc4792ffe0108a0e00302d00f3a01f83200000ca25fe81e,
0x1c8750ee4a4a691212b114000150fe1f02f05b006512ee5de3be6f2f11fe81e7fe08801c0279211c298640661800488a15219c0685e0c47356c8990120002500c00ca249801802215169ac859a55c4500000ca242c87e,
0x14c7341a8584562cc000065127cc210420000782a8a80b212d4727e05653c08a881640000f0100a011c5400f2941945628e50e53cab8764662b4000721dc1f9120ce14c100e68ac0000782a88a51c9f81594f2560453c0a8,
0xca245607e1081895e87e00001944bb9778ef9bcbc47900241f3cc204f441081e0543f84d0f81782d9febff044f9056bdb16403c614090cb0202c8a751cf8423bde0222cc348230ec7353c10419c3855e8b2000088210ce,
0x5653c08a880900002707b3141080004a0201200789b0ca0a80002203c0194482a16c3e07f00907c4084d0b209e1f8300540842784f90d012000008260580510007e000088032890a011c3007e13c13c278000a011c30010,
0x1503d80c1fa2d40501e148a454c0571a21983300000ca247e85308e0281101e51c290348230ec735438ce1c20456207b0003f40501e0e43b8522980a80000f0100940a81f82d51c1200794a4fea1ca784f0000794727e
]
private def c2_4 : List Nat := [
0x4fe53d43a88344120000065123f4298471ee028110721d43b8faa2219c2981a9cd0cc000032891fa14c238f70441503d80c0cc1a43b2880229dc590ce06a7342a0005104388481116a02966ae423c51d5fa5e27252d2a8b2,
0x1ee3f42385309e2a43000d0ce05c2f06239aafc4c8e11f2bbc0480000ca24048fd0a611c7b80a0441082785407e114332911681a43b0231647346704f000019448fd0a611c7b80a04428c670a61a2735110351680002400f,
0x164085ca8e0be9f80794a136955438bd240458402015ea9bc8503a39a13c0001e05a9102fa3c01e9545e920224bd53c26f214130e68b900053c95a780be0000f3e40a0f86013c90f03082705f09e00011006512024050b5,
0x6f2f11fe81e7fe39457be4007009e4be10e00304da8817e1d879a984b88888b09b0000792204e29e03d3f8bf0000782ca444681388912b01e9544d80000ca25dcbbc77cde5e23fd03cffc048e515e0880804a0a011c2984f,
0xbe12d3f00f1850252ac0817a4808b0a75969e1378470a63cc1d2f539a4282780001213c4d90201601944bfd03cffc728af0441652205f47803c614094ab0209011214ebd53c0470a61f05ca330a22fc00006512ee5de3be,
0xc0164360a90ce0340b85e0c47355f8991f2bbc3600001c4c03b86c000088250500d802c810371520dc003e40a0f842540279300c3c40501c30a0306c33e1b000006512ff40f3ff0123945782209e26c0583e2042fd47048,
0x442a43b9890ee0000f006512ff5ffbb9778ef9bcbc406e089f2003804f25f08470a61c03000c0d8b204d8a90ce0340b85e0c47355f8991f2bbc3b06c0000389809b57ab796b9201360003e09d3fa26c0002200ca2429847,
0x21a1f84086012225845adc5768003fac5232b8d711890160004a89f102000110a913c0384787700040805be47c41dc868a77c1021ee8817ad025ed00b0001dc090330fc0880328901c30840862112af56f11a100b9840800,
0x2244ac07a55024000058f70123945781e0201280928e0900fc2f87b4fc8d0079164aa0400001e05a9111a04e2244ac07a55024000008091ca2bc11006512ee5de3be6f2ff40f3ff788f20278370d80f8813cc7a202c3b812,
0xca241100915e02c5a8f71fa11c298101521800686702e178311cd57e2647c8e15de0240000b1ee024728af0200480785407e115442911002d00800003c9111a04e22c4ac07a5501e0000800b1ee0245781e0cc9111a04e,
0x7c8ff5ffbc47900341f1027981ad473d118502410c087b629df0bde02217d2a92022cb2d378d101a00003289772ef1df379788ff40f3ff0caf900185a804f25f08c20e0030e827f016a613692b01a000798d1284b9005800,
0x4de3cc068000122941a0ab0ca0e4032890540b4068b51ee3f40900c4fe0dc0805f2560453b80c0000794c0d1284ba41b80005a0794701050e0453327822c048000801e655d14a5e22c0400006505a01944bb9778ef9bc81e,
0x2000177af1142030000091562941c83400ca25dcbbc77cde40f3e47fa1940600a16c2f07f3ff7881904d3c807c409e60a87a230a048210502b42cc087b6a3853be108ef780880d22c1192e0d13e6af43490439a02800278,
0x2201095916422af431004000004032890a611c0f2fb13a41031127610804179de3c4270431a72827348cb2629c020020132f8924020005a2b1d659570240000088e0521806c88660c778508110000044c9533bcb0c43060,
0x77cde5e23c97fa07801bff804f91f080a11a128b38788063081584e1d41c81900e000f8df13e403c25c06000774eec2e3b90100006140900c00003289772ef1df379788f25fe81e7fe00e013e47c21c02984701c3089800c,
0x79f237b512ff401be1772ef1df37901426046bff789009e480e0e0590098590543447982859a688a38185c80380001e53097136916054000688f35900a00001e4888d027116256628e8265424200098006f6a25dcbbc,
0x2659c1a28e11a2603f01606e688a527e19253c278ce39a16011a2906e00165ac424013c0001e51c0ad3b98a29e200aba3306e000750721dc8641a00011a2603f0161260792223409c45895846314848379cd1aa4115f813,
0x4da9dc7985a0000284680e6f6a25fe81e00614c098370cc2603f01651c2d03b069046a1ce69a21c233962054000029bda897fa07801853026128b383451c0dc8b12b4fc628a521250e1d81b80003c1280537b512ff401853,
0x7fa0780185301c04c1b8660a8590361a2050a61368b422c1183b0695887346a80e000150b200a11a039bda897fa078018530260dc330b51301f80b0930b41ad4c0b422c118349cd19c4115f86c00034479ae459a51c35800,
0x29e200aba33064000b385003c910071021ee6600509311a220170800f20dd7a9a2294481292c46303701700005c0c83a18a0a83650902e0008910f9350a80000f2442043dc400794cabd490037000028468980fc059bda89,
0xde1ec0031f43e2003b8002344d52e06c000079221021ee661f23de7c229e040064784aca7a652342118f8e50cc0000f24401c4081f198014260498880a059c170323445293f12b29ec7c9c9425eac609002e0000ad4398a,
0x2223610808f0001bc61147566558a92ff6d01d4bcb3c6886f44080001c4081f37b512ee5de3be6f23dde23c8798f441082e7b6079223fd7fe6600508d1301f80b0880cc434d10530d81dc890402464ad5ea521aa628e6a12,
0x786505c03c000005bda890142344c00e07c0792207b064434d104f1106603b82e2043dc3f0161269701d0dc28e9491598a0dec94ea84b102270502d55e4acc680361360006118a02c2044787f0eabfc4080011a220fc21d,
0x5ea8ac9c823478754c53250962944083c05c0000081613024c4689c140b55792b31a00d8528001846284c1982408ac4687e02c0f04787f0eabfc1e0001842f4119cd2400f87bb7b512accab1525cea99b40d83605e4fa218,
0x11a2603f0166f6a240f2440f60c8869a20a60b88b12b08c948c52120de200e684f1aa0b80001e488038cc00a1300b8401574560b80000a110038cc01e4882601f07b0646883bb7b5124342982e2042343f01609e26c5e920,
0xe0001c939b3880f00001e488ffdf2003804f251a04e7c248c612fd0f055c382653a00b80000a11a2603f0166f6a240f00e3303dc1f02e078a381910d34414c598760d208c279cd19c0380005906859c1e00001c0f87b80a,
0x5fa8f0ab94a4ca1c0000012ce141bda8903c0284c00e320381fe893772ef1df3797883e04408405c2688103e4882343f0165e2bdc2a1322ae1603783757a754e69d12941844e13d478875169222ac0f0dc17540c64cca1f4,
0x7a20843806c4b8f6d7884c0cc48c9590d5faaf46a9cd3c4778a09a72702819311929c4a83c0313726c94caa72e4084001b5398649578780000580f2907340c4b9030062000070e01f00284408403c910c80981261c09192b,
0x448af4e89d539a1844e13d43a8b50792222a5481e02e09a710e61794640b8001906f6a249987a40c64cca1f405c0000081e488ded44bb9778ef9bc80e320f11e43fd7fe3807c00a11a2603f0161262204202e07c4084d3cc,
0x28eb986a9cd3c4778a09a72702819311929c4a9cb878062134b31ac0f40c0fa1860e000178af728e198000010420792200e1c06407c00a11a2603f016110ded4484a0a059c190532105293f12b19253d78af728e4e42c120,
0x39a4ac708ce63eaf49c82e000038701901f0028468980fc2200f2440420b83d25c0cc4ad1e18a61a55d3287007c7401080022c4817b87a000005bda8921a14cd110803c910701901f00584c08d1101989584647862986957,
0x11a2603f0216f6a244400e3200b82c8701c2058581cd1f0079470b30461ec0025c1a23cd3290d3440a17316428eb2c38000042038c80f80142344c07e02c221bda8903c128281670a62b147032166420d114a0ec1a411a7e,
0x2ac0f0dc17540cea4c997e388950070006f60294488d130038c802105c1643d88107c5900c02a0d60280007b042038c802e0b20284c01e51c0c840800042038c802e0b202846b7b512434d10530f60f8b202a0501ec0000a,
0x232360a70780626e4d929954e5c80e800002ee0d110d03c910053ad75cebdd83b10360e0b394a76e14c2723c76c6607bbb225617c6494f76622046893130059da05463e1f9da81d0f24689a9d53a2c603089c27a87491321,
0x5c0000f244110234498160261f8cc0772464ad5fa3c1aa628e6a120de0840000101c1b0d110d2100792200a0363e05b0fe1c01dc3d0402464ad2e2f5478628550650a6af44689302c3543f1de3c47344e0a028269d6ab26,
0x422602880f05c660699122401dc29a384f0bd4038cd1004285c826058050f92c940a4640700021a4200f244042448902345ea6603ca2b0420000081d01c1b0d125c0980b846893042244208210000792226629e8f12a98a,
0x58050f92c940a464070005ee8ac728800ee9e04406c0000740f2444ca53c4023c4246281080003c9107c0fe1c01e93294f2ae8f18698a03a0008680e1ee6400784e0262a82980e000004071a221a4200f24401406c3601d,
0xf6730bcb074143b0bf2540d800026ba92661ec001c4378ea4360001ee3f4c800f09c04c5505306e0000080e03c9100501b03a0848911a17a4811a19820434c3609800a43828a384de9e01baf50a61dc6684c21401ce6826,
0x62134b313306007cc3031000004868531fc2343f0161c02d87c3b83444201b80e03c910053ad75cebdd83b103659ca53b709c9f9db3b2256324a7bb30eebdc333b4272161123b53a27543089c27a874913212ac5481e06c,
0x1387c0e0062154188000aa194c50550002a86984e09c000008fe11a1f80b0931f0079220e00f42d8d110d2100dc0700a03614c3625c0cc4ac2323c314c34ab9475cc354e69de3c42705014134eb55931191b05383c397,
0x6d0c983a97927a198908c00d83b08e2f640c698330000a6b31501940d80008685321019906b1734c1980010d0a6421c3197170af8d30660000c48684e0a604ccc0931106888403703c910958772725097a920630970b3865,
0x41ae183d8000ca8f0a50c23140c48684e0a604ccc09811a1f80b0883444201b80e03c9100501b4b88483788004613ce69d51aa1dca3af564a12c5286611e1fc3aaff0d80004006f0467548685339a52861108566558a92ff
]
private def c2_5 : List Nat := [
0x1300580987e3301951e18a1841b05e916240b2d7aa2b64a1f01184b3aa2943a88f0cc1ec098000fe1d57f8750001f05e8233aa434299cd240b2c8b14a184421599562a4b9d7fb6854c1d4d81791b01ecd319457c1ec000b8,
0x204335122f50440e8851cd53c0b01eaad01c0000084e06e0380f24401406c8410d34414c1881301e120171980962f48b1200aa9bd3c2cb5ea3341d10a0447354f02c07aab409800062434270532100dc0701e4880280d88d,
0x1e0d03a16719c2992e0f74da100919cd3a22440980001c3b8390ea2100787c1904b80e0b394a0a89489192b1b2b78078000020280d81e4880dc0704e0260c815a8703a0844c0050a2628a78802ae2f48b00f02414d20998,
0x3603d471a2210038381672949f8958c90ee4e4a12bd448338119cd026000009a201c3a8390ee02603c1a2662ce0e4288e64b8088fa87e1ee29936840246734e889101e0005b00f01e0000080e1dc1c87508811a2600b07e,
0x310c081700003ca41692a010a084000b63203e00f00a03603d471a20702a869a7e0544aca107703a0007f08d0fc0587c01e01406c07a8e21a038298131c22c08b12039a8ac11813000434298fe11a1f80b0b63203e00f00a,
0x3603d471a221a420070f83203f80e8530261202f84b4fc034c50c22944592e0d157ab2c82147042098160140048b8100130000042301e3c4778a09a72702185011964c734a712a0f00b9482d2042240108002cc13418133,
0x2720a80000121a421793480c21340000102c2604980a0365495482e06261031ba406e001aab583620c40000103c5e0ba16f51e0c00034669471c17000130234348a612a084000e619c13c100000461611581d0000040f00a,
0x53c08c2c0951a2a887693409a5499004603a0a8cc0b54da928b383105c610be8635b40800001e01406c0700f0260848685302c6894708d0402603f1cd04625468aa20b0a787684d2a44d04401d3300a8b394a4fc53c1bba7,
0x1a0280000e01406c0f1a201ea38098200900fc2585f01a9f88b18a4aa03c0001e01406c07a8e3440384408d0400e0550d34fc4aca7a6d1a2509730200000044c08d0fc0584981303c0280d80f51c6888680e0a6080109cd,
0x65404c0000f01c028750133209944c07229e55d29233314058000011302343f01601c028770721d403c1a1f52ce3385325c1ee1682012339a7444881300003c0700a03607947032056a1c4c10e0a23f8c514f0909541f916,
0x1e028750721dc04c0b0f83203f85e25c4ca59c4518a53453caba330140000080e0143b8390ea01e0d0b38390a29701107e3ea3dc670a60b4100919cd3a22440b00001c028770721d4220498131f06405e25c2ce15091816,
0x6888680f0145b02e8ea0e4998a79574aa8c0c5013000028b637b512ff43401c0dc1740f2910901281f003084039441a221c0602d1162569953f99015652c35a5e01e0003705d038a44b608029e55d3fa303140380000e,
0x4e0280002001e0282e86802c3b8390ea2d80b4b38591ee3f51112b4aa628a5a304cc55c1080001e0282e86802c3b83701e530a68b38200006880780a0ba1a00b0ee0e43a8b60131f06402fa17422528098000aa108cc016,
0x1e000050970b85e8069670722d0522173304591100d0000284b85c2f49788b12001a8a4cc00d0000780505d2d81b83437b51203c0b0ea0e43b8100130423e0c80fe42e994321f30a059c7314f13429823a6f4a4100611cd,
0x6400505c01e85c0780011825c2985c08e21c138e1160458e681d026000d100a2f43e02f9900b859ca526f4224580780001425c460870b803c068d13f4804a380d000028460970a61702388704e5e83b069046998e68e1,
0x1007341d020054000050972f4998a79574aac18c50210000284b85c2f4458902293309bd15851040000d100a118170068f83203f8098163e603c68816000028460970a61702388704e248bd0760d208d3c1cd19c4115e816,
0x98734168003440284b97a05607007288056000d100a11825c2985c08e21c138922f4058150211f06407005f4709042318a4221bce68d5208af4158000142304b8530b811c438271245e85e916240bbd7a99807c9e0852cb,
0x1dc03d3314f2ae9551818a01e000159a20142304b8530b811c438271245e80b02d0423e0c80e00be8e1208402466295ea111aa1bce6816000058159a20142304b8530b811c438271245e8890bd240bbd7a9980f29e01010a,
0x1604589001339a66011a290260000508c12e14c2e04710e09c4917a3440ac0b06801e0b4108f832017d1c24108048cc52bd422354379cd01e000078160d00ac050972f4448902ef47066016800056688050970b85e875072,
0x19cb1d619641640340000f0140348701305625c2e17a02c2900b0000142304397a1560e52aa5e0160ac0000a01a4380988c12e14c2e04710e09cbd0d433028c670d114c978e696708c8880b00011825c2985c08e21c138e1,
0x204388c77ade1e11a57a859c4bbe47c2f79edbd80a6170238271245488fae24dc36c0b10578c300040000b825c2395c2c25b90c38903e4700b00001e028460970a61702388704e5e80690e0260ac0b0720ec1a4119cd,
0x28bd00e4cc1712f1672968892a92b02c000050970b85e8a79574aa8c0c500e0000040e00f0142304b8530b811c438271245e8750e11604589000e53c73500a29510344cc0f707c11137aa21da4d17f8085e4d1c30808,
0xb811c4382719c298e681f0003f87c04603a0740000f0142304b8530b811c438272f40340e01f0e41d83482339a3846702b5862c80680001a0700780a0b85e80402b01c9988701f4bc058b38f742e07c0008c10e3b83581f,
0x3300e91c1cd1ca4293c00d00003c0508c12e14c2e04710e09c069900101d83482339a07c70ac30100000500f01a04cc80f8118170bd0083e63440fa1708c59d378080003f8c808c0b804c0e81f5867cc400130002304b853,
0x142304b8530b811c490872f41146a1981460586e03a4aa30cc514b60c51d8f0d53c47789c0a028206993af21b0898099782de5cd2601d000d099f9bb0260000400a11825c2985c08e21c138922f42f48b120040bbd7aa01,
0x5eabbc3c9980548e0728130000040400a11825c2985c08e248bd00d0423948490e03a8e02312b4aa2ac618c831452c51b064bc354a39e23bc4e05014102606993af21b089cbc16f2e693006800002020068212123940700f,
0x3303500400d026084870e51000284605c10e09c4b8470461bcea80f1245e977b1e28e978b394b4aa4e4e8b160c22709e8bb4387dd0822e22abfc0eb5169a66410000002438849823085f56d01d000020050971245e88b120,
0x20050972f4458902385de66009800010028460970a61702388704e5e80686f046734098211ca424102382563548225557e2ac0680001003409821212028460970a61704382708e08c379cd1a80806a90457e08000001,
0x28e0580000101a07004068026084870d43300581000e21203c0508c12e14c2e04712421cbd0dc4aa628a5b0628ec786a9e23bc4e050141034bc98a8d844c0a9a8b4d3320800000110e170c196f67c0a80004c0b00e966820,
0x40400d0d004c1090901e028460970a61702389210e5e80701647011895a5531452d832114bc51c7bae41aa788ef1381405040d2f262a3611302a6a2d34cc80e0000343401301c03c0509711821c2e19802c08172201,
0x1a80586a90457e05800001330350070800142302e08704e25c238230de7540400d0d004c1090e0381b8078922f4bbd8f1474bc59ca5a552727458b0611384f45da1c3ee4899115603abfda8b4d1d62c4ce280524aac96016,
0x1fc3811c07a08c4ad2098a60c844ab86f5867346a8080000200508c12e14c2e04710e09cbd00d0d004c1090901c1bc119cd02c8e0958d52089555f8ab01a0000508c12e14c2e08704e11c070230de7340400d0d004c10909,
0x4024780700001a028460970a61704382708e7354f0081245e8688355449bc9a0ed2ce12d112910883217fb284fe4f89ca786766883fba501c0000400a2f40fc22a9101a0000508c12e14c2e04710e09cbd00f0100347c190,
0x1242304397a344439722c723c5916bacd2722ad3f8130000340508c12e14c2e08704e11ce6a9e010248bd0d106aa8937a782683b4b384b344394a5a914fe6359413974a524a901501e000580e11d40284b88c10e170071fa,
0x26028bd2380d00204385c4de59c28a224561108f30102a0000700a10e660069122349f409800010028460970a61702388704e5e8750e11607340707601e04d44164096b456598d0a4a68070001d43845800e0ec03c05097,
0x1b2734f10b76027786398d138280a0b06496a440caf21ca1a0258d806ca6910b102a60a9b1b662b070cbc23102a0000980e010028460970a61702388704e248bd2381ca9e00a8dc07454d832f518ec04850b739a0540000e,
0x40d8db31583865e118815000004460870b860cbe96f3f6080000080145e9b335c3860740001301c0200509712421cbd2381ca9e03e2fb5ea1108f27d02c0000081301c0200508c12e14c2e04710e09c4917a02a4487c835,
0x1185e97aacb24e5918327f31408c0009711821c2e1fa4024781080000204c070080142304b8530b811c438271245e80a8162243e41a8d939a7885bb013bc31cc689c1405058324b522065790e50d012c6c03653488588153,
0x534888b38130000200517a01c04c0a8bc1c092c0700000204c070080142304b8530b811c4397a042058890f90464797498d496a4466868096bad4d0c3262149701de24e270501e20325046c327442074100130000284b892,
0x58eb0cb21901640ac0b00001c020050971242304385c2f47e9009f328e2ecc80135bc97891927096955488c802a000050ce1a22980f8350261c83b00f01e0000700a0b85e809a6f2ce85d110f70260000400a0b85e822998,
0x1b80591c0e51c09992a953314c180b00001e0284399801a9f49a8160000380400a11825c2985c08e21c138922f403c0a8720ec1a4068163449993c2883202f0b204b57ab2d4d1040a47340780001e0543b07201c0284617a,
0x1425c4905c2f49546418a496c19088e51769997d953246a694884b0260000780e0100284917a02c04c06a384de394701674cc1f17db161760340000f01c020050922f411406a9a0f259d7db161760340000f01c0284b97a
]
private def c2_6 : List Nat := [
0xf8998d10e55c892c9c8c84aa0200000d01e0380400a1242317dabd17604c0001601e0380400a12e248bd00d1b2954098c831492d830e54cc1f0a9afb5342ecb3b1601a000078080145e85e0e04960580000d1b203c07008,
0x31f000c0000040a014000004500230000044b0200000041601d0000044e019000004488160000042d815000004430130000043080f0000041300e0000044100d0000044580a000028bd0871180200700f02c0340a813,
0x202f0420000201782f00002014829000004b7801000004ae8400000204703a000004be837000004c2035000020418320000204e831000004c102e0000205082d000004c182c000020c082b0000204c82a0000204a026,
0x9e0001d03208aa894f04909c0002e88d1262601107e08a058208080000200200400002008811000020080100000204f04d0000204484800002033846000020300450000201d83b000020198330000200b81700002031044,
0xa81487c04f09e0000f16c0dc1a1bda897fa1507e8050062682700701a04c0a9f11742b9828540005b1bda890d01b9148f70a61380380d026054f88ba15cc142a0004488ac288520000c86a10304413805016040af1568f6,
0x21a0800b00a43e890c48390961056520033eb715d87f232b882d0000400580505307034cc72222d88902884b4001056507133ebc82c0000741380981540a154000d41f040ccc02209c0280b020082af0028df1ecbb42a000,
0x15633505a0818cc4076b050ae1b9198580001500f04f05a154050160401600285a51234cc737b0825b08499f43e800c49315941c57c87f0b62d96104f0003d88ca4a0b60002c0051fa1402d16c0d08884d05a000160028fd,
0x6f60880d96c566c8c7e805082d211990933e1c461af90feb8c9a1196281600001e0a63f40285a2d81a1bd89a7fa00c2d0000a60147e82002c029a423302a2ac61ab3082424cfadc5761fc8cae30b40001d04e04401c09815,
0xd017c0001e0121680d85a00014c028fd21a0800b00a0bab055d99f1c8be82f00004037c7b2f30ba000298051fa434100160141050010933eb715d87f58a46571ae23121680004f1b2078190580140581005a070a245518e,
0x5c6e44a082c000bcd7c92a0fee45719340960000b04133e42405020400078302f90feb0830ac60964c57186268ccfca19ad05894c1600003c5e000a487381cc310000144642dae33121840000a1be391610600001786685a,
0x3e3447505409e4586c85805a1540b0200be0e1448aa1a6639bd81b2d812c2082c21267c7e9905e41802c0000400580290e1fc181792ed33e12c2580046e3d8258000400580501e0828008499f0582d87005d62812c72071,
0xc4754ab82c1fa6417906009e0000b0e40febe43100002c12c2099f21202810200044acd91a330e23f461af90feb8c3093470a1740003a09c1541100d026054168ab31c820632e716a3090881b2d8c8d198050aa00004029,
0x1b23f91985d0003441481f0b013c1d0320441155100e03a1242a96c03811d650050aa0000a01d6901447f0340aa0000401e0520c82a04f1b21540501604017c1c28915434cc737b04412c0d96c0828003f10933e7441885d,
0x8eb2802864000800288fe068174000650c63441481f0b013c2a8d41566381c8cd0ba5b0370643fe1407e8590aa0000a81408a1940001d0461140381504e2d59c0ba15cc143200001a038228630003441481f0b013c29034,
0x3e1602780803c0c82d05d1a6050259d10820c49190321267d0f86216c6249886058416d6504f0003441481f0b013c1d0630ca82c2a82d40a04c0c82326850422a081b21906a18e072009120501fa5b02c855000174b601c,
0x42a894f01e09273417833130014870510ae0240dacb0702a99185507e8908b127654ca0cf855000b4d6414f0aa0001481f0101542984f1a86382f84f000078b60686f6a25fe8530bc00ccc0530000882a82002c02868829,
0x360fd658aa1a6c8ca11fd2620c19ab7101e1fd6e809000160180371a00d818000608bb46c0370007f4c48583ea0840481b03c08d0280f0e2bfd2511f060c559b19632a0dd380300002d87f1fd4060b42c00004413c708b0,
0x1d40c0048003e62d47e846060001bda895a60a0169203f47cc5a828000ded44acd4020141400004413c2c1f51c22c0140ea39a024178090000380a335050000278583ea154798221c22c14f0214062600290e0a215c04828,
0x5a0a80498e09e2c01092003cb457481b030434239cd3bc04c2a80031c2ac1b8300361b565ad121a01563a3329e0dc0018e1a80840f028596b44029164560dc0001e07c06dbda017fa00c1400009e024b606e038ded44828,
0x123341c98e1563504684f06e0a81682f0aa0c02e01b0dab44abac721043400b6b0b2778fc81406e0000c8230481640000d01c734ef0c903208d091e25e42d86d8d8442164b98014729092412c0020019fb433761640002f,
0xb4180311fd1a6b0898861594084000980961686982800013c048ab31c0d0b601c0603a81085503c0a165ad121a01563b2529e02400009072638558d409e0dc750ee068890c80fe17848d5e90833eb0d9514f2ae8cc1a000,
0x31cb715d8ba09e0001103931c04c1bae759e2d488922576854842c1048548120000442ac630ba4200dc0004f0120280b0200680842988c034024000d431c3342f0340000800b00a66a160fa82103c0a020a03126424cf82d,
0x741111701d3c41746c85504a000048721a21381103931c04c3181703e0782210833e16ca915673cb3c9105d0000243b0720d4e548885b0000881c98e03c13c912cf0aae41d19b30aa0000f0353969214da8f1de15400022,
0x304c0f89a209eca08f91115c459cbb050ae2f02a9ae3900d533835000e41d19b30aa000048721a2138098650a801d0e86302e07c0f02404a3f81280001205c0f81e0e4344270130ca15003a1d0c6090128bc32008855808,
0x4e060000051fa434048721a2138098650a801d0e82231c2ac3181703e0782205b0aa13ccf85d74213c0012224cb3d171560aa000048721a2138098650a801d0e82219a6383181703e078040760880942501b2c87fc138b5,
0x15cc140c0000121c86884e044638098070ca18c0b81f03c1501d04443a060169de07a10d89ae759e4805a930094c580c0000121c86884e0446382201804a0d42501b04e2d498316030000048721a21381118e21a13c0d818,
0x57a3f4058002c8060048760e41108419f260b0d4119057e2ac1cb9363002c058000300243b072596b1c8681f0000240b81f0300581a0530440a01d87e030000688090e418c3284e04401c0998e19a060b606e04e2d4f88ba,
0x240db95e8b503e0000c00908807c0d80b06ab5c1293004e02c0001b6f60f84b856006ff41a80003e06c0c0090ec05c220426e4b5c238231244c0ea81e3ee1d41280003e0600487602e1102100d01c734e89d51c24f405ad7,
0xe411166ad907e4c50e84d0000240b8420160a8168250360d4239cd3bc04c128000300243b072088b1c8401f04401c0681302a351b5b6c43a488128000121c80c07658e4348400b05a0a80b8440841354f1cd0da03968859,
0x9c489c884d00009544b7b036638110d315402439017084c8c270e153c7342481d07a1f9768511fc0d82780031c0e00c0090ec1c82204e59ab64989095ccb10a119062c67c270000300243b10e1fcb102700003203c0c009,
0x60048760e4110050160400d1b6ad62120b5642e6262134000090e405c210251a66381104d054a78e680e03a0501e87e2d401474aed04a00012a896f606cc70221540243b07202e1102104f00a1f8e69d13aa3842693d,
0xfcd206a0ab08889d172b724c0600000903a00964b772441247496a1a80e51080b0000240b8720301341296c6f6a240582a05a07c098273bc21c2381e21a0d44f8090001341296c6f6a240582a01205c2101f39a0d42381f,
0x57e448128000120982212339abbc2619844807c000094061117aad933e0600000906418c3284503a02cb601c0d0dec238a221a25c2b00506aff5be8031d266167aca58abdca70ab1b2ea8058000300142380b03602c0001d,
0x98ba4008bd03e0000484d1fc15c66839156bd48410233ebbd81912256c618321226a308402e409c000048cd15635186af724ebd57e99f09a000058180a23f81283108807cfea013ea624368bd5d2094000095ea408cfaef,
0x256bf56f19f04c0010184413eb648190933eb795e8802244697231f3120980000b59607db901d0460946a04e04c0c4221233bc148260250000240580e04a2346a0ab072334270260621109181f5e28057785231217036902,
0x5c8094000090160941f01b2c80d577847402108220170767357a80f0323e4cf9303ee8714101f1b0130558cd09ae4c2b92b60607c000095ea67c0c2bf1fc1300000b04a4347e85600a098128000120986a0ab19ac357b927,
0x33e4c181afd3ee871410802561447f0d85c8c198c18a26ae4c05800012dec1290d1fa25c2b0057fa00ccc1025ee1304fad10601e81280022448d5e84c00002565a01088bd48410233ebbd81afd224200288fe586c605a935,
0x156c880e00003a0f47490706c0000e8360ac0141a81f07a10d6781f0000742381b5921241e81f0a23f910836330bb41b00040089c6a01f0000240581f2d81b80e06804a0f81aaef08e8042104402e0ece6af501e0647c908,
0x5d26241e8000da1700582d0380a8179cd06c3341c8ab1a8234ef019046008210125a242090001024000211fd0b0624fa84617a1b57483600018c3284503a07cb601c6f611c5110d12e158028357fa00ccc03659eb156514e,
0x841703681207a00491a1f16c625092e9192004000090160b40e02a05e7341b0393bc064118023b03400090833ee78a98105c82d4008000160b40e02a05e7341b0cd0722ac6a08d3bc06411802084b78008010000245e884,
0x3eaba45e8120000240582a05e008e68420380b4008360940f80d8d419a1185a8870080040000e02807c010000120700582f05a0a8e684206c3506680108c0c04398917a078422d10020000582d0380a8179cd06c334558d4,
0x312c2090157586004000090021a03716c03802c1782d05411ce684208c0c0c48bd6100400000903802c1782d054008e68420024347e85606a0486a03919a07c082c343255c5b0bc610004000bd07ab440f8000847f42c189
]
private def c2_7 : List Nat := [
0x15cc14030000120a41d00102a04c068220047781683109abd47f0922040dc0f2ef5ce044610030000240582d038004b606e0d0ee5bd81021a1407e8970ac0d4063bc7faf75df0037fede4810a7789021e4006798f69e8bd6,
0x61a364008000020100580600601c01800012088668d40940f80d82716a21c02004000004030020260a81682f3bc02c0001302a0886a00700c8746680d09a15c7f0250481b4038000443340a81301a01cb606e04e2d4f88ba,
0x5bac98cf806000024c716a512decb601b1540fc021f8312c3074ad0642b18a700400040c1fa896f606cc70aa0324656eb2158c5380200001234c553065de36401800012004110d41563340300b00800c868fd0ac014132f7,
0x1d2a25bd96c0fc3f82b85121c2a82194e442b189880b00e10006199632e290d07d00e000049d93b8d809d00c000024df19b6ec02c0025f5366bc03800512decb618e0fc15c2881d2d406c4601e1540e00c91964250510843,
0x1540c81d02901018c3284503a1f8b510e0a215c7f00305a010031f840a6242230c6029f4749202ae4ad908075a04c56e92644202c0602e080e0d959d417c00c0025f5369c08b80c000024699894fa2300f3012566380e96a,
0x167340701d0281f8870571fc0100336f312c049015758800c00009512decb608c03c638210583fa7d4c48bd60202c00009512decb618e1a62a9832ef03049c958575eab80cf80700002400a896f65b00d98e0442300f0d3,
0x80000480131ca25bd96c0060141987e0441150183b0841104601e5b267d7d8803aa4f48181939a3f40d8aa2341e966ab37225581e1663346dc5c2fc3400ace225400800004801512decb618e0442300f00300e0a81682f,
0x60141987e0441150183b0841104601e5b267d7d8803aa4f48181901e48913a1d2ac624d52ff1d20180000900263944b7b2d800c028330fc08822a030761082208c03cb64cfafb1007549e8fd0362a81c00462c5089ab91,
0x40b004000004050030000054498e6f6088b600300a1f8198450080a8169cd01600400009002638112896f65b0018050fc1144601e1a680c222d921267d7d88000c011730b6312b113e9160080000480131ca25bd96c,
0x43e48c040000020240380500c00c020320520200508c0501f8e881e08267d000623aa4f8241092062a81c3064568cc7e923186acd71934232c500580000a00c020060021680d00a000018110070000041a00600000410005,
0x214c008000100080100000e0100080604205c1d802004000030010fc008258d30040000280300801c0480100c0c8148080140e14488c15434dbd81e05006c2087e40040ccf8483a2188189d527c02ca99576022d4c482c,
0x1004014018040340040000111800800002
]
private def chunks_2 : List Nat := List.flatten [c2_0, c2_1, c2_2, c2_3, c2_4, c2_5, c2_6, c2_7]

private def c3_0 : List Nat := [
0x20d836000010cc33000020c431000010b82e000020b42d000010a82a000020a4290000109826000020902400001084210000208020000010741d000020701c00001060180000205c170000105014,
0x51b86e000041b06c000031a469000041545500004148520000313c4f0000412c4b00003120480000211c4700001110440000210c430000110040000020fc3f000010f03c000020ec3b000010e038,
0x326c9b000042689a0000325c97000042549500003248920000424090000032348d000042308c000042208800003214850000421084000061e87a000051dc77000061d876000051cc73000061c471,
0x6368da00005358d600006350d400005344d10000633ccf00005330cc0000632ccb00005320c80000631cc700005310c4000062dcb7000062ccb3000062a4a900005298a600006284a1000042789e,
0x44e53700003011384d400011374cc00011354ac00011334a4000192b49800014064a51c000044991b0000247002000010091b004000091a468000040246519000024611800002459160000245515,
0xc055100313c370ec48c413c0013f3d0180001406558050000655550000050195453c00014065494e000065454100005019504ec000194f4e80001406539390000650404000030113b00c0000c044e938,
0x3523ba3cf740a4fc08005440613f09c1821cff3e074180b9553ce06834be55800019515484fc27060ab12c300a0873fcf81801c857e4bb161a95540054b0b5500054806c215200151c155200302c0c14,
0x7de871b155000060873fcf81d215cd748f3c2000019515484fc27060ab12c30c80873fcf8182150630103a2b05000470ecaf40a458ecd43de87c0c0001821cff3e074070b8092acf03cd9e9145816c0d,
0xec2e0aae4b6ede43f0b000060873fcf818214ef3b1f8c140011c3b0b82ab82e4b6d0f9d400545520184fc27060ab12c30c82150640f059d503001510189e0ec4fc27060b82a085ec71d55309027cc11,
0x320092af029166253b02000065455213f09c182ac4b0c32021cff3e0741821689bc0f3c4c0054552018470ec4fc27060ab12c30c802821cff3e01c09555c196c4a1345816e122c8a0916313530d00047,
0xcf81d0b809374edcf4ab3ce2bbf00d40a8fcf400018350873fcf807a6d8416079c233d00151548062784713f09c182ac4b0c32021cff3e01c85c37133b7029cdc51630d001515480613f09c182ac4b0c,
0x2784fc27060ab12c30c82340a0873fcf81d06007214ef3b2886a02737e6c22b0dcf5550a0801e582c34005440613f09c1821cff3e074182173db96f03cf3d000065455213f09c182ac4b0c2340a0873f,
0xab12c30c80873fcf81801c85024752a30267a73a2458d240067d8205b480009ed1b470a0801e582d18000195113f09c1956c2347000065455213f09c182ac4b0c23555b6080d1800545520187b13074,
0xc4b0c3208d0873fcf8071d04c1ef0d70027d1b4ac09c196ed816d029d70b00275c2d4f9d4003c302c0800545520189e11c4fc27060ab12c30c80873fcf81801c859ce8971458d2800545520184fc2706,
0xab12c30c80873fcf8070274a7065b0584d16c51163039d6231ab0d9d4005ee238904188c00545520184fc27060ab12c308d02821cff3e07407024671259137c8a9b30d001515480611c3b13f09c182a,
0x2340a0873fcf81d01c092006812a6d64c8b81c00019515484fc27060ab12c300a0873fcf818024b127e2e044d47fe2ac2dd3000060873fcf81d0602e74e07838bf2fc005455201955c2c470ec4fc2706,
0xc182ac4b0c320c5324b196b03001825e46a238987720e00006545525544713f09c182ac4b0c02821cff3e01c091a04a64d9e2520755800019512784fc270655556c2155001515480613f09c182ac4b0c,
0x873fcf8070270374ca7335918a80d3522e35c5a985d3001510184fc27060b82a0870b1e0d77adc674cbd74c0054552018470ec4fc27060ab12c30c80873fcf8077025a15c5a74f0b001515480613f09,
0x2d8b235231d1800018470ec21cff3e074070b834c0dc01044509e0cc2c0001821cff3e074180781506605c0c0001821cff3e0741801c090e4340ae0509c1567434001515480613f09c182ac4b0c3200a,
0x54951019d3d184fc2706c2d5611d55d25792782ac4b0c02821cff3e01c851a88e261a873050d2c0001821cff3e01c0908c280599ed2400545520195511c4fc27060ab12c30c8028091d4791c34996e45,
0x274c2288264556000065455213f09c182ac4b0c02821cff3e01c0911d55559d3c2f46d2579d2d822034ac0a75d334d2288264555000060873fcf81d215cc7449cd340001821cff3e07453141d1d3000,
0x37ce97ad0128d82675981ac9923c29269dd74c0001951549565e55513f09c182ac4b0c02821cff3e074070b809644a3831eb3c9846a09d21c9926a5474c00019515484fc27060ab12c300a0873fcf807,
0x5484fc27060ab12c300a0873fcf81d060850b8095597974c5a15dff815f8044f27ad0128d829386b2648f1b09a7755600006545525597913f09c182ac4b0c02821cff3e0741801c850b80974cb9815f8,
0x3be4999c0d55800545520195674c4fc27060ab12c30c8215849c87f60b0d265799d400545520184fc27060ab12c30c8236559687f74c005440613f09c1821cff3e074850a956719cc744f25580001951,
0x65455213f09c182ac4b0c02821cff3e01c091408a20991d1800544065544fc27060873fcf81d0b8092a8ef9240d3528e405082f6538d0f79d400544065595513f09c1821cff3e0740974e753c8aa,
0xc27060ab12c308d0873fcf81dd2a072649d9b6070015154806d284fc27060ab12c30c802821cff3e01c8502673736071a04a3a99381c00019515484fc27060ab12c300a0873fcf8070245120c8b64f4a,
0x545520184fc27060ab12c308d0873fcf81d9b0c8216553ca72449cc1e039c3607554095e57e34cb6366cc98a5b4340d2a24ad18000195113f09c1b46d35d31ab0dc340081d565e74655800545520184f,
0xb8ef8a28f1a2800544065544fc27060873fcf81d0b8093f10292a8f53b4d001515480613f09c182ac4b0c2343538cbb95b4c000060873fcf81d061d2818bbd2c0001821cff3e074180581b07e06d2800,
0x4b29098d4b4b000549510184fc2706d1b490ab12c30c82148d0873fcf81d9b2553ca720602e5d9629714b7b52ca2aca532f3b70f14b4ee7e9ed000065455213f09c182ac4b0c32021cff3e060855bd66,
0x52dfa0002e0a8210b03008dec7b400549510184fc2706d1b4a0ab12c308d0873fcf81d9b0c8216553ca72449cc5540a060070b80964f4bd242810f4ca26400db4d9b5993de4a3c0ff6eefa345ed2fd30,
0xc30c80873fcf81d2142e5bd03bfa913f4bf001515480613f09c182ac4b0c23421cff3e0742e2fd307e87d9bafd52d03c007d0011d57d726251d001515480613f09c182ac4b0c32021cff3e0742ea4263,
0x2142e0266c9543937cf2732721e112d1b4a7b5934b0e0d304696e89678b24342910cda8d8366edf740999d22fa3451d1f55e5d96248d719714b2feca5314883e916bc4e13800019515484fc27060ab12,
0xc4b0c320091387d3ecbf74c7f3c8aa986490344e000060873fcf81d0a9c6744f22fc00545520184e13f09c182ac4b0c32085085cc9c87f1f400545520184fc27060ab12c30c82340a0873fcf81d06007,
0x80103000065455213f09c182ac4b0c02821cff3e01c091f4bf32879365937cca81f400c360755a15108bf001510184ec360713f09c1821cff3e01e9ebe61b15ced33a121f400545520195513f09c182a,
0x8921ba24f04c000545520184fc27060ab12c30c8318ca2ca5b4b000c36075e57b5f8d348c00544063ed0113b0d81d5513f09c1821cff3e074180b8099d68e03460926921bc2210c7dd29795ec4d17cd3,
0xc182ac4b0c028098ba2a3515e0000654552c360713f09c182ac4b0c32021cff3e060858921b3b4f0a254b0000654552c360713f09c182ac4b0c3200a0873fcf81801c850246f08923d29ed64f4c4b0bf,
0x404fb40cf24313052d5e2c4b958a4410cda8d0366e81e48cbfd2842329ae40c00019515484e578b92c44fc27060ab12c300a0873fcf807024cf352340fdba079232ff4a108ca6b962000065455213f09,
0xbb2084c5630000654552138b92c70d81c4fc27060ab12c308d4b0e784ad837562000065455213f09c182ac4b0c02821cff3e01c0964dae6a4af48c00019515484e13f09c182ac4b0c02821cff3e01c09,
0x864634428248c005455201b0d81c4fc27060ab12c308d0873fcf81dd1c7920212161639b563000065455213f09c182ac4b0c3208db66e25bd6f000065455213f09c182ac4b0c32021cff3e0741858163,
0x3068e0346092692088432fc7d1e4d9d29f35ecce1f4001392328d3048c0040c4e3c90c48ca34c15e000065455213f09c182ac4b0c236830454b13b0d81c0a0255e938b12e49a8d03f3de44589235bd63,
0xc27060ab12c30c823421cff3e07418215ed0d43aa26fcd35230000654552c360713f09c182ac4b0c028092fcca3657e8c5ed2d4005440640c4ec36075544fc27060873fcf81d0b82a0255e9d54b48cb5,
0xcff3e0742e8368f1e4801359f588005440613b0d81c4fc27060873fcf81d0b8d944d108568f2f4ed8495e0000654552c360713f09c182ac4b0c23421cff3e0742e866d844d102020d4c000019515484f
]
private def c3_1 : List Nat := [
0xc182ac4b0c236833441113b0d81c0a0873fcf8070253057962118ea3cd7eb5c222e64e6749a5bda958d620015154806c360713f09c182ac4b0c23421cff3e074095890510a6d5f8a408abf5880001821,
0x3759fa274d2ad63001515480613f09c182ac4b0c3200a0873fcf8072140964dae2aca49cd6f001515480613f09c182ac4b0c3200a0873fcf81801c853cce09ce892f858a79ae10d63000065455213f09,
0x130ef3fa833456286d635bced162621f400019515484ec360713f09c182ac4b0c3200a0873fcf81801c85a2621c08b92f4436b16f000065455258c4fc27060ab12c30c80873fcf81801c85a78435bd2c,
0xb8097aca3420bd7fe05044e98b96200151019031384fc27060873fcf8180b82a0247d52deb3ecfe28cbd7fc1193a341b0367d54b0004e3ca7540c005455201b0d81c4fc27060ab12c30c8235031f474,
0x1e30d81d553200a0873fcf8070262e93a343a4363de491316396e19a585b5bc005455201b0d81c4fc27060ab12c30c848f135f9793b4b698963000065455240c4e13f09c182ac4b0c02821cff3e07418,
0x74daf9ce623c16f0000654552c360713f09c182ac4b0c02ad7878dd74c00c36072d8c2855af0015154806c360713f09c182ac4b0c3225b866173097600151548061fc4fc27060ab12c308da0cd104427,
0x48c0054552018781fc4e13f09c182ac4b0c3208d02821cff3e06007216830456f2e4bd15d766b043c0a73a25af376d75bc00545520187f13f09c182ac4b0c236833441109c78138c82156f28d7658ce9,
0xa8fe43d122fe8e1e4d9182007cced0d57b180005455201903c36075544fc27060ab12c30c80873fcf81d0b80952d621fc7809d6f3f90f44a8e036920fc4348e5b85ca42fa3b48c00c360748d795ecce,
0xa8097ad0128d082f5ff0464e8d06c0d9f52d400019515492340c4ec360713f09c182ac4b0c234095887f09c60a0d30044d1578b55f8a37b6bf18000544065882748f0d81c4fc27060873fcf81d0602e,
0x58e5b40d7e5e4b62d40001821cff3e01c09d29eda5103001510186013f09c1821cff3e01f3d1f74a109bb2d400c36075f9793647d000b5180600007d18078180005440640c4e13f09c1821cff3e0602e,
0x848b50015154806c360713f09c182ac4b0c3200a214095f9791f52c2d8d39ce5b8acab40c00545520184e2f4a309c781ff0d81d5513f09c182ac4b0c3200a024113462e93a343a49a0d83f3de49130b5,
0xcf81801c850274a7b5934b34c854bfa26124085767d230015454951018271e04ec360713f09c1821cff3e0773c0ab12c30c8ce711063172340a01c850b8092f4b5cd730caf25c780d40f4a7b5934b34c,
0x320a82825b40c00545520184fc27060ab12c30c86bcd3988b5001515480609c781ff0d81c4fc27060ab12c30c82d5235f9791f5036bcd3036621f400019515484ec360713f09c182ac4b0c3200a0873f,
0x1f50f48d792d479365302a0a071c7d00006545524b04fc27060ab12c300a025034c0d32d62b034b500006545524b04fc27060ab12c300a084098c4113522b338757cd30001515480613f09c182ac4b0c,
0xa20b92f457645ac1bc2210cb5558bfd2a9e1f400545520184fc27060ab12c300a02421cff3e01c4e180c8214181f68815cb96446f2f4b51e4d94c0a8281c72d40054406c360713f09c182a0847f1e027,
0x3387534dc74c0a013800548065444e1804fc270621421cff3e0607d7e0570ab12c300a01cbd2e5ac10c2e0274a7b74967aac108b500006545521804e13f09c182ac4b0c3200a0873fcf81801c850247d,
0x7719cf20cc7cf237dd8234c8c9739caf36cc332cd72d34727c80600004ec604f001515480613f09c18090842a0b885cff12cfb0c01c180740a81f0d138601f5f82e4bd15d91831eb29c39c14b55e57b,
0x2bdcd48c00019cc7e0b940c000181dd073ed00bf0004ec6720cef38cd32fca727c8b2dc6f32c53360e339cf0b50031f23492c973ccaf39cc336cd7323472dc83271f4000184e0842a0b885cfdebcf818,
0x37c933a7367af3202ccccb7202d728c980ec8b2bc6f30c5735c4011c2b07c130101d03431f5a18240a4763edc0912610789f48d2cab1104164f48c001e4805e5991292c001231a0795e52300006ab0a4,
0x604a50016150d598a5430009b25c6052eac2025193d13548004410593d4b001c06e8434c0000186048c180cf017af04c1f0ac3f14c687d77cbf37e0c48c005444e01860c1b09c647dc39df2ff3c83339,
0x7d4240a46ca18e254943ab2a82929f2c55446d264557a50c00ab6a95a15400006180681e4805f97944d102c68f9b6179865f134ff3ec8c6a5432952d5adf650c00018a55215d990a5002808a432294b0,
0x3a913629550000695a6d3a8f36215400006441055f98a22c949b5520004e0192325c9bcf339cdb32cbb298300f180df24ce97ac0b0ccc433319c8322c9f1bcb315cc310cd70a04707c130101d3007865,
0x77cdf3a5eb02c3350d0c195037000f05c1c14a8b73cb948c007fcb938a5f2de867d46c50c001812303c9726e0c50ddf028c47acf20e5dc05c241d9a814c6554aac1e48055155944835e4a73362a48c00,
0x52eea290af9a1cd1521947ea6aa56047c001003c47d284c526692395a11f00006a66fb18d1316e6858c00414e72029ca0aa817d620018c608d95780040e8b03d56001f06e84b5500048c12110c835a0c,
0x5881d2c4360b493181f2044d141e0240c6c58cfb47d99a70a42bd10736ea1a219581284c639bdee23b91f002a6aa560580000f11f1345faa11f00006041540d80b7c8118086c41cd133c2d0f060bd110,
0x5a000230959c562001a97744b580000a11f47c001b02405c794b1791a11f0011b499155e91b000063a4df0f0105500b0d9c62e51f431035580f0a5fc40c00018100f0df550c733c0b718b9100e96f007,
0x7500001a6174c0001a5d7480001a5b7440001a5a7380001a577340001a567300001a5572000019d471c00019d271800019d16bc00019ce63000019cd62800019cc60400019c85d800019c75bc00019c6,
0x9a00001ac699c0001ac59900001aa098c0001a9f9880001a749840001a739740001a729700001a6f96c0001a6e9680001a6d95c0001a6c9580001a699540001a6885c0001a6781c0001a647e80001a62,
0x9d0005e584608989cc00358d190e29920eb4c4004a1314b6434a00001b3e0180013f1e13c0013b191380001b0a9c80001b099bc00547065440001ad09b80001acd9b40001acc9b00001ac99a40001ac8,
0x502670a9c000f941290a4400a440fa4290002900502670a900028a32dc4a2c1ca44002606a14c506bd8126c98001f876018321c2a4000771a812e8a002053d692a0495a0c006bd680e6750008d25dd8,
0xfa38b20005e6150f8420c238b180031c2d8dd912e6c50004109db648c48afc001e0d77d6ac0009b214f22a8ef91aa90009b03cc72408c95e59740f3a980006c1f82ea000323c7715c5b1b33322a7c00,
0x33a2bb340033cc70b41805007280b22da2b64e311345f04600b30001e4701d642b2800074180500731c0bb1ac96086b2648f6a451151c6b2400052c90b02320d6fb240007418b22db0d43a8f6c900042,
0xcf31c2d01ecd64e2b136cd0002d02c1d01ecd1347c6640e73257382cd000cf0ec2d02e4a380ea74645016cd000cf31c2d02eccb34791c0759162b048c6746cc002cc33cc70b40b074147196f380a8,
0x6c0a6b640033cc70ec360b40b0482910cdab162e8a8c1168fe78d911ec07b651294e3f038ec6c2c5001c266885b6400368120ec360b40b2e63f8d112430df169bc01c18b1688216c50007f09c7860ad0,
0xb88000801701c090c6928400d1fe46650921a4bfb700001f0108017168c1b64090c6101ed941a48d25f04638bfc1cb9cf2728f339c40330f0f4cdb16ccb1ccb722ca2d900020070078fcec3d65303994,
0xb700030406b8ad93998e029916b031b64004485a3040705c1c08006b8ad91fce684209638100c4f524a49a394eb640001c06b88204485a305940386923653d018e2fedcd08b9b663cd0c33b64000873f,
0x1a497c13402ff07d0b3c9cb39c43363d328cb731ccb350f3458f3442e4dc02e586d05263800a7c333d316c8b1c3d00001ae2c042610044320d6c1340cf307d0b3a9cb43cdf100cf32a7f2eca329cb497,
0x41339bcc100c5b66441708052aa47dc6b14c3e72c1f041cc4fc972bcc3350462eb65127598e0000fa28efaa62a53aa9001ac78c4bbcc00cdb33cbb2fcc73241f35b8c0001ae2b719ac058e398e96500e,
0x7732702320c131ac1f149cb0faa400168651860766800b7092cf3393108d0298e01ae2c047dc6b14c3e72c1f041cc4fc972bcc3350462e168651860765000b7006b8b016698e0288d248c46533c1fce6,
0x540c342d1174a79614370dc00410e61fcc42480a638316500faa40d1ccd18a9eb83098184fb334398b9dc46eafab5735cc003999403c7fb7092cf3393108d0298e01ae2c059a8b811353358ab303ef2c,
0x2dc01ae245802b0625002dc01ae230d0b445d2a32c13b929895730004c3eddc540008a85d1863a8b8da0e400310920298eb707f399045cde3020241d9eb83098aa62a335120e4f23445d8b91babead,
0x92235292449694891000c42358961cfd40285400003798961cf137800b7006b88de57622b052937800384c42488d3a15d96d5d000c42340ab56d23c0ff3f284ab40056548575d1574001ac7c5eea9
]
private def c3_2 : List Nat := [
0x5428b1e89800037b7092cf3393108d0298e01ae2c040d1ccd1c1098cd707cc272cb30fc9f14c871ac6c7d0300f0e4240c550a05013e5dca2c15896ad37900244963a0e588891000c4235cd6ca8517096,
0xc531a1f40f7f015a2e253448e259004a46db05ee41900002dc01ae2904735f17f1f9737b9000004c184fb26024221fc378008d23a36898000370298eb7006b88919045d8dc0c2600f22194244003ec5d,
0x90c4c04de90473c13079cb0fc531a1f40f7f015a2e253448e2486d5f17f3c4ee1f973a320f450f1002dc01ae24a46db06be4510683c6d0018e01ae20dedc244e28dc0c090c4c04de90473c13079cb0f,
0x4451485a52404f11b4000dc9138806b8adc8dc0c638c437a410350016898344732488d4a46d9499715856001ce37d0011e3f9a8a1400008ea6528500000b1315ce314004018e01ae20dedc244e28dc0c,
0x1ae20dedc8dc0c37a411ccc4c0704c1e72c3f14c687d03c0d4005a260243c4563148e1b57a458560001e055fc831013c40015837244e201ae2b72370318e310de9040d4005a260c53448e2488db06be,
0xa3cde0014856e693400001ae292cd1b7004af2b9340d58bce82d1d2244000b4247d5e837c6d000f835635158003118eb7006b8837244e28dc0c37a41034d14005a26056012c1af8db0dc0063892244e2,
0x9a4832817945c237c4f10003723406b8abc6380a24a501964b0446d130d1ae4f8b72411e0e9220310b424078533122f8d4e815dc83c8de56cd0aee69748a420ca0565b77c579058d0002d5b5d09434ff,
0x5b90238e8d40000b7006b898e02892234379406592c111b44c346b934064672bc3f41e90478310e9245c83c98500888378f84523e031066e0310b42414cf15b96923ce3a3642a3e232ac1f6dcf1002bb,
0xb72413a4911e02d14ebcae4fd3e00215e139e5373ca86008000dc8d01ae2af18e028929406592c111b44c346b93e0d0b7064671148f80c3f4c4904e9244782201e720f2614de008f1402bb9a4a400800,
0x234920de501964b044d100a2e938e91b2411305d80a37464020003723406b898e24a501964b34411078533100ab706d132413a478244024a5165e8020008d3103763806b88929406502a4b0446d130d1,
0x263806b8891168651859a898130e253925c83dcdc8fc9100006b89519bc02c3adc92c119386c2422e0dce99403826cb5032342e4dc720910018eb7006b8a411305d80a37464370018eb7006b880a,
0xae4f840286370568d67b1911467056000f84dd6a9a8b915a1340000210243418eb7006b885a1946166a4189813326709a9d60544937abcae56a3c4004a4044597a3780063806b8873344bf92e50194d0,
0x7d602334ef031cf2d45026e50078de4c6bcad8f819000008d0244f109006b8a4b04437211519bf0eb70e99401326cb503056809d62e46400006b882492c110dce994013324840b58eb70151244c37abc,
0xc072dc9f21c70d0c4272c1f041ccb5c8033c6b143d000a7f160ccd0002dc01ae2c046925f042ff07cf272ce710cd8f4ccb28cb49100006b89519bc02c398eb70d0244240b484220f192c11192261305d,
0x4190b0c9334ea130c800b58b00c9890c8004695a62ed66250b42c00ad6b656906000022446401ae25466fc380c0cf14c6b20c9f2ccc335044371fce680a263d50000091b8f29cdb3201ae25466fc3adc,
0xca432c13079cb103431cc8722c9cd1cb335cc03200002b733cce4f403c91b8f2919006b89519bf0e638081cd9ac890013b1bc8314c9c0bcb330cd4110dc7f399047a1f58988c334ef175cf80a3c1401e,
0x371c81900001ae21a65004c088263f158f10c80063adccec06b89519bc02c3891190320e09b2ff1402073c68b5c800cc9f2dccb370443790626398020004c174618083700002246dc01ae2c073cce6e3,
0x4cc902002040843c456841d61048a37856000020f006b8abcad8f8396294440001ae21a6500e0130d808639c816a867d4f7130569250b000b9371c8400001a40863adc01ae20de41398e9940380c8b9,
0x80d0e094003f4891a406b8a500e100022dc84e7b2290e80c817e8d5aee694fc810012e5b6ab35400aee692905c001cd6c8a21718380c25094005991a6358336cb8355fa2e0001a406b88e99403840111,
0x23090255f5938cd3bc8873c503781e10610094000083c63adc01ae29063717464000111900241c690203c0418eb7006b88e93265004c384010b4445694c9a3de49130613be10104b8b98ac094811ca0a,
0x3ec9531e32841f00450714ccd0dd060c95a4cd3a84c25002d42c089792161c8320006919006b8825898e915a5004c3894e49400f70c82500069020640083c0418e01ae21305d1863244411094377a036,
0xb8b0119025c10bfc1f3c66a72ce710b8e9fcab28ca72403897c772dc5b3102f3504432a184189a463a4250004c174ef7e041000e61fe26760fb0c800190020f01063806b8808094e61fd04899e317461,
0x1fc41000252480a0083c0418e01ae21946166a3c034e23e68114000094922358e01ae29424b19441000020f2dc01ae2c04251ccd1c10bfc1f3c9cb39c42e3cd69fcc728ca72d25c25000020f18eb7006,
0x234923133cce6e3ca441044d11919ac8b1bc530f9cb07c10081425014c1e3a62e7a04c1e0deaf2b93e2398f8e84522f008003987f7a05000025028020f01001ae2104508c8e23e4f5a040d1d8d4191e8,
0x3a23909400024d63440207418234c49409c3c8de722bc2f6b63e0e590e488bd14104000462e091e81e027024d634402074181244c37a26ae48daf0f88e63e3a1148bc250030101ae2b718e0083c0940a,
0x81d060078b8090902d0c4887a02590637130743b1ac6a2860f4bd1040e9589c37ab5b06bc3a025000118b8247a0880c42d024d6344020741801c271e0256b1a8106263be8603a50270de4c6b5af0f8,
0x763c114cd3bc8832c8c01c410111660d852c064aee9958efb51a7716c41000fd0081835a370763c114d10516d15907a015b622b408c3078064002e5b4ce3158000081d06131af2b63e041000d634411,
0x10e7202b47c4ab0100002402060d68dc1d8f04532cc7028d104407752422adc116c58ba906011165198501000358d10441d01e9958efb18c5b7506400011094909380900818358c7a18d102a263b237,
0x104000081d0624e0242da18dc37e3c09400358d104402074180940a240c793a8602424898ec336378f0450103714d063780400011094c7242863440a93809898cd3b0ef0c424008181049719056408fc,
0x3472004407010250386c2432715a50104e924cdf400b99040b175f5701301d0430f4811cabb1715e08c2c7c404002c09b8832821b5e42c20400414e7201e51c8000b885ccb2d158000081d062508dce9,
0x66b3c35b39cd81813b20370b91700ec9e56158411040000807661b42a45c000b9370d10081d0119a358073a4934324173a5c3480b25d30aee691703d20ca05e7480b1f1104000081dcf0d6ce7360604e,
0x269a8710b924d0010c0b105301c83d2044100002074188f237448ac000d10081d0119acf0d6ce7360604ec800702456663274d49c00002074188f2373a4890000201d916b088421a81d0003440207404,
0x604e388f93d4410b8859f87d10400010f5388d6344110081d89a469040a4487f8b86d10400358d10081d0119a270ac106509180e3b05c0100035804270ac344020759a01d1243241348ec1700e1b090,
0xa20c537d0c8d0360fd30c0ccd36ce5bc8d5338f0849f91a0284b06a000424414b5f8a42bc68628e5002ddb811036c003d85f3b5b535400baee1bd8ed334000a476910b8001014128827000010d634402,
0x50d1358041046a226371fd041b40a0c9df41c040000410402060d61aa371fc1d8f0892b0118b86d1b400104040081dcf0d6ce7360604e347200441401c090a82e214561f7270389c1807b1fc6a9fa8e,
0x43198710881040025404008147981d06032106051950ca4032000950c8cb01002051e601cf93d46077e260400da4a441950c221c41040001002051e60741843d12181df814103d6928994e0c80000818,
0x5007815af15cbd645ac0c46a000040081d0601401de60c841815af15d911d0310c800008071950c645a822041000040081479890254cb0c86a448410c8000081d052536bc240c4c18406a0000201c65,
0xf41210e41348811cabb9a4a067f4816c588003d000323a40400818050077fc65431f803c85710ac0146a000040081805032028c41a8417fdf23b0f21b62e8a8d40c800090887706d000320280207418,
0x3217015af6da0b0a8608c1002589a83b1a8000081d060140c86a815af2e4320003201002060143a49337c6a388b95a00b0a8cc0f4811a80050c29369f520400010020601401c65171307000e1b090,
0x170151304981c0d3306a210b794c250ec479110f324c13c8cdae8d53f1f9334003c4103f4cd2a0a0990cd0002c0c1ec3f4001f2a9ae8233c8003c4cd2a0a0990f10002c0c2dd3c400aa57926483628cd,
0x444bb3756f42c00781d942511000850b8c81f50e000020601d8f08501014bc2007e50d42c003e8e3795080000400818051f3801e73750600018050fc3d9f93c4000c8020741805007388dc2e65603897,
0xd263a324e6459c11344a45d1a1c17922849959984d51700245ae00d38cfa9fd1a00032b4070af6b80385873117000801e6d045800008180763c024360ee3f45000008181381d8f10e2142e0a81442d06
]
private def c3_3 : List Nat := [
0x15130495ed29000cd42c161284d008180763c0243201cc939827229795ec7013245660f74680000818074cd8f0090c80722849959984d48a000cd4510b008181381d8f10e0b82a0243201e3f11f0b,
0x243201ce64eb497051650c000c8474de53130f79253a000cd42c020601d8f0850b8090c8071344a059294dd9d4591a468000c8040081813b1f0773c01c1211f39cd730caf26c97200380d662491ed37,
0xb8090c81211d378fc4c4ea492700da3917000cd4510b008180763c2142e0243245d1a50d59048474dd3a1309c9268e539140003200807675c113080911b53dd5900117468cd4510b008180763c2142e,
0x74cd8f10b45f490243201d1a4de94674701a0c9398275e48a46800468020601d3363c42d17d24090c8070544c126a94de4445ad0678704dc00aa41d01c0d3de07664b11c0685e537000020601d8f085,
0x15051719140017b5f86342c001344a05929334000c8020773cce804cdc18138073363c0245642d1445f4946a3f8e89ec2cc939916229371344a5e5291c1989140e03727c808a001c5678ab4dc0000818,
0x6744c2e24433c931950b458d4055c1b0d371a09a5ec253b4e2885170000745d1608c28679160003a11ae445c0007418052060f835835f10051600032130150081d060143351442c1f06e0642c0007414,
0x3952b1a2152c4b10008a3a432008076744c910d41940438a4e0390092ca64e800228df3a432008076744c910cf97c0d19493010188ea320a91a4ad4a88a1f5d52b002679a161468000088a3a4df0c807,
0x8e8f737cb833c9342d163500d0541d050b14a52b396c345c83c20b10028f9fc944ac002280201ce9674650c84c910d44ea3a3dc25060048c88537cb833c9342d1605414338d53c2e9b95f9406a945d99,
0x228df3a4040081838a32260850d89c36d170008a37c933a432010020601401d9d0544c196442e0cf3510b4ea3a8c83f3dc852c559b91f1394b1000020604e0108a01ce9674654ea32438850b83213244,
0x607229865430ac0389717288388a6000040081dcf339cd48a37c933a41813b1fc95172b0e22e6d802ccc0f4ac0002e21730cad17000b10a4cb10c723688a37c0445e4e03a4bb60a6298002c4da10c12,
0x6661584468094000c8353b529ae86820f084ac002c4da0488a37c933a404388b97380b0a8cc0f64b939352b0002c412228df24ce90081829a1bb842a8dec02e483978a6000b132c430a412228df3a402,
0x3a4040081801c898c812195c022400228df24ce90c8040081813b1f0773c050072c4120a44311ccb36b39cd4a62b0890a88545cc573a88c9b25b150cc800e034251ec9c4c01542d2bbaee91c8e536513,
0x8070f62c234c43224b738f915d30224000c8020743d1319a1680d331ce04a5f910a10f4000940201dc010ccb1d03d00004228e924cdf094090b484224e22e65803a4b4003d33025000250b409228df,
0x4580d3527ea1901299064474b554943821b054000e4250081801ea9565992aed3b94dd298000962e8a8d4270000e43d0948915c090a9ce04a5f230b78b88a00025008070b43631ccf644390e40009404,
0x92e2c2343d000320547f09404008071700e241910243192c740e400094040081801c390f415700cb6440922632054000e43d09432010020604e050151304942c8a8c8090a82e2150e2e0982709032e44,
0x1245c0242a0b8854386a2409531ccb94cc11950ba18d43c9064474b39ce0704150005c024320e44c094020749c8a99a5386a000320e44c0547f094020743d4499a16a500340e1a8842322a1700009404,
0x81801c4c1250b09c39d26a9664a82ac68b4129910d5034d49fa4e3e501b9434000850b82a0081441911d2ce00e40032cc72400a05007705b539d05201e009c000c8020604e050070547f1e0270e44c,
0x230320081d130656685a0366a124000d0950c802074391306566a4953839000cb24032008076619d1fc39000cb2400a094320100201e2c024346619d1fc340001532c04028258b0342142e024c724032,
0xc4886b0746a03d4043900034054250c80201c4c3bd916a08805400054020741801ccb0d039024881246a8f05c3b0340010c449c41a8000e4090940a8980d0c49523002074188f26aa48bd170000d095,
0x597b0100000807074250d0150e4042722a6694e00800008070d0250e41507431210041059a1680d9aa8111d0f99404000310240201c340943905432010188b2320f4c815c7f3e5d3a054e0100064409,
0xc7321c8b273472ccd730170000ccc4a7f10124001109b9704100206801f94343d000fc0e439000f03fe840e400008a32b58103c9ba29af194340005b162000c8000987374c250005f18e00054001284d,
0x27c00008a727000008a3260000089f22800008862180000882208000086f1bc000086719c000082f0bc000082b0ac000082208800424af8c48900074752173a878000bb2c88b84874002e3ca69f3403c,
0x5e4683400020867219813140032040098220bddf3040071a06834be2f400074926a8b8000dd2ed6f2c4000094400800009422b4000093e2b0000093d2a8000093229c000092729800008ad28c00008aa,
0x45f5a186c324002286f271680e1af3103302c40358ef28d0c77c81324ef000d60488a1bc9c5a0386bccc3118103cef7999a1a8ef0006f2298103cd60489c5a0386bc3302cc971081194ef000281e52c,
0x9c599bd128a8e632f13f8e63e3acc9000046786808cab5ee8935506000db704db0006f2708a5a0c40e03398aa22edf9818f3435f4404000a4244ddc13c8002286f271680e1af430cc0cc0b325d3204fb,
0x9c1bc8a5a1af0e0e5000d62706f2281041d81970083a5f078cc736c002286f271680e1af330c40cc2a02cef2190c325df7981041c11551f0078240a46c1da863ee81230954040436d060a08039555,
0x8a2706f5a02673869721041ce7e248d708414011010a08054955659b1bca571a1284697e4fd4d936df7a4e85864301000011bd66c6808cab5ee8d3b5010008a2706f5a026738d71a5c8ab05031ceb,
0x98aa82ecbe161ae3a0002706f2280402c38331ca148b7ab1f5668d2701d3014040009c1bc8a5a01409869739c83a4d7115043ac112dcda728360ecc778c10429b614d50012a4a84bb82dfd3810d7d004,
0x97c8c05dc03bccc74c5d9700fa2c3f3a0337fd07310380a86c09101bac8042db5665061a0a4380a587a8f5852d5adf6294001285b8790b001936d5a92ad06000bb2f8586b9010006f2708a021680cc17,
0x21683100b1b017194e935de6a1904325df36c650006f2708a010085a0cc0e00b05cef1b02997dc074c8c0786514c5da18fb9700f25e8b0fce82966e0a080602572750d5f8650006f2708a0216802c29,
0x2e0975a102e457041b62e20c120480008a1bc04394081940b0eceb758b701000010e51cc260209c1bc8a728b7ab1f574cd2194002706f22804020295a00b31065044b797ce935de6010001bc9c22804,
0x1fce67ac73a3a7e248d70003c0608d244d20000433c2dd206f2007c5e64508cc9000042f4a51990d684bf001f379ce0294000f4b1445e727000cbb28ca72d25c8a00004d206b1bc00248bf194000ec36,
0x110f02cdb051eb1fc6708acc0740735d1233c3b0b45a1859a722923440e25c43270cd3419e1a0235e4d00010f449b61686136dc82349136c001fce67ac73a3a7e248db0010f448180f1b616861349c8,
0x448d0270fe1bcbd2fcd135b20ce736cc88ac8b1bc530e9bd5115b27038a54501f5e49c00004a65a36850229400013481bd7985416409a11bc0033c3b02e92a3843344c92f49c2940f19913435c527000,
0x4519f684991bc00010c702c8d249c86c08201c14b31ac4020508ac61bd1467da1264a50000402cd71390f36c14b31eb088671fc9c3210e1f6c94e09c0000443c0b36c147ac7f19c220773cb300735c4e,
0xec0b35c9c0402e10292184fe1bc7b39af31bc0002ca5326cc1bc6f00301019b01a465c1340cf307d0b399cb44c4345a7f3522b313240031c0b01c14075ac2fc2219c6f1bc005a2052e4bf00004b186f,
0x2b4ad000040ac9f4614160d855b4e5000430fe9ca2d3836c00370ec2e28e2e0000ec3602c140202b0882f3261082410065b6340000ac2605045079bc324007196f3cca500051151c62700043d1233cc7,
0xc4101cc6909821050670ac993f17b3b10227c78a3e7f198f3028c45f9ea448112dcd495a2b281cb750e52596d5b9bf7485949679288b490c7e2b6c4514a62b1fe77a5a3905900026084145dd246fac2,
0x2800c0603c348a2c040683739c12e21730791e519c80d40b1002a2b090887f4e40001d19406b8865001ea7dcc72d00072df72dcad00026320d679ca20009f28c180cc3c6d8960000427c2b6107800004,
0xcf0180ccd2c0406b7304b8b39c1c5c9cb10028e8090763ad6f380a88ace4000b22822b3ac000f018b70d21973cce45c01ae2c0704c1e72c4033c3f14c687d03c0c811fd044f37cce800065cf1c6818b2,
0x704a21990b000761b02905c08280cc0e2172a0700cc0b329d470666358662de00a1ce3418001d86c0a4243be45328d93ac0a79c113454b8a1e00b8eb000a02a16f3bc001d8243ae2b5bca83ac0039065,
0x4687415e004107a09bb3158a230952711127c2b5ed1b5f8eca21f84487f9c0bc5196d5ca7c55ca65dd71986c22b0a6000380aac4ac4a62980031033b998c768bc2f000b76c726111000cc0e21702dd4
]
private def c3_4 : List Nat := [
0x4c5402f125689a42c0ac000cc0e033bc655528bc000045a553489a02b0002a0a01c0cc0e00b85ca672cad1486644dd47040529800010a03303885ca81c0c40cc2a02c0805c291b0764190b36446289e7,
0x7041f27107bfcac2c2e00ad7e600822b0003303802d9a1a90f2e1ba2c000010a01c0a802ca634cad0206c0cc1735600046873f18a03c29bfc38719c107c9ca3660330c40a9fb088671fd7e6686a43cac,
0xa1cfc629072b0ca415e029800280702a00b298d32b4081b03305cd580011a1cfc6280f0a4cc0e28d0fcac28c9fb81ba668ac000a634c702a0a002cad1b0330201735600046873f0296280fa343f0e1c6,
0xa833298ac2c0cc02c1135aca908ce355f71b0bc002338e0d62c000298cc310330a80b32879366288b4ce045f7020170906c3564f52cfc781f941cac000c40cc0b1c0a02a0a634cad020171b0d580011,
0x17e048e011368d20e63ba34882b0000a833330a62b0bc01edc66e389085f298002b0a6330c40e02a02cbc2d8d385e428a066048c6704bc000ac298c40cc2a02cb02f22d318b238e4c03a87964b72f000,
0x32cda8b65da09ea2340f930fa8e03c458a327c967accd45800ba2d5b38b94580028d0c3fa9242c00298c62c9d14180029902a4e823ccb2744d50024599a8d0c4b240a822f00001edc66c1c05ca634c75,
0x2980705c1c08052c06dc66cac9080d1ccd1c13079cb0fc531a41916160b68e22d0f0d23900a1f64c8ac0f0c4d5336e8b55002b000400e2400000f0a327c967accd33400908d11cc0d9add1998663cc43,
0x7ccb6460002b0a63387517dd166cbe052cc6edec00517001062b0a68e00c06301130ce34c7539011368398ee8d22116000b48d871390009080d1cc65c133cc1f399c85cc400a8ac6db4888131a813000,
0xc0418b31084611a618ec3d45d6d090269a81300005ac80d5c16ec43468000ac220bc19551eb005180011645e421cc65345062b0a63ad180d508295db6202242000160b68b64c0290864c3142000299d1,
0x9300a45a380323b210882f28d0e4bc0010645cfa916820c516001519bca604840110c835adccf30e0633ac5337c6f3222b22035088b64c2c0e3110002d8d399a4528508000a6400ac4191645e4213073,
0x368398ee8d2204400044418ac034bc10c4732c4c2d8d38ae82210884266b6a466130002f0da32c4710c293447303444418ac29a4c7aa311d488a08d53e9a98e00c336e81304c000d103444418a64222d,
0xc533ac6c4c318b24196f0484035adc1d6cd98337213329148a0372211000110972344c8a00d3462d2d9080484332e5da090913000110d234c752c0a245c4c000a611106132ca908ce34d178e00c39011,
0xd2660214c540a23132e98859a3f9122b125210840000db880606021196f152965954ac000042c8a6084c65bee2018181390e2157257da27692a210003b0f5175b413000299519bc441a48d34865c3b3c,
0x1d5c19834991737128b703456c8217c9c6603a4f38e362104c5ee240acc1c0ce66d0840004cba6e53f84c000e308465cf33a418d6cdc56b88060604e03720c9c0e31807b3012704b22996f1d6171984a,
0x8accb2f000112e201807214092d8669759e014b2002e2018181390e036d135021214c51942e0264f8c46b32e24d24e9aa68e0bcac00044b88060604e08465cf33ab3007214c5024a6318b24196f048d6,
0xa1d4f2d8002980e240898acd30e63153c890000d35231224d39fc8900084112e2018181390e21421025d91d4bc350b22b231240ac000440248408485b88060604e439d91d4bc034652d8b285cb200245,
0x11000110090842e216e201807062cc1390e21089764b22b0752f00d3527f8c49093cfaa244c3584400084112e2018181390e0b809224b62f00d3527f4250293c89002e201acc21421298ce34c753c5f3,
0xcc32cc9f201384c668960daa47f1001d4002086773c70000441e4a63bc08280a8364ad0ecca2d0b775c141a5cc414c71c8106dc541190a044d00d955b797e4009f19dfc13000298441c0a02a0ef74477,
0x44b7369051c9d70410a119b7774543f27f24b3cce735cc32cc9f201384c668961c17b1d47b6c0593b28b1300011079298ef1cc69020a8281cc364ad31c72040ca2d01128905429dd3f27f24b3cce735,
0x3280a2406e044d12d0ce8a0090842e52de01d4001304436479329e78b46e1b8001304436479328a67a9dd044d40e62b024319307216400110ca1e4d9288a6280a83bc08050691ccad2d1cc0d83b31cd0,
0x1300029844328793644c1ec75165ea2210a044d48ac721b8ce23684110001304436479328a6020241b0eb339f30463152e4f029ec3f1077647b0004436479328757a85904469235e7164001304436479,
0xc8339c9f35cb3301d4001cc6905008288d42dc11248c4cf339cd44c03ddd0e44fa0810a3cf3275b707c59218701b80011004855790bc5900069084af40a4c13c00cc4691cc4fc972bcb730c9c3cc804e,
0x65628a51d40027888290be8000c3a2401b80001044288b704408050211ba2d1d5dd03c9e429a7131e5cd4a40c339975d7cf072150389cc220bcc984021000731a4082884f794109fc390cc3813b3c,
0x194d440600030180f006b88796ba828349c3c03a16478208675a00c000da044a48ee4c4147900011085e7310a203d0a1d46e05d01800180f3010187dc12e2c6b07c5272c3c6e001e73100f1d5e51b86e,
0x9d5f21686abccbf0300001044195602707b416730882f48c79000241b811085e7311f32340c0403f1ecbe80079062e20180c000441960d3cc3a5807827059208675a07b00044090170442179cc47cc8d,
0x2482100110424c29dc0f62a5d1dc15000d40442179c8d311f31b80c774ab0e62b02431931e54080c000041106e0442179cc47cc65368d42dc17030a571a775803a270781e4100f015802823ea730882f,
0x1e505c766ba8218c21000b7350da03015085e5a081718dae030001b821194b73680c0541042a0d5806608400084652dcda03015350ff43682834011b8002dcda030150207379410429dd3fd0d9fe8f,
0x4077099e01b8c8435135800f70c7d0604e08400084101dc08050266acc46dc793cd13775c34e02600021040141ddab311b7248730203fa3cff3b5dd82c9e1e40018c661b8739fe8f24877000658346e,
0x1e4000bc220ac1d050077ae0c02c1e115c018000110040a4240604e0741401c2e2150e31426180bd1dd7907ded1199e09800274947647700044010260a424d251f5e4681299e180000882f1802600021,
0x224bd4501f5e49f000440107905979224001d82907418050070ac220bc60040401edba02c360ecc79d6f32fcb91150355aeea790b17c587c9d43448400022074180501907a051ec001b0241a06b12999,
0x6280f5800a230c779de0416d07025f15ca551d744c6ec3b8c0871c74f0a20000a074147860f4cce1860a5000290901401d9e7148303d8a28000110040a42447c796797908c7900044010840741805007,
0x74180500719c9f1e4bd289791183a679c13f53b2880007414060072106727c792f46c0909d250a02899964d05029e0288000104407414060072106727c792f49d28046610a3251132887846c260a483,
0x3f5c14eca6000041101d050075e482218c56bd8403c9314cf36a0272b00011004210290741401c465e482315af03c9314d551a8a8000041101d050182f4a22109d2804648d8428ca600044010840a424,
0x19084060bd07d842a1264558560d6d2b000a8a6298ea3520a8000a2210260a41d050072987920886315af03c9314e9b1a9a802827798f03ccab3464729800288840a42407418050072f4a62a19e2b03a,
0x5007288a627c82218c56bc0f24c531a9a80288c77de6a44d1190ac0584d20184999029fcad499154b9831900098ea3520ad00044010a627c14074a2209af24cc503c2901c531a8866a00a7986c77e91,
0x1dca041d1379ca20009f210070c8890c800190290741401c82218c56bc0f41c9314c6a6a1e64e49f00044010642101d06014450325e41f06e060c80006014208c5989070c83200044010841d86c0a41d,
0x600737ce95a1c402ccc668812040001c8427c321e424050a6274942880a3116064c0f20c752880001c8427c321e464040761b02407418051c68188340599254f6928a6000072109f0c8791901427494,
0x1901403d07715f343481000440103219c840741805007225145e41f06e060d000010441904004084098290601401c9f46c321e4a2b18a32618198a6341c812a00a40434802af53432000146040f075af,
0x260a35e4070d07946c101d86c0a424074140e846679c10c00b0d8c76b96f404743e4817e65c0f50d43c11866fb370e53f11d5da084fd31226efaa92f1d00059167bd489000070d0297040b2103219c79,
0x901d060145e6c628c890e8461d19e2040a234c40c075405ae849f90f5003451d821c74fe48948f80980001c840c8670d0791901007418051c6818be404356ecc7224001100406064100840c86709ac6,
0x1d884190100c8670d0790983d71a0620d01664953da4a09000098072103219c341e4640901427494281130a40a3116064c0f20c750f4002507779d070a4001100401c840c8670d07946c641001009829,
0x1c3e099ec10c0b70434000240601480032044367dc32000460e824060140402e100268e0307c4360c90d7f5f94e03400024060148020453c3200024050070f9f102cc75bd010980007418050070906c
]
private def c3_5 : List Nat := [
0x715130a4002741401c776280a40434000240601401df903d077760032d13714320001d060140c8bd818100d4260980009018050070e8460d032435f903c857f5c50d83f049bb8e0300c8000d0460e814,
0x901d0601401df903c8525ddd7f40a2309031ccb09c3f781d07c1c50550529200b4199344de8a131584321fa525e13c870150001d050a55317471e1c4f032000942742405007040320d00f7740a32c29,
0x2cc2900004110154501f5e4150002407418050072f5c681810404be2561109800010440997909014274940a4150c80f7740a231e0740be054000604e050773207d0c80011004099790a49d610a31e094,
0x98150ac220bc347c03202cc719aa53800c7a8150001010c600d000010440a4260547b0bc220ac24074147c00b0d83b31ccf9d6a578cf3380b96840c42e020c8000901d0508219c86315af03c9373ddc,
0x990d0c83d0002609c1508c070f9016eecd09800054230a01dcf018138072c0090ab49048dace636cd836159bb409b503b27a1320344320001508c28060070402e102c88e1bb31ecd404260002909014,
0xf860524aaadc12002cbb3d6c180005e13c870560013486a1830c3e001a964c880f400054070a0230483110d9e048000e81508c28060070983d01638049c567888048000542806085d2689014050003a,
0x3fc476ee4a33c3200044010290485407d790480001044054290901d0601401c125e4681ac9d251821e18428c3d0288c240c732d996d4090c488379f06e9c5b411397e2d168d14c6284b5613b456821c7,
0x1c2808c560c8050d4260140005423074188f4050140001c150a0231583e0c8320003110d9e15800054230741801c353c23d0242ed244792a40034f7a3d994083e0001508c1d0600709a3d0c809d2509,
0x8f6513b4dd0388d91c0d3462d0a8c2425620f405001aea4c950a8000546b1a01d01d990389095d9322c27000151ac680740709a51039996d4a9098000546b1a0070242a0b99909c0e64dcc22c2600015,
0x90050ac220bc7b0d1f002c2d0d83b31ccf9d5eb841e3100452e503b86eb3b4dd4062b750ab3465d7c80f42dfc0140011004054290144a059790140011004048150a41d06007015791a06b0982702431,
0xc04ecf320ce41405c1c149f172c10244f46af2703cbbcb1fdcc10dcd5f753c1500005025bd02dc16ec430500004a6f04800035510480001ae203400016dc0240001406018000170101c0001c140601d,
0xc427209000014091a0832509d5800c03dc362913021ea09000034056403d4e41d000182309031ccb44659705050600001409581ae03da770c8d31105730180000d024050e8466f59b02c330e0c433023,
0x40996608699d08e0a400050ea098106edae31c27000056adb7310260000903405274940919b6401d44c0a2341765880031ea090000140901c0d2509d20c680900a231a703c9726dd0cf008ce70417307,
0x7df270472ccd7300b400015bb6b80b0edb78443c02065818b10a8001100402405054245e48219c86610f30a42705c20149cf7580f24c53709a568d0f311556f4290000d0144401015091792198419caf,
0x95c9a2edfd0e8000140d0242e66c28108320d434658e76400a6b9930c42e0006934865818340002d041bb0a8c70c80008cab0c02d041bb0a8c70b800014091b9b7020691cc0b0cc38a3c4ecf0ffc8339,
0x8460b75c102ec2608c00034090141d0801c05c2c0d59b82c280b8000140d0242e0e99b07428108e70a9960d434074000b8230b0300a83a0003a6ec2a31c2a00005050100fc6e6dc260206902c3839db5,
0x61c30fc0f7f4230000595db10e02e000657182d000170805275c28000af07423000320b417080108441d000050240d07417070201482e08d9b0a0428460b75c102ec26070000b81d148200701708c30,
0x24c53709a369504313486f480050000144401029070231a179219842bc1420182238326c40b6d46c2409a838140008619c699d032000440100502429070231e1842197920c280a82d020690b88f414fa,
0x24440100d0141466c290701d610865e423415961a4340b4be074000a817080288448b0402608c000340507502658690d02d2f81d000041100901429070231a17920867219842bc1405c20148707580f,
0x82c3f07400015a70280c085ea050000b4690202803c9b742572308f6a40e0000701805034090a41466c1d2019603869234d219704d0190cf23dc1f42ce4bb9cb10a7c8acc735d174402db59645201800,
0x70c1d4410560a573ec13249d769cb7376040d83f7c1bab402515e7a09a6da692103800015705b2b3a611e0980003405484aa2e98f08c00010440a4062ac1c610865e4830382d1a4080508f3765704e11,
0x611792181d00005034090399b095900288d031964141d084177a80e00009034050399b0182939cdd6583409400034056400a64dae0c41d0000901044014060a41c2ac786108628d7920c280b4081a40e,
0x5c52a9c4802c1ea540e000060ac22724150bc0e3a913061f40405a48e963400e00005024060882b6f5c302c0fa9cf2038000340502429070060381d66c8065869234d2195908f4dd01800110042ac68,
0x1a42602aa669c250000c7a826000210182f089236290703de76a539094000140970c0f715a932c2100044010060bc2268c59788532088e060c50511c0500025c9b95818000050182f0882b7bcaf2900e,
0x4c38ac8c90380082dfd2782500004110060bda39f41e050000bc220adef2902d020d0a9c0f000150900e3cce0050a403c0e000050242505c527400f70da744c0a0980f00005054240502144d0509408,
0xbc220ac276e45905c201481e209d6030000140d0240e66c0a0510565869234340b5902ec0a00009034050399b3a9136400a030268c471028000182f0882b0380f2ac142902d02073341f00fc253b617,
0x13b3cc8339c9c5ccb3109cb07c10087c010cc335046e0669a16ccfb4328e020000148d25da703c0001409034070182f0882b6f5c302c3831097cf339173109cb07c10087c043706601480e0002405406,
0xc8b273472dcd73104000110040182f0ac2268e1507819208869e0ed02c73470d07c1ca0043f2def20dc0c000656bc0b000050240d01c041100a0182f0882b030af2900e200ea44c0f6c40b0cc38310cc,
0xbc2b08923005f031c3b78e1040c1e04c00014090182f08a5d08538148559dc4332de3840e907a9d0440001c0d0240f0182f0884b4702119523c133c0f307ce672b8c5cc3f29c40494e7146a71b4e321,
0xcf1aaa3b20ce4b94332780b2c53f30cd408000050182f0882b341f00fc0103c1769d386a495081aa4c29739817000220781982420000050182f0882b341f00fc011ccc44e492325b66a68e4283705c00,
0x300e000090146f4edbc7385a030000240d0140a0219b3a8806419623408000041100502424054060bc2b0880a020e03cc0f030a404011200131ccd07c0010fc1714855728206da97684960e0c43ec4e,
0x2868070060bc2b0884b4706c040653740f2012358a570f00125cc5848196e9ac4ecbf40c0e000091e84b02014290af975c54e00f00008050a42bc0a1a01c0182b038804402e1a4974d4133144b865b5,
0x12c716640600009014080501c0182f0ac22028af2900e03e5d200131a4d095df00e0030043f6d82003800020060bc2b0880a25c9b95c7c85ccc1ccd19d5eb7c85a0040c5500f000440100e02014290af,
0x1a4862086714c0a105d36685d8040b0010f411f4806b0958ec350b700e6a0280001c0d0248620867197043140bcf3074e09724c53ce672a285c4e710020000240d01406028080700e66c80658694d413,
0x880d8040000185407c5e0697d03c000180917c587500e000084708619c0b2dc704e10a02aae02800811f70d80b000050240b0211c1a486208679704c43c0aac09353da5cd492ce73c028000240847073,
0xcf14fce73504400018090148620a5c0211c1a467150539583824803721d6148a12ccb77a100825190fc10044136b592698ae040005615c874130013629d920440001809110081cc0e198544800fbb614,
0x410100449395838248037210075a09148a12ccb74643f04c0f6b592698ae03c00034081cc0e03ca789e301880f00006024441985403eed852203600f0013604c1300005024081311c2186769539249e8,
0x75810000061501f1645304c66020730380a1340f47069208670425618403bca1000410001dc78c010fd0abc837050000211c2188219d3873cb3770932381804c000180901408470692188219c549710f,
0x3c000211c1a48219c9323a560e003402108243f05c00024052188204e5c0211c1cc6769411a2af331112278010fedb824b8054000185407c5904c66020730380a1340f470862086714c10238142cc95,
0x3a8101348006817051a5055390400005c08470732188219c53050b3255d605000110040bd046081a000060211c20867028b4160b7a8410000060145407c5904c081cc861980e0284d03c1005da505539,
0x1c0d25c9bcf339b8f290bc2212d1cc13079c8499d5eb005077c80c169ba0540011004024051e0672180804d841cd1c0bcd0039f09e289004190cdb60500002406014661501f3ccaf16482218139700f,
0x882f9753825c9b0541c084e00904d7514e330737adbc6c03c0044539a8309000099d02cc2400004110090181f1517908866865d1030cca9dd413421000440102206612038cc1ccd19d5f21681c00009
]
private def c3_6 : List Nat := [
0x1a8e94305297cdb2e4200002f0881907820278037f28e668fb0defa53c1e000050242f0886548c3c004275513b31dbcbcc452fc27000650881907a0509c0011004018090141f0407819854050595e4a4,
0x7c0179e001b4c19afcc4040000184401012014090901f040781985416579414220bc271a473470d07c0010fc1e6d8330e0c413b3cc39aac83392d7274e32ccc33553df50828e3f9fc2e4e20601200043,
0x151790ac10048668661b084588e03335c19000440102b0641c8486503873060001d87a1c412048000240d01a4517e388ed1904800024061100407c101e0243a81219c822180804d849b25c470d00bc58,
0x93c90064000240d018101981f04819020141ccf303a4203c4d13c0b53c0f00006110040240d040661501f165790ac2f060193cc1c2c0fa2f80e974d125e4c06400014330f1b607000010440180d0241f,
0x72a288b4881e0fc53e4f03c000240603419020731a413208869706703cea0406607c4d2022806a4c4e41753e311b42000006110040340f3a8101985407c595e5050882b0bc2734069471f09303153e31,
0xedf10043fa3c2518cfc21c0b84a152dd4f3e4a326276be90f02c000180f0411c05aa08443f064000180f06c161960d8183c040000180d1101f1981003cea06467208860207347020098b3240c74e470,
0x2cc8f09821000440100907d1c080595e4af2902b0565d05400018651289c080000180f0240d0581b0d00b04a38466a009403945023f0109087307c0003c06110040581b0d0300b0101cd1c0649e11c03,
0x9753825c9b95cfa848071ccd0751f01343f7f407000070340603c050273cce6e3ca42b0bc1c08b040b7071367285c49539b66c1bc400011168301c000240f0184a144870825d1a4734e09b751d095c63,
0x7500c00009034041101f01c12055790882b0bc1807238038cc1ccd17adf20040c7c007000060340903c12128510807303a428e033465d1094f00540003c44010090181f05421165792bca40882b0bc18,
0x1a4674110f0467a9583800d00758b32dde80540004c9314c11044000180d0240f03007020730391c1a41604a428e033464258103953c12000060580c01c081cc0e0c02c0281200006024070207316c63,
0x254031ca57038001100401c205e42b09c0c000041100f0340901807020734700e03012050150467d2bc4f90a3853c4d4660401c0002486208139711204411000090100f110070207303886208139711c,
0x738579e8029b6e708c0b0000f034055c16c00ab36551e008000151c1cc690882f341f00043f079b6050000180f02c0c470731a4591285121c0e0043f0945f85c3824a7f38cdd730120000703d1c1a611,
0x3c0dd9fc120000d03c0601c1606c420d010064734709500e479446339c26040001100f0100901c0b03069470122bca4415101e2570e09226c037301461182074a30a1d72cc2637425464360fdf06e87f,
0x3c0d02c100306903905944384402b05012000060340f02c100311c1cc691644a1440e0043f0482517e470e0929fce3375cc038000180d03c0b040591280c1440e0fc010c4731a499944382480373240,
0x219c0b000070340603c041100902c10030694700e415109464c0e09226c0353c125e582128510a1cc75ca12ce548c4dd82d190d83f3de4a3c078610a33ed0b7c1baa4850009ce9b6e708c0200007,
0x20114101a9588000eb20240001c110300b03c020181606c420b1d50285b018000211c0200002073050000206904c000380c048099700900002044110000204c120000202008000022180e000022080c,
0xa03c1303406944070000401d1001000010074140a0000903c11110049f40400009008170080002809024000181002800010440440f018099f40a0180003012038af2926c02800024130300703c0b,
0x100c05010080dc010000105006024029f801000030fc030000300401000030240b0201184003000060480503802694050000453c040000700c030000724806000040180d04c0a93004
]
private def chunks_3 : List Nat := List.flatten [c3_0, c3_1, c3_2, c3_3, c3_4, c3_5, c3_6]

private def certList : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × List Nat) := [
  (946323, 1, 0, 11, 11, 2047, 63, 1367, 86, 0xcfedb200000100000080000040000020000010000010000010000010000010000008000004002000000000000000000000000000000000000000000000000000000000000000000000000000000e0e1f3d7efcb979f141c19567700640667776603300000546644747676700000007767637637737007000000000de1ba3786f800002004004de1fc3fa6c8df1bd3fc6dcfe1fc3f87f8d99be3fc0080180200600801a02406001de9fc3646dcdfbbd3787fdff9fe37a7f09e9fd7f84f1ff3bc406809009bf3ffff8012034040080100340600c0180300680f400cf03d0013e0023c0b0080f81c0a0240b4000003d0003c0b03e0e03e0003c00040d00401a07c0f0000f8000f43e0f4005f82c500403b0000a53d0f83c023ff003be003ac0803c023fe0230000140500024d380ed1c387bf1e387cc1dfc78f9a3060f1831fbc78fdf8f9e10e1f1c30f8c38d1ebc7871e1e1b31f3c7af060e1d3078c7afe73c78fda347ef1e3c78f1e3ffdff, chunks_0),
  (1581345, 0, 1, 10, 10, 1023, 63, 1555, 70, 0x6df6df00003e00005c0000f80001500007e0001fc0003b00007c0000f80001f00003803e00001c0000780001f00007e0001fc0003f80007e0000f80001500002c00007004000000000000000000000000000000000084200802008421084010842108421084210040100001004000000000000084210040100421004210842108401004000000000000000000842008420084210842108021084010800100020000000000000000000000031806300c6019c800100020000000073806700ce019c073806701ce039c07380e721ce019c87180e301ce400080010002000400080010002000400007380e300ce038c87380e701ce039c07380e701ce039c03390e301c6038c07180e32000400080000e701ce039c800100020004000800100020004000800100020004000c00030030000c10c20830020030030010c30030041041050c10c00c30c01c01041000030c30070030030030070000041000000e0c1873e0c387061cf870e1c3870e0c19b366cd9f060c1932e1c19b064cd9b366c99b2e1c193366cd870e1c387062cf83266cd9b366cd9b366cd9b3ffdff, chunks_1),
  (944196, 1, 2, 11, 11, 2047, 63, 1353, 63, 0xffedbe00000600000200000300000380000180000080000040000020000010000008000004003e000007000003800001c00001e00001f00000f800007c00003c00001400000a0000070020040080200802010040100804021043010f01b8722047c7ca102804a16225002040010001552304001030c14281000081020000109568d5a54ead4a9b2b56b1024844204081020408103d1868ca667a300000120280102d1868c3465a32d5868cb461a32d19e9c3465a3091848cb4701c804401202101cc0a405203901cbd9dfee27773b29ddeece767bbafd9fecf577a30f596acb461833d9948e03801c80a168cbce5a380c406203001880e4073010010402007103901c210c01010c210c0d00202100040020200c200401212101010c00020e260e2e010108010821000122002e0e020c28280101012e012c210c0021010e012c0c0e0e0c280d0cf3a74e793e74f9d33fce9d3244e9b3a736fdf9f7e9f3676edd2a77899bbf3ffdff73edd3a77afdf9f4c9b3254b99fbfcefdfbf7efdfbe7efdfbf7efffdff, chunks_2),
  (944196, 0, 4, 10, 10, 1023, 63, 1128, 72, 0x6db4000000000000000000000000000000000000000000000000000000000000000000000000000001e00003c0000f80001f00007e0001fc0003f80007d0000fc0001500002c00007004000000000000000000000000000000000020c08a100cf883ce853b346c51a0048d080000000000072c3048c833448d12606000000000000e0891a00e8d1a3428122542000200000000000000042ea3550aa85501002001400a042ea1750aa85d43ea1550aa85542aa1550aa855462ab150ae0a001002803401a005002801401a042ea3751cb875472a1f518a8f5c3aa1f50aa875422a1750ea875d22a11c1400a005021550aea4705002801400a0050028014000000002803400a03400202080320000a000222000a022808824002020302220802221812181812030882000203224a02621018182a082262030a124803400200002022220800181a0808000952a55b952a54a156c54a952a56a952afdbb66cdcad53ad5a9d28dcab46cddbb66ad9a95a8d9bb76c50a9e3a54ab46e51b366cd9bb76cd9bb66cf9bffdff, chunks_3)
]

end PaleyLeaf

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R2_H2_R1_H2_R1_H2_R1_H3_R1.H2 :=
  PaleyLeaf.refute_bin PaleyLeaf.certList (by decide +kernel)
