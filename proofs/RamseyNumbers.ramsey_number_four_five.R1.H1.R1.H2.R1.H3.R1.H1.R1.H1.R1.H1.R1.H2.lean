import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1

-- Credit: @HilbertsProgram42, with OpenAI Codex
-- H2 of #308317.  The resolution checker and soundness lemmas below are
-- adapted from that reduction by @bigdegenenergy. The certificate is new.
-- It is a dependency-trimmed reverse-unit-propagation trace from CaDiCaL
-- compiled to binary resolution. No external solver is trusted by Lean.
namespace R45Cert059
private def sat (a : Nat → Bool) (p n : Nat) : Prop :=
  ∃ v, (p.testBit v = true ∧ a v = true) ∨ (n.testBit v = true ∧ a v = false)
private def validCl (a : Nat → Bool) (c : Nat × Nat) : Prop :=
  (c.1 &&& c.2 = 0) ∧ sat a c.1 c.2
private theorem land_comm_local (x y : Nat) : x &&& y = y &&& x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_and, Bool.and_comm]
private theorem lor_comm_local (x y : Nat) : x ||| y = y ||| x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_or, Bool.or_comm]
private theorem testBit_eq_false_of_land_zero {x y : Nat} (h : x &&& y = 0) {v : Nat}
    (hx : x.testBit v = true) : y.testBit v = false := by
  have h0 : (x &&& y).testBit v = false := by rw [h]; simp
  rw [Nat.testBit_and, hx, Bool.true_and] at h0
  exact h0
private theorem exists_pow_two_of_land_pred_zero :
    ∀ d : Nat, d ≠ 0 → d &&& (d - 1) = 0 → ∃ v : Nat, d = 2 ^ v := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro hd hland
    by_cases h1 : d = 1
    · exact ⟨0, h1⟩
    have hmod : d % 2 = 0 := by
      apply Classical.byContradiction; intro hodd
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
    rw [hdk, hv, Nat.pow_succ, Nat.mul_comm]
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
private theorem resDir_sound {a : Nat → Bool} {c1 c2 : Nat × Nat}
    (h1 : validCl a c1) (h2 : validCl a c2)
    (hd2 : c1.2 &&& c2.1 = 0) (hd1ne : c1.1 &&& c2.2 ≠ 0)
    (hpow : (c1.1 &&& c2.2) &&& ((c1.1 &&& c2.2) - 1) = 0) :
    validCl a ((c1.1 ||| c2.1) ^^^ (c1.1 &&& c2.2), (c1.2 ||| c2.2) ^^^ (c1.1 &&& c2.2)) := by
  let d1 := c1.1 &&& c2.2
  have hd1def : d1 = c1.1 &&& c2.2 := rfl
  change validCl a ((c1.1 ||| c2.1) ^^^ d1, (c1.2 ||| c2.2) ^^^ d1)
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
private theorem BTree.all_mkD {α : Type} {P : α → Prop} {a : α} (ha : P a) :
    ∀ d, (BTree.mkD a d).All P
  | 0 => ha
  | d + 1 => ⟨BTree.all_mkD ha d, BTree.all_mkD ha d⟩
private theorem BTree.get_all {α : Type} {P : α → Prop} :
    ∀ (t : BTree α), t.All P → ∀ k, P (t.get k)
  | .leaf v, hv, _ => hv
  | .node l r, ⟨hl, hr⟩, k => by
    unfold BTree.get
    cases Nat.beq (Nat.land k 1) 0
    · exact r.get_all hr _
    · exact l.get_all hl _
private theorem BTree.set_all {α : Type} {P : α → Prop} :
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
private theorem mem_filterMaskAux {α : Type} :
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
private theorem mem_filterMask {α : Type} {m : Nat} {cs : List α} {x : α}
    (hx : x ∈ filterMask m cs) : x ∈ cs := by
  rcases mem_filterMaskAux cs [] m x hx with h | h
  · exact h
  · cases h
private def loadTreeAux {α : Type} : BTree α → Nat → List α → BTree α
  | t, _, [] => t
  | t, idx, c :: cs => loadTreeAux (t.set idx c) (idx + 1) cs
private theorem loadTreeAux_all {α : Type} {P : α → Prop} :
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
private theorem loadTree_all {P : (Nat × Nat) → Prop} {depth : Nat} {cs : List (Nat × Nat)}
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
private theorem runChain_sound {a : Nat → Bool} {bits mask perChunkM1 : Nat}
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

private abbrev Cl := Nat × Nat
private def checkOut (t : BTree Cl) (off : Nat) : List Cl → Bool
  | [] => true
  | (p,n) :: l =>
    match t.get off with
    | (p',n') => Nat.beq p p' && Nat.beq n n' && checkOut t (Nat.add off 1) l

private theorem checkOut_sound {a : Nat → Bool} {t : BTree Cl} (ht : t.All (validCl a)) :
    ∀ (cs : List Cl) (off : Nat), checkOut t off cs = true → ∀ c ∈ cs, validCl a c
  | [], _, _, _, h => by cases h
  | (p,n)::l, off, h, c, hc => by
    unfold checkOut at h
    obtain ⟨p', n', he⟩ : ∃ p' n', t.get off = (p',n') := ⟨_,_,rfl⟩
    rw [he] at h
    simp only [Bool.and_eq_true, Nat.beq_eq] at h
    rcases List.mem_cons.mp hc with heq|hm
    · rw [heq, h.1.1, h.1.2, ← he]
      exact t.get_all ht off
    · exact checkOut_sound ht l _ h.2 c hm

private def runSteps (out : List Cl) (bits mask perChunkM1 : Nat) (t : BTree (Nat × Nat)) (st : BitStream)
    (steps : Nat) (chainFuel : Nat) : Bool :=
  match steps with
  | 0 => checkOut t 2048 out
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
              runSteps out bits mask perChunkM1 (t.set dst (p, n)) st3 s chainFuel
private theorem runSteps_sound {out : List Cl} {a : Nat → Bool} {bits mask perChunkM1 : Nat} :
    ∀ steps t st cf, t.All (validCl a) →
      runSteps out bits mask perChunkM1 t st steps cf = true → ∀ c ∈ out, validCl a c
  | 0, _, _, _, ht, h => by exact checkOut_sound ht out 2048 h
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
              exact runSteps_sound s _ st3 cf (t.set_all ht dst (p, n) hcl) h
private def goalFor (cs ds : List (Nat × Nat)) : Prop :=
  ∀ a : Nat → Bool, (∀ c ∈ cs, validCl a c) → ¬ ∀ c ∈ ds, validCl a c

private def input :
    { data : List (Nat × Nat) × List (Nat × Nat) //
      OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 = goalFor data.1 data.2 } := by
  refine ⟨(_, _), by
    unfold OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 goalFor validCl sat
    rfl⟩

private def base : List Cl := input.val.1 ++ input.val.2
private def cert (prev out : List Cl) (m steps : Nat) (ws : List Nat) : Bool :=
  match loadTree 12 (filterMask m (base ++ prev)) with
  | none => false
  | some t => runSteps out 12 4095 127 t (.mk 0 0 ws) steps 96

private def Consequence (cs : List Cl) : Prop :=
  ∀ a, (∀ c ∈ base, validCl a c) → ∀ c ∈ cs, validCl a c

private theorem start : Consequence [] := by
  intro _ _ _ h
  cases h

private theorem extend {prev : List Cl} (out : List Cl) (m steps : Nat) (ws : List Nat)
    (hp : Consequence prev) (hc : cert prev out m steps ws = true) :
    Consequence (prev ++ out) := by
  intro a ha c hm
  rcases List.mem_append.mp hm with hin|hin
  · exact hp a ha c hin
  have all : ∀ x ∈ filterMask m (base ++ prev), validCl a x := by
    intro x h
    exact (List.mem_append.mp (mem_filterMask h)).elim (ha x) (hp a ha x)
  unfold cert at hc
  cases h : loadTree 12 (filterMask m (base ++ prev)) with
  | none => rw [h] at hc; cases hc
  | some t =>
    rw [h] at hc
    exact runSteps_sound (out := out) (a := a) (bits := 12) (mask := 4095) (perChunkM1 := 127)
      steps t (.mk 0 0 ws) 96 (loadTree_all all h) hc c hin

private theorem closeCase {prev : List Cl} (hp : Consequence (prev ++ [(0,0)])) :
    OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
  rw [input.property]
  intro a ha hb
  have all : ∀ c ∈ base, validCl a c := by
    intro c h
    exact (List.mem_append.mp h).elim (ha c) (hb c)
  obtain ⟨v,hv⟩ := (hp a all (0,0) (List.mem_append_right _ List.mem_cons_self)).2
  simp at hv

private def out0 : List Cl := [
(0,0x40000000000800000000000000000000),
(0,0x4000000000000000000000000000000800000000000000000000),
(0,0x100000000000000000000000000408000000000000),
(0,0x200000000000000000000000080000000000000000),
(0,0x2000000000000000000000000000000000080000000000000000),
(0xc200c600020000000000,0),
(0x90800000000,0x2010000),
(0,0x20000000000000000000000000000000000000000000080000000000000000),
(0,0x10000000000000000000000000000000000000000000000408000000000000),
(0x9080000000000000000,0x201000000000000),
(0xc080400000008280000,0x100000000000010000),
(0x10806000000020e0002,0x10000000000010000),
(0x800000000000e0000,0x8010000000000000000),
(0x600000000000000,0x80000),
(0x800000009800,0x88020000000000),
(0x180000041c00000,0x4000000000000),
(0x100000009000000,0x20100000000),
(0x10000,0xc03000000000000000000000000000000000000000000000000000000000000000),
(0x9000100000000000000,0x2010000),
(0xe0000000000080000,0x8010000),
(0x9080000000000080000,0x2010000),
(0x6000000,0x10100000000),
(0xc000500000008000900,0x10000),
(0x9080000000000000000,0x1000000080000),
(0x8600800000000,0x8042000000000000),
(0x10c0000000000000000,0x401000000000000),
(0x600a0000200800000000,0x80000000000),
(4,0x290000000000),
(0x6000000,0x8000000000000000000000800000000),
(0,0x10000000300010000),
(0x2060000000002000000,0x8010000),
(0x1801100000000,0x500000000000000),
(0x8401800000000,0x404000000000000),
(0x1c000000100,0x8000),
(0x8250000000000810,0),
(0x8050000008100000,0x80000),
(0xe0000000800000000,0x480000000000),
(0x2009700900000000,0x400000000000000),
(0x100000000000000008050000008000800,0x90000),
(0,258),
(0,0x802),
(0,0x804),
(0,0x8040),
(0,0x1080),
(0,0x8080),
(0,0x30000000000000002),
(0,0x50000000000000004),
(0,0x90000000000000000),
(0,0x1010000000000000100),
(0,0x8010000000000000800),
(0,0x480000000000000040),
(0,0x880000000000000080),
(0,0x10080000000000001000),
(0,0x80080000000000008000),
(0,0x300000000000000000002),
(0,0x900000000000000000000),
(0,0x10100000000000000000100),
(0,0x80100000000000000000800),
(0,0x9000000000000000000000000),
(0,0x48000000000000000000000040),
(0,0x88000000000000000000000080),
(0,0x1008000000000000000000001000),
(0,0x8008000000000000000000008000),
(0x2060006,0),
(0x2120012,0),
(0x4420042,0),
(0x6020002,0),
(0x24022002,0),
(0x2840084,0),
(0x82048004,0),
(0x42104010,0),
(0x82108010,0),
(0x4a000a0,0),
(0xc200820,0),
(0x24202020,0),
(0x4c000c0,0),
(0xc400840,0),
(0x6800080,0),
(0x42804080,0),
(0x20600000006,0),
(0x21200000012,0),
(0x44200000042,0),
(0x60200000002,0),
(0x240200002002,0),
(0x28400000084,0),
(0x820400008004,0),
(0x421000004010,0),
(0x821000008010,0),
(0x4a0000000a0,0),
(0xc2000000820,0),
(0x242000002020,0),
(0x4c0000000c0,0),
(0xc4000000840,0),
(0x68000000080,0),
(0x428000004080,0),
(0x206000000000006,0),
(0x212000000000012,0),
(0x442000000000042,0),
(0x602000000000002,0),
(0x2402000000002002,0),
(0x284000000000084,0),
(0x8204000000008004,0),
(0x50000000000850,0),
(0x4210000000004010,0),
(0x8210000000008010,0),
(0x8010000000008810,0),
(0x4a00000000000a0,0),
(0x420000000000820,0),
(0x2420000000002020,0),
(0x8020000000008820,0),
(0x4c00000000000c0,0),
(0x140000000000940,0),
(0x440000000000840,0),
(0x680000000000080,0),
(0x4280000000004080,0),
(0x18000008180000,0),
(0x28000008280000,0),
(0x108000009080000,0),
(0x50000008500000,0),
(0x8010000088100000,0),
(0x42000000c200000,0),
(0x8020000088200000,0),
(0x140000009400000,0),
(0x44000000c400000,0),
(0x18081800000000,0),
(0x28082800000000,0),
(0x108090800000000,0),
(0x50085000000000,0),
(0x8010881000000000,0),
(0x4200c2000000000,0),
(0x8020882000000000,0),
(0x140094000000000,0),
(0x4400c4000000000,0),
(0x8180018000000000000,0),
(0x8280028000000000000,0),
(0x9080108000000000000,0),
(0x8500050000000000000,0),
(0x88108010000000000000,0),
(0xc200420000000000000,0),
(0x88208020000000000000,0),
(0x9400140000000000000,0),
(0xc400440000000000000,0),
(0x81800000018000000000000,0),
(0x82800000028000000000000,0),
(0x90800000108000000000000,0),
(0x20202020002,0),
(0x40204020002,0),
(0x20402040004,0),
(0x21002100010,0),
(0x42004200020,0),
(0x44004400040,0),
(0x28002800080,0),
(0x60006000000,0),
(0x420042004000,0),
(0x820082008000,0),
(0x240024002000,0),
(0x202000002020002,0),
(0x402000004020002,0),
(0x204000002040004,0),
(0x210000002100010,0),
(0x10000008100810,0),
(0x420000004200020,0),
(0x20000008200820,0),
(0x40000008400840,0),
(0x280000002800080,0),
(0x480000004800080,0),
(0x100000009000900,0),
(0x600000006000000,0),
(0x4200000042004000,0),
(0x8200000082008000,0),
(0x40000000c000800,0),
(0x2400000024002000,0),
(0x8000000088008800,0),
(0x202020200000002,0),
(0x402040200000002,0),
(0x204020400000004,0),
(0x210021000000010,0),
(0x10081000000810,0),
(0x420042000000020,0),
(0x20082000000820,0),
(0x440044000000040,0),
(0x40084000000840,0),
(0x280028000000080,0),
(0x480048000000080,0),
(0x100090000000900,0),
(0x600060000000000,0),
(0x4200420000004000,0),
(0x8200820000008000,0),
(0x4000c0000000800,0),
(0x2400240000002000,0),
(0x8000880000008800,0),
(0x8080808080000,0),
(0x10081008100000,0),
(0x20082008200000,0),
(0x40084008400000,0),
(0x100090009000000,0),
(0x8000880088000000,0),
(0x8080008000008080000,0),
(0x8100010000008100000,0),
(0x8200020000008200000,0),
(0x8400040000008400000,0),
(0x9000100000009000000,0),
(0xc00040000000c000000,0),
(0x88008000000088000000,0),
(0x8080008080800000000,0),
(0x8100010081000000000,0),
(0x8200020082000000000,0),
(0x8400040084000000000,0),
(0x9000100090000000000,0),
(0xc0004000c0000000000,0),
(0x88008000880000000000,0),
(0x80808080008000000000000,0),
(0x90009000100000000000000,0),
(0x880088008000000000000000,0),
(0xc000c0000000400000000000000,0),
(0x8800880000008000000000000000,0),
(0x200020002000000,0),
(0x400040004000000,0),
(0x80008000800,0),
(0x8000000080008000000,0),
(0x10000000000000000000000000000,2),
(0x200000000000000000000000000000,4),
(0x10000,0x80000),
(0x8000000000000000000000000000000,0x90000),
(0x8000000000000000000000000090000,0),
(0x80000000000000000000000000000000,16),
(0x1000000000000000000000000000000000,32),
(0x20000000000000000000000000000000000,64),
(0x400000000000000000000000000000000000,128),
(0x100000000000000000000000000000000000000,2),
(0x2000000000000000000000000000000000000000,4),
(0x10000,0x80000),
(0x80000000000000000000000000000000000000000,0x90000),
(0x80000000000000000000000000000000000090000,0),
(0x800000000000000000000000000000000000000000,16),
(0x10000000000000000000000000000000000000000000,32),
(0x200000000000000000000000000000000000000000000,64),
(0x4000000000000000000000000000000000000000000000,128),
(0x1000000000000000000000000000000000000000000000000,2),
(0x20000000000000000000000000000000000000000000000000,4),
(0x10000,0x800000000),
(0x800000000000000000000000000000000000000000000000000,0x800010000),
(0x800000000000000000000000000000000000000000800010000,0),
(0x8000000000000000000000000000000000000000000000000000,16),
(0x100000000000000000000000000000000000000000000000000000,32),
(0x2000000000000000000000000000000000000000000000000000000,64),
(0x40000000000000000000000000000000000000000000000000000000,128),
(0x10000000000000000000000000000000000000000000000000000000000,2),
(0x200000000000000000000000000000000000000000000000000000000000,4),
(0x10000,0x800000000),
(0x8000000000000000000000000000000000000000000000000000000000000,0x800010000),
(0x8000000000000000000000000000000000000000000000000000800010000,0),
(0x80000000000000000000000000000000000000000000000000000000000000,16),
(0x1000000000000000000000000000000000000000000000000000000000000000,32),
(0x20000000000000000000000000000000000000000000000000000000000000000,64),
(0x400000000000000000000000000000000000000000000000000000000000000000,128),
(0x20000000006020000,0x1010000000000000000),
(0x8030000000008800,0x300000000000000000),
(0x80a8038000006060000,0x8080000),
(0x1000100000000,0x500050000000000),
(0x202b000900000004,0x90000000000),
(0,0x10000000000090000),
(0x30e3000100000000,0x480000000000),
(0x20a1002100000000,0x80000000000),
(0x400000004000000,0x1010000000000010000),
(0x2602000011060104,0x8000008000000),
(0x40a26020000010e0104,0x4000000000c000000),
(0x40000000000000000000000000000000000000000000000000000020000,0x10000000000000000000000000000000000000000010000000200010000),
(0xa021002100000000,0x10000000000),
(0xa421002101040904,0x800000000),
(0x802000a000000000000,0x10000000000010000),
(0x1000000010000000,0x200000080000001020),
(0xa0000000860080000,0x600000080000000000),
(0x1600100000000,0x44000000000000),
(0x2840000000000000000,0x280000000000),
(0x60200000002010c0000,0x80100000000),
(0x80008000000,0x10000000000000000),
(0x400000000000000,0x10100000000010000),
(0x2020202000000000000,0x8010000),
(0x2220202000101060000,0x10100000000010000),
(0x28200000000109000000,0x10100000200030000),
(0x22220202000101040100,0x10100000202010000),
(0x6020202000101040000,0x1010100000004010000),
(0x40000000000000000000000000000000000000000020000000002060000,0x10000000200010000),
(0x2008210000000000000,0x21000000000000000000),
(0x201200000000010e0100,0x10000000004000000),
(0x2120010000088200000,0x10100000000010000),
(0x42120210000000000000,0x20000000000000),
(0x60000000000040000,0x1010000000100010000),
(0xc00000000000c0000,0x10000000000000000000000000000000000000000000004400000000000000),
(0x4100000059040100,0),
(0x120700000108040000,0x1010000000000030000),
(0x40100000000040000,0x10000000000000000000000000000000000000000000010000000000010000),
(0x40000000000040000,0x30000000000010000),
(0x40000000006040000,0x10000000000000000000000000000000000000000000010000000000010000),
(0x1000000000000000000000000000000000000000000010c400800,0x500000800030000),
(0xe00180000082c0000,0x1000100000000000000),
(0x11840104,0),
(0x40000000000040000,0x10100000002210000),
(0x2120000000088200000,0x10100000000010000),
(0x100100000108040000,0x8000000000800000000000000000000000000000001010008000000030000),
(0x40000,0x1010000000102010000),
(0x100100000000040000,0x1010000000802010000),
(0xc400000000032000080,0x1000000000100000000000000000000000000000000000000c010800000000),
(0x100000009000000,0x8000000000000000000000000000000000000000001010400000000010000),
(0x20000,0x1010000000001010000),
(0x2a00000008002a0000,0x10000000000),
(0xa01080000410a0000,0x20000000000000),
(18,0x12000000000),
(0x20200000012,0x10000000000),
(0x9000000000001020002,0x10000000000010000),
(0x10000000000000000000000000000000000000000000029001000000020000,0x100000b0000010000),
(0x1000100000009000100,0x10000000000000000),
(0x90a01400000030e0904,0x8000000),
(0x10a01000000010e8904,0x200a8000000),
(0x10000000000000000000000000000000000000000000069101000000024100,0x100000a0000010000),
(0x100000000200000,0x10000000000010000),
(0x60008000000220000,0x10000000000010000),
(0x10000000000000000000000000000000000000240000100000800,0x500000800010000),
(0x8000108080800,0x524000800070000),
(0x60000000800000000,0x10000000100010000),
(0x1040000000000000000,0x10000000004010000),
(0x100000000000c000000,0x10000000000010800),
(0x2060000000000000000,0x10000080100010000),
(0x40004a00000,0x90200000000),
(0x1040000000008200000,0x10000000000010000)]
private def ws0 : List Nat := [
0x6516a16103895c00009008e13680d0009499489471bd0c601c0aa14180c0002a020514601c09914780b0002a006706519480a00029306680900029f9472940ab80800001d01901b11680700026629e29a29d2991099540009499481d321a21906180600029f9472770ab80500029f9472590ab80400025806680300029f9472780be80200029f9472440be80100094729f28d94d00094729f27194c00094729f25494b00094729f23d94a00094729f00594900094729f00494800029f23c947,
0x2a094894994781496896903f0632270f400296a00094994881496803f03b03d81180701c1bd9690009499488142251d301b03903c03e11616a0389680000160181368140002a001d01b2028130002632659548120002a003f03d1df8110001321350718100002a00750761d81da05e80f00094a94994823e01901a1bd80e00094a2a023e01901a20513d0169600002a008d08e19495f0009499482a095c80906495d1ab03f03b03d16195e00003903c20a95d0009499482a02261bd03903c03e,
0x231329760002a080a80e0660681948180009479480190aa09097380a80e1b206497400094709008f0aa01a0190910ac96013d0680640151b19730002a094701a01981696f96d06706508f0901940910ac13d2240159720002a01ba20501c81700094994803d03e1ab8160009482a080e22580906803f03b03d16196f00001d01b14781500096c01901a95e06806780e96d0002a094994881496b80906806422c12995d03b01b01c1ab96c0002a094981496a06706522c12903c01c22696b000,
0x2a094794829f9491ba0031b122496002402202397c0250da00b0130f91ae08b08005015e97d0002a094822420e97b1f11f316e05c04097905e1ad1ac1f00bc97c0009472a029f1ba00309c0a519120608006b1bb0f700b97b0009472a094829f1ba0031b120e20a04704622422505e05597601f02597802202397909c0a519118f08006b1bb0f800b97a0001f31791f20a19790002a013314e8192040a20a517c97800006d08616381900094929f9481b10da00b00c0f90fa08b06b163135086,
0x2060f908c0141bc9850009472a094822f22481c1ba00220516e20f81b04304009817914e0990a197d1910f108008518798400094829f05f05a05d0460e20e400c81c00016e17c04381b00029f9472a094901a0190ab97e0930ad97f81a1c001601813798100006606806418b81a0009479492a00ad09301a0190920ac13d0150161c01ba06897f00029f9472a001a0190ab8180910920ac96013d06606806401501620e18120a22404604797a97d13308108519216009904004e05516f97e000,
0x3926426723f81d0ab98a16a03826820e0160ad22798b00094a94994794829f2a001a0191ab03922581623f81d0ab0aa08f0901a520e0180382050dc00100298809616e05a0e200b00c0e306098908307e0891921030ff0b298a0001c61620729890002a019116d08007e06e05215c98800094994824103c03b1ab81d00029f94794a94d23f0ab98528f24129197298600029f9472a001a0190ab9810aa08f0909748180180910ac20513d0660680640151ba9840970960a514e191024023080,
0x23f81d0ab2251ab03998b07716a0aa08f0901a501822f20507998e98f05216d10c09602113e9900009472a029f94994822f0dc0011a516a0e300b0da0e202505a10f16e02102209709614a98f00094a94729f9499482a00dc0010191a501801a1ab22523f81d01522408807e98d0e300b0da0e201f02505a12f1e102198e00094729f9482a00dc00216a05205916d0e209600c16e0e41c205701f02411b98d0002a094726426703826801622f2270ad81e00029f94a9489499472a001a0191ab,
0x20d17504717b0a80a799626a26b26c1f518108807216399700094894929f2a02270471c008907e05e05f1372081e50690250da00c1c21030ff02499504416d15e0b207218c99600010e10d02105313b20c0b299500001601813781f0009472a001999003f9919920930ad22701601813799300029f94794a2a099003f01a01981623f81d0ab17a22f09109201613d99200029f94794a2a099003f01a01981623f81d0ab08f09017a22f09101613d99100029f94a9499479482a081e01a019816,
0x26999a1ab1e404326a26b26c18106e07218415e09d05005204417799b00094a2a094794829f94901913728c01a81f1c022723f81d24224305f05e99705599820816a04728b28a99918b08906915315408805c0fa10e00a0220d899a0002a006e07215e16305007010e02102212c99900094a94994894701901a0c926913d23f81d24224304104304226a26b26c1f518106e07218415621016309d0a708721d15408499800094a9499489472a001981f22705f01a0c926913d1c023f81d242243,
0x9932422430ab04399e05005c8201ba0ac18b06e07215e9a000007e08915182000094a9492a094794829f0ad01909309081f22704304101a1ab22599b0151c098623f81d9932422430ab99c0ac1ba07e08399d23b07215e05204423a1e72382370e30e200b99e00020a18a04409920b99d0002a029f94822704304122520d17517b0890880460a820f1630a407208b1ee19001f1c200c0bc0f099c00029f94a2a09479499480ad01a01909309081f1c022798623f81d9932422430ab13d0c9092,
0x29f00a00c0eb82200094a94794994829f08907e23f01901a81d24224382020b06182115e18120a08b06a23915718a08809a1f82302380252370da0fa00c9a300029f94a9479492a094899b0ad01a01909309081f1c022798623f81d9932422430ab2251ab9a020816a25204604704425116e16d25009c24f0de82118b07e08908382015e18a05c08b09a0b217b1900d410301e0bc1ac9a200006e07215e82100029f94a9489492a094701a0191ab99b0150ad09309081f1c022798623f81d,
0xda0220251ae0bb81b1f20a89ac00094a9492a001a1c023f01981d2422430721630700889a99ab00004304716a82500094a9492a094701a1c008907e23f01981d24224382329582429729682082114f0589a90002a012c12f02482400029f94a9492a09470ad01a01909309081f1c008907e2279a205e05f99b01598623f81d9932422430ab9a305024704416a17520a0410430ac0721630700889a50538231742450992461fd9a70002a094829f0fc0fe00a8230002a08221c201f02411b9a5,
0xff00a82700094a94929f9472a098623f01901a81d9932422430ab0930900ad81f2271c099b0159a205f05e8258269ae1ba0ac20d18b06e0728210700502471330249af0878241c224600a2450fc9b00009479492a000115604116e0e10a401019c0fc0b99af00029f9499472a094a23f01901a81d9869932422430ad09309081f1c02279a205f05e0ab8258260899a79ab08820a9ac2399ae00016315708b82600094a2a094729f94894901981f22723f01a81d1f818f2382370fa00a00c0d8,
0x29f9470c183b0009470c083a0009470bf83900029f9470be8380009470bd83700029f0b183600029f0b083500029f0af83400029f0ae8330009470ad8320009470ac83100029f9470ab8300009470aa82f0009470a982e00029f00c82d00029f00b82c00029f00a82b00094700382a00094700282900094700182800029f94794a9492a001a1c098623f01981d9932422430ab9b020e06e07282107019124782708908719416215609209c0500510411729b20009472a029f8242462450fc,
0x85b0009490e985a0009490e88590009480e78580009480e68570009480e48560009480e28550009490e18540009499480e08530009490df8520009480de8510009480dc8500009480db84f0009499480da84e0009490d884d0009490d684c0009490d584b0009490d484a0009490d38490009480d18480009480d08470009480cf8460009480cd8450009490ca8440009499480c98430009490c88420009480c78410009480c684000029f0c583f00029f0c483e00029f0c383d00029f0c283c,
0x2a01308790002a012f8780002a012c8770002a01298760002a01278750002a01268740009481088730009499481078720009492a01068710002a010587000094910486f0002a010386e00094910286d0009492a010186c00094910086b0002a00ff86a0009480fe8690009480fd8680002a00fc8670009480fa8660009480f88650009490f58640009499480f48630009490f38620009480f28610009480f18600009480f085f0009499480ef85e0009490ed85d0009490ec85c0009490ea,
0x9489491ab8990009481a98980009491a88970009491a78960009481a68950009481a58940009491a38930009481a28920002a01a18910002a01a08900002a019f88f0002a019e88e0002a019d88d0002a019b88c0002a019a88b0002a019988a0002a01968890002a01948880002a01928870002a01918860002a01698850002a01688840002a01678830002a01668820002a01658810002a01648800002a016187f0002a015f87e0002a015d87d0002a013487c0002a013387b0002a013187a,
0x8b90009491cf8b80009481ce8b70002a01cd8b60009491cc8b50002a01cb8b40009491ca8b30002a01c98b20009481c88b10009481c78b00009491c58af0009481c48ae0002a01c28ad0009491c18ac0009492a01c08ab0009481bf8aa0009481be8a90009489491bd8a80002a01ba8a70009491b98a60009481b88a50002a01b78a40002a01b68a30009491b58a20002a01b48a10009481b38a00009481b289f0009491b089e0009481af89d0009491ae89c0009481ad89b0009481ac89a000,
0x2a02228d80002a02218d70002a02208d60002a021f8d50002a021e8d40002a021c8d30002a021b8d20002a02168d10002a02158d00002a02138cf0002a02118ce0002a020e8cd0002a02068cc0002a02058cb0002a02028ca0002a02008c90002a01ff8c80002a01fe8c70002a01fb8c60002a01e08c50002a01df8c40002a01de8c30002a01dd8c20002a01dc8c10002a01db8c00002a01d88bf0009491d78be0009492a01d68bd0009481d58bc0009481d48bb0009489491d38ba0002a01d0,
0x9472858f80009472848f70009472818f600094727c8f50009472798f400094c2748f300094c2738f200094c2728f100094726d8f00009472698ef0009472628ee0009472618ed00094725e8ec00094725a8eb00094b2578ea00094b2568e900094b2558e80009472538e700094724f8e600094724e8e500094724d8e400094724a8e30009472458e200094a2408e100094a23f8e000094a23e8df0009472378de0009472328dd0002a022f8dc0002a02278db0009492268da0009482258d9000,
0x9b08cd8258ab9b218120a26c046a8c07e0890880698868d988705e09909aa8f01584326b8ef26a1e502584e82d86a86e0b2a90000a8e84d14d82b0b686ea8f0008d90248cc8ad87812487a0220271ef1f20550bb15489c05ca8e00001a01913d84326b09e8ef14e26a0241e587887a027a8d0009b09868e001901a81d99324224383088809109283113d8a7015a8c00094729c90000094729b8ff0009472988fe0009472958fd00094d2908fc00094d28f8fb00094d28e8fa00094728a8f9000,
0x8e081d993242243830a96089a94a970008308cd82588809109283122481ca9518197a97d08587ba9600006e82188604e09c099179a9500001901a8438e081d8cd82507e088886a9382da9284e09a01f8878780692971818618218fd296a9400008807e8e001901a81d8698668e2821070247824246a9300007e01901a8438e081d8cd82582da9184e06901f1818618788218e2246247a920008cd8d905e82d84e01f0258cc87a23001e08b2108a90bca910008308e001901a81d986993242243,
0x82f09689f16e07207004326a15e82326b2478e226c246120a9c0009868e001901a81d9932422438309b08cda98a9782f08fa9a07e0890888868d909605f05e16e81b234043098a9314e82d02484e8788cc0250290bc13e1f22330a18dd88714b06901e8608a9072a9b00001a9868e001981d9932422439b0a98a9708f82f83088809183113d015a9909688608006e07d0f90f782ca9a0008cd22481c88816e984043a95a9900083080e8cb088092888a9800001901aa9082984301582a9b0986,
0x5e06005985faa200082513816a03704689a15305e053170aa10009b09868e001901a81d993242243830a9b016901888088a9e80eaa000009109213d90100001901aa9b0168438290189b09868e081d99324224383007e089088886a9ca9d18112406902688784e82d86a86e0b2a9e0008e001901a81d8cd82507e8860880890168438290180720708218232478e224612012d06903788713809aa9d0009868e001901a81d9932422438309b08cd0888d905f07e886089a9b0168438ef829018,
0x825aa7000aa09868e001901a81d9932422438309b08cd016018aa307e0899030830698d922b05f05e043826aa600088684382988709a90282d84e02503213813f09690300086e86a0b290200001901a016843829901018aa09868e081d9932422438309b08cd80e08388786c006aa208f81f8250a009e138aa103789a05f05e15304005317faa300001901a01684382986c0069868e081d9932422439b08308878da8f8018aa08cd9601f60a009e28913c288024286aa182f84682d84e0251e5,
0x8988609909aaa8aaa05e05989905282082115e05c08b17b09faab04623920f15309624c1900a714e02487887a02702c24b1f989a8e32380bc8de0f6aac00083020a82f85582c82d0fbaab00083082605f046899aa917520a050821aaa00004605a05f83082f81c85517b82c82d0980e517f057aa90009868e001901a81d9932422439b0830aa0aa708388707e88609a089aa68cd04304706282520882f08f09626c236a8d16e23523305f8dd850aa80008cd80e8d907e05f05e88620f826096,
0x8430158e081d2422438cd825aa708387927e82a8da88720f15315716327d8f586d01384e86b01f02507caad88607109aaae1ef05505c89bab00000198e001a81d242243aa70838798ab82984301e8cd82527e82a8cb8da88705e05905211911d01f0298ac01385504620f15316327d8f586baad07187c283aae89b05c17b0a109f0a78cc06d8621878f607c28214faaf00082b0bb8628cc06caae00018106c8cc0f60bbaad0009868e001901a81d9932422439b0830aa0aa7083887aa68cd07e,
0xab7000ab208e01901a82e8430168dc08d8e081d83081681e03f03a85017582fab600007e81d24224388620f096ab417504782617b05e0948d9887083ab500090489905e05582615304306915aab400005005c8209040008e001901a81d8309869932422439b08cdaa0ab1888091092831901960015016224a8c82a81c20f09c88608006e1570f905e06205982c01485fab2000aa09868e001901a81d9932422438309b08cdaa6aac8ab8cb82a08f092ab004681c175ab1000aaf01901a8ab829,
0x12401f84e14282d0b3869abc00001901aab282e84301608d08e0158ca07e8308188e081dab62422438860898dcab705f05eab5088aba82a8de82f17504723917b9ab23809412488701f06984e1428610b3abb00001901a8430150168ca8188e081d24224307e088ab88dcab90430470ddaba0000160158ca0898188e001901a81d242243a9317b82d09584e8cc01fab900088682c84e0251ef09a0b4887861069ab800081d24224308e08d82e8308d9088083ab588704609417517b82f043850,
0x8f0961791f109417c0430470dd82c84e01f02912eac200008801901a8430168dc89905e05f07e8e081d242243886089abf072070abe824ac00430478540dd17401301409a84e8680250290b51f2ac10000890168e001901a81da9321082d09584e8cc01fac000007e8860898dc84320a860866047069887a9109aabf0000880709a9abe00001901aab282e84301608d08e0158ca8308e08188dcab6abb90489905fab508807e81d24224388608982a8de82fabc0709a9abd00001520a239238,
0x5489aaca0009068308ab147829015843ac900015315205a90800004306215b15705405a1529070008308e001901a81dab282e08d08e8438180150168ca8dcab6242243ac280e8da8ab8cba9808382a08f88787909401eac406c90517517b04790600081c15315a040905000ac317b05005c15115425d05504025c85111925b8ebac4000043047061175850154055ac3000830ab208d08e8188e001901a81dab624224382e8430168dc0158ca07e089886abb90489905f05e055ab5088abdac1,
0x7087188e82b0988aa148036ad60001f418909690a13902a90b0000ce82c8720cc07503212290a00009709e179ad300008a07418988e097ad2000909ad0ad1000acd0630678a886301d8298abad000009208dace01601d9019090008ab8cb832ace000906830acc01d8158ab832acd0008da906acbac9aca01601881e03903c10aacc00009309008e83281f8abacb0008a80838da906830ac90168438298f882e86c81408f0061f688b13d28906c09e0a02882861e204d04c1541e5170037048,
0x7322cadc90e24c24b1280320cc82c0ce03702a1398470b2ade00015415390d04d1a48bd04690e00003c03b8bd89403aadc00015415305d90d00081e28628890c00084082986c00682889f8d90718a90360358aa0ce82d00e0b787286807c23005e04b05617a1e2883042ad900087188e0b6ad8000830906ad101701c14182f08f09081514701684082ead68281f422b293ad281e2928fb1ea04004215407a0831511f511e90b051070ad388ead70008408298281471410630671f411ead290b,
0xad101c017830ae107f0888861fd89f8d902a0700560530ce15582c075872ae200026024c09288b09983108d09101c017906830ae08400168c614502a0ce82c0cc01f02987a8cc01e25f0a51498ec0a186b207075ae100088b0179068308298f886c8e3006ad824badf29307329289f1888fb0712898a903687a0161e290cae000001c0179068308c61280160321390cc02a82c0ceadf000ad101c01790683014182f08f09081514701684082882982ead6ad706906c88b86c8e3006ad8ad9088,
0x1ec09782591100003687a8cc01e0a513aae900082c0120b723005e06205985f91000088b07407688e86f86b0b6ae7000ade09288b08d091ad1017906830ae408a06c1890a590f293ad207429281f14488e8fb8dc03609f8251ecae60009068308c61f401690f000ade09288b099831ad101c017830ae2154ae315390d1a40450468d217804dae4000ade83108d091ad101c01790683007f0888861981fd8d92930a502a2920ce8fb82c0cc02913a1eb01605f8dcae3000ade09288b099831091,
0x1c8f026e26f2701f818f0a51eb16e02e0d782b0098ad0361aa042040154aef000083069188aee000ade08d092091ad101790683088b099aec82a8f082f86c8148e3ad88c68dc14507407329302a2928fb1e604626e26f27018f0a581b1eb16e0a10290411f907512315224b24caed000ade09288b09983108dad101c017906830ae601d8c68dc14529302a2920ce8fb82c0cc029ae7ae991188e07387207591086c829014aeb1aa11881caec0000430478502231a407005590daeb00009f149,
0x8daeeaed8328309060908148db86cad101780d83101c18806caf387182b0118ad03601f0d982caf41e6825aef0461aa8660ce11802a02f11487704e06f153af50008f58f227527687527e27d15404d0492122140b6af400086c8f583008d9068148db092091017af28f22752768751f727e07027d15415304d05f218af300083008d9068148db83109101c0171e6825046aef91218faf00a51ebaf200007007115991200089f86602e82b0d7af000083008d9068148db0171e6046825831091,
0x83081e91491501680d1e28d203cafc0008dc8db83291500003f03a17103c03e111914000ade09109208daeead1017906830aed09083280d81486c8db8e3af5088af706c1890a491315324c24b1408750738711860b6af900005f04605a17691300086c8f583008d9068148db83101c017af68f227527687527e27d15415390d04904a0468221128ad01faf700086c8e383008d9068148db01c01722c1e682507307704687115715382b24c04f8ad24b03614011709904016daf6000ade091092,
0x8fd01e15012d29629791b00091791591607e06890683020905f05e16e1728f290404d27582027604487411302ab0200091891791591608990683004391909083218214007201e02d02b22a0d782b0098ad0ce01f82c0cc91a0009150439160689068308c614629301e2928fb11704004217982005191900091791591606890683080d13622b1f51f414682f04302d02b29307811f1212929128fb04681c11191800001601d1f5917000ad101701cade09109208dafcaf9063067188916000906,
0x1f87802914919701e06a87ab0b00001f87802902809919883190683091606987a01e1490a109fb098328ad82b0bc0d702b1f88a9072b0a0008c6889078125207070b0900083013613a13982f02a0290ce0cc82c91e00009c0a519891d00091504391608907e0689068308d905f91c919090b041401f88e201e07212d150246247b0600090683013690c82f8f884091c0000908321f8823912b0400083191607e06890683018509909c917915918287b0204328691991a8f80901f8861140072,
0x1e027b149229168a782a0cc0ce82cb150000911988319068309239168098c68328ad82d0d91970bcb140008a71bc82a0140ce9230008090721f792200001591590683014902001e91f2248a787682a81c1eb8f28fb27529227680906518819792006d87ab1100090683013601581491509209181e91492100018519706a92000091608987a08306918591f0009152248a782a8321b181c889231070b0d00091509983190683001f878029b0a2248a7832b0b82a09f1b181c889231070b0c000,
0x906830b1808d08e95f14181380929301c80a8a89250009068308141369150151418760910928319218092932248a790906582a8321881b181c92409980b88b01e06a9231bc02a02d0148d920312d05e06f07b1d90130cc01f8461440bcb180000158312249158a782a81c1b183290909209190687683014502a0ce82c0cc87201f0290768cc0a523106fb11b0d0a292400083090681487809913601583109191d185b0cb1591f8a787682a8090cc90982c02a0ceb16000878015831906830,
0x9259160688309068091f727092613601514192126f8148c683209307e874922089831915b1c08808387501e0271fc12b0a802914384e0a482c82d1930ce86e8f00b826e22a1e80629270009259168098309069268148c609307e87422c9220890681360151419219158d991d05f05e048b1b1841971980692890a80a2875173027b061f21edb1602fb1c0008d905e05f09391d83013609914001e0271fc0a81f217302904314384eb040b3b1b00090683082e08d08e14181501c015843926,
0x1171ec118904b21b2382a92a01f02987892b00091608907e9068309261360151410919218310928149150d782b8ad01f92a0090d922a82c0722281f905e0590a118017109b91988a0a5b230000ce0cc82c92a0008320a80d71f907291222a2010bab2100092690683013601514192183181491592591606807e0898099229298c687401e02b83227b1fc0d70a882b86a8f427a15004304706216cb2000014087509906918492900008907e06884d82b8ad86a01f8f427a82004d04904a11c928,
0xb2c00008d90101c8310920919068308861f406e06f88eadf07108112a87203606b204b2b00027680906588e8728d907007505b04b1e19300008fb8f283108d09290683001d01b8768a782a8321b114592e92d29213680990991e02a0a509788e0740718cc92303692f00001d91501b08d09209190681e91492e00008d90627529227680906592492d00011504004e16db2600091691f07e92c000830906926136015141921b202928fb22c91607808907e0688149151e604682583101e02d02b,
0x81e04309f912889b33000b3083108d906830018915b310152248a782a83281c145b26021b32000018915017b3083108d90683090113901b0212248a7b2682a81cb3100008d8fbb2e01701890993101b015901b3000083108d09209190622487680929281e81103e1719310008fb8f208d092091906b2d01501691587692d81e914b2e00092f8fb8f283108d09209190683090180d13613901c91e02a82f2240a50970ce92a8401b182c029829b2bb2c29281e03e03d171b2d000930809275adc,
0x8d9065b3b0001f412a06a9340001e91e20409330008308a7146832b3800008d01b01c90193200008db33b3501b01c901b36000099b3290608d830b3313682fb301e213980d831224042040110b3401d90191e02a0a592a029b2604604517db35000099b3290608d830b3313682f8311b1224b301e281e13922c9158a704381c829b2684002902e92a87b02a912909066b34000099b32830906b3022c83108d0150162248a791582a8321b181c145b2602992a02a90906607906e88a0a516e81b,
0xb430009351e984a936042041b4185885782b0b884d148023b4200005105011511a85e02103382d0d2b4100085185305093600004004e05585193500081e81103e853b3e000906831b36b3c015016b38b3d000b3683108d092091906830932224b3801801d81490182f933b3009c13a03292a0cc02a82d84602fb3b1e405b04805517e10b050b3c000906831b36932b3801883008d81482f224933b3009c13a03292a0371b101d0cc82d84602f81082c8f284082981e04204027522d93480f276,
0x82c14881080f0980421e31e204893b00014187088d82b09809784614813a03303792a93a0008ca8a7832939000830b3d9061fa22eb4382893709008e83280d8148db0178ab81a07980984a07800d938b3e2929368fb043b42b4600090683003d05e2921588fb0421e293800090683081514701814184082f937000b3d90683001501622e1fa14791509008e8321418a70178288ab84a81a07907800d276b3e2758f2825935b4205b05e11515802102205c0428a187b84d85406e07382b008866,
0x8a813a07107007806e09688a8680bb84b1c300eb4d000b3d830906b4301880d888b4b01b01c84382e81408f82f82984603413a09788d13c0740730308668d98a807107006407806e8a927686a00684b00f0cb03112228991c1e28f203b275b4c000b43b3d90683022e1fab4693901801d80d14193782f82982e1b193a0738d9b4a0320cc82d84693bb4b0008d905505b03d08f82f83090680d13a1150960978f28fb1392752928098a802a0ce93082cb4a0001b11411fa22e03202f92a0cc037,
0x6b4e830b3d8ab81a07980907893c8d907387082b899906136b5006205904c1d285f1e217507282c81e0fb28c8f928bb5100083081a9151d121700e0b786a14606e0930a315c91318d03a15707db5000090683005e03f9382921d18fb82c1e28250410ee93c000b43b4b01b01c843829b4d8ab91582eb3d90683008f09013d1468c609e0a006607980907888d0738d905e938217b4e000b43b4b01b01c84382e829828b3d90683001881480d82f888b4c82b82d00787084e07407303103289f,
0x8907e0688238f427a82014f04993f00090683008e9268c6018b5500093d9068308141f487506993e000906830b3db43b4b01b01c8438298f882eb4d9158abb4e13681ab528888751f418b09328906a06e13d90c1958741e40a602105e03f05f16c10e04704415093d000830b3db43b4b01b01c843829b4d8abb4e81a84a00691582e82890607980907893c8d989907387082bb5181605005c2928581518fb8e206e24993318e24809a246139b52000b43b4b01b01c84382882982eb4d91584a,
0x7808907e84a8f527d1e9b5f0930a009e8151831878d991205fb600001851820b207286a868861007b5f00090683001701c14194200090683081514789d015b5d00090683082e08e92681501889d147015b5c00081eb5994182e9268ae01803f915b5b00081e90683081416a91503a94100081e90683003c03b8d985381582e093209b5900093d91690683022cb5581493e8c687501509308306914118283294081e03b16b91503ab5800007e87427b02101708392802393f07008212b940000,
0xb6700081e03f1e4b6600094294384a93d916089b6187a915068b5827690683081514714601503484382e006b638d9899073b648f203c275b6500083090681594289914701584382e13691591606894182590489a17b02309f8c9b6400093d916b5807880908906890683003f05f93805e2928fb82511517b05309f0a117fb6300090683082983281514784301594300093d906830083069b5c814b60829832b5db6100083093d916b58809906083069b5b2928fbb5c81491582506828027f942,
0x40154b6f00090609308e9442928fb9160890688308dd8f8006b6b01b1eab6d0201e2042040154b6e00083008e9060939442928fb82591606814822a0a8072b6a1832332891e290cb6d00081e03f03a16b94400008e093942906830b690150202331480a8b6a03f94103c899b6b0009160689068302922342358fb23682518322a072b6a000942916068906830b662928fb8251e204190c289b681f5088b69000068b6705f05e157b6800008907e06889985f90482d1ea17586a03404600f229,
0xb6194293d916b5807880908906890683091587a94384ab6509308e9442928fb825b6eb6f01502001f1411ea14890494516a85304605516e1181e90a402214c09f94600004104011a9450009160890689068308431e201b1ea042]
private def mask0 : Nat := 0x3004a0002004a005213ba0052035200000002005203520052933a03120312005f0002000200520312123a0002031200000002000200520352837b035203520000392a7f0400000000000000014000000000000000000000000000010100000400000057b06189f8112003710c10d6313200aa228001b315a003010410840000007ff6618c01830003ff6418c01830000bc2208401830000000000000000000000000000000000000000000000000000000000000002a0000000015af7bdb7cf0004848f263f5f00014a9fe40110fbf1521eab3edf00035affb849460008312f453ce1008d6ff01f86c2000f37601e06c6000f67e00f46c200000000000000000000000000000000000000000000000000000000000000000000000198000400000000000004dc00006ce798004f0000000000000000000000000000e47379c00e85cf678dffff9fb6f5ff79fcfde36bfee4fd73870e95ff80424ac70c843b
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
private theorem batch0 : Consequence (([] : List Cl) ++ out0) :=
  extend out0 mask0 555 ws0 start (by decide +kernel)


private def out1 : List Cl := [
(0x2040004,0x80100000000),
(0x8020000000000000,0x400200000000),
(0x9031800100000000,0),
(0x8020418009400100,0x1000),
(0x8008010000000000000,0x21000000000000000000),
(0x2041010408100000000,0x29000500080000000000),
(0x8011000100000000,0x210200000000),
(0x2600300002040084,0x8000008000000),
(0x200000000,0x280000000800),
(0x100000009000000,2),
(0x200000002,0x100800000000),
(0,0x10000000000010000),
(0x600000042000000,0x800a000000000004),
(0x860080000,0x804000000000),
(0x80000000060080000,0x440000000000000000),
(0x10c0002,0x80100000000),
(0x8030c0000,0x280000020000),
(0x20000000002,0x810000000000),
(0x108410c0000,0x80000000000),
(0x200b0000302900000000,0x80000000000),
(0x41800000,0x880200000000),
(0xa0000201a00000000,0x1000000000000000000),
(0x21200000000,0x120000000000000),
(0x801100000000,0x500000000000000),
(0x9000000000009000000,0x10000000000000000),
(0x8010021000108000000,0x2000000020),
(0x8411441000000000000,0x40000000000000000000),
(0x500000008000000,0x10002),
(0x200000000000000000000400300004000,0x12008010000),
(0x1042000000020000,0xc8000000),
(0x442000000020000,0x80090000),
(0x20024018000034020000,0),
(0x20000000002060000,0x20400000000000000000),
(0x10040104,0xa8000000),
(0x20034010000034020000,0),
(0xe0000082812060000,0),
(0x20000000004420000,0x40040000000000000000),
(0x490c0000010800000000,0),
(0x6000000,0x100000000010000000000000000008000000000000),
(0x20000000006020000,0x10080000000000000000),
(0x20000000000000000001000000000000,0x10000000000000000000000000000000),
(0x108000800000000,0x20100000000),
(0x20202060000,0x400000000000000000000000000000000000000000000000),
(0x8000a00020000,0x101000000000000),
(0,0x101000000080000),
(0x700000800000000,0x100000000),
(0x600000800000800,0x102000000),
(0x10c000000080000,0x4010000),
(0x10c060000080000,0x10000),
(0,0x1000100000000),
(0x60000000000,0x80000),
(0x10008060003000000,0x401000000000000),
(0x180010000,0x10201000000),
(0x108000000080000,0x22000000),
(0x100088a1000018000,0x1000000000000),
(0x130010000,0x88000000000),
(0x10c000800000000,0x41000000000),
(0x2008200a0000,0x100000000000000000000000000000000000000000000000),
(0x8104a10080,0),
(0x108000000080000,0x2010000),
(0x10c02890e020000,0x800200c0000010080),
(0x420000000016420000,0x80000000000000000),
(0x10c020908080000,0x400040000010080),
(0x8020800080000,0x401000000010080),
(0x4086008060a0000,0x203000089010000),
(0x10c0208000a0000,0x1000001010000),
(0x201a000a0000,0x1000000),
(0x100000000000000000000000000000000000000100010000,0),
(0xc0000002e0000,0x4000000000000000),
(0x800000000c000800,0x21040000),
(0x10c000868080000,0x10000),
(0x8000008080000,0x1600000001000000),
(0x82002280a0000,0x800000000000000082),
(0x1004100400000000,0x48000000000000000000),
(0x10c220068080000,0x410000),
(0x20080000600a8820,0x400000000000000),
(0x10010000b04100000000,0),
(0x1010cf0116e0a0000,0x400000801004000),
(0x100900108080000,0x10000000000000000000000000000000000000000050000000020000010002),
(0x108000008080002,0x10000),
(0x100f04108084000,0x10000000001000000000000000000000000000000040000000020000010000),
(0x114001000000,0x44200000),
(0xb000200016008000,0x1080030),
(0x800000000004c00000,0x80080000000000000040),
(0x202000002120000,0x100000000080000),
(0x8200280206028800,0x10001000000),
(0xa000c4002100440000,0x400000000000000000000000000000010044),
(0x202000002060000,0x1000000080000),
(0x10520000,0x200000000000000062),
(0x100010060000,0x480000000000),
(0x100016148000,0x23010029000020),
(0x210000002100000000,0x20000000090200000000),
(0x20202160000,0x40000000000),
(0x10c04c00000,0xa8000000000000000040),
(0x4c00000,0x800800000000000000c0),
(0x520000,0x200000000000000072),
(0x30003000,0xa0000000000),
(0x20046164000,0x80000000000),
(0x210028006946804000,64),
(0x10000104102120000,0x200000000000000072),
(0x2101480869c2844000,66),
(0x82100000,0x21000000000000000000),
(0x210108082946d64000,0x20010001000040),
(0x2860000,0x20400000000000000082),
(0x42004000,0x60000000000000),
(0x2840000,0x28000000000000000000),
(0x90006000f000,0x700000000000000),
(0x2101c4302186121100,0x221080001000040),
(0x104000048005000,0x400000401000042),
(0x21100c002d46125100,0x10a0001080040),
(0x210021132c0e500800,0x80040),
(0x8300898429800,0x42000000000000),
(0x800081e529800,0x20020001080000),
(0x21a021000001c00000,0),
(0x1002100004fd01000,0x100000062),
(0x42064000,0x120000000080000),
(0x1a16420000,0x200000000000000062),
(0x10021090e17460000,0x20000080062),
(0,0x290062),
(0x10021080e92260000,0x100020000000062),
(0x24002000,0x8100000000000000),
(0x10001000100000000,0x40000000000000000000000000000000000),
(0x82008000,0x2100000000000000),
(0x200000082008000,0x100000000080000),
(0x12001000102840000,0x8000000080000000000),
(0x80800080029000902a48800,0x100000000010020),
(0x100000000,0x100000008090062),
(0x109000000000000,0x100000000010000000000000000000000009010000),
(0x128080886008000,2),
(0x10000104100000000,0x4080000000000000040),
(0x282028200802840000,0),
(0xa0000004a40000,0x1000000000000),
(0x200c600c000,0),
(0x1000000c100000000,0x800000000000000c0),
(0xa40000,0x1000000000000000b4),
(0x410028002986a48800,0x10a0000000000),
(0x20000130262000,0xa0000010062),
(0x30020000,0x88000000000),
(0x120018124220000,0x2000000000000000000c000000000010000),
(0x42004000,0x1020000000000000),
(0x20086008000,0x10000000000),
(0x8000000092009000,0x20000000000000),
(0x140000082960000,0x20000000000000000082),
(0x1101000001c696c000,0x20080000000002),
(0x101000001b426e100,0x200a0000000020),
(0x12808082606c000,0x80000008000082),
(0x10108080926e60000,0x20020000000062),
(0x2000000064006000,0x8000000000000000),
(0x20002060000,0x480000000000),
(0,0x9090062),
(0xa00002006200f000,0x4000c0000000000),
(0x11c051000000000000,0),
(0x202002802aa00000,0x1000000000000000b0),
(0x20192031020e06420000,0x400000000000022),
(0x10003008a00c000,0x400040000000002),
(0x20000008200000,0x40020000000000000022),
(0x62000200620000,0x400000000022),
(0x202002802aa00000,0x200000000000000a2),
(0x100a1000000000000,0x1000000000000000b0),
(0x100a1000000000000,0x200000000000000a2),
(0x12121030e2ee20000,98),
(0x118051401804c00000,192),
(0x1002000080ea20000,0x101080062),
(0x10028000008008800,0x10000000000000000500000000080020),
(0x4129000100100000,0x100000000010000000000000000000020001010072)]
private def ws1 : List Nat := [
0xf2d42c78aa2782bc27a1f327d04127e31327f8ab0002c935d8a60a02b32c800d00f2d42c72c238d36709908c0768a736d29b2060868a92d72c68a804c04b32c8aa0000330341221421290a80a907e3098a90003672c900d35d2c800f2d42c72060862c209908c0762c52c60fa2f32d808034116324a2481411250a80811421240318a80002c935d8a60a02b32c800d00f2d42c72c238d36709908c0762311f307734f28928a30620c0a835b1422c60342d78a700035d2c939600f2b23768a6,
0x8af0a02cb8b034f28928a2fb3900771ae8b100009908c0762332c008616916809836e18a1fd04a01c1152fe01a8b00008ae38d36709908c35d2c932f1522ab0b329f15130a35601c0c71fd8af00038d36709908c07635d2c98a62c809f0a02b38ab36632f1541522ab08601300c2d52c71470bd0ba1458ad01e01d1420a830908133a04506d38806c29f1a31693560651168ae00035d2c980129f3561f336d04b29b1b208133a31a06d3648ad0000450403138010002c935d8a60a02b32c800d,
0x8b700004b04839511e8b600009907635c11506f0701698b50008b301200e3668ae2ca09d0a20a138d35d2c92bc04504039418f2c80a00420442e21521f32c20b32dc37c18c00101a01805d0ef0f12c58b400000e3668ae09d0a138d36709908c35d2c935a8b204539433a3160a009104232f1522ff0810b301a15130901c3638b30008ae00e09d35a00c36638d36709907635d8b133a31609135c2fb2ff2ab08601a29f35611506f0701698b200000c3668ae09d0a138d36707635d2c906d06c,
0x8bb8b518f8b604b03511511604a05c1648bc0008b800e3668ae09d0a20a138d36709908c35d2c901a0321f314504804b8ba0b30bb1411a501c1420c70c330a8bb00036635d8ae09d2c98b801a1f304b0480328b400e2ca0a238d36709908c0761521fb3830a02cb2dc2df3512c400828f2f30f62923572938b914101c2a31422a20c71631b70808ba0000b80d314215a0358b90008ae09d0a138d36709908c35d2c92fe37001c0b30b81538b80000998b518f04804b2ed8b61152c601804a22f,
0x9836e18a1fd2b924004804b04a8bf00c23f11533d01a2ff2fe3700770280b336c2ef1cb15a0d38c00008be8ae2ca09d0a20a138d35d2c93822ae13e1520aa0b336f37c1450318bf0003668ae09d0a20a138d36709908c07635d2c900e8b30128b48b88bd2338bc2ab08606d06c8b11681f338809804b36e1152b90328ba1450bb8be0008b48ae09d38d36707635d2c934f28928a32f2fb0a02cb07738e3901ae8bd0008b88b48b301200e3668ae09d0a20a138d36709908c07635d2c9233086,
0x3821f32ae13e04b30a2c80c71428bf19e0512ba10c8c50008c038d3672c935d2330868ae8be8c20b33662ca09d0a20a100c8c101a0188c32c80a037a15102b8b780137e8c40008c000c8c101a38d3672c935d2330868be3668ae09d0a20a10990763712c08b511518f04604804a2ed1662c609132a8c30002c915214a0a08c20008be8ae2ca09d0a138d36709908c2ff3700910770b30b833a21d37e36b8c100038d3672c935d2330868be3668ae2ca09d0a20a109908c07604506d06c168169,
0x142b28a98a83822c80ea8cc00004b04c04730580200035d2c938d36707608c0998ae0a109d2ca8c700d00f0142b23822ae2c88c80868c91f32bc36d29b8a93680ea0918a804b04c0473058ca00038d3678c82ab8ae09d0a20a135d35629f2bc04204118f8c90002c935d8c700f00d2ae8ae09d38d36708c3063610b307720c8c80008ae09d38d36708c35d2c93668be8c53568c629f2ab37932f0a08c700009d0a20a12bc04504218f8c60008ae35d8be8c20b336609d38d36709908c2c98c4,
0x2612ed34425f11b06436416a2fd09801c36e1428d70002c42c92c334d2c82f52853510d519228f8d60002c913e0eb2c88d50002c50f600b0090ee2f52c480400000f01436d8d30002c901c02813e37a2c88d20003670998020762c935d23308680304a8cf3820a28ca8cc3660488ce02f02c20912708136e1b10b30b536930c00e1458d00c18d10001a519e06d8d00008ca35d00c0161158cf0002c935d2338ca38235a20708111502d03b1278ce0001691641660588030002ca35d2c900d00f,
0xaa0c102c03114f8dc00022b31d2c32ba2338da07308f09216916430006c05d02c01d0312ed2d82c68db00036e19b0b31511b102601c0783738da0003670998d709107736836e1b13660b304804b8d800c36a8d90000b33683662c935d2333670860760a28ca38220736902f02c00e2091271450b58d00aa1af3653648d80002c935d2333670860990762ca0a28ca29080280304a8cf3821158d104902d03029b3603548d33668041cc0e706c2c41d603c1458d52868d60fa08016716326205d,
0x2837a8e70002c91421418e18e600000c3828e500035d2c922b0468e02c32c831d2b28e400036708c8e30002ca8ca35d2c98d98dd38222b0468de8051428e11410b319a19b8e00512c81928e20000268d28e100019a19b2ba8e00000b80c730a8050003822ca0a22c935d23308708235e30e00e13e2c80a936f0b319b19a2ba8de0008d92ca0a22c935d2338ca00c00d01622b36631d04604a04804b2c31fe2ba1168dc8db16607407335e30b00e0b33748dd0000a28ca08708235e30e30000e,
0x8e336604b1bb08036416316a24a0981bf2be0b334119b2480462fd2fe1150328ec0000990760c70c336e36509816a16808006c1bb1a50cc8060008e52ca2c935d2338ca8e28e322b04604a8e70b80c78e88de14133823c8e104b8e911606d05c1a08ea0008ca2c935d0b81410260c78e38e50a202d03c35e14508607c0a913a1ba0818e90002ca8e522b8ca35d2c900d01636631d15104b2c30262ba11601c02837a8e80002ca8e522b8ca35d2c98e40b38e600d36631d1512c30262ba1fd01c,
0x8f22c42c62df2ed02c02d05b2041640cc07c1b98f300022f32a08f30002c0322d511f0188f200035c0912ed32a2c68f10002c935d2338ca2ca8e58ea0a02cb2b236631d04804b3678e30760990868068ee3658078cf1428e68e131c2fe0d30351cb8f000004a05c1648070008ea0a02c935d2b23668e52ca2cb31d04804b3678e32330868060990760a22b90cc8ec0c18ed04604a19b8030b30910771b18ee0008ca35d2c98cf1152ae02d00e1458ed0002c935d2338e52ca31d367086099076,
0x9f2c23540b92b213e36036632104b07408629b2071b020908107c0302fd01d1421160b63658f80008f02c935d2338ca1fc04604a8f32b315400d00f2b28d33872c12c28f636707609929b1663680918f70002c82c91541fc04a23338a1d108208107f07e33a20706929b0748f532b32c05b2c61982d70a80341fd8f600033a04804b06c8082c52c68d52b00300331e98f50002f82d70830330341ea80800004a0468ca35d2c90a02cb3922b232136607408708604804b16916606c8f131d2c1,
0x1420380342d82e02c68fd0002c935d2330860872a000c8f80a10a32b30132d52c22c18ca02514136604804b8fb0a81420383232c60020f62ee3888fc00036604b2c935d23308608700c8f80a10a32b30132d535436029b2a02c18ca0258fa08133a12538806c8e319d1d922738c0dc8fb00036600c2c98f80a135d0a32b30132d52c22c18ca0258f98e32f630d2c40bf3231420388fa00004b0481412fe2fd0320381421160b60518071958f90002c935d2338ca8f701201300c0251472d5141,
0x4604a00d00f2b28d33872c82c12c28ff2a029b90008708616627327227134a90108109138a90200033a31a38807c2ea30405b9010002c935d15400d3872c22c12b209f2c800f2b336720838a1d108107e35f9000000a10a32c935d15400d3872c22c12b22c800f1fc04a0462b32338ca2ac07433a31a36706938a08207f07e8f519a32b30532c0bd05b2c63042d70890332188ff0002c98f80a135d0a32b323301300c2d52c28fd3218fc0748fe0002c935d00c8ca02514101300f2b22c80a8,
0xef9080002c32c205106d2e28090002c935d2330860879021f300d3669042c22c32cb90518a05106d2e290600000c2c900d35d1542ca0c78053348e307c0181d10f900e2c52e09050002c935d2330860879021f300d3668ca01600c9030a10a22ca31d8e38b518f06c06d16818a09836e9040002c935d2330860879021f300d3668ca01600c1541550a039214b1862c029e05129d18a1163550c301d2df2c43230182e015d2c50d90fa22e0809030002c935d2338ca8f80a30a12b38fe1fc154,
0xc35d2c91540a02cb39232190f0002c938922b0b805b18990e0002c12c231d80a00035d2c91f300d36605106706d1862c82ba2e22e68cf2c12c50700f190c0009022c935d2330870869069088ca02c02f1f300d36601600c18a9090a30a00c32c08cf1fe1160cc23906606c90a21839214b15f8e32df01c0c00d92fd1bb22e07f90b0000a22ca1a431d35c90a00000d00c35d2c92b38052ca8e331d9090008ca02f35d2c91f300d36601600c2cb2b32ca80918a0c78053348e30181d32c500b,
0x2c60340ea91700091235d2c927804204127a91327d27e91491509f18f1f60a100e2b310227f91600091491391204104235d2c92b213e36600e8c63162b391500035d2c90a30a02b239436691400091235d2c900c00d3668c61540a30a039491300035d2c92339112bc3911f390c9102c80a018a0870869059089099120002c935d23390290c91007490b9110002c990c18a8ca35d1f301600d00c36780a90f2ca0b80c735e31d90e00e2c32cb3252e515100a0260ea37301807b33491000000d,
0x18e35c05331691d0000540552e480b0002c935d9180a02b23660a391235691629f2ab8ca2ae00e91991a2fa8e307c1b591b00002601c1420c336510b10a05591a0002c935d9182ae00e0a02b23660a391235691629f2ab8ca0a22ca8e538135a1f68e302f0552fa8d21f710b0c236591900091235635d91629f2ab8ca2c932f00d00f0142b28fd2c82d42c19171d120d0800a11331f502d0300540531099180002c935d32f00d01400f2b22c82d42c22c18fd3618e30990773063070a835b142,
0x37220a2ca20f28891e0cc28702837a34d28518718805492200091691235635d29f2ab2c99180a02b291b00c2fc8e32fa28d8ca0260990760163662cb0a337802c37701c91e1ae26726626534580b91f9200cc0c215620f36536e09b0981ea92100009923918809b05113419109836e92000035d9129169182cb8ca91b01635629f2ab2c90a02b200c2fc8e32fa28d37802c37701c91e0261550cc91d91f00035629f2ab08013409807e38f91e00007600c1ae0772671b42660bb26534580b203,
0x260331412d70b30b82c52c630b1a107805613b2b092700091234f35d91628992292392501300e9242c83678ca2c92b390f3081542382d428a2c12c22ac38a1d133a08207e0540698082c52c68d532002638b1411420a892600036735d2c935e2b330831e28a2ac92500092236791235635d91629f2c92b237500e35e39332192400092236791235635d91629f2c90a02cb2b237532100e92300091235635d91629f8ca2c92ab9180a30a02cb2b291b00c0162fc8e30762fa02628d92100e392,
0x2c800e3679262ca1d122b09f8ca28a07392901437f02f02c3662b580a0b80eb37a3002ba80b1902c500b08207e07f0562f923a0830351eb92a00092409f9229260a191234f35d91628928a0731b33679239250132ca22b00e2c83568ca33a0540530600699282b580a2d401637d0b30b830b1a11910780560b51d41c400b0840830f01dc2c492900092236791234f35d9162899239250139262ca22b28a07333a06906005492409f0a11b300e2c88ca2c900d92737a10b0349280002d42c2030,
0x35e00e2ca36735629f3752c81d10a022b0468ca2c900d01433a0699270eb37a2c50341423800a992e0008e535e00e2ca36791235635d92c2bc29f3752c81d10a022b04a0a28ca2c92fc36100d0142d492b0a90a80c730e14107f0261330eb03c2c52d823c0020790fb92d00091234f8ca35d9162899223679239242c809f92500e0139260a12ca22b92a2fc00d0141f505392b0a90a818d18b05b92c0002fc2ca2c98e61420b303430737a38403092b00091234f35d916289922923925013924,
0x8088f52c632c9340009320a02cb39232193300035d2c992515401393200036791235635d92c2bc29f34f2898ca2c90a10a22ca8e535e22b00e04604a3752c80a01d192d28a0731b392e3662b504b2ba92f0b30b830b1a107805593001637322e23b02602f00b0aa13530e07d08908223a1dc2c60de0ea33403593100080a2d414202f02c0eb37a3002c50350822f81eb0839300008e580a91235635d92c2bc29f3752c834f37f37d2d492f0000a20a192d91234f35d92c2bc28928a0731b38e5,
0x2f32f50180070d711f1d006d93a00032f1550cc20d0992b82e00183232c493809833a0540532032ec35c93900020e1340c309b3651bb22d0dd9380002c993591235635d92c2bc29f2ab93632f0a02b83922062d529b35436093700091235635d92c2bc29f9352ab2c900d00f0148fd2ae20d91793600091234f35d92c2bc2892c93679319330148fd93420d93500092c36793191234f35d2bc2899330148fd23804a2c92b22c890f00f2ae8ca28a07333a2ad0540692c12c21d138a08207e07f,
0x93e0002c991235635d92c2bc29f9352ab20693c8e52ca0a135a00e13f2ae36d2c891729b1d107293d00093b01200c93793c0002c993591235635d92c2bc29f2ab93632f0a02b83922cb0a336604b8ca29020d14b8e30992fa02628d01c93a02c3782df2061422c407729b0c32f32f536036535035100635428c28f0e81631650040800982f193b00091235635d92c2bc29f9352ab2c993632f0a014b20d8e32fa01c28d8ca0260993922cb0a336604b04893701615591e1ae0771b49392c6323,
0x94109b80380605631620506d9420001b422e20f1340d70982f51ba0de94100093f92c2bc91235635d29f9352ab93e00d93c8e53818e32fa28d8ca0260762c932f2cb0a036604b0480162ca37220a20f28891e0cc28702837a11f34d0542851f994000092c2bc91235635d29f9352ab93e00d93c8e53818e32fa28d2c932f2cb0a08ca02c37b37800e93f00093c8e52ca0a291235635d92c2bc29f9352ab8ca2c920693d01402c32f3812cb2ae8e30760ee00e2fa29b14501c3601423540d82d6,
0xb881600004804b11e04a8150002b917e1830be81400010c11505281300006a04a2e481200005106706d10c11006b01811281100003e0450402e404204410c8100000a90aa15680f00006406511680e0002c308207b2f731f00580d0002c935d9422c709d09e2b39433762c82d400c00d15480c0002c994209d35d09e2b32c700e00f2d515400c9430008ca35d2c991235692c2bc29f9352ab93c0a10a28e593e00d01636632f38104804b0a02cb8e30760992fa28d93f94000e01c91e1ae077,
0xc621996100027c27d1f227e27f9600002432a807331e82700019d19319c0528260000aa0ab14582500013f1400bd0c819a8240001498201480b10ca0b91421a70730742af82300003803437a8220000a90bf13f8210001481490b10ca0b91bc82000001102212681f00003d03212781e00001400d0600572e810724b34124881d0002c280a32101381c0001ac30e0ca81b00023025134235124f28f33129229529481a0002c980c1543478190000762bd81800008809107716e81700018a189,
0x27d27e27f1020450430411010112d52c22c132807707107a80c18a0630f52c432c2f50689629630d51f402296430206110318e03d0330bd0c216296500001432080c0850811ac0d60bd0c21d603d0331629640001ab1aa09832002402210f11c03806f14819d0c696300001400d27827a27c00f27d27e27f1020411010112d52c22310450432c132807a07718a0630f52c42f500132c07180c33519c9613361ab1aa0610c60981031481f632003d06f0381cd9620000d50bc3371f4147081022,
0xe32e10c00d27f27c27d27e97100027796d00c00d96e0100112b482d82a80a30304017107232103e2e22c39700000750762af82d00027796d00d00c2fc32d07107507603e0450403243292c204432110c00e96e00027727827a27c82c96b0140100122fc96d0000710750761df2af82c00027727827a27c27d27e82a3122c282b00f00e33c81c2b404007217196b00027f10282b00004504330382a0002432448290000b00b11478280001031d606108530296600000d27827a27c23101400f,
0x97b00033f0100113168330002779740410429759760760728313400100112bb8320008303160140122fc83100001300e12b83000097597404204127727827a32933b07501101300e2fc00d01427c27d82b27e9760009740420410730743299750002779700730742af82e0712f02c282f33a31e04504301300e32b10c03f9740002af27701401233c32104504000e32910c04482f0002af27797101401281c2b132903f04410c2aa00e03e3212e22c382e0002af27727827a33a31e045043013,
0x2e433d23e27d27e98100031603702983383134e01f97f3031710510521771131163171f009c2a101d0203572da2c40de0ec3340db98000034e8338352e497b2c233d01d02023e1042a13570ed0ec2c497f00027927b27c04a0460150fe83500031683207207683383127927b34e2fc12b1e402002124101b13333e09c09b97b28027c04634c01797c11410024e04b8023420782eb2ea0f700a00b2e183400034e8322ba05c3011ec31427034926f26d26e97c00034e8332e433d23e10410505c,
0xf707898700098107207683383134e8329842fc12b1e402002103924101b97b13333e28004609c09b34c9850f70fa0782c63022ed0489860002c92c52ce2ed23913d2180590b81ec98500098107207683383134e8322c902902e03603798298301f97f30317105105210098400034e8321e112a29c3550e934235125028e2531ed25525798300034e8332c92c62cf2ed1f10680492e410533d23e98200083207207683383127927b34e2c93168340379801e127f29c3552d82c62cf2ed1f1049,
0x27927b34e98298d98c12b1e101927f27c27d27e98e0002fc32d01906704810a98d00083383124133e9822c627927b02103998b09c98a98c0002ed83383134e13313401927c2e410a2c106705a0f830108b98b0008338319822c62ed27927b34e09b98902e01927c1df2e410a0782c106705a1320f830108b98a0002c62ed2cf83383134e2c91e49872473419882ce23913d2181bb0660590b80a90ac17c19f80e9890001d322c2c10663858120f730507898800098597b1d304a0460482c1305,
0x8e2c42cf17c24d24c24b9963413862c20020f22e806e05f23917f0b499700024724999600083227927b9940762c927c04904830332d05b04603930183708e2cf1f117c17f0190b30b42189950000720768322c983383134e98198683698e99099130332d03999204a83705c0590ff99400034e8323012e93412472491ec24b24d24c8370009912e497b2c233d24723e34110a06805a0f39920000670482e410a33d23e9910002c92ed3442cd25e1ee99000003a0362fc8360002c62ed833831,
0x9c29c0513550fd99f2a43589a10002c92e01ee2cd9a00000180172ff2dc07800b0f799f00027c10583a0000760729948392c999899b99d00005b04d1718390002983532e033a83299934131402783830332d06a0178372d52c42c12c20022f60f22e808f05f30299b0000670660ff8380008322472491e31ec24b24d24c9990002983539948322c99959970670661ef1050ff23e02f03933d0fd2a43582dd2dc2db2c30272e204d2e31ec0d49980009940768322c930332d05b06a039301837,
0x140122fc83c0008322c999d9a29a41ee2cd0ae83b02c02f2de13c2cc9a60000fc2db2a435883b0009a299d2c907607299483999934183227634b9a323e01801733d2fc32d2e302e04b8352e817117729c05109c09b3550fd99f2a43589a400083227927b27c83a9970511012e62683469a300099d2c907607299483999934183227927b33a3149a027634b9a127c27d2d583a27e82b24133e2e60500512e830300206a8379a200023e01801733d2fc32d2e302504b8352fb2e8177171092,
0x2c22c112012b2c533a8398322c90251e331410411308e00728102d0301d52820942832f62842cc8281469ac0000769a683c33a0729948398322c93159a900d00f0332d512b1e11202c12c234c0502ee0020019aa02510411328102d2822832848281498211469ab00012a09208f0782f61e62cc0050f90e92ce0322169aa00083c33a8392fc32d00c2d52c12c29a82fb2dc0920012ee06e05006f04b17416b09c0790fb9a900032d2fc0251e310404b2ee11302d2df0052e60f805108b1e59a8,
0x83083c2fc00c2d52c232d2332cd8392c983d2fb0251e310408e04b18211302d0302df2cc83e0a51601570b10a70b71b99b100082814683e0002d52c22c12cd2c533a8392c909208f2f63432cc1802592583329ae06e05006f04b17422c16b10707902723783d0008391820cc0ad0a51c21b01450780b70cb17717c06a9ae0009ab2cd0769a683c33a9940728322c900d00f2d51e11202c12c20509ac12a08f0782f61772cc18004e1141050469ad0009940729a600f1e105007683c00d2d534c,
0x3802a11806a06f1772ee09c0023239b600007683c0728302339948398322cd83f00d00f12b1e11200509b49ad03403802a23711f1e307903d08e13184000023399407283207683f00f1e105083083c00d2d534c2c22c112012b2cd3442c62c58392c926025f9b32810490482822e931830132c28308e09c0792840f91e620b0320d082517b9b40001201e133a23310702a02510512a06706804e08f07832c3183271e60790322cc2149b300083c8392fc32d00c9b106704810510702a83f000,
0x2d59ba81c00f1e105012083933a8322c22c12332c930306a9b831832c2e903807b0791e603d0329bb2cd0073220942f72cc1c083e1c10a40b717c9bc0000f80fb0030053222f70949bb00083183983c8302d58409b69b732d00f1e19b90509ba00083c8318398302d58409b69b732d00f1202e003330306a33a2c22c12339b832c09c0790fb0019aa0f40250461049b90003013038322c22c12c92c42cf0022f617c08f24d30224c04681d9b800006704810510702a9b70002e02c22339ab034,
0xc2d52c233c81c03e04804b11606d83183f9a99c400003801d3232df2c484600012012a07884500027927b84400010410502a84300083283c8302d52c233a8318399ba81c00f1e11200509bc9b70518419be2e02ee0340021e52d80940052f784200083183c8302d581c00f1e10501208392c22332c92c62cd18231806a1770782f412a3510012900253172e828f02d17d0d20cd0bb1439be0008322d534c2c22332c90381051161e528103d0320942822f72832cc28483e84100083183c830,
0x2f52c50900f82f60059cc00013412309c0782f584c00084783c8302fc00c2d52c28310422979c905004d3171170010252dc84b0002fc83c83000c2d581c33a8488478310560550422c233c2c180c17417309c05b1340940972f62c43522e72960053170fb04b10b10702502784921784a32f2cc18117a1c00be0b90b815c9c90000cc0ad21f84a0002cd0ce32f1f80c384900009208e2fb2fa02584800083c8302fc00c2d52c233c81c9c410506706d0518311719a92b483f84700083c8302fc,
0x810850988532f32da08c02403832b2e023a22d05d0da0d81ac15e0b10ca0b91999d40000061d60240382e022d00785300003b02d11d85200080c84d0ca0cc0be84f85028a28b0730742a92f030b33315207801322e15403b02d11d06017e17f0c78510002fc83c01300c2d58500000ca0cc0be80c2c181c80a2ab01201300c32f15b2ce8280250a62fa17f08e0601d984f0002d52c22c10020012dc0252fa11708e05384c08b9cc23b0cf84d0cc82832f84e0001841831810c084d00009c1dc,
0x2bb24234826982730207880c17e82d2c22c132800c2c42af07223222a0a80d11438560790fb12f3590ce2a617d2a59de00032c32006a03810a8560002442732562452212579dc00000c3400100112bb80c2c22c18322782b427a27c27d27e82b27f0451033289da9db0009d910610805d9da0000610639d89d90009d685509816d0810851279d80002af12508c8550002c407a07732c3020659d42af32008c02403831b2e010a05d2340d20d31ab85419b1920a89d60002cc0b215e8540002c4,
0x17d17f0c49e50000100113402bb24234826982730282d2c22c132880c34c28104a28232c17f0c40c70c017d0593010899e312212707208f2af9e40000782830792841c31461450ca9e30000100113402bb24234826982700c9e11de16d07207e1269e200080c17e0100113402bb24234826982730282d2c22c132800c2c40789de09208f9df0790fb9e007232b05d06e30117807d9e100023222a0ac0a80d119a30d2cd0c50c72141590249e000032c06a33b10a0720381319df000010011340,
0x34c28104a28232c17f0c40c70c09e39ec00001000c00f0113402bb2423482698273029ea80c17e2c49e49e29e806e04f1089eb00085809208f1279ea0002af1210728580002c400c00f80c17e9e40100113402bb24234826982730282d2c22c13280781789e509208f9df0790fb2c53449e717d05930107d1d28579e80002cd0c33359e700080c17d26025f21420b0d18570000100113402bb24234826982730207880c17e82d2c22c132800f00c2af85607207912f0fb29a03435310a29906a,
0x6a0b133b15008e0ac0a830c3090959f300082d0100113402bb24234826982700f00c2c11da9f18589ea17609412612709b9f20009ee0789f100005204b10385a0000cd0d51431460b485900082d0100113402bb24234826982700f00c80c34c2c117e2212cc83e28428328228110910310b04f0380341da2e007b0ce85415e30c0b10ac1509ee00082d0100113402bb24234826982700f00c80c2c42c22c132830206927427517e9ea9eb9ec9e510b09203422c2e02c59ed0002c22c132880c,
0x32c17f3182819ec0060790240382820fb1392833440722841d28571490af0c23359f800000c8590100113402bb00f9db24234826982780c2c40019ed06d06c17e85a9f285c10b0382da0061cf22c06a33b09b08e1789f68581240949f700000f0110102c49f385b9f600004804a17d17f0c485c0000380342da0061cf22c06a09233b32007207912f85b00080c00f9db00c85917e0100113402bb2423482698272c434c1762212cc83e28428328228110b0380342da2e00060ce1cf22c85415e,
0x100112b42c132807a32c07700f3402bb80c1ab33685e1aa08d09885f1352af19219b0800ad06306831a9650d10ce2019fd0002cd85485f0000c40c70ac85419385e00000f02500c34a27134224f3400100112bb34880c00103002d9db2422692512728272539dc82d8599f73169f885d04804b2ee17d2cd0ce2219ea07822417782585c19217e0519fa00010210704d85d00001001131633a00c85982d3402bb9db24234826982780c2c400134c2c22c132830205b06a9ea07809208f1070f3,
0x100012d986000600f3400112bb80c2c22c12782b49db27a02327c27d2e127e00782b27f0453289ff05e2520611061082540f1a0109a07a0991aa8552311de1e0322a000ce07f08103822e16d06f05a1fa2010a9a020001082c22c13282e12c432c1ab06f22ea001aa0982af3200800382321d00d10681f42010cea010000c70c085e1a2a000000100112b42c22c100f27827a27c27d27e82b04532827f80c9fd8552310980910ce1aa3360ac0c914e9ff0000cd0d50d21438600000452c22c4,
0x2572e1a0909a07a0991aa2310ce1a9084a0a30730b2cc0b21a20b80c5159a0b0000ac0c914ea0a0001ab3200981aa0c40c70c01a20ac0c914ea090000012d90062c4a070cd0d50d223114407a0770bd3203020810851aca08000a050232e1a068552310980910ce1aa3360ac0c914ea0700007a0771ab3203360981aa0c40ac0c914ea06000a048550980911aa3023369660840c31a9a0500007a077320966a040000100010259fa2d900c34a27134224f80c860a0225127221a273a0300000c,
0x6d06c17e1d916f85ca160002c42c22c1328a13a1417e06906b318a150009e7a0aa1400019a3372cca130000012d900630286206c864863023034861a120000cd0d50d21811440bd8640003022212cca0d86300031631785d04b86200006d06c1ce8610002e12cd17d0661810b00b1161a0d0009fa00f02500c34a27134224f3400100112bb80ca03022a0b2422512722432539dca0c0003400100112bb80c2c40012c22c12782b427a27c27d27e82b27f045328a0805e252061254103256023,
0x34826982700f80c3022218629f706d02317617e2e186385f2cd17fa0a06530c22e09709509c139a1d0000100113402bb83224234826982782d0012d900600f80c3432c40222582d8259004a12274275a1807822e31f09208fa1986207006d22c17e023866a1b0c3a0aa1c0002ac30d2cca1b0000c70b80c51598660002c42d80042c22c132886502303422c06e833319069a190002c42d800482d8322c22c185809208fa163288650230341221d507207d32b30105ba180002e1a15865000862,
0x2317e86986aa2431f858078a2500083217e0921d985ca1b0c786617f03806a10aa240000c3a0a86a00008f09031f8690000a98210bf0ce14e868000a1d00c0100012d9a1c8600113402bb83224234826982782d00f80c2c22c13288670239f79f8a200002d92c42e1a1e06906b05c33a31631717f09208f05085f2e719a1920d10d01431ff0a40c81c28670002d92e100717e9e7a1417d19a2cc85f17f04906a10831906503822e86609030da1e00000c0100012d9a1c8600113402bb832242,
0x2b4045040316317a27070a2a0002c2011a2532133c02500c34224f3400102bb80c2c40013512c125128f2528322b404503e04029125433a316107294058295a2703002d10905fa2802432309909c1daa290002e02c522c08509b1770990981ab1aa85f85e307a2800033a2c42d931700606f0f131800402203886b1d908509b08e1711d72fd07ea270000990981dc1d709b86b00002500c34a27134224f01101080c0012c100f9fa2d9006a0c83282d251272a1c860a1da208629f706d06c,
0x33c02500c34a27134224f3400102bb34880c0012c12d9006a2a2422692722538279dc82d072a2c86086d1701718692fd08986e31631705b04b107a2f00017086982d17106d06c17e22c85c02316b07831fa240c90c384a16286e0002c233c2c42c105205122e09b09c0f93230040381d086d0002c201132107282d0103402bb2c100133ca2a2423482698272d900600c80c3432c402225832325909c22e31f05204b07017017116b86486907986c06d06b318a2c00017ea248660ac0c31b886c,
0x2fd8700240382e01ce0078710003231cf2b704c0651098700002c50062e02da024a3600033c2c41702210512cc17617ea340940953232f10240380042e02c533a861a350002fd33208b0ac0c31b6a3400032133c8322b404503e04033a31610705d86f09108f0922fd17307ca3300033a321a30a310810852fd17307c86f00031633a2c417122107c0802fd17709406f1aa3180242e085f1940a80ac330a310003212c409908c0983231ab2fd1aa0240c4081854221a30000a292c2011a25321,
0x2307209c12e32c08b06b04a16da3b00000f00d0100012d92c4011a36a3934224f3402bb2c22c18322782b4a0b27a22b1cd02402227c27d2e186027e9ff00727f05f06210f10610805a06f32c09909a07a2af1db16d085a3a00034a27134224f3400100112bb34880c2c40012c200c025a2533c321a29a2f03002d859a332422692722538279dc82d072a35a3687133a31608f09283922c1271073140660700782ee17d83d2241770ce0d304a14317f0c1a3900033c06d06c22c09208931b125,
0x1dc09b8720cd0d50d21a71570be0ad1888730001ab1aa0c40c70c015d8720000100012d9a3934a27134224f3400112bb34880c2c100d00fa3b86204506d2422692512722538279dc82da1c22b1d486017e85ca3d8690789ea12612416d02307208b12ea3e0002c42211762cca3c0940963200242e186a85f30ca3d0002150b886621002407d08b12ea3c00000f00da3934a27134224f3400100112bb34880c2c40012c22c1a3a2422692512722538273029dc86982da1c22b1d40789ea126124,
0xa42242269251272253a4382782d302a45a46000a4431631731806fa450001d422b06d06c85a1d00282e12c51d31cf09b06a33ba440002439dca4300000f00d3400100112bb0012c22c12782b427a22b1cd27c27d27e82b27f04511106106e30233b08608708c1d62f3006a42000a3934a27134224f3400100112bb80c2c40012c22c1a36a3e31d32182d09908c3232bf0240228698732422512722532439dca410002c22c131d32108c09933c0012d92c42b404503e0401cd33a31607009806f,
0x33b2d806a05b0040f3a45a4c0000910772af31f12108087400000f00da41026a3934a27134224f3400100112bb34880c2c40012c1a460240222e12c5a47242269251272253827a4330282d22b1d41d309b2af33b06a05ba4917606706d051110a4a0002c42c209413809708ba480cd0d535b83e220a4900022122685fa480003400100112bb2c22c12782b427a1cd1cc27c06207006e30233b10808706532ca4700000f00da41026a3934a27134224f3400100112bb34880c2c40012c12d8004,
0x83e0b9189875000a5109908c0861d62f3006a520002af098081322126028a042e02c5a510001110612c122b2c4a36859a0502410f059106063a4f091077855a500002e033686a1aa19b09a85f1aba4f000a3934a27134224f3400100112bb80c2c40012c22c1a41026a4c33c31d32182d09908c2f3006a4d2422512722532439dca4e0002b40451cd1cc31606ea4d000a41026a3934a27134224f0110102c40012c22c100d00fa4a86987422b1d42b407809325127212213a1d3273072022006,
0x3022c122b2c4a368591d30eb2210042cc83ea570242e00ce85f17d15d17f06706a17e17633b86aa3c08e805095a58000a5631631806aa5700006d86117e0348662e015d0cea56000a4e02d030016a393400100112bb80c2c40012c22c18322782b427a22b27c27d27e82b27f0451111ca0048760910770882af12109908032c32002410f05906816c08612707e1dd06e065108a55000a502c11ca00411106122b2c42c2302a5202410f059875336a4f86a0681aa32c09a8760000cd0d5145146,
0xa5e000a4e0302c1a3980c3400100112bba5524234224f25134a271272253a4382d2e02c51d334826982730202d0162c42c206d06c17685aa5c07208e09b12e17509728c2f3350a5d0002e02c122b2af33b06a05ba49a5c0002c182d22b00f0110102c42d8004a5a31631806aa5b0003400100112bb3022c182d22b00f06d06c17685aa5903410b1ce04a2c522f09509713a0fb09b07b126a5a0002c182d22b3400100112bb2c22e02c51d31cf06a33b07208e09b12e17509728c2f3350a59000,
0x12c100fa55242269251272253827a4382d22ba5e2749ea275078a6009208933a2af2f2072006a6106902417e2e012e86a86807980515f15d2b60aea620000922af07233a82d2c42d8004a5f32006d06c0791ce12e034a6100082d13013a07208f2afa6000082d09208933a2af32030106907207905b12e319034a5f000a392c180c3400100112bb00fa5524234224f25134a271272253a4382d22b348269827a4e02d030016001302a5828da5b0242e0a5d33a31606a05ba49176067051110,
0x87427c27d27e82b2c405e061a6609908c12da090800cd0d535b1a718e0bea6700027c27d27e82b06105e0012c22c13288742e12c42d82af09813702a2d9a6523196007a0d10d0a0918e1440bda660000cd0ce1aaa0a8688661a2a650003400100112bb80c2c434a3422c22c124f271a39a4e01603002da6233c31d32182d09908c3232f3024006a632422512722532439dc8770002c12b404503e1cc33a31609809105d872875a63000a4e02d030016a3934a27134224f3400100112bb34880c,
0x8752350910770882af1de3263010860071271d507ea6e0002c22c132827c27d27e27f82b001874a6c2351e20cd0d51459601f40a70631e808d07e1a6a6d0000012c22c13288742e02c505e0610f1004879a010cd0d51f4a6c00009909a3228790002c22c132827c27d27e27f82b2c4a688780912af320099a6a0001030612c42353020cd0d523107aa043200d60810851ac8780002c42d80042c22c132827c27d27e27f82b00102303da6710d10ea0806802a1d010a06fa680000012c22c1328,
0x3402bb24234826982780c82d8292452462a726a26b23d26c0e23392d200f2c43512d800487b87c091310a7187d03487913708c30f2f30dfa7400086a21c06706d05111087d0002af32009987c0000100113402bb24234826982780c8292452462a723d2d130228f2922942951bd86a0ac0c30e314d1c90c0a7100009809a32087b00025925a25b25c21b25d87a00000f00c8773400100112bb80c2c22c18322782b427a27c27d27e82b27f045328a6a0240220382e02c5a6d03d10306110d059,
0xa7e00012c1360728840002e000122d02a2d98648832cd88215aa7c00030722386a8830002cc0b11818820002c22c132830206031631806a88100080c82926a24524626b2a723d26c0e20e13118800000100113402bb24234826982700f87780c2c42c282d82926a24524626b2a723d2d126c2d00e2a740240e42e02d387e0910770882af2280990cd0ce1c62f31c80e087f00033986a80c351310a7587d08d09a30f2f30df87e00031080c30228f2922942951bd08d30130f0e5a75000010011,
0x26982788187780c2c22c106c05e1d908a2f3341a840d535b86417a24824aa850002c422f33b06a2112138820c6222a8400001187700f3400102bba6e24234826982787f8808842e02c48812d800400c80c343079097a8003da8131631806a06f17709609c12632225802a25985d048110051886222223866a830002cc2cd1808860002e02c52c48812d800486106006d06c05e02a1db85a2da86417788309b882211a810002c42d800400188505ea7ea8000031631831706f88500006d06ca7c,
0xa8a12d1d607f08a2f335b357a8730902a2a386a2a214917b0bea8b000079097231176048051110a8a00023588406d06c17609708b32022f12d35b09407230933b86a06f1851830be88800001187700f3400102bba6e24234826982787f8808842e02c52c48812d800c80c0012c2a8322f12d07233b06a06f17707fa8531703d1d608a2f3357887a8702a2a32a222017b2cc2cd309a0a0a50cc149a8800085d23404804d110a870000d20d30d014c8870002c422f01133b06a0103402bb242348,
0x3488931631806f06a17788a2ee2c534425f26188b12d07207f13707d2f3a901822642cd0d32632201790641ce05da9100012d13707d2c42c2a8f0cd0d535b0be3091401490aca900002112130cba8f00009609c07b13712609725817925988b00006704806610b88a00080c3430012c106d06c86110b85a2c50480f60462350cd0d50d61461812582598890002c40100113402bba6e24234826982787f88188000f00c87780c0012c22e02c5884a882350cd0d588831631888506a06f03d177,
0xa970002c22c13280690602e017e86a8689e786615a14c30d0ab09008f1c3858079a96000a6e87f2c22c13280102c400f2d8004877011001885060069a9402a3191d006a05010ea95000001010a9188c8690112e02c400f2d8a6e87f00c8772d9a928870cd0d51440bc0bd1c2a9400009209331f88c0002c22c13282c40100118850608692e03402bb24234826982700c80c343a15867259258a920000102c400f2d80043400112bba6e24234826982787f88000c87780c3430012c2881a8b023,
0xa9a02329a03422d31905b06a3010f310e08907d08b0501220780fb353299a9b0cd0d50d217a17b25917c0cb258145a9c00020017d9e7a9b000a6e87f2c22c13282c401001188d069a9100f2d80043402bb24234826982788000c87780c3432e02c5a9503d88ea9702a3191ce05b06a06e0f388717c17b0a60c10cb17a145259258a9a0003201d609288e00031631806a88d0008770102c42d80112e02da8872c22c13283402bb24234826982780c343060a960d585925825917a86405d059119,
0xaa200088588c06d06c3191d01d906f05206010eaa10000100112e02c5a9ca912c400f2d83402bba6e24234826982787f88000c87780c3430012c102a2da88789003da9f07006c06633a31688da8711008f09217705188f0789ea12225807d259223886aa000002a22c85a0920938581da85ba9f0002e02c52c186988588c06d06c1d906088f18317e0be0bd15889000086a86886630d88f000a910102c400f2d8004a6e87f0113402bb24234826982700c87780c3430012c22c132888d060069,
0x5731610230106a05008a08b2e931700703d1d58920003400100112bba6e24234826982787f88000f00c87780c3432c40012c12d8004a91a9caa202303488a89133a31631888d08f09206f1770f60782c59ea12988e258097259179aa400088a06d06c86122d31910b85a2c50f606006a22f0970fb09336220085c891000a9ca910102c400f2d80043400112bba6e24234826982787f88000c8773430012c12e02c5aa0aa103d88e88a86111033a88d05205108f17722d0780979ea179258259,
0xaae00022017b2cc83e3090a5aad0002c506d06c86122c85a00708a2f309713717809caac000001aaa31704b052102aab0008842e02c42c206daa906023517611a09708b06a05b35b22522085faaa00006c06d8842e02c52c40012c22c11d9aa804baa710aaa900008a1d022e00709b2f3137097aa80008842c106c2e02c51d908a06d2c42c204b05206f1710f10722af1370970942f3887aa605e2350cd0d51f830986aaa700023684d2cc0d50d130614c0c2aa60002c52c22c1328302060046,
0x2e02c52c40012c22c132889333a31608f09206a05b32c0f3301007ab103d22c1d506e07d0f988717c17b0cb0a60c1145ab20002e000730131631706e05031388717c85f33586a89409707d13984a09c1be0c60a4148ab10001d732209c8940002c22c13282e02c52c406906011a06a05b32c0f330100708922d09707d0951390f909c88717c85f33586a2000cd0d51450cb0c61be8930002e02c40012c2884892aab03d88aaac33a31611004d0520512e800722d08b094aad0d20d315a14c0a7,
0x89700000c8773400100112bb34880c0012c100fa6e24226982787f880aa40240220382e02c5aaeab2ab533a31608f09289531703d81e88a22c07811005d1da0511752e806a17807d08b0f92378870ce17c17b0c40cb14889600004b0521028950002e02c506cab403d9ea86122c0780070920892f2ab500006c06d2e02c52c42c186988c1d906011a06a05b1dcab309713907209c0f922e04b0522320d12142cd0ce1451890a7ab40002e02c52c122d23a0048680da0f9214072079128ab3000,
0x2020c989e00089d0791e717905fac30002311e00cd05f23589d0002c23211a7abf89c1458250cb0ca197ac10000cd0a533189c0002cc0d10c189a1960bfabf0002c22c132331809c06f1da89b0003162c23212c103884631809c06f1daabd0002c233c04503e04010233a2b48322e03212c409908c0983232f384602200722d0678991a885f89a0c085e1a6306081abc0001aa0cd1861f58250bd1a71ad09b89a0000d20d32123312020c98990001a61a81a70c18980003171d707006f09b1dc,
0x31633a2e02c52c232133c0012c1aca1da08009b1711d908106605d89e2e81f58991892cc0b01ac8a1000ac93162e02c52c232133c2c42c107006f1d90f109b08e004ac12f322d899067aca0002e02c52c232133c0012c108709c1711da07c0700f1ac5095097ac3067ac68a01f81f50b60b80bf1c0ac90000cd0ce1a98a00000d20d31a989f0002c233c1a71a689c8252cc2c0ac600000431606f2c233c07032109c2e022d067ac189e2310791e723705f0b61f41aa0d5ac50000cd0ce331212,
0xc80c3430012c187a82926a25824524626b8602a721a22923d06026c1da0e10e61c58a500082d09908c8293232f32452462a723d2d10e41c71c60e08a40002e02c52c232133c2c40012c18322b404503e04033a316102abcabd89b022ac98a1094acc1d907006605d1da2e80801d817208b8a235b0d30d015a21e0b78a30001a81a685f0c11998a20002c408509b08e8982f335b0d31ab15a85f0b7222acc000]
private def mask1 : Nat := 0xfffffffffdffdf34aed7efb7fbdc3377a36c89ff073e6fff95dbfeaa95bbf7fff271fffe72ffe5ed5400500000000800580300005802000000005800501bd8005007000350151819770008000017101520c90000080310000017581b501ff815785b00000800580008f1fff10400000000000000000000000000000000000000000000000000000100020000200421ba8102602289e83b05720009220a05b60fbeb60080241a830b00e06000000080000e06000000280000e0610000008000000000000000000000000000000480000000000000000000000000024000040000000006b0455df3472bfcc45ff9bffffff0100d553159f36db77fbaffff2802b52d17fdf7000ab56d4fedffa38200001500040002489004010000024090058900000000000000000000000000802000000000000001100000000000000000048000000002000000000000002000000f00046cc60069800000000000000000000000000000fffffffe7fe1cf679fffff9fb6f5fffffff8fdfffefffbffc77fbfff804242800e8400
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
private theorem batch1 : Consequence (([] : List Cl) ++ out0 ++ out1) :=
  extend out1 mask1 555 ws1 batch0 (by decide +kernel)


private def out2 : List Cl := [
(0x109000900000000,0x1000000000100000000000000084000a00010100c0),
(0x101000100000000,0x4000a00810900c0),
(0x10c110800005100,0x400080000000000),
(0x10002008e00c000,2),
(0x109000800004100,0x1000000000100000000000000004000c0001010000),
(0x10040401108400000,0x40000000000000054),
(0x28800,0x520080000090000),
(0x11041000000000000,0x4080000000000000040),
(0x8401800000000,0x1020000000000000),
(0xd018c302902860000,0x80000000082),
(0x1018c302902860000,0x4000000800000000c6),
(0x4a00000,0x10100000000000000000),
(0x8001c001c00000000,20),
(0x108c300c0cc00000,0x80000000000000c6),
(0x10000005100000000,0x40000000000000054),
(0x4008200800000000,0x8080080000000000),
(0,0x90062),
(0x8510c1004280a0000,0x80000000000000000000),
(0x1000100000000,0x810080),
(0x9001000100000000,0x4c0000000000),
(0x8200a0000,0x88000000000),
(0x20900080000,0x400000000810080),
(0x8080000,0x1600000001000000),
(0x40014000401104804000,0x10000000000010000000),
(0x110000400a884000,0x100000000000000000000000000000000000000000000000000e0000010042),
(0x242026004000,0x11000080),
(0x40182018200a0000,0x80000000000),
(0x2108200a4180,0x80000000000),
(0x210000000000000000,0xb0200000000),
(0x1000100010000000,0x200000080000000020),
(0x310030024180,0x80000000000),
(0x1041000110020000,0x4000000000000020000000000000000000000000000010000),
(0x20002060000,0x80100000000),
(0x1100020012001100,0x800010000),
(0x20002808080,0x840000000),
(0x1100020002084000,0x80008010042),
(0x220a020a0000,0x401010000),
(0x10000300100000000,0x3080000000000000000),
(0x12001286c000,0x80801010080),
(0x520030004000,0xc0400000080),
(0x6000000,0x1008000000000000),
(0x2018400a0000,0x80001000000),
(0x1000900106801800,0x8020000010040),
(0xa000a0000,0x800000000000000082),
(0x82008000,0x2040000000000000),
(0x82029040a0000,0x40040900100100c0),
(0x850000300103840000,0x80000000000000000),
(0x100000000000000000000000000000000000000000000000000,0x80000000000000000000000000000000000004000000000000),
(0x800000000001a0000,0x800000000000000092),
(0x10000104106800000,0x100800000000000000c0),
(0x29000020a1001a0000,130),
(0x82008000,0x1000000000000000000000000000000000000088000000000000),
(0x10000004000000000,0xb0200001020),
(0xc0000000000280000,0x8010022),
(0x100000000000000,0x2010002),
(0x20046004000,0x100000000000),
(0x4c00000,0x8208000000000000),
(0x6000000,0x100800000000),
(0,0x1000000000000000000000000000000000000208000000000000),
(0x4420000,0xc0000000000000000000),
(0x80010000903100000000,0),
(0x4420000,0xc000000000000000),
(0x10010000304102860000,130),
(0x80108000002840000,0xa0000000000000000000),
(0x106020000,0x2000000000000000000c008000000010000),
(0x20002060000,0x10100010000),
(0x80a0003000800,0x20000000000000000000000000000000000004810000010000),
(0x840180000,0x150000000000),
(0x6000000,0x9000000000000),
(0x210000a0a100000000,0),
(0x1080a000288c880,0x10000010000),
(0x80000200a0000,0x8080000000000000),
(0x1000a0000084080,0x10042),
(0x108080024084080,0x10042),
(0x100000000000000,0x10062),
(0x20002000000,0x80108010000),
(0x1000100000000,0x210020),
(0x82060a041000c2000,0x80010064),
(0x4a0000000000000,0x101000000000000000b0),
(0x1002b00200009000,0x100000000000000),
(0x20002060000,0x40100010000),
(0x20002060000,0x100000000000000000000000000000000000000000000000),
(0x100000000000000000000000000000000000000000000000,0x100010000),
(0xe0000,0x20100010000),
(0x10001002100200000,0x308020000000060),
(0x1041000100000000,0x22000000000),
(0x11001000100200000,0x308020000000060),
(0xc0000000c00000,0x800000000000000c0),
(0x18011000001c00000,0x308000000000070),
(0x2200a0000,0x804000000000),
(0x80019011000004a00000,0),
(0x20280000,0x80400000000000000060),
(0x411051000004a00000,0),
(0x800000058005800000,0x80000000000000000000),
(0x80018031000000000000,48),
(0x1905114c220280000,0x1000000000000f0),
(0x1105100000ca80000,0x80000000000002040060),
(0x9000000000009000,0x88800000000),
(0x8000020000009000,0x8088800000000),
(0x802190110284002c0000,148),
(0xc0000005c000000000,0x80000000000000000000),
(0x60000000000,0x1008000000000000),
(0x2242220208400000,0x200000000000000062),
(0x2404a00000802c0000,128),
(0x820200000683c0000,0x20000000000000022),
(0x180000000048180000,0x10000000000000000000),
(0x8008020000080800,0x100000000000000000000000000000000100000001010000),
(0x400000000000800,0x50000),
(0x84008100648080000,0),
(0x800000428000000000,0x28020000000000000000),
(0x8000108088800,0x500000000010000),
(0x40000000000000000000000000000000000400020002868000,0x21010000),
(0x400000000000000000000000000000000000000100118c1100,0x10000),
(0x11000100000000,0x80000000000000000000000000000080000000000000000000000000110000),
(0x41a0100010a1000,0x20004000002),
(0x28000000000000,0x120000000000),
(0x212428082102840800,0x400000000000),
(0x10000000000,0x100e2),
(0,0x10100e2),
(0x244204022000,0x2000000),
(0x200000a8000,0x5200101000100a2),
(0x20002020000,0x10100010000),
(0x402050a2000,0x800000008100820000c2),
(0x1002006060d0a0000,0x7000900020400f4),
(0x13051000024283000,0x80000000000000100060)]
private def ws2 : List Nat := [
0x1d72561fc0bd0bc1c91c80ab08c0ac10280200025031329505c2512b700a28229800924a2f90053201de29d1f92c632125d25200124f28408b87f01b80106187e0501d30de1280b92d01db03f30612d1da07d2970c588100008b05b05c2b72c81fa1e01e11fb23f1d72562571fc2580bc27616d0b20be16c24d2b108616e80100025000a31328225128408b2b729800924a2f90053201de29d1f92c632125d25229500124f25c32206187e0501d31280b92e82f230601387f00018012903f87e,
0x30330507a1bf1362e73192c51632c78880002b72c81fa1e01e11fb23f1d71fc0bc2760b216c06f16d0be18024c04b80500027825028231830b8040002502512b731300a28229800924a2f90053201de29d1f92c632125d25229500124f05c05b8810140278020618838030500de1282d005903f18208a07d12d88500017f87e08a80300025029505b05c00124f08b87e0501d312e0b30b908408628e1a92540a82bb88300002700900a29824a1de29d1f92c60052b72c81fa8011e01e11fb23f,
0x5926229980402701425d25208b88a12d07d0c52a888b0860ec2312301280340ce1e21e51e71e91361373192e714288c00025d27805988a25028208b25126200429500118305703e31631b1281370342e714288b00025126225029503903f12826004f8890841d42530b61bb88a0000042502951cd05730431631b14288900000900a8852782502512b731328229824a2f90053201de29d1f92c632124f0012958050612d080402701425d25212987e1db03f03e08b08a2610c50042971cd1da,
0x2e78940008911bb8930000b60b528e1360958060002542e713d1be3192c589100025d88d2512620042502951cd31631b03e1361372c52e71bb89000025d27805988d25126225225028229512d07d18205688e07a18c1d50342540b40b814288f00025d88d25126200425029500118331631b03e1361372c52e71bb88e00025126229325029503903f12826004f8890831d42530b61bb88d00025100900a8852782502b731328229824a2f90053201de29d1f92c632124f0012958050612d0888,
0x8061da19b0b30b410489900025d25225100124f2ce24703302c02e29327807e08117f05f04d18026106708b06f1cf0c60b30b411180889714b08e0af15e8980000b509e1bc89700025309815c8080000092b72cb08807b0800662662932de29e2a303321b1fd21a1fe1b01ff20080700000900a25d2522503132822950052f929824a29d2b725100124f3201de1f92c63218852932788040140278050612d088805926288c88d88f08a1820c50562978900838068931db1da30330507a1371bf,
0x8981de29d1f92c625d25200124f29327880407e0818050140612d00c589905926289a18289c03903f12189b0680b60b51a92540b414289d0002972b780689b1db1da3051361370b00a608e10089c0001bb1bd25325409811489b0002512782d026229729307e25d2b705f0568062d11611bb1db1da30513613708c0b00a610089a00000900a25d25225025100531329528289480724f29308100129824a2b72f98981de29d1f92c62788050610c52972d080401407e80312987e05f1db067261,
0x29824a1de29d1f92c625d2b78a508107880926526a1e32991e28a60002520c58a08a500000900a29824a1de29d1f92c625025100529528280725d2522b724f0140270de2d00598090c518229700208b1cd0840868a01db1da8a38a40008a22532541a98a30002502951c180a0b609528e8a200019f1610b42bb0fa0aa80a00089b0b628e2da0941408a000008207812d80900000900a29824a1de29d1f92c628229525180180228489e00000900a29824a2b72f9005250313295282894251807,
0x131f125a0ef1f200280b13c80c13503a27b01b25c2ea2f18ac00009b0a009c11180c0002530b680a80b00000900a29824a1de29d1f92c625025129528280725d25224f8a80c508107880926526a1e32991e28a900000900a29824a1de29d1f92c625d2b72978a31da8a80002502513132f98942b700900a29824a00529528280789889d05c05b25d89e06124f0012521de29d1f92c68030508a428408b12f0860841ce29b8a60131f125a0d60ef1f200205927b01b25c2ea2f18a700000900a,
0x1962e70b01668b400080d1d22540b51628b30002aa26a23623580d2532541a98b20000022521818af08480e0000020140270de1cd2d00848af08107826580d2532541a98b000025029589b0b628e1a92da0942540b42498af0002522512840140270de2d00590c218208107826580d2532542e711413f0988ae0001bb1bf0b580d00089d24f00129800900a24a25031329528225d2522b72f90058942518078981de29d1f92c605b89e06180305005c29b8a428408b12f1ce0840868a71db8a9,
0x8078981de29d1f92c68ac03f25d89d89e06103912100105c05b24f2528030500678ae06829b8b08b41f11f28b808130a0ef0138b900000225d25225124f1810848b72d027b01b01225c2ea0ef2f18b80008b60b613c13580c8b70001bb1bd25380c1358b60000b60b513580f00000100a29800924a2f931325d8942502510052952828072b78981de29d1f92c689d05c05b89e06124f2528030508ac03f0391210678ae0688b000280e0810782658b20841cd01b2e81392ec8b32d00cf195055,
0x1750618030590380508bb0d11d301b2e125c1f12ea1f28bd00008606812f12403981000000125100900a3138ba01625028228408880405029503322605b05c08b0760150052f929824a2b729b2522a61cc1752250810780590382650d101b2f31f10121f22e23042ea1c11951380af0930b40fb8bb00025000a3132822950052f929800924a2b725100125d25289480789889d05b89e0618ac03903f8b90c217d1ca05e05530a0cf0138ba00000900a29824a2b72f9005250313295282894251,
0xa29824a1cb2471de29d1f92c60062f92b72512508091e32d08c01e20dd1a52e123a13923b2ee0aa23d11323e8c20002b60080ee0068bf05c24f1760028be29b2512500f018102a08607a2ef1791822660672bc2991231261e31f21e21f10e58c10002a62b722824d22708607a2252660dd3052d01b08c00002933120812790f002a8bf00005f05b27929302a0811788be0002f929800900a24a2b729b25100125024f0053132952828ba01501628408807608b80403305c05b8100c725289e,
0x60088c505c29824a2471de29d1f92c62b729b17802a2ef17906706f2942c10e705904b25a1f10021f21811262db06c03680c3041bf8c600029330b31207e0810142790f802a8c500000900a8bd24f1cb2472b60080062f92b72510011760028bf8c301501602530e8c40008bd24f1cb0010092b60060088bf05005c1762528be00a29824a2471de29d1f92c62f92512500ee8c108207908130a81026628102a2993050148c22e28c30008bd2b600100930a02a0812430080ee07924f1762ac,
0x2eb1350b98cc0000590380dd12404907a26b8cb0002b600800624f1cb00a00925029327830b07e0810590f028b02a0681792c108b8ca00000900a8bd24f1cb2472b60080062f92b72510018c58c825d01501602525a30e0028c900000125100900a8bd2b624f1cb0060088c52f92528c48c70150250bf2e90028c80000092528be25100a1cb0060088c505c29824a2471de29d1f92c62b729b8c608208107830a24326502a0610bf2fc3051f12e22b13150f68108c70000092528be25100a1cb,
0x24a8bd24f1cb2471de29d1f92c62b60080062f92510012501760ee8ca0580508cd08208107830a0e226526b02a0682993052d028b30c0dd0380140490ca0cf8c203c8ce0008bd24f1cb0012518c92b60080ee8ca05005800900a29824a2471de29d1f92c60062f929b2500f002a2ef1790678cc0590388cb29412412608b07a1f226b2661f11e32990e51e28cd00024f8bd0011792b600817600900a29824a1cb2471de29d1f92c60062f92b729b25125028b08b2942c10e72d01f10c31f2305,
0x8c900900a29824a8bd24f1cb2471de29d1f92c62b60080062f92b72512508ce8cf0580508d18d22c806124329408105904b26b0c306c0041818d30001e01e128f23f2f01d713913e2562572580b90a716f8d200000900a29824a2471de29d1f92c62b729b2518d005904b05d26b0c324c06c24312f07e0672c10e725a1f13051f21371361350a68d10002940dd06b04926b8d000000900a29824a2471de29d1f92c629327830b07e05904b01428b26b0f606806b2c18cf0002528c900900a298,
0x2f92b72510012500ee8d605c0501d312e1280b30b908607a03f0ed2662ad0142aa0fe1002362351bf1362540931130fa0a18d70000ee17625d2521cb24725127830b31205904b01427926202a3051781370792e71bf8d600000900a29824a8bd24f1cb2471de29d1f92c62b60082f92518c98d425d01501602530b25a0580500020de1cd04b26b07806c0f08d50008c900900a29824a8bd24f1cb2471de29d1f92c62b60082512528d30150160251780bf30b07800205826b27b04b8d4000252,
0x25d03d2522792c002a1e61783030798dd0008d500900a8bd24f1cb2472b60080062f92518db01501602530b25a3070028dc0008d500900a29824a8bd24f1cb2471de29d1f92c62b60080062f92b70018d78d805c05b0501d312e0b30b906d06c8da1568d906104b2948db00009b09a13e2742f08da0002711bf2f02c713e8d900025d2521cb24725127830b31205904b01427924c26202a0f42b21783050791371bf2e78d800000900a25d8d529824a8bd24f1cb2471de29d1f92c62b6008006,
0x2982b78de8e000600830003302c02e0c98e10002cb24a2512502828df0331de1df3218e000025125028207b08826628401625d0040030142cb24a0012932780872f40b90b71561580702e732126e1bf1de04b03a02c2e61c03170570100d73142f50118df0008dd2cb29800900a24a2510012a72500800660772932432fe0330888070101de30022c2ef1df22b24e1231e38de0008bd2f929800900a24a29d25100124f2b61cb0060082471de1f92c68d58dc26c3010500340470162780c926b,
0x2cb26b04a8e924329408705e12428b0698ea00008806f28b26605e3051581570a608e0b01458e90001840690ed28b01405e0cf8e800025d25200124f1731702cb2508e38e508807b8e42663058e70002518e22cb2fa2f80148e60002940f405e2448e500008806f2803150708e400025024f0ec18707324407204e0510ed18801402a0cf17305e8e300024f1702502952cb0010800660772f62432fe0e21cf02a08801606f0b30d926625d0d70513050491911572900958e20008dd8bd00a009,
0x2e88ef00025024f27e00c25d25229308107e0012518040272780052bf8112b72ab17f04505f05604d27918026102306706f08b2990e80208982d30622392382370db8ed1e61e51e22e81921942548ee00011911b0548ed0002b725125024f29800900a24a2f98bd8dd8e129500600830020624720720820920a2c920b1700028e602a8eb01581100000124f1738e21702502952cb25d0d72528e726c04e0518e88ea07b07c2940f405e07928b18106904a1cf0c30b33051592f02ee14f8eb000,
0x25024f27e00125100c8040272780052bf81129a25d2528ee24705904b2128f51ea0171eb1ec0ce1ed0390632d42790450201cc8f600025126225208107e25024f27e00500c2bf8112b78ef8f004518208b8f406106b8f18f50002522b729b0c52a12118f21378122532e71351f11f28f400028c2da16608c0ac0fd81200080c0b51bd8f20001b41b080c8f10002b729b1d12d42532548082fc1141f18f00002998112b729b2ab2410620762342392fc11b1b62a92381f11e62e72371e51921e2,
0x6b12c9000002268112b725100124f2522a617f1cc22504b0192620ce0390342790230202e82e413810d2548ff0008158168fd26405904b03905f0cb2620190031cc8fe0000c403f05f25f12c2970611dd1da1dc8fd0008130632d48160000570360cc81500005f05e1208140002262b729c2a61f32251f51f61f71b31f881300029308127800125024f24703002c02e0cc0578f717f12c25200306b17e2660860680760e48f800029308107e05f04d2791800cb0230670190e88f7000293081,
0x199060002518112bf25024f27e00c0050018040279048f82930812788160450468ff90500000125125024f27e00c80400590131227902329308107e0272782bf8112b725d8ee25224705904b2629028f00451cc0208f52139030612149040002520c530580613719e2e790300029a0628ef1ed1ea1eb1ec90200029308125024f27e00125100c8040272780052bf8118f68f88fe0450468ff90004b2620031cc0190ce03603926490100025024f27e0052bf0018fd17f30800301926227d03a,
0x29990c2692d301706b18990d00006207611d11b0341e60cb1e51e290c00025d2522782932b717f05f04d27918026102306f08b2d306290a2e790914d08e0b00a610090b00015a15e0b70a313690a0002e708c0ac0fd9090000742d881700081125024f27e00500125100c80402727803081502e02c2472ce25d2529062932bf2b717f05f04d2791802610cb02306f08b0170c512912b31e07007a31f2ad0b889711190700025024f27e00125100c8040272780059013129049052640363082e5,
0x80402727800524703002e81591026405f17f12c00306b26627d07601726991100081125024f27e00500125100c80402727803081502e02c2472ce90e2bf2938179062b725217f05f04d2791802610cb02306f08b0040170190c512912b17a2f707007a15a28d90f1562530a510d9100000b88970b514a1120ae90f00081125024f27e2bf29381790600125100c80427800525d25290790d2a90452341cc17f24104b2690170200ce27903990e00000c25d29381702727800525190b05904b262,
0x24f27e00c25d91505b05c0330058112b729b1d12532548101a916a1f12ec1f21392ea9180000de0d10200390dc91700025205904b1822d607608b0361d18102541d591600025024f27e00500c2bf81125100129327880402790681790e9119129132a904504623424126901726806b91404b0ce03603926491500017f12c00303a2629140008158fe26431291300091190e81125024f27e2bf29381700125100c8040272780058160450468ff91200081125024f27e2bf29381790600125100c,
0x4023481981a02701b28425c2ea0041391812e40840cf30d01291e0000de27b01702000425b81a0002bf24105b25024f27e00c25d2521cc17f05c0330052b725105904b1822db08b2dc81803903f0c200218108411e06191b02701b25c0cd80f0121d08190002512521820c20021810862db1cc2d91af02080c13713581225391b0001ce13602080c81800091524f05b25027e00c25d25217f0501cc05c0052bf81125191691702701b28425c0041810849180769190002bf25025128408b25c,
0x5005c0331392e481d00017f00381c02701b25c9230008150cc0c403981c00003322605b05c8112b729b25124f2522a681317f1cc2250630610500590191d10c518225325430400208b8101381f21810b31f10841000fe16a09e92100091505b05c03325024f27e00500c2bf8112b700125d91e07507d08a81726826501b0172362aa00423527b81b2a90400462342db2dc80c16716409792000012d0cc03981b00025024f27e00c25d25291505b05c0330058112b725100117f1cc0509192a9,
0x4603881a0cf02701225c19e2ea09413992b0002511822db0840a71c41380b992a00092091505b05c03325024f27e00500c2bf8112b725100192692792392802728407608b8100c792900005005b05c0cc91781d1cc2b092800022600500c8112b729b25100124f2522a681317f1cc2250630500191d181a2543040271381f225c1f12e892700092091505b05c25024f27e00500c2bf8112b725100192192305004b2d603981d81e0190da0200db02728407608b8100c79260001cc2b081e000,
0x18107a93200091524f00125181125027e2bf00505c05b9209290400332a923424192b92e0502b72db2dc9301cc18292f01908b0272680c725c07a0682ea12781d9310000ba25513913a28c0940ac16616106f9300001cc18201908b2680c707a0680e492f00017f13400392d81f02701b25c92e00001926825b06b02012c26903f07f18092d0000d23080390c481f0002bf8112a923424104022625024f27e00500c2b72510012522a681317f1cc2250610500193040c526828c00218107a92a,
0x24f2521cc17805600c0d827802d03e03a2d620c20d93507008318b02712f17b0859360002932b729b8200621d12532543041991f20971f11ac9350002b72fc20e1f10e88200008112b700125024f27e2bf00591503305c05b92093207507d08a81726826501b2360192aa0032351740d281b0040392a22a904081f21723403881d2dd0b713693300092091505b05c03325024f27e00500c2bf8112510019292a904023424192b92e9310460380d10cf02701b01228425c26825a08b0030020c7,
0x3e1f20970791f11010b308e08d1382731eb8101ea08a08510427527108f93d00000600831227902a25124f93982225282326402530882400025d27702904327a8230001cc17804500c27882200000600882131227902a2932b729b24f9370253082642528138161cc1780622d500c1d127825325430404d13d1f22611f10042d217a08d08306c2712751ac0a093900002c02e0c982100029324f93625d25927700c2a10360561780f00c91d625502e2111d12130622149370003122932512a0,
0x1ea13f0591803099430002528111d12530012792b725124f9401cb0bf00294127802927a05a0380cc94200029304d05927a0292d22830b308e08d08313727227409e9410001d129300100c2d52782d204d0b308e08d26127300428308306c0e712d06a9400008112930019338240741d125400600882131227902a2b724f93d0570360560c98252b20eb2a12112132142152161071060970aa13e93f00000c2d627803a8250008112930741d12542530818213122b729b29a0d830413d1991d5,
0x2b227a2a10412113042132142152162460b30b41381a11eb1ea94800029300181193382407400600882131227902a2b71d19442640570360563080c902582525d2590eb0292a12112132142152169461081060969470000082b782624b10908c9460000970aa13e8260008112930019338240741d125308100600882131227902a2b729b25124f25225493f02581381630830413d1f21f194294300c0291cb0bf27a00205a1749440002b713d00129a24f2782d20b308e08d1382732721eb0af,
0xd80d094a2111f12162132fc21594e00093300100600831227902a24f2519478212938118240740819488272b22a10eb1cb2b727830b04602394b0360c921121321421521694c2532542e711413f09894d0000082b71a22460b30b408c26f10713f0ad94c0000088112b70d821121321421521694a2532542e711413d13f0af94b0002b729a2460b30b41381a11eb1ea94a00025231200c27804627a0273080d803e03a17426100482700002a0088112b725129a24f0450422782cd0d800c029,
0x94321006120f0e195400081194a95195300025203e03a17426100482800000127925127a02302902a2930080062b72a00c926020c0020b620d95006128308306c0e71ab20f09308f21013d2711010a79510000080068112b70e10ea20f0172102e10fd26f09495000025202a0080068112b725124f2782cd00c0291cb0bf27a2a10410383040c994a21121621321594f00094729300181193382408107400600882131227902a2b729b25124f9488271cb2b20eb2a194d02927a041043038304,
0x368152252940c801b02722706307603f25c25a2282292fc2811ce22a1f107006f2e02e895a0002d60390dc0da01b82a00007407527f8290002b729f29a05004b0dd2941ea2010631ec2021ed2041b120595700093300800625100131227902a94795526482330802595600094729300181193382408107400600882131227902a2b72512a024f94e02581330894f04604527a0290238280c926020c00220d95494a9531cb0eb04b0612612830b506c13626e0959550008112b729b2532542d2,
0x9670002540b418d82c0001130aa09f1ae1a507a96500018224413a0710ac0a916a9640002b72fc2281f10ee24596300082b29405996200006306f2280ee96100025205b0338112b725095e95f01c82995d9600002b729b00125b2ea2e81f21f195f00005003313881d2540b418d95e00005095782b0590380dd0cb01895d0002b729b25118224407607127f0f70621f12fc82b00025295605b93300800624f00c82917f95a1cc02a95b00005000c2a629c05c0338112b729b25100182a95704b,
0x1f10172e196b00025295605b05c0339330080068112b729b25100124f95b1cb0509681cc2b20740750720020ee2e996917924506e1f10221f21752810590382b812596a0002521cc82907207424f1cb02917528103807182c0f61ae1ad01e8260a119296900095624f95b1cb0502a605b05c0339330080068112b729b00102a17996003681522522796196306282c96727f07201c1ae1ad95f0aa13996800024f0011791cb0502522b725125096201c25b95f0041391812ee96502230d281085,
0x24f00c96f02a82a97117f05004b92801b02725b95f00413918130d82d97200081105c82a00c05b03300130a9700360c803f03a1ce29408a9710008111d12542b730404e18a13801795f97000000c81196a1d195605b05c0339330080062b725100124f2e296c18012f05096d30801b02782d30d13913e1400a396f00008308428182d0002530338112b729b95e3040b31f22d21f196d00005b2521cc00c05c03381108208a29496b0360ca2d603a96c0008111d12542b729b30404e1f218a138,
0xb40b80fc83100025295605b05c0339330080068112b725124f96a1d12532549721cb0eb9752e22b22a10022e982f2168302132110c803681d03813d0b30a317510102297800021421583000010710682682f00095624f9721cb05081196a9330080eb1d105b05c0330062b700102a17906f82e01c95f81d1391852f006706a27227309997500006e06f29404b97306712e18a06c01818982e0001d12b729b1850e70361f13041f297300096a25295605b05c0339330080068112b7251001,
0x2b730400c00681100129a30a94a97d2940462db97e25b95f8311a11381ea1eb97f00001701b80c0f42b907913b26e0a797e00007d08a1a40f109209501713c26e80c97d0009560338119782a92342a221704025205b05c93300825124f21824106227f00c97a1cc2b20720020ee2e997b02202924597c0001cc07217528104604307113397b00024f8112a92342412a221721806227f00c1cb0502192400402520080062b725100125002a01c25b95f1392ee83113b04324413a1ad0ac97a,
0x9861ea0171eb2e126f1380a798700080c1a11350b998600000c97c95697804005b05c0339330080068112b70019810360432db8329832ef30a1341260500671a40a30b113913a2700ac98500025430209711783200000c81100198225b95f83126f0ad0b111898300001701b80c0ea1a10f20b306c19026e2f098200000c97c95697804025205b05c0339330080068112b725100124f30497f17f0509800170d50dd03f0461ce18206a08512619c81d0b39810008112b700125b95f831138980,
0x1a280c9861372b308c98d0002b730498001801c0d50dd03f04604b2db80c1351361370a698c00097825295605b93300625198502a98a30804302717598b00093398502a00c97c95697804025205b05c0330080068112b72513049870509888332ea2e125c02398a0001391380b409d0fc83300005004005b05c03301701b0d50dd0d203a04681d2db0b909b13598800095605b93302a1cc0060082e200c04005c0338112b725100129a24f18008a0822940461752db0270232e90020c103a,
0x25205b9330062519920360430d017502399300098b24f93300898f2b22a181197c0eb1cb95697804025205b0330062b729b2513041a29910291750380ca0d02111f101e2132fc2152162461030b399200005004005b25199002301e1750dd04699100005b0330e00d004b81d0b909a13599000095624f98b1cb05081197c9330080eb97804005b05c0330062b700102a17906f06e98c04398e01c95f13913a2f02ee0ac27498f0002b72db24f1cb81129483204b1a298d01895f13913a0ac98e,
0x20c0bf25a20d00c82999704030499981d1800829981a102301725b99a0002b73048110b30b90fd13b0bb9990002b730408299595006e1d409109214099800095605b2529339960241cc24f0080252e90020bf00c8290062e230881100196c1d118096d99700025295605b03393300800681125100124f97804097c98b1cb0eb98f1cc2b20022e999317930a06e9949950360430d01750229960008112b730494a9950002a12b72512160b68301d42130222111750ca03899400098f956978040,
0x95605b05c0339330088112b729b25100124f25d25925e00c0292a102a1cb17705099b1d12cc25399d1f101e1f218a13c2551cc30c08281099e0001d124f1cb05000600805b2e205c0332b725099c0032551011d611613e0b307909f2f081d26627118524899d0001d10080062b71750380ca18521106821330c21421512e21682d9461aa99c0000720731cc1d681e28125519207001e0f899b00095605b05c0339330080068112b72510012a024f2529960250248133082e90d22e21cc004002,
0x99f2a221704099a05b05c9330080062b729b25100124f25d25925e00c0292a100202a1cb1770508342cc9a18350ca0d02111f101e2132fc21521683625325513c9a40000082461030b383600005b05c03381d0380ba2db8350002b729b2512501751cc0460380790d01f101e2fc06128a08630c2661d32ad2992ea0b91351e21e39a100007321828106283400099a95605b05c9330080068112b700124f99e02502481c0d22e205081d0dc0db0b30b901e1012e10ba0172e90bf00299f00099a,
0x8380580509a926c1d12ef2539ab1f11f22923042f00491392d61350380b70c39ac00025024f28505026c29502a2479aa01801b3109ab00026c25024f2852470012ed25b2e89aa00005800c2472950062b729b2519a82d603828b2440760710f727f1f10622fc9a90000499579a800027827905d83800025024f00d00b27e8370002b700124f93300600895603305c05b99a99f0409a402502481f0d22e205081d0388350b32db2e90a20a309b0020ff1360bf04b00c0170de9a5000956033811,
0x700760730f783900083725024f9a528500c2472950080068112b729b02a9ac9ae9af1d19ab2531f11f283213c9b000025024f8379a528505005800c2472522950080062b725182996282b06307605903811f2df0d108301b02795f30d1399af0002508379a529502a24f28500c2470080068112b725100129f29330b27827902705904b03d28b2620c80040353110d320101820295f9ad0622d526b06c9ae0001b12039ad0002508379a529502a24f28500c2472520080068112b729b251001,
0x4b30f26c26b1eb07d1ea0f49b60009b083725024f9a528500c2472522950080068112b729b2510019b20580509a926c1d12539b31f11f23040491359b42d62ef0382920c32f00b71399b500002301e25a0db01b25c3059b40008112508379a524f28525200c9b09b29a91d12542530500582472950062b72e72d20b313a1380380492d69b300083725024f9a52852472950080068112b725100129a29330b27883805904b02328b8391d12532542e72d21141370b308f13a1041eb1ea9b2000,
0xc90d003b9be0002512620042782932b729b27931103d0830860c926003583d9bc1f11f226d80f06c1d09bd0000f708b2e783c1a49bc00013f13a13709b83d0000a60b008e10083c00006221883b00004404527883a00083725024f9a528500c2472522950080068112b729b2510019b09b51cc8291d12532549b605805026c08107808226b2651e32990041e21740e60272e317530c2fc0380681f115b0d02480559b700083700c82925024f28524729500800600129a29330b278081027,
0x8119bf04029500600805883f83205025102a97a9c103828b9c404b29481a08b01b1a495f0b10af1519c500025183d0c38401390b90b71359c40002f00ac27084000013c13e2ee83f0008372509a529500181124f2859b79bf00c24705883a97a02a0400500080062b783298330a2ef1260671a40b10a32921392ee9c100006a08b0850e783e00000c83a2472a22172522950080062b725129330b27802704604b28b26200483b9bd02a0231cc1749be03483d2e790983c16608a06a0850e79bf,
0x1850679cb00005083a24729500800629b2519a80cb01884128b0592940dd9612252279ca0002b706a08b83e0e91f10622fc84100083783a2509a52950018389b202a9c80002522508379a529500800624f2858112b725100100c2479b783a9bf05805004083f8329c51cc8299c60d217403800428b9c404b2940de08b07d0172651a008109b26f1392f09c700083700c83a25024f9a52852472522950068112b725101b02725c2ea8331750439c60002b783725024f9a528500c2479b783a001,
0x2890e70591f198e1f29d00002472a625282995d9622259612279cf00024729500800629b25130b27805904b28b83e8410229bd9ce00083725024f9a52852479c72522950080068112b729b00183a9c80509cc1788291d10eb26c25408107808227f26b2650611e30492992fc1381e21f12e19cd00025024f8379a52859c805883a2479c72a62950080068112b729b25100102a1799cb03828b08b83e8412891f11d104b05d1f22530c30dc0da13502201830525a9cc00005083a2950069ca26c,
0x1f18261139d50009cd9c725024f8379a528581125100130b9d30231799ce9d400025125024f8379a528527804b0592622529c79d11782930818292950082b29cd2470068112b79d283d2e71a294c0ab08c0b61009d300027804b0592472b729a1eb0341ea0c930503d13713683c9d20009cd83725024f9a52852479c729500800681100102a1799ce0580509d004097a0eb06f28998e0469d100025024f8379a52850018119cd29502a9c71799ce05005824700800629b9cf0eb26c06f06e067,
0x9a52852950060088422939d78112b725105d05228906f08b2cc28b06207005a0551b20b92ee1399d900020602b2072c920920a8420009c72522508379a529500800624f2858112b70012479cd9d11782b28290020eb9d40580501749d504083f8329d60460432940e00dd08a01e0f39d700083725024f9a52852472950080068112b72512a72a01759c402204b0cf29420c22b06120d22d20e22e19c22f9d60008292b729b1d126c25325482f08107808227f26b2650611e32990b52fc1e21a5,
0x9e00000f69db0862530b92ee1659df0002950060088422b70590382890c92cf2112142138430008119d783729325224f9c79dc1780742cc0812509a52852950060088422519d902994827a26c05904805228924c9dd00083725024f9a52852950060088429d79c72a68112b729b25100102a01c1792799d995f9da2cc06f06e2890592e527a28b03406a13a0e306c0e40229db2531a219c08c9dc00019d1aa08c9db00029307406207096311e22703c2250d89da00083700127924f9c7179250,
0x7207528905904b05d28b0c30712990f61f11f22fc26d0789e301e8441e21e51e71e91351371360a69e40003051d31350b99e30009e004425024f8379a52850500319d79c72a62950080068112b729b25100102a01c17925b84428908b96106328b2272fc0382251f182c1382e89e200004b05d0da8440009d79c72522508379a529500800624f2858112b729b2510012938429dc1782b20740812a12cc9dd84327a28b02917927908a06e06a28904b03d0c903483d9df1f10221f20e426d06c,
0x2859e00500310589c72522950080062b725100102a01c17925b06f00428905928b06a0e306c9e795f18113930a2f02919e80000448449e700025024f8379a52859e00589c72522950082519e49e51782b207207500228917405928b1750710220f69e60009e425024f8379a52859e00500310589d79c72a62522950080062b725100102a01c97a17995f1392f02ee14c29125430a1389642250592272899619e500025024f8379a52859e00500319c72522950088112b729b2510449e21782b2,
0x2519ec0bf0eb2a100284306127a28904b05d04526b27906c0292839ed00029329500600884281306202500c27883a05904b8162d50c326b00406c2839ec0002522508379a529500800624f2858112b72510019c79d79e00580310509e62cc9e81782b22a10029e91749ea28b17502902217930a06e06f06a9df28983d04b9eb0002950080060590382890ca0612112142139ea0000441d126c25430a08107808202926b2652811e30492991e21d50e30689e90008119d79e62cc25024f8379a5,
0x24f28500c27805925104b0c300417428b2931cc08100600884281306229c1f31f42b72a083e9be20c03420d83d9ee2830840860e720f2109ef06c2c32c20a90ac16a9f00008379a525025124f28500c27805928b04b0c30042959eb02502400600884281329c1f31f42930622520018119ed1cc0811749be0349ee2830862b783d83c2a020c20d83e0ea12a01703d9541c78319ef0000080068112b707d0610ea0172e11d21380b89ee00083729325024f285295006008842813062024025252,
0x2858112b729b2510012a02938428131f40629ed1cc0819f10bf0eb2a100284306117427a28b28904c9f202917927906e06a03d0e40c906c03426d83d1f21f19db2530b694a9f300004c0618422b728308406c26d1f203b1f10c983e0e720c03420d83d20f2102c32c20ac1aa9f20008372932509a52959eb0242520018119ed1cc08124f28500600884281306229c1f31f42b729b25100c30b27805904b0c39f01f10231f227999503d80f2609f10002508379a52959eb0250018119ed252024,
0x2508379a529500800624f2858112b725129a25229c9eb0250241f39f30580310508131f49f60bf0021740440cc0db0381ea1ec8461f00b30b91ee9f826c2890639f90000cc03804b05d0c30dc01e0b71011360a39f800013913a1380a984600029c9eb1f325024f8379a52859f30311f48130500582950240252520062b700c8459f583a0401749991391380bb9f60008112b729b1d10db2543040171381f22e11f19f500006206327f84500029c9eb1f32508379a529502402525200800624f,
0x438490002cc00c83725024f2852950060088422b729b25127a28b02917927908b08506a2890e404b05d03d06c0c926d0341f283d1f19db0a50a625310f9ff00025029525183724f2859fb84702500600884229b27805904b28b8480c708506a83e0e10e41f106c1f226d9fe0000860680e484800029500825d25925e00c2cc2a102984327a84700083725024f2852950060088422932b729b2510740620702fc1f19fa0240f80e800c27805928b07306a0c79fb00025d25e00c02a0f89fa000,
0x86a0504b28906121411c2131ed2111ec0d61eaa0600025024f0c300317817507904426ba0500025024f8379a52850018119f9849031058295006251a01025024a0200ca030380cc0d2044a0400025024f28528b07607328926704b0740c3178003a0300025029500629b2512a08458292182172a20cc20c03820d28b820071a0200025029500824f28583700125d25e00c02a1770720731780f028b00305926628906ba0100025029500624f2858372519fb8470259fe9ff05a0590382630cc,
0x17a018a0c00081125100125024f8379a52952850069f9849058a04a0702502484a2cca0a28b0380d20cc04484b00025024f2858480c708b08506a2890e404b06c26b26d040a0a00025024f28584903105829500629b251a0828b0590380d184a00025029500800624f2858480c708b08506a83e2890e10e41f104b06c1f226da0800025024f28503129500800683700125d25925e00c2cc2a102a029177a060590389ea2890440610c8214211213a0700025024f28505003105829500829a28b,
0x25028208807b28426602329929e26a1e21fda0e1e31fe31f1ff200a0f00084b25028207b00127805e27925108828402326a2660040100462930870800642528112b702c02e82182c0118151cd17a1990540201d43162530a4317a0e00029383b07007484b0642528112b729b2510012a025027aa0c00600831282127921702a0232a21cc82083905620d1b620c83c82c13da0d00025127a27829308708006425228208807b1822b526605f05683a83804d02c02e0040100230ce0c931f011316,
0xf0260028212fb28331417a00801307b01926aa1400029383b07007484b0870800642528112b729b251001a1000c007a11a1203f03e02e27911c2fc2ff0280292be1f117b0060e8069a130000d80d4043a1200000700c29308725127a0292ba2792a203f05f2172600d818203000205708828aa1100029307007484b0870800642528112b729b0012a0278a0d05e046279a0f00600802a8211cc8202fc05604d20d1f10d820c83903e8252f72f4a1000000127805e27904684b2930642b7251,
0x2b729b2518458292fc11f1b41cc1f107c08708926629984d8f180ca191e315800602a1e22e783c10ca1b0002b729f29a1ea2011eb1ec2029ad1ed1ef1f084d00029b2b72fc1f11b48f180c1e31581e22e710b1a50ada1900084b811251001250293064074070a1381302c02e84ca1700c0078210d400f03028427a088069041125a1800029306481384c087252251278a14a1505e279a1700000600882184c00025228208807b28426602602300426a17a019a1500027802e29308725127a260,
0x25100125024fa1803305c05ba1e8131f30600640658451f400c00717202401902825b1732ba004039040304a2005e28a07c2fd0e600fa2100025b2522442db85030a84f10c10b0b1a20000127182089850000a1805b05c03325284b8112b725100125024fa1b00c00717202801c1732ba25b03903f2a22a90400d721723404383b2182192412442db2800602400ef06e12630a84f10c0b10af0a3272a1e0000b80b70a016884f0002b729a1cd0221d40b90b61031ea1eb13a1c30a584e000252,
0x854000250a2129500800684b293064852853a27813a2800029383b811250a212950060088528532172a229b2b784b0642fc1f1070074087080252251001a2300c0d4a2627903d03c2891b20880b92f4a270000280290e817b069a260002062078530002082092c920a85200029383b07007484b0870800642502950080062528112b729b2510012a02788512fc2171f12a283928b05e27902a1cc82004d20d26120c0040ce2f717a2f401ba2300020602d2070c920885100029c25284b8112b7,
0x2993051581b02e783c1e310c1e2a3100082984525185685527f28008807b06f26627c0e23050661561d30b9a3000004e05111e8560008118548452182172a229b2b72fc1f184d82925284b2a52512501cc0510d385527f07ba2c224223222a2d0373040dd19203a1b00882660b7a2e0000cf03d03a2f711a1b107fa2d00029b2b72fc1f184d84b8112a08200e820d06620c1d30b30b918d2d2a2c00008008707011c1d30530b91b285500028b2440880710f7a2a00002f8532082090c820a20b,
0x215216a358581932c40b30b408c14c1ae10a0ada370002532541a98580000088112b729b1f101e1f283625325413510410609aa35000a21a28a3100c8112502950060088542ac25284b2b729b00124f2182fc84d2171f12a20d4a3217303d03c2890df07523a23b23c8572800ef06fa3400007085585685700084d00c2b72510280291722b20512a18552112812130692140e2a3200081125029500600885425284b2b729b2510018452fc84d1f1a2aa2e02aa3007007127f28007b06f26627c,
0xa388131f30250240600640658451f40e228900c1720bf04405105d04d2a10020d41732110292132fd2812151cd07307121605330426d2c40770b30b41c2a39000811250a21295006008a2885425284b2b725100129a24fa3100ca34060064065289a3717303d05e05d0d42440d92a201c21725b95f0e62190772408311a71681ea1eb13a0b00ab10ea38000a2125084ba340652890642950080060600e2a28a3100c8118542522b725124f0280291722b228104405104d2a10730710d4211213,
0x27b05785e2540b40a90fda4400019a1980ab85e00015c15680c85d0002530b90a510d85c00025125084ba3900d28208807b26607529502c2ce00b2528112b700124f859288a3c0112e826aa3d17201f85b2e7831111a3e0ab043198a4000015815e80c85b0002e70ab193a3e00025128802c2ce05f0562870df07f04105415a82c2e783c19814e0aca3d00085a0df815043a3c0000410540cc85a0000800870702f40b90b715685900029c25284b8112b725100125024fa21295006008a28854,
0x1531520aba4a00015815e0b70b50a014911209fa4900012606685f85c15c1560b80a0153860000250251a3900d84b28208828402607b26607529502c2ce00b8112b7001023a4507028885a0cf03005e82c81528707f85f83c1540ab0ac08c102a4700015a1580b785f00025128208828402302607b29502c2ce26aa150190870e828806685a1d40cf2530b903019318d15a08ca4500025125084ba3900d28208807b2660040752ce29500b2528112b700124fa4001d02101385b17305f18205e,
0x308620d7026a4717305f2e218201f019055a4a254831a5000005604318286200025125084b00d28208807b26600428429502e02c2ce00b2528112b700124f00f01017305f0c117218201f05505e85ba4d02127b85c057a4a2540b40a914510f0b0a4e0000df2e7057043a3e1930ac08c147a4d00085d85c01102126a86100025125084ba3900d28208807b26600428407529502e02c2ce00b2528112b700124fa44026a4717305f0c117218201f01985a05e27b057a4a254831a4b000a4985c,
0xd29502e00ba5000725184b2528110d424f170002030a520d700128402917305f00f2e201901f02602c2ce2b7182055a5607b077286070a5785c15c1c58658080a00b40fca580008112b715e15a0b30b909b0fc145808a570008112b7251250266a5485c865254831a560001521530ab8650001588640b7a5400015815e0b80b514a10309786400005786308808928aa52000043862288074863000250a3900d29502e2ce00b25284b8112b725100124f28208807b075284266a4ea4b1700d4,
0x2822860290462baa5d0002512842952b729b2182fc84d2171f12a22ba0d402901003f03e28207b07585b2e783c19314e0aca5c00000d29500b2b72a529b00728207b0752410632342fc81384d2a91f185b8612e72241932230ac08c2220df057036143a5b000250a3900d29500b25284b8112b725100124f2ce02c02ea500071700d4002030a520d7866a5808808906907307128612508031d1311b904f80817302817217a04801a26131c10b1440ae0ad15da5a000074075286866000250a39,
0x8929500b25200124fa5f064286a602a204521717221901f02801c24017303903f1700d70020571cd02126a0778671d310304f0b61d4a620000b30b91b81ba28e0ae86700000725000d29500b2522b72512a724f2ba0d402902803f03e03a0c01722610020561cd1d50212540b40b88061420f922b22ca600000072522b729b2512182fc84d2171f12a28582ba0d419302902803e0c01b52a100209f21128a21303a2141b00ec077a5f00000b00d251a5ba5d813a5ca5e000284295064065288,
0x3931a00f0d6a6704f0b91d4a6900029c1f31f484b81306425000d2820078112b729b00127d26a0211f117c1f2126082a6600fa670b30b90b7160a680001a886828d094a670008311cf13b1c60b30a41a8a6600084b81306428629c1f31f425000d28200729500b2528112b725100129a2ba0d402902803f03e03a0c02610021cd01a02126a806077a648681ea00e1eb8331c2254a650002962e18671d81d9a64000103105254099168868000250a3900d84b811a5aa5e088282007071073069,
0xa6c033a5b25224f00b05b17201f05c2b7251001a5c06406528202801c2ba1732a204003f2170d72190432402442db86a09c0a024216b0ada6e00010c10b0b186a000250a3900d29500b25284b81100124fa5aa5e088089069073071282007a62813064286a652a204504621717221901f01902824017303903f170002a68077a6b0260210d604f1d40b90b6868a6c00025029503984b81306428200781129ba691f11f28691b81b70a40b91a8a6b0000b33191a810310c09086900025029503f,
0x3141d100e01805702325325417283c2d205f15408ca7200000b00c0052938520800870082d70f228201707b26886b00025284b8112b700125024fa3900d00b295a6c03305c05b17201fa6f08806907307128200702801c2ba1732a204003921712583b2182190462402db86a09c0a024216b0ada70000a3925224f00b25000d295a6c05b17201f03329c84b8112b7251001284a5ba6e8131f300f0260600651f42820282ba1730400393041cf0b30b410313b2b9a6f00025081184ba3900d295,
0xd4251269a7308001a2880d7043a7700025081184ba7085386b2ce2522b725100124f00800729528428202c02e07b2682660112990041e2a72a7301d01f17205f056173010a74253254a7528828785a1d419718e07f08c85fa7600007b08008785f17a83c08a15415f0aca750002ce1d128c0300cf04128808008785f1a383c0a80ac154a7400007b2ce2512690800662bd2881221e406f1e82871e905505e15815785c08e0b0145a7300000407b2682ce25225129327808008703026985f18b,
0xf00e27a17304105f12517208501c86d2532541521532ec0981591460b3a7d00028c1a40b108d09514186d00000800728286c000853a76a7900600d852a7a000a7625081184ba7085386b25225100124f29528402e1700d4002030a7802917305f17201c26807b07707c26928a01f0573120d800fa79000a7681125084ba7085386b29502e0d403024f17000202c2512842ce2522b700128227807b2682662991e2a7701d01f17205f0561730d7010026a740cf254041a75288a7800007b268,
0x2b708807b0652682662362992aa2351e21b01e51e91e886f000811250a80033295006008854a8100085384b250a7a08886ca7f00600d852a8000025084ba7a08886c0690892cea702528112b700124f29528202c02e00c1700d400203028628a0800572690d7a7d01f01d17205f17300e0e41cf01a0b30b415986e28c27225309811611009fa7f00008d0ae15586e00025029502e84ba7a08828200c86c08924f1700028110d403028a0570d7a7028608026902c0698532ce2522b7251001852,
0xa8500d293087811a70080a8106484d0f229b2b72fc1f181300625125026629985fa862f42ad2e81b01e21e3a8700081100c01b2e72e81a1a86000a81a7025284b81125129a25024f29586f86c28200ca83089a842691ea84d1eb06429328601f1720450d412e03ea8500006908925025186f28200c86c29529624f08007729328626801c1720bf05f04504d00280913012317a0851d90210e81d8a8400025086f28200c86c29500124f284a5d02981384d2ba17326903f0800d7288043a83000,
0x84b8112b72a529b25100125024fa8500600800d2930640800872fc81384d0ea1f10f2214213a89088069870a8b87102a01c17325b3122e82891b12e5035a8d0001720bf2a12110d40d70428710000f40e72282242272232252220dfa8b00000c02701b29427a25a2e52a10372110d8870000a81a8500884b00d293064a7081184d0800ea2332320870f229b2b72fc1f18130062a425024fa8707ba882f422122021f21e18a11d2afa122a8230a890002b725102701b25c2e8a8615aa8800084b,
0x871213a92000a90a8e00d006a81a7084b8112b729b00c27f0640800872fc81384d0f21f1a88a91000a8e008006a8da81a7084b8112b729b25125008807b0652662fc81384d2992aa1f18720e32e80661a115a1b10ea2532e704e1d400c06d2f4a900002b72361e22351b01e51e91e8872000a8da81a7025284b8112b725100125024f29586f05c05b86c28200c17202801c1732ba26803f04007707c17026900284d01f28a18106425b05e0792db84f86a25430209716ba8e000a81a702a6252,
0xa91a9684d0600640e127f281a9502907707c1732802b40e406e2ca022040186a97000a91a90a8e00d008006a8da81a7025284b81125100124fa940600640e127f28102917328006ea9507707c2b40f231a022a9600025024f2660e32aa23601c23517205b04426ba95000a91a90a8e00d008006a8da81a702ac25284b8112b729b00124f2fc8131f1a920ea21421387102a173a9301c25b2e81a11b12f425304e06d1d4a940002940f403d23c0d723b23aa9300008006607727f0e60e201c214,
0x351a7126079a9c00005b04405126c87400025024f0e301c17205b04428926b04d873000a98a8e811006a7084ba970690890e40250080e1a9000da8da812a62522b72a529b00124f2fc84d214a921f1213a8b87102a01c17325b0e32e82a321d1b121c04e03521a0cda99000a8e811006a7084ba970690890e4025a9000d008a8da812b729b25100c02701b27f25a25c0e30640802a321d2fc84d21c1f121aa862e81051b180f04ea98000a90a8e00d008006a8da81a7025284b81125100124f,
0xa9f29427f05904b0640800872fc84d0f51f102701b30b1712e80501b187700000b87600c24700584b2b729b25125008807b0652662ae2fc2992aa0042781f18720580502e827b1b1027080281a9f00025284b8112b700129a25024fa70a81a8da8e00600800da90a970890690e40e1025a98a9906427f87307787417202a01c17325b28095f00406ea9c1ea1eb87505c2ba0391321811c30400461cf0792f02db0b416826f09887600028929105e2f013a1651690998750008741a11d325404e,
0x83c08a15715f0b80b50ac0a514a1150ae87c00006507b088075aa5aa700005a27b8780210260410552e783c82c18d14e08c0a511387b000251087070aa426a01d02185c1cd15c15605705a09c09b0a018215928d18f05f86eaa500001117a01f019861aa400024784200787a00002b03225008807b2660040010800662bd2932881cf04c04700d0b30b429528402e12206f28705505f8780070290c80ca04301c15014809308f1a687900027b0cf02187800087684b2b729b25100b00c005247,
0x17a85c01985d87d00008706508807b85f004252aa726826901101f01d17a308]
private def mask2 : Nat := 0x1fffff7feb5fff1bf9ff7153a6f10b9ddd5a5c5a060000200800000a802ad7eb347adc03c681fc007f053e04f782c1680a0183c183c07070378554a39444171000000310005001000350195000001b500310191003500700175017101952000000001b101910c9000000000000001b5000501f501fd0530003500050000810fe7104000000000000000000000000000000000000000000080000000002000000000a2a418e9b8bf000bba55b850b00000714c0302aa00000000409a20b00e06100000200000e06100000080000606000200080000000000000000000000000000004000000000000000000000000000400000400200000041525512020ef7a331cc345dcfff0a52945799b6b7cf51d7fd5ff0000b50547f3fb0000350947fdff0002000014000000020080140000000000001400000000000000000000001000000000000000000000010000000000000000000080000000000000000000000000000000000404860061800000000000000000000000000008ffff9ffa7fe000679fffff9fb6f5ff7ffffffd7fffe4ff7bc70e95ff00000280040400
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
private theorem batch2 : Consequence (([] : List Cl) ++ out0 ++ out1 ++ out2) :=
  extend out2 mask2 556 ws2 batch1 (by decide +kernel)


private def out3 : List Cl := [
(0x40000000c200c20000,130),
(0x210000000001c00000,0x700000000000000),
(0x10300008583000,0x404000000000000),
(0x2000c88f000,0x80000000000000000000000000000000000000000000000520090102010000),
(0x180000401a40080000,0x80000000000000000000),
(0x400000000001c00000,0x80020000000000000082),
(0x12304228083000,0x404000004000000),
(0x20048087000,0x80000000000000000000000000000000000000000000000520090106010040),
(0x80019021000000000000,0x2000000000000000000),
(0xc2000200c000,0x4000000),
(0x1052000008420000,0x4000000),
(0x110000005148180000,0x10000000000000000040),
(0x1c00000,0xa0000000000000000000),
(0x32400b02141482000,0x100010080000000),
(0x210000a02101c00000,0),
(0x200000a02101400000,0x400000000000000000000000000000010000),
(0x8210000000000000,0x21000000000000000000),
(0x210010a02109940000,0),
(0x8010,0x210000000000),
(0x2400220000000000,0x100011000000000),
(0x2402200000000000,0x810000000000),
(0x224023003094c0000,0x80000300000100c0),
(0x2000202100000000,0x300000000000000),
(0x400060000000880,0x200000000000),
(0x2402260000000080,0x80000000000),
(0x2002300a00000000,0x400000000000000),
(0x201a00080000,0x1010000),
(0x20000000000,0x80108010000),
(0,0x10101010000),
(0x200a00080000,0x80800000),
(0x8600020000008000,0x10000000000),
(0x2400242200000000,0x100000000000000),
(0x600000004000800,0x10000),
(0x108080000,0x1000000000000000000000000000000000000300000000010020),
(0x20000004080,0x180000000000),
(0x108080000,0x1300000000010020),
(0x20000004080,0x80200000000),
(0x4c00000,0x80080000000000000040),
(0xc10000000100000000,0xa00000000000),
(0x2000300108080000,0x300000000010020),
(0x10000004180,0x80200000000),
(0x2000300100088800,0x500080000010000),
(0x804180,0x84010000),
(0x8080000000000,0x100160000000000),
(0x10000,0x1000000000000000000000000000000000000000000000000000000000000080),
(0xa000e0000,0x400000000000000000000000000000000000000000000000),
(0x20040014000,0x140000000000),
(0x100000000018000,0x20000002),
(0x2200230000,0x280000000000),
(0,98),
(0x820000008000,0x48000000000000),
(0x420000004000,0x160000000000000),
(0x600020000000800,0x100000000),
(0x4000200080e0800,0x140080100400000),
(0x8400040,0x10002),
(0x4010c0000,0x40100000000),
(0x286082c41c0,0x140200004030000),
(0x4180,0x84030000),
(0x20000088280000,0x40000000000000),
(0xa000a0000,0x80000000000000008002),
(0x10000000004010,0x160000000000000),
(0x1004180,0x80420000),
(0x320600004000,0x520000100118002),
(0x320688084080,0x500000100410002),
(0x4180,0x80430000),
(0x201e0000,0x80000000000000008002),
(0x8010020388204840,0x100000000010000),
(0x100000001140,0x22000000000),
(0x200a0000,0x80c0000000000000),
(0x10000f0c1000000c0,0x200000010000000000),
(0x8011200308184180,0x410000),
(0x11000100000000,0x110010),
(0x840000000206c000,0x141000000000000),
(0x4080,0x18000000),
(0x8004000082240000,0x100000000000000),
(0x8001300300204180,0x100000008010000),
(0x104200020000,0x48200000),
(0x840000000200c000,0x60000000000000),
(0x2000300262024000,0x200080),
(0x2008300088180800,0x400000000000080),
(0x800000000a0a4080,0x440280001400000),
(0x10022000a084080,0x440080001410000),
(0x2000300100000000,0x408000000000000),
(0x2001000a0000,0x100000000000000000000000000000000040a000080810000),
(0x2800080,0x280000000000),
(0x10060000,0x480000000000),
(0x400000004080,0x280000000000),
(0x81000200020841c0,0x40080008010000),
(0x81040000028c4180,0x40000000010000),
(0x600100000000,0x444000000000000),
(0x1000002000000,0x280008010080),
(0,0x80108010000),
(0x82044080,0x280000000000),
(0x8600800000000,0x8440000000000000),
(0,0x80000010022),
(0x20e0000,0x100010000),
(0x4108000000080000,0x84010000),
(0x80000000040,0xa00000000002),
(0x41080a0000088800,0x10004010000),
(0x80000000040,0x220000000002),
(0x4108900000080000,0xc010080),
(0x80000000840,0x400400000000),
(0x2480ac0000,0),
(0x6008280000004840,0x60400000004),
(0x80000000040,0x22000000002),
(0x8000082000000000,0x100050000000000),
(0x2000202102064000,0x500000000010000),
(0x80000,0x10022),
(0x400000000000000,0x10022),
(0,0x200000010022),
(0x8280900000040,0x700040000080002),
(0x20000000000,0x10022),
(0x2060000000000000,0x100000100010022)]
private def ws3 : List Nat := [
0x1c408806f1791c702a0b82dd1ec0b41eb1931ea04713787700008502f06807b0860758721c317917b23505002006f1c91c70b787600023b34334700e28503323c31e0862742b206807b2552f934632e03103600534423d00128b34827a24b08534987325a1e80230210d931506305987402a2dd1ec2a01eb15a1ea06f13787500000523d1c31790500881ba1620bb0b70b015811811409a87400008506807b0860750708721c317905002334a25b1c90270b717b1c706f87300002502a329872,
0x26800e28525b2ae21f0de21e21d87d00023c23b31e08607b2550683443432f92b200103603134632e34700e28527403387500802f0d787727a05e04704887a87b02502a80187c00000506807b0861758780630750e125902087b00023f0a90aa11a08c0af15187a00019319b0b580100000523d23c1c31750631c202002332f06d2521c71890b704c1c987800023b00e2850333430312f90080d723c31e08627402f07b25500506834423d2b200128b23a08587625925a0201e80210c30d9063,
0x250630580ef0488030132250e22270232281c22ec07506d12d80400025925b07506d18280300023b87f00728503334303103623c31e08627401101007b25500506834423d2f92b200128323326908008500806332e0e705a1c318287a02607408880233a0b424009c11d1510b088000023c23b31e08607b25529d28a0683443432f92b229928c00187c2a22de2fa32033f1ee2d687d00880228327a00e03c28533c25b22e22129b0d70da04504c2791af07f87f0000680860800852dd802000,
0x80432e88727a05e26b87a0252d580688a0470480ef88b00014a14c0b009411e88a0000b508c11d80600014b19908e8050002b206808607b32e03303103600523d23c28b8848850258728022d525a1ec1c81e80231eb1ea8860881c433a0638870001c23310630ef1c404706f13788600008506808607b32e1c317b23508887317925a02388500008506808607b32e88387201325988400017b08817902325a33007088300003303103606807b0862b20800692b527a12b05004c22306f26b279,
0x728503334303103627401101000534423d2f900128b87625925a0201e80218021ec0b40bc2a01eb1ea88f15a08806f1c218813706305904719c14f2400af11a8900000b30a72aa11f0a588f00017b17908888e00003303103606807b0862b223c0800692b527a12b05022306f2790630588070258030202251c222707522833a15b15a23f09c08e14f8080001c317306d02013125907580700088023b87f00728503334303103623c31e08627401101007b25500529d06834423d2f92b2001,
0x33f33c1d31d41ee22e1d51d632922112f1d729b0502231b522622722815b27f87a0b289214c89500087f23b23c31e08600727401101028507b25500529d06834434323d2f92b200103603103388088b00880832e89027a05e87a89302102525a89107589400080689288a04714f0af0b311a89300024009c11d1510b089200006808623c07b25532e05e87a28500523d1750630581c28780200230480ec04c1c92a00bb28011509508f12014f08c8910002b231e06808623c23b07b25532e008,
0x34323d31e2f92b228c23c28623b08607b06825528a29d00589505c0350542de2fa32033f1ee8960071d228533c1d31d405f0753271d51d61b08031d725212c2871da1d92e627f1650b189700028c2b231e0683438950352de1ee23c23b08607b25529d28a33f2fa2a205405c00534423d2f92990012d68021af0690f80f50f700e07521f07f28521e05f30221d1c280334502e12c1c404589600023c23b31e08607b25529d28a0683443432f92b228c28687f0071d22740100118942a22de,
0xe31e03627808500527c05005e27b23505a0800332842c334423d2f92b223c00128b1c532e02f89902a17b89a17907425a1e802189c23f0a91a689d0002c389b15906e1371c71ea1eb1ec15d0b009411e89c0002a00bb0b715d1530b00b211e89b0000200231c92a00bb0b715d2801530b289a00023c34389731e03503627808500527c05e1c523b33931800e05027b2350802840312c33442f92b289825925a0200212dd0b40bc2a014e1120a689900008032e32907087202132c2e6159898,
0x2dd0ad02a15c1790798a40000b40bc0ba14e1120a68a300023c1c502f00523d3330701830638a002a1790200238a10b40ba1928a200015e15d2800ad09433b1908a100000523d89f0210252e617902019219a2ed8a00002dd0b40bc0ba14e2811600b189f00034323b89733903531800e31e03627808500527c05005e27b23505a0800332840312c33442f92b289d06b1c61860b40b52ef02015d0730d925a0f606302101e33b19627e2650b80b709c11d1560ae89e00034323b897339035318,
0x2350802840312c334423d2f92b233307018389f0630210252e617902019a2ed14e80932c1602b70b18a700016115e0a680900034389731e03503627808500527c05e23b27b05a0800332840312c33393442f92b200131800e89e8a406b1c60b40b52ef15d07307931d25a0250230d90f906308433b1c427e26502f23f09c11e1970ae0931588a500089e34323b89733903531800e31e03627808500527c05005e27b23505a0800332840312c334423d2f92b223c1c58a225a0230218a315e15d,
0x8ad0b40b515d33b27e28123f8ae0001b62f527e1640940ac0b21538ad00023b27b00527c05a27828423c0013330730702ef2ee13c13e14e05380a8ab1678aa0a60b10212808ac0000bc0a815d8ab0001672810b18aa00026926a02f80a0008a500734389731e03503627808500527c05005e23b27b05a0800330312c33393442f92b223c1c50100e78a725a0230212dd0b40bc0ba14e0a60a511f8a800089723b34303627b31e03527808500527c05a0333398a523c05e1c50100e7011007050,
0x3430350362780802b22c303108500527c05e0508a806b8ac25a00f28b1e823b27b23505a0333393440010230218ae8b00b40b52ef15d0792598b28b30b70a115311e0b28b40008b11590848b30000a80b82a98b200010815a01e08d1962650938b10001b68af0b70a20a01188b00002c314e1b38ab07914d13c0531ea1c41eb0841ec15f28115d0ac8af0002f98a500731e8973430350362780802b22c303108500527c05e0508a806b8ac25a02102300f23b27b05a03323d0011c20631c4084,
0x2de2fa32027c1ee05a05e0500440e70e400e03825a33307089f06b8ac8bb00023b89733934434323d31e2f92b223c00123a2c303603503127b2842780800858b58b613d13227c04c06b00324d24c2af0c306305800e02e0200230c425a3330708b902502a8b78ba00027c23b3392f92b21ce0be8b81601bc33609b8b900014d15014f0a28b80002dd1cb0bc8b700005e05024d8b600031e89734303503627808523b27b03333923c00527c05a05e8a58b40e726a0108b50008a52f900731e897,
0x8ba23b8973393442f92b228b8c01e80231e98c20b40b51428c30001b58c123f0bc0a80b811414416d0af8c20002811660b111f0af0a51448c100034304f05d8ba23b8973392f92b28bd1cb8bf0b40b52ed1ca1470538c00008bd1cb1c61668be0100e50532f33351970ba0b31408bf0002e618b1410530b31408be00023f0bc0b81138bd0008ba23b8973392f92b228c2de2fa3201ee2e625a2120710732112ef32829614b8bc0000058ba23b89733934434331e2f92b228c27b278067080085,
0x8bb04f8c78c606b0871b88c83341b52800b28c90002b20670742fa1272ee32804a14b8c800029d28a00700e2830dd0671e033f1e31e48c700031e06b0873438bb04f05d8ba23b89733934423d2f92b200128b28505a2350448bc06728312f8c425a1e80230211e98c51c68c200f0842790610ea1c233a0100792401cc8c60000b40b51428c500031e3438bb04f8bc06728306b8ba23b8973392f92b228c0718c30211ee8bd1ef1451b40b58c400007307131e3438bb04f8bc06728306b08705d,
0x8c61c323b89727206b05d33934423d2f92b223c00128b23a8cb25a12d1e832004a1e906718231628312f0790230c317402f02a8cc08427904333a23f24009c80611d1680b08cd0008c232808c08e11a8cc00031e8ba3438bb04f8c78c606b08705d28d2b228b0710738ca1e83201e906733414314431b0ad0a91f41ab1f38cb00007300531e0878ba3438bb04f8c78c61c323b89733928d2f92b28c90b40b52ef2ed2801a90671f302a1f43351471bd0940610b11488ca00007307131e8ba343,
0x2162dd21921b21a8d40003438bb04f29d28a8ba31e2b228c2868ce1d30381d28d200e2830672de1af1ee2d61e033f1e31e48d30002868ba8ce1d31d234303831e06b0878bb04f05d00523b89733934423d2f92b223c00123a28527203d03a80a8c58d08d12350c31c331b0200252d68d20002b228c8cf1ee0211ef1ca8bd13f0ba8d100007108425a2793200678d00001a12f323f10c8cf00031e0873438bb04f05d0058ba23c8c78c61c38cd02502626a8ce00000531e0878ba3438bb04f8c7,
0x3442f92b200128628505f3168d88d91d330203d1d20bc1841a10848da00028d2b21b88d70a90ad0b007111e11d12d0941f30461141f42e58d900028d2b20b48c51431f40a91f38068d80001b80a90b016628109c0941148d70000058ba89734323d31e2b223c00128623b8bb05d04f8d40800690772b528327a1d303800e0871d228527203d03a2798c508408180b0251a31792d30200ba1c98d600025b0f902080b0003438bb05d8ba34431e2b228c23c2988d327a0670852de2fa3201251ee,
0x8ba23b89733934431e2f92b228c23c00108727c1c305d04f8dd0251ee0261ef2de2442f706726f8df0070298dc13f0bb0ba1171431440b08e000000523d23c28505f1821742ce02e0202e880c3212300792598df00013f33723f80c0003438970058d605c31e08727c04f05d1c306b0548ba23b3393442f92b20018da00700e0298db8dc1a10710841a018424006111d3160b00af1688dd0000bc2d91438dc0002b20b48d81448db0003438970058d605c31e08727c04f05d06b0548ba23b339,
0x27f1430b28ea0000bb0a008f1178e900023b89727223c8e027402f8d628505f34305405c00528a8ba34428d31e2f92b20012868db80e07c0858e41e11e08102d68e61d20641d51d31d48e80002b231b80f1f41f38100000bc0ba16511c0a60b21488e600014314480d80f00005f05405c3161230648e31c61b30100ba80d1438e400005f05c30203d0ba17514002a0a780d1488e300027c1c304f02a31680d1b11431480641680a709c0af11a80e0000a90ad0b011d80d0003438d605405c005,
0x7c0858ec1c606406933f1af2d68f00008ed00e0078e03438d605405c00529d8ba89734428d31e2f92b223c00123b1c527d8db81005f0bc0ba2d622422331613f0468ee07c0858e426f02f8ef0001c380e02a02f80d2d52b48ee0008e03438d605405c00529d28a8ba23b89733934431e2b223c28e28527405f8e805d03c27c07c0858ec8ea0640691f733f1af1f62d61f58ed00028d2b20b40b58c51431f41f381111d1170918ec0000ae2ac81100028a2b21c61b60108e91b31651e11e08e6,
0x28427c13005f07c06d2528f40b40b58c51431f48111f31170940902f72641e108e1e012027f02f00e2df8f50002b228c1ee1ef1f02de1301f11f214623c1c61b68b80072e20a21e12741e00273378f400000528d23d2b200123b1c527d02702605f1c32d71752ce07c03d8f20b40b58c51431441f40b008e1f31208f30003392b21c60070102720208120ba0a61658f20001431440ad0b011709409027f8120008e03438d605405c00529d28a8ba23b89733934431e2b28ed0078ef05d03c27c,
0xb00a90ad13f1450901f41171f38fe00031e8ba23c3438f58130878978f905481706b81534428d2f90018100bc8fb00700e2ab1a10a60841122700308fd00006708012481700023b3392b228628505f8161d303d03a1d21a10710841a013b2e50468fb0000548152b28d913231604f81600081308706b81581424d8f900005d03c13281500004f04c27813d08081400005c8b68130008ba23b89733934434328d31e2f92b228c23c28a0058d605c0548e08f01ee1ef2de0640678f305d03c27b,
0x1c680d01090400023c81323b3392b228c28e23a81424d24c05d03c81505828427c0641f70032de1f60c31ee1f50200dc90300023c3438f58138ba23b89733934428d31e2b228c08706b8158f90549009010b40b58c58db1431443021f41ee08c0a91321f31ef04f11713f09090200023b23c3438978f581331e08706b8159008f98ba33934428c8fd8ff1ee1ef90100027b0cc04f90000005481528d2b205f2ce8fe30203d03a0bc09e0a714513f1490bf04f27c8ff0008152b21b813204f316,
0x5c08681803633923c81305028b1e90381e82b58c728525a05a2350712518bd0531cb90800025027b05a81800031e2f92b223c00123b23d3433448978ba8f581390225507707c90305413d05d04f1c527d05f1833160799050b40b58db08c08e16c02709c11a9060002b28ba34323c8f581331e23b90225507c07789700123d34490305413d04f05d27d05f3161c512406481733928d2f928c28623a8ff0461ef1ee8108ee0bc0030c30ca2520439041d31d21a106e1c402f0302729050001b8,
0x81803690c0b490d1e90389081e82b58c71ee25a2852de07305a06727690e0002b214408b14205a28500e2830670801af90d00023b90605c31e08681803623c81305005e2f92b228c00190b1ee2de06728325800e02107328525a90a2b503890c00023b90605c31e08681803623c81328a05005e2f92b200190890a28500700e2830670801af0ba2d61ae1e01e41e390b00006b08705a25106103d3162b59090ba14e1b30a61b70792762a406790a0000871421af0990ad06716a276073909000,
0x2af24b0c200e0482740d701091600028b08608706b8f981400491091428500e8c728303881791500008608706b91081581481991281725807391303d03a25191400012f12d07904a32291300008608706b9108158148f91e90381e82b58c725a0710732580670742a332225105991200025013203a81900003603113291000090631e2f923c00123b05c05e05081300490e27d27a05a06708025125006103d0361838c732007425a90f00023c81305005e05c90631e2f92b228c00128b23b086,
0x2c323a03305991704881c27491c81e0c802f0110d791e2480e00de01308505825b2d60da25927904c07507f1ca1c202391f00023c23b31e07b2552f92b281a06932e2dd0b40bc11119109c91e00001002a0db81e0000270260c82fc01091c00000c00d23381d00000e31f81c0000062ca81b00013312d07581a00023c23b31e07b2550049062f92b200123a1c527a24b18308008500307508832e1c333802602a0c880d02f01116231591700025023c23b23a33927b28427803300d08527c003,
0x92508528327a00e00c04827481e0c802f01187d92600006812707508833c12900700900e2eb92500092023b00123c2f931e90690f91581f08581792203892400027827a05d81f00023b33992000123c2f931e90690f9152b228c23a8142b592105d24d1c527a8c70672721b12de3201b200d1ee25a80d21281e21129692200025028427827c05900d0670031273200c233325a10602992100023b91f28500700900e31892000081d23c23b0012f931e90690f91503603191607b255004250325,
0x92a04f31609909c1451660460842f892b00028413d27c00d0770030f50c201e92a00090631e92703590f05408781725807306b8152f923c00113213312d04f07904612e08425400492800700e0f526f27002002f17492900023b33923c23a27225900d0200c317400302f1c30c802a92800090f90631e2f923c00123b91592092628527d00e05d03c28327b08581707b04c2558c792700092023b00123c2f931e90690f9152b229928c23a92407b0682a22552de32025028a29d1ee03a05933f,
0x11908a93200023b23a1c523002f0c801002a0e102801d25993100092b92705f05403590f90631e2f92b223c00123b23a81725882100d92f03c30203d03a1c50bc02f0c81c402a1c30ed00304625230f2ce14506e18309e0ab07926393000023b81782123c82092d05d1c592f00027226f00e82100023b33923a00d02f0c881e01002a1c31870030640692a792d00013d13206982000023b33992705f05403590f90631e2f92b228623a08706b8178152580739291d330203a1d20b40bc31d1a0,
0xc824800321d01134593700006808607b25529d28a33f18312507506933c0f500793600006808607b25529d28a33f2a612706907533c0f500793500092705f05403590f90631e2f92b223c00123b23a92b93007c08525525882100400d93303c30203d1c51830b40ba02f0c81c402a0810ed1250460642ce1650a693400000d23b25500400123a93193200700e27102f0c802a0280e193300000d2b200123b23a27402f0c881e01002a2960480e121101d25921221306422d1c60f80b4023142,
0x690f893b00023b28500e00705403500123a08608706b27b8178150fa04f25890000d07300431d0290c802f02e17404934125e07793a00092705403531e2f923c23b05f93408607b25500493693803c93793900031e23b23c2f990f92703505405f93493508506808607b25529d28a33f28c2b22de1ee00700e2d60f81af06993800023b23c2f931e92703505405f93408607b25500493690f93508506829d28a33f28c2b22de1ee3202a290629900123a27493225b0ee06d21f02c02a25221e,
0x8613382425807307912f25903f0200e894300006708007432025a82400006305925182300023b08633900105a04481825106103d93f00700e0d894000023b08633923a27200d0e31700e829601d21182228325802307325925a07793f00006708031432025a8220002b228b1e90531e88bd14514609809f33793d00023b33923a03381c27200d16e0e300303481827c93c00090631e2f92b228c23c23b90f92703505493928500700e93a27d05d27b07b0682552de28a29d1ee33f2d61af080,
0x23a94a08528327827a82100e00c06227417202f94b00023b00123c2f931e90694693b94794833982523a94900700e2832eb0d808092103f24c8c794a00023b33923c23a27227400d02f0c817202a0451c316e00394900033982582305a04481825106227a06712882400700e0d894800023b93c0852832782c003494700000190682582393b31e2f923c23b08608706b33993c94081913394500700e1872832eb26902907430712d94600008633927294394500003d03a25182500000d06b087,
0x28c2b20682de1ee23c23b07b25529d28a33f82582329923a33c27494c25b07533205a07021f81e92528321e06d00c21d2520c800301102f32b34580d3152fb14995000023c23b94631e94b07b25500406800190682582393b2f92b223a32503381c0c927400394c05a91704894d81e08528300c1710e391c0c802e0230110db01325907532b82619819108c94f0000992d18260001c318202c0750e325901394d00025125006227a1832fe07517117025901d94c00094693b31e23c00123b,
0x90631e2f92b228c23c00123b95128500700900e2833240670800853252de3201ee95408607b27d25532e28a29d33f2d615d0a90ad8279560622d425103b95700000e2830072b225026803b04800d0db80202995600005b05714582700023b28500700900e32432528308508023a27b95200d95325180a03b0d803f24c8c79540000610430620e90e802f0280c895300024810b02995200093b90631e2f923c00123b82382594694b07b06825500494f32095000700900e2830d8085044925951,
0x5f06003731e2f928c23c95a00700e95c95d82127100d02f0c81720282d295e00000e0072b20670808172de3200521ee9520df00d0300280c895d00000e00705f06003706b13213318702924324824929400300d0300e82d203f20b18420d08495b25807307912d12e04695c00006707420e0f395b00023b33923a00190693b82995705f06003731e2f927294982800d06b25813213307307912d25904604b0209280e800404303f17c12e08495a00003d03a0d082900006782412782800093b,
0x6005f82995f08607b0682552de32028a29d1ee33f82a08596200700e2d60f80691af0520df03002824996300028c2b20682de1ee07b08623c23b23a33c27407522e22129b81e82b24832b00c80d82614c19808c96200000d02f0c882b00008607b25528a06829d33f12707508833c1291050070092d203082a00023a00190693b82995705f06003731e2f923c23b33995e07c08508725525882100400d93317193102002e0c81722b302804504816e93d95f00023b33923a00190693b829957,
0x31e2b228c23c00123a05696808607b06827d2552de05b28a29d1ee0d033f03e0620dc0de04000d0e30e60490280f09690009570562f923b96328500700932693b90631e23c00123a96708596596800023b27b28500e00700123a25882100d96627127d02f06217296700023b28500123a06b07331d02924917003005b04e0cc00434017107734196600000e2b228c0670802de3201ee95200d9640f00300280c896500008006705534132796400095793b90631e2f92b228c23c00123b23a037,
0xf806920a1af2090520552080df03002824997000006808608008581796415d15e0521270a90b00751571062db02996f00023b96328500e93b31e23c00123a27b96d0850872df82127d02f00d06217296e00096323b27b9692f995728500700932600e93b90631e23c00123a96a25882100d96c27d27106202f17296d00023b28500123a06b07331d02924917003082c1710e800403f0cc03b04b12d96c00004934105107725e82c00081796505296a0002f995723b96328500700932693b906,
0x2932072861d12022cb20420582e29c22197506005f0d60df01601397307b22e2599760002882952932072861d12022cb20420582e29c2219718230d60df01601397307b22e2599750000d720682e0002861d129320729528823b23a27202002e0da22229d2450c402b81e0c897300022922a29a29f22022b23182d00029520228805a0440d50d72011d829228724a97100028c23c00129323b2b22f931e90693b95796328500700900e32696996e08607b0682552de32028a29d1ee33f2d696f,
0x1e71ed1fe21c1ff82d97b8302c68312770508130dc28a1df8320000609718310002882952932072861d12022cb20420582e23b23a01601326e0da02c2220c429d8300002882952932072861d12022cb20420582e23b9762850160172c69780df97905c97a27b0de07b0680120f220097b0002952882022cb2861d129320720420582e23b2850162c601723a0610510d00eb05b1df0cc28a97a00082f25081805b08627d97900002d02824997800029528806105124c0eb28a1df82f000288295,
0x2b20012c303298208607b27425501101002600598506326998302198600023d98405e0570cf98500008623e23d2dc27a98400023e08607b25500504405a23d2690f11c405e05023508827a2b508532e25a88e07089a32d0970a90aa11b98300000723b83223a0060c604405a23e23d00133925783508007025a0210220e726901006326a05e0570cf9820002832782c003483500008007f27983400007007127a83300000129e28b29328623b23a23c28c2912999702882022952072292cb1d1,
0x21182227804b83325a25907798e00023b83223a27200d0c698a2570018348d025a27407002781f17298d00030583502108007025a83600023e2b283200128623b23a0060071d20c69861d398a98908607b0682742552fa01102600598398506398b00032002106728398a00023b8322573392861d29861d300704405a23e23d23a9870639880cf05e0508332b525a9890000570530e40e501098800023b83225700700600123a8348d025a27407001181f17298700000723b83223a0060c623e,
0x4899400005a04498f06899200900e81c0e72fa99300023e23b98f08607b25500583200123a27483702602798506326900c17205e0509912b699200000123d23e23b98f08607b25500527483283702602723a98506326900c17205e27a08588e0501c408806f0d302106898b04405a2b203298334601d1c90bb0ba0b71aa2801530b299100023b23a2470c600d83700098b04405a23e23b33998e00e81c2830e70672fa98f00023b83225733923a27200d0c683698a98d03d0632d20d7020296,
0x2a80fc99900099323e23d83200123b23a83799708607b2742550260270051c317508503d04506328327a17302106205826b0cf00802025907517e06d0d312c1c70690b71891c904c99800083283799323e00123b33925727200d99598d98a06399628327802506227a83308708425a1c307700525499700008582899600023b83225723d00123a03203383583608008507025a0210222690639940cf0e305303482099500083508025a02108523e81403691027c06b00527424d0100260e718a,
0x83808008507082027c81925a21606b02102221824921a01021b27415d15e0c099f00023b27200d83225733983700199a82582323a05a04481825124a06283898a8390d70d80d929602502e02021182299d06907707f18525406d00217b99e00025a07121221313806422d06d1c633699d0002519880cd0502b525a07125d82b0108390000360340e38380002b283223b23d23e99399800700900e81c2832eb0670800851292fa3201b12e02d999925708607b08806f2552630d32e699a000070,
0x9e1619aa00000125123a8320cd05325006224a00494c83c15b0ba0b71529a90002420b619183c00023b23a0061700102741cf25c24201d1c818f0759a700083283700199a82582329823b23a33925727299e99f98a9962832780259a302782b81e83a29604b0e12110209a59a60009a40692b518703f06d1859a500025a99d21203f06418618707c9a40009a10450620ea02083b07725925c0719a300025a25d07183b0008348d025d9a100082b01083a00027200d3398252b22c3033835836,
0x2420b610e10c10d09084200000683e84100007b08623b27425c83f25d02102201c28324908501e18e07508810884000006807b0862b20800692b512b06f25428a1e01e21e51e615b2ec2420b606d16313307583f0000270100c883e0009a606807b08600199a82582305a0442512500629ac1281230750888241fd2592541fc2909ad00025000125106206807b0862b283223b23a0360340cd0539a79a926d25525383c15b83d1bb9aa0b409e01c1959ac00008007f25483d00025a1ca075,
0x6b07113225a12d04b07783d2590050201c31740269b700083200123b99a8238259b500700900e81c2832eb0d80670800850443201271299990882579b600000199a82582383223b23a8379a608607b0689ad9b398a99628300c0258430278410c80db0e129601d2112592129b500025c25d2152b521429725383d8430009ad9a606807b08683283700199a8258232b223b23a0339ac8400268412fc0e10340480e000802030525926d02107500418384215b32e1610ba0801be0b109a1199b3,
0x84423e0600379968372b20019b72740260270db9b904606907783d8f31c60488c59bd00023b27283225733923e23d9b606005f0379968370012861d21d39ba32002102206427008406e2740260101019bb25500517317502004525912c0729bc00007c0791339bb0009b60372861d21d323b27200d83225733923a05f23d84423e0609968370019b72740260270100ec0469b906907783d07f8f31c40480450e49ba00023e18c07c06d2551890050451759b90000540520cf84400023e23d087,
0x48449c225c0201710c300217302510306d8151840e50459c300083b07f07783d06908707182012d25904b0200e50c30450021849c20008328379b603705f06023b23a23d23e8449c008606833c27432022e0262210ec29b9c10009b606005f03799683283700123b3392579bc9bf3200210220642700f406e9c000023b83225733923a9b605f23d84423e8370600019bd03d9be2740260279b91c407f9bf00008707108418425a00507783d9be0009bc23b27200d83225733923a9b605f23d,
0x5f0379968372b200123a9c603d03a82903c3020389c79c88460460ec02502610910383b02001e06e06d83d2ad1840029ca00024e2ce04f09e0a714084600007707c25d18c0269c800008707108418425a1c407783d02e0040020c39c700023b27200d9c19b606005f0379962588322573398372b200123a9c302684182b0e10db01d2960462118459c525926d2120040648440cf1c61869330b60b404f14424e0489c600007c0799bb1270649c500007131d84500005f06083b06907783d07f,
0x10d10f0979d300007707c1ca1240b40641c69d200008706b07108413212d8170fa27004b02e02f1749d10009b603705f06000123a9969c19cb08607b0689cf82903c0381251280810752542598489d000032083283700123b23a8479cd25d84825383d9cf00028a29d33f8480000260278410e101d2490c800c9cd00025c2590268412120db2112968470009c19b606005f03799683283700123b23a3392579ca32002102206427008406e1030f48419cb00023b27200d8322573399c19b6060,
0x2430302d21841290020672542589c59db00023b8322579d000e0090079b603705f0602b200129323a23d23e8449d820803d03a2098c59d98492a820a0f30f40709da00008706b0710848171a21a013b09a0960461469d900023a8329b605f23d84423e23b2579d000e0090070370600019d18493209d59d72712df8179d80000260272da9b99d70000640670fa0f427102f06e27084900023e9d29d40640671c60fa8ec00d9d500023b2552b28489d30800690f89d400023b2551ca32e2a00b4,
0x379e006832007b0869d000e00900705f06083200123b23a23d23e84482a9d40852df0260279d70ec2700460881269e10009d000e0090079b603705f0602b283200123b23a2579da84a2d29de03a82903c3020380b48463039d90469df0290ec0ed3200220640672ab0a60a31129e00002492481c002f0721c51cf1c82429df00000900784a2d200e9db0e102924924824302f00d0c502284b06e06d2a81840670022582549c59de0001030ff08084b00097803084a00008706b084187029249,
0x9e80009e500723e28b2832eb07e0820702690309e608406e2c10fd2c20fc1e83201e92c931330804b0291373099e700018118400524c04c04f13d9e600000732681c9e500000723e23d05a0440600e72832eb81c02802907e0820702691061e80221e90c700d28427300581324c18105108406e16f1370579e400083200123a9b606005f0379d000e9e00860683209e184c03a8292a203c03824e1280469df0ec0299e300084a00e0090070e10d902924824382b29484b20b20e20d84c0009b6,
0x23e23d23b23a0fc0ff0fe23002c05d1c19ef00023a83223d05f84423b2560010710840839ea13a13d04604b0cf04f9eb2ce3169ed03002216f9ee00023d17801b24510500518207932113f0970aa1a79ed0000300220df84d00023a83223d05f84413d13a0460cf04f1ca18c9e902903d31709e0a71409eb00008308423d07e2da0302d21c21840780052549ea00023a83223d05f84413a13d1ca18c0460b40293170cf1c609e0a70a604f06a14011010a2d20209e90001241271292e82d2030,
0x23e2b22b833900728b9e49e59e79ee84e23d05f8441ca0b49f308230b06d26f0fc18926c00d02f0459f40ed17529621121221322d23210e0b99f500023e23d23b23a0290260fe0c707a0202a01a810f0a39f400023a83223d05f84423e23b2560019f113d18c03d03a0290e418b9ef03f06e1c418118403003c0051c217d0799f300007e2da26f27102f84e00023a83223d05f84423b25600113d1ca18c0b40299ef06e9f00302d20d919503f09e0a71409f10001781c402c0450620e59f0000,
0x9fc19130a30c0b711010f0969fd00023e2b223b2960462111932132d922d14310d2a09fc0009e32b823b3399e59f532000131123a83225623e2b200728b9e49e79ee84e23d05f84413d9fa0300220c716f00d04631a13a9fb00005f9e50073112b29f91c31ce84f0bf03d03a1421470ed0a40461459fa00023e23a9f706e1c417806202c1c59f90001c30e100501c24584f00023e23d31123b23a0299f607031a10100d2301c105d9f700013a0fd04b02c1c59f60000019e331123a83223b256,
0x7d00518285000023b23a26e2832f12680820702fe02c027108269312084062183a0000023e23d23a83223b9e32563112b200128b2b83390079e49e59e705f8449ee84e9f59fb08230b06d26f00d02f2c11c19fd9fe03d03a30203c0ed23004613c2ce04f09e0a71409ff0009fd23a83223b25606d32023d84400723e2b20db0e129602801c21110021307a23022d04830e8c52a010d9fe00023a1c183223b25606d31108226c23e30b32023d8440072b20290261000c707a23001c2558ec03c,
0x181845065038136a070009ff23e23d23a83223b9e325631100126e83700da0006005f844a0427402c0272daa050822700881801c218330005da060001c318c00501b245a050000019e331123a83223b25623d23e9ff83726e00da0005f060071084083a0325aa022da015a0400001b02285010802ca0300023a83223b9e325608308407100131123d23e9ff83726e00da0005f8440370602b225a2da02785001f0ec0ee29b04604b2210cf2ce1740e52cf04f01d0452ffa0200023e23d2590c4,
0xfd13a01b046a0d00524525503007d1c2a0e000182a09088a0d0000099e500723d2832eb07e082070269a0803006e0880fc0fd3063202c9a0c0000099e500723d05a0440600e72832eb2fd0280292fa07e0820703061060650881e82c21811e905d137a0b0000099e500723d071084083a07a0805f8449ea9e813a0650460fc0fd01ba0900524503002216fa0a00018218407d03d10584da090002eb1291811840650052c224c04fa080000840099e500705a0440600e70d82832eb0292fa07e,
0x9ffa060070099e5a0aa0ba0c05f844a0f30b06da12a102da0300270c716f02c0460eca1300023a83223b9e32560013119ffa060070099e5a0a28ba0ba0c23d05f844a0f06d23e30b0823200662c10fd02c01ba110301c22d707d005255a1200023e23d27024508800518318026b05da1100000900723e23d3112b223a1ca0fc07522e0661c21831802212fa1b003003c29b0a60a730a121a1000005f23e23da0e07e07f2da2719e80300270662d216f13b046a0f00005f23e23d1240650660fc,
0xa1326e2b8837006a1485185203705f00d24828b293a1908206d1030f426c02c02785425a2cc1e801b1e924500217526b04504b137a1b00022e06622120a29b20981e20885400085325a01b32025906507da18022245a190000040d2182002a1800007506612785300000600d28382526807e07025a01b0222592d406c0142cd85200005a0440602512502838232eb0620820702fe01401513910806f8510000710840d484506a01401f0f30f506ca1400023a83223b9e325631100128b23d23e,
0x82b06a0f30839e584a2b2815a2005f0540460ea9e82ce20b20d20f21031009830ca210008192eb04f18424c002a2000005a060267855000a1323a83223b9e325631100128b26e2b883700d006a1485185205f037a1c01401520c2daa1906da1d25a1e801b1e925924507a0d129400220b17526b137062a1e00003722e06622132029b3010ec054a1d0000019e331123a83223b256a1326e2b8837006a14851852037a1b07e07f2da02710306506c254109848a1c0000019e331123a83223b256,
0x2540781c23031cd2411433100b9a2800018d13d05da2700007031a2b007202f18e3032710291430c50c00b9022116a2600000700984a85685728382382525126907e0820700e102924824300d82b2c11c10c506e02213b18404800218d24c04c85800005a060251857000a1e007009001a1384a8569e523a83223b9e3256311071084a210d484506a0290f38552a8065a230000632d285600023a83223b9e3256071a130010840d4311a1e0078450298552f824924800d0c50221c1009243294,
0x84a8568579e52b2a2b85902930418ea2904618a070072258a2d00024882b2c110307085900023a0018329e331123b256a13a1ea2385800700984a8568579e52b206e2a8181a2a00d24831a02913ba29046a2b00023a0018329e331123b256a13a1ea2385800700984a85606e1810548571841c40d49e52a805f2b2a2613b046a290290c5a28022a2a00005f0e12e703c302846a2900023a0018329e331123b256a13a1ea2385800700984a85618105485718405f9e52b224824382b002a2707e,
0x123b23a83727201827408608907625626e2f130b00606005f03784413a2f813b07e2da03d0450150220e50d90620580193003172f610101f06506c2e027fa310002b283200123b23a9e3311256a13a1e00700984a9e5856a2385785805fa2e85a8590290e1304a29302038046a1d0b43030ec0ed1c82c108807d0222c72b92baa300002a806585a000001a13a1e84a00923a83223b9e3256311a2d08206d26f25800d2c1102072a2e00023a0018329e331123b256a13a1ea2385805f007009,
0x29800b00a28923613a2162b21db3202fa2192be21a1dd21b2e3a3600000900723e00b00a28923605a04406085b0e72eb2bf31a01a2e918113506ea35000a3100900723e23da3000b00a2892362b283223b23a2562572bf08607b2f425585ba3305f0378441db1af8481dc2be0b42a01dd2a11102b40b2a34000a3000aa3123a83223b2562bf85b25707b00900700b2b228381c2eb0853202fa1b11292d908832da3300000905a0440600e781c2fa85b00023e23da3000b00a2892362b2832,
0x1a10107a2550050182f02b207f0881c218303003c05d17502c8ec1948e9a3d2bd09c1482642dba3e0002b42a12dba3d00013a07f2da13b0302d2a3c0002c42832eb26908213b85a0300840882c517724c2d0a3b00000b00a28923685c1db28f1f82bc00900722f07e08213a21621710ba3905f844a3a0002eb26913b03008406e0ff01802c0c7a3900000b00a28923628f85c1f81db00900723e2b22bf3202fa1dc2be1f91dd1de1fa22c1d01fb0c12822e12e02f484e087a3800003781c85c,
0x3050e8006a4300005a0440608572500e906285d00023ba3000b27200aa4024801a01983200123a2562bf08607b23825300484803723328382317108001b25da41000a3000b00a28923628f83200129823b23a23d23ea31007009a34a3585c1db1f8a382bca3aa3b05f844a3c08208306d30b01a01810107a255005a3f0302da270134a3e045a400002d70c702ca3f00023e23ba34001a3000a00b289236a3100700923aa3585c1db28f1f82bc23da38298832a3aa3b05f844a3c08308206d30b,
0xa4024801a2e48232330330322c32da01423b2720192892362b223a24a23705313406f06c17b002245a4808626e17f00601b06a1ca1c60b4a4900023a25d1cf01b0b62420c01711b914a1620bd09519d26209da48000a4123ba3000b27200aa4024801a01928923628f00129823a85da440371db1f82bca4526e00685685a85e10410308808213ba4700008908313b85e0002bf08607b32025c25d84883da4500085d28382382507e08207081a13a216a4321725d08608906a0d4a44000033233,
0xd005401a85d85c83223b2562572bf3202a20eea4d000a3000a00ba4024801a0192b283200129823b23a837272a41a470140152daa4aa4526e006a4b06005f0e130403d3021c4303088a4c00000b00a2892361db28f1f82bc24801a2c48252692f204506513412a21621725d08906a0d4a4b000832837a47015014a4123ba3000b27200aa4024801a0190010372c42832692e4082062a4905a2e71ce1c30060c02b11cf086a4a000a300372c4832837a4701500100a269062a4128307008200b,
0x80d0b416416809ca5300023e23d00e00926980a03005d33ea5200023e23b85f28500700900e8602b283200123a25627525706808607b2fa32027d255057058047a500529d40ec0262df271817a5100007b08606823d28326908008503032e1b11290a908806f1591762e6a5000032532632486000000123aa3028928f00a00b236a4024801901aa4c00700985c0298562e785d1db1f82510d02bc05f054a4da3c08208306d10385f000a3000a00ba40248a4c0290190072e700100985625123a,
0xa57a5827705d90027d26a0050841c302602c1070c7030a5900028308207e8600678173209990390430d8a58000a5123b85f28500e28307008223e23d83223aa5527705e81327d26a00508486127302602c1070c7030a5700000d02f10786100085f23b27ba5128500e28307008207e23e00700986083200123a0672fa3201060fc20e20d33da54062a5327d06ba5500023e23d00e009269a5203033e0c72e9026a5400085f23b27b28500e0090072b20610430620e70d80e904e0390263161af,
0x5d04f0cc0051c302602c0c7107030a5f00028500e00900d2c186124426a29431986300028500e28308207e007009860068817a5832099905324fa5d000a59a5123b85f28500e28307008223e83200123a86227d26a086089277861050813005a5b1072ea02ca5c00000500e28307008608986108207e23d0070098600300270c702c10617984532001b07d2c80651c93130bb0ba16f1690410b7266a5b00023b23a05705e0ce862000a5123b85f28500e28307008223e23d00900783223a27b,
0x840830051c318402906186526f07e25f3420460b40ba31713f0a72bd2d916ba6500023e23d00d86110717403086500085f23b27b832a60864a5123e23d28500700900e8602b200123aa6227d84984e05d04b0623200ce9992a805226f2710ec1241af00d9f40b4a6300000e08707108482c84481726f27000d03002f17117405da6200023b23a05c0560ce864000a5123e23b85f28500e83223a283082070a59a5ca5d277a5f08406e27d2c205da6000023b23a27723e23d28500e8632682e9,
0x85fa60864a5123e23b28500700900e8602b229306808607b2fa320255848a6708206d30b0f826c06920a2e60fc2091ae22e20822129b0d70db03f02624f9d4052a6800023b85f28500700900e86023ea6508607b255068848832a6086423d23aa660f5069124341844a6700083285fa6086423e23ba6508607b2550051c328500700900e860068848320a512b20708532710f80550260699d3a6600083285fa60864a5123e23b28500700900e8602b200123a27ba6327705405d04f27d900071,
0x86002901f2460051848668673200650f310106aa6f0000e20e40e504886700004304224f86600023e24407608923d8602b20fd0c706506c0222fa1b12542e68481a50f52d824006a1aca6c00023a00183285f23b285a51a60864a65a68277054a6a07608923e23d00700900e86012425f3410650460fd0fc24f01b05d246174a1803007d105a6b00007608923d00700900e860861a692da0300270c702c18a31304616fa6a00023d12425f3410650460fd0fc02ca0502202416fa69000a65832,
0x29420ba7400023b85f28500700900e8602b283200123a23d23ea51a60864a65a68277054a7208208306d30b27d05d03c24f04732a81e02602c1010fd0c707a0660302553202da8489d3a73000a6085f23b23aa68277054a65832864a5123e28500700900e860a7027d05d24f058047a7106625f13b07fa7200012412907fa71000a6085f23b23aa68277054a65832864a5123e23d28500e009007001076a6aa6b07e2da030a6c00da6f18a31304617424f05da7000007608923e28500700900e,
0x862b608026104e053251a7700023b85f28500e832864283862001a7384a0070098602b229823a25707e082070a7527d2612162179521060fc00d0292ad82b2940e91cf20b24220d31030d210a7600023b85f28500e83286428325707008207e27b862001a7384a0070098602b223a084a742770d405084506a0290f331c24924824300d82b2940c50e902204120b0cb20d00430d17721007931025e24204a19e19f09aa7500000e28300700986006706b3200f60f395202920e82b24320d0e9,
0x283a5807e08207027704f05da7a2612160382172d40d81060fc01f86602906e2ad18424c002a7b00023b85f28500e283082a79a7300900783200123a0840d484502924824382b0e986618424c002a7a000a7323b85f28500700900e860832298862864283a76a7707e070a782612162170fc06c26004e082106267029a7900023b85f28500e832864283007009860a73a76a7707086200123a0860892770d405084506a0290f324882b06506c0e9122866a7800083286486200123b23a256275,
0x222619d203ba8200004f05d26026107786a00023b23a0540520ce86900084a00e00782b02f0292da0fb18e064055124a7f000a7b23b83225785f27ba79a7328500e00900700123a071084083a7d2770d405484502924924824382b00d8680c5867022a7e00023b832257083084071a7b85f27ba79001285a7384a00e00900723a82c06b0f602924924824382b00d0c50228688670e8054a7d00086603f18413b0020460cb86800023b83225785f27ba79001285a7384a00700900e86029823a,
0x62172a8500083285fa7b869a7e23b25727ba79001285a7384a00700900e8602b223aa8327704f05d27d26126007e07f2da07826f02f00d1cf18f1770b62420490612bb1840c01431490bd0951ad15409da8400083285fa7b869a7e23b27ba7928500700900e86023a81726f00d86a0ce0460e303fa8225f25e077a8300023aa7385f23b27ba7e832a7b86986a00128500900e007860a7981726f00d0ce0460e38660d003f25825784a072a7f10306e2701291840642a50fb00202917c0c5077,
0xa8a000a8623b85f28500e283a85a79a7383229823a25627707e070a8826125f05d048250a8900028500e28307007e0070098602160382170d80fc86685aa8800028500e2830070098602b229806807ba5d8170803201b125327521632e0532190a912921a15906f21b0901a4a8700023b85f28500e283a85a79a7300700986083200123a0860890762560d407e08206a0f306585a1248660390d8a8600023b85f28500e00983200123a27b257a7ba7e869a8408206d26f10300d02f2da26105d,
0x5d06624f25f046a8f000a8b83285fa8a869a85a79a7323b28500700900e86000129323a06832086b085a8d06d1030f40690fc85424882ba8e00000123b85f28500700900e860a79a85832a8a86986b08506832007ba8ba7323a2752530468480ec10902924882ba8d00007b0688171240690f40f806f84825486b00083285fa8a869a85a79a7323b28500700900e86000123a0860890762560d484506a0290f324882b06585a320866867a8b000a85a7923b85f28500e832283a86a89085a87,
0x269178a532bfa9500023b85f28500e00900783200129323a860a7384aa79a85a8a869a8ba8e256277a9208206d8591030f426c0298542c1a9307f0d407a25400400217326b04904f25e86c00026134103c0e1a9300085f23b23aa8e277832256a8ba8a869a85a79a7328500700900e860001a8f07ea90a9106585926c0291c318a0020460cb24f04fa9200028500700900e860320a718660e204604924f12704f05d07d123a9100028500700900e860066853320a710498660e2a90000261124,
0x3807d06c0d82d40418660cb26900403017617700201f17986e00023b85f28500900e86c8328642c400732328386286d00123a2bf0862b60802a227d04e2610ce23e251053a9700086c00b23b85f28500e28923600900783229823a22f27b25707e08207025f21686932321795210b23e02910aa95a362bf27705d03827d12d06a86d00023b83225786c22f07e29800b85f28500e28923607025f21600927b00786932321708210b02910a95223e23d00123a86226a27d01802c08406a0c7030,
0x86986e2892362b200125f26132e075058a9b84a24801a02917a1c31ce0c08710000051c318402906f1bf1c70b71592d9097092155a9b00086e86d86c00b23b85f28500e28923628f00900783229823a2c42833231db1f82bc86f25627707e08204f05d25f25e21603806c2170d812d86623427d0ff23e01a24887000023b23a2bf07b0850802a212425e0ce04d05323986f00086d86c00b23b85f28500e28923628f00900783200123a8642c42833231db1f82bca9725627707e08205025f25e,
0x86d07b83223b25300485f28500900732520320420520623a86c00b00e2330ce0862bf870]
private def mask3 : Nat := 0x3fffffcfbf3fb9ecbde9b18ef5fb91f80c8981a76360207a1da0c544ea307d1c98ccc0a8140000008004138cb3af1efd4fbdc200781fd807f053e201c94cb6e0b81e3c1c3c000f076a864a9844400200000002819d801000000000000000008031819d0005007001750031819410008032000000050c9000000031000000050155818d81bd8530000581b580008b0fef18400000000000000000000000000000000000000000000000000000000000002022410100fcb300210a458829a00422808112446f00600006408038500e06180300000000e06000000200000e061800000800000000000000000000000000000000000000000000000000000000000000000000000000005090045d8cff840482285f9bff0250918fdf7eb6ad01c85f1f90000054d5ffb7b0012a4095ffdff018200001500000002d0901400000002d08005000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000040004248602718000000000000000000000000000005ffffdfffff800671effff9d32e5fffdfefdffffebedff7bc76f95ff00000280060400
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
private theorem batch3 : Consequence (([] : List Cl) ++ out0 ++ out1 ++ out2 ++ out3) :=
  extend out3 mask3 555 ws3 batch2 (by decide +kernel)


private def out4 : List Cl := [
(388,0x201000000000),
(0xc010e0000,0x2000000000),
(0x108000000080000,0x30000),
(0x110c010406000000,0),
(0x6000600000000000,68),
(0x4210000002000000,0x14000000),
(0xc00000000010e0000,0x80000000000000000000),
(0x1000100010000000,0x80000000000000000),
(0x8010a0000010a0000,0x200000000000000000),
(0x8600020000088800,0x80000010000),
(0x1c00000,0xa80000000000),
(0x100010420000,0xc80000000000),
(0x2100300341080000,0x220000000000000),
(0x8180000,0x1400000000000000),
(0x4000400100000000,0x444010000000000),
(0x1840100,0x2010),
(0x9004000000040000,0x44020000),
(0x8000900400000000,0x4400000000000000),
(0x14000f00101080000,0x20000002008c000000),
(0x4200000030004000,0x4000a0000000080),
(0x4108020886008000,0x40000000000),
(0x42100000,0x10200000000000000000),
(0x220030024080,0x80000000000),
(0x10000,192),
(0,2),
(0,0x80900000000),
(0x202100000000,0x300000000000000),
(0x8000802100000000,0x102000000000000),
(0x200003000,0x80800000800),
(0x400000108082000,0x1000000000000000000000000000000000000300000000010000),
(0x40014000000000,0x400200400000000),
(0x10c0000,0x80100000000),
(0x40204020000,0),
(0x60200000000,0),
(0x402040200000000,0),
(0x2060004,0),
(0x20202020000,0),
(16,0x12000000000),
(0x20000000000,0x810000000000),
(0x20200000010,0x10000000000),
(0x2120010,0),
(0x20600000004,0),
(0x4420040,0),
(0x520050,0),
(0x10061004,0),
(0x21200000010,0),
(0x5200000050,0),
(0x52000000000050,0),
(0x212000000000010,0),
(0x442000000000040,0),
(0x10421040,0),
(0x3002000000003000,0),
(0x1042000000001040,0),
(0x100210021000,0),
(0x30023000,0)]
private def ws4 : List Nat := [
0x2f00602002a0c62550192442ff83b0008382413a22a000b0093451ff2002012022403783af00d01023a0d33b007b0872d83b33ac3b12a423c2c300127727a07105583938e2550d50e301b02a04a2ff1cb1d42910ba34983a0003b007b0873b13af2413a22a001037800124024324428e26a0190071cb02c0c617502f8390002413a22a00093451ff3b007b0873af2d83b100d0102a423c00b2c33780012402680063b407f0672fc2ea10013618f02f02007007602a17b2bb30d255023304838,
0x3ac3b12a423c2c30012682ab00683d0672fc1001051ce02f0701fa0ab30d1fd1fc1fb27627907605517b83c0232551a202a08f1a583e0003b007b37824126800683b0863a22a000b0093451ff2002012022403af00d01023a0d30872d83b33ac3b12a423c2c300127727a34907605583c38e2550d50e301b02a04a2fe10e0ae24a07019d2d315608f83d00024400728e01917b02f17517802c83c0002413a22a00093451ff3b007b3b13af00d01000b37800124083883a07f0672fc38210518f,
0x2d71bb1e42f529c84300010010c0698420003783a23b33ac3b13b03af00d2412a00102a423c00b0090012d807b8401e23ae1e308627706710010507038c2698410003b007b0873783a23b33ac3b13af00d2412a001000b00900124034523a1ff2000d320120283b08683e06e10e1002881cf01b01906725527a19124324405526a0030af83f02c01c0eb1781d102f04e0e38400000c617502f83f00083b0862413a22a000b0093451ff2002012022403783af00d01023a0d33b007b0872d83b3,
0x3af2a42aa00d23c3b13b33ac84126e2930341e21f92d527707d2f402f84808306e10e01b0192552432440c62992eb03a8490002413a22a000101024037884126e3af00d2a423c3b33ac2930341e22aa1f92d52772f402f07e07d3b13b01453a98458461cb1d48472992440ba2551d601b84800005a05526284700002a25524324428e01902c0c684600000d0102a423c1e22aa1f92d500b0092c384301b02a1cb1d48442710691362ec03a3430f084500024431d24f0620b11cf844000842062,
0x1d92cb04d04e0f10f30120240c484f0002ac2a12412402a62b12b73788492a31fe2ae2032302e31d71ee3732162002172013741de2a284a0df3773a53a784c27a29921821938129d8012cb26e07d1c508b19b21a84e00004d03d04b0cc8010008492a32ae2ac2032a11d71fe2e32002013742412a61ee2b723037884a0df3772a001824084b26e07208408311284c00008706a26f18b07284b0002a32ae1fe2e32002013740170150140c30e42b622a84a0003780012412403a22a000900b010,
0x1036a07808806a2b82a72c32b504704622825b0050048502321f00260222312fd1030c407422902827023418008113910803b0212893301c415114d09f85400024205704005d24108734d84e26b07f37b29484f29e00e01036a07808806a80204704685137925b0842720052950212ed8530000e10ee03680200005d29e00e0100402b824284e24124004704625b0050048502320260222310c402818008113903b03617585100035810408102129539985000007f29e00e01084e2a12411d8,
0x28a00f01c28427206c85913d2dc13c0e403685a00028433604714028604d02c0e734003613e85900000800927380300033384e24124036628b2cd00f36707728425203301c13d27206c85700005d04005724284e24124008706a08834d26b07f07829e37b36a29401000e84f85507227210302101f3992bb37a00585600085324205704005d24108734d84e26b07f37b29484f29e00e01036a07806a8540ed0ee02223b85000585500085324205704005d24108734d84e26b07f37b29484f29e,
0x8726b07807f08824037b2941d92cb36003c04e16c0f30040211cb27202607227486100004005d85633329e85b08085f00b32628100586000085685c05d33329e85b08004085784e24124028b2cd00f07728425201c27206c80404d23b0e700503b36d2852432df02532585f00013d14033680400004d0360e785d0000080092c185c00004005d85685733305724284e24124026b08a07780385a00b0f228130c0e202a00534018612f03606213e85b00084e24126b07780333329e24028b31f,
0x1f0c011201186700000f0720741372701f12431f00c227402186600000500418980500084e24108726b06a0882a11d81d913b08113a34d07f36a00f8610782422c32408631362720470210f30f505104c0130123390cb11234e00500402624738035a35586400084e24108726b06a0882a11d81d913b08113a34d07f36a00f8610782420720742702432a88620ee05105a0cb0ed0040220111cb27435c36201f08d0ac1b58630002420420471370ce04c0040f31cb02102627486200084e241,
0x7800500480537a1cb08135802686d00007f08729407808806a2cb18f36004e02616c0f300502185027207286c00024108784e26b07f36a00f07834d08806a8602422a12401d886729e05c0351d913a13b08180686a04180524f2bb01286b00000f24284e2400f386805105a2430cb0f538000586a00002d0211138060002420f316d05a0051773060138680002a11d824108784e26b07f36a00f07834d08806a8602a724224086105c0351d913a13b08186404103c8058662720212bb012,
0x10327007487700002124284e2410050048051cb07e08101f13b3581ca0380272430c417302387600084e24108726b07807f08806a2408710418708741030742702430c21cb0070212898750000268730212722740728740000c22bb24301f27027207487300013a18f03c18c02101f2bb87200084e24108726b07808806a24224086e05c86f03b87016c05103a0cb8710000048051cb07e08102635887000018f0e10e302604202118d27207286f00008806a08724286c03b86d25b16c36186e,
0x25201c27207c06c08a85c28431104c02c0e734003b87b87c0000dd1cc2430251ca05c3362842df87b00086024284e24124008706a08834d26b07f07836a00f87700901029e10010505c02139987887924f2ba2d210387a00000939905c39f2c32ad0048052091cb08120a02a13b1ca1d332f03824324920c17211a12132208c8790002420e30f305103a0f50cb02e0050041782f430602710787800024108784e26b07f36a00f07834d08806a86024086b87529e10505c0213998760c2873243,
0x1522470902f216588300087a2cd07724124028b84e00f25201c27207c06c08a3338608048810db2430da31b0693361340380360ca88200024124087a28b00f3332cd07784e25201c27206c07c80423a08a85c8602422c300500487c05c05126004c05a33987f88003b2e21342b50420692283200e60dd2240152b32e531c22314f24788100000507708a80587b0858800000051901cf19204202531a25087f00024929a0aa0a515187e00028428604787d00024124028b00f33323a2cd07784e,
0x88a00005c00400588538e02124310218706d88900024000f1c900484e05126005a05c00500b33307207488707507908130680602e0f588800005c00500f85c33384e24088606817e0dd02f2431ca88700005c00400500f39f00b2a72c388502938e02110b1152431f01872fd06d06310588600005c39987888500088387a33329e32608088400087a85c3338602422c384e24124028b2cd00f08a07725201c27206c07c8820320418800db2430da34007a31b06902c33613b87d03804287e150,
0x27080602e24317789000007488e02902f02138e10b11824320b18706306d10506b88f00010d1ca20b24306327088e00087a24000f1c988339f00b85c3338602422c384e88c28124f05c05102e0cb03a0e10e30420440290210ca33b3033320a109b0a212788d00087a24000f1c988339f00b85c86084e24100500488b26b08a07717e2d902f06206c39912b04c04826088c00000400587a24000f1c988300b85c33386084e88405c05126005a8882d988a88588902f30688b0000680690dd3a8,
0x8970290210fe1020fa03806d04c13a8980002851c90c21d318e8080b903803a0361b21a833f0a089700008007d2c30740632fd1f01172380298960000560fe02902a0c20f924304626389500088d88339f00b87a2ad20920a8930772d920b06289400088339f00b88d2ad20920a00400587a24000f1c985c3338602422c384e24126b88405c05126003c05a3398902d988a32f20c80724709909732e02902a8793400831698930001ca1d324980800011a12108e80700007488f075079081306,
0x33606217610a02c89e00088339f00b87a85c3338602a72422c384e24124000f1c988d04189417a24f89926b89805c89a3a407e08106b89b02902124e10206d10313b0270383228092472481ad15108d89d0001b21ac08c80900005c18e8083221b21ac08c89b00024200b24f02e00f17a39f2b82a70720748962702430c202902111811508106b23202710523106d1391cb1d40380b60b81c489a00008a0773a489900024033300b00f02e89529e17a1c939f85c2c384e24126b0808963a406b,
0x3358a300084e24126b87a33389d28c08007d29f89e05c0040052ad88339f00b85c8602c32401c904c05a05133989f10a8a120920a32f20c80780809702932e8a200000b10a1c905105c39f2c38a002902f38e17e24332d06b18704206d13910203801d0ef8a100005c3991ca89b0e32430680690381848a000085c3332a724124007433e33d0dd31d24332b89f00000400589d88339f00b87a85c33386024284e24124030c28428588432602f26b07608907c80518608530704c0dd14212b243,
0x524284e2403998051860850510dd26024305a1772ef02c8a900005c00400584e2408a738e8a42432601850518a80000053991ca8052430850dd8a700084e2401c917e10a05102f06206c26039904c12b8a600089e05c00400589d88339f00b87a85c3338602a72c384e24124026b28c29f07d0808a28a38a43991ca8082431d025504202a1961782530238a500005c24002902f38e24318504c05a05132a33904233b33133c14e0a109b0a21271260208a40002c307433e33d0dd2fd31d1f0,
0x86024028130c88403c8ab8ae02902f2550fa0fe24301d05618505a25d0072531870270851168af00029f00b33328103c85c30c84e24126b28c08007d24f39f2c32b42402d28ac8ad3360473251d325d0b90b414b8ae00028c3650f92252ce2262e02278ad00030c11702811189506b8978ac00084e24126b28c08007d2a72c307433e33d1bc12f0ad0b72cc0381a01620a88ab00089d88339f00b87a85c3338602c384e00500489e8a508a0778a68a807c8a902f11001c0202538aa00005c004,
0x84e2b424124026b28c29f07d0808af05c8b08b102925524318505104c05a3390cb0418b202c8ad04233b33133c14e1540a28b30008af24005c84e24126b87a33389d28c0808832c386085c00b39f8aa24224f29f2b42a707d8b08b10292552431850510db02f11132d06b04233b1393313228098b200005c3992d21ca1d33053400ec24318304c32209b0a214b8b10002c307433e2fd12e1f00421161063682272252268b000084e24126b87a33389d28c08007d29f24288300b8aa24f39f85c,
0x8b705c07708a33300b24f39f85c2c384e2ac2403992d28b53053400ec07c12f14920432206220510a0ff0da2882072430802082ef1792d001c0b60b81101510280a211f8b800007708a33300b24f39f85c84e24028130c28403c8b48b62d230534012f14906205a0da25d2430071768b700028402902f2550fa11119401d02c04725325d0078b600007708a2d21ca30534024312f0da0628b500030c07708a05633631b23e12f10a2e18b400024287a33388300b8aa24f89d39f85c8602a72c3,
0x5d07806713b8bd07e06e1cc1340418be0002741391f01f18bd00003505c05d07807f84e2401742ef1ca05102608126004c05a33935b3591520a20a109b1688bc00036a00f34d29e29429636901004728f2c802e80a0002a72422c384e24086087a33385c88300b39f89d8aa24f8b308a0778b705c8b802902f25511124302c3401121190838b907c08011001d1c830105104f2fd0cd12d12a1f003803c0e88ba0002432a72c30db0622fd12e1f00423471d08b900024286087a88389d8aa8b3,
0x2430078c28c48c50cd04103c1958c600005104c16b1950418c500026029804f06e1388c400013b8bd06e8c300007806707e0818bd8c20002412428ba84e26d07f80a0352a11d81d928f01236a02e05c05d00f34d07826a0672a72c32400050043802438bc0240218be0811cc0418bf05f8c02c82af04220d2e720e20f23334c09b0af1208c100005104c0ed35e1d104209b2e78c000003505c05d2c326029805104f2c80f11382af2b504406e20d2282e71cf20e2290af23434c8bf00003505c,
0x23322314f34c0b009b1208cb00024124284e8ba26d07827200400507f36a28f02e80a03505c05d00f34d26a0672a72c32403712438c91cc03b0411ce8be0e18bf0ac0732af0420471b520d2e708d0aa20e20f1242338ca0002a72420818c21882c98c90003991cc17807e0810261078c80002418ba24228f84e26d07f80a36a00f0782c32400128c60050048c13802722430218bc8c70000352a11d81d924124228f01284e26d07f36a02e05c05d00f34d07826a0672a72402672bb0c1024021,
0x5d00f34d07826a0670bf2430078c98ce0738cf03b0381978d000005c05d84e24018c8c403c8c50cd8cf0002a72421888c32c98ce00003505c05d2c33990c22bb24302b2703050f90428cc0810731cc1d587e0b71508cd0002b62c31d38081080b406e34c10722c02222b14a14b2c40a21208cc0008c724124284e8ba26d07f36a28f02e80a03505c05d00f34d0780672a72c30050048c80240212728ca22402b16f17805104f03b0412c81ce8be18a2af0738c420d27005f20e20f2b30ac2e7,
0x8d700007807f2a72a12401d81d98d50218068c28d600001202e00f2bb0053803062431ca8d500024124284e8ba26d07f36a28f02e80a03505c05d00f34d07826a0672a72c32408c78cb2678cd0240212728d022402b8d12700738c303b0380f92af04220d20e20f2338d334c8d20b40472378d40001501522c435d1218d300009b09e09c12012515d0908d200003505c05d2c384e2402432b300722316f05104f0cd30304133015117814f0b78d100024224184e26d07f26736a28f02e03505c,
0xa01201384e2402bb0050043802438db17405b04c0482608dc00084e24006004e04917526005b8db0002422418ba84e26d07826a2b607f0672c324034d36a00f80a05d05c0358d900901010528e02122c02e39922b8d70c22d20ec0f90428d81508d32478da0002412428ba84e26d07f80a03505c05d36a00f34d07826a2b60672c324028f02e8d48d610502122c39922b8d72bb0c202b0ec0f90428d81508d32478d90000350b414a14b0b70a21753228d80000050043062f4178107027,
0x7f29e0108e125202407826a29600e28f0130122c92cb8dd8da2b62400050040c72431ca17407635434f8e200084e2422418ba26d07826a07f29629e00e01028f0130122c92cb8dd8da2b60672a724000a8dc0240212720768de8e02670c18c324303216b0cd0488e100024207f29629e00e01200a8de0100782720760132c90672a70050043802438df8c28c32951340418e000000a07f29e00e0102420323572c80f134a8df00005704005b0f18de00006005604e0490fd26305b0072608dd,
0x102422960780672a72c98de3718c82430212720768df8c28c329518a0418e900024124284e26d07f29e00e29606607826a0670600568e72670701462951d58dd04e0ad2631ce31d0308e80000602400050041758db03a2cb8e70002418ba24284e26d07f29e01028f00e2968da06607826a2b60672c30130122c92cb22b8dd8e12520220248e226707080b8e507634f8e40328e60001d31ca13b0b406e30d8e500027234e22d36e22e16022f8e400005705405b0fb80b00024124284e8ba26d,
0x8ee03003803a31d2c82630478ef0008ba24224184e26d07f8eb2678da8e629e01028f02e8e800a00e06607826a0672a72cb8ed04003238c34f8c30768ee00084e2400e316c02404816b8ed0002c98de2bb0c10212430073530263483568ec0008ba8da8e624124284e26d07f29e01028f02e8e800a29606607826a2b60672a72c32400050048e902b8ea2fd34f31d1f007623536d35822837a2b50410e18eb0000300323480e318a02107027218007606e1398ea00000400502e00a07f29e00e,
0x26d07826a38c05c05d37007f2a10091d828f34f2741d901307606e8be2670058f50008da0662422418ba84e26d07826a07f06729e29601000e8e68ef2520220248f180c8f00052678f303003a38c0fc10405439d8f40000e918e04307618b8f300003b0550e980c00007f29e00e2422960660780600568f000526707014604e04926300726005480b0e831d0308f100007f06729537a0891078f00008e62418ba24284e26d07f29e01028f00e2968da06607826a06724000a02e8e88eb2678ec,
0x3332842cd24226d29e08007d85c2b22c30e72ee04c03c1df18514014806206c0701e121c26a27430d1e021d0b42201622218f900028429e08007d06005633433604e36c0250280e724310717f27403006807a06c2df12f0648f800024124284e8ba26d2b22a72c306707f07826a8da0668f405d05c0353702fd38c1f08f510510210401000e07623521f06e28f13122821e2672b521c0058f62520248f30fc03a8f700000a02e2c88be03a8f60002a72c38da0668f40352fd1f02422418ba84e,
0x90000008013013b06306811180d00024124284e8ba26d8f733329e08007d85c2a72c32b424028f28b2cd00f02c25228401c8fa8fb8fc03003b0388fd2742721f00642fd8fe00006c0dc24325a0da04003c07a0fa1980258fd0000e704c03c14825b3488fc00001c00f28429e06033604e0f60e702502803022510727422622706c0632e18fb0002412408f728b84e00f25201c8ba24228f02c2cd26d33329e08085c2a20050048f88f903b36d2852430251ca8fa00024124028b84e00f25201c,
0x3c90590624325502902a1d33050b914b15109c90700018818505a90600000b33328128403c04085c30c39f29e08007d2b42ac24033690320420590402c32a02f2ce3240680631422e18ad06c90500028104089502f02811790400000b28104030c3270e58952d202f90300000b33328104024f85c30c39f24184e26d29e0802c324000f02e1c989590103803a0fe13102906311189706890200024017a1c924f02e29e24184e26d80d06d26a90002902124e2ee0fa0072600489010000ec2d2,
0xf25201c80e28f02c85c0ec0eb0e50259062b50472432281312350622722e60da07a90c0008f72cd24124028b84e00f25201c80e9078ba24200500490990b00007607c27280e00024124028b00f05d28f02c28784e25203505c3332c390624390803b03836f17805a0251311d333e87e90900033324124028b00f24325584e25201c02c85c2c33680ec2b50420470252282e72502e92490b41239080008f785c33324124284e8ba26d2a72c324029e0808fe00b39f32630c00524f281902284,
0x420b42e791300000b03505c05d85c3332c324090f91124325538e91002a3991d332332228709b0a204c14b91200084e24018590605126091100025538e02a0ec91000000b05c05d85c84e24000f1c905126090605a2431cd38e37102e39902a17890f00090703505c05d8f785c24124284e8ba26d2ac24028f28b2cd00f02c25201c80e90b90c20403b03820590d0250f92b52282352722e606c07a0dc0da24390e0002a72422c31ca1d319887e06432407d06e26790d0002cd24124028b84e,
0xb91324f90703505c05d85c24184e8ba26d2c324000f02e1c917a05191402902124e24318891103a00726a25006d13b80d0689150410550e133b0443033320a10a21b791600019a1d50270b70ad11d19f04232c12809a09d14e91500005105c05d24284e2412401ca3991d32d29002433051980f925e06d04204c26a8d891400090e00b90703505c05d8f785c33324124284e8ba26d2c324000500491207908108030626a28e02f02e39932936a1868a605102c2602532ef05a04c01c3211d1,
0x84e2418ba26d8f733390705d05c03590e00b91324f91907908108026a26791b02f80611336a38c06291c00000b85c2c32ac24124039990020420591a36a06239d2fd20638c1f010491b00000f3a40c207607324327091a0002428f733390e00b91324f90705c05d85c8ba2c32412409169180292552430db90691129f00706c26a91900003505c05d84e2401ca3991d32d290024330519891736f1830b907a1541510a509c0a627d91800003505132225e09b0a204c14b9170002428f733390e,
0x1000900b3a32a784e24008706a08829726b07f07829e36a10500f02121291e08130626902e2b038c21191f92018903f05f0f59210002c30590531740fc2781f01f21f31f414a1500b492000084e24108726b07829708824205237205e0d107280527805491f00024108784e26b07f36a91c2a000901006a07810502100f29e29708800500b3a32a72422c324010802a91d1ca8081d32433712700741d00420470f503c0d031a0b480714c91e00006a37204e0722781071f11f091d0002a7242,
0x5a0d10362ee0e203f28502f17d02c01c2539260002412a001000b00984e24000f17d02f02128517e08a29705f2ee0d103792500024191c2a001000900b3a324284e92224f92326d29906707f07810526a38c06629736a04705f05a00f02e0f892400001000b00984e24124008706a08826b07f07810536a00f0212d22ba10392300024191c2a001000900b3a324284e00592126d29906707f07828e29e10526a2122b038c21106638d29736a27805f02e0210538d792200000400524191c2a0,
0x5128405a0d000b0090360e203f29e3a32c32af33632520d1d32433370b434214b0b992b0000e503e2781ea1eb0631ed1d014a24792a00024224191c2a001000b24092429392805192724f0480090360e729e3a32a784e00f89902102e17a29726b8963a406b18e18b04692900084e2410d125f05a92800000400591c2412409242932a001000900b3a324284e34129e24392608007526b29208a07c0480363a62910ea2ee38c06210a10901c9270002412402932a001000b00984e925284307,
0x1170621f02fd92f00024191c2a00102409242932429280480510090360e729e00b3a384e92792d08007526b07c29138c06210a17901c92e00024224191c2a001000b24092429392805192724f0090360e20480e729e84e92928405a03f0d092c02901d25500725302733533a8b692d00024191c2a001000900b3a32409242932429280480510360e792928405a0d02a51e61e992724f0e229e2c32d292b0e592a03e0722761d01ea1eb2471ed14a92c00024191c2409242932429280482a0010,
0x260221121cb0130030c438200293300024184e26b07f36a00f07834d92f2a129e29437b01037d2720260211031d81d92cb04e04c03c0f393200024184e26b07f36a00f0782c32a124093005d05c03513b1d903b0381d810310201f0211d31ca24391717293100024184e26b07f36a00f07834d92f2a129e29437b01037d2720260211081d81d92cb04e04c03c0f39300002c384e2412402422a791c2a000900b0103a392429392805104803629e0e792e26d29907d08005a29728400f02110d,
0x1f02139914504293800293901093702e93a03893b2430c50d202336105117093c0000d417736193b0001ce13a0e33900ad04703c15414b2e709c09b08f12293a00092f84e24137d0260279370c40239390000783821890039380003061d50b20ad1ae1ac11c09893700093203505c05d93124184e26b07f36a07892f26f34d2c32a10091d837d2721d902113a1360420472e79339340f504193500238218900393600084e2410c41770112493061b30b993500001302711293400007884e241,
0x26b07d29e0511112c13a485c10336102a3a81700c50239410001c989b17d06924327094000006206c39d12b04d80f00092f84e24124008706a08834d26f26b07208407f07836a00f93205d05c03593c93d10310201f0212bb93e00008706a08824192f26f07293284e26b07f36a00f07808434d2c32a12400091d837d2721d993402113a1368730c20470421121cb1d42e70f501103c0c00020ba38214c0b493d00093203505c05d93124184e26b07f36a00f07892f26f34d2c3240936103102,
0x24394600024092f24193e26e94394408308407285c33384e37d28b25201c02380e11202c0153991cc1941d50023360ad24f80811a0b294500084e24126b36a07d94400024092f24193e26e08308407285c3332c384e00f00a2d92c11c91113a302f39980f26b07d29e05d05c14594007994234006902a9410022691890032bb94300033324092f24126e84e26b07d29e04200f2c111102f85c00a3a31c92c32703a803a0440ec02a33b1d22480a509c27c94200024000f1c933392f24126e84e,
0x39994706939f0842c384e94905d05c3a139d04210a10901c94a07c1100233902831710380472431492e791794b0001ca19824302a25594a00093e33324092f24126e85c07208394394494500b39994706939f08484e28494694839d10a10901c2ee03814904c0361c718118200794900005704012f1490e206203613e94800039f00b1030ff02a06239d25539e94700093e33394328485c94500b39939f24092f24126e94408407284e07c06c10a1090ff01c0692ee03812f1492e1036325181,
0x25201d02380e27211206c02c0ff06994d05d05c3930dd00225194e0da00307d18794f1b31b71d509524903b0411500e10429500000ad0b20b911b1af16632894f0002400dd05c05d84e0d900318718205104f8040d20411941d50440b92e794e00030c2f019400287d94d00024092f24193e26e94394408308407285c3332c394500b39f39994706994b07d29e05d05c3a139d04228884202a1cb1d43050ec0b11491af1b003a0982e794c00093e33324092f24126e85c07208394394494500b,
0x2295305d05c0351d995406e9550732702432440c22ef26a00395600000a1d31ca10f1342430130123710410b91d59550001cb19807327024400726a95400084e24126b0782a11d800995292f24080a37b2440021d938038795300092f24124093e26e07208408395100b37d01501611295200094c24092f24193e26e94394408308407285c33395002902f25511111224324402c02025194d11000705d05c07c18795100093e33385c3a394c24092f24126e9439440830840722c384e37d28b,
0x130270af15e1602c409695d0000301d995c00092f00937d2a11d884e24124026f26b07106707807e95802d80602102602228995305d05c0351d995906e95a07327024300738816f95b0001340411cc1d51950ad03c1bf1c00a995a00013b1cb07300727095900024192f26f84e26b07e07806707100937d2a11d800a95224095629e05d05c0351d995706e10e95501301207311995800013b95407302727028e24495700024192f26f84e26b07e07806707100937d2a11d800a00f952240026,
0x1600700a30a410f12601396400005604e04926326000796300024105704004d95d0f30f107006001229528f00296200095b07607b2a11d895c92f00937d00f95284e24124095f96029e07f26d28a24400201138036c0c727519801f96100084e2410260221981cb28a0560070032cb26325a03c96000095b06620e0762a11d895c92f00937d00a00f95284e24105704095e29e2c607f2af26d20d24437e26395f00084e24124002602228a2cb04d16c0f300304e17f26324395e00010f1c61cf,
0x412280f92b596a00084e24106096337a26a0029690002a11d895c92f00937d00a00f95224124005704096501228f24400237f96800095b07607b2a11d895c92f00937d00a00f95284e24124026896402d0212750120279658101cb08629e02228a16f0672cb0480492c81390430502961750029670000070030c181000084e2410570400f20f102204d28a2cb96500095b07b92f2412680760662a11d895c00937d00a00f9522c384e96108629e02602228a2cb9629638081d31ca0b415e30d,
0x2cb1331e80701ec30d1ed97000084e24107b07826b96f0002a11d895c92f00937d00a00f95284e24105704096501228f2440022633a037e02238728a07896e0002a11d895c92f00937d2a91f600a95224195b06607b07623596a05d05c0351f71302281f80862b596b06e1340418110f902702610e96d00001302d10f81100013100926813938c0552750130270f996b00095b23507607b2a11d895c92f00937d95284e24124096707129e02602228a06707e2cb96896913b06e95513302d032,
0x2bb0f51d600201f03c0ae3821cb1d41be0b597600096d00996f2720212a11d895c92f37d00f95224196e97197297306707f07e2cb96997401393406e13303204134f1cc00297500037d07f29e02296f24128f00238738303297400096f27284e24124026d28a24400202201136c0c729e01f08611219808997300092f00937d84e24126b07f29e95302297200096e96d00996f2722a11d895c92f37d9522c384e24124026f2680662a538c1e603297026d24400238036c38497100006606707f,
0x3505c05d00937d00a00f96f2c384e24124002602297828f24497904197a0030c297b04704426197c0001d62e724a0ae0b416497b00000224404203505c05d84e2402ef16f0510d50441d62e724a0ae0b416497a0000f50f31c604705100326097900004203505c05d00a00f2c384e2400130128108bc16f2430513711720f30440412e71d50b997800096f24126a38200297700024192f26f84e26b07e06797505c05d96d00996f2720212a11d895c37d00a00f95224013613a93493c04728f,
0x38c98201029e08613013208998300092f24037d38b98200084e2410e20e301002428a98100000a96f95292f84e24124000937d96d27202197503597e06634f38c24400226897738028a02201125601f97f26911208698000006f08910f97f00096d00996f27297503521205c05d0212a11d895c92f37d00a00f9522c384e24124026f26b06707f07e97606e9772b021113504297c10e2880130270032f42ef97d0512600472e72490b91b397e0002430d20f30440412e71d50b997d000042067,
0x98603003b38c10227523502e2280f92b598700024095296f98024192f26f26898307f29e01037d02298502606700a00f84e2cb0e59632b50ec02d02110280e2351392283480322961418ed0020700031cc16f05098600006706600a00f0570409840302bf38c0ee1022af20e20d98500007f29e0100672b006600a00f2c32cb1ce18a04d21107016c30d2150af2141a409a08e1a20490e302180e21334b37e26398400024192f26f06696f26898000a95284e26d24400236d36c981040032041,
0x318a02e18006e98d00084e24124026b26d06624400236d36c98104003204198937d28a02202328598c00098096f92f24126f26806698705d05c03538c98a06707f10410210507602602234612e0f704298b00024192f26f06696f26898703538c05c05d98000f95284e24026d24400298898936f03a03612c98a00038e0ec38f02a0c70c502398900000224403505c05d9522c384e24080e9821ba03b03891736f98800024192f26f06696f26898095224098306707f29e01037d026022985,
0xf931d04726399200018f0e506e2af18a0ff03220e20d99100006724400236d37a18f04106e18a99000092f95200f00a98098c07f29e01098b97796f04098d06698e0302bf38c0ee2722af20e20d98f00098d04005792f95200f00a98098c07f29e01037d02698b97707e0672402cb1ce18a0e104d06e2b516c10300307623510822802d37e1802630020ad2432961d50430600d498e00004005792f95200f00a98098c07f29e01037d02202698b97707e06796f24137c80a24400225a36d387,
0x24128f02e1cc1d519a0ad06e1ab2670b299800024124002799428f00299700095298b84e24126b97707e07f06799205c05d98000a00f96f92f2409950108061051000ec0e301f06e87293c9570c50c624399600000a00f24037d99300299418f0ec06e02d18a1cc04199500002680610510039901f06e1898109940001ce24128f02e02718f06e18a2670410031781d50ad99300098b98000a00f95292f84e24198c06707f29e01037d02602298f9900c429680a02e06699103003b0382c9,
0x2060ff07623513110122803a02d2b52c899e00099b06699205c05d98b98096f95292f99c06707f07e97799599d00092f37d05c05d00f95284e24124026d28a2440029880230210c70ec01f99c00099203505c05d98b98000a00f96f95292f2c384e24124026b06707f07e97799603b03899901080610006e99a02a2bb81093800228e02e0271d52c90fd0ad03635a99b00010395499a00003803b05c05d00a00f2c384e24037d99799824400236f1cc03a03691702d02e0231d61a916f0ba999,
0x26d9a50009a205d04005792f9a09a196f95284e24137d25202202329e28408607f26d24400225a33436d39a0e205f0158121801120030712689a400008907014181200005d04092f9a09a196f95284e2a12412400091d837d25295c02201129e28407f26d24400225533438539a27505f01e1d619924a07508934e9a200024126f9449a100095292f84e2ac24100f00a98098b99205d05c03599b06699e99d01099f26d37006707f06e1009a000024024400298999f00000a00f20403b20539d,
0x5105a04425e9aa0000660860711301120899a90009a592f9a09a106695284e2419a69a700b01039f30c29e08607f13226d08924400213036c9a80009a69a592f9a09a195284e24137d25202202329e28408607f26d24400233436d28504130c05f0158120e51120333969a70009a592f9a09a196f95284e2a12412400080091d837d25295c02201129e08607f26d24400225533438528527504101e3849733969a600092f9a09a106695284e24104005d9a29a400b01039e0e229e36d07f002,
0x92f9a09a106696f95284e24137d2520229ac06707f10538c2689779ad00092f37d84e9a02412520229ab9a803505c9a59a106696f95224026d24400298825501e01f3230ec03a03612c9ac0009a803505c9a592f9a09a106696f95284e2a12410091d837d25295c1da0220111db9aa26d26a34f07f38c32923511322807e2b596b9ab00092f9a09a10669a80352a11d895c1da1db84e24100925201137d02200805c9a596f95224024400298825501f38c2689a928d0890701311340411750f9,
0x2902a0ec9b400028e02e2401c929e05105c2c12439069111ca18802102911807a9b20270e53481d40442f30b814f9b300029e05c9b10e132c0411d50ad19e32e09109211d15708f9b200029e04204435233b2f314e0a10a21b79b10009af24000f1c900a85c92f24126e33395284e04005d05b0e229e0f403607d0713a413f26b0709b000095292f24196f9a09a10669a59a805c0359ab9ad0109ae06707f10538c2689779af00084e24124026d24400291036f03a03612c9ae0009ab9a8035,
0x2e1d50a22e71521530420f902a0273598130009af24000f1c933392f24126e84e26b07d29e05105c07e9b085c00a3a32c19522c39b49b62440020c10c517e39c38e3712ad02306e2ed0e316e18920900320a26932f07920c19980812112004419e08c9b70009af85c00f2c19b033324092f24126e84e26b07d29e05c9b407e00a3a39522c339128e02e3a41180739b50c10c50270ec0e58062af07a20d1301d419a1cb20f0b104123319d1210ad0a71b79b600029e05c2439b31ca8069b5000,
0x92f9bb9a19af85c24024126e33395284e05d29e07d26d24400239b37d28b3949bc0009af85c24092f24126e3339522c384e2ac00f00a2c13a39b09b99ba26d07d07e29e28e05c02e3a417e07623506422899e2b59b49b50e50c50279bb0009b99b09af33385c00a3a300f2c124092f24126e95224400239b38e05c2ed39d10a10d0769ba0009b09af33385c00a3a324000f1c92c192f24126e9522c384e26b07d07e29e05c9b703b03803a3228131cd10e1d624400206e9171891520ba9b9000,
0x22449bb9a124026e28b39503505c2c30829c203b03836f03a0369171821521530ba9c300092f9bb9a19af3339bc37d00224424024126e28b39503505c84e25201c80e08213006207185c9522c39bd9c10150eb0e51d41cb0470ba1d69c200003505c24484e9bf0411401900519c01419c100005f04425e9c00009be29b1b10940931549bf00024a0ae11a29a0940931549be00092f9bb9a103505c9bc2412409af28b84e25201c80e13006233337d02325085c02c0eb1cb9080030db9bd000,
0x39b38e02a05c2ed0ec3053239ae39d03a03625e04c06410a10933901c3869c700024195284e26d0022449bc92f9bb9a19af85c24026e3332c337d28b25202339505c0359c39c503b03836f03a03632225e04c38a32a0429c600092f9bb9a184e24125237d0239af33300228d07024028b01c80e2509bc24426e39503505c25585c9522c39c40150eb0e52b50420472282e71412e904103c1aa14b1780b59c500028810e00302c3682871780470411419c40009af3339bc92f37d24195284e26d,
0x5c2431ca2ef07c00726981400028e29e84e2412409b42552439ca1199cb11102c2e607a11326a01c0072539cc00024324132939691107a00726a9cb00002f0280ec0c602c9ca0009af33324092f24126e9c707d29e03505c07e9bc9bb9a185c9522c384e37d28b25202301c2f480e11300206c28f02c9c803b03819a1d50f907a2b504214922803a2e92e79c90002c30eb0e52b504722814123504103c2e89c80009bc92f9bb9a19af85c24024126e3339522c384e26d2440022559c600b39f,
0x39d26710020620706420810a02c9ce9d02550299d10289d207c26a2d30032d135d2ef11f2de1670b99d300003803b05c84e2401d38089171d00d20429d200000b1d59cf0b20b911c9d10002c39af33324092f24126e85c9bb9a19bc9c79c900b07d95228e07e29e05c0359cc2ac20420503b39d10020620720806410a02c9ce2672439cf02f1ca2ef07c00726a9d00002c31d51940b20422390d42d603a2e79cf00003803b07d29e03505c07e84e2402f418602f02881491715211f2d19ce000,
0x4b0d30d50509d80009d60022443a729e84e2412409d526e29307208407d0dd26b2920690360ff0e280f3a99d70003a729e3a584e2412402990d19d526e29307208407d03685d26b0e23a980f10910a01c9d600084e24108707f26b9d500092f2c384e2412409529af33326e85c9bb9a19bc9c707d29e05c0359c900b9d324400225538e91002a2ed30532339d03a91710e1539ce0ae9d40009c900b9af33324092f24126e9c707d29e03505c07e9bc9bb9a185c9522c32ac28e9cc20403b205,
0x9df00005f0471459de0009d984e24124029e9dc26e29307d07126b2920360480e20e73a939d10910a01c9dd0009da29e9d92412a084e96f08607f06536326b26d24400238e9db3a90370e29dc00013226428508907010f1302be02e3360392553689db00029e9d984e2412409d526e29307207d26b2920360480e20e73a939d10910a01c9da0002412a084e2403a53a729e9d624400238e9d79d826e29307d07104d26b29227985d07c06c10d10901c9d90003a584e24124096f07f27929204d,
0x24427125f05a9d907208338902a25524e37100f3ab0c50f00239e200084e9d424192f2a000900b0103a39dd3ac29296f07f0671059df9e006638c2689779e100092f9d42412a000900b0103a39dd24084e3ac25f9df3ad0d304296f29207f0671052121009d926f36a07e06e97700f0212b00ee2113a92760f82ba02e93828e0029e00002419d42a000996f84e92f00b0103a39dd3ac29207f06710525f9d924008708826f36a07208400f02110302a2bb9de0d12440020c52f43713ab0233aa,
0x2db13d14406c05f2742860199e500084e2ac24124092f9d42a000900b0103a39d99dd3ac25f2929e126e29307d07e92804c05a24400227138e9e227907907a9e39a125594a06c02a04510e1001933979e400084e9d424192f2a000900b0103a39dd3ac2922409e126e07e07d29392800224427125f05a04c9e227907a0792f438e9d900f02e1d619924a0ae04505e2391890ba15b15c0a20941b615909a9e300024092f2419e126e9d42a001084e00900b3a39dd3ac2922939280022f407e07d,
0x26b08a0779ea00b0f230c0e201b14403a2869eb00084e24126b07708a2429e400c05d29e9d585c2db04000d2a423c2aa24028b25201c9e69e81e21f99e903b05f0e725b2dc0050623129ea00014485d80f13c9e90009e400c05d29e00d2a423c0409d585c24284e24126b08a07724028b25201c9e60822db0572c32da0303510e713d14404e06c05f28625b01b01902c00500425530b0250e90502f99e71a01a10a19e80000ac08d08c16315f15808f9e70009e530785d01913c27406c9e6000,
0x2419ed26e08200d9a107708a2db0400572a423c84e37d28b25201902301c81524400225a3a02500030151809ef00028630705f1448150009e400c05d29e9d585c04005700d2a423c2aa84e2429ec00b39f0f228130c1e21f901b02a0050042d530730225314402333a9ed0009e400c05d29e9eb07d2429d585c2db04005700d2a423c2c384e24124028b2cd25208a07701c9e523a04d23b35f3070e700501903b36d31323e2dd1c19ec0002429e400c05d29e9d585c04005700d2a423c84e241,
0x2c324028b2cd25228f01c01b01902c23f25506c2439060db06004e0040fe2820e702503017f1e21f931307a2d51c13479f20009f09e400c05d29e2db04005700d2a423c2c384e2a12412d896f07f08626b26d24224400239836d36c26401a01b05f1d61993a081224a0ae07500b1551bd37d2522751db02301501c1800ba1612d01631d80940a21da27c23a09a1a79f10009e400c05d29e04005700d2a423c9d585c9ed9a108a0779ef00b0f230c01b1440f405b9f00009e400c05d29e2409d5,
0x7701c81501b01902c2552439f503b04106005f0e70ce0ec04c2dc0050259e506e3929f600025507708a31b3a114434723a04c05a1c32820e733803814c1d20b39f50009e400d00c84e24124005704005d2db29e9f09f185c9f39a126e07d26d24400239836d36c26401a01b0e205f00b19928b25207c01c2759f40009f185c9f005d0400579e400c84e24124226d9f200b0f22810e201a01b00530836d2439f30009e400c05d29e2419f084e24226d08007d9f185c2db04005700d2a423c2aa,
0x152860ec24400201a17c9fa0009e400c29e9d585c2db9f400d2a423c2aa2c384e2429f600b39f30c1e21f92d59f808a3a131b14481504c05a01b01925d2551159f500702c01c2539f90009e42a400d00c23c9f639f1e22aa1f92d500b2a724229e9d585c2db9f42c384e24124026b9440809f730781524f1c933a0050041f03021f102314825305636c02a0201473093030851c29f800000d01b0192cf1160699f70002429e400c29e9d585c2db9f400d2a423c2c384e24124028b2cd25208a,
0x25524384e2412522409fb28b2a423c1ca0db0250053192f79fe0002b82429e49fb85c2a400d00c23c9fa0351e22aa1f92d505c9f42c384e2412402cd23634d26b29f9440809f724f0059fc31b8a70dd01a02f2431161cc18523204105f05104c2310f02e733933101d33c30a15b09b9fd00003505c2c306b33a23223114813904c05a03b3222e70a209b14b9fc0009d50872369fb0009f49e400d00c2a423c2412402db29e9d585c9f99a126e08a0770823a131b9de03b06030c00b37d019016,
0x2fd0622b823223184e9e400d2412520232409fb28b01c00c2429ff25108a85c2a423c1e22aa1f92d505c9f4243007a0104113d05126013c05a2e70cb0058163062f8a030000a109b0a212781600084e2401cc1440050510db26007c2dc195a010002412409e49fb28b84e00d25201c08a27406c07c9fe01a1ca2430dd0da005a000002412409e49fb28b84e00d25201c00c2a423c9fa0351e22aa1f92d59f49fd08a31b05c01b01902c25530f0629fe07c2742890830071cb9ff0009e400c00d,
0x8a31b9fb85c1c316703b3990eb02f2dc1b52ca0aca080002d40910ac1b4a070009e400d00c2a423c9fa0351e22aa1f92d59f49fd08a31b2429fb85c05c84e24124028b2529ffa04a003a103b041a052550dd01a0050e980c04f0cba0600000d00c2a423c05c0830351e22aa1f92d53a103b36404108a31b24224330e2fa06201a02513d11905107d13ca050009e400d00c2a423c9fa0351e22aa1f92d59f49fd08a31b2a79fb2c32401f02fd062a030dd0da005a040009fd2c39fa0352a71f0,
0x2f6a0d0002422550dd01b00524fa0c000a0600b2429fa9e400c243a0924f004a0a01a02a2efa0b0009e400ca0600b242a0924f00400524300d2a423c9fa0351e22aa1f92d59f49fd08a31b9fb85c05c2c384e2403471153008a906202f3101cc05103b316317260a071b42dc1670ac2caa0a000a0600b9e400d00c2a423c9fa0351e22aa1f92d59f49fd08a31b9fb85c05c2c301b34711530002c062a08a071c1316041051144a09000a0600b9e400d00c2a423c9fa0351e22aa1f92d59f49fd,
0x9f42409fb24126e3a103b08308a85c05c84e37d28b25201902301ca0f25501a0ec2ed015a1000024324438825114300707d18711307ca0f0009e49fb85c2a400d00c23c9fa0351e22aa1f92d505c9f49fd08a31ba0600ba0d0833a103b0413999b402f11811930007d06214313d051a0e0002409e400c00d9fb9fd08a2a423c9fa0351e22aa1f92d59f431ba0600ba0c2432b82a724285c05c2c384ea0b0192321f024f2312fd00500406231005126005a1771702e701a02f01d81610b8422f1,
0x9061881850eb03aa1400025524324223c2db29e07d08023f90606c06005604e0dc0fa0e72820040250301cb1071e21f907a0682d53471491d21c305a0b333814ca13000241a1184e24226d9e400d00c2d896f07f26a23629e2ff2a52b631405c03501b0130080093502551138c9243a120009f49e400d00c2a423c2aa2412409fa05c0351e21f92d59fb85ca0e9a126e08a0833a131b03ba1000b9b439925502f24311938807d143a110009e42a400d00c23c9fa0351e22aa1f92d5a0e9a1,
0xa1500ba1285c241a1184e24226d9f49e400d00c2c324023629f944080a1805c90624325501a01b02a9b42ed3051d324f917005323a1900000b24200d00c30ca1724325501a01b02a30524f264005a1800000c00b30c23608000d29f2a423c39f1e22aa1f92d590605604ea1630801b0192cf11606814514207aa1700001a02f0fea16000a1285c241a1184e24226d9f49e400d00c2a423c2aa2c324028b2cd25228f02c01c01b019255243a1305c03530f0642fb025a1407c089080113a15,
0x2aa1f92d5a192402c324184e26da1b05c243a1ca1d02f03b041a1f07c08030626a11300538c1c6062a200009061880e8055a1f00000b85c9e400d00c2c31d51cc0b70ad11e2d423d0a91522f50a727ea1e00024305c24184e26d2ed1ca31514407c05104c26a260007a1d0002420890709110dc004a1c0002422db29e080a1a25501a01b81510f070a1b00029e08007d30c2db24224390605604ea1623e30817d0dc10101b01902c00500406825c1cb14414205a07a3471d21c30b333814ca1a,
0x84e24124024226da1285ca1500b39f1e21f92d5a19a1b05ca2325501a01b02a9b41cd24f03a005323a240002402c39e400c00d2a423c9f4a1124184e24226da1285ca1500b39f1e22aa1f92d5a19a1b05c243a1ca1da2201a019a21a2300024184e24226d28e24f080004911a22000a159e400d00c2a423c9f4a11242a1285c00b39f1e22aa1f92d5a192402c324184e26da1b05c243a1ca1d02fa201441451cca1e80f082005267a21000a159e400d00c2a423c9f4a11242a1285c00b39f1e2,
0x129a2b00014507a26a1421132a51e71e6a2a0009e400da249a100c84e2402d8a2524400225501aa2800900b39f02a3053990d52642b905125ea290009e400c00da2524425501b01a00296f2d8a249a1a119f42a423c2c384e2a124124037d25227502301fa2605c0351e22d71e31e4a271d83053232b905125ea2800095c1da1db1dc1dd1bda270002db29e28508605f1cb1d41d60baa260009e400da249a1a1100c84e24126d31407f0092ff37d019a25000a119f49e400d00c2a423c2aa2c3,
0x5818d1a61a306e2f3091163a2f0009e400d00c2a423c2aa2412409f4a11a249a1a2985c26ea2b25501a01ba2d00b39f39997f1e21f939d2d510e145082a2e00084e24124028b25228f01c00227506c07c10f2e481705c0ec32319903aa2d00036d36c0ec817000240a24241a2926e85c9e400d9a1a119f400c2a423c2aa2c384e24324426d07e07d29e28e05c03538801b0191e21f92542d500ba1d02f119a2a03b041a1f07c26a1132b600701d38c22c26016b06222b05f339318248096099,
0x26d07f29e96f26a2d82a00090672ea38c034a320d30553451ff1ce23600b1000702fc1d50ada33000241a2e2a000b00996f9e49fb24426a2d884e26d07f00c0672ea38c3451ff20020120229e034243240a310e30cd02f0052fca320009e42d8a2e2419fb24429984e26d06700c07f29e2a000b0091002ff01b01923607096f26a2ea38c3451ff200201202a2f00700d24005225f05f372329a3002f01d2fc16b005a3100010706e8051cb2d2a30000241a2e2a00091ce0ac00b9e400c2c3053,
0x84e2d896f9fba3425501a01ba352420029a1a373ac25f29207f06711410e07026938c3450311ff0e31ce3720ae3291b81b90a10a809815aa38000a369e400da352429a12d8241a2e2a000b00900c2a423c2db29e3441e23b21e3a37000a35002242a349e49fba2e00c3a79d829ea360009e400c00da3425501b9fb84e24126d2ff07fa350009e49fb96f241a2e2a000900d00c84e24024324426d26a07f0670072ff2ea019a32a3302f8460c625301ca34000a2e2419e49fb24429924000c84e,
0x2a1a3b1d72ac2032ae2a39d508706a27018b074a3d0002b221b2a71ef1fe2a82b31f52220e08180002412409e42a42aa00c00d23ca2e2a000900ba3829323a1e21f92d5a392422440029a125538e01ba3a27606c07c10f10108a0690dda3b000a2e241240a3829384e04c04825fa3a0009e42a400d00c23ca2e241240a3829323a1e22aa1f92d52a000b0092c39280510360482db3072ee0e227605a01903f0d02a51e61e91ea1eb1ed14b14c338a39000241a2e2a000b0099e400d00c2a423c,
0x2a82b332c1f522219ca430002a1a3b1d72ac2032ae2a324624519ea42000a40a3b2a32ac2032ae2a11d71fe2e32002013741de2a22412402428183760e58010e41e52a535f29331e0400cca41000a3b2a32ac2032ae2a11d71fe2e32002013741de2a224124096fa3e84a0e5a3f8010e41e52a529131e04023b0cca400002412aca3b2032a32ae2a11d7a3e84b1fe84e2442a82b332c26d1f522206719c1ce245a3f00096fa3b1fe2412422a72b21ef21b818a3d26a2a52b01e52100dea3e000,
0x8192908230008192598220008192808210008192c582000004003d27b27807b81f00007f08636b26c81e0008192c22c00c981d00006706112c81c00008636381b00081903003503325981a0002402412a12ac84ea3b2a31fe2ae2032e31d72002013741de2a2a4184a0e5a42a438010e41e52a5a442a03a53a70cf0180d000238125c05025f339375819000a43a3b2ae2a11d72a32ac203241a4184a0e51fe2e32002013741de2a224031e04023b0cca44000a422a1a3b1d72ac2032ae1fe2a3,
0x8190be83700081916a8360008190d78350008190d88340008190bd8330008192668320008192658310008190d68300008190c882f00081925882e0008190bb82d0008190bc82c00081924d82b00081925782a00081924c8290008192bd8280008192c78270008192bc82600081927f82500081924b824000]
private def mask4 : Nat := 0x7ffffffffefff6ffffcddf9ffd3b4404b414854a2763ff8fde75aaadeefe00098fa788e09fba712b0792f710691d7ec77cf440000c0080000000821d3ef14fbdc106081fc294f153d7848b6c3beeb8dffd7dbce00f2f62560a3864000000050000818d8050000000310000000581b98172019580700131017181941000000000000189001000000031000000008155800081fd8130003181b580000f09ef134000000000000000000000000000000000000000000000000000000000000020008018016670432808012511b00a1200a0000e5b0ae0088011823cf00e06902400000000a068800000a0000e069864002a400000000000000000000000000000000000000000000000000000000000000000000000000202404200889702009a10409fdf2902d54fdbefe303029c071a7000ab06c5f39ff000a902d5fffff051200001549200002d89015c8200002981005c9240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006000460640679800000000000000000000000000000a9bbd9edfe2700679ff6ff9fb6f5fffdfffdf77f6ee4ff7bc76e95ff000002800e8400
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
private theorem batch4 : Consequence (([] : List Cl) ++ out0 ++ out1 ++ out2 ++ out3 ++ out4) :=
  extend out4 mask4 556 ws4 batch3 (by decide +kernel)


private def out5 : List Cl := [
(0x1006000000001004,0),
(0x104200001040,0),
(0x100600001004,0),
(0x300200003000,0),
(0x44200000040,0),
(0x4200420040,0),
(0x1002100200001000,0),
(0x6020000,0),
(0x6000600000004,0),
(0x600060004,0),
(0x202020200000000,0),
(0x200000000,0x100800000000),
(0x240200002000,0),
(0x200220022000,0),
(0x202000002020000,0),
(0x2000200020000,0),
(0x402000004020000,0),
(0x24022000,0),
(0x602000000000000,0),
(0x206000000000004,0),
(0x2402000000002000,0),
(0x110400000000,0x410000000000000),
(0x80210000000000000000,0x700000000000000),
(0x30010000000000000000,0xa000000),
(0x4000600000400000000,0x140060380000000004),
(0x800000000000000000000000000000010000,0x400000000000000000000000000000000000),
(0xa0000000000,0x840002010000),
(0x90001400000,0x20002010000),
(0x1000000000000000000000000000000000000000000000080000,0x20800010000),
(4,0x8010000),
(0x20019004240100000000,0x8000000818000008000),
(0x92012c2100000020,0x40010000010000),
(0x10000000000000000000000000000000000092010c0008000000,0x40030000010000),
(0x6000000040000c0,0x80200000),
(0x1100000011000000,0x300000000000000000),
(0x19000a00100008000,0x8000000020800000800),
(0x2000200020000000,0x8000000000000000800),
(0x540000008400000,0x10000),
(0x9100a00108000000,0x400040080410000),
(0,0x1010000),
(0x18000a80008000000,0x70000010000),
(0x8000aa0008000000,0x400050000010000),
(0x8400880108000000,0x90000),
(0x8420880008400000,0x50000010000),
(0x114200421100000000,0x8000000000000000800),
(0x400000,0x10108000),
(0x80008000000,0x10000000000000001000),
(0x80000020008180080,0x10000000000000001800),
(0x86000600040012000,0x10000000000000001000),
(0x80000a02009c10000,0x50040000000000000100),
(0x1000302059c50000,0x40000000008100),
(0x200000002000,0x810000000000),
(0x1100710890002080,0),
(0x81000010880080000,0x10000100000000019100),
(0x1000710890000000,0x8100),
(0x8020000080004090,0x20090000),
(0x80008031110010000000,0x10000),
(0,0x800800008000),
(0x10010000300000000000,0x80000000020800000000),
(0x8200000082000000,0x1000000000800000100),
(0x8200000000000000,0x10000080080000),
(0x9100000099000800,0x20000008000),
(0,0x2080000),
(0x208180102000000,0x800000080c010000),
(0x208100102000000,0x8000080800010000),
(0x100600000000,0x4800),
(0x1000100010000000,0x40000000000000004000),
(0x9100000099000800,0x20000000000),
(0x202a200800000000,0x10000000000),
(0x100000009000000,0x220400000000),
(0x300030000000,0x880),
(0x11104b00100000000,0x48000000000000000000),
(0x710047800000,0x80000000800),
(0x2009040070090c000000,0),
(0x2000000000000000000000000000000000000000000000002408600800002000,0x2000000010000),
(0x10000801100000000,0x21000000000000000000),
(0x8000000088000000,0x2080),
(0x1c0000000000080,0xa000),
(0x10000008b000800,0x110000002000),
(0x5100046150000080,0x48200000100000010800),
(0x8040060080c000000,0x1100000000000004000),
(0x40090000609900000000,0),
(0x8000800000000c000000,0x40040000000000080000),
(0x9004000088000000,0xc0000000000000004000),
(0x88000e000000,0x4400000000080000),
(0x80000010c00000000,0x20100000000000000000),
(0x118080800000000,0x40000000000),
(0x800000000c000000,0x82104),
(0x108000800000000,0x220000000000),
(0x4108010809000000,0x200000000),
(0x10000202100000000,0x1100000000000000000),
(0x2028002800000000,0x20000000000),
(0,0x680000000800),
(0x408000000,0x20000000200000002800),
(0x408000c00000000,0x200210000090000),
(0x28820c00000004,0x10000000000),
(0x300461000000,0x80000080880),
(0x108000006000000,0x800010000),
(0x108000000000000,0x2010000),
(128,0x100800000000),
(0x1004000000080,0x800800410000),
(0x400000000000000000000000000000000000000000000000,0x900010000),
(0x60402000004,0x10000),
(0x28010400000080,0x100000900010000),
(0x210000a02100000000,0x1000000000000000000),
(0,0x812000000000),
(0x1140000000000000,0x22000000000),
(0x28000000040000,0x900010000),
(0x80008000000000000,0),
(0x4000400040000000,0x8000000000000000800),
(0x80020000000000000,0x100000900000000),
(0x8020000008000000,0x40020000),
(0x1080000410c41000000,0x8000000000000000000),
(0x80020080040000000,0x500000300000800),
(0x8030000000000000,0x1000000000100008100),
(0x200000040,0xc00000000000),
(0x89030090a40000000,0x100008800),
(0x4000000008000,0x8000508000100000800),
(0x9c011010c00000000,0x28000000000000000000)]
private def ws5 : List Nat := [
0x128911d01900a78920002da07208820015408103215c0831d502e1d02bd0ca89100001403103012981800008907009117d81700008407708614e81600035030e88d00035028b81500035028981400035028a8130003502758120003502b98110003501f58100003502b880f0003501a180e00035027f80d0003502fc80c0003502c480b00035019f80a0003501ac8090003502748080003501ad8070003501a080600035027e8050003500f58040003500f38030003500f48020003500fc801,
0x6016709f0970b618816b26d81f00001400d00f35781e0000880650571410811460691472f408328d29926a8990002e903923a81d00001425711504c81c00035a05225781b00022022181a00006b06206808815c2c70591540822c805181307230789309a2da25926726b0bc1642000a28188922c101b0321041d502e8190000792c514d0ba0832c689300020a0682da0621640a381881306625f2672de0ba2c13383592c626a29908208307417f14f35307a2092001e820701b032033205201,
0x2fd2688a205004c30d0cb1b10cc00a1ff02d02f0290f28a30002682592dd2fd10a10901f02082200e0332f600a1f902d02933682315f26d0ca12f13709f8a20000a10a01d082300009e0ad33513015f0a58a00002be02527b35e01682200007c07d03b05c06426781e2dd2fd06f07e23b8210650572a91461410880690771dd14728d0cd08326a29a89e00003b05c06482032911101181d10a8210002fd28428526700928381e2dd0cc1dc07928d28c08381f1462a705582000026804204f805,
0x2d02dd0572a708103c2598a926a28d82407810a10982501f02d0298a68aa00081307325905c2d02dc2dd0572a708008103c2990838a382410a10901f82502d8a60298a90001ff1f90cc8250002dc26789e07788d28d01001126a27d8a70002a93462a10880872dc2672d003c33621e0572a708125989921c21b8a526a8a32990838a60002dc2672d02dd2a92a708182410a1092180200182e28a00f60491670cd09f0970b61fa12b0178a500005004c1b230d0cb82400003b05c06426781e2dd,
0x22d22c2e682b0002dc2672d08280572a703c3010770868272a18b02a93592e18b101001101e27d26926a10082a00088d25806f24b2132ee21210920f8b100007708708828d2da2c526a01030c04928c06f0831478b00002d02dc8280572a703c05c2a93460818ac8272a108789e8a788d01e82900001201300c80882800001c02a02988d25806f24b1462ee06910c8270000572a705c2a90813462d003c8aa08782601c02a02988d32606e81d14610c0698ac0002a12a201382600005c2dc267,
0xa913633626c8320002e82df1b31bc0ce83100082f26700b0cb33b13435635d0bf04535f8300002dd2dc0cb82f00026a26802402127b82e0002c815e0cd82d00003c82b2dc2672d02dd0572a72fd2a905c03e35935d2e10498b604710d20f21221321421615f15e15d0ab82c0008282fd8b58b48260900708251de1dc02d3358b60002c926826a29908382502d0f200a0042948b50008282fd08c07c82588d02d0701de1dc3358b40002d02dc01001125901e01c2a227d08708c0092a929f294,
0xca8c407f08406f17a0a10bf81717d3620728360002fd8c307c2982963632670cb07481e2d58c400081329906c07507217d3330c30a118e2940838c300034a2df22e1b41fc06f07006c8138c200034a1fe1f81b68282df22e1b41021fc06f02e02306e8132990741250838c00732942e22eb0c32172431ba8350001b30ce1e71e93108c000006504280d83400000a22e1b42df34a2e81fc06e06f81306c1b61fe1f882f11f07a0792cb05706583104b1b98321d10ca26c32783300022e2df09f,
0x4809a1e818a0908ce0002ac1790b68cd0001f82f932b03903a35135682f22f00d8cc0008282fd0a90a11371790921b803302a01735e8cb00026a26804d04f05228683a0008282fd17d17a0a10a01c083900001001127d80802c0222a027801583800000a26a1f81fe34a8358c28362e001001130627d80800d82f8c62592c108909000b29f14501503d2b58370001fe1f882f8c22fd34a08409129e0221b70902da03d20b20c30420e25520227127327219a8c60008282fd00a26a2681fc1bb,
0x680468d41db1630920ab1798d50002dc2678cd82f09207b1af8d40002fd1650b20b61ce16733d2f806006a2908052688d30000902590102da0852e001126007207506c2fd25b05c06420b3531d983420c3043322a420d20e2552028d02ac8d11650a98cd16707b04b14b8d20002fd17a0b30cf1ce29033d8d10002710a11650c02900cf2731f48d000030316e04904b2a32dc0460cc80d8cf0008281c007206c1bb2fd0848cb8cc07e0921ca8cd2ad0b20b613701502611635e04c00e10612f,
0x2590112fd17a8281651db3370ae0b30921c018d01d0b513e8dc00004c0391631650aa83b0002ac2da2fd0b21ce8d90111fc03981d1d833d23c29023d83a2561432022712731f01980ed8da0002ac0b21ce0b62fd8cd2da8082be00d09207b8d733709e1c80188d833d2f98d12908342b783a06a1748d900003903b1748cf2f88d80002fd8cd2be07b09280800d2ac0b62da3328d603903d2a41752dc82f05a2f82671008022688d70002ac2da3322fd17a8d51658d38cd1460928d60001d805f,
0x2da05c2672fd07307b07a2932982680022c083403330d32a0783372631602e10bd34f0c120f1e62108e20002e888d81e26782800f11c30c34880880f1f783c34407307b07a2932981b50040020292631f90788e10002c083a0ca20183c0002e882888d00f11c30c34880804c0640681f72aa07a3442c083a0ca2018df0000393051fc0912598de0000852ac0902da0723322fd07506c17a8288da83b1fc0118d280800d8dc03d2a405a11501c2c029e2a026a02027d1c00220b11c48dd000,
0x8eb0008e903503a3568ea00006c35a2c926a35305303e15526180c2991460828e900081380b08407103536229b33d8e80002e80398e681308407136229b33d8e700005c0392e806c0723532f383a08529029b33d8e60008e31fc2e82fd2da03905081d05c0648e406c07235323c2f31d983423d0858dd2568d02028e500081380f08407100d36229b33d8e40001fc2e88282fd88d3481cb30c00f81e80f8082da11c32c2e704c0508df8e18e21223440322c083a2011083492332372353248e3,
0x22a22b8f00008ee8131fc2e82da0148e308436207129b33d3512dc26781407b80b32b22f2e120f2d12fd1552d02110172151cd2160971828ef0001fc2e82da0148eb8e32fd2e906c07229c0270258ec23a32923c23d2562028ed0840852932c72940520510091462990828ee00027107206c2e82da01429b33d2902c683a2733531971980ed8ed00007206c2e82da01482832b03a3513562c711522f08404d1552c92a92d026826a0540168ce8390f20ca8ec0008e31fc2e88e50148e78e88ea,
0x35c2360242351062338f50001fc2e881e26700f01407206c2fd0840852932eb3291211ca02c2483172472ca2460522443538f40008f01fc2e82fd81d8e30398f106c23c23d2562020ea0720502d129c3298f20840852932940090cc2991dc18a1ee0820e61db2030a88f30002712e88f107206c29b33d29083a2733531411971980ed8f20008138e408407101436229b33d8f10008e31fc2e82fd2da0142d18ee81380b08407136229b2e533d2263512dc26781407b8ef0442c81540cd227179,
0x8fa07236233d1252640170881248fb0002df01001180800d8f88f72672702b02af8f926a27d01e29e2a00dd8fa0002df01001180825931629028d01733d07b1248f90002712df01001180800d3292a001e0e027d19719826a0d42908f80002712df01001180800d2bb29526827327c19719801c0e129e8f70001fc2e82ee2fd8e38eb8f003905081d24b8f106c07223c24c23d24d25620224e8f301400d00f81e0da2672e72d72b08f42af8f529529383a2613530e38f60008088283290d111b,
0x1e518b0a504b0a014c17305c9000008f62df0102c026825906d30601180800d2e02602da8282d62cf2dc2d005c0642678340650428140cc11116b8050730150970602008ff0008f62df0102e00112602e422220b80800d8282fd30422320e2242552022712258fb8fc2c029e27333d1f41973628fd07328f0d01ef1f318b0d30ca2bd2700d62d98fe0001982a00e18fd0002712df01001180800d82825901e01c0170e027d2a119726a29033d12408809219819a0b98fc0002df01001180800d,
0x8fe3062df01001180800d2e02602da8289039052cf2a405c9060008f62592df8280102da2e001126080800d8fe3062c026a27d01d90390409206d9029009050003321fe1f81b81b606683405c00a1e22bd8230cb2ac9040008f62df0110102c026a27d01d2598fe06d3062e02602da8288ff0670689029000920731b81b63628148340019030008f62df0102c02598fe06d30601180800d2e02602da8282fd9013372d318609f9020000680671650b60a92d32d51730ca05c1f7901000068189,
0x5d0550721732833628140bd07b07931e90c0008f62df01001180800d2e02602da82825908407708683d2c026a27d01d83e26728c08390a2d62cf2d00648341e40cc90b00083e0670681f81fe1b61b81e40cb8340cf2d590a0002bd2dc00a0670681b61b883483e0002590860772df01001180800d2da82801e01c01727d26926a28d2672dc27c0670680021b28042ff83d0008f62df01001180800d8282598fe30606d90601e01c01727d2a126a29028d2672bd27c0040032953119070008f6,
0x90703d2dc2672e02602a32d603b3053098282fd2c02d026826a27d01d90e05f34705628633c06a9100ca17a8390be0723629110001c01740b691000033709e16e90f0008f62df01001180800d90b29e2c026a27d02201d2da90703d03b2e026030582890d2b733c1a682f1c01c433790e0008f62df0102e00112602da90b90703d2d680800d29e2c026a27d0222dc82501d03b82800a0cc90c1a41c482f90d0008f62df01001180800d2da90b90703d2dc2672e02602a33053092fd259059332,
0x1110152bf0cd1d21d10b30a71739160002dc2672be0912a50938082a30770868142ba07428c2690091f88341131100150182bf2b70cd06920091500080800d2dc2678282be0912a509327d0098349130572a307781407412701501711391400080800d2dc27d0092672be09311128501532912806d0748149130008f62df2e00100112592fd2da80826000d90b90730903d2d62dc2a326791101e01727d26a29028d2ea07b23e1242bf23f0cd2411792429120008f62df01001180800d2da90b,
0x1fc30c03a0912c792000091291b8de91991a0111fc05084088d0758f191f00000e01182800d81e80f2e707507407630834412203291d06d23623523310810610304284000081e2670112ca29905234591d00091b2fd23c24c23d24d2562022d724e0da91c0002df2e81fc91b0009128de9198089172dd2d600d2ed91a00091283f1fc2e830c0758f19190002df01083f0009128de8082be0919162e82e93482389170009122be0930918088de1fc2a52df05c06482800d2dc91401e01d915057,
0x4310810606506080526800327792600091b9129208de91f9190678410681fc25909332029a01127d80800d09182815225c05c92406d2ba11f2670030862bd28e15000100405728592500091b9129208de91991f0678411fc01180800d2590918282a10680933202e020b2fd30420e2552022710df0de1999240008282e923892188d34800f80f80811c0740761220323409222992bc06d02c14431a84100082812203234888d26934536604f04215b9220000758f192100091291b2da83f919,
0x227c80201c0601a792a00091b9129208de91f9190678411fc2592691f80862f192806809332001180800d0918282fd1521e525c1502a105724a01901a34d2b712800900525428e2532ec0c62491631620b60a22ae92900091b9129208de91991f0678411fc01180800d25909309106882892626926a1f808692715225c2a101c1a70f083426700200128e92800004b0431a380426700227c80201c0601a792700091b9129208de91f9190678410681fc25909332001182827d29a01e92504b,
0x918282fd27c01901a92d2b71f906a08d92406d14c28c1e030b05c0bc3271d109630092e00091b9129208de91991f0678411fc01180800d27c01a2590918282bd04304b06800692c8053600571fd8160c928e1e408d92d00000a92091f04b91291b8de9190678411fc2590930682fd05a0601a70080f62de20420792b1651730ce0a81d292c00091b9129208de91f9190678411fc2590bb0c91e025d20892b00091b9129208de91991f0678411fc01180800d06826926a92904b043803804267,
0x2a101a11e27706d0772673142bd0f121f0042e328e93200091b9129208de91f9190678410681fc25909332001192823492a27d29a9301e525c92406d28c2e70bc2331e093100091b9129208de91f9190678410681fc25909332029a01127d80800d0912e42222e020b8282fd04b0438422bd92e00300728c27a06d07701530422392412420e22408d0182551f91e42020c92251ed26f93000026700b80384200092091f04304b91b9128de9190678411fc01127d01e06825909332029a80800d,
0x93301d93193415234205c92406d8142672de2bd93520620411f08615036205700100428593600091b9129208de91f9190678411fc93301d93125906893434292406d81401180800d0918282a10931e515201e1e01480bc0422bf10801a93500091b9129208de91f9190678411fc93301d93125906804b04333914808d06d92493400091b9129208de91f9190678410681fc25909332001180800d09182827d12726926a01501793208d3421e404b0438038042670c82bd1cf0c99330008282fd,
0x9f09718193c00004b0492a52db0910840890902a32f804633993b00091b1fc01101093682825b93904b04930a05c0643522a411f08a93a00091b1fc01001180800d9368281e593825f2d609f09718193900015309008c11f1a92a101c27726800a36308615036105705300428593800091b1fc01001180800d9368282fd2672e72c12dc23304a03804b2341531e509015211f08608a1500531e20a909516518218109a93700091b8289129208de91f9190670688411fc01125980809109300d,
0x2db0cb0650452d32d43270b09450003060901459440001fc91b0110101f826927d01e1b81fe80800d8281b60421df8440cb2d52d30969430002c383e84400004b0492db0921f81fe82f94100091b1fc01001180800d93693c93f04b04930a05c2a408a1f81fe82f94000093793c93a91b1fc01001125b80800d9368282fd1e593d2dd04a15309008c2d32a101a1fa84308a2ad0a90951651df0b104216693f0001f81fe0ce84300009f09718193d00091b1fc01193693b1e515209015304a2d6,
0x1c26831b94b00014a15103e84500091b1fc01001180800d2c12679368281fd1f79480fe26800a36381508c94900091b2eb0c22441e294800091b1fc01001180800d9409460922c108b29f0159412b500b2db04510e26782808e2a136301c26800731b0f01fd1f72cf01804a1a60090c90fd1e408f94700091b1fc01001180800d9368281f81fe26982f27d04a03801e9441b694535a31b1b826808e09336394600091b8289361fc01001180800d1f81fe82f04a0389441b62fd94305c0932c1,
0x94e0820fd0ff2eb9482441e315106494f00091b8282a31e104a8451e41fd0a594e00091b01001180800d2c126729f9362fd30609030422332981520e2240092550fd2020822250d71941931950b794d00091b1fc2e40119409460922db0372222e020b01080800d08b29f0150452c12679419362fd10e94b30609030422332981520e22400925527d0fd2020220822252a327004a2d782594c00091b1fc0119409460922db03701080800d08b29f24593682894794906582b04a84508c2a1363,
0x1502081510e08c8462a136380401c24a2ec2772490191a80070fe08f9542cf15804095500091b1fc0102fd06505c30d1e234f95400091b1fc01001180800d2e42e093682894094194609208b2c12db29f26703701524520b22294c94d94f08c2a136301c26827701984684795208f9491fb06595300026791b1fc01001180800d8280fd0ff0079481a82d393d0cc1759520002690091a684700006404a2cf8460001fc91b0112db0372e020b2e422294d01080800d29f2450452c1267815009,
0x93b2a405c95b0009551fc95301d91b01001180800d8289590172a00933421532a108f01a11d95a0009551fc95301d91b01001180800d93682895684508c2a101c2a009308f12795900095595391b1fc01001180893601502095793b95695800030591b1fc01001180800d9368282fd84505c08c1e22a134f01c1653102d318609e95700091b1fc01101095301d27d26980800d82893c2cf11809204080795600091b1fc01101095301d27d26a26980800d9368282c12db29f267009037045049,
0x929296100091b1fc01001180800d93695301d27d26995e08909095f2dc26700980181509208693c2a384505896000093695e0900891fc30691b2e42e004a03804b94420b22226694d95f00091b1fc01101095301d27d26a26980800d93682895d08708a2a180136501c2672e70022dc2c323336403823408f11d95e00091b1fc01101095301d27d26980800d95595c04604a2dc2a326708680195d00095391b1fc01001180895b30a04504995a01502010e95c00091b1fc01193695895a04b,
0x452ec1491e12490409661e304203e32830d0a196800000927d01d0cc1651a70cb9670000a50a41651752d40b696600004b03804a91b1fc01001180800d8282fd1531e407b07a2c12db8152a13630450cc2522f00c52d325115d0a596500001001180800d2fd30609096304a03804b2f43142662a236321f2e396400009008930601001180800d2fd2dc2a49622a30779612db8150370091db27d82f01d1f896300005304504693b2db15307b96200001001180800d0770822db29f815037329,
0x1180800d9368289609649692d62dc2a525b96a2db0450492a30788150090cc27d1e418301e84609731b1e526807a36396b0002a58282fd06d0773142a30532a408708a2a11db21f82f2e336596a00091b9361fc96096401001180800d2e42e08282fd03804b20b22296508c0782a101c96807b06d2621e531430422321f20e2242e32553612022ea33d2712250de23e0d71f12401ea0ab24109713a24296900003891b1fc01001180800d93696096482896508c2a124a07804b04a2fd2db363,
0x1180800d2dc2d68340420cc16b17309709418b96f00096d91b1fc01001180800d2dc2d696b9360753060890900842a30450462661e42f80cc80d96e00091b1fc01001180800d2dc2d696b2e42e09362fd2db03720b22296c07530608909082b30422329f20e2243292552942020cc2712251e41ee1f22700e90ef0d52d996d00091b1fc0112db04904503701080800d2dc2d696b9362fd2a506582b0761e50b60970cd1661fa0ab01501716329f11304708708a03e19230096c00091b1fc010,
0x890900842a42a305a0461151e482501c0b309e0ad01929e13102297500096d2d691b1fc01001180800d8282fd96e2a59720470468460662a330a0770860499730931e50b61661630ab9740002dc2672d001e27d26926a10097300096e2a596d2d696b91b1fc01001180800d2fd9700450490652a32620868481e507682982a9720000b609f1661651870b18480002a591b1fc01001180800d93682830a05c2a411108708a0730152a101c96f2d007412701d1fe1f882f9700002a591b1fc010,
0x9362fd9782c12db04597a30608909030422329f1e420e2243292552942020cc2252d727097b00091b1fc01001180800d2c12678282fd1521fd1f707607396629f1e101524594884901d1b608229226a0090fe29407897a00027d11826900904080484900091b1fc0110109368289761521fd1f707b0730921b601d27d26926a0761009772672de2952040c211d31808397800010026729529100497700030609026697600096b91b1fc01001180800d9368282d62dc96d97425b0372cf30a075,
0x98084b08c2a101c98298427d29698301d2680731a71fa00b98500026926a1a71fb01d0761279840002922962680071fb1fa0769830008080150740831fb29e26a02027d0221a61a800b98200015307315129424f2ef84b00030608909032929498000091b2fd1fc01101080800d84a2c100997d27d97c01e97f0001651750b60b42d484a0002c18282fd0cc2d39660b115f97d0001fc93691b2fd0753060901de1fb1e40cf97c00097503820691b1fc2e42222e020b04b04a96b01001180800d,
0x3896b91b1fc01001180800d9362fd98904505330a80d2b30403222f701d32308a0922a01e50740c41b026926a1a798a0009361fc97691b01001180800d8282fd2629882a00931e51500868482d32d284c0a916598900091b1fc01001180800d9368282fd08a0731e58482d384c1650a90b413b9880000a50b115f84c00097b97504b03804a96b91b1fc01001180800d9368282fd2db04506584a97f98529f08908a0731531e51500788482d39660b115f98600001001180800d2c1828015250,
0x1c84d27d01d3238238441fe1f82670cb0fd2ac08399200026a0092c384d00009207698d01e27d26926a1b299000098697b97504b04a96b91b1fc01101083498e15309298d1b101e26927d98f00097b97504a8349361fc03804b98697696b91b01001180800d82808c2a101c98a01598c04598d1e51501fa08608384312701d98e0000760921fb1b826a01d27d98d00083491b1fc0110102fd30a80d05c32228598b0760921fb32326a01d27d98c0001e51fa0c498b00097b97504a83498604b,
0x1180800d93697682815308c2a12521e52fd06504235a05c99308a0861e20a60950a916c2fe2512f01010060c928e2d30cc9970001fc91b01001180800d93697682815308c2a101c1e59959942bd2c300a9960008282fd1fb2010cf0980d090116b33b9950001fc91b01001180800d93697682815308c2a101c1e52fd06535a05c99308a0862a01e20150951fa2fe0cd2fa2d39940001fe8430a90b41fa1be01599300091b1fc01001180800d93682807607b07309299035a05c1511e208c2a1,
0x8c2a101c99c01d27d26a00900584d07412701a11d27707800228e99d00097503891b1fc01001180800d93604a04b98697682896b97b98f99215308c2a124a01c1e599a15004599b05399326926a00900508a1a728e1e20422ec0a60950a924916c99c00091b8289361fc9769921e501001180800d15308c2a199a24a01c2fd99607499784e31b99805c2bd00628e2ec99324908a30d1e20a999b00007708611f84301a1fa99a00026800a10184e0002671a727700b01a1fa99800091b1fc010,
0x151e417327d96f30501d2d082308f84e2770191c385018b1890b007715f0ff0550c22839a30008288232fd0b60cd0a61d01aa15d0c205528385000091b1fc01001180800d9368281531e509008c1522a101c84f9a02d60cc0970cd16b1fa04203e0151139a100091b1fc01001180800d93615309015282808c2a101c99e25b1e506735a2b699584e3209a00002dc2bd06700a35a2b684f00026a00931b2dc06799e00091b1fc01001180800d93682896b97504a03804b97b98697698f992153,
0x2dc2d60cd1fa01701509715225b8282fd04684606615010f2821132e103e20f16a2122162132149a600099d91b1fc01001180800d9368289a42c12db00903706927d1e59a101e04a2d60cd1fa01529f0870892a58460662b682b26884e3630749a500099d91b1fc01001180800d8289a304604a2a32d62dc0770842670092a584627d06630a01e2d00692b61e500a93d0ff0749a400099d91b1fc01001180800d9368282fd9a104b04904805e2d62dc30a1172a41110cc26700901c08708908a,
0x2a411126701c08908a8463052b728501932927706d26a11f27d01d9aa0009a599d91b1fc01001180800d9369a808909033215330a04603715008429f9809a90001e599d91b1fc01001180800d9368282fd15225b9a706706104a30a35a15305908c1502a108301c1442b610f26826a29627d28808601d0d015f22b8232293282283592262e59a80001521e59a599d91b1fc01001180800d2d62dc09f0970cd1fa0150179a615383411305403e1503000781869a700091b1fc0100118081e500d,
0x9aa99d91b1fc01001180800d9368282fd33205d06730508708a0732d62dc2a52a126701c9ac2db3630590652682a311011327702001982507893d80117582f84c1d09ad00091b1fc01001180800d2dc2d69ab9aa07b09393d2d01758340cc9ac0009aa99d91b1fc01001180800d93682804b04904805e2d62dc30a2db1172a426707b09309201c0890732d02a584680104283426982f1df0cc27d17301d0941d09ab00099d91b1fc01001180800d9368289a59a904b04904805e2dc30a2db117,
0x2c19ae29f0153259b20612d60cd1751c20b39b30009ab9ad91b1fc01099d30a05901180800d9ae29f01510e3252c10379aa8282fd11901e0228520cd2d32d42ad8510b509d09515f2d50650769b01819b20001751721640a385200091b1fc01001180800d8281fd1f78511e10781f91e40c99b00002c10a50a41752d40cd85100091b1fc01001180800d2c126730a0379ab9aa99d93682808708a0732a136301c24a2682ec31b2772492cf01a06132511815800b01d80131c96508f9ae0009ab,
0x9aa91b1fc01001180800d8289b904a8462a525b35a85582b07608e3632a126801c31b9bb00007b0930929738550009ab9aa99d91b1fc01001180800d9368289ad30a0599b307b0930929b49b59b70ab0980b50b11e408c2a101c8542b50152a007393d18413b0a99b90000d02c326700b10085400091b01001180800d9368288531880a90b62ad2d508701c2a19b700009f09d09c2d513d01c85300091b8282d318609f9b500017517209a0a51869b40009ad9ab99d91b1fc01001180800d,
0x9c000091b2fd18a1f20a10ee1f09bf0000849360900891fc3069bd91b2fd2621e11e009a18a17f0a19be00091b1fc2e42e09368282fd99d9aa9bb30608909033230a03705920b22230422320e2242552022259bc2f207b0930920842a31e106104a1e40a50a309a1bf1eb01e01d0d81209bd00091b2fd1fc9bb3062e499d93608933230a0372222232242e020b30420e2552022250590909ab01001180800d2c129f2700159803292d72b032510e0cc0090dd0cd18a2922af1720a108217f9bc,
0x82809f09d13d2ac01c0a02a029e1c00209c70009bd1501e12f885635d35f18a0ba0a016e9c60000910849360901fc30691b2e42e02fd20b2222f230422320e2242552022259c10929c415030106a9c500091b1fc01001180800d0599c31e41ee0e42af2700e72dc9c40009bd91b2fd8562ac17a8cd09e0b11719c30000a509a16e85600091b2fd1fc3062e020b30420e2552022712f20910849360900899bd2f906a9be0591db9760569bf9c00a20a509a16f9c100091b2fd2ac17a0b60b1174,
0x34e28e2689cd0003091fc30a91b01001125b1520699c38281fd80800d9362fd9c818c08708a31e2641b617f0a00a40200b613b9cc0001fc30a9bd91b0110109362fd3060890900840919c525b9c807b0921e09ca18a17f0a11e10599c934c06a9cb0009bd85609e2ac9ca0001fc30a05991b2fd1e418a17f0569c70a10a82ac1770ac9c900091b1fc01001125b30a9bd80800d9c60599c31e418a18c0560959c716e1680a00a72f80362ac1702dc0c70cd2889c80000a90a691b01001180800d,
0x9d407b09314c30b35a1419d50008579d31401520579d40009d104326735d9d30002a52a30578570002dc2bd26f2b11960e89d10009cb1fc30a9bd91b01001180800d93682830925b14c2cf1fd1f707b07703615235d06906a2679cd9ce08708d9cf8560a018a9d000091b2fd2ac8cd17909709f1699cf0001fc30a91b01001180800d8282fd2a101c34e26826a0ca28e27d0be01d8cd1c59ce0009bd91b1fc01001180800d82825b2cf03635d2671f71fd30930a9362fd9cc08c2a131e01c0be,
0x1a9d82800402d685597309f09e1e518b1d706908f3270ff0ca9d90001fc91b0110109cb9bd9d707714c80800d82893603e14b0872a101c31b26a27d01d35a30a30b1e00869d02fd2672dc2bd04304033b0bc1e51721640930a22011d00ca9d80009cb1fc30a9bd91b01001180800d9368288579d506d14c30b9d604304003e15014b0870732a101c31b26826a36128031f9d70009bd35d35b31f9d600091b1fc2e49d02222e020b9cb30a9bd01001180800d8282fd30422320e224255202225,
0x3279df1682fe16a09a9e000009809618b9df00091b1fc01001180800d2672dc9db9da0689bd9dd00100236005a0601522621e50651e09b509d0bb3001760959de00083480d15206a9dd00026700200a27c2c301c8580009da0680679bd07b09334c14c1488349929db0009bd1fc91b2fd30a9cb9d09d707714c1e030b35a9d935d35b0ba16a15f09809617218b06909334c9da0009cb9bd9d707714c35a1fc30a30b1e00869d091b01001180800d9368282fd03e14b0872a101c31b10726a019,
0x9ea00016b17309409518b9e90008592a596f05c9e80009da8599e59e49e70000680642a585900091b1fc01001180800d8559db9e50009e29e19da3059bd9e30672d62a30771e009f09e18b16b1730949e40009bd91b1fc01001180800d2fd8039e032782f2d69df16516909e9e30009da3059bd91b8282fd05d05c05a14c1fd81606d84c14113f1e408d9e20009da3059bd91b1fc01001180800d8282fd2672dc0670689db9de9e005c05a14c1fd81606d84c14113f1e408d9e10009bd91b2fd,
0x82f9f10009ee0429da05c1fc91b01001180800d9bd9ef8593052fd0670433272621e59df9b52fe84c9f000007b09314c04234c8550679ef0009da9bd9e19ed07b9db14c80905c0732a49ee0009e79e19da8593059bd91b1fc0110109368282fd9dd9e806780326927d01d9ec14c1fd1f71528161b606d3000940c906008a17c13f08c9ed0001fc01e9e80678599dd9bd91b01001180800d82805c0659e99eb2d39ea09e1689ec0008080c93102bd0228421121aa0159eb00091b8282d318b097,
0x1ae9670559f80000a00a516085b0009bd91b2fd0b609f1e016d06d0a617e9f60001e51fa0cd9f500091b8281fc01001180800d85a0429da05c8593059362fd0670433221e51530a60950a908c2fe1660b10ae9b519219106d08a3201439f40002cf15204385a0009da9bd91b1fc01001180800d8289ee9ef9f12cf1520439f20001fc91b01001180800d9bd9da9ee9ef8593059368282fd05c0429f02d62dc2a32a42670770860871f61e02a109e09f0191739b418b0a015f0b01c30691af165,
0x80800d9368282fd14c2cf1fd06d0770679cf0a085685b1e416b05a08c09715a2ad08a9fb0009f89f291b1fc2e49da3052222e020b9bd01001180800d8282fd1e518b9f914c2cf1f706d30422320e2242552021ef2250e826f2b19fa0008599bd91b1fc01001180800d82805c0579e980d0c92bd0cc0092dd27d06701e9eb9f90009f29da8593059bd91b1fc01001180800d9368282fd85a05c0420579f42d62dc2a426708708a2a101c2d09f618b85b1890771e01f609e0191e42b708f00984e,
0x9fd09091b1fc01001180800da002dc2d69da08985c05a3060919fe8281153329bd01c2a008429e0201060198258392fd9c53148d521f8562e318a8050a02f8910a0100091b1fc0100119da9fd3069360890900919fe33208403d0689441e40929c3a000002a415106885c00025b05c2f39fe0009da9bd91b1fc01001180800d9fc07b9ef14c1489db05c0732a49fd0009f29da8599bd91b1fc01001180800d8289f89fb05c9f99e92d39ea09e1689fc0009fa9f89da8593059bd91b1fc010011,
0x192a2a050009bd91b1fc01001180800d9368289da9fd3060890900840913329fe85c05aa0011501c29e2a0020839a039ca0b116ea04000a0191b1fc01001180800d9fd0919360899da09085c05a3069fe828a0011501c2a008429e0202d02dc2673329bd2fd18a21e21d21a2182e2a0203f06a80580326882f0fe1c007b0a09cfa030009369fd08909018a91b1fc01001180800d0919da85c05a3069fe828a0011501c2a001508429e0202dc2d63329bd2fd9f59100920a017f8d4a02000936,
0x80800da042c12672db9bd9368281e316e08909e09b29f2dd2d413c09d01c1742d504306a35d1fb03d0cf980a0a00091b1fc01001180800da042c12679bd8280b1a0809e2dd2d501e01727d26926a8030f82ffa090000af0b1a0491b1fc01001180800d936828a070870892a11f701c0c93101322c2018a080009bd1e00b191b1fc01001180800da042c12678282fd29f17d0150941682f8a060cca052941a20c2a070002dd2d504001e118a0600091b1fc01001180800da042c10cc9f52c207a,
0x150a00a713902227d13e0c7a10000a0b1e491b1fc01001180800da042c12672db9bd9362fd853a0ca0e06a06920101e27d26926a0f8a0f00091b2fd17aa0b18c1e41fc01001180800da042c12672db9bd936828172059056a0d29f17d0150a71391181c20200220682c20093470c229208217f1f882fa0e000267089073859815280009a0d0002c12670a009917d1d40870892a28590192b2a0c00091b1fc011a042db9bd01080800d856a0a0b1a08a09853059069172a0b00091b1fc010011,
0x2a21d4106019a160000892cf2fb06285aa0da150009bda1216ea0b1e491b1fc011a042db01080800d2c18282fd29f18aa110150940a916817fa132d4a060b0a140000a69bd16e0a091b1fc010011808a0400d29f0151e02c18282fd9f50cd07a1a51780c2082294292009a13000a0b1e491b1fc011a042db01080800d2c19bd936a101e3089a1117409f09d2d4a1200026706a0692f88032fb2692d027d01ea11000a0b91b1fc01001180800da042c1a0f0960b01832d41d409f18c07329f18a,
0x1da2dd036a1c00015106903f35d80314a269075074305292329a1b000a1691b1fc01001180800da042c1a17a181e585d2d62a50cc075815a1a0002fb04385d0002c12fd07608e3638152a22e30cc21f2dd3142fb036a1800091b1fc01001180800da042c12672db9bd82818c18a07608e3638151832a226800909401c27d17401d06a0691c02811a706882fa1700091b1fc011a042db01080800d2c19bd936828a0b1e4a121e016ea1529f18aa11a140150a00a718ca0e17213907a0b0059020,
0x2c19bd828a16a1ca1ea2018a0951830750762cf85a2fba210002c1828a1885e8150752cf85a2fba200002670cc0092dd06806228085e000a0491b1fc01001180800d29f2c12672db9bd2fd1e4a1b15307608e36314a8152a22e30cc21f2dd314036a1e00091b1fc01001180800da042c12679bd936828087089a152a21fd1f71e401c0c93102c201902227727d26aa1d000a1691b1fc01001180800da042c12672db9bd2fd29f015a1a1511e4a1b1741e50af07608e1c236314a81505a0c50cc,
0x28004086000091b1fc01001180800da042c12679bd936a2285fa2415105c03e35da2500091b2fd1fc011a042dba2205706501025b9369bd85f1e484c80800d2c18280870892a22d301c8250cc09e0ad0b30198151301320730229df153110265a240000112db06501025b80800d2c126725f06482b35d28103e26826a2a408729636307485f00091b1fc01001180800da042c12679bd828a1d29fa213093062452cf1fd1f79482940090c91e4859062280a22000a1d91b1fc01001180800da04,
0x1fc01d91b010011808a0400d29f015936a2508c2a201c2c117509f0b60cd1332b50193321c4a2a0001fc01da259360909bda2814c07891b8281f71fd010011808a0400d29f01508c2a201c2db2c18560b13100c91e12ac0220591a600b0cb1a81c506aa290001fca0491b01001180800d936a2508c2a201c0902c12672db9bd8282fd25b06505786033205c3271e214b0781e185b0a12d31650ad0aa19108f1fb26a27da2720226e0dc0db19ba280002710de0df19ea2700035d28103e26a2a4,
0x1180800d936a2508c2a201c2c1267a28a2da2c26a2770190c70092698280901f71fd2cf9bd14c29f0152db0a00a40be18f27908f0201fb30f84706a3190599b0a2e000a259360909bd14c07891b8281fda041fc01001180800d2d42ac0a4a2d00091b1fc01101027da29936a25090828a281fd80800d2cfa042c12679bd2fda2b09616b25e0400360b6280165332a2c0001fc01d91b01001180800d828936a25090a282cfa0408c2a201c2c12672db9bda2a06a0690431c58030cba2b000a29,
0x9b409fa330001fca0491b01001180800d936a2508c2a201c0902c12672db9bd26926a00927701901aa3106505731b0f80690671a82d62a30cd0789b4a32000a0491b1fc01001180800d936a2508c2a201c2c126726a27701a0190090902db9bd82814c2cf8610590699b01a8a3100026a2692678478030f801d2ff8610001fca0491b01001180800d936a2508c2a201c0902c12672db9bd82829f015a2814c2cf078a2da2c26926a277019a2e1e10598478030f801d2ffa2f000a0491b1fc010,
0xa3a00083f30c8630002608082e034886200093691b8282fd1fc01001180800d9bda042c1267a2509008c2a2a3685985f35d2b22cfa2d04304003601a2b52800cd0c7164a37000936a2509091b1fc011a042db010828a2f08aa3227d01da351b6059a34a360001fc91b011010a3227d01d936a2f08aa25090a042db80800d2c18282fd25b065057a341f81fe0cb2d42d30a40b015fa35000a3291b1fc01001180800da042c12672db9bd069a33067061280a34000936a250909bd2d62a30781e0,
0xa3e10504e04f0560621063452cc0fa0340240760be1351c715f098a3f00086386201188d81e26730804704a2aa2ca07a052051345a3e00091ba3786386201188d81e2e700e348343308a3c06d236321235a3b233a3d00026991ba3786386201188d81e2673483088281f71fda3aa3b04704a2aa2ca07a052051345a3c00026a91ba3786386201188d81e26734800e8281f71fd10504e04f0560621063452cc0fa0340240760be1351c7097a3b00091b81e26793602b02c3670c90021cc29808c,
0x81e2d729c3540250cc3572761cc016022110a450002fd04f0522872860392e331421f865000a3791b82886386201100e30888d34881e3432e7a3f864a4207b06d122236032235106233a43000a37a3f86491b86386201188d81e26700e3483433088281f71fd9362fda401061b604704604a08a2aa2ca2930790520c284c18aa4200005105004e28786400026733e03400312229807aa4000091ba372ee86386201100e34834324b2e923a88d81e2673088281f71fd2fd26926aa3d91c06da3a,
0x27b2db0160912d08680002b42b200e867000936a43070089a3791b82804704604aa4800f00e1152dd2dc865019a4903903a30a2b429c025a4a00093609007091ba372e923823a2611cc3540cca49000a3786493607008991b828232866a4611611533e02b81e11426700304f0fb0f9261004293a4800032b03903a35622f23023186600091ba379360708650892fd31426121f2e3a450fb2930f9004a4600091b2fd936070a372ee2e923824b24c24d23a23c23d25620224e261090089267270,
0x81e29c0272b206805f115a520008288641062e908986823823aa5001400d81e33e02b8080031050f202404f05635c301004293a5100008929c33a02029329b084a5000091ba372e923800f00ea4e33027c331268a4f00091ba372e923823a93600f33a08929c2d100e2fd0702ee24b24c24d23c23d25620224e8640902702b0a4d0842db3542a229205285e0821461db08e0b618ca4e0002af29b0dda4d00086482832b03903a35130a28735604f22f00d2dc29c26728126886702502710600e,
0x29c2700092b0354a4d084a56000936a4309007008991ba372ee2e92fda4a86823823a24b23c24c23d24d25620224ea52a5400f0190d801a2d11cc12309e0ad0b31eb2f507b2dc35485ea55000a5291b2fd936a43070a372ee2e9089a4a86823824b24c24d23a23c23d25620224e864090828106a53a5001491c02b33f10531204f0561cca4602904c107a5400008982826727081e1a22b029c027a4d27635708401635427700aa5300091ba372e9a43936089a4a868238864828a4f106a51267,
0xa43089a5526aa5b32b03903a35186630a35622f00d29c2dc267a5c00e2b402511504d047281a5d0002dc2672322b228102504d115a5c000a55936a4307091ba372ee2e92fd23823a24b23c24c23d24d25620224ea5a267a5681ea5b00091b936a43a55a372e923823a2fd07023c23d2562ee24b24c24d20224ea5727132126a090089a5801400d91c0da3413128082b01cc1f20d90e2a590840912af2912950d1a5a0002ca2d80eba5900008933a331293a5800026a00fa56330331a57000089,
0x86432734981e2672ee24b23a936a61070090301a6091c2f311b09e09f07518c81507a002298a6200091b2fda372e9a5d064a5e238a5f00f82800d01435803e05806686432734923781e2e78081cb11c0b109632412d1c723502c23333f1072a9344076a61000070301329293a6000091ba372e9a5d064a5e23823a0660589362fd88d2d133a08907009030129c23c29335423d0090cc25686429218a1ee0d22b0a4d08217f0cb0b20a11f80270201bda5f00003a035356a5e000a3793691b828,
0x91ba5f01400d808a5d066064a6326a2b603335803e81e26700fa372e9a5e2380588282fd1cb11c34407b07a2980032b531d2f82ca0760511c7327096a65000a5d06606491ba5f014a6326a2b600d35803e808a372e9a5e2389368282fd0891cb34407334b1c7161096a64000a5d06491ba5f01400d35803e81e2e780800fa372e9a5e2380660589368282fd864327349237a620891cb11c0963241c7235073233344107a6300091ba372e9a5d064a5e238a5f00f82800d2fd01435803e058066,
0x25620224e8280751de0b1a6912f00d0d70d829c19c015098137a6a00091b2fd936070a660901dc0751de0b1a6709ea372ee2e923824b24c24d23a23c23d25620224e35282834900ea570d8a6800f80886419d05329c02502726f35e1c01a42680cba58a69000075936070a6791b2fda660901dca372e923823a3011418f43543300cca6800091ba372ee2e923824b23a2d191ca67000a3793691ba5d058064066a5ea5f01400d35803ea6326a338005a64a650700903012f3815075a66000a64,
0x24516124403f2eb1672930a506d07707b179a6e00091ba372e9238a669362fd0700901dca67a6aa6c01400d00f11a31202ca6d00091b2fd936070a660901dca670ada6a352a372e923829ca6b8101c703f09714716404e0401452dc0920cc815a6c00091b2fd936070a660901dca670ada6aa372ee2e923824b24c24d23a23c23d25620224e3528280d70151ea09713784c0a50940541351ec17b1450dd082194a6b00091b2fd936070a660901dca6709ea372ee2e923824b24c24d23a23c23d,
0x3083488281cba662fd85b8690a709425a12e024a710782ac09e09f1891670763402a9a7200091ba37a6d8638622e92388281cb2fda668690a734885b09412e02488d81e267308a6f06d2930c21f7a6e15705105784c1650c30a936615e18c2f8076a710001611600b186900091ba372e923886386230888d2ee24b23aa668282fd23c24c23d24d25620224e0da2b12b026f0b81f72af0e5078142a6f00091ba372e9238a6d88d81e2678638623083488281cba662fd34b8101c71ca2ad097096,
0xfe09e075181a78000a3704d83a05204f91b2e923823aa669362fda7600d3482d1a580700901dc0ad0cc1622cb0a608407b179a7700086aa3704d83a04f91b2e923823aa669362fd12ca7588d2d1a580700908251dc01809e12aa7600012c8282fd01400f81e25a8082e723702432423523310510602c05412d15d302a7500005c35a86a00091ba372e9238828a6d86388d1cb34886230881e267a6f06d2932e2a722192181ca0c21f703e05c358a73000a6e91ba372e9238a6d88d00f863862,
0x2fd86aa7d1fd07009023ca671dc23d09e0ad25612f16220200e0aa2710ec2db1f4091a7e00021991ba372e9238a669362fda7a1ca2ad2182e2a7ba7c0700901dc0b18172932940cca7d00091ba372e923888da6f81e06d267293a7c0002ada3793691b18509e18a090863862308a7b000a37a7383a91b2e923823a9368280a0094a77a781c7a7900f81e11c11b267070075329295a7a00088d33aa580752670fea79000a37a7383a91b2e923823aa669362fd00d3482d133aa580700902671dc,
0x5c05d05a15a86b00086386230888d81e00f8282cb8150520510733453441b3a40108049a8200091b2fda66a372e9238828936a7f0891cb85b88d81e2670872980022f086386230834808a0781c92ac024126252251a8086909434b25a07309f189a8100029826804f0528341592851f708f004291a8000091ba372e9238a66936828a7304f05283aa7e35286388d862a6f81e30806d267a7c15715608c07808f2982910020048341f7a7f000a37a7304d05204f91b2e923823aa66936828,
0xa8800091b936a37a66a8532b03903a35135630a22f00d3482d12dc08909082586c00e0182db29b08486d00003903a30a32b35622f00d29c348a5e866351828232a5c86826a86c00091ba372ee2e99368282fd23823a24ba7f08708908a86388d86281e308267a8406d07b31423c24c12223d24d03225612620221f24e2e30da2972b126fa8500091ba372e9238936a7f08988d81e26786386234808a087a66298268003002a82a8186b35803f3342b504f05204d03203328815926908f31ca84,
0x2811504d28126826a00a86428710602782e2ce29d03f0842db2cb3632940320560750041102820160cd3131371350a0a8d0002dc2672321a22dd825a8b2db2ab2a804d05b28126a00a8642872941060560040240322820cd1371351380a5a8c000232084091a8928710526a016a5c2a0a8b00035122e32b03a03935622f00d2dc2dda5e8282fd30900e2db2b40840912f8a88018825a892872690090c71ab02702132e32da8a00004f0562a7a890002dc2dd2cd29d29e01901a016825118056,
0x31631507c825047355a9300026826a00a2862b705fa9200026700b0cd10026826a28605f2b71750cca9100022e82832b03903a351866a5e35622f00d2dd2dca8d2da2c70840912f8a8e0250282a001601711804e04fa892c986e34c23200e2b70cc00a1c61a50cd86f0002001fa0cd86e00000d2dc2dd82811504d2c91552d02a926826a05401601727b00e23234c2001fa0cda8e00035122e32b03a03935622f00d2dc2672dd86d32fa5e30923b2e92398668282fd07c090a8a2328671a2a8c,
0x8282fd3091a52b5a9700a1a805fa980ca3331d3a9a00016e1c109f87100007e08407c0902a61ab0590cb1fea9800007e09108431631597707c8250cb05f1fe2a6059a9700086d07e09186e07b22e82811801e01d12026781e08429e01801186f2fd30930aa911a5a9231631597707c0cb17f1d617e0aaa9600086d07e09122e26781e2dd86e07b82803510b01125785504111801e01d120037a93a950000150172a087000010b30a2dd86d07e09108486e85507b04111801e29e018a911a5a92,
0x10007c0900cb17e17f1800aa87600022e82826781e10b0112572dd26826a27d01e01d2d029e022874a9e1a500b0cd1f8a9f0370590f717206385617587500030a80505f2b71750cca9f00026822e82800a87387103780d805047a9e00006a06080587400022e2fd3090ca17a17d0a087300022e26781e2dd86d07e09186f8282fd3090352f825710b01186e85507b04111801e01da95a96871a9a00b0cd1001f826a0590f71720ca0a017d87200007e09122e26781e2dd86e07b12008429e018,
0x86d90f85607c31e87700026707e09122e2fd30928d]
private def mask5 : Nat := 0x3df3fd379d00e28084690c00a000000204808154c0001090404818604029010000600920000009032141e020321000090000906b32100b80d1640000000100018402398ee343bbf207aedf806ff51fca705ffff7ffff3bde8ebf19e8578f67ca0850c0050005000500000c90000000000000000000050195819904bc01350000014c10000000000501d90c900000000000000002800101dd81fd05300177000000208f108f1060000000000000000000000000000000000000000000e500000001b01020081400003b8102f7eb610005b900200e96100853010000602010000000010e00800000244100204000000080000e0600000028890000000000000000000000000000400000000200104000000000000464000040000190000956d5431196bf8040d47311dff7ab56d4e3019f37542ae7b205d200a806d173010000bdefabd20042000100011c0040000409011890400001800100000000400000043600000584000142000000080000003180000000000002180063180000002000000880000002000000fc0c56dea0620000000008000000000000040020000fffbcfc07fe600639ffff19fb6f5fff7fffffffffffdfd7bc71e95ff84424a400e0000
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
private theorem batch5 : Consequence (([] : List Cl) ++ out0 ++ out1 ++ out2 ++ out3 ++ out4 ++ out5) :=
  extend out5 mask5 555 ws5 batch4 (by decide +kernel)


private def out6 : List Cl := [
(0x20007020000000000000,0x100000000),
(0x2060000,0x100010000),
(0,0x108000000),
(0x80800020000,0x100000000),
(0,0x10100000000),
(0x18021000000000000,0x1020000000000000000),
(0x9001010900080000,0x48010000),
(0x100000000000000000000000000000000000001000000000000,0x80000000000000000000000000000000000000000000000000),
(0x408900480000,0x400a80000010040),
(0x80020000800000000,0x500000000000000),
(0x1001100000000,0x110010),
(0x2021000100008010,0x10000000000),
(0x420000900040000,0x8108010000000000),
(0x42000000c020040,0x40000000),
(0x8021000100000000,0x10200000000),
(0x88021000b00040000,0x8000000),
(0x80020000000000000,0x100000000000000),
(0x8020000208040004,0x9000840000000),
(0x880200002080c0004,0x5000800200000),
(0x98620920348180004,0x240000000000),
(0x100000009000000,0x220000000000),
(0x420000008000000,0x10100000),
(0x8420521148000000,0x8040000100010),
(0x100110010000000,0x208000000000000),
(0x99420100019088000,0x4030000000800),
(0x8420082000000000,0x10000000000),
(0x80000000048180000,0x10200000000000000000),
(0x88420100009000000,0x808b0000010000),
(0x10010000b00100000000,0xa000),
(0x90008000000900000000,0x208000000000000),
(0x80108210000000000000,0x20000000000000000000),
(0x400000000000800,0x50000000),
(64,0xc00000000000),
(0x80218400000000000000,0x102000000000000),
(0x1000100000009000100,0x20000000000000002000),
(4,0x80100000000),
(0x8211000100008000,0x110000),
(0x6108400800000004,0x80000000000),
(0x8000800080000000,0x80000000000000000),
(0x8200000082000000,0x80000400000000000),
(0x8204020400000000,0x10000000000),
(0x20080000600a00000000,0x200000000000000000),
(0x90040004,128),
(0x8000880000000000,0x2080),
(0x8440880000000800,0),
(0x140080000000000,0x220000000000),
(0,0x101000000000000),
(0x600820000008004,0x400000000000),
(0x600821000000004,0x1028000000000000),
(0x10000408100000000,0x18000000000000000000),
(0x100010001000000,0x20000000000000002000),
(0x202000000020,0x501000000000),
(0x10000000100100000000,0x80000c00000000000),
(0x20080000202a00000000,0x40000000000000000000),
(0x400040,0xc0000000),
(0x4000000040,0x810000000000),
(0x1c00080,0xa000),
(0x1040,0x402000000000),
(0x10000,0),
(0,0x10000000000000000),
(0,0x1000000),
(192,0x8008000000000000),
(0x80000109820c8000,0x8000040000000),
(0x88308800,256),
(0x10001c000000000,0x8008000000000000),
(0x100000000082100000,0x480000000000000000),
(0x24200000,272),
(0xac240020,256),
(0x100000184000000,0x200002042000100),
(0x2000200020000000,0x1000000000000000100),
(0x10c200421988580000,0x800),
(0x8200000000000004,0x2010000000000000),
(0x100411980100000,0x802000000000),
(0x104080000,0x8800800000000),
(0xd300710904200000,0x10000002000800),
(0x800840000008c000000,0x1000000000000000000),
(0x100010848000000,0x4000000),
(0x82100000,0x12000000000),
(0x900100000000,0x408000000000000),
(0x2000,0x810000000000),
(0x80000000c2100000,0x1000c000000),
(0x1000001c8180800,0x408010000000000),
(0x100000182100000,0x400000004000000),
(0x80400000014cc00000,0x80000000000000004),
(0x1004,0x480000000000),
(0x4000000042100000,0x20c0000000000000),
(0x6108000800001004,0x80000000000),
(0x10000000000000000000000100000000,0x8000000000000000000000000000000),
(0x900c000982000000,0x80004),
(0x80009004000088000000,0x40000000000000080000),
(0x8208c200000,0x10000000000),
(0x1804184000008000000,0),
(0x8000102100000,0x400000000000000),
(0x8000102080000,0x400000800000000),
(0x8000000080000,0x401000000000000),
(0x108000102080000,0x400000000000000),
(0x800000000000000000000000000000000000000000008011000900080010,0x80000000008000000),
(0x10000000000010,0x120000000000000),
(0x8001000100000000,0x80000400000008000),
(0xc019000940080000,0x100080000100000),
(0x8000102080000,0x404000000000000),
(0x8000102080000,0x400000040000000),
(0x903d000940080000,0x100000)]
private def ws6 : List Nat := [
0x5d16d87100080321536e31121686c23f10a35c01080400021501100d00f80280300032f35c01080200009739621536e31124e36986b39721686c23f10a35c01086d00004104234286c00039986a04104234286b00039921524e3692b939408609708b39636e23f10a39c39d08039586904e11302027e2fd2fc25b08101a33f36c86a00021524e3692b939439608b09708639939c39d08039536e10a23f2e32ed39e8010962fc29802037c1130620652888690002152e32ed17817a1760bc801,
0x21501008504034a24e34280536e39829300326226f02000129c28025139a0242630261d806724a0641a41e305d0a20db16d1640ca87600080580339621536e23f10a87387500003d86c8050003968048032b886d24e2b921536e2e32ed3940102432472b727f08109603f01328202087101b18525b24f25100b35126327407a0210042ab10337705d0d887204a16d3983880b317687300034a39b39816d34f3840638720003943072b72b82b929b00a0d72631c11781760210bc3700b81d706e,
0x31508b09739787810b07006f33a87b0008750432b609639408108503e34504034a24e34280580339621536e2e32ed01029a08b09724c39787787887906e06605d30a11634e02202102600129c2af18e0db1b817016d0c20ce17887a00024e29a3942b608533a06f29300326202029c2802af0240db1e11b81700bb0c21768790008052152e32ed2ff80138887800004003e04334a24e80321501029a3942b60853428052e32ed87607006f33a80139e87700003e0433458033973942b608124c,
0xc90d71c62b806c8840008812c21ae00d36e2df16488206b1660aa87d1378830001648812c236e8801b216687d8820002bb2c388100036e2c21021ae00f39710a10b06d3033428800003942152ed2e336e39680380587504003e04334234a24e87b37b1b234031508b0970868061ae16439710b06f87d87e07087f00009708b24e2152e32ed33a14f80109607e24b2ff0ca87e0000aa2e187d00009f0a217780600087504003e04334a24e34280580339621536e3942b634508508109687a340,
0x10212d05022287d1711b31c70ab0a880821f21d2c834402f2e82ac03a03b07e11d88a00022022180800036e01100d00f36903c35c1022d003b23211d23323480700087f39423c2098812c236e2e307608608b0972df8858061b22d606b37439233d1c50a088600f3691310020cb39b17188700036e1381b206b13739734100e03b13127e0aa32a17127039b24f88600087f39423c2098812c236e2e307608608b0972df1ae00d39788388410a10b05188500006b37439234716633d31c138137,
0x2d22cb23722423830b07136289200089010b88f01f89100004a06f3432b707100e2252cb22489000010a10b01d01c39729a36034b28224e07124f08122526e2242d92cb05006806d33726530288f00087f39407608b09723c0862df2098812e336e2c28872de0480471b210b80680739710a88a00e01c34b88b80988d12f2481c701a30c09627d31817f07e80a00009708b0c22e12e288d00036e05006d33730432e26500380900087d2e812f24801a33727e03488b00036e10b80710a1b22e3,
0x10889c00031d34614380c0002be32a1ef1f11f080b00080a89387f39420a2098812e32fb00f00e89808207a2823511fc2c089900080a87f39489320a20988131524e00e2b700f1ec1eb2bc89706a05b1441420603460441f12be34a1f004f1ef1070ff39789800080a87f39489289636e89700080a39487f89200f00e27f3152e38931b289110a1c98060c489429702a8952de38d16689600010a10b39734b30c24f1632a406d89500010a2b708508130328210b02b894000075071362893000,
0x36e1022e389e1b280610a2e539712d22280821f21d2c81ae05105003a03b34d28029c25031000c27232308306c88a14508c89f00089980a89387f39420a2098812e32fb36e1ec1eb2bc08209807a35136236424f2c00850021fc36928280d1b210a1022e505005103a03b1c71451180e20d40660132500ec0df00889e00089320a20988107a0823510983640023692e32fb2c01fc28236208524f08436e1ec1eb2bc80c0070060e02723100080053130e189c35b34202503a30e80d000323044,
0x2bc2d714409608c06b16631c1371310aa8a500004804414480f00089e89987f39480a89320a20988136e2e31ec1eb2bc1b21028068a110a8a02e50513971ae12d04622280821f21d2c880e89f03a03b25134d28031002b2722e00830d53751798a300027f34b02b80e0002e33692462c822221d80821f8a100087f39480a89320a2098812e32fb2c01fc24f89e1ec1eb2bc36e1b280689910210a2e50500513971ae12d04689f2b72e804b3858a000087f39480a89320a2098811ec1eb2bc899,
0x21d2c88a98aa03b2801da31006a39229f8ab0002b728204f07f1c88aa00018a0ed03b31027f8a900039420a20988136e2e31ec1eb2bc36900d2c81ae0fe21d80621f13122022122281000087f80a89389e8a380f89939420a20988136e2e31ec1eb2bc8a68061371310a30aa1383970fe80e03b28002b35a04e04d1718a700087f80a89389e8a380f3941ec1eb20a2098812bc1ae3978a506005734616580b10610705124d34a0ca8a600087f80a89389e8a380f89939420a20988136e1ec1eb,
0x5639481235e2c92d12ed2372ca22407307436e2e38110e134d1d718608304b04f2782512a41da05237f01535635824400700a03027027307d0081e22f83811388af00035e0730743978ad2b727f80e05602e02b24f1002a405281200039735e07307403a03b34d28025002b2781000830531a48ad00039487f8ab2c92ca2d12082c222423722524189381100087f39480a8931ec20a1eb2098812bc2e336e2fb89989e8a380f8108a68a780624f2c01371311fc0a322213880839721f0fe,
0x730742c936e8118b234205235924f8b31d718608337f27835800600a27027307d2cd15522c8b40000730742502780831a306906029f15500507d2708b30002ed22d39481235e0730742c936e2e38110568af2502780831e11a41a337005b2498b132d04f01534a0e025a06002a36d31b07e30527419200b8b200035e3940730742502780831e12ed2c936e2e38118b02730d61373811630c70bc28c8b100035e1e13702c936e1a32d12372ca2242e32cd2d800900522c3483910521382f88b0,
0x2c42be20d80b1ef2e336e0731f02438168ba05606a10b8170000731542a41f22511f327815c15b0830c81e10c90bc28c8ba00002902427f81600006d0692aa8150002b62a434a24f25104b05004d35627834e15410d37000508a02f16215f2740da0be13981400039481235e0730742ed2c936e2e38118b402d0243442b60528b535635925005625a0152ab27e06d07d2f731433b0ce0b834f18205b2f91e081300034424f25b01525a25035737f35800600a25c2730088b50002ed22d35e394,
0x8520a1792092e388181e0001611620da81d00006a2b700e01081106906015504837408a8c324f25137800b39b29624e0e018931f07e28027e28102602b10c81c00006906006a15508a3940832b700e0102e381129f3748058c18c21d730511b1c58b38c30002b703a81631481b0b81ca8c20001611c607327031c0072ad2960d78c10003140b481b00028828706a81a0000608112458153941e11d73700d61378bd06a29f8b32d81c58190001923912d88bd0000730851a336e215199818000,
0x2668d60002152f505006d34a2160490672652512498d30120648d28d50002c92152bb2ba2c81e421e1af21f2523082228d400006d0500672c92bb10210b1e401c2ba3372652142c78d30002152f526534a2c13252162022d40160fa0f80df01c8d200015115224982600027032a82500004003e04334a8240002432b736a1e305682106a10b8ce0002962ad0d782300007789317782200004a39b8210000370162f38ca00036b1c30370162f38c900003c03a29a82000028b1810c681f000073,
0x2f52c92bb2160fe8df0003628dd2780792c92bb1a01522ef2978288da8de0002532152c12cf2572022311a98dd00082729982124f8280001e31da2598270002152f52c92bb8ca03b11f8da0002c821c2ba1e42c92bb2bf2cd1f422b1018d90002772c02ce2561fb2301de8d80002152bb2c92d22372412cb22430b36222523924006705006d2b62a28d624e2ba8d41e414c1af08408914e06f06b8d314d02c05d10122b2cd2730782a30030cc27716d1cc3670b68d700006d0500672652518d5,
0x2cb2242c821c2ba1e48e019a30b2d22372412782c12cf20223119b8e30008e02ba1e42152bb2c92cb2242c821c19a30b11c19c24e8d98df2d22372418e127336207822589308311d02d03810129a0e52b839202924f2e527e8210358d708a1a58e20008200130170e524f25127727808208311d8e10008df8d92152c821c2ba1e41e61e824e2c92bb2c32098d41e923d07220b8938d807e07f8dd27308e3622780798de38b31e2b62ef12001301810182739206f1518e00002c821c2ba1e4215,
0x7f1d90db1e32b303406c25a37d02d8e90002152bb2c92cb2242252d223724189325124f8e58e68e70fb1a40300340e612425a3730398e800006c06e2b28e70002152bb2c92d22372cb2242252392402418938e502d02434425a0320152ab2ad04909b2f91668e60002152bb2c92cb2242d223724e2ba2c81e421c8d98df8e019a1dc22524123930b2528932732403620788e30840838e201801610211b82906906010102d2980030cc1ac1381bf8213910ba8e500014e3478290002152bb2c9,
0x1018ea0131af8ef8e51f42bf0e925124f1d32153578ee28e28d0b60c30a91341e38ce0290fb1240308f00002c92bb0a70a816f16613809f8ef0000600692c92152bb07e07f8ed1383910ba38c09f1bf16516602d05b0fb35f0390d42dc8ee0002158ec18d29800b02d02a1901a41e10390343728ed0000db0d91628ec0002151ac0a80ab0a928e07f1d90db15e2b30bc06c1d08eb0002152f52c92bb2160fe8ea00009d09c2152bb2c92d22372cb2242252392402412518e58e81b410c0a828e,
0x20c01507225a8933622ef02d11f0fb0783178f50002c92bb2152d22372cb2242252392401af2418930830601018ea0138e51f42bf0e92511d30698e98eb8f20492de8f32b92b301425a02a03931a1b38f40003620782c92152bb0aa0ab1ab16f13809f0ba38c1bf1342db02d02a03902608a1242dc37300b06e2a68f30002c92bb1af0601018ea0130698f10aa0ab16f16613809f8f20000608e51d32c92bb1011f42bf0e98ea0131af8eb2510e88f006c0598e716c0a58f10000690602c92bb,
0xe92510e82bd1eb2c32090fd1b38f72e90198f88fb0aa16a33b1d00c40bd0da1831d807e8fc0002150fb2c92bb1b30fd33e2518e58f90493578fa1e31d001533b26416a0d90a61348fb0000c40bd0da28d1d807e8fa0002512882b92b307832b0c40db1be8f900006c06e26a2a50da0d72b38f80001f42bf21502d02a2f10fb12406e07e26a2a50da36c2b38f70000600698e52152bb2c92d22371011d31f42bf0e92518ea0128f52418f42788f60000120138e52c92152bb2c320939423d827,
0x30d05b9040008e51f42bf0e924f9010132510e82152bb2c92cb2242d223722523908324090014f90201a0fd1b38f89030000592c92152bb8fe0f301e8f81b39020002152f52c92bb2162f301a01b34c0ff2d323a9010002152bb2c92d22372cb22422523924033e8e51f42bf0e92510e80138fc01e01a01b28107e8fe8ff81b31416f16a0a69000001cf8fd1d08ff0002c92bb06c0591068fe0000c40da1bd13827402d0db2fa8fd0000132152bb2c92d22372cb22422523924033e8e51f42bf,
0x9062150600690f60f70340f52312cf2c92bb8f601e10804601a8fe01b2f58ca2cb2242d223724f9010e601800b35f05b90736227833e27c28122523908324014f1b107e81b1cf1d031a9080002152bb2c92d22372412e627c9070008f60600698e51f42bf0e924f9019050129060000698f68e50601f42bf0e924f9010132c92152bb2c32092d223790424139423d20c07207614a36311f0789050000698f68e50601f42bf0e924f9010132512152bb36227833e90339411f25325907831729f,
0x36289290e0133971080783922aa90f1ab1610350612b69100000c40bd0d70aa17e18317007e0d819890f0002152f52c92bb2161ae82a09f0a00d717037490e00001701f21621821b21a90d0002502510e282b0003940830842152bb2c92d22372411e31d00bc0b41b416d03b04b2b790b0001711660a082a0000600698e52152bb2c92d22372f58f69060f70f68ca03401e01a01b0f51088fe2310463572cf90826e0e900527007c07d36227833e08927c1462392401b10d01cf1d031a909000,
0x6e9170002150f40f30189160002152f52c92bb2162182f335f21a05b3260ff01a9150002152bb2c92d22372412cb22430b36289208407b2781592cf2319140002152f52c92bb8ca01810b9130003940842152f590d2bb2c92d22372418922cb22430b2b92ab2da2b891190e91001312b10803a22b3922972cd2aa0352601b30d79120002b82da2b92c92152bb06b06804c2aa10602702802310822b2cd26000a0d72f412a0259110002b82da2b93940830842152bb2c92d22372412cb22430b,
0x2152bb2c92d22373942419182b78922cb22430b8e591b16b1e004f91417091c8d604d2b12890c907e26e17e25108327891d0002152bb2c92d22373942412b704f2f51b38ca0fd90d29a0d72ae2af0c891c0002152bb2c92cb22430b2d223724120d2c42f534605b91a2f30f601302410c0fb06e91b00006931d29e25108a27891a0002152bb2c92cb22430b2d223724120d2c491729b06931d29e25108a27891900001902713191800020d2c43462c92152bb9150f61f40130242bf10c0fb26a,
0x2d22372412780832978929230f710801803813818d37d9240002152bb2c92cb22430b2d223724102436a0fc9230002152f52c92bb2f30f601302410c0fb06e9220002152f52162ee01692100091d2152bb2c92cb22439430b2d22372419182972b736289220d2c48e52f516b1e004b04f02391417012391c0788d62b10c90a391e08391f0d739513612f0189129200000c904d2b80eb90d03824f1d91c22a70d20c006817391f0002bb2152c92d22372418922cb22430b2781592cf23191e000,
0x2c43462152bb2c92d22373942412cb22430b3628928e52f506a9228d606931d2b634825100b21692127808408381a07892718d0130180f79280002bb2152c92d223739424189292501302413818c1bd0d99270002152bb2c92d22373942412cb22430b36220d2c48e52f59182b729792034606a05b9228d606931d34824f25100b21692127808408381a07892406e2679250131388ce0db9260002bb2152c92d22373942418920f710801803813818c1bd0d99250003942152bb2c92cb22430b,
0x9269291e00270232b792b8d62b10aa09d0ab17012c06e04f06f92d08208428927806325126692e0002152bb2c92cb22430b2d22372412978928e52f592c0180312160fe34b35701f24f37027f2701cb08892d0002150fc2ab03892c0002152bb2c92d22373942412b78921e02f51b32f38ca0aa0a728d08292a06f1700fd0a90172ae92b0001da1e30da92a0009262152bb2c92cb22439430b2d223724120d2c42f53469282a22b70690290271b32f30f60fb0aa01306c2b21380a992900020d,
0xc31c193800020d2c42c92bb34692118c0380241089370008e58d692f2bb2152c92d22372418922cb22430b82e9352a49360002152bb2c92cb22430b2d22372418928e58d682e2b692f82d82c27808324f00b3320f100c9342679350008e53328d62152f506e04f93221692c01618b32993400006906328982e00034a34f0639320002772a724f82d00025100a2a782c0002152bb2c92cb22430b2d223724108208427833c00a27792f0002bb2152c92d22373942418922cb22430b20d2c48e5,
0x27808389293d01810b06e04f37c1a332b93e0002152f52c92bb21812f21a0a23262b301f0a31c493d00002301613612f09f93c00093a0692152bb2c92cb22439430b2d223724192f8e58d682c27892e8922f53321d628602308a9382161ae09f09b13638193b0003942152bb2c92cb22430b2d223724192f8e58d682c27808392e36289220d2c42f52b62a424f00b33228634e08a2169381d634681a93707893918d01301789c93a00000c0092b80140e00e601902a25e9390000270161e392a,
0x2a124a00a2782f43320ec08302500c18f93c0d70b716c9430002152bb2c92cb22439430b2d223724194002729702392f92e8e500b0d425426e07e07f91e08393c13609f12f9413822f402518f1c23709420003660170bc1c49410002152f52c92bb10a10b90d01701f8ea9400008e58d639492f92e2bb2152c92d22372418922cb22430b20d2c42f582c27808393693a06993b00b0d426e2a71da07e07f93c81593e21601810b06e1971a300c32b93f0003942152bb2c92cb22430b2d2237241,
0x9442a22b701902902794500b0d425426e2701ab12a07d8d606981582e10207f90d1c40c70c92b29460002bb2152c92d22373942418922cb22430b8e52f51d60e12dd0692501b32f30fb2780c401501406c0831c337094500039492f92e2152bb2c92d22372412cb22430b36289220d2c42f59431b32f39220c431c0d422b3461d62cd0270238ca2951e307806f91e0fd08a01729a2af36c94400039492f92e2bb2152c92d22372418922cb22430b8e58d693f06f06a068064289940027023942,
0x130120242b72bf10c0fb01926807011905907d28394b0002c92bb2152f520d2c49482f32531db82f2bd1eb1ee1ed8e507294934610901301202411f09a0990f01bd25894a0002152531db0722bb2c92bd1eb1ee1ed20d2c49481a02f52f382f8dd8e52851e014b0270230510f61510fd22b09a0990172cd26e0f025f09300c2583933221cb9490002152531db82f2c92bb2bd1eb1ee1ed8e58d631d28594800089307682f00020d2c48e52152bb2c92cb2242d22372f539424130b89292e92f,
0x34610992294b1f40130240722bf10c0fb0ee26807008a05928394e0002bb2c92152bd1eb9462531db1ee1ed1a01ab2f52f394c82f8dd8e52851d60270238ca0f622b2cd25e0250140fb2f125f27b0580620613221930d730000c0950ef2af18f8fa94d0002159462531db82f2c92bb2bd1eb1ee1ed8dd20d2c48e52f500b9482f31ab0d494a94b22b3462cd1e00270238ca29525e0df0250140fb0621510fd08f01c28294c0002bb2c92152bd1eb2531db1ee1ed1a02f52f382f8dd1099221f4,
0x21792121995022524130b91920b3622782b691a01902923d07908321b10118e81a1af01307819093900c2b89510d50db1389520002b62b31cd0aa09d0c53669510002512c92152bb3942a828428325325901408815c15e36b03802926395000020d2c48e52152c92bb2bd1eb2f59462531ee8dd1db1ed82f94c94e8d633238b9482a828528334734e25934615c15e2169212840b30b40140881bd03802926394f00094c2159462531db82f2c92bb2bd1eb1ee1ed8dd20d2c48e52f52f31a094d,
0x20b23d2d223724194f9560680649571e00273612b701401706f0fa9580002152bb0c40c30a212f0140170fa13906f04a0be1679570008e58d62c99522852152bb2c32092cb22422520b23d30b2d223724194f9531e09401d60c40d50a283012f82e01401708226e2a707e07f29b19012502900c08318e9560003660bc13602a9550002a204f26683000094f2150270233612600162cd0f722b9530008e58d694f20d2c42152bb2c92cb2242c32092d22372f534606931d05c06b34e24f251216,
0x9591e09401d625495a95c95d15c38130d0b313605f04502411434f2132c695e0009522152bb2c92d22378e58d62852419589591e01d625495a95c2cb22422594f04c05a10201930f3610380141a31a208395d0008e58d69402c92152bb06206e15e2b70b301915c10204c95c00012c1290c095b0001e01d62548e58d69402152bb2c92cb2242852250648212892c01fb1fd1a81ff20120095a00094f2150279533612b706801401706f0fa9590008e58d62c99522852152bb2c32092cb224225,
0x1eb2c320995f91796019f9639622aa9400620fb0380292e996400094f2c92bb10992226a2122c59630002c92bb2152f595f2f39610240130fb10c06296200022b2cd94f95f9179601e02151d62541ab0c42c92bb2bd1eb2cb22419f2251ed1ee2f52f32600190291022e50fb2f105101805838512812b0bc96100094f2150270232600f62cd22b96000094f8e52c92bb8d695295e2aa0270232601082cd22b95f0008e58d62c99522852152bb2c32092cb22422520b23d2d223724120d2c4958,
0x39405104e04f28426926a08f0d728a2b009a0ad2562b382196a0002153942531ab2bb2c91a02f52f38dd96582f9648e522b2cd96628519f0129671510fd01727a27b08808a07d07808f14b0ee35539325896821732321900c21b25f01d96900096582f21534204b34e1a60cd0a617e96800096582f2c92852bb1a03948dd9642150490700510fb14b07207e07d8d827a37c32b9670008e504439206005734234a91604f9660002152bb2c92d22371db23825339496500094f2152c92bb2bd,
0x16a25136a07e0aa0ab03b1c497300096582f9648e52c92152bb3942539718d638b2852a834705c1a619d2f021125921020f20e2c434634828f28415e92103808836b97200039425396582f2152f52c92bb2f31ab9691091f40120132bf19f27c11f10c01496a96d97008f96f9710009658e519129f0729700009658e507809296e04935d34307296f00026996c96e0002538e521506a05b06e0e930d25996d0008dd96582f8e526a96b3553530722ce28a23096c00025800c32b0e71bd0d496b,
0x2bb2c92cb22430b2d223724196582f08208482e2788302519770008e58d62152bb2c92cb22497230b2d223724196582f96406905c06b2b603897528808492f2782502513548309169760002c99652152bb2c320997220b23d82f9641b02cb22430b2b68e58d62d223724136207883136b97316e1b109d02a16a0f204d9750003620780830882781532518308310002c99652152bb2c320997220b23d82f9641b00f42cb22430b2b68e58d62d223724136b1a716e02a0f212423b04d3272d529d,
0x82f9642c92bb97b10a10605c97c0008e58d69652c92152bb2c320997220b23d2d22372412cb22430b36282f9642f59761e01d695a94025497728807897806382e97926e2a707e97a0e904c90d1b03810f20b30cd1c495516e0d825c97b0002542152bf0cf1f41a797a0002549652c92152bb2c320997220b23d82f9648e52510d515e0b30cf1b004c05a0e897900096582f97695a8e58d69729409772882152bb2c92cb22430b2d22372412a22b683004f03825197526505a9780008e58d6215,
0x38e03629b9840009722152bb2c92d22372412cb22430b2502780839652c320920b23d82f96403801f1e19821363881340a30d92b11900d49830000a00b41349820008e58d69652c92152bb2c320997220b23d82f9642f597c97d97f04c05a23a2d39802163498ea1ae02c1081b101f09f0a02b116b1390aa9810002c92152bb0121080f50149800008e58d62c92152bb10697e0140160120f40f506897f0002152f52c92bb2160ff97e0002c92152bb05c06b9210f40ff01697d0008e58d6965,
0x96582f96415f1aa1cb0b903a0b31601270c00c31c19870008e58d62b92da9652c92152bb2c320997220b23d2cb22430b2d223724182f96434a35706382e25037008227815f1aa27e08308a1cb98509f0b30b91641341270aa03a0c31c19860009652c92152bb2c320997220b23d1361280bd98500023a2d398105804c96582f96497d8e58d62c92152bb2c320997220b23d2cb22430b2d22372412f52163498ea34a1ae35702c82e25027833208314d07f07e9832b82da3701cb09f0a2136128,
0x8e58d696582f9642c92152bb98a10697e0170160f30f405f8210f22c621398b00096582f96497d9818e58d62152bb2c92cb22497230b2d223724104c05a23a0582d39840160129890140170fa05f0452890f83570822132502c62783328210831e31da92c14d0d525c07f2b11cb0d90c51bf98a0009818e58d62152bb2c92d22379722412cb22430b36296582f9642b82da2b99860459142ab28027e06407808839591e08a83215f9879859890000c90bf1608320002152bb2c92d2237972241,
0x99000096582f9642c92bb2152f598e2f39662c320997220b23d1b32cb22430b2d22372411e01d62540b70d40c41d812791304535825027808408a31c98f00096582f8e58d698198b98d05798c2aa98e00098b9818e58d69652c92152bb2c320997220b23d82f9641b097e9661e01d69400cd05f04534f0f22c621398d00098b9818e58d62152bb2c92cb22497230b2d223724196582f04c0570581021e01d695a94001f2549770453572502780831a303232b00c2a70d58ec2b395b98c000981,
0x2c92152bb2c320997220b23d98e1b32f52f32d223724182f96422b9660582cd0fb98f0129930fd01782003a2b726004b0d73881339940002c998e2bb2152f598f8ca0fb96582f9642f39662c320997220b23d1b32d223724105f04599099238899199300005104f2b12a535f0d799200098e2150fb9652c92bb2c320997220b23d1b32f52f382f9648e535716b2500aa0a713317401732b1340d99910009652c92152bb2c320997220b23d98e1b382f9640b70c42f912703809b2da13324d0aa,
0x26800a8340002c92bb98e2152f52f399410901310c1f42bf01223a2d39652c320997220b23d1b32cb22430b2d223724182f9648e50fb02d25c29499592f83305b29f08899805104e2690d816e2b233b0b90a00c81681d004899900096582f2c92152bb2c320997220b23d98e1b32f52f301283392f2cb22430b0fb02d2b601310c8e59090482e48213570d10d915f1680a30a409b2e79970dd2b51d20dc9980001d10dc2b49970001e01d60d48330001d826a08a04f06f2780e9251995000965,
0x9652c92152bb2c320997220b23d98e1b382f96499b1b00a60b72f52f32d22372412cb22430b3628e522b9662cd1e03888ca01299e9140fd01739727e07808891e08a1d891c03a01d0df1300da0b48c999f00006299399e0009652c92152bb2c320997220b23d98e1b382f96499b1b00b72f52f32d223724199c0f696638817004599299d00001201313899c0009652c92152bb2c320997220b23d98e1b32f52f382f9649941091f40120132bf10c8349991381340b799b00007006e05926926a,
0x9a18e52c92bb0490703572509a30aa0a613301e03903325a9a400016a24d0a09a30009a12c92bb1b00a61af16a01e0a010624d9a200096582f2152bb2c92cb2242c32092f596497230b20b23d98e2f31b399b1b00b70a60b599d99f1090120131e010c9a016a0b90a024d1641060480141bc13e08402a9092b69a10002c92bb98e2152f52f399f10901310c1f42bf99d99b9652c320997220b23d1b32d223724182f96405104e04f2690f228a26a0d72130822b22c60c88212b39a000099d,
0x96582f8e52c92152bb2c32090490709a435723d25820b2ef9a827c0378350f40f723a0122d33499ab00025306582115f2568350009a196582f8e52c92152bb9a73942539a82a827c04907003735782725806582115f2569a90003948dd96582f9a12bb2ef8e501e03325a9a80009652152bb2c92cb2242c32092d223724130b20b23d9a29a49a60a638816a05b0a02a21649090489a70009a12c92bb9a51af16a01e01b0b92da1269a60009a12c92bb0aa0a91332b201e05b8ea1011020129a5,
0x9ad02801a0261021010249b204907034a35725025a9af2ef02f30b0f92810650829099b30009658e51d30722c92152bb2c32099ac20b23d1af0aa0a60a916c2b205b9b20009a12152bb2c92d223705104f9ac2412a59ae9b00339af9b10002152bb2c92d22379ac2412a51082b91f40d72bf26a9b00009a18e501e03925a9af00032500a2d426a9ae0009652152bb2c92cb2242c32092d22379a99ab9ac24130b20b08423d2789a22c12cf9a62022310b51df9ad0002c92bb9a82a89ac0009a1,
0x9b69ac20b23d16f8360bc0b921621704a2199b904e21b01e01b2da1a89ba0002152bb2c92cb2249ac30b2d223724196582f9b706e2a52a29ae2780849099b81082aa0129b90009a10339af9b80009a18e52151612da01e03903325a2502510ea9b70009b38e52c92150490700513578362532581619b600016f1660a08360000700518e504935725034a9a196582f2152bb2c92cb22402801a02610210125a9af0242ef02f30b0f92810650829099b40009a196582f8e52152bb2c92cb2249b1,
0x82e8150820370352ab29982124f9bf0009a18e521501e0390339b82b62512cf06325b2310300f89be0009a18e52152bb2c92cb2249ba8d69ac30b9bc01e0390339b82b62512cf06325b2310300f89bd0009652c92152bb2c32098e59ba8d69ac20b23d2cb22430b2d223724182f1082b90c90ab0a39bb1641ae04f0122a28159bc0002c98e58d62bb1082152cb2249ac30b2d223724196582f2f521604a01297710a81581a05c2a22b683106e02d1e19bb0009a19652c92152bb2c32092f59b3,
0x9c30009ac9a103596582f02f2810822c92bb10a10802d9bd2da2b99c11f42bf2b89c02152c320920b23d2cb22430b2d223724190904e04f9b10f91159ae83403b27828613808a38c1ce15c0c39c20002152bb2c92cb22430b2d22372419a18e52f52a22b606e04f06f02d34a1aa0fc2160bf0340181299c10002152bb2c92cb2249ac30b2d22372419bd9a18e52f59be1082da2b99bf2a22b606e04f06f02d34a9772ab1aa2160340180bf1299c00002152bb2c92cb2249ac30b9be9a196582f,
0x9c09652c92152bb2c32099ac20b23d9bd9a18e52bd1eb2f52b82da2b99c42e99c68ca03403b1291380d338c25a13401a9c70009c42c92bb1081f42bf9c02152cb2249ac30b2d22372418e59c52ab08492f27826a25025106e04f0ea9c60002152bb2c92cb22430b04a06f82135f24f92f2999c50002da9ac9a196582f21503502f2810829c32ab0658211a82c02011fd2001ff9c40002c92bb9a103510a02f2b92da9c09652152c32099ac20b23d9bd0349c204806506f1159b003b1661290a1,
0x9ce0009cc9c89c70702150fc0f702d9cd0009c89c70490518e50703579b48d69a196582f2c92152bb9c99cb0fc0f70f402e1f423a2bf2d30e934925c01200c2969ca00b01b26a2e505b9cc0002159c53942588359cb0009c89c79b40518e52150e90f424f23a0e32d39ca0009c89c70490518e50703572509b48d69bd9a196582f2c92152bb2c32092f58ca03427c25a26320b01d23d1341380b70b316f9c90009a18e521501e0390339b82512cf32533c25b2312d48210300f80e904e9c8000,
0x3503902f2810822c92152c320920b23d2cb22430b2d22372419cf8e51081b10f58d62310462cf82a27831a0831d090b0bc0b434a90910117091301a09f12e9d00009a196582f8e52152bb2c92cb2242c32092d22379bd9c89c78d60490700519b435734a2509cc2ef03502f24130b20b28136227823d0829ce9099cd1021e01d603490397a25425e38c03b1349cf0009652c92152bb2c320982f9a19cc2ef20b23d2d223724102f0359c89c79b40709bd06506f0f92b702d03a1b11341380b3,
0x3902f2812152bb2c92d22372ef24103b8372b72c02ce06a1fd2301e01d61ff2542001a82019d50009a10342152bb2c92d223796582f2ef2412f59d29d301803b2162182b721a05d3260ff01a9d400096582f9a12bb2ef03503902f2810829cf2150fa0662b82b928839508f9d30009a10349652c92152bb2c320982f2ef20b23d2d22372412cb22430b36202f9cf9d002d0f923b2d58370fa1b42312cf27808337d1e11d90bc0c90c707828c9d200001803b34b8370009a103496582f2bb2ef,
0x9cf1b403510b9d703902f2810822cb22430b2d22372410f327e23a05c05b2d30e39ae27808a15508f3952af1371330c80c40b31729d80009652c92152bb2c320982f9a12ef20b23d2d223724102f0350399cf0349d49d510b0fa1b406b37406a0482318362b72cf9d60e60070d42ad0ab0d79180e39d70009cf2159a10349d49d50fa0352c92bb10b06b03906a0489652c320982f2ef20b23d1b48369b00662d22372412b737402f2ce0d12300f902902d1b181b0a01689d60009a103596582f,
0x82f9a12bb2ef03503902f2810822152c92d22372419cf10b9da0269d90fa2b723106a2cf0f71da9d392324f9db0002bb2c99652152c320982f9a12ef20b23d9cf1b403510b9d703902f2810822cb22430b8e50f39d805c24f29c1da26e04807f8363952af1370c49da0002bb2c99652152c320982f9a12ef20b23d9cf1b403510b9d703902f2812cb22430b2d22372418e501a0260290fa82b27808311b07f1d937d9d306606b06a0489b08369d90002bb2c99652152c320982f9a12ef20b23d,
0x2c320920b23d2810829d79dd9db9cf8e58d69e10131b10f79e034737406a04806c3822b782a27803a08336b37e3050d79df1339e20002152f52c92bb21621890132621a9e100021596582f9a10351e01d625438c97a9d72c92bb2c32092ef20b23d02f9cf1b19df1261270b90c41719e00009a18e501a0260df0de2519df00006a04835983800096582f2818e52152bb24f2c02ce29c1da26e1fd23007e1ff2009dc2da2552af1378d60c32540c41d61ce06a9dd0002151a82019dc0009d7965,
0x2511b42e527825a0840261220f308a23a05b2d32a615525c00b0780db2963952af9e70009a18e501e9b825b2519e60002152c92bb2bd1eb2c32099e33942e99cf8e52f52b99e42163441ae01d0a31b49e50002b92b82152bb2c92d22372412cb22430b3629cf01301210b39507807b81a9e40009cf9a196582f2152bb2c92cb2242c32092d22372ef03903502f24130b20b28123d0829d79db9dd9e29401082ab06b0139e19e30009a103903502f2152bb2c92d223796582f2ef2412cb22430b,
0x9e69a182f27c02827a0888e51088d60f79cf23a2d325d25912738c0b412b9eb03a29006a05d1cb9ec0002c92152bb1ac1a10b90a007808f17b9eb00034997e2d323a9ea0009e39e69a196582f2c92152bb2c32099e823d20b27c02801297e34923a2d39e90009e39e69cf9a196582f2152c92bb2bd1eb2c32093942e99e701a01b01d0f31b423a2d334925c25d0120db24f2810e30820d82af9e80002152bb2c92d22373942412cb22430b3628e59e39e69e58d69cf9a196582f34425b013012,
0x9a18e501a02602925a82b9ef0002c99e39e62bb9e91082152cb2249ed39430b2b606c2bd1eb2c32092e92d22372411b18e58d69cf9a103a01d82b25b10125a2780260840833051e10bc0bb0b41711c01b00da04b26a9ee0008e52c99e39e62bb9e91088d62150f79cf9a196582f2c320923d25320b1a727c19e1fa0281f927a1f80881f62bf9ec0f31a638c0b421121020f20e2c425d28f25906c12b1cb03a06a2909ed0009e92159652c92bb2c320923d20b19e2531a71fa1f91f81f62bf9e3,
0x2c32099ea01810b0fa0f305b23105c2cf9b826427c20b23d1b49f22ce0d22301a82da0468369f309e09b1679f40002ad13e0c09f30002bb2c99f09e39ea0189cf9652152c32099a103782f0340fa2312cf9b827c20b23d1b42640f323a2d310b05c0300e30e60d813713338c2549f200024f00b0e68390009e39cf8e52152c92bb2bd1eb2cb2242c32092d22379e69e91088d69ed3941b124130b2e92b606c9ee1b40bc9ef0f323a2d325d29425c2510db27808408308a1c02af1cf0c69f0000,
0x21523b05e05f2d52912650fa02f04d2619e101d0130de9fa0009f59a196582f2152bb2c92cb2242d22372512c12cf8dd20236823139420524130b9f80f805e2b60390352810823201e01d61a22542061a92079f90002cf2312152c12029f525033c83a0fa9f625122b2cd9a18e502b01b0df9f800006205f04535683a0002cf2312c120233c9f59a12150308370f80fa05f9f60009a18e52159cf9e39f00349f401a34425a0182cf0fa2319f50009a19f00340300379e39cf96582f2c92152bb,
0x5a26301d2649ea9669b81d50e300c37c83a0460479139ac2ab082a010009fb2159a18e59f925a01a0f223a2d39f50589fc05a26301d2649ea9669b896582f2bb2c92cb2242d223704b9fe24130b27829408908a2a69ff25d24f00b0e319400ca000009f99b89a196582f0379132aa0519ff0009fc9fb9f99b82c92152bb3942a82530461a83592569fe0009f99b89658e52c92bb2b60732a804634234a04b9fd0009fb2159fa0f89fc0009f99a18e501b02f25a9fb0009f99f522b2cd9a18e5,
0x66a050009fc9fb9f99b89f522b2cd9a196582f8e5215a02035a0320d01a2c40de34602d2aa0f9066a040009652c92152bb2c320982f9a1a022ef20b23d9fb9f99b80352819fc9f522b2cd8e50f223a05a0570582d32aa1e01d60f904625402d9dc0de25e20001d1ff10b1fd0512c03570e38212f781b0d6135a030009fb9f99b89f59a196582f8e521525a01a9ea9660f223a2d3a0124f2c025d1fd0371ff2811e01d62002549dca02000a009fb2159a18e59f925a01a0f223a2d39f50589fc,
0x1325b24fa0924130b20b2782b623d08305e1b01d71e134f0cea0a0009f99b896582f2c92bb39415127b336092a090009f99f59a18e52159fb9fca0423b05e05f2d5261a0725a9fd01a01d0f3a080009f52c92bba05a060579660440ffa0700096582f9a12bb2ef2152c92d22372419f92cb22430b2780830359fba0423b2d52619f505f9fc9b82aa10b06603a1a3a0600096582f9a12bb2ef2152c92d22372419f92cb22430b2780830359fba0423b2d52619fc9b89f520d0292c43462aa1a3,
0xa080262150340f49f59ea9669f99b896582f2c92bb39427c27a2530121a621127b21008820f20e2c428f25d39324f08f821151a0d0008e59a1a080262c92bb9f99b81068d62150340f49f59ea96696582f047066a0b0f3a0a01330f39427a15127b25309207808f14835b39308a07d25834a0ee161968a0c0009a1a080262c92bb9f99b81060662150340f40478e58d60519cb357a0b0009a1a080262c92bb9f99b81060662150340f40479f59ea9669658e52cb2242c32092d22370f303a01d,
0x237241278a0e23a2d39a1a0802629408a9f52b605e36203425d0589ea9669b822b2cd8e524a00b274078a0f8d62b82da2b939583203a1e1a100002152bb2c92cb22430b2d22372413629f9278a0e23a2d39a1a0802629408a9f522b2cd03425d00b2740789652c320920b23d0589ea96682f37619603a3711cf1cb2f9a0f0009a1a080269f59ea9660349f99b88e52152c92bb2bd1eb2cb2242c32092d22370f41068d6a0ca0d24130b2e99c52782b60f308330905e06103a24a376a0e0009a1,
0x2bb2c92cb224338a1430b083278a150009a1a080269f99b896582f2bb27c27a01208827ba140009a1a08034026a0e23a2d325d9f50589ea9f99b896582f2bba1239427c25325933601212803a27b33b9eba130009a1a08034026a0e23a2d325d24f9f50589ea9669f99b896582f2152bb2c92cb2242c320930b20b9142b623d05e393a10068047a0f35635904b14d07f19500c0e301b1afa110db0ab2afa120009a1a080269f59ea9660342c91711702f9a110002152bb2c92cb22430b9f92d2,
0x2532590121271280b30b41cba190009a1a080269eaa15034a0e23a2d325d24f9f50589669f99b822b2cd96582f8e52c92152bba1705f0458211583590fc04f03a14d25c07207e07f37c2b80e32738d601b08e1492e52780790128281e30db1341bf3881661cf9820c5135a180009a1a080269eaa15034a0e23a2d325d9f5058215a130fc03aa163942532591ada17000a0e23a2d39a1a0802625c03425d9f59ea9669652c92152bb2c320920b91423d1e31b40dba160009a1a080269f99b8215,
0xc42ae1713800d8061322a1c0009f99b89a1a08034a1902f2152bb2c92d223796582f2ef2412cb22430b2c320920b23d0352810829dd34b0269f5966a1a1da82110b0131d61e02541271280b3a1b0009a1a1903596582fa080269f59f99b803402f2152bb2c92d22372ef2412cb22430b2c320920b23d2810829dd34b9661d61e02548e52aa8d627827e08a22b2cd00b0d52741ad12708f821384198a1a0009a1a080340269f99b89f596582f2bb9ea966a0e23a0582d325da15a1830f39427c,
0x26034a192ef03502f24130b20b28123d0829dda1da1e2aa1e01d68d60d52549e11ad1278210b310b12801383b0009a1a080340269f52153920570f4a1e000a1c9f99b89a1a08034a1902f2152bb2c92d223796582f2ef2412cb22430b2c320920b23d0352810829dd9f522b2cd8e51da39282195a10b9e101d0130dfa1d0009f99b89a1a08034a1902f2152bb2c92d223796582f2ef2412cb22430b2c320920b23d0352810829dd0269f58e534b2629662aa1e01d68d6254a1a1da821a1b0c3,
0x289082081299a2800083d83b83c00e0101d61e024f2513780d582119f10210b03a83ea2605004d10a23f28900d3490810cd1c01b015a0aca2700083d83b83c24f25137819f83e8211e01d60d5a240ff047a250112af8321c381e338083278a2600083c3490cd1b013b0b030681e0612b6a2500083b83d10b00da2210aa2400008208408727683e00083b83c00d27e2af3970883761c3066832a2200083b36e83d00083b2e383c0002bb2152c92d22c32cb2372092248e596582f9a19f99b8a08,
0x8331611631ce0c7a3100008208415684100083c25d0cd15b15a0a80be1320ac39430b241309299157082a2f00083b83d00e0101d61e019f10210b03aa2b082084087a2d25b25d24e2c80040cd27321d1dd08821f11b3932202b6073a2e00083d83b1d601123f36d02a84024e82b0e227800ca2aa2d0000e50e400484000083b83d19f83f01123f27e29c24e82b0e218a00c07ca2a2780831a3061322a2b000073085081818312322a2a00083b25b29924e07308529c80783f00083b05004d23f,
0x2af2ae84109a151a3700083c83b15a84239430f2251eca352bc1ea1eba3600083b1b02242caa350000ad0ac13b84200083d83b83c1d61e001000ea27a3106205f04582106f342a3225b25d24e0020cd35f15a06d82e2562a53941b0087081379a3300083d83c83b34200e0101d61e00112aa81505135f10300200783302d03a3571d40e41613193652580d60b6242a3200083b83d83ca2700e0101d61e0a2e2ca2d1056054053224237a2f01139030b2412a205581584129c27e24e18a07d2a6,
0x1c8442cd22c22e22f28027f08784500025f26024e00b0df84400000400726084300083c83d83ba331d61e02f935c00da370531fe05e05f0642b610e28f0130040cd25f1dd1b524ea3930f08120a1c728120908a07d1fc01c2c211a2c025b1b03020d50b083e81ea3a00083b83c83d24e1e02f91632b600d2aa1d6394151306066a3828101c25b2510d526c13c0d8a3900083b00d09408e397a3800083b83d83ca3335c00d1e02f91d6a360b60cd25d28f24f3780d506181582134f161047832,
0x8232808f2a3a42a4425f262008a4500083c2a324e8470b30b60b713d0d81631600500d3265a4400083c1b036f2af13a0ad84700083b06804706632c34e32100700c358a4200083d2812aa1d6a4032808f1592a306804706634e00400725f35800ca4100083d83b28110b1f50132bf34b0ff24f04729c15924e08f07f0eda4000083d83b37b10b0112aa1d61e002f02a01c8431021d434e05004784608a1591a22a030427f362078a3f0001e21d80d484600083d83b39001107308128102f02a,
0x1c60d502d3282af08f0c91c884900083d83b37b10b3901d61e024ea4a02f02a01c8468431d484808a07d84108727811a2042c1203a4b00083b83d83c24e39001137b1d628111408202d27e32808808fa4800c84832c1960078331871631cf3800d20d80b1140a4a00008a07d26e26d251848000a4708a07d27926e251a4800083d83c32c1988331631cf3800b10c90bc13da4700083b83d37b10b0112aa3901d61e0a3f28108227ea4108308aa4502d0131a334b24f29c18f25000c322a46000,
0x742372d13338072e510b33104504f24f35fa28a5500083d83b01039419f2ec23e2ca072226224a5400008708607414684f00039206005710f84e00083b83d00e01027c33808724127e23707c2d111c11b08103a39384d39205710fa5100083b83d00e0102aa2e584d0002af2ae0c384c00083b83d83c24e848390011a4800c1968331631cf0d80bc0c713d84b00083b2d10562372b724184a00083b83d83ca3a39001137ba331f71d61e010b845a4605e061815a4b32108708607429c37a393,
0xa5c00083b83d2412372d10872962b829c00b25185084f30e06c06626b85200083b83d00e01036900d3490018508271e33350ca13412e0a485100037406b85000083d83b0102412372d1074086087a5500e03a11b07c22027e12221f3690812c812421d02b101a5800083b83d0102412372d1074086087a5500e1e01d6a5624f0d51e382110b03a80711b27e07ca5700083b83d00e0101021d625d25b83fa2800100410b26a04fa5600083b83d00e010a5136900d24e34900184ea54087241086,
0x3520f0079a650002a912105705c08e150a6400085582685700009308a12185600004907005135785500083c24e2b82620032563241d913f0700b183516285400083b83d35c00d28108f0940990f024e29626227500300425ca5f00083b0102ec330080a5e00083d83b00e010a55a5c39427c2ec334a5423e36907c0722343492d02262330012242328502ca10110438b19d31005b26a85300083b83d00e0100872412372d1a57a5885127e07c85224e25b18925100b85084f2ab30e06c06626b,
0xa6935c853a6882fa6a00083b00d33427a08ba6900083b83c83da6739400e85309708b82727e12219d36900d0963492cc00122785022810222904b04c22a35f1c71a01bb0472f90c10331b7a6800083b83c3941ee23ea6582f09708b2262ea8582bc27a22400f36900d2ca24e35c34911719d03b2cc07711e2270802282f622931022a275175259a670001ea1eb85800083c83b83d3941eea5e35c38f00d0183340152bc0202631eb2812502512572ea072a5f1258548568572aa2b800aa6408d,
0xa6e3941eea6a2bc1eb2ea0722eb01035c00da671e028514b2f905105015116309a85a2593870f025025816106c322a7000083b0102af3860c918085a00083b83c3941eea6a2bc1eb2ea0722eb01035c00da6724e2b885909aa6d14b151051a6e00083b83d01035c00d2b8296394a6c3360212632518402fe013069125301a6d00083b83d35c00d2b838306c85029210f05da6c00083c83d83b3941ee2bc1eb2ea2eb01035c00d24e2962ba82729c38a25185026314b0211e711b1e5859000a67,
0x21a3636ba780000b00b413ba7700083d83c84e2f92ad0d70aa0c685017e13b15e0b4a7600083b83d3942eba7101035c00d0b20af2590ad25b2fea742f92ad0aa17e17d258079355a7500083b83c84e01035c394a733361610210b0141a7400083c83b15d1fa00d06c3172b91f91f885b0131f53952bf06e8341b911001b0651b6a7300011211106a85b00083b83c83d84e01035c00d82785034706a06b04838226302133637e06c2b91110d701315d33b1bd1c309f0b2169a7100083b83d83c,
0x15e162a77a7f00083b83c01035c00d0b20af25985c2f9306161141258021188a7e00083d2ad18417d0ab85c00083d83ca7b84e27e39410f1dd11038c06c3012ad30d0af18417d0aba7c00006905c06b10fa7b00083b83c3941eea6a2bc1eb2ea0722eb01035c00da67a6ea70a7109aa6da7924905c06b110a7a00083b83c84e2eb01035c00d394a75a7615da77161a7829234705d10fa7900083c83b83d1fa84e2eb01035c00d06c3172b985b1f90131f83951f506e2bf26a83400a110263065,
0x39423e2ca22422682f07238f2ec85e00083b39423ea67a842ca223224a6922635c82f85385d00083c83ba673941eea6a2bc1eb2ea2eb072a7a08d099a8328514b151051a8400083b83c01035c00d27e3941ee2bc1eb2ea2eb84ea7ba80301a8134706a04806ca8215d1610b10aea7716985c0a2a8300083d2f92ad85c0c0a8200083c83b01035c00d27e3941ee2bc1eb2ea2eba7ca7f2f2292a8100083b84e35c00d28485b091013121a8000083b83ca7b84e3941ee2bc1eb2ea2eb06c301a7e,
0x2a827b86401335ca8a00e86500083b83d32a8623941a105186327009612080c01a10286400083c24f2598211c986300009007735086200083b83d85f22021f85e39486009708b85d32a2348612a808035c34402924e2c832d31621d24f10226f339a8a00083b83d83c00f36900d23324e2d02322711020fe2590481c986100083d83b85f85e85d19f27c33400f36935c11924e2d0a5e02907c23432a2333462321010fe31004810510406c26938986000083d83b82f07227c11900f85f00083b,
0x83b83c32a3942dfa9236986124e23527123625918017c1750b486700083d3942a827b02433631707034710ba9200083b86586008b85f85d32a86209785e394a9027b397a8f02435c09900e03b11d86600083b83c00f36900d86124e35c23527103b2362591baa9000083b2a827b39702435c00e03b11c19a32d096050147a8f00083b86008b85f85d32a86209785e394080234861]
private def mask6 : Nat := 0x1ffdc18d7bd68b9abbd42d88efc67fedbfffe65132638008601900a009010c0d582156400010940000c8203039110240405902000008010000e0001200001101807f291500184283e0000000812004a4021f5fefc7fbcde3c67fd167f0a0ec0d87dfffdfdc19dc1ffc000ff787830a69770000000080000000807001b100000000000080008035819100b401b3800001dc100080008000815280f4000000000000015581578157817101740037800000000b1d5f1540000000000000000000000000000000000000000000004020000000000006a60008000000f2eb610020040000009012005b8102ffc0210001bc50010e06104000020000e060100004800004000000202800000000000000000000000000000000000000000000000000000000000000000000000000284401d8100e340940de03599fb72b46d1e3810e34532dfe83019f252846c5d21080003cafffc3109fff080001580000002001010c0000002189015c000000000000000000000000800000000000000000000000000040000000000000000000000000000000000000000000fc0c165280620000000000000000000000000000000fffbdeffffee8d6797ffbf9fb6f5ffffffedffffcfffffffc77fff2e84424ac00e0000
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
private theorem batch6 : Consequence (([] : List Cl) ++ out0 ++ out1 ++ out2 ++ out3 ++ out4 ++ out5 ++ out6) :=
  extend out6 mask6 556 ws6 batch5 (by decide +kernel)


private def out7 : List Cl := [
(0x128080808000010,0),
(0x10008021000010420000,0x40080000000000000000),
(0x210000002020000,0x20000010000000),
(0x200000000000,0xc00000000004),
(64,0xc0000000),
(0x8204000080000000,0x8000000),
(0x200a0000000800000000,0x810000000000),
(0x8204000000000000,0xc80000000000),
(0,0x4080000),
(0,0x4040000),
(0x10c000000080000,0x4000000),
(0x41080000000040080000,0),
(0x108000008080000,0),
(0x10c0000000c0000,0),
(0x184000000840000,0),
(0x108010800080000,0),
(0,0xa000000),
(0,0x2080000),
(0,0x20000000000000080000000000000000),
(0,0x8040000),
(0x40000000000000000000000000000000000000000000000000,0x20000000000000000000000000000000000000000400000000),
(0x20002001200100000000,0),
(0x108400c0000,0x80000000000),
(0x4108000040080000,0),
(0x41000000410040000000,0),
(0x410040004100,0),
(0x418040800000,0),
(0x410840080000,0),
(0x4100410040000000,0),
(0x40004001400100000000,0),
(0x104000000040104,0),
(0x200021002100000000,0),
(0,0x8000000000000000200000000000000000),
(0,0x800000000000000000000000000000000000200000000000000000),
(0,0x8000000000000000000000000000000000000000000000200000000000000000),
(0x200000000000000000000000000000000000000000000000000000,0x100000000000000000000000000000000000000000002000000000),
(0x80008001800100000000,0),
(0x90000000900100000000,0),
(0x80200000802100000000,0),
(0x40800000,0x880200000000),
(0,0x8020000),
(0x840184,0),
(0xc001c0,0),
(0xa0000000a100000000,0),
(0x40800000408100000000,0),
(0x18400840000,0),
(0xc0000000c100000000,0),
(0x1c000c00000,0),
(0x100000008000900,0),
(0x40100000401100000000,0),
(0x80100000801100000000,0),
(0x10401140,0),
(0x140000008400000,0),
(0x114010400000,0),
(0x1c00000000000c00000,0),
(0x11400000000010400000,0),
(0x1140000010400000,0),
(0x80108011000000000000,0),
(0x4100000040004100,0),
(0x40804180,0),
(0x1104000010040000,0),
(0x1100110010000000,0),
(0x1100000010001100,0),
(0x180000040c00000,0x4000000000000),
(0,0x4000000000000000000000000100000000000000000),
(0,0x400000000000000100000000000000000),
(0x1000000000000000000000000000000000000000000,0x800000000000000000000000000000000000100000),
(0x200a0000302900000000,0x80000000000),
(0x400041004100000000,0),
(0x10401041000000000000,0),
(0x10001001100100000000,0),
(0x11001100000010000000,0),
(0x500000005100000000,0),
(0x10400000104100000000,0),
(0x94008400000,0),
(0x30000000300100000000,0),
(0x110410040000,0),
(0x11000000110010000000,0),
(0x11040000000010040000,0),
(0x10c00000000000c0000,0),
(0x1040104000000040000,0),
(0x100010000000100,0),
(0x4100000058040100,0),
(0x9000100000000000000,0x2000000),
(0x1800180000000800000,0),
(0x1840000000000840000,0),
(0x1000100010000000000,0),
(0x41004100000040000000,0),
(0x100000000000000000000000000000000,0x80000000000000000000000000100000),
(0x2000000000000000000000000000000000000000000000000000000000000000,0x1000000000000000000000000000000000000000000000000000002000000000),
(0x800000000000000000000000000000000000000000000000000000000000000000,0x400000000000000000000000000000000000000000000000000000008000000000),
(0,0x20100000000000002000000),
(0x600160000000000000000000,0),
(0x202120200000000000000000,0),
(0x8000000000000000000000000000000,0x80000),
(0x800000000000000000000000000000000000000000000000000,0x800000000),
(0x8000000000000000000000000000000000000000000000000000000000000,0x800000000),
(0x10c000c0000,0),
(0x10400040104,0),
(0x2000000000000000000000000000000000,0x1000000000000000000000000000200000),
(0x90800000000,0x2000000),
(0x100090008000000,0),
(0x90808080000,0),
(0x80208021000000000000,0),
(0x20202021000000000000,0),
(0x20200000202100000000,0),
(0x9000100000008000000,0),
(0x40000000000000000000000000000000000,0x20000000000000000000000000000400000),
(0x400000000000000000000000000000000000000000000,0x200000000000000000000000000000000000000400000),
(0x4180000040800000,0),
(0x60000000600100000000,0),
(0x60006001000000000000,0),
(0x800000000000000000000000000000000000,0x400000000000000000000000000000800000),
(0x1c0000000c00000,0),
(0x40000000000000000000000000000000000000000000000000000000000000000,0x20000000000000000000000000000000000000000000000000000004000000000),
(0x4000000000000000000000000000000000000000000000000000000,0x2000000000000000000000000000000000000000000004000000000),
(0,0x100000000000000000000000000000000040000000000000000),
(0x30003001000000000000,0),
(0x5100500000000000000000,0),
(0x20000000000000000000000000000000000000400000000000000000,0x10000000000000000000000000000000000000000000000000000000),
(0x1001000100200000,0x308020000000060),
(0x10000000b04100000000,0),
(0x1000100000000,0x200020),
(0x114000000000,0x44200000),
(0x104100000000,0x4080000000000000040),
(0x300100000000,0x3080000000000000000),
(0x840000300102840000,0x80000000000000000),
(0x108000000080000,0x2000000),
(0x1000100000000,0x40000000000000000000000000000000000),
(0x1000100000000,0x800080),
(0x200000002100000000,0x20000000090200000000),
(0x200000000000000000,0xb0200000000),
(0x200000a0a100000000,0),
(0x80000000903100000000,0),
(0xc100000000,0x800000000000000c0),
(0x5100000000,0x40000000000000054),
(0xc00000000100000000,0xa00000000000),
(0xc00000,0xa80000000000),
(0x600000004000800,0),
(0xc00000000000e0000,0x80000000000000000000),
(0x400000000000800,0x40000),
(0x108000000080000,0x20000),
(0x4108900000080000,0xc000080),
(0x4108000000080000,0x84000000),
(0xc00000,0xa0000000000000000000),
(0x4180,0x84020000),
(0x200000a02100c00000,0),
(0x2100300340080000,0x220000000000000),
(0x108080000,0x1300000000000020),
(0x8600020000088800,0x80000000000),
(0x2000300108080000,0x300000000000020),
(0x4000f00100080000,0x20000002008c000000),
(0xf0c1000000c0,0x200000010000000000),
(0xa0000000000,0x840002000000),
(0x1000000000000000000000000000000000000000000000080000,0x20800000000),
(4,0x8000000),
(0x1100000010000000,0x300000000000000000),
(0x9000a00100008000,0x8000000020800000800),
(0x540000008400000,0),
(0x8000a80008000000,0x70000000000),
(0x8400880108000000,0x80000),
(0x8420880008400000,0x50000000000),
(0x104200421100000000,0x8000000000000000800),
(0x8020000080004090,0x20080000),
(0x80008031110010000000,0),
(0x10000000300000000000,0x80000000020800000000),
(0x208180102000000,0x800000080c000000),
(0x208100102000000,0x8000080800000000),
(0x9100000098000800,0x20000000000),
(0x1104b00100000000,0x48000000000000000000),
(0x710046800000,0x80000000800),
(0x2000000000000000000000000000000000000000000000002408600800002000,0x2000000000000),
(0x801100000000,0x21000000000000000000),
(0x5100046150000080,0x48200000100000000800),
(0x40080000609900000000,0),
(0x4108010808000000,0x200000000),
(0x202100000000,0x1100000000000000000),
(0x408000c00000000,0x200210000080000),
(0x300460000000,0x80000080880),
(0x108000006000000,0x800000000),
(0x108000000000000,0x2000000),
(0x1004000000080,0x800800400000),
(0x60402000004,0),
(0x200000a02100000000,0x1000000000000000000),
(0x28000000040000,0x900000000),
(0x9001010900080000,0x48000000),
(0x1001100000000,0x100010),
(0x88620920348180004,0x240000000000),
(0x100000008000000,0x220000000000),
(0x89420100018088000,0x4030000000800),
(0x88420100008000000,0x808b0000000000),
(0x10000000b00100000000,0xa000),
(0x80208400000000000000,0x102000000000000),
(0x8211000100008000,0x100000),
(0x408100000000,0x18000000000000000000),
(0x100010000000000,0x20000000000000002000),
(0xc00080,0xa000),
(0x840000,0x2010),
(0x8200000002028000,0x40000000),
(0,0x400000000000000),
(0,0x120000000000000),
(0,0x1000000000000000000000000000000000000100000000000000),
(0,0x80100000000),
(0x8000800000000000,0x100000000000000),
(0x800000000000,0x100000100000000),
(0x80008000000,0x20000000000000002000),
(0x800000000000,0x10000100000000000000),
(0x800000000000,0x20000100000000008000),
(0x800000008000,0x100000000000004)]
private def ws7 : List Nat := [
0x1e10181e915318a31e01d01c05b33b17717d0ac09116f8d900032e3300102ba00c1dc1de1e21e901a31e22f31933b30000a21a8d800032e32f3302ff19823519519624f2500102ba00c8018d52aa11003e03d1142548d61de1e21e901a01d22f21630000a21a8d70008018d51f98d48d600011111503e8d500033032f1db0bd8012aa27f11003e18f18a3000ab22e11d2100a28d40003302292082aa80100032e3452ff34634734807c07128b34a34d34e34f07e16034c34b2261f92c81db8d2,
0x1d2b716f1e109117d8e100032e0108df1de1e901a01c31e2972ab0588e000032e32f19823519519624f2500102ba00c8de1db8dc0c01dd00b1e921401c0582978df00033021a1f921e0040181fb2050748de00032f32e2ff19823519519624f2500102ba00c1b18da8d88db23a1b02071148dc1db21e0130181e933e1e08dd00003e05c33f1581e13288dc00032f32e2351952ff19819624f2508da8d78d98db0002098d58da00032e3300102ba00c8d81f81f927f0760731db0c02051dd00b,
0x19519624f05d2500102ba00c3458e201201431e8e38da33b0560572fd2e80d61e901d8e400032f32e3308d20102ba01400c3012ff19823519519624f05d25007e0740603412052b70171dd0e11e90198e300032e32f3302ff1988d223519519624f05d2500102ba00c3458dd07e8e11892091118df03e03d1de1e200a1e901a01c2d834217d05816d08f8e200032e32f3458d22ff19823519519624f05d8dd07e2500102ba00c8e02322332ed2ee1db33b0572fd0090af2080d51e906001b01a,
0x32e3302351952ff19819624f2508da0102ba00c0148e88e901501d0df1e92641de2321e31db8ea00032f32e3300102351952ff19819624f2508da2ba0148e801200c8e68e72ee0470192641141e90df03705c1dd01733f2b81db0021e88e900032f2ff0550480572602071141e205c12316e08f8e800032e32f3302351952ff19819624f2508da0108e58e62ee04726411405c03e0cc01720507818e2e722e34409e8e700032e0102530d604c8e60000562fd0d68e500032e32f2ff1988d2235,
0x7f11418a28e1c80031f62408ef00032e32f3303458d22ff19823519519624f25005d8e407f8ea0102ba00c8eb8ec2640eb01c8da8ed2971f40be0760bc0042aa11003e18f11418a2540080ab21611d0ac28e22e1f63008ee00005805c2531140478ed00032e32f3302351952ff19819624f2508da0102322332072ee1db3002ce0432168e607a2080090af01b1f40be11d16f0760902971773270aa8ec00032e3308da2ba00c01501d0df1e906126407a1dd2322e21db2172b70768eb00032f,
0x8ec2640eb01a1c201c8ed8f38ee1dd1de23d1e02e333f14e14f1c134412121a0362fd11c0800ac09b12c8f400033032e32f8d22351958e407f2ff19819624f25005d8da3450102ba00c8ea8eb8ec8ed2640eb01c01a1c91db21a8ef03703e8f08f10788f220523c0021df1bd1bc14e1201e18f300033032f21a3191f600714e1e11221232e708e3448f200033018e33622e34409e8f100032e3301db21a2ff2541c821624000a0021f631907814f18e3361e10a722e1781260848f000032e1db,
0x1e21500bf1e90be16e0151e101c0700a417c8fa00032e25301005a03c2971eb0191de1e98f900032e32f33019823519519624f2500102ba00c1db21a8f70148f68f800033032f0570480552601de1e21e916e11b01c08f2cc17711e0a82aa8f700032e0102ba00c0130181e933e1e08f600032e32f2ff1988d223519519624f05d2500102ba00c3458e407f8da8ea8f40488e82070130181d61e933e1e08f500032e33032f3458d22ff19823519519624f05d8e407f8ea2508da0102ba00c8eb,
0x1dd2351953410c090000023223334300930001b21605a2978ff0003302ff0582642970eb0198fe00032e33032f2ff3458d219823519519624f05d8f50722508da8fa0102ba00c0120148fb1e91dd1de1e026004c3438fc1db34121a1e68eb2648e53442fc0aa8fd00032e3302ba01400c2b70bf0c01e30618eb0178f12050788fc00032e3300102ff01d01c8e58e62970e131e05a01728e2058fb00032e32f33019823519519624f2500102ba00c0550578f81d62322338f93000142608f71de,
0x32e33032f8f50722ff1988d223519519624f05d2500102ba00c3458da8fa8fd9021e901a01d01c2979032532ab26004705a1dc1e211616e11b07008f2cc17711e2aa31e28e0c10a890400033032f29704c0582322331db2ce30007005a0be2160af11d16f2cc0900911770aa32711b3190511df11990300032e32f3302ff19823519519624f2500102ba1dd1de9010138f60eb2b70c006190200032f32e1de2351952ff19819624f2508da0102ba00c26004c9008eb8fe8ff90100032e1de,
0x7290407f8e390731425325490831e05720911103d90900032e3300102ba00c3140130181e92051dd1de0740c01db21a2321fb2990041ed90800032e32f3302ff19823519519624f2500102ba00c9060130182dd1e92051dd1de0740770c01db21a1e82ef00315926c27990700032e32f3302ff19823519519624f2500102ba00c90034131e1e901d01c29790515521e1e100b17d17725e0910a205816f22905690600032e2ff29731e0102ba00c1dc1e231934217d1e108f2b716d060279905,
0x9092de0112f634707c0711af1fe1ad28b23934a2261ff02101f90b34c01290c90f1838021e109b2b413d1dc26d27800d1db2b091000003729a0c410904b90f00032f90d13d08c0850ee8020000990810ee90d00032f05c10518304417e09b0990810ee90c00032e9092de3470112f60711fe28b34a1ff27101f0212ff1ce1af1ad23907c06607e34f01290a0e332a1dc2780bd1db90b00032e00d0152ae2bf1dc0020bd90a00032f32e3302ff1983458d22350101951962ba24f00c25005d8f5,
0x2290102532a102e29f1150cb1dc31991700032e32f9159140140129103062522ff07c07130120228c07534a23021c31f23602f1e21d819913a19a19c19b91600032e3309140140129103083062ff2de2f61ff2a407c07134a22623231e2f91db2db1a514b0b300491500032e9103062721a42be9132f691207c02501f05f20491400032e2ba30500d91300033032e9102721a43083062de2f60711fe9113072c60302a691200033032e30631c2a41db00d0151e82bf00291100032f32e2ff1ce,
0x1b20b01b51391b691d00032e32f2ff1ce2521af30623903002f2a11ac2a62322331fe30003824620b07534a2232361e219913a19a19c19b91c00032e3309103083062ff9140120149170179192de2f61ff07c07505f31e91a1cf0d803f91b00002c0312bb91a00032e32f91701700d9140149103062522ff91807c07130120207534a23021c31f23602f1e211419913a19a19c19b91900033032e3083062001d32292f525331c29f1db1dc1e891800033032e9140149103083069159162001d3,
0x32e91091b07107c91c91d91f07b92001000f02c0312a631c1db3083062522ff01592118a1141160030490531e80db01801c21e2da1e292200032e91000f91301002c0312a631c1db07c3062ff05c05b31e0130181e91e81dd1de00200325a9210003303062a41fe0e601592000033032e30830691e31c02c0311db2a62302de2a41601ff00d05b01f2231e81dc91f00032e3302ff1cf23223322620830004b31f0d801891e00032e32f30830625207505f34a91a23a1cf2322332071b00e721b,
0x16e01c08f17092800032e3301db2000102f60130180eb1e82640020030532610c90159270003021f91fb00492600033032e91b9103083062522ff07c07191c91d91f07b9241cf2322332262081db30004e04b0d801820231e20405b31901b1dc1df2da1e308e0152762ce05492500033091091b07c07191c91d91f07b3083062ff31c02e02c0311db2a692092320231e20492205b01b1140ca04992400032e33032f91000f91301007107c3062522ff01301827a1e91e81de25924113a923000,
0x91092a06607e92b0713083062ff2a131c02c0311db10e06092c1fe1ff01b29705c0d291401292d00032e32f91092a06607e92b07107f3062522ff00f23092321e1e22c413a14109392c00033032e3083062f620022901002e29492b00033032f91030830625291b92518d18922916231c02e02c05c1db2c39292180a822b13908a0840a512692a00032e33030630822931c1db1622001d325305b05c02e2a12f623001091318918d92801820507307792692792900032e2f62ff29f1de1e21e9,
0x30892a06607f07e92b07193102d02e2321db9329331ff1fe22601b2972f71dd1de0c093400032e3302ff23500f0102531d720827904a2970d801820220401b93300007505f2c193200032e91092a06607e92b07107f3083062ff92d2321db18800d92e23500f2ed1d791320792f93027907505f2c193100032e00f18800d2971570191dd1e993000033025321f2ad05b0490750352973010da01992f00032e3062321db18892b3081fe22601502f21f07507b1ff2fb01b1dd00915492e000330,
0x27b93a00032f3303061db23202c0312a62a130893405e06c06d07131293608e1e208c21e1fb1f900100593808f13f06728823005b2de0d22a401401732a02a2bf28402893900032f33093406d1db1f900130621e23202c0312a602e2a130805e9370a613806728823018505b2de0490d22a42b801401702a05326d13793800024412d2b805293700032f93405e06c06d13a13d14109393600033032f30830693405e06c06d31c2292322330719323033121e213a13d1410939350002ff910306,
0x16113a21801e09309609401b01c0fc93f00093d31293e00007505f2bb93d00032f32e3303061db23203102e93b30893405e06d18d1890a813a0632c315c05c00d1620171e820500306722293c00033032e32f30830693405e06c06d0669351db2322a102e02c0312a693a07406091a10f07505c04918d18915c2052b10170a80d200f01821421e0030ad2b61413421e112f93b00033032f3069351db23202c0312a602e2a130893405e06c06d93918d1891123090492b10040a81fb1271291e2,
0x1990a419a14020b06405120a94400033032e3063080d10103120751cf30701401220222a25c1dc1de3191e913201d27e0960920fd94300032e32f3300103062321db07123393b93405e06d2d70a50a309d13917909801401210420225c01d0191dc3330b50b901794200032f33032e93b30830693405e06c06d14193f31c2292333120750a50a394002f3071cf17917a01494100031207593e18718603894000033032f93406d05e06c1413083061db23202e02c0312a693e18d93c2b10492c3,
0x20b2231351de29194700032e32f33030631207505f91a2321db93523327294593e1a423094193b93405e06c06d0b00a509c22213f03806422a1400140130af27c15602394600033032e32f94193b30830693405e06c06d03102f1d32322333071cf0d107131207505f34a1db0109329429440b009c21b13f01401206420225c1401de0af1e92b501d0051e794500033032e32f0313061d302f3073081cf0d131207507134a9422362321db93223393b93405e06c06d13919c19b9430e7300179,
0x20594b0632c315c05c01716294c00032f93405e06d2620a81f91f61dc94b00033032f93b30830693405e06c06d94194594818d1892290a20830ad2a131c02e02c1db2a612521e9490672050180250241620fa24a05c05b08a13f2c315a20e1f90a994a0003302a62302232de05b16316201494900032f32e94593b30830627293405e06d07131207505f34a93e23091a2361a41cf23223303094613919c19b94701420222a19903819a1179480003301db2302de3000f903803327e0960a8092,
0x2322331db9510759522ad2a602d9530001a424630130095200032e33030694f2321db23394e07194a93b30893406d2301cf0302f92a695004103f0381f20d83000170251a53210c820201c95100032f93405e06c06d2231e214118708f95000094e31c02c93993d94f00033032f94a93b30830693405e06c06d18d18922931c02e02c2a694c0672302de2a494d05c05b2c311222327e0640ad14018708f94e00032e33000d1db1622220170031e894d00033030630822931c1db02e18918d93b,
0x1973402351ad23906c06d00e00c2bd2ba06005f29502a0e10e71c528b34995800032e33032f95693405e1ae1973402351ad2390d123223333b2fd0550af11d95700032e33032f93405e06c06d30630894a95303102f1d33071cf0d107195495514193694234a95600032e01009108e1e208c21c0180130ff95500033032e32f30695303130802f0d10101d30711cf23394a93b93405e06c06d07507b06793630409108e1e208c0a410413f01a0191e115595400032e93b30627293406d94e94f,
0x6d02502a32a1dc23c1df31d2011bf0741be1bc95d18414109008d0ff11f28503528095e00032f95693405e09126d16a18305b05a33a95d00093406d95a1e221c95b01402a2ba95c00032e32f93406d95a1e221c95805e95631d08c08e2301ae1973402351ad23906c0e70660741f517f13e13f2011db1e10241d124995b00032f33023095693405e06c06d18414113a1e109008f08d09317a95895705829780301401324d1042b929506095a0002bd2ba06029580300033032e95693405e1ae,
0x440491cf0cf2cb01f20196400032f32e01193405e95625b96196023707419f20196300032f32e95e95c01193405e95625b06c06d18414109008d9611dc2371df31d19f96020107496200032e33095693405e1ae1973402351ad2393192ae0d201f0232ab0558e596100032e32f01195693405e1ae1973402351ad23928595f01f0230d00d30c303396000032e32f95628593405e1ae1973402351ad2390ed1020ff08428018303895f00032e32f95c01195693405e1ae1973402351ad23906c,
0x1195693405e1ae1973402351ad23906c06d95e96400d96696718414113a0362fd05708d0932f128011d0f208696800032e32f33095693405e1ae1973402351ad23906d08e1e208c1f896528533b0360010060072800b496700032e33095693405e1ae1973402351ad2390d124b96600032e93406d05e95631d0111ae1973402351ad23906c33a1062230580440491cf0cf2cb01f20196500032e95e95c01195693405e1ae1973402351ad23906c06d96209108e1e208c31d96333a106223058,
0x5e1ae1973402351ad23925b95c96996801401396b09108e1e208c96528596c0d20d396702300d0ff96d00032e33005b31905103823712a19f0830fe96c00032f32e33001195693405e1ae1973402351ad23906c06d18414113a1e11b61b596a31d1f81b323a1b00cd0ce24d26633f2a60010592bc96b00032e33095693405e1ae1973402351ad23906d1de34b0d233b05732c0d302396a00032e32f95c01195693405e06c06d20228b31d2b234b1e206018314122f0a596900032e32f33095c,
0x7097400032e32f95628506e93405e1ae1973402351ad23923297207018097126702897300032f33095693405e06c18210b0a205818d2ab97200033032f32e06306e95693405e1ae1973402351ad2391800df13e26700d01607495f97100032f32e1db08c1e208e09193405e95625b00c01323296f96c96e97000095693406d33a22305896f00032e33032f01495693405e1ae1973402351ad2390d21db00c23201306c28533b2ab0d30010020580240b62970ff01e96e00032f33032e956934,
0x93405e06d2c11f533706034b10d97b00032e32f33095628593405e1ae1973402351ad2398049788050d20d333b0560360240012a52b42af01e97a00002532a80500032f32e33095628580493405e1ae1973402351ad23925b06c06d23700219f33b0d202a30a95f20507497800005b3190382bc00280400032f96d06395693406d09108e1e208c1f51db97097528597405b3190382bc00297600093406d22596f97500032f32e33006306e95693405e06c28597300e0110e12bd0260600df10d,
0x32e00e0110e280600032f93405e06c06d96d06397d31e98098108d08e14198200032f95697e28598100032e93406d97d31e96d06397b1db80497f1e221c21e01198000032e32f95693405e06c06d14108f17a14401122f0a508912497f00032f95693406d08b08c1df14431908708812112405497e00032f96d06395693405e06c06d97618414108f08d14497c1df08708831912112405497d00032f93406d05e06c97614108d0901e195618496d06e28597b80497a96e97c00096d063956,
0x1d922f0b098900032e06395693405e06d2c80111db8040e828d28b1d998800033032e95693405e1ae1973402351ad2390570540509850631921a998600e2c81a80c62381a698700033032e95693405e1ae1973402351ad23906d0d120205903d31d0c61911de1901ea23498600033032e95693405e1ae1973402351ad23906c06d8060d103d98405920228b31d34a2201dc1de1120491f198500032e33095693405e1ae1973402351ad2390d103d06e3142c315c21f05c94d0d2074017205984,
0x1d505405903d0c621f2341901911931941da0d202580530c99000032e33095693405e1ae1973402351ad23998d0d205b05103812a98f00005603605712b98e00002502a10298d00032e33098295693405e1ae1973402351ad23906c06d98798980698a09f0821671280360380d20d11332ec09c98b09d09409b0f70f50220150e398c00032f95693405e06c18113f05807422298b00032f93405e06c06d14122f09d98a00032e32f95693405e06d06306698820228b31d1f71dc31918328d0b1,
0x3402351ad23906c1680d309b0150f70e101b99600032f32e33095693405e1ae1973402351ad23928006e25b06d1dc2371f519f00200320533b0740d215b0140700c30df01599500005b3190381dc2a61f505980480800032e32f33095693405e1ae1973402351ad23906c09f08299009d1818070d199105c99300003605712880700033032e95693405e1ae1973402351ad2390d10d205202501402a80526d30c1d599100032f33032e95693405e1ae1973402351ad2390f82330a198e98f09c,
0x2381a60c616533b2fd0360570a780412432999c00032e33095693405e1ae1973402351ad23900e2c800c1c423e1c30c60c203699b00033032e98c95693405e1ae1973402351ad23906c99900e2c801100c2bd2ba06005f02a0e121b80301e0031b42ac1b331923a0ce1b099a00032e32f98c98293405e19795634023506c06d99314109d09413a0f599899900099705798499800033093406d23380806e98295605e99602580520599507403603510d11807099700032e33095693405e1ae197,
0x32f1cb82300032f1bb82200032f19e82100032f17e82000033015081f00032f18381e00033016281d0003300d281c0003300da81b00033014d81a00033016c8190003300e581800033024b8170003302a49ac00032f18281600032e1a681500032e1c39a900032e00e81400032f19881300032e00f81200032e01181100033015f8100003300df80f0003300de80e00033020080d0003300f980c00032e25180b00032e00d80a00032e01080900032e33032f95693405e1ae1973402351ad239,
0x3301d284000033015283f00033016183e0003300e183d0003300ba83c00033015383b00032f13a83a0003300ea8390003301018380003300fe8370003300d98360003301699ce0003302058350003300b98340003300b89cb00032f11b83300032f11a83200033021a8310003300d783000032f11f82f0003300c882e00032f12182d00032f11c82c0003300b782b0003300b482a00032e00c82900033024d82800032f11e82700032f12382600032f1419bc00032f18482500032e1b7824000,
0x32e1cd85b00032e1909f800032e1ca85a00032e19985900032f13b9f500032f1809f40003301039f300033017885800033018d8570003300f285600033017585500032e1d48540003301669ed0003302458530003301898520003301718510003300f08500003300f484f00033016b84e0003300ca84d00032f12284c0003300d884b00032f12084a00032f11984900033017784800032f18184700032f13f84600032f17f84500032f24c84400032e1a184300032f19c84200032f1a2841000,
0x32f14887700032f14087600032f1c7a1700032f1ab87500032e1bc87400032e1cc8730003300e987200032f138a1200032e1a087100032f14287000032f12486f0003300eb86e00032e1a386d00032e19f86c00033022e86b0003300f8a0a000330100a0900032f11d86a00032f13c86900032f13d8680003300d186700033022986600032e1cf86500032e19d86400033014b8630003300c686200032e23f86100032e23986000032e23585f00032f14985e00032f14a85d00032e0b285c000,
0x28989200033027c89100032e28f89000032e29088f00032e29388e00032e27788d00033029688c00032e28188b00033029988a000330292a3000032f28588900032f26388800032f25f88700032f262a2c00032e268a2b00032f275a2a00032f26e88600032f27088500032f26988400032f25888300032e26588200032f25b88100032e25588000032f33026b87f00032f26a87e00032f25d87d00033025787c00032e27187b00032f25687a00032e272a1c00032f27487900032f1c0878000,
0x3302e18a900032e2e08a800032e2df8a700032f2dc8a600032e2da8a500032e2d98a400032f2d58a300032e2d48a200032e2d38a100032e2d2a4f00032e32f2d18a000032e2d0a4d00032e2cf89f00032f2cd89e0003302cc89d00032e2cba4900032e2caa4800032f2c9a4700032e2c889c00032e2c789b00032e2c589a00032f27ba4300032f28a89900032f33029e89800032e28689700032e29889600033029ca3e00032e28ba3d00032e28389500033029b89400033032f27d89300032e,
0x8c50003303268c400032f3258c300032e31d8c200033031ba7400032f31a8c100032f3188c000033032e3178bf00032f3303168be0003303148bd00032f3138bc00032e30e8bb00032e30ca6c00032e30a8ba00032f309a6a00032e2fe8b900032f2fc8b800032e2fa8b700032e2f9a6600032e2f88b600032e2f68b500032e2f58b40003302f48b300032e2f38b200032f2f18b10003302f08b000032f2eb8af00032e2ea8ae00032f2e78ad00032e2e68ac0003302e58ab00032f2e48aa000,
0x19795634085f06d98c99a0631c599ba7ba7d057a7c09e27ea0aa7e000a7b93405e1c599b1920639561ae19734085f1ad86006d9ed86727ea7c05405903d1919f82342ad1ea038a2b81c88a025a7d00006395693405e1ae19734085f1ad860816167064024015201a7c00093405e1c599b1a90639561ae19734085f1ad86006d1a899ca7a86796686202580503e03d1dc28d8c2201a7b00095693405e1ae19734085f1ad86006d33b0360572808c61f81de00a82aa7a000007a3e8c600033032c,
0x93405e1ae19734085f1ad86006c06da7fa801670280240152011bf0741bea819ed86780881e81c10501480526d23c83aa2a8748b1022836044a8200095693405e1ae19734085f1ad86006c06d2ab0562fd036a49131808320a8100080a81495693405e1ae19734085f1ad86006d27e9eda0a33b0560360890af0a42802a52321440148088910d3024a8000080a81495693405e1ae19734085f1ad86006c06da7da7c33b2ab05603627e2802a5a0a0140af9f32320a5058847a7f00098293405e,
0x8550f5097a88000a860639561a781493405e1ae19734085f1ad86006c06d8161670703370280249f41db238872232815a81052112a8700006380a81495693405e1ae19734085f1ad86006da858161673370161db1e821e1dca8600093406da840a20a022f144089a8500095693405e1ae19734085f1ad86006d9eda0a33b0afa7421e00aa8400081498295693405e1ae19734085f1ad86006c06da82989202a3d8c20152b21dc16706031927e1f781ea0a2ec0a59bca8300080a814a7e982956,
0xec1449bc0800a30f70220dc83d05fa8e0003198041dc1f5a8d000a8b95693405e1ae19734085f1ad86006c06d05705086203d2a386786507489c8ba21b81c003319a8c00098295693405e1ae19734085f1ad86006d814a8a057054987867a7d80881c025805a6ca8b000a7e98293406da8306e063a86a87a893198041dc1f5a8a00006e80a95693405e1ae19734085f1ad860a880d30140c32bf0368c4a8900006e81493405e19795634085f06c06d0280240158918359bc07410d81e0700a5,
0x1738500ef0830a20ad3208071d52870b1a9200093406da8ca90989a8d80606ca8b0e30e298295605e1ae19734085f1ad8602c11f5932060a8510d1673370232022d6a91000a8ca8b98295693405e1ae19734085f1ad86006c06da7ba8da8e80581c0d316833b2ab2fd0360280243298919bc0a509b13005810ba8f0a7337a7aa9000093405e19795634085f06d8501440a0a8f00093406da8c982a8ba7ba8d95605e1ae19734085f1ad86006c1dc1f599c0021a833b1aa9ed81c8750148ba88c,
0x1ae19734085f1ad86006d0631c51060450440491ee1f11f287b04f0580d02320288140c71c49a9a95000a921db9751de1dc23e95693433a05e1ae19734085f1ad86006da930631c51060450440491ee1f11f287b04f0580d022a0278140c71c49a9a94000a929751de93405e06d95682533a9821ae19734085f1ad86006c80623205805205c1131f21f303d0392ec8afa9300098295693405e1ae19734085f1ad86006c06da8ba8ca909890e20e3806a8d021a911db99c21e2321a81de1aa875,
0xa9a000a9889c956934a9233a05e1ae19734085f1ad86006d04d0582328670cf23305587b8a01f03220af1ee816045337106a9900093405e06d956a9282533a9821ae19734085f1ad8601db9751dca94805a97232811829a962302bd05505f9ed8520ada980001de95693405e1ae19734085f1ad86005805205c1f31680b1a97000a921db23e9751dc1dea94a9580593405e06d95682533a98219734085f06c8148118292302bd2ba04d06005f21b83d0b101e80c0f68b1a9600095693433a05e,
0xa9e0001de95693405e1ae19734085f1ad86005228203d0b18afa9d00095693405e1ae19734085f1ad86006d982a9233a825a98a992231dea9b05205c2821ea1f20b103d0398afa9c00093406da92a992231dc230a9889c95633a05e1ae19734085f1ad86006c22a232867233805a9a04824e0cd1068bb0632aa2c121f0cf06003a01f02130083d05a80a212a9b00095693405e1ae19734085f1ad860a9889c86706da92a992231de23033a06ca4f1f22a604503224e0cd0cf01b87b01f839a48,
0x44049a6c1071081f2070a2b8c22018301bf8741beaa3000a9c93406d81130195605e1ae19734085f1ad860865805a9f20403d01f8622ae80aaa2000aa0a9c93406d23081195605e1ae19734085f1ad86081c3011f51db1fb21e80502502a0020032bf1ec028004852071312936284aa100095693405e063066105aa0000a9c93406d81130106c80520498901f0212ae0e380aa9f000230811a9c95693405e1ae19734085f1ad86006c06d10982524795022304e044063113a9d8670cd2aa8bb,
0xaa304d109058aa405733b2423101ae19734085f1ad860aa6aa7829aa50c3aa8000a9c93405e06d956aa304d1090570563100582323011db2a51f502a989aa7000a9c93405e06d956aa304d109058aa405733b2421ae19734085f1ad8600d3aa52322331db3001f5066aa600093405e06d81481199b0278c61c50e01f8070aa500095693405e1ae19734085f1ad86006c06d8678ba81caa4000a9c95693405e1ae19734085f1ad86088106d230811a9e2ab86505205c81caa21dc23723caa186c,
0xa9c95693405e1ae19734085f1ad86088106c06daa304d058109820aab24605b31905123786caac867a49228aad00093405e95688123786c1ae19734085f1ad86006d81489c8293110021df33b1649ce080aac000a9c93405e06d956aa304d1090581ae19734085f1ad860aa433b057aa81dc1deaa90d3aaa99b0271c58c5806024aab0001de93405e06d956109aa405705633b06c22723223387b3000af1ee066a47aaa000a9c93406d805a9f9890e280680a3012baaa9000a9c93405e06d956,
0x83e30dab500021c2ba02a8c700095693405e1ae19734085f1ad860ab1867aad33aaa2aa9230059ab3000ab1956934aad33aa9c05e1ae19734085f1ad86088106d86c23731981c805020204ab200095693405e06caad84733aa9c1ae19734085f1ad86006d33b2fd05782024209baae319aa981e86f0d316806629708d97eab00240160230e2ab1000aaf1e89cb01e0070b6ab00001db0af337248a09aaf000a9c95693406d05eaad33a2fd24233b8811dc23700286c1f53370648c2201aae000,
0x81182999b1c51c6a17172a4308f88cab9000956934aad33aa9c05e1ae19734085f1ad86006c06dab1867ab724605b0518082a610a05906410bab8000ab1ab5ab295693405e1ae19734085f1ad86086706caad847a9c06d81c301ab3022029204ab61df09008d0ff98d0288c3267ab700093406da9cab1ab5022204029ab323c1dc301ab2956aad33a05e1ae19734085f1ad86030d9eda7d835a6a1f51bf1630021be0352bf874028830ab6000aada9c95693405e1ae19734085f1ad86006c297,
0x5e06c99b1c51c6a17abaabc33b2ab0562fd057abb0020581ef8202a21fc0aa143abd00081493405e99b1c51c6a1718c89cab90679561ae19734085f1ad86006c06d8ba81c0518042a3abc00093405e99b1c51c6a178298118149561ae19734085f1ad86006d3100573110c308f08d0270f3abb00081493405e99b1c51c6a1718c8298112baab90679561ae19734085f1ad86006c84710a03a05110b07b83d02b01e81c2a02fd820aba00093405e19795634085f06c06da9caad33a847ab8814,
0x5205c1f21dea2b2150db02aac200095693433aac005e06d82589c2381db8298141ae19734085f1ad8602251e288c87530b1a8815a300c51ef87bac1000abfab9abe0758298112ba81495693405e1ae19734085f1ad86006c05a049aa083d02b01e26fac0000ab9abe07581493406795605e1ae19734085f1ad86006c06d8ba86281720d81c03babf00082981181495693405e1ae19734085f1ad86006c06dabd33a10924704e04d0710632a983d31002b817aa4abe00089c1db934ab9067956,
0xac700080aac3934ab906795605e1ae19734085f1ad86006c06d86796686230102929d03d03e075063066aa0857315a2c0448b1ac600080aac395693405e1ae19734085f1ad86006c06d2a823eac496686202902a9a90e31c41c5ac50001dbac3934ab906795605e1ae19734085f1ad86006d33b2fd0360570022a20c31fc21900a02421eac4000ab993405e06c81489c8118292baabe075abfac233b99b0011c52ac83d01eac30008298112ba95693405e1ae19734085f1ad86033aac0ac1058,
0x1b8017862852aca06c33527382433221323b1de0393341e533801dacb000ac3ab995693405e1ae19734085f1ad86006c06d80aac8ac986796686202902a03d03e0e3066aa0ac710d04407b315aca000ac3934ab906795605e1ae19734085f1ad8602fd0572a283502301f0d0ac900080aac3934ab906795605e1ae19734085f1ad86088106c06dac5ac62fd0572a283586c23731932bac783d29d01e24933d024ac8000ab99562a2ac393406705e06c06d06306681ea2c8b186b0a59bc84609c,
0x120140170cf2e80e30581e901c10b2020702e90c11e4007ace000acaac3934ab906795605e1ae19734085f1ad86006c06d867acc07107507b93631208e08c889846845a1210b09305105281c8c330122c22d2ba01facd00095693405e1ae19734085f1ad860ac3867acaab906788106c06d83585785286c23731981c01780502086203dacbac78b10d083d0233321de0ad1e99bc22f01c0a30fbacc000934ab9067ac383595605e1ae19734085f1ad86088186c23731981c02006d8052041b9,
0xac305ead00131e91dead18bd21305a0491ed0d48bbad2000934ab9067ac3835ad0024956acf33a05e1ae19734085f1ad86006c06da4d2160d305c322ad100093405e06d956acf82533aac331e18b22aa97ad0000ac3934ab906795605e1ae19734085f1ad86088106dacaacd33b2fd057ac92a283586c23731932bac7ace2490160242e81e901d33c1db15181f00aacf000acd2fd05793405e956881ab9067ac32a283586c237319ac7036aca0562a5ac92ab33b1ae19734085f1ad86006c06d,
0x956934acf33aac305e1ae19734085f1ad86005c04e0cfad7000934ab9067ac3835956acf33a05e1ae19734085f1ad860ad3ad4339ad0024ad50480430d30d032787bad6000ad4ad380a956934acf33aac305e1ae19734085f1ad86006c06d10606383d01e0ce0cd05cad5000ad380a956934acf33aac305e06c06d02902a83d18b22a0631de0580521060cb1f2039ad4000934ab9067ac383505e06d956acf82533a2baad201401731e18b22a05805c2130cb049a9dad30002ba956934acf33a,
0x1402aade2ba811ae00008c93121ce3241ae1af8ca0008c802530102a2060ff26d23106702882d042226267ade0008c807505f2c08c9000934adb8c800006d06c05e956ab9acfada071075247adb00093405e06d956acf82533aac3ab9067835ad601fad7ad901702531e18b22a1de0580521f2049aa0a9d15dada000934ab9067ac3835ad601fad702395605e1ae19734085f1ad8600d38bd81cad8048ad900093405e06d956acf8251ae19734085f1ad8600ce8bb1ed1ec1e20b1168ad8000,
0x80a81704331004c2aa2ad8bb03e0ceae50008c810c2311760ff06f01f1061e90391dd0bbae40008c83248c931281324f34085f1e2ae11ff87b1fa1db0bd8ca1ad86022608c08e091ae280a2ba02101f90f17426d06581eae30008c81dba302a803d03e02101f2432b02111460ae06f84c838a12097ae20003248c931281324f34085f8ca1ad86081489c829a301db2381fb81587b1a80dd1a9ae10003248c931281324f34085f8ca1ad86082508c08e0911e210931e04e04404d1ed2238bb0ce,
0x4a02f84b867018aec0008c830631c1db21d88d8099ac8cb0008c8ae68c93121e2ae708c08e09132406b0672118461e108f0a515aae8ae905205c137aea0008c8ae830830632320c1db04e1eb13702d040253867ae900003104d20cae80008c83083061d022303102f867ae70008c88c93123248251091e209108e08cae010cae506906b9f514722309a08f04a04c136ae60008c8324ae010c8c931281324f34085f8ca1ad86082508c08e0911e210931eae12261ff87b1fa1dbae3301013ae4,
0x31232487606b20827904a17084b09101617baf10008c88cb8c98cc07d0622c2306232009aef3073088678092030128651e901901a2313242330af8693121dc1e22b307930087005a09b170af00008c83068cb2321db03002fa6623180a8b91a53311eb1dcaef0008c88c931232431eae6a1c3063088cb23220c1dbaecaed867030a662312212a680a07b1a48b91a5013aea06b1eb86382e9bc868a4300a0931342240468cc0003068cb2321db81280925301a1e902d1de1ebaed0008cb308306,
0x8608cc07d0622c282209b0931baaf51db0021fa1fd23b87b06815e1b8824af60008c889c8ce33f82d8320520340bb2a7039af50002322330af8ce0008c88cd8cc07d0622c28c931232486981609b8700792b31dc1df00284503a04f1ebaf30008c88cc07d0622c28c93123243063088cb2322331db0090af869aef8673078658091e923120301a02d012af014caf10902a017b0158cd0008c83068cb2321db3088c98cc07d0622c2009aef8678098651e901a23102daf014c2150192330af2c0,
0x1db88d1fa87b15e0e41ff0440278338ad0958568d000089c8ce05c05210d1ea03dafa0008c88cf8cd8c93121e28268cc07d0622c200a1de2c00a70868330442912a2af90008c88cd8ca3248c931281324f34085f1ad8608cc07d0622c21e108faf3af709baf61dc1de1e22b333107981e32d2082f233f03e12e0a78cf0008c8af38c931208d09032481324f8cd34085f8cc07d0622c214520f06a0af08988d1fa87b0f10e41ff027af70008c8af38c931208d1e18cd8ca32481324f34085f1ad,
0x8c88cd8ca3248c931281324f34085f1ad8608cc07d0622c21db23800100288d1fa1fd30f87b0688620dd8151a91a88d10008c88cf8cd8ca3248c931281324f34085f1ad8608cc07d0622c21dc1de1e22b3331826079279af9afa]
private def mask7 : Nat := 0xffff3da378fffcbdbe33339ffe92effd3b6af7675e41fdf7f1fb5324f9fbfe31acf778004488001280081007b480154408010902008c8205031008040207980000008810320a0004004802100009069100009c601600000000100018400855ea002abc002f7bb8065d253d00b437ffe6afc1bfc0de8000f0785470178140001000101010005000001b1000000000005043501b101bd00b801b500000104000000010000010100000000000000000001000101010189013401b10000000006104c1040000000000000000000000000000000000000000000000000000000000000300000400000fe6b65200005800004b603001a010a00006000013480000e00000000600000e060000004800006040000004800000000000000000000000000000000000000000008110000000000000000000000000000421000c0000eff8844dca0cddfff2002c4c3005ebe7f54ee771810002906d1f3004000ad62fff71110000100015c000000000001000000002d0100580000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000009c0c0092802200000000000000000000000000000009ff2dfffeef600679df77f9d3624ffffffd77dff3ee0ff73870e953e84404ac00e0000
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
private theorem batch7 : Consequence (([] : List Cl) ++ out0 ++ out1 ++ out2 ++ out3 ++ out4 ++ out5 ++ out6 ++ out7) :=
  extend out7 mask7 555 ws7 batch6 (by decide +kernel)


private def out8 : List Cl := [
(0,0)]
private def ws8 : List Nat := [
0x1ef31012d1782b980700035d80435e36436226436106f0598032772fe80506c30507110f0812bb21230b2ab35f2a81fe2942f41722f52462473311da32a03604c1aa19d00a80600035d36236106f2778048032ab05924735e26423718d1900022da03304819e80500035d36436105924635e26427706205e2db23719080400035d36106f05924736536633136336235f27735e2642a81fe2942f41722f51b01f43101aa00a0a91a98022070f606c02f2372b119001b1de803000363256036802,
0x1aa3108090c62aa16e16f80880780a2270ef29932006f2b10d602580b00035d35f27735e2642a81fe2942f41722f51aa3103220c680704d0360ee1e61d706106005434f2b180a00035d35f27735e2642a81fe2942f41722f518c1aa3101ef3221ee8072592b92f71782aa17916e2b716f17013a30a80900035d35f27735e2642a81fe2942f41722f518c1aa3103221ee80712d0d525916f2f716e2aa80800035d35f27735e2642a81fe36106f3622942f41722f58048032fe2b717980618c1aa,
0x24814017904d08008117719d30b0621b62122b92e31ef0820701a90642cf05906c23710d19081000035d80e3313601e600a3631e726080735e18d24c00b26f2fc25f2fa29e19b1e51b301402700d2f80be2af04d00c0aa1392c901180f00018c80d25e3601e680e00035d35e18c1aa3221ee80735f2772642a81fe2943102f41722f58088090c62aa16e16f80b26128f02e0500d61f50012192270ce01f0661a780c80d00035a18f80c00035d27718c3221ee35f35e2642a81fe2942f41722f5,
0x1933393560aa09f2ae81500035d81380e3313601e71e626080735e2772e003904a0492fc25f2fa29e1891b31b506e00d05e24725c1b605a3410441811c51840aa2b82ae2fe2fd09381400035d80e3313601e626080735e00a8122e00392fc29e1891e51b502705e1b604423119d02d81300080e3313601e600a2608112fc2fa81029e19b81200080727703934b81100035d80f80e3313601e600a3631e726080735e2642772fc25f2fa29e1890130141e51b306e19602705400d2fe01125c2b7,
0x8162942f435f1722f58182f70362ac02580e3311d10ef31006f1b481900035d1e529f81635f27735e2642a81fe2942f41722f580e33180728f25902e0501d122a21b2273100590660ce1b402301f35b80c1a781800035d81635f27735e2642a81fe2942f41722f580e3318072fc04f2591ba81700035d80735e3608150290280391e51d41bd29f05e34e81600035d81481380e3313601e71e626080735e2642fc25f2fa29e1890131e51b306e02705400d2471ab1ce25c05a0112f819600418f,
0x35d81781635f27735e2642a81fe2942f41722f51e529f8182ac81981a81c06e1d405104431181d00035d35e2641e581729f81635f2772a81fe2942f41722f58182ac02480e81a00d2341923101aa01b2f70370360253312ab0f51d80a981b1e007c0932cd81c00035d80e33135e26405906c2371de19081b00035d1e529f81781635f27735e2642a81fe2942f41722f58182ac02580e0242742f70363311b01b406f0590612802462181a932a30e81a00035d8171e529f27735e2642a81fe,
0x80781d04f81635f27735e2642a81fe2942f41722f50542b180e33106f8201b31b402582100006606e06f80781d04f81635f27735e2642a81fe2942f41722f50542b180e33101b81e81f0431d03501b11b205c27d1a518d82000080781d04f81635f27735e2642a81fe2942f41722f50542b101d01b31006606e06f80e3312cb33a0491930c13571f71b181f00080781d04f81635f27735e2642a81fe2942f41722f50542b101d01b31006606e06f81780e33105105233a1930c13571f71b181e,
0x1b518d0c11f704d03605219d82500082380781d04f81635f27735e2642a81fe2942f41722f50542b182201d01b00d82181780e2f72340360311922ab2972c70750852e482400035d82135e8162778223101ab1aa80781d04f35f2642a81fe2942f41722f50542b101b00d81705924429f2f70362ab0f50a981b82300035d82180781d04f81635f27735e2642a81fe2942f41722f50542b181780e3311b01b329f0240252f72741b421f0360590612800ef2461a900832a32c20e21c82200035d,
0x570982b382d00082535d1e582a04f0410ed2ba8291cd18c18b2ab0933000a924782b0630572080f582c00035d8291b31ab31082b00082535d8282942f48291e52ec2fb8272ab3590932472ba0540f50571b31ab31082a0002a62be23f8290001621fe25b2a88280008258262f517217331534982700035d04c0520362f732218c25519d2b118f31701219e31f82600035d27735e2642a81fe35f80780e3318162942f41722f581781d04f0542b182182231000d01b1aa1ab00a82382429f262,
0x608291cd18c83405529114924b8350001d53040aa8340008252ec2e70a783300035d8258291cd18c2481ce18b00b2e783200082535d82e8291cd18c1e52fb04f0413361dc2a205624605782f21a18d18f29a25c05303523102a31b83014014209783100001f02319a83000035d8251e58292fb04f35233582f00035d8258291e58282942f42a217f17e2f682a04f0412ba0ed82c1e71dc0cb35022d0f00cd0630160f405382d2ab30b21609818d19329a13682e00035d8251e73630932472dd,
0x1942f11e31190b483c00017d30c83b00035d8291cd1e58318380548393040980aa2e105121c00a24712b05783a00035d8251e505403e8291cd18c35203604c19d35800a0a424731e2c20570aa08d2701d526c83900035d8258318291cd18c83683735203619e83800035d8258361558318291cd18c24801f3340671d60512e10a809829130483700035d83182e8291cd18c18d18f83283027115d25b20d05624e01e2461ae19a05706001883318b8350511490a809829130483600035d25b1ae,
0x84118b35203604c19d18f00a19e1ce04901f0232c584200082535d83a8293001df0920841bf06328c1e71e515b01f0233340671891ca83f84005483e3040510962e184100035d8258293001df0840921e52c80430412d32e112a01c08018e0e51980a084000018d18f83083f00035d82582983a30028c15b01f3340670681df0920841bf06382e1cd18c1e504f0543042b21d509600f29a00c2e11f00a30432de0e830901017b23417c30d83d83b1941e311b0b683e0000ae0ad14f83d00083b,
0x1a505184784800035d35322484700035d8258291cd2e72fb00b84315524801f02333419b1c934a01c06021e2d305184600035d8258298421b382e1cd1e53001df0920841c11bf8442c80430412bb2e708009f25b1ab20d00a01c1a92d306484500035d8258293008421df0921c107008428c1e71b31cd18c1e504f0542e709f1ab00a00b0c184315b30401f02309607808733419b0e805d01c0102b20dc25d84400035d8258291cd18c35203604c19d84300082535d8291cd18c83a1e730028c,
0x1761cd84e00a1ab1ef2b91ce18f84518c1e504f04126a15518b01f2ff33484d2e105103d21e0fb84f00035d8458298421b317682e1cd1e584b84a1ab1ef2b91bb8432ff84c04184d2e105105521c3040aa84e00018c0a80980832912c784d0008252ec2e709f84c00035d8258291cd1e504f0542fb8433040980aa2e105121c84b00084923f19b20d00e25b27184a00035d8258291b38461cd1e524e34a01c01a0563371ae84306024884883f00b1302d405121c00c84900035d8291cd18c21a,
0x1c01a8530562dd33408c08711106005d11685500082520d3490fb85400001c01a2cd85300082535d8518291cd18c1b31768501e504f0413423000a91ab1ef2b926a18b82e31814431a08c04b23c0a800530f22f03825420d01c01a2cd85200082535d8291b317685082e1e52ec2fb3590930911ab1ef84c2b91c114407908f03e1f82c10fb02d04b20d05623c01c18e2d31ae06085100035d8258291cd8421b317684584e00a0a41ab1ef2b984f2fb84c2ff2c104c85000035d8258298421b3,
0x2a23491ca06733401327104f05435927024705785a00082535d85585082e8291cd18c1e520d05624e01c01a2460578570930850912150638583592d31ce05104305503d1882b11d533800d00c2382340a30100e885900004f04134285800035d82524605701c8291cd18c1e52ec30004f04108f8560a80982912ed2c200d04b02c23985700082535d01c8532dd08c2792bb05185600035d82585082e8291cd18c1e51b317685104f0413423000a907909508f1ab1ef2b926a18b85284d85434a,
0x2ec21506309109324605785920d8291cd1e585d34214704335228b85e00082535d85582e85a0562460572b282920d8503591ce01e3342ec21506309108509324e8591cd18c1e585b1df28c02329a00f31f1f012b28b00c00805104304b1981882c50780960a33090e817b01017c23430d85c0710df0de19185d00010983c0ad1500b60b411a85c00035d82585585082e85a0562ec21506308535924605785920d8291cd1e583912b28b0aa0432c785b00082535d8558508291cd18c1e525b34a,
0x86004f18b8583000a909508f24801e86212b00c0aa11614606005112986300035d82508f09507918c05529103702f18e0a81072311ae2bb0740603262ed2dd8610b00b211c0af8620008252dd14b15f0b70b315e86100082535d82e85a20d24e8598508291cd18c1e52ec3590931ce85f05405529115d2bb18e0a81920231980e584c86000035d8258503591ce2ec09109385582e85a0562460578291cd18c1e585e03d03e34215d14703183f3520bf12b00c85f00035d82585585082e85a056,
0x86b00086635d8252fb2a629e8688691e433118c1d71ee2be2ec29f03e0542f72b12aa02602535c16e29b13f18f20a0881ae30a0600e22d309407f04710b86a00086705686900035d8252fb33118c1d729e2a52a003e27515d05d32586800035d8258662fb33118c1d72ba03e0542b11b734f06286700082525e2603602fb8660008258298642603602fb86500035d8258291e582e8508632fb82f36304f1ce3361dc2a283f0561d686400035d82585585082e8291cd18c1e585a20d056246057,
0x2d616b16a2d81ec22d26a2bc06333287100035d82502586d04f29e1e61d92752a618f86e86f2a032505d87000035d86682504f0412c829e05e1e41ae0460602bc31b33220c01986f00035d8258661e62a62751d919325b05e2461e404604e26a0572020ac2ed13e34d08886e00035d82586629f29e2fb3312a618c1d786c8331d903e1b786b28102586d00035d8668252fb33118c1d72a629e86886986a1e21d915d18f0251ae06086b03d2bb2d309409808e0210eb86c00029f29e2f72b1035,
0x2711551dc15d25b18f3312a62be18c32127586e05e0261e41ae04604e06013005387633210a2c707a87700010b10c07987600082535d86686586d04f0411b929e02587018c3312a21e70cb01987187426a06387387205325c05706824724623736305618d2ff3502168750008258663312a204104f22d04602a1e83502312ee0560351631d61641932d721387400082586635d18c3311e706333287205325c2c705706807308d09710e87300015215a24a87200035d86682504f0411b92ba2c8,
0x22d04602a14709d05623e32505787e00086586d04f1bb04602a87c2a62be22c87d00082535d86686586d04f1bb02a04622d29e8772f517203d04129f1e62a21e71dc33718c17320b17426501f23118724803535126887c00082535d86686d04f0411b929f29e0630f487802586e18c3312a21e720b1742461870578791d618f87a0a70722bf02300e8580dd87b00082529f29e2ed2e507a87a00082504f35233587900086d1dc1302a602601929087800035d82586686586d04104f29f29e875,
0x8720980860800240190e488200035d1d786d28f00a18c33136325922e1e729f29e03c0cd2f91e91a00400cb01988000d02523414124a8810008668252590502ff33222e03c28f00a25c26f04a2de3431902ed29c07088000035d82586687e1d718c3311e786529e2a286d29f1dc2ba0250562461d405735204625c1d82482bc00a02301f2b61ae19580c1670601663330cd01c2f98723321e92c827a87f00086682586586d29e04f0411b98772f503d17287d06387b0f48781e22c82bb31b094,
0x88800082535d18c3310622100603521ae1d800a88700035d8251d718c3311e729e2a288536309308c1d82ed87a35209811519321e88600082535d88409809730b1480563521d488500035d8253052ed0560921d414835288400086635d82588287e1d718c3311e786529e2a286d28f05036300a2172ab1480570560920971ae2ed14a06002402526f2dd18d0a812488300082535d86687e1d718c3311e786529e2a286d87f28f05025936300a2172ff2ab1480572b60561671ae1660608812e1,
0x8898651d422902f02c1a318e18f88a88b16588c2100563172b002402512488d00082535d2e718f18e86529e25b34a2a232319133118c1aa1e90042f92301a80d90190221592b006402512488c00035d8661d184c2b52c105619125b88b00086682535d88922902c1a318f02f1d486529e22e26302a15505610102534a2a032518b1c505d18c0031ad88a00035d86586d87e88826a04602a22988900082535d86687e1d786529e18c3312a28878828831dc0258860570683341bd2371853081f2,
0x19207d07f29111718c29918a2c600b89600086682527b2e12712bb07e09333b3002ed21907a2eb89500035d1d889329e8908918922110e307307a1078940003312a62be00123089300086629f29e3460752e58920008258662ed0e434689100035d8661482e10960860e489000082535d8668890521d805186529f29e2ec3591482e10840960803040372e20240190e488f00082535d86688986529f29e88d0510521011d80463592ec1482e10840960803040372e20240190e488e00035d866,
0xf305689c00035d82525b1d829e15c13115489a8938908920e30a987a2c60a689b00082501901825030306089a00035d86682588f0468890521d805188e86529f29e03702f22a3290578960191ff2be2e800b0071a706315222412f18e01889729911e03b1338980a60793008990008668252ff29c27c0702ed89800082586605115a22400b0520ca01f32808a2092ed0bd0a60700022d923d03889700086635d82586529e88e88902f22a0572ad05205132903788f0461d829f893894895080,
0x8a58a42502e806388700b0071a88a600082589318c0010022c60bc00b01f1cf8a50008258938a18a318f19300b2c62bf0aa0231e08a400082586689389e8a20231cf89f0aa0a13001e02ff0938a300082586689335b0bc00a0aa1952bf30001c0a60b92ff09f8a200018d19000889e89f0238a01950b901c8a100082586689300a1912c62cc3460a60e82e10988a00001960ba01c89f00001f01e19689e00035d86682505706806a2462370f30020563312a289d00035d86625b89b05706a246,
0x210562a28ad00082529f29e15212a02422e2ac1040398ac00035d88e88986529f29e0510521d888f04689d8a60240258a93312a62be18c0021ff1ad06735c18f1ae8aa06022412f13002202e24c80c13201b13527307009a2e58ab00025b0fd27124c8aa00035d8258658a60250248890521d805129e2a28a78a82c61cf00b8a900088715a1520a88a800082535d8658a60258890523001e00930921488a700035d82586529e88e8890510521d889d88f04629f89989c2ad15c13115489a893,
0x8b300035d8258af88986529f29e18f8b034a2a22a032333122122c18c02c8b11ad05d32515503e04f2a58b200086682529e2a233134a25b18f00331c21403904f2a58b100082586635d18f18e05e0560622ce31612401f3011231ea00a1ad8b000035d86682588986529e88e8ab1d422906706902c1a318e18f8ae2ce12401f12300a1ad1ea0023013313162a20568af00035d82586618f02c02f29f29e0248ad2b00d22bd02a2a634a01c15533420b0c701f1720360cf2f58ae000866825317,
0x2c80a78b700035d82586529f2d22a68af29e05705d25d33401e0cf12f03d8b600082535d8668af88986529f29e8b28b305e05620b0623161722082ce3012f51ea1ad23718c3318b41fb2310f50f303105721c23500c3502340cc25d8b500082535d8668b305e0622ce0563163011ea1ad18c33123786529e20b1722f58898af2088b229f02c21d19d00c0362340f505726325d2ac8b400035d8258b288986529e34a2a22a032333122c18c02c21d1c40030221ad06705d1aa0d92ad00901b238,
0x2468af88986529f18c8b902f02c21d19d00c0360312348b68ba8bb0252b215c02a21a0ac34622e2c88bc0008258668ba2d40bb0a71411e03588bb0008258663002dd3588ba00035d82518c86529f8b51e434a1ae0602d22a68891fb2310378b823400c2261d501e05d3348b900035d8258668af18c2310312358890371fb8b51e434a1ae0602a624686529f29e8b61d500c1522d404b03d00400712301e8b702500d0b901828809c3002dd3588b800082535d8661e42a625c2b230022e21a09c,
0x3e8c500035d8af88986529f29e8b58c318f21a1d632b03e18c2ac2740258c400035d8668258b51e434a2a68af88986529f29e1ae0602d28bc32b2c618d1ad05d8bf8c20540551301522d322415a02504122f09d2c80a730087a8c30008251e42a68c13002dd0940981468c20008258bf0a78c02d32b204b0258be8c100086622e04122f2c809c8c000082502f02c8ba0a78be0252b20418bd8bf0008661411e03588be00086682522e02a2c82bc3328bd00082535d8668b51e434a1ae0602a6,
0x8cc8ce3008cd8cf0000720880821098ce00029f29e2e52a107a8cd0008660e50de07a07913730409918b8cc0008661e42a61472bb0890940e58cb00035d8258661e42a68c52462ec8332ac2b203d03e0572bb1470880941dd8ca00035d8258668c518f24602c21d8c82ec8332ac2b203d03e0572bb1473580881c18c900086622e04102a0cc03d31b1930ac15c1372a10570821588c800082534a2a232302122c2060d202c8c700086605620b0622081722f52ac0cc0418c600035d21a1d62ac,
0x7f02c23c12a1178930602a28d60002ac0cc0418d500086682505205105403702f2718d32bb2e133b07e0930c42192eb2be0793008d400035d82502f05205119208007d07f29123c11718c8932c62a200b18a8d30008258668af88986529f29e8c40240198c78c61e48c52a601c8cf05405503702f23118c2c68d11472bb8cb07f8d20008251e42a61930a78d03008d100029e8cb8cd0a78d000035d86682529e29f8c68c518f1ae0601e42a68c98ca22e04122f0cc2f503d1720f41741878cb,
0x35d8668898d20518658d901922405229f29e06206934a2a22a03232ad3311ff05d18c1ad00200319015302219c18e19123c02c2b02c40460380fb8da00035d8258668898d20520518af86529f29e8d88c634a2a22a03232ad33189323005d18c2471531ad0570220031ab19c0041912e73140460410fb31d0388d90008d48d58d703e8d800035d8258660383302461870520518d630f2ba19217434a2a22ad22589305723c1c102c3588d700086635d82503805205119308107c07e33b2c4192,
0x2d212f2d313002201f0462ce32805d32d8df00035d86686529f2be8898d20511ff8dd25b29e33020b2460528af03e03830f1ae18e23902c2c22c415935808a08d0221c11310578de00082535d8668898d20520518af86529f29e8d90192248da8dc03e03830f19208007d07f1170602a22a03232ad33123905d18c02c1ad2c41908dd00035d8668250512240522ac04604f04127131b08107e8db2a206011707f3132e13002e40798dc0008662be1ff0cf02201f3263282e130408a8db000825,
0x528af03e05103830f8dd8e386529e01921108626b25b33020b24629f01c0e50de8cd09409807934d3041120578e42f10b50b12f38e500035d14d14c0b88e40008668898d20528af03e05103830f8dd25b86529e33020b29f2a62be8e10198932301538e206012918e09d2200e40ab8e300035d1ae8e018f1558e200035d8dd25b86529e8d233020b8af03e88905205129f8df0601ae8de18e18f1218e020015b0a58e100082502201f2a42d58e000082586686529f2be8898d20511ff05229e,
0x1f0232d52a48ea0008668e38898d20528af03e05103830f8dd86529e8e701926b8e818e8e68e90008258d20388af03e88905205112912a18d00b23b2e73198e800082586635d8e38898d20528af03e05103830f8dd25b86529e33020b29f2d22d313004604101f02331b33432832605d08a0893042a113e0928e42f10b12f214e0b88e70008668258e38898d20528af03e05103830f8dd25b86529e33020b29f01921109d8e51970ab00c2a12c624d01f0230bc1950038e600086635d8898d2,
0x6218f1ae8ef0008668898d20520518af86529f29e8dd8eb2ac04604f04131b8ec8ed34d0708582d98ee00086682535d29f29e2ac04625b0520512e52a18cd0770780743002e91c32d93312be02289209018c09b1322ea1342023190600191aa2098ed0008668898d20518af86529f29e8eb2ac04f04604131b8dd05215b0cf85889202f2a11080748ec0008668258dd8898d20528af8658e38ea15315b3598588cd3008eb00035d8258dd25b86529e8d233020b8af03e29f8e90601ae18f155,
0x8f700082586635d2e72ec8f18f38f534a2a22a533103d33d18c2242e20690360311aa34209f2e11120808f600035d8f10618f42461ae05a18e18f12105105504b1068f50008258662ec05626904303d3428262ab8f400086682535d8f103e0542a52f706105f0368f20560f52ab05a3592478f300035d8f12461ae05a27422218c1ad8f200082586529e29f8898af8d20518ee0240258f025b27104f03e2a58f100082535d8ef04f2692d30601ae18f2741cc18c2a61cf8f000035d130155060,
0x21d824704c05a1058fd00082535d8668fa2a205f1ad3341f219018530828314504b3128fc00082535d8f118c3312742a20618871d322404b8fb00082535d2fb1d733118c8fa00082535d29f29e8f18f62fb33118c8f803e0541b705f1bc1ad04900222224705a8f900035d86682529e29f8f62fb33118c2a62e72ec8f18f706105f1bc1ad16818d1ea1c63012763072870228f800082535d8662fb33118c2a62e72ec29f29e8f12a503d2242e233c0310693421aa00409f0c01121930802bb,
0x35d0550371ff0ca32304f04a06105f10390400002402590029f29e04b04c02c9020371ff0ca00d25903b0c69030008252248f190132306105f0628f290200035d8258662248f123924318e19205805a1ae06234a0fd22c03b03830f90100082535d29f29e8f18f98fa8fb8fc3312be2218fd2a58ff04c02c1d822900203823d90000082535d8fa8fb8f18fc3312be2218fd8fe2470d40023590221ad2c306c03614a1480960780810e28ff00082505805a1058fe00035d8258fa8f106105f1ad,
0x290d00035d86682502402590029f29e8f190390490690834a2a222b18c9091ad06c90a0fd90b05103804627e31a32e32490c00035d8661e422e22c0671c602a18f19310125831b04190b0000360520500c990a00035d8f118d00200324728f05a1c612b05290900035d8f106105f9072468f205a05210690800082586635d05f0610620562ce3160f230105a1ea23790700082586635d8f12be32306105f3349050563160f230105a1ea23790600035d8258f12468f205a352106905000825,
0x86635d8298f105f1b51e504104f2950d022d01735035b20d1ce01e91400035d8f129e29f02402590090c91005f91218c90d1d71ad04f90e91122204e91300082535d86605f0613312743341ae2801850561f21903082da91200035d1e61ad2a618d1c691100082535d86634a32322b18c1d704f04190e90f04e1e422c1c602a18d1931ad31b06703d1b691000082535d86690d04104f18c34a2220fd1ad90b03d03804631b30f19319212190f0000530350ca90e00035d18c8f106c05a1ad247,
0x24605a12b1d829990e91c00082504c21610291b00035d05f2801ad27418c91a00086635d8f191825b05f8299179151b51cd31601e3011ce1ea00a28091900035d8258668f191382991724e34a05f9159161b52ec2e72fb01e28782791800035d8291cd18c23f1ca00d00f1b30671b501219618d18f2371ac05891700035d8668259138291cd18c1e58f105f1b501201b02091291418b9153162ab3018581ea30028024818f89e91600035d8298f105f1b50611cd20d05601e1ae1ce00a915000,
0x86635d8258f105f0610620563169211ea3013342ce30702192200035d8668258f105f06191f28023731705a30392100035d91f8f12461ae1d41e405a18f2a632f1e61e718c25c27892000035d8258f191825b05f91902491e3342ce2a60621e491c05227691f00086635d8258f191825b91929f02402591a1f01ea29e05f06117a3013093160561ae27418c91c91d1bc1bd27604f91191e00035d82524605a05204c10690410291d00035d8f191825b91929f02402591a0611ae274003002,
0x2f416018991f1ce00a9288432fb1e734725c03592900035d8668259269273312a229e1ce1cd1e515b24835985830092800082535d92691f18c90d2ad29e8291cd92700082535d91f8f105f92224605a92333492518c1fc1ad01e00200312592600086635d8259248f105f9233340619221ae91f24605a30331791529f18f18e89e2912b213118b92500086635d8258f105f9233340619221ae91f24605a30331791529f18f9202761e61e718c24889e92400035d92224691f8f13312a61fc923,
0x29e1cd92c06c05a1b524723701300a18d1960119283528432052fb92d00086635d8259273319262a229e1cd2f416018934a91f8f192992a3340671b317692b2b91ef1ab00a19b1a901501828e2fb2b220725592c00086635d8259269273312a218992a3340672f416016182829e1cd34a8541b625527092b00086635d8259299269273312a22f416018929e34a91f8f101301119618d18f19b0140182e800b2470581ac0671a900419729600929392a00086682535d9273319262a229e1cd1e5,
0x14193200035d92d82586682934a1ca06b1b517a1f030925b1902a20131e593006d06527104f2ec10434604314393100092d35d86682582934a1ca06b1b517a1f030992f10210404b93000092d35d86682582934a1ca06b1b517a1f030925b19018d2a20131e504f0412052de05134631b11307e92f00092d35d8668258292a234a1ca06b1b501317a1e525b2fb25204f0410651dc0d005a23718d1f01902053092de2530463460d11b611301606307d2dd92e00035d8258f192634a9273312a2,
0x1ca06b1b501317a1cd18c1e525b18d1f01901963090119341c62052ec93584331e19193600086618c3462de04303134823119d02c93500092d82535d86682934a1ca06b1b51cd18c2a201318d19601117a1f030925b1902530512df31219207d1df2912c409802c13923c0a993400092d86635d82592e82934a1ca06b1b517a25b06a05723718d1f019030993225325a93193300035d86682592d82934a1ca06b1b51cd18c2a20131960121e525b1c620505410404b0d22c410201407e07d06d,
0x8663040e90a901812293c00086600c0aa3040e90a901820093b00082535d1e50548291cd34a25b07b9391c51380aa93a00092d35d8258661e504f2ec0548292a234a1ca06b1b50131cd25b25305134634028401401825184b0a920012200c93900092d35d8258668292a234a1ca06b1b50131e525b27104f2ec28c0549370512df19235823b02c93800092d35d8258668292a234a1ca06b1b50131e525b27104f2ec28c0541cd1c50aa13809130484b31e19193700092d35d8258668292a234a,
0x2df10204b94200035d82586634a1c58291cd25b0aa13809530484304c1912c294100092d82535d86693d34a23f8299331b300d92e2a21ca06b1b50131cd1e525b2530440479340462372ec05a28c31327193805407c34001493f0aa93b30408594000086693e30493c08593f00086609807a2e10e10a901112293e00092d35d82586634a23f8299331b300d92e2a21ca06b1b50131cd1e525b93623705a27104f0542ec28c93a93725305134634031301493b93c0982e10a920112201893d000,
0x2a23232a505c05b33118c1ad18d1ea00200319028f94494525305104694694702c9481c21be0841c394900086635830f2bb2e11682030933010212cd9480000c423c24324103105a05712612700594700003702f0c494600029f21420694500092d35d82529e2a233118c2a005b1d725294400082535d86634a1e58291cd23f18c92e9331b317600d93d2b91ef94094294103502b23194300092d35d8668258292a234a1ca06b1b501317a25b1df30008028c06d05a1a923718f1f0190205309,
0x842c894e00092d82535d94c94a8292a234a1ca06b1b501325b94b27191794906d3030141cd18c1e505303590e2243470110692512571ac0469341b694d00092d82535d94a34a8292a21ca06b1b501325b94b27191706d1cd18c9492fb3450fc29103718e2311ac93494c00035d82594a1e594904f0540fc94b00035d92d82594934a25b29e29f2a09442a23232a532505c05b94633190a0fa18c0411ad18d00200328f24194527102c05106d12832494a00092d82535d34a25b94329e29f2a0,
0x92d06b23795d00086616d16e95c00086618018295b00018f18d95428095a00095317395900092d05c95205f9580009548259512a23310039570009548259512a233100295600095425b19095500095292d05c8259512a233118c35d1ad95400094e2f595186617225b1871759530008259512a22a92a39520002f495082886629495100029e2a78661712f594e20d95000082935d1cd94f00092d35d82586634a25b94994a1e58291ca1cd2a206b1b501394b27191794c04194d25c1df300081,
0x571aa96300082595135d2a233118c2a93233159561d702f20624105296200082595135d2a233118c95e9601d705595f96100082595192d86635d95e95628f2a233118c95418d95205c05b95594e25b03d04195f1d91b806d04531b07e08111496000082595195e95628f2a22a995418d31594e34932395702f22194505223c22018e95f00092d82595186635d95628f2a22a99541ea18d95205c05b31594e34995795525b21404e03803c3122df1451c319204194823c1b802c95e00035d246,
0x3d03c1721d420b96900095182586625b94e95495731534918d96703d03c03a25896221431c03996800082595192d86635d96395418d95205c31594e34995525b9650259663122df14519203e12196700082595195418d31594e0380391c696600082595192d86635d2a22a99619632e296425b2242e733118c95418d95205c05b31595795594e2041aa0041a806d1c50383122df11407d96500096203596400092d82595135d9612e72a233118c95205b31594e3493230190262300d30d8004,
0x82535d1d405631606b1e518d1ea3012ca2a62be33118c0031d794596f00092d35d9688668251d405631606b96d18d1ea1c63012a62ca96e00035d92d96886682596a1d405606b1e595d96b01996c06d28005a31730396d00092d35d1ad18c3311551b218f0651ac96c00035d82596892d8661d406b1ad18c0562101e529f2d291a27405b0ed1a304096b00082592d35d9688661d405631606b2102291e529f0250242ce2d230105b1ea1ad91a18c2741a304002d0ed96a00086695135d9682f5,
0x8250680572ca95d3021ed97700035d95192d8259688669749699730470511d718c3310cd1e78fa04e1e529f25c03415105b05c2ca01a9750563100bd27a95a0ed9760008258661cb0aa2ed13e34d08897500035d92d9730511d718c1bd95806b05c1a528918d18f1b91a204097400092d35d9692291d406b96a97296f9711d297300095102e0302b197200092d35d82595196a1d406b2291e529f96996e96f1ad18c3312ca28d01f02a97034c0c601a9710009510330340cf97000092d968866,
0x86635d92d96997a0532b10122f703605104b02001b2e704319689e0ce2852862461d08fe28997e00035d9688251ad18d1f01cf30928397d00035d05104b97a05327421c97b00c0091ad0ba18d97c00035d9682740bb18d95a1ac8bb06097b00095135d8259691e529f9730470511d78fa1ba18c3311e70cd97802e28f22a0579791bd2ca04a01b25c97a00092d82595806b05c1a52b400b97900035d9518668259699730470511d718c3310cd1ba1e597416c97797602501b1dc2ca958978000,
0x2b12a62a92be3318290262f71ee2aa95c9812461e405186d95806d8fe1bc30702d20f02298300086695196882596997a0532b11850120202f79802a63318290261ee2aa95c9811e405186d95891a1bc1f230898200096882505606216f2d298100095182592d96997a0532b102001b0432fb04b05197f06b21f0680fe10506598000095182535d92d8669682fb05104b96997a0532b102001201b17a2ec04397d18c97c0241b397e18d18f95a83395d1ac28c0570653580fe26c97f000951825,
0x15519f30135098720c98b00092d96886695182505198804b98597a05304396995895a06d19f9890569073160f235005a95d20c1ea0263012ca98a00092d35d06d24610605a98900095182598597a0539692b198298798695895a2ca1c62a698800035d96802529a8291b518d21e98700015515d83398600095182535d92d96897a05396904f2b19829832fb2ca04b05195806b05c98418d18f83329a1ae0650601b28be24998500035d95132b1a518c98400035d92d82595197a04f982969053,
0x430560623169913011ea95d28005a3173030120ec2a405b99200092d82506d9582ca3072ce02199100092d96895182586635d98e98597a0439691b906598f06b05627531618c3312fb0cb2ca87935030119f1ea18f1ac99000092d35d98e98597a0431b90652891ae18c18f1d998f00098597a04305198a98c98d98e00035d92d0ff1d606518f1ae98d00096886692d35d98a98597a04306b0560620ed05b06598b1ad1ac18c18f18e0c298c00086695131698a05198898597a04396918d1ea,
0x2461ae18e9952ca3072a62a92be3318290210221fc02591a23a00299600035d92d82586695199006d9921ae1f324605a95898e98597a05304396917a9931f03091b805b9942a41862f010631c04727631a3440871e12de07a0822e599500035d99099224605a98e97a0532a93220121e725c99400092d95196835d82598299006d9921ae18e24605a95a95898e98597a0530439691ad18c3311e70cb25c29a01b0122740d189e26702422d0462792850c399300096886682592d99006d97a053,
0x1a518c94f1d71d986d04f99f00082535d96899c1e72be33199d2d20620601ae2a418e02223823a00299e00082592d35d33118c1d78292a60210260192a42b229206d04f27599d00092d96882599806506d0602d299999b99c00082535d99a8291e52fb04199b00035d86d02404125c1d799a0008669680ec0560fe82f01902412e99900086692d9688252a418699706b0622ca2d202199800035d8258669961ae1f32f010610535804e2e107909508f11099700092d82535d96899095806d992,
0x9a69a700082535d96899e9a42a49a00621ae18f18e9a59582ca2be33102102223823a0029a600035d1a518c1d71d90549a500096892d35d9968258669a399e06506d0609a12d218c3311512fb1e72ca03506b9791e51d428f01902435204633f13d2ed3469a400092d82599f9912d29a00659a118c3312ca9a20689a300082535d9a118c3312fb26726a1db03f9a200035d94f1d786d04104f1b99a100082592d2d29912a40211e62ca18c06b1a51a418f9a000096835d0620602461ae05a18f,
0x99635d8259aa05c06b95818f18e1a598412a18c05294f26e0199ab2c61cf9ac0060020bc9ad00092d99682535d9aa06b05c95829d18c24628f23c2b22bd05702300e1aa1220040032339ac0009960218932bd23c9ab00082535d9962ca33182918c1ad18d0020039a99912ce02126e22018e8ac12a0522bd23c9aa00096835d8252ca33118c1ad0022be0620601ae30718e02102223a9a900035d96882592d9a705b05c2ca2be33118c9a11ad06d9910023070620210221ae23a18e9a80009a3,
0x222382000029b500082592d35d9a89aa05c06b2d29ad1ae0659b32a62be33182902122029818c0030191aa2c02330049b400092d82599686635d05c2d206b2469589ae9b00370369b128f9b23001fa2e130409608a1df34d1c001902403f05712e9b300099686682533f3040792152e69b200092d99686635d82506b2469582ec2152e130409809608a1df1c00240572b29b100092d82599605c9580f90f828f9b000082503703612e2b203103f1a19af00097918c00194f1c80199ae00092d,
0x9689969b829f2a93221e52ca18c95806b05c2891a518d18f2321ae19a00e0601b22492d38ef04f9b900035d99682596892d9a89aa95806b05c2469b40602a41ae18f18e1a598418c05294f9b52c61cf02502300e9b60179b723300100423c1aa02f05706312215c9af09b1569b800099600200323c12202f9b700035d96892d8259a89aa05c9b40602a495806b1ae18f1a518c9b51cf00e02398418e2382000029b600082596835d92d9a89aa06b95805c9b40601ae18f9841a518e2a42be021,
0x9bf2f528a22817202c95920b20d9be01a9bc19905a8fe98915415c3190a19c00009b935d95132218c0120110cf2b118b9bf0009b935d82592d99632218c29129f1e50120112a91ca01a1b31990571542b215c30304118b0a10650fe23c3199be0009b992d35d86696829f01124595d1e50123222a918e00c2808431220549bc19b1c92d101a0650602851b32080570561a69bd00035d96899692d32218c2a900e8ef0171b296c28906b9bc0009b986617a9bb0009b98661859ba00092d35d825,
0x1af28506506d1a79c400099695135d9b992d86696832218c29f1e50120119c000a2808439c103702f05429124f2319c20c59bc19b1c92d101a06506000b2852081a70569c30009b996899686692d82535d95132218c0120112a929f33003895917420b30f1872890a83001df1fa0960e79c200095196892d9b982535d86699629f3229c000a84328095d18c0122a99bf2f517295920b20d28901a1b305715c25c3001df1fa0962e19c100035d8669519689b995d32218c01201129f2459bd291,
0x9c51542b215c25c18b9c70cf89e01f95a0ac1e09c800082596895199686635d3002f51729591741870e508708a2e12df8580381d49c70009b982535d86699624633194f1e51ca01a1b30572b215c25c18b3001df8580962e19c60009bb9b982596895135d99686629f2a932201218c9c31ea1f030130931605620d24601a1b30579c49bf2b215c25c28a18b1df30f0969c50009b986696835d99682592d9c31ea30131605624629f2a920d01a1b305718d32218c01201103702f29124f18e2d0,
0x8259969682233031520609d10009b992d9c63319c59cc01a1c722b1e405b0529cf9d000035d9969689ce15415c2230da00c15289a0602511ae9cf00035d82524605a0579cd2152ec3008cd0a920328f00e2719ce00099686635d2e130409608a0981c09cd00092d35d9519c62463319c59c805a0572899cb18b0521d48ca9cc0009b99688669511b401f0cf2f51729591741879ca3042a10911f99cb0008669969c90988cd2e12159ca0008258669963001dd21508a2e19c90008259519b9331,
0x3319d606b05620b3161723012f51ea2ac18b0cf01e89e01f18f95a1951ac0180651b29d700035d9519b99c52469c69d09d518b04c0528fe1d41e48ca01a9d600035d92d9b98668259512463319d405b0652891c72a405a01a01e1862b215c0cf9979c79d50009b99519688259968663312c69d201a01e0cf2f51729591741879d32b215c9c787a0982e10930a62bb28f9d400035d24605a0579cb9d300082592d35d3312c62461c722b05c1ad18d19600e19518e9d105a0571a81aa0049d2000,
0x5709f1aa9df0009968662e130f2df28f27e0a29de0009510e60e50de0799dd0009b935d95101e01a9db0cf9d718c9d89c51d48ca03e04198d9dc00035d9519d718c9d89c504c0521d49898ca05004298d9db00086635d92d9b99519d718c9d89c59593161723012f51ea2ac1ad95805c9d901e0cf0360522729da00086635d92d9b99519d718c3163011ea1ad05c9589591722f59d89c51e40d705201f0cf9d900092d96835d8669b906b0561ad3161ea3019d80009688669519b935d92d9c5,
0x1ae09a1861f318f18e28f2f012a1000639e400082535d92d9d82462ec2b20571aa9cd84c2150930911c105b0791119e300096835d99686682592d9d718c9d89e01e40522461fc9c52e19e10382df9de07608b2ec13b1f905b9e20009689519b99ba92d35d9d718c9d89e01e40522461fc9c52ac0cf9de01f3080d71f205c1ad9e10009b98259519689968669ba35d9da9d718c9c52a601a01e2c69db0cf2f51721741879dd9df08a0872df3080381f29dc1ad9589e000095135d9d824615c2a1,
0x96835d0209d826e9e92a61cf33e18f0601ae9ea00092d35d9d81cc0d718d05c1ad9e900035d92d9689519969b99c59d718c94f9d82469da9e01e41fc0529e29e30469e59e718707d07f0801921741173300650600cf15201f0190db9e800096835d92d82518c9d81e42461fc9e304694f8929e605b05c21526d8cd08c1c29e700096835d9b982595118c9d81e42461fc9e30460d79e401f2e62a109a09b1229e60008663042ff08a9e500092d82586699635d18c9d82150930918580651112a4,
0x89e0ba9ee9ef07908f0a99f009308c1139f10009b98669969e801b0209c50e084c28f2bb0a035823c02c9f00009b986682595192d35d33101b0203000930850ea84c09f0468582b40ce05b0381be1d209e9ef00099686695135d2e130408a0980960e60ea1c307c9ee0009b999686682535d95101b0209ea18c3319ec2e13049e508a0980463001e028c0e58330241920bb9ed00082595118c3319eb2ec3000790a92e528f2719ec00092d9680930851e007913c05b2152cf0569eb0009b9825,
0x9f433101b02095a06d89e0ba1f19f50241b39f69891ae02c18e00a23c9f700096886695105620b18317295b2f52ef0ce9f600092d9b999635d9680209c501b95a0ba89e06d3312519120bb1ae9dd1f60629f50009b996899635d92d0209d826e1d42748f01ae06d9f40009b935d99696802018c9d826e2461d48f091a05a0031d59f30009b992d35d9969e80209c59ed95895a06d9f19d826e1ad2461ae18e27412100228f23c8fe02d9f200092d9b98259c59e89ed06d95a95801b02018c331,
0x35d9969f90379c50209fb18c26e2e20ca2990509fc0009b992d35d96882501b0209f902f0379c515123129105c18e9fa18d1ac26f0600c825a9fb0009b986696835d92d9f929118e9c503715105b01b0200ba11f00526f1ea3013160561ae1a706d9fa0009b99969688669519c59e80209f803604c0529f318b19d2e22f718f02428a11f9f90009b999686695182535d9e801b0209c59f29f33319f49f79ec2e130408a0980e50ea30028c1931920240bb9f800092d9b935d9969c59e89f29f3,
0x1a89b300425a120a0200035d9b99bb96882592d866951a0001f18c9d824694f9fc9f90379c595806d05a1fc1ad1ae3032a601a1f01f318e18600e3099b72f022191b28331c0520f70190429dd05b15731d0822e5a0100099692d96835d9b99fd18c9d824694f9fc9f90379c50ca0199fe0529ff15595806d1fc1ad1ae01e9b718ea0000035d92d9fd18c9f90379c518d95a1ad12c05c9ff0009b98259969d894f1e42a601a2c628295a15d8d19fe00035d18c9d89f92990540521d49fd0009b9,
0x510425a9de11d0bd19201a3541cb057a0600035d9b992d9688259f9a0429118e9c503715105c05b02f2313319fc94f9d82c69d21ad1ae01a18d06d0601a825a00411da0500035d92d9689969f903718c9d89fda0318d18f95a1ad1ae05c0600f9a0400092d96835d825951996a009fd18c9d89f902f0379c5a011d6052a021ad05c0f90601ae2a418e21923b038a0300035d92d9689b98259fd18c9d8a011d6052a0001f94f9fc9f902f9c50020039b724218e2be00e1ae32719c06506001a,
0x96892d35d9968668259519c59f9037a0415105c02f23129118ea08a0718d1ac06025a26f0f495da0524f0523319fc1d230f1040411920a823631b30000509d0720a711d1082d0266057a0900092d35d9689b986606d2801ae1ea056301316a0800092d35d8669968259689f9a0429118e9c503715105c05b02f231a061ac26f0600f425a0560bd1a7005a0700092d9bb8669688259b999635d9f902f037a0524fa0429118e2310529c515105c05b3319fc1ea1f03013093160562461ae1a7060,
0x33003817430f187098891a10000a0a92d35d95a18f9a19d80651aea0f000a0a996866968a0d0560629d82dc18c24a331a0e00035d92d968825996a0a18d95d95a18f1ae0650609a118c00c3312fb24a8729a20571a6005a0c26f1b9a0b03fa0d000a0a9a118c3311e799999ba0c000825a0a86699695a9a118c3312fb1b90410421a1355a0b00092d35d8259519b99689969c59f903702fa0433115123129124005b05c18ea08a0718d1ac26f06025aa090380c601a19500e1b28ef016a0a000,
0xa0a3311e71e6a080a4a1324605a06d094098118a1400092d9689b9a0aa119968663311e706b0560623162dc0f130124a0981ea95da120bf0f403405a2b3a130008259969688669b9a0a0563163011ea0622dc2fb26f28f2590509e5363a12000a0a92d96882586699618d95aa0ea0f18c3312fba1006b0560620c30f400b28fa1100082592da0a35d9b9968996866951a0f18c3311e72fba0e18d95d95a18f1ae2890601529a2057a0c26f27f1b91dc0f404104201f0201e51d497501901a0ce,
0xa0aa19a1b1d986d04fa20000a1c35d246a1f000a1a2bea1e000a1a2a6a1d000a189d8a1c000a1835da0a1d7a1b000a18a0a1e6a1a000a1894fa19000a1718ca1800092d82535da11a0a9b99513311e62fb1e7a13246a161a521a05c82f27687904629f1bd1ba89e0380570cd01b01a1fd975a1700099635da11a0a86692d9b9825a132463311e72fb1e695806da0805a1eb18e00a0a428f0bfa142bba152e104e0320332781061b825c16905b0123062a4a1600082509308c113a1500092d35d,
0xa2ba2c825a0aa211bc801000a2aa2902ea2c000a289bb309a2b000a27996a26a25a11121a2a000a27a25a1e996239a29000a241f0a28000a23a1a026a27000a239b9020a26000a2218ea25000a21a1835d1ada24000a20968a17a1c35da1fa1d1fca23000a20a08a22000a20958a21000a11a18]
private def mask8 : Nat := 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff0009e37defc5f3eec3cdcee03802d822e500011928038040005ecb6b33fff0a300058000000080080010100053845408400100440044000300801000040110000000101800000003210200000000000100000031100000000000401a404380c250783c923647fa547e851a00fc7faf5d7ec0b6c1b5c008f07800200180c0004000400bc0000003000000000000000000854009c000000f400b40000000000000004000000500000000000000000000400040054005000340000000001200f0b4f00400000000000000000000000000000000000000000000069a000000000000ab0024020000000cb0000100520000810000111810200e00000101400000e00804200000000e00000000000000c000020004600000000000000000000000000000000800100001400000000000000000000000000000000eb4000a04a000000001a0004c000ab56d560010fbe80839f8d0140000006148901800080889f8d01100008000108000000000801180000000001010c000000000000000000000010108200001000002000000000000206020060000000000000000000000000000000000000bc0c56da80620000000000000000000000000000000ffffdcfffee60005976b8f8eb410fffdfd7ffffe34e0ff73870e940084424ac00e0000
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
private theorem batch8 : Consequence (([] : List Cl) ++ out0 ++ out1 ++ out2 ++ out3 ++ out4 ++ out5 ++ out6 ++ out7 ++ out8) :=
  extend out8 mask8 556 ws8 batch7 (by decide +kernel)

end R45Cert059

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 :=
  R45Cert059.closeCase R45Cert059.batch8
