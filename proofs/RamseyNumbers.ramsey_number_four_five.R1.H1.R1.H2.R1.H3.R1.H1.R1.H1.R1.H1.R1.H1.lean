import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1

-- Credit: @HilbertsProgram42, with OpenAI Codex
-- H1 of #308317.  The resolution checker and soundness lemmas below are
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
      OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 = goalFor data.1 data.2 } := by
  refine ⟨(_, _), by
    unfold OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 goalFor validCl sat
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
    OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
  rw [input.property]
  intro a ha hb
  have all : ∀ c ∈ base, validCl a c := by
    intro c h
    exact (List.mem_append.mp h).elim (ha c) (hb c)
  obtain ⟨v,hv⟩ := (hp a all (0,0) (List.mem_append_right _ List.mem_cons_self)).2
  simp at hv

private def out0 : List Cl := [
(1,0),
(0,512),
(0,0x400),
(0x4000000000000000000000000000000,0),
(0x40000000000000000000000000000000000000000,0),
(0x400000000000000000000000000000000000000000000000000,0),
(0x9000000,0x300000002),
(0x10059005000,2),
(0x6000000,0x10100000000),
(0x20086008000,0x10000000000),
(0x200074007000,0),
(0x30003000,0x200000000000000),
(0xa000a00000000,0x10000000000000002),
(0x400420015005700000,0),
(0x200000000088200000,0x40020000000000000000),
(0xa138a07800000,162),
(0x800420428004200000,0x10080000000000000000),
(0x82100000,0x21000000000000000000),
(0x2000600f000,0x100000000440000),
(0,0x80000000000020000000000000002),
(0x300100000000,0x200000000000000),
(0xc1000000000000,0x800000000000000c0),
(0x8100e1000000000000,96),
(0x22100e08180000,0x82080000000000f6),
(0xc0000042800c400000,0x10080000000000000000),
(0x408011054005400000,0),
(0x10601006100,0x200080000440000),
(0x200020600000000,0x4000000000000000),
(0x400000000008500000,0x40040000000000000014),
(0x280928608500000,0x800000000000000d4),
(0x50000000500000,0x40000000000000054),
(0x4081000088200000,0x200000000000000a2),
(0x80080000004c80000,0x8100000100000000),
(0x24002000,0x8100000000000000),
(0x1000600000000,0x840000000000000000000000000006),
(0x410000300109400000,0x2080000000000000000),
(0x814084300109500000,0x80000000000000054),
(0x4084300109780000,0x200000000000000f6),
(0x6300709780000,0x1000000000000f6),
(0x480104104800000,0x800000000000000c0),
(0x84010104148180000,0x40000000000000054),
(0x408430010dc00000,0x800000000000000c0),
(0x88210210821080000,0),
(0x20016001600000000,20),
(0x42840d500000,0x802000000000000c0),
(0x80000028408280000,0x1002000000000000b4),
(0x202021600000000,0x400000000000000),
(0x182108821021080000,0),
(0x20002060500e100,0x80000440000),
(0x808004c48404008000,0x20000),
(0x22060d580000,0x6000800020000f6),
(0x200028400000000,0x2000000000000000),
(0x26860d580000,0x20200f6),
(0xa0000200e08180000,20),
(0x404081120688700000,0x800000000000000b6),
(0x200020600000000,0x1000000000000),
(0x300200000000,0x80000000000000),
(0x20000240200000000,0x1100000000000000000),
(0x20000020600000000,0x1010000000000000004),
(0x4084300109500000,0x800000000000000d4),
(0x202028080000,0x160000020000),
(0x5100000000,0x40000000000000054),
(0,0x700f6),
(0x28400000000,0x28000000000000000000),
(0x2021438088200000,0x200000000000000a2),
(0x1000100600000000,0x4000000000000000),
(0x2000014c200000000,0x800000000000000c0),
(0x30000500000,0x1008b00f6),
(0xa1202120208280000,0),
(0x10020000104600000000,68),
(0x80000000008280000,0x12000000000000000000),
(0x1a0000029608180000,0x200000000000000),
(0x21402140240180000,0),
(0x8400000000009500000,0x20000000000000000000),
(0x828409500000,0x20000000000000000044),
(0,0x10100090000),
(0x20023001029600840000,0x80000000000000094),
(0xa400000000,0x1000000000000000b4),
(0x8616095c0000,0x2002000000200f6),
(0x2021821001c40000,0x200000000000000e6),
(0x821000000000,0x21000000000000000000),
(0xa0000001e000c0000,20),
(0x80000000009080000,0x22000000000000000000),
(0x20013021000000000000,0x2000000000000000000),
(0xa00000206010c0000,0x10000000000000004),
(0x80000829409080000,0x20000000000000000000),
(0x861619cc0000,0x2000000000000f6),
(0x3000,0x200000000900000),
(0x80000428408a80000,0x202000000000200a2),
(0x80000000801480140000,20),
(0x68000000000,0x4000000000000000000000000800802000001000000c0),
(0x20280000,0x240000000000000),
(0x40068000000000,0x4000000000000000000000000000802000001000000c0),
(0x800000206010c0000,0x10000000000000006),
(0x180000000048180000,0x10000000000000000000),
(0x8000007c6090c0000,0x2000000000200f6),
(0x342143c086300000,0x800000000000000c0),
(0x801005c080100000,0x800000000000000c0),
(0x280000028428280000,0),
(0x20086004100c100,0),
(0x8e5209cc0000,0x2000000000000f6),
(0x1000904200009000,0x4000000000000000),
(0x68000000000,0x4000000000000000000000000000842000001000000c0),
(0x20000005200000000,0x200000000000000070),
(0x2800000000282c0000,0),
(0x20000000000,0x2001000300f6),
(0x20000000068000000000,0x80200000000000080),
(0x8400840000,0x100000000000000094),
(0x820400c00000,0x2000101000300f6),
(0x2000a0008800e800,0x400100000000000),
(0xae0209cc0000,0x2000084000000f6),
(0x268001c06000,0x802000004000000c0),
(0x18000000000000000,0x44000200000000000000),
(0x10000820000500000,0x2000101000300f6),
(0x800000602010c0000,0x10000000000000006),
(0x18020000001c00000,0x202000000000000a2),
(0x800008e9209cc0000,0x7000004000200f6),
(0,258),
(0,0x802),
(0,0x804),
(0,0x8040),
(0,0x1080),
(0,0x8080),
(0,0x3000000000000),
(0,0x5000000000000),
(0,0x201000000000000),
(0,0x82000000000000),
(0,0x4002000000000000),
(0,0x2004000000000000),
(0,0x4004000000000000),
(0,0x1080000000000000),
(0,0x2080000000000000),
(0,0x1200000000000000),
(0,0x2200000000000000),
(0,0x5000000000000000),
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
(0,0x500000000000000000004),
(0,0x900000000000000000000),
(0,0x10100000000000000000100),
(0,0x80100000000000000000800),
(0,0x4800000000000000000040),
(0,0x3000000000000000000000002),
(0,0x5000000000000000000000004),
(0,0x9000000000000000000000000),
(0,0x101000000000000000000000100),
(0,0x48000000000000000000000040),
(0,0x88000000000000000000000080),
(0,0x1008000000000000000000001000),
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
(0x206000000000006,0)]
private def ws0 : List Nat := [
0x8708d1228cf0001c380306406380c18914701703d0618cd01301618b0d203a8ce0001c30d414a0430440511008cd0001c38038021a11b11ae1941a219a8cb04604704a0f61440488cc0001951a319b0f68cb0001c306306414880c00080314113d13f04380b00080380213913b03f80a0008038020260271398090008010020011361371380458080008010020010210221368070008011c21b88060008011c21b28050008011c219f8040008011c20058030008011c20048020001c219e801,
0x80100118518605c06406304a80d8d608c08d12316716607f8100001c217817c0910710720f48d60001c28038021c380100118518605c06406304a13900213600800b00600780813701301104303c03613b14904d8d303a1510f90510548d408708c08d1228d500017717d06f08e08f0ea8d40001c38011c200118506104d05c0648cf80e08f09009617813208d07b1158d300006d06c0ed80f00016315d07407517280e0001c280108908717880d0001c31c280104a05205419008f090096108,
0x17306b8dc00080180280313918600b00600700180880c1370160140308da1b11ae8d58db00080180280313900b0011370300021368070248d58da0001c28048038021c38011af1b019819900e1ac1ad19219300d00c00800b00600700200100f1a08cc80780918513602402818613904a06306405c0258ce0140158d50178d814f04303c15104e0518d408708c08d12316716607f8d90008018031c380218606313900118503d0d203a13b0130d404315004d0618100520540db8d80001c3802,
0x113600800b0060078e213a04304414f13b8d80128e30001c28021c380102500200113602480718518605c06406304a00800b00600701301113b0448e114f15103c04e0518d408708c08d80f12311d11f07f8e20008018021c200813b00118518605c03d03a8e018d0528cf1908dc8e10008021c38011c218606406304a09009108916381212312807a07811f8e000007608107f0eb81200007107211f17207a81100080100118505c8d38dc19080e0520581528dd0001c208f09009615b108,
0x8912581600015910808e8ea0001c28018038020020011361850080068e70280420411b11ae19419a81514404906119519b1460f80130651458e90001c304a0630640f58150008021c380118604a8db8e51b11ae19419a19519619b19c81417708819d8e70008010871978140008038021c38011c200700600b0080011858131860641390021368070258e30140191898d88e50001c380380218606406313901501614713a0610430441508130001c28011c3803802139025807186064063002,
0x900910371638f308c06b1230ed8ed8f40001c306406317c0710721150f212e06f8f30001c380106304a0520548168f181708708810881800008d09517c0e307d8f10001251220968170001c218d80d09009181112817c8ed08c0f00ed06b8ef0001c38011c202500200113603d18505c06406304a0248070080430368dd03a18b04d0618ec18d80d0900918111288ed0f00ea0768ee00008306f1158ed0001c380100118505c04a05205481615b1598ea0740950871228ec0008011c2090091,
0x8f813804503d18505c06302480700800b0258f60440121500d204d0378181538f90001c38031c280100118505c06404a0021360248070080130118f618706105818b03a81a08f0900961730e507c12308706a1098f800016416306908007512181a0001c38011c200200113603d18505c06406304a02480700800b0258ee8f41508dc04403a19016305218d0910898191281290818f600007107211f0f20868190001c38011c200118505c06406304a00213602480704d06181818d15380d8ef,
0xb00600704a06306405c81b8fc18914f01404503c13815101301104e0518d408708c08d80f12311f11d07f8fd0001c21c380180300100700600213680702481b06406318500800b03d8fa01480c1470190610d203a18b1500130451388fc0001c306406301501614a13804e0510450f881b0001c38031c280100200113603d18505c06406304a02480700800b0068f813880804501d8f918706105815003a0d281a01208f0900961730e507c12308706a1098fa0001c21c3801002001136006,
0x8ff08c80f12a1208ed0760f09060008018038021c200200113603d00680702481c14c04518500890214b04906105818b03a81a08f0900960e517307c9049050008011c390304c0ff05012308706a1099040001c30f78f105011512306a9030008021c280100681c14c00802504418b04d0610629010890870881089020001c30f704790018d8f10530548179010001c31c20f70470918ff08c1721238ed0730ed90000017c17a0718ff0001c304e0510f781c0001c3801002001136024807185,
0x1c200818b04403a14b05805581a09009616b90c0008021c38038010ff05004700681c14c00118506118702590918d15b05390a08708810890b00081708d17a07f07812390a0008011c209009108981618212205307108c15310f0379090001c28028011c300200113603d00680702481c14c04518500890504b0570f70470509068f190718b04403a81a08f0961151140e507f06808212890800080306118702518d15b0530540fc18203707815a9070001c38011c20f705004781c090091089,
0x80702481c14c0459158f19079160001c20918ff16108c9150001c28011c380380200200113603d00680702481c14c04518500890805f0ff04705090d04b05782017a91291318b04403a14b81a05507b12c91400080306118702518d10805381f9130001c209081e07103a10f91200080108c08d80f12708782000008e08f16f81f0001c38011c20ff04781c09009108918212707181d11710a06d81e00008e0700ea81d0008018021c305f0ff04700681c14c00118590c04d90b90d000803802,
0x5391c0001c28011c380380200200113600680702481c14c0451850080ff04782091991a18b04403b14b05881a08f09610910a0e508291b00080100118504d91390b05791a0001c209009181e18203b07110f9190008018021c31c200681c14c00118514f0500600620590f71000ff04604b04403b02e81a08f09009613010808d9180001c28018021c300200113600680702481c14c04518500803d9140120d203a03714d91605f19115481e08d05791391700080280100118504d002136006,
0x18500800b00791791805f91f01201392082114d04414b0580550d79220008030611870db02505318d8210001c280281c00809009191c0ee0ef17614d07207503b10f0ea06c9200001c28011c380380200700b80700200113602400681c14c04591805f18500891b91d91e18b04402e14b18d05591f0008018031c380700200113602481c18504d0610f718704702582015b10c17a07f91e0001c280380200809091c18b04403b14b04905881a91d0008031c304d0610620f71870470258160f9,
0x10782700080181508708c08d8250e506c1350820831078260001c281509082413113581d82500007110708307f0f08240001c38e99251b11ae19419a82304604704a0f792700080119519b19619c81417708819d8230001c280180280300200113618500800b0060078070248fd81c14c04513701d92392201401982214d04403b13d0d203d9250008030610621478220001c380280314c01501614a0500600620ff14d03d04413d9230001c28011c380380200200113600680702481c14c045,
0x17717908e82c00015b15c07f08107613482b0008011c28150900910898240ef13113506e82a0001c28038011c31af1b000d00c0020011361921931ac1ad00e1981998d99270281b11ae19419a8230460410470f805f0671850491878e900b13701d0421b30080060078270150161b48221891381b505904418b01282882917f17706d08d17692e00080108808e08f1700e31060868290008011c20900910891061750728280001c38010f805f0678158261778d408808e08f0590ea12d06f082,
0x8106b12c9370001c306406304a08e0940951150e506a08308212882e0001c38011c206406304a0900910898191288ed0f00ea07682d0008031c318706105818b18e01201308e09518a16816905108517f9340001c28018031c38d91af1b019819900e1ac1ad19219300d00c1b300800b1a40070020011851368e99270280420411b11ae19413781519a01d8230460470490f818706705f92e0141a50198221891a605982c08c08d93282882a1b51b493300082b03118b0130e517606c932000,
0x82f0008031c21c318709009181e93a04c18e0f704f93d0001c28038011c300213c18700800b00600104a06306493904518815001d06105606614301393b82e16c0e316008106b13308607010a93c0008011c209009108993a1600ea0738ed11e12807193b00008e09411511207103711716407393a0008011c28031c306406304a18700800b00600193414201d82d82e0e393804c04e14301382010e06a0830821289390001c318e04f06406393701315f08607006c12b93800018b16005616c,
0x9450001c28031c380193f18700800b00600704a06306480c01d0190d30d103794082e9418300520560da18b04c01318a05194308d17710e08808f12607d0790e594400016816908506e17f94300016c16d07f0811188300001c306105818b18001318a04e17908d06d1699410008011c20900910898190ee0ef12807507307f1189400001c28038018021c300213c18700800600193c81c14d14c06104514301301193d82f04604c0ff82004f18e08e09409511510a0e508293f0000f70fa04f,
0x12811f08283300012412306b8ed0e794a00018b0120139438320008031c31c280100202713c02418702680980700800b00600700104003503d94501501601c83104a06306480c94614a01904e0510660f804594308d09109517794183010e08808f05212607d0790e594800001681c9231438310008031c31c218700706306414a04e0510660f818b0450129349430910950e39389460001c280380180200213c18700800b00600193f01494481c14d14c0610451430130111400190d30d1037,
0x8994c1640120730ee1210759500008028038011c300213c18783300681c14c04500b00783414f05f0550ff94e05a0d904701301182091916c16a0750761118350001c280380180283400213c00681c14c04518700804906105814d03b0d301294c0d716a0110940950e516b8208ed04b17d94e0001c30500600ff8340008011c21c309008916407307210f12916505f01d82094c0001c380100b00600704a06306414f04503c15182d04e0510668d408708c08d94a05b05c0dc01d0e58ed06c,
0x458351be95214301301183883982095683602e18b05616c83a0e316a83b95905a95a0001c314f05005d0da1bf1c01c112707008617e95900080108806810983b00007507611183a0001c20908379560001c304c05f0600fd8390001c30460470f78380001c280108909112782081d10910a0718370001c28038021c380183500213c18783300681c14c04500800b00704906105814d03b02e95018d05514f0500600f704b83608708c08d12295200010810c08e06f0e38360008011c2090091,
0x19419819919a82304a0460470f703e8d900e00d00c0060018390f806783c95d18704904805a14316c16a01183a82695e0001c380100c00d95a1af1b01b11ac1ad1ae19219319419819919a82304793304a0460f703e8390f806783c0388d91a903f03495c08708c08d8261031050111ab06b06d1aa0f395d0008011778ea08808e08f02c10295c0008011c209108982583c0001c28018038029338d900e00d00c1bd00800b00600700200180780902602718713c02494813d01401583381c14c,
0x1051ab06b06d1aa0f383f0008031c38019331af1b095a1b11ac1ad1ae19219319419819919a82304a0460470f703803e8d900e00d00c00b1a400795f0141a518913d1a606083d0f813f0670180190cd82a02c83e17708708c08d0e510413108396200080108808e08f10283e00004102f0430cc0ce01183d0008011c38031af1b095a1b11ac1ad1ae19219319419819919a82304a0460470f79338d900e00d00295e04102f13c0cb03495f0008011c38039331af1b095a1b11ac1ad1ae192193,
0x18c0d50e308808f05412517407d96a00080108708c08d80f12311f11d07f8410001c21c306300800b14906417b96682e0e384012c12f05407d0861849680008ed07e8400001c31c20640630900910730720e212f08e8ed0ea9660008038028fa13996500080183f00d00c0020010270251360c503d00f0100c88da0179640001c38038011ac1ad19219300c1a91b30071af19800e1991b093395a1b11ae19419a82304604704a0f703e0389620150161b413d1b503f03483e17708708c08d103,
0x9720580d705281781f83b0de9730001c306384210118305216e08406e10a9720001c30638420f817c0fc0520d716e04f08417b9710001c209009111c10f0728430001c38011c200200113604518505c06404a96e08708c18f1230378400e50ed09006b16396f0001c306384296c96b96e0001c304e0510f884200082e0e30e407008610a96c0001c306304a95604c17c07107211096b0001c21c380100118505c06406304a0c801200800b00613801102014906104d84117b96896605105e82e,
0x83f00800b00600200118513603d0c801284497518681c83814b14c05806104514d13703b01d9140200d705597a08c82080f04c17090608e0dd97b0001c384384504c84684718209507d0e397a0000820790e584700010f10a08f84600017c17a0820790e584500000d00c00f0100178da8440001c380100118505c06404a00213603d0c801280700b96596a04513702096f01d0ca03b97408708c1238408120f015708f9750008439730950e30e408607010a9740001c397104c06384205c04a,
0x1c397c00b00600198008708c08d98298318a05118c08e08f81d0e49840001c306406304a01301180f0e511f8400821289830001c21c309098118a05118c08e81d15f9820001c306406304a01301102080f14211f05c0711230f107f9810001c300b97e84808e82e18c01105118a9800001c306406304a0e310e84008206a1288480001c21c309097d18a05118c08e81d15f97e0001c21c306300801302018b14206104d17b96697d00080380213993f97c0008011c28038021c396400c00d807,
0x1c209007384a11306f98f0001c380106406304a00b00184b9840c90370c601d14205c84e98d08708c12398e0001c306406304a84d84898d00008e09409511284e0008011c209108915612808e07110e84d0001c380106406304a00b00600103d84b97c98498804508708c18884212302014305c98a00000f01080984c0008011c21c306300800b00600197c98404518884215002014306104d84998800084084a08f07c07b11684b0000f00ea07684a00017b17c0840720770e4849000801,
0xe785300015510b08e8520008011c20900910890ee85112807207111099500007608107f11885100080108708c08d1239920ee0e108f85000006b07607f1189920008011c28038021c300c00d80783f00800600200196497b04003584c84f81c83814b14d14c82f06105604c1430d601301104f13e82018e03d04591908e0940dd9910001c21c380100800b00600104a06306498a0cb0d00cf01201398e02d84215014318a06104d05c03784908708c08d12212318105498f16e06d06e11384f,
0x6406304a00c00d80702704003584c85701b01d0d10d303794085682e85985510e1288479a000080108708c08d0e598306c16985900001901a80c8580001c31c209006406304a8570c916201b01d9400d103799d0008011c280380299100c00d80783f00800600200113602704003584c13c13e01b01201385781c14b14d14306199c0008011c300b00104a06306414218805c85099585202d85585612385409410e8570008518400e785600080108883b0de85500012812307985400007f083,
0x6304a11e11c0711b61261b79a80001c38030640638420f814a04f0201879a70001c306406300713e01201301f0c914a01c0518420c618c03908e15f15e0709a60001c380306406303d13c13e01301f14a14884201b02d0cb9a50008011c280200c00d80783f00800b00600199199c03d9a181c14c0459a39a40009a20c81370199a300080380214c02704014b14d0611430130111400c701b0190370d39a200099c03d99183f00c00b0078589a00c89a10001c399c03d83f00700b9918580c9,
0x899a812607285d0001c306405205b0d885c0008079ac0120ca01c01e9af85a85b82e8489b20008011c20910899ae85b00016015808e85a00080108708c08d9ad9ae8560e69af0001c20909a80739ae0001600e008e9ad0001c28010020060088079a60c901c01e9aa9ab82e8489ac0001c38011c206406304a09009108984d9a815685107306e08e1600f30139ab0008011c306306400b00714800608708c08d0df19108e08f04c18e9a70459a98599aa0009a807306e1601690139a90001c3,
0x458600001c318505c04a13804584697104c85f0940951229bb0000e30e408685f00080108785585e00008c08d1238408530e70e311e0759b80001c38011c206406304a0900910899a885b11b0720751280ec8409b70001c31850640630ca18b00f01c01e82206104d0c50c714885c0200250fb1380379b60001c28011c306304a1b39a41b400c00d80783f00800b00600700202704003584c9a59b28580c901c01e85c85d85682e0e608c09610e8551268479b50001c38011c206304a090091,
0x14d82f06105604c1430d601305013e0c782003d04503784316d8569c00001c28011c31b39a41b400c00d80783f00800b00600700200104a0630649b518513605c03d0c80128589b603a9bd0250440c513800f01001701113714984103606186110810b08e9bf0008011c209009108911b81181212886100080380200700b00c83f0c885801200d8079b786000f0101399bd0001c380100700b0c885800118505c00213606406304a00685e9b89bb01182e0e384012385412807a07d12a11f842,
0x13c0cf9c501b86500080380214b14d0610661438640008011c300b00104a06306414205c8509959c410d10e08f0968530de1230689c500008e0940de8510751231100689c40008011c280380200c00d80783f00800b0060020019a49bf18681c83800f01c01e14c9c01851360c503d0450250c813714b01201905806114d03a86285e86308c0948460e31200869c30000e50e68408630001c209009111c11b0730751718620008011c28038021c300680781c14c83800800200102704003514b,
0x1c28031c380100c00d80783f1b300800b0060070020019c302302402902a13613c04084c13e01201386404a0630648651b401f80c14a01b0cb86602d8679cb86886901c9cf0880de06806911086a0000cb02d9cd9ca9cf0000dd0e50e606f86900009515e85f07e1289cd00009409610d86800080100608708c08d9ca01c0dd0e50e606f9cb00080216713a8530390e91281190849ca0001c38011c206304a0900910899a885b85d07205e1298670001c304e1500fc05e866000803801002,
0x6386a00b00706414f02784c9d186c14e04a1a40011a59d585e9d60321a70c61a801814205c0610fe12105112006d0851111108539d70008011c380385e9d186c0c906406304a00285785601b01d12813c84704510e8599d60001c38011c286c04a80709009108986b0ee15699d07f0811a711e1a806e1211200669d50001c306406304a84b86b85e85f1289d400008e09515686c0001c38011c206406304a09108912807207111e86b00080180300b00700203302d03c0cb13c85801b8579d1,
0x16904c9dc17d85385110e0e108e9dd0008011c306404a1b908c85006d06c1bc11a0e51bb1ba9dc0008031c38011c206414e06304a09009108986b1620ee07f02b08111e1510720661298700008038011c300213c06400714e06300b14f04a00600103302d8650cb02b01b15114204e05c0588509959c417986f00013e18b04506615186e0008011c28031c300c00d83f80706386a00b00706414f02784c9d114e0080010c986c9d78359d401302018b14206186d0008018031c383f00c00d807,
0x86d83f80784c02486f87001304a0019dd0329e002b9e19e20950e385f07e1288720001c306406319116204c08f09617d0de0dd1198530761670e401d8711420619e200008c08d11916208f0de08007511a0e406c9e10008031c306414e00615104e0669de17d8531108710e80e40769e00001c306304a0840851298710001c306304a08c08d1191690840851299de0008031c28011c300700600c86a02700200800d06406300b14f14e86e01286d83f80784c02486f87001304a8659cd02b191,
0x1c30678870001c30648860001c30638850001c30608840001c305f8830001c30518820001c30508810001c304e8800001c304c87f0001c304a87e0001c304787d0001c304687c0001c200a87b0001c200987a0001c20088790008010038780008010028770008010018760001c21c387305c06187406404a0080068659c402b9418750001c306404a08c08d12312408107c0ee8740008010870880de0680691108730008031c31c280100700600c86a02700200800d06406300b14f14e86e012,
0x8020ac8a60008020ab8a50008020aa8a40008020a98a30008030a88a20008038020a78a10008030a68a00008020a589f0008020a489e0001c20a389d0001c20a289c0001c20a189b0008010a089a0001c280109f89900080109e89800080109d8970001c209c89600080109b89500080109a8940001c28010998930008010988920008010978910001c20938900001c209288f0001c209188e0001c209088d00080108b88c00080108a88b0001c280108988a000801088889000801087888000,
0x8020c48be0008020c38bd0008038020c28bc0008030c18bb0008030c08ba0008030bf8b90008030be8b80008030bd8b70008020bc8b60008020bb8b50008020ba8b40008020b98b30008030b88b20008038020b78b10008030b68b00008020b58af0008020b48ae0008020b38ad0008038020b28ac0008030b18ab0008030b08aa0008030af8a90008030ae8a80008030ad8a7000]
private def mask0 : Nat := 0x30000000000000000000000000000000018920000029200000002000000000000000002d200000000000200520052000000520000000002d203531b121b12000000fcf700000000000000000000000000000000000000000000000000000000000000000e00a0060f700000c84b3b800000000fb87abcd0000000000401800000eb8000000000000ebe000000000000fff000000000000000000000000000000000000000000000000000000000000000000000000000000000080049024c54ffee39401bc77f2b9020001289d72007f8dff1f0000000b00540300000023199abe00000000000000002000d27600a06c2000d27600a06c200000000000000000000000000000000000000000000000000000000000000000000000098000f00000000008004f0000000879861cf0000000000000000000000000000ff6f9c7870e1c0fe78bc75e16baaff7add7e8e01ef200d33820e94370000008702043b
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
private theorem batch0 : Consequence (([] : List Cl) ++ out0) :=
  extend out0 mask0 369 ws0 start (by decide +kernel)


private def out1 : List Cl := [
(0x212000000000012,0),
(0x442000000000042,0),
(0x602000000000002,0),
(0x2402000000002002,0),
(0x284000000000084,0),
(0x8204000000008004,0),
(0x4210000000004010,0),
(0x8210000000008010,0),
(0x4a00000000000a0,0),
(0x2420000000002020,0),
(0x4c00000000000c0,0),
(0x680000000000080,0),
(0x4280000000004080,0),
(0x40204020002,0),
(0x20402040004,0),
(0x21002100010,0),
(0x42004200020,0),
(0x44004400040,0),
(0x28002800080,0),
(0x60006000000,0),
(0x420042004000,0),
(0x820082008000,0),
(0xc000c000800,0),
(0x240024002000,0),
(0x202000002020002,0),
(0x402000004020002,0),
(0x204000002040004,0),
(0x210000002100010,0),
(0x440000004400040,0),
(0x280000002800080,0),
(0x480000004800080,0),
(0x600000006000000,0),
(0x4200000042004000,0),
(0x8200000082008000,0),
(0x2400000024002000,0),
(0x202020200000002,0),
(0x402040200000002,0),
(0x204020400000004,0),
(0x210021000000010,0),
(0x440044000000040,0),
(0x280028000000080,0),
(0x600060000000000,0),
(0x4200420000004000,0),
(0x8200820000008000,0),
(0x2400240000002000,0),
(0x200020002000000,0),
(0x400040004000000,0),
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
(0x80000000000000000000000000000000000000000,0x90000),
(0x80000000000000000000000000000000000090000,0),
(0x800000000000000000000000000000000000000000,16),
(0x200000000000000000000000000000000000000000000,64),
(0x4000000000000000000000000000000000000000000000,128),
(0x1000000000000000000000000000000000000000000000000,2),
(0x20000000000000000000000000000000000000000000000000,4),
(0x10000,0x800000000),
(0x800000000000000000000000000000000000000000000000000,0x800010000),
(0x8000000000000000000000000000000000000000000000000000,16),
(0x100000000000000000000000000000000000000000000000000000,32),
(0x2000000000000000000000000000000000000000000000000000000,64),
(0x40000000000000000000000000000000000000000000000000000000,128),
(0x10000000000000000000000000000000000000000000000000000000000,2),
(0x200000000000000000000000000000000000000000000000000000000000,4),
(0x80000000000000000000000000000000000000000000000000000000000000,16),
(0x1000000000000000000000000000000000000000000000000000000000000000,32),
(0x20000000000000000000000000000000000000000000000000000000000000000,64),
(0x400000000000000000000000000000000000000000000000000000000000000000,128),
(0x1c00000,0xa0000000000000000000),
(0x130000240201c00000,0x700000000000000),
(0x1000000001009100,0x400000044020000),
(0x180000000048180000,0x20000000000000000),
(0x8180000,0x908000000000),
(0x68409500000,0x802000000000000c0),
(0x41004100,0x8400000000000000),
(0x8000068009500000,0x802000000000000c0),
(0x80808080000,0x10012800000),
(0x100000009100d100,0x400000004020000),
(0x100a1000000000000,0x200000000000000a2),
(0x9001100100000100d100,0x400000004020000),
(0x800000068000000000,0x10080000000000000000),
(0x10c0000,0x401000000000000),
(0x18011000000000000,0x5000000000000000000),
(0x80000000040180000,0x8040000000000000014),
(0x840180000001c0000,0x20034),
(0x108090c0000,0x100000002),
(0x20026002100f100,0x8800000000),
(0x20000060200000000,0x10080000000000000000),
(0x10001008100000000,0x810080),
(0x900010001000c0000,0x400000000000010064),
(0x200000000000000000000000000000000000000000000000000000100000000,0x100000000000000000000000000000000000000000000000000000000000000),
(0x80000000000000001000000000000,0x40000000000000000000000000000),
(0x800000000010c0000,0x2010000000000000004),
(0x9000000,0x20100000002),
(0x9000000,0x220000000002),
(0x5a0000001200000000,0x20000000000),
(0xa0003000300000000,0x8000000000000000000000000000000),
(0x20203200309440000,0x200000100f4),
(0x400000209002000,0x80820000000002),
(0x80a10604001209840000,0x1000000000000001000000020000010056),
(0xc00604000209440000,0x4000000000000000000a0000028000010076),
(0xe10000008100000000,0x20000000000),
(0x530606201109480000,0x280000024000000000),
(0x202060000010c0000,0x10000000000000004),
(0,0x300f6),
(0x14000028400000000,0x8020200000000000000),
(0x600060000,0x4000000000000000),
(0x400080000000000000,0x202000000000000a2),
(0x100000000000000000000000000000000000000000000000100000000,0x8000010080),
(0x100000000000000000000000000000000000000000000000,0x100010000),
(0x8000000000000000000000000000000000001000000000000,0x4000000000000000000000000000000000000000000000000),
(0x8000d000000,0x100000002),
(0x400000028409500000,0x20000000000000000000),
(0x200000020001027000,0x2000001004100c2),
(0x20002000100e000,0x100450002),
(0x810001000000840000,0x800100000080000000000000000000000000000000000000000000000000),
(0x210000200109c00000,0x8200000002),
(0x20001000000,0x200000000000100f6),
(0x80200000882400000000,0x20000000000000000000),
(0x14011085000000000,0x60000000000000054),
(0x11c011000000000000,0x20000000000000000),
(0x1000000,0x200000001000100f6),
(0x101000000,0x202000200000100e2),
(0x600060000,0x1000000000000),
(0x10001000100000000,0x410040),
(0x810281200103c40000,0),
(0x601040000,0x200000080000100f6),
(0x8000000000000000000000000000000a10200000101860000,0x28200010056),
(0xa10200000101840000,0x8002410054),
(0x800006004310c60000,0x8000000054)]
private def ws1 : List Nat := [
0x82000020b13981f00020a13881e00020b13781d00020a13681c00020a13581b00020b13481a00020a13381900020b12e81800020b12d81700020a12c81600020a12b81500020a20b12a81400020a12781300020b12681200020b12581100020a12481000020a12380f00020b12280e00020a09d80d00020b20a09c80c00020b09b80b00020b09a80a00020b09980900020a09880800020a09780700020a09680600020a09580500020b09480400020b20a09380300020b09280200020a091801,
0x2091c483f0002091bd83e0002091bc83d00020d1bb83c00020d1ba83b0002091b983a0002091b68390002091af8380002091a88370002091a083600020919883500020c19283400020c19183300020c19083200020918983100020918483000020b17c82f00020a17b82e00020b14c82d00020a14b82c00020a14a82b00020a20b14982a00020a14882900020b14782800020a14682700020a14582600020b14482500020a14382400020b13f82300020a13e82200020a13d82100020a20b13c,
0x12806602604c0560aa12914f00c24600b26823a2321768db00026d25500300226e14d26600400520f23026300183526226102a23b82d25900c25802681725a25b25e25d19901813a06606106925f26019a19e19f10584e17610710c26807b1048da00008108407d0d384e00020920884d00020920784c00020920684b0002091fe84a0002091f78490002091f68480002091ef8470002091eb8460002091e68450002091e184400020e1db84300020e1da8420002091d58410002091cf840000,
0xab2578de24c8df8e084f13a01801b0b00b203d0380ec8e200026e26606106910584e1760f326808810484f00026e26d2660c923823103d10c0a824d00b8e00000ab26d26626108b15708d15c03804b18024705b01b10313a0618df0002732742560d315c15708204b1011020718de00026e00282d26d00314d26226103f03a04c0ac81701813a0660698dc24c24125f8dd00026e26d26627227327425f0d322e0ef0822438dc00026d25500300226e14d26600400520f2300012622618da17a,
0x8e425b25e8508e88ea84f8e913a0188eb00083608e08f8e78ea00026d84f0c90ca24d13b07326826a1118e900026d83600326108a08b8e785101813a06606925f8e800026e26608c0c30c20770781a10fe1071a31a58e70000c90ca06f85100000d02214113a06985000026281726e00282d26d00314d26103f03a0ac01813a0660698dc25e25f84f08c22e0c38e400026d25500300226e14d2300050042622618e21280aa04c8e30008db26e26d25500400520f23000300226102a23b82d8dd,
0x3885324e8f20000020038eb2468db26d25526e14d26600400520f23026300126226102a23b82d8528ee02681785085485525e8ea8510ca24d25c10c0f22428f100026d26627227327425623908610107607510d85500006b06913b85400000526d25500300226e14d8db8eb24623b85202a82d26600420f23026326185324c8ea0c923110c24d8508142298ee00027325623123985300003f03a04c0ac8520008db26e26d25500400520f2302630030010022622618e302502682d12881723b,
0x27200121b22c82b04b8f726926c17f0dc10b0718f60f08f800022c21b2742730d327282a2638f426b05e10b0df8f515d04c8f60f02360758f700027427200126108a10605913b00d00b21e8f600006f07308922e0eb0ee03f8f500021b0d382a26226114d03f04c22581715d26785016c06f0ee22e8f400082a00126226182c25006b05f06900d00b82b0ba12f03626504c0a922d03d04521e0ee22e8f300025500400520f23000300226226126d26e14d8db8eb2468f112823402604c0a7028,
0x121b22c82b1f310b04b8fd26917f0dc0718f60f08fe00000c00300217e01785222b14d00b05e0630bf8fd00000c82a20f00300126226182c25012f06b00b02604c22c22d13122b0168fc00027427327202a82a20f2630030020d38f38f80268fa26926c0bd16205806106908c10507606e84e0f38fb00026281703a27427282a0018f926f26b05e82b0df04b2648f615d10b22e0890ee0f103f8fa00082a00126114d03f85201813a0580610e02672688f682b22e04b0ee8f900003a274273,
0x221b15582b08c08d04b90500c1f11411f301601b22a21e90600021b82a90426926c0bd06110410507107084e0f390500014d8f403f08b0ec90400082a26300126182c25005f06900b1678f308d0900c290300002a82a82e20f2630030010022622612722732748fb00c1f18fc03a8fe0268178ff26926c85685726f05e82b0ba04b05806915d10b07306f1640f007690200085014185485700001601b0ac0ad03d85600003a17e0178520ac14d03d26f05e0630ad0bf00b8ff00027427282a,
0x226121b22c22882b17e04b10015c07607500c01722985926b05e06310b0bf21c0220c890c00085010d85485900027482a26300300126226182c25006b00d82b12f03605622d13121d18301690a0008f202a82a82e00825500400520f2308470032621f090225e90303a18005e90602681715990817d01801b0ac0ad03d90900003a18005e05700300126103f85201813a0610e026726805982b04b8580ed25308010690800008a08b10685800082a03a18005f05e05720f25e82e263003001,
0x8590880830cd9150001590ed08091400090e15c03303816015908991300082a00300100226226121b22882b14d05604881723d85025085413b04b06110410508807e0700f091200002a82a85b82e20f26300300126226127227327490a90c02681785a90e00c91026f26b05e06382b10b04b1000760710c80160220bf91100000c2728578598560760381009100002650580570ba85b00015c18303826726b26c0df05785910c84e90e00007507410185a00090a27427327282a82e263003001,
0x82b82a85b26226182c25006900d00b1672590a921e22e1310451650220160b291d00020f02a91125e82a85b82e26300300126226191202681785025091800c85701601b85603891991b08d0900c291c00085085b15d0f085d0c307708324d85991b00008c0730ca85d00008a8510c208c91900026100182a26326281785085425025e85b82e91508d0900c30c201b13a06185c91708b0f30f22429180001830fe26703d0e091700007708310585c00026126281785091308b91403815d0f007f,
0x2618f282e00892317a12802621b0a782b02805682a22d06106982c03a22890c14d92105e9240008f282e00825500400520f23026300100226202a82a90985b91125e91c26f26b05e06382b85e92102603381701892218310b01717e26916108d07315d92300085b26108b08f10491e0f30f224292200085e00182b82a00300222891d17e04b01791f9210001650bf08c08e00b0c285e00025e85b2612570b218310416508b01891e0f30f224291f0000870880710c810500d85491e000228001,
0x2742732728379241a983e1be25523000500426300300100226192582e82a00801901d85b17e81826926c2171ac0671aa82c92903a85a18310000c0760bc85916406008c10592a00000217e26920f0030012610ae85f03d92805e0630ba0b90de05992900000217e26985013292604801817d9280002622611280a702685f0000ac02621b17f13b08c06118192600027427226326626d26e17e82d14d01d01e81481685701401885285a24985992500025500400520f230263003001002262,
0x8500ca24d08885993000081803a03925013002286000000400520f00300100226226126626d26e17e14d01d01e92d00923b81417a12802802505404306604c12914f00b26826a2321710ec08c92e00000492c02a0280250a792d00081626d00300226e14d26600400520f00126182d81425e85785001885481585204b8ea0ca24d85125c8590f007e92c00092425500400520f23026300100226192a02a02817a85f00801182e81626626e06605512914f00b26826a0df0bc05b05d21792b,
0x1c09370002668391b79331b883018518618718821527326d86111605b26e2721e01df1dc8430df1ee8461ed9341ec9360000750740f28610002742732728391b79331b82300050048380e804d04e1b10401b025193400023000500426325592492b92e82e00801901d25409093202a0280250a793300000582e00825408e08a00217e26900420f00300184a26125e82a81892993105e0630ba0b911205993200000482e00882a85b0058502508540380ee0f01ff93001820120385c91e0cd931,
0x4e0401b081725103224523e01893c0002668391b79331b883018518618718821523000483e27393793a1be1bf1c01731c193b00027427326e26d26683f93921617604303c0df05b2171161c80740ef0780d31c51c61c793a00027427327226e26d26683893816f0e81b303204a1b21b00d30aa04223c24093900027427327226e26d26684783804e1b11f00401b00d31f22401f310c2170740640ef10708e9380002732668391b79331b883018518618718821526d83e8611161c19361be1bf,
0x500484683684a25e8639422161762420f294405b0641ee0d91ed1a203e1ec1a12531669450001160791140ef2031ff86494400020220086400023093326693b0048391b71b825e86383018518618718821584693c94094200083608d0900c21a11a21a416d1a586300026686200493f0e80b108f0420e29400002668620321ec93d1ed1ee93f00083f8381c51b01c71b21c81b416f1b58620002660050048352570aa1140428e019c19919b93d0008391b79331b82300050048382621b104d,
0x26194894908d0908630c30c224406c06d00b1a10340300ef1291a21a40780511a51131180da05f94a0002660048499402712441f80321fa1821fb05b10f9490002668391b71b883018518618718821526e0050048478382638360012622611b11f004d04e0401b01f212f1f31f400d94708d0908630c30c206d2401a11181a21a48540da1a594800026e9462712440c303224018211305b94700026e2661f50d310924005b11394600093b2668391b79331b883018518618718821526e26d230,
0x4d04e25012f00d95000026422c0310320350e20e00af19f19d19919b94f0001871888650008391b79331b883018518626618718821594c83319319419519617221219794d0002668391b79331b883018518618718821523000483e00193b94b1be1bf1c01c11c21731c308d09024425e0c203400b01981594c00093b2668391b79331b883018518618718821526e23000494594a21617604303c0ec08c0780c394b00094593b2668391b79331b883018518618718821526e230004846836001,
0x3904c03f0ac0e019919c19b95600082e0088391b71b883018518600500483600126108a21586526422c85b82a0300340e082b26f9540e50ea1a206f0701a10d200c00d95312905095500008a8360030022622611b11b00d306e95305017a12806204c14d9540000e70e41a208c1a10c49530002742732728391b71b883018518600500484783826394f1878652151740749511b11f004e0401b01f282c0e00d31f308207a21710606706010c9520008621830d326b26c08210c951000262261,
0xaa95c0000e022519c03203519b0af19995b00094d82e0088391b79331b883018518623000483883e8372722732749571be1a90191bf0e81ab1b11b095895922c85b82a03022f2530c495a00016e1ac95900008a2150c486522f22c85b03082a95800027427327294d82e0088391b79331b883018518623000500483826300183526195295595626426522c85b17482a0740300340e082b26f11611106808c82c0e305007317a0d506208211995700027427282e008005004187174074220951,
0x95a94d82e0088391b79331b883018518623000426300118786521517486686396196300027106c0c386600000400582e0088391b71b883018518618786521517424283584995d95c95e8629600300410aa9610008628350e095b19c19b19995f0320350af96000021b2282570aa10e1180510880e495f0008478381b11f004e1b01f282c1f31f41f510906705c11395e00082e0080ed1768432691dc0dc1dd1f810f1fa1fd1fc95d00082a8391b71b883018518618700500495086295b042031,
0x1288670002308391b783018500500483e9331b818694d82e00895a9671be01901d1bf1c025408a09025396822c85b03082a9690001871c117396800095a94d82e0088391b79331b823000500400300196326426522c85b82a03003482b26f96517424296603c0ec0ed08c03511115908596700082e17d23501b9660008391b79331b894d96322c00423082e00885b82a03495a83883600126127008a08b96408d0c30c206e00b1a11291a20500e79650002708391b71b800583594f955964000,
0x84783884684a1b11f01b01f21f31f41f50d31091ee1ed1ec96e1ff03f8642000e92032042050ce11508597100027227327496f0e816f96d03726c8330df19419597000027427327284783884684a8441b11f01b01f20d31f32171ee1ed1ec96e1ff1e203f8642002202031e31151e41e596f00022f0ee16207826917696e0000e816f03704426c22d0d90521a51a40ad1a196d00026626e18721605204703b0d90df1a51951a41941a18330ad96c00026226104f05312886800026226102902b,
0x8297986d00086826226126c22d82d05205012886c0001621210719790008360059690048678391b71b883018518686896c23083e83700118786521586b1be1a91bf1ab1c01ac1ad96808d2730901ae86a8330c286600b01911082126a97800083697086a83397508d0908630c28661a11101a21a42690d91a586b00019319417219586a0009709742718660c311006d26911717605a07811597500097097397196d97400084a08f8691ff2000ce08007f0ed0f403b9730000ee0ec037869000,
0x7c0580fb17a0469810002702658688670c285b0c31a106e1a20e60e708286c11c98000008b08a2709782658360059690048678391b71b883018518686896c23083884a86f1b11b00d306e97e86d86e1ff03f20022d1681620be08c00885100b0bb22206597f00026526485b0580578330bd19326c0df97e0000e80e504486f00008a27086886783600384a0021b11b00d306e86d1ff03f20022d2202211681620bd26f06808c14d11f06286e00086886700295386c16208c22f04404b0e60e3,
0x2200860520431760ad26c1a10e11a41a69880001101170710720750ea1760f404b03326c05215412f00c98700004403798507422007a0520d60ac0ad0158700001101170710760e30e404b98500086886784a1b11b09831ff03f20022d22022111726f0751759840000d386783698208e25307a1101170710760e30e404b9830000d386886786d07684e1170e62200479820009782658360059690048678391b71b883018518686896c23000226108a08b97f08d273980008009833163820193,
0x18686896c23087198b08d2730901100c22421a10e61a298d0002722718661108710009819782652648360059690048678391b71b883018518686896c23083884a98897398a0e886f03708e0ed8692421ff1102000720ce98b0001b11b00d398924207a0ed0e603703b1a20e91a123798a00084a11008c8691151ff03f20022d0ce0bd07206217698900000423097885b9812652648360059698678391b71b883018518686896c83826384a2622749840e886f03704408e1a78701ff2000ce987,
0x98099300000485b27000586783e1be1bf2658391b71b883018518686896c84a00286f1b11b099198008c22f1ff03f20022d8510be00b01d25499200086f9900740e904703f0e622f0820c599100098f22f03f22d0e91210759900000c416301998f0009782648360059690048678391b71b883018518686896c23083f26300326198198d00800983382019305805797e1722120df00c1c50122732748221c613a06786f06308e11498e0009819782652648360059690048678391b71b8830185,
0x2421a10e61a299900087183e1be1bf83884a9959970e808f8691ff2000c908007f0ed0e903b99800087183e1be1bf1b11b09962421760ed26c03b0be0e923701999700084a11008c22f1151ff03f20022d0c90bd07206217699600083e1be1bf8382740e81b11b099125303f0e907507411799500098e9788360059690048678391b71b883018518686896c23083f83826127008a08b99300800982005897e17a1c50461c60e59940000050048678391b71b883018518686896c00299208d273,
0x809e02899d87487308b08a83600399c99f8e79a100026826a15087400000200399c08b08a0c90cb24601b15c0aa04a04224599f00026e26606f23110e87300026d03999b23399d0002568532312460d50aa8de04224099c00026e26626300126226104d04e04081712f02313b14206602123f99b00083e2638368398300040051851b72309698671b818686896c97826498e1be1bf9949990080098330118201938220571720df27306717387200026526483685b87199808d2730901100c2,
0x9a70002668360030028499a508d27386300883309f1931941f80310321951fa0a41fb24611a1620642671529a60008389a48620e80d303204a06e0aa2570e40429a50001b104e0401b09530d306e9a400026e26d08b08a2708720030010021c91ca1cc1cd1ce09f00a00809e8749a214f14d0560480390f687308d15d0d503806e0ff9a30008721c91ca1cc1cd1ce87409f00809e02800a08b08a27083600300299d8739a108d2731578e70c92469a20002708721c91ca1cc1cd1ce00209f00a,
0x4a9af0750879b010e1072330640560b810216001c2379b100023a23108200e0cb15f21101b9b000026e26d26610a10c05b23a0b600e9af00026226112881702a8790001d21d38780001c91ca87700026e26608b08a2708729a39a62161709aa08d27307c07d8630080c60c70139ab00026608b2708751f38768629a70d300808215f9aa0008478381b11f01b01f287600026608b27085810906487500026608b08a2708458368620e816f0e50d32671a21e703e2401a11e90381ea15125f05d,
0x9ab00600787902626e26d26608b08a27084526104d9b508d2730f60f81e707c24310c0661ea17a1e823b2379b60008728771cb9ab00600787904d02626e26608b08a2700030022619b400823b17a06610723187a0d524608215f9b500087526787904d02626e26d26608b08a2700030022619b12469b287a10710c0640661521690b817a04a06e04221001b2242370fd9b400023123987a00087902626d26300326185322302a02805505417a15114e0662189b200004d26e26d26615c0d30d4,
0x26d08b08a8728458368318409b81d11d09ab00618a18b18c18d18e18f9b99ba0e50f81a21e707c2431a11ea1e99bb0002662708381b18761b01f38580640660c09ba0008402701d42668781d11d026e26d08b08a8752671f30dd8769aa8620e80e510c0d40450870ea9b900026e26d26608b08a2708720030028771cb9ab0060078790269b617e14d00e04c9b710787a07c08d0f89b800026e00100287926d00314d05614f2680268728771cb2610640660b717a23b2102279b70008728771cb,
0x15d0510450ff9c200022823187a0d501601708214017926b9c10000aa1830422672259c000020f21b82b02822c82e26103903a0a025002201b8790a504d04522d15615b10b0719bf00008a27087283e8370030010022669bb1be1a987b1bf1ab1ac9591ad1ae9be00083e1be26e2622618771cb9bc00600700f01087917e14202604d21a02a23b21025201924f87b0008771cb1cc1cd83e1be26e1ce09f87400a00801d01914209e21117e24a25402802224b81704d9bc0002701d426687826e,
0xcb9ca00022822c21b82e9c89c110e06f0d50d70770710870ce0f601604515e9c900015c18304526726b15a15301b9c800082e00a20f8771cc1cd00808a2702638360030010021ce09e21b22c02882b82a9bf2289c49c517e9c69c101702110710e2131a521c1a10f61a39c700082a26226115c18303822d2500562590238179c60009c09c39c500008d2730f60c204801b0a09c400022821b82b22c82e2709c110e06f0700d59c20560a001b0d20210161420ce0230770d19c3000262261128,
0x1cd9cc01d87c1ce09e9ce0289cd8609d000082e00a20f26100687902622687c00082e01901d08a2700011ce25421b22c22814201f21321e10e26b2311400d20220760d09ce00026226104d04e12887912f02a0232509cd0009be82e00a20f00808b08a2708728360030010029c700687902621b22c82b0569ca04d22d85810b1a506f0709cb08d2730cb1a101b1a30a60f70f50389cc0000d50d70770710870ce0fa00e0558189cb00022c21b82e2289c908d2730f60f804507c0a610e01b06f,
0x8230219d60000310320e822f2730c29d500082e00821b22c82b9a59c49d40009d09be82e00800a2701d408b08a8728382638360018318402622611b187604e04d1b082c1289d100618a81718b18c9d21d002c1d10e787807084e06e2650d308d2731770f50cc03c08517826f26b12005806a0c111e05c9d300082e00800a21b22c18d82b1f318e05410b18f0700fa0f90f70742371a21a19d20001b11b004004e9a495308d27306e0c39d10009be82e00800a87226300300100226187720f1cc,
0x85b82a0300340e082b26f0b595401b08d0c49db0001f31fb1621d81d987d00082e00800a21b22c09e1f384303910b1dc0a006f1dd01b0cb1df1e09d90009d09be82e00800a2701d408b08a8728360030010028318402619d30e51a21a19d600618a18b9d71d002c02d1d117a82b0ea87805826826a06f0700b70d006506807111b9d800021b82b9ca0489d70008369d008a08b2709d30e51a21a19be82e00800a1d48720010028402619d52289d41d002c02d1d117a0aa0ea129878058213023,
0x6807111d9e10000e582e00800a8498419de1f81d61fa1d79df26426585b0b382a03003482b0ea26f06f2130b50cb1e01de1dc8430a20a10210180c40cf0719e00008621fb0c41d81d99df00021b22c82b16f04822d9de0009d89d09be82e00a08b08a2708728388458368311b18761b087e9db18a18b18c22c18d18e1f30dc18f8580591771ea16a0820e61a21e71a11e99dd00026226102e02f12802c0e60e784e87e0001b11b082e00800a08a2700018498419d91f81d61fa1d787d264265,
0x1d00800a08b08a2708382638360010028311b18761b09e300618a01018b18c9e417e81813226c05582c9d221f02d16a0e706e9e500082e00a08a27083600126226104e04d82c25012821f8549d282302c26c0e716a06e9e40000022540c427322f95904003f85b17e0e926c0750741219e30009d09be08b08a2708728360018319d89dd0e51a21a19e19de9e018b18a9e20002700e582e00800a1d48402611d002c02d1d117a12982b0ea87805826826a26f06f0702130cb0232730b70d0219,
0x17a86702b08b08a27026300326626d26e0661078582671f31f19e80119eb0df05d10814107006e0240d89ec00004904e0409e90470a00249ea0150c408c08d0720fc9eb0002482140700d89ea0000a988001a07006e0d89e900027026685826708a26e10708b25f84e05d0df04904e0400a38800470a00150c408c08d0720fc9e80000f70ff07288000008b08a27083e8499be82e00a0089d09e21be01d0191bf9e50e808d2730c224f1f91f887f0009d08379e21a983e1be1bf1ab9be82e019,
0x26626d9f20e58620440460470b10db1be1c11c088400026627083e8378769ba1f31be1a98758581bf1ae0641ab1ad9f200087f08b08a27087200300100226102902786787717a00700a1cb1cc1cd1ce09e0099ef9f00aa01202021188300000187227008a08b87f02902786726117a00700a8771cb1cc1cd1ce09e0099ef8471f09ec9f000087409e2638218200240580690610a082204701101388208c1580f50772730d49ef00010410507088200008c08d0fc10406f88100002709e261029,
0xa60b503f26b22f16288b00000800a83e8371be1a901d0191bf1ab9e388a00083e8372638402621d002e02f1d18782642650b400a00886812f87e01e1be1a90191bf1ab9e38890008388831b11b087687f88408b08a2708728458368748851f385810b1ea0708869f788700809e03b03a0a00e701b1e71e988800016b0be26917007c0820d388700004e0409539f700083e8371be1a91bf1c01ab9f48860002642651508850001c19591ad1ae9f400008b08a27083e]
private def mask1 : Nat := 0xcfffe5ffff73ff7ffbef8ff5c0eaf6e965fc0002000200021bd200001b52000200001b920312039219121f1819121b12195203521b520000000200300002005200001b521b9217d21f921b781b520b12000000dc370000000000000000000000000000000000000000000000000000000000000000020000030db2e000b18003d50000000ac8c040f0000000000000044b00eb8220040103000ebe620040103000ffd220840102000000000000000000000000000000000000000000000000000000000000000000000000060048129f7ffffc29511adffc1ff0010000005e0b03ff16fb70000000300043f19700003111a3e1ff000c25600a06c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000860061800000000000000000000000000000fffe9c3870e0c04618fcb58102a0ffffffdfff1ffce0df73970e953f00000080020400
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
private theorem batch1 : Consequence (([] : List Cl) ++ out0 ++ out1) :=
  extend out1 mask1 369 ws1 batch0 (by decide +kernel)


private def out2 : List Cl := [
(0x50005000500000000,0x8000000000000000000000000000000),
(0x4000000000000000000000000100000000,0x2000000000000000000000000000000000),
(0xc30000090006020000,0x2000000000000000000000000000000000000240000000100010000),
(0xa10000000009204100,0x40002000010000000),
(0xe10000068000004000,0x40002000000000000),
(0x2800000000080c0000,0x2400000),
(0x300000003000,0x200000000000000),
(0x210000020001000100,0x800002000100090000),
(0x30001000100020000,0x40000000000010054),
(0x50085000100040000,0x8000010080),
(0x4062024000e3000,0x80000002000000),
(0x200000000000000000000000000000000000000000001000000000000,0x100000000000000000000000000000000000000000000000000000000),
(0x20000c083800,0x80020000040000),
(0x210000b06109080000,0x2000000000000000000),
(0x520000000000020000,0x20040000),
(0xc30081000300420000,0x2000000000000000000000000000000000000000000000000010000),
(0x20000000240a2000,0x1000000000000),
(0x20000000000020000,0x40000000020040054),
(0x10000000001000000,0x100f6),
(0xc0005000500000000,0x8000000000000000000000000000000),
(0x9080000,0x2010000000000000000),
(0x60000000001000000,0x10001000000050000),
(0x88100000001000000000,0x8200000000),
(0x1000000,0x100f6),
(0x82100000000002000000,0x21000000),
(0xc000800,0x500000000),
(0x853001038400000000,0x80000000000000000),
(0x6000000000006000,0x848000000000),
(0x100600000000,0x4000000000000000),
(0x200000000024200000,0x1100000000000000000),
(0x130000050604020000,0x40000001000000000),
(0x80000002840000,0x2000000000000000),
(0x4000000062006000,0),
(0x2060000,0x1000000000000),
(0xa10001000104000000,0x400000000000100c4),
(0x110000800100000000,0x4080000040000000000),
(0xe000600000000,0x4000020000000000),
(0x41000500050e420000,0x20000000000000000000000000000000000000200000000000100a2),
(0x94081000108080000,0x200000000000100a2),
(0x2c0000000400000000,0x120000000000),
(0x4100000000004100,0x2200000000),
(0xc74005000508026000,0x2010100c2),
(0x60000000000060000,0x100000000000000000000000000000000000000000000000),
(0xe0000000006020800,0x100010000),
(0x20000000006020000,0x1010000000000000000),
(0,0x100f6),
(0x10000,6),
(0x9000000000009000,0x880000),
(0x14001000000000000,0x8060000000000000000),
(0x8280000000000000000,0x120100000000),
(0x4000000000004080,0x1000000000000000),
(0x20000004080,0x180000000000),
(0x800,0x400000000000000000000000000000000000000500010000),
(0x4000000000004080,0x2000000000000000),
(0x10000000000020000,0x20000000100000076),
(0x3000000000003000,0x8800000),
(0x1000000000000000001000000000000,0x800000000000000000000000000000),
(0x110c000508009800,0x20200890000),
(0x9104100400000000,0x200000000),
(0x8280c080800,0x100001000000),
(0xd083000,0x80020000040002),
(0x400000000001c00000,0x80020000000000000000),
(0x8011000008010d000000,0x200000002),
(0x20000004080,0x80200000000),
(0x10000000400020000,0x60000000000000076),
(0x700120010c000800,0x20000000000),
(0x210001000100000000,0x2000000000000000000000000000000000),
(0x2500000007002e0000,0x10000),
(0x50000000500063080,0x20000000000000066),
(0x8280000,0x120000000000),
(0x250005000702227080,0x80000000008000000000000000000000000000000000020000000000050042),
(0x700100010d000000,0x20000000002),
(0x25400500070d207080,0x100000000000000000000000000000000000020000000000010042)]
private def ws2 : List Nat := [
0x16306f85000022b19e19f0b71401640060170550701e40c884f00008f08e20a2322261c825f18023d1811bf19118213080218d1be1bc0f108a0810870d484e00018e19080200018318418518616918780100022825c19919824f25825d20a1ad08f08e24b22623700223622e2612601d11ae1d21af2561fe1ff0ad00a00624423e26284a0420f12380f22461610910730d21ef2471d51d484b00020a08e1991980ad26200600a1ad2612372630190c30900911ea2481d40301d522123902084a,
0x17d17e24f17f84e00200100308f8502578512180062211ff1fe24b1fc8530f12380f203704e09c17113800b04f1e309f01985400000224b25884b00524420a08e25c2281991981fb00100308f25d24f22217d17e17f84e8502570048512180068521ff1fe22604404518e1710e01e418d1e32090c800b0700c91361f38530002061e817303803d00b09b8520001ff1fe0550541710de0440370f10f223885100000500422b1fd19e00c00d19f17321713d20605105284f2091f814702a1e20f2,
0x20e0862450fc03e8590002260030022221fc1fb20a08e08f25825c8552490f009120d04204404518e17113918d85600517d24413817e8570aa00f2400130c81fe1ff1e307002e0f585800025f00c1ff17316b2068570000c30c200f85600025825c25d08f08e20a24b2280030010022221fb19924f19884b00400517d24417e17f84e1fe1ff85025785121822100685403404209c0f100b23809b0f203d03f04913917113a01a1e385500084b00425825c25d1fb20a08e228199198005244222,
0x85b09900a00609802503609a01985d85e20e0bb01301622115207211805f0580b485f0002501a61762022011fe11f11d0800721c30ff1521c00161c10bd85e0001761fb80420e0bb0c801608508425210104b85d0002022011fe11f11a0740720560cf1400208040002501a61a71a81a914d1762011fe1fb02602802424317109800a05605700785980320e2451b603e0fc08508610d11907e1b90be1b785b0002501a61762022011fe11f11d0740721c30bf0c11c107e1c011580300011a11c,
0x1fe00180520e0bb8650190130c814c1eb07420312286600009814d09109900117620b80520e8061500350900bb2022011fe00300209a0c008486414c86320321f1480580430531181120728650001f601421d0bc04305308625986400020b00114c0a42030401f41f512221d07204305311286300001b0171f98060002022011fe11f11a11d07206211411121d0438050002501a61a71a81a91fb0260242431710a409800a05700f01d0101d921a8600002501a61a71a81a914d1762022011fe,
0x2022011fe1fd0030011fb04b04a80722025500686c11f86a0800940fa0bf07286d00020e09314e0bb02523f00b86c0002072081468070001762022011fe11f11a05617102715207208b0fa86a00085824b2501a61762022011fe1a71a82332271fd0030012312250021a914d20b09009185f86009900a00609802586686720e0bb18886807e1f30ca0bc07401412214c2038690000fe10018a07218c11886800011f11d07407219711410019607e1940d486700009914d09109020b176202201,
0x8710f90fa16b07e05320310621d1480401f614f8720002501a61762021fe20111f0050042520232432271fd1fb0728670bf0272551df87100086900500425202324385824b2501a61762021fe2251fb86e20e09380814e0bb02500b1880bc1f30f98688700001fe0061f122017120805605711c11b08680800000224b85886986d0050042520232432501a61762022011fe0030011fb17c86a11a05305621d1712072541f60271f11d813f23b0190bb1e586e0000050042520232432501a6176,
0x1d11d21d380a1670db20e0310320b809e00787800022819924f1981ca1611cb80a00025f2250900910bd18818918b16518c80900085824b2501a686900400525224302387420c20b1e90f90f806c0250ca21400687500086900500425202324385824b2501a61762021fe0030012250021fb86d87009209487220e87314e0bb02500b1880bc1f30f98688740000230052501a61761fe0061f115122007e07f2072081df1200d40858730000050042520232432501a61762022011fe11f17c080,
0x2001c91770ad0b409100a0062441380ac0bb87d04418815e25718905a1931ea0e60341920a180218d8800001c81ca80c00002c02b0030021fc1fb87a1fe1ff2001770ad09009100a00624413823e0ac04487b80b0b487d15e0d205a07e0e612905e87e00009022b23700219e01b19f1731ea0601d415d1d587d0002052060ae21f1460190390a180b00000a26225787b0002262251c825f8098790920940bd18818918b16518c87a00011a0c319118d8028790002361761fe20120225f80914d,
0x24a03403108615610e07488700087b0d207e12b0888860000ac20505b0ae1470190380a78850001ac8091d315b88400024b87522d8588781aa1ab2260032250028808811fe1ff2001770ad09009100a00624423e88220e0bb1881891ea0340420a280b02d14c0ef0140860bc8830002001fe1ff0ad0062490f31930340420a180b18d0e51901928820001ac80924015b0a420304d0440d90a319118d80288100024b8588758782282262251fc1fb19924f02b02c19887e20e0931cb80c1fe1ff,
0xd20ef08888c00017688a0920941500bd03400b09c88b00011a05617112f0b60440620f113008788a00087585824b22822700322523622d8781aa1ab8831d11d28841fe1ff20015b0ad09009100a00624423e88788820e0bb1881891ea0421950311940ee07207412b0d41f307e0f18890002490f31950311940f50bd0720800bf0c001688800022d1aa1ab2361d11d28842001fe1ff0ad00623e00a24415b0910901fd2251fc1fb19902b02c1981380448850b487d0bd1881891ea0ef886257,
0x25709407e0d289400000522b19e00c00d19f13d05180e0920940ed8930000f20f10821f30f407680e0002001ff00600e21825705507e12f8910002441fc20580d12500e07f2578900002270900911ea0ef1951940bf0d208888f00087522288917d17e17f00524400485824b0032250021fc80918080122488c80d16720e0930bb18818918b16518c88e00020520617314600b04f0380a621604180d00025f0052440042281fc1fb19924f1981c880c1cb88b02b02c25713821609209403f0bf,
0x21700522b1fc1fb19e00d19f13d1ea02e03f13889900000b00c0bd80f00017622217d17e00289612416b20520612514607f0451048970000042272250020900910f31951940bf0bd07200b1880f521718902f05188f13c01389600085824b88e1fe1768890052440048752282271fc1fb19902b02c19813821604403f89420e0930ef0860f10940ed03419510a1940840bf0f608c0510ee8950000051fc1fb1fe17602b13800421603f0441fd02c13b2001ff24400300100288f124890891893,
0x1ff20015b2200900910060f30ac1951940bd15e05a21e02f21d0f52090720ae0bf01689e0002368098842401531d21d189d00024b85887587889b2282271fd1fc1fb19924f02b02c19887a1fe1ff20015b22021e09100a00613823e0ac21c05a03f15e1ea19419589c00087585824b00300188900400524488e1fe1ff20017689589720e09389a1241230542180060bb1f300b0bc89b00000524400422500209180f2178990bf0bd0721881891ea0ee03402e05110a0850840f689a000004002,
0x25f2332260f981020d0940f811a0361910fa8021ee18d8a300015011d1c01c31c281000089b87585824b2271fd00122522d8781aa1ab89e20e0931cb89f8a01fe1ff20015b2200910060ac0bb1881891ea19519415e05a21e02f21d0ee2090720ae0bf0168a10002368098842400b81d20061d10a58a000022822b1fd1fc1fb19924f02b02c19880c1c91fe1ff2000b415b22021e05509100a00621c1380ac03f05a1ea15e19f19e89f00024b87522d8588781aa1ab89b2271fd00189c89d1fe,
0x1fe21b0af05481100080916718010780120120522412507f0761ee10418d18e8a80008752228a117d17e17f00500489b85824b2281fd0010021fc1fb19924f1988a51fe1ff20017622002b02c13821621e02903f88f1248a68a420d12305405a0b08a700000622819919800500422b19e00c00d01719f1e223c0a714021b03620920616d1e41ee8a600022d1fc1fb25f8091c81808012248a31aa02b02c1ab1382161ac02903f8a420d0941231021b22301b18a50000d20bf07b0880ef8a4000,
0x2a1ae1048b100017614d2020db0320332168b00001d921821a06717116204d2031738af00087585824b00222289b8a100417d17e17f8ab20e0938ac8ad2002201e60068110bb00b8130002258091808012240bb18818918b16518c8ad0001cb20e0050041fc1fb24f80c1fe20017622002b02c0061382160bb03f00b0ef0bc0868ac0008752228a117d17e17f00500489b85824b2260028a78a81fe1ff2000e82201e620500681181210712507f0761ee10418d18e8ab00009009180f812000,
0x8bb10716b24480d8bc00081624f8b98bb00000500420c1fe1ff20012312405481521800681600000500420c22d1fc1fb1801c88142248151308b80f91aa02b1ab1382161ac02903f1231b21b12300a70a601200b1d98b90002082441dd17304f03803d00b0a68b800020c06c06a0ca81500018318416918581400020c1fb0b80060070b906a0c41a200f0101a31a40ba07f8b201d8b48b50008b31fe1ff15b8b400022d1fc1a58b18b08b30001d98af2208b20001aa1ab1ac15b2041b00db1af,
0x2902d1ab1021ac0941270d408600e1558c10000b82241831841850060b91d11d21d315b1622012021cf0560db1ce0d812c0311cd04609407f0ff8c00000b82241831841850060b900714d1771541aa20320402902d1ab1021ac07f1261270ba0580860212211091740518bf0000b822418318418500622819924f1981c88bd14d0fb1d103e03d1d21dd1d30b58be0002372311aa02b1ab10a1ac1d41b61261d51b81b98bd00020b20c22c22e2221fc8b500400517d17e17f816180814224815,
0x25a8c900001f01d0150d60cc0788c800024b1fd00322500223622222d85887581320c20b8bc0938c300400517d81617e17f1808142248150bb00b1880bc18908508618b0ca18c06b8c58c61aa1ab1ac12312416005920805d0d717316e0488180001760f90f815220124403403a1730da16e0658c60008170f90f82448b80341731320d70658c500002b02c11081700020c0b80060b906c06a8c28c30008c11fe1ff15b8c20000b822418318409300123522d1858be8c014d1771548bf1aa203,
0x1c30871131c00420471c11480d30490782598d000020309024d25e00217321b14304705802111825a09a07203c0411118cf0002038180091fd0010021fc8c98cc01f21613b04c0521488ce00009825e08f08e14920111a24e11d0560b52180e400f01005a05c1428cd00009109008f08e8180090080030028c901d0158c80768cb20111f24e0720b70ce0d30188cc0002038ca03e03d0e10e280705c2188cb00020317905821820711e1200590730e110f0478ca00020300217321b04703e058,
0x24e11d07021a10d05a08716f8d70002038cb0e108910c0460e280705c2188d600004c03e1f78d500007106f12210d0738d40000031fd24b8180080091d82501a61a71a81a90990240918cd20309002824d25e08f08e0010021fc8ce8d02168d201f0158d113b05214804711306f0870cd1220708d300020317321b14304705811807007215a0cf0188d200001f01513b0cc05207106f1178d10002030910902501a60081a71a81a909902824d25e0091d82330028cf01d8c817c07620511e120,
0x1a71a81a909902409824d25e0c519800f01009a0c604507110411f19a19b8dd00024b2501a68180081a71a81a909902402824d25e08f08e0091d81fd2260030010900918cd2038d38d48d78d901f0158198db1228da07001d0cd8dc00007308710d8db00011b12219107007210c0ce18f18d8da00009109024d25e0028cf8d28d900001f0150cc8190008180090081d824b2501a61a71a81a925e24d0990280240031fd0918cd2038d38d409008f08e0010028c901f0150cc8d51488d620111f,
0x1bd8e400015310400f04509a8e300024b2501a61a71a81a98dc17720381800809902409824d08f08e0030010028e017314304c8e100f01a0c38e200017720324d25e09a14104520510511f0718e100020d22824b81800808e08f8dc8dd2501a61a71a81a917720309902402824d25e0092271fd0010021fc01f0158df21613b05204c1488e000007617720308f1d800101d8de0c78d502121920724e11e2010590e18df00007607106f07811f1220d320508a19411e1151971968de0002501a6,
0x1738ec00009000b00c0cb1e00738ea20912011e20606311a8eb00011f1222068ea0000280910900028e58e72091ec04503d8e820611a11d0638e900020920402817321b04704c06910f0e60730631201de0771c80d61c78e80008e620620811f21907007200d0d58e700017304703e10f0700731228e600009000b00c8191e00780d61c71c811a11f11d0638e500008f08e24b2501a61a71a88180090081d82282321a925e0990240988dc1772038dd8e38e21021031bc04508709a11b8561bf,
0x8e400508f08e24b2501a68180090081d81fd0010021fc0280242168ec8f02022042091ec0de0418f18f320605b1738f204707611312106f8f400011a11d0638f30002092020b117321b04706911306f1210770d600f01309b8f20000908eb8d10768f10008ed8ef8ee00b00c0cb8f000020620811f21907200d0d58ef00017314304700d15a8ee0000700738ea8ed0000280910908e400508f08e24b2501a68180090082340010021c68e90768eb8e72042091ec11e04506306623d0e620604c,
0x4105109d10b0110130720ce8fc00021b8ed14300d0d507211805805f0e01450518fb00081a0280242168f02091ec04504105110c10b0708fa00002202321681a00024b2501a68180090088f71fe1ff2001e72180240540de8f80000910908e400508f08e24b2501a68180090080030010028f42200a020720824e0252018f51d98f62041ec0de04105909d11e0110130770ce8f700021b8ed14300d0d507207807711812105805d0de8f600022020700b00c09d0cb0418ed1ec8f5000091090,
0x20806821a90400004704c15a1060701db8ea9030008fd2042091ec8f304519b10416a19a06319811e0760770d69020001fc2161fb8ff90020320620811f11d13021807106507611913306190100021b8ee07011f11820505f14514405190000001f00b00c13b0cb05207011f8ea20608a1488d104c8ff00081800800924b2501a61fc8e400581a8fd0030020900918f88fc8fe0001fe1ff2001e72180240540de8fd0001fc81a08f08e1d80011fb8fa2200a020720824e0258f52011d98fb1ec,
0x14881c0000090081d800581a22020720881b90717314300d04b90890a00010710607608712081b0001c604c03e1c70d307807710811012008a90800022020801f00b00c8ff2150cb05224c14804b9070000080091fc00581a8fd08f1d823422802802421690290190490520320620812e11f11d13021821907007106507600d0d513307b05c12f0de0569060000280051431738ee00d04707011f8ea1c807c1061c604c1c70d307d0781161050459050001fc1fb01f00b00c13b052145903148,
0x6f08e00117321b14300d09f01a91107c07b0d091200081d08f1fb91011f1e107015610a01003e17c9110002012050e01440581e211991000001f00b00c13b1db09f0528ea1741da01a90f0002091ec81d0000080092501a61fc00581a8fd08f08e1d82341fd00120d9062200a020720824e0252011c881b1c61c790c2041ec0de04105909d11e0110770ce90d0000090081d800581a22020720881b1c61c702590a81c21501f1d914301a0ce07d07811e1091210590511e20ec90c00005204c,
0x8e400581a8fd8fe90d9132200a02072080251039181ec04105109d00b0111f621b81e0ce06910b1fa91900010306f22020820708f08e0011fb9141731431d901a81e91704b10724c0870cf8ea12008b9180002080011431d901a21b17308f08e1fb91191505111a14506491700007c07b0d081e00091004105110a10b07091500022020801f00b2151db05211b1450649140001fc81a8fd08f08e1d800102802421610210304204581d90f91220320620812e16921805c0e00e905691300081d,
0x17620214317301a0471ed15008400e10d0cf0d108891f0002022011fe1fc1fb01f01513b0be0bd0528db1741450180560b211b20391e0001762022011fe11f17c07203e0c10fc8db91d0001762022011fe22115207211806105805f0e90e703d81f00020204109a02121917420705214414705791b0002501a61a71a81a909902814d0911762022011fe1d823322b20e1de11f8031a107211a0c11520bf05607619e1451a00511ed91a00024b2501a68180090081d81fd0030021fc08e08f,
0x4714806011992700017620206205621914500d0510bf0fa0779260002022011fe0011fc1fb01f80f13b09205211a1450569250000028120720740bf8ef00d14392400024b2501a69191762022011fe1a71a88180090081d81fd0030010021fc1fb1a914d09909009102802409891a0fb81f04191b09a00f82092192217321b04703e1ed14c08005811892300001f01513b0be05207e07f1481160479220001762010980fb14d81f04109a00f82091d0910991fd91e91f9210002032080b5820,
0x900824b0011fc2501a691992300581a92992c0f80240250a092d0002501a61762021fe23700209009181282100d92a1d40fb2450250a092c0002191432088210000bd0bf1d60721d711892a0001fc81800992300581a24b2501a69191762022011fe0081d81fd0010021fb20d20e1de11f9249282200a00f920720805902507681b0fa04a0410519250eb14521b05f9290001762011fe20211f1fc81a1d80011fb02821692592611a0800fa04105117414500d1e20bf0789270929280000fd,
0x22005505424919919893820906982502b02c2161470450410510f20ee07193a0002090de1ec0388250002202181fc1fb21900d0d307293602b02c21682413413506106f0ef04103f1449380000780770ef0f70418240000de0340380f40e00770611349360008228239349350009332400f00c318e18d93400022819924f1981c887993300025f09193124f9301c88f38230002400f00f30d30430720f593100022819924f19892e9300001fe1ff2000ad82200025f1c80d311f07292e000818,
0x2022091ec8282200a00390de05914b1c41c01c294100004503810282800008f08e2268272012051c80e024f0f018e04518d22024c0c893f00008f08e22623d11f1910708020c818d82700008f08e93c24993b24f8f31c882600022d1ad2511ab1aa08f2200a020724e2011c80e024f0390512400de0f50d305b1fa93c00022824919924f1981c80d311f11d08b0701c31c21c00f415a04f93b00092d22222624b81800800908e08f93517d17e0052281fd0030011fc0900918231fe1ff200218,
0x440e920921982900d9469490001040f203794800002902a1458290000e009f09e20501a03a1300c80f70899460000090082002180540552201ff1fe24919919894420906982502c16e14706f8281310780760d69450000082002202490092180540551ff1fe00521900d0d394202b02c13b01f94316912d03418306f17b22416e8110659440000780770f20f70459430000de03403818309f0e00f422401a20507708b1ee1369420001ad08e23322d25f2511801ab8011aa22482620d1c593f,
0x1fc1fb0bf15e1c31c21c00f324f02b02c1c813b15a11f01f08d08c8210c00f416e01a0361e20a782982a00025f23323222617620111f81008320d0940f811a9481bf18e1bc18d1be94c0000090080028788221aa25f8091ab0b91ac15b20394a20e0930b822418318418512612705808121b0bd01594b00022889d19924f19887a94a00092d81800900824b2281fd2260030010022221fc1fb08e08f93500517d17e17f93a9411fe1ff20021822005505494520d82816912d03418306f224948,
0x2160ef82408813595200092d22222d24b81894994b17d17e17f95020e0938ad95100092d24b94980922222d81894b17d17e17f18080122425f0050090081fd22694e20220917612594f0c10bf16008108907f0760690bc0c801f18d17518e02c10495000007d0778ad94f00092d24b94980922222d81894b17d17e17f18080122400523222600100294c1aa1ab1ac82a20d0948ad1231b21b123010218e1bc02918d1be1031bf07c11a11b20694e00022d1aa1ab1ac80122425f0090082331fd,
0x1a61a71a814d1a982b00081800900824b1fd00122522222d1fc92d94994b17d17e9511fe1ff20017621805505495620e09312315c0912249521830690e421a02900e0e315e06395700022015f17622217d17e95512320d07612520920521916b12f00d02c07e0bf94395600022021815f17622217d17e22509009195220906995408907f07624915c02b02c2240ea18303d10a95500020909112a0639530340420e39540000910f31ea0f403d95300000521900d0bd0bf1880721890ee02e02f,
0x95e00020c8142240f82301b11b217620122622516b1990361980fa95c09207f0bb15118818909424595d00020120c12c19105680212f18d06b0ce95c00020b20c00900823700223622e8220b80b922406c06a18318418595a1aa1ab1ac15b2031b01271af1ae10302902d10209207f1268be0ba1d705800f24221b1531d401f0150861f795b0000b822418318418517614d2012021d11d21d312d05612c09209407f8be0fb0db0d803c0310ff95a0002501a682b00581a0f80240250a082c000,
0x9640001d81fb1710990242430a201c01d0101d91e221a96300023622a23522922322f1d01cc19d19c09882f00022222d1fc24b81800800995720c20a20b82c95b17d17e17f9601fe1ff20012321805482e00000800982d20c22518081422495e1aa1ab1ac1231b21b12301030291020920940bb80f0111880a818904d18b22018c05912896000006a06b0c182d00020c8142240050090082282251760f82022301b11b295d0930bb00b0111880bc18908518b0c818c0941342450800a00fa039,
0x8fd20320496b06e06d96c82121b00d0580d511807296d00001f00b0cd96c0002042038fd1d896a2200a08f52078fb96b0000288f096a00082f0020010031fd08e09009182e20f9642501a68fd1fc1fb09924d02409800f01009a9681492012130972070571429690000450280910901fd00220396696706d10f0412211120580721189680000910908ed96510f96700004714817304901d13b96600003d0418d02169650002501a68fd1d81fb1719630052432201dc2081f606411b0cb073,
0x2802404510c83200083197797800097200b00c0cb97700009924d02802409800f09a04510c8319760008ed06d83100082f0020010031fd08e09009182e20f9642501a68fd1fb96900597397120120209711a05697400006e06d07596c97220911e12106697300082100d0cb1f62202130282068ee9720001fb96d8fd1fc96e2091ec8f39702200a01f604109d9710002091ec02802482504521605b04183009b0a701197000000f0101428300008fd1d88ed8ef96a2200a08f52078fb96e,
0x1a608e82e0030010021fc1fb97f00400700925e24d09883102402509997b21000a03613809a01601915815903b98000009182f2501a608e82e0030010021fb97a00a00600824325283481d83317201997e2001e797f0008310c80cf07807711e12105a06514604b21002702517114a05797e00004a05321183400020520721383300024d09802521003604b1e880721397b00009109082f2501a608e82e1fd00300100220f8fd9649749760059782022091ec97106d8322200a01f604109d97a,
0x411441461dc06403e11b2110522151471f001f1e29890001d820f8368331fd1fc1fb02802421698720d82817214600f0131561780a607006d03e11f09605b0521479880001fc0282162431d820f8368331fb98697706d9008ff98700098507a0791209860009048218ee00d07098398500020620821383600011f8ea20607c17314110604703e0130a99830001d820f8331fc1fb17709920302802409800f01009a14101d21613b05181c0969820001a902202300400521683500009082f250,
0x14301e8370001fc82f2501a61a71a883598d1fe1ff20025e8fd0df00500824398e0001fc82f2501a61a71a883598a20924d1ec00598c00825224383498d0002091ec20f98b2142200411f609d98c0002091ec2042021fd1fc24397082804520d16a8f306307511e98b0001fc82f2501a61a71a88351fd1fb83383698900a00600825224383497b14604b2102110270250521711471e206705700c0b014a05a98a0008368331fc82f2501a61a71a88351fd1fb20f1d89820059882142201f609d,
0x99600018209109083782f82e0030010022221fc99300a00600899417d17f8391fe1ff2000df24480d21321282505499500009109022525e24d25f8310cb0d50d418807206f1891681ea0ef04999400018220f99117d17f8391fe1ff2002182200540de8250388330e099300018018183900025e24d25f8318338368380cb01401314199100001c01d14183800008e82f82e1fd0030010021fc1fb2501a61a71a883598098e00400700924d09883602402509997b21000a03603709a13b020095,
0x5499a20906983a21a01e99b83b03804583c04f99e0002160410a70a601183c0000e90ea02d83b00082f0050910900030011fb24413f1718990130290cb0f107399b00020021805405522020f0051ff1fc1fb83383621321900d83a81180d00b04d0470501571440ab04199a00022400f0101831720e404f02d13b83a0002001ff1fe1fc1fb82200a0060080ac23e21220520605b0ae81101901b0b099706317a0b302901e13713802b9980000ac05b99624421d21e02f99700020680b14802a,
0x300100222d1fc1fb9951aa1ab2511fe20099800599e0060089a09a184021613803f02d1ea21e1950690661940b09a500002b02e2118400001fc1fb21613803f02d0ef83f00006f06e0d283e00020982f0052001ff82e1fd0030021fc1fb83d21205506913e17199b83b01e02d04f13b9a10002001fc83621381100b00c0cb06d83d21d02a02e02f0f213b06f01e0d29a00001fc24480d83d00082f0020010031fd82e08e9951ad83722d1aa1ab2519980052001ff0910901fc20f218220055,
0x60079aa8450001771ff0980c22301b51b11b21b484400018e1901661918430001771ff25f20420320f0998388420470500ab9a920d24182800f09a9aa00005004715a07006d16824905103e09a0a90139a90000dc0dd04f0512168420008371ad82f82e00300100222d1fb0900919a50040070099a61aa1ab2511fe1ff20082223e0ac00a2122050ae0160190202391b51b31b12300a20a102984100000900700499109809502009a0380390362109a60000910908371ad08e82f82e2271fd,
0x9b49b60008341460e004b2011709b50001fc1fb21613804e03f0f21081bc1be1bf11b08a1f20d49b40001fc84224484800080122400500420f9b02091ec8462142200390411f609b84700003804f0450a784600000420f80122425f0058338369af2142201f609d1d41b603f0412421b80e00e91d70571ba25b1bb9b00001fd1fc84224404d0470509ae20d0c882807006d0e011f2019af0000ab1fb98615a06d9049009ae0001ad08e22600182f22d1fc1771ff2042518331ab1aa84318d844,
0x80122425f8338368489b79b920d0c807006d12211f08a0821eb20116c1080e01f623a8490008338368481fb9b88341721460e001304b20125321309711b0649b90008481fc2169b407106e16811f0512010e09b800083383684880122425f1fc9b52169b620d0c807006d16811f0512010e09b700083e]
private def mask2 : Nat := 0x7bffffef9ce848f23ffe3f77e0780e81800600020000000cfffe58404800b94398a9620830a50d9240000000000000002d000000318031800001e901b9003901b901f00031013101940035002d000000000000000080008000002d002d017d003d01b401b500000000000fef18000000000000000000000000000000000000000000000000000000000000000000000877004b0009000000c3f000000410a44c3f00000000000040b00e06000000000000e06100000000000b071000000000000000000000000000000000000000000000000000000000000000000000000000000000800045f737fffe2f39afbfb7f7ff0000457f817b5957fd39b53ff0008100003c89700011011a373df0002000000000000020000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000860061800000000000000000000000000000fbff9f3a70f9c04618fc758122a0fbffffffd9fffca4e77bc70e01fc00000080020400
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
private theorem batch2 : Consequence (([] : List Cl) ++ out0 ++ out1 ++ out2) :=
  extend out2 mask2 369 ws2 batch1 (by decide +kernel)


private def out3 : List Cl := [
(0x8280000,0x12000000000000000000),
(0x100000000000000000000000000000000000001000000000000,0x80000000000000000000000000000000000000000000000000),
(0x2400000000002000,0x1400000000),
(0x10000000000010000,130),
(0x400010000,0),
(0x400008024,0x400200000000),
(0x400008024,0x10200000000),
(0x3000000024020080,0x1000000010000),
(0x800400020004,0x1000000000080),
(0x500000024,0x1000000020000),
(0x1000000a100000000,0x200000000000000a2),
(0x400000000002020,0x1110000000000000),
(0x4200000000004000,0x620000),
(0x4018000000080000,0x14000000),
(0x80000008810,0x50000000000),
(0x40004010,0x14200000),
(0x200008088800,0x170000420000),
(0x104100400000000,0x4400000200000000),
(0x201008080000,0x160000060000),
(0x802400040000,0x40020000),
(0x704000000,0x1000000080000),
(0x900000000000,0x44000080),
(0x40014310302143000000,0),
(0x10000900100000000,0x4000000000000000d000),
(0x882000008800,0x50000001000),
(0x10c00000000,0x401000000000000),
(0x600080000000000,0x100050002),
(0,0x20100030002),
(0x10000000400000000,0x1000000000000),
(0x4802400000000,0x102000000000000),
(0x201a000a0000,0x40000),
(0x300030000000a0000,0x1000000000000000000000000000000000000000000000000000),
(0x10000900100000000,0x4080000000000000000),
(0x4081000100000000,0x80200000000),
(0x81008080000,0x20020040000),
(0x10004081d00000000,0x8000000000020000000000000000000),
(0xa0000201e00000000,0),
(0x10084008500040000,128),
(0x200600001002,0x20800000000),
(0x60000000c000840,0x200000),
(0x10001000100000000,0x810080),
(0x2010007008c0000,0x2030000020080),
(0x10001002100000000,0x2000000000000000000000000000000000),
(0x4280000000800000,0x10200000),
(0x600000000000000,0x1010000),
(0x882400008020,0),
(0x400000005800000,0x2000002440000),
(0x10009400000,0x220000000000),
(0x90009480000,0x20000000000),
(0x300600401002,0x40000),
(0x1300100000000,0x80000000000000),
(0x40000000000000000200700001000,0x20800020000),
(0x4280000000800000,0x18010000),
(0x1010109080000,0x200060000040080),
(0x3009110109080000,0x260000040000),
(0x10008080000,0x160000000000),
(0x110201105010c0000,0x40000000000080),
(0x80000,0x240000012400000),
(0x2420010401040000,0x10100000000000000000),
(0x40199410c4a0980,0x200000001800000),
(0x10400000180,0xa40000000040),
(0x1000100088000000,0x202080),
(0x820288948890001c0,0x10000000200000001000),
(0x84008400840000000,0x10000000000000001000),
(0x2420110406000000,0x10400c0),
(0x10400000500000000,0x20000000000),
(0x10091000101800000,0x20000400050000000000),
(0x6008000000080000,0x440000),
(0x2000304600429000,0x10000040040),
(0x10018006505480080,0x20000400010800004000),
(0x802400000000,0x4040),
(0x12200100500080000,0x30000040000),
(0x11805100000000,0x2000000000000000),
(0x10000000000000000000000000000000000008211806500000000,0x2100000000004000),
(0x40284000000000000,0x10080000000000000000),
(0x10200100501080000,0x30000040000),
(0x281106502820000,0x3400010000040080),
(0xc080080,0x1400000001040006),
(0x10200306500080000,0x2400010001040000)]
private def ws3 : List Nat := [
0x2880185700020f07e80100021c21b2142a224824722506f05c2a01542aa02885500021c21b21a01101021521423224f25905c05b85322506f29f2a004705705011624b2a104c1540d302285400001101021521429a29c24829f0e62a228903005505815015d04085300001101085021a21b21c11185105b24f2470120142a285200029511029a0471128510000110102152142822a71b51c228325e2ab0142ad21e22520c2aa29b1fd24b14d04804d0561100d305f1bd0e81bf0631c0108850,
0x85e0001cf1a421a25b1ad2651d11a526326b0941ca1e816e80400025d21c21b21a85b1b225c23b25b1ad2662651d116205b2152532472211120570500b004a0b50c505101a0c685c00021c21b21a26625d16419c05b29923e85b0000420412588030001d71d880200029d1d609329929821726926100700126d26826000325c2652152142a62a90100111b31b48521d21d427e21a21b21c8540120148552a524b14d03a03e19125785706f0692470e822201b28d85800019329a2560591a0194,
0x8612312172410618628071570b205c03c24f14d01486500003a03e0b180700003b0400b180600021b21a11011204786200021a01b0260ea0eb23205b01e0e686100025d1cf26625f1b885f2271a71b921a21c05b23e25b2652261ad1d11708050002661cf25d1a421a21b21c85b1b225c23b25325b2651ad1d11a516205b80424722111205085e2610931c116d85f0001cf1a421c85b1b225c21b25d21a23b25b1ad2662651d116205b8042470612412172532211120500b085c04a2600c51bc,
0x19c01a02f86986b00021b21c24021724106122222186780519c01101025321a23b0120140e601a01b86902f86809309b28b10008207413d86a00021c21b21a23b21580519c0112530a700786615803e0571508690002782142800b204f03e12612727086800080521b19c01021c25321a86521821986604f0558070b105625a0ca05b01b1100c804386700021c21b21a23b21521480519c0110102531570b305c05724f14d01486600080521b19c01121c21a23b215010230214253240221222,
0x25321a23b86786e21886604f80903e0561a525a09409305b12511004687100021c21b25321886605521924121a23b86700121521480519c0110100b404705724b04c0590b600886f0bf2251a216001c06b0e805b06711e80900001101021c05c1fe24f01a0120d386f00021c21b21a23b86700121580519c01101025324022122280801b23121786c24185106186e00021a0ea0eb05b0e601201e23280800021b21c24022222186780519c01021a21724106186a23286b0eb0e601e86c00021b,
0x20a04705701a0d387600021c21b21a23b87180a00125380519c01100e27825b1ae1af87224021886604f2192412152140108621101b704704325e0b405604625a05c27106701701c0dc23101a80b20d17b17c20887500009409312580b00021c21b25321a23b80519c01100e27825b1ae1af87224021886604f2192412150102300b101705625a05c05b06f1100f41b725e80a00021c21b21a23b21580519c01101025322120786205b06124f2410122172aa23102687200080521b19c01021c,
0x4c1a320401809487718487a00000121426121a21b21c11111004786222129580500f00e2192188762162982420670658781c304f1c214e0f60220180a787900021a21b11021c11186200129587680529824206725a04924f06500400f00e2782141b725e0430472212632181171181cc1cb0f620101702602817d15515106e01a87718d18f09607a21087800009307312787700021c21b21a80519c23b25301001125b87100e1ae2781af87224021821986604f87505b25a24f04c0560120b4,
0x86222129500f00e21887621687b1a627223e25a24f21427800104987c2310ba02604f04c0cf0ec01806524220409509487714429418387d00021c21a27223e00121b1a626e8768052980962421290650ec1f40281f30d104c12208207512687c00080521a21b1101b725e21c11104304729500f00e21887687a23e0ae05c0040f40af01c0550580e087b00080521a21b1101b725e21c11104304786222129500f00e2192188762162140018792310ba01b01c04f0f515506e05c06625a242049,
0x20401809487718488200021c21a05b23e00180524f01221421b11100f00e2192182160042982a288014d05729111214e2420280650f60180220a788100021c05b24f25a21a21b11126321980504f04c0560b60572911122420651171181cc0601cb0f60f902688000021a21b21c11180500f00e2188762168621102951b704704325e87d2300170f405c23e25a24f21427802602823114e00400504c1f980c2420f220b01a1a687f00006506624580c00080521a21b1101b725e21c111043047,
0x4c0560cf16501801906520409487718488600080521c05b24f01221a21b11100f00e23e2782198840cd0472912071120d12420280650ee0180220a788500005b25a21a21b21c11121904c0568800b620705788400021c21a87f05b23e00180524f01221b11100f00e27821421887621688123101b01c0262aa2911a28820ba04e0430d688300087f05b25a80500f87621688123101c21c21a23e00124f01221b1110262aa2911a205a00e21415527820701b21904f04c8800031a11fe0661a3,
0x86227223e00100f2788762982420650660ec12101787c25088900021a21b21c11180500f00e21921887621687f05b23e25a24f2142788872300170260282310040051f804f04c0568840b705729120711215215501880c0f920406009418318407807319588800080521c87f05b24f01221a23e21421b11100f00e21887621600188388528f2310262aa8860cd0ba04388700021b21a80500f21c87f05b24f01211187621600e23e00188388528f2310262aa11229100327802a1a122225a04f,
0x27821426329120711224206516511701780d1cc1551cb06611429004c1180601a917f04309422912f12e08488e00026121c21a80500e88801301027223e21421b11121886211029504704388c0ba0d188980e1c30651c20ec88d00021a21b21c11111004780500e8880130100ed29586227223e00100f27821421921887621604f8890a980d0ec06524200380e15102a02b2510d206e05611488c0000250310f280e00001702625080d00021a21b21c11111004304780500e8880130100ed295,
0x21829111280d1650cc0652670432421d90031db1dd8940190310d215105602a25425106089500009500325002a15102527310289400021c21a80500e01301027223e00121b11100f2781a62192160042980968920cd0472912071120d12420650250310a78100180ee89300021a21b21c11180500f00e01301027223e27821421988e0572aa01788f22580f2588100f106606e24389200002502822e81000004c0560b680f0002421a215505906625888f00021a21b21c11104f80500f00e23e,
0x6509719d12a12601702608918689b00021621c21b80d0a80ec02b06514c24200389a00000400580c24280e20b14e04c04f23989900021c21a80500e88801301027223e21421b11121887688d8938970cd0470430ba89800080500e21c21a88801301027223e21400f87621688d8930a900121b1112782192188952aa80d02622581111422229201825106006e0c189700005704f05620a15002b81100021a21b21c11104f80500e88801301027223e21400f87621688d8930a90012781a6219,
0x21c11100f87600400589e0cd1670d126704380c0250311d92422021db1dd89f00021b8058880101a687609600500426221a11229189d89821c11100f00e01327223e27821421921821604f89223909504c05620b1241c90431c80cc01725015502880c1522040182a389e00089821a21b21c11180500f00e88801301027223e2782141a62192188762168621102950ed0470438990a90ba04f89a09889b80e89c06e24300323915104902b15289d00021921811404915201902b0f589c00080c,
0x21a1118880100138988a40470570500cd2380b70568a500021c21a80500e88801301027223e21421b11121889f8a30cd0ba0438a400080500e21c21a88801301027223e21400f87621689f0a921b1121112782072918981a626f21921804f8a00988a18a209707523904c0561a802515115202b8a300012a1260820891468a200021b1a680500e87621c06589b1170ef1f51f68a100080500f21621c21b80d0a816502b06514c2420038a000021b21a11229189d89880500e8880130102721a6,
0x21b8ab19f11b00606723c8ac00021b8a521c21a8051d31d226523e05c81201005b00f00e21921887621605503e8a901225e1b78aa23101c01d15015203f01e1200fc2228ab00021921821600400525001901c1501521a303f01e16022206b0f88aa00003e05504f80501000f00e2182160f401c2310048a62898a78a900022506f2a081200000500403e0552192182160f401901c1501521a303f16006b0f81a90220430a72091a78a700009609b13212608b8a600080500e21987621621c21b,
0x42220bd8b20002162500050982311ab01d03f1508b10000190170cf81400021c21a8051d38a51d226523e05b05c00f00e21921887621621b0108ad04705705011624b11505503e04c80f15000301801981301201d2310052502250690bd0f82228af00005005704720a0d301a81300080501021c21a1d38a51d226523e05b05c00f00e21921887621621b8128ac2300170f401225e2501b700511623104f05503e01d0b715203f01e1200fc2228ad00021c21a8051d38a51d226523e05c00e,
0x8b705c05b06715511024201c0438580c92300298b800005504f25a24f04c0568b60430c60c501a8b70008b52300280260c98b600009387728a1498b500021921887621621c21b21a80500e00f1d38a51d226523e05c05b8b22590122720108b303d20511a2210bd0042310bc01b01c0260f50f30698b400021625706f0f401901c15023103f0052568b300021c21a8051d38a51d226523e05b05c00f00e21921887621621b8af1a627216701201325e04f03e1b71158148b122506929f0bc0f0,
0x5c05724f29120711214e0282300010938bd8582310ba01b0430c68be00021c21a24206506617e16302f0220a78bd00021c21b21a80501225e24f1b705b11081500005504f21a1a519b80501101087621621c21b8b92912071128ba01424f05c05b0670e501a0200ca0cb23005602209387710512714808f8bb0000558762168050100118b920729121a1a519b21c8b78b805c05b2310f401c8ba0000550470570c624b01a04c0d38b900087600521a19b2141a580501101021621c21b291112,
0x23e21480501024f25a00500403e01121921821621b8c115501c0e88c228f2300b702803c15415111701a0650e58c300021c21b24280f03c03f11716006506b2a08c200080501021c24f25a21a23e0050040112192182168c028f2300281511a001a80c0e58c100021c21b24280f06403c1178c00008050110108b421921887621621c21b21a19b1a52140948158bb8be01424f05c05b1168622950470430670ba0e50050202422308588bf00021a19b2141a580501101021621c21b27819f14d,
0x2090431a78c800005b05c0f401c8760048050110108b421821621a2148c623002915415106701a0e58c700005c8760050048b421821c21b21a8052988a62420672a015e06b1781800930721278c600000500403e80501101021921821621c21b21a23e25a24f21404c8c38c415501c0e80608c22a01a311828f0652300b702803c15101a02f1a81aa09a8c500080501025a04c21c24f21a23e00500403e0112192182168c028f2300b702803c1511521a001a02f80c1aa1a809a8c400021c21a,
0x8cc0008050118762160108c923101c01b8bf03e05504f8b421921c21a23e25a24f0ea21404c0262222300d60010431a215503f8c00668ca2a412208b08c8a28cb00021c21b21a09909a09528a8b513c8ca0008bf03e0558050110108b421921887621621c21b21a0040058c822511d1a006f06c23e25a24f0e802801b01c23015329803f80f8c90008762162188050100110550042898bf03e04f8b421921b21a8c505c05b0f401c8c722d01a0e50672a00bd1a006b0290f823002f8a60a71a9,
0x8768b403e8ce8cd01424f05c81205b01121821621a0052508cf2300200290e51a00678d000021c21b8bf8050108768b403e8ce8cd01424f05c81200525001c00422c05504f01121821a2988a624206711d1a015e06b0291781a980b04303c0d58cf00005504f01101021921604705724b80f0b704c0590030d301a0d822d01c2982318ce0008bf03e8050110108b421887621621c21b21a8c923101b8cc22511d06f06c23e0ea21406e0c18cd0008050118762160108c923101c8cb05c05b0f4,
0x87680501121601021c8bf05503e8d101221b24f05c8128d323100500405b8b422c04f21921821a2988a624206729f11d15e22206b17817f0948d400021921801b01c01d15015203f01e16c0fc2228d300021b80501021c24f05c81205b8b422c03e01121921887621600400525001c8c62300b723902903f04c1a011e0678d20008bf03e8050110108b421887621621c21b21a8ce8cd01422c24f21405c05b8128d023101b01c0e62500012300200e506711d0c106b8d100021b8bf80501021c,
0x80501101026321621c21b21a8d705c05b11b2210671190e51cc03c03d01a1cb8d823101c0f40fc0148d900021921600400522d2422142982970b78d800001101021821621c21a23e24f21401414e27819f14d02803f2300011a201c2310042981602420668d70008bf8050110108b421987621604f03e8d101222c8d505724b1500b780f01d2982318d600080501021c8d101224f05c25e1b78bf03e05504f0118b421887621621b21a8128d32310058d22508d42300200290e71a00678d5000,
0x4302c1d91551a21db8c003f1dd8ca2852a412209308b0ff8df00080521a21b21c0e301401227225a28103e23e2142192182160040052878dd2988c08c21550e802702c0cf8de0008050162192182300b702803c15115216602f8dd0008b487621c21b8050108bf8d68db01225e24f1b705c05b1168dc0008050110102168da0470570500d72a18db00080501101021921821621c21b21a8d922511b1a005c23e24f21401402827814d23003f00114f01c2310e800429806c15e2430668da000,
0x109814b1ab03f8e50008942428e400028103e21c21a80521b0e301401227223e2142192182160040052871551a28e103f2980b78e300021921803103215281600021c2428c00662588e10008b48dc28103e04f80521a21b21c0e301601401227223e27821921887621625a8df2250e411d02806c2300cc0cf0e800104302c02b15a00429815380f03f8e000080521a8b421b21c8dc0e301401227225a04c28103e04f01623e2782140e22198762168de23102a0260ea2300cc0cf222001267,
0x1dd1291280940830fe8e900080521a8b421b21c8dc0e301601401227223e27821428121921887621604f03e8e70572aa1500b70260280010aa0e400429822588f80f03225a8e80008b48dc28103e04f21a21b80521c0e30120e20161a62188768e08168e62250e411d02502806c0cc2670431d915a1db0961dd19a1a92852130828e70008b48dc28103e8e081604f80521a21b21c0e301601401227223e2782140e21a62188762168e30a90261650cc2671d91db1dd8e51558e40648e6000216,
0x25901401201621821621a0108eb23101b01c0262308ed22506f06c23e0ea21406e0c18ee0008ec05c05b0f48ed00021c21a23e0ea21400106e1558ec00080501021c21920603e25703a25901401201621a0040058ea03c03f20525628d06f06c01b0e88eb00000401021921821621c21a1500b724b80f29823e22d05c05b01b01a02f0e50670bd22206b0f88ea0008b421887621621c21b21a8058dc1a62810e30160120142720e223e2148e80cd14d26704704303c1d914e0ba0d01db096022,
0x400506906c2452572982350a704d02f15e0de0528f200080501021c25901401201620621621b21a8f005c05b11619f0f421401c22b00400522d25601a03f0e524b06704811b8f100080501021c25901401620621621a23e21414d03c03f2052560ea00501b0a98f000080521c25901401201620626321921621b21a03a03e2578ee1a62720e223e25506121404c11a2361cc03c0030951cb1500b70ef00129806e0a902a02602c0ea1561652250640e41a80258ef00021c21920603e257805,
0x1901701c0dd23103f00400516029c8f700080500e01101021621c21b21a8158f505c05b8512950f400501c2318f600005524725a20704c8138f500087621621c21b21a8052198b48e92592060160120148ef8f32720e20cd23e25521404914d25703c06111a8f400080521c25901401220621921821b21a0108f12258f205c05b06f11681219f2570480452140442050bd0e600401b24a8f30008f122580501021c25901401620621921821621a23e25521414d03c03f2050ea01b01a0a90e8,
0x6713219508a07008706b14090100021c8050118762160108f403e8f923101c25001b21a23e05b05c21b8fa24b15004c8fb2228fc06b0c08ff00c81815190000018618508809e1278ff0000a30a112b8180001868a218508e81700021c21a23e05b05c21b2a01ac06722a23c1961900958fc00021c21a23e1a116b00306723c8fb00003c03f1201ab22209819019207c07d1348fa00021621700400515029c03f1608f900003e80500e01101005504f2168f781205724b04c8138f80002160f4,
0x80501101005521c21b21a19b8158b929120711224724806705b0010e523001a0210cb90400080501101005504f8f487621621c21b21a00e1ec8f603e1eb26c23e05c05b8f801225e2321b701801e11590122506f8120692511ac0570fa22a24b01b01c19004c0599021530a312317607590300022a21700c0a20c019822290200021b8768f48f621c21a8051ec1eb26c23e05c05b8f801001223201e01825e1b703e00e01105504f2168f923101c25090005724b15004c0591201ab11e0980a3,
0x90605c03e80501101005504f21621b21a90822506f8121180470572aa06924b04c0590d301a0210d80e901c90900090605b05c03e80501101004f21621b21a90700523101b01c0f50f422201422c2140020010c02300b706b0200570e511d06790800003e01101005504f21621c29a29c24880801b23121700428916003f24b81990700003e80501101005504f21621c21b21a23e24f24725a01201422122280801b0e82312170040052a281903f05716011d06c9060000b780f007819000,
0x21b1a604f21621c21a80500e00f1ec90d03e1eb81426c23e05c27201201323201801e1680f10d206f29a05709824b1ab05990e00080500e90c27201381590d00080500e05504f21c21b21a23e2472142212222078621140570610561688140180ab0020010b790c00005504f8f487621621b21a80501001190390403e90605c05b90901225e22c2321b701f01e11590a22506f8120691ac1a30570e990200224b01b01c05915390b00080501101021621c21b8f923101c2500021500578fa90a,
0x1b03c03f2310bb00591500080501101021c21b21a19b21491305c05b19f8628510140670010e723002091400080501101021c21b21a24724f22101411214d05791300080501101021621c21b21a00e1ec9111eb26c23e05c05b1161b704725e11b81229a0f400501c23191200080500e01101021621b21a81591005c05b8512950050f423101c91100021c21a23e24725a27820704d8139100008f487621c21b21a80590b90e2810e303e0160120142720e22470612210e411d0282aa90f000,
0x11623a04991a00005b05c80501021c25901401201620621621b11c8b306f2170f423101c9190008f487621621c21b21a80590f9169172810e30160120142720e20cd23e24706104704321427822122211d03d0490b825800491800021c21b21a80500e00f1d316705c23e24721426527814d1d220705791700021621c21b21a80501001191291491505c05b1161b704704325e11b81222129a11900503c2310b901c2140f424d01491600001101021621c21a23e24724f21422122201480814d,
0x25525b1ae0e206111c03e0490cd91e00021c9182061ce8f487621b91a91b05c05b91c1168f181204804523a91d00091b05b05c8768f491821c2061ce91a80501025901401201621621b21a03a03e11c06f0f401c23121700400529a29c2a580824b0b780f8198570bd28e2a691c0008768f491821c2061ce91a80501025901201621621b21a23e24725591522122204c05603a80811c01b0e823106c2170052362a50b781985885728e91b00021c20621b21a8051cd26423e05c05b91903e03d,
0xac0af2160030040ad23104301b0260d692600080501024f01401201105581d23e2159241a58b92912072478b709492500025b80501024f01225a05604c0110558138f51ae2182191b00b41ff25c1b41b392400080521a21b21c91e9222532592062160160120140340350d71f703723e24b27201081d00080527d21c21a03803903681a23e81b81c2811d092200000e00f27781c00001001124f27f01481b00021b05c05b11681a00021c21b21a8058f49182592060120141af91d27223e247,
0xb41590572aa0d302601a0e80ea06b92e00080581d8201d926701105504f25c8ce1b31b429e1b613c82113021108912a92d00008007f12b8210001da1dc1771dd82000080501024f01225a05604c05504f81d92521d21e24721821992681f0470430b425c1b31b41b581e9280af0ae00492a0000c60c501a81f0002192188050100110122158b90b401405504f81d2670431d91da1dc1dd0f401c0c92310282308a629617192800005e05d11881e00080501024f01225a04c01105504f813924,
0x1492a93021d21e1ee2472182198229321ed1eb26c82322d00800b80f93400001b01a0d30d904382300021e21d05604c80501105504f8130b421625c1b31b41b581e1500180190fb93200003c03f10c82200092a1af80501024f01401225a04c01105504f81d23e25b2651ae1d21d427e1d68201d926792f92e2472212222ac0ea10901b0690e893000021f2200ea10f01a03f0d392f00021921880501024f01281d92a1af23e25b1ae2651d21d427e1d68201d926717901425a05604c01192d,
0x23182522893a0570d393b21720a0b70230010ab93c00005600f00e05504f2182190a60b780f27a93b00082120014193a00012e12c12f07582500093604f81423e81d8051d32651d225b1ae1b02761fa00f00e0552670470431d92911da1dc1dd17d93712d09108a14128a93800007807a14110428a08893700005581d80501001125a04c9342232241fb18b04705705910f21e22082425e2aa8130d38230210eb93600081d1b82831b91ba0790751bb13582400080501025a04c01181d24f012,
0x1cc27c1cb2880ef1ea06613a18722520c04a94100081d80527416682600093c23e81d8051d32651d225b1ae1b02761fa21521400f00e93605504f04c0568149380cc82593d05720a0d302502393e0a50ab0050020a981193f00005700f00e0552198110a993b93e00023e81d8051d32651d225b1ae1b02761fa00f00e29120782124714121821922907b07e0b413a93a12d80d09893d00023e81d8051d32651d225b1ae1b02761fa21521400f00e93605504f25a24f04c0568149380cc026028,
0x10905606623424300882a0002631cb1cc27482900026f21d80581e8260ef1f51f694800024f2310268280000470430ac0af0ae00482700093605504f81d8059422232241fb10918b04705706806a94401325e25a04c05982410f22094500005504f1091c528405704780500f00e2aa1c226194311423821521623d80721794400004c0590d310f0212200f19430001d380500e93605581d23e25b2651ae1d21b02761fa94193f01201324f94200081d80511418e21f2221a6247078074263826,
0x23e94d93605504f81d80516127b1a50c321f26704710918b1141d92070c410d04c1da2470650e509418702113a0752a807094e00005504f81d80500e00f94521d21e94c2241fb10918b10f0571c506806a05928425a2580132aa0171c20fb2618292382462160a021728209d0b117405394d00094521d93605504f81d80524782994b03e05682a25a01394c00080581d82921e21d00e8149480fb21f05d10994b0002192181b121e21d80500e05504f1b01ae25b8270cc0170fb05e05d10a,
0xcc05595524722122210d05910f2200e30e402895600080581d04f82b93694d23e26c94e1eb1ed1ef1f08201d92670cc1c226103e2150552190b70b105794f9530159550001c42a71c51c61c782b00080581d82921921823e26c1eb1ed1ef1f08201d92670cc03e0b494f81695222122210d9530009510fc9500169520002202250f00e402895100021903e2152148220fc80f0b702628f0a995000021921823e26c1eb1ed1ef1f003e21524f1790160288218281a00fd28622522180f82294f,
0x95d0470570c30cc03e1eb1c282c26c2610a40b721695e00080581d82921e21d95c03e94881621f0fb10905d95d00021e21d0c30c482c0310ce0fb04605e05d10a95c00080581d82921e04c05694821f10918b10f05910d06518707508408510195b00001401524f82d0000290280fc82c00081d04f82b94d93605580523e94e21526c1eb1ed1ef1f08201d92670cc1c226195623803c05723782995722122210d95800095182295700093604f80581d94d23e26c94e1eb1ed1ef1f08201d9267,
0x1182d21421525b26527814d1ae1d20571b02072472180b325c1ff1b31b496400081d80504f05593694d95f2232241fb10918b04705706896201325e25a04c05982410f22096300081d82b8050c30cc03e1c226182e21721924696121d9620000c303e80581d82b0cc1c226182e21718b23d2152652381d204c0591d410f27e2201d61a60e407607502113f2941739610000b70b121682e00080595e01201324f95f00080582d81d04f82b94d93605595821d21e1ee2471ed21821982995b25a,
0x83324721882996b14e05d0280f696d00022122210d83300080582d01121421514d01024f81d21882914e0b302825c2301b30011b429e1b51b696a03f03c14f01c0e80a90de1e726a1e61e596b00021524f80582d21421814e02823081d8291a529120709429618314207f13312a08e96a00080501024f01182d96381d23e21d21e24721882982f8308318228320579690008050110100ac0af2160042318320000d70e00438310000510580e083000021e21d01c0260fb0f605d82f0001d3805,
0x80596382d96d0cd2671d91da0470d100f96e21d21e2472182198290d082c0460b421697005883004b15002c02b0fb0f505e06610897100021921804780581d8290d00460b42161b121e21d00f04394b83403c03b0e015010f02c21f0fb0ee05d9700008058271b025b1ae8340001d380500f96d82d9630cd0470d104381d23e21425b26527814a1ae1d28331b02912472762188291fa0ba0d082c20e27c8012881411ea09113a96e00080582d96381d01001124f96921421527896419f14d057,
0x21e2472182198290d082c0460b42168359750588229749770000160330fc83500021e21d83115002c02b0fb0f505d21f0ee97500081d8058290d027c2881ea13a2180cd0430478272149720ba16f26a28207728c97400097181d80596382d96d0cd2671d91da0470d104323e8200e22142152651d622014a27e1d41d29722472072780580160330b925000597300080526581d1d627e1d41d221414a19f0cd2671d91da0d12188290940ba0d027c1e982c13a0702a813829306480e97200081d,
0x2aa04d0d70200d383800001025a0112242231fb05105810b05f83701400e23222c0ea02f0232142158230e50b91f22172750a71f126d97d00005110b0588300d701b01c0490f510e06c83700080501025a01122421821983601400e22c0ea21421501b01a0302310e80a70680082452980b30470570502a197b0009790470570d78360002192182242231fb05105883010b0d701b01c05f0490f515f06c97900080597701201324f97800080582d96381d96d0cd2670471d90d11da97197321d,
0x98500002802a21283a00024e0180220da04b18908308d10298300081d10b80521821983901401500e22c2140ba0b300425224503002429822f98200080581d82918a0cd0d027c0462881e910e1ea06c13a13808a83900097822422396381d80501001125a8381fb05110b05f06883701400e22c21497f97d21d21e2440010c205e10e05a0540bb98000096397880501101025a8381fb05805181d22322410b05f83700e01422c2142150b921882997b15c21d05e20110e1a704997f000047057,
0xea1d21d51d498e00005a0540bb0b200583d0000b921722310b1fb22410e15002f2120ea02021d05e0d915b04b83c0009639782232249801fb05181d10b06898205f05818a8050cd0d12671d91dc1dd83b98898a0310251032130fe09202d0730d004604b13798b00098901602d23298a00027883022c83a98900005f2671d91dc1dd05805122400f27883028283a98703102521398800025a98504923f98321d98700008608214707508517283b00025a0492320180220da04b0b800c00922f,
0x2830be1b625c29e1b31b49950001991a20a184000010b1b71b81b910e06c83f00c15021600d09f1a213617580607227999300014d0b809f04b13617513508109014583f00026909c1e319799100021821900b0081a00a702183e00097822396381d80598098e0470500cd0cc01401500e02022c25a0c326504d0591d20d41d402902727e1d50e91d605f17917a1a707f98f00098097822422396381d8051fb05105810b06898298b01401500e22c23225a2142152650b928283d83c02d02e0c4,
0x11f22099b00081d11518822019908a08713b12207508513199a0001b781d18b10f82422099900080501198f01325a01297822422396381d1fb05105810b06899600e22c2142150b921784123283d01f15099800021780500e22c2142180b300425224501a03029822f84100097822381d1fb05110b06805818a80501198f25e1b71b81b91ba1bb01325a01222496383028201b01c01d2520f71e483e23201e1a099124499521d99399600081d1b71b81b91ba1bb80505a0540b800c84022006c,
0x81d84283318b10d06780582984306204f0c82700df8340462761b112712b1fa08213e9a000004c05618710808408506d18184300081d80596397822322498f01201325a99b1fb99805110b06899d23201f01e0d10d200e05422c2140b883d84200080521821999c00e22c2140ba0b300425224503002429822f99d00080581d82910b18a83b0d027c05404b2881e910e1241221ea06c08c13a99c00081d80598f25e1b71b81b91ba1bb01325a97822422396305705004d05999905199a06a116,
0x8506d17c9a700005581d10d22584206284483304f8050110102182199a301400e22c21523126a9a58450431e51a71e61fc1e79a600021521921880501101003e8220b424b0b780f2989a50008050100c804c0560c70b401a0041a184500080581d82905510d22584206284410f18b83304f2709a20430531a712712b22908a13a9a300081d84205583318b10d0678058298432182250628440110100e18220c883225b1ae1b01b11132679a01d91dd1dc9a200001b01c0f5844000055218827,
0x81d8058472422602688491be1de1bd1e017b1e11e29ae00010810706b84900081d05583304f80501101084210d22506706210f8449a62489ab9a901400e22c2150020012310058478060560c884800005510d22584410f83304f80501101004305316a01a0f284723121500d22b8320178220d59ab00021700500a0b184700084481d10f18b80501084616a01a0f216904c24a21700500a2498060170c89a900081d8052671d91dc1dd9a724a21700500a0b00b104684600004c056187108,
0x3e07112c9b600022907e1429b500021f8332250670621a722913a9b314218207a07707810601b0260d69b400022921983307b07e20013912a01b06b84324c2430089b300080581d82921821f8330110109b118a1a015810b25c06b1b310e1b403e05629e2911b682c8010db14227c1ea2889b200080581d8298330102250670629b001b01c0fc0fb02606d0dc04c0561089b100021921f8050110109af23124a19e21605606b1599b000080581d82921f8330110102031a79ae0560460df9af,
0x7e14284b00021681d82b80501101022506229a1a711500523101b01c0d60d80f41c205306d05d26118c11022a8220b79ba00083321f2402168050110109b810b06b10e03e0562911122481b10051b023123301b25b0ca1ae9b900021680501101022506706229a00523101b01c0f40f206d1df84a03e05623324c0020032439b800021f80584981e1de26823c24300284a00084821f81d05583304f8050110108422188299b20439b418a15825c1b31b429e1b69b51a713006308910e142143,
0x80501401000e22c21f81d8330119be24084e10b06b10e03e0560c80ca01b84f00021522506706229a00500123123001c0200f284e00080500e01481d83301021982984d10b06b10e25103e0560300ca9be00080501022c2150112250670fc01c2319a50c804c05684984d00084821f81d05583304f8428059b624025c1b31b429e1b69b90439ba18a84b1a713006308910e14214303e07112c84c00007c]
private def mask3 : Nat := 0xfeffb630ae4c41fe9183021e806da140836fe81fffea7c1c31fffa7ca32ce0002cbffff80000120100998ee202e3820e013000050000000500210000000001b50000012080310005019501f000a001358004100000000000000000000000000500000005800501b5803581b40131803580000c0dff166000000000000000000000000000000000000000000000000000000000000000080019f7a1bb014f18412806a00900040000880b0aa00000008cf8300e06180000680000806000000000000f070030000800000000000000000000000000000000000000000000000000000000000000000000000000a04214a038e3480008234b01d6ff0040c5ff417fb510102610099000ab50d477ddf00017d9bf5fdbd000290000489000002d89015c9240002c880050004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ec08024860661800000000000000000000000000000a73bdbfeffb4004618f8f58022a07b9dd73f83ff73e4ff7bc70e95ff84404ac00e8400
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
private theorem batch3 : Consequence (([] : List Cl) ++ out0 ++ out1 ++ out2 ++ out3) :=
  extend out3 mask3 369 ws3 batch2 (by decide +kernel)


private def out4 : List Cl := [
(0x10000000500000000,0x8800000000000000000000000000000),
(0x900400000004,128),
(0xc400000,0x4004),
(0xc200000,0x4002),
(0x80080,0x1400000001050004),
(0x40000000c0,0x800800000000),
(0x12001000000000000,0x8000100000000000c000),
(0x980488008004,0x4000),
(0x200000000000084,0x2000000000000000),
(0x100199419e000000,0x400000000010000),
(0x29a021090800000000,0x40000000000000000),
(0x244204020000,0x2000000),
(0x2400ac0000,0x800000000000),
(0x40181104000c0000,0x4000000),
(0x6008000000080000,0x80400000),
(0x200020000c000000,0x81080004),
(0x902480840000,0x1000000000000000),
(0x6291b02510460000,0x80000082),
(0x4210902480040000,0x800000),
(0x120009025008c0080,0x20001400000000000000),
(0x120009025000c0084,0x20001400000000000000),
(0x82040000,0x4040),
(0x200a000000080000,0x80800000),
(0x18000000180000,0x10800000000000000000),
(0x1000110400000000,0x410000000000000),
(0x1100900400000000,0x220000080080),
(0x160192029000c00a0,0x100000200000),
(0x4011000100000000,0x140000000000),
(0x48000c0,0x200000),
(0x3100000031001000,0x8000),
(0xc080840,0x120000040000),
(0x10013041000000000000,0x80000000000000000000),
(0x4000002,0x1010000),
(0x8080000,0x960000000000),
(0x600040c080000,0x920000000000),
(0x401800080000,0x10200000),
(0x10000000500000000,0x20000000000),
(0x6000802400080880,0x1000000000040000),
(0x40000900400000000,0x44000000000000000000),
(0x480000004e00000,0x200000000000000),
(0x80000000008280000,0x50000000000000000000),
(0x600888300c0800c0,0x40000),
(0x4800000000000e0,0x200000000000000),
(0x8080000083800000000,0x10000000000000000000),
(0xa14081000000000000,0x80000200000000000000),
(0x1000040a100000000,0x20000000000000082),
(0x1408100000000,0x1000000000000000),
(0x10052005c09100000040,0x4000000000004000),
(0x40018a050c088000,0x100000000000),
(0x18a010c080000,0x4000508000000000),
(0x2001801124002000,0x100000000000000),
(0x10001001100000000,0x200000000000000000000000000000000),
(0x12000800500000000,0x40000),
(0x16000b00504080000,0x40000000001000000080),
(0x16000b00704080000,0x8000000004),
(0x4280920600000004,0),
(0x16000b00500080000,0x8004000080),
(0x16000800500080000,0x88000000000),
(0x96000909700080000,132),
(0x28000000080,0x1000000000000000),
(0x7001828500040000,0x80008000000),
(0x10000801100000000,0x30800000000000000000),
(0x110400040000,0x2200000),
(0x60018205020c0000,0x8000080000800000),
(0x16000900504080000,0x80000000004),
(0x928400000004,0),
(0x16000901500080000,0x80000000080)]
private def ws4 : List Nat := [
0x5819224d1912180ac1ec00a24e0440af0ab0038490001521e800d84800024f1110621db17e25e2460110101d11d22570fb26901d0e320625126b11725d19321819219184700024f05125e04924601101026826e1d527201400e1e227503a8451fc21927419417d19523f19727118f12c05f08211214614703706c16584600024601401000e1e21ce24f25e1d11d225784417d15b21919419523f19727118f05f11220e0370300c58450000110101db05e0fb18f01d1e82211c01b51b71b6844,
0x84c00e1e284e1e923c01f0020010af2480520c70ca01c84f00024601024f1d11d22570b20fb03705201d0c784e00024f23f19619722c80100024f1110621db10c17e24621a19819919a0120108471e923c02001f84a0370521171a70581a684b22a01c1ec0ca21d1a484c0002460102060c80091a41f320521d09c01725d12524d0a384b00024f1111db17e25e25924601101026d84801c01d18b8492510df1a321c25b0a422912808207c08314b84a00018b26d24f1111db10c2461170ca193,
0x18607407107210785500024621a80119519421924f19819919a0120101111db06211384f04d8021e923c02001f85300e1e20020010af85400024f1111db17e25e25924601185101c01d18b8522510df1a321c25b0a422912808207c08314b85300024f1111db80223c10c2461170ca19305819224d1912180aa00a24e0af8520001111db80223c26d25e2460110101e81ce00d1e125d0b20a825100c0df18b01701b0f58510001d11d20b280200024f1111db24621a80119519421901225e010,
0x1d12460110101db1d706205e26a25c01400e1e21cd1ce2220b80b10051fe23b1e502125a0ea0c81bb1b91ba85800024624f2571d101011117e1db06205e26a85601400e1e21cd0b80b100421918b19401b0301950f61be23f19619706818385700025e1d21d12460110100e10e225125a25d1cd1ce1890b80b11e50682311ff85600024601101026824f04905125e84601221a19819919a19b19c8011951942198541d522c1fc1d125780215b0371db1140aa0fb19321801d19219127304d,
0x101db05e23c26a25c80301400e1e21cd8040b00210430da8600002460110101111db06205e23c11326a80385e01400e1e20020018042470210c80f202985f00025e2460110100e10e225185b0230f202980425d00a00d1e585e0001ce0011e58040001cf0051e88030001e725a0091e485b00085524601101026824f1d11d225785785818a85901400e1e21cd1ce0b815d0b10050680601ff23b1e50210290ea20d1d485a0000541d101101022625c0d72201b01b126126a2091d400b0bc859,
0x1d21d101101085622a01d0b80f30fb0680261fd1ff1cf0061e586500085524601101026824f86204704c03a25e1111db05e11326a18f04d86323c26d1e81ce00d25d1e125100e0d786400025024601101024f2571dd8021051cf1dc1e886300085524601101026824f85a85f05486010f86101400e1e91e21cd1ce2222090b71d022a26511215406a05c06802f0e91d31bb20415c1ba8040431b90210c686200005401101022625c0d72201b01b126126a2091d41d61cf1f8861000054246011,
0xa517f86b0008641d81d585524601126824f1d11d286717d10f11d15b18a0660601cf2191121ff19422319523f19727186917c05003686823286a00007d08717b0ff1bc1bd86900024624f2571d101101025a8661e585600622a0b886800024624f2571d21d18641d81d58550110102681db06205e86686525c22a01d0b80f30fb0680261fd1ff1cf0061e58670001d124601101001400e0fb1e201d1cd1ce2220b80b18031fe23b1e502125a0ea0c81bb1b91ba86600005e0621db24624f257,
0x23c80301d0f21bd8050f386f0680540d720922003f1b026f1801b21bc1b32231761ff0a587100001101001400e2741e280500005e1db0622460100111d81d51fc23c80301d0f21b41bd01c0051cf24f0f306886b02386c86e2510d720903f26f2701801bc03422317f1ff0a586f0000ac1ec0ca00a0181e502620e86d03f0560d886e00018024e1df17686d0001cd00280415302625120e0ca01886c0001d81d51fc00524601001180324f20b1880261e480400a0ac0b80360062701801ff034,
0x80316a01d87800024601124f1d11d20be1ff21922319419523f19727112c8690821468770002461db06205e1181190581142510d70d601400e0210ea8760008641d81d585524601126824f86a1fc21919419523f19787117d10f11d27106606011287400587380605405016917c08787500024f17d1d824623e1d41c503603917c0b98691cd2231f987400001101080300501c01d8060d91c305603900e0c987300003f03c1f48060008641d81d586a1fc1cf85524601101026824f1db06205e,
0x24f80880712817108f08713d8810000b215400d80800020e18080787f0001d71db0501f411005687e0001d71db0a513f13d08880700024601101024f17e11387b00e1e200280420e0210681be18587c00024f17e2460e222a01c18b87a06818919009e87b00024f20e00200c0a40b01800360561ec87a0002680621d71db24687801285501124f2578660fb01d25c85687900085524601101026824f8641d51d887504703a87617d11d06806011204d8771fc21919419523f19727112c874083,
0x1024f1d125780215b0b11d51cd1111e20aa05000e0390e425c01d88600024687821a80119519421924f19819919a19b19c0128550110102681db1d706288304704c8841fc23c1e91d502001f17e11304d85387f88100e0682511850ca1be01b8850001d18020b104d1cd1100aa0368840001d724687821a8011951942198791fc8821d58830008782460100128791e901f0201db23c1d721a80119519421924f19819919a19b19c85501126887c05488105087e11022a0560e38820001d71db,
0x7910888d00024f24687821a80119519421988588680911188a04c88c0001d51d81fc80900088688524687821a80119519421985526824f1118891d41d606a1f81121cd0500b088a00088524f1110548782460100128861e901f18a17d21a80119519421919819919a19b19c8550112688871d388801c01d0ee20d26700e00d16420906805611288900005424601101025c00e1e20ee1cd01b0b00da0438880001fc20405a0a313f13d14807e88700088524687821a801195194219012855011,
0x5404c05124601101025c01400e1e21cd0b00432520da1ca02189000088e88c1d924f1bf04c10f05b0540511da2460110102681cf21920919419519680111d21a06826111201400e0501e21cd0b626588f00088c1bf05124f1d917d1da2460110101d125718a88d80215b0b10501d61cd0aa03917f11008308d08f1d31030bc0280292661e20e401988e00024624f25788c1d91bf04c10f05b05405117d0110102681cf21920919419523f19680119711d21a06826011201403f18207707a,
0xc725a02b0ce89700024f17e05e1d71db80c24b0f40fa02a0682241808960000c90c702a80c00026824f24601001188c1d91da1bf17d05104c05410f05b06388e88f89101221a1e919819902001f19b18a19c80a0500b01cd1e200e0e216422a01d0680601f40562671d622c80b07c08309b1371340bd09f89400013913a07308a13380b00011206816400e1e21cd1ce0b71541d080a00088f88e88c1d924f1bf04c10f05b0540511da24601126889022a01c26a1d406a0e911200e8060d7891,
0x372510d324c25b02c1e20011521fe23b89e0001cf05104924624f2572680621d91d71db89489a01400e0fb89c03780d0c425a89d00024689b02702c0ce89c00001401500e1e21cf1d28031e81fe00423b18b1f30b50250442510c689b00024f05117e04925924625726805e0621d91d71db89426989803780d1a325a21c0c41f325809d11717c03c89a0000cd0cb03c80d00024f17e24625705e1d91d71db89724c0f40fb0fa02a0682241808980001d91d71db24f2092518960fb24b0c40c9,
0x8030e11e81fe2512302568a300024624f2571d21d11d91d71db8940490518a114f80225a0520cd80d22701201322f1e30de1b801e03022b8a200005104924624f2571d126805e0621d91d71db8941cf89e89d01201321a0fb19819919b19c89f0370521171931928a022a01e0271ec0cd1e52182271c119122f1291671b807213d8a10001cf1e80c70041910ad2188a000024f1db1d71d906224625789e1cf17e89c24b2692092510c40c90c725a02b0ce89f0001d21d124600f01625f0fb0c4,
0x24f2571d11d91d71138a700f01625f1e20d10c41cd0390b80d300403018b8a800024f1db11317e89426806205e8a280e1d12468a58a403905600e0c22560c71cd22a0b88a70002460152490d180e00024f17e1cf8a22462571d12680621d91d71db8948a401400e1e21cd0b800400518b1fe03023b0d31e525a8a50001cf24624f2571d126805e1d91d71db8940cc0d10cf22025a2271b01e522f1b21b81b313d1c81788a322a22d0b808308109a1358a40001cf1d12680621d91d71db24f246,
0x1e525a8b000024601224f2571d21d91d70cf22722f1b822b17801e08918d1900688af0008a224624f2571d11d91d71db8948ad14f8020b125a1cd80d0aa0340361108ae00024f8941db1d71d926806205e2462578a28ac8a88ab8ad00080e24600f01625f1e20d10c421f1ac1ad1ae0e90e80258ac0000541cf80e1d22098aa1540500561108ab0001cf80e24680f25c8031e801400e0301fe0041e20e923b1e62221bb25a1ba0c41b98aa00002c02b0f480f0008941db26806205e8a280e246,
0xc41cd21f1ac0b81ad0052281ae1fe1af22e17214312d0898b50000541cf2460131d22098b31540560501108b40001cf2460120fb01301e01a25c8031e81e20301fe00422223b1e602125a0ea0c41bb1b91ba8b300024601301224f2571d11d91d71db1138b100f25f1e20d10c41cd0390b80d300403018b8b200024f1db11324621a1980131d105e8b00560391171931928a022a0b81ec1cd8b100024f17e1cf2460130122571d10621d91d71db8af00e1e21cd0b800400518b1fe03023b0d3,
0x823b18b0a803081200024624f25781101380217e8b88108bb0001d91d71db0d30ce25a8110001cf01e0301e818b00481000024601201324f2571db1d71d90fb24b1e21cd8021cf0622692092510c425a8040ce1e51fe01e23b0a78b800024f17e24625718f0cb1631dd25a13d0d380f0302241281240838b700024624f2571d21d11d91d71db8948a28ae0120fb8b50b11e31cd01a1e08b600024f26805e2468ae21a19819919b19c0130128a22571d10621d91d71db8948b28b400f25f1e2,
0xb30448c20001db23c05e0621d98bf81302f80f0f48030318c10000d30ce0230280290f58130001db23c0051cf05e0621d91d724f24620b81101480f2690a61511cd2511ec8bf00026805e0621d91d789424f2461d22578bd1d523418718e25501201415e0ef22003a03c0681b026f1ff1b219e21b0931b319d1738be00024624f25726805e0621d91d71db8948b604704c03a17e11304d8028b70120130fb24b1e281101e81225f8108bb8af8bd0001cd8021cf1d21d12460c42510b50011fe,
0x58c380e8c680380f8c705487e15480712817116808f07313f8c80001db1d71d91cf23c0058c62461138c58060390cc0c200e8c700080e24600f0168ac1e202d1cd0c40b72518c60001db80e23c0051cf1d980380f0d38c48130230340f20278041e50ac00a8c50000d31db23c1d91d724620b81125a0140341e48040cc00a2568c40001db8be23c00526805e1d91d789424f24604905110c17e8c28c10378061170cb0c205800e0170f38c30001cf24600f01620b02d02e0c418b2510031f5,
0x26805e0621d91d789424f04905110c17e8150370528cb8cf24914f0c400a1f114d03c0171630f20248d000005203724f2468cc8ce0c78cd00e8cf00022a8061ec16300202a1e38ce00024f17e0c726c1630cb0240170f28cd00001880f0c78cc00024620b18880d01403c1170c20580170f38cb0001db23c05e0621d926d81481301802f80f0f40311e10020010af8150001db23c26d05e1d91d724f24620b81101480f1e72240311800fa0688140001db8be23c26805e0621d91d789424f1cf,
0x5e8940d102d88125c80f8d70000541db8be23c26805e0621d91d789424f24620b8ac01488125c80f8d60008941db26806205e8d080e8c88be23c1d91d724f2461138d30560398d48d28cc00e8ce0c78d500024620b18801403c0cc8d400024f1db11317e89426806205e80e8be23c2468150348d18d201400e1e20c41ce00102d0231e50f20298d300080e0cc14e0d11cd02d02314c2560f200d00a0171e58d20001db11380e23c1d91d724620b8ac0148c40d180f85b8d10008c81db8be23c,
0x3a11304d8dc01220b0208138dd00024f17e05e0621d91db16381402f8138dc0001db8be23c26805e1d91d789424f2468d901221a20b19802001f0d381687e1130560391ec0c41172181931911928db0001d00051e38160001db8be23c26805e0621d789424f2468c88d080e8d50548d887e0501d022a0090b01101cd24705614c0e300f8d90008d50548d08c81db8be23c26806289424f2468d68d701400e1e01cd1ce0020010b00b704322a1092470c40c60238d80008d60541db8be23c268,
0x8130d30230f20db0270431e511000a0340ac8e300005124f2461e901601425c0cf18919002602a0431e417b09a2338e200089426824f8de11206a11104c10f05c05106811d05a80e2461d125780215d1cd8e006326301400e1e28e10001d11110518df1d31f90bc0088e00008ab8ac8df00089426824f1db1d71d90628be23c8dd1d580918e1cf00509513d13607e07d09312704c05487e0b312804307806c15f10e06616101802002f0fc8de0008be2680621d91d71db89424f2468db04704c,
0xf281802913d08d08308f1038eb0008871de8ea0000510d125c02d8e90008948de24f11126811206805111d05a06a04c10f05c80e8e18e20542461cf8e50638e60d302d0231540f21d00290b71511e51cd2641e200e19009a1be1398e800007707d17381800024601802f8171ca0f41bb0291ba1640c40141b91e22228e60001cf11104c10f11205c05180e0542468e31d38170d302d0231540f20e81d002900e0b71e52440061f98e500001802f0e98170001cf80e2040058c60b71511cd80f,
0xcf01401500e1e21cd2220b10b822a0050e003f0560c21b91ba1bb8ee1d615e0e605b8ef00017f18c08d08308f0290321038ee0008de24f11104c10f05405117d89426811206a05c06811d05a80e8e18e28e88ec0638e60d315002d0230f28180db0290430b017c1cd00c1d30bc1de17317407c8ed0008e88948de24f11126811206805111d05a06a04c10f05c80e8e18e205417d2468eb1d38170d315002d0230f20e802900e18919024400c09f1f90bc1710070a01e58ec0008ea18a02d023,
0x17d2461d125718a0cf00e1e21cd0b10b815d22a0050680e00568ee1d41d606418e09480b16c07c0911428f700024601301211206881a1e902001f0d38f60002460130120540511d11d280215d1cf1cd1e200e00f15425c01e81a0008de24f11104c0518942468ed0508ef8f301401500e1e21cd0b00b622a0052650b90c70398f40008940510508de04c8ef8f024f2460cc8e980622a8f30002041100050561f48f200005a06011d8190002460cf0140151e98f000024f10f17d2461d125718a,
0x16018e1871da1d824f17d2688f91128fa8fb8198d402d0238fc1c503617c07707d0870ff8fd0001d823e09513d13607d8fc0001d518e18724f24603705223211623e19300509519217f04d8061ec0c22181918fb00024f8de2688948f88f91121da1d81d524625725523403c0360141160c20cc2588fa0001d506605f10f15e03a8f90008de89426824f24611105104c0548f401201321a19819919a19b19c8f60508f71e901f0d100e1e20c41cd0390b00b60b90058f800024f11105081910f,
0x16217e07f0700210fe90400024624f8fe04a25903d9010cb1a321c26805e0621db1d223c00281b0510cc01401500e1e290300017e1131630551f104217b16207f07007e0240210fe81b0008fe03d26805e18f1d71db24f04a25924601001126a2431a321c8ff90017c1101dd0551f190100005303d04205025216390000024624f8fe04a2592431a321c03d26805e18f1db05325b1d01df1e81801ce0681e100e0170f38ff0002468948de8f81d51d81608fd01201f2348fe0008948de8f81d5,
0x24690521a80119501301224f8fe1db26806281c1d91d704a2590530111940dd2092191a31ce21c1e20170fb2570ae04210990703604d0e31ec22a90800024f2680628fe24604a2590539050131db81c0110dd1a321c21a8011951942190121d71d92091ce1e20170fb2570ae04217b02020d00e25b87f80706812417107b0a217a90700004605510981c00026805e0621d91d71db24f8fe04a25905303d2469010cb1a321c90325b90481b04c0500ae8f290500018f2571dd17c04205017b,
0x1d704a2570fb90b1100dc04d0270e090c00090a24f26805e8fe03d24690521a19919b19c0621d71db22704203605022f17b17e2541b807013d23806b90b00090824690501301224f8fe1db26806281c1d91d704a25905390923c20b0200ce87f1a306821c1f225b1f11ce8070421e212417b00e00f24b07b17117a0a290a00090824f26805e8fe03d24690521a19919b19c0130120621d91d71db04a2590531d225725b0fb21c24b1a31e20cd1ce2270420b422f17b1b809613d238132074909,
0x24f8fe04a25905303d2682461db1d71d906205e81c90e1d591115e1870120131cf2342091f225700f23c1e20019120001d51182460100110dd2091a31ce1cf21c1f880905800b1191f30519110001d524690f15e1870121cf2341f202021c0ce1a39100002460100110dd2091a31cf21c80925b1d290f00024f8fe1db26806281c1d91d705324690501290890a90c23c20b02081690d1101f404d90e00081c04203610904d1ec1f51ce90d00090a24690501301224f8fe1db26806281c1d9,
0x1091224f8fe04a2590532689131a321c25b1d01d281d91602001f01221a8011951942190ae0420db01b0212441e201791781c10a20906881e00d22515700c91900015515600c81e00024f8fe03d19919a05326805a06025311917e0519170008fe04a05324624f2592689131a321c25b1d201101091203d9151cf0ae0422520d40210d705117e16318b05f0a41809160000532092422620519150001e91e702681d00024601101004a05303d2430dd21a05581c19911305a06019a051119913,
0x4681c91792100005303d9151ce8210d705103705211304d0e31ec22a92000001400e1e282100024601101091224f8fe04a2590532689191d406a18010d06491a82091d01221a1e98010201950df1941a321921c0ae04291710a91e00024601101004a05303d2431a321c25b1d01df81f1691ce0a00bb91d00013e13c08582000005303d2091e805526201c01d0d905181f00026891906a1d624601101091224f8fe04a2590531d11d225b0be21c1cf1a320924304621a91710a91a000246011,
0x25b1d22681ce1cf8211870ae0cc05a04205110a81b05f9270008fe04a03d26824f24601001191e9231d41d606a82321a19980119a1952361181940370362191190651f81fd1cd1d20b092600005303d2468222091ce1cf8211580d703782300005226282200091e24601101091224f8fe04a2590532689131a321c92001221a8011951942199212091ce8211e20179220ae04205091717b17e1f390d07f0a122a09c1069230001ce1d125700b0bc1f31d304c0500fb10b10e0639220008fe24f,
0x21c91205326892000f0160c21e20390361ce1101f21d304681c82405a0e792c00024624f8fe04a25992603d0cb1a321c9120532689291d41d606a1871cf1f204605510a0608240e70f000e92b0000290220d58240008fe04a05324624f25992603d0cb1a321c25b1d22689280150cc05117e1130551f21f31cf0a418718005a05f81b9290008fe04a05324624f25992603d0cb1a321c25b1d09129271f291505500f0161131e205104c1cd0b79280008fe04a05324624f25992603d0cb1a321c,
0x24b05a0dd1a321c25b1d01d281d0ae02001f0420db10a02406881e00d23522500c93000024f8fe03d24692e21a19919a19b19c01301292604a2590531f221c1a30ce0201e90cd1d20420b491717b09623816b06f92f00092691224f8fe04a25905303d2460cb1a321c92b92d1d41d61871cf1f205604682282400f0e792e00092b24624f8fe04a25992603d0cb1a321c05392c0150cc05103705217e1130c21f21f304d00f1ce0a11ec22a09c16d92d00092b24624f8fe04a25992603d0cb1a3,
0x9269331d61871cf26806a24692e21a8fe24f92f04691710a93400024692e21a01301292691224f8fe04a2590532689219309321ce1cf1e218700f05a0dd1a301721c9220ae1e990d0201d01e393300024692e21a92101301291224f8fe04a2590531f220921c00f1a31e20019310dc25701f02e0de0ee04c1d310e20410b06393200093024692e21a9210138fe05324f04203691710990d04d22a0c793100024692e21a92101301292691224f8fe04a25905326892f1ce1cf8211e218700f,
0x6a05517f23e0959390001d51871cf1d82460cb15e1a305f21c1f225b0460551d282410a0610f001500e8210e71cd0021d40c19380009351da1d81d524f8fe04a25905326824601001190f05593601221a80122c1951942198091d22571fd06a17f0fb07407207101d10793700005304a1da90f05504624601101003d2432622521a305121c0d925b01d1d01d21e88091cf9360008fe04a03d26824f24692692e01221a19919a9331d41d606a2361189340370361190650e60f100e0200cf935,
0x10493e00024f2462688fe04a2599129351d51d81da93993b18793c01201323425702001f0f106a06906623e0f00058210bf1cd8250001871cf04a05303d2460cb1a321c1f205604682282400f0c20e70361d411093c0009399351da1d524f8fe04a25905303d26824601193a05282221a19980119a1951191940682191fd8091d293b0002460110101da1d52099111cf05f8091fd1d293a0009351da1d81d591224f8fe04a25905303d26824693718718e93801221a23419925702019a161910,
0x9430002460110101d71d923c20326d05e1e826a82600024601182524f80221919419523f19619793e17d11111204f94005f06826a11d8630451451c717514a01b08f0830ff12307d94100024f24680221919419519623f19793e11104f1d118a1122571d201082593f01c26a20f05d00311c11a1f006504411d94000024f17d2462191941951960110108258038ee0381161d311c11a0f806393f00024624f2571d28251d71d911c25121621518422704f11501405922f17e0fa1b808908401d,
0x94a0001cf0110101e80eb0041a41fb21d94900024f24611a0f806522a1fa0c01cd94800024601082524f9461d125780294121920719419523f19619793e11118a04f0280dc94700024f9451d723c82625100d1ce1cf0aa94600024601182524f17d11111204f1ed21919419523f19619794421225111a17c94311605807708707d05f11d1450ff0451c701b1759450002460110101d305d11626a24180394400024f2468251ed21919419519601101011a17c06307708707d2020ff00401b20f,
0x25117c11011c11607708707d0480590ff10f11d01b05b0451751451c795000024f94d11104f11217d94b9472460110101d180218a21919419519694e1d305d11626a0348038ee94f0001d118a24f17d24601182517c11011c1dd08707d0480ff10f01b0221ca94e00094b24601101082524f1d71d925194c23c20305e26a8031ee1ea00294d00094b24f24680221919419523f19619793e94c00024601082524f1d41db1c51121a506a06794a20a9491d01ee94b00001022a01c1fa0ed21d1a4,
0x141d795094b01101024f1d225780221521919419523f19619711c18422722f1b813d82717905e06826a17786380308921417e17504804301b0da95400008d08e1308270001d91d795094b24601101095123c82620326d1ce1cf05e88126a1e71e101895200024f2591d91d795094b2460110108251d225780225b21921c1941a31950d623f19622019711c1b01842271b124522f26a1301b813d08608e10595100094b24601182524f94794d17d11111204f94f1ed21919419523f196197944,
0x8038ee95a00094b95024f95517d80295824621919419523f1971960111d21cf1541d118a25711201094e22722f1b813d82708317910205f0680290f40f303095900024f24621919419523f1971960111d21cf15425701082525925b21c1a30d624522012f1b01b11b226a1b38031e822100482913f17622408808501a01482123723a16695800008f0831008290000f70f806382800095094b2460110108251d71d995423c20305e26a8038811ee1d00021e71e10189550009522468251d9216,
0x20205d95f00026a1e81e71ce1e10180df0db01701b0f482a00024f2592460110108251cf21919419523f19795c1d305d26a1e81d025b15421c8171a31e90d624501422012f2241b013f1b28291b395d00024601101024f95b1b105f05c1b02032029432200040430d420f01b95c00024f24621919419523f1971cf25901101082526a1e81d025b21c1a30d624522012f1b01b21b382913f13d08895b00024f95511217d95094b2460110101d180218a2191941951969589591d305d11626a034,
0x1e11ea0180340db17f01b08f08308d0f410301796400095a24f9551129502460110101cf96205f05d05c2021d000415496096300024f24621919419523f1971961cf94b95095517d11111295a95f01101082526a8031e81d01549611d311603403317f8ee21411d08318a0651de1449620002460110101cf26a1e80042211d080321919419519620996006811d0c103324a1cd0068211e50f301a0290f90c81b71b51b696100020c20f02f96000024601101082595d1ee1ed1d004382a05f05c,
0x1ee21919419523f1971961db93e96b00024601101082524f94b96501221a21e2161988011d91bf1a819517d1121a91aa1941ab2191ee8021d01e91ed02001f04f0430db18a01b96817113182c07c09808007d10382d1d30ee0172670480340ab0b31ce96a00013d13808606313b82d00008f08b13f17008a0a41491c296800013213107c82c00020220006382b00094b82524f95095517d11111295a95f9631ee1ed1d004396405f05c20205d9650008251ee1d024601101024f26a1e81e71ce,
0x450ff1b01f012101b22000882915682497100096b8251d21ee24624f2571d196a05704e01101011017f1d396e0411f00080bc96f01c01d1560e518c02880497000021b1091a019f19d1d10080bc1cd1cf0110108031e821418c22123b1e50290170ec1b70631b62011b50600c623996f0001d324f2468251d21ee21919419523f19719601101096d1b105d1b011e18022005b82008312312c1dd96e0001cf1d126a1e80040bc96c1411400831dd12396d00009106b12396c00024f2468251d2,
0x9780009701d496b24f2468251d21ee21919419523f19719625796a05704e0109719739751b105d1b011e10d22006505b97607c0831210462070dc0140280260f997700012312c1dd9760001d405704e9741261dd18f14003e06c21718006a97500008312412306e1dd1409740001d113e14182e0bc09d12312606b97300096c09112682e0009701d496b24f2468251d21ee21919419523f1971962571d196a05704e01101017c11c11a1dd06506411b94806a18006c08882014017e08707d1b1,
0x4603e01d0d511017f81c26a05d1a018019f0a519d1f021b97e0001db1d711082f00096a05704e82524f2461d11d21ee21919419523f19619796b9701d49770411f00080bc97897b12612107d97c00096a04e05724f2468251d21ee21919419519623f19796b9701d41d19770411f00080bc97825701101008f08308d10397a1b11b022082415601c01b1070d50860171800ec06797b00097912e16e07903e18f97a0001dd0911409790001d482524f13e14109112e12608406e13c180067,
0xf921005b9850001d71d921220304206205e82a11f04b9840002461ee1cf20904603e81c0b40d41a021b19f19d83100096a24601101082524f04e05797c1ed23d1f621900580304603e19401d19523f19619797e83098112616a07798200024f96a04e05782597c23d1ed0051f604624621919419519623f19701101080397e8301d482f03e01d0d501c97f0a308f08308d1811038240211560d80030331f01240a59810001d482f13e14197f12612107e8300001d406e09218006a0671fa97f,
0xa514117108f98a00004203b0d41db04b0550d621720702102206a02610a10d0600640f98320002460110101d21ee1cf20904603e0b40d421b00801b19d20f19f06a1a010a98800098296a24601101082524f8311d01d29861ed1f61cf0551e81f797e98700024f82524601001196a9828311d21d004203b0d498517f1091a019f19d21b1ef0a50021808211eb0d703382a05f05c05d20298600004224601103b0d40108311d01d298404b05582a0d621720720902602102205f1cf10a06005a,
0x21b19d19f1a01a19900000110101f01ef0028211eb0d703398f00020f1c206010a83300024f24621919419523f1971cf82501001196a98298783204203b0d401b1db98c08f08308d1691030791de82412f1561df0030b498d0001db1d61d482524f14106d06e16918012f07506713c98c00024f24621919419523f1971cf82501001196a98298783204203b0d401b9881db1d42590d61a382421c0ee25b0171d081d1e801802620898a16a16f1df07507918013c06798b0001d01db1d61d497f,
0x1f098f0d682481d0ee01899112616a0779950009871db1d61d498296a24601101082524f04203b0d401b8329901ee1d083419f19d21b1ef98f0020d69921ea0ba8241a500a00d0ee15a1e801706494a16a06a1df1809940001a017b1a11a28340008259901ee1d09871d621024f24601001196a98283204203b0d401b9881db1d42590d61a382402181d21c0ee15a0170180640650f902620899199200098a0a507417199100024f82524601001196a98298783204203b0d498b98d1211a298f,
0x17e1c70140161d22572271f022f21b0081b819d18b0fe02a0740711c699800082524f24601001196a99501221a2162071988011991d904605519519a83419419b19f21919c1ee1d21e91ed02004e0db01b19d21b1ef0021ea1e29961d41d69910ba25312100a00d13e1e507c01713916f06508b11982c0338350002161d917f0a518017017196808c13e99600096a24601101082524f9829871d41d61db9889941ed1f621904605503e1948341f70d419519f00580301b23f19d01d19721b830,
0x99899c0441b00cc2208390001ee8021ea2040028380008251bf21624f11311125e83524699a99e22783622f13d1b88370001cf24601620420300580305e80f0260ce1e580404800a0ac99e0002468251bf21601424f11317e11125e83525799c1b02200cc0400448b721705e83600024601483524f1b11b21b399b81180f22412812408399c0002460140160480400d102882912812508699b00021601699922799822f13d1b899a00021617e20420380306202a17b21118b09999900083419f,
0x2570d00160140cf9a417d11118a0450281f00cd2451cc03312b12283b06e07617f1200489a500083a24624f2578358250d00140cf1d725117c1dd83b04404521717e83606207e1369a400024683582524f2570d00140161d28341f01c919f21b1cc13f19d1220ff06e08f07412a83b00083582524f24604e04f03525e1bf11117e21601483883783920306205e2490d30c480f01a0182240fa18006883a0002468251bf21601424f11317e11125e8351d225724c2272150fa22f0681b821313d,
0x2812b1e51030909ad00007d08812283e00024600f0160c30d20d025102f02d1d30ee83d00024f82583a9a583c17d08d08308f1128351039a705d9a924180380f0260d29aa00024f82583c1128359a705d1d39a80c30d20d00189a900024f17d08f08d0831031cf83582524601402802618a0d30c48031e81071de8170171d00861010a91f01220979a800024f82583c17d08f08d08310317c18807707d1220ff06e0880240220fd0d30189a70001d71d921283c00083a83582524f2461d11d2,
0x150cf24c1d21d18341f019f21b1cc19d1229b31d717d11218a1cb05d0280790760f40cd02a03324012b84300082583a84224f25117c83b1dd9b30008021ed84200083a83582524f2469a51f683c17d11283d9ae0448f084001483f0cc0d12200231b01b11b21b382913f1c41010ff07f8410000d20180c32511d305d8178400002460140280d183f00024f82583583a9a583c83d1cf9aa13f17f0389ad0c30d20d00189ae00024f17d83e17c1d38251c42460141c92500791de12e18a159070,
0x24683a83582524f2570d0016842841]
private def mask4 : Nat := 0x7ffeb3f6af7f10e8607151509611d8d842049086080a00080000822a48535ef67705b1ffbfff3bf268003c1ff1f8020012094080a0000100a00c800000000000000000050000000000310000010000310000000401b0000001310000000000000000000001b000000035000000000000000101b501b40131003100000010cf1840000000000000000000000000000000000000000000000000000000000000000000121901f9004700019801000130448814403200002000008e50000002100000224100a020000000000001010c00006a010000000000000000000000000000000000000000000000000000000000000000000000000002c4a301dbfe08006ba30457af000200f7017ffe57302a10410000aa16c4c2dde000bef9efffdb7000290001089040002d89015c9240002d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fc0c4256a0469800000000000000000000000000000fdbf5bdffbd4004618fc35812200fbf7fffe80fe00c4ff6bc70eb5ff844242c00e8400
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
private theorem batch4 : Consequence (([] : List Cl) ++ out0 ++ out1 ++ out2 ++ out3 ++ out4) :=
  extend out4 mask4 369 ws4 batch3 (by decide +kernel)


private def out5 : List Cl := [
(0x16008028408080000,0x50000000000016000000),
(0x401800080000,0x14000000),
(0x10053001821011040000,0),
(0x400000000,0x4000088000000000),
(0x38400840000,0),
(0x1000000000000000000008a1800080000,0x1000000000010000),
(0x100130018211190c0000,0x8000),
(0x21000000010,0x112000008000),
(0x882808080000,0x50000000000000008000),
(0x160018a19080c0000,0x110004810000),
(0x16000028400000000,0x18000000000000000000),
(0x2001128500080080,0x800000040000),
(0x428000800000,0x10200000),
(0x41c001800000,0x40000),
(0x10000005100000000,0x20040000000000000000),
(0x2009400900000000,0x808000000000),
(0x4000000001800000,0xa000000000040000),
(0x4000000041080000,0xa400000000000000),
(0x10000000500000000,0),
(0x4000990401000000,0x200000e0080),
(0x4810c00008004,0x400000000000000),
(0x2000000000003002,0x80000000000000),
(0x400041002c400100,0x8000000000000044),
(0x20000007200220000,0x100000000000070),
(0x300688000c000002,0x80080),
(0x16001000000000080,0x80001000000000008000),
(0x6000390039000080,0x8000),
(0x160019908ff000082,0x28000000000),
(0x2000200020000000,0x1000000000000000100),
(0x160008024e9000000,0x8400020000008800),
(0x2000200020000000,0x80000000000000008000),
(0x7000000070002000,0x800),
(0x890089000000,0x20040060000),
(0x8002402890089000000,0),
(0x12001890089008002,0x4000000000000000),
(66,0xc000000000000000),
(0x6000600000000000,0x440000),
(0x4400040,0x8008000000000000),
(0x1c0014910c9100000,0x8800),
(0x6000000,0x1008000000000000),
(0x8200000086100000,0x100000000000000),
(0x16001200a06420000,0x8000081000040),
(0x3000300000000000,144),
(0x1d0a01104101a0080,16),
(0x40096001410882100000,0),
(0x96000601682100000,0x20000004002),
(0x1001b041000000000000,0),
(0x16000603696520000,0x20000000042),
(0x8000c400000,0xc00000000000),
(0x4420000,0xc000000000000000),
(0x12000000400000000,0x28000040000),
(0x100010c11400000,0x4200000000000000),
(0x1000000098409000000,0x20000000000000000000),
(0x90808000000,0x2010000),
(0x4286428000,0x4008000000000000),
(0x100010001000000000000,0),
(0x18021000000000000,0x1020000000000000000),
(0x84800000840,0x10000000160000001000),
(0x90809000000,0x220080000000),
(0x12000000400000000,0x4000020000040000),
(0x40200002042000024000002,0x8100000000000000),
(0x500051c041000000,0xc0000),
(0x8409000000,0x10000000120100001800),
(0x300219009d000000,0x8000400000000800),
(0x85000000800,0x4120),
(0x17101090071000000,0x20000000800),
(0x14081000000000000,0x18000000000000004800),
(0x14081000000000000,0x8000000000000004880),
(0x4000400040000000,0x20000000000000002),
(0x81900141808e009000,0x20040000040000002),
(0x4000410800000000,0x8440000000000000),
(0x12000000480000000,0x220000040000),
(0x2000298483600800,0x40000),
(0x7002600000002002,0x800),
(0x12002000480000000,0x20000040000),
(0x892483108000,0x2000000000000),
(0x120000004c0000000,0x20000040000),
(0x12000000481000000,0x20000040000)]
private def ws5 : List Nat := [
0x1d63052371d321607924f05c2151541e62130710720272961450df0498550000e43078540002c72f32fc30184f30330412c1d42c030930801585024405c8011e60e70ad2be2ec85185300008408f2c00152c72c202402f0271061072bf2f405f0290781612331540738010000843032c00152c71e60e70ad24f0302370c510616123e0652858510000843031d32880783052f42ab16102706506310e8500002c02f33013093080152fc2c72432cc2c50e330a0450462d322810f28b28906884f,
0x85e00007907815485d00016611623480300002402f0e98020000042402df02502925e2e010b00a2720d206385a0002c72fb2051d62f82fc2f32c02432cc2672690e429123c0142041470e306f85708f08411724e07914814e03585900012311f0258580002c00e40142c71662f008829a1b602502909b23928a8570003012fc2f32c72c030930801584f26d3031d412c3048548550450e00e529602f2132142158012161ca8560002c72f32fc30184f30312c8543041d42c0309308015853168,
0x2471e324c2452f32c72c02321a91d412b12c1f903a06a0678630468052cc26e00427127728e05c1f80fa8650002c00e40e30148050001eb1e32f386226e09b14b14607e8630001e32f32c72c02432cc2cb2690e405c23c0140271011d110205f86200024c04f0372328040002fc2f32c72c030185605612d85f04704626d2cc0e40e30148600002c730185605612a2442f32fc2f83041d62c01278592662ba26d09b03f1eb1b505985d85e28c0e60e48542ec1d705a2f085f00001485a803802,
0x86a14c08408f15b16004906014086b00006f08508e29a12116a2c505810686a0002fc2f32c72c086801228c0e624a01f0e404f05012b8690002fc2f32c72c08602471e31eb80486586704704226d2cd2cc8050e10462061d529209a26b8680008650568608042fc2471eb1e324c2f32c78662ba09b14b14607107e1668670002c72fb2052fc2471eb1e324c2f32c02422432cc2690e480529100723c01620414714606f08507611c1170250290e118e03522b14e2d60792f08660008608042fc,
0x2eb03687000024824a86d27805d0622b92c786c0441d52c02f328c0162fc86e2ea2e902d2e71072df03086f00024824a86d27805d0622c786c04412d2fc0410362e62fe86e00086c0442482c72c02a33002ad2fd21d16586d0002c02f324a28c0140162488692c72fb20586b2b927806205d1402871412910682041060f003002a0190ee2df0492672dc00125a86c0002c72fb2052c02f324a28c0140162488692432cc2de2a328b2692402ad29118821d2041650e82962132142152e72160ee,
0x87308401487487502702f2f410f0780651608760001e60e70ad03018d8750002c71d408d08f08427e85811f0850272ef3061471e62412c309f87400008d08f08428c2792780140ad05e0681e61062ce02f11f8730002c787012b0442fb2051d48692fc2f32c02422432cc2de2a31e62692ad21c29121d20416508408f16087100f0162d40310d92f60ef0361498720002401880e81bc2960982131142142ce0282e706306510710c02e8710002fc2f32c724824a86c0441d512d86d27886f2ff,
0x2b02c1e61000ad0580d723e25b0302b200200c26987d0002f30e628c2c71d40842c026001587503002410f0ef0650361d287c0002c71d408d08f08412c8692fc2f32c087787a8780e601802d0d925b29520f2102112ec0ff05e87b0002c087902202f0e80f029602d21310721487a0002c01e60e724f03002d1ba10729621421387900085811f0850730273061b81490180350da8780002c71d408f08412c2f32c08738760e626003001587510f0240651bc16007e8770002c02f32c71d412c,
0x24405c88100f0160fc28c0e602c02e26003026110609b0651b72360792341138820002c712c87d05c2441d408d08f0848692fc2f388087a2ec8780e68810002c712c87d05c2441d40848692fc2f32c087f28c0e62602e703001587e1060240650ef0ee1d20498800002c712c87d05c2441d408f0842408692fc2f32c001487487e0270242f41851bc07809811487f00008f0842c71e60e70ad24f03011a0c510623423e06816127206587e0002402c712c1d42fc2f32c087b00f0160d90e687c,
0x88987a87888a0002f32c71d412c8858822672412c02fc27a01608d08f08488688803002f0e78890002f32c71d412c8858822672c02fc27a0140c200c23e88724405c2731060688880002f32c71d412c8858822672c02fc27a0140c200c23e01687b18d10f00d0580d388700011f2ef8860008692fc2f32c72c01681d630516524405c8842ec0e60e70220160f08850002342c08830e62600150301248840002c001412411507107507215912004902502a0e28830002c712c1d42fc2f32c087d,
0x2321e31eb1a91d412b12c20d24004406a06788b88c88f02202b1850f088e00202d03028489000088d02402f88e00f0160fa26105c00427788f0002401850e809829611821321621421588e00026028001402705c1010fa10206520c27229488d00008408d07309b16c06f14714909803626888c00012b0442fb2052422432cc2a32692ad21c29100709821d1632042731d114707309923e0770d611805f2c502810a88b0008692fc2f32c72c08701d412b12c04487288508408f08d88227a016,
0x8088091681d630588489800008408f15b1ba25080900004b03526826200180800016680323407107511a1472508070002c02600160140e82f90e02042412912ef0ea04b0352682620018940002c02f304303d2c72fb2058062432cc2a32692ad21c29121d2040e800f0160d98920150e00352cd2d00df29220689300001600f16527c25b2ee0542950ef20f0312102a52112120fb1c905908d1cd89200024824a28c0160e82042912692872430622788060008692fc2f32c72c088a24524724c,
0x2501d780a0002c02f38692c72fb2058062fc89b00f01602b02c0d825b10029822121e22089c0002c02f38692c72fb2058062fc0e82f920402202324129189a0e08078088090ea1681d630505416527e28d24423f2401001e30170591072870d105a89b0000142f127c00105426889a0002c02f38692c72fb2058062fc8940150e089800f0160d827a0e60352400302cd0df26120629226a0541d680209b1b71b58030798990002fc2c02c72f38692fb2058940150e08060e8204024291269807,
0x1eb1e32c02f386989004303d2c72fb2058060e82fa20429126989a2680e02df09b8081460ea0710260251661c31bb0798a00002fb2052432a32692ad21c29109821d2041471b90e807701616328c05a89f0002c02f386989004303d2c72fb2058062fc89389989c0150e080a00f01602b02c0d810027a28c0e60352442400302cd0df10720605a2922d026a2412ee0542771d627d05909b1eb89e0000152fb2058060e82040240232912698088070ea80916823430516524410001710711b05c,
0x2fb2692052912048a416506a06710d8a500028c24a2602421e61d408408f08d11e1601570280630ef1290498a40008692fc2f32c72c089004303d2fb20580689e2452471e32408a10150e08a200f2a20fb0358022cd0df05420626a2928a30002fc2c00150e01e32402f38692c72fb2058060e82040242910fb2698082c48072cd0ea80920629226a0541461bb07d2501498a20002c02c72f386989004303d2fc89e2471e31eb1a889f2452fb2058068a000f0160fb26002b8a10002fc89e247,
0x2f38a63098858828aa0002f38a62c78a71d480b2fb2053098692fc2c088924326929123c2041bc8a90002c723108f16880b0002f38a63092fc2c72c024c2483031d32432cc24e26980530223c0351d11280608a70008692fc2f32c72c08a301201329027a28c0e627c1ff20024024a01f01d2012602022432a32032ad21c21d8a50430542fb2692052910072040ef0190d925b29520f2102a521121216a2c92472ee89205925f10d2b60632768a60002602a32ad21d21c24328c24a22812c044,
0x26d0458af0158790e002402f2962132142152c21062162ed05f1172d78b00002c72f38a62c02fc8693092408ac8ad2cc30312c26d0458ae0143060e01861c225e2960a12131192142152168af0002c00e601802d0d925b29520f2102112ec0ff05e8ae0002f32c72c080504504126a2cd0e12922068ad0002f38a63098692fc2c72c08a71d412c8ab24524723206a0671eb1a920d88c86288f02b02288e0f003001902d0ff8ac0008a62fc2f32c72c08aa2cc0e48a90168ab0002c78a712c1d4,
0x8b38a62f38b526d89903f8b60002c08a62fc2f30e40168b38692c724385904b2cd0e12d02062928b50002f32c72c02f830304b2432cc2cd0e12d02062928b40008a68692fc2f32c72c03092408ac8ad2cc26d30304512c8b18b024506a0678b201518623e2732710038b30002c72f38a62c02fc8693092408ac8ad2cc30312c26d0458b18b006a2322451d48ae8af30685a08626e1d303605c0e22ec8b20002c001602b8ae0e50158b10002f38a62c72c02fc8693092408ac8ad2cc3031d480b,
0xdd2e42c28bd0002f32c02fc8a68bb0120e60e401f8bc0008a68692fc2f32c72c08b38b48b92cc26626d04705426e8ba2471eb09b14b14607107e1668bb0002f38a62c02c78b92cc8b326d05426e04703f2662fc8698b489c1d601580209b1b580385d8ba0008b38a68692fc2f32c72c00e48050168b72fb8b62052452471e38b826d03f0540e88a226e2040042912ef2698080e18b90002fc8698a68b38b78b62c72c024386604b2cd0e12d02062928b80002f30478ad26d2402432678b7000,
0x8c50000270280f980d00005503b0f52642aa23e0cf8c300024c8c08c20002c001101026626d30305204005512b26e04d0042df0cd01c23e0ec2f180c0002f805504e28d0f505d2db8c00008bc2f32c72c003e0380518bd04f0432fb2058be0d800e00f0eb05226428e1f81fa2a01fb2271311332ca05d05e22e29f16705a2f08bf00004304f05103803e0100112c829c00e2040eb29105226227e23f8be00005103803e2c02282b012b28c12d05504e26428928e06205d1aa1310291fb1fa1f8,
0x1c905a23f0961ec25f14a24d8cb0000140250f48ca00004b05404e0560f227c0f50258c90008bf8bc2f32c72c08c68c72cc26626d30305204005512b0e026e04d0152f100423e0cd8c80008c68bf8bc2f32c72c00e48050160140390520532b026426d1d52282d312b2891d306224e09607f23514d14f15e0748c70008bf8bc2f32c72c001001180c2422cc8c21d412b1e605304d1298c380d2bf8c524719828f1fc1fd2bc1fe85d1d915423907e08601a1178c60002f32c780b1d608408d11f,
0x2f32c703905205326427c28d28e06a0d528f1fc1fd2bc22d1fe1fa1d81f82f72e404203c2c88d00002f38bc8bf8c82c00100118c92c712d05304d80e01427c03f0478ce8cf0002c72fb2052f38bc8bf8c82c00100118c912712d05304d80e0140f901c2f123f25f28c00e12a2441d68c28cd80d8cb0fe80b08d05a1231ec24d8ce0000100112f123f25f23e01428c00e2e02681a129100706105f2042840fd02e05a23a1ec8cd0000f40f801c80e00024201101080d8ca28c0f901c0170fe18a,
0x2230c42222998d70002472450110108d501400e2f10f92c823f29501c20f25f2102972a52172122181692190721648d60000f801c29a16706a06727f10d16405c24d1ec8d50008c80478bc8bf2c72c00108c22f30118c98cf8d024324280e01400e0f901c8d28d380d2bf1c024e07e2f41468d40002451000fe02e06718f8d30002c00108bf2f38bc8c80118c92c78c28cf8d080e2f123f0470402472451668cb23180f25e1690950961192ae8d200007107214580f0002472452432422c0010,
0xe90ec0202f12e08dd0002c00110108c88bf8bc2f38c98db26e26626d27b2df05201401c0f88dc0002f38bc8bf8c82c00100118c92c78c22428cf2458d08da27c0140f880e01c03c04d8d71d50f18d50428d98db0008bc8bf8c82c72c00108c22f30118c98cf8d02450400478d404d1d58d68d901400e2f10f92c823f29501c20f25f2102972a521721221821921a1c821b8da0002f32312422c00110102c70f801c8d78d885d24e07222a8d900011a2f40811468d800080d0170fe18a22423e,
0x9b1468e10008dd8c88bf8bc2f32c72c00e48050160140390520532641d523f28e8de8df2f812d24524722b2a21331e31eb1f807107209a1fa1e72a00292272a729b0241048e00002c72c004b0562cd0e126a2062928df0002f38bf2c78bc8dd8050531d523105226d24324203926428e2c00e40140168c88c928d2f812d06a24722b2a20d51eb1f807107209a1fa1e72a002922712229b08910414e0270422e58de0008c88bf8bc2f32c72c00100118dc2cc26626d05204005504726e2df01c,
0x2f32c08e101301227c8e30472c78bc2901ff0552002018102dd1fd1fc28f2662cc0f901c20220305212d12a2ee13e04d24406180e00e2f10ff29501a02e0dc20f2102a521216a80f2261508e40002c02c78bc8e12901ff2f301301227c0552002018102dd1fd1fc28f2662cc24201128c24a1d41981e624780d8c58e300003805113112d2458100008bc2f32c72c08bf8c88dd8e02cc26626d0520400550470e026e01401500e2f10040d923e29520f0cd21004d2a52111d512d2122471c7071,
0x8108e527a0e42cc01f01e26e0048e72452470fb12e10521f06a06721e2712988e80008e62f32c78bc2c08e12901ff01301227c0552002018108e50e42cc26e27a20220305228c24a1d62ee13e09b05f1b71502360898e70002f32c78bc2c08e12901ff01301227c0552002018108e50e42cc26e01e28c24a1d41e61a90ad2471d68e60002c78bc2c08e12901ff2f301301227c0552002018102dd1fd28c24a1fc28f2662422432cc0f901c8e424524712e0d00d520d29406a06720c0fd8e5000,
0x24223e0d68ee0002c001024b28c01401201624628622f28a8112df13a01b01c03e0510ed8ed0002c00102f38e824b28c01401201624628622f2492c78ea13a0698eb2cc27806a05e2bb1062df01c8ec0008e82f324624b2c722f28c2868ea13a0660692c028f1fc1fd2bc1fe1d901001401201624981110c24c8040252fa2bf1d48eb0002c028f1fc1fd01003805105504e2642e422d28e1fa1f88ea00024906906610f10c01c8110002f32c72c08bc8e101201329028c27c1ff20024a055201,
0x23e23f24224327e1882d502e0c90db04c0440ce0e80cc0202b625e8f40002c72c02f38e824624924b22f28c0120148f18f213a06910210305e2cc2788130002c028c01401203e0380e00d812f0521fb2641fa28e1f88f20002f38e824b22f2492462c72c08ec8ee2cc2788f022b06a03813a8f10002c001024b28c01401201624628622f28a2df01b01c81213a03e0510ed8f000006905e1068120008ec2c02f38e824b28c01422f2492462c78ed24524c22b03813a06906606a10c2782722aa,
0x22c00b8fb0002d113f05e05b05c10d8fa0002c00108132a40330340328f40122602430118f82f123f27e18805401d2de25f2e804c0440ee0cc0202b625e8f90002c00108132a40330340328f40122602432420112c72a125b81404a0430540f22d028d27e01724000b81505981610f1100650681e919b01d2d11e701a1ed09d09c1608f80002442480d381600019906805e1368150002432422c00120110102de24018801d0192df25f2d12820032ac8140002c00110100eb01400e2f126020e,
0x1d02e25f8fe8ff04a0432d02dc0cc1a10072841e706104c0ee0208180960952a911e2b107015015207b9010001ea23b0571ee8180002c00100112f123f01d25f02e23e2432422de1a32e82df0030441a128406105d13c8ff0002c001001125f2438172de04a0432dc0cc1a100722c8fe0002df0031a122c8170002c00102a40330340328f40122602430112a125b81404a0432d08fb1e901d0192d11e81b01f31b32dc0a301a25f1ab0ac05f1c21bc1da0818fc0002438fa01b01c01d1b0188,
0x6513d9060002c00111881892d000d0062b925c1b101a9050002c00118132a10100330340320eb01225b90301f2c72422432938141e918820704a04300b2080f30f023881620901701a20a28222c1650ac1b01c505408e1c49040008130320340332c00110102a48f401226024390124524724c81923f2c62a618820e01d02e2b025f0ff04a0438152d00cc2b69030002432420d30d000b00318825f01d8190002c00108132a40330340328f40122602430112c78f98fc00e2f120e23e23f188,
0x2411860cb00c22c2841f01af0620a909e1c61c515e08f90d0001e71b100c2b918618700d81b00018818900d2b92821b11af1f10650440aa24f1c21c515508b07c16190b0009042c00118132a10100330340320eb01225b90301e01f2c70f62d10480f30179081e91f481a1b20430f001a1e71f20ae90a0002b92e181a0002c00110109070430540f028d01a0681e71f21e51f00a89080002c00110eb01201090524125f2409061e51af00c24824a1e728127401a05910890700006827f28105b,
0xae1661682f508f91a00019018e00d8200001e71f20ae81f0008130320340332c706805e1e51f013600c0a90591901c59140ac07c15e81e0008130340332c71e92d00681e51f00a19152b91900a816616808d08f15a9160002c791408b08a16815a0ac9150002c71c52a80ac1689140001e71f20a881d00090b81b04c04491181c0009101f41b281a91100081b90d90f1e51f01af0a92482b91c61c50ac08616591000024106805822c28127100c24a06505b1871f190e90f0002d924f90e000,
0x1e0de91f0002c00100112f123f27e23e00e01f02d2d50db04c0440ce0e82410200220cc2e025e0dd00601c0ca19000391e0009038130320340332c00110102a10eb01201f25b91a8211e81b01f391c0af1f41c50680580ac27318600c91d0002c08130330340110320eb0120102c71e91882402e20680ac04a2811c21c52d006508b0a316191c00001c0170f60f30488210009049038130330342c00110320eb01e01f0122a10102c790a01b01c81c04a04305428d27e91681e1f425081a820,
0x27f0a59250008130320342c00110102a490391f92300e2f120e23f2b004a0432bd01f0f30f002092400091f24c2472459038130320340332c00110102c72a10eb01f01e8232418241f41b225004a0431380f006401a0d22f081f2f504c0aa08f0cb27e09f05415692300024506706a27182400024c2472451e918806a2402730d08220aa0ab1668230001c21c508b06d08a16d8220009038130320340332c00110102a491d00e2f120e23e23f27e91e18824100125f0ce01b01c04c1e80db054,
0x26024224392604a04392900b1e726581601b01a0558fa25d13f28305a10c10d06506119d1ab1ed01709c1ee92a00026024324205127e18605513f82525f8fa28305a92801725e0090052af0c301a1f281d0a70a412092900024a8251e81f31b32df0a523d01a0d51cc1ab05992800001b01c1b38250002c00110102d20c601b01c2401b327e0559260002c00118132a10100330340320eb01225b92405103801f01d0192600f624204e2d21e81f313f1b38fa1b004301a1ab06128123d05a1cc,
0x13f82592f28324a05a18f10e0659300c301a1b31ad01793100000600819d93000082525b05e05b28124a10e0580651940080c301a1b31ad01792f0008130330342c00110320eb92a01e9250122a19240510380102c723092692d27e92c05524182525f92e00024200d2792b91af1f11b10650aa01a1c222616816108492d00027e18605513f8250f604892b28324a1af1b106501a25d00600819d92c00005e28124a1341af05892b0009252c00118132a10100330340320eb01225b924051038,
0x18c27f1e400d06100619a93b00028110906182900024a05d2818280001e81f31b01ab0af0ac05f11d1621c207c82700005e05b27f82600027e25f05582593600025b93193213f82593401a1b31e71f20170ab1be1ad1c281d08108906b1e506505f05716b93500025b25d93328324a05a18f10e00d0060651e818b01793400025b05e05b05c28127f24a10e05806519400b2750092291e80171ee09c0a01bc16408693300005504e2650f626301b1f20ab0a41c215908193200025b27e186055,
0x971129440002c71e61f100609f24f2751112ed2a982c0001a11a09411661db22694200009f0ad24f11111716506c9410002420071a282b00082802e1a70db1e71f224401f0a42600a71cb16512105b08d08e16782a0009240510388130320340332c00110102c72a10eb01292592a01e92e04a04393d93e00093524193693213f82582682893c01a81f1e71f21d000c0ab0c42f524f93d00082824182624024325b82701793b1e510e00c05a19428110924405927493c00082882682905a065,
0xfe0581a182e24d1cc16407a94a0008130320332c782d2ca09782e0009452c72c001081303292403805193e01400e0110342f123f93627e05513f82582a24123e03394701a1e70de00301e0c926024294800013f82825d82b26001e0dd1e61f104824f82d08f08415794700016815822682d0002c72c001081303292403805193e01400e0110342f123f93627e05513f82582a82824123e0332d50db23013401a25d82b94205882905782c9440282e025e1a40060030c99450001e81f30a523d,
0x2c62a61a702e9510002c001101019419100b00325f95000005504e0f78310009240510388130340332c001101093e00e2f123e23f27e05594804a94d01a0201a72e01ad0571a194e00094804304a9452c72c001081303292403805193e01400e0110342f123f93627e05513f82582a82824125d83001e2600072af2e082e02824d24e1f312108e07a16716405b94d00081303213f8282410340332c794a28318f05a82f24f2f582d08f8300001672f082f00081303213f82823e0332c705e05b,
0x5424128305a0fe0fd82f01e0612601970962b695425e1c10289560008130320340332c00110102c792403805194e24524724c2b32b02f204a04301295195200e2f11ea1a723e23f01b01a83125f1851a524183228305a0fe0fd82f01e0612601970962b625e0289541bd12609807d0792b483300023d06e1212f524d95400024506706a0fd8320002452472b30340332c00110102a119419124000300218682425f19200c28301b05a81d2711f00619520002c001203401101001d01f260950,
0x18625f24195725d01a1f21b181d01e1c21bf08795b0009568130330342c00110f60480320eb2a124c2472458330102c795824026f0d02422600c719601e83406513505a05c82f0aa24f0a22b895a00024c24713610e05a8340002c001101027e18625f04724195718501a1f281d1c208707515395800024c2450080050d327319d24206a06426028301e06510e95700024c2472458338130320340332c00110102a42c700e2f120e1ea1a723e23f2b32b001b01a27e04a0472bd25f8321851a5,
0x9620002c001181303303403283695e04c24c2472458330102a42c700e2f120e1ea23e23f2b32b00ce27e04a2bd0540472411882d809683701b01c0ff10006a01e2831c105a23d06e82f1252f50799610002458321a628305a8370000120140eb8360008338130340332c001195695c01b1e71f283581d18624000b0c895e0001c20870751538350008130330342c00110329560eb2a124c2472458330102c70f604895a13995b24026f0d006513713519505a05c82f0aa24f0a215795c00024c,
0x83917b1f608a0b70bf1e096900006d06b1628390002c724c82f24f2420558388130bb2c00b52472450ba03203403325304a0472f508608c08f15d15607d0820811512b117f17b16106d0659660c70b117d0901f70c00c10bf1821e217a09496700083809996396600024c2472458130320340332c78382c02b019104a04700313228418e06106a1f082f24f2f508608f15607d1512b109996396500020b1f58380002532520b52549621df2562552571849630000b42580b91831e10910b8180,
0x83a13913b2ed0650550d196909f0b01c21dd83996d00024f04a0540472f50cb08f09f15683a0002c78388132c001003401127e0bb2530b62452470330328369612a125b0b516f0ba17005a2d101b24118896a06a2841761750b296b0002c001083304c0118132a10332d103403283625b01b2c78382530b62452470b516f0ba17005a27e18605580e0eb01e9652410bb24c1712b782f24f9671390659691c28391dc1f60b70bf1792e317825907c08409209318196a0008380b508608c08f15d,
0x2c78380ba0320340332c00b60110102a404c96f83b00e2f120e2512b32b017004a05a1a623f2bd01d9710000eb2d101d83b00024c2472458132c78380ba2c00110330340328368330b60102539612a125b0b517016f05a96d2401910d02420c819605c82f0aa24f1c296e1390658391dc1f62e313b0b70bf0a11e00d40a996f0000330c804a2b80c70a196e0002c78382532c00b62452470118130330340328360109612a125b0b516f0ba17005a24c17104c83327e0bb96b8242711930d282f,
0x328360102a125b0eb83c8332c782f9740540551b281401e2609770002c78388130bb2c00110330340328360102a125b0b50ba0b625317016f05a97505e2842711761750b29760002c78382532c00b60118130330340328360102a125b0b516f0ba17005a24a0eb83c83382f97405405513b97500080e1e81f30ad0d22b72419740002c00118130330340328368330102a424524724c97195e97200e02e20e1a783c0000320340332a10eb25b01d01f0190f62600f881904e972000247245813,
0x1e81f301e1f11e60ad83e0002c001081303401127e97a9762c78380bb0331860320eb2a183c83683305404780e1e81f31b001e97b28128305900c0af27018e15f16709f97c0002c78382c00118130330340328360102a125b0b583c83305a06523d13c0611de1cf83983597b0002c78388130bb2c00110330340328360102a125b0b583c83397883d1b014205424814397a00022c0682711761750b283d0002c001181303303403283683397724824a28324124319e9780002c0011813033034,
0x2c001103318601027e0328362a125b0eb83c83398183e05518881400c26022c01e1af9820002c78388132c001003401127e0bb03318683c83303204a0540471e81f31b022c0080cb0040090a50b20c70b39801668350a898100008d08f17e2f524e9800002c001081303401127e2c78380330328362a125b0b52d101c01b04c83c0ba25397e24a8282812832821730622e11741f40bc05513c97f0002c001081303401127e0330328362a125b0eb83c83397c83e0551b281401e26097e00080e,
0x26001e1b21f10550aa28d1c21c42ed29e98a0002408130330342c00110320eb2a183c8368330102c704a98598824200d83f0c81901668350a89890009840d326000b9880002400340332420aa24f1c296e83f00080e1e898400d98600024a2812830622412432700cd0c700598500001e2408202b700b00c0c89840002c78382c00118130330340328360102a125b0b52d101c01b0eb04c83c0ba25327e97a97f05b17398224824a28111006806201e1b01740540550bc18890d983000813034,
0x9832c78382c00118130330340328360102a125b0b52d101c01b83c0b625304a98c05428d0f205e17316f0591720bc13003b81e0f091602100b82098d00024083c2c00118130330340328368330102c71e81f31b00ac22c0681c200b2810c80c70650a80a116198c0009832c78382c00118130330340328360102a125b0b52d101c01b04c83c0ba83325398a24a8282812832821730622412432e117426c1f40bc05513c98b0009898130330342c00110320eb2a183c8368330102c7986988242,
0x1f41ce0551f31b013c05704716207c08408315c9940002c001118601027e9920540558141b226001e99300024480e1e81b083e05704a04784119c2422432b79920000050090cb8410002c78382c00118130330340328360102a125b0b52d101c01b83c25398324098b98f24a8282811730680621b01e51722700bc00513003603b2c181e99000098b9832c00118130332d101c0340320eb2a104c83c83683301098d83e84001e26024200b0d398f0001af1f11e60680aa28d82205584000098b,
0x330342c00110320eb83c8330102c701e9841b21f10550aa28d1c21c42ed29e9980002408130330342c00110320eb83c8330102c705428d9962422439840d51ef0590a61c21c429e9970002408130330342c00110320eb83c8368330102c72600c801e98482083f1668350a89960009948130330342c00110320eb83c8368330102c71e81f31b09860ac05724a1c22812830622e115f16207c9950002c00118130330340328360102a125b0eb83c8332c727e99324a8282812832820622e115f,
0xbd99d99f8441c408008a15e0741c517c0be9a10000ac0a61658440008431c407a08d08216e99f0000ac0861658430000c726c00999d0001f01e51b08201af0a804a05416616808408d08f15a8420002c00118130330340328360102a125b0eb83c2c727e0540551af18881481a1c51c608608f16599b00024483c2c00118130330340328368332c799499599924a2832822412432e126c1f405599a0002402c00118130330340328360102a125b0eb83c9979982602428140c603b999000813,
0x3304c23e0ce2411882d82420552a400e20e83c0328368332c71ea09684501c1a69a584728384624a9a700005b06813e8470002c00100112f123f27e23e0ce00e2cf0ff06301a2da0ee0479a500023f18f28302806325e83909515d2258460001e81f309784500004c83c2c00118130330340328368330102c78382532a10eb2d101b01c99024499a0581b01e51f010f14225401e05b17799b24084224a28128206200d9a10c603603b18981e9a20002408130342c02c78380b601101004a054,
0x2401e71f200b8350a80c89ad0002402c001013f1b31e882801a00d0d300b0c800c00825d9ac0002c001101027e1869aa05518824100c25f1e701b9ab0002c001118683601013f8251b31e88280f625f01a0040090482410c30c70082420d39aa00083c2c00118130330340328368330102a42c704c9a200e2f120e23e23f0ce27e2411882d80552429a724414405805728324a18f9a801c02825e29d1b424d0a02e32b58480001e81ae00401e0c92d59a80002c00108130340119a22f123f27e,
0x330340328360102a10f625b04801782104e13f8288492409ad01a84a00b0c80c700500c25d9b40001a40d300d84a0002c001101018625f25e00524125d01a1f281d83584900084883c2c00118130330340328360102a49b000e2f120e1ea23f13184527e8280541349b100084883c8132c78380ba2c00110330340328368330b60102a125b0b59ab9ac9ad01b01a0f68310489af24a2811701080599b00002409ae2d025d0050060c80d300b9af0002402430c80c700c0050d325c00d9ae000,
0xd9bb9bc0009ba24a2811080599bb0001a218c05428d05910806305a13d9ba0002d025d1e90050581e584c00013f1e80f81b082800d01e05882918f05a24118c9b80002c001101027e1869b605518824100c25f1e701b9b70002c00110eb83601013f8251e80f81b08280f625f00400901e0580482410c718f2429b600084883c2c00118130330340328368330102a49b101c9b400e2f120e1a723f13101a27e25f82824113425d04a2bd05404783001e0282602e00071a484b00001c2c0011,
0x84d01c84b24484883c2c00118130330340328368330102c72a10eb0f625b04801782184904e9ad13f14401a8280580578291ac1e41ee05a01e82f0a218c2b724184e00084b24484883c2c00118130330340328368330109bc00e2f123e23f27e9bd05518824124325f19f01b05881f1f484d00023f2448251b314425f01a0588299449bd0002442c00118360100eb9b72409ad01b01a0f60489b88310f384c2412432ef0c81960c701e00c00525c]
private def mask5 : Nat := 0x3fffdbc8accae7e6780495696bd385828603100449754489e00043002283e80051088268a481b5ef6fd05c5f1feeff72c65e3fc1ff1f84220422b4080a04210018256900000000031000000000000000000350000012001b10000000001b000000131000400000000000000000000000000050000118900000001001101b40111003508003f1bef1240080000000000000000000000800000000000000000840000000000025000020020001001fb4a0428010004900551b01194d50800e06802508218c00e0610a7006e8d00e0088400000400050300008000000000000002001000004004000000084200110020000000000000800420000040004df000000004004d4ffe28a14e3e24256f2906d5cfc3bf8af7396e56088000ab56c153d95000b7bbefff937000280001089240000d09015400400028080010000000420000000001000a00000040000030000000080000101000000000000003000000000004000000042420000000fc0c56dae0669800001008000040100800000000000eff23ffb7fea004618f4f5812200e6ff7ff700ff50e4f773c70e95ff84424ac00e8000
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
private theorem batch5 : Consequence (([] : List Cl) ++ out0 ++ out1 ++ out2 ++ out3 ++ out4 ++ out5) :=
  extend out5 mask5 369 ws5 batch4 (by decide +kernel)


private def out6 : List Cl := [
(0x6000000060000000,68),
(0x1000910000009100,0x400000000000000),
(0x400000000,0x4000480100000000),
(0x1000100010000000,0x40000000000000004000),
(0x91089000000,0x200000006004),
(0x18400000180,0xa40000000000),
(0x300099088d000002,0x400000808000),
(0x40004304cc000000,0x200001000000),
(0x4000000000004180,0x8002000000000000),
(0x42840c400080,0),
(0x100010001000000,0x80000000000000008000),
(0x2000000000003002,0x4000000000000000),
(0x200003048f400000,0x400100000000),
(0x8b0089400002,0x400142010000),
(0x3000000000001002,0x4000000000000040),
(0x600060000c400000,68),
(0x30009400002,0x800900000000),
(0x6000621000004000,128),
(0x41000d000000,0x2440002),
(0x114400001100,0x2000),
(0x600063060c000004,0x1000080),
(0x2000e20082000000,0x440000),
(0x4000c100c1000000,0x400000000008000),
(0x7000700000002000,0x800),
(0x16001700008280080,0x80000000000000008800),
(0x900400000000,0x4400000000000000),
(0x16001000000000000,0x400000000000006040),
(0x1000046800da04000,0x1000000100c6),
(0x6000082,0x80000000),
(0x4002002,0x80800000),
(0x4080920207809002,0x80000000),
(0x2000000024020000,0x8100000000000000),
(0x8000920000000000,128),
(0x20012001000000000000,0x40000300000000000000),
(0x2000230401000000,0xc0102440000),
(0x2000230401000080,0x40180440000),
(0x200a00000000,0x80800000),
(0x6000820460000000,64),
(0x400000000000c0,0x8008000000000000),
(0x1000000000009004,0x4400000000000000),
(0x1508110000c180800,0x2001010),
(0x5000500050000000,0),
(0x608036042c480080,0x400002000002),
(0x400040000c000000,0x2440002),
(0x12081200020280000,0x2000000000020c0),
(0x6008240224080000,0x200000),
(0x4210260401000000,0x4040000000c2),
(0x12000000400000000,0x40000),
(0x200000000e041802,0x4008000000080000),
(0x40000000080,0x280100000000),
(0x400060000,0x100000000000000000000000000000004000000000000000),
(0x4010c0000,0x40100000000),
(0x40000000080,0x100900000000),
(0x2020821009000080,0x86020006),
(0x13045000010040000,0x40200000002030096),
(0x1808080000,0x100014000000),
(0x12000000400000000,0x4000200000000000),
(0x100601ae91040000,0x200000000000000),
(0x5200000002,0x2004),
(0x12000000604000080,0x240000000000),
(0x3000000000002002,0x100000000880080),
(0x6002000,0x100000008880080),
(0x6000000605040000,0x260100000080),
(0x12000000604000000,0xa60000000000),
(0x880000000000,0x1600000100c6),
(0x6000990480040000,0x220001080086),
(0x6000890604040000,0x260001080084)]
private def ws6 : List Nat := [
0x511771ad05d08d18918d22f84b00024801201104528f26602b1dd1de0b921a04c04d8010b325984a00000400515980100084717c02a02b0ea8480001b11a524801201104528f00f2661b51dd1de2970b921a00508c0b317f1e101c0b425384700029024801227003303503128a28701123524b29a29d1e329e01b29f00f2661b51dd1de21a1fd1e014d04d11511727e0502200528440191f88450081bd28016a2830418460002480120110b30bb25a84500024b1a41b000408b0b312e08e844,
0x8500001e101101201b1f41de1fd2351b50041570261fa22d17f1e908124184f00027003328724801203503128a01184684c0181f41dd01b84523602b24b28c1ed2351b52900a709b16c1a70ef07d29984d28d05f05a1350512370ec23f01f84e00012712212806384d00084629024801227003303503128a28701123584884a84b00f02b1b50ce0c904c04d01e25f1fe25984c00084629024801227003303503128a28701124b2320db1f401c01e2851fe1e11e227104c22721a1df00c272273,
0x181f41de2351b521a85204c01b0cd0261fa25b2851fd1e023602b1dd29028724b1fe0b324401e0200042212638531e30c421305004f1d71692841be1eb07518385400016c0ec1d785300024801101284c01b27003303503128a8460181f41de1fd2362351b529024b85104511527f85200027003328724801203503128a01184684c0181f41dd01b8451e11de1fd1e023602b2351b529024b84e1e311705004f8500cd2560b402605884f1fa1e724220f85100021a04324704101e0de17401f,
0x28a22624b28c1ef09b1e41e52700112361f409a1340522182171e81df00514a27b0be15a2840931eb18b18a07007712c05b2460410b512408585800024801201127023503303503128a84684c01b0181f41b51de23621a02b85228504c8560450c901e25f1fe25985700024801127003501203303128a84684c0181f41de21a85204c01b2851fd1e023602b1dd2351b52900cd02625b1fa8541e12590042422218021e705920e85600016916605d80200024801227003303503128a01184684c,
0x1dd0020b821904685e0001e81e420127b0be2840931eb08612485d0001e81e51e485724801201127023685b03222721a05e1df0bc1e120a04a03a11185c0002702480110122361e81e51e485724b28c09b1ef28a2262181f409a13405285a0468588590bc1e185b0001e81e427a1e027b0be2841b200e09314a18a09085a00085724801228a22624b28c1ef09b1e41e52700112361f409a1340521e81362188582030bc04a03f00e09927a1e027b0b52840960860931eb140859000857248012,
0x25a86200086085c26d0ea27003023e8571c11e81e51e424824b28c09b0120110dc10601301d0522172182880ee0a804125a05b09a0df85e2001360191e11e20012431b915d05e0540ab13913c09886100027085c03085724801201185f0322172020241dd25b14c86000001a85c26d0ea27003023e8571c11e81e51e424824b28c09b0120110dc10601301d0522172180f00a804109a85e1e11e22431b905e05400813913711020109805b25b13b0a085f0001c11e51e410605224b20300585d,
0x1af1a30938040001e72010032211571c505809310828405286800085724801201127023586601500f2662171b523e04c0412180df25b01f8670001e81e51e485724824b28c09b0120111ef27086280323686503221722720209d05e0a50360381351340e510f05202502405b0fb8660001e81e51e428a0db86321727504d86500003004e23e8030001e828a0db2171fe01d04c04d17b27a27b1e08630001e81e585724801201127085c03026d86086103222720220a05e1dd1e11e214c0c1,
0x8671791b11a52701fe01d8040410df01986a8700308710008572480110132172261e71fe01d80404101224b86e05086f80520304a1a61b20958700001e722115705809311228405286f0008572480110132172261e71fe01d80404124b28c2700a801286c05d1c580520304a21927900d09214a86e0001df00514a00d00314d0b504680500005b1e786b09307124312d09586c0001dc1e713228406105219b11205886b0001e785724801124b20020186800305022115705809311228405286a,
0x2971b624b28c1ed1dd1791b18570dc01301d2262172191e70a88040410df8061e12431d605005d19b07a06413111908e23d8760000462550b88060008671791b11a585724801201127024b87303222720205d05803021a09218918d22f8740008671791b11a585724801201127024b0dc0132262171e705b8711e11e221904a0460ea29201d2430410500df0bf01900c00886a0300b514a08c87213108f28987300007107b12c18912506c87200024b28c2480110dc0131f409a8572261e7217,
0x200951ec1821bc13387b00001a1a21ae17800d09001d2211b225705687a00024801101285787721704d2191e02702261e704c1e21fe8070302001df1fd01a24b28c0a90491f409a0a88671ef15900d0031a20b82011f705b0420201af1a317b26e1eb05005d2911390520aa19613f0698790000db01d17817b05005d29320d14a00d80700086785724801201127024b1a51b11798741de00225b87603221722702405d0581fd1a608c0461bf8770002702480110128742360490ea8671a5002,
0x1fd18201a0781d913113307187e00087785724801201124b28c1ef2702262171e70a804c04d2191e01e21fe87c1dd1de2361ed1b60021a21fd04905b1c026b0b80030421f70201b71af17b1eb05005d1390ac13705219a19607f07018c87d00024801185787721704d2191e21fe1e004c24b28c2700a82261e78670121ef1f409a8070300490a92001df1fd01a87987a05b87b05005d2911c515b13905200d0032570b820101d0420aa8041af13326e1eb08213f19612006887c00017b1b201d,
0x20a80620387e0a805005d13813905b8840522570f71fd0191d213113312c07188500010c1370ac88400024801228a04e2700308570112002021df04d8811e11e214e1a60251fa88215b2221e78830001e30501771a20200060ad88200085727024801228a0302001df01301126a87e87f0251fa88005005d22220d05b0040f91fd01a8810001a20f60060530540561772110201e00ad8800001781af1a305005d1eb22220d1a905200420c87f00024801385701201124b1a617b1b21e00251ec,
0xb414b1a60250471fa0ba8012420190ad88a00003003821a2041df88900003222721704a04903f03a2360e12020190360f70e505505602517b88800087786724801201124b28c27087d28a03004e0498831dd1de1a28851e11e20b414b02525b1fa88622722b1a60470ba8012420190ad8870001de0120110251fa1e21ed09d0130a804d1a605005d1381391e705b8840f905225401916b1fd0ad23388600086787787d24801228a0498831dd1a224b28c1ed1de04e27003009d01385701126a,
0x9080b00028c1f01df1e01e71ef1e41e527b1341360bc1b205200e1ec28420508609109613f89000020b20325a80a00085724801201127023586788a01500f2662262171b51dd1de1e780804c04d2191e01e20021fd1fe01a15988c80916d0ef01d05625788e0001e30500c480900017b1b201d07f1ec0940fd88c0002482661dd0152171a500225b21901f04a0468060df1e10410ba0b400580800086785724801201127087788703221722701388820a1e11e28892021dd1de2361a204e05d,
0x1de1e21e10112170321e724b1582430260201fa1ce1f81c717e2331820b41bc04112c1da8970001e21e12708572480112170322261e701b01224b1f42000161df1fd0041d60bf2731c71e41172820502432691a928405289600027085724801121703288e01b24b28c09b0121fe80a04a04903f2190db0e01e001d0191fd8942368950002191e022628c1f409a01689089327d11405b05d0f98940001e01e71b21ec80b05b0f905811205228415200e8922058930000860911238920001a21ae,
0x4a04626f0e80308961dd1a214889705089a0410e910c01d0200521c71a989b00026f27001b2480120e80308961dd1a289705d05085701189900820521525b0190160ef89a00085724801121727001b0120e803026f8961dd1482261a205b89705089805d1e103224b2101d61c70cb2820161ce1ba11906389900024b28c1ed1de27003201b85724809b0120111ef1e523e05c2861340411ac0160541e925b1fa1ce1be20511b08489800085722626f27001b2480120e80308961dd1a205b148,
0x1581e61e71188a100026f2702480120e803089e1dd1481a21de01185780a1e21e101324b02502025b1fa0ad22423c05b1c70b41ce18204111b1da06c12c8a00001de1e21e12481e51e823e0c115804125a0252051fa23c89f00024801101285780a1e10132702022000321df25a1fd00427380c2241171e71d60bf1c71a905289d05089e0002480121e21df0ad1e71e101385701124b1580251fa1c82840ff26e89d0001e41e80bf80c00088e01b8572480120112702262171e70328951e2219,
0x1488a305005d2270320a813805b8988a00e90418a40082050ad25b0190160ef8a50001dd1a205b14880a1e11d62100ca1c70161821811ce06b19b8a400001b26f2702480120e803089e1dd1481a21de01385701124b8a20322270cc0580161bf25b1fa1e90881001cd12c05b1c12248a300001b26f2702480120e803089e1dd1481a21de01385701124b8a12270cc0580161bf1fa1e90881a91000551cd13112c26e05b1c18a200026f2702480120e803089e1dd14801185780a1e21e189f8a0,
0x88e01b85724801201124b28c27089b09d8a58a880a8a61e21dd1de1ed2041a61a21fd05005d0042272210a80191380ad05b23b2108a90008a589b88e01b85724801201127024b04903f28a0e103203a22721a1df2042591e01fc0208a705e05d17880b1e624418f18e2958a80001b217b1e82768a700024801385701201127080a1e11e22041a61df1fd14d00403027380c89e1171c41ad1ea8a600024b28c24889b09d01388e01b85701201127004a04680a26f0e81e203089e1dd1de1ed1a2,
0x501c52270190a81d21381331e705b13112c0718af00024801101285788e01b8a98ab27080d80e03004e0492008ac1df1e11e214e1a60251fa88215b2221e78ae00023528a0e80320422020e51b501680e00024827001101285780d01320a26a20303204c1df28a1fd0308031e000487e87f0251fa88220d05d0561728ac00024804a04d03804728520a2160cc2020e604e1e11e20161dd1de0e91fa0b402023c0ad8ab0002262171e703204c04d2191e01e21fd1fc1de1df80720003080d000,
0x20010d00504185d8b50001e51e42700320dc8570ea01d17a0418b32030bc1e18b40001b085724801227024b1df00585d03014a2892778b300085724824b28c09b0120111ef27023588e01b8af01500f2662171b51dd1de1ed1fd1e021904a0462558b08b101f0260ca0cd0418b20002171de1fd1e021904d2261e71dd25b1fa16705b1ce17f1801d40728b10001e41e528b1348b000088e01b85724801201124b28c2708a980d09d8ab8ae1dd1de2361ed1a21fd04e0498031e026b1a600405d,
0x322261e78b201224b80a1e11e28b91fd1df00c2001a416880c27303001904111516a2961170db1f827d18918505b2430840681918ba00024801101280a1e21e12261e780f81020003029b00c16a29c27300a11705b0501518b900025a00416a8100001e41e580c0bc00480f00085724801121704d2700322261e70122180dc8b525a2000370ea80a01d1e11e21a32430410df01917c8b405c8b600085724801121704d21824b28c1f409a2700322261e709b1ef01a27c1e41e51340528b4037,
0x8448c300027085724801121703222624b01a01b27c1a41b02181e41e526d0020011090528c12030c008e05412e1950628c200001b21824824b28c09b0821941b307e1f10a418b19c0728c10008b28572708bb8bf8c00008be04d0382028bf0002480130120118bc81128a0302001df1fd00481015c1e48be0000320392020e803081100001a01b1a40dd03203b20a20200c03021a8bc0008b28572480120112171f404d8b601b0168ba0372001df1fd00481015c1e48bb000270857248011217,
0x121de1fd1e02261e72171dd1a280a1e18c61158100520b404181225b0160260ee1580508c800020516a00881200024801101280a1e11de1fd1e01dd1a222605b1e72171e41e523e1090410528c50c12860540161bd1fa1ce24d8c60000110121de1fd25a0042051a423c0191fa0cb0168c50002708572480112170322261e71a201224b21825a8c326d0481b11150b410d0930520502848c40002708572480112170320dc1e02261e71a20120ea80a01d1e11a32430410500df109019052054,
0x1a21e489f1c123e10928605c05405b0410161bd24d1fa1ce8cd0001de1fd1e02480131dd1a227024b0dc14c03203b03925b22780a02505d0581e11581bf1e808c1b18cc0001dd01b02414c25b8130008c01dd1a22480122701b60112361de8b285724b2262171e705b03204d8c21fd1e08c48c826d0481158101cb10d0520b40501e12841eb8c91fa0891be12d12c0768ca00024b8572262702480112170328b21150521e71a205028405b01602617a0191f828228107123a12b8c9000248011,
0x81200803d0ad0e40198d30001e11e01de0120111e51e80c11580040251a41fa01923b0ad8d20002480110121de8131fd1e024b28c09d0131dd1a22701b61ed2368b28570320a88ce26d0481158100b48d005005d10d1381e78d10001e12480122701b61cb1dd1a21de01124b8cf21221305805525b20f10d01602604f0c92810198d00001e705b0522841eb18228d11c17e07801612d1fa0898cf0002480110121de8131fd0131dd80a1e18cd8100b404181224c25b0168ce00080a1de1fd1dd,
0x22705d0588d61fd0e91bf0251e91fa0881008d703b1a905510d04f12d12c0738d80001de2480120111fa1cb85724b20a1cd26e1c311e8d70001dd1a20582480131de01201101a01b0242571a425b1fa05517a8141e10070af14f0208d60000b40ba0048140002488ca0138c01dd1a22700110122361de8b28578131fd1e08cc8d122705d8d303b26d0481158108d00b48d40008c01dd1a22480118ca0128578138cc8d122705d1de1fd1e08b280a8a31e10398d21158100550b415802525b16a,
0x1500f2662262171b51dd1de1e703204d8d91fd1e08da1158100528151fe80a8dc03e0b48dd8de1fa0071f80190200cf8df00001f0261f81af0861eb28207a07b1051030748de0002261e72181b109308c12f8dd0001fe1de1fd1e02261e71dd24c0cb01d01f0ee25b1fa8092051580078dc0002482661dd01521700f1e10b40418120cb25b01f8150002480112171e423e16e0410190cb8da00001a27c16e1e48d90008b224801201127024b8c01dd1de2361b61a28ca0138d404d04704e803,
0x1a01b27c0dd03222705e1a61b22788e40008df8b28572480120112702262172191e70321e21fe8e280d04c01a1a427817a00d1b201d1a20db05003010d8e30002480118578df2191e21fe1e02702170322261e78b201224b8161fd80a1de1df2000300db01d8e111505227d21c0fb1521b28a728405800e1ec04115f8928e200024b28c2480111de1f409a8572191e02261e709b1e589027b03e1118e10002191e001a01b27c2782181b200227b8160008b285724801201127023524b8d8,
0x8ec0002488e30138df8b20120112708e48e52278ea1dd1de1a21fd05d1e01a68eb0008578b28df8e58e62480112272708e30138e401223524b8a62020301b528a21a03a1df2042598170168191b218e05d1a200d16a8180921e71331980798ea0001ec27681809419913326981900016a16800e8180001a51b117909505d1b28170002480112270121e51e805e1a61b21111e227820a01926d03e0e18e60002702480118b28df8e30138e485701203228a0dc0308d12008a61df26d1fd8108e5,
0x3688928a80e0e51e01e202520a03a8a727d05d0f68f100024801122701a0240e40440420368d62028f00008eb24b28c2488e309d8df8b28570120112700320a804c28a0308038ed8ee1dd1de1ed1a21fd1e01a605005d10d1381e78ef0002480130120112002521df25a1e11fd2441e00041a61a487f0190250ad1fa0078ee0001cb24801301201101a01b0241a40da0428ec1dd25b8d61a28140f91e105b2138ed0001a41cb2001df8010031fa0b11e100b2131542441d717a21102026314f,
0x18628d8f800008c08b13381b00001701e1e41c116c2610528f600024801201123501a01b01c0dc0322172270248132020301b521a0171df0ea04a03f03a2042591f981a1a51b109509208a12618923f8f50001e51e805e11181a0008572480120112702358b28df8f201500f2662191b51dd1de1e01e20028da1fd01a27816e1b28098f30008df8b28572480120118e38eb8ef2278e68f08f11dd1de1a21fd05d1e01a68f20008578b28e38eb8ef8df8e68f024801122701301227024b202030,
0x28a0dc03001819e8fe0001e81e51e41f40170181fe0dc0ea2750498fd0002708578f38f524801201124b28c04a04680a0e826f1e103001e01702a0cc0320a88f68f909d8fa1dd1ed1a21488fb0410cd8140b40250201fb25a2241d71c71ac1d90888fc0008f81181161e30581388fb0002001431f50048fa0008578f32702480120e80308f601e0110170cc0320dc02a1e124b2261f41e71dd1a214805b8f80410cd0b402684f1d71e310c8f900005b1e71e10c80201d60f000805020581b17f,
0x8fc2708578f38f52480120112359010301b528a0170181fe2181e225a2049020009008fc2708578f38f524801201124b2001df25a1fd2241a50041e701819e1f41f51e301328a01902a0491d21ad80a1331311ea06a07b0ff9010008fc2708578f38f524824b28c09b0120111ef1e41e58ff1dd1de2361ed1b61a21fd0491341c105b1e080a0522041e125a00414c0182861a70ed07d28d0581870eb1d69000002480112358fe03222720281a1b503a0170180ea8ff0001e40120118fd013,
0xfd13310106090b0001e122c1ea1d618718822f90a00018217e28d9090000181e71e10110121de1fd1e01dd1a21b603290601390704180216905016b0ed0529080000041e11e01de0120112060c823c0191fa1570269070000181dd1a205b1e70041e11e001190490504114b8021690260f82100500541bb9060000041e11e01de0120110cb20601923c1571fa0269050001e702a1d61c50cb1690419040008fc2708578f38f52480120112359020322020301b521a0171df2041e01e21fc903,
0x1a11491e300622205220c0bd2639100001f427e0171fe1e11e215b1691e30500fc90f00024801201127004a04604d03820a2172272021e11dd1de2361a204e8030580b414b0ba8140050251fa23b20e1c00e70cc01790e0008f385724801201127024b8f58fc9009031dd1de2361a21fd0491e080a2041e125a0042241a51e705b90821722701380205d05890a90b81c0261b90191d213313112c07190d0001de1fa0e223b03d20581c0000181e78571e020400424801224b02a1d61571d2026,
0xa513905c0ac13791700090d04c2700328578f390e24801201124b01a01b01c0db03004980320025e90f0249121e11e291401719e1f51440080209151e70552250f90500571a21ae14f08f1921332680839160001690560501a21ae08f19213313107a9150009131e705522225191400015b1692510569130008572001df2480120111fa8018f390d90e24b26a91001719e1f51e300322305216321104226305628491114416902000d14f1a205b1ab06908a12a9120001eb0891d991100026a,
0x91e00024801290d8578f390e24b28c2700a804c9169170320112001df1fd1e000481e91b1e127381f01328a0491ad1771ea1c42251691e791d0002261f41e701815b1690fc05081f0002480118f38572000129161df1fd00481e25a90d90e24b28c2700a804c91703224491804981d0130e61a10421e327319e22220d0182638010190f51d214f0521331311c20711eb11f91b00001702a1f581e0001f41fe01781d00001201128a0db1fe01e91800024b28c2701e41e51e88031cf81a1110e8,
0x85726a24b28c0a803290d04e90e26b8031b61de01b25e8010b804292209d02425b1fa15900392322320e1e32630ef9240001dd1a228c1ed05b0529091ab28406607c06713e9230001dd1a222605b05292014b1690200021f724000392200005d0500ef8200009092841eb92000090d8f385724801201127023591e2020301b50368890170e31e01e226591f0008578f390d90e24801201124b28c2702350320a804c91691791d0301b503628a9180181e22592501df25a1fd14a8010060191f7,
0x92922720a05d82192a00085790d27024801101291f23604e8f390e04926b8031dd1a224b28c1ed1de0a89251e182105d0509271fd0042210191d213382222613809d9290001e705b13112c07182200013901a01b01c25e8010ba0531370ac9270001e21e11692251e782100027003285790d24801101291f23604e8f390e04926b8031dd1a21b61de24b26a14901e01702a8209241fd1e080122516905b9209091d71eb0261af92500024801191f1dd1a28f327001223604914901702a82001e,
0x2250041e705b23992d9340002480110121de1fd1e01dd92a8101150b48d09330002481fe0130dc15404d25a20493200001e01702a0c982500004c04880a93000024803291803001101a01c8230c91fe0178240002702488f303291803092a85701201124b81d2000131df8231fd25a00424515c81e2521cb23e15421324401892c04f92d05092e0009091eb13213122892d0001720fa05292c00024801303003201b0dc04c8038ed8230008f385724801201127090d90e91f1dd2361a204904e,
0x5009d1389380008f392a27003293603082585793493524801201124b04c0480410ea01824c0132261f40cb8da1de0198121151fd1a41b016e81b05208e1e312e9370002708578f392a9349351e21e103224801201123628a2261f40188b62041df25a1fd21800404c23993600003224801201101a01b01c1730dc0db04d04c8030308231cb82182527e0fc05010d93500027003292a8f385724801201124b91803092e1dd1de1a28241fd1e09301cb23e8251fe21d01305d93201893304d204,
0x25805b1691541138cf93f0001cb0e925d02501825b15493e00024801101227085792a93820a93b8f393c0302021de1fd1e02271dd1a205d04826d21701381020403b0dc93393d00020a93b24801121701223523621a2028bf1df1b52040171e01fc93c00024801121793926d93a93b0008f027c93a00001a2480112170240e422701223628a2028bf03a03681a27c93900092a8f385724801201124b28c2700a89341e193593603093725223e1dd1de1ed1a20b41fd81000404d23982122605d,
0x1a40180190eb94500024801121701223621a8bf1df20494400024801121701201a93a1a400c21a03080320281394300024885701193821701322792a8f301227024b20a93b93c03026d0482021cb1dd1de1a21fd05d0581e093d93f03b2252041e705b0041691a401902a93e04216294005294113213122894200008926212b9410002841be0751eb06a0ff94000093d24801101227085792a93820a93b8f393c0302021de1fd1e02271dd1a205d0481cb26d21701324b82593e047042225267,
0x1127092a9382172279421e11e29439440302021dd1de1a21fd05d05894904e0b414b0040252391fa20f23b94a00024801193822785727092a9421e29440302021dd1a205805d0129431de1fd24b28c1ed1e18f309b1ef9458102049480b494900027003024801121704894703926f25d0179480002480112272021dd1a205805d0121de1fd1e22170130dc0180ce24c01903d94622420f0010082089470002021dd1a224b05b22a9099460002480120111e41e51e81c10c113425a00405214c,
0x85724894a0152268f301c25e05202b01b82601121701227023500f1b503220394f04c1e72661dd24b28c09c1ef16928426e1eb17e14205f28d1d914105b0a00c213d1e30a10f095000024801521726600f21825b01f0d804123e1b129708318017e11a06694f0002482661de1dd01521794b04d04c23e8260b90420d901f0d703f20394d00200125094e0002401f700394d0001e080120482600024801521726600f21825b01f0d703f04120323e1b129708318017e11a06694b000857248012,
0x1e995800085724801226e1eb1839570002480152261e701f0201fb1af91195600004903f0d70b601f1d60071fb95500027085724801194a0152170322261e72661dd23500f1b58f302b01201b01c9521e195304d04c8211668209540002482661dd01521721894f25b0b401f0410d89530008f301c01b27085724801194a0152170322261e72661de1dd23500f1b502b01224b28c1fe94e0490a920380694f04c80325e82605282728495000294d01f0201fa1a3911952000056054211827000,
0xf0cb01f25b1fa2050082422211d620404a04682816705811205217510a1e395c0001e505e0c182800024801101294a2661de9541fd1e02708570152170322261e71dd23500f1b524b28c09c8f302b1fe25501e20425a00422195580a04c23e2638028269569580a99590261fb1d79112840eb80995a0002482702351b523e1e724b28c1ef16d1af1e380926e1eb0c417e14205b28d95900024827023594a00f1b523e8570110152170322261e78f302b01224b9571af1310261cd1d712f183,
0xff07b0751308290002270551dd21b1b017a08b0250e425b03c2130c42050520580871299600008572480120112702358f394a01500f02b2171b503295e8da8250c91fe25f1e281520404d95f00085724894a0152261e70112661dd2178f302b00f95a1e195d04d04c82116682095e00095a1e124801101294a2661de9541fd2708570152170322261e71dd23500f1b58f302b24b95c03f04123e0b416680127405b82104684f1e31a707d28d84d95d0001e12482661de1fd1e00152261e71dd,
0x1e020a22721b1b000408b20404703b1ac17305205521317a25b02582b0001dd22701a01b0242570e425b05505603c0422131540c417a0520200582849621aa1a016408696500027095f02f2480111b801501285703420223620a0490481cb26d1de1dd2271d324b27c1fd1e081020403b11505505610d9600199620251a31af8291eb0ad82515304f05882a01817e23706a06912b9640001a51b180482a0001de1dd25b1fa2130c405205b2841be06506a0750ff9620000071fa0251af1eb086,
0x1285727095f0341d31b802f20201523620a04926d0481cb96424b96582b01922704725d96824405505925b0f501696900024801127095f1b803402f01501285720223620a04996404725d03b1d326d0481cb24b96582b0191de1fd1e01dd2279678290ad82501815315405d05825b20f0f502505217696800024801127095f1b801501285703402f20223620a04904810d1d326d1cb96424b96582b0191de1fd1dd2271681a300402515e25b0512138090c405b96211317103c9670001de1fd,
0x82c00095f04b96a1e28570402062042480112701b801501203402f2022360491e124b28c1ed1de1dd2271d309b1ef1e41e51e805e1c113405228496b1fd23c1fa0251550ee0581ca1c607d96c0001e12021de1dd24801122701201a0241fa2420c30581c607d07c22e1d996b00024801127095f1b801501285703402f2022361de1dd2271d324b20a04926d0481cb9649651fd1e082b01996920425a0042132440c416805b05d0588291a616002a03c20894005294113113222896a000248011,
0xe425b00303c20597100096a1e21e124801127095f1b801501285703402f2022361de22724b28c0a61d309b1ef04b04004920420696e04e80382105605d2570f613a1fd25a05123c1fa0250161a30cc1e61e70421c996f1d51b41901f21f301919d1aa08497000024b1ea1e919713022e1040fe06f06123812196f00095f04b96a1e28570402062040032480112701b801501203402f2022360491e11de1dd24b96c82c1fd25a23c2241fa1e70251b91550191d213382296e00001b0241a525b,
0x2f2021de1fd8102041e11b80152361dd2271a315504805d05815897301902a0e703911597422411620f00103c00820897500024801127095f03422705d01285702f2021de1fd97297096a1b80151d324b05b22a05228426e1020ff28d1cc9740000ce17c01897300097096a1e21e124b28c85727095f03402f2021ed2480111b80150122361de2271d309b1ef1e41e51e805e26d8031cf1c18281340522849711fd25a0048d21a401902a22a81c0250ee0181d806a06d18897200001a02421b,
0x5125d20e82d0190ad14f01897a0001b01d708e08b12e82d0001cb1dd01a01b1b00e415608e04204f13012b22d07106e11d97800097297096a1e285727095f03402f2021de24801122701227c1fd8102049761e61e705511811503b97700096a1e285724801101297097227c27095f03402f2021de1fd8102041b80152361d324b97502525b1fa2241a516a81200803c0e40190ad01802a25d0e20390481151cb10d0520fa1bd04f17e22d97600096a1e285724801101297097227c27095f034,
0x25d97d25b1fa20e0082331a42040190f50181c397e03b1a91e923111d83000096a24801227095f02f9700111b801585703420223697704e1cb1d397222797a0550591e71de2571fd82f25d97d1fa24b25b20e0081a40190f50181c38d71d01020ff1cc97e00082e0160190f597d0001e224804704220425800420e20823c82f0000ce0f701682e00027095f02f9702480111b801501285703420223697704e1cb97296a1e21e11de2271d324b2801681a310d02525b1fa9781fd00420415e047,
0x1009a16f0d013601383124a23610704905b0d201d24305e05413910e0ab13c0a30981b99830001e81e51e480f1fd27b0be01c0f305283100024b28c2700a80320348301e519f1e81e42482359800301b500f0100d01b628a81d1fe01d0f405e27b20d0049810001e51a819f1e81e424823410600f09a0d00131fe01e01d0f405e05c1371398270970ac0812211ac0a298000027024b24801101285795f0341d31b802f2270152021de23696a1e297097297704e1cb97a1e70550592571fd82f,
0x24b28c1ef1e51e483019f1ee24827023583309a1341e813601000f1df98422705e21a0350300a90498038321072172021e11e20520131dd28498704b0401ca2061701ea07d06a0750181c61d813f05809f15598800024800f16f0d205b0170f10f40259870002341b583300003504920a83200024b28c8301e519f1ee1df1e41ef2482702350340329811e19830301b50a500f0101340d01b628a8319840009811e21e124b28c2700a80320348301e519f1ee1df1e81e42482341cf10600f,
0x9a13405298d1e21e11a80d504610b05e2290f414c02308318a18b1bc1d498e0001e81cf27083024823583300f98801483424b28c1ef1e51e419f1ee09a1340101df1a88328350d003304b0401072020d70520230f205b98b83614d1701e082798d0001dd1df02d0170af0020010052060ae00302802415083600024801001427083000f8348350d70231dd0520d00331df24b0d502d0171ff0020010050832062070ae8270030440282841841b91eb98b00003103a20a8350000340320d0834,
0x12f9940001cd2301db99300002326c04e0d78380000800081dd1e101000f1df0f215705b0270ae0812331292100588370001e22060081dd1e124801401000f1df0d502d0170d304903a0d70231570280ae0052332182070449900001e81cf27083024823583300f98801483424b28c09e1ef1e51e419f1ee09a1340d003103a10705298e98705e10b1371390ac98f00027024823583083300f0101e519f1df9880148340d00312021dd14a8031e81cf03a0d201716f1e410705b24b28c1ef1ee,
0xb083b00015a10a00405120d99800016f0f410605b05410e83a00083024b28c1ef2482702351e41e51e819f1df1ee83300f01009a13498801483499402f0301b60d00319951e11e280f27b0be20905204622583900024823583300f0140d00310101e519f1df14a8341e483520a0d403f03b02314781a00920d99500027083024823583300f98801483424b28c1ef1e51e419f1ee09a1340101a81e81cf98d1e298f03304b04010720220605208099083702302c83803a9930ff1db1ea06222e,
0x4a99e1e61e727e11721e1120589a10002480100e12490211a52600b099f1451460098172219a00001df83b14d22181799f00024827024a8300348340131fe01d0d404304104c01e04503503283904a80699c1df99b21e99d1e316511729404f16199e0008302700340d404124824a83b24b28c1ee1df09a01004c8340130a70350321350bf9982992201e028e13119328907899d0001f60b21e00060b099c0001df99a1e316511729404f16199b00083b83a20d99805105211299a000004003,
0x2430bf05083d0008302489a39a401500f0c683c0009a327003203483983024b2488340132141fe2260c61df01e01d0100d50d404a04604d04180620b1dd83b2010061fa0161b11790df0211c586f9a40002700320348398302480350459a201500f2661fe0c51dd1de01e01d0b90c71e026025504c1a616714d8200299a30000452700350348302488340131fe01e9a11f41dd1de2361a20b90298201e02551a69a20008302700348342480131fe01d0d404304104c01e04503503283924a9a0,
0xc501d0040151e224b1f80221c522122026305b9ab1e31ad1c31ea17d1d125c06a07112a9ac0001e21e11a710c07d2989ab0000040151e21e115702b0221581f805d24224f21005b9aa0000450351e21e10342488340139a71f41dd1de2361451a20b900500483e0d203f04a0b623c0b70430d402e21f1e705b80221083f0001e21e101e01d0291c51b922083e0002488340130450351e21e103203401024a28f1f61df14d04a04d0d201d0d404183b27311783d1e721e22005d9a70001e21e1,
0x27083083983c83f2661dd03200f0c50150451e21e103404a04d9af1f60b401c01e0410430ca0d101f8400002700340352482661de1dd0b903283000f0c50151e20050041679ae1e61e727e21e05d05822020f11201e02b2420411fb0c724e9af0002700340352482661de1dd0b90051a516700403283000f0c51e29aa02e02601d1fa0d12420439ac01c02b27422126320f05b9ad17d17f0819ae00024b07d28d84d9ad0002482662700341de1dd0b90051a51679aa02e0261fa24203283000f,
0x452482661de1dd0b900f1e21e10050048410c784202b80122102e0268021fa1e705924220e8430000451de1dd0b91e214d9b18420001de1e20410430b60b72428410000040051dd2480151e21e10d602e15921f0221e71f826480224205b2109b1000248]
private def mask6 : Nat := 0xdff6fffdfaf94df09029040000b089f066070049128278105808001000060654009a420068002014a00411a9ca00000006d0fd0fadeca76f5ffec265fc15b1f84121122a0309e0c09e00f398aa7000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000cf1fef19600000000000000000000000000000000000000000000c000000000002200210200001040100480000408000000575510096801b00e0618840ac8ca00e0688c70022c800e06986100000000507110080484800000000000000000000000000000000002e00200000000000000000000810000668700000000000000ffb2109061b91d000a002d51c9bb00018083a001100002950c5c8de00002ffffff6dff000290001089240002d890054120000240800000000000000000000000000000024400000790000000000040000000424a000003b000000000000000200042020000000f40c56cec0679800000000000000000000000000000b5bfddda1c86004210b4b5812200e4ff5bc70095f3e4cf3b470e947f84424ac00e8400
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
private theorem batch6 : Consequence (([] : List Cl) ++ out0 ++ out1 ++ out2 ++ out3 ++ out4 ++ out5 ++ out6) :=
  extend out6 mask6 369 ws6 batch5 (by decide +kernel)


private def out7 : List Cl := [
(0x2420421000000000,0x300c6),
(0x40000000082040000,0x21000000000000000000),
(0x4c000000000,0x8000),
(0x4000428000000000,0x1000000000000000),
(0x400040000c000000,0x82400002),
(0xc000000,0x2004006),
(0x4010c0000,0x20100000000),
(0xc0000000000,0x400000004006),
(0x4000060041800000,0x9000000000000000),
(0x4000000041080000,0x8400000000000000),
(0x4100000041880000,0x8000000000000000),
(0x4100000041081100,0x200000000000004),
(0x400041008200d100,0x400000008000000),
(0x14011000000000000,0x10200000000000000000),
(0x1000104810480000,0x200000000001000),
(0x4008e048000,0x100000000),
(0x3000300088000800,0x800080),
(0x200000000c400002,0x4000000000000080),
(0x13045420051840000,0x100406001000020300c6),
(0x2000200020000000,0x40000000000000004),
(0x6000621000004000,4),
(0x48180000,0x10000000000000001010),
(0x89000000,0x2004006),
(0x1000100010000000,0x80000000000000000),
(0x4000020089000080,0x1000000000000006),
(0x3000240291000100,128),
(0x140b1104010400000,0x800000000000000c0),
(0x6000340088080800,0x14000080),
(0x42000e0041004000,0x100a6),
(0x60000080000,0x1004000014000000),
(0x41080000,0x140100000000),
(0x8000000,0x40054004),
(0x10c00000000,0xa400000000000000),
(0x42000000c210000000000000,0x8000000000000000000080),
(0x10000000400000000,0),
(0x90c09000000,4),
(0x600000006,0x4000000000000000),
(0xd080c000000,0x10000000000000000),
(0x100010001000000,0x10000000000000000),
(0x1000000090c09000000,0),
(0x80a0000000200000000,0x1000000160100000000),
(0x400000000,0x20101080000),
(0x40000010e00000000,0),
(0x100000000,0x2000a0000000000),
(0x2000000648000000,0x200000000080000),
(0x10608000000,0x20140080000),
(0x2000000608000000,0x200020000080000),
(0x30e08000000,0x40080000)]
private def ws7 : List Nat := [
0x372f428405004c0570ea01e01d2740ec0458321f71b806705a06680121e8340082262930171c70972e219b19a08b8350002842c22ac0ba27d2ec0df0ac15600f2492041fb0350371ee1742320f30b20171551e605c1c91b31ad2140b520d26b1b50778340000050042262322618010001fb2f62ad2f81348320002f71fc2ac0350372f42ec28427d03804b2fa00e29d0de1f71f80d62fb2fe16629101c01e02e0560450490d30e20d429000801f1802422e00622ae091090265198116073831,
0x9e14f2c083d00017812d05c83c00003503712f1342d22b905e2ad1ac2c583b00027d00f00e2ec2841f98380d200621c0171bb1c718f09719a09a8022e223f0670622411470a783a00008c08b1118020001f927d00f00e00500417e1bb1fe01722e21c00617905b0621868380002ec27d83183601400e0df8370008312f71fc1fb2f42ec2ac27d2f00122370df1f900f8350ed01901801c0eb21e29204f0041bb2632ad0562df83600027d2ec8312ac2f00120df00f2492042371f92f71fc1fb,
0x4b2c11d62ec2f02f40500570ea01d0ec04583e1fb1fc2191f916983f0d20082ad1342f820423f2410678400001f91fb0050041bb2ad01713421c2f800620417923f06483f0002ec27d2ac2628371d500e0372f00500ea01d0ec04904505700f0350332c404b2c11d62f42cf83a2190cd1fa00d0060d283b83d23f0670622ba23012d02200b2b917483e0002ec27d00e2ac0372f00ea01d0ec04503500f2c183a2191fa0cd0060d200d1b628406683c05b22e2421fe05a02217e2b80171c10a0,
0x1d500e00f2f01d62c18432371f91698440ed01901801c2de0eb2921fc0421bb0d30390060d484500027d2ac2628371d500e03300f0370352c12ec8432371f91692492041d62f02f405004c0570ea01e01d0ec04583a1fb83f0d20082ad2f813484400027d2ac0350378370332621d500f2c12ec00e2f02f42c484084221f1fc21916a1f984300027d00f00e01d0ec0560450490f428002284116416600d2da2428420001bb1f92ce16a2422da84100027d2ac2628371d500f03503700e0332c4,
0xc616d03b00c0672ad13484e00027d2ac2ec8468038481fb0ea24a2f41f923b0380332392231f71b806706284c0580ec0d72a102121c0c627384d0001f727d0121f91fb8498041750210270c629321c24627306621e28d84b0d704084c0002841eb1461471c129c08584b00020220413580400027d0121f91fb2841312041750210271b71c021c1e009409926b8490002ee22c23b0341f92c12198480001fa1fc22a8030002ec2ac27d8450130152f08460002ac0350372f42ec27d262837033,
0x4203d0ec2a10f60391318510191bb1c718f2e20a61ec1a28520002ec1f91b605b1312042251fa27d0121642ac2632840f402121d0c002828d0060d92261fe8500671c82be0a52c81a28510002ec2841c42d209e1ec26c19c14f1450768500002ec84627d00f2ac2ee23b1f916484e24a2f428403404b2c40e72c116621f00d80301d0420ec0f40490222802b32b12af1c884f00027d00f84624a2f42ec2ac05004c0ea0188038481fb84d1b61642190c405b1f70120210270e70c1034006223,
0x2a2ca1bb0d70588570001f71b81641f827d03803425f22b0e70160042f985600084627d2ac2628541d504c0e32ec0500ea24a2361f71b80671641f82f42842ee0d522c23b24e00500403401602b02c2770d80e70ec0fe17417604a01e0590262281c109009f09d19314d1ac26608a85500084624a2ec2ac27d00f84e8521fc8532251f923b03304f2230ea1f70181b81bc0678540000380342c423b1661f985300084e27d00f84624a2f42ec2ac2842ee23b2631f91b605b84f23922322c2c1,
0x27321e02885c05804716b85d0211f51e214620d1991a007785e0001ef1c025c07a09907d14485d0008041310dc1f085c00084624a2f42ec27d2ac2622848541d52361f71f81641b80678578581fb1fc1bc8592392472e101626304f0580ea80521e0041ee1e914f2e285b00002a0251bb29380500027d2621d503404b0e70e301c85900027d2ee23b01623921f03404b0e722b01e1fa1bc8580002ec84627d2ac2628541d52361f71642f405004c0ea0e38551fb85623901602802526384d293,
0x85b0532ac03604484603222327d1d80162632ee1fc22722504f1f81ea24a2f42ec2841bc0670600ff05b8620580e002721c27321e0280fc1fe1df1931950940771468630001fb1f81f701680417202721c27321e85c0288620002f484624a2ac85b03605303222327d1d80162631f72ee1fc22580686085e0198610002551bb2e105886000029329202580600085b0532ac03604484603222327d1d80162632ee1fc2272251fb04f1f81f71ea24a2f42ec2841bc0670600ff10505b28001721c,
0x530e70342498462f405004c00f8032192048650332231f71b80661f92842c20ac22c1fb0b021286602f2510171750c71e605a1b31c91212140b505c1b51b207720d26b8670002ec2841bb1c70972e219a8028660001f922c1fb80316922b1f70050042232ad0da03b1341bb05a02f1758650008462f42ec2ac28427d24a85b0361d80320530440162232631f71f804f2ee1fb1fc22522700880686086186302a21e27321c0270e005880424617217406706202d1f51461472e224f864000861,
0x2ac27d8640132ec0e70348462f405004c00f8692231f71b81f98682842c20ac22c1fb8030ea21280486a17506705a12312106605c86b0170c71e61f01b20280220c825486c0001f71f91d71060050280c886b00002f0271bb0c700186a00003303b8658048690002842c227d0ac00f0508462ac8640132ec0530e703422c1fb04c8032f42122192492112048650332231f71b80668670580ec0d72d802402f21b2732320670622971f205c2be2a81f11150942c31608680002ac27d8640132ec,
0x8030e703422c1fb86e1d50df2230161f71f81641b816986f0580ec0d72a10240c70c62738700002231f81f701622c1fb80486a17506705a1230fe0660280220c80c600427323286f0000508462ac27d8640132ec0530e703422c1fb04c8032f428400f86886d1640c41f702402f0272230c103303b00618f1bb1c70c60a60a000c1a21182ad08c1352e286e00086827d00f0508462ac8640132ec0530e703422c1fb04c8032f41f98692231f716986c0580ec0d72a10240c70c627386d000053,
0x16a03304f2230ea1f71b806705a12387621086f1560588740ec2a102428d0c70c60c82738770001fc1bc2231f71b805a06712327d0ed0161661f916a0b00130ac1568748750580ec2a102428d0c70c60c82738760001fc1bc1f71b80671661f927d0ed01601386a8738750001211550bc8740000ec1f71b80661f91fb27d01605c86b2800170401f08010280c887300027d0130e78070ed0162ee22c2f10420ec0f40248720000360340e780700027d8640138462f42ec2ac26205004c0530ea,
0x12731760c802887c0001fc1fb2231f81f701680486a17417202806705a0c812380106687b0002842c22ac2ec27d8640138078468770322232101f81f70448700ed0160b02f42122ee16a0f41fa0020240c822b2770ee0280252f10e62a70472461f08790031b60c38782d12e512d15405b87487a0000022771fa2c22101f72121d900716f0660db1011fe8782e512d15405b8748790001c82be20f09309b13987800027d8702ec2ac8640138070ed0162842c20b08462f48721fc1661bc1f9,
0x2231b61642252371d500d2a10180c00061b705b22e1fe17110a06105a88014f1a91ec0891a28810000a00a714a8800001691671f700900622322803918f18a06206123287f00027d05004c0530ea22c01802d1fb1d50df2230161f71f81641692ca0d70581bb1c72c909719387e0002ac2ec27d8640138078462f48700ed0168770320442231f71f887a1fb1fc1661bc22716a00304f87c05880486a87b17417202806705a0c80fd12327306523287d0000031fc1fb1f81f701616b2810270c7,
0x2842c22112ac2ec27d8640138078468840322232101f81f70442622f487d03087e2121bb1c72c900509716025e0c81382982f12f32a420405f24588500027d2ac2622ec2f484686401380787d03087e2842c20b08811fc2251f98822231f72101b816904f0ea01802d1068830582e105d06005a8741568840001bb1c72c909719388300027d0130e70308072620331d50182a604203d87f0ec02488200027d8640132ec0e72ac2622f484680787d03087e2842ee22c2f10420ec02487f1f81f9,
0x27d01301888904f0580eb1f52e18091b90240271c00e804780a24580b05a06112223228d2730c888d00010510a05e80b00006706010580a00020220410a2450678090000081fc1f81f78081731f31760660290c826122823204a0672e18890002231f81bb1c72c988300109716013725e01820d1381611991100bd04f0842281620bb8880002ac2ec27d8640138078468840322231f81f704487d0302f42ee8858080ca02d0181760de0032f11670e00248870001f800100522822b047808000,
0x3087e8840320442231f71f88902252371fa1fc0020c82ee0c21bb17302522b0180470de2282f10e00241678910611c10900981948920001841c00590981c18910002842c22ac2ec27d8640138078468840322232101f81f70442622f487d03087e0b02122118871fb1fc22700888888d0df88e0580e02e180a24580c06605a2321562738740c828d89000020417310500505c0dc80c0000081fc1f81f78081731f31760660290c827322823204a0672e188e0001fc2270081fb2231f81f7030,
0x4b22b00e2621d50340de0e301c29a1fa21923b1f724a1d82f42842402ca20402302c21b2732280492fd29b17f0500671f51c026526d1938960001801bb06703124117520480d00027d89301529d1f88462ac01423903804b22b2ec00e2621d50340de0e301c1fa21900429a24e23b1f71d82f421f27702b02c27a0e00fe2ca0491fe2d10262282350dd0661c109009f09d19310d1ac26608a8940002ec27d2ac26286401380789200f0161d50df89300027d2ac2622ec2f484686401380787d,
0x18a06206122e23205a88089b0002ec2ac25f2f001d8980370ec04527d0122180388971f916989901721c0061670221ba1c62b009619a89a0002ec2ac0372f001d0ec04505627d01289719218f02286618a23f0628990001ff2012061b61030692b622e0048980002ec27d2ac2622f484689301401500e29d23924a1d51f803803404b23b0de22b0e31fa01c21929a0048941fb8960310260e00492280e927305021b0f527a1ee0642308970008941fb2ec27d89301529d1f88462ac014239038,
0x16a0571fb03789a0ea03a89d89e0170c70358971302b916928406024105c2be8a018129b00417d04689f0661c108507f1468a10000062ac03803728404504989f0620661791c10a007f1468a00002841861c405b09e25b19e11608889f0002ec27d2ac2f001221903718f86623f24106789e00027d0121ff2012ed26f89d00027d2ac2ec2f001225f21803503789728421f01d0ec05604504989813089a1b61642191fa00d1ba18302289b01716300600b1b72ad05b23323f05c89c00018f1c7,
0x2122621ff2012ef1860ac06615315105c8a51fb1fc2ed1f71d62631e72a50450ea01d2742f506905e0bb8011561551580c80b20a91ba8a600027d2f001224905c20120403721f01d0ec8981032632e527829a8a500027d2ac2ec2f001203503789703825f21889c1fb1fc2191f989a16916a0ea05703a89d1302b989e0170c78a123f05c8a309e8a204904618117d0048a40002ec2841a219a07807914f8a30002ec28419e19807807914f8a20002ec27d2ac2f001289c1fc2191f925f218038,
0x2841698a38a700609e2a603a2220451810a41b014f08d08e1178aa0008a627d2ac2ec2f00128a423703721f01d8990ec8a81d62630df2780172938a90002ec2ac0372f027d01221f01d0ec0458a68a42378992490358970ed05713005c2041f928421801721c8a703327822200500b0060030dc2e52ad1ee0662742be8802bd14c07b8a80002ec2ac0372f001d0ec04527d0122371f98971698a30062b02380228a700027d2ac2ec2f00128a42492042842c22372111f90ed0570ba035037897,
0x8a40ed2490572048a613005c8a91fc89e8af1f71d61b80df0660172932d70450ec1e412501d10805a0622be80e2691a78b00001fb27d2ac2ec2f001224903589705713005c2042371f903728421801721c8aa0338ab2a604e1e41251818ad8ac1b806605a1082be06280e2691a78af00007f08514680e0002ec2841c419a09614f2e28ad00009e0a41b014f08d08e1178ac0001fc1fb27d01224920401d2740ec05e04504e1342222f80088ab00027d2ac2ec2f00122371f921c249204037897,
0xf60222290171071db09e20414f14d14208d8b500024a2842c221227d2ac2621ff2012062ef0691b61030ac1f921115123b0380332a52cc2391de2231e722c02705c1f78061fb1fc21c1000660dc2610042dd0c61ee8b40008972ec2842c227d2ac2620370350ba2f00128b000f1d52ef2181f72101641b88b102c21f1fb1fc8b21308832b903117505a06705d1560fd1550b28b300027d0570561bc0ec1e405a28b1252048b20001ba1c609619a8028b100027d2ac2ec2f0012035037897284,
0x1b78bc00027d0121bc03e0de8ba01721c8b900400321e0c60280211908bb00027d0121bb04d8b821c0e603f8b900400321e1780281f08ba0001ba1810220070c68b900002702519018c02205c1048b80001f81f725d1b803e0671bc1c81fa2b221e0288b70008b32ac2ec27d8b501280722c8b489728403203303a0e723b8a32f11f92a11641660f600d0a503919c1a41830a607814f8b60002ec8b38b424a8972ac2841d823921f03880725f23b8a301d2181f90ec1b616421904905b2b000d,
0xe60c62350dd8b903f1c009c14f2e28c300027d0128972ec2841901650220c62e78c20002ac2ec8978b324a8b527d01280722c8b62238b726304e1e41f81f78b48062772350dd0670628bc0ca8c01bc1c81fa2b221e0288c10002ac2ec27d01280703e0de0170e603f8bf00400321e22602804d1f01788c000027d0128972841ba18118302804d21e8be05c1bf20e20c1e814e27b8bf0002ec2842be1c220e0951978be0001c518c20e05c1bf80f0008bb1fa21e02802523c1900f700302103f,
0x2221e10427321c0270170e08ca0001fc1fb2bc1b90c60218110000582d718304000421e0280250f78c800027d1fc8100128072230320330e723b1f900c1661ba2d60288c70002392190381f923b8100002ec8b38b424a8972ac28427d8b501280722c8b62231f71f826304e1e48b78c11b60c205b8c41fa00221e2772350dd0280250660671f02b22be14a80e8c50002ec1b605b8971e427d01216603e0de8c327705f2931890170221048c40001f81f727d0128972ec2848c202702129321c,
0x2ea1f017d8d000002721c1fc24a81102120405f0c624600804d1ba02821e8ce20c25e13b8cf0001b21a509909826710e8ce0001fc05804e2d71830400080f70e80c60228cd0002ac2ec8978b38c58c72631d61f827d1fc8100128078b424a2848068c81e48ca8cb20405f0642462300081ba02821e2732eb21c0f80270ee03e1bf20d20c14c11a19f08d8cc0008971e41f81fb2ec28418100428f21e21c0281df1c60a309614c10f1380858cb0008061f827d01281120405f0642300081ba028,
0x2922d50042400562688d50001fb2062d32d400c21e8120008972ec27d2ac2622848b324a8d200f0161d50e42ef2181d823902c1f71f81b816403803421f0670621fb1fc2411bc20406617503188304d22b00418104922812e27305c21b2be02080e1c18d30008b324a8972ec2842c22122ac27d8b48c51fb1fc8100128078c71f71f82101d62638cc1b61640c316605b02729321c8cd1e41df8cf29603f2d704d8d102823c0082302048d08d200021e0f803e28620c25e13b8d10001fb181,
0x370ea01c8978da1f71f81d625f26316421e0df2a58d50198db00027d2ac2ec2f00128d301e21f1fb01c8972180198128d92371f98d521e8da0008d32ac2ec2f001c27d01201e21f8122180191fb0378972840380f90468a38d81f900c1642ad10a10b2040668d60da09e05a14914a14808a8d90002ac0370388d32ec2f001c27d01201e21f8128a30f90462180191fc1fb03589728421e1698d58d70570560d18d80001bb13018f1c700a2b90a28d60a414d08d08e11b8d70000da17c0598d6,
0x8e100023c1c60968e00002ac2ec27d8978d38dd8de0128072620320331d50e723b0181f90ea1b616403d03e2012252918a31fa2b021d0298df00024a1d823903880725f23b01e01c2de2188121f900c0ea0fa1fb1fc0191b61642242ad04605b03a10a0ce0d106700604117a8de0008d38972ec27d2ac2620372f001201e01c21f1fb1fc8db00f1d52ef2181f71b81648dc0570561e40e028b20418212505a8dd0001f727d00f8830310c90040051838dc00027d2ac2ec2f00128d301e21f1fb,
0x8d08e60008978d38dd8df8e42ac2ec27d8de0128072231f78e30c28e500001802d0e48e40008df8972ac2ec27d8d38dd8de01280722326322c04e1e48e11f81f724a8062350dd0668e221e2d50042e902d0ca0192950e00470272291c10901931952500738e300002a0291710e40188e20002ac2ec27d8978d38dd8de0128078df2232632842c22101f81f724a2122621ff2012062ef2a51e70691de2cc1b61be01822c2118061fb15105c2be8e002921e2dd09502717206206614507f074149,
0x2ef1d50168972730c90312400661f61932500948e90008dd8d38972ec2ac28427d8de0128078df2231f71f82638e18e48e51fb1fc8e71640c322502729629321c03f2d705804d1e48e68d109109014c11610f0778e80008e51fb8978d38dd8df8e48e12ac2ec27d8de0128072232631f81f724a2848068c81e48e621e2d500418126805f0642eb2302950f827301921c22980a10a8602a103e03f1201bf8d105920d20c2c31198e70001f724a02a02929880502510a86023c05f06204d008230,
0x8a20901bd2862d105920f18b1ac02307f1948ed0002ec27d8ea00e0142ac2621d50df0340de01d0e004903829d1f823b0450568972e32ef8838eb01f0262bf21e8ec0002ec27d8ea00e0142ac2621d50df04903829d1f823b0450562ef89729321c8a21830900031931670960231968eb0008972ec27d2ac2628d38dd24a8e800f0161d50e42ef2181d82398e40291f71f81b81640ea03821f0e30620671fb1fc0468dc22880804d8e90d32310412042cb8ea0001fb0671f727d2ac2622ec00f,
0x29d1f81f72ef1d889728423b8ed1fb1fc8ef0d021905601c13021e2bb8f00008ed1fc2ac2ec27d8ea00e0142621d50df03829d1f823b0340de2ef89729916a0578838ee02621e2d58ef00027d8ea0142ac2ec00e2621d50df0348972ef03829d1f823b8ed1fc0de29916a0571302b91fb1f71d82938eb1801832bc1252d821b05904602318b8ee0002ac2ec27d8ea00e0142621d50df03829d1f823b0340de1f72ef1d889721f2e301d0e00560450491302b98ec2191fa00221e1801bb02621c,
0x26828b8f70008081fc1fb1f81f727d22827322b04d1bc0e906006702612e2400652040dc8f60000570560ee1bc1e402b03110b20412517f05a8f500027d29d1f700e0141308832b903102617505e06005d2888f31080661800dc0058f400002c27a2e00040dc8f300027d00e0141d50df2ef29d21f02b02c0e00e41ba1c61850560450490040030961fe1308831be2708028f101f02621b1b700205b23523d05c8f200018b1980590701af8f100027d8ea00e2ac2621d52ec0140df0340de038,
0x14c2700460920710700721481430590571808fd0008f02ac2ec27d8ea00e0142621d50df03403829d1f81f72ef1d88978f21fb1fc8f78f88f524a0e40e302302c04604d21b2281bc27306006712012e1261fe05b8f928b8fa8fb0e00418fc00027d2ac2621d51c31eb20d09126d1368fb00027d2ac2622ef2841ef1c009909414c2700728fa0002040650dc8f90001f71308832b903117506005d05e1098f38f80001fc1fb27d00e0140df29d1f78f48f524a0e402302c21b0088f60491e40e0,
0x2b52db00d2489000008972ec27d2ac2622848ea01400e29d1d81d52ef1f70df0340de8f08fd1b68fe02e2e301c0e41ba21f0081fb1fc0d00561301922b92bb2b703117005c23f23105b8ff0002ec8fd1b68f02ac27d8ea00e0142621d50df03429d1f72ef1d88972842191fa1fc00221f27702b02c0e00e41852b20561fe2d11301802351ac05905c14a23380e05b8fe0002ac2ec27d8ea00e0142621d50df03403829d1f81f72ef1d88972848fc02e2e30e41ba1c618521f0040a30961fe0d6,
0xe70ea03d9050002061d61e71f71f922c2f10ca2a50058080c80f20299040002062018072f02230320e70ea03a03d2db12c2482b60049030002842c22121ff21120127d2ac2622ec2ef0ac15100f1be2061f98ff0150138072f08979011d61241e71de06005c1881032be02402f25322c1fc0c60941f120d25a90200027d2ac2622ec2ef00f8ff0150138072f02238980320330241699001fb1fc2d30c600890100027d8ff0150132ec2ac8072f02230320e70332622ef00f89728422c2f103a,
0x27d2ac2622ec2ef00f8978ff0130159020189031f71f92011be8140290c82f08070309042842c22121ff2110ac1511d61240602061de05c2be1e790690803d8130240272561f129e0801a190a0001ba1c60968140002ec89727d8ff0130152ac8072622ef00f9020300189031f72061d61e79062f09042842c22121ff2112010ac1511240601de05c2be1be1f90f20290c88132f30270400e69080000950051012f20622261450410800741a12e28130001f923a0eb00503d0c80f2029906000,
0x90d2232842c91bb1c728625e09729c11290f0001f91ba1920030172260020010c790e0001f927d0150138072f02620320331d50e700f90c1fc16a03a03c86990d00027d0150320332621d500f1690130e78072f022c2f103a0ec0ed16a02f2a100d0e92480392da90c0002842c22111f92ac2ec27d8ff0150138072f08972122621ff2012062ef1be00f0ac1519020300189031f71d61241e71de06005c9041fc8140290c80050951c290a0472cc04d22812827306622710104127f0e890b000,
0x2ac2ec27d8ff0150138072f089790b90d2230e713091491320405f24591500027d8ff0150132ec0e702f0179110e603f9140001f92e81bb0242a30020010c603f0032299130002ac2ec27d8ff0150138072f022c89790b90d2231f71f92f104e0412f30ef91180804a0e60170ca0222ca0c822b02504d0ed9120002ac2ec27d8ff0150138072f089790b90d2231f71f990e8150020010050c70c801702890f24991100018322600381500089790b13005c2042ac2ec27d8ff0150138072f0,
0x2ac8072f022c91291689790b90d1e42231f71f92842490ed20404d1259180249190020010050c629f00380a1818161b014e08a0872a014c13b07091b00020e09b1f18160000242040dd2d121a00324818106200727e22905c03f2be1c009b9190002ac2ec27d8ff0150138072492041f790b8972841b91901c518720e1bf19705c9170ca02221a1f10949180002040010052cd29f14f05b0740751459170002ac2ec27d8ff0150138072f089790b90d2231f991503e0ed0ee02f86a1bb002916,
0x8ff0152ac2ec01380790b2f089790d22381992002f0178189219240002042772498178190001b91c520e81800027d8ff0150132ec0e70e603f89728419728627511411506f9210002ac2ec27d8ff0150138072f022c91291689790b90d1e42231f71f928491b8172772350dd0ca12505a91e0240270e604791f1fa0c802828d8142be17d19720e9200001f90c70c68b900391f0000ee91c04d91e0001f71f90020010050c70c80258170002772351b919080f02891c00027d8ff0150132ec0e7,
0xe604a92a00027d0130de1fc2231f71f90159280242f30c60400080e624822902700127323a0c80588f69290001fc1fb2231f79272492458171732581bb05f04a12012e0599280001fc1fb20480c17580a05a1249270002ac2ec27d8ff0150138072f089790b90d2231f71f922c8199250de0df2f103e8171252d11c81bc2b21fa0280c892600027d8ff0152ac2ec01380790b2f089790d22381922c1f71f991212592403e0ed0ee81702402f0270ca2d191f1c81fa2b20c802892500091227d,
0x3c27322b9300001fc1fb17217506705a12481a00002f03d1fc2231f71f927d0150170c700192d20220480412a24505805b16a23003c27322b92e0001fc1fb17217525805a12492d00092a03d9261fc1fb2ac2ec27d8ff0150138072f089790b90d2231f71f928492b20480c9270660240c600824880a06227e05c2be80e2a814914a08c08a11525a92c0001fc1f71f92492458171731bb1f306205804a04d23022822b27392b0009262ac2ec8978ff90b90d27d0150138072f00de929017914,
0x9322040172492450c78170642300082731ba0c80289340001fc0240c60082bc24805f06427e81c0002ac2ec8978ff90b90d9301e49261fc1fb27d0150138072f02231f71f92842c22120ec0ee1b992724924581705f0641731bb10610423004d0280220080c82730c722903f1e105981b1bf1cb03e2162171f515e1b40b793200020d20c14819f80e81b0009261fc2ac2ec27d8ff0150138072f089790b90d2231f71f992a03d92c02f92e0df81781a20220480412a24505804a05b16a228230,
0x14c08108a25213d07b93a00023516c05c05b2339390008972ac2ec27d8ff01301590b9350309361252f08079372231f71e41f92840ca10a00100505a0590c816e0292980272871c681419b05c1ed07c2be9380002231f71f90e00180ca0050c802929819005f2042459370008072f022c1f92f104e0e70322232e31f70ca0058080c819202993600090b2ac2ec27d8ff01501380789790d93400f0160df9350002ac2ec27d8ff0150138072f089790b90d2231f71f99261fb1fc93081c0e01b9,
0x8072f089726228422c93693b0320331d503a0ec1698a30180242b002993c0050c500600309a22824803980a1c718f0621470a524f2472e293d00093527d2ac26293b1d50188ff01503290b0338a31f91692ec8970130309360ec1bb2200390271688a209e93c0008ff93503090b1f92ac2ec27d0150138072f02231f793a0ca9380052040c824529805f93b0008ff2ec89727d0130152ac2f080790b9350309369370241e422322c2622840182e302d03e1ba1c62ca8141060031be270939092,
0x19325007493f14d9430001bb1f71731fc1f92451f306204d23022b27381d0009350181f92ac2ec27d8ff0150132f090b0301bb05804a2288072231f717389728406613280a9400291ba1c68140a319911093e2c39410008972ac2ec27d8ff0150132f00661320628072231f71fc1fb2841f625093e93f14d25924f9400002ac2ec27d8ff0150138072f028480e2a808314193f0002ac2ec27d8ff0150138072f089728403d04112e28605c25e2be93e0008ff93503090b1f92ac2ec27d015013,
0x2231f71731e41fb1f91b92bc12518102427f05a00416c2e10c806204d0292458d09470002ac2ec27d8ff0150138072f02231f793503090b1f98979450050c80291920588089460002ac2ec27d8ff0150138072f022393d93503090b1f91bb05804a22881d94420494500090b2ac2ec27d8ff0150138072f02231f793503017393d1bb0581f904a22881d0668979410de0df03d9432ca18b0c80259440008972ac2ec27d8ff0150132f006613206290b93503080a1f922880722328402d0291f6,
0x90b1f92ac2ec27d0150138072f089726293d9490320331d50e71698a30182b00ea90502903e0ec2e102480a8092482bc0040c594a00093d93590b2842c22111f92ac2ec27d8ff0150138072f08972122231f72109461e49480050c80291ba1c68140a314c09216013825e9490008979461e42ac2ec27d8ff0150138072f02231f793d1fc1fb93503090b1f92842c22121731bb9472042492451f306205f04d23029827e86b0080c827322903f1e105981b1cb21621715e15f0bf9480000301bb,
0x2011f71732350661bb2771f80c80280251061901f018b0242be04793981617d94f0008971e42ec27d2ac2628ff01501380794b94a1b62012352772f02231f70c222c1641f82372841fa16604d03e91c0240270c60c10e69218b903f20c94d28d19d09809c14994e0002be1dd07b94d0001f70c28072f022c1641f81b620123727d26294b2f104e0412570ef0c30221ba1c618919204a2280e60010070251730c82e40a104d1c205c24524406294c00027d00f0161d50df94b0008ff935030,
0x94b94a2f02231f795202f0c30300c222c1b62018972842f104e0410de0ef0170220e692118904a20e9530020010c19540002772461f02be14b2e520c95300027d2ac2622ec8ff01501380794b94a2f02231f70c222c1b620123789728494c1e495000200122503e2e30c102795120424505f05b1061040229520002cd19081814f14c0221130819510008972ac2ec27d8ff01301526280794b94a2f022394c1e41f70c222c1b62012372842771731bb23512506605a94f1fa94e2252e303e950,
0x9570010c116304a04019218a02d05b18d1241fe9580008ff27d2ac2622ec01501380794b94a2f02231f79551fb0c30241fc22525323702702f1f81b62018971731bb05804a04d2282968a222b09d9560080c616c02d06118b9570008ff0242ec27d2ac26201501380794b94a1b62012372f08972841ba24802805b26427e80e05f14d9560002ac2ec27d8ff0150138072f022326294b94a1b620122c95203002f9540e00ee01703e9218182770020010c195500027d2ac2622ec8ff015013807,
0x2ac2ec27d8ff01501380726294b94a9551fc2251b62012f02231f71fb0c302f1bb04d1738971f895881c1e42370270241642842bc12516c05a05905b2451328d003f02d0290c895903e92120d20c11919d2c31e595a00027d2ac2622ec8ff01501380794b2f02231f71f889794a1b62019551fb0c395881c2841e42370272458d00290c802d18102f0241331c325405c0a31a62a21b09590002ac2ec27d8ff01501380726294b94a2372f02231f79551fb0c302702f0241fc2251b6201897253,
0x81c81e2bc95a00116303f1b705b24595d0c80291928d004d95e0002ac2ec27d8ff0150132f080726294b94a1b68979559582231f71fb0c381e2bc02416423702795a00116303f1b705b2451811251f820181c1e402f1fc2252842dc2ea02d02910a05a05995c03e9212a320d04d11919d2c31e595d0002ec27d2ac2628ff01501380794b94a1b68979559582f02231f71fb0c381e2bc02416423702795a00116303f1b705b1e402f1fc22520195918d04d95c00020120424505b05f27e81e000,
0x5096300095f2052032002842c227d2ac2621ff1de0380b99601fb1fc96122d2832822ef9620002061ff0692e621115915215b08f9610001ff20520320029423421106915915215b08f96000027d2ac2622842ec8978ff0130152f080794b94a1b623720195e0320331d61640e78a32b00282d62251fc00d0a52f12480ec2a105b02f81e80a1811b114720e29e08214f95f0002ec27d2ac2628ff01501380794b94a1b62012372f08972842231f71f81649551fb1fc0c322502402f0279581e4,
0x15901d2342792121699642132b90641571070680b124115b15c0aa96800095f2032002052842c22942112ac2490b915903423427927d0561c70971be1ca2150ab96612618f12905f0ae0bd15a9670002050680632ba15d0b696600095f2032002052842c22942112ac2490b915903823e2790051f923421227d04b0d61f721329d2180ac1529639642b90641571070680b124115b15c0aa9650002002e818e05706812c9640002052942790051f904b0d620320004905604518f2c705928517b,
0x2842c295f2052942112032349622792002ac27d2ab96c96d0108071e324912b0af15915b0be96e0001f923b03823922380696d00095f2052002ac0370350f00f103805712b96c0000370350560f181f00095f9622792052942032002ac27d0120131ea23e29201e96901b02610229306829d18696a00095f2052941f927d0132ac01224903823b20323e01d01e9622792921ea96596796800e0e00e501a96900027d0120132ac1ea95f20320523e01e2941f924903823b9672002842c22110b9,
0x15915b26e10b0b408f0191522181f782201182006306423b21e97417f9770001fc23115c0a882200012617f05f9750001f720320027d0490562fc1800be05912797400020006806012682100095f20520320027d2ac26223497100f01101694b23e0360340de01e10206806012697200095f9622792052942ac27d96a96f96e8208072f024922396d81703097100001001b29282000096a95f2052949622790051f92ac27d01401500e29d1d82492921f70380340d60de04b01a0e196f00096a,
0x6397c00097796295f2052002842c22ac27d9782492430140af21197a2ab24581f97997b0002032002051591e312b15b0be97a00095f2002059782431f927d2490141e39779721fc1fb9622ac0370352f096c2c10f10682aa04f0571b82e31f716b0cc0210030c69790009779721fc96295f2052032002842c22ac27d0360380340b90f02c100e28810b0de8210ad24115915b0b39780009721fc1fb96295f2052032002842c22ac27d0120131ea24923f0380340b982122f2411f921101e01c,
0x348212842c20b92032009801fb1fc96124110b01e9810002ac2842c295f20527d0122490b926297f1d500f00e96096898000027d2ac26297797e00f01194b0de03497f0009779721fb95f2052002842c22122ac27d97b97c1e32492430140af21197a06897d2452230601f71571b80b897e00027d0140370352f02c11b801b04e04f1f728a97d00097b9779721fc1fb96295f2052032002842c22ac27d0360380340b92c10f001500e29d2880de1f71f88210ad23b24115b15928c0b4975822,
0x20b8292e898805a2c698b00003404513907e2768290008232091a213c06d8280002e81910579880001b81c420a82700020923b20b1a313f06e8260001ff2011778250008232091f920816913c20a82400027d2ac26295f20020597f0320331d500e00f9820f00340351e324303a1f912b23b06801018682300027d2ac26297f1d500f00e03303295f2052032002842c201201324923f0340b98219810192411022b41fc01b03b03a29496029217e98200095f2ac97f03220527d01201323f249,
0x1fc0d004e0580450fb0f31392740220740671ab99200027d01301221f0cf01d01e04e04f98812505a99100082327d1ea01301223903582b2082212071f706c2091e72a52cc0450cf0fb0f31391fb1fc0220742e61ab99000082320913613c06a82b00026382422198e00027d1ea01301282320903803482682a25f82482820a06a16920b8290cb1fb21f2de01d98b98d00003403827d1ea01301282320900e29d1f820727127206d13f82a00082303803482620925f82482582782820a06a169,
0x1fd1d31d420982820a06a1692601f81fe1ff05a9951fb0cb04905611c11d2a99960001fd27d24d1d21d31d420401301221f2de0cf01d98804905611d2a999500020427d0130128232091ea98d23903582b20806c06d2372211f720799200e10c2721bd13f1ff9931fb0d004e0582d90fb2d001e99400082320982b06d13f06c20820427d01301221f0cf99101d01e04e04f1ae98819013a05c06001a0861a899300082398d27d1ea01301223903582b2082212071f706c20982798e9909911fb,
0x1282320924c20826a1361d120706a06b1d022213e1cf0ed01e2de11009999b00027d0130122391fd24d1d21d31d482320982b20806c06d2372211f724b2071da1fe1ff1ce1cd1cc10c27299313f1fb0d004e05811e99a0001fd27d24d9941d21d31d420401382320982c9980480511dc12012e1fe1ff05927c11f1f820b05629d1a310a06e01d1aa15008d99900099482c27d24d1d201301282320982b06d13f82606a27299600e9980000550541dc82c00082382706627d24d9941d282b208,
0xf601782f00082d1fd27d24d01301282320982e1d21d382c82b1d482620806d13f20a06a27226000e0191fe1ff1642b405711e2a999f00027d01382320903803482a82482b82806c06d20a06a16401b28911b13a07582e0002041fd27d24d0130128232099941d21d31d499923999a05204399c1f924c20826a1362011d12071d01cf0ed01e01c2de0eb21e1fb8d529d04f99b82d00027d0130122398232212251f71f81da1fa1fc0021ff21e21f1bb2d101c01d05619199c00027d24d1d2013,
0x27d01301223982320982b20806c06d23722101b1f71f820721e11b1fa07507622513a05728e04c1401fb2720d001704521c1172932261f483000082d2041fd27d24d01301299f1ea0480511d21d382c1dc1d41201ff27c11f1f8056218]
private def mask7 : Nat := 0x7ffdfd7f3de5bcdbf005716c35fb7ca9e127c20000a80c0907c870040329298103c28a010011057de0872040066002034202416b7fe0200005fe67b0d8feec3eedfae4273fffff9fa022292a14b08c0c238002214867000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000034003100310000ef1fef114000000000000000000000000000000000000000000041000000000002200604000002000200482820410800000141c810205fa500e06882108688400e06882720000100e068827000000005010010806a00000000000000000000000000000000000000040050000000000000010a000200e649700000004000000fbf02e0630211f000a242d5bef9092813b02d95a00000a212c5ca910000967ae3ffcb7000290000008200002d89015c8040002c89015c0000000000008000000000000a240000003800000000200280080008200400003b000000000040000800040004000000900c46dee0679800000000000000000000000001000a5ee9beb7fc68f4600bc75812200ffffffc70095f3e4fd7bc70c95ff04424ac00e8400
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
private theorem batch7 : Consequence (([] : List Cl) ++ out0 ++ out1 ++ out2 ++ out3 ++ out4 ++ out5 ++ out6 ++ out7) :=
  extend out7 mask7 369 ws7 batch6 (by decide +kernel)


private def out8 : List Cl := [
(0,0x8000000000000000000040800000000),
(132,0x2000000000000000),
(0x82028000000000000,0x1100000000000000000),
(0x2060000000000000000,0x1000000000000),
(0x6000600900000000,0x400000000000000),
(0,0x1000000000800),
(0x20000000002060000,0x8010000000000000000),
(0x8080000881800008800,0x200000000000000020),
(0x8000000085000000000,0x20040000000000000000),
(0x86008000000000000,0x440000000000000000),
(0x8000000090009000800,0x10000000000000000),
(0x3001100000000000,0x30000000000),
(0x6018000040080000,0x40000),
(0x104200400000,0x40200000),
(0x6018104200080000,0x240000),
(0x400000000,0),
(0x10000,0x2000008000000000),
(0x8020000220a09080000,0x10000000000000000),
(0x80a0000201a09080000,0),
(0x800000400000000000004000000001000000,0x2000000000050000),
(0xe0284200a00080000,0x8000000000000010000),
(0x40000000000000000,0x28002000000000000000),
(0x800000400000000000004000000001000004,0x2000000000010000),
(0x4001000000000000,0x80000000000),
(0x8000000000000004,0x4000000000000080),
(0x8800002080e080004,0x10004000080201000002),
(0x42080000001800000000,0x180000000000),
(0x8000000801080000,0x10014000180000050000),
(0x2040000000001002,0x4000000000000000),
(0xc0000000001080000,0x2010000000000010000),
(0x2001000000000000,0x20000080001010000),
(0xc0000000001080000,0x30000000000010000),
(0x10001008000000004,0x20008080000000080),
(0x180000000008080000,0x20000000010200000),
(0x40000000000000000000100000000,0x30002),
(0x2000000000000000000000000000000000000001000000000000,0x1000000000000000000000000000000000000000000000000000),
(0xc02000000000e0000,0x24000000000010000),
(4,0x6000000000000000),
(0x40001000000080000,0x80000010000),
(0x2001000000080000,0xa0000080000010000),
(0x428004200000,0x10080110000000000000),
(0x210422001000000000004,0x84000000000000000),
(0x20010000000c0000,0x80000080000010000),
(0x40052200100080c0a0004,0x80000080000040000)]
private def ws8 : List Nat := [
0x2181c011e29007a0662640ff12015d0fa01901a05701e0d500931306b1d01d80ac83200030f2a12708301e431707123200e2aa00d26323314223406e29628100922931317a2640642200082ce0c28310002a100d26c00e30f23303503131631a28631231731431031107123406e31526417a0c20088300002a127000e00d30f23322731931b25d80131c21c05382e26f23228c12e1e32311e22421e00140dc82f0002a100e00d25d27080131c05325b24924d01722022224782e0000321e4801,
0x83330f2a127082f8301e431707107023200e2aa1e51e600d26c2338340550541c029007b1201150570180172c12430dd01983500083330f2a127082f8301e431707123200e2aa00d26c23314223406e2962810090142291762e40170572b61208340002a100e82f8302aa2701e41e51e600d26326c30f83231205505421812211e2901de0660ff1dd0fa01901a01e0d50091db31326e06b05b26511922204b24a8330002a100e82f8302aa2701e41e51e631700d26326c30f233831055054,
0x13404f0c419d0ac83c00030f23315d0542a106e07919d04f24a2731ef1f01f183a0b90b80b71730bb16a83b0001c61c723d83a00030f23312e13806e0761aa83900030f2332a125f2202352d019a1410730701aa12e07683800012222912011905b30f2331c02a10480562b111e23106e0662d01aa1be07607a1388370002a100e00d82f26326c27030f2338301e41e52aa3171e62320700718338353120550541c011e29007a07b06615d11501801702224411122407624818b0190090db836,
0x2a100e00d83e22f26322a27030f2338301e42aa28c30e2322562c622483f0002a127000e00d30f23382f26c83621c04c0521e41e52aa1191e61221c022905b12083c83d12e2b107007107b04811513418b01704f2a983e00023323106e24215f01401207621383d0002a183621c00e2aa2701e400d82f26c0521e51e61221de1dd22912004c11905b2281ee28830f2331c02632640ff01901a83783805411e0660fa01e0d50e70091db1ed26e27283923207007107a07b0c21be15d1150aa83b,
0x23384100a00c2420ce2311892961d107007122818b8018428431420520482b18440002a100a00c2820543180cf0282ba84300030f2a184100a00c00d00e24223118923221f0ce21c3161768420002a127000e00d30f23383e22a22f26c83f21c04c0521e41e52aa28c1e62320700711211231cc22905b84083d01713211507b84100083e30f22a2a100e83f21c2aa27023328c23222f2c622425606927c00d26c04c1e41e51e612312105b22922d0ff21020f11d11b04f2c1058056838840000,
0x30f2a18442841f800a00921c02f31423417a23531017600e31221100d2338460c62230082fa0c50398022e484717b84900022f2c68020002a18442841f800a21c02f00931030f3142340c62230c517a23523303714108313f04700d00e2112fa03919b0942480191761c01d62e70151882f32ef2ed84700029804a08313f84600030f2a121c8442841f800931306822e00a02f31423417a00e31231021100d22922b0c92230082482fa0c517b0190390370562ed1258450002a127000e00d30f,
0x2a100e00d84c03103225d84d0002a18442841f800a00902f21c00e00d30f23331431031207323417617a23584926c22f84b0170140121152f611108308a13f04a0c622324c03904719b14409484c0002a100d84926c22f8442841f800a00921c02f30f31423417a31084584a0c68470081cf84b0002a100d84926c22f84522e30f8442841f800a00921c02f31423417a23531017607300e31231321123305604a1cf0e413f0080150870831ab29106b01c1810072482fa24c2970392f884a000,
0x23322a22f2632ac30e28c2328022562248550002a127084d1e484400e00d85305505403b0383182632ac11e2d88540002a127084d1e484400e00d30f23384f07207323406e10600931017a2358512638520c62230080c52640392f985300004d04a14113f08385200030f2a127084d1e484f23400e00d06e07207310600917a3101e584422722e1e68500c611e2230080c517b04703784e85100004d04a84e85000030f23313914207184f00030f2333133140682341bf17a08323513f84e000,
0x30f23326f23228c3041e31e01e285b0002a127084d1e41e500d85826c2271e600e25d85530f23384f07207323406e10600931331017a06823580313f04a0c621522304724c85a00008708315e8030002a127084d1e400e00d30f85784f07207306e10600a3128568580008552a127084d1e484400e00d05505403b0383182632ac11e2d88570008558542a127084d1e484400e00d30f23384f07207323406e10600901431017a1762352e48520390c60c52238560002a127084d1e400e00d30f,
0x12412722b85f00084485a03803b2a100d85826c22e22785584d1f72701e400e30f23385d13914323207007107c25b24c1152232242740170160ea2971f205c2fb1f41f61f52752af0c922b85e0002a100d85826c06884403803b27084d1e41e52271e685500e30f23307207306e8031061be19506485c2de0ea0150120fd85d0002a184484d1f700e00d30f06e0730721061f627503885826c22e22785501a01e1ab85b24c2232242742971f205c1f40c91f522b2af85c00084d2a127000d,
0x27084d1e400e00d30f23385886300a00c24225b2312322961398640002a127084d1e41e500d85826c2271e622e00e25d84430f23385a03b03885f85e04a21586213914323207007107c25b24c2db11522304e01801718322b2f42ec8630002a100e00d85825d27084d1e41e526c2271e684485a03b85f85e04a03830f07207323406e10686001486124c0c622386200030f06e2a127084d1e41e500d85826c2271e685584423323285b28c15322b2282af86100026c22e19825e0ea2f1019860,
0x2ce06686e0002a127084d1e400e00d30f23386c2262272630591c01b707a07113f86d0002a127084d1e41e530f2331e68651c007107a13f86c00086404805284403a84d1f72a12701e41e500e00d30f23307207306e1061f627586721526386a86922a28c2328022c186b00022522680425323286a0001e611e1c00660871be86900012012805980500030f06e0728640522a127084d1e423305685207180428c86522a86700022522622715080400084d2a127030f23312028c22b8650002a1,
0x1b71c007107a13f87200084486403a2a100e00d84d2152632f90362701e41e530f2331e62b811e1c00661171be06b07a08615f15a13808c1e313e1e28702c124825a01a0ac2c587100084486403603a2a100e26f1e019001910a2ca2c987000086404884403a84d1f72a12701e400e00d30f23305686d22a22f26386e2250591b72328022532a32751f686f0002a100e00d86404805686d22f26322a84403603a27084d1e430f23328c23207180213f1412d722407a18414406c06906d08a161,
0x27084d1e400e00d30f23305403b3182632f980522a22d8732af2320591b787800086405284d2a127000e30f23387425f23519a07080628c87522a87700022122022522622725380600030f2a100e25f23519a0702212208448640360e603a27084d1e41e500d2331e61198651c01ee2881ed2722a22512240ab2fa19b87500086405284403a2a127084d1e400e00d30f23304886b86f21526387222a87323228c1b70598740008022c18730002a100e00d84d2152632701e430f233871226059,
0xc2422932761f91fb1fc87c22a22f0ec87d00030f2a100d87887700a00c00e24223180727084d1e41e52931e622086405284403603a2331191c01ee28887926d2502721ed0e70d902901802b2480d827d22428328720680804621511e2f92ba0662cb87c0000c713f0a480800007407110180700030f2332a127084d1e41e587887700a00d00c2931e68640521c084400e2422761f91fb1fc23129603604886f2152b811e2631a02300660741522d707a1900282ba87900086405284403a2a1,
0x23387e13828c22b1e32ce1c11e21ec1eb87f88024d22424801a0e519b1e90ac27124e8810008642a100e00d87d25d04884403603a27084d1e430f23322126f1e00dc01a2482242b580888000084d2a100d87d26c22727030f23328c1e31e21e41e51e622b1c184486403a00e07423518f13d1e026f24d2220ac24725e01787f0008642a100e00d87d25d04826c22f22e84403603a27084d1e430f23323207125b24d13f2d722407a24801901a1ac0e501587e00084d8442a100e00d87887700a,
0xd87d25d04826c22e22784403603a27084d1e430f23388287e88113828c1e31e28832d78801d52c101924888400084d2a100d87d26c22727030f23388287e28c1e31e222b8811e41e51e686400e25d04822f22e84403a07423518f13d1e026f2c124d2482220192471d50170160991ad0940ab15f2da8830002a100d87d26c22784486403627084d1e400e30f23300a00c24225b23123280713828c8801e31e28820002a100e00d87d25d05627084d1e41e526c2271e686404884403603a30f,
0x30f07107019a8862331920452320432c12488738872a127820104020288904888b22b80a14811507223406e2bd17610600988d00007c07b16080a0000488862a11cc88a0471820c522c21f2bb2d088b0002152b825588a00030f0712338868091a802a01e0e588900007a07b14580900088630f2332a121203184f19206e29600a88700030f2332a100d27084484d86403a87d26c22788403888526f23228c1e31e21e00dc0da01a88600084488403887d86403a24d24c2248850008642a100e,
0x1a80d308d01d10610308889200030f2338862a123207188788e00a00c2422931cc22023122a22b29689004d0430d61420521201190561ee2502882721ed8910002a188e00a30f24223129623200c1cc22a29307188723388688f1d31422e705211e8900002a188e00a30f24223129623200c1cc22b22a29307188707023388627804020120280a14914810404504c0522c821511e2ca2632cc06688f00030f07107023223388619219a04304587388d2262271cc2632f905980a2bd11588e000,
0x23480b00030f2338862a125f19a2200732d010d8980008860312a127820120204089130f2332c189504c05221511e2632300662992be8960480e619a0e90222d41a989700026324830f23388611706b2d68932cc1a701306e2968960002c12488860312a12782012028918928940162bd2292f90ef2cd2e500989500030f89319717623489400030f2338862a10092d01002318930008860312a127820120204089130f2332b71960092d021f22027a2310c829619f22213c20b17c20a02a208,
0x8862a100a00c24210023189f0008860312a127820120204089130f23389804589c22a22f8731d226322189d0662bf04880b0092d02c423122429617c14815a02b06c1021bd08e89e00011f11c06989d0008980458860312a127820120204089189722126f89a04c05204821511e26323006611706b89b2b02bd1ce24700389c00030f23388689328d1a70f807306e2a910689b00030f2338862a180b0092d089321f2311e00c829619f1e22221481e317c1ba02b05c1a81bd08e89a00019717a,
0x21f08822822917a15d1622bd15f0642bc8a600030f2338862a10090132e410e8a500030f06f2352a123429617a0098a400088604c05211e2302d38a30008a089189f30f89e23525f0458860312a127820120206f07423326f1e01e21e314f2292bd24722200317c8a12b700902b1062962662d413c15a06415d0888a20000520481ce2b08a100089189f30f89e23525f0458860312a127820120206f2338071d289322b10823417a04c0522a921511e2b80f90ff26306602a2cc8a000030f233,
0x89189f30f23388604d29e04329419218d8a907423506f05225f29c2cf05604a2d12222d22b02a82a62b50e21062960a40a60171401140978ab00089189f30f2338868a71d31922e706f12e8a903303a05211f2150612638aa00088630f23319284f8a48a900003305211e80c00089189f30f03104089e07423525f0458a622a22d22f89d26315b0660902bf0488a413c8a700089189f30f89e23525f0458860312a127820120206f0740402338a08a22c12488a38a413c0990908a524210619f,
0x2211172c12992592be3082d62a91008b10002a18ac00f01130f23388623525f8af2b717a23418e13c01709910e8b000004530f06f2358860312a127820120204001100f28d04c0520482152b88ae22a89d2bf1d215b2300650632b00910900f811a19c0172e201d0e38af00003105221504804c0458862a127820120230f01100f28d23380c1192300631178ad1001082a90730f830805b1568ae0008868a18a32240052a68ad00030f2338918ab8aa22522622726305a05915a14f06e8ac000,
0x2292f92cd2e58b500030f8b32320712a18ac01107019a0452c187388600f23310d23403127820120204004c04880c8892302990bf2d62be8b40008860312a12782012028ac00f01130f2338b089810d04506e8b280b3132b72210250218731a80f708706205b1528b30002a18ac0118b089804504003100f04c0520482152b88b122a89d2bf1d223006606325911a1182742e21f31f28b20000310522b82152a18ac0118b089804804c30f88600f23310d06e04527820120280c1198ae230063,
0xf88628d8b880407180b0482252270701560592322330400458731538098b90002a100f01130f23388606e06f10d8b80002a18ac01130f23388604d29e0430230212ea19205223506f07125f24718d29405604a2d12222a82a62b50a40a61401041050978b700030f8862a18ac01100f28d2338b52ea1920330522350712152b825f18d0530482b08ad19322a09115b8b60002a18ac00f01130f2338860312782012028b323207007119a10d0452348732c18b480b2b70c61760082bd0170c1,
0x3080dd02c8bf0008862a18ba01000b30727820120204030f2331d210822a22b07323406e10000a8bb8bc04c05280c1191200632a51908bd04503c14721908c15d8be0002a100a30f2338862a90dd0f80f91a902605b08c19615328708f8bd00030f80b1762218bc0002a18868ba00b30f23301010806e10000a2340721d222b22a30723517a04c05280c1192152b80632a51900990901628bb00030f2338862a18ac01100f28d8b78b68b88040718b91928ba0002a18ac0118b78b680625f30f,
0x540350552b83182af1300990901628c400030f2338862a18ba00b0103078c222622a22b8c104d0430d618d0d723207105219212011900a0110561ee2412882201ed2502728c300030f1d21cc2328c20008862a18ba01000b30730f2338c01d318d0d72320710521cc1922152b822a00a80c0cd06003a2592c18c10008862a18ba01000b30730f2332780402012028be2320700711cc22a22b80a1490452c18bf1761482348c00008862a101000b30704c05280c0481192152b80631172592a5,
0x10b0158cc0650f801780e8cd0e789d0458ce0000660632591182741f31f20fc8cd0001d288630f2332a100c10b0152298c30540558c615d01c08c0d51b801205b0f88cc0008868c30352a12782012028c50400540552b830f23311e1192300632af8438c91308c680f8931081000120f805b1521b60878cb0002bd80d80e80f00030f2338862a123106e2d010d8c90000120240d380e0000f60f901580d00030f23388610c2d508415d8c600030f23306f8c422922b14f8c500030f06f0748c3,
0x31830f23311e2302af8438c91308d28931081000db28d0738d30662591562231de2b98d40008868c601c0120f68d30002308c30353180548862a12bd8d08d10662b48d20008c303531805430f23388610d3130e806406226380302310b0f70158d100088680f8c68d00008868c30352a12782012028c50540552b830f2338cb22a1d200c8c914f8ce00f00929615a05b2ad1180428cf0008868c30352a12782012028c58cb22a1d200c8c90540552b830f23314f2292af13004031828d15b085,
0x22a01030f2338860db2c702006310b8038d90008c303531830f07406f8c422922b1508d80002a188630f2338d618d00c8c30540350552b83188c912e03b0382af2d822922b1bc1501b928d29f08501b10b8d70008c30540350552b831830f2338862a12782012028c58cf04c8d422a1d200c8c914f2292af1308d500f00929615a06505b8c615901b08410b8d60002292a122a1d200c30f23388628d31315b06505b08515915d08c8d50008cf04c8868c30352a12782012028c50400540552b8,
0x4826d8de0008dc30f8da2328c30540350552b831811e12006026d2590572c18dd00030f8da2328c30540350552b83182338861d30408db22a87380204222411b2560698dc00030f2338861d30408da0718c30540350552b82af8438c907023231880a1151351342bd2c80458c21780dd2c125925a05d0028d31758db0008c30540350552b830f2338862a18d88d700b0108c218d10822a22b27806e11e2af2011008431302028d904c1190638c60120f805b1b61520878da0002a100b8c222b,
0x8c303531805405530f2338862a12b88da2320700718df2af8de84300b0108c210d22a06e11e1208e02020602012592782c113204f05707b1348e10008c30540350552a18df8de00b8c222a11e01030f8da2328860712b82af84323310d23417604c11906306e0701d380a2a50401771342230458bf8e000030f8da2328c30540350552b822b2302dd1821832238df00030f8da0712328c30540350552b82338862a12af8438c98dc2022012782b118a00910d2348dd22a8022231830c6060,
0x4713a8e800030f2338861d38e58938c210810028d22a07323412f18f8e62282af8988bc0450362a913d0f91a908f0251158e700022a30f2338861d38e515308709415213d05d04526d8e60008c30548e12268e405a0598e323021b2a78e50008e12268c28e22a100c2258c303531888630f2b428e28d0701568e40008e12268c28e22a100c00b8062258c303531830f23388619f14f00923207007110d28d2532a423415600105a18001701211524710c0a68e30002a100c00b30f06f8c98e2,
0x8c21081002348e617a0362a90f805b05c11a8f100030f06f8e52330382af21a22822d1538f00008ee8c98ed8ef0002a101189f8ee00030f2338861d38e52a18ec03225d89800f02f28d12f8ed0008e920b22830f2338861d32a18e78e82af8980458eb0092d020a27a2088ec0008e530f23388628d10d13d0730948ea22a22f1bb8eb00030f2338862bd16011508f8ea00030f2338862a114f19f00928d10d8e68e90008e530f2338862a112f13007228d29f00f00901b26c0d210b215049085,
0x2a18f801100f8f78f90008e526c25d2150450512db8f80008e530f23388628d10d2348f60382db24c03a2230c68f70008e513624904524d2db2c187300205129911e8f600030f2338861d38e58ee8ef07423506f12f8f403202f25f8f500030f8ef0748f38e506f12f2358f08f28938f18f40008e522a22f1bb8f300030f8ef0748e52338861d38ee23506f12f8f025f04513d2a12bd24722224d26f1e01e21e31bb14f22e11f1bc05c09915a1600948f200030f2338861d38ee25f0458e512f,
0x28d90023207007124d13689810d03c03a02f23411d17622d2bd80a11590100030f8862a18e52331d38fd04425d01100f28d8b812f8fe23525f8ff9000008f002f8ff0008e530f8862a12331d38fd04425d01100f28d8b812f0418988e905802f22811d8fe00030f2338861d38f52320700718fb8fa8fc8c98fd0008fb8e588630f2a18f903202f25d13600f28d8fc0008e52a100c01125b8fb00030f0710702322338861d38e52a189804587380a1152c82bd19b0dc00f02510d1a80948fa000,
0x108fb28d00b8e525b8b807110d2341769058f703202f1369060008e504404125213622403a24d9050002a190101000b8e530f23388610807223418f0119029038bc17a23590400088630f2332a190100b01010806e1008e507212f8c222a02e03603a2a913d0f809415305b05c11a90300088630f2332a190100b01010806e1008e507212f8c222a1d303b02f03811d1f713b2281f615327508709415213d05d0452542520a990200030f2338861d38e52a18fd04404125d25201100f8b8224,
0x13890c0008e58862a111f04e03a2df2e12741f290b0008e530f2338862a190100b0108c222a9042320700718fb25b10d23417690790902e90a0008862a190101030f9042328fb23307110d90607000b2341768c222a8e525b90703603a1d328d8b89052c10bf90804814708304921511e11926930b0660dd15202c05b0f89090008e530f23388621d1a801e02a0e590800030f2348b88868fb28d2331d38e513624904504822024d21d2221a80c002590700030f2338861d39042320702a1901,
0x1201f490f00f00926c29605e13903604913891008b08915591100030f23312e29613903a8e513b10613d0980921401580889100001208e530530f2332a188690a20220127812e1dc18d10d28d13b90b90d2522232242741f290e04e03a2e190f0008e530f2338862a113d24d26b1d009405e15808510b0151a21db01426e2f00ca90e0008e513b30f2340731203052332a188690a20220127812e18d04a2ce90c21d04e03a2f22e12741f290d00030f23312e8e515815708506414631308c036,
0x23290a2028e52338862a120127818a03b0382af12024c22805f2232241a10cc24d05d04e2ce11c9170008e530f2338862a191500c0118ee8fb18f01028091600030f2338862a191406e8c910d01091500090a2028e530f2338862a191319227820103289800b01010828d23412f8bc02e91400090a2028e530f2338862a191200b01018d28d27812f20102f9130008e530f2338862a191102f12f12e28d03200f25d91200090a2028e530f2338862a120127812e03b0382af30522822d1f505f,
0x2fe19991d00030f8869162328fb23391910d06e23428d07090a2028e52a120127891a13618a24922026e1db1dd1de1b522e22f05e91b0570531200d70e104e0170121d417910c0a600b24591c0008e524d22222400230029a11f91b0002a188690a20220127891930f9162328e503b0382af24c22d1f52242741201f424d1f204e03a0d72e191a00030f9162328fb90a2028e52338862a100f0100092e726c8c925d22f05e91819227803220191900030f23388691702f03218a91800030f070,
0x25d8ee2952962762011f92781fb1391fc0360489210df0de01b9220008e525d30f07123306f2961390480748f312f03b03891092100090a2028e530f2338862a19162320708fb91910d28d23406e91f19227820103289813600b02e17692000030f8869162328fb23391910d06e28d0708e591c02f13624930203203422018a91e0e130c05787391d91f0002a100b30f23388601701211524710c2450a691e0002a188630200b8e502f24922003430f8fb28d24d22222424724c0160512e32fd,
0x20220127818d92300c23500b25f9220e00480de0158e506f07412f0360df01c13803a8f326f1e01e21e31bb22e92505692421d0831ac14609992600005e22e11f1cd06105f2232ab2582229250009232a188630f23392007190a20220127818d00c23500b25f9220e00480de0748e506f12f03a13d1161ec1eb1e927124e24f30d0ac10e92400030f9200710748f38e506f12f03b02f0382af13b30521a2280901589230008e530f92007106f07412f23590a2022338862a100f0100092d02e7,
0x2a100c00b2302298e52338860171152f530922091e2472960f11a20a702324610c0a692a00022923022b8c28e21511b42a100b8e530f23300f00926c25d29622f13903604813891008b9290008e530f2338862a192007423506f07112f92292392728402e1f800a0e017a03223425f10800b9280009239228e530f92007106f07412f23590a2022338862a120127818d00b00c25f0e003603a0480df13d0de01c92624d22224701702126c9250561d71cf0ac92700088630f2339200712a190a,
0x1512022012781920742350990901bb25f13b03992e0e00360481380df0de08401c14092505692f0002a100c00b30f88623319223525f00f8a90360480df0de01b92e00092822b8c28e22302298e530f2dd92c1b415192b03b09909007414b92d00022b8c28e22302298e530f23207026724c22f2232240cc30106a15415707b92c0009282dd22b8c28e22a100c2302298e530f23388614f1b415120203b20127892910d28d8f313b08510b01592a0e119403608c13892b00030f07322b8c28e2,
0x13210d13108781300081023328d13210d08707313113603d81200081020e20527b2798028110002a130f8e59332262278c226c2678e200f23228e8100002a192822b8c200b00c9309319320320348a92ea9330009312a192822b8c200c00b30f89825f23593200093092822b8c28e222902f2dd1b492c93100092822b8c28e22a100c2302298e530f23388692d92f23207007192c26719204104222f11f2f906a15415707b93000092d92822b8c28e22a100c00b2302298e530f23388614f1b4,
0x81022f26c81100d1f322a1e127804220120220393c1a323320493d00022f26c00f1e026f8022742fc1f22e293c00081003f03003e12022f26c22d11d81100f00d01126a0502af22a8122eb1b20b193803d24b26922000223a9392c01b006018793a28980230a30602c93b00081003e03000b0170af2471c40a821793a00023c22f22a1d316c06123b25693900081003e03003f12022d2af22f26c11d81101100d00f81226a05022a1160658132c01b00662592242b22892e20fe25630d938000,
0x1e11e026f8022242b22562e29430008100af1d90b20b30bc16b94200081094003f03003e12022d11d8110502af22f22a1d318a13200a21e10d15015b0941de15c1dd0611db25926e2230a90c394100081003f03003e12022d11d8110502af22f22a00f0100092b42d018a0d12202332c002b01f1b018c0d02e706603d18726218b02d02408224510f1120a494000081003f03003e12022d11d8110502af22f22a26c01100d00f93d93b93e2332c012c09109615b93f00013209121e15b93e000,
0x1f22e281400081003e13222a00994715a09408709313128f03d0d494800081022f03f03e06c06512603d0d402b01f0fb94700081093f03f03003e12022d11d81105094427804004220189d20220394523320494600081003f03003e12022d11d8111f322f22a1e11a300b1e026f8022242742561f206c2e215a00f0092b42960ff0662eb94211694500081003f03003e12022d11d81105022f22a9409412332c02eb1b094328980229b25923b0600661d912623e0ad0bc16b94400081022f22a,
0x10806e0750771b228910729b2590600612f11a62b32ff95000081003f03003e12022d11d8112af22f00f0100092b42d00d106123102b1b22650a222429b94f00081003f03003e12022d11d0502af22f22a94b94681613709509015b94e00022f22d22a09109615b81600018a00900a93e81500081003f03003e12022d11d8111f32af2701e41e51e61e794a2331e894b0008100302701e400e00d22f22d22a1e103e1329488141a429201a0f506c09315a94a00022f22a1e026f802224274256,
0x94e03f03003e12022d11d8110501f322f22a1e19512332c02eb1b21b007912d04295281428980229b25923b0600661d912623e0ad0bc16b95300081003f03003e12022d11d05022a22f9512c023394e1b207912d0422eb23c8112af00f0100092d094f0b09470a216829b0af28995200081094e03f03003e12022d11d8110501f322f22a1e195027804293d20104020289d1a300b8142b42d00662312ee1162eb94295100081094e03f03003e12022d11d8110501f32af22f22a1e11d394f814,
0x81095603f03003e12022d11d8111f32af22f22a1e113218a07a07e00900a13110b81410d1ea1e92719572eb20023c0ae2a016d1ff0b50b61fe1692770b126195800022f22a23223480217e22406c06525795700081003f03003e12022d11d8119532701e41e51e61e79552331e895600081003003f03e12022d11d8119532701e41e51e622f00d26c00e94e1f322a1e11c10769542d08141a429201a0f506c15a12706e09304c12a95500081122d22a2310a22eb29b23c2891c30af954000810,
0x22d8140f481700081003f03003e12022d11d81195a27820120220395d23320495e00081003003f03e12022d11d81195a2782012029561f31e195c2eb1b223c1da23f0be1c820728a28380229b0a395d00022f22d22a2328022242742561f206c95b8140f295c00007107023200f0100092610ff29600c01715f11507c95b00081095603f03003e12022d11d8111f32af22f22a1e19582331b220007d2a09598141ff1fe2778022242b22560f406c95a00081001000918b0d103d01f0d0959000,
0x81025d03d23022b81929d0022c30cc01b19125c0a581a00023022b2232240cc81900081003f03e03012022d2af11d1f381195696295e00e2701e41e51e61e79631b21e820007d1322a007a96113100903d18b8180008100301e103e23323207013281707a00913118b03d96300081095603f03003e12022d11d8111f31e19601b220007c07607d2a09610102d02ee0a229b0a12b21101130229620008101e18148171ff2771fe9610002312328170102d096000022f22a80222425606c2741f2,
0xc81c28d06d96c26d03d96881b1a11570992d510d01221d0e103a96e00081005423396722922b14f05023015103f03e03010010800a20907215005e96c20827a81d22325229a03d0aa81b96d0001b681209109914b96c0002302290ca2f781d00081023305005423022b2290301e100c1e028d26f81925229a03d81b0aa0c90cc00281c00081005005403f03e14414614b08681b00009708814696800081022922b2301510301e100f0100092d018a10000c1e026f81a06d2e90f0016967000,
0x23808107f12b14a09908c03d04497119e00a0ae1c223b17f2d23031119720001e00af26f1c20c923a97100081096e2eb23c03e0301b181823011e05422922b15103f14f20220127896796f1001080ae09308716c16d09b09c0b509d96881b16709908c09f17497000081081803e03023011e05422922b14f20220127896796e2eb23c1b100b00c0af21e16c09a23a0ae1702421cb2600940b106d1b31710b496f00081003e03081823011e05005422922b15103f23314f20220127896796d00b,
0x82100081005005425229a03d81b0aa0a20c997900006e06f10810d00c82000081003e03081823011e05422900f0100092d025d27623103d1fd2851fb1f91850d201f81f00081081823022b2290301e103f03e15197222d22f1502c008b14f20220127897381e2eb9751001081070120930e113212a0369760001e097126f22380297500007228d10800c81e00022b22d22923015122f2c00092b410006d1e026f80281997300081081822922b2301510301e103f03e11e05405096e2eb970080,
0x81097681f03e03081823011e05005422b22903f8202eb1b197b1a31082020750930872011072789800ed1a597e97f23b9810002e002882298000005081823022b22982197997f00023c16f97c97e00001c02427e82200081023c03f0ae0121651940ba09f07817297c00081097681f8202eb23c03e0301b181823011e05005422b2291e100c1e00af21e26f1d91c30b20bd20220127882125229a97903d1c51c981b0ba0780a21ca0c924097b00081081823022b2290302238190c905f0a11af,
0x1e11e026f2332eb0af1df27f23c03e81823011e05005422b22903f0ae16382129a98682325305e14d2e82362e69880001fa26e2761db1f91dd82300023323807f0c912b0a29860008100301e11e026f2332eb0af00b1fd28503e81823011e05005422b2291fb98498308098298500023c18616301509a23a0ee26006416898400081081822920d20c03020a1e11e026f00b03e23011e05005422b82125203d2ae20827a25326005e06d2e898300081023808107f0c914a27603d1f92ae982000,
0x5422b22903f1a598c25229a03d98d2d22dc0c900600824598f00081097698198a03023320482420127881f03e81823011e05005422b22903f0ed98b98c25229a03d2d22dc98d17d21f2c30bf02898e00081003f03d2dc2d203e03081823011e05022b0042d90530e102d2c22c30272e60f32e806798d00081023303f0302372b212b2e007610998c00081023303f03008008107f12b14a07607803d2d22dc11011102898b00081003023320482420127898898598a000202203824000810030,
0x8108180301e197699022d22f99182626f1e08250098202eb1df99327f82700022f23022b22980225322381921f06c0cb82600023c23022b2298250090ae82310825307523b16f1651640a099300023022b2290ed0ec02300f10710807582500081081823022b0302332c01b00540502681af23799100081097681823003f03e03011e0509812331df27f98e82398f23807f81d12b06706a07607914c9900008100309769812331df27f98e82300a98a20482420127881f03e81823011e050,
0x16614e09b09e08216e82a00081023305005481823022b22903f0300ed0eb17d21f99808023808107f14a03d1ae2d22dc8290cb99a00007f06206421482900023323022b22915506a05e14e2562399980008108272332002a003e0301b107b07a81823011e05005422b22903f81f98a1df1ff27f1fe2779968230c922323825214d03d06a12914e0798280008100308272332002a01ff1fe2771fd28520482420127805005481823022b2291fb0ed0eb17d82121f2762520bf1f903d01d0d0996,
0x8102332eb03e03081823011e05005422b22903f28b9840e299801707f21682c0008108280302332048242012788272002a003e1b107b07a2eb81823011e05005422b2291ff1fe27799a1fa0ae82a08023808107f0c914a27603d1f913382b0002332eb23c23022b22915599806a163]
private def mask8 : Nat := 0x7ffef08101350008800dd924052e920428289022d0004e069000265b5a423f0cf0548085db916631e63331044174c41589c250100081e80230000131c581f5ef278e58dcb8a6f6b634c69fffffff8000000014200a0c000020044505000050000000000000000000081b50000012080000000000001b001110135000400000000000000000000000000050000003500310021003501b4003501350000cf04ef006000000004000000000000000000000000000000000018000010002310100000000019ff91f9a8400001a71b30077104005cb9630040000001800800000000000064000020400000028010010501000068010000000000000000000000000000000028028308900000000000000002000200228170008800d4a3f9f4a0d423eff3bdf7120000c40b011ffe1ab86a173d3000a056d49ac1f000986bebefd5f00000000140104000040800588040002400001000000000000000011200014090000c00300000000000004000200000000000001b000000000040000000000000000000e000460a2040900000000000000000001008006000dfdff7bfa3ee7cf4618dcf48122a0fb79bf3ee1fffbc4ff7bc70e95ff804202000c8400
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
private theorem batch8 : Consequence (([] : List Cl) ++ out0 ++ out1 ++ out2 ++ out3 ++ out4 ++ out5 ++ out6 ++ out7 ++ out8) :=
  extend out8 mask8 369 ws8 batch7 (by decide +kernel)


private def out9 : List Cl := [
(0x100a20000000010e0004,0x44000000000000000),
(0x4000000000000000000000000000000000000000106020000,0x200010000),
(0x1000000000000,0x80000000000),
(0x1802100000000,0x102000000000000),
(0x6008000800000000,0x4000000000),
(0,0x100000000000000000000000000000000000000008010000),
(0x80000008c008c000000,0x80000000000000000),
(0x18400016011000000000000,0x8020000000000000000),
(0x1c00145004d000000,0x800),
(0x8000800080000000,0x80000000000000000),
(0x1100000000000104,0x2000000000000000),
(0x1000000000000,0x80000),
(0x88000c000800,0x40060000),
(0x1000900010000,0),
(0x2440200804080000,0x8000000002008000),
(0xe0000,0x10000000000000006),
(0x6009805008100000,0),
(0x1000100010000,0),
(0x40000000080,0x100800000000),
(0x90009000000,2),
(0xc4088208800,0x4000),
(0x1054109040800,0),
(0x600800080000,0x84400000),
(0x84000000810,0x50000000000),
(0,0x2000000000000000000000000000000000080000000000000000),
(0x40000000002,0x12000000000),
(0x1805900000000,0x200000000000000000000000000000000),
(0x5000000011040000,0x200000000100e2),
(0x882008000000,0x44020000),
(0,0x100000000000000000000000000000000040000000000000004),
(0x40005000000040000,0x1000000000000000000000000000000000000000000000000000),
(0x80000000000000000000000000000000000000000001000100000000,0x1000040000000000),
(0x29002900000000,0x1000000000000000000000000000000000),
(0x1000100060000,0x1000000000000000000000000000000000000000000000000006),
(0x1000102060000,0x1000000000000046),
(0x2001000100000000,0),
(0x1000007000000,0x100000000),
(2,0x10100000000),
(0x9001010015000080,0x100021000),
(0x20002d002d000000,256),
(0x20004f000d204000,0x2440000),
(0x8080001000005000000,0x80000000000100000000),
(0x2001000004000002,0x4000000000000000)]
private def ws9 : List Nat := [
0x83000030582c30b2ff21b21982e22106d06e22217c11d01082f0002fa30582c0420352ff22012b05205730b21b2190431a71f41ca07d2982801f21f127782d01030811d0d307321611c24701803d0490e720f05582e0002fa03530b1f42981f21f12771f02850520572ff22021b2190f90f717c1ee1f63062122761f52470c61ec27903d0230db82d0002fa0420352ff22012b05205730b1cc0432231f72d01a730907907a1f527930c30e0110121cb0ab26c30f0aa30d07e20c01c01d0e882c,
0x432d01a71f422b07907a2981f21f12778320aa1b18332480d305b21614f2472950a703d13b8340002fa03583182c2ff2192d022b30b0421a70791f42981f21f12778320aa1b11f61f527900f0102101ed07d22012b05721b21227617e1ec2fc1aa04c06712683300022b22021b2190f911317c22916d0ae16416709783200082c30582f01283006d06e11d8310002fa82f01230582c30b2ff22021b2190430420352d01a722b0ab07907d11b11d01b07311c3070fd0aa0181620e81f62791f5,
0x11d22417e03520083104222012b0572190432fb1ff27c2480d306721612629503800b0e717d0188390002fa30b83407006f22283182c0420352ff22012b05205721b2190431970f917c1f61f527983701501625519803d06c2b13002952542a802d83800021b2192200f980183611307908314304c2b10e311c03283700021b21917c2122200f90260231980c606c30083600021b21917c2122200f915a07907a1131590230690c63008010002fa83182c0420352ff22012b05205730b21b219,
0x2fa83a01201183182c0420352ff22012b05730b21b2190432d01a722b0ab07907a07d83b00f0aa11d2101b116d1640921f60bb13c1f513d13b03b27907c0e712101d83c0002fa83a82c01230b0420351a707d07911b01b1cc1cb26c0118312ff22012b0572190432a00fd0fc1f502302206c27911c0e530004c2952361410a083b0002fa8310420352ff22012b05205730b21b21983422206f83800f01020028b83904924713f2161ff0d327c83a0002fa83800f2ff21b30b83422207082c010,
0x2ff22021b2190351cc04212b05705282c83183a0110121cb26c83c83e00f20083f04924726a30006c8400002fa28b0700520570421bd2fb1ff27c2480d305b21624729503d30207b0a715983f0002fa30b83c06f0351cc83a1cb26c01201183182c0422ff22012b0520572190431bc1971981f606c1f530027924729503d83d0152b02a83012b119983e0002fa0570520351cc1cb26c01121906f19806c30024703d29507001222021b11d28b30329030219902907b2a81211592482a683d000,
0x1e07821623311e23a2150232cb10584800019c06713715b0380741458470002fa03584226d26e1cd1ce1cf1d02ff21b2192d01d122b8451b11628440ab84600026d0140132290aa2318450002fa2d022b0420352ff22012b05784226d26e1cd1ce1cf21912f01401321b1f01ca2852808020aa30816222a0d321629523a2db01f2ac1052cb8440002311ee2761ec8020002fa0358412782741bb1e02231e11bd8420002fa2ff0351cc30b84030a26c2772221cb1f11f41f22988410002fa30b,
0xf1de2ef2730670620d315800b0a70690d61a30a984d0002fa03584226d26e1cd1ce1cf0428462231ae0130142ff22012b05725503d26921912f21b1cc04330522106d06e2310108481cb26c0d321629523a2db00b00e01f2370180ea01b84906f07907a1211412da0740780a71a31a206984b0ac0b60b717384c0002fa2d20bc0b816484b00026d22b8450ab16284a00015c06713715b03807419284900026d01301422123101006e06d2231ae21912f22021b84706f07907a2221211410d3,
0x2fa22021b2238031ae12f03b03819512608c06606715c16106f2b519403d8510002fa0351cc2ff21b84226d01301484f21d21f30a26026c06c1cb28f1040208030002fa03584226d26e1cd1ce1cf0140132ff22021b21904304212b12f0570521df25503d8462231ae84c15406f07007907a22214115684d84e0f919801f06c25430084f00026d01401322021b2190101de12127301e0d323321621523a2cb01f10584e00026d01326901422021b21901212101e01c01d2da0f625603b01f0fd,
0x14219524c0382db23c0088560002fa26d26e1cd1ce1cf01480312d12f04104003903c26a0f514201e01c0741952c815f1ba06a8550002fa85226d26e80306e0142212b006d01323101019120e1cd1ce1cf22324821e0d32162db8530540562551950410781af8540002fa22380312d12f04103919412606f06715c8530002fa26d26e80306e0142212b006d01323101019120e1cd1ce1cf21b2202480d32162db85103e03f0540560ec2552080412152cb1241d51d41d226f2400ce00e852000,
0x10a85a00022322106d06e85885680326d0142b001323101019121b2208522142580552c323a2db01f17b1052152cb8590002fa26d26e8030142b001323101019120e1cd1ce1cf21985712d04125504f14212607405815f8580002fa26d26e20e1cd1ce1cf01301423101080303e03f0540562550411af1230740781d51421951d403801e23c0e926f1d28570002fa26d80306e0142212b006d01323101019120e1cc1cb26c26e1cd1ce1cf22385285485503e0540562550411af12307407805a,
0xd0092412400ce2c00a214885f00026d01401314008609e14424003b2412170a92db19585e00085a26d01401321b22085c0100121960f906f22201f19823a06c30085d0002fa26d01401380385b20e0342ee25503685c0002fa85a22326d26e0148031cd1ce1cf15415706f07007919414003d85b0002fa22326d26e01401380322106d06e2b023101019120e1cd1ce1cf85885685985712d12f04104003b03825826a0f51421260ee21401e07401885423319515f05a2152172c80672ae024,
0x952c815f1ba06a8650002fa26d26e1cd1ce1cf85a2232821c801285c85d01480304103d13912303f05a86326b1c70fc01b01c0e98640002fa26d01285c85d03d04112305a26e1cd1ce1cf13903f2231af85a1572820148032b024c8610542d12a301d1b986222508f17922400d00917b0ce2c00a21488630001401440868620002fa26d0130142312b026e1cd1ce1cf04113903f2231af03d80385e09322508f85f03b20f86002001e01a23911f1b90a286100017b1930a8860000803179224,
0x1f86a0002fa26d86685c1f31f21f127722385a26e1cd1ce1cf1572821df85d01380304103d1391af12303f05a86800f1de27324c8670542d18622330700930a811a86900022326d0140132901982f406f09514411103b08b19519001e8680002fa85c85d03d04112305a22385a26d26e1cd1ce1cf15728224c8618670002fa26d01401380301286520e0342ee2550368660002fa26d01285d85a22326e0140138031cd2821ce1cf8642582ee25526a22503b05419412d0710400f501e01c195,
0x1e686d0002fa86685d85a22326d26e0140138031cd28286a0102312902f421314403b03814286b25524305427012d1260401d724628821509f1d62f514a0ef06f02e11123a0ed08928304d1121fd20a2a486c0002fa85a26d26e22328280301401386a0102901cd8662f41440381ce1cf15785d04103d1391231402b505407908415411205a01f0320fc1170ea02586b00022385a26d26e1cd1ce1cf15728286601480385c8692582ee26a21322503805a2b019414215607106f083084119117,
0x87387401f0201dc1a22081932722240a90da87500021921826d01401323a10e21701a2088740002191231e41e326d80305980486e0380e923c1e227587300005905812780400026d8700e91901d208826f14223c03887100026d01401301e01d2081951b90a98700002fa26d26e1cd2191ce1cf13921812a05303f12301401380313805905806212726021e12c05086e0f30e902101b10b86f00026d01301e01d2571c41b90a986e0002fa85a26d01401380386c28420e0342550362ee0101bc,
0x1cd1ce1cf86d21921885a22301401380387625526a2ee25804f0542132251420ee12d1262b02311940180401d705807106f10e0f528815f15c02001c1d608a08809505a1b827019500c03c24223d13e27104d1d81221da1db8770002fa26d26e1cd1ce1cf86d1ef1c921921885a22301401380304103d1391af12312a03f1d50531d486f05487521330880218b0de0721d287026f23924121587600026d01326921e2191231d51d421812a1dd26e1cd1ce1cf2231af0148032b0231871096072,
0x2fa87926d26e1cd1ce1cf86d21922380304103d0551391af12303f0541d51d487b1d226f2412400a987c00287d00024121722326d01401323c03887a2db19307287c00026d0130e90eb01e87b00080326d26e1cd1400130142312b026921e1422b58040821a287401f87a0002fa26d26e1cd1ce1cf86d2192182230140138032ee04103d1391af12312a13803f1d50530590621d480426021e12c05087802001e2b20f30e902187900026d0130eb2571c41d20a926f2408780002fa26d26e,
0x2152cb8820002fa26d01401380322385a88020e0342550362ee0100122902f414488100086d1ef21921885a22326d26e0140138031cd87e0100122908022f414487f25518c04f05406f1421260e111108708905802e1122a421e0651618800002fa26d01301423121326e1cd1ce1cf80304103d05513912303f0541d50de1d41d226f2410ce21587f00026d26e1cd1ce1cf86d21921822301401380387787987d25525804f0542132250ee1262b023119401805807106f10e15f01f09411987e,
0x1ce1cf22b1d01d18451b11f02851ca28088216601401380388325526a2582132b023188403e03f0b92d12a32b71d416228705a23d13616503903c0ee0ec1240181d20220af06a26f2d324921e88500026d01480326e1cd1ce1cf8811d01d12d022b8451b11f02851ca28088288325812d1ae12f0392a20ee1d62702440a51441420738840002fa80304103d1af12313807407706015e8628830002fa84522b16626d26e1cd01401321b22084a16222a0b912f8023080d321623a2db01f233105,
0xa32448890002fa21921888126d26e1cd1ce1cf1d01d101401304103d1391af12313812a2b71d40590580620531a812726009521e2dd12c0900501a18780208880002fa26d26e1cd1ce1cf8812d022b1d01d11c622e8450140138031b11f01ca28528088288588625525804f0542a20ee12d1ae12f1d604003c2700f524401e0b200c0a523a1950b307608c1748870002fa8811ca28026d26e1cd1ce1cf1d01d18030410551391af07407807714785703830887f8860002fa8812d026d26e1cd,
0x1ce1cf1d01d101401380304103d0551391af2b71d403f05487b1d226f2412402152170a90020ce2db1950a688c0002fa88721921826d26e1cd1ce1cf8812d022b1d01d11c622e84501401380388825526a2582132b023188903e03f2d12a328723d88a03903c0ee8040ec0181b610e02202422c2a10b316924516b0ba2c60c00c20be0bd17588b00012313806288a0002fa26d0148038878882582132b021988126e1cd1ce1cf1d01d112d1ae0400f528723d03903c2a20ee8041d61ad1b6270,
0xd10df2878900002fa88e26d88d01088126e1cd1ce1cf1d01d12d084522b0140131661b11f028580212f03e0b912e16205a26a88388688f0002fa26d88d01088126e1cd1ce1cf1d01d12d084522b01401321921b1661b11621f00b928512f80288e0002fa26d26e1cd1ce1cf8812d022b1d01d11c622e01401380388721821988b88c25525804f0542132a20ee12612d1ae2b02310181d605804027010e0f52440202a10b32870a52451b323d03a09019588d0002fa88b88721988126d26e1cd,
0x12f13903c1e71e91eb01c1c21b80a51911950928960002fa0100121e61e81eb1ea8060002fa88126d01489303426a06c2202d00132550b50b484521b16322b16205b2cf16403620e80328e21321422d2b00d33002270a423a14419401f27f0850621401711880bb89400088126d26e0140138031cd1ce1cf88d01023121388e88f1ef80280589287f2460df28789300026d26e1cd1ce1cf88e80588d01001301488f1ef8028818888908920002fa04003f13980500026d013014231213212803,
0x28e2132312b025520e8818031e71e91eb89c04003c0f501e01c1c41ba2c889d00026a8032cc0f504e0ee0181b91c31890a606219119427f89c0002fa26d89328480689401301428e2132312b08812d022d0342550b503626a0b420e84522b80316616280505a0f516501e09809989603e12e13603c0390f00ec0ad8988078081c50b10be16c16a0bf0c109a17689b00029307707515314b1700868080001941950818070002d022b8031b11ac89729316e16f0828980001911720738970002fa,
0x28480628e2132310341eb2ec21523d1e71e98a100026a8031b91c31890a606219119427f8090002fa26d01489303426a89b05f0132cd28480689428e2132312b025503620e88180389d18413500c05023a2db0ee01f01889e0400f523d2152ec26201c05b1c22d32cf0a50622eb14289f0002fa26d01301489328480628e21323180303425589b2cd89d1350500ee01818400c23a01f2db26a05f8942b021420e88189c1b92ec00e00d0c789e0002fa26d01489303426a89b05f284806894013,
0x89b2cd05f8a38a403e03f2d12a38a101d80980a03c0532e526205b2cf13022705a0d38a60001c41ba22880a0002fa8a326d01489303426a89b05f0132cd28480628e21388189d89e18404000c23d23a2db21529226222705b2cf8a40002fa26d01489303426a89b05f0132cd28480689428e2132b021425503620e88180389f03e03f2d12a38a101c01d8098a223d21526205b2cf13013205a0500d32b50a48a300080303903c0ee1c41ba0ec0222c90a81511a42b50968a20002fa26d013014,
0x80303903c0ee8ab0591c41ba80a2172c48a28ac0008030ec02226a1c02d321e06429a8aa8070a615315008f8ab0001ac0860851601940a68aa0002198091890598a90002fa8a626d01489328480628e2132b003426a20e8818038a70400f501e8a101c1c21b80a51911942c71b605906227f8a80002fa8a621926d01301489328480628e2132312b003425503626a20e88180313905f89c80901801a0ee8a104e8a70002fa26d01489328480628e2132b021401303425503626a20e881803894,
0x8b02268b18af1a42dd8b20001918ad8b10002fa80389326d01301403425503620e28480628e2132b08a82d103f8812318a603e2a38a101c01d8ac23d2158ae05926221e1ba05326a0620582192181ac2f21448af1602dd8b00000a508f2c91bf01f8af0002fa8a803f89326d01428480628e21303488120e0132550362b02318a603e8032d12a38a101c01d8ac23d21921826a2d00b422b1c01b610e22c01f1682d305a21e2618aa2268ad0a615315008f8ae0001941460858ad0008a9219218,
0x22b1688b60002fa26d0130148b421f26021d21a26e03404103d2f01cc1ce1cf88a06c30a26c1cb28f1040208b50002fa26d01401380388189328420e03425526a03680628e2132b08a62198a803e03f2d12a38a101c01d8a98b22cd05f8b32152e523d0538a280a8b40002fa05f03f2192181ba26205305b2cf13a0580622eb14c14d14e0908b30002fa26d01301489303425520e28480628e2132b08a82a303f8030362d18a101d01c03e8a62192182318818ac23d2158ae0591ba26205321e,
0x21f26021d21a04103d12312a0630641dd8b92b021280b26c1cb28f0201dc1042720682960d80058bb00021a2f10d721680b0008b821d21a26d2fd10310101f8b900026d01301421f26021d21a06c30a26c1cb28f1040208b80002fa26d0130148b421f26021d21a26e8038b58b625801001280623128f25c0f828402002e2191ef1cd20610480206b06805f0e113803f2e613a29620527e8b70002fa26d0130148b421f26021a2132142b030a2f125c21724e06b05f2c12ef1b62a12d022c0b4,
0x2638c121300c2cb2db2152080542f929d8c20002fa80303d80c0e201b05504180d0e803f0541221d51d41d226f2410ce2158c100001a01d17b23921580d0002fa22004904a12b12c03f0691298bf00080326d0130148b421a21f8bb8bd25c8bc0122b025821380c0002fa8bb26d8b720e1cc0138b421f26905421d21a01480321426c2581cb01028f0f802e1ef0e18028bd0002fa8b426d8b720e1cc8b821f21d21a2f12fe2171dd24e12a0680401288bc0002fa8b426d8b720e1cc8b8013014,
0x230f91050198c80008c52132140d32332162db8c70002fa06980c8bf8030e603d0e221b2190412152178c42cb23a2de03f0540020240fa0ff1222560600180fe8c60002fa05580303d80c0e204129c17b26f1d21d42b722318e06e0701552f409601a18f8c50002152172de23a1870248c40002fa05580303d80c8bf0e222021b2190411cc1cb01b26c8c230012423a1d50231d40fd1d201926f1ba1c42152c803f0540ce24021300e0d38c30002fa80303d80c8bf0e201b22021906c0690fc,
0x2fa05580303d80c0e280e29c17b26f1d21d42b72232211bd18e05d07011015501908e19b8ce00021521725d2de02a18780f00006906c05521925b2cb24c30421500421629c17b0090190c68cc0002fa06906c80c8bf8030e605503d0e280e22021b2190411cc1cb01b26c0fc2638c121324b0d32cb00e8ca03f0541222401d526f1d41d28cb0002fa03d04120a0e81c229d01d20f0a50a11208ca00080c2741bb1e02231e11bd80e0002fa80c8bf8030e603d0e222021b2198c38c72178c623a,
0x550cf26f1d21d41d52b712422322106c11019806f8d50002fa8bf80e22021b21903d04180c8030e20e60558c88d212412c1d51d41d226f8d32132142480d300e24004f0542971262b102706606710d8d40002fa03d80c80329c2152390270e42972bc8d30008bf22021980c80306c0698d02132cb24c3048d118e2250a50a41518d200022322622714f8d10002fa03d21b8bf80e8c806c0698cb8cf80c8030e62202198cc8ce8d00002fa80c21521780f25d2de03f0270ff1220fe0608cf000,
0x2122138d70120f90f70f82b102d03205b23a0e32162170250fc0e82df03f2771291221f11d50621f21d40d92981d200400526f2382560cf0500538101f42991968d90002232212221108100002fa8bf80e8d52b021321200f01522021b21903d0411cc80c8030e20250210fd0fc2372a802306c23a30021726c1cb0f88c52118d603f1290d12a52912408d70002fa03d04180c12b1b82a50082408d60002fa8bf80e22021b21903d04180c8038d40100120172310f921302d03223a0e30e7217,
0x8d904112d03f03d1231d51d48dc2148030f32a72ab8dd2170ec21304923a2310230241882e02aa06001810b8de00080c80323302702a0c51070f027a1fa1f81f98dd0002fa03d80c8038db2ab0f32390e92151d229c26f8dc0000ec17b1d221526f0ce8db0002fa03d0418d91231d51d412d03f80c80380e0e20e61d205505426f2ba2412402152170020ce0cd21400e0380e42b12ae0241822af00d0628040cb0c724b24a2a705b8da0002fa03d04180c80321921b2208bf80e8d501500f2b0,
0x1d412d03f80c8038da27827904904a1f51f68dc2138e10548111d226f23c24124003821521700e2b38e38042180ff05a25225f21e0231b78e40002172142138df21e1b70d402300d0c68e300080c8030e90ec2ab8110002fa8d904112d03f03d1231d51d48da27804a80c2791f51f68dc2148030f32a72ab8dd2178e08df21824d25205a8e10002fa0418d912d03f8030f380c8da2782791f51f604921e1298de06502702a1078e000021421324b24805a8df0002fa8da27804a80c2791f51f6,
0x3f80c8030e71b60d103206221526021e8e80530cf26f1d20db8021ef0fd0f902e1f323a1f22161f10c72778e90002fa12d03f8032132120d121503281201201080c12a2180fd02e1780f121602c2870c88108e800027880e8120002fa8e403d0418d91231d51d412d03f80c8032b02138e527904a1f58db1f62ab8112391d221526f0cf8e60002fa8e42b021321203d0418d91231d51d480c8030e20250211d20e42372a826f27a2401f804f1f91851fa06210b8e50002fa03d0418d91231d5,
0x2120418d912d03f03d1238031b60d10620602152712600cf21e12c1292dc1db02e1da23a1d80080f42510320011b98ec0002fa8128e601001723121303d0418d91231d51d412d03f80c8038e90550542ba8ea2152170ce23a26f02d02e1d20fd0db1ef8028eb0002fa81203d0418d91231d51d480380c8e905512d0542ba8e601001723121321201229c20826f1d20db0e303880203202c0d029f1ef0cb0c70fd28d02e23a8ea0002fa8128e601001723121321201203d0418d91231d51d412d,
0x8f20002312131231e41e381280c8032181ef12a8020530db0cf1e22758f100021501001723121201202e02f02523a2332ac2352160082911852ea2510608f00002312120fd0fc02d03205a06223a2d50d72168ef0002fa8128e601001723121203d0418d91231d51d412d03f80c8eb27904904a1f51f68ec05426921e12c8ed21700223a2d702d02e0fd8ee0002fa01726921e01023121303d04180c80329c20826f2ab1d20dd0ea03803229f1b78ed0002fa8eb04a0498128e6010017231213,
0x1f604a8ee8e601001723121321201203d0418d91231d51d412d03f8030d12158f00cf0fa10926f1ef1d28020dd02c2872338108f50002fa8128e601001723121303d0418d91231d51d412d03f80c8038f20550542ba8f32152170ce23a26f02d02e1d20fd0db1ef8028f40002fa81203d0418d91231d51d480380c8f205512d0542ba8ee8e601001723121329c2088f126f02f0fd1d20320e38f30002fa8ee8128e60100172312132120418d912d03f03d12380c8030d12158f08f18ef0fa2cd,
0x1c40242c88fc00080c8038f80271290e429703823e8fb0008038f60f580c8122582132b08f90e621426a06c30021922021b0d32db2552331ba04f05401c03b1261b81c223d0660a58d118e8fa0002fa8038f625821426a06c30022081281312b12c03f2a90f51292711db1d81da8f900002702a2118f80000480462478130002fa81280c04103d8d912d12303f1d51d48e60100172312128f427904904a1f51f68f50548ed26921700221e23a12c02d02e2d70fd8f60002fa80c8128f42791f5,
0x8f62582132b00e62791f53091f68fe26a0f52a78ff2152178132a912b12c03e06a8111882ef0ff0231a61f705a23a2eb2899000008fe80c2ab2a78038f625821481223302702a0ee0c510727a1fa1f81f98ff0002fa8128038f62582132b021426a80c21921b22006c0d38f90e68fc03f8fd2250a41a72cf0a506623f1260388fe00080c80319418e0812232271528fd00080c8128038f62582132b08f90e621426a06c30021921b2482200f58fb2db25523a8fa0542f92152e523d04d03b0e2,
0xe49050008038f68fe9010f58122582132b026a80c2f312b0510e41260270281d72e72881d627024400c23a24204d0e20241c20a519418e2230800811529040002fa8038f68fe9010f58122582132b026a80c0e62791f51f69002ab8ff06421521723d2a990203e1231240392e70f002890300080c8128038f62582132b00e62791f51f68fe9010f58ff21521781390021c21e25300e0d200d2a923d26a0642ab12d1b803902a0f023a0280241069020002fa04003f12d9010002fa80c812803,
0x2f0c71b62a406790a00021581280c28702b8102339090002fa8129070100172310128f626a80c21921b22006c0f80f70f905b02d23a3002778101f12d02cf1f222b22922a2981641f419609b11807f08911516e0b09080008f626a81280c8032582132b08fe9010f59039062791f51f62ab8ff21521723d2a90380f00270282ae2e71091081270240672ce9070009038038f68fe9010f526a80c90504f0540e490402702821c21e2cd06410f18710602490600080325821380c25523e027038,
0x1660af90f0008f681290701725590d12b90a04890e0002fa8038f681290701001723121390890124621521225501226a03e90c02e90923a0f22160532d60cf05024329123302f1b606206a12490d0008038f681290701001723121390890124601226a80c90b2870df8021ef0fa8ef05f12312403c90c00080c8032232212f41101142f690b0008038f681290701001723121390890124621521201226a2f312b0512431262701d72881d60ef02e23a0ed21604d2831fd9090df03c0cf291233,
0x2148dd21791391402a0242329150001091070289140000600611889130002fa81280c8038f690701001201723125521221390890124621591004f0542431262700011d72881d60ef02e90923a0f221628328a1fd91127727d8101f12031fe1f220428691200002e01701223302f0c70322a418106791100090890181290701001723101280c80390e2cd90f2232211102f42902f71499100008f626a0648129070172cd21e80301023121390890124680c2d028722b2290df8021ef0fa0fb165,
0x2fa91580c8129120168030e68132791f51f691a9010f32ab12b12903e1db1da1d82712462a981112c0261b71c11880a405906a2ca91b0002fa80381291201681491580c0e622091903f04404512b8132162173042d806600812624104c91a00080381291201681491580c0e60f39179169190002122131798140002162202d82d900c2469170002208128131291db0691da12c1d82a92719160002fa80c8129120168030e62791f51f601104103d04904a8bf1239011d50f38111d42ab0268db,
0x2f811607081600012d12b03c04823e9200002fa80c8129120168030e62791f51f691a9010f32ab81491591b21c21e25206491e03e1221231db1da1d827123d2a90391240f02e702891f00080c8129120168030e62791f51f691a91b21c21e25206429b2949158139010f32ab01191c02702a2c581521400e0c891e0002460c900a81500091a12d80c8129120168030e62791f51f691b21c21e25206429b2949158139010f32ab81401125e2ac24623d2a92140398dd0f02c502802410a91c000,
0x9292cb0ca12406206024c92600900d24192a0002202190552152d929c21629f0381840090030c692900022021b0111d88172711052cb9280002fa81291201622001121b04103d80c8bf2b91030559251d50601d41d226f9262412402150022cb0cd12703892700004f05412692600012212406992500022021b10517b2cb21592400003102b0e881700081291201601180c8030e62791f51f691591a9010f32ab91f2162178162142330c802a0301099220008030f381280c179246287223224,
0x3d29c0ce2158180002fa92205503d04181291201601180c80321921b2208bf0e22b90f91ed9271d903f92b2122132761ec12f92c0ca21529c8ce26f1241d21d51d492d00022021b01180c8031d881727110517b0692de21792c0002fa92280303d80c8bf0e292703f81291201622001121b0412b910321905592a21417f24821600e06792612624003826f00712f1d20d51d405d1d512492b0002fa80c8129120418bf03d2b99228030e29271d903f92821901121b2200f9016103055924019,
0x2e38139262482e20671039330002fa92281204103d05592d12d1230541d51d492f1d226f2402419310029320002fa92204192d12d05405503d8121231d51d492f1d226f24191202601101680390181824000e2140c700d2172c29300491b721e0642529310002fa80392292d90181203d0411231d51d492f1d226f81812d05424000e0552419120260110162140c700d2c20c323c03880c2ba0e40d418201880402410e9300002fa92d90192205503d81280c8030e28112791f61f592f0002fa,
0x93292281280c80393803e04b12b12604d1d70662883042168132420e42701d69390002fa22021b81291201601180c9350409370ff1031f62b91f52799380002fa93503f21992293603803b12606006712424b06c93700021b21993292223f23e26492606206724924800393600093280c8039179340e20e99169350009339251d51d422021b2199329228129120160110261d210326f0620602649260382411272152cb93400080393291722021b21992281291201601180c05603b12b23f23e,
0x15625009c93f00093927c21b21981291201601180c93c2791f51f63090f72003081ff28020981919a15721007a07913d28193e0002231f78190002fa93927c22021b21993281291201601180c8030e20261030f92003081ff28020993b03f1341ab06c0621051a901920d08407911793c00080380c0e293921393292281224621593a05405624192526f1d51d21d493b00081293927c21991201121b22080380c0e20260f92001ff01610393292213412f06212206605b92613193a0002fa220,
0x2ad12405c9470002522b494600081280380c0e293f12d12b0519320e41261d72881d62702439412b71d41d226f9012441a70a594291201101602621494000c9441222ad24905b9450008df05a0652669440000600672499430008128032870a119094200080c80322322518e9410001030580672489400002fa93292281291201601180c80321921b22093921327c93e03e04b12b1262431d72702881d60e42972798131f52162171f63090f70ff81920030806006719a1ff28013320906c2df,
0x93281a0e49120e202693f90181201601194721c21e94894912294a1d705828894b1f31f21f12771d627024324400c29425200e05e0c310801894d00003804f23e81a00021e21c1010ff02405e05c1b825221700825094b00093292292612623e03894a00021e93292206406126792694900021e81280c24b06405e2491bd26f2231d22b71d494800093f12d91280380c0e202690193292281201601112b0511260e41d72881d627024324421400c9409411a70a594223d03b94521894605a122,
0x93292281280c8030e295021324621595205405681b2411d426f1d295300095021391280380c0e202693f90193292281212d95103804f05112b20a94926726913105e1c918730802a0e095200093281280c8031260e42431d72702881d695100080380c0e293f90192281294d05405681b1d41d22ba26f94e24195000080c1d52b712212422305c1bd81b00092294d05605493281a91280380c0e202693f9018120160112152469412bb2bd15320f2bf2b81171162be2ed94e0002fa80c803922,
0x80c8129532791f53098191f693f90191201601180395421e94929b9552149568119578041080310f00180c321600e29495800012481201680c80324b24906a2e726f19f0311d20f01d40182b719706d95700081a03b04723d23f00c24229400a95600095494921e92293281a93f90181291201680c80324624321500a29424f00826823f03b12417b2e703195500092293281a80c8129532791f51f693f90191201612b9200468130488112e52160262410080d424480400618095400093f901,
0x1f51f692295805681102693205423e81a30981901695a12295706595b24126f1d21d42b722511d2f206d15695c00080c8032172e58131b71c10a411d2f214628c15d08d95b00095991293f90180c8129532791f51f692295805681102693205423e3098190168031d58df1d41d226f2412172e58131b71c11290a406511d2f220f14628c16008d95a00091293f90180c8129532791f51f692295805681102605493281a0160118032462432152410060071800c78040030d495900092293281a,
0x12d12b05181324312681c29b0300601089600000012162120c718029106006724f81c0002fa80c8129532791f53098191f693f90193292291201601195805405681102695d21e94926726512406a26f19f0ff1d220f1f31d41a01f22b70241f12242770c70c621695e00091293f90180c8129532791f51f692295805681102605493281a30981901601180395921495c21880419f10820f0311a01600f002402801810c0c321600e8132531c106508a15e95d00095991293f90180c812953279,
0x92204b1261d728893281280c8039510e41d627024424200c96400093f90193292281291201601180c8039532791f51f695e21221324627196112d96021e94929b1221db1da1d896224300129424f21628d0c796300081203804f0511310e01c930896200080393293f90195e21324621580c8129532791f53098191f692291201601105405681124117b26f0311d21091081d40241d52b712422105915715620f08407911796100080393293f90195e21324680c8129532791f51f6912016011,
0x29496b0001081060581d294326f96a0000310180f081d00021e80c80324624321500a29424f26f0081d223f10603b03117b9680002fa96694921e21c96303e92204b1261d728893f90193281291201601180c8039510e49642149411d604d1a727024400c0a529425294200e05e23d18729b03b0c717700d8dd02b9670002fa96303e92204b12693f90193281291201601180c80312b04d2e59642799208131f52161f696510803003117b0c82149660002160580d49430089650002fa96303e,
0xf90591050310e70e38181e22759700002fa03d04181296e01091201180c2198bf0f92b996f0002fa81291201601180c80392293293f90196303e04b12696b2122132469512432790011f51f696c96d21e94929424f2162910c796e0002fa80c91281201693f96303e92204b12696b2139512791f51f696c80393224390124601112b81c81396d00029b03006010896c0002fa96303e92204b1261d393f90193281291201601180c8039669499672791f51f629b96821495696a81d0c321600e,
0x51030f90591050312d51b902b0510f49740002fa81291201196e01001722f8039712149729012460042152771f11f21f301612d1b823f03c03902e0cf1262430070d42c20581019730002fa81291201196e01001722f9712771f11f21f321401680c8032191b40f90f725a0320261f605b2301f53042790072430380390e79720002fa8129120112771f11f21f321496e01001680c04103d96f9011231e41e397027904904a1f512c1f60ff0f70599710002fa03d04101601180c8032b9103,
0x1f329881e81f1f527997997797c00080c1f630919a81981f0001f422281e0002fa81291201196e01001722f8039712149729012460040052771f11f21f301680c03e12d12b1b823f04c02e03c12624397803202626123b2300672160062e99790001030f98049780002fa81291201196e01001722f8039712149729012460040052771f11f21f301680c97397524397602d0320262b923b0db23021603c0060d41818049770001030f921805880412505397600081a9740262b90db039975000,
0x81998102d0322d42e81970599820002120c72e02160310c623302e0020fd2d79810002fa03d04197f1231d51d412d90197197e27c21321281296e01091201601180c8032b90c72160c602e0fd21820212a2010531ff0db1d226f0cf0ce21598000021b96f97f0002fa81296e01701091201180322f2142771f11f21f397c22021c21e90110202d02e1fc8202460050042940c421697e0002fa21e21c22081204103d2b61231fb06427b2528200002fa81280c91201196e01001722f2771f11f2,
0x2e0fd90b2182022b72872011d41ff0dc0db0e01d226f0cf0560530e71b60510581259850002fa98297e21321281296e01701091201601180c80321921b0f80f70f905b02d03202698303e12b04c2431260010670cc23417e2162910d99840002fa81280c21921b0f71f61f52790f805b2132128030e30db04003903c2461222432152700010cf0cc29130017e05d06020b10018d1d609d2a21422212f49830002fa97e81296e01701091201601180c04197197f98027904904a1f512c1f6309,
0x2181f10f91f21f398900080398297e21398490124621521281296e01701091201601180c98602d0320262b90db03903c2430cf2700010cc26118100806718312790982105b05d1be20b09f1a51422212f498800081280c1bd1862231d62a28210002fa80398297e21398490124627c81296e01091201601180c9852778100051f12871f21f30f91032020580592011051ff0310e01b905197612698600080398297e21398490124621527c21281296e01701091201601180c2330c70312160c6,
0x2fa97e21321281296e01701091201601180c80398298490124621598a2791f51f682223398b2ab02696c98d0dd03e12d12b12605198e0003098191f627c27681280c1ff1ec2011ee2022851971f022198d0002fa3098191f681280c2778101f12d01f222b22a1f32981b281e8220002330c70312161090c602e98b0002fa80398297e21398490124621281296e01701091201601180c98803e12b04d04c2431262700011d72881d60e502e98903226118106798a0002fa21281281c0c61b5277,
0x362470472e125800e26a2ed1c118818a0a406201a01919411d0cc22427f8270002fa03403703323e8260002fa1e528480603480c8032552070360e682500080c80381291201101696e01001797e21221398e22021c21e90198f24621582399002d2a48240002fa21e21c22081280c2778100051f12941f22a11f310282300021e21c22098b0c705e2162529900002fa81296e01798e21e26922090121c97e2132129120118030418202b612d1fc05305410f25e0d103121729e2332e498f000,
0x99b2d022b0aa0b416205b2cf0a422711d11c08211b82b00022422519199b0002fa8038240341e528480625800e82580c0e603622026a06c2143008270298290f503f2470472e11b617a06206701a1ba80a1c42c801b99805b82a2250a42cf99a0002fa1e528480603480c80319411d09182a0002fa22021b8241e528480680c80319e19d2f20831911b022507d2d022b0b41b29980002fa02a01d17a82803e2400060092388290002582591c22c70a51918280002fa80c1e52848068030e6034,
0x2fa22021b2198248261e528480603480c80326a2582b006c2143000d324800e8250e603623e1e61e71e91eb8270290ee0398290f503f99a82801b]
private def mask9 : Nat := 0x777afe747eb803000405f421049002c29020490300485201066b7c870f88100427449a10211400080290850081247402100016d8004168041102010e00310080011d799f7f2d7f7fc1affbfcf77f5847f7fff1f800000201420000800000004e00c000050000000000000000001100350000012500000031000001300131013501dc10000000000000310030000000050000000500350021003501b4000501250000af1cbf18200000000000000000000000000000000000000000000800000000001020020000001a8094b2c0240000b8d6300165040014803000406000009000000004000000008000a060000002a0100105180000000000000000200040000000000000004000800a13008000000000000009020000400281f0000800d40399dfba15817e003400060100d400f78fff15082af301f000a942d5f7c570009ffffe005f80002900004c8040000c8900000200002c800158804000204000000060800208000020069412000000000180001000000462000083000000000000000000000000000000fc04068c20021000000020000000000000a00020000f6ff6efa3edf8f4618fcf58122000fa3a1ffffb65de47d7bc70e95ff84424ac00e8400
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
private theorem batch9 : Consequence (([] : List Cl) ++ out0 ++ out1 ++ out2 ++ out3 ++ out4 ++ out5 ++ out6 ++ out7 ++ out8 ++ out9) :=
  extend out9 mask9 369 ws9 batch8 (by decide +kernel)


private def out10 : List Cl := [
(0,0)]
private def ws10 : List Nat := [
0x2dc2d98022810bd0342142fb8040270c30371b61b71b91bb3012292a721c0458050190150c81932e019e03d2a03002028060002cb2e21b32552dc2d90bd03303421c0452a72292df19d20020228430018c8050002cb2fa0332e22fc1b32552dc2d98022810bd0342141b61b71b91bb2298031f11f200919014a1490440150140180c60c903e8040002cb1b32550332e22fc2dc2d98022810bd0342141b62a72fd1908030002cb2fc1b32552dc0332e22d900c0111bb0bd0342141b61b71b9802,
0x2cb2fa0332e22fc1b32552dc2d98022810bd0342141b61b71b91bb2fb3012292368082b306701901501318f2c319a29d0c829c0c303d2fe0170c204a29f09918b12008908716a8090002cb2fa1b32550332e22fc2dc2d98022810bd0342141b62fb3012298040270c30378061f11f200928e80729d2a219304401501415a8080002cb2fa0332e22fc1b32552dc2d98022810bd0342140c30371b61b71b91bb2fb3012290290192ff2102df19d0952002020f08070002cb2fa0332e22fc1b3255,
0x20620709d12f06405929380f2b82042500ec2968100002e22d916116208980f0002001eb80e0000a40a900580d0002cb2fa1b32552dc0332e22d92fc8022362292813010bd0342141b61b71b91bb8091fc06205c27c2c829d0c801503e23280a0672c380b09a12018a08680c0002cb1b32552dc0332d92dd30016b80b0002cb2e22fa2fc1b32552dc2d98022810bd0343018090332141b61b71b91bb23605c27c0c803e2ae04403d0622c801301529d1fc2292332e019e2a22a030020280a000,
0x591ec29319825013708d8150002310fb0598140002cb1f70690660fd0fb03d8130002cb2d980c2fa1b32552dc0331ee2290112ea2512e28112880492190bb0010272288120002cb1fe1f91f72d980c2fa1b32552dc0331ee2290112ea1d625100c1ed2e20db81003c03d05221b1f014001480d1f10a500580e1e72950642082062072ab12e0600590f98110002cb2fa1b30332d92552dc80c1ee2290111fe00c1f90db1f71d62511ed2e20fe0f80fd05d0dd0142ed0a880d2d100522880e295,
0x9d20820620712f12e0640592930f91982b80492031372191ec8190002cb1f98131fe0dd0140db1f71ee1ed2310fd06403c03d21b80d2d12ab8180000300310dd8170002cb2fa0331b32552dc80c2d91ee2290111d68131fe1f72ea2512e281203e21b8150240b903c0490fe2190bb04b00127021c25a2d18160002cb2d92fa03380c1ee03e21b1f01b32552dc2290111d68131fe1f91f725100c1ed2e20db0dd01480d1f12d119000480e04e14929521902a20820620725e12e814060224064,
0x2dc0331b21e92571e607a81e0001f01ee0a60a725a81d0001f021c80d04501414081c0002cb2fa0332d91b32552dc80c1ee22900c1f91fe0111d68138178161f72ea2511ed2e20db0dd01481806081903d0430fe2a70441f22d10ca23380e06429520820620712e05929381a0a82b818d08b2960ec81b00002502915819104900314c81a0002cb2fa1b30332d92552dc80c1ee2290111fe00c1f90db2511d68138178180600dd0141f72ea1ed2e221b80d1f12d119000500480e228149295029,
0x430fe2a70441f22d114023380e0142952890ca20820620712e0592932688200a824c2841e611c07b8210002cb2e22fa03380c1b32d92552dc1ee22900c0112511d68132d180e1fe1f71f929520620820712e0592931f18171ed02981e19119c2b90b309818d0640ec2968200002cb2fa0332d91b32552dc80c1ee22981b02400c1f91fe0111d68138178161f72511ed2e221b81c2d180e00529522820820620709d02712e12f0590fc29304481e19824c08d0ea1e607a81f0002cb23f1b3255,
0x1f91fe0111d68138171f72ea2511ed2e281682103e81521b02481c2d180e29520820620712e82202709d12f8230590c019804920308d2190ea0938240002cb1f92fa0331b32552dc80c2d91ee2290111d68131ed00c2511fe81781682103e21b81c2d12e280e2952072061f781502420812e82209d12f0270291e40fc29304481e8230002cb2b11ee03e21b23520d05925a0fc21904e8220002cb2fa0332d91b32552dc80c1ee22900c1f91fe0111d68138178161f72511ed2e281b02481f03d,
0x2632dc0332d92290111d68258242e22b321b1f02ea00c1ed8271f11900a504e00421923426a25e0520aa8280002cb8262fa0331b32552dc80c2d91ee2290112512631d68258242e22b323121b1f02ea00c1ed80d0141400520fd29b0570012eb27f14721902504e2b58270002cb2fa1b325580c1ee2632dc0332d92290111d68258242e22b321b2ea25100c29815419219d8140010970572191172b40490870880750142880ee8260001b81ba8250002cb2fa0332d91b32552dc80c1ee22900c,
0x1ee2290112ea21b1f08292631d68251ed00c80d01419305214a25121c82482a2e282c15b2b502982d0002cb2d980c2fa1b32552dc0331ee2290112ea05221b2631d68258242e204e24b0bb0210250e019119c05909619882c0000fd0fe0f805804b0f90fa05982b0001ee21b1ed29819219d0010050972190a511704909b0751160ed07c82a0002cb2fa1b325580c1ee2632dc0332d92290111d68258242ea1ed2e22b38280240b903c0490fd2190570011488290002cb8262fa1b325580c1ee,
0x3380c1ee21b1f01b32552632dc2290111d68258242ea25100c1ed2e282a82f1f11900a514a04e2b129980e01402a2192c12952f22082062071ec8301171981ea05912017624925011f83100020308d1378300002cb2d92fa03380c1b32552dc1ee22900c0111d62ea26382582482a82921b1f02511ed21c80d0140dd19314a05282b1f682e2190010072270a682d02120c29982f0002cb2d980c2fa1b32552dc0331ee2290112ea2e204904e0b915b02182e0002cb2d980c2fa1b32552dc033,
0xa88350002cb2e283303d03e0bf2d92fa1b32552dc80c0331ee2290112ea2631d68258241920012190490b902119d2982db25100c1ed80d0a40a880e08e0292952352082062070591372a32932508340002cb2fa1b325580c1ee2632dc0332d92290111d68258242ea25100c1ed2e221b1f08298310240b903c0492190bb00127002714800723506410005983229225a00804b20c14b01402a19824c09316111a0810841698330002cb03c1f021c80d04b01414f20c0048320002cb8292d92fa,
0x1d682521b81c23f8242ea2e229819219d0010972191170490870751160c00c111807c27b1b20440eb1e58380002cb2d92fa0331b32552dc80c1ed1ee22900c0112512631d682583521b81c1f11f08242ea2e282a1900a504404e2b129980e0042192c12952582f22082062078362b324e01402a1ec8301171681671ea0841208370002cb23426a0520aa8360002cb2fa1b325580c1ee2632dc0332d92290111d68258242ea00c1ed2e283303e03d1920bf0012190492888341f12be0a502a005,
0x13883b04e2922a205283c0002cb2fa0332d91b32552dc80c1ee22902421b1f02630111d682582425119283815600523122205883b0002cb2fa0332d91b32552dc80c1ee2298370242630111d68258242ea2511ed2e22b38392190011480570fd81403c0522e783a0002cb8358372fa0331b32552dc80c2d91ee2290112512631d68258242e22b32318380241ed00c21b81c1f02ea04904e1382920521402e70148142b40578390002cb2fa0332d91b32552dc80c1ee2290241ed00c011251263,
0x26a14b06002926e83e83f1688411f60561da19711708f1781790888420002cb2fa1b325580c1ee2632dc0332d92290111d68258242ea2512e284029520609e09f09d13009c2de1821800868410002591ff1808400002cb80c1ee2d92fa0332191b32552632dc2290111d682582400c2e22030931970f00ea05607306a26018283f00006405919719809383e0001380c000814b02a02920c83d0002cb83a2fa0332d91b32552dc80c1ee2298370241ed00c0112512631d682583521b81c2ea049,
0x608460002cb2fa1b30332d92552dc80c1ee2290111ed2631d682582421900114802400c25121b81c1f083d03c84201484302a8442352311e702706004583f2241688411f60561578450002cb80c1ee2d92fa03321921b1b32552632dc2290111d682582425100c2e206410506026e05919820309318524908107311d2d30eb11906b84400002419100827014615805e8430002cb2d92fa1b32552dc80c1ee03322900c2630111d682582421b1f002421900183d03c1ed1482e20a620c008027,
0x2e28471fa1fc2352312b306205c26e0e00df0de0290210a81f080d2332241f10a580e00525a29519221920803e04e0490fa0562bf19519f20a0a120b1351360a28480002cb2fa1b325580c1ee2632dc0332d92290111d68258242ea25100c1ed2e283584603e03d04319215d00200114021902a0490a80aa81c0050081f10a52340242b31560b10588470002cb8352fa1b325580c1ee2632dc0332d92290111d68258242ea25100c1ed21b1f081c83702483a83c21900114884500425a836146,
0x3103082425100c1ed21b1f00a72eb84a1fc2612311f10620a522325a84b0002cb2d980c2fa1b32552dc0331ee2290112ea84803121b1f01400522631d68250132eb03082425100c1ed2e22be21c0450bb04984980e2ba04e2bd19b1dd16128408311e84a0002cb2d980c2fa1b32552dc0331ee2290112ea2e22631d682584801303121b1f01402511ed0300522be21c0450bb0492eb0a700c0a50a400782e2168490002cb2fa1b325580c1ee2632dc0332d92290111d68258242ea25100c1ed,
0x2fa1b325580c1ee2632dc0332d92290111d68258480132e20bb2f30438500001ee0020010a784f0002cb80c1ed2fa0332d91b32552dc1ee22984803084b03d0310111d62be00c0a484d0432a70c215b02184e0002cb84b03e2fa1b32552dc80c0332d91ee2290112518480312631d68250131ed00c0300a584c0a700221603d8241512321f02be0a42e22db0b90590212a319c29009217b26820528411b84d00000100721684c0002cb2fa1b325580c1ee2632dc0332d92290111d6825848013,
0x1c32f02692192f423c2f51c52430bb1aa2792002591611721280270831738560002cb2411c01c11ef8511f82e22d903303b1c21c32692f42f51c52430bd0b90512ee2f123b1a61a48550002cb8511fb1f82d52c41f11f20b10658532fc1a22e80f52d01af8540008510650681fb2e22d90bd1061080448530002cb8512d51fb03303f1a22e80f62d01af8520002cb2d92fa1b32550332dc80c1ee2292630112511d62ea82582484803101384b03e03d84f2328500492ba1fc84e8510002cb84b,
0x3282585d0001fd06806122485c0002cb1f71f000c8518572411c11fd1fb1f82e22d922606981780d85985a0351c32692f42f51c524324d22e0cc01485b0008511fd2e22d923521c23324d04585a0000cd0dd0148590008511ed85725f1ee2d922900c2ea1fd1fb1f82e203604d04923523180e29520620709d12f1321f72642321f104e19002403013828d1481e709c1330611340a08580001f82c42e11f11f20680b18570002cb8511fd1fb1f82e22d98541ef2411c01c185522900c8022ec,
0x23c2f51c52430bb1aa1ab2791ac2002d32f70eb0e625405c2010132311480502da21503a86200085e1fe8511fd1f82d92c48521f222206885f1b386025600c1ed1458610002cb8511f82fc80218f2c323629505c20820909e1318600002cb8511f81fd2c41f22220651fb1a22e80f52d01af85f0008512d98561ed1ee2ea85725f85522921b1f000585821985d26485b85e0002cb8511ed85725f00c1bb0051f02d92ea1fb1f82e21f125a85c1470d90d70240302701c681d0bb0142431c5255,
0x1f88652e801200d1fd22c2411c11c32692f41721fb0da02c00b0cc2e20db17306805627d0eb0e62d22968660001b32552dc8650002cb8511fd1fb1f82d985e1fe8611ef24185522921b1c01f000500c26123d8622ea86321925a22385c06205f0d92311041ae0351af8640002cb1fe2612411c08511fd1fb1f82e203604d23523123280e06205c2950d720709d0681321332332c20a08630002cb8618552d91ef2292411c000c21b0040051c185e1fe8511fd1f82e28022ec1c32f02692192f4,
0x1c52430bd0b905186b0680610f386c0001fb1f80db0d902086b0001b32422e486a0002cb8511f82c41f21f10b10688571ed23d8522d586703e1fb2e28680d90d71ae05d2368020f61af8690002cb8511f82c41f21f10b10650688571ed23d8522d586703d03e1fd1fb2e22d900c28c2362291ae28d0090192152a10e50280c304c2f023210a2c32971af03980b8680008511fd1fb1f82d98648652e800b00d0120cc22c0da1f71ef02c02d1ce8662f621b0050042f92610a31f18670002cb851,
0x2d986c22900c8511f82411c11c32692f42f51c524386d2ea86703e1fd1fb1f786f0680690db0d922624d27817225987000086a2e200c8511f82f51c52431fb81786e1731221292881ff06e17d17c04b86f0008511fd1fb1f827d80f86e0002cb86a8691ef2d986c22900c2411c186703d8511fd1fb1f82e28021c32692f42f51c52430bd2f02190bb23c1aa1ab2791ac2002592d30f41611722542ce0390272da0db86d0002cb86a8692471d22411c18511f82e22d903303b1d31c32692f42f5,
0x8750002cb8511f81fd2c41f222206823d8528731fe86703e86a2d900c28c2291ae1ee8602861af8740002cb86703d03e86a8511fd1f82e22d98691ef86c22900c1bb86d1ed2ea87225503225182523523180e29520620709d12f1f72320020052bc0a80152ed28d0432338730002cb2d986d2ea1ed86a8691ef86c22900c2411c186703e8511f82e21c32692f42f51c52438708710db28803004914821900187200086a00c8511f82d90680618170f21920490012198710002cb86a2e28691ef,
0x4987a0002cb86a8751ef2411c18768731fe86703e8511fd1f82e22d91c32692f42f51c52430bd87787804c0492311030628790002cb87786a2e28751ef2411c18768511f81c32692f42f51c52438731fe86703e1fd2d92190bb23c1aa2792002592d30eb0e61722010130250a81920058780002cb86a8751ef2411c18768731fe86703e8511fb1f803b2f60f21ce0610d98770002cb00c1c225b8760002cb87386703e86a8511fd1fb1f82c48521f223d2220688741450d91ed1ae8602861af,
0x2e602d1f71bf1c52782d82432640b600503d0500ac87e0002cb86a87b0112811ee1ed8511fd27a2d922925b03f03b87c2d58570f206287d0002cb86a87b0112811ee25b1a22d922903b00a0108511fd1fb1f82e22381a10da0cc2f82e61f71c52782432640b927e01f87c0002cb86a8511fd1fb1f82e286703e03d87a86586600b00d0122860cc2350da1af04204c02d1ae0b623d0392262da05c0d787b0002cb86703e8511fd2d98731fe8751ef87903325b8022ea251231232062001103219,
0x87e88188088287f22105e05521e1ed85729e0be21101301527e20f0e32160178862042d620311312506d1d888700016015e07c08f09012b88600087f8828808810d40182112941f022288500087f00c0f81531b10181b02948840002cb87f88088188287e04000c21e1ed85723e23522d0530690fe2222d11b11f01b021126c01888300087e2c788200087e1f588100087e1f488000087e1f387f0002cb2d92e28511f81fb1fd86a87b01101000a2812351ed1ee87d86500d22c0da0cc2f8,
0x21e1ed85788300e88a0b018f1f105122188b2221f000221102901926c2900a919e01488c00088188087f00c21e1ed85724623e06905b8858841d00471cf0fe88b0002cb87e87f88088188300e03b04104000c21e1ed8572460558851d01cf0fe05304f0470fa8400f88892222d100221d88a0002cb87e88088188287f05e21e1ed85705588503b04104006605b2e522188705121700822f2250180172110e40ba0140138882042d620311312506d1d888900088015e08f0900f0126113077888,
0x89207a07b10e8930000ef10c07089200088088187f22d21e1ed85700127e22502719b29a2bd12a16d0961ff11128789100087f8802cb88104021e1ed8570fe04126627e02729a2bd12a18a1e389000088188088287f2111f021e1ed8570ae13c27e28002714213a19b29a2bd0c709112a1e304211b88f0002cb88087f8828812111f022204104021e1ed8571022c605b05a2210e40d22481d50141d42b610a05388e0002cb88104104000e23a22d1a32c688d00087f2cb88088188287e04000c,
0x8822cb88187f88004021e1ed8570fe0412912111f022222d0d40d201705a0ce89505e0b018f1f103689004289620020320511289700087f17516d06f06c1ff1108960002cb88188088287f21e1ed8570400412912111f02220d205a0d401722d0fe0388941f12921900a621702728004220f28a03619709308a16716d2048950002cb88188088287f2111f02220d205a22d04021e1ed8570fe03804188f03689004289119289302820f19709308a0e916d20027589400087f19b2bd16d1ff,
0x690f82222d11b11f01b021126c01889b0008812cb87e88088287f00c21e1ed85723e0400418982360550540b018f1f189929188d2c62112e90fe0381b103a03621c1b089604220020320511289a0002cb87e87f88088188221e1ed00c2360550b00410408830692221f02110290250c420f04d04984c8990002cb88287e88087f88104104000c21e1ed85723e03b88c2912111f022288d88e0470480fe0381b11b08970550542b30b018f0cf03601789389602820020320527e112232042898,
0xe23a23522d1a32522c689f0002cb87f88088188287e00c89a22921e1ed13d05103b85789b89d0692222d11f00022110190180a926c01489c0c204702015c89e0002cb87f88088288189b00c89a22921e1ed85724622d8851d01cf89c0470fe03d0fc0630662221f02112770290e389d0002cb88287f88187e2461d01cf00c2291ed13d0512e303b03f0b90170bf03d2522ee0fa84023b1a41a61a71a810d10b10c08289c00087f88088188287e00c21e1ed85723e00e23a23522d1a3252054,
0xfa84005e8a42111f022206605b2210e41f10140a528302020f0a68882042032d611312506d1d88a50000290250e38a400088188087e8822cb87f21e1ed85700c89a22913d03f03b05189e89f8a20550540b027c0df1f12112e326c1f00172730c00b903603d0470fe8a30008808812cb87f88221e1ed85700c89a22903f89e89f13d05103b22d2a52111f08a00478a12e30d40172760c023203d0010fe0ab0368a20001922a427e0278a10008822cb87f00c22903b0b989c0170d48a0000881,
0x2368a61d01cf8a78a90470fe03d0fc0630668a42222111f08aa0002cb87e88188287f88021e1ed14505523613d05122c8a603b03f8a82111f02221400660140a40e41f105b0a50f728305e0d68a900087e2cb88187f05523603b0258a40bb05e04d0fa8a800087e8818802cb87f21e2461ed8578a322c1450558a61d01cf2360408a50470fe8a700087f8828808810d40292112941f02228a600087e2cb88088188287f04021e1ed8a314505523603b03f22c00e8572461d01cf0fe0f805304f,
0x2310422ad22206605b1078b100087f2cb88088188221e1ed14522c85703b0478ae29222105b2221f00a802919119c0928b000024a0e78af00088187f88021e18e13905e0011448ae00087f0fd0fe0478ad00088187e8802cb87f0410408aa21e1ed8a314505522c00e85723e8ab1b11b00cd28802403003b0be0bf03602910506305e0d08ac00087e2cb88188087f21e1ed1450558570fd0fe0f803b2a90a51f12210a405b8598ab00087e2cb87f88088188221e1ed8a314505522c00e857246,
0x7107212c06305e0d08b600007a0790eb0f12d706d8b50000b90bb0498b400087e2cb87f8818828808b18aa21e1ed8a314505522c00e8572461d01cf8b28ad03c03d2522310fa04705e0fc0662222d11f00a40a80140250d88b300087e88187f2cb88088221e1ed13d14505522c8ab03c2520520b92310fa02403f05e0a51f184c0a41440140251400a81f08b20002cb87f87e8808818aa21e1ed8a314505522c00e85723e0400418ac2431c58ad0381b11b00cb0cd1c70240300272ef8af8b0,
0x558578ad8ab8bb00087f88087e2cb8828818b621e1ed8a314505522c00e85724623603f8b81d01cf8b713d8b90478ad8a125201501323284f8ba0002cb87e88088188205523605103f8a82111f022214001501415405a05b0e48b900088287f88088122c0cb0d40292110d21f005a2228b80008802cb87f88104023603f21e1ed8578ad0fe88e0532af02523284f8b700088188288087e87f21e1ed8a314505522c00e8578aa8b113d8b30cb0cd0240300278b42431c51c72ef8af8b52570ea,
0x87f8812cb21e1ed8578a322c14500e0558b68ba8bc0cb0cd0240300278bd13d8b48be03604d19423129803f8bf00087f87e2cb88288088105521e1ed85713b00119203f03e23121b2520461f010522205e05b2232212928be0002cb88088187f22c21e04004115d19229819d02900216c07422216e05a8bd00087e87f2cb8818828808ba8b621e1ed8a314505522c00e2461d01cf8bb03c04025213d8b22310fa05104703f05e2320020011401440310272a48bc00088187f88087e21e1ed145,
0x10121106901c0dc8c400087f2402521bd0f88c300087e2cb88187f8821be8c02381a22411c01a10400418c124f22023622d24003b2b01bd0fe0532ba0fa21626200322f0292112ab25a06305e20f0e50278c20002cb87e87f8808810408c02381a22411c01a100e88d23522d0530550690fe0db0dc1bd01d01c2402122b78c100087e88088188287f2cb21e1ed2372408578bf2392421b41a01bc1b51941528251ff0541bb26b22105b2221f00a80180d50d40b602403c0b58c000087e880882,
0x1be8c424f2202ea0512401bd03b03f0b98c603d2522ee0fa84023b1a41a61a71a810b10d10c0828c700087e2cb87f8818828c22298c02381a22411c01a11be8c424f2202ea0512401bd22d2b01ed03b03f0fe8c52111f026f1400150140a92aa25a0fa2332ab20f06605e0270e58c60002cb87e88187f88288022924f2202ea05122d03b0290258a82b919c2671711e28c50002cb87e87f88288088122903f8c02381a22411c01a100e23a23522d1a30550540db01d2121f18c328f0af051004,
0x20f25e0a80ad02904c0bc8cc00087f2cb8818801fb8c02381a22411c01a18ca2261f21f12201ed0db0d986b18f02701405119381d0650b38cb00087e88005524f0db0d901d8ca0008822cb87e87f8811be8c02381a22411c01a18c222903f8c424f22022d2ea2b00518c819223201501304d0c58c900087e2cb87f8818828c22298c02381a22411c01a11be8c424f2202ea0512401bd22d8c78ad04703d2520fc0630668a42332111f08c80002cb88287f88187e8c22298c02381a22411c01a1,
0x3b03f22b0cd02720f0010408cf0fe05326221625a8d000088288187f88087e2cb8c02381a22411c01a18cd0cc00e24f0d40cd0270cb0290d205a21100423603f22b20f0010401510630d802e03b2e61ed0388ce26714f1f113c03a03619709418b1152498cf0002cb0012411c026621625a8ce0002cb87f8828818c02381a22411c01a11be8c91fb8ca22023622d22624003b00e1f21bd8cb06806185c0fa8cc0532822672aa2778cd0002cb8822521f21f12411c000e1ed190150027051048,
0x20f0012168ce0030a802914302b8d20482330680650b38d30008822cb88087e88187f8c02381a22411c01a18cd0cc00e24f23603f22b0cd02720f0012328d11fb2262e61ed2440bc0361c918f1ca0680610d81dc0631cb2041cc1131861d82680781258d200088087e2cb87f8828818c02381a22411c01a18cd0cc00e24f23622b0cd02720f0cb0d40292110d21f000405a8d02ea05126f23300725226714f8d100087e8818808822cb87f8c02381a22411c01a18cd0cc00e24f0d4029211236,
0x1ed0cd02720f0010408d62168d325e0fa06118f0b30510652338d700088188087e2cb87f8c02381a22411c01a18cd0cc00e24f8d11fb2261f21f122b1ed2360cd0272678d518f0511500650d20b38d48d60001f206885c8cc8d500087e88187f2cb8808828c02381a22411c01a18cd0cc02900e24f8d11fb2261f223603f22b0cd02720f00100425a14385c02b86b0a68d400087f88087e2cb8828810380408c02381a22411c01a18cd0cc00e24f8d11fb2261f21f123603b03f22b1ed0cd027,
0x87e2cb88187f8808828c02381a22411c01a18d800f24f23103b2350410402202461ed1d01cf8ad0fe0fa2880db05e8d90a80292ed1912bc0032168da00087f8812cb23103b0412202411c00052ab2628d900088087e87f2cb8828818c02381a22411c01a18cd0cc0cd00e02724f20f22b2360011ed03f8d11fb2261f11f28d72ea05126f14000325e0a802902b1432522330680650b38d800088288087e2cb87f8818c02381a22411c01a18cd0cc00e24f8d11fb2261f21f123603b03f22b,
0xf24f22023e1ed0400418dc0530fe1b11b00cc0cd0cb2e60308dd0a80292b90bf15d16c2432d41c51c81c78de00087e88187f8802cb8828c02381a22411c01a18d800f24f22023e0408dc0530fe1b11b00cc0cd0270300240411ed1f000500419126a14f1391f100780d0a702e8dd0002cb87e88287f8808810410408c02381a22411c01a18d800f24f2201ed23523103b8da0cd0cb0302882438ad0470481c50381c72ef8db0a80292b915d16c2d48dc0002cb0410401f000521721d2928db,
0x88204d0290251910bc00304221b2ee8e20002cb87e88187f8822411c000f24f2202ea1ed1f000419123405126f0ab14025e03102e80d8e100087e87f8812cb8828c02381a22411c01a18d800f24f2208de2ea1ed23523103f03b8df0a802919100326f2160028e000087e2cb88288187f8808c02381a22411c01a18d800f24f2208de2ea23105103b03f1ed1f000500426f14019103102e0a925a2920ab2250470362880fa0db05e8df0002cb88287f88088187e8c02381a22411c01a18d8,
0x24304703100184c0241c514b14d1c70632ef1978af08f8e600087e2cb88288187f8808de8e303d8c02381a22411c01a18d800f24f2202ea2522312ee03f05203c1ed1f00051402332320310668e40fa0fc0472a90cd0db01405e0a92ab8e50002cb88288087f8811f022023e2381a22411c01a11b10361b00ab0cb25e05b2268e400088187e87f2cb8828c02381a22411c01a18d800f24f2208de2ea2461ed8e004d8e10a88e225c1d01cf0fd8ad0fe03b0510b92711de2f30211f20022138e3,
0x1a22411c01a18d800f24f2201ed8de2ea8e303c03d25205223523103f2ee0038e50a80290258e60fa8e80240302880c22430471c58ea8eb0cb1941c72982ef8af2d408c8ec0000148e98eb00087f0fc1f11f22a21e805a0e08ea0002cb87e88187f2411c000f24f2201ed8e70a90028e900087f8812cb88023103f2200db14905e84c2258e800087f2cb87e8828818802411c000f24f2262352201402332a805b05e0d78e70002cb88288087f87e2ee03f23e00f1b10361b00bb0c513b0cd0cb,
0x8808812381a22411c01a100f24f2201ed1fb2261f119003000513f1920241f223e03b0512881391502430420681c51df1e80d71b11c71b02ef16c2d48f000087f87e8812cb0418c02381a22411c01a18d800f24f8ec1fb2261f12202461ed23103b8ee2888ed0470482a20680650b38ef00088088187f0cd0db1d00611cf0fa8ee00087f88187e2cb8800040052411c000f24f23103b2350410401fb22622002403002728814381d04704802e2a20d90688ed0002cb88288087f87e8818c0238,
0x2e0058e41430fc03d8f500087f87e2cb8828808818c02381a22411c01a18d800f24f8ec1fb2261f21f12201ed0400418ef0531900240308f10a88f28f32ed0bf0290dc0680650b38f400088187f1fb2261f21f12201ed0420ad14d04d06515003a0451e01ff2858f30002cb19003b28804204814d1500658f200087f88187e2cb8828808d88c02381a22411c01a100f24f8ec1fb2261f18ef0531900300240410401f22201ed00500413f14304d8f021a25e85c0a60d902e8f10002cb87e87f,
0x3e0422ed0bb0250dc0680650b38f90002cb88203f0518f21400472ed8f800087e2cb88187f8828808c02381a22411c01a18d800f24f2208f42ea8f504d8ec1fb2262481f21ed0058f621925e85c0db0d986b0301d520d1481d424d1040420631078f700087f88187e2cb2381a22411c01a100f24f1fb22622003f0512aa8f08f600087e88288188087f2cb8c02381a22411c01a18d800f24f2208f42ea8ec1fb2261f21f12461ed23103f03b26f0518ee2880031402330300470680650d90b3,
0x8822cb87f8818fa8f91fa1fe8fc22903f03b2321030622202262ea0020018fb8fd0002cb88088187e87f2358fa8f91fa1fe0400412ae23203804f1af2301ed00200127e2b02220272211f123d2450a513e1cd00e1ae8fb2362b20540620132a60ce0178fc0002cb8811fe03b05110321706205f0082258fb0002cb88287e87f8811b303325b00f00c24f2202312518fa00087e87f8822cb8808811a28c02382411c01a18d800f24f2201ed8ec1fb2261f11f28f42ea8f525204d8f70a88f821b,
0x151929050008822cb87f8808ff0410408fa8f91fe10204221190005327e2c919d15d2980970171231211e107690400087f23e0381b11991b008b16d90300087f0d20e401490200088188222d1f21fa1fe02727e15100822305f0e20e302002e0a690100088087f8812cb87e1a221e2202382411c088d1a124f9000008822cb87f8818fa8f91fe1a22358fd8fe22903f03b2ae2321032cc1af0622d02202b08ff0002cb88187f8fd2358fa8f91fe1a20412ae2320382cc1af2302d02b08fe000,
0x2269012b01f11f213e1511920510041420a802b9090002cb88087e8818fa8f91fe88d9008ff0530410401fa2211f11f22229060550540622c624f2b304829190714202827e1512230089080002cb88287f8802118ff8fa8f91fe9001ed18f04d0530401fa2800151db8969070002cb8818808fa8f91fa2211f21f11fe9001ed8ff05304104090113e0511429050a59060008812cb88287f8808fa8f90400411fe9001fa22190122d1f222288d8ff0532a521190205a1022800421db9030b7904,
0x2cb88205103f1f226f0ab00800115190e00088087f8812cb87e03b03f1fe1a221e2202382410540621c00ff1a124324f1c490d0002cb87e8828808818ff8fa8f91fa1fe1a20400410539001ed90a2360550540622c618f24204288d24f0df1a12912382112211f01f190b27e2ca03a90702814290c00088115122300890b0002cb8fa8f91fe90024023704104003b90923924225f1a01bc2c68b827490a0002cb87e8818828fa8f91fe9001ed8ff0530410401fa1a288d9082381a124f22d,
0x8f91fa2211f222206818f05103b23d1fe14528c1ad2481d51d48ff04d0651f105304122d00e2a521190214202702020f0a691204215519805f09319791300091115f20020320425391200008f09315e17a2002759110002cb87f87e8808818828ff05304104090f8fa8f91fa1fe1a221e22090d2382410550621c021f1a100324f0d92152a122a00e01d03802125c0dc1090e101306503a20f0070061421f01f20b29100008828ff8fa8f91fe90c22990d2ea25205104d90e2610020010ab90f,
0x418ff05306518f28c04d0540629152b301921123d1ad2481d51d49160421982c920320f0c417509301716417407c91700087f1951d720420328510e12412d07991600087f23d1ad2481d51d41f21f123a01e01d1a314203a1d728517e20418810e08007e11412412d07d9150008818802cb87e87f8828fa8f91fa22123d90f1f22221fe9101ed06814528c1ad8ff18f04d06523e04103b0519130540620ff2430421c40f92b31b10191b02111988962039140002cb8808818829101ed90f8fa,
0x2b01921f21f125f1ed8ff05390f18f13e06885c02719320f02b25e21191a0002cb8818828fa8f91fa2261f21f191091825f22d00e03b1ed8ff05304104090f05104818f13e28385c20f25e0a80ad02904c0bc9190002cb88188087e88291023e1ed8ff05304104090f8fa8f91fa1fe2211f223d24822206806514518f28c04d1ad1d51d49142360540629152b30192119171b103a1b08962002752032850e991800087e2cb8818808829101ed90f8fa8f91fa2211f22220681451fe914236040,
0x1a225f1a190f91b91d02720f25e85c2230d905f0201970a608a09301516f16c0e807191e0002cb88187f88022d8fa8f91fa22691b9180048ff91a04d0411fe9102b01921f21f125f00e2381a21a105304090f14214101590202e2e60651db0d906185c91c03819408b17008d08c26518491d00088187f22619928509016f0e618307591c0002cb8809180041f21f12388fa1a291025f1a18ff05304104090f8f91fa1fe0290252af14181d1930200680d991b0002cb8820418fa8f91fe910918,
0x9101ed91823825f1a192023605505406224f18f0d900e01e04d0dc0659152640b20059210002cb87e9182388fa1a291025f1a10418f91fe03b91f05406224f0ff1c42439200002cb87e88287f88088103b9182388fa1a291025f1a11ed8ff05304104090f8f91fa1fe22d22600e1f11f291991a04d91e0a82770292af20f0bc1421932430420681c50d90d71c70202ef0a625708a08f25416310c10b08291f0002cb88188287f8808ff22d8fa8f91fa22691a04d0411fe9109182b01921f2238,
0x2cb0411fe05304f2ae92600000c01a0160b49250008818801fa2261f11ed1fe14522c0a50240300278ae19215600800126d9240002cb87e8828808818fa8f91fa1fe1a28ff90f92122903f03b90d2ea04d0519220550540620ff2422430471c424f0df1a12e32cd0192388961af2112212002752032850e99230002cb8828808819212298fa8f990d2ea0518ff04d03f90f1fa1fe22d2261f226f1400ab2af90221106522225f25a9220002cb87e88088190f8ff8fa8f91fa1fe1a2040041053,
0x2cb87e04192392c8fa03b92b92524f92d00023900f92c0002cb88188287f87e8808fa92304103b9258f990d2461ed9260401fa1fe2269241f11f224825f00f92727219219d29800500108e2540a816c2c51d01cf92892992a0d91711d507f0851d410f2ae04d92b0002721f21f106806185c19315600802a02414192a00088118f0be0ad0680422339290002cb87f8828818808fa8f91fa2261f20410401fe15d02902a0da0211820a60e12ac00826d1719280002cb03b05104813e288927000,
0x6885c00821a0011920300311410dc02993200092c13e0ad2880429310002cb87f88188288092f92300c92e8fa8f91fa2261f21f12201ed92d2319260410401fe00500419203003113e14104d21a25e85c0a60d90219300002cb88288087f88192300c92e8fa8f91fa2261f122023e1ed92d9260410401fe0fd2341b10041b00a80cc02915d03027213e03a92f0002cb88188088287f8fa8f91fa2261f21f12201ed92d92604104092392c1fe2221450a50680302c00fd15d03802e15a92e000,
0x1f19351a503a93703003102684f22323b0089341a41410290dc17705a25926828511412408193800088187f87e88022019219d29808e2541812c51710870851149370001f11ed18f0ad93204c9360002cb87f8828808812201ed9300a892f92300c92e8fa8f91fa2262481f192d2319260410401fe93104d03a9320d91d51d410405f93303102684f22300893403014119602193500088188022609008c18712707c93400088187f88022019219d29808e18117f17107c9330008808811f21f1,
0x93b2261f293a2202ea03f03b05192514092403119219d29800108e0ab16c04d0141038fb0d906193c00087e92c05505424f0df01a93b00088187f8fa8f91fa2202262372409391a01bc26b1941ff93a0002cb88188287f88022023e1ed8fa8f91fa22692d23192604104092392c1fe00c92e92f9300a893604d93293827219219d29893708e1b116c1b09390008822cb88088187f8fa8f992d2311fe9230400419262201fa22600c92f9301ed0a893604d2489320d91d51d410405f92c0d792e,
0x2ea23104d2190012521fa2262481f11ed92c19203001a0a525f93d93e0d91d51d410405f22300825e1410a821b0210260428b493f00088187f8828fa8f91fe92393b22093a93c2ea23104d21900119293d2521fa2261f203114003a0fd0301ed1f101a0a525f85c93225e0a893e00088187f88288093c8fa8f91fe92393b22023125293a2ea1fa2261f203114003a0fd0301ed1f101a0a525f04d21992c0462670260130a80b625a85c0a60d902193d0002cb88287f8818808fa8f91fa1fe923,
0x87f8812cb27a22023623924223724003b1a01bc2749460008fa9449450008822cb88187f8f91fe1fa92393b22022693a1ed2ea1f293c23125204d21900193f03e21b94094194294325f94400087f8818802201ed1fa2261f29420012481fe25a85c2230d905f1d51041d49430008818802221450689420008811fa2261fe23410500805f22394100088187f8828fa8f91fe92393b93a93c2202ea23104d21923c92c00c0162421a98b494000087f8808818828fa8f91fe92393b22093a93c,
0x419471ed25b1a201000a1a123523805394a1f11f20b02221fe1fa0620d10ff02301f04227e19290b2230190650080f914103802015994b0002cb88188087e88294501023505325b1a21a123800a0409460540550419471ed2c42211fa1dd0b088326c0382c629188d01702f0422111f020e00720f94925d19289302894a0002cb88287f00720f94594725b94802819b2bd29a09116d10c1ff9490008822cb87f94594725b19d2982bb09716d11220094800088087f8812cb21e2812471d1947,
0x94594724023704094605494e2392421a01bc15294f00088287e2cb88087f88194c03b9450409460559471ed25b1a201000a1a123894d1f10b01fe0620d102301f0c40b827e25d94e0002cb88188087e88294501023505325b1a21a123800a94c03b0409460540550419471ed2c42211fa1dd0b088326c0382c629188d01702f0422112ad20e00720f21803625d9480282bd29a12a1891d994d0002cb04094594724023794b2392421a01bc27494c0008822cb87e88088187f945040946054055,
0xa27a1a123505505423895103d0500ac1f022206910114e24327e1c401f2760cf0d185706295200087e2cb88088188287f25b1a21a123894527a05405501023500a94f22903b03f9471ed9501f11f20b02221fe0620d10ff02301f24304804220f27e1c414014e19290b02b04d06521119820309316d1651661ff28b2cf9510002cb87e88287f88088125b1a21a123894527a05401023500a94f22903b03f2c42212121fa26c0180172762110c001d1f00420d32221020669500002cb87e87f,
0x9592cb1d195c00095924295b00095923995a00095788087f88100b00d0120cc95900095786595800094595595695700087f2cb87e88188001102292c2421d124721e2372401a01bc1521940b50541ff03c03b26b0fd2c49560008822cb94525b9472372409531bb9541b41a01bc1b582595500087e01000a25c9540008822cb87e87f94594724023794f22903b95223924225f1a01bc0b91521940230541ff0d426b2c495300087e2cb88288087f88194f22903b03f9459471ed25b1a2010,
0x97197096801680100096f95a95b9649630b597100096e96b96387f9690d497000096d2cb03c96f00096c95e2c496e00096b95b96395a9640b696d00096a95996026b96c00096895701b96b0009679601ff96a00096687e0549690009652cb1bb96800096496387f19496700096495b96395a87f15296600096395f9648259650009629591bc9640009619591a096300096024096200096023796100095e88187f88021e96000095d9599581b595f00095c24795e0009599581b495d]
private def mask10 : Nat := 0x3ffffffffff89850bcf81d00210f7fa3df900b02a4121852109006006091041048dc00810003085803000040408020015854121e88f10501eb081014a0010000014140c1047331d7a1b7fe0e86d01af5f7cc76e0243dfbffffb401a160140c00c4001802000941000050000000000000000000580050000000480000151000001740015802581de50000001000000000000000000050000000580000031815500040005000080008f1faf110000000000000000000000000000000000000000000000000000000000100614e0230000b618400020352bc2b0014024ba17800000e0080a538000200e04080200000000e060001000a0000f0710138000000000000000000000000000000000000000000000100000000000000120000200a204300001508134135d20800210003a07ffab52d400df814e00004b530a90000a52c5fbdff000baebfe00518002090001408000002c8800000000002488005080000000000080100000080000000000000a000000000000000000000000000010000000000000000000000004000000300446ce60461800000000000000000000000000000f176cdc0ff76884618dcf58122a00f22a1ffff3e5564ff7f473f95ff004002c00e8400
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
private theorem batch10 : Consequence (([] : List Cl) ++ out0 ++ out1 ++ out2 ++ out3 ++ out4 ++ out5 ++ out6 ++ out7 ++ out8 ++ out9 ++ out10) :=
  extend out10 mask10 369 ws10 batch9 (by decide +kernel)

end R45Cert059

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 :=
  R45Cert059.closeCase R45Cert059.batch10
