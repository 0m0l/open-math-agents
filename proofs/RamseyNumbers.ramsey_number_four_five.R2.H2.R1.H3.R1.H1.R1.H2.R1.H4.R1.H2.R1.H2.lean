import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R2_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1
import Mathlib


namespace OMA.R45
def sat (a : Nat → Bool) (p n : Nat) : Prop :=
  ∃ v, (p.testBit v = true ∧ a v = true) ∨ (n.testBit v = true ∧ a v = false)
def validCl (a : Nat → Bool) (c : Nat × Nat) : Prop :=
  (c.1 &&& c.2 = 0) ∧ sat a c.1 c.2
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

def checkFin (depth tokBits tokMask perChunkM1 steps chainFuel fMask : Nat)
    (F Lin : List (Nat × Nat)) (chunks : List Nat) : Bool :=
  match loadTree depth (filterMask fMask F ++ Lin) with
  | none => false
  | some t => runSteps tokBits tokMask perChunkM1 t (.mk 0 0 chunks) steps chainFuel
theorem fin_sound (depth tokBits tokMask perChunkM1 steps chainFuel fMask : Nat)
    (F Lin : List (Nat × Nat)) (chunks : List Nat)
    (h : checkFin depth tokBits tokMask perChunkM1 steps chainFuel fMask F Lin chunks = true)
    (a : Nat → Bool)
    (hF : ∀ cl ∈ F, cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false))
    (hL : ∀ cl ∈ Lin, cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false)) : False := by
  unfold checkFin at h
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
    exact runSteps_sound _ t _ _ (loadTree_all hAll hload) h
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
end OMA.R45

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R2_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1
open private baseF cube2 from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R2_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1
private abbrev Cl := Nat × Nat
-- The certificate is the list of learned clauses, range coded with an adaptive bit model (one presence
-- model per variable, one sign model per variable and last seen sign). The chains are rebuilt below.
private def dat : List Nat := [
0xdcd0f8cd8323befb10d03d6a8c2ca176000000000000000000000000000000000000222b32de131e625877ded9fd13c32c000000000000000000000000000000000000000000007bb0719152a267a6f4000000000000000000000000000000000000000000006ae9c207ce88ca57556566c63ba06c79ee030000000000000000000000000000000000000000000000d4eba2e59bc85e64bc52653284020000000000000000000000000000000000000000000000000021701a601d780ae0319ed5ad40d88c69c00300000000000000000000000000000000000000000000000000000000000023dda519fd6abff5010000000000000000000000000000000000000000000000000000000000000037cc4535619a07e4dca15c21bf4b110000000000000000000000000000000000000000000000000000000000000000000000187b1768f80a74c00100000000000000000000000000000000000000000000000000000000000000000000000000944cecb0da6e6b545d977814180000000000000000000000000000000000000000000000000000000000000000000000000000000000005ec014e446217c78246800000000000000000000000000000000000000000000000000000000000000000000000000000000000000cc8a9a68f4e80c00a89a8fa10400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ebd43ec75d31fe2442040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024b417dc366d941b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bf93294964b9f83c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010159633024106530100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000087b67543dd00c0000000000000000000000000000000000000000000000000000000000000000000000461f01000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c0,
0xa21c21cdfff2432a85d0da523755d2190dc85ec79af2f52f54636f8d499a5a18a8487557fd00547a91ab13b2af870b50c1bb0408108609fecdf5df356b59a25b24ce1621087d6a167fad60b2feed4d38e766f60f1f4542217b575763bc2dea7c8144417e2fc36ffd1626c54a7d94b35232272d238c3f2443433e66d0bb86caec0c4bb60e11e244dea3dd0e6ad191478cc9deb90a6b3e51bc04bef986b2cfe53b7505b7a241acc8d89924f8f8085b10e4c89a49b7026a031c575ff97b6769f30b019fa3ffa2a252419c8575cc7436961172d15b090be631e1afac244364a1be7428c05495b915a72e975e1e90de31a8c1e9956317bd38ecefc8e81656809f5053e37cc1aba1c7d79c54448c73d0cb400ad20079b5aa25f87d13b4ddfa92aed1640a9ec1835f618a0cec09d96ae1a45f574efa2a24142c2a3e74e557f87d7482e6e9ccf1c06bdd8396327a0071ffa0b866c802a30bd46dd99fb011128260cb305fa0bb6ee2ab2eb9bb600f200002e85b8f5087e870e8be9c73463f1dab0952121c6290e2384d62d44634756a6b510274776c0b2a7cd9dc6cad23358a8f41c4295e4c298509e6f72c0424cf6af2cf8c76672affd60273afb833af6b08ad72f920bdc92062cd06fe694569605f30f20ca7f82eba4c77407c9b77820dd41cbad4bc561cff23650722079ffc890803360a9f8a113a0cf0332f20df009616e338cee167bc7f09009634cf67be121200000093ebfb07a3d01f7f1a13004d6bd4fa9485368c8500006b520beccb15068075be9f00004248a3c96c7135539bcbee47009ce6e25dcfee47a6efc4a5fa6e3e0000f54493166bab5db1d6000000e0f50de7409e43e086000049ce3be62880081296010191d9cbc321000000001597cbe96afefa2200000000002abbffb692739ecdab000000b03a92b5a0bb127413b107f04ef822000000b899d80e0a1cd597b5b84b3b0300000000df8ee788f84333fb13d4652d0100000000e0db664c71df839c00f90200000000006f7ea8c10492568e0c1d3101000000000017731476cf26ec7fc366f8de0700000000000000dfb095917777548e9c610000000000000000000a4e6e35ff13d0a5e5bb050000000000000088d01334f45e9334e6787d5c4a5a000000000000000030682204e44a11e565dfaf91f36a9df2000000000000000000be6597c39d6ac0ba6b23487ec6770d00000000000000000000d95887f35c7a9550553856e6a0090000000000000000000000005ae365cd07ebdba1b30a0000000000000000000000000000356e16f1400712dde3020000000000000000000000000000b849ea7688134b07f793b224525d530700000000000000000000000000002b875a88a0eb7c631323740e0000000000000000000000000000000000e7bc3510d320c2717802000000000000000000,
0x8f7666b57e054dda04627ffcacf27959c663a6ca5f2a745a284d1abe8030b8a8c8a74757b90670124e6eb37c6cf4b21c48cfe36a161d9c3f9cbc58e17de6fa829791ea1668c7efb48951eae6d80ca8a3980c9e0a19f2740855abcd228d64db1ea8b99b9a061f496eb63cebbb249ef8d769b5581ab327f9a8f2db19f4216353e034bd8cfa49ae5d8936a646d65d281def9ec55e957383998674fe87c9996da562b74477fb3e85f34f5c791646e27c888554aa680790f542d824c9b50fa52cc1232f92cd7286d41cf59849f01649b32d75ba66ba88feac620d9daa973db4a560592ac06c2caeedb1062faf475f4b571a3f46bdbac03e2b4ffc8f9441e52e5873b1610afb9029b85308069b9cd25c3cb1fed01efe36889a7290200cadb19b56701a8ab41b516237caf00388ae9cb58fe6e3e0858e2cd771a0009468a066ca6ffec5f19303751d18490a81a773424ebf1397ea718f13725a0dcfb302b271dd7d5005658c3b860425633a8e0eb0079be67ad787e4c88d1a27c4dbf97b9ccf962fba6b9d0dcd08bb56b0c62fbebb7275ff2e927bed815ba5b6b908857184913b2a083016021e4f3c13c83ed8f4260a84ef1215361708300bb317e1e7cf96ac6a2d6b9cdeb44393a30d8f22e0e4089779847f57513ae8b6b687d9c59e07d58fa574546bf8736b3d8ef414e05696dede52a171df0687801311d80ef10f54d60b8ae53975f9ec9272ad0a7e0d81111148975575f69f75186b8d37144bbb419937a6b6b9bd15e7cf6daf6b2ef5983a450fd28869ca2778252794725c4442736d521b0415ce25151ee72b48e2af3a0892cb5a0d445c07ef8a7120c20abede002e89d68e6a20523880b648ffa890524b4d453dd41f8ff731278cfae6f204da314fbbe2d1269049a7b4fdba62308e650397106e560d0ddd7b3ded1593c078a78ad86ab9bf3de848bc60db50c9cae432f6e5ad91c1d928163003a6b888829d0402873a261caa7e8879c71e47cf399a71d12c19806ba0d2615ccaf2c16f1712a69d49d88c5eb4a0f2cd6a086e5cef4ac0f45c02883921ee282d510e9c54afe1ef5d044da1462b70f40473db84b412604b1575c03da1836ba06f967e70509d1f88274bdc26ec90b19a78c3292a4dec7875f0fd007efcf6065ce83b9d372e14d7fde48ceabbb4be3877281ebe220dd1ca61471916837cc0d784430db0f61af45af6daa130fcc0e4e6d113b80af7ce7e85a9b4a44be661b80f352134f04ac341c3f615ca9d031c2eb6844c16e98bca4a10b5587beaeae4cdd6c75f3f10f8dbd7c9f21da97150452b1bbc5ea8ac14e15cf8f0bb778b122d46da8c1c7ca3f26e2bcb41b244f78f39b8fa538df34f91843176f54c04e074a5f9bae175ca815c8ccd289b45d7bf2c3ff61f2f090c5c093fe5fe0751c909e9dd567d32a668adebb4771be135c3fee6628119,
0x41ce594132fa281da4a743a3c30191f77591bb1eaf09718af5abc139d4994567b5804d2172b232e6c34a0322fb7705e3c653c8d512cbe7480f660ee430b4d8a8936c14dd5ec5f7ad09346ab76e46f065c4afdf0058b0ed6cc4351eb360a0d22e6d8c4af87fc64a2687d9e73ea2d6d71f43800cebe3a54dc52435ba08901ab2ee2ce676480ecfa51c422da5093d12f6758e807ee11246b23c89d64f1671f25c99e0b3fc6651eda669bbda09e38e485c0ec822308be7248773fd3e5a7ae40bce777d49ee6e7aaa9f77c157cbbe9f4a12b7fe8d129d7816fd250862202e9ceb095684f9da4dc1ff7d0b69b926eb93ef969f55443feedb67c39a13372b9e21280bc399e6b9bb506870d7b328bd622e3d4645cbdb216de2a29ce5943cd41625e0f921b555b31b897bfb6ec8dd0a3f0346e9654e89f633e9374b4411948eb51864e81f8c90ff129f3d1bfacdf62ada60495bae5d64fcffdd4419190fca56624fb8117abf7ca4de221472ee8162cb55b67ac03199557ffa340eb4222a8ddda688d2e3c51eadc89dfd4e8cde3457d054ddc0ff047daee6cbeb7317fd5903d3dbba878c4457ac55ea197b3e7dac01009eb6b966e34b319cbf6b9feababa5c60f3d23fd15c3dc149715c46710f4e780900873dcceaed302323abac88f016a4c5ef2e473e66dd7a6e6eaddb56cb8d075c0f7ec473ce080678416afb61c2095aa98beb3442d2352a3da9c2a54390e80b421234024c8508a67b97065bd81637717a8061fe4f52ab30e63fd3c5fb29533fda95288df31ae7abcf4cf45e2a1dcff502f5a34827c5fb9e39d8469492f14689b0d65d2582e4c4470e887c7426f1e7c7a96688d7f8df05a024d7253170b8c4ab0190e8e987d2d19384370a4c408103a15aa1ba9b263c81048fbd44c918b6da02f5f9c0347bb2f5aeaabc80971a9840d90f63ed3caa18a63bc5eb4ec8d6bd56e27f19ecb144f358c53721183e8e9e29a39e0644d9185727fd319e0938d2cc6bd5510e4fde77bc7f30d1875426b3afbf40cd1cc577b9fac94155183339cb7f1b00691ad548dadc002a063be3d6ab969188f2401d2c4d43079aeae47ffc09a39d56feb2f1bcd5683a031eab9017cf2139685ed21eb03e9551c57dbe1ff80bbffc03e3b37a0a6cbde1d56e6f7a8d75588e713ffbed32eaf3dc72c77e2eb5ec1bffe99f578d8b3d74b664d580442b3ebb06dca2478532a79b6b1a8e8a1c351e211f1d1ff224ba7d48bc7c44491738c3f116a85e275f5cc52424f90b59946efb252a33711e09f19dda6e72a15e1274de3f3a351488040092040fedc81aa68842edb9b1c8c0f416aed5c8b19cd7766cab021532fde66a40333d41451678f4a923916aeefcbfa25134ebc6866757b31ee701000004348b346823061b962a8051898749425b4ad7af966a11d074cbc1fb8ee6abb0c90f005893c5,
0xf34faef24e626e9d7e35be4147d221ba6a771a56bb7785c6c7e81e994dfdcf804bfa418cd8087275b92699e4d976902d474ec29df9bc4c0ef97776c226137faac699a090ab477f60df82f73e0cb43eb7a7c84ced234265e7c8e263934f9559354044df2472e84b5830948676f603b37412a4e0fffe2c43b2b9faed586ebf160078f67d5b73d5b96e2ef0120cc24f31e4007c4060092070f8160cb32d25284cf6dbe82362b828d707be32743026d81411faae4ce12aa6e050afad1af010b00bc5849edb6ec22dd6dbd3ed84cf7326c5d0164329c6e94fd6f39b58f2b6ec6f1c3c52250f9323bde9764bd16cd661c7dd8b32a6ee626c13c6cd4aa4b2f81c6f4d6a82760f4969f8cb73ce6a5f29fdf8031b945f1e0ee16f7c9c62cd3af4c6096a03abb61c3856f1c377cf24c698d7b7a0fe98d3540dee0292fa274e2f4bf64ce331e6a694b493e9597eef60cb1f25de8ff8b53916b3e40f511e805e028603d3086b045d8f3528379efa8d284f801d00c225ff7a4e8632765660c88bae4a8bf13034b6ee00cb0a978788d2b350c29ce1a1c5a61dd321df38405285bae5a3f1068508b9eed1508bb93e22216c01919df3316273fd5f26cd4c9b9ee8132955c6fa2b8db34d30acbf89d2be055de1af60b313167ba22355afbf278425b8afd25cb5e99fd3ffefac90b65e1aa53fa874bc76ddf9d54b04465b146a22ef1e3ed0be1ca5151927b8ef417f50e2698273d92701f46e8fd431016a3018863426a110f062bcfdab6ad9e13e33e3a25fa86e2789c3dc715d720d58ea833b1ea75cd3f0b7820998a2a1f066adc15fbbc179fc818b6287a1c7cf6f3d3f99bfbcac743e9f91ac9b5c976da4ecae7e83cd7acb490adaaeb6959b57af0f82bee6d9ab2cbe4ffb5a4e4b4d8ab17699e2f352810098dd18d469ce58805003f678ba408bdf383921bb861f45ea7154a541ccacfd48eb7668803afbd0a5643cd5378f21d97c0a21842449ed40ea5bb473b9d307890bdc9a0c0867c62739bb2c517fc12085d27507dfbf09cde5b0c1d027b9c38651148206cc58aef66e32638cb8f21800842fda02a3d1804bd7d067060681620fcaeddac3bb2d76079564c3794a5d111adf559826723b6df9e9d59bb77a2714a3d64c800e6b6ed05d3ae27c5130a396c3a51160799e17c4fdaa58dce55a9c1a9335561d6bfa1e7cc1566d8216b8f294921bc14edcf396a5caac7f5cd80ce30fa1c9e2407f9b3bd9800a4594f1aa2d0934e81f21b5c89761db5f07ba66f60ab49d527c84ab08de3809b41da38e10e81b87ef0cb476c01279053cf49cbda0ab77ae8dca10f73fc7d6a04a2f7f7be9c396d62d12862499e398890de21845f37a71b40648ec996e45090ef5cafc945f54a71b6cd546bc58363422dcac66b9d21a9556f0025370ba6b0edcb87b7ab9a34ae8c6b037bb1d8fb63d3,
0x4a1d5790b31cc4ebbae4f850a40de1410cc32cae60182b3c9a84c1bbdb49f348dc1809a000394cf2ac683452c003036f5530196d7d50f74bbd0b697ad6b64ae1d523b7625f87e8bd29aff7eb7c6df1c51e14b8920ab9fc8b73a4593fda1bfba19ef0c6e43cde7e2502c42c279b2c3428a9073b060104df04e9b72d6b6f26a87a594f81618813ab84de1b26632ec0d9f74137c0ba512684f9ae72b7146bffc532f1d48796ff7419c81c07a24031f8ab852329f1c9c9e1982882f82d637344eb71756ae027bdda34dd076cd45b326d341857bd79c41ccb7980e37c1097942477695eb4ac6f3b1e74403880d231985272b68cadfee23682739d4917335ae9f6f2d32f3100eda408be03eeb765e07a9fb60297fd98440cc80fb1b35f32e626c9db777344aa61ff76a532fbd89c1ee16be55e1bb14bb7671520e46c5ed44deb717a53b2e258d861575bfe69457918239b218fd4e799b8a403757d448e1f52c009a2855f7ec6fb0ea8788e3e869ab73b3826a7bc95c651d468e28146f0718ea644efcfb7a27447cc7ccf25cd0b492ca4b4a77eff0575bed7cc2dec52991859ea6fb9f0968f301deb6a3a4866d8b8d5350449f4c4ff0f9779a5e6e1a427a0aadb71672682666429a42c347271d90fef6fe848ac402f0f1786b9e8051b22879ea06e2faf063fe25c055618356c5688711c461d61f6dc9edcd75c5836e0b848a0cbc68bd907301b9f760f5c1d4af6cb015e582fca8f1d8a82273e715fe985fe4621930a0c2cc1878a1a03834aeaead755e6902ff8ec4fa53d2529d8802ffd424e4490cd2f743d94fd2ce94dbd999d7e05c854d500d2c57b762eb1c75a5818ec7c513fbdb0bcec19b8f6fe430cda03c09cd501cfdc308782a36870c3842d77e0f9e8468e8683793ff97f7366259df17b6335eaa1b5b1b83ecf9a86dfb712f6af5ef498be6b847aa742393b4b0849e82250e68268377c0ff613e5b7ec9096e5ba5c051277153002bd0bc7d3345554680f937ab3f403a7866ae601763119c9943659d66f2ad82ee972ac259b8a63035064d6f2b86ff00d3ad98b8a1b93b4479c2c52388452b9368505a413674dc9c54666970118a92b1d5157259be320db22feb0a9bdddab7d7b06eb7f19a91e03e7ed5c28bd4edcd427384112d5046607f6079b66aeaea88aac9d09a73511c5b2624db04c64765d6ad2c12f1b7d728ecc15e1352c1f80928208ceb4a3e114a532d018c698d5b33da02551d4caec488c3428e95088341fdba0cefca56a360734cd3fc2923f33a332d8262a3e711af6d98e014bd14b3807302079ee5a55b09f5c9243739b21566d42ee5b98c1160300002fee9ba820a55abf72682bc0d924a1a20a895a37a41c8a50b1c3265f087229e4e89810c0c8927b9698f783b876b93251b2d85e20ddb243b174d141b72a2bfd1d951ac29ad9ed5c1288,
0x5f9e23f5968bcb10e2217ff5dd9f52ff7f071ec0a10d4ad093ace9b3c6e6293ea33545267d887a00bdb4408977aeae2ea0ce431f580b0a68077bdd2382063e5d4160f106ac9257e241638a97c57d8842f4cfeab9b93aa877daa9af6be9fb16b9cceb541112c834063c1d84bf7e6eed5718a277bc3ff1a5f8adf10866f149bb828dbe08c77d5bfb0b276095cba74ef68f6eca93c6342bf31583c49596316037b42fd3236f5534d6df6871beea6d600c9a1dbb9232ab208e5f1243f63975f9bec4e61f6a43fc84efc4aa2a96844b01b77dad601294f4ae9cf992e3a6bb5283dfafe8c17391dd5afc010d0d802f5a2358964c439c22058f0ba6ce6e16753a66daf16dc56c72346ad5b2424af3e6db367fa0db167317bf0ce0e3be20f1c1b050dd042015f74485019de42f51d56febc85d5e47c5c0c236554106d2556e55b4372ed612c404fce5922fa4b5a5056c214c91c0beb09cba4983ca72479dbdd6506badc801414212ca17b1b1ee77b10a834f3992a0d8a1ecaf798ed57db2802d0034fd63acd09c53d49f1bcfa17e6921a7940c2799aa5a1e80dbe7b41e9faf170253f1e510aa9d49da6760e1a89652a98e6be55ab9beba2a062c8fbe1c49074b4c277ce5e79ebd84baf280332f155de133ce13afa3d7c97e43b520b306974a51020b25f0eec14b9937e2fd292a521525a9f2ceadcbe773e8d29b6b5cb65c68e096b76f4535c373c4dc14633777f4a0509ae89c4674979bbb68a61a7e1ef54189524a7542dc8cb90ab01d34834197cce712206d4e2bbc9429c3c91b7d97040b74997fa057ff4d3fe7760891b3abaf616a523973734fcd43dea2a91dd19bfba90e93724ecacebcfc6334b392120d2883db7b7d8940e84e16950edca29a5dcc87ac5d5f9924384a45f48d39f16f172d82585c87f73afecbfd7df36b64a3b5fc5360e5eccabb46ffd8ada6ab65ac6e693d913119a1a60fad4e037d14472beefd05586a918f43c57e26755ebd588660fd905798b94e3afd9663e372be150d533d0d1fe65b12a15120a1e532514f9367932b3f72b86f0ac289c857de487e7916fc7facc90d9d084bf9e9660d2aab03f829f0e4cb5d09fc8f7f60551e9c44a168784d890584b8f4b122c718260dc10e806e510dc7ff6f4903e2b18903653ef85e4067bbae8fcec6615ca8b9c76802a9f27417d3632129e3f9854b7c7f9db01713e78965ad150c48a3b7865a2cbe04230ed88a50804c587fc56f50399dd5a50b325887a2f19a315b7bb6715e5288042c35f6c0ba78a49cc741cdf02b5e0977b2c2cb57eacbaa66fb6a7e04f765960ddb7757f1bbbca063c8056c26c5cd4c410b09bc57e6ec7d140cc8731a2e54006c1274f948e01580fbbbc8fc07c690e3df2ccf75ab56345dd04a597ab0b52e79a435c2a9c78b2e854605d6d851604e1217195e91e03e4d636284,
0x5aefd0a4abcfc4a92cfc7eb21e4ab25696aa729758bcd3defeb8e5c4b2b3be159117749a11f52e1b2f935b7382bddc2665c0bf07b2c75fa6b49993c10373e7598b93a86f92e01c7e77391587772977d467e0cd3c6c1da319bbcf3e1cc6ed98b12445a3e16dff382d9ccb5d15d4bdb84fdca6c966918e12fcc9f537a9f85399b1b94fca9735c9de3ef1155c4efed448be519db0db8172c02456557c5f0f3ea351ba36124bcc67ddea44423826834211e9865c99c4823aa53cf7d0169c06d139f7af0367fc87f10a845a8e5b3f6ca1934640bf7e4be10757789bc1146e4ba9f6396fa15caba30e722bdc707a0b87f04c13d0d84ad0bc89d8d1a5cdd95748d452e313de148bbd3c6cb21ef494742d0debb12037d43d1c7f70b179cb2ed29867eaa6caeaef3e934a2ecfb499f58173d3d8d115207b5d14bcd11dd84ff80aafac14eb7bd99ebca892964bd6c0d957e5b82376dfb63913e8c779931be67db67f85bf5e61a9ec8a82146f624ae2a5d7136205e0ee414c0750b0a44ef3b88357cddb59b87e6f7259cdb7af8c40ca94ff59ba4337e597b004be3f2181151bc16b42974967e76687083daa6ef48a7aaf893fc670076ef2ec59d94cbb3dac18736fb0ffd72fc8d79aa4ca02f4ce2e7a735be19c77bbd0e14f5214aa0700f2f403904d87aa29c9f04b4012491ee99f2294dfec6efeaf5d2c9be0986affb4a611ef99164c248638d8d336d52061d371229350de6818be11fc49fd4b6da2b58082fdef0591909db42fd8ccdcd7e08bfc002341e40b6310863f7cef0c588bc00982e94771d3aeb33a55f573f3cd2b9f605d3b51c18e5ac4ba9d60e2b4f096ab335cbc89e6a82cca0299906cdd42d6a55f0d5fed0e6a4a3c9ee5e0ef0a37b2a2366cc78c2b8c9f28c356f494ab89c8aae0ab588317b2c21fcea5f3687dcf82336a9adc5164dcf0060c2be873bf256b9b766da62bfad154a8d59c0376084477192141473cee55ade3e4fd7a4df6f25dd2777097e12f84de3652e3dd75193ba04c25c7ca146e3e6aa7d590ceb60b49e82a19167ba72071933894b29feff733a3b06d879a18644d5a01fb7f0248edbe4aad88469aa7846872933247693238d7a41dec1b0f1647ff5061cfb9a87b1c0c84910e93790f09db02d251a6066196182f184d7e1181179a259e6cd1fca358246b09f3e6fa0a06d19feaac2c4096c49daf87cd6faf8129b0a0f726656a042183351311128ef297130dac3334c1bed960e86366959fd4a1762f030772642d93108209b8ab3464248db0fb180dec29d385adb2fc11a100b7bfa971fcd6a5fedcd753f56bd52d684ba222677b064a83dd08de746321f84d71cd3f40b29c573acb5c50b73dee57aacc9fddf4fc0c3e92915bd9cc953c4269d90589d1baf102b743d97c462997b6149a65729316aab015aac6889f8552a17b8e52064c,
0x3d775cd2c7db6673b037047b1a6a1586a60f6133c9bccf19b1b7b09503d5b32b4ed4c8eebe5c67c019940bc1652426ad8e21f16e63ccb87ef8df749bfe13fb445341085c52cb0b4b9e61818d6505480e6040b6d9bc20788b3ca8d85f925a43dd7ca72cc779f8932973d5cbe80b4f02b0250592bf44cd5253e38c7901b3f9e4f00d9da778303eef707af97c17a9b3d41a82c5b48076b9039ca2ddb2e2a90dc9858167c76bbf9fec9a492862f1f9f7c0916585d53d1904acd7a8d5291054637cc1ca442385d75fdfde4dca590c9e437e1f97ccd2885dc4055f18206683327974cf9d6f7564273e5de5afbcf882fe7e12ca04ca9b13fa6ae7da66c6a90190ff32d2eca63e4e1f368550925bc30b9e8948db64ff846927751953ea9141c22afadbe0cc974e5bdcda5157e91a187972f5a91dfb7bb483da836fec1f22bfc3d32fd76029e08e9e097f42501478a3aedca4fcc50aac5cdd4f8177e8c1d26fd26fc502b6a0d60cd67c15c8478110c2e99afff80a6ba59d8ccfc29f0e63e7b00cb18deaf2cf4c733dd8400786fdd0fbd3340b91e29e4300c8bbe079dd7e9295181350ea5b47e2546713a3661978936a5b4a542cfa25fc5a5811911aaa1e6af426d4b1b2dac77362980a3a673d02f4878dd939cf85c36403a1c7be2151303c0300768eaa408777eff356a462d13a06bf5fb3c24f4422fcb7e837ba61ee4c2932bc7a5ebe8ba1a8e1a77f53b6540199b4668320bc2808c2f79053d3fc70c2772017bdff61b4b633846bf5192d2ef36222079e102b2e097c154f69325ea5ef56f4606b6b32bf62058b541dc3088989721072a0b04f9b0c9e653732b37457ed634ec63507edccc2ca20aaa2589f621276ca85118038cdb0a4ff43da31d263ba47441bab1cf41e700d8ee75fac56535c214d80fb971e9717e61e593a4e3d0380972fc8197c94720e29647412f94fd444f305cf11caaa4d3ab5bd078e34e13ed87477e4a598098436237667f3e16f0ea4282eac08cc940b5b7a6aa1fd2f4863bfaf685bb5857bc6d1dde09d88da7b85f5a1eb7ddd564e12918d781822fb6589509ba6ea993905cbfeef64b306ac18adc0e531701322e0a3965b5cce212004716f7841459f3090098a3f3a20b2a95e3df1f91830adfaf715d909a72021d515accc7d6e90d64c800385b2f9e297ba1b04bd160cc760d15ba707f4691d7756b2ed1df2ab704d1e44e225acf72a7431a1ac54beec16c1c0025dfd63b97543e7ff73d9141be8d349a46d72ea8459a501cee695f4c7f3e3d65f940338ec8f004af274498028b8f3080841dbc81fe2b2d4c1cafa96f08b3c3cf98b669fda4c13c1f4fc7cbb7a14ca1eb2fbc9be78974a234940e80888f326e6d272a5983b419096ff41e50359e230f2ae73dd06754dcd56b6c4bce6f1e087de8535de1e53b332695930197560e82820c19e,
0x3fada75fe9be4366cd31b7580e33a5281e745d194c9218f0ee7557546b318c24e397ed4f214d27ab7e35ade95ca1ee726e8e8ef7b78b456b7df0a62243409b429b6120d964787e1d71d80d202cb91336ebb0df11b444d5f1c9893760e4c1932d3ababfcda8f1dff2cb99e504ebb9fb28cb1949e68cec149223e2ebea4c4119fe49d7e703523c4eda9f4265a7c0ae37a3759a43cb08ebe7be7ce4b877807cf2d2fa287402f28099e91d363bcbf412926e0c84312b0b1f59b0822f1c0b47a01baa3d37fbaa61996eb3cafecb32f7d5fc1c229cd755b023cd6c43c9bd35e04df2bef56afaa0906b7b97465d7b157a3334545535059c3c803ab9ad2e8cda3e21746f66eb958436932900e32238f8f0acfa5f11a1e76b6f2af978fceca7cab8a72afc87e89ab32f506b2233772954a20645dd4b8f68ad4e1ae43457d244c0702cd0fe2d89dfa79a7bf20bc2ef85398031ede03bc1b6ce3d76572c7629e8c3ca9a675debae84cc24abe95087ad150ac6dc2975f2ed6124da67207f19308c25df39395e3f75d7ac32057cdb5b6d234f7d954ec0252cc9bd3e47f307308eaf78f7ec20b4d313160ff361afbc8a7e3d66c4548f2ff8b4cf93b227ff4d5399a1d0259eb2982cf068190242f3cbdddaea36e416e6eb63b18022260deb32c6beb6f0855f24917d9868d4905106db773260bf6f9f56fc840dec6a013411331e7e0a26a1f42d01031e70049d312c1109f888320c6347b5b95ecc3cd9484428e934a4600a08ad2a9935e13cab030002fed6bcd5c4e7e0a72b4a1658e4baf0e2dd10ad7498cd5417848765d008f76778239e0c1a52dafb06a63c46f388e9d7f3879e45666f274d0761fb4e6b8c7d97cab3307f9ad94b50fc58b58f5e1e33d93c4b362f913d03c53a32404b3a4bc99b5cf4422eeb6b9e8debd6f8d97e8c330854367f2b6b1a6b0f69cb300e24c1c4b3df00d21e89c96c9e80ac3e386ff667ae44dc45639c73da54d7c084d38d78fa21fc08c6cb0e1650d2965ff1bf90afb628a306fde2f8ea8f2b846818aa3432098bb01571b3ed1ac8cc60f43b0274e94438b597b6363f13891e1c3c18d982bf0688736ff8df3e7a65d3b67d6a40e3f279d0f99d082e85a98f956b854d5e660abfd505d7a676ec7f3103882fa9b5f720e092db01fca27fe3e0ef3f84a3fe4f6f327c4344954166e2b6722fb9addeb96b6b1a6b15e2a6c548b6f42d5f610543b9bd1aa77c88b775ed98a0634f114df739161ce0ddf638c2ea9216291996d312c1899dd3618e9e787a4156f112f4822209b07ddf6a511d68d7f4149e5960bae67e6c64c6320bbc230bd5d9db53037a63a93768b2a7b9e638db150c587edacd48cc35c7311064238fe42c5cd77bafb67611b4fde9242f4ae015f1763aa5b688a2683b93729ff3d43e21e3139e9fc33c133b6dce86bcc932ce7796724a,
0xe9aa8e4f1a8ffe858b2a36d77c4c12af18026df2e66f96ba9285ebb1c166057da36505579f0e036c94cc346c82171c1aec6c5d8a3ed60398f372c8828f2ab995a4e65842eda1d53cca4207bdd8a2b9d39327f8264774279a2cd8c2c831c907af24da068edf0ea8bb86a667df965aa15bad76fee213a1a49f9a52453a10f72b769af4aa938e4c69cfed64d6f1607db8f499bfd016bbf6ec864d93c73fe7a22ad96f860198aedb805c645d1957f1fa8af3f7fdcd97e5f0488ac21b746fee3ae19b5b19cada8cbaee77421de108136775b0d1af1ba679b368973613bc3f76bfb98366a73d0cd37267eb3df8f1404a811d5bab57fa9d90da53c047c00cb9c8e17c764d5a3b88596e6479e22eda33ee68438503fb8020902dfee774fec3fd7b6568fb41f8503ebcc3389256fed4087d37f21508ff63227db51dd530e5a774c9a2eeb4be204b63b20d1cccf82a85e9b0fc114e232aa1c20c365559f7da230df3dd8b2d4986241295dfc4e8ceee4941d79c4fc579c70cb2745e795195cbecf44019a8324081224cb4031bb619275ec7b5176a14716a23f3672354071d7351f9b22e011b5ee6f7b8e59649996c4b9b9c0f884742b8f94e2c5bab68e63f636894278f938414086b511f546ae205df3cf4851f18f47fa9b1e1a64111760ea2998e5f2b35d568d014904e680107fe0dcba71a53dfc7cf82c7940158ef230f1aceda8c1d8fefe47a779c532d163885139d666fe56f550419227d78412f83b980f315dbd167893628cffeac77217aa192058d842078e7867b84bd626f66b30982d76c9232fe9988d96016d67a73bf37e18f8bfd0ef6082ad2f6efaf56c2516699901922748c80c5e1a9e7edd1d5f6afce92f7a0440f4b0a7daff26f27c80a651ff3a0871afceb9954a699feffffff0f6ddc0400fd92b4bf490d7d2a7ac28853b567be47640fc75c576eb990b28b19c068a92c52544f9b6de1cd6ea213ac65deb8a54821875a4a9fe7d93d5f97679cab5e6d922447d2b3908d2b08fc5f8b547cadcf91a77d263a6960deec63b99a525fd93401d974257c6afc7e6ff3993df1be8a8111b519fab87965b7cc7bb38519a55df69a4e6a01f6be4e147806cc25e654177ec71b2124eef59e9ae892872be1e5d51145a74bd8b6ce414d0c9bb15d926939df5783511e35c124b8d0d98083014b3fe2d96b530a382b8ac53ebf12c4223aafdab7cf137cc5f549316110ade8509fda0cebf80f13ee0511a883130b6cdfccb30373948c910728364104e0a584ef4457023581921b22330ce2a64abdcd0f05cb2efed2a24ce448e866efbe10d8edd9f1ad2f64bc85fd1a716353aa7cd07547a8197de87917a7043d378ebb3bc8e1c4f30a3aad903ae18bca296edde1c823684743232ca367e2cd1e04748cc6f0bc6ebcffa07e0cd111aa2d96e2c8cfe4f2ca8cbd317d1560bc,
0xd05afdb5febf041a3140bfa9825a777834ce308443b7002b53d692db4a216c3fafcb5e83607cb4669f3b6d7d69a1f2574292c4814a9f0753d4909e4693d4f8032f38001deee55b15b8981c834b88c9f440ce11781889c6486cb035915c10c95f6b636d05006ab7a8a6399aed16a96b0de74b49dfc128124e90278e3d2f41c8bc7943945906e0c14360c4190bee14a9520ed62fa38e31f63143d1e817867cb16b75dfc93421a36c606cd49f955e65bf194018a1657d26f89c60612fd159147a2299e6e8a8a365d86990e1236e00a51b44347c8f67dbb0d8faeabbaaba6f60922f9af3d88cf72ab8470fddf965be5caad876bf7fbfbf90c5820370cf30c4d2f03a1fad4a5b5428cc302b822ccaf4d5bd3c10fa794e2bcd5c5455fa636e3fb489fe64de3e3202f6c7ea68166ada5d10da63f7c30d0404d1d4f7535d706606d4ebeef79c32e7ea625439f081166eba6f81cbd0d76b446289e5a974d22fadfcdf122fe6ec26c2471638c0f6f9f228a9945302034034126b7526eff25283f7683a4bde4e5d4045b0ec014b959c8994e10a9d417d47cd20f9442626ea57667f49f31a52f5bfff553589c58e0b04be55ec40eea693809ba4697a2bb8fb72c21b3e14d902a524340d0f06ae1b3c5e315726f5713602000037f2c30b0fd26ea118fae5f849b560a36fa6fdd91859f2b4d75db9aa92af31a96af6964e7681626b3ed000270649cb25ad876988a5f98a1ebcd143de61a480b1ea5ebf5ff89b43b7d7ebab303580b74e443ac274a05523542cdde171b5d3350a512d085378677c32438918b94af18b2020b17301aba3867a5ecf7028792044ec5ec9c71969f27e299e9790fe9ff39171d6d84b59742d71e1d9268b66f9913e924900d5dcdcceab3a49be11a50696661729d90f47768b79257ef256d396dc292a0f86d846e9550413de11acad2b3c6e9c30dcdd0c58dc07f07103d8f4b30a9932cb81b1949bab05fc1541ec3a0a45343e334f4f97e7c2b94a6f250846c534f606b1cb22f5c69748fdc33c130ee215b10468af7c7c1d885be3011e4652ccc327402059397f2df5fa5c169cae135e664ffa7c8bea904161f2dbb015e25f0c7a927d130c0acc80034c412c57902ee6fa9f15b532bf70e4a8bd3818f5ef5d49e1f79aa9d348d177ea03558bdf57a14869b5907b7cc8e4942e771e845d42aa096039a52657dc92fb01b57ac2414b75d4cffc80b5d446cd37f3559780854dcaeaea97ef3cb03372fef2de2dc49863e3dc4ea58c373b488fb40bf248884cc28325b78755279030aacc4245e30b429488bd474da5aa80089994f530e30a27b3d99749bbaef77387d626248b14d4e9e2ce40c71f2318b587127fdb882e247f11d933b6e2e38fac462a3e163c3988fa2d8ed4ac32a4524d6c4a41b5a58021c39339ccdabcf5aa3b877e6cd26513e3c0469591,
0xeb548af73f1d8d9515938e3523248c671f8c14ca41bfbb74c25afe2366321ee9016a14f9d3a9c2de1bcfedcf1bffec6dd40af5fa573ebae3cb6820baccd128ee0c350d85ac0f2805951804510fe834194e330fdf88fe2118b5d51e83e71da55c095b9fef172a02ed381c82518995878189b1c1451cac15d7e45b7daef13f5f5c68d6a572b501c9781db8a1f9ac9d3bbb131d9db27b24e38363d33ea2baa5b057f5c6fec8f333c5387b913108be5d0460ad573b1e310745c5d74b6ca054f5f976313511143315828614b490b58f1679547b29d10f90af7516dcd7ff6abed875c0319cbdf153b57d8807debc92a6412c86a05290913b985b87d989133dd67bee271d5b8d4c76d30bfadfa9a4a1bde60dfba5d7df435f80910f16faa8c15791d160151443ecf5650f4af7fd9f3505505d6aec5d332499f2b4693a77193622136999d2bf84ddf1294e3608bea5d28e909025ed64da93c9fea218fbc44036217a415a27c38bf8de2ffcb93a88bfe501ff3ba542aa3bf099ad557ce04da98cbe5bc6ab063322305910f4a1b9017ae9066f68267829981b7f83382f24645eb50b8034d2bb2a5c72a7d129316d858b0a27a79810a0d9da1e784bb464a9b4be51d0d2de52dfb346b8924d23f361d02b6e2bd2f1016aec58218de816aba2679db902faf0b102fc60a6e2bb0e2d9bc82a4e943396cef99332f7eb8d60728109ee97169bd476a96873baa6e08804258a4a2cb640c5ad628849ca06614c7d82537404f87fddccf35ebee8c0178113ebbbb1afbc0a6d9abd9eaa04c55a236f8780a1aaf4fcbe1ab3fc372fc48a5b9554180b74c05a1461feec717dbd86eba91da4372f6183c439c6d276f2ba788221d9492d0ffa588aa5212c67abbb595944d74b178ff60f6c4ead72a0659064dfcbfeba3e3fdee7abd9869a343a2393a4b18e799a39ed3a3a85fc9f9950fbe6c1e3d60263dcefbd49349c76fb3307f7864975c114597a3247e20501556ebc8c9674a929f040c4cc4777bca7c0a3107731e018d581df86c0a89e24dc1aea78ec09dd932917f0c597906a61232387c192e24ddd29201f96e0ce19f9d218df9565bfcc29f28620ccbe1796e3877a7d6c7fae7361dcee51f4987c2002dcbe30616b236c9e86d20f9b216fa5581822667c7bd68013e5f5e2b5e805749873ac7abdb0d672449fe8c7595f89180db3748d32dc72138233c203b562e0843c9f00bffbc653b4251909eaa420324a73c6b7386d40292e653d413aed93a6b3ad4b82741ff3176137da0482e2924e8ccd7a4551202a548b47e026c2d73ed7fb370b5fddbf3846cc5f6a9c032d146c27e3e45ec54240767956588e0483b8e2dcfb073520d7d7915cefade1a874273f657f53def819faeebd854c709e4d599ba67aa552dcbacb26798bdafcad075e21863e6b929d8e84fac5504b2363fae08eab,
0x730877d183a2e92aa61b8f5123667a96c24d1ed33be81226ba7eb42928d866c507366827b8f873edd8dc0c822562d9e17e3d3ea4dd201bc9593570da550a274338078b95e0e7864b5478cc823fc47bf693eb98a3cf0c0100edfddb1febb31fc7f88c164824232b3dd1655c90d7b37ddbbafe0be9aeb29005fdfc101987eadccc9fbad3848112bc17f2a8c58846a9596d8f8ce638e424417d2e2878ee39776ebc9a27caeee91aa44a4339db119c88b168a6a6c537173fce5f79c9927e4e7cc46777337bd8915eb339f9564cf95304a0b358be8aa389fad215b5f9ce8fefe1036bb1edb42db09714642868c68a38f87158f68c9e09338b73423baf09b0825c7058bc82d7123f89e88e92fcd7dd078024438ef47cf15cec4776c00fcda7b5a21bbcd538d0a8912fb19b0cc8c7328e1f73d79fa5ea1472f0f98b0c09d2e4a6bd07856ee3d038cb47a769f90c6290a498c2ad97b1197950f097eab159f972c15087ac69cebf93de195b06da75d25d3fff019a881cb4fd9fbd41c40219affbd01fc045eb0262303948f1dfd4ff43b99e5c4656832adc73f03357c8ef7fd35a8c1faa0871d6f00135cc60b0d02fea26bb86a17b360a3aa57ed5fe20738fcb46913f5b159050c88374b5daf85dc1c96f0caa702bc42edb5ce5ec4ca8b9d54b79c3474724a62615cf6f6fc0fb8449eeae27a661033f38f52c684976440ba0984fea84ff8edaaa131cbc57be115e83c196fb97ca725ca56c991cab55ca2f74d8f4b0160a5ef96c21bb050ea7b1871f3bedd3c81c6f6c6832607023b5946fe9f0b2f9e1c4f9e435cd686697158e2e19cf540e619144a373be0a5a96d71eaeec8db91a40a20b30f6e3c2737873d4e72a83fa1a8c3439c9d10c488cc636b75ed0cdbadc7d64154d6ce167e6c43973ece2c23812ec7b84639eec14be4fe3ce185f523408b57f12a3906817a339684b3d8082cab4422116d733584ee45074c9ee06822ff5585534d13499b64ffb60381fafe86174510000009dfdb47876fab870f01d8b6cbf3498e84a9a1c3bec1cc9f8ac94cd24faf7f0b9a745ab2d27893b973235b4179d86dbc7cf2e18d9f476cb5a286f357978ad7439478b845e495df52e2a8d25fea5afacf2a046794df3cb03dcf8942ed6d1953c2f9af1940bf3145a406c36d9032a874227471c6b583c61ac27dfdbb5b995dd48482fa44d74b97a1a7c9d32303f91505c826edc07508ab3542e01fd0ac0640d6a31a90571017841e5cc55a9b456737e63da25ef2aebd50f892552703e4a9c59ab94baac6c4d7f371a54b85a06a07270e02ecf0f5627bc72b8876772806ef4b130784b980a9973f1046bdaefce13cb996ba244b9c672b7123308481832e9ca8c516ec953599c340e79fcf6cfc16343c08214d569ea917e9fdabe0302b4bce963ce7d9415a1a55ecb550999794920729577,
0xd986896e3a46b76c3a10668b8dfa042ce558d227f5f030ed479162e4954726be9356535c2065fde5ffde2f140f09d42dace0028f044ee749e5745b59820acb81b02c1f063fadd9f2a1ea6edacc7cf716ae453e5042bac4f001a07b929110eabc8e79d48884a41098dd1eaa9512056e066e03563a2bcb8293e1df8fc5be9e9b83163baf301b38ca3cbbfaedc665b4e3eac18303c117b0ed792cfa97be885e234c302680f5489897ea9a453bc34a7d2b7f8a4950f3d942dda4639ba542adc4c10c52d690267bc8a0bedfaa67d39b031777a4833f91a7230fcf1a8801fc6543c875155d6d017312320d33f6eef62093a200f71acc5f0125b70738f707684d296fa19edceb04c371cfd1f05b5ead530b8e52867ce740718e600f400293a4376017029af5cf0482eee576e3d68bd0fa438110efb875f60c76a684fb993fa3c5ab8a4ab7f86470913c6589418a15ad2379cbf929a3b0ef53016777918833c1b7eef69030491030419c8784188a6df71c66f5fbc19b705e02fed8408f38243d27a5f8d2103a42601903813f50d186d80c576764980110a43c7181368d9fa2043b60184a6c8c1f56eb4042db82e73612ea109491f10ec6e1805c0adb516a20f09af4ecbdacbd5dacc980ce376cd744cb9f2fb0663d12e9d1e383131c2af8ab7cc6d8d8bc361a0207215b1ad9cb6db97f1bfec02d85d91a1be002627c58fb7d2fc256184816a6e6f8fdd70741cf0673b1e6f530bc3f8604b7500992e20e63b0178fa9394dd775b091feb2e191a3d95dbe0e5513c4ba1cf5e6fd08ae45efb3a344de4d79af1ea98e5955682790e5a508e013d23c35a9c38af90b14449a54f69cd8015784cb1cb3bd5bd0dec95e5895edeb9f135ce3a2be46fc27a8ff8ac1bf3a624fbf945ecb66d7e9adb854bd09930e648ede828b832fdca58e1d683d28992d22f02085fca116419c22672e736dc7382d4ebe87aa32486b9265bde209795292ace2de22886cede4c25dfd57d3358c958ae670e06bda8014dc50bc22d7cad342c1be540904ac423abe8be2da95cf3d3ce6706545e23342341d6af7837b1af29341bfbae9b70817fb07a740ea66a74bce77ff4f41133f377ff6cf7e0ed331e6467c22df3a7eabf26b72eb1bc84a29806aaa0b6747a6c2bfd38d540aa8a104e9cb36873d5443f3387c9d6213b5287b987bf844908ac129d47bacbbdb2460d1ab380954f09e83d02a57e75341ffe190b2d13428ce939ee7aa5facc9fbe5a6901fd0b82613d36f473434aa4af0ab0c9fdaed217a0e49f8edc4fbed3f2441aa9959a1572cd66c8867aea4a13188c8421691354f59322076d38a944a4ede80d737cecefcfca66cec9a37484bea09e0d8d9e2c5fa848d6e4814b9e9f30e2ff27ae1603e4e526b592e9911d209c8c96a82307eee0d0cd5248b3a995f21a6dbcb2037e5ed19e6abc37b,
0x32c9374022e1d98a4024a9c9f273b13e84501775a6ea9b87103a4ebe6eb3699155f2bffa803872b21b8312f8d1a938193b477a42e9d685473855289d2c5517b18854c6beba72c4350712c474fd3115e432ed5530a09cc23ad86825b670c0697829c5de333236ce1de60ff30709a19d00e07fd36a0e0fbd81e634b3bfaa16179e808e5d39790c5ae3ab363ca3ff767c51a817e4b3cca632b028f7953131c5500000396c918be482e255bc939a12a2ac6dd3c4fd45f9cfcd1b2bf9305a37aea27a1d2bc5a4658eb08de4da868f7e9cb7ffffa26b51300e72012b8fb4f790221d964b9394e4e87d6c1fbffdecabd7e5856004bbd748ed8dbfbdd66bfa13d05411e4ef131f464758f194209408d29a1c1cd7dca701031a756ec864624fc508a5b5cbbf88edff1d6bf3d1739bca8559f09c55bf6c0fe48072d8c7c5339f80507eb9dd6bdc83569eeed14dafd62ec111d8d031fa90e58febd0379f310c427af14b0789ba74b86197bd0e97a2b33054bb52af734814a4d045c225445c45942b4c571e69535eaa7d336b69386f4516a58b50b4054e06ce648b940bd8c8f74c07f91575be987df81a0b61639bff683f8cc1297ca81ffd4797ec2b41595543aed428e0e5be8f987413fecbb6022d2bb09470bfa90860495b23373ed74ce69c5f42a180d9e9be237b480b15932a8313cf735e3df4f5a33b0e82b631d028997d0464bf24eea5c32cb6fcb4a384a961016a32694f9920de12dc040cba36d1703e09db78c33aadb5f1ef95549667c768d7e4b353c441323dd3dc1f3900000324452aac661021fa164f725ddd31271b711f67c618f43abe6580624a1e25c0efccfa44ba3a1c9d4e372a8eaf109d05d5f81f44f237043f9f508c2e739c59080289a2814ef62025612ec16562673dca20881ee2ec434734a12c260db86e0aae88107502335326650fec2cd7f1fbefc044656c91675cd80e88abfccdbb55db40dad8365dee60ea7093ad73a5d404c6927dbcf1c40735e1615d7cf487459e4870fc7f6875bbc802d475b42cde2bd838471fcd74f7501204f0c801e9d248248503f4d7d7d394036d463cd1a9dced9204ccdd17e90ccc44966f3dcba5ea18ac363827fbe61d75232e50e66015e6689c6b6593548340535192ee2f2f95d553378c9a93c6d9fb70def49b843854e718926f567f098ca9a1b02a6a36526a99b6c32d08f284b5e56f541be2766721cfca1f62f124facb144c1c86c1c68ea4245dfd4138f7fbfb06632b95475d249c073dd1955f673738acf81a4d33c49d8c0f3efd2c24f02af4ba328e89b1e9144679a41b6f4cb75229873658f7c605801692840afe82300aa0f7e592fab321d3f7ad4ea8f344b93be279d0bb24115a36aab01e9ab1a0f8e85f91bc5b52bb3ec51b88f06a4df0d02d7f063cd46c260af122ccd4718016dfb56a223bfb7cad8,
0x53742408353eea0b1b61e72874f15e3ec3a891eaf607d7af00a4942748d29a0dc78f05df0ead530b0cd91bee8227045bda1f830646a0841fa411e93a7d8009fc4a12b2c4fd02ac832bedcbdc3d3c4a17ac6c835d19c5ffeb0b83ddaec6810da8bbdb71ab5ba47548bea252fa43eb2649bf7750196c56ac9a770700b57ee341a7629ae549fcf0aefe4494090a4f8d6b9b7f6011b81285e0e9c3cd1e3869a845d052fb986744ddf68d73a6403d72d6d3da8a99e5aa379ecbeaf027cd73740f7b5494487effa052750580583e71d015b9cd302014333cf5a164a337d9ff6536b9c9d60ddc848f391d182bcd1c2e3f25f9d61b9593db96f59af3db8a132778b8b93ff2d22fbf5e2d2b23ac60d9ce24ecd13ba32b6067fc8ee28f98543e756ab24161ed53ed539ff094c3cd5583c6e5ea628694297d28873a9a42207630332085afb8f916f5d0740c3a2fea4db82ccbe83925f9e9f25443c89e8f441677ac5aced90936a8c2fa8ee91d2829796ab1356a90dfb973c2ec830ef154ca02aa72396fca365d8097d6b75cd6df42b1878afa8fbef323343bb34e338b9f9a7db908f322b760055e6cab05235b27b580ee43c3e8eef634d9836066e0f818e773ceb91776342a8f1b22333a65be2411c192bb703be1816f0dac522fbda91769c79e5198e7e4330d85bef6f652698011e8a76594d9449e7839e91f7392987e5f29fe44fc53b83e3f1ad5ac97ee16c3b46b40dca59505323d2946375e5b57d6c728443913dbe1fb4c3dc84ada7ce6ce1639093e40c541e99c7b862fb3f96dbac8db41b5734d441425c6bd79f5e701d6a98a0e5632871a3fc9a7ebacd5ec4e31c71f0d75e134533cd3eda43845755598d9629472791566a7823bf79df25ce673a7b8907ddfcd3d7822c9db1db7ee0a244510b3847f43b36c628e12e8581ab6bac966f7f4a3337ba4b33d399d121fef2a4899094d6f341dffc04f59fb4768949246184f07023c98dac7311b5932eeb5140d20bed1fd69cc0fac7f45f50eb61adc7834320f23624f3aeb3fd8d4fb268e5c76df7286cc653aca86e68cc1e08d4c856d861befd57a4ae99911d2e53b6a18e006a09b932f03362689c9ab102fc3578260dd9388ae7a1238ad430fbfbd9883736ac632b8390cf219f02d92793c6549328e745977b929deb1c1381a7e7d7811f5f1fad6864efdb862e2c50f784a85ccf2a8c5285eaaef8f715a7124799254f253527b869b2f90d31d49615c9546ee8298198b4e7b6d73415234f35f26fc0730c0abd1f61d25219b99e821a5bc8d5357ab47f64d2df05642dbe2a5e2f728dd3a59c83b30a20a35a492d5a8cc88fc1de6d98e296e01355dc8bece6e0e8af7a6f108c57d8481f39a08ec20652020ad555156dc3fe5ed5f89a5c3d03e9859c44c6fa5024f816d2b62766cb7a8ce2020965783d728b31b86709277,
0x9690c1ae0da222777384b54ddd9b884483b7b15fdfc6b0d281caf3bd62fb605c6068bec17ee3a99cfaf3639095e62cfa16c1a077b4bed91b038348f9f6d989863ebfbefc021961c33dc4564cc3c42d17d51e8244e8c7c343e3f3cd27c5983f1db13e643561239587dbd76588d716de9097ce3f4a9df2ee5f6436d92eaca2cef0835658bdad7e85c375af46a624aea9a4197b88c59dd3346fc4ac1a4284f1f873c7a9db195a948b9dd8b93e8d44ee3aa32eb19c7edc8f0cd1a6d1d9a41513de58968333935126789b0f7452d0dbd0314baab946eb4adada0dd431f97208d5c51407ec69744e35c6abc7cc77ea8a6c84d4833141a347859caedfdb4b271f50534ae957a73cac52a395bbdd855bf082c39823ea0e8938ba70cb68d35a6420979b3861bb416679edad29d003dccf68b5d28696924a5a9bc3e7ee8b9894bd99083f7add00c24c3e9e1f517cc201abf7a31c7a00fb573ffbae68423698b9ad98b515a83f34d4e0653f4561440687e27c2db41120212b9fe64dde6bd5ba79cea7f63bb87ff20e865219aaa23437bf302d59a713b09ebdc1fb5ed530af2010f5110b47ba0f1477fcc52b924d3f74e1d4c7f74362f6d58917be202b3245eb2ffbae265df97213702502b9b50b7c75346a5ac1fc928a35eaa0172865846de783f13adc64d55eae732fe7754aff22a98e9c5b35a1e6d89dd7eb77b3981c21893b387050b7c6fd1be2b73ad71bbc26f792a7d1154376701dc6d65785f2886ff66c6d24642c6cf997b61e2b5cec1d8866a4e46416edeb4c643b7cb0d12c5bbcbce04dc6cdba5538db3e2f937a1a0909dda57c74f15cb9c9850f4676cdf507b22b281c18bae93b58e1b465d317b2ce1d7a6716d9e3ff68bdef498f72c8fb02169b3063bdbc2a61210dfacdb42d0dd8d448ee106e31af18b0836eeca22017c1657cd8554f615dd62e5d735b1db5b0f1cbdb3ba16f5b8418ec6c705b4a84708d2cc016d6161218bc76bb8d52803f2421580aafef6f794c99f43a105a00a6c626cd5a42360087fa63cc487e98c2d26476e58b1303006ec20c00e2d0fbc60550a5b8625629a96efbf5fe91be1ad4e692876a967b629f6b823ef318a132dec8e18ea4c11fef0b9af3ca90b11ffbd2c936c66807c9d73c04d3bafb5b7a4943e667073a43b1a2270a4a73448a2e2532f6a4c8aa2f363ddc41b52ee2adc650c0b7a5f042017807f79ddd1f243f53d83da3a1fec22f3c152ab0661e64f9653eb60de1744bd7ef7f6fbf95fa3afcc8837d27f6d565dba384f93dc7a1edd1c27e011df9f01acf03febc1614c4957ae55886365d1d19059ad09d3826b054ed9660aa00cef4cde64c6a24422917a2306f286b36ed2a2b23b1bcd008680ab05ef67be84e90816ff00e4e50374edce010eb6fde6e7e81a4e8d1402bae3dbb91ece304bce6474d6312e75c26e86c09,
0x2a177cbe86d047fcdf299da0319df8ee289f804e38e4a8d08febe7e78972111abcbf36b493656561085198785742e215256d00b0753975b2d37a4ca435512f192d7ff1d63d124a0e98531fdb2b1c896ea8bf676f5b7587953606c7b2726f7d8895d8f743860f479ec8dfb0cccc05957cdb7bd9dd1594c1f3cbb0d0ebfb804f6dedef2b94988f0f259978a6a2f50c5ea39af25211d25e31fa04df382186c67aa63f8d3686d95f8dbfaefc683ed6a267abcbdf349103094568b6509f25b147894789872208adc38fea116160e5de7e788c0c53a818f5134879857c0f771027e141335e699f218f7b1c3e64cfbb6236402dbebbd2ab353ff20bd967a1d972c057030ccf0d5d83b36cc72e5a2a4df519b91ef150d98081ebd5afdec1f4041fd35a616befad8fd31d7903157f9f999d4bce116d5bfbf8f327ccfedc7b218aa2b6532177031bfd4ff25fa8c844196164320d679a0694ae424edff3fa9a891411e721f89a09baaaaed6d7826062550c93658ab2fd0de89e2fb29b25e89e215a5f8e418be0f5fea1bb9f145efb1c5c329efabfe57742159ae63ef0d8c72c29cd1bddef07c6d3fa72b12c9a306a00106f25c6caa49b8a01afcfdf3000568b7f00bf4b38f080bf29e5e08577223e62bd34f1b93724ccb7e1fef7dc52af18f6e9212aed074d84cf157f678a08b132f4f15e39eaf0e03741326469d452195bec04c186e3205abd2b97558347167640dadc7e39ac9b5f9fa0aa95c93ad167487b1704be23e8e89fe4c9f7034f1bf9409023ff97e00a8b9ea98f5543f63001923e63ae518d2c76a8677ec5346ade0d86953d2d1fc0e967dd42b670954abee6255b5711f48c1930e86c1be2e33bf08aec008f3116a1812655f201184fcae20e2d0100bbc4c7463dfaff2d13da044fcd73d77074fc1b73fecb9e19602f9562db49d9a0ed4caf502cda39b6d325de9ea99c8e4519d55c52bba54c544fd803e4996742f77bb634416b8a461772a64df83004a122f67d543cbdfa683933c00d54e463babfac4d7eee996b185f0e58a8b1038c8ef29d703dd2ddd2d9c5ac863486824d4caa6ec057d812eeb95ff4537fd2df4265156ad3ceb51e2536c36b3424c8d67bd866c0bc22d810d125d51ac2fb62fd34c047f2a4b4abfc327dae6fdd9d271bdb1c4b30320fd766c8e5a8e45b4edafa9332ccf75ce2541323b977860756568048a4715ad1c533df20b484716ac8ae14f8fff541b49c82300414a5edbcc6c4885c0c79220fad81c3f901963e80062f4fc873a33bf08fa3657fc377dc30ee618de74a824238646d24cb4d153346960a3a06f726c266816bc5a913d0665ea2a44b6451a5f7d356f3bc931f9257e69e7a36670a6d968e926329910b84060211c8e3a1d041f143ae18fcd5531cebbab00b81cfcebbb9d25e68173bdea53577ac7ac0d20593624fedeb54,
0x9b998ab5da7555188accdee6e6ef5903718f4c285ec93d8bf3b48257029d947349cf54c28493a16802f34afc9f11c5882633612acc0e4eb261bc2a9e57a6c626f3a6c739e40aa2558abaa5c36c6f705ec0e74770922ad5afe0d220e768365f83247023efcbe1b39d012f326e109c4f0a0eb4c945ac662d83368092bbfa604f946aa908264a69a3ed0e3d72a98942b824ec95fb7157e53b99b358f39a27f01b5bfdf9fa53595305be1c8e9a8fd066bbed943d7bccf25751cd090031adc110542502a2539116a60e5422ba3baa3daf9dcf6d09a0e658a0e7b15ecbfca0eaf9a5154be5837aea0d4cdb852c31e24dab69d3232ea0edf44d1e0e08243ed1deac9c103213903c75c1b0b59ea65e41606e610967bb109c81cc73de60a493144bde1002628485be649f24ec6acda0ff362d46a1b31d8eaae86a0bec490f699cbec7dec0b6e794bd52f3ef771971d3b32e07028aa7864fe0533800e70e08824d562b52b8076a69ddc3b6451df42909b9940a41803c780d6beb798982aadb5f0b39756d8bffa4f53d0e3cc3f52342f448db72d755d95b654d066346537e2de6e70f46dd5c60918977a43d0af1fcc966ee8c410bf8c72380e887475949343c1df66de9cb8fd9be4ddf56ebca4372a2bd5a7cfbdf17d0cb276e9ed2a4ccb4f3813d6f70a974664cd9ef2765f75f120d35a320274787ad1cc37e0f0012e8565d8501bc73f530bf6cba3c085a83ac6b2d5de13a3583738327edc3d66401e2b531d441866a818f41cda381477d75e67ca84852902e8380586521595565b3224c1c15fa15d4cb8a8f528951f14e69242b3b3b35bfab8e57dd26e36cf2fe8d6983a22636b0ff5c2cdf40e7b11cb9c58e8600e91c2693ecdd52dcc1915e021b9a78338b8d02b0ea8d3c5d63a6263b21d491c9a158ba9c9f42b558ed65a79063f1a5d2b6b07739f270124181bdd5acac549ba635ab99400c15665ca38bae659cab5c0a5012fc6fafa1c9d66deb2c10294461124f960fea835386ead15ca1a2a519d787630ccb58dccaf7201818513157a284d4c009b11af9cbb579ec72d65bffc83479a2559995aabef9db7a3cf232e87663328f0407cd84d38b0991c3dff36d3f198ca5c141946a046b3528bf0393331302edc870a87e90fb77135a04ba9ac0db255c0b4d6e18c1111738a0f0e0f0fda2ddcb635871454a4397c73764c41ffb7e239f069b273686073242403433d47d01122fc3f1802b9bfd1eb6ce24bfa60d274bb1ac06f13e2fae60644a272fd6b2d80916580c77e46d27eab6782cf5b44ccf77c539be7a493c2601d6d7d4f82abd81238bf3bb1f84931277777cd6a85d866d4e5492ec03a9470c7b100a04e8a0e8f1d0ef33289b88883df4729898209c16b605c321687be613b08e200ecb5111773525f5ef6b2b29edeea6cc23f4fc4422d410c4b7ac3cd2472d,
0x2145620b6d64f6d988fc9f525b61fbca127f8ed92b351c8a8c9aad8ad32bd4eb1ab0d685c2767f4ae89e856f60746045bdd8985cea9fbc48fd1a5f54e9b7420313fa35aa806e78e0ebc8a6daa93de763d03a182b3dd557676aa7add0074ed6275d1a0baeebb9f38a855411d3de27e91db7509e92a4d149e2fd668cd2d5a5f9194cd6dcb0ec4a3e32bc96b6945539df3cf6012c74ed650ce32d9284ecb6f1d0a9d743e706b7e1fd64d80d8cc9c224d5734ea004b50f593f214dc0622495cad4bcd53f92c9a3f06a8b6aebdf8102765dabb01a432c7bb347a75047ca275e7d283118344e3459910151610cf4a34b81eaecaee521a79eb66ba75a7ff738e25942b8499c4c61a9048bc0b24337c8003c3c161b00009095cd6038a279ae1ff1b72b775486761ab7a5e14f1fedbc8685c7b2f4e3661746990ef4515ee5a731e67de35c9334c0f41dc18731709dae5c0b6a859d4942f3ab2bdc4d16a952b4c8cf3e765f21145cc1261241f616990c3e654f3b94e6a56b8a2f31b8714c047d02d4aa02dfff7ee2a7b142c66503d4b4418c8c8e3b9dc3430ebb1892edec2b6715e0bdef9f8cad070be98353a5e2207e4d4fb3471e3cefbb965d400cd8ea4e4040a67af384f36095716c81f0a1e1a1e92da6de2c0477e29f527f92a4e16dec3967b09954ba0ba98d6576f0ad3bd1ae52693ffe374a778e93667265bb421e21644cd4bcab19aaa809443d1638e521c10744efa337ae17c0bc38de3621cc9fe9b0ca757a44df2c41833fab2f543b439ad374cee7ab759da6ed921da34b14bd4ba764c06b84c67bb001a802245b3eac7b68f1fd611cd93ee4c9728be2d1011fdcf60d766f19cd22345656e6a252afb72b1969f10bdf4d80123d9e3eb8b00d6ce07546920285583b85a76ea17ae4405e57dafa388b1f5747e1291c2018edf0e0776b9c6ddc2fbc8fe8d6373b854ab3f999c7a5cc62466a41397fdb442cc5d2210b2bb843358d2064963bbb67b4e420341f76351e970b0c0a7bbb090a31cafaa6679e62b146bda113049d1238d4729db0859197b8358f87118f1b6309736a3f9b6b995c9d90fd945d25f43701efa7a2d632c8e2006671f93cbe4acdca08e1b3e23178628de2f939a09ba7ac3ed7f08b03d4b85ce2c8c1debfa388d6e7a9b809302c33fe4e1a78c413eafbf5c85d4d36c3f5a46abd8a9f1adf4039c7cd745b17723124c8fb44fa192a8723794b4f603d7b7e37422c0a15a00555f4f64884d7088afb1589db9649a2ce013eb22b3b4fca9a9b062da0ec6119163bccfd4d9c218e71106474acb2963c2f99f89662720ddbc070b87c4c06515399a17e4f4d609c5bc0090732ab82cc178df30a54531bd475f1a551ad1d722415830cf793498902d0221ad7fc48b9e89f9d01d3c9985dc8f9df076e86b5864455b4f3e115cad6b9a5aaebd5375600e52d,
0xd05aa46dcce9b17e69745154877325911ba8b354d66afdbfbc4c965a08404c440407159963cd65a3f2c60960878249c9badeabd325a643a0d79b29363f2cc7baa3bcb46074bacc8d7db8665f5e8a7f6f2e403a29f0466e0e0646f3aa5cc7eac26af2335734077f3d8004b8d7835b968b5b932953049025fc784d2e6afabe879a26f03342da88c0c6419829b0a6c15cf3068e21c0da0e3b7d0c0e2394a26000041ef0c1946947206a079cc326b2f5ca58733a36b5591ab9dba4e4ac89f380a7aadb530a987a2f9fdc5885f8923a574d5b522c401d9ec23e22041ad02a970db0e75b3889c4698fd81c96e97f0976af278f5419f6b069e1e85ff1abc24c0c5475acc518209f13b87ee73c9d74bb1ad9f83071755ab16d365fe9cba9f00b6b5a250d0f1627df8ae8074974e0b4c5a10a4934a417b299566342058350b661337255dfeca5799705ab474198373114a6b04874a43cfea4e6adf5987342f09b34ed075b2ae72a7ef380f4be376c0717c8a90363246c6173bcbb22457a44249c590d05033bcfcf7fc454d6a5113dce20047f4c437b7c082eaf4e4adbb356d8c53f0b79f2f30ae3896abb2ed55319d5d9acbc9a8b7a5e2834fe0a32c53ac5dabba9a6546f9b8afa3f21392a09501f4fd7f134b07a826a0b0170c55685d002ef7ca3f94b1c3dd31a8d29d1b2f1ae8b9a342a94481c5d3e302d845355651301066373edc4bf005a69e53829609b6f4ad2b39da77ae9505466bcd6f7d1f89cd01372819c0855c4758c530cf5a73206bd4dbd74a7f6c7f76a074c5da75030708519c843daa54dade59ab697aab9089add7ffaa2b1faf45936129e4a8111695066239b8a761a55a70a0a6e1e44e99a5945893bd81a0139a15398f20915e0d672bc945c81a0d0f4729f9ca0afcd287849511fd91ccb3dc96d7399c8c028483dc3ebcbe000a7841e9225574d8af72e21203c0d86ea1676c1db6f8aa9608887bf3e9af321932ce74d3f36f5f8489ff9c8bdc6ca3e82adb4ccd86f68e791649d43449aea6a354102bceb603dfcd8a85c5d062ff41dc7ffe8bf301845ad3a414da4c54a291375ce56674b37536cdb5a84bb444389307720839763b9e735051ce75a862051c9dde986eac0dae634543bfd5444c991c1fc4a1b5489132a5402edcef6219007386bc396b26cb35e5b8e287289addabbc55dd8bb8efaa3f9a4b9d6591129979ea5502e7336002dff8c89303acb86fd4d7ad7700df4215b38c028115495799eb00ebcbb03e20fe2e3734f89e5b5ede6b75e275b03438f8bdc8d3b51f385f3bdc7eb1dae19dc0e9126d0e0a8f5fac40eb3a5c60194adcdb5043aa1da8390c65e084e3921e9bfb30c85ccb7e39a56f524e720200a7c278f3417901a24e0e67eac643003707c234ed18b98f2a010f92fc04d5c37f8bfe82cdad827812535911be9f601d6fb11e,
0xfb073567615f00261978ad0fcb55596da7e2d650090fd5d7c521f1b0b73f16c9648815502e2ac3fa0c00e2fa237c832ff49c9e4220a239329ef1f9cf272a8f807568ee60fe5f04d419bcd83bad36efb4fa004feb5f882869e2512a010f6414b5d0aa48ea45b40fc103de8784e045ce76798ee982093099618fa3530bc752b2608013d898f95fb9290761adb946832ac59d3cac769ba32a10fd86a10a832aaebc62f1dc084e68a19b989131ce25c6e2ec6ca9dddb328fec5bba10d3d4fce36b9bc5a2843d6762b827f76638394f009698a313a8b7afeb9c03639f74ee703b77ad3e283018a1ea2be84f0dd5f9d687839106f41857d84ac72d9127be66d034f0b59a4b7128e5f0724b6959963e33c62d028e060a7bfaca5d2401001057c8fc91cec4e828a2af4dce3a7c2bffa43d2cb85e77ebcf3cb5311009bec8dd46a7aee554fecbf555b19c043d19d4bd19e324b77b7bbb8666062fc8bd7030386b74fe0d1d14f28c7d2f6c395f16b354f709557037cf69937ed099671171f7aa1a4355e537ced84382bb537e2fd025e641a9c08489bfa167d72588b4b9cf9f01d2e5b746c3ba8bc7ff13d3719dea8fdd02282a0b2775af2c03008c81935e203e740cf44990ce3102b82e15d0ffe5e4a8f2ecca72111f5fc350f1635d13cb6fdf0ef584df44d233904c3faee14a8eb45985742e00b658121be030a5f8ce1885f68b6d4179071c9f5f134f4f1a4be9e5bdbeeb0ca996874ea7ef730d45a2062391fa582c4b9542616b81807d0c656f7522185a4c846e662a647e331d5b1bda153168398a66b53ce4b2fe271c3fddb974f44060443ed66982ec6d7cebd7d746ecb5ff6ecba06707eb630900837977aad9d6fe52ab50a7d61aa1cc77a2bf8e65d0104117577bdce6d222d0516c169839cf6416aa8a4ef556bbc518b047f99061084bda6ec48e405bd225fc92f26481d1ed329e7b736d2285a6134135545247580d14067282b98c5fa6403ce96784ef746dc69412c0d403008a1ddc4a7bf6096eed290693f04dc1c28d5fe2e06e0a66c0e73c78ffcf916625cebec8cc54db45037bebc9c61bef963319da76db4e536549b36df9b3c5d05792c2843af8f34abdcc8fa93b6f6ccb7d6647f91f20f3cfe8b3942623c52cf60e72542ca505eb2ae630e24acd562354bdd8085c4acc3d7ec434654d9dbe2f13906c0292aa76b031124f3c8f93bc4dcc5aae50cad0ee2e3b263c1ea49464f524a65f09f9c071f6c5e7d27ae178330da6bd6c652faf8451eb7396fc78f21d96f2adebbfe28593c72015189ff4b517232fa20493cf97e819717d39c2bee498dad4412b4c2b14361a468273c85ad269556a5964f586bf8aca89b38eae6a3168633da73058bf755607f650805725ecccb50f3c482acbfc04a547801263604e6e152ed59469ca623b26d755ad452d0975d1e061,
0x48e3b8de4259544ec2e3111d75e65c6ccdf42542cf265dfbe746d91089c05ed019329909f4b9baceae5c98973ec6d954e3900a2f1b82779d43bcce777fa4b97c2b0e72c17a3e2d9a508b2d524c86c7414969db44933f2624f268c54bddd47ab5d40cdc6b6cb92b9af30590fe901f2ee7499b2ae205221f67414b4d57fe25d87b564ba1b900dbc2cc5905120fbf14c80822fa947db14e13c1847d8dafd15f879869bc2a1f98780bad0bc6fd1389b0df1795dae241b1f8b04d51335893c9fa10fa2f176e780fbb59ee94a8ae6b917645d0e9ff45231233f198d46cf2d13bb45b476b1e04544d9d0544448343e4fc481d02609574480fdc362c568ffc64abac9150f186b27c294c9c19ec77b32afdd4a2545a19d25b1ad95dbeea69e503b21c6ecdb276e11f62cfeac3720d69129bcee86d38e3f0a6b654960a1f12bc27ccbbeee2911106e1d3ed26ad1b41b24d7b79907eb9be4281516741f00a0000d3c25fb357b4019e86f4923b61a64f4b1ccc3116ddfe45d290309b9383e18fb6daaa6438c429108109eb83324e1301e09284faafa193ef1c56168ef4a269a9c89fc3c63bd2aaf1a0a468f9b1cf02ce964607de19154e7fd6a25201aaf744b5f643943619128ca3b7e1392b0f276c53d97ec1075ac9ab8b976ed1abfb7377045003d5278fa410420eebe99f32d57c1ce7fc45cb8fffcf9c54df6da658068cfd25981b4c3795cbe6cf82327ae76b29dd147c47153e2543c7c4d7d47008b926feaf4ff6027cf591a2af75c611a4ee36b88e313a953a20960f817ef2ff7279e6371c2a22953015220a6836f5cc99cc8a0682989f9cda240b563bd151e6a70b2f205f7812d3df2fd3d961958705642dee482d85caf95d775bd7a1a512c434d8b4e03b5713b1882de6ae0830abe69692d3a3ca585fa42c1960b723dd83206b3f5813dde0c1f76b08dc4b091687a85fa282cd20061c9c8b3605040d70ca77c3df8884cc2e832495ddfa28fb30df3c5aae566f4fe8b8f5fbd5c308300957be985902ea8683723c3a21353d90d9b9600f88b8025c938e697a59df91f2f924ad9b01928ed97b2abb64a2d9aa6c2224922fed2b2be930a04dbfbac756ec9ca18c66b526b4d4c5be3f2d15ee9ac0e64473dc16d948b6984563a33e07645bc593e3402ce4e0c4d0be956ab418ff183f520700e4d871a5e72e2c86a4f77b332d35f4660950d26e34c1e86c8b9e99fcc07c1ec62479de67eeb618446a5c76cdc8b1e727e7c908a685a38d21212b25831059886904ae2e2ecc837794f0e605d302a5f9af9f138fcba3219abeccf786d724c693bb52447f836d20ffdf6aa248aa914a3e5f4f1d05f7761293fde4fa174f5488e47d9857abf12686f706e8003cbaba3744a053acaa7bb0700a5b9e27fcfd0b4c78b6d1e35c44211fc9141c0800222ef00b512f80ffac9365ee4b82,
0x9fb2042cefe728307969f7913482462c4ab8ef1ded3e9eafec4672dd2c04d0d5d798a3be303f88829271b9f2bc1b6aae279c2afef3013401c9e91dca121d9fe2b993d084908819ba6fbb7df8aaa406ba0d931eed1bd625abf0bbff2f259905a4e56d5813bb9d78d6719afba25f63d819f03e9f0718b6c93986372b58d7d30fcdcb27325ac9a2c0811587e1b70d17dec0ac03f139e6520ea5892e0310d387d27d291fc8dc88173e68225d2133b7805ce7c53a5aae689ea4f8dc7e07de24943b5eb99091b1ed3b74e8660579fc58b30643749b5fd155f0653ba5ef81d9d271604008fc0a41540809b1b484c5a1170cc98f55d9973ec23e2b767d3ff4fe10e1c0d7202f8f22556ebd34c00c8fd8a18245abd05b1872bf3e4ececf19d414cf9b950465fc48a76cde1b768ea8a6d7643b99ee2776403aea0888a0631f36809656f727e9da5951de9d4ce751d5399df186c19008a0dde8fc0f35feb708a3f93cf9a0b9d902dcb3de12d9d793db6c420a45ddf3878d1a533d638820cd736265f421e002e44d28ecb301c7f02c9321b20fafa7616b3a8b4112325a1f096a7b0fc1bdac0d5a95586db5f8938707a1269aa0cd98072abbb079d3708d6d28d9120191d11ec7de314b3eb70df0d9c82e8fb6538de4eebe3e9aa793933813b8071d9a58b6a101f69c46a5c5fb3520000bf4b8e4f7426f324677b23753b729f630cf224badc8aee187bb50e8367ee3f87cb48ee6e74649b3ab87a3546995ad8c3f9a0b2a612c90abdcf337a489574ae924837ed95101ebc88a69d74047a3cac4d430a9605102ad19421ceb4d3bb73550e779e0be4eae33b21086fa0788ecb525306a52bfed97fd95b21842d9bfd4ee5c230e6d68f71b45d5c609c8b885eba6a144a8b70ff316c636979204bb8bd6f0407692abddfcf595f102663a7c12e128bdcfaf8acf0f033054529327190cccac37f06eb9a29fa9db7da196b6eef91e2814cc2cc9c79116eacb55fd26d40509cd7209a0db759cbdfcb6aaac7cc3e149acf22bbe6af174aef00e3b08a5d397e68f7d545c275f8f1e91b26cd33c4425f97d817430af462755f9a07477fa709023640e61b5b00781429d6075277994b5a84a8ce989668964a51a63e3cb2bcece4f2721c8f188594d478434fa553f18c33dc20179666b8cd6296ccc5ae91604e8ab1fbd71a4142ebae1688ecf0d30c3248d36c29f84dc67e25e53e27b272ab7a4edc5c490b885c57da753a0ec79a4035557d2884ca937ff1447165d983865a11a7fb2c8753894871aca31282f9637b5e667fd5fa792a3a543ca10faca6c96734840ebf75e26f4c6d61c8c03ebfe83dd19f61899a652be901f7e0d416303b247aec20607cc37a5e8b2f5bd3d92d8136af407664d933009bc0b88c71393266cb649c2354567849a4b85b34f1a4a274bec6023ee017da899a627bcb,
0xb418be5887a5b1aed4042f31d154aa4d6647c6b3f9f59738080800009a1bc24f2ae5a07d2d8d6f8cd306f2b18753effce05ace649d1914ca0f3e202c57262620797dbe62b9838c5cb74eb20f5e316f494337f5df77e4d9fd2bec3fd865fdc5ca7e32c04dc40b0c31d777076858a887b4b9f127d3e19bd6da94e01f7a7a8d6a4dbd2f2a000ad827000000129c37d38706676e590710941894f8f7fa9ce95383bf29a3aeabed62da839a92a5e2db154a844436e9ec995bd443e0e2719afbe700f745ddb1df87cb3820a134272b1001009307e7235cd5932e3382c9b8cb8bcefa48611b454b838b453d4f3cc9814c2b942d8aa69270926d359046f9373b6e99586ea77cd4bbb68d92814bd4250191cfff7f5d9eac5a915a4574b145b989f09699c5b1ee18d97f04407ed5c85bb0812b12bdffd3cc6d9c1a1e5f4e83a9931c4e3df7aceda648cc1bb64087e15deebf9b0f99d5f56ff596b853ed55c17068c9414583752bd1012207d8b1c5a3cc0103edfa5afbfe1c18a34061638c4e166d3edacfdcc00d54f8633c685be1b3e5fb1e298728f21da2a46dd02b6d5e3e4eb59945f81778a2ded2b1f391f4845e25691d183034db71a4c6c7366da180af2c82038a5d87fcd32fef34c19babdd65f7bb69c0cd302025a1bb4be87df67510412bbc660c635a89c45561721814eab3d08746f706c9a9423b06b4224a23bdc5c23aba5e50d88e87eb137b63334f7f3105e3a2d7808830a6306fe6483d61b91ad93cd02f712b8ffbe988e8587df2ae9f4704bdbedeb17876c5310a58ac05b04aa641eb931841b18800000000d4122f06bd4e561093167f9de97405d06e54a5c1a2249c1c6b23063f8f0e977e0971dd6a7b5483e91342b2104acb8472bfeac730f524156866ea66463d76223f0e7121adaa3882613d68e13208660a35becc6ae27e123abf5fc6b09606f8e38f67000f9677675f4a7da7bf680860b7aac6300c5dd42db85f6d1683380068bf7ab718863ae727fce200a3d1f6e68a744c992795c3add02eeda7c0e9b0a02e2d4c78754e97bd75fed5ea7b79e0593ada099312b3d0cd04c038a80d3ada62a26e0fe2f5a20ab80d6a28d57a766e297cfd7544986aed2e0344ed6201f741c4eb74949e6c905193580b24a43e70d69f5d8673dedc616f81a787c71784aeb1a668d6ea4c780fb7719f3fdefdbee6a028c174c52e79eb0e2ef202dce54f03cc29089de2be51438270930afb03907d8541772e8394ebfd60da721100d09878bd86c5335f372bff4f572a8b47bda6ebd932a141d86003524afb543471c3c65f1b3a0113ab0009556b47e5589b00c5a5f8ad1b509cf0b032c9693a3d6d4c3918f1bcbb7337ae1b54b3e668dfda1778e8e4f0e7168ae67aa075dd6cf67f6ce15e5a2a533ba69f4bdbf3b986645829e5ec1da09bc7177334d714a143c70f6b60,
0x3a920f79b5cf624a86da255478e236a7f5323998d87d6f4e24d547000fc9b3adb4bcbc7dd6a6bd439fae5bef94fe48d0f81d74ebd8e8f41d98c2c4cc75e4a53e46e199a4d9b6fd68527e6018c87fd7a51b5a0aaf9dc1eb2058478bfb3b1782d46ebee40ebc1d2c4a58124705f038ece7e690e2f3095d964a2d329dd66823e076254c8d9c1f0005ed4ae9902b38584daca162928cc0b25e005c5b338cc9e1e901999ff1cb7747a9083f8a6790fdf62951b0a5c21afd8d7ba25ca0505e0bd119b0b62792bfa7c52b06390d8a35572b6025b40ec184e056984b0911fe9b45f000978ef9dac19ce98e17ea106f62f30bd3a93c3822c67916aff3b053eef500f3f45da04c2f671d0c5d03f6671e30bc5b93d51f8ec94e23e52286750f83563a7a79dbd6b7973a9589682140e3fb5a23e203094b7df734ac7a1d12a47bfa694d8e3318d23ccb579d28ea660b7459da89ff3a99dbdf4fa317dd5352ce4844fda8209f88e55f6d9657888394afbc65bbe6868aec8be063df5c5db67001ce05906fda075a66bf48beb4e32551e52a4c4dafa2a472a7c413492c5abb2253d9927734740817882315d6473d113c8d81d0506c60e0e0f63c93cad2e42f89fd221097c8d26939d2a1a5c8d461c3c5fdcd8482446ee0d54ebf022b002f88f971c5ab2099a92262364e4cdf52819108c19f03e0e1b0e83ea531cb5b411ed88fb257aeb8a25dfe4ed20864c21185549d633ab01d4a68a53abfb9f34cc4a6320ad331212d2ae8a40fd210c85458ab05d812b33b6f8a56543d6623d75a4dbd0eca2ef53b439f060a0a80c3547b24c3be89896a3cd1067b92ba5dc1d22c153d44202b518522342ab65591dc90f6e19b88e22a622d208a2649bf7d17d3738bff4eb83610c36aa5d33098efd56c7762bc0effb08c4098e6e4896cb4e87430240abbdfbeeebe0335a2f2d90f74cfaee19a809f228d2eaa3650742cb7818a2400fcd88ddfecb72231640b6991b01d861e7890be6bb65580b1a94624e34f34d013509ec8cb999fbf9f85615512f53016311eaf5b44e249becb57c6b4755640119356dad031f7921b715646f41812f05f3dba864689df0ec8feab284de7740af4424bdadefa3f1851673fc5000f25447a29b5522c9b2817d155db424a93119d7a0f284a5302e64b7d4f009b62891ef2ed8df4ed231424a1f91a1a02b1806bf10b98871f3cb4d7b400a9bc75c339af32632df3139e41422c6be0c4f9b50cb7c02402677803fe09230644ad66b497a2750a0b309ef0315de81cb160fb94a2dbe90000000bb415ec3c26ec31cbeadca46f6e0383abbd109e9c8553b99765117926d30732a6262c788664e4592d6ce404f4485c7bd782cac304fab41810503a8f7aef0d9b949d4c20dbf338945bc5c2787050a5327d1022cf8db1b64b2406ec791ae93cb8349efc4452267bb25380,
0xc8ac881eac4cdbc80ade000067a386efa2fecd3f30cd0ffc0cb308d5f678a8acd8bf5dd301427a4b6fbdc29d21cdabc63019be5088dc10cf19b0b19025b19f42049176b1d18f6313631256e51f0aa612277ca53cd740e4279625396172e8cffaea15216ba6ce1371e5f727df5caa8e066a04d52117594cdd6c0991a5156133474ef8f26c38352afebd19d059e1b6e31b6e408590627f0d8ceabd3c0ad2423632c76a6c789225c8cfd3d79b54b18e1ffc3adcd1f24f42c6dc0211af87600eee0c09d1e8158c1bc1cfc3d3c59cff3096e3005160efa3840fb14361cca7501000d403cd6d444c2fe51b000093b5746030e77766f3a4fca08cf850563f7994988927c0d128e737d2a55f0df6ad344ac118de1d1e9c5b753cd0f7b274f10f76148bd6462a37986385f00fe6e6a1167c7bfc734a20b08f9072407ba7adf8cad7e2ca636383abd57735862b12de192acf36d9c28c5dc332ec3c7ab8c73e565f94b261202346b760b86edcc39631a8078b3dafeaf5acfb839a915d069c2153d699235b01e8f8405f4dff5964ab98f897add4a6ff41a7f58089f02b6b20711fdedc424806daf2c0776d87795d5912636443f7ab29ba6e71048ec243c609bb8e3c0956329d4c0e525579bfac4f47b6f19c294dc09b24f301cea7141bf800f9f6d7940eab037fc2f1d00e0b765609477e0b0fbd0407aa88e426025684e6f22262a405c8fe30243c958c6d077eecc15a008f65c74d5824e0582ae9524f6b523beb3094912c1e15734e483cb6369dcda3d16c5cfdebf4653ba1d357cb32eae8b11faf2827f23144d754f2c81a2fd6fa1a6d075015171adb959fe1f3b8ad8331e5187203dc5ff02ba5e5ac5e82464cfe12fef146fd00aa6b52e41d15cb6011dc43489814140e1610e542f3e1195b63cb8846b9b407e1f2ff21215ddb148e3c0cdb354b0584ab0188309394a6ab6fa1d7e8c3274cef783016e52a3c8331ca0ee795a981fd1c54fbffe39b87612b2d2e110429f01d8db1b3c6c6e43e9053c8acd05597ed729efed18a0b05cb3ece4c25add7efad8facc1b665c4320355e4c570906449f70b9895ad3b2131b825a3d92d4e9d6362ba863d77f8d36775903e23e126afcf7211091d00c2674d218994a362f5945b03414278bc78196008a5f160d9f2f7e421e9b7a779f8faae5aab53a74e2c493403264dd8c842499aee5640a75190785f770e9761c9bf5a6b711b1732e527f1b465562a34a06587700efa796c6e4f5298536b62fc1b9f81ccc0e27ef43ff28df04da3d6dd20b8056a48e984e13cf5b15b23fc857a5cbf9853ede5857c3180a0ab75c60d746d85bc1f5814f74ffd71d949c04c68fd03fda1e793ee35b76114b161074677774deb4d481ed3303e3022a8a5ce978e40ea3beee6397619c4a327cac1fd2afdad1abe00b827d93f04f3ce247d0535665c01,
0xcdf09b8afb266fd8f54976be14ed005c3a97e37fb4c00fd0e733e7b7731a73f6c3cfd5a3dc831a6dfc200d7bfe08c7af1d0983023dbb1dd2e70a003cf15e13dcd5613046ac4672db46e0e4ee73dd87c0341e9a3fe85d029dc80d317d7c5632d6a4d926f8cbdff091df1f2c518a1571c687e157aedb2b605bf73c84675fee700e43e5ba2639f90be70a364500000000005d43cdcadc85222e720e2b1e81f7bfe3370f825025f4767e84e4f26338fca39fab0ec7e11da876b909fbbb487eb750c58abeedc524064bbd0a130dc06d9db655e20eb868f0fcaadc6adc8088c5dda741a673bbc2ddf163d62e7fb6822c7be1f9937bbe09a35aa5bf2ddae4aaa575b551c5d6b79a489f086db51e481e35a4aa6f49f0974522041f4d6ccf828d87e594ae0b0ab28e5a3e96768438fb9963b70434403fcddb6a7864fbfa716774608895126c40d830870a2da92870c5f8f07daaef45cef8e4f1c8e510c6feb7fd90561b3212a2b9cadd77ad56edd977eb65381483a9184313953e82a4c880ac00b1b6b5de4c2c9c5dd2ee5411620d3d866529eb54f7620e420ecc44f631ccd807a8b1bf03c1db14c93c5b4043f26523717fca063ef40e94a50e665ba0f2d8c108fd2bfd8b1e6c03558ecbce1929a5a327a3395796828f7570e2ed577c475c263e81e69d9462a63319851a3fb2ec2d37d00e4f823b87cb0531fe446193ea6687b1f85c22ac48c262cd366e265b0e7b44676663b1cc71575dd3cfc1d24f954d1e50c39246c09b884a1859f342341f8cca76b4011847bab385b4ca20b12f78628549c795d88985155f4550e260a69a0df0ab94da7bfe097c5c381e00040b148779e745870f089fef258b2242472aecc6589735a66929b4549c834710b76f285cfbb77f5fb53e06438e52a05c7f646a6e5f6503d8c4b654bbb15a15134233513652b86c76e668f37b1f8af74704a5768e5b84baee70b9829fbe25494bc75ab19c3b7724e05ab3db7bc36e488f53d05c8268490e288cd8ebaee8f9b1c408314e89ce67b5e11751837b795363f15567c917dd8062264c1ec21868c5010e02640d090d196df20c76659437206b6de4948ea6dae32625ee96101b5aea3041f86bd73c41b78cf398f0017772c37fd9993f9bef060000983d6431f97ae09265eb853bc761f04a884813635ca68a9d15eb3d722e608468d92cdaa3bb9ed52aab1e3d913713fd8d591c054bea795e0e9a39f442a5d7c47393bf62233e4147b1ad3141c80c59195102afd30000da98bfa75b4be2af838e859c08741cd4d09b4136ba7a34ddca7123bef75166353440514d90606b76472199624ef8e3546350747c7f9e23470a8ac9307185f6940b7ee1a71276927153205ac0583ad68e010feaf326367ce2c79a7431aa8f298190444ac21f407ff004b68e65f85e0da56251245ba1f7e0c2d84f3619944e,
0xa2c2ab28f4147246104837e7cfac17ced378126bce2c0fde9a5081b51a0070c40f00caeadb2bcdc10a89469a7675bb124171fa56f1b0b2a31ccf13a88443c5e5ed6ddcf1ef7b74aa315cd27e4f7cf1358edb6f2ecb62dffe2bd1ae8485c63a9d14d28d3735196a31be220059b118cb00698bf7fde90fca5357665f5b726a562ff35e12bfcf5074015980916159fbdf45d8a09501ad0684efe07987aada38c1b61fae573fec730a5711133657006e5eaf599c812cf7e6160c4c6c5ca90100000000c855e7002fa7889546b2db2e24fb42750eb686c8d3cc6e1ab530c351147101ec4d961b714420b69c5e7ccb1a440b78a53cc3a8d1926b308493cc85b585252c6cfe2bd5da028d18cb78c2478f90bb183a957455c193bb5201a4a3c792a6a0a70645b0c6baa93f41e09aae018335f489ee09be50d18156243f990c0517bc34a11f29beb33bb3610d4cc5419fba72ee8e7850abd40990409a7229587017170100c0632a9e4f1f6c060049582e6dfc5a2cce6a72447a514b340f79d947ec11125d8bed087edf8b69a40d32fa57b43974bea89cbf516f6a6815cc91cdff7bb1a4f210050fa0e213a5c4d9140a58be7c162f4eaa1eaf28c3c3b04ab5b571408873eb4a9a28da4cedbc1a95605a29f05972c0beae27a1e336e2396d018dcfd995421cc8192584477be97a69387ef8df466638d7668d2b56b93e59d0d3a643dcc1e14c5357bd4673375309bf9aa37370ab8aa5e62c2fc1995141ade57d6e9faafda1d436690c3954bbb4d49d2eacc555f95fa47a0bb3427595e704b5caf9b52546057efec1615a1ba4020b6d8bf4140a3b3755ba5f58271fc0c5f588f7414d2bf97583639b072d270d5609cd51cb58bb6dc7aba6eaa5bfd8258a0276625c0805556a198867fd437005fcabc152d5c5c156de5c2f14fd5974439866f5c2e2216f7891852fe2bfb83b54c9e7b4df4deaf04bd5aaa0450d58e7ef938ebce0d4cbdcf101e886a6b4bc14a5eb4c6de1da15cf50b168b75ec46e19947b2b5a0f0d389ed937312e3eed4346f588fdc51ea2abf9606a46fc90ebf8900b5c76a64e2c55d0bcc3b43b644c6c0ea7e179bd1a0d488efb378f245e8d0035a7b3e350380fb48e1e5e1f7038d235e7611df565c68ef4d9a736ea425b11ec5cb40b046c8fa1860a634a74431c269e22f65852ded3b04d3ab9b13902a2b236e8eb2145926b64b67dc30aa1bce3d83ef2412c48f6ec6c4a0e00fd09aca30562c8f7c3a6737a6d8dcb3d000000000064fab9cdcb179e23d762c8ee918dab0af87dcf465f2ebaa0b362b7363a93b0de0db01c8e04e4af04e92bd4fbd17f47a358351878e51a51f5e190f22851cb034348944a9c7fe864a733eafe5f0056a06dd4e2c6c8ef2ad167984e70d4f9960fa746b7d62161d5a383b5ff39784b2b000000a29ad9587f2126a4047a328c,
0x4de694f8bd70981e309878c131ffd1b4353111b2c2ac8858cc629deadc0b7d44c854260fabd30643ade0c05d882a9e0661a080c1a1a2c7ac16fbaed71231a61491a306f73abd506ef86f0b202c08e523b5625e4b65656743dc7cf9b942b7b7b89706729da2f7d2f7b3b8c10c77f91a703b4b1542bc706fc86f8728c47682fb5ce2fe5b153b86dd105ac352ef29ab74f881a1627f60ebfb366b948383f055016b3e799b5f688be08a8c8c26fee79e1681aa5b2ad7070fdea015935b911a9678458cb767b297076304f4cec30bfabee0d61c8e3361afeb9d47395ebf0c9f27ba2e6ac42110c6635fe452a569e718e7f3b91a76035565da6806fb4997329478b2ea01d9988dc9ba2574645d97652785a10b59385b067d55dfe380303c65ecb07a34e6e574ba2b18d63b8842f569e796fffcc4095619cbcb25190728a6f313025fe092c769402121fea37d3271944237f63f3b92979101fe0746faabb69c42a0731037c55dce25bcd89ca061381fef90afa46ea3b1b872d25d6bfc864e3415ad92fdc90d78fabb62ecd73be9a01ce6aafbb7822e29f7b63cce5a3f66ffdf7eb9e6a378bf26f0060000a83370d00f4ccf4fd9835dea65ad4249fbe2bdc7d4c14a23272914effbfb6c2625c1db1c0515f6bcfbf1425beef00c2ec70d746fca87e13d17a6378984c263217f32c6e6fd8b147c2311af4d25e8b807ad2c5a0f7000196311b00400f9d4946b45852db3e436c018759a58cbfb9e1f8448b961e266a0e1e4b868f80823ae30fc0614b9c2145affe6a1c0b40ee10cf15d8e757f1b19db0bd5611c45838beff1d9b573cd0a1fc9b7b226912987db146f373a5fdaff9edcf5848c2fc02a33749f60eec102bf0c86d53283a10452d4a4a0b81ca81020c53aea1227f7b4b4fe7757c367b2a717e62242a26b49e5ca8da70c3fbea033024e6f421d12afc5bb7a1fc7cb11f520da2b66aea4d22a2f5dd6acdbbba47f090500cf73bdb8dfcaba0cfb699ba5eb5a950b70acbb68913bcd94aa068901ddb5ec32be7e0bc92f8015acba51071afde077a017b6d027193ecfbeafe7a55bef19f47dd487369dd6ac718c18f4c5068ca404d986f71123e3358df4caad9bc7c56bd32b5b14d7b0b8d4269c58ed999e649664d35e2d4925a206b7583efdfb151330f0995799c877d899348a96c9ed29ccaf861a5acd30cbc06f6d072460b100291fa3083c44ad66868676feb23a738139c0c9bdda73c8f99cf874361bc54710b22568e71120c1a77e3d08b8009bc85b05b7f4083195372f07ac1db2d11813f8a506e91e5b153382a6c8252ef88339add2299a40f96a792a102335b9ae3be4c7f63260946a427ec399819e78aae5c5e8ffa52bf04d0e03210633a5c7e6a852a291b65950f79a62429ff6228da51cd1f3e254a20e6fe530e4450c2415a8fefd36044d469d80bd5f3e,
0x7891bc60198d39185ffff0f95f2881a79ac13d84be5cdc8ec18cab714d6e52698e846836ae3ce6766b2720f024f3727850b03f40310147913a65ca2aa24e6a4ef575df063032470a3793037e00c457f9022e4f19c6ab8f9f1d594c34a49629436f94ebe6ad31770c946fe15285e728b43632a1eb1b68c06a96162038097612e5896c47b1864a140000de12cc71f6d6e795bd6920776a07ec9361ab03a88e02945565b5fc8c89b488f9455e6c09d1c089d5f7129446643cde8aa0836c2434921f6ce06c37eb65071a4f545402f3e44870921483d82e1b075bf02b6f98d466bf34e61a7b87092c2832cf15b9f63b6dfe7b17d51279dfbd50c38f233dadeefa9a08a422e82e77c391ee92cd20d01d11918c1d5c20b1995a8b3e3800b8b5a3bcde525294d0e329571c85caebb53ad47ba7c97d01da06b4d5866c2afb3d591810fac58ab07b5d43c40aa88ccb7335087e93090f00899eacc5d0b6faeeefb9e51c032813ddd6c3343198c3d75b0b85b97932874b67b1052432df97c9bf53581d6196d5a18d2b39f1703422f9cdea67b2f8c1fce2f14500773608feb4f8950e219bcc093668d0bdbdd1809343be688a59b5e6e834e1a325672cafad168d898c22e701ba1e28df3784c62feff4c999ae7d52bc61d1e2f61755627235abdbd6a89f031648f9d959cf086567f4539e19c0c0117ec1d213b93106e2a364f2b7f0317f8193f207f4f2534dfabbbba8baa2dd030387a6070000e880fd6345c9dbfa5473c3bae92a7e5a8146bcccf53c3ae56e3970b4ab166fdcb2b7400f3ccd1ac9cb4daa6cba0882414102de9d0233c6159d790a050000bca124252f1230c4ab44e4f9feb56ce70567a0e10a3171bcc49bf779a61a4e6860ab23c40c685606180e093d85cdc407afcf3bc98daf983f5f6dbd51198de2979ee9ea9d411e1ca081f67d098e435ad4854974d6a65df18ee38c4d69c521dda550edb04c68eef943cd16c89b437b9300379b8ddb7e95bb761770f77719397d4577fa79070ae3360b31ff0ae1de6bac8869bb77635466286870485b5710008896fa01b18b11ab69b671cb0101f609ae20dc5d412dc1cab7ad4f274ff62e20badb3903c2e3de3da968d40d3e65f351c1ba77e9ba78959240d5dd731a5d46476e268a80da8fc694713881e76b192c75c00e9f6f330f285cf4850f9bf119f2bc7c4db563d82e1d167874b9ed1eabd7fcb51f69ba200e196cd007b0a49c9f70c9aa4377e73bd2ebd24ee4085927012e976105571b2ed3bcea7c9156193efacc1772670520bd7ef71302f84e1ff25889f9894c8fa34eb5d853f8638de7c8184d3c534bf6409dc774bf33facf793b3dafa98c14f1346a8ac67b4cb099b516199f3b6287392560c8ef1159947623a61eed7deaea1b8999d0b4e29a149f6cf98ca1c6380e79365f92b33c83b27a2c073b549aa8,
0x36047b4307928b5f6efdd33a5978dfde5c804491f87fc4387aad898929e1daa5f2e9f040d143ea0da848a771d56307a029cf3d1a9c7d07ff364f91adf2dcc6b24205b8247d7fa048e856b97ae201973e2985a41cbce91356723207a3dc801b60caadb182735eb621edd97dc903aa25af86eed54dbc9c704d056c44bf5c44a7fe3c8203eeb011b09a7ea5021b0ea32a56a013a7c604a09394cbaa14c2162e35b1611e76e37db1cce53a41a1ff52b37b89b192e95bcef2c05203e2ed97921a5f39c1a12aebcde5352de9c242647d25a91444cc6e38734918b84955c99fa2feac98413a80da971a73e8fd11452e1f2d36ae571046477be69e744f4dd486feef840929b5c83816c25183e30a533b88f46e987312657479e5c183b5cd135726e2433b7abf26457e4db0f8e4df7c4a7617a8c6002fc7351b04c2b7c12abe504d8d5ff829cf742d60b87c64d59b936c32ec393dd231314c0565e8f32bca3de25e51701f1f81a0b304933e7a264fe80bf71cb65c3696a0f0e664d97d2c4cb51ece9e30f2ee73550f956e18fde7188e5acbf85ba5ed17a4b019ef7c0dbae92beaa7f60c8dba0fdbd2dc1e879142b06572a28f2bff5356ce3a196a98324f6919600a1301e5289260c2c678e575cee4f0b47ee022d204847e3c7b172b9819ef72137043c7082e6cbcf5f7385321b85392977fe2cf54687e39cbe5ecf275da8a31ba028a1a7af7fda5b97c76fa5dd8094ac338a1526f3f57a47717ba0cb96dc54abe4156bee89c996b48d1768a0ffd001aaf1945a4335c5fce96cd0eb8389c473c229afe8f696406e294ad55415f0fda5f8f5a61a908c47390b9e418a655bb1eb1644af036ed0365bea8c7a0eceef6717622a186f283782d7cc811deb9935ddff0734bd25b13cfb849584edd68e0a6d220be4b365fe4369ba50d2ccd863f5bef178983d46e7ded55a28733ec409acaedc5ee25cc686ab826fb8016a3a35948eaa4cb14358b30699de4884c35420890da1106f523c0d9e13eff5d37593661893767b1d96f9488c3a8e77afd370cc714230a81b55f3c13341d9961ec8a5f3f946b9ea5310e2024d48471946e421a08ed7611c9df8480c26704ad33334388c889d0e262a966f4a19abdd70e60051e886c3df073261058f6cb1cfb0bf86b39f43e586b6017f5aad13a2c4b84ff10604d07611fc0df9ccd28f9546cabb0a810f789ab1db9e09d5d1da6e56f09dcf2914c391b1ecc56014686d5d5b9e560820e2afc3445de35accc92996a64cd4651e4aae9422d06c4f06bd7003e5b67534168533ba0148ad80dee52eb03fa76b11a14f2364e1f8d3b0d5462013157feb0ba0b31b0931f94b2d31ea8e4b5c400f00e15b95738307e19b59831ec8d1e059204b0aeffb22044d74076837d266b4c5f68c65f6be12602ee93ed4949ba4c758c4ab942eb97c74c98bc923d,
0x2ff1ed7cc602827466b4144314a5f0fc3372c9a3a86fdb63412eae4e28b1f0a7edc9760a34e6911d243a66e658246e48e67f942a001bfced20ff1b1879a3c8ecf8bb6401e5275d6b0795f71b5678d11caef71f278a236db29c28c9a1596746c66376439eab89f0216f570ddb9bef60ba128636c5d767199eda27690bcad8298bc7b4229f19ac72d5406c41d95fa84342b5c12e42d46e170bcecc6b4019de2e46793a01037bcfe760656eb7fbceda34406c6735ec77ef192f6d48c5cde9d66f2d3a0cdb0e402940e8219be1575bbfb57366af3123372e738913185f4989b7880dd540d2c78f5f4304ed62fcc8c5e7398c7f929e5df53aaf051cf3ee4c550e8a385c6a063f99387e4253323528d5411c0722fff8a9eccfa5685345241c2029be13dfd00ed3c310333b97e2945a2951270490f49f4acec823f2b06616fb3abfc918d4aeb3701c9086fe05ea3f73eca204ded2c2a24838cc96e3d92eaf4cd1af20ae6e461a0cda6b1e8113253fba110029b4bdc0d94a714e756d386795bd57e3978ed337ec0375e5e34259bde5842e0de42273c85bdb80e2f169298d32ea7ca7dd6fb25124156e92b991c89aefe0a2d18ead9d08492c62a7a45b6be9ea3967f7d7e394dc97e43861fc2e049c78424c88e0bc11e4fd493039f6c7a44cb3b04168672146f51f17b16cf83a1c0fca9c5ba7485423317438a8ffc4c4421e884bd5e03228cb379803ae78a1ee2e9a75d82058d35e3762d0212e9a3f4255a954570b571629d1daca9110fa1a8e547da981195cc69e14b18e60753a94afa5eb9c6e1d67a3ce1a68ce06e4cd47927bbbca3cd11f5a86108ba864be83b6ad0d7e137e7fc2827b889fa2b83eb5a930672af0880ab587d5abf9f139e58c710f5cdf65c5d850dceda2fef1f337a86944da05d38e77c7cc53ee458f7f63f513ccd2527175f580a938606f44cd51f974d8f460c30909b6adba765cf1ccece8077cd3242dad078aaf43c5a5efb598e1569adef1f57a43d27d9c42e633006e2017d69416005b4699cd00c16133cd83549ff74f507dad9a705480df4c4b0b7ea8e39f9004512ea06bde23dff350c2bbc1361603d17aff40905c4901804f07ef5d4eea10005e2cbe6fd0b9cbd585db0cd6d7ad29bc8b38f5e1618cb11e0f549084c29d602b50e864f82f18a983a3285f2eb01d0a4bc6ec6cff6d72b0716334fbf8a1ecff27393653f751980541bbc9e5a3c9a5a6525864a6d404622eb50dd5811a328f3fab7b01abd26020ea76cf76e9fbfeef8f5ef2c7e93a99250f51467350016a9e817866a137a1353f2348b89745eb209a8e55465281e3849a74fcbedd61116a6eef02460a1ca290d9f8ee708892d1fe2cbebc3fd5381858bb3a7d5989df694b757eaf34b6b8cd1505f0aca2f12faab953b8f03d99c9c75951d775f5be376fba54b4443ca71d861e0a,
0xecd016c63354bfed1b688d55844dfd00057c5935063e2ec231ba32106a2c957a6ffb28a2e2a82eea9c0b5b4fb9b88b2a48308bf2b17fdb40c447e127dbae70331828e2cfc232119bba062c8f2e505930bae89d9cc67b1d8fb09bb3925e50338ac991d6fb0fcbef810ff4fc849c36681b9177a250767e2b43dcd7a933276d215093aafccff86125e62c0320fc0f731d67f3884d1ed8a420b718afd9559ecb2a7d30bc6d1fb028d9bbc9917b3e78a831fe54db8374b0635e6fd011d52d5eeb5ef7166caafcce314de443511d59748f6f3411cf04c910bbd55d764b0d46704055e0f0dfa5696ccdfaa12daf162ea34077a65cb64ecc4543560124de366bae32ba07387ecb1d2411ecbe4c70e65a99b99c4f8bd47a66472cd11c9927ce2bb017335c77c40bd36e8dc08699deac55c465aa3613e516421f53bfa12cb3b2c251f8335e95de589c691cdaa31e8bd4ab552f1c7b80c767303ee02d9074276c26993072076c8b14a95b4a6586d01116e0d4f0a8c011c2da604f76ccd1801e59c04ca8bceb720877f0a935b670fe361798809b619fd156a85eecf02ee6f565122c384de4dcc2669a56315c800bd5682c315f863a7f3fbc564226eafe4a54274f0bbb16a9d5bd97bd2ab8ec0a6180aa55dc95e52434a877ae00d5b7e9eb3e7d2f4ac9faf7d64b7f284943b81156f9897922b35a695498d8448db3724c408aabadb377720f941802f263e5dcca2cdced2a1a0eac9cf4a9161ba807f7ebedbc5cee8543fa91bc7bbc0e96d2e256a50865eb975bc7a2c951fcb56d5b50dee1d9ea769dcc75cd4ad4f9ff69f22062be186d1b84cbf1d30bc9c5514f401a55cc742d737fffde0cb958a95c235038f59b245c4d3424d751aa12f6746032d7d0e76451fc3dd6e60975e5bc01a1746a5339cdd6dd0db170fa8d9106daa8c3a720417be23271560a3ae1522b81e814000a181f15231c5a719311cabe54c78712641e010e4a8c373d4061e42258514139cbd6e50d03ecd4227b9d3d91093fad69713bfe449e1e6e06b8e97ec067f4e7292078905bef797d1546dcf9c6533c4feaf0517ca0b69db889424cddd4511e7ad4c9eb440b2cd0d316489b17bbc9223e03540ec5c0aae465e958b1d0d8b1efbd5fd3542d64e587ba25f13045389fc3f538700e7ff901f38995440c57d687b9c6998e3d8a6597aa844158a980647abc278d9148fb6ae80d4b748916846105305a89afee37a681f293dc2bd73b49393ddc27b822e0f20e0b9b1440f8f453241f4c5b739a5a0a2a01960a0223ca7272232b6382888fad8d6ab29d4d71fca709816924f81b023252587357612ccdb28ea33330848d5ea056b74deeb6f34a6e539ac545c6c5a1d716b860117a17dde86dbf0696e85193c3bc71ea5ab572e9a7a03ee37cacf8e13b5d435f31d69cdf7eef186bc6e71f4a582cdae78ae3e8,
0x6a206f1903756e16a5acc7e62b4fbcaea73898a9d3ef071fedee3560145f8cc5ab8b9e67d5f6b026a21058997e65e0107389895915d112c703b0e3decc3adbd7bdf019b5e0f8c911e8f039c1ae81665adc6844a13d57c5347cd256617555e0cc9faa3621b6b8ba9636d8d38d13c184052a6fc7bed92a296b5c4cf301961aa585752db97ddd51545fe953507040f83e372f0f53abc58729373816a3f2d21aa8410ab45222aece56fe08357e5c74abf3fb5789037c70c1ce9d92f71cef2a66ba7e92412d6e7eaee12c5b30da36ff19f3001a9ac7e700f979402736b69cdd8a4a91ff9505955d0dee7f189df226faffce706fa69f8f4a075724983b27eb90e3947736e41bc8b92e6ea1dee0afdc339bced03b651f82cec76dc865f1bde7a42c946327846f973f0a4f6aee0d8f57c22cfb54eed237150a8224807945a130bbdb432562211cc485736a13f8256ebaa1393bdb4b711e5ecc9cdfbec491af3c8a526b1feb71fa590fc3140e0048778ad3418b6bef788c25aac0234402ee8bcdd8b85424ef965d1a9de659f3327649375a000e036562f0e64a384c47d8e41f20cc2c1e535057ea12b9a2c52c81b8529e60e56cf990559c29164eaf1dccef0d6356b0c62aded27a821da6c08609985f4c350a0ec31db797871d221befce01b9bba21b215b9cb5fe6e6b99d6ca562a7fddd89a92dcb434499a8fab5faa52c393ee1f2f9a817936ab907274d112e9ff64290d27238dea611dbd9cc2f3a898240eb13ba634fe1a55e5f39e59384600ed03b32a97d84347d9738263ea040e111035916dd95c269fab8d8f4571a6dc942edbba29153172826a4345edaba1dd98ca3491ab5504835aabe40605f679eaaaf49e9dc3d999072b7e57e42336bd44f639b3a915c0f7acbd806aa6537780e80544949000a5387dddae909262133436492cb54787f5ec147ba8ec9b65aed6e85372d0bd42568ba51e26cf7a00e735532e4e7a627c62bd8e3118892df229428def3cc106f2d7359ab7a0f240b62272f8f74bfcc9d161d340794295fb3da1ba3383a93d9dbdf8dbc915de2bc073f05da1ac5eeb224a4fd4df8754f5d899e05298b502b783d29edd72f51a62d58dc0fa8c33170aecb6ded585b306e447628b2eb61af53803d9745c65fd2adf8abda31a9bfaf6d82e8fff04446b94c2ee6299a9100f5df5795c9ce062b60a162f67191029a5e9d2fafa562a4831c25440e1092af3bd9cd7a4503fe8798eed5d5f9d2f446e14a4a209502373f1964ebe2433128d309cec46042ae0d61dc9b097286fd307e7d114ce6698c9855395f1552633c07d7e7340280532b72df1e6e31b5337c40e3c5bf4ba479ec44717935f94847741d25a8cba5fa3b04807a539dc947850e5161e5f6b97ec455ef03d4a785b973dffd3cd83816eea4a182f127ddfcf6770538cfadfb60d66adc894eb,
0x38931eab079992b15375dbfdfdb8c52d706289f6bda9becfcccd02701365931458508228d6b56ba3f9595972b9fa0dbb86574be49a7456757af9c5382835641c160710e522305b1c3a308607c7a141438ec4ff211d4ede027325e86cdecad95a19cfd5fd55243666c0a4f765a0815f10cbcd4051d8aa2e1a701d771a3c429f7cadb190771d37def941b2e5df8e7686415e9b6e0bbf616fdc0a3d36c4b551e6ba36ebb8b392e5d0a2c26ddcb33c0685acfe8d93fc458d174320abc7c377c4d2de5f7c5ed24a9b3f2bee9a273d79f09de15587e8935f97a6fc385b211b5d96483ed8d46efced395a2a99fd12d4680d41eede4e0bdff97441b97c1b23bd5d0f271430c46237bf9f4c974756d84efe076e8c342bca34eaeaa00adb5d7ed54c1f41cd6c39fb8b0c64fbada9e9fd7c39679a78455732e1010291f65e6d418d7de2cb936d02d8a12c6501922d9f053787ee0d161e1ed1a8583e0e98f46ab1f413e0355ac92bdfdc99a64a455ef9fee18746ecbf4655c4a2e32f339e515fdff159598cd464076250348074d432594e953d74601a597c04730d17000fa6cdd7445f53920737950f01521921b4ddb67ac463df88e46d175a904d711b3c9a922be917f2fdc8da1645fdb28b278ba22b5710afbedefdef90598ee5246af62cc46765675e038b88f855665e27a514ebb857cd18a8107101f156e519cb416dcda1c197736090f68bc9813bdd04760c3169f15d4be4dffdd7248358adbef344baa46fab01e52f24f72125822961ed2b2098eb3db6428093f968b24467255686466e540fb9e8751012d2137b3118293cfee4a0ee187073852734f46386940df84e2d510803572e6ffd5156c31b39aed56277566b1f65bdf54e57fb6ae96e7d5ff6634b26fcd698f8f8315c5a11101c9f03554a8bc5b4dda5b055b692eb1d69aecef99dadbeb4c190783b49b1f4d7f15aaae04b8c8de5b83004c215599098abc6bf189efaa3e1b5ae9ea58962dea364f41ca0269303aeeb82e7f747af9e17fe6bd746b0e1567b1b6ba075294f82e9f099cf80c871de0f391559ad2a49714b835a1b376ed7ff7fa897bcd99a4d50cf3429d00709f74cb25cbcb0c2f75ac4c7b6efd4f11647783c89995fefb4a2c0b1ce0756f99c00462f1d1cbf0443d9643e66dbf8ba6b3fcb6ed5993623e5d9051b58acbf55a681d3a5978b6988ef77ca0aa03f2e7197ce6ffe3c3ecdc8d0cb63209462113506eaf2c23bd1ddb9910a6d189e82ef95c4c20d9130350769a40e8e37474faef081c66e717adae7679adaa381e8707f0a7675c05522e5666b6616346da8497f380251a56d9d8e58b8078b8bd69b1a6fd9188849a633bcccf69510b53bee417c017a7eefdc3b99a09e4168fe428ed7591484aeee7f70a1f3dc7b95f728a1bfe60eac7ad2ed46d33f958835ebb40fc127b4f37dc9b3016d,
0x67414ad799713343a54bd781bc4e210b85a4bee7b63274304baa36b37636f3d61c6ff9aa378ff139854109393f2291e384abec275526f0eb2319e427beee98aa39b79ef034462463fe1d7a1c1ebae8c391f22ec57940916df04d8111523eb44eb3820bfff4ddea0e821b2fa0c0f234f4a6e7dd67b625cd785ddf8e635d76da2c9b404b2aecc620c9c7411fd95f443be673d53e4cf89debd24db1fffde0d5bc332e33a026dd28ee41992bf620c023eaab8742bdb972bb72dbb2daf80192e9ea0c77670ba8502d53765d47ae072fdae49ae8e3c8fdc2585091d9979a9c0ba361308ecb5ff9e32b6241ceacd1040c743815a05ad0c93897b5efacbaaba50f400245387d520dd2e06aec4efc883e708296e7b37b241d38c1504beca84258e945fe87d18328156aa3e9729c85390756f635a7839ae4fc2e8ed4e09deb4ad8c6ab5ac9f0f036128fe0a86e192714e14b600ee032e36d428fa6bba82bfa306d506b38820dda216b81f621c78775dc4d4dece6321f46afbc08d03bb6be2c4a70395bc399cd62d926ec7408458d10b30ba12b7aeae7eb36120975cbb78e6b2ee5e86e947ee4d7bf01cfbdb5765ee5a0cef841bbd8d3cbac10042b57bc2f2fe09a22f4daf5b6a2bcd937e660653188922c83b02fcf64be1fa5f82819aa27e3db6bc7501c4aa10d57a8a0f85ac8756b32cb028de4551fd4cc0411828d7a39c8ac5af50cca054810b5a6f785690fe9cb962f88298866e20420df550eee51845d57a2f80779a5818af1bdd7a9e7b7810a94b35353eb767b2b08c08a76d6745bbc4164e1525e67a6f1eefcc6c47e7dce456653e6019c38b08ee482de4beb4121702c72c520c279f349668c29e7872aa3a79525e4d4d05b16a580a70c9b3be96685fcb28a842c8bcf2351e77705615b8702f9566d6f92509fc7b0d969d7c7bd26d73a4b7f8cef2cb852cbfb56964d649420d71576277c923139baa7b124761126c050b976467d5a2f26c481233dfb3fb81ad1b4b57c1458115140cc3c3a472b336d80ccac8c5b4e876a37269911ed81783fb0628b2a731033ad86faf9dd901107ea0e835220fea0b723d6645036576de8e48547cbe4772bf8216460679cdd32271fa23fc9fa80e37b4727078f94ec1ec35ab3b4a702000db8851443338d34bd713a3fabeefcd54cbb419159c79449e9349a47bb7d41bd8cae4535e5a99326261d4a6ad822ddb680b62b172176cba08a133f9603d3c2d9dd26d87422bccb1295306f5bc3ad62e07762f53092ca3b5234eafd68d00f602957404edbaaf252faffd50d404e9f0e272e045ace465cf64860424cce532cc3283e136ce124ae8dc18a0bcc0fa5cafc0c84b5809d31fa0d6d810193779636cf5951e8aea33fb5c681f55f40fb5d224762873afb1624945ca6a216b4c7e125ce779f9009c717975428b1209b6a556e776959,
0x9271efa59e0fdc3e01612996f1c2acfc2732db40d5fde51e53dc2dc7f8441f8c8aeb85e9a94f616705452856b96a95770389380b3edc47eb0713f3df8ff5cac7e65ea55407bae08b74fd27a3740ab5fa5dd23fd9c960258a6a4cbc5b757ceb0d8049c5947608a9dafe18a7416bcd9991e710d6af8ff3a2283026fdbcafac745c7c5af1e68296b377968633dbd0f21bbc4b8285248c6f2becafb8030a4c149bc6727a889af3d8bdfe5c29a434e8cad9218e1c0be39678bcd4b4fa9e9cb86a9680ed5574455dbbc36ca36aa626eda1a4c043484e2327456e05b4513ba2a7bd37e564efd3c0fc75d1727ecb2189acf49bb6403401dbd63cfeafa07db043fbbd51883eebb69481342fe9f810bb6da7ba4fe982e7f0b342ea11e9dd049b1fd0b8a7f251d883bfc9cd6be03cf60b2f8e0f3b53c3b370062c2aed60f7b9c58b2acaac26eb6c92b69435f27b0ce11aca319a15517a040d67a614a580ba1cb38e4f67fdb865d71702735a82db47fa1fe61bf0f4ba315486a35bbd73331d56af73f43436a0b627cfe3a38d8f82d13ccfdbf1c4ef0593baf729f43ad408bd092fd5ccd4442274d0be4fb277f8ee80dd5dad4a82752471bd7bd9588e3e5b1589d648290626ef1236cc849d60abb088c233fce688528e3c00c0a90f2a8c0066c21c899e2600153c90c1545dd6ec4e113780ef9a1539b63fd5c0d46dacd1b89652ad2dbfa54f86ecf780c9c41c222be5851a4879b1f72bdc2493b30bfd86c908b6870ecb055b874339eb73632b560677f85d2a9fdd30dfe994967e20cfafa258d5369ca5d9ae46bfa33d72e815b1274ae0fe443ffc7e4f3cb0050d4aeddf8f4f72ce8d2a7c7cd0aa6e02d97cbcdfc4b16ed3ac2073131472cd3b0b197981ea28a3d9e655efd482a189433861eb666497677870d152162d3a17d03ec2586cb61b1f211404783dc0607a5569ad6ba608475c40f8982ae14337717bbb3ea1b730f8e6b804e31abdda3b3ab38a6f4b00b91d38caa1dd9bd1ebf9b01d2edbb64a9002da9fedae19c632739bf2d6ddd1edd4cdbbab876f66dd336a36728af9015d9721e2324afa1ccecb08518a8f989401fe0a7d9ec86c0b6efd59341a21c6261e701257e35cee0ab0bf0f0afafeb7e5069bed3461b7a7bdd6d1b527e3d0a9c31a77a09b2d9912222fb9cb0fd1b85dc9afe34a80b541ed51ab000420a6e1be53151df0cc6a31d4dd546de4b128beec5287da1552a17217790d43010c8019f28b7a0d0c7f2636cc0ab06f9601c5975267e989b3810fa0aa6a78b8aba828e376a2d4e70f527c64dc2cacaef48bd0409dbca4d563147e255ac27940740ac6bf8fc3ee67a1aa71099a5454722c6dbb6164f0c4e67cc9d76b28054f4d77a3cb194bc0abcb9a7f85d639889fd7445d38dbcc21573dfd67d33451b8f4a7b51bad7772e3f28c817136667b0c1fe5,
0x8b05851e114620b6548a80ddea4018e8c9462180663bd95197dcf4b41b20f2b4665aad4cbffaf1d87ff114a0fc8768b893d1cc3966de98af91cac703b27bd3337add172d1085ee6e0501dcf7cbe56756695c2fb39002b94e0d0a98730f482e5df3e2088cc982699c7a565dd1dc608d4a2b072fd4d36c3b058c993bfdd96aaec8464c6182872278e1f0e142f4045c4a57b7b555a134120a4ffe3c16c9c1a0870218629a62dbbf441486e21c9a64ea7db0c27d707726534ece2a5211007fe4a792251d283bb4560788f9810a92e1012f067dbe3f2134963b20d73ae301c9e09d1f14792d434503a864af9710c53c9fd89c84d7c3220f89b97687f3400ca98f7fea8de3e34958b44cc68cbf32c76ccf35fb331275acec922df90961aee1e66fa28f4f277c5bc7124ca8731f405fd7dd545ab9f571cecc6aa486bad4a909248fb351d282d65fc03b5f5d149c1e535dc36b450981c1993c87328b43270f2cb91ea7078fa973c5434d72a3ae1935dfcba9d7fe84ded9e9017b37f7f4fd77398296620a65b10cbd935482a1d225b253923a14a68ed756eb3c1dca440c78976ea17525350707581149d30f2fad677a47f677ecf1e44eb1684f2fbf4cda158e934fc6100faca2a62de137d840274aa47f53e191b1b41b051d492f5a277710866504facb1e91c0f4fe52fc57516d87b90da790b891067494341d6678d920db2fc6cf3054499dd10d3e77112a7cc9828bc526b047794ce2757fc9b34b2e91bbad965392c4f51b861b543bbf1e292a7d68dfa09652d7c15c9c028784f34c610af29c4b82210298e04b1731eef84a2276714016eb8335eba4426e57f4892ebe36b7947bbe1746dd5c0b8597c50d84c10e3c146adaf704a348966b630f789c2636256b9b6d035d034a000916966f4144460602a8c502c995bc44d7e513fb3b6c3aefefb1700dd9829c6429990436713eeb55dce0847c653ad7b2ae4d6d20170a695e5f4ad95640c7a870aac047b7bc829a7df75239ffc80c649754ec2cfcbf4a1fc8ca9ac0199887c0c4341cdaff4f3f61ca5bc53032696a36bb8b7cc0624245b4463d5db8710da5d884b1dcde1571c4352816dab242507dee721a32a79348904f0a56d2da18cda03c5dac634580c169129ba7989901bb8912c8ca50573e798edcffc0392b97e4bcc9ccc8a46d0b471a83de3a73da14c71ce01a8b370c84c452eb8c76a8f56e9b26417e176618bc0eef6ca301766b194a8bea11727934067ac7d31cc348850adade0db49c504431dcdfda63ae8b9a724277a39445b3db66ae4823dc9ea457a786f3e7cfa3d70ce45404efcb02fdacfa06ffcb545a2e8cb091a9086e31632932f9bce3347f9f230b03086f7c1ed536fc91bc8267c6231cdeb80d6d659a462106a740ef6c1525fd88367780d179f61d82db96823472e3342ec43641caa341437034,
0x88fcded1e6d1a99226faad3d1d3e00e86ddf155b5d4d23a3f48b902c421fdf487bc30dd20d0e8304896cd0499ae0bd9e855fe04494de841cb9c4a90370008a9981f8d4624c72bc2573c55e6d02830617997b962c966fc44117609ae9e8e470bc37af1f52e5da2ae62321ebbc7cc1861c5060ae0d8af98895e51c44e7f8c4fe327d29ee4c80a8665191d86283bca97ee64e38ed9f4fa4433bf0e0f9ba2ce9fb9f431a971b29358d5b26b57940281021f701d21b364b3f16e946413c5d3d55a9f264d75810d3496c19607f51e11c9004f59422edce0adbca265455b3db09a31c9af0509022bf75589be97bcff5f8ce21d8a8f1e4590834d62d396ab22cbb9294e158232b8a2def05026958a4e0c2fa33adc949fe3ee46f7a6ae8dc28c614d18f16331b4129466b2a2a7df047128fe2c7daea777bb304d5c7f466fbf4664151742b2f1275ec71eb337d515b27ac9b6938c2d01911ccbba92a99859cd8418d6a27e320f5f4b963451740015c858f295838568b7facbf45b2d667bfc643da96fb582ae362419dbd055505b4584b58670d09fd288aec386be20c8104926d73258fe6c0c6f4ad08bb02a9a38952fa902cde47d6a9c019ab430d3c607fe7c1a3e75ea93cfcc43b2da26fa4f67292df54d91fbac7b461a375912ef4815ce1064712d20ec4c1063635aa4a69db6c488fdf5904b657cc9e2259c0c6b9da39c4b6729304184172510785c57713b05a57be6f9d3f267127b32f1962ce9bd163d31610beef9f4d39079a383cc379b0b3f2f9715e15df763f05280b377a49431c59f0645f137a065ca174b9113dceb02c1119da1e52ce2c27c344553917014344c049c8d314abc1c01fefcaaa4b1b9f1d432cddd8a132c6bfcbf9aa1c4244c98ec15828c9ead28347283fd4db233baf245f93aafb359b82e4bd133bbfd6663b0f92b05dbef8e755418fb5f21ce5a581508743a80fec0a2404aea0856019f2415c6d1f5f9475676be8019f2f501f5d13af8d5b802a09d1cc505737d2b53c505bb41ad443d7b4ecfce5d4190ab710062b6c79cf2d1c41903d784d3e5d0dd143dd91b70029458d36dfc7cba2d5b0fab53b23227f284819bb44d4b3ab0db986f75f60cea9c797b7cc5e3b4ece31f0d43247a3a9fc3d4b8acf788c499a80110d5161804e26ac0cfcd720b62235984a9507d7fe4da3c5d3e05746f145fefbf2f9a8d1b4b93937d95ac476aa19ede24be95c0c00408fb52ac149da3ac354970e52c8f75af4b31caa4761cd185427cb6867692e580a8a9d7790cfd417512033e3d007e11a89a1e3f35fefd4eaadafb0419059637816b7ba34043178029523172cd3d3508523c1dfeffc5065454d5bec0f1c844561cd7eeb66650f503bace42afc7ed6bd3c5cc24a59df3cc601445d541f8132b9f492dc114bb33c05f84d39723f88523c818a3db2a858c511,
0x387f173ecbfba00feac5839e6728c52f27c2d0e07930d94eb3cca56221b0389e8110cc47a050997d929c83fea1e3f8db9757ea3fdfad086938f2c2d54080b9c8dd151074136cfaaacd696e8fb088e597a29a7438c499b658dce092393331c4bfefdd7a0cf9446e08994aa33ee96b67c41323b31ffd986eff774f6344ac497224ab2d39af4d304dfe06c894da4be9b334ee82cf6ed1f5d3baa7f4e83b5d67ec65cd88bd52d40a6ba4ce46f8ccae8db7f81a14465a3f88ca6054451272c1fa00d8b8f1b703e5cf2cfd691d727e8d8008140596209f9c9a9600dfa958d6bce60182e563b8e66c7783c672b0637759d995a367dd2353a75a7d377b4dfc0dee6c934d7ce0cee6c75548ad7e55a4a20aebeba004a0e3ab585530d2f2958199fe9da91a2d4ed63c29d7291e9468074d2e178fae81285c40a7c6b4851e1e0ffdbc5b7f644ede1b0db0de76baf103602a04c9f4fdbeec9282b3914d51ba6ccfe8f1b63734a6bbb79448486d288948ec7ccf6b5c0d39702f8cbb8c481f6567d8bfc3056a854357069c08b9a2b15018bd9fadda9b8602c9218c2c89f7b91f21590ecb22bd31377d338407279731112a53a55138b46523518166c9b56f5bc00716fc2c901144465064c1f71efdf016a7581d1c69b411bd7e82e84888ad216f78bb657b4a016b62afb2a81856b8012b178a0dd289309e672eadccb0b4da3b63121899a57f005078d9c41ba5705c9b98cfd8d1f7d9bdc3f4afa6f92757580302b1d9a66c480cd41337bc08c542c57d62066834ecc316a88a7e5fe7e943399e8387da0eaa8122144d10031446691fc1a788265097dc5d45fcc829af55f942bb28710bc1d4d85e4bdfe03e1939d87b24fbc8e4cfd87ee2de417e7d817dba76ecf321ca2553b7d762c0fd6cbb9f5d81644693b4924ecda14f82d4c7f60e83e758002b8a7665e0805da970a815cb1cca987820e5e32c74c290ef612b57d8b87e096667d50d529e9aa8f47a2c0b92c4883eb554a2f4f3558a2c14b2cea37c522f5c87d072a3465c444c32995063ceaf9da67d5017f7930a93805bfbe15a6a3da6e7b2b0ff4544f21ed7943b9bfb76b71d47258cc110fc060863ff280bbaee2834ae5a204e6b47e5317ef80ae8e36130a69b7b5c8c48a4482e389ff23f2c0bdd247e13fc0d237589b2d7e5cdc7c78afd6eaead4aa3a6c166cb49a7869154aaaca30119623579ac97ca1f8257124ff24b270abe9eb0f2237193e7384bcf95e5f440e079ba2f2f6a6e364c8270d8ff70b1cdae623bd58a86e48e7c228ab43210b836df6512d01c440fb629244c234050d0bd102ae9e595b8221010f7cbbf9e9d8bfcec97203d2153cd6cffcbd61a730f4f367b566eccf68c0f2180a14bb42ecefac36d60aa784901ecbc1a3e538a891a5051b31f650c3150eb5edb2583fc43f488f4d6cc0ed5f3feb1ebb9,
0xb9a77bb335676f2eefc7753a18b86abaaab1fcc7e59bff5855c092215ed13fdb1cb4307f5305925c02c08137a9d67d6d34b2b430c1fa6127c2bc95959f2848fe0300dd72f7f2fad3952e487a11a46032f3d937873d34de38c6d9a80d03d595c47c2be07c988ea08f5363fa42b15f1f82737306473603fe3f2712c3e6289b2c669755a5a110875202f30922aae84aa9309e93a2b68ebdd8e74061e2fd60bec9709cc7dcc934a692408fb9fb60b473e6baba832fffd675987c3bca45b8aa70034081b499f22d7e37eeed8ab6e3c5b45ccbba51b78be509d8143ac5a1f80cc4e23c1ce17d7504b7b8721d305739e94a5e79b8d461c2bdb47dabafc68a82be8e842d04c751f0ac2a24f1577190ff754b75824e39d59ed40671b74616cf76444b61bfc61656e04cbf3bdc31251dec7d65c8835235d61a1d77915eaf3b6c362a185785ff01f815cacad0c3f0d1a2abfd1811aea63eb09fe0f55b416dee693359a79409e1e39e64264f419eca71b90a333ffd2a0831b4ccd705fbf487642885ecc4105c25d92139357bf1aad09e5479b154c9ec7a7e1446b8f6534865648536b98a81ef9b5fac4b12120ca3f4150c6bc86cd2a449b47ceeaacae3b7ea4333ae0c4623e0fdc81930c80c7c49f9e78b5319895ea3e27e3b200c45950e65af86a14cc6e2fd3e28773d60a8824bcb2fa40f734f98ebe83265494cc0fefce7a6e586df6f11b7cac0eacfb6537fa3648015392a1bcd61426bf012d827b5d658f6465aa4f90d31a2d5bed0e3b8e9ca4181dae31079b097e28fdc6da9c735490c134ce007ff9d3f0323e945dc90227900551cd2195c123138ce1eaa8ef6b6194d9ea5f3c9c11bf7d5951d32cdc8c4d2492a607861f8e5acb907f27956e002dbf28b28a9d6d99d29187ad421c0270862919f82a797e52fd01538e36aaf99cef39a369a9a65c83297dac514978d5de7ee59fc98a78702056e864cbe100dc7c459371cba51ca30052209702569c805bd3852e0ccd0a84f1d1cc322def0e298598e19a4aed5776c1085eb9af0402debd5d6e55fbf362a77519c18cd48237414af6d8a09707cc4da20fd3975fceffa362e5fe616a5f3c607291f20c2c70aefa6dd4269f3e9b31b7c54d2894a57325823bff7a2793cb1c3c6cae233d04466af91b21cd08facfa34dcee50f6d7ff76a421730dfd2975b3b31ae81bc53587bfc374b989e2bafe51cc569855eb95110b37f11765c8eee17de28907c890624b73fd1a97bc4bd686770e6209264c7a82ea2b3193058b4c0e660abf55d79cf01e120ba2f86efd4c4f0468f2058484383754bddd748c2a34a32dad0f2180c325a87aaf9994b43f143e83e93edb627450cdb9689fc20560eb8adb1d4be496f261b870d0b93fc1ae34ae91b42cb1a4c8a944f4bb7a47b077fe32f39a583ca5c70ddcd7bf4bf10bd5e41ce7c67ee7a3,
0xc714d8ff71ea380562e0811021d3be03a13cc986fe7744d52f28cb3b31b8914968187ffd2c378959e49fa45680a8059ed8d9b420ce0d4b5d7de0d1a154542d1763c1558dae5b6ed1a7d0fa5c60357c8e1294a91c4ce84d3342dab25c8210ecf1d8a7756ed42baffe8390cc85ae362754a482295704a4ee2fd51c5b6f29fb4ecf0bc1984c4ab63c84d941b02a270cf3683628a18339651fea3af92c694b4bb2c1b7b3fd230b91b255fa9b260c9faced4bb1c47cfe4e21a805fa02903b73b0449d8b6f5be41fd6f455c28e292e25b5c4f5609a3f07d70080ffa55af5ed0ba6c50a7187f6535736f401cba0677d44b3d9131d1cd815563afdbaf22cc3eb0ee347f06e060767d41ba126253cd7230007fab0e1f6e192834fa0de8b62ae8bd1896838b44e7dea91811bece48f4bf3025bf56990ae496fc9a74e4cce2d5d2a2bc116054c5db7890ab895e7c9f3557bb2e3080600680a5acb2436bea4d8101602897d309bcc62acbfafe7530a856f78228411ded83f8c7d1f163e1126babaad757669ceb6046387ff5283f6f9ab12e90efd7a0b4e373537b6382c7838efe13500f7792bcc253f69141f58b86e34c97b0ab604c2519798a5bc8316e0bec84115ed2e9514cd9f43096524788b58571e898ae2d4187db2b8926892dbe568a9e7daf134003d80ceb1507ec48de89754408a573553e582c238e219d98f3381d7077099a9afce070cbec5647044bfed2e3f31eedd4ec2447d4adc260a784a6a747bd3f95d9220e6688a0e5bf40f14244b301a72c727c26d437601d1a81b2ae857183b1d4bc4a9e5b5fd83a382bb5f32a411bf6378188ac5c71941ff748b3b9c2baa138bcf7eff551d7ab1791bb05124542b067439d0b45b46e51947e8b4a8ffa0392989e90d3b8620eea54c9966b81c0c1a6547dc832d0c25b778d5221c959190910b80127cba990274143aaf44f2329e1bcdb74a577145757790157f4eb7dd1b44df5ac4cb9798807f744872e913a4edfa2f797398bbb02efaeb6e19f89d1c1bc157c20dde8df9b186b8d4f0b1e66de7ea9a5d5e9fb6fcb036c186d041f198105dfdbb358ae6dd2d66bda540f3382126ee7d1f154b14068cf0e5c7e5a9d68244dd23c9e2d713ab185b8ffd1689d1dfcf2314ed802989fe0a1b9536e3899939eabf3fe7f80d7ea82438f25e6226aca7263ddced624922275c931df6f592ce1c2af8c772b358a471d2f32ace434ef4cc2a40e7940916b139e679b2a3dbe685d10bfda770dd2b51e51e367a7b4782f7e054afa8aaf7f5837de48267a429c1b28d01e624f00c7a15950eb8e2d3787364e60948f29d42a230be618a3c8b9e8b9e658ed27485cdba435eddcf0b0e372ea92175f5456603e8ada1c277042fff2d5a70cc2908bdb4c5b3402d5e7bc813acdb83e847cce48f27cb0ae1ad241a3c3b7165694f5673f96c58,
0x3636634d309df6c67eea1c244e52dbcde954bd568737f59a05064265bc5f71255f1850f3b6dcab270c8da460e3ee978b7aafecbed4929fea1b8abfc15c23dbdd6d6cb295e3ff63be6a85cbf2da04170dc82d9d81f7b76b7bed078d908b24227f2730f806dba1e3cd65bb856ed5227ebd0c20172ee7496ef9c4ef569813523174eee6af988cbcdc363189f7868b2f7222f5ddfebc5da59ba120af1c88afbeb5bd564eaee7a6e0001d186bd89c053d8ef081d04734b8375a4279da465b5bd313b7081e1b10b55de826d26644aa66a9a1a0bbea20ef24ba3446c17b18ee9cd24de071f354fea2c1ed1e6fb64ec42f6863ac749abb0e6ef955550e99a76ebf9a3af58d3a6846a3aef2944c77a9658aa49bccb0984cd499c578e520365dec5547f5b2543b41670cb1f48e81544d0e198a1b6e90d3fd298ea2f4278e39cf537d69a74ad5234bfb729b19a6c5e4a9286b6f48e1b2d3f572e34886ff49a5771702174562300cceb476f6c4c1ad5b6f3b6e65068d1df283d6a0dfd3cfb544df2aaf1bef21504614e14013832a2c06ac153158b647ca8d85a5cdcd06fef165ddf977380f197c6201602caa8b7f73732e3d63b4d7365bcf9f93b4eac8935780cd7c358fa462e0013505b3a081a7d9e08288642866b3435cfdb22ed0b45fca3c43eb2552f2a6ed88c69438e2902a9739f24622a51bb74bb6e7c9810c93df129f778cec3bebf0e6fbca847b065add810b0e7051aa7b773060d77daa141c41b8d04cf2f1c83e4b8960f6c073ab305046db3a6bc45d75da509522a4dafb4986377211dab53b47272b8d91650fce29593596737df296b970e0c2797dcb9f6ba4b9e769920aa2190874bfa281fb0721659f5100cee437b06f27ebb941df8fb9c6602e99c28603d1c410a66317f655fd891efdfbd4ce610a01b674fe61f025f4fabf81a7557edd008ad527aa454c35114239c8497f27180bb41e15b2a49b943534d0211808f7ff258900e2e3b3c212c5839f953ec9f0cef467b8aac3ab325715eedfe2d540f200cec7d79eb141fbe6de55fe4f570c231cd3b249483d54cf1726013d2f133ff837e77c004d9572dcb3b568c3d1ae87164a1ae72aa06ac4c336bd6fa3fdaa77a43e9e15830d9892f117a3f89c2b034d688e993fa78675a977924c3a794e7c74e56a413b41f114eacfce87c98b4eb4decbbca12e2d3a2ee332f3f4f2dc9fcd1251b0f22b00389eb267f5754dbf8a812d69512ca4a3fce44a6ac0315f96f6168e747b7c18245c81a88a7f6feedbdeef3f2a1a9ee2f9ef21814c3bcafe26f8bbc3e92d5b195f4dc1273da2c29cf4757af8d92b79885b95b5763a99f992c51ed6212dffbce2ce130180393049f861f1f6a401c8fee985a4608e3f87a42d737c6bfb444d8e80f52ac54500f263c390fee7e2c0668c9b7bd964f907b0140b206a6eb6f851425c,
0x8c110bdccde5b67de17a19ca7096c41396d62894951cd1b20f9bd9e9bb14c20c07d07bafd9d3a3887d5229c2c798e448fd88e08a772678bf4c1577ca3c6c6901ae75823b9242302862364c13ce09d7166cd80f01a0287b4d6b964cd758964e3bbfc6e28d1de17a268bed70c67a4a19fb7a6138eb95a10520a1f97a24c660e6fb071d04b8070dafd8385278f20ff211675f97da86bcdce14ffb03b25d99d238797ab2db89a37019cb66c00fd44b4c840cb055e54fdc6f36c65c9d001d6f94798055e5030f46ac2fa05b19e68565d98505a65900164995571adfd3183d57bb6478f1e023f0cd0b589a4d9987ec20e1a94ed23fa5f4a04b38520c4fd82c2cb17818f8e2a738b4432077cb3548e11963325341771e1ba8b10ad8a9f0ddd694522f3d1e04c97870eaf959603bb992665f71434c54938cf7fcba1c929e36d682dbf1fe1d92f90c10d57a18386ad42f3af4e8fa7a72d29c757b80ae55179ef2362ddfdf4ecc33f6041177feed305c0bed105a983fd32c127de1a7c4fc6f1c8474548187015bb01130e250536cc1b432f2ae11366f4c329449508e4eb18ce80c66a010327add27f4e001595307db9116062bed89b4e2a53a8c0cbbf2711a8a6e79afaf69d09a006e810975c25af9156bead3222954285ad9763acaf65163e3912ec7484c21eb1cc45d00ea15bd794c669a891c51dff4885d46689a95facd9c2db22ae06d32cb81b4e0f674f07b153d06a23727e48ce3fcf45df3f37d25e9ab3bd7099a4d95767bbfbd93425622db917d8feb8fd56f3b67c1f4fb06208d1f25802340f7ffd83b75c49987a84fa69f4b9188a328d7ebf17404d8fa630c5b7468006ac87dd721b925a44fcf7297fc15f288437d3a6c5071000d3d679cc68bdf455d85f6bd081e62781777791f7d1f7bcf3cca8bdadfd1dc8aa51ce0e9f5d402c53aa5dea32654eb4ba2c11e714ff876d2327dfa6e0eb3f0916e47fafa91422108b94a7cc4c0ddcfb886efd5999ff9671f53ed69ed7a43460db9bf26815077c45a46f9eedf69299b49aa73690c5a777ec838f10fb60bbaa97cae4027f695f1869bd3589ea57b68b67eb8e6ced9512ffd5abb36b68228fa7daed3c259dce89b7e38766a5d49ad12a4f2a000d03c7d887ac911b9089817a2787a7b21a75f5be7535ffbad03ad73233dba6dfbc0d00ddae2a1d7bd8171cc9390029498ca91958d02a757e01325030275b1f4720808310a4698a92128211f4ee4ca7277516ec26d966bc2a842df548404db9ccb199ef0cb50da864313471a6a38f80b8c2cc007481080610db35c057ca0b60ee163d23334b95f97f697c0fc722ca1464a75618fe4bb7ba1eea812e07f69185c598596474648af59f30403183dfac7666b5b999382fa1474473cb22f074ca20e33741caf1ff6da88628ab14e969817195f14f8f75b5f6907ec3dddb,
0x60ca96817b1df75fd118a1667d42c4f231a0b7553bb18f2cd59a43d9f7d791bfbe66ae3b3af4ac325a2e5167f2da1522b9a3c55304d9498edf6add77c71caa220f5352e7d4907574968953a6d42b2df1e57d2eef73c36626b5f1ec0577490c4b9f8afde5c626e2579f09816761d47f848342f9edd3ef38380969e7aeeb3028fefaf4d5a53f58b7a3a7c5bdd7b24fa299707be7526349534ca30f70f8c5e08d3f79eef5e7827f550d85e163822e1cc27074885c3364b0a1247bddc5c8b8a4ebf5ad51250e1776f96434f4cbb6dc04675ebd871c928ee58bb48f15956fb38ebd68162b677fc58bbcfc233a66234dd30e4dd5b8a8bdd9c38f1f500e5fd585682657c780c39d3a40f994d300cfbb3e6fa328e16ecc24b1fad08eaf2dc96374d1ecd64c4d2915d103ab6b37f42415748c159645adfb01d72ce9bdc588c840e22c8c1d7965c275fd13612bbfe3118d23a65f7c4a57ad21c6a80f69863d760c16bc3e1161c1f9811a00da1e791f766269096b29b3aaf7e3d5b6d824ad8785507273ac366fa80d2a2721224666cb9ef00590d69e4c117e8bf75dbdcace4a57fa04240000dfef81378c6a5c79268679e9d17bb121b919861ae7a098670e6b212a9cd627288ee2862254b2fd24c265c733232e362f391086fe6000e4a925890ec712920de562708a905e4933ddb93648497b886e6174d64e2e34cdcdbd5b94613d401f08ad165c1d0dba3d234666ebed23f431a6dbe7ea373a8ffb36215f531b281255258616b3a5f2589baa34f458f52c9fa5aeb2f3968001a686dae59d03e9b76e08ada98d4bad845846278a129cb2f23cf10fb6e8f78479749b6a101a108066920bee7efd9d4de5c65c56e8f8956d6ebc340a84adf0c0adeff01fa60bd6c5b0f574bb7ef2742c71736318edd47b16462f0423e8b651be048657acfcc7fe571143f358c2ff6ecfed568d6de3c50ce7a2ef2c859b9a849aac924bc65019894932846aa9e6a14a1e4cb68088905ab2a133abf89a165b1e7dab1682620ebdfc05acb9887ec94abfe99b568a4b2cb4413ab20c31ad0d47e8e703b21f19a7732552891084396db2a63e12dfd66ea863fce7096cd489f804ce34c2f3fd280e16a7bebc22a758946b458a67245c01ddcbb0a77958621690c072735a3c416d057aef709545b36900078e296d0397557f3c1e0126d3172fcda9fdc2aedf691b587a3e632a2b5588c4ff8dd1020bb49445f39053124417e7c8201d1b40dcec796d4191e6776698d1de0c3542045d3d8cd27a11627f88ad091b6e8d1a2274444f1f3928d49f2e32698920fca14fc9eb6e140da43a437d453b86388bcbd3e474f37d247293f962711bcf9006ee7e6f0a3c204081a54c7ac5cae7b8c37bf7270ed8dce1f433ae03d7408a43853304c616715c85f9deb9c4fc9d87f2d31f1bc799abef6837febbf5580155,
0x700d87b8ffd76d6139435dcb8ef9a51e730d950a44b5ae68aac6ed1332259c34f602a1ac2e7c355c7b47e729e1adcb05106563b0c531cded4e73837878d5102925d2a4cdeb00e87060bbb9504f70a7b9b3be3d34c0d68c7c8b7847473b1e19c7b9b423d409e92b3771bdf45c4555b8a4462d94115719dab3ea450511fb431456845566646d94ef5917fb730b6688b3d4034b420e5bbb309d02f38aecb6fea39de98adc7b117e12ec96846f81d1103ec075d75540a53e35c472730a5bdee0b88d258990837900f3f35e0b6b57edf8c9dc414cb0452ac1f1dad6aa7a9f46cba953b884cd193a2befdc4dfc0f14f95098823e3e461cca10233441cedf020008a0bb090d2951b39c1013a6af2fd2e8e3486d13d2e52df2838aab6133a6cfa5304960b8f8c2ba2c8d4e84230e034110bb262b19da3586761aaf66807c80c15bd60f96a590d63a1aa4a212a5235370486e7cfa9b900314eb737bbea1addc54424801e0ce54a49d5c8075b8211139f53a7b4a4d4fb5ff1046f43e1d79a45ccbae719b3b2af2bd8625d5544b89787c414f64ba4869c9f402e30000e0fcccbfcdb496c5ad5b1d4655cdcda6ce25bd032541a3e86748f035e90530f13a57498e5eef03e70c07c868521182a24f6d142c0d3998b3712e0a16ba6966235f70ad3f9420163af846919d583f258c74e383e79ffc65fb3e66606e54cb36be5a0abe3ca55fc8b6301014cdf4e9161bbf4cf2d998545ad74cf4bac6c9da7027535f952b394768ac22e4af725643434e6361546d4b65df45d8394c2f0cba57a399286dd6286e1cab39e89aa45e263a3969885ebaef121c54c7f1fdfc6ca2b7db37c5f7f0cb199673fc977dc5904c507c6a0cf179e7501593d98df1d8e3499e2bdbb518286d5604da1bdb47ff3c06f514c61ac745174f31e6f91bd6d55e6ef0e888f0b8472a188bdc8a10d04890c3d634787363b32c669fe000f3150ed73180bdce61b6588328d1436d79a3c5e897bc80dee2a5e585d93e54650e8b2cec0d7b2522f4e90207bda259ab3e84aecd3e7045d7373681538d9950be2777cb59dce6dfbad7c12bd82cb329627390fe7f9b6bb52a8c6b5ea361908714529b1faa4569a46f337df21d09197fef01f3b25bd1f179382e536b6266e58a55add370b9360ac0e8666cf5c75c1f9159fa1cd466e0da839758730c350e7de13493173f94f7f9675f29a74984dd839d88e3a505a04fdf85d697c5808a52394b7a7e90006ffe3635cd040bae47bdd115a6d097bfb9f89944ec5c2b0c20f7715d10c7d3c7dac85da13a119f76591a3011bdb470e6e91c53e04239fa77dec83ff9431b17f03039817d1956190aae031557b84d259ac82397696211481e9bfe53cb6ad91ffe1fca257f8faa883aca55230e6c81716b16e8f537ab3c32389dfc45de1adffea87ba9f199644a2b521d989dcf63,
0xc14ff23713d42275e800fb34e7916414e1694d75025b0708a315251b3412c7ddda1209ce9060afaa8cca287bdec83e4414e69a110c5c7ee01569e3d04620d29bfe1df52af8c8750a9c6b0252f00ac802cf44f4200ce99b57cde0e6884e28fc2525d40d7a2329a4bdaa1f0c1b7330aadd61af43716801f5bf46c0712c693d74f7d381486f673bd1d8eea065d8e42c54ec266419d020b5454d110671b5f66e590da4aa474d06d681eaab8f706e5c6089e5a9c79f3aa663f6473905e8387122679143bdb68f6100b440991614d1fdc13179b5dcad51ea9e091e0f73ffe51778a0ccef6db8190a32d5300801d628b54bd4acacbc052b6915f29a1f09b60d2d57b6225273f4b3071eb2ebaa56813b3d3e92f49585eec2973a868ae86f7bbdb2372e85a6f860c12282c2a667f29c0964f3fb82e95f918a13d1ff240ed74227ef028789ca73ca44e0880bccdcb93018e3cd69c934351d74151c29b72e4ce203d9634732084452be7133873add4660b84e7a03d6df4a71abe381220b20baa0b5ba60d39e7c418c0892856ef18d04f1141bdc9e4a5f45066bdf01861061360668ded92a33623eadaa37ea635c762193f31ed76781284b1f82fc8db22fbaa1ae3084c9c7c3a2c3b193768d2bf6b36d1f3c49a2e136ebfc4c166fba5395b113fa0374c6f2ac037c43a567bc3588f217d7e9d5b08329c5ff11c6764427c979e9a3b1bad8c3f770c2e28bb998f28e3a6f0eeaf43f4c4f4566d201c5a8e8739f56037d27ceb7651e07d73ab685b824574ae2777e56fe18549dad571dec50c26b17858c9b6cdcd31e089ca068ff63c7569d1990d455e9553bc35c43923e4f89fb7844a35be9f314a60ce5d028d4cc1bf7532ccf74621b90de58bd77ddd1200bdfe99c31e4fccb5118d70f51ad7255c72f0e49f41237c7ed04fb960582f7ee37f2dbb667ce7452c662051b6ce2b81b2aeaff3e45e02d5f74f72138c9a3b0f3978e9548ad284c0c689787bd5446e02bbf53d752a955a8433f5e0bf30af44eaae7b3736b193ae3d2cf54b4dd812679f3c928cf6bd42d9ffdcbd2df8e021d4d3fe5b4cd7c10809854df933c80d86da8fc6a28eafea56ded90c265a51fd32fcc20dad333aff94502646f8a1666e24c342837454c0ece148b2e71cca6b073fe0f2c21f3d51744b07e54c5318b351d1ed81bc32e33ee34276513acf917d4699ee9e2f3cfccfc7cb2712b9f05925d0dda2d70be58705e83fef5b1df2339ccddd721ba5dce34eda1bcc4ac006f845c1133e63e615631da5c6412e5654102c1e0bb5fc4feb13bf21e0ca172c82aae3561e5d02bf1f0eecdd0811e00882c1a361de18f63eb2dff5b97162dd950c8f9b2086950eb2f3536f94e05f20bb3da06af75b6c0f08f36b7c751d720654b6fbb64e8e1fb799314e943d04c41a15b1040592b2fdda53df38be3f62e9b55c2,
0xca162d5241552f22de5a7231558287e1f90d7bcdee488d5a8a681a8d6e6f7714b29cf46e80ea46a96f41e5fd0e62634fef6fdbaf09b33f6b4a032ed1cdcdf0ba8bea663867166724307a6aee53c43f17feaa1beeacfc5f8cba2bb8de4313bb9f02aeaeed15c92a92ad64f22f96298bf5832779387e31ea7b2c7f757b2c91d9f532603470f919b4e8b46d2c163431cef37928b027554faf0ccfd12287b9c6e416ed96f5e9a55da9ccca6f736062de62549c94bd092bb18e02fd8e15b58f04fea326e695e5d54b2a5ecebcd040ce115f9a9e972eb10ce2d6d530ef5e10564e1e71f45d6261db0c58e7b2e1c64d56bc2da3566f9bfe2d2a81783cbc753d03fd85cd09fb84f034a7abf6290c6cc689ccf32ea4a28fa8a01609a242181c58e147fc40268e7e67f2de65210b8d2129fa0ec71126f8159980dbae4702b9ad3d9439ae747ac2dbd3017175e80441960d4b2044e74413c0ce32f34c8001dfd0570f1b36cfe2b816609bf9361b3654582f31860341ba9b1c65d7100e9d64ce341e52efe046c81d1ef0d5ce6b52191d5483237532f66ca03a6cb4647ae4d696755f6ca680cbace5a1eaefd12725b9bf8e7240f3c95cbb8430483995ebf88990671b0dd2ae6fd90768a7423792f79801f468edccfc0561b311d1ebf68b9a17845fce8867126de495f0557ac280f3a3dc548d1c72e044f83169211732197f85b710b4200858e346162e00f18a8c67deb3ebe3666629254da41d31088d91beed0707f3291e1f041c94ec57f8db81d708dfdc05004d75220cda5640e5e4eefffb1270516c381241342faaddc388cd672a60a3e372112e8f5c8d5ec444e7f8cd1a4d222b6705f9eec5b2b6df97ed8ecd59b09c11250d44f3fe8021e850c8c89b84214da188dbf19d40854bd940521e5e307689d6ad44ffab80e65cb7eac4b82d6ec5a397686c12a8988a359dde354c4a0a2dc0ce33fc99013f9da743d01fead1a066c69e43f1d27f0e28fcd57c3919ed920a528d8472d58a543a7365d4d1858b73062a5af7424fcff40ec6ca003abff1ac662d56ac9fed904c47d1df2d72b6001a570a8db823b5d76fa1286e205c2ca156165247d83df0f5d2397664dc702406979506807f1472be17c2f09f7f11977b19270413ea085344bb9b5c8192e39a44c76c8dd7511d1bf7e0abfbe813f1c85ed6275b42bf868a7bd95d52fce9c73f56f5a27ba1fcb050758402fc7b9381ef344c08cf8721714760eaf2d3b00be76f354e4761429dec364218b14881f2e6a4f11d474c584f3b9fa72902553ad7630a42e6a5685c029df339a693764304c862821f6cb8bc33ea1620ca5e61bf97d17617dd932ebf02565797960e9c6719a854176f45e0918d4cfd0ffc00c1087f2800181a048dd2b612a888de88b7c5aae6051d9720fecc6af19389614570126cc3edada07cf53288483268,
0x3eb5220d62bad63bd13c0ef443c5f3c7c5e35e98a190e3ba7b110350455c0e64240c778a8a5e60e760d3c7478c5ea29c83cfe2dfccb6109235bdc06c3410506dada30c5097a25563f09a418e550d14ee01185b8066e1c7108f7f676b7bad5796011c209dc9d983fd332f3809b5f7452e6afcd153f2fd6895010a4003cbc5b41916e6860aabaae6b6fe22d2924202c504ca844401b34d78db7e2903412cd504fc2ad2730bced0d69c041a9e3313003b058995bb699fce546e5dc9936c6cc5367af3aca8fd6755fc0f3b4193201bf9e6f35e89e811530259561215e13bda743eda545cf13480c3e3d7da772de46eb88a93f9eb5af56af9a77450336d8c77fa68a3ce52cd85e26a2605c97f4abfac270838ad7faf15c909ee150142eb3b6159c983395b4b22a20b2f099d91f6dab4d1e78533036c4939d8588453c07ccef3a03286444cf539b9c3d524a91e6ff83951c74f198212730eeded773f3c78c35189d47c6cb93650d391ff13450f3c549aa543cec9efc8e44a81fd603cfa8f48adec08515ee5b4e58e38fc21b2d05200fb61a15adab53bb14554ed5417fd6546cfd3127822e5ef1f240e1344f673210e015bf9f035f641757326f0ecad81da2739051cfc98084ac42a7d7934de145730928107a940c22c53f5864baec7932be467fe7334e0e43704d60b5900241f6b9efa97e766c9a170b523ce7a285b8e85ca200f001dd6bf5b5f996bcb1543dc15edde2901d4a5fddffc5f24364be2e6b5f6168486c34556b9991de8b92ee53dd92b25b2b57db1a21a9cfde01a39c28c911f96b9f86b71df1a216f459ae8665dbc9f59b1217ba4eb800cb637a8033a94e05f4631c4714c0396e89050904243555f2bf013a7d49c2f568c6949ee4add9dca5b434fc8eba0c0c99f866690268944c99a3c0d64f6cde3a841cfaf2090c729b7ff46636ae153de04fc04b8ea0a40825bfad2dc2046b83ea0e64a50c7ed913ec36e53eafe7b893508936fb3b91a89a1d0a0abb5f74aad2ef6c5dcb4234e3df8af7d818e52de2e2630c2d5c73da93e792a0a91232664505b384b573fa745d39533fd3a8a244dceb26375bebd29e1f9e0813e8d230f3c8167b5b7f8f4e5fddafe714a77d172ca4844ecebc3599ff146781cef27a220b26f3844d3552792271ecadd2e0392d807c29623b645908a1e73f287af8c9d63604719277a881228a27e3414666a0953851d6e293210a1517b395afdd67cfca2454d846f19378238cde6b83deae41cce98628280f9fec1bf3ecefc776a655ffc6c3843040106e811778b51d4e746197ef5065b2a3268e3a42eade6135ef727b57bd697d3cfc8773e53b67d704ea475004a130246783d3c81851b59a475ddfa2ccb69fd3bb42dca797dc895c1b52f2af51a541182ea7ba7cefcc6758b3d32608959813278e7ae6e283d89e8458e3e53c454,
0xdb9552ea84a8d7322f7de444f17b6233c6fb807f5ec14bbee9df5167c0379742171eb71861dd06bfa6d16be39bcc2a24a11e03ccc7fa625f5d48c3b6953958c7292061cf441ef1f6df5e002c79f25c62686d204c7040edd1077d0fb19d79017d6e4f4d8b9c135062d1aeb9eac4c92579b6b11de55e5af313fc9ed4379777b23a923efcc119290070132dcb858c276955e176e690d16d144e6e288efed128c1cd87bbbfe73f21e269b428b8b56f5ac6367bb70f8d1fc081fe748e61410392ffae71476cc73c4e90a8372e5ee05d4503373bff4ddb6c1459fe2637d1fe2d6dd50e0cc02978001713f3c07ab9e27acd4f402a2d41b8b993df6bffb8a465f4bd5ce13e4355e53c2ed7e82f558cab3f78a50b0354c69ab1e86246b232faa7edc94f27052b5f0dce83770870aabfc3a2d4aaa2953ab8375c5f99f901f6ea06d1e45febe6b10e580bd82d99c4360dace02007ac46bd08cd3669767ba262210d2c2d8c05858af2d7c3076295d03e34e971dbf6a20d9a3a9d81d4803619501df2b0b2185b612b796abe792ff6fe68b733a680d16985e942733e0e409149faf6608bca6274f0d89ea9ea6944085e3ca841e150f02a98498a1d1ec63ebf635e0a1c34b70e9d99aaf67020b2567beb34d800556311b8caf76cf08b3488d54118da6bf5f5fd8a93837f77370dee5bd4d55cbae2caef109030c608586a2e8282888d032e678ea130973c50152b471f0c731b7e9db3a13b2bcac43519dbc33961e430dd0f170ca77c7e5bb6903f844bdfde185cb440200d9928c9d41cf15f852b551d62a676594e1d3f7c365e8843e3fcaa1f70d51e265ee75ea31919864e920d085f6fa08e8e105df492798b765683120414d51bd561f7688ae2e04c41d5850ce88e2d1b7b90a1afdb042f525d49b4ded5c53f425347c5eba181de65152b09a453a538d427429696bb81aa8f989da3eb5de57a1b72174454ac4c1cbe0cc5c34f9b8b7ba0eb2c0d8c8afd728fd3215de254970b2585ebb4631573afb479a077f94c29d6b68c872097c6dfa225f85ac19ffc2d4fba8d22c8e2c957e5b28d177c504ab77402e6f86430a3e8c68ce5e31fb8d86586d7d8025f6b4d6546248172197782a295a1fbd63def331095c9f557a0f00cbcba01f2bdbd52501a3e898a5d6a129b2a4a86c958b194e25285c3a135c0803675c3d456d2c70911ac2cecc1f8986deb08c653b7af7d7317d62a8f6c3df65cd9d00929e3feff445731410f7eb0940dea2ff3d62f962941d8afd76ab87ddbbf5501d3888e2c1e069357f9a43f47000149203ee2c3fdeb24a166158602ab2e2a47739835b28b50be413639fc8ee04315e37d82a3e2d790b69b28310611e7b6396c671471c38f292894e3cd00f4404547a44f51c10acabb2f7076c42b3dfdfe83d255c851990a9369f71417a4f953d601d1b06bc399d3c,
0x5ad1163727715f13f80a3ae882cf07fb62df22e2dfc9a18f534834e4fe3b92768f943ce7c5a5e669f0019b4f0cc102aaa381ca837b80b734efa1ffc062bb512fa01c5645aa1d60e9996fd66c68530a173d1585724006e6e28db02067b1e07b42b5bece45550930e923afcba39bedebf428fcc7415a984a96030eeed320128b884ec7217618f568acedfee9477a47f5f84065ae849f7bc9f931e44208cadf8024778018551a3a25629e8c7c18d0d910d52419006e357e7084fc264e33fbe98dbdb407caa31c73c1d1ae50de58df42337c8cb308e7d10a75160ab51903d355547e10b01f8b1a6a897a56bb6d65cae5f2843a4e81262cf89474aedb7e415c82ebedb6d06472b824a7fc8cd27a0720dc9e2d63cf31db9d831e1725c159a3f56c1d6342b7a6112bc31cb94991c4aceecffde76624bd08b0ba9d0d801de168b7b0a2aa8fb1c7361b25a966d9282747873ea4ce846bc2edf368e7fa16058849bf0a189126ac6cdc3109677c8ab56c016dea24e1f609bb98630d1eec9a23fd50a7e13b5c00f3b46a63f8090178e679103ac9c64f01dc0160022d98a0673c88d6c698af3a0e9aae5c5c311cb0a700bc5580bdf07c2d937b85d2d208158ff2c84a583ed58f54aacd673a36e60af47328108d0c96bfc52815ee8cc56151956b622c7b4e4dcd1e51b14382e03d0c0cfc38656e25ca4e8fa8b91f6648f3d4070d6a8d337732e8f9eca698a85cc9d8da75452b771b3c50e080007a5fc2914ef82e00088794cc56b1f7cc83d120b34cadc61f92ddbdb8bf5cbc257a45128eaa20b7dc9c36ee07304f4dcf8c9ddd90f43ac1a271a654bfbdca00374097ef19fc59c95994ac58551ea1155e0f71aaf1b3ef556b08c82d28b386bbf2dc7f9d3bcfd3f3cf23271534e07ffbb7a9790c3e090d652e3676afe648c38eb4d95d68b8e214b66dbc80401fdf925d97247a8730c0b60ba776326765e99a1504cb3ba0fdb17b632e998e1afaf8a301f88dfeb6c4527f20b4bab23cacd9c26c2db2e98b11f9d252d6bb1b4c91089eadbe58e71d4131f174f35ff1617f3f34cea67ea166f00100e49a699f800a3913b108432dc115f1028f914da01ec1f545ac9a774d6e1db98c47000ca2d3244851aa4e8d2b530c7e47c58287408463a71b9028aa97980af1eb6f0918ffc1afd26ecfcca4e5ce846833a42b98f7f9139631b7012d96fc20550fd7c002df79d0bd2b21e4e3e5c4d6f1384b7f7511adb60d3c66e5711034d2198144cf04dbe2fba033222855543002d44ff94f7a84e65f2404cf8cc1b98ffead82063d715202f7628257461ce443bbbf11807515b1173965944efeceda929c8ba88c5396e5595fe8b1241e9ae4b20588e4f8634bbe97e19c99a479a691918220439a94b5e18ffc6c2f0eea4cf9f099f891c8fc95d6c3db63ceed92c4a91374e45e743d230460ced4,
0x6c087da6772b59495073b21ea06c79be4ed11a021ca15612eb4bfc21408648bc8e39647ddb780dd011e1d959fa6c83436d720f3202485ed897bee9df896833f2b31a11686734bdfb4ed716b03c37ee92097073040caec2ae3a7500b4b44df6ff7ce451b308ff5220fc8db546d32c8e2cfd0b8aa7e0960f1353fa386ce9c8a913e13139bdfd1da9f7095df5feb2c396ab5ef18ed14530a1c549b1f0fda2966e611af0c76b6d3c6595649660da3b39bfca2b6fe23bdfe0b266106d84cbd598337e50b91e434d24b4d74fd95f115b1b3500f69db55ea6c3dcf81be34b113a46343550f0f114764b7a43675bcf1b70e7b495fdde963f97ab9da215c67c3b94144d6875ab456cdb738fd6d1acfbb37137af706d4117388713411265b048384afbeaf72ae8d419ab25a9c725303dc556fb76e208baf2c0f1670324fd1846e1e6e0e8bb22db212f5d3dd100d85fca6d74191c8640f5925265d3d939b6c1022f7781ece9429b6e01a9f80abcdfcf2412514e200eaace0e96400207437d4ec92e0fb4ed75d0fdf65a558f494f81f703aa8f6a8b99cc7e04b95f8b5cffd61ad94671c6d70f15236959f6d0a446043ca5f26a7cdfecdba065998d706410bfad3306f011b16d47005570659c4197b2cccffa368d3189ce1e1865467e8dc77fb101a6c11e745289894eedd558ad90f6d8e51d83e2588c6aaf6fb50f630073935daaf7d66943bd09f00f445c4524f3c6ab18d23e087fbf814d3bb52aedae981725b37946433ad64ab595f89bf3615183ad2fc9ae97d4cd1262111b589a0712634102d663a36bb20afad009b22f0da033639f79c011d5f1bc3a1bceee8026d452b9122dd382bd330f9ad6d70e9bd0e2d4ccd1c6d39a08bcbedb19eed2650db3418684f66500755f847b2b99e87bc02306d0c89ed89cd2f3d252efc3d6ff1c43d29504f7266dc40ba438bc9c8cea016bf9aa5300949e5b94523af3367d2c8b1d6d1c4b3168365ea8de31a3d0f2d66143c3c76c13cb651ff9d7af19a3daa23ccc0f32d42edf3d5f92c4b05c607870199f4ff80fe664763b4d41e3606a764fb94380cdfaff298be13a5c93b1f1427de27564cf640c7b291c5a30685c9e94962d59c305f1ef153bd1a4eac6d79c9feb4def7870203d274a7830ce55f2f529cf072fc761e274287d4b18d8571cca867c1ecf69025aaeaea96fa302baaeef93aa8aa3343ab365f1f0301999d2b9bf4404a3ed836708ddd658e2bf976ad24fdadf72ca3acaa1146f366df45be5115d0587999f826178b152fafd6bf1dd4438db6a000c5df69863792ab502eef4f2aaecca91bfea483e6c0cb7b98b6adf7a880b51274beead4e572912b146ca653f53b708f92bb5f7d6a61b7a3785c3caff8806d81684b14591ca3960965da9498ff285986bf4fd21019d6e8f72926a474db7db548e513b18a2ebb947462e,
0x65f25ff8dda2a66488ab2fec9202d23048aec87bef21098a5386d7feb7e724ba421263aa246ba73cc474c2eb9984feec87b447f7db4d5c66b2583e81195c40d39a7ac5607f56f9f5a8f087256dd4e7dbacbf32d832c724c2a1f95a8f996ed0b24337218f79d7ecba4f72b654cec0965fe9dc1e764dd5910f0bd36811aeb89123076254f69bff26d787d59897ed3fe1edaa419b57d6c67f2c36aaaa1728ae7b6dd8ccf017ee12d886d6f5b03a49bcec0ef06f42ca7936d748759556ab9aa0ca98e1fdc89c6ebd4a2c50b9a2226e47107831805901cf1dcfd48630795b40604634bdf1a039a32750c5757848aacdd6a2ba8067bcb89a10d11c35bf340273457834d12c93edef71f8d801bf209432a0f298507fb76366938112f6530d766a55fcfa81fa218fd510950164190304223780db2e02753ec1da128c45cf407d805e271e4d6b36dfd29025a546a7e36bfd1aefd3407125903d86d074fc15d097e4c9039b2c6fe7893d3a387dbd04d00ac31cfc16ac612f9dfb25e26d5ca57b44e0bef9fe0c50ce899b8fbedfa04385694c9231a591a0fefa51d103950baa98d2cf00005172cac4c7185dbe180b092c4adc522d1d5b9c08b1b9b1d47155d5bfe5830bb85f88a98528ef19b9283178a5ea2e61f73caa098bd7afe8c61ed71394c64b102819a03c34e988d402751d8f0d0b71aa9306549e19e897bae91c33d50870aae78c794c62bc80dc1d0837d47e52b029f8d93fd8a853ec2a3e03f6400596ecccf6a13d06ce1a9ef86a9b6d80b74989b2f45c949c2ec7ef0271c0171e02c230f16309ab065706114335d47e039bb2d332013e83773e6529403d45517b2bc12450bc546cdda3e81d73bfe241a1b78bdc580654fe9e8034fcb5ac0aee17cc2addf64444c37f0748a8ee953d382f9fc50d00b89aa13a71b194aeb1d91949bf13d2fc06ed9e5486b0de35bdbab5cda7b8e36f2aea3b462091842cb7464a01cc2b5bd9c66f2b9c94d58bf994a502726dcb198e69846730f9ed2d8740f57c544ebcfcdb666895e20a990c47afa6bd3afc4bb7c2ac9ae5cc5fbebdf69537b3603fa40dc6f34519035ab00174dd20333673e5101645450fc5d2bb04e40f8116ac23e7cbaa1678f53111a2848298faf2f688d5d9818e189d64e4c09fcd078a5c42771b8a815de9c044eb258e08da6a574de54da34fb6fc1b55368785f4cb91398ad4493db81be2d84f6fd00489b96701ec32a550b8ee6096c585e6152d96f8778937e573188a24567e1e8d6503e59e95eca783c362d627483537e907731c8b1b846c247c6af76b5b6539004402abbeb986ee11005740169c96b8bc28ee20809e7d255816609d1591e5dded3b00b23f76a366ccc4334c1b50ea14d1605ed6be30f396d9f81719ffa642b21847427e00782b91dff800b2c7969cd19d30df6586b066e3b3e984929a83,
0x20f8aaebc3edf2ac0035296e7f7b9f343bfcbb3c4f3d9cafb70ac2bec6ac328a7453f9df1f7c1e434ecb95a02ada1f9eaca2db00be90a9f5e4393c3f84e4e7e97a861f82241e874ba79ee5145bc3cad59214dd47bbaa537335baca9b1fea180d0e77fe9309920fbf93ef7def33b373641d1a84ec9e1cb783f9ff759cfad45a048d25b0522041ac88dac4f451737cd8e207c6df9cb31bcdd856ac65c7631b9cb3938bfb9ef61d497d308a6a3e1005a9286109df97b4dc7d6101fcc5629fef49802ac0e6f85f8beef09aafc6aed89311780d98e444545355d5d2994953d39aff2ad596222ca11ebcfae13887ed12e23a70ff74d331d78f7903e5046612f377dae05e4d928eed3d62a5aa4324eeb97f4acd42da2bab6d240d8edc5564612961f22b8817049868f1f8d4f5b5dde0758f5fe37ea215a1f335ac8dc7aa0ce4eb2005f5689fb2aeee4af4d68436b3374bb27c67b8509c95fea449bcd0b6bc4cb076f4ea0cd20fad96ddf6e9660ac6019a4515dc9dfad6a0db316b227e447943027a27e3ec98bf31bbfb5758e5f0fca4656ad175d5a51b69272ba5c086aebec8d2b6a70e531fd6e5ff3391a2e214238fa617463b7a49151a5b792c1e231b718c11c703c0f007931533028fdc63aca965570e731a99d2d184d876bc3c40483c762298da1e5948156d32460407057c6c5c1d2ed2154f563c884aa9c12946a4a75285c83a8c619e4f77d92209190eeb4be110995c2e4afebf1483d03392f179acbcdf715a3a2fa4ab745a97e152074a4628792fdf069b1c2cae8001d3638729e9b25b10d4d590ccf863ea122e2d778e600205a22b1596fd575c2f32dba0c0d9854397aee1759058c4f6849aec725f5904691d9a1314d00231163f5a0e79318b37d1b959b3e3ffd28ac16f3f00eaa7ae255b9af0c66bde9eb3f873fd35905d53f2c0723775a348f5ac1e81f6473252006a623c79957c4dadd278f824b4a87a691d234ce4f44fce97736abc955761fcc5e015d1b16f69700bfab02f402e5cdfc54b24e7cb929208cac04e3734dac301d3fc2db79c3682cf07ec35a0146e5f8941cee379dabab5cc17309f1ef42005217fc22b3d5cc8f20122e2a1e549dbf22cf2af3a256ab46a4f18f218cd75958d97eda288ece32c1709d881974f000dc9e359f185b0bd3258b2c0c1371dab7db8d8614666aa2657cc41a5426eb08a40ccf7aa99e4e2b1c7ee15117bb0810efc29f5128e6d3841678510fd68bea25af5bda38394554d2bd3ca19bbbc24b7349ab5bdceafe5f6aa037523f341a423e9d2bbb62ee0fd5ab24ce84b5084817a589e6a58fba964410f3f9df742acb8ab5bec05a4663663648255052c9db0caa572b07c64e13cdd1fc9df7c1adb045418ba646af9f650299a6cd0b0deaca9dc8384a857fa7785c70868349b4b7337a740a0729ac6ce0307b55f1689,
0x97d90ae81d96de69c12469056de33413baf73a39b9d49c90a91f86300bb8599d9839e575cc19925b437ba3ef21df511c89f414d1154f1760c4cc7a8654907e20b2c1e6be4e4864e716e54c4c7e82abcc7f098a045b643604965abc1afa0ebf963c29eb110d15f5f32fb87e283d9d5c9c9f18c8eef71c08300e2c678aaccb622fb2caa1fcaeb31035f2981f6ec5b055c330d1740cfd6afa78fb3eee2da186c449754ef6a3abfd99d2c9f3ba048c88e7048cb9dcc74e53ebbf0ba725a52fd3eab826da426446b3b6dda19f94806e185a5946f1e95001c1b8a9b20812f2061d8596e95f597fdbf252b70a34b153d86342a801eabf7522906ce062390e83676be8739de1cb72a2b3450b40d208f1643481e535c48be8de3559e50fbe983a23eaf72e889b3844ffe1b7edf63ff37f32fc9666ef2cf9e2629b5403d084696459a325299838dec9486c7050ab69a4868043169aa1cf084eec4d9d7ba3f7eb32f765777ae09662a394fa557dd0d54955588ea22ac37071462529bdab313136ba8adf4262fefddbf2102380cde6e89fe387486a994bad4d0760b2327b13342593c667b13b1ec7f5c3067a9b443aa7af70f0c123b83a79bfca251e4dfb7a9ade8719556ac709f290595fbeda2313a08460e894e3e36ef8af0d6ea544009002d2921701a569d05878243d913a0261e7cebd9f7b31d84b4ea443105f95c9cee680665bd2d2ca4a2b18a5e79351ed22fca89a42a9f67dc0afdb9fd52829146bb8a001632c896a12e25113e61783884327b465803c355d650a1bef6cca8a5e3943738e0fbaa63ab8ed09094777a4789002a278d91a5ce0472e983d3855e4b4331b3fa39ab2bf886395dede43e670f517c2cb4a9a5eb66704b9389cc3d48fa30c632ad937e44c4b7024c1a7e4ac25b998931364b8bb0ec69ad4b7714eddac49ca1a7a657a334db0662040e4d74432c7d9f0b617487dfda31d2ac51fd7de8aaf6c21c4a9dbe31a7de8b9eb445791d163a83d6d00b04481c5c08c7c533e2c248c8e541b65214962b4eb1912fc89ce6e390c60266eb1d84d1b6c1ff3648d2253516b74c7dd0f498fd975532873c656626e6b652b966a5045a766c253952e395111bd767b35330fcc04f71d2da5bab4ad488cfd471bc7d7044ccf29733b5b542d2a518b57e6a2826c33d576dc6660e096813a328b09913273f82ccc4ab4ca91db959bc28f7af43e59bdb5e5a982a200f821e85cf7e8248c5229aaf941f6e91550c05f7ce4200375dc7728d814cafe71e25462c735ff1c35e8ecafff0ba8291066916f5d1df6997107be308f2d3554c17c735c9373040ced9de92d7a4266e6a6f0b98c03c72bf4d901c8285404bcbdc3d4b6e3135b8d6c97c2003b33ca70f88fcb45b37d6d153fc44b9969468e9dea275c9c77b206302a2b7fb92e693ca3ead1dad03b1b08e54a01a794,
0xd8e8a7572d217d6f310659f4a382457a972212cbc4194a0b1ea53e6866438b088c26f0a26b478bf46c042b24f6b5fb29d32dd32c50222a7c36fd6725fc92280cb384b8143cc319e40df27c5ab3d981b82f02dde9e05af095a1853bd56dd5b826e27bea9c58cfdc349c1945b91f6ed0f9fd51bfa3b3369ce449baf5470a3c6aa022b4bf85ced8cc59f3f6f9c1fb818ffff8cee48e50d194731318a30146d42a192f364225a09711e3d736161224f1a07b1fdf0825da3874b8efdb2e56a3941efda0bf90f4c9de8a24400f2d96bb6a404abd0fd17b0f058877b4a4b497b714fa425719fd32f127c8870e81c7cc78703de6558787de1c40827278f829269dcd5dfd2383b3e45cd3ff9d1a26cbbbc2a02f4da91669405ae273447f71b6ff16316fe2ff1154c63db6ece3e41681086b75bb31dcd4dccdf8e048b7a38729b549a005af048a1a07f0a8e41de9a1fd7073007591929bb0983a459cca2d3a8dcc9551268dc587567738964a002155749c38dee81e25729f93e669e50e00d929d996ed17e820a179a1f7c04a1253d597e831a85b85cd25d4759e1715ded30e71d5b78a52399c12a7c1ee0150c233b7310afa02af8106e44fa7fbb01b79684745718f2583f1c962bbd8b3c0512526ebfd0bb644ee4bd47f9ac6f735f8db2f4852c7867e87602d94c517931eb9be27128e71e8011e844bf7b283d745e5a15fb43a9cd1bea7756f45237daef653d308df4eefe4dab70c03ad53fd96518a47f566bcaacf33689ad4960374e24367f1db0e90d1e0d97df6bbfb7d05f70d352df49484d7b94d4417e0dac41f4df3ab6c0f6431169e8af5c7a95ff9bce01927f8a0eb7c397a0ca849f0be9d2f31c940771f811855f238287ba1812431ab4fd84b16e0f02dce0eb9dfa45bc70a24c125b1eead9130ec91ffe859fe8335a5faa8ed7f76f734889b8a1136caad611791ed4f7908e21b5536c99ea87b9d17114991b4820648dbcd7325d6f540f0284132e1293591dcad4f9ba35f80e8d12b9d2aec595f828598161988c331975d8e9f5de7db974f32d5380eca9fa5e1adffb30b39cb9b80208f4088457ed5da4078c6f9f68c1bde646b671880ba488bed0c47d2c1728174299016733b9e5a6469ee30ff42552ad652de0222ed791e64251895573481cbc4dc546a96f6515e505b0c570528b2b2e612afb2e36e2e876eeb759e6732ed0b611c74933179ad268a2240b550c5ed4a9f98b1849e30e8bd550af0b4876367b194ebf54ab75dffe158ad6a4bcecca6e6bea784521fe431b37c10e21c49163ab8dd066c6542769df0001f99cabf325b673d5184c2c935ebd63e393fe1f642bb6a01006b7cd232656e234d77ec75437c7aaf04c1e5beb73a6e6b7d63d14b354dfc2bbc6549a6af941b0dfb3860cc2668b33b13f02721f312140044c444daf307d575a82ab153bcba,
0x643b61bb84d7e4e5603ba2b6e3634b0c8c3f1733e3b30fb782aece9b74a25e0b590f004baf6c9fb7042fb514186b067f0ed9df0c675b71af964222225bb5b87cce202a37ad7d0ee9702347db36c22bd8b20786e47ea028edecf89dfdd6a651d85443fb56444566e6c47b19ae1f456aba621105742414bdd4bc78c4801d5816876789178da4d7cfa6e69230f84aa6f6d6cb755bcc3be80f309f07635aaeb01a783b07297417876e13362e869ccd24ffe148163dd5ef2da31e7bb0dff43b18085b93f6c1566adaa562f2e1cdf1057802265f8e6c980d47b3e03717c2ecdb5825f097c678f4c92badb7382ba320efa310580125c713c5f9c3c92704f1faf27c43a30e5d31673857e716b6e3b41df55069c2dac48d94f6bbac98da1e6d755d6f683780b9a16a12f078cc557234f339666aaeff206def2145ec45219f6fceeae4cd668503350f39c409bdf01e4b9c30c0a42d723469dc5d8618124a776dd0a80147e87e7a2d6fdc7975cfbc7d628fd1260ccee1a9ee2251702d59cf54aa742e140344cccc764366758a98dc2e1c18df90bd158e61b84d1fdf572617ae8bb733b09edbf69896b6841bffb3437bd78129583765a009149b9f9661b2e23dff6b86e2c2483b8a79712e0110466ced453bfa66cfc1eb350155cbefa793c96d2cad713586768bd49e8f6b0e3f1e6516af80b682427cff797f404a74d9e66e0354b96aaf6b6590f2de379001002c85550f9030d371eb2fb849d90eb9416ff587b4abd6f88fce08844462a49000c6087c8b072a99b314cc22c079ac75597f29b8a91fbefb6705162ae5928af75eeeb983c3f0259b9a26b0597702b79b79bd5fbc7db0379c41a5cb0d3502a8a6b65797e5272a8856322440be32a65939239a1d8ded2007f4237c525c3d727ea4d1215b4748096126d35509be1df670f720eba9a1c2bd20418cf76b31915a64bd21fa16bb0404e53eb971cd20adb30f8906d622d539b929e2e4d8073b83b5e9b56be5b7d321942603ecf552075e4f7d9d5227adc1aa55ddee3699e272a197f4d4a2dd52e829c75b4b8d7d930d4868807d15722c17982f5a02083a123c9469dda30d2f613f3978433b075b80d3f6f370607ce9b06440b1d3d58fff9f843f3ea79f40a0fe84e8acb503d8da31e193e8e73300001bce7b4c34ea4ac93fd57cf1013e9844966a44e1b177cd5c6d911ac9bab85e44a9b679eef53b585de40e01b3db454a6d7cf088fdb9c1cc11b172eccae4f1a5d35ca95bc39f4c294e43b4a179c7120dfb16f68d64e602b655c8c11e5e80a12fdf74b62653eef17beaf4b9de6d00175be86a665873d3e32d4f50745b73e43802b848e9eaa9bfeef03a8a1bd38e48c8dd0df18666bde38b05cac10991d1d31c8f95d21ce1702095ccdabb880d3589caa9218e4523924a3f3e1c5e4fd04762a410436380472306f59d6c,
0x351eeb18e5509029410ba7ab0bccff3153744d4ca4ddc7dccfea3e6cee897ad62d59431c8005a8c87a97523ab9948000000f037aa1d19a211195e0f340d4d0aef407e71aa7527b1c97c1bc5778e36ec8cf23138587c7cc479aabacc4afbfa36ba150a28fe30d4f82b7fd4a5cb366e99c6af0a79ead9ba86588afa480cce54ebc9468d7afd0f7518f23d6cd42516e49f799d55d263d1a83186f02e1ba34e441b2c6db25ae977ddd32e82c12ba73dc7f4b5a28629b42d301a230a5e691526d3c5b0234d1a77e458850e52a414c32cdfd682cc8784598065fd58dd2afe16791375b5fd895faed441e4fb9dc3e5a788cc5b0330fef8c585e39c809326a103e5604758054d5c2e041d30cbd1a0d557cb8ac7d64ce11c76c4677669ae504d835e32077fae5b972f5e873577968a9827fb9bcf8373d6e7099c65c5b6ea61f387ccbb1663e510c7aae9b85641976b7832fd88daf5367466ea9f482f8e9cf4438901162ef2902250cf5766b7903f9db1725ed3403a317f7986c5cc952af8a2e4e33d8df2c71069f411b10502a4032dbd950bc29a2c2872a17790180585f8adf7deb2809d7a52076de9aa86f8e5b90a8530fdff79404d4d922d4ab47cb5063929292e8d5b5b1cf9afd3fd30844a46360f2eea100e7ea6df8a958391be6deead7626e938338afbb21e6dcff00a51d24065fac430fdfbf749f8065fca9f0e451feb9950abb053c45c4443343a086ba023c691a16910e83509c7404bcfbe9e07dc2c82b95bf9d2c58b73aea4db46bb44615f2676ad2b600c2a1aa1bf1215f695057bed7dc6edce91c9de975ca28537b5e2290f0af3d41762c2ae158aab503d5cc8b05172784952573adf362facc87b13f4423399230f420fa6b970621dcc052166e8f08c4a050352c21ba3adf6e3eaf455922c27223f3e2a165645d2187f846401c9fae216935976c270f282bd5fcfe771d34fa354acfbdd4b82e3029b462a30fa565c2ae02196bc7c97719ffcfb2fe598ece44c6e571e364ed771420ae26414b971b57997f84ec60cc3285b7d365208ea00e37aa86ccdea7132358734e538fc09fe73ccc7bb2a94bd1ee14682dc498e552a4e6dbfab1e19983d22a67f283522f3ea85da341c0c2e186fff7c72fdc183cd3eee52edf27dff3d3ca0835f66291d17baa3c6b0b80ee8ee09fb259d8ae538d0007b569148f8a25ae6d0fe541108a3526893f9015005689b6e644a1c12c1d276d0ca0b9710a4d371a9f5fb530f1f557c5b423bd05b555c196b1d0a4f584fc1c33678ca08fcff0302dbde7f4659ec6b51c8710e56b0ca3336d55683c4056de0b25d3ee6b002b7a9f6ebb80c6259a1ae2399656e1efe22e2ab2edbc7f81fd2c2f6802fd000b0434c2f2f0f580c7f8d04a72039aef27972429c56c98c7b2e14ae42112131906857d8c667708718b4f860873c375607add,
0x82462e98e73524eadfb56fe143ffbd9b11ca4c110f979e732af694508c36f14d65422a6259725ffb39792707031748db0d29fd6327c8b7a203e5dd6ed60477ae08e2d244719bee0db3dc1d863d43bb81c681bac8b69f32f179ca6518fbe735c65f790336ee01bcf26922a6c5929c38ea1977604931663c0cf85ac7a2eb387d642e4c53399e2e150320b4e2afbfaf2b67c12c155c40f1c06138ae5acfc2a3dd80b573460e5933fb0de9dc37d2de4ae478d49a1976b9b6266eecd10125b591b05a769e9f36e2520c4a026c286cefa37b30c5ebba14ef11adc2f744095e3627b871a501a475ec11c0e8c5a0571d899af9c3c10416cd51a09cd712bd3995f5ee67185767018c1c767602ada5837deaa8bee84a26526dc3530ea0c90e9c854c927d3ddb59c636262bd91f9954f80cd89c96b5a37e60c9755e21ad3732685f645f82cfdcac693331f58ba5427347744f31d5f32e194eecad57c5749886b1a12269f8eda4b06d9068ba4bec0f48d6d24d63bf460f8519db1256840ffc843a976c1fab07d42e600bdda3aa50233c46045af3fd0483e335b1efc7fe207ee891270e5e8d45a1d222d56cd13eeed49a960e43ab6bf30d6cddcbfc6a32c342a166ab3c42f9928149c28bde0c4f8f342e88279eb53c296a54f4174f5f25daf4d9311ab593ded5c6c8b216d8f4889003b0a52fcdefa7afca8778c3a6a3b16e15ef28b8a6b156ea15dc315d6b8da97933b1f1c99e2339a81425026054560dc09ad26998d8210f900c0f2a96cbfbbf8ba7b1df969e6d53059f68504be8fbe66eddc323c05e9b91f7cec7c268f76f8e3f5bc1821c3e9a2f02a29273de4834939691fa6efe5baa73955f3b633461c86be034a31ecc21cc19b7b05b55f8b335fe0c48255b5156efc5b6a574e6e2ef4e96b3d150a02e254363615e2d068df7a9a3dcb3d8213eb0e84945f6735a82d553a9fa9b2f4b7de77e38f14bbd5fa83b4fe297c0ce8cfc6dacc99ba6b12c64fb6c6f0ab6303e3aceece2f362f161cc2ef8d82792edd29a60264ff87def7fd32078781eb272cd57029e6e0b52311e7236ac2e850c00d704c8428c1198af366c01e75e3360a2bf4622990e062087dcb4393dddefd424540e4cee4daaf92bdf09638a25b0f8fbd7ad778253126fc8a5d92d84ca5dba746c6559ca9b5f20626436c72f3dc93aba1ec62169b49179ab9c2df1e34a5f093f7963dc7cc6b29415f08a89326045af4ab1c6b698025dc7f74a5df2cd7a94c8eb0fcee75f8102303357358061d35b6d48acd47e40f1373d75ab51a9d80d55c5f49d6298d198e0a9ae8bf069e4aff99df8a79d8fa0bb875fe9937d539df365a5330c4bb1129cba425e5ec0a3571313ac7f035c4a208b191cf6a4e3b19cf8d912d29f4f184645a863458576d23bdeb35b17e12078b972636bc18948b9abfa9dd9568dd21aed7943,
0x3d78f14000086953772ac4eb74aebf3cb5279b7fc43b8e50dfb69ef3fb49ea68e9adc27bc1c17d7d53567e488ed4503d27c4568b87ab12101a11f66cf01e37de33e00b610e5c937668150765eb0a50f5b88c106e03bcb0d492e7175fa651cee4ea4566bbca175c7b8c310baac0b492d2c528b45850275651986e9bcf8f1023e8ba1e8399f7fc159f92a539444df7b2beab36d5b29145bf58f349d601a534a0049fe330532e82bb716837e6a7935119c6d6bb97d3118892d634344aac7145b2f2ece55b6df11e6def813b2a644e2973d2ea6a54c72f319da1eca0c293cb5737b45a6650f18a3c3b3fbe0a42727f6e075fa4426c4f3c69fcf249ef231431d5e4f0181bd6dee5e27dd635c4695907b2d7a82b409872e7df663c36214715cae4ee05ca171c29a1e0f274c24db5be27f8d43ff58cc9b84639b6f113aa8c3f800202172162e7a9cc31ad4c46d0768509be45549c4350745de1b24797185f506b4de3f01767a45e6ddd1b145458df26c532ea64f70571ac5e31c569b271e6bda343c43befdd9340a20bec11a94ebe9db169fc4e917ef56117c8de37f478937139f5846ae4f9fe17dadd90d6522efbddd8082695a32615cbd9dbb24645f61e5544e4d6f53e4480149899dcbd695c614b0728f771ca9e4d9d4bc0169f66bd6cb1724caaca100f22eb5ccbc2b83c4f6523f649866e666330f915e8b2d6b0b354899b854b9098c1852b0f8efadc473b6b4f9fc84b8cb3f3fd75caf7ddfe28ebd99ed0ac6e5878a06f0936a053b7c178f01a777da334184c3bcb3cecb6194bfddc2d321caddee94d10e620d2f5de54613fc3560578a8c96a70a44489857b7e4f6c4e7f15caa37a1ab1b87d6eb8d643141417aa699d86c148c4fc74744765404f46c40bf043132735caed0b316beffc405a1c57e0f9a5043d9be3d6d6dc1a580]
private def bytes : Array Nat :=
  (dat.flatMap fun w => (List.range 1024).map fun i => (w >>> (8 * i)) &&& 255).toArray
private def norm : Nat × Nat × Nat → Nat × Nat × Nat
  | (c, r, i) => if r < 16777216 then (c * 256 + bytes.getD i 0, r * 256, i + 1) else (c, r, i)
private def dbit (s : Nat × Nat × Nat) (q : Nat) : Bool × Nat × (Nat × Nat × Nat) :=
  let k := (s.2.1 >>> 12) * q
  if s.1 < k then (false, q + ((4096 - q) >>> 4), norm (norm (s.1, k, s.2.2)))
  else (true, q - (q >>> 4), norm (norm (s.1 - k, s.2.1 - k, s.2.2)))
private def lemmas : Array Cl := Id.run do
  let mut s : Nat × Nat × Nat := ((List.range 4).foldl (fun c i => c * 256 + bytes.getD i 0) 0, 4294967296, 4)
  let mut P := Array.replicate 762 2048
  let mut S := Array.replicate 2286 2048
  let mut lp := 0
  let mut ln := 0
  let mut out := #[]
  for _ in [0:8929] do
    let mut p := 0
    let mut n := 0
    for v in [0:762] do
      let (b, q, s1) := dbit s P[v]!
      s := s1
      P := P.set! v q
      if b then
        let j := 3 * v + (if lp.testBit v then 1 else 0) + (if ln.testBit v then 2 else 0)
        let (b2, q2, s2) := dbit s S[j]!
        s := s2
        S := S.set! j q2
        if b2 then p := p ||| (1 <<< v) else n := n ||| (1 <<< v)
    let m := p ||| n
    lp := (lp ^^^ (lp &&& m)) ||| p
    ln := (ln ^^^ (ln &&& m)) ||| n
    out := out.push (p, n)
  return out
-- Unit propagation from the negation of a lemma; returns the conflict clause and the trail.
private def up (db : Array Cl) (occ : Array (Array Nat)) (units : Array Nat) (lp ln : Nat) :
    Option (Nat × Array (Nat × Nat)) := Id.run do
  let mut tv := ln
  let mut fv := lp
  let mut tr : Array (Nat × Nat) := #[]
  let mut q : Array Nat := ((List.range 762).filter fun v => (lp ||| ln).testBit v).toArray
  let mut cur := units
  for _ in [0:100000] do
    for i in cur do
      let (p, n) := db[i]!
      if (p &&& tv) == 0 && (n &&& fv) == 0 then
        let u := (p ||| n) ^^^ ((p ||| n) &&& (tv ||| fv))
        if u == 0 then return some (i, tr)
        if (u &&& (u - 1)) == 0 then
          if (p &&& u) == 0 then fv := fv ||| u else tv := tv ||| u
          tr := tr.push (Nat.log2 u, i)
          q := q.push (Nat.log2 u)
    match q.back? with
    | none => return none
    | some v =>
      q := q.pop
      cur := occ[2 * v + (if tv.testBit v then 1 else 0)]!
  return none
private def addOcc (occ : Array (Array Nat)) (i : Nat) (c : Cl) : Array (Array Nat) := Id.run do
  let mut o := occ
  for v in [0:762] do
    if c.1.testBit v then o := o.modify (2 * v) (·.push i)
    if c.2.testBit v then o := o.modify (2 * v + 1) (·.push i)
  return o
private def isUnit (c : Cl) : Bool := let m := c.1 ||| c.2; m != 0 && (m &&& (m - 1)) == 0
-- Untrusted: rebuild the resolution chains by conflict analysis, as tokens for the checker above.
private def ana (db : Array Cl) (ci : Nat) (tr : Array (Nat × Nat)) : Cl × Array Nat := Id.run do
  let mut acc := db[ci]!
  let mut ts := #[ci + 1]
  for (w, r) in tr.reverse do
    if (acc.1 ||| acc.2).testBit w then
      acc := (OMA.R45.resStep acc db[r]!).getD (0, 0)
      ts := ts.push (r + 1)
  return (acc, ts)
private def trace : Array Cl × Array Nat := Id.run do
  let mut db := (OMA.R45.filterMask 0x1bf200000000000000000000000000000000c892000000000000baa20000000000000000000000000000000000000000191b000b000b000000000001000000010000000000000000000000000000000000000000a8a2d91200000062000002e200000000000000000000000000000000000b191b000b191b000b000b000a007b02e2abf2cae203521af202e2dbf20000fff2dbf21af2d9fa1bf2def2fbe2000002faaae21aa202f2dae202fa00001492bbfb1bfb1afbdbfbdbe3dee31b6b1dd3abf21bf2daf202fadae2dbf2dbf200001bf2fbf2dbf2dbf2dbf2dbf2dbf21dff005a02fa1afa02fa005202e200001913fbfb1bfbdbfbfbfbdbfbdbfb1b7b7feefffe04800000590020007d010006b977008005000000000ff0dd3500de9d7f00ffffdffffffff3fffffffbffdf7f00ffff53bdfff0200fffff9bdeffff004819f667ffb00040004000000fff5ff76ef7eff000eff155fd530fdf5dbaeffffff0007e18e86d4addfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff3b7fffffffffff000fffffffffff000fffffffffff00013dadd6947fff8037b5ffff6be7f9fffffffefffbff80d86c3939dff6040a540abefe30807effedffffffee07e1bf7d73d1efe7b74fdff77febb57feffff7f7fffffffffffffffffffffff6fe4072a71e7987c0006ace600007f7fec7ffff9e79ffffecefff79e79ff3840840911400004f728440001ffdbf9dd3ffdfa05f7fbdfffbff7ffffffffffffffffffffffffff41fefffffffffffffffdff7bdf8fffff baseF ++ cube2).toArray
  let mut occ : Array (Array Nat) := Array.replicate 1524 #[]
  let mut units := #[]
  for i in [0:db.size] do
    occ := addOcc occ i db[i]!
    if isUnit db[i]! then units := units.push i
  let mut toks := #[]
  for (lp, ln) in lemmas do
    toks := toks.push (db.size + 1)
    match up db occ units lp ln with
    | none => toks := toks.push 0
    | some (c1, t1) =>
      let (acc, ts) := ana db c1 t1
      toks := (toks ++ ts).push 0
      occ := addOcc occ db.size acc
      if isUnit acc then units := units.push db.size
      db := db.push acc
  return (db, toks)
private def remap (nBase : Nat) (outIdx : Array Nat) (toks : Array Nat) : Array Nat × Array Nat × Nat := Id.run do
  let N := nBase + 20000
  let mut last : Array Nat := Array.replicate N 0
  let mut ph := 0
  let mut k := 0
  for t in toks do
    if ph == 0 then
      ph := 1
      k := k + 1
    else if t == 0 then ph := 0
    else last := last.set! (t - 1) k
  for i in outIdx do last := last.set! i (k + 1)
  let mut slot : Array Nat := Array.replicate N 0
  let mut free : Array Nat := #[]
  for i in [0:nBase] do
    slot := slot.set! i i
    if last[i]! == 0 then free := free.push i
  let mut nxt := nBase
  let mut out : Array Nat := #[]
  let mut refs : Array Nat := #[]
  let mut dst := 0
  ph := 0
  k := 0
  for t in toks do
    if ph == 0 then
      ph := 1
      k := k + 1
      dst := t - 1
      refs := #[]
    else if t != 0 then refs := refs.push (t - 1)
    else
      ph := 0
      for r in refs do
        if last[r]! == k then
          free := free.push slot[r]!
          last := last.set! r 0
      let s := match free.back? with
        | some s => s
        | none => nxt
      if free.size > 0 then free := free.pop else nxt := nxt + 1
      slot := slot.set! dst s
      if last[dst]! == 0 then free := free.push s
      out := out.push (s + 1)
      for r in refs do out := out.push (slot[r]! + 1)
      out := out.push 0
  return (out, slot, nxt)
-- Untrusted: cut the steps into segments, each checked by its own kernel call, with the slot contents between.
private def pack (ts : Array Nat) : List Nat :=
  (List.range ((ts.size + 255) / 256)).map fun i => (List.range 256).foldr (fun j z => (z <<< 12) ||| ts.getD (256 * i + j) 0) 0
private def build (db : Array Cl) (toks : Array Nat) (nS nseg : Nat) : Array (Nat × List Nat × List Cl) := Id.run do
  let total := (toks.toList.filter (· == 0)).length
  let mut arr : Array Cl := Array.replicate nS db[0]!
  for i in [0:2451] do arr := arr.set! i db[i]!
  let mut out := #[]
  let mut cur : Array Nat := #[]
  let mut k := 0
  let mut cnt := 0
  let mut ph := 0
  for t in toks do
    cur := cur.push t
    if ph == 0 then
      ph := 1
      arr := arr.set! (t - 1) db[2451 + k]!
    else if t == 0 then
      ph := 0
      k := k + 1
      cnt := cnt + 1
      if k == (out.size + 1) * total / nseg then
        out := out.push (cnt, pack cur, arr.toList)
        cur := #[]
        cnt := 0
  return out
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def res := eval% (fun t : Array Cl × Array Nat =>
  let r := remap 2451 #[] t.2
  (build t.1 r.1 r.2.2 4, r.2.2)) trace
private def nS : Nat := eval% res.2
private def S0 : Nat := eval% res.1[0]!.1
set_option maxRecDepth 100000 in
private def C0 : List Nat := eval% res.1[0]!.2.1
set_option maxRecDepth 100000 in
private def B0 : List Cl := eval% res.1[0]!.2.2
private def S1 : Nat := eval% res.1[1]!.1
set_option maxRecDepth 100000 in
private def C1 : List Nat := eval% res.1[1]!.2.1
set_option maxRecDepth 100000 in
private def B1 : List Cl := eval% res.1[1]!.2.2
private def S2 : Nat := eval% res.1[2]!.1
set_option maxRecDepth 100000 in
private def C2 : List Nat := eval% res.1[2]!.2.1
set_option maxRecDepth 100000 in
private def B2 : List Cl := eval% res.1[2]!.2.2
private def S3 : Nat := eval% res.1[3]!.1
set_option maxRecDepth 100000 in
private def C3 : List Nat := eval% res.1[3]!.2.1
set_option maxRecDepth 2000000 in
private theorem g0 : OMA.R45.checkSeg 12 12 4095 255 S0 200 0x1bf200000000000000000000000000000000c892000000000000baa20000000000000000000000000000000000000000191b000b000b000000000001000000010000000000000000000000000000000000000000a8a2d91200000062000002e200000000000000000000000000000000000b191b000b191b000b000b000a007b02e2abf2cae203521af202e2dbf20000fff2dbf21af2d9fa1bf2def2fbe2000002faaae21aa202f2dae202fa00001492bbfb1bfb1afbdbfbdbe3dee31b6b1dd3abf21bf2daf202fadae2dbf2dbf200001bf2fbf2dbf2dbf2dbf2dbf2dbf21dff005a02fa1afa02fa005202e200001913fbfb1bfbdbfbfbfbdbfbdbfb1b7b7feefffe04800000590020007d010006b977008005000000000ff0dd3500de9d7f00ffffdffffffff3fffffffbffdf7f00ffff53bdfff0200fffff9bdeffff004819f667ffb00040004000000fff5ff76ef7eff000eff155fd530fdf5dbaeffffff0007e18e86d4addfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff3b7fffffffffff000fffffffffff000fffffffffff00013dadd6947fff8037b5ffff6be7f9fffffffefffbff80d86c3939dff6040a540abefe30807effedffffffee07e1bf7d73d1efe7b74fdff77febb57feffff7f7fffffffffffffffffffffff6fe4072a71e7987c0006ace600007f7fec7ffff9e79ffffecefff79e79ff3840840911400004f728440001ffdbf9dd3ffdfa05f7fbdfffbff7ffffffffffffffffffffffffff41fefffffffffffffffdff7bdf8fffff baseF cube2 B0 (List.range nS) C0 = true := by
  decide +kernel
set_option maxRecDepth 2000000 in
private theorem g1 : OMA.R45.checkSeg 12 12 4095 255 S1 200 0 baseF B0 B1 (List.range nS) C1 = true := by
  decide +kernel
set_option maxRecDepth 2000000 in
private theorem g2 : OMA.R45.checkSeg 12 12 4095 255 S2 200 0 baseF B1 B2 (List.range nS) C2 = true := by
  decide +kernel
set_option maxRecDepth 2000000 in
private theorem g3 : OMA.R45.checkFin 12 12 4095 255 S3 200 0 baseF B2 C3 = true := by
  decide +kernel
private theorem done : H2 := fun a hF hL =>
  OMA.R45.fin_sound _ _ _ _ _ _ _ _ _ _ g3 a hF (OMA.R45.seg_sound _ _ _ _ _ _ _ _ _ _ _ _ g2 a hF (OMA.R45.seg_sound _ _ _ _ _ _ _ _ _ _ _ _ g1 a hF (OMA.R45.seg_sound _ _ _ _ _ _ _ _ _ _ _ _ g0 a hF hL)))
end OMA.R_RamseyNumbers_ramsey_number_four_five_R2_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R2_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1.H2 := OMA.R_RamseyNumbers_ramsey_number_four_five_R2_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1.done
