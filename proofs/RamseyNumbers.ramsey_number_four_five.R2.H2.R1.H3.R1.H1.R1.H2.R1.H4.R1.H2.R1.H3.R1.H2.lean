import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R2_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1

-- Resolution verifier adapted from the accepted proof of
-- RamseyNumbers.ramsey_number_four_five.R2.H2.R1.H3.R1.H1.R1.H2.R1.H4.R1.H2.R1.H2.
namespace OMA.RamseyCubeBlocks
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
def replay (bits mask perChunkM1 : Nat) (tree : BTree (Nat × Nat))
    (stream : BitStream) (steps chainFuel : Nat) : Option (BTree (Nat × Nat)) :=
  match steps with
  | 0 => some tree
  | n + 1 => do
      let (dest + 1, stream) ← stream.next bits mask perChunkM1 | none
      let (first + 1, stream) ← stream.next bits mask perChunkM1 | none
      let (clause, stream) ← runChain bits mask perChunkM1 tree stream (tree.get first) chainFuel
      replay bits mask perChunkM1 (tree.set dest clause) stream n chainFuel

theorem replay_sound {a : Nat → Bool} {bits mask perChunkM1 : Nat} :
    ∀ steps tree stream fuel result, tree.All (validCl a) →
      replay bits mask perChunkM1 tree stream steps fuel = some result → result.All (validCl a)
  | 0, _, _, _, _, hin, h => by
      simp only [replay, Option.some.injEq] at h
      exact h ▸ hin
  | n + 1, tree, stream, fuel, result, hin, h => by
      cases hd : stream.next bits mask perChunkM1 with
      | none => simp [replay, hd] at h
      | some d =>
        rcases d with ⟨dest, stream₁⟩
        cases dest with
        | zero => simp [replay, hd] at h
        | succ dest =>
          cases hf : stream₁.next bits mask perChunkM1 with
          | none => simp [replay, hd, hf] at h
          | some f =>
            rcases f with ⟨first, stream₂⟩
            cases first with
            | zero => simp [replay, hd, hf] at h
            | succ first =>
              cases hc : runChain bits mask perChunkM1 tree stream₂ (tree.get first) fuel with
              | none => simp [replay, hd, hf, hc] at h
              | some x =>
                rcases x with ⟨clause, stream₃⟩
                have hcl := runChain_sound hin fuel stream₂ (tree.get first) clause stream₃
                  (tree.get_all hin first) hc
                exact replay_sound n _ _ fuel result (tree.set_all hin dest clause hcl)
                  (by simpa [replay, hd, hf, hc] using h)

def blockCheck (depth bits mask perChunkM1 steps fuel baseMask importMask : Nat)
    (F units known : List (Nat × Nat)) (exports : List (Nat × (Nat × Nat))) (chunks : List Nat) : Bool :=
  match loadTree depth (filterMask baseMask F ++ (units ++ filterMask importMask known)) with
  | none => false
  | some tree =>
    match replay bits mask perChunkM1 tree (.mk 0 0 chunks) steps fuel with
    | none => false
    | some result => exports.all fun e => decide (result.get e.1 = e.2)

theorem block_sound {a : Nat → Bool} {depth bits mask perChunkM1 steps fuel baseMask importMask : Nat}
    {F units known : List (Nat × Nat)} {exports : List (Nat × (Nat × Nat))} {chunks : List Nat}
    (hF : ∀ cl ∈ F, validCl a cl) (hU : ∀ cl ∈ units, validCl a cl) (hK : ∀ cl ∈ known, validCl a cl)
    (h : blockCheck depth bits mask perChunkM1 steps fuel baseMask importMask F units known exports chunks = true) :
    ∀ cl ∈ exports.map Prod.snd, validCl a cl := by
  have hstart : ∀ cl ∈ filterMask baseMask F ++ (units ++ filterMask importMask known), validCl a cl := by
    intro cl hc
    simp only [List.mem_append] at hc
    rcases hc with hf | hu | hk
    · exact hF cl (mem_filterMask hf)
    · exact hU cl hu
    · exact hK cl (mem_filterMask hk)
  cases hl : loadTree depth (filterMask baseMask F ++ (units ++ filterMask importMask known)) with
  | none => simp only [blockCheck, hl, Bool.false_eq_true] at h
  | some tree =>
    cases hr : replay bits mask perChunkM1 tree (.mk 0 0 chunks) steps fuel with
    | none => simp only [blockCheck, hl, hr, Bool.false_eq_true] at h
    | some result =>
      have hall := replay_sound steps tree (.mk 0 0 chunks) fuel result (loadTree_all hstart hl) hr
      have hout : exports.all (fun e => decide (result.get e.1 = e.2)) = true := by
        simpa only [blockCheck, hl, hr] using h
      intro cl hc
      obtain ⟨⟨slot, pair⟩, hmem, rfl⟩ := List.mem_map.mp hc
      have heq : result.get slot = pair := of_decide_eq_true (List.all_eq_true.mp hout _ hmem)
      rw [← heq]
      exact result.get_all hall slot

theorem append_valid {a : Nat → Bool} {A B : List (Nat × Nat)}
    (hA : ∀ cl ∈ A, validCl a cl) (hB : ∀ cl ∈ B, validCl a cl) :
    ∀ cl ∈ A ++ B, validCl a cl := by
  intro cl h
  exact (List.mem_append.mp h).elim (hA cl) (hB cl)


private def stream0_0 : List Nat := [
  0x150fe801f488460185f511857edfbaa8c05b6d6020811b7c150698f5800000c04ee6df20adb015885a409d454cee8000300d633b9000280a5e4edc00c77b5c6fb6080213642236affee2a301406b8a211705d8022d7d04710caf121f5bf85f60c100455f58afa16efc6ebb80031d080213642236803edea6033b81e45c884ac3614c74028ee000c771bedbb5d3f500802136403012a6032008b443228db2be21175f46284803965564090a751533b80031ded71bed9f3c1c223680301005b8a211705d803158b5f411caf121f517f1e0af05a1b0304594edc00c74ac3614bb880056dec03c2da1b1e00314ed31db8b1ec74002b4ae36e2dc5400c6fb6c1739c1f3b7cf39003b6bf332bf7337ff1c0031cedb1bc771d0031bedb1cc7000edbb5d5f57003b6c6f1b003b6ed6e8ba000c57b4c5316c5800c53b4c5715003b4c5314,
  0x2198e888b0eec00b7d662188015203eec00064095f6a3003b9a7c0bd454cee800180830540800008ee3b8003b5c6fb617c621bdf411048a91f658edd04813c3d836130c2170e7caa40031bedbb5d3f500802108960dff82e0003013b8ee8151bdf511d67b686e126045a0590395b65c2a065b65582e1b800c76e808021364030129d068860540c036d65e828b91d4b9815002e80817fa7ae40a029b99cf05400c769a74cb03622206800c6fb67cc200877fe0b800134fd402200fb8803ba7d06118bb9659f5038575a7ba000070075152fb8003b5c6fb60802108b7fe0b8000c0412444121f859563b768417c6f048130305b7db74ee86d21adea782c0a5edee800a69f205b7265373ee800ed71bedb7fe0b80bfc5d7d049110487d6fe5945f1befabf1bb0ac2d7b6000031dc6fb6ed74fd41f3080213642236bb88b1ff10c44,
  0x7502957400ba31bedbb57cf070802108b4fd43b8a937cdfb7dd535300ae4b9a007d7525784357409ee996627031bf057455d000671a18a1bdd175029ee800c6fb600806d49f419868a7752003b50080501844122dda10671a05b583bb1fc1103d5c56c2c0a5d5d4800c6fb600a007d75218200003b5c6fb611c49579f40186119a9d80000c6fb6ed4027d45f189f4110485815d0258a6646f02a860ac2d7b752003b50084412006a105beec0b045995800057d625b413eec00ed71bedae8d3f507cf0708021dfc22ee160e0b80eef54578477d46fd4c02b92a4b99d174c29c15d4c0c8621196a9000d4752d4f53003b5c6fb608b7fe0b80d3f50ee15e11df518200a92a4003b5c6fb6ba31dd3f507cc20084d908b7f58382e03b800c041b8087d44611c4915d687d00e56c290afba18489a8d56eec0cb597a0bee42b00bb99d5,
  0x7d00236c6117596c0f057c1e4198870ba2d61291e0813027805900800020d3f50ee062222a5745d30a705753032199657800ba31bedb4fd41f3c1c200875b08bb85784e13f5f7d75d80354d4c02b92e6a958158bba7d0661a1d165b05c0e00003b5a9444122dd577baee800c6fb6ed5f517c627d044122a4588002106020dd474429a9400ed6a5604431b1830295f58418611621b45080d810031bedb1ddf0d9088da7d77ddf808800151be218b48a80000c6fb6ed74fd41f3c1c2008422ee1f500c04df37ddf80817c627d044122a4d46000340ec0d4c62b050a06f7b5b70b6000015b650290ad4ca181b80000575996280a1be860ac2d7b6a40000902d7057400ed71bedb4fd40200877c08bb8a937edf754d4c02574471255e7d00619868a755e002e8c6fb60834fd437ca937edf754d4ee4b982108bb8801f55748420dd1,
  0xd4a9e7b43e1b800ed71d124ae1be2dc54902450e78a3b428ea80352003b63052983d82003b6930c33120c93d3a8000092a4b930a693000c74ac2b8bf2f8bd9281d0031bed9ae6c02eccb1ca67331bc3b7d9edc3f0e60c00c76e8c6fb6ed74fd41f3c1c20087583677f088daee20012f5a7d359d535300ae4b995e7d44611c4f07583614661a1d3edc8275185003b6c74ac88782e01680240b60879889852c185000021845d610667c29d0ac06a7d6802d83001845a00902d826100000806a74870200b04576610006098f6181302000ed6e8c771bed9f3c1c20084d9dfcdad3f5008bb88004a12df4d635ad6754d4c022b2e4b995e7d44713eda0201d1986874596c170307400ed71dc6fb60802136422369f47d4477cc4fb6a21e0b805a1670240b6087b6101d5582eb59cf0502a0ad836d9e7200597f01d0031dc6fb67cf07,
  0xba326c51441e448bd0b60c00c771bedbb5d3f507cf07080213658500c04d6359d6b7cdf77e1886017df4124441206ed45839d44e409518041c520280a5b87b03e408005b57004a010031d08021366dd9d4db40a2d1be01ef14c0341b65502000280fdb8ef0005b6860303f5220100230251028ca032150200020084030134fd43510154b093520a42ac154c78b030306f5b411655830015b7b00d03d4ca183ed4800ed71dc6fb600c041886017c4911048b768416c012b15d6670c0296da197003013beb3160c4e1b8245467ea641d0ed8256dec0fb0ec3e0180c7a21ade7f29ed486e003b500c0418860122dda105b004491115d17d9902a865c16d0330cbeb3160c4e1b9516283f1bd53a783b2195ba68161b800c77b5c6fb6c1c031886017c49110012b0041215d6640a5b57003013016db2148681197b79fcc0f0507582,
  0x57a9d750dc21a2281000ed71bedae8d3f507cc200858500c04efdf511c4915c4f7d202006e4812e6015305a1b40382a56e02003514c1b45302a0355b80800ed7b6c76e8080213640301358d675adf37ddf84611c4915c4fb90acb99306d02a56dcf7440d21edf88dd238a2642d0280a04202dd8f91481000080214c18340902000280a5cf4c0006d02a56dd203438b7db120854b6d020031d0802136424371b38882a2095b73c0d0a2df60c00ed71bc77b67cc20084d96140301358d675adf37ddf9027d44611c4915c4f7d061177b7b77b9a76766d2dfa1487014ae0a95b7900e03d8fa7d9304c2704afa531762b01d60c82a1edb3723342d13ef7bfbf6fc780a5309264a220efc0092a4b2953093ca5001ffefa4a92ca54c24fefc00ed8c130a0def800ed8c33be0bef400150596c6870be87003b5c744715c4fb7697810db,
  0x3092884bba000a329581003b66c7be28e4a92cc73d20dee800ed8c33120b93ca328c00c76e8c6fb6ed74fd41f3c1c2008585eff54d4c0100ae42b2e65853053ea5579f41244812e0458275ee84e605850006c205ce8100008420a955e09151a5c061a20457800ed71bed9f3004024c1f511c4915c4f7d1b40a9d119887748386c4546196853c0953c000140656d5603c176196b04d860031bedbb57cc2008585eff4fd4354d4c01009841886017df4124441204b57560666755458a0284e0906f57fbb584180585265ec71b561003b5c6fb67cc017d44611c4915c4f7d061177b7611b41982a7c1840034fd402000fbfdf7514c14c0300d5ebbf002e8c6fb6ed71d7cf07080d900c04df37ddfbbf80801b90acb9aa54c2047d04911048574151be21628aedf400ed820df37ddfbbf80aa5055d10902aa64150031d0802136488,
  0x3b5c771bed9f37d457125f419ae3338dc279f720a3342e9426400c77b5c6fb67d5f315c497d06621cdcbf6fc758f88d2338bc8241dfc27800ed7b6c6df31245742ceb6049e3e26030cc42d24e3e000c5b17b8ee3003b630928848a6003b69324a92c99298f88f213450f8003b5c6fb6118497d9f7efa87320ca82d393d64f6e513a5000eda0e83536a1c00ed7b6c6f1d7cf07010ad005f5118471245713df41845dee6dd00e9d198879dadfa1c82b699636c0ec0e325db05041e4ab82e451b19110742e2f9d800ed7b6c6df361403010017d44611c4915c4f7d061ee6dda74666d2859d805a51ddb6c3b7915ba1c0e04176a1c00ed7b6c6f1d7cd85010ad7d45713c497d061174666d3b99d8dc8cd0b44fbaa50350edeba5000c6fb5c77b6010ad004ac7d44611c497d061174662b81d3700e03d7664d8fbebbabf6fc75981,
  0x764420bdaf79000ed714ed04611c490f6e346c3f6cc423d4fbb79b9b4f5448ecdb3400ed71d11d5e28eda910db26400ed71bedb1d7cd8500c042b4012b1f5118471245713df41845dee69d198879f0fd0ac2ddfc223695b039765a00a0141de019363fa729b82e9ba5b8e2ce8fa02ccb6e863c24a76c543f28edfa269420a333f400ed71bed84611c4915c6621c0e5d84f5a2da6fca37de9420a339d800ed7b6c6c04005857d4497d06117403a746621e7c9d83f0e9513f4fd001de79deb0be7c0031ded71bedbb47cd8500c042b4012b1f5118471245713df41845db769d198879d8052b81de9fa67915b0cc3103eda6ce7c64d8fa7c10be8a6e97a3b8fa046d3e503a1264a37d9f720a87b6cc81660b9fcfb2aa659acfd3f400ed71bed84612457152db700827f354578a392aca318d3b30a30010b4162f5780044d118d354,
  0x90a3c003b5edb1bc7403010ad7d4497d026378052bbb97cc57a144611c01a55760299363e3c21d98a6acd1b4b68b23c0031dedb1bed5857d4497cc4f098de15db41084611c01012955d9e48f03b8f0000240b64e95003b5c771bed8042b4012b1f5118497cc5713c052b81d6d3b9b7f3f0281064d8fa563c7d9b1a1cf53220b8f000c6fb67cdf5578998f3402ccb4d062e8f000ed71dc6fb67cd8500c04004ac7d446125f41845d3f426378052b41de9fa60f55c028a664d8fe96e3e8fa0e854f19adc662cd42e422d94f002468f1132ce42b3400ed7b6c1c030104913d4f0eb057930321d9853c00ed71bedb1d00c042b4471245713c26378052b83d57010beacd6629a7b54f7dc82b6b150fc6b7914f003b6bf499bf06b7594f0031ded71bed84611c4915c4f098de0f4877903f6cc42568997d9f7a1cc882d39b36cd001de,
  0x19c8676e450019681f031bf057b645003b5edb1d00c041886017c4912044574016640a5b40c5c013017232b8ad076dda128616cfd53c22c902bc9b1ec54db19e3ab7ea242856b6c85b7a453a94f003b5edb1d00cad1886017c491104b01048574016670c029705b731030132b182b8d1a33adda1a8416cfd1b86753f33cc9a513a9ea886f0eda7c3f0e7b02436edb8e88542ade914ea53c00ed3b669c999aa0d3ecc8831a7003b6324f783099003b63ecf9850f9000eb3a249924000f8fd3f400c6fb67d9f7c3c56c38fda7aa21bc3b785ec0e024a82db2154f0003a0fdec3f400ed71bc77b67cc04005f5118471244f7d061174fd37a955d80a64d8f5a3232ba3cc93268de352ce3c0031ded71bed9f300c042b4ac7d446124577d061177b93f4de11c01a55760299363c1de9fa653e8529ba5b8fa3e83a18f066662cd42cb6,
  0xedbb57cf0761403010018f0621805f7d0491104857599029705b40c04f1e6286fb705b588269899665e93215f20f03da202d0ed535880009b0305b05a69ed1b43cb7a62003b5c77b6c6df300c042b4018f06017c627d0491204b1115d6640a5b40c6171e6286fb7686588fd1ba9e19d620031bedbb5c7707010ad004ac1886017c491104812d5d6640a5c16d030130141de9d82e9ba5b8fa3e811a33ba153c2637a4598b1e19edfa885610adba8085c780000efacc40c0171ea0da81584eb7f1c2186fa6b1e0031dc6fb62b599c333103013014aec7b0e3570f65df621733a6f3269f1e0031e76c3b21aa2c7800c74042b70ccc4ae65b03c14d57b5ec1bcdb8e6620031bedb0ec3df6ccf32359a8264d5003b6ed314836d0320ca354d698a6d34cd60031d7b5ec1bf15c7800c6fb6c1d70cc4260f4fda0da81584eccb337de45,
  0x1085903a823a40074598c170353c00c6fb6885cb1e46d209f7730540f0427063c003b5ba31dc6fb67cf0761403010ad004acb92e6c79f511c57125f402a3c1a089885cc88f26c90d5b69970900dc0dcbc148673edf0ccd50014f354d5000d50bdd91e622774e935400edb1bed5f5125f313dcf6bc3676479889d03a4d5003b6c6fb5c75f37d4461245713d620bce255a2642d4f6c7be6c03ab8d5b46ccd464b69762f248798894f000545787988adb3a54f003b5c771bed9f37d4471245713df4b769da7c6621e2173223c9b24588e28990b8f892452227f082aba3c001cf6bc3b58800ed71bed9f3614030100158825c78621805f7d0491104812d5da65991070c029a85c3840db857b386c39f6c3f1e003b5c6fb6c75f308c25375f5118471244fb69f49d1b31706110440a55760281064e9fa84de21e46901982db1e0031b,
  0xa6c00ed71bed846729cc21c7b1ae277d95e35400ed6e8c771bed98500c042b4012b2e4b9b1e7d44611c497cc5713df4a6d6859c0e02561356da65824225cb730867f0598f03c109c1a6c0056d560d82e6da3c003b5c771bed9f37d4461245713df4584d509a3c72cda1e482729f75786d8a226731e43896235400c6fb60255b558350d8d572c89219cc7f02f165b635400ed6e8c6f1ded9f361403010ad004acb92e6c79f5118471245713df4017232b8e95d80e0256188726c929bb699609089571cc0f03056d566bc36a6c00a6c268f29b000661a198584000255b558350d95c35468225cc0bc2c6be9b0029da54661e5cb35400ed6e8c771bed9f3614ad004acb92e6c79f5118471245713df4017232b81d040d5098e91a0898863c73326b699710b240340ea25af0cce90031dedb0700c042b42653c6621e3c732ad65aae,
  0x6b1cb158797de26002e8c6fb6c75f3c1c012b2e4b99f42216208c25376274146858703c15cf0d1d21ed912da4037892546978a4ae2106d8a9ce890e341400c77b6c6d857d088094dd3546c415e42246da5dcb099050031bed9f3c1d85732230d1cfc1703655e479000c6fb67cdf4222271b0848a89c426221e46d7ddcc88c54414341022e73db639c3576105002e8c771bed9f3c1d85004acb92e6221d1b714fc146822703732233546c6540a79084589d40983c0e9cb1e6417602f6dc56151f758800c7597050bab5a300c0db769e4003b5c6fb6745cc211d40e83972c7990686115f6151b70bc30761620031d72a21368d5003b5c6fb6118577d9fc41d119062739a41002e8ed71bedb1d7cf0761403010ad004acb92e6c79f511c4913df4a6c23094dd6ce7410440354661a16189f0303d0bc169f63dd23787b9023e64cb3,
  0x58699104366a243001cf7483458800c77b6c6fb561449111f312c25374e91986fa67bf104406a1d20da260031d614d51b06f7906d889cb371e40031bed88420e2a89c9c426297dc793a400ed6e8c77b6c6df3c1d85004acb92e6414491104812d5d58a263a4b5efc6f1b5d153dd319c39750b5003b5edb1bc75f3124441218a014ae893bf19c7f894972624790d0aefc00edb1bc75f365addaa20603c263784e5c2db2cc7a8dfbf003b5ba31dedb1b7cf07004acb92e6124481115d6144b3a7bfc17036599719cb51b06f6540a0516d2d400edb1bc75f3628ae892252623a42a282d6d6388e3754b50031d73dd17486f0c18a2ba2438a2842a3a36c987b23b207bf0031bed88420dd47443a0e5ac74c561e5f73a400ba3b6c7707004acb92e63546c1bdd153f05c0d950296d5c013899972162272cdc89800c6fb6211d40e839,
  0xd3f50d45f511847125f315df41845d013b95309e7d9f788082b8d404f93d3e1490e839774f8003b5edb1bc75f300c042b7bfd3f50d45f5118471245713fb9531f67df11c400e5a176014ae03f0c52d8e64f0e090dc099bf8cedda7d0b2fe873e0c832a2c938b33e000c74ad2b8bf2fa4a2fc00ed7b6c6df361403eff4fd43517d446125f41845d013b953054279490e8399f1d90f4367049e003b6c6fb5c758500c042b7bfd3f50d45f511847125f313df41845dee54c152fd039685d8052b80f52d6b64c2409afaa02dda7efc0f9d88809e2fcbe9289e001264952888220003b5edb1b7d4497d06117422b8d404f93d2789e003b6c6ee8ed71d7cf0761403010ad006e42b2e6c7a9b414491104812d5d2d425374e97922689e4373e925883438a99efc411b5ad8a45b2c108ac3bf0031d2247bb7591378b6900e200025c1703,
  0xd3f50616c07ffb87fc00ed71bed9f361403013bfd3f50d45f4124441204bc7ac052c05ac149651ffda7688980c530fd6b1a813b65597667fc00a996d1381b6b14c0ea2600022091d7b0000af5ff138360d5acb002b0e88678dff003b6c770700c04d3f50d440d03b035318ac140503f15d4a45ac000edb1b7cfb9b760653026138fd6b31e003b5c6fb6c75f361403011f511c4915c4f7d061177b93e023094dd6cc411029b765de25836b05ee1b426774f80031d199616440e5a40fa7cde91a402da9b0031bed803011d977b6521d986440ed9969d9c0f7de9f2082677496003b5edb1bc7403010adeff4fd43517d447125f315c4f7d061177b95309e198874a23e3e2da658240394b5a0053e000c77b522d018d22f8f8968f800d3f5000c04ee0260e55b0396903d8f64c124a00066191a74160994b27800ed71bed98500fbf,
  0xa1841af400ed826545596543504373af5b065f741e84e80ebd003b5c6fb600c04d3f50d44491104808c2578841101a86b7840d85b7b1ef5bf72e17867db741437381ed52140566c0e0654a81c00ed7b6c6d8500c04eff4fd43517d049121f312dff05eb01bf1ea9c6705c00ed74fd435112444123b880426072845305b3f5ad6a1b80bc17003b5edb1b7cd8500c04eff4fd43517d0491104812c1752c0579149652260314c3f5ac1584ea9ea70002209026a3de2d483b0d9a805c00edb1bed74fd418500c04eff517d049110487fc6fac3b8804240981c7694c0c4fd6e1ff003b5edb1b7cf0761403013bfd3f50d45f4124441204bb705bac14b015e4525954c03a5300c06d6dac000659ac6a1ad138360bd6579418215974c00052c0d0594c594fd139ac7900000c04d3f50d44220902654752c1439c0d4c6540c06d6dac000,
  0xedb1b7cf0761403013bfd3f50d44f81886017df4124441204b05c23096071bebd2e24303a926599519d9b1e9a86b036159f1b7c3d0c5b819c00ed4491102590d597b37290c00c771bedbb57cf0761403013bfd3f50d44f81886017df4124441204b05c23094dd81c6faf4dc09951a5ddaa499590c390d70c66c11041a89e56d65d4d1046d7c648c38b43a0e7c3e3d7d9002e2574912949e1f2e000c77b5ed0ad2bae32fe4c469414f0c331657990cf95c000380fa6686105da003b5c6fb67cd8500c04eff4fd43517d0491104812c230960776b72af55903995dcf747db69da07a6a1acd944ed99655c011af400edb1bed5f41244866c413f47a5207a0000c06d6d66c00edb1bed5f412448044105b5970306d535e50d07a003b5c6fb6124441202566699dcc41103746a1ad7db8416f865bf855640008c2509951af40e03e99,
  0x7cd8500c04eff5119c84a34471245713df421ebd1e9495e97d0301353039ee14bb68050cd661523c6d84259800c6fb67cf0700c04eff4fd435119c84a35f421d85af40d03b0353169c140573d4b0cc310bc2209ada7b1ee6c956048805adfc1647a0031bed98500fbfd3f50d4467aa4230947a7d48420d7f5f00d21000ed71bed9f300c471245713db37d040af57c0340e5fd69208055f87a0006621dccaf400ed71dc6fb67cd8500cadeff4fd435119e8d20df51184915c4f7d06621ea90340e5a40552cdc3e079209807dc1015177aa400ed6228cd013e000ed7b6c6df3a34837d44915df419887731495e97d030135303a0e5dd1e482aa5d9150360bdb6aa400c6fb6ed5f361403013bfd3f50d44f81886017df4124441204b05c23096071bc678041c2e1483f6436a1ec7c43619c0003c11654b8000fd0f4316e243003b5,
  0x13c0100a955a1760180a63d9319adc7c1987c000edb1dc1f03c15f037acd42cb6909f00006621c0819800c6fb6ed74fd41f361403eff5119c8420423096c17d5cfa2d7c2206f7d1e21104b104366a28b0031dc6fb67cf0761403013bfd3f50d446721081094ddb05f503b03c15621edf412dcf1bc6c1b5ec5fb7201d5973c00ed7b6c6df3617bfd3f50d44672108108c2500ec17d5cf588347d04812e0778a041fc410c5ee819ad0984e141aa73c00c74882247b7b99137a46900b61ec00ed71bed9f3c1d85d3f50d4423094471244fb69b37d2c101c40af57c5fb031b70558ac10031bed803eff4fd435119c84a35667d46f220172047a5257a0314c5e4390154b20400ed71bed9f3c1c03013bfd3f50d446721166a35f51bc8805df4110482040dc0d4c5e7050140f73d4b5c16d8043309813a5d801fc7a003b5c6fb6d3f50,
  0x7d1f4003b6c6df37cc00c6dc972400c6dc872000c6dc771c00c6dc671800c6dc571400c6dc471000c6dc370c00c6dc270800ed9a469000ed9a368c00ed9a268800ed9a168400ed9a068000ed99f67c00ed99e67800ed99d67400ed99c67000ed51f47c00ed51e47800ed51d47400ed51c47000ed51b46c00ed51a46800ed51946400ed51846000ed51745c00ed51645800ed50140400ed50040000ed4ff3fc00ed4fe3f800c74de37800c74dd37400c74dc37000c74db36c00c74da36800c74d936400c74d836000c74b22c800c74b12c400c74b02c000c74af2bc00c74ae2b800c74ad2b400c74ac2b000c749224800c749124400c749024000c748f23c00c748e23800c748d23400c748c23000c748b22c00c748a22800ed44912400ed44812000ed44711c00ed44611800ed44511400ed44411000ed44310c00ed44611c49,
  0xbcc00edaf2bc800edaf1bc400edaedbb400ba2e7ba000ba2e6b9800edb1bb52d4003b4c52d3c5000ed314b4ad2003b4c52d1b4400ed314b42d0003b4c52cfb3c00ed314b3ace003b6c6ebcaf000edb1baeebb003b6c6ebaae800edb1bae6b9003b6c6eb8ae000edb1badeb7003b6c6eb6ad800edb1bad6b5003b4c52729c800ed3149c671003b4c52709c000c526e9b800c526d9b400ed26c9b000ed26b9ac00ed26a9a800ed2699a400ed2689a000ed26799c00ed26699800ed26599400ed26499000eda1585400eda1485000eda1384c00eda1284800eda1184400eda1084000eda0f83c00eda0e83800eda0d83400eda0c83000eda0b82c00eda0a82800edb1b7f9fe003b6c6dfd7f400edb1b7f1fc003b6c6dfb7ec00edb1b7e9fa003b6c6df97e400edb1b7e1f8003b6c6df77dc00edb1b7d9f6003b6c6df57d400edb1b,
  0xdb400c6f69da400edb68da000edb67d9c00c6f64d9000edb63d8c00edb62d8800edb5fd7c00edb5ad6800d5f56d5800c6f4ed3800edb4dd3400edb4cd3000c6f4bd2c00edb4ad2800c6f49d2400edb48d2000edb47d1c00c6f46d1800edb45d1400edb44d1000c6f43d0c00edb42d0800edb41d0400c773ecf800c6f3dcf400edb3ccf000edb3bcec00c7737cdc00c6f36cd800c6f35cd400edb34cd000edb33ccc00c772fcbc00c6f2ecb800c6f2dcb400edb2ccb000edb2bcac00c6f28ca000edb27c9c00edb26c9800edb22c8800edb1ac6800edb19c6400edb18c6000c5b17c5c00c7713c4c00c6f12c4800c6f11c4400edb10c4000edb0fc3c00c770bc2c00c6f0ac2800c6f09c2400edb08c2000edb07c1c00c7701c0400c6f00c0000c6effbfc00edafebf800edafdbf400c6ef9be400edaf8be000edaf7bdc00c6ef3,
  0xbd6f47cf07c1b03db76cda98c1886017df4124441216dc7756d554971832c3692c30af656301bdd78b4df63000c1306c18000040a57599c74007cdf51245713df4187b96318f0380f5a58c0031dc5715003b5ecfb30031decbb20031bec7b1003b6ec3b0003b5eb7ad0031deb3ac0031beafab003b6eabaa003b5c77a6e9800c6fa5e9400c6fa4e9000edba3e8c00edba2e8800c6f9fe7c00edb9ee7800edb9de7400edb9ae6800c6f99e6400edb98e6000edb97e5c00c6f96e5800edb95e5400c7794e5000c6f93e4c00c6f92e4800edb91e4400edb90e4000edb8ce3000c7789e2400c6f88e2000edb87e1c00edb86e1800edb83e0c00edb82e0800edb7edf800edb7bdec00edb7ade800edb79de400c7778de000c6f77ddc00c6f76dd800edb75dd400edb74dd000c7771dc400c6f70dc000c6f6fdbc00edb6edb800edb6d,
  0x5d80a63d930305713d692b81deb4a6eb2e3eafa8338cdeaba94d821a7e6def680a243f4d80092aca318c7348d399a6d3226d000032b58c1805c7d446125f418465004ac0129511d76cfc0a63d93032fa0585713d69c8cae074a6b8d404fbadeb3abeaba8ea5367dafd1515ebf1d97602d0f9d6a1469b6cdceea3344d36001f5118497d06511d760588715c4f03169b8cced07408d02428df735882a1cc732536b6e4a86ca42aa1a84c594d8007d447125f4194465d8140588715c4f03169b8ccea00eb81a2c2ccb68d4929d82275837bf2debf514a52348d000118491941621c5713f261a7243adf735a8731cc932a1bb2d39351469bceb000471244fb8efd578a3bf0dc099d9606336c8913ad199825a2d0d197c9d930c33124e3ac007ce8bc1eb5bd6f4c1b036317ab92e563000b96e8b940000c042b68bad6e9bab1fc8722,
  0xeb4a6eb2e3eafa846faaea5340855b0a42aa25340004611c491957605057ee82486df7209dd0fe85a25347da8782cc84d0004e5343ef14485239bd3400024bf454bf2db7647c0fedf86c00a01d60ec36767ba0015b56842758000118c1805c7d44611c497d06119401a5576cfc0a64efac0f38ce53608025a0041a7dd909afc776fd1f1f67df4115f406f13600003010ad6305c181f511c497d06119401a54465d80a63d9305936b729d14c2637968a68ae1a62c8d4b34d80000c04ba58c1805c7d44611c497d06119401a5576cfc0a63d9303014be816c0f38ce4874daca5a0536f740d05f6bf6fc75821baedda7eed0f82da15e01686980d36001d90f82da15d654c6934951b742416adb7580009842b6ede154d2000ad2b0ae077ad29bacb8fabea0ce337aaea66d30cc482aca000042b4607d44611c497d061004ac17295,
  0xc0463060171f511847125f4184654d34fd43510340e5317621cad8f85713d690140f52d930882409afaa027c0f8ebbf2fd7d9f7880bfa1cc83d60b3ac002b4601704611c49184650344f038575a7232b80403d93be9d878220b8cbfe81404f93de9cebe9ba1e97a33ac0001060171f511847125f41858c19401a55760298f051364d02009680104407655a0d93400003010ad6305c181f511c497d06119401a54465d80a63d934d2dca7453098de5a0052ba9a1a62c8d4b34d00000c042b58c1805c7d447125f41846500695119760298f64c0c0513621d345cd741661b0855ba7c290a82ba015309005a09340004611c495db3f052fa5cd74167ba0921b5a0539edc0d03417dafdbf1d90f83b0ad5386c00014aea0adb1a62c2ce353795b9f03b86c0000c042b46017046124012b061a54475d80a64c0cbe85713d690141d,
  0x3ca0b3c8002b45cd94dad9b677d9f7880cb3b0be928cb002873c4cb82ccb001f5125f41974fd4351760f452ddd01469a99360003b0adb476000088356d1d90ecf40004611f4fd4351524290e43a52dd977405d947c1a588d9b677d9f7dd857dd5735c7731345adc9aa3ac0000c04181f511847125f418534d3f50d440d03b03ce14cce5e0b598f0cc3103dbc5904f7800000cad63060171f511847125f4184654d34fd43510340e53176c0f38ce4044f8878f8eb0842879c3e0fe806f05713d69014ae52c22371df1a63342de07d9f7880bf607bda1d1392db93d1e0000adba6ebbb4ae1805c0106103d9315203882e32ffa84f516eb7bdeb26deafa9ea9e000191a74160994b4f80000c0463060171f511847125f4184654d34fd43510380d53303ce33921ceb5014b014165a18814c696f5dd0f8eb00024099bc9f03e50000,
  0x63c1b045483a0007d447125f41942311971104259e83a6fc0c0514d5d0340f05977db61a4dc8c6333a0e8001b39d041101d97783621d4a6441006576bac0000c047d44611c497d18c194200940ec0f385da80ce73f10440765ded948764766d9df6d07406a5bc1284f7dd682080f7769f09940000030134fd4060171f5125f418534d4513ee128524395300c0718f44c0000df511847630497d065d3f50d47b8090260129d21c0dc0f38533394a1406f0280f9e74a0001245713d284a00000c04ba4ad63060171f511847125f4184654d34fd4351781493ad4c032d663c1b5d97115c4f76136086eb0aa9d7aeed6d0870d42e36a3e52dbf2c005a98698cd0b32cf27d96e88113294ed2f8c582d13000ad11847124da15203882e3ea13d458f23b0be928f200049b8d1beb7aceafaaea4f23c4f382ecc33121c50f200267998cc,
  0x5303f0cde679c00ab58f64c1405a7a79c0001189c55130029ab6c87166ae9e80000c046334fd4060171f511847125f4184654d35144c2008c259e8073a14d07302d9b656cdbf14d72045480e8310f5e7c08001043676765001f511847124e8071bcd99b314d72045480c43e0f5e7d98007d447125f410440779be5288764412066a85ac59d980000c042b460171f511847125f41858c19534d3f50d4513080230967a3a14d15c4f6cc41101d977b650d8875299104efad9819b5964bf3672bafe7d9f7c006b8822c383018d48b2fe87c0b02001f511847d3f50d440d03b03ce33903d48621bc0f83d0c5e7534001245713d696200063d93048e800003010ad631f511847125f41974fd43510802309540bac4f5c67acfce8767650d8356fdddd0069d05f6d9f6664d880467a001f51184712423095735c67a1043a6ff40d04e8,
  0x7d04911048aa206b742109a8804bb85bc230945b131e2108416b68800003010ad1f46217c6ab740cbc41f0842637aad62405bb8aebc2398d4902448a36c9575de28dc421dedb16051b7c3da5811040b45c2889204152c1d60ae3338cd95a5b50a8800003010ad6334fd43027d44611c497d0781846579ec201c013a3510701b08023095d71a6336cc4f14f665c811520390e9dd8cc00080253742375c41101dd770dc21c6b8ce48668bb8cc0000751ee1495303906c0000c04631f511847125f41e06579eda0941eb09493ad4c032d663c2e06d7115c4f761367ac21b080000c042b58c7d44611c497d078195e7ab6da0902544c69a55760298f64c0c0527a01568620535d2dc9ec5121ec27021b0cc300aaa154c2bb08000118c7d44611c497d07879c014a0e808c25535e700003010781940d03ada5d8240941e44c6979c0a,
  0xb582e7842b6a1bb084d4000290fdac34c00124441200552e81b6d5d16c85666ae040d4000030134fd407d1885f1a849110487db0f0340e62d99014ae03f0c5b570c3a63b6a993535152cdc09a86a105b322008e08a4023a8000012444b8cbf469172a1353ee0a8466a2a638000ad1885f124447d9f70340e62cae0104803d6d16e478ee38341004289b449e82fe00800004350e97a47b8d0091c004a52787e1e320c80020c83e142a0a80011845e5e978008ee38394d0001094350e97a583425e002004a60c83e142a200000ad17df67dc620340e62cae2b01deb582eb2e3eafa8338cd463aaea66d30cc4828d78e1094350e95a5e340d4000b32da4e35c0000cad18849110052b8041200f5b5700901e36d4bb8a3a077ad60bacb8fabea0ce337aaea66d30cc48290a93acc2ccd3350d798e63000030118cd3f50c0a331886a
]
private def stream0_1 : List Nat := [
  0xb3e6f428d129ec947c00229008ea4d000a83ea0e84d334cc002b449110ae1200403d702b01db8fadea11a338cdeb3abeaba99b4c33120c35e563bcfb6a0ef0026a990c733e4d958b49580000c04c7cad633028cc7d1885f1a9f412444122887d9f7800d4162a82542434cac5771d6658a5b57066c05448c8a068316c3f8e2a234c000901e524d35300cb582e7842b6b1bb084d300003010ad1f46217c6a1244412024078db014ae52ee2a063a5771d0745b4291266570a0d822a19b0fd35a7a4f4e9120004812c4c5d6a80034fd406217df7162a862a8f5742236b515254b0acb06b1b7087206ef228b62c2290e254e48ec9b3b92949e1f878f125400930ed3ba4e3b800d3f507db0f016a86655dd454b524220e435786a80030c0430e7c5d60a8360eda8aa00000c047d049110487deda5cc240784a158d46295d524d35300c,
  0x6295dd45492f02478de55300cb582e6a1bb085e5000290cda879436794000fc3b0ade378c0000c04c7cadc0a331885f6306a7d04911048a20d31de63aa07dbfefeb318a5774fd43515253fa3c223682b52e4d488b05300c66ed65a96da9a96139acc83228c4e18d8bc429412f0004912949e1f4fc00b8cee5053f4f09d26e5d504000a5a80d9f1794314880000c04c7f4fd4005a182407b15b6d4bc895dc77206657066efabf1a80fedf160565cecc002865775152d49088260d5e26ec3ba180066699041d60a8360eda8a1800010ad633028cc7d1885f1a9f4124441228834c77bfefe0340e62d99014ae03e6363570a64c8beafc934bfb8fadea13ceb3abea91fea4ef92a6d318c745e1098c0030cc4828ef000030134fd4049110481880e1f46a0358b014ae03cbfb8d1a12cefd454b09a86a105b2a1353eed247d22482cc,
  0xcad5d58c1f878195f5118471240d03b03ce3395db3f3e08e2c0dc06ae2b6c871505541a238b81e7428c0cc2e02957638146fade5a03014dbd8b8002b41d3bcc792a50305be000c631e1031c006f1bed00e7d062e8b80000c042b58cd3f50c0a331f46217c6a7d04911048a228f2bc01807510733206ea808023094dd789d7104406a1ade103616d4a5d56f04819e16d661f862b9f67dcd09363a1590943515395ac8fcdc93d2949e1f878f15d4009312a4ae4f93c000380f62f3200003013028cd8c1f46217c6a7d04911048a21e508023095e2a3c41100ae93732aa1a86b43616d5a5bc1006599a3c00010ad1885f1244412020096da014ae0380f769995b57009b31322832fee3163adea1f7eb3334f3abccbaa6a3a912cef92a6d318c745e10cc80000c046334fd43028cc7d1885f1a9f412444120d3bfc77bfa63aa2cc,
  0x118473e0b0372db150555c5740518e5ec0a6380011847014ae8b0693e0dcb6c54155715d0108b80000cad6334fd41751f8657d40d20007007515002008dca1a4f8a30dc20000d3f5000751ee14c088dc3e069729cd0a1400018c1f878195f511c490388008025b6a805004110089778800018c1e07e7d44611c490340ec0f38ce576cfe2e7db41d0080621686f4532000000cad631751f8657d44603449038475da2e1e1f6cff41d0005c8cae03c800901eb894b887261a46bc90f863a9c742230fc2e269576e5be14c576c48000003010ad5d58c1f878195f5118471240ec0f38ce5768b9f6cff41d000503edaa01bc15df7208803e18e64cdc06ae2b6e9c21d0809e23a309a0762fa5080000042b58c5d4781947e7d44611c0d03b03ce3398b87c1a62c2b8da62179a42e441833b99cd8b800545bc0f506002218b0fe8b000,
  0x30220e57b1f069738800035108023079ca1a6e60034fd42e6d46e4d4400d3f503e0b03728c72ee4b981e00003010ad631751f878195f511880b59f6ddb75b5cd81ac82079742b2e25e0b0030f85e47cb5800884d5238da3e1cd1f0287397400003010add3f5011c6bb698ed457852c0c2c1793e08220800b90acb9a21354da085516380008824099511ac00014ae884ac362e252422091cab542a36000d3f5011847125f6c4710c98691acf82c0dcb8adb88d0fa32e4b99cb740210a15b0a9746382eb5c095d968c3053c39b9b5c00546800ac0ba718e0004611c497db76dd723c92d50bad702576040115d29c15c4f761740004611c496cdbf13f725c773b5400d468ca30001f878195f5118471262e6387c1a62c36ad513c53411735c6dc9ee2f21cfe88d035d1fc050b716ad65e28eb90360d42e0bee6705517543db5800,
  0x369408922526005d754bd7d5d07606560e37ddd01dc0c63477000561617338c007dedf1dce3741d000049122a86b02b0b5580456d285580000301351a28052bae27368a0028a5758b61c0ca2800892251f9cd00022099ce56c3973800d44283694088621001cd729ce0a028000035d751201f4125f56307d1a80d0398b014ae502248947e08a5252e52000032b58c5d751201f4124447d47d1a80dcc80e62c041216d5c0052bb2904d4088624894b3260971f822bbaf0bc606077301dc857dca115910160ef4d63aab915930c194a0f282520004911083b705b2a1354de0a846532a5350004911048a0e8116ca83c12c9464a284a1000c34b21a4b000876174b21d001f51f7301a87e08adb7432a38f2cb7f2e15b2f82a0c4d730001cd738e31f8002b24da34835000000cad6334fd4175d447e195f5202e6b580700540ee149,
  0xbf7517294b0340e03d7664c10beafc9fdea0fdd97ac217a80063046124051740d03afdbeafc7aadf1d8577eaca1556b7a80011847125cab6a801d2dca769ea6821378420f46d7667f0eb546f24657a7f0002409adaa74747280000ee9c7d8ccef8c5d6b5baaecc86e5bd6edc8ae4bd356d573ae2f8a5243269b8f7d75ed6dca75c6063000d735ea9b5fd7800ad6e5b9356d573bceb8ce2f8a524320d04611c496a5ab7d30de34311e30ce3f907d85580c7c721c421efb642fae3c00cef3aad6e5b9356d578ce2f8a52432c9b821a9f511847c9781dfda66a44f14f0d5cb0c69800c0f38c133ace800bbb23bbf25c94000118cd3f505d751201f412444121f51f46a5e4ae8ec2208fb81dd75001cd402368ec7e8ec0061d5d5e578031790018b61c0c61c0000c042b58c5d751201f412444121f51f46a94a21c7f22c81cea2b5b,
  0x3d76a001010440a7ea10986da729c000030118cd3f5011847125ea7ec5e1cdfe15e51ee39c09026172c67badda742a13463afe5100003010ad63351014ae7ec5e72996b894b0381d5daafe9cc71d070e84c4a75913052637a50944b6246469440000c042b58cd444611c490145d1879c7294ba5576041ea190731d5f97daadb695e9e8db1b6448caae451ea000ad630462b85d0140301047185cab8b5152c1d126955d8a6659ea7ddf615fa7e85ea00196660746580031cc492ba10021082931e9c0000c042b58c124052b847185cab8b5152c1d17695119762981164ee3334cee9fa6e97a3e83a17a8635869a1b52d5ac54155fa7a8009b4c34b60b4b40000c04d474fd404611c49007b827824098747b8390d54c7ac0d0edb36fc4f14f9b82172e739de700000c04630617a996660747a80000c042b58c118471240517461,
  0x175260340e521887e7761cb757e9ebdc83ddcedd5dc594980008025375bc6fc360eb657ac633799191a402d9eb000030134fd404611c49047b8e70240985d172dda75ee7eec618c2a1cebf7f84db180000c0411847125960340e945885a176080257e453cfedad0473d00746a6b3ac84dacc001845e7ec110004611c490106b0340e621685d9f914f3fd0472d01fa700519440000c046304611c490165108025151fb17873a71fe15e9f662ac18c74136bf1500011847125fb178721cdfe15c0e03e9fb805c10440826a1168105de9f000030118c11847124059445d1869c4980e03e9f64c73049f97d96b150540004611c4908025585981d874770406cdbf13c53e35f95cb90e39260004611c49094dd0340e03d930496ba7cde7a9f715c5a8247491a402da9f00055151f97e8727a800b769f16841b7dbf0fa9f000256580e,
  0x941075500000c042b58cd444611c49afc052b80d03b0303d760410b22468c1c5713f05745d21d2daab82436d4bb8a3207554b7e8921838b6db17a95400046124891a0330fd546bc420e1566b85945281d513b41c9a2dbbe6055400126b8cc2306124ed399553b000cd4665c965444980000c042b58cd444611c49014ae03976041ca52ee20750b7e7a731c72e84c47e8c28489f8365015507a0a233d8637450b0035111847127035d9ca52ee2c1d4fc147618c7474a23ab6daab914164db91282a050b10838d51562da09b8cc130a124e4a29550b0011b3351997609000030118c1184712454046b3b1820095267ec737f85782598ab0631d04dafebf00003013510440700420095fb1cb76dd4737f9fa0340e522e010440778637ac5c82459135776a773dca09001eb644310f412539eb00003013511184712411acc07006c6,
  0x216292140000c042b58cd444611c49afc052b9b20255e2b01d7ef111c873c41fe15dfae9cf6aaad85cd711d0591370c7530e0e4296aad80000e310c65daafb824a1d0c2746123d8f600003010ad63351d3f501184901401ee28d090dc0987618c743e1b206d49030390d556a8d6b7a9547e96a165b20005713db155000118471240d0394c0e6c37b85713c866c9807f059041776c80000c042b58cd444611c49afc0555196584890255e7e5faaaad85cd71d04731d0701673f753400a4390e9c1731d90e15e0028d52c74092da02400d444611c49015965848915c4f2b009746dc57ada0901a219fc7535489e2a3995e000571d4707f1f757b5489d5e0019622474b699709010571760250b5595b0b8366bc09000210f2bd42c002b58c11847126bf2b80d039760410b22468551f97e873600ac07623e9cc7e84c430a1227e0d,
  0x3997f000030118cd474fd4049521b401c01ee01ba35490980c1d83555aa35916b13c517e9b400003010ad6335111c495206bacdb4746dc74c531b4865a274752a30ce736bc0c0d992558790f597554146d000118471246b1d8631d2daaa99736c5713d675a0196d1941cdfe7f0598f02142dcc704426d0008c8142ea738c0330b873755b4558426d00000f51d3f5011c0d03a5162001ee28d520241d039b0d48000036335111847126bf016d808025214af006c45f07618d7d73010101b313c535c885000032b75111847080250340e6fd7f5f8641cc751b5ccb12308c8e7b1000d444611c49080251d863730406cdbf13f8d7e5fae4051e39776fc0000c04d444611c49014253769cb68741d4855f0ac89e2a272291b441101d5748e62140011847126d56cf7513f767e441000030340e03d7f5da802b0101044089e2aa849c,
  0x3010ad6335111847126271bc6c7e5fb13c629042008c256cc40b119858489732c400003d44467e707010ad904233744913c47095b310303b1305015d21c46d7d97e7a8acb6e29372c40035111c46125fb7e707db68d746dc53c012b36a22468dae2365641b699736cba8c241000467e5d11d470752419040000c042b58cd474fd438211847126abdfc2208f80ee2b3944115ca8d746dc74cac14c6d21967750298aa2715c5a135f95c5aad073fd0227000497f9fc1a35489c0089e2a39a2a0004611c491d8631d2daaa99736c5713e3259d68a8d721cd948c0ba5c8007f9fc1663c0850b731c110972000036335111847126bf215b408025b12ab0057c1d8635f5cc0d04051db30504f14d72aac0011e74b684f14c74aaeab00003d444611c253740d039887e4721cd7f01caf006c4b100054ada10074755d25fcac89e2a,
  0xfc336dc33002af5a2ad17452139147e2819110705a4264cb92e400b684010e997e05d76c0000f51d3f50b100d6307403ee189c01ee14c090260e4fd7b85e89c0000c042b6c40358c1d8631d1fd0140fb86271205bad284178263f681a1456161f9b68db8ca304322700004632f9be2c40340e1d8631d00fb862710df8176e06c43b6cc45c3eb45b57017af404d993f6f6c31b5c38210984276ea021a2700004632f9be2c4c0c741d9fd03f26c8f24b840e18e2710df8bfefec1f056cc45142b45b57017af4be8fdbdafc6b9b10844a695b100003010add440d0387618c747f40503ee189c437e05db80117eeb41cc595dc101002436c3fa0632a811145038911572d88952db3000ad2b8ac077be49ae3224007be971084000003010add45fd014aeb6aaf090db1746152ee28c9f8ad193075141550711577a04a6446e349a27,
  0x1cf107717610df8175fe160335302e136b4029770596f594522e4005a17614851c31c0c3976002daa5c43085f87705d10ae07700000c042b58cd46c40340ec0c7618c747f6271ac11c1f0576cdb8c8b910df8175fb1cdfe1584a0cc2e530b900003010adb100d0398c1d8747f627044db18e3210df8176e07ec73814332b125b8d3236a5c55c2e0e1b7a802d701aa14964051772c0c0ef64a92d2f0b80004416a05774440aad1149125c2da5c00003010ad632c40340e1d8747f4db18e3210df81cf11c42052b03324cb0059500b8386dea09cd6e14964300f56abbd92d324be164c8002b4b02f8c092cc00013184a0d3d4f5000f74c60c4c4002f5254920d494004f119972595125c0030c0530e9cdc014a73001fd10caca056b5dd110500aa82b43a83845150910b690ae3460cd339194989424e60974ab24c002f7be90800,
  0x149fdcfc0000c042b58cb100d039ef0140fb85a990045d0eb41845eb8199d083bcff407b740002dcb8411a76b4098dea686d7f459a083b100db0ce44a78641ce327ed111764064cb69000000c042b58cd440d038052b80fb84751c29e649f80e83f0fafa10efd7b6fca005e1c9e94f9caad1fd084ac0755c114596a7b35ac4dec9feec620ec2e3ebd3d45bae9b4c382e0c3eda9000032b58cd474fd400d1d8631d03d2bc01ee23253024098397bdee179ec8c0e77bc0000c04d46c40358c1d0767f6271acb91104816e845bc1652e8114567162850f55c02ae1ad0fd1783d00003010ad632f9be351b100d0387618c747f6271acb91170f141675916910ef4161f8596f61741604db66dd4b0eea017999c330e7b0db8ca30430b9001f8175dcad2dd0cf1d10873a82a0000030118cd46c40340e1d8631d1fd89c6b044b97e711,
  0x5262b782c664007e5fac3c711b70e7a1f27b435a780000cad63351b100dc0c3e1bc6c18048b705b13307c16627b6435329e1b86498800632f9be00d03b031806200edc6670cb81fbabc45c3c43c39edc143b0db077a1bb1c4267e852ea5645a6f4162f66ddbb00003010add4445014ae03d4bb896d5c01deb4ef60bacb8fabea1174f3aaea66dea40000c0463351d3f50b100d7bedce378e007b8530260e69d178117b4450f8316e03e0004416df87f471e340000c0463351b100d039efb73401af3fa6845e4aad1845eb82afe459910f8e7e38d1c5ed7f43b14ae15940a0594be3800d46dc1ae9dab4437e05d1c6e07f442149645a5651601604d4ba62a00cc64a7aad0006bcfc1164c711b591a6816a6800be6f8b706b045fd149645a568bd05810ef67e1b66dc5d0ec407ec331ce9e64c00b70751c1927e01610e9a5a06d,
  0x63351d3f50b11991786f1b06018995c329306d9b120457ec62002dc66293655f11170f66f0e7c997040146486b5b5635a84c0284e530fd0a5aca4c001c46d7a1f20d5f200198a4d95040141ad6d58d6a7c80a13886531fe3f429129ac64800045f911048131f666c7165c100506b5b5630284e530fd0a5ac7c40000c046334fd42c46645e01c1b0301c5b56c115ea165f87f4711780000c0463351b119965861179edb7195e370c7ec45c3d9bc38707c46b7c86d7f5970f81417800a4d952e010b85970ec6d7c5f2091f1000751c1927e1e8beafdbf07000196178761d1fd65d94040141ac3e044441205b5b56f0281852ded00045141630f80000f51d3f50b100d0f86f1b06018999007b8530397b643120457ed99000030118cd46c40340ec0c3e1bc6c18062b7199c31bb1104816e9ec1f057b70e90f0f531f6028715b570,
  0x90afc6e4525a458ac6820edd210a756d4da129aa860beef5700024a4b92f8621800351c8c0fc916dbd2f63a821099cc10ae06bc5142dc1c9000a11ae148ea000030118cbe6f8d46c41880e1d9fd166984ed7610cea5dc165b852592f4bd9b76d83b748420e1565b80000c042b7511880d0398c1d863166985d843c330e701c1149645a414135806a8ac0842a88dd2444383a95690ae3460ce268da2515136e58980fc3a8002b4ac452e34989a2d981294be2680000c042b751b10620398c1d8631d1fd16698014ae03d4bb896ba06b1a0e825dc1d88c3bc3111451d2c38420e1567b9814ec89abc434ec002b49a2d9076064260400035ee36c33912df2d84d499aab8fbd308c1862504bdee00003010ad0340e6307618c7416424370261aeda014ae10d6b5dc14c3180a630e2b01d0ddb988d564451490889604b6a600000c04,
  0x90a192fbbdef4009292f3c21986400010add44626307618c74b11fd9f7037e707c15d2954e7b64380e0000f02c544db8ca3039ce700003010add46c40340e6307618c74c0df9c1f05189d21646b7b1c0704db0cc52108388ca3053168591564449410c9a9083800003010add46c41880d0398c1d8631d1fd9f5fbc0df9c1f0574859014ae03d6b5dee13f54c2b01d88d14c3a82a04420e1115589a604c230612289399565500003010ad630631d3037e707c17511d862748ac88c2409837b69ec5584339e4226a302470e000030118cbe6f8d4726b10620387618dfdc4473c416ec906b5d843c3a7d0f284149b8592f6bd27d000ea6e02d6e0000843c7303c0027d57052059659f400012c47f711c430cc397058c52145c0c3800010ad632f9be351b10620340e7f47310df8bfefec4710c330ebd014bd9802b00ab8570be816,
  0x387618dfd6e445142161105b7e2845beff084263783cbe816bf9cb7315cbf14bb8a811080a88d0fb856dad10c4548687167162df0fd5236a612f4c183e0e3e8bd002e392d1a45ccd30cc4984d75154396661000adbcef2112ee2b81dbc1a512cef92cc2306544e12f8721c0024a92d2f92c0000c042b58cbe6f8d46c41880d03845142f3bc9af1ac3e5a169bd043162f6595b76d8160ed4bb8adb748423a9b53684a2fa192f4c183e163c216000c32fa0b830fb2f800d46ee03ef05b6f4bd8ea6bc21109cc6bc0000c04d46c41898c1d8637f4941104816df8a116fbfc3cbeafe6e6fc6e40000c042b58cbe6f8d4726b10620340ec0c7618c747f67d7e707c15d20e3241ace77b0db8ca30253bd08442af9c1128515a49400003010ad632f9be3510340e1aed9a10525a1645a67510ef41604a596f6b15c10cdaa059b7532e2,
  0x56d4bbd852a8d568f036545c16d82b0b031b21d521836001fd56d6b59018149568f1c00d9516d82b0b031b21d521852002f404ef6559b60daf60035156c050414b5dea302d565b036bd1b6bd94b00197090261ae92014100d57755aa3dc80000c046335118b037486f1b28d74401c17077e7748586d7c9d3dc86bdcc0566b730018cd44627486f00edca34012b30374705c1c6c7e5fa16ce6858648580000c0463351d3f50b10620340e44407007b8a354c088261d8397f5d20dd56049ba5ac55164516c1d2000441205b6e9ba001ea164516c00f000030118cd46c41880d03b032f5d1b7305c1c0f444711b5f874c43090269f9110018cd46c4188bd00edca34ace370374705c1dfd398641ce167e511001d17522a446288ace6398007478d115f91c8737f5d4148590e43a0a6e16b00f1356903c0000c042b58cd46c41880d,
  0x2daa6443175f81740009837a5e799e2e00485d1869104800110489de7904a7900297a6461a5c0000c042b58cd46c418b735b68d745982b0867503974f0c1b5d400351bcedca34ac745d40e43a0a4751b195c30e6a79fc1584a6b30c00064219d3888dc21800d46dca34012b1fd398641d5971d40000c0463351d3f50bcec418b731d8631bc747f59701c01ee01b524220980c070355b56c03c455b400be6f87f59665c55a1045142f2091cc1105b596810159700364d8f5165c451402456c210f1cc109b6d83610f8050415c73000be6f865c451402456ef0bd83e56c0009292b684309000d45fd7044816ea8a10210983c6aa840035165c5516451bca9259405042f05703c154005956304d650035165c05bb810bc194571ae1cc310c1d5bc00008824099b0a4835a4800d4597dc8360843c731c1109c100351
]
private def stream0 : List Nat :=
  List.flatten [stream0_0, stream0_1]
private def exports0 : List (Nat × (Nat × Nat)) := [
  (795, 0xc000c00000000, 0x1000000000000000000010000000000000000000000000000000210000),
  (824, 0x10001000000000, 0x20000000000000000000200000000000000000000000000000000410000),
  (737, 0x6000600, 0x20000000000010001),
  (952, 0x850000000000800, 0x2004),
  (951, 0x6000000, 0x100000000000000000000000000000000000000000000000000000000000000000000101),
  (674, 0x1042000000000040, 0x4020),
  (850, 0x400000000000000000000000000000000000000000000000000000000000000000000002, 0x100000000000000000000000000000000000000000000000000000000000000000000000),
  (954, 0x983400008804, 0x0),
  (351, 0x418080140c000104, 0x40000000000b),
  (348, 0x882000000800, 0x4002),
  (675, 0x41c088200c000908, 0x8000000000080002),
  (676, 0x40000004020000, 0x8100000000040000),
  (7, 0x9834000000008804, 0x0),
  (28, 0x40000000000000000, 0x10000000000000000000f),
  (587, 0x6120e0000000000000000, 0x0),
  (385, 0x100000000802000000000, 0x200008002000000000022),
  (109, 0x4004400140c080000, 0x8002404000010007),
  (849, 0x1c088000d420c02, 0xc),
  (955, 0x881008000000, 0x21040000),
  (512, 0x883000008800, 0x100),
  (957, 0x10000000000a000000000, 0x2000000000000000000a2),
  (164, 0x6064e0000000000000000, 0x408000000000000),
  (389, 0x900442100c600804, 0x9),
  (515, 0x20000200a0000, 0x8080000000000000),
  (388, 0x50001000000000, 0x50001),
  (646, 0x210000000020a000000000, 0x2080000000000000),
  (165, 0x100000000408000000000, 0x200004002000000000082),
  (738, 0x2000200020000000000000000, 0x0),
  (851, 0x49004000000000000, 0x4000000940000000000),
  (162, 0x200000003000e9024001006800200, 0x10080600000005c),
  (635, 0x9834000088040000, 0x0),
  (660, 0x8820000000000800, 0x4002),
  (252, 0x1c0000000000000, 0xa0000000),
  (584, 0x2004280000000000000, 0x800000000000c0800000),
  (248, 0x100000000900000000000, 0x4000000000000000d0000000),
  (152, 0x100000000801000000000, 0x8000000000000080800090),
  (422, 0x408000010000000080b400240000, 0xc00000b0),
  (580, 0x1c0882404048b00, 0x8000004028010001),
  (334, 0x400000000000000000000000c42000004020c00, 0x10001),
  (352, 0x40000000000c40, 0x4004000000000000),
  (571, 0x42100e000c60, 0x1000000),
  (212, 0x6000e000000060000, 0x10000),
  (260, 0x40052401000000c00, 0x8000000000010003),
  (180, 0x40052001004000c00, 0x8000000000010003),
  (232, 0x4020042002000000000, 0x8100004000000000),
  (353, 0x1052000000420000, 0x4000000),
  (225, 0x4000400080000000c00, 0x405000000000010040),
  (543, 0x418000000000, 0x200004182000000000000),
  (190, 0x200020000000000000000, 0x10000000000000000000d),
  (157, 0xc60000004020c02, 0x10000),
  (573, 0x49834000000000000, 0x20000800000000000),
  (149, 0x8864600890042000, 0x4100000000010005),
  (666, 0x4008860600880002c00, 0x4004000000010004),
  (703, 0x10c000000040000, 0x2010000),
  (303, 0x4150982482040948, 0x4000400200),
  (518, 0x41c8000400040002, 0x400004010005),
  (410, 0x881000000800, 0x2084),
  (473, 0x4100880009000900, 0x400004c),
  (578, 0x1c0881000000000, 0x20800000),
  (183, 0x4c0000000000400, 0x8008),
  (247, 0x2048206000000000000, 0x800000000000),
  (700, 0x2000010060000, 0x4400000000000000),
  (704, 0x152001000000402, 0x800004010001),
  (122, 0x4000140000001400c00, 0xd000000000010040),
  (101, 0x8830000000008804, 0x4400000000000000),
  (495, 0x8870000004000004, 0x4000804000010003),
  (66, 0x0, 0x12000000000),
  (67, 0x0, 0x402000000000),
  (68, 0x0, 0x88000000000),
  (69, 0x0, 0x808000000000),
  (70, 0x0, 0x810000000000),
  (71, 0x0, 0x480000000000),
  (72, 0x0, 0xc00000000000),
  (137, 0x0, 0x1020000000000000000),
  (138, 0x0, 0x8020000000000000000),
  (139, 0x0, 0x4040000000000000000),
  (140, 0x0, 0x8040000000000000000),
  (141, 0x0, 0x2080000000000000000),
  (142, 0x0, 0x4080000000000000000),
  (143, 0x0, 0x3000000000000000000),
  (144, 0x0, 0x5000000000000000000),
  (145, 0x0, 0xa000000000000000000),
  (171, 0x0, 0x20000000000000003),
  (172, 0x0, 0x40000000000000005),
  (173, 0x0, 0x80000000000000009),
  (174, 0x0, 0x1000000000000000101),
  (175, 0x0, 0x2000000000000000201),
  (176, 0x0, 0x4000000000000000401),
  (177, 0x0, 0x8000000000000000801),
  (216, 0x0, 0x40000000000050000),
  (217, 0x0, 0x80000000000090000),
  (218, 0x0, 0x1000000000001010000),
  (219, 0x0, 0x2000000000002010000),
  (220, 0x0, 0x4000000000004010000),
  (221, 0x0, 0x8000000000008010000),
  (253, 0x0, 0x220000002000000000),
  (254, 0x0, 0x820000008000000000),
  (255, 0x0, 0x40020000400000000000),
  (256, 0x0, 0x80020000800000000000),
  (277, 0x0, 0x22000000000000002000000000),
  (278, 0x0, 0x82000000000000008000000000),
  (279, 0x0, 0x102000000000000010000000000),
  (280, 0x0, 0x802000000000000080000000000),
  (281, 0x0, 0x4002000000000000400000000000),
  (282, 0x0, 0x8002000000000000800000000000),
  (283, 0x0, 0x820000000000000000008000000000),
  (284, 0x0, 0x1020000000000000000010000000000),
  (285, 0x0, 0x8020000000000000000080000000000),
  (411, 0x401040110000, 0x0),
  (412, 0x801080110000, 0x0),
  (413, 0xa000a10000, 0x0),
  (414, 0x202020210000, 0x0),
  (415, 0x802080210000, 0x0),
  (416, 0xc000c10000, 0x0),
  (417, 0x408040810000, 0x0),
  (418, 0x900090010000, 0x0),
  (419, 0x600060010000, 0x0),
  (449, 0x4010000040110000, 0x0),
  (450, 0x8010000080110000, 0x0),
  (451, 0x2020000020210000, 0x0),
  (452, 0x8020000080210000, 0x0),
  (453, 0xc0000000c10000, 0x0),
  (454, 0x4080000040810000, 0x0),
  (455, 0x3000000030010000, 0x0),
  (456, 0x9000000090010000, 0x0),
  (498, 0x50005000000000, 0x0),
  (499, 0x4010401000000000, 0x0),
  (500, 0x8010801000000000, 0x0),
  (501, 0xa000a000000000, 0x0),
  (502, 0x2020202000000000, 0x0),
  (503, 0x8020802000000000, 0x0),
  (504, 0xc000c000000000, 0x0),
  (505, 0x1040104000000000, 0x0),
  (506, 0x4080408000000000, 0x0),
  (507, 0x3000300000000000, 0x0),
  (508, 0x9000900000000000, 0x0),
  (509, 0x6000600000000000, 0x0),
  (521, 0x5100000000005000000000, 0x0),
  (522, 0x401100000000401000000000, 0x0),
  (523, 0x801100000000801000000000, 0x0),
  (524, 0xa10000000000a000000000, 0x0),
  (525, 0x202100000000202000000000, 0x0),
  (526, 0x802100000000802000000000, 0x0),
  (527, 0xc10000000000c000000000, 0x0),
  (528, 0x104100000000104000000000, 0x0),
  (529, 0x408100000000408000000000, 0x0),
  (530, 0x300100000000300000000000, 0x0),
  (531, 0x900100000000900000000000, 0x0),
  (532, 0x600100000000600000000000, 0x0),
  (611, 0x4010401100000000000000000000, 0x0),
  (612, 0x8010801100000000000000000000, 0x0),
  (613, 0xa000a100000000000000000000, 0x0),
  (614, 0x8020802100000000000000000000, 0x0),
  (615, 0xc000c100000000000000000000, 0x0),
  (616, 0x1040104100000000000000000000, 0x0),
  (617, 0x4080408100000000000000000000, 0x0),
  (618, 0x9000900100000000000000000000, 0x0),
  (619, 0x6000600100000000000000000000, 0x0),
  (621, 0x80100000801100000000000000000000, 0x0),
  (623, 0xa000a0000000000000000000000000, 0x0),
  (624, 0x80208020000000000000000000000000, 0x0),
  (625, 0x40804080000000000000000000000000, 0x0),
  (692, 0x10001000110000, 0x0),
  (693, 0x20002000210000, 0x0),
  (694, 0x40004000410000, 0x0),
  (695, 0x80008000810000, 0x0),
  (696, 0x1000100010010000, 0x0),
  (697, 0x2000200020010000, 0x0),
  (698, 0x4000400040010000, 0x0),
  (699, 0x8000800080010000, 0x0),
  (717, 0x100010001100000000000000000000, 0x0),
  (719, 0x800080008100000000000000000000, 0x0),
  (720, 0x10001000100100000000000000000000, 0x0),
  (721, 0x40004000400100000000000000000000, 0x0),
  (787, 0x80008000800100000000000000000000, 0x0),
  (723, 0x10001, 0x0),
  (748, 0x0, 0x4000000000000000000000000400000000),
  (752, 0x0, 0x80000000000000000000000000800000000),
  (753, 0x100000000000000000000000000800000000, 0x80000000000000000000000000000000000),
  (754, 0x0, 0x100000000000000000000008000000000000),
  (758, 0x0, 0x1000000000000000000000000001000000000),
  (759, 0x2000000000000000000000000001000000000, 0x1000000000000000000000000000000000000),
  (760, 0x0, 0x2000000000000000000000010000000000000),
  (764, 0x0, 0x20000000000000000000000000002000000000),
  (765, 0x40000000000000000000000000002000000000, 0x20000000000000000000000000000000000000),
  (766, 0x0, 0x40000000000000000000000020000000000000),
  (767, 0x80000000000000000000000020000000000000, 0x40000000000000000000000000000000000000),
  (768, 0x100000000000000000000000000000000000000, 0x80000000000000000000200000000000000000),
  (774, 0x0, 0x400000000000000000000000000004000000000),
  (775, 0x800000000000000000000000000004000000000, 0x400000000000000000000000000000000000000),
  (776, 0x0, 0x800000000000000000000000040000000000000),
  (777, 0x1000000000000000000000000040000000000000, 0x800000000000000000000000000000000000000),
  (778, 0x2000000000000000000000000000000000000000, 0x1000000000000000000000400000000000000000),
  (782, 0x0, 0x8000000000000000000000000000008000000000),
  (783, 0x10000000000000000000000000000008000000000, 0x8000000000000000000000000000000000000000),
  (784, 0x0, 0x10000000000000000000000000080000000000000),
  (785, 0x20000000000000000000000000080000000000000, 0x10000000000000000000000000000000000000000),
  (786, 0x40000000000000000000000000000000000000000, 0x20000000000000000000000800000000000000000),
  (790, 0x2000000000000000000000000, 0x20000000000000000000000000000),
  (791, 0x0, 0x200000000000000000000000000000000000002000000000),
  (792, 0x0, 0x4000000000000000000000000000000000000004000000000),
  (793, 0x0, 0x80000000000000000000000000000000000000008000000000),
  (801, 0x0, 0x400000000000000000000000000000000000000004000000000000),
  (805, 0x0, 0x8000000000000000000000000000000000000000008000000000000),
  (806, 0x10000000000000000000000000000000000000000008000000000000, 0x8000000000000000000000000000000000000000000000000000000),
  (807, 0x0, 0x10000000000000000000000000000000000000000000000800000000),
  (810, 0x0, 0x100000000000000000000000000000000000000000010000000000000),
  (811, 0x200000000000000000000000000000000000000000010000000000000, 0x100000000000000000000000000000000000000000000000000000000),
  (812, 0x0, 0x200000000000000000000000000000000000000000000001000000000),
  (818, 0x0, 0x2000000000000000000000000000000000000000000020000000000000),
  (819, 0x4000000000000000000000000000000000000000000020000000000000, 0x2000000000000000000000000000000000000000000000000000000000),
  (820, 0x0, 0x4000000000000000000000000000000000000000000000002000000000),
  (821, 0x8000000000000000000000000000000000000000000000002000000000, 0x4000000000000000000000000000000000000000000000000000000000),
  (822, 0x10000000000000000000000000000000000000000000000000000000000, 0x8000000000000000000000000000000000002000000000000000000000),
  (826, 0x0, 0x40000000000000000000000000000000000000000000040000000000000),
  (827, 0x80000000000000000000000000000000000000000000040000000000000, 0x40000000000000000000000000000000000000000000000000000000000),
  (828, 0x100000000000000000000000000000000000000000000000004000000000, 0x80000000000000000000000000000000000000000000000000000000000),
  (829, 0x200000000000000000000000000000000000000000000000000000000000, 0x100000000000000000000000000000000000004000000000000000000000),
  (832, 0x0, 0x800000000000000000000000000000000000000000000080000000000000),
  (833, 0x1000000000000000000000000000000000000000000000080000000000000, 0x800000000000000000000000000000000000000000000000000000000000),
  (834, 0x0, 0x1000000000000000000000000000000000000000000000000008000000000),
  (835, 0x0, 0x1000000000000000000000000000000000000000000000000000010000000000000),
  (836, 0x2000000000000000000000000000000000000000000000000000010000000000000, 0x1000000000000000000000000000000000000000000000000000000000000000000),
  (837, 0x0, 0x2000000000000000000000000000000000000000000000000000000001000000000),
  (838, 0x0, 0x20000000000000000000000000000000000000000000000000000020000000000000),
  (839, 0x40000000000000000000000000000000000000000000000000000020000000000000, 0x20000000000000000000000000000000000000000000000000000000000000000000),
  (840, 0x0, 0x40000000000000000000000000000000000000000000000000000000002000000000),
  (841, 0x800000000000000000000000000000000000000000000000000000040000000000000, 0x400000000000000000000000000000000000000000000000000000000000000000000),
  (842, 0x0, 0x800000000000000000000000000000000000000000000000000000000004000000000),
  (843, 0x0, 0x8000000000000000000000000000000000000000000000000000000080000000000000),
  (844, 0x10000000000000000000000000000000000000000000000000000000080000000000000, 0x8000000000000000000000000000000000000000000000000000000000000000000000),
  (845, 0x0, 0x10000000000000000000000000000000000000000000000000000000000008000000000),
  (853, 0x10002, 0x1000000000000000000000000000000000000000000000000000000000000000000000000),
  (857, 0x0, 0x40000000000000000000000000000000000000000000000000000000000000000400000000),
  (862, 0x0, 0x800000000000000000000000000000000000000000000000000000000000000000800000000),
  (865, 0x0, 0x10000000000000000000000000000000000000000000000000000000000000000001000000000),
  (866, 0x20000000000000000000000000000000000000000000000000000000000000000001000000000, 0x10000000000000000000000000000000000000000000000000000000000000000000000000000),
  (867, 0x0, 0x20000000000000000000000000000000000000000000000000000000000000010000000000000),
  (870, 0x0, 0x200000000000000000000000000000000000000000000000000000000000000000002000000000),
  (871, 0x400000000000000000000000000000000000000000000000000000000000000000002000000000, 0x200000000000000000000000000000000000000000000000000000000000000000000000000000),
  (872, 0x0, 0x400000000000000000000000000000000000000000000000000000000000000020000000000000),
  (876, 0x0, 0x4000000000000000000000000000000000000000000000000000000000000000000004000000000),
  (877, 0x8000000000000000000000000000000000000000000000000000000000000000000004000000000, 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000),
  (878, 0x0, 0x8000000000000000000000000000000000000000000000000000000000000000040000000000000),
  (879, 0x10000000000000000000000000000000000000000000000000000000000000000040000000000000, 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000),
  (880, 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x10000000000000000000000000000000000000000000000000000000000000400000000000000000),
  (883, 0x0, 0x80000000000000000000000000000000000000000000000000000000000000000000008000000000),
  (884, 0x100000000000000000000000000000000000000000000000000000000000000000000008000000000, 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000),
  (885, 0x0, 0x100000000000000000000000000000000000000000000000000000000000000000080000000000000),
  (886, 0x200000000000000000000000000000000000000000000000000000000000000000080000000000000, 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000),
  (887, 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x200000000000000000000000000000000000000000000000000000000000000800000000000000000),
  (888, 0x0, 0x8000000000000000000000000000000000000000000000000000000000000000000000000000800000000),
  (889, 0x0, 0x2000000000000000000000000000000000000000000000000000000000000000000000000000002000000000),
  (890, 0x0, 0x40000000000000000000000000000000000000000000000000000000000000000000000000000004000000000),
  (893, 0x0, 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000),
  (897, 0x0, 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000),
  (898, 0x0, 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000),
  (901, 0x0, 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000),
  (902, 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000, 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
  (903, 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000, 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
  (904, 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x80000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000),
  (907, 0x0, 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000),
  (911, 0x0, 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000),
  (912, 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000, 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
  (913, 0x0, 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000),
  (914, 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000, 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
  (915, 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x20000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000),
  (916, 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000, 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
  (917, 0x0, 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000),
  (918, 0x0, 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000),
  (919, 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000, 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
  (920, 0x0, 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000),
  (921, 0x0, 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000),
  (924, 0x0, 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000),
  (925, 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000, 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
  (926, 0x0, 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000),
  (929, 0x0, 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000),
  (930, 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000, 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
  (931, 0x0, 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000),
  (932, 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000, 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
  (933, 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
  (937, 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000, 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
  (938, 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000, 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
  (939, 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000),
  (940, 0x100000000000000000000, 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
  (788, 0x10c000000000000, 0x101000d),
  (796, 0x4180882000000800, 0x8003),
  (773, 0x400000000000000000000000000000000010000, 0x200000000000000000000000000000000000000),
  (740, 0x10000, 0x100000000000000000000000000000000),
  (620, 0x200a00007000e0000000000000000, 0xfc),
  (713, 0x40d000000000, 0x40020000000100ff),
  (209, 0x1200000000001200, 0x2048010000),
  (469, 0x5401d40, 0x40000000),
  (953, 0x8024410005045d40, 0x0),
  (317, 0xc20000004020c02, 0x10040),
  (234, 0x8824000004000d42, 0x40800020010001),
  (243, 0x8024600820040000, 0x2410000),
  (471, 0x600820000000, 0x80400000),
  (746, 0x88244188010e0d42, 0x4000000004000000),
  (231, 0x8830000000008800, 0x100),
  (391, 0x6008, 0x804000000000),
  (868, 0x8024000000040000, 0x44400000),
  (633, 0x300010006001700, 0x4000080000000000),
  (274, 0x90c000000000100, 0x1010005),
  (26, 0x4002440, 0x100000000000000000000000000000000000000000000000000000000000000000000101),
  (214, 0x5200020000000000000000, 0x200000000000000070),
  (207, 0x20086028000000000000, 0x40200000),
  (605, 0x40000000000000000, 0x200002000000021c000000044),
  (167, 0x800100000000903000000000, 0x0),
  (199, 0x883000000000, 0x200008802000000000030),
  (582, 0x200044180000000000000, 0x2000000061c000000044),
  (237, 0x2125e0000000000000000, 0x540000),
  (148, 0x42128883405000d40, 0x200000000000000000000000000000000000008802010000010001),
  (679, 0xc40, 0x400400000000),
  (597, 0x40a04013002e0000000000000000, 0x9c),
  (306, 0x100000000b03000000000, 0x10200000a0000000),
  (588, 0x84108000000000000, 0x20000400000000000),
  (286, 0x200020000001004200000, 0x80424040400100d5),
  (238, 0x100000000005000000000, 0x400000000000000000054),
  (645, 0x4188882405000f40, 0x100000000000000000000000000000000000000000000000000000000000000000010008),
  (318, 0x882000000000, 0x200008822000000000000),
  (482, 0x6008000000000000, 0x81400000),
  (817, 0x6008000000002000, 0x8044),
  (590, 0x2164e0000000000000000, 0x444000000000000),
  (198, 0x10000000000c000000000, 0x8000000000000000000c8),
  (445, 0x2a000000d000000000, 0xff),
  (555, 0xc002e000000000000, 0x2000000000),
  (651, 0x202000002000202, 0x100000000000000000000000000000000000000000000000000000000000000000000000),
  (724, 0x80000000000000000000000000000000000000000000000000000000000000000000000041080140, 0x800000010001),
  (106, 0x908, 0x2010000),
  (397, 0x4000e000001000908, 0x10003),
  (29, 0x48206000000040000, 0x800000010001),
  (848, 0x0, 0x30001),
  (815, 0x100000212801000022200, 0x80000000000000000000000000000000000020100040000000010000),
  (540, 0x10800000000090c00000000, 0x804000000000000),
  (299, 0x800000000081800000000, 0x400000804000000000014),
  (160, 0x1010e0000021806008600, 0x804400000080014),
  (39, 0x201e0000000a0000, 0x0),
  (461, 0x200a000004020c40, 0x2010000),
  (460, 0xa201a0000000a0000, 0x0),
  (649, 0x601a882006080000, 0x10005),
  (226, 0x80000000940, 0x220000000000),
  (390, 0x6018000000004008, 0x4),
  (376, 0x601a882000000808, 0x4),
  (570, 0x8601a0000000a0000, 0x400000000000),
  (804, 0x8000000000000000000000000000000000000000000000000010000, 0x9),
  (825, 0x40000000000000000000000000000000000000000000000000000010000, 0x41),
  (395, 0x10001000000000, 0x5),
  (457, 0x800010004000d00, 0x10000002010000),
  (300, 0x200a00003000e0000401000000000, 0x40040000000000fc),
  (934, 0x410000000000d000000000, 0x90000000000000),
  (928, 0x3000e000000c000000000, 0x40000000000000000000cc),
  (405, 0x840000000000d40, 0x10000000000000),
  (489, 0x40008000000000, 0x10022000000000),
  (670, 0xc040001000000a00, 0x1280000401014c),
  (592, 0x40000004000108, 0x10800000010045),
  (16, 0x408000000000, 0x802000000000000),
  (690, 0x840000000000108, 0x10800000010005),
  (520, 0x88200000000000000000, 0x2000000000000880000000022),
  (293, 0xc280000000000000000, 0x2000000000408080000000022),
  (266, 0x2000000020000, 0x4400000008810000),
  (339, 0x2020280000, 0x804000000000),
  (64, 0x40000041080140, 0x800000010001),
  (382, 0x40030420100010a6508, 0x10000004000001),
  (553, 0x4022442000000000000, 0x20400000),
  (576, 0x404c2000004000c00, 0x10800000010001),
  (707, 0x40001000000000, 0x8800000010005),
  (63, 0x1940000001400900, 0x40000000),
  (474, 0x9940800001404900, 0x2000000000000),
  (50, 0x821002000000, 0x21000000),
  (577, 0xa000000000, 0x2000000000000000000a3),
  (292, 0xa000000000, 0x2000000a2000000000003),
  (304, 0x100000000801000000000, 0x8000000090000080800000),
  (244, 0x100000000c0b000000000, 0x900000c0a00000),
  (191, 0x200020000000000000000, 0x100000000000000000205),
  (475, 0x9904c00001004900, 0x2000000010000),
  (373, 0x8000000000000000000000000000418006004108, 0x100000010001),
  (424, 0x8440c01004000100, 0x10200000001004d),
  (575, 0x48540c0900400ef00, 0x1a000000010040),
  (908, 0x8000800000000000, 0x10440000000000),
  (442, 0x4c0c01004000100, 0x8002000000010045),
  (669, 0x4c0104004000000, 0x4000000000000000000000000018000000010000),
  (61, 0x1000000818, 0x108000000000),
  (492, 0x8040801004020d40, 0x412000000010000),
  (111, 0x8480800004802400, 0x110000000010001),
  (496, 0x1c0809004020d40, 0x812040000410084),
  (401, 0x45c0c81004822d40, 0x11000),
  (497, 0x480000004800000, 0x1018000000400000),
  (233, 0x8100c180c00, 0x100000000000),
  (59, 0x1006000000020000, 0x8810000),
  (439, 0x88100c100c00, 0x100000800000),
  (430, 0x1080000000000000000001006c81804000c00, 0x100000010049),
  (189, 0xc01000000000, 0x4000000000000c0000015),
  (586, 0x6020e0000000000000000, 0x208000000000000),
  (539, 0x2820000081800240000, 0xa084000000100ff),
  (229, 0x23442000004020000, 0x140000000000),
  (14, 0x40008008280000, 0x10120000000000),
  (441, 0xc200000, 0x500000000000),
  (757, 0x100000000000000000000000042100e000c00, 0x411011),
  (356, 0x83800000808, 0x1000),
  (35, 0x140080800000140, 0x2010000),
  (406, 0x100000000000000000009146801004000d40, 0x10000000010001),
  (133, 0x60402000004020000, 0x2810000000010000),
  (467, 0x40001004000000, 0x8000000010005),
  (662, 0x100000049004900, 0x2000000000000),
  (632, 0x1008300800, 0x400000000100),
  (17, 0x100001041104800, 0x2000012010000),
  (92, 0x8100800041004100, 0x2000000000000)
]
private def stream1_0 : List Nat := [
  0x643c311d49e37c8c508bbbae82d4b4887c80032aca3278deee00003c6397094280ab9e1cc5f1c5bf0100e1b3380dc43f5d186bfd6c2057c316005f33d4f52aa2a950412a613fc64130340f9e8825cb17b75f941968ec2e8ca38abbbc7f0f8d64847e2800c2319c5fb0ba32a3271422e37e4cd511d92e280001318e78250a02a0340e1cc5f1c46cce1bf0dc4300fd7c842b0eaee01f1a007d3812416684c13569051721c1bd808d54600000c04c600d03b9e1cc6c1c73817dbf0dc43a613f97e5dc1c05c640fcce9fbbb0c15e405819904c4c136775a0825cb17b77b0ba3c7ca8c9320b82e73ce14e6e2922461f0bb80000f180340ee78731b3380171903f33a7e416684e1304d5a277050825cb17b77d82d4bebbbc7cef3c64b8d47d18278467c6ee00341cf518f6000e5fd4f54070053104bd6c230c15d60f5c006819a137d6,
  0x495ce14000aaaa48b38cd45c17b5497eab10dce488000aaaae1708c30579e1601745aae5221725f6344373a5eaac1005354ef334488000942ac2333d8458aebd56344410e9f64e5e03c4705334ef1220002a22c691705ecd98da625fc244cc1c4397810f378500350d3f68d9c250a02a22c60f1c0fe513f11043e285916339a625e1530768597b0849b0fcdef04ee9a7822c00ccd86144176855ca9ea6e2800e2b08c30579e05d22c5c6fe5f10c8b00333161bff544322c00e285c179bfa7843e2800f1c0f4fc4410dc1e2800a7c44f56451b707ccfc70000301318e7b97eb7d1094280a80d0387317c6c1c7386fc3710fd7461aff5b08c3057ccd60d4ea805f52aa54104813a613fc640f9e8825cb17b75f9f238a137ca40190f0c475278dec3c7f5c00c639703b08c300315c04580124fc13034825cb17b75f94184c3f599,
  0x197dcc5df97f4d520a02cddfe3ffdb001715c082f700066bd61384c1342b9d734974825c679c5dfc7f8faf6c001c86d5c731c5c4cbdf35f680000c04c639ee5c280ab220340e097d90dc434fc05c659aa7a4191707ce3aaccfd61384c1342b9d569974825c679c5edd7f1fef60fa2d4bce3618ea8006c1b5181716e317eafd9000721b733c1e45ea84403e9fea800da367e5c250a02aaa9220051f1a45c179f1c230cb880f4c2ecc05d072eab0e75464f35cd048ef16004922000280aaaa01f36a7b091104373aabd5335131f1b880fef156049f1003071459c2e02b7c400da367e5c250a00700738e151fc230c15f33b8a785836103c5aae412ae930c07bc64b3411d1f00007ce11fa785917733614510495c47c00e5c280a8070073811043a7dce03d300f0b814455135565501247c00571a1b0ec22e0001c86dccd86c2051,
  0x45616898ad2a000d08c3ceb40456290033cd0915d08008520f29d220000301318e7b97eb7d10942ac880d03bd748bd945f1a00571180701c9bd81202355170000301318e7badf44250a02ac880d03aaaf5d22e5fd90dc434fc0503fdbc230c587aa1a7c8a625ff7735d52ab72c3f9764af7065c5edd7e5fce18d529cfb48ce63920283a29c51fd8b91745c00e5f0c15e78f7065c5dbd7e5fcf0fdd6667513082cd2797f8faf74001c86d5c731ccb177f1fe29cfe83bc80000301318e7badf44250a02ac880d03bd748b97f643710d3f0140ff6f08c315e586b9ce333ee67ad846df72baa625fc5c657f1f9f7677eabc8ea800151009e5fd20bdd0000303405c640ff731729e775a082e4dfe9e4faea80000c04c639eeb7d10a02ac880d03aaaf5d22e5c25f643710d3f0159a9169ec1faa1a7daf6f35d504aaae4772f210ae5d,
  0xe780e1b807ab3082b4606f6add5fa6e8d85570122b40000c04c639e0340e1b807c6b07c218604a1257051143a3c255e2a00f8a4ad175542bcb1ce4f53ecfe881f48409130cf8894ad0000301318e7b970a02ac880d0386e01f1a004721738561b3304b07c215c143a3c255e03e294c1544bcdc2bcb10dda92a05dce4fb891f4300e130e12c962a23cdc00212838a7848003d48d2b6288a8913e2258a80023c9287a194048f00121455f37bcc33ec0048a9bc8ca800003e78250a80d0386e91308c3333cc45c17b66a625f63765112bdaf9bd72c600e586cc9a505c540ae999100000f9e0942a0340e1ba44a6307ccf3117b6663765af6be6f46061b3205c549da440000301318e7b50d3c280ab220340e1b87217186ccfc705f0703d8e917944f84410e85c8f8a91050e8f098a4dc374af2a1ed7cd1491000300c38a9ef3e0a8,
  0xe73964c4641000174721b45cccf38c1f08e9b39c244c59191118d400397094280a85f1b0716ff380dc437368201c015bd17c213173400f599a0ac4c1344e5a0100513c45c00ce18ba6307a0b0cee560b5c1904d419002ba0800f599ae504c1344e014105a282003976ff3845c07c680181282ccc594c59a7344c1c33673400c33b9580124c6400ad31003d666b390ac3a1304d13ba65a336a6ebdd9049af99273400c1f083e682f58591742b0ea01a6dca734d441213a0800e898b1745a741880fc100513c45c0000c04e7b97f4425c880df5d171a9112b4606bf217f7175c00501f94444005c7177f1fd7f88c2b40000c04c639eeb7d10942ac880daabd745c6e1a06a91007c698eab0dc2b733cc45ec2757b8aad03dbd72dd0182ab0e44461b32d51a504a123fb23ef154842293d4a72bcb1376208b111301f24440000c04,
  0xa08015b85d16989b5e81c230ce26e2c00114c2ecc059372dd00e68200368d9c250a02a1745aab3a6c2757ab5bd72dd01804410f39a0504b8812050115829c5584ea0400c2707a044c14591670460ad5b686c3b0a810005d1c86d17338ccf07c23a6ce70913300645861181256ed7000030139ee5fadf44250a02ac8911c61cdf5d6ec5ed762e6f10e821a5890413e0fdbd742f2a08006c0dc1826f000280a83710e82a080000f9eeb7d1c891101318737d75bb171b6d7c2333bde6fcd457b5c0000c04e7badf44280ab2244718737d71c86de5d6ec5cdc0dc4366ad7ccc69f6989cc700c26d7000030139e5bb07916d702d860315ec27a36815de5005b5c006d5b8eacdc000030139ee5c250a02a6305d16989ab0d462e989681005307e5104c3389c015456d5e12b7765d300f7d7000250a85d16ba6c275756ead6f5d018044,
  0xa0800f440eb7ee0094286eae000376e0d7f176df00003012a2c639ee5fd103bdaa0b0ceb51109aa3f4a5d9274b0b85dee457739cb5ff350c2e0b7ee00005a16d7e9e80feb400a091109bd29742e177a672d8dd5eacab682001ba6fdbd0c1110005a16fb5a0800c2b0bc3698e9b83f680000c04e7b97eb7d1094280ab22446821b86b1a06a63189216acf69cd005f265b08c3389cc6e2c0357046ad4c1cb742ec0e593f44000942a63189e9b09d5f00ab5bd72dd018043ce586049045795bc1c1111bbc659960007217333c1f08e9b39c2700618125795b04446ef12f658377c800e5d6ec5dfc7f721231af7f860f6800da3670942a7369896b07cc709d5ead6f5d0180440e73264da5e73890ad04686c3b09cd000250a87217333c1f08e9b39c2757e716490ead1182b74997111cd0000301318e7b97eb7d1094280a9117358c,
  0xc04f440d039cb22f9eb8060acf5ead298c2f07a6a63eb85e16fba5ff91bb30c15c480164abc335eb8000340ea630bc1f33eb859e47ae0005beebba00298c2fd5a7c3ebb3ae16bae000030139ee5c0d039cb1c86d1718605c8bc2b0bc36e959fa60a42ae9e62bee6303c1010836999421169e6837914053cc88b000030139e0340e72c6d17338ccf07c208ba6bb71395922c00e780ec2b0bc3567e9a45e9c0f042e91104399ae90000301318e7b97f440d039cb61817c2b0bc3567e9a45e9f1903c10ba79fa6a6398afbb544f10045b7666dd43edd1cc69b7314dd9ce7a3b9d5cba372b3d25c9ad0e82e9002e90944410dc1ba400a6a62c8c4548a9cba6e900318e7b97f440d0385f1c5cbc680180204c671f2269493a023d85bce335e05cb00318e7bd10385f1c6e0a0b19c7d7f962942102ac83a5813383d9cb001f78030e,
  0x3fba000721b45c61812e170ac355ce9ba3df332c88562a38500385ce3850000301318e7b97f440d03aaa72fbae4d3f094280ab22961baa63d9017191803710d716c65fc5c657f9c40af231014182949050ff9ee7915fd64fc00e5e4fc5ef0183d07dd7ec653f0000301318e7b97f440d03aaa72fba1c86d5c586c5ef0094280ab22bd1b1f65fc7fbab10c3729d3fc640fb748bb8308c3333cc95ebdd9fe3440527933fb8aba218c9cc82ecbca1f3a2f793000b52d221e2800a7a45197072a122cc905b8000c2f0d9148b001b4a6bc9aaf35d52f000003e7bd1035cb22ee0182f00a42ac829a98fa5ebfba15f35cdc52ee80000f9ed434ff440d039cb22ee0182f00a42a98c42c83a5eeb38a7f8ae4459ee80000c04c2b0de97a6c666282b23e9400f440e22e98c2fae0a25803ef0f569f112f00005e16e5f634430425ebc000,
  0xc5caf2badee940000c04e7bd10353f1b86f1cefde94250a02ac89baa6060c2f0761a44cc481c24a89100000c040340e1b86f1cfa5edc29c82df1818605e602057e98b19c8e0ae9400a6307ccf3117b6697d8dd96bdaf9cc71c39edc00c2fa5a6320e940000f9ef440d0393f1b86f1cc7217186aa3b70a322bf73391351206a9489c2c8efd000030105c0942ac8b0ac348bcd3a6cd84410c5312efcbf6fd000030139ef440d0393f1b86f1cc7217186aa29a98dcbefbb9103b798980217b70030ac3731e9b5198aa9101c772c0000f9ee5fd1035cb4fc01e164f5c4250a02a180726e93f000030139eda367e5fd10340e72d3f01c01e17ba094280a9ba1827d47c5e16f917c708c32e2e1400c2b0bc367de984b13f35cd1e19e44dd64495a758652acab67d00397afec0006d64d0270a42b0f2627385a0e9ccbb1440d4124bd43,
  0xf11cb000030139ee5fd1e93a21745a2385f1c7da62d8804014e517fc015b5795402c4a4c934ebc2d444d20030cc27a623800c4f1580313000030139ef440d0393f1b86f1ccad91007348250a02ac8ba46e86061812238a82179157b0ac37a6e90000340e1b86f1cf221c85c61812238a821580e47a457ba40030cc255ccc7a323800e5ebfb0007006d64d2fb0f085205cc63ec8b276dcc7a6c20d200003e7b97f440d4fc6e1bc73348250a3226b8605c5862b717848817f88e488ad0000301318e7b97f440daa93f1b86f1ce4f6d317aaf54cd309eb0d2183d07dd852a313348006d263eac3cc4f156d88198a0ac8cd20000301318e7b97f440d4fc6e1bc7393db4eb317aaaabd5334c247261a63eaea805c3c0f713c55b67ec8198b2310208529c7ef80aaa55e9235105332760fe4044c930d2e978dd0ade474b588bac00318,
  0x7c96e00717f40250a02ac8af47f060bc9b17fbab96a971b4faccb39c22970018c6d29af439a6ddb60b43d207c9cd73714c5211997f4000e5c5f1c682c4b19c7e4e6b801c5c2509ba27e1482082d6c5f2000030139ee5ebfb03d1e92811b86f1cd89632ac2148e2b70096c01e10250a02a7c996e26ff6580000c04e7b97e92811b86f1cd89632acac485204ad23b007369a96eb2eff57ab5d171c3896c002b69a173b9efba6acb5dac80000c04c639eafec0f47a434b1a007d76305d1688e2b589c0384094280aad7a0789bfe810005f1c60081319c7c89a52023d85b1c335ce33714fd7000030139ef47a4e885a2b4d2094280abd73511117cd2000030139ee5fd1e93a21745a238ad34989a6a5bab30072d8befc1005357e517f5515b57aad02c4af0134e242dbb19734800c2b0de98ad000721b45c61a63aa1cbefb3810035,
  0xa5e4901719ce33313bc21d3b580d333f6ddb78b4cfde5379e500026445bf16c45f57d000368d9f4e19867f405a238adce0fac2057925600982b05dc06fa990fdbfc82048090035a053e8001745a238ad63738ab3a69d35713307ab74ded5be09aa3d2dd61515aa900fa955e666c3b08fa000270a42be519966c100ce5eed400e5fd1f4070ed69b9ca7a0982bc1dc06fb33104594d377f4000ce30cc2455cdbb51d429c8333a167f812023e4d6807b5003383ea9b9c8260af0770333167d015d6005e99984541169d6fc42f4000ce0faa6e720af079e80f099c0ccc59ed739a784215045a666505fcd5804ef4000ce30c157b575829127afa74fa0030ac2f0d59e989cb9f9d3201d604f460274f312af4b9cea33e5c06fa0135bd10030ac2f0d59ebdd9070afa5aa65ac0144f567d10005515b379680000c04c639ee5fd1e9196,
  0x1d6c80cac9729620bc4b14d9e67800e5f0ac35c09f042127391d6eb4cb7f0f84f12dad58eadab27e00004e7a970340e9f8250a02a6e9bf198670dc43f51c0f540798541a64751741261c0f500416f87096a6ec1f08145abce30af500022fd5f540000c04a8b18e7abfb02970340ee331ab5a040ae7e1688e2b6029248980067ee738e98fd9f80001ebfb02d6e5c014d0270a42b7129b19867c327ece0557595cd2c12a8d446fc3a9f800c6a04c270b35e0274e7ed2c41356a37067e00363aeebc01f0cc270bd6470d625a9d95c5a47504aac61ead03da6e04d700003012a2c639ed434fa5c0d03b63aeebc3eadff6a98c1fd0977d21745a2397f635119271903c10a8e009296157a5ed2f0ea983ba9d9f35fb9e1f8ce3000c6297f6b071745a23b1980314c3b9ed434fa9aa7e9bc67947ae1f39b78ff35e0c35c0000c04c6397,
  0x9fe9b9ca7a0982bc1dc06fb330fc596ff77c813380b1b35a0531c00c33091573675875d2f31a8f07a639fc81c09fe9980b1b35a059fc0000c04e7b97f53daa5c6619c702be9b9ca7a0982bc1dc0ccc5931c0b4c9330f82f0f4054c00c56d54129d6a138931c0000c04f53dace0260adc0ccc59d4f528844231f8915e7c5839caa1a4aa4c70000301338ce69ee704575a99118055995b1380cf366531c00f55bf116210000301318e7b97a5c6619f38d6470c33091575875849ce475ccf07a639fc8299a17af8131b014f9817b6bad320fb7f6b5a03d8d62bfb28874161cc72eb3c888df2bc00c6320c6caf2c8db88e20440af003b2d04ba30a218840000c04a8b18e7a97f530ac2f0df68ada627219867e7f20f460467a029c73674cabd2f82a8f1b701be814d6f6800c2b0bc379fd676f1c358dba5a9f8265202d0ba846b5a0,
  0xe245775960136a8642a9f480000c04c6397afec0a5f9e1cc5f1c7d4f4807c6801e12d64c80c084270a7210ae647106619e05e3f8f0008e2b55e990009929b0fb0cc278f577381578f0030b675ab13c4bb34d658e02b3b71e3c0000c04a8ab3c639ee5e971cc5f1c7d4f68c7c4f831745a23889c3b20a61118870709aa32bc7a5234b717d2e202f0b427b6f53e3e4a4d133d4bb4014bacdf863fcc64821ef480081202800892240000c04e5f835fa9897405c1c260afd04cdbf446db1143f1c30cc265a6b7830000301318a5fd4f686619f3831c5a23a210a720812023f7a6e24577524940026815c06f8d631c00e5f38a6307ccf53d4a7f886db4c933014ba099bf6f43f884004fa490bc4e69556aa6a82e800f54af6fdbd884300d3c2884000982e520af000270ad48924381399b9fc0000c04a8b18e7b97a5fda19867ce0c7,
  0xd2dd61544d9274d563b9f155a0000301318e7a9775738a6307ccf531d075d4a002e80e56b4ea097fc64ba00397a63079fdaf098af5225f2eadb015332e800c33091573675870127398000000c04a8b18e7b50d3f97a5dd5ce307ccc741d40d03a006bc26a8f4b75855134549274dee7c55695a003210af94815f80140fc38869de02154541c249ce7b98000000c04a8b18e5f63c2e980a720811d51e46680089ddb1fd91ae09b816c5480b5d50030ac2f0d0340eaed67af2bde0559af84f69f8100397c2dafc0ea3c6f4ba65d5401d50000301318e7b97a5c7317c71f538f094280a9ba6fc6619c3710cc701f1a00604b3b380493166bd61302be9a9b4c400c21314c400c33091559af5a771382b0e9680452f4f41204800c2b0bc359d6ac4f12ecd3556380acedc6ce00298c2f07ce3d2f599a0ac4c977a631c00ccf53d4b0c,
  0x10ad616620980ee5f7c05f17b740d98c40c669798066dd774dce5a57195125db766e7de6eaba372b3ed0de40000c04c639ee5e971cc5f1c531758250a02a6c1ae0dc43198676bf96c842b4603ace2057e30ec5c868087094007f4c1245e405c80cf4c00a6147c1c3ccce501d40c8024094000c6397afec0a5d5a006d609cba758677580000c04c639eafec056807c6801b5827c842be5cbad3a97199f8c0e05ce0868087075b84030215755e155d6000030139ed434fce00d0397275649ee44ed363ef15d60030cc245557169051d50028293b192e80000c04c6397a5d5a1e8671ee82c671f5fdae6c40e0982d5215a00003012a2c639ee5e97757382e829c82043d866569af09aa3d2dd615451e710092733815f8ee47521b398087056800c6282ddb1f3da943d80000c04a8b9ed434fe5e97757382e829d3866569af09aa3,
  0xe5e97f4c721b45c94338cce9aee44ec1c510340e98d8656417c640f5729f9dc4210466917be7ffc616b243e79fdf27a8194ab7709364d8dd60cdd2e7dcee8dcacf49726b43788300000c04e7a97f4c721b69a1730b2b44fe7f799f0669425a591d8142500000301397a5fd3c2b0bc369a13e62e7b9f61426baa5002532df5c90e4326825000167564100164757045031c19944294000c2b0bc369a13e6209aeabaf7b59d59042ea00397c2b0bc369a13e6209a7c199334cb7d015c9a50390bda06adc10d2ea0037b065d576c00e5f0bc369a13d859882670260015595600996932df67cdfc499f00000c04c6397a5f63f4f9e1c86d1730ac2f0d2b69a13e62e7d8509aa80340eaef7c05e6359d59af317b766010319dd466dd373de5d8d46a96f04269853141db572e7baae8dcacfb437900318e78721b45cc2b0df4c03a684f,
  0xce333c1f08d4451676451384ce99ab61678aa2a96f1b919a0079275beb1b016054f8d6c8e0fc90a9ba3b4497264a3b2d0e8a30a8a000030130ac2f0d2b585aa08b675ab0384f12eca9e162b2e5adc1e4cc466d45b9aa6500004410dc18040000c04c639ee5e97f4c721b69a76e4f6df17408671eef47dc260b02dc671f4f1480300e601db00368d9f976df177e694ce333ee44e40b07144f97fa013629f0280b56567017092e20640800e5c4f830667df19c7e94a50006db03c860c000030139ef4c721b69a17250ce33313b071460c76d5801606defaf98dc9030328fddb000030139ef4c721b45c9429aee733c1f381460c76d641395801606e5d3390c26dec5d168d4ce5cb11b0065d4a0c77b00185bad5cdec13dec000a42b90e0600397a6bb9ccf07d445123a62e7d8509aa8aa5c96f03debd3276eeb76c0000c04c639e,
  0xebddb00191650270c5974a00001297d5b63f4f0bc373914f5530964aaa66aae4367c3699800c2b0bc373914f36d67589684930962ab2ad651950a4c200318e7a97d8f17c2b0bc3736d900ee056701719b755c9db92e878d861192d5e83080000c04e7a97d5b63f4c721b68a18ab3d7ab4a685c76f38ccfb913b07d4451ce4c24a164562061180565dcb528311059198dc9030328fc0c000030139ef4c5cc001172e7a169cb003092384998b9f61595aa040aa5c94a00000c04ccf07d440d03a6361959aa00faa69f1084171c5a9eb09125943080000c04c2b0bc34adcdb3998b9fd6453d63559996458a5a126ac656ad76c0000f0ac2f0dcdb64ce4530340eaab8103e6359e9eaac400404569a6610a660000301318e5e97f4ddb09428a29ae199afc87947e005c5d70a280000c04c639ea5fd31c86d76c250a02ac885c80650,
  0x29f1546ce98adec265ec002e8860c9320bcd2378334cd0032c2d493e2a2229cf9c531588d198ac9a11991798de25e2679800ce9f3268e8899ec2649a0000301397f4db7c330996b39cd9db1276f6536eb2041b259759f9a039940000301318e7b97a5fd31c86da2862acf5ead29a0324fc5c9819f0ac2f0d13cc2cdb395620614c05c66dd6dba1591fb46d192e4bb0340e41e258618659f16c51012d4b48815cd061f450942962789c0000c04c639ee5e97f4c721b68a18ab3d7ab4a680c93db7c5e66ce333ee44ec1c51ce5dbed15881a4301719b75b6c8c401994a7ef000281061a9f57a7a0243d3629edebc64a0fecb0b5e28f924ca788b14c5623479198b5eb2649889898000934533c24c00ba218c98c92f378d232ccb000942232d4d40011c479197cf7b00218864bb4711e7ce5000128698464a000c24494a3b400029,
  0xa60296daddc275e1e4826d18abc6aaaef54b53341c35e001b796bafd7800d2b97a6a4f00b17a60296da72209b710836ebda209accbc0741987bb770812332b6e3de717f03edd0034ae5e9a93c02c5ef0f26aacdf9cbc000d28029c8821d07b9d3390240be71864e81bb7400ce3c914474ccecc0034ab334a0000301318e7b50d3e97d5bd31c86da2862a680ce5e4f6df172606789eb3d7ab4652066db39c039c1480d03aaae475561a9e602ab57817c66dda9813e35fba9d0167c401154aa70cd13851763b0decfe3539100003013d3e78721b697a2862acf5ead00ce5e4f6dc9889c6765206ce5db90c407b164119970f546c000a6195e02413a7b7ac000000c04c639eda367a5f63f4c721b69ae5e4f6df1719db6ce5db1000d03abbe4586a7980af15e05c45c66dd04d4a2e29c7ecd8f184e4a0fe798cd2d4b424f8a88b3f,
  0x7e1940034ae5e4f00879209b462af1aaabbd52d4cd070d7800d2b9793c02d7b0794f0c6de5a6502be503c6d148acc49ccb391d5940034ae5e9a93c02c5f5ec1e53c33096de5a6db9e1d066ccf321ec49ad02c683002bd7facd940000902d4ec0000d280503d52acc0065d95106b40034ae5e4f00b17d7b07ad2536db210adfd98b10191f894c00d2b97a6a4f00879209b462af198aaaaef5409ad4cd4601c04e5e7c394fcd042530034ae5e9a93c02c5f5ec1db7ad0270a42be503c523196d00f57961adc139783a66c4ece337b646711b9b67f60ae2b40034ae5e9a93f17d7b076ddb6b779e1d318cceb4001b76d3c90b43dcd73765c46e7800d2802b6ddb1d0661ef325fe5f0178d15c488eed92bc0fc6000d29db97c05cbd5cd4368a9b4fd9ea72e03d1054a0281054a5e1184567f8d00307152f0cc874b7400d2b9793c02,
  0x601020002690ee1b8400d280276e6cc1f0890c26101370295e0541461939024459166c0034aa6802d8ddbccf32b6c7b4080d9b38911a9ecbd5bd42a6d3ea76843d1077a4dc149b000d280276c0d8ed97014419b13715c0ab666c000260b54703400d2802b6e9e9b0af13997b643d1040a51a6c0034aa69dbaeebcb8c4811a9ecbf50da34fd9d0261817572a604ea767c261153940800d281b570b80544152902002b36001b07152b8c001c880cc0800034ae5e4f00b0c6de5a0382be503c6d148acc0f127391ec7518b33b8d76d46a9aa00e0034ae5e9a93c02c5f0cc25b7969db6db9e1d06694f0703849cdf391ec62cc102c79b06b8304dc0a5d97b024197540e0034a00ab453c260b40a5215205c1b6180e0034a00b09ccf321ec49ad3000982d522b36001b0715294c00d2b9793c02c5e53c2594d79b6c842b7f662c4064,
  0x6b065139941da9862b0706c1755d6a0030fcca0fc91940034aafec0968741996a009945a800c33095aad818ac1ce6b41256a0034ae5f0cc265a76f7ac1d940363a4d849cdf39189736c0090c1596b04e65000c3309968750387b18b385cc0959dd50297b65000c333900c495480e0001706d7d1d400c2733cc87b12700b8eb40377a0034ae5e9a93c02c5d94201b703b7a09c2be52060f3076d148b6c0f57ab79dc54cdf3215c75ce6770034a20005c640facc48e7a779d87b9dc00d2b971d866ccb9b11b6067eb8e7800d2b97a6a4fc5d942000edeaf0e7b7a0034ae5e9a93c02c5d94201b7039b61db5619a6cb32dd1eee1deb0814450cbf5559350aab4faac0357aa6a9d9f101ec6180904e9ea7045de80006c154e1ec0023a8f4420100002d0200c00d2802ccadbe71025796104c174e84290e3a4e4481169ede8000700f,
  0x1d0665b075b329cd839c56337134d8001db92137a70000801557acc0034ae5e77c7006bc1b66dd6ac5f956d3abe5400d2806bc0021d066e5760b85581344ace07bae16400c1bb753a4e041e54005f580026b80030715332d8000d2806bc002d8ddbe5760036484dedd5f58002795000410d5a192000d28020281557add0034aaef60af3600034ae5c021ec62ccf955cf07c231e026436c245117950034a01af0009db1d40357952922b705841b7707c22e190f2f4e760116b8683600034a0080357adbcc980119ec0982c67edd0034a00a985ff07b6e6c0034aafec009c29e513600ac1b62f00034ae5c79209b4de98b6281e058026216d1c16d0034ab1aaaaeec7b536c1c334de800d2b97afec09dc066de5a76d6a09f944d802b06d85a800d2b979df1c01b0cc25b7969db6d96a6d3ab0b43dc5e4d4b6b46840812435cdf39,
  0xcbedb15e679244536000d2802b84420d93a6880a1014ae5400d2b97f196f7706694c0591b186e1b10c14a02810549791205f18f2f360001d1dba6307c6333c6000d296f0097e5d2771945fb6f2fc22530034ae5fc65bc02c5f0c96a53a671b015dc1b33017df86bf1e770005f9741945f771dc0034ae5fc65bc02c33099687419a536c5b80c1ad1143b510099dc055a55c0281554a9d126530017e5d17f19677001db94e98c1e53000711ff305bc00d2b97afec09dc06bc1b65bc801e4825b5b4f1802022d84b6c1f1800d2806b198aaaabbb1ed4db060cd579ef016f1800d2b97afec09dc06bc1b66dd6ae56d8b052d020d86d2c60f7c65bc1bb1d72db016cd5541356f0034a0196fe7016cdd541356f0034a01af0afec0b62c1e5d2d02248a7197b317205954c5735cdc46f18001304e6b3150034abc2bfb02d8b07974b408,
  0x34a5bc0294c6ccc33817c5113579f36230034ae5fc65bc02771e64a1b88980591a235e410529770fc300d2e4f0b3891800d285f6cee51223b88c00d296f00a531b330ce05f5e778c543f0d3c489800563cdc1f780034a5bddb92298c1d28016465280a041525e4486cd280034a5bc0294c6ccc33817f155e7cd4a000d2bc65bc027730cc265a6cd797980906413571e60034ae5f956e16a5103f115ad798000cc3b6816a0034ae5fc65bdb376e48951ad0982d511b50ef950000905dd53600017c63cbdb30034ae5fc65bc02c5ddc361001b08494c05c66997ecd06e1b10c14a042dd5e69d17c54cbdb3a6273c2032b6fcb99c4577000d2b97e55af17db37e8d034000d2b97c782ca09b317f950034ae5f30ce05f6bf1e7e1f9c6d00a65000034ae5fc65bc027707419a53014d8d8298e55b86c43052810b75799cc5f18c51,
  0x1f400d2b97f1bc500b17f3e5388c6c89b3040060209b0a6c2688c00d2b97f196ff1402c5f0cc25b35e574d386ccc33840070154665dfcf02814de8d8575b5e541b5a945f3c00d2b97afec0f196ff16d8b064d17c636cf301b0a6017194b79d09fc50034ae5ebfb02d8b052c5ad6cc7f8b7e9fb298a60034ae5fc65bc02a0806bc3c594e231b330ce05f5e416de315923c36e2400d3c50034ae5fc65bc06bc30c969b35e574088161b155ce315923c36e0300d13cf1400d2b97f196f00b17f08270a7210af94c6646925e6d405fd3e54c7a827e34e1b066ce3cfee44ed37c5a0800cc39b1b1e60034ae5c02c5c29c842be5005c670cc265a6cd7995010c7969a09f802466510380e9b591800d2b97f196f009dc79a4688c05c66f617d790414a5dfc34a1b80c034b93c2ce3c2000410d5a24a000d2802c5f301b2f67edfa21ef6,
  0xc37c5e5e4fbc2bfb02d8b052d0226a9c9581944b9d1640881b5ca6a0034ae5f0ac2f0dbc1b6f164fafec0b62c14b40896a6a199b4b1bcfd67584f337ce7b6194226297206e6a00334cdb6c196c762bcf0034ae5f0ac2f0d6dc02c5fc9d5862ce73614f59d57584f1585904faaaab6a9a7103c50034ac2b0bbc25a1254f532ac13ead6b13c0034a6ddb4eaf1ca6bc9cd73714fc90034ac2b0bc36f05fa6a1944fce7366b049dc2ca53ecb9a800f196ff147d4f0270a42bbc10017c64cc1c41b3c6001795dc1040000d2b97afec0f1bc54f2d8b064d4b408016264f000d2bc65bfc51f4024f2235e5770413c0016f17c61191b3cc32e62b08c306c11c0f75eb3b644d88c00d2b97f196ff147d00b1788e265e5745dc220586c02b384015ea7c55ef06620b0c62955deb156d7c30c4344f13c0016f17c64cc17e1b226000701f730,
  0xc2b0bc37976dc350140693c02c5fc9d5862ce453d551981964aa80faade890da6101e8000420d93a67c267a000d2bc6c2b0be5db70d40693f17f270d18b3914f36d67589684953eacab5190a43c699190034ae5f0ac2f0d6dc0501b1993e9a13c02c5c62cbf39cd85312759d62acab5b68edad198740b42c2bdfb769a68fd074172005586ea2e82b8b5e8519435e846400d2b19caf29ea0a7296334aa368c4ccea000d2b97afec04f035b624db04350034ae5f0ac2f0d6def06d93c00b17f2756198745cc0959d590284f12e9ad5435592aaaadaa69c400d400d2b97c2af0969456b07bf0c410d57b50c160d400d2b97afec0c2b0bc36f06dbc5b624fb052d0226a1d93c5604b5901b1d57219822cd335d67b6d613c0034ae5f0af164fc72f06da6a1d94518865f259414d3ccd358d653c0030ac3739cd93cd675851400d2b0b,
  0xe665a51484c0c66ada3f5aab54a959ea04fb29ac2100002c225ed2a0034ae5c02ad544b2809ea2b5001b86c1b50b63f0030ac2f0d59d59b2c4bdc334ea000d2b0ac2f0d009ac6b44f564095116a0e5b5ad400d2b9709bc36c1ad116b60034ae5e996bf1bc7b03c0c00d2b97afec0f27175d071e671f7ddfb7e887e6400b624db07c90034af1b0ac2f0d7a1b301719c5f5f09c29466981b10559c0b0257a5d876d7c00d2b97f1b0ac2f0d7a1b301406ad402c5fc9d7c6cad90552967f0c0b02576511da5e87696a989243213d99d7c00a64665a9b86c1b50b5da0000a0417b41400d2b9701406c65f77ed19c78876c1fa0c07152979043c90034ae5fc6c35b70d40501b1993c02c5fc97a1076d8667ddfb4671ea4db03cc30ce54a1ec0a0417b7a000d280501b1909c2b0f14803d19198675e9070034ae5df76bb1e46400d2bc6,
  0xc35aad7ef0212bfb03c900b175b4792087ea61795d2689c98ac806c1277a6d6b51573512c505640b025573cb111c2e56c9830d1ec6d4009c5f9c4400c44f284cf2001f9808ab7e400c2b0dad96aad6b50034ae5f5e6d96d5b400d2b976cc846d96d210005b47e5b400d2b97afec0f1b0ac2f0d6a80501b19213c9c5f5ed7c270a519a606c1f9055e96702f5f0034ae5fc6c2b0bc35aa01406212bfb03c900b17d7b5f1b10552967f0c0b0257a510792087ea6100628321c37a71b5f0034ae5c0501b19afec0f27177dd19c79b06bc301f94a5e410d7c00d2b97d79b6c85f87f710d7800d787ed7800d2b97184646cdb493f7a0098c21000d2b97afec0f1b0ac2f0d7a1b3f2402d7ef0e64841b15813c4b592bb8ce496a92aaf363cd7a813715b29aa0034ae5c26ad9af13466cd6330034ae5fc6c2b0bc35e86cebfb03c9d7ef0
]
private def stream1_1 : List Nat := [
  0x93e4e4b71c02075ead7cc3d94aa01983e144bb2434430f1845649ad1279c5b400d28620f02d0f402c5fabc7262bc8401d54a4e80a0d000d2b976d5b7ad4780156d4e92dd800aa716d0034ae5ebfb01b5c2b0bc35b36dc84d7ef06d86a1ddaab624f93ac1c712d020755f2a80652e0c3c6115adad4626d3ab65056e71aa0032fcd86fad4007229baa56a15b51ccbc60034ac2b0bc35b3e5db7211b61a87700b175f2a802567566bd13c4ba6b1cd9040a01a71bfabcbc626a8007229baa751ccb3115b646b2bed9000d2b970196d93c2b00a62d7c001947ccd8840034ae5c0501a4f009b26d881988261013a52842041ab4e4455b400d2b97afec0f1b0ac2f0d6ab5fbc084f2402c5d6d6c9571e4821f9b55e58a08b7a567a813c4bb29a76d400d2b97afec0f27176bf1e7e312c6df75e86c55c000280b59db20034ae5fc6c2b0b,
  0x34ae5daa60308c31ebbc1b76d5b61a8811df3277457120020d29bb642602803a739c60800d2b976d7197ac270afc61cc831af9d7ac00d2b08c30066de9a93c3c15c4800948b640ff1800d2b976d708c300501aa4c66d54cc02b6fc61cc831ad6fe75fabd9fba9487d31d71f08163e99608d0b76b7a7798150b0a60db7acae860907ac00d2b08c3133009b7a69b615c48206d9a6c0a1014af1800d2b97afec06d5aa6cdb75b709f1af06d86a20477602d85b2c14b4081d66bb329cd804a591800034ae5daa6cdb75b7096d7c6bc1b61a8811dc02a6d7c0984002434ce580b769c4e39c1d580001b7188346d0340034ae5db70140693c02f182b81a62c1c65206dbce676153c60034ae5c0501a4f009b620477a6d85098400254a028104e8420f5396d04518a9ef1800d2b976d5aa6cdb7212b5188786d03c0b43d6d86a5b434,
  0x1406a9319bc46b6cf0dc308088dd7c7402d320a4cea5c802b7131d0034abc64f00af1001b56a9807aef06dc6be65aa0034ae5ebfb03c900b176ddb61a8811dd73aa1fbc71fe21e9b9670c6dc00d2b97afec0f27175cea809840a4ef4944f321f1fcc9fad446faa5bb21c009669b7231fc26a97deb5d4488ccdfc1ee590034ae5ebfb03c90086a205fb98b1f09a517ec006d5aa601eb6d07320f2f7ac00d2b97afec0f2402c5c06c65b77edb641c3c6d1b40034ae5ebfb03c900b176dc6a204777edf761662c7887aa040a4dfa3cc6fcc9bbd46a97ec00d2b976d5aaafec0f2402c5f0ac2f0dad48520c786df5fbc1b61a973aa00959d59af44fa6b64c7026101febd251a0087c7c6f7e980001b56a980c31eb6087320c6b5bca694daa0034ae5ebfb01b56a980c230c7aef06ddb61a877cc982b616cb052d02075b339ca7182,
  0xb57974ce6000b0ac2f0d2b44f6ca6209b234e9b59c85817185baea859c10c7b2010a6372415aa43257141d4732763b0e7066ba0a8cad263231040e1134ca78be3628b44a20952ee18cac00394db38344d1000a228c25495001134510c79d130034ac661a86cbb86c00d2b19332328bca38bc008de308d4a38dc0022d391171e0034a009b29893a96a3b12737ce45e16462bcaeb61cd859e47570450553998c426d400d2b97afec06d5aac77c900b1ebc24f6d87320c6bcbd74c34806d8002064f93c00d2b976d71dafec0f271701aa4c675e1cc831af2f465f7c3027a971ed31af75c81c7800d2b976d5aac76bfb03c900b17d7b09c28806ddb60a721951f8c7b5e0006a204791ddf763185c40a86dc00d2b976d5aa18061192e5c76f0bc64f6d9b389b0dc74001a87e5fa4f0034a008084b6f10034ae5db56a86018464cbb54,
  0xc451f13d68ef2311a15d26e832927c9ce8a84f03b747d2400d2b19238ae2d90aa44e58a1f32ef4900291d24eb3aa8ea4400374e838f453a0003c4f0a4691000d935a158540043d0c7b5e92ede90034a6d80501b974cc02a69b5ce5d8ef82d0b026b854867f6003c465482c0034a6da9ae5d33981b5cbdd8ef85c8453a0280b637be00042bb298c636084400d2b38ccc51c1e4876e9ca62ddefbbe0034a98dc9b76c4612c50276963733171d80034a00b08c305712338b645c1785bdddb50034a6d80501b974cf2b00a6209b8dc265a6d63bc1c49ce7321678d0034a6d806017974ce60009d8164581d3399c98cc1c5403edbe367a98c5bb758de3400d29b601406e5d3300a620998502503101380293a9e8421705ea6339e376076000d2802616a802663726ddaa7517785c1785b635030016959f6028800d29b601406c669a,
  0x932b0034ae5ebfb01b601406a68290ac5d1688ef12d8b06b015c48ce3378e85c15152047026394a1d2b00034ae5db60182b1745a23a9af13a6cbf39d5f50d3f2bd265c6114a4a2af171c9cceb0d72b00034ae5ebfb02d8b06ac042ad4b9c70eb490025c6118d4a018725320e14a0034a6d80501a9a09c290ac58a6054e34746381157552a981511aa798d9f0f32b0034a01406c095d54aa611aa7cd59913b8d0034a6d8050182b009b581b2fce70715350b6f4fa795ca9aa76883e67d4811ab3f1000d2b976d80501a9a4ce60cadb5e345d1688ee9b39d5c2c16074c0bc4ab2ddab663732ec0b53a0b400d29b601406e5d330085d1688ecbf50d3d5ea9aa75298d622dbc1e98d2426f13351404654bc40034a0145dcbf50d3c06e5d330088e57aa6a9edb4eb49cd45011a3bd2400d280501ad5e5d330085d1688ee9adbc1f20,
  0xcbf09d5c6e1bf497214a612c4172c5ccf69d7000d29b601406caeb01745a238812132fce58ed5c6ed2402b76066185402676d7000d2b976d80501933980021a8811de6261426aa0097782dc2b0bc34a26c8104eb1e10a6372415aa583d446fcc6b00034ac6426c8c5c1785b8298dc801097d39115de00330ccc6fd46a9725c71002d0034aafec06d806a682d09c290af2bc2f0d2b44f98aaf67002ce6d8126c18eb2b0034aafec06d80501a9a0b4270a42bac26200ad8b06afcaf0c15c4877b38cde3a1605b151c454867c0b2b0032bce70996849f132b00059189c873c38abc00d280554950047c40034a6d806a68270a42bac1de1672fce750da34fd9f2bcac007203873dde17338ccc4ec1d9c77800a61c4c1c67779de0034ae5db601406a68270a42bac26200abfb02d8b0458cae9816f07153381399966ec20cec34b95c,
  0xe3800d2b976d80501b0dc230c16f19e2ed520533a6402ddedb9916163661e1ee84a4c949cc8366da9244836400d2805c641504c26c8c454e939c804282e9d3679c8d0a529e1b2f4bed0cb0374db8a0d90034ae5db601406c3708c305bb55336d402b6e9b77ad50030dc230c0a42bb558d0425e0ebcb68d4a122d50034ae5ebfb0006c3708c30290ac2771698b6ed8b078e0912e0ebcb695a3cdc3e120544cab3b5400d2abfb000501b0dc230c92457122d9e381de3800d2802b6edb0034ae5db6c3708c313300adbdddb59916163649054130993acac40109d0978456d400996671172b001b6caeb00af5cc2b0d2b6b5abf5c0034ae5ebfb01b601406a6b2bac0270a42bd70571214a6226200ad8b063a711c8d8038acd32d7000620581ddc463868710001688163988000110415352800d2b976d806caeb00af5c98aaf00ab5,
  0x6279c59074685a0bb4314d691ba12932b2649f278d3443a0f78b28e46e910034a2b8b642d0aa4691002601d1e2148468ee6c0034ae5db6bc32fce750d3c5a23ba6d5e9a09af1925339b2acab5d120738ef04ea9814562a74b8546804592400a6a5c0fd2ede01913984ce06e9b000d2a49ab00ab76ada7e6374442bb26c19a490029a9718d102db763071b958ce04e92400d2b976d80501a49180611932ed730d6cf2f17859c19330aeafd7000d2b976da4918061b972e2007dcc05ecbc47d72231b2f168f5c0034a01b08c329ac085752ad954d8d0935c0034ae5db601406d71b317c63c3708c33305bc6c16da34ccd9b6e4977a490034aafec0c3708c30290af8e63410926d8b05390ebcb68d4a121a30034a01b0dc3002b6a49122490034ae5ebfb0006c3708c30290ac27716dbe3ad8092c14e43af2da568c3e1213254c0f,
  0xcbf50d3d2898ef3b6133b041b4b132e70310c1974b846f315bbcc006daf0cbf39a6a63762db0240b1bb075624313af306e601d1e21484654af30039cbcef30034ae5db6bc05a23ba6db69a09af1f005817333c1d5813b382042d746a8b2184b27c00034ae5ef0ce72fda3676d85a23a9a09af1926914cd2cc625c746cc20663f0277a7a7419c45152ec4b997de04613b35f0000d2b976daf0ce45a23a9a09af1a4533cbf68d9d2cc625c746cc206638d307151db740454b819619611d01df03c00008ea6234ebc14e7264076340034a098400c66306f9c68597b0846b0d5bc6000d29b6bc339cbf50d3c5a23ba6d5e9ae5c26bc691ab00ab76ad99263746a605081a9e3415318686eca44005627313a340034a6daf0cbf39d434f1688ee9a9a09b23e5ef1927179718d102db0240b98dd8c1e641b958a62a613b20a9e6cc6c1b,
  0xd17402764c0034abc32fda3676d85ae9b5709b97bc63c9de9e63674ab054ab5d1204667303e68597b0846b0f35ef2c30034ae5db6bc350d3c5a23ba609af108823992a6a9cc48f1d12053bc1c54b6da04b8458f000562731313b0034ae5c5a23b1c09b23bc2f1088230fd2e4ed39c5edbc83075604c9ce3c204463d712ba0ca49f274aea1374e348742d17402763c0034ac70ed4af47a40cf4ac00d28c42ccbfcecc40034a238ae42b42395f38a096c4800c48f5858f50034ae5db6bc05a23ba6db69af0008f305817333c1f515604ece081746c84a2c972584aa6a8f3000d2b976daf0ce45a23ba6d5e9af0008bceacb32ad98dd1206114cfcc9d234f3000d2b97c1c5476dd0f3074199c71d4394cbcc001ccbb039697cc0034ae5c0802a4abb2111d2110034ae5ef00225c636f3bcc00d28020213302000d2b97afec0bc339,
  0x42800d2b97afec0bc2c374674c1c5493277a78667303e0e5a59d0007442208edb586d8062c162d2e1d16a71e4c002744ec229d000d2b97afec0db6c8b258d088234ee4ac1c31b6ed84b2c1b0c00d2b976daf0cbf391688ee9bccc7026c8ef1b0c5817333c1d5813338205d13d4400fdc94252c4b83108998a169fa7846e72290e5a9374db36b208a1090034abc32fce45a23ba6c7026e5ef11605cccf075604cce0813d43fdb6c8b27179329e63f1b858fe8410966285a7c46e72292c8b32ba1d42400d285ac7026c8c5817333c1f97bc2f12395813338207170c6ed4db20c9ae82b90942b12d0a283dc962662d42400c8c5817333ce32049b2649f278c692a2e8dd10a4c9800c8cdd38ce8d20eb3b4eea4a920034ac728da2cb339742a3400d2ba609b230ff17088234e64c54664c804631312ba0ca49f274aea1374e348742,
  0xccd56a9da16803e1152e97b1702b2076e630718a518740c6608e31b118b4ba1253232832d0136cb2a80efcb746a3ccecb400ecb4345912ce9010034a2d0b72bb3f2d000d2af0e5ebfb0210cbf68d9f39f32620997ecdb09d5e72c1c544fa9e63445ab2ccab663747af19939bb37865c4c11b354f800d2b97bc2bfb021098826b6d334b3187446663018075614f800d2802bc6d8b06100034ae5ebfb01b6bc32fce45a23ba6f331c4253e1605cccf075624313338205d14a1c90ca40688160c5511199f0fa84a790131216c94fe840d126d0ab612cb07cc0034ae5ebfb01b6bc32fce750d3c5a23ba6db7ccc71099d06e205d1b2128b25c96342208e6492aa631031a9d3e8f84c54c4667c3ea1054e70185850185b253fa103449b42ad84b2c14f8008761e8709b26c003e1018410100342d00e238800d288e2b90ad08e5389f3,
  0x5a71bb1874a16830c44e4b23855b172d046ba125321012ccb2876c600272c1d8a05d565344e119e3b1800d2b97bc2bfb0210d434fc729b09a72c1c541bc5bcce7ace353d4840133bcde156a9a654baa8a9c1cc5cb4aa5a162ae80c474494c86429911b1b404b32ca1d64000d2af0e5ebfb0210cbd7ea6e72c1f36db53e744667318ab1ac7db1e3933c1b1c00d2b97afec0bc210cbf68d9dccb1ac7db24ca783e2e017cd55613a4c0034ae5c26b203fb258d08adb4b93e0034a6daf0e5ebfb0210ce7cca6a6209b2d1605c61733aa307d442daa7387244e147af563b4cb400d2b976daf0afec08432fda367ce7cc988265fb2dad46e1bc6ac2660747181012c40f2d0034a6daf0cbf39e5ebfb0210f329a988264f85bce04ecb709968498e19565c31cb400d2b976daf0afec084350d3e620985ba6b3813a729e954de307152a6,
  0xc931b0c52c557422dce93161e26f3b270f74574087800d28ae2c9550034aafec06daf0e5e10ce7cccb71c5f908c2456126b5cdb6f16f6ece19509ac1976d8c8317cf5adc55ac0b94c73f0719b33c03b152e99a1555ba0b2b3f75dd373dcad0a40bfcef3c3a5ac0034ae5ebfb0210cbf3616f6fdbb17b22c953d50c1d4dccf00ec417a798a1d2852cbb2cf741448c13a5eecf400d2b1cc6cb32ca1d2c800d2af0e5ebfb02105fa3b65597b2031b263853c4ec1e835346605d8a65400d2b976daf0afec08432fd434fce7cccb71ca6e7209b07152c716c6fcce7ace023a7845b1b155537855aa64ba5ea9f17028b468538c6c1762874a0d082ccb2875080034ac7320ba2cfdd774dcf72b4290314bfcf1080034ac1f1bba3288769030508cfea0396900034ae5db6bc2bfb0210c729b09a72c1c54dc05bcce7a1bf3808ecab2d90,
  0xce0519c309d63b608823bad87a7ed8aa2c1aa52c4b9c80c4456b5a900307a6d58c8c4e345e39c000d2af0e5ebfb0210cc333c1f69c7324c27a3cd0d1c8dc873ec40e6c5681870c823915a00021483cf73440018b3018333c1e62bc98585c18565a90034ae5ef0afec084330ccf07a6d589e826c8e17c721483cf722b24cd2701301c48b388a57d2ccdd1a9d13d4400fdc9345a9c80db8a0da2452c874aec9000d2a9a6144eaa3380b6170034a6db5cbc32f183396b05817333c1cd3c2456126b5cd94c53f38d66acc5758ab54c0034abc397afec08432ff332d6d9ac17058ccf075627a08cd3d646fce04cedb5834c00d2b97bc2bfb0210cbf39f332dc71b66b05817333c1e9b5627a09b2308e0fa7b2411736db44cce02daa17c1a9d13d6c8102c97258f0e4d3c6e173fa1ea1450e71a98a720374db556284b0da34c00d2b1c,
  0xce273088169de6419f777893011d4c99400d2b976daf0afec084308c305ac615815c4d13315a0e48cc481dac581d36aa61df9c447b3265f2ec40cac5685610c7774c1df0034ae5ebfb021016a480983f65e650c4164b264dde650034ae5ebfb01b6bc210c230c16a9a15c48b6718cc05cdded8b052c5325c746cc20663cdd51151970beec4c866076e3c60005469805036a5551000310c19853000d2b97afec06daf084308c305aa6857122d9da3b9d9c5cdded84cec14b14c90054c61970c42f745487301db8c66c6000ccb371ba400034ae5ebfb02104ced8b0718151d165c2f731321981db8f180034abc397afec0841b61695854698066390c94c901a2050319714c00368d9d4c1b881cc9d1c614c00298cdf18971d1b326361baf1d04a7894c0034ae5ebfb01b6d72f08414c178591885dcc33318307d45a9c71a0d646f,
  0x15ec899717ddedb14a645867763730056b9b278719f6dba2e5cbb01cc4c9ca84799e86d863d152ba8eeef5576100210c3057b612cb04310c12e08816de277ef04d65e8311c66cd2650034ac230c16b6bb2377b6e645858d05815ae6c9db731d846eaebcb1032b14800d2b97afec06daf08430816b18daddfa6151b612cb052d995d120673088160667714b38a54670cb2e8e447a5400c22409c467789cc148470bd9714800c230cdae9899431b8e650034ae5ebfb02f0841b6c236bda95154400b612cb052c001a269432b8c00d2b97afec0bc210c230c6db6b9c777b6ed99dd8d11c67ab3bb54400ccf381ba710034ae5ebfb02f084308c305adac261003f9953ecc36d9c6ccda9304b94c088479df2e19e650034ac230ccc377b6ed99dc4719f2eda8001605cccf6b0034ae5ebfb02f084308c305a098404fb6dcc6711bacc,
  0x9b9d9745cc1deabcd75476400d2b97547611013476400d2b97afec0bc210c230c6db6b5fa72a6c577755374466629cc78eaad52ab54c00d2a10c230c15e9a99440ddedba195e6345405acca0f2b1dd530034ae5ebfb01b6d72f0841a9c230cdac5a19318a54a9546d84b2c1c7d2dbb36174481cdc54764661d38b5fdc70882354d2e9916111c330ef87685d0ba0b20bf2049f28e199f82ce537b233d28b8810f88000cd5cc11c2f65dd90034ae5ebfb02f0841b6c236b5452cb62c1bb14c0c0474b8229dd8d19eaccbbbbd8400cc271bb000d2b97afec0bc210c230c6d85ac631cdac57d85d1a00811337855aecb612cb071f4b52e05d8b198745fdd971c3b7432082ca983a093f8a90034abc397afec0841b6dadd1ddedb9dd8d19acc7318b05eec4ea4a09aec0002fbb03e502ec0034ae5ebfb01b6bc210c230c16b18dae95,
  0x1b66a7084585e167336a400d2b97afec0d72f0841a9c31b6c236b8829b09916180611f72e62b5411eaaaadcc691515312c45800d2b97afec0bc210c230c6db6b9ca9b099161f44015e9a77665d4f77d4961aa017aa63b6905469000d2b97afec06daf084308c336b5fa72a6c267645bcc3b9cce7abb29ad4c23d49952792c4b743de1564baa805c45aa58af5466a0c54a184264c4736953314e745912ce9160033e7c0e739c00c8f1fc80dd368db8a0da0004dc57430034ac230cdad7e9c85bcc3b9cce7abb29ac731702938c6d5564066a0c54135562d2e8494c854cc5874c1cfb432789e0033fcf11254c00c230c629e305c475594d131900034a6daf0c3308daf97afec08417e9ca9b09b6f16f30ee6eca68400fe8615190a0f6e1999578c4765400d2b97bc2bfb0210c230c6db6b5fa9b09953546ec4b46762aaa05c1b,
  0xc2b0bc37a8566ca13c4ba0343cd468dbc00c2d5813c4b78ebc0034ae5db6d72bfb02f084253c2b0bc34ad6cf2fad73618145dbc5bce558a6e72db85313c261616478e9aaef63af1a7b203fb2567bac224bb630034ae5ebfb01b6d72f0841a96cc5f18d6f89b08c333016c6c5fa535fed84b2c1c7d2de2f1b7aafec702399161b6787120472cb2ee192046e1dd01f527e5300308c312d45afe3d2d9075320bd9764f9c0e73274874bf800c230c12389580183d000c230c4b72e11ed9075320befebf800d2b976db5cbc2bfb02106a5b318d6f89b08c305fcc05b1b17e94d2cb62c1c7d2de2f1b5fd1615f4356154de1564bb8705fcb749d02072062e0b1d106d8390c70b23d1972f52037a1d3051e7a9ea0033fcf0bd2f400c30473d2de4350f439f53d000e253265f90e40001143bf2fcb00308c30304b8220656015c4853116,
  0xce72d6b049dae69c1c23ed9ac0034ad8f2fedef0afa9b34c262007d5d177cdaacd5ead6f87993d8a73179aab78aac4cd53bb34c00d29b6d8fb7bc05ae9bccd988020b655ddd1afabdaf800d2b6301bb798826a4c2cc2449cdb391f7b70034a6db6301a6209b230142b9542c40e7a0b000d2b191705b402541ab208282c0034a6d80501a620982bd8e55e5d2d0440f4e18c100791d10340c00d29b6d8f2f0145a23ba6d5c2c0a606c1f6b401771b881d2733b6fb79d87ad83b70034a6db63014061688e980812082c400580b000d2b97afec06db5cbc21094f0ac2f0d2b5b3d8c5e16462af17ea02ebb612cbeec1c702208d2d4b987c6c170c1ad1585559450ccb31182fa604c48370f2ca1db98c1d8c0083e14294fc8360d001ad5a845721ad0034ac2b0bc37a8566ca13c4ba0343cbb351be800017e62b6f0741861d7e0034a,
  0x26f41282e70034acc333c1e98c8187d46a8aa5c8c8f3462ba3344f205f1cee15d057a30034ae5ebfb03636d9a81785917733c1f69e7ef09c309c92c4b15735d9856c9a0b612c19ac1745c00c5a0001c8725c7103240034accf51a7d8710aa8726a985c00d2b976d9a81785917730ccf07e7ef0a6e7a9c9580988085f1c08f241bf389c04c5f5b29c000d2b97afec0d8db66a05e1645dccf07e7ef0a6e7a560269c88085c23c91754b17dce02daa173199d170031c90005612d1344c13b4359e830fecc1992e5f4195f400d2b636d9a817859ccf076c80a13175ce2a80b5750034ae5f636d9a81785917730ccf07d44050182c98985e7f0909aa84ce60aa6eb6f1674146f1a9bb6e431e7c00d2b97afec06db636b002842d80a42bb0693950582036bce707124466a03c0e1c96a000d29b6d8fb7bc0d3c26b5cdb5916c7dd6338,
  0x746c120693cd447d8400d2806a68571214aa6800d2b6395b08c31b6dac5d16b30ee733bb29a1b8065e4a905b7820bbc135e479000d2b97afec06db636a05e1645dccf69958028402bbc1c801ac40e2c54c97603e560034ae5ebfb03636d9a81785917730ccf07e7ef09c3091e7591f46fd633896bb6baed84b2c173e560c1ad958000881a615cf0034ae5ebfb03636d9a81785917733e7ef09c30968080c42d84b2c173c79745c00c4790034ae5f3462afbdeb1c73cd1c8dcf0034a6db636a05e1645dccf07d479fbc270c25a02017474d77a6049badb25669f61ea8aa5c871c26e8c799571b05c195e603c411a1544e793100005e16733c1f096ca9f1083f5964b4691a00203814d680c00d28591745eccf07c2720c5f23ab2add635a83e163dcd62b35bb9cdd2b8db8b2e846b297da8b390a1a391a0034a17b30c5ee7d0aae,
  0xc2600cd8661f58ace4499a2939a707b06d8028d85354d0034ae5ebfb03639596f78dd40b1741b06bcc179ce29b9ca7ade026c1f431344c13aca0ff36707700c6cb4b31702e9e5a41958135557b3b2c006db639596f78dd40b05e16f2f400730b0000a42b975d40034ae5db678c0501a56cc0735bf635e7384007d04133b73097565a542eb12459ce42c0034ae5db6d8e565bc0501b30a6e729e826c1c0f95733ef474b7000d29b6d8e565bc5d1688ee9b2f5df571ceacab5005e6f05d3781b343ce1e30034ae5ebfb01b6d8e56c236b78c02842d80a6c1952560036395b08c31b6daedca6c2c0982b5d29312047775e319c74cc2eca0c6e13579de1e30034aafec06db6395b08c336b1745a5deac7929abc17419f61209d1ab757cd047a4dd409ac112ad88fadcb7000d2abfb0363959b61745ac236b5de9abc3182a551d86d8,
  0x8b0c68e9b09b2395320ddc6c5d20ac67770034ae5ebfb01b6d8e565bd3408b08c31a37529b9c8269529312047cc2dccceec9e87316579f37431344c9203f704314b3170280bddfb1ba125cab2832d242081656c1c500e8d193530cb37d5f03037700153e84c330c00c8344a80ef3b346d18005a160064820034a6db639596f4d0221745a4c06c5d1a336405400821e873956e568c00d2b97afec06db639596f4d022c230c16977b3330bb07340179bc3cd05343136649200a4c2d80c430b05c14c000d2b97afec000a10b6029b06544d000d2b97afec06db639596f78dd40b1741b06bcc179ce14d16733c1c519ca989a309ebc494d17759c7dbac2206a9db612c5d81cb07bd4c8660bdc008800ce333c1c510515d6c820b612c4d2c108959d0c310c1c14d00061d5d0655d0034aafec0d8e565bde30b1741b3301ad79ce2cb,
  0x66805cc66a00004b52e0c1ad1565a1406a59475d5800d2b0ac2ef0af158d584f12f55592aa05eab5cda719831702ab0034ad8f77c2b0bc35b62b7201605cac2f06caeb61e8056567aa35613c4baf755726831fb6410826af400a4e57126861083d105a6108005ea830641715565a0c00d2987aa29b7756409b51aa81795657aa6ab1f9c969c4172400d2b97d8f77c2b0bc35b62b7201605c01406988260ad2d956eb1f967ac105ac0006db63ddf0ac2f0d2b6689c8491c32017b200034ae5ebfb0363ddf0ac2f0d6d8ad752729a0491c059c81745fa0a19ad84b2c1700310bdbe1a17973d5913c4b69f200032fcdb391c0700030bc367275174c29b25f987bac665657a13c4b06417a0d651560a0034ae5db6d8f77c2b0bc34ad75298c82729a04901406c666098933c8e0a1a90041567bac59cbf391c3200034ad8e565bd34,
  0x5626d13c4b592aaaec1db516769c140c12e56000c2b0bc34ad16e989a2725d0491ac705e45961ed84b2c14b4195da520c98a5656713c4b052410ec39705a70c43b000230742f629c01998a0030ac2f0d6caeb61d590644b7557acd46661c001785bcd85b0034ae5ebfb01b6d8f77c2b0bc34adc7c0501b1b1c458cbf050440f6c94f58932b61331184b0f2c1df94f0034ae5db6d8f77c2b0bc34adc7c0501a689c9d4125331c05920eeb41567c6c00d2b97afec06db63ddf0ac2f0d2b7201605cac2f0af6d84b2c1c7e934b6ab12470a01c00c42f6fafac6d5913c4b69f1f0034a4b71ba4c4973d2e6b455d587208d875ed8305c684c965c70c414208c3cb2876e63071b0020881ca58200008c1d4c82300055cca5a1406859475d5800d2b97d8f77c2b0bc35b62b720162b0bc2bdafec04b2d8b052d172aba4c491fb32d59cf,
  0x1120195dbc1bc11b1184b16570000902d7610400d2b630a8280953601b17cc1b31804118865e880fa7c445646dcceebc1e4556400d2b970a02ac8a9875307cceec16478f58dc0dd590034ad8c250a02a4d806cc350d3f391046dccf078e84911a065900fa7d5e112a6a7aa7027d661b38b746f610410034ad8c2a0a0254d805a630715041f1049b6d6997c111129f10400d282a01730da367a6307cceecc244cb6e5f9d8441d0b8a7fce03c410034ae5ebfb01b6d8f77c2b0bc34ad16d5900a104d2d809c290aef0162c18e80669d2e0e9bc721c21ad7b0440f589374c84612c41dff63000240796769c00d2b97afec06db63ddf0ac2f0d2b45bc7d4fbc03b1c458cbf0520db2b612cb05581f8310bc235644f12da756400701bc7047e5aa5a1f800d2b97ddf0ac2f0d6d8ad16d4fc7ebfb0363bc03b1c458cbf056c92cb62c1,
  0x6cc602005cbd7071972fce750da054b174fd9d5c9da9ea988111043a9cb8371b80ac670f1a20394703800d2b630942ac88284d806c5e576cc60170807f96418865631fc222f51b585024a89170910d674e410bd400d2b97d8c250a02a4d80501a572005c8eb2fce46d1244681a435900f4e95e1129e02586b75ec61040b91640034ad8c250ab220a13601406c5e576ce98c1ec4750591805e1898c7f2aaaec0f4e84491c54f5af9c1078c277ad80600034ae5c250a322f5af8b53d60034a0aa98cbe5fda06011367ce4b8150600034ae5c250a322c5db30240bb6ec56153ac24701647811062632aaaefd6be2d4164006cc609026ff5837f5800d2b630942a0a13601698c1c641972fce750da054d3f67b165f5704410ea62e139a9c2b041a25a709b1000b6f00126c50034ad8c250a8284d806cc1599516f1b733c1f6910645,
  0x23a81849ab000160765c2ad0034ae5f630942a0a136016764b42b6ce98750641972fce7501534fa5a5f5704410ea64baa7041a25a709a5800d2b97d8c250a02a4d80501a764b42ba6307ce454585470f03873b33a59c30686919d2ecd98910f57ab1d0ab696000280a82b75298c1f2f51c381b874239ce909a5bb01a1118b71467738005c16e1d0740000facc1812561584000a02a0add4a63071688ee984ced59966d8e0dc381d1ce73800d2b97d8c250a02ac893601406c671795e769507f2005c7f9191a4677f088231f81d86a6c03710d9a9480991707bdf31cd44c9d8006c252619840e9dab325a94800d2b630942ac88284d80501b1795db318080171febd707038599db606155c04d3910e9e1898cb8276001b31d86d7f72f230627f2760034ac8b176cc0916585c84767f4590034ae5f630ab220a0254d805c5e57,
  0x324b02ecbcd14bd870a0ca800d28b52ba2224cae0034ac6717205fccd6f8230a7131e99438a29c002016fc236b7f8761b5fdcc39d230677f39d0034ae5f63094280a936c66e0c307c9759817e23cc1e61b1de66000d2806c230c9767815c4852ad94dc0f0fd8c660621125f660001906597c434e4104dd8d1687c6e0404a07c0034ae5ebfb0363094280a936014069d92d0aee0f26541636b170805bf07d473081aacc248e616a8aa5c2728449159d0618c1997a045785886f12b379d44eb8000d2b97d8c250a02ac8936014069d92d0adb3a5880ab56157062196f2a6d85c252228b0f0412e10e45b83077fb6bb8000d2b97d8c250a8284d8059d92d0af2fce69ed42ac11043d3f604b95c042a65a6a7c25a257000d293601805ab561ce462196f26141858400d2b974d8060152d0aeadab307d836bccd615b94719c3c6c561,
  0xb6d982016fdadfee5c65e7732cab60eaf3319f9b6c6998ee9c12047e24f3045605793a43cb0ec3928629c0034ac6708c5c805bf6b7f8ff3fa1c2ba18864b02ecbc233868ace62c0004350f431ed43c00d2b19c5cae86618ba11c2f3283268986400d2b19c230cc5c805bf6b7f8ff3f9061308c7a4ae860b02ecbd870e687000d2b97d8c25c88280a93601b19b8308c3317b6d982016fdadfe1979dccb33cab603fdfcbdc882332e7f481373350dc4315d60598aa99fab67c2bc8e9c41bb0e4a1843d0c8a1ef477ab0034a2c392e4800d2b19c33173fcfe131e92bae8b7aee419060034ae5f63094280ab224d80501b19b8308c3317b6d982016fdadfe1979dccb338ea0690c4811f893cd6003d5e4e813111399843f205387b32b0f5a63f8a719f7be6f2a4350f431edca800d2b19c230cc5c805bf6b7f8d4c508c2bae88632a,
  0x5beaddaf33d81705c481b31374a1b1b91b819f310dd6e666b313047cd5a50034ae5f63094280a93601406b8308c32934b42ba6c651f0f4539470e1a5111c51b19b168691d3336940017c6ccc06c0034ad8c280942a4d80501ae0c230ce5e934b42b3d14e51c3866fce19c66cc2ecee44d9d59b0000f0614e53800d2b630a0250a93601406b8308c3397a4d2d3d30253ad954818137cef3800d2b97d8c250a02ac893601b19b8308c3317662939504811f895bf6b581192a9af7f721a4c00d296fdac807f87619b337f32e1a4aaf20aa0034ae5f63094280a93601406b8308c3317b6d982016fdaf2aa6e780ac57122ec52a3b8e937d80401dae4639980034ae5f630a02ac88254db19b8308c3317b6d982016fdac65e7733cab60eac676c69cc842b0f1fd51c0facd5ee7ab7ca800d2b63097220a02a4d80501b19b8308c3317,
  0xc2b0bc3698040626c058172eb4b42bab0706307120f058041103d9d5884bab000d293601406c2b0bc3410bad2d615cf0612e633800e84b709621ec1163000d2b97d8c250a02a4d805b830ac2f0da623a040622b64d6b9b20244412470215b00dc436684f12c7bea72eaaabbb50716c0001ec665e87b0034a097970a1ae782d41a576b5000d2b970942a0a1360164d6ca0690e554e881113c36ac440034ad8c280942a4d806b830ac370ba623a041b3100491c0621958caaabb06185162d418800c2b0bc348b59c430413904000d2b971b478b52f8b5000d282ac8b0ba618c1605c61762ae522062bac8c8b72844ae800d2b97094280a93601406c2b0bc360690d2d6c93a1119d6ac4f0fc409e0ad210646e0400034ae5ebfb03630942ab8308a4da5f2654daee00034ae5f63094280a93601406b8308c32934b42b81a9b191a5
]
private def stream1_2 : List Nat := [
  0xc1d69c307c0912e0dc43665c51b330b21705c56e2041f538181204757f351307c0034ad8c2a0a0254db97934024b843c32bfb02100ac37665c501406a6307cc05a74302b22c9b200019c66cc2ecee44d9d7300034a01406c0b3411c4a54b020034ad8c280942a4d80501a98c1f0ce5ebfb024d8402b0092e0dd99db44cb26ec62067cdd8bcd454acc47b2400d2b97d8c250a02a4d80501a4d00abfb02100ac64196986cf39153175c1712041f4dc7f4b9b8091285a7095a400d2805019700dc43669c51996eacc46cd44e131681fc00d2b97d8c250a02a4d80501a4d00865a63076cc64ce45416ba623b6d1f0244b83710d9a715d0132c8bb2c919d88cd58b11ab3c5c00d2b97d8c250ab220a13601406b830ac2f0da6010189b0ab24dc5db2025af1feeb5e87693400d2b97614766bdfdc85af0034ae5f63094280a936016e0,
  0x34ae5f63094280ab224d80501a4d00abfb02100ac641947c5bead10f08c336bccb335c17107d374a1b1b9066cc5845ba12c94fe7f9b10034a4d805018025beadcbf39595705c48107d370e8a2a7b0910d286e0430034a00b2fce5705c41f0912e0dc430e99a13336f2928124565403a001b1b9066ce3ca13968f2800c244c4a3386c6e419d845b81813000d29360140600aaddac5ce988ec1d9c8e84c11b386201e07c1159586f1c1859400d2b97d8c250a02a4d80501a4d00abfb02100ac6419698
]
private def stream1 : List Nat :=
  List.flatten [stream1_0, stream1_1, stream1_2]
private def exports1 : List (Nat × (Nat × Nat)) := [
  (983, 0x810000000040a000000000, 0x4020000000000000),
  (749, 0x41800000000000000000, 0x2000000000000418000000000),
  (183, 0x10000000000000000000000000000000000000000000000000000000000000000c21082004200, 0x10001),
  (987, 0x402000000002602, 0x800000000000000),
  (289, 0xc000c60000000000000, 0x60),
  (833, 0x800100000000901000000000, 0x1010000000000000),
  (167, 0x4000c60080000000800, 0x10060),
  (272, 0x118c000001040000, 0x0),
  (940, 0x108880000000900, 0x82000000000040),
  (734, 0x10c000000004100, 0x2000001010005),
  (138, 0x41004100, 0x800000000000),
  (905, 0x400a40000000000000000, 0x2000000000000000000a2),
  (932, 0x12080000000000000000, 0x100000000000000000007),
  (141, 0x0, 0x802080000000000),
  (172, 0x0, 0x802800000000000),
  (662, 0x40001000000000, 0x10005),
  (601, 0x3000000000000000, 0xa0000000000),
  (948, 0x1100083800000900, 0x2010080),
  (980, 0x8100000041004100, 0x2000000000000),
  (979, 0x1104001000000000, 0x2000000010045),
  (638, 0x82004000c40, 0x100002010000),
  (174, 0x4000c40, 0x40050000),
  (136, 0x104118c000000000000, 0x0),
  (611, 0x1000008810, 0x802000000000000),
  (977, 0x82048020000c0c40, 0x500000010001),
  (896, 0x840000000000000000000000000000000000000000000000000004000108, 0x800000010045),
  (511, 0xc204800000000000, 0x10180000000000),
  (245, 0x10e000000000000, 0x10000000100001010005),
  (468, 0x1000004200, 0x180000001000),
  (469, 0x1106001004000000, 0x10005),
  (978, 0x1000000000, 0x400000000010005),
  (517, 0x90000000900, 0x2010000),
  (523, 0x48606000004020000, 0x800000010000),
  (659, 0x68406000004000000, 0x40840000010001),
  (512, 0x9004000000040000, 0x44000000),
  (649, 0x1004001000000100, 0x100000000010005),
  (458, 0x1000881004000000, 0x10200000001008d),
  (11, 0x1000001004000100, 0x102000000010005),
  (474, 0x821000000000, 0x21010000),
  (947, 0x830801040000, 0x280000010000),
  (591, 0x6020e0000094000000000, 0xb00000000000048),
  (890, 0x94000000000, 0x20000000b40000000000000),
  (151, 0x9000001004000100, 0x100000000010005),
  (550, 0x1000001004000100, 0x100800000010005),
  (204, 0x7000e0000000000000000, 0xfe),
  (912, 0x1000411004000100, 0x100000000010005),
  (841, 0x1, 0x0),
  (691, 0x828402040000, 0x20000000),
  (690, 0x820400000004, 0x48),
  (767, 0x802400000004, 0x4002),
  (127, 0x801000000000, 0x2100000000000000),
  (12, 0x1000940, 0x20050000),
  (736, 0x891000000900, 0x20050000),
  (257, 0x6008000000004000, 0x8040),
  (2, 0x6008000000000000, 0x8042),
  (3, 0x810400048104, 0x20000000),
  (116, 0x2028000000000008, 0x240),
  (403, 0x4002c20200000000000, 0x20000000000000000),
  (751, 0x10c, 0x2010000),
  (732, 0x881000000000, 0x2082),
  (583, 0x821002000000, 0x20800000),
  (863, 0x2020000000000000, 0x30000000000),
  (695, 0x6028000000002008, 0x2),
  (715, 0x881000000800, 0x2080),
  (788, 0x20006800000, 0x100800000000),
  (366, 0x801000000000, 0x500000000000000),
  (630, 0x10800000000490c, 0x0),
  (434, 0x401000000000, 0x404000000000000),
  (887, 0x81800000908, 0x1000),
  (295, 0x881008000000, 0x20800000),
  (165, 0x611a00000000000e, 0x400000010000),
  (124, 0x801000000000, 0x2080000000000000),
  (255, 0x1184000000000104, 0x8),
  (974, 0x1c0408000000900, 0x2000000000000000000000000000000000000000000000000000000000000000004000000010000),
  (52, 0x340200000400010c, 0x800000010000),
  (280, 0xa000e000000080000, 0x10000),
  (260, 0x9004000000000004, 0x8a),
  (968, 0x6000000020006, 0x100000000000000000000000000000000000000000000000000000000000000000000000),
  (920, 0x200e00000000010c, 0x400000000010000),
  (770, 0x8206020002000000, 0x800000010000),
  (693, 0x1006428002000000, 0x8010000),
  (935, 0x40000000004108, 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000010000),
  (574, 0x3046000010020000, 0x0),
  (297, 0x9004000000000004, 0x4402),
  (562, 0x100640c002000000, 0x8000808010000),
  (504, 0x1061186000000000000, 0x1080),
  (241, 0x1000940000000000000, 0x40000004400000000),
  (784, 0x1061186018000000100, 0x1000),
  (433, 0x418000000100, 0x8002),
  (342, 0x206000002008004, 0x400000000010000),
  (131, 0x408000000000, 0x1804000000000000),
  (862, 0xc02418004000104, 0x1000000020010008),
  (867, 0x2c2004800e000800, 0x400000000000000000000010000000000000000000000000000000010000),
  (692, 0x4000409000000000, 0x1000000000000000),
  (51, 0x2c2a00000402000c, 0x4004000000000002),
  (965, 0x240280100c020004, 0x400002000008),
  (506, 0x240600000400040c, 0x1200000000010000),
  (134, 0x202e00000000000c, 0x20001000000028010000),
  (752, 0x2060004, 0x800),
  (590, 0x908, 0x3200000000000000),
  (797, 0x1045104, 0x800008000000),
  (566, 0x180000041c40000000000000000, 0x0),
  (274, 0x18400000000, 0x1000000194000000000000),
  (161, 0x2020408000004380, 0x0),
  (488, 0x85800000000, 0x400000814000000000048),
  (231, 0x4080000000000000000000000000, 0x80000000000000048810000),
  (908, 0x10000000000000000000014c08a1008080004, 0x240000010008),
  (840, 0x80000000000000000000000004a0000004000006, 0x2010088),
  (963, 0x828400000004, 0x8),
  (686, 0xc0000000c000000, 0x4006000002000000),
  (44, 0xa420801004000000, 0x10000000000000000000001000000008010000),
  (477, 0x808000000004104, 0x8002000008010008),
  (329, 0x900400000004, 0x88),
  (391, 0x400000000000680, 0x1802000000000000),
  (451, 0x400000009080680, 0x1022000000000000),
  (810, 0x7000000020007000, 0x8000000),
  (730, 0x882000000000, 0x4002),
  (619, 0x1500110006040604, 0x20200000000000),
  (244, 0x4000680000000000000, 0x80000008800000000),
  (314, 0x1100090000001908, 0x8000000000),
  (225, 0x100100000000905000000000, 0x1010000080400000),
  (154, 0x40226420000000000000000, 0x0),
  (527, 0x2020004, 0x100000000000000000000000000000000000000000000000000000000000000000000800),
  (179, 0x802000000000, 0x200000000000000008022),
  (317, 0x80000000000000000000000000000000000000000000000000000000000000004180882000000104, 0x8810400),
  (177, 0x200020000000000000000, 0x100000000000000000600),
  (340, 0x20000000000000000, 0x100000000000000000602),
  (208, 0xc000c60000000000000, 0x6000000000),
  (575, 0x2000302000000000, 0x10000000000000),
  (331, 0x900400040000, 0x880000),
  (874, 0x802000000000, 0x102000000000000),
  (624, 0x8000902000000000, 0x10000000000000),
  (738, 0x883088000000, 0x1000000),
  (299, 0xa000e, 0x100000000000000000000000000000000000000000000000000000000000000000000000),
  (747, 0x8000903000000000, 0x0),
  (399, 0xd4004000000098c, 0x500000000200),
  (338, 0x800100000000803000000000, 0x30000000000000),
  (834, 0x6800000, 0x100800000000),
  (217, 0x0, 0x100000000000009090000),
  (277, 0x800000060806, 0x400000884200),
  (911, 0x6008820006060c42, 0x400001000000),
  (188, 0x800100000000803000000000, 0x30),
  (243, 0xc00, 0x400400004000),
  (699, 0xc40080000000908, 0x800000000000),
  (878, 0x440000006004108, 0x8800000010000),
  (381, 0x8d60000006000908, 0x800000010000),
  (428, 0xc20429006800000, 0x10000000),
  (524, 0xc008c70000000000000, 0x804000000030),
  (534, 0xac20800004008800, 0x1010000),
  (803, 0x2ca0000004200000, 0x0),
  (514, 0x2048284000000000000, 0x80800000),
  (462, 0xc20000000000800, 0x5000),
  (665, 0x400800004000004, 0x400000000088),
  (467, 0x900000000000900, 0x2010000),
  (837, 0x8120000000000000000000000000, 0x81210000),
  (521, 0x8d2400000400090c, 0x800000010002),
  (111, 0x4000609000000000, 0x0),
  (642, 0x8604054006008104, 0x80000000020),
  (34, 0x4420002, 0xc000),
  (519, 0x8080838000000000000, 0x30),
  (90, 0x408000000000, 0x8002000000000000),
  (393, 0x8904000006060902, 0x800000008c000),
  (422, 0x418000000100, 0x1800),
  (866, 0x1004000104, 0x10000),
  (64, 0x8024000000000004, 0x4002),
  (708, 0x802000000004, 0x200000004002),
  (115, 0x402000000000642, 0x20000000000000),
  (684, 0x400000000000602, 0x120000000000000),
  (173, 0x401840000801000000000, 0x200000110000000000082),
  (913, 0xc000000000, 0x8000000000000000000c8),
  (270, 0x85000000000, 0x400000854000000000000),
  (333, 0x802400000004, 0x4048),
  (107, 0x801000000000, 0x40c000000000000),
  (697, 0x4000000000000000000000000000000000000000000c40000000000d00, 0x2800004010000),
  (15, 0x1044104, 0x800004000008),
  (122, 0x4000000008204, 0x4048000000000000),
  (588, 0x1000000904, 0x10000),
  (769, 0x4c0808000000004, 0x400800000008),
  (815, 0x400803000000600, 0x48400800000000),
  (969, 0x30028080282a0680, 0x290000800000000),
  (66, 0x6000c010090e0104, 0x900000006000800),
  (432, 0x801000000104, 0x804000000010000)
]
private def stream2_0 : List Nat := [
  0x5924205c57511b80037dd1fd2090270a51c01406f6c02a1686ec42af81a3f61b8b2a47534711b54c6ba709c707bbdbd17a470037d470050180268e5eb16cac3043dac23f79170d43891d75923ddf70745a062f5f5c121bd91c00dae2f1976b0018194c361b9aec3000df40501802b282345c350e2475d648137dd1d2ef5a048f5fde0037dd1fd209c290911c01406f6c02a1686ec42af81a3f61b8534711b54c6ba709f03a0dab09c467c1d4e656ef0783510976136eef79b80037dd1fd2090270a51c01406f6c02a1686ec42af825e68ec5f61b8f42eabb7bb19c60bcc5bea04a11e5310e2f08d170d57613dbd9006d6e000df7d2f6f47a1686ec42a0a65eb16c79d8230770c180656e1b8002645a84318a53c3000df747f482409c29f6c02a1686ec42a68e5eb16c745c35108385da479204d1d2f21b9686baef9d676c3276,
  0xe306ce6762f301e1294151d849f04e9f6efc3a5c0037dd1e85a1bd2090270a6dd4700501bdb00bb10aa5c96a25e5381e2bd5ee063b16c6babdff7ac712bd145c35108385d987859a1665b80fc5813e6351c1ef7c00e07b8b1864f7fdf0037dd1fd2090270a6dd4700501bdb00a85a1bb10abe091f81e2bd5972c6b2bb86da485354e178490e01e82d7447b870ff7f6394c1b65c0037d4700501ad800b81e2bd578bdeb1e765354e07ba408d170e1a11b54c79b6327e5c746df97000df51c0140600b81e2bd5b1fb818ec5baa0bf444a45fcc0d4420e0695d987859a16b3510fdb898c4f079479d800df51c01406b6002e078af55e2f794d5381e47b8d638711b595531e60e09f921d1b7fde0037d4700501ad800b81e2bd5ee063b16ea94d7910e1608d170e1a16e05813e401b7b56f7de0037d01406b1423bc8751c56b0780f,
  0x2610a3f9c1260009565471898260003ecfc719c2335c2001665ac6d1e9dc692ecbac436073e30cf0785e10037d01c080046b1b38ce214dd8888050204ed3cda93c0037d01c08006f35db52187674e7d5ee063b1579136f2eb00fe236d59010e2000df40702001f780f036c25ac6d1e9a458842041174e4191653a4e400ade1bb1443937de0037d0200188061d9d768b78d8cc140836d5d800df408004074580f03b6d45c100e1285d800df4080062018767b0b6d86c14af11aaf000df747a1686f482409c294700501bdb00bb10abdfb22c9b2fd9f465e82d170d4420e17661c501329f973dee505f18e2368417d55411b40f55bd20025ee33d5687de12bcc1a6e8bb867c9875a836a51fde0037d611bda77251b69e9014413bde0037dd1fd20902909d1c01406f6c02a1686ec42af7ec8b26cb82fd145c420d5761404cda21e,
  0xf480702001d1e85a1ab3a1d16098280ab01c0061d9f08983a74f3b818ec5bc97913fa70037dd1fd201c0800685a1ab3a1d16098280abba983a64f05b3b96b8b47ae35628cc100813b4f000df747f480702001a1686ace874582a09bba0780f469324ec3a11e6b5f26c3b8005e44d930384f16b8b47ae35ab4f00007bab468470e9844f000df7d20074701e85a1ab3a1d16098280abbae985b165796f04de9800df747a1686ace8745826ee8611d3ace9fa70037dd1fd201c0800685a1ab3a1d16098280abbab506b1b13cb1acaadc203c76219bd8d30f10037dd1fd201c08b5401a1686ace87458260a2dc0abbab506b1b13cb1acaadc0f0373f0833db7461ee1e119bd8bab41771a410c425f57460517178f1a68364f945a6c193bb215b2ecbaf3e22059134f06bd7970abad0d10b92e3b388d80114808da2610c41dec3c400,
  0xa1686ace87458260a2dc0abbab62e9bcf5218767e9edd453b818ec55e44dbc888eb1e70740feaee045e6511d843ec97d93b0364d77b6e00037dd1fd201c0800685a1ab3a1d16098280ab52d9d1442a4de9842eb117075140037df4801d1c07a1686ace87458260a02aba715c52c516d7c5d57d13443ee5a41b90a0037dd1fd201c01a1686ace87a2c35a31174e8235f000df747f4808b5401a1686ace8701d1609828b702aeead8ba75218767b76c2453b818ec59957910c4d992f208c8845d3379c3511ee05f0fb25f64ec0d935ded45000b72dd328c97b4970037db5367ee2c518ef23e8fb7d1c829497d90fb0037dd1fd201c0800685a1ab3a1d160a35218767c2026eeac2d0fac9c81d9cd176c44245000df7d201c01d1e85a1ab3a1d16098280aae9c0700e985b4c93b11e6bbbe6c13575d0c00935791084d933a60037d,
  0x458260a02aeeaca186c6ee233d93a7eb01d0791798c42e35b1d9000df407022c6b2aecbc45e910140801e4ed6b1387a5d5770d4366bfa70037dd1fd201c0800685a1ab3a1d16098280abbab1aca187b88cdc1eb2720740f45cfb0d4425d5a46c7dd9ceeec23640037dd1fd201c0800685a1ab3a1d16098280abbab1acab77a7d905b705170d4425d5a4f75c10037d01c08b56d408c1d5b1e11e80d5893b041c1002c6b2979f75a4109179301d1784d8f3640037df480702001d1e85a1ab3a1d16098280abbab2ac23eeefba2eec544dc51795d45ba2d3ba33a700048165323ec00df407022c6b2861ee3c8983ac8b45e1278dbc633050204ee0e16c595e584bbfdd0f1a48cc00df747f480702001a1686ace87458260a02a1ac6c3c78cbcee0d894d050202213bda85b165796104e0eaf2bbd8e1b9140037dd1fd201c08b5401,
  0xb8000df747f4a85a1801ace8701d16098280abbaf779419061d9ee9d4a02e22e0b8000098280ab8a1e59ab059c1cc32bc975136020037dd1fd201c0800685a1ab3a1d16098280abbab506b1b114b1aca41e02e7b6253414080884efddbb2f11e84e5d5770d43664bdd002c6b28fb16d796104e0eaef63bddf740019bd8d32020037dd1e85a1bd201ed5006b3a1d1609828b702aeead41ac6c3c6d8452c6b2861ee36419bd8bab41771a495233b74431097d6051730dc208c1dae96c440886bc7abb2ebcfae33c34216ee4808da449fb38c8f23498431077b107001fe808db808005e64c137420037d01c08b5401eead4b1aca4600d8ceecd0aba44111435c6b91fc2ea0024c957fe33002ca5e5841204b4c9c6002ca8cd846185b1277f8cc000d83c606540037d01c08120593ef7f0833d8cc00df747f480702001a1686ace87,
  0x11dbd5f000df7d202347a168600407ace8745826eea020aa610a24bba6c568f0c10e6408d170e2481d2f042ac2d0d0a0037df480702001a1686ace87d1d16098280aa02bce604f3d5ee1aab14380d9796104f11d724f000df747f480700685a1ab3a1d16098280aa02ba715c52f3984089824bb145b4f0621d6f213d755de8b0e28c45d3a08d3c0037df4807022e9c0700bce0200747a1686ace874582a98428099a392c5b3baf05ad3c1c53c0037dd1e85a1bd201c08006b3a1d16098280abbaf765ae5061d9ee0b1849123b8b07641c873672eabc83880977bb84e1b5479080f80800df7d201c08d1e85a1801ace8745826eebdde5061192e0968480a2c6ee19aa4b67adf642256b03e9355b1e202eed9000df408b1b3fadc0dadc00df7d201c08a1686006b3a1f4745828f779418464d9ee9d4b0880ae0e04896696b9ce72,
  0x1d471b0aee5ade79081d0791798d64ec0f0b8dfa3c000df747a1686f480101eb3a1d1609bbae32e919ef33cac71285dea17c0037df480702001d1e85a1ab3a1d16098280aa02ba6f34f17cee063b16535e4433cb0a1d6f213c581358751f099ce723c800df7d201c08b5401d1e85a1ab3a1d160a2dc0a826eead4ba6f380a614f2dd5f3d5ee063b61e2b1653b7d7910e6408d170e1a1bc04dbc8715ade70780feacf05924211c9e613b03eae3c2c9c44df83ca597e4f737c90810f20030b961f83d4f4965f80030b2f2663ca59270f580c9c0037daa50fb8ae3cc6e3002dcb7497ec0d835dedec000df6d5b53313eb30aaa662fafc2f4f680f310030b7ea587e0f53d2597e800df6d87f1fd2f0bc000f23cdfa7e800df7d201c0800747a1686ace87458260a02aeea02ba715c526192da3b145b5f17542862eec4f13640ea06d,
  0x13c4d51c1d03d5707400b1c4af317c0037df480702285a1801ace87d1d16098280aa024f3943cb81e3e4b66ac1bc2c5a4b1ea4d541fc716b966a3c36a4177c644dbbcf20037dd1fd201c0800685a1ab3a1d16098280abbab5202e317c8814db77b01a54c9c27cac14e4f2e3b1f6a1747e1c785bb349d453c00067e06b06bab00037d01c080054d53261b61e653ae327dd17eb851f07e92da36baf1b170c0e84ece53c0037d986d81645b6ed84f543678a48b7dfa0037d02001e3007536e919ef353ae31745916d796104e0e98e1c46dbbfb00037df48080074701e85a1ab3a1d160a02a09bba80b8c5f06918065ea6eabb467b17023c2c7d47a812ae398d649b66e6b0430fd875f000df407050204eee30037dd1fd201c0800685a1ab3a1d1609828b702aeead480aeabb6ddb166194e4b5e6d8ed5e2611bdb7c3a0d84f68af2,
  0xe501d18065baaedb178de287992d9cbcac70e05c88ee313c10cf53b0353b0037dd1fd201c0800685a1ab3a1d16098280abba8093c0779418065baaed162c7e3781e3ec111c7f1c5aed444f0eae346b8d001565500f11c00df407022edb159cbcb760e17a88c4f041474ec0f13c00df7d201c08a1686006b3a1f47458260a02a8093ce501d18065bb6c5c0858b1e5a12964082e355952daa6d1c66e65b8d0037d98d649b66e665aa0fc4361d640037df4808a1686006b3a1f4701d16098280aa0296b9418065baaedb170292d79e04586104715ee3912635904fe366dbc66e1d59816000df7d201c0800747a1686ace87458260abba80b9418065baaed0a2c55e64be043a0d9a26a8f01b7da03d541d6f21604f900580037df480702285a1801ace87d1d16098280abba8093c96ae95f2613cb8a1e64bb059cb14730e3bb5dc4e,
  0x71b400024b68c5b1c46dbc5ae138365dc5b0037df48080074701e85a1ab3a1d16098280aa024eec6b2bba984a9d73b892da3e1c5bc31049126317b40bc7400037df480702001d1e85a1ab3a1d16098280aa024eec6b2a61ee8a9d73b892f8716da3c337fc63170801eeb7a7bc4621784eba977ef68d0d8d9a39ae4b8482d50440af441000711c52d4b50037db56d4b60a62a4a57d0a900260f205eeb6f1dfc00df7d201c08d1e85a1801ace8745826eea024eec6b2b5cea049121b6901bd1eb5c0037df480702001d1e85a1ab3a1d16098280aa024eee353ac6ee1a3eeb7fb2b0c10f1ed70626c7a7a4871a4d6bd7000b1aedd735c0037df4801d1c07a1686ace87458260a02a4ee02b2a61707a7e9c00b1acababbbd704d901771e8366bb5c0037d02260cf449dff7f0037dd1e85a1bd201c08006b3a1d16098280abba8093c,
  0x9d6750037dd374d0037d9e6790037d9f27c0037da02800037da0e830037da1a860037da22880037da26890037da368d0037dd13440037da56950037da5e970037dd1e85a1bd201c08006b3a1d16098280abba4eec6b2b9e96b94127b8b07401c873673bb0e1771384d51c0f03957eec00df7d201f47a1686006b3a1d1609bba8093bb1acae7a5a12448e53d86d9bdd00801eb8f11f400037df48080074701e85a1ab3a1d16098280aa024eec6e2b811a7d8532709f39eac39e0037dd1fd201c0800685a1ab3a1d16098280abba8093bb1aca986d85354ce794eb76e37985b27fd5746ec7eb9e00060196edf6000e2bd868f8a0037df480702285a1801ace87d1d16098280abba8093bb1b4019c68e078fba1aeb08480d9325b44be0400df7d201c0800747a1686ace87458260a02a8093bb1acad73405354e0805bf5648e1c36,
  0xd63580037d28ca30037dd775d0037d290a40037d298a60037d9a2680037d9aa6a0037d9e2780037da2a8a0037da52940037da62980037da6a9a0037da8ea30037dce3380037db0ec30037db4ed30037d9de770037d9a6690037d010040037d00c030037da06810037d9ea7a0037d9d2740037d9b66d0037da12840037d9fa7e0037d9ca720037d01c070037d014050037db5ad60037d024090037dda7690037dd1f470037da16850037da86a10037da66990037da2e8b0037da96a50037da769d0037da5a960037da3e8f0037da9ea70037da7e9f0037da4a920037dcdb360037dd97650037dacab20037dd57550037dd3f4f0037dd87610037ddb36c0037dd1b460037dcf33c0037dd2b4a0037dd6b5a0037db02c00037d294a50037d29ca70037d2a0a80037daaeab0037daa6a90037d9ae6b0037d9c2700037dd6f5b0037d,
  0x2c8b245a12a5a4c1701a6a7bbaa8cbc4a002c95e61113211003d201c0800685a1ab3a1f47458260a02aeeec8b26cbd8af0f332f16a11129305c2a8a9f7c002c992d79613d51403a0da406f5a21b61100347f480702001a1686ace87458260a02aeeec8b26cbda21e883625346ce66f0f332f16a11175796104e0eaef6386dd8800d1fd201c08a1686006b3a1d16098280abbbb22c90505a8444a4c170aa2a784400b22c95e5841403a51d9507835846110037ddf37d0037ddef7b0037ddeb7a0037dde7790037dde3780037dddf770037ddd7750037ddcf730037ddcb720037ddc3700037ddbf6f0037ddbb6e0037d004010037d020080037d018060037d008020037dcf73d0037dcdf370037dd3b4e0037dac6b10037db4ad20037db52d40037db56d50037db5ed70037db62d80037dd9b660037dad6b50037dd67590037d,
  0x1747ebb302944692056408152f6a6d65a6eaa00015f51ba25100347a1686ace87458260a02aeeac8b264b5e7d51404c6f584c9469a743a0da9e68942f680ff3000098280aac8b26cbe72f0f336ac285a92d79c2584f5450a743a0da516f5a2c946ea79ac508439c9879cf9c00347f480702001a1686ace87458260a02aeeecbd8b7c8444a9761e8814d53869b74140814c4ea7005ea8e15d173c9faa000d1c280aac8b26cb1f07e6b83a0da716551dc1c42ce6ee61c50c9a9f51ea0aa000f480702285a1801ace87d1d16098280abbaeeec8b26cbd8b7c8444af4060bb30297564050204e95654a6d0666e55da11c65d000260a02ab22c9b2fd0182ec1a7a9b7785aa1ae9744ced57ab60435a6340365d00028ba2ee97582c9abfa7c97a8350520b1bd6fa40e5d000280aac8b26cb0e8366b043ce5871404ca9d476eaa8cbea8,
  0xb26cbaa164d8a23b0f94f40609747f11d561d82003c0dcf6ddcec4c168575eb7610c6f665a965ebf846cdb389774eb9304d0335eb7ac00789d830611002c8b26cb508505e57a1733b10985cec00098280aac8b26cb946eb1dae88484cb617a975b06a83697400d1c0702001098280aac8b26cb5906919e51ba2c3bac4c2117a84ad8977a9882c3002dd10dac6a4ef9740002169ce80d84800789e6304ef780ef00007050205823900347a1686f480702001ace87458260a02aeebbbb22c9b2ea859362977941819645c386aa23108350417a8485013017902391fe2300347f480702001a1686ace87458260a02aeebbbb22c9b2ea8593621a467ba04c5eac3659170e0426aa5d0000e52023f1d9600347183d5882c3b0c00da06b87b62002e9bc07659000f480702001a1686ace87d1d16098280abbbb22c9b2f62aa39cf336a,
  0x11600440b1acadc7af019361384bc6d932207abbf1b00001eb861ee23bcdeeee2d215006e1e841ee63157c44044138361c11b1b0020c11446949880fb71002608c05e2207cbc7afebc00d1fd20a82545801102c6b2b1e14853bc482221938c1b2ee3b2eec00006f314c4615752e5f8383a0b6504010000d1e85a1bd201c08006b3a1d16098280abbaeeec8b26cb7af8c96b94da3d0ba48a1813ac6f7103c0d3073bdd84c5ebd2002c8b2556549571fc850665192daedc43a0d9bcd5371003d201c0800747a1686ace87458260a02aeebbbb22c97aecbe3394da25aba48a183d04eb6a92d791dc50132e86131ba3c3a0db1aa41a250bda03f1b0000702001ace87b22c9b2d3a03cc151f761417a4e80001d5255c100653a4e800020200373d30400ba57c1de4bba400d1e85a1bd201c08006b3a1d1609828b702aeead4eeec8,
  0xd1fd20a685a1828ac916102c6b2baec4710bb6ecbac62119944bf8302f1000347f4bbb0a029a1686ec6b245ad2102c6b2baec47afb5c064db10114461217f9498650c41a74374869e8c40bc947c8ef56187100011601a0c4bc4e12c0b4c78305594187b86e78b1b87aee560c4000c445214ef1208885b3106ca7e9ff1100347a1686f48250abb145801102c6b2baec6fbbba427470067ac541553ebb27ac367be30434856f0373feec008c62f1f38c002c601a0b97846cfeec0347c4863110deb00347f48250aa85a1bb145801dc53a15055e1e52c603ec5d1f5f80ba3540a3ae90020b97846ee2ec64c7c4e800f48250ab4745801102cab1baec6c5214fbbbc42720888472315b04403920eec00d1fd20942aa1686ec5160a7bbc6c54156521043e4851f02f1b0011600440b1acaebb71c6eedbb2eb1887011b4be0b836531b,
  0x472c6b2806eba14150554f9b79eb0de327b10d8117800a1686f486b1b3bb18b47ec516acb114e85eb1aca850541557f949b7a682cc869b619401200b4b45e0006b1b2f3e644615614e5f6a4c85e00347f4bbba1686ec6b245b11102c6b2bae4e8541557f6de9ac878ca6c375018602c484b53a002b345a8745800d1e85a1bd21ac6ceec280a7b1acb10a1eb3c4462b1aca8ec541557f949b7a682c10721a6d8686c4802d2d18800b2ac6eb8fb8ec2c1061b02d2f1144861a3b002c66525298c61ee05e8eef1ed8132215f8ec00b1acaeb8464bfc802d363ed3286c4e1053165012187b8badb9e2c6e1ebb9580fb0006b1b2f3d4b9911855653971053286f6a18800b1c53c46f3ebac6c4400d1fd2eec280a685a1bb1ac916b4840b1acaebb11c4054156195fe52bb2d7a6841c869b4840b4b448618378c47c1e96ad5861c4000,
  0x420c900291be4b3422f7720ada4400745cf27e5d001478f04e20af1ba0001ac6cb54461556eea04e12c5d5cbab610420d43a696b8b192d043d7bb6eb1c3d700006b53abf56518b21ff5c61787d700074ee6ef1ba510006cd4af0e66b8bcab8003d2eec24d1e85a1bba01b28c9ef3b1acabb304f570397854913af079478f13d20a6dbc66e13977c6c0001ac6b2bd2978544fa6d9b977604438bfc1f5fa85144bebc001185582f2700347f482401b2814853bc6f320888b1b275356ba83b803a9f45db110b2800347f4adc092dd00402b4840e1ac6b2806ebb74150554f9b79eb0d9ed8110e2fee07c7422d00347a1686f4826f22b3eea8701a6088045150561857282fab8b56b0e0c1eb20e4caf1bc83f1645318dab6e47aeb000f480100b8601a601145415b74eaec74bfc800347a1686f486b1b3bb18bb14585e0042409c40,
  0x8eef3b1acaebaec85318e3054c5c2d5fd86a3448a392d5000b3ec00004461552f8500b175328ec00d1fd2007bbc40fbbcec6b2a3bbb054c617f94b17a342c1068e61a1b1200b4b4fb00001118553ef52bc397650824c841daa1b3ec00d1e85a1bd21ac6ceec6217826eb024b762dee806ca31bf5ef3b1acaa4454cac0e45c38108355dc74eafa813874002dd01ad4bcec6bb2440501eb293e123c1cfe2cf5bb613a401eaee1865db34c91d2f6be4ac1d000b54b3422f77d0ad1d000bb32bba13d5dea4a8f2b003bb09b47a1686eb22dee806ca2f3b2979a47a813af1eac822216ba4400d1fd2eefac092dd8b685a1826ee806b5328c6ed5bcec6b2aecf557911448911840528fa7654ba00e079174fbc1cfc358b3d6a429e1d3b6c6b2513b1cbb861976cd32691c75e53ad03bdaf92b29100103421f340c00b54ca298c9729f4,
  0xca000187b85aa910000901c461552f02d40e0c18059944cf4b187b8159bfbac881e96866800d1f1e4e882221936cbb8a496aa4c7400347a16861d0fb09828c442496a912248355272c6fbae504721c8066a73c2352bb8483ec000040b8955621f1b00347a16861d0fb09828c442496bd2114468b7bae50061846491291bcf1bca020b1448bafb8bbac11b87a55a91003d20a2dc0ab11092dd96846006d28b6251908c742f11f051bb22d00347a1686f4826f22b3eea8701a5a98045c4400d1e85a1bd21d116004fb0902989b2789489222f11f051bb0fb003471d285a1bb1458fb2248364e30899b25525fd9c060969202e9355a1bc78800c2ee83c4b3ec00d1fd21d285a1916b48fb1908c6513a8daf115851981b7b5c7bd59913ec00004461565a4bc2c02d918d8818d80014853bc53a003d2d1e85a1bb145801eef113ed3a,
  0x1b9346a04eed9bf0000901407118554b15db1aca5cd31edc185c5401674b1001ce08821c2f2e0800badb21eaee1000013bbe5cc305cc009692c4bf52bc39988194e0f7e07c221395dbc87057400d1fd23ec0901c05d175fa1686eeab3a1c534eaf320888b19b21d3c0c4000d1fd23ec0901c05d16d2d7c6c1908c6513a8da2dbc6ec1475f00347f48fb0240701745b48400959ac42f3b1acabb3048b703187b8cdd409b4189bbbbd7c454cf5f00347f48fb0240501c4009745668461552c4bc0bc42c6b29408521b9e818105316535f1867bbaf0dc4000d1cfb0240501f450967ed4af065193c3c2c0ae7f647be1e86d4cf8404927c4000b1c53bcec6eb87466800d1fd23ec0901c05d16d2102c6b2bae1d19abb304c0e2d187b8cdd409b4189bbbb114564cc40002529297f0fbbb001932207abc591ca0568b40098252b5f56,
  0x347a1686f48fb0240501f45eec6b2248364db219367d7d51bc2c6ee2ebc63176d153939bfa368e5013402c4bacfbabba870c0806755100045151b46d0005fd800f9bf003d201c0901745d1d936ca92c7852a4d53ee05fb1551060164c54411457939510005311855bc1b4b1bb8d7c00d1e85a1b5feec6c19394eec00d1fd23ec0901407d175fa1686eeab3a1f10e0af3b1acabb1bfeec6120993bc47a1f17357534eec00eeef1edc886cbbb002ecc48565cfbb4d282a07bb00347f48fb0240501f45a1686d7fbab6b10ace87e0af3b1acabb04512260949bf64e2d2207a1f2ccb3741bc591bb8700ba650895d4d04eef83e604378bc6eed8a829dca6fc0001c180596857400bdaf933bb6002da330d4421f4320cfbdc6e003473ec0901407d175fa1686eeab3a1ec6b2aecc631794861ee2ee103bb1ebc00c033a35bfe2e8e,
  0xb1f1e14d3a986f3b1aec1f593ee23d56c541be43ec9b23ec00d1e85a1bd2547c6098280abc8acfbaa1c06982201145415972eae0b0e0c16a932f57addaa4bf1800d1e85a1bd2547b145ab2b4ae93efbbf1993e6aec1f87bbc59115b28f1800d1fd2b4994b16c6c0851bc47e1c79a56b9d9b79f9bad76a9d1e839a003d254747a1686ec516acae93efd819460b16c6c0851aef97f1965996169b43c9b9aa0977111057617c600347f4951a1686ec516acae9b1c534ea611f825bb0fb9152119481651910ecfb002c502d1f0fa5298c4506e0c50c573ec00d1fd254685a1bb145ab23efbbbcec6b2a61096e9e099494bb81523dba4000f84147d2102f8200347f4951118554bc0b4c85d9863d9142518f83653bb00347f4951a1686ec6b2b1f1e14d3a986f3b1aec1f5938c3b80195b1bfb26c8fb000fb014075442409c2947151,
  0x63bb65383a1c2cacd918d8698d80014c46156c64bc514c412c9e5adfb830d069d479787f83000601955a596f2e5c6f1c6b3ee9b2a1fb7eec00d1d51f180901407d17bb65193e82f3b1acabb2611f47a1f03ebc55def934e8000f4951f180901407d14fbd1fbb65193118554b02be82ca9863d0f87cefa374c418e8000a16860240701745f48461552c4be7ebc30f9ffbe4c7a00605d4bb7ee5e87acfa000347f4bc60240501f453efbb65193118554be7eb1851bc131c3c129ffa01777e624250b42b645271e86de102b003d254446155319863d0947cc9fc7106645d044e8000f4951f180901407d14fbe26f3b1acabb3b8987188f55bc5c549483e9297e6206fa36f1a384e4d3bb003d2d14461552c4be7eba7b88f55bb285dbc3d0c3c6f9fef2e27890012fb1851bc3d04c6f2048751bd58ba400d1fd2547c60240501f45,
  0x207b56ac00d1e85a1bd2547c60240501f45e82c5b1b16144650b2c76af8311531eec186ac00a1686547c601c0901745e82c5b1bd21477ebc47e0b2c752a3607c3fa1e65acf97e0c000240501f45b1702e115a9b4189b9446a8570f988528001c46f8da4e0fc57676ee1a41f00347a1686f4951f180901407d17a0dfaf11fa526ac45a37bba39ab003d2547c60240501f45e837eb1451bc47e98645096de0b0454c65a06069569638dad70fbb598d430682c0000901407d16c5b1bd2146f11fa610966094ad70883e8d95a0b01810520858440b0001c46f6ca360000901407b170298425b7b84569439b7b59b8696642c00347a1686f4951f180501c09d17a014c461552c4be7e8dbd8651930b1310612e07f7e02f7e002b3e514aa1c691c77ebbc59df800d1fd8ef84e9ff7ec3c2cbad911ec2c000090140714c46156c614531,
  0xacba06aed6b1e618f425b78782148717e45f18459824eb5c2215de2991bd3a068781de674c7f1800b5805b1e61bc931063c7569639906f8dad7111e75d0e9319e0f1800d1fd2546cca1686ec6b264c7f2159159e3da3ec7a437ec67a1bbfa0003d2bfd51b32c5b1851d1e85a1bb1ac9166aec7bc397f407699561bca6b9b37ee86e997d5669c4515c680f2496ac0001a60117ab4bf7e003d2b16c614747a1686ec6b245a618f4251e08521c5f8c22697ebb1a0579915f6f44405445835ab00347a1686f4951f180901407d17a0df9abf62ec651931f87b1f13abc5915756715a8fca01a98290b32cdb4935c65e4eebbe139bd312da0faca8bb83330d4ed506bedf63208f7d1f025acc001c5bdca8ed400d80a829dcae0c00d1fd2547c60240501f45e837eb1702146f11f9ab651931c78456a6d0626e511316a845b7a60e0ed7,
  0xe58b8586650fd803722e6c2db9c707266ceb44dd42cff7a8dc0026001830096e7470dc00347a1686ec516f485215aedc631798645eb82502d1f521bf13a8d4d28e2ec00b5fb5415ed2d0a8becdd0005215ad71d87f798a0308c57fdfe780dd370bb3ae0124499ed8a8729ee42c99002d7425efed5ee2649a33a0726400982d7b2adb1fc3f0c180aeae5b79e6954e05ece481ae799ccbae6fa414b472ae7002d737ae7bf6fe300a895ee7000d3401097d3b533e06002dee9667378e0bf4e000260b5edbb7a49308c57fdfe3749b81bb632cc895655000d340206814cf81800d1e85a1bd2546ccb16c6f18260a02ac47c81a2b3ee9b0a1c060da60881aa1145f82e4d3043c83bc600347a1686f4951b32c5b1851ec6b2e81ab017c6bc3d0ba476bc845e846f9824e5615b15c1517d4456816f1800f4951b32c5b1851d1e85a1bb1,
  0x13a64370dc00018575551a39600285a1ab20155b982d71be61b7a4e6207f6fdbd7995d0dd34d5ce4b6e064e0a829dca37000ae6fa3453800347a1686f4951b33c6ec6b2ee11637138b2a618f7ae09454e5a6001a0d1ffa16b5bdbcb1e1204b2120992bb783400b2a318984419c6857dbd054488360d00151f1b47a1686ec6b2ee0dc4e2f0f42edbc87d1be3056c064e000f4951b33c6d1e85a1bb1ac916b1f1e14e618f7ae09454992601100656dad97e2619c6857dbd0544b989381bc135b13800151b33c6987d28f454980061ffa159dbdbca70c1c849c7b26b5ad003d2546ccf1b47a1686ec6b21485698006e24dcb2a616d825c1303e584e4d26d9b97e6fcdc002ca97e0c1fc486f796003d2546ccf1b47a1686ec6b2ee116b485215a6001b8956ef0f43201d86fbb71fd66ba4350e2ec5cb965f6207fa4967a4e705200c,
  0xf1bb1acbb88340556fbcec9b2baf89bc318b2b179863d09454929bfa368e50337eebb70c048bb8682007a675b20031e6cac76c800d1e85a1bb1ac9ad6c9b2000841bef2ec800f1a85a1ab254747ec661f4a3d152606cbb26c800d1e85a1bd2546ccf1bb1acbb88340556c5215b89926ca985b609704c0fbc9384e4d26de5a6e8d9bfef000ec6b2016ca1ffa16f7bc574484d1405cc0beebbc00347a1686546ccf1bb1acbb88340556fd214856e2660bc3d01d86fbb7963705c939881fd679c01a4d75e8b9b09c707926640dc3c601a90d249002d6017d0bb4229943f0c180eead2d67b4377b64264900347b5a60b5ef01bc7fe5b20c7e92a4d2d096de0f83d7998092707388e49c5afb6e06d7a644e0a829dcad78001bc2155517b4b59d78dd3ff5e002d6982f01fe490de6408517b4b59ed0dded9099240001660bc2454d022,
  0x8c16958c168c000014068c1b200347a1686f4951b33c66c8260a02ac47c81a2b3ee9b0a1c060da6088045153b85be4b0f2ca937c600347a1686f4951b33b1ac9b264c7f21567646709c7074d7a0bbc54e8660019b200347a1686f4951b33c6ec6b26c9931fc8559d919c271c1c5215aee981bdc287621006b285cc26ed56d889ce72d78164b4463722e4d580104346a5350007fbb87621006b583783431991096a430eead2ed0ddbecab4d400d1c7fbb884bb4250f83d600378366408821995170c1ad37000d1e85a1951b33b1ac9931fc8559d919c271c1eee98084b5dbdb2aed0195b6230ac26739c916522d2033d473e652803f0c18083500427b5415ad8badb33e492acb4375ee2535e002d7b4afb7d4a828ecf7b64900006096de472dbef1ad003b62a1ca70d0583400b490981acf374a32aefbef000d1e85a1bd2546cc,
  0x41afb77eb3eea870b82f995170881587c336021d0df83002d2ed1df003d2dfac5147a0eec00d1e85a1bd2546ccf1bb1ac860f6065b16c6146f23b6c7dfba177c68eec4593857f3797acfbaa1d9d0b83060f7e003b1ac865f62c5b19314bfbb24818eec00d1e85a1bd2546ccf1bb1ac860f62c5c0851194edb1f7ebcba16e4788c2d777c4593857bbbb25615a0566d5126ed8daab79df003b1ac865f62c5b1931eec150616145b9777c00ec6b2183d8196c5b1851bcac7dfba156c6f8d9df938576e468f3797acfbaa1c30675b900165f37cd001165580b24800ec6b2f62c5b1851df865bcba156c6f115b44c7bb1a018bba5f15ddf003d2546ccd1e85a1bb1acac5146f29863d91425b7878215b277c459824eb5c57789436f4ed3a06878226674165686f8d9e7318ed002c51465a4c4688c2d7055e67895e284923a1df77c00,
  0xb1debf1af01d884b300b0340c5216917068ec98a7ac005866510e640293d4fc13b3000d1c0197b9721561642a2a8711000451520bf2000d1fd2c4e85a1bb1006c5b1a5e82c871e0851159090e8bb1e8ce5d61f18000140600727bcec6b2a43eb8547adeb003b10140645801ea460f6065aeec5b1a1682c431152190f97b1fa9003b10140645801c9fc6ea7b897a25150671a2435a6cab1c0df4161994439900a4f53f04fa900001b16c6978782148717d63aee6457c4204520ea400ee91c0051c003b10140645801c9ef3b1acaee23d90c54f1800d1e85a1951f1ba00982ac47c8ea7ba88006e8000d1e85a1bd2546ccec6b2df9931fc8559d919c271c1f83e82ef153a198006e8000d1e85a1bd2546ccf1bb1acb7e64c7f21567646709c707eec5215aee981bdc807621006b285cc7eede8588d7b83a4b9606909a4d2d11bb5
]
private def stream2_1 : List Nat := [
  0xa92a318c00f4951e802409c29b7747a16864700501ad490c2a62661008635394d07bc6922ecf547d92c5b4e85451fc60000501a610085311855ea24b167d5612480da48002c5b1851bcc46c9d72080424ce6408fc60002a985eb18fb86da4bc1055c0e4407bad4eaf151d3d13a6d5de6e18c00986d8b16c61464bbcc5f18c5378af2bc0e81d46f76063000451505692d72ee05f18c38b1af2686f31bc53bc1eb002cab1ef31185dea18900347a1686f4951e80240a6dd09d1c01406ec516007a9f2243b2ac77af83f198921c8420225baf9019c7ea3ebe90c000140690ecab1eed1f87bbc9691700d97d4786085038438b9206243d624000065e21c78c4729df800b4801c9fc891383bb07b5a65de0c0000727f2243b2ac7b1451e5ef14847e10d638580ae0c00d1fd2547a0090270a685a1bb1470050191600727ea7c890eca,
  0xa1bd298402e514d1a085531ae92e70152716f70718c00d1fd2547a0090270a6dda16864700501ad490c2af1863b60026dacab1ef0c33b868fb21bc56173a851e401180e0787f45d3f10a6405d682a6b92befabed096d8001d851ec9a37605f3a1e2c3000d1fd2547a0090270a6dda16864700501a43b702af1863b60a2ee24868e4bc305410db65989e201ae7783a0dbb25e3dc6d800014061a0801ea5a558480340f50880001ae6f43a0d8485e3a8139de00005018029902345c385def0ec86f139479001e1fd3f05d682a6b92befabed092780092c54c7852ec9b1a4a935ac7f6b9bd59a8fc669059800b16c692c8717c7821653788433a264781de278a224d527986828800f4951e80270a747a16860911c0140690c2af1a61b2ac7bc3d01d863ee3c968fb21585cea1471180f584140413f18c00cb451ec9a317d63cb1a1,
  0xd81c541afb7d8a623df47c09623c00716f7329c5000b32c36071ccad8000d1e85a1bd2547a0090270a6dd4700501a430a88058ac5cb451a92d800b94538695325db7de21fbd5bc64b119def5400f4951e802409c29d1e85a191c01a430a880b7405b71627426177846bc47e1c72c58da1a92a3a9000b1fa8da87ef19de003d2547a0090270a6ddd1e85a191c01406b52430a880183d8196c5c5851bc9b6b61e23a3c6114469101e5ada17628d1d68e58962000711bd6b5ac0001406ead720e1a11c46f5afc600151e8027d1e85a18240a51c0140690c2a20302f4851bca6158ec79b66e684711bd6b11c0f1a642bb8576d800f4951e80270a6ddd1e85a18244700501a43b702af19b618ecab1ef01d8847407f215a3ec8561445cea1471180f99443990800081e5313f05c8000169f256105c144fc80001d0536d274000d1e85,
  0x8f00e03d1799438109a161c7179c4731867780c60000501ac592c859004715c696f45b00347a1686f4951e80270a6dd0911c0140690edc0a88023e61b1db6f61d01fc855a5a3f25ae9c00d1c4019c794c1c67bbaef2105617161ea014040464fdb6003d2547a009c29b7747a16860911c0140690edc0a88f145b67407f2156968dae9c0719c6efc1db600080180656d9b600347a1686f4951e802409c29b751c0140690edc0a880589d0f548fb6002e514e1a41e5305bb1e48779f64f47ed8c8f002c71585c51e480000501a48bb07e1f13abc45b1594716c00f4951d1e85a1ba0090270a51c90c2a203d5986c723df61faec1185dea08f002c7bc76a11ba87d80011454779de003d2547a00a6ddd1e85a182409d1c01406b52430a88058adc743d5986cab1c56173a851c46bb2441ec7c5a7c96ba70976d59c6cdc1de6f589f,
  0xa4a9351d421767c6f584c3a7d90c00f48c6b22c9118066d856980240a72720000d1e85a18c6b22cbbc368208834748f09b86ee80147400d1e85a18c653bb149427e46b223c00d1e85a1bba470010952549400a1686318280a791ac94e003d231ac8b26cbbc320c7ef3118050191d15a60090270a5705ba9213a9351d1d00347a168631ac8b26cbbc320c7ef316bd21180501aef6d801acd168814e53687098280806d5c1725b98ea4838108500fe939914247417474004bd31039b600347a1686f4951e802409c29b751c0140690edc0a88023db6008c6f6063742cab1c7f2154c68dae9c00d1c43a9c707bbaef2105617248997a8078431193f8741731800d1fd2547a0090270a6dda16864700501a43b702a2008f6dad800851319d01fc85531a36ba701c671bbf073180001406b52c5b185118065c31e2bc8e8f184516ec7,
  0xeb4009204e5e7a000347b22c9b2f20c7c84098280a82400805f495101b0ac245b51fd19791717c38109a1d117a1bc0d1304e55eef1a14c0034731ac8b26cbbc30ac2720c7d1d90ef31d88401406cb8260a02aa1686f4a3209151e814c16d4779c0d5a5421fc4c15d7a4f4420411757c1979c00cea3417c43935e7003470927203a7345d871085b003473180609828a1686f482a8c824f27d917d63f1c1745f441094c0002809001f27d917ebbe8000b24501156e54400b26329800214045acd6ea1e3200347a1686f4b2a31ac8b26cb01406ec516006a5980240a7d997b7eaec5fcb800114566daa500347a168690d1ca9826e1bba0064300347a1686090270a51c47000a168631ac8b245af4846d1fb1ac92f4b27214273621831774ba95bda9b2ea9800d1e85a18c6b22c916bd21180501880006b345a87098280a96e5c050,
  0xb9f2e17ebb595370584c510630015b8f86fcb800c2b0921028a1686acad2e5c765866005451d6eb9aecf817eba56e3d4350e2e06f1724e6203db9e35b9c00f48c6b22c9b2ef04770ac2720c7e43bcc76213ad47028d1e85a1bb1acbbae5d61bfe6b9b12c9801509521e0b2e18c138421c1304469c7f217a16f0630011f5183daee6217c6f56c630030ac24840a285a1ab2b4851d6ebb17f5956e3dae85c4350e2e25f622e7cb800b24501152c4b000a1686f48c6b22c9b2ef0c2b0947720c7e43bcc8401406cb8260a2dc0aa32b77ad18dd02165e934019205beb400f48c6b22c9b2ef0c2b0947720c7e43bcc762100501ad4cb8260a02aa16868c824b755179ed80085b51fa0eb64d214ef1bda167e11eb400b22c9b2c05019ac5e84c50aef03468558ef00043dd9a96b0683beef6b00068e4d1bc429324d0005feb64d93042,
  0xa1686aca60084154dd465644c9cbc39cc6860d9d0f2d10026469c22a2d61a33390023fcb8218e000d1d1ca1686ec6b2d6c2145c2fef9884d85cef000bfef0bcc7621028a1686aca60b7b97b9d619ac159b32e17c85595a7f3c441be62b9c00d1e85a1bd2bfcc6b22c9b2ef04770ac2720c7e43bcc76213ad47028b6fb1ac92c982d7eead2e5d619ae6c057bc8a6618d06f105571a1b0f0c3cce6bb029a71307c49238bbc511720d40109ed50533c9973ca0924ab2d0dd7b89426400212d21445c83509d66ba3750d43ae52e2d12649900347f48c6b22c9b2ef04770ac2720c7e43bcc76213ad47028b6e85a1bb1acbbabff975866b9b12c98015096de18d936347f217c2f0fc464567cb85c02a8f1458846e90ef319837bc003d231ac8b26cbbc11dc2b09c831f90ef3213ad47347a16860a3b1acbbae5d2c980765841518ddf,
  0x2318af698bbbc891f0516ddb700347a1686eb58509b86ee801eb400d1e85a1bd2c4cc6b22c9b2ef0c2b0947720c7e43bcc76213ad47099ec6b24965e4b08598193ce45fb472e6a8370e5858544c085376140031acbb22f0c2b09c831f47643bcfad47099a1686acbd24b2c997885c4c7621347ec660ce425112d1482d100347a1686f4b1331ac8b26cbbc30ac251dc831f90ef31d884eb51c0a3b1ac92c98099b9f2e8e08564f3917daa0c4370e62b6a0151061c988131bd4656abb05d1926400a1686aca61d6c5c089888d030cb800d1fd231ac8b26cbbc11dc2b09c831f90ef31d884eb51c0a285a1bb1ac92c98099b6bbfb9797b9d6164c151fc85e87c26472e1702e622350bee700347f4b1331ac8b26cbbc30ac251dc831f90ef31d884eb51ca1686ec6b24b260097bc8e085ce444b4517b9400b22c9b2ef0c2b091d884,
  0xa16868cadd6314c00424f304a546440835462963bb26dc08519baf1684712014d08000f48c6b22c9b2fad01406e0c260a2dc0ab47a16868cadd6314c007cc0904a54644081a3201d01b4716baf10e83614648d505bbbb09c2b54002c8b26cb01460196ec8d05110ef15e86f1c44c11eee1a4800004a1744a003d231ac8b27ad01406e0c260a2dc0ab47a16868c824b75516308097bd962a5d878872154d903c7532eb11c571a6ee53000987c7173c7002c8b26cb54644bb051bc7c7f441e4816b0e1a187800b26cb58fc705d20510421317af1c000080a58e5d000601f1d062800d1fd231bad092dd547681b08c7418a87a5a630891b401b484610a44d565d63000b22c901a608caa5da0018823200347a1686f4b2a31ac8b26cbeb40501bb145801e5c80a9660090270a6ddf65219780a10d7a131b758c60dfb83e0c00da06c,
  0xa1a32092dd5458c530019129cb61a392e3cc28761bf0916e48931ac109d05e87f131bc6b000b26cb180653bdac1fd7a6f04c6b000b22c9b2c0501a3c0380f45c425e84cbb868f6a3c000c6b22c9b2fad01406b538309828b702ad1e85a1bd28c824b75516314c006449844a9c58a21c7821563cea12536400400d03c688af3b8f04c15ebf5e843dd9991be9a8469bb36cec889774f23ae69cc929c00347a1686f48c6b22c9b2fad01406e0c260a2dc0aa32b74245458c530019126168c20743941fc71af5ae9c271c1dbcbba48c285bc2671000069846019563043cc080761be2b9303508000014068f00e03d6119c4755c71080000140614648bac0f1d961f300031ac8eb40501ad4e0c260a02ad1e85a1bd28c824b7551b718c53001f304a9102007ad88f147da87e1bc756859f84644003d231bad01406e0c260a2dc0ab47,
  0x53ada096dee6a4ac2b09a9bbcbc47e1bc755615af3f9a00347a168631ac8b26cbeb4ef47028ec6b2f492cb77bae5f9a8a62718065aed6551a6d9fb9b53800d1cef4719323c7189c0031bad3bd1cd1e85a1bb1ac860197cbf1069f2c00d1fd231ac8eb4ef47028a1686ec6b24b2dd095bd92b0ac254ea9a521062764f9a1f2ece6800f48c6b23ad3bd1cd1e85a1bb1ac92cb26cbe5e5218065bb2bb89c5152bc31a627000c6b27ad3bd1c0a347a1686ec6b2f492cb755b8f4701bd4eda86093bc41b54e002c89283e9485a11aee9686992800b2371e0a52168461765a6f4696f400d1cc6eb4ef47028da08c64d4e226dd00347a1686f48c6b22c9b2fad01406b538309828b702a8c824b75516314c00644a72d86b18a21c78216408463cc286fc245be80ef3bc006859f8461100347f48c6b22c9b2fad01406e0c260a2dc0aa85,
  0x18065f2ebb21537f0c4c1a3cdf2c00d1fd231ac8b26cb3bd1ca1686ec6b24b260b5fba096de275931fc85e87c2645677915ba3fc3a402102b198f91bbb851170c2c298878b09836a66b4c2000c6b26cbeb4ef47347a1686ec6b2f492c982d7b239718065f2de2aed651e0854dd619384c0549d139e0510e7d8c16f3c68f689d00347a168631ac8b27ad3bd1c0a3b1acbd24b260b5edd53b9ae76b345a87205e66508f89f941f95ae10699b5b0e6f569fb855045a65000b22c9b2e85a1ab2980601963423822569469b67ee6de6002c80b830105839485a20400a1686aca3408bc31a46d6748e0034731ac8b26cbeb4ef47028a1686ec6b2f492c982d7b754eb6b9ab4b976f59423dd189c411fb9d8d1cb206ce239e6e7400b22c9b2f97180658d2bb0b8304dd83131bd003d231ac8b26cbeb4ef47028d1e85a1bb1ac92c982dd,
  0xec6b2f492c98191f108e1e02e0c1b08d9831a2b4130224dd3700347a168631ac8b26cb3bd1cec6b2f492c98025b789df1593e507f217a16455ba3fc3e4021c2a3ec27bc64400eb4efd1e85a1bb1472b2b6860197c556d5a1e158f3fc5000c6b22c9b2cef47347a1686ec6b2f492c983c41e08593bc51a19d0b8308d983ad04c08937f1400b2685a1ab2b5fc2f0c5c088215956105fc5513c5002c8b26cba1686aca608f7c41a07f6764e0b8301723660e3e130214dfc40034731ac8b26cb3bd1ca1686ec6b2f492c98397275931fc85e87c26455b0bbc30863e4885c0bd8827400d1e85a1bd231ac8b26cbeb4ef47028b6fb1ac92c982d7b7594eead230a29987cb64c7f217a16c16773fc3a3c21028a0a423e55524c645117390c2884c26bba9a0d40109ed506414cf92506000c6b26cbeb4ef47347a1686ec6b2f492cb2397,
  0x3bd1cf0c8cec6b24952c97b9b644871e08564c606f6b345a874dd5a560169ad299b02e6a59300347f48c6b22c93bd1c23285a1bb1ac92cf0e5e1d54a64e271f15a6aa6de6e6e9fb024beec11b9b00347a1686f48c6b23ad3bd1cf0c8cec6b24952c1d460195bdacd16a1f2794aec1454a07ef152800f48c6b22c9b2fad3bd1cf0c8cd1e85a1bb1ac92c98025c9e4a94b0a0fb0961c44480210575bbc46f1d5581d400d1e85a18c6b27ad3bd1cf0f681b08ce5001e1a5ee45932148c00347a1686f48c6b20ef47028ec6b24b260b7594419919bd931fc856c16756e8f0bbc3a4022c6634bb884f0c00d1e85a18c6b22c9b2fad3bd1c0a3b1acbd24b260b759441ada64661180656f5aaacd16a3431a1fc5b36ce4dd5b568782166da39a993a6ec582e17703badb0c16bf1a3b374eb9c1a6f9bc0031ac8b26cbeb4ef47347a1686,
  0xec516004240a7c8c9ef3626c64faeceba7ac378c9ec435bd21cfc0d32000f499301406d1e85a1bb14580135825323c8c9d6dbcecbb1acabb3aee038c0f84447920038d6000050180135ac8b26cba961985c5ddaaf3228d6000050186c866176276a228d6000050044515056a97abb1c534e88a20888bcd6cb1bae1b000d1fd201406a1686ec51600425e08c8b22c9b2f68a96175b6f3bc046174826d995144444fa64028c8003d201406d1e85a1bb145801097821b2175b5893238014c59d2c0d4842e0c18332000d1fd264c061a88b22864d4f934ea135b400f480501b47a1686ec5160046c85d89e0053118551674b6d92f037d61444e4856d96b48358c833ef832000bcec64faec6027ac367be0000014011145415a5aa97ab1b0534eaf320888b196ce006c00347a16863bd9309b86ee80164c00d1e85a1bd2bfcc6b27ad,
  0xa1686ec516007986dbb762661097c8c9ef3e02c60faeceb91ee300e11120edc00f499301406d1e85a1bb145801e62c8b26cba979785db61a88b22b9355b6a51a3df4c7c6d800f480501b47a1686ec51600798b22c9b2ea5e5e17bcef016846177264bdb6986a014425a7d3e485830283c991b600347f499301406a1686ec516e63b71a88b22b93bc92b14648f6261d4fb700347f499301406a1686ec516007986266109782ede17e0055d2e3d03486917b70000501ad4624451505696aa58f7ab198534e92bbcc72edec6d33b8edc00f499301406b5347a1686ec516004641ac8920e265504709025b640f1cc86e61d4d9edb866141539800347f4993a168601516004d609029c9c64b26cbda3d997af32186af4d8b1f06400347f4993a168601516004d609029c9cc81a88b2286462e25bc47c146ed19000f480501b47a1686,
  0x85c5d173b2edc0d033974aa64b14370f1806a434edc009861717665584419ae1a9b01367d2b0c3b700054a96a5003d2bfd9301406b5347a1686ec516e60c8b6c25b7b8263e1783231b1455602ed86a9ac869b4fac71713dee40f04d618c400d1c06b50010161783143b2ac71745cbc39786bb21d96176e6b04c859b146642bb17e3100073219db8300001406006178f4869140b0352bd2d4315d3ebb5bf9eb0d9ed4300347f4aff64c0501a85a1bb145801e60c809445150568325aa97ab19c68b1d2b8f43d218855d2450340c50d5e8c4579ac3cee26c63d8f003d264c05d1e85a1bb145801e63b709029c9cc8b22c9b2e5ee5ef31dc86b106a1f22632000f499301747a168645801edc240a4c81a88b22a26896f21f051bb4c800347f499301406a1686ec516e61b6edc6a22c8ae4ef24ac51923d898753edc00f480501b47,
  0x1745c1c80a86aef04c574f753000681fd564ac00d1c01b22c9b2ef01d884c2b09e5d612159069c5f0f2bb51a7204e738698316b5300347f499301406a1686ec516e61431a88b22b93bc92b14648f6261d4d4300347f4b1364c05a1686ec51600798323b7eaa2e1dc8621543b17b86428ba316157c0c50c00f4affcab47a1686ec5160062e986cab1d931dc862177ee5c5f9956155abb9ac6885a6c0f1a650c00d1fd2c4d9301406b5285a1bb145b98323b7096de63e1750ec5eaacab1c5cbc076213b2762edbc8ea1f5db89bb81a190a2e8c5855e037aa003d264c0501ad4d1e85a1bb145801b4b9832025b7b27b17ae8c47321a0ceaa253a867737aa0013e9eaed9170d02e7b4adbf8c400caad40040501a17979431decab1c5cbc37eecbb817dd83a1da50c00f4aff01406d1e85a1bb145801e60c88c661b2ac7bc076212a5,
  0xec516e60c8d4c2409fd200429f232785ac5bb704c0d6fb2ac7bc076b300b0351f4f5475083e9b44b9b9785bc00f480501b47a1686ec51600798d4c2409c29f232785ac5bb704c0e454fbae02c0d9b78c47d459b8430f9785bc4bcfd47904521f6f25bc00f4aff64c05d1e85a1bb145801e60c8d4c240a65e82c77218858986885921584439ada79b21600006004290340c57b3f85a6b10e6c6a216003d264c0501ad4d1e85a1bb145801e60c850ec8b26cba979785f531a88b22b935592b5188502a3d4f45c15eefd4c00f4affd1e85a1bb1b22cb45801b279785ef01d8845866b9b12bd4da6986340f02e0ec5d171a75eda01c44cbbf53003d2cab47a1686ec516006c8b26cbe5ef02107658425d4e5edf85faed65e8811d4c0064f47a1686ec516006c8b26cb85f97bc07621161f4aff9ae6c096de4852bb6f82d4e3d76e3f,
  0x6180d1212ec6c00f4aff64c05018c8098280a80100b74e4824f2327c6e61f26cab1c7721885bc36702c0de5d474a542b143a0d84b5e3740006b22483c6d54c6c00f4aff64c05018c8098280a80100ad2dd392987c9b2ac71dc86216a5bc23bd9c0de5d2ab143a0d980e4800582429ac5c9b3b267f67003d264c0501ad4320260a02a1ac8920c471cc86e4a5ed9c548679200347f499301406b50c8098280a80100ad262661dd06cb1455866ec4fbaec126dc0e6e6057710e2f1dc861f3b8d24724eaf2139479080fdd000d1e85a199301516004c8d4c240a6251aa16320008596fb2616002268948589400d1fd2c4d9301406a1686ec51600798323530a424f232785ac55be618bacab1c7721885ee2cc6400ca2d5fa316f003d264ed4d1e85a180545801e60c8d4c240a616b796f1cc86832253a8677616f0000501b47a1686,
  0xebc00d1e85a1bd264c0501ad4320260a02add2b3a1d89c6ed5305a5b6233831ebb1454156ed5fef3c869a0da9b6192e1212e0017992c777af92bb57f1f0369098612deb002c6146f3bc853118725c17267c32e480011456e49eb4cef208c729934c7ac00d1e85a1bd264ed4320260a02add2b3a1d89c6ed530405019a5b63ab1cc86b05a47706671ac515654bcf41d32338cc0001589693928ec826fac671a5471800bcdbe14dbe0000501989691794eb525fe540e18645c4b039478ec004eac614752bce4c634460c970d4800114545ba0e4c84b0f184e480001406eaf9255a4219a395811a0403a618571653feac00222f2146ed5fc7c1e8380d9afe48000144515933eaef208c822216ceac008661b114541596e4c84b6103a0f1a51c873bc9a500347f4806320280ab74a1686ace87627c8c9ef3b1aec5ff21a6836a6d18,
  0xc9ef3b1aecc1303985a38bc7208ef28cd170783898d770e84e6ba421b7490034764ed4320260a285a1b74ace874bbd2c9ef3c6c7321ac169341ebc6610b4948061038235ab4100347f499301406b50c8098280aa85a1b74ace876252ef2327bcec6bb304c0deb9180f8cc7220b1b1e74cee31b001a45a84208d20c6c004eaf251d3d13a6d5de6e8cc00d1fd264c0501ad4320260a02add285a1ab3a1d894bbc8c9ef3b1aecc63177ae6510e461dfb81f34c908724eaf213977a3438a39204f40e9180001406627c8c9ef3b1aec8bda408c7245e464e8385dc4eea147908480787abb94f1864600347f499301406b50c80982a62685a1b74ace870a3c8c9ef3b1aecc13034fa6d9b977ebc77ee07cd30724eaf2139479080f7ac00f4993320260a02a4ba85a1b74ace87c9ef3b1aecc1303627c80193e9b66e60443ebda44e872,
  0xf4805018c8098280ab74a1686ace876252ed32f28cc510380f0791753e650e042185776c44e0fd3298c460fc00d1fd264c05018c809828dd285a1ab3a1d894bb27d0477d32f21c8822234945fc80396c0653eb16c65caf311b4c000420d5a0d240015851bb53eee07c0414bd3000d1fd264c05018c8098280ab74a1686ace876252ed040f8cc72208886916c10917067c84fac5b19bed04001145415972f2000bc856146ed8cf04c0e3300347f499301406320260a02add285a1ab3a1d894bb2799443690724eaf215851bb53ec126d043039ba335dc0e1391755fa80d46611a2cbcfc1d040064cc8098280ab41c9c73219a3c9c00f499301406320260a02add1894ba85a1ab3a1fc8c9ef3b1aecc1303d066194c43d31a3d247203e33c9c00d1c0501ad4b1877ee34c1ca330381e53f4c00347f4993098280aa85a1ab3a1fc8,
  0x8bd6805d7200347018c8a1686ace87a3438a39174f40e60400098280aac168c6bb0400f4993014063202ae1c721cef21485614447987c9b2a48172f003d321d961118140413ff24000146b2248311c4700347f499301406320260a02add285a1ab3a1d894b8231cc86b05a3690661084345fc803b3f5b13a51f524f5819ea7bc36ece1c46e8172e1c00b1752d48000140686c0d5145951c5214d74bcf3fcfc0015c594f981bb27ac367b16400d1fd2c4d93014c80982add285a1ab3a1d894bb270fe6194c43d307753c72d25a045e8b08e8c9915fb187dbb4230000501af28cc510381eee14f53c00f499301406320260a02a985a392c72b1454156330380f0795798d3f1983a041ae5806dd3000d1fd264c05018c80982add285a1ab3a1d894bb4c5b2f28cc3f1440e07bb853c3f000051e47220888d2517038235b16c00347,
  0x656215c0320521f09000a1686f4ac8b26cb1684697801ace875456e96970a4a934c1421744e9f24b6127de670e6f30e003d2c4d93016d4320260ab74e1d3f1dc862144757ad85def21c99f7628ba314bee05f3a1da5dc00f48c80982a14856146edc6317606421704e5dd7700005019479080f90800f4affc4c05018c80982add285a1ab3a1f874fd931dc8621447986cab1ef0d9c0d03e48ec99fa2e8c5794b1a3b8968455094715d5e00347f499301406320260a2dc0ab74a1686ace87e1ec11c873f26f211c5215851bb718c5d8110eca9205c0380f07ba89952b119ae4fc3a0f172874a92bd3f0000501ad41c873bc847b605215851bb65392c555fd7710c4e51fa80380f0791755d2b9093f0d4676b972b54a9041e48b0c5780e12bc48bbab9414ad2caf9728d23f5f210c00b60b2401f42c800bc2b92befbbe9092bc00,
  0x4a4105862b57cc10643545e2b001464a4174a4000e8365e0360000501942bbc0d4ac5b00147007975192b02aef4f45714000b2151a9687006b3a940064c05018c8098280aac8b26cbf4b2aca57998450131840e81e50a4b034725819fa8aa192c00d1c06320280085b0791a078000140651d421380dbbd2b92c00d1e85a1bd264c05018c8098280a977b22c9b2ef0c2b09c831f608831d88497b0e68e4b00472ace87545709324d4a0383052bbbdae0e980468570794793000d1fd20140632028a1686ace87146489c80e16e7345d7e0e1700000697a4c934384a0c1041614a000f48260a02ab22c9b2ef0c2b09c831fbcc5a11b0e0905d4c2729cd70609870b5820034764c260a02ab24775e5840e83609072639a217c2400285a1ac8b24506129d09002ace875c292a4d305084ea7aefc942400347b22c9986198536809001,
  0x51fa05e45016c47acc4c16857a1d7a0db764600d4ad566b88532000b22c951f6abc5791698450a9d5e4000380f55c0f001475084ea7aefc954200347a1686f4805018c80982a0e1931a88b22af2147d8e5002e4e488ce6111f9300347a1686f4b1364c05018c8098280a977b22cbbc18220c762124c216a50e87267e8ba315f5800d03c0c5094752c4c1685717d3d0d9a1065190e03800347a1686014c8098280a977b22c9b2ef0c2b090198220c76213d2cab299308592ea561c02acd70a1fd103c1e4ad600e9a6a8aa10e80001406b22c9b2ef01d88451c5b1744c15d7a4f436f44a9040af57fd100002f45464801710918f4400d1e85a1bd2bfc05320260a02a5dec8b26cbbc30ac2406608831d8849308592e2b9c80f9cd2b8d16161c3c9ada69b1870000501ac8b26cbbc0831d884a964851c5d142b3a1c5b130574f436,
  0xb1acabb0310de2a5a95540108199901e96806926353b533cce724fd7d0e6749e5311f40034700402b4af3b1acabb3aec6317a368e502f14d04e0fa0f98fb8a441a5723d5a9671cf591b6ba940b9b910df286d003be5f934a0a81a08000f43e6560f002f3b2a13867800fba0001933211cd1e85a1bba00402b4b86496dbf494722ef3bc6c6b2856bb3aec6317e808a83e615fc4eefa91a343197d30a39231e87c121400555c5a986555680de0d06d0042126353b533cce724fd7d0e6749e53108a001f47c2ce7d000d1cc84700100b86f499351c8bbcef1b1aca15baebb318c5c25e091f98d800f68d6568eee2914b5404d15c1201b13a3a97c6d22800118554bc8b003d23211c00402e1856922178644e097824db80157a0000524eaf21cc8656d501ad4700347a1686f499301406320260a02a0e06a22c8ae4ec8b26cba940f,
  0x642e40034764cc800402b4b86f4947eb8315723d5ab961cc765023794190d66ba2e6e4437cab900000402b494722c51ebad662c7f215677915c5ab96068731dab946d2d502374d105287be7803d0f8eb385267583764b597a9ed3f5ed0006b2269162d8b002134f9bfe58311dc85ee19084c00d1fd264cc847285a1bba00402b4b86496db51c8b7d12f096de147aee091f6003da686d89a9b13a5f4c1481fc85121676eeee7915c1d884bb64506ca1499e00dceb3859275b59aeae4b990ee9721710d133e08b9800ae5c42a1c4002d742606ed6cf415ea7b4fdc840096d341ce9bbb721a6c001ac8989a260013e85e9b13b2196eed1cc6d000451512f4bc00d1fd264cc847285a1bba00402b4b86496db51c8bbcef1b1aca15aecebb12c631722ba0ed2826fe8d0c68e4b5341206d48d8698415eda917d0771f1907d000bc6f3,
  0xad2bc0854266452396ed1244e08500002b48831da29b5c7f2140159c0abe924425000c7b5698cf339057bafb924a828ca07b109002d2b5cab2d0dd7b1ee251ee0000100af02113d85c1602b964aa642143c9412a000c847347a1686ee801b4b8600925f488b4bef01d988c63170f980a3431a393d70fb44e1a09924fbe9ad6b400ae4d14e2fb42538000c8d1e85a1bba00402e1bd222d2f20d1c6203e60318c5e8da393d97d482155b6b6fa70c00be8a8729c3416fa002b9be9052d1cabe800d1d933211ca1686ee80100b86497d251df44bee49846b2248354ef01dec65ffb80c590b900064cc8d1e85a1bba004027d025b92f21cc868895b1aee400347f49933211ca1686ee80100ad2e1925b6d4722df44bc25b7851ebae684ed7ed18b7b6e45f9bfb9000d1d9332285a1bba00801e19257d3d21469a0c69b13ae41dfb8,
  0xbc88455c000040202fae502b89146b225570609255c001cc86572b800347f499332285a1bba00402495472170dbc6f2118551cc864c55056f8b04866eba28b1834ae228003d23211c00402b4b8664d479f80b158515027ad62ba2d8b7058461553613bbe4ca7fc3eebc367b5fe1783bb4c3400bb30dc4a7ba09bf05800d1fd23211ce199351d400941611b4b96a0e6220fe24ae83800d1fd23211c00402b4b8664d4715851502ba2d825b7a17b58165178211b4b96a0e6220fe25102b8a732e6737915bf2562fe17002baaaede44335cd333ccaacbe2febd8de2ba67700fe2b800b58d335667be0de2bafc958bfbe0003211cbcf801204183b82003d23211c00402e18560978285f80138554da17003d23211cd1e85a1bba006d2e1802496db64d4722df44bee4b2af0212f21445cbb5ad4a88597e5093fb4105386008500001,
  0x96c0000402e5ef02088491645003d2bfd9332347a1686ee80100ad2e18851e47296fd4b1bbeb140abcfa1512611ac8388950552d921ad6731d575c5f394e9f4dd95662a9acc79b1a88a800d1fd2bfd9332285a1bba00402b4b86496db214791ca5befbd4b16c602af3e8425b7a221ac685615b9ac869b24569d906a04417c4156bcf046cfb40e54c61c06d44391dd384e878cc77a0faae90e43fa3510003e4fa2a9f17dcfd3e80014c4622ef04c48204958028000055cebbd40005322c8b003d2bfd933211cd1e85a1bba00402e18851e47296c52147be13a9f573aef500ab2af3bc083c9a2956aa06b7be00347ae159572ed9ac7cee26c6415c00347f49933211ca1686ee80100b86495472167e55ecabc30f9fe28bc87321884f4150638660d18d214001585c6222800347a1686f4993323ba00786009472162855ec6146f0,
  0x14856147aeae2edc4b18a0b170c02f9940b22dbfa368e4f92d4d04e9407d1e87c5ab8b61889985672ec488362f6bc37a3800d1edab482f1f47a1f076226de0c02567adb81bbf792f6834a141592781cad64e1404fd7a60d000c84718d09ad2f4852147ae64e85a1ab2ae347ec456bb712a08309940b22dbfc6317a368e4f93413a501f16a4b586226642ed38ed0bb00347b6a85a1826ac82f6ff18c5e8da393e1f47a1f16abcc4806e61618610de0d657958bccc420d4b6fb51b8cf33ace7c1c93f5860003e83e63a441b59c1b00347a1686f4aff64cc8473ba00402494851e472efa5bb2ac7bc0828a55856e6b21a6c635a0ee05fe2444b16bb56b9751811994131061c63400d1e85a1bd2bfd93323ba00402e18851e47296fbef52c5b180abcfa19171e5122aa4e6102e921ac8386db388950b648624ad6755d7394e931dd9,
  0x98712a08300bdbf45c184d13e13821942641f47a1f1380dfbfd5f570034764cc84718d09a85a1bb1ac8c745ab3a1fd21485614536a82b8bb2f3c4bc0a0aa000046155734d93600347f49933211c63426a1686ec4c745ab3a1c5215851bb712a0a9f0c02f99517061344f84e5cc21940461eaf361848a82eec9aa0003d2bfd933218d09adad1e85a1bb1472b2b4a8eebac5b18ec738791cba1914e81ad5031c8631c00d1e85a1bd263426b6b081ac83f4c929c80bb5a73995b366ed9755d73a4c7764c700347bfe615615bb7a6b7626c3a1907685f3a000f4aff32026b6a85a191cacad21ac8354154b5a24b65cc755d717ce9f4dd99915931e6b6a26cf4c008919d0c22400147bcaf0211ce003aeae2f2ee472f53ae002c5b1af36d4791c80a3b00014c46bc87321bd06d5ce198ec735b5003d264cc84718d09b47a1686ec6b2
]
private def stream2_2 : List Nat := [
  0x601c50147002f3028531548bf423e52412f4000d1fd2bff1364cc863426a1686ec51cac8c745ab3a1f8b96af2bb7b91cb041f55cc0c0af013169db3a2c82a315820800d1cc847285a1ab3a1d31503ce08837f060a4c400d1fd23211ca1686ace879b4199b9171117f114544c531002f31540a02800b16c6bcc531188b4c65a04866a82f21cfd05265a0007202aa00019332347a168663426ec51cacaa0e2c732195056c6be2c00d1fd264cc84718d09adaa1686ec6b231d16ace87b5852158514daa0d5eedc4a820c02ff01bf99517061344f84e5cc15940481f47a1f089bba3a67b8b98476b79afb6fbf0c606ae62c87ccf414d1ad9cab85017d78b0022f6bc376bc00b6852158511e87c22476b7adbefe06792b9285053e1e0728eb384fdadab6003473211c63426a1686ec6b231d16ace87f4852158514daa0bc08420eed,
  0x4f400d1d933211cf485215851c4a85a1b9400402e1a820bc3d0ca1948c15554771f19064000d1e85a1bd2bfd933211c63426ec6b221acab1ef0a4e7373876ec88420fa156d589ae6c641a869fb80c03cb16e91158860c5762000a1686f49933218d09adad1fb1472b221acab1ef0c2b09a4ef3118551748b9ca735c687aced26d4791c80a9cc00f48c84718d09b47a1686ec6b221acab1ef0c831f158518a05ca48300be9322ef31d88420eed996501f47a1f167072640f9806bc374e03169bbfa4c000f8336a43e00285a1bd264cc86374709bb1472b231eb3a1f8bf02f21cc865415b1ac8600347bfc26b6af21e472e859d5615b3a26bee26c642f20006b20d9d66c3067400d1fd264cc863426a1686ec51cac8c745ab3a1f8b968821cc86ae15056c66f43c0e386151c886cd31c0f04bb2eb14fc000147bc446155718fb4b,
  0x48150453d
]
private def stream2 : List Nat :=
  List.flatten [stream2_0, stream2_1, stream2_2]
private def exports2 : List (Nat × (Nat × Nat)) := [
  (874, 0x100000041004100, 0x2000000000000),
  (699, 0x54080100c020800, 0x800000000000108),
  (480, 0x50865808820090806c0, 0x4000000),
  (449, 0x883000000000, 0x200008802000000300000),
  (933, 0x5100490009080000, 0x8004000000),
  (595, 0x882008000000, 0x42400000),
  (738, 0x821000000000, 0x2100),
  (943, 0x4002c010090a0000, 0x4000002000100),
  (379, 0x4000401000000000, 0x80400000000),
  (168, 0x0, 0x100000000000000000908),
  (983, 0x802000000000, 0x4002000000000000),
  (662, 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x40000),
  (660, 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x200000),
  (835, 0x80000000000000000000000000000000000000000000000000000000000000000000000041080140, 0x800000010000),
  (652, 0x100000000000000000000000000000000000000000000000000000000000000000000000000000, 0x200000),
  (648, 0x20000000000000000000000000000000000000000000000000000000000000000000000000, 0x40000),
  (647, 0x1000000000000000000000000000000000000000000000000000000000000000000000000, 0x20000),
  (645, 0x100000000000000000000000000000000000000000000000000000000000000000000000, 0x80000000000000000000000000000000000000000000000000000000000000000010000),
  (642, 0x200000000000000000000000000000000000000000000000000000000000000000000, 0x40),
  (639, 0x800000000000000000000000000000000000000000000000000000000000000000, 0x10),
  (635, 0x20000000000000000000000000000000000000000000000000000000000, 0x40),
  (632, 0x80000000000000000000000000000000000000000000000000000000, 0x10),
  (844, 0x8000000000000000000000000000000000000000000000000010000, 0x8),
  (628, 0x2000000000000000000000000000000000000000000000000, 0x40),
  (858, 0x8000000000000000000000000000418006004108, 0x100000010000),
  (623, 0x200000000000000000000000000000000000000, 0x40),
  (618, 0x800000000000000000000000000000000000, 0x10),
  (680, 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x2000000000000000000000000),
  (682, 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x2000000000000000000000000),
  (166, 0x0, 0x20100000000000000000200),
  (164, 0x0, 0x900000000000000000008),
  (703, 0x200020000000000000000, 0x10000000000000000000c),
  (857, 0x200020000000000000000, 0x100000000000000000204),
  (841, 0x601a882006080000, 0x10004),
  (827, 0x90c000000000100, 0x1010004),
  (837, 0x48206000000040000, 0x800000010000),
  (875, 0x1104001000000000, 0x2000000010044),
  (864, 0x10000000000000000000000000000000000000000000000000000000000000000c21082004200, 0x10000),
  (846, 0x10001000000000, 0x4),
  (852, 0x40000041080140, 0x800000010000),
  (689, 0x6000000, 0x100000000000000000000000000000000000000000000000000000000000000000000100),
  (868, 0x10c000000004100, 0x2000001010004),
  (821, 0x10c000000000000, 0x101000c),
  (657, 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x800000),
  (670, 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x800000),
  (678, 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x800000),
  (654, 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x400000),
  (661, 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x400000),
  (668, 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x400000),
  (650, 0x8000000000000000000000000000000000000000000000000000000000000000000000000000, 0x100000),
  (664, 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x100000),
  (672, 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x100000),
  (644, 0x80000000000000000000000000000000000000000000000000000000000000000000000, 0x10000),
  (838, 0x0, 0x30000),
  (872, 0x40001000000000, 0x10004),
  (8, 0x0, 0xa00),
  (725, 0x0, 0x2000000000000000200),
  (4, 0x0, 0x208),
  (6, 0x0, 0x300),
  (625, 0x4000000000000000000000000000000000000000, 0x80),
  (637, 0x400000000000000000000000000000000000000000000000000000000000, 0x80),
  (643, 0x4000000000000000000000000000000000000000000000000000000000000000000000, 0x80),
  (620, 0x10000000000000000000000000000000000000, 0x20),
  (627, 0x100000000000000000000000000000000000000000000000, 0x20),
  (633, 0x1000000000000000000000000000000000000000000000000000000000, 0x20),
  (640, 0x10000000000000000000000000000000000000000000000000000000000000000000, 0x20),
  (2, 0x0, 0x404),
  (3, 0x0, 0x804),
  (616, 0x2000000000000000000000000000000000, 0x4),
  (630, 0x200000000000000000000000000000000000000000000000000000, 0x4),
  (722, 0x0, 0x40000000000000004),
  (823, 0x8824000004000d42, 0x40800020010000),
  (674, 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x200000),
  (665, 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x200000),
  (663, 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x80000),
  (659, 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x80000),
  (649, 0x400000000000000000000000000000000000000000000000000000000000000000000000000, 0x80000),
  (631, 0x4000000000000000000000000000000000000000000000000000000, 0x8),
  (617, 0x40000000000000000000000000000000000, 0x8),
  (615, 0x100000000000000000000000000000000, 0x2),
  (165, 0x0, 0x10100000000000000000100),
  (163, 0x0, 0x500000000000000000004),
  (860, 0xc01000000000, 0x4000000000000c0000014),
  (162, 0x0, 0x300000000000000000002),
  (855, 0xa000000000, 0x2000000000000000000a2),
  (856, 0xa000000000, 0x2000000a2000000000002),
  (692, 0x40000000000000000, 0x10000000000000000000e),
  (869, 0x12080000000000000000, 0x100000000000000000006),
  (727, 0x0, 0x8000000000000000800),
  (724, 0x0, 0x1000000000000000100),
  (723, 0x0, 0x80000000000000008),
  (721, 0x0, 0x20000000000000002),
  (688, 0x6000600, 0x20000000000010000),
  (845, 0x40000000000000000000000000000000000000000000000000000010000, 0x40),
  (822, 0x4180882000000800, 0x8002),
  (828, 0x4002440, 0x100000000000000000000000000000000000000000000000000000000000000000000100),
  (1, 0x0, 0x802),
  (5, 0x0, 0x408),
  (7, 0x0, 0x500),
  (0, 0x0, 0x102),
  (877, 0x82048020000c0c40, 0x500000010000),
  (878, 0x840000000000000000000000000000000000000000000000000004000108, 0x800000010044),
  (879, 0x10e000000000000, 0x10000000100001010004),
  (881, 0x1106001004000000, 0x10004),
  (882, 0x1000000000, 0x400000000010004),
  (884, 0x68406000004000000, 0x40840000010000),
  (886, 0x1004001000000100, 0x100000000010004),
  (887, 0x1000881004000000, 0x10200000001008c),
  (888, 0x1000001004000100, 0x102000000010004),
  (889, 0x9000001004000100, 0x100000000010004),
  (890, 0x1000001004000100, 0x100800000010004),
  (892, 0x1000411004000100, 0x100000000010004),
  (923, 0x6c00001000000602, 0x820002010000),
  (355, 0x4000409000000000, 0x2000000000000000),
  (865, 0x60006, 0x2800800000000000),
  (405, 0xc20428000000200, 0x1008),
  (568, 0x8210000000000000, 0x2100),
  (529, 0x8c70000000000800, 0x108),
  (192, 0x4000000, 0x100000000000000000000000000000000000000000000000000000000000000000008108),
  (977, 0x1000000004, 0x10000),
  (907, 0x4000000043004300, 0x20000000000000),
  (277, 0x2020206, 0x100000000000000000000000000000000000000000000000000000000000000000000000),
  (592, 0x906000000000, 0x38000000000000),
  (743, 0x2400248000000680, 0x800000800000000),
  (258, 0x808180000000000000000, 0x8000000890000000000000),
  (313, 0x3000000000000000, 0x9000000000),
  (115, 0x6400802006004100, 0x800009000010000),
  (656, 0x4000802000004180, 0x802000000000000),
  (409, 0x6400800006000100, 0x800009000010002),
  (63, 0x48000e006800000, 0x0),
  (949, 0x810000000000e000000000, 0x600000),
  (348, 0x1140000000000000, 0x220),
  (862, 0x4084800000000000, 0x2201000000000),
  (446, 0x2c2004200000, 0x800000),
  (435, 0x184008000000000, 0x41000000000),
  (565, 0x400000006800000, 0x1008000000000000),
  (223, 0x4880000000000000000000000000, 0x48810000),
  (945, 0x900000000000, 0x2088000000000000),
  (433, 0x600000006000000, 0x8),
  (559, 0xe60000006000c00, 0x0),
  (478, 0x0, 0x100000000000000000602),
  (784, 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008812418003000800, 0x2000000000010002),
  (893, 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000802418003000800, 0x2000000000010002),
  (463, 0x6000602000000000600, 0x0),
  (362, 0x400000000000680, 0x1008000000000000),
  (452, 0x202000000000242000000000, 0x4010000),
  (583, 0x680, 0x181000000000),
  (292, 0x108080c, 0x10000),
  (283, 0xc, 0x4010000),
  (336, 0x10c0000, 0x841000000000),
  (588, 0x4900510009080000, 0x80000004000000),
  (299, 0x10c, 0x841000000000),
  (955, 0x800000000000000000000000000045800204000e, 0x100000090400),
  (567, 0x4900510000000908, 0x80000000000400),
  (393, 0x6000400000000000600, 0x4120000000000000),
  (604, 0xc20000000000400, 0x4002),
  (971, 0x8820008000000810, 0x2000181000000008),
  (402, 0x400000000000004, 0x10000),
  (895, 0x60002c0024000c00, 0x10000),
  (523, 0x9080800000000000000, 0x8400000000000000),
  (560, 0x8800ac2006000e00, 0x10002),
  (298, 0x8000000000008204, 0x2040000000000000),
  (870, 0x1000000000000000000008a10800008088200, 0x2080080000010000),
  (445, 0x6180410000000000, 0x1000000000),
  (913, 0xe8108100090c0000, 0x400003000000000),
  (562, 0xb000880008080680, 0x1000010000),
  (967, 0x11040000, 0x41000000000),
  (840, 0x4018000000080000, 0x14000000),
  (70, 0x8000000000000004, 0x2800000000000008),
  (704, 0x108000000040000, 0x2000000002010000),
  (369, 0x5140000041001100, 0x20),
  (174, 0x10000400060a000000000, 0x2000000000004020),
  (577, 0x8200868000000000, 0x8),
  (385, 0x6000000000000604, 0x800002010000),
  (53, 0x202800080000, 0x2400000),
  (321, 0x100004c000000680, 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800010000),
  (376, 0x3000140009080680, 0x800000010000),
  (199, 0x4, 0x10008),
  (526, 0x3002000000020000, 0x8800000),
  (641, 0x200000000000000000000000000000000000000000000000000000000ca006800808, 0x100000010000),
  (394, 0x4000802002064180, 0x2800000000000000),
  (311, 0x10000000060a000000000, 0x2080000040200000),
  (428, 0x400042a000080084, 0x2020000008010000),
  (264, 0x100000066a008080008, 0x22a0000001004402),
  (173, 0xa000030002000082a400000000, 0x806000088810220),
  (695, 0x4000000000004108, 0x8400000000000000),
  (551, 0x8006800000, 0x181000000000),
  (347, 0x1000000000000000000004018802002004108, 0x400000000010000),
  (138, 0x184, 0x201000000000),
  (979, 0x1000000000000000000004018882002000008, 0x400000000010002),
  (580, 0x4000c98000000000, 0x3000000000000002),
  (941, 0x1000000000000000000004000982002000108, 0x400000000010002),
  (231, 0x80a18080002000908, 0x3000010000),
  (671, 0x401051000000090c, 0x1400201000000000),
  (9, 0x601850000000090c, 0x1000001000000000),
  (412, 0x8200000002040000, 0x2800000000080000),
  (753, 0x8000980000040908, 0x2400001000090000),
  (61, 0x8810000080000000, 0x20800000),
  (391, 0x4000800000000004, 0x10000),
  (399, 0x1006080000000004, 0x20100010010000),
  (316, 0x4a000000000, 0x1010)
]
private def stream3_0 : List Nat := [
  0x270f792b96c30217c15aa1762f70003f57e8f5a0e2b256ab7842076106ea99632b7daa0a3482a0571a00181852d0d08f2750223de3480028086a3bc68000fd5fa3d68c7071592b55bc2103b083754ec624aa1002afa3411e2071a5cd02e47419cbf8348d200231c4a838ac959ab586415828ade60ac119632b8c021041b897b830dfabf47acea92591845006c26bb409e214923ed8788e924815020a0a3394423f1a22744289c001fa3d68c712a0e2b5564b7982b045c230dfd41e7d51823000086518e2541c56611dc4c6d224fedda261186001fabf47ad0ca29c638ea1a44588a5c0145e82db7281ee0fc1c82ee25cbaad2dce640dabc3523623b24b0b837c6187826c8495f41c0006f8d58c34328ec5087c28e30c000780ec4d9ce13426c00229bf57e8f59ca4178c707dc4889106e80d40027f04d63b0007eb0ca29c638941482b0517e8f59ca41f838e263b2b48d6171cb82a06040a3b9360ee1f0b6397,
  0x5bcb858285a8dac11fda612c85802eb5e7e2a2198add0f21c638a88000fd1eb4328a718e2541c564acd5ac69712fd5d53dc0d222c453997691ac2e39673c0a8159790369d50ca9673ee78003f57e8f5a29c63838ac959ab586415828c697b8e25d5069116229ccbb40b8e59d8c4982ee7d5f1378ee5003c0765b2181cbaad73caf1cf000112de1cb39600118e2541c5670c82b0518d2e25fabf47aceaa29bdc0d222c45399230ed0ae82a0565e40dabc496de23b3b4001071594320a31a5ccada5b230d82b04732001fac697b914c3488a0c01edcbb99732001fabf47ad14e31c4a838ac959ab58d2e25d53b1892e7c9bc777361dca03786d25748102e2ba00219463895071592b356b1a5c4bf57e8f59d511809b1251413243ade023b9b8784081739b000fd5fa3d68c712a0fbea762072348007eafd1eb4325f114e31c4a838ac959ab50ac1456f30560918042076106e25ee0c375513a3585c8d21c5d113b,
  0x1062119b33573e501ef25713d10cb645710ab74b5947610991eda6400118e2541c5671a5c4bf57e8f59d539e865135232b256ab783b0831085fdcf89e0cf15d4ca480be278002b2566ad56f2dd09a1682b9192c8a841585f8e913ca3a003f804c4f0007eafd1eb4325f118e2541c564acd5ac69712ea9cf44d48cb783b083108ec624b9f280f792bc575ba5fc26c772328a5508850be5b0bf80086514e31c4a838ac959c69712fd5fa3d6755135232b55bc1d84188457c5017c3de4ae19c3fc5726ea65d0181300fe00700c0be1001d46d2288000990d582a206989e36915c001be378315440007eaac959ab55bc1d8418845babf82685a0ae464b22a12fe2142f96c2fe002279473f8f7409a5d3e05fc1e17f000fd1eb4328a718e0e2b2566ad634bf5712ea9cf2880d222c452df0b411e36add22a6392300c0f61dd3aa9673e4cca00116f0f19caa460010ca29c63895071592b58d2e25fabf47acea9cf44d,
  0x7eb0c97c4538c712a0e2b2566ad634b897e8f59d539e89a9196f076106212278717451c09d9387bc95cc09802d80e82f93a016034159642b85801b84d232a84080fc01a001fabf47ad18e0e2b2566ad634b89754e789d00b76312505aa108011493a0201a034003f57e8f5a192f88c712a0e2b2566ad634b89754e7a26a465bc1d8418842fe04d32140270e7d4b2758ae216278672f00a415bbe2c046426c4f000acd5aadd27a1340a91989e000a022a02af009e8678ae001ef4774ae9311482a10a570c00374c8001fa3d6864c8631c4a838ac959ab58d2e25fabaa73d135232de0ec20c4217f4c8a593a81310a590bc1810cefc96ea7909a5009e91902a04c00029056590b00572c8001fac63895071592b356b1a5c4bf47acea9cf43289a9196f076106210bfa64868a593aa2a49113c9d8130cf15de0013000b74a38570265907f02b8e804c003f5864be20e2b2566ad634c63712fd1eb3aa73c9196f076,
  0x2d51340034281cc79ea83a0883edeec194bcc4d7f2ef2d600227b4281cc79ea8f61fa0941f958412001fa3f57ad0ca29c63895071592b356b1a5c4c4d01a1a44588a2d68241482b2c01348cc4f868e51df06026e4cc08c4f0010c99b463838ac959ab58d2e25fabf47acea9cf44d48c0362986911622a27c4a2d6824b20290565802691973ea849b8608ef110a02be78d13c003f57e8f5a31c4a838ac959ab58d2e25d539e48d14c06869116228b5c4f412e7d4b2752f02143f93b78051d6eb48028824003f57e8f5a31c69712eaa2980d0d222e27a1941206d048007eafd1eb41c564acd5ac698a603434b7889ee51cfc4f000fd5fa3d6864be229c63838ac959ab58d2e25d539e48c0343488b114ec624b9f57d13de32992801803dbde740b752b8856365aca3b1a4e6f5cb580026e1e03b13b31c4d05139d0f6f189981178c000cc39d73a000da1b21442880045383918e34b8948c034348896f0e8227800,
  0x81cc79ea96a2fc18cb5a485960d40680089ed0a073d47a29d94231f65a874c60867871280044f6850398f3d57f307606a547b4c292b2f7562ac8c92b05e8b6e253894121803f44d2d4b80ca85270b1340044f685039fcc0d4a8f69852565eeb6e0eaf42d65fa2e1950e61f1d72d02589b9ec20900113da140e63cf547b0fd7a20fd4224865a1f1d712a89400227b4281cfe60ec0d4a8f69852565ee03504aaf894648458651024b5eea5c4bcbbd7f192000ac97996b5960d967052590649f93f365e9e143192000ac97a2db2d6bcc3f2e00a4b60aa3237e4c893c27a89400227b4281cc79eabf983b0352a3da6149597bab101a825c49602d421ccb19511622497209000194319962c00002103e2aee240044f6850398f3d51ec3f41282158e3e97c3de4b00340044f685039fcc1d81a951ed30a4acbdd58ab25e8824b5af32b00d41f44d59e65429b8571cf0cbe20900113da140e63cf5606a547b4c2a2e064,
  0x6c5ad670525dae40112627f640511800562ac8bf2f22d614c2dacb5da6441b3f25ac9e04422344600158ab24dc1081f1552fa0d8b5ace0a4b21913f24f09e9370005645f97916b0a6b21913f24f09e93700089ed0a0731e7aa3d87e8211f4f79eca584d0be186aed1ec00227b4281cc79eabf983b0352a3da6149597bab1564649582db01a9b83007b0fcb80292d80e67ccb53910cce49c9000070108b715506c7cc0044f6850398f3d57f30760b40d4a8f69852565eeac559192560bd16d96b01b12a2e2340847ccbe8730f8eb96812c4dcf6137000564ac17a2db61c0d41faca4d414e002d83e6d98f98005605f82017d0e6eb9b0c4a00113da140e63cf547b0fd0423e9ef3d94b09a17c30d5b00340044f6850398f3d57f307606a547b4c292b2f7562ac8c92b089b1287b38932a5a80686532a00227b4281cc79eabf981a951ed30a4acbde0ec4a1ec21c4224832a0d44486a2aa4d4208081ee65400342,
  0xc0abd6915806a1080044f7f307606a547b4c292b2f71ec034fbab5560ad11a2f14c05f8420805e0b71f6afe502d04a2bdd3ee0015aab05681081f1552faf4e048362d69ed672870bccc08f2d97f6ff18a2604da9800034281cc79ea97e2d45ac312cb5b2f4e04b304f6a1cbf00089ed0a0731e7aafe60ec1681a951ed30a4acbdc7b2b5560ad17a2db2d6c9a253258b88d021209322f4d3da7d4680015aab0568b24ab3ed0aa16d40991250d98c880089ed0a0731e7aabcd6f16b60acb18232b4c4fed41bed4467dddfa9e3ee00227af45667dc8a03563eb4d3b30e7a89a87fc003ee0001c03e214b31eeafe4bc88c0044f6850398f3d57f307606a547b4c292b2f71ecac581b2a324ac0cab925e2989fda837da0351188b0ca204b512e0847cc4423401a0004208028af756a25c01a001302624c4001a140e5602183192e786bb8c9bd306c2213daf14481797880089eac5593031ec9b991a230840f8aa97d,
  0x7aa094120fb7bb0652f3135fcbbc1f00089ed0a0741d01a7dc1f2b5560f413c08b1024b5eea5c4bcbbd7f41d000ad5582db61cc983f3255c09f42f3d34d4b26003ed23ca053c00089ed0a0741d01a7dc1f3bf11620496bdd4b897977afe07c00227bf983b05a06a547b4c292b2f71ec034fbb5c8b91b5598bc07c5612416b0f021568c747e488d3c00927e0f80044f8daacc9116b782b4de983606a9ed6ba481141e0a12d18286e0db8bc178002279222d6c5c3f2d706cf053940178200159acd59ea3df685a626a049141924400227b4281cc79eaab30fc1803da8f2d6b5c2184140e42434bc1256f04002cd59efb5f785a502b7147b3a51e00227af42d6b35f6bee07aa0567a8a8dacc96c3850cc4d236800084acdae3d38120d419a7b4faa1d92330328168faaef832c4dae0006850398f3d53220f8ac2482d6b4c303c30e61a5ae35c0005a8be0603220013da7d4fa001a140e63cf557a16b59a0f4b53d0,
  0x81cc79eac1d8169dd90112832c7c162761eef520c80089eb6d8732664a9f5e9a6a8004447fb1f7a89d98980089ed0a0731e7ab0748c112742c7dea27683200227b4281cc79eac1d562ac981a627f6ca941bed3ee3d5ea3d104e0913b28463ecb4f704e2640603686f5a80600044f43e0617006e0e0b50a598f626fdc264193ec0600044f6850398f3d583a3d5e8a8465a814993ae0bebed921314faff9e9a5b26400038c3e87c00227c1d6850398f3d51eaf513b31f224abcaa9114e1004f700089f07558ab23eeac006c0b8149dd42b2065c0b565bd38109ed1028d66e7dc0034281cc79ea82d0523edeec194bcc4d7f2ef05a00227b4281cc79eaab2606989fdb2a506fb47abd107ca116ab2d01ab6d8732664a9f5e9a6a8007b88404e042ebd6800d00113da140e0c41bc9480d00113da140e63cf560eaf32d60f87ac0b8149dd42b2065c888fbba10320b07b9f700046157917596a2e041f7000d0a0731e,
  0x71c20437a98268cbc002db5c01f9c700089ed0a0731e7ab0747abd44ecc7de8a8465aabd7db2422a8753ebd34b6ff88400e1f0fc9f98224f4a1990b2f70ae396c1700cacbc0034281cc79ea825042b1c7c2f87bc9612c00089ed0a0731e7ab07558ab2606989fdb2a506fb40c112814a159721b20206557bd05dc4a41a86b7428840c80083a4608cc190320640044f6850398f3d583aac5593034c4fed952837da0607a9ee7a8f44130274eca1167b1f65a14c8915455e085e831353c2049a29822400227b4281cc79eac1d562c0d313fb654a0df6a7256006205c0a4eea159032e436405773d306a9edd091703000227aee1fec3a0026a5dc00227c1d564c0d313fb654a0df6a725604c80c2d50dc1bd7031309c0600044f6850398f3d583aac4fbaf303102e0527750ac819722202f06557a1b1ee9c81627200113dea3d14eca118fb2d43686c0044f6850398f3d57423dc8b837802bb9393174e400227b42,
  0x63cf560eb0d7b2bc16f21c1ea0a80bad90fc1803d96e5b8fc193a7e500a000044f68503a0eb0d7b2b790e2f063cf547a82b0543dd57b242329f40b8127a64000abff5aeb4c3f017000efc4588125affc0044f5e0fb540bd47a29d94231f65a8710e00089f07586b05658c1195a627f6a0df6bd9814a159721b4c6b25e9c094f6a1d103307b200227b076489f5e98ff4c6ffd3180089ed0a0731e7ab07586b05608989fdb2c656a0df68f548ef5037a7663e45159aaf626f640044f6850398f3d583aac559303654989fda837da06197ab04d4c802727771d02c408f5264f4437a845a8cb41193410ea61790210a63e176bd961a9a18680089ed0a0731e7ab075e83134d502942b2e4364a480aee0d60d510ba14d400227b4281cc79eac1d1ea4c8f73d47a21bc13276508c7d96911268ffa000874b29a96930e4d400227b4281cc79eac1d564c0d313fb654a0df6818032c80272778163d4993d1508cb52c32f,
  0x63cf556f2d90c01ecb32dc0d2bf896b417ba1a40044f5daabd7db244faf4d2dbfe07ebc131b147f89b41f80089e4520f40d4a8f69852ed7dafb940a8a664b781f9712821a41f80089ed0a0731e7aa451fd41e81a951ed30a616c303007b2cc1a555a077864001fa3307e002279147f507a0a8f682d0352a3da614c2d862b1564c0d951924c4ac1fda837da0d5ea3d14eca118fb2d318bf5932fc64a9f5e9acb2aa96c130417fcb28840530420fd768730e88ccd7ad60b6add0f1b9112bb40044f6850398f3d5228fea0f0f682d0352a3da614c2d862b1564649583034c4fed952837dabb9e9c0906a0d93da87660b6cc9af12e41ac3517d6a29b96d16b64614d67361590f282f2a023ef7df03cf520d0148b3f67acf81a80089ed0a0731e7ab075869141eb02d3bb207b2a01782b55600ad65ad97a70259827b50e4500044f61af510e27660acb18fb04656989fda83228fb557ac92269c20091400113da140e,
  0xd81c08884e71cb74392fe25ad05eeb2d00113da140e63cf548a41e618a35ea27663ef454232d252c4c8887201481c7c02122200227b4281cc79ea9147f50787b30c564c0d313fb654a0df6a8d07cf513b31f7a2a1196af359c421e812925481c3808b320c4c272ce000bed9227d7a696c843fe2100015903e0429616382d058149672ce00113da140e63cf55860f54c702e052ee4eea15e9c08640cb93da2051acdd4680089e4520f2ed618f510e03e4ecc159631f608cad313fb506fb566ab0226b2545c0861800227b4281c4520f2ed0d2ad55830c4f0f404588125af752e25e5debf98600089e451fd41e1ed0352a3da614c2d862ed0d2ad5582b4468bc53017e1002116e2d9092c98a63257a69f58600089ed0a0731e7aa4520f40d4a8f698530b618bb41f86960acb18232b4c4fed41bed59ab24f68342d60dde9c095989ed7f04823ca1da0846660f75de9947fee46174675aef3c451420d2001a140e,
  0x43800157ab046a6581a037514a28002835641bc372e00a4161fb2490d907800403804a0d58aaf560df93b91445113c440892830de121140010094187c10a50570c240a645000283806abd2494b0ae01892277000a0d578730f817df4969492148170572c4a2800283806abd5822a00c5149207a0ae9262780050701a03000507016028005070120200050700e0180050700a0100089e4520f277514f510e03e4ecc159631f608cad313fb506fb566ab059244d3840150600227b4281cc79ea91483cfe87b30c4ee3d4168280589b5f6bee502a299928d5b2bf5932fc64a9f5e9acb4b6ad5ff2d3514001582fb6489f5e9a5b5a6ff94680089e9dd7828d628ff136a6d000d0a0731e7aafb5f7281514cc96f2d377e22c4096e2821f9698005a6b5c3f2d300113d86303654989fda837daa3596c0b8149dd42b2065c86d3b80089ed0a071147f5079862b2606989fdb2a506fb546bd1508cb5672b001af409492a,
  0x3eb34438722e41a83331f59a002032e00f21c58f8890d4924bc1ae7743656680080692c6aac163e00201c0280cac557ab007c0795f8200660d9259572c2138a88485c22243514a366b08d405f8ba8e03883e001009fa3d6564abd5841f7d407d4503e5c09d9e188607c0011ca3806e9d80040255e1d03eb582949242f8710ae5f62d8342c40f8002830a4161fb2490f4a280040380501958bf982cabd953ed504c91e9a7c6fca284588a83cf50a10640d6d5c45000506ac83f07b7ec14a1bae0108f50004021166dca088a000a0d5942411422c292e011600141c02806ac55907e0f6fd8294375c022c4394a450224db800806fd558ab27f30595832a7daa09923d34f8abdbf11483c9c1451135c02083a8d5496b0545000506fa4dc1b71aa35400283807009faab20a416212391716508b506122600158ab27f2a290e04e51400158ab210818970a9e0a60f1c827000100dfcaaf5c01f44124946015c03924,
  0x804fe57008c88c8c0b8aab0d044c002837eaac8290587ece2c3607f322a34004037eaac5593f982cac157b7e2269c20f28d4dab804107563e9b4002b25601482c39149222936800806ac5593f955edf90e28a51a00201ab155eac1953ed504df93bc4f11422442a2822600141ab1564b8429bf60d85f01e3901140013bc4f0f913c00403804a0dfabf982cabd923d34f822a0f9681160f9ea1421062303206b86e4b8b33f60d85a00028380500dfaab1654fb54108b2945043e07a0fa181fb2070a50dc0f88947092c1d83e000fd558ab2560ca9f6a82648f4d3e41583e0f93816883ca0489ae01041d58f96800100e013f503c0801b24b1061844145979c5a0b4000806fd1eb2b1564a2a0f2e00fa209ac24b0beb04dca8100100941c0380cac5592af560ca9f6a82648f4d3e03e283090290535c2b340f2bf0400cd259611121a82b94b366359648870e51741f00080cb81169b50f2290de2c9000fd1eb3ea,
  0x804a0dfa3d6562ac957ab0654fb54141f7d49b52dc462e2f54a542459a14d70bd5000ac55808a1101998fbd50010095932a7daa080fac05c0c30db8870c62184512e4b600141c02806ac4368727ec528a314186edc844b0c000a0d580520b0fd92487f1149b400403506fd558bf955eac0c881e04092cab84e4dad083a3e90a6b843545d2cc17da100080700941ab256208125ae079052a1208686f175a10005061e844bf686ef2000402806ac9fcc1f56292e2326d5c01c83694a786f2044c374da002013f47acac5592af56107df528a03e9b4c8ae036ef0c431910005f51c04336e00141c028061d03ebe98b6924a5c5a0ae0189319100100a232e00e4f0d1ca380869b4004020e311a23000806fd558bf982cabcb437e4dab7dea41e2e21ad25a2863e0f03c1915be00201283806ac5593f955eca9f6a822d0df93688b36e52946913102fd8a305300ab4d26adf07823125adf00100c44885450b4c00403,
  0x564fe557ab0226a292d9917d40200481f89e10c2220389e0011c98b0f913c00283806ac5593f955eac22780801296c3a07d7d25d829ae10d48a1180874b600141ab25c08a4398877d30dd2d800807009faab1564ca9fcaaf7daa08b42df83e96c45a6d2260781024b2ae2303206b09cb81039715801bd8611300100a01bf47acac5fc9685be96c45aaf83e9b5f52c0227078b886b0d0a90a137222600201a83804ac5593f955eca9f6a822d0b7e0fa5b1169b5fa3d67d4b001f14a51a44c3288125adc802b6f22600201283806fd55888b0fc1803dbc340e4b9fb01f7901491c24b0769b4003f5562ac9fcc1655eac0b42df82b07d2da707aaa0536c1e5c02083ab1f4b600201ab15640781024b2ae208272e07aa00201c02506ac5fcc1655eac1953ed5045a16fb427aa0781024b4b7118441712941aa122e10a696c00402806fd1eb2b1564fe60fa4b2ae1397025b862424ff80a23b0dc2306a10e8c52d800,
  0x806fe5f4b2364493822844498fa005b5e23a01dea000804a0dfcab25c043c0422910f0ae1bc4f000a0e01ab1564fe557ab00a41382c3f64921fc362e132c8d61581f088534ff04800e4922c00050700a01ab1564fe557ab02271604587e0f6f51fb2ab0a50dd702dd10e15de401e040dfa2ea4b83f13de400080700941bf47acac5593f686e924ff2d3790fa8a404400c7f5e4000806fd558ab255eac10e01e040df925c587aa1bc30882106599e74378b000201a8380cfe557ab02268700f2bf562df81024b68402004c580e81f5f48535c21a8ba9b30beb08d445800100e012b203cac41024b6fd07cab84e5c09301b44f8b0219e1c5800100a01bf5562ac80f0206fc92cbabcb8ba4262c00a6faf3a2c000507008368727ecf0e1b9750d513c003f57e8f59fcc1655ea2a27c1e4390560fbea50207c312060f81f4dba1c000a0d58ab255eac1fca8a438211708537d2fda120730f51012401f438001fa3d6,
  0x5c01b4db86325e0100b11d71400201283806ac5592af560fd1eb3ea03f091f4b236441382c14d2b0f3424044286fa00500623653400403562ac9fcc1655e44de421c71407d241145a621cbb2100d402518114000a0e01ab155eac1fc91379087000c1671407d70853228020fd032086938ad0066bc45000283806ac5593f955eac17d91379087000c1671407d70853229119ff25a2f8d080300749c4742184401680c8a0008064289235e072120a9342001009faab155eac18cb1887c3f487b8a5a65d83506663ee2800283804ac5592e10a7091c51822869c600b8a00100941c03562ac957ab05f6148270587d2fda122496461fc4406c644b84a12357fc968c101f088535f404800c4900080050700e013f5562ac957ab0226f222c2e089e07cfca4810e21831ae186efd83696a438aa497943002f510e00050700d58ab27f2ac157c4f03e7e57024810eb861b9147a80180910a6bc9301c95b06487000283,
  0xd4224ba9b32e621c6b03306c5862d0574588ad64c27000a0e01c02562ac9fcb7e04092c0f15709cb8429c2484e220a5009552474a180a84e00141c037ea0781037e83efd97006d84e6dc3196679d09c00402506fd61220742260a13a7684e00158bf982cf212dc1e8b0a0540800502f51408001061d98fc58000a0e01bf5562ac957ab0226f212dae10a6fa43ac585c113c3129e03e7e5ea1246bcd0824008012545860322b4f5000283804b861200500c50dea3d4000fd1eb2b1564fe60b2af56044de411482afa80f8015028712d808012c311c98b10a96c0004308880d8600080c8422308910a6bd8f8664b600141be970a198baa8a000a0e013f5562ac9fcaaf560f220fbf47acfa80fae10a7090a6a81008028a1a8100100dfc8fa23a0c80395123612140800564abdfa3d67d407dc521c5c021cc4a38086004002830a4161fb2490fe8700040250700d58ab255eac20fbf47acfa80fae186efda1214d,
  0x5ee65a00ad310e9263905746049003c72000a0e01c027e8f59f52e10a6fa61242b0e68543a888630ee4a127180300400403804fd558bf955eac21388b592081bf24b83e2303212e40e22419833000fd1eb2b17f305957ab079109d64c1e8b0eac19bd57d4b24003d52269215f3d50002303ab1f75600141c0686ef55fb1af0d044c004037e8f5958bf955eac17db24226f221388b502b256988910a1fdf524b332b0160bab592002014032ed10035868548b00a137259200201c02506fd55888b50207d603ce83e0cc4622e284ff80525a1f45cc190688b4fd940800506ac80fc377ec1a040b805c05602703300100e012b11167e5242c17aa230a13fe4b45cc342a46e0f380028386efda130687aa00201283806ac55908b21e609e9a7c28450c462a986ea04004037eaac5592af560a040f0206fc92e13bd50de184410832cd0dde742700100e03402562ac9fcaaf56044de428103cafc1024b2ae13a13a8a,
  0xa6fd836c120124848ebb61d6af9b28596bcb89a90ad708a68499aa3a436c19800506fd6123ed504525d71708c8e413880050700e013f5562ac981bf982cf5419a710e81f5f48520a61517091f1d207d73446296d862d80676e049d710c2a65f41d10c000fec040094c2c30c5ae600100e03283804fd5fc87d5fabf08fbfe4b43f61e1ff8a90488798b01002422a035c83a5732e719c3a4002e35c83397200050629c728e434ac6000283804c0dfcc377d2fda120730f5100a501f7f602109a6108662d388007eafd1eb2b1564fe5d5b210a414e1bbac0fb1c80fa4875cd60b63a77e44f93c83300100941c037f305970bac1fa855d38712968589f361010024023ae49a9202020140611639000506fa5fb4240e61e92444003eeac00403804fd1eb2b17f30320b2af6720cc0e01d4cefa98547211685569bd51181f9d5942670ee5464087aa00201ab1564fe557ab06320cc0e01d7e8f59f540c4cec2a06a55,
  0x39677452ba400100c922e21582b45c8ac00100a01a8380cac5593f982cb6829be95b61b5243ae3f20f1081416840140300725e4388ec1782410c2200b76c6a9261fe1b61382c8dd326e91c1b823a6249d200080ca0e014037eaac5593f982cb6d6d0537d2fda1206d8303f50ac12394220c9a254968a1dc84e800b05d73714d26e0b81aa1d63b987a6b07836d88b1221e0200483323a7e84e9a317e2e06d0983982944a2e95d4bb04e09c00101a01403506ac55932a7f30596dada0a6fda1206d830fd47ea4a74f0493890f30402004aa92424750c40076c9a475b0f6220ccfca48582eba15c261dc6a82f04a1b6930d18da3946e05fa6b13ac484c1cc14a2505c2e95d4bb04e1ca0010585b8b83c02d45c0005d2ba85c8b9000330ef1da5742b44c1dd130002034163382a8528ad38c394ef1ca11a728002833b8ae8469dd12c690ce0a61ca75cce000130330eb9a400068cd20cc34600201a8380cac559416,
  0x4930607eba78243d04419344a92ddc84e582dc4dc0eb47a0255491d3fc8604e8400722e056bae1dc598d50dc1b64c1e22a0588db8f108e1de8f11e0002fa6e5a50dc15a0020110f2920f1d717047a00201c0280ca0d58ab2654fe60b2db5b414df4bf68481b5c64187ea3f5d3c124e243cc1008012aa49091d3fc861db0401d6f1cd50dc1b6840773c45402d5622503c48f47a0b615abd47a00080ca0df48a5788770530da5c4f1000403804a0e034167d30480424e822d15c23c4260000bea1306e840003ae78e84c1bbc700100e01406506fd558ab27f3059ea90c5b6b6829bf68481b44e01f580921d716a2cce91080095524848e92f82f048d53b61b63acdf89d1702b02c8da3fc32ce59dd14ae900040250700d58ab27f214cfc83c420505a108800c01cc990e23a13805b0c42000201c06506ac5593f982cb6d6d0530da921d73a4010025549302424760bc1276c6a8758db37e2745c0ac0b2368ff0cb,
  0x5f21e8362db5b41894f1aa1b66e8878080120cc9091d7bced92b8ed1d6ae9c60dc3fc0e44c8ee3b87486d0a65c4ba800403804a0e032b11b6370bea1368a114ac8da6967715009313200201406806a0e09424494fd8759f94910ac7704a0bc544d18da3b8ae8469dd170265752ec1c2ae8004647206e80040250700dfaab1564fe60b3d5218b6d6d0537ed09036ba47189251e01f396504873e800ca5c4424b5826e0501ba1b86e5d716a25ee2c0210a2360e42415214000201c0280ca0d58ab27f30596dada0a6fda1206d7d2be97cb8c03eb0004aa9242474ff3de08895cbe95a75c4be0bc12354ed86e0db1d63b8659bf78872d5008e6dc72c0040250700dfac245b6fd83681f28243803297024fa1c5a0f214eb81ca082b60c9f40002d45f1d72107d000141c02806fd5fcbe9646c880f94975c5a9c590e0887f9f415200ed3c8700050700e014067eaac5593f982cf54862db5b414df4bf68481b5d238c,
  0x69e110a9b7400100e01406506fd558ab282cf54502ea03eb01fb424756b6d6d06253c1bc880095524848e92f82f048d53b61b63b475b52718370ff0441965f4ee8ee1b4749710a63ba00201a8380c07c0491d82f049fb0eb4903b8ef8596bcd48561d2170235a900050700dfcc16580fd80fa483f2b05249fe196774478da3be491c189f37077c00283562ac9fcbd503eb01fb4245b4fd5f48755b6188dd1d37187f82203922042803110000a0e01bf97d2c8d911fe2b654803bf20909e48d9fe00100e0128380cac5593f982cb6d6d0620ded092400500c01ca192f2204760bc12086111db00b3547e8ff0ed1b63742705988a64da93833a674c0028380500d58bf97aafa5fb4245faeac3d2fc49216d70bac09c1788fa2f7fc0152d34f298eac0028380500dfaab1564fe5ea8a01faba82905386eeb0370827c8189d74564501517500080500e032837eaac5593f982cf54504181fb049f4bf6848be83aa15,
  0x7f207d8b3fb01002530b0c312c5800283804524031450fe2003394a5c05c838b16001009fabf962c3f5d395e75c1f03996c27cc5537bd87b0002014037f30597eafc7ea3f5d3c1a292485fd8087fc9852d3740a8928ff95e5831561997508a19d01aa22bc002032be08093c3945535e1aa2a8008068a16986a2ecdd000283804fa5fb4247221983f94a6765d9473ef76600201bf47acac5593037f3059eab7482b07df53b30a414e1bae1758b683eb5875c7743086e4966e5609dd00100e013f903eb9a2314b8b65f5db8442a67740028380500dfa3d6562ac9fcbd56e907df501f7c2fa61229c3ba0252494a6b01d43106175cb6d7024b45cecc273665c216d1c99e76600141c0682d0560840f7c2745f08001642acce99e19a6780028380500dfa3d67d407dfb42453801c0b41f25eeb83d06c5b450cbe80a08846cff0593ba002014037eaac5594167aa2817501f3ba14829c375c2eb0373618b6eb9ba17d,
  0x7c4a81a6bb6546b0d630ce5d87245535400100e03283565058be806292ac40392123a021d92136a3049db2a31d63385a8a5534264d529a000a0e03416824a81a68b558c725760aa16a002013f90d81b4a522d0128d4003f47acac559303678fe60b3d53baecc2905346b0560fbea03ed60dc99787e65c003ae6b0215ac00082d055fa3d67d407cdc9977f602004a61618624cb8008065c83524b372b04dc80080500dfabf983efd1eb3ea03f119700800e4b74a52ab28cbf8449217ba8b80525d8b43e8c283032e002014037f2c85018831081da1f9974968c1702fd00e0243eafc4925a40fc5b8b447c933fe098968ab14c078d3c852350745e0c08677e44f53ca3500100a01bf55f03f5d3c5627c151ef2284aeeb8b496900100a01bf57f21f16d88010ec587eba7834525fd8084c2dd02a24a3fe1c960ae630a8501d04540680c0028382caf9f61b90d4b98003f47acfe5ec31675c1f173358296e9c3e000,
  0x2b27706d0eb000a0e01403562ac8103e97ed09125b540c2aa8ff8995c2eb02f2aa000a0e014037f20795f820580aaa2290b0d8f30beaaa00101941c02806fd558ab282c078103f6848fa57d2f96a81d5258616fc81cb84178240e085807242475ef00b76c95db43b20de3b4759aa13226400283807009fa3d6562ac9fcc1603c0821235482b07d4e00701205a1892f580eb9e4b54000a0e01c02562fe5f4bf6848d51d62da09c1cc3a07a6f2529aa00080500d41c067eaac55941603c081f4bf6848be97cb7e0b68d5aa3ae0e65a96d8382160140392f2864760bc127bc6a9db2571b6370758ee2b2369a59dc540249aa00050700a01bf5562ac9fcc1603cafc1024b7ed091f4afa5f2df82da352faf308580500c01d55218292475009ff720021ef2572b2da1aa182420d28440db1b88b0e29c41bcd5000403804a0e032b1564fe60b3e90b68d4be80600a860a4807242474043b20e81e909a2c6a2a6903b54,
  0x5b41f47484a5fa52c9f0545f8025ef00424295d26bfe2d8969d714e490101e380080700941c06562ac9953f982cf54ee01c03b061fa3d67d4fd47ec0c4cec2a06a555eee9e093f68491003d2db5b4270c9b8c1107f93890f30402004aa92424750c3b6066325e39a7354d686e1c63a224de380080701a01283562ac9953f97aa65c0f2bf04092cee06a106224d9ac2350eba2e9757daa08a54468481c8292e03b800201a837eaac55930363afe60b3d532e0795f8204963ac2905386eb85d62da0fa2098e3540a9168fc83683e57cfa00a27c4b0033ae799128c4c464e8ff4ee000807009e604421af3000403804fd43ea4b104bf57e11f3feff96025a2be112254460e2fee22a6175c625aa00050700e012b156408125c246a818475c1f5384bc0b0eb00100a01c06506fd558ab282c078103e97ed0917d2f96a892c30b7e5541cd6dada53c1bc1c10b00a01c9794323b05e093de76c6a92b8ee1da3ac6d8dc,
  0x4901b1f6401000a0e01403562ac9fcbd5614f4045bd87ec149c73b610821d559214aac280040280d00d2aabf04092c358893504ba0ba5500100a01bf57e8f59d6a2e0a88a20fbea01407c7d45a0649540006b11259dd68008045bd252d30a87700005386eb683f3b60002043dadb7b000201c027eaac559303678fe606c0c7aa7700e01d4ce9547eb0a5eeed9d98520a6f60418844611580484621eeb585000804fd5fa3d67d4fe47eba77b064e3306a112fecbb2617b000141c02806fd558ab27f2f54ee01c03a3f5d3bc776cbe02905386eeb16d07d1044f925bde00895d2696c07818887a30012ed800403804a0e033f5562ac9fcc167aa7700e01d830fd1eb3ea1fb03133b0a81a9557bba7824f1df4bf68481d62007a5b6b68c986234e5c0d51ba1b643c04833242475db0ed574e306e1fe6b63252741138c74849bb600100941c037eaac5593f97aa7700e01d7e8f59f50fd74ef1d7c0520a70dd70bac,
  0x804fd558ab26140680da4b4cac25292f67ce148299ff0a8ac1708831120dc0f37e82b07c4e8870f063e178571fc5841c09d00101a01a838050595818e4726bc120715365851a85713a00202a8380700a033f47acac5593037f30598501a03699584be70a414cff854560b8525883113061f54404929dcfc8577f6020049244c28040280631713c2022a0f21c50108727c69c1b85f2126b84e8d937a6f06283700101202c0280701941ab1564c280d01b49699584a525ecfa5fb4017d60715f8eb106225c2880366b6dd92c20e8de8d43e77ce0020328380500dfabf47acfe60b3f6849061f50fd880e9c3608834f099f38617d6d4df580050701202c03804ac5593f96140680da4b4cac25292f67ed09157ab063300444b85100854c781e0ae8e4b082480200141c03804fd1eb2b1564c280d01b7d2fda12401038079bf1578621388e80401450c848730e89da0080080aa0dfa3d67f2c280d265612faa20401,
  0x7eafd1eb3e97ed091f537d0e70ad9c0757201b04413a772a3204390000a0e013f5848fa4398752de62831bed504505ff25a74a60dc839000100941c035c28a91424800c491af0482a4d94b8218008df401bbe6aa0e83623a6fa00202c0380501941bf5562ac9fcc166140680da653fe92d84c4f1162303220783f05cd389d55e151ec3f613a00201c02506ac5bf2155a61b21bbf613a0020240580d00d41c027eafd1eb2b1564c0dfcc166140680d9ff49699584a525ecf9c2905413b13c0e01e57edf8abc1583f0c49080a67620c449b35846a01bbae31c1c6233fb4c26241229b2c28d42644f0010160328380500d5933c034ac40da4b4cac242905386eeb0440823664f89633b584019d70376f7118c4a8e7decec0040580500dfabf47acac5593f982cc280d01b49699584be70a47fc2a09d830fa87e9f957c0de278898801c4392e089e001593f47acfaa1d4370e313c0040634e6bdd703700101202c03
]
private def stream3_1 : List Nat := [
  0x236aa5ab38a0001cc3a1b783c00141c02806ac55930355efa5fb42403efe9248580aec017f86d83c8c17014a02c1d1fd9434c2028c591b086f74b125d60000141c037eaac55909d55efd9582e1654bed9cb9003a07dc43fa83ea243607a2745340511d1f0059ab0322365442414d000a0e014037eaac55933413aabdf4bf6848ca5952b05f6ce5c801d03ee21fd41f2f8925030580ae18594333294a2554bee31610cb13f00689fc8d80a01850c81b440e8a24003fa0f4221c517c000a0e01bf5562ac84eaaf560bedf4bf6848c0170b2a672e400e81f2304112404e0e713d8506c8c84e9ff25a1145f0ad1f123ae2008b423f4008190f871000141c037d2920399f12380c9dd9fa3e200141be95f4be5ef00b4ae7e8ad0452b400201ae14928e82223b2a41b424388248c2800403506abc0e81f0aed797fbdd00c9748296208713c00283806411243e90e61b0442e00c6814b546471a01554b428c800141c03,
  0xa0e0114600c03d151410be7c80040280ca0e01bf5562ac84eaaf7d2fda121f20380795f8206b2fea0f8637221fc330802946ccdaaa91463e5168380ae58431800804a0e01bf5562ac84eaaf560fda121f20380795f8206b292dfd41f3de13970982034b0031c450c2529548f90705842415106c0c8818f801418c00403562ac9259ef09c1b044205796b803186300100e012837eafd1eb2b1564abd583f68487c80e01e040275aca4b7f507cf784e40e184c114a55306d0c0060708b0b0857304001590610f4221700634ec60845182000a0dfa3d6562ac99e2af7d2fda121f2722e143f866100e280d01f766921fd1f200100941c06806abd583ea42a629153f800cee89223b0aee280028380500dfa3d6562ac957ab07ed09170b8a03406df53873f2860020053e4dedaf02e47460c3d1f200100a01a83562ac99509d55eac17db397d3091c801d03ee21fd28929a9242c057601079c51420ea028a511d,
  0x50700dfaab1564ca84eaaf0c6be029053560b85698404907e443878036b80c1003460a56398710164e1ef2572d85e82f8452747e8089820001a84198230400141c037eaac55909d55e18d7c0520a6ac170ad357c7c925a2803621c3c2e0460a54058038e61c49c3de4ae5b0bd1810be1142013a40404420000807008ee4410be00c00402806fd50a8fd0e200c0113842c43def04507895d0116c01617c9d00b0010120328380700958ab263aca957ab00c614829ae113a4616986a106c70c101b4a4bd89cbf8366351610d63507ca350870f017d7018f3781c42b9ae24801807a4e212300f900080c6bcc70718d4000c51f24e8ff4f900080500d41c067eaac55930313aabd580635f014829ae15a6ca8c101b42a9247ea770aefec011245ba985008060e21e4c5c6a4544e5ef2572d817c62ab81b26b89c80080c6ccda8d618a6f06280080cabd582d32ecfb5412777f0608439787746080028345451403182,
  0xe01e49d1380149dc002b1564ca84eaaf0c6be0292b00a6b8569c6f0340740fa4810e1e170277180fe02043f0e202cc106718000201bf503a07d2445b2707e9ef0114ae4e8b605f08000201403506410a422e00d1688284530400201a8355e0740fa490ae4900310527c111ef1814ae300002af5a61a841976016fb5fc2824ee9dc004037eaac55909d55ece43185256014d70ad330419c600830ed0fd25a288de06d5e9670bece09d1715190223780080d01141c03804ac55932a55eac0318535c22748c2d330419c400525c0e283887918afe0d98d4584358d39bc08017cd700b0369497b18f0ae4900300f49c424600c0001018bc17677402c004064906bd5f04000100a01a8380cfd558ab2606abd580630a6b85699820ce200292e0654e28388794930607ea770aefec011244c293c0318b18a8a95c0d934e6b82f8c500100a01bf57e8f5957ad33b89290ab8a31417c233ed31ea082b94124803dc5000,
  0x7eaac55909d148d661211809cfa5d63f67641b43d3a975c81cb838d70e01554b5e6cae2da13a900100941c03562ac88c04e7648a09e08852eea47ea07022188a1941552ea40040380cfd558ab213aabd580630a6b842281c03cafc103594967bdfd41583e1a8418893663506b19179621c3c42f36a6f07c8382c215d1622d14829000403562ca92586a106069e5975372fb623282796002014037eaabc0e01e040d65fd41f4961a8449ff08c6444387885e63c7c857070584c880080500d41aaf5608e518b7b048018b0a2c0ae6440028380500dfa3d656227557ab00c6be0290535c2301fd3ea03407d3ba490ae2192599110e1e10b00624d168228323001140021627c111ef1814ae85800239332110338802f06440028380500d58ab2654abc3185256014d708c07f4fd1eb3ea0340740f89d4ee9242b86a1065d9f6a8229452cc880659a4995c0460168c44308600100a0188910a92d1c8458b48e11707d,
  0x35c6b8004063686d00040636a6d400406558ab00040638c7180040638e71c00406506d89b100080ca754e800506f8df1800506f89f100080cdadb58005062985300080c740e800080c744e880080c758eb00080c720e400080c750ea0005062a0540005062d85b00080ca0da835000101941b43686002031e13c2002031e33c6002031e43c8001418bb176002031e83d0002022534a6002022524a400202a664cc00202a654ca00141c02806fd5ac9188dc1c636006248ed4261bc00100d41ab26542904eb5986e14d6d07d1050e0c50067da515413a900100e013f56b23f50ac6e68400141c037eaac55909d148d648c04e7d2fd9d93ac0daea51681a03a07c8224883ceb8b5205078e3402aa96845a80028380500dfab598485bdd72482780194b9241f6d78243557605480da2d000a0e01bf5562ac84e8a46b2fd88c04e7d2eb1d906d0f4ea40d01d03e411243ae2d48141e38d00aaa5a13a900100941c03,
  0x80500c8690d0010087f0fe00100e0134f69e00141be97d2002019f93f200201a28450002012004000020122b456002011fc3f8002011282500020111e23c002011202400020122444800201c0223e47c0040244e89c0040224648c00403804498930008070091722e00100e011ff3fe0020124a49400201c026d0da00040245e8bc00403542a84004036e4dc800402806508a10008064e89d00080450ca1800804504a080080c6ccd980080c6c8d9000804528a5000804518a300080cf99f30008044b897000806849090008070090ba1700100d0720e00100e012a754e00141be57ca00201938270002014032905200040328e51c00283806a554a80080caa1540008048610c0008044bc97800506f91f2000807009aeb5d00100a01aa454800201c0255cab8004063506a0004063526a40040654aa94004066aed5c0040635e6bc0040634e69c0040669cd38004066ecdd8004063606c0004063626c400406,
  0x100db636c00100c8b91700100d4ba9700100cfb1f600100c9212400100cf79ef00100c8c11800100d12a2500100daf35e000a0dab35600100a0c418001018db1b6000a0e09c13000a0e0341282400141c10820001418a714e001418a9152002031d53aa002031e73ce0020140380f01c004021fa3f4004021f63ec004026dedbc0040225a4b40040322c4580040341682c00403442884004032764ec004036b2d64002836bed7c00403506d81b0000806d9db380080646c8d800806835068008064f49e80080500da2b4500100d41aa95520014180500a001418040080014180600c00201a30460002019442880020191d23a0020192124200201a9c5380020194028000201b4768e00141bf67ec00201902204002014036d4da8002837d8fb00040242a8540040240e81c00403432864004034028040040320c4180040320640c004033e87d0004028064248480080692d258008064108200080642c85800,
  0x211008004027feffc0040205a0b4004022d65ac00406144288004038d100c004038e71cc004038cb194004028c5188004028c3184004028b31640040280715a2b00080500e2a45400100e2945200100a28c5100100a2845000100a2444800100a22c4500100a01c418820020143686c00201c308600020142c8580020140384108000403776eec00402806edddb800806e19c3000806e1dc3800807009bdb7b00100e013b576a002013a674c00201bb877000201b7e6fc00201b8f71e00141c2b85600141c2a85400141c2284400141c2684c002013c3786002013c278400201bbc77800141c2384600141c2484800141c2885000141c29852002033a3746002033ba7740020342584a0020337c6f80020337f6fe00203283708e1000402806f15e280050708610800806e4dc980080506e0d80080706a0d000804aad55800808946020008047e0fc00080443c87800806d91b200080641c83800807009a9b53,
  0x6b2545fb4242e05bdd705b6ca860020056ce4748dbb20901b43113c834ef9aabb02a406daa8001485c029c375b41f4b80007eaac55909d148d64a8bf68481b03d2da718505d72072e0e35c0b8b00801554b86236428240392a45c0003f5562ac84e8a46b3091fb06c0f4fa591b225b6b68a8b8c2764f04400652e3ed038623068281495b7e49e5b391b0905480d8232be86017aa949850409141000d95aa9832b60b8c18007eaac55909d148d648c04e2d414e1bae15b4eb03eba903407d243ae2d8d80190718b454517b4f00a544003f5562ac84e8a46b25aa1b91809c14dd62da0faea5d716f6c01c5d4800562ac85209d6b24602716a86e14d6d07d450920412be874995293095ec6c86a1af8d50e1d48060da490c784c752001faab156427452359230138b52f886e14d70bac5b41f514248104af9a13f83790e925438314ea423006248131da9c42a41b46b43a000714e20de3880006b0c437a35800402,
  0x340756005386eb84293ac5b41f57eafc23eff92d0710dc8bc0292669e530a704c088924c5bf87da715410d628c1b4a60007eaac55909d148d64a8b0e0340740fbe97ed091d38730b6eb1d836745e010398007eaac84e8a46b2075603e97ed09124bf84f8eb8399ad5b705c36a050e600158ab213a291ac81a03a07dfb20a0dab6dd923b64c1382232522e8511d27c76ef4ca627c0001b03d20a5b4e31d720574ee350600400a1108d952090e9c003f5562ac84e8a46b2544b82c35f014829854684b856d11f3ff1512530e80003c0dc6e4d2d3c7d94e072c38003f5562ac84e8a46b2544b83e97ed0910aa4a2defe1d73b00b6d55c786d0c44ec9e20a0c2628032bd036995bdb8605657d00b09474860adbca366179a88db7c6a81a62c358c2cc5a2ec39232161800562ac9f4bb26cc8ec2723a22ee3c1d00f68ae3c0013b27882830806314e2c15a182a40102411b0c200170bac0bcec0003f5562ac84e8a4,
  0x8b4ea00045b6c0d7dd700676e5f5e61536be0015889d0e6fe9d301a03a07c3685214814dd64375b41f524a472991681904330091c0045b6be91e2d006098499238007eaac55909d1481cdfd41f74c0680e81f7d2fda1229c02c4bc7cbae146ec9d606d0f4d58be84408654d9d8484920801c1f60da0002d859676cec002b109cd9c8b80a14600158be902c91dab04e2370780514367600158ab202c1b03d2476ac5f4a184e08810c051532361203d0007e8f5958ab213a29039bfa83efa80e0203de1398705386eb69d63a675cf0db007174c00158ab2606274520737f50560fbf47acfa80e01e57e080f79ff09cc382985486e1196d3ac496220410308b4995849b31a8b0a350376766a1d3004014fed269214c20e05198636a1b5d30007f40d8af9f40144089f03000c625e6030000fd1eb3f6538ec80b06d836d5987000562ac84e8a46b25458701d03e1cc290530a8eb0a6360414eb839800562ac9950a4,
  0x31eb08002b1564275d40a47bc1495f2d31122142a13b4941c95f000562ac99509d148ea1ef2f80a4d65a13f88e606d32a524967fd84af6106150d99183f2b086a2be3500dc3918a7daa0a1c8062485182608031eaf8003f5562ac98eb2a13a291d43de5f0149acb427f11b15f4666391b89e3ae10e81639c73000d649d93c0d420c0300b2ec201f69455044f0002b1564928ee05475c4611406a1066ccd78d4638001fab5987e1c9251dc314150233ae7da461142820d519919006098492330007eabe1ac8718dc1c9b9c6c00cc71d708740b1ce360000e48289dc730d420c401756385153a3fd6380003b0660f01e5b9b73000928ee05475c920388000e21c970072000ac55933c13afa5fb3915f41983f8805f2ec9b38a37bcd652bb6a034ecc05bf87bc0021218a42ada9fc01b016da8002b1564c0c4e8a40e6fea0fba60340740fac00da14829c375c2b69d607d48eafc1024b3de209af871786ea018354,
  0x11247c383dd44a1516ea6d5fc6152ea55000fd40d01d03ed64f7a0a2c2584003f57e8f592505408c771e80600c892ca101b040fa9142d30068543400f4644902b9dc000fd503c1f6b2770ee000562ac99509d31222dfb39170af783faaf8dc0680fa8a490fb5fd282294e14003f47ad1b9fd41f7d44b8100644971b8003f56b28a0b78648dc001faab1564c0d9509d148ea1ef0525840680e81f8dcfea0f98940aeb8b917d0d4198219388b40288f9890000680fc3f0e46241024b0d42249714a75cfecbaa61312001fa3d603407e1fb582c21502345a46210c351894960ecc48007eabe00d01d03ed64f7961414eb84296740a1a833c6e3051b80043f0e4584b08000a916969a48064eb83c16c3de0008fa2e0d4224bb3ed504529fc00f01651840161000fd1eb2b1564c0c4e8a4750f78292be7f5055f501c03cafc101ef4967fc35083112150231b3584350d403775c1c91894a7f6984c48242c261826080,
  0x10ddf4c240ec1983c3f60fe2015aab0568d99d7ad923e928cd84f5fa1d1ff01a03a07d7e25a514554bb83b514001589891166644ebb686eabd582fb6482303f24b45c5080d8207fc9695cbb903a07d6045a076a05e73fa86e0004607e28492c0dac15f6ff92d06e0ea3555cabd2e21a15237257200158ab2654274c488b332fd84087b7b0abdd2ae009c161b391879a028a189d000fa5fb0681021edec2fb1181d525942036ff9d2a5a03a5c4b99740d8fb5dd2827f0529d28007eaac55930313a62445b850a47700d01d03e95557afb304fea0f8644968b81045a0643e8051420c0f0d029993320004486425c1900001a03eabd5843f2ec2243f8702906651c0060ae10cfe999000abc9714a492191fd8574c2664ba8682ec000ee01a03a07daca48208b4c43ae01181f917182285168343fe076968bb17187e608003f5562ac99509d31222dc28523b80680e81f7a0f61c708410e585fd41f25c9550292d,
  0x75e9282a0567e85b441c3f42e8a96096d000fd61bbaf494150230567e8af52401e514ad0c686b0d0e4d0bbf05825b5150650c0b82208702da001fabf47ad0ddd7a4a0a811a0fbea40e0810bb786c61a841ab031aeb9fa0007eb0ddd7a4a0a815a2c2b45bc20c3b2170360816099687f0b58822a10a5bc2f94288235587c000ceaf53497157a0012413b5cc8a8003f5494ebc2a0460ad1615a4375bc20c422170360802819610a5be2005f233145ddc4100c3ec9286780e168bc34632c00041a2a32c0183714831c19ccb0001062121fae05b61f4b7c4075c4ee168007eb0ddd7a4a0a8159bf2d32df1008c050514eb82fab05f6b79b1c3f8b092ca144157a06dff0672e296a2c0000a88a03508387aa28004377d2fda120760cc1e03f8805150b43dad955ebecc6af64a4ebc0fa37490fea0ac1f364190a13fe4b45d1dd0c457e6c5248d975e0021b98d5ec949d781e0409210bbfa83e191d7800016855fc3af,
  0x12032920b065707604b9ea1e23c8781e52ca00162ac447c9052109719e26cf62410010dd602c1820318639db1d02c0d31d616276c003063d6910f48f31e4915830001e07ad2009b3d6000f59ea19e7a8002b41085ca1f86e0b85ddc003b2ca5940043775ebe0b781a03a07d242af0a8154350831125c8baade5b266d5a2fd23ebf1ff25a07813027adc24d0d44000601e8590a02008857caf8002aa5581e03c000fd5d7a4a0a8159fa2bd464ad42839310e21435a17036080b7c400c0466208068a2eec340fb80e494bc05a68c5bc003f56f01adbf86b000fd61bbaf494150230567e8af5192b5490078462175828a9c98760dc8a4c7068548a556e80624ed20043930010ddd7a4a0a81182b3f457a8c95abf54900784621731a898343930cca916e2957e00182d1866900ec1e008404e4c003781125bc4600075e9282a0460acfd15e96d10e2157038e1181f90b9420360810ac4101e0443412546415d19000,
  0x10dc0e81f7b0e38a405600c8b82e45f6b24151d8448be001fac3775e5bc0d01d03edb4b62af560144b32de87e5b0000788b67e8b31270100309c166000019dd9480be19cb31660005bd6036d10aeb8b62bf6b3115fc96c000fd5d7b212de0680e81f6da21c4287875c59cb60677e40c94a9484f31680314045c4f80380f20a4802205d4765b0003f52de0680fac0490abcb2bd06da225d6abf6b3115fcb6d0010dcb781f58092157baf0a8154b2bd845c848a42c17ba014e19206e01f9b6adc5fc974c2988076db40043775e07d242af0a8155093bc568b040300524027c0787e1081d9c705c890924fe84408693d098a137c360edb6d53e3b0752e86da001fac3775ebe0b781a03a07d6024855e1502a95f45c849de2b4582b78420765b65943394852a70dee80624027d0a00f08810d0b24f0fa01c50ae04266209d9be0b91223ba5d1b035c010fa5fcbfc7c8be602c08eda9f4be3a1728ec162399740cd,
  0x6b2fe6282d9658cacbc10b290f48343497f2000030076ea864221780010dc0d01d03eacd5abf20d01ecbc2d9088cb0fdb2b00cf49f900086ec840d01f56607625a2e52a52003375088605f927928001da4398270b71f706e29eb742385c2408ac07bf20010dcb781a03a07db6ab356a92043b630888e810359432fe403b9f216521e1b490cee7c003af5f05bc0d01f03adb625ab349021c4287845cd8c221502f017433a3a4740015ac375bccb195bd249c019b180052a5209000601e8591d00086e5bc0d36d56a07c0ebaf896acd2408710a1e11722b474fe4221780cea54a400601ee60903ee096540a800086e5bc0d2c06da214b606a2ced8dd72b06da001fa96757ed6622bf92ce0021bbaf2de0680e81f580db4438852d917d57ab05f61457007e284ff92d17b87e7015f820308110b19fb774018342a42d8000a11050d002d5dbf83809246c9c00005216e00f0ae924828002845c4bd868548b05b817b,
  0x86e5bd6012582a8b95a14800a4815dab8386c09bac1081e318e88e61ce699dd80082aa7d2f8af5ca3b0732e83a27604ab750010dcb7ac024b054a407d75e159172b47f5121ee81f0866212eafe00a4817fb017ea0760f8071f20e0050fa6daad86f9c2142c08fdc1018d11cd119f15cdb40029f4be3a071ae539a3b0652e83f60021b96f5804960a94845c014900070ec0289c1c3142c09b6c1018d11cd119f15cdb4000ec16311cea8e888e0015a29f4be3a071ae51d82c4732e83aa3284aa4160cdb40016f03407db6ab349021c429256f01a9f31250010ddd796f0340740fb6d566ad5240870f0fe58805178add43407b284c3e002692e8110ac1fb09a019dd92524a00159ab552a5200337524e10cfd008018d209c2dc5ba1b9ba8007eb0dcb781a03a07db6ab356a92043bf9620ebc28ade6c65982186e70019ca43c52dcb75eeafe4baf140043775e5bc0d01d03eb01b6ab349021c4287873efc95f820,
  0x77670c50b0237c36162c1081e318ea44716067ce180082aad14fa5f15e3a0582e53a83b0588e65d02406509560cb151f242134b14004372deb0092c152901f5d785645cad1fd4487ba07c219884babf8029205fec042e0070ec0289c3bb6daad86f9c2142c08fdc1081e31a239a133e2b9b680086e5bd601252908b80292000e1d805138386285810e382103c6344734267c5736d0010de0aab453e97c578e81c6b94760b11cd11d740ca12ac1962a3e484268718007eb0dcb7ac024b0560f9480faebc2b22e568fea240430881da0181f310074028071f2f752eafe240bfd808380143e82e138776db5043c556c37cd60a1182c08e7c1081e318ea44716067de280053e97c582e51d8ba0e789039e0021bbaf2deb0092c15290159173fa8901d82187d08900c0292000e0289c05c77670c50b0237c361e2c1081e318ea44716067de280082aad14fa5f15e3a0582e53a83b0588e65d024065095482c19e2800,
  0x4d8b717f25d30a61cb703b4d8001fac3775e5bc0f9257f507c9680500c159172b40b9121fe3140ec9b15345a3fa58c1c0554089b0003f586eebcb781a03ab0092c1583efe89712d00ab6c2b22e5681722407654cf752eafe5fec042204306893d0414e00e11c7ca0524070dddab61be6b0508c160473e0840f18c752238b033f1680043775e5bc0d01d03e495fd366290f15ee8845bcb715a2fe4968b92ec5a30a0ede28000fe19cb936687e15915a2e0b8d98002de87aad1173660010ddd7af82de495fd14800cf15162de56892d170206cc859e280075ebe00d07642c0822ea4b87ead02e22c458001fac3775e5bc0d01d03eb0092bfa82b07d6d9487ba0140307d5c0159172b40b91216f24e0ec11021c0331001c1a25d1f25397f0475fe4818080a270eede2b6d41070d5b0df35828460b0239f042078c63a911c5819f78a0021bbaf2deb0092c15290159173fa8901d82187d08900c0292000e0289c05c,
  0xc9382245d2850c1b83485828d8c20348ba001d7af82de06892bfa86e8dd5aade0ec5200324e8061f4372168bb174003f586eebcb781a03a07d601257f50560fa37566ad625a2e0ecc158214852af74030440868e2019880b912003a5d456feda40f94c2bfca7b0108e481b6a0840a70dddab61be6b0508c160473e0840f18c752238b033f00c003f586e5bc0fac07a0abd5843f10021043bbf290b716f2377babf92e98755c5b81da370010dcb781a03a07d601257a0abd582fb75e1457028c0fc509ff00a4b45ec3843f380afc101c5308110b1bba188198dea0d17b0fc0043775ebe0b781a03a07c92bfa83ef41583390a2b816f07687e9b0a40676ccf0ca13382e2a320428c000075fd00649c1112780727082c050202848583ea6c000495fd41f7a021de1adb7a0001fac372de07c92c1f78af41ec12d7ba9b0422d95b81f97f25d30a61cb703b7a0001fac372de07de2bd07b04960f92d7bab6dc707e,
  0x45ca38a43dd00a0181c87646c215e1a2b2850c02e00a6904e16e86e072001fac3703a07d59ab55b2b703f0605fc1352e9582dc10c1c8007eb0dcb781d03eb0092c1f46eacd5a94800a0183b4032850c0053706903e47c2c146c0e4189842c60d11b0007eb0dcb781d03e495fd237566ad5d781a896a383b32c6561f83040354c58cac3f17da13630a828060021b96f0340740f9257f507d1bab356aebe25ade6741d8193104701fc33a2b0ae8e5e194261f0000526927c5d00304424658d473ef51c0011c9727001b91c80075ebe0b79257f507d1bab356b0dd6f076064144a4006470215e193e2840291c00003a07d604375bc5200324e0871311c0205828583e9426e08e0003f586e5bc0e9257f507d1bab503eebc0d44b45cb783b45d0fe8ae1785d0b84800513e8bc049f09381f01b81924c06400092bfa83f0dd1bab55bc1d8a40068ba215e193e28402a2e8002de07d6012546eace1bab55bc1d8a4295,
  0x3b0000dd9c11ae6ec0043775e5bc0d01d03e495fd41f2dc1a8418890c84b96f3776f0ac21dbae5b25d61e9725fa8ac8fafc7fc0292d03c09813c9343500c4f9ff0007eb0dcb781d03eb011bab356b12c4008410eefca42de5b8f757f04d4ba5615716e0865b8004372de069601257f48dc0f81d75f12d1728e10a1a03f87b4565082e85c7fc02a33ad9380bed5fa5a38a6d4ba17318912c004370340740fab356aebe25b2c0eccae17a8208810da4b802e8588371387c215e33c670010dd59ab52c6561f684d50448c032048e8a080047407b1d00043775e495fd41f2de07c0e81a46f12c1c8514662143c3c345650a180570144e16e2dd0dc214004372de0740fa37566ad5d781a8965200280607266913adc09a15da415846666c0400708810c3821a466000b792546eacd471487ba014033af0721443b0602850c0053482706683719a000fd43f0605baa997f25d0c0000b79257f507d1b81f03aebc0d44b,
  0x5ca694762e809e0020a87d75e1583b2952400180391a09e0289c0df142c08740e8000704e10df1be0021bc151d0aed5c37582103c631d11cc39cd30e80010dc7441018d11cd119f15c3a0004377fcb014fa5f1d0b94760e616311d740e4120254e6b0656c9047400086eebc3b2950340740fadb490849de1470a815560bdd00c4810a00f08810d1624f0fa01d70364426e009da5d5fcbfd809bb13e2846130237c3606b9d856876c279f018231d4fa5f1d02c1728ec1cc694ecab847e388682eb58200121a3f1e48fc000ca19a694d280018c31cd01a515c31c004377fcad14fa5f1d0b94760b11cd11c721a512a245832c64868fc792c6000fd61bbfe03a4815a1283b60094fa5f1f23a0582e51823b0588e63ac390d28951227655c30658c90d1f8f23b6001fac3703ab01d78540aab049007d7e31dc8d04f8c20087c8fa18276d4fa5f1d0b94760b11ccba0480ca19a69520b065707604b9ea1e23c8781e5,
  0x10555a049184694ecab847e388690d11c0798f18ba1a20021b91f2404782a84b7f653d30a61000fd61bbaf0eca540d01d03eb6d60bfa82b07c3eae00acf740324e08810dc024f31001df8a5d0683e57f2ff29c0e180847240468054611f44e0278df1d0285810c11d9042078c633e39a239d1570318001a133e2b8cf8007eb0ddd787658107c3e856086a7d2fae51d8ba0480ca39cad8df3751b0ae1628e34103b00043749631d4f8ae
]
private def stream3 : List Nat :=
  List.flatten [stream3_0, stream3_1]
private def exports3 : List (Nat × (Nat × Nat)) := [
  (647, 0xa10ca10000000000000, 0xc0000000),
  (351, 0x8410800000000, 0x8002000000000000),
  (1097, 0x860088000400a0000, 0x20400080000000),
  (498, 0x10420828000a0000, 0x22000000),
  (609, 0x8000000000000000000000000000000000010000, 0x4000000000000000000000000000000000000000),
  (636, 0x200000000000000000000000000000000000000000000000000000000000000000000000010000, 0x100000000000000000000000000000000000000000000000000000000000000000000000000000),
  (1085, 0x6800000, 0x1008000000000000),
  (909, 0x8000902000000000, 0x4000000000000000),
  (212, 0x8080838000000000000, 0x2000000000),
  (629, 0x5100510001000000, 0x200000),
  (798, 0x80838080000000000, 0x2000010000),
  (722, 0x90000000100, 0x2200000000000000),
  (1093, 0x280, 0x1008000000000000),
  (438, 0x5108110001080000, 0x4000000),
  (779, 0x900000009000, 0x44000000),
  (1137, 0x6280b920060a0100, 0x1000000000000008),
  (791, 0xc4000000000, 0x400000c04000000000040),
  (739, 0x2100000000a02000000000, 0xa0000000),
  (527, 0x5108000001081100, 0x200000),
  (441, 0x3002881000020000, 0x20800000),
  (509, 0x8a1082040000, 0x200000010008),
  (413, 0x490800000000, 0x800000000000000048008108),
  (992, 0x0, 0x100000000000000000108),
  (741, 0x8000108000000000000, 0x2000000001010008),
  (855, 0x802002000202, 0x100000000000000000000000000000000000000000000000000000002100000000000000),
  (971, 0x882008000040, 0xc2000000),
  (983, 0x802000000000, 0x4040000000000000),
  (54, 0x10a000c802000000000, 0x0),
  (892, 0x6500c91006060100, 0x40000000000000),
  (1053, 0x4008110001080000, 0x30000004000000),
  (10, 0x2008284000002040000, 0x0),
  (63, 0x1000000000000000000004a18110002000108, 0x4010200),
  (533, 0x100000000000000000000c210000002004200, 0x4010000),
  (556, 0x6208893004000108, 0x200000010000),
  (833, 0x1000000000000000000004200982004000308, 0x10000),
  (443, 0x1000000000000000000006010992004040108, 0x1400400001010000),
  (612, 0x400000000000000000000000000000000000000000000000000000, 0x50000),
  (613, 0x400000000000000000000000000000000000000000000000050000, 0x0),
  (593, 0x4000000000000000000000000000000000, 0x50000),
  (594, 0x4000000000000000000000000000050000, 0x0),
  (487, 0x90040000000090000000000000000000, 0x0),
  (186, 0x0, 0x440000000000000000000000000040),
  (483, 0x9004000090000000000000000000, 0x0),
  (480, 0xa4000000a00000000000000000, 0x0),
  (834, 0x200a00007000a0000000000000000, 0xf8),
  (847, 0x40a04013002a0000000000000000, 0x98),
  (181, 0x0, 0x14000000000000000000000010),
  (167, 0x0, 0x200400000000000000002000),
  (455, 0x100610020000000000000000, 0x0),
  (469, 0x900490000000000000000000, 0x0),
  (464, 0x10c01080000000000000000, 0x0),
  (463, 0x2c00280000000000000000, 0x0),
  (165, 0x0, 0x1400000000000000000010),
  (874, 0x6020a0000000000000000, 0x208000000000000),
  (993, 0x200020000000000000000, 0x100000000000000000008),
  (994, 0x200020000000000000000, 0x100000000000000000200),
  (668, 0x6064a0000000000000000, 0x408000000000000),
  (865, 0x3000a000000c000000000, 0x40000000000000000000c8),
  (454, 0x20602020000000000000000, 0x0),
  (453, 0xe000a0000000000000000, 0x0),
  (683, 0x2008206000000000000, 0x800000000000),
  (436, 0x82008204000000000000, 0x0),
  (435, 0x11001104000000000000, 0x0),
  (429, 0x28002c000000000000, 0x0),
  (432, 0x80208024000000000000, 0x0),
  (431, 0xa000a4000000000000, 0x0),
  (885, 0x400a00000000000000000, 0x2000000000000000000a2),
  (845, 0x2125a0000000000000000, 0x540000),
  (422, 0xa000e000000000000, 0x0),
  (430, 0x108010c000000000000, 0x0),
  (854, 0x8002e000000000000, 0x2000000000),
  (676, 0x2000e000000060000, 0x10000),
  (424, 0x10021006000000000000, 0x0),
  (423, 0x2020206000000000000, 0x0),
  (675, 0x40000000000040, 0x4004000000000000),
  (860, 0x200a000004020040, 0x2010000),
  (995, 0x601a882006080000, 0x10000),
  (302, 0x2402000000002002, 0x0),
  (535, 0x2400000024002000, 0x0),
  (679, 0x9834000000000000, 0x20000800000000000),
  (660, 0x850000000000000, 0x2000),
  (326, 0x940000000000140, 0x0),
  (327, 0xc40000000000040, 0x0),
  (311, 0x818000000000018, 0x0),
  (996, 0x90c000000000100, 0x1010000),
  (678, 0xc60000004020002, 0x10000),
  (525, 0x840000008400040, 0x0),
  (534, 0xc0000000c000000, 0x0),
  (529, 0x900000009000100, 0x0),
  (301, 0x602000000000202, 0x0),
  (997, 0x8206000000040000, 0x800000010000),
  (325, 0x4c00000000000c0, 0x0),
  (329, 0x680000000000280, 0x0),
  (433, 0x1800184000000000000, 0x0),
  (434, 0x2800284000000000000, 0x0),
  (322, 0x2420000000002020, 0x0),
  (313, 0x828000000000028, 0x0),
  (321, 0xc20000000000020, 0x0),
  (881, 0x4000c60080000000000, 0x10060),
  (672, 0x8820000000000000, 0x4002),
  (558, 0x2400240000002000, 0x0),
  (871, 0x8100c180000, 0x100000000000),
  (585, 0x400040004000000, 0x0),
  (510, 0xc000c000000, 0x0),
  (557, 0xc000c0000000000, 0x0),
  (293, 0xc4000000040, 0x0),
  (290, 0x4c0000000c0, 0x0),
  (550, 0x480048000000080, 0x0),
  (286, 0xc2000000020, 0x0),
  (547, 0x420042000000020, 0x0),
  (287, 0x242000002020, 0x0),
  (285, 0x4a0000000a0, 0x0),
  (295, 0x68000000280, 0x0),
  (507, 0x60006000200, 0x0),
  (554, 0x600060000000200, 0x0),
  (511, 0x240024002000, 0x0),
  (551, 0x900090000000100, 0x0),
  (504, 0x90009000100, 0x0),
  (1000, 0x10001000000000, 0x0),
  (846, 0x40, 0x400400000000),
  (253, 0x24022002, 0x0),
  (268, 0xc400040, 0x0),
  (266, 0x9400140, 0x0),
  (259, 0x9080108, 0x0),
  (586, 0x800080008000000, 0x0),
  (264, 0xc200020, 0x0),
  (499, 0x82008200020, 0x0),
  (258, 0x8280028, 0x0),
  (261, 0x8500050, 0x0),
  (512, 0x880088008000, 0x0),
  (536, 0x8800000088008000, 0x0),
  (518, 0x402000004020002, 0x0),
  (532, 0x600000006000200, 0x0),
  (1003, 0x10c000000000000, 0x1010008),
  (257, 0x8180018, 0x0),
  (1013, 0x40001000000000, 0x10000),
  (838, 0x8830000000008000, 0x100),
  (319, 0x8810000000008010, 0x0),
  (667, 0x883000008000, 0x100),
  (288, 0x882000008020, 0x0),
  (284, 0x881000008010, 0x0),
  (323, 0x8820000000008020, 0x0),
  (559, 0x8800880000008000, 0x0),
  (5, 0x0, 0x4040),
  (3, 0x0, 0x2010),
  (4, 0x0, 0x2040),
  (680, 0x881000000000, 0x2080),
  (836, 0x5401140, 0x40000000),
  (316, 0x850000000000050, 0x0),
  (524, 0x810000008100010, 0x0),
  (282, 0x85000000050, 0x0),
  (863, 0x601a882000000008, 0x0),
  (856, 0x108, 0x2010000),
  (314, 0x908000000000108, 0x0),
  (544, 0x808080800000008, 0x0),
  (522, 0x808000008080008, 0x0),
  (277, 0x81800000018, 0x0),
  (300, 0x442000000000042, 0x0),
  (878, 0x402000000002202, 0x800000000000000),
  (250, 0x4420042, 0x0),
  (252, 0x6020202, 0x0),
  (1030, 0x8824000004000142, 0x40800020010000),
  (486, 0x2c0000000000280000000000000000, 0x0),
  (468, 0x820482000000000000000000, 0x0),
  (168, 0x0, 0x400400000000000000004000),
  (166, 0x0, 0x4400000000000000000040),
  (1039, 0x0, 0x500000000000000000000),
  (1041, 0x0, 0x10000000000000000000a),
  (1042, 0x12080000000000000000, 0x100000000000000000002),
  (437, 0x90009004000000000000, 0x0),
  (1047, 0x6000200, 0x20000000000010000),
  (853, 0x6008000000002000, 0x8040),
  (861, 0x80000000140, 0x220000000000),
  (548, 0x820082000000020, 0x0),
  (279, 0x90800000108, 0x0),
  (291, 0x94000000140, 0x0),
  (501, 0x84008400040, 0x0),
  (662, 0x882000000000, 0x4002),
  (278, 0x82800000028, 0x0),
  (875, 0x83800000008, 0x1000),
  (850, 0x4188882405000340, 0x100000000000000000000000000000000000000000000000000000000000000000010008),
  (262, 0x88108010, 0x0),
  (867, 0x1940000001400100, 0x40000000),
  (270, 0x6800280, 0x0),
  (503, 0x48004800080, 0x0),
  (1027, 0x10000, 0x40000),
  (682, 0x4c0000000000000, 0x8008),
  (1049, 0x4180882000000000, 0x8002),
  (1050, 0x4002040, 0x100000000000000000000000000000000000000000000000000000000000000000000100),
  (1056, 0x840000000000000000000000000000000000000000000000000004000108, 0x800000010040),
  (899, 0x7000a0000000000000000, 0xfa),
  (891, 0x100118c000000000000, 0x0),
  (1060, 0x28406000004000000, 0x40840000010000),
  (953, 0x2008284000000000000, 0x80800000),
  (930, 0x180000041c00000000000000000, 0x0),
  (1064, 0x9000001004000100, 0x100000000010000),
  (1063, 0x1000001004000100, 0x102000000010000),
  (1059, 0x1000000000, 0x400000000010000),
  (1058, 0x1106001004000000, 0x10000),
  (955, 0x900000000000100, 0x2010000),
  (961, 0x402000000000242, 0x20000000000000),
  (962, 0x400000000000202, 0x120000000000000),
  (1061, 0x1004001000000100, 0x100000000010000),
  (1057, 0x10e000000000000, 0x10000000100001010000),
  (1065, 0x1000001004000100, 0x100800000010000),
  (1066, 0x1000411004000100, 0x100000000010000),
  (893, 0x90000000100, 0x2010000),
  (951, 0xac20800004008000, 0x1010000),
  (948, 0x6008820006060042, 0x400001000000),
  (890, 0x4000040, 0x40050000),
  (902, 0x891000000100, 0x20050000),
  (901, 0x1000140, 0x20050000),
  (950, 0x0, 0x400400004000),
  (1055, 0x82048020000c0040, 0x500000010000),
  (1067, 0x6c00001000000202, 0x820002010000),
  (1077, 0x2400248000000280, 0x800000800000000),
  (1092, 0x6000602000000000200, 0x0),
  (1095, 0x280, 0x181000000000),
  (1103, 0x6000400000000000200, 0x4120000000000000),
  (1104, 0xc20000000000000, 0x4002),
  (1105, 0x8820008000000010, 0x2000181000000008),
  (1107, 0x60002c0024000000, 0x10000),
  (1109, 0x8800ac2006000200, 0x10002),
  (1112, 0xb000880008080280, 0x1000010000),
  (1120, 0x100004c000000280, 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800010000),
  (1121, 0x3000140009080280, 0x800000010000),
  (1124, 0x200000000000000000000000000000000000000000000000000000000ca006800008, 0x100000010000),
  (161, 0x1001184000000000000, 0x1080),
  (362, 0x10000, 0xc0000000),
  (44, 0x10000, 0x80080000),
  (1022, 0x408000000042, 0xc000000000000000),
  (1025, 0x4810080, 0x2000000000),
  (451, 0x3804780000000000000, 0x440000000000),
  (943, 0x6000202000000000, 0x10040000000000),
  (96, 0x67088a1007040108, 0x2200000000000),
  (934, 0x60008830030e0108, 0x240010004000000),
  (781, 0x6000983004000000, 0x10100),
  (47, 0x4390882009080008, 0x12000100),
  (113, 0x900000000000, 0x408000000000000),
  (882, 0x8000001040000, 0x2410000000000000),
  (494, 0x882003060100, 0x2000041004000000),
  (1078, 0x0, 0x8000010000),
  (942, 0x1000000000, 0x2000000000010000),
  (59, 0x282800280000, 0x800000),
  (490, 0x2860282000000000000000000, 0x8000000000208000000000000),
  (1118, 0x8e00802000000100, 0x4000001004010000),
  (378, 0x4000c280000002c0000, 0x4000000000010000),
  (447, 0x4008ea0008002040000, 0x4000002000000000),
  (358, 0x4000606000000040100, 0x10000),
  (866, 0x4000000041080100, 0x800000010000),
  (375, 0x8800000009000100, 0x800004000048),
  (1094, 0x482000000242000000000, 0x80000022a0000004018080),
  (568, 0xc1044100010c0000, 0x80000004000000),
  (1139, 0x8810000000000000, 0x20800000),
  (641, 0x80000000000000000000000000000000000000000000000000000000000000008810240041082000, 0x800000010000),
  (1021, 0x400000000000000, 0x2000000000010000),
  (442, 0x8400950000000000000, 0x11000000000),
  (709, 0x1e2000000246000000000, 0x20000000000000000000000022ac400004018080),
  (198, 0xc6000000000, 0x10000000000000c010060),
  (420, 0x40000000000c4000000000, 0x40000000000000004c000000),
  (704, 0xc940802000000100, 0x2080000004010000),
  (222, 0x1401940000000000000, 0x180000000000),
  (235, 0x1a0008800606000000000, 0x20000000000000000000000022a81800440181a0),
  (414, 0x5800000000005e000000000, 0x60),
  (197, 0xc940c02000000000, 0x2280000004010040),
  (608, 0x8000000000000000000000000000042001042020, 0x1000010000),
  (208, 0x22483c200000040000000000, 0x40220050044c400120)
]
private def stream4_0 : List Nat := [
  0x2f85ec0a17b00004e0c00975205210c839220023da9e0c40380881391524d2a83d6e49f9d436291b0759f00642a5c8b98144ca0c0bd8710d2699f4b6392600008b5083084418212006f7212006028fa5d486991a0023d47b53c04d2a25507a045bda0d3aa1c4871368304d02137e7f3085d43a8000020023dc21c0023d8628f4aad553d901c04c08c8a92524da800683b060a007121d24c0034d8f51ed4f4880c404407013914aad553d992523438b219270759f2152c85840a42180adf823c779260023da9e0c40460c00975205210c056f000e498000c4105bd3726f72280034d8f51ee44062556aa9ec80e02204d32279546a8a46b506c4d9434a7e083249a980643104a0e80367b06248923244f712cc86045014a29703020513283306a86cd748b54a2544b0b4496a9cd50a120e281540e250a4388049325f2292e3bb3763f44388037a6e53310e001221322598f492c83a85915211330fd3706704048a,
  0x178aa00034d8f4a7820c186a60250c1402a8cf9a2215460592314573580023d3f77f8d4e432182a92380034d8f41060c450926101fbbfc01321a14c67708dd8003fd3d0966498008f51edeca7957c1c434c507b49f820c917091045e41700b2440047a8f6105a2486460ff1fc040012e52314910011e820c6b7082f00047b53d2203147a556aa8088139269612d4916a02f01ebe934d0620eb3e42a5ec1814f2e60e42ea7b7d200108940060cf8bda1534c0024406202204db10713eadd817a653e8174349a66c6f71f48067d2001a6c7a8f7220312ab554f640701102724d2c25a6eb245a83626cb2480341283a00d9ec185d648dee2112812182e8300e251caba7b3200cc1221b91ca944a896168a9d540bc2fc6b1328bc0011e9b106200d04801bdc6a11ee3148f85ed785e490201211dda5c1780023da9e589221ec80e02204d2c375904834180712f6d291641283a00e0c4915d6f724905d07a9ee48800,
  0x26caad5535143a550120262b011575b8169e012181d585204a4b00069b1ea3da584b484555aaa26cd450e8412a8090ac0455d6e05a7c303d30a423c5770a001a6c7a8f6a78312ab554fa5c2a544aa0f5b948f83af699f07142a5ee4a97a9291681493690882da8832084874a448f0000400a17292a000b217a0940a5f64289280023d2544aa8449b0296a282defa1d084050ae484000d363d47b53cf652a25507a9fa0c4934224d838b5121c874d633e42a5ec1497901e05018c903aa0c817148802761c384891e000ac0422b9240004127b800cd600069b1ed4f4880c51e955aaa59ab31ecbe94f2a8d51491358dc953b8583af699f32142a590b081070a001a6c18926c85c2b4f0065020ba1267c9650aa112c60a5c2800842e15c280007e102472a7000d363d2db5b4f653caa354410647040550d4d0c1546892191840100324c9b3214b26b22bc1d2c88f5a59ac0011e93cabe082fd5fc0476a2df90ec21,
  0xea0380881361082ded3420e29f81e84166524a2f2512be91ceb027080765a10008f51ee0c3032529f9a780308305d2c8476fc75c38c50416001a6b4c66f1ed620627b2fa505b506cad0e22c010240520c0272f2601a5071458501f480069b1ea3da9e0c4aad552cd598fa647a584b4f7cb1c1d7b4cf838a152f725cbd4948b40a49b484416d441904243a5210580069b1ea3da9e5892212c25a07b06249a1126c1c5a8a1d6560f098b4f6c6500f4b3e0848553d97b0ba0a4bc9634ca129c89630011ea0c21165605210b4f0067a605842052561958008f5240ae0290845ed3db4a0ba8b0d632b000d363d47b53c18966acc7b2fa647a584b4cae0ebda67c1c50a97b92e5ea4a02926ce1505bdf01011418c1c3b00b9ef8000200480a3348060a64b80069b1ea3da9e910189ecbe991e9612d4189268449b07170b2581e13169ed8c01804280cf90a97b0525e4b1a6506212907c160bacad9580069b1e92c25a,
  0x5d60140241241ecf90a97b7be0a4189795a8000ad9d905cf7c0034d7b30620eb3e42a5ee4b964096fb200c28050b500047a0c4aad5547b57aaf2443e90aab35663429229612d3d90eb178b183d0824d9a8a1d2a88dc0a421046014bcc12448ce1ab80069b1ea3daab5549612d03d0824d9a8a1d2a8d5dc2325679015fab4f6b601407a378670a4f195f5a90c1b018c49aac1360aa22e87d9494429e0cdc0a370011e92c25a8a0f69fec1826cd450eb844f679d758042c60023d47b4b096838b948a0f6a0c1366a2875c227b3cebac0245e000d363d47b910f642a8756849f81e8416649e648aa35a8aa15123791cd5c19954314be823c05922001a6c7a8f6f66440550ea03808813610d09b29630e31792c25a6eaf8e4395b096115a24868228c0918037e6d080034d01c04d3f45e07a089991608bc00007011026c20b80228bc961bac873dc0ccb180069ad953f03d082cca491db00d1780034d8f6f6644055,
  0x67b068d621b67c55d0a97b05d0058bb8782c121a99d84300c4ba26179037c721a83522e4ec0008f49524881002405210c952e8df80e82308456a4880069b1e92a2559231049b4867d900614c1969ef72488008f4951a890e43a5724804268e4d564a2e922001a6c5e67c8564a9648bc001ee34f6c64ede6b648bc00020be97d2001f480f75f0154e047314fa40047b0c51e955aaa5a81ac29c5e6e508a0736341af85e72651c0692070008f40f420aa84f2d515aa212a9218aa840066ff4c50478bc001a6c7b9101896a06b0a603808813914d09f4b7275057990ba8000d363d03d64257c0a42180adf823be9000038088138a05acb885d0605c0bd022684001a6b4c66f1ea3dac491018955aaa59ab31ecbe90ead096a3506cad0e22c010240520c48604e5e4c034a0e28b20913b6d0d5d2c2eb2aeb500027e6640f5ab8008f51ed4f062556aa966acc7b2fa6440756852452c25a8bcb509b3576a29ed0e845,
  0x9068449b38992c0c81e13169ed6db180400a83a19c2928078e1833e052854b204a483058c2ae36c0ac02eae249a87d07ae167e2a85583104c90202c023d8ed4240be29aa285e8bd00106406412712001a6c7a4b0969764509268360c3dd0ba6254e032066ebcb882e7f9066093170190a1f9aea07320c0034d8f51ee440625a81ac299d84b09697638990698e10c5778ad3c2384a3d2fb232c188550060cc650001896a06b0a67623d83d083221762584b4e251bc83094f8d8a00f08f0164180069b1e92c25a830fb214c28855005a7c19824031f983908b0dcaa8470487da418008a124d06bfd830989ee8470ba838fb3c769d168710ed2e2e25c480001c04409b427c7208250305d85c40a42180720d760008f72216a1d80eae8d3f03d3b00023d47b53c18955aaa5a8a996506b0a6ea2073e96e5178253214a92441918a084a94ec4182684d4871d8000d363d47b53c9f92a255542109089366a24390e935,
  0x53254a695717039ccc0fa1f6674c924b85e99c0034d8f51ed624880c4aad552d40d614cec2584b4bb232c835c41285eaf9830fb21442a783004fb3890844d17c80069b1e92c25a5d920d622e20948449b35143af064803c262d3db180400a83a19c2928078e0b04286055c9ab2d4c4f2d300e47923b1de39149a1757cae980abe40009d138a15de42e778001e30ec1726a06f8943929344ebcb50b0b9e58004d02ac8bbb438a724481c90000a40b971782001a6c7a8f7220312d40d614cec2584b4bb232c83588b88250bd830fb171c298510aa00832078d3a0cb8930af1a091341d899c4d0451ceba8b8c5a2a0984cc0fa1f6674c924b85e2f40031d78244081085330660000fa0fc1fcce99d00045c8b44b896001a6c7a4b0969e296469cd2a14a2c62f0497100069b1e92d4187d90a61442a69f0060cb897b8fe220bf30ba02c1c84541eba80f17b5c6001a6c7a8f6a7a440625a81ac299d84b096976465,
  0x653004240aa7eaa280047a8f6aad552d40d614cec2584b499c310679101d5ec2cd598be55d2b69060f420a8a02498c0a4218aef15a7a528c4efda880543b02cad954052e04ac045702001a6c7a8f6b10312d40d614cec2584b499c33c880eaf6166acc5f2ae95b48307a105712374a5061f6429855005a73c0712fe09a045496288523c3514ee14500069b1e92c25a8a0835fec83312a701903375e5c4173fc833069c4c12268c5c1cc285d520c0034d8f49612d03d082e1023b4490c8391834f26d119f61348500e422aea2aa5ec0e4830000380881361082d9a2f90011ea3dc880c4aad552cd598b515b06b0a67612c25a5d919641af902004931c21904f15a784a92ece60c22226c7a533b51084874aba670000524bc028b45b411c970011ea3da9e91018955aaa5a81acec2584b414d76465906be4080124c605210c57904f19e2b4f6c699c9b1e9280d45c480400a1219f21d92c75605a150640f076025,
  0x86e5417515d4d4984bd97133097ce1c4b2382c8e43cc0fa2680034d8f49612d0670eaf6126b402324d9a8a1d4700f098b4f6c6efc0200541d0a573c1282c109731355cb11de12e477a90976a057908140047a5aa9612d3892b9240213494704d61c008091049fe3178548e00034d8f51ee440625a81ac299d84b0969338670eaf6166acc5f2ae95b483702b1171252515061f62e38530a215032078d39e0c0130af1a0cb891d90489a09a08a39ca81984c2a280034d8f51ee44062556aa96a06b0a67612c25a4ce1d433bd859ab317cb81588b895d2b690694926b402324589b351712875450320784c4c2b4f77e01002c295ce83e091e382cb9972ae44848149a8457bef0418c02514001b1bbf49a2aa23c2e77abb5e4bb61d8451029b624239d01b2d40a001a6c7a0c4b50359d84b096966acc0a7221338755f2e0433bd88f6ae95b483588b892924d4d845c9b389556aa9a8a1d92c550ae3030385ec173df,
  0x6e40023dc880c51e955aaa0d614da836501c0440981474722a49006277079908226f85c02ec92000d319bc7a8f6a7a4406259ab316a06b0a6ed5a836501c04409a0e2e20c1d0a544aa0f42115b6e49f9a207546122a46bf391a00179b327425dcbd05d0445c1d08008f51ee442ba0c4aad552cd598b515b06b0a67612c25a4ce1d433bd85f320c4d0124c7085e33c56c694926bbf68045973ae65cab912133467306001a2226c2e2094166a29a10ebb52af0b9de8e7408bb5d90ae15f0adda80002004a4bb346680023d47b91018955aaa5a814cec2584b499c3a8677b0b35662f9574ad835c83702268080124c605210bc66c6f15291363acd45c480400b2590ea0f8160c81e0ec04a0a4c29571cebeccc0b8170001a6c7a8f6b1244062556aa96a06b0a67612c25a4ce19c3abd859ab317caba56d20dc0ae24a49348c91722ca2902c187d90a61442a69cd3de0c0178d065c4c127b84d04d89a07211473842,
  0xcb014b7970054dc8000550ea57dabc79000d363d47b91026c070110265fd3e2554b29de3cbf556ad5110b720a657da13216e40012aa597ea9e9ec83528c514a183090c0e1bf123252005b90008f41c435bda41af853d33d4a8a910da772fe1a4151812fe001a6b4c66f1ea3dc880c4b503585376ad41b13656cedc92c25a136d0e22c0102498c0a41890c09de2c052aebadb1b688230482584a00c7a5e740608e175c909b000d363d29e59ab312c25a01c04409be36eade13181478d0164383005ec22058750ba69a42c241372282536300a6a1fc3c81be26c0047a4b0968adc87688121183f990e0020c00b24c49c13c8a0011e92c25a01c04409b7541c5c41814f2b721c1d0330905260282a6f0001a63378f6a7a440625a81addab506cedc9a1c450200520c4056f0965b44248ee0f423ba33d2dc80047a8f6a7a440625a81addab506ce0380881391a05202b789240f5b927e8481d401805914fcdfc842,
  0x2e25bc5b87a096f243d00069b1ea3d89b54e9612d27c9101543a97f01c04409b087c65c4b7a0d60653d0584b058191f60392689ddc483d2464d4023030011ea3da589109693e0550ea1c43597f729141ed3703cc9e809a62835062362eb3ced3c23bfa2fe0023d47b91026da12a702914202a594f81543abe94fca9c0034d8f51ee4409b684a9c2a8758f29f807baf80aa702398854e001a6c7a136dc9a127c4aa96602c1701ea9dd395f69cc8614c4454e001a6c7a8f6b124409b6e4d0a02c174eeaf951aa20a414decaa74f4ff5523212c8d291641d358cf40185d8ee86c5e166054a9c0034d8f51ee4409b6e41c43597f8a09e9ed262548cf50db420aa1d5b83e678e9f9ab83d2cc9dc5b2be7091ae0b8036840023d4508350613e4934aa9641f8404ef0160bbfc57c1a40182b4fc2f1a10008f51ee4409b0265fdb90148a10152ca7c0aa1d5f4a7e6e4001a6c7a8f72204d80e0265fe3ca7c6e496429064,
  0x7ccf1cb717016c5fc0034d8f51ec4d8c36a0d89b28710d69e9a633768603809a7c4aa9641aa7780aa8c34a655449f8d70411ccfd4d835300c8609294628a088590b72e06a82917f0011ea3dc88136a9d2c25a4f81543a97f18604931814843141e28640969dc1ea6808512a0597e00608e010c30011e8090148429dd0615b00a012059d5052094ab96c084ebcc429c0840023d00e610938adc4a4d0001a6c7a8f6b104daa74b09693e4880aa1d4bfb030f41917104b4eef601ea0b084f2807c050909a2430c3269169c49d9802fb0618004b096a0d4187f90049b03c262d8c0243041e931e128650a30c6180069b1e92c25a4f812d3ba0b0849e9e500f80a121063894700f13440202cbaa00c0b62e9a00004b71306098b4f6c600e149e382505a183df498f0926c472329a055bbd17cbb5db268000e9cb896f1c8f25e50b77940023d20e310d394e3a775e82c0047a4b09693e18741aa71313af7ccf1df1ba7,
  0x13630db28534b09693e0550ea1c4358124c6051e2be778c12d3424e75ea70c38646cf0460089990c8304c8006c4f9de30520c9045270998948312700078e5c0f98b60a40023d09b186d8829a584b52213e0550ea1c4358124c6051f3bc5096039842682b6191e397016c9a00034c66f1e9a83656868397980e0969dde506b000d319bc7a6c49612d4884f81543a8710d6f99e39874f4a701cbaf8d8d0c091f32e02d83880002204d8414f8d80023d47b91026e360534c605202a594f81543abe778cd5c3c3d20a6001a6b4c66f1ea3dc8813630da83626cb1b1a1a0e5e6038088138f29f12ab210a6f98b796b74e5c45b85d8ee3a6190530011ea3da9e13630da834c66ed0d0700e02204d3e2554b214829ba94f50622e83883a5100303f7ea14c0047a8f72204d8c36a0d89b28710d69e96417f0200480a4052ec6012c85d8eed1d3e3578c48b82a93c8d91b00034c66f2204d8c36c41c5a180e0265fc2a875,
  0x60a9553bb21546dc1513f57e0d4c072182dc55a252f8000d319bc7a910e802b06f0e81e9a83626ca82da186b5e6038088134f8c14b8ba74aa0c190ba10cac89e38e97420023d47b910e802b06f0e81e809263842f9de30787a4c117c3058ae9541fb216fc26c3d00069b1ea3dabd740158378740309612d3054f8f8de287701cd383d4290c8c5d5e1642828919c07a000d363dc887401d0378564160603bc794fc0380784108efc00c00069b1ea3dac4910e802b06f0e89f12aa591321919095f2c803807b4a02afc11603f7fc0720395682300a1ac380305341c01800106004940822001a6c7a4f89552ca77546a89b83f56a68604d8132a8fc1b780f6dc57c4c8008f4dc13baa3544fd5a9a1841a1023c1546de26c0000e0225b8b5c7c8ee0ea3c0008f51ee440990ec1b0390700bc9f13d25980a03c0a265137089feb63740ddc70478348e800034c66e1c82f362686ddcd70116c63750509b000d363d488,
  0x4f30160bbfd54619834a650dea8a083da4fc0fd9cc1a83000df8bf54210882a8516a602415c896ec8604b011026990a29aa2520d47102f87f22cf03494442d45a22356eae15ca859184006a1d48d2a68518f54b86f46488e338ee87eb76000a0ccb0c9534000838a31f03dc6728e1ea000fea9a1ea3e14c8f8000d352aa5955eeb415c7a546a89fab534305141ab8850a008530a524aa11dd1071fa670430803726f57025c2428259fa6b4807f54d20239a4746e0d4198358e78d4000aba3ea094120009012140e4840034d8f41d157bad8f61542a3d38210683620d026fbdeb84105c9f90906a62ef7a440000800fdf686c000d343a27f0deff649a0d0900de0c013294f682c0665e2fb21447b00095020279820198378008f51ee443a00ac1bc3a2f80ec1b03905e4f89e9b825a4aa9641abf530e621a9b540800e1234782a8dbc3a0000271e23c0008f51edd00560de1d1d08124c6051f3bc60f0f49822f8,
  0x14c2384092f3a91a4cb8b591841cdea5c1f0228469fd4d63386a8d2394730e309183a000fe9fb1e87f4000f81ee339470f8000d892aa597eaa1050907412971dd9bb1fa21c430803786e5331b9000966160fd33848443886100824dca6b4d2998fda090001d0088134fe1be1f8333ea9e41802f0cc1a4a3181048f780034d8f41d157bad6ec1a13ca544ab0d06a0550a8f4df7be0820f7a0d03262ef5e2c02b28f1600047a4f295644b188983500047a0e8b35662794a89553f83d0669f82d0613a72242441786ac364480061b0618680069b1e83a2794a8954a414a688bc518136830fb214489000524a381e0320a8b91d30001d157bad6ec1a13ca5502204e1a44e0ab0fd3fc34000abdd6b760d09e5508114c8fa9a9a188681523fc100b40f53f4340011e83a2794a8954088134ff0fe083180b09f8ba843620c30e9b3106906e0bc388690d00025407a0cd3f1490b4185bdc3f0011e83a2af75b2212aa59,
  0x83a9e41ea7e01f0142441a830c34d621126c4fd0934f6c70ce14bc886037c5f28713e2744f1b317c000650be512650898be000d34eb45a8b8845f6429802d3e0cbdc8b8001a6c7a0e89e41ec1a830c34d61d626c4fd0941600ed3db19d58670a5e44301be9414389e13e274d99d6000835eebdd000198343da9270620e8008b003809c7b4aa9e4330680d2f69844183c31ec0007401c04409c7b4fe1a21fa798f60003a4586cb0742a8547a70420d3d6096d5df505a0c2018d64580011e83a2af75b161a834c66ed0c08c1d7ff042270610b0199f527e4f2d4c030434aaa850c1324fe5d60c30c6620d20fc1d0001d157bad698cde2c34302204e0e8684f29561fa7f83a001a6c7a55eeb62c3506c4d95a633768604409a647bc9552ca7980b05d518660d299406aa24fc6b820bf17ea145a9806431074d612567ace60c00312c25411123354604158b369286d11145548adc19990916ae111ab950a400dc8a8,
  0xea169f547f47cd5a2c0000d01a4259704fc0881e84124b065c413d8b80022c0be178ffe080610b0e8e29a547ba2f00047a0e8aad5545817c2f13ca545420f53f0750b4185f53534311edf7be02fa0c8079f13a60b85e00001c044b547b000d343a2be0cc1a03484b7b49f98b41807a1063da5980b05c150310062f0088132522f00047a0e8f693f41a8311ee3386f7facf18334f7f51ec0034d0e8fddb6bfa852c1a33c670011e83a41801c04409b087c24a58a80360d05e3d800698cde2c0be68603808bde8211382c0667d45a93cb535428605f0000e8d319bb4301c04409bde4f29561fa7f7bc001a6b506cad319bb4301c04c340697bc9f8b82554b2124113f524a019ef0008b02f9ffc100c2160334534f2f752a0be0001d23d8be4aa9653cc0582eaf8330680d3075ed27e0df06801a101780ac5f0000e91623da7f0df0753cc8907a03d3f05a0c31705f4025e25f8be01c17c001a6c7a0e89fc37833,
  0x2f80023d2584b41d13f8450666409a35143a0564aa7b54c161528bc2b85201e3ad30aabc5f0008f41d022b0686a6319e83c4365605e0002b655ca38178b00002095c2a8e10ac43504906108c950011e80701328e054001362690609a000698cde3d0660d01a60e9904f6d41a1c6201c04da894743a6400047a556aaa2c0100280564a9dd4f2b781eadd4fc1d42d3ea2e88f9ab1dd000d363d0740200480a40502a198340690966022827e04e08da836507a106311693bad460cc1a43a4f0aa004044488ee8008211382c0667d45d13cb535428600a8008b00400901480a9643a27f0de0de4aa7907a9f80a85a6c70924a80080a964330680d2600faa7e04605c1483d28d2540047a0e80400901480a9653f8374f29f82d06192a5d1c89d302a3b8bc2ee02a001a633717c2f1a180e0229922c41089c160333a37d51fd68a346671600034d8f41d22c0be178d41b2b4c66ed0c070110269922e2795bc0f56ea7e,
  0x83e8b9f98008f49612d0744fe11627318268d450e90d898fbcc683c8980023d410594b24098152aecc5a3c3845c4340034c66f1e966acc3ba9612d0744fe1141990d07a429a180e02204c0ab75292d1017a30422fce0c10a000d363d074574aad551dd4b09693f84553c0ccc810d5420f49a35143a0562c40b0b4185c490e26b061869ac4224fe0b33e69ed8d96b5342b0ce14b91726862182604ca3b8bf1a734abc45c8df2f227542a8785c4284642c2140004f89d3662740047a0e89612d27f08a0553dab60b02f8ae95c2900f007bad8b463602be055ec3623063816d8dc8bc81dc69c5c87b86502c000744b49fe3d25808a4d13dab660d0d602c1888c8440203141e2f80034d8f41d155aaa59ab30eea584b49fc228333205f09a0be6a216830a1d7124380ac9526b0618693f82cd3db1c33852d82183c250ca148690d000d35a63378f4961a83656860380881302add4a2344460fe1fc806074494a4822,
  0x7230581e0636a6d51233d72da0ba0b0005421d42d0617d4f81a980f4ca861c8a5d4c31fdda0008f41d16faab5547752c25a8985d4b1a7808a0cc851346a28745e0750b4f805c80f0905205e00069b1e83a27808a0cddba7b54c1602a2a530a2f01e15c1780012c0454b44d020b8464afbcaa15886cff61c4370aa18c0e024830025b1b2d7b04ae14b6086111d26bc26d8ef5360ab154275768e31286d1da08e76ea31db8000cc1a034bda2c7068b18000e8b7d2c00e02204d3220d0d04293c2de07ab753e8750b4faa3fa3e6ac5d40047a4b0968228332691611fb462140023d07459ab30eea584b49fc22c4c0200480a40506e1222c3444604d1a840b7f24dc0703c83053e2d44c000d35a63378f41d155aaa59ab30eea584b49fc2290a8211382c0667d4d4e263506cad0c0300e02204c92bf368807d1817543102d508b98980012c037090511fc83c816000c63f10782e40047a820b296481302a55d98b47,
  0x4b096a2647b0200480a4052ead40072646ea6385e2de07a58d3e8bc0011e92c25a08a0ce05c5847ed18c700069b1e83a00e4f01983484b60c2f1fc95b47ed185e0000e8b7c094502ea428342787680f53e975000d319bc7a0e8b35661dd4b096a2617c7ff042270610b01982a3ea6a7059a834301c04409c7b6111b10c15b078a85a23f131c8c205c7b00114deec16000d319bc7a0e8b35661dd4b096a264166a0d0c07011026991ba97c5bc0f4b1a7d08a0ce2c1496880a91846a2f80003a86a0b4faa3fadd47cd58b180069b1e83a2584b4d41a6337686038088136ea5f019a780cc1a425a7d17856ca7b440748c1fc97c0000bd842537a6fb60d0bc0011e83a2ba5beaad551dd4b096a261752c62f01ebb44fa1141990a2689eda8aa656c1602a21d54a6260b00f80af80240632baf622d4466c6cb5c8bc879e3b86fa523686cde208382c0023d07408a9612d134290c1a1ac0567b06a23265436d8c02958,
  0x296b400034d8f41d22605b09a774be040067075eec160910d5d218c83506030ad027ef5519b595a000007bad7c0abc393dd7ba001a6c7a0e816c268400671ed310480890d602c367fa6320d418012e00392b27acf5c9fc33562085adb637486810fc406c0cb4b08e36326cdd200009ac30a414a49406a0b00069b1e83a04041a1c9f016801e49a3d80069b1e83a27f4f09656e06983b0141fb807ea5511f3562f8001a6c7a0e91302d84d01c0440995e4944993f9dd4aa7740004006651d8602b091014930004fe9e12c86883b0881fb637e2bd8289dd000d363d0743ba9612d44c8f60400a4052f8ffe0844e0c2160330547d4c18ba42482c0181282369ed99b293224d062260000e8b7e3d2ab554b35661dd8991ec08012029014bab50178f803ab068b09f4be03d2f80023d2584b41141998e8b0d11183f926e0f20c14f8b51600047a0e80480a4054fa9e020c620cc1a1a898043a08caa17c0001d16f9dd,
  0x89816c269dd7ff042270610ccfa9a9ad001c04409a642bc9298801404f016121744b2121a7b636cc0950c33025a77150c186c90c09931a340c99b00ee21711cd5aed1f86ac0034d8f41d22604d3bb13a080667d403968233620d94033d682a035880003bb1e83a4100ccb41a6c4c09a045253ff0c203919b9c89cfc5aca54620c40000150680d886b590001201bc16466001a6c7a0e9130eec1089c19807011026135252d0622c420b0377e31d01b39d2ba0c1880006549e12aad0000d35a633789816c26ad06ca775a1c0c0200480a0722ec7740034d8f41d166acc89816c26ad06a0d9407011026579251da6c71ec2003324c51c0a34480a5d9180480d0fe4ba37a04a7740027f4aa9657b0518e4fc63d80069b1e83a2c1898135680100240522824a80a1c813a597c100d3f80e8301001994726c8a1a92d0000d363d07489816c269dd5a09512a83d7ba9fc19c7b82c1221ac057fb06a0c0727ae84417031,
  0xbac2028b00000d363d0748981357e12d4b09693f845173042273180ccfaa1f40c6cb1922ac938c8001a687458213627011494435b28067acfcc0681f0560b21f43e0011e886934450d488680089816d7e12d0e89693fa5d172040090142ecf80390b9000d319bc7a0e8ae955aaa89816d7e12d4b09693f845066975a1990268f75a8a1d290121fec380e506a0c0b927e0f5b18be7261845c80069ab7c26a580660380881302a9288502b6a1014c725d000d343a44c0b613436876820f6d9ec1a7acd91f5be02d0fbcb2a65082bf10da5d1c2a90d227b0c2bf0000747b70420d06c7acd95b200e02204d3220d3461a1f547f604d4df5a181dca853c3eb000d363d074898134eebff821138308665a06ae063e06ca03c0a23325a9512abfd8ac4b40005b7fefa96804d818d94b43e00568ccc632525a1121ac1a61ac4a0ac3064cbdc8592d000ffc30bea7de1360646482c0d993a0f00e0289912d000d363d074,
  0xb4f70ef419550001a6b4c66f1e83a4645889fd2aa594f30155180f028a89a1c6607e0c820c727fa9f82505a2c874dea81c6405161f8008f41d13fa554b3199fa82b6a65510c466000d363d46401c04409a6458816c26a4a8f6499318142ed0903934f8c2b100034d0e80440715e4ff1ed2aa596c7016100b90a2fc63d80069b1e83a2cd59919007011026b102003387e054a22796888c21f3505f8fe420a7e64474c2d2c40001201d4052920a97e00041a1282fc862c41693f3800820ea0237e87c0023d0748c8a796200e4fe9552ca7980b05d518145442e5f8bf587cd4da800601a8610802b28b0022eb0d8227882e851610b100000e0260fc1937a02a0a85c80069b1e83a46401c0452aa5980b05c0a279546a89f8bf56a68618015f0a2591a522c823000a282b7005882d43e0011e8070110269540a279546a89a9a18642c00a29460540c0f0977016174f03000001d0070134aac860045d61a025803a9,
  0x6a0d95f147e0010f96f03d2c69f9ee80069ad319b8748c8b121f05b09aaa02003387f015f02590901c9eeb506867a5ea41887c001a6c7a0b6f76284167ba001a6b4c66f1ea3204d01e051a1a332ceff43943f000d35a63370e89fd2aa594f101551814544d0cb3c660e40fdfeaa8000d319bc7a59ab32322c487e10019c3e550d41a1810024050a394480af81a22fc46062a310518ee74e1f00001eeb602aaf09062a1f00069b1e83a2cd5991916243f0800cd544057c09642418a0a3225a223026d0620125d0200498537987c9e5540003ee7d814a5d0011e8a39480252240047a0e91916243f06605244aa807a9f82d060898838fbb0c290d3c0d3dc3bd065540000910d60bb0d898001a6c7a0e91921f8400660516248955105dfe84a0be59096b800b4c361043569e8395400028a51c0e12d000d363d074556aa966acc8c8b121f840066964241f641c7dd8614869e0a5a201a4604da0c428002aa13f322,
  0x838001ffa7f2cf0353c84806e7dcfb25d618521ebc1a850d91b0bc0648bf865287648001a6c7a583191eebff89c1853f43e0e89fc07011026e7a0284806ec1e0443f6a0cc0f49ea7f60ed852544f2c84bb28085e2ecc99942004105499532a001ffb24152a1d401045000023d405091011f0b7e0be0ed3cb0a4a90fc0034d7fe04409c4e87c1d13f8148101182204807410c86c1729e9e5b280d3a40ac91b9f73cc91cf0008f404c0894f7e655c03024876748029d20007dcfb0308100012caff7e30f80034d0e91921f3dd09a1b43b3db834f59b207c4c8f80b38147ba000d11a33421f03e00069b1921f40801e0523cbdd2cecc825b57768f740046487d02007b4d0291e408a648fcf75ee80069b1e83a2c18c90fa02c087c01543aa7e6aec181e8416fc629d1a9c62cebe3cc2104ad40aa3f9450d4a0400069b1ea3243e80a038088134c8f75993908fc10423c794a6df81102580903e040068100019947e,
  0x556aa89a35143b224243fd7ba18e1ac184232549694517c5901205a094560c603c318001a63378f49612d0457c0fbc07814078dcda1c37268121a894843af740047a4b00cc07011026055ba944214d117e350460fe5d7800698cde3d0748c8f75ffc1089c1864986d0cee8c2a27e87cfa92a2a1086629a9a9c430ebe0e3e02fa0518ab0968713506c9300113809c6c076feda845341b0700034d8c8f762749309b071f016702924c0034d698cde3d0748c8f76273ff0c324c2d84d50203808a6449507119bf1738769072f308cd95acc1c000d39a79a23b4d90ed0004c605230c2469f0700032a4fa96424bf1502001a6b4c66f1e83a4647baffe0844e0c29fa1f27f32af81f780f0280ecb3b7368703626c1c4a810dd2c9341a7dcfb25d06f0617e948850f5c0d36483274140b5f78124c003ff5fca1e168ca324a045fa81000ffe1f27f0c29f9f783b6e7035923fd84b0f21d846832024fb9f64baf5e0e02e,
  0x2ec001a1bfd844121a7a0e17c001a63378f4aad554649269612d0744fe2fa271f47baf81f7b310280f1b9b4386e7d00007458319249a584b49fc228be89c0380881321ad41b29f402917e02bfb06e0f0a21f400119249a584b41d13f84517cffe2747a631041652c902204d6090d6a0838243f107853c1802f3c66582195a3e8d1c2fa2e7d507c031f4000d363d4934b09683a27f08affe0844e022b0486b6580afc41e00d3a40ac91b9f006bde0f8067d417c8318d5043fc6119632c0016fc7a59ab3249a5a0e89fdd78be0200480a10a80ad402445817c001a63378f4aad554649269612d0744fe1156facd598ebda19346a28745f00f80a120fb20e2b9169a783c8304c45f00069a1d15d4649269612d27f53c0cd6fc7a59ab31d7aab554f75a63376861149a35143b224244357fb06a0c0633180f45f05a27e6b1b1b3e7268542516417c001a6c7a57519249a584b41d13f845066b7d66acc75ed319bb43,
  0x2e0c9c0000e839070002df8f4b35664937a6ed1f6010024050854056a01222c3ec000d35a63378f4aad554649269612d1da7a6ed0228337ba1543a8762c612da19343d80f53d9890c6949c4bd849a45902c187d90aa00bec000d363d2ba8c924d2c25a3b4f4dda045066aad553dd0aa1d43b163096d319bb435be4289a35143aedd3d98956c18d293897b0935361173d803e0284841c575a7c5a88c7b00034d3d85c4f782e652122008aa86c7b0000748c924ced3b40aa1d53e83d4f012cb18767680003a3e378a03da726380a83983163000d343a4643b4f4df03ef028104b3a7d096ed13c3b4000d343a2df8f4b356646492676807011026991d7b752c69e0258677a6f8caf05b7a6001e9855834fb5e98000e87696f03d2c69f4b180069a1d160adf8f4aad552cd59919249a584b49fc229f40b6134bb44e3b4f80b38143b4001a6c4e022990869da6caf88ed000698cdd2c03375ef74390be0200480a176,
  0x2f01782ec17700c8506c4401a49cf280b24c001a6b4c66f1e83a40b4f89692aa594ef01407814546a89bbb438cc0fc190418e5075fe84a2ce5923b92d7aac81bb8008f41d205a7c4b49552cc0501e9953baa3544044098b97e2fd5a9a1864ec002f0722d65dc2883028d0022ec1a8224fc0336341addcd20e06ee0023d074816a793e25a4aa9660280f0282e5f8bf54eea8d5135343004d93c175e6c858035000c035072108f00ac289458230018000069ad319bc7a0e902d3e25a4aa9660280f0282e5f8bf54eea8d5135343004d93c7b0bae0106145005001798095e60012aa774b3014330680d29e81a9450560a9081707b214593800698cde3d2ab59aaa966464926960ed3ec7ff042270610da19c2a327816f81f7bdd0280f01bb736870de058008f49612d04501c04409b088d856c1e3447e28c2059346a102c0034c66f1e83a2584b5139f53534fa9e150843431071f017d01e05015971686c9c17455,
  0x829f4352777d4ca168a346668d00047a0e902e0e80e02204d324794b0969bac7f0aa1d43b27d8d80f41ca774f419e3f8008f41d205c1d7db069ed86d0ce1513bbea5431fda9c8043098c0a17e2d912a3f80069b02e0e80e02204d323e10f81543a8766af1e531be77a4f183c4790001d20ea6401c04409be189814036bdb0f9069b23d60f80023d074817074070134c8045f0c4c4a89555083d4fa1aa403ea4c6051a9a182fc0c0adc4a058151083db8351300034d8f41d205c1d24c1543a8764fad5c1ea534ee1a0b72fa7c2d89f33c716cf840047a0e902e0ec7f4eee8c353db4fb06820bed24c0003a41d5bc0f53e85c5ba1aa3f8007d4b763fa3e6acb74003a3720f6c20c1a7db1300034d698cde3d0748169f12d2554b29de0280f028ddc2003324cd0e0ebfd0be128b39640e44b5c005d7ab1300d14a83a001a6c7a0e902d3e25a4aa9660280f028ddc2003302204c5c815288499f8bf5054bf0a5030
]
private def stream4_1 : List Nat := [
  0x2c60cd7e3ef7c0104078143a6140369684f4c30223e00001d205a7e7201a9603287d4afd12b553a60023d40b83a58c2003301c04409a6402a5117e12a08a9e8338544ee61cc42de07a1616e9d30c6bf00047a817074b1840066038098150225117e12a0aa1d43b1873109f83403d4ee4a80047a0e902e0e9634c84a82806d4f4f6e0d3d66c868cd08e52540023d40b83a58c2003301c04409a6402a5117e235542b781ea7e2921a81782a7d4b75a985c430620bf054058f6e0d4180124a8f5443254001a6c7a0e902e0e8132c60cc200154eecc9d1c7e0d4e013d3db0d0601692356908d40034c66f1e83a40b83b1fd1a0550ea1d93e83d0829de4704b0ce960b1a7a0d00e5ed010024051bf9802c6001a1bda7fb069833f77f4db5ed00069a1d20ec7f4681543a8764fa0f420c0b8f49dd51aa26aee8d8b4670bf239ecc8e00119c0901404a600aa8278ce001a633768719ded41a8ce0023d0748170763fbef,
  0x69b1e83a40b01c0453fa7d4b2105f6bf5833069a9c00430514a1946688e00162302d31801134f81f1800047a816f2a0844e87c1b4338544ee895f52a15bc03808a646a6b750c0582d85b64044a4c702c0034c66f1e83a40b794ffe0844e4f89692aa5987c9de02bf10b21982f86001e0523904906c529a1b738450f800011026e58bb846060528a50008f502e0e96306615422a7a0da19c2a27721c160c404880a03c0a3ca794001a6b4c66f1ea05c1d2c610019afc0aa96822a7a0da19c2a27707a8943a9870c6f60f800f80a1221203c03a04130b4379ef209a0df21c4d60c1ac262d3d96c2986027526285784438001742e40740e15a29e05c0e800698cde3d074848041a1bfa268d3d8790e26b090001748485c9a781d038fe8ad023848000f69f00320a80f1723e00003a40b8f49dd602bf650fa912b5544a0023d40b83a58c200337c01543a87630e9f81ea777461a13d1880881540034d8f41d205c1d,
  0x20e281c40b41c0300449db382d918f25e786978000a01462585a0b51ea9792e0e93766f5dd08f168001a6c7a0e902c2606e01c04409854082fd60d0680cd09c861be6c4d95ef13d0a2e64022518400a08021214ca1050907140eece0a5c12d0b1ef000082fd6139e10600bd842123c0e640180214ce2052922508280ce0c01c0258e03ba1c46f8001be1c0388d78e0000a09428a084e0003a40b5be130070110261512d3754fe114853506ca63a13bf28341500034d8f41d20584c0dc038088130a89512a83d4fe9f819a4a02a525c002c03e0bd08c188c009e01c096a0d960cc270a8000264164670d6053506ca03613c60000d363d074816130372cd598038088138c09e53c24a0800cc0a944688e001623028c150a4825466ffa053506ca03613854000d363d041074fe60b34f6a10842a00069a1d20581102699151aa28c01001981570114506bfe8081a02434f41d18531c60000d41b2c278a306a28800,
  0x66054a23447008c17b48c72d1a9bac6a0009fa3b87272ce5800041074fe64600069ed42022f6000d343a40b0981ba3d2cd598038088544fe9f52d2554b2105faa786a8ad5109e28011748641a0b65789f8516c6bd88600069b1e83a00e0229f4a294328cd11c003a0588c1081697f30641134f81e7880047a0e902c2606e0261513fa7d4b49552c8417ea9e01ac008bb069081819172321390c11c280f119c3368348810c000a0d4208e11c000500a13367880034d8f41d007011026105faab56a88860d00929855a3403a0600a0c09e26fc7aa1080200c48a088220a2580c08000d0198f09816ca0181113d250010c080069aa7a0584c01c150370744fa1053fa594aafd40481491857dd4851918001a6c7a0e902c2606e01c04c2a27f4fa9692aa59082fd53c41a0128400a26570122e1390c0d0f78ea12f0740c017b08424145ccb0d200a685019c918978f013d6cb2300025a4aa1052cbf50d019817966,
  0x42201018a0f880001a6c7a0e902c2606e8d44302003347e03c0a380698cdda19480881221ac1a83016c9fb4f6c70a619c40340f41968041c683cf399f062c643905f4226cdf42556c11000047a5beb356646a8161b88604007a10592bf04b259822b3c69ed421093492a8fda323f000121fd0100251619e00069b1ea0584c0dcaad552cd5991a886040082fbd92bf0090cf02d8722ccd3da842141a8cd313ad55ef1e2a166000d363d0747f4fe4093d441b06a0c36527e4f4021660011e8860400660f420bf04b21213c96669ed4210b84678d120c230804fe12ea470cccf00034d8f49e5fd3f9024d450e9472a8eb41282355e598c50662cc001a6b4c66f1e83a40b0981ba3510c0800f420bef028e01a1c41708c94ae3f586e1121ab4f6c6015968042b12560d4188670a58d8284b4d81093c40b6e65e6b250001d13fa7d4aa96420a787e0a8e332a2218001a6c7a0e902c2606e59ab300701102615086040,
  0x8920b8108586164b0d00f01c63a8cf89d632a1d429bf1184280047a08096822ab6091181a7b5088d0849a135804d440521d80c57412135000d35a63378f41d0200334b4114244586870cd071340b0d450e94875b2555796279a98630000090040094588b0001a6c7a8161303746a21810019a3f8809f82db462c2d3da842146705a30435707060b080069b1ea0584c0dd1a8860400668fe2027e0b6d19ea4600e46242893f0200492516128e07cb080069ad319bc7a0e902c2646a0dc43019a3f4fc16c2044068cf5230072312145a1c168670d60d41827ed8cd019f1c64fc0034d8f41d20584c0b7030b43657fd15c1740a8c0c36300004b2121ea3d4000d343a3ad55e6243940c2d0d924ab46000d363d07481613166acc0b705a44bd4689061181377a80003a3ad02cabe013cd835061b193f92a001a6b4c66f1e83a2ba8161303746a21810019a3f01e051c0343290110244354f70615b4404fc96a23134,
  0xd363d0748169f12d2554b29dc070137eaa8d5135343005132a0e7f21993d03528c515860306880a9082302e1065662ce3c2d89b29251846c0d6907334664640c0000a0ce019485e6b4001ad360398d80005062dc592cf3808c86019e380000620c833ca0c0035e14229d418a70003f8890c2326308001e16fa02cf080069ad319bc7a0e902d55aba59ab7c2606e554b323510c0800cd1fc402c296822a7b26afc01e08c6864d21c43769ed460c363008cb410c3343a7a108a0f0b61c813346340f34b3c069123c0718ea5e8c2ccf91120a6fc82800020048a708c000d35a63378f41d20584c0dcaad5546a21810019a3f8805852d0454f6ae96facd5984d5f803c6870cc9a43886ed460c363008874f421141e09a0319f0c65a0b390a0b05224a8210001d16dada62e160d019f1c667c0034d8225911eb4b62e001a6c7a0e902c2604006696822c29866b7da63376864289a3170790ddb1c30870cb4b4167,
  0x3604944c0222d25c03eb741ba378d79c0000b3c80a833290bddc0fe4647014219e4b61f47c8883741f40040b776ee07f3743763e52d9b46e80003a1058f49f12d2554b29dc098415dea8d513f56a6860ab0308011760d2107da0b0c104a0e4604c08008f41d14f2db20a9f12d2554b29dc07011082fd551aa26a68600a1120c01a56d2ef013001f91462865141c030058644bc05d5de0023d0748169f12d2554b29dc070117eaa8d513534308381d47c286830b78358011753d41a822c5dd4bed00cc842caf0732e0db1b2d5def11778008f4b6c82a7c4aa9dc070134b2105faaa3544d4d0c37d224d400480a800780a282a2240023d1054f89552c8110261053baa3544fd5a9a185b6039be8c02240e8f9c7c224001a6c7a0e895551aa26a68600a04a0be1a1c02da28ac5e0037d0011e83a1054f89552ca7701c044098417eaa8d513534303001d47c2865b8c10358000bd3d41a0cc1b028c1100c01cf0112,
  0xd2051faaa3544d4d0c20e7531f015838420fca0d3a90011e83a27c4b495407277546a89a9a1828a6101ac008ba9ea08ba900e165cbb0d752001a6c7a0e84153e25a4aa9653baa3544044098417ead4d0c2ef2985581d0306e8180349910ba5ddc584a6c7081ba0008f41d2059054f89692aa594ee03808813082fd551aa26a68617794c5ec5581d48c060604a2b440588c1081785990660d00c59cfc8e0263374178341e16c4d94d80de78edd09d4510a2dd0001913d41782f0002e0f1c5b3c7000d363d40b4aa04420aa3544965fab53430038a2874058841b10a7130405ba3740003746f1af1bc0012d255083065b136516e2608087d506488ca39f13cee14219e1f22204288237e389480d151e9ac7b9cb3f42b080800518a407929000034467a8d19e000330593d46e80034d8f41d205a7c4b49553b80e026965fa83a060a8d51353430514162100225e20cb44460b316741a7e4838330683c2d89b28a7,
  0x504284001e524e02cd68008f4b6c82a7c4aa9dc070136e8100208110665101d2597ea1d12d2a3544d4d0c1460600541617835ad41068686fa6442eb50000d363d40b20a9f12d2554b29dc070136e80cc08840288055a2041074fd551aa26a6860a30300289941548c41c8c0398660d0b30b827a3c2b38613626ca018d812535a41ccd1991906b40047a0e8a7882a7c4b49552ca7701c04409b744fac7c34ba95ec6081f8326f4ff80a82205ededb136568a5ea3bb958a498c12c768e28ea0395673e8f16b82c5b08416c8a7504648843b8510dd0000748f49f12d2554b29dd51aa201c04409a6463e9f434af67ead4d0c14c2ac0c0c102c4205e20d4777e4fec1c1820011e93e25a4aa9dd51aa26a6860a29843050013184a8231859f47742a5ccc10008f41d14f1054f89692aa594eea8d5100e022dd13e869172fd5a9a18752026003f228c50ca28300700acbc1918eeea4000748f49f12aa59022c7d3ba7d,
  0x554b61562d955aa08509073243f94188b10aa24dc1034b66ec428004b41cd3f1bc206a24450c737096c8f0f61e2a2d418003fe7f08f11e000d363d0744f89692aa594eea8d5100e022d101102f05404d7b3626cafd5a980643103ca336373e0b1c5c777e914918127598b38cf0660b2c88a099e0009f12d2554ee9e8221b07f6b3d1928220ea0ccf28918e6780034d8f41d2059054f89692aa594eea8d5100e02204dba0400665100a841074fd5a9a1828c0c0161786a0bd9ff48c24e17839a8f0bc001b280d00a48c9380069b1e83a40b20a9f12d2554ee038088136e81001994402a1041d2597eaa8d51353430518160302f0d417b3fe918d89b28066888c1662ce6a2875552ac0cc1a13d0de3dc6c05baad1421f492c0f4c6e7c0221e50464883a8333c3f4428828a26fc711af1cc6f08088824ea4068a8f5303dc6ca9951e0001802c0445a4d68980faeee17bb81fc878dda824b63e4da07d000d7850a1e,
  0x8eef9628c52362d451d12716c2dd1e21d5aeaa96c2ac5b2ab5410a132477c30108281044a0a8985b0242c9031829e8de1c21cd0240027c4b40881782a058db92aa824ee3e4200333243f93f0594f46bc730e51a677cf28fc834ee2049bb206a24ff0c63be000dd9b44b66ec0028918e6e12d9ff536a31009fe23e35c6d8f1230334e71fe0000881541885b024de103512318450c737096cffa9b518804ff11f1ae36c7891819a738698001a633cff9fc108249001ff000d363d40b20a9f12d2554b29dc07011026dd0200330bc5240a82a7fcd943986672c9e82208582901c06c4304a48d864430001d082c7a4f89692aa77546a88073740800cc0a85e02652417a59054ff8cf06602302c39b960d05de28a7e5e0d893d1b06a6860a302c10af920d4183ca2140047a8169692aa774c8055a281301c5252c82a7fcd88340733129f83327a16c6bc730112883741100681ee7da6b655ec49531a3c6a28e90ead7,
  0x4b29553baa354501c190337e1198d900069ad319bc7a0e8a796d9054f89692aa594eea8d51407082fbdf83f501e0523335368610019a182a85180d143074fe9a78097e5025069873cc144d905d70d1642880069b1e83a40b4f89553b8144ca03d2d2a3544d4d0c1460560a80d143074d380480a4c4e01b69e40cd10cbd1c13646a0591b200096877a661cc70617b4178064cca0813820012d25536e705422821887040034e1443e4833c33823f8e08004b4955a70c55082883f106786934db8fe7704613588b3f0a44799b70002dc591a9352001a6c7a81695414c286c8d81269184d62adb8c430001d12d2554b203c0a04a0bedf5ea85d8120023d1054f89692aa594ee038088136e8100198150bc5241102f054bda21c0980e0950717a088e99b4c07000d363d0748164153e25a4aa9dd51aa201c045323740800cc0ab450bc04ca482205e0a97b2597fcd89b299e886d4c0321881e494a336373e98c1638b,
  0x49a4608a91a70471065a65000d363d0748169f12d2554b29dc078144cad319bb43546a89a9a1828c5141602a03450dbe98970083d3f1e601402c022f08530cdc193e75693455bd70b24608a91a8349e8d843516e25c611c735e84d008791ba36062431530df40034d8f41d14f1054f89692aa594ef01c289b201e051a63376867781f90c63e1a579414306c801582a730841bd3ac0185a0f33215e40023d0744f89692aa59698cdda1a770d2830a398300aeb0c180069b1e83a40b53c4153e25a4aa9653baa354501c289b201e05132b4c66ed0cef03f218c7c34b53430518a281a0580a8a1b98420de9d5bac834989a7168870c841c3703cd1c6218b72f42c8d49a85e0999e024d2304548d38238832d7900069b1e83a40b5b64153e25a4aa9653baa354501c289b201e051a6337686fbdfac668eed4c202182a85199002b8125e0b11873cd10e0d00980277a19bfa6c10c1b18445e4e65e21de0011e882a7c,
  0x345e23bb4d2d0c85a197a81aff8f334e4c48c238acc1646a5671a85e0b3d333c0464a0851108786a21dc3c3000d363d0748164153e25a4aa9653bc070a26c9bebf007eb6d6d2a3544d4d0c14575aabdb804a62e0422baf58a31dd8b800308c5e2d317000d35a63378f41d082a7c4b49552cc070a26c8078146867781faf26e3051b5b200560a9bd14b6fb1dcb12f161ac86144446fa000b43d7642030f337d0009f12d2554b2520224356d6c363bb6b000d363d29e5b64153e25a4aa9dd51aa280e144d900f0287781faf26a6860a31450340a9bd2626fa1a5b884a81259db880069b1e83a40b53c4153e25a4aa9660385136403c0a34c66ed0cef03f5e49dd51aa26a6860a29460340b01537a4c4b6dbe8600d2dc0f32658eeeb0bc3d569f0a619b6049a461358ab6e2dc40034d8f41d205a7c4b49552ca77028995a633768603d51aa26a6860a31450585a206b4e0131c61ac4316e5e8591a9350bc1333c0,
  0x4aad319bb434c4798f3a7e01402c024298664f9b00594f46c04bacf1470bc5d3b93242945d0006c093455a32504a60518ad160818518008f44153e2554ee6c92cc076fafc151aa26a6860a2bad55edc02f86862ec5c0047a20a9f12ca554ef01cd937d7e00fc860690530198f81211809411b7a2b2eb41c2af31008c0034d698cde3d07420a9f12d2554b301c289b26fafc01fb1f4ee430348298290194f183686ff80e1642f4c84133703ccabc063ad42052c1631f000d319bc7a0e89f12d2594aa9dd0600c00460c080128ae7cd7b4458a4c363b9830001d23d27c4aa9dc3498371e61186c5a306001a6c7a0e84153e25a4aa9653baa354501c289b26fafc01f90c63e1a5a9a182acc5da281a0588420d4020525e23b968642dc157bad78604931c57292bd9b10a78ecf9638b9f4748f16bad85b2a08c9108770a2014800698cde3d40b4f89692aa594eefc03a31f0d2a8d51353430559a202c42106a01029,
  0x504284839921fcee0dd9035122284588837e384dc25b23c3d878a8b1e2001a6b4c66f1e882a7c4b29553bc076fafc01fb437fc06a0301c8881282f8682c91100034d8f41d082a7c4b49552ca7780e144d937d7e00fc11b4c66ed0c0d41480cff80e36b6e079a222af019005d682c61852c2243504c9e9868666d25ea220008f41d082a7c4b501c289b2046d319bb434aa9640d414418dac0600200aeb557b6e7ac4e63bb6b0011e94f1054f89692aa594eea8d514070a26c9bebf007e08da6337686ff9a9a182ac0b98b81a7aadc0842af75a0680034d0e81282f9687ab1ddea80069b1e83a40b4f89692aa594eed319bb437fc98951aa26a6860ab3443cc8c1662ce174180349938eeeb178b4f6c700a14c3341cd821804484ef0862286508420840004f89692aa594eefc1ff02e034798b43d781adce0cc1a69d03e1ac388e2260591a959e6a1780eb4cc399e031d464a085119336a208c980069b1e93e25a,
  0x56a884f10007fe96195046068fca0d0097acfedfcb656c8d823a3bf6c6bdde13fb000ca9f6c00834ca80034d8f41d222c0b0dc0392c259662c193fc160df02204000698cde3d0748164153e25a4aa9653bc070a2df5f803f047110094571310520300d04b115bd30d75b1dd57c516dd1140034d8f41d2059054f89692aa594eea8d514070a26c9bebf007e08e2201002498e2baf66c4d95a9b1700c861a29560590060d00d7445e23b9688a4db957bad2920789136373e3c5f2c716a28e85b0b71308f10ead7554b61562d955aa08508f93243f9dc1bb37040d91141130001448c6114220df8e137096c58a981a234100bb32366e0000da162365493b141024c588008f502c82a7c4b49552ca770a26ca03b7d7e00fe222638aed898bb45546a89a9a182acd95a682c8030683a0107445e23b968024bda290236dc01957bad2920789136373e1cc3327e4f4f90d82f06a28e85b8984788756baaa5b0ab16caad,
  0x662cc0a2c21806095b1805009060999dc3c0845b24306c0bb926b2688e3a0772694d44447f1f94d4001a687488b138070110269512aa1b4fe0eca233106853886b806cafcdeb4197e6001a687488affe272c18161303747a59ab30070110270ed0d8490771c8a233106853886b806cafcdeb4198760003a4457ff040070113ec962043f50920ee3943b08cd3d9c20e060160f943b000d343a4457feb060584c0dd1e966acc01c044099f64361241dc72288cc41a14e21ae00033f33ec001a6c7a0e91162741054c0380881373afc995015288d11c02305ecfe41d21b000ca81a32a000d363d0747e4a959ea1b2b255dc03f2000d363d07488a04409a59662c180ab447008c17b3f973a0003a4457ff040070114b1020f10490771c8233380607c8fb0583ec001ffabb73a54e12a24670ce00034d8f41d222c1089d02c2606e59ab3007011026d512c4087f67882314882ce0037af641c7880047a0e9115681e2,
  0x1c044099624fa9612a04664616d251b672ee70a981404ebda1c94504a52d0783065f086018048304b9918006cacbdeb32f000cc108c03830844003ff58cb141b0342a30e5a54184584ca1c8008f41d222bff58cb140730c06c0d0ae8302a6d291641583ec34a980069b1e83a445816130088132c49603727d08c9519185b494038af25981005013af666108601c1861a4dd0880472ee5c0040b0981ba3d2ab554950db4083c4fd4db00088ab060584c0dd1e955aaa59ab3007011026fce1d8142c486c2483b11851198962000d363d07488b138070110260517b2644c7186080660b0b40af16204e96037b1136c1241db303e500c1841a830c35f4137814d453521d2c40023d074817115ffc1089c038088134c80517b2638c21982c2d069a578b10274b01bd88bf67f2d450ea6a836f59893656c800a183606c700cd1c15814c9a238c8216cb8db0e536c001a6c7a0e902e228145ecb40af16204e96188a59,
  0x4b0952390466124ddce41f02005013c215ed00a1c80382b0519f00742afb93f20f0b60964a94583e001a6c7a0e91160844e81613086bef8189612a3ff8e4118372ab5544dcb439c2cf058330580de0d81a10b6250660d41f83e001ffb1c69f0c0ea1325ee01485c1464c42c0047a0e91160844e69a5a2063644b0951ffbef8e411984a596630580801404ebda0141a8304dcf4b510cc16037a1d7d125535137000d363d4458211383a168818d90b3b0c0b003e4ac160001d222c4e820a9a0584c0dc038099624fac8cfa90d7e5058228448aecbc8680069a1d222ac18161303700e02204cb127d6467d486815288e001e3134fc928868000e911627036068435b2bd683306a0f90d000d363d07488b13a082a68161303727d7e4115950444fd05a0b00069a1d222c4e8161303747a59ab300701102658991a59662c19ce815292511c002205e0f0a91f54fccbe29a4a42209cfa80069b1e83a44589d02c2606e,
  0xe9115ffc1089cfa13e25a4aa9653b85f0c0198f9bef092bfe394750b24f8231e73ccea80213e000d35a63378f41d222c4e7d09f12d2554b2ffd3b85f0c1040331f37de0d824c755fe164c42af75a4f8080120290857b43d7cb068023d77360aca293e0009692aa597fefbe391676e64fa39c188751649f00069b1e83a4457ff042273e84f89692aa594ee17c3300e02204ca5bf4322834f9c1324e0acf98006260ac158004b41241b2ff0b25dc1802f29652c003f432306c233ed322001a6c0b88b0422704c0dc435f7c0c6cb07d84c572ce161f425a079154c6be8000d363d07488affe2740b0981b886bef8185a1b2c1f61315e081670cc1616845b738e952a8365ff058969470890d41741a61c745893e8860c9a1390f7d0001a687488b0422745774b159d280069a1d222c1089cfbcb440c6ca9658345641a04984967078160c6b09000d363d07488affd5029f816130372ab554436273ef2d1031b2b64,
  0x8b0d453ea1d07a5513c0250cec5918000698cde3d07427d02c3b84f686571a223026c4d20c0454fa0f5fc27848e19d1800069b1e83a13e81615c3b84f60cfbc3b27e07ae8d3cb167080400901404abd8aa3f9450d491400069b1e83a40b27c15c3b84f4b2c1966acc6d4038088132bc5802d82f2b6d11c02305ecfe6313754fd1880034d8f41d09f40b0ae1dc27b06582b35662584a81001fba34fa9e18b36a7080400901404abd8aa3f9450d49b500069b1ea0593e0ee13c3a3060aec59c23fa688079183f86da17c34164708001a6c7a0e902c9f0570ee13d2cb0659ab31d1b1601c0440982205e578f98145ecfe5b53651db0660d122278011b50006cafdc9e806008488768000ae1dc27a5960ce8d3ea780b6bd9fcc046c6df8020682850690813d04ed92182517a2c04710ed200da9b50000ee13d2c2547461013c2f60d914631c1a285010024510011ea0593e0ae1dc27b152babd9a23f94607cc0047a,
  0x78e56dc02f66c475d31c634ee0f53ec774fd1bc36b644f468e318008def5a0d46f000684d18e5346000344630f01da3180041ad8829362000149f3052000d363d0748164f82b84f2bcf1c3b95b700bd8af9d70b10613d24706661c3427707b1de1336434268c729d70011e83a40b27c1dc27b4d0ae578af8584fa0f53ba4748e0023d0748164f82b87709e9612a0404eee8d23a63028bd9fcc510ec1e03416e49ed89f33c778e0003a40b27c1de10805008848a124f834841278007a4f9de30780f0001a6c7a8164f82b87709ec54afaf60d0fe4ebc1848efde0c92581ed940214248e0023d0748164f82b8774b2c1955aba582b356faaa598daa312300641053e98945062c1e0454f7118080120291617b230000d319bc7a8164f82b84f56c19da1b14268161a898543af3cae9486c716a23446000d349f40b0ae13c2d86d0ec922063d06c88a00034d8f41d09f40b0ae1dc27a5960c8a1180100240517b3f9,
  0x7a9f41998830e16031af55ea001a6c7a0e902c9f0570ee13e31bef0ec82d3d31608a0e53e83d4eedfc093157f45718a34f03c1a207b6d832fdc0900069b1e83a40b27c15c3b84f7de1d92c46f4c605012b7f78abd8aa4020d0fe40f41a41a3b5bf80069b1e83a13e81615c3b84f8c6fbc3b27e07a9ddd1b1649e82c080192b882c0047a8164f82b8777de1d93bba369a13c3a3162aa8480900f7f457105b4f03c1a207b6d832fdd058000800ccc39880d093c0034d8f502c9f0570ee13d3bba30e8c58aa81262afe8ae15f69e0783440f6db065fba12000d363d0748164f82b87709efbc3b277746c5a37a630280943c2f62a8554343f903c0b127a121da034aa8008f502c9f0570ee13d8abfa5ed1bc0034d8f41d09f40b0ae1dc2780e02204d321602bc08817c63064105ba9884fb1dd3f0588de9e9b21a38c60023d13e81615c27b4d2bcf1ca7c630729e8368587c718c0047a0e84fa058570ee13da695e,
  0x27c1dd0534d09efbdf82fa0ec9f81ea797ea5516e23e6ac8f80034d8164f82b87709e0380895e0b67cd80a587c71b02c03a0709ed8080069b1e83a13e81615c3b84f414038088132bc5801102f0b67cd3f03d074e8d3cbf58d8a8da9840544860a847c71857c3436d8b8d95b231c252f449792b6c70c0713012002758080069b1e83a13e81615c3b84f414aad552cd5980440980e2c00881795e0b67cd3181404abd9fcb5143a56d2c2540809f8ab3a34f2fd4030046fc09c3413c3e6000a113c6ca4f00040481e0180300074706a0c2101da4a4138044a24f5b2360860f4580b9a1c4410839b504e001a6c7a0e84fa058570ee13d2cb0646118d87832082dc0c427d0d09dcb403c08a9e82c3cf6c69850520a0009f8368764905a0b2b0c04e5a00034d8f41d09f40b0ae1dc27c637de1d905af5020c55fd15c628d3c0ca532d2c580b0670b100987b0f000d363d07427d02c2b87709f18df7a0b4b004833a77,
  0x4fc9e55aa2143a0e8a6143028e0019835801174afc1a01322c9792b8b83b524c276c84a52688e13ed8c550ab4d6424502ed76c9240034d8f41d20593e0ae1dc27a0a556aa930a5a4aa8f9d1bf501c04409b160445782da7e4f2d515aa2113a98c0a2f68d0018ab3516fc0110e8682785160d03306a8409e8286c8d82182517a309dcd1041c441cdaa1d000d363d07427d02c2b87709e8292d25547ce8dfa80e02204d8b02205e9f93c95f0d0db5fcc5c6a2d95b231c6c0875e892b252efca40e26c60d60032d84e2744e80069b1e83a13e81615c3b84f414c05f83ef01e0517d16062a0c51f2582b6988aa15e7a0985b243379cd3c31939271065308000e902c9f07709e15d053f001ed340a15f0b05513ea7b0885500034d8f41d20593e0ae1dc27a0a7e0051f7afa698cdda180f2bf104b003147c9601e83a7ea5521bb54038d3db1a218530cd5a8016c0f453c12b1c43a42243577ccb5de9b32a80023d40b,
  0x7fc9fa3bb650daf5a1341a6ea001a6c7a0e902c9f0570ee13d052ba6a8fc11f00f028e012c25a2c057cae1ed0620ccada7d4c45501ec484ee1a0af80069b1e83a13e81615c3b84f414ae8070110265801102f29e9692aa77746fd55aa7a6a88841a9463da50c16380070bd80324f310fe4022100d04f20d3540011ea0593e0ee13d052ba61e960a78394f4fc95314f0011e83a13e8161dd5d30f8f89f53f0440da9e98780069b1e89f40b0ae1dc27a0a574c3c1e83a4eee8dfa94f56ad50202218f8534b738c0d057e3e0008164f82b8774920fc1904131216d1427e5749695d00069b1ea0593e09eb6d052ba556aa92483f06415c208773121d13e85b4509f81e0454f6231a63376870dda7b63866f342c446268014850635b4504b223d696ae8000141182300034d8164f82b87709e9242080e02204caf3750b69f82d80069b1e83a13e81615c3b84f4149852d25547ce8dfa80e02204d8b3542bc0881785b,
  0x568898c7aa24ae96182b2c610a593884b688d1517a3b5ac61d3bbf407a18d4aab30440a91041e6748ec0022653c63d5104c5440012aa59526898000577ead4daaa175268995f29300015d4f18f546a553f02f0a0a595100007c0f53e332546001d74425d0b082b96004406d0b15e67cac09133b31e002213ae0ae134263576109f94b03d4b263dfaaa36a6a890ba1909800161336584001d72af75c001d829c53800174057584b08004420aeeb9d700088415dd83b0000ba1aeae800015e2144200015d742e8000d360593e0ae1dc2796489ce8e27c0c8a6d942b80069a1d09f40b0ae1dc279648211383680e022990af0587c72053f3a365e10dd180069ad319bc7a0e84fa058570ee13d6da0a57457c1f832082dc13eb752d09681e0451189e9a186d0ce4d21ba7769ed8c02bcf866162248635b4504b223d6965900027d2d09f82206d4f45a00034d0e84fa058570ee13d0515f07e104070110262e4af375,
  0x4b1104f6a7c30e1d831bd909e5800f2163b6cf8b0000584ba02bc86803069ecc285aad251cbd900015d55acd554b31c6b51463105a24410011096105775c899fa3ef6aea8cb025452c1d94ba7e07c0f538a934ee0b023a7349ea8c000576aea8d4aa7e4a81414b2a3001109613ae0aeaad66b572c09514b0764fc0f9552cc4e2e35a2351462d5c0005775ca723682652e9c03925407a6252a0000ae1354bb578daa59ab800884eb94e05753c8991dbf14ae960101ed4f8d103aa2f7e8fd00029c88415d612e8556b3430aaa598e35a8a316889c4a3c6d0408593ab3e09a76c10000884eb94e05744c8ec383350ee1d5f8a563dafd113b527e20002ba964f91b41783e4e4cd4000570e0a8d992968da0bd392c700015c3bb320961d550ac77d4e39a9b35432cc8002c275d1082bae80dc1842d16a2bcd6a3722952ef70384192721c0003ae88415c26a978db1b94b332096b1cb538e66a5a80044275ca702ba9e,
  0x4528aa11ac34b2001d7442538ba16104d6427c60b9ee7fa0b806c0109a001613ae8848981f84153c9c40db4e4e8decaf05d0b2871bd8000aeba21333d4348714a2a4438001d744253815d1303f082a7938b7b69c955993216e07b954acb05ae353935105e8c53b3446f6001d7057884a712a9f1720bfe3682d4e852411274000b0a212e875ca791303f0829c40db7b58ecd4af0770ea1a82e3ea7c4d38048787b61b5a7000584eba2101b0c21683815e4aa135bdb7b00015e3701b4e406c003ae0af1094e1f17211b816b7b292dec003ae884a702bae85846254a98f4fc95d2d03c0e49c4f681903c7ad0b2b067ccec9127100015d55acd554b31c6b51462d1138c7004c9bd3880075d1094e2e858415c1101b42c7ad9f2b0244cec39000584ba03904e81863cc780044cfd1f79600eafc12bc414f88980005744cfd0b03ef0eaa5a368704f89581f3f04e40c5f8000539109d7057584ba14f2267e8fbd51a57,
  0x462d2936a6d0009614e3ae5a6b0cc3186000b0d14a3167c9b8982290009b92d26e0009b92c2580008d969ad30008a961ac30011b82ba316949b9370006b08a42ba3646c001ad2290ae8a9150006b415d14a290008502bc6e8dc0010a3586b00010a35a6b4001a52e8584cf82bbae884a709135c6768515829d3d68500021667ccf80034a0aea7d0b2160008b5a534a00015d6322b45a8b4002c6462b15630005408c54fa9f000ffd632c6000ffd502a00008c5ffbff000eb94e4420aea791303f0829c5bda574b40f10caab59a1b83085a040aa9661eb71ad69a8a29462f71a233e8e04b50b23100015d3e0770ea1a93bbea542d4d0ba194320002ba9c75d109612e844c0fc20a9e4e2ded2cb3255295539276688c8117a3159661d9095e818175bd8000af1b53927004c9c8002c25d01d59940c6640014e4420aea593e46d552b2d3938d04cd44a32318e0d1154800584eba210570dc168382554b2134af35a,
  0x2d575c18d0e2d5000eb9372d34b0b0dc53ae00015d6aad50000923744275c17cb6bae000d251485747215c0033e4da0901200067cd25a4800452d299f2e85844919f00030cffc2f85f000619ff8630c600114c1845200137057
]
private def stream4 : List Nat :=
  List.flatten [stream4_0, stream4_1]
private def exports4 : List (Nat × (Nat × Nat)) := [
  (724, 0x0, 0x0)
]
end OMA.RamseyCubeBlocks

open OMA.RamseyCubeBlocks in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R2_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1.H2 := by
  intro a hF hU
  have h0 : ∀ cl ∈ ([] : List (Nat × Nat)), validCl a cl := by simp
  have hb0 := block_sound (depth := 10) (bits := 10) (mask := 1023) (perChunkM1 := 255) (steps := 900) (fuel := 74) (baseMask := 0xa9120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a912000000000000000000000000000000000000000000000000000000000000ab520000035200400340030000000000000000002b720062295200400072005200000000000000400040000000400000000000002b522b7203520352007a00520062195203400300034003400000000000000000035229722b52ab520372007200000065004000400040000000000000000000652b5a2b7aab5a035a035a007a007a0003fff90000000000000dd000000000000000000000000002b0000000001000000002c3100421e00ff1ef0720888b0000fff1f100b003a00fff53118e800000000000000001280000000008000500000000000dee00000001001000a5b0481c000000002000370af000fdfbfffffbf00020882ea3000fff05000af7000fff7fffdbfffff776ebbfffff000d7effffeddaff8000bfbfffab0000005e74fa00f98000000000000400000001000000609f8013184c60475df8003000c000000f00000000000001f8027e46f681901980000000000000000000000020040000e04084a87046004a020a28e610007f0000000841860000000000000861808000008861c61978000a8ca600007f0000000000000000000000008000000201a8d0740002271ac30001fffffffffffbfe00390d203bbcfe00e4ff7fc70e81ff24c363c70e94ff) (importMask := 0x0)
    (exports := exports0) (chunks := stream0) hF hU h0 (by decide +kernel)
  have h1 := append_valid h0 hb0
  have hb1 := block_sound (depth := 10) (bits := 10) (mask := 1023) (perChunkM1 := 255) (steps := 900) (fuel := 75) (baseMask := 0x12000000000000000000000000000000000000000000000000000000000000000000000012000000000000000000000000000100120000000000000000000000000000000000000000000000000000000000000012001200120012000000000000101200000000000000000000000000000000001200120012001200120012000000000012000000120000000000000000000080120012001200120012001200000900ff7c0000000000000001000000000000001000000000030001459104000000000be7000021000003ff161096480000fdf4300067fa30077f0011c47b00000000000000000000000000000000000000000000000000000000000025886012000000963023f76ab000f6f8fbfb69f0003ced6a330000005fa2daf0000000fff179ffff7000ffefefff000000fffbf9fffb9000ffbfffff000000766eebf36df000000000000000400000000008001f8097190daaf11f6000002000000000000000000000000006ee46e6809640009008901000000009000000000000009a089a10900006ce000a8cc0000000010000200000100000000000081980c30008a961c79bf0000e2cc20000000000000000000000000020086000489c103908611a00652002061000ffbffffffffe00390d203bbc0000e4ff7bc70e01fce4ff73c70e957f) (importMask := 0xffffffffff7c7f792e3e37f733d7f67e02004001c3f0001c464ebe73efa803098b7fffe00007f9ffffffff9ddafffbbfcf67f6)
    (exports := exports1) (chunks := stream1) hF hU h1 (by decide +kernel)
  have h2 := append_valid h1 hb1
  have hb2 := block_sound (depth := 10) (bits := 10) (mask := 1023) (perChunkM1 := 255) (steps := 900) (fuel := 83) (baseMask := 0x12000000000000000000000000000000000000000000000000000000000000001200000012001200120012000000000000000000120012801200020002000200000000000000020002000000020000000000000012801200120012000200020002101200020002001200020000000000000000001200120012000200020002000000000000001200020000000000000000000000120012801200120002000200020900ff6c0000000000000000000000000012000000000000030000010000800000001ff4210800000005ff5710004000005dd400194dfa500bef40018c7b00000000000000000000000000000000200128000000000000000081000064a060102500000010e292ec3000dcbf6ee3e9b00056f800a00000007fe00050000000feeffffffff000fff9fffb000000feffeffeed8000fffff9fe0000005421abfb586000000000000000400000001008009780025058a8653978000404000020000000400000060000020004c26f9a600010201000000000000080821000000002a8d8b8210007880008a882000000010000300100000100000010081980090056b800008ff80000e802000000010000000000000000002000000000201041000008001462800e0000ffffffbffffe00390d3fbbbf0000e6ff7b470e01fce4ff7bc70095ff) (importMask := 0x3fdabdff9bcfeff537bebbff0c3eefa7a7ec3efb8df23d002300094c97124f385b091a05aa807e63f9fe01fff8011c42014e1ff008028012f7ffe00008fbfffe77fd4821a0818a887056)
    (exports := exports2) (chunks := stream2) hF hU h2 (by decide +kernel)
  have h3 := append_valid h2 hb2
  have hb3 := block_sound (depth := 11) (bits := 11) (mask := 2047) (perChunkM1 := 255) (steps := 900) (fuel := 84) (baseMask := 0x20000000000000000000000000000000000000000000000000000000000000000800000030000000380000000000000000000000300010002000200020002000000000000000000000000000000000000000000038003800380038002000200000100000100010003800180000000000000000003000008030002000100030000000000000001000200000000000000000000000388038003800300038003800000100ff0c0000000000012000000000000000000000000000000009711100000000000361100161800001ff5018555d00005df740096407200fff5518cd04000000000000000000000000000000000000020025000000000101000000002011540080004721a3f3fb70007c3fabff2b70005f3060400000004d807fd1000000efd7ddff7ff000eef77dfb000000f7ff6f7bec70007ffbea57000000fd396a1c7df0000000000082000000040002002040000008c8e0031808000000000000000020000400004000005444222e10200000000000000000011000401000000057000000110006080008ec46000000000000000004000000000184102100c008805871661008000a88a200000000000000000000000040200020004000106040bc0000044800000000fffffffffefe00390d3fabbf0000fffff3efff01fce41f73c70e9400) (importMask := 0x7fe7bfeefaffffffbc7bfdfffffff1fdfffffddfdff7fbfbbfc0a1c752f0737f84d4412c03ffe3b27d1c134580f26dfb0082704802801081e782c7d6dc3a1b9e0ef9e3c1cfffdfc47e7dcff3f307fc0e9ce3ff9ffff0f17e0375fcbb0622858aaa9a48)
    (exports := exports3) (chunks := stream3) hF hU h3 (by decide +kernel)
  have h4 := append_valid h3 hb3
  have hb4 := block_sound (depth := 11) (bits := 11) (mask := 2047) (perChunkM1 := 255) (steps := 793) (fuel := 92) (baseMask := 0x10000000000000000000000000000000000000000000000000000000000000801000000010000000100010000000000000000080300030001000000020000000000000000000100010000000100000000000008038001000000038002800000000000000180000003000100000000000000000000080100010002000100000000000000000000000000000000000000000000080100038003800300020000000000800f3c8000000000000200000000000000000088000000006a009ff0400000000000361000107f0000036100000000000a3600010800c600a163006008000000000020008000000000000010000040000008200000000000000000024b840000000000c0de000fd8000edaeb20069800074a05cb000000044c049f3000000edcffefffff000efd7f9ff0000000806c000978000a9064400000000a806c400978000000000000601000001000000291f80013af9e8d79a3802000000000000002121020300000006f640e27a8800001200b80400000001b00ad0440000008aa8b8018060038c000a6044000000000060080080100000400000000180800ca0f84100180c000e8084000000000000000100001000004010000004b200d0771e0000272000001000fbfffffffffe00390d3db9bf0000e6ff7fd70e01fc048321c7001400) (importMask := 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc01bc915b5201881df85160002038e7fc0dbcefe600fdedd700006019424234f0a1800c021058020716082c4040164118000000812139041024093100632091fb2fee2bfce7d27e7c3bc7ff3f37b587e7ffdff047d71ee7c03e5fc2000a0054e900821)
    (exports := exports4) (chunks := stream4) hF hU h4 (by decide +kernel)
  obtain ⟨_, ⟨v, hv⟩⟩ := hb4 (0, 0) (by decide +kernel)
  simpa using hv
