import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1

/-! A bipartite finish for a linear space with a pentad. -/
namespace E19OnePentadCore

open Finset
open scoped Classical

private abbrev Point := Fin 12
private abbrev Block := Finset Point
private abbrev Space := Finset Block

private abbrev Proper {S : Space} {k : ℕ} (c : S → Fin k) : Prop :=
  ∀ A B, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

private abbrev Colorable (S : Space) (k : ℕ) : Prop :=
  ∃ c : S → Fin k, Proper c

theorem restrict {M L : Space} {k : ℕ} (hML : M ⊆ L)
    (h : Colorable L k) : Colorable M k := by
  obtain ⟨c, hc⟩ := h
  let incl (A : M) : L := ⟨A.val, hML A.property⟩
  exact ⟨c ∘ incl, fun A B hab hmeet =>
    hc (incl A) (incl B) (fun he => hab (Subtype.ext (congrArg (fun z : L => z.val) he))) hmeet⟩

private lemma two_points_force_same {L : Space}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    {a b : Block} (ha : a ∈ L) (hb : b ∈ L)
    {x y : Point} (hxy : x ≠ y)
    (hxa : x ∈ a) (hya : y ∈ a) (hxb : x ∈ b) (hyb : y ∈ b) : a = b := by
  by_contra hab
  have hsub : ({x, y} : Block) ⊆ a ∩ b := by
    intro v hv
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact mem_inter.mpr ⟨hxa, hxb⟩
    · exact mem_inter.mpr ⟨hya, hyb⟩
  have h2 := card_le_card hsub
  rw [card_pair hxy] at h2
  have h1 := hlin a ha b hb hab
  omega

/-- The second palette colors cross pairs by König's theorem. -/
theorem combine {L T : Space} {P : Block}
    (hT : ∀ a ∈ L, a ∉ T → ∃ p ∈ P, ∃ q ∉ P, a = {p, q})
    (hleft : ∀ p, ((univ : Block).filter fun q =>
      p ∈ P ∧ q ∉ P ∧ ({p, q} : Block) ∈ L \ T).card ≤ 5)
    (hright : ∀ q, ((univ : Block).filter fun p =>
      p ∈ P ∧ q ∉ P ∧ ({p, q} : Block) ∈ L \ T).card ≤ 5)
    (hpaint : Colorable T 7) : Colorable L 12 := by
  classical
  let G : Finset (Point × Point) := univ.filter fun e =>
    e.1 ∈ P ∧ e.2 ∉ P ∧ ({e.1, e.2} : Block) ∈ L \ T
  have hGleft (p : Point) : (G.filter fun e => e.1 = p).card ≤ 5 := by
    apply le_trans _ (hleft p)
    apply card_le_card_of_injOn (fun e : Point × Point => e.2)
    · rintro ⟨a, b⟩ hab
      obtain ⟨he, h⟩ := mem_filter.mp hab
      have h' : a = p := h
      subst a
      exact mem_filter.mpr ⟨mem_univ b, (mem_filter.mp he).2⟩
    · rintro ⟨a, b⟩ ha ⟨x, y⟩ hx h
      have hap : a = p := (mem_filter.mp ha).2
      have hxp : x = p := (mem_filter.mp hx).2
      exact Prod.ext (hap.trans hxp.symm) h
  have hGright (q : Point) : (G.filter fun e => e.2 = q).card ≤ 5 := by
    apply le_trans _ (hright q)
    apply card_le_card_of_injOn (fun e : Point × Point => e.1)
    · rintro ⟨a, b⟩ hab
      obtain ⟨he, h⟩ := mem_filter.mp hab
      have h' : b = q := h
      subst b
      exact mem_filter.mpr ⟨mem_univ a, (mem_filter.mp he).2⟩
    · rintro ⟨a, b⟩ ha ⟨x, y⟩ hx h
      have haq : b = q := (mem_filter.mp ha).2
      have hxq : y = q := (mem_filter.mp hx).2
      exact Prod.ext h (haq.trans hxq.symm)
  obtain ⟨cG, hcGL, hcGR⟩ := E19NearBlock.bipartite_edge_coloring G 5 hGleft hGright
  obtain ⟨cT, hcT⟩ := hpaint
  have hget (a : L) (ha : a.val ∉ T) : ∃ e : G, a.val = {e.val.1, e.val.2} := by
    obtain ⟨p, hp, q, hq, he⟩ := hT a.val a.property ha
    exact ⟨⟨(p, q), mem_filter.mpr ⟨mem_univ _, hp, hq, mem_sdiff.mpr
      ⟨he ▸ a.property, he ▸ ha⟩⟩⟩, he⟩
  let c (a : L) : Fin 12 := if ha : a.val ∈ T then
    ⟨(cT ⟨a.val,ha⟩).val, by have := (cT ⟨a.val,ha⟩).isLt; omega⟩
    else ⟨7 + (cG (hget a ha).choose).val, by have := (cG (hget a ha).choose).isLt; omega⟩
  refine ⟨c, ?_⟩
  intro a b hab hmeet heq
  have he := congrArg Fin.val heq
  by_cases ha : a.val ∈ T <;> by_cases hb : b.val ∈ T
  · simp only [c, dif_pos ha, dif_pos hb] at he
    exact hcT ⟨a.val, ha⟩ ⟨b.val, hb⟩
      (fun h => hab (Subtype.ext (congrArg (fun z : T => z.val) h))) hmeet (Fin.ext he)
  · simp only [c, dif_pos ha, dif_neg hb] at he
    have := (cT ⟨a.val,ha⟩).isLt
    omega
  · simp only [c, dif_neg ha, dif_pos hb] at he
    have := (cT ⟨b.val,hb⟩).isLt
    omega
  · simp only [c, dif_neg ha, dif_neg hb] at he
    let e := (hget a ha).choose
    let f := (hget b hb).choose
    have heA : a.val = {e.val.1, e.val.2} := (hget a ha).choose_spec
    have hfB : b.val = {f.val.1, f.val.2} := (hget b hb).choose_spec
    have hne : e ≠ f := fun h => hab (Subtype.ext (heA.trans (h ▸ hfB.symm)))
    have hce : cG e = cG f := Fin.ext (by
      change 7 + (cG e).val = 7 + (cG f).val at he
      omega)
    have heP := (mem_filter.mp e.property).2
    have hfP := (mem_filter.mp f.property).2
    rw [heA, hfB] at hmeet
    obtain ⟨x, hx⟩ := hmeet
    obtain ⟨hxe, hxf⟩ := mem_inter.mp hx
    simp only [mem_insert, mem_singleton] at hxe hxf
    rcases hxe with h | h <;> rcases hxf with h' | h'
    · exact hcGL e f hne (h.symm.trans h') hce
    · exact hfP.2.1 ((h.symm.trans h') ▸ heP.1)
    · exact heP.2.1 ((h'.symm.trans h) ▸ hfP.1)
    · exact hcGR e f hne (h.symm.trans h') hce

/-- The excess budget permits one four-point block, and none when there are eleven large blocks. -/
theorem pentad_budget {L : Space}
    (h9 : 9 ≤ (L.filter fun b => 3 ≤ b.card).card)
    (h5 : (L.filter fun b => b.card = 5).card = 1)
    (hbudget : 2 * (L.filter fun b => 3 ≤ b.card).card +
      3 * ((L.filter fun b => 3 ≤ b.card).filter fun b => b.card = 4).card +
      7 * ((L.filter fun b => 3 ≤ b.card).filter fun b => b.card = 5).card ≤ 30) :
    (L.filter fun b => b.card = 4).card ≤ 1 ∧
    ((L.filter fun b => 3 ≤ b.card).card = 11 →
      (L.filter fun b => b.card = 4).card = 0) := by
  have h4eq : ((L.filter fun b => 3 ≤ b.card).filter fun b => b.card = 4) =
      L.filter (fun b => b.card = 4) := by
    ext b
    simp only [mem_filter]
    constructor
    · rintro ⟨⟨h, _⟩, hs⟩
      exact ⟨h, hs⟩
    · rintro ⟨h, hs⟩
      exact ⟨⟨h, by omega⟩, hs⟩
  have h5eq : ((L.filter fun b => 3 ≤ b.card).filter fun b => b.card = 5) =
      L.filter (fun b => b.card = 5) := by
    ext b
    simp only [mem_filter]
    constructor
    · rintro ⟨⟨h, _⟩, hs⟩
      exact ⟨h, hs⟩
    · rintro ⟨h, hs⟩
      exact ⟨⟨h, by omega⟩, hs⟩
  rw [h4eq, h5eq, h5] at hbudget
  omega

/-- All large blocks other than the pentad project to at least two outside points. -/
theorem outside_of_large {L : Space} {P a : Block}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hPL : P ∈ L) (haL : a ∈ L) (hne : a ≠ P) (ha : 3 ≤ a.card) :
    2 ≤ (a \ P).card := by
  have hsum := card_sdiff_add_card_inter a P
  have hin := hlin a haL P hPL hne
  omega

/-- A certificate consists of a seven-color subspace and a residual cross graph of degree at most five. -/
private def PentadCertificate (L : Space) (P : Block) : Prop :=
  ∃ T : Space, P ∈ T ∧ (∀ a ∈ L, 2 ≤ (a \ P).card → a ∈ T) ∧
    (∀ p, ((univ : Block).filter fun q =>
      p ∈ P ∧ q ∉ P ∧ ({p, q} : Block) ∈ L \ T).card ≤ 5) ∧
    Colorable T 7

theorem finish_certificate {L : Space} {P : Block}
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hPL : P ∈ L) (hP5 : P.card = 5)
    (hcert : PentadCertificate L P) : Colorable L 12 := by
  obtain ⟨T, hPT, hS, hleft, hpaint⟩ := hcert
  apply combine (P := P) _ hleft _ hpaint
  · intro a ha haT
    have haP : a ≠ P := fun h => haT (h.symm ▸ hPT)
    have hin := hlin a ha P hPL haP
    have hout : (a \ P).card < 2 := Nat.lt_of_not_ge fun h => haT (hS a ha h)
    have hsum := card_sdiff_add_card_inter a P
    have ha2 := hsize a ha
    obtain ⟨p, hp⟩ := card_eq_one.mp (show (a ∩ P).card = 1 by omega)
    obtain ⟨q, hq⟩ := card_eq_one.mp (show (a \ P).card = 1 by omega)
    have hp' := mem_inter.mp (hp.symm ▸ mem_singleton_self p)
    have hq' := mem_sdiff.mp (hq.symm ▸ mem_singleton_self q)
    have he := sdiff_union_inter a P
    rw [hp, hq] at he
    refine ⟨p, hp'.2, q, hq'.2, ?_⟩
    simpa [union_comm, singleton_union] using he.symm
  · intro q
    exact (card_le_card (fun p hp => (mem_filter.mp hp).2.1)).trans hP5.le

private def encode12 (A : Finset (Fin 12)) : Nat :=
  A.fold (· ||| ·) 0 (fun i => 2 ^ i.val)

private def decode12 (mask : Nat) : Finset (Fin 12) :=
  univ.filter (fun i => mask.testBit i.val)

private def count12 (mask : Nat) : Nat := mask.bitIndices.length

private theorem testBit_encode12_nat (A : Finset (Fin 12)) (j : Nat) :
    (encode12 A).testBit j = true ↔ ∃ i ∈ A, i.val = j := by
  induction A using Finset.induction_on with
  | empty => simp [encode12]
  | @insert a A ha ih =>
    rw [show encode12 (insert a A) = 2 ^ a.val ||| encode12 A from fold_insert ha,
      Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, ih]
    simp

private theorem testBit_encode12 (A : Finset (Fin 12)) (i : Fin 12) :
    (encode12 A).testBit i.val = true ↔ i ∈ A := by
  rw [testBit_encode12_nat]
  exact ⟨fun ⟨j, hj, e⟩ => (Fin.ext e : j = i) ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩

private theorem decode12_encode12 (A : Finset (Fin 12)) : decode12 (encode12 A) = A := by
  ext i; simp [decode12, testBit_encode12]

private theorem encode12_injective : Function.Injective encode12 := by
  intro A B eq; simpa only [decode12_encode12] using congrArg decode12 eq

private theorem encode12_decode12 {mask : Nat} (lt : mask < 4096) : encode12 (decode12 mask) = mask := by
  apply Nat.eq_of_testBit_eq; intro j; apply Bool.eq_iff_iff.mpr; rw [testBit_encode12_nat]
  by_cases hj : j < 12
  · constructor
    · rintro ⟨i, hi, rfl⟩; exact (mem_filter.mp hi).2
    · intro hb; exact ⟨⟨j, hj⟩, mem_filter.mpr ⟨mem_univ _, hb⟩, rfl⟩
  · have h := Nat.testBit_lt_two_pow (lt.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 12 ≤ j)))
    rw [h]; simp only [Bool.false_eq_true, iff_false, not_exists]
    rintro i ⟨_, he⟩; have := i.isLt; omega

private theorem encode12_inter (A B : Finset (Fin 12)) : encode12 (A ∩ B) = encode12 A &&& encode12 B := by
  apply Nat.eq_of_testBit_eq; intro j; apply Bool.eq_iff_iff.mpr
  rw [Nat.testBit_and, Bool.and_eq_true, testBit_encode12_nat, testBit_encode12_nat, testBit_encode12_nat]
  constructor
  · rintro ⟨i, hi, e⟩; exact ⟨⟨i, (mem_inter.mp hi).1, e⟩, ⟨i, (mem_inter.mp hi).2, e⟩⟩
  · rintro ⟨⟨i, hi, e⟩, ⟨k, hk, f⟩⟩; exact ⟨i, mem_inter.mpr ⟨hi, (Fin.ext (e.trans f.symm) : i = k) ▸ hk⟩, e⟩

private theorem count12_encode12 (A : Finset (Fin 12)) : count12 (encode12 A) = A.card := by
  have eq : (encode12 A).bitIndices.toFinset = A.image Fin.val := by
    ext j; simp only [List.mem_toFinset, Nat.mem_bitIndices, testBit_encode12_nat, mem_image]
  have h := congrArg Finset.card eq
  simpa only [count12, List.card_toFinset, List.dedup_eq_self.mpr Nat.bitIndices_nodup,
    card_image_of_injective _ Fin.val_injective] using h

private theorem encode12_eq_zero (A : Finset (Fin 12)) : encode12 A = 0 ↔ A = ∅ := by
  have zero : encode12 (∅ : Finset (Fin 12)) = 0 := rfl
  rw [← zero, encode12_injective.eq_iff]

private theorem inter12_nonzero_iff (A B : Finset (Fin 12)) :
    (encode12 A &&& encode12 B) ≠ 0 ↔ (A ∩ B).Nonempty := by
  rw [← encode12_inter, ne_eq, encode12_eq_zero, nonempty_iff_ne_empty]

private theorem encode12_pair (i j : Fin 12) (hne : i ≠ j) : encode12 {i, j} = 2 ^ i.val ||| 2 ^ j.val := by
  simp [encode12, fold_insert, hne]

private theorem pair12_mask_iff (A : Finset (Fin 12)) :
    A.card = 2 ↔ ∃ i j : Fin 12, i < j ∧ encode12 A = 2 ^ i.val ||| 2 ^ j.val := by
  constructor
  · intro h; obtain ⟨i, j, hn, rfl⟩ := card_eq_two.mp h
    rcases lt_or_gt_of_ne hn with lo | hi
    · exact ⟨i, j, lo, encode12_pair i j hn⟩
    · exact ⟨j, i, hi, (encode12_pair i j hn).trans (Nat.or_comm _ _)⟩
  · rintro ⟨i, j, lo, e⟩
    have eq : A = {i, j} := encode12_injective (e.trans (encode12_pair i j (ne_of_lt lo)).symm)
    rw [eq, card_pair (ne_of_lt lo)]

private def clearBit (x : Nat) : Nat := x &&& (x - 1)

private theorem count12_clear (x : Nat) : count12 (clearBit x) = count12 x - 1 := by
  induction x using Nat.binaryRec with
  | zero => simp [count12, clearBit]
  | bit b x ih =>
    cases b
    · by_cases h : x = 0
      · subst x; simp [count12, clearBit]
      have pred : Nat.bit false x - 1 = Nat.bit true (x - 1) := by change 2 * x - 1 = 2 * (x - 1) + 1; omega
      have eq : clearBit (Nat.bit false x) = Nat.bit false (clearBit x) := by
        simp only [clearBit, pred, Nat.land_bit, Bool.false_and]
      simpa only [eq, count12, Nat.bitIndices_bit_false, List.length_map] using ih
    · have pred : Nat.bit true x - 1 = Nat.bit false x := by change 2 * x + 1 - 1 = 2 * x; omega
      have eq : clearBit (Nat.bit true x) = Nat.bit false x := by
        simp only [clearBit, pred, Nat.land_bit, Bool.true_and, Nat.and_self]
      rw [eq]; simp only [count12, Nat.bitIndices_bit_true, Nat.bitIndices_bit_false,
        List.length_cons, List.length_map, Nat.add_sub_cancel]

private theorem count12_zero_iff (x : Nat) : count12 x = 0 ↔ x = 0 := by
  constructor
  · intro h; have empty : x.bitIndices = [] := List.length_eq_zero_iff.mp h
    have s := Nat.sum_map_two_pow_bitIndices x
    simpa only [empty, List.map_nil, List.sum_nil] using s.symm
  · rintro rfl; simp [count12]

private theorem clearBit_zero_iff (x : Nat) : (clearBit x == 0) = true ↔ count12 x ≤ 1 := by
  rw [beq_iff_eq, ← count12_zero_iff, count12_clear]; omega

private def stateOf12 (blocks : List Nat) : Finset (Finset (Fin 12)) :=
  blocks.toFinset.image decode12
private theorem encode12_lt (A : Finset (Fin 12)) : encode12 A < 4096 := by
  change encode12 A < 2 ^ 12
  induction A using Finset.induction_on with
  | empty => decide
  | @insert x A hx ih =>
    rw [show encode12 (insert x A) = 2 ^ x.val ||| encode12 A from fold_insert hx]
    exact Nat.or_lt_two_pow (Nat.pow_lt_pow_right (by decide) x.isLt) ih




private def masksUnion (xs : List Nat) : Nat := xs.foldr (· ||| ·) 0

private def pairs7 : List Nat := (List.range 7).flatMap fun i =>
  ((List.range 7).filter fun j => i < j).map fun j => (1 <<< i) ||| (1 <<< j)

private def required (cs : List Nat) : List Nat :=
  3968 :: cs ++ pairs7.filter (fun p => cs.all fun a => p &&& a != p)

private def missing (cs : List Nat) : List Nat :=
  [128, 256, 512, 1024, 2048].filter fun p => p &&& masksUnion cs == 0

private def coverPairs (p : Nat) : List (Nat × Nat) :=
  (List.range 7).flatMap fun i =>
    ((List.range 7).drop (i + 1)).map fun j => (p ||| (1 <<< i), p ||| (1 <<< j))

private abbrev Group := Nat × List Nat

private def place (a : Nat) (gs : List Group) (next : List Group → Bool) : Bool :=
  match gs with
  | [] => false
  | (u, g) :: rest =>
    if a &&& u == 0 then
      next ((u ||| a, a :: g) :: rest) ||
        (if u == 0 then false else place a rest fun hs => next ((u, g) :: hs))
    else place a rest fun hs => next ((u, g) :: hs)

private def checkDisjoint : List Nat → Nat → Bool
  | [], _ => true
  | a :: as, u => (a &&& u == 0) && checkDisjoint as (a ||| u)

private def verifies (req labels : List Nat) (gs : List Group) : Bool :=
  let classes := gs.map Prod.snd
  let all := classes.flatten
  classes.length ≤ 7 && classes.all (fun g => checkDisjoint g 0) &&
    req.all all.contains && labels.all (fun p =>
      (coverPairs p).any fun (a,b) => all.contains a && all.contains b)

private def absorbSearch (req labels : List Nat) : List Nat → List Group → Bool
  | [], gs => verifies req labels gs
  | p :: ps, gs =>
    (coverPairs p).any fun (a,b) =>
      place a gs fun hs => place b hs fun js => absorbSearch req labels ps js

private def fastPop (m : Nat) : Nat :=
  let s := m - ((m >>> 1) &&& 1365)
  let t := (s &&& 819) + ((s >>> 2) &&& 819)
  let u := (t + (t >>> 4)) &&& 3855
  (u + (u >>> 8)) &&& 31

private abbrev PaintBlock := Nat × List Nat × Nat × Nat

private def toPaintBlock (a : Nat) : PaintBlock :=
  let inds := a.bitIndices.map (7 * ·)
  let stride := inds.foldr (fun i b => (1 <<< i) ||| b) 0
  (a, inds, stride, fastPop a)

private def banned (state : Nat) (a : PaintBlock) : Nat :=
  (a.2.1.foldr (fun i b => (state >>> i) ||| b) 0) &&& 127

private def saturated (todo : List PaintBlock) (state : Nat) : PaintBlock :=
  let init := (0, [], 0, 0)
  (todo.foldl (fun (best, score) a =>
    let n := 8 * fastPop (banned state a) + a.2.2.2
    if score < n then (a,n) else (best,score)) (init, 0)).1

private def chooseColor (a : PaintBlock) (state active budget : Nat)
    (gs : List Group) (next : Nat → Nat → Nat → List Group → Bool) : Nat → List Nat → Bool
  | _, [] => false
  | b, k :: ks =>
    if (banned state a).testBit k then
      chooseColor a state active budget gs next b ks
    else if active < k then false
    else
      (next (state ||| (a.2.2.1 <<< k)) (max active (k+1)) b
        (gs.modify k fun (u,g) => (u ||| a.1, a.1 :: g))) ||
      if b == 0 then false else chooseColor a state active budget gs next (b-1) ks

private def fastSearch (req labels : List Nat) :
    Nat → List PaintBlock → Nat → Nat → Nat → List Group → Bool
  | 0, _, _, _, _, _ => false
  | n+1, todo, state, active, budget, gs =>
    if todo.isEmpty then absorbSearch req labels labels gs
    else
      let a := saturated todo state
      chooseColor a state active budget gs
        (fastSearch req labels n (todo.erase a)) budget [0, 1, 2, 3, 4, 5, 6]

private def insertMask (a : Nat) : List Nat → List Nat
  | [] => [a]
  | b :: bs => if a ≤ b then a :: b :: bs else b :: insertMask a bs

private def paint (cs : List Nat) : Bool :=
  let rs := required cs
  let ps := missing cs
  let work := (rs.foldr insertMask []).map toPaintBlock
  let gs : List Group := List.replicate 7 (0, [])
  fastSearch rs ps (work.length + 1) work 0 0 2 gs ||
    fastSearch rs ps (work.length + 1) work 0 0 5 gs

private def Packing (xs : List Nat) (k : Nat) : Prop :=
  ∃ gs : List (List Nat), gs.length ≤ k ∧ gs.flatten.Perm xs ∧
    ∀ g ∈ gs, g.Pairwise (fun a b => a &&& b = 0)

private theorem disjoint_of_check (ms : List Nat) (acc : Nat)
    (h : checkDisjoint ms acc = true) :
    (∀ m ∈ ms, m &&& acc = 0) ∧ ms.Pairwise (fun a b => a &&& b = 0) := by
  induction ms generalizing acc with
  | nil => simp
  | cons m ms ih =>
    simp only [checkDisjoint, Bool.and_eq_true, beq_iff_eq] at h
    have hs := ih _ h.2
    have hsplit (n : Nat) (hn : n ∈ ms) : n &&& m = 0 ∧ n &&& acc = 0 := by
      have hh := hs.1 n hn
      rw [Nat.and_or_distrib_left, Nat.or_eq_zero_iff] at hh
      exact hh
    refine ⟨?_, List.pairwise_cons.mpr ⟨fun n hn => (Nat.and_comm m n).trans (hsplit n hn).1, hs.2⟩⟩
    intro n hn
    rcases List.mem_cons.mp hn with rfl | hn
    · exact h.1
    · exact (hsplit n hn).2

private theorem pairwise_symmetric_mem {xs : List Nat}
    (h : xs.Pairwise (fun a b => a &&& b = 0)) {a b : Nat}
    (ha : a ∈ xs) (hb : b ∈ xs) (hab : a ≠ b) : a &&& b = 0 := by
  induction xs with
  | nil => simp at ha
  | cons c cs ih =>
    obtain ⟨hc, hs⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp ha with eq | ha
    · subst a
      rcases List.mem_cons.mp hb with eq | hb
      · exact (hab eq.symm).elim
      · exact hc _ hb
    · rcases List.mem_cons.mp hb with eq | hb
      · subst b
        exact (Nat.and_comm _ _).trans (hc _ ha)
      · exact ih hs ha hb

private theorem packing_exists_function {xs : List Nat} {k : Nat} (h : Packing xs k) (hk0 : 0 < k) :
    ∃ col : Nat → Fin k, (∀ a ∈ xs, ∀ b ∈ xs, a ≠ b → a &&& b ≠ 0 → col a ≠ col b) := by
  obtain ⟨gs, hk, hp, hd⟩ := h
  have hw (a : Nat) (ha : a ∈ xs) : ∃ i : Fin gs.length, a ∈ gs.get i := by
    have ha' : a ∈ gs.flatten := hp.mem_iff.mpr ha
    obtain ⟨g, hg, hag⟩ := List.mem_flatten.mp ha'
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hg
    exact ⟨i, hi ▸ hag⟩
  let col (a : Nat) : Fin k :=
    if ha : a ∈ xs then ⟨(hw a ha).choose.val, (hw a ha).choose.isLt.trans_le hk⟩
    else ⟨0, by omega⟩
  refine ⟨col, ?_⟩
  intro a ha b hb hab hmeet he
  have he' : (hw a ha).choose = (hw b hb).choose := by
    apply Fin.ext
    simpa [col, ha, hb] using congrArg Fin.val he
  let i := (hw a ha).choose
  have ha' : a ∈ gs.get i := (hw a ha).choose_spec
  have hb' : b ∈ gs.get i := by
    dsimp only [i]; rw [he']; exact (hw b hb).choose_spec
  have hrel := hd (gs.get i) (List.get_mem _ _)
  exact hmeet (pairwise_symmetric_mem hrel ha' hb' hab)

private theorem place_true {a : Nat} {gs : List Group} {next : List Group → Bool}
    (h : place a gs next = true) : ∃ hs, next hs = true := by
  induction gs generalizing next with
  | nil => simp [place] at h
  | cons g gs ih =>
    rcases g with ⟨u, g⟩
    unfold place at h
    split at h
    · rcases Bool.or_eq_true_iff.mp h with h | h
      · exact ⟨_, h⟩
      · split at h
        · contradiction
        · obtain ⟨hs, hh⟩ := ih h
          exact ⟨_, hh⟩
    · obtain ⟨hs, hh⟩ := ih h
      exact ⟨_, hh⟩

private theorem absorbSearch_true {req labels ps : List Nat} {gs : List Group}
    (h : absorbSearch req labels ps gs = true) :
    ∃ hs, verifies req labels hs = true := by
  induction ps generalizing gs with
  | nil => exact ⟨gs, h⟩
  | cons p ps ih =>
    obtain ⟨⟨a,b⟩, _, h⟩ := List.any_eq_true.mp h
    obtain ⟨_, h⟩ := place_true h
    obtain ⟨_, h⟩ := place_true h
    exact ih h

private theorem chooseColor_true {a : PaintBlock} {state active budget : Nat}
    {gs : List Group} {next : Nat → Nat → Nat → List Group → Bool}
    {b : Nat} {ks : List Nat}
    (h : chooseColor a state active budget gs next b ks = true) :
    ∃ st ac d js, next st ac d js = true := by
  induction ks generalizing b with
  | nil => simp [chooseColor] at h
  | cons k ks ih =>
    unfold chooseColor at h
    split at h
    · exact ih h
    · split at h
      · contradiction
      · rcases Bool.or_eq_true_iff.mp h with he | he
        · exact ⟨_, _, _, _, he⟩
        · split at he
          · contradiction
          · exact ih he

private theorem fastSearch_true {req labels : List Nat} {n : Nat}
    {todo : List PaintBlock} {state active budget : Nat} {gs : List Group}
    (h : fastSearch req labels n todo state active budget gs = true) :
    ∃ hs, verifies req labels hs = true := by
  induction n generalizing todo state active budget gs with
  | zero => simp [fastSearch] at h
  | succ n ih =>
    unfold fastSearch at h
    split at h
    · exact absorbSearch_true h
    · obtain ⟨_, _, _, _, hh⟩ := chooseColor_true h
      exact ih hh

private def Packed (gs : List (List Nat)) : Prop :=
  ∃ c : Nat → Fin 7, ∀ a ∈ gs.flatten, ∀ b ∈ gs.flatten,
    a ≠ b → a &&& b ≠ 0 → c a ≠ c b

private theorem paint_of_verifies {cs : List Nat} {hs : List Group}
    (hh : verifies (required cs) (missing cs) hs = true) :
    ∃ gs : List (List Nat), Packed gs ∧
      (∀ a ∈ required cs, a ∈ gs.flatten) ∧
      ∀ p ∈ missing cs, ∃ ab ∈ coverPairs p, ab.1 ∈ gs.flatten ∧ ab.2 ∈ gs.flatten := by
  let gs := hs.map Prod.snd
  change (decide (gs.length ≤ 7) && gs.all (fun g => checkDisjoint g 0) &&
    (required cs).all gs.flatten.contains &&
    (missing cs).all (fun p => (coverPairs p).any fun (a,b) =>
      gs.flatten.contains a && gs.flatten.contains b)) = true at hh
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.contains_iff_mem, List.any_eq_true] at hh
  obtain ⟨⟨⟨hlen, hdisj⟩, hreq⟩, hex⟩ := hh
  refine ⟨gs, ?_, hreq, ?_⟩
  · obtain ⟨c, hc⟩ := packing_exists_function
      (xs := gs.flatten) (k := 7) ⟨gs, hlen, List.Perm.refl _,
        fun g hg => (disjoint_of_check g 0 (hdisj g hg)).2⟩ (by decide)
    exact ⟨c, hc⟩
  · intro p hp
    simpa using hex p hp

private def PaintCertificate (cs : List Nat) : Prop :=
  ∃ gs : List (List Nat), Packed gs ∧
    (∀ a ∈ required cs, a ∈ gs.flatten) ∧
    ∀ p ∈ missing cs, ∃ ab ∈ coverPairs p, ab.1 ∈ gs.flatten ∧ ab.2 ∈ gs.flatten

private theorem paint_sound {cs : List Nat} (h : paint cs = true) :
    PaintCertificate cs := by
  unfold paint at h
  obtain h | h := Bool.or_eq_true_iff.mp h
  all_goals
    obtain ⟨hs, hh⟩ := fastSearch_true h
    exact paint_of_verifies hh

private def readMask (m : Nat) : List Point → Nat
  | [] => 0
  | i :: is => Nat.bit (m.testBit i.val) (readMask m is)

private theorem readMask_lt (m : Nat) (xs : List Point) :
    readMask m xs < 2 ^ xs.length := by
  induction xs with
  | nil => simp [readMask]
  | cons a l ih =>
    rw [List.length_cons, Nat.pow_succ]
    cases hb : m.testBit a.val <;> simp only [readMask, hb, Nat.bit, Bool.cond_false, Bool.cond_true] <;> omega

private theorem readMask_bit {m : Nat} {xs : List Point} {i : Nat} (hi : i < xs.length) :
    (readMask m xs).testBit i = m.testBit (xs[i]'hi).val := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    cases i with
    | zero => cases hb : m.testBit a.val <;> simp [readMask, hb, Nat.bit, Bool.cond_false, Bool.cond_true]
    | succ i =>
      have h := ih (i := i) (by simpa using hi)
      rw [readMask, Nat.testBit_add_one]
      cases hb : m.testBit a.val <;> simp only [hb, Nat.bit, Bool.toNat_false,
        Bool.toNat_true, List.getElem_cons_succ] <;>
        simpa [show (2 * readMask m l + 1) / 2 = readMask m l by omega,
          show (2 * readMask m l) / 2 = readMask m l by omega] using h

private def rowOrder : List Point := List.finRange 12

private noncomputable def rowEquiv {xs : List Point} (hx : xs.Perm rowOrder) : Point ≃ Point :=
  (finCongr (hx.length_eq.trans (by decide)).symm).trans
    (List.Nodup.getEquivOfForallMemList (l := xs)
      (hx.nodup_iff.mpr (by decide))
      (fun i => hx.mem_iff.mpr (by simp [rowOrder])))

private theorem decode_readMask (m : Nat) {xs : List Point} (hx : xs.Perm rowOrder) :
    decode12 (readMask m xs) = (decode12 m).map (rowEquiv hx).symm.toEmbedding := by
  ext i
  have hi : i.val < xs.length := by have h := hx.length_eq; change xs.length = 12 at h; omega
  simp only [decode12, mem_filter, mem_univ, true_and, mem_map, Equiv.coe_toEmbedding]
  rw [readMask_bit hi]
  change m.testBit (rowEquiv hx i).val = true ↔
    ∃ a, m.testBit a.val = true ∧ (rowEquiv hx).symm a = i
  constructor
  · intro h
    exact ⟨_, h, (rowEquiv hx).symm_apply_apply i⟩
  · rintro ⟨a, ha, he⟩
    rw [← he, Equiv.apply_symm_apply]
    exact ha

private def digit (a : Nat) : Nat := 4096 * count12 a + a

private def better (bs alt : List Nat) (ord : List Point) : Bool :=
  alt.isPerm bs && ord.isPerm rowOrder &&
    (bs.map digit).lex ((alt.map (fun a => readMask a ord)).map digit)

private def pop (m : Nat) : Nat :=
  let s := m - ((m >>> 1) &&& 1365)
  let t := (s &&& 819) + ((s >>> 2) &&& 819)
  let u := (t + (t >>> 4)) &&& 3855
  (u + (u >>> 8)) &&& 31

private def refineRows (groups : List Nat) (c : Nat) : List Nat :=
  groups.flatMap fun g =>
    let yes := g &&& c
    let no := g ^^^ yes
    (if yes == 0 then [] else [yes]) ++ (if no == 0 then [] else [no])

private def groupMask (c : Nat) (groups : List Nat) : Nat :=
  groups.foldl (fun a g =>
    let n := pop g
    let k := pop (g &&& c)
    (a <<< n) ||| (((1 <<< k)-1) <<< (n-k))) 0

private def orderFromGroups (groups : List Nat) : List Point :=
  groups.reverse.flatMap fun g => rowOrder.filter fun i => g.testBit i.val

private def searchBetter (bs : List Nat) :
    List Nat → List Nat → List Nat → List Nat → Bool
  | [], _, _, _ => false
  | b :: tail, rem, rev, groups =>
    rem.any fun c =>
      if pop c != pop b then false
      else
        let v := groupMask c groups
        if b < v then
          better bs ((c :: rev).reverse ++ rem.erase c) (orderFromGroups (refineRows groups c))
        else v == b && searchBetter bs tail (rem.erase c) (c :: rev) (refineRows groups c)

private def smaller (bs : List Nat) : Bool :=
  searchBetter bs bs bs [] [4095]

private theorem searchBetter_sound {bs ref rem rev : List Nat} {g : List Nat}
    (h : searchBetter bs ref rem rev g = true) :
    ∃ alt ord, better bs alt ord = true := by
  induction ref generalizing rem rev g with
  | nil => simp [searchBetter] at h
  | cons b tail ih =>
    simp only [searchBetter, List.any_eq_true] at h
    obtain ⟨c, _, h⟩ := h
    split at h
    · contradiction
    · split at h
      · exact ⟨_, _, h⟩
      · simp only [Bool.and_eq_true] at h
        exact ih h.2

private theorem lex_append {x y : List Nat} (hlen : x.length = y.length)
    (h : List.Lex (· < ·) x y) (a b : List Nat) :
    List.Lex (· < ·) (x ++ a) (y ++ b) := by
  induction h with
  | nil => simp at hlen
  | cons _ ih => exact .cons (ih (by simpa using hlen))
  | rel h => exact .rel h

private def Maximal (cs : List Nat) : Prop :=
  ∀ alt : List Nat, alt.Perm cs → ∀ ord : List Point, ord.Perm rowOrder →
    ¬ List.Lex (· < ·) (cs.map digit) ((alt.map (fun a => readMask a ord)).map digit)

private theorem maximal_prefix (cs tail : List Nat) (h : Maximal (cs ++ tail)) :
    Maximal cs := by
  intro alt hp ord ho hl
  apply h (alt ++ tail) (hp.append_right tail) ord ho
  simp only [List.map_append]
  exact lex_append (by simpa using hp.length_eq.symm) hl _ _

private theorem smaller_false {cs : List Nat} (h : Maximal cs) : smaller cs = false := by
  apply Bool.eq_false_iff.mpr
  intro hs
  obtain ⟨alt, ord, ho⟩ := searchBetter_sound hs
  simp only [better, Bool.and_eq_true, List.isPerm_iff, List.lex_eq_true_iff_lex,
    decide_eq_true_eq] at ho
  exact h alt ho.1.1 ord ho.1.2 ho.2

private def move (e : Point ≃ Point) (m : Nat) : Nat :=
  encode12 ((decode12 m).map e.toEmbedding)

private theorem decode_move (e : Point ≃ Point) (m : Nat) :
    decode12 (move e m) = (decode12 m).map e.toEmbedding :=
  decode12_encode12 _

private theorem move_bound (e : Point ≃ Point) (m : Nat) : move e m < 4096 :=
  encode12_lt _

private theorem move_size (e : Point ≃ Point) {m : Nat} (hm : m < 4096) :
    count12 (move e m) = count12 m := by
  have h := count12_encode12 (decode12 m)
  rw [encode12_decode12 hm] at h
  rw [move, count12_encode12, card_map, h]

private theorem move_comp (e f : Point ≃ Point) (m : Nat) :
    move f (move e m) = move (e.trans f) m := by
  unfold move
  rw [decode12_encode12, map_map]
  rfl

private theorem read_as_move {ord : List Point} (ho : ord.Perm rowOrder) (m : Nat) :
    readMask m ord = move (rowEquiv ho).symm m := by
  have hb := readMask_lt m ord
  rw [ho.length_eq] at hb
  change readMask m ord < 4096 at hb
  rw [← encode12_decode12 hb, decode_readMask m ho]
  rfl

private theorem exists_maximal_list (xs : List Nat) (hb : ∀ a ∈ xs, a < 4096) :
    ∃ cs : List Nat, ∃ p : List Nat, p.Perm xs ∧ ∃ e : Point ≃ Point,
      cs = p.map (move e) ∧ Maximal cs := by
  let S : Finset (List Nat × Equiv.Perm Point) := xs.permutations.toFinset ×ˢ univ
  let rank (z : List Nat × Equiv.Perm Point) := (z.1.map (move z.2)).map digit
  have hS : S.Nonempty := ⟨(xs, Equiv.refl Point),
    mem_product.mpr ⟨List.mem_toFinset.mpr (List.mem_permutations.mpr (List.Perm.refl _)), mem_univ _⟩⟩
  obtain ⟨⟨p, e⟩, hp, hmax⟩ := Finset.exists_max_image S rank hS
  have hp' : p.Perm xs := List.mem_permutations.mp (List.mem_toFinset.mp (mem_product.mp hp).1)
  refine ⟨p.map (move e), p, hp', e, rfl, ?_⟩
  intro alt hperm ord hord hlt
  let f := (rowEquiv hord).symm
  have he (a : Nat) (ha : a ∈ p) : move e.symm (move e a) = a := by
    rw [move_comp]
    have hh : e.trans e.symm = Equiv.refl Point := by ext x; simp
    rw [hh, move]
    simpa using encode12_decode12 (hb a (hp'.mem_iff.mp ha))
  let q := alt.map (move e.symm)
  have hpq : q.Perm p := by
    have hq := hperm.map (move e.symm)
    rw [List.map_map, show p.map (move e.symm ∘ move e) = p from
      (List.map_congr_left he).trans (List.map_id _)] at hq
    exact hq
  have hqS : (q, e.trans f) ∈ S :=
    mem_product.mpr ⟨List.mem_toFinset.mpr (List.mem_permutations.mpr (hpq.trans hp')), mem_univ _⟩
  have hqmax := hmax _ hqS
  change (q.map (move (e.trans f))).map digit ≤ (p.map (move e)).map digit at hqmax
  have hh (a : Nat) (ha : a ∈ alt) : move (e.trans f) (move e.symm a) = readMask a ord := by
    rw [move_comp, read_as_move]
    have heq : e.symm.trans (e.trans f) = f := by ext x; simp [f]
    rw [heq]
  dsimp only [q] at hqmax
  have hmaps : (alt.map (move e.symm)).map (move (e.trans f)) =
      alt.map (fun a => readMask a ord) := by
    rw [List.map_map]
    exact List.map_congr_left hh
  rw [hmaps] at hqmax
  exact (not_lt_of_ge hqmax) hlt

private theorem masksUnion_bit (xs : List Nat) (j : Nat) :
    (masksUnion xs).testBit j = true ↔ ∃ a ∈ xs, a.testBit j = true := by
  induction xs with
  | nil => simp [masksUnion]
  | cons a as ih =>
    change (a ||| masksUnion as).testBit j = true ↔ _
    simp only [Nat.testBit_or, Bool.or_eq_true, ih, List.mem_cons]
    aesop

private theorem masksUnion_full {xs : List Nat} (hb : ∀ a ∈ xs, a < 4096)
    (hc : ∀ i : Point, ∃ a ∈ xs, i ∈ decode12 a) : masksUnion xs = 4095 := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < 12
  · obtain ⟨a, ha, hai⟩ := hc ⟨j, hj⟩
    rw [(masksUnion_bit _ _).mpr ⟨a, ha, (mem_filter.mp hai).2⟩]
    exact (Nat.testBit_two_pow_sub_one (n := 12) (i := j)).trans (by simp [hj]) |>.symm
  · have h0 : (4095 : Nat).testBit j = false :=
      Nat.testBit_lt_two_pow (show 4095 < 2^j from
        (show 4095 < 2^12 by decide).trans_le (Nat.pow_le_pow_right (show 0 < (2 : Nat) by decide) (by omega)))
    rw [h0]
    apply Bool.eq_false_iff.mpr
    rintro h
    obtain ⟨a, ha, he⟩ := (masksUnion_bit _ _).mp h
    rw [Nat.testBit_lt_two_pow ((hb a ha).trans_le
      (Nat.pow_le_pow_right (show 0 < (2 : Nat) by decide) (show 12 ≤ j by omega)))] at he
    contradiction

private theorem read_identity {a : Nat} (ha : a < 4096) :
    readMask a rowOrder = a := by
  apply Nat.eq_of_testBit_eq
  intro j
  have hlen : rowOrder.length = 12 := by decide
  by_cases hj : j < 12
  · have hj' : j < rowOrder.length := hlen.symm ▸ hj
    rw [readMask_bit hj']
    simp [rowOrder]
  · have hpow : 2^12 ≤ 2^j := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (ha.trans_le hpow)]
    apply Nat.testBit_lt_two_pow
    exact (by simpa only [hlen] using readMask_lt a rowOrder :
      readMask a rowOrder < 2^12).trans_le hpow

private theorem ordered_digits {cs : List Nat} (hb : ∀ a ∈ cs, a < 4096)
    (h : Maximal cs) : cs.Pairwise (fun a b => digit b ≤ digit a) := by
  have hs : ∀ alt : List Nat, alt.Perm cs →
      ¬ List.Lex (· < ·) (cs.map digit) (alt.map digit) := by
    intro alt hp hl
    apply h alt hp rowOrder (List.Perm.refl _)
    have hid : alt.map (fun x => readMask x rowOrder) = alt :=
      (List.map_congr_left (fun c hc => read_identity (hb c (hp.mem_iff.mp hc)))).trans (List.map_id _)
    rwa [hid]
  clear h
  induction cs with
  | nil => simp
  | cons a as ih =>
    refine List.pairwise_cons.mpr ⟨?_, ih (fun b hb' => hb b (List.mem_cons_of_mem _ hb')) ?_⟩
    · intro b hmem
      by_contra! hn
      let alt := b :: a :: as.erase b
      have hp : alt.Perm (a :: as) :=
        (List.Perm.swap a b (as.erase b)).trans ((List.cons_perm_iff_perm_erase.mpr
          ⟨hmem, List.Perm.refl _⟩).cons a)
      apply hs alt hp
      apply List.Lex.rel
      exact hn
    · intro alt hp hl
      exact hs (a :: alt) (hp.cons a) (.cons hl)


private def sameRows (p : List Nat) : Nat :=
  p.foldr (fun b eq => eq &&& (2047 ^^^ (b ^^^ (b >>> 1)))) 2047

private def badRows (eq c : Nat) : Nat := eq &&& c &&& (2047 ^^^ (c >>> 1))

private theorem sameRows_bit (p : List Nat) (j : Nat) :
    (sameRows p).testBit j = true ↔
      j < 11 ∧ ∀ a ∈ p, a.testBit j = a.testBit (j+1) := by
  induction p with
  | nil =>
    change (2^11-1).testBit j = true ↔ _
    rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    simp
  | cons a as ih =>
    change (sameRows as &&& (2047 ^^^ (a ^^^ (a >>> 1)))).testBit j = true ↔ _
    simp only [Nat.testBit_and, Bool.and_eq_true, ih, Nat.testBit_xor,
      Nat.testBit_shiftRight, Nat.add_comm 1 j, List.mem_cons]
    constructor
    · rintro ⟨⟨hj, ht⟩, he⟩
      rw [show (2047 : Nat) = 2^11-1 by decide, Nat.testBit_two_pow_sub_one,
        decide_eq_true hj] at he
      refine ⟨hj, fun b hb => ?_⟩
      rcases hb with rfl | hb
      · cases ha : b.testBit j <;> cases hb : b.testBit (j+1) <;> simp_all
      · exact ht _ hb
    · rintro ⟨hj, ht⟩
      refine ⟨⟨hj, fun b hb => ht b (Or.inr hb)⟩, ?_⟩
      rw [show (2047 : Nat) = 2^11-1 by decide, Nat.testBit_two_pow_sub_one,
        decide_eq_true hj, ht a (Or.inl rfl)]
      simp

private theorem rowEquiv_of_map (e : Point ≃ Point) :
    rowEquiv (Equiv.Perm.map_finRange_perm e : (rowOrder.map e).Perm rowOrder) = e := by
  apply Equiv.ext
  intro i
  change (((List.finRange 12).map e)[i.val]'(by simp [i.isLt])) = e i
  simp

private theorem encode_sum (A : Block) : encode12 A = ∑ i ∈ A, 2^i.val := by
  have he : (encode12 A).bitIndices.toFinset = A.image Fin.val := by
    ext j
    simp only [List.mem_toFinset, Nat.mem_bitIndices, testBit_encode12_nat, mem_image]
  rw [← Finset.sum_image (f := fun j : Nat => 2^j)
    (fun _ _ _ _ he => Fin.val_injective he), ← he]
  rw [List.sum_toFinset _ Nat.bitIndices_nodup]
  exact (Nat.sum_map_two_pow_bitIndices _).symm

private theorem move_swap_fixed (m : Nat) (hm : m < 4096) (i j : Point)
    (he : m.testBit i.val = m.testBit j.val) : move (Equiv.swap i j) m = m := by
  have hset : (decode12 m).map (Equiv.swap i j).toEmbedding = decode12 m := by
    ext v
    rw [Finset.mem_map_equiv, Equiv.symm_swap, Equiv.swap_apply_def]
    simp only [decode12, mem_filter, mem_univ, true_and]
    by_cases hi : v = i
    · subst v; simp [he]
    · by_cases hj : v = j
      · subst v; simp [hi, he]
      · simp [hi, hj]
  rw [move, hset, encode12_decode12 hm]

private theorem move_swap_increase (m : Nat) (hm : m < 4096) (i j : Point) (hij : i < j)
    (hi : m.testBit i.val = true) (hj : m.testBit j.val = false) :
    m < move (Equiv.swap i j) m := by
  let S := decode12 m
  have hi' : i ∈ S := mem_filter.mpr ⟨mem_univ _, hi⟩
  have hj' : j ∉ S := by simp [S, decode12, hj]
  have hS : insert i (S.erase i) = S := insert_erase hi'
  have hf : (S.erase i).map (Equiv.swap i j).toEmbedding = S.erase i := by
    ext v
    rw [Finset.mem_map_equiv, Equiv.symm_swap, Equiv.swap_apply_def]
    by_cases hvi : v = i
    · subst v; simp [hj']
    · by_cases hvj : v = j
      · subst v; simp [hvi, hj']
      · simp [hvi, hvj]
  have hswap : S.map (Equiv.swap i j).toEmbedding = insert j (S.erase i) := by
    rw [← hS, Finset.map_insert, Equiv.coe_toEmbedding, Equiv.swap_apply_left]
    rw [hS, hf]
  nth_rw 1 [← encode12_decode12 hm]
  change encode12 S < encode12 (S.map (Equiv.swap i j).toEmbedding)
  rw [hswap, encode_sum S, encode_sum (insert j (S.erase i)),
    Finset.sum_insert (fun hjS => hj' (mem_erase.mp hjS).2)]
  have hlhs : (∑ v ∈ S, 2^v.val) = 2^i.val + ∑ v ∈ S.erase i, 2^v.val := by
    have hsum := Finset.sum_insert (f := fun v : Point => 2^v.val) (Finset.notMem_erase i S)
    rwa [hS] at hsum
  rw [hlhs]
  exact Nat.add_lt_add_right (Nat.pow_lt_pow_right (show 1 < (2 : Nat) by decide) hij) _

private theorem badRows_zero {p : List Nat} {c : Nat}
    (h : Maximal (p ++ [c])) (hp : ∀ a ∈ p ++ [c], a < 4096) :
    badRows (sameRows p) c = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [show (0 : Nat).testBit j = false from Nat.zero_testBit _]
  apply Bool.eq_false_iff.mpr
  intro hbits
  rw [badRows, Nat.testBit_and, Nat.testBit_and, Nat.testBit_xor,
    Nat.testBit_shiftRight, Nat.add_comm 1 j] at hbits
  have hparts := (Bool.and_eq_true _ _).mp hbits
  have hflip := hparts.2
  have hparts' := (Bool.and_eq_true _ _).mp hparts.1
  obtain ⟨hj, hpre⟩ := (sameRows_bit p j).mp hparts'.1
  have hc := hparts'.2
  rw [show (2047 : Nat) = 2^11-1 by decide, Nat.testBit_two_pow_sub_one,
    decide_eq_true hj] at hflip
  have hc' : c.testBit (j+1) = false := by cases he : c.testBit (j+1) <;> simp_all
  let x : Point := ⟨j, by omega⟩
  let y : Point := ⟨j+1, by omega⟩
  let e := Equiv.swap x y
  let ord := rowOrder.map e
  have ho : ord.Perm rowOrder := Equiv.Perm.map_finRange_perm e
  have hr (a : Nat) : readMask a ord = move e a := by
    rw [read_as_move ho]
    have heq : rowEquiv ho = e := rowEquiv_of_map e
    change move (rowEquiv ho).symm a = move e a
    rw [heq]
    simp [e]
  have he : p.map (fun a => readMask a ord) = p :=
    (List.map_congr_left (fun a ha => (hr a).trans
      (move_swap_fixed a (hp _ (List.mem_append_left _ ha)) x y (hpre a ha)))).trans (List.map_id _)
  have hb : c < 4096 := hp c (by simp)
  have hlt : c < readMask c ord := by
    rw [hr]
    exact move_swap_increase c hb x y (by change j < j+1; omega) hc hc'
  have hsize : count12 (readMask c ord) = count12 c := (congrArg count12 (hr c)).trans (move_size e hb)
  apply h _ (List.Perm.refl _) ord ho
  simp only [List.map_append, List.map_cons, List.map_nil, he]
  have hlt' : digit c < digit (readMask c ord) := by simp [digit, hsize, hlt]
  exact List.Lex.append_left _ (List.Lex.rel hlt') (p.map digit)


private def computedPool : List Nat :=
  ((List.range 4096).reverse.filter fun a =>
    pop a == 4 && clearBit (a &&& 3968) == 0) ++
  ((List.range 4096).reverse.filter fun a =>
    pop a == 3 && clearBit (a &&& 3968) == 0)

private def pool : List Nat := [
  2160, 2152, 2148, 2146, 2145, 2136, 2132, 2130, 2129, 2124, 2122, 2121, 2118, 2117, 2115, 2104,
  2100, 2098, 2097, 2092, 2090, 2089, 2086, 2085, 2083, 2076, 2074, 2073, 2070, 2069, 2067, 2062,
  2061, 2059, 2055, 1136, 1128, 1124, 1122, 1121, 1112, 1108, 1106, 1105, 1100, 1098, 1097, 1094,
  1093, 1091, 1080, 1076, 1074, 1073, 1068, 1066, 1065, 1062, 1061, 1059, 1052, 1050, 1049, 1046,
  1045, 1043, 1038, 1037, 1035, 1031, 624, 616, 612, 610, 609, 600, 596, 594, 593, 588,
  586, 585, 582, 581, 579, 568, 564, 562, 561, 556, 554, 553, 550, 549, 547, 540,
  538, 537, 534, 533, 531, 526, 525, 523, 519, 368, 360, 356, 354, 353, 344, 340,
  338, 337, 332, 330, 329, 326, 325, 323, 312, 308, 306, 305, 300, 298, 297, 294,
  293, 291, 284, 282, 281, 278, 277, 275, 270, 269, 267, 263, 240, 232, 228, 226,
  225, 216, 212, 210, 209, 204, 202, 201, 198, 197, 195, 184, 180, 178, 177, 172,
  170, 169, 166, 165, 163, 156, 154, 153, 150, 149, 147, 142, 141, 139, 135, 120,
  116, 114, 113, 108, 106, 105, 102, 101, 99, 92, 90, 89, 86, 85, 83, 78,
  77, 75, 71, 60, 58, 57, 54, 53, 51, 46, 45, 43, 39, 30, 29, 27,
  23, 15, 2144, 2128, 2120, 2116, 2114, 2113, 2096, 2088, 2084, 2082, 2081, 2072, 2068, 2066,
  2065, 2060, 2058, 2057, 2054, 2053, 2051, 1120, 1104, 1096, 1092, 1090, 1089, 1072, 1064, 1060,
  1058, 1057, 1048, 1044, 1042, 1041, 1036, 1034, 1033, 1030, 1029, 1027, 608, 592, 584, 580,
  578, 577, 560, 552, 548, 546, 545, 536, 532, 530, 529, 524, 522, 521, 518, 517,
  515, 352, 336, 328, 324, 322, 321, 304, 296, 292, 290, 289, 280, 276, 274, 273,
  268, 266, 265, 262, 261, 259, 224, 208, 200, 196, 194, 193, 176, 168, 164, 162,
  161, 152, 148, 146, 145, 140, 138, 137, 134, 133, 131, 112, 104, 100, 98, 97,
  88, 84, 82, 81, 76, 74, 73, 70, 69, 67, 56, 52, 50, 49, 44, 42,
  41, 38, 37, 35, 28, 26, 25, 22, 21, 19, 14, 13, 11, 7]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem pool_eq : pool = computedPool := by decide +kernel

private def nextBlocks (pre : List Nat) : List Nat :=
  let a := pre.getLastD 3968
  let eq := sameRows pre
  pool.filter fun b =>
    (pop b == 3 || pre.length == 1) &&
    (pop b < pop a || (pop b == pop a && b < a)) &&
    badRows eq b == 0 && pre.all (fun c => clearBit (c &&& b) == 0)

private def eligible (pre : List Nat) : Bool :=
  9 ≤ pre.length && masksUnion pre == 4095 &&
    (pre.length != 11 || pre.all fun a => pop a != 4)

private def scan : Nat → List Nat → Bool
  | 0, pre => !eligible pre || paint pre.tail
  | n+1, pre => (!eligible pre || paint pre.tail) &&
    (nextBlocks pre).all fun b =>
      let p := pre ++ [b]
      smaller p || scan n p

private def roots : Nat → List Nat → List (List Nat)
  | 0, pre => [pre]
  | n+1, pre =>
    (nextBlocks pre).flatMap fun b =>
      let p := pre ++ [b]
      if smaller p then [] else roots n p

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem finite_pop :
    (List.range 4096).all (fun a => pop a == count12 a) = true := by decide +kernel

private theorem pop_eq {a : Nat} (ha : a < 4096) : pop a = count12 a :=
  beq_iff_eq.mp (List.all_eq_true.mp finite_pop a (List.mem_range.mpr ha))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem finite_root : ((List.range 4096).filter
    (fun a => pop a == 5 && badRows 2047 a == 0)) = [3968] := by decide +kernel

private theorem root_mask (a : Nat) (ha : a < 4096) (h5 : count12 a = 5)
    (hs : badRows 2047 a = 0) : a = 3968 := by
  have h : a ∈ (List.range 4096).filter (fun a => pop a == 5 && badRows 2047 a == 0) :=
    List.mem_filter.mpr ⟨List.mem_range.mpr ha, by simp [pop_eq ha, h5, hs]⟩
  simpa [finite_root] using h

private structure Shape (all : List Nat) : Prop where
  bound : ∀ b ∈ all, b < 4096
  size : ∀ b ∈ all, count12 b = 3 ∨ count12 b = 4 ∨ b = 3968
  nodup : all.Nodup
  linear : all.Pairwise fun a b => count12 (a &&& b) ≤ 1
  quad : ∀ a b, a ∈ all → b ∈ all → count12 a = 4 → count12 b = 4 → a = b
  full : masksUnion all = 4095
  lo : 9 ≤ all.length
  hi : all.length ≤ 11
  noQuad : all.length = 11 → ∀ a ∈ all, count12 a ≠ 4

private theorem nextBlocks_mem {pre post : List Nat} {b : Nat}
    (h : Shape (pre ++ b :: post)) (hm : Maximal (pre ++ b :: post))
    (hpre : pre.head? = some 3968) :
    b ∈ nextBlocks pre := by
  have hb : b ∈ pre ++ b :: post := by simp
  have hbb := h.bound b hb
  have hnp : b ∉ pre := by
    intro hp
    have hn := List.nodup_append.mp h.nodup
    exact hn.2.2 b hp b (by simp) rfl
  have hpent : 3968 ∈ pre := List.mem_of_mem_head? hpre
  have hbpent : b ≠ 3968 := fun e => hnp (e.symm ▸ hpent)
  have hsb : count12 b = 3 ∨ count12 b = 4 := (or_assoc.mpr (h.size b hb)).resolve_right hbpent
  have hpair := List.pairwise_append.mp h.linear
  have hcompat (c : Nat) (hc : c ∈ pre) : clearBit (c &&& b) = 0 :=
    beq_iff_eq.mp ((clearBit_zero_iff _).mpr (hpair.2.2 c hc b (by simp)))
  have hpen := hcompat 3968 hpent
  rw [Nat.and_comm] at hpen
  have hpool : b ∈ pool := by
    rw [pool_eq]
    unfold computedPool
    have hb' : b ∈ (List.range 4096).reverse := List.mem_reverse.mpr (List.mem_range.mpr hbb)
    rcases hsb with h3 | h4
    · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hb', by simp [pop_eq hbb, h3, hpen]⟩)
    · exact List.mem_append_left _ (List.mem_filter.mpr ⟨hb', by simp [pop_eq hbb, h4, hpen]⟩)
  have horder := List.pairwise_append.mp (ordered_digits h.bound hm)
  have hlast : pre.getLastD 3968 ∈ pre := by
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast (List.ne_nil_of_mem hpent)]
    simp
  have hs := horder.2.2 _ hlast b (by simp)
  have hlb := h.bound _ (List.mem_append_left _ hlast)
  have hstrict : digit b < digit (pre.getLastD 3968) := by
    apply lt_of_le_of_ne hs
    intro he
    apply hnp
    have he' : b = pre.getLastD 3968 := by unfold digit at he; omega
    exact he'.symm ▸ hlast
  have ho : pop b < pop (pre.getLastD 3968) ∨
      (pop b = pop (pre.getLastD 3968) ∧ b < pre.getLastD 3968) := by
    rw [pop_eq hbb, pop_eq hlb]
    unfold digit at hstrict
    omega
  have hfirst : pop b = 3 ∨ pre.length = 1 := by
    rcases hsb with h3 | h4
    · exact Or.inl ((pop_eq hbb).trans h3)
    · right
      obtain ⟨pre', rfl⟩ := List.head?_eq_some_iff.mp hpre
      suffices pre' = [] by simp [this]
      by_contra hn
      obtain ⟨a, as, rfl⟩ := List.exists_cons_of_ne_nil hn
      have ham : a ∈ (3968 :: a :: as) ++ b :: post := by simp
      have hoa := horder.2.2 a (by simp) b (by simp)
      have hab : a < 4096 := h.bound a ham
      have han : a ≠ 3968 := by
        intro he
        have hn := h.nodup
        simp [he] at hn
      have hsa := (or_assoc.mpr (h.size a ham)).resolve_right han
      have hqa : count12 a = 4 := by unfold digit at hoa; omega
      have he := h.quad a b ham hb hqa h4
      exact hnp (he ▸ List.mem_cons_of_mem _ (by simp))
  have hbad := badRows_zero
    (maximal_prefix (pre ++ [b]) post (by simpa using hm))
    (fun a ha => h.bound a (by
      rcases List.mem_append.mp ha with h | h
      · exact List.mem_append_left _ h
      · simp only [List.mem_singleton] at h
        subst a
        simp))
  unfold nextBlocks
  apply List.mem_filter.mpr
  refine ⟨hpool, ?_⟩
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true]
  exact ⟨⟨⟨hfirst, ho⟩, hbad⟩, hcompat⟩

private theorem eligible_true {cs : List Nat} (h : Shape cs) :
    eligible cs = true := by
  simp only [eligible, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true, bne_iff_ne]
  exact ⟨⟨h.lo, h.full⟩, by
    by_cases he : cs.length = 11
    · exact Or.inr fun a ha => pop_eq (h.bound a ha) ▸ h.noQuad he a ha
    · exact Or.inl he⟩

private theorem scan_sound {pre tail : List Nat} (h : Shape (pre ++ tail))
    (hm : Maximal (pre ++ tail)) (hp : pre.head? = some 3968)
    {n : Nat} (hn : tail.length ≤ n) (hs : scan n pre = true) :
    paint (pre ++ tail).tail = true := by
  induction tail generalizing pre n with
  | nil =>
    simp only [List.append_nil] at *
    have he := eligible_true h
    cases n <;> simp_all [scan]
  | cons b tail ih =>
    cases n with
    | zero => simp at hn
    | succ n =>
      have hb := nextBlocks_mem h hm hp
      have hs' := (List.all_eq_true.mp ((Bool.and_eq_true _ _).mp hs).2) b hb
      have hmax : Maximal ((pre ++ [b]) ++ tail) := by simpa using hm
      have hlocal := maximal_prefix (pre ++ [b]) tail hmax
      have hscan : scan n (pre ++ [b]) = true := by
        simpa only [smaller_false hlocal, Bool.false_or] using hs'
      rw [show pre ++ b :: tail = (pre ++ [b]) ++ tail by simp]
      apply ih (pre := pre ++ [b]) (n := n) (by simpa using h) hmax
      · cases pre <;> simp_all
      · simpa using hn
      · exact hscan

private theorem scan_via_roots {pre tail : List Nat} (h : Shape (pre ++ tail))
    (hm : Maximal (pre ++ tail)) (hp : pre.head? = some 3968)
    {m n : Nat} (hmn : m ≤ tail.length) (hn : tail.length ≤ m + n)
    (hs : (roots m pre).all (scan n) = true) : paint (pre ++ tail).tail = true := by
  induction m generalizing pre tail with
  | zero =>
    exact scan_sound h hm hp (by simpa using hn) (by simpa [roots] using hs)
  | succ m ih =>
    cases tail with
    | nil => simp at hmn
    | cons b tail =>
      have hb := nextBlocks_mem h hm hp
      have hmax : Maximal ((pre ++ [b]) ++ tail) := by simpa using hm
      have hlocal := maximal_prefix (pre ++ [b]) tail hmax
      have hscan : (roots m (pre ++ [b])).all (scan n) = true := by
        have ht := List.all_eq_true.mp hs
        apply List.all_eq_true.mpr
        intro r hr
        apply ht
        apply List.mem_flatMap.mpr
        exact ⟨b, hb, by simpa [smaller_false hlocal] using hr⟩
      rw [show pre ++ b :: tail = (pre ++ [b]) ++ tail by simp]
      apply ih (pre := pre ++ [b]) (tail := tail) (by simpa using h) hmax
      · cases pre <;> simp_all
      · simpa using hmn
      · simp only [List.length_cons] at hn; omega
      · exact hscan


private def frame : Block := decode12 3968

private theorem frame_card : frame.card = 5 := by decide

private theorem frame_mem (i : Point) : i ∈ frame ↔ 7 ≤ i.val := by decide +revert

private theorem frame_mask : encode12 frame = 3968 :=
  encode12_decode12 (by decide)

private theorem masks_of_outside_pair {i j : Point} (hi : i ∉ frame)
    (hj : j ∉ frame) (hij : i < j) :
    encode12 ({i,j} : Block) ∈ pairs7 := by
  have hi' : i.val < 7 := by have := (frame_mem i).not.mp hi; omega
  have hj' : j.val < 7 := by have := (frame_mem j).not.mp hj; omega
  unfold pairs7
  rw [encode12_pair _ _ (ne_of_lt hij)]
  exact List.mem_flatMap.mpr ⟨i.val, List.mem_range.mpr hi', List.mem_map.mpr
    ⟨j.val, List.mem_filter.mpr ⟨List.mem_range.mpr hj', decide_eq_true hij⟩, by
      simp [Nat.shiftLeft_eq]⟩⟩

private theorem frame_points (p : Point) : p ∈ frame →
    2 ^ p.val ∈ ([128, 256, 512, 1024, 2048] : List Nat) := by decide +revert

private theorem cross_pair_spec (p : Point) (ab : Nat × Nat) :
    p ∈ frame → ab ∈ coverPairs (2 ^ p.val) →
    ∃ q r : Point, q ∉ frame ∧ r ∉ frame ∧ q ≠ r ∧
      ab.1 = encode12 ({p,q} : Block) ∧ ab.2 = encode12 ({p,r} : Block) := by
  intro hp hab
  obtain ⟨i, hi, hab⟩ := List.mem_flatMap.mp hab
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hab
  have hi' := List.mem_range.mp hi
  have hj' := List.mem_range.mp (List.mem_of_mem_drop hj)
  have hlt : i < j := by
    have ht : (List.range 7).drop (i+1) = List.range' (i+1) (7-(i+1)) := by
      rw [List.range_eq_range', List.drop_range']; simp
    rw [ht, List.mem_range'] at hj
    omega
  let q : Point := ⟨i, by omega⟩
  let r : Point := ⟨j, by omega⟩
  have hq : q ∉ frame := by rw [frame_mem]; change ¬ 7 ≤ i; omega
  have hr : r ∉ frame := by rw [frame_mem]; change ¬ 7 ≤ j; omega
  have hpq : p ≠ q := fun he => hq (he ▸ hp)
  have hpr : p ≠ r := fun he => hr (he ▸ hp)
  refine ⟨q, r, hq, hr, fun he => ?_, ?_, ?_⟩
  · have := congrArg Fin.val he
    change i = j at this
    omega
  · rw [encode12_pair _ _ hpq]; simp [q, Nat.shiftLeft_eq]
  · rw [encode12_pair _ _ hpr]; simp [r, Nat.shiftLeft_eq]

private theorem frame_residual {L T : Space} {p q r : Point}
    (hq : q ∉ frame) (hr : r ∉ frame) (hne : q ≠ r)
    (hq' : ({p,q} : Block) ∉ L \ T) (hr' : ({p,r} : Block) ∉ L \ T) :
    ((univ : Block).filter fun v =>
      p ∈ frame ∧ v ∉ frame ∧ ({p,v} : Block) ∈ L \ T).card ≤ 5 := by
  have hsub : ({q,r} : Block) ⊆ univ \ frame := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp_all
  have hcard : (((univ : Block) \ frame) \ {q,r}).card = 5 := by
    rw [card_sdiff_of_subset hsub, card_sdiff_of_subset (subset_univ _),
      card_fin, frame_card, card_pair hne]
  rw [← hcard]
  apply card_le_card
  intro x hx
  obtain ⟨_, _, hxF, hxL⟩ := mem_filter.mp hx
  refine mem_sdiff.mpr ⟨by simpa using hxF, ?_⟩
  simp only [mem_insert, mem_singleton]
  rintro (rfl | rfl)
  · exact hq' hxL
  · exact hr' hxL

private theorem certify_normalized {L : Space} {cs : List Nat}
    (hf : frame ∈ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hlarge : ∀ a : Block, encode12 a ∈ cs ↔ a ∈ L ∧ 3 ≤ a.card ∧ a ≠ frame)
    (hbound : ∀ b ∈ cs, b < 4096)
    (hpaint : PaintCertificate cs) : PentadCertificate L frame := by
  obtain ⟨gs, ⟨c,hc⟩, hreq, hex⟩ := hpaint
  let T := L.filter fun a => encode12 a ∈ gs.flatten
  have hPT : frame ∈ T :=
    mem_filter.mpr ⟨hf, hreq _ (by simp [required, frame_mask])⟩
  have hbig (a : Block) (ha : a ∈ L) (hs : 3 ≤ a.card) : a ∈ T := by
    by_cases he : a = frame
    · exact he.symm ▸ hPT
    · exact mem_filter.mpr ⟨ha, hreq _ (by
        have hm := (hlarge a).mpr ⟨ha,hs,he⟩
        simp [required, hm])⟩
  refine ⟨T, hPT, ?_, ?_, ?_⟩
  · intro a ha hsd
    by_cases hs : 3 ≤ a.card
    · exact hbig a ha hs
    have he : a.card = 2 := by have := hsize a ha; omega
    have hsub : a \ frame ⊆ a := sdiff_subset
    have hsame := eq_of_subset_of_card_le hsub (by omega)
    obtain ⟨i,j,hij,hijm⟩ := (pair12_mask_iff a).mp he
    have hap : a = {i,j} := encode12_injective
      (hijm.trans (encode12_pair i j (ne_of_lt hij)).symm)
    have hi : i ∈ a \ frame := hsame.symm ▸ (hap.symm ▸ mem_insert_self _ _)
    have hj : j ∈ a \ frame := hsame.symm ▸ (hap.symm ▸ by simp)
    have hp : encode12 a ∈ pairs7 := by
      rw [hap]
      exact masks_of_outside_pair (mem_sdiff.mp hi).2 (mem_sdiff.mp hj).2 hij
    refine mem_filter.mpr ⟨ha, hreq _ (List.mem_cons_of_mem _
      (List.mem_append_right _ (List.mem_filter.mpr ⟨hp, ?_⟩)))⟩
    apply List.all_eq_true.mpr
    intro b hb
    apply bne_iff_ne.mpr
    intro hmeet
    have hb' : encode12 (decode12 b) = b := encode12_decode12 (hbound b hb)
    have hs' := (hlarge (decode12 b)).mp (by simpa only [hb'] using hb)
    have hsub' : a ⊆ decode12 b := by
      apply (Finset.inter_eq_left.mp)
      apply encode12_injective
      rw [encode12_inter, hb', hmeet]
    have heq := two_points_force_same hlin ha hs'.1 (ne_of_lt hij)
      (mem_sdiff.mp hi).1 (mem_sdiff.mp hj).1 (hsub' (mem_sdiff.mp hi).1)
      (hsub' (mem_sdiff.mp hj).1)
    rw [← heq, he] at hs'
    omega
  · intro p
    by_cases hp : p ∈ frame
    · by_cases hm : 2 ^ p.val ∈ missing cs
      · obtain ⟨ab, hab, ha, hb⟩ := hex _ hm
        obtain ⟨q,r,hq,hr,hqr,heq,her⟩ := cross_pair_spec p ab hp hab
        exact frame_residual hq hr hqr
          (fun h => (mem_sdiff.mp h).2 (mem_filter.mpr ⟨(mem_sdiff.mp h).1, heq ▸ ha⟩))
          (fun h => (mem_sdiff.mp h).2 (mem_filter.mpr ⟨(mem_sdiff.mp h).1, her ▸ hb⟩))
      · have hbit : (masksUnion cs).testBit p.val = true := by
          have hn : (2 ^ p.val) &&& masksUnion cs ≠ 0 := fun he => hm
            (List.mem_filter.mpr ⟨frame_points p hp, beq_iff_eq.mpr he⟩)
          cases hh : (masksUnion cs).testBit p.val
          · exfalso
            apply hn
            apply Nat.eq_of_testBit_eq
            intro j
            rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
            by_cases he : p.val = j
            · subst j; simp [hh]
            · simp [he]
          · rfl
        obtain ⟨b, hb, hbp⟩ := (masksUnion_bit cs p.val).mp hbit
        let a := decode12 b
        have haenc : encode12 a = b := encode12_decode12 (hbound b hb)
        obtain ⟨ha, ha3, hne⟩ := (hlarge a).mp (by simpa only [haenc] using hb)
        have hpa : p ∈ a := by simp [a, decode12, hbp]
        have hout := outside_of_large hlin hf ha hne ha3
        obtain ⟨q,hq,r,hr,hqr⟩ := one_lt_card.mp hout
        obtain ⟨hqa,hqf⟩ := mem_sdiff.mp hq
        obtain ⟨hra,hrf⟩ := mem_sdiff.mp hr
        have excl (q : Point) (hqf : q ∉ frame) (hqa : q ∈ a) :
            ({p,q} : Block) ∉ L \ T := by
          intro hn
          have he := two_points_force_same hlin (mem_sdiff.mp hn).1 ha
            (fun he : p = q => hqf (he ▸ hp)) (by simp) (by simp) hpa hqa
          exact (mem_sdiff.mp hn).2 (he.symm ▸ hbig a ha ha3)
        exact frame_residual hqf hrf hqr (excl q hqf hqa) (excl r hrf hra)
    · simp [hp]
  · refine ⟨fun A => c (encode12 A.val), ?_⟩
    intro A B hne hmeet
    exact hc _ (mem_filter.mp A.property).2 _ (mem_filter.mp B.property).2
      (fun he => hne (Subtype.ext (encode12_injective he)))
      ((inter12_nonzero_iff _ _).mpr hmeet)

private def transport (e : Point ≃ Point) (L : Space) : Space :=
  L.image (fun a => a.map e.toEmbedding)

private theorem mem_transport (e : Point ≃ Point) (L : Space) (a : Block) :
    a ∈ transport e L ↔ a.map e.symm.toEmbedding ∈ L := by
  have hi (x : Block) : (x.map e.toEmbedding).map e.symm.toEmbedding = x := by
    ext i
    simp [Finset.mem_map_equiv]
  have hj (x : Block) : (x.map e.symm.toEmbedding).map e.toEmbedding = x := by
    ext i
    simp [Finset.mem_map_equiv]
  constructor
  · intro h
    obtain ⟨b,hb,rfl⟩ := mem_image.mp h
    rwa [hi]
  · intro h
    exact mem_image.mpr ⟨_, h, hj _⟩

private theorem pullback_color {L : Space} {e : Point ≃ Point} {k : Nat}
    (h : Colorable (transport e L) k) : Colorable L k := by
  obtain ⟨c,hc⟩ := h
  let f (a : L) : transport e L :=
    ⟨a.val.map e.toEmbedding, mem_image.mpr ⟨a.val,a.property,rfl⟩⟩
  refine ⟨c ∘ f, ?_⟩
  intro a b hab hm
  apply hc (f a) (f b)
  · intro he
    exact hab (Subtype.ext (Finset.map_injective _ (congrArg Subtype.val he)))
  · obtain ⟨i,hi⟩ := hm
    exact ⟨e i, mem_inter.mpr ⟨mem_map.mpr ⟨i,(mem_inter.mp hi).1,rfl⟩,
      mem_map.mpr ⟨i,(mem_inter.mp hi).2,rfl⟩⟩⟩

private theorem transport_size {L : Space} (e : Point ≃ Point)
    (hsize : ∀ a ∈ L, 2 ≤ a.card) :
    ∀ a ∈ transport e L, 2 ≤ a.card := by
  intro a ha
  obtain ⟨b, hb, rfl⟩ := mem_image.mp ha
  simpa using hsize b hb

private theorem transport_linear {L : Space} (e : Point ≃ Point)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) :
    ∀ a ∈ transport e L, ∀ b ∈ transport e L, a ≠ b → (a ∩ b).card ≤ 1 := by
  intro a ha b hb hne
  obtain ⟨u, hu, rfl⟩ := mem_image.mp ha
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hb
  rw [← Finset.map_inter, card_map]
  exact hlin u hu v hv (fun he => hne (he ▸ rfl))

private theorem normalized_figures {L : Space}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hmax : ∀ a ∈ L, a.card ≤ 5)
    (h5 : (L.filter fun a => a.card = 5).card = 1)
    (h4 : (L.filter fun a => a.card = 4).card ≤ 1)
    (h411 : (L.filter fun a => 3 ≤ a.card).card = 11 →
      (L.filter fun a => a.card = 4).card = 0)
    (hlo : 9 ≤ (L.filter fun a => 3 ≤ a.card).card)
    (hhi : (L.filter fun a => 3 ≤ a.card).card ≤ 11)
    (hfull : ((L.filter fun a => 3 ≤ a.card).biUnion id).card = 12) :
    ∃ e : Point ≃ Point, ∃ cs : List Nat, Shape (3968 :: cs) ∧ Maximal (3968 :: cs) ∧
      frame ∈ transport e L ∧
      ∀ a : Block, encode12 a ∈ cs ↔ a ∈ transport e L ∧ 3 ≤ a.card ∧ a ≠ frame := by
  let G := L.filter fun a => 3 ≤ a.card
  let xs := (G.image encode12).sort (· ≤ ·)
  have hxs (a : Nat) : a ∈ xs ↔ ∃ b ∈ G, encode12 b = a := by
    simp [xs]
  have hxb : ∀ a ∈ xs, a < 4096 := by
    intro a ha
    obtain ⟨b, _, rfl⟩ := (hxs a).mp ha
    exact encode12_lt _
  have hlen : xs.length = G.card := by simp [xs, card_image_of_injective _ encode12_injective]
  obtain ⟨all, p, hp, e, he, hm⟩ := exists_maximal_list xs hxb
  have hh (a : Nat) : a ∈ all ↔ ∃ b ∈ G, encode12 (b.map e.toEmbedding) = a := by
    rw [he, List.mem_map]
    constructor
    · rintro ⟨m, hmp, rfl⟩
      obtain ⟨b, hb, rfl⟩ := (hxs m).mp (hp.mem_iff.mp hmp)
      exact ⟨b,hb,by simp [move, decode12_encode12]⟩
    · rintro ⟨b, hb, rfl⟩
      exact ⟨encode12 b, hp.mem_iff.mpr ((hxs _).mpr ⟨b,hb,rfl⟩), by
        simp [move, decode12_encode12]⟩
  have hmem (a : Block) : encode12 a ∈ all ↔ a ∈ transport e L ∧ 3 ≤ a.card := by
    rw [hh]
    constructor
    · rintro ⟨b,hb,heq⟩
      have hba : b.map e.toEmbedding = a := encode12_injective heq
      subst a
      exact ⟨mem_image.mpr ⟨b,(mem_filter.mp hb).1,rfl⟩,
        by simpa using (mem_filter.mp hb).2⟩
    · rintro ⟨ha,hs⟩
      obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
      exact ⟨b, mem_filter.mpr ⟨hb,by simpa using hs⟩, rfl⟩
  have hbnd (a : Nat) (ha : a ∈ all) : a < 4096 := by
    obtain ⟨b,_,rfl⟩ := (hh a).mp ha
    exact encode12_lt _
  have han : all.Nodup := by
    rw [he]
    apply List.Nodup.map_on
    · intro a ha b hb eq
      have hh' := congrArg (move e.symm) eq
      have hi (m : Nat) (hm' : m ∈ p) : move e.symm (move e m) = m := by
        rw [move_comp, Equiv.self_trans_symm, move]
        simpa using encode12_decode12 (hxb m (hp.mem_iff.mp hm'))
      exact (hi a ha).symm.trans (hh'.trans (hi b hb))
    · exact hp.nodup_iff.mpr (Finset.sort_nodup _ _)
  have halen : all.length = G.card := by simp [he, hp.length_eq, hlen]
  have hlim : ∀ a ∈ all, count12 a ≤ 5 := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := (hh a).mp ha
    simpa [count12_encode12] using hmax b (mem_filter.mp hb).1
  obtain ⟨P,hP⟩ := card_eq_one.mp h5
  have hp5 := mem_filter.mp (show P ∈ L.filter (fun a => a.card = 5) by simp [hP])
  have hPall := (hh _).mpr ⟨P,mem_filter.mpr ⟨hp5.1,by omega⟩,rfl⟩
  cases hc : all with
  | nil => simp [hc] at hPall
  | cons a cs =>
    have ham : a ∈ all := by simp [hc]
    have hca : count12 a = 5 := by
      have H := ordered_digits hbnd hm
      rw [hc] at H hPall
      rcases List.mem_cons.mp hPall with heq | hs
      · rw [← heq, count12_encode12, card_map, hp5.2]
      · have hlt := (List.pairwise_cons.mp H).1 _ hs
        have hb := hbnd a ham
        rw [digit, digit, count12_encode12, card_map, hp5.2] at hlt
        have := hlim a ham
        omega
    have ha3968 : a = 3968 := by
      apply root_mask a (hbnd a ham) hca
      have hmax' : Maximal ([a] ++ cs) := by rw [hc] at hm; exact hm
      exact badRows_zero (p := []) (maximal_prefix [a] cs hmax') (fun v hv => by
        simp only [List.nil_append, List.mem_singleton] at hv
        exact hv.symm ▸ hbnd a ham)
    subst a
    have hfm : frame ∈ transport e L :=
      ((hmem frame).mp (by simp [hc, frame_mask])).1
    refine ⟨e, cs, ?_, hc ▸ hm, hfm, ?_⟩
    · rw [← hc]
      refine ⟨hbnd, ?_, han, ?_, ?_, ?_, halen.symm ▸ hlo, halen.symm ▸ hhi, ?_⟩
      · intro a ha
        obtain ⟨b,hb,rfl⟩ := (hh a).mp ha
        simp only [count12_encode12, card_map]
        have hbi := mem_filter.mp hb
        have hbi' := hmax b hbi.1
        by_cases h5b : b.card = 5
        · right; right
          have hP' : b = P := by
            have h : b ∈ L.filter (fun a => a.card = 5) := mem_filter.mpr ⟨hbi.1,h5b⟩
            simpa [hP] using h
          have hb' : encode12 (P.map e.toEmbedding) = 3968 := by
            obtain ⟨v,hv,heq⟩ := (hh _).mp (show 3968 ∈ all by simp [hc])
            have hcard : v.card = 5 := by
              have h := congrArg count12 heq
              simpa [count12_encode12] using h.trans (by decide : count12 3968 = 5)
            have hv' : v = P := by
              have h : v ∈ L.filter (fun a => a.card = 5) :=
                mem_filter.mpr ⟨(mem_filter.mp hv).1,hcard⟩
              simpa [hP] using h
            rwa [hv'] at heq
          simpa [hP'] using hb'
        · omega
      · apply List.Pairwise.imp_of_mem ?_ han
        intro a b ha hb hab
        obtain ⟨u,hu,rfl⟩ := (hh a).mp ha
        obtain ⟨v,hv,rfl⟩ := (hh b).mp hb
        rw [← encode12_inter, count12_encode12, ← Finset.map_inter, card_map]
        exact hlin u (mem_filter.mp hu).1 v (mem_filter.mp hv).1
          (fun he => hab (he ▸ rfl))
      · intro a b ha hb ha4 hb4
        obtain ⟨u,hu,rfl⟩ := (hh a).mp ha
        obtain ⟨v,hv,rfl⟩ := (hh b).mp hb
        simp only [count12_encode12, card_map] at ha4 hb4
        have hu' : u ∈ L.filter (fun a => a.card = 4) :=
          mem_filter.mpr ⟨(mem_filter.mp hu).1,ha4⟩
        have hv' : v ∈ L.filter (fun a => a.card = 4) :=
          mem_filter.mpr ⟨(mem_filter.mp hv).1,hb4⟩
        have hh := card_le_one.mp h4 u hu' v hv'
        rw [hh]
      · apply masksUnion_full hbnd
        intro i
        have heq : G.biUnion id = univ := eq_univ_of_card _ (by simpa using hfull)
        have him : e.symm i ∈ G.biUnion id := by simp [heq]
        obtain ⟨b,hb,hbi⟩ := mem_biUnion.mp him
        refine ⟨_, (hh _).mpr ⟨b,hb,rfl⟩, ?_⟩
        rw [decode12_encode12]
        exact mem_map.mpr ⟨e.symm i,hbi,e.apply_symm_apply i⟩
      · intro hl a ha h4a
        obtain ⟨b,hb,rfl⟩ := (hh a).mp ha
        have hb' : b ∈ L.filter (fun a => a.card = 4) :=
          mem_filter.mpr ⟨(mem_filter.mp hb).1, by simpa [count12_encode12] using h4a⟩
        have hz := h411 (halen.symm.trans hl)
        exact (card_pos.mpr ⟨b,hb'⟩).ne' hz
    · intro a
      rw [show encode12 a ∈ cs ↔ encode12 a ∈ all ∧ a ≠ frame by
        have hn : 3968 ∉ cs := (List.nodup_cons.mp (hc ▸ han)).1
        rw [hc, List.mem_cons]
        constructor
        · intro h
          refine ⟨Or.inr h, fun heq => hn ?_⟩
          simpa [heq, frame_mask] using h
        · rintro ⟨h,hl⟩
          exact h.resolve_left (fun e => hl (encode12_injective (e.trans frame_mask.symm)))]
      rw [hmem]
      tauto

private theorem from_certificate
    (hcheck : ∀ cs : List Nat, Shape (3968 :: cs) → Maximal (3968 :: cs) →
      PaintCertificate cs) :
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1.H2 := by
  intro L M hsize hlin _ hmax _ _ hlo _ hfull hbudget _ ⟨h5,hhi⟩ hcore
  obtain ⟨h4,h411⟩ := pentad_budget hlo h5 hbudget
  obtain ⟨e,cs,hs,hm,hf,ha⟩ := normalized_figures hlin hmax h5 h4 h411 hlo hhi hfull
  have hsz := transport_size e hsize
  have hli := transport_linear e hlin
  have hcert := certify_normalized hf hsz hli ha (fun a ha => hs.bound a (by simp [ha]))
    (hcheck cs hs hm)
  exact restrict hcore.1 (pullback_color (finish_certificate hsz hli hf frame_card hcert))


set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem roots_exact :
    roots 1 [3968] = [[3968, 2160], [3968, 120], [3968, 2144], [3968, 112]] := by
  decide +kernel

/-- A fixed first block determines one finite family of normalized configurations. -/
private def Branch (b : Nat) : Prop :=
  ∀ tail : List Nat, Shape ([3968, b] ++ tail) → Maximal ([3968, b] ++ tail) →
    PaintCertificate (b :: tail)

/-- A kernel computation can discharge an entire branch at once. -/
theorem branch_of_scan {b : Nat} (h : scan 9 [3968,b] = true) : Branch b := by
  intro tail hs hm
  have hlen : tail.length ≤ 9 := by
    have := hs.hi
    simp only [List.cons_append, List.nil_append, List.length_cons] at this
    omega
  exact paint_sound (scan_sound hs hm rfl hlen h)

private theorem first_block {b : Nat} {tail : List Nat}
    (hs : Shape (3968 :: b :: tail)) (hm : Maximal (3968 :: b :: tail)) :
    b = 2160 ∨ b = 120 ∨ b = 2144 ∨ b = 112 := by
  have hb : b ∈ nextBlocks [3968] := nextBlocks_mem (pre := [3968]) hs hm rfl
  have hmax : Maximal [3968, b] := maximal_prefix _ tail hm
  have hr : [3968, b] ∈ roots 1 [3968] := by
    unfold roots
    apply List.mem_flatMap.mpr
    exact ⟨b, hb, by simp [smaller_false hmax, roots]⟩
  rw [roots_exact] at hr
  simpa using hr

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem outside_branch : Branch 112 := by
  apply branch_of_scan
  decide +kernel

end E19OnePentadCore

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1

open E19OnePentadCore

/-- The normalized quad meets the pentad. -/
def H1 : Prop := Branch 2160

/-- The normalized quad is disjoint from the pentad. -/
def H2 : Prop := Branch 120

/-- There is no quad, and the first normalized triple meets the pentad. -/
def H3 : Prop := Branch 2144

theorem main : H1 → H2 → H3 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1.H2 := by
  intro h1 h2 h3
  apply from_certificate
  intro cs hs hm
  cases cs with
  | nil => have := hs.lo; simp at this
  | cons b tail =>
    rcases first_block hs hm with rfl | rfl | rfl | rfl
    · exact h1 tail hs hm
    · exact h2 tail hs hm
    · exact h3 tail hs hm
    · exact outside_branch tail hs hm

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1
