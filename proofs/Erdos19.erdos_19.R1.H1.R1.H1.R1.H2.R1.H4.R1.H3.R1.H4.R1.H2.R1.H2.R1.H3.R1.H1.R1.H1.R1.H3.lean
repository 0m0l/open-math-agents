import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1

/-! Finite coverage for normalized prefixes with no outside triples.
A rejected child carries an explicit point order and block order that
increase the prefix. An eligible child carries an explicit coloring. -/

namespace E19InsideH1_3

open private Shape Shape.lo Shape.hi Shape.bound Shape.size Shape.nodup Shape.linear
  Maximal PaintCertificate nextBlocks nextBlocks_mem eligible eligible_true smaller smaller_false
  maximal_prefix clearBit clearBit_zero_iff count12 pop pop_eq ordered_digits digit
  required missing Group verifies paint_of_verifies sameRows badRows readMask rowOrder better
  from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1

open private outsideCount from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1

private def base : List Nat := [3968,2144]

private def allowed : List Nat :=
  ((List.range 2144).reverse).filter fun a =>
    128 ≤ a && pop a == 3 && base.all (fun b => clearBit (b &&& a) == 0)

private def smallPool : List Nat := [2072, 2068, 2066, 2065, 2060, 2058, 2057, 2054, 2053, 2051, 1104, 1096, 1092, 1090, 1089, 1072, 1064, 1060, 1058, 1057, 1048, 1044, 1042, 1041, 1036, 1034, 1033, 1030, 1029, 1027, 592, 584, 580, 578, 577, 560, 552, 548, 546, 545, 536, 532, 530, 529, 524, 522, 521, 518, 517, 515, 336, 328, 324, 322, 321, 304, 296, 292, 290, 289, 280, 276, 274, 273, 268, 266, 265, 262, 261, 259, 208, 200, 196, 194, 193, 176, 168, 164, 162, 161, 152, 148, 146, 145, 140, 138, 137, 134, 133, 131]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem smallPool_eq : smallPool = allowed := by decide +kernel

private def candidates (pre : List Nat) : List Nat :=
  smallPool.filter fun a =>
    a < pre.getLastD 3968 && badRows (sameRows pre) a == 0 &&
      pre.all (fun b => clearBit (b &&& a) == 0)

private def readFast (a : Nat) : List (Fin 12) → Nat
  | [] => 0
  | i :: is => a / 2 ^ i.val % 2 + 2 * readFast a is

private theorem readFast_eq (a : Nat) (ord : List (Fin 12)) :
    readFast a ord = readMask a ord := by
  induction ord with
  | nil => rfl
  | cons i is ih =>
    rw [readFast, readMask, ih, Nat.testBit_eq_decide_div_mod_eq]
    have h : a / 2^i.val % 2 < 2 := Nat.mod_lt _ (by decide)
    have hcases : a / 2^i.val % 2 = 0 ∨ a / 2^i.val % 2 = 1 := by omega
    rcases hcases with h | h <;> simp [h, Nat.bit, Nat.add_comm]

private def nybbles : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, w => w % 16 :: nybbles n (w / 16)

private def reject (pre : List Nat) (code : Nat) : Bool :=
  let ord := (nybbles 12 code).map (Fin.ofNat 12)
  let alt := (nybbles pre.length (code / 2^48)).map fun i => pre[i]?.getD 0
  alt.isPerm pre && ord.isPerm rowOrder &&
    (pre.map digit).lex ((alt.map (fun a => readFast a ord)).map digit)

private theorem reject_false {pre : List Nat} (hm : Maximal pre) (code : Nat) :
    reject pre code = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  simp only [reject, Bool.and_eq_true, List.isPerm_iff, List.lex_eq_true_iff_lex,
    decide_eq_true_eq, readFast_eq] at h
  exact hm _ h.1.1 _ h.1.2 h.2

private def addColor (gs : List Group) (a c : Nat) : List Group :=
  gs.modify c fun (u,g) => (u, a :: g)

private def assign : List Nat → Nat → List Group → List Group
  | [], _, gs => gs
  | a :: as, w, gs => assign as (w / 8) (addColor gs a (w % 8))

private def extras : Nat → Nat → List Group → List Group
  | 0, _, gs => gs
  | n+1, w, gs =>
    extras n (w / 32768) (addColor gs (w % 4096) (w / 4096 % 8))

private def checkColor (cs : List Nat) (w : Nat) : Bool :=
  let rs := required cs
  let ps := missing cs
  let gs := assign rs w (List.replicate 7 (0,[]))
  verifies rs ps (extras (2 * ps.length) (w / 2 ^ (3 * rs.length)) gs)

private theorem checkColor_sound {cs : List Nat} {w : Nat} (h : checkColor cs w = true) :
    PaintCertificate cs := paint_of_verifies h

private def here (pre : List Nat) (w : Nat) : Option Nat :=
  if eligible pre then
    let cs := pre.tail
    let radix := 2 ^ (3 * (required cs).length + 30 * (missing cs).length)
    if checkColor cs (w % radix) then some (w / radix) else none
  else some w

private def rejectRadix (p : List Nat) : Nat := 2 ^ (48 + 4 * p.length)

private def visit : Nat → List Nat → Nat → Option Nat
  | n, pre, w =>
    (here pre w).bind fun rest =>
      match n with
      | 0 => some rest
      | fuel+1 =>
        (candidates pre).foldlM (fun input b =>
          let p := pre ++ [b]
          if input % 2 == 0 then visit fuel p (input / 2)
          else if reject p (input / 2 % rejectRadix p) then
            some (input / 2 / rejectRadix p)
          else none) rest

private theorem foldlM_step {α σ : Type} {step : σ → α → Option σ}
    {as : List α} {a : α} {init out : σ}
    (h : as.foldlM step init = some out) (ha : a ∈ as) :
    ∃ x y, step x a = some y := by
  induction as generalizing init with
  | nil => simp at ha
  | cons b bs ih =>
    simp only [List.foldlM_cons] at h
    cases he : step init b with
    | none => simp [he] at h
    | some x =>
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨init, x, he⟩
      · exact ih (by simpa [he] using h) ha

private theorem candidate_mem {pre tail : List Nat} {b : Nat}
    (hs : Shape (pre ++ b :: tail)) (hm : Maximal (pre ++ b :: tail))
    (hp : pre.head? = some 3968) (hbase : base ⊆ pre)
    (hb : 128 ≤ b ∧ b < 2144 ∧ pop b = 3)
    (hlast : pop (pre.getLastD 3968) = 3) : b ∈ candidates pre := by
  have hn := nextBlocks_mem hs hm hp
  unfold nextBlocks at hn
  have h := (List.mem_filter.mp hn).2
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
    hb.2.2, hlast, lt_self_iff_false, false_or, true_and] at h
  apply List.mem_filter.mpr
  have hmem : b ∈ smallPool := by
    rw [smallPool_eq]
    apply List.mem_filter.mpr
    refine ⟨List.mem_reverse.mpr (List.mem_range.mpr hb.2.1), ?_⟩
    simp [hb.1, hb.2.2]
    exact fun a ha => beq_iff_eq.mp (List.all_eq_true.mp h.2 a (hbase ha))
  refine ⟨hmem, ?_⟩
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true]
  exact ⟨⟨h.1.1.2, h.1.2⟩, fun a ha => beq_iff_eq.mp (List.all_eq_true.mp h.2 a ha)⟩

private theorem here_sound {pre : List Nat} {w : Nat} (hs : Shape pre)
    (hh : here pre w ≠ none) : PaintCertificate pre.tail := by
  unfold here at hh
  rw [if_pos (eligible_true hs)] at hh
  dsimp only at hh
  split at hh
  · exact checkColor_sound (by assumption)
  · exact False.elim (hh rfl)

private theorem visit_sound {pre tail : List Nat} {n w out : Nat}
    (hs : Shape (pre ++ tail)) (hm : Maximal (pre ++ tail))
    (hp : pre.head? = some 3968) (hbase : base ⊆ pre)
    (ht : ∀ b ∈ tail, 128 ≤ b ∧ b < 2144 ∧ pop b = 3)
    (hlast : pop (pre.getLastD 3968) = 3)
    (hlen : tail.length ≤ n) (hv : visit n pre w = some out) :
    PaintCertificate (pre ++ tail).tail := by
  induction n generalizing pre tail w out with
  | zero =>
    have he : tail = [] := List.length_eq_zero_iff.mp (by omega)
    subst tail
    simp only [List.append_nil] at hs ⊢
    rw [visit] at hv
    exact here_sound (w := w) hs (fun he => by simp [he] at hv)
  | succ n ih =>
    cases tail with
    | nil =>
      simp only [List.append_nil] at hs ⊢
      rw [visit] at hv
      exact here_sound (w := w) hs (fun he => by simp [he] at hv)
    | cons b bs =>
      have hb := candidate_mem hs hm hp hbase (ht b (by simp)) hlast
      have hs' : Shape ((pre ++ [b]) ++ bs) := by simpa using hs
      have hm' : Maximal ((pre ++ [b]) ++ bs) := by simpa using hm
      rw [visit] at hv
      rcases he : here pre w with _ | rest
      · simp [he] at hv
      simp only [he, Option.bind_some] at hv
      obtain ⟨x,y,hxy⟩ := foldlM_step hv hb
      have hno := reject_false (maximal_prefix _ _ hm') (x / 2 % rejectRadix (pre ++ [b]))
      have hv' : visit n (pre ++ [b]) (x / 2) = some y := by
        by_cases hx : x % 2 = 0
        · simpa [hx] using hxy
        · simp [hx, hno] at hxy
      rw [show pre ++ b :: bs = (pre ++ [b]) ++ bs by simp]
      apply ih hs' hm' ?_ ?_ (fun a ha => ht a (by simp [ha])) ?_ (by simpa using hlen) hv'
      · obtain ⟨ps, rfl⟩ := List.head?_eq_some_iff.mp hp
        rfl
      · exact fun a ha => List.mem_append_left _ (hbase ha)
      · simpa using (ht b (by simp)).2.2

private def acceptChild (pre : List Nat) (s : Nat × List Nat) (b : Nat) :
    Option (Nat × List Nat) :=
  let p := pre ++ [b]
  if s.1 % 2 == 0 then some (s.1 / 2, b :: s.2)
  else if reject p (s.1 / 2 % rejectRadix p) then some (s.1 / 2 / rejectRadix p, s.2)
  else none

private def frontier (pre : List Nat) (w : Nat) : Option (Nat × List Nat) :=
  ((candidates pre).foldlM (acceptChild pre) (w, [])).map
    fun (out, bs) => (out, bs.reverse)

private theorem foldlM_covers {α β : Type}
    {step : Nat × List β → α → Option (Nat × List β)} {xs : List α}
    (hg : ∀ s a r, step s a = some r → s.2 ⊆ r.2)
    {s r : Nat × List β} (h : xs.foldlM step s = some r) :
    s.2 ⊆ r.2 ∧ ∀ a ∈ xs, ∃ x y, step x a = some y ∧ y.2 ⊆ r.2 := by
  induction xs generalizing s with
  | nil => simp at h; subst r; simp
  | cons a as ih =>
    simp only [List.foldlM_cons] at h
    cases he : step s a with
    | none => simp [he] at h
    | some t =>
      obtain ⟨ht, hs⟩ := ih (by simpa [he] using h)
      exact ⟨fun _ hb => ht (hg _ _ _ he hb), fun b hb => by
        rcases List.mem_cons.mp hb with rfl | hb
        · exact ⟨s,t,he,ht⟩
        · exact hs b hb⟩

private theorem frontier_mem {pre tail : List Nat} {b w : Nat} {bs : List Nat}
    (hp : b ∈ candidates pre) (hm : Maximal (pre ++ b :: tail))
    (hf : frontier pre w = some (0, bs)) : b ∈ bs := by
  unfold frontier at hf
  cases he : (candidates pre).foldlM (acceptChild pre) (w, []) with
  | none => simp [he] at hf
  | some cfg =>
    obtain ⟨out, rs⟩ := cfg
    simp [he] at hf
    have hc := (foldlM_covers (h := he) (by
      intro ⟨x,xs⟩ a ⟨y,ys⟩ h
      by_cases hx : x % 2 = 0
      · simp [acceptChild, hx] at h
        exact fun _ hh => h.2 ▸ List.mem_cons_of_mem _ hh
      · by_cases ht : reject (pre ++ [a]) (x / 2 % rejectRadix (pre ++ [a])) = true
        · simp [acceptChild, hx, ht] at h
          exact h.2 ▸ List.Subset.refl _
        · simp [acceptChild, hx, ht] at h)).2
    obtain ⟨⟨x,xs⟩,⟨y,ys⟩,hxy,hy⟩ := hc b hp
    have hm' : Maximal ((pre ++ [b]) ++ tail) := by simpa using hm
    have hno := reject_false (maximal_prefix _ _ hm') (x / 2 % rejectRadix (pre ++ [b]))
    have hx : x % 2 = 0 := by
      by_contra h
      simp [acceptChild, h, hno] at hxy
    simp [acceptChild, hx] at hxy
    rw [← hf.2]
    exact List.mem_reverse.mpr (hy (hxy.2 ▸ List.mem_cons_self))

private inductive Tree where
  | endScan (word : Nat)
  | layer (color prune : Nat) (children : List (Nat × Tree))

private def valid : Nat → List Nat → Tree → Bool
  | 0, pre, .endScan w => visit 1 pre w == some 0
  | n+1, pre, .layer c w ks =>
    (here pre c == some 0) &&
    (frontier pre w == some (0, ks.map Prod.fst)) &&
    ks.all (fun (b, t) => valid n (pre ++ [b]) t)
  | _, _, _ => false

private theorem valid_sound {n : Nat} {t : Tree} {pre tail : List Nat}
    (hs : Shape (pre ++ tail)) (hm : Maximal (pre ++ tail))
    (hp : pre.head? = some 3968) (hb : base ⊆ pre)
    (ht : ∀ b ∈ tail, 128 ≤ b ∧ b < 2144 ∧ pop b = 3)
    (hlast : pop (pre.getLastD 3968) = 3)
    (hlen : tail.length ≤ n+1) (hv : valid n pre t = true) :
    PaintCertificate (pre ++ tail).tail := by
  induction n generalizing t pre tail with
  | zero =>
    cases t with
    | layer => contradiction
    | endScan w => exact visit_sound hs hm hp hb ht hlast hlen (beq_iff_eq.mp hv)
  | succ n ih =>
    cases t with
    | endScan => contradiction
    | layer c w ks =>
      simp only [valid, Bool.and_eq_true, beq_iff_eq] at hv
      cases tail with
      | nil =>
        simp only [List.append_nil] at hs ⊢
        exact here_sound (w := c) hs (fun he => by simp [he] at hv)
      | cons b bs =>
        have hbc := candidate_mem hs hm hp hb (ht b (by simp)) hlast
        have hmem := frontier_mem hbc hm hv.1.2
        rw [List.mem_map] at hmem
        obtain ⟨⟨a,t⟩,ha,rfl⟩ := hmem
        have hs' : Shape ((pre ++ [a]) ++ bs) := by simpa using hs
        have hm' : Maximal ((pre ++ [a]) ++ bs) := by simpa using hm
        rw [show pre ++ a :: bs = (pre ++ [a]) ++ bs by simp]
        apply ih hs' hm' ?_ ?_ (fun x hx => ht x (by simp [hx])) ?_ (by simpa using hlen)
          (List.all_eq_true.mp hv.2 _ ha)
        · obtain ⟨ds,rfl⟩ := List.head?_eq_some_iff.mp hp
          rfl
        · exact fun x hx => List.mem_append_left _ (hb hx)
        · simpa using (ht a (by simp)).2.2

private theorem layer_ok {n : Nat} {pre : List Nat} {color prune : Nat} {kids : List (Nat × Tree)}
    (hc : here pre color = some 0)
    (hf : frontier pre prune = some (0, kids.map Prod.fst))
    (hk : (kids.all fun (b, t) => valid n (pre ++ [b]) t) = true) :
    valid (n+1) pre (.layer color prune kids) = true := by
  simp only [valid, hc, hf, hk, beq_self_eq_true, Bool.and_self]

private theorem branch_triples {tail : List Nat} (hs : Shape ([3968, 2144] ++ tail))
    (hm : Maximal ([3968, 2144] ++ tail)) : ∀ a ∈ tail, pop a = 3 := by
  intro a ha
  have hamem : a ∈ [3968, 2144] ++ tail := List.mem_append_right _ ha
  have hb := Shape.bound hs a hamem
  have hne : a ≠ 3968 := by
    intro he
    exact (List.nodup_append.mp (Shape.nodup hs)).2.2 3968 (by simp) a ha he.symm
  have hd := (List.pairwise_append.mp (ordered_digits (Shape.bound hs) hm)).2.2 2144 (by simp) a ha
  have h2144 : count12 2144 = 3 := by decide
  rcases Shape.size hs a hamem with h3 | h4 | he
  · rw [pop_eq hb, h3]
  · unfold digit at hd
    omega
  · exact (hne he).elim

private theorem triple_lt {pre tail : List Nat} {a b : Nat}
    (hs : Shape (pre ++ a :: tail)) (hm : Maximal (pre ++ a :: tail))
    (ha : pop a = 3) (hb : pop b = 3) (hbt : b ∈ tail) : b < a := by
  have ham : a ∈ pre ++ a :: tail := by simp
  have hbm : b ∈ pre ++ a :: tail := by simp [hbt]
  have hca := (pop_eq (Shape.bound hs a ham)).symm.trans ha
  have hcb := (pop_eq (Shape.bound hs b hbm)).symm.trans hb
  have ho := (List.pairwise_cons.mp (List.pairwise_append.mp (ordered_digits (Shape.bound hs) hm)).2.1).1 b hbt
  have hn := (List.nodup_cons.mp (List.nodup_append.mp (Shape.nodup hs)).2.1).1
  have hne : b ≠ a := by
    intro he
    subst b
    exact hn hbt
  unfold digit at ho
  omega

private theorem inside_ge {tail : List Nat} (hc : outsideCount tail = 0) :
    ∀ a ∈ tail, 128 ≤ a := by
  intro a ha
  by_contra! he
  have hmem : a ∈ tail.filter (fun a => a < 128) :=
    List.mem_filter.mpr ⟨ha, by simp [he]⟩
  have hn : tail.filter (fun a => a < 128) = [] := by
    apply List.length_eq_zero_iff.mp
    simpa only [outsideCount, List.countP_eq_length_filter] using hc
  simp [hn] at hmem

private def t_c1064_584_560 : Tree := .layer 0x0 0xeac684217530eac6842175643120ba9874365210bab1a1085d4c3ab1a1084e86ca4217350eca68421 [(324, .layer 0x0 0x43a1b29085cd43b29a10861d0d94842e6a1d94d08430eca428615730ec8a6421876521430ab9876453210843a1b29085cd43b29a10861d94850c2ae61d914c842 [(290, .layer 0x0 0x4bc2b1a1085d4c3ab1a09049785634210ba9875634120cbc2b1a1085d4c3ab1a09065e158d0842ea61d58d04829783456210b9a875643120a5e158d0842ea61d58d04832f0ac684217530eac6824125e158d0842ea61d58d0482ca865230e11752ec4a2807 [(194, .endScan 0x211a8559d1ad63442a61d0d94842e6a1d94d0843530e86ca4217350eca68421b00c427a98d6b1a20108d4578a8d6b1a20),
(193, .endScan 0x708550f58d6b1a21530e86ca4217350eca68421a9874365210b9a8765342108bb088334c6b58d1087a96521430ab9786453021c3d4b2a19085d4bc32a1810c1c21aa87a35ac688),
(148, .endScan 0xc299107716b58d101b4142b0b2d6b1a20),
(145, .endScan 0x8c5390b316b58d109a785634210ba9875634120cd3c2b1a1085d4c3ab1a09044da8213b0b5ac688),
(134, .endScan 0x0),
(133, .endScan 0x4306a156735ac688)]),
(259, .layer 0x410542068705c428735ac688 0x4c3a1b29085cd43b29a108661d0d94842e6a1d94d084330eca428615730ec8a64219876521430ab98764532108 [(194, .endScan 0x50c5c428746b58d1087a96543210ba9786543102c3d4b2a19085d4bc32a189061ea5950c842ea5e1950c40b0f52ca86421752f0ca8624187a96543210ba9786543102c3d4b2a19085d4bc32a18906862e2143a35ac688),
(164, .endScan 0x87a95634210ba9785634210c3d4ab1a1085d4bc2b1a10841ca8901d5b5ac688),
(162, .endScan 0x160c0b80bcaad634421ea558d0842ea5e158d040b0f52ac68421752f0ac6824187a95634210ba9785634102c3d4ab1a1085d4bc2b1a0906c1817017955ac688),
(134, .endScan 0x1d128c1438b5ac688)]),
(194, .layer 0x0 0x4bc32a19085d4bc32a189065e1950c842ea5e1950c4832f0ca86421752f0ca862419786543210ba9786543120cbc32a19085d4bc32a189065e1950c842ea5e1950c4832f0ca86421752f0ca86241 []),
(164, .layer 0x0 0x4bc2b1a1085d4bc2b1a10865e158d0842ea5e158d08432f0ac68421752f0ac68421 []),
(162, .layer 0x0 0x12f0ac68421752f0ac682419785634210ba9785634120cbc2b1a1085d4bc2b1a09065e158d0842ea5e158d04832f0ac68421752f0ac68241 []),
(134, .layer 0x0 0x0 []),
(131, .layer 0x28d1d04285e5ac688 0x0 [])]),
(262, .layer 0x0 0x786543210ba9786543021bc32a19085d4bc32a19085e1950c842ea5e1950c086f0ca86421752f0ca86421786543210ba9786543021bc32a19085d4bc32a19085e1950c842ea5e1950c086f0ca86421752f0ca86421 [(133, .layer 0x59b306222b5ac688 0x0 [])])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_584_560_ok : valid 3 (((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [584]) ++ [560]) t_c1064_584_560 = true := by
  simp only [t_c1064_584_560, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_584_548_324_304 : Tree := .layer 0x0 0x9567834210ba8975634210cab3c1a1085d44bab1a10849567834210ba8975634210a559e0d0842ea25d58d08432acf0684217512eac68421 [(194, .endScan 0x6c430f19558ac6880d8861eb0ab158d100d88619b32b158d100d88631b1ab158d10),
(148, .endScan 0x18175318cd62b1a20),
(146, .endScan 0xc33b84299b158d10c03d70853362b1a2134acf0684217512eac68421),
(134, .endScan 0x0),
(131, .endScan 0x6ce02862ed8ac688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_584_548_324_304_ok : valid 1 (((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [584]) ++ [548]) ++ [324]) ++ [304]) t_c1064_584_548_324_304 = true := by
  simp only [t_c1064_584_548_324_304, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_584_548_324_290 : Tree := .layer 0x0 0x1950ca461c22ea5d8944c12ca865230e11752ec4a2807 [(194, .endScan 0x6068c29d1a7158d10d40c453a34e2b1a20c0d185ce14e2b1a20c0d181ce54e2b1a20),
(193, .endScan 0xa30c710e54e2b1a21461ae21c29c563443014e0758d38ac6886181b487a27158d101863756214e2b1a2036808c5da9c5634428c31b887138ac688),
(176, .endScan 0xc3035039cae2b1a203680a18d75c5634403680a19d35c5634410ead524268156f30a6c8421),
(161, .endScan 0x2e5862c435c5634401da858386b8ac6880da0a0e68d7158d1019e144c51ae2b1a2032c2e8c135c5634405cb118872b8ac688),
(148, .endScan 0x6181a85ce17158d10c053b09532e2b1a20),
(146, .endScan 0x6181a8578c7158d10c320458f1ae2b1a20),
(145, .endScan 0x619502978c7158d10c18bb50518e2b1a203682acc135c5634430c21a833ab8ac688),
(140, .endScan 0xd88ab56217158d10),
(138, .endScan 0x3b50ae1197158d10),
(137, .endScan 0xe580d5ca5c5634430ca822c78b8ac688),
(134, .endScan 0x0),
(133, .endScan 0x30c21a8578b8ac688),
(131, .endScan 0x30c21a856738ac688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_584_548_324_290_ok : valid 1 (((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [584]) ++ [548]) ++ [324]) ++ [290]) t_c1064_584_548_324_290 = true := by
  simp only [t_c1064_584_548_324_290, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_584_548_324_274 : Tree := .layer 0x0 0xca843270e11572ec48260b [(194, .endScan 0xbb302e31a3158d10176605ce1462b1a2019dc0635c462b1a20a360c6363462b1a20caf1342486156f128c6a241),
(193, .endScan 0xa30cde065462b1a21461abc0c68c563440619d7708518ac688602e6c1d2a3158d10d40798c65462b1a2180ceb18ca8c5634428c33af03118ac688),
(176, .endScan 0x1b314685aa62b1a2030cee70234c56344030cee11a34c5634410ead524268156f30a6c8421),
(162, .endScan 0x6190b8570b3158d10c32170ae1662b1a210f34ca24681572f06a8c421c32170665662b1a20),
(161, .endScan 0xc320f5065662b1a21a843605c74c5634421e699448d02ae5e0d51880632cc680dacc5634428c33ab03198ac688),
(148, .endScan 0xdab0342d53158d101960f3829a62b1a20),
(145, .endScan 0x61b5019a9c3158d10a30d73053862b1a2030ceea1a30c56344066ae031ae18ac688),
(140, .endScan 0xdab0b50e13158d10),
(138, .endScan 0xbb509e10b3158d10),
(137, .endScan 0x2e58670564c5634405cb302e7098ac688),
(134, .endScan 0x0),
(133, .endScan 0x5cb302e3198ac688),
(131, .endScan 0x5cb302e2e18ac688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_584_548_324_274_ok : valid 1 (((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [584]) ++ [548]) ++ [324]) ++ [274]) t_c1064_584_548_324_274 = true := by
  simp only [t_c1064_584_548_324_274, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_584_548_324_266 : Tree := .layer 0x0 0x0 [(194, .endScan 0x618562c78a3158d10c30ac5873462b1a20c30ac5674462b1a20c30ac4675462b1a20),
(193, .endScan 0x170bb1623462b1a2030d2d38368c563443062e1717118ac6880c1eba870a3158d10a30d710e3462b1a20307ae21ca8c5634430c2c6e83918ac688),
(176, .endScan 0xc347991553158d10190cf3829a62b1a201868d0c6ba62b1a210ead524268156f30a6c8421),
(162, .endScan 0x60c5dac08b3158d10d460d03a3a62b1a210f34ca24681572f06a8c421076a150e6662b1a20),
(161, .endScan 0x198d35055662b1a210f34ca24681572f06a8c403c30ad5074662b1a2030d5ac2c2cc5634430c2c6a83998ac688),
(148, .endScan 0x60f55a87098ac688601dd84a993158d10),
(146, .endScan 0x518669e14c3158d10d407b5053862b1a210f34ca24681572f06a8c421),
(145, .endScan 0x2e0b0c19ae18ac68843cd32891a055cbc1aa3100f0c2c6983a98ac688),
(140, .endScan 0xd9d0b11633158d10),
(137, .endScan 0x170cc0d0aacc5634435098d843598ac688),
(134, .endScan 0x0),
(133, .endScan 0x30c2c69d1898ac688),
(131, .endScan 0x30c2c69d0718ac688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_584_548_324_266_ok : valid 1 (((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [584]) ++ [548]) ++ [324]) ++ [266]) t_c1064_584_548_324_266 = true := by
  simp only [t_c1064_584_548_324_266, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_584_548_324_259 : Tree := .layer 0x8104820466a9c0686b8ac688 0x0 [(194, .endScan 0x33a701a1a9c563440674e034a538ac68843cd32891a055cbc1aa31084674e031b138ac688602bc2ccca3158d10d40398873562b1a2186058731aac563440674e0343538ac688),
(176, .endScan 0x3611ac4336c5634406c234f026d8ac68843ab54909a055bcc29b210846ce02862ed8ac688),
(162, .endScan 0x61b11458cb5158d10a32c0e119762b1a210f34ca24681572f06a8c421d40872199762b1a21809aa15e2cc5634435021c81cdd8ac688),
(148, .endScan 0x18612874e654563443042bc2ccc98ac688),
(146, .endScan 0x335701a1a5c563442e01e2b06658ac68843cd32891a055cbc1aa3108466ae03434b8ac688),
(140, .endScan 0x6d630b50c98ac688),
(138, .endScan 0x1860e5d486545634428c3469e04d8ac688),
(134, .endScan 0x30685c2c38b8ac688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_584_548_324_259_ok : valid 1 (((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [584]) ++ [548]) ++ [324]) ++ [259]) t_c1064_584_548_324_259 = true := by
  simp only [t_c1064_584_548_324_259, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_584_548_324_194 : Tree := .layer 0x0 0xf12ca24681572f06a8c4210 [(176, .endScan 0x3b2d449a1085d3cc2b1a0905d96a24d0842e9e6158d040aecb5126842174f30ac68241),
(161, .endScan 0x978a6512340ab9783546210bb2a1950cc03dd4c30a8211e8d88631b1a8ac688),
(148, .endScan 0xeca84347300f5730c28460b),
(145, .endScan 0x4bc532891a055cbc1aa31084674e031ae28ac688),
(137, .endScan 0x5d8b02e70a8ac688),
(133, .endScan 0x5d8b02e31a8ac688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_584_548_324_194_ok : valid 1 (((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [584]) ++ [548]) ++ [324]) ++ [194]) t_c1064_584_548_324_194 = true := by
  simp only [t_c1064_584_548_324_194, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_584_548_324_176 : Tree := .layer 0x0 0xead304268156f30a6c8421 [(138, .endScan 0xecb5308624174f3086ca241),
(134, .endScan 0x0),
(131, .endScan 0x30cc1a81ce58ac688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_584_548_324_176_ok : valid 1 (((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [584]) ++ [548]) ++ [324]) ++ [176]) t_c1064_584_548_324_176 = true := by
  simp only [t_c1064_584_548_324_176, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_584_548_324_162 : Tree := .layer 0x0 0x3c4b2891a055cbc1aa31084 [(148, .endScan 0xea86434d300f3750a24860d),
(145, .endScan 0x4bc532891a055cbc1aa310870c21a833ab8ac688),
(137, .endScan 0x30ca822c78b8ac688),
(133, .endScan 0x3060ebac08b8ac688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_584_548_324_162_ok : valid 1 (((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [584]) ++ [548]) ++ [324]) ++ [162]) t_c1064_584_548_324_162 = true := by
  simp only [t_c1064_584_548_324_162, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_584_548_324_148 : Tree := .layer 0x0 0x0 [(138, .endScan 0x0),
(131, .endScan 0x65ab02e2e18ac688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_584_548_324_148_ok : valid 1 (((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [584]) ++ [548]) ++ [324]) ++ [148]) t_c1064_584_548_324_148 = true := by
  simp only [t_c1064_584_548_324_148, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_584_548_324_146 : Tree := .layer 0x0 0xf12ca24681572f06a8c421 [(137, .endScan 0x2e01e2b074c8ac688),
(133, .endScan 0x5cb302e3198ac688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_584_548_324_146_ok : valid 1 (((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [584]) ++ [548]) ++ [324]) ++ [146]) t_c1064_584_548_324_146 = true := by
  simp only [t_c1064_584_548_324_146, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_584_548_324_140 : Tree := .layer 0x0 0x12f0ca24681572f06a8c421 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_584_548_324_140_ok : valid 1 (((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [584]) ++ [548]) ++ [324]) ++ [140]) t_c1064_584_548_324_140 = true := by
  simp only [t_c1064_584_548_324_140, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_584_548_324_138 : Tree := .layer 0x0 0x0 [(133, .endScan 0x1d9d0ae1198ac688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_584_548_324_138_ok : valid 1 (((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [584]) ++ [548]) ++ [324]) ++ [138]) t_c1064_584_548_324_138 = true := by
  simp only [t_c1064_584_548_324_138, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_584_548_324_134 : Tree := .layer 0x0 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_584_548_324_134_ok : valid 1 (((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [584]) ++ [548]) ++ [324]) ++ [134]) t_c1064_584_548_324_134 = true := by
  simp only [t_c1064_584_548_324_134, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_584_548_324_131 : Tree := .layer 0x5cb1605c5c8ac688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_584_548_324_131_ok : valid 1 (((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [584]) ++ [548]) ++ [324]) ++ [131]) t_c1064_584_548_324_131 = true := by
  simp only [t_c1064_584_548_324_131, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_584_548_324 : Tree := .layer 0x0 0x0 [(304, t_c1064_584_548_324_304), (290, t_c1064_584_548_324_290), (274, t_c1064_584_548_324_274), (266, t_c1064_584_548_324_266), (259, t_c1064_584_548_324_259), (194, t_c1064_584_548_324_194), (176, t_c1064_584_548_324_176), (162, t_c1064_584_548_324_162), (148, t_c1064_584_548_324_148), (146, t_c1064_584_548_324_146), (140, t_c1064_584_548_324_140), (138, t_c1064_584_548_324_138), (134, t_c1064_584_548_324_134), (131, t_c1064_584_548_324_131)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_584_548_324_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [584]) ++ [548]) ++ [324]) t_c1064_584_548_324 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_c1064_584_548_324_304_ok, t_c1064_584_548_324_290_ok, t_c1064_584_548_324_274_ok, t_c1064_584_548_324_266_ok, t_c1064_584_548_324_259_ok, t_c1064_584_548_324_194_ok, t_c1064_584_548_324_176_ok, t_c1064_584_548_324_162_ok, t_c1064_584_548_324_148_ok, t_c1064_584_548_324_146_ok, t_c1064_584_548_324_140_ok, t_c1064_584_548_324_138_ok, t_c1064_584_548_324_134_ok, t_c1064_584_548_324_131_ok, Bool.and_self]

private def t_c1064_584_548_322_304 : Tree := .layer 0x0 0x9567834210ba897563412092acf0684217512eac682419567834210ba8975634120cab3c1a1085d44bab1a0904cb2f024861570f28c6a2414ab3c1a1085d44bab1a0906559e0d0842ea25d58d04828796543210ba9786543210cab3c1a1085d44bab1a0906559e0d0842ea25d58d04832acf0684217512eac68241 [(193, .endScan 0x63a06352e54ac6880cf080eacca958d10987a6512340ab9783546210cb2d3c0921855c3ca31a8907019c6352654ac6884d2b3c1a1085d44bab1a090463a06c6a654ac688),
(148, .endScan 0xda0798329a958d1019e13094b352b1a20),
(145, .endScan 0x9b0398b19a958d109a567834210ba8975634120cd2b3c1a1085d44bab1a09044d83398b0d4ac688),
(134, .endScan 0x0),
(133, .endScan 0x302f0901d5d4ac688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_584_548_322_304_ok : valid 1 (((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [584]) ++ [548]) ++ [322]) ++ [304]) t_c1064_584_548_322_304 = true := by
  simp only [t_c1064_584_548_322_304, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_584_548_322_289 : Tree := .layer 0xa104820683b072614b4ac688 0x21e59448d02ae5e0d518842043cb2a19085d4bc32a190861e59448d02ae61cd518842ca865230e11752ec2a0847 [(193, .endScan 0x513607035c6958d10a26c1e0698d2b1a2130f4ca24681572f06a8c42102ece60698d2b1a2183b061a931a56344302e0c353634ac68843d4b2a19085d4bc32a1900e89b02f03634ac688),
(176, .endScan 0x1c339a0a6b4ac6880cc1d3414d6958d10c089a614bad2b1a210ead524268156f30a6c80438756a921340ab7985364120c3ab54909a055bcc29b210870226730a6b4ac688),
(162, .endScan 0x999c3510d6958d101a039cd41ad2b1a2130f4ca24681572f06a8c421026cce161ad2b1a203099cc6835a56344062e6130a6b4ac688),
(148, .endScan 0x6068ce518c6958d10c18b8e1618d2b1a2146c1cc0d31a5634428d83930a4b4ac688),
(146, .endScan 0x5d8b98531a56344003b3bac0634ac6884c3d32891a055cbc1aa3108403b3930a6b4ac688),
(145, .endScan 0x18522683565a56344309a8701c6b4ac6884c3d32891a055cbc1aa310870ac4c60d4b4ac688),
(138, .endScan 0x184c2b846a5a56344289b073034b4ac688),
(137, .endScan 0x160d881ac65a563442c1b10c6b0b4ac688),
(134, .endScan 0x283b0730a634ac688),
(133, .endScan 0x289b02e614b4ac688),
(131, .endScan 0x283b072614b4ac688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_584_548_322_289_ok : valid 1 (((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [584]) ++ [548]) ++ [322]) ++ [289]) t_c1064_584_548_322_289 = true := by
  simp only [t_c1064_584_548_322_289, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_584_548_322_276 : Tree := .layer 0x0 0x10f2ca24681572f06a8c421021e5950c842ea5e1950c842ca843270e11572ec28460b [(193, .endScan 0x303467462e44ac68860c5d462cc8958d10987a6512340ab9783546210e1a86c1b8c8958d1087a96543210ba9786543201c3d4b2a19085d4bc32a1900f0343c2e6644ac688),
(176, .endScan 0x3019c8c6a694ac6880d8398435d2958d1043ab54909a055bcc29b2010e1d5aa484d02ade614d90482ecb1528624174f1286ca421),
(162, .endScan 0xc350602f5712b1a210f34ca24681572f06a8c403987a6512340ab9783546210e1a8303b8b8958d10),
(161, .endScan 0x28d839853194ac68843cd32891a055cbc1aa3108661e99448d02ae5e0d51884206ce4c29aca5634428d83930a594ac688),
(146, .endScan 0x9b302e31d2958d10c18d65199852b1a2130f4ca24681572f06a8c421),
(145, .endScan 0x26b80ce970a5634404cf0199a654ac6884c3d32891a055cbc1aa31087402bc2e6614ac688),
(138, .endScan 0xcee1310e98958d10),
(137, .endScan 0x26d407ac64a5634404dab02e7094ac688),
(134, .endScan 0x0),
(133, .endScan 0x4dab02e3194ac688),
(131, .endScan 0x4dab02e2e14ac688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_584_548_322_276_ok : valid 1 (((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [584]) ++ [548]) ++ [322]) ++ [276]) t_c1064_584_548_322_276 = true := by
  simp only [t_c1064_584_548_322_276, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_584_548_322_273 : Tree := .layer 0x810482044ce9c0635c4ac688 0x10f2ca24681572f06a8c421021e5950c842ea5e1950c8430f2ca246815730e6a8c421 [(193, .endScan 0x5130cf074c2958d10033d63d41852b1a2130f4ca24681572f06a8c421c2318d19d852b1a210f52ca86421752f0ca8640387a96543210ba9786543201c3d4b2a19085d4bc32a1900e89866707614ac688),
(176, .endScan 0x30631930ae94ac688098666615d2958d101360f3161a52b1a20ecb1528624174f1286ca0436578a943120ba7894365102c3ab54909a055bcc29b210844d83398b294ac688),
(162, .endScan 0x309a8303d594ac68843cd32891a055cbc1aa3100e61e99448d02ae5e0d51884386a0c0ee8ca5634430a60d067594ac688),
(161, .endScan 0x1856268352ca5634421e699448d02ae5e0d51884330f4ca24681572f06a8c421c2b18c1ac652b1a2183131835aca5634430ac4c60d594ac688),
(148, .endScan 0x9ae6062e1a958d10879a6512340ab9783546201c3cd32891a055cbc1aa31087402bc2e64c4ac688),
(146, .endScan 0x1a0cc514e66256344340c622e66c4ac6884c3d32891a055cbc1aa310844cee031acc4ac688),
(138, .endScan 0x170634983a4a56344068ee1302cd4ac688),
(137, .endScan 0x1a500e0f56625634404ce9c06acc4ac688),
(134, .endScan 0x340c5c29ccc4ac688),
(133, .endScan 0x2c18664635c4ac688),
(131, .endScan 0x4ce9c0635c4ac688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_584_548_322_273_ok : valid 1 (((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [584]) ++ [548]) ++ [322]) ++ [273]) t_c1064_584_548_322_273 = true := by
  simp only [t_c1064_584_548_322_273, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_584_548_322_265 : Tree := .layer 0xa10482044bb1605ce14ac688 0x9786512340ab9873546201a5e19448d02ae61cd5188072f0ca246815730e6a8c4039786512340ab987354620192f0ca246815730e6a8c40310f2ca86421752f0ca86421 [(193, .endScan 0x146626c2b30a56344009ae3ab0e14ac68843d4b2a19085d4bc32a1900e1ea5950c842ea5e1950c8070f52ca86421752f0ca8640387a96543210ba9786543201c3d4b2a19085d4bc32a1900e8cc4c70ae14ac688),
(176, .endScan 0xcf113095d2958d10a9786512340ab987354620189b1198b1d2958d108756a921340ab7985364120c3ab54909a055bcc29b21086600e798b294ac688),
(162, .endScan 0x3398e744a52b1a2134f0ca246815730e6a8c403c2622c0f5652b1a2146c24c1d2ca56344289b03307594ac688),
(148, .endScan 0x4dab02e7094ac68854bc32891a055cc39aa3100c4dab02e7094ac688),
(146, .endScan 0x4bb302e8c94ac6884d3c32891a055cc39aa3100c4bb302e7094ac688),
(134, .endScan 0x3419d02c7894ac688),
(131, .endScan 0x4bb1605ce14ac688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_584_548_322_265_ok : valid 1 (((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [584]) ++ [548]) ++ [322]) ++ [265]) t_c1064_584_548_322_265 = true := by
  simp only [t_c1064_584_548_322_265, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_584_548_322_261 : Tree := .layer 0xa10482044bb1605c634ac688 0x10f2ca24681572f06a8c421010f2ca86421752f0ca86421 [(193, .endScan 0x18b9b506c6958d1087a96543210ba9786543201c3d4b2a19085d4bc32a1900e1ea5950c842ea5e1950c8070f52ca86421752f0ca8640387a96543210ba9786543201c3d4b2a19085d4bc32a1900c0c5cd750634ac688),
(176, .endScan 0x60f406039da958d10c0bc203acad2b1a210ead524268156f30a6c80438756a921340ab7985364120c3ab54909a055bcc29b2108702f0901d6b4ac688),
(162, .endScan 0x21e699448d02ae5e0d51880730f4ca24681572f06a8c421c298341a96d2b1a2186a0c05e8ea5634430a60d01d5b4ac688),
(161, .endScan 0x5d8b9858ca5634421e699448d02ae5e0d51884330f4ca24681572f06a8c42102ece4c29652b1a2146c0b9858ca56344289b02e61594ac688),
(148, .endScan 0x9b5605c616958d10879a6512340ab9783546201c3cd32891a055cbc1aa310844dab02e30b4ac688),
(146, .endScan 0x879a6512340ab9783546201cc3d32891a055cbc1aa310844bb302e30b4ac688),
(145, .endScan 0x6833a0538c6958d10879a6512340ab9783546210cc3d32891a055cbc1aa31087419d0453a34ac688),
(138, .endScan 0x68ee1350c94ac688),
(137, .endScan 0x21cf01aca5a5634404bb1605d0b4ac688),
(134, .endScan 0x3419d02c38b4ac688),
(131, .endScan 0x4bb1605c634ac688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_584_548_322_261_ok : valid 1 (((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [584]) ++ [548]) ++ [322]) ++ [261]) t_c1064_584_548_322_261 = true := by
  simp only [t_c1064_584_548_322_261, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_584_548_322_193 : Tree := .layer 0xc5cd750cc4ac688 0x4bc32a19085d4bc32a1900e5e1950c842ea5e1950c8072f0ca86421752f0ca864039786543210ba9786543201cbc32a19085d4bc32a1900e5e1950c842ea5e1950c8072f0ca86421752f0ca86403 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_584_548_322_193_ok : valid 1 (((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [584]) ++ [548]) ++ [322]) ++ [193]) t_c1064_584_548_322_193 = true := by
  simp only [t_c1064_584_548_322_193, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_584_548_322_176 : Tree := .layer 0x0 0x3ab4c109a055bcc29b2010dd5a6084d02ade614d90482ead304268156f30a6c8421 [(134, .endScan 0x0),
(133, .endScan 0x302f0901d5d4ac688),
(131, .endScan 0x307a0301d5d4ac688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_584_548_322_176_ok : valid 1 (((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [584]) ++ [548]) ++ [322]) ++ [176]) t_c1064_584_548_322_176 = true := by
  simp only [t_c1064_584_548_322_176, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_584_548_322_162 : Tree := .layer 0x0 0x7896512340ab9783546201c3cb2891a055cbc1aa31084 [(148, .endScan 0x12f14ca24681572f06a8c403),
(145, .endScan 0x4c3d32891a055cbc1aa310870a60d0674b4ac688),
(133, .endScan 0x309a83017ab4ac688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_584_548_322_162_ok : valid 1 (((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [584]) ++ [548]) ++ [322]) ++ [162]) t_c1064_584_548_322_162 = true := by
  simp only [t_c1064_584_548_322_162, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_584_548_322_161 : Tree := .layer 0x283b072614b4ac688 0x7896512340ab9783546210c3cb2891a055cbc1aa31084 [(148, .endScan 0x4bc532891a055cbc1aa310868d83930a4b4ac688),
(146, .endScan 0x4c3d32891a055cbc1aa3108403b3930a6b4ac688),
(134, .endScan 0x283b0730a634ac688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_584_548_322_161_ok : valid 1 (((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [584]) ++ [548]) ++ [322]) ++ [161]) t_c1064_584_548_322_161 = true := by
  simp only [t_c1064_584_548_322_161, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_584_548_322_148 : Tree := .layer 0x0 0x1e259448d02ae5e0d518806f12ca24681572f06a8c421 [(131, .endScan 0x4dab02e2e14ac688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_584_548_322_148_ok : valid 1 (((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [584]) ++ [548]) ++ [322]) ++ [148]) t_c1064_584_548_322_148 = true := by
  simp only [t_c1064_584_548_322_148, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_584_548_322_146 : Tree := .layer 0x0 0x1e259448d02ae5e0d5188070f2ca24681572f06a8c421 [(133, .endScan 0x4bb302e3194ac688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_584_548_322_146_ok : valid 1 (((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [584]) ++ [548]) ++ [322]) ++ [146]) t_c1064_584_548_322_146 = true := by
  simp only [t_c1064_584_548_322_146, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_584_548_322_145 : Tree := .layer 0x4ce9c0635c4ac688 0x1e259448d02ae5e0d5188430f2ca24681572f06a8c421 [(134, .endScan 0x340c5c29ccc4ac688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_584_548_322_145_ok : valid 1 (((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [584]) ++ [548]) ++ [322]) ++ [145]) t_c1064_584_548_322_145 = true := by
  simp only [t_c1064_584_548_322_145, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_584_548_322_138 : Tree := .layer 0x0 0x12f0ca24681572f06a8c421 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_584_548_322_138_ok : valid 1 (((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [584]) ++ [548]) ++ [322]) ++ [138]) t_c1064_584_548_322_138 = true := by
  simp only [t_c1064_584_548_322_138, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_584_548_322_137 : Tree := .layer 0x4bb1605ce14ac688 0x12f0ca24681572f06a8c403 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_584_548_322_137_ok : valid 1 (((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [584]) ++ [548]) ++ [322]) ++ [137]) t_c1064_584_548_322_137 = true := by
  simp only [t_c1064_584_548_322_137, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_584_548_322_134 : Tree := .layer 0x0 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_584_548_322_134_ok : valid 1 (((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [584]) ++ [548]) ++ [322]) ++ [134]) t_c1064_584_548_322_134 = true := by
  simp only [t_c1064_584_548_322_134, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_584_548_322_133 : Tree := .layer 0x4bb1605c634ac688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_584_548_322_133_ok : valid 1 (((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [584]) ++ [548]) ++ [322]) ++ [133]) t_c1064_584_548_322_133 = true := by
  simp only [t_c1064_584_548_322_133, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_584_548_322_131 : Tree := .layer 0x4bb1605c5c4ac688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_584_548_322_131_ok : valid 1 (((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [584]) ++ [548]) ++ [322]) ++ [131]) t_c1064_584_548_322_131 = true := by
  simp only [t_c1064_584_548_322_131, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_584_548_322 : Tree := .layer 0x0 0x786512340ab978354621080786543210ba97865432108f0ca246815730e6a8c4210 [(304, t_c1064_584_548_322_304), (289, t_c1064_584_548_322_289), (276, t_c1064_584_548_322_276), (273, t_c1064_584_548_322_273), (265, t_c1064_584_548_322_265), (261, t_c1064_584_548_322_261), (193, t_c1064_584_548_322_193), (176, t_c1064_584_548_322_176), (162, t_c1064_584_548_322_162), (161, t_c1064_584_548_322_161), (148, t_c1064_584_548_322_148), (146, t_c1064_584_548_322_146), (145, t_c1064_584_548_322_145), (138, t_c1064_584_548_322_138), (137, t_c1064_584_548_322_137), (134, t_c1064_584_548_322_134), (133, t_c1064_584_548_322_133), (131, t_c1064_584_548_322_131)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_584_548_322_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [584]) ++ [548]) ++ [322]) t_c1064_584_548_322 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_c1064_584_548_322_304_ok, t_c1064_584_548_322_289_ok, t_c1064_584_548_322_276_ok, t_c1064_584_548_322_273_ok, t_c1064_584_548_322_265_ok, t_c1064_584_548_322_261_ok, t_c1064_584_548_322_193_ok, t_c1064_584_548_322_176_ok, t_c1064_584_548_322_162_ok, t_c1064_584_548_322_161_ok, t_c1064_584_548_322_148_ok, t_c1064_584_548_322_146_ok, t_c1064_584_548_322_145_ok, t_c1064_584_548_322_138_ok, t_c1064_584_548_322_137_ok, t_c1064_584_548_322_134_ok, t_c1064_584_548_322_133_ok, t_c1064_584_548_322_131_ok, Bool.and_self]

private def t_c1064_584_548_304 : Tree := .layer 0x0 0x43b2891a055cc39aa310861d9448d02ae61cd5188421e1950c842ea5e1950c842f0ca86421752f0ca864211961c84d02ae25d4d90482cb0e426815712ea6c8421 [(262, .layer 0x0 0x4c3b2891a055cc39aa3108661d9448d02ae61cd51884330eca246815730e6a8c421043cb2a19085d4bc32a1900e1e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(162, .endScan 0x33d020758cd563442a61d9448d02ae61cd518843530eca246815730e6a8c42119e820d5166ab1a20),
(161, .endScan 0x2a61d9448d02ae61cd518843530eca246815730e6a8c42118e0e0d5172ab1a203610cc2a2dd5634406684d88959aac688),
(148, .endScan 0x3610a784a5d563442a61d9448d02ae61cd518843530eca246815730e6a8c421),
(146, .endScan 0x3198611aa5d563442a61d9448d02ae61cd518843530eca246815730e6a8c421),
(145, .endScan 0xa9876512340ab9873546210d4c3b2891a055cc39aa310846684d98949aac688),
(133, .endScan 0x679c081d61aac688),
(131, .endScan 0x679c101d51aac688)]),
(259, .layer 0x210542041d1e17085aaac688 0x4c3b2891a055cc39aa3108661d9448d02ae61cd51884221e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(162, .endScan 0x33831c21ad5563442a61d9448d02ae61cd518843530eca246815730e6a8c42118c1ae0e16aab1a2032c2611d2cd5634401d30b842daaac688),
(148, .endScan 0x54c3b2891a055cc39aa310846833b9830aaac688),
(146, .endScan 0xce0d730615558d10a9876512340ab9873546210d4c3b2891a055cc39aa310846706b9830aaac688),
(134, .endScan 0x1d1e1842eaaac688)]),
(162, .layer 0x0 0x9876512340ab9873546210cc3b2891a055cc39aa31084 [(148, .endScan 0x1530eca246815730e6a8c421),
(145, .endScan 0x54c3b2891a055cc39aa310846306b8388baac688),
(133, .endScan 0x67063842abaac688)]),
(148, .layer 0x0 0x130eca246815730e6a8c421 [(131, .endScan 0x65a0798329aac688)]),
(146, .layer 0x0 0x261d9448d02ae61cd51884330eca246815730e6a8c421 [(133, .endScan 0x26086798329aac688)]),
(134, .layer 0x0 0x0 []),
(131, .layer 0x1d1e17085aaac688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_584_548_304_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [584]) ++ [548]) ++ [304]) t_c1064_584_548_304 = true := by
  simp only [t_c1064_584_548_304, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_584_548_290 : Tree := .layer 0x0 0x876512340ab9873546210c3b2891a055cc39aa310861d9448d02ae61cd5188420f0ca86421752f0ca86421786543210ba9786543201bc32a19085d4bc32a19085e1950c842ea5e1950c842876512340ab9873546210c3b2891a055cc39aa31084 [(276, .layer 0x0 0x4c3b2891a055cc39aa3108661d9448d02ae61cd51884330eca246815730e6a8c42110f2ca86421752f0ca864218796543210ba9786543201c3cb2a19085d4bc32a190861e5950c842ea5e1950c84330eca246815730e6a8c421 [(161, .endScan 0x673007446d6ac68854c3b2891a055cc39aa31086a61d9448d02ae61cd51884223c2898a3735634406330a0e6ac6ac688),
(146, .endScan 0x146c2c18a70b563442a61d9448d02ae61cd518843530eca246815730e6a8c421),
(145, .endScan 0x51a61816ac2d58d10a9876512340ab9873546210d4c3b2891a055cc39aa31086e0318867616ac688),
(134, .endScan 0x0),
(133, .endScan 0x2e031884d596ac688),
(131, .endScan 0x2e031884ce96ac688)]),
(273, .layer 0x210542068c60d707116ac688 0x4c3b2891a055cc39aa3108661d9448d02ae61cd51884330eca246815730e6a8c42110f2ca86421752f0ca864218796543210ba9786543201c3cb2a19085d4bc32a190861e5950c842ea5e1950c84330eca246815730e6a8c421 [(161, .endScan 0x972c3310d2d58d10a9876512340ab9873546210d4c3b2891a055cc39aa310840c70b335296ac68843d4b2a19085d4bc32a1900c09a63706a96ac688),
(148, .endScan 0x51a60707542d58d10a9876512340ab9873546210d4c3b2891a055cc39aa310868d30383aa16ac688),
(146, .endScan 0x5980c706ac2d58d10a9876512340ab9873546210d4c3b2891a055cc39aa31086cc06383aa16ac688),
(134, .endScan 0x28c60d838a96ac688),
(133, .endScan 0x28c60d706a16ac688),
(131, .endScan 0x28c60d707116ac688)]),
(261, .layer 0xa104c2068ce0c708556ac688 0x4c3b2891a055cc39aa3108661d9448d02ae61cd51884330eca246815730e6a8c42108796543210ba9786543210c3cb2a19085d4bc32a1900e1e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(161, .endScan 0x5cb1d1894b5634421ea5950c842ea5e1950c8070f52ca86421752f0ca8640387a96543210ba9786543201c3d4b2a19085d4bc32a1900c0b963346296ac688),
(148, .endScan 0x51b0320cd1ad58d10a9876512340ab9873546210d4c3b2891a055cc39aa310868cb098464d6ac688),
(146, .endScan 0xa9876512340ab9873546210d4c3b2891a055cc39aa310868cf0884d496ac688),
(145, .endScan 0x518c1b06a98d58d10a9876512340ab9873546210d4c3b2891a055cc39aa310868c60d7068c6ac688),
(134, .endScan 0x28ce0d8428d6ac688),
(131, .endScan 0x28ce0c708556ac688)]),
(161, .layer 0x9a63710d56ac688 0x12f0ca86421752f0ca864039786543210ba9786543201cbc32a19085d4bc32a1900e5e1950c842ea5e1950c8072f0ca86421752f0ca86403 []),
(148, .layer 0x0 0x261d9448d02ae61cd51884330eca246815730e6a8c421 [(131, .endScan 0x2e031884ce96ac688)]),
(146, .layer 0x0 0x261d9448d02ae61cd51884330eca246815730e6a8c421 [(133, .endScan 0x28c70884d596ac688)]),
(145, .layer 0x28c60d707116ac688 0x261d9448d02ae61cd51884330eca246815730e6a8c421 [(134, .endScan 0x28c60d838a96ac688)]),
(134, .layer 0x0 0x0 []),
(133, .layer 0x283a61708536ac688 0x0 []),
(131, .layer 0x283a617085a6ac688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_584_548_290_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [584]) ++ [548]) ++ [290]) t_c1064_584_548_290 = true := by
  simp only [t_c1064_584_548_290, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_584_548_276 : Tree := .layer 0x0 0x10eca246815730e6a8c421876512340ab98735462109e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a190850eca246815730e6a8c421 [(259, .layer 0x41050207031d1951998ac688 0x4c3b2891a055cc39aa3108661d9448d02ae61cd5188428796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(146, .endScan 0x60e0d550717158d10a9876512340ab9873546210d4c3b2891a055cc39aa310870706aa838b8ac688),
(134, .endScan 0x30328c9d1998ac688)]),
(146, .layer 0x0 0x261d9448d02ae61cd51884330eca246815730e6a8c421 [(133, .endScan 0xd33aae2198ac688)]),
(134, .layer 0x0 0x0 []),
(131, .layer 0x3031d1951998ac688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_584_548_276_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [584]) ++ [548]) ++ [276]) t_c1064_584_548_276 = true := by
  simp only [t_c1064_584_548_276, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_584_548_274 : Tree := .layer 0x0 0x21d9448d02ae61cd5188430eca246815730e6a8c421876512340ab98735462109e1950c842ea5e1950c842f0ca86421752f0ca86403786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c806f0ca86421752f0ca86421786543210ba9786543210a1d9448d02ae61cd5188430eca246815730e6a8c421 [(261, .layer 0x410442068c660d31ac2ac688 0x4c3b2891a055cc39aa3108661d9448d02ae61cd51884330eca246815730e6a8c42143cb2a19085d4bc32a190861e5950c842ea5e1950c8070f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a1900e1e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(145, .endScan 0x614c610d746558d1087a96543210ba9786543201c3d4b2a19085d4bc32a1900f0a63190d632ac688),
(134, .endScan 0x28c66098d5c2ac688),
(131, .endScan 0x28ce0d5605c2ac688)]),
(145, .layer 0x30ba50d06742ac688 0x4bc32a19085d4bc32a1900e5e1950c842ea5e1950c8072f0ca86421752f0ca86403 []),
(134, .layer 0x0 0x0 []),
(133, .layer 0x289a60d0ce92ac688 0x0 []),
(131, .layer 0x28ce615098b2ac688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_584_548_274_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [584]) ++ [548]) ++ [274]) t_c1064_584_548_274 = true := by
  simp only [t_c1064_584_548_274, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_584_548_262 : Tree := .layer 0x0 0x786543210ba9786543201bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86403786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c806f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a1900de1950c842ea5e1950c842f0ca86421752f0ca86421 [(133, .layer 0x28c662131ac6ac688 0x0 []),
(131, .layer 0xc66a139a96ac688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_584_548_262_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [584]) ++ [548]) ++ [262]) t_c1064_584_548_262 = true := by
  simp only [t_c1064_584_548_262, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_584_548_259 : Tree := .layer 0x0 0xf0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_584_548_259_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [584]) ++ [548]) ++ [259]) t_c1064_584_548_259 = true := by
  simp only [t_c1064_584_548_259, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_584_548 : Tree := .layer 0x0 0x1d9448d02ae61cd518842eca246815730e6a8c421010c9c59426ea1d8d48412864e2ca13750ec6a4821 [(324, t_c1064_584_548_324), (322, t_c1064_584_548_322), (304, t_c1064_584_548_304), (290, t_c1064_584_548_290), (276, t_c1064_584_548_276), (274, t_c1064_584_548_274), (262, t_c1064_584_548_262), (259, t_c1064_584_548_259)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_584_548_ok : valid 3 (((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [584]) ++ [548]) t_c1064_584_548 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_c1064_584_548_324_ok, t_c1064_584_548_322_ok, t_c1064_584_548_304_ok, t_c1064_584_548_290_ok, t_c1064_584_548_276_ok, t_c1064_584_548_274_ok, t_c1064_584_548_262_ok, t_c1064_584_548_259_ok, Bool.and_self]

private def t_c1064_584_518_324_290 : Tree := .layer 0x0 0x1950ca461c22ea5d8944c12ca865230e11752ec4a2807 [(194, .endScan 0xd46a028738d1b1a21a8d4051e31a3634410c861ea59425e2e98c49503a8d404e631a363441a8d4085e51a3634410d9486a61c21ee698854d030f52ca86421752f0ca86241),
(193, .endScan 0x35185443c6352c6885c0620ea9c6a58d10d460510f58d4b1a218614a0ee31a9634430c29443d6352c68843b2cd1a1085d3cc2b1a010f51852887a352c688),
(176, .endScan 0x33c40d0d55a96344067a008eb2b46c68843b2d49a1085d3cc2b1a010e1d96a4d0842e9e6158d04830ecb526842174f30ac68421),
(164, .endScan 0x9b50162e568d8d10134c3222bad1b1a20134c32629ad1b1a20),
(161, .endScan 0x35185843c5352c6880d661a115a68d8d10d468042f54d1b1a21869402ee89a36344351a502179346c688),
(148, .endScan 0x61a501177468d8d10c34a023738d1b1a20),
(146, .endScan 0x61341a829d68d8d10c268350d1ad1b1a20),
(145, .endScan 0x14e1a6611ad4b1a2035986a4271a36344351a501398b46c688),
(140, .endScan 0x5c2618435368d8d10),
(138, .endScan 0x6a30b111996a58d10),
(137, .endScan 0x351a501478b46c688),
(133, .endScan 0x351a501439b46c688),
(131, .endScan 0x351a50142f346c688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_584_518_324_290_ok : valid 1 (((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [584]) ++ [518]) ++ [324]) ++ [290]) t_c1064_584_518_324_290 = true := by
  simp only [t_c1064_584_518_324_290, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_584_518_324_289 : Tree := .layer 0xa104820751828650734ec688 0x10c8625d94262e9d8c8541312eca428615730ec8a6421 [(194, .endScan 0x144d8318ab1a36344289b063546346c6885198c21a9cc8d8d10c23a303958d1b1a210f52ca42861572f0c8a624187a96543210ba9786543120c3d4b2a19085d4bc32a1890689b0631aa346c688),
(193, .endScan 0x6a3052838c69d8d10b805361498d3b1a21462331aa31a9634428c343854634ec6885c089b0a5469d8d10436521a987087b9a6205341c3b2cd1a1085d3cc2b1a010f51828683a34ec688),
(176, .endScan 0xe0b3d0535a96344195e2a4d0842e9e2558d00870ecb526842174f30ac680438765a934210ba7985634120c3b2d49a1085d3cc2b1a10841d90730a6b52c688),
(164, .endScan 0xc429b510d69d8d10136444c29ad3b1a210f34ca24681572f06a8c241198536129ad1b1a2026c84c4535a7634404c163a832b4ec688),
(162, .endScan 0x5c183a614a6a58d10b88830d294d3b1a210f34ca24681572f06a8c421d431341a94d1b1a2033174c2929a963442e044d30a534ec688),
(148, .endScan 0x2e1a998151a763440672e1a846346c68843cd329a0905d4bc1a2b09045c353302a34ec688),
(146, .endScan 0x1a8c1194631a7634430ac5d0646346c68843cd329a0905d4bc1a2b108751823283a34ec688),
(145, .endScan 0xc26d44051ad3b1a21a80a683135a7634430982a60b8b4ec688),
(140, .endScan 0x170c0b98545a963442e014d30a4b4ec688),
(138, .endScan 0x184da8842a5a763443518292838b4ec688),
(137, .endScan 0x289a60c6a8b46c688),
(133, .endScan 0x3518286518b4ec688),
(131, .endScan 0x351828650734ec688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_584_518_324_289_ok : valid 1 (((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [584]) ++ [518]) ++ [324]) ++ [289]) t_c1064_584_518_324_289 = true := by
  simp only [t_c1064_584_518_324_289, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_584_518_324_266 : Tree := .layer 0x0 0x12f0ca682417530e68ac2414bc329a0905d4c39a2b09065e194d0482ea61cd1584832f0ca682417530e68ac2419786534120ba9873456120cbc329a0905d4c39a2b09052f0ca246815730e6a8c2410 [(194, .endScan 0x4321a987650987ba6321054a190d4c3b284c3dd319082a50c86a61d94261ee98c855030f52ca86421752f0ca8624187a96543210ba9786543120c3d4b2a19085d4bc32a189061ea5950c842ea5e1950c4830f52ca86421752f0ca86241),
(193, .endScan 0x9a786534120ba9873456120d4c3b290a1855cc3b2299086a61d94850c2ae61d914c84234033b8ab0a7634404c16c58b614ec68843b2cd1a1085d3cc2b1a010c5c068ee2a14ec688),
(176, .endScan 0x2a5e194d0482ea61cd158483a083641d34a7634421d96a4d0842e9e6158d00870ecb526842174f30ac68421),
(164, .endScan 0xd061422f4a53b1a2134f0ca682417530e68ac241180d32729a53b1a20),
(161, .endScan 0x134f0ca682417530e68ac2419a786534120ba9873456120cd3c329a0905d4c39a2b09075230903d514ec688),
(133, .endScan 0x5c069917614ec688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_584_518_324_266_ok : valid 1 (((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [584]) ++ [518]) ++ [324]) ++ [266]) t_c1064_584_518_324_266 = true := by
  simp only [t_c1064_584_518_324_266, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_584_518_324_265 : Tree := .layer 0x810942045c23b868d146c688 0x130eca428615730ec8a64219876521430ab9876453210cc3b290a1855cc3b22990840 [(194, .endScan 0xd03b85c9c28d8d1087a96543210ba9786543120c3d4b2a19085d4bc32a189061ea5950c842ea5e1950c4830f52ca86421752f0ca8624187a96543210ba9786543120c3d4b2a19085d4bc32a189045c1dc346a146c688),
(193, .endScan 0x730bb509c28d8d10432165a9870879ba6203154d4c3b290a1855cc3b2299086a61d94850c2ae61d914c84344c33c1d50a3634404c2e7a84e146c68843b2cd1a1085d3cc2b1a010c3985cf50a146c688),
(176, .endScan 0x661cd30aa946c6886820cf215d28d8d108765a934210ba7985634120c3b2d49a1085d3cc2b1a10844c1673076946c688),
(164, .endScan 0x186b18d62651b1a210f34ca68241752f068ac241184d5e544651b1a217019e4258ca36344061ac63589946c688),
(162, .endScan 0x30ba062ccd146c68843cd329a0905d4bc1a2b10845c25c3351946c6884d43b290a1855cc3b22990845c25c3469946c688),
(161, .endScan 0x21e6994d0482ea5e0d1584830f34ca68241752f068ac4219a876521430ab9876453210cd43b290a1855cc3b22990845c23b846b146c688),
(140, .endScan 0x2e9a8ce04ca3634405d3519c09946c688),
(138, .endScan 0x1e1ac1aa8ca3634406a3581e89946c688),
(133, .endScan 0x5c23b8689946c688),
(131, .endScan 0x5c23b868d146c688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_584_518_324_265_ok : valid 1 (((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [584]) ++ [518]) ++ [324]) ++ [265]) t_c1064_584_518_324_265 = true := by
  simp only [t_c1064_584_518_324_265, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_584_518_324_259 : Tree := .layer 0x4105020439a6a02c6b46c688 0x130eca428615730ec8a64219876521430ab9876453210cc3b290a1855cc3b22990840 [(194, .endScan 0x10c855a6a1c21e6e89804d530f52ca86421752f0ca8624187a96543210ba9786543120c3d4b2a19085d4bc32a189061ea5950c842ea5e1950c4830f52ca86421752f0ca8624187a96543210ba9786543120c3d4b2a19085d4bc32a1890439b501636346c688),
(193, .endScan 0x10f34ca68241752f068ac241879a6534120ba9783456210d4c3b290a1855cc3b2299086a61d94850c2ae61d914c84344c31c1952a7634405c346b10e546c68843b2cd1a1085d3cc2b1a010c53868566254ec688),
(176, .endScan 0x134c1858bb51b1a210ecb526842174f30ac680438765a934210ba7985634120c3b2d49a1085d3cc2b1a10844d306162ed46c688),
(164, .endScan 0xd06a18571711b1a210f34ca68241752f068ac241d06a18475711b1a217019e40c8ea36344341a861539c46c688),
(162, .endScan 0x1cd280b1b9a36344039a5016a7346c68843cd329a0905d4bc1a2b1086b1a6031b1346c6884d43b290a1855cc3b229908439a501637346c688),
(161, .endScan 0x21e6994d0482ea5e0d1584830f34ca68241752f068ac4219a876521430ab9876453210cd43b290a1855cc3b229908439a6a0635346c688),
(140, .endScan 0x5d351946094ec688),
(138, .endScan 0x2e19418b86a7634405c0699170d4ec688),
(137, .endScan 0x39a6a02d4b46c688),
(133, .endScan 0x39a6a02c6b46c688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_584_518_324_259_ok : valid 1 (((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [584]) ++ [518]) ++ [324]) ++ [259]) t_c1064_584_518_324_259 = true := by
  simp only [t_c1064_584_518_324_259, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_584_518_324_194 : Tree := .layer 0x0 0x9786543210ba9786543120cbc32a19085d4bc32a189065e1950c842ea5e1950c4832f0ca86421752f0ca862419786543210ba9786543120cbc32a19085d4bc32a189065e1950c842ea5e1950c4832f0ca86421752f0ca86241 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_584_518_324_194_ok : valid 1 (((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [584]) ++ [518]) ++ [324]) ++ [194]) t_c1064_584_518_324_194 = true := by
  simp only [t_c1064_584_518_324_194, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_584_518_324_193 : Tree := .layer 0x5c0685dc544ec688 0x3c4b29a0905d4bc1a2b0905e2594d0482ea5e0d15884330eca428615730ec8a64219876521430ab98764532108ecb126842174f30ac68043 [(164, .endScan 0x978a6534120ba9783456120bb2a1950cc03dd4c3029209ee03460ea9c46c688),
(162, .endScan 0x978a6534120ba9783456210cd43b290a1855cc3b229908468062ee2ac4ec688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_584_518_324_193_ok : valid 1 (((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [584]) ++ [518]) ++ [324]) ++ [193]) t_c1064_584_518_324_193 = true := by
  simp only [t_c1064_584_518_324_193, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_584_518_324_176 : Tree := .layer 0x0 0x3b2cc1a1085d3cc2b1a010dd9660d0842e9e6158d0482ecb306842174f30ac68421 [(133, .endScan 0x4d3061635d46c688),
(131, .endScan 0x4d3061e35546c688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_584_518_324_176_ok : valid 1 (((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [584]) ++ [518]) ++ [324]) ++ [176]) t_c1064_584_518_324_176 = true := by
  simp only [t_c1064_584_518_324_176, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_584_518_324_164 : Tree := .layer 0x0 0x3c4b29a0905d4bc1a2b0904 [(146, .endScan 0xea86434d300f37504a2860d),
(145, .endScan 0x4bc5329a0905d4bc1a2b09046135791a2346c688),
(137, .endScan 0x61ac63588b46c688),
(131, .endScan 0x61ac63531346c688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_584_518_324_164_ok : valid 1 (((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [584]) ++ [518]) ++ [324]) ++ [164]) t_c1064_584_518_324_164 = true := by
  simp only [t_c1064_584_518_324_164, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_584_518_324_162 : Tree := .layer 0x0 0x3c4b29a0905d4bc1a2b108512eca428615730ec8a6421 [(145, .endScan 0x4bc5329a0905d4bc1a2b10845c25c316a346c688),
(137, .endScan 0x5c25c3468b46c688),
(133, .endScan 0x30ba062c39a46c688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_584_518_324_162_ok : valid 1 (((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [584]) ++ [518]) ++ [324]) ++ [162]) t_c1064_584_518_324_162 = true := by
  simp only [t_c1064_584_518_324_162, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_584_518_324_161 : Tree := .layer 0x5c23b842d646c688 0x7896534120ba9783456120bc4b29a0905d4bc1a2b108625d94850c2ae61d914c84312eca428615730ec8a6421 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_584_518_324_161_ok : valid 1 (((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [584]) ++ [518]) ++ [324]) ++ [161]) t_c1064_584_518_324_161 = true := by
  simp only [t_c1064_584_518_324_161, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_584_518_324_140 : Tree := .layer 0x0 0x12f0ca68241752f068ac421 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_584_518_324_140_ok : valid 1 (((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [584]) ++ [518]) ++ [324]) ++ [140]) t_c1064_584_518_324_140 = true := by
  simp only [t_c1064_584_518_324_140, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_584_518_324_138 : Tree := .layer 0x0 0x12f0ca68241752f068ac241 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_584_518_324_138_ok : valid 1 (((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [584]) ++ [518]) ++ [324]) ++ [138]) t_c1064_584_518_324_138 = true := by
  simp only [t_c1064_584_518_324_138, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_584_518_324_137 : Tree := .layer 0x5c23b868d146c688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_584_518_324_137_ok : valid 1 (((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [584]) ++ [518]) ++ [324]) ++ [137]) t_c1064_584_518_324_137 = true := by
  simp only [t_c1064_584_518_324_137, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_584_518_324_133 : Tree := .layer 0x5c23b8685346c688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_584_518_324_133_ok : valid 1 (((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [584]) ++ [518]) ++ [324]) ++ [133]) t_c1064_584_518_324_133 = true := by
  simp only [t_c1064_584_518_324_133, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_584_518_324_131 : Tree := .layer 0x5c23b8685a46c688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_584_518_324_131_ok : valid 1 (((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [584]) ++ [518]) ++ [324]) ++ [131]) t_c1064_584_518_324_131 = true := by
  simp only [t_c1064_584_518_324_131, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_584_518_324 : Tree := .layer 0x0 0x10eca428615730ec8a6421876521430ab9876453210c3b290a1855cc3b2299084010eca428615730ec8a6421876521430ab98764532108caf0684217512eac68421 [(290, t_c1064_584_518_324_290), (289, t_c1064_584_518_324_289), (266, t_c1064_584_518_324_266), (265, t_c1064_584_518_324_265), (259, t_c1064_584_518_324_259), (194, t_c1064_584_518_324_194), (193, t_c1064_584_518_324_193), (176, t_c1064_584_518_324_176), (164, t_c1064_584_518_324_164), (162, t_c1064_584_518_324_162), (161, t_c1064_584_518_324_161), (140, t_c1064_584_518_324_140), (138, t_c1064_584_518_324_138), (137, t_c1064_584_518_324_137), (133, t_c1064_584_518_324_133), (131, t_c1064_584_518_324_131)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_584_518_324_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [584]) ++ [518]) ++ [324]) t_c1064_584_518_324 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_c1064_584_518_324_290_ok, t_c1064_584_518_324_289_ok, t_c1064_584_518_324_266_ok, t_c1064_584_518_324_265_ok, t_c1064_584_518_324_259_ok, t_c1064_584_518_324_194_ok, t_c1064_584_518_324_193_ok, t_c1064_584_518_324_176_ok, t_c1064_584_518_324_164_ok, t_c1064_584_518_324_162_ok, t_c1064_584_518_324_161_ok, t_c1064_584_518_324_140_ok, t_c1064_584_518_324_138_ok, t_c1064_584_518_324_137_ok, t_c1064_584_518_324_133_ok, t_c1064_584_518_324_131_ok, Bool.and_self]

private def t_c1064_584_518_321 : Tree := .layer 0x0 0x3c329a0905d4bc1a2b10861d94850c2ae61d914c8430eca428615730ec8a64210f0ca86421752f0ca86421786534120ba9873456210c3b290a1855cc3b2299084caf0684217512eac68043 [(292, .layer 0xa104c206cc320c1d6346c688 0x8796534120ba9783456120c3cb29a0905d4bc1a2b108408796543210ba9786543120c3cb2a19085d4bc32a190861e594d0482ea61cd158482ca865230e11752ec0a4827 [(176, .endScan 0x130c8307595a363441d962a4d0842e9e2558d08070ecb526842174f30ac680438765a934210ba7985634120c3b2d49a1085d3cc2b1a1086619060eb2b46c688),
(162, .endScan 0x986af422a68d8d10130d5e9414d1b1a2130f4ca68241752f068ac421130d5e3444d1b1a21a0c18875a9a3634404c357a1a1346c688),
(161, .endScan 0x261e994d0482ea5e0d15848330f4ca68241752f068ac42102ec9e304ad1b1a20201a998bd5a5634406a22cce82b46c688),
(148, .endScan 0x17088618d71a3634434190626a6b46c6884c3d329a0905d4bc1a2b0906e01660eb2346c688),
(146, .endScan 0x160d9018bb1a3634404c327a506b46c6884c3d329a0905d4bc1a2b1086c1b2031ae346c688),
(145, .endScan 0x987a6534120ba9783456120cc3d329a0905d4bc1a2b1086cc320c6b0b46c688),
(137, .endScan 0x4c32af4a0b46c688),
(133, .endScan 0x2cc320c1d2b46c688),
(131, .endScan 0x2cc320c1d6346c688)]),
(176, .layer 0x39a620635d4ac688 0x1d9660d0842e9e6158d0086ecb306842174f30ac68421 [(133, .endScan 0x328260c635d46c688)]),
(164, .layer 0x341858456734ac688 0x7896534120ba9783456210c3cb29a0905d4bc1a2b0904 [(146, .endScan 0x4bc5329a0905d4bc1a2b1087418522b3a34ac688),
(145, .endScan 0x4c3d329a0905d4bc1a2b09074185843b8b4ac688),
(131, .endScan 0x4b85c716234ac688)]),
(161, .layer 0x6b18d4e0634ac688 0x21e594d0482ea5e0d15884312eca428615730ec8a6421 []),
(137, .layer 0x651cd45c1946c688 0x0 []),
(133, .layer 0x4770b8e8194ac688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_584_518_321_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [584]) ++ [518]) ++ [321]) t_c1064_584_518_321 = true := by
  simp only [t_c1064_584_518_321, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_584_518_304 : Tree := .layer 0x0 0x43b29a0905d4c39a2b10861d94d0482ea61cd1588430eca682417530e68ac421876534120ba98734562108f0ca86421752f0ca86421786543210ba97865432109961cd0842ea25d58d0086cb0e684217512eac68421 [(261, .layer 0x210502046860cf222baac688 0x9658734210ba8975634201cb2c39a1085d44bab1a100e5961cd0842ea25d58d08072cb0e862417512e86ca4039658743120ba8974365201cb2c3a18905d44ba1b2900e5961cd0842ea25d58d08072cb0e684217512eac684039658734210ba8975634201c3cb2a19085d4bc32a190861e5950c842ea5e1950c4830f2ca86421752f0ca86421 [(131, .endScan 0x6860cf222baac688)]),
(164, .layer 0x0 0x8976534120ba9873456210c4bb29a0905d4c39a2b0904 [(146, .endScan 0x1512eca682417530e68ac241),
(145, .endScan 0x4c53b29a0905d4c39a2b09046684d9894aa6c688),
(131, .endScan 0x679c081d2aa6c688)]),
(161, .layer 0x308e620635aaac688 0x225d94d0482ea61cd15884312eca682417530e68ac421 []),
(133, .layer 0x6860cf222baac688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_584_518_304_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [584]) ++ [518]) ++ [304]) t_c1064_584_518_304 = true := by
  simp only [t_c1064_584_518_304, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_584_518_292 : Tree := .layer 0x0 0xf0ca68241752f068ac421786534120ba9783456120bc329a0905d4bc1a2b10840f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a18905e1950c842ea5e1950c842786534120ba9873456210bc329a0905d4c39a2b0904 [(274, .layer 0x0 0x25e194d0482ea61cd1584829786534120ba9873456120cbc329a0905d4c39a2b09065e194d0482ea61cd1584832f0ca682417530e68ac2419786534120ba987345612090f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a189061e5950c842ea5e1950c8432f0ca682417530e68ac241 [(162, .endScan 0x5d06a5a8f236344269e194d0482ea61cd15848334f0ca682417530e68ac2411ab805d11791b1a20),
(161, .endScan 0x134f0ca682417530e68ac2419a786534120ba9873456120cd3c329a0905d4c39a2b090409b5131a994ec688),
(133, .endScan 0x9b511e2a94ec688)]),
(273, .layer 0x410542046a4599310e4ec688 0x8796534120ba9783456210c3cb29a0905d4bc1a2b09061e594d0482ea5e0d15884210f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a189061e5950c842ea5e1950c8430f2ca682417530e68ac241 [(162, .endScan 0x2e986ad4651b1a2130f4ca68241752f068ac421987a6534120ba9783456210c3d4b2a19085d4bc32a189046ae602e89946c688),
(161, .endScan 0x261e994d0482ea5e0d15848330f4ca68241752f068ac421026d44351793b1a2031166421af27634406a4599085e4ec688),
(148, .endScan 0xc4599310dc9d8d1087a96534120ba9783456210c3d4b29a0905d4bc1a2b1084622cc9886e4ec688),
(146, .endScan 0x136a232a9c9d8d1087a96534120ba9783456120c3d4b29a0905d4bc1a2b090409b5119a8e4ec688),
(133, .endScan 0x6a459930664ec688),
(131, .endScan 0x6a4599310e4ec688)]),
(259, .layer 0x610882040395cf382952c688 0x8796534120ba9783456210c3cb29a0905d4bc1a2b09061e594d0482ea5e0d15884208796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c4830f2ca86421752f0ca86421 [(162, .endScan 0x3462e588ae23634421ea5950c842ea5e1950c4830f52ca86421752f0ca8624187a96543210ba9786543120c3d4b2a19085d4bc32a189044b961a961c46c688),
(161, .endScan 0x261e994d0482ea5e0d15848330f4ca68241752f068ac421879a6534120ba9783456120c3cd329a0905d4bc1a2b10840395cf415952c688),
(148, .endScan 0x87a96534120ba9783456210c3d4b29a0905d4bc1a2b10840cae79c14952c688),
(146, .endScan 0x72af382e2a58d1087a96534120ba9783456120c3d4b29a0905d4bc1a2b09040c55d9d1214ec688),
(145, .endScan 0x987a6534120ba9783456120cc3d329a0905d4bc1a2b10840395cf316152c688),
(133, .endScan 0x395cf382952c688)]),
(162, .layer 0x0 0x12f0ca86421752f0ca862419786543210ba9786543120cbc32a19085d4bc32a189065e1950c842ea5e1950c4832f0ca86421752f0ca86241 []),
(161, .layer 0x6a4599610b4ec688 0x8796534120ba9783456120c3cb29a0905d4bc1a2b1085e2594d0482ea5e0d158482f12ca68241752f068ac421 []),
(148, .layer 0x0 0x4bc329a0905d4bc1a2b10865e194d0482ea5e0d1588432f0ca68241752f068ac421 []),
(146, .layer 0x0 0x4bc329a0905d4bc1a2b09065e194d0482ea5e0d1584832f0ca68241752f068ac241 []),
(145, .layer 0x6a4599310e4ec688 0x21e594d0482ea5e0d1584830f2ca68241752f068ac421 []),
(133, .layer 0x6a45993c0c4ec688 0x0 []),
(131, .layer 0x6a45993c214ec688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_584_518_292_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [584]) ++ [518]) ++ [292]) t_c1064_584_518_292 = true := by
  simp only [t_c1064_584_518_292, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_584_518_289 : Tree := .layer 0x0 0x1e194d0482ea5e0d158842f0ca68241752f068ac4213c329a0905d4bc1a2b1085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e194d0482ea61cd158842f0ca682417530e68ac421 [(145, .layer 0x2d5eb0031e46c688 0x12f0ca68241752f068ac421 []),
(133, .layer 0x4d46a58c634ac688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_584_518_289_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [584]) ++ [518]) ++ [289]) t_c1064_584_518_289 = true := by
  simp only [t_c1064_584_518_289, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_584_518_261 : Tree := .layer 0x0 0xf0ca86421752f0ca86421786543210ba9786543120bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86241786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c482f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c482f0ca86421752f0ca86421 [(131, .layer 0x6b18d4a7842ac688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_584_518_261_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [584]) ++ [518]) ++ [261]) t_c1064_584_518_261 = true := by
  simp only [t_c1064_584_518_261, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_584_518 : Tree := .layer 0x0 0xeca682417530e68ac42176534120ba9873456210bb29a0905d4c39a2b1085d94d0482ea61cd1588420 [(324, t_c1064_584_518_324), (321, t_c1064_584_518_321), (304, t_c1064_584_518_304), (292, t_c1064_584_518_292), (289, t_c1064_584_518_289), (261, t_c1064_584_518_261)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_584_518_ok : valid 3 (((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [584]) ++ [518]) t_c1064_584_518 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_c1064_584_518_324_ok, t_c1064_584_518_321_ok, t_c1064_584_518_304_ok, t_c1064_584_518_292_ok, t_c1064_584_518_289_ok, t_c1064_584_518_261_ok, Bool.and_self]

private def t_c1064_584_324_290_194 : Tree := .layer 0x0 0x150c8661d821eea588550c2ed30a86421752f0ca86241 [(161, .endScan 0x76a98543210ba9786543102bb54c2a19085d4bc32a18814686e033a546ac688),
(148, .endScan 0xed134a68241752f068ac043),
(145, .endScan 0x3b44d29a0905d4bc1a2b100f0846a2bc8c6ac688),
(140, .endScan 0x0),
(137, .endScan 0x351a821478c6ac688),
(133, .endScan 0x351a821439c6ac688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_584_324_290_194_ok : valid 1 (((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [584]) ++ [324]) ++ [290]) ++ [194]) t_c1064_584_324_290_194 = true := by
  simp only [t_c1064_584_324_290_194, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_584_324_290_193 : Tree := .layer 0x289863710d46ac688 0x3b4c290a1855cbc3229810dda6150c842ea5e1950c086ed30a86421752f0ca86043 [(146, .endScan 0x3b44d29a0905d4bc1a2b10875801c0e6ac6ac688),
(140, .endScan 0x35021c2e29c6ac688),
(138, .endScan 0x28986b8868c6ac688),
(134, .endScan 0x289863832ac6ac688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_584_324_290_193_ok : valid 1 (((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [584]) ++ [324]) ++ [290]) ++ [193]) t_c1064_584_324_290_193 = true := by
  simp only [t_c1064_584_324_290_193, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_584_324_290_176 : Tree := .layer 0x0 0x2559e0d0842e9e2558d04832acf06842174f12ac682419567834210ba7895634120cab3c1a1085d3c4ab1a0906559e0d0842e9e2558d04832acf06842174f12ac68241 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_584_324_290_176_ok : valid 1 (((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [584]) ++ [324]) ++ [290]) ++ [176]) t_c1064_584_324_290_176 = true := by
  simp only [t_c1064_584_324_290_176, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_584_324_290_164 : Tree := .layer 0x0 0x0 [(146, .endScan 0xed134a68241752f068ac025),
(145, .endScan 0x3b44d29a0905d4bc1a2b08144d3119074d6ac688),
(138, .endScan 0x0),
(137, .endScan 0x4da821670d6ac688),
(131, .endScan 0x1da891660d6ac688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_584_324_290_164_ok : valid 1 (((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [584]) ++ [324]) ++ [290]) ++ [164]) t_c1064_584_324_290_164 = true := by
  simp only [t_c1064_584_324_290_164, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_584_324_290_161 : Tree := .layer 0x6865c0674a6ac688 0x6789512340ab97835461028 [(148, .endScan 0x3b44d29a0905d4bc1a2b0904632e033a626ac688),
(146, .endScan 0x3b44d29a0905d4bc1a2b108750e0c2634a6ac688),
(140, .endScan 0x6930bab04a6ac688),
(134, .endScan 0x2e0e600e94a6ac688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_584_324_290_161_ok : valid 1 (((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [584]) ++ [324]) ++ [290]) ++ [161]) t_c1064_584_324_290_161 = true := by
  simp only [t_c1064_584_324_290_161, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_584_324_290_148 : Tree := .layer 0x0 0x0 [(138, .endScan 0x0),
(137, .endScan 0x5d3023568c6ac688),
(131, .endScan 0x5d302352d46ac688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_584_324_290_148_ok : valid 1 (((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [584]) ++ [324]) ++ [290]) ++ [148]) t_c1064_584_324_290_148 = true := by
  simp only [t_c1064_584_324_290_148, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_584_324_290_146 : Tree := .layer 0x0 0x0 [(140, .endScan 0x0),
(137, .endScan 0x309a03a868d6ac688),
(133, .endScan 0x309a0a153996ac688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_584_324_290_146_ok : valid 1 (((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [584]) ++ [324]) ++ [290]) ++ [146]) t_c1064_584_324_290_146 = true := by
  simp only [t_c1064_584_324_290_146, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_584_324_290_145 : Tree := .layer 0x351a50422f46ac688 0x19e254d0482ea5e0d15840a [(140, .endScan 0x6930b9304d6ac688),
(134, .endScan 0x351a501178c6ac688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_584_324_290_145_ok : valid 1 (((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [584]) ++ [324]) ++ [290]) ++ [145]) t_c1064_584_324_290_145 = true := by
  simp only [t_c1064_584_324_290_145, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_584_324_290_140 : Tree := .layer 0x0 0x0 [(131, .endScan 0x2e130b817116ac688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_584_324_290_140_ok : valid 1 (((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [584]) ++ [324]) ++ [290]) ++ [140]) t_c1064_584_324_290_140 = true := by
  simp only [t_c1064_584_324_290_140, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_584_324_290_138 : Tree := .layer 0x0 0x0 [(133, .endScan 0x351859111996ac688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_584_324_290_138_ok : valid 1 (((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [584]) ++ [324]) ++ [290]) ++ [138]) t_c1064_584_324_290_138 = true := by
  simp only [t_c1064_584_324_290_138, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_584_324_290_137 : Tree := .layer 0x351a50428f16ac688 0x0 [(134, .endScan 0x283a60346a96ac688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_584_324_290_137_ok : valid 1 (((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [584]) ++ [324]) ++ [290]) ++ [137]) t_c1064_584_324_290_137 = true := by
  simp only [t_c1064_584_324_290_137, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_584_324_290_134 : Tree := .layer 0x0 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_584_324_290_134_ok : valid 1 (((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [584]) ++ [324]) ++ [290]) ++ [134]) t_c1064_584_324_290_134 = true := by
  simp only [t_c1064_584_324_290_134, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_584_324_290_133 : Tree := .layer 0x351a50428736ac688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_584_324_290_133_ok : valid 1 (((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [584]) ++ [324]) ++ [290]) ++ [133]) t_c1064_584_324_290_133 = true := by
  simp only [t_c1064_584_324_290_133, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_584_324_290_131 : Tree := .layer 0x351a504285e6ac688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_584_324_290_131_ok : valid 1 (((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [584]) ++ [324]) ++ [290]) ++ [131]) t_c1064_584_324_290_131 = true := by
  simp only [t_c1064_584_324_290_131, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_584_324_290 : Tree := .layer 0x0 0x150ca05d822ea5d8944c12a86502ec11752ec4a2807 [(194, t_c1064_584_324_290_194), (193, t_c1064_584_324_290_193), (176, t_c1064_584_324_290_176), (164, t_c1064_584_324_290_164), (161, t_c1064_584_324_290_161), (148, t_c1064_584_324_290_148), (146, t_c1064_584_324_290_146), (145, t_c1064_584_324_290_145), (140, t_c1064_584_324_290_140), (138, t_c1064_584_324_290_138), (137, t_c1064_584_324_290_137), (134, t_c1064_584_324_290_134), (133, t_c1064_584_324_290_133), (131, t_c1064_584_324_290_131)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_584_324_290_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [584]) ++ [324]) ++ [290]) t_c1064_584_324_290 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_c1064_584_324_290_194_ok, t_c1064_584_324_290_193_ok, t_c1064_584_324_290_176_ok, t_c1064_584_324_290_164_ok, t_c1064_584_324_290_161_ok, t_c1064_584_324_290_148_ok, t_c1064_584_324_290_146_ok, t_c1064_584_324_290_145_ok, t_c1064_584_324_290_140_ok, t_c1064_584_324_290_138_ok, t_c1064_584_324_290_137_ok, t_c1064_584_324_290_134_ok, t_c1064_584_324_290_133_ok, t_c1064_584_324_290_131_ok, Bool.and_self]

private def t_c1064_584_324_266 : Tree := .layer 0x0 0x219d4d0482ea61cd158482433a9a0905d4c39a2b090619d4d0482ea61cd1584830cea682417530e68ac241867534120ba9873456120c33a9a0905d4c39a2b09050cea246815730e6a8c2410 [(194, .layer 0x0 0xed30a86421752f0ca862057698543210ba9786543120bb4c2a19085d4bc32a18815da6150c842ea5e1950c482ed30a86421752f0ca86241 [(140, .endScan 0x0),
(137, .endScan 0x39b502e29c2ac688),
(133, .endScan 0x39b502e68c2ac688)]),
(193, .layer 0x351828dd0742ac688 0x1da6150c842ea5e1950c086ed30a86421752f0ca860257698543210ba9786543021bb4c2a19085d4bc32a18095da6150c842ea5e1950c086ed30a86421752f0ca86043 [(134, .endScan 0x5c068ee29c2ac688)]),
(176, .layer 0x0 0xecb306842174f30ac682057659834210ba7985634201bb2cc1a1085d3cc2b1a1085d9660d0842e9e6158d0086ecb306842174f30ac68421 []),
(164, .layer 0x0 0x44b3a9a0905d4c39a2b0904 [(146, .endScan 0x1512cea682417530e68ac241),
(145, .endScan 0x3118582bca32ac688),
(131, .endScan 0x3118582c7932ac688)]),
(161, .layer 0x351828e50732ac688 0x44b3a9a0905d4c39a2b0906259d4d0482ea61cd15848312cea682417530e68ac241 [(134, .endScan 0x35183b087a22ac688)]),
(134, .layer 0x0 0x0 []),
(133, .layer 0x351828e3a312ac688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_584_324_266_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [584]) ++ [324]) ++ [266]) t_c1064_584_324_266 = true := by
  simp only [t_c1064_584_324_266, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_584_324_259 : Tree := .layer 0x0 0x21d94850c2ae61d914c8430eca428615730ec8a64210 [(194, .layer 0x3396146a646ac688 0x3b4c2a19085d4bc32a18815da6150c842ea5e1950c482ed30a86421752f0ca862057698543210ba9786543120bb4c2a19085d4bc32a18815da6150c842ea5e1950c482ed30a86421752f0ca86241 [(133, .endScan 0x2b19604686c6ac688)]),
(176, .layer 0x18d1604686d6ac688 0x3b2cc1a1085d3cc2b1a1085d9660d0842e9e6158d0482ecb306842174f30ac68421 []),
(164, .layer 0x35110c458736ac688 0x1da254d0482ea5e0d158482 [(146, .endScan 0x4bb4529a0905d4bc1a2b010e8d30a1630b6ac688)]),
(162, .layer 0x33a6146a626ac688 0x7689534120ba9783456012bb44a9a0905d4bc1a2b108512eca428615730ec8a6421 [(145, .endScan 0x4bb4529a0905d4bc1a2b108433a614632a6ac688),
(133, .endScan 0x33a6146a626ac688)]),
(140, .layer 0x5d94626a192ac688 0x0 []),
(138, .layer 0x3982d66a096ac688 0x0 [(133, .endScan 0x35183b22219cac688)]),
(134, .layer 0x2b1a2c068696ac688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_584_324_259_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [584]) ++ [324]) ++ [259]) t_c1064_584_324_259 = true := by
  simp only [t_c1064_584_324_259, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_584_324_194 : Tree := .layer 0x0 0x867543210ba9786543120c33aa19085d4bc32a1890619d50c842ea5e1950c4830cea86421752f0ca86241867543210ba9786543120c33aa19085d4bc32a1890619d50c842ea5e1950c4830cea86421752f0ca86241 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_584_324_194_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [584]) ++ [324]) ++ [194]) t_c1064_584_324_194 = true := by
  simp only [t_c1064_584_324_194, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_584_324_176 : Tree := .layer 0x0 0x658734210ba7985634102b2c39a1085d3cc2b1a1085961cd0842e9e6158d0482cb0e6842174f30ac68421 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_584_324_176_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [584]) ++ [324]) ++ [176]) t_c1064_584_324_176 = true := by
  simp only [t_c1064_584_324_176, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_584_324_164 : Tree := .layer 0x0 0x19e14d0482ea5e0d158482 [(146, .layer 0x0 0x10cf2a68241752f068ac043 []),
(131, .layer 0x1d2e606a626ac688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_584_324_164_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [584]) ++ [324]) ++ [164]) t_c1064_584_324_164 = true := by
  simp only [t_c1064_584_324_164, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_584_324_162 : Tree := .layer 0x0 0x678534120ba9783456012b3c29a0905d4bc1a2b1084f0ca428615730ec8a6421 [(145, .layer 0x5c25c462d46ac688 0x10cf2a68241752f068ac421 []),
(133, .layer 0x30ba06458734ac688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_584_324_162_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [584]) ++ [324]) ++ [162]) t_c1064_584_324_162 = true := by
  simp only [t_c1064_584_324_162, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_584_324_140 : Tree := .layer 0x0 0x10cea68241752f068ac421 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_584_324_140_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [584]) ++ [324]) ++ [140]) t_c1064_584_324_140 = true := by
  simp only [t_c1064_584_324_140, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_584_324_138 : Tree := .layer 0x0 0x10cea68241752f068ac241 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_584_324_138_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [584]) ++ [324]) ++ [138]) t_c1064_584_324_138 = true := by
  simp only [t_c1064_584_324_138, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_584_324_134 : Tree := .layer 0x0 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_584_324_134_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [584]) ++ [324]) ++ [134]) t_c1064_584_324_134 = true := by
  simp only [t_c1064_584_324_134, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_584_324_131 : Tree := .layer 0x0 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_584_324_131_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [584]) ++ [324]) ++ [131]) t_c1064_584_324_131 = true := by
  simp only [t_c1064_584_324_131, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_584_324 : Tree := .layer 0x0 0x3b290a1855cc3b2299085d94850c2ae61d914c84203b290a1855cc3b2299084ace684217512eac68421 [(290, t_c1064_584_324_290), (266, t_c1064_584_324_266), (259, t_c1064_584_324_259), (194, t_c1064_584_324_194), (176, t_c1064_584_324_176), (164, t_c1064_584_324_164), (162, t_c1064_584_324_162), (140, t_c1064_584_324_140), (138, t_c1064_584_324_138), (134, t_c1064_584_324_134), (131, t_c1064_584_324_131)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_584_324_ok : valid 3 (((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [584]) ++ [324]) t_c1064_584_324 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_c1064_584_324_290_ok, t_c1064_584_324_266_ok, t_c1064_584_324_259_ok, t_c1064_584_324_194_ok, t_c1064_584_324_176_ok, t_c1064_584_324_164_ok, t_c1064_584_324_162_ok, t_c1064_584_324_140_ok, t_c1064_584_324_138_ok, t_c1064_584_324_134_ok, t_c1064_584_324_131_ok, Bool.and_self]

private def t_c1064_584_304 : Tree := .layer 0x0 0x1d58d0842ea25d58d0842eac862417512e86ca42175634210ba8975634210b3aa19085d4bc32a19085d58d0842ea25d58d0842eac684217512eac68421 [(134, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_584_304_ok : valid 3 (((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [584]) ++ [304]) t_c1064_584_304 = true := by
  simp only [t_c1064_584_304, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_584_292 : Tree := .layer 0x0 0x33a9a0905d4bc1a2b09059d4d0482ea5e0d15884219d50c842ea5e1950c842cea86421752f0ca8624167543210ba978654321099d4d0482ea61cd158482 [(274, .layer 0x0 0x433a9a0905d4c39a2b0904867534120ba9873456120c33a9a0905d4c39a2b090619d4d0482ea61cd1584830cea682417530e68ac241867534120ba98734561208ed0a86421752f0ca86421768543210ba9786543021bb42a19085d4bc32a18905da150c842ea5e1950c8430cea682417530e68ac241 [(162, .layer 0x0 0x8967534120ba9873456120c4b3a9a0905d4c39a2b0904 [(148, .endScan 0x14ed30a86421752f0ca86241),
(145, .endScan 0x3b54c2a19085d4bc32a188140c70b2e68b8ac688),
(133, .endScan 0xb919ac60bcac688)]),
(161, .layer 0x4bb56160632ac688 0x44b3a9a0905d4c39a2b0906259d4d0482ea61cd158482ed30a86421752f0ca86043 [(134, .endScan 0x6ac5d310a32ac688)]),
(134, .layer 0x0 0x0 []),
(133, .layer 0x4bb5613c212ac688 0x0 [])]),
(259, .layer 0x0 0x768534120ba9783456120bb429a0905d4bc1a2b10843b42a19085d4bc32a19085da150c842ea5e1950c482ed0a86421752f0ca86421 [(162, .layer 0x43961758c32ac688 0x7698543210ba9786543102bb4c2a19085d4bc32a18905da6150c842ea5e1950c40aed30a86421752f0ca86241 [(133, .endScan 0x62e5c15c232ac688)]),
(148, .layer 0x4dac613c292ac688 0xed30a68241752f068ac421 []),
(146, .layer 0xc55cf3a242ac688 0x1da614d0482ea5e0d15840aed30a68241752f068ac241 [(133, .endScan 0x43b5613c2c2ac688)]),
(134, .layer 0x395cf382c2ac688 0x0 [])]),
(162, .layer 0x0 0x10cea86421752f0ca86241867543210ba9786543120c33aa19085d4bc32a1890619d50c842ea5e1950c4830cea86421752f0ca86241 []),
(148, .layer 0x0 0x219d4d0482ea5e0d1588430cea68241752f068ac421 []),
(146, .layer 0x0 0x433a9a0905d4bc1a2b090619d4d0482ea5e0d1584830cea68241752f068ac241 []),
(134, .layer 0x0 0x0 []),
(131, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_584_292_ok : valid 3 (((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [584]) ++ [292]) t_c1064_584_292 = true := by
  simp only [t_c1064_584_292, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_584_262 : Tree := .layer 0x0 0xcea86421752f0ca8604367543210ba9786543210b3aa19085d4bc32a1810d9d50c842ea5e1950c842cea86421752f0ca8604367543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c086cea86421752f0ca86421 [(133, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_584_262_ok : valid 3 (((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [584]) ++ [262]) t_c1064_584_262 = true := by
  simp only [t_c1064_584_262, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_584 : Tree := .layer 0x0 0xca682417530e68ac4216534120ba98734562108329a0905d4c39a2b1084 [(560, t_c1064_584_560), (548, t_c1064_584_548), (518, t_c1064_584_518), (324, t_c1064_584_324), (304, t_c1064_584_304), (292, t_c1064_584_292), (262, t_c1064_584_262)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_584_ok : valid 4 ((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [584]) t_c1064_584 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_c1064_584_560_ok, t_c1064_584_548_ok, t_c1064_584_518_ok, t_c1064_584_324_ok, t_c1064_584_304_ok, t_c1064_584_292_ok, t_c1064_584_262_ok, Bool.and_self]

private def t_c1064_580_546_322_289 : Tree := .layer 0x410502040b36a752c28d4688 0x4ab3c1a1085d44bab1a00949567834210ba8975634012cab3c1a1085d44bab1a0096559e0d0842ea25d58d004a2559e0d0842ea25d58d004b0f2ac68421752f0ac6824143cb2a19085d4bc32a190859661d0c842ea25d950c40acb30e864217512eca86205 [(193, .endScan 0x59b5a583946a34400b3634b1728d46880175c2564e51a8d1002e789b05ca351a2005da8ae13946a344003a99ab162cd468832d4c3a19085d43cb2a188140b36a696328d4688),
(148, .endScan 0x14dc34ace51a8d1002ed46b0b2a351a2005d86ae1a546a34400bb51ab84a8d4688),
(146, .endScan 0x5cf1c689546a34426959e0d0842ea25d58d004a05d8e3607546a34400b9e38d82a8d4688),
(145, .endScan 0x59b5c583546a34426959e0d0842ea25d58d004a05d71d606546a34400b9dc7580a8d4688),
(134, .endScan 0xb36ba960a8d4688),
(133, .endScan 0xb36a7521a8d4688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_580_546_322_289_ok : valid 1 (((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [580]) ++ [546]) ++ [322]) ++ [289]) t_c1064_580_546_322_289 = true := by
  simp only [t_c1064_580_546_322_289, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_580_546_322_276 : Tree := .layer 0x0 0x25961c850c2ae25d914c48225961c850c2ae25d914c4829658721430ab8976453120cb2c390a1855c4bb22989048795634210ba9785634120a1e5950c842ea5e1950c842caf30862417512e86ca403 [(193, .endScan 0x2bb91b01da351a2152cb0e428615712ec8a624102dc14ac9da351a2152cb0e428615712ec8a62418765a943210ba7986543021c3b2d4a19085d3cc32a1810c0bb50ab8718d4688),
(164, .endScan 0x1b519570d31a8d10036a32b0ba6351a2001dc72b01ba351a20),
(161, .endScan 0x2bbb1b015a351a2005d86ae1a8c6a34400ba8d5c3918d46884d32c390a1855c4bb22989040bb51ab8518d4688),
(140, .endScan 0x17519570e31a8d10),
(137, .endScan 0x57764603746a34400bb51958598d4688),
(134, .endScan 0x0),
(133, .endScan 0xbb51956618d4688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_580_546_322_276_ok : valid 1 (((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [580]) ++ [546]) ++ [322]) ++ [276]) t_c1064_580_546_322_276 = true := by
  simp only [t_c1064_580_546_322_276, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_580_546_322_273 : Tree := .layer 0x4104c2040b9dc72b018d4688 0x8795634210ba9785634120a1e5950c842ea5e1950c842caf30862417512e86ca043 [(193, .endScan 0x173b9580e31a8d1002cd8a2c5d6351a2005d7156078c6a344196a61c850c2ae1e5914c40acb530e42861570f2c8a62058765a943210ba7986543021c3b2d4a19085d3cc32a1810c0b9dc558318d4688),
(164, .endScan 0xed464e1b6351a2004da9c9836c6a34421ea558d0842ea5e158d048204d4e458d6c6a34400cee3958298d4688),
(161, .endScan 0x5ceed6028c6a34400b9d3ac1918d46880175c7581a31a8d1002e78eb0546351a2005771d60c8c6a34400b9dc758118d4688),
(148, .endScan 0x14ca22cceb9a8d1002bb8e505c6351a2005d8e458b2c6a34400aee3958318d4688),
(146, .endScan 0x173c72a2531a8d106578a943120ba7894365102b2d4bc0921855c3ca31a80940b9e3958298d4688),
(140, .endScan 0x53a8c9c3ac6a34400bae3958198d4688),
(138, .endScan 0x5ce9ca898c6a34400b9d3958318d4688),
(137, .endScan 0x5ceeca034c6a34400b9dc728298d4688),
(134, .endScan 0xb9dd958098d4688),
(133, .endScan 0xb9dc72a218d4688),
(131, .endScan 0xa76a3270d8d4688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_580_546_322_273_ok : valid 1 (((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [580]) ++ [546]) ++ [322]) ++ [273]) t_c1064_580_546_322_273 = true := by
  simp only [t_c1064_580_546_322_273, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_580_546_322_268 : Tree := .layer 0x0 0x43cab1a1085d4bc2b1a09050f2ca86421752f0ca86421 [(193, .endScan 0xbae46c0738d468801662a962ed1a8d1002ec51b05ce351a210ecb524286156f30c8a60438765a943210ba7986543021c3b2d4a19085d3cc32a1810c0bae0a56718d4688),
(164, .endScan 0x1d4655c3746a34421ea558d0842ea5e158d04830f52ac68421752f0ac68241035c72b01ae351a20),
(161, .endScan 0x2ebb1b014e351a210ead524268156f30a6c802502ec34acd46351a2005b86959c8c6a34400bae1a56518d4688),
(148, .endScan 0x16e194ace31a8d1002dc328cdc6351a20),
(146, .endScan 0xbb0ca52e98d4688014d19585ed1a8d10),
(145, .endScan 0x2cd722c1ba351a2005d46559d0c6a34400bae1956618d4688),
(138, .endScan 0x175194a5e31a8d10),
(137, .endScan 0x5d7646035c6a34400bae1946698d4688),
(134, .endScan 0x0),
(133, .endScan 0xbae194a598d4688),
(131, .endScan 0xa7519570e8d4688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_580_546_322_268_ok : valid 1 (((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [580]) ++ [546]) ++ [322]) ++ [268]) t_c1064_580_546_322_268 = true := by
  simp only [t_c1064_580_546_322_268, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_580_546_322_265 : Tree := .layer 0x410502040b36a72ac18d4688 0x43cab1a1085d4bc2b1a09050f2ca86421752f0ca86421 [(193, .endScan 0x166d5560e31a8d1002cd8aac5c6351a2005d705193ac6a3441961ea4850c2ade25914c04b0ecb524286156f30c8a60438765a943210ba7986543021c3b2d4a19085d3cc32a1810c0b36a556318d4688),
(164, .endScan 0x3b519586b8d468843d4ab1a1085d4bc2b1a09040cee39406d8d468843d4ab1a1085d4bc2b1a090409b53956298d4688),
(161, .endScan 0x166d7560a31a8d108756a921340ab79853640128166a7563231a8d1002cd4eac646351a2005da9d5888c6a34400b36a756118d4688),
(148, .endScan 0x29b86519d6351a2005d8e558b0c6a34400bb53956218d4688),
(146, .endScan 0x2cd4e543c6351a2005d8e46076c6a34400b353956318d4688),
(145, .endScan 0x59b5c9834c6a344195e268d0482e9e24d15840a059a9c98d4c6a34400b36a726298d4688),
(140, .endScan 0x53a8cac39c6a34400b353956318d4688),
(138, .endScan 0x59b1ca874c6a34400b363956298d4688),
(134, .endScan 0xb36b956098d4688),
(133, .endScan 0xb36a72a198d4688),
(131, .endScan 0xa76a32b0b8d4688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_580_546_322_265_ok : valid 1 (((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [580]) ++ [546]) ++ [322]) ++ [265]) t_c1064_580_546_322_265 = true := by
  simp only [t_c1064_580_546_322_265, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_580_546_322_261 : Tree := .layer 0x410502040b36a72a438d4688 0x43cab1a1085d4bc2b1a09050f2ca86421752f0ca86421 [(193, .endScan 0x32190ad4c3843cdd30812a1c0b362a91738d46880175c14a4e71a8d1002e38294dce351a210ecb524286156f30c8a60438765a943210ba7986543021c3b2d4a19085d3cc32a1810c0b36a552338d4688),
(164, .endScan 0x6370ca535c6a34421ea558d0842ea5e158d04830f52ac68421752f0ac6824187a95634210ba9785634120c3d4ab1a1085d4bc2b1a090409b539522b8d4688),
(161, .endScan 0x166d7520a71a8d108756a921340ab79853640128175c34a4a71a8d1002cd4ea464e351a2005da9d4889c6a34400b36a752138d4688),
(148, .endScan 0x14dc3294e71a8d1002ed4e5418e351a2005d8e548b1c6a34400bb53952238d4688),
(146, .endScan 0x2cd4e541ce351a2005d8652935c6a34400b353952338d4688),
(145, .endScan 0x166d7220d71a8d1002e34654e8e351a2005d70ca931c6a34400b36a7222b8d4688),
(140, .endScan 0x5988cab98d6a34400bae194a4b8d4688),
(138, .endScan 0xb3639522b8d4688),
(137, .endScan 0x53b1ca095d6a34400b36a72a0b8d4688),
(134, .endScan 0xb36b9520b8d4688),
(131, .endScan 0xb8dc3294b8d4688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_580_546_322_261_ok : valid 1 (((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [580]) ++ [546]) ++ [322]) ++ [261]) t_c1064_580_546_322_261 = true := by
  simp only [t_c1064_580_546_322_261, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_580_546_322_193 : Tree := .layer 0xb36a552c68d4688 0x3b2cc10a1855bcc3229810dd96610c842e9e61950c086ecb308642174f30ca86043 [(146, .endScan 0x3b2c54a18905d3cc21b289040b9e28d82e8d4688),
(140, .endScan 0xbae0a564e8d4688),
(138, .endScan 0xb362a962e8d4688),
(134, .endScan 0xb36aa960e8d4688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_580_546_322_193_ok : valid 1 (((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [580]) ++ [546]) ++ [322]) ++ [193]) t_c1064_580_546_322_193 = true := by
  simp only [t_c1064_580_546_322_193, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_580_546_322_164 : Tree := .layer 0x0 0x12f0ac68421752f0ac682419785634210ba9785634120cbc2b1a1085d4bc2b1a09065e158d0842ea5e158d04832f0ac68421752f0ac68241 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_580_546_322_164_ok : valid 1 (((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [580]) ++ [546]) ++ [322]) ++ [164]) t_c1064_580_546_322_164 = true := by
  simp only [t_c1064_580_546_322_164, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_580_546_322_161 : Tree := .layer 0xb36a752c28d4688 0x7569821340ab79853640128 [(148, .endScan 0x3b2c54a18905d3cc21b290840bb51ab84a8d4688),
(146, .endScan 0x3b2c54a18905d3cc21b289040b9e38d82a8d4688),
(140, .endScan 0xbae1a564a8d4688),
(134, .endScan 0xb36ba960a8d4688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_580_546_322_161_ok : valid 1 (((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [580]) ++ [546]) ++ [322]) ++ [161]) t_c1064_580_546_322_161 = true := by
  simp only [t_c1064_580_546_322_161, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_580_546_322_148 : Tree := .layer 0x0 0x0 [(138, .endScan 0x0),
(137, .endScan 0xbb51958598d4688),
(131, .endScan 0xa6e194ace8d4688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_580_546_322_148_ok : valid 1 (((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [580]) ++ [546]) ++ [322]) ++ [148]) t_c1064_580_546_322_148 = true := by
  simp only [t_c1064_580_546_322_148, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_580_546_322_146 : Tree := .layer 0x0 0x0 [(140, .endScan 0x0),
(137, .endScan 0xa7519585e8d4688),
(133, .endScan 0xb9e391a258d4688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_580_546_322_146_ok : valid 1 (((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [580]) ++ [546]) ++ [322]) ++ [146]) t_c1064_580_546_322_146 = true := by
  simp only [t_c1064_580_546_322_146, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_580_546_322_145 : Tree := .layer 0xb9dc72b018d4688 0x0 [(140, .endScan 0xbae3958198d4688),
(138, .endScan 0xb9d3958318d4688),
(134, .endScan 0xb36b9160d8d4688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_580_546_322_145_ok : valid 1 (((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [580]) ++ [546]) ++ [322]) ++ [145]) t_c1064_580_546_322_145 = true := by
  simp only [t_c1064_580_546_322_145, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_580_546_322_140 : Tree := .layer 0x0 0x0 [(131, .endScan 0xa7519570e8d4688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_580_546_322_140_ok : valid 1 (((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [580]) ++ [546]) ++ [322]) ++ [140]) t_c1064_580_546_322_140 = true := by
  simp only [t_c1064_580_546_322_140, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_580_546_322_138 : Tree := .layer 0x0 0x0 [(133, .endScan 0xb3639521d8d4688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_580_546_322_138_ok : valid 1 (((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [580]) ++ [546]) ++ [322]) ++ [138]) t_c1064_580_546_322_138 = true := by
  simp only [t_c1064_580_546_322_138, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_580_546_322_137 : Tree := .layer 0xb36a72ac18d4688 0x0 [(134, .endScan 0xb9dd9180d8d4688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_580_546_322_137_ok : valid 1 (((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [580]) ++ [546]) ++ [322]) ++ [137]) t_c1064_580_546_322_137 = true := by
  simp only [t_c1064_580_546_322_137, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_580_546_322_134 : Tree := .layer 0x0 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_580_546_322_134_ok : valid 1 (((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [580]) ++ [546]) ++ [322]) ++ [134]) t_c1064_580_546_322_134 = true := by
  simp only [t_c1064_580_546_322_134, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_580_546_322_133 : Tree := .layer 0xb36a72a438d4688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_580_546_322_133_ok : valid 1 (((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [580]) ++ [546]) ++ [322]) ++ [133]) t_c1064_580_546_322_133 = true := by
  simp only [t_c1064_580_546_322_133, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_580_546_322_131 : Tree := .layer 0xa76a32ae18d4688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_580_546_322_131_ok : valid 1 (((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [580]) ++ [546]) ++ [322]) ++ [131]) t_c1064_580_546_322_131 = true := by
  simp only [t_c1064_580_546_322_131, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_580_546_322 : Tree := .layer 0x0 0x3c2b1a1085d4bc2b1a0904f0ca86421752f0ca86421010c861d94262e9d88550c2cb0e864217512eca86241 [(289, t_c1064_580_546_322_289), (276, t_c1064_580_546_322_276), (273, t_c1064_580_546_322_273), (268, t_c1064_580_546_322_268), (265, t_c1064_580_546_322_265), (261, t_c1064_580_546_322_261), (193, t_c1064_580_546_322_193), (164, t_c1064_580_546_322_164), (161, t_c1064_580_546_322_161), (148, t_c1064_580_546_322_148), (146, t_c1064_580_546_322_146), (145, t_c1064_580_546_322_145), (140, t_c1064_580_546_322_140), (138, t_c1064_580_546_322_138), (137, t_c1064_580_546_322_137), (134, t_c1064_580_546_322_134), (133, t_c1064_580_546_322_133), (131, t_c1064_580_546_322_131)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_580_546_322_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [580]) ++ [546]) ++ [322]) t_c1064_580_546_322 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_c1064_580_546_322_289_ok, t_c1064_580_546_322_276_ok, t_c1064_580_546_322_273_ok, t_c1064_580_546_322_268_ok, t_c1064_580_546_322_265_ok, t_c1064_580_546_322_261_ok, t_c1064_580_546_322_193_ok, t_c1064_580_546_322_164_ok, t_c1064_580_546_322_161_ok, t_c1064_580_546_322_148_ok, t_c1064_580_546_322_146_ok, t_c1064_580_546_322_145_ok, t_c1064_580_546_322_140_ok, t_c1064_580_546_322_138_ok, t_c1064_580_546_322_137_ok, t_c1064_580_546_322_134_ok, t_c1064_580_546_322_133_ok, t_c1064_580_546_322_131_ok, Bool.and_self]

private def t_c1064_580_546_321_274 : Tree := .layer 0x4104c2040b9eb15c418d4688 0x25961c850c2ae25d914c04a4b2c390a1855c4bb22980949658721430ab8976453012cb2c390a1855c4bb22980950f2ac68421752f0ac682418795634210ba9785634120c3cb2a19085d4bc32a190861e5950c842ea5e1950c842caf30862417512e86ca241 [(161, .endScan 0x2e7adc4446351a210f52ac68421752f0ac6824102ed65cc146351a20057acb88c8c6a34400b9eb2e2118d4688),
(140, .endScan 0x59a859998d6a34400bb58ae6098d4688),
(138, .endScan 0x5cf457034c6a34400b9e8ae2298d4688),
(134, .endScan 0xb9eaae2218d4688),
(133, .endScan 0xb9eb15c098d4688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_580_546_321_274_ok : valid 1 (((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [580]) ++ [546]) ++ [321]) ++ [274]) t_c1064_580_546_321_274 = true := by
  simp only [t_c1064_580_546_321_274, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_580_546_321_268 : Tree := .layer 0x410442040a75316ac68d4688 0x8795634210ba9785634120c3cab1a1085d4bc2b1a09061e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(161, .endScan 0x29d4eac45a351a210f52ac68421752f0ac68241029c66ac55a351a2005d4cd582b46a34400a753356168d4688),
(148, .endScan 0x174a15cce31a8d1076589a34120ba7893456021bb2c4d1a0905d3c49a2b09040ba98b560e8d4688),
(146, .endScan 0x29c62d43ba351a2005dac558c4c6a34400a718b562e8d4688),
(145, .endScan 0x29d4aac4da351a20053ac5583b46a34400a753156368d4688),
(138, .endScan 0x53ac5a86746a34400a758b560e8d4688),
(137, .endScan 0x53a95989746a34400a7531662e8d4688),
(134, .endScan 0xa752b56268d4688),
(133, .endScan 0xa75316a1e8d4688),
(131, .endScan 0xbb4a15cc98d4688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_580_546_321_268_ok : valid 1 (((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [580]) ++ [546]) ++ [321]) ++ [268]) t_c1064_580_546_321_268 = true := by
  simp only [t_c1064_580_546_321_268, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_580_546_321_266 : Tree := .layer 0x410442040a76b16ac18d4688 0x8795634210ba9785634120c3cab1a1085d4bc2b1a09061e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(161, .endScan 0xa76bab1118d468843d4ab1a1085d4bc2b1a09061ea558d0842ea5e158d048205dacd5828c6a34400a76b356118d4688),
(148, .endScan 0xa740ae6758d468832bc4d1a0905d3c49a2b010c0bb58b56098d4688),
(146, .endScan 0x14ed16a1d31a8d1076589a34120ba7893456012bb2c4d1a0905d3c49a2b10840a768b56298d4688),
(145, .endScan 0x29daaac4c6351a2005d8c59836c6a34400a76b156318d4688),
(140, .endScan 0x59a859998d6a34400a758b56318d4688),
(137, .endScan 0x53b559894c6a34400a76b166298d4688),
(134, .endScan 0xa76ab56218d4688),
(133, .endScan 0xa76b16a198d4688),
(131, .endScan 0xb8e815ccd8d4688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_580_546_321_266_ok : valid 1 (((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [580]) ++ [546]) ++ [321]) ++ [266]) t_c1064_580_546_321_266 = true := by
  simp only [t_c1064_580_546_321_266, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_580_546_321_262 : Tree := .layer 0x4104c2040b9e951d01ad4688 0x8795634210ba9785634120c3cab1a1085d4bc2b1a09061e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(161, .endScan 0x21ea558d0842ea5e158d04830f52ac68421752f0ac6824187a95634210ba9785634120c3d4ab1a1085d4bc2b1a09040b9e94e811ad4688),
(148, .endScan 0x15e97521631a8d1002e9aaac187351a20057a23a0b8d6a34400af4a8e831ad4688),
(146, .endScan 0x171d54c1995a8d1002e7aa30686b51a2005daa3a070d6a34400b9ea8e821ad4688),
(145, .endScan 0x2e7a2d0526b51a2005da55a064d6a34400b9e956809ad4688),
(140, .endScan 0x5da5d484cc6a34400bb4a8e819ad4688),
(138, .endScan 0x5cf447094d6a34400b9e88e829ad4688),
(137, .endScan 0xb9e951831ad4688),
(133, .endScan 0xb9e951c21ad4688),
(131, .endScan 0xb9d9b1a118d4688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_580_546_321_262_ok : valid 1 (((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [580]) ++ [546]) ++ [321]) ++ [262]) t_c1064_580_546_321_262 = true := by
  simp only [t_c1064_580_546_321_262, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_580_546_321_161 : Tree := .layer 0xa76a66ac28d4688 0x12f0ac68421752f0ac682419785634210ba9785634120cbc2b1a1085d4bc2b1a09065e158d0842ea5e158d04832f0ac68421752f0ac68241 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_580_546_321_161_ok : valid 1 (((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [580]) ++ [546]) ++ [321]) ++ [161]) t_c1064_580_546_321_161 = true := by
  simp only [t_c1064_580_546_321_161, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_580_546_321_148 : Tree := .layer 0xbb5316ac18d4688 0x0 [(138, .endScan 0xaf18ae22e8d4688),
(137, .endScan 0xbb53166298d4688),
(131, .endScan 0xa74a15cce8d4688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_580_546_321_148_ok : valid 1 (((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [580]) ++ [546]) ++ [321]) ++ [148]) t_c1064_580_546_321_148 = true := by
  simp only [t_c1064_580_546_321_148, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_580_546_321_146 : Tree := .layer 0xa76316ac58d4688 0x0 [(140, .endScan 0xa718b56358d4688),
(137, .endScan 0xb9eb152318d4688),
(133, .endScan 0xa76316a1d8d4688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_580_546_321_146_ok : valid 1 (((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [580]) ++ [546]) ++ [321]) ++ [146]) t_c1064_580_546_321_146 = true := by
  simp only [t_c1064_580_546_321_146, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_580_546_321_145 : Tree := .layer 0xa76a62ac68d4688 0x0 [(140, .endScan 0xbb1b1660d8d4688),
(138, .endScan 0xa76b1560e8d4688),
(134, .endScan 0xa76a556268d4688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_580_546_321_145_ok : valid 1 (((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [580]) ++ [546]) ++ [321]) ++ [145]) t_c1064_580_546_321_145 = true := by
  simp only [t_c1064_580_546_321_145, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_580_546_321_140 : Tree := .layer 0xa75316ac68d4688 0x0 [(131, .endScan 0xa74a1670ead4688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_580_546_321_140_ok : valid 1 (((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [580]) ++ [546]) ++ [321]) ++ [140]) t_c1064_580_546_321_140 = true := by
  simp only [t_c1064_580_546_321_140, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_580_546_321_138 : Tree := .layer 0xa76b16ac18d4688 0x0 [(133, .endScan 0xa76b16a198d4688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_580_546_321_138_ok : valid 1 (((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [580]) ++ [546]) ++ [321]) ++ [138]) t_c1064_580_546_321_138 = true := by
  simp only [t_c1064_580_546_321_138, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_580_546_321_137 : Tree := .layer 0xa76a62cc58d4688 0x0 [(134, .endScan 0xa76a566258d4688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_580_546_321_137_ok : valid 1 (((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [580]) ++ [546]) ++ [321]) ++ [137]) t_c1064_580_546_321_137 = true := by
  simp only [t_c1064_580_546_321_137, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_580_546_321_134 : Tree := .layer 0xa76a56ac48d4688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_580_546_321_134_ok : valid 1 (((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [580]) ++ [546]) ++ [321]) ++ [134]) t_c1064_580_546_321_134 = true := by
  simp only [t_c1064_580_546_321_134, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_580_546_321_133 : Tree := .layer 0xa76a62d438d4688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_580_546_321_133_ok : valid 1 (((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [580]) ++ [546]) ++ [321]) ++ [133]) t_c1064_580_546_321_133 = true := by
  simp only [t_c1064_580_546_321_133, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_580_546_321_131 : Tree := .layer 0xb8e942b998d4688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_580_546_321_131_ok : valid 1 (((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [580]) ++ [546]) ++ [321]) ++ [131]) t_c1064_580_546_321_131 = true := by
  simp only [t_c1064_580_546_321_131, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_580_546_321 : Tree := .layer 0x0 0x3c2b1a1085d4bc2b1a0905e158d0842ea5e158d0482f0ca86421752f0ca86421786543210ba9786543210832c390a1855c4bb229810d961d0c842ea25d950c086cb0e864217512eca86043 [(274, t_c1064_580_546_321_274), (268, t_c1064_580_546_321_268), (266, t_c1064_580_546_321_266), (262, t_c1064_580_546_321_262), (161, t_c1064_580_546_321_161), (148, t_c1064_580_546_321_148), (146, t_c1064_580_546_321_146), (145, t_c1064_580_546_321_145), (140, t_c1064_580_546_321_140), (138, t_c1064_580_546_321_138), (137, t_c1064_580_546_321_137), (134, t_c1064_580_546_321_134), (133, t_c1064_580_546_321_133), (131, t_c1064_580_546_321_131)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_580_546_321_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [580]) ++ [546]) ++ [321]) t_c1064_580_546_321 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_c1064_580_546_321_274_ok, t_c1064_580_546_321_268_ok, t_c1064_580_546_321_266_ok, t_c1064_580_546_321_262_ok, t_c1064_580_546_321_161_ok, t_c1064_580_546_321_148_ok, t_c1064_580_546_321_146_ok, t_c1064_580_546_321_145_ok, t_c1064_580_546_321_140_ok, t_c1064_580_546_321_138_ok, t_c1064_580_546_321_137_ok, t_c1064_580_546_321_134_ok, t_c1064_580_546_321_133_ok, t_c1064_580_546_321_131_ok, Bool.and_self]

private def t_c1064_580_546_276 : Tree := .layer 0x0 0xf0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba97865432108 [(266, .layer 0x0 0x12f0ac684217530eac6824125e158d0842ea61d58d04832f0ac684217530eac682419658743120ba8974365210cb2c3a18905d44ba1b290861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(134, .endScan 0x0),
(133, .endScan 0xbb41566652d4688)]),
(265, .layer 0x610882080ba6a32b0b2d4688 0x9658743120ba8974365201a5961d0c482ea25d0d948072cb0e862417512e86ca4039658743120ba8974365201cb2c3a18905d44ba1b2900e1e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(134, .endScan 0xbb53166252d4688),
(131, .endScan 0xba6a32b0b2d4688)]),
(259, .layer 0x810882080a65c32959cd4688 0x21e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(146, .endScan 0x14cc3295d39a8d108657a943120ba7894365102c32bd4a18905d3c4a1b289040a66194ae9cd4688),
(145, .endScan 0x15ea66a2159a8d10879a5634210ba9785634120c32bd4a18905d3c4a1b2810c0a65c32ae1cd4688),
(140, .endScan 0xb2e194ac9cd4688),
(138, .endScan 0x53a08ae74e6a34400a74115ce9cd4688),
(137, .endScan 0x57669883566a34400a65c328e9cd4688),
(134, .endScan 0xaecd31a0acd4688),
(133, .endScan 0xa65c32959cd4688)]),
(146, .layer 0x0 0x195e610c482e9e250d9440acaf308624174f1286ca241 [(133, .endScan 0xba9994a1e2d4688)]),
(145, .layer 0xba6a3270d2d4688 0x1e2558d0842ea5e158d0482caf308624174f1286ca043 [(134, .endScan 0xbb53156262d4688)]),
(140, .layer 0x0 0x0 [(131, .endScan 0xb3519570e2d4688)]),
(138, .layer 0x0 0x12f0ac68421752f0ac68241 []),
(137, .layer 0xba6a32b0b2d4688 0x0 [(134, .endScan 0xbb53166252d4688)]),
(134, .layer 0x0 0x0 []),
(133, .layer 0xbae3329432d4688 0x0 []),
(131, .layer 0xba6a32ae12d4688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_580_546_276_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [580]) ++ [546]) ++ [276]) t_c1064_580_546_276 = true := by
  simp only [t_c1064_580_546_276, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_580_546_274 : Tree := .layer 0x0 0xf0ac68421752f0ac682411e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba97865432108 [(268, .layer 0x0 0x12f0ac684217530eac6824125e158d0842ea61d58d04832f0ac684217530eac682419658743120ba8974365120c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(134, .endScan 0x0),
(133, .endScan 0xbb5115c598d4688)]),
(265, .layer 0x4104c2040b9eb22a462d4688 0x12acf0682417512e68ac02521e558d0842ea5e158d0482cb30e86241750f286ca2056598743120ba8794365102c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(134, .endScan 0xb9eb5180e8d4688),
(133, .endScan 0xb9eb22a0e2d4688)]),
(261, .layer 0x410442040a76322d43ad4688 0x21e558d0842ea5e158d048243cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(145, .endScan 0x16697220d79a8d10987a5634210ba9785634120c3cd2b1a1085d4bc2b1a09040a76322a33ad4688),
(140, .endScan 0x5988ab398d6a34400bb5915c0b2d4688),
(137, .endScan 0x5ce6c883656a34400a76322c2bad4688),
(134, .endScan 0xb34b9520bcd4688),
(131, .endScan 0xb8ea22b8b8d4688)]),
(145, .layer 0xa76322ac6ad4688 0x21e558d0842ea5e158d0482f12ac68421752f0ac68241 [(134, .endScan 0xb34b9160dcd4688)]),
(140, .layer 0x0 0x12f0ac68421752f0ac68241 []),
(137, .layer 0xa76322cc5ad4688 0x0 [(134, .endScan 0xb9eb5180e8d4688)]),
(134, .layer 0x0 0x0 []),
(133, .layer 0xa76322d43ad4688 0x0 []),
(131, .layer 0xb8ea22b998d4688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_580_546_274_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [580]) ++ [546]) ++ [274]) t_c1064_580_546_274 = true := by
  simp only [t_c1064_580_546_274, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_580_546_273 : Tree := .layer 0x0 0xf0ac68421752f0ac68241785634210ba9785634120bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba97865432109e158d0842ea61d58d0482f0ac684217530eac68241 [(262, .layer 0x410502040b34d722c1ad4688 0x21e558d0842ea5e158d04830f2ac68421752f0ac682418796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(137, .endScan 0xb34d72609ad4688),
(133, .endScan 0xb34d72219ad4688),
(131, .endScan 0xb9ea66a142d4688)]),
(137, .layer 0xa76a644c5cd4688 0x12f0ac68421752f0ac68241 []),
(134, .layer 0xb9e96ad012d4688 0x0 []),
(133, .layer 0xa76a64543cd4688 0x0 []),
(131, .layer 0xb8e944599ad4688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_580_546_273_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [580]) ++ [546]) ++ [273]) t_c1064_580_546_273 = true := by
  simp only [t_c1064_580_546_273, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_580_546_262 : Tree := .layer 0x0 0x21d58d0842ea61d58d0482786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 [(133, .layer 0xb9e96a3842d4688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_580_546_262_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [580]) ++ [546]) ++ [262]) t_c1064_580_546_262 = true := by
  simp only [t_c1064_580_546_262, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_580_546_261 : Tree := .layer 0x0 0xf0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 [(131, .layer 0xb8e9445716d4688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_580_546_261_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [580]) ++ [546]) ++ [261]) t_c1064_580_546_261 = true := by
  simp only [t_c1064_580_546_261, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_580_546 : Tree := .layer 0x0 0xeac684217530eac682411d58d0842ea61d58d0482eac684217530eac6824175634210ba9875634120875634210ba9875634120bab1a1085d4c3ab1a0905d58d0842ea61d58d048232ba19085d44bb2a19085d58d0842ea61d58d0482864e2ca13750ec4a2807 [(322, t_c1064_580_546_322), (321, t_c1064_580_546_321), (276, t_c1064_580_546_276), (274, t_c1064_580_546_274), (273, t_c1064_580_546_273), (262, t_c1064_580_546_262), (261, t_c1064_580_546_261)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_580_546_ok : valid 3 (((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [580]) ++ [546]) t_c1064_580_546 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_c1064_580_546_322_ok, t_c1064_580_546_321_ok, t_c1064_580_546_276_ok, t_c1064_580_546_274_ok, t_c1064_580_546_273_ok, t_c1064_580_546_262_ok, t_c1064_580_546_261_ok, Bool.and_self]

private def t_c1064_580_522_322 : Tree := .layer 0x0 0x10eca428615730ec8a6421876521430ab9876453210c3b290a1855cc3b22990843b2c1a1085d3cc2b1a1084f0ca86421752f0ca864210cb0e864217512eca86205658743210ba8976543120b2c3a19085d44bb2a18815961d0c842ea25d950c482cb0e864217512eca86241 [(268, .layer 0x0 0x12cb0e864217512eca86241943218765098ba76213540ca190c3b284c5d3b109aa065e158d0482ea61cd1584832f0ac682417530e68ac2419658743210ba8976543120cbc2b1a0905d4c39a2b09052cb0e864217512eca8624143b2c9a1085d3cc2b1a10850f2ca86421752f0ca86421 [(193, .endScan 0xa943218765098ba76213540d4b2c3a19085d44bb2a189061d96a50c842e9e61950c08752cb0e864217512eca862418765a943210ba7986543021c3b2d4a19085d3cc32a1810c076e3a10ae8d4688),
(164, .endScan 0x2a50c861d94262e9d884d5030ecb526842174f30ac6840302e22a31e7a551a20),
(161, .endScan 0x13486430eca13174ec426a81a9658743210ba8976543120cd3c2b1a0905d4c39a2b09040d1d371615994688)]),
(265, .layer 0x8108c2040775c6e8118d4688 0x12acf0682417512e68ac0252559e0d0482ea25cd15804b2acf0682417512e68ac0259567834120ba8973456012cab3c1a0905d44b9a2b0096559e048d02ae25cd51804a43b2c9a1085d3cc2b1a10850f2ca86421752f0ca86421 [(193, .endScan 0x3baed0234c6a34400b9d3a04e999468832d4c3a19085d43cb2a1881596a61d0c842ea1e5950c40acb530e86421750f2ca8620565a98743210ba8796543102b2d4c3a19085d43cb2a188140775c740a98d4688),
(164, .endScan 0x175c6e81331a8d1002eb8dc1466351a2005d4dd02ccc6a34400bae3740998d4688),
(162, .endScan 0x2cd4d583c6351a210ecb526842174f30ac682419a567834120ba8973456012cd43b290a1855cc3b229908407763740a98d4688),
(134, .endScan 0x775d740898d4688),
(133, .endScan 0xa73c2e899954688)]),
(261, .layer 0x8108c2080775c2e8d1854688 0x130eca428615730ec8a64219876521430ab9876453210cc3b290a1855cc3b229908443b2c9a1085d3cc2b1a10850f2ca86421752f0ca86421 [(193, .endScan 0xc8642b530e10f374c204a878765a943210ba7986543021c3b2d4a19085d3cc32a180961d96a50c842e9e61950c0870ecb528642174f30ca860258765a943210ba7986543021c3b2d4a19085d3cc32a1810c0775c346a9854688),
(164, .endScan 0x2eb85d1a66151a210ecb526842174f30ac6840302eb85cd466151a2005d45d1accc2a34400bae174699854688),
(162, .endScan 0x8765a934210ba7985634102c3b2d49a1085d3cc2b1a090407761735298546884d43b290a1855cc3b229908407761746a9854688),
(161, .endScan 0x2cd8dcc346551a210ecb526842174f30ac680439a876521430ab9876453210cd43b290a1855cc3b22990840b362ee611954688),
(140, .endScan 0x3d48ba354cca34400d29756629994688),
(137, .endScan 0x696ea8839c6a34400775c2e899854688),
(134, .endScan 0xb36356619954688),
(131, .endScan 0x775c2e8d1854688)]),
(193, .layer 0x775c742158d4688 0x1d96610c842e9e61950c086ecb308642174f30ca860257659843210ba7986543021bb2cc219085d3cc32a18095d96610c842e9e61950c086ecb308642174f30ca86043 [(134, .endScan 0xb36ab160d8d4688)]),
(164, .layer 0x0 0x3b2cc1a1085d3cc2b1a100c [(146, .endScan 0xecb5306842174f30ac68421),
(145, .endScan 0xbb11518f3954688),
(131, .endScan 0xbae3742138d4688)]),
(162, .layer 0x0 0x7659834210ba7985634102bb2cc1a1085d3cc2b1a090512eca428615730ec8a6421 [(145, .endScan 0x3b2d4c1a1085d3cc2b1a081407ad37380a994688),
(133, .endScan 0xb3535621e8d4688)]),
(161, .layer 0xb36a6e2c28d4688 0x3b2cc1a1085d3cc2b1a010e25d94850c2ae61d914c84312eca428615730ec8a6421 [(134, .endScan 0xb36b7160a8d4688)]),
(140, .layer 0x0 0x12f0ac68241752f068ac241 []),
(137, .layer 0x775c6e8118d4688 0x0 [(134, .endScan 0xc6ab5e819994688)]),
(134, .layer 0x0 0x0 []),
(133, .layer 0xa73c2e853954688 0x0 []),
(131, .layer 0x775c6e8428d4688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_580_522_322_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [580]) ++ [522]) ++ [322]) t_c1064_580_522_322 = true := by
  simp only [t_c1064_580_522_322, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_580_522_321 : Tree := .layer 0x0 0xf0ac68241752f068ac241876521430ab9876453210c3b290a1855cc3b22990861d94850c2ae61d914c8421d960d0842e9e6158d0842f0ca86421752f0ca86421786543210ba97865432109961d0c842ea25d950c086cb0e864217512eca86025658743210ba8976543021b2c3a19085d44bb2a18095961d0c842ea25d950c086cb0e864217512eca86043 [(262, .layer 0x810842040a75d1ea13854688 0x21e558d0482ea5e0d15848330eca428615730ec8a64219876521430ab9876453210cc3b290a1855cc3b229908443b2c9a1085d3cc2b1a10861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(164, .endScan 0xeba3d42ae151a210ecb526842174f30ac6840300eba3a16ae151a2001d73d4295c2a344003ae8f50ab854688),
(162, .endScan 0x166bb560a70a8d108765a934210ba7985634102c3b2d49a1085d3cc2b1a09040b35d991538546884d43b290a1855cc3b22990840b35dab213854688),
(161, .endScan 0x10ecb526842174f30ac680439a876521430ab9876453210cd43b290a1855cc3b22990840a75d3509b854688),
(137, .endScan 0xa75d1e0ab854688),
(133, .endScan 0xb355b560b854688),
(131, .endScan 0xa75d1ea13854688)]),
(164, .layer 0xbae82e653854688 0x3b2cc1a1085d3cc2b1a100c [(146, .endScan 0x3b2d4c1a1085d3cc2b1a10840bae1732a3854688),
(145, .endScan 0xbae82b2b3854688),
(131, .endScan 0xbae82e653854688)]),
(162, .layer 0xb9d81dc56854688 0x7659834210ba7985634102bb2cc1a1085d3cc2b1a090512eca428615730ec8a6421 [(145, .endScan 0x3b2d4c1a1085d3cc2b1a08140b9d8162ee854688),
(133, .endScan 0xb9d81dc8e854688)]),
(161, .layer 0x775d06655854688 0x3b2cc1a1085d3cc2b1a010e25d94850c2ae61d914c84312eca428615730ec8a6421 [(134, .endScan 0xb355ab21e854688)]),
(137, .layer 0x775d05c53854688 0x12f0ac68241752f068ac241 []),
(134, .layer 0xa75d1ea13854688 0x0 []),
(133, .layer 0x775d05cd1854688 0x0 []),
(131, .layer 0xa75d1bd42854688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_580_522_321_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [580]) ++ [522]) ++ [321]) t_c1064_580_522_321 = true := by
  simp only [t_c1064_580_522_321, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_580_522_292 : Tree := .layer 0x0 0x3c2b1a0905d4bc1a2b0905e158d0482ea5e0d1584820786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca8642132c39a1085d44bab1a100c [(274, .layer 0x0 0x2559e10c482ea25d0d944824b2c39a1085d44bab1a10865961cd0842ea25d58d08432acf0862417512e86ca2419567843120ba8974365120cb2c39a1085d44bab1a10865961cd0842ea25d58d08430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8432cb0e684217512eac68421 [(134, .endScan 0x0),
(133, .endScan 0xd651952e1794688)]),
(273, .layer 0x210882080d6523231d794688 0x9658734210ba8975634201a5961cd0842ea25d58d08072cb0e684217512eac684036597843120ba8794365021b2cbc218905d43ca1b2810e5961cd0842ea25d58d08072cb0e684217512eac684038796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(134, .endScan 0xba5d958096d4688),
(131, .endScan 0xba5c32b19654688)]),
(259, .layer 0x8108c2040d6e8653826d4688 0x43cab1a0905d4bc1a2b09061e558d0482ea5e0d15848208796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(162, .endScan 0x5d30ba33532a34421d96a4d0842e9e6158d040b0ecb526842174f30ac682418657a934210ba7895634102c32bd49a1085d3c4ab1a09040d7413566a654688),
(161, .endScan 0x10c85966a1c21e6e894418d30ecb526842174f30ac680438657a934210ba7895634012c32bd49a1085d3c4ab1a010c0d6e861c2a6d4688),
(148, .endScan 0x43b2d4a18905d3cc21b2900c0b74329c326d4688),
(146, .endScan 0x175c25ccc4ca8d108765a943120ba7984365102c3b2d4a18905d3cc21b289040d6e329c226d4688),
(145, .endScan 0xbae9290726d468843b2d4a18905d3cc21b2810c0d6e865c0a6d4688),
(134, .endScan 0xd6e929c0a6d4688),
(133, .endScan 0xbae825cca654688)]),
(162, .layer 0x0 0x12f0ac24681572f06a8c2417659834210ba7985634102bb2cc1a1085d3cc2b1a090595e60d0842e9e2558d040acaf306842174f12ac68241 []),
(161, .layer 0xd6523531a794688 0x3b2cc1a1085d3cc2b1a010d95e60d0842e9e2558d004acaf306842174f12ac68043 [(134, .endScan 0xba5d8d80a6d4688)]),
(148, .layer 0x0 0x25e194850c2ae5e1914c842ecb308624174f3086ca403 []),
(146, .layer 0x0 0x4bc2b1a0905d4bc1a2b0905d96610c482e9e610d9440aecb308624174f3086ca241 []),
(145, .layer 0xd6523231d794688 0xecb308624174f3086ca043 [(134, .endScan 0xbb595180e6d4688)]),
(134, .layer 0x0 0x0 []),
(133, .layer 0xd65232a5c794688 0x0 []),
(131, .layer 0xba5c3294b654688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_580_522_292_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [580]) ++ [522]) ++ [292]) t_c1064_580_522_292 = true := by
  simp only [t_c1064_580_522_292, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_580_522_289 : Tree := .layer 0x0 0x21d5848d02ae61cd5184823c2b1a0905d4bc1a2b0905e158d0482ea5e0d158482785634120ba9783456120bc2b1a0905d4bc1a2b0905e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca8642132c39a1085d44bab1a010d59e10c482ea25d0d9440acb0e684217512eac68043 [(262, .layer 0x810482040b355a5643c54688 0x130eac246815730e6a8c24143cab1a0905d4bc1a2b09061e558d0482ea5e0d1584828795634120ba9783456120c3cab1a0905d4bc1a2b09061e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(145, .endScan 0x43b2d4a18905d3cc21b2810c0b355a322bc54688),
(133, .endScan 0xb355a560bc54688)]),
(145, .layer 0xb9dd04c5d454688 0x25e158d0482ea5e0d158482ecb308624174f3086ca043 []),
(134, .layer 0xa75d26a13654688 0x0 []),
(133, .layer 0x775d04cd1a54688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_580_522_289_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [580]) ++ [522]) ++ [289]) t_c1064_580_522_289 = true := by
  simp only [t_c1064_580_522_289, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_580_522_262 : Tree := .layer 0x0 0x21d58d0482ea61cd158482786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 [(133, .layer 0xb355a6ac1654688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_580_522_262_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [580]) ++ [522]) ++ [262]) t_c1064_580_522_262 = true := by
  simp only [t_c1064_580_522_262, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_580_522_261 : Tree := .layer 0x0 0xf0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 [(131, .layer 0xb9dd04772254688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_580_522_261_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [580]) ++ [522]) ++ [261]) t_c1064_580_522_261 = true := by
  simp only [t_c1064_580_522_261, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_580_522 : Tree := .layer 0x0 0x3ab1a0905d4c39a2b090475634120ba9873456120bab1a0905d4c39a2b0905d58d0482ea61cd158482eac682417530e68ac24175634120ba98734561209d5848d02ae61cd51848265734210ba89756342108cae864217512eca86421 [(322, t_c1064_580_522_322), (321, t_c1064_580_522_321), (292, t_c1064_580_522_292), (289, t_c1064_580_522_289), (262, t_c1064_580_522_262), (261, t_c1064_580_522_261)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_580_522_ok : valid 3 (((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [580]) ++ [522]) t_c1064_580_522 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_c1064_580_522_322_ok, t_c1064_580_522_321_ok, t_c1064_580_522_292_ok, t_c1064_580_522_289_ok, t_c1064_580_522_262_ok, t_c1064_580_522_261_ok, Bool.and_self]

private def t_c1064_580_515_322 : Tree := .layer 0x0 0x10eca428615730ec8a6421876521430ab9876453210c3b290a1855cc3b22990843b2c1a1085d3cc2b1a1084f0ca86421752f0ca8642132c3a19085d44bb2a18815961d0c842ea25d950c482cb0e864217512eca86205658743210ba8976543120b2c3a19085d44bb2a18815961d0c842ea25d950c482cb0e864217512eca86241 [(261, .layer 0x810882080b8eac5533854688 0x1286430eca13174ec420a874b2c3a19085d44bb2a1890650c861d94262e9d884150f30eca428615730ec8a64219658743210ba8976543120cc3b290a1855cc3b22990852cb0e864217512eca8624143b2c9a1085d3cc2b1a108650c861d94262e9d884150f0f2ca86421752f0ca86421 [(164, .endScan 0x21d96a4d0842e9e6158d08070ecb526842174f30ac684218765a934210ba7985634201c3b2d49a1085d3cc2b1a10840c7562a9ab854688),
(161, .endScan 0x4d2190c3b284c5d3b1082a1ea5961d0c842ea25d950c4830ecb526842174f30ac68043a9658743210ba8976543120c3b2d49a1085d3cc2b1a010c0b8eac5993854688),
(137, .endScan 0x54a190c3b284c5d3b1082a1c0b8eac5533854688)]),
(193, .layer 0xa72d5e8c5854688 0x9786543210ba9786543201cbc32a19085d4bc32a1900e5e1950c842ea5e1950c8072f0ca86421752f0ca864039786543210ba9786543201cbc32a19085d4bc32a1900e5e1950c842ea5e1950c8072f0ca86421752f0ca86403 []),
(164, .layer 0x396aee8c5854688 0x7659834210ba7985634201bb2cc1a1085d3cc2b1a1085d9660d0842e9e6158d0806ecb306842174f30ac68421 []),
(162, .layer 0xa76aee8c2854688 0x7659834210ba7985634102bb2cc1a1085d3cc2b1a0905d9660d0842e9e6158d040aecb306842174f30ac68241 [(133, .endScan 0xc6dc2ace3854688)]),
(161, .layer 0xc6bb85ce2854688 0x7659834210ba7985634012bb2cc1a1085d3cc2b1a010dd9660d0842e9e6158d004aecb306842174f30ac68043 [(134, .endScan 0xa72d6c61e854688)]),
(140, .layer 0xa56aee8c6854688 0x0 []),
(138, .layer 0xa72cee8c5854688 0x0 [(133, .endScan 0xc6ba2ace6854688)]),
(137, .layer 0xa72d5dd03854688 0x0 [(134, .endScan 0xd4ad6b81e854688)]),
(134, .layer 0xa72d6e8c3854688 0x0 []),
(133, .layer 0xc6bb8559c854688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_580_515_322_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [580]) ++ [515]) ++ [322]) t_c1064_580_515_322 = true := by
  simp only [t_c1064_580_515_322, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_580_515_292 : Tree := .layer 0x0 0xf0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085961cd0842ea25d58d0842cb0e684217512eac68421 [(162, .layer 0xd753253826d4688 0xcaf306842174f12ac682417659834210ba7985634102bb2cc1a1085d3cc2b1a0905d9660d0842e9e6158d040aecb306842174f30ac68241 []),
(148, .layer 0xb29c32a666d4688 0xecb308624174f3086ca421 []),
(146, .layer 0xd65c32a616d4688 0x1d96610c482e9e610d9440aecb308624174f3086ca241 [(133, .endScan 0xd65c32a616d4688)]),
(140, .layer 0xd15c758456d4688 0x0 []),
(138, .layer 0xba5c329496d4688 0x0 [(133, .endScan 0xba5c323616d4688)]),
(134, .layer 0xd72a653846d4688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_580_515_292_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [580]) ++ [515]) ++ [292]) t_c1064_580_515_292 = true := by
  simp only [t_c1064_580_515_292, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_580_515_290 : Tree := .layer 0x0 0x786521430ab97864532109e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543201bc32a19085d4bc32a19085e1950c842ea5e1950c842658734210ba8975634102b2c39a1085d44bab1a0905961cd0842ea25d58d040acb0e684217512eac68241 [(261, .layer 0x810882080b8d8c4573c54688 0x9658734210ba8975634120cb2c39a1085d44bab1a09065961cd0842ea25d58d048243cb290a1855cbc322990865961cd0842ea25d58d04830f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a1900e1e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(146, .endScan 0x8765a943120ba7984365102c3b2d4a18905d3cc21b289040b8d622ba3c54688),
(145, .endScan 0x518598e0d98aa8d109a658734210ba8975634120cd32c39a1085d44bab1a09040b8d8c45abc54688),
(134, .endScan 0x28634c7036c4d4688)]),
(161, .layer 0xb8d99cac6454688 0x12f0ca86421752f0ca864039786543210ba9786543201cbc32a19085d4bc32a1900e5e1950c842ea5e1950c8072f0ca86421752f0ca86403 []),
(146, .layer 0xb8dce6ac4454688 0x4bc3290a1855cbc32299085d96610c482e9e610d9440aecb308624174f3086ca241 []),
(145, .layer 0xb8d99ccc5454688 0x4bc3290a1855cbc3229900dd96610c482e9e610d9404aecb308624174f3086ca043 []),
(140, .layer 0xbacce6ac1454688 0x0 []),
(138, .layer 0xc6dd23b83454688 0xcaf302468156f126a8c241 []),
(137, .layer 0xb8d99cd43454688 0x0 [(134, .endScan 0xc6dce3a26454688)]),
(134, .layer 0xb8d9a6ac3454688 0x0 []),
(133, .layer 0xb8d8c4573c54688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_580_515_290_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [580]) ++ [515]) ++ [290]) t_c1064_580_515_290 = true := by
  simp only [t_c1064_580_515_290, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_580_515_268 : Tree := .layer 0x0 0x3c32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 [(138, .layer 0xa6e822d5bc54688 0xcaf306824174f1268ac241 []),
(134, .layer 0xbaa9a6ac3254688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_580_515_268_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [580]) ++ [515]) ++ [268]) t_c1064_580_515_268 = true := by
  simp only [t_c1064_580_515_268, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_580_515_266 : Tree := .layer 0x0 0x786543210ba9786543210bc32a19085d4bc32a1900de1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543201bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543201bc32a19085d4bc32a19085e1950c842ea5e1950c842 [(261, .layer 0x810882080d4d7045abc54688 0x9658734120ba8973456120c3cb2a19085d4bc32a190861e5950c842ea5e1950c8070f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a1900e1e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a1900e1e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(134, .endScan 0x2818d5260ddc54688)]),
(137, .layer 0xa75d0459d654688 0x12f0ca86421752f0ca86403 []),
(134, .layer 0xc6d5a3b84654688 0x0 []),
(133, .layer 0xa75d045ab654688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_580_515_266_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [580]) ++ [515]) ++ [266]) t_c1064_580_515_266 = true := by
  simp only [t_c1064_580_515_266, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_580_515_262 : Tree := .layer 0x0 0xf0ca86421752f0ca86403786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c806f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a1900de1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a1900de1950c842ea5e1950c842f0ca86421752f0ca86421 [(133, .layer 0x2807559cc2b854688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_580_515_262_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [580]) ++ [515]) ++ [262]) t_c1064_580_515_262 = true := by
  simp only [t_c1064_580_515_262, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_580_515 : Tree := .layer 0x0 0x3b290a1855cc3b2299085d94850c2ae61d914c84232b9a1085d44bab1a1084cae864217512eca86421 [(322, t_c1064_580_515_322), (292, t_c1064_580_515_292), (290, t_c1064_580_515_290), (268, t_c1064_580_515_268), (266, t_c1064_580_515_266), (262, t_c1064_580_515_262)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_580_515_ok : valid 3 (((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [580]) ++ [515]) t_c1064_580_515 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_c1064_580_515_322_ok, t_c1064_580_515_292_ok, t_c1064_580_515_290_ok, t_c1064_580_515_268_ok, t_c1064_580_515_266_ok, t_c1064_580_515_262_ok, Bool.and_self]

private def t_c1064_580_322 : Tree := .layer 0x0 0x3ab219085d44bb2a189043ab219085d44bb2a18904eca428615730ec8a642175643210ba8976543120bb290a1855cc3b2299084eac864217512eca8624132b9a1085d3cc2b1a1084cea86421752f0ca8642175643210ba8976543120bab219085d44bb2a18905d590c842ea25d950c482eac864217512eca8624175643210ba8976543120bab219085d44bb2a18905d590c842ea25d950c482eac864217512eca86241 [(193, .layer 0x0 0x867543210ba9786543201c33aa19085d4bc32a1900e19d50c842ea5e1950c8070cea86421752f0ca86403867543210ba9786543201c33aa19085d4bc32a1900e19d50c842ea5e1950c8070cea86421752f0ca86403 []),
(164, .layer 0x0 0xcb0e6842174f30ac68421658734210ba7985634201b2c39a1085d3cc2b1a1085961cd0842e9e6158d0806cb0e6842174f30ac68421 []),
(161, .layer 0x0 0xcb0e6842174f30ac68043875643210ba8976543120b2c39a1085d3cc2b1a010e1d590c842ea25d950c482cb0e6842174f30ac68043 []),
(140, .layer 0x0 0xcb0e6824174f3068ac421 []),
(137, .layer 0x0 0xcb0e6824174f3068ac043 []),
(134, .layer 0x0 0x0 []),
(133, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_580_322_ok : valid 3 (((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [580]) ++ [322]) t_c1064_580_322 = true := by
  simp only [t_c1064_580_322, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_580_292 : Tree := .layer 0x0 0x3ab1a1085d44bab1a1085d58d0842ea25d58d08423ab1a1085d44bab1a10859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210bab1a1085d44bab1a1085d58d0842ea25d58d0842eac684217512eac68421 [(148, .layer 0x0 0x1961d0c482e9e610d94842cb0e8624174f3086ca421 []),
(146, .layer 0x0 0x32c3a18905d3cc21b28905961d0c482e9e610d9440af0ac684217512eac68421 []),
(134, .layer 0x0 0x0 []),
(131, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_580_292_ok : valid 3 (((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [580]) ++ [292]) t_c1064_580_292 = true := by
  simp only [t_c1064_580_292, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_580_290 : Tree := .layer 0x0 0x75634210ba89756341208eac684217512eac6824175634210ba8975634120bab1a1085d44bab1a090467521430ab9786453210bab1a1085d44bab1a09059d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543201b3aa19085d4bc32a190859d50c842ea5e1950c842eac684217512eac6824175634210ba8975634120bab1a1085d44bab1a0905d58d0842ea25d58d0482eac684217512eac68241 [(146, .layer 0x0 0x32c3a18905d3cc21b28905961d0c482e9e610d9440acb0e8624174f3086ca241 []),
(145, .layer 0x0 0x32c3a18905d3cc21b2810de158d0842ea25d58d0482f0ac684217512eac68241 []),
(134, .layer 0x0 0x0 []),
(133, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_580_290_ok : valid 3 (((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [580]) ++ [290]) t_c1064_580_290 = true := by
  simp only [t_c1064_580_290, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_580_268 : Tree := .layer 0x0 0xeac682417512e68ac42167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842eac682417512e68ac421 [(134, .layer 0x0 0x0 []),
(131, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_580_268_ok : valid 3 (((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [580]) ++ [268]) t_c1064_580_268 = true := by
  simp only [t_c1064_580_268, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_580_266 : Tree := .layer 0x0 0x75634120ba89734561208eac682417512e68ac24167543210ba9786543210b3aa19085d4bc32a1900d9d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543201b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543201b3aa19085d4bc32a190859d50c842ea5e1950c842eac682417512e68ac241 [(134, .layer 0x0 0x0 []),
(133, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_580_266_ok : valid 3 (((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [580]) ++ [266]) t_c1064_580_266 = true := by
  simp only [t_c1064_580_266, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_580_262 : Tree := .layer 0x0 0xcea86421752f0ca8640367543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c806cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a1900d9d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a1900d9d50c842ea5e1950c842cea86421752f0ca86421 [(133, .layer 0x0 0x0 []),
(131, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_580_262_ok : valid 3 (((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [580]) ++ [262]) t_c1064_580_262 = true := by
  simp only [t_c1064_580_262, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_580_259 : Tree := .layer 0x0 0x19d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca86421 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_580_259_ok : valid 3 (((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [580]) ++ [259]) t_c1064_580_259 = true := by
  simp only [t_c1064_580_259, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064_580 : Tree := .layer 0x0 0x6521430ab9876453210b290a1855cc3b22990845634210ba89756342109590c842ea25d950c8423290a1855cc3b2299084ac684217530eac68421 [(546, t_c1064_580_546), (522, t_c1064_580_522), (515, t_c1064_580_515), (322, t_c1064_580_322), (292, t_c1064_580_292), (290, t_c1064_580_290), (268, t_c1064_580_268), (266, t_c1064_580_266), (262, t_c1064_580_262), (259, t_c1064_580_259)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_580_ok : valid 4 ((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [580]) t_c1064_580 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_c1064_580_546_ok, t_c1064_580_522_ok, t_c1064_580_515_ok, t_c1064_580_322_ok, t_c1064_580_292_ok, t_c1064_580_290_ok, t_c1064_580_268_ok, t_c1064_580_266_ok, t_c1064_580_262_ok, t_c1064_580_259_ok, Bool.and_self]

private def t_c1064_518 : Tree := .layer 0x0 0x1590c842ea25d950c086ac864217512eca864215643210ba8976543021ab219085d44bb2a19085590c842ea25d950c086ac864217512eca864215643210ba8976543210ab219085d44bb2a1810d590c842ea25d950c842ac864217512eca86421 [(261, .layer 0x0 0x19d50c842ea5e1950c842cea86421752f0ca8624167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c482cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a189059d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a189059d50c842ea5e1950c842cea86421752f0ca86421 [(131, .layer 0x0 0x0 [])])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_518_ok : valid 4 ((((base ++ [2072]) ++ [1104]) ++ [1064]) ++ [518]) t_c1064_518 = true := by
  simp only [t_c1064_518, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1064 : Tree := .layer 0x0 0x29a1085d4c3ab1a108550c482ea61d0d94842a684217530eac68421534210ba98756342108a428615730ec8a6421 [(584, t_c1064_584), (580, t_c1064_580), (518, t_c1064_518)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1064_ok : valid 5 (((base ++ [2072]) ++ [1104]) ++ [1064]) t_c1064 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_c1064_584_ok, t_c1064_580_ok, t_c1064_518_ok, Bool.and_self]

private def t_c1030_584_517_324 : Tree := .layer 0x0 0x21d0d94842e6a1d94d08070e86ca4217350eca68403874365210b9a8765342018874365210b9a87653420190e86ca4217350eca6840343a1b29085cd43b29a100cca430e8615172ec8420a7874365210b9a876534201c3a1b29085cd43b29a100d94861d0c2a2e5d908414eca430e8615172ec842a61874365210b9a876534201b290c3a18545cbb210a9861d0d94842e6a1d94d0806ca86f04217152eac86421 [(194, .layer 0x289ab1868554e1688 0x743218965097ba83602154bb290cc21853dcc32091a85d9486610c29ee61904814eeca43308614f730c824a613b290cc21853dcc32092985d950e24842dea6158d0482eca87124216f530ac86241 [(161, .endScan 0x6521a798430a78b96412503b290d3cc21853c5cb209281e89ae0c1d154e1688)]),
(176, .layer 0x28bae0c2c644e1688 0x3b2a1cc1085bd4c2b21810dd950e60842dea61590c482eca87304216f530ac86421 [(131, .endScan 0x5c6b1863544e4688)]),
(164, .layer 0x3bae805c544e1688 0x9874365210b9a876534201cc3a1b29085cd43b29a100ceca43128614f7308c24a61 [(145, .endScan 0x3a190d2b4c03cdd412821b0eec288c2b8c4e1688),
(131, .endScan 0x3bae805c544e1688)]),
(162, .layer 0x5975c068534e1688 0xeca43128614f7308c42a61 [(145, .endScan 0x3a190cc53284bdd41b1028a45975c062a34e1688),
(140, .endScan 0x28d28c262ab4e1688),
(137, .endScan 0x5975c0688b4e1688)]),
(148, .layer 0x30bac0c23744e1688 0x3b290cc21853dcc2310829dd0c86259425eea0d809146eca43308614f7308c426a1 []),
(146, .layer 0x5985786a544e1688 0x112e86ca4217350eca68403 [(137, .endScan 0x5985786a8c4e1688)]),
(145, .layer 0x289ad630c544e1688 0x112e86ca4217350eca68403 [(138, .endScan 0x289adc02d194e1688)]),
(131, .layer 0x289ad630d0a4e1688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_584_517_324_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [584]) ++ [517]) ++ [324]) t_c1030_584_517_324 = true := by
  simp only [t_c1030_584_517_324, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_584_517_322 : Tree := .layer 0x0 0xf0ca86421752f0ca8642143217865098ba73602154b290c3a18545cbb2091a8594861d0c2a2e5d904814eca430e8615172ec824a613290c3a18545cbb2092985950de0842e2a5d58d0482ca86f04217152eac86241 [(289, .layer 0x81054206bba01a839c4a1688 0x43cb2a19085d4bc32a19085948661d0c2a2e5d904940eca4330e8615172ec824a07 [(193, .endScan 0x21d0c86a59425eea18c085530e864352ca12f750c604a838765219a430a7b984612053c3b290cd21853dcc2310829d950ea4861c22dea585410cb0f5286ca421734f0ca6840387a94365210b9a786534201c3d4a1b29085cd3c329a100c50a6c5e12b465688),
(176, .endScan 0x1950c866a1c21eea458150cb0eca87524216f530ac86043876543a9210b7a985643120c3b2a1d49085bd4c2b219086dc18b863234a1688),
(168, .endScan 0x1950c866a1c21eea45814d0b0eca87524216f530ac68043876543a9210b7a985634120c3b2a1d49085bd4c2b1a1086dd00d41cdc4a1688),
(164, .endScan 0x32a190cd43843dd48b02921e1d0c86699425eea0d80950775c0405eae250b4405b868c6a5c4a168843b290cd21853dcc230929845b868c1d5c4a1688),
(162, .endScan 0x654321a987087ba91650342dd4614439c6942d10654321a987087ba91650432c3b290cd21853dcc2310a9843ba0b862e54a1688),
(148, .endScan 0x10eca43528614f7308c420a78743219a65097ba83602451c3b290d4a1853dcc23109a875a33a017a44a1688),
(146, .endScan 0x28b83786a644a168843b290d4a1853dcc23091a868b837863644a1688),
(145, .endScan 0x5ba0986acb4a168843a190cd3284bdd41b10228ebba01a8ccc4a1688),
(140, .endScan 0x43a190d4b284bdd41b100aa6ea3414439b4a1688),
(138, .endScan 0x5ba0981d5b4a1688),
(137, .endScan 0x2bba01a82f44a1688),
(131, .endScan 0x2bba01a839c4a1688)]),
(193, .layer 0x2e13312b2354a1688 0x9784365210b9a786534201cbc21b29085cd3c329a100e5e10d94842e69e194d08072f086ca421734f0ca684039784365210b9a786534201cbc21b29085cd3c329a100e5e10d94842e69e194d08072f086ca421734f0ca68403 []),
(176, .layer 0x2dc18b83c644a1688 0x3b2a1cc1085bd4c2b21810dd950e60842dea61590c482eca87304216f530ac86421 [(131, .endScan 0x5635c4635c4a4688)]),
(168, .layer 0x2dd00d4439b4a1688 0x3b2a1cc1085bd4c2b1a010dd950e60842dea6158d0482eca87304216f530ac68421 [(131, .endScan 0x2d9861423a34e1688)]),
(164, .layer 0x5b868c43ab4a1688 0x743218965097ba836025418eca43128614f7308c24a61 [(145, .endScan 0x3a190d2b4c03cdd412821b0c5b868c4d4b4a1688),
(138, .endScan 0x2eb808217ab4a1688),
(131, .endScan 0x5b868c43ab4a1688)]),
(162, .layer 0x3ba0b85c5c4a1688 0xeca43128614f7308c42a61 [(145, .endScan 0x3a190cc53284bdd41b1028a43ba0d45ccc4a1688),
(140, .endScan 0x2ea30a1c39c4a1688),
(137, .endScan 0x3ba0b85ccc4a1688)]),
(161, .layer 0x2bba01a839c4a1688 0x3a190c4b284bdd41b102a0c [(148, .endScan 0x3b290d44a1853dcc2310a81f5a340c53a34a1688),
(146, .endScan 0x3b290d44a1853dcc2309281e8b06cc63634a1688),
(138, .endScan 0x5af0d01d5c4a1688)]),
(148, .layer 0x35a33a042f44a1688 0x3b290cc21853dcc2310829dd0c86259425eea0d809146eca43308614f7308c426a1 []),
(146, .layer 0x28b83784c6c4a1688 0xeca43308614f7308c246a1 [(137, .endScan 0x28b83784d4c4a1688)]),
(145, .layer 0x2bba01a89994a1688 0xe864312ca12f7506c408a3 [(138, .endScan 0x5ba0983d594a1688)]),
(140, .layer 0x2ea341438734a1688 0xe864330ca12f7506c402a9 []),
(138, .layer 0x5ba09833ab4a1688 0x0 []),
(137, .layer 0x2bba01a885e4a1688 0x0 []),
(131, .layer 0x2bba01a88734a1688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_584_517_322_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [584]) ++ [517]) ++ [322]) t_c1030_584_517_322 = true := by
  simp only [t_c1030_584_517_322, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_584_517_304 : Tree := .layer 0x0 0x3c32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca8642132a1c39085c54bab21810d950e1c842e2a5d590c482ca870e4217152eac86421 [(259, .layer 0x610502068d5e442635864688 0x12cb0e862417512e86ca2419658743120ba8974365120cb2c3a18905d44ba1b289065961d0c482ea25d0d944832cb0e862417512e86ca2419658743120ba8974365120843cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(168, .endScan 0x10f5286ca421734f0ca6840387a94365210b9a786534201c3d4a1b29085cd3c329a100e8c5617521b8a4688),
(164, .endScan 0x8743219a65097ba83602541d18dc10b9a31c8d109a658743120ba8974365120cd32c3a18905d44ba1b289068c6b196a118e4688),
(162, .endScan 0x654321a987087ba95410362db80c50b9a70c8d109a658743120ba8974365120cd32c3a18905d44ba1b28906d630c56a13864688),
(161, .endScan 0x269961d0c482ea25d0d9448334cb0e862417512e86ca2419a658743120ba8974365120cd32c3a18905d44ba1b28906ad466083958e4688)]),
(168, .layer 0x28c5617521b8a4688 0x9784365210b9a786534201cbc21b29085cd3c329a100e5e10d94842e69e194d08072f086ca421734f0ca68403 []),
(164, .layer 0xd6e0d53a28e1688 0x743218965097ba836025418eca43128614f7308c24a61 [(145, .endScan 0x3a190d2b4c03cdd412821b0e8bb206e0cb8a4688),
(138, .endScan 0xd6e0a9d1a8e1688),
(131, .endScan 0xd6e0d53a28e1688)]),
(162, .layer 0x2d630c56a1a864688 0xeca43128614f7308c42a61 [(145, .endScan 0x3a190cc53284bdd41b1028a687760ee10a8a1688),
(140, .endScan 0x2dc06285cda864688),
(137, .endScan 0x2dc18c50af2864688)]),
(161, .layer 0x3518ea183628e2688 0x3a190c4b284bdd41b102a0c [(148, .endScan 0x3b290d44a1853dcc2310a81edc03bb030a8e2688),
(146, .endScan 0x3b290d44a1853dcc2309281e8775c3070a862688),
(138, .endScan 0x32b86141b1a8e1688)]),
(148, .layer 0x2dc03bb20618e2688 0x3b290cc21853dcc2310829dd0c86259425eea0d809146eca43308614f7308c426a1 []),
(146, .layer 0x28775c320e1862688 0xeca43308614f7308c246a1 [(137, .endScan 0x2e745196119862688)]),
(145, .layer 0x2877641dc218a1688 0xe864312ca12f7506c408a3 [(138, .endScan 0x28d4d1b21198e2688)]),
(140, .layer 0x2e606ad03a1962688 0xe864330ca12f7506c402a9 []),
(138, .layer 0x2877642e2198a4688 0x0 []),
(137, .layer 0x305ae742a218e1688 0x0 []),
(131, .layer 0x36158b8a62c862688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_584_517_304_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [584]) ++ [517]) ++ [304]) t_c1030_584_517_304 = true := by
  simp only [t_c1030_584_517_304, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_584_517_292 : Tree := .layer 0x0 0x21d0d94842e6a1d94d08070e86ca4217350eca68403874365210b9a8765342018874365210b9a8765342019e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842874365210b9a876534201c3a1b29085cd43b29a100cca42f08615172e8c24a61 [(273, .layer 0x610542065b82170ce16a1688 0x21e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c84286432ad0e11374e4a086c3 [(162, .endScan 0xb66580d5c2d42d10521687349a07a89b2315460c3b290cd21853dcc2310a9845b828c4d716a1688),
(161, .endScan 0x16e0b41ab85a85a210e864334ca12f7506c40a83654321a987087ba95204163a190cd2b43844bdd1282318c5b82d18d616a1688),
(148, .endScan 0x10eca43528614f7308c420a78743219a65097ba83602451c3b290d4a1853dcc23109a86b1b416e0a14e1688),
(146, .endScan 0x65437812a907b8a94130562c3b290d4a1853dcc23091a86b43616e0a18e1688),
(140, .endScan 0x43a190d4b284bdd41b100aa46b95803b998a1688),
(138, .endScan 0x5b82d04d596a1688),
(137, .endScan 0x2eb821289996a1688),
(131, .endScan 0x25b82170ce16a1688)]),
(259, .layer 0x8108c2045b82d188756a1688 0x130e86ca4217350eca684039874365210b9a876534201cc3a1b29085cd43b29a100c92156348708a9b72510643cc3a1b29085cd43b29a100e48558d21c22a6dc944190f0f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(146, .endScan 0x5b8e4068cd6a46884d43a1b29085cd43b29a100c5b809968cd662688),
(145, .endScan 0x2518e1560cc7626884d43a1b29085cd43b29a100e5b82170ccc6a1688)]),
(162, .layer 0x5b82b8685c6a1688 0xeca43128614f7308c42a61 [(145, .endScan 0x3a190cc53284bdd41b1028a45b828c4d4e6a1688),
(140, .endScan 0x2ec06b5404b8e2688),
(137, .endScan 0x6b82ac598c6a1688)]),
(148, .layer 0x3b86955c098e2688 0x3b290cc21853dcc2310829dd0c86259425eea0d809146eca43308614f7308c426a1 []),
(146, .layer 0x5b809968e9662688 0x112e86ca4217350eca68403 [(137, .endScan 0x5b8e4069596a4688)]),
(145, .layer 0x25b82170ce16a1688 0x112e86ca4217350eca68403 [(138, .endScan 0x2518e156119762688)]),
(131, .layer 0x5b82d188756a1688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_584_517_292_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [584]) ++ [517]) ++ [292]) t_c1030_584_517_292 = true := by
  simp only [t_c1030_584_517_292, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_584_517_290 : Tree := .layer 0x0 0x1e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca864210ca42f08615172e8c42a61 [(273, .layer 0x610902046b30528af16a1688 0x43cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c84286430f2ca13174e6c40a29 [(161, .endScan 0x1950c86a61c21eea54410d8b0f5286ca421734f0ca68403654321a987087ba95104632b2a190d4c3843dd4a882131c6b305287a96a1688),
(148, .endScan 0x10eca43528614f7308c420a78743219a65097ba83602451c3b290d4a1853dcc23109a86ec1a16c1a16a1688),
(146, .endScan 0x654321a987087ba91540362c3b290d4a1853dcc23091a86bd051ae0e14a1688),
(140, .endScan 0x43a190d4b284bdd41b100aa46b32803b99aa1688),
(138, .endScan 0x20ac6586b19aa1688),
(137, .endScan 0x6b30528b996a1688),
(131, .endScan 0x6b30528af16a1688)]),
(268, .layer 0x810982046176954a096e2688 0x21e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(161, .endScan 0x10f5286ca421734f0ca684031b582aa3185b89a21ae02ea4488b71344061769550616e2688),
(148, .endScan 0x10eca43528614f7308c420a743219a78650987ba3620514c3b290d4a1853dcc23109a86ec06b511216e2688),
(146, .endScan 0x2190cd3c3284c3dd1b100aa46176aa50616e2688),
(145, .endScan 0x1aa170ac170ad2344061769540696e2688),
(138, .endScan 0x3542e15c0595a4688),
(137, .endScan 0x28b82384d596a4688),
(131, .endScan 0x6176954a096e2688)]),
(265, .layer 0x8108c2070ac6558b318a1688 0x21e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(161, .endScan 0x21ea50d94842e69e194d08070f5286ca421734f0ca68403654321a987087ba95103462c3d4a1b29085cd3c329a100f0ac65589a98a1688),
(148, .endScan 0x876521a9430a7b984621053c3b290d4a1853dcc23109a875a320c3ba18a1688),
(146, .endScan 0x43b290d4a1853dcc23091a843b30586ae1aa1688),
(145, .endScan 0x6543219a87087ba91530462a190cd3c3284c3dd1b0128a45d28072d616e2688),
(140, .endScan 0x2190d4bc3284c3dd1b010aa6ea321439998a1688),
(138, .endScan 0x25ce81ae1194a1688),
(131, .endScan 0x30ac6558b318a1688)]),
(161, .layer 0x3ba0570c5d8a1688 0x9784365210b9a786534201cbc21b29085cd3c329a100e5e10d94842e69e194d08072f086ca421734f0ca68403 []),
(148, .layer 0x2bb80d509898e2688 0x3b290cc21853dcc2310829dd0c86259425eea0d809146eca43308614f7308c426a1 []),
(146, .layer 0x2eaf00d0971862688 0xeca43308614f7308c246a1 [(137, .endScan 0x5af1c069594a4688)]),
(145, .layer 0x6b30528af16a1688 0xe864312ca12f7506c408a3 [(138, .endScan 0x25a31c161594e4688)]),
(140, .layer 0x6176954a096e2688 0xe864330ca12f7506c402a9 []),
(138, .layer 0x35b06110af1662688 0x0 []),
(137, .layer 0x30ac6558b318a1688 0x0 []),
(131, .layer 0x3ba0570b8b8a1688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_584_517_290_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [584]) ++ [517]) ++ [290]) t_c1030_584_517_290 = true := by
  simp only [t_c1030_584_517_290, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_584_517_276 : Tree := .layer 0x0 0x3c32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210b290c3a18545cba310829d0c85e194262e9cd809146ca430e8615172e8c426a1 [(146, .layer 0x2bd0519614c2e2688 0xf1286ca421734f0ca68403 [(137, .endScan 0x30176754a0c2e2688)]),
(145, .layer 0x281aa63646c2e4688 0xf1286ca421734f0ca68403 [(138, .endScan 0x281aa6323742e4688)]),
(140, .layer 0x28b93184d4b2a4688 0x12f086ca421734f0ca68403 []),
(138, .layer 0x2bb809909a92e2688 0x0 []),
(137, .layer 0x25b807721a12e2688 0x0 []),
(131, .layer 0x2bb809aa1312e2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_584_517_276_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [584]) ++ [517]) ++ [276]) t_c1030_584_517_276 = true := by
  simp only [t_c1030_584_517_276, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_584_517_274 : Tree := .layer 0x0 0xf086ca421734f0ca684033c32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19084f086ca4217350eca68403 [(265, .layer 0x610442045af1c80d2b2a4688 0x9784365210b9a876534201cbc21b29085cd43b29a100d0f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(145, .endScan 0x6543a9128708b7a94130652cd3c21b29085cd43b29a100c5af1c80d632a4688),
(131, .endScan 0x5af1c80d2b2a4688)]),
(145, .layer 0x284c6b9e544264688 0x10f286ca421734f0ca68403 [(138, .endScan 0x284c6bb221c364688)]),
(138, .layer 0x30d0516a8732e2688 0x0 []),
(137, .layer 0x20ac61aaba3262688 0x0 []),
(131, .layer 0x2eaf011a12e262688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_584_517_274_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [584]) ++ [517]) ++ [274]) t_c1030_584_517_274 = true := by
  simp only [t_c1030_584_517_274, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_584_517_273 : Tree := .layer 0x0 0x3c21b29085cd3c329a100cf086ca421734f0ca68403786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19084f086ca4217350eca68403 [(266, .layer 0x210542075c29a828332e4688 0x9784365210b9a876534201cbc21b29085cd43b29a100e1e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(131, .endScan 0x35c29a828332e4688)]),
(138, .layer 0x20ac6570d632a1688 0x0 []),
(131, .layer 0x2eaf042511e2a1688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_584_517_273_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [584]) ++ [517]) ++ [273]) t_c1030_584_517_273 = true := by
  simp only [t_c1030_584_517_273, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_584_517_259 : Tree := .layer 0x0 0x1e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_584_517_259_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [584]) ++ [517]) ++ [259]) t_c1030_584_517_259 = true := by
  simp only [t_c1030_584_517_259, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_584_517 : Tree := .layer 0x0 0x1d0d94842e6a1d94d0806e86ca4217350eca6840374365210b9a876534201874365210b9a8765342018e86ca4217350eca684033a1b29085cd43b29a100c [(324, t_c1030_584_517_324), (322, t_c1030_584_517_322), (304, t_c1030_584_517_304), (292, t_c1030_584_517_292), (290, t_c1030_584_517_290), (276, t_c1030_584_517_276), (274, t_c1030_584_517_274), (273, t_c1030_584_517_273), (259, t_c1030_584_517_259)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_584_517_ok : valid 3 (((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [584]) ++ [517]) t_c1030_584_517 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_c1030_584_517_324_ok, t_c1030_584_517_322_ok, t_c1030_584_517_304_ok, t_c1030_584_517_292_ok, t_c1030_584_517_290_ok, t_c1030_584_517_276_ok, t_c1030_584_517_274_ok, t_c1030_584_517_273_ok, t_c1030_584_517_259_ok, Bool.and_self]

private def t_c1030_584_324_289 : Tree := .layer 0x0 0x5438217608b7a9625043194861d90c2a2e5d908540ea430ec8615172ec842a07 [(194, .layer 0x2b1ae801cd58a1688 0x5921876430a87b96421503ac90c3b218543dcb210a81d64861d90c2a1ee5908540eb2430ec86150f72c842a075921876430a87b96421503bb4c2a19085d4bc32a18905da6150c842ea5e1950c482ed30a86421752f0ca86241 []),
(176, .layer 0x35c2a0c53346a1688 0xecb308624174f3086ca2417659843120ba7984365210bb2a1cc1085bd4c2b21810dd950e60842dea61590c482eca87304216f530ac86421 []),
(168, .layer 0x351aa8052f38a1688 0x543218976087ba92605341bb2a1cc1085bd4c2b1a010dd950e60842dea6158d0482eca87304216f530ac68421 [(131, .endScan 0x28d6e801cd38a1688)]),
(164, .layer 0x3bae8062d4aa1688 0xa864330ec10f7524ca0287543219876087ba92650341aa1cc10b3845bd4a8311a0d50c8661d821eea499410c6eca43128614f7308c24a61 []),
(162, .layer 0x356358017728a1688 0xa864312ec10f7524c0a2870eca43128614f7308c42a61 [(145, .endScan 0x2a190d33cc03c5d4a882131f5635803b8a8a1688),
(140, .endScan 0x6bac02999a6a1688),
(137, .endScan 0x35635801b9a8a1688)]),
(148, .layer 0x287ae0c63548a1688 0x3b290cc21853dcc2310829d48661d8d02a1ee4859014eeca43308614f7308c426a1 []),
(146, .layer 0x357451817948a1688 0x3b290cc21853dcc2309029ceca43308614f7308c246a1 [(137, .endScan 0x35745181c9c8a1688)]),
(145, .layer 0x2b1add00cd18a1688 0x0 [(140, .endScan 0x59ae806a996a1688),
(138, .endScan 0x2e82d181c9c6a1688)]),
(140, .layer 0x59ae801d536a1688 0x0 [(131, .endScan 0x59ae801d536a1688)]),
(138, .layer 0x2e82d1843936a1688 0x0 [(133, .endScan 0x25175c062a36a1688)]),
(137, .layer 0x2b1add002d68a1688 0x0 []),
(133, .layer 0x2b1add003938a1688 0x0 []),
(131, .layer 0x2b1add0039a8a1688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_584_324_289_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [584]) ++ [324]) ++ [289]) t_c1030_584_324_289 = true := by
  simp only [t_c1030_584_324_289, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_584_324_265 : Tree := .layer 0x0 0x0 [(194, .layer 0x2b1ae8042d5ca1688 0x2195876430a879b6421305bb4c2a19085d4bc32a18905da6150c842ea5e1950c482ed30a86421752f0ca862417698543210ba9786543120bb4c2a19085d4bc32a18905da6150c842ea5e1950c482ed30a86421752f0ca86241 []),
(193, .layer 0x20a707ae0d52a4688 0x543219876087ba96203154aa190cc3b043dd4b101aa0dd9486250c29ee61184814eeca43128614f7308c420a72a190cc3b043dd4b101aa0dd950e24842dea6158d0086eca87124216f530ac86043 [(162, .endScan 0xa4321598760879ba6203514cbb290c521853dcc2310829e0a70d7069d2a4688)]),
(176, .layer 0x35c2a0c3b342a1688 0x7659843120ba7984365120bb2cc218905d3cc21b29085d950e60842dea61590c482eca87304216f530ac86421 []),
(168, .layer 0x351aa804af32a1688 0x4367598120b798a3456021bb2a1cc1085bd4c2b1a010dd950e60842dea6158d0482eca87304216f530ac68421 [(131, .endScan 0x4bae805cd32a1688)]),
(164, .layer 0x3bae805cd42a1688 0xeca43128614f7308c24a61 [(145, .endScan 0x3b2a190d4c03dd4c292018b46d6a80598b6a1688),
(138, .endScan 0x2e168c1cc9c2a1688),
(131, .endScan 0x3bae805cd42a1688)]),
(162, .layer 0x67ad8053326a1688 0xeca43128614f7308c42a61 [(145, .endScan 0x2a190cc53b043dd4931828a467ad80598a6a1688),
(140, .endScan 0x6bac01d99a2a1688),
(133, .endScan 0x67ad8053a26a1688)]),
(161, .layer 0x2b1add002d4ca1688 0x2a190c4bb043dd493182a0ca4312ec68150f7242c806b [(146, .endScan 0x3b290d44a1853dcc2309281f581d185ca32a1688),
(138, .endScan 0x28735c06a9c2a1688)]),
(148, .layer 0x287ae0c4d542a1688 0x1d9486610c29ee61188414eeca43308614f7308c426a1 []),
(146, .layer 0x357451843946a1688 0x1d9486610c29ee61184814eeca43308614f7308c246a1 []),
(145, .layer 0x2e1ad7005316a1688 0x10d95c4a241ee268c50194aa864312ec10f7524c608a3 []),
(140, .layer 0x59ae803353ca1688 0xa864330ec10f7524c602a9 []),
(138, .layer 0x2e82d1839932a1688 0xa864312ec10f7524c062a9 []),
(133, .layer 0x2b1add00853ca1688 0x0 []),
(131, .layer 0x2b1add0085aca1688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_584_324_265_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [584]) ++ [324]) ++ [265]) t_c1030_584_324_265 = true := by
  simp only [t_c1030_584_324_265, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_584_324_194 : Tree := .layer 0x0 0x10cea86421752f0ca86241867543210ba9786543120c33aa19085d4bc32a1890619d50c842ea5e1950c4830cea86421752f0ca86241867543210ba9786543120c33aa19085d4bc32a1890619d50c842ea5e1950c4830cea86421752f0ca86241 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_584_324_194_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [584]) ++ [324]) ++ [194]) t_c1030_584_324_194 = true := by
  simp only [t_c1030_584_324_194, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_584_324_193 : Tree := .layer 0x0 0x19485e10c29ee61184814eca42f08614f7308c420a72a1b10c383dc54b029218d950de0842dea6158d0086ca86f04216f530ac86043 [(162, .layer 0x25170cf02e2aa1688 0x1950e4861c1eea618144d0b0ca42f28614f7308c420a7 []),
(140, .layer 0x6b83354631aa4688 0x0 []),
(138, .layer 0x3b80d61cd1aa4688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_584_324_193_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [584]) ++ [324]) ++ [193]) t_c1030_584_324_193 = true := by
  simp only [t_c1030_584_324_193, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_584_324_176 : Tree := .layer 0x0 0xcb0e8624174f3086ca241658743120ba7984365210b2a1c39085bd4c2b21810d950e1c842dea61590c482ca870e4216f530ac86421 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_584_324_176_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [584]) ++ [324]) ++ [176]) t_c1030_584_324_176 = true := by
  simp only [t_c1030_584_324_176, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_584_324_168 : Tree := .layer 0x0 0x32a1c39085bd4c2b1a010d950e1c842dea6158d0482ca870e4216f530ac68421 [(133, .layer 0x28d6e80239c6a1688 0x0 []),
(131, .layer 0x28d6e80439a6a1688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_584_324_168_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [584]) ++ [324]) ++ [168]) t_c1030_584_324_168 = true := by
  simp only [t_c1030_584_324_168, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_584_324_164 : Tree := .layer 0x0 0xca42f08614f7308c24a61 [(145, .layer 0x3d6e805cd18a1688 0xca864330e0f7530a48062d []),
(138, .layer 0x0 0x0 []),
(137, .layer 0x3bae805cd18a1688 0x0 []),
(131, .layer 0x3bae805c5a8a1688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_584_324_164_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [584]) ++ [324]) ++ [164]) t_c1030_584_324_164 = true := by
  simp only [t_c1030_584_324_164, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_584_324_162 : Tree := .layer 0x0 0xca42f08614f7308c42a61 [(145, .layer 0x67ad8057314a1688 0xca864330e0f7530a28064d []),
(140, .layer 0x0 0x0 []),
(137, .layer 0x67ad8053334a1688 0x0 []),
(133, .layer 0x67ad8052f44a1688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_584_324_162_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [584]) ++ [324]) ++ [162]) t_c1030_584_324_162 = true := by
  simp only [t_c1030_584_324_162, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_584_324_161 : Tree := .layer 0x0 0x0 [(148, .layer 0x287ae0c63644a1688 0xca432f08614f7308c42a07 []),
(146, .layer 0x3581d1853946a1688 0xca432f08614f7308c24a07 []),
(140, .layer 0x59ae801d5b4a1688 0x0 []),
(138, .layer 0x2e705181b938a1688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_584_324_161_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [584]) ++ [324]) ++ [161]) t_c1030_584_324_161 = true := by
  simp only [t_c1030_584_324_161, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_584_324_148 : Tree := .layer 0x0 0x3290c3a1853dcc2310829cca430e8614f7308c426a1 [(137, .layer 0x287ae0c4d518a1688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_584_324_148_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [584]) ++ [324]) ++ [148]) t_c1030_584_324_148 = true := by
  simp only [t_c1030_584_324_148, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_584_324_146 : Tree := .layer 0x0 0x3290c3a1853dcc2309029cca430e8614f7308c246a1 [(137, .layer 0x357451843938a1688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_584_324_146_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [584]) ++ [324]) ++ [146]) t_c1030_584_324_146 = true := by
  simp only [t_c1030_584_324_146, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_584_324_145 : Tree := .layer 0x0 0x0 [(140, .layer 0x59ae803d532a1688 0x0 []),
(138, .layer 0x2e82d1833938a1688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_584_324_145_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [584]) ++ [324]) ++ [145]) t_c1030_584_324_145 = true := by
  simp only [t_c1030_584_324_145, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_584_324_140 : Tree := .layer 0x0 0x0 [(131, .layer 0x59ae8033aa6a1688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_584_324_140_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [584]) ++ [324]) ++ [140]) t_c1030_584_324_140 = true := by
  simp only [t_c1030_584_324_140, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_584_324_138 : Tree := .layer 0x0 0x0 [(133, .layer 0x25635186a546a1688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_584_324_138_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [584]) ++ [324]) ++ [138]) t_c1030_584_324_138 = true := by
  simp only [t_c1030_584_324_138, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_584_324_137 : Tree := .layer 0x0 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_584_324_137_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [584]) ++ [324]) ++ [137]) t_c1030_584_324_137 = true := by
  simp only [t_c1030_584_324_137, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_584_324_133 : Tree := .layer 0x0 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_584_324_133_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [584]) ++ [324]) ++ [133]) t_c1030_584_324_133 = true := by
  simp only [t_c1030_584_324_133, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_584_324_131 : Tree := .layer 0x0 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_584_324_131_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [584]) ++ [324]) ++ [131]) t_c1030_584_324_131 = true := by
  simp only [t_c1030_584_324_131, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_584_324 : Tree := .layer 0x0 0xa42ec8615172ec8420a7290bb218545cbb2109a85485d90c2a2e5d908414ea42ec8615172ec842a61290bb218545cbb210a98550d9c842e2a5d58d0842a86ce4217152eac86421 [(289, t_c1030_584_324_289), (265, t_c1030_584_324_265), (194, t_c1030_584_324_194), (193, t_c1030_584_324_193), (176, t_c1030_584_324_176), (168, t_c1030_584_324_168), (164, t_c1030_584_324_164), (162, t_c1030_584_324_162), (161, t_c1030_584_324_161), (148, t_c1030_584_324_148), (146, t_c1030_584_324_146), (145, t_c1030_584_324_145), (140, t_c1030_584_324_140), (138, t_c1030_584_324_138), (137, t_c1030_584_324_137), (133, t_c1030_584_324_133), (131, t_c1030_584_324_131)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_584_324_ok : valid 3 (((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [584]) ++ [324]) t_c1030_584_324 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_c1030_584_324_289_ok, t_c1030_584_324_265_ok, t_c1030_584_324_194_ok, t_c1030_584_324_193_ok, t_c1030_584_324_176_ok, t_c1030_584_324_168_ok, t_c1030_584_324_164_ok, t_c1030_584_324_162_ok, t_c1030_584_324_161_ok, t_c1030_584_324_148_ok, t_c1030_584_324_146_ok, t_c1030_584_324_145_ok, t_c1030_584_324_140_ok, t_c1030_584_324_138_ok, t_c1030_584_324_137_ok, t_c1030_584_324_133_ok, t_c1030_584_324_131_ok, Bool.and_self]

private def t_c1030_584_321_292 : Tree := .layer 0x0 0x768543210ba9786543120bb42a19085d4bc32a1908550e085d822ea5d8148d06ea42d08615172e8c240a7 [(176, .layer 0x2d1b2a0631c6a1688 0xecb308624174f3086ca2417659843120ba7984365210bb2a1cc1085bd4c2b21810dd950e60842dea61590c482eca87304216f530ac86421 []),
(168, .layer 0x2d1b28062eb8a1688 0x543218976087ba90625341bb2a1cc1085bd4c2b1a010dd950e60842dea6158d0482eca87304216f530ac68421 [(131, .endScan 0x2d1b28062eb8a1688)]),
(162, .layer 0x25b80bb031a6a1688 0xa864312ec10f7520c4a287290b39a4483d45c918ab204eca43128614f7308c42a61 [(145, .endScan 0x3b2a190d4c03dd4c28a019345b809b394a6a1688),
(137, .endScan 0x25b80bb08ca6a1688)]),
(161, .layer 0x6b0855ea0c6a6688 0x54398216708b7a95260341aa190cc3b043dd483291a0d50e60859c22dea549810c6a864330ec10f7520ca4863 []),
(148, .layer 0x35a028c5d096a6688 0x3b290cc21853dcc2310829ceca43308614f7308c426a1 [(137, .endScan 0x35a028c58716a6688)]),
(146, .layer 0x5b809b46696a2688 0x3b290cc21853dcc2309029ceca43308614f7308c246a1 [(137, .endScan 0x5b805b58cc6a1688)]),
(145, .layer 0x5b8087666c6a2688 0x0 [(140, .endScan 0x6b8436b18c6a2688),
(138, .endScan 0x5b80d262cd6a2688)]),
(140, .layer 0x6b8436c6316a2688 0x0 [(131, .endScan 0x6b8436c6316a2688)]),
(138, .layer 0x35b00560c596a6688 0x0 [(133, .endScan 0x2eb00446b0b6a6688)]),
(137, .layer 0x25b805761196a1688 0x0 []),
(133, .layer 0x2eb00458d616a6688 0x0 []),
(131, .layer 0x5b808768cd6a2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_584_321_292_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [584]) ++ [321]) ++ [292]) t_c1030_584_321_292 = true := by
  simp only [t_c1030_584_321_292, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_584_321_268 : Tree := .layer 0x0 0x1da150c842ea5e1950c482ed0a86421752f0ca86421 [(176, .layer 0x35605cc1ba42a2688 0x7659843120ba7984365120bb2cc218905d3cc21b29085d950e60842dea61590c086eca87304216f530ac86241 []),
(168, .layer 0x3614436c0f32a2688 0x6437598120b798a3456201bb2a1cc1085bd4c2b1a010dd950e60842dea6158d0482eca87304216f530ac68421 [(131, .endScan 0x6b04d750cb2a2688)]),
(164, .layer 0x6b8436c6332a2688 0x543218976087ba90632541a90b39a4c03d45c9289b204eca43128614f7308c24a61 [(145, .endScan 0x3b2a190d4c03dd4c292018b46b858e518b2a2688),
(131, .endScan 0x6b8436c6332a2688)]),
(162, .layer 0x2eac0cc4b8c2a2688 0xeca43128614f7308c42a61 [(145, .endScan 0x2ea20cd8d4c2a2688),
(137, .endScan 0x2eac0d44c5c2a2688),
(133, .endScan 0x2ba303b415c2a2688)]),
(161, .layer 0x2ea209991ab2a2688 0x0 [(148, .endScan 0x3b290d44a1853dcc2310a81e8b84cce1632a2688),
(146, .endScan 0x2ea208c8d732a2688),
(138, .endScan 0x6ae0ba8c5c2a2688)]),
(148, .layer 0x3b853a6a1c2a2688 0x3b290cc21853dcc2310829d50c8625d821eea418c9146eca43308614f7308c426a1 []),
(146, .layer 0x2ea208d91ae2a2688 0x1d9486610c29ee61184814e8624b12ce10f374640c82b []),
(145, .layer 0x2ea2099b1a92a2688 0x0 [(138, .endScan 0x2ea20998d592a2688)]),
(138, .layer 0x2ea209991ab2a2688 0xa864312ec10f7520c462a9 []),
(137, .layer 0x26a3066d1332a2688 0x0 []),
(133, .layer 0x2ea3072c2332a2688 0x0 []),
(131, .layer 0x2ea2099b2352a2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_584_321_268_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [584]) ++ [321]) ++ [268]) t_c1030_584_321_268 = true := by
  simp only [t_c1030_584_321_268, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_584_321_176 : Tree := .layer 0x0 0x32c3a18905d3cc21b29085950e1c842dea61590c086ca870e4216f530ac86421 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_584_321_176_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [584]) ++ [321]) ++ [176]) t_c1030_584_321_176 = true := by
  simp only [t_c1030_584_321_176, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_584_321_168 : Tree := .layer 0x0 0x1950e1c842dea6158d0086ca870e4216f530ac68421 [(133, .layer 0x2dd00870d596a2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_584_321_168_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [584]) ++ [321]) ++ [168]) t_c1030_584_321_168 = true := by
  simp only [t_c1030_584_321_168, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_584_321_164 : Tree := .layer 0x0 0xca42f08614f7308c24a61 [(145, .layer 0x5b0059cce9ca1688 0xca864330e0f7530a48062d []),
(138, .layer 0x6b00b9d3a34a1688 0x0 []),
(137, .layer 0x6b00b9bba14a1688 0x0 []),
(131, .layer 0x5b0059c39dca1688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_584_321_164_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [584]) ++ [321]) ++ [164]) t_c1030_584_321_164 = true := by
  simp only [t_c1030_584_321_164, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_584_321_161 : Tree := .layer 0x0 0x0 [(148, .layer 0x35a187303a98a2688 0xca432f08614f7308c42a07 []),
(140, .layer 0x2ea209991a96a2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_584_321_161_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [584]) ++ [321]) ++ [161]) t_c1030_584_321_161 = true := by
  simp only [t_c1030_584_321_161, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_584_321_148 : Tree := .layer 0x0 0x3290c3a1853dcc2310829cca430e8614f7308c426a1 [(137, .layer 0x25b80770d0b2a2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_584_321_148_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [584]) ++ [321]) ++ [148]) t_c1030_584_321_148 = true := by
  simp only [t_c1030_584_321_148, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_584_321_145 : Tree := .layer 0x0 0x0 [(140, .layer 0x2bb809a8cc98a2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_584_321_145_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [584]) ++ [321]) ++ [145]) t_c1030_584_321_145 = true := by
  simp only [t_c1030_584_321_145, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_584_321_140 : Tree := .layer 0x0 0x0 [(131, .layer 0x26ac0b983742a2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_584_321_140_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [584]) ++ [321]) ++ [140]) t_c1030_584_321_140 = true := by
  simp only [t_c1030_584_321_140, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_584_321_137 : Tree := .layer 0x0 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_584_321_137_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [584]) ++ [321]) ++ [137]) t_c1030_584_321_137 = true := by
  simp only [t_c1030_584_321_137, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_584_321_133 : Tree := .layer 0x0 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_584_321_133_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [584]) ++ [321]) ++ [133]) t_c1030_584_321_133 = true := by
  simp only [t_c1030_584_321_133, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_584_321 : Tree := .layer 0x0 0x19d50c842ea5e1950c84252167430a8b974621053950d9c842e2a5d58d0086a86ce4217152eac86043 [(292, t_c1030_584_321_292), (268, t_c1030_584_321_268), (176, t_c1030_584_321_176), (168, t_c1030_584_321_168), (164, t_c1030_584_321_164), (161, t_c1030_584_321_161), (148, t_c1030_584_321_148), (145, t_c1030_584_321_145), (140, t_c1030_584_321_140), (137, t_c1030_584_321_137), (133, t_c1030_584_321_133)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_584_321_ok : valid 3 (((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [584]) ++ [321]) t_c1030_584_321 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_c1030_584_321_292_ok, t_c1030_584_321_268_ok, t_c1030_584_321_176_ok, t_c1030_584_321_168_ok, t_c1030_584_321_164_ok, t_c1030_584_321_161_ok, t_c1030_584_321_148_ok, t_c1030_584_321_145_ok, t_c1030_584_321_140_ok, t_c1030_584_321_137_ok, t_c1030_584_321_133_ok, Bool.and_self]

private def t_c1030_584_304 : Tree := .layer 0x0 0x75643120ba8974365210bab218905d44ba1b29085d590c482ea25d0d94842eac862417512e86ca4210cea86421752f0ca8642167543210ba9786543210bab218905d44ba1b2908550dd8842e2a5d590c086a86ec4217152eac86421 [(168, .layer 0x0 0x1950e1c842dea6158d0086ca870e4216f530ac68421 [(133, .layer 0x28c5617521a724688 0x0 [])]),
(164, .layer 0x0 0x1e1590c482ea25d0d94842f0ac862417512e86ca241 [(138, .layer 0x0 0x0 []),
(137, .layer 0xd6e0d52e6521688 0x0 []),
(131, .layer 0xd6e0d539c521688 0x0 [])]),
(161, .layer 0x0 0x1e1590c482ea25d0d94842f0ac862417512e86ca421 []),
(133, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_584_304_ok : valid 3 (((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [584]) ++ [304]) t_c1030_584_304 = true := by
  simp only [t_c1030_584_304, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_584_296 : Tree := .layer 0x0 0x19d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210950dd8842e2a5d58d0086a86ec4217152eac68421 [(261, .layer 0x0 0x1086aec2417134e68ac403843576120b89a73456201c21abb0905c4d39a2b100e10d5d8482e269cd158807086aec2417134e68ac403843576120b89a734562018768543210ba9786543210bb42a19085d4bc32a19085da150c842ea5e1950c482ed0a86421752f0ca86421 [(164, .layer 0x28d6e81039a8e1688 0xa864330ec10f752a6402c98943576120b89a73456201c4a1abb0905c4d39a2b100d50c8661d821eea54c81186eca43128614f7308c24a61 []),
(162, .layer 0x2a1a83ae81a2e4688 0x8943576120b89a73456201c4a1abb0905c4d39a2b100d1286aec2417134e68ac403 [(145, .endScan 0x544a1abb0905c4d39a2b100ea1a83ae0e22e4688)]),
(161, .layer 0x35076b00a5a8e2688 0x8943576120b89a73456201c4a1abb0905c4d39a2b100d1286aec2417134e68ac403 [(146, .endScan 0x544a1abb0905c4d39a2b100f2a361452e28e1688)]),
(131, .layer 0x36128a729432e2688 0x0 [])]),
(164, .layer 0x0 0xca42f08614f7308c24a61 [(145, .layer 0x28d6e810d194e1688 0xca864330e0f7530a48062d []),
(138, .layer 0x0 0x0 []),
(137, .layer 0x30974a151994e1688 0x0 []),
(131, .layer 0x28d6e8103a34e1688 0x0 [])]),
(161, .layer 0x0 0x0 [(148, .layer 0x36a2c1853194e2688 0xca432f08614f7308c42a07 []),
(140, .layer 0x36a0436c0f14e2688 0x0 [])]),
(148, .layer 0x0 0x3290c3a1853dcc2310829cca430e8614f7308c426a1 [(137, .layer 0x2d1b42160e98e2688 0x0 [])]),
(145, .layer 0x0 0x0 [(140, .layer 0x36a0436a0f18e2688 0x0 [])]),
(140, .layer 0x0 0x0 [(131, .layer 0x2dc04d722232e2688 0x0 [])]),
(137, .layer 0x0 0x0 []),
(133, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_584_296_ok : valid 3 (((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [584]) ++ [296]) t_c1030_584_296 = true := by
  simp only [t_c1030_584_296, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_584_292_273 : Tree := .layer 0x0 0x1da150c842ea5e1950c842ed0a86421752f0ca86421768543210ba9786543210bb42a19085d4bc32a18905da150c842ea5e1950c842a86430ec11752ea48062d [(162, .layer 0x6b889550f3322688 0x543218976087ba92504163945c98d2241ea2e48c55182ed30a86421752f0ca86241 [(137, .endScan 0x281ad87281e2e2688)]),
(161, .layer 0x6b8872a0f5322688 0x2a190cc3b043dd4a9021b0d50c8661d821eea5481058ea864330ec10f752a408c63 [(138, .endScan 0x6b8095398d2e2688)]),
(148, .layer 0x28bb40c6ad42a1688 0x3b290cc21853dcc2310829d50c8661d821eea49500d86eca43308614f7308c426a1 []),
(146, .layer 0x2e42e0ec1942e1688 0x3b290cc21853dcc2309029d950dc4a601ee2a504c194aeca43308614f7308c246a1 []),
(140, .layer 0x6b858d4a312e2688 0x0 [(131, .endScan 0x6b858d4a312e2688)]),
(138, .layer 0x25b80d50d192e2688 0x0 [(133, .endScan 0x25b80d50ce12e2688)]),
(137, .layer 0x281add0e5032e2688 0x0 []),
(133, .layer 0x6b8872aa33322688 0x0 []),
(131, .layer 0x6b8872aa1e322688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_584_292_273_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [584]) ++ [292]) ++ [273]) t_c1030_584_292_273 = true := by
  simp only [t_c1030_584_292_273, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_584_292_266 : Tree := .layer 0x0 0xed0a86421752f0ca86421768543210ba9786543210bb42a19085d4bc32a19085da150c842ea5e1950c482ed0a86421752f0ca86421 [(162, .layer 0x0 0xa864330ec10f752a4260c9543219876087ba95213064ac10c9a3b0453dc9289b205da6150c842ea5e1950c482ed30a86421752f0ca86241 []),
(161, .layer 0x5b80d15c5c2e2688 0x2c10c9a3b0453dc9289b204 [(148, .endScan 0x5a068ae2f42e2688),
(146, .endScan 0x3b290d44a1853dcc2309281e8b98c8e163322688)]),
(148, .layer 0x0 0x1d9486610c29ee61188414e [(137, .endScan 0x35430b60c992e4688)]),
(146, .layer 0x0 0x3b290cc21853dcc2309029d90d5c4a241ee268c10594aeca43308614f7308c246a1 []),
(145, .layer 0x5b80d14c5d2e2688 0xb043268ec114f724a26c81 []),
(140, .layer 0x0 0x12a43068ec114f724a26c81 []),
(137, .layer 0x25585c30a532e4688 0x0 []),
(133, .layer 0x5b80d14b992e2688 0x0 []),
(131, .layer 0x5b80d14b8b2e2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_584_292_266_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [584]) ++ [292]) ++ [266]) t_c1030_584_292_266 = true := by
  simp only [t_c1030_584_292_266, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_584_292_265 : Tree := .layer 0x0 0xed0a86421752f0ca86421768543210ba9786543210bb42a19085d4bc32a19085da150c842ea5e1950c482ed0a86421752f0ca86421 [(162, .layer 0x2eb809540f32a1688 0x543218976087ba92503164bb4c2a19085d4bc32a18905da6150c842ea5e1950c482ed30a86421752f0ca86241 []),
(161, .layer 0x2eb8072a0f42a1688 0x543219876087ba95203164aa190cc3b043dd4a901b20ca864330ec10f752a4068c3 [(146, .endScan 0x3b290d44a1853dcc2309281c5b809958ce2e2688)]),
(148, .layer 0x35a04b909992e2688 0x1d9486610c29ee61188414eeca43308614f7308c426a1 []),
(146, .layer 0x5b80996b192e2688 0x1d9486610c29ee61184814eeca43308614f7308c246a1 []),
(145, .layer 0x5175c5e4c4322688 0x190d5c4a241ee268c50194aa864312ec10f7524a608c3 []),
(140, .layer 0x35c2b2109732a4688 0xa864330ec10f7524a602c9 []),
(138, .layer 0x2558616e1132e1688 0xa864312ec10f7524a062c9 []),
(133, .layer 0x2eb8072a8332a1688 0x0 []),
(131, .layer 0x2eb8072a81e2a1688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_584_292_265_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [584]) ++ [292]) ++ [265]) t_c1030_584_292_265 = true := by
  simp only [t_c1030_584_292_265, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_584_292_259 : Tree := .layer 0x0 0xed0a86421752f0ca86421768543210ba9786543210bb42a19085d4bc32a19085da150c842ea5e1950c482ed0a86421752f0ca86421 [(162, .layer 0x6b02d452f38a1688 0xb043268ec114f724a20c877698543210ba9786543120bb4c2a19085d4bc32a18905da6150c842ea5e1950c482ed30a86421752f0ca86241 []),
(161, .layer 0x6b027a82f58a1688 0x543219876087ba95201364aa190cc3b043dd4a9009b2550c8661d821eea5480518ea864330ec10f752a4028c7 []),
(148, .layer 0x35a04b908f12e2688 0xeca43308614f7308c426a1 [(137, .endScan 0x35430a6c1994e4688)]),
(146, .layer 0x20b88b96ac18e2688 0x3b290cc21853dcc2309029ceca43308614f7308c246a1 [(137, .endScan 0x5d4ac04c99ae4688)]),
(145, .layer 0x5b88732c19b22688 0x0 [(140, .endScan 0x5196a741596a4688),
(138, .endScan 0x2518e1561598e2688)]),
(140, .layer 0x6b843558c1ce2688 0x0 []),
(138, .layer 0x2eb009902f1ae2688 0xb043268ec114f724a20c87 []),
(137, .layer 0x2eb8072a819ca1688 0x0 []),
(133, .layer 0x6b027a8a5e8a1688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_584_292_259_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [584]) ++ [292]) ++ [259]) t_c1030_584_292_259 = true := by
  simp only [t_c1030_584_292_259, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_584_292_162 : Tree := .layer 0x0 0x10cea86421752f0ca86241867543210ba9786543120c33aa19085d4bc32a1890619d50c842ea5e1950c4830cea86421752f0ca86241 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_584_292_162_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [584]) ++ [292]) ++ [162]) t_c1030_584_292_162 = true := by
  simp only [t_c1030_584_292_162, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_584_292_161 : Tree := .layer 0x0 0x0 [(148, .layer 0x6a04d54789ae2688 0xca432f08614f7308c42a07 []),
(146, .layer 0x30b08b90b998e2688 0xca432f08614f7308c24a07 []),
(140, .layer 0x6b858d1a318e2688 0x0 []),
(138, .layer 0x5b80d15c598e2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_584_292_161_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [584]) ++ [292]) ++ [161]) t_c1030_584_292_161 = true := by
  simp only [t_c1030_584_292_161, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_584_292_148 : Tree := .layer 0x0 0x3290c3a1853dcc2310829cca430e8614f7308c426a1 [(137, .layer 0x35430a6c1932e4688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_584_292_148_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [584]) ++ [292]) ++ [148]) t_c1030_584_292_148 = true := by
  simp only [t_c1030_584_292_148, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_584_292_146 : Tree := .layer 0x0 0x3290c3a1853dcc2309029cca430e8614f7308c246a1 [(137, .layer 0x5d4ac04cab2e4688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_584_292_146_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [584]) ++ [292]) ++ [146]) t_c1030_584_292_146 = true := by
  simp only [t_c1030_584_292_146, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_584_292_145 : Tree := .layer 0x0 0x0 [(140, .layer 0x251b0a5615b2a4688 0x0 []),
(138, .layer 0x35a0e1531a3322688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_584_292_145_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [584]) ++ [292]) ++ [145]) t_c1030_584_292_145 = true := by
  simp only [t_c1030_584_292_145, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_584_292_140 : Tree := .layer 0x0 0x0 [(131, .layer 0x6b843558c62e2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_584_292_140_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [584]) ++ [292]) ++ [140]) t_c1030_584_292_140 = true := by
  simp only [t_c1030_584_292_140, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_584_292_138 : Tree := .layer 0x0 0x0 [(133, .layer 0x25b80d5039c2e2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_584_292_138_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [584]) ++ [292]) ++ [138]) t_c1030_584_292_138 = true := by
  simp only [t_c1030_584_292_138, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_584_292_137 : Tree := .layer 0x0 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_584_292_137_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [584]) ++ [292]) ++ [137]) t_c1030_584_292_137 = true := by
  simp only [t_c1030_584_292_137, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_584_292_133 : Tree := .layer 0x0 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_584_292_133_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [584]) ++ [292]) ++ [133]) t_c1030_584_292_133 = true := by
  simp only [t_c1030_584_292_133, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_584_292_131 : Tree := .layer 0x0 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_584_292_131_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [584]) ++ [292]) ++ [131]) t_c1030_584_292_131 = true := by
  simp only [t_c1030_584_292_131, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_584_292 : Tree := .layer 0x0 0x19d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a189059d50c842ea5e1950c8420a42ce8615172e8c24a61 [(273, t_c1030_584_292_273), (266, t_c1030_584_292_266), (265, t_c1030_584_292_265), (259, t_c1030_584_292_259), (162, t_c1030_584_292_162), (161, t_c1030_584_292_161), (148, t_c1030_584_292_148), (146, t_c1030_584_292_146), (145, t_c1030_584_292_145), (140, t_c1030_584_292_140), (138, t_c1030_584_292_138), (137, t_c1030_584_292_137), (133, t_c1030_584_292_133), (131, t_c1030_584_292_131)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_584_292_ok : valid 3 (((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [584]) ++ [292]) t_c1030_584_292 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_c1030_584_292_273_ok, t_c1030_584_292_266_ok, t_c1030_584_292_265_ok, t_c1030_584_292_259_ok, t_c1030_584_292_162_ok, t_c1030_584_292_161_ok, t_c1030_584_292_148_ok, t_c1030_584_292_146_ok, t_c1030_584_292_145_ok, t_c1030_584_292_140_ok, t_c1030_584_292_138_ok, t_c1030_584_292_137_ok, t_c1030_584_292_133_ok, t_c1030_584_292_131_ok, Bool.and_self]

private def t_c1030_584_289 : Tree := .layer 0x0 0x33aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a19084 [(276, .layer 0x0 0xa430ce86150f728c42a07768543210ba9786543120bb42a19085d4bc32a19085da150c842ea5e1950c842ed0a86421752f0ca86421768543210ba9786543210bb42a19085d4bc32a18905da150c842ea5e1950c842a430ce8615172e8c42a07 [(145, .layer 0x28d2dc18ccc2a2688 0xa864330ec10f7520a846c3 [(138, .endScan 0x28d2dc0665c2a2688)]),
(140, .layer 0x28d0696e21b2a2688 0x0 [(131, .endScan 0x30b331453a32a2688)]),
(138, .layer 0x35a187103ae322688 0x0 [(133, .endScan 0x5b8071635e322688)]),
(137, .layer 0x35a187321a9322688 0x0 []),
(133, .layer 0x5b80732c6b322688 0x0 []),
(131, .layer 0x35a18732075322688 0x0 [])]),
(268, .layer 0x0 0x3b42a19085d4bc32a18905da150c842ea5e1950c842ed0a86421752f0ca86421768543210ba9786543210bb42a19085d4bc32a19085da150c842ea5e1950c482ed0a86421752f0ca86421 [(148, .layer 0x3b85396a1c322688 0x3b290cc21853dcc2310829d50c8625d821eea414c9186eca43308614f7308c426a1 []),
(146, .layer 0x2ea208d11ae2e2688 0x1d9486610c29ee61184814e [(137, .endScan 0x5cedc0685c2a2688)]),
(145, .layer 0x2ea2099a1a92e2688 0x0 [(138, .endScan 0x35c2d8109992e2688)]),
(138, .layer 0x35c2d8111332e2688 0xa864312ec10f7520a462c9 []),
(137, .layer 0x5cedd00d0b2a2688 0x0 []),
(133, .layer 0x2ba30d2a18b322688 0x0 []),
(131, .layer 0x2ea2099a2352e2688 0x0 [])]),
(148, .layer 0x0 0x3290c3a1853dcc2310829cca430e8614f7308c426a1 [(137, .layer 0x35cc5808b332a2688 0x0 [])]),
(145, .layer 0x0 0x0 [(140, .layer 0x35b0614a1a32e2688 0x0 [])]),
(140, .layer 0x0 0x0 [(131, .layer 0x5b30d5a3842e2688 0x0 [])]),
(137, .layer 0x0 0x0 []),
(133, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_584_289_ok : valid 3 (((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [584]) ++ [289]) t_c1030_584_289 = true := by
  simp only [t_c1030_584_289, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_584_276 : Tree := .layer 0x0 0x33aa19085d4bc32a190859d50c842ea5e1950c482cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8624167543210ba9786543210a90bb218545cba310829ca42ec8615172e8c426a1 [(265, .layer 0x0 0x2a1c0933845bd49821328d50e049d822dea508c1946a430ec86150f728c4260b768543210ba9786543210bb42a19085d4bc32a18905da150c842ea5e1950c842ed0a86421752f0ca86421768543210ba9786543210bb42a19085d4bc32a19085da150c842ea5e1950c482ed0a86421752f0ca86421 [(138, .layer 0x5586744d51664688 0xa864312ec10f75248062cb []),
(133, .layer 0x5586748995664688 0x0 []),
(131, .layer 0x55867489aa664688 0x0 [])]),
(146, .layer 0x0 0x433aa19085d4bc32a1890619d50c842ea5e1950c4830cea86421752f0ca86241 []),
(145, .layer 0x0 0xa86c250e0f71528064ca3 [(138, .layer 0x28b9a632a0e864688 0x0 [])]),
(140, .layer 0x0 0x0 [(131, .layer 0x30b33142a74662688 0x0 [])]),
(138, .layer 0x0 0x0 [(133, .layer 0x2bb809909ab262688 0x0 [])]),
(137, .layer 0x0 0x0 []),
(133, .layer 0x0 0x0 []),
(131, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_584_276_ok : valid 3 (((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [584]) ++ [276]) t_c1030_584_276 = true := by
  simp only [t_c1030_584_276, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_584_273 : Tree := .layer 0x0 0x67543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842 [(268, .layer 0x0 0x5438126708b7a932406519da150c842ea5e1950c482ed0a86421752f0ca86421768543210ba9786543210bb42a19085d4bc32a18905da150c842ea5e1950c842ed0a86421752f0ca86421768543210ba9786543210bb42a19085d4bc32a19085da150c842ea5e1950c482ed0a86421752f0ca86421 [(138, .layer 0x35c2d813131662688 0xa864312ec10f75208462cb []),
(133, .layer 0x35c2d80a634662688 0x0 []),
(131, .layer 0x35c2d80a626662688 0x0 [])]),
(140, .layer 0x0 0x0 [(131, .layer 0x20af0d5ab84262688 0x0 [])]),
(137, .layer 0x0 0x0 []),
(133, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_584_273_ok : valid 3 (((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [584]) ++ [273]) t_c1030_584_273 = true := by
  simp only [t_c1030_584_273, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_584_268 : Tree := .layer 0x0 0x67543210ba9786543210b3aa19085d4bc32a189059d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543120b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a189059d50c842ea5e1950c842 [(259, .layer 0x0 0x144a0d1d8229ee48c411963b42a19085d4bc32a19085da150c842ea5e1950c482ed0a86421752f0ca86421768543210ba9786543210bb42a19085d4bc32a18905da150c842ea5e1950c842ed0a86421752f0ca86421768543210ba9786543210bb42a19085d4bc32a19085da150c842ea5e1950c482ed0a86421752f0ca86421 [(138, .layer 0x35b06153233862688 0x10a25268ec114f7246208cb []),
(137, .layer 0x5ceac40993a64688 0x0 [])]),
(138, .layer 0x0 0x10cea86421752f0ca86241 []),
(137, .layer 0x0 0x0 []),
(133, .layer 0x0 0x0 []),
(131, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_584_268_ok : valid 3 (((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [584]) ++ [268]) t_c1030_584_268 = true := by
  simp only [t_c1030_584_268, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_584_265 : Tree := .layer 0x0 0xcea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca86421 [(133, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_584_265_ok : valid 3 (((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [584]) ++ [265]) t_c1030_584_265 = true := by
  simp only [t_c1030_584_265, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_584_261 : Tree := .layer 0x0 0x19d50c842ea5e1950c842cea86421752f0ca8624167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c482cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a189059d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c482cea86421752f0ca86421 [(131, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_584_261_ok : valid 3 (((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [584]) ++ [261]) t_c1030_584_261 = true := by
  simp only [t_c1030_584_261, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_584 : Tree := .layer 0x0 0x86ca4217350eca680434365210b9a876534210a1b29085cd43b29a010d0d94842e6a1d94d084286ca4217350eca68421 [(517, t_c1030_584_517), (324, t_c1030_584_324), (321, t_c1030_584_321), (304, t_c1030_584_304), (296, t_c1030_584_296), (292, t_c1030_584_292), (289, t_c1030_584_289), (276, t_c1030_584_276), (273, t_c1030_584_273), (268, t_c1030_584_268), (265, t_c1030_584_265), (261, t_c1030_584_261)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_584_ok : valid 4 ((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [584]) t_c1030_584 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_c1030_584_517_ok, t_c1030_584_324_ok, t_c1030_584_321_ok, t_c1030_584_304_ok, t_c1030_584_296_ok, t_c1030_584_292_ok, t_c1030_584_289_ok, t_c1030_584_276_ok, t_c1030_584_273_ok, t_c1030_584_268_ok, t_c1030_584_265_ok, t_c1030_584_261_ok, Bool.and_self]

private def t_c1030_580_545 : Tree := .layer 0x0 0xe42ca8615370ec842a0772165430a9b876421503ba190b284dd43b128218ce42ca8615370ec842a0772165430a9b876421503b90b2a1854dc3b210a81dc85950c2a6e1d908540e743216509ba876250431995d0c482ea25d0d94842e42ca8615370ec842a0772165430a9b876421503b2ba19085d44bb2a19085c85950c2a6e1d908540ee42ca8615370ec842a07 [(296, .layer 0x0 0x1e10c859426e9e189410c60782165430a9b7864215039e10c859426e9e189410c6f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842435687210b89a75634021b2a1c39085c54bab1a010d950e1c842e2a5d58d0482ca870e4217152eac68421 [(259, .layer 0x6109820b0a3511e3628d1688 0x9435687210b89a75634012ca1ab439085c4d3ab1a009650d5a1c842e269d58d004a43c90b2a1854dbc3210a81e50d5a1c842e269d58d004b286ad0e4217134eac680258796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(146, .endScan 0x10f5242ca861536f0c842a079a435687210b89a75634012c3b2d4a18905d3cc21b2890751704e10e6951688),
(145, .endScan 0x2690d5a1c842e269d58d004a2ebac10879468b4430a3511eb0a8d1688),
(133, .endScan 0x35a36118a628d1688)]),
(162, .layer 0x2d1360c63628d1688 0xe4312ca68152f7042c80a74321756980798ba510362490f242ca861536f0c842a07 [(145, .endScan 0x3a1950ab4c03cdd42882311ed130cf0b0a8d1688),
(140, .endScan 0x5d661a115a8d1688)]),
(146, .layer 0x351704e10f4951688 0x3cc10b2a1854dbc3210a81de6085950c2a6de1908540eecb308624174f3086ca241 []),
(145, .layer 0x2d13059e1618d1688 0x0 [(140, .endScan 0x5ba6a3109c8d1688),
(138, .endScan 0x6b85d058998d1688)]),
(140, .layer 0x5ba6a342138d1688 0x0 [(131, .endScan 0x5ba6a342138d1688)]),
(138, .layer 0x6b85d01b138d1688 0x10f28642ca1374f0c4a0863 []),
(137, .layer 0x2d13059e1618d1688 0x0 []),
(131, .layer 0x2d136418c6c8d1688 0x0 [])]),
(290, .layer 0x0 0x1e10c859426e9e189410c63c2190b284dd3c3128218cf042ca861536f0c842a07782165430a9b786421503bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c84242f0ca6815316e42c80a73c2190b284dd43b128218cf042ca8615370ec842a07 [(273, .layer 0xc1048207094695eb014d1688 0x10c86559e0225ee8114588f0f28642ca1374f0c4a086310f242ca861536f0c842a078792165430a9b786421503c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c84286522ad0e11374ea208c47 [(140, .endScan 0x4a190d2b3c044bdd0228b11e0d45d358194d1688),
(138, .endScan 0x4c3d2190b284dd3c3128218f09469758194d1688),
(137, .endScan 0x5d3095ea214d1688)]),
(265, .layer 0xc10482074146b1eb014d1688 0x86432acf0112f7406a2c4987943216509ba78625043188792165430a9b786421503c3c90b2a1854dbc3210a81e1e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(145, .endScan 0x6543219a87087ba91530462c3d490b2a1854dbc3210a81f510695ea214d1688),
(140, .endScan 0x43d4a190b284dd3c3128218f41459b58194d1688),
(138, .endScan 0x4c3d2190b284dd3c3128218f4146b358194d1688)]),
(145, .layer 0x3094695eb014d1688 0x1e6085950c2a6de1908540ef3042ca861536f0c842a07 []),
(138, .layer 0x2c185d2e3034d1688 0x42f12ca68152f1642c80a7 []),
(137, .layer 0x34146b1eb014d1688 0x0 []),
(131, .layer 0x2c1a5c1dc444d1688 0x0 [])]),
(266, .layer 0x0 0x3c10b2a1854dbc3210a81de085950c2a6de1908540e786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f042ca8615370ec842a07 [(137, .layer 0x3412ed458116d1688 0x0 [])])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_580_545_ok : valid 3 (((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [580]) ++ [545]) t_c1030_580_545 = true := by
  simp only [t_c1030_580_545, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_580_521_321 : Tree := .layer 0x0 0x721865340a97b8216430583b2c218905d3cc21b29085e1950c842ea5e1950c842f0ca86421752f0ca86421218765430a98b7642103590c3b2a1854c5bb21081ad95e10c482ea25d0d94482caf0862417512e86ca42110c3b2a1854c5bb21081ad950de0842e2a5d58d0086ca86f04217152eac86043 [(290, .layer 0x21054206d10e1a60d3855688 0x490c3b2a1854c5bb21081ae4861d950c2a62dd90840d69218765430a98b76421035c90c3b2a1854c5bb21081ae4861d950c2a62dd90840d72430eca8615316ec84206b96543218708ba97605143290ecb28624174f3086ca4218796543210ba9786543210c3cb2a19085d4bc32a190864861d950c2a62dd90840d70caf2862417512e86ca421 [(168, .endScan 0x32a1bc549085bc54ab1a08161d0d5aa4482de6a0d1580870eca87524216f530ac68043876543a9210b7a985634120c3b2a1d49085bd4c2b1a10875130b2879a851688),
(164, .endScan 0xa943218765098ba76203514bb290c1a4d03d45c8992b20751761284638d168843b2cd218905d3cc21b28906d7809b0762851688),
(138, .endScan 0x5490c3b2a1854c5bb21081ae514e1b075a854688)]),
(168, .layer 0x351305650f3851688 0x7435698120b79a83456021bb2a1cc1085bd4c2b1a010dd950e60842dea6158d0482eca87304216f530ac68421 [(131, .endScan 0x25a30d60cd3851688)]),
(164, .layer 0x2d7805360ec851688 0xecb128624174f3086ca241 [(145, .endScan 0x3b2a190d4c03dd4c292018b7097612d08b8d1688),
(138, .endScan 0x2dc4050675c856688),
(131, .endScan 0x2d7805360ec851688)]),
(162, .layer 0x251741760d3851688 0x7218965340a97b82164035b90c4b29a054bdc10b2182cecb128624174f3086ca421 [(145, .endScan 0x4b90c5329a054bdc10b2182f512ec2508b8d1688)]),
(161, .layer 0x3516612b0f2851688 0x3a190c4b284bdd413182a0d0e432ca68152f7042c860b [(146, .endScan 0x3b2d44a18905d3cc21b2890751661187aa851688),
(138, .endScan 0x2dce0130d5a851688)]),
(146, .layer 0x251740f60d5851688 0x1d9486610c29ee61184814eecb308624174f3086ca241 []),
(145, .layer 0x260f51aca118d1688 0x1d50d84a241ee6a0c50194ae4312ca68152f7042c860b []),
(140, .layer 0x25c30762173851688 0xe4330ca68152f7042c860b []),
(138, .layer 0x2d0e6136153851688 0xe4312ca68152f7042c806b []),
(133, .layer 0x251740eec13851688 0x0 []),
(131, .layer 0x251740eec1a851688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_580_521_321_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [580]) ++ [521]) ++ [321]) t_c1030_580_521_321 = true := by
  simp only [t_c1030_580_521_321, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_580_521_296 : Tree := .layer 0x0 0xe430ca68152f7042c860b0f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842435687120b89a73456021b2a1c39085c54bab1a010d950e1c842e2a5d58d0482ca870e4217152eac68421 [(259, .layer 0x61058206e1a0d2d81a651688 0x9435687120b89a73456012ca1ab438905c4d39a2b009650d5a1c482e269cd15804b286ad0e2417134e68ac0259435687120b89a73456012a190cab3c044bdd009ab1248796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(164, .endScan 0x4d21ab438905c4d39a2b0096ec2616866271168843b2cd218905d3cc21b289046a06965ce2651688),
(162, .endScan 0x21c866994d02a5ee085900d6ca87530e42170f52ac682056543a987210b87a95634102b2a1d4c39085c3d4ab1a08174a36a288e2651688),
(133, .endScan 0x2e1a0d2d81a651688)]),
(164, .layer 0x6a06965cd4651688 0xecb128624174f3086ca241 [(145, .endScan 0x3b2a190d4c03dd4c292018b751a2a0578c711688),
(138, .endScan 0x34a308296ac791688),
(131, .endScan 0x6a06965cd4651688)]),
(162, .layer 0x36b00b2c19a651688 0x7218965340a97b82164035b90c4b29a054bdc10b2182cecb128624174f3086ca421 [(145, .endScan 0x4b90c5329a054bdc10b2182f6a24a28ce2651688)]),
(161, .layer 0x3513694415a651688 0x4321756890798ba3105624ba190c4b284bdd413182a0d0e432ca68152f7042c860b [(146, .endScan 0x52b3c4a18905d3c4a1b289045770ce6162851688)]),
(146, .layer 0x35a304e0af4851688 0x1d9486610c29ee61184814eecb308624174f3086ca241 []),
(145, .layer 0x69acd40ad4651688 0x1d590c4a601eea6100c594ae4312ca68152f7042c860b []),
(140, .layer 0x251a6a350d4651688 0xe4330ca68152f7042c860b []),
(138, .layer 0x3097543581c651688 0xe4312ca68152f7042c806b []),
(133, .layer 0x261a8d64a13651688 0x0 []),
(131, .layer 0x261a8d64a1a651688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_580_521_296_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [580]) ++ [521]) ++ [296]) t_c1030_580_521_296 = true := by
  simp only [t_c1030_580_521_296, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_580_521_292 : Tree := .layer 0x0 0x721865340a97b821643058f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca864210caf0862417512e86ca241 [(273, .layer 0x610582060dae164a116d1688 0x10e432ca68152f7042c860b21e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c842ca864330e11752ea48062d [(162, .endScan 0x10e4334ca68152f7042c806b87219a65340a97b82164305c3b2cd218905d3cc21b290840974d758116d1688),
(161, .endScan 0x980b56984a5b45a210e864334ca12f7504c60a8376589a43120ba7894365120bb2c4d218905d3c4a1b290870b361650a16d1688),
(146, .endScan 0x876521a9430a7b984612053c3b2d4a18905d3cc21b289075940ba0ca16d1688),
(140, .endScan 0x4390d4b29a054bdc10b2182c6b6cc260a16d1688),
(138, .endScan 0x4390cd329a054bdc10b201aee12dc04ca16d1688),
(133, .endScan 0x25d86160aa16d1688),
(131, .endScan 0x30b361658116d1688)]),
(266, .layer 0xc10482070b35434a1c651688 0x1242ca690e11536e4a26c8192165348708a9b72513640c90b29a438454db9289b2048721965340a97b82164305a48594d21c22a6dc944d9030f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(161, .endScan 0x43a190cd3284bdd413182a0f6028b2e51b8516884c390d329a054bdc10b2182f0b354350e4651688),
(146, .endScan 0x876521a9430a7b984612053c3b2d4a18905d3cc21b289076028b1dca3851688),
(145, .endScan 0x4390cd329a054bdc10b2182f0b354340ec651688)]),
(259, .layer 0x610582070b361658426d1688 0x1242ca690e11536e4a20c8792165348708a9b72510643c90b29a438454db9288321c8721965340a97b82164305c90b29a438454db9288321e48594d21c22a6dc944190f0f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(146, .endScan 0x876521a9430a7b984612053c3b2d4a18905d3cc21b28906d030ce3d62851688),
(145, .endScan 0x87564312a907ba984031652c390cd329a054bdc10b2182f0b3616580a6d1688)]),
(162, .layer 0x28d2e12cc1a651688 0x7218965340a97b82164035b90c4b29a054bdc10b2182cecb128624174f3086ca421 [(145, .endScan 0x4b90c5329a054bdc10b2182c0974d7580a6d1688)]),
(161, .layer 0x35136a24a1a651688 0x3a190c4b284bdd413182a0d0e432ca68152f7042c860b [(146, .endScan 0x3b2d44a18905d3cc21b28906d030ce6aa3851688),
(138, .endScan 0x4b85d3581a651688)]),
(146, .layer 0x2d030ce3d54851688 0x1d9486610c29ee61184814eecb308624174f3086ca241 []),
(145, .layer 0x20dae164a116d1688 0x1d590c4a601eea6100c594ae4312ca68152f7042c860b []),
(140, .layer 0x6b6cc262146d1688 0xe4330ca68152f7042c860b []),
(138, .layer 0x6b609ae813651688 0xe4312ca68152f7042c806b []),
(133, .layer 0x25d86160a546d1688 0x0 []),
(131, .layer 0x20dae164a426d1688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_580_521_292_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [580]) ++ [521]) ++ [292]) t_c1030_580_521_292 = true := by
  simp only [t_c1030_580_521_292, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_580_521_290 : Tree := .layer 0x0 0x721865340a97b821643059e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421217865340a98b7216403590bc329a054c5b90b2182ccaf0862417512e86ca421 [(273, .layer 0x610982040d35d64a116d1688 0x10e432ca68152f7042c860b43cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c843042f2ca6815316e42c860b [(161, .endScan 0x1950c86a61c21eea54410d8b0e864334ca12f7504c60a8376589a43120ba7894365120bb2c4d218905d3c4a1b2908469a89ad8116d1688),
(146, .endScan 0x876521a9430a7b984612053c3b2d4a18905d3cc21b2890758e81a0ca1ad1688),
(140, .endScan 0x4390d4b29a054bdc10b2182c6aedc260a18d1688),
(138, .endScan 0x4390cd329a054bdc10b201ae0c35a358a16d1688),
(133, .endScan 0x24c35d40aa16d1688),
(131, .endScan 0xd74d2d8116d1688)]),
(161, .layer 0x5cf49403744d1688 0x3a190c4b284bdd413182a0d0e432ca68152f7042c860b [(146, .endScan 0x3b2d44a18905d3cc21b289045d740e51a3451688),
(138, .endScan 0x34146b3561c451688)]),
(146, .layer 0x3582e0e50f4451688 0x1d9486610c29ee61184814eecb308624174f3086ca241 []),
(145, .layer 0xd35d64a116d1688 0x1d590c4a601eea6100c594ae4312ca68152f7042c860b []),
(140, .layer 0x3612c16a833651688 0xe4330ca68152f7042c860b []),
(138, .layer 0x6b3096e8c3451688 0xe4312ca68152f7042c806b []),
(133, .layer 0x25c34d44a13651688 0x0 []),
(131, .layer 0x358c6940a664d1688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_580_521_290_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [580]) ++ [521]) ++ [290]) t_c1030_580_521_290 = true := by
  simp only [t_c1030_580_521_290, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_580_521_289 : Tree := .layer 0x0 0x721865340a97b82164305bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca864212190bc3284c5d393182a0ce430ca6815316e42c860b [(274, .layer 0x6109420ad10619cd54651688 0x2559e10c482ea25d0d944829567843120ba8974365120cab3c218905d44ba1b28906559e10c482ea25d0d944832acf0862417512e86ca2418796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8432acf0862417512e86ca241 [(133, .endScan 0x2d10619cd5c451688)]),
(266, .layer 0x410582074146d2d8c3451688 0x86432ad0e112f740a62c4908721965340a97b82164305c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(146, .endScan 0x876521a9430a7b984612053c3b2d4a18905d3cc21b2890760ec168ca3851688),
(145, .endScan 0x4390cd329a054bdc10b2182f4146d2d623451688),
(140, .endScan 0x4390d4b29a054bdc10b2182e6144d6e623451688),
(133, .endScan 0x34146d2d81b451688)]),
(146, .layer 0x2d10619cd54651688 0x1d9486610c29ee61184814eecb308624174f3086ca241 []),
(145, .layer 0x69a88f5b014d1688 0x1d590c4a601eea6100c594ae4312ca68152f7042c860b []),
(140, .layer 0x3612c62d833451688 0xe4330ca68152f7042c860b []),
(138, .layer 0x30a26d2c153651688 0xe4312ca68152f7042c806b []),
(133, .layer 0x6b309abb03451688 0x0 []),
(131, .layer 0x57669a819a851688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_580_521_289_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [580]) ++ [521]) ++ [289]) t_c1030_580_521_289 = true := by
  simp only [t_c1030_580_521_289, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_580_521_274 : Tree := .layer 0x0 0x3c32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a1908594861d0c2a2e5d184814ecb0e862417512e86ca241 [(145, .layer 0x358e81741918d1688 0x1d590c4a601eea6100c594ae4312ca68152f7042c860b []),
(140, .layer 0x2dc304e3174851688 0xe4330ca68152f7042c860b []),
(138, .layer 0x69a816bd13851688 0xe4312ca68152f7042c806b []),
(133, .layer 0x2d10619c5ab851688 0x0 []),
(131, .layer 0x2d10619c7aa851688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_580_521_274_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [580]) ++ [521]) ++ [274]) t_c1030_580_521_274 = true := by
  simp only [t_c1030_580_521_274, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_580_521_273 : Tree := .layer 0x0 0x786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085590c4a1c22ea5d00c594a42f0ca6815316e42c860b [(140, .layer 0x6aed984c142d1688 0xe4330ca68152f7042c860b []),
(138, .layer 0x20c35ac6b142d1688 0xe4312ca68152f7042c806b []),
(133, .layer 0x68f59a81542d1688 0x0 []),
(131, .layer 0x2e1a50f4b022d1688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_580_521_273_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [580]) ++ [521]) ++ [273]) t_c1030_580_521_273 = true := by
  simp only [t_c1030_580_521_273, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_580_521_268 : Tree := .layer 0x0 0x786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842430eca6815316e42c860b [(138, .layer 0x20d75622a34651688 0xe4312ca68152f7042c806b []),
(133, .layer 0x3682872d434651688 0x0 []),
(131, .layer 0x3612c62d506651688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_580_521_268_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [580]) ++ [521]) ++ [268]) t_c1030_580_521_268 = true := by
  simp only [t_c1030_580_521_268, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_580_521_266 : Tree := .layer 0x0 0xf0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c84242f0ca6815316e42c806b [(133, .layer 0x30b2ec2442b651688 0x0 []),
(131, .layer 0x30a26d2c62a651688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_580_521_266_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [580]) ++ [521]) ++ [266]) t_c1030_580_521_266 = true := by
  simp only [t_c1030_580_521_266, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_580_521_261 : Tree := .layer 0x0 0xf0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 [(131, .layer 0x2cc35ce0b02651688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_580_521_261_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [580]) ++ [521]) ++ [261]) t_c1030_580_521_261 = true := by
  simp only [t_c1030_580_521_261, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_580_521_259 : Tree := .layer 0x0 0x1e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_580_521_259_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [580]) ++ [521]) ++ [259]) t_c1030_580_521_259 = true := by
  simp only [t_c1030_580_521_259, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_580_521 : Tree := .layer 0x0 0x42eca6815316e42c860b065743120ba8974365210885d950c2a62dd9084c16cae864217512eca86421 [(321, t_c1030_580_521_321), (296, t_c1030_580_521_296), (292, t_c1030_580_521_292), (290, t_c1030_580_521_290), (289, t_c1030_580_521_289), (274, t_c1030_580_521_274), (273, t_c1030_580_521_273), (268, t_c1030_580_521_268), (266, t_c1030_580_521_266), (261, t_c1030_580_521_261), (259, t_c1030_580_521_259)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_580_521_ok : valid 3 (((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [580]) ++ [521]) t_c1030_580_521 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_c1030_580_521_321_ok, t_c1030_580_521_296_ok, t_c1030_580_521_292_ok, t_c1030_580_521_290_ok, t_c1030_580_521_289_ok, t_c1030_580_521_274_ok, t_c1030_580_521_273_ok, t_c1030_580_521_268_ok, t_c1030_580_521_266_ok, t_c1030_580_521_261_ok, t_c1030_580_521_259_ok, Bool.and_self]

private def t_c1030_580_322 : Tree := .layer 0x0 0x75643210ba89765431208eac864217512eca862411d590c842ea25d950c4823ab219085d44bb2a1890465743120ba798436521099d50c842ea5e1950c842eac864217512eca8624175643210ba8976543120bab219085d44bb2a18905d590c842ea25d950c482eac864217512eca8624175643210ba8976543120bab219085d44bb2a18905d590c842ea25d950c482eac864217512eca86241 [(193, .layer 0x0 0x875643210ba8976543120a1d590c842ea25d950c482caf08624174f3086ca421875643210ba8976543120b2a190c383dd4c3029218d950de0842dea6158d0086ca86f04216f530ac86043 [(140, .layer 0x28836159d13b11688 0x0 [])]),
(168, .layer 0x0 0x10eac864217512eca8624132a1c39085bd4c2b1a010e1d590c842ea25d950c482ca870e4216f530ac68421 [(133, .layer 0x251a6a0239d711688 0x0 [])]),
(164, .layer 0x0 0xcaf08624174f3086ca241 [(145, .layer 0x57a6a04cd1b11688 0xca864330e0f7530a48062d []),
(138, .layer 0x0 0x0 []),
(137, .layer 0x5736a04cd1b11688 0x0 []),
(131, .layer 0x5736a04c5ab11688 0x0 [])]),
(161, .layer 0x0 0x875643210ba8976543120a1d590c842ea25d950c482caf08624174f3086ca421 [(140, .layer 0x5976a01d1b511688 0x0 [])]),
(148, .layer 0x0 0x32c3a18905d3cc21b29085961d0c482e9e610d94842cb0e8624174f3086ca421 []),
(145, .layer 0x0 0x21d590c842ea25d950c482ca86250e0f75308064ca3 []),
(140, .layer 0x0 0x0 [(131, .layer 0x5976a033a2711688 0x0 [])]),
(137, .layer 0x0 0x0 []),
(133, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_580_322_ok : valid 3 (((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [580]) ++ [322]) t_c1030_580_322 = true := by
  simp only [t_c1030_580_322, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_580_321_268 : Tree := .layer 0x0 0x3b2c218905d3cc21b29085da150c842ea5e1950c842ed0a86421752f0ca86421 [(168, .layer 0x5d45cd9c14314688 0x5436798120b78a93456201bb2a1cc1085bd4c2b1a010dd950e60842dea6158d0482eca87304216f530ac68421 [(131, .endScan 0x5d45cd9c14314688)]),
(164, .layer 0x25c05cd518b314688 0x543218976087ba90632541b10ba9a4c03d4c59289b204ecb128624174f3086ca241 [(145, .endScan 0x3b2a190d4c03dd4c292018b65c02cd8d4d314688),
(131, .endScan 0x25c05cd518b314688)]),
(162, .layer 0x25c30ad9172314688 0x521348967087ab923061548ecb128624174f3086ca421 [(145, .endScan 0x25c30ae878a314688),
(137, .endScan 0x25cc0d05c5a315688)]),
(161, .layer 0x25c30559173314688 0x1d96250c482e9e610d94482ecb128624174f3086ca421 [(138, .endScan 0x25cc0ba8c5a314688)]),
(148, .layer 0x25c05cd9195314688 0x3b2cc218905d3cc21b29085d96610c482e9e610d94842ecb308624174f3086ca421 []),
(146, .layer 0x25c304d9175314688 0x1d96610c482e9e610d94482ecb308624174f3086ca241 []),
(145, .layer 0x25c3055d0f1314688 0xeca8625300f75308062ca5 []),
(138, .layer 0x25c30559173314688 0xa864312ec10f7520c462a9 []),
(137, .layer 0x5d30662a33315688 0x0 []),
(133, .layer 0x25c3055b235314688 0x0 []),
(131, .layer 0x25c3055b22e314688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_580_321_268_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [580]) ++ [321]) ++ [268]) t_c1030_580_321_268 = true := by
  simp only [t_c1030_580_321_268, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_580_321_266 : Tree := .layer 0x0 0x3b2c218905d3cc21b29085da150c842ea5e1950c842ed0a86421752f0ca86421 [(168, .layer 0x25070d6e0d3314688 0xa86cf302416f15268ac2053b2a1cc1085bd4c2b1a010dd950e60842dea6158d0482eca87304216f530ac68421 [(133, .endScan 0x25a30d560cb314688)]),
(164, .layer 0x25d80568673314688 0x521348967087ab913062548ecb128624174f3086ca241 [(145, .endScan 0x35830543b8b314688),
(137, .endScan 0x25d8075039d314688)]),
(162, .layer 0x25c33159172314688 0x543218976087ba90631542b290b9a4c03d45c8a91b204ecb128624174f3086ca421 [(145, .endScan 0x3b2a190d4c03dd4c28a01937594615078b314688),
(133, .endScan 0x25c331591aa314688)]),
(161, .layer 0x251731a8c53314688 0x1d96250c482e9e610d94482ecb128624174f3086ca421 [(140, .endScan 0x25c30748b9a314688)]),
(148, .layer 0x35830750771314688 0x1d96610c482e9e610d94842ecb308624174f3086ca421 []),
(146, .layer 0x5973199c15314688 0x3b2cc218905d3cc21b28905d96610c482e9e610d94482ecb308624174f3086ca241 []),
(145, .layer 0x359460ea0f1314688 0xeca8625300f75308064ca3 []),
(140, .layer 0x25c30751173314688 0xa864312ec10f7520c264a9 []),
(137, .layer 0x250ce1adc13314688 0x0 []),
(133, .layer 0x250c61adcd1314688 0x0 []),
(131, .layer 0x59731ab382314688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_580_321_266_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [580]) ++ [321]) ++ [266]) t_c1030_580_321_266 = true := by
  simp only [t_c1030_580_321_266, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_580_321_168 : Tree := .layer 0x0 0x32a1c39085bd4c2b1a010d950e1c842dea6158d0482ca870e4216f530ac68421 [(133, .layer 0x251a0476a19715688 0x0 []),
(131, .layer 0x2d13098e21a715688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_580_321_168_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [580]) ++ [321]) ++ [168]) t_c1030_580_321_168 = true := by
  simp only [t_c1030_580_321_168, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_580_321_164 : Tree := .layer 0x0 0xcaf08624174f3086ca241 [(145, .layer 0x5d8851d0f1915688 0xca864330e0f7530a48062d []),
(138, .layer 0x2dd80518373911688 0x0 []),
(137, .layer 0x2d7805360e9911688 0x0 []),
(131, .layer 0x5d6099d232711688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_580_321_164_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [580]) ++ [321]) ++ [164]) t_c1030_580_321_164 = true := by
  simp only [t_c1030_580_321_164, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_580_321_162 : Tree := .layer 0x0 0xcaf08624174f3086ca421 [(145, .layer 0x2d62618e0d1915688 0xca864330e0f7530a28064d []),
(140, .layer 0x25c30b19173511688 0x0 []),
(137, .layer 0x251741760d1711688 0x0 []),
(133, .layer 0x5774176213911688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_580_321_162_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [580]) ++ [321]) ++ [162]) t_c1030_580_321_162 = true := by
  simp only [t_c1030_580_321_162, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_580_321_161 : Tree := .layer 0x0 0x195e10c482e9e610d94482caf08624174f3086ca421 [(140, .layer 0x25170d61c1b511688 0x0 []),
(138, .layer 0x2d1061a62eb511688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_580_321_161_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [580]) ++ [321]) ++ [161]) t_c1030_580_321_161 = true := by
  simp only [t_c1030_580_321_161, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_580_321_148 : Tree := .layer 0x0 0x32c3a18905d3cc21b29085961d0c482e9e610d94842cb0e8624174f3086ca421 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_580_321_148_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [580]) ++ [321]) ++ [148]) t_c1030_580_321_148 = true := by
  simp only [t_c1030_580_321_148, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_580_321_146 : Tree := .layer 0x0 0x32c3a18905d3cc21b28905961d0c482e9e610d94482cb0e8624174f3086ca241 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_580_321_146_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [580]) ++ [321]) ++ [146]) t_c1030_580_321_146 = true := by
  simp only [t_c1030_580_321_146, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_580_321_145 : Tree := .layer 0x0 0x1950c4a1c1eea6100c594aca86250e0f75308064ca3 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_580_321_145_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [580]) ++ [321]) ++ [145]) t_c1030_580_321_145 = true := by
  simp only [t_c1030_580_321_145, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_580_321_140 : Tree := .layer 0x0 0x0 [(131, .layer 0x25170d63382711688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_580_321_140_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [580]) ++ [321]) ++ [140]) t_c1030_580_321_140 = true := by
  simp only [t_c1030_580_321_140, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_580_321_138 : Tree := .layer 0x0 0x0 [(133, .layer 0x58e6176215711688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_580_321_138_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [580]) ++ [321]) ++ [138]) t_c1030_580_321_138 = true := by
  simp only [t_c1030_580_321_138, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_580_321_137 : Tree := .layer 0x0 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_580_321_137_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [580]) ++ [321]) ++ [137]) t_c1030_580_321_137 = true := by
  simp only [t_c1030_580_321_137, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_580_321_133 : Tree := .layer 0x0 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_580_321_133_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [580]) ++ [321]) ++ [133]) t_c1030_580_321_133 = true := by
  simp only [t_c1030_580_321_133, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_580_321_131 : Tree := .layer 0x0 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_580_321_131_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [580]) ++ [321]) ++ [131]) t_c1030_580_321_131 = true := by
  simp only [t_c1030_580_321_131, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_580_321 : Tree := .layer 0x0 0x32ba18905d3cc21b290859d50c842ea5e1950c842cea86421752f0ca86421159d0c482ea25d0d94482ace862417512e86ca421543217608ba976051432aa190bb045d4bb029218d50d9c842e2a5d58d0086a86ce4217152eac86043 [(268, t_c1030_580_321_268), (266, t_c1030_580_321_266), (168, t_c1030_580_321_168), (164, t_c1030_580_321_164), (162, t_c1030_580_321_162), (161, t_c1030_580_321_161), (148, t_c1030_580_321_148), (146, t_c1030_580_321_146), (145, t_c1030_580_321_145), (140, t_c1030_580_321_140), (138, t_c1030_580_321_138), (137, t_c1030_580_321_137), (133, t_c1030_580_321_133), (131, t_c1030_580_321_131)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_580_321_ok : valid 3 (((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [580]) ++ [321]) t_c1030_580_321 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_c1030_580_321_268_ok, t_c1030_580_321_266_ok, t_c1030_580_321_168_ok, t_c1030_580_321_164_ok, t_c1030_580_321_162_ok, t_c1030_580_321_161_ok, t_c1030_580_321_148_ok, t_c1030_580_321_146_ok, t_c1030_580_321_145_ok, t_c1030_580_321_140_ok, t_c1030_580_321_138_ok, t_c1030_580_321_137_ok, t_c1030_580_321_133_ok, t_c1030_580_321_131_ok, Bool.and_self]

private def t_c1030_580_296_261 : Tree := .layer 0x0 0x768543210ba9786543210bb42a19085d4bc32a19085da150c842ea5e1950c842ed0a86421752f0ca86421 [(164, .layer 0x4c04bb235d8d1688 0x12a870ec42170f52ac684039543876210b87a95634201caa1c3b1085c3d4ab1a100e550e1d8842e1ea558d08072a870ec42170f52ac68403 []),
(162, .layer 0x26c2cc02a5d8d1688 0x5483976120b87a93456021ac21cbb0905c3d49a2b100cb0ed28624174f1286ca421 [(145, .endScan 0x4ac21d3b0905c3d49a2b100e6c28d2a0cd8d1688)]),
(161, .layer 0x34a36128a5a8d1688 0x5493876210b87a95634021aa49c3b1085c3d4ab1a010d524e1d8842e1ea558d0086a9270ec42170f52ac68043 []),
(148, .layer 0x281ae0f2364711688 0x4abb4218905d3c4a1b2908655da10c482e9e250d948432aed08624174f1286ca421 []),
(146, .layer 0x5b80ce23ac711688 0x1d65a10c482e9e250d94482eb2d08624174f1286ca241 []),
(145, .layer 0x261a8d654198d1688 0x1d950c4a601eea6100c594ab0872ec24170f5268ac403 []),
(140, .layer 0x24c02bb521d8d1688 0x12a870ec24170f5268ac403 []),
(138, .layer 0x26b85c02a5c8d1688 0x0 []),
(137, .layer 0x34176b054198d1688 0x0 []),
(131, .layer 0x34a3612854b8d1688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_580_296_261_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [580]) ++ [296]) ++ [261]) t_c1030_580_296_261 = true := by
  simp only [t_c1030_580_296_261, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_580_296_259 : Tree := .layer 0x0 0x543876120b87a934561028aed08624174f1286ca241150e1d8842e1ea558d040a768543210ba9786543210bb42a19085d4bc32a19085da150c842ea5e1950c842ed0a86421752f0ca86421 [(164, .layer 0x6a06965c5c4d1688 0x5843976120b87a93456012c2a1cbb0905c3d49a2b08150aed28624174f1286ca241 [(145, .endScan 0x4c2a1d3b0905c3d49a2b08146a05d26acc4d1688)]),
(161, .layer 0x6ba5d00a5c4d1688 0x9543876210b87a95634012caa1c3b1085c3d4ab1a0096550e1d8842e1ea558d004b2a870ec42170f52ac68025 []),
(148, .layer 0x2d1b212621cad1688 0x255da10c482e9e250d948432aed08624174f1286ca421 []),
(145, .layer 0x34a3612d8194d1688 0x2150e5d8482e1ea4d15840aeca8625300f75308064ca3 []),
(140, .layer 0x251a6a3505c4d1688 0x0 []),
(137, .layer 0x2e1a0d2d8194d1688 0x0 []),
(133, .layer 0x26b85c2414b4d1688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_580_296_259_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [580]) ++ [296]) ++ [259]) t_c1030_580_296_259 = true := by
  simp only [t_c1030_580_296_259, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_580_296_164 : Tree := .layer 0x0 0xaed08624174f1286ca241 [(145, .layer 0x6a2ad26ac18d1688 0xca864330e0f7530a48062d []),
(138, .layer 0x0 0x0 []),
(137, .layer 0x6a05d2e8d18d1688 0x0 []),
(131, .layer 0x6a06965c5a8d1688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_580_296_164_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [580]) ++ [296]) ++ [164]) t_c1030_580_296_164 = true := by
  simp only [t_c1030_580_296_164, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_580_296_162 : Tree := .layer 0x0 0xaed08624174f1286ca421 [(145, .layer 0x36a2096c1994d1688 0xca864330e0f7530a28064d []),
(140, .layer 0x0 0x0 []),
(137, .layer 0x36b00b2c1994d1688 0x0 []),
(133, .layer 0x28c2696cc434d1688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_580_296_162_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [580]) ++ [296]) ++ [162]) t_c1030_580_296_162 = true := by
  simp only [t_c1030_580_296_162, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_580_296_161 : Tree := .layer 0x0 0x15da10c482e9e250d94482aed08624174f1286ca421 [(140, .layer 0x5ba6a3421c4d1688 0x0 []),
(138, .layer 0x3012ea2539c4d1688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_580_296_161_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [580]) ++ [296]) ++ [161]) t_c1030_580_296_161 = true := by
  simp only [t_c1030_580_296_161, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_580_296_148 : Tree := .layer 0x0 0x42b3a18905d3c4a1b29086159d0c482e9e250d948430ace8624174f1286ca421 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_580_296_148_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [580]) ++ [296]) ++ [148]) t_c1030_580_296_148 = true := by
  simp only [t_c1030_580_296_148, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_580_296_146 : Tree := .layer 0x0 0x42b3a18905d3c4a1b28906159d0c482e9e250d944830ace8624174f1286ca241 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_580_296_146_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [580]) ++ [296]) ++ [146]) t_c1030_580_296_146 = true := by
  simp only [t_c1030_580_296_146, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_580_296_145 : Tree := .layer 0x0 0x1950c4a1c1eea6100c594aca86250e0f75308064ca3 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_580_296_145_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [580]) ++ [296]) ++ [145]) t_c1030_580_296_145 = true := by
  simp only [t_c1030_580_296_145, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_580_296_140 : Tree := .layer 0x0 0x0 [(131, .layer 0x251a6a3505a8d1688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_580_296_140_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [580]) ++ [296]) ++ [140]) t_c1030_580_296_140 = true := by
  simp only [t_c1030_580_296_140, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_580_296_138 : Tree := .layer 0x0 0x0 [(133, .layer 0x289adc203938d1688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_580_296_138_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [580]) ++ [296]) ++ [138]) t_c1030_580_296_138 = true := by
  simp only [t_c1030_580_296_138, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_580_296_137 : Tree := .layer 0x0 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_580_296_137_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [580]) ++ [296]) ++ [137]) t_c1030_580_296_137 = true := by
  simp only [t_c1030_580_296_137, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_580_296_133 : Tree := .layer 0x0 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_580_296_133_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [580]) ++ [296]) ++ [133]) t_c1030_580_296_133 = true := by
  simp only [t_c1030_580_296_133, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_580_296_131 : Tree := .layer 0x0 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_580_296_131_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [580]) ++ [296]) ++ [131]) t_c1030_580_296_131 = true := by
  simp only [t_c1030_580_296_131, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_580_296 : Tree := .layer 0x0 0xcea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c8422a1bb1085c54bab1a010d50dd8842e2a5d58d0482a86ec4217152eac68421 [(261, t_c1030_580_296_261), (259, t_c1030_580_296_259), (164, t_c1030_580_296_164), (162, t_c1030_580_296_162), (161, t_c1030_580_296_161), (148, t_c1030_580_296_148), (146, t_c1030_580_296_146), (145, t_c1030_580_296_145), (140, t_c1030_580_296_140), (138, t_c1030_580_296_138), (137, t_c1030_580_296_137), (133, t_c1030_580_296_133), (131, t_c1030_580_296_131)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_580_296_ok : valid 3 (((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [580]) ++ [296]) t_c1030_580_296 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_c1030_580_296_261_ok, t_c1030_580_296_259_ok, t_c1030_580_296_164_ok, t_c1030_580_296_162_ok, t_c1030_580_296_161_ok, t_c1030_580_296_148_ok, t_c1030_580_296_146_ok, t_c1030_580_296_145_ok, t_c1030_580_296_140_ok, t_c1030_580_296_138_ok, t_c1030_580_296_137_ok, t_c1030_580_296_133_ok, t_c1030_580_296_131_ok, Bool.and_self]

private def t_c1030_580_292_273 : Tree := .layer 0x0 0x195e10c482e9e250d94482caf08624174f1286ca4211da150c842ea5e1950c842ed0a86421752f0ca86421768543210ba9786543210bb42a19085d4bc32a19085da150c842ea5e1950c842a86430ec11752ea48062d [(162, .layer 0x36128b2c6322d1688 0x543218976087ba925041639c8594d2241ea62c8c559030caf28624174f1286ca421 [(137, .endScan 0x974d7581a2d1688)]),
(161, .layer 0x2d1a0d1cc2a2d1688 0x2a190cc3b043dd4a9021b0e195e50c482e9e250d944830caf28624174f1286ca421 [(138, .endScan 0x974bb581a2d1688)]),
(140, .layer 0x6b6cc266142d1688 0xe42ca69300f53164620c8b []),
(138, .layer 0x2e1289ae8132d1688 0xa426912ec10f5724a0826d []),
(137, .layer 0x20dae164a132d1688 0x0 []),
(133, .layer 0x25d86160ad42d1688 0x0 []),
(131, .layer 0x20dae164ac22d1688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_580_292_273_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [580]) ++ [292]) ++ [273]) t_c1030_580_292_273 = true := by
  simp only [t_c1030_580_292_273, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_580_292_266 : Tree := .layer 0x0 0x20854d1d822a6dc944d903042a68ec11536e4a26c81410a9a3b0454db9289b2048215347608a9b72513640a0854d1d822a6dc944d902ed0a86421752f0ca86421768543210ba9786543210bb42a19085d4bc32a19085da150c842ea5e1950c842ed0a86421752f0ca86421 [(161, .layer 0x30b3543521c8d1688 0x4c10a9a3b0454db9289b205619e50c482e9e250d94482ecb128624174f3086ca421 []),
(146, .layer 0x0 0x4ab3c218905d3c4a1b28906559e10c482e9e250d944832acf08624174f1286ca241 []),
(145, .layer 0x30b3543421d8d1688 0x11242a68ec11536e4a26c81 []),
(137, .layer 0x30b35434a198d1688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_580_292_266_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [580]) ++ [292]) ++ [266]) t_c1030_580_292_266 = true := by
  simp only [t_c1030_580_292_266, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_580_292_265 : Tree := .layer 0x0 0xed0a86421752f0ca86421768543210ba9786543210bb42a19085d4bc32a19085da150c842ea5e1950c842ed0a86421752f0ca86421 [(162, .layer 0x3097417581a2d1688 0x543218976087ba92503164aa190c4bb043dd492980b24ecb128624174f3086ca421 [(145, .endScan 0x4aa190c53b043dd492980b2709741750e22d1688)]),
(161, .layer 0x3417682d81a2d1688 0x543219876087ba95203164aa190cc3b043dd4a901b20dd96250c482e9e610d94482ecb128624174f3086ca421 []),
(148, .layer 0x3616c0e2a342d1688 0x1d96610c482e9e610d94842ecb308624174f3086ca421 []),
(146, .layer 0x2d030ce3d54311688 0x1d96610c482e9e610d94482ecb308624174f3086ca241 []),
(145, .layer 0x3417682d41c2d1688 0x1d950c4a601eea6100c594aa864312ec10f7524a608c3 []),
(140, .layer 0x361650ea8342d1688 0xa864330ec10f7524a602c9 []),
(138, .layer 0x6b609ae8132d1688 0xa864312ec10f7524a062c9 []),
(133, .layer 0x3097612d41c2d1688 0x0 []),
(131, .layer 0x3417682d5032d1688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_580_292_265_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [580]) ++ [292]) ++ [265]) t_c1030_580_292_265 = true := by
  simp only [t_c1030_580_292_265, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_580_292_259 : Tree := .layer 0x0 0x20854d1d822a6dc944190e8215347608a9b72510643c10a9a3b0454db9288321c8215347608a9b72510643c10a9a3b0454db9288321e0854d1d822a6dc944190eed0a86421752f0ca86421768543210ba9786543210bb42a19085d4bc32a19085da150c842ea5e1950c842ed0a86421752f0ca86421 [(146, .layer 0x2d030ce3c6c511688 0x3b2cc218905d3cc21b28905d96610c482e9e610d94482ecb308624174f3086ca241 []),
(145, .layer 0x30b361658c14d1688 0x1d950c4a601eea6100c594b1242a68ec11536e4a20c87 []),
(137, .layer 0x30b361658434d1688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_580_292_259_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [580]) ++ [292]) ++ [259]) t_c1030_580_292_259 = true := by
  simp only [t_c1030_580_292_259, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_580_292_162 : Tree := .layer 0x0 0x42ca68f00f5316402ac8710b29a3c03d4c5918ab204caf08624174f3086ca421 [(145, .layer 0x36128b2c6314d1688 0xca864330e0f7530a28064d []),
(137, .layer 0x28d2e12cc194d1688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_580_292_162_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [580]) ++ [292]) ++ [162]) t_c1030_580_292_162 = true := by
  simp only [t_c1030_580_292_162, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_580_292_161 : Tree := .layer 0x0 0x195e10c482e9e610d94482caf08624174f3086ca421 [(140, .layer 0x3616c0e1a344d1688 0x0 []),
(138, .layer 0x4d46b2e3034d1688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_580_292_161_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [580]) ++ [292]) ++ [161]) t_c1030_580_292_161 = true := by
  simp only [t_c1030_580_292_161, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_580_292_148 : Tree := .layer 0x0 0x32c3a18905d3cc21b29085961d0c482e9e610d94842cb0e8624174f3086ca421 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_580_292_148_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [580]) ++ [292]) ++ [148]) t_c1030_580_292_148 = true := by
  simp only [t_c1030_580_292_148, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_580_292_146 : Tree := .layer 0x0 0x32c3a18905d3cc21b28905961d0c482e9e610d94482cb0e8624174f3086ca241 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_580_292_146_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [580]) ++ [292]) ++ [146]) t_c1030_580_292_146 = true := by
  simp only [t_c1030_580_292_146, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_580_292_145 : Tree := .layer 0x0 0x1950c4a1c1eea6100c594aca86250e0f75308064ca3 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_580_292_145_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [580]) ++ [292]) ++ [145]) t_c1030_580_292_145 = true := by
  simp only [t_c1030_580_292_145, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_580_292_140 : Tree := .layer 0x0 0x42ca690e0f53164620c8b []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_580_292_140_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [580]) ++ [292]) ++ [140]) t_c1030_580_292_140 = true := by
  simp only [t_c1030_580_292_140, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_580_292_138 : Tree := .layer 0x0 0x42ca68f00f53164026c8b []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_580_292_138_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [580]) ++ [292]) ++ [138]) t_c1030_580_292_138 = true := by
  simp only [t_c1030_580_292_138, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_580_292_137 : Tree := .layer 0x0 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_580_292_137_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [580]) ++ [292]) ++ [137]) t_c1030_580_292_137 = true := by
  simp only [t_c1030_580_292_137, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_580_292_133 : Tree := .layer 0x0 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_580_292_133_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [580]) ++ [292]) ++ [133]) t_c1030_580_292_133 = true := by
  simp only [t_c1030_580_292_133, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_580_292_131 : Tree := .layer 0x0 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_580_292_131_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [580]) ++ [292]) ++ [131]) t_c1030_580_292_131 = true := by
  simp only [t_c1030_580_292_131, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_580_292 : Tree := .layer 0x0 0x19d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c8420ace862417512e86ca241 [(273, t_c1030_580_292_273), (266, t_c1030_580_292_266), (265, t_c1030_580_292_265), (259, t_c1030_580_292_259), (162, t_c1030_580_292_162), (161, t_c1030_580_292_161), (148, t_c1030_580_292_148), (146, t_c1030_580_292_146), (145, t_c1030_580_292_145), (140, t_c1030_580_292_140), (138, t_c1030_580_292_138), (137, t_c1030_580_292_137), (133, t_c1030_580_292_133), (131, t_c1030_580_292_131)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_580_292_ok : valid 3 (((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [580]) ++ [292]) t_c1030_580_292 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_c1030_580_292_273_ok, t_c1030_580_292_266_ok, t_c1030_580_292_265_ok, t_c1030_580_292_259_ok, t_c1030_580_292_162_ok, t_c1030_580_292_161_ok, t_c1030_580_292_148_ok, t_c1030_580_292_146_ok, t_c1030_580_292_145_ok, t_c1030_580_292_140_ok, t_c1030_580_292_138_ok, t_c1030_580_292_137_ok, t_c1030_580_292_133_ok, t_c1030_580_292_131_ok, Bool.and_self]

private def t_c1030_580_290 : Tree := .layer 0x0 0x33aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c8420ace862417512e86ca421 [(273, .layer 0x0 0x195e10c482e9e250d94482caf08624174f1286ca4213b42a19085d4bc32a19085da150c842ea5e1950c842ed0a86421752f0ca86421768543210ba9786543210bb42a19085d4bc32a19085da150c842ea5e1950c842a86430ec11752ea28064d [(161, .layer 0x5cf4940774291688 0x543219876087ba95104362a195e50c482e9e250d944830caf28624174f1286ca421 [(140, .endScan 0x20d45d3581a2d1688)]),
(140, .layer 0x28d3416a8332d1688 0xa426912ec10f5722a0846d []),
(138, .layer 0x6b3096e8c3291688 0x0 [(133, .endScan 0x2e83582b0a3391688)]),
(137, .layer 0xd35d64a132d1688 0x0 []),
(133, .layer 0x5d7415c433311688 0x0 []),
(131, .layer 0x358c6940ae6291688 0x0 [])]),
(268, .layer 0x0 0x20494d19c22a6dc8c55903024a68ce11536e462ac818125346708a9b72315640a90c1a3b0453dc8a91b204657843120ba78943652109da150c842ea5e1950c842ed0a86421752f0ca86421768543210ba9786543210bb42a19085d4bc32a19085da150c842ea5e1950c842ed0a86421752f0ca86421 [(161, .layer 0x2c18696e303691688 0x4290c9a3b0453dc8a91b205619e50c482e9e250d944830caf28624174f1286ca421 []),
(146, .layer 0x0 0x2559e10c482e9e250d944832acf08624174f1286ca241 []),
(145, .layer 0x6b2cc2e819691688 0x10a43268ec114f722a46c81 [])]),
(265, .layer 0x0 0x1da150c842ea5e1950c842ed0a86421752f0ca86421768543210ba9786543210bb42a19085d4bc32a19085da150c842ea5e1950c842ed0a86421752f0ca86421 [(161, .layer 0x5cf4940374691688 0x543219876087ba95103642aa190cc3b043dd4a8819325d96250c482e9e610d94482ecb128624174f3086ca421 []),
(148, .layer 0x2d7841b035c891688 0x1d96610c482e9e610d94842ecb308624174f3086ca421 []),
(146, .layer 0x3582e0e50f4291688 0x1d96610c482e9e610d94482ecb308624174f3086ca241 []),
(145, .layer 0x8ee9aeb01691688 0x150c8625d821eea454c118aeca8625300f75308064ca3 []),
(140, .layer 0x3612c16a8332d1688 0xa864312ec10f7522a064c9 []),
(138, .layer 0x6b3096e8c3291688 0xa864330ec10f7522a604c9 []),
(133, .layer 0x25c34d44a132d1688 0x0 []),
(131, .layer 0x358c6940a66691688 0x0 [])]),
(261, .layer 0x0 0x14860d1d8229ee4548190e10c29a338454bd900ab21c2185346708a97b201564390c29a338454bd900ab21dda150c842ea5e1950c842ed0a86421752f0ca86421768543210ba9786543210bb42a19085d4bc32a19085da150c842ea5e1950c842ed0a86421752f0ca86421 [(146, .layer 0x3582e0e5234691688 0x1d96610c482e9e610d94482ecb308624174f3086ca241 []),
(145, .layer 0x3510695eb01691688 0x86614d19c22a5ec805590e4330a68ce1152f6402ac87 []),
(138, .layer 0x2c185d2cc43691688 0x0 []),
(137, .layer 0x3510695eb01691688 0x0 [])]),
(161, .layer 0x0 0x195e10c482e9e610d94482caf08624174f3086ca421 [(140, .layer 0x2c18696e3034d1688 0x0 []),
(138, .layer 0x2c185d2e2c3891688 0x0 [])]),
(148, .layer 0x0 0x32c3a18905d3cc21b29085961d0c482e9e610d94842cb0e8624174f3086ca421 []),
(146, .layer 0x0 0x32c3a18905d3cc21b28905961d0c482e9e610d94482cb0e8624174f3086ca241 []),
(145, .layer 0x0 0x1950c4a1c1eea6100c594aca86250e0f75308064ca3 []),
(140, .layer 0x0 0xc24a690e0f53704620c8b []),
(138, .layer 0x0 0x0 [(133, .layer 0x2c0c6b86354711688 0x0 [])]),
(137, .layer 0x0 0x0 []),
(133, .layer 0x0 0x0 []),
(131, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_580_290_ok : valid 3 (((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [580]) ++ [290]) t_c1030_580_290 = true := by
  simp only [t_c1030_580_290, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_580_289 : Tree := .layer 0x0 0x33aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca86421159d0c482ea25d0d94482ace862417512e86ca421 [(268, .layer 0x0 0xcaf08624174f1286ca241657843120ba7894365210bb42a19085d4bc32a19085da150c842ea5e1950c842ed0a86421752f0ca86421768543210ba9786543210bb42a19085d4bc32a19085da150c842ea5e1950c842ed0a86421752f0ca86421 [(145, .layer 0x28d3612d819691688 0xeca8625300f75308062ca5 []),
(138, .layer 0x20a35c21d5c691688 0xa864312ec10f7520a462c9 []),
(137, .layer 0x69acb85819691688 0x0 []),
(133, .layer 0x26b851a0a5c691688 0x0 []),
(131, .layer 0x6ba5984a43691688 0x0 [])]),
(266, .layer 0x0 0xcaf08624174f1286ca241657843120ba7894365210bb42a19085d4bc32a19085da150c842ea5e1950c842ed0a86421752f0ca86421768543210ba9786543210bb42a19085d4bc32a19085da150c842ea5e1950c842ed0a86421752f0ca86421 [(145, .layer 0x6b309ad8c1691688 0xeca8625300f75308064ca3 []),
(140, .layer 0x35146961cc4691688 0xa864312ec10f7520a264c9 []),
(137, .layer 0x34146d2d8c1691688 0x0 []),
(133, .layer 0x28835ba4383691688 0x0 []),
(131, .layer 0x2c135b8039c691688 0x0 [])]),
(148, .layer 0x0 0x32c3a18905d3cc21b29085961d0c482e9e610d94842cb0e8624174f3086ca421 []),
(146, .layer 0x0 0x32c3a18905d3cc21b28905961d0c482e9e610d94482cb0e8624174f3086ca241 []),
(145, .layer 0x0 0x1950c4a1c1eea6100c594aca86250e0f75308064ca3 []),
(140, .layer 0x0 0xc24a690e0f53704620c8b []),
(138, .layer 0x0 0x0 [(133, .layer 0x35946c20a546d1688 0x0 [])]),
(137, .layer 0x0 0x0 []),
(133, .layer 0x0 0x0 []),
(131, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_580_289_ok : valid 3 (((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [580]) ++ [289]) t_c1030_580_289 = true := by
  simp only [t_c1030_580_289, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_580_276 : Tree := .layer 0x0 0x75643120ba8974365210bab218905d44ba1b29085d590c482ea25d0d94842eac862417512e86ca42175643120ba8974365210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210bab218905d44ba1b29085d590c482ea25d0d94842eac862417512e86ca421 [(133, .layer 0x0 0x0 []),
(131, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_580_276_ok : valid 3 (((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [580]) ++ [276]) t_c1030_580_276 = true := by
  simp only [t_c1030_580_276, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_580_274 : Tree := .layer 0x0 0x1d590c482ea25d0d9448275643120ba8974365120bab218905d44ba1b28905d590c482ea25d0d94482eac862417512e86ca24167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210bab218905d44ba1b28905d590c482ea25d0d94482eac862417512e86ca241 [(133, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_580_274_ok : valid 3 (((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [580]) ++ [274]) t_c1030_580_274 = true := by
  simp only [t_c1030_580_274, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_580_273 : Tree := .layer 0x0 0x67543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a1908550c49d822ea5d00c594aa8624ec11752e8064ca3 [(140, .layer 0x0 0xc24a690e0f53704620c8b []),
(138, .layer 0x0 0x42ca68f00f53164026c8b []),
(137, .layer 0x0 0x0 []),
(133, .layer 0x0 0x0 []),
(131, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_580_273_ok : valid 3 (((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [580]) ++ [273]) t_c1030_580_273 = true := by
  simp only [t_c1030_580_273, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_580_268 : Tree := .layer 0x0 0x67543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c84224a68ec11536e4620c8b [(138, .layer 0x0 0x42ca68f00f53164026c8b []),
(137, .layer 0x0 0x0 []),
(133, .layer 0x0 0x0 []),
(131, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_580_268_ok : valid 3 (((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [580]) ++ [268]) t_c1030_580_268 = true := by
  simp only [t_c1030_580_268, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_580_266 : Tree := .layer 0x0 0xcea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842 [(261, .layer 0x0 0x14860d1d8229ee44c81917024a68ce11536e4026c8b768543210ba9786543210bb42a19085d4bc32a19085da150c842ea5e1950c842ed0a86421752f0ca86421768543210ba9786543210bb42a19085d4bc32a19085da150c842ea5e1950c842ed0a86421752f0ca86421768543210ba9786543210bb42a19085d4bc32a19085da150c842ea5e1950c842ed0a86421752f0ca86421 []),
(137, .layer 0x0 0x0 []),
(133, .layer 0x0 0x0 []),
(131, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_580_266_ok : valid 3 (((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [580]) ++ [266]) t_c1030_580_266 = true := by
  simp only [t_c1030_580_266, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_580_265 : Tree := .layer 0x0 0xcea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca86421 [(133, .layer 0x0 0x0 []),
(131, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_580_265_ok : valid 3 (((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [580]) ++ [265]) t_c1030_580_265 = true := by
  simp only [t_c1030_580_265, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_580_261 : Tree := .layer 0x0 0x19d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca86421 [(131, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_580_261_ok : valid 3 (((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [580]) ++ [261]) t_c1030_580_261 = true := by
  simp only [t_c1030_580_261, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_580_259 : Tree := .layer 0x0 0x33aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca86421 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_580_259_ok : valid 3 (((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [580]) ++ [259]) t_c1030_580_259 = true := by
  simp only [t_c1030_580_259, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_580 : Tree := .layer 0x0 0xac862417512e86ca4211590c842ea25d950c84242ca8615370ec8420a710b2a1854dc3b2109a8485950c2a6e1d908414e42ca8615370ec842a6110b2a1854dc3b210a9850d58842e6a1d58d084286ac4217350eac86421 [(545, t_c1030_580_545), (521, t_c1030_580_521), (322, t_c1030_580_322), (321, t_c1030_580_321), (296, t_c1030_580_296), (292, t_c1030_580_292), (290, t_c1030_580_290), (289, t_c1030_580_289), (276, t_c1030_580_276), (274, t_c1030_580_274), (273, t_c1030_580_273), (268, t_c1030_580_268), (266, t_c1030_580_266), (265, t_c1030_580_265), (261, t_c1030_580_261), (259, t_c1030_580_259)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_580_ok : valid 4 ((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [580]) t_c1030_580 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_c1030_580_545_ok, t_c1030_580_521_ok, t_c1030_580_322_ok, t_c1030_580_321_ok, t_c1030_580_296_ok, t_c1030_580_292_ok, t_c1030_580_290_ok, t_c1030_580_289_ok, t_c1030_580_276_ok, t_c1030_580_274_ok, t_c1030_580_273_ok, t_c1030_580_268_ok, t_c1030_580_266_ok, t_c1030_580_265_ok, t_c1030_580_261_ok, t_c1030_580_259_ok, Bool.and_self]

private def t_c1030_577_524_296 : Tree := .layer 0x0 0x1d9610c482e9e610d94482ecb08624174f3086ca4210f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842543687120b89a73456201b2a1c39085c54bab1a010d950e1c842e2a5d58d0482ca870e4217152eac68421 [(259, .layer 0x610582046b30d65819652688 0x9435687120b89a73456012ca1ab438905c4d39a2b009650d5a1c482e269cd15804b0ecb28624174f3086ca2418765943120ba7984365210b2a1cc39085c3d4ab1a0095950e61c842e1ea558d040a8796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(164, .endScan 0x6543a987210b87a95634012b2a1d4c39085c3d4ab1a08175c0598476165268832a1d4c39085c3d4ab1a08174a35205ce4652688),
(133, .endScan 0x6b30d65819652688)]),
(164, .layer 0x35c25204d5c652688 0x743218965097ba80632541ba90b1a4c03d4dc1289b2050ecb28624174f3086ca241 [(145, .endScan 0x52b3c4a18905d3c4a1b290875165184ccc652688),
(131, .endScan 0x35c25204d5c652688)]),
(162, .layer 0x35946204cec652688 0x732148956097ab82306154a1b8944ab04bdc5190328a50ecb28624174f3086ca421 [(145, .endScan 0x34165185ccc652688)]),
(161, .layer 0x6ba4b81a1c652688 0x21d9650c482e9e610d944830ecb28624174f3086ca421 [(138, .endScan 0x3514e128ccc712688)]),
(145, .layer 0x35c24a34159652688 0xecb308624174f3086ca241 []),
(138, .layer 0x35c20a650f4652688 0xe864312ca12f7500c462a9 []),
(137, .layer 0x26174c28acc652688 0x0 []),
(133, .layer 0x6970d2ca0b652688 0x0 []),
(131, .layer 0x6970d2ca19652688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_577_524_296_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [577]) ++ [524]) ++ [296]) t_c1030_577_524_296 = true := by
  simp only [t_c1030_577_524_296, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_577_524_292 : Tree := .layer 0x0 0x1d9610c482e9e610d94482ecb08624174f3086ca4211e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c84243217865098ba70632541a90b1a438454db9289b204ecb0862417512e86ca241 [(273, .layer 0xc10502066174a0ea19712688 0x9567843120ba8974365210cab3c218905d44ba1b29086559e10c482ea25d0d948432acf0862417512e86ca42121e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8432acf0862417512e86ca421 [(162, .endScan 0x2190bc4d3284bc5d0311a8a60dac168cd17116884d2b3c218905d44ba1b29087602c16ccd18d1688),
(161, .endScan 0x134acf0862417512e86ca4219a567843120ba8974365210cd2b3c218905d44ba1b290860dad19d119511688),
(133, .endScan 0x2dc36700959852688),
(131, .endScan 0x3076682d819591688)]),
(259, .layer 0x610442045d30a64ac6652688 0x1242ac690e11536e4a20c87490ab1a438454db9288321d0ecb28624174f3086ca2418765943120ba7984365210c90ab1a438454db9288321e48558d21c22a6dc944190f0f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(145, .endScan 0x43b2d4a18905d3cc21b289066174c2d80b4d1688),
(137, .endScan 0x25d00ba0b99652688)]),
(162, .layer 0x5d28cec18c652688 0x732148956097ab8230615490ecb28624174f3086ca421 [(145, .endScan 0x3602c16ccca8d1688),
(137, .endScan 0x35100bacc5c652688)]),
(161, .layer 0x20bacc1e22b511688 0x21d9650c482e9e610d944830ecb28624174f3086ca421 [(138, .endScan 0x5c2eb3420b8d2688)]),
(145, .layer 0x26174a0ea19712688 0xecb308624174f3086ca241 []),
(138, .layer 0x5d30969833652688 0xe864312ca12f7500c462a9 []),
(137, .layer 0x25d00ba0b8b652688 0x0 []),
(133, .layer 0x2d130d1c18d652688 0x0 []),
(131, .layer 0x5d30a64ac6652688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_577_524_292_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [577]) ++ [524]) ++ [292]) t_c1030_577_524_292 = true := by
  simp only [t_c1030_577_524_292, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_577_524_290 : Tree := .layer 0x0 0xecb08624174f3086ca241765843120ba79843652109e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca8642132147856098ab723061548ecb0862417512e86ca421 [(273, .layer 0x4109820b098582dd194d1688 0x12acf0862417512e86ca2414ab3c218905d44ba1b28906559e10c482ea25d0d944832acf0862417512e86ca2419567843120ba8974365120a1e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(161, .endScan 0x134acf0862417512e86ca2419a567843120ba8974365120cd2b3c218905d44ba1b289060d46d658194d1688),
(133, .endScan 0xd66d2d819652688)]),
(265, .layer 0x610502065d181a0b8ba52688 0x86432f0ca130f740c642a94321978650987ba0632514c9a093c2b04c5d3990328a50ecb28624174f3086ca2418765943120ba7984365210a190cbc3284c3dd031928a61e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(145, .endScan 0x43b2d4a18905d3cc21b289060d9d82d18b511688)]),
(161, .layer 0x4c2ed2d3034d1688 0x21d9650c482e9e610d944830ecb28624174f3086ca421 [(138, .endScan 0x20b30d71a234d1688)]),
(145, .layer 0x3098582dd194d1688 0xecb308624174f3086ca241 []),
(138, .layer 0x2d13019cd4b852688 0xe864312ca12f7500c462a9 []),
(137, .layer 0x2dd06064173652688 0x0 []),
(133, .layer 0x5735134c0ba52688 0x0 []),
(131, .layer 0x2d13019b9a9852688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_577_524_290_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [577]) ++ [524]) ++ [290]) t_c1030_577_524_290 = true := by
  simp only [t_c1030_577_524_290, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_577_524_289 : Tree := .layer 0x0 0x765843120ba7984365120bb2c218905d3cc21b29085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba97865432109d9610c482ea25d0d94482ecb0862417512e86ca421 [(266, .layer 0x610582045c26d658416d2688 0x10ecb28624174f3086ca2418765943120ba7984365210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(145, .endScan 0x682eba58096d2688),
(137, .endScan 0x6a26ba52216d2688),
(133, .endScan 0x5c26d658096d2688),
(131, .endScan 0x25d06d450616d2688)]),
(145, .layer 0x682eba3b01652688 0xecb308624174f3086ca241 []),
(138, .layer 0x5d2e129833652688 0xe864312ca12f7500c462a9 []),
(137, .layer 0x2602eb8cb016d2688 0x0 []),
(133, .layer 0x5c26d61b016d2688 0x0 []),
(131, .layer 0x2612eb83b01652688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_577_524_289_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [577]) ++ [524]) ++ [289]) t_c1030_577_524_289 = true := by
  simp only [t_c1030_577_524_289, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_577_524_273 : Tree := .layer 0x0 0x3c32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842cb0e862417512e86ca241 [(138, .layer 0x2615e946a19312688 0xe864312ca12f7500c462a9 []),
(137, .layer 0x20d46cecb03252688 0x0 []),
(133, .layer 0xd66ce5b03252688 0x0 []),
(131, .layer 0x30754d05b03391688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_577_524_273_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [577]) ++ [524]) ++ [273]) t_c1030_577_524_273 = true := by
  simp only [t_c1030_577_524_273, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_577_524_266 : Tree := .layer 0x0 0x786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c8428642f0ca13174e0c462a9 [(137, .layer 0x5d2e12b234652688 0x0 []),
(133, .layer 0x2d13013398d652688 0x0 []),
(131, .layer 0x2dd0610b82e652688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_577_524_266_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [577]) ++ [524]) ++ [266]) t_c1030_577_524_266 = true := by
  simp only [t_c1030_577_524_266, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_577_524_265 : Tree := .layer 0x0 0x786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 [(133, .layer 0x2dd060cc835652688 0x0 []),
(131, .layer 0x2dd060cc82e652688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_577_524_265_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [577]) ++ [524]) ++ [265]) t_c1030_577_524_265 = true := by
  simp only [t_c1030_577_524_265, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_577_524_261 : Tree := .layer 0x0 0xf0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 [(131, .layer 0x5735166981652688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_577_524_261_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [577]) ++ [524]) ++ [261]) t_c1030_577_524_261 = true := by
  simp only [t_c1030_577_524_261, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_577_524_259 : Tree := .layer 0x0 0x1e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_577_524_259_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [577]) ++ [524]) ++ [259]) t_c1030_577_524_259 = true := by
  simp only [t_c1030_577_524_259, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_577_524 : Tree := .layer 0x0 0x195d0c482ea25d0d94482cae862417512e86ca421065743120ba8974365210b2ba19085d44bb2a1890595d0c842ea25d950c842cae864217512eca86421 [(296, t_c1030_577_524_296), (292, t_c1030_577_524_292), (290, t_c1030_577_524_290), (289, t_c1030_577_524_289), (273, t_c1030_577_524_273), (266, t_c1030_577_524_266), (265, t_c1030_577_524_265), (261, t_c1030_577_524_261), (259, t_c1030_577_524_259)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_577_524_ok : valid 3 (((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [577]) ++ [524]) t_c1030_577_524 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_c1030_577_524_296_ok, t_c1030_577_524_292_ok, t_c1030_577_524_290_ok, t_c1030_577_524_289_ok, t_c1030_577_524_273_ok, t_c1030_577_524_266_ok, t_c1030_577_524_265_ok, t_c1030_577_524_261_ok, t_c1030_577_524_259_ok, Bool.and_self]

private def t_c1030_577_296 : Tree := .layer 0x0 0xcae8624174f3086ca42119d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210950dd8842e2a5d58d0086a86ec4217152eac68421 [(261, .layer 0x0 0xa870ec24170f5268ac0432a1c3b0905c3d49a2b100cecb08624174f3086ca241765843120ba7984365210aa1c3b1085c3d4ab1a010ca870ec42170f52ac68403768543210ba9786543210bb42a19085d4bc32a18905da150c842ea5e1950c842ed0a86421752f0ca86421 [(162, .layer 0x30d44a7095c2d2688 0x9543876210b87a95634201caa1c3b1085c3d4ab1a100e550e1d8842e1ea558d08072a870ec42170f52ac68403 []),
(145, .layer 0x61acb31a1c2d2688 0x255da10c482e9e250d948432aed08624174f1286ca421 []),
(138, .layer 0x61359ad8192d2688 0x0 []),
(131, .layer 0x61acb31b032d2688 0x0 [])]),
(164, .layer 0x0 0x15da10c482e9e250d94842ecb08624174f3086ca241 [(138, .layer 0x209aea3521c4d1688 0x0 []),
(137, .layer 0x2e1a5d041594d1688 0x0 []),
(131, .layer 0x30b36a24a434d1688 0x0 [])]),
(161, .layer 0x0 0xecb08624174f3086ca421 [(140, .layer 0x6970d2d0c98d2688 0x0 [])]),
(145, .layer 0x0 0x10ace8624174f1286ca421 []),
(140, .layer 0x0 0x0 [(131, .layer 0x30d2d1353032d2688 0x0 [])]),
(137, .layer 0x0 0x0 []),
(133, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_577_296_ok : valid 3 (((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [577]) ++ [296]) t_c1030_577_296 = true := by
  simp only [t_c1030_577_296, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_577_292 : Tree := .layer 0x0 0x195d0c482e9e610d94482cae8624174f3086ca42119d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543120b3aa19085d4bc32a190859d50c842ea5e1950c842159d0c482ea25d0d94842cae862417512e86ca241 [(266, .layer 0x0 0x290c1a3b0453dc9289b204ecb08624174f3086ca241765843120ba798436521094860d19c229ee44c95902ed0a86421752f0ca86421768543210ba9786543210bb42a19085d4bc32a18905da150c842ea5e1950c842ed0a86421752f0ca86421 [(161, .layer 0x34146d65303691688 0x4290c9a3b0453dc9289b2061d9650c482e9e610d944830ecb28624174f3086ca421 []),
(145, .layer 0x26174946a192d2688 0x12acf08624174f1286ca241 []),
(137, .layer 0x25d281731a1691688 0x0 []),
(133, .layer 0x25d28173066691688 0x0 []),
(131, .layer 0x25d28173074691688 0x0 [])]),
(265, .layer 0x0 0xecb08624174f3086ca241765843120ba79843652108ed0a86421752f0ca86421768543210ba9786543210bb42a19085d4bc32a18905da150c842ea5e1950c842ed0a86421752f0ca86421 [(162, .layer 0x25d2819b1a5291688 0x543218976087ba92503164bb4c2a19085d4bc32a18905da6150c842ea5e1950c482ed30a86421752f0ca86241 []),
(161, .layer 0x34146d63b03291688 0x543219876087ba95203164aa190cc3b043dd4a901b20e1d9650c482e9e610d944830ecb28624174f3086ca421 []),
(145, .layer 0x20d85af4b01691688 0x1d96610c482e9e610d94482ecb308624174f3086ca421 []),
(140, .layer 0x25d00b98b898d2688 0xa864330ec10f7524a602c9 []),
(138, .layer 0x25d281731a3291688 0xa864312ec10f7524a062c9 []),
(133, .layer 0x57280a69ab391688 0x0 []),
(131, .layer 0x25d28173634291688 0x0 [])]),
(259, .layer 0x0 0x14860d1d8229ee4944190e0ecb08624174f3086ca241765843120ba798436521094860d19c229ee4409590eed0a86421752f0ca86421768543210ba9786543210bb42a19085d4bc32a18905da150c842ea5e1950c842ed0a86421752f0ca86421 [(161, .layer 0x34166d43a43891688 0x543219876087ba95201364ac10c9a3b0453dc9288321e1d9650c482e9e610d944830ecb28624174f3086ca421 []),
(145, .layer 0x5d33d28b01691688 0x1d96610c482e9e610d94482ecb308624174f3086ca421 []),
(140, .layer 0x5d30a64ac1cd2688 0x0 []),
(138, .layer 0x59280b539b991688 0x10a43268ec114f724a20c87 []),
(137, .layer 0x59280b3a5e991688 0x0 [])]),
(162, .layer 0x0 0x10cea86421752f0ca86241867543210ba9786543120c33aa19085d4bc32a1890619d50c842ea5e1950c4830cea86421752f0ca86241 []),
(161, .layer 0x0 0x1d9610c482e9e610d94482ecb08624174f3086ca421 [(140, .layer 0x20bacc1e22c691688 0x0 []),
(138, .layer 0x5c2bd66841712688 0x0 [])]),
(145, .layer 0x0 0x1961d0c482e9e610d94482cb0e8624174f3086ca421 []),
(140, .layer 0x0 0xa24c690e0f517246208cb []),
(138, .layer 0x0 0x0 [(133, .layer 0x59301ab3a5691688 0x0 [])]),
(137, .layer 0x0 0x0 []),
(133, .layer 0x0 0x0 []),
(131, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_577_292_ok : valid 3 (((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [577]) ++ [292]) t_c1030_577_292 = true := by
  simp only [t_c1030_577_292, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_577_289 : Tree := .layer 0x0 0x65743120ba7984365210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a19084cae862417512e86ca421 [(268, .layer 0x0 0x195e10c482e9e250d94842ecb08624174f3086ca241765843120ba7984365210bb42a19085d4bc32a18905da150c842ea5e1950c842ed0a86421752f0ca86421768543210ba9786543210bb42a19085d4bc32a18905da150c842ea5e1950c842ed0a86421752f0ca86421 [(138, .layer 0x5dac13580b2d2688 0xa864312ec10f7520a462c9 []),
(137, .layer 0x36154943a0c2d6688 0x0 []),
(133, .layer 0x25da8833a0c2d2688 0x0 []),
(131, .layer 0x5dac133b012d2688 0x0 [])]),
(145, .layer 0x0 0xcb0e8624174f3086ca421 []),
(140, .layer 0x0 0x0 [(131, .layer 0x6b31b30b016d2688 0x0 [])]),
(137, .layer 0x0 0x0 []),
(133, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_577_289_ok : valid 3 (((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [577]) ++ [289]) t_c1030_577_289 = true := by
  simp only [t_c1030_577_289, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_577_273 : Tree := .layer 0x0 0x1d590c482ea25d0d94842eac862417512e86ca42167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842eac862417512e86ca421 [(133, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_577_273_ok : valid 3 (((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [577]) ++ [273]) t_c1030_577_273 = true := by
  simp only [t_c1030_577_273, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_577_268 : Tree := .layer 0x0 0x67543210ba9786543210b3aa19085d4bc32a189059d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543120b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543120b3aa19085d4bc32a190859d50c842ea5e1950c842 [(259, .layer 0x0 0x14860d1d8229ee48c419165218346708a7b91023645bb42a19085d4bc32a19085da150c842ea5e1950c482ed0a86421752f0ca86421768543210ba9786543210bb42a19085d4bc32a18905da150c842ea5e1950c842ed0a86421752f0ca86421768543210ba9786543210bb42a19085d4bc32a18905da150c842ea5e1950c842ed0a86421752f0ca86421 [(137, .layer 0x25d280f4073a52688 0x0 [])]),
(138, .layer 0x0 0x10cea86421752f0ca86241 []),
(137, .layer 0x0 0x0 []),
(133, .layer 0x0 0x0 []),
(131, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_577_268_ok : valid 3 (((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [577]) ++ [268]) t_c1030_577_268 = true := by
  simp only [t_c1030_577_268, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_577_265 : Tree := .layer 0x0 0xcea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca86421 [(133, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_577_265_ok : valid 3 (((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [577]) ++ [265]) t_c1030_577_265 = true := by
  simp only [t_c1030_577_265, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_577_261 : Tree := .layer 0x0 0x19d50c842ea5e1950c842cea86421752f0ca8624167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c482cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a189059d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a189059d50c842ea5e1950c842cea86421752f0ca86421 [(131, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_577_261_ok : valid 3 (((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [577]) ++ [261]) t_c1030_577_261 = true := by
  simp only [t_c1030_577_261, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_577 : Tree := .layer 0x0 0x5643120ba897436521085643120ba8974365210ab219085d44bb2a19085590c842ea25d950c8425643120ba9874365210a190b284dd43b029218d0d58842e6a1d58d008686ac4217350eac86043 [(524, t_c1030_577_524), (296, t_c1030_577_296), (292, t_c1030_577_292), (289, t_c1030_577_289), (273, t_c1030_577_273), (268, t_c1030_577_268), (265, t_c1030_577_265), (261, t_c1030_577_261)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_577_ok : valid 4 ((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [577]) t_c1030_577 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_c1030_577_524_ok, t_c1030_577_296_ok, t_c1030_577_292_ok, t_c1030_577_289_ok, t_c1030_577_273_ok, t_c1030_577_268_ok, t_c1030_577_265_ok, t_c1030_577_261_ok, Bool.and_self]

private def t_c1030_552 : Tree := .layer 0x0 0xca862417530e86ca4216543120ba9874365210b2a18905d4c3a1b29085950c482ea61d0d948422b219085d44bb2a19085590c842ea25d950c842ac864217512eca864215643210ba897654321090d94842e6a1d58d008686ca4217350eac68421 [(517, .layer 0x0 0x1d0d94842e6a1d58d0806e86ca4217350eac6840374365210b9a875634201bb2a18905d4c3a1b29085d950c482ea61d0d94842eca862417530e86ca42174365210b9a875634201ba1b29085cd43ab1a100dd0d94842e6a1d58d0806cae864217512eca8642165743210ba8976543210b2ba19085d44bb2a1890595d0c842ea25d950c842cae864217512eca86421 [(259, .layer 0x0 0x1e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 [])]),
(292, .layer 0x0 0x33aa18905d4bc21b290859d50c482ea5e10d94482cea86241752f086ca42119d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543120b3aa19085d4bc32a190859d50c842ea5e1950c84219d50c482ea61d0d94842cea862417530e86ca241 [(266, .layer 0x0 0x219d50c482ea61d0d94483042a68ec11536e4a26c81867543120ba9874365120c33aa18905d4c3a1b2890619d50c482ea61d0d944830cea862417530e86ca241867543120ba9874365120a0854d1d822a6dc944d902ed0a86421752f0ca86421768543210ba9786543210bb42a19085d4bc32a18905da150c842ea5e1950c842ed0a86421752f0ca86421 [(161, .layer 0x2e9820682f489d688 0x44b3aa18905d4c3a1b28906259d50c482ea61d0d9448312cea862417530e86ca241 [])]),
(265, .layer 0x0 0x1da150c482ea5e10d94842ed0a86241752f086ca241768543120ba97843652108ed0a86421752f0ca86421768543210ba9786543210bb42a19085d4bc32a18905da150c842ea5e1950c842ed0a86421752f0ca86421 [(162, .layer 0x2e9821688f4299688 0x543218976087ba92503164bb4c2a19085d4bc32a18905da6150c842ea5e1950c482ed30a86421752f0ca86241 []),
(161, .layer 0x28b341ae0d4299688 0x543219876087ba95203164aa190cc3b043dd4a901b20e1da550c482ea5e10d944830ed2a86241752f086ca421 []),
(140, .layer 0x3517581419c299688 0xa864330ec10f7524a602c9 []),
(138, .layer 0x26b82a06b1c299688 0xa864312ec10f7524a062c9 []),
(133, .layer 0x2e98212d833299688 0x0 []),
(131, .layer 0x2e98212d81e299688 0x0 [])]),
(259, .layer 0x0 0x14860d1d8229ee4944190e5218346708a7b91025643a90c1a3b0453dc9288321dda150c482ea5e10d94842ed0a86241752f086ca241768543120ba978436521094860d1d8229ee4944190eed0a86421752f0ca86421768543210ba9786543210bb42a19085d4bc32a18905da150c842ea5e1950c842ed0a86421752f0ca86421 [(161, .layer 0x2d1a213606c699688 0x7689543120ba9784365120bb44aa18905d4bc21b290861da550c482ea5e10d944830ed2a86241752f086ca421 []),
(137, .layer 0x3097682ab01699688 0x0 [])]),
(162, .layer 0x0 0x10cea86421752f0ca86241867543210ba9786543120c33aa19085d4bc32a1890619d50c842ea5e1950c4830cea86421752f0ca86241 []),
(161, .layer 0x0 0x678543120ba9784365120b3c2a18905d4bc21b29085da150c482ea5e10d94482ed0a86241752f086ca421 []),
(140, .layer 0x0 0x10cea86241752f086ca421 []),
(138, .layer 0x0 0x10cea86241752f086ca241 []),
(137, .layer 0x0 0x0 []),
(133, .layer 0x0 0x0 []),
(131, .layer 0x0 0x0 [])]),
(289, .layer 0x0 0x19d50c482ea5e10d94842cea86241752f086ca42167543120ba9784365210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c482ea61d0d94842cea862417530e86ca421 [(137, .layer 0x0 0x0 []),
(133, .layer 0x0 0x0 [])]),
(261, .layer 0x0 0x19d50c842ea5e1950c842cea86421752f0ca8624167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c482cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a189059d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a189059d50c842ea5e1950c842cea86421752f0ca86421 [(131, .layer 0x0 0x0 [])])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_552_ok : valid 4 ((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [552]) t_c1030_552 = true := by
  simp only [t_c1030_552, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_548_522 : Tree := .layer 0x0 0x3ab218905d4c3a1b28905c84d19426ae1c944d902eac862417530e86ca24175643120ba9874365120bab218905d4c3a1b28905d590c482ea61d0d94482eac862417530e86ca2413909a3284d5c39289b20595d0c842ea25d950c842cae864217512eca8642165743210ba8976543210b2ba19085d44bb2a1890595d0c842ea25d950c842cae864217512eca86421 [(289, .layer 0x0 0x10e4268ca13570e4a26c818721346509ab8725136409e1590c482ea5e10d94482f0ac86241752f086ca241785643120ba9784365120bc2b218905d4bc21b28905e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc2b218905d4c3a1b28905e1590c482ea61d0d94482f0ac862417530e86ca241 [(137, .layer 0x20d44972b816d1688 0x0 [])])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_548_522_ok : valid 3 (((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [548]) ++ [522]) t_c1030_548_522 = true := by
  simp only [t_c1030_548_522, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_548_521 : Tree := .layer 0x0 0x32ba18905d44ba1b2908595d0c482ea25d0d94482cae862417512e86ca421195d0c842ea25d950c842cae864217512eca8642165743210ba8976543210b2ba19085d44bb2a1890595d0c842ea25d950c842cae864217512eca86421 [(290, .layer 0x0 0x1d9610c482e9e610d94842ecb08624174f3086ca241765843120ba79843652109e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca8642143217865098ba72503164b2c3a19085d44bb2a18905961d0c842ea25d950c482cb0e864217512eca86241 [(161, .layer 0x20d4499ab83a51688 0x743219865097ba85203164ba190cc3284bdd42901b20e1d9650c482e9e610d944830ecb28624174f3086ca421 []),
(140, .layer 0x2897415031bd91688 0xe864330ca12f7504a602c9 []),
(138, .layer 0x20d44993b83a51688 0xe864312ca12f7504a062c9 []),
(133, .layer 0x20b7481a06bd91688 0x0 []),
(131, .layer 0x28d449aa133459688 0x0 [])]),
(289, .layer 0x0 0x1d9610c482e9e610d94842ecb08624174f3086ca241765843120ba7984365210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca8642143218765098ba75203164a190c3b284c5d3a901b20dd9610c482ea25d0d94482ecb0862417512e86ca421 [(140, .layer 0x28d7442a833661688 0xe864330ca12f7504a602c9 []),
(138, .layer 0x20d44972b83651688 0xe864312ca12f7504a062c9 []),
(133, .layer 0xb749ab443991688 0x0 []),
(131, .layer 0x28766985583851688 0x0 [])]),
(268, .layer 0x0 0x786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c84286430eca13174e4a602c9 [(138, .layer 0x28974c1031d791688 0xe864312ca12f7504a062c9 []),
(133, .layer 0x20d7462a174651688 0x0 []),
(131, .layer 0x28974c2a063791688 0x0 [])]),
(266, .layer 0x0 0xf0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c8428642f0ca13174e4a062c9 [(133, .layer 0x20b7498206b791688 0x0 []),
(131, .layer 0x20b74982645791688 0x0 [])]),
(261, .layer 0x0 0xf0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 [(131, .layer 0x20b7498340d791688 0x0 [])]),
(259, .layer 0x0 0x1e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_548_521_ok : valid 3 (((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [548]) ++ [521]) t_c1030_548_521 = true := by
  simp only [t_c1030_548_521, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_548_515 : Tree := .layer 0x0 0x3909a3284d5c39288321ce4268ca13570e4a20c87721346509ab872510643b2ba18905d44ba1b2908595d0c482ea25d0d94482cae862417512e86ca421721346509ab872510643b909a3284d5c39288321d95d0c842ea25d950c842cae864217512eca8642165743210ba8976543210b2ba19085d44bb2a1890595d0c842ea25d950c842cae864217512eca86421 [(265, .layer 0x0 0x21c84d19426ae1c944190ef0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_548_515_ok : valid 3 (((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [548]) ++ [515]) t_c1030_548_515 = true := by
  simp only [t_c1030_548_515, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_548_290 : Tree := .layer 0x0 0x75643210ba89765431208eac864217512eca8624132ba18905d3cc21b29085d590c842ea25d950c482cae8624174f3086ca42133aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842eac864217512eca8624175643210ba8976543120bab219085d44bb2a18905d590c842ea25d950c482eac864217512eca86241 [(161, .layer 0x0 0x875643210ba8976543120b2bc218905d3cc21b290861d590c842ea25d950c482ecb08624174f3086ca421 []),
(140, .layer 0x0 0xcb0e8624174f3086ca421 []),
(137, .layer 0x0 0x0 []),
(133, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_548_290_ok : valid 3 (((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [548]) ++ [290]) t_c1030_548_290 = true := by
  simp only [t_c1030_548_290, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_548_289 : Tree := .layer 0x0 0x195d0c482e9e610d94842cae8624174f3086ca24165743120ba7984365210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642156743120ba8974365120ab3a18905d44ba1b2908595d0c482ea25d0d94482cae862417512e86ca421 [(140, .layer 0x0 0xcb0e8624174f3086ca421 []),
(138, .layer 0x0 0xcb0e8624174f3086ca241 []),
(137, .layer 0x0 0x0 []),
(133, .layer 0x0 0x0 []),
(131, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_548_289_ok : valid 3 (((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [548]) ++ [289]) t_c1030_548_289 = true := by
  simp only [t_c1030_548_289, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_548_268 : Tree := .layer 0x0 0x1d590c482ea25d0d94842eac862417512e86ca42167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842eac862417512e86ca421 [(133, .layer 0x0 0x0 []),
(131, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_548_268_ok : valid 3 (((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [548]) ++ [268]) t_c1030_548_268 = true := by
  simp only [t_c1030_548_268, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_548_266 : Tree := .layer 0x0 0x75643120ba89743651209d590c482ea25d0d94482cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842eac862417512e86ca241 [(133, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_548_266_ok : valid 3 (((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [548]) ++ [266]) t_c1030_548_266 = true := by
  simp only [t_c1030_548_266, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_548_265 : Tree := .layer 0x0 0xcea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca86421 [(133, .layer 0x0 0x0 []),
(131, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_548_265_ok : valid 3 (((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [548]) ++ [265]) t_c1030_548_265 = true := by
  simp only [t_c1030_548_265, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_548_261 : Tree := .layer 0x0 0x19d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca86421 [(131, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_548_261_ok : valid 3 (((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [548]) ++ [261]) t_c1030_548_261 = true := by
  simp only [t_c1030_548_261, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_548_259 : Tree := .layer 0x0 0x33aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca86421 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_548_259_ok : valid 3 (((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [548]) ++ [259]) t_c1030_548_259 = true := by
  simp only [t_c1030_548_259, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_548 : Tree := .layer 0x0 0x5643120ba8974365210ab218905d44ba1b28905590c482ea25d0d948422b219085d44bb2a19085590c842ea25d950c842ac864217512eca864215643210ba8976543120ab219085d44bb2a19085590c842ea25d950c8421590c482ea61d0d94842ac862417530e86ca241 [(522, t_c1030_548_522), (521, t_c1030_548_521), (515, t_c1030_548_515), (290, t_c1030_548_290), (289, t_c1030_548_289), (268, t_c1030_548_268), (266, t_c1030_548_266), (265, t_c1030_548_265), (261, t_c1030_548_261), (259, t_c1030_548_259)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_548_ok : valid 4 ((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [548]) t_c1030_548 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_c1030_548_522_ok, t_c1030_548_521_ok, t_c1030_548_515_ok, t_c1030_548_290_ok, t_c1030_548_289_ok, t_c1030_548_268_ok, t_c1030_548_266_ok, t_c1030_548_265_ok, t_c1030_548_261_ok, t_c1030_548_259_ok, Bool.and_self]

private def t_c1030_545 : Tree := .layer 0x0 0x2b218905d44ba1b29085590c482ea25d0d94842ac862417512e86ca4215643210ba8976543210ab219085d44bb2a19085590c842ea25d950c842ac864217512eca864215643210ba8976543210ab219085d44bb2a19085590c482ea61d0d94842ac862417530e86ca421 [(265, .layer 0x0 0xcea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca86421 [(133, .layer 0x0 0x0 [])]),
(261, .layer 0x0 0x19d50c842ea5e1950c842cea86421752f0ca8624167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c482cea86421752f0ca8642167543210ba9786543120b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a189059d50c842ea5e1950c842cea86421752f0ca86421 [(131, .layer 0x0 0x0 [])])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_545_ok : valid 4 ((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [545]) t_c1030_545 = true := by
  simp only [t_c1030_545, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030_517 : Tree := .layer 0x0 0x2b219085d44bb2a19085590c842ea25d950c482ac864217512eca864215643210ba8976543210ab219085d44bb2a18905590c842ea25d950c842ac864217512eca864215643210ba8976543120ab219085d44bb2a19085590c842ea25d950c842ac864217512eca864215643210ba8976543210ab219085d44bb2a18905590c842ea25d950c842ac864217512eca86421 [(259, .layer 0x0 0x33aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca86421 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_517_ok : valid 4 ((((base ++ [2072]) ++ [1104]) ++ [1030]) ++ [517]) t_c1030_517 = true := by
  simp only [t_c1030_517, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1030 : Tree := .layer 0x0 0x2a18905d4c3a1b2908550c482ea61d0d94842a862417530e86ca421543120ba98743652108543120ba98743652108 [(584, t_c1030_584), (580, t_c1030_580), (577, t_c1030_577), (552, t_c1030_552), (548, t_c1030_548), (545, t_c1030_545), (517, t_c1030_517)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1030_ok : valid 5 (((base ++ [2072]) ++ [1104]) ++ [1030]) t_c1030 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_c1030_584_ok, t_c1030_580_ok, t_c1030_577_ok, t_c1030_552_ok, t_c1030_548_ok, t_c1030_545_ok, t_c1030_517_ok, Bool.and_self]

private def t_c584_324_274 : Tree := .layer 0x0 0x842e6ca11572ec48260b [(194, .layer 0x0 0x10842e6ca114f72c482a618421736508a7b96241530c210b9b28453dcb120a9861085cd94229ee589054c30842e6ca114f72c482a61658743210ba9786543102b2c3a19085d4bc32a18905961d0c842ea5e1950c482cb0e86421752f0ca86241 []),
(193, .layer 0x0 0x43217865087ba926140539961cd0842e69e194d0086cb0e86421752f0ca86043658743210ba9786543012b2c3a19085d4bc32a1810d961d0c842ea5e1950c086cb0e86421752f0ca86043 [(138, .layer 0x6958b9e051b14688 0x0 [])]),
(176, .layer 0x0 0x1950e1c842dea61590c40aca870e4216f530ac86403654387210b7a985643210b2a1c39085bd4c2b21810d950e1c842dea61590c482ca870e4216f530ac86421 []),
(168, .layer 0x0 0xca870e4216f530ac68205654387210b7a985634201b2a1c39085bd4c2b1a1085950e1c842dea6158d0086ca870e4216f530ac68421 []),
(164, .layer 0x0 0x0 [(145, .layer 0x3016c785c54654688 0xca864330e0f7530a48062d []),
(138, .layer 0x0 0x0 []),
(137, .layer 0x35a28cc3991854688 0x0 []),
(131, .layer 0x35a28cc3872854688 0x0 [])]),
(162, .layer 0x0 0x10c855a1c1e2ea4550188e8642f0ca10f7524c82a61 [(140, .layer 0x0 0x0 []),
(137, .layer 0x3095dc05991654688 0x0 []),
(133, .layer 0x3095dc05856654688 0x0 [])]),
(161, .layer 0x0 0x43217865087ba9261450388642f0ca10f7524c82a07 [(140, .layer 0x59ae0c4d51654688 0x0 []),
(138, .layer 0x35705185c53854688 0x0 [])]),
(148, .layer 0x0 0x2190c3b2843dd49320829d0c861d9421eea49904c1686430eca10f7524c826a1 []),
(145, .layer 0x0 0x2190bc32843dd4930a029d950c4a1c1eea6100c594aca86250e0f75308064ca3 []),
(140, .layer 0x0 0x0 [(131, .layer 0x3516c18398a654688 0x0 [])]),
(138, .layer 0x0 0x0 [(133, .layer 0x20775c05c54654688 0x0 [])]),
(137, .layer 0x0 0x8642f0ca10f7524c2860b []),
(134, .layer 0x0 0x0 []),
(133, .layer 0x0 0x0 []),
(131, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c584_324_274_ok : valid 3 (((((base ++ [2072]) ++ [1104]) ++ [584]) ++ [324]) ++ [274]) t_c584_324_274 = true := by
  simp only [t_c584_324_274, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c584_324_259 : Tree := .layer 0x0 0xeca684217350eca6842176534210b9a87653421083b29a1085cd43b29a1084 [(194, .layer 0x0 0x86430eca10f752c420a87658743210ba9786543102b2c3a19085d4bc32a18905961d0c842ea5e1950c40acb0e86421752f0ca86241658743210ba9786543102b2c3a19085d4bc32a18905961d0c842ea5e1950c482cb0e86421752f0ca86241 []),
(176, .layer 0x0 0x32a1c39085bd4c2b219085950e1c842dea61590c482ca870e4216f530ac86421 []),
(164, .layer 0x0 0x21d94d0842e6a1d94d0842 [(146, .layer 0x251ae102c696d4688 0xca864330e0f7530a48260d [])]),
(162, .layer 0x0 0x8642f0ca10f7524c02a87876534210b9a876534210c3b29a1085cd43b29a10850c855a1c1e2ea4541188e [(148, .layer 0x2e16c182ce1654688 0xca864330e0f7530a28460d [])]),
(148, .layer 0x0 0xca86250e0f75308462ca1 []),
(146, .layer 0x0 0x2190bc32843dd49300a29d950c4a1c1eea6104c194af0ca684217350eca68421 []),
(134, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c584_324_259_ok : valid 3 (((((base ++ [2072]) ++ [1104]) ++ [584]) ++ [324]) ++ [259]) t_c584_324_259 = true := by
  simp only [t_c584_324_259, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c584_324_194 : Tree := .layer 0x0 0xeac86421752f0ca8624175643210ba9786543120bab219085d4bc32a18905d590c842ea5e1950c482eac86421752f0ca8624175643210ba9786543120bab219085d4bc32a18905d590c842ea5e1950c482eac86421752f0ca86241 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c584_324_194_ok : valid 3 (((((base ++ [2072]) ++ [1104]) ++ [584]) ++ [324]) ++ [194]) t_c584_324_194 = true := by
  simp only [t_c584_324_194, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c584_324_176 : Tree := .layer 0x0 0x54376210b7a985643102aa1bb1085bd4c2b21908550dd8842dea61590c482a86ec4216f530ac86421 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c584_324_176_ok : valid 3 (((((base ++ [2072]) ++ [1104]) ++ [584]) ++ [324]) ++ [176]) t_c584_324_176 = true := by
  simp only [t_c584_324_176, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c584_324_164 : Tree := .layer 0x0 0x1d94d0842e6a1d94d0842 [(146, .layer 0x0 0xa86430ec0f7530a48260d []),
(131, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c584_324_164_ok : valid 3 (((((base ++ [2072]) ++ [1104]) ++ [584]) ++ [324]) ++ [164]) t_c584_324_164 = true := by
  simp only [t_c584_324_164, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c584_324_162 : Tree := .layer 0x0 0x76534210b9a876534210bb29a1085cd43b29a1084 [(148, .layer 0x0 0xa86430ec0f7530a28460d []),
(145, .layer 0x0 0xf0ca684217350eca68421 []),
(133, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c584_324_162_ok : valid 3 (((((base ++ [2072]) ++ [1104]) ++ [584]) ++ [324]) ++ [162]) t_c584_324_162 = true := by
  simp only [t_c584_324_162, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c584_324_148 : Tree := .layer 0x0 0xa8624ec0f75308462ca1 [(131, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c584_324_148_ok : valid 3 (((((base ++ [2072]) ++ [1104]) ++ [584]) ++ [324]) ++ [148]) t_c584_324_148 = true := by
  simp only [t_c584_324_148, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c584_324_146 : Tree := .layer 0x0 0x150c49d81eea6104c194acea684217350eca68421 [(133, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c584_324_146_ok : valid 3 (((((base ++ [2072]) ++ [1104]) ++ [584]) ++ [324]) ++ [146]) t_c584_324_146 = true := by
  simp only [t_c584_324_146, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c584_324_134 : Tree := .layer 0x0 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c584_324_134_ok : valid 3 (((((base ++ [2072]) ++ [1104]) ++ [584]) ++ [324]) ++ [134]) t_c584_324_134 = true := by
  simp only [t_c584_324_134, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c584_324_131 : Tree := .layer 0x0 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c584_324_131_ok : valid 3 (((((base ++ [2072]) ++ [1104]) ++ [584]) ++ [324]) ++ [131]) t_c584_324_131 = true := by
  simp only [t_c584_324_131, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c584_324 : Tree := .layer 0x0 0x329a1085cd43b29a108594d0842e6a1d94d08420ca684217350eca684210ca684217350eca684212190b2845d4bb128a18594d0842e6a1d94d084286ac4217152eac86421 [(274, t_c584_324_274), (259, t_c584_324_259), (194, t_c584_324_194), (176, t_c584_324_176), (164, t_c584_324_164), (162, t_c584_324_162), (148, t_c584_324_148), (146, t_c584_324_146), (134, t_c584_324_134), (131, t_c584_324_131)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c584_324_ok : valid 4 ((((base ++ [2072]) ++ [1104]) ++ [584]) ++ [324]) t_c584_324 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_c584_324_274_ok, t_c584_324_259_ok, t_c584_324_194_ok, t_c584_324_176_ok, t_c584_324_164_ok, t_c584_324_162_ok, t_c584_324_148_ok, t_c584_324_146_ok, t_c584_324_134_ok, t_c584_324_131_ok, Bool.and_self]

private def t_c584_304 : Tree := .layer 0x0 0x32298905d44ba1b29085914c482ea25d0d948422b219085d4bc32a190850d94842e2a5d590c84286ca4217152eac86421 [(168, .layer 0x0 0x1d58d0842e69e194d0842eac68421734f0ca68421 []),
(164, .layer 0x0 0xce8a62417512e86ca241 [(138, .layer 0x0 0x0 []),
(131, .layer 0x0 0x0 [])]),
(134, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c584_304_ok : valid 4 ((((base ++ [2072]) ++ [1104]) ++ [584]) ++ [304]) t_c584_304 = true := by
  simp only [t_c584_304, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c584_292 : Tree := .layer 0x0 0x6534210b9a876534210b29a1085cd43b29a10842b219085d4bc32a19085590c842ea5e1950c842ac86421752f0ca862415643210ba9786543210994d0842e6a1d94d0842 [(274, .layer 0x0 0x195d0c842ea5e1950c842cae86421752f0ca8642165743210ba9786543021b2ba19085d4bc32a1890595d0c842ea5e1950c8428642eca11752ea48260d [(162, .layer 0x0 0x86430eca10f752a4280c743218765087ba95214306a190c3b2843dd4a90a1b050c861d9421eea5485018e86430eca10f752a428c61 []),
(161, .layer 0x0 0x43217865087ba925140639961cd0842e69e194d0086cb0e86421752f0ca86043 [(138, .layer 0x3042eb2c38345c688 0x0 [])]),
(148, .layer 0x0 0x2190c3b2843dd492a0831d0c861d9421eea49504c1a86430eca10f7524a826c1 []),
(145, .layer 0x0 0x2190bc32843dd4928a031d950c4a1c1eea6100c594aca86250e0f75308064ca3 []),
(140, .layer 0x0 0x0 [(131, .layer 0x2b1b0b1682b254688 0x0 [])]),
(138, .layer 0x0 0x0 [(133, .layer 0x281ae52e84265c688 0x0 [])]),
(137, .layer 0x0 0x8642f0ca10f7524a2860d []),
(134, .layer 0x0 0x0 []),
(133, .layer 0x0 0x0 []),
(131, .layer 0x0 0x0 [])]),
(259, .layer 0x0 0xeca684217350eca6842176534210b9a876534210865743210ba9786543210b2ba19085d4bc32a1908595d0c842ea5e1950c482cae86421752f0ca86421 [(162, .layer 0x0 0x86430eca10f752a420c87658743210ba9786543102b2c3a19085d4bc32a18905961d0c842ea5e1950c40acb0e86421752f0ca86241 []),
(148, .layer 0x0 0xca86250e0f75308462ca1 []),
(146, .layer 0x0 0x2190bc32843dd49280a31d950c4a1c1eea6104c194af0ca684217350eca68421 []),
(134, .layer 0x0 0x0 [])]),
(162, .layer 0x0 0xeac86421752f0ca8624175643210ba9786543120bab219085d4bc32a18905d590c842ea5e1950c482eac86421752f0ca86241 []),
(148, .layer 0x0 0xa8624ec0f75308462ca1 [(131, .layer 0x0 0x0 [])]),
(146, .layer 0x0 0x150c49d81eea6104c194acea684217350eca68421 [(133, .layer 0x0 0x0 [])]),
(134, .layer 0x0 0x0 []),
(131, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c584_292_ok : valid 4 ((((base ++ [2072]) ++ [1104]) ++ [584]) ++ [292]) t_c584_292 = true := by
  simp only [t_c584_292, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c584_276 : Tree := .layer 0x0 0x5643210ba9786543120ab219085d4bc32a19085590c842ea5e1950c842ac86421752f0ca864215643210ba9786543120ab219085d4bc32a190848624ca11752e8462ca1 [(259, .layer 0x0 0x195d0c842ea5e1950c482cae86421752f0ca8642165743210ba9786543210b2ba19085d4bc32a1908595d0c842ea5e1950c482cae86421752f0ca86421 [(146, .layer 0x0 0x2190c3b2843dd4a108329d961d0c842ea5e1950c40acb0e86421752f0ca86241 []),
(140, .layer 0x0 0x0 []),
(138, .layer 0x0 0x8642f0ca10f75248026cb []),
(134, .layer 0x0 0x0 [])]),
(146, .layer 0x0 0x3ab219085d4bc32a18905d590c842ea5e1950c482eac86421752f0ca86241 []),
(140, .layer 0x0 0xeac68421734f0ca68421 []),
(138, .layer 0x0 0xeac68421734f0ca68241 []),
(134, .layer 0x0 0x0 []),
(131, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c584_276_ok : valid 4 ((((base ++ [2072]) ++ [1104]) ++ [584]) ++ [276]) t_c584_276 = true := by
  simp only [t_c584_276, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c584_262 : Tree := .layer 0x0 0x1590c842ea5e1950c086ac86421752f0ca864215643210ba9786543021ab219085d4bc32a19085590c842ea5e1950c086ac86421752f0ca864215643210ba9786543210ab219085d4bc32a19085590c842ea5e1950c086ac86421752f0ca86421 [(133, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c584_262_ok : valid 4 ((((base ++ [2072]) ++ [1104]) ++ [584]) ++ [262]) t_c584_262 = true := by
  simp only [t_c584_262, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c584 : Tree := .layer 0x0 0x14d0842e6a1d94d084229a1085cd43b29a1084534210b9a876534210a9a1085cd43b29a10854d0842e6a1d94d0842a684217350eca68421 [(324, t_c584_324), (304, t_c584_304), (292, t_c584_292), (276, t_c584_276), (262, t_c584_262)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c584_ok : valid 5 (((base ++ [2072]) ++ [1104]) ++ [584]) t_c584 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_c584_324_ok, t_c584_304_ok, t_c584_292_ok, t_c584_276_ok, t_c584_262_ok, Bool.and_self]

private def t_c580_530_321 : Tree := .layer 0x0 0x3b109aa04d5c3b120a985d884d5026ae1d89054c2ec426a813570ec482a611d884d5026ae1d89054c267453120ba9784365120833a298905d4bc21b289059d50c842ea5e1950c842cea86421752f0ca86421762135409ab8762415309d884d5026ae1d89054c2a8ec64217512eca8604354763210ba8976543012aa3b19085d44bb2a1810d51d8c842ea25d950c086a8ec64217512eca86043 [(266, .layer 0x0 0x21d884d5026ae1d89054c30ec426a813570ec482a618762135409ab876241530a1d884d5026ae1d89054c2768453120ba978436512083b42298905d4bc21b28905da150c842ea5e1950c842ed0a86421752f0ca86421 [(168, .layer 0x35830ad5073322688 0xeca87304216f530ac682057654398210b7a985634201bb2a1cc1085bd4c2b1a1085d950e60842dea6158d0086eca87304216f530ac68421 []),
(164, .layer 0x356305690f4322688 0x4c3b109aa04d5c3b120a98550c8625d821eea418c5492 [(145, .endScan 0x3563056878c322688)]),
(162, .layer 0x357061690f2322688 0x543218976087ba90631542a190b2bcc03c4dd0a992305da2514c482ea5e10d944830ed28a6241752f086ca241 [(133, .endScan 0x3570616919a322688)]),
(161, .layer 0x2dc340e90f2322688 0x44bb109aa04d5c3b120a98625d884d5026ae1d89054c30ed28a6241752f086ca241 []),
(145, .layer 0x2dc340ea0f1322688 0x261d884d5026ae1d89054c2ed308a6241752f086ca241 []),
(137, .layer 0x2d8c61a8c53322688 0x112ec426a813570ec482a61 [])]),
(168, .layer 0x0 0xca870e4216f530ac68205654387210b7a985634201b2a1c39085bd4c2b1a1085950e1c842dea6158d0086ca870e4216f530ac68421 []),
(164, .layer 0x0 0x8762135409ab8762415308cf08a6241752f086ca241 [(138, .layer 0x3583051d073b0a688 0x0 []),
(137, .layer 0x2d78058e0e9922688 0x0 [])]),
(162, .layer 0x0 0x19e114c482ea5e10d94482ed08a6241752f086ca241 [(140, .layer 0x2d830d3035b50a688 0x0 []),
(137, .layer 0x2517418e0d172a688 0x0 []),
(133, .layer 0x2d6341ae05390a688 0x0 [])]),
(161, .layer 0x0 0x7862135409ab8762415309e1884d5026ae1d89054c2ed08a6241752f086ca241 [(138, .layer 0x2d8f01a0c6b50a688 0x0 [])]),
(145, .layer 0x0 0x433a298905d4bc21b2890619d14c482ea5e10d944830ce8a6241752f086ca241 []),
(138, .layer 0x0 0x10ec426a813570ec482a61 []),
(137, .layer 0x0 0xf0c426a813570ec482a61 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c580_530_321_ok : valid 3 (((((base ++ [2072]) ++ [1104]) ++ [580]) ++ [530]) ++ [321]) t_c580_530_321 = true := by
  simp only [t_c580_530_321, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c580_530_296 : Tree := .layer 0x0 0x76453120ba98743651208ec8a62417530e86ca24176453120ba9874365120bb2298905d4c3a1b28905d914c482ea61d0d94482ec8a62417530e86ca2410cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842a86ec4217152eac6820554376210b8a975634201aa1bb1085c54bab1a108550dd8842e2a5d58d0086a86ec4217152eac68421 [(164, .layer 0x0 0xf0c8a62417530e86ca241 [(138, .layer 0x0 0x0 []),
(137, .layer 0x36a059a88d18ca688 0x0 []),
(131, .layer 0x2e1660e88728ca688 0x0 [])]),
(162, .layer 0x0 0x1e1914c482ea61d0d94482f0c8a62417530e86ca241 [(140, .layer 0x0 0x0 []),
(137, .layer 0x34170b2c0f14ca688 0x0 []),
(133, .layer 0x28d2e82c1994ca688 0x0 [])]),
(161, .layer 0x0 0x6782135409ab786241530bc32298905d4c3a1b2890550e1d8842e1ea558d0086f0c8a62417530e86ca241 []),
(134, .layer 0x0 0x0 []),
(133, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c580_530_296_ok : valid 3 (((((base ++ [2072]) ++ [1104]) ++ [580]) ++ [530]) ++ [296]) t_c580_530_296 = true := by
  simp only [t_c580_530_296, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c580_530_292 : Tree := .layer 0x0 0x3b109aa04d5c3b120a985d884d5026ae1d89054c2ec426a813570ec482a611d884d5026ae1d89054c2ce8a6241752f086ca24167453120ba97843651208cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca86421762135409ab8762415308ce8a62417530e86ca241 [(266, .layer 0x0 0x219d14c482ea61d0d944830ec426a813570ec482a618762135409ab876241530c33a298905d4c3a1b2890619d14c482ea61d0d944830ce8a62417530e86ca241867453120ba98743651208ed0a86421752f0ca86421768543210ba9786543210bb42a19085d4bc32a19085da150c842ea5e1950c842ed0a86421752f0ca86421 [(162, .layer 0x0 0x130ce2468a13570e82c46a1543291876087ba95213604aa1948c3b043dd4a909b206259d14c482ea61d0d9448312ce8a62417530e86ca241 []),
(161, .layer 0x30b3543035c8ca688 0x44bb109aa04d5c3b120a986259d14c482ea61d0d9448312ce8a62417530e86ca241 [])]),
(265, .layer 0x0 0x7682135409ab7862415308ed08a6241752f086ca241768453120ba97843651208ed0a86421752f0ca86421768543210ba9786543210bb42a19085d4bc32a19085da150c842ea5e1950c842ed0a86421752f0ca86421 [(162, .layer 0x34170b3581a2ca688 0x5321849760879ba2503614a990c24bb043cdd129830a61da514c482ea5e10d944830ed28a6241752f086ca241 []),
(161, .layer 0x3097616581a2ca688 0x87692135409ab786241530aa1948c3b043dd4a901b0a550ca461d821eea5480d9070ed28a6241752f086ca241 []),
(140, .layer 0x6ba616a81c2ca688 0xa643290ec10f3744a60c29 []),
(138, .layer 0x976b2e8132ca688 0xa643092ec10f3744a06c29 []),
(133, .layer 0x3417694541c2ca688 0x0 []),
(131, .layer 0x309761655032ca688 0x0 [])]),
(162, .layer 0x0 0x1da114c482ea5e10d94482ed08a6241752f086ca241 [(140, .layer 0x0 0x0 []),
(137, .layer 0x28d2e82c1994ca688 0x0 []),
(133, .layer 0x2cd80b2c0f14ca688 0x0 [])]),
(161, .layer 0x0 0x7862135409ab876241530b3c2298905d4bc21b28905e1884d5026ae1d89054c2ed08a6241752f086ca241 []),
(138, .layer 0x0 0x10ce8a6241752f086ca241 []),
(137, .layer 0x0 0xf0c426a813570ec482a61 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c580_530_292_ok : valid 3 (((((base ++ [2072]) ++ [1104]) ++ [580]) ++ [530]) ++ [292]) t_c580_530_292 = true := by
  simp only [t_c580_530_292, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c580_530_290 : Tree := .layer 0x0 0x761234509ab874162350bb091a284d5c3a0b11a859c84d5026ade189054c267453120ba978436512099d14c482ea5e10d94482ce8a6241752f086ca24133aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842ec2468a13570e82c46a119d14c482ea61d0d94482ce8a62417530e86ca241 [(268, .layer 0x0 0x219d14c482ea61d0d944830ce426a813570ec482a618672135409ab876241530c33a298905d4c3a1b2890619d14c482ea61d0d944830ce8a62417530e86ca241867453120ba98743651209da150c842ea5e1950c842ed0a86421752f0ca86421768543210ba9786543210bb42a19085d4bc32a19085da150c842ea5e1950c842ed0a86421752f0ca86421 [(161, .layer 0x2d830d2035e68a688 0x44b3909aa04d5c3b120a986259d14c482ea61d0d9448312ce8a62417530e86ca241 [])]),
(265, .layer 0x0 0x7682135409ab786241530bb42298905d4bc21b28904ed08a6241752f086ca241768453120ba97843651209da150c842ea5e1950c842ed0a86421752f0ca86421768543210ba9786543210bb42a19085d4bc32a19085da150c842ea5e1950c842ed0a86421752f0ca86421 [(161, .layer 0x3582e0e40f234a688 0x87692135409ab786241530c3b4a298905d4bc21b2890550ca461d821eea5440d8930ed28a6241752f086ca241 []),
(140, .layer 0x2d830d2615b28a688 0x86430b2ec10f3742a0684d []),
(133, .layer 0x2d6341acc1330a688 0x0 []),
(131, .layer 0x2d6341acc1a30a688 0x0 [])]),
(161, .layer 0x0 0x7682135409ab786241530bb42298905d4bc21b289059e114c482ea5e10d94482ed08a6241752f086ca241 []),
(140, .layer 0x0 0x10ce8a6241752f086ca241 []),
(137, .layer 0x0 0xed0426a81356f0c482a61 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c580_530_290_ok : valid 3 (((((base ++ [2072]) ++ [1104]) ++ [580]) ++ [530]) ++ [290]) t_c580_530_290 = true := by
  simp only [t_c580_530_290, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c580_530_289 : Tree := .layer 0x0 0xce426a81356f0c482a6133a298905d4bc21b289059d14c482ea5e10d94482ce8a6241752f086ca24167453120ba9784365120b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca86421672135409ab876241530b3a298905d4c3a1b289059d14c482ea61d0d94482ce8a62417530e86ca241 [(137, .layer 0x0 0x10ce8a6241752f086ca241 []),
(133, .layer 0x0 0x0 []),
(131, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c580_530_289_ok : valid 3 (((((base ++ [2072]) ++ [1104]) ++ [580]) ++ [530]) ++ [289]) t_c580_530_289 = true := by
  simp only [t_c580_530_289, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c580_530 : Tree := .layer 0x0 0xc8a62417530e86ca24162135409ab876241530b109aa04d5c3b120a985914c482ea61d0d94482c8a62417530e86ca2416453120ba9874365120b2298905d4c3a1b28905914c482ea61d0d944820c8a62417530e86ca2413109aa04d5c3b120a985518c842ea25d950c842c8a62417530e86ca241 [(321, t_c580_530_321), (296, t_c580_530_296), (292, t_c580_530_292), (290, t_c580_530_290), (289, t_c580_530_289)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c580_530_ok : valid 4 ((((base ++ [2072]) ++ [1104]) ++ [580]) ++ [530]) t_c580_530 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_c580_530_321_ok, t_c580_530_296_ok, t_c580_530_292_ok, t_c580_530_290_ok, t_c580_530_289_ok, Bool.and_self]

private def t_c580_522_322 : Tree := .layer 0x0 0x7321654098ba76213540b990b2a04c5d3b109aa05cc85950262e9d884d5027321654098ba762135408e642ca813174ec426a81065473120ba798436521099d50c842ea5e1950c842e642ca813174ec426a817321654098ba76213540b990b2a04c5d3b109aa0551d8c842ea25d950c40aa8ec64217512eca8624154763210ba8976543102aa3b19085d44bb2a1890551d8c842ea25d950c482a8ec64217512eca86241 [(193, .layer 0x0 0x87321654098ba76213540b2a4399085d3cc32a1810d9521cc842e9e61950c04aca90e642174f30ca86043654873210ba7986543012b2a4399085d3cc32a1810d9521cc842e9e61950c086ca90e642174f30ca86043 []),
(168, .layer 0x0 0x1950e1c842dea6158d040aca870e4216f530ac68403654387210b7a985634210b2a1c39085bd4c2b1a010d950e1c842dea6158d0482ca870e4216f530ac68421 []),
(164, .layer 0x0 0x87321654098ba762135408 [(146, .layer 0x0 0xca92f0624174f3086ca241 []),
(145, .layer 0x2d13614465670a688 0x0 []),
(137, .layer 0x2dc40cc29ab90a688 0x0 [])]),
(162, .layer 0x0 0x321876450987ba1362504bc190b2a04c5d3b109aa04 [(148, .layer 0x0 0xca92f0624174f3086ca421 []),
(145, .layer 0x5d60b8465670a688 0xca92f0624174f3086ca025 []),
(133, .layer 0x5d60b84cd170a688 0x0 [])]),
(161, .layer 0x0 0x78321654098ba76213540bc190b2a04c5d3b109aa04f0642ca813174ec426a81 [(146, .layer 0x2d0e6c0635191a688 0xca92f0624174f3086ca205 [])]),
(146, .layer 0x0 0x43990b2a04c5d3b109aa059521cc482e9e610d9440aca90e624174f3086ca241 []),
(145, .layer 0x0 0x1e0c85950262e9d884d502ca90e624174f3086ca043 []),
(137, .layer 0x0 0x10e642ca813174ec426a81 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c580_522_322_ok : valid 3 (((((base ++ [2072]) ++ [1104]) ++ [580]) ++ [522]) ++ [322]) t_c580_522_322 = true := by
  simp only [t_c580_522_322, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c580_522_321 : Tree := .layer 0x0 0x32a398905d3cc21b290859d50c842ea5e1950c842cea86421752f0ca864213216754098ba72613054aa3b19085d44bb2a1810d51d8c842ea25d950c04aa8ec64217512eca8604354763210ba8976543012aa3b19085d44bb2a1810d51d8c842ea25d950c086a8ec64217512eca86043 [(168, .layer 0x0 0x1950e1c842dea6158d040aca870e4216f530ac68403654387210b7a985634210b2a1c39085bd4c2b1a010d950e1c842dea6158d0482ca870e4216f530ac68421 []),
(164, .layer 0x0 0x0 [(146, .layer 0x5da056963470a688 0xca92f0624174f3086ca241 []),
(145, .layer 0x5d8852d0f191a688 0x0 []),
(137, .layer 0x2d13098e15171a688 0x0 []),
(131, .layer 0x3563052d21e90a688 0x0 [])]),
(162, .layer 0x0 0x63214587079ba81530624b190bc2a04bdd41318aa04 [(148, .layer 0x35830ad917450a688 0xca92f0624174f3086ca421 []),
(145, .layer 0x2d6261ae0d190a688 0xca92f0624174f3086ca025 []),
(133, .layer 0x257461a622b50a688 0x0 [])]),
(161, .layer 0x0 0x63217854097ba82613504b190bc2a04bdd41318a824 [(148, .layer 0x3563095917450a688 0x0 []),
(146, .layer 0x2dc340e90f450a688 0xca92f0624174f3086ca205 [])]),
(148, .layer 0x0 0xca90e624174f3086ca403 [(131, .layer 0x3563095a22e90a688 0x0 [])]),
(146, .layer 0x0 0x19521cc482e9e610d9440aca90e624174f3086ca241 [(133, .layer 0x2dc340ea23390a688 0x0 [])]),
(145, .layer 0x0 0x18c85e15025eea0984d016ca90e624174f3086ca043 []),
(140, .layer 0x0 0xc6430ea812f7504c620a9 []),
(137, .layer 0x0 0xc642f0a812f7504c260a9 []),
(134, .layer 0x0 0x0 []),
(133, .layer 0x0 0x0 []),
(131, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c580_522_321_ok : valid 3 (((((base ++ [2072]) ++ [1104]) ++ [580]) ++ [522]) ++ [321]) t_c580_522_321 = true := by
  simp only [t_c580_522_321, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c580_522_296 : Tree := .layer 0x0 0xe68ac2417134e68ac2411cd158482e269cd158482e68ac2417134e68ac24173456120b89a73456120b9a2b0905c4d39a2b0905cd158482e269cd15848219d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a1908550dd8842e2a5d58d040aa86ec4217152eac6840354376210b8a975634210aa1bb1085c54bab1a010d50dd8842e2a5d58d0482a86ec4217152eac68421 [(164, .layer 0x0 0x2a1c3b1085c3d4ab1a100c [(146, .layer 0x0 0x12a870ec42170f52ac68421 []),
(145, .layer 0x2e1689a60d18ca688 0x0 []),
(131, .layer 0x4d75802b8b8ca688 0x0 [])]),
(162, .layer 0x0 0x543876210b87a95634102aa1c3b1085c3d4ab1a0904 [(148, .layer 0x0 0x12a870ec42170f52ac68241 []),
(145, .layer 0x34a30b2c0f14ca688 0xa9270ec42170f52ac68205 []),
(133, .layer 0x4d2ea2cc194ca688 0x0 [])]),
(161, .layer 0x0 0x63217854097ba82613504aa1c3b1085c3d4ab1a010d159e0c482e9e250d9440aa870ec42170f52ac68043 []),
(134, .layer 0x0 0x0 []),
(133, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c580_522_296_ok : valid 3 (((((base ++ [2072]) ++ [1104]) ++ [580]) ++ [522]) ++ [296]) t_c580_522_296 = true := by
  simp only [t_c580_522_296, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c580_522_292_274 : Tree := .layer 0x0 0x422b398905d44ba1b28904642ed0a812f1744c26a81845673120ba8974365120c22b398905d44ba1b289061159cc482ea25d0d9448308ace62417512e86ca2411da150c842ea5e1950c842ed0a86421752f0ca86421768543210ba9786543210bb42a19085d4bc32a19085da150c842ea5e1950c84308ace62417512e86ca241 [(162, .layer 0x0 0x72a8430ec10f734a428c61395421876087b9a5214630c190bb4aa04bc5d1318aa0625159cc482ea25d0d94483128ace62417512e86ca241 []),
(161, .layer 0xba4d6cc422da688 0x4190bb4aa04bc5d1309aa0625159cc482ea25d0d94483128ace62417512e86ca241 []),
(133, .layer 0x2e82c1ae8112da688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c580_522_292_274_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [580]) ++ [522]) ++ [292]) ++ [274]) t_c580_522_292_274 = true := by
  simp only [t_c580_522_292_274, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c580_522_292_273 : Tree := .layer 0x0 0xa90ce6241750f286ca043548673120ba87943650218ed0a86421752f0ca86421768543210ba9786543210bb42a19085d4bc32a19085da150c842ea5e1950c842ed0a86421752f0ca86421 [(162, .layer 0x2c1ae12cc1a2ca688 0x5321849760879ba2504613bb190a2cc03cdd40a983125cc861a55025e2e898c55030a92ce6241750f286ca043 []),
(161, .layer 0x30976a24a1a2ca688 0x7321869540978ba2613504b990c34aa04bc5d1318a82615259cc482ea1e50d940870a92ce6241750f286ca043 []),
(140, .layer 0x2e104d6e8112da688 0xe6432d0a812f1744c62a09 []),
(137, .layer 0x20dae164a132ca688 0xe6430d2a812f1744c26a09 []),
(134, .layer 0x2e1289ae8112da688 0x0 []),
(133, .layer 0x36945130ad42ca688 0x0 []),
(131, .layer 0x3097610cac22ea688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c580_522_292_273_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [580]) ++ [522]) ++ [292]) ++ [273]) t_c580_522_292_273 = true := by
  simp only [t_c580_522_292_273, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c580_522_292_265 : Tree := .layer 0x0 0x321768540978ba2613504990bb42a04bc5d1318a8240ed0a86421752f0ca86421768543210ba9786543210bb42a19085d4bc32a19085da150c842ea5e1950c842ed0a86421752f0ca86421 [(162, .layer 0x34a30a709542da688 0x3821549760879ba2503614c190bb4aa04bc5d1318a824a86e42d300f1752a248c61 [(145, .endScan 0x522b3c498905d3c4a1b280940974c750e22ea688)]),
(161, .layer 0x5984c6eb022da688 0x8321769540978ba2613504c190bb4aa04bc5d1318a825d91624c482e9e610d9440a72a8430ec10f734a406c83 []),
(148, .layer 0x6b04bae8112da688 0x0 [(131, .endScan 0x5986b358112da688)]),
(146, .layer 0x976b2e8112da688 0xe085525d821e6e8940d852eca930624174f3086ca241 []),
(145, .layer 0x28da680d41c2ea688 0x20c85da55025e2e8984d412eca930624174f3086ca043 []),
(133, .layer 0x26b80d4d41c2e2688 0x0 []),
(131, .layer 0x5da094eb022da688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c580_522_292_265_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [580]) ++ [522]) ++ [292]) ++ [265]) t_c580_522_292_265 = true := by
  simp only [t_c580_522_292_265, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c580_522_292_259 : Tree := .layer 0x0 0x642ed0a812f1744c26a09190bb42a04bc5d1318a8240ed0a86421752f0ca86421768543210ba9786543210bb42a19085d4bc32a19085da150c842ea5e1950c842ed0a86421752f0ca86421 [(162, .layer 0x20b8ea260ea2e2688 0xa865230ec10f752a420c87543291876087ba95210634c190bb4aa04bc5d1318a82550ca461d821eea5484190ea865230ec10f752a420c87 []),
(161, .layer 0x20b8cc2eb022da688 0x8321769540978ba2613504c190bb4aa04bc5d1318a825d91624c482e9e610d9440aa865230ec10f752a402c87 []),
(148, .layer 0x30b3416a9812da688 0xeca930624174f3086ca403 []),
(146, .layer 0x3412ea2c1894da688 0x1c10aa4bb043cdd1280b1a5d95260c482e9e610d9440aeca930624174f3086ca241 []),
(145, .layer 0x28da612d8c14ca688 0x20c85da55025e2e8984d412eca930624174f3086ca043 []),
(137, .layer 0x2d134c2898b4ca688 0x10642ed2a812f1744c26a09 []),
(133, .layer 0x2cd860658194ea688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c580_522_292_259_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [580]) ++ [522]) ++ [292]) ++ [259]) t_c580_522_292_259 = true := by
  simp only [t_c580_522_292_259, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c580_522_292_162 : Tree := .layer 0x0 0x63214587079ba81530624990bb42a04bc5d1318aa04 [(148, .layer 0x0 0xca92f0624174f3086ca421 []),
(145, .layer 0x2c1ae12cc194ca688 0xca92f0624174f3086ca025 []),
(133, .layer 0x34128bac1994ca688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c580_522_292_162_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [580]) ++ [522]) ++ [292]) ++ [162]) t_c580_522_292_162 = true := by
  simp only [t_c580_522_292_162, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c580_522_292_161 : Tree := .layer 0x0 0x321768540978ba2613504990bb42a04bc5d1318a825915e0c482e9e610d9440a [(148, .layer 0x30b3416cc094da688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c580_522_292_161_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [580]) ++ [522]) ++ [292]) ++ [161]) t_c580_522_292_161 = true := by
  simp only [t_c580_522_292_161, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c580_522_292_148 : Tree := .layer 0x0 0xca90e624174f3086ca403 [(131, .layer 0x30b3416a9832ca688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c580_522_292_148_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [580]) ++ [522]) ++ [292]) ++ [148]) t_c580_522_292_148 = true := by
  simp only [t_c580_522_292_148, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c580_522_292_146 : Tree := .layer 0x0 0x19521cc482e9e610d9440aca90e624174f3086ca241 [(133, .layer 0x3417682a05c2ea688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c580_522_292_146_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [580]) ++ [522]) ++ [292]) ++ [146]) t_c580_522_292_146 = true := by
  simp only [t_c580_522_292_146, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c580_522_292_145 : Tree := .layer 0x0 0xc85da15025e2e8984d502ca90e624174f3086ca043 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c580_522_292_145_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [580]) ++ [522]) ++ [292]) ++ [145]) t_c580_522_292_145 = true := by
  simp only [t_c580_522_292_145, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c580_522_292_140 : Tree := .layer 0x0 0x6430cea812f1744c62a09 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c580_522_292_140_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [580]) ++ [522]) ++ [292]) ++ [140]) t_c580_522_292_140 = true := by
  simp only [t_c580_522_292_140, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c580_522_292_137 : Tree := .layer 0x0 0x642ed0a812f1744c26a09 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c580_522_292_137_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [580]) ++ [522]) ++ [292]) ++ [137]) t_c580_522_292_137 = true := by
  simp only [t_c580_522_292_137, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c580_522_292_134 : Tree := .layer 0x0 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c580_522_292_134_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [580]) ++ [522]) ++ [292]) ++ [134]) t_c580_522_292_134 = true := by
  simp only [t_c580_522_292_134, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c580_522_292_133 : Tree := .layer 0x0 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c580_522_292_133_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [580]) ++ [522]) ++ [292]) ++ [133]) t_c580_522_292_133 = true := by
  simp only [t_c580_522_292_133, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c580_522_292_131 : Tree := .layer 0x0 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c580_522_292_131_ok : valid 2 ((((((base ++ [2072]) ++ [1104]) ++ [580]) ++ [522]) ++ [292]) ++ [131]) t_c580_522_292_131 = true := by
  simp only [t_c580_522_292_131, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c580_522_292 : Tree := .layer 0x0 0xcea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca864210 [(274, t_c580_522_292_274), (273, t_c580_522_292_273), (265, t_c580_522_292_265), (259, t_c580_522_292_259), (162, t_c580_522_292_162), (161, t_c580_522_292_161), (148, t_c580_522_292_148), (146, t_c580_522_292_146), (145, t_c580_522_292_145), (140, t_c580_522_292_140), (137, t_c580_522_292_137), (134, t_c580_522_292_134), (133, t_c580_522_292_133), (131, t_c580_522_292_131)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c580_522_292_ok : valid 3 (((((base ++ [2072]) ++ [1104]) ++ [580]) ++ [522]) ++ [292]) t_c580_522_292 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_c580_522_292_274_ok, t_c580_522_292_273_ok, t_c580_522_292_265_ok, t_c580_522_292_259_ok, t_c580_522_292_162_ok, t_c580_522_292_161_ok, t_c580_522_292_148_ok, t_c580_522_292_146_ok, t_c580_522_292_145_ok, t_c580_522_292_140_ok, t_c580_522_292_137_ok, t_c580_522_292_134_ok, t_c580_522_292_133_ok, t_c580_522_292_131_ok, Bool.and_self]

private def t_c580_522_290 : Tree := .layer 0x0 0x33aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c8423214576089ba71530624990b3aa04c5d39318aa04 [(276, .layer 0x0 0x642cf0a812f1744c268a1845673120ba8974365210c22b398905d44ba1b290861159cc482ea25d0d9484308ace62417512e86ca4213b42a19085d4bc32a19085da150c842ea5e1950c842ed0a86421752f0ca86421768543210ba9786543210bb42a19085d4bc32a19085da150c842ea5e1950c84308ace62417512e86ca421 [(161, .layer 0x2e1a0d60aca31a688 0x4190b3caa04bc5d1309a28625159cc482ea25d0d94843128ace62417512e86ca421 []),
(133, .layer 0x261adc250532e2688 0x0 []),
(131, .layer 0x261adc2505a2e2688 0x0 [])]),
(273, .layer 0x0 0x422b398905d44ba1b28094845673120ba8974365012c22b398905d44ba1b280961159cc482ea25d0d9404b08ace62417512e86ca0253b42a19085d4bc32a19085da150c842ea5e1950c842ed0a86421752f0ca86421768543210ba9786543210bb42a19085d4bc32a19085da150c842ea5e1950c84308ace62417512e86ca025 [(161, .layer 0x5cec98079434a688 0x763218954097ba82613504bb190c4aa04bdd41318a82625159cc482ea25d0d9404b128ace62417512e86ca025 []),
(134, .layer 0x2514698672b28a688 0x0 []),
(133, .layer 0x2d6261acc1330a688 0x0 [])]),
(261, .layer 0x0 0x642cf0a812f1744c260a9190b3c2a04bc5d131882a41da150c842ea5e1950c842ed0a86421752f0ca86421768543210ba9786543210bb42a19085d4bc32a19085da150c842ea5e1950c842ed0a86421752f0ca86421 [(161, .layer 0x5d60970cd42ca688 0x8321679540978ba2613054c190b3caa04bc5d131882a5d91624c482e9e610d9440aa865230ec10f752a204c87 []),
(148, .layer 0x30a24bac18969a688 0xe085165d821e6e85408d92eca930624174f3086ca403 []),
(146, .layer 0x6b3096e84169a688 0x1d95260c482e9e610d9440aeca930624174f3086ca241 []),
(145, .layer 0x3510694eb0169a688 0x20c859e55025e2e8984c152eca930624174f3086ca043 []),
(137, .layer 0x5d609709932ca688 0x10642cf2a812f1744c260a9 []),
(131, .layer 0x5d6097099a2ca688 0x0 [])]),
(161, .layer 0x0 0x63217854097ba82613504b190bc2a04bdd41318a825915e0c482e9e610d9440a [(148, .layer 0x2e1a0d60ac951a688 0x0 [])]),
(148, .layer 0x0 0xca90e624174f3086ca403 [(131, .layer 0x261adc2505a2e2688 0x0 [])]),
(146, .layer 0x0 0x19521cc482e9e610d9440aca90e624174f3086ca241 [(133, .layer 0x3510697584329a688 0x0 [])]),
(145, .layer 0x0 0x18c85e15025eea0984d016ca90e624174f3086ca043 []),
(140, .layer 0x0 0xc6430ea812f7504c620a9 []),
(137, .layer 0x0 0xc642f0a812f7504c260a9 []),
(134, .layer 0x0 0x0 []),
(133, .layer 0x0 0x0 []),
(131, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c580_522_290_ok : valid 3 (((((base ++ [2072]) ++ [1104]) ++ [580]) ++ [522]) ++ [290]) t_c580_522_290 = true := by
  simp only [t_c580_522_290, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c580_522_289 : Tree := .layer 0x0 0x33aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca864213216754098ba72613504990b3aa04c5d39318a825159cc482ea25d0d9440a [(276, .layer 0x0 0x108ace62417512e86ca403422b398905d44ba1b2900e1159cc482ea25d0d9480708ace62417512e86ca403845673120ba8974365201bb42a19085d4bc32a19085da150c842ea5e1950c842ed0a86421752f0ca86421768543210ba9786543210bb42a19085d4bc32a19085da150c842ea5e1950c842ed0a86421752f0ca86421 [(134, .layer 0xba696cc132ca688 0x0 []),
(131, .layer 0x3097616415929a688 0x0 [])]),
(148, .layer 0x0 0xca90e624174f3086ca403 [(131, .layer 0x3516670419d28a688 0x0 [])]),
(146, .layer 0x0 0x19521cc482e9e610d9440aca90e624174f3086ca241 [(133, .layer 0x6b309ad84329a688 0x0 [])]),
(145, .layer 0x0 0x18c85e15025eea0984d016ca90e624174f3086ca043 []),
(140, .layer 0x0 0xc6430ea812f7504c620a9 []),
(137, .layer 0x0 0xc642f0a812f7504c260a9 []),
(134, .layer 0x0 0x0 []),
(133, .layer 0x0 0x0 []),
(131, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c580_522_289_ok : valid 3 (((((base ++ [2072]) ++ [1104]) ++ [580]) ++ [522]) ++ [289]) t_c580_522_289 = true := by
  simp only [t_c580_522_289, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c580_522_276 : Tree := .layer 0x0 0x19d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a19084a8ec62417512e86ca403 [(259, .layer 0x0 0xc49521d821e6e890058d6642ed0a812f1744c2680b190bb42a04bc5d1318a02c768543210ba9786543210bb42a19085d4bc32a19085da150c842ea5e1950c842ed0a86421752f0ca86421768543210ba9786543210bb42a19085d4bc32a19085da150c842ea5e1950c842ed0a86421752f0ca86421 [(146, .layer 0x2d1a662219ca4a688 0x2a18c943b043dd4a1081b2dd95260c482e9e610d9440aeca930624174f3086ca241 []),
(145, .layer 0x35136628a5c462688 0x20c85da55025e2e8984d016eca930624174f3086ca043 []),
(137, .layer 0x261ad784a19462688 0x10642ed2a812f1744c2680b [])]),
(146, .layer 0x0 0x19521cc482e9e610d9440aca90e624174f3086ca241 [(133, .layer 0x2d98616218b85a688 0x0 [])]),
(145, .layer 0x0 0xc85da15025e2e8984d016ca90e624174f3086ca043 []),
(140, .layer 0x0 0x6430cea812f1744c6280b []),
(137, .layer 0x0 0x642ed0a812f1744c2680b []),
(134, .layer 0x0 0x0 []),
(133, .layer 0x0 0x0 []),
(131, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c580_522_276_ok : valid 3 (((((base ++ [2072]) ++ [1104]) ++ [580]) ++ [522]) ++ [276]) t_c580_522_276 = true := by
  simp only [t_c580_522_276, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c580_522_274 : Tree := .layer 0x0 0xd849d1425ee28c49914267543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210951d8c482ea25d0d9440aa8ec62417512e86ca241 [(261, .layer 0x0 0xc49161d821e6e85008d96642cf0a812f1744c2608b190b3c2a04bc5d1318822ced0a86421752f0ca86421768543210ba9786543210bb42a19085d4bc32a19085da150c842ea5e1950c842ed0a86421752f0ca86421768543210ba9786543210bb42a19085d4bc32a19085da150c842ea5e1950c842ed0a86421752f0ca86421 [(145, .layer 0x6735b80a54662688 0x20c859e55025e2e8984c116eca930624174f3086ca043 []),
(137, .layer 0x2e8351a442965a688 0x10642cf2a812f1744c2608b [])]),
(145, .layer 0x0 0x18c85e15025eea0984d016ca90e624174f3086ca043 []),
(137, .layer 0x0 0xc642f0a812f7504c260a9 []),
(134, .layer 0x0 0x0 []),
(133, .layer 0x0 0x0 []),
(131, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c580_522_274_ok : valid 3 (((((base ++ [2072]) ++ [1104]) ++ [580]) ++ [522]) ++ [274]) t_c580_522_274 = true := by
  simp only [t_c580_522_274, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c580_522_273 : Tree := .layer 0x0 0x67543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a19084c859d50262e9c984d016a8ec62417512e86ca043 [(140, .layer 0x0 0xc6430ea812f7504c620a9 []),
(137, .layer 0x0 0xc642f0a812f7504c260a9 []),
(134, .layer 0x0 0x0 []),
(133, .layer 0x0 0x0 []),
(131, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c580_522_273_ok : valid 3 (((((base ++ [2072]) ++ [1104]) ++ [580]) ++ [522]) ++ [273]) t_c580_522_273 = true := by
  simp only [t_c580_522_273, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c580_522_268 : Tree := .layer 0x0 0x7312645098ba73126450b98932284c5d398932284c85d950261ee898c5502e624c8a13174e624c8a167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842642eca813174e4c620a9 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c580_522_268_ok : valid 3 (((((base ++ [2072]) ++ [1104]) ++ [580]) ++ [522]) ++ [268]) t_c580_522_268 = true := by
  simp only [t_c580_522_268, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c580_522_265 : Tree := .layer 0x0 0xcea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842642cea813174e4c260a9 [(134, .layer 0x0 0x0 []),
(133, .layer 0x0 0x0 []),
(131, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c580_522_265_ok : valid 3 (((((base ++ [2072]) ++ [1104]) ++ [580]) ++ [522]) ++ [265]) t_c580_522_265 = true := by
  simp only [t_c580_522_265, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c580_522_262 : Tree := .layer 0x0 0xcea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca86421 [(133, .layer 0x0 0x0 []),
(131, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c580_522_262_ok : valid 3 (((((base ++ [2072]) ++ [1104]) ++ [580]) ++ [522]) ++ [262]) t_c580_522_262 = true := by
  simp only [t_c580_522_262, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c580_522_261 : Tree := .layer 0x0 0x19d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca86421 [(131, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c580_522_261_ok : valid 3 (((((base ++ [2072]) ++ [1104]) ++ [580]) ++ [522]) ++ [261]) t_c580_522_261 = true := by
  simp only [t_c580_522_261, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c580_522_259 : Tree := .layer 0x0 0x33aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca86421 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c580_522_259_ok : valid 3 (((((base ++ [2072]) ++ [1104]) ++ [580]) ++ [522]) ++ [259]) t_c580_522_259 = true := by
  simp only [t_c580_522_259, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c580_522 : Tree := .layer 0x0 0x5463120ba89743652108a8c64217512eca86421 [(322, t_c580_522_322), (321, t_c580_522_321), (296, t_c580_522_296), (292, t_c580_522_292), (290, t_c580_522_290), (289, t_c580_522_289), (276, t_c580_522_276), (274, t_c580_522_274), (273, t_c580_522_273), (268, t_c580_522_268), (265, t_c580_522_265), (262, t_c580_522_262), (261, t_c580_522_261), (259, t_c580_522_259)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c580_522_ok : valid 4 ((((base ++ [2072]) ++ [1104]) ++ [580]) ++ [522]) t_c580_522 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_c580_522_322_ok, t_c580_522_321_ok, t_c580_522_296_ok, t_c580_522_292_ok, t_c580_522_290_ok, t_c580_522_289_ok, t_c580_522_276_ok, t_c580_522_274_ok, t_c580_522_273_ok, t_c580_522_268_ok, t_c580_522_265_ok, t_c580_522_262_ok, t_c580_522_261_ok, t_c580_522_259_ok, Bool.and_self]

private def t_c580_515_322 : Tree := .layer 0x0 0x7321654098ba76210543b990b2a04c5d3b1082a1ce642ca813174ec420a877321654098ba762105438e642ca813174ec420a87065473120ba7984365210b990b2a04c5d3b1082a1d9d50c842ea5e1950c842e642ca813174ec420a8754763210ba8976543102aa3b19085d44bb2a1890551d8c842ea25d950c40aa8ec64217512eca8624154763210ba8976543102aa3b19085d44bb2a1890551d8c842ea25d950c482a8ec64217512eca86241 [(168, .layer 0x0 0xca870e4216f530ac68403654387210b7a985634210b2a1c39085bd4c2b1a010d950e1c842dea6158d0482ca870e4216f530ac68421 []),
(164, .layer 0x0 0x43990b2a04c5d3b1082a1d951e0c482e9e610d94086ca8f0624174f3086ca241 [(137, .layer 0x5876a185a3b0a688 0x0 [])]),
(162, .layer 0x0 0xf0642ca813174ec420a87321876450987ba1062534990c3b2284c3dd083129a5951e0c482e9e610d9404aca8f0624174f3086ca421 []),
(161, .layer 0x0 0xf0642ca813174ec420a87321786450987ba10623549951e0c482e9e610d9440aca8f0624174f3086ca403 [(140, .layer 0x25d43a30ce150a688 0x0 [])]),
(146, .layer 0x0 0x43990b2a04c5d3b1082a1d9521cc482e9e610d9440aca90e624174f3086ca241 []),
(145, .layer 0x0 0x3c190b2a04c5d3b1082a1d9521cc482e9e610d9404aca90e624174f3086ca043 []),
(137, .layer 0x0 0x10e642ca813174ec420a87 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c580_515_322_ok : valid 3 (((((base ++ [2072]) ++ [1104]) ++ [580]) ++ [515]) ++ [322]) t_c580_515_322 = true := by
  simp only [t_c580_515_322, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c580_515_296 : Tree := .layer 0x0 0x19d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210aa1bb1085c54bab1a108550dd8842e2a5d58d0482a86ec4217152eac68421 [(164, .layer 0x0 0x150e1d8842e1ea558d0842a870ec42170f52ac68421 []),
(162, .layer 0x0 0xc642f0a812f7504c02a87543876210b87a95634102aa1c3b1085c3d4ab1a090550e1d8842e1ea558d040aa870ec42170f52ac68241 []),
(148, .layer 0x0 0xca90e624174f3086ca421 []),
(146, .layer 0x0 0x3190bc2a04bdd41300a29d9521cc482e9e610d9440aca90e624174f3086ca241 []),
(140, .layer 0x0 0x0 []),
(138, .layer 0x0 0xc642f0a812f7504c026a9 []),
(134, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c580_515_296_ok : valid 3 (((((base ++ [2072]) ++ [1104]) ++ [580]) ++ [515]) ++ [296]) t_c580_515_296 = true := by
  simp only [t_c580_515_296, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c580_515_292 : Tree := .layer 0x0 0x19d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a19084a8ce62417512e86ca241 [(266, .layer 0x0 0xc85da15025e2e898054d2642ed0a812f1744c20a69190aa43b043cdd1298b024150c861d821eea5484d902ed0a86421752f0ca86421768543210ba9786543210bb42a19085d4bc32a1900dda150c842ea5e1950c842ed0a86421752f0ca86421 [(161, .layer 0x2dc209ac2322da688 0x8321769540978ba2610534c190aa4bb043cdd1298b025d95224c482e9e610d9440aeca912624174f3086ca403 []),
(148, .layer 0x20d68d32b012da688 0xeca930624174f3086ca403 []),
(146, .layer 0x361654043742da688 0x4190bb4aa04bc5d1300a9a5d95260c482e9e610d9440aeca930624174f3086ca241 []),
(145, .layer 0x20daea255012da688 0x20c85da55025e2e898414d2eca930624174f3086ca043 []),
(137, .layer 0x2dd041a84742da688 0x10642ed2a812f1744c20a69 [])]),
(162, .layer 0x0 0x642ed0a812f1744c02a8763214587079ba81503624aa190b4383c5d4a891b205951e0c482e9e610d9404aca8f0624174f3086ca421 []),
(148, .layer 0x0 0xca90e624174f3086ca421 []),
(146, .layer 0x0 0x190bb42a04bc5d1300aa1d9521cc482e9e610d9440aca90e624174f3086ca241 []),
(140, .layer 0x0 0x0 []),
(138, .layer 0x0 0x642ed0a812f1744c02a69 []),
(134, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c580_515_292_ok : valid 3 (((((base ++ [2072]) ++ [1104]) ++ [580]) ++ [515]) ++ [292]) t_c580_515_292 = true := by
  simp only [t_c580_515_292, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c580_515_290 : Tree := .layer 0x0 0x33aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543201b3aa19085d4bc32a190859d50c842ea5e1950c842642cea813174e4c02a873214576089ba715036249519cc482ea25d0d9404aa8ce62417512e86ca421 [(268, .layer 0x0 0xc859e15025e2e89804d52642cf0a812f1744c206a9190a2c3b043cdd0a9903241da150c842ea5e1950c842ed0a86421752f0ca86421768543210ba9786543210bb42a19085d4bc32a1900dda150c842ea5e1950c842ed0a86421752f0ca86421 [(161, .layer 0x25cc4a30ce528a688 0x8321679540978ba2610354c190a2cbb043cdd0a990325da6150c842ea5e1950c806ed30a86421752f0ca86403 []),
(148, .layer 0x6b2616e84169a688 0x1d95260c482e9e610d94806eca930624174f3086ca421 []),
(146, .layer 0x30a2696c18969a688 0x20c859e55025e2e89804d52eca930624174f3086ca205 []),
(145, .layer 0x3072c176b0129a688 0x20c859e55025e2e89840d52eca930624174f3086ca025 []),
(137, .layer 0x25cc4a30ba328a688 0x10642cf2a812f1744c206a9 [])]),
(161, .layer 0x0 0x10cea86421752f0ca86403867543210ba9786543201c33aa19085d4bc32a1900e19d50c842ea5e1950c8070cea86421752f0ca86403 []),
(148, .layer 0x0 0x19521cc482e9e610d94806ca90e624174f3086ca421 []),
(146, .layer 0x0 0x3190bc2a04bdd41300a29d9521cc482e9e610d9440aca90e624174f3086ca241 []),
(145, .layer 0x0 0x3190bc2a04bdd41308229d9521cc482e9e610d9404aca90e624174f3086ca043 []),
(140, .layer 0x0 0x0 []),
(138, .layer 0x0 0xc642f0a812f7504c026a9 []),
(137, .layer 0x0 0xc642f0a812f7504c206a9 []),
(134, .layer 0x0 0x0 []),
(133, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c580_515_290_ok : valid 3 (((((base ++ [2072]) ++ [1104]) ++ [580]) ++ [515]) ++ [290]) t_c580_515_290 = true := by
  simp only [t_c580_515_290, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c580_515_276 : Tree := .layer 0x0 0x33aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842a8ec62417512e86ca421 [(146, .layer 0x0 0x2a34398905d3c4a1b289059521cc482e9e610d9440aca90e624174f3086ca241 []),
(140, .layer 0x0 0x0 []),
(138, .layer 0x0 0x642ed0a812f1744c0286b []),
(134, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c580_515_276_ok : valid 3 (((((base ++ [2072]) ++ [1104]) ++ [580]) ++ [515]) ++ [276]) t_c580_515_276 = true := by
  simp only [t_c580_515_276, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c580_515_274 : Tree := .layer 0x0 0x67543210ba9786543210b3aa19085d4bc32a1900d9d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c806cea86421752f0ca8642167543210ba9786543210990b3aa04c5d39300a29d51d8c482ea25d0d9440aa8ec62417512e86ca241 [(145, .layer 0x0 0x433aa19085d4bc32a1900e19d50c842ea5e1950c8070cea86421752f0ca86403 []),
(140, .layer 0x0 0x0 []),
(138, .layer 0x0 0xc642f0a812f7504c026a9 []),
(137, .layer 0x0 0xc642f0a812f7504c206a9 []),
(134, .layer 0x0 0x0 []),
(133, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c580_515_274_ok : valid 3 (((((base ++ [2072]) ++ [1104]) ++ [580]) ++ [515]) ++ [274]) t_c580_515_274 = true := by
  simp only [t_c580_515_274, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c580_515_268 : Tree := .layer 0x0 0x67543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca86421 [(138, .layer 0x0 0x642ed0a812f1744c026a9 []),
(134, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c580_515_268_ok : valid 3 (((((base ++ [2072]) ++ [1104]) ++ [580]) ++ [515]) ++ [268]) t_c580_515_268 = true := by
  simp only [t_c580_515_268, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c580_515_266 : Tree := .layer 0x0 0xcea86421752f0ca8642167543210ba9786543201b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8640367543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543201b3aa19085d4bc32a190859d50c842ea5e1950c842642cea813174e4c026a9 [(137, .layer 0x0 0x10cea86421752f0ca86403 []),
(134, .layer 0x0 0x0 []),
(133, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c580_515_266_ok : valid 3 (((((base ++ [2072]) ++ [1104]) ++ [580]) ++ [515]) ++ [266]) t_c580_515_266 = true := by
  simp only [t_c580_515_266, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c580_515_262 : Tree := .layer 0x0 0x190bb2a04c3dd13082a1d9d50c842ea5e1950c806cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a1900d9d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543201b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a1900d9d50c842ea5e1950c842cea86421752f0ca86421 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c580_515_262_ok : valid 3 (((((base ++ [2072]) ++ [1104]) ++ [580]) ++ [515]) ++ [262]) t_c580_515_262 = true := by
  simp only [t_c580_515_262, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c580_515 : Tree := .layer 0x0 0x2a318905d44ba1b29084a8c64217512eca86421 [(322, t_c580_515_322), (296, t_c580_515_296), (292, t_c580_515_292), (290, t_c580_515_290), (276, t_c580_515_276), (274, t_c580_515_274), (268, t_c580_515_268), (266, t_c580_515_266), (262, t_c580_515_262)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c580_515_ok : valid 4 ((((base ++ [2072]) ++ [1104]) ++ [580]) ++ [515]) t_c580_515 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_c580_515_322_ok, t_c580_515_296_ok, t_c580_515_292_ok, t_c580_515_290_ok, t_c580_515_276_ok, t_c580_515_274_ok, t_c580_515_268_ok, t_c580_515_266_ok, t_c580_515_262_ok, Bool.and_self]

private def t_c580_322 : Tree := .layer 0x0 0xc8a64217512eca862410c8a64217512eca862411914c842ea25d950c48232299085d44bb2a189045463120ba79843652109590c842ea5e1950c842c8a64217512eca862416453210ba8976543120b2299085d44bb2a18905914c842ea25d950c482c8a64217512eca862416453210ba8976543120b2299085d44bb2a18905914c842ea25d950c482c8a64217512eca86241 [(193, .layer 0x0 0xeac86421752f0ca8640375643210ba9786543201bab219085d4bc32a1900dd590c842ea5e1950c806eac86421752f0ca8640375643210ba9786543201bab219085d4bc32a1900dd590c842ea5e1950c806eac86421752f0ca86403 []),
(168, .layer 0x0 0x1d914c842ea25d950c482a86ec4216f530ac6840354376210b7a985634210aa1bb1085bd4c2b1a010dd914c842ea25d950c482a86ec4216f530ac68421 []),
(164, .layer 0x0 0x1519cc482e9e610d94086a8ce624174f3086ca241 [(138, .layer 0x0 0x0 []),
(137, .layer 0x0 0x0 []),
(131, .layer 0x0 0x0 [])]),
(161, .layer 0x0 0x76453210ba89765431209d914c842ea25d950c482a8ce624174f3086ca403 [(140, .layer 0x0 0x0 []),
(134, .layer 0x0 0x0 [])]),
(148, .layer 0x0 0x2a3b18905d3cc21b2908551d8c482e9e610d94806a8ec624174f3086ca421 []),
(145, .layer 0x0 0x2a3b18905d3cc21b2810dd914c842ea25d950c482a8ec624174f3086ca043 []),
(140, .layer 0x0 0x0 [(131, .layer 0x0 0x0 [])]),
(137, .layer 0x0 0x0 [(134, .layer 0x0 0x0 [])]),
(134, .layer 0x0 0x0 []),
(133, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c580_322_ok : valid 4 ((((base ++ [2072]) ++ [1104]) ++ [580]) ++ [322]) t_c580_322 = true := by
  simp only [t_c580_322, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c580_296 : Tree := .layer 0x0 0x2b219085d4bc32a19085590c842ea5e1950c842ac86421752f0ca864214365210b8a975634102a1b29085c54bab1a10850d94842e2a5d58d048286ca4217152eac68421 [(164, .layer 0x0 0x3a1b29085c3d4ab1a1085d0d94842e1ea558d0842e86ca42170f52ac68421 []),
(162, .layer 0x0 0xe86ca42170f52ac6824174365210b87a95634120ba1b29085c3d4ab1a0905d0d94842e1ea558d0482e86ca42170f52ac68241 []),
(148, .layer 0x0 0x1d158c482e9e250d94842e8ac624174f1286ca421 []),
(146, .layer 0x0 0x3a2b18905d3c4a1b28905d158c482e9e250d94482e8ac624174f1286ca241 []),
(140, .layer 0x0 0xe86ca24170f5268ac421 []),
(138, .layer 0x0 0xe86ca24170f5268ac241 []),
(134, .layer 0x0 0x0 []),
(131, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c580_296_ok : valid 4 ((((base ++ [2072]) ++ [1104]) ++ [580]) ++ [296]) t_c580_296 = true := by
  simp only [t_c580_296, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c580_292 : Tree := .layer 0x0 0x2b219085d4bc32a19085590c842ea5e1950c842ac86421752f0ca864215643210ba978654321088ac62417512e86ca241 [(266, .layer 0x0 0x190a3b2843cdd1298b20410c85d9421eea5484d902cae86421752f0ca8642165743210ba9786543210b2ba19085d4bc32a1900d95d0c842ea5e1950c842cae86421752f0ca86421 [(161, .layer 0x0 0x372148650879ba2513640b990a432843cdd1298b2051d5a0c482e9e250d94482ca8f0624174f3086ca403 []),
(148, .layer 0x0 0x19521cc482e9e610d94842ca90e624174f3086ca403 []),
(146, .layer 0x0 0x422b398905d3c4a1b289061159cc482e9e250d9448308ace624174f1286ca241 []),
(145, .layer 0x0 0x19521cc482e9e610d94086ca90e624174f3086ca043 []),
(137, .layer 0x0 0x6e4290ca10f3744a26c81 []),
(134, .layer 0x0 0x0 []),
(133, .layer 0x0 0x0 []),
(131, .layer 0x0 0x0 [])]),
(259, .layer 0x0 0x8642eca10f752a420c8765743210ba9786543210b2ba19085d4bc32a1908595d0c842ea5e1950c842cae86421752f0ca86421 [(148, .layer 0x0 0xca90e624174f3086ca421 []),
(146, .layer 0x0 0x32a4398905d3cc21b289059521cc482e9e610d9440aca90e624174f3086ca241 []),
(140, .layer 0x0 0x0 []),
(138, .layer 0x0 0x6e4290ca10f3744a02c69 []),
(134, .layer 0x0 0x0 [])]),
(162, .layer 0x0 0x8642aec0f1752a240c872190abb03c5d4a891b205519cc482e9e610d9404aa8ce624174f3086ca421 [(137, .layer 0x0 0x0 [])]),
(148, .layer 0x0 0x151d8c482e9e610d94842a8ec624174f3086ca421 []),
(146, .layer 0x0 0x2a3b18905d3cc21b2890551d8c482e9e610d9440aa8ec624174f3086ca241 []),
(140, .layer 0x0 0x0 [(131, .layer 0x0 0x0 [])]),
(138, .layer 0x0 0x0 [(133, .layer 0x0 0x0 [])]),
(134, .layer 0x0 0x0 []),
(131, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c580_292_ok : valid 4 ((((base ++ [2072]) ++ [1104]) ++ [580]) ++ [292]) t_c580_292 = true := by
  simp only [t_c580_292, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c580_290 : Tree := .layer 0x0 0x2b219085d4bc32a19085590c842ea5e1950c842ac86421752f0ca864215643210ba9786543201ab219085d4bc32a19085590c842ea5e1950c8421158c482ea25d0d9404a8ac62417512e86ca421 [(268, .layer 0x0 0x21893ab043dd4990aa30454673120ba7894365210995d0c842ea5e1950c842cae86421752f0ca8642165743210ba9786543210b2ba19085d4bc32a1900d95d0c842ea5e1950c842cae86421752f0ca86421 [(161, .layer 0x0 0x43217865087ba91523064a190bc32843dd48a990325961d0c842ea5e1950c806cb0e86421752f0ca86403 []),
(146, .layer 0x0 0x21159cc482e9e250d9448308ace624174f1286ca241 []),
(145, .layer 0x0 0x15219cc482e9e250d94086a90ce624174f1286ca043 []),
(137, .layer 0x0 0x8642f0ca10f7522a460c9 []),
(134, .layer 0x0 0x0 []),
(133, .layer 0x0 0x0 []),
(131, .layer 0x0 0x0 [])]),
(265, .layer 0x0 0x4312756087ba930154629519cc482e9e250d940868ace624174f1286ca2052190bb2843dd4a881b21595d0c842ea5e1950c842cae86421752f0ca8642165743210ba9786543210b2ba19085d4bc32a1900d95d0c842ea5e1950c842cae86421752f0ca86421 [(148, .layer 0x0 0x21159cc482e9e250d9480708ace624174f1286ca403 []),
(140, .layer 0x0 0x8642f0ca10f7522a064c9 []),
(134, .layer 0x0 0x0 []),
(133, .layer 0x0 0x0 []),
(131, .layer 0x0 0x0 [])]),
(261, .layer 0x0 0x2190bb2843dd4a881321d95d0c842ea5e1950c842cae86421752f0ca8642165743210ba9786543210b2ba19085d4bc32a1900d95d0c842ea5e1950c842cae86421752f0ca86421 [(148, .layer 0x0 0x32a4398905d3cc21b290859521cc482e9e610d94806ca90e624174f3086ca421 []),
(146, .layer 0x0 0x19521cc482e9e610d9440aca90e624174f3086ca241 []),
(145, .layer 0x0 0x32a4398905d3cc21b2810d9521cc482e9e610d9404aca90e624174f3086ca043 []),
(140, .layer 0x0 0x8642f0ca10f7522a046c9 []),
(138, .layer 0x0 0x0 []),
(137, .layer 0x0 0x8642f0ca10f7522a406c9 []),
(134, .layer 0x0 0x0 []),
(131, .layer 0x0 0x0 [])]),
(161, .layer 0x0 0xeac86421752f0ca8640375643210ba9786543201bab219085d4bc32a1900dd590c842ea5e1950c806eac86421752f0ca86403 []),
(148, .layer 0x0 0x2a3b18905d3cc21b2908551d8c482e9e610d94806a8ec624174f3086ca421 []),
(146, .layer 0x0 0x2a3b18905d3cc21b2890551d8c482e9e610d9440aa8ec624174f3086ca241 []),
(145, .layer 0x0 0x2a3b18905d3cc21b2810d51d8c482e9e610d9404aa8ec624174f3086ca043 []),
(140, .layer 0x0 0x0 [(131, .layer 0x0 0x0 [])]),
(138, .layer 0x0 0x0 [(133, .layer 0x0 0x0 [])]),
(137, .layer 0x0 0x0 [(134, .layer 0x0 0x0 [])]),
(134, .layer 0x0 0x0 []),
(133, .layer 0x0 0x0 []),
(131, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c580_290_ok : valid 4 ((((base ++ [2072]) ++ [1104]) ++ [580]) ++ [290]) t_c580_290 = true := by
  simp only [t_c580_290, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c580_276 : Tree := .layer 0x0 0x32298905d44ba1b29085914c482ea25d0d94842c8a62417512e86ca4215643210ba9786543210ab219085d4bc32a19085590c842ea5e1950c842ac86421752f0ca864215643210ba9786543210ab219085d4bc32a19085914c482ea25d0d94842c8a62417512e86ca421 [(134, .layer 0x0 0x0 []),
(131, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c580_276_ok : valid 4 ((((base ++ [2072]) ++ [1104]) ++ [580]) ++ [276]) t_c580_276 = true := by
  simp only [t_c580_276, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c580_274 : Tree := .layer 0x0 0x32298905d44ba1b289046453120ba8974365120b2298905d44ba1b28905914c482ea25d0d94482c8a62417512e86ca2415643210ba9786543210ab219085d4bc32a1900d590c842ea5e1950c842ac86421752f0ca864215643210ba9786543210ab219085d4bc32a19085590c842ea5e1950c806ac86421752f0ca864215643210ba9786543210b2298905d44ba1b28905914c482ea25d0d94482c8a62417512e86ca241 [(134, .layer 0x0 0x0 []),
(133, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c580_274_ok : valid 4 ((((base ++ [2072]) ++ [1104]) ++ [580]) ++ [274]) t_c580_274 = true := by
  simp only [t_c580_274, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c580_268 : Tree := .layer 0x0 0xac86421752f0ca864215643210ba9786543210ab219085d4bc32a19085590c842ea5e1950c842ac86421752f0ca864215643210ba9786543210ab219085d4bc32a19085590c842ea5e1950c842 [(259, .layer 0x0 0xc491d9421e6e88c419168624eca10f75264208cb65743210ba9786543210b2ba19085d4bc32a1908595d0c842ea5e1950c842cae86421752f0ca8642165743210ba9786543210b2ba19085d4bc32a1908595d0c842ea5e1950c842cae86421752f0ca86421 []),
(138, .layer 0x0 0x8624aec0f175262408cb []),
(134, .layer 0x0 0x0 []),
(131, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c580_268_ok : valid 4 ((((base ++ [2072]) ++ [1104]) ++ [580]) ++ [268]) t_c580_268 = true := by
  simp only [t_c580_268, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c580_266 : Tree := .layer 0x0 0xac86421752f0ca864215643210ba9786543201ab219085d4bc32a19085590c842ea5e1950c842ac86421752f0ca864035643210ba9786543210ab219085d4bc32a19085590c842ea5e1950c842ac86421752f0ca864215643210ba9786543201ab219085d4bc32a19085590c842ea5e1950c842 [(261, .layer 0x0 0x8624eca10f75262048cb65743210ba9786543210b2ba19085d4bc32a1900d95d0c842ea5e1950c842cae86421752f0ca8642165743210ba9786543201b2ba19085d4bc32a1908595d0c842ea5e1950c842cae86421752f0ca8642165743210ba9786543210b2ba19085d4bc32a1900d95d0c842ea5e1950c842cae86421752f0ca86421 [(134, .layer 0x0 0x0 []),
(131, .layer 0x0 0x0 [])]),
(137, .layer 0x0 0xeac86421752f0ca86403 []),
(134, .layer 0x0 0x0 []),
(133, .layer 0x0 0x0 []),
(131, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c580_266_ok : valid 4 ((((base ++ [2072]) ++ [1104]) ++ [580]) ++ [266]) t_c580_266 = true := by
  simp only [t_c580_266, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c580_262 : Tree := .layer 0x0 0x1590c842ea5e1950c806ac86421752f0ca864215643210ba9786543210ab219085d4bc32a1900d590c842ea5e1950c842ac86421752f0ca864215643210ba9786543201ab219085d4bc32a19085590c842ea5e1950c842ac86421752f0ca864215643210ba9786543210ab219085d4bc32a1900d590c842ea5e1950c842ac86421752f0ca86421 [(133, .layer 0x0 0x0 []),
(131, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c580_262_ok : valid 4 ((((base ++ [2072]) ++ [1104]) ++ [580]) ++ [262]) t_c580_262 = true := by
  simp only [t_c580_262, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c580_259 : Tree := .layer 0x0 0x2b219085d4bc32a19085590c842ea5e1950c842ac86421752f0ca864215643210ba9786543210ab219085d4bc32a19085590c842ea5e1950c842ac86421752f0ca864215643210ba9786543210ab219085d4bc32a19085590c842ea5e1950c842ac86421752f0ca86421 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c580_259_ok : valid 4 ((((base ++ [2072]) ++ [1104]) ++ [580]) ++ [259]) t_c580_259 = true := by
  simp only [t_c580_259, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c580 : Tree := .layer 0x0 0x8a62417512e86ca4212299085d44bb2a19084190aa04dd43b128a184d14842e6a1d58d084268a4217350eac86421 [(530, t_c580_530), (522, t_c580_522), (515, t_c580_515), (322, t_c580_322), (296, t_c580_296), (292, t_c580_292), (290, t_c580_290), (276, t_c580_276), (274, t_c580_274), (268, t_c580_268), (266, t_c580_266), (262, t_c580_262), (259, t_c580_259)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c580_ok : valid 5 (((base ++ [2072]) ++ [1104]) ++ [580]) t_c580 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_c580_530_ok, t_c580_522_ok, t_c580_515_ok, t_c580_322_ok, t_c580_296_ok, t_c580_292_ok, t_c580_290_ok, t_c580_276_ok, t_c580_274_ok, t_c580_268_ok, t_c580_266_ok, t_c580_262_ok, t_c580_259_ok, Bool.and_self]

private def t_c552 : Tree := .layer 0x0 0x534210b9a875634210aa18905d4c3a1b290854d0842e6a1d58d08428a64217512eca86421453210ba8976543210a299085d44bb2a190854d0842e6a1d58d0842a684217350eac68421 [(262, .layer 0x0 0x1590c842ea5e1950c086ac86421752f0ca864215643210ba9786543021ab219085d4bc32a19085590c842ea5e1950c086ac86421752f0ca864215643210ba9786543210ab219085d4bc32a1810d590c842ea5e1950c842ac86421752f0ca86421 [(133, .layer 0x0 0x0 [])])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c552_ok : valid 5 (((base ++ [2072]) ++ [1104]) ++ [552]) t_c552 = true := by
  simp only [t_c552, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c548 : Tree := .layer 0x0 0x2298905d44ba1b2890514c482ea25d0d94842453210ba8976543210a299085d44bb2a1908514c842ea25d950c4828a64217512eca86421453210ba897654321088a62417530e86ca241 [(522, .layer 0x0 0x6453120ba98743651208c8a62417530e86ca2416453120ba9874365120b2298905d4c3a1b28905914c482ea61d0d94482c8a62417530e86ca241190b2a04c5d3a909b205518c842ea25d950c842a8c64217512eca864215463210ba8976543021aa319085d44bb2a18905518c842ea25d950c842a8c64217512eca86421 [(289, .layer 0x0 0x33a298905d4bc21b289059d14c482ea5e10d94482ce8a6241752f086ca24167453120ba9784365120b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca864213621754098ba72513640aa3b19085d44bb2a1810d51d8c842ea25d950c04aa8ec64217512eca86043 [(137, .layer 0x0 0x10ce8a6241752f086ca241 []),
(134, .layer 0x0 0x0 []),
(133, .layer 0x0 0x0 []),
(131, .layer 0x0 0x0 [])]),
(262, .layer 0x0 0x3b2298905d4c3a1b28905cc85950262e9c944d902cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca86421 []),
(261, .layer 0x0 0x19d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca86421 [(131, .layer 0x0 0x0 [])])]),
(515, .layer 0x0 0x5463120ba8974365120aa318905d44ba1b29084c85950262e9d484190ea8c64217512eca864215463210ba8976543210aa319085d44bb2a18905518c842ea25d950c842a8c64217512eca86421 [(268, .layer 0x0 0xd885d5025ee2894418d267543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca86421 [(138, .layer 0x0 0xa8d0e624174f1286ca241 [])]),
(266, .layer 0x0 0x1b10baa04bdc5128831a4cea86421752f0ca8642167543210ba9786543201b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8640367543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8640367543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c8426c42ea813174e4a02c69 [(137, .layer 0x0 0x10cea86421752f0ca86403 []),
(133, .layer 0x0 0x0 [])]),
(262, .layer 0x0 0x3990b2a04c5d39288321d9d50c842ea5e1950c806cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a1900d9d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543201b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543201b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca86421 [])]),
(290, .layer 0x0 0xc8a64217512eca862410c8a64217512eca862412a318905d3cc21b2810d914c842ea25d950c482a8c624174f3086ca4212b219085d4bc32a19085590c842ea5e1950c842ac86421752f0ca864035643210ba9786543210ab219085d4bc32a19085590c842ea5e1950c842c8a64217512eca862416453210ba8976543120b2299085d44bb2a18905914c842ea25d950c482c8a64217512eca86241 [(161, .layer 0x0 0xeac86421752f0ca8640375643210ba9786543201bab219085d4bc32a1900dd590c842ea5e1950c806eac86421752f0ca86403 []),
(140, .layer 0x0 0xa8ec624174f3086ca421 []),
(137, .layer 0x0 0xa8ec624174f3086ca043 []),
(134, .layer 0x0 0x0 []),
(133, .layer 0x0 0x0 [])]),
(268, .layer 0x0 0x1914c482ea25d0d94842ac86421752f0ca864215643210ba9786543210ab219085d4bc32a19085590c842ea5e1950c842ac86421752f0ca864215643210ba9786543210ab219085d4bc32a19085590c842ea5e1950c842c8a62417512e86ca421 [(134, .layer 0x0 0x0 []),
(131, .layer 0x0 0x0 [])]),
(266, .layer 0x0 0xc8a62417512e86ca2411914c482ea25d0d94482ac86421752f0ca864215643210ba9786543201ab219085d4bc32a19085590c842ea5e1950c842ac86421752f0ca864035643210ba9786543210ab219085d4bc32a19085590c842ea5e1950c842ac86421752f0ca864035643210ba9786543210ab219085d4bc32a19085590c842ea5e1950c842c8a62417512e86ca241 [(134, .layer 0x0 0x0 []),
(133, .layer 0x0 0x0 [])]),
(262, .layer 0x0 0x1590c842ea5e1950c806ac86421752f0ca864215643210ba9786543210ab219085d4bc32a1900d590c842ea5e1950c842ac86421752f0ca864215643210ba9786543201ab219085d4bc32a19085590c842ea5e1950c842ac86421752f0ca864215643210ba9786543201ab219085d4bc32a19085590c842ea5e1950c842ac86421752f0ca86421 [(133, .layer 0x0 0x0 []),
(131, .layer 0x0 0x0 [])]),
(259, .layer 0x0 0x2b219085d4bc32a19085590c842ea5e1950c842ac86421752f0ca864215643210ba9786543210ab219085d4bc32a19085590c842ea5e1950c842ac86421752f0ca864215643210ba9786543210ab219085d4bc32a19085590c842ea5e1950c842ac86421752f0ca86421 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c548_ok : valid 5 (((base ++ [2072]) ++ [1104]) ++ [548]) t_c548 = true := by
  simp only [t_c548, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c518 : Tree := .layer 0x0 0x2299085d44bb2a1810d14c842ea25d950c8428a64217512eca86043453210ba8976543210a299085d44bb2a1810d14c842ea25d950c8428a64217512eca86421453210ba8976543210a299085d44bb2a1810d14c842ea25d950c8428a64217512eca86421 [(261, .layer 0x0 0x2b219085d4bc32a19085590c842ea5e1950c482ac86421752f0ca864215643210ba9786543210ab219085d4bc32a18905590c842ea5e1950c842ac86421752f0ca864215643210ba9786543120ab219085d4bc32a19085590c842ea5e1950c842ac86421752f0ca864215643210ba9786543210ab219085d4bc32a18905590c842ea5e1950c842ac86421752f0ca86421 [(131, .layer 0x0 0x0 [])])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c518_ok : valid 5 (((base ++ [2072]) ++ [1104]) ++ [518]) t_c518 = true := by
  simp only [t_c518, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel



set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem top_frontier : frontier base 0x0 = some (0, [2072, 1104, 1048]) :=
  by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem frontier_1104 :
    frontier ((base ++ [2072]) ++ [1104]) 0x218905d4c3a1b290850c482ea61d0d94842218905d4c3a1b29084218905d4c3a1b29084 = some (0, [1064, 1060, 1030, 584, 580, 552, 548, 518]) :=
  by decide +kernel

private theorem all_c (c : Nat) (hc : c ∈ [1064, 1060, 1030, 584, 580, 552, 548, 518]) (hne : c ≠ 1060) :
    ∃ t, valid 5 (((base ++ [2072]) ++ [1104]) ++ [c]) t = true := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, t_c1064_ok⟩
  · omega
  · exact ⟨_, t_c1030_ok⟩
  · exact ⟨_, t_c584_ok⟩
  · exact ⟨_, t_c580_ok⟩
  · exact ⟨_, t_c552_ok⟩
  · exact ⟨_, t_c548_ok⟩
  · exact ⟨_, t_c518_ok⟩

private theorem finish : OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H3 := by
  intro tail hs hm ⟨⟨hout, _⟩, hb1104, hcne⟩
  have hlo := Shape.lo hs
  have hhi := Shape.hi hs
  have hpop := branch_triples hs hm
  have hin := inside_ge hout
  simp only [List.cons_append, List.nil_append, List.length_cons] at hlo hhi
  rcases tail with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩ <;> try simp at hlo
  have hb : b = 1104 := hb1104
  have hc' : c ≠ 1060 := hcne
  subst b
  have ht : ∀ x ∈ a :: 1104 :: c :: cs, 128 ≤ x ∧ x < 2144 ∧ pop x = 3 := fun x hx =>
    ⟨hin x hx, triple_lt (pre := [3968]) hs hm (by decide) (hpop x hx) hx, hpop x hx⟩
  have haq : a ∈ candidates base :=
    candidate_mem hs hm rfl (List.Subset.refl _) (ht a (by simp)) (by decide)
  have har := frontier_mem haq hm top_frontier
  have hab : 1104 < a := triple_lt (pre := [3968, 2144]) hs hm (hpop a (by simp)) (hpop 1104 (by simp)) (by simp)
  have ha : a = 2072 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at har
    rcases har with rfl | rfl | rfl <;> omega
  subst a
  have eqp : [3968, 2144] ++ 2072 :: 1104 :: c :: cs =
      ((base ++ [2072]) ++ [1104]) ++ c :: cs := rfl
  have hs1 : Shape (((base ++ [2072]) ++ [1104]) ++ c :: cs) := eqp ▸ hs
  have hm1 : Maximal (((base ++ [2072]) ++ [1104]) ++ c :: cs) := eqp ▸ hm
  have hcq : c ∈ candidates ((base ++ [2072]) ++ [1104]) :=
    candidate_mem hs1 hm1 rfl (by intro x hx; simp [base] at hx ⊢; tauto)
      (ht c (by simp)) (by decide)
  have hcr := frontier_mem hcq hm1 frontier_1104
  obtain ⟨t, hv⟩ := all_c c hcr hc'
  have eq2 : ((base ++ [2072]) ++ [1104]) ++ c :: cs =
      (((base ++ [2072]) ++ [1104]) ++ [c]) ++ cs := by simp
  have hs2 : Shape ((((base ++ [2072]) ++ [1104]) ++ [c]) ++ cs) := eq2 ▸ hs1
  have hm2 : Maximal ((((base ++ [2072]) ++ [1104]) ++ [c]) ++ cs) := eq2 ▸ hm1
  have hcert := valid_sound hs2 hm2 rfl
    (by intro x hx; simp [base] at hx ⊢; tauto)
    (fun x hx => ht x (by simp [hx]))
    (by simpa using (ht c (by simp)).2.2) (by simp at hhi; omega) hv
  change PaintCertificate ([3968, 2144] ++ 2072 :: 1104 :: c :: cs).tail
  rw [eqp, eq2]
  exact hcert

end E19InsideH1_3

open E19InsideH1_3

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H3 := finish
