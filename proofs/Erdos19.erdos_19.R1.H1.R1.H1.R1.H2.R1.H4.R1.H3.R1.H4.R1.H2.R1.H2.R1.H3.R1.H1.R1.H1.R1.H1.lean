import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1

/-! Finite coverage for normalized prefixes with no outside triples.
A rejected child carries an explicit point order and block order that
increase the prefix. An eligible child carries an explicit coloring. -/

namespace E19InsideH1_1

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

private def t_d584_546_324_296 : Tree := .layer 0x0 0x32a1cbc1085c54bab1a1085950e5e0842e2a5d58d0806ca872f04217152eac68421 [(194, .endScan 0x6a0622c2f56948d10d40c45999ad291a20d40c4539cad291a20c40cc53a3b5291a20),
(193, .endScan 0xc28b84399ad291a214612ac0b35ad23442818dd017ab4a46886a05c262cd6948d101867740c9b5291a2036a08c6395a52b4430a2e221ceb4a4688),
(176, .endScan 0x1b1168c5cad291a203622d18c75a52344030d4e12b35a523440),
(161, .endScan 0x1a8a3087335a5234430a2ed0166b4a46880b711a02f56948d10176a062e1ad291a2028b8e21cd5a5234405d8d03172b4a4688),
(148, .endScan 0xd8d02e2e56948d10c01bb50e1ad291a20),
(146, .endScan 0x51b0b463196948d10c2e045999ad291a20),
(145, .endScan 0x6145d41ccc6948d10c28bb50598d291a2180a76a1ca5a5234430a2e341ce34a4688),
(140, .endScan 0xd4e1ac05d6948d10),
(138, .endScan 0x6145da91196948d10),
(137, .endScan 0x146c4519ca5a5234428d88b4670b4a4688),
(134, .endScan 0x0),
(133, .endScan 0x28d88b4631b4a4688),
(131, .endScan 0x28d88b462e34a4688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_546_324_296_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [546]) ++ [324]) ++ [296]) t_d584_546_324_296 = true := by
  simp only [t_d584_546_324_296, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_546_324_289 : Tree := .layer 0x810482075228784d4b4a4688 0x1948661cd02a2e5c95900c6d0b2e428615712ec8a4621 [(194, .endScan 0x5c19186b0d6948d10b880f0d61ad291a2035cc097135a5234430ac622e86b4a46885c03c31b0d6948d1087a94365210b9a786534120c3d4a1b29085cd3c329a09075203c26a6b4a4688),
(193, .endScan 0x6a18b88d0d6948d10b851991a1ad291a21701ab83135a5234435a03c3186b4a46880d447b108d6ac8d10d00b8839bb1295a21831a923495a52b44303457a606b4a4688),
(176, .endScan 0x70cee941ad291a218505ed0535a5234400d73d0d06b4a46880d41cf414d6948d10035cf4a41ad291a203519e94135a5234406a0e7a116b4a4688),
(168, .endScan 0x75cc6829ad291a202ec58b8435a5234405c33d08a6b4a46880cc5c70b0d6948d101760ee221ad291a2036a1dc4435a5234405d8b17032b4a4688),
(148, .endScan 0x6168cf52216948d10a30cee80d2d291a2146c2dc4465a5234428d8577110b4a4688),
(146, .endScan 0xda82ec18d6948d10d4819e161ad291a21a8a30b8c65a52344350e8c2e30b4a4688),
(145, .endScan 0x5d850c1b8c6948d10bb0a18a718d291a2035b9817131a5234435228786a634a4688),
(140, .endScan 0x170a461a98da5234406b73025c4b4a4688),
(138, .endScan 0x170a0eb842da5234406aee00dd0b4a4688),
(137, .endScan 0x2dd88b8465a5234406ac1bae10b4a4688),
(134, .endScan 0x30ae8c0dd0b4a4688),
(133, .endScan 0x2e1417ae10b4a4688),
(131, .endScan 0x35228784d4b4a4688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_546_324_289_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [546]) ++ [324]) ++ [289]) t_d584_546_324_289 = true := by
  simp only [t_d584_546_324_289, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_546_324_274 : Tree := .layer 0x0 0x12cb0e428615712ec8a46219658721430ab897645231089658721430ab8976452310cb2c390a1855c4bb229188412cb0e428615712ec8a4621 [(194, .endScan 0x2a5961c850c2ae25d9148c4346780d2b34a52344152cb0e428615712ec8a4621a9658721430ab8976452310c3d4a1b29085cd3c329a09061ea50d94842e69e194d04830f5286ca421734f0ca68241),
(193, .endScan 0xa9658721430ab8976452310dc28c3328d89c8d101a8b96621a5391a2152cb0e428615712ec8a4621c28c4439bb5291a21b015b06694a52b4405b8338872e4a4688),
(176, .endScan 0x30785a21ce94a468854b2c390a1855c4bb2291886a5961c850c2ae25d9148c43850f611d34a523440),
(168, .endScan 0x51b0b462e32948d10c283b581975291a20c28c6839c75291a20),
(161, .endScan 0x1b5a04673a5291a2035170c5c74a523443015e1719594a46884d32c390a1855c4bb229188750e8c2e3194a4688),
(140, .endScan 0x6628c2cc5d2948d10),
(138, .endScan 0x602dc1dd0b2948d10),
(137, .endScan 0x4d32c390a1855c4bb22918870aee02ccc94a4688),
(131, .endScan 0x33168c2cc594a4688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_546_324_274_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [546]) ++ [324]) ++ [274]) t_d584_546_324_274 = true := by
  simp only [t_d584_546_324_274, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_546_324_273 : Tree := .layer 0x810482075228783d4c4a4688 0x12cb0e428615712ec8a46039658721430ab897645230189658721430ab8976452301cb2c390a1855c4bb229180c4b2c390a1855c4bb229180d2cb0e428615712ec8a4603 [(194, .endScan 0x776206acd8948d10ac6c08d59b1291a210f5286ca421734f0ca68241c28cc5789b1291a210f5286ca421734f0ca6824187a94365210b9a786534120c3d4a1b29085cd3c329a09075203c1ea6c4a4688),
(176, .endScan 0x630d4dc1ca5291a2152cb0e428615712ec8a4603a9658721430ab8976452301ec282f0b1d2948d10035cc6761a5291a20c0d4dc1cd4a5234418c353707294a4688),
(168, .endScan 0x146c45a0b8f25234430a29da865c4a4688617514670b2948d10c28c6839d71291a2036340a5caf25234430a2e341cdc4a4688),
(161, .endScan 0x615d185d0b2948d101abb80ba165291a2035b981742ca52344350e8c3185d4a46884d32c390a1855c4bb229180f5228786a5c4a4688),
(140, .endScan 0x35b980ee84a5234406b7301dc4c4a4688),
(138, .endScan 0x1dd701ac64a5234403bae0352cc4a4688),
(137, .endScan 0x15e14619c34a5234430169cc3d0d4a4688),
(131, .endScan 0x35228783d4c4a4688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_546_324_273_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [546]) ++ [324]) ++ [273]) t_d584_546_324_273 = true := by
  simp only [t_d584_546_324_273, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_546_324_266 : Tree := .layer 0x0 0x0 [(194, .endScan 0xeec06959a5291a210f5286ca421734f0ca6824187a94365210b9a786534120e740c2e70d2948d1043d4a1b29085cd3c329a09061ea50d94842e69e194d04830f5286ca421734f0ca68241),
(193, .endScan 0x16e1b10e1ad291a2035132c1935ab234435185701c6b4a46886145ce604d6948d10c28a4439bb9291a218819b07496a52b4405b8638872b4a4688),
(176, .endScan 0x6141d462e56948d10c283b3829ad291a2007616bc21ad291a20),
(168, .endScan 0xc28bb521c65291a2185176b032ca52344185176a1c2ca523440),
(161, .endScan 0x6a2e05e8e94a468861686253b32948d101aba01ba665291a2146b8095939a5234406aee00dd194a4688),
(148, .endScan 0x5d701a970b4a468851b0b7409929c8d10),
(146, .endScan 0x775034ace2948d10a06ac6363c5291a20),
(145, .endScan 0xa06b8676325291a2035b8077464a5234403bae0352e14a4688),
(140, .endScan 0xd6e019ba32948d10),
(137, .endScan 0x3517067474a5234406a2e629d194a4688),
(134, .endScan 0x0),
(133, .endScan 0x3bae034ac94a4688),
(131, .endScan 0x3bae034a594a4688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_546_324_266_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [546]) ++ [324]) ++ [266]) t_d584_546_324_266 = true := by
  simp only [t_d584_546_324_266, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_546_324_265 : Tree := .layer 0x21048206e228783d614a4688 0x0 [(194, .endScan 0x2e0731ac35a5234421ea50d94842e69e194d0483462331ac35a5234421ea50d94842e69e194d04830f5286ca421734f0ca6824187a94365210b9a786534120c3d4a1b29085cd3c329a0906e203c1eb294a4688),
(193, .endScan 0x36a2b70634a5234428386b838e94a468832a190d4c3843dd4b101aa0f0b856e0c694a46880d4479e08d2ac8d10170d4e81ba5291a21881ab63494a52b4405cc5c740a94e4688),
(176, .endScan 0x18505ea3394a5234400d8d77406b4a468860ee019d0da948d10c28ce83a1ad291a2185c1e12935a5234430a0bd467294a4688),
(168, .endScan 0xd40376a1c65291a21461a9c23aca5234430a2ea266594a46886145c68ce32948d10a36168ce165291a2180376a1caca5234428d88b467194a4688),
(161, .endScan 0x1857460742ea5234406aee00e85d4a46886029cc5d2b2948d10b83a30d6165291a2170a1e1ac2ca523442e228786b194a4688),
(148, .endScan 0x175cc0d5c25291a202eb80d5c64a5234430b43c2c64e4a4688),
(146, .endScan 0xf5b80d6325291a2146b80d2b64a5234430aee02ccc94a4688),
(145, .endScan 0x5635c06acc2948d10c2ea18a718d291a2170a460ec78a5234430169cc3d294a4688),
(140, .endScan 0x170a460f58ca523442e148c1eb194a4688),
(138, .endScan 0x140d7318ca5a5234406a2e629d0b4a4688),
(134, .endScan 0x2b1ae034ac94a4688),
(133, .endScan 0x2e228783d294a4688),
(131, .endScan 0x2e228783d614a4688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_546_324_265_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [546]) ++ [324]) ++ [265]) t_d584_546_324_265 = true := by
  simp only [t_d584_546_324_265, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_546_324_259 : Tree := .layer 0x8104820752287839a94a4688 0x0 [(194, .endScan 0x1950c86a61c21eea5884150f0f5286ca421734f0ca6824187a94365210b9a786534120c3d4a1b29085cd3c329a09061ea50d94842e69e194d04830f5286ca421734f0ca6824187a94365210b9a786534120c3d4a1b29085cd3c329a09075203c1cd694a4688),
(193, .endScan 0xca8643530e10f752c402a87ac61ae809ad291a203512e59834a7234405cc6ba026b4a4688614579cc0d2948d10c28b88873ad291a21881ab60e96252b4405b866710ec4a4688),
(176, .endScan 0x183a46c2535a5234418c35b8866c4a46880ce9c3314d8948d10c28ce82f1b1291a2180cee12b34a5234430a0bd462ec4a4688),
(168, .endScan 0x18514ed602da5234430ba8a0e65c4a46886145c683a36948d10a36168c5971291a2036340b8bae25234428d88b462dc4a4688),
(161, .endScan 0x18574606e2e25234406aee00dc5c4a46880d6e604b8b2948d101a9ac097665291a2170a1e18d2e25234435228784d594a4688),
(148, .endScan 0xa30d5dd0325291a2146b80d2b64a5234430b43c2ccc94a4688),
(146, .endScan 0x519dc068696948d10a33b80d0d2d291a2198a30b31a5a5234433168c2cc4b4a4688),
(145, .endScan 0x5635c0634c6948d100eeb80d498d291a2035b980ee30a5234435228783d614a4688),
(140, .endScan 0x6b7301cb894a4688),
(138, .endScan 0x19d14614e6625234403bae034a4b4a4688),
(137, .endScan 0x15e14618b3625234406a6e6039a94a4688),
(134, .endScan 0x2b1ae03434b4a4688),
(133, .endScan 0x352287839a94a4688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_546_324_259_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [546]) ++ [324]) ++ [259]) t_d584_546_324_259 = true := by
  simp only [t_d584_546_324_259, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_546_324_194 : Tree := .layer 0x0 0x9784365210b9a786534120cbc21b29085cd3c329a09065e10d94842e69e194d04832f086ca421734f0ca682419784365210b9a786534120cbc21b29085cd3c329a09065e10d94842e69e194d04832f086ca421734f0ca68241 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_546_324_194_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [546]) ++ [324]) ++ [194]) t_d584_546_324_194 = true := by
  simp only [t_d584_546_324_194, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_546_324_193 : Tree := .layer 0x5b866710e54a4688 0x0 [(176, .endScan 0xeca875124216f530ac8604376543a89210b7a985643012bb2a1d449085bd4c2b21810f10356c1d254a5688),
(168, .endScan 0xeca875124216f530ac6804376543a89210b7a985634012bb2a1d449085bd4c2b1a010f0a2e221cdd4a4688),
(148, .endScan 0x3b290d44a1853dcc2312818f0a2bce604d4a4688),
(146, .endScan 0x3b2a10d1cc03d5cc3020992f0ac5c8630d4e4688),
(140, .endScan 0x6a25cb304d4e4688),
(138, .endScan 0x6d456e038d4a4688),
(134, .endScan 0x30b84a8b18d4e4688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_546_324_193_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [546]) ++ [324]) ++ [193]) t_d584_546_324_193 = true := by
  simp only [t_d584_546_324_193, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_546_324_176 : Tree := .layer 0x0 0x0 [(140, .endScan 0xeca947302416f53086ac421),
(138, .endScan 0xeca947302416f53086ac241),
(137, .endScan 0x3b2a51cc0905bd4c21ab010c674e198b0d4a4688),
(134, .endScan 0x0),
(133, .endScan 0x30748d84acd4a4688),
(131, .endScan 0x30a0bd462e54a4688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_546_324_176_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [546]) ++ [324]) ++ [176]) t_d584_546_324_176 = true := by
  simp only [t_d584_546_324_176, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_546_324_168 : Tree := .layer 0x0 0x0 [(148, .endScan 0xec874b302416f35068ac421),
(146, .endScan 0xec874b302416f35068ac241),
(145, .endScan 0x3b21d2cc0905bcd41a2b010f0a2e341ce34a4688),
(134, .endScan 0x0),
(133, .endScan 0x30a29dac0cb4a4688),
(131, .endScan 0x28d88b462e34a4688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_546_324_168_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [546]) ++ [324]) ++ [168]) t_d584_546_324_168 = true := by
  simp only [t_d584_546_324_168, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_546_324_161 : Tree := .layer 0x35228784d4b4a4688 0x0 [(148, .endScan 0x3290d3c49a053c5c92a3018ee143c31b0b4a4688),
(146, .endScan 0x3aa190d34c03cdd4280a193750e8c2e30b4a4688),
(140, .endScan 0x6b73025c4b4a4688),
(138, .endScan 0x6aee00dd0b4a4688),
(134, .endScan 0x30ae8c0dd0b4a4688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_546_324_161_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [546]) ++ [324]) ++ [161]) t_d584_546_324_161 = true := by
  simp only [t_d584_546_324_161, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_546_324_148 : Tree := .layer 0x0 0x0 [(138, .endScan 0x0),
(137, .endScan 0x28c357740594a4688),
(131, .endScan 0x5d730352e14a4688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_546_324_148_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [546]) ++ [324]) ++ [148]) t_d584_546_324_148 = true := by
  simp only [t_d584_546_324_148, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_546_324_146 : Tree := .layer 0x0 0x0 [(140, .endScan 0x0),
(137, .endScan 0x5c2e6353194a4688),
(133, .endScan 0x3d6e0353194a4688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_546_324_146_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [546]) ++ [324]) ++ [146]) t_d584_546_324_146 = true := by
  simp only [t_d584_546_324_146, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_546_324_145 : Tree := .layer 0x35228783d4c4a4688 0x0 [(140, .endScan 0x6b7301dc4c4a4688),
(138, .endScan 0x3bae0352cc4a4688),
(134, .endScan 0x2b1ae031acc4a4688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_546_324_145_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [546]) ++ [324]) ++ [145]) t_d584_546_324_145 = true := by
  simp only [t_d584_546_324_145, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_546_324_140 : Tree := .layer 0x0 0x0 [(131, .endScan 0x2e148c1ea634a4688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_546_324_140_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [546]) ++ [324]) ++ [140]) t_d584_546_324_140 = true := by
  simp only [t_d584_546_324_140, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_546_324_138 : Tree := .layer 0x0 0x0 [(133, .endScan 0x3bae031b194a4688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_546_324_138_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [546]) ++ [324]) ++ [138]) t_d584_546_324_138 = true := by
  simp only [t_d584_546_324_138, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_546_324_137 : Tree := .layer 0x2e228783d614a4688 0x0 [(134, .endScan 0x2bc28c3170d4a4688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_546_324_137_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [546]) ++ [324]) ++ [137]) t_d584_546_324_137 = true := by
  simp only [t_d584_546_324_137, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_546_324_134 : Tree := .layer 0x0 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_546_324_134_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [546]) ++ [324]) ++ [134]) t_d584_546_324_134 = true := by
  simp only [t_d584_546_324_134, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_546_324_133 : Tree := .layer 0x2e0e9183d614a4688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_546_324_133_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [546]) ++ [324]) ++ [133]) t_d584_546_324_133 = true := by
  simp only [t_d584_546_324_133, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_546_324_131 : Tree := .layer 0x352287839a94a4688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_546_324_131_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [546]) ++ [324]) ++ [131]) t_d584_546_324_131 = true := by
  simp only [t_d584_546_324_131, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_546_324 : Tree := .layer 0x0 0xcb0e428615712ec8a4621 [(296, t_d584_546_324_296), (289, t_d584_546_324_289), (274, t_d584_546_324_274), (273, t_d584_546_324_273), (266, t_d584_546_324_266), (265, t_d584_546_324_265), (259, t_d584_546_324_259), (194, t_d584_546_324_194), (193, t_d584_546_324_193), (176, t_d584_546_324_176), (168, t_d584_546_324_168), (161, t_d584_546_324_161), (148, t_d584_546_324_148), (146, t_d584_546_324_146), (145, t_d584_546_324_145), (140, t_d584_546_324_140), (138, t_d584_546_324_138), (137, t_d584_546_324_137), (134, t_d584_546_324_134), (133, t_d584_546_324_133), (131, t_d584_546_324_131)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_546_324_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [546]) ++ [324]) t_d584_546_324 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_d584_546_324_296_ok, t_d584_546_324_289_ok, t_d584_546_324_274_ok, t_d584_546_324_273_ok, t_d584_546_324_266_ok, t_d584_546_324_265_ok, t_d584_546_324_259_ok, t_d584_546_324_194_ok, t_d584_546_324_193_ok, t_d584_546_324_176_ok, t_d584_546_324_168_ok, t_d584_546_324_161_ok, t_d584_546_324_148_ok, t_d584_546_324_146_ok, t_d584_546_324_145_ok, t_d584_546_324_140_ok, t_d584_546_324_138_ok, t_d584_546_324_137_ok, t_d584_546_324_134_ok, t_d584_546_324_133_ok, t_d584_546_324_131_ok, Bool.and_self]

private def t_d584_546_321_304 : Tree := .layer 0x41054206d1b50462e44e2688 0x10f2ca86421752f0ca864218796543210ba9786543210b2a1cbc1085c54bab21810d950e5e0842e2a5d590c04aca872f04217152eac86043 [(168, .endScan 0x1da8833a6c4e268851b504631d89c4d1019ea01d61b1389a20ca253486f0114f728ac046319e145c61b1389a2180c68b9c3627134428da823172c4e2688),
(161, .endScan 0x2e78538436271344051b599906c4e26880d68d3304d89c4d105634a9217808b7a95460312b29a5490bc045bd4aa30190c51b1b3162c4e2688),
(148, .endScan 0xd6e228ce189c4d10c2ea2518b31389a21a8c20af1a627134430ba8943c4c4e2688),
(146, .endScan 0xb8ea28d1989c4d10c35a2507331389a202ed4518c6627134405cf514630c4e2688),
(145, .endScan 0x1aea6e62189c4d10c2bc0d1a531389a2185c29a346627134428cf5046b0c4e2688),
(140, .endScan 0x146c45173862713442e02e833a4c4e2688),
(138, .endScan 0x1710351746627134428bb083334c4e2688),
(137, .endScan 0x168d8819d862713442d1b504670c4e2688),
(134, .endScan 0x2d1b503170c4e2688),
(133, .endScan 0x2d1b504631c4e2688),
(131, .endScan 0x2d1b50462e44e2688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_546_321_304_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [546]) ++ [321]) ++ [304]) t_d584_546_321_304 = true := by
  simp only [t_d584_546_321_304, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_546_321_276 : Tree := .layer 0x410542075a05d207894e2688 0x43cb2a19085d4bc32a190861e5950c842ea5e1950c842ca432f08615172e8c4a063 [(176, .endScan 0xc2ea250f185389a2035b88a3470a7134428d81d439614e26886175128c5c29c4d101adc28ce185389a2186a250f1b0a7134430ba8943c614e2688),
(168, .endScan 0x1701ab1352ca5234428d856319594a46885c0638572b2948d10b80d58d4c65291a2185a351998ca523442e035626a594a4688),
(161, .endScan 0x26a06a1e3294e26886170b0578c29c4d101a8d6518b85389a21ad0340f1b0a7134435a05d03c614e2688),
(146, .endScan 0x6170320b9d29c4d10d681a418ba5389a21851a417174a7134435a06903c694e2688),
(145, .endScan 0x105c35cc194a7134430b85958c614e2688328954a1bc0453dca130298f5a05d03c614e2688),
(140, .endScan 0x351acb062ca7134406a35960c594e2688),
(138, .endScan 0x185c2c82e64a7134430b859631894e2688),
(137, .endScan 0x1ad02e8318ca7134435a05d20c594e2688),
(134, .endScan 0x35a05d03c614e2688),
(133, .endScan 0x30b85320b994e2688),
(131, .endScan 0x35a05d207894e2688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_546_321_276_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [546]) ++ [321]) ++ [276]) t_d584_546_321_276 = true := by
  simp only [t_d584_546_321_276, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_546_321_274 : Tree := .layer 0x8108820b0a30a652f44e2688 0x43cb2a19085d4bc32a190861e5950c842ea5e1950c842ca843270e11572ec08264b [(176, .endScan 0xa2ec2605d85389a202e7a8a3430a7134428cf01719614e26880b9ea2833429c4d10d431ae06585389a202ed4518c70a7134405cf51463214e2688),
(168, .endScan 0x146b83131aca5234435185760c594a468851ae00e74b8948d10a35c18c6c65291a2185a351992e25234428d706263594a4688),
(161, .endScan 0x35a18c46a644e26886b4818674c89c4d101ae16563185389a21ad0340f132a7134435a40d03c654e2688),
(148, .endScan 0x617032c631a9c4d10d681a418b35389a2175030ce1a627134435a06903c4d4e2688),
(145, .endScan 0xd7316118d89c4d10d68c2067195389a2035c2cac630a7134406b98a6898c4e2688),
(140, .endScan 0x2dc34d03a4a7134406b859631894e2688),
(138, .endScan 0x1ad18484666a7134430a7096318d4e2688),
(137, .endScan 0x175c050662e2713442eb80a6078c4e2688),
(134, .endScan 0x30a30b2978c4e2688),
(133, .endScan 0x2eb80a6039c4e2688),
(131, .endScan 0x30a30a652f44e2688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_546_321_274_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [546]) ++ [321]) ++ [274]) t_d584_546_321_274 = true := by
  simp only [t_d584_546_321_274, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_546_321_262 : Tree := .layer 0x8108820a0a30d752e14e2688 0x130e86ca4217350eca682414c3a1b29085cd43b29a090661d0d94842e6a1d94d048330e86ca4217350eca6824109874365210b9a876534120a1e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(176, .endScan 0x35235a33322713442d1b50318e14e26885a36a0670c29c4d10146d6e64191389a2170170ce9322713442d1b50317214e2688),
(161, .endScan 0x2a61d0d94842e6a1d94d0483530e86ca4217350eca682411ae629134a5389a203563523494a7134426a18d48d294e2688),
(148, .endScan 0x4158bb1a2629c4d10a2e1ae0e185389a2145c362c4b0a7134428b86b8b1214e2688),
(146, .endScan 0x5d7016039c29c4d10bae02c0f185389a2035c2ca4670a7134430a30b297a14e2688),
(145, .endScan 0x9a874365210b9a876534120cd43a1b29085cd43b29a09066a18d68d094e2688),
(133, .endScan 0x28b30d703194e2688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_546_321_262_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [546]) ++ [321]) ++ [262]) t_d584_546_321_262 = true := by
  simp only [t_d584_546_321_262, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_546_321_176 : Tree := .layer 0x2d1b50462e44e2688 0x0 [(140, .endScan 0x3b2a51cc0905bd4c21ab1086e02e833a4c4e2688),
(138, .endScan 0x3b2a51cc0905bd4c21ab09068bb083334c4e2688),
(137, .endScan 0x3b2a51cc0905bd4c21ab010ed1b504670c4e2688),
(134, .endScan 0x28cf500eb0c4e2688),
(133, .endScan 0x2d1b504631c4e2688),
(131, .endScan 0x3037512878c4e2688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_546_321_176_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [546]) ++ [321]) ++ [176]) t_d584_546_321_176 = true := by
  simp only [t_d584_546_321_176, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_546_321_161 : Tree := .layer 0x2ea40d6078c4e2688 0x9874365210b9a876534120cc3a1b29085cd43b29a0904 [(148, .endScan 0x3b290d449a053dcc12a3018f5a05d03c4c4e2688),
(146, .endScan 0x3aa190d34c03cdd4280a1936eb80b0338c4e2688),
(134, .endScan 0x35a18988d4c4e2688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_546_321_161_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [546]) ++ [321]) ++ [161]) t_d584_546_321_161 = true := by
  simp only [t_d584_546_321_161, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_546_321_148 : Tree := .layer 0x35a05d207894e2688 0x0 [(138, .endScan 0x28b869a30694e2688),
(137, .endScan 0x35a05d20c594e2688),
(131, .endScan 0x2ea063207a94e2688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_546_321_148_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [546]) ++ [321]) ++ [148]) t_d584_546_321_148 = true := by
  simp only [t_d584_546_321_148, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_546_321_146 : Tree := .layer 0x30a30a652f44e2688 0x0 [(140, .endScan 0x35a06823c4d4e2688),
(137, .endScan 0x2eb80a6078c4e2688),
(133, .endScan 0x2eb80a6039c4e2688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_546_321_146_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [546]) ++ [321]) ++ [146]) t_d584_546_321_146 = true := by
  simp only [t_d584_546_321_146, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_546_321_145 : Tree := .layer 0x26a18d4d1a14e2688 0x225d0d94842e6a1d94d048312e86ca4217350eca68241 [(134, .endScan 0x26a18d41d0d4e2688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_546_321_145_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [546]) ++ [321]) ++ [145]) t_d584_546_321_145 = true := by
  simp only [t_d584_546_321_145, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_546_321_134 : Tree := .layer 0x20a30d752e14e2688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_546_321_134_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [546]) ++ [321]) ++ [134]) t_d584_546_321_134 = true := by
  simp only [t_d584_546_321_134, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_546_321_133 : Tree := .layer 0x28b30d4e0634e2688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_546_321_133_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [546]) ++ [321]) ++ [133]) t_d584_546_321_133 = true := by
  simp only [t_d584_546_321_133, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_546_321 : Tree := .layer 0x0 0x10e86ca4217350eca6824121d0d94842e6a1d94d04830e86ca4217350eca68241874365210b9a876534120843a1b29085cd43b29a0904f0ca86421752f0ca86421786543210ba9786543210a1d0d94842e6a1d94d04830e86ca4217350eca6824121d0d94842e6a1d94d0482 [(304, t_d584_546_321_304), (276, t_d584_546_321_276), (274, t_d584_546_321_274), (262, t_d584_546_321_262), (176, t_d584_546_321_176), (161, t_d584_546_321_161), (148, t_d584_546_321_148), (146, t_d584_546_321_146), (145, t_d584_546_321_145), (134, t_d584_546_321_134), (133, t_d584_546_321_133)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_546_321_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [546]) ++ [321]) t_d584_546_321 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_d584_546_321_304_ok, t_d584_546_321_276_ok, t_d584_546_321_274_ok, t_d584_546_321_262_ok, t_d584_546_321_176_ok, t_d584_546_321_161_ok, t_d584_546_321_148_ok, t_d584_546_321_146_ok, t_d584_546_321_145_ok, t_d584_546_321_134_ok, t_d584_546_321_133_ok, Bool.and_self]

private def t_d584_546_304_268 : Tree := .layer 0x0 0x8796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c842ca9270e2417152e86ac421 [(168, .endScan 0x6435c2b8698e26880c86b8566531c4d103290d49a438453dcaa11b00d9486a4d21c229ee5508d842ca8734250e116f528a64c21),
(161, .endScan 0x176151c21ae389a2005ba60ca3747134405da843186b8e268832a1cd0943845bd4a299300c0d4e9816ad8e2688),
(148, .endScan 0x61709852d1b1c4d10c151b510b36389a20),
(146, .endScan 0x5da85468c98e26886168da889931c4d10),
(145, .endScan 0xa351b075426389a2185436a1ca4c7134428d46983a898e2688),
(138, .endScan 0x6a05da90a171c4d10),
(137, .endScan 0x1701721a98cc7134428c86b858598e2688),
(134, .endScan 0x0),
(133, .endScan 0x28c86b856618e2688),
(131, .endScan 0x28c86b857098e2688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_546_304_268_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [546]) ++ [304]) ++ [268]) t_d584_546_304_268 = true := by
  simp only [t_d584_546_304_268, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_546_304_266 : Tree := .layer 0x0 0x8796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c842ca9270e2417152e86ac241 [(168, .endScan 0x176128ccaa6389a21461a615a34c71344170c2219d34c7134421ea50d94842e69e194d0482),
(161, .endScan 0x2ebb0654a6389a202ed4218c74c713441950e684a1c22dea514c580a35b8219c34c7134400bae9832a98e2688),
(148, .endScan 0x3502ed438898e26886a05da889931c4d10),
(146, .endScan 0x6b808a878d31c4d10d70115073a6389a20),
(145, .endScan 0xba81a8cd426389a21a8176a2264c713442dc308867498e2688),
(140, .endScan 0x6a05da911331c4d10),
(137, .endScan 0x168c3614a8cc7134428bb09462998e2688),
(134, .endScan 0x0),
(133, .endScan 0x28bb09466898e2688),
(131, .endScan 0x28bb09466518e2688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_546_304_266_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [546]) ++ [304]) ++ [266]) t_d584_546_304_266 = true := by
  simp only [t_d584_546_304_266, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_546_304_265 : Tree := .layer 0x2105020683ae130ad18e2688 0x8796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c842ca9270e2417152e86ac043 [(168, .endScan 0x1d709856a98e268803ae130a9d31c4d10075c30ad4a6389a20ca8734250e116f528a60c4387a94365210b9a786534120c3d4a1b29085cd3c329a09041d709856a98e2688),
(161, .endScan 0x29c35c1a94c7134400bae98146b8e26880b85c7089d31c4d10173d42061ba389a2185d4443135c7134405386b306a98e2688),
(148, .endScan 0x1adc42a1c3a389a21a843615ca4c7134430ba88a8c4b8e2688),
(146, .endScan 0x171d42a233a389a2185a36a2264c7134405cf50a830e8e2688),
(145, .endScan 0xb88bb50a171c4d10da840d1352e389a21b0541a26a5c713442dc05c7088b8e2688),
(140, .endScan 0x146a31c2c4cc7134428d463858998e2688),
(138, .endScan 0x141d85a3285c7134428bb094628b8e2688),
(134, .endScan 0x283ae1856a18e2688),
(133, .endScan 0x283ae130a998e2688),
(131, .endScan 0x283ae130ad18e2688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_546_304_265_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [546]) ++ [304]) ++ [265]) t_d584_546_304_265 = true := by
  simp only [t_d584_546_304_265, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_546_304_262 : Tree := .layer 0x0 0x43cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(168, .endScan 0x33d4507454c71344067a8a0e5298e268843d4a1b29085cd3c329a09061ea50d94842e69e194d04830f5286ca421734f0ca68241),
(161, .endScan 0x30ae8c4446e8e26880b85d8189d31c4d10c2ba30311ba389a218554605c3747134405cf0a0e8a98e2688),
(148, .endScan 0x6c10b4173531c4d10d82168333a6389a20),
(146, .endScan 0x61aa1a831d31c4d10d85428ce1a6389a20),
(145, .endScan 0xda842873526389a21a81aea2264c7134428bae1838898e2688),
(140, .endScan 0x51a8d8531331c4d10),
(138, .endScan 0x6b8218531d31c4d10),
(137, .endScan 0x28cf51418b18e2688),
(133, .endScan 0x28cf5141ca18e2688),
(131, .endScan 0x28cf5141d118e2688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_546_304_262_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [546]) ++ [304]) ++ [262]) t_d584_546_304_262 = true := by
  simp only [t_d584_546_304_262, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_546_304_261 : Tree := .layer 0x2105020683ae130a538e2688 0x43cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(168, .endScan 0xeb84c2955c7134421ea50d94842e69e194d04830f5286ca421734f0ca6824187a94365210b9a786534120c3d4a1b29085cd3c329a09041d709852ab8e2688),
(161, .endScan 0x5d71c1a94c7134400bae9834698e26880bb5210d1d31c4d106521a9348708a7b95420613b290d49a438453dcaa10318c0bae3306a98e2688),
(148, .endScan 0x616e13505171c4d10176a42c252e389a21a843614ca5c7134430b709a828b8e2688),
(146, .endScan 0xc35a22a3326389a21701aad4464c7134405cf50a8d098e2688),
(145, .endScan 0x61ad0750a171c4d10c29436a252e389a2186a0c546a5c7134430d6831518b8e2688),
(140, .endScan 0x146a34c0b46c7134428d4698168d8e2688),
(138, .endScan 0x2d1869856898e2688),
(137, .endScan 0x141d70c2a85c71344283ae130a8b8e2688),
(134, .endScan 0x283ae1852a38e2688),
(131, .endScan 0x283ae130a538e2688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_546_304_261_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [546]) ++ [304]) ++ [261]) t_d584_546_304_261 = true := by
  simp only [t_d584_546_304_261, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_546_304_259 : Tree := .layer 0x2105020683ae130a5a8e2688 0x43cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(168, .endScan 0xeb84c297547134421ea50d94842e69e194d04830f5286ca421734f0ca6824187a94365210b9a786534120c3d4a1b29085cd3c329a09041d709852ea8e2688),
(161, .endScan 0xa7615662531c4d10da8a20cc9aa389a202e570c1c34c713441950c86a61c21eea550058cb85d4441e34c7134405396a307298e2688),
(148, .endScan 0xc2aa36a2326389a21a843615ca4c7134430ba88a87898e2688),
(146, .endScan 0x6b80b3505951c4d10d70166a0b2a389a2185a36a0c6547134435c059a82ca8e2688),
(145, .endScan 0x518ea28ce151c4d10171c20b9d2a389a21a814ed446547134436a06a6870a8e2688),
(140, .endScan 0x28c86b857098e2688),
(138, .endScan 0x141d85a338547134428bb094664a8e2688),
(137, .endScan 0x141d70c2b85471344283ae130aca8e2688),
(134, .endScan 0x283ae1852e28e2688),
(133, .endScan 0x283ae130a5a8e2688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_546_304_259_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [546]) ++ [304]) ++ [259]) t_d584_546_304_259 = true := by
  simp only [t_d584_546_304_259, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_546_304_168 : Tree := .layer 0x0 0x25e10d94842e69e194d04832f086ca421734f0ca682419784365210b9a786534120cbc21b29085cd3c329a09065e10d94842e69e194d04832f086ca421734f0ca68241 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_546_304_168_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [546]) ++ [304]) ++ [168]) t_d584_546_304_168 = true := by
  simp only [t_d584_546_304_168, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_546_304_161 : Tree := .layer 0x5386b302d58e2688 0x0 [(148, .endScan 0x3b290d449a053dcc12a3018f0ba8883c4d8e2688),
(146, .endScan 0x3aa190d34c03cdd4280a19345cf508630d8e2688),
(140, .endScan 0x5c2e98b08d8e2688),
(138, .endScan 0xbae98328d8e2688),
(134, .endScan 0x5cf0a0e88d8e2688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_546_304_161_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [546]) ++ [304]) ++ [161]) t_d584_546_304_161 = true := by
  simp only [t_d584_546_304_161, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_546_304_148 : Tree := .layer 0x0 0x0 [(138, .endScan 0x0),
(137, .endScan 0x30aa8da88598e2688),
(131, .endScan 0x6b710a8ce18e2688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_546_304_148_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [546]) ++ [304]) ++ [148]) t_d584_546_304_148 = true := by
  simp only [t_d584_546_304_148, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_546_304_146 : Tree := .layer 0x0 0x0 [(140, .endScan 0x0),
(137, .endScan 0x30d688a83998e2688),
(133, .endScan 0x5c750a8d198e2688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_546_304_146_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [546]) ++ [304]) ++ [146]) t_d584_546_304_146 = true := by
  simp only [t_d584_546_304_146, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_546_304_145 : Tree := .layer 0x2dc05c707118e2688 0x0 [(140, .endScan 0x35029da88998e2688),
(138, .endScan 0x30a50da87298e2688),
(134, .endScan 0x28c68d83aa18e2688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_546_304_145_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [546]) ++ [304]) ++ [145]) t_d584_546_304_145 = true := by
  simp only [t_d584_546_304_145, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_546_304_140 : Tree := .layer 0x0 0x0 [(131, .endScan 0x2e00eb467118e2688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_546_304_140_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [546]) ++ [304]) ++ [140]) t_d584_546_304_140 = true := by
  simp only [t_d584_546_304_140, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_546_304_138 : Tree := .layer 0x0 0x0 [(133, .endScan 0x283b0b466a18e2688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_546_304_138_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [546]) ++ [304]) ++ [138]) t_d584_546_304_138 = true := by
  simp only [t_d584_546_304_138, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_546_304_137 : Tree := .layer 0x283ae130ad18e2688 0x0 [(134, .endScan 0x283ae1856a18e2688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_546_304_137_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [546]) ++ [304]) ++ [137]) t_d584_546_304_137 = true := by
  simp only [t_d584_546_304_137, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_546_304_134 : Tree := .layer 0x0 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_546_304_134_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [546]) ++ [304]) ++ [134]) t_d584_546_304_134 = true := by
  simp only [t_d584_546_304_134, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_546_304_133 : Tree := .layer 0x283ae130a538e2688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_546_304_133_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [546]) ++ [304]) ++ [133]) t_d584_546_304_133 = true := by
  simp only [t_d584_546_304_133, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_546_304_131 : Tree := .layer 0x283ae130a5a8e2688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_546_304_131_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [546]) ++ [304]) ++ [131]) t_d584_546_304_131 = true := by
  simp only [t_d584_546_304_131, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_546_304 : Tree := .layer 0x0 0xf0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a190840 [(268, t_d584_546_304_268), (266, t_d584_546_304_266), (265, t_d584_546_304_265), (262, t_d584_546_304_262), (261, t_d584_546_304_261), (259, t_d584_546_304_259), (168, t_d584_546_304_168), (161, t_d584_546_304_161), (148, t_d584_546_304_148), (146, t_d584_546_304_146), (145, t_d584_546_304_145), (140, t_d584_546_304_140), (138, t_d584_546_304_138), (137, t_d584_546_304_137), (134, t_d584_546_304_134), (133, t_d584_546_304_133), (131, t_d584_546_304_131)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_546_304_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [546]) ++ [304]) t_d584_546_304 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_d584_546_304_268_ok, t_d584_546_304_266_ok, t_d584_546_304_265_ok, t_d584_546_304_262_ok, t_d584_546_304_261_ok, t_d584_546_304_259_ok, t_d584_546_304_168_ok, t_d584_546_304_161_ok, t_d584_546_304_148_ok, t_d584_546_304_146_ok, t_d584_546_304_145_ok, t_d584_546_304_140_ok, t_d584_546_304_138_ok, t_d584_546_304_137_ok, t_d584_546_304_134_ok, t_d584_546_304_133_ok, t_d584_546_304_131_ok, Bool.and_self]

private def t_d584_546_289 : Tree := .layer 0x0 0x43a1b29085cd43b29a0904874365210b9a876534120c3a1b29085cd43b29a09061d0d94842e6a1d94d04821e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842874365210b9a876534120c3a1b29085cd43b29a0904 [(276, .layer 0x21054206e16c1b02d18e2688 0x21e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c842ca432f06815172e4a8c063 [(146, .endScan 0x5c2d1b029c31c4d10b83c2d19186389a2185176a4270c713442e168d816a18e2688),
(145, .endScan 0x617615306531c4d10185b360d1a6389a20351acc4274c7134406ac4bb10a98e2688),
(140, .endScan 0x351acd484cc7134406a359a90998e2688),
(138, .endScan 0x2dc34d4264c713442ea04d856898e2688),
(137, .endScan 0x180ba9a328cc713442e0f4168c898e2688),
(134, .endScan 0x30d453466a18e2688),
(133, .endScan 0x2e16c1b02998e2688),
(131, .endScan 0x2e16c1b02d18e2688)]),
(274, .layer 0x8104c206e11e1683918e2688 0x21e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c842a86432d0e11374ea02864d [(148, .endScan 0x6b80d6865431c4d10b83c2d19186389a2185d80acab0c713442e0f0b41ca18e2688),
(145, .endScan 0x6146d5322531c4d10c30b622c6a6389a203582ec1a34c713440612d1b16a98e2688),
(140, .endScan 0x186a2ca314cc713442e130b43c898e2688),
(138, .endScan 0x140cf4a3234c713442819e9462a98e2688),
(137, .endScan 0x180bb5a1a84c713442e11e168c898e2688),
(134, .endScan 0x30176b432a18e2688),
(133, .endScan 0x2e11e1682b18e2688),
(131, .endScan 0x35d40d286518e2688)]),
(262, .layer 0xa104c207515e8283918e2688 0x130e86ca4217350eca682414c3a1b29085cd43b29a090661d0d94842e6a1d94d048330e86ca4217350eca6824110f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(148, .endScan 0xdadc052d431c4d1016ed40cd186389a2185d80a5ab0c7134405bb50316a18e2688),
(146, .endScan 0x5d85a0629c31c4d10d4578519186389a2036b4234670c713443515e141ca18e2688),
(145, .endScan 0x9a874365210b9a876534120cd43a1b29085cd43b29a09045b32c331498e2688),
(133, .endScan 0x612ea2e2998e2688)]),
(148, .layer 0x616e3157818e2688 0x0 [(138, .endScan 0x30bb500d68c8e2688),
(137, .endScan 0x616e315c198e2688),
(131, .endScan 0x606c196acd8e2688)]),
(146, .layer 0x351751106718e2688 0x0 [(140, .endScan 0x351688833b18e2688),
(137, .endScan 0x2e1ad1103998e2688),
(133, .endScan 0x2e1ad1103998e2688)]),
(145, .layer 0x351760650d18e2688 0x225d0d94842e6a1d94d048312e86ca4217350eca68241 [(134, .endScan 0x3014e16e6a18e2688)]),
(134, .layer 0x3015d991b818e2688 0x0 []),
(133, .layer 0x615dc623468e2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_546_289_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [546]) ++ [289]) t_d584_546_289 = true := by
  simp only [t_d584_546_289, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_546_276 : Tree := .layer 0x0 0xf0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba97865432108 [(266, .layer 0x0 0x12f086ca4217350eca6824125e10d94842e6a1d94d04832f086ca4217350eca6824121e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(146, .endScan 0x61721a870d31c4d101b5405c63a6389a20ca8643530e10f7528426ca1),
(145, .endScan 0x35c10a339498e26884d3c21b29085cd43b29a09070d5502e7098e2688),
(134, .endScan 0x0),
(133, .endScan 0x30b951a87098e2688)]),
(265, .layer 0xa108820851ae056ae18e2688 0x21e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(146, .endScan 0xd46a2283326b89a2180ba2b3064d71344300ee8acc09ae2688),
(145, .endScan 0x28d7059c34c7134430b859a84632e268832a190d4c3843dd4a101b28c51ae056b0b8e2688),
(140, .endScan 0x128b8458539971344051702b57318e2688),
(138, .endScan 0x13502ed428597134406a3582cc8b2e2688),
(134, .endScan 0x51ae0b57098e2688),
(133, .endScan 0x51ae056b198e2688),
(131, .endScan 0x251ae11614b2e2688)]),
(259, .layer 0x41050206606e1150f1ae2688 0x21e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(146, .endScan 0xca8643530e10f7528420ca7181a3299d86b89a2030a329ab30d7134406068ca6ae1ae2688),
(145, .endScan 0x32a190d4c3843dd4a100b29e1e690d94842e69e194d0483a8a3441e30d7134435068d107a1ae2688),
(140, .endScan 0x261708a8789ae2688),
(138, .endScan 0x130b465706617134426168cae0cc2e2688),
(137, .endScan 0x1303705468cd713442606e115199ae2688),
(134, .endScan 0x2606e0a87a1ae2688),
(133, .endScan 0x2606e1150f1ae2688)]),
(146, .layer 0x0 0x0 [(140, .endScan 0x0),
(137, .endScan 0x3006e8acc19ae2688),
(133, .endScan 0x351a88a0399ae2688)]),
(145, .layer 0x51ae0567618e2688 0x1e250d94842e69e194d0482 [(140, .endScan 0x51702b3b318e2688),
(134, .endScan 0x51ae0b170d8e2688)]),
(140, .layer 0x0 0x0 [(131, .endScan 0x251708b074e2e2688)]),
(138, .layer 0x0 0x12f086ca421734f0ca68241 []),
(137, .layer 0x51ae056ae18e2688 0x0 [(134, .endScan 0x51ae0b1b0b8e2688)]),
(134, .layer 0x0 0x0 []),
(133, .layer 0x51ae056a638e2688 0x0 []),
(131, .layer 0x251ae1160e92e2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_546_276_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [546]) ++ [276]) t_d584_546_276 = true := by
  simp only [t_d584_546_276, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_546_274 : Tree := .layer 0x0 0xf086ca421734f0ca682411e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba97865432108 [(268, .layer 0x0 0x12f086ca4217350eca6824125e10d94842e6a1d94d04832f086ca4217350eca6824143cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(145, .endScan 0x201ae59912d2e26884d3c21b29085cd43b29a090681ae8b1a232e2688),
(134, .endScan 0x0),
(133, .endScan 0x281ae8b422b2e2688)]),
(265, .layer 0x41044206818dd169432e2688 0x21e50d94842e69e194d048243cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(145, .endScan 0x100d6e58895971344261e90d94842e69e194d048340d745a8319713442818dd16a232e2688),
(140, .endScan 0x1a894642b87171344281ae8b4a0b2e2688),
(134, .endScan 0x2818dcb4a232e2688),
(133, .endScan 0x2818dd1682b2e2688),
(131, .endScan 0x3511d190a662e2688)]),
(261, .layer 0x4104c207015dd158462e2688 0x21e50d94842e69e194d048243cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(145, .endScan 0xca8643530e10f7528204ca7987a4365210b9a786534120c3cd21b29085cd3c329a0907015dd152262e2688),
(140, .endScan 0x170946435859713443016e8ac60e2e2688),
(137, .endScan 0x180aee560871713443015dd1580e2e2688),
(134, .endScan 0x3015dcac2262e2688),
(131, .endScan 0x2e10d190d632e2688)]),
(145, .layer 0x3015dd153842e2688 0x21e50d94842e69e194d0482f1286ca421734f0ca68241 [(134, .endScan 0x201adcb32252e2688)]),
(140, .layer 0x0 0x12f086ca421734f0ca68241 []),
(137, .layer 0x3015dd159812e2688 0x0 [(134, .endScan 0x3015dcacc212e2688)]),
(134, .layer 0x0 0x0 []),
(133, .layer 0x3015dd158462e2688 0x0 []),
(131, .layer 0x3511d190b8c2e2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_546_274_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [546]) ++ [274]) t_d584_546_274 = true := by
  simp only [t_d584_546_274, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_546_273 : Tree := .layer 0x0 0xf086ca421734f0ca68241784365210b9a786534120bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba97865432109e10d94842e6a1d94d0482f086ca4217350eca68241 [(262, .layer 0xa10882085135c162e1ae2688 0x21e50d94842e69e194d04830f286ca421734f0ca682418796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(137, .endScan 0x5135c16709ae2688),
(133, .endScan 0x5135c16319ae2688),
(131, .endScan 0x5135c162e1ae2688)]),
(137, .layer 0x5135c0ad632e2688 0x12f086ca421734f0ca68241 []),
(134, .layer 0x5135c167612e2688 0x0 []),
(133, .layer 0x5135c0ace52e2688 0x0 []),
(131, .layer 0x5075c22ce98e2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_546_273_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [546]) ++ [273]) t_d584_546_273 = true := by
  simp only [t_d584_546_273, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_546_262 : Tree := .layer 0x0 0x21d0d94842e6a1d94d0482786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 [(133, .layer 0x5135c16a632e2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_546_262_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [546]) ++ [262]) t_d584_546_262 = true := by
  simp only [t_d584_546_262, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_546_261 : Tree := .layer 0x0 0xf0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 [(131, .layer 0x25075c22c19ae2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_546_261_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [546]) ++ [261]) t_d584_546_261 = true := by
  simp only [t_d584_546_261, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_546 : Tree := .layer 0x0 0x1d0d94842e6a1d94d04823a1b29085cd43b29a0905d0d94842e6a1d94d0482e86ca4217350eca68241074365210b9a8765341208e86ca4217350eca682413a1b29085cd43b29a0905d0d94842e6a1d94d0482e86ca4217350eca68241 [(324, t_d584_546_324), (321, t_d584_546_321), (304, t_d584_546_304), (289, t_d584_546_289), (276, t_d584_546_276), (274, t_d584_546_274), (273, t_d584_546_273), (262, t_d584_546_262), (261, t_d584_546_261)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_546_ok : valid 3 ((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [546]) t_d584_546 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_d584_546_324_ok, t_d584_546_321_ok, t_d584_546_304_ok, t_d584_546_289_ok, t_d584_546_276_ok, t_d584_546_274_ok, t_d584_546_273_ok, t_d584_546_262_ok, t_d584_546_261_ok, Bool.and_self]

private def t_d584_532_324_296 : Tree := .layer 0x0 0x12cb0e428615712ec8a4621921438765098ab76324510c90a1c3b284c55bb19228865961c850c2ae25d9148c421950e5e0842e2a5d58d0842ca872f04217152eac68421 [(194, .endScan 0xa9658721430ab8976452310d490a1c3b284c55bb19228861d0e68499426dea0d90944352cb0e428615712ec8a46211b40c674ab5191a20ca8734f042170f52ac68421),
(176, .endScan 0x612ba83c6e46468854b2c390a1855c4bb2291884),
(162, .endScan 0x9a43216587089ba762354018da875e10aa8c8d109a21438765098ab763245108d73198a62a8c8d10),
(131, .endScan 0x61a979c155464688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_532_324_296_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [532]) ++ [324]) ++ [296]) t_d584_532_324_296 = true := by
  simp only [t_d584_532_324_296, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_532_324_290 : Tree := .layer 0x0 0x14865a1cd02a26dc95904c30cb2e428615712ec8a4603 [(194, .endScan 0x51b1034a9d68c8d10a36206953ad191a210e873424ca136f506c84a21c28385cd4ad191a2035c40af455a3234410e4334ac86152f708c4a621),
(193, .endScan 0x1948668d21c229ee4994500f701a88f235a3234421d0e68499426dea0d909407a81aa0f195a323443017310e4ec4656884390cd2b21854bdc2312980ee031a23cab464688),
(176, .endScan 0x1b4a02ce9ad191a20360685ac75a3234403606d58475a3234410eac87522416f53086ac421),
(168, .endScan 0x3682d59835a3234430135c294eb46468821d0ea594482e5ea0d1948070e8752ca24172f5068ca421),
(161, .endScan 0x2e031a1e9534646886a28c2e70a68c8d101b522e0e54d191a21a81ad0f189a3234406b7102bd13464688),
(146, .endScan 0x51b517029c68c8d10a36a2e0d18d191a20),
(145, .endScan 0x51b02356ac68c8d10c2d185cd18d191a2035c46a1ab1a3234406b7102bca3464688),
(140, .endScan 0xd711950e568c8d10),
(138, .endScan 0xbb517409968c8d10),
(137, .endScan 0x14618dd02ada3234406b7102cc9b464688),
(134, .endScan 0x0),
(133, .endScan 0x28d71034a9b464688),
(131, .endScan 0x6b7102c793464688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_532_324_290_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [532]) ++ [324]) ++ [290]) t_d584_532_324_290 = true := by
  simp only [t_d584_532_324_290, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_532_324_266 : Tree := .layer 0x0 0x0 [(194, .endScan 0x864352cb0e112f74c46280ba33c06953a5191a210e873424ca136f506c84a21c2a0c578cb9191a21a8630b9c54a3234410e4334ac86152f708c4a621),
(193, .endScan 0xa305b460bb5191a210e873424ca136f506c84a03c28b90cccad191a218517398155a323443012b10e4ee4656884390cd2b21854bdc2312980f0a15ce606b464688),
(176, .endScan 0x36705c0b56a3234421ea4490d5826ade1098d4070f522486ac1356f084c6a211b216bc21ad191a210eac87522416f53086ac421),
(168, .endScan 0x36745d0354a3234430a86c298eb46468821d0ea594482e5ea0d1948070e8752ca24172f5068ca421),
(162, .endScan 0x2e185a318d346468851ae0346ab28c8d10616862bc62c8c8d10),
(161, .endScan 0xb86b7311a28c8d10183bae62545191a218517519989a323442e158c35711464688),
(146, .endScan 0x51b317029ca8c8d10a3662e0d195191a20),
(145, .endScan 0xc2ea2bc1385191a2185636ac2b0a3234430b5062bc66464688),
(140, .endScan 0xc1dd5662528c8d10),
(137, .endScan 0x146b8670274a3234428d5e034a99464688),
(134, .endScan 0x0),
(133, .endScan 0x28d74016a5b464688),
(131, .endScan 0x28d5e034ad1464688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_532_324_266_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [532]) ++ [324]) ++ [266]) t_d584_532_324_266 = true := by
  simp only [t_d584_532_324_266, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_532_324_259 : Tree := .layer 0x410502068d74602d59464688 0x0 [(194, .endScan 0xca8643530e10f752c420a87172cc0d59b1191a210e873424ca136f506c84a21c2a198af4a5191a2146d181ab54a323443080e0ae8eb4656884390cd2b21854bdc231298868da3016ae9464688),
(176, .endScan 0x10f522486ac1356f084c6a2187a912435609ab784263510c3ab21d48905bd4c21ab108460b3b702ec464688),
(168, .endScan 0x30a26c83ae946468843a1d4b28905cbd41a3290846ca8634769464688),
(162, .endScan 0x2e183b462d446468861687858f228c8d10c057ab98545191a2185a3315e88a3234430b43c2ccd1464688),
(146, .endScan 0xb86772a1c28c8d10c28af541e85191a2180b9e558b0a3234430a2bd50ce1464688),
(140, .endScan 0x300abd5cc29464688),
(138, .endScan 0x35af0ca86623234435158c15ccc464688),
(134, .endScan 0x28c16b74619464688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_532_324_259_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [532]) ++ [324]) ++ [259]) t_d584_532_324_259 = true := by
  simp only [t_d584_532_324_259, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_532_324_194 : Tree := .layer 0x0 0xe871224ca136f506c84a210e4312ac86152f708c4a621 [(168, .endScan 0x1d950ea24842dea6158d0482eca875124216f530ac68205),
(161, .endScan 0x4ba1c5093284dbd41b2128868da3035655464688),
(145, .endScan 0x4ba1c5093284dbd41b2128870a8662bc65464688),
(137, .endScan 0x5cb303570d464688),
(133, .endScan 0x28da3016a5d464688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_532_324_194_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [532]) ++ [324]) ++ [194]) t_d584_532_324_194 = true := by
  simp only [t_d584_532_324_194, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_532_324_176 : Tree := .layer 0x0 0x97812435609ab784263510cbc0921ab04d5bc2131a8865e0490d5826ade1098d442eac87302416f53086ac421 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_532_324_176_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [532]) ++ [324]) ++ [176]) t_d584_532_324_176 = true := by
  simp only [t_d584_532_324_176, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_532_324_168 : Tree := .layer 0x0 0xe8730ca24172f5068ca421 [(134, .endScan 0x0),
(131, .endScan 0x61a979c155464688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_532_324_168_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [532]) ++ [324]) ++ [168]) t_d584_532_324_168 = true := by
  simp only [t_d584_532_324_168, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_532_324_162 : Tree := .layer 0x0 0x0 [(145, .endScan 0x2190c3cd2b04bc5d121b028f0b4662bc62464688),
(140, .endScan 0x0),
(137, .endScan 0x30b43c2c672464688),
(133, .endScan 0x2e183b4631a464688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_532_324_162_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [532]) ++ [324]) ++ [162]) t_d584_532_324_162 = true := by
  simp only [t_d584_532_324_162, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_532_324_146 : Tree := .layer 0x0 0x0 [(140, .endScan 0x0),
(137, .endScan 0x28d9d17068c464688),
(133, .endScan 0x28d9d17029c464688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_532_324_146_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [532]) ++ [324]) ++ [146]) t_d584_532_324_146 = true := by
  simp only [t_d584_532_324_146, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_532_324_140 : Tree := .layer 0x0 0x0 [(131, .endScan 0x30d4175cc15464688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_532_324_140_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [532]) ++ [324]) ++ [140]) t_d584_532_324_140 = true := by
  simp only [t_d584_532_324_140, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_532_324_138 : Tree := .layer 0x0 0x0 [(133, .endScan 0x5c1eb74099464688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_532_324_138_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [532]) ++ [324]) ++ [138]) t_d584_532_324_138 = true := by
  simp only [t_d584_532_324_138, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_532_324_134 : Tree := .layer 0x0 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_532_324_134_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [532]) ++ [324]) ++ [134]) t_d584_532_324_134 = true := by
  simp only [t_d584_532_324_134, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_532_324_131 : Tree := .layer 0x28d74602d59464688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_532_324_131_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [532]) ++ [324]) ++ [131]) t_d584_532_324_131 = true := by
  simp only [t_d584_532_324_131, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_532_324 : Tree := .layer 0x0 0x658721430ab89764523108cb0e428615712ec8a4621 [(296, t_d584_532_324_296), (290, t_d584_532_324_290), (266, t_d584_532_324_266), (259, t_d584_532_324_259), (194, t_d584_532_324_194), (176, t_d584_532_324_176), (168, t_d584_532_324_168), (162, t_d584_532_324_162), (146, t_d584_532_324_146), (140, t_d584_532_324_140), (138, t_d584_532_324_138), (134, t_d584_532_324_134), (131, t_d584_532_324_131)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_532_324_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [532]) ++ [324]) t_d584_532_324 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_d584_532_324_296_ok, t_d584_532_324_290_ok, t_d584_532_324_266_ok, t_d584_532_324_259_ok, t_d584_532_324_194_ok, t_d584_532_324_176_ok, t_d584_532_324_168_ok, t_d584_532_324_162_ok, t_d584_532_324_146_ok, t_d584_532_324_140_ok, t_d584_532_324_138_ok, t_d584_532_324_134_ok, t_d584_532_324_131_ok, Bool.and_self]

private def t_d584_532_322_296 : Tree := .layer 0x0 0x10f22486ac1356f084c6a2143cb2a19085d4bc32a19085950e5e0842e2a5d58d0482ca872f04217152eac68205 [(193, .endScan 0xc28ba039cad189a21461ae81335a3234421d0e68499426dea0d9094078615a06695a32b4430b4613332b46268843d4b2a19085d4bc32a1900f0b60d0666b462688),
(162, .endScan 0xc2d1a898b8d189a20ca875242f0116f52a6c28056543a9217808b7a953614208bb50318ec68c4d10),
(161, .endScan 0x350251733a3462688618596078a68cad10c2c1a8ccd8d189a2185a3519989a3234435025c2e663462688),
(146, .endScan 0x5c06b702d468c8d10b80d6e0998d191a20),
(145, .endScan 0xbae03545c68c8d10a30d6e0998d191a2184a35199b1a3134435105c2e663462688),
(140, .endScan 0x6160d60ccd68c4d10),
(138, .endScan 0x5186b740d168c8d10),
(137, .endScan 0x128170b9465a333442502e62e50b466688),
(134, .endScan 0x0),
(133, .endScan 0x35105c2cc5b462688),
(131, .endScan 0x35105c2cccb462688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_532_322_296_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [532]) ++ [322]) ++ [296]) t_d584_532_322_296 = true := by
  simp only [t_d584_532_322_296, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_532_322_289 : Tree := .layer 0xa1048206ea04786acc462688 0x87912435609ab784263510a1e5950c842ea5e1950c843086f224ca13714e6c84a21 [(193, .endScan 0x602cba1c1d68c4d10146d5e0a1ad191a210e873424ca136f506c84a03c05af0c8cad191a20ca8643530e10f752c20a86587a96543210ba9786543201c3d4b2a19085d4bc32a1900f51852e05ab464688),
(168, .endScan 0x2ed28d432e23134428c3598175c4626885c06b4666388c4d108743a965120b97a83465201c3a1d4b28905cbd41a3290870b60d4665c462688),
(162, .endScan 0x33a05c262e54626884d40b8670ba8c4d10c28b85d0b8d189a2185c1cd4195a3134406a23c3566c462688),
(146, .endScan 0x180b5ea3151a3234435183b42c6346468843d48921ab04d5bc2131a887016bd46463464688),
(145, .endScan 0x185d4115671a3234435a05c322e346468843d48921ab04d5bc2131a80f5a05786463464688),
(140, .endScan 0x18582e1742da3134430b05c2e85b462688),
(138, .endScan 0x19d026171762313442ea04c3565c462688),
(137, .endScan 0x185d0516665a313442ea0478666c462688),
(134, .endScan 0x30ba0a2999b462688),
(133, .endScan 0x2ea04786a5c462688),
(131, .endScan 0x2ea04786acc462688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_532_322_289_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [532]) ++ [322]) ++ [289]) t_d584_532_322_289 = true := by
  simp only [t_d584_532_322_289, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_532_322_273 : Tree := .layer 0x610482073a20b85ccc462688 0x12f02486ac13570e84c6a0397812435609ab874263501cbc0921ab04d5c3a131a80d2f02486ac13570e84c6a0397812435609ab874263501897812435609ab874263501a1e5950c842ea5e1950c843086f224ca13714e6c84a21 [(193, .endScan 0x158b30191762333442819eb9a06c46468843a1cd093284dbd41b21280d950c86a61c21eea584114cb0f52ca86421752f0ca8640387a96543210ba9786543201c3d4b2a19085d4bc32a1900f51983435ac464688),
(168, .endScan 0xc2d19d43171191a2170c2ba314e2323442e185a3331c46268843a1d4b28905cbd41a3290875105c2e65c462688),
(162, .endScan 0x19d02e1717223134430b8582bc5c4626884d3c0921ab04d5c3a131a80f3a05c2e664462688),
(161, .endScan 0x30b98a0bd2c4626886174a0179d88c4d109a7812435609ab874263501cd3c0921ab04d5c3a131a80f3a20b8666c462688),
(138, .endScan 0x4d3c0921ab04d5c3a131a80f3a20c2e66c462688),
(131, .endScan 0x33a20b85ccc462688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_532_322_273_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [532]) ++ [322]) ++ [273]) t_d584_532_322_273 = true := by
  simp only [t_d584_532_322_273, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_532_322_265 : Tree := .layer 0x210482066a05785ce1462688 0x43c8921ab04d5bc2131a8850f2ca86421752f0ca86421 [(193, .endScan 0x4c2dc18d1d28c4d10654321a987087ba96103542c3d4b2a19085d4bc32a1900e1ea5950c842ea5e1950c8070f52ca86421752f0ca8640387a96543210ba9786543201c3d4b2a19085d4bc32a1900e3186b304e9465688),
(168, .endScan 0x185173a868ca323442502e62e8994666886a05c2cce328c4d108743a965120b97a83465201c3a1d4b28905cbd41a329086502e62e519466688),
(162, .endScan 0x6740b8585cc8c4d101ad185d1b85189a2185c2c15e8ca3134426a05c2e719462688),
(161, .endScan 0x20bb0a342eb4626884d40b8671d28c4d101aca30d1ba5189a21a8cc5a1e88a3234426a05786729462688),
(146, .endScan 0x87a912435609ab784263510c3d48921ab04d5bc2131a8875183b589a1462688),
(145, .endScan 0x43d48921ab04d5bc2131a80f0ba502bce146268843d48921ab04d5bc2131a80f0ba56057a1462688),
(140, .endScan 0x1467a8b828ca3234406b28c2e8d9462688),
(138, .endScan 0x1350c617474a3134426a05c2e719462688),
(134, .endScan 0x5ba603585b462688),
(133, .endScan 0x26a05785d19462688),
(131, .endScan 0x26a05785ce1462688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_532_322_265_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [532]) ++ [322]) ++ [265]) t_d584_532_322_265 = true := by
  simp only [t_d584_532_322_265, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_532_322_261 : Tree := .layer 0xa1048206ea04784d4b462688 0x43c8921ab04d5bc2131a8850f2ca86421752f0ca86421 [(193, .endScan 0xca8643530e10f752c204a8787a96543210ba9786543201c3d4b2a19085d4bc32a1900e1ea5950c842ea5e1950c8070f52ca86421752f0ca8640387a96543210ba9786543201c3d4b2a19085d4bc32a1900e015dd1622b466688),
(168, .endScan 0x35105c2cc5b4626880bae034a6368c4d108743a965120b97a83465201c3a1d4b28905cbd41a3290875105c2cc5b462688),
(162, .endScan 0x4d40b85d0b68c4d10a36a2e05b91189a202d18c0b58da3334426a05c2e31b462688),
(161, .endScan 0x30b98a21d2b4626885d40986a5c68c4d10c2cb8605bb1189a2198b46a3189a323442ea04786a63462688),
(146, .endScan 0x87a912435609ab784263510c3d48921ab04d5bc2131a887016bd58c64462688),
(145, .endScan 0x10f522486ac1356f084c6a0387a912435609ab784263501c3d48921ab04d5bc2131a80eba06b02c63466688),
(140, .endScan 0x359a8ce82e23134428d351702dc462688),
(138, .endScan 0x35a04c25c5b462688),
(137, .endScan 0x2dcf01a585a3134426a05785d0b462688),
(134, .endScan 0x5b9e034363462688),
(131, .endScan 0x2ea04784d4b462688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_532_322_261_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [532]) ++ [322]) ++ [261]) t_d584_532_322_261 = true := by
  simp only [t_d584_532_322_261, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_532_322_193 : Tree := .layer 0x23186b3029d465688 0x4bc32a19085d4bc32a1900e5e1950c842ea5e1950c8072f0ca86421752f0ca864039786543210ba9786543201cbc32a19085d4bc32a1900e5e1950c842ea5e1950c8072f0ca86421752f0ca86403 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_532_322_193_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [532]) ++ [322]) ++ [193]) t_d584_532_322_193 = true := by
  simp only [t_d584_532_322_193, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_532_322_168 : Tree := .layer 0x0 0x1d0e6194482e5ea0d194806e8730ca24172f5068ca421 [(134, .endScan 0x0),
(133, .endScan 0x3502e82c2f3462688),
(131, .endScan 0x35105c2cccb462688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_532_322_168_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [532]) ++ [322]) ++ [168]) t_d584_532_322_168 = true := by
  simp only [t_d584_532_322_168, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_532_322_162 : Tree := .layer 0x0 0xf122486ac1356f084c6a03 [(140, .endScan 0x0),
(137, .endScan 0x26a05c2e70b462688),
(133, .endScan 0x33a05c2cc5c462688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_532_322_162_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [532]) ++ [322]) ++ [162]) t_d584_532_322_162 = true := by
  simp only [t_d584_532_322_162, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_532_322_161 : Tree := .layer 0x2ea04786acc462688 0xf122486ac1356f084c6a21 [(140, .endScan 0x6b28c318dd462688),
(138, .endScan 0x2ea04c3565c462688),
(134, .endScan 0x20bb0a3385d462688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_532_322_161_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [532]) ++ [322]) ++ [161]) t_d584_532_322_161 = true := by
  simp only [t_d584_532_322_161, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_532_322_146 : Tree := .layer 0x0 0x4bc0921ab04d5bc2131a8865e0490d5826ade1098d4432f02486ac1356f084c6a21 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_532_322_146_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [532]) ++ [322]) ++ [146]) t_d584_532_322_146 = true := by
  simp only [t_d584_532_322_146, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_532_322_145 : Tree := .layer 0x33a20b85ccc462688 0x4bc0921ab04d5bc2131a80e5e0490d5826ade1098d4072f02486ac1356f084c6a03 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_532_322_145_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [532]) ++ [322]) ++ [145]) t_d584_532_322_145 = true := by
  simp only [t_d584_532_322_145, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_532_322_140 : Tree := .layer 0x0 0x0 [(131, .endScan 0x30b05c1dd0b462688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_532_322_140_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [532]) ++ [322]) ++ [140]) t_d584_532_322_140 = true := by
  simp only [t_d584_532_322_140, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_532_322_138 : Tree := .layer 0x0 0x0 [(133, .endScan 0x33a20c2cc5d462688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_532_322_138_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [532]) ++ [322]) ++ [138]) t_d584_532_322_138 = true := by
  simp only [t_d584_532_322_138, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_532_322_137 : Tree := .layer 0x26a05785ce1462688 0x0 [(134, .endScan 0x30ba0a1d999462688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_532_322_137_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [532]) ++ [322]) ++ [137]) t_d584_532_322_137 = true := by
  simp only [t_d584_532_322_137, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_532_322_134 : Tree := .layer 0x0 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_532_322_134_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [532]) ++ [322]) ++ [134]) t_d584_532_322_134 = true := by
  simp only [t_d584_532_322_134, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_532_322_133 : Tree := .layer 0x2ea04784d4b462688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_532_322_133_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [532]) ++ [322]) ++ [133]) t_d584_532_322_133 = true := by
  simp only [t_d584_532_322_133, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_532_322_131 : Tree := .layer 0x2ea04784d59462688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_532_322_131_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [532]) ++ [322]) ++ [131]) t_d584_532_322_131 = true := by
  simp only [t_d584_532_322_131, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_532_322 : Tree := .layer 0x0 0x1e0490d5826ade1098d442786543210ba9786543210886f024ca13714e6c84a21042f0ac8615316e8c4a621 [(296, t_d584_532_322_296), (289, t_d584_532_322_289), (273, t_d584_532_322_273), (265, t_d584_532_322_265), (261, t_d584_532_322_261), (193, t_d584_532_322_193), (168, t_d584_532_322_168), (162, t_d584_532_322_162), (161, t_d584_532_322_161), (146, t_d584_532_322_146), (145, t_d584_532_322_145), (140, t_d584_532_322_140), (138, t_d584_532_322_138), (137, t_d584_532_322_137), (134, t_d584_532_322_134), (133, t_d584_532_322_133), (131, t_d584_532_322_131)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_532_322_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [532]) ++ [322]) t_d584_532_322 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_d584_532_322_296_ok, t_d584_532_322_289_ok, t_d584_532_322_273_ok, t_d584_532_322_265_ok, t_d584_532_322_261_ok, t_d584_532_322_193_ok, t_d584_532_322_168_ok, t_d584_532_322_162_ok, t_d584_532_322_161_ok, t_d584_532_322_146_ok, t_d584_532_322_145_ok, t_d584_532_322_140_ok, t_d584_532_322_138_ok, t_d584_532_322_137_ok, t_d584_532_322_134_ok, t_d584_532_322_133_ok, t_d584_532_322_131_ok, Bool.and_self]

private def t_d584_532_296 : Tree := .layer 0x0 0x7812435609ab7842635109e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba97865432108870eca2417314e68ca421 [(262, .layer 0x0 0x87912435609ab784263501c3c8921ab04d5bc2131a8848796543210ba9786543210c3cb2a19085d4bc32a1900e1e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(162, .endScan 0xb80950c5dc9991a2035585d03363313441950c86a61c21eea54c4990330f42486ac1356f084c6a03),
(161, .endScan 0x351adc1a3233134430546d433646626884c3d0921ab04d5bc2131a8846034b718d2665688),
(140, .endScan 0x60a8da50cd8cc4d10),
(138, .endScan 0xd45d740998cc4d10),
(137, .endScan 0x6ab51660cc662688),
(133, .endScan 0x2e034a862ea664688),
(131, .endScan 0x2e034a8635a664688)]),
(259, .layer 0x2104c206e034ae8c62662688 0x10f22486ac1356f084c6a2143cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(162, .endScan 0xa80d5e10d89999a20ca8643530e10f752a620c85879a12435609ab784263510cc3d0921ab04d5bc2131a80f518562c3a2662688),
(140, .endScan 0x305469a50e9662688),
(138, .endScan 0x185b06d606533134430b60dac0ca662688),
(134, .endScan 0x2e034b4631a662688)]),
(162, .layer 0x0 0x1e24490d5826ade1098d4430f22486ac1356f084c6a03 [(137, .endScan 0x30ba8744c8c662688),
(133, .endScan 0x32025d852e2665688)]),
(140, .layer 0x0 0x12f02486ac1356f084c6a21 []),
(138, .layer 0x0 0x0 [(133, .endScan 0x30b60dac099662688)]),
(134, .layer 0x0 0x0 []),
(131, .layer 0x350a0bb0a63662688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_532_296_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [532]) ++ [296]) t_d584_532_296 = true := by
  simp only [t_d584_532_296, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_532_290 : Tree := .layer 0x0 0xf02486ac1356f084c6a217812435609ab784263501bc0921ab04d5bc2131a884f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a1900de1950c842ea5e1950c842f0ca86421752f0ca864211e0490d5826ae1d098d442f02486ac13570e84c6a03 [(265, .layer 0x4104420681ae3168c5662688 0x10f22486ac1356f084c6a2187912435609ab784263501c3c8921ab04d5bc2131a8850f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a1900e1e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(161, .endScan 0xa06b8a8c4d5989a20ca8643530e10f752a206c8587a96543210ba9786543201c3d4b2a19085d4bc32a1900e81ae314635662688),
(138, .endScan 0x140d745a066b31344281ae8b460d662688),
(134, .endScan 0x281ae2b4625662688),
(133, .endScan 0x281ae31681d662688),
(131, .endScan 0x2e0ee11418d662688)]),
(261, .layer 0x4104420751a83108f5662688 0x97812435609ab874263501cbc0921ab04d5c3a131a80d2f02486ac13570e84c6a0397812435609ab874263501cbc0921ab04d5c3a131a80d0f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a1900e1e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(161, .endScan 0x1950c86a61c21eea5440990f0f52ca86421752f0ca8640387a96543210ba9786543201c3d4b2a19085d4bc32a1900e81ae314635662688),
(138, .endScan 0x281ae8b460d662688),
(131, .endScan 0x251ae1160cd662688)]),
(161, .layer 0x350e8d1518c662688 0x9786543210ba9786543201cbc32a19085d4bc32a1900e5e1950c842ea5e1950c8072f0ca86421752f0ca86403 []),
(138, .layer 0x0 0xf122486ac1356f084c6a03 []),
(137, .layer 0x30168d1598b662688 0xf122486ac1356f084c6a21 []),
(134, .layer 0x0 0x0 []),
(133, .layer 0x350e8d14a0e662688 0x0 []),
(131, .layer 0x251ae1160e9662688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_532_290_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [532]) ++ [290]) t_d584_532_290 = true := by
  simp only [t_d584_532_290, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_532_266 : Tree := .layer 0x0 0x21c490d5826ae1d098d4430e2486ac13570e84c6a213c32a19085d4bc32a19085e1950c842ea5e1950c806f0ca86421752f0ca86421786543210ba9786543201bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543201bc32a19085d4bc32a19085e1950c842ea5e1950c8430e2486ac13570e84c6a21 [(137, .layer 0x616b995d03262688 0x12f0ca86421752f0ca86403 []),
(131, .layer 0x2b1a8d1682b262688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_532_266_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [532]) ++ [266]) t_d584_532_266 = true := by
  simp only [t_d584_532_266, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_532_259 : Tree := .layer 0x0 0xf0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_532_259_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [532]) ++ [259]) t_d584_532_259 = true := by
  simp only [t_d584_532_259, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_532 : Tree := .layer 0x0 0x1c490d5826ae1d098d442712435609ab874263510b8921ab04d5c3a131a884712435609ab874263510886eca2417350e68ca421 [(324, t_d584_532_324), (322, t_d584_532_322), (296, t_d584_532_296), (290, t_d584_532_290), (266, t_d584_532_266), (259, t_d584_532_259)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_532_ok : valid 3 ((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [532]) t_d584_532 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_d584_532_324_ok, t_d584_532_322_ok, t_d584_532_296_ok, t_d584_532_290_ok, t_d584_532_266_ok, t_d584_532_259_ok, Bool.and_self]

private def t_d584_530_324_290 : Tree := .layer 0x0 0x25961c850c2ae25d9148c432cb0e428615712ec8a462112cb0e428615712ec8a46219658721430ab8976452310825961c850c2ae25d9148c432cb0e428615712ec8a4621 [(194, .endScan 0xa9658721430ab8976452310e15e02cc8d68c8d1043218765a90798ba6132450d4b2c390a1855c4bb2291886a5961c850c2ae25d9148c43a8630b8c55a3234421d0e6994482e5ea0d1944828642f0ad520f31742c8a641),
(193, .endScan 0x2a5961c850c2ae25d9148c430e873424ca136f506c82a05170d740d1ad191a2152cb0e428615712ec8a4621c30ad4073b1195a2033d4218c95a32b44350c6a21cab464688),
(176, .endScan 0x30785a21cab46468854b2c390a1855c4bb2291886a5961c850c2ae25d9148c4383c2d13235a3234421d590ea4482dea610d584830eca87522416f53086ac421),
(168, .endScan 0x186c2d11955a3234430d85a2346b46468821d0ea594482e5ea0d19440b0e8752ca24172f5068ca241),
(161, .endScan 0xd46c056654d191a2185d850cca9a32344351461738534646884d32c390a1855c4bb229188750e8c2e313464688),
(140, .endScan 0x616e02c79168c8d10),
(138, .endScan 0x617602c68d68c8d10),
(137, .endScan 0x4d32c390a1855c4bb22918870aee02cc8b464688),
(131, .endScan 0x30aee02c393464688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_324_290_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [324]) ++ [290]) t_d584_530_324_290 = true := by
  simp only [t_d584_530_324_290, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_324_289 : Tree := .layer 0x810542075a28cc4393464688 0x12cb0e428615712ec8a46039658721430ab897645230189658721430ab8976452301cb2c390a1855c4bb229180c4b2c390a1855c4bb229180d2cb0e428615712ec8a4603 [(194, .endScan 0x3290cd1a438453dc9328209f5190625c6b4646880bb0626a8d68c8d10d68198394ad191a2183980a7295a32b4421d0e6994482e5ea0d19448231cc0ba295a32b4435a06621cab464688),
(176, .endScan 0xc0e0ed832ad191a2152cb0e428615712ec8a4603a9658721430ab89764523018186af4a8d68c8d10875643a9120b7a984356120c3b2a1d48905bd4c21ab10840c357a1aab464688),
(168, .endScan 0x330b5d4895a3234430d83b6046b4646880bae1a109d68c8d108743a965120b97a83465102c3a1d4b28905cbd41a3289045d9077112b464688),
(162, .endScan 0x5c287ae10a68c8d1016ec1dc214d191a21a8a30b8c69a3234405c33b711134646884d32c390a1855c4bb229180f50e8c2e313464688),
(140, .endScan 0x1a8a1e13545a3234435143c26a8b464688),
(138, .endScan 0x36ba8b022da3234430baa02539b464688),
(137, .endScan 0x36ba8b0265a3234406d750ec08b464688),
(131, .endScan 0x35a28cc4393464688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_324_289_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [324]) ++ [289]) t_d584_530_324_289 = true := by
  simp only [t_d584_530_324_289, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_324_265 : Tree := .layer 0x810542075a28cc3991464688 0x0 [(194, .endScan 0x36a8316635a3234428cf01a546b4646886b40cc3ca528c8d10c34602af4a5195a2198a3317454a3234421d0e6994482e5ea0d194482f01a0d5a94a32b4435a0661cca9464688),
(193, .endScan 0x185c1570674a3234421d0e68499426dea0d90540aca8643530e10f752c406a8321654387a9078a9b6024351d198d740d528c8d10170d5ac23a5191a20f01ab40c97232b4430b82adc1a9464688),
(176, .endScan 0x183cc5a2654a3234430b58d8446b46468801b2b7421d68c8d10875643a9120b7a984356120c3b2a1d48905bd4c21ab10858d85634aa9464688),
(168, .endScan 0x146b830b58ca323442e18563455946468851b20342eba8c8d108743a965120b97a83465102c3a1d4b28905cbd41a3289068d70616b19464688),
(162, .endScan 0x30aee02c791464688616e02ccda28c8d10c2bb80b9c45191a2030d5d730a8a3234430aee02ccd1464688),
(161, .endScan 0x3d6e0298d64646880b75c0671a28c8d10d450f095179191a202eb83d02aca3234435a28cc4c99464688),
(148, .endScan 0x18eac0732b5191a2186a80b1e74a32344063ab01ccad464688),
(145, .endScan 0xb8dc03a9cc8c8d101b5a80af385191a21a8a1e0ea3323234435a28cc3ca1464688),
(140, .endScan 0x1a8a1e0e54723234435143c1ca8e464688),
(138, .endScan 0x185da80e22ea3234406d6a02c799464688),
(134, .endScan 0x6d6a02c39b464688),
(133, .endScan 0x35a28cc38b1464688),
(131, .endScan 0x35a28cc3991464688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_324_265_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [324]) ++ [265]) t_d584_530_324_265 = true := by
  simp only [t_d584_530_324_265, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_324_259 : Tree := .layer 0x810482068ceac0686b464688 0x0 [(194, .endScan 0x1950c86a61c21eea5884150f466b01a535a3234410c861d96a41e62e984c90168642f0ad520f31742c8064bc34602a5cb9195a21466b0129d5a3234421d0e6994482e5ea0d19448233580d4c95a32b4428cd603436b464688),
(193, .endScan 0x32a190d4c3843dd4b100aa1e1d0e68499426dea0d90540a2e0b5d0175a3234430c2568332e4656886740b84c5568c8d10b80d5a18bb1191a20f01ab43196232b4405cc2d7406b464688),
(176, .endScan 0xc6c851a535a3234430b900e1ced46468860ea1b094d68c8d10875643a9120b7a984356120c3b2a1d48905bd4c21ab10858d90a34a6b464688),
(168, .endScan 0x5d9517405b46468851b2034a6b68c8d108743a965120b97a83465102c3a1d4b28905cbd41a3289046b70615c5c464688),
(162, .endScan 0x198b4616629a3234430aee02cc534646886628c2cc6a68c8d10d43c2d18c4d191a2033d40b0ea9a3234433168c2cc53464688),
(161, .endScan 0x2ec30b432d44646886176a282da88c8d10c2d580873ad191a201eca8b01b9a3234430aeac043ab464688),
(148, .endScan 0x19d436b01ad191a2186a866297623234403d9517406b464688),
(145, .endScan 0x5636406a6c68c8d10a33c80c6d8d191a2146ab018d71a3234428ceac06363464688),
(140, .endScan 0x28d5603435b464688),
(138, .endScan 0x1a8c15ce82e23234430bb51502dc464688),
(137, .endScan 0x1eb70ca86623234428ceac0694b464688),
(134, .endScan 0x2ec30b5065c464688),
(133, .endScan 0x28ceac0686b464688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_324_259_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [324]) ++ [259]) t_d584_530_324_259 = true := by
  simp only [t_d584_530_324_259, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_324_194 : Tree := .layer 0x0 0x1d0e2594482e5ea0d194482 [(176, .endScan 0x3b2a1d449085bd4c2b218905d950ea24842dea61590c40aeca875124216f530ac86241),
(161, .endScan 0x742193a865097ab86314250bb290cc521853dcc2312881f3146629d15464688),
(148, .endScan 0xeca435128614f7308c4a261),
(145, .endScan 0x3a10c9d43284bd5c318a102f5a06619ca5464688),
(140, .endScan 0x0),
(137, .endScan 0x6d5302c78d464688),
(133, .endScan 0x6d5062c78d464688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_324_194_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [324]) ++ [194]) t_d584_530_324_194 = true := by
  simp only [t_d584_530_324_194, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_324_193 : Tree := .layer 0x33a05cd03a5464688 0x1d0e24499426dea0d90540a0 [(176, .endScan 0xeca875124216f530ac8604376543a89210b7a985643012bb2a1d449085bd4c2b21810de035686325465688),
(168, .endScan 0x76543a89210b7a985634021bb2a1d449085bd4c2b1a010ee03562629d464688),
(162, .endScan 0x765432a19807ba986051324bb290cc521853dcc2312809f3a05c262d5464688),
(148, .endScan 0x3b290d44a1853dcc2312818f0c256833a5465688),
(140, .endScan 0x28c1eba308d464688),
(134, .endScan 0x30b82ae119d464688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_324_193_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [324]) ++ [193]) t_d584_530_324_193 = true := by
  simp only [t_d584_530_324_193, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_324_176 : Tree := .layer 0x0 0x1d590e60482dea610d58482eca87302416f53086ac421 [(137, .endScan 0x3b2d21cc0905bd4c21ab010c0d93b7460d464688),
(134, .endScan 0x0),
(133, .endScan 0x18d90a34acd464688),
(131, .endScan 0x30798b44395464688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_324_176_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [324]) ++ [176]) t_d584_530_324_176 = true := by
  simp only [t_d584_530_324_176, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_324_168 : Tree := .layer 0x0 0x1d0e6194482e5ea0d19440ae8730ca24172f5068ca241 [(134, .endScan 0x0),
(133, .endScan 0x28d8577408b464688),
(131, .endScan 0x6b7062cc53464688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_324_168_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [324]) ++ [168]) t_d584_530_324_168 = true := by
  simp only [t_d584_530_324_168, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_324_162 : Tree := .layer 0x0 0x0 [(148, .endScan 0xca434f126814f1724a8c261),
(145, .endScan 0x3aa190d34c03cdd40aa019373168c2e2e2464688),
(140, .endScan 0x0),
(137, .endScan 0x30aee02ccca464688),
(133, .endScan 0x33168c2ccca464688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_324_162_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [324]) ++ [162]) t_d584_530_324_162 = true := by
  simp only [t_d584_530_324_162, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_324_161 : Tree := .layer 0x35a28cc4393464688 0x0 [(148, .endScan 0x3290d3c49a053c5c92a3018c5d731a02ab464688),
(140, .endScan 0x35143c26a8b464688),
(138, .endScan 0x5c6e02e71a464688),
(134, .endScan 0x3d6e02e31a464688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_324_161_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [324]) ++ [161]) t_d584_530_324_161 = true := by
  simp only [t_d584_530_324_161, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_324_148 : Tree := .layer 0x0 0x0 [(138, .endScan 0x0),
(137, .endScan 0x3da877408d464688),
(131, .endScan 0x63a861cb95464688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_324_148_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [324]) ++ [148]) t_d584_530_324_148 = true := by
  simp only [t_d584_530_324_148, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_324_145 : Tree := .layer 0x35a28cc3394464688 0x0 [(140, .endScan 0x35143c1ea8c464688),
(138, .endScan 0x28d6e01e29c464688),
(134, .endScan 0x5c6e01ea9c464688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_324_145_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [324]) ++ [145]) t_d584_530_324_145 = true := by
  simp only [t_d584_530_324_145, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_324_140 : Tree := .layer 0x0 0x0 [(131, .endScan 0x35143c1cd51464688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_324_140_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [324]) ++ [140]) t_d584_530_324_140 = true := by
  simp only [t_d584_530_324_140, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_324_138 : Tree := .layer 0x0 0x0 [(133, .endScan 0x6d7515c08b464688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_324_138_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [324]) ++ [138]) t_d584_530_324_138 = true := by
  simp only [t_d584_530_324_138, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_324_137 : Tree := .layer 0x35a28cc3991464688 0x0 [(134, .endScan 0x6d7515c099464688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_324_137_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [324]) ++ [137]) t_d584_530_324_137 = true := by
  simp only [t_d584_530_324_137, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_324_134 : Tree := .layer 0x0 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_324_134_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [324]) ++ [134]) t_d584_530_324_134 = true := by
  simp only [t_d584_530_324_134, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_324_133 : Tree := .layer 0x35a28cc3856464688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_324_133_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [324]) ++ [133]) t_d584_530_324_133 = true := by
  simp only [t_d584_530_324_133, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_324_131 : Tree := .layer 0x35a28cc3872464688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_324_131_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [324]) ++ [131]) t_d584_530_324_131 = true := by
  simp only [t_d584_530_324_131, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_324 : Tree := .layer 0x0 0x10de0499426e29cd905482cb0e428615712ec8a46031961c850c2ae25d9148c42cb0e428615712ec8a4621 [(290, t_d584_530_324_290), (289, t_d584_530_324_289), (265, t_d584_530_324_265), (259, t_d584_530_324_259), (194, t_d584_530_324_194), (193, t_d584_530_324_193), (176, t_d584_530_324_176), (168, t_d584_530_324_168), (162, t_d584_530_324_162), (161, t_d584_530_324_161), (148, t_d584_530_324_148), (145, t_d584_530_324_145), (140, t_d584_530_324_140), (138, t_d584_530_324_138), (137, t_d584_530_324_137), (134, t_d584_530_324_134), (133, t_d584_530_324_133), (131, t_d584_530_324_131)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_324_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [324]) t_d584_530_324 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_d584_530_324_290_ok, t_d584_530_324_289_ok, t_d584_530_324_265_ok, t_d584_530_324_259_ok, t_d584_530_324_194_ok, t_d584_530_324_193_ok, t_d584_530_324_176_ok, t_d584_530_324_168_ok, t_d584_530_324_162_ok, t_d584_530_324_161_ok, t_d584_530_324_148_ok, t_d584_530_324_145_ok, t_d584_530_324_140_ok, t_d584_530_324_138_ok, t_d584_530_324_137_ok, t_d584_530_324_134_ok, t_d584_530_324_133_ok, t_d584_530_324_131_ok, Bool.and_self]

private def t_d584_530_322_304 : Tree := .layer 0x0 0x91256437808a9b74561230a449590de022a6dd15848c22449590de022a6dd15848c3224ac86f011536e8ac24614892b21bc0454dba2b091848796543210ba9786543210b2a1cbc1085c54bab218905950e5e0842e2a5d590c40aca872f04217152eac86241 [(193, .endScan 0x35bb0663b1189a210e873424ca136f506c82a05a36158c63b1189a20ca4334f086150f728ca420743219a56870897ba1645302b2a1cd3c1085c3d4ab2188168cf0ac632c462688),
(168, .endScan 0x33c2e14c762313442e033cc1b2c46268821d0ea594482e5ea0d19440b0e8752ca24172f5068ca241),
(161, .endScan 0x2a449590de022a6dd15848c3a8636a0cae2313443614314cd5c462688290b4d3c218543cda329081c6af514631c462688),
(140, .endScan 0x51b0b58c6388c4d10),
(138, .endScan 0xd5e158d0d88c4d10),
(137, .endScan 0x4d092b21bc0454dba2b091876a0575898c462688),
(133, .endScan 0x6af5158d0c462688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_322_304_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [322]) ++ [304]) t_d584_530_322_304 = true := by
  simp only [t_d584_530_322_304, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_322_289 : Tree := .layer 0x610482075a1c184c6b462688 0x43cb2a19085d4bc32a190850860e5d94262add8c50942ca430f28615172e8c4a207 [(193, .endScan 0x50259b141d68ccd1087439a126509b7a836415028c2d7b050d68c8d10c05af0c64ad189a20ca8643530e10f752c20a865a35c20c5bb1189a20357a818c95a313443015dd21c2b462688),
(176, .endScan 0x2dc067819634626883b2c10d49a053dc4a923018f0d68a0cce34626886d40ae898c68c4d10875643a9120b7a984356120c3b2a1d48905bd4c21ab10846af5146323462688),
(168, .endScan 0x16c033c0aae233344059b51a865c46268851ae1462e388c4d108743a965120b97a83465102c3a1d4b28905cbd41a3289068d709462dc462688),
(162, .endScan 0x1ad0c613531a3134435a18c21ba34626880d7502999c68c4d10c30b9d284ad191a2035176ac88e23134435a18c26363462688),
(148, .endScan 0x662d1a8c5c88c4d10c05b9d1a18d189a21ae02d18c71a313443016bd46323462688),
(145, .endScan 0x6185ba941c68c8d101751a5c438d189a2186173a50b1a3234430c2dce9423464688),
(140, .endScan 0x1351461a98da3134406ba882539b462688),
(138, .endScan 0x1459b01ac2da3134435b00c2e31b462688),
(137, .endScan 0x12d1b01a565a3134435a18d04d4b462688),
(134, .endScan 0x25b80c2b31e462688),
(133, .endScan 0x35a1c184d4b462688),
(131, .endScan 0x35a1c184c6b462688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_322_289_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [322]) ++ [289]) t_d584_530_322_289 = true := by
  simp only [t_d584_530_322_289, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_322_276 : Tree := .layer 0x0 0x2449590de022a6dd09854c3224ac86f011536e84c2a6191256437808a9b742615309224ac86f011536e84c2a6191256437808a9b74261530891256437808a9b74261530a1e5950c842ea5e1950c842ca432f08615172e8c4a261 [(193, .endScan 0x10c86695a1c225ee85908c170e873424ca136f506c82a05d40d583a3b1189a21a8c2c0ce7623134430c2b80acec4656883290cd3c218543dca312881f016bcc632c462688),
(168, .endScan 0xd40bb505c71189a202ed469432e23134410e8752ca24172f5068ca205),
(162, .endScan 0xc057ab1a1b1189a2180b9d6343623134413424ac86f011536e84c2a61),
(161, .endScan 0x4d092b21bc0454dba130a98451b5d4b0e44626884d092b21bc0454dba130a987016bd4631c462688),
(138, .endScan 0x15224ac86f011536e84c2a61),
(137, .endScan 0x4d092b21bc0454dba130a987016e758d0c462688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_322_276_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [322]) ++ [276]) t_d584_530_322_276 = true := by
  simp only [t_d584_530_322_276, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_322_273 : Tree := .layer 0x610482075a1c183c6c462688 0x21e5950c842ea5e1950c842843072eca13156ec62840b [(193, .endScan 0x1a8ae018bd623134421d0e68499426dea0d90540ba8b0618b762313440616b8c1dac4626886a2e10339d88c4d10c29a30c9bb1191a20f0b4418bd62313443515c1862ec462688),
(176, .endScan 0x350c5d902ec4646883a36130acd88c4d10746c30a5cb1189a20ecb087522416f51286ac043875643a9120b7a984356120c3b2a1d48905bd4c21ab1085d1b09852ec462688),
(168, .endScan 0xb70198c5571191a21a822e1734e23234436168a3171c46268843a1d4b28905cbd41a3289075045c2e4dc464688),
(162, .endScan 0x35a18c1ea644626886b4318337488c4d10d68183c6b91189a21a8c250ceae23134435a18c1e364462688),
(161, .endScan 0x35a18c0eb1c4626885181d6e61a88c8d10c28ae0a7671189a218072eb88ae23134435a1c18635c462688),
(148, .endScan 0x1a8706a3176231344350e0d417ac4626882190cd43ab04c3dd0a31812f50e0d462ec462688),
(140, .endScan 0x1eb70b826623234435a20c1e35c462688),
(138, .endScan 0x2ea34af02e2313443014dd5661c464688),
(137, .endScan 0x1ad0c60f58623134435a18d03d4c462688),
(134, .endScan 0x35a1c01e374462688),
(133, .endScan 0x35a1c183d4c462688),
(131, .endScan 0x30a1cb85c5c462688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_322_273_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [322]) ++ [273]) t_d584_530_322_273 = true := by
  simp only [t_d584_530_322_273, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_322_268 : Tree := .layer 0x0 0x10f2ca86421752f0ca86421 [(193, .endScan 0x3016e51e0e946468843a1cd093284dbd41b20a817015e63192d462688602dca661d28c8d10a30d7409ba5191a2035d4318c95a3134425186b818eb462688),
(176, .endScan 0x6145da831c68c4d10a3616b1a18d189a20c350eb13195189a210eac87522416f53086ac241),
(168, .endScan 0x2ed465438ca3234406b70ba069946468821d0ea594482e5ea0d19440b0e8752ca24172f5068ca241),
(162, .endScan 0x28bb01a56634626880b760358cc68c4d10c30b2acc465195a20),
(161, .endScan 0xd750253a368c4d10185bae0e345191a2146d4518c8da3134406ba882539b462688),
(148, .endScan 0x51b5160c5c68c4d10d40d6b1a18d189a2086f13424ca136f146c82a41),
(145, .endScan 0xc3096bc8385195a2180b7675070a3234435a20c1e363462688),
(138, .endScan 0xc2dd5e11328c8d10),
(137, .endScan 0x35d4070e95a3134405ba60358cb462688),
(134, .endScan 0x0),
(133, .endScan 0x28ba6034acb462688),
(131, .endScan 0x28ba6034a5b462688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_322_268_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [322]) ++ [268]) t_d584_530_322_268 = true := by
  simp only [t_d584_530_322_268, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_322_265 : Tree := .layer 0x610482075a18d039a9462688 0x10f2ca86421752f0ca86421 [(193, .endScan 0x864352cb0e112f74c26084b87439a126509b7a83641502a109d4b2c3844bd5b098212f016e6c69294626882190d4b2c3844bdd309822950de26994482e5e28d19440bb502b62694a3134425198d708e9462688),
(176, .endScan 0x18562ed4470a3134406af51588664626885d40d7031c68c4d10875643a9120b7a984356120c3b2a1d48905bd4c21ab10876a057589a1462688),
(168, .endScan 0x146a33b828ca3234405c2e6358994646885b80c3476328c4d108743a965120b97a83465102c3a1d4b28905cbd41a3289045c2e635519464688),
(162, .endScan 0x35a18c1ca664626880b760358dc28c4d10c3076544479195a2146b85c1c8ca3134435a18c1c366462688),
(161, .endScan 0x16cd80c6b8d189a208624cb34f010f374602ca859a8170d1ba5189a202dd83d448ca3134435a18d04d59462688),
(148, .endScan 0x1aba3694385189a2186b4581e70a313443016e758d21462688),
(145, .endScan 0x186065ad073232b4410de268499426de28d90540bad0340f570a3134435a18d03d61462688),
(140, .endScan 0x1751060f4aca3134405ba60358d9462688),
(138, .endScan 0x1768050f42ea3134406b85825799462688),
(134, .endScan 0x25b80c3531b462688),
(133, .endScan 0x30a3570398d462688),
(131, .endScan 0x35a18d039a9462688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_322_265_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [322]) ++ [265]) t_d584_530_322_265 = true := by
  simp only [t_d584_530_322_265, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_322_261 : Tree := .layer 0x610482075a1c1839a9462688 0x10f2ca86421752f0ca86421 [(193, .endScan 0x32a190d4c3843dd4b0812a1e1d0e68499426dea0d90540b5883558435a333443016bcc6929462688602bb94c1d28c8d10a351a681ba5189a20357a863494a3134425198d702ec462688),
(176, .endScan 0x18562ed41722313442ea06b838e14626886d40aeb18c88c4d10875643a9120b7a984356120c3b2a1d48905bd4c21ab10846af5158d21462688),
(168, .endScan 0x2e806b7031b4626885a36026ae328c4d108743a965120b97a83465102c3a1d4b28905cbd41a328906dc0683435b462688),
(162, .endScan 0x35a18c1cba14626885176034adc28c4d10c3076558465195a2146b85c1c8ca3134435a18c1cd61462688),
(161, .endScan 0x6b84a23ce94626885d6018635c68c4d101aca30d5b85189a21a8c1dd448ca3134435a1c184d59462688),
(148, .endScan 0x776a34a1c28c4d10c05af562685189a21ae02d63470a313443016bd58d21462688),
(145, .endScan 0x6185baa61c28c8d101751a578385189a21ad1060f570a3134435a1c183d61462688),
(140, .endScan 0x1351460f58ca3134428ba6034ad9462688),
(138, .endScan 0x35b00c1dd19462688),
(137, .endScan 0x12d1b00f56623134430a357039a9462688),
(134, .endScan 0x6b84a2c799462688),
(131, .endScan 0x35a1c1839a9462688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_322_261_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [322]) ++ [261]) t_d584_530_322_261 = true := by
  simp only [t_d584_530_322_261, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_322_193 : Tree := .layer 0x25198d7031d462688 0x1d0e24499426dea0d90540a0 [(176, .endScan 0xeca875124216f530ac8604376543a89210b7a985643012bb2a1d449085bd4c2b21810c6af50c6325462688),
(168, .endScan 0x76543a89210b7a985634021bb2a1d449085bd4c2b1a010e8d469a02dd462688),
(162, .endScan 0x765432a19807ba986051324bb290cc521853dcc2312809f015dca621d464688),
(148, .endScan 0x3b290d44a1853dcc2312818f016bcc6325462688),
(140, .endScan 0x2b186ba04cd464688),
(134, .endScan 0x2818eae641d464688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_322_193_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [322]) ++ [193]) t_d584_530_322_193 = true := by
  simp only [t_d584_530_322_193, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_322_176 : Tree := .layer 0x0 0x1d590e60482dea610d58482eca87302416f53086ac421 [(137, .endScan 0x3b2d21cc0905bd4c21ab010f6a0575898c462688),
(134, .endScan 0x0),
(133, .endScan 0x6af5158d0c462688),
(131, .endScan 0x30ac5da831c462688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_322_176_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [322]) ++ [176]) t_d584_530_322_176 = true := by
  simp only [t_d584_530_322_176, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_322_168 : Tree := .layer 0x0 0x1d0e6194482e5ea0d19440ae8730ca24172f5068ca241 [(134, .endScan 0x0),
(133, .endScan 0x2dc06834acb462688),
(131, .endScan 0x28d467702a3464688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_322_168_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [322]) ++ [168]) t_d584_530_322_168 = true := by
  simp only [t_d584_530_322_168, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_322_162 : Tree := .layer 0x0 0x0 [(148, .endScan 0xeca435126814f7304a8c261),
(145, .endScan 0x3aa190d34c03cdd40aa019370c1d956223465688),
(140, .endScan 0x0),
(137, .endScan 0x35a18c1c374462688),
(133, .endScan 0x35a18c1cd4c462688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_322_162_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [322]) ++ [162]) t_d584_530_322_162 = true := by
  simp only [t_d584_530_322_162, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_322_161 : Tree := .layer 0x35a1c184c6b462688 0x0 [(148, .endScan 0x3b290d449a053dcc12a3018f016bd46323462688),
(140, .endScan 0x6b28c352dc462688),
(138, .endScan 0x2eb00c3175c462688),
(134, .endScan 0x5b3603335c462688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_322_161_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [322]) ++ [161]) t_d584_530_322_161 = true := by
  simp only [t_d584_530_322_161, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_322_148 : Tree := .layer 0x0 0x0 [(138, .endScan 0x0),
(137, .endScan 0x3016e758d0c462688),
(131, .endScan 0x33168d60c5c462688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_322_148_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [322]) ++ [148]) t_d584_530_322_148 = true := by
  simp only [t_d584_530_322_148, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_322_145 : Tree := .layer 0x35a1c183c6c462688 0x0 [(140, .endScan 0x35a20c1e35c462688),
(138, .endScan 0x3014dd5661c464688),
(134, .endScan 0x30c0cb5e41c465688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_322_145_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [322]) ++ [145]) t_d584_530_322_145 = true := by
  simp only [t_d584_530_322_145, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_322_140 : Tree := .layer 0x0 0x0 [(131, .endScan 0x26a28c1ea63462688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_322_140_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [322]) ++ [140]) t_d584_530_322_140 = true := by
  simp only [t_d584_530_322_140, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_322_138 : Tree := .layer 0x0 0x0 [(133, .endScan 0x28b3601eb0b462688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_322_138_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [322]) ++ [138]) t_d584_530_322_138 = true := by
  simp only [t_d584_530_322_138, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_322_137 : Tree := .layer 0x35a18d039a9462688 0x0 [(134, .endScan 0x25a3601e959462688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_322_137_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [322]) ++ [137]) t_d584_530_322_137 = true := by
  simp only [t_d584_530_322_137, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_322_134 : Tree := .layer 0x0 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_322_134_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [322]) ++ [134]) t_d584_530_322_134 = true := by
  simp only [t_d584_530_322_134, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_322_133 : Tree := .layer 0x35a1c1839a9462688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_322_133_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [322]) ++ [133]) t_d584_530_322_133 = true := by
  simp only [t_d584_530_322_133, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_322_131 : Tree := .layer 0x35a1c18398d462688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_322_131_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [322]) ++ [131]) t_d584_530_322_131 = true := by
  simp only [t_d584_530_322_131, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_322 : Tree := .layer 0x0 0xf0ca86421752f0ca86421010de194482e629cd194482 [(304, t_d584_530_322_304), (289, t_d584_530_322_289), (276, t_d584_530_322_276), (273, t_d584_530_322_273), (268, t_d584_530_322_268), (265, t_d584_530_322_265), (261, t_d584_530_322_261), (193, t_d584_530_322_193), (176, t_d584_530_322_176), (168, t_d584_530_322_168), (162, t_d584_530_322_162), (161, t_d584_530_322_161), (148, t_d584_530_322_148), (145, t_d584_530_322_145), (140, t_d584_530_322_140), (138, t_d584_530_322_138), (137, t_d584_530_322_137), (134, t_d584_530_322_134), (133, t_d584_530_322_133), (131, t_d584_530_322_131)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_322_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [322]) t_d584_530_322 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_d584_530_322_304_ok, t_d584_530_322_289_ok, t_d584_530_322_276_ok, t_d584_530_322_273_ok, t_d584_530_322_268_ok, t_d584_530_322_265_ok, t_d584_530_322_261_ok, t_d584_530_322_193_ok, t_d584_530_322_176_ok, t_d584_530_322_168_ok, t_d584_530_322_162_ok, t_d584_530_322_161_ok, t_d584_530_322_148_ok, t_d584_530_322_145_ok, t_d584_530_322_140_ok, t_d584_530_322_138_ok, t_d584_530_322_137_ok, t_d584_530_322_134_ok, t_d584_530_322_133_ok, t_d584_530_322_131_ok, Bool.and_self]

private def t_d584_530_321_304 : Tree := .layer 0x4104c2058bb50f0a64462688 0x10f2ca86421752f0ca864218796543210ba9786543210b2a1cbc1085c54bab21810d950e5e0842e2a5d590c04aca872f04217152eac86043 [(168, .endScan 0x35b83a318e23134406b7094665c4626880d6e1462e388c4d106543a978210b87a95643021b29a54bc1085c3d4ab21810c6b709462dc462688),
(162, .endScan 0x2e7a8a342e23134430d68943c5c4626880bb514670b88c4d1065219a437808a7b94560213ab094d3c218543dca329009c5cf514631c462688),
(161, .endScan 0x35d5dc4471189a21a8383a34ae2313443518574685c4626883290cd3c218543dca329018f0a750c5d1c462688),
(148, .endScan 0x31b5130a5d88c4d10c0e15d1a3b1189a2146c2605d7623134418da878532c462688),
(145, .endScan 0x3a3617031d88c4d10146d662c3b1189a21a8c2b634362313441d1b0af032c462688),
(140, .endScan 0x185c2ba1e8623134430b85743d0c462688),
(138, .endScan 0x1750346352e23134428bb098175c462688),
(137, .endScan 0xc5da8c0c7623134418bb50f032c462688),
(134, .endScan 0x18bb518531c462688),
(133, .endScan 0x18bb50f0b0c462688),
(131, .endScan 0x18bb50f0a64462688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_321_304_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [321]) ++ [304]) t_d584_530_321_304 = true := by
  simp only [t_d584_530_321_304, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_321_296 : Tree := .layer 0x6109020809ae0a6a5b465688 0x4397865120b987a3465102a1cbc328905cc3d1a32881408796543210ba9786543210c3cb2a19085d4bc32a19085950e5e0842e2a5d58d0086ca872f04217152eac68043 [(176, .endScan 0x6b709462e34626883b2c10d49a053dc4a923018dd96086a4d029ee2549184c2ca8752f042170f52ac68043943a7865120b987a3465102b29a54bc1085c3d4ab1a010c6b709462e3462688),
(162, .endScan 0x61750c4b8a68c8d10943a7865120b987a3465102dc05930ace68c4d10a35c18c6c4d191a2185c18b8c95a3134430ba8625393464688),
(161, .endScan 0x9ae1a96a34656884a1d3c328905cc3d1a328815950ea485e022dea54d81087b0a3414bb1a313442dc30b062e3462688),
(148, .endScan 0x51b4170a5c68c4d10943a7865120b987a3465102ca1d3c328905cc3d1a3288168d85781b23462688),
(145, .endScan 0x1683a019d51a33344250e9e194482e61e8d19440ba8c2ca3331a313442d074086763466688),
(140, .endScan 0x1701ac98565a313442e035930acb462688),
(134, .endScan 0x28d6e0262d3464688),
(133, .endScan 0x9ae0a6acb465688),
(131, .endScan 0x9ae0a6a5b465688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_321_296_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [321]) ++ [296]) t_d584_530_321_296 = true := by
  simp only [t_d584_530_321_296, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_321_290 : Tree := .layer 0x410502070b30add234462688 0x8796543210ba9786543210c3cb2a19085d4bc32a19085950ca461c22ea5d8144c92ca430f28615172e8c4a027 [(176, .endScan 0xa2ec2605d8d189a202e7a8a3431a313441d96086a4d029ee2549184c30eac87522416f53086ac043875643a9120b7a984356120c3b2a1d48905bd4c21ab10845cf5146323462688),
(168, .endScan 0x168d8318cae23134428d70626a5c462688518e1858eb88c4d108743a965120b97a83465102c3a1d4b28905cbd41a3289068d7062635c462688),
(161, .endScan 0x30b30a19cec4626880c25bb161d88c4d101ae15d13171189a2180b5eb888e23134406b88ae899c462688),
(148, .endScan 0x662d1a8c5c88c4d10a2ed460e18d189a2028daea587223134428bb5181723462688),
(145, .endScan 0x6b41198d5c88c4d10a063aeac391189a21ad0340f531a3134435a18d01d63462688),
(140, .endScan 0x35c2bb18c623134406b8576318c462688),
(138, .endScan 0x28c757708e2313442818eba561c462688),
(137, .endScan 0x1859857466623134430b30add18c462688),
(134, .endScan 0x30b30ae919c462688),
(133, .endScan 0x33a30aec18c462688),
(131, .endScan 0x30b30add234462688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_321_290_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [321]) ++ [290]) t_d584_530_321_290 = true := by
  simp only [t_d584_530_321_290, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_321_276 : Tree := .layer 0x410542068d6e618c64462688 0x43cb2a19085d4bc32a190861e5950c842ea5e1950c842ca432f08615172e8c4a063 [(176, .endScan 0x18da0b852ec4626883290d4bc218543dca312818d944aa5e10c2a1ee5189404f0eac87522416f53086ac043875643a9120b7a984356120c3b2a1d48905bd4c21ab10846b730c632c462688),
(168, .endScan 0xd4615d07471189a202ed28d432e23134428da0c2975c46268843a1d4b28905cbd41a3288168d85781b1c462688),
(162, .endScan 0x28bb518385c4626885176a3070b88c4d10a2ea3066671189a2028d85c5cae23134428bb518171c462688),
(161, .endScan 0x674614631d88c4d10c35b002f3b1189a2146b981ac2e23134428d6e60631c462688),
(145, .endScan 0x3290d4a1bc0453dca130289c51b4b8b0ec4626883290d4a1bc0453dca130298c5c6e0de12c462688),
(140, .endScan 0x146b986358623134428d730c6b0c462688),
(138, .endScan 0x1a8d857442e23134428bb418175c462688),
(137, .endScan 0x186a2e7446623134428d6e618334462688),
(134, .endScan 0x2ea30ac1d1c462688),
(133, .endScan 0x28d6e618d0c462688),
(131, .endScan 0x28d6e618c64462688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_321_276_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [321]) ++ [276]) t_d584_530_321_276 = true := by
  simp only [t_d584_530_321_276, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_321_268 : Tree := .layer 0x410442060b86addc21462688 0x21e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(176, .endScan 0x185c2ca0e71a3134430b857439a14626886170b43d1c28c4d10875643a9120b7a984356021c3ab21d48905bd4c21ab09070b85743d21462688),
(168, .endScan 0x106c2ad438ca32b4405da51a87194626880d46b7071328c8d108743a965120b97a83465102c3a1d4b28905cbd41a328906e035930ad9462688),
(162, .endScan 0x6b83928ce94626880d70aec19c28c4d10d681a07ac65189a2145d4605c8f23134406b857631a1462688),
(161, .endScan 0xd7096319d28c4d10185d66ac385189a2146b981ac8ca3134420b86aee119462688),
(148, .endScan 0x146b30c2971a3134428d730c59a14626883a1c4d093284dbc51b20a9068d730c6b21462688),
(145, .endScan 0x35a04cc6ae146268821bc4d093284dbc51b20a8175a04786761462688),
(138, .endScan 0x30b667a88ca31344251b0ba8719462688),
(137, .endScan 0x145c1ed058ca3134406b03bae119462688),
(134, .endScan 0x20b86aee119462688),
(133, .endScan 0x5b83d34159462688),
(131, .endScan 0x20b86addc21462688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_321_268_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [321]) ++ [268]) t_d584_530_321_268 = true := by
  simp only [t_d584_530_321_268, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_321_262 : Tree := .layer 0x410542068b30d5e223462688 0x21e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(176, .endScan 0x31adc28c5c88c4d1062ed461618d189a210eac87522416f53086ac043875643a9120b7a984356120c3b2a1d48905bd4c21ab10858bb5185323462688),
(168, .endScan 0x20d6e14631b46268841adc05d0b68c4d108743a965120b97a83465102c3a1d4b28905cbd41a3289060d6e02e31b462688),
(162, .endScan 0x19d185b0631a3134430b30ae8c634626880d70b6318c68c4d10d686303ac71189a2198b80b8c95a3134430b30ae91a3462688),
(161, .endScan 0x6146d6961c88c4d1082e1adc216d189a21462351ac8da3134428b30d7111b462688),
(148, .endScan 0x51a89b066c68c4d10ba8c2b1a18d189a2145c33c44b1a313442ea30ac1d23462688),
(145, .endScan 0xc05daba4391189a21ad02663531a3134435a08998d63462688),
(140, .endScan 0x105c3577085a3134420b86aee10b462688),
(138, .endScan 0x35c357282e23134430176ae521c462688),
(137, .endScan 0x28b30d5e10b462688),
(133, .endScan 0x23b80d68d0b462688),
(131, .endScan 0x28b30d5e223462688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_321_262_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [321]) ++ [262]) t_d584_530_321_262 = true := by
  simp only [t_d584_530_321_262, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_321_176 : Tree := .layer 0x18bb50f0a64462688 0x3ab21cc0905bd4c21ab010dd590e60482dea610d58482eca87302416f53086ac421 [(134, .endScan 0x18bb518531c462688),
(133, .endScan 0x18bb50f0b0c462688),
(131, .endScan 0x30af0b2839c462688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_321_176_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [321]) ++ [176]) t_d584_530_321_176 = true := by
  simp only [t_d584_530_321_176, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_321_168 : Tree := .layer 0x9ae0a6a5b465688 0x1d0e6194482e5ea0d19440ae8730ca24172f5068ca241 [(134, .endScan 0x309ac029793465688),
(133, .endScan 0x9ae0a6acb465688),
(131, .endScan 0x30bb0aa82e3464688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_321_168_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [321]) ++ [168]) t_d584_530_321_168 = true := by
  simp only [t_d584_530_321_168, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_321_162 : Tree := .layer 0x30b30add234462688 0x0 [(148, .endScan 0x3b290d449a053dcc12a309868bb5181723462688),
(145, .endScan 0x3aa190d34c03cdd40aa019375a18d01d63462688),
(140, .endScan 0x6b8576318c462688),
(137, .endScan 0x30b30add18c462688),
(133, .endScan 0x33a30aec18c462688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_321_162_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [321]) ++ [162]) t_d584_530_321_162 = true := by
  simp only [t_d584_530_321_162, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_321_161 : Tree := .layer 0x28b30d5e223462688 0x0 [(148, .endScan 0x3b290d449a053dcc12a3018e8d6e606323462688),
(140, .endScan 0x20b86aee10b462688),
(138, .endScan 0x30a36b2961c462688),
(134, .endScan 0x23b80d4631d462688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_321_161_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [321]) ++ [161]) t_d584_530_321_161 = true := by
  simp only [t_d584_530_321_161, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_321_148 : Tree := .layer 0x28d6e618c64462688 0x0 [(138, .endScan 0x28bb418175c462688),
(137, .endScan 0x28d6e618334462688),
(131, .endScan 0x2b1b4170a5c462688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_321_148_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [321]) ++ [148]) t_d584_530_321_148 = true := by
  simp only [t_d584_530_321_148, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_321_145 : Tree := .layer 0x30a18975c5c462688 0x0 [(140, .endScan 0x35a0478674c462688),
(138, .endScan 0x3014d9ae61c462688),
(134, .endScan 0x35a08998d5c462688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_321_145_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [321]) ++ [145]) t_d584_530_321_145 = true := by
  simp only [t_d584_530_321_145, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_321_140 : Tree := .layer 0x20b86addc21462688 0x0 [(131, .endScan 0x20b86addc21462688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_321_140_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [321]) ++ [140]) t_d584_530_321_140 = true := by
  simp only [t_d584_530_321_140, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_321_138 : Tree := .layer 0x25a30d1e06b462688 0x0 [(133, .endScan 0x25a30d1e14b462688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_321_138_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [321]) ++ [138]) t_d584_530_321_138 = true := by
  simp only [t_d584_530_321_138, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_321_137 : Tree := .layer 0x28b30d5bc21462688 0x0 [(134, .endScan 0x28b30d5e119462688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_321_137_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [321]) ++ [137]) t_d584_530_321_137 = true := by
  simp only [t_d584_530_321_137, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_321_134 : Tree := .layer 0x28b30d5e223462688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_321_134_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [321]) ++ [134]) t_d584_530_321_134 = true := by
  simp only [t_d584_530_321_134, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_321_133 : Tree := .layer 0x23b80d5d1a1462688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_321_133_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [321]) ++ [133]) t_d584_530_321_133 = true := by
  simp only [t_d584_530_321_133, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_321_131 : Tree := .layer 0x28b30d5bc44462688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_321_131_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [321]) ++ [131]) t_d584_530_321_131 = true := by
  simp only [t_d584_530_321_131, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_321 : Tree := .layer 0x0 0xf0ca86421752f0ca86421786543210ba978654321090de0499426e29cd90540a0 [(304, t_d584_530_321_304), (296, t_d584_530_321_296), (290, t_d584_530_321_290), (276, t_d584_530_321_276), (268, t_d584_530_321_268), (262, t_d584_530_321_262), (176, t_d584_530_321_176), (168, t_d584_530_321_168), (162, t_d584_530_321_162), (161, t_d584_530_321_161), (148, t_d584_530_321_148), (145, t_d584_530_321_145), (140, t_d584_530_321_140), (138, t_d584_530_321_138), (137, t_d584_530_321_137), (134, t_d584_530_321_134), (133, t_d584_530_321_133), (131, t_d584_530_321_131)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_321_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [321]) t_d584_530_321 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_d584_530_321_304_ok, t_d584_530_321_296_ok, t_d584_530_321_290_ok, t_d584_530_321_276_ok, t_d584_530_321_268_ok, t_d584_530_321_262_ok, t_d584_530_321_176_ok, t_d584_530_321_168_ok, t_d584_530_321_162_ok, t_d584_530_321_161_ok, t_d584_530_321_148_ok, t_d584_530_321_145_ok, t_d584_530_321_140_ok, t_d584_530_321_138_ok, t_d584_530_321_137_ok, t_d584_530_321_134_ok, t_d584_530_321_133_ok, t_d584_530_321_131_ok, Bool.and_self]

private def t_d584_530_304_262 : Tree := .layer 0x0 0x1964861cd02a2de549184c2cb2430e681516f2a48c2616592187340a8b795246130c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(148, .endScan 0x6070aa87a570c4d10c0e1551a3ae189a20),
(145, .endScan 0xb81190ce3b6189a21a8c2a63435c3134435070a98d2b862688),
(140, .endScan 0xd45d7071170c4d10),
(138, .endScan 0x6b821a870d70c4d10),
(137, .endScan 0x30a70aa8d1b862688),
(133, .endScan 0x30a70aa8733862688),
(131, .endScan 0x30a70aa87a3862688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_304_262_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [304]) ++ [262]) t_d584_530_304_262 = true := by
  simp only [t_d584_530_304_262, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_304_261 : Tree := .layer 0x610482070ad51b3161862688 0x1964861cd02a2de549180c6cb2430e681516f2a48c0636592187340a8b795246031c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(148, .endScan 0x60d51b316530c4d1065a92187340a8b795246031c3a1cd093284dbd41b20a90706a8d98b29862688),
(145, .endScan 0x1a8685cc4d4c3134421d0e68499426dea0d90540ba842ecc474c31344350d0bb3129862688),
(140, .endScan 0x185546cc58cc3134430aa8d98b19862688),
(138, .endScan 0xbae998a99862688),
(137, .endScan 0x1856a8cc4d4c3134430ad51b3129862688),
(134, .endScan 0x30ad5198b31862688),
(131, .endScan 0x30ad51b3161862688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_304_261_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [304]) ++ [261]) t_d584_530_304_261 = true := by
  simp only [t_d584_530_304_261, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_304_259 : Tree := .layer 0x610502070af512b072862688 0x43cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(168, .endScan 0x6b467a831a8626880d68da82e350c4d108743a965120b97a83465102c3a1d4b28905cbd41a3289046b469a82da862688),
(162, .endScan 0x1ae02cd432d43134435c059a865a8626886168da870b50c4d10654321a987087ba95410632b2909a43d483c55ca8a1031f5c059a82da862688),
(161, .endScan 0xba819d18c6a189a2185784b81ad4313443502bda885a86268832909a43d483c55ca8210b1f0d750e831a862688),
(148, .endScan 0x30758da886a86268843a1cd093284dbd41b20a90707a89583aa862688),
(145, .endScan 0xe8da818c7543134421d0e68499426dea0d90540ba8d440ce75431344350f51033aa862688),
(140, .endScan 0x30b58da870a862688),
(138, .endScan 0x175034ac62d43134428bb09702da862688),
(137, .endScan 0xc5da8b846543134430af512b18a862688),
(134, .endScan 0x18bb517031a862688),
(133, .endScan 0x30af512b072862688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_304_259_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [304]) ++ [259]) t_d584_530_304_259 = true := by
  simp only [t_d584_530_304_259, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_304_168 : Tree := .layer 0x0 0x1d0e6194482e5ea0d19440ae8730ca24172f5068ca241 [(134, .endScan 0x0),
(133, .endScan 0x6b467a82a3862688),
(131, .endScan 0x6b469a82d3862688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_304_168_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [304]) ++ [168]) t_d584_530_304_168 = true := by
  simp only [t_d584_530_304_168, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_304_162 : Tree := .layer 0x0 0x0 [(148, .endScan 0xeca435126814f7304a8c261),
(145, .endScan 0x3aa190d34c03cdd40aa0193761688817ab862688),
(140, .endScan 0x0),
(137, .endScan 0x30d688a878b862688),
(133, .endScan 0x5cf50a8d0b862688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_304_162_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [304]) ++ [162]) t_d584_530_304_162 = true := by
  simp only [t_d584_530_304_162, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_304_161 : Tree := .layer 0xbae730a53862688 0x0 [(148, .endScan 0x3b290d449a053dcc12a3018c0d739852ab862688),
(140, .endScan 0x3502bda888b862688),
(138, .endScan 0x350706a8d2b862688),
(134, .endScan 0xbae7852a3862688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_304_161_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [304]) ++ [161]) t_d584_530_304_161 = true := by
  simp only [t_d584_530_304_161, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_304_148 : Tree := .layer 0x0 0xe871224ca136f506c82a41 [(137, .endScan 0x30758da888d862688),
(131, .endScan 0x307a8958395862688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_304_148_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [304]) ++ [148]) t_d584_530_304_148 = true := by
  simp only [t_d584_530_304_148, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_304_145 : Tree := .layer 0x350f511039d862688 0x1d0e24499426dea0d90540a [(140, .endScan 0x3502bd9888d862688),
(134, .endScan 0x35070a98d1d862688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_304_145_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [304]) ++ [145]) t_d584_530_304_145 = true := by
  simp only [t_d584_530_304_145, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_304_140 : Tree := .layer 0x0 0x0 [(131, .endScan 0x30b58da8711862688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_304_140_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [304]) ++ [140]) t_d584_530_304_140 = true := by
  simp only [t_d584_530_304_140, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_304_138 : Tree := .layer 0x0 0x0 [(133, .endScan 0xbae998a8b862688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_304_138_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [304]) ++ [138]) t_d584_530_304_138 = true := by
  simp only [t_d584_530_304_138, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_304_137 : Tree := .layer 0x28bae0f3111862688 0x0 [(134, .endScan 0x30a75098d1d862688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_304_137_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [304]) ++ [137]) t_d584_530_304_137 = true := by
  simp only [t_d584_530_304_137, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_304_134 : Tree := .layer 0x0 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_304_134_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [304]) ++ [134]) t_d584_530_304_134 = true := by
  simp only [t_d584_530_304_134, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_304_133 : Tree := .layer 0xbae733151862688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_304_133_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [304]) ++ [133]) t_d584_530_304_133 = true := by
  simp only [t_d584_530_304_133, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_304_131 : Tree := .layer 0xbae73314a862688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_304_131_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [304]) ++ [131]) t_d584_530_304_131 = true := by
  simp only [t_d584_530_304_131, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_304 : Tree := .layer 0x0 0xf0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a190842b21c38905c54ba1ab010d590e1c482e2a5d0d58482ca870e2417152e86ac421 [(262, t_d584_530_304_262), (261, t_d584_530_304_261), (259, t_d584_530_304_259), (168, t_d584_530_304_168), (162, t_d584_530_304_162), (161, t_d584_530_304_161), (148, t_d584_530_304_148), (145, t_d584_530_304_145), (140, t_d584_530_304_140), (138, t_d584_530_304_138), (137, t_d584_530_304_137), (134, t_d584_530_304_134), (133, t_d584_530_304_133), (131, t_d584_530_304_131)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_304_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [304]) t_d584_530_304 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_d584_530_304_262_ok, t_d584_530_304_261_ok, t_d584_530_304_259_ok, t_d584_530_304_168_ok, t_d584_530_304_162_ok, t_d584_530_304_161_ok, t_d584_530_304_148_ok, t_d584_530_304_145_ok, t_d584_530_304_140_ok, t_d584_530_304_138_ok, t_d584_530_304_137_ok, t_d584_530_304_134_ok, t_d584_530_304_133_ok, t_d584_530_304_131_ok, Bool.and_self]

private def t_d584_530_296_262 : Tree := .layer 0x0 0x8796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(162, .endScan 0x41ae17029d8cc4d10d854288f1b1989a20ca8643530e10f752a624c81a31c28c9c55991a20),
(161, .endScan 0x6d009462ea4ccad10d8096c0f149995a2146d0214b9ab31344361550297a4662688),
(148, .endScan 0x51b41702d4acc4d10a3682e0d195989a210e873424ca136f506c82a41),
(145, .endScan 0x21d0e68499426dea0d90540b46c2ac2b31332344361551417a4662688),
(140, .endScan 0x6c04b540f14ccad10),
(138, .endScan 0x6d00950ccd4ccad10),
(137, .endScan 0x3615514478c662688),
(133, .endScan 0x20d7517029c662688),
(131, .endScan 0x361551442f4662688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_296_262_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [296]) ++ [262]) t_d584_530_296_262 = true := by
  simp only [t_d584_530_296_262, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_296_261 : Tree := .layer 0x4104c207616c0d0a74662688 0x8796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(162, .endScan 0x36168685c646626886a05dac0ca4cc8d10ab01ae15c45991a202ec189aa94b31344361686853a4662688),
(161, .endScan 0x835b86053b1989a21b5083a34a8b323441950c86a61c21eea54c099062ed2858394b3134420d6e0f02ac662688),
(148, .endScan 0x2e1abd2850b3134428d707a056166268843a1cd093284dbd41b20a9045c357a50a1662688),
(145, .endScan 0x146ab0c0d7133234421d0e68499426dea0d90540a2e5a8d433133234428d560f0362664688),
(140, .endScan 0x2e5a8d606533234405cb51ac0ca664688),
(138, .endScan 0x5c561ac0ea664688),
(137, .endScan 0x1b0b6042e663313443616c0d0b8c662688),
(134, .endScan 0x3616c08539c662688),
(131, .endScan 0x3616c0d0a74662688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_296_261_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [296]) ++ [261]) t_d584_530_296_261 = true := by
  simp only [t_d584_530_296_261, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_296_259 : Tree := .layer 0x61050207096c1b505a662688 0x8796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(162, .endScan 0x612d1b505c4cc4d10654321a987087ba95310642ea05dac0cc4cc4d10c2ec2505ca9989a202ec189a99533134430968da82e2662688),
(161, .endScan 0xc25d4507389989a20ca8643530e10f752a602c85a86165c1989999a21a812ec0b953313443096c1b02ea662688),
(148, .endScan 0x28d707a0a6266268843a1cd093284dbd41b20a906e035760c62662688),
(145, .endScan 0x146ba0a317133134421d0e68499426dea0d90540a2e1acd433133134436a05d282e2662688),
(140, .endScan 0x28d859740ca662688),
(138, .endScan 0x1b5023a263533134436a04744c6a662688),
(137, .endScan 0x184ba8b06653313443096c1b50ca662688),
(134, .endScan 0x3097516039a662688),
(133, .endScan 0x3096c1b505a662688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_296_259_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [296]) ++ [259]) t_d584_530_296_259 = true := by
  simp only [t_d584_530_296_259, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_296_162 : Tree := .layer 0x0 0x0 [(148, .endScan 0xeca435126814f7304a8c261),
(145, .endScan 0x3aa190d34c03cdd40aa01936ac06b852e2664688),
(140, .endScan 0x0),
(137, .endScan 0x30968da868c662688),
(133, .endScan 0x30968da829c662688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_296_162_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [296]) ++ [162]) t_d584_530_296_162 = true := by
  simp only [t_d584_530_296_162, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_296_161 : Tree := .layer 0x3096c1b02d5662688 0x0 [(148, .endScan 0x3b290d449a053dcc12a3018f5025d816a5662688),
(140, .endScan 0x30b85560cca664688),
(138, .endScan 0x36a1074632a664688),
(134, .endScan 0x30975141c9c662688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_296_161_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [296]) ++ [161]) t_d584_530_296_161 = true := by
  simp only [t_d584_530_296_161, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_296_148 : Tree := .layer 0x0 0xe871224ca136f506c82a41 [(137, .endScan 0x28d707a0a8c662688),
(131, .endScan 0x28d707a0a54662688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_296_148_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [296]) ++ [148]) t_d584_530_296_148 = true := by
  simp only [t_d584_530_296_148, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_296_145 : Tree := .layer 0x321750e8394664688 0x1d0e24499426dea0d90540a [(140, .endScan 0x5c359a868c662688),
(134, .endScan 0x32175141c9c664688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_296_145_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [296]) ++ [145]) t_d584_530_296_145 = true := by
  simp only [t_d584_530_296_145, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_296_140 : Tree := .layer 0x0 0x0 [(131, .endScan 0x5c359ac0d1662688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_296_140_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [296]) ++ [140]) t_d584_530_296_140 = true := by
  simp only [t_d584_530_296_140, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_296_138 : Tree := .layer 0x0 0x0 [(133, .endScan 0x5c561ac0d5664688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_296_138_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [296]) ++ [138]) t_d584_530_296_138 = true := by
  simp only [t_d584_530_296_138, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_296_137 : Tree := .layer 0x3096c1b50d1662688 0x0 [(134, .endScan 0x30975160c99662688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_296_137_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [296]) ++ [137]) t_d584_530_296_137 = true := by
  simp only [t_d584_530_296_137, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_296_134 : Tree := .layer 0x0 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_296_134_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [296]) ++ [134]) t_d584_530_296_134 = true := by
  simp only [t_d584_530_296_134, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_296_133 : Tree := .layer 0x3096c1b5053662688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_296_133_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [296]) ++ [133]) t_d584_530_296_133 = true := by
  simp only [t_d584_530_296_133, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_296_131 : Tree := .layer 0x3096c1b505a662688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_296_131_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [296]) ++ [131]) t_d584_530_296_131 = true := by
  simp only [t_d584_530_296_131, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_296 : Tree := .layer 0x0 0xf0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c84210e1d94482e629cd19440a870eca2417314e68ca241 [(262, t_d584_530_296_262), (261, t_d584_530_296_261), (259, t_d584_530_296_259), (162, t_d584_530_296_162), (161, t_d584_530_296_161), (148, t_d584_530_296_148), (145, t_d584_530_296_145), (140, t_d584_530_296_140), (138, t_d584_530_296_138), (137, t_d584_530_296_137), (134, t_d584_530_296_134), (133, t_d584_530_296_133), (131, t_d584_530_296_131)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_296_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [296]) t_d584_530_296 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_d584_530_296_262_ok, t_d584_530_296_261_ok, t_d584_530_296_259_ok, t_d584_530_296_162_ok, t_d584_530_296_161_ok, t_d584_530_296_148_ok, t_d584_530_296_145_ok, t_d584_530_296_140_ok, t_d584_530_296_138_ok, t_d584_530_296_137_ok, t_d584_530_296_134_ok, t_d584_530_296_133_ok, t_d584_530_296_131_ok, Bool.and_self]

private def t_d584_530_290_276 : Tree := .layer 0x0 0x21e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c842ca432f06815172e4a8c261 [(161, .endScan 0xa42d3468f0114f3648a2c07c2ec0565591989a2170c2d0f2323313442e0f0b41ca4662688),
(145, .endScan 0x3290cd1a3c0453dc9228b01e1d0e68499426dea0d90540a3517681a3633134406168da16ac662688),
(140, .endScan 0x5c30b607918cc4d10),
(138, .endScan 0x61721a870d8cc4d10),
(137, .endScan 0x1a8c8615ca63313442e0f0b60c8c662688),
(134, .endScan 0x0),
(133, .endScan 0x2e0f0b602b4662688),
(131, .endScan 0x2e0f0b60394662688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_290_276_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [290]) ++ [276]) t_d584_530_290_276 = true := by
  simp only [t_d584_530_290_276, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_290_273 : Tree := .layer 0x4104c206ea1e1103ac662688 0x21e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c842a86432d0e11374e2a8064d [(161, .endScan 0x28a36a8b1346626880ca8bb161d88c8d10a30ba2ac1d1989a2030784a72ae53134428a36b11634662688),
(148, .endScan 0x28d84b9956331344060f58ae06c66268843a1cd093284dbd41b20a90460f58a9c2c662688),
(140, .endScan 0x17518441ea63313442ea30883d4c662688),
(138, .endScan 0x2ac35af02e2323442818eab561c464688),
(137, .endScan 0x1750f0435863313442ea1e110d4c662688),
(134, .endScan 0x2ea1e081d64662688),
(133, .endScan 0x2ea1e110374662688),
(131, .endScan 0x2ea1e1103ac662688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_290_273_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [290]) ++ [273]) t_d584_530_290_273 = true := by
  simp only [t_d584_530_290_273, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_290_268 : Tree := .layer 0x0 0x10f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(161, .endScan 0x602dca3c252cc4d10146d6c0d3c6189a2170a3606a8dc31344281ae8a3a31662688),
(148, .endScan 0x5c28da07542cc4d10b851b415385989a210e873424ca136f506c82a41),
(145, .endScan 0x2ea3041eae186268843a1cd093284dbd41b20a816ea30883d61662688),
(138, .endScan 0x6b40d9d0a330c4d10),
(137, .endScan 0x140d72d288cb31344281ae8b4a19662688),
(134, .endScan 0x0),
(133, .endScan 0x281ae8b4629662688),
(131, .endScan 0x2e128c86ae1662688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_290_268_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [290]) ++ [268]) t_d584_530_290_268 = true := by
  simp only [t_d584_530_290_268, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_290_265 : Tree := .layer 0x4104c206819dd16941662688 0x10f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(161, .endScan 0xc05772984a5989a20ca8643530e10f752a206c85a06ba2943c5989a2185c2bd428cc313442819dd14a31662688),
(148, .endScan 0x2e0f0b60ca166268843a1cd093284dbd41b20a906e0f0b60ca1662688),
(145, .endScan 0x1451b558871c3134421d0e68499426dea0d90540b7518443570b313442ea1e110d61662688),
(140, .endScan 0x1a894642b87331344281ae8b4a19662688),
(138, .endScan 0x186a680e64ea3234435d00a85799862688),
(134, .endScan 0x2819dcb4a21662688),
(133, .endScan 0x2819dd16829662688),
(131, .endScan 0x3511d190a66662688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_290_265_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [290]) ++ [265]) t_d584_530_290_265 = true := by
  simp only [t_d584_530_290_265, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_290_261 : Tree := .layer 0x4104c207015dd15846662688 0x10f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(161, .endScan 0x654321a987087ba95102643c035d1521e74c4d10c05ba28c1b9989a203562ed428cc313443015dd1422e662688),
(148, .endScan 0x170785b01533313442e0f0b6046666268843a1cd093284dbd41b20a906e0f0b602a6662688),
(145, .endScan 0x15d1b01aa70c3134421d0e68499426dea0d90540b451ac598d0b3134428a36b16621662688),
(140, .endScan 0x1709464358cb313443016e8ac60e662688),
(138, .endScan 0x201ae8b521ba62688),
(137, .endScan 0x180aee560873313443015dd1580e662688),
(134, .endScan 0x3015dcac226662688),
(131, .endScan 0x2e11d190d61662688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_290_261_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [290]) ++ [261]) t_d584_530_290_261 = true := by
  simp only [t_d584_530_290_261, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_290_161 : Tree := .layer 0x3015dd14385662688 0x0 [(148, .endScan 0x3b290d449a053dcc12a3018ee0e8d81aa3862688),
(140, .endScan 0x3016e8a3c0d662688),
(138, .endScan 0x201ae8a961ea62688),
(134, .endScan 0x3015dca1c25662688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_290_161_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [290]) ++ [161]) t_d584_530_290_161 = true := by
  simp only [t_d584_530_290_161, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_290_148 : Tree := .layer 0x0 0xe871224ca136f506c82a41 [(137, .endScan 0x2e0f0b60c8c662688),
(131, .endScan 0x2e0f0b60394662688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_290_148_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [290]) ++ [148]) t_d584_530_290_148 = true := by
  simp only [t_d584_530_290_148, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_290_145 : Tree := .layer 0x2ea1e1103ac662688 0x1d0e24499426dea0d90540a [(140, .endScan 0x2ea30883d4c662688),
(134, .endScan 0x2ba3603529c862688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_290_145_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [290]) ++ [145]) t_d584_530_290_145 = true := by
  simp only [t_d584_530_290_145, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_290_140 : Tree := .layer 0x0 0x0 [(131, .endScan 0x35128c85ce1662688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_290_140_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [290]) ++ [140]) t_d584_530_290_140 = true := by
  simp only [t_d584_530_290_140, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_290_138 : Tree := .layer 0x0 0x0 [(133, .endScan 0x28b0e01eb13466688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_290_138_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [290]) ++ [138]) t_d584_530_290_138 = true := by
  simp only [t_d584_530_290_138, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_290_137 : Tree := .layer 0x3015dd15981662688 0x0 [(134, .endScan 0x3015dcacc21662688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_290_137_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [290]) ++ [137]) t_d584_530_290_137 = true := by
  simp only [t_d584_530_290_137, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_290_134 : Tree := .layer 0x0 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_290_134_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [290]) ++ [134]) t_d584_530_290_134 = true := by
  simp only [t_d584_530_290_134, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_290_133 : Tree := .layer 0x3015dd15846662688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_290_133_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [290]) ++ [133]) t_d584_530_290_133 = true := by
  simp only [t_d584_530_290_133, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_290_131 : Tree := .layer 0x3511d190b8c662688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_290_131_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [290]) ++ [131]) t_d584_530_290_131 = true := by
  simp only [t_d584_530_290_131, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_290 : Tree := .layer 0x0 0x1e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c8420 [(276, t_d584_530_290_276), (273, t_d584_530_290_273), (268, t_d584_530_290_268), (265, t_d584_530_290_265), (261, t_d584_530_290_261), (161, t_d584_530_290_161), (148, t_d584_530_290_148), (145, t_d584_530_290_145), (140, t_d584_530_290_140), (138, t_d584_530_290_138), (137, t_d584_530_290_137), (134, t_d584_530_290_134), (133, t_d584_530_290_133), (131, t_d584_530_290_131)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_290_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [290]) t_d584_530_290 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_d584_530_290_276_ok, t_d584_530_290_273_ok, t_d584_530_290_268_ok, t_d584_530_290_265_ok, t_d584_530_290_261_ok, t_d584_530_290_161_ok, t_d584_530_290_148_ok, t_d584_530_290_145_ok, t_d584_530_290_140_ok, t_d584_530_290_138_ok, t_d584_530_290_137_ok, t_d584_530_290_134_ok, t_d584_530_290_133_ok, t_d584_530_290_131_ok, Bool.and_self]

private def t_d584_530_289_276 : Tree := .layer 0xa10482068d56628c64662688 0x43cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c842ca432f06815172e4a8c063 [(145, .endScan 0x2dcb0c447633134421d0e68499426dea0d90540a2d583c44d633134405b960f112c662688),
(140, .endScan 0x146598a319633134428cb314632c662688),
(138, .endScan 0x1a8d855442e33134428d5614631c662688),
(137, .endScan 0x186a2e5446633134430d45cd510c662688),
(134, .endScan 0x28196b81b1c662688),
(133, .endScan 0x351b075510c662688),
(131, .endScan 0x28d56628c64662688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_289_276_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [289]) ++ [276]) t_d584_530_289_276 = true := by
  simp only [t_d584_530_289_276, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_289_268 : Tree := .layer 0x4104420651ae0d0d61662688 0x21e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(148, .endScan 0x170d03a0e52b3134428cb31419a566268843a1cd093284dbd41b20a9068cb3146325662688),
(145, .endScan 0x2ea3402e4e166268843a1cd093284dbd41b20a816ea30710d61662688),
(138, .endScan 0x1ad026d428cb3134435a04da8899662688),
(137, .endScan 0x128d7042c78b31344251ae0d0b31662688),
(134, .endScan 0x251ae086b19662688),
(133, .endScan 0x251ae0d0d29662688),
(131, .endScan 0x316e116a5e862688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_289_268_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [289]) ++ [268]) t_d584_530_289_268 = true := by
  simp only [t_d584_530_289_268, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_289_266 : Tree := .layer 0x4105020601aeb152c3c62688 0x21e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(148, .endScan 0xd46c2d05a8e189a2176085a1e31c313442ec10b417a3862688),
(145, .endScan 0x186bad2c28d191a21850aed5831a32344061aeaa9623464688),
(140, .endScan 0x1a8946d4345c3134435128da868b862688),
(137, .endScan 0x1ae810a1ea5c3134435d0216878b862688),
(134, .endScan 0x30c2aa297a3862688),
(133, .endScan 0x201aeb1521bc62688),
(131, .endScan 0x201aeb282d3c62688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_289_266_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [289]) ++ [266]) t_d584_530_289_266 = true := by
  simp only [t_d584_530_289_266, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_289_262 : Tree := .layer 0x4104c20631adc10c63a62688 0x21e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(148, .endScan 0x186a2ea1951c313442e070b464e386268843a1cd093284dbd41b20a906e070b43ca3862688),
(145, .endScan 0x21d0e68499426dea0d90540b450b3d48d233134428a32cf5224662688),
(140, .endScan 0x118d7043195d31344231ae08632ba62688),
(138, .endScan 0x1460561ac4eb32344201aeaa961cc62688),
(137, .endScan 0x231adc10333a62688),
(133, .endScan 0x231adc10d0ba62688),
(131, .endScan 0x231adc10c63a62688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_289_262_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [289]) ++ [262]) t_d584_530_289_262 = true := by
  simp only [t_d584_530_289_262, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_289_148 : Tree := .layer 0x28d56628c64662688 0xe871224ca136f506c82a41 [(137, .endScan 0x28d56628334662688),
(131, .endScan 0x2e0ec1b0354662688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_289_148_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [289]) ++ [148]) t_d584_530_289_148 = true := by
  simp only [t_d584_530_289_148, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_289_145 : Tree := .layer 0x2ea18976054662688 0x1d0e24499426dea0d90540a [(140, .endScan 0x2ea04bb029c662688),
(134, .endScan 0x2ea0e805c9c662688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_289_145_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [289]) ++ [145]) t_d584_530_289_145 = true := by
  simp only [t_d584_530_289_145, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_289_140 : Tree := .layer 0x251ae0d0d61662688 0x0 [(131, .endScan 0x316e116a5e862688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_289_140_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [289]) ++ [140]) t_d584_530_289_140 = true := by
  simp only [t_d584_530_289_140, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_289_138 : Tree := .layer 0x201aeb152c3c62688 0x0 [(133, .endScan 0x28b0e406b13666688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_289_138_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [289]) ++ [138]) t_d584_530_289_138 = true := by
  simp only [t_d584_530_289_138, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_289_137 : Tree := .layer 0x5135c1ad61662688 0x0 [(134, .endScan 0x5135c16b19662688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_289_137_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [289]) ++ [137]) t_d584_530_289_137 = true := by
  simp only [t_d584_530_289_137, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_289_134 : Tree := .layer 0x5135c16363662688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_289_134_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [289]) ++ [134]) t_d584_530_289_134 = true := by
  simp only [t_d584_530_289_134, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_289_133 : Tree := .layer 0x5135c1ac65662688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_289_133_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [289]) ++ [133]) t_d584_530_289_133 = true := by
  simp only [t_d584_530_289_133, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_289_131 : Tree := .layer 0x3175c22d4b862688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_289_131_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [289]) ++ [131]) t_d584_530_289_131 = true := by
  simp only [t_d584_530_289_131, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_289 : Tree := .layer 0x0 0x1e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca864210 [(276, t_d584_530_289_276), (268, t_d584_530_289_268), (266, t_d584_530_289_266), (262, t_d584_530_289_262), (148, t_d584_530_289_148), (145, t_d584_530_289_145), (140, t_d584_530_289_140), (138, t_d584_530_289_138), (137, t_d584_530_289_137), (134, t_d584_530_289_134), (133, t_d584_530_289_133), (131, t_d584_530_289_131)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_289_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [289]) t_d584_530_289 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_d584_530_289_276_ok, t_d584_530_289_268_ok, t_d584_530_289_266_ok, t_d584_530_289_262_ok, t_d584_530_289_148_ok, t_d584_530_289_145_ok, t_d584_530_289_140_ok, t_d584_530_289_138_ok, t_d584_530_289_137_ok, t_d584_530_289_134_ok, t_d584_530_289_133_ok, t_d584_530_289_131_ok, Bool.and_self]

private def t_d584_530_276 : Tree := .layer 0x0 0x1e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210886f024ca13714e6c82a41 [(265, .layer 0xa10482068d5662b066862688 0x43cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(145, .endScan 0x776a1611d30c4d1087439a126509b7a83641502b2a190d4c3843dd4a101b28c3bb50d6129862688),
(140, .endScan 0x146598ac19743134428cb315832e862688),
(138, .endScan 0x185da84c42ec31344281b4b70699862688),
(134, .endScan 0x2ec10b6039b862688),
(133, .endScan 0x28d5662b10e862688),
(131, .endScan 0x28d5662b066862688)]),
(259, .layer 0x61050206e0ec1b306a862688 0x43cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(145, .endScan 0x32a190d4c3843dd4a100b29e1d0e68499426dea0d90540a2eb981333543134405c2ccc666a862688),
(140, .endScan 0x2e160d9835a862688),
(138, .endScan 0x30b66ce82d431344351b0b602da862688),
(137, .endScan 0x185c25ce8654313442e0ec1b314a862688),
(134, .endScan 0x30d45d6065a862688),
(133, .endScan 0x2e0ec1b306a862688)]),
(145, .layer 0x5b960f3225862688 0x1d0e24499426dea0d90540a [(140, .endScan 0x6a1dda308d862688),
(134, .endScan 0x5c6e09e11d862688)]),
(140, .layer 0x0 0x0 [(131, .endScan 0x28cb3158c65862688)]),
(138, .layer 0x0 0x0 [(133, .endScan 0x351b0a9d10b862688)]),
(137, .layer 0x28d5662b066862688 0x0 [(134, .endScan 0x30d45c9d119862688)]),
(134, .layer 0x0 0x0 []),
(133, .layer 0x28d5662b1a1862688 0x0 []),
(131, .layer 0x28d5662b18c862688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_276_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [276]) t_d584_530_276 = true := by
  simp only [t_d584_530_276, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_273 : Tree := .layer 0x0 0x3c32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba978654321090de0499426e29cd90540a [(268, .layer 0xa1044206ea047b0ad1862688 0x8796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(138, .endScan 0x140cb5ce84cc32344051b4b70699862688),
(137, .endScan 0x175023c1ad4c313442ea047b06a9862688),
(134, .endScan 0x2ea047856b1862688),
(133, .endScan 0x2ea047b0a99862688),
(131, .endScan 0x2ea047b0ad1862688)]),
(262, .layer 0xa104c206ba36806a53862688 0x8796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(140, .endScan 0x1751a00ee45c313442ea34083d4b862688),
(138, .endScan 0x35c354e82d43234430176a9d21a864688),
(137, .endScan 0x28a3695621b862688),
(133, .endScan 0x2ba36806a8b862688),
(131, .endScan 0x2ba36806a53862688)]),
(140, .layer 0x2ea047b0ad1862688 0x0 [(131, .endScan 0x2ea047b0ad1862688)]),
(138, .layer 0x28a32d33a43862688 0x0 [(133, .endScan 0x28a32d33a0b862688)]),
(137, .layer 0x2ea1a83605d862688 0x0 [(134, .endScan 0x2ba3680629d862688)]),
(134, .layer 0x2ba36806a53862688 0x0 []),
(133, .layer 0x2ea1a836159862688 0x0 []),
(131, .layer 0x2ea1a83614b862688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_273_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [273]) t_d584_530_273 = true := by
  simp only [t_d584_530_273, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_268 : Tree := .layer 0x0 0x1e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842 [(259, .layer 0x41050206316e110d4bc62688 0x10f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(138, .endScan 0x32a190d4c3843dd4990832a451ae99c15a262688),
(137, .endScan 0x32a190d4c3843dd49900b2a6316e110c6bc62688),
(134, .endScan 0x2316e086a63c62688),
(133, .endScan 0x2316e110d4bc62688)]),
(138, .layer 0x0 0x0 [(133, .endScan 0x35a04d9d0a3262688)]),
(137, .layer 0x231ae0d0a66a62688 0x0 [(134, .endScan 0x231ae08531ea62688)]),
(134, .layer 0x0 0x0 []),
(133, .layer 0x231ae0d0ba1a62688 0x0 []),
(131, .layer 0x2316e110d4bc62688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_268_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [268]) t_d584_530_268 = true := by
  simp only [t_d584_530_268, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_266 : Tree := .layer 0x0 0x3c32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842 [(261, .layer 0xa10442068b0e403d62666688 0x21e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(137, .endScan 0x32a190d4c3843dd4988132a68b0e403d2a666688),
(134, .endScan 0x28c0ac1eb2a664688),
(131, .endScan 0x2818ad73162664688)]),
(137, .layer 0x25b86106ad1662688 0x0 [(134, .endScan 0x25b860356a1662688)]),
(134, .layer 0x0 0x0 []),
(133, .layer 0x201aeb16a43662688 0x0 []),
(131, .layer 0x201aeb2e05a662688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_266_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [266]) t_d584_530_266 = true := by
  simp only [t_d584_530_266, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_265 : Tree := .layer 0x0 0x786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842 [(262, .layer 0x4104c20631adc10a63c62688 0x43cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(133, .endScan 0x231adc10b0bc62688),
(131, .endScan 0x231adc10a63c62688)]),
(134, .layer 0x231adc10a63c62688 0x0 []),
(133, .layer 0x231adc1a161c62688 0x0 []),
(131, .layer 0x23175c2218ba62688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_265_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [265]) t_d584_530_265 = true := by
  simp only [t_d584_530_265, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_262 : Tree := .layer 0x0 0x786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 [(133, .layer 0x231adc10ba1662688 0x0 []),
(131, .layer 0x231adc10b8c662688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_262_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [262]) t_d584_530_262 = true := by
  simp only [t_d584_530_262, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_261 : Tree := .layer 0x0 0xf0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 [(131, .layer 0x23175c221ab262688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_261_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [261]) t_d584_530_261 = true := by
  simp only [t_d584_530_261, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530_259 : Tree := .layer 0x0 0x1e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_259_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) ++ [259]) t_d584_530_259 = true := by
  simp only [t_d584_530_259, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_530 : Tree := .layer 0x0 0x86eca2417350e68ca241 [(324, t_d584_530_324), (322, t_d584_530_322), (321, t_d584_530_321), (304, t_d584_530_304), (296, t_d584_530_296), (290, t_d584_530_290), (289, t_d584_530_289), (276, t_d584_530_276), (273, t_d584_530_273), (268, t_d584_530_268), (266, t_d584_530_266), (265, t_d584_530_265), (262, t_d584_530_262), (261, t_d584_530_261), (259, t_d584_530_259)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_530_ok : valid 3 ((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [530]) t_d584_530 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_d584_530_324_ok, t_d584_530_322_ok, t_d584_530_321_ok, t_d584_530_304_ok, t_d584_530_296_ok, t_d584_530_290_ok, t_d584_530_289_ok, t_d584_530_276_ok, t_d584_530_273_ok, t_d584_530_268_ok, t_d584_530_266_ok, t_d584_530_265_ok, t_d584_530_262_ok, t_d584_530_261_ok, t_d584_530_259_ok, Bool.and_self]

private def t_d584_518_324_265 : Tree := .layer 0x610502043bae805cd1464688 0x9658721430ab897645230192cb0e428615712ec8a46039658721430ab8976452301cb2c390a1855c4bb229180c25961c850c2ae25d9148c06 [(194, .endScan 0x2190d4c3b284c3dd319082a50c86a61d94261ee98c84153a8ce00ae35a3234410c86a61d94261ee98c8411758da01ab54a3234410c86a61d94261ee98c84152f0430c5c96a32b4403bb402e6a9464688),
(176, .endScan 0x35d187aaa5191a2152cb0e428615712ec8a4603876543a9120b7a984356120c3b2a1d48905bd4c21ab10840d7461eaa9464688),
(168, .endScan 0x2eba01734ca323442e181a345594e468851aac06ae328c8d10a3540695e65191a2185136a1aaca3234428d56034ad9464688),
(162, .endScan 0x2bc28c318d54646882190c3cd2b04bc5d109b2826b1ae0357114646884d32c390a1855c4bb229180eb1ae034ad1464688),
(161, .endScan 0x351a882bcd14646882190b2cd3c043cdd181328a681ae6355194646884d32c390a1855c4bb229180c6d6b805791464688),
(140, .endScan 0x2190c3d4ab04bc5d109b02a68d58c34a99464688),
(138, .endScan 0x1761500e6aca323442e168c1cc99464688),
(131, .endScan 0x3bae805cd1464688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_324_265_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [324]) ++ [265]) t_d584_518_324_265 = true := by
  simp only [t_d584_518_324_265, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_324_259 : Tree := .layer 0x81048206b1aac0686b464688 0x0 [(194, .endScan 0x43219a56870897ba2610354a190c3d4b284bc5d318902a61d0c86a59425eea18c495028642ad52f010f37420c486b65214387a9078ab96124053a190ab54bc043cdd083129a50c861ea59425e2e98c49412f0430c6b96232b442b19603436b464688),
(193, .endScan 0x7a8d51c0d89c8d1043219a87560987ba2163054d1a85b064d89c8d1065214387a9078ab96024153dc282c62d58b48d10c28b32233ad191a20061ab58b96232b4405b82cf10ec464688),
(176, .endScan 0x21d9486a4d029ee6149180c70eca87522416f53086ac043876543a9120b7a984356120c3b2a1d48905bd4c21ab10858d7401636b464688),
(168, .endScan 0x30a29d9505c4e468851ae80237368c8d10a35c02c6c6d191a2035d06468ada3234428d7401635b464688),
(162, .endScan 0x2190cd2b43844bdd13081aa6b1ae034a534646882190cd43ab04c3dd10b182a6b1ae031b1346468810ab43cd1a053c4d92a3081eb1ae034353464688),
(161, .endScan 0x28d6e00e6d44646880bae801d5a68c8d10ac6b80c6c4d191a21460b5b1838a723442b1ae806353464688),
(148, .endScan 0xa305add0325391a21460b5d18a4a7234428c16b746094e4688),
(146, .endScan 0x2190cd2b43844bdd13081a2eb1ae016a634646882190cd43ab04c3dd10b1822eb1ae016363464688),
(145, .endScan 0xa35b8059b31191a2146a8618d71a323442b1aac06363464688),
(140, .endScan 0x28d50c3435b464688),
(138, .endScan 0x2190cd2b43844bdd13081aa68d6e011cdc464688),
(137, .endScan 0x2b1aac0694b464688),
(133, .endScan 0x2b1aac0686b464688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_324_259_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [324]) ++ [259]) t_d584_518_324_259 = true := by
  simp only [t_d584_518_324_259, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_324_194 : Tree := .layer 0x0 0x1d0c86619425eea18c495021d0c8596601e6ea184d4902 [(176, .endScan 0x3b2a1d449085bd4c2b218905d950ea24842dea61590c40aeca875124216f530ac86241),
(161, .endScan 0x974321a865097ba86312540bb290cc521853dcc2312881eb1b4031ad5464688),
(148, .endScan 0xeca435128614f7308c4a261),
(145, .endScan 0x4ba190d43284bdd431892a06ec0461578d464688),
(137, .endScan 0x3bb402e68d464688),
(133, .endScan 0x3bb402e29d464688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_324_194_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [324]) ++ [194]) t_d584_518_324_194 = true := by
  simp only [t_d584_518_324_194, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_324_193 : Tree := .layer 0x5b82cf10e5464688 0x0 [(176, .endScan 0x76543a89210b7a985643012bb2a1d449085bd4c2b21810f60156c19a5465688),
(168, .endScan 0x76543a89210b7a985634012bb2a1d449085bd4c2b1a010f0a2cc88cdd464688),
(162, .endScan 0x7432198a65097ba83621054bb290cc521853dcc2312809ee1416317155a4688),
(148, .endScan 0x3b290d44a1853dcc2312818e8c16ba304d4e4688),
(146, .endScan 0x3a190cc53284bdd41b10822f0b82ae118d4e4688),
(140, .endScan 0x5c15d8b10d4e4688),
(138, .endScan 0x6345ce0c8d4e4688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_324_193_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [324]) ++ [193]) t_d584_518_324_193 = true := by
  simp only [t_d584_518_324_193, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_324_176 : Tree := .layer 0x0 0x7652198340a7b985246031bb2a1cc0905bd4c21ab010dd950e60482dea610d58482eca87302416f53086ac421 [(131, .endScan 0xd7461e355464688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_324_176_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [324]) ++ [176]) t_d584_518_324_176 = true := by
  simp only [t_d584_518_324_176, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_324_168 : Tree := .layer 0x0 0x0 [(148, .endScan 0xe874cb302416f35068ac421),
(146, .endScan 0xe874cb302416f35068ac241),
(145, .endScan 0x6b7402e68b464688),
(133, .endScan 0x28d81b7408b4e4688),
(131, .endScan 0x5d7402e2d3464688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_324_168_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [324]) ++ [168]) t_d584_518_324_168 = true := by
  simp only [t_d584_518_324_168, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_324_162 : Tree := .layer 0x0 0x0 [(148, .endScan 0xca434f126814f1724a8c261),
(145, .endScan 0x2190cbc52b04bc5d109b2a06b1ae031ae2464688),
(140, .endScan 0x0),
(137, .endScan 0x2b1ae034aca464688),
(133, .endScan 0x2bc28c31b1a464688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_324_162_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [324]) ++ [162]) t_d584_518_324_162 = true := by
  simp only [t_d584_518_324_162, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_324_161 : Tree := .layer 0x28d6e0c1ce2464688 0x0 [(148, .endScan 0x3290d3c49a053c5c92a3018e8c16b6304e4e4688),
(146, .endScan 0x2190c3cd2b04bc5d109b228681ae631aa3464688),
(140, .endScan 0x5d7400eada464688),
(138, .endScan 0x28d6e00e71a464688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_324_161_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [324]) ++ [161]) t_d584_518_324_161 = true := by
  simp only [t_d584_518_324_161, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_324_148 : Tree := .layer 0x0 0x0 [(138, .endScan 0x0),
(137, .endScan 0x28c16b740594e4688),
(131, .endScan 0x30ba835cc114e4688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_324_148_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [324]) ++ [148]) t_d584_518_324_148 = true := by
  simp only [t_d584_518_324_148, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_324_146 : Tree := .layer 0x0 0x0 [(140, .endScan 0x0),
(137, .endScan 0x3bae02e68c464688),
(133, .endScan 0x3bae02e29c464688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_324_146_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [324]) ++ [146]) t_d584_518_324_146 = true := by
  simp only [t_d584_518_324_146, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_324_145 : Tree := .layer 0x3bae8052d6464688 0x0 [(140, .endScan 0x28d58c31a9c464688),
(138, .endScan 0x2e168c19c9c464688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_324_145_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [324]) ++ [145]) t_d584_518_324_145 = true := by
  simp only [t_d584_518_324_145, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_324_140 : Tree := .layer 0x0 0x0 [(131, .endScan 0x28d58c34353464688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_324_140_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [324]) ++ [140]) t_d584_518_324_140 = true := by
  simp only [t_d584_518_324_140, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_324_138 : Tree := .layer 0x0 0x0 [(133, .endScan 0x2ec2a01c3ab464688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_324_138_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [324]) ++ [138]) t_d584_518_324_138 = true := by
  simp only [t_d584_518_324_138, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_324_137 : Tree := .layer 0x3bae805cd1464688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_324_137_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [324]) ++ [137]) t_d584_518_324_137 = true := by
  simp only [t_d584_518_324_137, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_324_133 : Tree := .layer 0x3bae805c53464688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_324_133_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [324]) ++ [133]) t_d584_518_324_133 = true := by
  simp only [t_d584_518_324_133, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_324_131 : Tree := .layer 0x3bae805c5a464688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_324_131_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [324]) ++ [131]) t_d584_518_324_131 = true := by
  simp only [t_d584_518_324_131, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_324 : Tree := .layer 0x0 0x2190c3b284c5d3b190aa05961c850c2ae25d9148c06cb0e428615712ec8a4621658721430ab8976452301b2c390a1855c4bb2291885961c850c2ae25d9148c42cb0e428615712ec8a4621 [(265, t_d584_518_324_265), (259, t_d584_518_324_259), (194, t_d584_518_324_194), (193, t_d584_518_324_193), (176, t_d584_518_324_176), (168, t_d584_518_324_168), (162, t_d584_518_324_162), (161, t_d584_518_324_161), (148, t_d584_518_324_148), (146, t_d584_518_324_146), (145, t_d584_518_324_145), (140, t_d584_518_324_140), (138, t_d584_518_324_138), (137, t_d584_518_324_137), (133, t_d584_518_324_133), (131, t_d584_518_324_131)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_324_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [324]) t_d584_518_324 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_d584_518_324_265_ok, t_d584_518_324_259_ok, t_d584_518_324_194_ok, t_d584_518_324_193_ok, t_d584_518_324_176_ok, t_d584_518_324_168_ok, t_d584_518_324_162_ok, t_d584_518_324_161_ok, t_d584_518_324_148_ok, t_d584_518_324_146_ok, t_d584_518_324_145_ok, t_d584_518_324_140_ok, t_d584_518_324_138_ok, t_d584_518_324_137_ok, t_d584_518_324_133_ok, t_d584_518_324_131_ok, Bool.and_self]

private def t_d584_518_322_304 : Tree := .layer 0x0 0x8796543210ba9786543210b2a1cbc1085c54bab218905950e5e0842e2a5d590c40aca872f04217152eac86241 [(193, .endScan 0x35d58c61b1389a21851ab2343627134419486690de0229ee5158480eca4334f086150f728ca420765439a217808b7a95461302b2a1cd3c1085c3d4ab2188170aee0c1d2c462688),
(168, .endScan 0x1a8a3518b8e23134435146a3171c46268832a1d4bc1085c3d4ab218815950ea5e0842e1ea5590c482ca8752f042170f52ac86241),
(162, .endScan 0x28daea588e23134430d68d4385c4626881950ea485e022dea55184c0aca4334f086150f728ca4261),
(161, .endScan 0x28bb0b8185c4e26885c05d7084b89c4d1065219a437808a7b94561203b290cd3c218543dca329081edc3060e95c462688),
(148, .endScan 0xbb0b9d22189c4d10d40d7510b31389a20ca2552f086150f728ca4261),
(146, .endScan 0xa36b9d22189c4d10d7017506331389a20),
(145, .endScan 0xa2e1ae0e331189a2170175c2366231344350ee01dd0c462688),
(140, .endScan 0x6a2e01d3a388c4d10),
(138, .endScan 0x3a30c352e588c4d10),
(137, .endScan 0x1d1b502e8cc462688),
(133, .endScan 0x1d1b502e31c462688),
(131, .endScan 0x1d1b502e31c462688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_322_304_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [322]) ++ [304]) t_d584_518_322_304 = true := by
  simp only [t_d584_518_322_304, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_322_289 : Tree := .layer 0x810882045b868c1cec462688 0x43cb2a19085d4bc32a1908610c865d94262e9d8c49502ca430f28615172e8c4a207 [(193, .endScan 0xc86a43530e10f734c20a685d45834189ad389a20ca8643530e10f752c20a865c05974381ad389a20ca8643530e10f752c20a865654378219a07b8a95360412b2a1bc10cd03dc54aa30189650760f086b562688),
(176, .endScan 0x1a8235d4431a7134421d9486a4d029ee6149180c70eca87522416f53086ac043876543a9120b7a984356120c3b2a1d48905bd4c21ab1086dc3060e963462688),
(168, .endScan 0x1463a0c2b2e2b13442898638565c562688612d1a8ccb88c4d10b46c062ec71189a21a8a30a738e2313442d1b403175c462688),
(162, .endScan 0x32909a3c5483c55ca881321c6b84a2bc5c4626880d7500d99c68c4d1016e118ce9d1189a2185c28a5e8e23134405b8460e774462688),
(148, .endScan 0x51760c62ec88c4d10c2ea18af191189a2185d40a5e7223134430ba86297a4462688),
(146, .endScan 0x5746c0635c88c4d10d68630b9991189a2035d4036671a3134435a18c29ce4462688),
(145, .endScan 0xbac030ba32d189a2035d6016665a3134405b868c674c462688),
(140, .endScan 0x2dda0074ada3134406bac00d99b462688),
(138, .endScan 0x1451b418d8da3134406b05c29d1b462688),
(137, .endScan 0x5b868c1774462688),
(133, .endScan 0x5b868c1d5c462688),
(131, .endScan 0x5b868c1cec462688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_322_289_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [322]) ++ [289]) t_d584_518_322_289 = true := by
  simp only [t_d584_518_322_289, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_322_276 : Tree := .layer 0x0 0x21e5950c842ea5e1950c842ca432f08615172e8c4a261 [(193, .endScan 0x10c866a1d58261ee8498d01628973c113627334410c86695a1c225ee85890c1740dae05c7623134428c35c438ec4626883290cd3c218543dca312881eb186b8872c462688),
(176, .endScan 0x5c05d7070c29c4d106521a978430a87b94625103c3b2a1d48905bd4c21ab010e1d950ea4482dea610d584830eca87522416f53086ac421),
(168, .endScan 0x5d701a971c4626886a28c252f388c4d10175c062e571189a20),
(162, .endScan 0x3bb01a98ec4626880b7603570b88c4d100b7603172b88c4d10),
(161, .endScan 0x617502979c88c4d10c2d18539b91189a219d030373b223134430ba86297a4462688),
(146, .endScan 0x864352ad0e112f742c4860b0eec05ce1b1189a20864352ad0e112f742c486a1),
(145, .endScan 0xc2ea042f3b1189a2035b809736623134405b9e03172c462688),
(140, .endScan 0x6168c1d3a388c4d10),
(138, .endScan 0x8643530eac130f7424c680b),
(137, .endScan 0x5b9e03570c462688),
(133, .endScan 0x5b9e03531c462688),
(131, .endScan 0x5b9e0352e4462688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_322_276_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [322]) ++ [276]) t_d584_518_322_276 = true := by
  simp only [t_d584_518_322_276, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_322_273 : Tree := .layer 0x610482063b85186ae1462688 0x21e5950c842ea5e1950c843086432eca13174ec624a81 [(193, .endScan 0x8642cb0f520f1374c02684b1849aa781a5395a20ca8643530e10f752c208a65652178439a07a8b94260513b290a1d4c3843d5cb082291c09a6b826e94656883290bc21cd03d45ca2b0109c611cd50ce9465688),
(176, .endScan 0xc5d85d4470a3134421d9486a4d029ee6149180c70eca87522416f53086ac043876543a9120b7a984356120c3b2a1d48905bd4c21ab108750ee01dd21462688),
(168, .endScan 0x25c30a2e7194626884b86145ce328c4d10170d45d1c65189a202eb80c5c8ea3134425c30a2e8d9462688),
(162, .endScan 0x23b80c358e9462688577018674c88c4d10a2e186b1b85189a202dd80c5c8ea3134423b80c35729462688),
(161, .endScan 0x5b86833ae146268841761468dd28c4d10a28d9832c79189a201dda805c972313442eb808c57a1462688),
(148, .endScan 0x51760c42ecc8c4d1016e780ce195189a2185d4085e72a3134405b9e031725462688),
(146, .endScan 0x2dc3313570a313441950c49e2a41e2ea5040d94a35d4076670a3134430a1dc25ce1462688),
(140, .endScan 0x2dda00f4aca3134428ba0c358d9462688),
(138, .endScan 0x12dc300f58ca313442eb00c1dd19462688),
(137, .endScan 0x23b85186729462688),
(133, .endScan 0x23b85186b19462688),
(131, .endScan 0x23b85186ae1462688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_322_273_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [322]) ++ [273]) t_d584_518_322_273 = true := by
  simp only [t_d584_518_322_273, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_322_265 : Tree := .layer 0x61048206bb841868e9462688 0x10f2ca86421752f0ca86421 [(193, .endScan 0x864352cb0e112f74c2604a94321a965870897ba6130254a190d4b2c3844bdd3098122e616e0c68694e26882190d4b2c3844bdd309812a50c86a5961c225ee984c09538577063494a313442b1a89b04e9464688),
(176, .endScan 0x746d40ba385189a210eca43526814f730a48c063876543a9120b7a984356120c3b2a1d48905bd4c21ab1085d1b502e8e1462688),
(168, .endScan 0x6d00baa0e328cad10d60a3095e65189a20c86af025520f71346a80c25170b86b1c65189a21a8a309738ca3134435828c25cd9462688),
(162, .endScan 0x2bb80c34ae14626885170c318dca8c4d1096e030ce565189a202dd80d5c8ca313442bb80c34761462688),
(161, .endScan 0x4321659a780879ba3016524c1761418ddc8c4d10a28d98d2c65189a201dda819c94a3134406b84ac47a9462688),
(148, .endScan 0x28bb06267614626882190c3cd2b04bc5d091b202c5b9e035721462688),
(146, .endScan 0xae8d809ab85189a2035d4066672a3134435a18c25ce1462688),
(145, .endScan 0x10c859669e021e6e8c05909745d061a366a313442bb84186761462688),
(140, .endScan 0x2dda00ccaf23134428ba0c318dd462688),
(138, .endScan 0x2190c3d4ab04bc5d091b02a46b05c1dd19462688),
(133, .endScan 0x2bb84186959462688),
(131, .endScan 0x2bb841868e9462688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_322_265_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [322]) ++ [265]) t_d584_518_322_265 = true := by
  simp only [t_d584_518_322_265, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_322_261 : Tree := .layer 0x610482063b85186363462688 0x10f2ca86421752f0ca86421 [(193, .endScan 0x2190cd43ab04c3dd093182a43166a8e06c4e66883290a1c3d483c55cb00a129e81a6b8326c4e26885c3582039d68c4d10835176223ad189a2186b4860e96271344031acbb422b462688),
(176, .endScan 0x746d40b8b91189a210eca87522416f53086ac043876543a9120b7a984356120c3b2a1d48905bd4c21ab1085d1b502e323462688),
(168, .endScan 0x25c30a29d1b4626884b86145d0b68c4d10170d4539c71189a202eb80d4c8da3134425c30a29d1b462688),
(162, .endScan 0x2bb80c34a634626885170c31adc88c4d108ee030d61ad189a202dd80d4c8da3134423b80c31b2b462688),
(161, .endScan 0x5b8680eae34626884176141cdd88c4d108ee030365cd189a201dda818c95a3134405b868c1d63462688),
(148, .endScan 0x2190cd2b43844bdd0b101a2c5b9e0358634626882190cd43ab04c3dd0931822c5b9e035323462688),
(146, .endScan 0x16e19886e8d189a2035d4066e7223134405b86621d63462688),
(145, .endScan 0xbae0209732d189a2145d061ab6623134423b85186b0b462688),
(140, .endScan 0x2190cd2b43844bdd0b101aa68ba0c31adc462688),
(138, .endScan 0x5b86821d5b462688),
(137, .endScan 0x2bb8418694b462688),
(131, .endScan 0x23b85186363462688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_322_261_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [322]) ++ [261]) t_d584_518_322_261 = true := by
  simp only [t_d584_518_322_261, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_322_193 : Tree := .layer 0x31acbb42c5462688 0x0 [(176, .endScan 0x76543a89210b7a985643012bb2a1d449085bd4c2b21810f0aee0c1d25462688),
(168, .endScan 0x76543a89210b7a985634012bb2a1d449085bd4c2b1a010c09a6b884dd465688),
(162, .endScan 0x7432198a65097ba83621054bb290cc521853dcc2312809e0176b8b81d462688),
(148, .endScan 0x3b290d44a1853dcc2312818f016cd03c4d4e2688),
(146, .endScan 0x3a190cc53284bdd41b10822e818eae640d4e4688),
(140, .endScan 0x51b50ce50d4e4688),
(138, .endScan 0x612dd0bc0d4e2688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_322_193_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [322]) ++ [193]) t_d584_518_322_193 = true := by
  simp only [t_d584_518_322_193, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_322_176 : Tree := .layer 0x0 0x7652198340a7b985246031bb2a1cc0905bd4c21ab010dd950e60482dea610d58482eca87302416f53086ac421 [(131, .endScan 0x1d1b502e31c462688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_322_176_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [322]) ++ [176]) t_d584_518_322_176 = true := by
  simp only [t_d584_518_322_176, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_322_168 : Tree := .layer 0x0 0x0 [(148, .endScan 0xe874cb302416f35068ac421),
(146, .endScan 0xe874cb302416f35068ac241),
(145, .endScan 0x25c30a2e8cb462688),
(133, .endScan 0x251b502e2e3462688),
(131, .endScan 0x25c30a29ce3462688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_322_168_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [322]) ++ [168]) t_d584_518_322_168 = true := by
  simp only [t_d584_518_322_168, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_322_162 : Tree := .layer 0x0 0x0 [(148, .endScan 0xeca435126814f7304a8c261),
(145, .endScan 0x3a190cc52b04bdd4109b2a063b80c3570d462688),
(140, .endScan 0x0),
(137, .endScan 0x2bb80c3474c462688),
(133, .endScan 0x2bb80c3435c462688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_322_162_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [322]) ++ [162]) t_d584_518_322_162 = true := by
  simp only [t_d584_518_322_162, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_322_161 : Tree := .layer 0x5b868c1cec462688 0x0 [(148, .endScan 0x3b290d449a053dcc12a3018c3bb5031725462688),
(146, .endScan 0x3a190c4d2b04bdd4109b22868a36631963462688),
(140, .endScan 0x20bb0a0e8dd462688),
(138, .endScan 0x5b8680e75c462688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_322_161_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [322]) ++ [161]) t_d584_518_322_161 = true := by
  simp only [t_d584_518_322_161, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_322_148 : Tree := .layer 0x0 0x0 [(138, .endScan 0x0),
(137, .endScan 0x5b9e03570c462688),
(131, .endScan 0x28bb06262ec462688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_322_148_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [322]) ++ [148]) t_d584_518_322_148 = true := by
  simp only [t_d584_518_322_148, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_322_146 : Tree := .layer 0x0 0x0 [(140, .endScan 0x0),
(137, .endScan 0x35a18c25ccc462688),
(133, .endScan 0x2ba3602635c462688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_322_146_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [322]) ++ [146]) t_d584_518_322_146 = true := by
  simp only [t_d584_518_322_146, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_322_145 : Tree := .layer 0x23b85186ae1462688 0x0 [(140, .endScan 0x28ba0c358d9462688),
(138, .endScan 0x2eb00c1dd19462688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_322_145_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [322]) ++ [145]) t_d584_518_322_145 = true := by
  simp only [t_d584_518_322_145, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_322_140 : Tree := .layer 0x0 0x0 [(131, .endScan 0x5bb4019d2b462688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_322_140_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [322]) ++ [140]) t_d584_518_322_140 = true := by
  simp only [t_d584_518_322_140, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_322_138 : Tree := .layer 0x0 0x0 [(133, .endScan 0x28a3681e363462688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_322_138_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [322]) ++ [138]) t_d584_518_322_138 = true := by
  simp only [t_d584_518_322_138, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_322_137 : Tree := .layer 0x2bb841868e9462688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_322_137_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [322]) ++ [137]) t_d584_518_322_137 = true := by
  simp only [t_d584_518_322_137, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_322_133 : Tree := .layer 0x23b85186363462688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_322_133_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [322]) ++ [133]) t_d584_518_322_133 = true := by
  simp only [t_d584_518_322_133, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_322_131 : Tree := .layer 0x23b8518635c462688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_322_131_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [322]) ++ [131]) t_d584_518_322_131 = true := by
  simp only [t_d584_518_322_131, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_322 : Tree := .layer 0x0 0xf0ca86421752f0ca8642110c861d94262e9d8c4950210c85961c226e9d84d4902 [(304, t_d584_518_322_304), (289, t_d584_518_322_289), (276, t_d584_518_322_276), (273, t_d584_518_322_273), (265, t_d584_518_322_265), (261, t_d584_518_322_261), (193, t_d584_518_322_193), (176, t_d584_518_322_176), (168, t_d584_518_322_168), (162, t_d584_518_322_162), (161, t_d584_518_322_161), (148, t_d584_518_322_148), (146, t_d584_518_322_146), (145, t_d584_518_322_145), (140, t_d584_518_322_140), (138, t_d584_518_322_138), (137, t_d584_518_322_137), (133, t_d584_518_322_133), (131, t_d584_518_322_131)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_322_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [322]) t_d584_518_322 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_d584_518_322_304_ok, t_d584_518_322_289_ok, t_d584_518_322_276_ok, t_d584_518_322_273_ok, t_d584_518_322_265_ok, t_d584_518_322_261_ok, t_d584_518_322_193_ok, t_d584_518_322_176_ok, t_d584_518_322_168_ok, t_d584_518_322_162_ok, t_d584_518_322_161_ok, t_d584_518_322_148_ok, t_d584_518_322_146_ok, t_d584_518_322_145_ok, t_d584_518_322_140_ok, t_d584_518_322_138_ok, t_d584_518_322_137_ok, t_d584_518_322_133_ok, t_d584_518_322_131_ok, Bool.and_self]

private def t_d584_518_321_304 : Tree := .layer 0x41054206dc06ac1ce4462688 0x8796543210ba9786543210c3cb2a19085d4bc32a19085950e5e0842e2a5d590c04aca872f04217152eac86043 [(168, .endScan 0x1851711718e271344194d2a5e0842e1ea5590c086ca8752f042170f52ac860436543a978210b87a95643012b2a1d4bc1085c3d4ab21810f0a2e22e31c4e2688),
(162, .endScan 0x1467a8074ae23134430d7514385c4626886c2e02972b88c4d1065219a437808a7b94560213b290cd3c218543dca329009e8cf500eb1c462688),
(161, .endScan 0xd85a3506171389a20ca695242f0116f52a8c06436543a9217808b7a95460312b290cd3c218543dca329018ee0683b0b1c4e2688),
(148, .endScan 0x328954bc218543dca329009d944aa5e10c2a1ee519480c746b80c5c7623134428d85383b0c4e2688),
(146, .endScan 0x518d1b072989c4d10d70c2d06331389a2186d40acca627134418bb518530c4e2688),
(145, .endScan 0x30d70b438cc462688328954a1bc0453dca2b0118c6aeb1b510c462688),
(140, .endScan 0x1a80f5a468e2313443501eb48d1c462688),
(138, .endScan 0x16e01dc0c7a2313442dc06a0e71c462688),
(137, .endScan 0x2dc06ac1734462688),
(133, .endScan 0x2d186ac631c462688),
(131, .endScan 0x2dc06ac1ce4462688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_321_304_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [321]) ++ [304]) t_d584_518_321_304 = true := by
  simp only [t_d584_518_321_304, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_321_296 : Tree := .layer 0x41054206dc06941d1b462688 0x8796543210ba9786543210c3cb2a19085d4bc32a19085950e5e0842e2a5d58d004aca872f04217152eac68043 [(176, .endScan 0xeca81ac31a72b44194d2a5e0842e1ea558d0086ca8752f042170f52ac680436543a978210b87a95634012b2a1d4bc1085c3d4ab1a010f0a2e22e3234e2688),
(162, .endScan 0x168c2518b99a313440696e1a86634626880d44b7064e6948d10b461ae1198d189a2028176363d1a3134405986ba90e3462688),
(161, .endScan 0x6543a9217808b7a95360412b2a1d490bc045bd4a9b0210c09ae1a96634a5688329a5490bc045bd4a9b0210f61688683a34e2688),
(148, .endScan 0xb84d7521c68c4d10a359861598d189a2035176a0c31a7134405c26ba90e3462688),
(146, .endScan 0x5a309710e668c4d10b70c2e1198d189a20351adc1931a523442dc06a0e8e3462688),
(145, .endScan 0xd46c2d0598d291a2185d05a3131a713442dc069468cb462688),
(140, .endScan 0x3518db8385a5234406a34b7064b4a4688),
(138, .endScan 0x146b84c4565a5234430370b60ccb4a4688),
(137, .endScan 0x2e16e8068cb462688),
(133, .endScan 0x2d1869462e3462688),
(131, .endScan 0x2dc06941d1b462688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_321_296_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [321]) ++ [296]) t_d584_518_321_296 = true := by
  simp only [t_d584_518_321_296, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_321_290 : Tree := .layer 0x610882086b00cdd3a5462688 0x8796543210ba9786543210c3cb2a19085d4bc32a190850c861e594262e9cd884152ca430f28615172e8c4a027 [(176, .endScan 0x18674106cd1a52b4421d9486a4d029ee6149180c70eca87522416f53086ac043876543a9120b7a984356120c3b2a1d48905bd4c21ab10868cf500eb23462688),
(168, .endScan 0x31a2eb842e2713442d1b1031b1c4e26885b861468cb88c4d1002ed6e30171389a21701a89a92e271344289b0a31adc462688),
(161, .endScan 0x6b8094bce54626880d7096919c68c4d10c28c1d33475189a2185c2b3468e23134406b00ce9d1d462688),
(148, .endScan 0x6740ba839c88c4d10c2e15d0f191189a2185c2b3467223134430b856cd1a4462688),
(146, .endScan 0xb700e1d5cc8c4d10c28634b9995189a2035c2ca4671a3134430a18d29ce5462688),
(145, .endScan 0x1ac033ba335189a2035c25a2665a3134406b00cddd0d462688),
(140, .endScan 0x135035a468da3134406b84b2919b462688),
(138, .endScan 0x2dc046758f23134406b00ce9d1d462688),
(137, .endScan 0x6b00cddd0d462688),
(133, .endScan 0x5b808e1d5e462688),
(131, .endScan 0x6b00cdd3a5462688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_321_290_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [321]) ++ [290]) t_d584_518_321_290 = true := by
  simp only [t_d584_518_321_290, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_321_276 : Tree := .layer 0x410542045b86ade224462688 0x43cb2a19085d4bc32a190861e5950c842ea5e1950c842ca432f08615172e8c4a063 [(176, .endScan 0x328954bc218543dca312809d9486a5e10c2a1ee518940c70eca87522416f53086ac043876543a9120b7a984356120c3b2a1d48905bd4c21ab10868d85383b214e2688),
(168, .endScan 0xd40b3417165389a21a812ea0bce2313441944a690de0229ee509814c7a8135073ae23134405c26ba90dc462688),
(162, .endScan 0xc2e15d07391189a2185c2ba1e322313441c860d15a681e6a2c8c5590385c2b7463223134430b856cd1a4462688),
(161, .endScan 0x617094179d88c4d101a89a919bb1189a202dc33c44ae23134405b86af111c462688),
(146, .endScan 0x61708e839d88c4d1016e19bc21b1189a21851350737623134405b866f112c462688),
(145, .endScan 0x30b84ae8ccc4626883290d4a1bc0453dca130298f0b84add18c462688),
(140, .endScan 0x350f5a468e23134406a26b48cdc462688),
(138, .endScan 0x145c1ec0c7623134405b86af111c462688),
(137, .endScan 0x5b86ade10c462688),
(133, .endScan 0x30b84ae839c462688),
(131, .endScan 0x5b86ade224462688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_321_276_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [321]) ++ [276]) t_d584_518_321_276 = true := by
  simp only [t_d584_518_321_276, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_321_274 : Tree := .layer 0x8108820b0a18ba1b9c462688 0x43cb2a19085d4bc32a190861e5950c842ea5e1950c84286430f2ca13174e6c4208b [(176, .endScan 0xc6346c2c70a52b4421d9486a4d029ee6149180c70eca87522416f53086ac043876543a9120b7a984356120c3b2a1d48905bd4c21ab10858bb51853214e2688),
(168, .endScan 0x25c0634631d4e26885a30d462e388c4d10b701a8d1971189a21a81350738ea313442dc06a0e8dc462688),
(162, .endScan 0x1ad0c6845ce23134430a18d2e66c4626885170b0e0de88c4d10c28634b99b1189a21ad0302f48ea3134430a18d29cec462688),
(161, .endScan 0x6143169cf488c4d10a2e1a9c1b91189a202dc33c448ea3134430a18b8dce4462688),
(148, .endScan 0x67409a839ca8c4d1016e19bc2195189a202dc33c4472a3134405b866f1125462688),
(145, .endScan 0x1950c49e2a41e2ea5004d94b45c359836623134430a18ba5ccc462688),
(140, .endScan 0x35c1d948ce23134428b86b0e0dc462688),
(138, .endScan 0x14518678d8e23134430a18b29cf4462688),
(137, .endScan 0x30a18ba5ccc462688),
(133, .endScan 0x30a18ba1af4462688),
(131, .endScan 0x30a18ba1b9c462688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_321_274_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [321]) ++ [274]) t_d584_518_321_274 = true := by
  simp only [t_d584_518_321_274, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_321_268 : Tree := .layer 0x410542068b86961c1b462688 0x21e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(176, .endScan 0xc0d408d638d695a210eca43526814f730a48c063876543a9120b7a984356021c3b2a1d48905bd4c21ab0907501eb48d23462688),
(168, .endScan 0xd4696e0cb2948d10215634789a078a9b20356418d469686732948d10743865a9120b798a3456120ba1c32d48905bcc51a2b10846a34b706594a4688),
(162, .endScan 0x6b84b48d1b46268821894d32bc044bdd19300aa46b84b44c5b462688390c2b1a4d03d4c59228b1846b84b2919b462688),
(161, .endScan 0x862534f0ca130f746c420a91ae0e9134ad189a203513523395a3134428b8694e0e3462688),
(148, .endScan 0xd44d6919c68c4d1043219a65780897ba3260145a190cd3c3284c3dd1b10822c6a26b48ce3462688),
(146, .endScan 0x5b84d8872b46268821894d32bc044bdd19300a2e8b86b0e0e3462688),
(145, .endScan 0x21894d3c3284c3dd1b10822e8b869660cb462688),
(138, .endScan 0x2190d4bc3284c3dd1b1082a68b8690e0eb462688),
(137, .endScan 0x6b8396518b462688),
(133, .endScan 0x6b839691a3462688),
(131, .endScan 0x28b86961c1b462688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_321_268_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [321]) ++ [268]) t_d584_518_321_268 = true := by
  simp only [t_d584_518_321_268, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_321_266 : Tree := .layer 0x610882086b00b9d3a3462688 0x21e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(176, .endScan 0xeb83d618d295a210eca43526814f730a48c063876543a9120b7a984356021c3b2a1d48905bd4c21ab1086dc06a0e723462688),
(168, .endScan 0x1a8d85a438ca5234400d759a86594a4688606e168ce32948d10743865a9120b798a3456120ba1c32d48905bcc51a2b10870370b60cd94a4688),
(162, .endScan 0x17580660dd1a3134410c866995e0225ee8c580952864334f0ca130f746c240a91ac033ba1ad189a202dc2bc4499a3134406b00ce9d2b462688),
(161, .endScan 0x862534f0ca130f746c240a91ac02d3a66d189a202dc35c448da3134406b00ba9d1b462688),
(148, .endScan 0x30b84acd1a346268821894d32bc044bdd18b0122c5b86af1123462688),
(146, .endScan 0xb701a1d5c68c4d1043219a65780897ba3160245a190cd3c3284c3dd1b09022c6b00ae9d33462688),
(145, .endScan 0x21894d3c3284c3dd1b09022c6b00b9dd0b462688),
(140, .endScan 0x2190d4bc3284c3dd1b0902a68b8690e0dd462688),
(137, .endScan 0x6b00b9dd0b462688),
(133, .endScan 0x6b00b9d333462688),
(131, .endScan 0x6b00b9d3a3462688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_321_266_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [321]) ++ [266]) t_d584_518_321_266 = true := by
  simp only [t_d584_518_321_266, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_321_176 : Tree := .layer 0x2dc06ac1ce4462688 0x7652198340a7b985246031bb2a1cc0905bd4c21ab010dd950e60482dea610d58482eca87302416f53086ac421 [(131, .endScan 0x3ae0deb0c4a5688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_321_176_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [321]) ++ [176]) t_d584_518_321_176 = true := by
  simp only [t_d584_518_321_176, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_321_168 : Tree := .layer 0x2dc06941d1b462688 0x0 [(148, .endScan 0x3a1d32cc0905bcd41a2b10845c26ba90e3462688),
(146, .endScan 0x3a1d32cc0905bcd41a2b0906dc06a0e8e3462688),
(145, .endScan 0x2dc069468cb462688),
(133, .endScan 0x2d1869462e3462688),
(131, .endScan 0x25c06a68c634e2688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_321_168_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [321]) ++ [168]) t_d584_518_321_168 = true := by
  simp only [t_d584_518_321_168, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_321_162 : Tree := .layer 0x6b00cdd3a5462688 0x0 [(148, .endScan 0x3b290d449a053dcc12a309875a05c0bd23462688),
(145, .endScan 0x3a190cc52b04bdd4109b2a046b00cddd0d462688),
(140, .endScan 0x2ea06a21cdc462688),
(137, .endScan 0x6b00cddd0d462688),
(133, .endScan 0x6b808e539d462688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_321_162_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [321]) ++ [162]) t_d584_518_321_162 = true := by
  simp only [t_d584_518_321_162, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_321_161 : Tree := .layer 0x6b00b9d3a3462688 0x0 [(148, .endScan 0x3b290d449a053dcc12a3018c5b86af1123462688),
(146, .endScan 0x3a190c4d2b04bdd4109b22868a30cf1963462688),
(140, .endScan 0x28b8694e0dc462688),
(138, .endScan 0x5b80d0e75c462688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_321_161_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [321]) ++ [161]) t_d584_518_321_161 = true := by
  simp only [t_d584_518_321_161, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_321_148 : Tree := .layer 0x5b86ade224462688 0x0 [(138, .endScan 0x5b86af111c462688),
(137, .endScan 0x5b86ade10c462688),
(131, .endScan 0x33a04ba839c462688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_321_148_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [321]) ++ [148]) t_d584_518_321_148 = true := by
  simp only [t_d584_518_321_148, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_321_146 : Tree := .layer 0x30a18ba1b9c462688 0x0 [(140, .endScan 0x28b86b0e0dc462688),
(137, .endScan 0x30a18ba5ccc462688),
(133, .endScan 0x5b80ce1d5c462688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_321_146_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [321]) ++ [146]) t_d584_518_321_146 = true := by
  simp only [t_d584_518_321_146, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_321_145 : Tree := .layer 0x6b00b9bba1462688 0x0 [(140, .endScan 0x28b869660d9462688),
(138, .endScan 0x6b00b9dd19462688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_321_145_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [321]) ++ [145]) t_d584_518_321_145 = true := by
  simp only [t_d584_518_321_145, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_321_140 : Tree := .layer 0x28b86961c1b462688 0x0 [(131, .endScan 0x26a03d691a3462688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_321_140_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [321]) ++ [140]) t_d584_518_321_140 = true := by
  simp only [t_d584_518_321_140, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_321_138 : Tree := .layer 0x6b00b9d3a3462688 0x0 [(133, .endScan 0x5b80d19d63462688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_321_138_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [321]) ++ [138]) t_d584_518_321_138 = true := by
  simp only [t_d584_518_321_138, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_321_137 : Tree := .layer 0x6b00b9bba1462688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_321_137_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [321]) ++ [137]) t_d584_518_321_137 = true := by
  simp only [t_d584_518_321_137, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_321_133 : Tree := .layer 0x5b80d1c3ab462688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_321_133_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [321]) ++ [133]) t_d584_518_321_133 = true := by
  simp only [t_d584_518_321_133, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_321_131 : Tree := .layer 0x6b00b9ba74462688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_321_131_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [321]) ++ [131]) t_d584_518_321_131 = true := by
  simp only [t_d584_518_321_131, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_321 : Tree := .layer 0x0 0xf0ca86421752f0ca86421786543210ba978654321080 [(304, t_d584_518_321_304), (296, t_d584_518_321_296), (290, t_d584_518_321_290), (276, t_d584_518_321_276), (274, t_d584_518_321_274), (268, t_d584_518_321_268), (266, t_d584_518_321_266), (176, t_d584_518_321_176), (168, t_d584_518_321_168), (162, t_d584_518_321_162), (161, t_d584_518_321_161), (148, t_d584_518_321_148), (146, t_d584_518_321_146), (145, t_d584_518_321_145), (140, t_d584_518_321_140), (138, t_d584_518_321_138), (137, t_d584_518_321_137), (133, t_d584_518_321_133), (131, t_d584_518_321_131)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_321_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [321]) t_d584_518_321 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_d584_518_321_304_ok, t_d584_518_321_296_ok, t_d584_518_321_290_ok, t_d584_518_321_276_ok, t_d584_518_321_274_ok, t_d584_518_321_268_ok, t_d584_518_321_266_ok, t_d584_518_321_176_ok, t_d584_518_321_168_ok, t_d584_518_321_162_ok, t_d584_518_321_161_ok, t_d584_518_321_148_ok, t_d584_518_321_146_ok, t_d584_518_321_145_ok, t_d584_518_321_140_ok, t_d584_518_321_138_ok, t_d584_518_321_137_ok, t_d584_518_321_133_ok, t_d584_518_321_131_ok, Bool.and_self]

private def t_d584_518_304_259 : Tree := .layer 0x810482068c50bae0e18e2688 0x43cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(168, .endScan 0x28cae181b1b86268832a18943cd03c5d4a0298b150e1d96a4482de628d15848232b85c0cadc3134428cae181b1b862688),
(162, .endScan 0x1b5035a0b8d43134405cc5da885a86268861b514172b50c4d10654321a987087ba95410632b2909a43d483c55ca8a1031f6a06b4171a862688),
(161, .endScan 0x36145d4885a8e2688617036e10b51c4d10654321a987087ba95401632b2909a43d483c55ca8210b1e8ba8cf111a862688),
(148, .endScan 0xd421aea2326389a202e580b9ca4c7134428d8537070a8e2688),
(146, .endScan 0x61aea2b06151c4d101711aea232a389a2186d4560ca547134430d7515830a8e2688),
(145, .endScan 0xd851756232a189a21a80f5d446543134428bae0f310a862688),
(140, .endScan 0x28c85d707098e2688),
(138, .endScan 0x146285b8398c7134428c50b707318e2688),
(137, .endScan 0x28c50bae1198e2688),
(133, .endScan 0x28c50bae0e18e2688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_304_259_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [304]) ++ [259]) t_d584_518_304_259 = true := by
  simp only [t_d584_518_304_259, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_304_168 : Tree := .layer 0x0 0x0 [(148, .endScan 0x1486ecb302416f31468ac421),
(146, .endScan 0x1486ecb302416f31468ac241),
(145, .endScan 0x6a85da870b862688),
(133, .endScan 0x28cae181ae3862688),
(131, .endScan 0x28cae181ae3862688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_304_168_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [304]) ++ [168]) t_d584_518_304_168 = true := by
  simp only [t_d584_518_304_168, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_304_162 : Tree := .layer 0x0 0x0 [(148, .endScan 0xeca435126814f7304a8c261),
(145, .endScan 0x3a190cc52b04bdd4109b2a068bae18388b862688),
(140, .endScan 0x0),
(137, .endScan 0x30d750a870b862688),
(133, .endScan 0x28cf5141ca3862688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_304_162_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [304]) ++ [162]) t_d584_518_304_162 = true := by
  simp only [t_d584_518_304_162, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_304_161 : Tree := .layer 0x28cd0bb1163862688 0x0 [(148, .endScan 0x3b290d449a053dcc12a3018f5185285d0b8e2688),
(146, .endScan 0x3a190c4d2b04bdd4109b22870a75085d0b8e2688),
(140, .endScan 0x35181aa8d0b8e2688),
(138, .endScan 0x30d70b4888b8e2688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_304_161_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [304]) ++ [161]) t_d584_518_304_161 = true := by
  simp only [t_d584_518_304_161, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_304_148 : Tree := .layer 0x0 0x0 [(138, .endScan 0x0),
(137, .endScan 0x35086ba88598e2688),
(131, .endScan 0x28d853707118e2688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_304_148_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [304]) ++ [148]) t_d584_518_304_148 = true := by
  simp only [t_d584_518_304_148, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_304_146 : Tree := .layer 0x0 0x0 [(140, .endScan 0x0),
(137, .endScan 0x35c30aa83198e2688),
(133, .endScan 0x18bb51702a18e2688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_304_146_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [304]) ++ [146]) t_d584_518_304_146 = true := by
  simp only [t_d584_518_304_146, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_304_145 : Tree := .layer 0x30af31551a1862688 0x0 [(140, .endScan 0x30a86b58d19862688),
(138, .endScan 0x30d70b58899862688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_304_145_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [304]) ++ [145]) t_d584_518_304_145 = true := by
  simp only [t_d584_518_304_145, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_304_140 : Tree := .layer 0x0 0x0 [(131, .endScan 0xd706a9ce5862688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_304_140_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [304]) ++ [140]) t_d584_518_304_140 = true := by
  simp only [t_d584_518_304_140, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_304_138 : Tree := .layer 0x0 0x0 [(133, .endScan 0xd6b0b531e862688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_304_138_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [304]) ++ [138]) t_d584_518_304_138 = true := by
  simp only [t_d584_518_304_138, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_304_137 : Tree := .layer 0xd6e0d52e6862688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_304_137_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [304]) ++ [137]) t_d584_518_304_137 = true := by
  simp only [t_d584_518_304_137, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_304_133 : Tree := .layer 0xd6e0d53a3862688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_304_133_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [304]) ++ [133]) t_d584_518_304_133 = true := by
  simp only [t_d584_518_304_133, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_304_131 : Tree := .layer 0xd6e0d539c862688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_304_131_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [304]) ++ [131]) t_d584_518_304_131 = true := by
  simp only [t_d584_518_304_131, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_304 : Tree := .layer 0x0 0x786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842652187340a8b975246031b2a1c38905c54ba1ab010d950e1c482e2a5d0d58482ca870e2417152e86ac421 [(259, t_d584_518_304_259), (168, t_d584_518_304_168), (162, t_d584_518_304_162), (161, t_d584_518_304_161), (148, t_d584_518_304_148), (146, t_d584_518_304_146), (145, t_d584_518_304_145), (140, t_d584_518_304_140), (138, t_d584_518_304_138), (137, t_d584_518_304_137), (133, t_d584_518_304_133), (131, t_d584_518_304_131)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_304_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [304]) t_d584_518_304 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_d584_518_304_259_ok, t_d584_518_304_168_ok, t_d584_518_304_162_ok, t_d584_518_304_161_ok, t_d584_518_304_148_ok, t_d584_518_304_146_ok, t_d584_518_304_145_ok, t_d584_518_304_140_ok, t_d584_518_304_138_ok, t_d584_518_304_137_ok, t_d584_518_304_133_ok, t_d584_518_304_131_ok, Bool.and_self]

private def t_d584_518_296_276 : Tree := .layer 0x0 0x9436587120b89a73456210ca1b2c38905c4d39a2b108650d961c482e269cd158843286cb0e2417134e68ac4219436587120b89a7345621090f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c843286cb0e2417134e68ac421 [(162, .endScan 0xb80d5098d85b89a213486cb0e2417134e68ac4219a436587120b89a734562108b86ba868c8cc4d10),
(161, .endScan 0x13486cb0e2417134e68ac4219a436587120b89a73456210cd21b2c38905c4d39a2b10868d84ab0a616e2688),
(133, .endScan 0xd740ae2e5662688),
(131, .endScan 0xd740ae31d662688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_296_276_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [296]) ++ [276]) t_d584_518_296_276 = true := by
  simp only [t_d584_518_296_276, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_296_274 : Tree := .layer 0x0 0x250d961c482e269cd1584829436587120b89a73456120ca1b2c38905c4d39a2b090650d961c482e269cd158483286cb0e2417134e68ac2419436587120b89a7345612090f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c843286cb0e2417134e68ac241 [(162, .endScan 0x1a8c2eb0230b713442690d961c482e269cd1584833486cb0e2417134e68ac241d85a1033585b89a20),
(161, .endScan 0x13486cb0e2417134e68ac2419a436587120b89a73456120cd21b2c38905c4d39a2b090689b0b702a16e2688),
(133, .endScan 0x28d6e081ce4662688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_296_274_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [296]) ++ [274]) t_d584_518_296_274 = true := by
  simp only [t_d584_518_296_274, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_296_273 : Tree := .layer 0x410542068d6e810d19662688 0x8796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(162, .endScan 0xa26b8615385989a20ca8734250e116f526a80c25d8036a0f191a95a202e1aea4232371344289ae1856a1662688),
(161, .endScan 0x35ba605195b89a20ca42690f520f1572a0648c3d60c08b9585b89a2186c25a1ab0b3134430bb09686a1662688),
(148, .endScan 0x6ba054c773313441950e684a1c22dea4d5018862e1ae94230b7134400d740a98ee662688),
(146, .endScan 0x5d605ab98b313441950e684a1c22dea4d50184b85c2aa3330b5234428d6e0868e1662688),
(140, .endScan 0x1b010da83c6352b4406826ab064d6a5688),
(138, .endScan 0x106b70d4284b7134428d7417028c6e2688),
(137, .endScan 0xd74a2e68c662688),
(133, .endScan 0x28d6e810ce1662688),
(131, .endScan 0x28d6e810d19662688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_296_273_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [296]) ++ [273]) t_d584_518_296_273 = true := by
  simp only [t_d584_518_296_273, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_296_261 : Tree := .layer 0x410542068d6e81039c662688 0x8796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(162, .endScan 0x303551a86647a268810c39a2b4d03cd45918ab2070bb0aa8664662688390c2b1a4d03d4c59228b18683ae1842a56e2688),
(161, .endScan 0x28d741604716e268832a190d4c3843dd4a981320c5986ba84616e26883290bc1a4d03d45c9228318f51858750a16e2688),
(148, .endScan 0x1ae815c5d8cc4d10a321ae81995989a202e17694230b7134400d740ae2ec662688),
(146, .endScan 0xa0eb8681195b89a2185c2aa433335234428d6e081ce4662688),
(145, .endScan 0x36144aa8c616e2688290b1a4d3c043d4d901aa30e8d6e810ccc662688),
(140, .endScan 0x2190bc2b5483cc5d118832a6d026b910cc6a6688),
(138, .endScan 0x28d741740896e2688),
(137, .endScan 0x30355830acc7a2688),
(131, .endScan 0x28d6e81039c662688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_296_261_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [296]) ++ [261]) t_d584_518_296_261 = true := by
  simp only [t_d584_518_296_261, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_296_259 : Tree := .layer 0x4104c20683acc161616e2688 0x8796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(162, .endScan 0x168c35c21713313441950c86a61c21eea54c4190a430e68ad340f3516462ac811661aea1989989a2146b8610d313713442d186b842e2662688),
(161, .endScan 0x654321a987087ba953016428d04d550ce2d4ad10c25d4518989b89a202e1a5d483137134428d689b02e2662688),
(148, .endScan 0xa35c4682989b89a2035172d413237134428d660b0b096e2688),
(146, .endScan 0x518dc141ac2dc4d10da817581989989a202e1ae54330b52344283ae086b216e2688),
(145, .endScan 0xd4612ea0989b89a2168135c8330b53344283ae810b316e2688),
(140, .endScan 0x6826ab50c96a5688),
(138, .endScan 0x2190bc2b5483cc5d099032a68d7417404a6e2688),
(137, .endScan 0x28d6e8340ca662688),
(133, .endScan 0x283acc161616e2688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_296_259_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [296]) ++ [259]) t_d584_518_296_259 = true := by
  simp only [t_d584_518_296_259, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_296_162 : Tree := .layer 0x0 0x0 [(148, .endScan 0xeca435126814f7304a8c261),
(145, .endScan 0x3a190cc52b04bdd4109b2a070bb0aa88cc662688),
(140, .endScan 0x0),
(137, .endScan 0x309750a8ccc662688),
(133, .endScan 0x28d68d8429c662688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_296_162_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [296]) ++ [162]) t_d584_518_296_162 = true := by
  simp only [t_d584_518_296_162, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_296_161 : Tree := .layer 0x28990d7035c662688 0x0 [(148, .endScan 0x3b290d449a053dcc12a3018c5c34ba908c6e2688),
(146, .endScan 0x3a190c4d2b04bdd4109b2286e806b4628c6e2688),
(140, .endScan 0x36021b6078a6a5688),
(138, .endScan 0xd6e9a828c6e2688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_296_161_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [296]) ++ [161]) t_d584_518_296_161 = true := by
  simp only [t_d584_518_296_161, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_296_148 : Tree := .layer 0x0 0x0 [(138, .endScan 0x0),
(137, .endScan 0x28d711a0a8c6e2688),
(131, .endScan 0xd740ae31d662688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_296_148_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [296]) ++ [148]) t_d584_518_296_148 = true := by
  simp only [t_d584_518_296_148, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_296_146 : Tree := .layer 0x0 0x0 [(140, .endScan 0x0),
(137, .endScan 0x283ae1a0a8c6e2688),
(133, .endScan 0xbac0b1ae6662688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_296_146_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [296]) ++ [146]) t_d584_518_296_146 = true := by
  simp only [t_d584_518_296_146, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_296_145 : Tree := .layer 0x28d6e810d19662688 0x0 [(140, .endScan 0x36021b5078c6a5688),
(138, .endScan 0x36144aa838c6e2688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_296_145_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [296]) ++ [145]) t_d584_518_296_145 = true := by
  simp only [t_d584_518_296_145, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_296_140 : Tree := .layer 0x0 0x0 [(131, .endScan 0x36021b540f16a5688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_296_140_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [296]) ++ [140]) t_d584_518_296_140 = true := by
  simp only [t_d584_518_296_140, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_296_138 : Tree := .layer 0x0 0x0 [(133, .endScan 0x20d6e1a90a16e2688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_296_138_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [296]) ++ [138]) t_d584_518_296_138 = true := by
  simp only [t_d584_518_296_138, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_296_137 : Tree := .layer 0x30974a15199662688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_296_137_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [296]) ++ [137]) t_d584_518_296_137 = true := by
  simp only [t_d584_518_296_137, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_296_133 : Tree := .layer 0x28d6e81039c662688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_296_133_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [296]) ++ [133]) t_d584_518_296_133 = true := by
  simp only [t_d584_518_296_133, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_296_131 : Tree := .layer 0x28d6e8103a3662688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_296_131_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [296]) ++ [131]) t_d584_518_296_131 = true := by
  simp only [t_d584_518_296_131, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_296 : Tree := .layer 0x0 0xf0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c8420 [(276, t_d584_518_296_276), (274, t_d584_518_296_274), (273, t_d584_518_296_273), (261, t_d584_518_296_261), (259, t_d584_518_296_259), (162, t_d584_518_296_162), (161, t_d584_518_296_161), (148, t_d584_518_296_148), (146, t_d584_518_296_146), (145, t_d584_518_296_145), (140, t_d584_518_296_140), (138, t_d584_518_296_138), (137, t_d584_518_296_137), (133, t_d584_518_296_133), (131, t_d584_518_296_131)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_296_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [296]) t_d584_518_296 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_d584_518_296_276_ok, t_d584_518_296_274_ok, t_d584_518_296_273_ok, t_d584_518_296_261_ok, t_d584_518_296_259_ok, t_d584_518_296_162_ok, t_d584_518_296_161_ok, t_d584_518_296_148_ok, t_d584_518_296_146_ok, t_d584_518_296_145_ok, t_d584_518_296_140_ok, t_d584_518_296_138_ok, t_d584_518_296_137_ok, t_d584_518_296_133_ok, t_d584_518_296_131_ok, Bool.and_self]

private def t_d584_518_290_276 : Tree := .layer 0x0 0x244958d1e022a6dc91458c3224ac68f011536e48a2c61244958d1e022a6dc91458c3224ac68f011536e48a2c6191256347808a9b72451630a1e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c842ca432f06815172e4a8c261 [(161, .endScan 0x60350a179db0c4d109a1256347808a9b72451630cd092b1a3c0454db9228b184616e08bd2c662688),
(138, .endScan 0x15224ac68f011536e48a2c61),
(137, .endScan 0x51ae0b570c662688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_290_276_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [290]) ++ [276]) t_d584_518_290_276 = true := by
  simp only [t_d584_518_290_276, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_290_273 : Tree := .layer 0x610882085135c16761662688 0x21e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c84286430f2ac13174e426ca81 [(161, .endScan 0xa04d72ac3c6189a2030d6045eb2b313441950c86a61c21eea544118ca30b704f494b313440612dc13d29662688),
(148, .endScan 0x4c1dc10ba52cc4d10146b82d6385989a2140d72d5870c31344051ae0b3b21662688),
(146, .endScan 0x180aee528d0b313441950c49e2a41e2ea5040d58a28d72c6072b313440519dcb1825662688),
(140, .endScan 0x2897059d98b313440512e0b3b31662688),
(138, .endScan 0x3096e4c8cec3134428135cb5619862688),
(137, .endScan 0x5135c16b19662688),
(133, .endScan 0x5135c16729662688),
(131, .endScan 0x5135c16761662688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_290_273_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [290]) ++ [273]) t_d584_518_290_273 = true := by
  simp only [t_d584_518_290_273, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_290_268 : Tree := .layer 0x0 0x122468acf011356e462ac81912345678089ab72315640c891a2b3c044d5b918ab206448d159e0226adc8c559024891a2b3c044d5b918ab2050f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(161, .endScan 0x2190ab4d43843cdd0a99032461a845cd2d6626884d091a2b3c044d5b918ab206e1ac0817a5662688),
(146, .endScan 0x2a448d159e0226adc8c55903522468acf011356e462ac81),
(145, .endScan 0x4d091a2b3c044d5b918ab206e12e083d0d662688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_290_268_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [290]) ++ [268]) t_d584_518_290_268 = true := by
  simp only [t_d584_518_290_268, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_290_265 : Tree := .layer 0xa10882085135c16ae1662688 0x10f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(161, .endScan 0x654321a987087ba95103642cc2dc10d1d2cc4d10146772b04c5989a2028d7055c98b313442615dc10d29662688),
(148, .endScan 0x946b82c1ca5989a2140d72c5872c31344051ae0b5721662688),
(146, .endScan 0xc0577284695989a2028d72d6070b313440519dcb5821662688),
(145, .endScan 0x190d449e2681e2e68c41158b7097043466b313442e11dc10d0d662688),
(140, .endScan 0x289705ab98b313440512e0b5731662688),
(138, .endScan 0x3096e4e8ccc313440612dc9dc19862688),
(133, .endScan 0x5135c16b19662688),
(131, .endScan 0x5135c16ae1662688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_290_265_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [290]) ++ [265]) t_d584_518_290_265 = true := by
  simp only [t_d584_518_290_265, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_290_261 : Tree := .layer 0x610882085135c162e5662688 0x10f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(161, .endScan 0x301750a1ceb8626884c2dc1031dccc4d10652134a987087ab95102463b290bc1a4d03d45c9228309c5135c11735662688),
(148, .endScan 0x4a1d196226acc4d10146b82c6395989a2140d72c6871c31344051ae0b1725662688),
(146, .endScan 0x146772d4191989a2028d72d48723313440519dcb5224662688),
(145, .endScan 0x184b72643ba189a202897059cc6b3134405135c1670d662688),
(140, .endScan 0x2190bc2b5483cc5d118832a4512e0b1735662688),
(138, .endScan 0x612dc9d21e862688),
(137, .endScan 0x5135c1631d662688),
(131, .endScan 0x2519d196225662688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_290_261_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [290]) ++ [261]) t_d584_518_290_261 = true := by
  simp only [t_d584_518_290_261, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_290_161 : Tree := .layer 0x2615dc103a5662688 0x0 [(148, .endScan 0x3b290d449a053dcc12a3018c616e08bd25662688),
(146, .endScan 0x3a190c4d2b04bdd4109b228461ad08b9a5662688),
(140, .endScan 0x2616e081d1d662688),
(138, .endScan 0x301750a179d862688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_290_161_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [290]) ++ [161]) t_d584_518_290_161 = true := by
  simp only [t_d584_518_290_161, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_290_148 : Tree := .layer 0x0 0x0 [(138, .endScan 0x0),
(137, .endScan 0x51ae0b570c662688),
(131, .endScan 0x251ae0b02e5662688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_290_148_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [290]) ++ [148]) t_d584_518_290_148 = true := by
  simp only [t_d584_518_290_148, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_290_146 : Tree := .layer 0x0 0x0 [(140, .endScan 0x0),
(137, .endScan 0x519dcb580c662688),
(133, .endScan 0x3015dca1a34662688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_290_146_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [290]) ++ [146]) t_d584_518_290_146 = true := by
  simp only [t_d584_518_290_146, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_290_145 : Tree := .layer 0x5135c16761662688 0x0 [(140, .endScan 0x512e0b3b31662688),
(138, .endScan 0x612dc99c1d862688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_290_145_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [290]) ++ [145]) t_d584_518_290_145 = true := by
  simp only [t_d584_518_290_145, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_290_140 : Tree := .layer 0x0 0x0 [(131, .endScan 0x512e0b52e6662688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_290_140_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [290]) ++ [140]) t_d584_518_290_140 = true := by
  simp only [t_d584_518_290_140, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_290_138 : Tree := .layer 0x0 0x0 [(133, .endScan 0x612dc9d233862688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_290_138_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [290]) ++ [138]) t_d584_518_290_138 = true := by
  simp only [t_d584_518_290_138, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_290_137 : Tree := .layer 0x5135c16ae1662688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_290_137_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [290]) ++ [137]) t_d584_518_290_137 = true := by
  simp only [t_d584_518_290_137, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_290_133 : Tree := .layer 0x5135c16a63662688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_290_133_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [290]) ++ [133]) t_d584_518_290_133 = true := by
  simp only [t_d584_518_290_133, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_290_131 : Tree := .layer 0x5135c16a5c662688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_290_131_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [290]) ++ [131]) t_d584_518_290_131 = true := by
  simp only [t_d584_518_290_131, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_290 : Tree := .layer 0x0 0x1e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c8420 [(276, t_d584_518_290_276), (273, t_d584_518_290_273), (268, t_d584_518_290_268), (265, t_d584_518_290_265), (261, t_d584_518_290_261), (161, t_d584_518_290_161), (148, t_d584_518_290_148), (146, t_d584_518_290_146), (145, t_d584_518_290_145), (140, t_d584_518_290_140), (138, t_d584_518_290_138), (137, t_d584_518_290_137), (133, t_d584_518_290_133), (131, t_d584_518_290_131)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_290_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [290]) t_d584_518_290 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_d584_518_290_276_ok, t_d584_518_290_273_ok, t_d584_518_290_268_ok, t_d584_518_290_265_ok, t_d584_518_290_261_ok, t_d584_518_290_161_ok, t_d584_518_290_148_ok, t_d584_518_290_146_ok, t_d584_518_290_145_ok, t_d584_518_290_140_ok, t_d584_518_290_138_ok, t_d584_518_290_137_ok, t_d584_518_290_133_ok, t_d584_518_290_131_ok, Bool.and_self]

private def t_d584_518_289_276 : Tree := .layer 0x6108820a81ae0d6364662688 0x43cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c842ca432f06815172e4a8c063 [(146, .endScan 0xca433468f0114f7248a0c27d43a3219996189a2180af237072c31344300ebc8dc25862688),
(145, .endScan 0x2e168c868cc66268832a1893c5483c5d4a011ab0e81ae0d1b34662688),
(140, .endScan 0x140b8358d9a331344281706b1b34662688),
(138, .endScan 0x30b66548ce3313440616cca9c1c662688),
(137, .endScan 0x281ae0d6b0c662688),
(133, .endScan 0x281ae0d632c662688),
(131, .endScan 0x281ae0d6364662688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_289_276_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [289]) ++ [276]) t_d584_518_289_276 = true := by
  simp only [t_d584_518_289_276, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_289_274 : Tree := .layer 0x610882083175c1631ca62688 0x43cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8428642f12ac13174e426c8a1 [(148, .endScan 0x635c1631d94c4d10d46a1a131b1989a2028d72c6076331344031ae0b18eca62688),
(145, .endScan 0x1950c49e2a41e2ea5004d58ba8b43426c6331344351750d098c662688),
(140, .endScan 0x18d70474765313440316e0b18f4a62688),
(138, .endScan 0x140d6e4708e331344281adc8e81c662688),
(137, .endScan 0x3175c168cca62688),
(133, .endScan 0x3175c162e4a62688),
(131, .endScan 0x3175c1631ca62688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_289_274_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [289]) ++ [274]) t_d584_518_289_274 = true := by
  simp only [t_d584_518_289_274, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_289_268 : Tree := .layer 0x8108820851ae811d5b862688 0x21e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(148, .endScan 0x28ba047579c31344190d449e2681e2e68c09158630b32a7072b313440517408eaf3862688),
(146, .endScan 0xc05af23468e189a21a8b4643331c313443016bc8dc23862688),
(145, .endScan 0x17094643466b31344051ae816acb862688),
(138, .endScan 0x2190ab3c4d03c4dd1018ab24612cca9c1d662688),
(137, .endScan 0x51ae811af3862688),
(133, .endScan 0x51ae811ceb862688),
(131, .endScan 0x51ae811d5b862688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_289_268_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [289]) ++ [268]) t_d584_518_289_268 = true := by
  simp only [t_d584_518_289_268, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_289_266 : Tree := .layer 0x8108820a01adc11ce3a62688 0x21e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(148, .endScan 0x806b82c5cae989a2170b4441e39c313442016e08e733a62688),
(146, .endScan 0x140d6e47071c31344190d449e2681e2e68c05158b40d72398b1c31344281adc8e623862688),
(145, .endScan 0x170d4441ea5c31344201adc1670ba62688),
(140, .endScan 0x2190ab3c4d03c4dd08192b2601ae08e72ba62688),
(137, .endScan 0x2e1ad11078b862688),
(133, .endScan 0x201adc11d1ba62688),
(131, .endScan 0x20175c162e3a62688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_289_266_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [289]) ++ [266]) t_d584_518_289_266 = true := by
  simp only [t_d584_518_289_266, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_289_148 : Tree := .layer 0x281ae0d6364662688 0x0 [(138, .endScan 0x616cca9c1c662688),
(137, .endScan 0x281ae0d6b0c662688),
(131, .endScan 0x2b1acc1035cc62688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_289_148_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [289]) ++ [148]) t_d584_518_289_148 = true := by
  simp only [t_d584_518_289_148, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_289_146 : Tree := .layer 0x3015d791b84862688 0x0 [(140, .endScan 0x3016bc8dc1c862688),
(137, .endScan 0x3515d190ccc862688),
(133, .endScan 0x5175cd621c862688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_289_146_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [289]) ++ [146]) t_d584_518_289_146 = true := by
  simp only [t_d584_518_289_146, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_289_145 : Tree := .layer 0x519dd02d59862688 0x0 [(140, .endScan 0x51ae816ad9862688),
(138, .endScan 0x2e12d190d19662688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_289_145_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [289]) ++ [145]) t_d584_518_289_145 = true := by
  simp only [t_d584_518_289_145, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_289_140 : Tree := .layer 0x51ae811d5b862688 0x0 [(131, .endScan 0x251ab191163c62688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_289_140_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [289]) ++ [140]) t_d584_518_289_140 = true := by
  simp only [t_d584_518_289_140, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_289_138 : Tree := .layer 0x612d995383662688 0x0 [(133, .endScan 0x281add11c23662688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_289_138_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [289]) ++ [138]) t_d584_518_289_138 = true := by
  simp only [t_d584_518_289_138, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_289_137 : Tree := .layer 0x519dd0235e862688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_289_137_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [289]) ++ [137]) t_d584_518_289_137 = true := by
  simp only [t_d584_518_289_137, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_289_133 : Tree := .layer 0x519dd0239d862688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_289_133_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [289]) ++ [133]) t_d584_518_289_133 = true := by
  simp only [t_d584_518_289_133, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_289_131 : Tree := .layer 0x519dd023ab862688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_289_131_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [289]) ++ [131]) t_d584_518_289_131 = true := by
  simp only [t_d584_518_289_131, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_289 : Tree := .layer 0x0 0x1e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca864210 [(276, t_d584_518_289_276), (274, t_d584_518_289_274), (268, t_d584_518_289_268), (266, t_d584_518_289_266), (148, t_d584_518_289_148), (146, t_d584_518_289_146), (145, t_d584_518_289_145), (140, t_d584_518_289_140), (138, t_d584_518_289_138), (137, t_d584_518_289_137), (133, t_d584_518_289_133), (131, t_d584_518_289_131)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_289_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [289]) t_d584_518_289 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_d584_518_289_276_ok, t_d584_518_289_274_ok, t_d584_518_289_268_ok, t_d584_518_289_266_ok, t_d584_518_289_148_ok, t_d584_518_289_146_ok, t_d584_518_289_145_ok, t_d584_518_289_140_ok, t_d584_518_289_138_ok, t_d584_518_289_137_ok, t_d584_518_289_133_ok, t_d584_518_289_131_ok, Bool.and_self]

private def t_d584_518_276 : Tree := .layer 0x0 0x1e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba97865432108 [(266, .layer 0x0 0x43cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(146, .endScan 0x2190d4ab3c044bdd0992302d0c86a559e0225ee84c91816ca8643530e10f7528426ca1),
(145, .endScan 0x2190ab4d43843cdd1218832ee168c98d0b862688),
(140, .endScan 0x5c28c991a570c4d10),
(137, .endScan 0x616cc9dc0b862688),
(133, .endScan 0x616cc9d233862688),
(131, .endScan 0x2016e0a9ce3c62688)]),
(265, .layer 0x6108820a81ae0d3d61862688 0x43cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(146, .endScan 0x321456879a0789ab2041365a190c3ab4d03cc5d118a302f50e8ca0ce1a62688),
(145, .endScan 0x616cc9e0e986268832a190d4c3843dd4a101b28e81ae0d3b31862688),
(140, .endScan 0x140b834f598c313442817069eb31862688),
(138, .endScan 0x30b664e8ccc313440616cc9dc19862688),
(133, .endScan 0x281ae0d3d29862688),
(131, .endScan 0x281ae0d3d61862688)]),
(259, .layer 0x41050206b1acc1606b862688 0x43cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(146, .endScan 0x32a190d4c3843dd4a108329c31ae0ae863a626882190c3ab4d03cc5d118a302c31ae0ae323a62688),
(145, .endScan 0x946a32c1b32989a2170b3042e65c313443316c19518b862688),
(140, .endScan 0x2b1660b0373862688),
(138, .endScan 0x2190bc2b5483cc5d0990322e51ae0862dca62688),
(137, .endScan 0x2b1acc1614b862688),
(133, .endScan 0x2b1acc1606b862688)]),
(146, .layer 0x0 0x0 [(140, .endScan 0x0),
(137, .endScan 0x350e8ca0ccca62688),
(133, .endScan 0x51ae6a621ca62688)]),
(145, .layer 0x281ae0d3366862688 0x0 [(140, .endScan 0x35160698bb1862688),
(138, .endScan 0x2e168c98d19862688)]),
(140, .layer 0x0 0x0 [(131, .endScan 0x2817069e366862688)]),
(138, .layer 0x0 0x0 [(133, .endScan 0x616cc9d233862688)]),
(137, .layer 0x281ae0d3d61862688 0x0 []),
(133, .layer 0x281ae0d3c65862688 0x0 []),
(131, .layer 0x281ae0d3c6c862688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_276_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [276]) t_d584_518_276 = true := by
  simp only [t_d584_518_276, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_274 : Tree := .layer 0x0 0x3c32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba97865432108 [(268, .layer 0x0 0x8796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(145, .endScan 0x2190ab4d43843cdd0a19032f016bca5c0b862688),
(138, .endScan 0x5035c99c23b0c4d10),
(137, .endScan 0x35168ca0ccb862688),
(133, .endScan 0x3016bca1a33862688),
(131, .endScan 0x316e0ae31e862688)]),
(265, .layer 0x41054207515d194199862688 0x8796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(145, .endScan 0x1950c86a61c21eea5040d94b80b5e53066c313443015d794c0d862688),
(140, .endScan 0x158d4658474c3134435168ca0cd9862688),
(138, .endScan 0x140d6e4c88f431344281adca161e862688),
(133, .endScan 0x3515d1940f1862688),
(131, .endScan 0x3175c15d19862688)]),
(261, .layer 0x410542045175cd4c43862688 0x8796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(145, .endScan 0xa06b729832e189a21a8b43506c5c31344351750d418b862688),
(140, .endScan 0x2190bc2b5483cc5d1188322c516e6a6233862688),
(138, .endScan 0x281adca1c1b862688),
(137, .endScan 0x5175cd4c0b862688),
(131, .endScan 0x519dc1439d862688)]),
(145, .layer 0x3015d794b81862688 0x0 [(140, .endScan 0x3016bca5c19862688),
(138, .endScan 0x281adca6619862688)]),
(140, .layer 0x0 0x0 [(131, .endScan 0x2b1ae081d1d862688)]),
(138, .layer 0x0 0x0 [(133, .endScan 0x281adc99c23862688)]),
(137, .layer 0x3515d194199862688 0x0 []),
(133, .layer 0x3015d794346862688 0x0 []),
(131, .layer 0x3175c15c63862688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_274_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [274]) t_d584_518_274 = true := by
  simp only [t_d584_518_274, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_273 : Tree := .layer 0x0 0x3c32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19084 [(268, .layer 0x8108820851ae814d5b262688 0x10f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(138, .endScan 0x2190ab3c4d03c4dd1018a32ee128c98d1d262688),
(137, .endScan 0x51ae814af3262688),
(133, .endScan 0x51ae814ceb262688),
(131, .endScan 0x51ae814d5b262688)]),
(266, .layer 0x41054206e12d1931a3262688 0x10f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(140, .endScan 0x2190ab3c4d03c4dd0819232ee128c98d2b262688),
(137, .endScan 0x612d993c0ba62688),
(133, .endScan 0x2e12d193133262688),
(131, .endScan 0x201adc15ce3262688)]),
(140, .layer 0x51ae814d5b262688 0x0 [(131, .endScan 0x251ab196163262688)]),
(138, .layer 0x2e12d1931a3262688 0x0 [(133, .endScan 0x281add13c23262688)]),
(137, .layer 0x3175d02b19c62688 0x0 []),
(133, .layer 0x3175d02a5cc62688 0x0 []),
(131, .layer 0x3175d02a63c62688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_273_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [273]) t_d584_518_273 = true := by
  simp only [t_d584_518_273, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_268 : Tree := .layer 0x0 0x3c32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842 [(259, .layer 0x4104c20651ab19622c662688 0x21e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(138, .endScan 0x2190cd2b43844bdd118832a601ae0a9cdca62688),
(137, .endScan 0x2616bc1518c662688),
(133, .endScan 0x251ab19622c662688)]),
(138, .layer 0x0 0x0 [(133, .endScan 0x281ae899c23a62688)]),
(137, .layer 0x51ae81435e662688 0x0 []),
(133, .layer 0x51ae81439d662688 0x0 []),
(131, .layer 0x51ae8143ab662688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_268_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [268]) t_d584_518_268 = true := by
  simp only [t_d584_518_268, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_266 : Tree := .layer 0x0 0x786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842 [(261, .layer 0x4105420681add13384662688 0x43cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(137, .endScan 0x2e1ad11318c662688),
(131, .endScan 0x28135c13c65662688)]),
(137, .layer 0x612d993b81662688 0x0 []),
(133, .layer 0x612d993a46662688 0x0 []),
(131, .layer 0x201adc1539c662688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_266_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [266]) t_d584_518_266 = true := by
  simp only [t_d584_518_266, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_265 : Tree := .layer 0x0 0x786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 [(133, .layer 0x3175d02b9c262688 0x0 []),
(131, .layer 0x3175d02ba3262688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_265_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [265]) t_d584_518_265 = true := by
  simp only [t_d584_518_265, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_261 : Tree := .layer 0x0 0xf0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 [(131, .layer 0x3175d02b8b862688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_261_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [261]) t_d584_518_261 = true := by
  simp only [t_d584_518_261, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518_259 : Tree := .layer 0x0 0x1e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_259_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) ++ [259]) t_d584_518_259 = true := by
  simp only [t_d584_518_259, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_518 : Tree := .layer 0x0 0x0 [(324, t_d584_518_324), (322, t_d584_518_322), (321, t_d584_518_321), (304, t_d584_518_304), (296, t_d584_518_296), (290, t_d584_518_290), (289, t_d584_518_289), (276, t_d584_518_276), (274, t_d584_518_274), (273, t_d584_518_273), (268, t_d584_518_268), (266, t_d584_518_266), (265, t_d584_518_265), (261, t_d584_518_261), (259, t_d584_518_259)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_518_ok : valid 3 ((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [518]) t_d584_518 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_d584_518_324_ok, t_d584_518_322_ok, t_d584_518_321_ok, t_d584_518_304_ok, t_d584_518_296_ok, t_d584_518_290_ok, t_d584_518_289_ok, t_d584_518_276_ok, t_d584_518_274_ok, t_d584_518_273_ok, t_d584_518_268_ok, t_d584_518_266_ok, t_d584_518_265_ok, t_d584_518_261_ok, t_d584_518_259_ok, Bool.and_self]

private def t_d584_515_324 : Tree := .layer 0x0 0xcb0e428615712ec8a4621658721430ab8976452310b2c390a1855c4bb2291885961c850c2ae25d9148c42cb0e428615712ec8a4621 [(194, .layer 0x5c716039ad4a4688 0x3a190cc3284bdd431882a141d0c8596601e6ea184d410a [(176, .endScan 0xeca875124216f530ac8624176543a89210b7a985643102bb2a1d449085bd4c2b21890462c6831ae54a5688),
(161, .endScan 0x743219a865097ba86310254bb290cc521853dcc2312881e83b4606ad5464688),
(148, .endScan 0x3b290d44a1853dcc231289868da3016acd464688),
(145, .endScan 0x3a190cd43284bdd43188122ebc04c46acd4a4688),
(140, .endScan 0x2e0e0c16acd464688),
(133, .endScan 0x6a1c385ccd4a4688)]),
(176, .layer 0x635cc0635d4a4688 0x3b290cc1a053dcc29230985d950e60482dea610d58482eca87302416f53086ac421 []),
(168, .layer 0x28d5604686b4e4688 0x1d0d9660482de6a0d15840a [(148, .endScan 0x6ba0391a2b4e4688),
(134, .endScan 0x5d7402e2cb4a4688)]),
(162, .layer 0x283ae60695a464688 0x0 [(148, .endScan 0x3290d3c49a053c5c92a309868d73034aca464688),
(145, .endScan 0x3aa190d34c03cdd40a8219368c68cc6762464688),
(140, .endScan 0x28373034af2464688),
(137, .endScan 0x53ae0c695a464688),
(133, .endScan 0x283ae60695a464688)]),
(148, .layer 0x28d74602d59464688 0x0 [(138, .endScan 0x28d74016ad9464688)]),
(146, .layer 0x35a28cc38714a4688 0x0 [(140, .endScan 0x28d5e0343594a4688),
(137, .endScan 0x30a6bc059994a4688),
(133, .endScan 0x28d6bc068594a4688)]),
(140, .layer 0x5d716039a94a4688 0x0 []),
(138, .layer 0x6a2b985cc94a4688 0x0 [(133, .endScan 0x283abc069594a4688)]),
(134, .layer 0x3bae805c594a4688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_515_324_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [515]) ++ [324]) t_d584_515_324 = true := by
  simp only [t_d584_515_324, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_515_322_304 : Tree := .layer 0x81048205d1ae0463644e2688 0x8796543210ba9786543210b2a1cbc1085c54bab218905950e5e0842e2a5d590c40aca872f04217152eac86241 [(193, .endScan 0x14622ec1c7623134421d0c86a59425eea18c0550b46173c1c3623134419486690de0229ee5158480eca4334f086150f728ca420765439a217808b7a95461302b2a1cd3c1085c3d4ab2188168c45cf072c462688),
(168, .endScan 0x1a8a31a318e2713441950ea5e0842e1ea5590c482ca8752f042170f52ac862056543a978210b87a95643120b2a1d4bc1085c3d4ab218907514634631c4e2688),
(162, .endScan 0x2e370d438e2313441950ea485e022dea55184c0aca875242f0116f52a8c26416543a9217808b7a95461302b290cd3c218543dca32909845c6e1a871c462688),
(161, .endScan 0x518e0f512b88c4d104321879a560978ba1036542d1b077510b88c4d1065219a437808a7b94561203b290cd3c218543dca329081f03687b511c462688),
(148, .endScan 0x6512a978430a87b94652130b290d4bc218543dca32909846bab158d0c462688),
(146, .endScan 0x3290d4a1bc0453dca2b0901f0358da88ec4626883290d4a1bc0453dca2b091870ac5da830c4e2688),
(145, .endScan 0x146781a34a627134410c861e695825e2e840d914ba814ed446627134418d45c7510c4e2688),
(140, .endScan 0x350e8c2e70c462688),
(138, .endScan 0x168c3318b862b13442d18663170c562688),
(137, .endScan 0xe8d7018c362713441d1ae04632c4e2688),
(134, .endScan 0x1d1ae031b0c4e2688),
(133, .endScan 0x1d1ae0463644e2688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_515_322_304_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [515]) ++ [322]) ++ [304]) t_d584_515_322_304 = true := by
  simp only [t_d584_515_322_304, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_515_322_289 : Tree := .layer 0x810882046a458f0d5c462688 0x43cb2a19085d4bc32a190850c8625d94262e9d8c40952ca430f28615172e8c4a207 [(193, .endScan 0x436521a987087b9a6105234c3a190d4b284bdd43180aa150c861ea59425e2e98c04952ca8643530e10f752c20a865b831ac831ad189a20864334ad0e112f742c0a68587a96543210ba9786543201c3d4b2a19085d4bc32a1900ee058d641ab462688),
(176, .endScan 0x43b290d49a053dcc2923018e1d9486a4d029ee6149184c30eca87522416f53086ac043876543a9120b7a984356120c3b2a1d48905bd4c21ab108703687b5123462688),
(168, .endScan 0x6b4e9a82e2713442d1b403165c56268843a1b2d48905bcd41a2b00961d0d96a4482de6a0d15840ba812e1732e231344059b5206a5c4e2688),
(162, .endScan 0x864352ad0e112f742c0a6494321a956870897ba1605342a190d4ab43844bdd0b0299250c86a55a1c225ee85814d0a3511e1ab3623134406a44786aec462688),
(148, .endScan 0x9a862e1a335189a217503412e65a313442ea04786acc462688),
(146, .endScan 0x514ecc0d5c88c4d10d6903317391189a21ad03315e3223134435a40cc57a4462688),
(145, .endScan 0x17506602e71a3134410c866a1d58261ee8418d50b9d128c3332a3134433a44170ce5462688),
(140, .endScan 0x2ea1c186acc462688),
(138, .endScan 0x2190d4c3ab04c3dd0831a926ea40d04b9b462688),
(137, .endScan 0x1ad218c2e8e23134426a0ba30d1d462688),
(134, .endScan 0x5b8e805d1b462688),
(133, .endScan 0x6a458f0d5c462688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_515_322_289_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [515]) ++ [322]) ++ [289]) t_d584_515_322_289 = true := by
  simp only [t_d584_515_322_289, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_515_322_276 : Tree := .layer 0xa1048206ea04784d59462688 0x21e5950c842ea5e1950c842ca432f08615172e8c4a261 [(193, .endScan 0x8642ad0f340f137424c086b874321a965097ba86301542a190c3d4b284bc5d3180922d9486690de0229ee5098540f0f52ca86421752f0ca8640387a96543210ba9786543201c3d4b2a19085d4bc32a1900eb186af40a9464688),
(176, .endScan 0x3290d4bc218543dca312881d9486a5e10c2a1ee518944c30eca87522416f53086ac043876543a9120b7a984356120c3b2a1d48905bd4c21ab10846bab158d21462688),
(168, .endScan 0x5d350353194e26880bae034ae328c4d10874365a9120b79a83456012c3a1b2d48905bcd41a2b08175105c2ccd9462688),
(162, .endScan 0x33a05c2cce14626886740b858f428c4d10c28b83ba385189a2185c2c14b8cad134406a23c26ae9462688),
(161, .endScan 0x82ec28ce3a5189a21750261ab70a3134406b28c318e94e26883290cd21bc0453dca130a81eea04786ae1462688),
(146, .endScan 0x3290d4a1bc0453dca130a81f5a03c1d9a14626883290d4a1bc0453dca130a9875a03c1dd21462688),
(145, .endScan 0x3513515e70a3134410c861e695825e2e840d90978582e0f474a3134433a20b85ce1462688),
(140, .endScan 0x30b05c1dd19462688),
(138, .endScan 0x2190c3d4ab04bc5d081b122eea04c26ad9462688),
(137, .endScan 0x185d050ec64ad13442ea04784ce9462688),
(134, .endScan 0x5ba6035719462688),
(133, .endScan 0x2ea04784d59462688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_515_322_276_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [515]) ++ [322]) ++ [276]) t_d584_515_322_276 = true := by
  simp only [t_d584_515_322_276, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_515_322_273 : Tree := .layer 0xa10482068a74cc0d5c462688 0x21e5950c842ea5e1950c842864312eca13174ec62048b [(193, .endScan 0x194850ea61c21eae5841094f0e864352ca12f750c602a85432187a9650978ba6301245a190cd2b43844bdd0b021a961ea5950c842ea5e1950c8070f52ca86421752f0ca8640387a96543210ba9786543201c3d4b2a19085d4bc32a1900eb070d5e0ac464688),
(176, .endScan 0x43b290d49a053dcc2923018e1d9486a4d029ee6149184c30eca87522416f53086ac043876543a9120b7a984356120c3b2a1d48905bd4c21ab10858d45c751214e2688),
(168, .endScan 0xb700741a971389a212e1851742ca7134421d0d96a4482de6a0d15840ba882e1732e23134425c28c4631d4e2688),
(162, .endScan 0x28a76606ae446268851711a0ceb88c4d100eeb80d5991189a219d02e1733223134428b88d06adc462688),
(161, .endScan 0x1dc750339623134410c866a1d58261ee8418d14a1dd2e02b3a23134410c86695a1c225ee85810d4b9d105c333623134433a44170cec462688),
(148, .endScan 0x28ba660674c4626882190cd43ab04c3dd0831a12f3a20b85ccc462688),
(146, .endScan 0x864352ad0e112f742c0864b4321a956870897ba1604352a190d4ab43844bdd0b02192c3b8cc06aec462688),
(140, .endScan 0x3ba5c06acc462688),
(138, .endScan 0x2190d4c3ab04c3dd0831a12e8a74c06adc462688),
(137, .endScan 0x145c58c339623134428a74cc0cec462688),
(134, .endScan 0x28b8b186ae4462688),
(133, .endScan 0x28a74cc0d5c462688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_515_322_273_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [515]) ++ [322]) ++ [273]) t_d584_515_322_273 = true := by
  simp only [t_d584_515_322_273, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_515_322_268 : Tree := .layer 0x610482043ba5c06959462688 0x10f2ca86421752f0ca86421 [(193, .endScan 0x8643530eca130f74c6204a94321a987650987ba6310254c3d4b2a19085d4bc32a1900e1ea5950c842ea5e1950c8070f52ca86421752f0ca8640387a96543210ba9786543201c3d4b2a19085d4bc32a1900eb046af40ae464688),
(176, .endScan 0x21d9486a4d029ee6149180c70eca43526814f730a48c261876543a9120b7a984356021c3b2a1d48905bd4c21ab090750e8c2e721462688),
(168, .endScan 0x1701abba04ca3234419484d1e2681e2ae484d59030e86cb522416f35068ac025874365a9120b79a83456102ba1c32d48905bcc51a2b10846b351740d9462688),
(162, .endScan 0x3bae034ae14626880d750c531c2b44d10a2e1a0d5c65189a2035a309ab8ca3134403bae034ae1462688),
(161, .endScan 0x1ae9402e3a5689a2086430f34ac12f174206ca491ac630d5d85189a2035b1806bd0ad13442ea1c186ae1462688),
(148, .endScan 0x6ae8c267614626882190b2cd3c043cdd190b202c6ae8c26ae1462688),
(146, .endScan 0xee980d2ba5189a21350c617474a3134403ba6034ae9462688),
(145, .endScan 0x28ba0c338c95626882190c3cd2b04bc5d081b212c3ba5c06ae1462688),
(138, .endScan 0x2190c3d4ab04bc5d081b12a6ea0681cb99462688),
(137, .endScan 0x1850ee1668ca3134426a1d185d19462688),
(134, .endScan 0x28ba0c31719562688),
(133, .endScan 0x3ba5c06959462688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_515_322_268_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [515]) ++ [322]) ++ [268]) t_d584_515_322_268 = true := by
  simp only [t_d584_515_322_268, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_515_322_261 : Tree := .layer 0xa10482068a74cc0d2b462688 0x10f2ca86421752f0ca86421 [(193, .endScan 0x10c86695a1c225ee85808d530f52ca86421752f0ca8640387a96543210ba9786543201c3d4b2a19085d4bc32a1900e1ea5950c842ea5e1950c8070f52ca86421752f0ca8640387a96543210ba9786543201c3d4b2a19085d4bc32a1900eb070d6682b462688),
(176, .endScan 0x21d9486a4d029ee6149184c30eca87522416f53086ac043876543a9120b7a984356120c3b2a1d48905bd4c21ab1085d1ae0463644e2688),
(168, .endScan 0x43219a56870897ba1602354c3a1b2d48905bcd41a2b00961d0d96a4482de6a0d15840ba882e1662da3134425c28c46a5c4e2688),
(162, .endScan 0x28b88d0695b4626880775c0694c68c4d10a2e2341ac6d189a203511e13535a3134428b88d0695b462688),
(161, .endScan 0x2190cd2b43844bdd0b011aa50c866a1d58261ee8418c953750e0c3531a3134406b0b186b634626883290bc1a4d03d45c9228309c6a458f0d63462688),
(148, .endScan 0x28ba660694b4626882190cd43ab04c3dd0831922eea04784d4b462688),
(146, .endScan 0xa29d981358d189a201dd301a535a3134403b8cc0696b462688),
(145, .endScan 0x2190cd2b43844bdd0b011a2d0c866a1d58261ee8418c9161dd2e03531a3134428a74cc0d63462688),
(140, .endScan 0x3ba5c0694b462688),
(138, .endScan 0x28a74c0695b462688),
(137, .endScan 0x2190cd2b43844bdd0b011aa68a74cc0d2b462688),
(134, .endScan 0x28b8b186963462688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_515_322_261_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [515]) ++ [322]) ++ [261]) t_d584_515_322_261 = true := by
  simp only [t_d584_515_322_261, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_515_322_193 : Tree := .layer 0x2b070d5e815464688 0x9786543210ba9786543201cbc32a19085d4bc32a1900e5e1950c842ea5e1950c8072f0ca86421752f0ca864039786543210ba9786543201cbc32a19085d4bc32a1900e5e1950c842ea5e1950c8072f0ca86421752f0ca86403 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_515_322_193_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [515]) ++ [322]) ++ [193]) t_d584_515_322_193 = true := by
  simp only [t_d584_515_322_193, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_515_322_176 : Tree := .layer 0x1d1ae0463644e2688 0xeca43306814f730a48c0637652198340a7b985246130bb2a1cc0905bd4c21ab010dd950e60482dea610d58482eca87302416f53086ac421 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_515_322_176_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [515]) ++ [322]) ++ [176]) t_d584_515_322_176 = true := by
  simp only [t_d584_515_322_176, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_515_322_168 : Tree := .layer 0x25c28c46a634e2688 0x3a1b2cc0905bcd41a2b0095d0d9660482de6a0d15840a [(148, .endScan 0x35105c2cccb462688),
(134, .endScan 0x25c30a29d0b4e2688),
(133, .endScan 0x2dc01d0694b4e2688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_515_322_168_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [515]) ++ [322]) ++ [168]) t_d584_515_322_168 = true := by
  simp only [t_d584_515_322_168, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_515_322_162 : Tree := .layer 0x28b88d0695b462688 0x0 [(148, .endScan 0x3b290d449a053dcc12a309846a23c26acd462688),
(145, .endScan 0x3aa190d34c03cdd40a8219368b88d06ae3462688),
(140, .endScan 0x3bae034acc462688),
(137, .endScan 0x5a760c6b1c462688),
(133, .endScan 0x28a7660695c462688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_515_322_162_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [515]) ++ [322]) ++ [162]) t_d584_515_322_162 = true := by
  simp only [t_d584_515_322_162, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_515_322_161 : Tree := .layer 0x6a458f0d5c462688 0x0 [(148, .endScan 0x3b290d449a053dcc12a3018eea04786acc462688),
(146, .endScan 0x3aa190d34c03cdd4028a19370a0d785d23462688),
(140, .endScan 0x2ea1c186acc462688),
(138, .endScan 0x28a76806adc462688),
(134, .endScan 0x20a7614671d462688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_515_322_161_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [515]) ++ [322]) ++ [161]) t_d584_515_322_161 = true := by
  simp only [t_d584_515_322_161, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_515_322_148 : Tree := .layer 0x2ea04784d59462688 0x0 [(138, .endScan 0x2ea0681cb99462688),
(137, .endScan 0x20b9ea06b19462688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_515_322_148_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [515]) ++ [322]) ++ [148]) t_d584_515_322_148 = true := by
  simp only [t_d584_515_322_148, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_515_322_146 : Tree := .layer 0x5b8bc06ae4462688 0x0 [(140, .endScan 0x35a0662578c462688),
(137, .endScan 0x5b8bc06b1c462688),
(133, .endScan 0x28a76604d5c462688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_515_322_146_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [515]) ++ [322]) ++ [146]) t_d584_515_322_146 = true := by
  simp only [t_d584_515_322_146, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_515_322_145 : Tree := .layer 0x28a74cc0d5c462688 0x0 [(140, .endScan 0x3ba5c06acc462688),
(138, .endScan 0x28a74c06adc462688),
(134, .endScan 0x6a44d4579c462688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_515_322_145_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [515]) ++ [322]) ++ [145]) t_d584_515_322_145 = true := by
  simp only [t_d584_515_322_145, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_515_322_140 : Tree := .layer 0x3ba5c06959462688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_515_322_140_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [515]) ++ [322]) ++ [140]) t_d584_515_322_140 = true := by
  simp only [t_d584_515_322_140, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_515_322_138 : Tree := .layer 0x28a74c0695b462688 0x0 [(133, .endScan 0x28a76803d63462688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_515_322_138_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [515]) ++ [322]) ++ [138]) t_d584_515_322_138 = true := by
  simp only [t_d584_515_322_138, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_515_322_137 : Tree := .layer 0x20a73d40d63462688 0x0 [(134, .endScan 0x6a43d459a3462688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_515_322_137_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [515]) ++ [322]) ++ [137]) t_d584_515_322_137 = true := by
  simp only [t_d584_515_322_137, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_515_322_134 : Tree := .layer 0x20b8d186ae3462688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_515_322_134_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [515]) ++ [322]) ++ [134]) t_d584_515_322_134 = true := by
  simp only [t_d584_515_322_134, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_515_322_133 : Tree := .layer 0x28a74cc0d2b462688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_515_322_133_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [515]) ++ [322]) ++ [133]) t_d584_515_322_133 = true := by
  simp only [t_d584_515_322_133, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_515_322 : Tree := .layer 0x0 0xf0ca86421752f0ca864212190c3b284c5d3b1882a1410c85961c226e9d84d410a [(304, t_d584_515_322_304), (289, t_d584_515_322_289), (276, t_d584_515_322_276), (273, t_d584_515_322_273), (268, t_d584_515_322_268), (261, t_d584_515_322_261), (193, t_d584_515_322_193), (176, t_d584_515_322_176), (168, t_d584_515_322_168), (162, t_d584_515_322_162), (161, t_d584_515_322_161), (148, t_d584_515_322_148), (146, t_d584_515_322_146), (145, t_d584_515_322_145), (140, t_d584_515_322_140), (138, t_d584_515_322_138), (137, t_d584_515_322_137), (134, t_d584_515_322_134), (133, t_d584_515_322_133)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_515_322_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [515]) ++ [322]) t_d584_515_322 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_d584_515_322_304_ok, t_d584_515_322_289_ok, t_d584_515_322_276_ok, t_d584_515_322_273_ok, t_d584_515_322_268_ok, t_d584_515_322_261_ok, t_d584_515_322_193_ok, t_d584_515_322_176_ok, t_d584_515_322_168_ok, t_d584_515_322_162_ok, t_d584_515_322_161_ok, t_d584_515_322_148_ok, t_d584_515_322_146_ok, t_d584_515_322_145_ok, t_d584_515_322_140_ok, t_d584_515_322_138_ok, t_d584_515_322_137_ok, t_d584_515_322_134_ok, t_d584_515_322_133_ok, Bool.and_self]

private def t_d584_515_304 : Tree := .layer 0x0 0xf0ca86421752f0ca86421786543210ba9786543210b290c39a0545cba9230985950e1c482e2a5d0d58482ca870e2417152e86ac421 [(168, .layer 0x2e029d30a5b8a2688 0x1d0d9660482de6a0d15840a [(148, .endScan 0x6b818ae06b8e2688),
(134, .endScan 0x28cae181b0b8e2688)]),
(162, .layer 0x283ae130a5b8a2688 0x0 [(148, .endScan 0x3b290d449a053dcc12a309870ba88a878b862688),
(145, .endScan 0x3aa190d34c03cdd40a8219376a06a6870b8a2688),
(140, .endScan 0x28c86b8570b862688),
(137, .endScan 0x35c01b350cb8a2688),
(133, .endScan 0x28ce8c70a638a2688)]),
(148, .layer 0x350857b3161862688 0x0 [(138, .endScan 0x35185898b99862688)]),
(146, .layer 0x30af512b0718a2688 0x0 [(140, .endScan 0x30ba89583998a2688),
(137, .endScan 0x35c03b350598a2688),
(133, .endScan 0x18bae1350598a2688)]),
(140, .layer 0x28d70710b99862688 0x0 []),
(138, .layer 0x28c6e110b9b862688 0x0 [(133, .endScan 0x283ae113c2b862688)]),
(134, .layer 0x28c6e0d0b9c862688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_515_304_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [515]) ++ [304]) t_d584_515_304 = true := by
  simp only [t_d584_515_304, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_515_296 : Tree := .layer 0x0 0x1e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba978654321090d961c482e269cd15840a [(276, .layer 0x4104c2068d740d0d61662688 0x4a1b2c38905c4d39a2b108650d961c482e269cd158843286cb0e2417134e68ac42143cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(162, .endScan 0x28cb0b84ae16626884d21b2c38905c4d39a2b100e690d961c482e269cd1588422e1a9d433235134428cb0b84ae1662688),
(134, .endScan 0x28d74086b19662688)]),
(262, .layer 0x410542068d6e8103a16e2688 0x8796543210ba9786543210c3cb2a19085d4bc32a1900e1e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(162, .endScan 0x8642acf1520f13742a406c9652134a987087ab95312064b2a190d4c3843dd4a98932070bb0aa88616e26883290bc1a4d03d45c9228b18689b0b462e16a2688),
(161, .endScan 0x303750a8c646e26886c0436c0ca4f4ad10c2ec2d05991a89a21a8c2942e3237134428990d703616e2688),
(148, .endScan 0xc2a17583185b89a2146d05c4332b5134400d740ae3296e2688),
(146, .endScan 0x5d6058d98b713442e210d708656e268832909a4d3c043d5c909aa3068d6e081d216e2688),
(145, .endScan 0xc0dc2aa3191b89a21b010da83313d2b4428d6e810d096e2688),
(140, .endScan 0x6826ab50ca665688),
(138, .endScan 0x2190bc2b5483cc5d098132a70370aac18c6e2688),
(137, .endScan 0x30974a151896e2688),
(133, .endScan 0x28d6e8103a16e2688)]),
(162, .layer 0x2d186a7085c6a2688 0x0 [(148, .endScan 0x3b290d449a053dcc12a309868cb0b84acc662688),
(145, .endScan 0x3aa190d34c03cdd40a8219370bb0a5510c6e2688),
(140, .endScan 0x35025da908a6e4688),
(137, .endScan 0xd7506e8cc6a2688),
(133, .endScan 0x2d186a7085c6a2688)]),
(148, .layer 0x28d740d0d61662688 0x0 [(138, .endScan 0x30ba876118c6a2688)]),
(146, .layer 0x283ae0d0d64662688 0x0 [(140, .endScan 0x30b8576118c6a2688),
(137, .endScan 0x283ae0f414c6a2688),
(133, .endScan 0x28c6e0d41ac662688)]),
(140, .layer 0x6a34ad5c21662688 0x0 []),
(138, .layer 0xd6e8f4a096a2688 0x0 [(133, .endScan 0x20d7512e2196a2688)]),
(134, .layer 0x283ae810d63662688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_515_296_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [515]) ++ [296]) t_d584_515_296 = true := by
  simp only [t_d584_515_296, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_515_290_276 : Tree := .layer 0x4105020651ae1160e9662688 0x21e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543201c3cb2a19085d4bc32a190861e5950c842ea5e1950c842ca432f06815172e4a8c261 [(161, .endScan 0x65219a347808a7b92451603e02d194cdd30c4d10b85c2217385989a2030b4659c94b31344251ae110771662688),
(146, .endScan 0x1a8746506b0b313442e0e8c8696166268832a1893c5483c5d4a091ab06e0e8c86b21662688),
(145, .endScan 0xca433468f0114f7248a2c07c05a32b9b86189a2028b8459dd0b31344051ae116761662688),
(140, .endScan 0x251708b0771662688),
(138, .endScan 0x170b464f08cc3134430168caccd9862688),
(137, .endScan 0x128d705858cb31344251ae116159662688),
(134, .endScan 0x251ae0b0761662688),
(133, .endScan 0x251ae1160e9662688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_515_290_276_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [515]) ++ [290]) ++ [276]) t_d584_515_290_276 = true := by
  simp only [t_d584_515_290_276, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_515_290_273 : Tree := .layer 0x610882085075c22cec662688 0x21e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543201c3cb2a19085d4bc32a190861e5950c842ea5e1950c842a86432d0e11374e2a0864d [(161, .endScan 0xca42690f520f1572a0248c7432187569a0798ba13056428c2dc2278d8cc4d10654321a987087ba95104632c3d4b2a19085d4bc32a1900c614dc227ac662688),
(148, .endScan 0x146b845ab31989a2180b464f466c31344051ae11674c662688),
(146, .endScan 0x30a68ca5733313441950c49e2a41e2ea5040d58ba834643472b313443505d190d25662688),
(140, .endScan 0x506e116774662688),
(138, .endScan 0x180368c9e8ec313443510d190cdd862688),
(137, .endScan 0x283ae0b58e33134405075c22d5c662688),
(134, .endScan 0x5075c16764662688),
(133, .endScan 0x5075c22cec662688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_515_290_273_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [515]) ++ [290]) ++ [273]) t_d584_515_290_273 = true := by
  simp only [t_d584_515_290_273, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_515_290_268 : Tree := .layer 0x41054206e06e1140f5662688 0x10f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a1900e1e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(161, .endScan 0x10c855a1e681e26e84940d9286430ead340f3174260ac4987a96543210ba9786543201c3d4b2a19085d4bc32a1900ee06e1107a5662688),
(148, .endScan 0x2e1708a0ccd66268832a1893c4d03c5d498922b06e1708a078d662688),
(146, .endScan 0x185a329ab85989a2030b46533b0b3134406168ca6ae1662688),
(145, .endScan 0x946a32c1ca5989a21a894643374c313442e06e1107a5662688),
(138, .endScan 0x1709464f0acc3134435128c85cd9862688),
(137, .endScan 0x10b29a4d3c043d4d918a8326e06e11419d662688),
(134, .endScan 0x2e06e0a07a5662688),
(133, .endScan 0x2e06e1140f5662688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_515_290_268_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [515]) ++ [290]) ++ [268]) t_d584_515_290_268 = true := by
  simp only [t_d584_515_290_268, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_515_290_265 : Tree := .layer 0xa108820a818d1a2d1d662688 0x10f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a1900e1e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(161, .endScan 0x2190d4ab3c044bdd018ab125950c86a61c21eea5440d90b0f52ca86421752f0ca8640387a96543210ba9786543201c3d4b2a19085d4bc32a1900c614d832ce5662688),
(148, .endScan 0x17034643372c3134428068d168f5662688),
(146, .endScan 0x18534653395989a2030b4653332b313440614d194ce5662688),
(145, .endScan 0x1a82ec084d73313441950c49e2681e2ea4c41158b40d468b332b313442818d1a2ce5662688),
(140, .endScan 0x281a8d168cd662688),
(138, .endScan 0x180368c9d8f4313442e10d190cdd862688),
(134, .endScan 0x2818d1968e5662688),
(133, .endScan 0x2818d1a2d1d662688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_515_290_265_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [515]) ++ [290]) ++ [265]) t_d584_515_290_265 = true := by
  simp only [t_d584_515_290_265, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_515_290_261 : Tree := .layer 0x410502065075c22c1d662688 0x10f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a1900e1e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(161, .endScan 0x32a190d4c3843dd4a881321e1ea5950c842ea5e1950c8070f52ca86421752f0ca8640387a96543210ba9786543201c3d4b2a19085d4bc32a1900e5075c220f5662688),
(148, .endScan 0x946b8458335989a21a834642e71c31344251ae1160cd662688),
(146, .endScan 0xb8174643591989a2170346435723313442e05d190d64662688),
(145, .endScan 0xca426934f010f572402a8c7d44346433ae189a2140d468b332b3134405075c22ce5662688),
(140, .endScan 0x2506e1160f5662688),
(138, .endScan 0x3510d190b9b862688),
(137, .endScan 0x290b1a4d3c043d4d900a9b265075c22c1d662688),
(134, .endScan 0x25075c160e5662688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_515_290_261_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [515]) ++ [290]) ++ [261]) t_d584_515_290_261 = true := by
  simp only [t_d584_515_290_261, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_515_290_161 : Tree := .layer 0x25075c220ee662688 0x12f0ca86421752f0ca864039786543210ba9786543201cbc32a19085d4bc32a1900e5e1950c842ea5e1950c8072f0ca86421752f0ca86403 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_515_290_161_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [515]) ++ [290]) ++ [161]) t_d584_515_290_161 = true := by
  simp only [t_d584_515_290_161, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_515_290_148 : Tree := .layer 0x251ae1160e9662688 0x0 [(138, .endScan 0x35068c85cdc862688),
(137, .endScan 0x251ae116159662688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_515_290_148_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [515]) ++ [290]) ++ [148]) t_d584_515_290_148 = true := by
  simp only [t_d584_515_290_148, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_515_290_146 : Tree := .layer 0x2e05d190d64662688 0x0 [(140, .endScan 0x2e068c86b1c662688),
(137, .endScan 0x2e05d190d2c662688),
(133, .endScan 0x614d194d5c662688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_515_290_146_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [515]) ++ [290]) ++ [146]) t_d584_515_290_146 = true := by
  simp only [t_d584_515_290_146, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_515_290_145 : Tree := .layer 0x5075c22cec662688 0x0 [(140, .endScan 0x506e116774662688),
(138, .endScan 0x3510d190cdd862688),
(134, .endScan 0x2518d1960e5662688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_515_290_145_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [515]) ++ [290]) ++ [145]) t_d584_515_290_145 = true := by
  simp only [t_d584_515_290_145, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_515_290_140 : Tree := .layer 0x2506e1160ee662688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_515_290_140_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [515]) ++ [290]) ++ [140]) t_d584_515_290_140 = true := by
  simp only [t_d584_515_290_140, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_515_290_138 : Tree := .layer 0x3510d190b9b862688 0x0 [(133, .endScan 0x3006d193ba3862688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_515_290_138_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [515]) ++ [290]) ++ [138]) t_d584_515_290_138 = true := by
  simp only [t_d584_515_290_138, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_515_290_137 : Tree := .layer 0x25075c22c2b662688 0x0 [(134, .endScan 0x25075c16163662688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_515_290_137_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [515]) ++ [290]) ++ [137]) t_d584_515_290_137 = true := by
  simp only [t_d584_515_290_137, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_515_290_134 : Tree := .layer 0x25075c160ec662688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_515_290_134_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [515]) ++ [290]) ++ [134]) t_d584_515_290_134 = true := by
  simp only [t_d584_515_290_134, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_515_290_133 : Tree := .layer 0x25075c22c1d662688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_515_290_133_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [515]) ++ [290]) ++ [133]) t_d584_515_290_133 = true := by
  simp only [t_d584_515_290_133, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_515_290 : Tree := .layer 0x0 0x1e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543201bc32a19085d4bc32a19085e1950c842ea5e1950c8420 [(276, t_d584_515_290_276), (273, t_d584_515_290_273), (268, t_d584_515_290_268), (265, t_d584_515_290_265), (261, t_d584_515_290_261), (161, t_d584_515_290_161), (148, t_d584_515_290_148), (146, t_d584_515_290_146), (145, t_d584_515_290_145), (140, t_d584_515_290_140), (138, t_d584_515_290_138), (137, t_d584_515_290_137), (134, t_d584_515_290_134), (133, t_d584_515_290_133)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_515_290_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [515]) ++ [290]) t_d584_515_290 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_d584_515_290_276_ok, t_d584_515_290_273_ok, t_d584_515_290_268_ok, t_d584_515_290_265_ok, t_d584_515_290_261_ok, t_d584_515_290_161_ok, t_d584_515_290_148_ok, t_d584_515_290_146_ok, t_d584_515_290_145_ok, t_d584_515_290_140_ok, t_d584_515_290_138_ok, t_d584_515_290_137_ok, t_d584_515_290_134_ok, t_d584_515_290_133_ok, Bool.and_self]

private def t_d584_515_276 : Tree := .layer 0x0 0x1e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842 [(266, .layer 0xa108820a81ae114d5b262688 0x43cb2a19085d4bc32a1900e1e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a1900e1e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(146, .endScan 0xca8625530e10f75284260cb43215678a90789ba1430265b2a190d4c3843dd4a109b286e168ca60e3262688),
(145, .endScan 0x946a32c1cac989a2140b844f531e31344281ae114af3262688),
(140, .endScan 0x281708a6af3262688),
(137, .endScan 0x2190ab3c4d03c4dd0918232e81ae114ceb262688),
(134, .endScan 0x281ae0a6ae3262688),
(133, .endScan 0x281ae114d5b262688)]),
(146, .layer 0x2b1ae0d0d64262688 0x0 [(140, .endScan 0x2b170686b34262688),
(137, .endScan 0x2b1ae0d0d2c262688),
(133, .endScan 0x51ae0d4cec262688)]),
(140, .layer 0x2b1740d0d66262688 0x0 []),
(138, .layer 0x281ae114d5b262688 0x0 [(133, .endScan 0x251ae113c2b262688)]),
(134, .layer 0x2b1ae810d63262688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_515_276_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [515]) ++ [276]) t_d584_515_276 = true := by
  simp only [t_d584_515_276, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_515_274 : Tree := .layer 0x0 0x3c32a19085d4bc32a19085e1950c842ea5e1950c806f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c806f0ca86421752f0ca86421786543210ba97865432108 [(268, .layer 0x4104c206b06e0d0d66862688 0x8796543210ba9786543210c3cb2a19085d4bc32a1900e1e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a1900e1e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(145, .endScan 0x432156879a0789ba1240365a190c3ab4d03cc5d0982312c51ae0d3d29862688),
(138, .endScan 0x329a0954bc043dd4990a02b75168ca0cd9862688),
(137, .endScan 0x158d4658474c313442b06e0d0d2e862688),
(134, .endScan 0x2b06e086b1e862688),
(133, .endScan 0x2b06e0d0d66862688)]),
(265, .layer 0x4104c206b075c1a1a5862688 0x8796543210ba9786543210c3cb2a19085d4bc32a1900e1e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a1900e1e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(145, .endScan 0xca8625530e10f75282064cb654321a987087ba94103652c3d4b2a19085d4bc32a1900f505d63212e862688),
(140, .endScan 0x2b06e0d0d35862688),
(138, .endScan 0x321a8954bc043dcd180a132f514d1940de862688),
(134, .endScan 0x2b075c10d1d862688),
(133, .endScan 0x2b075c1a1a5862688)]),
(261, .layer 0x4104c206b18dc1a835862688 0x8796543210ba9786543210c3cb2a19085d4bc32a1900e1e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a1900e1e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(145, .endScan 0xca8643530e10f7528204ca787a96543210ba9786543201c3d4b2a19085d4bc32a1900f306d19a82e862688),
(140, .endScan 0x2b1ae0d418d862688),
(138, .endScan 0x3514d19419b862688),
(137, .endScan 0x2190bc2b5483cc5d0189322c5075c1a99d862688),
(134, .endScan 0x2b18dc1419d862688)]),
(145, .layer 0x518dc1a7a5862688 0x4bc32a19085d4bc32a1900e5e1950c842ea5e1950c8072f0ca86421752f0ca86403 []),
(140, .layer 0x2b06e0d0d66862688 0x0 []),
(138, .layer 0x3514d19419b862688 0x0 [(133, .endScan 0x3514d1931a3862688)]),
(137, .layer 0x2b075c1a1a5862688 0x0 [(134, .endScan 0x2b18d19611d862688)]),
(134, .layer 0x2b075c10d63862688 0x0 []),
(133, .layer 0x2b075c1a1ac862688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_515_274_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [515]) ++ [274]) t_d584_515_274 = true := by
  simp only [t_d584_515_274, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_515_268 : Tree := .layer 0x0 0x3c32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 [(138, .layer 0x2806e114d5bc62688 0x0 [(133, .endScan 0x281ae1139ab262688)]),
(134, .layer 0x2b06e810d63c62688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_515_268_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [515]) ++ [268]) t_d584_515_268 = true := by
  simp only [t_d584_515_268, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_515_266 : Tree := .layer 0x0 0x786543210ba9786543210bc32a19085d4bc32a1900de1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543201bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543201bc32a19085d4bc32a19085e1950c842ea5e1950c842 [(261, .layer 0x410502065075c22785662688 0x43cb2a19085d4bc32a190861e5950c842ea5e1950c8070f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a1900e1e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a1900e1e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(137, .endScan 0x2190cd2b43844bdd098132a6614d1a262e662688),
(134, .endScan 0x25075c13c25662688)]),
(137, .layer 0x28075c2299d662688 0x12f0ca86421752f0ca86403 []),
(134, .layer 0x28075c14d5c662688 0x0 []),
(133, .layer 0x28075c229ab662688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_515_266_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [515]) ++ [266]) t_d584_515_266 = true := by
  simp only [t_d584_515_266, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_515_262 : Tree := .layer 0x0 0xf0ca86421752f0ca86403786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c806f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a1900de1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a1900de1950c842ea5e1950c842f0ca86421752f0ca86421 [(133, .layer 0x2b075d021ac662688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_515_262_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [515]) ++ [262]) t_d584_515_262 = true := by
  simp only [t_d584_515_262, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_515 : Tree := .layer 0x0 0x0 [(324, t_d584_515_324), (322, t_d584_515_322), (304, t_d584_515_304), (296, t_d584_515_296), (290, t_d584_515_290), (276, t_d584_515_276), (274, t_d584_515_274), (268, t_d584_515_268), (266, t_d584_515_266), (262, t_d584_515_262)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_515_ok : valid 3 ((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [515]) t_d584_515 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_d584_515_324_ok, t_d584_515_322_ok, t_d584_515_304_ok, t_d584_515_296_ok, t_d584_515_290_ok, t_d584_515_276_ok, t_d584_515_274_ok, t_d584_515_268_ok, t_d584_515_266_ok, t_d584_515_262_ok, Bool.and_self]

private def t_d584_324 : Tree := .layer 0x0 0x3ab10a1855c4bb229188475621430ab8976452310bab10a1855c4bb22918841d58850c2ae25d9148c42eac428615712ec8a462175621430ab8976452310bab10a1855c4bb2291885d58850c2ae25d9148c42eac428615712ec8a4621 [(194, .layer 0x0 0x875621430ab897645231090eac428615712ec8a4621875621430ab89764523108 [(176, .layer 0x0 0x32a1cbc1085bd4c2b218905950e5e0842dea61590c40aca872f04216f530ac86241 []),
(168, .layer 0x0 0x32a1cbc1085bd4c2b1a0905950e5e0842dea6158d040aca872f04216f530ac68241 []),
(161, .layer 0x2e1462c17a2aa4688 0x1950ca461c1eea618540c9312eac428615712ec8a4621 []),
(140, .layer 0x0 0x0 []),
(137, .layer 0x635c185cd1aa4688 0x0 [])]),
(176, .layer 0x0 0x43ab10a1855c4bb2291885950e1c482dea610d58482ca870e2416f53086ac421 [(131, .layer 0x30756043374aa4688 0x0 [])]),
(168, .layer 0x0 0x0 [(148, .layer 0x0 0xc872b0e2416f35068ac421 []),
(146, .layer 0x0 0xc872b0e2416f35068ac241 []),
(134, .layer 0x0 0x0 []),
(131, .layer 0x5d74045c5a6a4688 0x0 [])]),
(162, .layer 0x0 0xf0ac428615712ec8a4621 [(145, .layer 0x35228783d4c4a4688 0xca864330e0f7530a28064d []),
(140, .layer 0x0 0x0 []),
(137, .layer 0x2e228783d614a4688 0x0 []),
(133, .layer 0x2e0e9183d614a4688 0x0 [])]),
(140, .layer 0x0 0x0 [(131, .layer 0x6b59182d4c6a4688 0x0 [])]),
(138, .layer 0x0 0x0 [(133, .layer 0x2e22b182d632a4688 0x0 [])]),
(131, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_324_ok : valid 3 ((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [324]) t_d584_324 = true := by
  simp only [t_d584_324, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_322_304 : Tree := .layer 0x0 0xa250ce86150f728ca42610768543210ba9786543210aa1c339085c54bab21890550e19c842e2a5d590c40aa870ce4217152eac86241 [(193, .layer 0x30aee0583a58a2688 0x58129436708a7b94561230ac094b3a18543dca329098560d24859c22dea55184c82b0692ce42170f52ac86241 [(140, .endScan 0x30b43cf084d8a2688),
(138, .endScan 0x30d686c898d8a2688),
(134, .endScan 0x30aee0c1d0d8a2688)]),
(168, .layer 0x0 0x254d219c842e1ea5590c4832a690ce42170f52ac862419534867210b87a95643120ca9a4339085c3d4ab21890654d219c842e1ea5590c4832a690ce42170f52ac86241 []),
(162, .layer 0x0 0xb269042ce116f52a8c264159348216708b7a95461320ac9a410b3845bd4aa30990564d20859c22dea55184c830a252ce86150f728ca4261 []),
(161, .layer 0x51b52c6a638a2688 0x1604a50d9c229ee515848c30a252ce86150f728ca4261 [(140, .endScan 0x30b43d7084b8a2688),
(138, .endScan 0x28bb077030b8a2688),
(134, .endScan 0x2dc3060e94b8a2688)]),
(146, .layer 0x0 0x4a89421b38453dca2b09186544a10d9c229ee515848c32a25086ce114f728ac2461 []),
(145, .layer 0x1d1ae046b198a2688 0x0 [(140, .endScan 0x2e031b708d98a2688),
(138, .endScan 0x28b863707198a2688),
(134, .endScan 0x35046a2bd198a2688)]),
(140, .layer 0x0 0x0 [(131, .endScan 0x350356297a18a2688)]),
(138, .layer 0x0 0x0 [(133, .endScan 0x2d1866317618a2688)]),
(137, .layer 0x35046ac53a38a2688 0x0 [(134, .endScan 0x2d19e03194b8a2688)]),
(134, .layer 0x0 0x0 []),
(133, .layer 0x1d1ae0463638a2688 0x0 []),
(131, .layer 0x1d1ae0463638a2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_322_304_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [322]) ++ [304]) t_d584_322_304 = true := by
  simp only [t_d584_322_304, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_322_296 : Tree := .layer 0x0 0x768543210ba9786543210aa1c339085c54bab1a090550e19c842e2a5d58d040aa870ce4217152eac68241 [(193, .layer 0x28d44c7109d6a4688 0x14e124859c22dea54d85082ed30a86421752f0ca86403 [(148, .endScan 0x3b290d44a1853dcc2312818f0b60d0664d6a2688),
(146, .endScan 0x3b2a10d1cc03d5cc3020992e8d469a02cd6a2688),
(140, .endScan 0x30b466a0c4d6a4688),
(138, .endScan 0x289b0b302cd6a2688),
(134, .endScan 0x9a6b884cd6a5688)]),
(176, .layer 0x0 0x254d219c842e1ea558d04832a690ce42170f52ac682419534867210b87a95634120ca9a4339085c3d4ab1a090654d219c842e1ea558d04832a690ce42170f52ac68241 []),
(162, .layer 0x0 0xa729042ce116f52a6c284153948216708b7a95361420a9ca410b3845bd4a9b0a1054e520859c22dea54d85082a729042ce116f52a6c2841 []),
(161, .layer 0x59b5206a5c6a2688 0x0 [(148, .endScan 0x3b290d449a053dcc12a3018f5025c2e64c6a2688),
(146, .endScan 0x3b2a190d4c03dd4c282099345c3582e2cc6a2688),
(140, .endScan 0x6ba517064c6a2688),
(138, .endScan 0x69751702cc6a2688),
(134, .endScan 0x2d1b403174c6a2688)]),
(148, .layer 0x0 0x0 [(138, .endScan 0x0),
(137, .endScan 0x2e03537070c6a2688),
(131, .endScan 0x3502e82c3996a2688)]),
(146, .layer 0x0 0x0 [(140, .endScan 0x0),
(137, .endScan 0x28d463708cc6a2688),
(133, .endScan 0x2dc068343596a2688)]),
(145, .layer 0x35205d0539c6a2688 0x0 [(140, .endScan 0x3602e95064c6a5688),
(138, .endScan 0x2e1469702cc6a2688),
(134, .endScan 0x2dc20c3174c6a2688)]),
(140, .layer 0x0 0x0 [(131, .endScan 0x6b351711196a2688)]),
(138, .layer 0x0 0x0 [(133, .endScan 0x696e1711196a2688)]),
(137, .layer 0x25c28c46b196a2688 0x0 [(134, .endScan 0x5c29c355196a4688)]),
(134, .layer 0x0 0x0 []),
(133, .layer 0x25c28c46a636a2688 0x0 []),
(131, .layer 0x25c28c46a636a2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_322_296_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [322]) ++ [296]) t_d584_322_296 = true := by
  simp only [t_d584_322_296, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_322_289 : Tree := .layer 0x0 0x3b42a19085d4bc32a1908550ca05d822ea5d8540c92a42ed08615172e8c4a207 [(193, .layer 0x250760ee10d6a2688 0x543219876087ba96105243aa190cc3b043dd4b0829a14a864330ec10f752c20a8652a190cc3b043dd4b082a195da6150c842ea5e1950c806ed30a86421752f0ca86403 [(148, .endScan 0x3b290d44a1853dcc2312818f51852e058d6a4688),
(140, .endScan 0x35160ce0c4d6a2688)]),
(176, .layer 0x51b52c6a646a2688 0xeca43306814f730a48c0637652198340a7b985246130bb2a1cc0905bd4c21ab010dd950e60482dea610d58482eca87302416f53086ac421 [(131, .endScan 0x303687b510c6a2688)]),
(168, .layer 0x59b5206a5b8a2688 0x0 [(148, .endScan 0x3b21d2cc0905bcd41a2b10875025c2e64b8a2688),
(146, .endScan 0x3b21d2cc0905bcd41a2b090459b10352eb8a2688),
(145, .endScan 0x3b21d2cc0905bcd41a2b010f0a68d28ccb8a2688),
(134, .endScan 0x2d1b403174b8a2688),
(133, .endScan 0xd69d350cb8a2688),
(131, .endScan 0x35044bb50cb8a2688)]),
(162, .layer 0x2ea40786b0c6a2688 0xa864330ce10f752a02c487543219867087ba95016342950c86619c21eea540590ca [(148, .endScan 0x3b290d449a053dcc12a309846a23c3564d8a2688),
(140, .endScan 0x2ea20c3564b8a2688)]),
(148, .layer 0x2ea04786ac98a2688 0x0 [(138, .endScan 0x2ea06825c596a2688),
(137, .endScan 0x26a18b86859aa2688),
(131, .endScan 0x26a057862e1aa2688)]),
(146, .layer 0x26a1d186a616a2688 0x0 [(140, .endScan 0x35a0662bc4c8a2688),
(137, .endScan 0x2ea4078694c6a2688),
(133, .endScan 0x26a18386b0d6a2688)]),
(145, .layer 0x30a34a58a746a2688 0x0 [(140, .endScan 0x33a2518664caa2688),
(138, .endScan 0x2eb840c538c6a2688),
(134, .endScan 0x2eb8404539c6a2688)]),
(140, .layer 0x2ea1c186ac98a2688 0x0 [(131, .endScan 0x6bac601af18a2688)]),
(138, .layer 0x20a36ac6a616a2688 0x0 [(133, .endScan 0x28b36206b0b6a2688)]),
(137, .layer 0x25a36218d296a2688 0x0 [(134, .endScan 0x25a362069596a2688)]),
(134, .layer 0x28b36046a636a2688 0x0 []),
(133, .layer 0x20a36a58d616a2688 0x0 []),
(131, .layer 0x20a36a58d4c6a2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_322_289_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [322]) ++ [289]) t_d584_322_289 = true := by
  simp only [t_d584_322_289, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_322_276 : Tree := .layer 0x0 0x512867430a87b946251309da150c842ea5e1950c842a430ce8615172e8c4a261 [(193, .layer 0x616c7a62c52a2688 0x58129436708a7b94261530bb4c2a19085d4bc32a1900dda6150c842ea5e1950c806ed30a86421752f0ca86403 [(140, .endScan 0x2e0c5d3064d8a2688),
(138, .endScan 0x2e0c6b08ccd8a2688),
(134, .endScan 0x281a6b8385d2a2688)]),
(168, .layer 0x0 0xb025286ce114f7284c2a61 [(145, .endScan 0x3b21d2cc0905bcd41a2b010f5105c2e6632a2688),
(134, .endScan 0x0),
(133, .endScan 0x5d350352e32a2688),
(131, .endScan 0x35105c2cccb2a2688)]),
(162, .layer 0x0 0x0 [(145, .endScan 0x3b2a190d4c03dd4c28a019370b858297a32a2688),
(140, .endScan 0x0),
(137, .endScan 0x26a05c2e70b2a2688),
(133, .endScan 0x33a05c2cc5c2a2688)]),
(161, .layer 0x2ea04786acc2a2688 0xb025286ce114f7284c2a61 [(140, .endScan 0x6b28c318dd2a2688),
(138, .endScan 0x2ea04c3565c2a2688),
(134, .endScan 0x20bb0a3385d2a2688)]),
(146, .layer 0x0 0x4a89421b38453dca130a986544a10d9c229ee509854c32a25086ce114f7284c2a61 []),
(145, .layer 0x33a20b85ccc2a2688 0x0 [(140, .endScan 0x30b05c1e85d2a2688),
(138, .endScan 0x33a20c2e66c2a2688),
(134, .endScan 0x6a26a2bc5c2a2688)]),
(140, .layer 0x0 0x0 [(131, .endScan 0x30b05c1dd0b2a2688)]),
(138, .layer 0x0 0x0 [(133, .endScan 0x33a20c2cc5d2a2688)]),
(137, .layer 0x26a05785ce12a2688 0x0 [(134, .endScan 0x30ba0a1d9992a2688)]),
(134, .layer 0x0 0x0 []),
(133, .layer 0x2ea04784d4b2a2688 0x0 []),
(131, .layer 0x2ea04784d592a2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_322_276_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [322]) ++ [276]) t_d584_322_276 = true := by
  simp only [t_d584_322_276, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_322_273 : Tree := .layer 0x0 0x1da150c842ea5e1950c842a84306ec11572ec28064b [(193, .layer 0x2b1a898e09d2a4688 0x524139876087ab96104253a9209cc3b043d5cb0821a94a864330ec10f752c208a657698543210ba9786543201bb4c2a19085d4bc32a1900dda6150c842ea5e1950c806ed30a86421752f0ca86403 [(140, .endScan 0x23185d304cd2a5688)]),
(176, .layer 0x1d1ae046b1c2a2688 0xeca43306814f730a48c0637652198340a7b985246130bb2a1cc0905bd4c21ab010dd950e60482dea610d58482eca87302416f53086ac421 [(131, .endScan 0x18d45c7511c2a2688)]),
(168, .layer 0x35205d0539b8a2688 0x0 [(148, .endScan 0x3b21d2cc0905bcd41a2b10875105c2e64b8a2688),
(146, .endScan 0x3b21d2cc0905bcd41a2b0906dc0683174b8a2688),
(134, .endScan 0x25c30a2e8cb2a2688),
(133, .endScan 0x2dc01d06acb8a2688),
(131, .endScan 0x25c28c462e3aa2688)]),
(162, .layer 0x28b36206ae32a2688 0x0 [(148, .endScan 0x3b290d449a053dcc12a309873a05c2e64c8a2688),
(140, .endScan 0x6ba882578b2a2688),
(137, .endScan 0x28b88cc695c2a2688),
(133, .endScan 0x23b80c46b1d2a2688)]),
(161, .layer 0x30b33a40af42a2688 0x14508e259c21eae500594ca [(148, .endScan 0x3b290d449a053dcc12a3018f3a20b8664d8a2688),
(140, .endScan 0x6bac60578c2a2688),
(138, .endScan 0x30b33a0578c2a2688),
(134, .endScan 0x33a3580578c2a2688)]),
(148, .layer 0x33a20b85cc98a2688 0x0 [(138, .endScan 0x33a20c2e6698a2688),
(137, .endScan 0x28ba66066698a2688),
(131, .endScan 0x28ba66062e98a2688)]),
(146, .layer 0x33a08b85d1c2a2688 0x28a11cc33843d5ca00b11ad5048e619c21eae50058d4a [(140, .endScan 0x35a06623d4c2a2688)]),
(140, .layer 0x6bac604af12a2688 0x0 [(131, .endScan 0x20b9dc06ae12a2688)]),
(138, .layer 0x28b33c06ae12a2688 0x0 [(133, .endScan 0x28b33c06b192a2688)]),
(137, .layer 0x25a33c08d2b2a2688 0x0 [(134, .endScan 0x25a33c0694b2a2688)]),
(134, .layer 0x23b85186ae12a2688 0x0 []),
(133, .layer 0x28b33c40d632a2688 0x0 []),
(131, .layer 0x28b33c40d5c2a2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_322_273_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [322]) ++ [273]) t_d584_322_273 = true := by
  simp only [t_d584_322_273, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_322_268 : Tree := .layer 0x0 0xed0a86421752f0ca86421 [(193, .layer 0x2e118ba60cd2a2688 0xed30a86421752f0ca864037698543210ba9786543201bb4c2a19085d4bc32a1900dda6150c842ea5e1950c806ed30a86421752f0ca86403 [(138, .endScan 0x26168cf030d6a2688),
(134, .endScan 0x25185d8385d2a2688)]),
(176, .layer 0x0 0x7652198340a7b985246031bb290cc1a053dcc29230985d950e60482dea610d58086eca87302416f53086ac241 [(131, .endScan 0x350e8c2e70c2a2688)]),
(168, .layer 0x0 0x521346789078ab921356408c86eb302416f31468ac421 [(146, .endScan 0x1486ceb302416f31468ac241),
(145, .endScan 0x321d3acc0905bcc51a2b010c6ba51606732a2688),
(133, .endScan 0x2e0357740532a4688),
(131, .endScan 0x6ba51660cb2a2688)]),
(162, .layer 0x0 0x0 [(148, .endScan 0xeca435126814f7304a8c261),
(145, .endScan 0x6ba882578b2a2688),
(137, .endScan 0x6ba862999c2a2688),
(133, .endScan 0x6ba3021b9d2a2688)]),
(161, .layer 0x2ea1c186acc2a2688 0x0 [(148, .endScan 0x3b290d449a053dcc12a3018f0ac5c0e7252a2688),
(146, .endScan 0x6b18c3566c2a2688),
(138, .endScan 0x2ea04c3565c2a2688),
(134, .endScan 0x6ba500b99d2a2688)]),
(148, .layer 0x0 0x8624b12ce10f374642c8a1 [(137, .endScan 0x6ae8c2666c2a2688),
(131, .endScan 0x6ae8c26acc2a2688)]),
(146, .layer 0x0 0x0 [(137, .endScan 0x26a18c2e85d2a2688),
(133, .endScan 0x2ea18c26a5c2a2688)]),
(145, .layer 0x6bac604af12a2688 0x0 [(138, .endScan 0x6bac01d9992a2688),
(134, .endScan 0x28ba0c339592a2688)]),
(138, .layer 0x0 0x0 [(133, .endScan 0x2ea04c1ea632a2688)]),
(137, .layer 0x26a1d185d0b2a2688 0x0 [(134, .endScan 0x30a1dc2cc632a2688)]),
(134, .layer 0x0 0x0 []),
(133, .layer 0x2ea1c184d4b2a2688 0x0 []),
(131, .layer 0x2ea1c184d592a2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_322_268_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [322]) ++ [268]) t_d584_322_268 = true := by
  simp only [t_d584_322_268, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_322_265 : Tree := .layer 0x0 0xed0a86421752f0ca86421 [(193, .layer 0x2b1a898e09d2a4688 0x2a190cc3b043dd4b081aa15da6150c842ea5e1950c806ed30a86421752f0ca864037698543210ba9786543201bb4c2a19085d4bc32a1900dda6150c842ea5e1950c806ed30a86421752f0ca86403 [(134, .endScan 0x2b1a89b04cd2a4688)]),
(176, .layer 0x35046ac53a46a2688 0x7652198340a7b985246031bb290cc1a053dcc29230985d950e60482dea610d58482eca87302416f53086ac421 [(131, .endScan 0x1d1ae04631caa2688)]),
(168, .layer 0x25c28c46b1b2a2688 0x321bacc0905bcc51a2b010d0d9d660482de628d15840a [(148, .endScan 0x521b3acc0905bcc51a2b100f502e82cccb2a2688),
(134, .endScan 0x35828c25ccb2a2688),
(133, .endScan 0x25c28c46ae32a2688),
(131, .endScan 0x36805c6a0e32a5688)]),
(162, .layer 0x25b80c46ae32a2688 0x0 [(148, .endScan 0x26a05c2e70b2a2688),
(145, .endScan 0x3b2a190d4c03dd4c28a019345a761067632a2688),
(140, .endScan 0x26a28c2e84b6a2688),
(133, .endScan 0x2bb80c4695c2a2688)]),
(161, .layer 0x2eb002f0cec2a2688 0x4312589670879ba30165428 [(148, .endScan 0x3b290d449a053dcc12a3018e6a0578670d2a2688),
(146, .endScan 0x3b2a190d4c03dd4c28209936eb0078674c2a2688),
(140, .endScan 0x26a1d18684d6a2688),
(134, .endScan 0x6b858c578c2a2688)]),
(148, .layer 0x26a05785ce12a2688 0x0 [(138, .endScan 0x2ea0681cd592a2688),
(131, .endScan 0x26a05785ce12a2688)]),
(146, .layer 0x6b03b85ce12a2688 0x0 [(140, .endScan 0x26a18c2e84d6a2688),
(133, .endScan 0x6b03b85d192a2688)]),
(145, .layer 0x2bb84188cec2a2688 0x10c496259c21e6e8c05914a [(140, .endScan 0x5b9cc0684d6a2688),
(134, .endScan 0x2bb8418674c2a2688)]),
(140, .layer 0x26a1d185d096a2688 0x0 [(131, .endScan 0x28b9cc063296a2688)]),
(138, .layer 0x26a40b85ce32a2688 0x0 [(133, .endScan 0x2ea44183d632a2688)]),
(134, .layer 0x2bb841868e92a2688 0x0 []),
(133, .layer 0x25b83188d632a2688 0x0 []),
(131, .layer 0x25b83188d5c2a2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_322_265_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [322]) ++ [265]) t_d584_322_265 = true := by
  simp only [t_d584_322_265, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_322_261 : Tree := .layer 0x0 0xed0a86421752f0ca86421 [(193, .layer 0x3175c6681d2a2688 0x543219876087ba96102543bb4c2a19085d4bc32a1900dda6150c842ea5e1950c806ed30a86421752f0ca864037698543210ba9786543201bb4c2a19085d4bc32a1900dda6150c842ea5e1950c806ed30a86421752f0ca86403 []),
(176, .layer 0x1d1ae0463646a2688 0x7652198340a7b985246130bb2a1cc0905bd4c21ab010dd950e60482dea610d58482eca87302416f53086ac421 [(131, .endScan 0x1d1ae04635c8a2688)]),
(168, .layer 0x25c28c46a636a2688 0x0 [(148, .endScan 0x3b21d2cc0905bcd41a2b10875105c2cc4b6a2688),
(146, .endScan 0x2dc0683434b6a2688),
(145, .endScan 0x3b21d2cc0905bcd41a2b010e5c28c4632b6a2688),
(134, .endScan 0x25c30a29d0b6a2688),
(131, .endScan 0x25c28c46a636a2688)]),
(162, .layer 0x6b05385ce32a2688 0x0 [(148, .endScan 0x3b290d449a053dcc12a309866a05c2e30b6a2688),
(145, .endScan 0x3b2a190d4c03dd4c28a019368a363067632a2688),
(140, .endScan 0x2ea20c26a4b6a2688),
(137, .endScan 0x5b81cc695c2a2688)]),
(161, .layer 0x2eb03070cec2a2688 0xa4268cf120f1572420ac870a42ce69120f517248a0c27 [(146, .endScan 0x3b2a190d4c03dd4c282099346b03b8670d2a2688),
(140, .endScan 0x2ea1c186a4c6a2688),
(138, .endScan 0x2eb0318674c2a2688)]),
(148, .layer 0x2ea04784d496a2688 0x0 [(138, .endScan 0x35a04c25c596a2688),
(137, .endScan 0x28ba66068696a2688),
(131, .endScan 0x26a05785c616a2688)]),
(146, .layer 0x6b03b85ce12a2688 0x0 [(140, .endScan 0x2ea18c26a4c6a2688),
(137, .endScan 0x6b03b85d192a2688)]),
(145, .layer 0x30a1ca70b9c2a2688 0x0 [(140, .endScan 0x3ba5c06a4c6a2688),
(138, .endScan 0x30a1cb85ccc2a2688),
(134, .endScan 0x5b8438675c2a2688)]),
(140, .layer 0x2ea1c184d496a2688 0x0 [(131, .endScan 0x20b9dc063616a2688)]),
(138, .layer 0x6b03b85ce12a2688 0x0 []),
(137, .layer 0x6b03a70ba32a2688 0x0 [(134, .endScan 0x5b833869632a2688)]),
(134, .layer 0x5b843868eb2a2688 0x0 []),
(131, .layer 0x6b03a70b9c2a2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_322_261_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [322]) ++ [261]) t_d584_322_261 = true := by
  simp only [t_d584_322_261, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_322_193 : Tree := .layer 0x0 0x867543210ba9786543201c33aa19085d4bc32a1900e19d50c842ea5e1950c8070cea86421752f0ca86403867543210ba9786543201c33aa19085d4bc32a1900e19d50c842ea5e1950c8070cea86421752f0ca86403 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_322_193_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [322]) ++ [193]) t_d584_322_193 = true := by
  simp only [t_d584_322_193, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_322_176 : Tree := .layer 0x0 0xca430e6814f730a48c063652187340a7b985246130b2a1c38905bd4c21ab010d950e1c482dea610d58482ca870e2416f53086ac421 [(131, .layer 0x1d1ae0463638a2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_322_176_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [322]) ++ [176]) t_d584_322_176 = true := by
  simp only [t_d584_322_176, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_322_168 : Tree := .layer 0x0 0x0 [(148, .layer 0x0 0xc872b0e2416f35068ac421 []),
(146, .layer 0x0 0xc872b0e2416f35068ac241 []),
(145, .layer 0x35205d0539c6a2688 0xc872b0e2416f35068ac043 []),
(134, .layer 0x0 0x0 []),
(133, .layer 0x2dc01d069596a2688 0x0 []),
(131, .layer 0x25c28c46a5c6a2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_322_168_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [322]) ++ [168]) t_d584_322_168 = true := by
  simp only [t_d584_322_168, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_322_162 : Tree := .layer 0x0 0x0 [(148, .layer 0x0 0xca432f06814f7304a8c261 []),
(145, .layer 0x35a0c184ce96a2688 0xca864330e0f7530a28064d []),
(140, .layer 0x0 0x0 []),
(137, .layer 0x25b80c46ae16a2688 0x0 []),
(133, .layer 0x5b36206ae16a2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_322_162_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [322]) ++ [162]) t_d584_322_162 = true := by
  simp only [t_d584_322_162, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_322_161 : Tree := .layer 0x0 0x0 [(148, .layer 0x2ea04786ac98a2688 0xca432f06814f7304a8c063 []),
(146, .layer 0x26a1d186a616a2688 0xca864330e0f7530a08264d []),
(140, .layer 0x2ea1c186ac98a2688 0x0 []),
(138, .layer 0x28b360c6a616a2688 0x0 []),
(134, .layer 0x28a368c63296a2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_322_161_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [322]) ++ [161]) t_d584_322_161 = true := by
  simp only [t_d584_322_161, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_322_148 : Tree := .layer 0x0 0x0 [(138, .layer 0x0 0x0 []),
(137, .layer 0x20b9ea06b0b2a2688 0x0 []),
(131, .layer 0x26a05785c5c2a2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_322_148_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [322]) ++ [148]) t_d584_322_148 = true := by
  simp only [t_d584_322_148, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_322_146 : Tree := .layer 0x0 0x0 [(140, .layer 0x0 0x0 []),
(137, .layer 0x25b80cc6a632a2688 0x0 []),
(133, .layer 0x3b36a05c632a2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_322_146_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [322]) ++ [146]) t_d584_322_146 = true := by
  simp only [t_d584_322_146, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_322_145 : Tree := .layer 0x0 0x0 [(140, .layer 0x3ba5c06ac98a2688 0x0 []),
(138, .layer 0x20a35c46ae32a2688 0x0 []),
(134, .layer 0x25a30c4672b2a2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_322_145_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [322]) ++ [145]) t_d584_322_145 = true := by
  simp only [t_d584_322_145, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_322_140 : Tree := .layer 0x0 0x0 [(131, .layer 0x20b9dc0635c2a2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_322_140_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [322]) ++ [140]) t_d584_322_140 = true := by
  simp only [t_d584_322_140, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_322_138 : Tree := .layer 0x0 0x0 [(133, .layer 0x28b33c063632a2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_322_138_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [322]) ++ [138]) t_d584_322_138 = true := by
  simp only [t_d584_322_138, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_322_137 : Tree := .layer 0x0 0x0 [(134, .layer 0x25a36203d2b2a2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_322_137_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [322]) ++ [137]) t_d584_322_137 = true := by
  simp only [t_d584_322_137, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_322_134 : Tree := .layer 0x0 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_322_134_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [322]) ++ [134]) t_d584_322_134 = true := by
  simp only [t_d584_322_134, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_322_133 : Tree := .layer 0x0 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_322_133_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [322]) ++ [133]) t_d584_322_133 = true := by
  simp only [t_d584_322_133, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_322_131 : Tree := .layer 0x0 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_322_131_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [322]) ++ [131]) t_d584_322_131 = true := by
  simp only [t_d584_322_131, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_322 : Tree := .layer 0x0 0xcea86421752f0ca8642100 [(304, t_d584_322_304), (296, t_d584_322_296), (289, t_d584_322_289), (276, t_d584_322_276), (273, t_d584_322_273), (268, t_d584_322_268), (265, t_d584_322_265), (261, t_d584_322_261), (193, t_d584_322_193), (176, t_d584_322_176), (168, t_d584_322_168), (162, t_d584_322_162), (161, t_d584_322_161), (148, t_d584_322_148), (146, t_d584_322_146), (145, t_d584_322_145), (140, t_d584_322_140), (138, t_d584_322_138), (137, t_d584_322_137), (134, t_d584_322_134), (133, t_d584_322_133), (131, t_d584_322_131)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_322_ok : valid 3 ((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [322]) t_d584_322 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_d584_322_304_ok, t_d584_322_296_ok, t_d584_322_289_ok, t_d584_322_276_ok, t_d584_322_273_ok, t_d584_322_268_ok, t_d584_322_265_ok, t_d584_322_261_ok, t_d584_322_193_ok, t_d584_322_176_ok, t_d584_322_168_ok, t_d584_322_162_ok, t_d584_322_161_ok, t_d584_322_148_ok, t_d584_322_146_ok, t_d584_322_145_ok, t_d584_322_140_ok, t_d584_322_138_ok, t_d584_322_137_ok, t_d584_322_134_ok, t_d584_322_133_ok, t_d584_322_131_ok, Bool.and_self]

private def t_d584_304_259 : Tree := .layer 0x0 0x1da150c842ea5e1950c842ed0a86421752f0ca86421 [(168, .layer 0x2e029d30a5b522688 0x10dd9660482de628d15840a [(148, .endScan 0x6b818ae06b722688),
(134, .endScan 0x28cae181b0b722688)]),
(162, .layer 0x283ae130a5b522688 0x150c8661d821eea550418caa6428ed300f1572a2840c7 [(140, .endScan 0x28c86b8570b322688),
(137, .endScan 0x35c01b350cb522688),
(133, .endScan 0x28ce8c70a63522688)]),
(148, .layer 0x350857b3161322688 0x0 [(138, .endScan 0x35185898b99322688)]),
(146, .layer 0x30af512b071522688 0x0 [(140, .endScan 0x30ba8958399522688),
(137, .endScan 0x35c03b35059522688),
(133, .endScan 0x18bae135059522688)]),
(140, .layer 0x28d70710b99322688 0x0 []),
(138, .layer 0x28c6e110b9b322688 0x0 [(133, .endScan 0x283ae113c2b322688)]),
(134, .layer 0x28c6e0d0b9c322688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_304_259_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [304]) ++ [259]) t_d584_304_259 = true := by
  simp only [t_d584_304_259, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_304_168 : Tree := .layer 0x0 0x0 [(148, .layer 0x0 0x1286cb0e2416f31468ac421 []),
(146, .layer 0x0 0x1286cb0e2416f31468ac241 []),
(134, .layer 0x0 0x0 []),
(131, .layer 0x2e029d30a5a722688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_304_168_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [304]) ++ [168]) t_d584_304_168 = true := by
  simp only [t_d584_304_168, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_304_162 : Tree := .layer 0x0 0x0 [(148, .layer 0x0 0xca432f06814f7304a8c261 []),
(145, .layer 0x2dc05c70711722688 0xa86432d0e0f1752a28064d []),
(140, .layer 0x0 0x0 []),
(137, .layer 0x30d750550e1722688 0x0 []),
(133, .layer 0x28ce8c70a54722688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_304_162_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [304]) ++ [162]) t_d584_304_162 = true := by
  simp only [t_d584_304_162, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_304_148 : Tree := .layer 0x0 0x0 [(138, .layer 0x0 0x0 []),
(131, .layer 0x30b8572b072322688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_304_148_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [304]) ++ [148]) t_d584_304_148 = true := by
  simp only [t_d584_304_148, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_304_146 : Tree := .layer 0x0 0x0 [(140, .layer 0x0 0x0 []),
(137, .layer 0x35c30ad5063322688 0x0 []),
(133, .layer 0x18bae135053322688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_304_146_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [304]) ++ [146]) t_d584_304_146 = true := by
  simp only [t_d584_304_146, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_304_140 : Tree := .layer 0x0 0x0 [(131, .layer 0x30b58395c0c722688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_304_140_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [304]) ++ [140]) t_d584_304_140 = true := by
  simp only [t_d584_304_140, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_304_138 : Tree := .layer 0x0 0x0 [(133, .layer 0x3036b195c23322688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_304_138_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [304]) ++ [138]) t_d584_304_138 = true := by
  simp only [t_d584_304_138, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_304_134 : Tree := .layer 0x0 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_304_134_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [304]) ++ [134]) t_d584_304_134 = true := by
  simp only [t_d584_304_134, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_304_131 : Tree := .layer 0x0 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_304_131_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [304]) ++ [131]) t_d584_304_131 = true := by
  simp only [t_d584_304_131, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_304 : Tree := .layer 0x0 0x19d50c842ea5e1950c842cea86421752f0ca86421290bb1a0545cba923098550dd8482e2a5d0d58482a86ec2417152e86ac421 [(259, t_d584_304_259), (168, t_d584_304_168), (162, t_d584_304_162), (148, t_d584_304_148), (146, t_d584_304_146), (140, t_d584_304_140), (138, t_d584_304_138), (134, t_d584_304_134), (131, t_d584_304_131)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_304_ok : valid 3 ((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [304]) t_d584_304 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_d584_304_259_ok, t_d584_304_168_ok, t_d584_304_162_ok, t_d584_304_148_ok, t_d584_304_146_ok, t_d584_304_140_ok, t_d584_304_138_ok, t_d584_304_134_ok, t_d584_304_131_ok, Bool.and_self]

private def t_d584_296_276 : Tree := .layer 0x0 0x843576120b89a73456210c21abb0905c4d39a2b108610d5d8482e269cd158842768543210ba9786543210bb42a19085d4bc32a19085da150c842ea5e1950c843086aec2417134e68ac421 [(162, .layer 0x0 0x44a1abb0905c4d39a2b100e250d5d8482e269cd158842 [(145, .endScan 0x544a1abb0905c4d39a2b100c5c353a868c8e2688),
(133, .endScan 0x28cb0b84a5c2e2688)]),
(134, .layer 0x0 0x0 []),
(131, .layer 0x30b6119518b8e2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_296_276_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [296]) ++ [276]) t_d584_296_276 = true := by
  simp only [t_d584_296_276, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_296_274 : Tree := .layer 0x0 0x421abb0905c4d39a2b0904843576120b89a73456120c21abb0905c4d39a2b090610d5d8482e269cd158483086aec2417134e68ac241843576120b89a734561208ed0a86421752f0ca86421768543210ba9786543201bb42a19085d4bc32a19085da150c842ea5e1950c843086aec2417134e68ac241 [(162, .layer 0x0 0x8943576120b89a73456120c4a1abb0905c4d39a2b0904 [(148, .endScan 0x151286aec2417134e68ac241),
(145, .endScan 0x4c521abb0905c4d39a2b090761686819ac2e2688),
(133, .endScan 0x28d70744c8c2e2688)]),
(161, .layer 0x28c70b28cd42e2688 0x44a1abb0905c4d39a2b0906250d5d8482e269cd1584831286aec2417134e68ac241 [(134, .endScan 0x289b0b7029c2e2688)]),
(134, .layer 0x0 0x0 []),
(133, .layer 0x30a6c19519c2e2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_296_274_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [296]) ++ [274]) t_d584_296_274 = true := by
  simp only [t_d584_296_274, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_296_262 : Tree := .layer 0x0 0x768543210ba9786543210bb42a19085d4bc32a1900dda150c842ea5e1950c842ed0a86421752f0ca86421 [(162, .layer 0x0 0x532149876087ab95312064aa190cc3b043dd4a9893204a42ce69120f517248a2c61 [(145, .endScan 0x4aa190d43b043dd4a98932070bb0aa88cc2e2688),
(133, .endScan 0x289b0b4629c2e2688)]),
(161, .layer 0x28990d7035c2e2688 0x0 [(148, .endScan 0x3b290d449a053dcc12a3018f5185285ccc8e2688),
(146, .endScan 0x2a190cc53b043dd49a9082370bb0b4168c8e2688),
(140, .endScan 0x36021b6078a4e5688),
(138, .endScan 0x303750a8ccc8e2688)]),
(148, .layer 0x0 0x0 [(138, .endScan 0x0),
(137, .endScan 0x30a85d60ccc2e2688),
(131, .endScan 0xd740ae31d2e2688)]),
(146, .layer 0x0 0xa426912ce10f572426a8c1 [(137, .endScan 0x2e210d708ccae2688),
(133, .endScan 0xbac0b1ae62e2688)]),
(145, .layer 0x28d6e810d192e2688 0x0 [(140, .endScan 0x36021b5078c4e5688),
(138, .endScan 0x30370aa8ccc8e2688)]),
(140, .layer 0x0 0xa426930ce10f572426a0c9 []),
(138, .layer 0x0 0x0 [(133, .endScan 0x20d751710998e2688)]),
(137, .layer 0x30974a151992e2688 0x0 []),
(133, .layer 0x28d6e81039c2e2688 0x0 []),
(131, .layer 0x28d6e8103a32e2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_296_262_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [296]) ++ [262]) t_d584_296_262 = true := by
  simp only [t_d584_296_262, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_296_259 : Tree := .layer 0x0 0x3b42a19085d4bc32a19085da150c842ea5e1950c842ed0a86421752f0ca86421 [(162, .layer 0x2d186a7085c4e2688 0x543219876087ba95310642a990a3b4c03c55ca8990324 [(148, .endScan 0x3b290d449a053dcc12a309868cb0b84acc2e2688),
(145, .endScan 0x2a190cd43b043dd4a98812345986a750cc4e2688),
(133, .endScan 0x2d186a7085c4e2688)]),
(148, .layer 0x28d740d0d612e2688 0x0 [(138, .endScan 0x30ba876118c4e2688)]),
(146, .layer 0x283ae0d0d642e2688 0x0 [(140, .endScan 0x351856a518c2e2688),
(137, .endScan 0x36a05c6c0cc4e2688),
(133, .endScan 0x28c6e0d41ac2e2688)]),
(140, .layer 0x6a34ad5c212e2688 0x0 []),
(138, .layer 0x309750ec2314e2688 0x0 [(133, .endScan 0x20d7512e2194e2688)]),
(134, .layer 0x283ae810d632e2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_296_259_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [296]) ++ [259]) t_d584_296_259 = true := by
  simp only [t_d584_296_259, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_296_162 : Tree := .layer 0x0 0x0 [(148, .layer 0x0 0xca432f06814f7304a8c261 []),
(145, .layer 0x30bb0a551198e2688 0xca864330e0f7530a28064d []),
(140, .layer 0x0 0x0 []),
(137, .layer 0xd7506e8d18e2688 0x0 []),
(133, .layer 0x2d186a708538e2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_296_162_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [296]) ++ [162]) t_d584_296_162 = true := by
  simp only [t_d584_296_162, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_296_148 : Tree := .layer 0x0 0x0 [(138, .layer 0x0 0x0 []),
(131, .layer 0x30b6119518b8e2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_296_148_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [296]) ++ [148]) t_d584_296_148 = true := by
  simp only [t_d584_296_148, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_296_146 : Tree := .layer 0x0 0x0 [(140, .layer 0x0 0x0 []),
(137, .layer 0x283ae0f41518e2688 0x0 []),
(133, .layer 0x30a6c19519c2e2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_296_146_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [296]) ++ [146]) t_d584_296_146 = true := by
  simp only [t_d584_296_146, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_296_140 : Tree := .layer 0x0 0x0 [(131, .layer 0x2e031b14c2b2e2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_296_140_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [296]) ++ [140]) t_d584_296_140 = true := by
  simp only [t_d584_296_140, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_296_138 : Tree := .layer 0x0 0x0 [(133, .layer 0x20d7512e2132e2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_296_138_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [296]) ++ [138]) t_d584_296_138 = true := by
  simp only [t_d584_296_138, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_296_134 : Tree := .layer 0x0 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_296_134_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [296]) ++ [134]) t_d584_296_134 = true := by
  simp only [t_d584_296_134, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_296_131 : Tree := .layer 0x0 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_296_131_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [296]) ++ [131]) t_d584_296_131 = true := by
  simp only [t_d584_296_131, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_296 : Tree := .layer 0x0 0x33aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca864210 [(276, t_d584_296_276), (274, t_d584_296_274), (262, t_d584_296_262), (259, t_d584_296_259), (162, t_d584_296_162), (148, t_d584_296_148), (146, t_d584_296_146), (140, t_d584_296_140), (138, t_d584_296_138), (134, t_d584_296_134), (131, t_d584_296_131)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_296_ok : valid 3 ((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [296]) t_d584_296 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_d584_296_276_ok, t_d584_296_274_ok, t_d584_296_262_ok, t_d584_296_259_ok, t_d584_296_162_ok, t_d584_296_148_ok, t_d584_296_146_ok, t_d584_296_140_ok, t_d584_296_138_ok, t_d584_296_134_ok, t_d584_296_131_ok, Bool.and_self]

private def t_d584_290_276 : Tree := .layer 0x0 0x1da150c842ea5e1950c842ed0a86421752f0ca86421768543210ba9786543201bb42a19085d4bc32a19085da150c842ea5e1950c842a430ce6815172e4a8c261 [(161, .layer 0x616e3157842e2688 0x58129346708a7b924516308 [(146, .endScan 0x2a190d44bb043dd48aa101b751a888338cae2688),
(140, .endScan 0x61718abc2c2e2688),
(138, .endScan 0x616e8a3c0d2e2688)]),
(146, .layer 0x0 0xa8624cf300f17528246ac1 [(137, .endScan 0x3006e8acc19ae2688),
(133, .endScan 0x351a88a0399ae2688)]),
(145, .layer 0x51ae0567618e2688 0x2c0949a338453dc9228b184 [(140, .endScan 0x51702b3b318e2688),
(138, .endScan 0x616e8abc0c2e2688)]),
(140, .layer 0x0 0x0 [(131, .endScan 0x251708b074e2e2688)]),
(138, .layer 0x0 0x0 [(133, .endScan 0x616e8ac6312e2688)]),
(137, .layer 0x51ae056ae18e2688 0xb025268ce114f7248a2c61 []),
(134, .layer 0x0 0x0 []),
(133, .layer 0x51ae056a638e2688 0x0 []),
(131, .layer 0x251ae1160e92e2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_290_276_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [290]) ++ [276]) t_d584_290_276 = true := by
  simp only [t_d584_290_276, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_290_273 : Tree := .layer 0x0 0x1da150c842ea5e1950c842ed0a86421752f0ca86421768543210ba9786543201bb42a19085d4bc32a19085da150c842ea5e1950c842a86430ec11752ea28064d [(161, .layer 0x615dc62b842e2688 0xa6428ed300f1572a0248c7150c8661d821eea544118caed30a86421752f0ca86403 [(140, .endScan 0x616e315c1c2e2688),
(138, .endScan 0x606dd13c0d8e2688)]),
(148, .layer 0x51ae0567642e2688 0x0 [(138, .endScan 0x201ae8b560d2e2688),
(137, .endScan 0x51ae056b1c2e2688),
(131, .endScan 0x35068d1078d8e2688)]),
(146, .layer 0x3015dd153818e2688 0x150c499e601e2ea5040d58a [(140, .endScan 0x281ae8b1a198e2688),
(133, .endScan 0x3015dd152318e2688)]),
(140, .layer 0x512e0567662e2688 0x0 [(131, .endScan 0x506e11674e8e2688)]),
(138, .layer 0x606dd157818e2688 0x0 [(133, .endScan 0x606dd156318e2688)]),
(137, .layer 0x5135c0ad632e2688 0x0 [(134, .endScan 0x5135c16b0b2e2688)]),
(134, .layer 0x5135c167612e2688 0x0 []),
(133, .layer 0x5135c0ace52e2688 0x0 []),
(131, .layer 0x5075c22ce98e2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_290_273_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [290]) ++ [273]) t_d584_290_273 = true := by
  simp only [t_d584_290_273, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_290_268 : Tree := .layer 0x0 0xed0a86421752f0ca86421768543210ba9786543210bb42a19085d4bc32a1900dda150c842ea5e1950c842ed0a86421752f0ca86421 [(161, .layer 0x2616e11078d2e2688 0x1da6150c842ea5e1950c806ed30a86421752f0ca86403 [(138, .endScan 0x606e8abc0cae2688),
(134, .endScan 0x30169ca3c252e2688)]),
(148, .layer 0x0 0xa8624cf120f17526248ac1 [(137, .endScan 0x3014e8acc1d2e2688),
(131, .endScan 0x261708a878d2e2688)]),
(146, .layer 0x0 0x0 [(137, .endScan 0x281ae8b4a192e2688),
(133, .endScan 0x281ae8b46292e2688)]),
(145, .layer 0x616e11578c2e2688 0x0 [(138, .endScan 0x606e8abc0cae2688),
(134, .endScan 0x251a8cb06652e2688)]),
(138, .layer 0x0 0x0 [(133, .endScan 0x2e1a88a1199ae2688)]),
(137, .layer 0x2616e11518b2e2688 0xa264912ce10f572462a08d []),
(134, .layer 0x0 0x0 []),
(133, .layer 0x2616e1150ce2e2688 0x0 []),
(131, .layer 0x2616e1150f12e2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_290_268_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [290]) ++ [268]) t_d584_290_268 = true := by
  simp only [t_d584_290_268, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_290_265 : Tree := .layer 0x0 0xed0a86421752f0ca86421768543210ba9786543210bb42a19085d4bc32a1900dda150c842ea5e1950c842ed0a86421752f0ca86421 [(161, .layer 0x612d232ce52e2688 0xa6428ed300f1572a0246c9543219876087ba95103642bb4c2a19085d4bc32a1900dda6150c842ea5e1950c806ed30a86421752f0ca86403 []),
(148, .layer 0x51ae056ae42e2688 0x0 [(138, .endScan 0x201ae8b160dae2688),
(131, .endScan 0x251ae0560e52e2688)]),
(146, .layer 0x2e12d190ce12e2688 0x0 [(140, .endScan 0x2e128c86b192e2688),
(133, .endScan 0x2e12d190d192e2688)]),
(145, .layer 0x5135c0ace52e2688 0x150c499e241e2ea4c41158a [(140, .endScan 0x512e0567352e2688),
(134, .endScan 0x5135c1670d2e2688)]),
(140, .layer 0x2616e0551a32e2688 0x0 [(131, .endScan 0x2616e0551a32e2688)]),
(138, .layer 0x20175d162c1ae2688 0x0 [(133, .endScan 0x20175d16219ae2688)]),
(134, .layer 0x2615dc151a12e2688 0x0 []),
(133, .layer 0x2615dc0aa262e2688 0x0 []),
(131, .layer 0x2615dc0aa342e2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_290_265_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [290]) ++ [265]) t_d584_290_265 = true := by
  simp only [t_d584_290_265, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_290_261 : Tree := .layer 0x0 0xed0a86421752f0ca86421768543210ba9786543210bb42a19085d4bc32a1900dda150c842ea5e1950c842ed0a86421752f0ca86421 [(161, .layer 0x615d872d442e2688 0xa864330ec10f752a204c877698543210ba9786543201bb4c2a19085d4bc32a1900dda6150c842ea5e1950c806ed30a86421752f0ca86403 []),
(148, .layer 0x51ae0562e4ae2688 0x0 [(138, .endScan 0x51ae8b460d2e2688),
(137, .endScan 0x51ae05631cae2688),
(131, .endScan 0x28068d168ceae2688)]),
(146, .layer 0x3015dd15841ce2688 0x0 [(140, .endScan 0x281ae8b4219ae2688),
(137, .endScan 0x2818dd16819ae2688)]),
(145, .layer 0x5135c0ace1ae2688 0x2909a44b3843d5c900aa31c [(140, .endScan 0x512e056731ae2688),
(138, .endScan 0x606dd1560cce2688)]),
(140, .layer 0x512e0562e6ae2688 0x0 [(131, .endScan 0x2506e1160ceae2688)]),
(138, .layer 0x28075d168c1ae2688 0x0 []),
(137, .layer 0x5135c0ac63ae2688 0xa426912ce10f572402a6c9 []),
(134, .layer 0x5135c162e1ae2688 0x0 []),
(131, .layer 0x25075c22c19ae2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_290_261_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [290]) ++ [261]) t_d584_290_261 = true := by
  simp only [t_d584_290_261, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_290_161 : Tree := .layer 0x0 0x10cea86421752f0ca86403867543210ba9786543201c33aa19085d4bc32a1900e19d50c842ea5e1950c8070cea86421752f0ca86403 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_290_161_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [290]) ++ [161]) t_d584_290_161 = true := by
  simp only [t_d584_290_161, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_290_148 : Tree := .layer 0x0 0x0 [(138, .layer 0x0 0x0 []),
(137, .layer 0x51ae056ae18e2688 0x0 []),
(131, .layer 0x2606e1150f1ae2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_290_148_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [290]) ++ [148]) t_d584_290_148 = true := by
  simp only [t_d584_290_148, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_290_146 : Tree := .layer 0x0 0x0 [(140, .layer 0x0 0x0 []),
(137, .layer 0x2818dd169432e2688 0x0 []),
(133, .layer 0x3015dd158462e2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_290_146_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [290]) ++ [146]) t_d584_290_146 = true := by
  simp only [t_d584_290_146, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_290_145 : Tree := .layer 0x0 0x0 [(140, .layer 0x512e0567662e2688 0x0 []),
(138, .layer 0x606dd157818e2688 0x0 []),
(134, .layer 0x5135c162e1ae2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_290_145_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [290]) ++ [145]) t_d584_290_145 = true := by
  simp only [t_d584_290_145, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_290_140 : Tree := .layer 0x0 0x0 [(131, .layer 0x2506e1160e9ce2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_290_140_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [290]) ++ [140]) t_d584_290_140 = true := by
  simp only [t_d584_290_140, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_290_138 : Tree := .layer 0x0 0x0 [(133, .layer 0x606dd158c62e2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_290_138_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [290]) ++ [138]) t_d584_290_138 = true := by
  simp only [t_d584_290_138, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_290_137 : Tree := .layer 0x0 0x0 [(134, .layer 0x5135c163616e2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_290_137_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [290]) ++ [137]) t_d584_290_137 = true := by
  simp only [t_d584_290_137, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_290_134 : Tree := .layer 0x0 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_290_134_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [290]) ++ [134]) t_d584_290_134 = true := by
  simp only [t_d584_290_134, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_290_133 : Tree := .layer 0x0 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_290_133_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [290]) ++ [133]) t_d584_290_133 = true := by
  simp only [t_d584_290_133, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_290_131 : Tree := .layer 0x0 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_290_131_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [290]) ++ [131]) t_d584_290_131 = true := by
  simp only [t_d584_290_131, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_290 : Tree := .layer 0x0 0x19d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543201b3aa19085d4bc32a190859d50c842ea5e1950c8420 [(276, t_d584_290_276), (273, t_d584_290_273), (268, t_d584_290_268), (265, t_d584_290_265), (261, t_d584_290_261), (161, t_d584_290_161), (148, t_d584_290_148), (146, t_d584_290_146), (145, t_d584_290_145), (140, t_d584_290_140), (138, t_d584_290_138), (137, t_d584_290_137), (134, t_d584_290_134), (133, t_d584_290_133), (131, t_d584_290_131)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_290_ok : valid 3 ((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [290]) t_d584_290 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_d584_290_276_ok, t_d584_290_273_ok, t_d584_290_268_ok, t_d584_290_265_ok, t_d584_290_261_ok, t_d584_290_161_ok, t_d584_290_148_ok, t_d584_290_146_ok, t_d584_290_145_ok, t_d584_290_140_ok, t_d584_290_138_ok, t_d584_290_137_ok, t_d584_290_134_ok, t_d584_290_133_ok, t_d584_290_131_ok, Bool.and_self]

private def t_d584_276 : Tree := .layer 0x0 0x33aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a19084 [(266, .layer 0x0 0x3b42a19085d4bc32a1900dda150c842ea5e1950c842ed0a86421752f0ca86421768543210ba9786543210bb42a19085d4bc32a1900dda150c842ea5e1950c842ed0a86421752f0ca86421 [(146, .layer 0x0 0x2a1894c3b043dd4a109832ca864330ec10f7528426ca1 [(137, .endScan 0x51ae6a621c362688)]),
(145, .layer 0x2b1ae0d0a66322688 0x0 [(140, .endScan 0x61666abc29322688),
(134, .endScan 0x2b1ae08531e322688)]),
(140, .layer 0x0 0xa862530ce10f75262480cb []),
(137, .layer 0x2b1ae0d0c65322688 0x0 [(134, .endScan 0x2b1a8cb031d322688)]),
(134, .layer 0x0 0x0 []),
(133, .layer 0x2b1ae0d0d61322688 0x0 []),
(131, .layer 0x2b1ae0d0d4c322688 0x0 [])]),
(259, .layer 0x0 0xed0a86421752f0ca86421768543210ba9786543210bb42a19085d4bc32a19085da150c842ea5e1950c842ed0a86421752f0ca86421 [(146, .layer 0x2e0ec190d49722688 0x2a190cc3b043dd4a108329ca8624ed300f175282460cb [(137, .endScan 0x2e0ec190c69722688)]),
(140, .layer 0x2b14631682e662688 0x0 []),
(138, .layer 0x231ae110d49762688 0x0 [(133, .endScan 0x2b1a8d16829662688)]),
(134, .layer 0x2b1ae054c2c662688 0x0 [])]),
(146, .layer 0x0 0x0 [(140, .layer 0x0 0x0 []),
(137, .layer 0x2b1ae0d0c65322688 0x0 []),
(133, .layer 0x351ac0d3075322688 0x0 [])]),
(140, .layer 0x0 0x0 [(131, .layer 0x35158d14a31662688 0x0 [])]),
(138, .layer 0x0 0x0 [(133, .layer 0x2816e8d33843a2688 0x0 [])]),
(134, .layer 0x0 0x0 []),
(131, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_276_ok : valid 3 ((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [276]) t_d584_276 = true := by
  simp only [t_d584_276, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_274 : Tree := .layer 0x0 0x33aa19085d4bc32a190859d50c842ea5e1950c806cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c806cea86421752f0ca8642167543210ba97865432108 [(268, .layer 0x0 0x768543210ba9786543210bb42a19085d4bc32a1900dda150c842ea5e1950c842ed0a86421752f0ca86421768543210ba9786543210bb42a19085d4bc32a1900dda150c842ea5e1950c842ed0a86421752f0ca86421 [(145, .layer 0x251ae110c5d662688 0x0 [(138, .endScan 0x281ae89e21ca62688),
(134, .endScan 0x251a8cb02e5662688)]),
(138, .layer 0x0 0xa862530ce10f75264280cb []),
(137, .layer 0x251ae110a5e662688 0x0 [(134, .endScan 0x251ae0852e6662688)]),
(134, .layer 0x0 0x0 []),
(133, .layer 0x251ae110b99662688 0x0 []),
(131, .layer 0x251ae110b8b662688 0x0 [])]),
(265, .layer 0x0 0x768543210ba9786543210bb42a19085d4bc32a1900dda150c842ea5e1950c842ed0a86421752f0ca86421768543210ba9786543210bb42a19085d4bc32a1900dda150c842ea5e1950c842ed0a86421752f0ca86421 [(145, .layer 0x25175c1a066662688 0x2a1894c3b043dd4a081932d50c8661d821eea5040d94aed30a86421752f0ca86403 []),
(140, .layer 0x2516e0d0c66662688 0x0 [(131, .endScan 0x2516e0d0c66662688)]),
(138, .layer 0x20175d13c43a62688 0xa862530ce10f75260284cb []),
(134, .layer 0x25175c10c63662688 0x0 []),
(133, .layer 0x25175c1a1a1662688 0x0 []),
(131, .layer 0x25175c1a18c662688 0x0 [])]),
(261, .layer 0x0 0x768543210ba9786543210bb42a19085d4bc32a1900dda150c842ea5e1950c842ed0a86421752f0ca86421768543210ba9786543210bb42a19085d4bc32a1900dda150c842ea5e1950c842ed0a86421752f0ca86421 [(145, .layer 0x3014d8f2b84662688 0x2a190cc3b043dd4a081329dda6150c842ea5e1950c806ed30a86421752f0ca86403 []),
(140, .layer 0x251ae0d31a1a62688 0x0 [(131, .endScan 0x2b1a8d16819a62688)]),
(138, .layer 0x5175d14c43662688 0x0 []),
(137, .layer 0x2518dc1a626a62688 0x0 [(134, .endScan 0x2b135c10d19a62688)]),
(134, .layer 0x2518dc131a3a62688 0x0 []),
(131, .layer 0x2519d1a2c0ba62688 0x0 [])]),
(145, .layer 0x0 0x433aa19085d4bc32a1900e19d50c842ea5e1950c8070cea86421752f0ca86403 []),
(140, .layer 0x0 0x0 [(131, .layer 0x2316e110d4bc62688 0x0 [])]),
(138, .layer 0x0 0x0 [(133, .layer 0x20175d13d41662688 0x0 [])]),
(137, .layer 0x0 0x0 [(134, .layer 0x231adc10a63c62688 0x0 [])]),
(134, .layer 0x0 0x0 []),
(133, .layer 0x0 0x0 []),
(131, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_274_ok : valid 3 ((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [274]) t_d584_274 = true := by
  simp only [t_d584_274, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_268 : Tree := .layer 0x0 0x67543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842 [(259, .layer 0x0 0x3b42a19085d4bc32a19085da150c842ea5e1950c842ed0a86421752f0ca86421768543210ba9786543210bb42a19085d4bc32a19085da150c842ea5e1950c842ed0a86421752f0ca86421 [(138, .layer 0x3512b190b898e2688 0xa864330ec10f7526420ca9 []),
(134, .layer 0x2b1a839682c662688 0x0 [])]),
(138, .layer 0x0 0x0 [(133, .layer 0x2e1ab1142352e2688 0x0 [])]),
(134, .layer 0x0 0x0 []),
(131, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_268_ok : valid 3 ((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [268]) t_d584_268 = true := by
  simp only [t_d584_268, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_266 : Tree := .layer 0x0 0x67543210ba9786543210b3aa19085d4bc32a1900d9d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543201b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543201b3aa19085d4bc32a190859d50c842ea5e1950c842 [(261, .layer 0x0 0x3b42a19085d4bc32a19085da150c842ea5e1950c806ed0a86421752f0ca86421768543210ba9786543210bb42a19085d4bc32a1900dda150c842ea5e1950c842ed0a86421752f0ca86421768543210ba9786543210bb42a19085d4bc32a1900dda150c842ea5e1950c842ed0a86421752f0ca86421 [(137, .layer 0x606d732b83862688 0xa864330ec10f7526204ca9 []),
(134, .layer 0x281add13383862688 0x0 []),
(131, .layer 0x2b075c22983a62688 0x0 [])]),
(137, .layer 0x0 0x10cea86421752f0ca86403 []),
(134, .layer 0x0 0x0 []),
(133, .layer 0x0 0x0 []),
(131, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_266_ok : valid 3 ((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [266]) t_d584_266 = true := by
  simp only [t_d584_266, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_262 : Tree := .layer 0x0 0xcea86421752f0ca8640367543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c806cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a1900d9d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a1900d9d50c842ea5e1950c842cea86421752f0ca86421 [(133, .layer 0x0 0x0 []),
(131, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_262_ok : valid 3 ((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [262]) t_d584_262 = true := by
  simp only [t_d584_262, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584_259 : Tree := .layer 0x0 0x19d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca86421 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_259_ok : valid 3 ((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) ++ [259]) t_d584_259 = true := by
  simp only [t_d584_259, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d584 : Tree := .layer 0x0 0x86ca4217350eca68421 [(546, t_d584_546), (532, t_d584_532), (530, t_d584_530), (518, t_d584_518), (515, t_d584_515), (324, t_d584_324), (322, t_d584_322), (304, t_d584_304), (296, t_d584_296), (290, t_d584_290), (276, t_d584_276), (274, t_d584_274), (268, t_d584_268), (266, t_d584_266), (262, t_d584_262), (259, t_d584_259)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d584_ok : valid 4 (((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [584])) t_d584 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_d584_546_ok, t_d584_532_ok, t_d584_530_ok, t_d584_518_ok, t_d584_515_ok, t_d584_324_ok, t_d584_322_ok, t_d584_304_ok, t_d584_296_ok, t_d584_290_ok, t_d584_276_ok, t_d584_274_ok, t_d584_268_ok, t_d584_266_ok, t_d584_262_ok, t_d584_259_ok, Bool.and_self]



set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem top_frontier : frontier base 0x0 = some (0, [2072, 1104, 1048]) :=
  by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem frontier_1060 :
    frontier (((base ++ [2072]) ++ [1104]) ++ [1060]) 0xa428615730ec8a462114850c2ae61d9148c42a428615730ec8a46210521430ab987645231094850c2ae61d9148c42a428615730ec8a4621 = some (0, [584, 578, 560, 552, 546, 524, 522, 515]) :=
  by decide +kernel

private theorem all_d (d : Nat) (hd : d ∈ [584, 578, 560, 552, 546, 524, 522, 515]) (hcond : d = 584) :
    ∃ t, valid 4 (((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [d])) t = true := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, t_d584_ok⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

private theorem finish : OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro tail hs hm ⟨⟨hout, _⟩, hb1104, hc1060, hdcond⟩
  have hlo := Shape.lo hs
  have hhi := Shape.hi hs
  have hpop := branch_triples hs hm
  have hin := inside_ge hout
  simp only [List.cons_append, List.nil_append, List.length_cons] at hlo hhi
  rcases tail with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, ds⟩⟩⟩⟩ <;> try simp at hlo
  have hb : b = 1104 := hb1104
  have hc : c = 1060 := hc1060
  have hd' : d = 584 := hdcond
  subst b
  subst c
  have ht : ∀ x ∈ a :: 1104 :: 1060 :: d :: ds, 128 ≤ x ∧ x < 2144 ∧ pop x = 3 := fun x hx =>
    ⟨hin x hx, triple_lt (pre := [3968]) hs hm (by decide) (hpop x hx) hx, hpop x hx⟩
  have haq : a ∈ candidates base :=
    candidate_mem hs hm rfl (List.Subset.refl _) (ht a (by simp)) (by decide)
  have har := frontier_mem haq hm top_frontier
  have hab : 1104 < a := triple_lt (pre := [3968, 2144]) hs hm (hpop a (by simp)) (hpop 1104 (by simp)) (by simp)
  have ha : a = 2072 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at har
    rcases har with rfl | rfl | rfl <;> omega
  subst a
  have eqp : [3968, 2144] ++ 2072 :: 1104 :: 1060 :: d :: ds =
      (((base ++ [2072]) ++ [1104]) ++ [1060]) ++ d :: ds := rfl
  have hs1 : Shape ((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ d :: ds) := eqp ▸ hs
  have hm1 : Maximal ((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ d :: ds) := eqp ▸ hm
  have hdq : d ∈ candidates (((base ++ [2072]) ++ [1104]) ++ [1060]) :=
    candidate_mem hs1 hm1 rfl (by intro x hx; simp [base] at hx ⊢; tauto)
      (ht d (by simp)) (by decide)
  have hdr := frontier_mem hdq hm1 frontier_1060
  obtain ⟨t, hv⟩ := all_d d hdr hd'
  have eq2 : (((base ++ [2072]) ++ [1104]) ++ [1060]) ++ d :: ds =
      (((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [d])) ++ ds := by simp
  have hs2 : Shape ((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [d])) ++ ds) := eq2 ▸ hs1
  have hm2 : Maximal ((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [d])) ++ ds) := eq2 ▸ hm1
  have hcert := valid_sound hs2 hm2 rfl
    (by intro x hx; simp [base] at hx ⊢; tauto)
    (fun x hx => ht x (by simp [hx]))
    (by simpa using (ht d (by simp)).2.2) (by simp at hhi; omega) hv
  change PaintCertificate ([3968, 2144] ++ 2072 :: 1104 :: 1060 :: d :: ds).tail
  rw [eqp, eq2]
  exact hcert

end E19InsideH1_1

open E19InsideH1_1

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := finish
