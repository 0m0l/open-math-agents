import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1

/-! Finite coverage for normalized prefixes with no outside triples.
A rejected child carries an explicit point order and block order that
increase the prefix. An eligible child carries an explicit coloring. -/

namespace E19InsideH1_2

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

private def t_d578_560 : Tree := .layer 0x0 0x1cd158842e6a1d590c482eca428615730ec8a462176521430ab98764523109cd158842e6a1d590c48276521430ab9876452310b9a2b1085cd43ab218905d94850c2ae61d9148c42e68ac4217350eac8624173456210b9a875643120b9a2b1085cd43ab218904cae864217512eca8642165743210ba8976543210b9a2b1085cd43ab218905cd158842e6a1d590c482e68ac4217350eac86241 [(321, .layer 0x0 0x876521430ab9876452310c3b290a1855cc3b229188443b290a1855cc3b22918861d94850c2ae61d9148c430eca428615730ec8a46213c1a2b1085cd3c2b218905e0d158842e69e1590c482f0ca86421752f0ca86421786543210ba9786543210c3b290a1855cc3b2291884876521430ab9876452310c3b290a1855cc3b2291885e0d158842e6a1d590c482f068ac4217350eac86241 [(268, .layer 0xa1048206e1589ae0c9912688 0x9876521430ab9876452310cc3b290a1855cc3b22918849876521430ab9876452310cc3b290a1855cc3b229188661d94850c2ae61d9148c428793456210b9a785643120c3c9a2b1085cd3c2b2189061e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(161, .endScan 0x5d41d88b1b9126880ba83311737224d1087a93456210b9a785643120c3d49a2b1085cd3c2b2189045d41d3115b912688),
(138, .endScan 0x170ac6b8170c893442e158d70661912688),
(137, .endScan 0x4d43b290a1855cc3b2291886819dd30a59912688),
(131, .endScan 0x2e1589ae0c9912688)]),
(266, .layer 0xa1048206b17612e059912688 0x43c892b21854dbc232909861e449590c2a6de119484c28793456210b9a785643120c3c9a2b1085cd3c2b2189061e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(161, .endScan 0x5d58388b1e9126880ba82f1163d224d1087a93456210b9a785643120c3d49a2b1085cd3c2b2189045d602f115e912688),
(145, .endScan 0x87a91256430a9b784652130c3d4892b21854dbc2329098751631b0749912688),
(140, .endScan 0x32190acd3c043cdd098312a6e1468c8d59912688),
(137, .endScan 0x170d1814eacc893442e163186359912688),
(134, .endScan 0x2b1761702e1912688),
(133, .endScan 0x2b17612e0c9912688),
(131, .endScan 0x2b17612e059912688)]),
(161, .layer 0x5d6039e22b912688 0x12f068ac421734f0ac862419783456210b9a785643120cbc1a2b1085cd3c2b2189065e0d158842e69e1590c4832f068ac421734f0ac86241 []),
(140, .layer 0x2e06899e14b912688 0x0 [(131, .endScan 0x2e06899e14b912688)]),
(138, .layer 0x2e060bae0cb912688 0x0 [(133, .endScan 0x2b070d7505c912688)]),
(137, .layer 0x281a33aeac1912688 0x112eca428615730ec8a4621 []),
(131, .layer 0x2e060af5c19912688 0x0 [])]),
(268, .layer 0x0 0x21d94850c2ae61d9148c430eca428615730ec8a46211e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842 [(259, .layer 0x610482068c758231a9712688 0x130eca428615730ec8a46219876521430ab987645231090f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(138, .endScan 0x32a190d4c3843dd4990832a68c75118d61712688),
(137, .endScan 0x4d43b290a1855cc3b22918870a758231a9712688)]),
(138, .layer 0x0 0x12f068ac421734f0ac86241 []),
(137, .layer 0x351711231a9712688 0x112eca428615730ec8a4621 []),
(131, .layer 0x28c758231a9712688 0x0 [])]),
(265, .layer 0x0 0x439a2b1085cd43ab218904f0ca42861572f0c8a4621786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca428615730ec8a4621 [(133, .layer 0x2e1a521c635312688 0x0 [])])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_560_ok : valid 3 ((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [560]) t_d578_560 = true := by
  simp only [t_d578_560, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_552_321_276 : Tree := .layer 0x610482060d75828cc98d2688 0x12cb0e428615712ec8a46039658721430ab897645230189658721430ab8976452301cb2c390a1855c4bb229180d0f268ac421734f0ac682418793456210b9a785634120c3cb2a19085d4bc32a190861e5950c842ea5e1950c8432cb0e428615712ec8a4603 [(161, .endScan 0x30d687703199126885c189b0a6b3224d10a3099e22d66449a202e785b818cc8934405cee12e059912688),
(140, .endScan 0x1a8946a3330c6934435128d466618d2688),
(138, .endScan 0x106ba8a3170c6934420d751466618d2688),
(137, .endScan 0x1b0ae8a1e84c8934430b9ca28789912688),
(131, .endScan 0x20d75828cc98d2688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_552_321_276_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [552]) ++ [321]) ++ [276]) t_d578_552_321_276 = true := by
  simp only [t_d578_552_321_276, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_552_321_274 : Tree := .layer 0xc10482070d64a28c598d2688 0x10f268ac421734f0ac682418793456210b9a785634120c3cb2a19085d4bc32a190861e5950c842ea5e1950c842ca843270e11572ec08264b [(161, .endScan 0xc30b5dc4466449a210f5268ac421734f0ac68241b840f606d66449a202e19db888cc8934430c2d72e219912688),
(148, .endScan 0xc8642b34f010f374280c4a7b85c1b1a986449a2035176a5870c8934428d730c6361912688),
(145, .endScan 0x32a109d4bc043d5ca083129d950c4aa5e021eea50418d4a05dac78874c8934430c2d71e229912688),
(140, .endScan 0x128d85a3170c69344251b0b462e18d2688),
(138, .endScan 0x1ae805a3330c6934435d00b462e18d2688),
(137, .endScan 0x1b0ac5a3384c8934435118d68cc9912688),
(134, .endScan 0x251a61462e98d2688),
(133, .endScan 0x30d64a28cc98d2688),
(131, .endScan 0x30d64a28c598d2688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_552_321_274_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [552]) ++ [321]) ++ [274]) t_d578_552_321_274 = true := by
  simp only [t_d578_552_321_274, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_552_321_268 : Tree := .layer 0x210482075120d691998d2688 0x8793456210b9a785634120c3c9a2b1085cd3c2b1a09061e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(161, .endScan 0xa311a8d4c6e449a210f5268ac421734f0ac68241a3419e22976449a21461ac1a92dc8934428d06ac6a59912688),
(148, .endScan 0x1a8835a4670c693441950c4a69e021eea4c81914728c28b9998c6934435106b48ce18d2688),
(146, .endScan 0xd4483518ba6349a2128d84a19d4c6934425186988ae98d2688),
(145, .endScan 0xd4483519d26349a21a89461ab84c6934435120d68cc98d2688),
(138, .endScan 0x128d8517170c69344251b0a2e6618d2688),
(137, .endScan 0x128da8a1998c69344251b09456718d2688),
(134, .endScan 0x35120d48ce98d2688),
(133, .endScan 0x35120d690f18d2688),
(131, .endScan 0x35120d691998d2688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_552_321_268_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [552]) ++ [321]) ++ [268]) t_d578_552_321_268 = true := by
  simp only [t_d578_552_321_268, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_552_321_266 : Tree := .layer 0xa1048206517612e0598d2688 0x86432f0ca130f742c6a085008793456210b9a785634120c3c9a2b1085cd3c2b1a09061e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(161, .endScan 0x2dc40c3531b91268843d49a2b1085cd3c2b1a09061ea4d158842e69e158d04836e0341a92dc893442dc40d06a5b912688),
(148, .endScan 0x250c869e194261ee858d410ba8826a0bd4c69344251b09702e98d2688),
(146, .endScan 0x289a5d4338c693441950c4a69e021eea4c41914b28c2622b3746934405134ba82f18d2688),
(145, .endScan 0xd44d050f526349a2028da5b9884c69344351341687898d2688),
(140, .endScan 0x4a190d3c3284c3dd0b1a821651b0a2e2e18d2688),
(137, .endScan 0x28d34a58b8c69344251a61452f18d2688),
(134, .endScan 0x251761702e18d2688),
(133, .endScan 0x2517612e0c98d2688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_552_321_266_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [552]) ++ [321]) ++ [266]) t_d578_552_321_266 = true := by
  simp only [t_d578_552_321_266, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_552_321_262 : Tree := .layer 0xa104820751641a91998d2688 0x8793456210b9a785634120c3c9a2b1085cd3c2b1a09061e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(161, .endScan 0x21ea4d158842e69e158d04830f5268ac421734f0ac6824187a93456210b9a785634120c3d49a2b1085cd3c2b1a09068d08d46a5b912688),
(148, .endScan 0xc8642b34f010f374240c8a7d44135199a6349a21a8d0521e32c6934435120d48ce98d2688),
(146, .endScan 0x6a2612919d31a4d10b4683615986349a21a89051993746934435160d48ce18d2688),
(145, .endScan 0xd44c2d0f426349a21a8b06a3384c69344351641a8cc98d2688),
(140, .endScan 0x32190acd3c043cdd09031aa75120d48ccd8d2688),
(138, .endScan 0x1a89a0a4666c693443513414878d8d2688),
(137, .endScan 0x351609a8cc98d2688),
(133, .endScan 0x35130b291998d2688),
(131, .endScan 0x351641a91998d2688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_552_321_262_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [552]) ++ [321]) ++ [262]) t_d578_552_321_262 = true := by
  simp only [t_d578_552_321_262, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_552_321_161 : Tree := .layer 0x2dc40ce0d4b912688 0x12f068ac421734f0ac682419783456210b9a785634120cbc1a2b1085cd3c2b1a09065e0d158842e69e158d04832f068ac421734f0ac68241 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_552_321_161_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [552]) ++ [321]) ++ [161]) t_d578_552_321_161 = true := by
  simp only [t_d578_552_321_161, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_552_321_148 : Tree := .layer 0x35060d6919c8d2688 0x0 [(138, .endScan 0x251b09702cd8d2688),
(137, .endScan 0x35104c68ccd8d2688),
(131, .endScan 0x35060d6919c8d2688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_552_321_148_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [552]) ++ [321]) ++ [148]) t_d578_552_321_148 = true := by
  simp only [t_d578_552_321_148, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_552_321_146 : Tree := .layer 0x35160c6919c8d2688 0x0 [(140, .endScan 0x25186988acd8d2688),
(137, .endScan 0x2d1a0c70acc8d2688),
(133, .endScan 0x3513086919d8d2688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_552_321_146_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [552]) ++ [321]) ++ [146]) t_d578_552_321_146 = true := by
  simp only [t_d578_552_321_146, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_552_321_145 : Tree := .layer 0x3510c1ad1998d2688 0x0 [(140, .endScan 0x35160c68ce18d2688),
(138, .endScan 0x35130a687a18d2688),
(134, .endScan 0x3510c1a8ce98d2688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_552_321_145_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [552]) ++ [321]) ++ [145]) t_d578_552_321_145 = true := by
  simp only [t_d578_552_321_145, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_552_321_140 : Tree := .layer 0x35120d691998d2688 0x0 [(131, .endScan 0x35120d691998d2688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_552_321_140_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [552]) ++ [321]) ++ [140]) t_d578_552_321_140 = true := by
  simp only [t_d578_552_321_140, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_552_321_138 : Tree := .layer 0x2517612e0598d2688 0x0 [(133, .endScan 0x351341691998d2688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_552_321_138_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [552]) ++ [321]) ++ [138]) t_d578_552_321_138 = true := by
  simp only [t_d578_552_321_138, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_552_321_137 : Tree := .layer 0x51a598eac18d2688 0x0 [(134, .endScan 0x51a43b56298d2688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_552_321_137_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [552]) ++ [321]) ++ [137]) t_d578_552_321_137 = true := by
  simp only [t_d578_552_321_137, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_552_321_134 : Tree := .layer 0x3510c1a919d8d2688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_552_321_134_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [552]) ++ [321]) ++ [134]) t_d578_552_321_134 = true := by
  simp only [t_d578_552_321_134, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_552_321_133 : Tree := .layer 0x3513406d2338d2688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_552_321_133_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [552]) ++ [321]) ++ [133]) t_d578_552_321_133 = true := by
  simp only [t_d578_552_321_133, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_552_321_131 : Tree := .layer 0x3510c1ad2338d2688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_552_321_131_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [552]) ++ [321]) ++ [131]) t_d578_552_321_131 = true := by
  simp only [t_d578_552_321_131, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_552_321 : Tree := .layer 0x0 0x3c1a2b1085cd3c2b1a0905e0d158842e69e158d0482f0ca86421752f0ca86421786543210ba978654321081e0d158842e6a1d58d0482cb0e864217512eca86403 [(276, t_d578_552_321_276), (274, t_d578_552_321_274), (268, t_d578_552_321_268), (266, t_d578_552_321_266), (262, t_d578_552_321_262), (161, t_d578_552_321_161), (148, t_d578_552_321_148), (146, t_d578_552_321_146), (145, t_d578_552_321_145), (140, t_d578_552_321_140), (138, t_d578_552_321_138), (137, t_d578_552_321_137), (134, t_d578_552_321_134), (133, t_d578_552_321_133), (131, t_d578_552_321_131)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_552_321_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [552]) ++ [321]) t_d578_552_321 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_d578_552_321_276_ok, t_d578_552_321_274_ok, t_d578_552_321_268_ok, t_d578_552_321_266_ok, t_d578_552_321_262_ok, t_d578_552_321_161_ok, t_d578_552_321_148_ok, t_d578_552_321_146_ok, t_d578_552_321_145_ok, t_d578_552_321_140_ok, t_d578_552_321_138_ok, t_d578_552_321_137_ok, t_d578_552_321_134_ok, t_d578_552_321_133_ok, t_d578_552_321_131_ok, Bool.and_self]

private def t_d578_552_276 : Tree := .layer 0x0 0xf0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba97865432108 [(266, .layer 0x0 0x12f068ac4217350eac6824125e0d158842e6a1d58d04832f068ac4217350eac6824121e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(146, .endScan 0xca8625530e10f75284260cb9a8185d19b0b49a20ca8643530e10f7528426ca1),
(145, .endScan 0x289b0c2b3642d26884d3c1a2b1085cd43ab1a09070968d466642d2688),
(134, .endScan 0x0),
(133, .endScan 0x26a28d06a5c2d2688)]),
(265, .layer 0x610482060b86b350cc2d2688 0x21e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(146, .endScan 0xd601aea0b90b49a2184b86159b216934435806ba86642d2688),
(145, .endScan 0x32a18954c3843dd4a1018b2f5820b833ac2d268832a190d4c3843dd4a101b28e0bb0b3066c2d2688),
(140, .endScan 0x32a18954bc043dd498120b2e0c2e97066c2d2688),
(138, .endScan 0x1350341a97616934426a0683566c2d2688),
(134, .endScan 0x20b86ba86642d2688),
(133, .endScan 0x20b86b3505c2d2688),
(131, .endScan 0x20b86b350cc2d2688)]),
(259, .layer 0x2104820459a61758432d2688 0x21e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(146, .endScan 0x32a190d4c3843dd4a108329e89b51a0a632d268832a18954c3843dd4a1081b2e89b51a03632d2688),
(145, .endScan 0xca8643530e10f7528402ca7879a3456210b9a785634120b2a18954c3843dd4a1009b2c59a61752232d2688),
(140, .endScan 0x35026b283a32d2688),
(138, .endScan 0x25d301a99596934420d751463232d2688),
(137, .endScan 0x106b469a885969344059a617580b2d2688),
(134, .endScan 0x20d68d352232d2688),
(133, .endScan 0x251869750632d2688)]),
(146, .layer 0x0 0x0 [(140, .endScan 0x0),
(137, .endScan 0x2e130b60ccc2d2688),
(133, .endScan 0x28d35160c5c2d2688)]),
(145, .layer 0x309689a8ccc2d2688 0x1e24d158842e69e158d0482 [(140, .endScan 0x3082cda90ec2d2688),
(134, .endScan 0x35120da866c2d2688)]),
(140, .layer 0x0 0x0 [(131, .endScan 0x35128d28ccc2d2688)]),
(138, .layer 0x0 0x12f068ac421734f0ac68241 []),
(137, .layer 0x34145d2c1992d2688 0x0 [(134, .endScan 0x4d751660e12d2688)]),
(134, .layer 0x0 0x0 []),
(133, .layer 0x309459ac18b2d2688 0x0 []),
(131, .layer 0x309459ac1992d2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_552_276_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [552]) ++ [276]) t_d578_552_276 = true := by
  simp only [t_d578_552_276, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_552_274 : Tree := .layer 0x0 0xf068ac421734f0ac682411e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba97865432108 [(268, .layer 0x0 0x12f068ac4217350eac6824125e0d158842e6a1d58d04832f068ac4217350eac6824143cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(145, .endScan 0x35c201717642d26884d3c1a2b1085cd43ab1a09070d651462e42d2688),
(134, .endScan 0x0),
(133, .endScan 0x251b0ba831c2d2688)]),
(265, .layer 0xc10482070b34a3505c2d2688 0x21e4d158842e69e158d048243cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(145, .endScan 0x32a18954c3843dd4a081932e61e8d158842e69e158d0483ac105c0bd616934430b34a302ec2d2688),
(140, .endScan 0x1341461a97616934426828c352ec2d2688),
(134, .endScan 0x251761a82e42d2688),
(133, .endScan 0x30b34a350cc2d2688),
(131, .endScan 0x30b34a3505c2d2688)]),
(261, .layer 0x610482045984d758432d2688 0x21e4d158842e69e158d048243cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(145, .endScan 0xca8643530e10f7528204ca7987a3456210b9a785634120c3cd1a2b1085cd3c2b1a09045984d752232d2688),
(140, .endScan 0x104d70c299596934420bb51853232d2688),
(137, .endScan 0x25c35d288596934405984d7580b2d2688),
(134, .endScan 0x4b86ba52232d2688),
(131, .endScan 0x25980d750632d2688)]),
(145, .layer 0x289ae828c5c2d2688 0x21e4d158842e69e158d0482f1268ac421734f0ac68241 [(134, .endScan 0x358309a82ec2d2688)]),
(140, .layer 0x0 0x12f068ac421734f0ac68241 []),
(137, .layer 0x34d40b2c0f12d2688 0x0 [(134, .endScan 0x34c2d1447a12d2688)]),
(134, .layer 0x0 0x0 []),
(133, .layer 0x30d2d82c1992d2688 0x0 []),
(131, .layer 0x30d2d82c18b2d2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_552_274_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [552]) ++ [274]) t_d578_552_274 = true := by
  simp only [t_d578_552_274, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_552_273 : Tree := .layer 0x0 0xf068ac421734f0ac68241783456210b9a785634120bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba97865432109e0d158842e6a1d58d0482f068ac4217350eac68241 [(262, .layer 0x210482060d4d1ae81c2d2688 0x21e4d158842e69e158d04830f268ac421734f0ac682418796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(137, .endScan 0x2614dc28ce42d2688),
(133, .endScan 0x4b86a74a1c2d2688),
(131, .endScan 0x20d4d1a6a1c2d2688)]),
(137, .layer 0x2614dc2519c2d2688 0x12f068ac421734f0ac68241 []),
(134, .layer 0x3612d12c1992d2688 0x0 []),
(133, .layer 0x5984b8eb032d2688 0x0 []),
(131, .layer 0x597680eb032d2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_552_273_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [552]) ++ [273]) t_d578_552_273 = true := by
  simp only [t_d578_552_273, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_552_262 : Tree := .layer 0x0 0x21cd158842e6a1d58d0482786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 [(133, .layer 0x36b04160a732d2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_552_262_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [552]) ++ [262]) t_d578_552_262 = true := by
  simp only [t_d578_552_262, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_552_261 : Tree := .layer 0x0 0xf0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 [(131, .layer 0x35c2422c14e6d2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_552_261_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [552]) ++ [261]) t_d578_552_261 = true := by
  simp only [t_d578_552_261, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_552 : Tree := .layer 0x0 0x1cd158842e6a1d58d048239a2b1085cd43ab1a0905cd158842e6a1d58d0482e68ac4217350eac682410e68ac4217350eac6824173456210b9a875634120b9a2b1085cd43ab1a0904cae864217512eca8642165743210ba8976543210b9a2b1085cd43ab1a0905cd158842e6a1d58d0482e68ac4217350eac68241 [(321, t_d578_552_321), (276, t_d578_552_276), (274, t_d578_552_274), (273, t_d578_552_273), (262, t_d578_552_262), (261, t_d578_552_261)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_552_ok : valid 3 ((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [552]) t_d578_552 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_d578_552_321_ok, t_d578_552_276_ok, t_d578_552_274_ok, t_d578_552_273_ok, t_d578_552_262_ok, t_d578_552_261_ok, Bool.and_self]

private def t_d578_545_321_268 : Tree := .layer 0xa1048206dc240f61498d2688 0x21e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(176, .endScan 0x42190bcd2b04bc5d028b21961d9486a4d029ee6149180c70eca43526814f730a48c261876543a9120b7a984356021c3b2a1d48905bd4c21ab09045b818c69614f2688),
(168, .endScan 0x210c85e695825e2e81458d0aca642934f010f572460ca83a341a8d4b86349a2028dab9a830c6934400bb59710638d26883b2a1c548905bc549a2b10868d06ac6a618d2688),
(162, .endScan 0x874321a956097ba85016243c3a190d4ab04bdd4280b1a161d0c86a55825eea140590ca34b06d4135c6934435021d69c238d2688),
(148, .endScan 0x146d03ba830c693441950c4a69e021eea4c819147a812e3a870c693442dc207b0a618d2688),
(146, .endScan 0xa2618dd418e349a2144c353a831c6934405c247b0a698d2688),
(145, .endScan 0x940dabd4426349a21281b59a864c6934425036ae6a098d2688),
(138, .endScan 0x170131ba831c693442dc241b0a598d2688),
(137, .endScan 0x144c31ba885c6934406a26b0ea0b8d2688),
(134, .endScan 0x2dc240f0a718d2688),
(133, .endScan 0xd64a76a0b8d2688),
(131, .endScan 0x694ea26a0b8d2688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_545_321_268_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [545]) ++ [321]) ++ [268]) t_d578_545_321_268 = true := by
  simp only [t_d578_545_321_268, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_545_321_176 : Tree := .layer 0x359802e8874ad2688 0x10c85e255825e2e814590caeca43306814f730a48c0637652198340a7b985246130bb2a1cc0905bd4c21ab010dd950e60482dea610d58482eca87302416f53086ac421 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_545_321_176_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [545]) ++ [321]) ++ [176]) t_d578_545_321_176 = true := by
  simp only [t_d578_545_321_176, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_545_321_168 : Tree := .layer 0x2dc40ce0d4c8d2688 0x10c85e255825e2e81458d0a0 [(148, .endScan 0x3b2a1d4c0905bd4c1a2b10845cee12e04c8d2688),
(146, .endScan 0x3b2a1d4c0905bd4c1a2b09070c2d72e20c8d2688),
(145, .endScan 0x3b2a1d4c0905bd4c1a2b010c5d05c5ea0c8d2688),
(134, .endScan 0x28d08d46a5c8d2688),
(133, .endScan 0x6b052f6a0c8d2688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_545_321_168_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [545]) ++ [321]) ++ [168]) t_d578_545_321_168 = true := by
  simp only [t_d578_545_321_168, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_545_321_162 : Tree := .layer 0x35026ac83748d2688 0xe864330ac12f750a02c487743219856097ba850163429d0c86615825eea140590ca [(148, .endScan 0x3b290d449a053dcc12a3098751a076e04c8d2688),
(140, .endScan 0x35021d69c1c8d2688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_545_321_162_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [545]) ++ [321]) ++ [162]) t_d578_545_321_162 = true := by
  simp only [t_d578_545_321_162, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_545_321_148 : Tree := .layer 0x2d83605e06c8d2688 0x0 [(138, .endScan 0x2d8360f034c8d2688),
(137, .endScan 0x5d8531ea0c8d2688),
(131, .endScan 0x28d8c0eea0c8d2688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_545_321_148_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [545]) ++ [321]) ++ [148]) t_d578_545_321_148 = true := by
  simp only [t_d578_545_321_148, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_545_321_146 : Tree := .layer 0x2dc231360698d2688 0x0 [(140, .endScan 0x2dc209b03598d2688),
(137, .endScan 0x5988b9ea0c8d2688),
(133, .endScan 0xdaca5ea0c8d2688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_545_321_146_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [545]) ++ [321]) ++ [146]) t_d578_545_321_146 = true := by
  simp only [t_d578_545_321_146, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_545_321_145 : Tree := .layer 0x3502394ed418d2688 0x0 [(140, .endScan 0x25036a66a198d2688),
(138, .endScan 0x25031d66a198d2688),
(134, .endScan 0x3502394ea318d2688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_545_321_145_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [545]) ++ [321]) ++ [145]) t_d578_545_321_145 = true := by
  simp only [t_d578_545_321_145, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_545_321_140 : Tree := .layer 0x2dc2407606b8d2688 0x0 [(131, .endScan 0x2894e0e6a0e8d2688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_545_321_140_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [545]) ++ [321]) ++ [140]) t_d578_545_321_140 = true := by
  simp only [t_d578_545_321_140, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_545_321_138 : Tree := .layer 0x2d826c1e0698d2688 0x0 [(133, .endScan 0x28946c66a0b8d2688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_545_321_138_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [545]) ++ [321]) ++ [138]) t_d578_545_321_138 = true := by
  simp only [t_d578_545_321_138, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_545_321_137 : Tree := .layer 0x2e00cd2bd418d2688 0x0 [(134, .endScan 0x2e00cd2ea198d2688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_545_321_137_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [545]) ++ [321]) ++ [137]) t_d578_545_321_137 = true := by
  simp only [t_d578_545_321_137, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_545_321_134 : Tree := .layer 0x2d826c0e06b8d2688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_545_321_134_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [545]) ++ [321]) ++ [134]) t_d578_545_321_134 = true := by
  simp only [t_d578_545_321_134, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_545_321_133 : Tree := .layer 0x28946d0bd418d2688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_545_321_133_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [545]) ++ [321]) ++ [133]) t_d578_545_321_133 = true := by
  simp only [t_d578_545_321_133, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_545_321_131 : Tree := .layer 0x2894ec1cd418d2688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_545_321_131_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [545]) ++ [321]) ++ [131]) t_d578_545_321_131 = true := by
  simp only [t_d578_545_321_131, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_545_321 : Tree := .layer 0x0 0x1e1950c842ea5e1950c842f0ca86421752f0ca8642143218765098ba76105243a190c3b284c5d3b0829a1486430eca13174ec20a865658721430ab8976452301a190c3b284c5d3b082a195961d0c842ea25d950c806cb0e864217512eca86403 [(268, t_d578_545_321_268), (176, t_d578_545_321_176), (168, t_d578_545_321_168), (162, t_d578_545_321_162), (148, t_d578_545_321_148), (146, t_d578_545_321_146), (145, t_d578_545_321_145), (140, t_d578_545_321_140), (138, t_d578_545_321_138), (137, t_d578_545_321_137), (134, t_d578_545_321_134), (133, t_d578_545_321_133), (131, t_d578_545_321_131)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_545_321_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [545]) ++ [321]) t_d578_545_321 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_d578_545_321_268_ok, t_d578_545_321_176_ok, t_d578_545_321_168_ok, t_d578_545_321_162_ok, t_d578_545_321_148_ok, t_d578_545_321_146_ok, t_d578_545_321_145_ok, t_d578_545_321_140_ok, t_d578_545_321_138_ok, t_d578_545_321_137_ok, t_d578_545_321_134_ok, t_d578_545_321_133_ok, t_d578_545_321_131_ok, Bool.and_self]

private def t_d578_545_304_259 : Tree := .layer 0xa105020751602f5c0a8e2688 0x4321978560987ba0516432843cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(168, .endScan 0x3060eb743547134406b01d710ea8e26884a190d3c2b04c3dd028b2195950c4a6a1c21eea51440d8b83166b8434c6934430b017ae06a8e2688),
(162, .endScan 0x864334f0ac130f740a2c84743219a78560987ba0516432d130cf580d31a4d1094321a78560987ba0516432b29a10d4c3843dd4aa08131e8988cf58298d2688),
(148, .endScan 0x1b519c544263a9a217602c80d674693442e8057b09498d2688),
(146, .endScan 0x2190cd2b3c044bdd00aa311d0c866959e0225ee805518cba8b83a0e85471344351660e838a8e2688),
(140, .endScan 0x351417ae10a8e2688),
(138, .endScan 0x1a8b01d702d471344351603ae05a8e2688),
(137, .endScan 0x1a8306746a547134405a30cceb0a8e2688),
(134, .endScan 0x351602ee0728e2688),
(133, .endScan 0x351602f5c0a8e2688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_545_304_259_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [545]) ++ [304]) ++ [259]) t_d578_545_304_259 = true := by
  simp only [t_d578_545_304_259, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_545_304_168 : Tree := .layer 0x34c017688758d2688 0x0 [(148, .endScan 0x3b2a1d4c0905bd4c1a2b1087062cd7084d8d2688),
(146, .endScan 0x3b2a1d4c0905bd4c1a2b09074c03b4438d8d2688),
(145, .endScan 0x3b2a1d4c0905bd4c1a2b010e0cc5c70b0d8d2688),
(134, .endScan 0x51818b195d8f2688),
(133, .endScan 0x20cc1d3508d8ea688),
(131, .endScan 0x30b017ae0558e2688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_545_304_168_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [545]) ++ [304]) ++ [168]) t_d578_545_304_168 = true := by
  simp only [t_d578_545_304_168, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_545_304_162 : Tree := .layer 0x28988cf580d8d2688 0xe864330ac12f750a02c487743219856097ba850163429d0c86615825eea140590ca [(148, .endScan 0x3b290d449a053dcc12a309866143da884d8d2688),
(140, .endScan 0x289867ac04d8d2688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_545_304_162_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [545]) ++ [304]) ++ [162]) t_d578_545_304_162 = true := by
  simp only [t_d578_545_304_162, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_545_304_148 : Tree := .layer 0x2e8057b09498d2688 0x0 [(138, .endScan 0x2ec05901b998d2688),
(137, .endScan 0x6d467150618ea688),
(131, .endScan 0x2e8057b03618d2688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_545_304_148_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [545]) ++ [304]) ++ [148]) t_d578_545_304_148 = true := by
  simp only [t_d578_545_304_148, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_545_304_146 : Tree := .layer 0x2e15d1b08518e2688 0x0 [(140, .endScan 0x2e168d842998e2688),
(137, .endScan 0x2e15d1b02a18e2688),
(133, .endScan 0x281768f03618d2688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_545_304_146_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [545]) ++ [304]) ++ [146]) t_d578_545_304_146 = true := by
  simp only [t_d578_545_304_146, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_545_304_145 : Tree := .layer 0x695d076a218d2688 0x0 [(140, .endScan 0x6d6832c1998d2688),
(138, .endScan 0x694d1b51198d2688),
(134, .endScan 0x695d0751318d2688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_545_304_145_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [545]) ++ [304]) ++ [145]) t_d578_545_304_145 = true := by
  simp only [t_d578_545_304_145, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_545_304_140 : Tree := .layer 0x25181768d118f2688 0x0 [(131, .endScan 0x25181768d118f2688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_545_304_140_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [545]) ++ [304]) ++ [140]) t_d578_545_304_140 = true := by
  simp only [t_d578_545_304_140, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_545_304_138 : Tree := .layer 0x25b80310c6b8f2688 0x0 [(133, .endScan 0x25b80310d4b8f2688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_545_304_138_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [545]) ++ [304]) ++ [138]) t_d578_545_304_138 = true := by
  simp only [t_d578_545_304_138, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_545_304_137 : Tree := .layer 0x5b98b8e1118e2688 0x0 [(134, .endScan 0x5a70d309598d2688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_545_304_137_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [545]) ++ [304]) ++ [137]) t_d578_545_304_137 = true := by
  simp only [t_d578_545_304_137, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_545_304_134 : Tree := .layer 0x359803103738ea688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_545_304_134_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [545]) ++ [304]) ++ [134]) t_d578_545_304_134 = true := by
  simp only [t_d578_545_304_134, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_545_304_133 : Tree := .layer 0x359802ed1318d2688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_545_304_133_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [545]) ++ [304]) ++ [133]) t_d578_545_304_133 = true := by
  simp only [t_d578_545_304_133, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_545_304_131 : Tree := .layer 0x359802ed10e8d2688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_545_304_131_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [545]) ++ [304]) ++ [131]) t_d578_545_304_131 = true := by
  simp only [t_d578_545_304_131, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_545_304 : Tree := .layer 0x0 0xf0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19084ca430e6815172ea48c063652187340a8b975246130b2a1c38905c54ba1ab010d950e1c482e2a5d0d58482ca870e2417152e86ac421 [(259, t_d578_545_304_259), (168, t_d578_545_304_168), (162, t_d578_545_304_162), (148, t_d578_545_304_148), (146, t_d578_545_304_146), (145, t_d578_545_304_145), (140, t_d578_545_304_140), (138, t_d578_545_304_138), (137, t_d578_545_304_137), (134, t_d578_545_304_134), (133, t_d578_545_304_133), (131, t_d578_545_304_131)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_545_304_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [545]) ++ [304]) t_d578_545_304 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_d578_545_304_259_ok, t_d578_545_304_168_ok, t_d578_545_304_162_ok, t_d578_545_304_148_ok, t_d578_545_304_146_ok, t_d578_545_304_145_ok, t_d578_545_304_140_ok, t_d578_545_304_138_ok, t_d578_545_304_137_ok, t_d578_545_304_134_ok, t_d578_545_304_133_ok, t_d578_545_304_131_ok, Bool.and_self]

private def t_d578_545_296_276 : Tree := .layer 0xa1048206e1447ae1098d2688 0xca8730e24170f5268ac42110f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c842ca8730e2417152e68ac421 [(162, .endScan 0x1588669e0d02a1ee49518c070e864352ac12f750a02c68596543a87120b87a93456210c3a190d4ab04bdd4280b21940d667718298d2688),
(146, .endScan 0x1467a8831b0c6934400bb57ac0618d26884b2a1d438905c3d49a2b10868bb31858618d2688),
(145, .endScan 0x144d83d41b0c6934430d689702e18d26884b2a1d438905c3d49a2b10870d6872e0618d2688),
(138, .endScan 0x186b60a318cc693442e144d708598d2688),
(137, .endScan 0x146a2698564c6934428d44ce61498d2688),
(134, .endScan 0x2e1447708718d2688),
(133, .endScan 0x30d6c628c618d2688),
(131, .endScan 0x2e1447ae1098d2688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_545_296_276_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [545]) ++ [296]) ++ [276]) t_d578_545_296_276 = true := by
  simp only [t_d578_545_296_276, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_545_296_274 : Tree := .layer 0x610482068998d70a618d2688 0x1950e61c482e1ea4d15848210f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c842ca8730e2417152e68ac241 [(162, .endScan 0x10e864352ac12f750a02c487874321a956097ba85016342b2a1cd0943845bd49aa0b1061d0c86a55825eea140590ca350f4d4894c6934406b03d352298d2688),
(148, .endScan 0x146b98831b0c6934430b857a88618d26884b2a1d438905c3d49a2b09068d731463218d2688),
(145, .endScan 0x34a35a7070c6934425950ea1c482e1ea4d158483461acb8870c6934430c2d72e2218d2688),
(140, .endScan 0x1469a8a318cc6934428986b853198d2688),
(137, .endScan 0x16cc06c2c64c693442d980cf0b098d2688),
(134, .endScan 0x28998d853298d2688),
(133, .endScan 0x28998d70b098d2688),
(131, .endScan 0x30d2d628c618d2688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_545_296_274_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [545]) ++ [296]) ++ [274]) t_d578_545_296_274 = true := by
  simp only [t_d578_545_296_274, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_545_296_273 : Tree := .layer 0x61048207515898c1a98d2688 0x32a1cc38905c3d49a2b010c10f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c842ca8730e2417152e68ac043 [(162, .endScan 0x21d0c86a55825eea1405890f2ca8750e24170f5268ac04302e99eb01a6349a202e1999a894c6934400b9cc758298d2688),
(148, .endScan 0x146b83330b0c6934425950ea1c482e1ea4d15808785d43d4430c6934430ba86751218d2688),
(146, .endScan 0x5183d4cc2c31a4d1096543a87120b87a93456021b2a1cd438905c3d49a2b010f0a356758218d2688),
(140, .endScan 0x184b467a884c6934435144ce0d498d2688),
(138, .endScan 0x1851ac7a884c6934435158860d718d2688),
(134, .endScan 0x351589a0d498d2688),
(133, .endScan 0x30a358cea218d2688),
(131, .endScan 0x309750cea218d2688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_545_296_273_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [545]) ++ [296]) ++ [273]) t_d578_545_296_273 = true := by
  simp only [t_d578_545_296_273, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_545_296_262 : Tree := .layer 0x81048206e9803443738d2688 0x8796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(162, .endScan 0x43a190d4ab04bdd4280b121e1d0c86a55825eea14058d0aca8643530e10f752a624c81874321a956097ba85016432bb290c4d1a053c5c92a30984519cda98298d2688),
(148, .endScan 0x51a89a622971a4d10c2ba36a2186349a2170a25c21674693442e14477084e8d2688),
(146, .endScan 0x174c0510ea5c6934430a357ac0618d268832990a4d3c043d5c909aa306e980a21b8b8d2688),
(145, .endScan 0xb4662612e26349a2168c26c2564c693442d1989b09498d2688),
(140, .endScan 0x32990a54bc043d5c909a83268d01d7112b8d2688),
(138, .endScan 0x16cc01c0cb9c693442e980221bab8d2688),
(137, .endScan 0x2d9803b0b0b8d2688),
(133, .endScan 0x2e9803443ab8d2688),
(131, .endScan 0x2e9803443738d2688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_545_296_262_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [545]) ++ [296]) ++ [262]) t_d578_545_296_262 = true := by
  simp only [t_d578_545_296_262, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_545_296_261 : Tree := .layer 0x61048206dc183a4c298d2688 0x8796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(162, .endScan 0x21d0c86a55825eea14058d0aca6825350e10f7526a4028d874321a956097ba85016432b290bc4d1a053c5c92a3081c0b99d34a298d2688),
(148, .endScan 0x170b81730b0c69344150c85a69e021e6e808d5187a8746d4430c69344350c1d751218d2688),
(146, .endScan 0xa28d9c98526349a216e03498564c69344051767261498d2688),
(145, .endScan 0x4bae3a870c6934430a353350e18d268832990a4d3c043d5c901aa30f0a352e6a218d2688),
(140, .endScan 0x32990a54bc043d5c901a8b245d742261598d2688),
(138, .endScan 0x2dc183261718d2688),
(137, .endScan 0x2a190b54bc043cdd011a8b240d5d3a4c298d2688),
(134, .endScan 0x2dc183a61618d2688),
(131, .endScan 0x3511d076a218d2688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_545_296_261_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [545]) ++ [296]) ++ [261]) t_d578_545_296_261 = true := by
  simp only [t_d578_545_296_261, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_545_296_259 : Tree := .layer 0x810482045d0eac4c298d2688 0x2190cbc2b04c3dd028b1a1408796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(162, .endScan 0x864334f0ac130f740a2c64994321a78560987ba0516342b29a10d4c3843dd4a98813250c8669e158261ee81458d0a30b1eb8434c693440518ccf51298d2688),
(148, .endScan 0x250c869e158261ee81458d0b68d8498564c693442d1b07261498d2688),
(146, .endScan 0x16e046730b0c69344250c869e158261ee81458d0a28d9dd4430c69344350707751218d2688),
(145, .endScan 0x184a68da870c6934410c86a559e0225ee8054d90b84b43da830c693443094d0f6a218d2688),
(140, .endScan 0x5d356261498d2688),
(138, .endScan 0x2190cd2b3c044bdd00a9b1245d0ea261598d2688),
(134, .endScan 0x2d0760e61618d2688),
(133, .endScan 0x350708eea218d2688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_545_296_259_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [545]) ++ [296]) ++ [259]) t_d578_545_296_259 = true := by
  simp only [t_d578_545_296_259, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_545_296_162 : Tree := .layer 0x6b017a6a458d2688 0xe864330ac12f750a02c487743219856097ba850163429d0c86615825eea140590ca [(148, .endScan 0x3b290d449a053dcc12a309840d6677180d8d2688),
(140, .endScan 0x6b33128c4d8d2688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_545_296_162_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [545]) ++ [296]) ++ [162]) t_d578_545_296_162 = true := by
  simp only [t_d578_545_296_162, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_545_296_148 : Tree := .layer 0x2e1447ae1098d2688 0x0 [(138, .endScan 0x2e144d708598d2688),
(137, .endScan 0x30ae8c7510c8d2688),
(131, .endScan 0x28d44ce62298d2688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_545_296_148_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [545]) ++ [296]) ++ [148]) t_d578_545_296_148 = true := by
  simp only [t_d578_545_296_148, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_545_296_146 : Tree := .layer 0x28998d70a618d2688 0x0 [(140, .endScan 0x2e805d703198d2688),
(137, .endScan 0x30a3567580c8d2688),
(133, .endScan 0x2d980cf03298d2688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_545_296_146_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [545]) ++ [296]) ++ [146]) t_d578_545_296_146 = true := by
  simp only [t_d578_545_296_146, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_545_296_145 : Tree := .layer 0x2d19898e1298d2688 0x0 [(140, .endScan 0x2d184c709598d2688),
(138, .endScan 0x2d1988709718d2688),
(134, .endScan 0x2d1889b09598d2688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_545_296_145_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [545]) ++ [296]) ++ [145]) t_d578_545_296_145 = true := by
  simp only [t_d578_545_296_145, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_545_296_140 : Tree := .layer 0x28981d70a638d2688 0x0 [(131, .endScan 0x28981d70a638d2688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_545_296_140_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [545]) ++ [296]) ++ [140]) t_d578_545_296_140 = true := by
  simp only [t_d578_545_296_140, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_545_296_138 : Tree := .layer 0x2eb00386a638d2688 0x0 [(133, .endScan 0x2e8283ae10b8d2688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_545_296_138_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [545]) ++ [296]) ++ [138]) t_d578_545_296_138 = true := by
  simp only [t_d578_545_296_138, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_545_296_137 : Tree := .layer 0x2d98039e1618d2688 0x0 [(134, .endScan 0x28870d70b198d2688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_545_296_137_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [545]) ++ [296]) ++ [137]) t_d578_545_296_137 = true := by
  simp only [t_d578_545_296_137, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_545_296_134 : Tree := .layer 0x289983b0a658d2688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_545_296_134_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [545]) ++ [296]) ++ [134]) t_d578_545_296_134 = true := by
  simp only [t_d578_545_296_134, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_545_296_133 : Tree := .layer 0x289983ae1618d2688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_545_296_133_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [545]) ++ [296]) ++ [133]) t_d578_545_296_133 = true := by
  simp only [t_d578_545_296_133, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_545_296_131 : Tree := .layer 0x289983ae14c8d2688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_545_296_131_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [545]) ++ [296]) ++ [131]) t_d578_545_296_131 = true := by
  simp only [t_d578_545_296_131, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_545_296 : Tree := .layer 0x0 0x1e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a190840 [(276, t_d578_545_296_276), (274, t_d578_545_296_274), (273, t_d578_545_296_273), (262, t_d578_545_296_262), (261, t_d578_545_296_261), (259, t_d578_545_296_259), (162, t_d578_545_296_162), (148, t_d578_545_296_148), (146, t_d578_545_296_146), (145, t_d578_545_296_145), (140, t_d578_545_296_140), (138, t_d578_545_296_138), (137, t_d578_545_296_137), (134, t_d578_545_296_134), (133, t_d578_545_296_133), (131, t_d578_545_296_131)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_545_296_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [545]) ++ [296]) t_d578_545_296 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_d578_545_296_276_ok, t_d578_545_296_274_ok, t_d578_545_296_273_ok, t_d578_545_296_262_ok, t_d578_545_296_261_ok, t_d578_545_296_259_ok, t_d578_545_296_162_ok, t_d578_545_296_148_ok, t_d578_545_296_146_ok, t_d578_545_296_145_ok, t_d578_545_296_140_ok, t_d578_545_296_138_ok, t_d578_545_296_137_ok, t_d578_545_296_134_ok, t_d578_545_296_133_ok, t_d578_545_296_131_ok, Bool.and_self]

private def t_d578_545_290 : Tree := .layer 0x0 0x1e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c84286430eac13174ea02c48743218756098ba7501634290c861d58262e9d40590ca [(276, .layer 0xa1048206dc207b41498d2688 0x6521978340a87b92546130821e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c842ca432f06815172e4a8c261 [(146, .endScan 0x3290cd1a3c0453dc9228b01c5d03da50698d26883290cd1a3c0453dc9228b1845d03da1a298d2688),
(145, .endScan 0x12ca434f068150f724a8c261c2e82dc0b86349a2025d85b8170c6934404b9e16e0618d2688),
(140, .endScan 0x16602ed052cc693442cc05da0a598d2688),
(138, .endScan 0x1a0d68a318cc6934428da0b611998d2688),
(137, .endScan 0x4b290d3c1a0543dc92a309868d607b41498d2688),
(133, .endScan 0x34a1d1a8c618d2688),
(131, .endScan 0x2dc207b41498d2688)]),
(268, .layer 0xa1048206c170cf4a098d2688 0x10f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(148, .endScan 0x6babd6030c693442e105d7030b8d268832a1894d3c043dd4990aa306e105d7404b8d2688),
(146, .endScan 0xd05176a442e349a2185835d4885c693443402dd6620b8d2688),
(145, .endScan 0xb44c3682b26349a2168983d05c4c693442d130cf41498d2688),
(138, .endScan 0x160c451a999c693442c1707a50718d2688),
(137, .endScan 0x32990a4d3c043d5c918a8326c170cf40698d2688),
(134, .endScan 0x2c170da50598d2688),
(133, .endScan 0x2c188d46a638d2688),
(131, .endScan 0x2cc08bb414b8d2688)]),
(148, .layer 0x2e1287ae8098d2688 0x0 [(138, .endScan 0x2e128d740598d2688),
(137, .endScan 0x2e1287ae0618d2688),
(131, .endScan 0xd4eaf580c8d2688)]),
(146, .layer 0x30b8476cc418d2688 0x0 [(140, .endScan 0x30b83b662218d2688),
(137, .endScan 0x30b067752218d2688),
(133, .endScan 0x34146af52218d2688)]),
(145, .layer 0x2d13318e8298d2688 0x0 [(140, .endScan 0x2d130c741598d2688),
(138, .endScan 0x2d1330741718d2688),
(134, .endScan 0x2d1311b41598d2688)]),
(140, .layer 0x2c170cf4a098d2688 0x0 [(131, .endScan 0x2cc08bb414b8d2688)]),
(138, .layer 0x2c1710f4a0e8d2688 0x0 [(133, .endScan 0x2c18b146a668d2688)]),
(137, .layer 0x2c17119e80d8d2688 0x0 [(134, .endScan 0x2c1711b405d8d2688)]),
(134, .layer 0x2c1711b4a0b8d2688 0x0 []),
(133, .layer 0x2c18b1a8d4c8d2688 0x0 []),
(131, .layer 0x2dc0c0f68298d2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_545_290_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [545]) ++ [290]) t_d578_545_290 = true := by
  simp only [t_d578_545_290, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_545_276_266 : Tree := .layer 0xc10482070ba416cc0b2d2688 0x21e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(146, .endScan 0x32a18954c3843dd4a109832c5836bac0632d268832a190d4c3843dd4a109b286cd80b419a32d2688),
(145, .endScan 0x6512349a87087ab92413056b2891a4d43843d5c921882b70b18bae0642d2688),
(140, .endScan 0x32a18954bc043dd49892032e8da0b350632d2688),
(137, .endScan 0x2c1b5d28859693440583697580b2d2688),
(134, .endScan 0x289ae1311632d2688),
(133, .endScan 0x3402d9a8c632d2688),
(131, .endScan 0x20d2d1b580b2d2688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_545_276_266_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [545]) ++ [276]) ++ [266]) t_d578_545_276_266 = true := by
  simp only [t_d578_545_276_266, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_545_276_265 : Tree := .layer 0xc10482070b340eea0c2d2688 0x21e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(146, .endScan 0x6512349a87087ab92403156b2891a4d43843d5c92180ab70b307750642d2688),
(145, .endScan 0x32a18954c3843dd4a1018b2e0d2d1b02ec2d268832a190d4c3843dd4a101b28f0b340ee06c2d2688),
(140, .endScan 0x32a18954bc043dd498120b2c5d2617505c2d2688),
(138, .endScan 0x16e804d81ae16934430b3417505c2d2688),
(134, .endScan 0x30b340f506c2d2688),
(133, .endScan 0x25c1dc2606c2d2688),
(131, .endScan 0x30b340eea0c2d2688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_545_276_265_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [545]) ++ [276]) ++ [265]) t_d578_545_276_265 = true := by
  simp only [t_d578_545_276_265, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_545_276_259 : Tree := .layer 0x21048207092d19ea442d2688 0x21e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(146, .endScan 0x32a190d4c3843dd4a108329f5900cf0a6c2d268832a18954c3843dd4a1081b2f5900cf036c2d2688),
(145, .endScan 0x32a190d4c3843dd4a100b29e51361710ec2d268832a18954c3843dd4a1009b2f092d19e22c2d2688),
(140, .endScan 0x30928cf522c2d2688),
(138, .endScan 0x1289b5181ae16934420d651b521c2d2688),
(137, .endScan 0x120bb0ba8661693443092d19ea0c2d2688),
(134, .endScan 0x2417617521c2d2688),
(133, .endScan 0x35900b9e06c2d2688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_545_276_259_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [545]) ++ [276]) ++ [259]) t_d578_545_276_259 = true := by
  simp only [t_d578_545_276_259, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_545_276_146 : Tree := .layer 0x2dd007b094c2d2688 0x0 [(140, .endScan 0x28d05d84a5c2d2688),
(137, .endScan 0x3402dcf580c2d2688),
(133, .endScan 0x28d18bb086c2d2688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_545_276_146_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [545]) ++ [276]) ++ [146]) t_d578_545_276_146 = true := by
  simp only [t_d578_545_276_146, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_545_276_145 : Tree := .layer 0x30b18b35c0c2d2688 0x0 [(140, .endScan 0x30b059ae05c2d2688),
(138, .endScan 0x30ba416e05c2d2688),
(134, .endScan 0x3612d12919c2d2688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_545_276_145_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [545]) ++ [276]) ++ [145]) t_d578_545_276_145 = true := by
  simp only [t_d578_545_276_145, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_545_276_140 : Tree := .layer 0x30b059acc0b2d2688 0x0 [(131, .endScan 0x5d2617580b2d2688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_545_276_140_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [545]) ++ [276]) ++ [140]) t_d578_545_276_140 = true := by
  simp only [t_d578_545_276_140, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_545_276_138 : Tree := .layer 0x30b18bacc0c2d2688 0x0 [(133, .endScan 0x34b80968c632d2688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_545_276_138_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [545]) ++ [276]) ++ [138]) t_d578_545_276_138 = true := by
  simp only [t_d578_545_276_138, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_545_276_137 : Tree := .layer 0x3402d99eb012d2688 0x0 [(134, .endScan 0x9769758192d2688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_545_276_137_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [545]) ++ [276]) ++ [137]) t_d578_545_276_137 = true := by
  simp only [t_d578_545_276_137, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_545_276_134 : Tree := .layer 0x3612d12c2332d2688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_545_276_134_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [545]) ++ [276]) ++ [134]) t_d578_545_276_134 = true := by
  simp only [t_d578_545_276_134, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_545_276_133 : Tree := .layer 0x34a1ca3518c2d2688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_545_276_133_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [545]) ++ [276]) ++ [133]) t_d578_545_276_133 = true := by
  simp only [t_d578_545_276_133, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_545_276_131 : Tree := .layer 0x30b340eeb012d2688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_545_276_131_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [545]) ++ [276]) ++ [131]) t_d578_545_276_131 = true := by
  simp only [t_d578_545_276_131, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_545_276 : Tree := .layer 0x0 0xf0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba97865432108 [(266, t_d578_545_276_266), (265, t_d578_545_276_265), (259, t_d578_545_276_259), (146, t_d578_545_276_146), (145, t_d578_545_276_145), (140, t_d578_545_276_140), (138, t_d578_545_276_138), (137, t_d578_545_276_137), (134, t_d578_545_276_134), (133, t_d578_545_276_133), (131, t_d578_545_276_131)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_545_276_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [545]) ++ [276]) t_d578_545_276 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_d578_545_276_266_ok, t_d578_545_276_265_ok, t_d578_545_276_259_ok, t_d578_545_276_146_ok, t_d578_545_276_145_ok, t_d578_545_276_140_ok, t_d578_545_276_138_ok, t_d578_545_276_137_ok, t_d578_545_276_134_ok, t_d578_545_276_133_ok, t_d578_545_276_131_ok, Bool.and_self]

private def t_d578_545_274 : Tree := .layer 0x0 0x1e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba97865432108 [(268, .layer 0x610482040b3696cc432d2688 0x43cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(145, .endScan 0xd80b2d38390b49a2185c25b887216934400b3696e2232d2688),
(138, .endScan 0x32a18954bc043dd4990a032e5036ba98232d2688),
(137, .endScan 0x1601b5d28859693442503697580b2d2688),
(134, .endScan 0x2c036ba1a232d2688),
(133, .endScan 0xd64bb580b2d2688),
(131, .endScan 0x20bae628c642d2688)]),
(265, .layer 0xc10482070b068eea442d2688 0x43cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(145, .endScan 0x32a18954c3843dd4a081932d950c86a61c21eea5040d94a06b25d887616934430b068ee22c2d2688),
(140, .endScan 0x21892b3c4d03c4dd009922b70b04d7521c2d2688),
(138, .endScan 0x32a18954bc043dd4980a132e0d05bb521c2d2688),
(134, .endScan 0x30b068f522c2d2688),
(133, .endScan 0x30b068eea0c2d2688),
(131, .endScan 0x28d358c606c2d2688)]),
(261, .layer 0xa10482060b46d1ea442d2688 0x43cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(145, .endScan 0x32a190d4c3843dd4a081329d950c4aa61c21eea50408d97281b4b887616934420b46d1e22c2d2688),
(140, .endScan 0x105bb4181ae16934420d459b521c2d2688),
(138, .endScan 0x20b46cf52242d2688),
(137, .endScan 0x105a369a86616934420b46d1ea0c2d2688),
(134, .endScan 0x20b46d3521c2d2688),
(131, .endScan 0x34a2e81e06c2d2688)]),
(145, .layer 0xb33d2dc442d2688 0x0 [(140, .endScan 0xb3696e21c2d2688),
(138, .endScan 0x30b8496e21c2d2688),
(134, .endScan 0x36105b29c1c2d2688)]),
(140, .layer 0xb3696cc432d2688 0x0 [(131, .endScan 0x24a36168c632d2688)]),
(138, .layer 0x30b8496cc432d2688 0x0 [(133, .endScan 0x20d05bb580b2d2688)]),
(137, .layer 0x20b46d1eb012d2688 0x0 [(134, .endScan 0x20b46d358192d2688)]),
(134, .layer 0x36105b2c3832d2688 0x0 []),
(133, .layer 0x30b068eeb012d2688 0x0 []),
(131, .layer 0x20baccc518c2d2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_545_274_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [545]) ++ [274]) t_d578_545_274 = true := by
  simp only [t_d578_545_274, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_545_273 : Tree := .layer 0x0 0x3c32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba97865432108 [(268, .layer 0x61048206c03686eb032d2688 0x8796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(138, .endScan 0x1601b4ba8859693442c03697580b2d2688),
(137, .endScan 0x32a18954bc043dd499020b2e5036a66a232d2688),
(134, .endScan 0x20d45d3580b2d2688),
(133, .endScan 0x2c03686ea232d2688),
(131, .endScan 0x2893606ea232d2688)]),
(266, .layer 0x21048206c031d2eb032d2688 0x8796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(140, .endScan 0x218932bc4d03c4dd0819232ec03697580b2d2688),
(137, .endScan 0x32a18954bc043dd49882132e5031d66a232d2688),
(134, .endScan 0x4d70b3580b2d2688),
(133, .endScan 0x2c031d2ea232d2688),
(131, .endScan 0x28931c2ea232d2688)]),
(262, .layer 0xc1048207402eb0eb032d2688 0x8796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(140, .endScan 0x26b2e1a88596934420d45d3580b2d2688),
(138, .endScan 0x26b859a88596934404d70b3580b2d2688),
(137, .endScan 0x3502694ea232d2688),
(133, .endScan 0x3402eb0ea232d2688),
(131, .endScan 0x3092ea0ea232d2688)]),
(140, .layer 0x3402d99eb012d2688 0x0 [(131, .endScan 0x3092d19ea212d2688)]),
(138, .layer 0x3402eb1eb012d2688 0x0 [(133, .endScan 0x3402eb1ea212d2688)]),
(137, .layer 0x35026959d442d2688 0x0 [(134, .endScan 0x3502695ea0c2d2688)]),
(134, .layer 0x3402eb1eb012d2688 0x0 []),
(133, .layer 0x3402eb19d442d2688 0x0 []),
(131, .layer 0x3092ea19d442d2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_545_273_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [545]) ++ [273]) t_d578_545_273 = true := by
  simp only [t_d578_545_273, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_545_268 : Tree := .layer 0x0 0x1e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842 [(259, .layer 0x610482045d0cc2eb016d2688 0x10f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(138, .endScan 0x32a190d4c3843dd4990832a66a08ba61616d2688),
(137, .endScan 0x32a190d4c3843dd49900b2a45d0cc2ea216d2688),
(134, .endScan 0x694ea26a216d2688),
(133, .endScan 0x25c08d2ea216d2688)]),
(138, .layer 0x2dd0098694b2d2688 0x0 [(133, .endScan 0xd2d3b4a0c6d2688)]),
(137, .layer 0x583598eb016d2688 0x0 [(134, .endScan 0x2c036374a216d2688)]),
(134, .layer 0x5d358019732d2688 0x0 []),
(133, .layer 0xb3686eb016d2688 0x0 []),
(131, .layer 0x30b0c1aeb016d2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_545_268_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [545]) ++ [268]) t_d578_545_268 = true := by
  simp only [t_d578_545_268, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_545_266 : Tree := .layer 0x0 0x3c32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842 [(261, .layer 0x810482060d05a76b016d2688 0x21e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(137, .endScan 0x32a190d4c3843dd4988132a60d05a76a216d2688),
(134, .endScan 0x20d85a6e8216d2688),
(131, .endScan 0x4c25a76a216d2688)]),
(137, .layer 0x4c35b0eb016d2688 0x0 [(134, .endScan 0x580ed74a216d2688)]),
(134, .layer 0x2512ec0686b2d2688 0x0 []),
(133, .layer 0x30b0686eb016d2688 0x0 []),
(131, .layer 0x25131c2eb016d2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_545_266_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [545]) ++ [266]) t_d578_545_266 = true := by
  simp only [t_d578_545_266, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_545_265 : Tree := .layer 0x0 0x786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842 [(262, .layer 0x810482064035a76b032d2688 0x43cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(133, .endScan 0x24035a76a232d2688),
(131, .endScan 0x3090da36a232d2688)]),
(134, .layer 0x3400db36b032d2688 0x0 []),
(133, .layer 0x3400db33d442d2688 0x0 []),
(131, .layer 0x3090da33d442d2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_545_265_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [545]) ++ [265]) t_d578_545_265 = true := by
  simp only [t_d578_545_265, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_545_262 : Tree := .layer 0x0 0x786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 [(133, .layer 0xd35b0eb016d2688 0x0 []),
(131, .layer 0x25131a36b016d2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_545_262_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [545]) ++ [262]) t_d578_545_262 = true := by
  simp only [t_d578_545_262, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_545_261 : Tree := .layer 0x0 0xf0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 [(131, .layer 0x34a2605dd442d2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_545_261_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [545]) ++ [261]) t_d578_545_261 = true := by
  simp only [t_d578_545_261, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_545_259 : Tree := .layer 0x0 0x1e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_545_259_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [545]) ++ [259]) t_d578_545_259 = true := by
  simp only [t_d578_545_259, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_545 : Tree := .layer 0x0 0x65743210ba8976543210b2ba19085d44bb2a190850c9c59426ea1d8540c92cea428615730ec8a4621 [(321, t_d578_545_321), (304, t_d578_545_304), (296, t_d578_545_296), (290, t_d578_545_290), (276, t_d578_545_276), (274, t_d578_545_274), (273, t_d578_545_273), (268, t_d578_545_268), (266, t_d578_545_266), (265, t_d578_545_265), (262, t_d578_545_262), (261, t_d578_545_261), (259, t_d578_545_259)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_545_ok : valid 3 ((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [545]) t_d578_545 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_d578_545_321_ok, t_d578_545_304_ok, t_d578_545_296_ok, t_d578_545_290_ok, t_d578_545_276_ok, t_d578_545_274_ok, t_d578_545_273_ok, t_d578_545_268_ok, t_d578_545_266_ok, t_d578_545_265_ok, t_d578_545_262_ok, t_d578_545_261_ok, t_d578_545_259_ok, Bool.and_self]

private def t_d578_524_321 : Tree := .layer 0x0 0x876521430ab9876452310c3b290a1855cc3b2291884876521430ab9876452310c3b290a1855cc3b22918861d94850c2ae61d9148c420f0ca86421752f0ca86421786543210ba9786543210c3b290a1855cc3b2291884cb0e864217512eca86403658743210ba8976543201b2c3a19085d44bb2a1900d961d0c842ea25d950c806cb0e864217512eca86403 [(266, .layer 0x61048206dc2419e0698d2688 0x86432f0ca130f742c640a92190cbc3284c3dd0b1902a4021e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(176, .endScan 0x250c869e194261ee858c81530eca43526814f730a48c063876521a9340a7b985246130c3b2a1d48905bd4c21ab010ee1468c8d618d2688),
(168, .endScan 0x94321a78650987ba1632054ea289a8ccc31a4d1094321a78650987ba16320548a36b1ea0c31a4d10743856a9120b798a3456120c3aa1b548905bcd41a2b10875144d462e18d2688),
(162, .endScan 0xb70833c2986349a20864352f0ca130f742c640a9970c23171a6349a212e023a0ed4c693442dc20cf03618d2688),
(161, .endScan 0x1286434f0ca130f742c640a9160b9e06c66649a216e106c0d8cc693442dc241b03598d2688),
(148, .endScan 0x250c869e194261ee858c81532e0c618d74c893442dc20cf03618d2688),
(146, .endScan 0x5c24d706698d26882190d4bc3284c3dd0b19022e5c288c8d718d2688),
(145, .endScan 0x4a190d3c3284c3dd0b1902a65c35118b898d2688),
(137, .endScan 0x4a190d3c3284c3dd0b1902a65c2b186359912688),
(133, .endScan 0x2dc2419e1498d2688)]),
(176, .layer 0x2e06899e14c8d2688 0x9876521430ab9876452310cc3b290a1855cc3b2291885d950e60482dea610d58086eca87302416f53086ac241 [(131, .endScan 0x2e06899e14c8d2688)]),
(168, .layer 0x35120d6919b852688 0x732148956097ab823165408ea86d302416f35068ac421 [(146, .endScan 0x3a1d2b4c0905bcd41a2b09065186988aeb852688),
(145, .endScan 0x3aa1d34c0905bcd41a2b010f5120d68ccb852688),
(133, .endScan 0x251a8d310eb852688),
(131, .endScan 0x251a8d350cb852688)]),
(162, .layer 0x5c259ae0cb852688 0x112eca428615730ec8a4621 [(145, .endScan 0x2d830d3074b852688),
(137, .endScan 0x25031d30acd8d2688),
(133, .endScan 0x5c257ae05c852688)]),
(161, .layer 0x2dc2407606b8d2688 0x225d94850c2ae61d9148c4312eca428615730ec8a4621 [(138, .endScan 0x2dc241b034b8d2688),
(134, .endScan 0x582e2f0363992688)]),
(138, .layer 0x2dc2419e14b852688 0x0 [(133, .endScan 0x2dc2419e06b852688)]),
(137, .layer 0x250353a61598d2688 0x112eca428615730ec8a4621 []),
(131, .layer 0x5c24af5c19852688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_524_321_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [524]) ++ [321]) t_d578_524_321 = true := by
  simp only [t_d578_524_321, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_524_304 : Tree := .layer 0x0 0x21d94850c2ae61d9148c430eca428615730ec8a462121d94850c2ae61d9148c430eca428615730ec8a4621876521430ab98764523108786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842876521430ab9876452310c3b290a1855cc3b2291885950e1c482e2a5d0d58086ca870e2417152e86ac241 [(259, .layer 0x610482046a459b31618d2688 0x130eca428615730ec8a46219876521430ab9876452310930eca428615730ec8a46219876521430ab9876452310cc3b290a1855cc3b229188443cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(168, .endScan 0x146a34c0cadc2934421cc852695825eae08c59502ca8625350e10f7528a026c5438756a9120b798a3456120c3aa1b548905bcd41a2b108683709858d9992688),
(162, .endScan 0x5d71141d1a8e26886a0e120b8b51d4d10654321a987087ba95410632cd43b290a1855cc3b2291887517034199a8e2688),
(161, .endScan 0x5c01d7435a8e26886b40b8684b51c4d109a876521430ab9876452310cd43b290a1855cc3b229188751417ae11a862688),
(138, .endScan 0x1463a88c6acc8934406845da88d9952688),
(137, .endScan 0x4d43b290a1855cc3b22918846a459b31298d2688)]),
(168, .layer 0x0 0x732148956097ab823165408ea86d302416f35068ac421 [(146, .endScan 0x1486ead302416f31468ac241),
(145, .endScan 0x3aa1d34c0905bcd41a2b010e8d46984acb852688),
(133, .endScan 0x28d469818eb852688),
(131, .endScan 0x283709858cb992688)]),
(162, .layer 0x0 0x112eca428615730ec8a4621 [(145, .endScan 0x5bae18388b862688),
(137, .endScan 0x5b8e18588b8e2688),
(133, .endScan 0x5bae1816a3862688)]),
(161, .layer 0x25181768d13872688 0x225d94850c2ae61d9148c4312eca428615730ec8a4621 [(138, .endScan 0x35805d7030b8d2688),
(134, .endScan 0x35181684ba386a688)]),
(138, .layer 0x0 0x0 [(133, .endScan 0x28d71118d4b912688)]),
(137, .layer 0x351711231a98d2688 0x112eca428615730ec8a4621 []),
(131, .layer 0x28c758231a98d2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_524_304_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [524]) ++ [304]) t_d578_524_304 = true := by
  simp only [t_d578_524_304, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_524_296_274 : Tree := .layer 0x0 0x250d5a1c482e269cd1584824a1ab438905c4d39a2b090650d5a1c482e269cd158483286ad0e2417134e68ac2419435687120b89a7345612090f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c843286ad0e2417134e68ac241 [(162, .endScan 0xb8616887385c49a213486ad0e2417134e68ac241d70160c5d85c49a20),
(161, .endScan 0x6d45029ccc8e24d109a435687120b89a73456120cd21ab438905c4d39a2b09046a75029ce4712688),
(134, .endScan 0x0),
(133, .endScan 0x35828d8585c652688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_524_296_274_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [524]) ++ [296]) ++ [274]) t_d578_524_296_274 = true := by
  simp only [t_d578_524_296_274, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_524_296_273 : Tree := .layer 0x210482074168d2c199652688 0x32a1cc38905c3d49a2b010c10f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c842a872d0e2417134e68ac043 [(162, .endScan 0x5130c7095c2ea4d1096543a87120b87a93456021c3cd3290a1855cbc32291886c186b858e1652688),
(161, .endScan 0xd8512d19985c49a20ca87350e24170f5268ac025d6013615d85949a2034d28a33b0b293442e130968ce1652688),
(148, .endScan 0x5186966a1c2ca4d1096543a87120b87a93456021b2a1cd438905c3d49a2b00968d06b740e1652688),
(146, .endScan 0x2e805c347616526884b2a1d438905c3d49a2b010f4a28d858e1652688),
(138, .endScan 0x2e9a89417332934405d35128666652688),
(134, .endScan 0x25c35106ae1652688),
(133, .endScan 0x251b09750e1652688),
(131, .endScan 0x59b4175819652688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_524_296_273_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [524]) ++ [296]) ++ [273]) t_d578_524_296_273 = true := by
  simp only [t_d578_524_296_273, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_524_296_261 : Tree := .layer 0x2104820651b097521c652688 0x8796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(162, .endScan 0x32a1894d43843dd49a810a374145da866465268843cd3290a1855cbc32291886c186b81ae4652688),
(161, .endScan 0x35c0422e76171268832a190d4c3843dd4a9810b2441ae9a866175268843cd3290a1855cbc3229188451b43750e1712688),
(148, .endScan 0x130a26b887632934420d741417ac65268843d4b290a1855cbc322918866144d710ec652688),
(146, .endScan 0x160d85c0bb232934434145da90e4652688),
(145, .endScan 0xb30980d5d31949a2128d85d4386329344251b09750cc652688),
(138, .endScan 0x251b0ba90e4652688),
(137, .endScan 0x3a190c4d2b04bc5d118b02a6c1b41702ec652688),
(134, .endScan 0x2cc26031aec652688),
(131, .endScan 0x251b097521c652688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_524_296_261_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [524]) ++ [296]) ++ [261]) t_d578_524_296_261 = true := by
  simp only [t_d578_524_296_261, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_524_296_259 : Tree := .layer 0x610482074160bb5819652688 0x8796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(162, .endScan 0x2c070b84ae179268832a190d4c3843dd4a98832175106b8476165268843cd3290a1855cbc32291886c070b84ae1792688),
(161, .endScan 0x28d0694676165268832a190d4c3843dd4a980b2170b04d8576165268843cd3290a1855cbc322918874a04bb50e1652688),
(148, .endScan 0x87a96521430ab9786452310c3d4b290a1855cbc322918875106b858e1652688),
(146, .endScan 0xc25b8682b85949a2128d84d4394b293443096e1a0ae1652688),
(145, .endScan 0x289b09857616526882190b2cd3c043cdd081aa3174160bb50e1652688),
(138, .endScan 0x2190c3d4ab04bc5d190b02a45d2e1350e1652688),
(137, .endScan 0x1741a0a33b0b2934430944bb50e1652688),
(134, .endScan 0x26a3502e8e1652688),
(133, .endScan 0x34160bb5819652688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_524_296_259_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [524]) ++ [296]) ++ [259]) t_d578_524_296_259 = true := by
  simp only [t_d578_524_296_259, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_524_296_162 : Tree := .layer 0x0 0xf12ca42861572f0c8a4621 [(145, .endScan 0x2c186b858cc652688),
(137, .endScan 0x2e070b44ccc712688),
(133, .endScan 0x2898638195c752688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_524_296_162_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [524]) ++ [296]) ++ [162]) t_d578_524_296_162 = true := by
  simp only [t_d578_524_296_162, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_524_296_161 : Tree := .layer 0x6a74a0539c712688 0xf12ca42861572f0c8a4621 [(146, .endScan 0x2c1b09462cc752688),
(138, .endScan 0x616cd702cc712688),
(134, .endScan 0x36a2c029ccc712688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_524_296_161_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [524]) ++ [296]) ++ [161]) t_d578_524_296_161 = true := by
  simp only [t_d578_524_296_161, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_524_296_148 : Tree := .layer 0x0 0x4bc3290a1855cbc322918865e194850c2ae5e19148c432f0ca42861572f0c8a4621 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_524_296_148_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [524]) ++ [296]) ++ [148]) t_d578_524_296_148 = true := by
  simp only [t_d578_524_296_148, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_524_296_146 : Tree := .layer 0x0 0x0 [(137, .endScan 0x35120da8665652688),
(133, .endScan 0x697516605c652688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_524_296_146_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [524]) ++ [296]) ++ [146]) t_d578_524_296_146 = true := by
  simp only [t_d578_524_296_146, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_524_296_145 : Tree := .layer 0x34168d2c199652688 0x0 [(138, .endScan 0x5d2e130ae1652688),
(134, .endScan 0x25c35106ae1652688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_524_296_145_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [524]) ++ [296]) ++ [145]) t_d578_524_296_145 = true := by
  simp only [t_d578_524_296_145, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_524_296_138 : Tree := .layer 0x0 0x0 [(133, .endScan 0x5d3512e05c652688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_524_296_138_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [524]) ++ [296]) ++ [138]) t_d578_524_296_138 = true := by
  simp only [t_d578_524_296_138, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_524_296_137 : Tree := .layer 0x20d70b28ccc652688 0x0 [(134, .endScan 0x2e12617066c652688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_524_296_137_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [524]) ++ [296]) ++ [137]) t_d578_524_296_137 = true := by
  simp only [t_d578_524_296_137, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_524_296_134 : Tree := .layer 0x0 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_524_296_134_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [524]) ++ [296]) ++ [134]) t_d578_524_296_134 = true := by
  simp only [t_d578_524_296_134, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_524_296_133 : Tree := .layer 0x4d74a2cc0b652688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_524_296_133_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [524]) ++ [296]) ++ [133]) t_d578_524_296_133 = true := by
  simp only [t_d578_524_296_133, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_524_296_131 : Tree := .layer 0x4d74a2cc19652688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_524_296_131_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [524]) ++ [296]) ++ [131]) t_d578_524_296_131 = true := by
  simp only [t_d578_524_296_131, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_524_296 : Tree := .layer 0x0 0x1e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a1908432147856098ab723165408a86d0e2417134e68ac421 [(274, t_d578_524_296_274), (273, t_d578_524_296_273), (261, t_d578_524_296_261), (259, t_d578_524_296_259), (162, t_d578_524_296_162), (161, t_d578_524_296_161), (148, t_d578_524_296_148), (146, t_d578_524_296_146), (145, t_d578_524_296_145), (138, t_d578_524_296_138), (137, t_d578_524_296_137), (134, t_d578_524_296_134), (133, t_d578_524_296_133), (131, t_d578_524_296_131)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_524_296_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [524]) ++ [296]) t_d578_524_296 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_d578_524_296_274_ok, t_d578_524_296_273_ok, t_d578_524_296_261_ok, t_d578_524_296_259_ok, t_d578_524_296_162_ok, t_d578_524_296_161_ok, t_d578_524_296_148_ok, t_d578_524_296_146_ok, t_d578_524_296_145_ok, t_d578_524_296_138_ok, t_d578_524_296_137_ok, t_d578_524_296_134_ok, t_d578_524_296_133_ok, t_d578_524_296_131_ok, Bool.and_self]

private def t_d578_524_290 : Tree := .layer 0x0 0x3c3290a1855cbc32291884f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca864210f0ca428615730ec8a4621 [(273, .layer 0x21048206c186b2ccc1652688 0x43cb290a1855cbc322918850f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(161, .endScan 0x194c852a61c21eae5441098eca6843530e10f752a2086c5654321a987087ba95104632cc3d3290a1855cbc32291886c186b2e621652688),
(146, .endScan 0x651243a978087ab94015263b2a18954bc043dd4a00a9b170b81b66621712688),
(138, .endScan 0x351a5b0664b8934430bac106749712688),
(137, .endScan 0x251aed288cb2934405834d75819652688),
(134, .endScan 0x26a35103b89712688),
(133, .endScan 0x20d46b35819652688),
(131, .endScan 0x289a6a28ce1652688)]),
(265, .layer 0x810482066a2e0660e9712688 0x43cb290a1855cbc322918850f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(161, .endScan 0x194c852a61c21eae5440c992ca8643530e10f752a206c85879a6521430ab9786452310cc3d3290a1855cbc322918840b74c75621712688),
(146, .endScan 0x13514698564b8934426a28d30749712688),
(145, .endScan 0xd359ab06175268832a1894d3c043dd4980aa3140935c75621752688),
(138, .endScan 0x3a190c54ab04bc5d190b02a6600dd2e621752688),
(134, .endScan 0x26a2e130749712688),
(133, .endScan 0x26a2e066159712688),
(131, .endScan 0x2414ea350e1792688)]),
(261, .layer 0x810482060bae2260e9712688 0x43cb290a1855cbc322918850f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(161, .endScan 0x1950c86a61c21eea5440990eca6429530e10f572a2046c9879a6521430ab9786452310cc3d3290a1855cbc322918844a26375621792688),
(146, .endScan 0x105d7098564b8934420bae130749712688),
(145, .endScan 0x194c85269e021eae4805518e261acd5830ba93440582e335621792688),
(138, .endScan 0x5dac026749712688),
(137, .endScan 0x3a190c4d2b04bc5d118b02a60bae226159712688),
(134, .endScan 0x20d8532e621752688),
(131, .endScan 0x25c291b50e1712688)]),
(161, .layer 0x351a0945ccc652688 0x1e2594850c2ae5e19148c430f2ca42861572f0c8a4621 [(138, .endScan 0x28d84b7320c712688),
(134, .endScan 0x28d84b7160c712688)]),
(146, .layer 0x0 0x25e194850c2ae5e19148c432f0ca42861572f0c8a4621 []),
(145, .layer 0x2c186b2ccc1652688 0x0 [(138, .endScan 0x26035373821752688),
(134, .endScan 0x341453a5621792688)]),
(138, .layer 0x0 0x0 [(133, .endScan 0x6a34b61199712688)]),
(137, .layer 0x36a20960b8b652688 0x0 [(134, .endScan 0x251a8d3114b712688)]),
(134, .layer 0x0 0x0 []),
(133, .layer 0x35984160b8b652688 0x0 []),
(131, .layer 0x341aca2c199652688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_524_290_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [524]) ++ [290]) t_d578_524_290 = true := by
  simp only [t_d578_524_290, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_524_289 : Tree := .layer 0x0 0x786521430ab9786452310bc3290a1855cbc32291885e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca864211e194850c2ae61d9148c42f0ca428615730ec8a4621 [(266, .layer 0x61048206e10696e8416d2688 0x8796521430ab9786452310c3cb290a1855cbc322918861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(145, .endScan 0x1281b5d2884b693442c0369758096d2688),
(137, .endScan 0x2a190b54bc043cdd18829326e10696e2216d2688),
(134, .endScan 0x976ba52216d2688),
(133, .endScan 0xb369758096d2688),
(131, .endScan 0x24c2d1ae0616d2688)]),
(262, .layer 0x61048206c18696e3016d2688 0x8796521430ab9786452310c3cb290a1855cbc322918861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(145, .endScan 0x106a2ed6084b6934420d45d358096d2688),
(138, .endScan 0x32990a4d3c043d5c90829b266146b0dc216d2688),
(137, .endScan 0x9769758096d2688),
(133, .endScan 0x2c18696e2216d2688),
(131, .endScan 0x20dad0ee221712688)]),
(145, .layer 0x3402d99eb01652688 0x25e194850c2ae5e19148c432f0ca42861572f0c8a4621 []),
(138, .layer 0x2dd0098694b652688 0x0 [(133, .endScan 0xd2d3b4a0c6d2688)]),
(137, .layer 0x583598eb016d2688 0x0 [(134, .endScan 0x2c036374a216d2688)]),
(134, .layer 0x5d35801973652688 0x0 []),
(133, .layer 0xb3686eb016d2688 0x0 []),
(131, .layer 0x30b0c1aeb016d2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_524_289_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [524]) ++ [289]) t_d578_524_289 = true := by
  simp only [t_d578_524_289, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_524_266 : Tree := .layer 0x0 0x3c32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842 [(261, .layer 0xa1048206dd00983d0d652688 0x2190cc3ab04c3dd190b02a61e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(134, .endScan 0x2dd0081e875652688),
(131, .endScan 0x2dd00983d0d652688)]),
(137, .layer 0x2dd00983d4c652688 0xf12ca42861572f0c8a4621 []),
(134, .layer 0x0 0x0 []),
(133, .layer 0x2dd00983d0d652688 0x0 []),
(131, .layer 0x2dd00983d29652688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_524_266_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [524]) ++ [266]) t_d578_524_266 = true := by
  simp only [t_d578_524_266, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_524_265 : Tree := .layer 0x0 0xf0ca42861572f0c8a4621786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca428615730ec8a4621 [(133, .layer 0x2dd0383098d652688 0x0 []),
(131, .layer 0x2dd038309a9652688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_524_265_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [524]) ++ [265]) t_d578_524_265 = true := by
  simp only [t_d578_524_265, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_524_259 : Tree := .layer 0x0 0x1e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_524_259_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [524]) ++ [259]) t_d578_524_259 = true := by
  simp only [t_d578_524_259, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_524 : Tree := .layer 0x0 0x1d94850c2ae61d9148c42eca428615730ec8a46211d94850c2ae61d9148c42eca428615730ec8a462176521430ab98764523108195d0c842ea25d950c842cae864217512eca86421 [(321, t_d578_524_321), (304, t_d578_524_304), (296, t_d578_524_296), (290, t_d578_524_290), (289, t_d578_524_289), (266, t_d578_524_266), (265, t_d578_524_265), (259, t_d578_524_259)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_524_ok : valid 3 ((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [524]) t_d578_524 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_d578_524_321_ok, t_d578_524_304_ok, t_d578_524_296_ok, t_d578_524_290_ok, t_d578_524_289_ok, t_d578_524_266_ok, t_d578_524_265_ok, t_d578_524_259_ok, Bool.and_self]

private def t_d578_521_321 : Tree := .layer 0x0 0x1e1950c842ea5e1950c842f0ca86421752f0ca864212190c3b284c5d3b081aa15961d0c842ea25d950c806cb0e864217512eca86403658743210ba8976543201b2c3a19085d44bb2a1900d961d0c842ea25d950c806cb0e864217512eca86403 [(262, .layer 0x61048206d6341360e9852688 0x1286430eca13174ec2064a99658721430ab8976452301ca190c3b284c5d3b08192a52cb0e428615712ec8a46039658721430ab8976452301cb2c390a1855c4bb229180c21e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(176, .endScan 0xac682ec2b86149a2152cb0e428615712ec8a4603876543a9120b7a984356120c3b2a1d48905bd4c21ab1086e1a3a287a1852688),
(168, .endScan 0x4d2190c3b284c5d3b08192a6d1a09b075985268843aa1b548905bcd41a2b010e1d0d5aa4482de6a0d15840ba8826a33acc29344351609a8cd9852688),
(162, .endScan 0x2a50c861d94262e9d840c9536e1081ab7342934406a21b3505e8d26884d32c390a1855c4bb229180ed0349b0759852688),
(161, .endScan 0x2690c861d94262e9d840c95368c347a88cc293442e00cd7511b8526884d32c390a1855c4bb229180ee00cd2ea1b852688),
(140, .endScan 0x54a190c3b284c5d3b08192a6d8309b0ad9852688)]),
(176, .layer 0x281a33aeac4852688 0x7652198340a7b985246031bb290cc1a053dcc29230985d950e60482dea610d58482eca87302416f53086ac421 [(131, .endScan 0x2b1a0b8e15c852688)]),
(168, .layer 0x51a598eac3852688 0x10c85e255825e2e80c5950a3aa1b4c0905bcd41a2b010dd0d5a60482de6a0d15840a [(148, .endScan 0x3a1d2b4c0905bcd41a2b100f5104d68ccb852688),
(134, .endScan 0x351609a8ccb852688),
(133, .endScan 0x2d1a098e0eb852688)]),
(162, .layer 0x563498eac5852688 0x0 [(148, .endScan 0x5c257ae60c852688),
(145, .endScan 0x3b2a190d4c03dd4c28a019346a21b36a0b8d2688),
(140, .endScan 0x25031d30add852688),
(133, .endScan 0x56343aea1c852688)]),
(161, .layer 0x2e00cd2bd43852688 0x743128956097ba830165428 [(148, .endScan 0x3b290d449a053dcc12a3018ee02695ea0b852688),
(146, .endScan 0x3b2a190d4c03dd4c28209936e00cd5ea23852688),
(140, .endScan 0x2d1868cea23852688),
(134, .endScan 0x2500ed5ea23852688)]),
(148, .layer 0x5c24af5cc1852688 0x0 [(138, .endScan 0x5c24d5dc19852688),
(131, .endScan 0x25635c26159852688)]),
(146, .layer 0x250347aeac1852688 0x0 [(140, .endScan 0x25035d30ad9852688),
(133, .endScan 0x250347aea19852688)]),
(145, .layer 0x6a21766d418d2688 0x1d0c4a255825eea0c05914a [(140, .endScan 0x2d18398ea218d2688),
(134, .endScan 0x2d02698ea198d2688)]),
(140, .layer 0x250353a615b852688 0x8642f12ac12f174062c4a9 []),
(138, .layer 0x5c0c9abb83852688 0x0 [(133, .endScan 0x5c0cb33c2b852688)]),
(134, .layer 0x2d6341360e9852688 0x0 []),
(133, .layer 0x5634b31d43852688 0x0 []),
(131, .layer 0x25634171c2b852688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_521_321_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [521]) ++ [321]) t_d578_521_321 = true := by
  simp only [t_d578_521_321, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_521_304_259 : Tree := .layer 0x81048206e840af6629912688 0x43cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(168, .endScan 0x12e1463818dca9344283ae18571991268843aa1b548905bcd41a2b010e1d0d5aa4482de6a0d15840b46d44d432cc89344283ae130ad9912688),
(162, .endScan 0x432165a9780879ba10542638b75c3030b51c4d10654321a987087ba95410632b2a190d4c3843dd4aa08131f516606839a8e2688),
(161, .endScan 0x8642ad52f010f37402a846d8743129a56097ba83016542ea30acc163d0a4d10654321a987087ba95401632b2a190d4c3843dd4aa00931c5a30cceb1a862688),
(148, .endScan 0x1ac02eb8364c893442e8057b3149912688),
(146, .endScan 0x10c8596a5e021e6e8411498e2ea34b8165c89344351660eb18a862688),
(145, .endScan 0x2190ab54bc043cdd00a291b61d0c4a695825eea0c05914b84b41d7065c8934405d6318dc0a8e2688),
(140, .endScan 0x6a459b3119952688),
(138, .endScan 0x135205d988cca934435840bae0d9912688),
(134, .endScan 0x25c40bae1198d2688),
(133, .endScan 0x2e840af6629912688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_521_304_259_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [521]) ++ [304]) ++ [259]) t_d578_521_304_259 = true := by
  simp only [t_d578_521_304_259, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_521_304_168 : Tree := .layer 0x2cc28c7035b912688 0x3aa1b4c0905bcd41a2b010dd0d5a60482de6a0d15840a [(148, .endScan 0x521bab4c0905bcc51a2b100f0ba8928ccb852688),
(134, .endScan 0x35c2890578b852688),
(133, .endScan 0x25c28c702e3952688),
(131, .endScan 0x283ae130acb912688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_521_304_168_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [521]) ++ [304]) ++ [168]) t_d578_521_304_168 = true := by
  simp only [t_d578_521_304_168, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_521_304_162 : Tree := .layer 0x5b8dc303138e2688 0x0 [(148, .endScan 0x6d6c12878b852688),
(145, .endScan 0x32a190d3cc03c5d4a8a019345b8dc3088b8e2688),
(140, .endScan 0x5bae18188b8e2688),
(133, .endScan 0x5b8dc302a38e2688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_521_304_162_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [521]) ++ [304]) ++ [162]) t_d578_521_304_162 = true := by
  simp only [t_d578_521_304_162, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_521_304_161 : Tree := .layer 0x5b98b8e113862688 0x743128956097ba830165428 [(148, .endScan 0x3b290d449a053dcc12a3018ee8057b0b0b852688),
(146, .endScan 0x32a190d3cc03c5d4a8209936e9407b034b912688),
(140, .endScan 0x35185650ba3862688),
(134, .endScan 0x5b98bb088b862688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_521_304_161_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [521]) ++ [304]) ++ [161]) t_d578_521_304_161 = true := by
  simp only [t_d578_521_304_161, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_521_304_148 : Tree := .layer 0x2e8057b3161852688 0x0 [(138, .endScan 0x2ec05928799852688),
(131, .endScan 0x3bb5835119852688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_521_304_148_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [521]) ++ [304]) ++ [148]) t_d578_521_304_148 = true := by
  simp only [t_d578_521_304_148, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_521_304_146 : Tree := .layer 0x2e9407b3069912688 0x0 [(140, .endScan 0x5d469702d9912688),
(133, .endScan 0x2e1631b5099862688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_521_304_146_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [521]) ++ [304]) ++ [146]) t_d578_521_304_146 = true := by
  simp only [t_d578_521_304_146, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_521_304_145 : Tree := .layer 0x26d4314d1318d2688 0x1d0c4a255825eea0c05914a [(140, .endScan 0x309683ae0d9912688),
(134, .endScan 0x20d4d1ae1198d2688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_521_304_145_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [521]) ++ [304]) ++ [145]) t_d578_521_304_145 = true := by
  simp only [t_d578_521_304_145, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_521_304_140 : Tree := .layer 0x351711231ab852688 0x0 [(131, .endScan 0x351711231ab852688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_521_304_140_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [521]) ++ [304]) ++ [140]) t_d578_521_304_140 = true := by
  simp only [t_d578_521_304_140, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_521_304_138 : Tree := .layer 0x35160c631ab852688 0x0 [(133, .endScan 0x351a0a631ab852688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_521_304_138_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [521]) ++ [304]) ++ [138]) t_d578_521_304_138 = true := by
  simp only [t_d578_521_304_138, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_521_304_134 : Tree := .layer 0x351662231ab852688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_521_304_134_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [521]) ++ [304]) ++ [134]) t_d578_521_304_134 = true := by
  simp only [t_d578_521_304_134, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_521_304_133 : Tree := .layer 0x2e1a521c635852688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_521_304_133_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [521]) ++ [304]) ++ [133]) t_d578_521_304_133 = true := by
  simp only [t_d578_521_304_133, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_521_304_131 : Tree := .layer 0x3516621c635852688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_521_304_131_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [521]) ++ [304]) ++ [131]) t_d578_521_304_131 = true := by
  simp only [t_d578_521_304_131, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_521_304 : Tree := .layer 0x0 0x786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842652187340a8b975246031b290c39a0545cba9230985950e1c482e2a5d0d58482ca870e2417152e86ac421 [(259, t_d578_521_304_259), (168, t_d578_521_304_168), (162, t_d578_521_304_162), (161, t_d578_521_304_161), (148, t_d578_521_304_148), (146, t_d578_521_304_146), (145, t_d578_521_304_145), (140, t_d578_521_304_140), (138, t_d578_521_304_138), (134, t_d578_521_304_134), (133, t_d578_521_304_133), (131, t_d578_521_304_131)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_521_304_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [521]) ++ [304]) t_d578_521_304 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_d578_521_304_259_ok, t_d578_521_304_168_ok, t_d578_521_304_162_ok, t_d578_521_304_161_ok, t_d578_521_304_148_ok, t_d578_521_304_146_ok, t_d578_521_304_145_ok, t_d578_521_304_140_ok, t_d578_521_304_138_ok, t_d578_521_304_134_ok, t_d578_521_304_133_ok, t_d578_521_304_131_ok, Bool.and_self]

private def t_d578_521_296_276 : Tree := .layer 0x210482074145d2c199652688 0x1286ad0e2417134e68ac4034a1ab438905c4d39a2b100e50d5a1c482e269cd158807286ad0e2417134e68ac4039435687120b89a7345620190f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c843286ad0e2417134e68ac403 [(162, .endScan 0x3290cd3c1a0543dc92a3180e690d5a1c482e269cd158807b0b41a33323893442e130b44ce1652688),
(161, .endScan 0x65219a78340a87b92546310cd21ab438905c4d39a2b100e690d5a1c482e269cd15880786b60a1e323293442e134168ce1652688),
(134, .endScan 0x4d751660e1652688),
(131, .endScan 0x59a6175819652688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_521_296_276_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [521]) ++ [296]) ++ [276]) t_d578_521_296_276 = true := by
  simp only [t_d578_521_296_276, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_521_296_262 : Tree := .layer 0xc10482076128b2c199652688 0x8796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(162, .endScan 0x432165a9780879ba1253064b2a190d4c3843dd4a98932076940b466617126883b290c4d1a053c5c92a30986e980b447a1652688),
(161, .endScan 0x8743129a56097ba83016542b2a1894d43843dd49a9082374175143c646526883290bc4d1a053c5c92a3009f6165828ce1652688),
(148, .endScan 0x30ba89a50e16526882190b2cd3c043cdd091aa30751859a0ae1652688),
(146, .endScan 0x4b86ba50e165268832990a4d3c043d5c909aa3075940da0761652688),
(145, .endScan 0x21d0c4a695825eea0c05914b8412ed58b0b2934436164168ce1652688),
(140, .endScan 0x32990a54bc043d5c909a832651b51a8721652688),
(138, .endScan 0x421b8954ab04bdc5180b122e6b850358e1652688),
(133, .endScan 0x5986b35819652688),
(131, .endScan 0x30974175819652688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_521_296_262_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [521]) ++ [296]) ++ [262]) t_d578_521_296_262 = true := by
  simp only [t_d578_521_296_262, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_521_296_261 : Tree := .layer 0x8104820641aea0ea1c652688 0x8796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(162, .endScan 0x32a1894d43843dd49a900a3751350706657126883290bc4d1a053c5c92a3081ecb80c702e4752688),
(161, .endScan 0xa8642d52f010f37404a62c98743129a56097ba83016542b2a190d4c3843dd4a981320f51308707656526883b290c4d1a053c5c92a3018ed1a680e0e5652688),
(148, .endScan 0x9461a5d4331949a2105da8d4386329344251869750cc652688),
(146, .endScan 0x160c31b83b2329344241ae0750ec652688),
(145, .endScan 0x6946b060cd8ca4d108743129a56097ba83016452b2990a4d3c043d5c901aa30e41ad18e0ec652688),
(140, .endScan 0x3a190c4d2b04bc5d018b12a6c184c6e0ec652688),
(138, .endScan 0x25170c750e4652688),
(134, .endScan 0x241aea350cc652688),
(131, .endScan 0x241aea0ea1c652688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_521_296_261_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [521]) ++ [296]) ++ [261]) t_d578_521_296_261 = true := by
  simp only [t_d578_521_296_261, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_521_296_259 : Tree := .layer 0x610482064170d4ea1c652688 0x10c865e158261ee80c5950a8796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(162, .endScan 0x43219a78560987ba0316524b2a190d4c3843dd4a98813250c8669e158261ee80c5950b84b70d4330b8934430b0dc350e1712688),
(148, .endScan 0x1a500ed43b232934424186a750ec652688),
(146, .endScan 0x10c8669e158261ee80c5949328c35d438632934425980d750cc652688),
(145, .endScan 0x864352f0ac130f74062ca854321a978560987ba0316542a190d4bc2b04c3dd018b2a165835c0e0ec652688),
(140, .endScan 0x25185c750e4652688),
(138, .endScan 0x2190cd3c2b04c3dd018b29264170c750ec652688),
(134, .endScan 0x24170d750cc652688),
(133, .endScan 0x24170d4ea1c652688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_521_296_259_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [521]) ++ [296]) ++ [259]) t_d578_521_296_259 = true := by
  simp only [t_d578_521_296_259, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_521_296_162 : Tree := .layer 0x2d980c702ec712688 0x0 [(148, .endScan 0x2e130b44ccc652688),
(145, .endScan 0x3b2a190d4c03dd4c28a01937612d068ccc712688),
(140, .endScan 0x28d06b4664c712688),
(133, .endScan 0x2d980c7035c712688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_521_296_162_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [521]) ++ [296]) ++ [162]) t_d578_521_296_162 = true := by
  simp only [t_d578_521_296_162, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_521_296_161 : Tree := .layer 0x3616580d19c652688 0x743128956097ba830165428 [(148, .endScan 0x3b290d449a053dcc12a3018f4145d28ccc652688),
(146, .endScan 0x3b2a190d4c03dd4c282099374d40b2878c652688),
(140, .endScan 0x9acc750ec652688),
(134, .endScan 0x36128b28ccc652688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_521_296_161_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [521]) ++ [296]) ++ [161]) t_d578_521_296_161 = true := by
  simp only [t_d578_521_296_161, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_521_296_148 : Tree := .layer 0x34145d2c199652688 0x0 [(138, .endScan 0x26a28c358e1652688),
(131, .endScan 0x59a6175819652688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_521_296_148_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [521]) ++ [296]) ++ [148]) t_d578_521_296_148 = true := by
  simp only [t_d578_521_296_148, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_521_296_146 : Tree := .layer 0x34d40b2c0f1652688 0x0 [(140, .endScan 0x251b0ba8721652688),
(133, .endScan 0x5984d75819652688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_521_296_146_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [521]) ++ [296]) ++ [146]) t_d578_521_296_146 = true := by
  simp only [t_d578_521_296_146, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_521_296_145 : Tree := .layer 0x3616414d19c652688 0x1d0c4a255825eea0c05914a [(140, .endScan 0x9b58750ec652688),
(134, .endScan 0x3682ca28ccc652688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_521_296_145_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [521]) ++ [296]) ++ [145]) t_d578_521_296_145 = true := by
  simp only [t_d578_521_296_145, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_521_296_140 : Tree := .layer 0x251b50750e4652688 0x0 [(131, .endScan 0x20ba8c66a1c652688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_521_296_140_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [521]) ++ [296]) ++ [140]) t_d578_521_296_140 = true := by
  simp only [t_d578_521_296_140, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_521_296_138 : Tree := .layer 0x2d130c7415c652688 0x86e2530ac12f714602c48b []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_521_296_138_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [521]) ++ [296]) ++ [138]) t_d578_521_296_138 = true := by
  simp only [t_d578_521_296_138, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_521_296_134 : Tree := .layer 0x3616582c199652688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_521_296_134_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [521]) ++ [296]) ++ [134]) t_d578_521_296_134 = true := by
  simp only [t_d578_521_296_134, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_521_296_133 : Tree := .layer 0x4174d4eb03652688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_521_296_133_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [521]) ++ [296]) ++ [133]) t_d578_521_296_133 = true := by
  simp only [t_d578_521_296_133, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_521_296_131 : Tree := .layer 0x9aeb0eb03652688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_521_296_131_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [521]) ++ [296]) ++ [131]) t_d578_521_296_131 = true := by
  simp only [t_d578_521_296_131, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_521_296 : Tree := .layer 0x0 0x1e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a190842a1b438905c4d39a2b010d0d5a1c482e269cd15840a [(276, t_d578_521_296_276), (262, t_d578_521_296_262), (261, t_d578_521_296_261), (259, t_d578_521_296_259), (162, t_d578_521_296_162), (161, t_d578_521_296_161), (148, t_d578_521_296_148), (146, t_d578_521_296_146), (145, t_d578_521_296_145), (140, t_d578_521_296_140), (138, t_d578_521_296_138), (134, t_d578_521_296_134), (133, t_d578_521_296_133), (131, t_d578_521_296_131)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_521_296_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [521]) ++ [296]) t_d578_521_296 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_d578_521_296_276_ok, t_d578_521_296_262_ok, t_d578_521_296_261_ok, t_d578_521_296_259_ok, t_d578_521_296_162_ok, t_d578_521_296_161_ok, t_d578_521_296_148_ok, t_d578_521_296_146_ok, t_d578_521_296_145_ok, t_d578_521_296_140_ok, t_d578_521_296_138_ok, t_d578_521_296_134_ok, t_d578_521_296_133_ok, t_d578_521_296_131_ok, Bool.and_self]

private def t_d578_521_290_276 : Tree := .layer 0xa1048206cc2e12c1896d2688 0x3290cbc1a0543dc92a3098410f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(161, .endScan 0x96521a78340a87b92546130c3a1894d2b04bdd4180b2a15948669e0d02a1ee495184c3a81a5d583232934436b00945c616d2688),
(146, .endScan 0x65219a78340a87b92546103b290cd3c1a0543dc92a309868da51607a1652688),
(145, .endScan 0x12ca434f068150f724a8c2618743129a56097ba83016452b290cd3c1a0543dc92a30987682d128c616d2688),
(140, .endScan 0x128c359a830b6934420d751a8721652688),
(138, .endScan 0x2e835d6070b2934420dad1468616d2688),
(133, .endScan 0x3402dd35819652688),
(131, .endScan 0x59361758096d2688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_521_290_276_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [521]) ++ [290]) ++ [276]) t_d578_521_290_276 = true := by
  simp only [t_d578_521_290_276, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_521_290_273 : Tree := .layer 0xa1048206502ed0eb016d2688 0x21e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c842ca864330e11752ea28064d [(161, .endScan 0x329a10d4c3843dd4a882131e1d0c4a695825eea0c05950a251ae9a830b693441950c86a61c21eea544118ca2e860d85b0b6934435026b0ea216d2688),
(148, .endScan 0x10c855a69e021e6e810548db84ba8c1c30ba93442cc08bb0b216d2688),
(146, .endScan 0x1950c4aa5e021eea500548db85835b3030b693443602ca6cc216d2688),
(140, .endScan 0x2190bc4d2b04bc5d018b122c5834d758096d2688),
(138, .endScan 0x26b843a894b6934426035a6e8216d2688),
(134, .endScan 0x24035bb58096d2688),
(133, .endScan 0x2502ed0ea216d2688),
(131, .endScan 0x592ec0ea216d2688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_521_290_273_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [521]) ++ [290]) ++ [273]) t_d578_521_290_273 = true := by
  simp only [t_d578_521_290_273, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_521_290_268 : Tree := .layer 0xc10482068da096cc096d2688 0x10f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(161, .endScan 0x4321659a870879ba1523064c3a1894d2b04bdd4180b2a175104bab0666526883290bc4d1a053c5c92a3018f6b04145c616d2688),
(148, .endScan 0x30bac16066179268832a1894d3c043dd4990aa3068d741a0661752688),
(146, .endScan 0x106ba0d4194b6934404dad02e8616d2688),
(145, .endScan 0x20d46bab10971268843a1894d2b04bdd4180b22945834d758096d2688),
(138, .endScan 0x3a1c0954ab04bdc5180b122c5da5026a616d2688),
(134, .endScan 0x34b85144661792688),
(133, .endScan 0x2cd84168c616d2688),
(131, .endScan 0x351289b58096d2688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_521_290_268_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [521]) ++ [290]) ++ [268]) t_d578_521_290_268 = true := by
  simp only [t_d578_521_290_268, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_521_290_261 : Tree := .layer 0xa1048204582ec66b016d2688 0x10f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(161, .endScan 0x32a190d4c3843dd4a881321e1d0c4a695825eea0c05950aa8642d52f010f37404a26c9653214a987087ab95102463bb290c4d1a053c5c92a3018c4a26c6ea216d2688),
(148, .endScan 0x10c855a69e021e6e808550dba0ba8d4430b693442c1762341616d2688),
(146, .endScan 0x106d68a3484b6934405d289b58096d2688),
(145, .endScan 0x32990a4d3c043d5c900aa31e1d0c4a695825eea0c05914b60c31835b0b693440582ec66a216d2688),
(140, .endScan 0x3a190c4d2b04bc5d018b12a60bae2261616d2688),
(138, .endScan 0x34146b358096d2688),
(134, .endScan 0x4c35a758216d2688),
(131, .endScan 0x2512ec46a216d2688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_521_290_261_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [521]) ++ [290]) ++ [261]) t_d578_521_290_261 = true := by
  simp only [t_d578_521_290_261, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_521_290_161 : Tree := .layer 0x36b08128b8c6d2688 0x743128956097ba830165428 [(148, .endScan 0x3b290d449a053dcc12a3018ecc2e128c4c6d2688),
(146, .endScan 0x32a190d3cc03c5d4a80a19344d60bb560c652688),
(140, .endScan 0x36b04145c4c6d2688),
(134, .endScan 0x28d8496e60c652688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_521_290_161_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [521]) ++ [290]) ++ [161]) t_d578_521_290_161 = true := by
  simp only [t_d578_521_290_161, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_521_290_148 : Tree := .layer 0x2cc2e12c1896d2688 0x0 [(138, .endScan 0x20dad1468616d2688),
(131, .endScan 0x3092dc350e1652688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_521_290_148_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [521]) ++ [290]) ++ [148]) t_d578_521_290_148 = true := by
  simp only [t_d578_521_290_148, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_521_290_146 : Tree := .layer 0x5d289b58c1652688 0x0 [(140, .endScan 0x20dad146721652688),
(133, .endScan 0x5d289b5819652688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_521_290_146_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [521]) ++ [290]) ++ [146]) t_d578_521_290_146 = true := by
  simp only [t_d578_521_290_146, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_521_290_145 : Tree := .layer 0x2502ed0eb016d2688 0x1d0c4a255825eea0c05914a [(140, .endScan 0x251a8c661616d2688),
(134, .endScan 0x34146a74621752688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_521_290_145_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [521]) ++ [290]) ++ [145]) t_d578_521_290_145 = true := by
  simp only [t_d578_521_290_145, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_521_290_140 : Tree := .layer 0x36a20960b896d2688 0x0 [(131, .endScan 0x25188d66a0c6d2688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_521_290_140_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [521]) ++ [290]) ++ [140]) t_d578_521_290_140 = true := by
  simp only [t_d578_521_290_140, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_521_290_138 : Tree := .layer 0x28d8496cc416d2688 0x0 [(133, .endScan 0x2502ed35219712688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_521_290_138_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [521]) ++ [290]) ++ [138]) t_d578_521_290_138 = true := by
  simp only [t_d578_521_290_138, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_521_290_134 : Tree := .layer 0x28d8496ccc1652688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_521_290_134_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [521]) ++ [290]) ++ [134]) t_d578_521_290_134 = true := by
  simp only [t_d578_521_290_134, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_521_290_133 : Tree := .layer 0x36a2112c14e6d2688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_521_290_133_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [521]) ++ [290]) ++ [133]) t_d578_521_290_133 = true := by
  simp only [t_d578_521_290_133, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_521_290_131 : Tree := .layer 0x3510e12eb016d2688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_521_290_131_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [521]) ++ [290]) ++ [131]) t_d578_521_290_131 = true := by
  simp only [t_d578_521_290_131, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_521_290 : Tree := .layer 0x0 0xf0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca864210 [(276, t_d578_521_290_276), (273, t_d578_521_290_273), (268, t_d578_521_290_268), (261, t_d578_521_290_261), (161, t_d578_521_290_161), (148, t_d578_521_290_148), (146, t_d578_521_290_146), (145, t_d578_521_290_145), (140, t_d578_521_290_140), (138, t_d578_521_290_138), (134, t_d578_521_290_134), (133, t_d578_521_290_133), (131, t_d578_521_290_131)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_521_290_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [521]) ++ [290]) t_d578_521_290 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_d578_521_290_276_ok, t_d578_521_290_273_ok, t_d578_521_290_268_ok, t_d578_521_290_261_ok, t_d578_521_290_161_ok, t_d578_521_290_148_ok, t_d578_521_290_146_ok, t_d578_521_290_145_ok, t_d578_521_290_140_ok, t_d578_521_290_138_ok, t_d578_521_290_134_ok, t_d578_521_290_133_ok, t_d578_521_290_131_ok, Bool.and_self]

private def t_d578_521_289_276 : Tree := .layer 0x21048207402d99eb01652688 0xca432f068150f724a8c063043cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c842ca432f06815172e4a8c063 [(146, .endScan 0x96521a78340a87b92546031b290cd3c1a0543dc92a3018f402dcf5821652688),
(145, .endScan 0xca4334f068150f724a8c0278743129a56097ba83016452b290cd3c1a0543dc92a3018f5024b9ea21652688),
(140, .endScan 0x3289549a3c0453dc9228318c6b740e6161652688),
(138, .endScan 0x4b290d3c1a0543dc92a3018c5836975819652688),
(134, .endScan 0x976975819652688),
(131, .endScan 0x3092d19ea21652688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_521_289_276_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [521]) ++ [289]) ++ [276]) t_d578_521_289_276 = true := by
  simp only [t_d578_521_289_276, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_521_289_274 : Tree := .layer 0xa10482060b46d1eb01652688 0x43cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c842ca864330e11752ea08264d [(148, .endScan 0x10c859669e021e6e8501498f700e69a8b0b2934404b760f5121652688),
(145, .endScan 0x32a18954bc043dd4a08291b61d0c4a695825eea0c05914b601b59a870b2934435106b1ea21652688),
(140, .endScan 0x2190c3cd2b04bc5d018b12a65036975819652688),
(138, .endScan 0x261ad3a88e32934436105aecc21652688),
(134, .endScan 0x20b46d35819652688),
(133, .endScan 0x3400db9ea24652688),
(131, .endScan 0x4b66c1ea21652688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_521_289_274_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [521]) ++ [289]) ++ [274]) t_d578_521_289_274 = true := by
  simp only [t_d578_521_289_274, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_521_289_268 : Tree := .layer 0x210482046b4e81cc2c652688 0x21e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(148, .endScan 0x8351abd4431949a2105d85b846632934406b740e614c652688),
(146, .endScan 0x170075730b232934406b4e0e6164652688),
(145, .endScan 0x5c34af506465268843a1894d2b04bdd4180b22945c34acea24652688),
(138, .endScan 0x21c38954ab04bdc5180b122ee14c1a615c652688),
(134, .endScan 0x6b4e82615c652688),
(133, .endScan 0x2e00e95cc2c652688),
(131, .endScan 0x20d48d5ea24652688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_521_289_268_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [521]) ++ [289]) ++ [268]) t_d578_521_289_268 = true := by
  simp only [t_d578_521_289_268, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_521_289_262 : Tree := .layer 0xc10482074146b1eb01652688 0x21e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(148, .endScan 0x10c859669e021e6e8481518fa0ba8d4470b29344341750f5121652688),
(146, .endScan 0x194c85269e021eae4841518e04bb5d6070b2934434146af5821652688),
(145, .endScan 0x21d0c4a695825eea0c05914a251a5da870b293440580ed5ea24652688),
(140, .endScan 0x2190c3cd2b04bc5d018b12a40976975819652688),
(138, .endScan 0x21c38954ab04bdc5180b122f4146b35819652688),
(133, .endScan 0x34146b1ea21652688),
(131, .endScan 0x34166a1ea21652688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_521_289_262_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [521]) ++ [289]) ++ [262]) t_d578_521_289_262 = true := by
  simp only [t_d578_521_289_262, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_521_289_148 : Tree := .layer 0x3402d99eb01652688 0x0 [(138, .endScan 0x5836975819652688),
(131, .endScan 0x3092d19ea21652688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_521_289_148_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [521]) ++ [289]) ++ [148]) t_d578_521_289_148 = true := by
  simp only [t_d578_521_289_148, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_521_289_146 : Tree := .layer 0x20b46d1eb01652688 0x0 [(140, .endScan 0x25036975819652688),
(133, .endScan 0x20b46d1ea21652688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_521_289_146_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [521]) ++ [289]) ++ [146]) t_d578_521_289_146 = true := by
  simp only [t_d578_521_289_146, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_521_289_145 : Tree := .layer 0x3500c973d44652688 0x1d0c4a255825eea0c05914a [(140, .endScan 0x4a34b8ea1c652688),
(134, .endScan 0x3500c976a1c652688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_521_289_145_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [521]) ++ [289]) ++ [145]) t_d578_521_289_145 = true := by
  simp only [t_d578_521_289_145, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_521_289_140 : Tree := .layer 0x583598eb03652688 0x0 [(131, .endScan 0x2513518ea23652688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_521_289_140_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [521]) ++ [289]) ++ [140]) t_d578_521_289_140 = true := by
  simp only [t_d578_521_289_140, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_521_289_138 : Tree := .layer 0x4c35b0eb03652688 0x0 [(133, .endScan 0x4c35b0ea23652688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_521_289_138_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [521]) ++ [289]) ++ [138]) t_d578_521_289_138 = true := by
  simp only [t_d578_521_289_138, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_521_289_134 : Tree := .layer 0x3400db36b03652688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_521_289_134_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [521]) ++ [289]) ++ [134]) t_d578_521_289_134 = true := by
  simp only [t_d578_521_289_134, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_521_289_133 : Tree := .layer 0x3400db33d44652688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_521_289_133_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [521]) ++ [289]) ++ [133]) t_d578_521_289_133 = true := by
  simp only [t_d578_521_289_133, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_521_289_131 : Tree := .layer 0x3090da33d44652688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_521_289_131_ok : valid 1 ((((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [521]) ++ [289]) ++ [131]) t_d578_521_289_131 = true := by
  simp only [t_d578_521_289_131, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_521_289 : Tree := .layer 0x0 0x3c32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c84243127856098ba730165428 [(276, t_d578_521_289_276), (274, t_d578_521_289_274), (268, t_d578_521_289_268), (262, t_d578_521_289_262), (148, t_d578_521_289_148), (146, t_d578_521_289_146), (145, t_d578_521_289_145), (140, t_d578_521_289_140), (138, t_d578_521_289_138), (134, t_d578_521_289_134), (133, t_d578_521_289_133), (131, t_d578_521_289_131)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_521_289_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [521]) ++ [289]) t_d578_521_289 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_d578_521_289_276_ok, t_d578_521_289_274_ok, t_d578_521_289_268_ok, t_d578_521_289_262_ok, t_d578_521_289_148_ok, t_d578_521_289_146_ok, t_d578_521_289_145_ok, t_d578_521_289_140_ok, t_d578_521_289_138_ok, t_d578_521_289_134_ok, t_d578_521_289_133_ok, t_d578_521_289_131_ok, Bool.and_self]

private def t_d578_521_276 : Tree := .layer 0x0 0xf0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19084 [(266, .layer 0x210482046b04bae8c3252688 0x43cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(146, .endScan 0x654312a987087ba94213065b2a190d4c3843dd4a109b286cd80b607a3252688),
(145, .endScan 0x6521349a87087ab92413056b2909a4d43843d5c921882b769431057a5252688),
(140, .endScan 0x32a18954bc043dd49892032e0d6e185723252688),
(134, .endScan 0x20dad146663312688),
(133, .endScan 0x5836b3581b252688),
(131, .endScan 0x26b00bae0e3252688)]),
(259, .layer 0x21048207511c1aeb03252688 0x43cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(146, .endScan 0x654321a987087ba94210653b2a18954c3843dd4a1081b2e8736a34163252688),
(145, .endScan 0xca8643530e10f7528402ca78743129a56097ba83016452b2a18954c3843dd4a1009b2f511c1aea23252688),
(140, .endScan 0x35120d7581b252688),
(138, .endScan 0x3a1c0954ab04bdc5180b122c672ea059a3252688),
(134, .endScan 0x695dc26a23252688),
(133, .endScan 0x358189aea23252688)]),
(146, .layer 0x2cd407b312c252688 0x0 [(140, .endScan 0x2c1b515885c392688),
(133, .endScan 0x28da3a2c19c252688)]),
(145, .layer 0x36943160af4252688 0x1d0c4a255825eea0c05914a [(140, .endScan 0x6b2616e0dc252688),
(134, .endScan 0x692dc2e05c2d2688)]),
(140, .layer 0x6b2616e81b252688 0x0 [(131, .endScan 0x5d26173a0b312688)]),
(138, .layer 0x359809650f3252688 0x0 [(133, .endScan 0x5d03d7581c252688)]),
(134, .layer 0x692dc2e80b2d2688 0x0 []),
(133, .layer 0x5836ae6b03252688 0x0 []),
(131, .layer 0x36163944a1e252688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_521_276_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [521]) ++ [276]) t_d578_521_276 = true := by
  simp only [t_d578_521_276, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_521_274 : Tree := .layer 0x0 0x1e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19084 [(268, .layer 0x2108820409add2e81b252688 0x8796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(145, .endScan 0x4321659a870879ba1423065c3a1894d2b04bdd4180b22976940b05ce3252688),
(138, .endScan 0x21c38954ab04bdc5180b122f612d160ce3252688),
(134, .endScan 0x3682d144ce3252688),
(133, .endScan 0x241adc2e0e3252688),
(131, .endScan 0x30928bb581b252688)]),
(261, .layer 0xa1048204582ece6b03252688 0x8796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(145, .endScan 0xca8643530e10f7528204ca78743129a56097ba83016452aa190b54bc043cdd01209b2c582ece6a23252688),
(140, .endScan 0x3a190c4d2b04bc5d018b12a60babc26163252688),
(138, .endScan 0x3510697581b252688),
(134, .endScan 0x4d70775823252688),
(131, .endScan 0x2512ecc6a23252688)]),
(145, .layer 0x36943160b9c252688 0x1d0c4a255825eea0c05914a [(140, .endScan 0x36940b05cdc252688),
(134, .endScan 0x2e03496e21c2d2688)]),
(140, .layer 0x36164a2519b252688 0x0 [(131, .endScan 0x26705186a5d312688)]),
(138, .layer 0x6b3096e8c3252688 0x0 [(133, .endScan 0x20d05bb3a0b312688)]),
(134, .layer 0x2e03496e8432d2688 0x0 []),
(133, .layer 0x36163944a1e252688 0x0 []),
(131, .layer 0x3092b176b03252688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_521_274_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [521]) ++ [274]) t_d578_521_274 = true := by
  simp only [t_d578_521_274, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_521_273 : Tree := .layer 0x0 0x786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba978654321090c49e158262e9cc05914a [(268, .layer 0x8104820651ab18cc2c2d2688 0x10f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(138, .endScan 0x421b8954ab04bdc5180b122e0ba8ce614c2d2688),
(134, .endScan 0x251ab1a614c2d2688),
(133, .endScan 0x25183b88d2c2d2688),
(131, .endScan 0x20d7314ea242d2688)]),
(262, .layer 0xc1048207414694eb032d2688 0x10f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(140, .endScan 0x2190c3cd2b04bc5d018b122c4c2cd7580b2d2688),
(138, .endScan 0x421b8954ab04bdc5180b122f414697580b2d2688),
(133, .endScan 0x3414694ea232d2688),
(131, .endScan 0x3096614ea232d2688)]),
(140, .layer 0x4c2cd5eb012d2688 0x0 [(131, .endScan 0x20d28d5ea212d2688)]),
(138, .layer 0x4c3595eb012d2688 0x86e2530ac12f714602c48b []),
(134, .layer 0x3402e72eb012d2688 0x0 []),
(133, .layer 0x3402e729d442d2688 0x0 []),
(131, .layer 0x3092e629d442d2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_521_273_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [521]) ++ [273]) t_d578_521_273 = true := by
  simp only [t_d578_521_273, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_521_268 : Tree := .layer 0x0 0x3c32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842 [(259, .layer 0x210482065133b80c6c2d2688 0x86432f0ac130f74062c4a921e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(138, .endScan 0x4a190d3c2b04c3dd018b12a45d2bc043a52d2688),
(134, .endScan 0x2513518635c2d2688)]),
(138, .layer 0x5d33a043742d2688 0x86e2530ac12f714602c48b []),
(134, .layer 0x5d358043732d2688 0x0 []),
(133, .layer 0x2dd0383098d2d2688 0x0 []),
(131, .layer 0x2dd038309a92d2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_521_268_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [521]) ++ [268]) t_d578_521_268 = true := by
  simp only [t_d578_521_268, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_521_266 : Tree := .layer 0x0 0x786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842 [(261, .layer 0x210482065d08a307a5652688 0x1286250eac13174e602c48b943128756098ba73016245c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 []),
(134, .layer 0x5d289839a9652688 0x0 []),
(133, .layer 0x2dd081309ab652688 0x0 []),
(131, .layer 0x25d081a8774652688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_521_266_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [521]) ++ [266]) t_d578_521_266 = true := by
  simp only [t_d578_521_266, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_521_262 : Tree := .layer 0x0 0x786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 [(133, .layer 0x2d930630d2b252688 0x0 []),
(131, .layer 0x2d930630d1d252688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_521_262_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [521]) ++ [262]) t_d578_521_262 = true := by
  simp only [t_d578_521_262, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_521_261 : Tree := .layer 0x0 0xf0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 [(131, .layer 0x25730a311ac652688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_521_261_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [521]) ++ [261]) t_d578_521_261 = true := by
  simp only [t_d578_521_261, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_521_259 : Tree := .layer 0x0 0x1e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_521_259_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [521]) ++ [259]) t_d578_521_259 = true := by
  simp only [t_d578_521_259, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_521 : Tree := .layer 0x0 0x195d0c842ea25d950c842cae864217512eca86421 [(321, t_d578_521_321), (304, t_d578_521_304), (296, t_d578_521_296), (290, t_d578_521_290), (289, t_d578_521_289), (276, t_d578_521_276), (274, t_d578_521_274), (273, t_d578_521_273), (268, t_d578_521_268), (266, t_d578_521_266), (262, t_d578_521_262), (261, t_d578_521_261), (259, t_d578_521_259)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_521_ok : valid 3 ((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [521]) t_d578_521 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_d578_521_321_ok, t_d578_521_304_ok, t_d578_521_296_ok, t_d578_521_290_ok, t_d578_521_289_ok, t_d578_521_276_ok, t_d578_521_274_ok, t_d578_521_273_ok, t_d578_521_268_ok, t_d578_521_266_ok, t_d578_521_262_ok, t_d578_521_261_ok, t_d578_521_259_ok, Bool.and_self]

private def t_d578_321 : Tree := .layer 0x0 0x1d590c842ea25d950c806eca428615730ec8a462175643210ba89765432018eac864217512eca8640376521430ab9876452310bb290a1855cc3b2291885d590c842ea25d950c80619d50c842ea5e1950c842cea86421752f0ca8642175643210ba8976543201bab219085d44bb2a1900dd590c842ea25d950c806eac864217512eca8640375643210ba8976543201bab219085d44bb2a1900dd590c842ea25d950c806eac864217512eca86403 [(176, .layer 0x0 0x10eac864217512eca86403876521430ab9876452310c3ab219085d44bb2a1900d950e1c482dea610d58482ca870e2416f53086ac421 [(131, .layer 0x2e060af5c19912688 0x0 [])]),
(168, .layer 0x0 0x10eac864217512eca8640343ab219085d44bb2a1900c [(148, .layer 0x35060d6919c712688 0xca8730e2416f53068ac421 []),
(146, .layer 0x35160c6919c712688 0xca8730e2416f53068ac241 []),
(134, .layer 0x3510c1a919d712688 0x0 []),
(131, .layer 0x25070d2ea19712688 0x0 [])]),
(162, .layer 0x0 0xf0ca428615730ec8a4621 [(145, .layer 0x582ec660e9712688 0xca864330e0f7530a28064d []),
(140, .layer 0x25c289ae0c9712688 0x0 []),
(137, .layer 0x563498eac1b12688 0x0 []),
(133, .layer 0x250343aeac1712688 0x0 [])]),
(140, .layer 0x0 0x0 [(131, .layer 0x256351a622b312688 0x0 [])]),
(138, .layer 0x0 0x0 [(133, .layer 0x2562e1a622b312688 0x0 [])]),
(131, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_321_ok : valid 3 ((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [321]) t_d578_321 = true := by
  simp only [t_d578_321, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_304 : Tree := .layer 0x0 0x76521430ab9876452310bb290a1855cc3b22918843b290a1855cc3b2291885d94850c2ae61d9148c42eca428615730ec8a46210cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a19084eca428615730ec8a462176521430ab9876452310aa1bb0905c54ba1ab010d50dd8482e2a5d0d58482a86ec2417152e86ac421 [(259, .layer 0x0 0x21d94850c2ae61d9148c430eca428615730ec8a462110eca428615730ec8a4621876521430ab9876452310c3b290a1855cc3b22918843b42a19085d4bc32a19085da150c842ea5e1950c842ed0a86421752f0ca86421 [(168, .layer 0x283ae130b1b312688 0x2a18944bb043dd4a2809b1550c4a25d821eea51440d8a [(148, .endScan 0x28da89a88cb312688),
(134, .endScan 0x283ae1858e3312688),
(133, .endScan 0x25c28c70363712688)]),
(162, .layer 0x351660682f3522688 0x150c8661d821eea550418cb12eca428615730ec8a4621 [(140, .endScan 0x5bae18170b522688),
(137, .endScan 0x3505e120b8b52a688),
(133, .endScan 0x5d5e2283a3522688)]),
(161, .layer 0x351602f5c0b522688 0x225d94850c2ae61d9148c4312eca428615730ec8a4621 [(140, .endScan 0x25c05cee10b312688),
(138, .endScan 0x35a18b8684b522688),
(134, .endScan 0x5c183ae86b522688)]),
(140, .layer 0x6a459b3163312688 0x0 []),
(138, .layer 0x35840bae11b312688 0x0 [(133, .endScan 0x26a40bb3163312688)]),
(137, .layer 0x2e840af662c312688 0x112eca428615730ec8a4621 [])]),
(168, .layer 0x0 0x0 [(148, .layer 0x0 0xca8730e2416f53068ac421 []),
(146, .layer 0x0 0xca8730e2416f53068ac241 []),
(145, .layer 0x25c28c70b19712688 0xca8730e2416f53068ac043 []),
(134, .layer 0x0 0x0 []),
(133, .layer 0x25c28c7035c712688 0x0 []),
(131, .layer 0x283ae130b19712688 0x0 [])]),
(162, .layer 0x0 0xf0ca428615730ec8a4621 [(145, .layer 0x5b8dc30711722688 0xa86432d0e0f1752a28064d []),
(140, .layer 0x0 0x0 []),
(137, .layer 0x3505e120b9172a688 0x0 []),
(133, .layer 0x5b8dc302d4722688 0x0 [])]),
(161, .layer 0x0 0x1e194850c2ae61d9148c42f0ca428615730ec8a4621 [(140, .layer 0x25c05cee109712688 0x0 []),
(138, .layer 0x35818bae061712688 0x0 []),
(134, .layer 0x35b802c5874712688 0x0 [])]),
(140, .layer 0x0 0x0 [(131, .layer 0x28c758231a9712688 0x0 [])]),
(138, .layer 0x0 0x0 [(133, .layer 0x28d662231a9712688 0x0 [])]),
(137, .layer 0x0 0xf0ca428615730ec8a4621 []),
(131, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_304_ok : valid 3 ((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [304]) t_d578_304 = true := by
  simp only [t_d578_304, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_296_276 : Tree := .layer 0x0 0x219d4850c2ae61d9148c430cea428615730ec8a4621150e1d8482e1ea4d1588430cea428615730ec8a4621867521430ab98764523108ed0a86421752f0ca86421768543210ba9786543210bb42a19085d4bc32a19085da150c842ea5e1950c842a870ec2417152e68ac421 [(162, .layer 0x0 0x5821967340a87b92546301ac21cbb0905c3d49a2b100e150e5d8482e1ea4d158842 [(145, .endScan 0x4c2a1d3b0905c3d49a2b1086d1b0384acc8d2688)]),
(161, .layer 0x696e80539c2d2688 0x5821967340a87b92546310ac21cbb0905c3d49a2b1086150e5d8482e1ea4d15884312cea428615730ec8a4621 []),
(138, .layer 0x0 0x12a870ec24170f5268ac421 []),
(137, .layer 0x34145d2c1992d2688 0x12a870ec24170f5268ac403 []),
(131, .layer 0x309459ac1992d2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_296_276_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [296]) ++ [276]) t_d578_296_276 = true := by
  simp only [t_d578_296_276, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_296_274 : Tree := .layer 0x0 0x2a1c3b0905c3d49a2b09040ed0a86421752f0ca86421768543210ba9786543210bb42a19085d4bc32a19085da150c842ea5e1950c842a870ec2417152e68ac241 [(162, .layer 0x0 0x5483976120b87a93456102ac21cbb0905c3d49a2b0904 [(148, .endScan 0x12a9074ec24170f5268ac205),
(145, .endScan 0x4ac21d3b0905c3d49a2b09075c20b062ec2d2688),
(133, .endScan 0x2e1a0b4439c2d2688)]),
(161, .layer 0x35840d4539c8d2688 0x42a1cbb0905c3d49a2b0905610e5d8482e1ea4d158482 [(148, .endScan 0x4c2a1d3b0905c3d49a2b09074168d4664c8d2688),
(134, .endScan 0x36a20a29ccc8d2688)]),
(148, .layer 0x0 0x1520e5d8482e1ea4d15840b0a872ec24170f5268ac241 [(131, .endScan 0x28d74160c5c2d2688)]),
(145, .layer 0x289ae828c5c2d2688 0x2150e5d8482e1ea4d158482b0872ec24170f5268ac241 [(134, .endScan 0x358309a82ec2d2688)]),
(140, .layer 0x0 0x12a870ec24170f5268ac241 []),
(137, .layer 0x34d40b2c0f12d2688 0xa9270ec24170f5268ac205 []),
(134, .layer 0x0 0x0 []),
(133, .layer 0x30d2d82c1992d2688 0x0 []),
(131, .layer 0x30d2d82c18b2d2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_296_274_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [296]) ++ [274]) t_d578_296_274 = true := by
  simp only [t_d578_296_274, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_296_273 : Tree := .layer 0x0 0x543876120b87a93456021950e1d8482e1ea4d1580860ed0a86421752f0ca86421768543210ba9786543210bb42a19085d4bc32a19085da150c842ea5e1950c842a870ec2417152e68ac043 [(162, .layer 0x2cb80c70b1c2d2688 0x42a1cbb0905c3d49a2b010e150e5d8482e1ea4d158086ed12a42861572f0c8a4621 [(133, .endScan 0x2d980c7095c2d2688)]),
(161, .layer 0x3612d10d19c2d2688 0x5843976120b87a93456012c2a1cbb0905c3d49a2b010c [(148, .endScan 0x4ac21d3b0905c3d49a2b00944c34a6e62c2d2688),
(146, .endScan 0x4c2a1d3b0905c3d49a2b010f5830870aec2d2688),
(134, .endScan 0x36160968ccc2d2688)]),
(148, .layer 0x28d60c6e81c2d2688 0x2150e5d8482e1ea4d158086b0872ec24170f5268ac025 [(131, .endScan 0x28b86866a1c2d2688)]),
(146, .layer 0x28ba0c74a1c2d2688 0x2150e5d8482e1ea4d1580870a872ec24170f5268ac043 [(133, .endScan 0x4b85c74a1c2d2688)]),
(138, .layer 0x34c28b2c0f12d2688 0x12a870ec24170f5268ac025 []),
(134, .layer 0x3612d12c1992d2688 0x0 []),
(133, .layer 0x5984b8eb032d2688 0x0 []),
(131, .layer 0x597680eb032d2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_296_273_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [296]) ++ [273]) t_d578_296_273 = true := by
  simp only [t_d578_296_273, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_296_262 : Tree := .layer 0x0 0x768543210ba9786543210bb42a19085d4bc32a19085da150c842ea5e1950c842ed0a86421752f0ca86421 [(162, .layer 0x0 0x6428b30ce10f35624a60c9543219876087ba95312064aa190cc3b043dd4a9893204ed12a42861572f0c8a4621 [(145, .endScan 0x4aa190d43b043dd4a9893206e980b4478c2d2688)]),
(161, .layer 0x3682d80539c2d2688 0x543128976087ba93512046aa18944bb043dd49a908234ed12a42861572f0c8a4621 [(146, .endScan 0x4aa189453b043dd49a908236c1ae1462cc8d2688)]),
(148, .layer 0x0 0x0 [(138, .endScan 0x0),
(137, .endScan 0x351859a0acc2d2688),
(131, .endScan 0xd6e93521c2d2688)]),
(146, .layer 0x0 0xa642912ce10f572426a8c1 [(137, .endScan 0x35940da074c2d2688),
(133, .endScan 0x4b86ba521c2d2688)]),
(145, .layer 0x3616096c1992d2688 0x0 [(140, .endScan 0x2e1a0b30ae12d2688),
(138, .endScan 0x2e128d307612d2688)]),
(140, .layer 0x0 0xa642930ce10f572426a0c9 []),
(138, .layer 0x0 0x0 [(133, .endScan 0xb36ba1a1c2d2688)]),
(137, .layer 0x36128b2c1992d2688 0x0 []),
(133, .layer 0x28c2696cc432d2688 0x0 []),
(131, .layer 0x28d2e12cc432d2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_296_262_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [296]) ++ [262]) t_d578_296_262 = true := by
  simp only [t_d578_296_262, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_296_261 : Tree := .layer 0x0 0x768543210ba9786543210bb42a19085d4bc32a19085da150c842ea5e1950c842ed0a86421752f0ca86421 [(162, .layer 0x2cb80c7035c8d2688 0x543128976087ba93502146aa18944bb043dd49a900a34ed12a42861572f0c8a4621 [(145, .endScan 0x4aa189453b043dd49a900a374170a750cc8d2688)]),
(161, .layer 0x41ad3a6a1c2d2688 0x543219876087ba95302164aa190cc3b043dd4a981320ced12a42861572f0c8a4621 [(146, .endScan 0x4aa190d43b043dd4a981320c4b36a350cc2d2688),
(134, .endScan 0x2c130c70aec2d2688)]),
(148, .layer 0x28bb183415c2d2688 0xed30a42861572f0c8a4621 [(137, .endScan 0x34a053b40ec2d2688),
(131, .endScan 0x28bb183415c2d2688)]),
(146, .layer 0x34a30b358192d2688 0x0 [(140, .endScan 0x6ba51350e12d2688),
(137, .endScan 0x30b34a350e12d2688)]),
(145, .layer 0x41aea66a1c2d2688 0xa642912ce10f572406a8c3 [(138, .endScan 0x41aeb350cc2d2688),
(134, .endScan 0x35c24205cec2d2688)]),
(140, .layer 0x25c06366a1c2d2688 0xa642930ce10f572406a2c9 []),
(138, .layer 0x41aeb358192d2688 0x0 []),
(137, .layer 0x209aea46a1c2d2688 0x0 [(134, .endScan 0x5d04c46aec2d2688)]),
(134, .layer 0x2cb803b415c2d2688 0x0 []),
(131, .layer 0x41aea66b032d2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_296_261_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [296]) ++ [261]) t_d578_296_261 = true := by
  simp only [t_d578_296_261, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_296_259 : Tree := .layer 0x0 0x768543210ba9786543210bb42a19085d4bc32a19085da150c842ea5e1950c842ed0a86421752f0ca86421 [(162, .layer 0x2c07617095c2d2688 0x543219876087ba95310642aa190cc3b043dd4a9881324ed12a42861572f0c8a4621 [(145, .endScan 0x4aa190d43b043dd4a98813275840d708ec2d2688),
(133, .endScan 0x2c07617095c2d2688)]),
(161, .layer 0x34a08976a1c2d2688 0x543219876087ba95301642aa190cc3b043dd4a9809324ed12a42861572f0c8a4621 [(146, .endScan 0x4aa190d43b043dd4a98093274a40d30aec2d2688),
(134, .endScan 0x28870d30aec2d2688)]),
(148, .layer 0x4ba6a358192d2688 0x1da614850c2ae5e19148c42ed30a42861572f0c8a4621 []),
(146, .layer 0x2c18e17415c2d2688 0x0 [(140, .endScan 0x3096e1a0acc2d2688),
(137, .endScan 0x2c18e1740ec2d2688),
(133, .endScan 0x2c18e17415c2d2688)]),
(145, .layer 0x3414c176a1c2d2688 0x10c4959e241e26e84c1158a [(140, .endScan 0x34160bb50cc2d2688),
(134, .endScan 0x2898e130aec2d2688)]),
(140, .layer 0x34160bb58192d2688 0x0 []),
(138, .layer 0x5d0dc26a1c2d2688 0x0 [(133, .endScan 0x5d0dc26a1c2d2688)]),
(137, .layer 0x30948976a1c2d2688 0x0 [(134, .endScan 0x2e80e828cec2d2688)]),
(134, .layer 0x4b8ea0599c2d2688 0x0 []),
(133, .layer 0x3414c176b032d2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_296_259_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [296]) ++ [259]) t_d578_296_259 = true := by
  simp only [t_d578_296_259, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_296_162 : Tree := .layer 0x0 0xcf0a42861572f0c8a4621 [(145, .layer 0x2cb80c70b198d2688 0xca864330e0f7530a28064d []),
(140, .layer 0x0 0x0 []),
(137, .layer 0x2e82e0689998d2688 0x0 []),
(133, .layer 0x2d980c7032b8d2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_296_162_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [296]) ++ [162]) t_d578_296_162 = true := by
  simp only [t_d578_296_162, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_296_161 : Tree := .layer 0x0 0xcf0a42861572f0c8a4621 [(146, .layer 0x30d2d828c598d2688 0xca864330e0f7530a08264d []),
(140, .layer 0x4d74a2e0c98d2688 0x0 []),
(138, .layer 0x4d2ea2e0598d2688 0x0 []),
(134, .layer 0x36a209453998d2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_296_161_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [296]) ++ [161]) t_d578_296_161 = true := by
  simp only [t_d578_296_161, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_296_148 : Tree := .layer 0x0 0x433a90a1855cbc3229188619d4850c2ae5e19148c430cea42861572f0c8a4621 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_296_148_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [296]) ++ [148]) t_d578_296_148 = true := by
  simp only [t_d578_296_148, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_296_146 : Tree := .layer 0x0 0x0 [(140, .layer 0x0 0x0 []),
(137, .layer 0x30b34a3505c2d2688 0x0 []),
(133, .layer 0x5984d758432d2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_296_146_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [296]) ++ [146]) t_d578_296_146 = true := by
  simp only [t_d578_296_146, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_296_145 : Tree := .layer 0x0 0x0 [(140, .layer 0x35160c6519c2d2688 0x0 []),
(138, .layer 0x35130a650f42d2688 0x0 []),
(134, .layer 0x20d4d1ae81c2d2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_296_145_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [296]) ++ [145]) t_d578_296_145 = true := by
  simp only [t_d578_296_145, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_296_140 : Tree := .layer 0x0 0x0 [(131, .layer 0x59b41753032d2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_296_140_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [296]) ++ [140]) t_d578_296_140 = true := by
  simp only [t_d578_296_140, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_296_138 : Tree := .layer 0x0 0x0 [(133, .layer 0x5134d753032d2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_296_138_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [296]) ++ [138]) t_d578_296_138 = true := by
  simp only [t_d578_296_138, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_296_137 : Tree := .layer 0x0 0x0 [(134, .layer 0x4c6dc2e81c2d2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_296_137_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [296]) ++ [137]) t_d578_296_137 = true := by
  simp only [t_d578_296_137, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_296_134 : Tree := .layer 0x0 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_296_134_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [296]) ++ [134]) t_d578_296_134 = true := by
  simp only [t_d578_296_134, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_296_133 : Tree := .layer 0x0 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_296_133_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [296]) ++ [133]) t_d578_296_133 = true := by
  simp only [t_d578_296_133, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_296_131 : Tree := .layer 0x0 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_296_131_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [296]) ++ [131]) t_d578_296_131 = true := by
  simp only [t_d578_296_131, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_296 : Tree := .layer 0x0 0x19d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190840 [(276, t_d578_296_276), (274, t_d578_296_274), (273, t_d578_296_273), (262, t_d578_296_262), (261, t_d578_296_261), (259, t_d578_296_259), (162, t_d578_296_162), (161, t_d578_296_161), (148, t_d578_296_148), (146, t_d578_296_146), (145, t_d578_296_145), (140, t_d578_296_140), (138, t_d578_296_138), (137, t_d578_296_137), (134, t_d578_296_134), (133, t_d578_296_133), (131, t_d578_296_131)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_296_ok : valid 3 ((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [296]) t_d578_296 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_d578_296_276_ok, t_d578_296_274_ok, t_d578_296_273_ok, t_d578_296_262_ok, t_d578_296_261_ok, t_d578_296_259_ok, t_d578_296_162_ok, t_d578_296_161_ok, t_d578_296_148_ok, t_d578_296_146_ok, t_d578_296_145_ok, t_d578_296_140_ok, t_d578_296_138_ok, t_d578_296_137_ok, t_d578_296_134_ok, t_d578_296_133_ok, t_d578_296_131_ok, Bool.and_self]

private def t_d578_290_273 : Tree := .layer 0x0 0x768521430ab97864523109da150c842ea5e1950c842ed0a86421752f0ca86421768543210ba9786543210bb42a19085d4bc32a19085da150c842ea5e1950c842a86430ec11752ea28064d [(161, .layer 0x34185a65cc42d2688 0xa864330ec10f752a2084c7543219876087ba95104362950c8661d821eea544118cb0ed2a42861572f0c8a4621 [(140, .endScan 0xba696e60c2d2688)]),
(146, .layer 0x30b8436ccc42d2688 0x2a1894c33843dd4a00a91b550c4a619c21eea50054d8a [(140, .endScan 0x3402dd6660c2d2688)]),
(140, .layer 0x2c186b2ccc12d2688 0x0 [(131, .endScan 0x24b86168ce12d2688)]),
(138, .layer 0x34185b2ccc12d2688 0x0 [(133, .endScan 0x2502ed358192d2688)]),
(137, .layer 0x2502ed0eb032d2688 0x0 [(134, .endScan 0x24035bb580b2d2688)]),
(134, .layer 0x3602c96c7812d2688 0x0 []),
(133, .layer 0x2502ec66b032d2688 0x0 []),
(131, .layer 0x309a5a4519c2d2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_290_273_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [290]) ++ [273]) t_d578_290_273 = true := by
  simp only [t_d578_290_273, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_290_268 : Tree := .layer 0x0 0x3b4290a1855cbc32291884ed0a86421752f0ca86421768543210ba9786543210bb42a19085d4bc32a19085da150c842ea5e1950c842ed0a86421752f0ca86421 [(161, .layer 0x351a0945ccc2d2688 0x3214589760879ab1523064a190ac4bb043cdd0a990325da254850c2ae5e19148c430ed2a42861572f0c8a4621 []),
(146, .layer 0x0 0x0 [(137, .endScan 0x4dad02e85c2d2688),
(133, .endScan 0x341ad160c5c2d2688)]),
(145, .layer 0xba696ccc12d2688 0x0 [(138, .endScan 0x28d06ba56212d2688),
(134, .endScan 0x20d46bac6212d2688)]),
(138, .layer 0x0 0xa862530ce10f752642a08d []),
(137, .layer 0x28da096cc0b2d2688 0xa642912ce10f572462a0c9 []),
(134, .layer 0x0 0x0 []),
(133, .layer 0x6a259acc0b2d2688 0x0 []),
(131, .layer 0x341aca2c1992d2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_290_268_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [290]) ++ [268]) t_d578_290_268 = true := by
  simp only [t_d578_290_268, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_290_265 : Tree := .layer 0x0 0x3b4290a1855cbc32291884ed0a86421752f0ca86421768543210ba9786543210bb42a19085d4bc32a19085da150c842ea5e1950c842ed0a86421752f0ca86421 [(161, .layer 0xb66d0eac42d2688 0xa864330ec10f752a2064c9543219876087ba951036429da254850c2ae5e19148c430ed2a42861572f0c8a4621 [(140, .endScan 0x2e10898676c2d2688)]),
(146, .layer 0x5d289b58c12d2688 0xed30a42861572f0c8a4621 [(133, .endScan 0x5d289b58192d2688)]),
(145, .layer 0x92ed4eac42d2688 0x150c4a259c21eea4c05518a [(140, .endScan 0xd3587562c2d2688),
(134, .endScan 0x35106b3560c2d2688)]),
(140, .layer 0x26a2e0660ec2d2688 0x0 [(131, .endScan 0x24c350750e52d2688)]),
(138, .layer 0x35106a758c42d2688 0xa862530ce10f752602a48d []),
(134, .layer 0x35106b358c12d2688 0x0 []),
(133, .layer 0x92ed4eb032d2688 0x0 []),
(131, .layer 0x2414ed46a1c2d2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_290_265_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [290]) ++ [265]) t_d578_290_265 = true := by
  simp only [t_d578_290_265, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_290_261 : Tree := .layer 0x0 0x3b4290a1855cbc32291884ed0a86421752f0ca86421768543210ba9786543210bb42a19085d4bc32a19085da150c842ea5e1950c842ed0a86421752f0ca86421 [(161, .layer 0x4a26c6eac42d2688 0xa864330ec10f752a204c87543219876087ba951023649da254850c2ae5e19148c430ed2a42861572f0c8a4621 [(140, .endScan 0x341a52287ac2d2688)]),
(146, .layer 0x5d289b58c12d2688 0xed30a42861572f0c8a4621 [(137, .endScan 0x5d289b58192d2688)]),
(145, .layer 0x582ec66ac42d2688 0x2990a44b3843d5c900aa31c [(140, .endScan 0x2c18630676c2d2688),
(138, .endScan 0x34146b3560c2d2688)]),
(140, .layer 0x20bae2260ec2d2688 0x0 [(131, .endScan 0x20d352350e52d2688)]),
(138, .layer 0x34146b358c12d2688 0x0 []),
(137, .layer 0x582ec66b032d2688 0xa642912ce10f572402a6c9 []),
(134, .layer 0x4c35a758c42d2688 0x0 []),
(131, .layer 0x2512ec46a1c2d2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_290_261_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [290]) ++ [261]) t_d578_290_261 = true := by
  simp only [t_d578_290_261, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_290_161 : Tree := .layer 0x0 0x19e14850c2ae5e19148c42ed0a42861572f0c8a4621 [(140, .layer 0x351a0945cc98d2688 0x0 []),
(138, .layer 0x28d8496e6418d2688 0x0 []),
(134, .layer 0x28d8496e2c18d2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_290_161_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [290]) ++ [161]) t_d578_290_161 = true := by
  simp only [t_d578_290_161, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_290_146 : Tree := .layer 0x0 0x433a90a1855cbc3229188619d4850c2ae5e19148c430cea42861572f0c8a4621 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_290_146_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [290]) ++ [146]) t_d578_290_146 = true := by
  simp only [t_d578_290_146, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_290_145 : Tree := .layer 0x0 0x0 [(140, .layer 0x28d443b4ac42d2688 0x0 []),
(138, .layer 0x26035a6e7042d2688 0x0 []),
(134, .layer 0x34146a74ac42d2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_290_145_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [290]) ++ [145]) t_d578_290_145 = true := by
  simp only [t_d578_290_145, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_290_140 : Tree := .layer 0x0 0x0 [(131, .layer 0x3614ca250f18d2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_290_140_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [290]) ++ [140]) t_d578_290_140 = true := by
  simp only [t_d578_290_140, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_290_138 : Tree := .layer 0x0 0x0 [(133, .layer 0x2502ed353032d2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_290_138_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [290]) ++ [138]) t_d578_290_138 = true := by
  simp only [t_d578_290_138, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_290_137 : Tree := .layer 0x0 0x0 [(134, .layer 0x24035bb53016d2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_290_137_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [290]) ++ [137]) t_d578_290_137 = true := by
  simp only [t_d578_290_137, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_290_134 : Tree := .layer 0x0 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_290_134_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [290]) ++ [134]) t_d578_290_134 = true := by
  simp only [t_d578_290_134, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_290_133 : Tree := .layer 0x0 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_290_133_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [290]) ++ [133]) t_d578_290_133 = true := by
  simp only [t_d578_290_133, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_290_131 : Tree := .layer 0x0 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_290_131_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [290]) ++ [131]) t_d578_290_131 = true := by
  simp only [t_d578_290_131, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_290 : Tree := .layer 0x0 0x67521430ab978645231099d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c8420cea428615730ec8a4621 [(273, t_d578_290_273), (268, t_d578_290_268), (265, t_d578_290_265), (261, t_d578_290_261), (161, t_d578_290_161), (146, t_d578_290_146), (145, t_d578_290_145), (140, t_d578_290_140), (138, t_d578_290_138), (137, t_d578_290_137), (134, t_d578_290_134), (133, t_d578_290_133), (131, t_d578_290_131)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_290_ok : valid 3 ((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [290]) t_d578_290 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_d578_290_273_ok, t_d578_290_268_ok, t_d578_290_265_ok, t_d578_290_261_ok, t_d578_290_161_ok, t_d578_290_146_ok, t_d578_290_145_ok, t_d578_290_140_ok, t_d578_290_138_ok, t_d578_290_137_ok, t_d578_290_134_ok, t_d578_290_133_ok, t_d578_290_131_ok, Bool.and_self]

private def t_d578_289 : Tree := .layer 0x0 0xcea42861572f0c8a462167521430ab9786452310b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c84219d4850c2ae61d9148c42cea428615730ec8a4621 [(268, .layer 0x0 0x768521430ab9786452310bb4290a1855cbc32291885da150c842ea5e1950c842ed0a86421752f0ca86421768543210ba9786543210bb42a19085d4bc32a19085da150c842ea5e1950c842ed0a86421752f0ca86421 [(145, .layer 0x2c0368eeb012d2688 0x0 [(138, .endScan 0x2c0369758192d2688),
(134, .endScan 0x20d45d358192d2688)]),
(138, .layer 0x28da416e80b2d2688 0xa642912ce10f572460a2c9 []),
(137, .layer 0x28da415dc0c2d2688 0xa862530ce10f752640a28d []),
(134, .layer 0x28da416e80b2d2688 0x0 []),
(133, .layer 0x2cd8095dc0c2d2688 0x0 []),
(131, .layer 0xd64d5eb012d2688 0x0 [])]),
(266, .layer 0x0 0x768521430ab9786452310bb4290a1855cbc32291885da150c842ea5e1950c842ed0a86421752f0ca86421768543210ba9786543210bb42a19085d4bc32a19085da150c842ea5e1950c842ed0a86421752f0ca86421 [(145, .layer 0x2c033d2eb012d2688 0xed30a42861572f0c8a4621 [(134, .endScan 0x4d70b358192d2688)]),
(140, .layer 0x2e10696e8432d2688 0x0 [(131, .endScan 0x2e82616e0632d2688)]),
(137, .layer 0xd2bb35c442d2688 0xa862530ce10f752620a48d []),
(134, .layer 0x2e105d2e8432d2688 0x0 []),
(133, .layer 0x35106b1eb012d2688 0x0 []),
(131, .layer 0x24c2ba35c0c2d2688 0x0 [])]),
(262, .layer 0x0 0x768521430ab9786452310bb4290a1855cbc32291885da150c842ea5e1950c842ed0a86421752f0ca86421768543210ba9786543210bb42a19085d4bc32a19085da150c842ea5e1950c842ed0a86421752f0ca86421 [(145, .layer 0x3402eb1eb012d2688 0xed30a42861572f0c8a4621 [(138, .endScan 0x4d70b358192d2688)]),
(140, .layer 0x2c18696e3032d2688 0x6428b12ce10f356240a6c9 []),
(138, .layer 0x4da8b2e3032d2688 0xa642912ce10f572420a6c9 []),
(137, .layer 0x34146b1eb012d2688 0x0 []),
(133, .layer 0x4da8b1dc442d2688 0x0 []),
(131, .layer 0x20daca1dc442d2688 0x0 [])]),
(145, .layer 0x0 0x433a90a1855cbc3229188619d4850c2ae5e19148c430cea42861572f0c8a4621 []),
(140, .layer 0x0 0x0 [(131, .layer 0x5d0cc2eb016d2688 0x0 [])]),
(138, .layer 0x0 0x0 [(133, .layer 0x20d05a76b016d2688 0x0 [])]),
(137, .layer 0x0 0x0 [(134, .layer 0x24035a76b032d2688 0x0 [])]),
(134, .layer 0x0 0x0 []),
(133, .layer 0x0 0x0 []),
(131, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_289_ok : valid 3 ((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [289]) t_d578_289 = true := by
  simp only [t_d578_289, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_268 : Tree := .layer 0x0 0x3b290a1855cc3b2291885d94850c2ae61d9148c4233aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842 [(259, .layer 0x0 0x21d94850c2ae61d9148c430eca428615730ec8a46211da150c842ea5e1950c842ed0a86421752f0ca86421768543210ba9786543210bb42a19085d4bc32a19085da150c842ea5e1950c842ed0a86421752f0ca86421768543210ba9786543210bb42a19085d4bc32a19085da150c842ea5e1950c842ed0a86421752f0ca86421 [(138, .layer 0x5d2cc03333a52688 0xa864330ec10f7526420ca9 []),
(137, .layer 0x25133b80c6b852688 0x112eca428615730ec8a4621 [])]),
(138, .layer 0x0 0x0 [(133, .layer 0x2dd00983d0d652688 0x0 [])]),
(137, .layer 0x0 0xf0ca428615730ec8a4621 []),
(131, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_268_ok : valid 3 ((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [268]) t_d578_268 = true := by
  simp only [t_d578_268, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_266 : Tree := .layer 0x0 0x67543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842 [(261, .layer 0x0 0x3b42a19085d4bc32a19085da150c842ea5e1950c842ed0a86421752f0ca86421768543210ba9786543210bb42a19085d4bc32a19085da150c842ea5e1950c842ed0a86421752f0ca86421768543210ba9786543210bb42a19085d4bc32a19085da150c842ea5e1950c842ed0a86421752f0ca86421 [(137, .layer 0x2512e780c6c652688 0xa864330ec10f7526204ca9 []),
(134, .layer 0x25730c053a5652688 0x0 []),
(131, .layer 0x2512e780c65652688 0x0 [])]),
(137, .layer 0x0 0xcf0a42861572f0c8a4621 []),
(134, .layer 0x0 0x0 []),
(133, .layer 0x0 0x0 []),
(131, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_266_ok : valid 3 ((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [266]) t_d578_266 = true := by
  simp only [t_d578_266, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_265 : Tree := .layer 0x0 0x19d4850c2ae5e19148c42cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea428615730ec8a4621 [(133, .layer 0x0 0x0 []),
(131, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_265_ok : valid 3 ((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [265]) t_d578_265 = true := by
  simp only [t_d578_265, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578_259 : Tree := .layer 0x0 0x33aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca86421 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_259_ok : valid 3 ((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) ++ [259]) t_d578_259 = true := by
  simp only [t_d578_259, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d578 : Tree := .layer 0x0 0x3290a1855cc3b229188594850c2ae61d9148c42194850c2ae61d9148c42ca428615730ec8a46216521430ab987645231081590c842ea25d950c842ac864217512eca864216521430ab98764523108ca428615730ec8a46216521430ab98764523108 [(560, t_d578_560), (552, t_d578_552), (545, t_d578_545), (524, t_d578_524), (521, t_d578_521), (321, t_d578_321), (304, t_d578_304), (296, t_d578_296), (290, t_d578_290), (289, t_d578_289), (268, t_d578_268), (266, t_d578_266), (265, t_d578_265), (259, t_d578_259)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d578_ok : valid 4 (((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [578])) t_d578 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_d578_560_ok, t_d578_552_ok, t_d578_545_ok, t_d578_524_ok, t_d578_521_ok, t_d578_321_ok, t_d578_304_ok, t_d578_296_ok, t_d578_290_ok, t_d578_289_ok, t_d578_268_ok, t_d578_266_ok, t_d578_265_ok, t_d578_259_ok, Bool.and_self]

private def t_d560_515_296 : Tree := .layer 0x0 0x1e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba978654321090d961c482e269cd15840a [(276, .layer 0x610482068cb5135119662688 0x9786521430ab9876452310ca1b2c38905c4d39a2b108650d961c482e269cd158843286cb0e2417134e68ac42143cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(162, .endScan 0x2a48595e0d02a26dc9518c433486cb0e2417134e68ac4039a436587120b89a73456210c3a190d4b284bdd42a0831968cb09858e9662688)]),
(262, .layer 0x610482075c15120a597a2688 0x8796543210ba9786543201c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(162, .endScan 0x3a190c54ab04bc5d082a131dd0c862a55825e2e84150c9aca8643530e10f752a624c81874321a965097ba85410632c3cd3290a1855cbc322918875c109052e97a2688),
(161, .endScan 0x1950c4a6a1c21eea4d44811aca8625350e10f7526a4208d874321a965097ba85401632c3cd3290a1855cbc3229180e8d20bb02e96a2688),
(148, .endScan 0x28cb51a870c6626882a190b4d3c043cdd091aa0368cb51a88cc662688),
(146, .endScan 0xe8643152ac12f174208a4c7743218a9560978ba1045326b2990a4d3c043d5c909aa3075c10b282cc7a2688),
(145, .endScan 0xc3542ca1c25e89a214682ed4384b5134435c15120ac97a2688),
(140, .endScan 0x4da8941ce96a2688),
(138, .endScan 0x2a190b54bc043cdd091a83275c151052e17a2688),
(137, .endScan 0x35c15120ac97a2688),
(133, .endScan 0x35c15120a597a2688)]),
(162, .layer 0x28c60cf032d6a2688 0x1d0c86619425eea150418caf12ca42861572f0c8a4621 [(140, .endScan 0x30b08d468cd6a2688),
(137, .endScan 0x352068e0b8d6a2688),
(133, .endScan 0x4d7086839d6a2688)]),
(148, .layer 0x28cb5135119662688 0x12f0ca42861572f0c8a4621 []),
(146, .layer 0x5d30ae51896a2688 0x0 [(140, .endScan 0x28d06ba82e16a2688),
(137, .endScan 0x30d6e1150616e2688),
(133, .endScan 0x5c70b251996a2688)]),
(140, .layer 0x28d28cf03296a2688 0x0 []),
(138, .layer 0x303651a8d196a2688 0x0 [(133, .endScan 0x303651a8d196a2688)]),
(134, .layer 0x5d251b03596a2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d560_515_296_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [560])) ++ [515]) ++ [296]) t_d560_515_296 = true := by
  simp only [t_d560_515_296, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d560_515_290 : Tree := .layer 0x0 0x786521430ab97864523109e1950c842ea5e1950c842f0ca86421752f0ca86403786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c84210c861d94262e9d50418caf0ca428615730ec8a4621 [(268, .layer 0x210542045ba5c302e16a2688 0x43cb290a1855cbc322918850f2ca86421752f0ca864218796543210ba9786543201c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(161, .endScan 0x10c861ea55825e2e805508da86430f52ac12f17402a864d87a96543210ba9786543201c3d4b2a19085d4bc32a1900e89b5810ce9662688),
(146, .endScan 0x843217a9560978ba1045263c2190bd4ab04bc5d08229b16e1709287896a2688),
(145, .endScan 0x946d4519c25a89a21ac035a1e84b5134405ba5c307096a2688),
(138, .endScan 0x32a18954bc043dd4990a82375a05c86721662688),
(137, .endScan 0x32990a4d3c043d5c918a83245ba5c303196a2688),
(134, .endScan 0x251b5141ce16a2688),
(133, .endScan 0x5ba5c302e16a2688)]),
(265, .layer 0xa104c2075a18d0c1716a2688 0x4321987560987ba1054326a190cc3ab04c3dd082a1b144321987560987ba1054362c3cb290a1855cbc322918850f2ca86421752f0ca864218796543210ba9786543201c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(161, .endScan 0x2190d4c3ab04c3dd082a19350c86a61d58261ee84150d8b0f52ca86421752f0ca8640387a96543210ba9786543201c3d4b2a19085d4bc32a1900e898ab860ec662688),
(145, .endScan 0x12864350eac130f7420a864d94321a87560987ba1054362c3d4b290a1855cbc3229180c69aea450cc6a2688),
(140, .endScan 0x35a06860b996a2688),
(133, .endScan 0x35a18d0c1716a2688)]),
(261, .layer 0x810542065175c0e05c6a2688 0x864330eac130f7420a84c72190cc3ab04c3dd082a11b44321987560987ba1054263c3cb290a1855cbc322918850f2ca86421752f0ca864218796543210ba9786543201c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(161, .endScan 0x2190d4c3ab04c3dd082a131e1ea5950c842ea5e1950c8070f52ca86421752f0ca8640387a96543210ba9786543201c3d4b2a19085d4bc32a1900e0b8ab860ec662688),
(145, .endScan 0x10f52ca42861572f0c8a460394321a87560987ba1054236c3d4b290a1855cbc3229180e61aea0d0cc6a2688),
(140, .endScan 0x5ba5c302cc6a2688),
(137, .endScan 0x4a190d43ab04c3dd082a131e5175c0e05c6a2688)]),
(161, .layer 0x2898eb0219d662688 0x12f0ca86421752f0ca864039786543210ba9786543201cbc32a19085d4bc32a1900e5e1950c842ea5e1950c8072f0ca86421752f0ca86403 []),
(146, .layer 0x2e15e1250716a2688 0x4bc3290a1855cbc322918865e194850c2ae5e19148c432f0ca42861572f0c8a4621 []),
(145, .layer 0x25175c0e0e16a2688 0x4bc3290a1855cbc3229180e5e194850c2ae5e19148c072f0ca42861572f0c8a4603 []),
(140, .layer 0x5ba5c302e16a2688 0x0 []),
(138, .layer 0x35a40d20af16a2688 0x0 [(133, .endScan 0x25076168ce16a2688)]),
(137, .layer 0x25175c0e0636a2688 0x0 [(134, .endScan 0x25175c3030b6a2688)]),
(134, .layer 0x25175c302e16a2688 0x0 []),
(133, .layer 0x25175c0e05c6a2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d560_515_290_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [560])) ++ [515]) ++ [290]) t_d560_515_290 = true := by
  simp only [t_d560_515_290, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d560_515_268 : Tree := .layer 0x0 0x10eca428615730ec8a46213c32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 [(138, .layer 0x69683b314c6a2688 0x0 [(133, .endScan 0x69683b314c6a2688)])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d560_515_268_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [560])) ++ [515]) ++ [268]) t_d560_515_268 = true := by
  simp only [t_d560_515_268, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d560_515_266 : Tree := .layer 0x0 0x786543210ba9786543210bc32a19085d4bc32a1900de1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543201bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86403786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842 [(261, .layer 0x81054206e940a766216a2688 0x12f0ca428615730ec8a460343cb2a19085d4bc32a190861e5950c842ea5e1950c8070f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a1900e1e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543201c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(137, .endScan 0x32a190d4c3843dd4988132a6e940a766216a2688)]),
(137, .layer 0x2e940a7660c6a2688 0x12f0ca86421752f0ca86403 []),
(134, .layer 0x35940c6b0738a2688 0x0 []),
(133, .layer 0x2e940a766216a2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d560_515_266_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [560])) ++ [515]) ++ [266]) t_d560_515_266 = true := by
  simp only [t_d560_515_266, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d560_515 : Tree := .layer 0x0 0x1d94850c2ae61d9148c423b290a1855cc3b2291885d94850c2ae61d9148c4232ba19085d44bb2a1908595d0c842ea25d950c842cae864217512eca86421 [(296, t_d560_515_296), (290, t_d560_515_290), (268, t_d560_515_268), (266, t_d560_515_266)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d560_515_ok : valid 3 ((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [560])) ++ [515]) t_d560_515 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_d560_515_296_ok, t_d560_515_290_ok, t_d560_515_268_ok, t_d560_515_266_ok, Bool.and_self]

private def t_d560_296_276 : Tree := .layer 0x0 0x10cea428615730ec8a4621843576120b89a73456210c21abb0905c4d39a2b108610d5d8482e269cd158842768543210ba9786543210bb42a19085d4bc32a19085da150c842ea5e1950c843086aec2417134e68ac421 [(162, .layer 0x0 0x9821567340a89b72546310c4a1abb0905c4d39a2b100e250d5d8482e269cd158842 [(145, .endScan 0x544a1abb0905c4d39a2b100e603174688dae2688)]),
(131, .layer 0x5d3523511a2e2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d560_296_276_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [560])) ++ [296]) ++ [276]) t_d560_296_276 = true := by
  simp only [t_d560_296_276, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d560_296_274 : Tree := .layer 0x0 0x421abb0905c4d39a2b0904843576120b89a73456120c21abb0905c4d39a2b090610d5d8482e269cd158483086aec2417134e68ac241843576120b89a734561208ed0a86421752f0ca86403768543210ba9786543210bb42a19085d4bc32a19085da150c842ea5e1950c843086aec2417134e68ac241 [(162, .layer 0x0 0x8943576120b89a73456120c4a1abb0905c4d39a2b0904 [(148, .endScan 0x151286aec2417134e68ac241),
(145, .endScan 0x4c521abb0905c4d39a2b0906e106701ab52e2688),
(133, .endScan 0x30d6068598d2e2688)]),
(161, .layer 0x35c20ad08752e2688 0x44a1abb0905c4d39a2b0906250d5d8482e269cd1584831286aec2417134e68ac241 [(134, .endScan 0x4d68d8429d2e2688)]),
(134, .layer 0x0 0x0 []),
(133, .layer 0x35c20ad51312e2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d560_296_274_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [560])) ++ [296]) ++ [274]) t_d560_296_274 = true := by
  simp only [t_d560_296_274, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d560_296_262 : Tree := .layer 0x0 0x768543210ba9786543201bb42a19085d4bc32a19085da150c842ea5e1950c842ed0a86421752f0ca86421 [(162, .layer 0x0 0xa426930ce10f57224a60c9543219876087ba95312064aa190cc3b043dd4a9893204ed12a42861572f0c8a4621 [(145, .endScan 0x4aa190d43b043dd4a98932075c1090578d2e2688)]),
(161, .layer 0x28d20bb02d52e2688 0x543128976087ba93512046aa18944bb043dd49a908234ed12a42861572f0c8a4603 [(146, .endScan 0x4aa189453b043dd49a9082365c30a862cd8e2688)]),
(148, .layer 0x0 0x0 [(138, .endScan 0x0),
(137, .endScan 0x28cb51a86618e2688),
(131, .endScan 0x2e035328cd18e2688)]),
(146, .layer 0x0 0xa642912ce10f572426a8c1 [(137, .endScan 0x30d6e0a82e18e2688),
(133, .endScan 0x30d6e1282998e2688)]),
(145, .layer 0x35c15120af12e2688 0x0 [(140, .endScan 0x28d05da86a12e2688),
(138, .endScan 0x30d50b287a12e2688)]),
(140, .layer 0x0 0xa642930ce10f572426a0c9 []),
(138, .layer 0x0 0x0 [(133, .endScan 0x35c1510539c2e2688)]),
(137, .layer 0x35c15120af12e2688 0x0 []),
(133, .layer 0x35c15120a732e2688 0x0 []),
(131, .layer 0x35c15120a5e2e2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d560_296_262_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [560])) ++ [296]) ++ [262]) t_d560_296_262 = true := by
  simp only [t_d560_296_262, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d560_296_259 : Tree := .layer 0x0 0x3b42a19085d4bc32a19085da150c842ea5e1950c842ed0a86421752f0ca86421 [(162, .layer 0x28c60cf032d4e2688 0x543219876087ba95310642aa190cc3b043dd4a9881324ed12a42861572f0c8a4621 [(145, .endScan 0x4aa190d43b043dd4a98813268c60cf094d4e2688),
(133, .endScan 0x4d7086839d4e2688)]),
(148, .layer 0x28cb51351192e2688 0xed30a42861572f0c8a4621 []),
(146, .layer 0x5d30ae51894e2688 0x0 [(140, .endScan 0x28d06ba82e14e2688),
(137, .endScan 0x4d68cf50614e2688),
(133, .endScan 0x5c70b251994e2688)]),
(140, .layer 0x28d28cf03294e2688 0x0 []),
(138, .layer 0x303651a8d194e2688 0x0 [(133, .endScan 0x303651a8d194e2688)]),
(134, .layer 0x5d251b03594e2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d560_296_259_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [560])) ++ [296]) ++ [259]) t_d560_296_259 = true := by
  simp only [t_d560_296_259, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d560_296_162 : Tree := .layer 0x0 0xcf0a42861572f0c8a4621 [(145, .layer 0x4d70868cd1ae2688 0xc86432b0e0f3750a28064d []),
(140, .layer 0x0 0x0 []),
(137, .layer 0x2c186870ad1ae2688 0x0 []),
(133, .layer 0x4d70868393ae2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d560_296_162_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [560])) ++ [296]) ++ [162]) t_d560_296_162 = true := by
  simp only [t_d560_296_162, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d560_296_148 : Tree := .layer 0x0 0x219d4850c2ae5e19148c430cea42861572f0c8a4621 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d560_296_148_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [560])) ++ [296]) ++ [148]) t_d560_296_148 = true := by
  simp only [t_d560_296_148, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d560_296_146 : Tree := .layer 0x0 0x0 [(140, .layer 0x0 0x0 []),
(137, .layer 0x30d6e11505c2e2688 0x0 []),
(133, .layer 0x5c70b251932e2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d560_296_146_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [560])) ++ [296]) ++ [146]) t_d560_296_146 = true := by
  simp only [t_d560_296_146, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d560_296_140 : Tree := .layer 0x0 0x0 [(131, .layer 0x5d28cf03622e2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d560_296_140_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [560])) ++ [296]) ++ [140]) t_d560_296_140 = true := by
  simp only [t_d560_296_140, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d560_296_138 : Tree := .layer 0x0 0x0 [(133, .layer 0x303651a8d132e2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d560_296_138_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [560])) ++ [296]) ++ [138]) t_d560_296_138 = true := by
  simp only [t_d560_296_138, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d560_296_134 : Tree := .layer 0x0 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d560_296_134_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [560])) ++ [296]) ++ [134]) t_d560_296_134 = true := by
  simp only [t_d560_296_134, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d560_296_131 : Tree := .layer 0x0 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d560_296_131_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [560])) ++ [296]) ++ [131]) t_d560_296_131 = true := by
  simp only [t_d560_296_131, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d560_296 : Tree := .layer 0x0 0x33aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca864210 [(276, t_d560_296_276), (274, t_d560_296_274), (262, t_d560_296_262), (259, t_d560_296_259), (162, t_d560_296_162), (148, t_d560_296_148), (146, t_d560_296_146), (140, t_d560_296_140), (138, t_d560_296_138), (134, t_d560_296_134), (131, t_d560_296_131)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d560_296_ok : valid 3 ((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [560])) ++ [296]) t_d560_296 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_d560_296_276_ok, t_d560_296_274_ok, t_d560_296_262_ok, t_d560_296_259_ok, t_d560_296_162_ok, t_d560_296_148_ok, t_d560_296_146_ok, t_d560_296_140_ok, t_d560_296_138_ok, t_d560_296_134_ok, t_d560_296_131_ok, Bool.and_self]

private def t_d560_290_273 : Tree := .layer 0x0 0x219d4850c2ae61d9148c070cea428615730ec8a460310cea428615730ec8a4603867521430ab98764523019da150c842ea5e1950c842ed0a86421752f0ca86403768543210ba9786543210bb42a19085d4bc32a19085da150c842ea5e1950c84286430aec11374ea28064d [(161, .layer 0x28970d0e6152e2688 0xa864330ec10f752a2084c7543219876087ba95104362950c8661d821eea544118caed30a86421752f0ca86403 [(140, .endScan 0x20b85d3308d2e2688)]),
(140, .layer 0x5ba5c307112e2688 0x0 [(131, .endScan 0x5ba5c307112e2688)]),
(138, .layer 0x5a32d308e92e2688 0x0 [(133, .endScan 0x5a32d309592e2688)]),
(137, .layer 0x25175c0e1132e2688 0x0 [(134, .endScan 0x35b80b1098b2e2688)]),
(131, .layer 0x25175c0e0e22e2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d560_290_273_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [560])) ++ [290]) ++ [273]) t_d560_290_273 = true := by
  simp only [t_d560_290_273, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d560_290_268 : Tree := .layer 0x0 0x3b4290a1855cbc32291884ed0a86421752f0ca86421768543210ba9786543201bb42a19085d4bc32a19085da150c842ea5e1950c842ed0a86421752f0ca86421 [(161, .layer 0x289b5810ccd2e2688 0x523148976087ab915230649da6150c842ea5e1950c806ed30a86421752f0ca86403 [(138, .endScan 0x30168d3328d8e2688)]),
(146, .layer 0x0 0x0 [(137, .endScan 0x2e160da88992e2688),
(133, .endScan 0x2e160da86a12e2688)]),
(145, .layer 0x5ba5c307112e2688 0x0 [(138, .endScan 0x35806b43ca12e2688),
(134, .endScan 0x251b51466a12e2688)]),
(138, .layer 0x0 0xa862530ce10f752642a08d []),
(137, .layer 0x5ba5c303132e2688 0xa642912ce10f572462a0c9 []),
(134, .layer 0x0 0x0 []),
(133, .layer 0x5ba5c302d42e2688 0x0 []),
(131, .layer 0x5ba5c302e22e2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d560_290_268_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [560])) ++ [290]) ++ [268]) t_d560_290_268 = true := by
  simp only [t_d560_290_268, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d560_290_265 : Tree := .layer 0x0 0x3b4290a1855cbc32291884ed0a86421752f0ca86421768543210ba9786543201bb42a19085d4bc32a19085da150c842ea5e1950c842ed0a86421752f0ca86421 [(161, .layer 0x30a58d641952e2688 0xa864330ec10f752a2064c9543219876087ba95103642bb4c2a19085d4bc32a1900dda6150c842ea5e1950c806ed30a86421752f0ca86403 []),
(146, .layer 0x2e15e1251912e2688 0xed30a42861572f0c8a4621 [(133, .endScan 0x26d40b151992e2688)]),
(145, .layer 0x5a32c660e98e2688 0x150c4a259c21eea4c05518aed30a42861572f0c8a4603 [(134, .endScan 0x5a32c707618e2688)]),
(140, .layer 0x251a8c70b132e2688 0x0 [(131, .endScan 0x251a8c70b132e2688)]),
(138, .layer 0x35a18c60b942e2688 0xa862530ce10f752602a48d []),
(134, .layer 0x35a18d20b912e2688 0x0 []),
(133, .layer 0x5875d061532e2688 0x0 []),
(131, .layer 0x35a18d0c1722e2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d560_290_265_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [560])) ++ [290]) ++ [265]) t_d560_290_265 = true := by
  simp only [t_d560_290_265, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d560_290_261 : Tree := .layer 0x0 0x3b4290a1855cbc32291884ed0a86421752f0ca86421768543210ba9786543201bb42a19085d4bc32a19085da150c842ea5e1950c842ed0a86421752f0ca86421 [(161, .layer 0x28d58c641952e2688 0xa864330ec10f752a204c877698543210ba9786543201bb4c2a19085d4bc32a1900dda6150c842ea5e1950c806ed30a86421752f0ca86403 []),
(146, .layer 0x26d40b150f12e2688 0xed30a42861572f0c8a4621 [(137, .endScan 0x26d40b151992e2688)]),
(145, .layer 0x25175c0e0d18e2688 0x3b4c290a1855cbc3229180ced30a42861572f0c8a4603 [(138, .endScan 0x5a32c707618e2688)]),
(140, .layer 0x5ba5c302d18e2688 0x0 [(131, .endScan 0x5ba5c302d18e2688)]),
(138, .layer 0x35b82120af12e2688 0x0 []),
(137, .layer 0x25175c0e0538e2688 0xa642912ce10f572402a6c9 []),
(134, .layer 0x35b80b102f18e2688 0x0 []),
(131, .layer 0x25175c0e05a8e2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d560_290_261_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [560])) ++ [290]) ++ [261]) t_d560_290_261 = true := by
  simp only [t_d560_290_261, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d560_290_161 : Tree := .layer 0x0 0x10cea86421752f0ca86403867543210ba9786543201c33aa19085d4bc32a1900e19d50c842ea5e1950c8070cea86421752f0ca86403 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d560_290_161_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [560])) ++ [290]) ++ [161]) t_d560_290_161 = true := by
  simp only [t_d560_290_161, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d560_290_146 : Tree := .layer 0x0 0x433a90a1855cbc3229188619d4850c2ae5e19148c430cea42861572f0c8a4621 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d560_290_146_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [560])) ++ [290]) ++ [146]) t_d560_290_146 = true := by
  simp only [t_d560_290_146, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d560_290_145 : Tree := .layer 0x0 0x433a90a1855cbc3229180e19d4850c2ae5e19148c070cea42861572f0c8a4603 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d560_290_145_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [560])) ++ [290]) ++ [145]) t_d560_290_145 = true := by
  simp only [t_d560_290_145, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d560_290_140 : Tree := .layer 0x0 0x0 [(131, .layer 0x5ba5c302e22e2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d560_290_140_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [560])) ++ [290]) ++ [140]) t_d560_290_140 = true := by
  simp only [t_d560_290_140, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d560_290_138 : Tree := .layer 0x0 0x0 [(133, .layer 0x35a44190cec2e2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d560_290_138_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [560])) ++ [290]) ++ [138]) t_d560_290_138 = true := by
  simp only [t_d560_290_138, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d560_290_137 : Tree := .layer 0x0 0x0 [(134, .layer 0x35b80b103316e2688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d560_290_137_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [560])) ++ [290]) ++ [137]) t_d560_290_137 = true := by
  simp only [t_d560_290_137, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d560_290_134 : Tree := .layer 0x0 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d560_290_134_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [560])) ++ [290]) ++ [134]) t_d560_290_134 = true := by
  simp only [t_d560_290_134, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d560_290_133 : Tree := .layer 0x0 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d560_290_133_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [560])) ++ [290]) ++ [133]) t_d560_290_133 = true := by
  simp only [t_d560_290_133, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d560_290_131 : Tree := .layer 0x0 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d560_290_131_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [560])) ++ [290]) ++ [131]) t_d560_290_131 = true := by
  simp only [t_d560_290_131, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d560_290 : Tree := .layer 0x0 0x67521430ab978645231099d50c842ea5e1950c842cea86421752f0ca8640367543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c8420cea428615730ec8a4621 [(273, t_d560_290_273), (268, t_d560_290_268), (265, t_d560_290_265), (261, t_d560_290_261), (161, t_d560_290_161), (146, t_d560_290_146), (145, t_d560_290_145), (140, t_d560_290_140), (138, t_d560_290_138), (137, t_d560_290_137), (134, t_d560_290_134), (133, t_d560_290_133), (131, t_d560_290_131)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d560_290_ok : valid 3 ((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [560])) ++ [290]) t_d560_290 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_d560_290_273_ok, t_d560_290_268_ok, t_d560_290_265_ok, t_d560_290_261_ok, t_d560_290_161_ok, t_d560_290_146_ok, t_d560_290_145_ok, t_d560_290_140_ok, t_d560_290_138_ok, t_d560_290_137_ok, t_d560_290_134_ok, t_d560_290_133_ok, t_d560_290_131_ok, Bool.and_self]

private def t_d560_268 : Tree := .layer 0x0 0x1d94850c2ae61d9148c4267543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842 [(259, .layer 0x0 0x10eca428615730ec8a46213b42a19085d4bc32a19085da150c842ea5e1950c842ed0a86421752f0ca86421768543210ba9786543210bb42a19085d4bc32a19085da150c842ea5e1950c842ed0a86421752f0ca86421 [(138, .layer 0x69683b314c4e2688 0xa864330ec10f7526420ca9 [])]),
(138, .layer 0x0 0x0 [(133, .layer 0x69683b31518e2688 0x0 [])]),
(131, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d560_268_ok : valid 3 ((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [560])) ++ [268]) t_d560_268 = true := by
  simp only [t_d560_268, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d560_266 : Tree := .layer 0x0 0x67543210ba9786543210b3aa19085d4bc32a1900d9d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543201b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8640367543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842 [(261, .layer 0x0 0x10cea428615730ec8a46033b42a19085d4bc32a19085da150c842ea5e1950c806ed0a86421752f0ca86421768543210ba9786543210bb42a19085d4bc32a1900dda150c842ea5e1950c842ed0a86421752f0ca86421768543210ba9786543201bb42a19085d4bc32a19085da150c842ea5e1950c842ed0a86421752f0ca86421 [(137, .layer 0x2ed40a626342e2688 0xa864330ec10f7526204ca9 []),
(131, .layer 0x2ed40a626262e2688 0x0 [])]),
(137, .layer 0x0 0x10cea86421752f0ca86403 []),
(134, .layer 0x0 0x0 []),
(133, .layer 0x0 0x0 []),
(131, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d560_266_ok : valid 3 ((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [560])) ++ [266]) t_d560_266 = true := by
  simp only [t_d560_266, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d560_259 : Tree := .layer 0x0 0x19d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca86421 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d560_259_ok : valid 3 ((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [560])) ++ [259]) t_d560_259 = true := by
  simp only [t_d560_259, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d560 : Tree := .layer 0x0 0x194850c2ae61d9148c423290a1855cc3b229188594850c2ae61d9148c422b219085d44bb2a19085590c842ea25d950c842ac864217512eca864213290a1855cc3b22918850d94482e6a1d0d5848286ca2417350e86ac421 [(515, t_d560_515), (296, t_d560_296), (290, t_d560_290), (268, t_d560_268), (266, t_d560_266), (259, t_d560_259)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d560_ok : valid 4 (((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [560])) t_d560 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_d560_515_ok, t_d560_296_ok, t_d560_290_ok, t_d560_268_ok, t_d560_266_ok, t_d560_259_ok, Bool.and_self]

private def t_d552_532 : Tree := .layer 0x0 0x1d58850c2ae61d9148c42e86ca2417350e68ac42174365120b9a873456210ba1b28905cd439a2b1084cae864217512eca8642165743210ba8976543210b2ba19085d44bb2a1908595d0c842ea25d950c842e86ca2417350e68ac421 [(290, .layer 0x0 0x10e42ac6815370e4a8c621872156340a9b872546310bc21b28905cd3c1a2b100de10d94482e69e0d158842f086ca241734f068ac4210f0ca86421752f0ca86421786543210ba9786543201bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421872156340a9b872546310bc21b28905cd439a2b100de10d94482e6a1cd158842 [(273, .layer 0xa104c206dc062e0d5191a688 0x12f086ca2417350e68ac4039785621430ab9876452301cbc21b28905cd439a2b100e5e10d94482e6a1cd1588072f086ca2417350e68ac4039784365120b9a873456201a1e5950c842ea5e1950c8430f2ca86421752f0ca864038796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8432f086ca2417350e68ac403 [(161, .endScan 0x2a61c8558d02a6e1c9518c4334f086ca2417350e68ac4039a784365120b9a873456201b2a190d4c3843dd4a882319469452d41a999a688),
(131, .endScan 0x2dc062e0d5191a688)]),
(161, .layer 0x69452d183599a688 0x9786543210ba9786543201cbc32a19085d4bc32a1900e5e1950c842ea5e1950c8072f0ca86421752f0ca86403 []),
(146, .layer 0x0 0x4bc21b28905cd3c1a2b10865e10d94482e69e0d1588432f086ca241734f068ac421 []),
(145, .layer 0x289ae230ad485a688 0x4bc21b28905cd3c1a2b100e5e10d94482e69e0d1588072f086ca241734f068ac403 []),
(131, .layer 0x289ae23095a85a688 0x0 [])]),
(259, .layer 0x0 0xf0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d552_532_ok : valid 3 ((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [552])) ++ [532]) t_d552_532 = true := by
  simp only [t_d552_532, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d552_530 : Tree := .layer 0x0 0x74365120b9a8734561208e86ca2417350e68ac24174365120b9a873456120ba1b28905cd439a2b0905d0d94482e6a1cd158482e86ca2417350e68ac241195d0c842ea25d950c842cae864217512eca8640365743210ba8976543210b2ba19085d44bb2a1908595d0c842ea25d950c842e86ca2417350e68ac241 [(290, .layer 0x0 0x784365120b9a783456120bc21b28905cd3c1a2b0905e10d94482e69e0d1584821e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842784365120b9a873456120bc21b28905cd439a2b0904 [(276, .layer 0x0 0x25e10d94482e6a1cd1584832acf0428615712ec8a46219567821430ab8976452310cbc21b28905cd439a2b09065e10d94482e6a1cd1584832f086ca2417350e68ac2419784365120b9a873456120a1e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8432f086ca2417350e68ac241 [(161, .endScan 0x152ca42f06815172e4a8c2619a784365120b9a873456120cd3c21b28905cd439a2b09046115d3162d85a688)]),
(273, .layer 0x610582075c20d602d585a688 0x250c4a1d58262e9c514c18a943128756098ba71453062c3ca1b28905cd3c1a2b09061e50d94482e69e0d1584830f286ca241734f068ac241943128756098ba71453062a1e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f286ca2417350e68ac241 [(161, .endScan 0x9a43128756098ba71453062cc3d21b28905cd3c1a2b090661e90d94482e69e0d15848234a0b506d4cad344069a82d41a995a688),
(133, .endScan 0x35c20d6029d85a688)]),
(261, .layer 0x4104c206e1a50d097185a688 0x43ca1b28905cd3c1a2b09061e50d94482e69e0d1584830f286ca241734f068ac24110f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(161, .endScan 0x1950c86a61c21eea5440990f30f486ca241734f068ac241987a4365120b9a783456120c3cd21b28905cd3c1a2b09046ba0ad41a985a688),
(148, .endScan 0x6176a1511c30b4d1087a94365120b9a783456120c3d4a1b28905cd3c1a2b09070bb50a88e185a688),
(145, .endScan 0xca642934f010f572402a8c7987a4365120b9a783456120cc3d21b28905cd3c1a2b0906e1a50d0ba185a688),
(134, .endScan 0x2cb80d84a9985a688),
(131, .endScan 0x2e1a50d097185a688)]),
(161, .layer 0x69ad0d423585a688 0x43ca1b28905cd3c1a2b09061e50d94482e69e0d158482f1286ca241734f068ac241 [(134, .endScan 0x9adda109d85a688)]),
(148, .layer 0x0 0x4bc21b28905cd3c1a2b09065e10d94482e69e0d1584832f086ca241734f068ac241 []),
(145, .layer 0x2e1a50d0a7485a688 0x21e50d94482e69e0d1584830f286ca241734f068ac241 [(134, .endScan 0x2cb80d8529c85a688)]),
(134, .layer 0x0 0x0 []),
(133, .layer 0x2e1a50d097185a688 0x0 []),
(131, .layer 0x2e1a50d094e85a688 0x0 [])]),
(289, .layer 0x0 0x3c21b28905cd3c1a2b0905e10d94482e69e0d158482f086ca241734f068ac2413c21b28905cd3c1a2b0905e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca864213c21b28905cd439a2b0905e10d94482e6a1cd158482f086ca2417350e68ac241 [(262, .layer 0xa104c2068ba41b0a5385a688 0x43ca1b28905cd3c1a2b09061e50d94482e69e0d1584830f286ca241734f068ac24143ca1b28905cd3c1a2b09061e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(145, .endScan 0x87a94365120b9a783456120c3d4a1b28905cd3c1a2b0907417616868991a688),
(133, .endScan 0x28ba41b0a8b85a688),
(131, .endScan 0x28ba41b0a5385a688)]),
(145, .layer 0x34c28b8d0d191a688 0x4bc21b28905cd3c1a2b09065e10d94482e69e0d1584832f086ca241734f068ac241 []),
(134, .layer 0x28ba41b0a5385a688 0x0 []),
(133, .layer 0x2e98511a17185a688 0x0 []),
(131, .layer 0x2e98511a14e85a688 0x0 [])]),
(262, .layer 0x0 0x21d0d94482e6a1cd158482786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 [(133, .layer 0x34a3097581165a688 0x0 [])]),
(261, .layer 0x0 0xf0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 [(131, .layer 0x2e98511a82e25a688 0x0 [])])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d552_530_ok : valid 3 ((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [552])) ++ [530]) t_d552_530 = true := by
  simp only [t_d552_530, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d552_518_290 : Tree := .layer 0x0 0x1e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c84264290eac13156e24a60c943218765098ba75312064a190c3b284c5d3a9893204caf0428615712ec8a4621 [(273, .layer 0x61048206e9821688f185a688 0x21e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c843086432eca13174ea624c81 [(161, .endScan 0x21d0c4a699425eea0d44811b0e862534ca12f7506a4208d654321a987087ba95104632c3b2cd10a1855bcc3229180c69aaa047a985a688),
(148, .endScan 0x168cb0c2570c2d3442c1ae18356185a688410b9a4d2b04bd45891aa306d196184ae185a688),
(146, .endScan 0xca862552f010f752802a46d654312a978087ba94015362c3990a4d2b04bd5c109aa30469aa1740e985a688),
(140, .endScan 0x43990a54ab04bd5c109a83275c05d286a185a688),
(138, .endScan 0x42190bd4ab04bc5d091a8326e1a2130ae985a688),
(137, .endScan 0x2e9821687a185a688),
(133, .endScan 0x2e98216899985a688),
(131, .endScan 0x2e9821688f185a688)]),
(161, .layer 0x6ba2a042f585a688 0x743128965097ba83512046ba18944b284bdd41a908234ecb124286156f30c8a4603 [(146, .endScan 0x4ba189453284bdd41a90823751321842cd95a688)]),
(148, .layer 0x0 0x42e6912ac12f516246a8c1 [(137, .endScan 0x351b512868c85a688),
(131, .endScan 0x2d19618195c85a688)]),
(146, .layer 0x0 0xe642912ac12f570426a8c1 [(137, .endScan 0x69aa1740cd85a688),
(133, .endScan 0x34c2a141ce585a688)]),
(145, .layer 0x2e9821688f185a688 0x0 [(140, .endScan 0x35c05d286a185a688),
(138, .endScan 0x2e1a2130ae985a688)]),
(140, .layer 0x0 0xe642930ac12f570426a0c9 []),
(138, .layer 0x0 0x8642f30ac12f174246a0c9 []),
(137, .layer 0x2e9821688f185a688 0x0 []),
(133, .layer 0x2e98216887385a688 0x0 []),
(131, .layer 0x2e98216885e85a688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d552_518_290_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [552])) ++ [518]) ++ [290]) t_d552_518_290 = true := by
  simp only [t_d552_518_290, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d552_518_289 : Tree := .layer 0x0 0x1e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca8642143127865098ba73512046a1893c3284c5d39a908234caf0428615712ec8a4603 [(274, .layer 0x6105820741761682d191a688 0x43cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c84308624f2ca13174e6a4208d [(148, .endScan 0x2a190b4d3c043cdd0a02931f41b0b4346991a6883b2c5490a1855bc4b229188741b0b416a991a688),
(145, .endScan 0x1950c4aa5e021eea50414d8a25da858334c8d34404b8ea066a991a688),
(140, .endScan 0x43990a54ab04bd5c109a83244b86ba868991a688),
(138, .endScan 0x3a190c54ab04bc5d091a82374d421462e991a688),
(137, .endScan 0x3417616868991a688),
(133, .endScan 0x3417616829991a688),
(131, .endScan 0x341761682d191a688)]),
(148, .layer 0x2c1a8c70ad191a688 0x0 [(138, .endScan 0x2cc10d4666991a688),
(137, .endScan 0x35190b30acc85a688),
(131, .endScan 0x2c1a8c70ad191a688)]),
(146, .layer 0x2c18e168cd191a688 0xe642912ac12f570426a8c1 [(137, .endScan 0x3417616868c85a688),
(133, .endScan 0x2c18e168c9991a688)]),
(145, .layer 0x34c28b350d185a688 0x0 [(140, .endScan 0x2e1a6150ae185a688),
(138, .endScan 0x69a8d686a185a688)]),
(140, .layer 0x2e1909682f485a688 0xe642930ac12f570426a0c9 []),
(138, .layer 0x2e9820682f495a688 0x0 [(133, .endScan 0x2e98206839c95a688)]),
(137, .layer 0x28b341ae0d185a688 0x0 []),
(133, .layer 0x28b341ae05385a688 0x0 []),
(131, .layer 0x28b341ae05a85a688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d552_518_289_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [552])) ++ [518]) ++ [289]) t_d552_518_289 = true := by
  simp only [t_d552_518_289, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d552_518_276 : Tree := .layer 0x0 0x1e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba97865432108 [(266, .layer 0x0 0x122468f0ac13156e246a8c19658721430ab8976452310c891a3c2b04c55b891aa306448d1e158262adc48d51832cb0e428615712ec8a46219658721430ab8976452310c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 []),
(265, .layer 0xc10482075190b3415985a688 0x9658721430ab897645230192cb0e428615712ec8a46039658721430ab8976452301c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(140, .endScan 0x43990a54ab04bd5c109a83274160d856a985a688),
(138, .endScan 0x2190bc2b5483cc5d09902a375190ba0ae185a688),
(131, .endScan 0x35190b3415985a688)]),
(259, .layer 0x61050206c1b416e21a85a688 0x43cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(146, .endScan 0xca8643530e10f7528420ca7543216a9780879ba1042365c3990a4d2b04bd5c109aa3044bb4031aea85a688),
(145, .endScan 0x2e150d3070d85a68832a18954c3843dd4a1009b2ec1b416e0ca85a688),
(140, .endScan 0x341a5141cea85a688),
(138, .endScan 0x3a190c54ab04bc5d091a83270bb5101ae285a688),
(137, .endScan 0x28bb415622385a688),
(133, .endScan 0x2c1b416e21a85a688)]),
(146, .layer 0x0 0xe642912ac12f570426a8c1 [(137, .endScan 0x51a61a96a585a688),
(133, .endScan 0xd54d7181d85a688)]),
(145, .layer 0x2c1b416e0d185a688 0x0 [(140, .endScan 0x34160da86a985a688),
(138, .endScan 0x2e150d3076185a688)]),
(140, .layer 0x0 0xe642930ac12f570426a0c9 []),
(138, .layer 0x0 0x0 [(133, .endScan 0x30bb5101a9c85a688)]),
(137, .layer 0x28bb415621c85a688 0x0 []),
(133, .layer 0x2c1b416e21385a688 0x0 []),
(131, .layer 0x2c1b416e21a85a688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d552_518_276_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [552])) ++ [518]) ++ [276]) t_d552_518_276 = true := by
  simp only [t_d552_518_276, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d552_518_274 : Tree := .layer 0x0 0x3c32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba978654321086428f0ac13156e426a8c1 [(265, .layer 0x61058207417616c0d185a688 0x8796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(145, .endScan 0x654321a987087ba94103652b2a18954bc043dd481a0932f4a32a308e985a688),
(140, .endScan 0x43990a54ab04bd5c109a83276150b607a185a688),
(138, .endScan 0x42190bd4ab04bc5d091a8236e1a2130ae985a688),
(133, .endScan 0x3417616c09985a688),
(131, .endScan 0x3417616c0d185a688)]),
(261, .layer 0x610582074a36a04a5385a688 0x8796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(145, .endScan 0x654312a987087ba94102365a1892b54bc043cdd01209ab74a36a04a8b85a688),
(140, .endScan 0x43990a54ab04bd5c109a832451b51352a385a688),
(138, .endScan 0x2e1a21302ed85a688),
(137, .endScan 0x34a36a04a8b85a688),
(131, .endScan 0x34a36a04a5385a688)]),
(145, .layer 0x69aaa2e81985a688 0x0 [(140, .endScan 0x2e190b30ae185a688),
(138, .endScan 0x2e1a2130ae985a688)]),
(140, .layer 0x0 0xe642930ac12f570426a0c9 []),
(138, .layer 0x0 0x8642f30ac12f174246a08d []),
(137, .layer 0x69aaa2e21c85a688 0x0 []),
(133, .layer 0x34a32a3035c85a688 0x0 []),
(131, .layer 0x69aaa2e30385a688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d552_518_274_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [552])) ++ [518]) ++ [274]) t_d552_518_274 = true := by
  simp only [t_d552_518_274, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d552_518_273 : Tree := .layer 0x0 0x3c32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19084 [(268, .layer 0xc1048206e19416615c25a688 0x10f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(138, .endScan 0x3a190c54ab04bc5d091a83270a308a1ceca5a688),
(137, .endScan 0x2e1ae8206ac25a688),
(133, .endScan 0x26150d6e11c25a688),
(131, .endScan 0x2e19416615c25a688)]),
(266, .layer 0x61048206e12a1a60ec25a688 0x10f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(140, .endScan 0x43990a54ab04bd5c109a83270d151017aca5a688),
(137, .endScan 0x2e985c046ac25a688),
(133, .endScan 0x2e12a1a615c25a688),
(131, .endScan 0x2e12a1a60ec25a688)]),
(140, .layer 0x51a6a352d485a688 0xe642930ac12f570426a0c9 []),
(138, .layer 0x261aaa2e11c25a688 0x0 [(133, .endScan 0x30b36a20a9c25a688)]),
(137, .layer 0x3097682d0d425a688 0x0 []),
(133, .layer 0x3417612d81325a688 0x0 []),
(131, .layer 0x3417612d81a25a688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d552_518_273_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [552])) ++ [518]) ++ [273]) t_d552_518_273 = true := by
  simp only [t_d552_518_273, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d552_518_268 : Tree := .layer 0x0 0x3c32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c84264290eac13156e426a0c9 [(138, .layer 0x0 0x8642f30ac12f174246a0c9 []),
(137, .layer 0x3517581419985a688 0x0 []),
(133, .layer 0x2d19683406b85a688 0x0 []),
(131, .layer 0x3517581407385a688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d552_518_268_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [552])) ++ [518]) ++ [268]) t_d552_518_268 = true := by
  simp only [t_d552_518_268, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d552_518_266 : Tree := .layer 0x0 0x786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842 [(261, .layer 0x610582070b36a20a5385a688 0x864330eac130f74246a0c943cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(137, .endScan 0x30b36a20a8b85a688)]),
(137, .layer 0x26b82a06b1985a688 0x0 []),
(133, .layer 0x261aaa2e21c85a688 0x0 []),
(131, .layer 0x261aaa2e22385a688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d552_518_266_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [552])) ++ [518]) ++ [266]) t_d552_518_266 = true := by
  simp only [t_d552_518_266, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d552_518_265 : Tree := .layer 0x0 0x786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 [(133, .layer 0x2e98212d83325a688 0x0 []),
(131, .layer 0x2e98212d81e25a688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d552_518_265_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [552])) ++ [518]) ++ [265]) t_d552_518_265 = true := by
  simp only [t_d552_518_265, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d552_518_261 : Tree := .layer 0x0 0xf0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 [(131, .layer 0x261adc2414a65a688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d552_518_261_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [552])) ++ [518]) ++ [261]) t_d552_518_261 = true := by
  simp only [t_d552_518_261, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d552_518_259 : Tree := .layer 0x0 0x1e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d552_518_259_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [552])) ++ [518]) ++ [259]) t_d552_518_259 = true := by
  simp only [t_d552_518_259, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d552_518 : Tree := .layer 0x0 0xcae864217512eca8642165743210ba8976543201b2ba19085d44bb2a1908595d0c842ea25d950c842cae864217512eca86421 [(290, t_d552_518_290), (289, t_d552_518_289), (276, t_d552_518_276), (274, t_d552_518_274), (273, t_d552_518_273), (268, t_d552_518_268), (266, t_d552_518_266), (265, t_d552_518_265), (261, t_d552_518_261), (259, t_d552_518_259)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d552_518_ok : valid 3 ((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [552])) ++ [518]) t_d552_518 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_d552_518_290_ok, t_d552_518_289_ok, t_d552_518_276_ok, t_d552_518_274_ok, t_d552_518_273_ok, t_d552_518_268_ok, t_d552_518_266_ok, t_d552_518_265_ok, t_d552_518_261_ok, t_d552_518_259_ok, Bool.and_self]

private def t_d552_515_290 : Tree := .layer 0x0 0x1e1950c842ea5e1950c842f0ca86421752f0ca86403786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c84243218765098ba75310642a190c3b284c5d3a9881324caf0428615712ec8a4621 [(273, .layer 0x6105420689ad18e11989a688 0x864330eac130f7420a684d2190cc3ab04c3dd0829a314864330eac130f7420a68c52190cc3ab04c3dd0829a3161e5950c842ea5e1950c8430f2ca86421752f0ca864038796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c843086432eca13174ea6204c9 [(148, .endScan 0x8765a921430ab7986452301c3b2d490a1855bcc32291886dc062e0d6189a688),
(140, .endScan 0x289a8cf094989a688),
(137, .endScan 0x2190d4c3ab04c3dd0829a1376828a750e189a688),
(133, .endScan 0x289ad18e11989a688)]),
(261, .layer 0x610542068ba614c07389a688 0x864330eac130f7420a64c9921345687089ab71502364a190cc3ab04c3dd082993244321987560987ba105324690c8661d58261ee8414c9930f2ca86421752f0ca864218796543210ba9786543201c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(148, .endScan 0x8765a921430ab7986452301c3b2d490a1855bcc32291886c19617094b85a688),
(145, .endScan 0x4a190d43ab04c3dd0829932650c86a1d58261ee8414c99370c81b0585ccd34428ba614c18b89a688),
(140, .endScan 0x28bb0a603a389a688)]),
(161, .layer 0x4a72d4681d85a688 0x12f0ca86421752f0ca864039786543210ba9786543201cbc32a19085d4bc32a1900e5e1950c842ea5e1950c8072f0ca86421752f0ca86403 []),
(148, .layer 0x2c19617095985a688 0x1d9660850c2ade619148c06ecb304286156f30c8a4621 []),
(146, .layer 0x2c1ae0e898989a688 0x1d0c495a241e6ea00c5158a [(140, .endScan 0x2dc06b062e189a688),
(133, .endScan 0x2c18e16899989a688)]),
(145, .layer 0x289ad18e11989a688 0x10c85e255825e2e840d518a [(140, .endScan 0x2e190360ae199a688),
(134, .endScan 0x2c18d1b0b1989a688)]),
(140, .layer 0x289a8cf032989a688 0x0 []),
(138, .layer 0x2e0651a0d5989a688 0x8642f30ac12f174206a4c9 []),
(137, .layer 0x289ad18e05c89a688 0x0 [(134, .endScan 0x289ad1b02cc89a688)]),
(134, .layer 0x289ad1b031989a688 0x0 []),
(133, .layer 0x289ad18e06389a688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d552_515_290_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [552])) ++ [515]) ++ [290]) t_d552_515_290 = true := by
  simp only [t_d552_515_290, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d552_515_276 : Tree := .layer 0x0 0x1e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842cb0e428615712ec8a4621 [(146, .layer 0x2c19617415c25a688 0x1d0c495a241e6ea00c5158a [(140, .endScan 0x340a8d60cec25a688),
(133, .endScan 0x289ae23415c29a688)]),
(140, .layer 0x350a0d7581c25a688 0x0 []),
(138, .layer 0x4b86b3581929a688 0x0 [(133, .endScan 0x4b86b3581929a688)]),
(134, .layer 0x5986b3584329a688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d552_515_276_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [552])) ++ [515]) ++ [276]) t_d552_515_276 = true := by
  simp only [t_d552_515_276, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d552_515_274 : Tree := .layer 0x0 0x3c32a19085d4bc32a19085e1950c842ea5e1950c806f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a1900de1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba978654321090c4959e0226e9c0c5158a [(268, .layer 0x6104820751541b085c35a688 0x8796543210ba9786543210c3cb2a19085d4bc32a1900e1e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543201c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(145, .endScan 0x6543129a87087ba91423065c2190bcd2b04bc5d081aa316e1a61682e429a688),
(138, .endScan 0x42190bd4ab04bc5d081a92370a20dac2ec29a688),
(137, .endScan 0x329a094d3c043dd4918a02b751541b08cc35a688),
(134, .endScan 0x2d1a61a035c29a688),
(133, .endScan 0x351541b085c35a688)]),
(261, .layer 0x61058206e980d2d80b29a688 0x8796543210ba9786543210c3cb2a19085d4bc32a1900e1e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543201c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(145, .endScan 0xca8643530e10f7528204ca787a96543210ba9786543201c3d4b2a19085d4bc32a1900ee980d2d06329a688),
(140, .endScan 0x4b86b3580b29a688),
(138, .endScan 0x2e9850c686529a688),
(137, .endScan 0x3a190c54ab04bc5d009a9326e980d2d80b29a688),
(134, .endScan 0x25176a2606329a688)]),
(145, .layer 0x2e980d2d05c29a688 0x4bc32a19085d4bc32a1900e5e1950c842ea5e1950c8072f0ca86421752f0ca86403 []),
(140, .layer 0x4b86b3581929a688 0x0 []),
(138, .layer 0x30d2d0e518c29a688 0x8642f30ac12f174206a48d []),
(137, .layer 0x2e980d2d81929a688 0x0 [(134, .endScan 0x5970d3581929a688)]),
(134, .layer 0x289ae12c18b29a688 0x0 []),
(133, .layer 0x2e980d2d80b29a688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d552_515_274_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [552])) ++ [515]) ++ [274]) t_d552_515_274 = true := by
  simp only [t_d552_515_274, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d552_515_268 : Tree := .layer 0x0 0x3c32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 [(138, .layer 0x5d06ad4c2c25a688 0x0 [(133, .endScan 0x351151b4a1c25a688)]),
(134, .layer 0x5984bb530329a688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d552_515_268_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [552])) ++ [515]) ++ [268]) t_d552_515_268 = true := by
  simp only [t_d552_515_268, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d552_515_266 : Tree := .layer 0x0 0x786543210ba9786543210bc32a19085d4bc32a1900de1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543201bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86403786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842 [(261, .layer 0x610582074176a2584329a688 0x864330eac130f74206a4c94321987560987ba1035264c3cb2a19085d4bc32a190861e5950c842ea5e1950c8070f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a1900e1e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543201c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 []),
(137, .layer 0x30976b0505c29a688 0x12f0ca86421752f0ca86403 []),
(134, .layer 0x2cc28d2cc0b29a688 0x0 []),
(133, .layer 0x34176a2584329a688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d552_515_266_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [552])) ++ [515]) ++ [266]) t_d552_515_266 = true := by
  simp only [t_d552_515_266, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d552_515_262 : Tree := .layer 0x0 0xf0ca86421752f0ca86403786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c806f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a1900de1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543201bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 [(133, .layer 0x289ad83606329a688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d552_515_262_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [552])) ++ [515]) ++ [262]) t_d552_515_262 = true := by
  simp only [t_d552_515_262, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d552_515 : Tree := .layer 0x0 0x65743210ba8976543210b2ba19085d44bb2a1908595d0c842ea25d950c842cae864217512eca86421 [(290, t_d552_515_290), (276, t_d552_515_276), (274, t_d552_515_274), (268, t_d552_515_268), (266, t_d552_515_266), (262, t_d552_515_262)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d552_515_ok : valid 3 ((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [552])) ++ [515]) t_d552_515 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_d552_515_290_ok, t_d552_515_276_ok, t_d552_515_274_ok, t_d552_515_268_ok, t_d552_515_266_ok, t_d552_515_262_ok, Bool.and_self]

private def t_d552_290_273 : Tree := .layer 0x0 0x1da150c842ea5e1950c842ed0a86421752f0ca86403768543210ba9786543210bb42a19085d4bc32a19085da150c842ea5e1950c842a86430ec11752ea28064d [(161, .layer 0x69a8a5a83531a688 0xa864330ec10f752a2084c7543219876087ba95104362950c8661d821eea544118caed30a86421752f0ca86403 [(140, .endScan 0x4b95c308cd31a688)]),
(148, .layer 0x2dc062e0d5431a688 0x4ab3c10a1855bc4b229180e559e0850c2ade259148c072acf04286156f12c8a4603 []),
(146, .layer 0x69a82d583531a688 0x2a1894c33843dd4a00a91b550c4a619c21eea50054d8a [(140, .endScan 0x4b961a88cd31a688)]),
(140, .layer 0x2c1a8cf0b1131a688 0x0 [(131, .endScan 0x2c1a8cf0b1131a688)]),
(138, .layer 0x2c1ae0e8d1131a688 0x0 [(133, .endScan 0x2c1ae0e8ca131a688)]),
(137, .layer 0x2e98214d0f431a688 0x0 [(134, .endScan 0x2e98216878c31a688)]),
(134, .layer 0x2e9821688f131a688 0x0 []),
(133, .layer 0x28ba614c19331a688 0x0 []),
(131, .layer 0x28ba614c19a31a688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d552_290_273_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [552])) ++ [290]) ++ [273]) t_d552_290_273 = true := by
  simp only [t_d552_290_273, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d552_290_268 : Tree := .layer 0x0 0xed0a86421752f0ca86421768543210ba9786543201bb42a19085d4bc32a19085da150c842ea5e1950c842ed0a86421752f0ca86421 [(161, .layer 0x6b01ba60d531a688 0x532148976087ab91523064a990a44bb043d5c8a990325da6150c842ea5e1950c806ed30a86421752f0ca86403 []),
(148, .layer 0x0 0x3b2cc10a1855bcc32291885d9660850c2ade619148c06ecb304286156f30c8a4621 []),
(146, .layer 0x0 0x0 [(137, .endScan 0x3096e1a86a131a688),
(133, .endScan 0x289ae184a9931a688)]),
(145, .layer 0x2c1b0ae8d1131a688 0x0 [(138, .endScan 0x289b07740a931a688),
(134, .endScan 0x2c1b0b4689931a688)]),
(138, .layer 0x0 0xa862530ce10f752642a08d []),
(137, .layer 0x289a8cf035431a688 0xa642912ce10f572462a0c9 []),
(134, .layer 0x0 0x0 []),
(133, .layer 0x289a8cf031531a688 0x0 []),
(131, .layer 0x289a8cf032a31a688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d552_290_268_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [552])) ++ [290]) ++ [268]) t_d552_290_268 = true := by
  simp only [t_d552_290_268, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d552_290_265 : Tree := .layer 0x0 0xed0a86421752f0ca86421768543210ba9786543201bb42a19085d4bc32a19085da150c842ea5e1950c842ed0a86421752f0ca86421 [(161, .layer 0x69ad21a83531a688 0xa864330ec10f752a2064c9543219876087ba95103642bb4c2a19085d4bc32a1900dda6150c842ea5e1950c806ed30a86421752f0ca86403 []),
(148, .layer 0x2c1ae0f095131a688 0x1d9660850c2ade619148c42ecb304286156f30c8a4621 []),
(146, .layer 0x289adc308d131a688 0x0 [(140, .endScan 0x28b9618476131a688),
(133, .endScan 0x289adc3089931a688)]),
(145, .layer 0x2ca30d4e0d431a688 0x150c4a259c21eea4c05518a [(140, .endScan 0x41b506e6ac31a688),
(134, .endScan 0x2e98216878c31a688)]),
(140, .layer 0x28b91c308ec31a688 0x0 [(131, .endScan 0x28b91c308ec31a688)]),
(138, .layer 0x2e840ce899531a688 0xa862530ce10f752602a48d []),
(134, .layer 0x2e9821688f131a688 0x0 []),
(133, .layer 0x2ca30d4e11331a688 0x0 []),
(131, .layer 0x2ca30d4e11a31a688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d552_290_265_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [552])) ++ [290]) ++ [265]) t_d552_290_265 = true := by
  simp only [t_d552_290_265, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d552_290_261 : Tree := .layer 0x0 0xed0a86421752f0ca86421768543210ba9786543201bb42a19085d4bc32a19085da150c842ea5e1950c842ed0a86421752f0ca86421 [(161, .layer 0x6ba0a5a83531a688 0xa864330ec10f752a204c877698543210ba9786543201bb4c2a19085d4bc32a1900dda6150c842ea5e1950c806ed30a86421752f0ca86403 []),
(148, .layer 0x289ae23095171a688 0x3b2cc10a1855bcc32291885d9660850c2ade619148c06ecb304286156f30c8a4621 []),
(146, .layer 0x2e1a50d097131a688 0x0 [(140, .endScan 0x2e1a8684ba131a688),
(137, .endScan 0x30b36a150e131a688)]),
(145, .layer 0x28ba614c19171a688 0x2990a44b3843d5c900aa31c [(140, .endScan 0x2e190360ba171a688),
(138, .endScan 0x361651950cc31a688)]),
(140, .layer 0x28bb0a6039471a688 0xa426912ce10f572042a6c9 []),
(138, .layer 0x2e98216833171a688 0x0 []),
(137, .layer 0x2e98214d07471a688 0xa642912ce10f572402a6c9 []),
(134, .layer 0x28ba616039171a688 0x0 []),
(131, .layer 0x28ba614c07271a688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d552_290_261_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [552])) ++ [290]) ++ [261]) t_d552_290_261 = true := by
  simp only [t_d552_290_261, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d552_290_161 : Tree := .layer 0x0 0x10cea86421752f0ca86403867543210ba9786543201c33aa19085d4bc32a1900e19d50c842ea5e1950c8070cea86421752f0ca86403 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d552_290_161_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [552])) ++ [290]) ++ [161]) t_d552_290_161 = true := by
  simp only [t_d552_290_161, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d552_290_148 : Tree := .layer 0x0 0x32c390a1855bcc32291885961c850c2ade619148c06cb0e4286156f30c8a4621 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d552_290_148_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [552])) ++ [290]) ++ [148]) t_d552_290_148 = true := by
  simp only [t_d552_290_148, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d552_290_146 : Tree := .layer 0x0 0x0 [(140, .layer 0x0 0x0 []),
(137, .layer 0x30b36a1505c31a688 0x0 []),
(133, .layer 0x2898ea2899331a688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d552_290_146_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [552])) ++ [290]) ++ [146]) t_d552_290_146 = true := by
  simp only [t_d552_290_146, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d552_290_145 : Tree := .layer 0x0 0x0 [(140, .layer 0x2e190360af431a688 0x0 []),
(138, .layer 0x3616519505991a688 0x0 []),
(134, .layer 0x2c18d1b0b1331a688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d552_290_145_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [552])) ++ [290]) ++ [145]) t_d552_290_145 = true := by
  simp only [t_d552_290_145, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d552_290_140 : Tree := .layer 0x0 0x0 [(131, .layer 0x2c1a8cf036231a688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d552_290_140_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [552])) ++ [290]) ++ [140]) t_d552_290_140 = true := by
  simp only [t_d552_290_140, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d552_290_138 : Tree := .layer 0x0 0x0 [(133, .layer 0x2e98216833331a688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d552_290_138_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [552])) ++ [290]) ++ [138]) t_d552_290_138 = true := by
  simp only [t_d552_290_138, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d552_290_137 : Tree := .layer 0x0 0x0 [(134, .layer 0x2e9821682f191a688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d552_290_137_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [552])) ++ [290]) ++ [137]) t_d552_290_137 = true := by
  simp only [t_d552_290_137, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d552_290_134 : Tree := .layer 0x0 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d552_290_134_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [552])) ++ [290]) ++ [134]) t_d552_290_134 = true := by
  simp only [t_d552_290_134, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d552_290_133 : Tree := .layer 0x0 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d552_290_133_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [552])) ++ [290]) ++ [133]) t_d552_290_133 = true := by
  simp only [t_d552_290_133, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d552_290_131 : Tree := .layer 0x0 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d552_290_131_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [552])) ++ [290]) ++ [131]) t_d552_290_131 = true := by
  simp only [t_d552_290_131, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d552_290 : Tree := .layer 0x0 0x19d50c842ea5e1950c842cea86421752f0ca8640367543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c8420ace428615712ec8a4621 [(273, t_d552_290_273), (268, t_d552_290_268), (265, t_d552_290_265), (261, t_d552_290_261), (161, t_d552_290_161), (148, t_d552_290_148), (146, t_d552_290_146), (145, t_d552_290_145), (140, t_d552_290_140), (138, t_d552_290_138), (137, t_d552_290_137), (134, t_d552_290_134), (133, t_d552_290_133), (131, t_d552_290_131)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d552_290_ok : valid 3 ((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [552])) ++ [290]) t_d552_290 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_d552_290_273_ok, t_d552_290_268_ok, t_d552_290_265_ok, t_d552_290_261_ok, t_d552_290_161_ok, t_d552_290_148_ok, t_d552_290_146_ok, t_d552_290_145_ok, t_d552_290_140_ok, t_d552_290_138_ok, t_d552_290_137_ok, t_d552_290_134_ok, t_d552_290_133_ok, t_d552_290_131_ok, Bool.and_self]

private def t_d552_276 : Tree := .layer 0x0 0x3ab10a1855c4bb229188475621430ab8976452310b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a19085d58850c2ae25d9148c42eac428615712ec8a4621 [(140, .layer 0x0 0x0 [(131, .layer 0x350a0d7581985a688 0x0 [])]),
(138, .layer 0x0 0x0 [(133, .layer 0x4b86b3581325a688 0x0 [])]),
(131, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d552_276_ok : valid 3 ((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [552])) ++ [276]) t_d552_276 = true := by
  simp only [t_d552_276, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d552_274 : Tree := .layer 0x0 0x33aa19085d4bc32a190859d50c842ea5e1950c806cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a1900d9d50c842ea5e1950c842cea86421752f0ca8642167543210ba97865432108 [(268, .layer 0x0 0x768543210ba9786543210bb42a19085d4bc32a1900dda150c842ea5e1950c842ed0a86421752f0ca86421768543210ba9786543201bb42a19085d4bc32a19085da150c842ea5e1950c842ed0a86421752f0ca86421 [(145, .layer 0x2e1ac0d0a7485a688 0x150c4a25d821eea4508c196a862512ec10f75228640cb []),
(138, .layer 0x0 0xa862530ce10f75264280cb []),
(137, .layer 0x351541b08e985a688 0xa862512ce10f75246280cb []),
(134, .layer 0x0 0x0 []),
(133, .layer 0x351541b086b85a688 0x0 []),
(131, .layer 0x351541b085d85a688 0x0 [])]),
(265, .layer 0x0 0x768543210ba9786543210bb42a19085d4bc32a1900dda150c842ea5e1950c842ed0a86421752f0ca86421768543210ba9786543201bb42a19085d4bc32a19085da150c842ea5e1950c842ed0a86421752f0ca86421 [(145, .layer 0x261adc2205d85a688 0x2a1894c3b043dd4a081932d50c8661d821eea5040d94aed30a86421752f0ca86403 []),
(140, .layer 0x20ba6a350d185a688 0xa862512ce10f75206284cb []),
(138, .layer 0x20b8cc350d585a688 0xa862530ce10f75260284cb []),
(134, .layer 0x261adc1505c85a688 0x0 []),
(133, .layer 0x261adc22a1985a688 0x0 []),
(131, .layer 0x261adc22a0b85a688 0x0 [])]),
(261, .layer 0x0 0x768543210ba9786543210bb42a19085d4bc32a1900dda150c842ea5e1950c842ed0a86421752f0ca86421768543210ba9786543201bb42a19085d4bc32a19085da150c842ea5e1950c842ed0a86421752f0ca86421 [(145, .layer 0x2898e94519465a688 0x2a190cc3b043dd4a081329dda6150c842ea5e1950c806ed30a86421752f0ca86403 []),
(140, .layer 0x4b86b3581165a688 0x0 [(131, .endScan 0x4b86b3581165a688)]),
(138, .layer 0x2898e16c19465a688 0x0 []),
(137, .layer 0x2c1ad1a681165a688 0xa642912ce10f57240286ad []),
(134, .layer 0x25176a2605465a688 0x0 []),
(131, .layer 0x2e980d2d80a65a688 0x0 [])]),
(145, .layer 0x0 0x433aa19085d4bc32a1900e19d50c842ea5e1950c8070cea86421752f0ca86403 []),
(140, .layer 0x0 0x0 [(131, .layer 0x4b86b3581a25a688 0x0 [])]),
(138, .layer 0x0 0x0 [(133, .layer 0x2e9850d417185a688 0x0 [])]),
(137, .layer 0x0 0x0 [(134, .layer 0x5970d3581325a688 0x0 [])]),
(134, .layer 0x0 0x0 []),
(133, .layer 0x0 0x0 []),
(131, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d552_274_ok : valid 3 ((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [552])) ++ [274]) t_d552_274 = true := by
  simp only [t_d552_274, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d552_268 : Tree := .layer 0x0 0x67543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842 [(259, .layer 0x0 0x3b42a19085d4bc32a19085da150c842ea5e1950c842ed0a86421752f0ca86421768543210ba9786543210bb42a19085d4bc32a19085da150c842ea5e1950c842ed0a86421752f0ca86421 [(138, .layer 0x35830354a3465a688 0xa864330ec10f7526420ca9 []),
(134, .layer 0x5984bb530345a688 0x0 [])]),
(138, .layer 0x0 0x0 [(133, .layer 0x351151b4a0b85a688 0x0 [])]),
(134, .layer 0x0 0x0 []),
(131, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d552_268_ok : valid 3 ((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [552])) ++ [268]) t_d552_268 = true := by
  simp only [t_d552_268, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d552_266 : Tree := .layer 0x0 0x67543210ba9786543210b3aa19085d4bc32a1900d9d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543201b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8640367543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842 [(261, .layer 0x0 0x3b42a19085d4bc32a19085da150c842ea5e1950c806ed0a86421752f0ca86421768543210ba9786543210bb42a19085d4bc32a1900dda150c842ea5e1950c842ed0a86421752f0ca86421768543210ba9786543201bb42a19085d4bc32a19085da150c842ea5e1950c842ed0a86421752f0ca86421 [(137, .layer 0x30976b0505465a688 0xa864330ec10f7526204ca9 []),
(134, .layer 0x25176a2621465a688 0x0 []),
(131, .layer 0x34176a2584265a688 0x0 [])]),
(137, .layer 0x0 0x10cea86421752f0ca86403 []),
(134, .layer 0x0 0x0 []),
(133, .layer 0x0 0x0 []),
(131, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d552_266_ok : valid 3 ((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [552])) ++ [266]) t_d552_266 = true := by
  simp only [t_d552_266, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d552_262 : Tree := .layer 0x0 0xcea86421752f0ca8640367543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c806cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a1900d9d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543201b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca86421 [(133, .layer 0x0 0x0 []),
(131, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d552_262_ok : valid 3 ((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [552])) ++ [262]) t_d552_262 = true := by
  simp only [t_d552_262, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d552_259 : Tree := .layer 0x0 0x19d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca86421 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d552_259_ok : valid 3 ((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [552])) ++ [259]) t_d552_259 = true := by
  simp only [t_d552_259, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d552 : Tree := .layer 0x0 0x5643210ba8976543210ab219085d44bb2a19085590c842ea25d950c842ac864217512eca864210 [(532, t_d552_532), (530, t_d552_530), (518, t_d552_518), (515, t_d552_515), (290, t_d552_290), (276, t_d552_276), (274, t_d552_274), (268, t_d552_268), (266, t_d552_266), (262, t_d552_262), (259, t_d552_259)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d552_ok : valid 4 (((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [552])) t_d552 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_d552_532_ok, t_d552_530_ok, t_d552_518_ok, t_d552_515_ok, t_d552_290_ok, t_d552_276_ok, t_d552_274_ok, t_d552_268_ok, t_d552_266_ok, t_d552_262_ok, t_d552_259_ok, Bool.and_self]

private def t_d546_529_289 : Tree := .layer 0x0 0x785621430ab9786452301bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c84286430eca13174ea2084c743218765098ba7510436290c861d94262e9d44118cacb0e864217512eca86403 [(268, .layer 0x21048206c1721a662985a688 0x43cab10a1855cbc3229180e1e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(146, .endScan 0x874312a956097ba84015236c3a18954ab04bdd4200a9b16dd06143ca185a688),
(138, .endScan 0x32990a4d3c043d5c91828b26e13216b1a185a688),
(137, .endScan 0x32a18954bc043dd499028a368d3612d09985a688),
(134, .endScan 0x2c0351b3aa185a688),
(133, .endScan 0x36b00b3509985a688),
(131, .endScan 0x3612d130ad185a688)]),
(146, .layer 0x2dd8406a0f485a688 0x4bc2b10a1855cbc3229180e5e158850c2ae5e19148c072f0ac42861572f0c8a4603 []),
(140, .layer 0x2c160d4e61685a688 0x0 [(131, .endScan 0x341ad980ad185a688)]),
(138, .layer 0x2c16618e61585a688 0x0 [(133, .endScan 0x34a2ec2509985a688)]),
(137, .layer 0x3612912ea1385a688 0x0 [(134, .endScan 0x3612912d0b385a688)]),
(134, .layer 0x2c1661ae61185a688 0x0 []),
(133, .layer 0x34a2ec0ca1385a688 0x0 []),
(131, .layer 0x34166d4815a85a688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d546_529_289_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [546])) ++ [529]) ++ [289]) t_d546_529_289 = true := by
  simp only [t_d546_529_289, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d546_529_268 : Tree := .layer 0x0 0x21d58850c2ae61d9148c070eac428615730ec8a46031e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842 [(259, .layer 0x21058207682d83415a25a688 0x130eac428615730ec8a46039875621430ab987645230190f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(138, .endScan 0x32a190d4c3843dd4990832a45d3097580a65a688),
(137, .endScan 0x32a190d4c3843dd49900b2a68d3612d81a25a688)]),
(138, .layer 0x5d3097581165a688 0x0 [(133, .endScan 0x25c341750a165a688)]),
(137, .layer 0x28d3612d81325a688 0x0 [(134, .endScan 0x341aa16c1a325a688)]),
(131, .layer 0x3682d83415a25a688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d546_529_268_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [546])) ++ [529]) ++ [268]) t_d546_529_268 = true := by
  simp only [t_d546_529_268, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d546_529_266 : Tree := .layer 0x0 0x3c32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842 [(261, .layer 0x410582076a2c83282b25a688 0x9785621430ab9876452301a1e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(137, .endScan 0x32a190d4c3843dd4988132a76b6083216325a688),
(131, .endScan 0x36a2c83581325a688)]),
(137, .layer 0x30b03b3615425a688 0x0 [(134, .endScan 0x4d70d5462525a688)]),
(134, .layer 0x34a2ec2c0d425a688 0x0 []),
(133, .layer 0x36a2c83282b25a688 0x0 []),
(131, .layer 0x3696017415a25a688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d546_529_266_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [546])) ++ [529]) ++ [266]) t_d546_529_266 = true := by
  simp only [t_d546_529_266, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d546_529_265 : Tree := .layer 0x0 0x1e158850c2ae5e19148c06786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842 [(262, .layer 0xa10582068d35c2581165a688 0x9785621430ab9876452301c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(131, .endScan 0x28d35c2581165a688)]),
(134, .layer 0x28d35c2581165a688 0x0 []),
(131, .layer 0x3612912eb0265a688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d546_529_265_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [546])) ++ [529]) ++ [265]) t_d546_529_265 = true := by
  simp only [t_d546_529_265, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d546_529_259 : Tree := .layer 0x0 0x1e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d546_529_259_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [546])) ++ [529]) ++ [259]) t_d546_529_259 = true := by
  simp only [t_d546_529_259, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d546_529 : Tree := .layer 0x0 0x3ab10a1855cc3b229180dd58850c2ae61d9148c061d58850c2ae61d9148c06eac428615730ec8a460332ba19085d44bb2a1908595d0c842ea25d950c842cae864217512eca8640365743210ba8976543210b2ba19085d44bb2a1908595d0c842ea25d950c8428642eca13750ea28064d [(289, t_d546_529_289), (268, t_d546_529_268), (266, t_d546_529_266), (265, t_d546_529_265), (259, t_d546_529_259)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d546_529_ok : valid 3 ((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [546])) ++ [529]) t_d546_529 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_d546_529_289_ok, t_d546_529_268_ok, t_d546_529_266_ok, t_d546_529_265_ok, t_d546_529_259_ok, Bool.and_self]

private def t_d546_524_289 : Tree := .layer 0x0 0x3b2c10a1855bcc32291885e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca8642132147865098ab71523064a190bc3284c5d38a990325961d0c842ea25d950c806cb0e864217512eca86403 [(146, .layer 0x2c170d30ad185a688 0x0 [(137, .endScan 0x2c170d306a985a688),
(133, .endScan 0x2c170d30a9985a688)]),
(145, .layer 0x2c160d4e61199a688 0x0 [(138, .endScan 0x5d36a03aa185a688),
(134, .endScan 0x4d76a056a185a688)]),
(138, .layer 0x2c176810ccd85a688 0xe862530ac12f750642a08d []),
(137, .layer 0x2c1769420ce85a688 0xe642912ac12f570462a0c9 []),
(134, .layer 0x2d1a0d10ccd85a688 0x0 []),
(133, .layer 0x2c17694218b85a688 0x0 []),
(131, .layer 0x2c17694219985a688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d546_524_289_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [546])) ++ [524]) ++ [289]) t_d546_524_289 = true := by
  simp only [t_d546_524_289, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d546_524_274 : Tree := .layer 0x0 0x1e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19084 [(265, .layer 0xa104420751289b581325a688 0x8796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(145, .endScan 0x654312a987087ba94103265b2a190d4c3843dd4a081b29751289b50a325a688),
(138, .endScan 0x43a18954ab04bdd4190a82368d351a0aa325a688),
(134, .endScan 0x2e835130aa325a688),
(133, .endScan 0x3582c1b50a325a688),
(131, .endScan 0x351289b581325a688)]),
(261, .layer 0x810442075900d7581325a688 0x8796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(145, .endScan 0x654321a987087ba94102653b2a18954c3843dd4a0811b2f5900d750a325a688),
(138, .endScan 0x2e1350346a525a688),
(137, .endScan 0x43990a4d2b04bd5c118a83265130d750a325a688),
(134, .endScan 0x2e835130aa325a688),
(131, .endScan 0x35900d7581325a688)]),
(145, .layer 0x2dd009b075425a688 0x0 [(138, .endScan 0x25036ab382525a688),
(134, .endScan 0x30946b066a525a688)]),
(138, .layer 0x0 0xe862530ac12f750642a08d []),
(137, .layer 0x351289b581325a688 0xe642912ac12f570462a0c9 []),
(134, .layer 0x0 0x0 []),
(133, .layer 0x35900d7581325a688 0x0 []),
(131, .layer 0x341a8b2c19a25a688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d546_524_274_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [546])) ++ [524]) ++ [274]) t_d546_524_274 = true := by
  simp only [t_d546_524_274, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d546_524_273 : Tree := .layer 0x0 0x3c32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19084 [(266, .layer 0x210542070b66a20cd425a688 0x10f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(137, .endScan 0x43990a4d2b04bd5c118a83270b66a20c9c25a688),
(134, .endScan 0x3502612e6ac25a688),
(133, .endScan 0x30b66a20c9c25a688),
(131, .endScan 0x30b66a20cd425a688)]),
(262, .layer 0x210542074b46a04cd425a688 0x10f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(138, .endScan 0x43a18954ab04bdd4190a8237402e1666ac25a688),
(137, .endScan 0x34b46a046b425a688),
(133, .endScan 0x34b46a04c9c25a688),
(131, .endScan 0x34b46a04cd425a688)]),
(138, .layer 0x30b2e228cd485a688 0xe862530ac12f750642a08d []),
(137, .layer 0x28d3612d81325a688 0xe642912ac12f570462a0c9 []),
(134, .layer 0x2cc35230ad485a688 0x0 []),
(133, .layer 0x36b00b3581325a688 0x0 []),
(131, .layer 0x3682d83415a25a688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d546_524_273_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [546])) ++ [524]) ++ [273]) t_d546_524_273 = true := by
  simp only [t_d546_524_273, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d546_524_266 : Tree := .layer 0x0 0x3c32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c84286250eac13174e642a08d [(137, .layer 0x20dad21513385a688 0xe642912ac12f570462a0c9 []),
(134, .layer 0x0 0x0 []),
(133, .layer 0x2e1352068d585a688 0x0 []),
(131, .layer 0x2e1352068ea85a688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d546_524_266_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [546])) ++ [524]) ++ [266]) t_d546_524_266 = true := by
  simp only [t_d546_524_266, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d546_524_265 : Tree := .layer 0x0 0x786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c8426428f0ac13156e462a0c9 [(134, .layer 0x2e83522615465a688 0x0 []),
(133, .layer 0x2cc3682d05465a688 0x0 []),
(131, .layer 0x28d3612d84265a688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d546_524_265_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [546])) ++ [524]) ++ [265]) t_d546_524_265 = true := by
  simp only [t_d546_524_265, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d546_524_262 : Tree := .layer 0x0 0x786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 [(133, .layer 0x26a35210b3385a688 0x0 []),
(131, .layer 0x2e8352260ea85a688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d546_524_262_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [546])) ++ [524]) ++ [262]) t_d546_524_262 = true := by
  simp only [t_d546_524_262, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d546_524_261 : Tree := .layer 0x0 0xf0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 [(131, .layer 0x36b0032a94665a688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d546_524_261_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [546])) ++ [524]) ++ [261]) t_d546_524_261 = true := by
  simp only [t_d546_524_261, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d546_524_259 : Tree := .layer 0x0 0x1e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d546_524_259_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [546])) ++ [524]) ++ [259]) t_d546_524_259 = true := by
  simp only [t_d546_524_259, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d546_524 : Tree := .layer 0x0 0x65721430ab8976452310995d0c842ea25d950c842cae864217512eca8642165743210ba8976543201b2ba19085d44bb2a1908595d0c842ea25d950c842cae864217512eca86421 [(289, t_d546_524_289), (274, t_d546_524_274), (273, t_d546_524_273), (266, t_d546_524_266), (265, t_d546_524_265), (262, t_d546_524_262), (261, t_d546_524_261), (259, t_d546_524_259)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d546_524_ok : valid 3 ((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [546])) ++ [524]) t_d546_524 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_d546_524_289_ok, t_d546_524_274_ok, t_d546_524_273_ok, t_d546_524_266_ok, t_d546_524_265_ok, t_d546_524_262_ok, t_d546_524_261_ok, t_d546_524_259_ok, Bool.and_self]

private def t_d546_521_289 : Tree := .layer 0x0 0x765821430ab7986452310bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c84286430eca13174ea2064c943218765098ba75103642b2c3a19085d44bb2a1900d961d0c842ea25d950c806cb0e864217512eca86403 [(146, .layer 0x2e1749420f185a688 0xecb304286156f30c8a4621 [(133, .endScan 0x2e17494219985a688)]),
(145, .layer 0xb665a1cc585a688 0x1d0c4a255825eea0c05518aecb304286156f30c8a4603 [(134, .endScan 0x4b7313608d85a688)]),
(140, .layer 0x2e108d2d19385a688 0x86e2512ac12f714062a48d []),
(138, .layer 0x28da3a4217485a688 0xe862530ac12f750602a48d []),
(134, .layer 0x2e10b1a519585a688 0x0 []),
(133, .layer 0x2c1661a9c1385a688 0x0 []),
(131, .layer 0x28d35c60a1a85a688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d546_521_289_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [546])) ++ [521]) ++ [289]) t_d546_521_289 = true := by
  simp only [t_d546_521_289, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d546_521_274 : Tree := .layer 0x0 0x1e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19084cb0e428615712ec8a4621 [(261, .layer 0x41054206dda012a83325a688 0x9658721430ab897645231092cb0e428615712ec8a46218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(140, .endScan 0x21c3894d2b04bdc5018a92360daaa28d2325a688),
(138, .endScan 0x2e133a068a525a688),
(131, .endScan 0x2cc35c2581325a688)]),
(145, .layer 0x28d03d2d19425a688 0x32bcc10a1855bc4b229180dd0c4a255825eea0c05518aecb304286156f30c8a4603 []),
(140, .layer 0x351289b581325a688 0x0 [(131, .endScan 0x351289b581325a688)]),
(138, .layer 0x2e133a0695425a688 0xe862530ac12f750602a48d []),
(134, .layer 0x2e833a2615425a688 0x0 []),
(133, .layer 0x2dda012a83325a688 0x0 []),
(131, .layer 0x2cc35c2581a25a688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d546_521_274_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [546])) ++ [521]) ++ [274]) t_d546_521_274 = true := by
  simp only [t_d546_521_274, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d546_521_273 : Tree := .layer 0x0 0x786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba978654321090c49e158262e9cc05518acb0e428615712ec8a4603 [(262, .layer 0x41054206e97082a0f185a688 0x9658721430ab897645230190f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(140, .endScan 0x421b894d2b04bdc5018a92368d741706a185a688),
(138, .endScan 0x43a18954ab04bdd4180a92376b28a107a185a688),
(131, .endScan 0x28d35c250d185a688)]),
(140, .layer 0x2d83418e15385a688 0x86e2512ac12f714062a48d []),
(138, .layer 0x30b0ba3615485a688 0xe862530ac12f750602a48d []),
(134, .layer 0x2e9031ad19185a688 0x0 []),
(133, .layer 0x2894e9a8c1385a688 0x0 []),
(131, .layer 0x28d35c60a1a85a688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d546_521_273_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [546])) ++ [521]) ++ [273]) t_d546_521_273 = true := by
  simp only [t_d546_521_273, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d546_521_268 : Tree := .layer 0x0 0x3c32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842 [(259, .layer 0xa104c2075128336b0265a688 0x126824f0ac13174e062a48d934127856098ba70315246c9a093c2b04c5d3818a92361e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 []),
(138, .layer 0x35108bb415465a688 0xe862530ac12f750602a48d []),
(134, .layer 0x3092d1b581165a688 0x0 []),
(133, .layer 0x3582c236a1465a688 0x0 []),
(131, .layer 0x35128336b0265a688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d546_521_268_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [546])) ++ [521]) ++ [268]) t_d546_521_268 = true := by
  simp only [t_d546_521_268, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d546_521_266 : Tree := .layer 0x0 0x786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c84286250eac13174e602a48d [(134, .layer 0x28da5a20cd185a688 0x0 []),
(133, .layer 0x251ab18ac2c85a688 0x0 []),
(131, .layer 0x25d8314c1aa85a688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d546_521_266_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [546])) ++ [521]) ++ [266]) t_d546_521_266 = true := by
  simp only [t_d546_521_266, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d546_521_262 : Tree := .layer 0x0 0x786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 [(133, .layer 0x2e17412a83325a688 0x0 []),
(131, .layer 0x2cc35d0581a25a688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d546_521_262_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [546])) ++ [521]) ++ [262]) t_d546_521_262 = true := by
  simp only [t_d546_521_262, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d546_521_261 : Tree := .layer 0x0 0xf0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 [(131, .layer 0x28d35c60b0265a688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d546_521_261_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [546])) ++ [521]) ++ [261]) t_d546_521_261 = true := by
  simp only [t_d546_521_261, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d546_521_259 : Tree := .layer 0x0 0x1e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d546_521_259_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [546])) ++ [521]) ++ [259]) t_d546_521_259 = true := by
  simp only [t_d546_521_259, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d546_521 : Tree := .layer 0x0 0x65721430ab8976452310995d0c842ea25d950c842cae864217512eca8642165743210ba8976543201b2ba19085d44bb2a1908595d0c842ea25d950c842cae864217512eca86421 [(289, t_d546_521_289), (274, t_d546_521_274), (273, t_d546_521_273), (268, t_d546_521_268), (266, t_d546_521_266), (262, t_d546_521_262), (261, t_d546_521_261), (259, t_d546_521_259)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d546_521_ok : valid 3 ((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [546])) ++ [521]) t_d546_521 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_d546_521_289_ok, t_d546_521_274_ok, t_d546_521_273_ok, t_d546_521_268_ok, t_d546_521_266_ok, t_d546_521_262_ok, t_d546_521_261_ok, t_d546_521_259_ok, Bool.and_self]

private def t_d546_517_289 : Tree := .layer 0x0 0x765821430ab7986452310bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c84286430eca13174ea204c87658743210ba8976543201b2c3a19085d44bb2a1900d961d0c842ea25d950c806cb0e864217512eca86403 [(146, .layer 0x2dda012a0f185a688 0xecb304286156f30c8a4621 [(137, .endScan 0x2dda012a19985a688)]),
(145, .layer 0x4d6306ec1585a688 0x3b2cc10a1855bcc3229180cecb304286156f30c8a4603 [(138, .endScan 0x5da306a1a585a688)]),
(140, .layer 0x2cc2523615385a688 0xe642912ac12f570042a6c9 []),
(138, .layer 0x2dda006a0f485a688 0x0 []),
(137, .layer 0x2dda006543385a688 0xe642912ac12f570402a6c9 []),
(134, .layer 0x3402ba7615485a688 0x0 []),
(131, .layer 0x28da5988a1a85a688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d546_517_289_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [546])) ++ [517]) ++ [289]) t_d546_517_289 = true := by
  simp only [t_d546_517_289, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d546_517_274 : Tree := .layer 0x0 0x1e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19084cb0e428615712ec8a4621 [(265, .layer 0x41054206dda012a83325a688 0x9658721430ab897645231092cb0e428615712ec8a46218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(140, .endScan 0x43990a4d2b04bd5c010a9b260daaa28d2325a688),
(138, .endScan 0x28da5420d6325a688),
(131, .endScan 0x2cc35c2581325a688)]),
(145, .layer 0x2dd8482a0f425a688 0x3b2cc10a1855bcc3229180d95e60850c2ade259148c06ecb304286156f30c8a4603 []),
(140, .layer 0x35900d7581325a688 0xe642912ac12f570042a6c9 []),
(138, .layer 0x2e135a068d425a688 0x0 []),
(137, .layer 0x2dda012a83325a688 0xe642912ac12f570402a6c9 []),
(134, .layer 0x2e835a260d425a688 0x0 []),
(131, .layer 0x2cc35c2581a25a688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d546_517_274_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [546])) ++ [517]) ++ [274]) t_d546_517_274 = true := by
  simp only [t_d546_517_274, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d546_517_273 : Tree := .layer 0x0 0x786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210b2c390a1855c4bb229180ccb0e428615712ec8a4603 [(266, .layer 0xc104c206cc33a2615185a688 0x9658721430ab897645230190f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(140, .endScan 0x43990a4d2b04bd5c010a9b26cc35130a9985a688),
(137, .endScan 0x43990a4d2b04bd5c100a9b26cd70c2215985a688),
(131, .endScan 0x2cc35c250d185a688)]),
(140, .layer 0x2dd8422a0f485a688 0xe642912ac12f570042a6c9 []),
(138, .layer 0x28d05a760d485a688 0x0 []),
(137, .layer 0x2dd8484543385a688 0xe642912ac12f570402a6c9 []),
(134, .layer 0x2cd85a420f485a688 0x0 []),
(131, .layer 0x2cd8518ca1a85a688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d546_517_273_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [546])) ++ [517]) ++ [273]) t_d546_517_273 = true := by
  simp only [t_d546_517_273, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d546_517_268 : Tree := .layer 0x0 0x3c32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c8426428f0ac13156e042a6c9 [(138, .layer 0x35900bb581165a688 0x0 []),
(137, .layer 0x35128876a1465a688 0xe642912ac12f570402a6c9 []),
(134, .layer 0x2cd40c7095465a688 0x0 []),
(131, .layer 0x35900a76b0265a688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d546_517_268_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [546])) ++ [517]) ++ [268]) t_d546_517_268 = true := by
  simp only [t_d546_517_268, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d546_517_266 : Tree := .layer 0x0 0x3c32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 [(137, .layer 0x28d74d0282b25a688 0xe642912ac12f570402a6c9 []),
(134, .layer 0x3682ba1097425a688 0x0 []),
(131, .layer 0x28d35d0581a25a688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d546_517_266_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [546])) ++ [517]) ++ [266]) t_d546_517_266 = true := by
  simp only [t_d546_517_266, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d546_517_265 : Tree := .layer 0x0 0xf0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c8426428f0ac13156e402a6c9 [(134, .layer 0x20d43d4ab8485a688 0x0 []),
(131, .layer 0x28da5988b0265a688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d546_517_265_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [546])) ++ [517]) ++ [265]) t_d546_517_265 = true := by
  simp only [t_d546_517_265, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d546_517_262 : Tree := .layer 0x0 0xf0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 [(131, .layer 0x26b7014cc1a85a688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d546_517_262_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [546])) ++ [517]) ++ [262]) t_d546_517_262 = true := by
  simp only [t_d546_517_262, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d546_517_259 : Tree := .layer 0x0 0x1e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d546_517_259_ok : valid 2 (((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [546])) ++ [517]) ++ [259]) t_d546_517_259 = true := by
  simp only [t_d546_517_259, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d546_517 : Tree := .layer 0x0 0x65721430ab8976452310995d0c842ea25d950c842cae864217512eca8642165743210ba8976543201b2ba19085d44bb2a1908595d0c842ea25d950c842cae864217512eca86421 [(289, t_d546_517_289), (274, t_d546_517_274), (273, t_d546_517_273), (268, t_d546_517_268), (266, t_d546_517_266), (265, t_d546_517_265), (262, t_d546_517_262), (259, t_d546_517_259)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d546_517_ok : valid 3 ((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [546])) ++ [517]) t_d546_517 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_d546_517_289_ok, t_d546_517_274_ok, t_d546_517_273_ok, t_d546_517_268_ok, t_d546_517_266_ok, t_d546_517_265_ok, t_d546_517_262_ok, t_d546_517_259_ok, Bool.and_self]

private def t_d546_289 : Tree := .layer 0x0 0x3ab219085d44bb2a1900ceac864217512eca864031d590c842ea25d950c80665721430ab7986452310b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842eac864217512eca8640375643210ba8976543201bab219085d44bb2a1900dd590c842ea25d950c806eac864217512eca86403 [(146, .layer 0x0 0x32c390a1855bcc32291885961c850c2ade619148c42cb0e4286156f30c8a4621 []),
(140, .layer 0x0 0x0 [(131, .layer 0x2e10dd0217171a688 0x0 [])]),
(138, .layer 0x0 0x0 [(133, .layer 0x2c171d0218bb1a688 0x0 [])]),
(134, .layer 0x0 0x0 []),
(131, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d546_289_ok : valid 3 ((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [546])) ++ [289]) t_d546_289 = true := by
  simp only [t_d546_289, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d546_274 : Tree := .layer 0x0 0xeac428615712ec8a462175621430ab8976452310875621430ab8976452310b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210bab10a1855c4bb2291885d58850c2ae25d9148c42eac428615712ec8a4621 [(140, .layer 0x0 0x0 [(131, .layer 0x2cc2616c0f225a688 0x0 [])]),
(138, .layer 0x0 0x0 [(133, .layer 0x3612ba0585685a688 0x0 [])]),
(137, .layer 0x0 0xf0ac428615712ec8a4621 []),
(131, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d546_274_ok : valid 3 ((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [546])) ++ [274]) t_d546_274 = true := by
  simp only [t_d546_274, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d546_273 : Tree := .layer 0x0 0xeac428615712ec8a460375621430ab8976452301867543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210bab10a1855c4bb229180dd58850c2ae25d9148c06eac428615712ec8a4603 [(140, .layer 0x0 0x0 [(131, .layer 0x3682d83415a25a688 0x0 [])]),
(138, .layer 0x0 0x0 [(133, .layer 0x36a2c83282b25a688 0x0 [])]),
(137, .layer 0x0 0x0 [(134, .layer 0x28d35c2581165a688 0x0 [])]),
(131, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d546_273_ok : valid 3 ((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [546])) ++ [273]) t_d546_273 = true := by
  simp only [t_d546_273, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d546_268 : Tree := .layer 0x0 0x33aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842 [(259, .layer 0x0 0x1da150c842ea5e1950c842ed0a86421752f0ca86421768543210ba9786543210bb42a19085d4bc32a19085da150c842ea5e1950c842ed0a86421752f0ca86421768543210ba9786543210bb42a19085d4bc32a19085da150c842ea5e1950c842ed0a86421752f0ca86421 [(138, .layer 0x6b289acc094da688 0xa864330ec10f7526420ca9 []),
(137, .layer 0x28972986063a5a688 0xa864330ec10f7526402ca9 []),
(134, .layer 0x28da416cc414da688 0x0 []),
(133, .layer 0x2897298605ca5a688 0x0 [])]),
(138, .layer 0x0 0x0 [(133, .layer 0x25c341752142da688 0x0 [])]),
(137, .layer 0x0 0x0 [(134, .layer 0x351289b52118da688 0x0 [])]),
(134, .layer 0x0 0x0 []),
(133, .layer 0x0 0x0 []),
(131, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d546_268_ok : valid 3 ((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [546])) ++ [268]) t_d546_268 = true := by
  simp only [t_d546_268, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d546_266 : Tree := .layer 0x0 0x67543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842 [(261, .layer 0x0 0x3b42a19085d4bc32a19085da150c842ea5e1950c842ed0a86421752f0ca86421768543210ba9786543210bb42a19085d4bc32a19085da150c842ea5e1950c842ed0a86421752f0ca86421768543210ba9786543210bb42a19085d4bc32a19085da150c842ea5e1950c842ed0a86421752f0ca86421 [(137, .layer 0x36b6083206c65a688 0xa864330ec10f7526204ca9 []),
(134, .layer 0x2e835a2621465a688 0x0 []),
(131, .layer 0x36a2c83584265a688 0x0 [])]),
(137, .layer 0x0 0x0 [(134, .layer 0x26035a26a5465a688 0x0 [])]),
(134, .layer 0x0 0x0 []),
(133, .layer 0x0 0x0 []),
(131, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d546_266_ok : valid 3 ((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [546])) ++ [266]) t_d546_266 = true := by
  simp only [t_d546_266, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d546_265 : Tree := .layer 0x0 0xcea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842 [(262, .layer 0x0 0x768543210ba9786543210bb42a19085d4bc32a19085da150c842ea5e1950c842ed0a86421752f0ca86421768543210ba9786543210bb42a19085d4bc32a19085da150c842ea5e1950c842ed0a86421752f0ca86421768543210ba9786543210bb42a19085d4bc32a19085da150c842ea5e1950c842ed0a86421752f0ca86421 [(133, .layer 0x2cc35d050542da688 0x0 []),
(131, .layer 0x28d35c258422da688 0x0 [])]),
(134, .layer 0x0 0x0 []),
(133, .layer 0x0 0x0 []),
(131, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d546_265_ok : valid 3 ((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [546])) ++ [265]) t_d546_265 = true := by
  simp only [t_d546_265, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d546_262 : Tree := .layer 0x0 0xcea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca86421 [(133, .layer 0x0 0x0 []),
(131, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d546_262_ok : valid 3 ((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [546])) ++ [262]) t_d546_262 = true := by
  simp only [t_d546_262, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d546_261 : Tree := .layer 0x0 0x19d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca86421 [(131, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d546_261_ok : valid 3 ((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [546])) ++ [261]) t_d546_261 = true := by
  simp only [t_d546_261, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d546_259 : Tree := .layer 0x0 0x33aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca86421 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d546_259_ok : valid 3 ((((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [546])) ++ [259]) t_d546_259 = true := by
  simp only [t_d546_259, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d546 : Tree := .layer 0x0 0xac428615712ec8a46212b219085d44bb2a19085590c842ea25d950c842ac864217512eca864035643210ba8976543210ab219085d44bb2a19085590c842ea25d950c8420ac428615730ec8a4621 [(529, t_d546_529), (524, t_d546_524), (521, t_d546_521), (517, t_d546_517), (289, t_d546_289), (274, t_d546_274), (273, t_d546_273), (268, t_d546_268), (266, t_d546_266), (265, t_d546_265), (262, t_d546_262), (261, t_d546_261), (259, t_d546_259)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d546_ok : valid 4 (((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [546])) t_d546 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_d546_529_ok, t_d546_524_ok, t_d546_521_ok, t_d546_517_ok, t_d546_289_ok, t_d546_274_ok, t_d546_273_ok, t_d546_268_ok, t_d546_266_ok, t_d546_265_ok, t_d546_262_ok, t_d546_261_ok, t_d546_259_ok, Bool.and_self]

private def t_d524 : Tree := .layer 0x0 0x3290a1855cc3b2291884ac864217512eca864215643210ba8976543210ab219085d44bb2a19085590c842ea25d950c842ac864217512eca864215643210ba8976543210ab219085d44bb2a19085590c842ea25d950c842 [(515, .layer 0x0 0x1d94850c2ae61d9148c4265743210ba8976543210b2ba19085d44bb2a1908595d0c842ea25d950c842cae864217512eca8642165743210ba8976543210b2ba19085d44bb2a1908595d0c842ea25d950c842cae864217512eca86421 [(266, .layer 0x0 0x786543210ba9786543201bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86403786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86403786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c84286430eca13174e6420ca9 [(137, .layer 0x2cc2563218d31a688 0x12f0ca86421752f0ca86403 []),
(134, .layer 0x34a25610b8e31a688 0x0 []),
(133, .layer 0x34a2563217131a688 0x0 [])])]),
(266, .layer 0x0 0x67543210ba9786543201b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8640367543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8640367543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842 [(261, .layer 0x0 0x10cea428615730ec8a46033b42a19085d4bc32a1900dda150c842ea5e1950c842ed0a86421752f0ca86421768543210ba9786543201bb42a19085d4bc32a19085da150c842ea5e1950c842ed0a86421752f0ca86421768543210ba9786543201bb42a19085d4bc32a19085da150c842ea5e1950c842ed0a86421752f0ca86421 [(137, .layer 0x2cc0d83219d85a688 0xa864330ec10f7526204ca9 []),
(131, .layer 0x24a35c22073a5a688 0x0 [])]),
(137, .layer 0x0 0x10cea86421752f0ca86403 []),
(134, .layer 0x0 0x0 []),
(133, .layer 0x0 0x0 []),
(131, .layer 0x0 0x0 [])]),
(259, .layer 0x0 0x19d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca86421 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d524_ok : valid 4 (((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [524])) t_d524 = true := by
  simp only [t_d524, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d522 : Tree := .layer 0x0 0xac864217512eca864215643210ba8976543201ab219085d44bb2a19085590c842ea25d950c842ac864217512eca864035643210ba8976543210ab219085d44bb2a19085590c842ea25d950c842ac864217512eca864035643210ba8976543210ab219085d44bb2a19085590c842ea25d950c842 [(517, .layer 0x0 0x1d58850c2ae61d9148c0665743210ba8976543210b2ba19085d44bb2a1900d95d0c842ea25d950c842cae864217512eca8642165743210ba8976543201b2ba19085d44bb2a1908595d0c842ea25d950c842cae864217512eca8642165743210ba8976543201b2ba19085d44bb2a1908595d0c842ea25d950c842cae864217512eca86421 [(265, .layer 0x0 0xf0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c84286430eca13174e6204ca9 [(134, .layer 0x2cc35b0207370a688 0x0 []),
(131, .layer 0x24a0eb8343474a688 0x0 [])]),
(259, .layer 0x0 0x1e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 [])]),
(265, .layer 0x0 0x3ab219085d44bb2a1900ccea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842eac864217512eca86403 [(134, .layer 0x0 0x0 []),
(131, .layer 0x0 0x0 [])]),
(262, .layer 0x0 0x1d58850c2ae25d9148c42cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca86421 [(131, .layer 0x0 0x0 [])]),
(261, .layer 0x0 0x19d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca86421 [(131, .layer 0x0 0x0 [])]),
(259, .layer 0x0 0x33aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca86421 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d522_ok : valid 4 (((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [522])) t_d522 = true := by
  simp only [t_d522, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_d515 : Tree := .layer 0x0 0x2b219085d44bb2a19085590c842ea25d950c842ac864217512eca864215643210ba8976543210ab219085d44bb2a19085590c842ea25d950c842ac864217512eca864215643210ba8976543210ab219085d44bb2a19085590c842ea25d950c842ac864217512eca86421 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_d515_ok : valid 4 (((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [515])) t_d515 = true := by
  simp only [t_d515, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel



set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem top_frontier : frontier base 0x0 = some (0, [2072, 1104, 1048]) :=
  by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem frontier_1060 :
    frontier (((base ++ [2072]) ++ [1104]) ++ [1060]) 0xa428615730ec8a462114850c2ae61d9148c42a428615730ec8a46210521430ab987645231094850c2ae61d9148c42a428615730ec8a4621 = some (0, [584, 578, 560, 552, 546, 524, 522, 515]) :=
  by decide +kernel

private theorem all_d (d : Nat) (hd : d ∈ [584, 578, 560, 552, 546, 524, 522, 515]) (hcond : d ≠ 584) :
    ∃ t, valid 4 (((((base ++ [2072]) ++ [1104]) ++ [1060]) ++ [d])) t = true := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · omega
  · exact ⟨_, t_d578_ok⟩
  · exact ⟨_, t_d560_ok⟩
  · exact ⟨_, t_d552_ok⟩
  · exact ⟨_, t_d546_ok⟩
  · exact ⟨_, t_d524_ok⟩
  · exact ⟨_, t_d522_ok⟩
  · exact ⟨_, t_d515_ok⟩

private theorem finish : OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro tail hs hm ⟨⟨hout, _⟩, hb1104, hc1060, hdcond⟩
  have hlo := Shape.lo hs
  have hhi := Shape.hi hs
  have hpop := branch_triples hs hm
  have hin := inside_ge hout
  simp only [List.cons_append, List.nil_append, List.length_cons] at hlo hhi
  rcases tail with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, ds⟩⟩⟩⟩ <;> try simp at hlo
  have hb : b = 1104 := hb1104
  have hc : c = 1060 := hc1060
  have hd' : d ≠ 584 := hdcond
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

end E19InsideH1_2

open E19InsideH1_2

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := finish
