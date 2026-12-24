import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1

/-! Finite coverage for normalized prefixes with no outside triples.
A rejected child carries an explicit point order and block order that
increase the prefix. An eligible child carries an explicit coloring. -/

namespace E19InsideH1_4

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

private def t_a2072_b1092_1042_577_522 : Tree := .layer 0x0 0x3a1b29085cd43b29a0095d94850c2ae61d89054c2eca428615730ec482a6174365210b9a876534012ba1b29085cd43b29a0095d0c859426ea1d80c550acae682417512e86ca24174365210b9a8765340128e86ca4217350eca6802565437210b8a975643210b2ba19085d44bb2a1908595d0c842ea25d950c842cae864217512eca86421 [(292, .layer 0x0 0x10eca428615730ec482a61876521430ab9876241530c3b290a1855cc3b120a985d0e158482e5ea0d19440b0eca428615730ec482a613b2c1a0905d3cc21b28904786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210c3b290a1855cc3b120a985d0e158482e629cd19440a [(273, .layer 0xa1058206cc351a581165b488 0x12acf0682417512e86ca2419876521430ab9876241530cc3b290a1855cc3b120a986559e0d0482ea25d0d944832acf0682417512e86ca2419567834120ba8974365120b2a1cc39085c3d4ab21900d0f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(162, .endScan 0x259486a1d0c2a1ee4990540f30e874ac24172f5068ca2056543a987210b87a95643201b2a1d4c39085c3d4ab21900e8d3097581165b488)]),
(162, .layer 0x2cc059ae84265b488 0xf1242ca861536f0c42806b8743956120b97a83465102b2a1bcc1085bc54ab1a0905d9624d0482e9e610d94482ca86f304216f152ac86241 []),
(161, .layer 0x26a06d6584265b488 0x4bc21b29085cd3c329a00965e10d94842e69e194d004b2f086ca421734f0ca68025 []),
(145, .layer 0x2cc351a581165b488 0x261d94850c2ae61d89054c2ecb306824174f3086ca241 [])]),
(290, .layer 0x0 0x43a1b29085cd43b29a0095e085950c2a6de188500d6f0ca42861572f0c482a61874365210b9a876534012c3a1b29085cd43b29a0094ecb06824174f3086ca241874365210b9a876534012bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f042ca8615370ec42806b874365210b9a876534012c3a1b29085cd43b29a009595e0d0482ea25d0d94482ecb0682417512e86ca241 [(145, .layer 0x35118d2eb0145b488 0x21e594850c2ae5e189054c2ecb306824174f3086ca241 [])])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a2072_b1092_1042_577_522_ok : valid 3 (((((base ++ [2072]) ++ [1092]) ++ [1042]) ++ [577]) ++ [522]) t_a2072_b1092_1042_577_522 = true := by
  simp only [t_a2072_b1092_1042_577_522, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a2072_b1092_1042_577_292 : Tree := .layer 0x0 0x3b290a1855cc3b120a985d94850c2ae61d89054c2eca428615730ec482a611d94850c2ae61d89054c265734120ba79843651208cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642176521430ab98762415308ace682417512e86ca241 [(266, .layer 0x0 0x21d94850c2ae61d89054c30eca428615730ec482a61876521430ab9876241530950e19c482e1ea4d158482765834120ba7984365120950e1d8842e1ea558d0842ed0a86421752f0ca86421768543210ba9786543210bb42a19085d4bc32a19085da150c842ea5e1950c842ed0a86421752f0ca86421 [(161, .layer 0x26a06d658422db488 0x4aa1c3b1085c3d4ab1a1086550e1d8842e1ea558d08432a870ec42170f52ac68421 []),
(145, .layer 0x2cc351a58112db488 0x2559e0d0482e9e250d944832acf06824174f1286ca241 []),
(137, .layer 0x2cd701a206c2db488 0x12a690ce24170f5268ac241 [])]),
(265, .layer 0x0 0xa86430ec10f7524a06c83768521430ab9786241530950e19c482e1ea4d158086765834120ba7984365120aa1c3b1085c3d4ab1a100ced0a86421752f0ca86421768543210ba9786543210bb42a19085d4bc32a19085da150c842ea5e1950c842ed0a86421752f0ca86421 [(162, .layer 0x30b089aeb022db488 0x9543876210b87a95634201caa1c3b1085c3d4ab1a100e550e1d8842e1ea558d08072a870ec42170f52ac68403 []),
(145, .layer 0x301acb1ea142d9488 0x3b2cc1a0905d3cc21b28905d9660d0482e9e610d94482ecb306824174f3086ca241 []),
(138, .layer 0x30b2e1a58132d9488 0xa8730ce24170f5268ac043 []),
(131, .layer 0x301acb1eb022d9488 0x0 [])]),
(162, .layer 0x0 0xa42cf08614f1724c280a72a1b439085bc54ab1a090595e0d0482e9e610d94482a86d0e4216f152ac86241 [(137, .layer 0x30b089aeb014db488 0x0 [])]),
(161, .layer 0x0 0x786521430ab9876241530950da1c842de2a558d0086a86d0e4216f152ac86043 [(138, .layer 0x35b0182c18e4db488 0x0 [])]),
(145, .layer 0x0 0x32c39a0905d3cc21b28905961cd0482e9e610d94482cb0e6824174f3086ca241 []),
(138, .layer 0x0 0x10eca428615730ec482a61 []),
(137, .layer 0x0 0xf0ca428615730ec482a61 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a2072_b1092_1042_577_292_ok : valid 3 (((((base ++ [2072]) ++ [1092]) ++ [1042]) ++ [577]) ++ [292]) t_a2072_b1092_1042_577_292 = true := by
  simp only [t_a2072_b1092_1042_577_292, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a2072_b1092_1042_577_290 : Tree := .layer 0x0 0x19d4850c2ae5e189054c20cae6824174f3086ca24133aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842159cd0482ea25d0d94482cae682417512e86ca241 [(268, .layer 0x0 0x219d4850c2ae61d89054c30cea428615730ec482a61867521430ab9876241530950e19c482e1ea4d158842765834120ba79843651209da150c842ea5e1950c842ed0a86421752f0ca86421768543210ba9786543210bb42a19085d4bc32a19085da150c842ea5e1950c842ed0a86421752f0ca86421 [(161, .layer 0x2c183d2eb022d9488 0x4aa1c3b1085c3d4ab1a0906550e1d8842e1ea558d04832a870ec42170f52ac68241 []),
(145, .layer 0x2c0c6d2eb0129b488 0x2559e0d0482e9e250d944832acf06824174f1286ca241 []),
(137, .layer 0x341419aeb0169b488 0x12a690ce24170f5268ac421 [])]),
(265, .layer 0x0 0x150c861d821eea4540d90a768521430ab9786241530aa1c338905c3d49a2b0094765834120ba7984365120aa1c3b1085c3d4ab1a0815da150c842ea5e1950c842ed0a86421752f0ca86421768543210ba9786543210bb42a19085d4bc32a19085da150c842ea5e1950c842ed0a86421752f0ca86421 [(145, .layer 0x6a23da5a142d9488 0x3b2cc1a0905d3cc21b28905d9660d0482e9e610d94482ecb306824174f3086ca241 []),
(140, .layer 0x6c25b358132d9488 0x12a690ce24170f5268ac025 []),
(133, .layer 0x26b03d85a142d9488 0x0 [])]),
(261, .layer 0x0 0x14861d8d02a1ee4509940eed0a42861572f0c482a61148619d0c2a1ee4985014eaed02468156f1282c46a1765834120ba7984365120aa190c3b043dd4a881321dda150c842ea5e1950c842ed0a86421752f0ca86421768543210ba9786543210bb42a19085d4bc32a19085da150c842ea5e1950c842ed0a86421752f0ca86421 [(138, .layer 0x6d057358152d9488 0x0 []),
(137, .layer 0x2ec23a0ea142dc488 0x10ed2a42861572f0c482a61 [])]),
(161, .layer 0x0 0x768521430ab9786241530aa1b439085bc54ab1a009550da1c842de2a558d0086a86d0e4216f152ac86043 []),
(145, .layer 0x0 0x32c39a0905d3cc21b28905961cd0482e9e610d94482cb0e6824174f3086ca241 []),
(140, .layer 0x0 0x10cea42861572f0c482a61 []),
(138, .layer 0x0 0xa24d0e6814f172284c60b []),
(137, .layer 0x0 0xed0a42861572f0c482a61 []),
(133, .layer 0x0 0x0 []),
(131, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a2072_b1092_1042_577_290_ok : valid 3 (((((base ++ [2072]) ++ [1092]) ++ [1042]) ++ [577]) ++ [290]) t_a2072_b1092_1042_577_290 = true := by
  simp only [t_a2072_b1092_1042_577_290, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a2072_b1092_1042_577_289 : Tree := .layer 0x0 0xcea42861572f0c482a6119d4850c2ae5e189054c265734120ba7984365120b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167521430ab987624153099d4850c2ae61d89054c2cae682417512e86ca241 [(266, .layer 0x0 0x150c861d821eea4144d90a768521430ab9786241530aa1c338905c3d49a2b08154d219c482e1ea4d15840acaf06824174f1286ca241765834120ba7984365120bb42a19085d4bc32a19085da150c842ea5e1950c842ed0a86421752f0ca86421768543210ba9786543210bb42a19085d4bc32a19085da150c842ea5e1950c842ed0a86421752f0ca86421 [(133, .layer 0x4d5e135b01699488 0x0 [])]),
(145, .layer 0x0 0x32c39a0905d3cc21b28905961cd0482e9e610d94482cb0e6824174f3086ca241 []),
(138, .layer 0x0 0xcf0a42861572f0c482a61 []),
(137, .layer 0x0 0xed0a42861572f0c482a61 []),
(133, .layer 0x0 0x0 []),
(131, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a2072_b1092_1042_577_289_ok : valid 3 (((((base ++ [2072]) ++ [1092]) ++ [1042]) ++ [577]) ++ [289]) t_a2072_b1092_1042_577_289 = true := by
  simp only [t_a2072_b1092_1042_577_289, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a2072_b1092_1042_577_273 : Tree := .layer 0x0 0x1d58d0482ea25d0d94482eca428615730ec482a6176521430ab9876241530bab1a0905d44ba1b28905d58d0482ea25d0d94482eac682417512e86ca24167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210bab1a0905d44ba1b28905d58d0482ea25d0d94482eac682417512e86ca241 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a2072_b1092_1042_577_273_ok : valid 3 (((((base ++ [2072]) ++ [1092]) ++ [1042]) ++ [577]) ++ [273]) t_a2072_b1092_1042_577_273 = true := by
  simp only [t_a2072_b1092_1042_577_273, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a2072_b1092_1042_577_266 : Tree := .layer 0x0 0x76521430ab9876241530bb290a1855cc3b120a985d94850c2ae61d89054c267543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842eca428615730ec482a61 [(137, .layer 0x0 0xf0ca428615730ec482a61 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a2072_b1092_1042_577_266_ok : valid 3 (((((base ++ [2072]) ++ [1092]) ++ [1042]) ++ [577]) ++ [266]) t_a2072_b1092_1042_577_266 = true := by
  simp only [t_a2072_b1092_1042_577_266, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a2072_b1092_1042_577_265 : Tree := .layer 0x0 0x33a90a1855cbc3120a9859d4850c2ae5e189054c2cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea428615730ec482a61 [(131, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a2072_b1092_1042_577_265_ok : valid 3 (((((base ++ [2072]) ++ [1092]) ++ [1042]) ++ [577]) ++ [265]) t_a2072_b1092_1042_577_265 = true := by
  simp only [t_a2072_b1092_1042_577_265, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a2072_b1092_1042_577 : Tree := .layer 0x0 0x6521430ab9876241530b290a1855cc3b120a98594850c2ae61d89054c23290a1855cc3b120a984ac682417512e86ca2410a86c4217152eac684215436210b8a975643210ab219085d44bb2a19085590c842ea25d950c842ac864217512eca864216521430ab987624153090d94842e6a1d94d008686ca4217350eca860434365210b9a876543012a1b29085cd43b2a1810d0d94842e6a1d94d008686ca4217350eca86043 [(522, t_a2072_b1092_1042_577_522), (292, t_a2072_b1092_1042_577_292), (290, t_a2072_b1092_1042_577_290), (289, t_a2072_b1092_1042_577_289), (273, t_a2072_b1092_1042_577_273), (266, t_a2072_b1092_1042_577_266), (265, t_a2072_b1092_1042_577_265)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a2072_b1092_1042_577_ok : valid 4 ((((base ++ [2072]) ++ [1092]) ++ [1042]) ++ [577]) t_a2072_b1092_1042_577 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_a2072_b1092_1042_577_522_ok, t_a2072_b1092_1042_577_292_ok, t_a2072_b1092_1042_577_290_ok, t_a2072_b1092_1042_577_289_ok, t_a2072_b1092_1042_577_273_ok, t_a2072_b1092_1042_577_266_ok, t_a2072_b1092_1042_577_265_ok, Bool.and_self]

private def t_a2072_b1092_1042_548 : Tree := .layer 0x0 0x6521430ab9876241530b290a1855cc3b120a98594850c2ae61d89054c23290a1855cc3b120a98558d0482ea25d0d94482ac682417512e86ca2411590c842ea25d950c842ac864217512eca864215643210ba8976543210ab219085d44bb2a19085590c842ea25d950c842ac864217512eca864216521430ab98762415308ac682417530e86ca241 [(522, .layer 0x0 0x3ab1a0905d4c3a1b28905d94850c2ae61d89054c2eca428615730ec482a6174365210b9a875634210ba1b29085cd43ab1a1085d58d0482ea61d0d94482eac682417530e86ca24174365210b9a875634210ba1b29085cd43ab1a108595d0c842ea25d950c842cae864217512eca8642165743210ba8976543210b2ba19085d44bb2a1908595d0c842ea25d950c842cae864217512eca86421 []),
(521, .layer 0x0 0x1d0d94842e6a1d58d0806cae428615712ec482a6174365210b9a875634201ba1b29085cd43ab1a100d95cd0482ea25d0d94482cae682417512e86ca24174365210b9a875634201ba1b29085cd43ab1a100d95d0c842ea25d950c842cae864217512eca8642165743210ba8976543210b2ba19085d44bb2a1908595d0c842ea25d950c842cae864217512eca86421 [(259, .layer 0x0 0x1e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 [])]),
(290, .layer 0x0 0x19d4850c2ae5e189054c2195cd0482e9e610d94482cae6824174f3086ca24133aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c84242ace8615136e4c280a743576210b89a75634102a1abb1085c4d3ab1a09050d5d8842e269d590c40a86aec4217134eac86241 [(161, .layer 0x0 0x768521430ab9786241530b21ac39085bcd42b1a009590d61c842de6a158d0086c86b0e4216f350ac86043 []),
(140, .layer 0x0 0x10cea42861572f0c482a61 []),
(138, .layer 0x0 0xcb0e6824174f3086ca241 []),
(137, .layer 0x0 0xed0a42861572f0c482a61 []),
(133, .layer 0x0 0x0 []),
(131, .layer 0x0 0x0 [])]),
(289, .layer 0x0 0xcea42861572f0c482a6119d4850c2ae5e189054c2cae6824174f3086ca24165734120ba7984365120b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167521430ab9876241530a1abb1085c4d3ab1a00950d5d8842e269d58d008686aec4217134eac86043 [(138, .layer 0x0 0xcb0e6824174f3086ca241 []),
(137, .layer 0x0 0xed0a42861572f0c482a61 []),
(133, .layer 0x0 0x0 []),
(131, .layer 0x0 0x0 [])]),
(266, .layer 0x0 0x75634120ba8974365120bb290a1855cc3b120a985d94850c2ae61d89054c2eac682417512e86ca24167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842eac682417512e86ca241 []),
(265, .layer 0x0 0x33a90a1855cbc3120a9859d4850c2ae5e189054c2cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea428615730ec482a61 [(131, .layer 0x0 0x0 [])])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a2072_b1092_1042_548_ok : valid 4 ((((base ++ [2072]) ++ [1092]) ++ [1042]) ++ [548]) t_a2072_b1092_1042_548 = true := by
  simp only [t_a2072_b1092_1042_548, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a2072_b1092_1042_546 : Tree := .layer 0x0 0xca246815730e82c46a16512340ab9874162350ab10a1855c4bb120a984ac682417512e86ca2412b1a0905d44ba1b2890558d0482ea25d0d944825643210ba8976543210ab219085d44bb2a19085590c842ea25d950c842ac864217512eca864215643210ba8976543210ab219085d44bb2a19085590c842ea25d950c84242ac8615370e4c280a7158d0482ea61d0d94482ac682417530e86ca241 [(524, .layer 0x0 0x3a1b29085cd43ab1a0905d58850c2ae61d89054c2eac428615730ec482a6174365210b9a875634120ba1b29085cd43ab1a0905d58d0482ea61d0d94482eac682417530e86ca24174365210b9a875634120b2ba19085d44bb2a1908595d0c842ea25d950c842cae864217512eca8642165743210ba8976543210b2ba19085d44bb2a1908595d0c842ea25d950c842cae864217512eca86421 []),
(521, .layer 0x0 0x39a2b0905cd439a2b0094cae428615712ec482a6165734120ba8974365120b9a2b0905cd439a2b009595cd0482ea25d0d94482cae682417512e86ca24143765210b98a75634102b2ba19085d44bb2a1908595d0c842ea25d950c842cae864217512eca8642165743210ba8976543210b2ba19085d44bb2a1908595d0c842ea25d950c842cae864217512eca86421 [(261, .layer 0x0 0x21cd158482e6a1cd15804af0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 [])]),
(289, .layer 0x0 0xcae4286156f30c482a6132b9a0905d3cc21b28904cae6824174f3086ca24165734120ba7984365120b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642165721430ab8976241530a1abb1085c4d3ab1a009550dd8842e2a5d58d0086a86ec4217152eac86043 [(140, .layer 0x0 0xcb0e6824174f3086ca241 []),
(137, .layer 0x0 0xecb04286156f30c482a61 []),
(133, .layer 0x0 0x0 []),
(131, .layer 0x0 0x0 [])]),
(268, .layer 0x0 0x75634120ba8974365120bab10a1855c4bb120a985d58850c2ae25d89054c2eac682417512e86ca24175634120ba8974365120b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842eac682417512e86ca241 []),
(265, .layer 0x0 0x67512340ab9784162350995c850c2ade6189054c2cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cae428615712ec482a61 [(133, .layer 0x0 0x0 [])])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a2072_b1092_1042_546_ok : valid 4 ((((base ++ [2072]) ++ [1092]) ++ [1042]) ++ [546]) t_a2072_b1092_1042_546 = true := by
  simp only [t_a2072_b1092_1042_546, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a2072_b1092_1042_545 : Tree := .layer 0x0 0x158850c2ae25d89054c25634120ba8974365120ab1a0905d44ba1b2890558d0482ea25d0d94482ac682417512e86ca2415643210ba8976543210ab219085d44bb2a19085590c842ea25d950c842ac864217512eca864215643210ba8976543210ab219085d44bb2a19085590c842ea25d950c842ac864217512eca864215621430ab9876241530ab1a0905d4c3a1b289050d94842e6a1d58d008686ca4217350eac86043 [(265, .layer 0x0 0x75634120ba8974365120995c850c2ade6189054c2cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842eac682417512e86ca241 [(133, .layer 0x0 0x0 [])]),
(261, .layer 0x0 0x3ab10a1855c4bb120a9859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca86421 []),
(259, .layer 0x0 0x33aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca86421 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a2072_b1092_1042_545_ok : valid 4 ((((base ++ [2072]) ++ [1092]) ++ [1042]) ++ [545]) t_a2072_b1092_1042_545 = true := by
  simp only [t_a2072_b1092_1042_545, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a2072_b1092_1042 : Tree := .layer 0x0 0x14d0482ea61d0d94482a428615730ec482a61521430ab9876241530a9a0905d4c3a1b289054d0482ea61d0d94482a682417530e86ca241534120ba9874365120a9a0905d4c3a1b2890421a9085cd43ab1a10850d4842e6a1d590c842521430ab9876241530a1a9085cd43b29a10850d4842e6a1d950c842a682417530e86ca241 [(577, t_a2072_b1092_1042_577), (548, t_a2072_b1092_1042_548), (546, t_a2072_b1092_1042_546), (545, t_a2072_b1092_1042_545)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a2072_b1092_1042_ok : valid 5 (((base ++ [2072]) ++ [1092]) ++ [1042]) t_a2072_b1092_1042 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_a2072_b1092_1042_577_ok, t_a2072_b1092_1042_548_ok, t_a2072_b1092_1042_546_ok, t_a2072_b1092_1042_545_ok, Bool.and_self]

private def t_a2072_b1092_1027 : Tree := .layer 0x0 0x521430ab987621054394850c2ae61d884150e21a9085cd43ab2190854850c2ae61d884150e86a4217350eca86421 [(548, .layer 0x0 0x6521430ab9876210543994850c2ae61d884150e5643210ba8976543210ab219085d44bb2a19085590c842ea25d950c84286ca4217350eac86421 [(290, .layer 0x0 0xcea42861572f0c402a8767521430ab9786210543833aa19085d4bc32a190859d50c842ea5e1950c806cea86421752f0ca8642167543210ba9786543210a1abb1085c4d3ab21890550dd8842e2a5d590c40aa86ec4217152eac86241 [(161, .layer 0x0 0x433aa19085d4bc32a1900e19d50c842ea5e1950c8070cea86421752f0ca86403 []),
(148, .layer 0x0 0x1950e1c482dea610d94806ca870e2416f53086ca421 []),
(146, .layer 0x0 0x3b4290a1855cbc3100aa1d950e1c482dea610d9440af0ca864217530eca68421 []),
(145, .layer 0x0 0x3b4290a1855cbc31082a1de1950c842ea61d94d0842f0ca864217530eca68421 [])]),
(274, .layer 0x0 0x1d94850c2ae61d884150eeca428615730ec420a873b290a1855cc3b1082a1d9d50c842ea5e194d084267543210ba9786543210b3aa19085d4bc32a1900d9d50c842ea5e1950c842cea86421752f0ca6842167543210ba9786543210b3aa19085d4bc32a1900d9d50c842ea5e1950c842cea86421752f0ca6842167543210ba9786543210bb290a1855cc3b1082a1d50dd8482e2a5d0d9440acea864217530eca68421 [(145, .layer 0x0 0x433aa19085d4bc32a1900e19d50c842ea5e1950c8070cea86421752f0ca86403 []),
(137, .layer 0x0 0x10cea86421752f0ca68403 [])])]),
(546, .layer 0x0 0x158850c2ae25d880550eac428615712ec420a8705643210ba8976543210ab219085d44bb2a19085590c842ea25d950c806ac864217512eca864215643210ba8976543210ab10a1855cc3b100aa1d0d94842e6a1d590c40a86ca4217350eac86241 [(289, .layer 0x0 0xeac864217512eca8640365721430ab7986210543bab219085d44bb2a1900c67543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210bab219085d44bb2a1900dd590c842ea25d950c806eac864217512eca86403 [(148, .layer 0x0 0x21d590c842ea25d950c806ca870e2416f53086ca421 []),
(146, .layer 0x0 0x3b2c10a1855bcc3100aa1d950e1c482dea610d9440af0ca864217530eca68421 [])]),
(276, .layer 0x0 0xeac428615712ec420a8775621430ab89762105439d58850c2ae25d884150eeac428615712ec420a8719d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786534210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786534210b3aa19085d4bc32a1908550dd8482e2a5d0d94806a86ec2417152e86ca421 [(146, .layer 0x0 0x2a1b438905bc54a1b28905950e1c482dea610d9440acf0a86421752f0ca68421 []),
(145, .layer 0x0 0x2a1b438905bc54a1b2810d950e1c482dea610d9404acf0a86421752f0ca68421 []),
(137, .layer 0x0 0x10eac428615712ec420a87 [])]),
(274, .layer 0x0 0x195c850c2ade61880550ecae4286156f30c420a8719d50c842ea5e194d084267543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca6842167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca6842167543210ba9786543210b2b90a1855c4bb100aa1d50dd8482e2a5d0d9440acea864217530eca68421 [(145, .layer 0x0 0x2a1b438905bc54a1b280959e150c842ea5e194d0842ed0a86421752f0ca68421 []),
(138, .layer 0x0 0x10cea86421752f0ca68421 []),
(137, .layer 0x0 0xecb04286156f30c420a87 [])]),
(273, .layer 0x0 0x195c850c2ade61880550ecae4286156f30c420a8733aa19085d4bc329a10859d50c842ea5e194d0842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca6842167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca6842167543210ba9786543210b2b90a1855c4bb1082a1d9d50c842ea61d94d0842cea864217530eca68421 [(137, .layer 0x0 0x10cea86421752f0ca68421 [])])]),
(530, .layer 0x0 0x3290a1855cc3b1082a1d94850c2ae61d884150e6521430ab9876210543ab219085d44bb29a1084ac864217512eca864215643210ba8976543201ab219085d44bb2a19085590c842ea25d950c842ac864217512eca684215643210ba8976543210ab219085d44bb2a1900d590c842ea25d950c842ac864217512eca684215643210ba8976543210b290a1855cc3b1082a1d0d94482e6a1d0d9440aac864217530eca68421 [(273, .layer 0x0 0x1d590c842ea25d950c806cea42861572f0c420a8775643210ba8976543201995d0c842e9e6194d0842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210bab219085d44bb2a1900dd590c842ea25d950c806eac864217512eca86403 [(138, .layer 0x0 0xcb0e8642174f30ca68421 [])]),
(265, .layer 0x0 0x75643210ba8976534201bb290a1855cc3b1082a1d9d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842eac864217512eca68403 [])])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a2072_b1092_1027_ok : valid 5 (((base ++ [2072]) ++ [1092]) ++ [1027]) t_a2072_b1092_1027 = true := by
  simp only [t_a2072_b1092_1027, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a2072_b1092_578 : Tree := .layer 0x0 0x14d0842e6a1d950c48214d0842e6a1d950c48229a1085cd43b2a1890486a4217152eac864212299085d44bb2a190854d0842e6a1d950c482a684217350eca86241534210b9a876543120a9a1085cd43b2a189054d0842e6a1d950c482a684217350eca86241 [(321, .layer 0x0 0xca684217350eca862416453210ba89765432019914c842ea25d950c806ca684217350eca8624132299085d44bb2a1900d94d0842e6a1d950c4825436210b7a985643210ab219085d4bc32a19085914c842ea25d950c806c8a64217512eca864036453210ba8976543201b2299085d44bb2a1900d914c842ea25d950c806c8a64217512eca86403 [(164, .layer 0x0 0x2a1bb1085bd4c2b219085d914c842ea25d950c806a86ec4216f530ac86421 []),
(148, .layer 0x0 0x2a1bb0905bd4c21b29085d914c842ea25d950c806a86ec2416f53086ca421 []),
(134, .layer 0x0 0x0 [])]),
(292, .layer 0x0 0x1590c842ea5e1950c842ac86421752f0ca864215643210ba9786543210a1b29085c54bab2190850d94842e2a5d590c80686ca4217152eac86421 [(162, .layer 0x0 0x3ab1a1085cd3c32a18905d58d0842e69e1950c482eac68421734f0ca86241 []),
(161, .layer 0x0 0x3a1b29085c3d4ab21900dd0d94842e1ea5590c806e86ca42170f52ac86403 []),
(148, .layer 0x0 0x2a1bb0905bd4c21b2908550dd8482dea610d94806a86ec2416f53086ca421 []),
(146, .layer 0x0 0x2a1bb0905bd4c21b2890550dd8482dea610d9440acea864217530eca68421 []),
(145, .layer 0x0 0x2a1bb0905bd4c21b2810d9d50c842ea61d94d0842cea864217530eca68421 []),
(134, .layer 0x0 0x0 []),
(133, .layer 0x0 0x0 []),
(131, .layer 0x0 0x0 [])]),
(289, .layer 0x0 0x194d0842e6a1d950c482194d0842e6a1d950c4825643210ba9786543210ab219085d4bc32a19085590c842ea5e1950c842ac86421752f0ca864215643210ba9786543210a1b29085c54bab21810d94d0842e6a1d950c48286ca4217152eac86043 [(148, .layer 0x0 0x2a1bb0905bd4c21b2908550dd8482dea610d94806a86ec2416f53086ca421 []),
(145, .layer 0x0 0x2a1bb0905bd4c21b2810d9d50c842ea61d94d0842cea864217530eca68421 []),
(134, .layer 0x0 0x0 []),
(133, .layer 0x0 0x0 [])]),
(276, .layer 0x0 0x2b219085d4bc32a19085590c842ea5e1950c842ac86421752f0ca864215643210ba9786534210ab219085d4bc32a19085590c842ea5e1950c842ac86421752f0ca684215643210ba9786543210a1b28905c54ba1b290850d94482e2a5d0d9480686ca2417152e86ca421 [(146, .layer 0x0 0x3ab1a1085cd3c32a18905d58d0842e69e1950c482ace86421752f0ca68421 []),
(145, .layer 0x0 0x3a1b28905c3d4a1b2900d59cd0842e69e194d0482ace86421752f0ca68421 []),
(140, .layer 0x0 0xeac86421752f0ca68421 []),
(138, .layer 0x0 0xeac68421734f0ca68241 []),
(137, .layer 0x0 0xa86ec2416f53068ca043 []),
(134, .layer 0x0 0x0 []),
(133, .layer 0x0 0x0 []),
(131, .layer 0x0 0x0 [])]),
(273, .layer 0x0 0x329a1085cd43b2a189042b219085d4bc329a1085590c842ea5e194d0842ac86421752f0ca864215643210ba9786543210ab219085d4bc32a19085590c842ea5e1950c842ac86421752f0ca864215643210ba9786534210ab219085d4bc32a19085590c842ea5e1950c842ac86421752f0ca684215643210ba9786543210a1b28905c54ba1b2810d590c842ea61d94d0842ac864217530eca68421 [(137, .layer 0x0 0xeac86421752f0ca68421 []),
(134, .layer 0x0 0x0 []),
(133, .layer 0x0 0x0 [])]),
(262, .layer 0x0 0x329a1085cd43b2a18904ac86421752f0ca864215643210ba9786543210ab219085d4bc32a19085590c842ea5e1950c842ac86421752f0ca864215643210ba9786543210ab219085d4bc32a19085590c842ea5e1950c842ac86421752f0ca86421 [(133, .layer 0x0 0x0 [])]),
(261, .layer 0x0 0x1590c842ea5e1950c842ac86421752f0ca864215643210ba9786543210ab219085d4bc32a19085590c842ea5e1950c842ac86421752f0ca864215643210ba9786543210ab219085d4bc32a19085590c842ea5e1950c842ac86421752f0ca86421 [(131, .layer 0x0 0x0 [])])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a2072_b1092_578_ok : valid 5 (((base ++ [2072]) ++ [1092]) ++ [578]) t_a2072_b1092_578 = true := by
  simp only [t_a2072_b1092_578, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a2072_b1092_548 : Tree := .layer 0x0 0x14d0842e6a1d590c8428a64217512eca86421453210ba8976543210a299085d44bb2a190854d0842e6a1d590c842a684217350eac86421 [(276, .layer 0x0 0x86ca24170f5286ca4215643210ba9786543210ab219085d4bc329a1085590c842ea5e1950c842ac86421752f0ca864215643210ba9786534210ab219085d4bc32a190850d94482e2a5d0d9484286ca2417152e86ca421 [(140, .layer 0x0 0xeac86421752f0ca68421 []),
(138, .layer 0x0 0xa86ec2416f53068ca241 []),
(134, .layer 0x0 0x0 []),
(131, .layer 0x0 0x0 [])]),
(274, .layer 0x0 0x1590c842ea5e194d084286ca24170f5286ca2055643210ba9786543210ab219085d4bc32a1900d590c842ea5e1950c842ac86421752f0ca684215643210ba9786543210ab219085d4bc32a1900d590c842ea5e1950c842ac86421752f0ca684215643210ba9786543210a1b28905c54ba1b289050d94482e2a5d0d9440aac864217530eca68421 [(138, .layer 0x0 0xeac86421752f0ca68421 []),
(137, .layer 0x0 0xeac86421752f0ca68403 []),
(134, .layer 0x0 0x0 []),
(133, .layer 0x0 0x0 []),
(131, .layer 0x0 0x0 [])]),
(262, .layer 0x0 0xac86421752f0ca864035643210ba9786543210ab219085d4bc32a19085590c842ea5e1950c806ac86421752f0ca864215643210ba9786543210ab219085d4bc32a1900d590c842ea5e1950c842ac86421752f0ca86421 [(133, .layer 0x0 0x0 []),
(131, .layer 0x0 0x0 [])]),
(259, .layer 0x0 0x2b219085d4bc32a19085590c842ea5e1950c842ac86421752f0ca864215643210ba9786543210ab219085d4bc32a19085590c842ea5e1950c842ac86421752f0ca86421 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a2072_b1092_548_ok : valid 5 (((base ++ [2072]) ++ [1092]) ++ [548]) t_a2072_b1092_548 = true := by
  simp only [t_a2072_b1092_548, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a2072_b1092_546 : Tree := .layer 0x0 0x29a1085cd43ab21890429a1085cd43ab218904a684217350eac86241453210ba8976543210a299085d44bb2a1908514c842ea25d950c8068a64217512eca86421453210ba8976543210a9a1085cd43ab2189054d0842e6a1d590c482a684217350eac86241 [(276, .layer 0x0 0x10d94482e1ea50d9484286ca24170f5286ca4034365120b87a94365210ab219085d4bc32a19085590c842ea5e1950c842ac86421752f0ca684215643210ba9786543210ab219085d4bc32a19085590c842ea5e1950c842ac86421752f0ca684215643210ba9786543210a1b28905c54ba1b290850d94482e2a5d0d9480686ca2417152e86ca421 [(138, .layer 0x0 0xeac68421734f0ac68241 []),
(137, .layer 0x0 0xe86ca24170f5286ca403 []),
(134, .layer 0x0 0x0 []),
(133, .layer 0x0 0x0 []),
(131, .layer 0x0 0x0 [])]),
(273, .layer 0x0 0x329a1085cd43ab2189044365120b87a94365021ab219085d4bc329a1085590c842ea5e194d0842ac86421752f0ca864215643210ba9786543210ab219085d4bc32a19085590c842ea5e1950c842ac86421752f0ca684215643210ba9786543210ab219085d4bc32a19085590c842ea5e1950c842ac86421752f0ca684215643210ba9786543210a1b28905c54ba1b2810d590c842ea61d94d0842ac864217530eca68421 [(134, .layer 0x0 0x0 []),
(133, .layer 0x0 0x0 [])]),
(262, .layer 0x0 0x329a1085cd43ab218904ac86421752f0ca864215643210ba9786543210ab219085d4bc32a19085590c842ea5e1950c842ac86421752f0ca864215643210ba9786543210ab219085d4bc32a19085590c842ea5e1950c842ac86421752f0ca86421 [(133, .layer 0x0 0x0 [])]),
(261, .layer 0x0 0x1590c842ea5e1950c842ac86421752f0ca864215643210ba9786543210ab219085d4bc32a19085590c842ea5e1950c842ac86421752f0ca864215643210ba9786543210ab219085d4bc32a19085590c842ea5e1950c842ac86421752f0ca86421 [(131, .layer 0x0 0x0 [])])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a2072_b1092_546_ok : valid 5 (((base ++ [2072]) ++ [1092]) ++ [546]) t_a2072_b1092_546 = true := by
  simp only [t_a2072_b1092_546, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a2072_b1092_532 : Tree := .layer 0x0 0x534120b9a874365210a9a0905cd43a1b290854d0482e6a1d0d948428a64217512eca86421453210ba8976543210a299085d44bb29a108514c842ea25d950c8428a64217512eca86421453210ba8976534210a299085d44bb2a190854d0482e6a1d0d94842a682417350e86ca421 [(262, .layer 0x0 0x1590c842ea5e1950c806ac86421752f0ca864215643210ba9786543210ab219085d4bc32a1900d590c842ea5e1950c842ac86421752f0ca864035643210ba9786543210ab219085d4bc32a19085590c842ea5e1950c842ac86421752f0ca864215643210ba9786543201ab219085d4bc32a19085590c842ea5e1950c842ac86421752f0ca86421 [(133, .layer 0x0 0x0 []),
(131, .layer 0x0 0x0 [])]),
(259, .layer 0x0 0x2b219085d4bc32a19085590c842ea5e1950c842ac86421752f0ca864215643210ba9786543210ab219085d4bc32a19085590c842ea5e1950c842ac86421752f0ca864215643210ba9786543210ab219085d4bc32a19085590c842ea5e1950c842ac86421752f0ca86421 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a2072_b1092_532_ok : valid 5 (((base ++ [2072]) ++ [1092]) ++ [532]) t_a2072_b1092_532 = true := by
  simp only [t_a2072_b1092_532, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a2072_b1092_530 : Tree := .layer 0x0 0x534120b9a8743651208a682417350e86ca241534120b9a874365120a299085d44bb29a10854d0482e6a1d0d944828a64217512eca86421453210ba8976543201a299085d44bb2a1908514c842ea25d950c8428a64217512eca68421453210ba8976543210a299085d44bb2a1900d14c842ea25d950c8428a64217512eca68421453210ba8976543210a9a0905cd43a1b289054d0482e6a1d0d944828a64217530eca68421 [(262, .layer 0x0 0x6534120b9a8743651209590c842ea5e1950c842ac86421752f0ca864215643210ba9786543210ab219085d4bc32a19085590c842ea5e1950c842ac86421752f0ca864215643210ba9786543210ab219085d4bc32a19085590c842ea5e1950c842ac86421752f0ca864215643210ba9786543210ab219085d4bc32a19085590c842ea5e1950c842ac86421752f0ca86421 [(133, .layer 0x0 0x0 [])]),
(261, .layer 0x0 0x2b219085d4bc32a19085590c842ea5e1950c842ac86421752f0ca864215643210ba9786543210ab219085d4bc32a19085590c842ea5e1950c842ac86421752f0ca864215643210ba9786543210ab219085d4bc32a19085590c842ea5e1950c842ac86421752f0ca864215643210ba9786543210ab219085d4bc32a19085590c842ea5e1950c842ac86421752f0ca86421 [(131, .layer 0x0 0x0 [])])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a2072_b1092_530_ok : valid 5 (((base ++ [2072]) ++ [1092]) ++ [530]) t_a2072_b1092_530 = true := by
  simp only [t_a2072_b1092_530, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a2072_b1092_518 : Tree := .layer 0x0 0x114c842ea25d950c8068a64217512eca86421453210ba8976543210a299085d44bb2a1900d14c842ea25d950c8428a64217512eca86421453210ba8976543210a299085d44bb2a1900d14c842ea25d950c8428a64217512eca86421 [(261, .layer 0x0 0x1590c842ea5e1950c842ac86421752f0ca864215643210ba9786543210ab219085d4bc32a19085590c842ea5e1950c842ac86421752f0ca864215643210ba9786543210ab219085d4bc32a19085590c842ea5e1950c842ac86421752f0ca86421 [(131, .layer 0x0 0x0 [])]),
(259, .layer 0x0 0x2b219085d4bc32a19085590c842ea5e1950c842ac86421752f0ca864215643210ba9786543210ab219085d4bc32a19085590c842ea5e1950c842ac86421752f0ca864215643210ba9786543210ab219085d4bc32a19085590c842ea5e1950c842ac86421752f0ca86421 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a2072_b1092_518_ok : valid 5 (((base ++ [2072]) ++ [1092]) ++ [518]) t_a2072_b1092_518 = true := by
  simp only [t_a2072_b1092_518, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a2072_b1092_515 : Tree := .layer 0x0 0x453210ba8976543210a299085d44bb2a1908514c842ea25d950c8428a64217512eca86421453210ba8976543210a299085d44bb2a1908514c842ea25d950c8428a64217512eca86421 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a2072_b1092_515_ok : valid 5 (((base ++ [2072]) ++ [1092]) ++ [515]) t_a2072_b1092_515 = true := by
  simp only [t_a2072_b1092_515, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a2072_b1092 : Tree := .layer 0x0 0x1a1085cd43ab219084684217350eca864210850c2ae61d89450c2684217530eac86421 [(1042, t_a2072_b1092_1042), (1027, t_a2072_b1092_1027), (578, t_a2072_b1092_578), (548, t_a2072_b1092_548), (546, t_a2072_b1092_546), (532, t_a2072_b1092_532), (530, t_a2072_b1092_530), (518, t_a2072_b1092_518), (515, t_a2072_b1092_515)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a2072_b1092_ok : valid 6 ((base ++ [2072]) ++ [1092]) t_a2072_b1092 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_a2072_b1092_1042_ok, t_a2072_b1092_1027_ok, t_a2072_b1092_578_ok, t_a2072_b1092_548_ok, t_a2072_b1092_546_ok, t_a2072_b1092_532_ok, t_a2072_b1092_530_ok, t_a2072_b1092_518_ok, t_a2072_b1092_515_ok, Bool.and_self]

private def t_a2072_b1030 : Tree := .layer 0x0 0x684217350eca8604334210b9a8765432109a1085cd43b2a1810cd0842e6a1d950c842684217350eca86421 [(517, .layer 0x0 0x2299085d44bb2a1908514c842ea25d950c4828a64217512eca86421453210ba8976543210a299085d44bb2a1890514c842ea25d950c8428a64217512eca86421 [(259, .layer 0x0 0x2b219085d4bc32a19085590c842ea5e1950c842ac86421752f0ca864215643210ba9786543210ab219085d4bc32a19085590c842ea5e1950c842ac86421752f0ca86421 [])])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a2072_b1030_ok : valid 6 ((base ++ [2072]) ++ [1030]) t_a2072_b1030 = true := by
  simp only [t_a2072_b1030, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a1104_b584 : Tree := .layer 0x0 0x211885cd43b29a10850c482ae61d914c842862415730ec8a6421211885cd43b29a108442310b9a876534210a11885cd43b29a108508c42e6a1d94d0842846217350eca68421 [(324, .layer 0x0 0x14d0842ea25d9508c42a846217350eca68421542310b9a876534210aa189055cc3b22990854d0842ea25d9508c42a862415730ec8a642129a1085d44bb2a11885508c42e6a1d94d084229a1085d44bb2a118854d0842ea25d9508c42a684217512eca84621534210ba8976542310a9a1085d44bb2a118854d0842ea25d9508c42a684217512eca84621 [(194, .layer 0x0 0x1914c842ea5e1950c482c8a6421752f0ca862416453210ba9786543120b2299085d4bc32a18905914c842ea5e1950c482c8a6421752f0ca862416453210ba9786543120b2299085d4bc32a18905914c842ea5e1950c482c8a6421752f0ca86241 []),
(176, .layer 0x0 0x4326510b7a985641032b29a1085d44bb2a118850c99442dea61590c482864ca216f530ac86421 []),
(162, .layer 0x0 0x194d0842ea25d9508c42ca846217350eca684216542310b9a876534210a1932885bd4c2b0a019594d0842ea25d9508c42864ca216f530ac28641 []),
(131, .layer 0x0 0x0 [])]),
(304, .layer 0x0 0x2a189055cc3b229908550c482ae61d914c8422299085d4bc32a19084c95042e2a5d59084c264a8217152eac86421 [(168, .layer 0x0 0x19148c42e69e194d0842c8a4621734f0ca68421 []),
(164, .layer 0x0 0x6325410b87a95642310b192a085c3d4ab2118858c95042e1ea55908c42c64a82170f52ac84621 []),
(140, .layer 0x0 0x842ca612f7506c420a9 []),
(134, .layer 0x0 0x0 [])]),
(292, .layer 0x0 0x1508c42e6a1d94d0842a846217350eca68421114c482ae5e1914c842453210ba9786543210a299085d4bc32a1908514c842ea5e1950c4828a6421752f0ca86421325410b8a975621043aa11885cd43b29a1084c95042e2a5d58904c264a8217152eac48621 [(162, .layer 0x0 0x1914c842ea5e1950c482c8a6421752f0ca862416453210ba9786543120b2299085d4bc32a18905914c842ea5e1950c482c8a6421752f0ca86241 []),
(148, .layer 0x0 0x1914c482ae5e1914c842c8a6241572f0c8a6421 []),
(146, .layer 0x0 0x322989055cbc32298905914c482ae5e1914c482ac846217350eca68421 []),
(134, .layer 0x0 0x0 []),
(131, .layer 0x0 0x0 [])]),
(262, .layer 0x0 0x2299085d4bc32a1810d14c842ea5e1950c8428a6421752f0ca86043453210ba9786543210a299085d4bc32a1908514c842ea5e1950c0868a6421752f0ca86421453210ba9786543210a299085d4bc32a1908514c842ea5e1950c0868a6421752f0ca86421 [(133, .layer 0x0 0x0 [])])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1104_b584_ok : valid 6 ((base ++ [1104]) ++ [584]) t_a1104_b584 = true := by
  simp only [t_a1104_b584, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a1104_b560 : Tree := .layer 0x0 0x43120ab9876453210a11885cd43ab219084d0842ea25d950c842846217350eac86421 [(268, .layer 0x0 0x2299085d4bc32a0990514c842ea5e1950c8428a6421752f0ca82641453210ba9786543210a299085d4bc32a0990514c842ea5e1950c842642a811752e6420ca9 [(138, .layer 0x0 0xc8a6421752f0ca86241 []),
(131, .layer 0x0 0x0 [])])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1104_b560_ok : valid 6 ((base ++ [1104]) ++ [560]) t_a1104_b560 = true := by
  simp only [t_a1104_b560, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a1104_b552 : Tree := .layer 0x0 0x846217350eac68421108c42e6a1d58d0842684217512eca8642134210ba89765423109a1085d44bb2a1908508c42e6a1d58d0842846217350eac68421 [(280, .layer 0x0 0x2a11885cd43ab1a10854d0482ae25d914c8428a6421752f0ca86421453210ba9786543210a299085d4bc32a1908514c842ea5e1950c842a682415712ec8a6421 [(134, .layer 0x0 0x0 [])]),
(276, .layer 0x0 0xa682415712ec8a462114d0482ae25d9148c428a6421752f0ca86421453210ba9786543120a299085d4bc32a1908514c842ea5e1950c8428a6421752f0ca86241453210ba9786543210a299085d4bc32a190854d0482ae25d9148c42a682415712ec8a4621 [(140, .layer 0x0 0xc8a4621734f0ac68421 []),
(138, .layer 0x0 0xc8a4621734f0ac68241 []),
(131, .layer 0x0 0x0 [])]),
(262, .layer 0x0 0x2299085d4bc32a1810d14c842ea5e1950c8428a6421752f0ca86043453210ba9786543210a299085d4bc32a1908514c842ea5e1950c0868a6421752f0ca86421453210ba9786543210a299085d4bc32a1810d14c842ea5e1950c8428a6421752f0ca86421 [(133, .layer 0x0 0x0 [])])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1104_b552_ok : valid 6 ((base ++ [1104]) ++ [552]) t_a1104_b552 = true := by
  simp only [t_a1104_b552, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a1104_b524 : Tree := .layer 0x0 0x34210ba89765413209a1085d44bb2a19084d0842ea25d9504c82684217512eca8642134210ba89765432109a1085d44bb2a09904d0842ea25d950c842428613750e6420ca9 [(266, .layer 0x0 0x14d0842ea25d950c482a428613174e642ca8152143098ba73216540a90a184c5d3990b2a0514c842ea5e1950c8068a6421752f0ca86421453210ba9786542310a299085d4bc32a1908514c842ea5e1950c8068a6421752f0ca86421453210ba9786542310a299085d4bc32a1908514c842ea5e1950c8428a6421752f0ca86403453210ba9786543210a299085d4bc32a1188514c842ea5e1950c842a684217512eca86241 []),
(259, .layer 0x0 0x453210ba9786543210a299085d4bc32a1908514c842ea5e1950c8428a6421752f0ca86421453210ba9786543210a299085d4bc32a1908514c842ea5e1950c8428a6421752f0ca86421 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1104_b524_ok : valid 6 ((base ++ [1104]) ++ [524]) t_a1104_b524 = true := by
  simp only [t_a1104_b524, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a1048_b518 : Tree := .layer 0x0 0x108c42e6a1d94850c2684217512eca8604334210ba89765432109a1085d44bb2a1810cd0842ea25d950c842684217512eca86421 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1048_b518_ok : valid 6 ((base ++ [1048]) ++ [518]) t_a1048_b518 = true := by
  simp only [t_a1048_b518, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel



set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem child_2072 :
    ∃ bs w, frontier (base ++ [2072]) w = some (0, bs) ∧
      ∀ b ∈ bs, b ≠ 2054 → b ≠ 1104 → ∃ t, valid 6 ((base ++ [2072]) ++ [b]) t = true := by
  refine ⟨[2054, 1104, 1092, 1030], 0x3120ba98743652108, by decide +kernel, ?_⟩
  intro b hb h1 h2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl
  · omega
  · omega
  · exact ⟨_, t_a2072_b1092_ok⟩
  · exact ⟨_, t_a2072_b1030_ok⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem child_1104 :
    ∃ bs w, frontier (base ++ [1104]) w = some (0, bs) ∧
      ∀ b ∈ bs, b ≠ 2054 → b ≠ 1104 → ∃ t, valid 6 ((base ++ [1104]) ++ [b]) t = true := by
  refine ⟨[584, 560, 552, 524], 0xc482ae61d914c8420c482ae61d914c84262415730ec8a6421, by decide +kernel, ?_⟩
  intro b hb h1 h2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl
  · exact ⟨_, t_a1104_b584_ok⟩
  · exact ⟨_, t_a1104_b560_ok⟩
  · exact ⟨_, t_a1104_b552_ok⟩
  · exact ⟨_, t_a1104_b524_ok⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem child_1048 :
    ∃ bs w, frontier (base ++ [1048]) w = some (0, bs) ∧
      ∀ b ∈ bs, b ≠ 2054 → b ≠ 1104 → ∃ t, valid 6 ((base ++ [1048]) ++ [b]) t = true := by
  refine ⟨[518], 0x3120ab987436521091885cd43b29218848c42e6a1d950c84262415730e86ca421, by decide +kernel, ?_⟩
  intro b hb h1 h2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl
  · exact ⟨_, t_a1048_b518_ok⟩

private theorem all_children : ∀ a ∈ [2072, 1104, 1048],
    ∃ bs w, frontier (base ++ [a]) w = some (0, bs) ∧
      ∀ b ∈ bs, b ≠ 2054 → b ≠ 1104 → ∃ t, valid 6 ((base ++ [a]) ++ [b]) t = true := by
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl
  · exact child_2072
  · exact child_1104
  · exact child_1048

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem top_frontier : frontier base 0x0 = some (0, [2072, 1104, 1048]) :=
  by decide +kernel

private theorem finish : OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H4 := by
  intro tail hs hm ⟨⟨hout, hne1⟩, hne2⟩
  have hlo := Shape.lo hs
  have hhi := Shape.hi hs
  have hpop := branch_triples hs hm
  have hin := inside_ge hout
  simp only [List.cons_append, List.nil_append, List.length_cons] at hlo hhi
  rcases tail with _ | ⟨a, _ | ⟨b, bs⟩⟩ <;> try simp at hlo
  have hne1' : b ≠ 2054 := hne1
  have hne2' : b ≠ 1104 := hne2
  have ht : ∀ x ∈ a :: b :: bs, 128 ≤ x ∧ x < 2144 ∧ pop x = 3 := fun x hx =>
    ⟨hin x hx, triple_lt (pre := [3968]) hs hm (by decide) (hpop x hx) hx, hpop x hx⟩
  have haq : a ∈ candidates base :=
    candidate_mem hs hm rfl (List.Subset.refl _) (ht a (by simp)) (by decide)
  have har := frontier_mem haq hm top_frontier
  obtain ⟨bs', w, hf, hc⟩ := all_children a har
  have e₁ : [3968, 2144] ++ a :: b :: bs = (base ++ [a]) ++ b :: bs := by simp [base]
  have hs₁ : Shape ((base ++ [a]) ++ b :: bs) := e₁ ▸ hs
  have hm₁ : Maximal ((base ++ [a]) ++ b :: bs) := e₁ ▸ hm
  have hbq : b ∈ candidates (base ++ [a]) :=
    candidate_mem hs₁ hm₁ rfl (fun x hx => List.mem_append_left _ hx) (ht b (by simp))
      (by simpa using (ht a (by simp)).2.2)
  have hbr := frontier_mem hbq hm₁ hf
  obtain ⟨t, hv⟩ := hc b hbr hne1' hne2'
  have e₂ : (base ++ [a]) ++ b :: bs = ((base ++ [a]) ++ [b]) ++ bs := by simp
  have hs₂ : Shape (((base ++ [a]) ++ [b]) ++ bs) := e₂ ▸ hs₁
  have hm₂ : Maximal (((base ++ [a]) ++ [b]) ++ bs) := e₂ ▸ hm₁
  have hcert := valid_sound hs₂ hm₂ rfl
    (fun x hx => List.mem_append_left _ (List.mem_append_left _ hx))
    (fun x hx => ht x (by simp [hx]))
    (by simpa using (ht b (by simp)).2.2) (by simp at hhi; omega) hv
  change PaintCertificate ([3968, 2144] ++ a :: b :: bs).tail
  rw [e₁, e₂]
  exact hcert

end E19InsideH1_4

open E19InsideH1_4

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H4 := finish
