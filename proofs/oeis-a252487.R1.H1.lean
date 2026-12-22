import OMAReductions.R_oeis_a252487_R1

/-!
Constructive interval ascent for sums of seventh powers.
Source of the target definition: merged reduction by Laren-Hagen,
Apache-2.0.
The finite certificates and interval ascent below are independently constructed.
-/

open OMA.S_oeis_a252487
open scoped BigOperators

namespace SeventhPowerBounded

private def weight (l : List ℕ) : ℕ :=
  (l.map fun x => x ^ 7).sum

private def Rep (s N : ℕ) : Prop :=
  ∃ l : List ℕ,
    l.length ≤ s ∧
    weight l = N ∧
    ∀ x ∈ l, 0 < x ∧ x ^ 7 < N

private theorem weight_cons (x : ℕ) (l : List ℕ) :
    weight (x :: l) = x ^ 7 + weight l := by
  simp [weight]

private theorem weight_append (l r : List ℕ) :
    weight (l ++ r) = weight l + weight r := by
  simp [weight, List.sum_append]

private theorem weight_ones (t : ℕ) :
    weight (List.replicate t 1) = t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [List.replicate_succ, weight_cons, ih]
    omega

private theorem rep_mono {s t N : ℕ}
    (h : Rep s N) (hst : s ≤ t) :
    Rep t N := by
  obtain ⟨l, hl, hw, hx⟩ := h
  exact ⟨l, hl.trans hst, hw, hx⟩

private theorem rep_add {s N x : ℕ}
    (h : Rep s N) (hN : 0 < N) (hx : 0 < x) :
    Rep (s + 1) (N + x ^ 7) := by
  obtain ⟨l, hl, hw, ha⟩ := h
  refine ⟨x :: l, ?_, ?_, ?_⟩
  · simp only [List.length_cons]
    omega
  · rw [weight_cons, hw, Nat.add_comm]
  · intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨hx, by omega⟩
    · obtain ⟨hypos, hyl⟩ := ha y hy
      exact ⟨hypos, by omega⟩

private def decode (c : ℕ) : List ℕ :=
  (List.range 13).flatMap fun i =>
    List.replicate (c / 16 ^ i % 16) (i + 2)

private theorem decode_bound (c x : ℕ)
    (hx : x ∈ decode c) :
    0 < x ∧ x ≤ 14 := by
  unfold decode at hx
  obtain ⟨i, hi, hx⟩ := List.mem_flatMap.mp hx
  have hir := List.mem_range.mp hi
  have he := List.eq_of_mem_replicate hx
  omega

private theorem code_rep (c N : ℕ)
    (hN : 146678274 ≤ N)
    (hlen : (decode c).length ≤ 24)
    (hlo : weight (decode c) ≤ N)
    (hhi :
      N ≤ weight (decode c) + (24 - (decode c).length)) :
    Rep 24 N := by
  let l := decode c
  let t := N - weight l
  refine ⟨List.replicate t 1 ++ l, ?_, ?_, ?_⟩
  · simp only [List.length_append, List.length_replicate]
    dsimp [t, l]
    omega
  · rw [weight_append, weight_ones]
    dsimp [t, l]
    omega
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · have he : x = 1 := List.eq_of_mem_replicate hx
      subst x
      exact ⟨by decide, by norm_num <;> omega⟩
    · have hb := decode_bound c x hx
      refine ⟨hb.1, ?_⟩
      calc
        x ^ 7 ≤ (14 : ℕ) ^ 7 :=
          Nat.pow_le_pow_left hb.2 7
        _ < 146678274 := by decide
        _ ≤ N := hN

private def certificate : List ℕ := [
  18769074201603, 282574509310529, 17867333505281,
  18829438620692, 3371851456529, 281484642558724,
  3368093483520, 281612417896488, 19795521049922,
  4398064407602, 281548062462211, 281480431403009,
  281488151228672, 3304440488192, 281488400581396,
  281488399729173, 281612432450080, 18829190120192,
  282574509310530, 17867333505282, 17867332653059,
  3371851456530, 3368094335744, 3368093483521,
  281548544804608, 17747073310976, 281548062462212,
  281480431403010, 1443210723360, 1327161684769,
  281488400581397, 281544773083412, 281612432450081,
  18705186558976, 282574523009056, 282574522156833,
  281548310008321, 3368094335745, 3368093483522,
  281548544804609, 17747073310977, 18701400281344,
  281484174819584, 282574756856640, 357556032000,
  281548310057984, 35192963141632, 281480884588561,
  19795521052768, 282574523009057, 281612416189200,
  17803445010432, 3368094335746, 281544523780352,
  281548544804610, 3368328232992, 281548076113920,
  3367860441344, 282574756856641, 357556032001,
  281548310057985, 35192963141633, 281480884588562,
  19795521052769, 281612417041424, 17803445862656,
  281548075311360, 282574756906304, 3304440537858,
  281548544804611, 3368328232993, 281548076113921,
  3367860441345, 282574756856642, 481324896256,
  18829424067104, 35192963141634, 1443664761136,
  282574522962240, 19791763079761, 281548076163584,
  281548075311361, 282574756906305, 281544523780354,
  3435973842944, 3368328232994, 281548076113922,
  3367860441346, 282574522159680, 281492157649680,
  281544786735122, 35192963141635, 281548544807456,
  282574522962241, 35192962286432, 281548076163585,
  281548075311362, 282574756906306, 281476893573376,
  3435973842945, 3368328232995, 281548528496912,
  3371603857920, 3300229382145, 281488180388368,
  281548530151696, 35192963141636, 281548544807457,
  35192963138656, 19795506496336, 18829190172704,
  281548075311363, 3307963813907, 281476893573377,
  3435973842946, 281544786784786, 17683185668353,
  3371603857921, 18701428588816, 413694689280,
  281544552890384, 35192963141637, 281548544807458,
  35192963138657, 4398050706240, 17803445862660,
  18709163872801, 3311707230481, 3311706378258,
  281492157699345, 281544552087824, 17683185668354,
  35253093663344, 3303972798720, 3303971946497,
  293668389377, 282574756909152, 281552288224032,
  281552287371809, 4398050706241, 17803445862661,
  18709163872802, 281484187668736, 481573294592,
  281544552940048, 17806955384832, 281612417896496,
  282574523011907, 3300229382148, 18769294397489,
  282574756909153, 281552288224033, 281552287371810,
  281552286519587, 282574508405809, 18829190172707,
  281488165782273, 18761779254032, 481573294593,
  281492157699347, 17806955384833, 281612417896497,
  281487931035648, 3300229382149, 417438105856,
  281548296306960, 282574756909154, 35192963141640,
  3435973845793, 281484657164832, 281552286519588,
  4398064404768, 18829190172708, 18769279791392,
  3371823149072, 481573294594, 281484379554304,
  281544552940050, 17806955384834, 281612417896498,
  3307716215296, 3307715363073, 281544319045648,
  485331317266, 35192963141641, 3435973845794,
  281484657164833, 281552286519589, 281488398876960,
  297177059328, 18765302530080, 281488137527314,
  281484380406528, 18694148194832, 281544552940051,
  17806955384835, 281483954626560, 3371617509632,
  3307716215297, 18761544507409, 281544319045649,
  281480665247760, 35192963141642, 3435973845795,
  281488399729184, 17807202930944, 281487931937536,
  281487931085313, 481339449856, 18829438620704,
  281544552940052, 281484642558736, 281612432447248,
  3371617509633, 3307716215298, 421181522432,
  281544319045650, 18705406754864, 281544510931216,
  281544510078993, 281488400581408, 281488399729185,
  17807202930945, 281487931937537, 18769045094432,
  481339449857, 18829438620705, 281544552940053,
  281484642558737, 281612432447249, 281548530253872,
  281548544807328, 281548062462224, 18705406754865,
  421443674640, 281492157702195, 281544773083424,
  281544772231201, 35253091959040, 282574508458320,
  17867332653072, 281488165834784, 281548295504404,
  35253092761601, 281548530253873, 4398064407616,
  281548062462225, 3311721784080, 281544510931218,
  3368093433872, 281492157702196, 3372086203169,
  180674887697, 35253092811264, 282574509310544,
  17867333505296, 18829438620707, 3371851456544,
  281484642558739, 35253092761602, 281548530253874,
  361079255553, 17807202980610, 281480431403024,
  281544510931219, 3368093433873, 18761105023232,
  35253093663488, 35253092811265, 282574509310545
]

private def covers : List ℕ → ℕ → Bool
  | [], u => decide (146680474 < u)
  | c :: cs, u =>
    let l := decode c
    let v := weight l
    let ep := v + (24 - l.length)
    if l.length ≤ 24 ∧ v ≤ u ∧ u ≤ ep then
      covers cs (ep + 1)
    else false

private theorem covers_sound (cs : List ℕ) (u : ℕ)
    (hu : 146678274 ≤ u)
    (hc : covers cs u = true) :
    ∀ N, u ≤ N → N ≤ 146680474 → Rep 24 N := by
  induction cs generalizing u with
  | nil =>
    have ht : decide (146680474 < u) = true := hc
    have hh : 146680474 < u := of_decide_eq_true ht
    intro N hNu hN
    omega
  | cons c cs ih =>
    let l := decode c
    let v := weight l
    let ep := v + (24 - l.length)
    change
      (if l.length ≤ 24 ∧ v ≤ u ∧ u ≤ ep then
        covers cs (ep + 1)
      else false) = true at hc
    by_cases hg : l.length ≤ 24 ∧ v ≤ u ∧ u ≤ ep
    · rw [if_pos hg] at hc
      intro N hNu hN
      by_cases hsmall : N ≤ ep
      · exact code_rep c N
          (hu.trans hNu) hg.1
          (hg.2.1.trans hNu) hsmall
      · exact ih (ep + 1)
          (by have := hg.2.2; omega)
          hc N (by omega) hN
    · rw [if_neg hg] at hc
      contradiction

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem certificate_ok :
    covers certificate 146678274 = true := by
  decide

private def Interval (s W : ℕ) : Prop :=
  ∀ N, 146678274 ≤ N →
    N ≤ 146678274 + W → Rep s N

private theorem seed : Interval 24 2200 := by
  intro N hN hU
  exact covers_sound certificate 146678274
    (by decide) certificate_ok N hN (by omega)

private theorem shrink {s W V : ℕ}
    (h : Interval s W) (hv : V ≤ W) :
    Interval s V := by
  intro N hN hV
  exact h N hN
    (hV.trans (Nat.add_le_add_left hv _))

private def gap (x : ℕ) : ℕ :=
  7 * x ^ 6 + 21 * x ^ 5 + 35 * x ^ 4 +
    35 * x ^ 3 + 21 * x ^ 2 + 7 * x + 1

private theorem gap_id (x : ℕ) :
    (x + 1) ^ 7 = x ^ 7 + gap x := by
  unfold gap
  ring

private theorem gap_mono {x y : ℕ}
    (h : x ≤ y) : gap x ≤ gap y := by
  unfold gap
  gcongr

private theorem gap_le (x : ℕ) :
    gap x ≤ 7 * (x + 1) ^ 6 := by
  have h :
      7 * (x + 1) ^ 6 =
        gap x + (21 * x ^ 5 + 70 * x ^ 4 +
          105 * x ^ 3 + 84 * x ^ 2 + 35 * x + 6) := by
    unfold gap
    ring
  rw [h]
  exact Nat.le_add_right _ _

private theorem extend {s W m : ℕ}
    (hI : Interval s W)
    (hgap : ∀ i < m, (i + 1) ^ 7 ≤ i ^ 7 + W + 1) :
    Interval (s + 1) (W + m ^ 7) := by
  induction m with
  | zero =>
    intro N hN hU
    have hU' : N ≤ 146678274 + W := by
      simpa using hU
    exact rep_mono (hI N hN hU') (Nat.le_succ s)
  | succ m ih =>
    intro N hN hU
    change N ≤ 146678274 + (W + (m + 1) ^ 7) at hU
    by_cases hsmall : N ≤ 146678274 + (W + m ^ 7)
    · exact ih
        (fun i hi => hgap i (by omega))
        N hN hsmall
    · have hd := hgap m (Nat.lt_succ_self m)
      let v := N - (m + 1) ^ 7
      have hv : 146678274 ≤ v := by
        dsimp [v]
        omega
      have hV : v ≤ 146678274 + W := by
        dsimp [v]
        omega
      have he : v + (m + 1) ^ 7 = N := by
        dsimp [v]
        omega
      have hr := rep_add (hI v hv hV)
        (show 0 < v by omega)
        (show 0 < m + 1 by omega)
      rw [he] at hr
      exact hr

private theorem extend_exact {s W m : ℕ}
    (hI : Interval s W)
    (hm : gap (m - 1) ≤ W + 1) :
    Interval (s + 1) (W + m ^ 7) := by
  apply extend hI
  intro i hi
  have him : i ≤ m - 1 := by omega
  have hg := (gap_mono him).trans hm
  rw [gap_id]
  omega

private def early : List ℕ :=
  [3, 3, 3, 3, 3, 3, 4, 4, 4, 5, 5,
   6, 6, 7, 8, 9, 10, 12, 14, 17, 21,
   26, 34, 46, 64, 94, 147, 246, 447]

private def widthAfter : List ℕ → ℕ → ℕ
  | [], W => W
  | m :: ms, W => widthAfter ms (W + m ^ 7)

private def validSteps : List ℕ → ℕ → Bool
  | [], _ => true
  | m :: ms, W =>
    if gap (m - 1) ≤ W + 1 then
      validSteps ms (W + m ^ 7)
    else false

private theorem grow (ms : List ℕ) (s W : ℕ)
    (hc : validSteps ms W = true)
    (hI : Interval s W) :
    Interval (s + ms.length) (widthAfter ms W) := by
  induction ms generalizing s W with
  | nil =>
    simpa [widthAfter] using hI
  | cons m ms ih =>
    change
      (if gap (m - 1) ≤ W + 1 then
        validSteps ms (W + m ^ 7)
      else false) = true at hc
    by_cases hm : gap (m - 1) ≤ W + 1
    · rw [if_pos hm] at hc
      have h := ih (s + 1) (W + m ^ 7)
        hc (extend_exact hI hm)
      have he :
          s + (m :: ms).length =
            (s + 1) + ms.length := by
        simp only [List.length_cons]
        omega
      rw [he]
      exact h
    · rw [if_neg hm] at hc
      contradiction

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem early_ok :
    validSteps early 2200 = true := by
  decide

set_option maxRecDepth 10000 in
private theorem early_width :
    (2 : ℕ) ^ 61 ≤ widthAfter early 2200 := by
  decide

private theorem initial : Interval 53 (2 ^ 61) := by
  have h := grow early 24 2200 early_ok seed
  change Interval 53 (widthAfter early 2200) at h
  exact shrink h early_width

private def expNext (e : ℕ) : ℕ :=
  7 * ((e - 3) / 6)

private def expIter : ℕ → ℕ
  | 0 => 61
  | j + 1 => expNext (expIter j)

private theorem expNext_ge {e : ℕ}
    (he : 61 ≤ e) :
    e ≤ expNext e := by
  unfold expNext
  omega

private theorem exp_ge (j : ℕ) :
    61 ≤ expIter j := by
  induction j with
  | zero => decide
  | succ j ih =>
    change 61 ≤ expNext (expIter j)
    exact ih.trans (expNext_ge ih)

private theorem exp_step {s e : ℕ}
    (he : 61 ≤ e)
    (hI : Interval s (2 ^ e)) :
    Interval (s + 1) (2 ^ expNext e) := by
  let q := (e - 3) / 6
  let m : ℕ := 2 ^ q
  have hq : 3 + q * 6 ≤ e := by
    dsimp [q]
    omega
  have hm : 7 * m ^ 6 ≤ (2 : ℕ) ^ e := by
    calc
      7 * m ^ 6 ≤ (2 : ℕ) ^ 3 * m ^ 6 :=
        Nat.mul_le_mul_right _ (by decide)
      _ = (2 : ℕ) ^ (3 + q * 6) := by
        change (2 : ℕ) ^ 3 * ((2 : ℕ) ^ q) ^ 6 = _
        rw [← pow_mul, ← pow_add]
      _ ≤ (2 : ℕ) ^ e :=
        Nat.pow_le_pow_right (by decide) hq
  have hg :
      ∀ i < m, (i + 1) ^ 7 ≤ i ^ 7 + 2 ^ e + 1 := by
    intro i hi
    have hil : i + 1 ≤ m := by omega
    have hip : (i + 1) ^ 6 ≤ m ^ 6 :=
      Nat.pow_le_pow_left hil 6
    have hmul :=
      (Nat.mul_le_mul_left 7 hip).trans hm
    have hgl := gap_le i
    rw [gap_id]
    omega
  have hp : (2 : ℕ) ^ expNext e = m ^ 7 := by
    change (2 : ℕ) ^ (7 * q) = ((2 : ℕ) ^ q) ^ 7
    rw [← pow_mul, Nat.mul_comm 7 q]
  apply shrink (extend hI hg)
  rw [hp]
  exact Nat.le_add_left _ _

private theorem exp_interval (j : ℕ) :
    Interval (53 + j) (2 ^ expIter j) := by
  induction j with
  | zero =>
    exact initial
  | succ j ih =>
    change Interval (53 + j + 1)
      (2 ^ expNext (expIter j))
    exact exp_step (exp_ge j) ih

set_option maxRecDepth 10000 in
private theorem exp_final :
    2380000 ≤ expIter 75 := by
  decide

private theorem upper_rep (N : ℕ)
    (hN : 146678274 ≤ N)
    (hU : N ≤ 2 ^ 2380000) :
    Rep 128 N := by
  have hp :
      (2 : ℕ) ^ 2380000 ≤ 2 ^ expIter 75 :=
    Nat.pow_le_pow_right (by decide) exp_final
  have hI := exp_interval 75
  exact hI N hN
    (hU.trans (hp.trans (Nat.le_add_left _ _)))

private def smallCode : ℕ → ℕ
  | 2 => 128
  | 3 => 4363
  | 4 => 460851
  | 5 => 51184670
  | 6 => 12918787650
  | 7 => 2211925266233
  | 8 => 285877385562928
  | 9 => 144117387116219202
  | 10 => 36893489251293072693
  | 11 => 4740957343239599492175
  | 12 => 1213666633125255136282973
  | 13 => 310693954159762478077116695
  | 14 => 79537647542532990789772184144
  | _ => 0

private def smallList (n : ℕ) : List ℕ :=
  (List.range 14).flatMap fun i =>
    List.replicate (smallCode n / 256 ^ i % 256) (i + 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem small_rep (n : ℕ)
    (hn : 2 ≤ n) (hu : n < 15) :
    Rep 128 (n ^ 7) := by
  refine ⟨smallList n, ?_, ?_, ?_⟩ <;>
    interval_cases n <;> decide

private theorem rep_to_a {n s : ℕ}
    (h : Rep s (n ^ 7)) :
    a n ≤ s := by
  obtain ⟨l, hl, hw, hx⟩ := h
  have ha : a n ≤ l.length := by
    apply Nat.sInf_le
    refine ⟨l.get, ?_, ?_⟩
    · intro i
      obtain ⟨hip, hil⟩ := hx (l.get i) (List.get_mem l i)
      exact ⟨hip,
        (Nat.pow_lt_pow_iff_left
          (by decide : (7 : ℕ) ≠ 0)).mp hil⟩
    · have he := List.ofFn_comp' l.get
        (fun x : ℕ => x ^ 7)
      rw [List.ofFn_get] at he
      rw [← Fin.sum_ofFn, he]
      exact hw
  exact ha.trans hl

private theorem bound_to_power {n : ℕ}
    (hn : n ≤ 10 ^ 100000) :
    n ^ 7 ≤ 2 ^ 2380000 := by
  have h10 : (10 : ℕ) ^ 10 ≤ 2 ^ 34 := by decide
  have hb : n ≤ (2 : ℕ) ^ 340000 := by
    calc
      n ≤ (10 : ℕ) ^ 100000 := hn
      _ = ((10 : ℕ) ^ 10) ^ 10000 := by
        rw [← pow_mul]
      _ ≤ ((2 : ℕ) ^ 34) ^ 10000 :=
        Nat.pow_le_pow_left h10 _
      _ = (2 : ℕ) ^ 340000 := by
        rw [← pow_mul]
  calc
    n ^ 7 ≤ ((2 : ℕ) ^ 340000) ^ 7 :=
      Nat.pow_le_pow_left hb 7
    _ = (2 : ℕ) ^ 2380000 := by
      rw [← pow_mul]

theorem bounded_sevenths (n : ℕ)
    (hn : 2 ≤ n)
    (hcap : n ≤ 10 ^ 100000) :
    a n ≤ 128 := by
  by_cases hs : n < 15
  · exact rep_to_a (small_rep n hn hs)
  · have h15 : 15 ≤ n := le_of_not_gt hs
    have hlow : 146678274 ≤ n ^ 7 :=
      (show 146678274 ≤ (15 : ℕ) ^ 7 by decide).trans
        (Nat.pow_le_pow_left h15 7)
    exact rep_to_a (upper_rep (n ^ 7) hlow
      (bound_to_power hcap))

end SeventhPowerBounded

theorem OMA.solution : OMA.R_oeis_a252487_R1.H1 := by
  intro n hn hcap
  exact SeventhPowerBounded.bounded_sevenths n hn hcap
