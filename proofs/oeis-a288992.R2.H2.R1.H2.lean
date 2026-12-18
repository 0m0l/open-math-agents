import OMAReductions.R_oeis_a288992_R2_H2_R1

/-!
Proof of `oeis-a288992.R2.H2.R1.H2`: upper bound `28 * 528511 = 14798308` on the
emitted length of any 28-token packet after 20 pair-substitution steps.

Strategy: the pair substitution `step` maps binary words over the 3-token alphabet
`{A=[0,0,1,0], B=[0,0,1], C=[0,0,0]}` via a 3-state transducer. Grouping 4 levels
gives an 81-state transducer `trans4`, and 5 consecutive blocks equal 20 levels.
At each block we certify an exact integer potential `V : Fin 81 → ℕ` and token
weight vector `u : Fin 3 → ℕ` such that for all `s : Fin 81` and `t : Fin 3`,
`score v (trans4 s t).2 + V (trans4 s t).1 ≤ u t + V s`, yielding the uniform
upper bound `13959241 ≤ 14798308` for all states.
-/

namespace A288992H2Proof
open OMA.S_oeis_a288992 OMA.R_oeis_a288992_R2 OMA.R_oeis_a288992_R2_H2_R1

private def tok (p : Fin 3) : List ℕ :=
  if p = 0 then [0, 0, 1, 0] else if p = 1 then [0, 0, 1] else [0, 0, 0]

private def enc (w : List (Fin 3)) : List ℕ := w.flatMap tok

private def decBuf (b : Fin 3) : List ℕ :=
  match b.val with
  | 0 => []
  | 1 => [0]
  | _ => [1]

private def pendBuf : List ℕ → Fin 3
  | [] => 0
  | [x] => if x = 0 then 1 else 2
  | _ :: _ :: t => pendBuf t

private def step1Tok (b t : Fin 3) : Fin 3 × List (Fin 3) :=
  match b.val, t.val with
  | 0, 0 => (0, [0, 2])
  | 0, 1 => (2, [0])
  | 0, 2 => (1, [0])
  | 1, 0 => (1, [0, 1])
  | 1, 1 => (0, [0, 1])
  | 1, 2 => (0, [0, 0])
  | 2, 0 => (1, [2, 1])
  | 2, 1 => (0, [2, 1])
  | 2, 2 => (0, [2, 0])
  | _, _ => (0, [])

private def step1List : Fin 3 → List (Fin 3) → Fin 3 × List (Fin 3)
  | b, [] => (b, [])
  | b, t :: ts =>
    let r1 := step1Tok b t
    let r2 := step1List r1.1 ts
    (r2.1, r1.2 ++ r2.2)

private lemma step1List_append (b : Fin 3) (u v : List (Fin 3)) :
    step1List b (u ++ v) =
      let r1 := step1List b u
      let r2 := step1List r1.1 v
      (r2.1, r1.2 ++ r2.2) := by
  induction u generalizing b with
  | nil => simp [step1List]
  | cons t ts ih =>
    simp only [List.cons_append, step1List, ih, List.append_assoc]

private def IsBin (w : List ℕ) : Prop := ∀ n ∈ w, n ≤ 1

private lemma isBin_append {u v : List ℕ} (hu : IsBin u) (hv : IsBin v) : IsBin (u ++ v) := by
  intro n hn; rcases List.mem_append.mp hn with h | h
  · exact hu n h
  · exact hv n h

private lemma isBin_tok (t : Fin 3) : IsBin (tok t) := by
  fin_cases t <;> intro n hn <;> simp [tok] at hn <;> omega

private lemma isBin_enc (w : List (Fin 3)) : IsBin (enc w) := by
  induction w with
  | nil => intro n hn; simp [enc] at hn
  | cons t ts ih => simpa [enc, List.flatMap_cons] using isBin_append (isBin_tok t) ih

private lemma isBin_decBuf (b : Fin 3) : IsBin (decBuf b) := by
  fin_cases b <;> intro n hn <;> simp [decBuf] at hn <;> omega

private lemma split_buf : ∀ (u v : List ℕ), IsBin u →
    pendBuf (u ++ v) = pendBuf (decBuf (pendBuf u) ++ v) ∧
    step (u ++ v) = step u ++ step (decBuf (pendBuf u) ++ v)
  | [], v, _ => by simp [pendBuf, decBuf, step]
  | [x], v, h => by
    have hx : x ≤ 1 := h x (by simp)
    interval_cases x <;> simp [pendBuf, decBuf, step]
  | a :: b :: t, v, h => by
    have ht : IsBin t := fun n hn => h n (by simp [hn])
    obtain ⟨hp, hs⟩ := split_buf t v ht
    refine ⟨hp, ?_⟩
    rw [List.cons_append, List.cons_append, step_cons a b (t ++ v), step_cons a b t, hs, List.append_assoc]
    rfl

private lemma step1Tok_spec (b t : Fin 3) :
    pendBuf (decBuf b ++ tok t) = (step1Tok b t).1 ∧
    step (decBuf b ++ tok t) = enc (step1Tok b t).2 := by
  fin_cases b <;> fin_cases t <;> decide +kernel

private lemma step1List_spec (b : Fin 3) (w : List (Fin 3)) :
    pendBuf (decBuf b ++ enc w) = (step1List b w).1 ∧
    step (decBuf b ++ enc w) = enc (step1List b w).2 := by
  induction w generalizing b with
  | nil =>
    fin_cases b <;> decide +kernel
  | cons t ts ih =>
    simp only [enc, List.flatMap_cons, ← List.append_assoc, step1List]
    obtain ⟨hp1, hs1⟩ := split_buf (decBuf b ++ tok t) (enc ts) (isBin_append (isBin_decBuf b) (isBin_tok t))
    obtain ⟨hpb, hsb⟩ := step1Tok_spec b t
    rw [hpb] at hp1 hs1
    rw [hsb] at hs1
    obtain ⟨hp2, hs2⟩ := ih (step1Tok b t).1
    refine ⟨hp1.trans hp2, ?_⟩
    change step (decBuf b ++ tok t ++ enc ts) = enc ((step1Tok b t).2 ++ (step1List (step1Tok b t).1 ts).2)
    rw [hs1, hs2]
    simp [enc, List.flatMap_append]

-- 4-level transducer over `Fin 81` states
private def b0 (s : Fin 81) : Fin 3 := ⟨s.val % 3, by omega⟩
private def b1 (s : Fin 81) : Fin 3 := ⟨(s.val / 3) % 3, by omega⟩
private def b2 (s : Fin 81) : Fin 3 := ⟨(s.val / 9) % 3, by omega⟩
private def b3 (s : Fin 81) : Fin 3 := ⟨(s.val / 27) % 3, by omega⟩
private def pack4 (c0 c1 c2 c3 : Fin 3) : Fin 81 :=
  ⟨c0.val + 3 * (c1.val + 3 * (c2.val + 3 * c3.val)), by omega⟩

private def step4List (s : Fin 81) (w : List (Fin 3)) : Fin 81 × List (Fin 3) :=
  let r0 := step1List (b0 s) w
  let r1 := step1List (b1 s) r0.2
  let r2 := step1List (b2 s) r1.2
  let r3 := step1List (b3 s) r2.2
  (pack4 r0.1 r1.1 r2.1 r3.1, r3.2)

private def step4Tok (s : Fin 81) (t : Fin 3) : Fin 81 × List (Fin 3) :=
  step4List s [t]

private lemma pack4_proj (c0 c1 c2 c3 : Fin 3) :
    b0 (pack4 c0 c1 c2 c3) = c0 ∧
    b1 (pack4 c0 c1 c2 c3) = c1 ∧
    b2 (pack4 c0 c1 c2 c3) = c2 ∧
    b3 (pack4 c0 c1 c2 c3) = c3 := by
  fin_cases c0 <;> fin_cases c1 <;> fin_cases c2 <;> fin_cases c3 <;> decide +kernel

private lemma step4List_nil (s : Fin 81) : step4List s [] = (s, []) := by
  dsimp only [step4List, step1List]
  ext
  · dsimp only [pack4, b0, b1, b2, b3]; omega
  · rfl

private lemma step4List_append (s : Fin 81) (u v : List (Fin 3)) :
    step4List s (u ++ v) =
      let r1 := step4List s u
      let r2 := step4List r1.1 v
      (r2.1, r1.2 ++ r2.2) := by
  dsimp only [step4List]
  simp only [step1List_append, pack4_proj]

private lemma step4List_zero (w : List (Fin 3)) :
    enc (step4List 0 w).2 = step^[4] (enc w) := by
  dsimp only [step4List, b0, b1, b2, b3]
  have h0 := (step1List_spec 0 w).2
  have h1 := (step1List_spec 0 (step1List 0 w).2).2
  have h2 := (step1List_spec 0 (step1List 0 (step1List 0 w).2).2).2
  have h3 := (step1List_spec 0 (step1List 0 (step1List 0 (step1List 0 w).2).2).2).2
  have hd0 : decBuf 0 = [] := rfl
  rw [hd0, List.nil_append] at h0 h1 h2 h3
  change enc (step1List 0 (step1List 0 (step1List 0 (step1List 0 w).2).2).2).2 = step (step (step (step (enc w))))
  rw [← h3, ← h2, ← h1, ← h0]

-- 20-level transducer = 5 consecutive 4-level blocks
private abbrev S20 := Fin 81 × Fin 81 × Fin 81 × Fin 81 × Fin 81

private def init20 : S20 := (0, 0, 0, 0, 0)

private def step20List (s : S20) (w : List (Fin 3)) : S20 × List (Fin 3) :=
  let r0 := step4List s.1 w
  let r1 := step4List s.2.1 r0.2
  let r2 := step4List s.2.2.1 r1.2
  let r3 := step4List s.2.2.2.1 r2.2
  let r4 := step4List s.2.2.2.2 r3.2
  ((r0.1, r1.1, r2.1, r3.1, r4.1), r4.2)

private lemma step20List_append (s : S20) (u v : List (Fin 3)) :
    step20List s (u ++ v) =
      let r1 := step20List s u
      let r2 := step20List r1.1 v
      (r2.1, r1.2 ++ r2.2) := by
  rcases s with ⟨s0, s1, s2, s3, s4⟩
  dsimp only [step20List]
  simp only [step4List_append]

private lemma step20List_init (w : List (Fin 3)) :
    enc (step20List init20 w).2 = step^[20] (enc w) := by
  dsimp only [step20List, init20]
  rw [step4List_zero, step4List_zero, step4List_zero, step4List_zero, step4List_zero]
  simp only [← Function.iterate_add_apply]

-- Linear token scores and integer potential verification
private def wScore (u0 u1 u2 : ℕ) : List (Fin 3) → ℕ
  | [] => 0
  | t :: ts => (match t.val with | 0 => u0 | 1 => u1 | _ => u2) + wScore u0 u1 u2 ts

private lemma wScore_append (u0 u1 u2 : ℕ) (a b : List (Fin 3)) :
    wScore u0 u1 u2 (a ++ b) = wScore u0 u1 u2 a + wScore u0 u1 u2 b := by
  induction a with
  | nil => simp [wScore]
  | cons t ts ih => simp [wScore, ih, Nat.add_assoc]

private lemma enc_length_eq_wScore (w : List (Fin 3)) :
    (enc w).length = wScore 4 3 3 w := by
  induction w with
  | nil => rfl
  | cons t ts ih =>
    simp only [enc, List.flatMap_cons, List.length_append, wScore, ← ih]
    fin_cases t <;> rfl

private lemma wScore_le_mul (u0 u1 u2 M : ℕ) (h0 : u0 ≤ M) (h1 : u1 ≤ M) (h2 : u2 ≤ M)
    (w : List (Fin 3)) : wScore u0 u1 u2 w ≤ w.length * M := by
  induction w with
  | nil => simp [wScore]
  | cons t ts ih =>
    simp only [wScore, List.length_cons, Nat.succ_mul]
    fin_cases t <;> simp <;> omega

private lemma step4_potential_bound
    (v0 v1 v2 u0 u1 u2 spread : ℕ) (V : Fin 81 → ℕ)
    (hVmax : ∀ s : Fin 81, V s ≤ spread)
    (hstep : ∀ s : Fin 81, ∀ t : Fin 3,
      wScore v0 v1 v2 (step4Tok s t).2 + V (step4Tok s t).1 ≤
        (match t.val with | 0 => u0 | 1 => u1 | _ => u2) + V s)
    (s : Fin 81) (w : List (Fin 3)) :
    wScore v0 v1 v2 (step4List s w).2 ≤ wScore u0 u1 u2 w + spread := by
  suffices h : wScore v0 v1 v2 (step4List s w).2 + V (step4List s w).1 ≤ wScore u0 u1 u2 w + V s by
    have hm := hVmax s
    omega
  induction w generalizing s with
  | nil => simp [step4List_nil, wScore]
  | cons t ts ih =>
    have hcons : t :: ts = [t] ++ ts := rfl
    rw [hcons, step4List_append]
    dsimp only []
    rw [wScore_append]
    have h1 := hstep s t
    have h2 := ih (step4List s [t]).1
    change wScore v0 v1 v2 (step4List s [t]).2 + V (step4List s [t]).1 ≤ _ + V s at h1
    simp only [wScore, List.cons_append, List.nil_append] at *
    omega

private def V0Arr : Array ℕ := #[0, 11, 6, 5, 14, 14, 4, 16, 19, 3, 14, 9, 9, 19, 19, 8, 17, 19, 2, 14, 19, 8, 16, 14, 19, 19, 19, 2, 14, 8, 7, 19, 19, 6, 14, 19, 5, 16, 11, 19, 19, 19, 19, 19, 19, 4, 16, 19, 10, 18, 16, 19, 19, 19, 3, 15, 19, 9, 19, 15, 19, 19, 19, 4, 19, 19, 10, 19, 19, 7, 16, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19]
private def V0 (s : Fin 81) : ℕ := V0Arr.getD s.val 0

private lemma V0_le : ∀ s : Fin 81, V0 s ≤ 19 := by decide +kernel
private lemma V0_step : ∀ s : Fin 81, ∀ t : Fin 3,
    wScore 4 3 3 (step4Tok s t).2 + V0 (step4Tok s t).1 ≤
      (match t.val with | 0 => 41 | 1 => 29 | _ => 35) + V0 s := by
  decide +kernel

private def V1Arr : Array ℕ := #[0, 126, 68, 57, 140, 151, 50, 175, 202, 31, 148, 99, 98, 202, 202, 95, 187, 202, 27, 145, 202, 84, 173, 153, 202, 202, 202, 23, 141, 84, 77, 202, 202, 57, 195, 202, 56, 174, 117, 202, 202, 202, 202, 202, 202, 37, 174, 202, 104, 202, 174, 202, 202, 202, 35, 160, 202, 92, 202, 160, 202, 202, 202, 50, 202, 202, 108, 202, 202, 74, 157, 202, 202, 202, 202, 202, 202, 202, 202, 202, 202]
private def V1 (s : Fin 81) : ℕ := V1Arr.getD s.val 0

private lemma V1_le : ∀ s : Fin 81, V1 s ≤ 202 := by decide +kernel
private lemma V1_step : ∀ s : Fin 81, ∀ t : Fin 3,
    wScore 41 29 35 (step4Tok s t).2 + V1 (step4Tok s t).1 ≤
      (match t.val with | 0 => 430 | 1 => 305 | _ => 362) + V1 s := by
  decide +kernel

private def V2Arr : Array ℕ := #[0, 1233, 713, 588, 1470, 1584, 509, 1821, 2115, 316, 1549, 1029, 1029, 2115, 2115, 985, 1946, 2115, 283, 1595, 2115, 882, 1810, 1595, 2115, 2115, 2115, 237, 1470, 871, 803, 2115, 2115, 610, 2036, 2115, 588, 1821, 1222, 2115, 2115, 2115, 2115, 2115, 2115, 384, 1810, 2115, 1097, 2115, 1775, 2115, 2115, 2115, 362, 1674, 2115, 961, 2115, 1674, 2115, 2115, 2115, 520, 2115, 2115, 1119, 2115, 2115, 733, 1650, 2115, 2115, 2115, 2115, 2115, 2115, 2115, 2115, 2115, 2115]
private def V2 (s : Fin 81) : ℕ := V2Arr.getD s.val 0

private lemma V2_le : ∀ s : Fin 81, V2 s ≤ 2115 := by decide +kernel
private lemma V2_step : ∀ s : Fin 81, ∀ t : Fin 3,
    wScore 430 305 362 (step4Tok s t).2 + V2 (step4Tok s t).1 ≤
      (match t.val with | 0 => 4491 | 1 => 3179 | _ => 3778) + V2 s := by
  decide +kernel

private def V3Arr : Array ℕ := #[0, 12870, 7446, 6134, 15340, 16538, 5310, 19004, 22073, 3289, 16160, 10735, 10735, 22073, 22073, 10290, 20316, 22073, 2955, 16648, 22073, 9202, 18894, 16648, 22073, 22073, 22073, 2466, 15336, 9092, 8379, 22073, 22073, 6358, 21250, 22073, 6134, 19004, 12760, 22073, 22073, 22073, 22073, 22073, 22073, 4002, 18894, 22073, 11448, 22073, 18515, 22073, 22073, 22073, 3778, 17472, 22073, 10026, 22073, 17472, 22073, 22073, 22073, 5421, 22073, 22073, 11668, 22073, 22073, 7622, 17207, 22073, 22073, 22073, 22073, 22073, 22073, 22073, 22073, 22073, 22073]
private def V3 (s : Fin 81) : ℕ := V3Arr.getD s.val 0

private lemma V3_le : ∀ s : Fin 81, V3 s ≤ 22073 := by decide +kernel
private lemma V3_step : ∀ s : Fin 81, ∀ t : Fin 3,
    wScore 4491 3179 3778 (step4Tok s t).2 + V3 (step4Tok s t).1 ≤
      (match t.val with | 0 => 46884 | 1 => 33191 | _ => 39438) + V3 s := by
  decide +kernel

private def V4Arr : Array ℕ := #[0, 134358, 77724, 64032, 160150, 172644, 55434, 198389, 230428, 34342, 168700, 112067, 112067, 230428, 230428, 107414, 212082, 230428, 30840, 173796, 230428, 96071, 197238, 173796, 230428, 230428, 230428, 25745, 160102, 94920, 87474, 230428, 230428, 66382, 221831, 230428, 64032, 198389, 133206, 230428, 230428, 230428, 230428, 230428, 230428, 41788, 197238, 230428, 119513, 230428, 193294, 230428, 230428, 230428, 39438, 182393, 230428, 104668, 230428, 182393, 230428, 230428, 230428, 56586, 230428, 230428, 121816, 230428, 230428, 79586, 179648, 230428, 230428, 230428, 230428, 230428, 230428, 230428, 230428, 230428, 230428]
private def V4 (s : Fin 81) : ℕ := V4Arr.getD s.val 0

private lemma V4_le : ∀ s : Fin 81, V4 s ≤ 230428 := by decide +kernel
private lemma V4_step : ∀ s : Fin 81, ∀ t : Fin 3,
    wScore 46884 33191 39438 (step4Tok s t).2 + V4 (step4Tok s t).1 ≤
      (match t.val with | 0 => 489443 | 1 => 346488 | _ => 411718) + V4 s := by
  decide +kernel

private lemma step20_len_bound (s : S20) (q : List (Fin 3)) (hq : q.length = 28) :
    (enc (step20List s q).2).length ≤ 28 * 528511 := by
  rw [enc_length_eq_wScore]
  dsimp only [step20List]
  set r0 := step4List s.1 q
  set r1 := step4List s.2.1 r0.2
  set r2 := step4List s.2.2.1 r1.2
  set r3 := step4List s.2.2.2.1 r2.2
  set r4 := step4List s.2.2.2.2 r3.2
  have hb0 : wScore 4 3 3 r4.2 ≤ wScore 41 29 35 r3.2 + 19 :=
    step4_potential_bound 4 3 3 41 29 35 19 V0 V0_le V0_step s.2.2.2.2 r3.2
  have hb1 : wScore 41 29 35 r3.2 ≤ wScore 430 305 362 r2.2 + 202 :=
    step4_potential_bound 41 29 35 430 305 362 202 V1 V1_le V1_step s.2.2.2.1 r2.2
  have hb2 : wScore 430 305 362 r2.2 ≤ wScore 4491 3179 3778 r1.2 + 2115 :=
    step4_potential_bound 430 305 362 4491 3179 3778 2115 V2 V2_le V2_step s.2.2.1 r1.2
  have hb3 : wScore 4491 3179 3778 r1.2 ≤ wScore 46884 33191 39438 r0.2 + 22073 :=
    step4_potential_bound 4491 3179 3778 46884 33191 39438 22073 V3 V3_le V3_step s.2.1 r0.2
  have hb4 : wScore 46884 33191 39438 r0.2 ≤ wScore 489443 346488 411718 q + 230428 :=
    step4_potential_bound 46884 33191 39438 489443 346488 411718 230428 V4 V4_le V4_step s.1 q
  have htop := wScore_le_mul 489443 346488 411718 489443 (by omega) (by omega) (by omega) q
  rw [hq] at htop
  omega

theorem main_proof : OMA.R_oeis_a288992_R2_H2_R1.H2 := by
  intro p _
  apply (OMA.R_oeis_a288992_R2_H2_R1.minimumCost_iff 20 _ rfl (fun u v => by
    change -((u ++ v).length : ℤ) = -(u.length : ℤ) + -(v.length : ℤ)
    simp [List.length_append]; ring) 28 _ _).mpr
  intro q hq
  have hpk := congrArg List.length (OMA.R_oeis_a288992_R2_H2_R1.packet 20 p q)
  have hmy : step^[20] (enc (p ++ q)) =
      step^[20] (enc p) ++ enc (step20List (step20List init20 p).1 q).2 := by
    rw [← step20List_init (p ++ q), step20List_append, ← step20List_init p]
    simp only [enc, List.flatMap_append]
  have hmy_len := congrArg List.length hmy
  simp only [List.length_append] at hpk hmy_len
  have heq := Nat.add_left_cancel (hpk.symm.trans hmy_len)
  have hbound := step20_len_bound (step20List init20 p).1 q hq
  exact Int.neg_le_neg (by exact_mod_cast (heq.trans_le hbound))

end A288992H2Proof

theorem OMA.solution : OMA.R_oeis_a288992_R2_H2_R1.H2 := A288992H2Proof.main_proof
