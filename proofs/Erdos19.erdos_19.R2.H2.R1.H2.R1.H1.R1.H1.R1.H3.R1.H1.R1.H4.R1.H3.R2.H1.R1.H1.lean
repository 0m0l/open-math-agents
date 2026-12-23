import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R2_H1_R1

-- Reused by lts-wiki: OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R2_H1_R1.H1 states the same proposition as OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1.H1,
-- solved in proofs/Erdos19.erdos_19.R1.H1.R1.H1.R1.H3.R1.H1.R1.H4.R1.H3.R1.H1.R1.H1.lean (LTS 94e2497). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/94e24970f23ea3dd51eaf0be3196f2c03c2e599f/proofs/Erdos19.erdos_19.R1.H1.R1.H1.R1.H3.R1.H1.R1.H4.R1.H3.R1.H1.R1.H1.lean (via LTS Wiki)

/-!
# Proof of `Erdos19.erdos_19.R1.H1.R1.H1.R1.H3.R1.H1.R1.H4.R1.H3.R1.H1.R1.H1`

Closes all 53 aggregate support-size profiles (`prof ∉ hardProfs5`) for `n = 13, χ'(L₃) = 6, |W| = 12`
via a pure `Bool` Step-A reachability verification (`agg53_ok : decide +kernel`) and its soundness proof
using the matching-matroid lex-maximizer from `E19N13H3H1Shared`.
-/

namespace E19N13H3H1Agg


private abbrev minCost6 (s : ℕ) : ℕ :=
  match s with
  | 3 => 2 | 4 => 5 | 5 => 9 | 6 => 4 | 7 => 7
  | 8 => 10 | 9 => 6 | 10 => 9 | 11 => 12 | 12 => 8
  | _ => 99

private abbrev minHb6 (s : ℕ) : ℕ :=
  match s with
  | 3 => 2 | 4 => 6 | 5 => 10 | 6 => 4 | 7 => 8
  | 8 => 12 | 9 => 6 | 10 => 10 | 11 => 14 | 12 => 8
  | _ => 99

private abbrev minSharp6 (s : ℕ) : ℕ :=
  match s with
  | 3 => 3 | 4 => 6 | 5 => 10 | 6 => 6 | 7 => 9
  | 8 => 12 | 9 => 9 | 10 => 12 | 11 => 15 | 12 => 12
  | _ => 99

private abbrev maxVc6 (s : ℕ) : ℕ :=
  match s with
  | 3 => 1 | 4 => 0 | 5 => 0 | 6 => 6 | 7 => 3
  | 8 => 3 | 9 => 9 | 10 => 6 | 11 => 6 | 12 => 12
  | _ => 0

private abbrev maxV10Both (prof : List ℕ) : ℕ :=
  let lb1 := (prof.map minHb6).sum
  let lb2 := (prof.map minSharp6).sum
  let hCap := Nat.min 12 (prof.map maxVc6).sum
  let sSum := prof.sum
  (List.range (hCap + 1)).foldl (fun best h =>
    if lb1 ≤ h + (12 - h) * (11 - h) / 2 &&
       lb2 ≤ 2 * h + (12 - h) * (11 - h) / 2 &&
       4 * h + sSum ≤ 60 then h else best) 0

private def insDesc (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if y ≤ x then x :: y :: ys else y :: insDesc x ys

private abbrev sortNatDesc (l : List ℕ) : List ℕ :=
  l.foldl (fun acc x => insDesc x acc) []

private abbrev hardProfs5 : List (List ℕ) :=
  [[6, 6, 6, 6, 3, 3], [7, 6, 6, 6, 3, 3], [9, 6, 6, 6, 3, 3], [6, 6, 6, 6, 4, 3], [6, 6, 6, 6, 6, 3]]

/- ============================================================================
   SECTION 1: PURE COMPUTABLE `Bool` AGGREGATE CHECKER (BEFORE `Classical`)
   ============================================================================ -/

private def insertDedup {α : Type} [BEq α] (x : α) (xs : List α) : List α :=
  if xs.elem x then xs else x :: xs

private def top2Sum (ds : List ℕ) : ℕ :=
  let p := ds.foldl (fun (ab : ℕ × ℕ) d =>
    if ab.1 ≤ d then (d, ab.1) else if ab.2 ≤ d then (ab.1, d) else ab) (0, 0)
  p.1 + p.2

private def pairOk (n q : ℕ) (ds : List ℕ) : Bool :=
  if ds.length < 2 then true else top2Sum ds + q ≤ n

private def repNat (x : ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 => x :: repNat x k

-- Aggregate state: (cu, cl, s1u, s1l, s2l, hv, s1v, s2v)
private abbrev AggSt := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

private def aggTotUb (nb s n c : ℕ) (no5 uForces : Bool) (dLo : ℕ) : ℕ :=
  if nb == 0 then
    if s == 11 then 0
    else if s == 10 || s == 4 || s == 3 then 1
    else if s == 9 || s == 7 || s == 5 then 2
    else if s == 6 && no5 then 1
    else 3
  else if nb == 1 && s == 6 && no5 then 1
  else if c ≤ 2 && dLo ≥ 1 then
    Nat.min (n - 2) (if n < 2 * dLo + 2 then 1 else n - 2 * dLo)
  else
    if uForces then n - 2 else n

private abbrev aggNo5 (has5 : Bool) (s s0 : ℕ) : Bool := !has5 || (s ≥ 6 && s0 ≤ 10)

private abbrev aggUForces (cu duC s1u duS1 : ℕ) : Bool := (cu > 0 && duC ≥ 1) || (s1u > 0 && duS1 ≥ 1)

private abbrev aggNextSt (c cu cl s1u s1l s2l hv s1v s2v qu q1v q2v q1l q2l totUb : ℕ) : AggSt :=
  if c ≥ 4 then (cu + qu, cl + q1l, s1u - qu, s1l - q1l, 0, hv + q1v, (s1v - q1v) + q2v, if c < 5 then s2v - q2v else 0)
  else (cu + qu, cl + q1l, s1u - qu, (s1l - q1l) + q2l, (s2l - q2l) + (if c ≤ 2 then (totUb - (qu + q1v + q2v + q1l)) - q2l else 0), hv + q1v, (s1v - q1v) + q2v, s2v - q2v)

private def aggStepOne (s0 s n c nb : ℕ) (has5 uNeed6 s1lFirst : Bool) (st : AggSt) : Option (List AggSt) :=
  let (cu, cl, s1u, s1l, s2l, hv, s1v, s2v) := st
  if s == 12 then
    if cu > 0 then none
    else some [(cu + s1u, cl, 0, s1l, s2l, hv, s1v, s2v)]
  else
    let duC  := (12 - nb) - s
    let duS1 := (12 - nb) - s
    let dLo  := 8 - s
    let dHv  := (if s0 == 12 then Nat.min 10 (12 - nb) else Nat.min 10 (13 - nb)) - s
    let dS1v := (if s0 == 12 then Nat.min 10 (11 - nb) else Nat.min 10 (12 - nb)) - s
    let dS2v := (if s0 == 12 then Nat.min 10 (10 - nb) else Nat.min 10 (11 - nb)) - s
    let no5  := aggNo5 has5 s s0
    let ctot := cu + cl + hv
    let dCmin :=
      let a := if cu > 0 then duC else 99
      let b := if cl > 0 then Nat.min a dLo else a
      if hv > 0 then Nat.min b dHv else b
    if ctot > 0 && ctot > dCmin then none
    else
      let uForces := aggUForces cu duC s1u duS1
      let totUb := aggTotUb nb s n c no5 uForces dLo
      let pS1H := ctot + s1u + s1v
      (List.range (s1u + 1)).foldl (fun accOpt qu =>
        match accOpt with
        | none => none
        | some acc0 =>
          if nb == 0 && qu > 0 then some acc0
          else if qu > totUb then some acc0
          else
            (List.range (Nat.min s1v (totUb - qu) + 1)).foldl (fun accOpt1 q1v =>
              match accOpt1 with
              | none => none
              | some acc1 =>
                let q1H := qu + q1v
                if (qu ≥ 1 && duS1 + q1H > pS1H) || (q1v ≥ 1 && dS1v + q1H > pS1H) then some acc1
                else if c == 5 && s == 3 && q1v ≥ 2 && s1v < 6 then some acc1
                else
                  let dsH := repNat duS1 qu ++ repNat dS1v q1v
                  if !pairOk n q1H dsH then some acc1
                  else if (hv + q1v) + (if uNeed6 then 0 else cu + qu) > 1 then none
                  else if !s1lFirst then
                    let q2vCap := if nb == 0 && s == 9 && s0 == 9 then 0 else if c ≤ 4 then Nat.min s2v (totUb - q1H) else 0
                    let pS2H := pS1H + (if c ≤ 4 then s2v else 0)
                    let acc2 := (List.range (q2vCap + 1)).foldl (fun a2 q2v =>
                      let qH := q1H + q2v
                      if q2v ≥ 1 && dS2v + qH > pS2H then a2
                      else if c == 4 && s == 3 && q2v ≥ 2 && s2v < 6 then a2
                      else
                        let ds12 := dsH ++ repNat dS2v q2v
                        if !pairOk n qH ds12 then a2
                        else
                          let pS1l := pS2H + s1l
                          (List.range (Nat.min s1l (totUb - qH) + 1)).foldl (fun a3 q1l =>
                            let q1 := qH + q1l
                            if q1l ≥ 1 && dLo + q1 > pS1l then a3
                            else
                              let ds123 := ds12 ++ repNat dLo q1l
                              if !pairOk n q1 ds123 then a3
                              else if c ≥ 4 then
                                let ns := (cu + qu, cl + q1l, s1u - qu, s1l - q1l, 0, hv + q1v, (s1v - q1v) + q2v, if c < 5 then s2v - q2v else 0)
                                insertDedup ns a3
                              else
                                let rem2 := totUb - q1
                                (List.range (Nat.min s2l rem2 + 1)).foldl (fun a4 q2l =>
                                  let ds1234 := ds123 ++ repNat dLo q2l
                                  if !pairOk n (q1 + q2l) ds1234 then a4
                                  else
                                    let q3l := if c ≤ 2 then rem2 - q2l else 0
                                    let ns := (cu + qu, cl + q1l, s1u - qu, (s1l - q1l) + q2l, (s2l - q2l) + q3l, hv + q1v, (s1v - q1v) + q2v, s2v - q2v)
                                    insertDedup ns a4) a3) a2) acc1
                    some acc2
                  else
                    let pS1l := pS1H + s1l
                    let acc2 := (List.range (Nat.min s1l (totUb - q1H) + 1)).foldl (fun a2 q1l =>
                      let q1 := q1H + q1l
                      if q1l ≥ 1 && dLo + q1 > pS1l then a2
                      else
                        let ds1 := dsH ++ repNat dLo q1l
                        if !pairOk n q1 ds1 then a2
                        else
                          let q2vCap := if nb == 0 && s == 9 && s0 == 9 then 0 else if c ≤ 4 then Nat.min s2v (totUb - q1) else 0
                          let pS2H := pS1l + (if c ≤ 4 then s2v else 0)
                          (List.range (q2vCap + 1)).foldl (fun a3 q2v =>
                            let qH := q1 + q2v
                            if q2v ≥ 1 && dS2v + qH > pS2H then a3
                            else if c == 4 && s == 3 && q2v ≥ 2 && s2v < 6 then a3
                            else
                              let ds12 := ds1 ++ repNat dS2v q2v
                              if !pairOk n qH ds12 then a3
                              else if c ≥ 4 then
                                let ns := (cu + qu, cl + q1l, s1u - qu, s1l - q1l, 0, hv + q1v, (s1v - q1v) + q2v, if c < 5 then s2v - q2v else 0)
                                insertDedup ns a3
                              else
                                let rem2 := totUb - qH
                                (List.range (Nat.min s2l rem2 + 1)).foldl (fun a4 q2l =>
                                  let ds123 := ds12 ++ repNat dLo q2l
                                  if !pairOk n (qH + q2l) ds123 then a4
                                  else
                                    let q3l := if c ≤ 2 then rem2 - q2l else 0
                                    let ns := (cu + qu, cl + q1l, s1u - qu, (s1l - q1l) + q2l, (s2l - q2l) + q3l, hv + q1v, (s1v - q1v) + q2v, s2v - q2v)
                                    insertDedup ns a4) a3) a2) acc1
                    some acc2) (some acc0)) (some [])

private def runAggLoop (s0 : ℕ) (has5 uNeed6 s1lFirst : Bool) : List ℕ → ℕ → ℕ → List AggSt → Bool
  | [], _, _, _ => true
  | s :: rest, c, nb, states =>
      let res := states.foldl (fun accOpt st =>
        match accOpt with
        | none => none
        | some acc =>
          match aggStepOne s0 s (13 - s) c nb has5 uNeed6 s1lFirst st with
          | none => none
          | some nxt => some (nxt.foldl (fun a x => insertDedup x a) acc)) (some [])
      match res with
      | none => false
      | some nxt => runAggLoop s0 has5 uNeed6 s1lFirst rest (c + 1) (if s == 12 then nb else nb + 1) nxt

private def runAgg (prof : List ℕ) (s1lFirst : Bool) : Bool :=
  let s0 := prof.headD 0
  let has5 := prof.any (fun x => x == 5 || x == 8 || x == 11)
  let uNeed6 := s0 ≤ 11
  let hMax := maxV10Both prof
  let init : AggSt := (if uNeed6 then 1 else 0, 0, if uNeed6 then 0 else 1, 0, 0, 0, 0, hMax)
  runAggLoop s0 has5 uNeed6 s1lFirst prof 0 0 [init]

private def genProfsRec : ℕ → ℕ → List ℕ → List (List ℕ)
  | 0, _, acc => if (acc.map minCost6).sum ≤ 23 then [acc.reverse] else []
  | k + 1, hi, acc =>
      (List.range (hi - 2)).foldl (fun res d =>
        let s := hi - d
        res ++ genProfsRec k s (s :: acc)) []

private def allFeasibleProfs : List (List ℕ) := genProfsRec 6 12 []

private def aggProfs53 : List (List ℕ) :=
  allFeasibleProfs.filter (fun p => !hardProfs5.elem p)

private lemma agg53_ok : aggProfs53.all (fun p => runAgg p false || runAgg p true) = true := by
  decide +kernel

private lemma mem_insertDedup {α : Type} [BEq α] [LawfulBEq α] (x y : α) (xs : List α) :
    x ∈ insertDedup y xs ↔ x = y ∨ x ∈ xs := by
  dsimp only [insertDedup]
  split_ifs with h
  · have hy : y ∈ xs := List.mem_of_elem_eq_true h
    exact ⟨Or.inr, fun h1 => h1.elim (· ▸ hy) id⟩
  · simp

private lemma foldl_insertDedup_mem {α : Type} [BEq α] [LawfulBEq α]
    (l acc : List α) (x : α) :
    x ∈ l.foldl (fun a y => insertDedup y a) acc ↔ x ∈ acc ∨ x ∈ l := by
  induction l generalizing acc with
  | nil => simp
  | cons y ys ih =>
      simp only [List.foldl_cons, List.mem_cons]
      rw [ih, mem_insertDedup]; tauto

private lemma foldl_list_mono {α β : Type} (f : List α → β → List α)
    (hmono : ∀ a b x, x ∈ a → x ∈ f a b) (l : List β) (acc : List α) (x : α) (hx : x ∈ acc) :
    x ∈ l.foldl f acc := by
  induction l generalizing acc with
  | nil => exact hx
  | cons b bs ih => exact ih (f acc b) (hmono acc b x hx)

private lemma foldl_list_hit {α β : Type} (f : List α → β → List α)
    (hmono : ∀ a b x, x ∈ a → x ∈ f a b) (l : List β) (acc : List α) (b : β) (hb : b ∈ l)
    (x : α) (hstep : ∀ a, x ∈ f a b) : x ∈ l.foldl f acc := by
  induction l generalizing acc with
  | nil => cases hb
  | cons y ys ih =>
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hb with rfl | hys
      · exact foldl_list_mono f hmono ys (f acc b) x (hstep acc)
      · exact ih (f acc y) hys

private lemma foldl_opt_none {α β : Type} (g : List α → β → Option (List α))
    (l : List β) :
    l.foldl (fun accOpt b => match accOpt with | none => none | some a => g a b) none = none := by
  induction l with
  | nil => rfl
  | cons b bs ih => exact ih

private lemma foldl_opt_spec {α β : Type} (g : List α → β → Option (List α))
    (hmono : ∀ a b a', g a b = some a' → ∀ x ∈ a, x ∈ a')
    (l : List β) (acc res : List α)
    (hres : l.foldl (fun accOpt b => match accOpt with | none => none | some a => g a b) (some acc) = some res) :
    (∀ x ∈ acc, x ∈ res) ∧
    (∀ b ∈ l, ∃ a a', g a b = some a' ∧ ∀ x ∈ a', x ∈ res) := by
  induction l generalizing acc with
  | nil =>
      simp only [List.foldl_nil, Option.some.injEq] at hres; subst hres
      exact ⟨fun _ h => h, fun _ h => by cases h⟩
  | cons y ys ih =>
      simp only [List.foldl_cons] at hres
      cases hg : g acc y with
      | none => rw [hg, foldl_opt_none] at hres; cases hres
      | some a1 =>
          rw [hg] at hres
          obtain ⟨h1, h2⟩ := ih (acc := a1) hres
          refine ⟨fun x hx => h1 x (hmono acc y a1 hg x hx), fun b hb => ?_⟩
          rcases List.mem_cons.mp hb with rfl | hys
          · exact ⟨acc, a1, hg, h1⟩
          · exact h2 b hys

private lemma foldl_list_mono' {α β : Type} {f : List α → β → List α} {l : List β} {acc : List α} {x : α}
    (hx : x ∈ acc) (hmono : ∀ a b x, x ∈ a → x ∈ f a b) : x ∈ l.foldl f acc :=
  foldl_list_mono f hmono l acc x hx

private lemma foldl_list_hit' {α β : Type} {f : List α → β → List α} {l : List β} {acc : List α} {x : α}
    (b : β) (hb : b ∈ l) (hmono : ∀ a b x, x ∈ a → x ∈ f a b) (hstep : ∀ a, x ∈ f a b) : x ∈ l.foldl f acc :=
  foldl_list_hit f hmono l acc b hb x hstep

private lemma foldl_opt_spec_gen {α β : Type} {step : Option (List α) → β → Option (List α)}
    {l : List β} {acc res : List α}
    (hres : l.foldl step (some acc) = some res)
    (hnone : ∀ b, step none b = none)
    (hmono : ∀ a b a', step (some a) b = some a' → ∀ x ∈ a, x ∈ a') :
    (∀ x ∈ acc, x ∈ res) ∧ (∀ b ∈ l, ∃ a a', step (some a) b = some a' ∧ ∀ x ∈ a', x ∈ res) := by
  have hfold_none : ∀ (xs : List β), xs.foldl step none = none := by
    intro xs; induction xs with | nil => rfl | cons y ys ih => simp only [List.foldl_cons, hnone]; exact ih
  induction l generalizing acc with
  | nil =>
      simp only [List.foldl_nil, Option.some.injEq] at hres; subst hres
      exact ⟨fun _ h => h, fun _ h => by cases h⟩
  | cons y ys ih =>
      simp only [List.foldl_cons] at hres
      cases hg : step (some acc) y with
      | none => rw [hg, hfold_none] at hres; cases hres
      | some a1 =>
          rw [hg] at hres
          obtain ⟨h1, h2⟩ := ih (acc := a1) hres
          refine ⟨fun x hx => h1 x (hmono acc y a1 hg x hx), fun b hb => ?_⟩
          rcases List.mem_cons.mp hb with rfl | hys
          · exact ⟨acc, a1, hg, h1⟩
          · exact h2 b hys

private lemma mem_ite_both {α : Type} {c : Prop} [Decidable c] {a b : List α} {x : α}
    (ha : x ∈ a) (hb : x ∈ b) : x ∈ if c then a else b := by
  by_cases h : c <;> simp [h, ha, hb]

private lemma ite_some_eq_some {α : Type} {c : Prop} [Decidable c] {a a' : List α} {b : Option (List α)}
    (h : (if c then some a else b) = some a')
    (hb : b = some a' → ∀ x ∈ a, x ∈ a') : ∀ x ∈ a, x ∈ a' := by
  by_cases hc : c
  · simp [hc] at h; subst h; exact fun _ hx => hx
  · simp [hc] at h; exact hb h

private lemma ite_none_eq_some {α : Type} {c : Prop} [Decidable c] {a' : List α} {b : Option (List α)}
    (h : (if c then none else b) = some a') : b = some a' := by
  by_cases hc : c
  · simp [hc] at h
  · simpa [hc] using h

private lemma ite_some_mono {α : Type} {c : Prop} [Decidable c] {a a' : List α} {b1 b2 : List α}
    (h : (if c then some b1 else some b2) = some a')
    (h1 : ∀ x ∈ a, x ∈ b1) (h2 : ∀ x ∈ a, x ∈ b2) : ∀ x ∈ a, x ∈ a' := by
  by_cases hc : c
  · simp [hc] at h; subst h; exact h1
  · simp [hc] at h; subst h; exact h2

private lemma aggStepOne_dCmin (s0 s n c nb : ℕ) (has5 uNeed6 s1lFirst : Bool)
    (cu cl s1u s1l s2l hv s1v s2v : ℕ) (nxt : List AggSt)
    (hagg : aggStepOne s0 s n c nb has5 uNeed6 s1lFirst (cu, cl, s1u, s1l, s2l, hv, s1v, s2v) = some nxt)
    (hs12 : s ≠ 12) :
    let duC := (12 - nb) - s
    let dLo := 8 - s
    let dHv := (if s0 == 12 then Nat.min 10 (12 - nb) else Nat.min 10 (13 - nb)) - s
    let dCmin :=
      let a := if cu > 0 then duC else 99
      let b := if cl > 0 then Nat.min a dLo else a
      if hv > 0 then Nat.min b dHv else b
    ¬ (cu + cl + hv > 0 ∧ cu + cl + hv > dCmin) := by
  dsimp only [aggStepOne] at hagg
  rw [if_neg (by simp [hs12])] at hagg
  dsimp only
  intro hfail
  rw [if_pos (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hfail)] at hagg
  cases hagg

private lemma aggStepOne_extract (s0 s n c nb : ℕ) (has5 uNeed6 s1lFirst : Bool)
    (cu cl s1u s1l s2l hv s1v s2v : ℕ) (nxt : List AggSt)
    (hagg : aggStepOne s0 s n c nb has5 uNeed6 s1lFirst (cu, cl, s1u, s1l, s2l, hv, s1v, s2v) = some nxt)
    (hs12 : s ≠ 12) (qu q1v : ℕ)
    (hqu_le : qu ≤ s1u) (hqu_nb0 : nb = 0 → qu = 0)
    (hqu_ub : qu ≤ aggTotUb nb s n c (aggNo5 has5 s s0) (aggUForces cu ((12 - nb) - s) s1u ((12 - nb) - s)) (8 - s))
    (hq1v_le : q1v ≤ Nat.min s1v (aggTotUb nb s n c (aggNo5 has5 s s0) (aggUForces cu ((12 - nb) - s) s1u ((12 - nb) - s)) (8 - s) - qu))
    (hP1_qu : ¬ (qu ≥ 1 ∧ ((12 - nb) - s) + (qu + q1v) > (cu + cl + hv) + s1u + s1v))
    (hP1_q1v : ¬ (q1v ≥ 1 ∧ ((if s0 == 12 then Nat.min 10 (11 - nb) else Nat.min 10 (12 - nb)) - s) + (qu + q1v) > (cu + cl + hv) + s1u + s1v))
    (hk46_c5 : ¬ (c = 5 ∧ s = 3 ∧ q1v ≥ 2 ∧ s1v < 6))
    (hdsH : pairOk n (qu + q1v) (repNat ((12 - nb) - s) qu ++ repNat ((if s0 == 12 then Nat.min 10 (11 - nb) else Nat.min 10 (12 - nb)) - s) q1v) = true) :
    (hv + q1v) + (if uNeed6 then 0 else cu + qu) ≤ 1 ∧
    ∃ acc1 acc1',
      (let duS1 := (12 - nb) - s
       let dLo := 8 - s
       let dS1v := (if s0 == 12 then Nat.min 10 (11 - nb) else Nat.min 10 (12 - nb)) - s
       let dS2v := (if s0 == 12 then Nat.min 10 (10 - nb) else Nat.min 10 (11 - nb)) - s
       let ctot := cu + cl + hv
       let totUb := aggTotUb nb s n c (aggNo5 has5 s s0) (aggUForces cu duS1 s1u duS1) dLo
       let pS1H := ctot + s1u + s1v
       let q1H := qu + q1v
       let dsH := repNat duS1 qu ++ repNat dS1v q1v
       if !s1lFirst then
         let q2vCap := if nb == 0 && s == 9 && s0 == 9 then 0 else if c ≤ 4 then Nat.min s2v (totUb - q1H) else 0
         let pS2H := pS1H + (if c ≤ 4 then s2v else 0)
         some ((List.range (q2vCap + 1)).foldl (fun a2 q2v =>
           let qH := q1H + q2v
           if q2v ≥ 1 && dS2v + qH > pS2H then a2
           else if c == 4 && s == 3 && q2v ≥ 2 && s2v < 6 then a2
           else
             let ds12 := dsH ++ repNat dS2v q2v
             if !pairOk n qH ds12 then a2
             else
               let pS1l := pS2H + s1l
               (List.range (Nat.min s1l (totUb - qH) + 1)).foldl (fun a3 q1l =>
                 let q1 := qH + q1l
                 if q1l ≥ 1 && dLo + q1 > pS1l then a3
                 else
                   let ds123 := ds12 ++ repNat dLo q1l
                   if !pairOk n q1 ds123 then a3
                   else if c ≥ 4 then
                     let ns := (cu + qu, cl + q1l, s1u - qu, s1l - q1l, 0, hv + q1v, (s1v - q1v) + q2v, if c < 5 then s2v - q2v else 0)
                     insertDedup ns a3
                   else
                     let rem2 := totUb - q1
                     (List.range (Nat.min s2l rem2 + 1)).foldl (fun a4 q2l =>
                       let ds1234 := ds123 ++ repNat dLo q2l
                       if !pairOk n (q1 + q2l) ds1234 then a4
                       else
                         let q3l := if c ≤ 2 then rem2 - q2l else 0
                         let ns := (cu + qu, cl + q1l, s1u - qu, (s1l - q1l) + q2l, (s2l - q2l) + q3l, hv + q1v, (s1v - q1v) + q2v, s2v - q2v)
                         insertDedup ns a4) a3) a2) acc1)
       else
         let pS1l := pS1H + s1l
         some ((List.range (Nat.min s1l (totUb - q1H) + 1)).foldl (fun a2 q1l =>
           let q1 := q1H + q1l
           if q1l ≥ 1 && dLo + q1 > pS1l then a2
           else
             let ds1 := dsH ++ repNat dLo q1l
             if !pairOk n q1 ds1 then a2
             else
               let q2vCap := if nb == 0 && s == 9 && s0 == 9 then 0 else if c ≤ 4 then Nat.min s2v (totUb - q1) else 0
               let pS2H := pS1l + (if c ≤ 4 then s2v else 0)
               (List.range (q2vCap + 1)).foldl (fun a3 q2v =>
                 let qH := q1 + q2v
                 if q2v ≥ 1 && dS2v + qH > pS2H then a3
                 else if c == 4 && s == 3 && q2v ≥ 2 && s2v < 6 then a3
                 else
                   let ds12 := ds1 ++ repNat dS2v q2v
                   if !pairOk n qH ds12 then a3
                   else if c ≥ 4 then
                     let ns := (cu + qu, cl + q1l, s1u - qu, s1l - q1l, 0, hv + q1v, (s1v - q1v) + q2v, if c < 5 then s2v - q2v else 0)
                     insertDedup ns a3
                   else
                     let rem2 := totUb - qH
                     (List.range (Nat.min s2l rem2 + 1)).foldl (fun a4 q2l =>
                       let ds123 := ds12 ++ repNat dLo q2l
                       if !pairOk n (qH + q2l) ds123 then a4
                       else
                         let q3l := if c ≤ 2 then rem2 - q2l else 0
                         let ns := (cu + qu, cl + q1l, s1u - qu, (s1l - q1l) + q2l, (s2l - q2l) + q3l, hv + q1v, (s1v - q1v) + q2v, s2v - q2v)
                         insertDedup ns a4) a3) a2) acc1)) = some acc1' ∧
      ∀ x ∈ acc1', x ∈ nxt := by
  have hnotC := aggStepOne_dCmin s0 s n c nb has5 uNeed6 s1lFirst cu cl s1u s1l s2l hv s1v s2v nxt hagg hs12
  dsimp only at hnotC
  dsimp only [aggStepOne] at hagg
  rw [if_neg (by simp [hs12]), if_neg (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hnotC)] at hagg
  obtain ⟨_, hqu_ex⟩ := foldl_opt_spec_gen hagg (fun _ => rfl) fun a qu' a' h =>
    ite_some_eq_some h fun h => ite_some_eq_some h fun h =>
      (foldl_opt_spec_gen h (fun _ => rfl) fun a1 q1v' a1' h1 =>
        ite_some_eq_some h1 fun h1 => ite_some_eq_some h1 fun h1 => ite_some_eq_some h1 fun h1 =>
          ite_some_mono (ite_none_eq_some h1)
            (fun x hx => foldl_list_mono' hx fun a2 _ x hx =>
              mem_ite_both hx (mem_ite_both hx (mem_ite_both hx
                (foldl_list_mono' hx fun a3 _ y hy =>
                  mem_ite_both hy (mem_ite_both hy
                    (mem_ite_both ((mem_insertDedup _ _ _).mpr (Or.inr hy))
                      (foldl_list_mono' hy fun a4 _ z hz =>
                        mem_ite_both hz ((mem_insertDedup _ _ _).mpr (Or.inr hz)))))))))
            (fun x hx => foldl_list_mono' hx fun a2 _ x hx =>
              mem_ite_both hx (mem_ite_both hx
                (foldl_list_mono' hx fun a3 _ y hy =>
                  mem_ite_both hy (mem_ite_both hy (mem_ite_both hy
                    (mem_ite_both ((mem_insertDedup _ _ _).mpr (Or.inr hy))
                      (foldl_list_mono' hy fun a4 _ z hz =>
                        mem_ite_both hz ((mem_insertDedup _ _ _).mpr (Or.inr hz)))))))))).1
  obtain ⟨acc0, acc0', hacc0', hsub0⟩ := hqu_ex qu (List.mem_range.mpr (Nat.lt_succ_of_le hqu_le))
  dsimp only at hacc0'
  rw [if_neg (by intro h; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h; exact absurd (hqu_nb0 h.1) (by omega)),
    if_neg (by omega)] at hacc0'
  obtain ⟨_, hq1v_ex⟩ := foldl_opt_spec_gen hacc0' (fun _ => rfl) fun a1 q1v' a1' h1 =>
    ite_some_eq_some h1 fun h1 => ite_some_eq_some h1 fun h1 => ite_some_eq_some h1 fun h1 =>
      ite_some_mono (ite_none_eq_some h1)
        (fun x hx => foldl_list_mono' hx fun a2 _ x hx =>
          mem_ite_both hx (mem_ite_both hx (mem_ite_both hx
            (foldl_list_mono' hx fun a3 _ y hy =>
              mem_ite_both hy (mem_ite_both hy
                (mem_ite_both ((mem_insertDedup _ _ _).mpr (Or.inr hy))
                  (foldl_list_mono' hy fun a4 _ z hz =>
                    mem_ite_both hz ((mem_insertDedup _ _ _).mpr (Or.inr hz)))))))))
        (fun x hx => foldl_list_mono' hx fun a2 _ x hx =>
          mem_ite_both hx (mem_ite_both hx
            (foldl_list_mono' hx fun a3 _ y hy =>
              mem_ite_both hy (mem_ite_both hy (mem_ite_both hy
                (mem_ite_both ((mem_insertDedup _ _ _).mpr (Or.inr hy))
                  (foldl_list_mono' hy fun a4 _ z hz =>
                    mem_ite_both hz ((mem_insertDedup _ _ _).mpr (Or.inr hz)))))))))
  obtain ⟨acc1, acc1', hacc1', hsub1⟩ := hq1v_ex q1v (List.mem_range.mpr (Nat.lt_succ_of_le hq1v_le))
  dsimp only at hacc1'
  rw [if_neg (by simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; rintro (h | h); exact hP1_qu h; exact hP1_q1v h),
    if_neg (by simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩; exact hk46_c5 ⟨h1, h2, h3, h4⟩),
    if_neg (by rw [hdsH]; decide)] at hacc1'
  have hH : (hv + q1v) + (if uNeed6 then 0 else cu + qu) ≤ 1 := by
    by_contra hgt; rw [if_pos (by omega)] at hacc1'; cases hacc1'
  rw [if_neg (by omega)] at hacc1'
  exact ⟨hH, acc1, acc1', hacc1', fun x hx => hsub0 x (hsub1 x hx)⟩

private lemma aggStepOne_mem_false (s0 s n c nb : ℕ) (has5 uNeed6 : Bool)
    (cu cl s1u s1l s2l hv s1v s2v : ℕ) (nxt : List AggSt)
    (hagg : aggStepOne s0 s n c nb has5 uNeed6 false (cu, cl, s1u, s1l, s2l, hv, s1v, s2v) = some nxt)
    (hs12 : s ≠ 12) (qu q1v q2v q1l q2l : ℕ)
    (hqu_le : qu ≤ s1u) (hqu_nb0 : nb = 0 → qu = 0)
    (hsum_ub : qu + q1v + q2v + q1l + q2l ≤ aggTotUb nb s n c (aggNo5 has5 s s0) (aggUForces cu ((12 - nb) - s) s1u ((12 - nb) - s)) (8 - s))
    (hq1v_le : q1v ≤ s1v) (hq2v_s9 : nb = 0 → s = 9 → s0 = 9 → q2v = 0)
    (hq2v_c4 : ¬ c ≤ 4 → q2v = 0) (hq2v_le : c ≤ 4 → q2v ≤ s2v)
    (hq1l_le : q1l ≤ s1l) (hq2l_le : c < 4 → q2l ≤ s2l)
    (hP1_qu : ¬ (qu ≥ 1 ∧ ((12 - nb) - s) + (qu + q1v) > (cu + cl + hv) + s1u + s1v))
    (hP1_q1v : ¬ (q1v ≥ 1 ∧ ((if s0 == 12 then Nat.min 10 (11 - nb) else Nat.min 10 (12 - nb)) - s) + (qu + q1v) > (cu + cl + hv) + s1u + s1v))
    (hk46_c5 : ¬ (c = 5 ∧ s = 3 ∧ q1v ≥ 2 ∧ s1v < 6))
    (hdsH : pairOk n (qu + q1v) (repNat ((12 - nb) - s) qu ++ repNat ((if s0 == 12 then Nat.min 10 (11 - nb) else Nat.min 10 (12 - nb)) - s) q1v) = true)
    (hP2 : ¬ (q2v ≥ 1 ∧ ((if s0 == 12 then Nat.min 10 (10 - nb) else Nat.min 10 (11 - nb)) - s) + (qu + q1v + q2v) > (cu + cl + hv) + s1u + s1v + (if c ≤ 4 then s2v else 0)))
    (hk46_c4 : ¬ (c = 4 ∧ s = 3 ∧ q2v ≥ 2 ∧ s2v < 6))
    (hds12 : pairOk n (qu + q1v + q2v) (repNat ((12 - nb) - s) qu ++ repNat ((if s0 == 12 then Nat.min 10 (11 - nb) else Nat.min 10 (12 - nb)) - s) q1v ++ repNat ((if s0 == 12 then Nat.min 10 (10 - nb) else Nat.min 10 (11 - nb)) - s) q2v) = true)
    (hP3 : ¬ (q1l ≥ 1 ∧ (8 - s) + (qu + q1v + q2v + q1l) > (cu + cl + hv) + s1u + s1v + (if c ≤ 4 then s2v else 0) + s1l))
    (hds123 : pairOk n (qu + q1v + q2v + q1l) (repNat ((12 - nb) - s) qu ++ repNat ((if s0 == 12 then Nat.min 10 (11 - nb) else Nat.min 10 (12 - nb)) - s) q1v ++ repNat ((if s0 == 12 then Nat.min 10 (10 - nb) else Nat.min 10 (11 - nb)) - s) q2v ++ repNat (8 - s) q1l) = true)
    (hds1234 : pairOk n (qu + q1v + q2v + q1l + q2l) (repNat ((12 - nb) - s) qu ++ repNat ((if s0 == 12 then Nat.min 10 (11 - nb) else Nat.min 10 (12 - nb)) - s) q1v ++ repNat ((if s0 == 12 then Nat.min 10 (10 - nb) else Nat.min 10 (11 - nb)) - s) q2v ++ repNat (8 - s) q1l ++ repNat (8 - s) q2l) = true) :
    aggNextSt c cu cl s1u s1l s2l hv s1v s2v qu q1v q2v q1l q2l
      (aggTotUb nb s n c (aggNo5 has5 s s0) (aggUForces cu ((12 - nb) - s) s1u ((12 - nb) - s)) (8 - s)) ∈ nxt := by
  set totUb := aggTotUb nb s n c (aggNo5 has5 s s0) (aggUForces cu ((12 - nb) - s) s1u ((12 - nb) - s)) (8 - s)
  obtain ⟨_, acc1, acc1', hacc1', hsub⟩ :=
    aggStepOne_extract s0 s n c nb has5 uNeed6 false cu cl s1u s1l s2l hv s1v s2v nxt hagg hs12 qu q1v
      hqu_le hqu_nb0 (by omega) (Nat.le_min.mpr ⟨hq1v_le, by omega⟩) hP1_qu hP1_q1v hk46_c5 hdsH
  have hq2v_cap : q2v ≤ (if nb == 0 && s == 9 && s0 == 9 then 0 else if c ≤ 4 then Nat.min s2v (totUb - (qu + q1v)) else 0) := by
    split_ifs with h9 hc4
    · simp only [Bool.and_eq_true, beq_iff_eq] at h9; exact (hq2v_s9 h9.1.1 h9.1.2 h9.2).le
    · exact Nat.le_min.mpr ⟨hq2v_le hc4, by omega⟩
    · exact (hq2v_c4 hc4).le
  have hq1l_cap : q1l ≤ Nat.min s1l (totUb - (qu + q1v + q2v)) := Nat.le_min.mpr ⟨hq1l_le, by omega⟩
  have hq2l_cap : ¬ c ≥ 4 → q2l ≤ Nat.min s2l (totUb - (qu + q1v + q2v + q1l)) := fun h => Nat.le_min.mpr ⟨hq2l_le (by omega), by omega⟩
  dsimp only at hacc1'; simp only [Bool.not_false, ite_true] at hacc1'; cases hacc1'
  apply hsub
  apply foldl_list_hit' q2v (List.mem_range.mpr (Nat.lt_succ_of_le hq2v_cap))
  · exact fun a2 _ x hx =>
      mem_ite_both hx (mem_ite_both hx (mem_ite_both hx
        (foldl_list_mono' hx fun a3 _ y hy =>
          mem_ite_both hy (mem_ite_both hy
            (mem_ite_both ((mem_insertDedup _ _ _).mpr (Or.inr hy))
              (foldl_list_mono' hy fun a4 _ z hz =>
                mem_ite_both hz ((mem_insertDedup _ _ _).mpr (Or.inr hz))))))))
  · intro a2
    rw [if_neg (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hP2),
      if_neg (by simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩; exact hk46_c4 ⟨h1, h2, h3, h4⟩),
      if_neg (by rw [hds12]; decide)]
    apply foldl_list_hit' q1l (List.mem_range.mpr (Nat.lt_succ_of_le hq1l_cap))
    · exact fun a3 _ y hy =>
        mem_ite_both hy (mem_ite_both hy
          (mem_ite_both ((mem_insertDedup _ _ _).mpr (Or.inr hy))
            (foldl_list_mono' hy fun a4 _ z hz =>
              mem_ite_both hz ((mem_insertDedup _ _ _).mpr (Or.inr hz)))))
    · intro a3; try dsimp only
      rw [if_neg (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hP3), if_neg (by rw [hds123]; decide)]
      by_cases hc4 : c ≥ 4
      · rw [if_pos hc4]; dsimp only [aggNextSt]; rw [if_pos hc4]
        exact (mem_insertDedup _ _ _).mpr (Or.inl rfl)
      · rw [if_neg hc4]; dsimp only [aggNextSt]; rw [if_neg hc4]
        apply foldl_list_hit' q2l (List.mem_range.mpr (Nat.lt_succ_of_le (hq2l_cap hc4)))
        · exact fun a4 _ z hz => mem_ite_both hz ((mem_insertDedup _ _ _).mpr (Or.inr hz))
        · intro a4; try dsimp only
          rw [if_neg (by rw [hds1234]; decide)]
          exact (mem_insertDedup _ _ _).mpr (Or.inl rfl)

private lemma aggStepOne_mem_true (s0 s n c nb : ℕ) (has5 uNeed6 : Bool)
    (cu cl s1u s1l s2l hv s1v s2v : ℕ) (nxt : List AggSt)
    (hagg : aggStepOne s0 s n c nb has5 uNeed6 true (cu, cl, s1u, s1l, s2l, hv, s1v, s2v) = some nxt)
    (hs12 : s ≠ 12) (qu q1v q2v q1l q2l : ℕ)
    (hqu_le : qu ≤ s1u) (hqu_nb0 : nb = 0 → qu = 0)
    (hsum_ub : qu + q1v + q2v + q1l + q2l ≤ aggTotUb nb s n c (aggNo5 has5 s s0) (aggUForces cu ((12 - nb) - s) s1u ((12 - nb) - s)) (8 - s))
    (hq1v_le : q1v ≤ s1v) (hq2v_s9 : nb = 0 → s = 9 → s0 = 9 → q2v = 0)
    (hq2v_c4 : ¬ c ≤ 4 → q2v = 0) (hq2v_le : c ≤ 4 → q2v ≤ s2v)
    (hq1l_le : q1l ≤ s1l) (hq2l_le : c < 4 → q2l ≤ s2l)
    (hP1_qu : ¬ (qu ≥ 1 ∧ ((12 - nb) - s) + (qu + q1v) > (cu + cl + hv) + s1u + s1v))
    (hP1_q1v : ¬ (q1v ≥ 1 ∧ ((if s0 == 12 then Nat.min 10 (11 - nb) else Nat.min 10 (12 - nb)) - s) + (qu + q1v) > (cu + cl + hv) + s1u + s1v))
    (hk46_c5 : ¬ (c = 5 ∧ s = 3 ∧ q1v ≥ 2 ∧ s1v < 6))
    (hdsH : pairOk n (qu + q1v) (repNat ((12 - nb) - s) qu ++ repNat ((if s0 == 12 then Nat.min 10 (11 - nb) else Nat.min 10 (12 - nb)) - s) q1v) = true)
    (hP2 : ¬ (q1l ≥ 1 ∧ (8 - s) + (qu + q1v + q1l) > (cu + cl + hv) + s1u + s1v + s1l))
    (hds1 : pairOk n (qu + q1v + q1l) (repNat ((12 - nb) - s) qu ++ repNat ((if s0 == 12 then Nat.min 10 (11 - nb) else Nat.min 10 (12 - nb)) - s) q1v ++ repNat (8 - s) q1l) = true)
    (hP3 : ¬ (q2v ≥ 1 ∧ ((if s0 == 12 then Nat.min 10 (10 - nb) else Nat.min 10 (11 - nb)) - s) + (qu + q1v + q1l + q2v) > (cu + cl + hv) + s1u + s1v + s1l + (if c ≤ 4 then s2v else 0)))
    (hk46_c4 : ¬ (c = 4 ∧ s = 3 ∧ q2v ≥ 2 ∧ s2v < 6))
    (hds12 : pairOk n (qu + q1v + q1l + q2v) (repNat ((12 - nb) - s) qu ++ repNat ((if s0 == 12 then Nat.min 10 (11 - nb) else Nat.min 10 (12 - nb)) - s) q1v ++ repNat (8 - s) q1l ++ repNat ((if s0 == 12 then Nat.min 10 (10 - nb) else Nat.min 10 (11 - nb)) - s) q2v) = true)
    (hds123 : pairOk n (qu + q1v + q1l + q2v + q2l) (repNat ((12 - nb) - s) qu ++ repNat ((if s0 == 12 then Nat.min 10 (11 - nb) else Nat.min 10 (12 - nb)) - s) q1v ++ repNat (8 - s) q1l ++ repNat ((if s0 == 12 then Nat.min 10 (10 - nb) else Nat.min 10 (11 - nb)) - s) q2v ++ repNat (8 - s) q2l) = true) :
    aggNextSt c cu cl s1u s1l s2l hv s1v s2v qu q1v q2v q1l q2l
      (aggTotUb nb s n c (aggNo5 has5 s s0) (aggUForces cu ((12 - nb) - s) s1u ((12 - nb) - s)) (8 - s)) ∈ nxt := by
  set totUb := aggTotUb nb s n c (aggNo5 has5 s s0) (aggUForces cu ((12 - nb) - s) s1u ((12 - nb) - s)) (8 - s)
  obtain ⟨_, acc1, acc1', hacc1', hsub⟩ :=
    aggStepOne_extract s0 s n c nb has5 uNeed6 true cu cl s1u s1l s2l hv s1v s2v nxt hagg hs12 qu q1v
      hqu_le hqu_nb0 (by omega) (Nat.le_min.mpr ⟨hq1v_le, by omega⟩) hP1_qu hP1_q1v hk46_c5 hdsH
  have hq1l_cap : q1l ≤ Nat.min s1l (totUb - (qu + q1v)) := Nat.le_min.mpr ⟨hq1l_le, by omega⟩
  have hq2v_cap : q2v ≤ (if nb == 0 && s == 9 && s0 == 9 then 0 else if c ≤ 4 then Nat.min s2v (totUb - (qu + q1v + q1l)) else 0) := by
    split_ifs with h9 hc4
    · simp only [Bool.and_eq_true, beq_iff_eq] at h9; exact (hq2v_s9 h9.1.1 h9.1.2 h9.2).le
    · exact Nat.le_min.mpr ⟨hq2v_le hc4, by omega⟩
    · exact (hq2v_c4 hc4).le
  have hq2l_cap : ¬ c ≥ 4 → q2l ≤ Nat.min s2l (totUb - (qu + q1v + q1l + q2v)) := fun h => Nat.le_min.mpr ⟨hq2l_le (by omega), by omega⟩
  have hrem_eq : totUb - (qu + q1v + q1l + q2v) - q2l = totUb - (qu + q1v + q2v + q1l) - q2l := by omega
  dsimp only at hacc1'; simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hacc1'; cases hacc1'
  apply hsub
  apply foldl_list_hit' q1l (List.mem_range.mpr (Nat.lt_succ_of_le hq1l_cap))
  · exact fun a2 _ x hx =>
      mem_ite_both hx (mem_ite_both hx
        (foldl_list_mono' hx fun a3 _ y hy =>
          mem_ite_both hy (mem_ite_both hy (mem_ite_both hy
            (mem_ite_both ((mem_insertDedup _ _ _).mpr (Or.inr hy))
              (foldl_list_mono' hy fun a4 _ z hz =>
                mem_ite_both hz ((mem_insertDedup _ _ _).mpr (Or.inr hz))))))))
  · intro a2
    rw [if_neg (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hP2), if_neg (by rw [hds1]; decide)]
    apply foldl_list_hit' q2v (List.mem_range.mpr (Nat.lt_succ_of_le hq2v_cap))
    · exact fun a3 _ y hy =>
        mem_ite_both hy (mem_ite_both hy (mem_ite_both hy
          (mem_ite_both ((mem_insertDedup _ _ _).mpr (Or.inr hy))
            (foldl_list_mono' hy fun a4 _ z hz =>
              mem_ite_both hz ((mem_insertDedup _ _ _).mpr (Or.inr hz))))))
    · intro a3; try dsimp only
      rw [if_neg (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hP3),
        if_neg (by simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩; exact hk46_c4 ⟨h1, h2, h3, h4⟩),
        if_neg (by rw [hds12]; decide)]
      by_cases hc4 : c ≥ 4
      · rw [if_pos hc4]; dsimp only [aggNextSt]; rw [if_pos hc4]
        exact (mem_insertDedup _ _ _).mpr (Or.inl rfl)
      · rw [if_neg hc4]; dsimp only [aggNextSt]; rw [if_neg hc4]
        apply foldl_list_hit' q2l (List.mem_range.mpr (Nat.lt_succ_of_le (hq2l_cap hc4)))
        · exact fun a4 _ z hz => mem_ite_both hz ((mem_insertDedup _ _ _).mpr (Or.inr hz))
        · intro a4; try dsimp only
          rw [if_neg (by rw [hds123]; decide), hrem_eq]
          exact (mem_insertDedup _ _ _).mpr (Or.inl rfl)

/- ============================================================================
   SECTION 2: LIST & COMPUTABLE HELPER LEMMAS
   ============================================================================ -/

open Finset
open scoped Classical

noncomputable section

private lemma card_sdiff_sub {α : Type*} [DecidableEq α] {s t : Finset α} (h : s ⊆ t) :
    (t \ s).card = t.card - s.card := by
  have := Finset.card_sdiff_add_card_eq_card h; omega

private abbrev L3 (L : Finset (Finset (Fin 13))) : Finset (Finset (Fin 13)) := L.filter fun b => 3 ≤ b.card
private abbrev L2 (L : Finset (Finset (Fin 13))) : Finset (Finset (Fin 13)) := L.filter fun e => e.card = 2
private abbrev Wset (L : Finset (Finset (Fin 13))) : Finset (Fin 13) := (L3 L).biUnion id
private abbrev deg2 (L : Finset (Finset (Fin 13))) (v : Fin 13) : ℕ := ((L2 L).filter fun e => v ∈ e).card
private abbrev V10 (L : Finset (Finset (Fin 13))) : Finset (Fin 13) := Finset.univ.filter fun v => deg2 L v = 10
private abbrev V9 (L : Finset (Finset (Fin 13))) : Finset (Fin 13) := Finset.univ.filter fun v => deg2 L v = 9
private abbrev V8 (L : Finset (Finset (Fin 13))) : Finset (Fin 13) := Finset.univ.filter fun v => deg2 L v = 8
private abbrev Mset (L : Finset (Finset (Fin 13))) : Finset (Fin 13) := V9 L ∪ V8 L
private abbrev tVert (L : Finset (Finset (Fin 13))) (v : Fin 13) : ℕ := ((L3 L).filter fun b => v ∈ b).card
private abbrev wVert (L : Finset (Finset (Fin 13))) (v : Fin 13) : ℕ := ∑ b ∈ (L3 L).filter (fun b => v ∈ b), (b.card - 2)
private abbrev colorClass (L : Finset (Finset (Fin 13))) (c3 : ↑(L3 L) → Fin 6) (c : Fin 6) : Finset (Finset (Fin 13)) :=
  (L3 L).filter fun b => ∃ hb : b ∈ L3 L, c3 ⟨b, hb⟩ = c
private abbrev supp (L : Finset (Finset (Fin 13))) (c3 : ↑(L3 L) → Fin 6) (c : Fin 6) : Finset (Fin 13) :=
  (colorClass L c3 c).biUnion id
private abbrev blockCost (b : Finset (Fin 13)) : ℕ := b.card * (b.card - 1) / 2 - 1
private abbrev colorCost (L : Finset (Finset (Fin 13))) (c3 : ↑(L3 L) → Fin 6) (c : Fin 6) : ℕ :=
  ∑ b ∈ colorClass L c3 c, blockCost b
private abbrev Compat (L : Finset (Finset (Fin 13))) (c3 : ↑(L3 L) → Fin 6) (N : Fin 6 → Finset (Finset (Fin 13))) : Prop :=
  (∀ c, N c ⊆ L2 L) ∧ (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
  (∀ c, ∀ e ∈ N c, Disjoint e (supp L c3 c)) ∧ (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N c₁) (N c₂))
private abbrev remEdges (L : Finset (Finset (Fin 13))) (N : Fin 6 → Finset (Finset (Fin 13))) : Finset (Finset (Fin 13)) :=
  L2 L \ Finset.univ.biUnion N
private abbrev degR (L : Finset (Finset (Fin 13))) (N : Fin 6 → Finset (Finset (Fin 13))) (v : Fin 13) : ℕ :=
  ((remEdges L N).filter fun e => v ∈ e).card
private abbrev hitsN (N : Fin 6 → Finset (Finset (Fin 13))) (v : Fin 13) : ℕ :=
  (Finset.univ.filter fun c : Fin 6 => ∃ e ∈ N c, v ∈ e).card
private abbrev usedCols (L : Finset (Finset (Fin 13))) (c3 : ↑(L3 L) → Fin 6) (N : Fin 6 → Finset (Finset (Fin 13))) (v : Fin 13) : Finset (Fin 6) :=
  Finset.univ.filter fun c => v ∈ supp L c3 c ∨ ∃ e ∈ N c, v ∈ e
private abbrev freeCols (L : Finset (Finset (Fin 13))) (c3 : ↑(L3 L) → Fin 6) (N : Fin 6 → Finset (Finset (Fin 13))) (v : Fin 13) : Finset (Fin 6) :=
  Finset.univ \ usedCols L c3 N v
private abbrev T7 (L : Finset (Finset (Fin 13))) (N : Fin 6 → Finset (Finset (Fin 13))) : Finset (Fin 13) :=
  Finset.univ.filter fun v => degR L N v = 7
private abbrev Hset (L : Finset (Finset (Fin 13))) (c3 : ↑(L3 L) → Fin 6) (N : Fin 6 → Finset (Finset (Fin 13))) : Finset (Fin 13) :=
  (T7 L N).filter fun v => (freeCols L c3 N v).card ≤ 2
private abbrev IsMatchOn (E : Finset (Finset (Fin 13))) (V : Finset (Fin 13)) (M : Finset (Finset (Fin 13))) : Prop :=
  M ⊆ E ∧ (∀ e ∈ M, e ⊆ V) ∧ (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂)
private abbrev mVerts (M : Finset (Finset (Fin 13))) : Finset (Fin 13) := M.biUnion id
private abbrev gDeg (E : Finset (Finset (Fin 13))) (V : Finset (Fin 13)) (v : Fin 13) : ℕ :=
  (V.filter fun w => ({v, w} : Finset (Fin 13)) ∈ E).card
private abbrev lexScore {k : ℕ} (Ps : Fin k → Finset (Fin 13)) (M : Finset (Finset (Fin 13))) : ℕ :=
  M.card * 14 ^ k + ∑ i : Fin k, (mVerts M ∩ Ps i).card * 14 ^ (k - 1 - i.1)

private lemma deg2_add_sum_L3 (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) (v : Fin 13) :
    deg2 L v + ∑ b ∈ (L3 L).filter (fun b => v ∈ b), (b.card - 1) = 12 :=
  E19N13H3H1Shared.deg2_add_sum_L3 L hsize hlin hcov v

private lemma exists_unique_not_mem_W (L : Finset (Finset (Fin 13)))
    (hW12 : (Wset L).card = 12) :
    ∃ u : Fin 13, u ∉ Wset L ∧ Finset.univ \ Wset L = {u} :=
  E19N13H3H1Shared.exists_unique_not_mem_W L hW12

private lemma edge_of_not_mem_W (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {u v : Fin 13} (hu : u ∉ Wset L) (huv : u ≠ v) :
    ({u, v} : Finset (Fin 13)) ∈ L2 L :=
  E19N13H3H1Shared.edge_of_not_mem_W L hsize hcov hu huv

private lemma deg2_not_mem_W (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {u : Fin 13} (hu : u ∉ Wset L) : deg2 L u = 12 :=
  E19N13H3H1Shared.deg2_not_mem_W L hsize hlin hcov hu

private lemma tVert_pos_of_mem_W (L : Finset (Finset (Fin 13))) {v : Fin 13}
    (hv : v ∈ Wset L) : 1 ≤ tVert L v :=
  E19N13H3H1Shared.tVert_pos_of_mem_W L hv

private lemma tVert_le_wVert (L : Finset (Finset (Fin 13))) (v : Fin 13) :
    tVert L v ≤ wVert L v :=
  E19N13H3H1Shared.tVert_le_wVert L v

private lemma mem_supp_iff (L : Finset (Finset (Fin 13))) (c3 : ↑(L3 L) → Fin 6)
    (c : Fin 6) (v : Fin 13) :
    v ∈ supp L c3 c ↔ ∃ A : ↑(L3 L), v ∈ A.1 ∧ c3 A = c :=
  E19N13H3H1Shared.mem_supp_iff L c3 c v

private lemma supp_subset_W (L : Finset (Finset (Fin 13))) (c3 : ↑(L3 L) → Fin 6) (c : Fin 6) :
    supp L c3 c ⊆ Wset L :=
  E19N13H3H1Shared.supp_subset_W L c3 c

private lemma card_supp_eq_sum (L : Finset (Finset (Fin 13)))
    (c3 : ↑(L3 L) → Fin 6)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) (c : Fin 6) :
    (supp L c3 c).card = ∑ b ∈ colorClass L c3 c, b.card :=
  E19N13H3H1Shared.card_supp_eq_sum L c3 hc3 c

private lemma degR_add_hits (L : Finset (Finset (Fin 13))) (c3 : ↑(L3 L) → Fin 6)
    (N : Fin 6 → Finset (Finset (Fin 13))) (hC : Compat L c3 N) (v : Fin 13) :
    degR L N v + hitsN N v = deg2 L v :=
  E19N13H3H1Shared.degR_add_hits L c3 N hC v

private lemma degR_exact_identity (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (c3 : ↑(L3 L) → Fin 6) (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (N : Fin 6 → Finset (Finset (Fin 13))) (hC : Compat L c3 N) (v : Fin 13) :
    degR L N v + wVert L v = 6 + (freeCols L c3 N v).card :=
  E19N13H3H1Shared.degR_exact_identity L hsize hlin hcov c3 hc3 N hC v

private lemma supp_card_bounds (L : Finset (Finset (Fin 13))) (hW12 : (Wset L).card = 12)
    (hno5 : ¬ ∃ c3 : ↑(L3 L) → Fin 5, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (c3 : ↑(L3 L) → Fin 6) (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) (c : Fin 6) :
    3 ≤ (supp L c3 c).card ∧ (supp L c3 c).card ≤ 12 :=
  E19N13H3H1Shared.supp_card_bounds L hW12 hno5 c3 hc3 c

private lemma color_table_bounds (L : Finset (Finset (Fin 13)))
    (hle5 : ∀ b ∈ L, b.card ≤ 5) (hW12 : (Wset L).card = 12)
    (hno5 : ¬ ∃ c3 : ↑(L3 L) → Fin 5, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (c3 : ↑(L3 L) → Fin 6) (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) (c : Fin 6) :
    minCost6 (supp L c3 c).card ≤ colorCost L c3 c ∧
    minHb6 (supp L c3 c).card ≤ ∑ b ∈ colorClass L c3 c, (if b.card = 3 then 2 else b.card * (b.card - 1) / 2) ∧
    minSharp6 (supp L c3 c).card ≤ ∑ b ∈ colorClass L c3 c, (b.card * (b.card - 1) / 2) ∧
    (3 * ((colorClass L c3 c).filter fun b => b.card = 3).card ≤
      if (supp L c3 c).card = 3 then 3 else maxVc6 (supp L c3 c).card) :=
  E19N13H3H1Shared.color_table_bounds L hle5 hW12 hno5 c3 hc3 c

private lemma sum_colorCost_le_23 (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (h55 : 55 ≤ L.card) (c3 : ↑(L3 L) → Fin 6) :
    ∑ c : Fin 6, colorCost L c3 c ≤ 23 :=
  E19N13H3H1Shared.sum_colorCost_le_23 L hsize hlin hcov h55 c3

private lemma unique_block_of_deg2_ge_9 (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {v : Fin 13} (hvW : v ∈ Wset L) (hd9 : 9 ≤ deg2 L v) :
    ∃ B ∈ L3 L, v ∈ B ∧ (∀ B' ∈ L3 L, v ∈ B' → B' = B) ∧
      (deg2 L v = 10 → B.card = 3) ∧ (deg2 L v = 9 → B.card = 4) :=
  E19N13H3H1Shared.unique_block_of_deg2_ge_9 L hsize hlin hcov hvW hd9

private lemma V10_subset_W (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) :
    V10 L ⊆ Wset L :=
  E19N13H3H1Shared.V10_subset_W L hsize hlin hcov

private lemma Mset_subset_W (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) :
    Mset L ⊆ Wset L :=
  E19N13H3H1Shared.Mset_subset_W L hsize hlin hcov

private lemma max_vc_bound (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle5 : ∀ b ∈ L, b.card ≤ 5) (hW12 : (Wset L).card = 12)
    (hno5 : ¬ ∃ c3 : ↑(L3 L) → Fin 5, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (c3 : ↑(L3 L) → Fin 6) (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) (c : Fin 6) :
    (V10 L ∩ supp L c3 c).card ≤ maxVc6 (supp L c3 c).card :=
  E19N13H3H1Shared.max_vc_bound L hsize hlin hcov hle5 hW12 hno5 c3 hc3 c

private lemma sum_supp_V10_M_bound (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hW12 : (Wset L).card = 12)
    (c3 : ↑(L3 L) → Fin 6) (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) :
    4 * (V10 L).card + 3 * (Mset L).card + ∑ c : Fin 6, (supp L c3 c).card ≤ 60 :=
  E19N13H3H1Shared.sum_supp_V10_M_bound L hsize hlin hcov hW12 c3 hc3

private lemma sharp_and_hb_V10_bounds (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hW12 : (Wset L).card = 12) :
    (∑ b ∈ L3 L, (if b.card = 3 then 2 else b.card * (b.card - 1) / 2)) ≤
      (V10 L).card + (12 - (V10 L).card) * (11 - (V10 L).card) / 2 ∧
    (∑ b ∈ L3 L, (b.card * (b.card - 1) / 2)) ≤
      2 * (V10 L).card + (12 - (V10 L).card) * (11 - (V10 L).card) / 2 :=
  E19N13H3H1Shared.sharp_and_hb_V10_bounds L hsize hlin hcov hW12

private lemma max_sq_move_block (L : Finset (Finset (Fin 13)))
    (c3 : ↑(L3 L) → Fin 6) (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hmax : ∀ c3' : ↑(L3 L) → Fin 6,
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3' A ≠ c3' B) →
      ∑ c : Fin 6, (supp L c3' c).card ^ 2 ≤ ∑ c : Fin 6, (supp L c3 c).card ^ 2)
    (A : ↑(L3 L)) (c : Fin 6) (hc_ne : c ≠ c3 A) (hdj : Disjoint A.1 (supp L c3 c)) :
    (supp L c3 c).card + A.1.card ≤ (supp L c3 (c3 A)).card :=
  E19N13H3H1Shared.max_sq_move_block L c3 hc3 hmax A c hc_ne hdj

private lemma max_sq_bonus_v10 (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (c3 : ↑(L3 L) → Fin 6) (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hmax : ∀ c3' : ↑(L3 L) → Fin 6,
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3' A ≠ c3' B) →
      ∑ c : Fin 6, (supp L c3' c).card ^ 2 ≤ ∑ c : Fin 6, (supp L c3 c).card ^ 2)
    {v : Fin 13} (hv10 : v ∈ V10 L) (B : ↑(L3 L)) (hvB : v ∈ B.1)
    (c : Fin 6) (hc_ne : c ≠ c3 B) (hle : (supp L c3 (c3 B)).card ≤ (supp L c3 c).card + 2) :
    (B.1 ∩ supp L c3 c).Nonempty :=
  E19N13H3H1Shared.max_sq_bonus_v10 L hsize hlin hcov c3 hc3 hmax hv10 B hvB c hc_ne hle

private lemma max_sq_s9_c0 (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hW12 : (Wset L).card = 12) (u : Fin 13) (hu_notW : u ∉ Wset L)
    (c3 : ↑(L3 L) → Fin 6) (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hmax : ∀ c3' : ↑(L3 L) → Fin 6,
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3' A ≠ c3' B) →
      ∑ c : Fin 6, (supp L c3' c).card ^ 2 ≤ ∑ c : Fin 6, (supp L c3 c).card ^ 2)
    (c0 : Fin 6) (hs9 : (supp L c3 c0).card = 9) (hs_max : ∀ k : Fin 6, (supp L c3 k).card ≤ 9)
    {a : Fin 13} (ha10 : a ∈ V10 L) (ha_notS : a ∉ supp L c3 c0) :
    ∃ e₁ e₂ : Finset (Fin 13), e₁ ∈ L2 L ∧ e₂ ∈ L2 L ∧
      Disjoint e₁ e₂ ∧ Disjoint e₁ (supp L c3 c0) ∧ Disjoint e₂ (supp L c3 c0) :=
  E19N13H3H1Shared.max_sq_s9_c0 L hsize hlin hcov hW12 u hu_notW c3 hc3 hmax c0 hs9 hs_max ha10 ha_notS

private lemma mVerts_subset {E : Finset (Finset (Fin 13))} {V : Finset (Fin 13)} {M : Finset (Finset (Fin 13))}
    (hM : IsMatchOn E V M) : mVerts M ⊆ V :=
  E19N13H3H1Shared.mVerts_subset hM

private lemma card_mVerts {E : Finset (Finset (Fin 13))} (hE2 : ∀ e ∈ E, e.card = 2)
    {V : Finset (Fin 13)} {M : Finset (Finset (Fin 13))} (hM : IsMatchOn E V M) :
    (mVerts M).card = 2 * M.card :=
  E19N13H3H1Shared.card_mVerts hE2 hM

private lemma exists_lex_max_matching {k : ℕ} (E : Finset (Finset (Fin 13))) (V : Finset (Fin 13))
    (Ps : Fin k → Finset (Fin 13)) :
    ∃ M : Finset (Finset (Fin 13)), IsMatchOn E V M ∧
      ∀ M', IsMatchOn E V M' → lexScore Ps M' ≤ lexScore Ps M :=
  E19N13H3H1Shared.exists_lex_max_matching E V Ps

private lemma lex_max_card {k : ℕ} {E : Finset (Finset (Fin 13))} {V : Finset (Fin 13)}
    {Ps : Fin k → Finset (Fin 13)} {M : Finset (Finset (Fin 13))}
    (hmax : ∀ M', IsMatchOn E V M' → lexScore Ps M' ≤ lexScore Ps M)
    {M' : Finset (Finset (Fin 13))} (hM' : IsMatchOn E V M') : M'.card ≤ M.card :=
  E19N13H3H1Shared.lex_max_card hmax hM'

private lemma lex_prefix_deg_le {k : ℕ} {E : Finset (Finset (Fin 13))}
    (hE2 : ∀ e ∈ E, e.card = 2) {V : Finset (Fin 13)} {Ps : Fin k → Finset (Fin 13)}
    (hMono : ∀ i j : Fin k, i.1 ≤ j.1 → Ps i ⊆ Ps j)
    (hPsub : ∀ i : Fin k, Ps i ⊆ V)
    {M : Finset (Finset (Fin 13))} (hM : IsMatchOn E V M)
    (hmax : ∀ M', IsMatchOn E V M' → lexScore Ps M' ≤ lexScore Ps M)
    (j : Fin k) {x : Fin 13} (hx : x ∈ Ps j \ mVerts M) :
    gDeg E V x + (Ps j \ mVerts M).card ≤ (Ps j).card :=
  E19N13H3H1Shared.lex_prefix_deg_le hE2 hMono hPsub hM hmax j hx

private lemma lex_prefix_all_matched {k : ℕ} {E : Finset (Finset (Fin 13))}
    (hE2 : ∀ e ∈ E, e.card = 2) {V : Finset (Fin 13)} {Ps : Fin (k + 1) → Finset (Fin 13)}
    (hMono : ∀ i j : Fin (k + 1), i.1 ≤ j.1 → Ps i ⊆ Ps j)
    (hPsub : ∀ i : Fin (k + 1), Ps i ⊆ V)
    {M : Finset (Finset (Fin 13))} (hM : IsMatchOn E V M)
    (hmax : ∀ M', IsMatchOn E V M' → lexScore Ps M' ≤ lexScore Ps M)
    (hdeg : ∀ x ∈ Ps 0, (Ps 0).card ≤ gDeg E V x) :
    Ps 0 ⊆ mVerts M :=
  E19N13H3H1Shared.lex_prefix_all_matched hE2 hMono hPsub hM hmax hdeg

private lemma lex_pair_deg_le {k : ℕ} {E : Finset (Finset (Fin 13))}
    (hE2 : ∀ e ∈ E, e.card = 2) {V : Finset (Fin 13)} {Ps : Fin k → Finset (Fin 13)}
    {M : Finset (Finset (Fin 13))} (hM : IsMatchOn E V M)
    (hmax : ∀ M', IsMatchOn E V M' → lexScore Ps M' ≤ lexScore Ps M)
    {x y : Fin 13} (hx : x ∈ V \ mVerts M) (hy : y ∈ V \ mVerts M) (hxy : x ≠ y) :
    gDeg E V x + gDeg E V y + (V \ mVerts M).card ≤ V.card :=
  E19N13H3H1Shared.lex_pair_deg_le hE2 hM hmax hx hy hxy

private lemma lex_k46_low_deg {k : ℕ} {E : Finset (Finset (Fin 13))}
    (hE2 : ∀ e ∈ E, e.card = 2) {V : Finset (Fin 13)} (hV10 : V.card = 10)
    {Ps : Fin k → Finset (Fin 13)}
    (hMono : ∀ i j : Fin k, i.1 ≤ j.1 → Ps i ⊆ Ps j)
    (hPsub : ∀ i : Fin k, Ps i ⊆ V)
    {M : Finset (Finset (Fin 13))} (hM : IsMatchOn E V M)
    (hmax : ∀ M', IsMatchOn E V M' → lexScore Ps M' ≤ lexScore Ps M)
    (j : Fin k) {x y : Fin 13} (hx : x ∈ Ps j \ mVerts M) (hy : y ∈ Ps j \ mVerts M) (hxy : x ≠ y)
    (hdx : 4 ≤ gDeg E V x) (hdy : 4 ≤ gDeg E V y) :
    (∃ I : Finset (Fin 13), I ⊆ Ps j ∧ I.card = 6 ∧
      (∀ a ∈ I, ∀ b ∈ I, ({a, b} : Finset (Fin 13)) ∉ E) ∧
      (∀ v ∈ I, gDeg E V v ≤ 4)) ∨
    (∃ S : Finset (Fin 13), S ⊆ Ps j ∧ 8 ≤ S.card ∧
      (∀ v ∈ S, gDeg E V v ≤ 4)) :=
  E19N13H3H1Shared.lex_k46_low_deg hE2 hV10 hMono hPsub hM hmax j hx hy hxy hdx hdy

private lemma lex_matroid_max {k : ℕ} {E : Finset (Finset (Fin 13))}
    (hE2 : ∀ e ∈ E, e.card = 2) {V : Finset (Fin 13)} {Ps : Fin k → Finset (Fin 13)}
    (hMono : ∀ i j : Fin k, i.1 ≤ j.1 → Ps i ⊆ Ps j)
    (hPsub : ∀ i : Fin k, Ps i ⊆ V)
    {M : Finset (Finset (Fin 13))} (hM : IsMatchOn E V M)
    (hmax : ∀ M', IsMatchOn E V M' → lexScore Ps M' ≤ lexScore Ps M)
    (j : Fin k) {M' : Finset (Finset (Fin 13))} (hM' : IsMatchOn E V M') :
    (mVerts M' ∩ Ps j).card ≤ (mVerts M ∩ Ps j).card :=
  E19N13H3H1Shared.lex_matroid_max hE2 hMono hPsub hM hmax j hM'

private lemma no5_in_Vc_of_s67 (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (h55 : 55 ≤ L.card) (hle5 : ∀ a ∈ L, a.card ≤ 5) (hW12 : (Wset L).card = 12)
    (hno5 : ¬ ∃ c3 : ↑(L3 L) → Fin 5, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (c3 : ↑(L3 L) → Fin 6) (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hmax : ∀ c3' : ↑(L3 L) → Fin 6, (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3' A ≠ c3' B) →
      ∑ c : Fin 6, (supp L c3' c).card ^ 2 ≤ ∑ c : Fin 6, (supp L c3 c).card ^ 2)
    (c : Fin 6) (hs67 : (supp L c3 c).card = 6 ∨ (supp L c3 c).card = 7) :
    ∀ b ∈ L3 L, b ⊆ Finset.univ \ supp L c3 c → b.card ≤ 4 :=
  E19N13H3H1Shared.no5_in_Vc_of_s67 L hsize hlin hcov h55 hle5 hW12 hno5 c3 hc3 hmax c hs67

private lemma s6_match_bound (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle5 : ∀ a ∈ L, a.card ≤ 5)
    {u : Fin 13} (hu_notW : u ∉ Wset L)
    {S : Finset (Fin 13)} (hS_subW : S ⊆ Wset L) (hS6 : S.card = 6)
    {N_prev : Finset (Finset (Fin 13))} (hNsub : N_prev ⊆ L2 L)
    (hNmatch : ∀ e₁ ∈ N_prev, ∀ e₂ ∈ N_prev, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hno5V : ∀ b ∈ L3 L, b ⊆ Finset.univ \ S → b.card ≤ 4) :
    let V := Finset.univ \ S
    let E := L2 L \ N_prev
    let T := V.filter fun v => 8 ≤ (E.filter fun e => v ∈ e).card
    ∃ M' : Finset (Finset (Fin 13)), IsMatchOn E V M' ∧ (T \ mVerts M').card ≤ 1 :=
  E19N13H3H1Shared.s6_match_bound L hsize hlin hcov hle5 hu_notW hS_subW hS6 hNsub hNmatch hno5V

private lemma s7_c0_match_bound (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle5 : ∀ a ∈ L, a.card ≤ 5)
    {u : Fin 13} (hu_notW : u ∉ Wset L)
    {S : Finset (Fin 13)} (hS_subW : S ⊆ Wset L) (hS7 : S.card = 7)
    (hno5V : ∀ b ∈ L3 L, b ⊆ Finset.univ \ S → b.card ≤ 4)
    {k : ℕ} {Ps : Fin k → Finset (Fin 13)}
    {M : Finset (Finset (Fin 13))} (hM : IsMatchOn (L2 L) (Finset.univ \ S) M)
    (hmax : ∀ M', IsMatchOn (L2 L) (Finset.univ \ S) M' → lexScore Ps M' ≤ lexScore Ps M) :
    ((Finset.univ \ S |>.filter fun v => 8 ≤ deg2 L v) \ mVerts M).card ≤ 2 :=
  E19N13H3H1Shared.s7_c0_match_bound L hsize hlin hcov hle5 hu_notW hS_subW hS7 hno5V hM hmax

private lemma length_repNat (x k : ℕ) : (repNat x k).length = k := by
  induction k with
  | zero => rfl
  | succ m ih => simp [repNat, ih]

private lemma mem_repNat (x k y : ℕ) : y ∈ repNat x k ↔ 0 < k ∧ y = x := by
  induction k with
  | zero => simp [repNat]
  | succ m ih =>
      simp only [repNat, List.mem_cons, ih]
      exact ⟨fun h => h.elim (fun rfl => ⟨Nat.succ_pos _, rfl⟩) (fun ⟨_, rfl⟩ => ⟨Nat.succ_pos _, rfl⟩),
        fun ⟨_, rfl⟩ => Or.inl rfl⟩

private lemma top2Sum_pair_le (ds : List ℕ) (M : ℕ)
    (hpair : ∀ i j : Fin ds.length, i ≠ j → ds[i] + ds[j] ≤ M) :
    2 ≤ ds.length → top2Sum ds ≤ M := by
  let step : (ℕ × ℕ) → ℕ → (ℕ × ℕ) := fun ab d =>
    if ab.1 ≤ d then (d, ab.1) else if ab.2 ≤ d then (ab.1, d) else ab
  have hinv : ∀ (l : List ℕ),
      (∀ hl1 : l.length = 1, (l.foldl step (0, 0)).1 = l[0]'(by omega) ∧ (l.foldl step (0, 0)).2 = 0) ∧
      (2 ≤ l.length → ∃ i j : Fin l.length, i ≠ j ∧
        (l.foldl step (0, 0)).1 = l[i] ∧ (l.foldl step (0, 0)).2 = l[j]) := by
    intro l
    induction l using List.reverseRecOn with
    | nil => simp
    | append_singleton l d ih =>
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
        set ab := l.foldl step (0, 0)
        constructor
        · intro hlen
          have hln : l = [] := by simpa using hlen
          subst hln; simp [ab, step]
        · intro hlen
          by_cases hl1 : l.length = 1
          · obtain ⟨ha, hb⟩ := ih.1 hl1
            have hab : ab.1 = l[0]'(by omega) ∧ ab.2 = 0 := ⟨ha, hb⟩
            dsimp only [step]; split_ifs with h1 h2
            · refine ⟨⟨l.length, by simp⟩, ⟨0, by simp⟩, by intro h; have : l.length = 0 := congrArg Fin.val h; omega, ?_, ?_⟩
              · simp
              · simp [hab.1, List.getElem_append_left (by omega : 0 < l.length)]
            · refine ⟨⟨0, by simp⟩, ⟨l.length, by simp⟩, by intro h; have : 0 = l.length := congrArg Fin.val h; omega, ?_, ?_⟩
              · simp [hab.1, List.getElem_append_left (by omega : 0 < l.length)]
              · simp
            · omega
          · have hl2 : 2 ≤ l.length := by simp at hlen; omega
            obtain ⟨i, j, hij, hi, hj⟩ := ih.2 hl2
            dsimp only [step]; split_ifs with h1 h2
            · refine ⟨⟨l.length, by simp⟩, ⟨i.1, by simp⟩, by intro h; have : l.length = i.1 := congrArg Fin.val h; omega, ?_, ?_⟩
              · simp
              · simp [hi, List.getElem_append_left i.2]
            · refine ⟨⟨i.1, by simp⟩, ⟨l.length, by simp⟩, by intro h; have : i.1 = l.length := congrArg Fin.val h; omega, ?_, ?_⟩
              · simp [hi, List.getElem_append_left i.2]
              · simp
            · refine ⟨⟨i.1, by simp⟩, ⟨j.1, by simp⟩, by intro h; exact hij (Fin.ext (Fin.mk.inj h)), ?_, ?_⟩
              · simp [hi, List.getElem_append_left i.2]
              · simp [hj, List.getElem_append_left j.2]
  intro h2
  obtain ⟨i, j, hij, hi, hj⟩ := (hinv ds).2 h2
  dsimp only [top2Sum]; rw [hi, hj]; exact hpair i j hij

private lemma pairOk_of_le (n q : ℕ) (ds : List ℕ)
    (hpair : ∀ i j : Fin ds.length, i ≠ j → ds[i] + ds[j] + q ≤ n) :
    pairOk n q ds = true := by
  dsimp only [pairOk]
  split_ifs with hlt
  · rfl
  · simp only [decide_eq_true_eq]
    have h2 : 2 ≤ ds.length := by omega
    have hle := top2Sum_pair_le ds (n - q) (fun i j hij => by have := hpair i j hij; omega) h2
    have hq : q ≤ n := by
      have := hpair ⟨0, by omega⟩ ⟨1, by omega⟩ (by intro h; have : (0 : ℕ) = 1 := congrArg Fin.val h; omega); omega
    omega

private lemma mem_genProfsRec (k hi : ℕ) (acc p : List ℕ)
    (hlen : p.length = k) (hbd : ∀ x ∈ p, 3 ≤ x ∧ x ≤ hi)
    (hdec : p.Pairwise (· ≥ ·)) (hcost : ((p.reverse ++ acc).map minCost6).sum ≤ 23) :
    acc.reverse ++ p ∈ genProfsRec k hi acc := by
  induction k generalizing hi acc p with
  | zero =>
      cases p with
      | nil =>
          simp only [List.reverse_nil, List.nil_append] at hcost
          simp [genProfsRec, hcost]
      | cons _ _ => simp at hlen
  | succ m ih =>
      cases p with
      | nil => simp at hlen
      | cons s rest =>
          simp only [List.length_cons, Nat.succ.injEq] at hlen
          have hs3 : 3 ≤ s := (hbd s (List.mem_cons_self ..)).1
          have hshi : s ≤ hi := (hbd s (List.mem_cons_self ..)).2
          obtain ⟨hs_ge, hrest_dec⟩ := List.pairwise_cons.mp hdec
          have hd_in : hi - s ∈ List.range (hi - 2) := List.mem_range.mpr (by omega)
          dsimp only [genProfsRec]
          have hgoal : acc.reverse ++ (s :: rest) = (s :: acc).reverse ++ rest := by simp [List.append_assoc]
          rw [hgoal]
          refine foldl_list_hit (fun res d => res ++ genProfsRec m (hi - d) ((hi - d) :: acc))
            (fun a b x hx => List.mem_append_left _ hx) (List.range (hi - 2)) [] (hi - s) hd_in _ fun a => ?_
          apply List.mem_append_right
          rw [show hi - (hi - s) = s by omega]
          exact ih s (s :: acc) rest hlen (fun x hx => ⟨(hbd x (List.mem_cons_of_mem _ hx)).1, hs_ge x hx⟩)
            hrest_dec (by simpa [List.reverse_cons, List.append_assoc] using hcost)

private lemma mem_allFeasibleProfs (p : List ℕ) (hlen : p.length = 6)
    (hbd : ∀ x ∈ p, 3 ≤ x ∧ x ≤ 12) (hdec : p.Pairwise (· ≥ ·))
    (hcost : (p.map minCost6).sum ≤ 23) : p ∈ allFeasibleProfs := by
  have := mem_genProfsRec 6 12 [] p hlen hbd hdec (by simpa [List.map_reverse, List.sum_reverse] using hcost)
  simpa [allFeasibleProfs] using this

private lemma sortNatDesc_perm_sorted (l : List ℕ) :
    (sortNatDesc l).Perm l ∧ (sortNatDesc l).Pairwise (· ≥ ·) := by
  have hins : ∀ x ys, (insDesc x ys).Perm (x :: ys) ∧ (ys.Pairwise (· ≥ ·) → (insDesc x ys).Pairwise (· ≥ ·)) := by
    intro x ys
    induction ys with
    | nil => exact ⟨List.Perm.refl _, fun _ => List.pairwise_singleton _ _⟩
    | cons y ys ih =>
        dsimp only [insDesc]
        split_ifs with hxy
        · refine ⟨List.Perm.refl _, fun hp => ?_⟩
          obtain ⟨hy_ge, hys_p⟩ := List.pairwise_cons.mp hp
          exact List.pairwise_cons.mpr ⟨fun z hz => by
            rcases List.mem_cons.mp hz with rfl | hzm; exact hxy; exact le_trans (hy_ge z hzm) hxy, hp⟩
        · refine ⟨(List.Perm.cons y ih.1).trans (List.Perm.swap x y ys), fun hp => ?_⟩
          obtain ⟨hy_ge, hys_p⟩ := List.pairwise_cons.mp hp
          refine List.pairwise_cons.mpr ⟨fun z hz => ?_, ih.2 hys_p⟩
          have hzm : z ∈ x :: ys := ih.1.subset hz
          rcases List.mem_cons.mp hzm with rfl | hz'
          · omega
          · exact hy_ge z hz'
  have hfold : ∀ (xs acc : List ℕ), acc.Pairwise (· ≥ ·) →
      (xs.foldl (fun a x => insDesc x a) acc).Perm (xs ++ acc) ∧
      (xs.foldl (fun a x => insDesc x a) acc).Pairwise (· ≥ ·) := by
    intro xs
    induction xs with
    | nil => intro acc hacc; exact ⟨List.Perm.refl _, hacc⟩
    | cons x xs ih =>
        intro acc hacc
        simp only [List.foldl_cons]
        obtain ⟨hp, hs⟩ := ih (insDesc x acc) ((hins x acc).2 hacc)
        refine ⟨hp.trans ((List.Perm.append_left xs (hins x acc).1).trans ?_), hs⟩
        exact List.perm_middle
  have h0 := hfold l [] List.Pairwise.nil
  simpa [sortNatDesc] using h0

private lemma exists_desc_equiv (f : Fin 6 → ℕ) :
    ∃ e : Fin 6 ≃ Fin 6,
      List.ofFn (f ∘ e) = sortNatDesc (List.ofFn f) ∧
      ∀ i j : Fin 6, i.1 ≤ j.1 → f (e j) ≤ f (e i) := by
  obtain ⟨hperm, hpair⟩ := sortNatDesc_perm_sorted (List.ofFn f)
  have hlen : (sortNatDesc (List.ofFn f)).length = 6 := by rw [hperm.length_eq, List.length_ofFn]
  -- Extract bijection Fin 6 ≃ Fin 6 from List.Perm!
  have hperm_ind : ∀ {l₁ l₂ : List ℕ}, l₁.Perm l₂ →
      ∃ σ : Fin l₁.length ≃ Fin l₂.length, ∀ i : Fin l₁.length, l₁[i] = l₂[σ i] := by
    intro l₁ l₂ hp
    induction hp with
    | nil => exact ⟨Equiv.refl _, fun i => Fin.elim0 i⟩
    | @cons x l₁ l₂ _ ih =>
        obtain ⟨σ, hσ⟩ := ih
        let τ : Fin (l₁.length + 1) ≃ Fin (l₂.length + 1) :=
          { toFun := fun i => Fin.cases 0 (fun j => (σ j).succ) i
            invFun := fun i => Fin.cases 0 (fun j => (σ.symm j).succ) i
            left_inv := fun i => by refine Fin.cases ?_ (fun j => ?_) i <;> simp
            right_inv := fun i => by refine Fin.cases ?_ (fun j => ?_) i <;> simp }
        refine ⟨τ, fun i => ?_⟩
        refine Fin.cases ?_ (fun j => ?_) i
        · rfl
        · simpa [τ] using hσ j
    | @swap x y l =>
        let τ : Fin (l.length + 2) ≃ Fin (l.length + 2) :=
          Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
        refine ⟨τ, fun i => ?_⟩
        rcases i with ⟨_ | _ | m, hm⟩
        · change y = (x :: y :: l)[(τ ⟨0, hm⟩).1]'(τ ⟨0, hm⟩).2
          have h0 : τ ⟨0, hm⟩ = ⟨1, by omega⟩ := Equiv.swap_apply_left _ _
          rw [h0]; rfl
        · change x = (x :: y :: l)[(τ ⟨1, hm⟩).1]'(τ ⟨1, hm⟩).2
          have h1 : τ ⟨1, hm⟩ = ⟨0, by omega⟩ := Equiv.swap_apply_right _ _
          rw [h1]; rfl
        · change l[m]'(by simpa using hm) = (x :: y :: l)[(τ ⟨m + 2, hm⟩).1]'(τ ⟨m + 2, hm⟩).2
          have hfix : τ ⟨m + 2, hm⟩ = ⟨m + 2, hm⟩ :=
            Equiv.swap_apply_of_ne_of_ne (fun h => by simp at h) (fun h => by simp at h)
          rw [hfix]; rfl
    | trans _ _ ih1 ih2 =>
        obtain ⟨σ1, h1⟩ := ih1; obtain ⟨σ2, h2⟩ := ih2
        exact ⟨σ1.trans σ2, fun i => (h1 i).trans (h2 (σ1 i))⟩
  obtain ⟨σ, hσ⟩ := hperm_ind hperm
  let e : Fin 6 ≃ Fin 6 := (finCongr hlen.symm).trans (σ.trans (finCongr (List.length_ofFn)))
  refine ⟨e, ?_, ?_⟩
  · refine List.ext_getElem (by rw [List.length_ofFn, hlen]) fun i hi1 hi2 => ?_
    have h1 : (List.ofFn (f ∘ e))[i]'hi1 = f (e ⟨i, by omega⟩) := List.getElem_ofFn ..
    have h2 : (sortNatDesc (List.ofFn f))[i]'hi2 = (List.ofFn f)[(σ ⟨i, hi2⟩).1]'(σ ⟨i, hi2⟩).2 := hσ ⟨i, hi2⟩
    have h3 : (List.ofFn f)[(σ ⟨i, hi2⟩).1]'(σ ⟨i, hi2⟩).2 = f (e ⟨i, by omega⟩) := by
      rw [List.getElem_ofFn]; rfl
    exact h1.trans (h3.symm.trans h2.symm)
  · intro i j hij
    by_cases heq : i = j
    · subst heq; exact le_rfl
    · have hlt : i.1 < j.1 := by have : i.1 ≠ j.1 := fun h => heq (Fin.ext h); omega
      have hpw := List.pairwise_iff_getElem.mp hpair i.1 j.1 (by omega) (by omega) hlt
      have h1 : (sortNatDesc (List.ofFn f))[i.1]'(by omega) = f (e i) := by
        have hs := hσ ⟨i.1, by omega⟩
        have ho : (List.ofFn f)[(σ ⟨i.1, by omega⟩).1]'(σ ⟨i.1, by omega⟩).2 = f (e i) := by
          rw [List.getElem_ofFn]; rfl
        exact hs.trans ho
      have h2 : (sortNatDesc (List.ofFn f))[j.1]'(by omega) = f (e j) := by
        have hs := hσ ⟨j.1, by omega⟩
        have ho : (List.ofFn f)[(σ ⟨j.1, by omega⟩).1]'(σ ⟨j.1, by omega⟩).2 = f (e j) := by
          rw [List.getElem_ofFn]; rfl
        exact hs.trans ho
      omega

private lemma card_V10_le_maxV10Both (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle5 : ∀ b ∈ L, b.card ≤ 5) (hW12 : (Wset L).card = 12)
    (hno5 : ¬ ∃ c3 : ↑(L3 L) → Fin 5, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (c3 : ↑(L3 L) → Fin 6) (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (ord : Fin 6 ≃ Fin 6) :
    (V10 L).card ≤ maxV10Both (List.ofFn fun i : Fin 6 => (supp L c3 (ord i)).card) := by
  set prof := List.ofFn fun i : Fin 6 => (supp L c3 (ord i)).card
  have hsum_eq : ∀ g : ℕ → ℕ, (prof.map g).sum = ∑ c : Fin 6, g (supp L c3 c).card := fun g => by
    dsimp only [prof]; rw [List.map_ofFn, List.sum_ofFn]
    exact Equiv.sum_comp ord (fun c => g (supp L c3 c).card)
  have hprof_sum : prof.sum = ∑ c : Fin 6, (supp L c3 c).card := by
    have := hsum_eq id; simpa using this
  have hpart_L3 : ∀ f : Finset (Fin 13) → ℕ, ∑ c : Fin 6, ∑ b ∈ colorClass L c3 c, f b = ∑ b ∈ L3 L, f b := fun f => by
    rw [← Finset.sum_biUnion]
    · congr 1; ext b; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, colorClass, Finset.mem_filter]
      exact ⟨fun ⟨_, hb, _⟩ => hb, fun hb => ⟨c3 ⟨b, Finset.mem_filter.mpr hb⟩, hb, hb, rfl⟩⟩
    · intro c₁ _ c₂ _ hne; refine Finset.disjoint_left.mpr fun b h1 h2 => ?_
      obtain ⟨_, hb1, hc1⟩ := Finset.mem_filter.mp h1; obtain ⟨_, hb2, hc2⟩ := Finset.mem_filter.mp h2
      exact hne (hc1.symm.trans hc2)
  have hhb_lb : (prof.map minHb6).sum ≤ (V10 L).card + (12 - (V10 L).card) * (11 - (V10 L).card) / 2 := by
    rw [hsum_eq]
    have h1 := (sharp_and_hb_V10_bounds L hsize hlin hcov hW12).1
    rw [← hpart_L3] at h1
    have h2 : ∑ c : Fin 6, minHb6 (supp L c3 c).card ≤
        ∑ c : Fin 6, ∑ b ∈ colorClass L c3 c, (if b.card = 3 then 2 else b.card * (b.card - 1) / 2) :=
      Finset.sum_le_sum fun c _ => (color_table_bounds L hle5 hW12 hno5 c3 hc3 c).2.1
    exact h2.trans h1
  have hsh_lb : (prof.map minSharp6).sum ≤ 2 * (V10 L).card + (12 - (V10 L).card) * (11 - (V10 L).card) / 2 := by
    rw [hsum_eq]
    have h1 := (sharp_and_hb_V10_bounds L hsize hlin hcov hW12).2
    rw [← hpart_L3] at h1
    have h2 : ∑ c : Fin 6, minSharp6 (supp L c3 c).card ≤
        ∑ c : Fin 6, ∑ b ∈ colorClass L c3 c, (b.card * (b.card - 1) / 2) :=
      Finset.sum_le_sum fun c _ => (color_table_bounds L hle5 hW12 hno5 c3 hc3 c).2.2.1
    exact h2.trans h1
  have h4h : 4 * (V10 L).card + prof.sum ≤ 60 := by
    rw [hprof_sum]
    have := sum_supp_V10_M_bound L hsize hlin hcov hW12 c3 hc3; omega
  have hV10_le12 : (V10 L).card ≤ 12 := by
    have := Finset.card_le_card (V10_subset_W L hsize hlin hcov); omega
  have hV10_le_vc : (V10 L).card ≤ (prof.map maxVc6).sum := by
    rw [hsum_eq]
    have hpart : (V10 L).card = ∑ c : Fin 6, (V10 L ∩ supp L c3 c).card := by
      have hbi : Finset.univ.biUnion (fun c : Fin 6 => V10 L ∩ supp L c3 c) = V10 L := by
        ext v; rw [Finset.mem_biUnion]
        constructor
        · rintro ⟨_, _, hv⟩; exact (Finset.mem_inter.mp hv).1
        · intro hv
          have hvW := V10_subset_W L hsize hlin hcov hv
          obtain ⟨b, hbL, hvb⟩ := Finset.mem_biUnion.mp hvW
          exact ⟨c3 ⟨b, hbL⟩, Finset.mem_univ _, Finset.mem_inter.mpr ⟨hv, (mem_supp_iff L c3 _ v).mpr ⟨⟨b, hbL⟩, hvb, rfl⟩⟩⟩
      have hpd : ((Finset.univ : Finset (Fin 6)) : Set (Fin 6)).PairwiseDisjoint (fun c => V10 L ∩ supp L c3 c) := by
        intro c₁ _ c₂ _ hne
        refine Finset.disjoint_left.mpr fun v h1 h2 => ?_
        have hv10 : deg2 L v = 10 := (Finset.mem_filter.mp (Finset.mem_inter.mp h1).1).2
        obtain ⟨B, _, _, huniq, _, _⟩ := unique_block_of_deg2_ge_9 L hsize hlin hcov (V10_subset_W L hsize hlin hcov (Finset.mem_inter.mp h1).1) (by omega)
        obtain ⟨A1, hv1, hc1⟩ := (mem_supp_iff L c3 c₁ v).mp (Finset.mem_inter.mp h1).2
        obtain ⟨A2, hv2, hc2⟩ := (mem_supp_iff L c3 c₂ v).mp (Finset.mem_inter.mp h2).2
        have hAeq : A1 = A2 := Subtype.ext ((huniq A1.1 A1.2 hv1).trans (huniq A2.1 A2.2 hv2).symm)
        exact hne (hc1.symm.trans (hAeq ▸ hc2))
      calc (V10 L).card = (Finset.univ.biUnion fun c : Fin 6 => V10 L ∩ supp L c3 c).card := by rw [hbi]
        _ = ∑ c : Fin 6, (V10 L ∩ supp L c3 c).card := Finset.card_biUnion hpd
    rw [hpart]
    exact Finset.sum_le_sum fun c _ => max_vc_bound L hsize hlin hcov hle5 hW12 hno5 c3 hc3 c
  -- Now unfold maxV10Both: foldl over List.range (hCap + 1) takes the largest valid h!
  dsimp only [maxV10Both]
  set p : ℕ → Bool := fun h =>
    (prof.map minHb6).sum ≤ h + (12 - h) * (11 - h) / 2 &&
    (prof.map minSharp6).sum ≤ 2 * h + (12 - h) * (11 - h) / 2 &&
    4 * h + prof.sum ≤ 60
  -- Direct 6-line induction on `m` for `List.range m`!
  have hrange_ge : ∀ (m : ℕ), ∀ h < m, p h = true →
      h ≤ (List.range m).foldl (fun best k => if p k then k else best) 0 := by
    intro m
    induction m with
    | zero => intro h hh; omega
    | succ r ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        intro h hh hph
        by_cases hhr : h = r
        · subst hhr; rw [if_pos hph]
        · have hle := ih h (by omega) hph
          split_ifs with hpr
          · omega
          · exact hle
  have hpV : p (V10 L).card = true := by
    dsimp only [p]; simp [hhb_lb, hsh_lb, h4h]
  exact hrange_ge (Nat.min 12 (prof.map maxVc6).sum + 1) (V10 L).card
    (Nat.lt_succ_of_le (Nat.le_min.mpr ⟨hV10_le12, hV10_le_vc⟩)) hpV

/- ============================================================================
   SECTION 3: SOUNDNESS OF `runAgg` (`agg_sound`) & `OMA.solution`
   ============================================================================ -/

private lemma card_s_ge4_le3_of_s12 (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (h55 : 55 ≤ L.card) (hle5 : ∀ b ∈ L, b.card ≤ 5) (hW12 : (Wset L).card = 12)
    (hno5 : ¬ ∃ c3 : ↑(L3 L) → Fin 5, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (c3 : ↑(L3 L) → Fin 6) (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    {c0 : Fin 6} (hs0 : (supp L c3 c0).card = 12) :
    (Finset.univ.filter fun c : Fin 6 => 4 ≤ (supp L c3 c).card).card ≤ 3 := by
  have hcost := sum_colorCost_le_23 L hsize hlin hcov h55 c3
  have hmc : ∀ c : Fin 6, minCost6 (supp L c3 c).card ≤ colorCost L c3 c := fun c =>
    (color_table_bounds L hle5 hW12 hno5 c3 hc3 c).1
  have hmc_ge : ∀ c : Fin 6, (if c = c0 then 8 else if 4 ≤ (supp L c3 c).card then 4 else 2) ≤ colorCost L c3 c := fun c => by
    have h1 := hmc c
    have hbd := supp_card_bounds L hW12 hno5 c3 hc3 c
    split_ifs with h1c h4c
    · subst h1c; rw [hs0] at h1; simpa [minCost6] using h1
    · have : 4 ≤ minCost6 (supp L c3 c).card := by
        have := hbd.2; interval_cases (supp L c3 c).card <;> simp [minCost6]
      omega
    · have : 2 ≤ minCost6 (supp L c3 c).card := by
        have := hbd.1; have := hbd.2; interval_cases (supp L c3 c).card <;> simp [minCost6]
      omega
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 6))) fun c _ => hmc_ge c
  set G4 := Finset.univ.filter fun c : Fin 6 => 4 ≤ (supp L c3 c).card
  have hc0G : c0 ∈ G4 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
  have hlhs : ∑ c : Fin 6, (if c = c0 then 8 else if 4 ≤ (supp L c3 c).card then 4 else 2) =
      4 + 2 * G4.card + 12 := by
    have hsum1 : ∑ c ∈ G4.erase c0, (if c = c0 then 8 else if 4 ≤ (supp L c3 c).card then 4 else 2) =
        ∑ _c ∈ G4.erase c0, 4 := Finset.sum_congr rfl fun c hc => by
      rw [if_neg (Finset.mem_erase.mp hc).1, if_pos (Finset.mem_filter.mp (Finset.mem_of_mem_erase hc)).2]
    have hsum2 : ∑ c ∈ Finset.univ \ G4, (if c = c0 then 8 else if 4 ≤ (supp L c3 c).card then 4 else 2) =
        ∑ _c ∈ Finset.univ \ G4, 2 := Finset.sum_congr rfl fun c hc => by
      have hnot : ¬ 4 ≤ (supp L c3 c).card := fun h => (Finset.mem_sdiff.mp hc).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hne : c ≠ c0 := fun h => hnot (h ▸ by omega)
      rw [if_neg hne, if_neg hnot]
    rw [← Finset.sum_sdiff (Finset.subset_univ G4), ← Finset.add_sum_erase G4 _ hc0G, if_pos rfl,
      hsum1, hsum2, Finset.sum_const, Finset.sum_const, Finset.card_erase_of_mem hc0G,
      card_sdiff_sub (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    simp only [smul_eq_mul]
    have hG4_pos : 1 ≤ G4.card := Finset.card_pos.mpr ⟨c0, hc0G⟩
    have hG4_le6 : G4.card ≤ 6 := by have := Finset.card_le_univ G4; simpa using this
    omega
  omega

set_option maxHeartbeats 8000000 in
/-- Soundness of `runAgg`: if `runAgg prof s1lFirst = true`, there exists a compatible 6-tuple `N`
with `Δ(R) ≤ 7`, `|H(R)| ≤ 1`, and `(u ∈ T7 → #{s_c ≥ 4} ≤ 3)`. -/
private lemma agg_sound (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (h55 : 55 ≤ L.card) (hle5 : ∀ b ∈ L, b.card ≤ 5) (hW12 : (Wset L).card = 12)
    (u : Fin 13) (hu_notW : u ∉ Wset L)
    (hno5 : ¬ ∃ c3 : ↑(L3 L) → Fin 5, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (c3 : ↑(L3 L) → Fin 6) (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hmax : ∀ c3' : ↑(L3 L) → Fin 6, (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3' A ≠ c3' B) →
      ∑ c : Fin 6, (supp L c3' c).card ^ 2 ≤ ∑ c : Fin 6, (supp L c3 c).card ^ 2)
    (ord : Fin 6 ≃ Fin 6) (hord_dec : ∀ i j : Fin 6, i.1 ≤ j.1 → (supp L c3 (ord j)).card ≤ (supp L c3 (ord i)).card)
    (s1lFirst : Bool)
    (hok : runAgg (List.ofFn fun i : Fin 6 => (supp L c3 (ord i)).card) s1lFirst = true) :
    ∃ N : Fin 6 → Finset (Finset (Fin 13)),
      Compat L c3 N ∧ (∀ v : Fin 13, degR L N v ≤ 7) ∧ (Hset L c3 N).card ≤ 1 ∧
      (u ∈ T7 L N → (Finset.univ.filter fun c : Fin 6 => 4 ≤ (supp L c3 c).card).card ≤ 3) := by
  set prof := List.ofFn fun i : Fin 6 => (supp L c3 (ord i)).card
  set s0 := prof.headD 0
  set has5 := prof.any (fun x => x == 5 || x == 8 || x == 11)
  set uNeed6 := decide (s0 ≤ 11)
  have hs0_eq : s0 = (supp L c3 (ord 0)).card := rfl
  have hs_le_s0 : ∀ i : Fin 6, (supp L c3 (ord i)).card ≤ s0 := fun i =>
    hs0_eq.symm ▸ hord_dec 0 i (Nat.zero_le _)
  have hs_ge3 : ∀ i : Fin 6, 3 ≤ (supp L c3 (ord i)).card := fun i => (supp_card_bounds L hW12 hno5 c3 hc3 (ord i)).1
  have hs_le12 : ∀ i : Fin 6, (supp L c3 (ord i)).card ≤ 12 := fun i => (supp_card_bounds L hW12 hno5 c3 hc3 (ord i)).2
  have hV10_subW := V10_subset_W L hsize hlin hcov
  have hM_subW := Mset_subset_W L hsize hlin hcov
  have hE2_L2 : ∀ e ∈ L2 L, e.card = 2 := fun e he => (Finset.mem_filter.mp he).2
  have hV10_M_dj : Disjoint (V10 L) (Mset L) := Finset.disjoint_left.mpr fun v h1 h2 => by
    have := (Finset.mem_filter.mp h1).2
    rcases Finset.mem_union.mp h2 with h | h <;> have := (Finset.mem_filter.mp h).2 <;> omega
  -- Helper: unique color of a V10 vertex in ord coordinates!
  have hV10_uniq : ∀ v ∈ V10 L, ∃! j : Fin 6, v ∈ supp L c3 (ord j) := fun v hv => by
    have hvW := hV10_subW hv
    have hd10 : deg2 L v = 10 := (Finset.mem_filter.mp hv).2
    obtain ⟨B, hBL, hvB, huniq, _, _⟩ := unique_block_of_deg2_ge_9 L hsize hlin hcov hvW (by omega)
    refine ⟨ord.symm (c3 ⟨B, hBL⟩), ?_, fun j hj => ?_⟩
    · dsimp only; rw [Equiv.apply_symm_apply]; exact (mem_supp_iff L c3 _ v).mpr ⟨⟨B, hBL⟩, hvB, rfl⟩
    · obtain ⟨A, hvA, hAc⟩ := (mem_supp_iff L c3 (ord j) v).mp hj
      have hAB : A = ⟨B, hBL⟩ := Subtype.ext (huniq A.1 A.2 hvA)
      rw [hAB] at hAc; exact ord.injective (by rw [Equiv.apply_symm_apply, hAc])
  -- Helper: misses count before step c (among j < c with s_j ≠ 12 and v ∉ supp (ord j))!
  let missBefore (N : Fin 6 → Finset (Finset (Fin 13))) (c : ℕ) (v : Fin 13) : ℕ :=
    (Finset.univ.filter fun j : Fin 6 => j.1 < c ∧ (supp L c3 (ord j)).card ≠ 12 ∧
      v ∉ supp L c3 (ord j) ∧ ¬ ∃ e ∈ N (ord j), v ∈ e).card
  let hitsBefore (N : Fin 6 → Finset (Finset (Fin 13))) (c : ℕ) (v : Fin 13) : ℕ :=
    (Finset.univ.filter fun j : Fin 6 => j.1 < c ∧ ∃ e ∈ N (ord j), v ∈ e).card
  let availBefore (c : ℕ) (v : Fin 13) : ℕ :=
    (Finset.univ.filter fun j : Fin 6 => j.1 < c ∧ (supp L c3 (ord j)).card ≠ 12 ∧ v ∉ supp L c3 (ord j)).card
  let nbOf (c : ℕ) : ℕ :=
    (Finset.univ.filter fun j : Fin 6 => j.1 < c ∧ (supp L c3 (ord j)).card ≠ 12).card
  -- Helper: if N (ord j) = ∅ for all j ≥ c, then hitsN N v = hitsBefore N c v!
  have hhits_eq_before : ∀ (N : Fin 6 → Finset (Finset (Fin 13))) (c : ℕ),
      (∀ j : Fin 6, c ≤ j.1 → N (ord j) = ∅) → ∀ v, hitsN N v = hitsBefore N c v := fun N c hzero v => by
    dsimp only [hitsN, hitsBefore]
    refine Finset.card_bij (fun x _ => ord.symm x) (fun x hx => ?_) (fun _ _ _ _ h => ord.symm.injective h) (fun j hj => ?_)
    · obtain ⟨_, e, he, hve⟩ := Finset.mem_filter.mp hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, e, by rwa [Equiv.apply_symm_apply], hve⟩
      by_contra hge; push Not at hge
      have hx0 : N x = ∅ := by rw [← Equiv.apply_symm_apply ord x]; exact hzero (ord.symm x) hge
      rw [hx0] at he; exact Finset.notMem_empty _ he
    · obtain ⟨_, _, e, he, hve⟩ := Finset.mem_filter.mp hj
      exact ⟨ord j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he, hve⟩, Equiv.symm_apply_apply ord j⟩
  -- Helper: for Compat N, every matched edge at color ord j has s_j ≠ 12 and v ∉ supp (ord j), so hitsBefore + missBefore = availBefore!
  have hhits_add_miss : ∀ (N : Fin 6 → Finset (Finset (Fin 13))) (hC : Compat L c3 N) (c : ℕ) (v : Fin 13),
      hitsBefore N c v + missBefore N c v = availBefore c v := fun N hC c v => by
    have hno12 : ∀ j : Fin 6, ∀ e ∈ N (ord j), (supp L c3 (ord j)).card ≠ 12 := fun j e he h12 => by
      have hsupW : supp L c3 (ord j) = Wset L :=
        Finset.eq_of_subset_of_card_le (supp_subset_W L c3 _) (by omega)
      have he2 : e.card = 2 := hE2_L2 e (hC.1 _ he)
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp he2
      have ha_nW : a ∉ Wset L := hsupW ▸ fun h => Finset.disjoint_left.mp (hC.2.2.1 _ {a, b} he) (Finset.mem_insert_self _ _) h
      have hb_nW : b ∉ Wset L := hsupW ▸ fun h => Finset.disjoint_left.mp (hC.2.2.1 _ {a, b} he) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) h
      obtain ⟨u', _, hu's⟩ := exists_unique_not_mem_W L hW12
      have ha_eq : a = u' := Finset.mem_singleton.mp (hu's ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ha_nW⟩)
      have hb_eq : b = u' := Finset.mem_singleton.mp (hu's ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hb_nW⟩)
      exact hab (ha_eq.trans hb_eq.symm)
    dsimp only [hitsBefore, missBefore, availBefore]
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun j h1 h2 =>
      (Finset.mem_filter.mp h2).2.2.2.2 (Finset.mem_filter.mp h1).2.2)]
    congr 1; ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨hjc, e, he, hve⟩ | ⟨hjc, h12, hns, _⟩)
      · exact ⟨hjc, hno12 j e he, fun hs => Finset.disjoint_left.mp (hC.2.2.1 _ e he) hve hs⟩
      · exact ⟨hjc, h12, hns⟩
    · rintro ⟨hjc, h12, hns⟩
      by_cases hex : ∃ e ∈ N (ord j), v ∈ e
      · exact Or.inl ⟨hjc, hex⟩
      · exact Or.inr ⟨hjc, h12, hns, hex⟩
  -- Helper: gDeg lower bound on G_c = (remEdges L N)[V_c] for u, M_rem, and V10!
  have hgDeg_ge_rem : ∀ (N : Fin 6 → Finset (Finset (Fin 13))) (c : Fin 6) (v : Fin 13),
      degR L N v - (supp L c3 c).card ≤ gDeg (remEdges L N) (Finset.univ \ supp L c3 c) v := fun N c v => by
    have hE2 : ∀ e ∈ remEdges L N, e.card = 2 := fun e he => hE2_L2 e (Finset.mem_sdiff.mp he).1
    have hbij : degR L N v = (Finset.univ.filter fun w : Fin 13 => ({v, w} : Finset (Fin 13)) ∈ remEdges L N).card := by
      dsimp only [degR]
      symm
      refine Finset.card_bij (fun w _ => ({v, w} : Finset (Fin 13)))
        (fun w hw => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).2, Finset.mem_insert_self _ _⟩)
        (fun w₁ hw₁ w₂ hw₂ heq => by
          have h1 := hE2 {v, w₁} (Finset.mem_filter.mp hw₁).2
          have hne1 : v ≠ w₁ := fun h => by rw [h, Finset.pair_eq_singleton, Finset.card_singleton] at h1; omega
          have hm : w₁ ∈ ({v, w₂} : Finset (Fin 13)) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          exact hm.resolve_left hne1.symm)
        (fun e he => by
          obtain ⟨heR, hve⟩ := Finset.mem_filter.mp he
          obtain ⟨a, b, _, rfl⟩ := Finset.card_eq_two.mp (hE2 e heR)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hve
          rcases hve with rfl | rfl
          · exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heR⟩, rfl⟩
          · exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [Finset.pair_comm]⟩, Finset.pair_comm _ _⟩)
    have hsplit : (Finset.univ.filter fun w : Fin 13 => ({v, w} : Finset (Fin 13)) ∈ remEdges L N).card =
        gDeg (remEdges L N) (Finset.univ \ supp L c3 c) v +
        ((supp L c3 c).filter fun w => ({v, w} : Finset (Fin 13)) ∈ remEdges L N).card := by
      dsimp only [gDeg]
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter Finset.sdiff_disjoint)]
      congr 1; ext w; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
      by_cases h : w ∈ supp L c3 c <;> tauto
    have hle : ((supp L c3 c).filter fun w => ({v, w} : Finset (Fin 13)) ∈ remEdges L N).card ≤ (supp L c3 c).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    omega
  -- Bonus +1 degree bound for v ∈ V10 when its unique block B_v intersects supp L c3 c!
  have hgDeg_ge_rem_bonus : ∀ (N : Fin 6 → Finset (Finset (Fin 13))) (c : Fin 6) (v : Fin 13),
      v ∈ V10 L → v ∉ supp L c3 c →
      (∃ B ∈ L3 L, v ∈ B ∧ (B ∩ supp L c3 c).Nonempty) →
      degR L N v + 1 - (supp L c3 c).card ≤ gDeg (remEdges L N) (Finset.univ \ supp L c3 c) v := fun N c v hv10 hvns ⟨B, hBL, hvB, w0, hw0⟩ => by
    obtain ⟨hw0B, hw0S⟩ := Finset.mem_inter.mp hw0
    have hnotR : ({v, w0} : Finset (Fin 13)) ∉ remEdges L N := fun hmem => by
      have hL2 : ({v, w0} : Finset (Fin 13)) ∈ L2 L := (Finset.mem_sdiff.mp hmem).1
      have hvw_ne : v ≠ w0 := fun h => hvns (h ▸ hw0S)
      have hne_b : B ≠ {v, w0} := fun h => by
        have := (Finset.mem_filter.mp hBL).2; rw [h, Finset.card_pair hvw_ne] at this; omega
      have hsub : ({v, w0} : Finset (Fin 13)) ⊆ B ∩ {v, w0} := fun z hz => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl; exact Finset.mem_inter.mpr ⟨hvB, Finset.mem_insert_self _ _⟩
        exact Finset.mem_inter.mpr ⟨hw0B, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
      have h1 := hlin B (Finset.mem_filter.mp hBL).1 {v, w0} (Finset.mem_filter.mp hL2).1 hne_b
      have h2 := Finset.card_le_card hsub; rw [Finset.card_pair hvw_ne] at h2; omega
    have hE2 : ∀ e ∈ remEdges L N, e.card = 2 := fun e he => hE2_L2 e (Finset.mem_sdiff.mp he).1
    have hbij : degR L N v = (Finset.univ.filter fun w : Fin 13 => ({v, w} : Finset (Fin 13)) ∈ remEdges L N).card := by
      dsimp only [degR]
      symm
      refine Finset.card_bij (fun w _ => ({v, w} : Finset (Fin 13)))
        (fun w hw => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).2, Finset.mem_insert_self _ _⟩)
        (fun w₁ hw₁ w₂ hw₂ heq => by
          have h1 := hE2 {v, w₁} (Finset.mem_filter.mp hw₁).2
          have hne1 : v ≠ w₁ := fun h => by rw [h, Finset.pair_eq_singleton, Finset.card_singleton] at h1; omega
          have hm : w₁ ∈ ({v, w₂} : Finset (Fin 13)) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          exact hm.resolve_left hne1.symm)
        (fun e he => by
          obtain ⟨heR, hve⟩ := Finset.mem_filter.mp he
          obtain ⟨a, b, _, rfl⟩ := Finset.card_eq_two.mp (hE2 e heR)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hve
          rcases hve with rfl | rfl
          · exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heR⟩, rfl⟩
          · exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [Finset.pair_comm]⟩, Finset.pair_comm _ _⟩)
    have hsplit : (Finset.univ.filter fun w : Fin 13 => ({v, w} : Finset (Fin 13)) ∈ remEdges L N).card =
        gDeg (remEdges L N) (Finset.univ \ supp L c3 c) v +
        ((supp L c3 c).filter fun w => ({v, w} : Finset (Fin 13)) ∈ remEdges L N).card := by
      dsimp only [gDeg]
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter Finset.sdiff_disjoint)]
      congr 1; ext w; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
      by_cases h : w ∈ supp L c3 c <;> tauto
    have hle : ((supp L c3 c).filter fun w => ({v, w} : Finset (Fin 13)) ∈ remEdges L N).card ≤ (supp L c3 c).card - 1 := by
      have hsub : (supp L c3 c).filter (fun w => ({v, w} : Finset (Fin 13)) ∈ remEdges L N) ⊆ (supp L c3 c).erase w0 :=
        fun w hw => Finset.mem_erase.mpr ⟨fun h => hnotR (h ▸ (Finset.mem_filter.mp hw).2), (Finset.mem_filter.mp hw).1⟩
      exact (Finset.card_le_card hsub).trans (by rw [Finset.card_erase_of_mem hw0S])
    have hSpos : 1 ≤ (supp L c3 c).card := Finset.card_pos.mpr ⟨w0, hw0S⟩
    omega
  -- Main induction over steps `c = 0..6`:
  -- Invariant `Inv c N Clo S1lo S2lo st`!
  let Inv (c : ℕ) (N : Fin 6 → Finset (Finset (Fin 13)))
      (Clo S1lo S2lo : Finset (Fin 13)) (st : AggSt) : Prop :=
    let (cu, cl, s1u, s1l, s2l, hv, s1v, s2v) := st
    Compat L c3 N ∧
    (∀ j : Fin 6, c ≤ j.1 → N (ord j) = ∅) ∧
    -- Frozen partition of Mset: Clo, S1lo, S2lo are pairwise disjoint subsets of Mset
    Clo ⊆ Mset L ∧ S1lo ⊆ Mset L ∧ S2lo ⊆ Mset L ∧
    Disjoint Clo S1lo ∧ Disjoint Clo S2lo ∧ Disjoint S1lo S2lo ∧
    -- Every still-active Mset vertex (`degR L N v ≥ 8`) has bounded miss count matching its bucket!
    (∀ v ∈ Mset L, 8 ≤ degR L N v →
      missBefore N c v ≤ 3 ∧
      (v ∈ Clo → missBefore N c v = 3) ∧
      (v ∈ S1lo → missBefore N c v = 2) ∧
      (v ∈ S2lo → missBefore N c v = 1) ∧
      (v ∉ Clo → c < 6 → missBefore N c v ≤ 2) ∧
      (v ∉ Clo → v ∉ S1lo → c < 5 → missBefore N c v ≤ 1) ∧
      (v ∉ Clo → v ∉ S1lo → v ∉ S2lo → c < 4 → missBefore N c v = 0)) ∧
    Clo.card = cl ∧ S1lo.card = s1l ∧ (c < 4 → S2lo.card ≤ s2l) ∧
    -- V10 tracking: no vertex has missBefore ≥ 3, exact counts for hv and (c < 6 → s1v), upper bound for s2v
    (∀ v ∈ V10 L, missBefore N c v ≤ 2) ∧
    ((V10 L).filter fun v => missBefore N c v = 2).card = hv ∧
    (c < 6 → ((V10 L).filter fun v => missBefore N c v = 1).card = s1v) ∧
    (c < 5 → ((V10 L).filter fun v => missBefore N c v = 0).card ≤ s2v) ∧
    -- u tracking: u has miss count (including s=12!) tracked by (cu, s1u)
    (let mu := (Finset.univ.filter fun j : Fin 6 => j.1 < c ∧ ¬ ∃ e ∈ N (ord j), u ∈ e).card
     (uNeed6 = true → mu = 0 ∧ cu = 1 ∧ s1u = 0) ∧
     (uNeed6 = false → mu ≤ 1 ∧ cu = mu ∧ s1u = 1 - mu)) ∧
    -- Hset count invariant: hv + (if uNeed6 then 0 else cu) ≤ 1!
    hv + (if uNeed6 then 0 else cu) ≤ 1
  -- Induction on remaining list `rem = prof.drop c`!
  have hloop : ∀ (c : ℕ) (hc : c ≤ 6) (states : List AggSt),
      runAggLoop s0 has5 uNeed6 s1lFirst (prof.drop c) c (nbOf c) states = true →
      (∃ N Clo S1lo S2lo, ∃ st ∈ states, Inv c N Clo S1lo S2lo st) →
      ∃ N Clo S1lo S2lo st, Inv 6 N Clo S1lo S2lo st := by
    intro c
    suffices h : ∀ (remLen : ℕ) (c : ℕ) (hc : c + remLen = 6) (states : List AggSt),
        runAggLoop s0 has5 uNeed6 s1lFirst (prof.drop c) c (nbOf c) states = true →
        (∃ N Clo S1lo S2lo, ∃ st ∈ states, Inv c N Clo S1lo S2lo st) →
        ∃ N Clo S1lo S2lo st, Inv 6 N Clo S1lo S2lo st by
      intro hc states hrun hex; exact h (6 - c) c (by omega) states hrun hex
    intro remLen
    induction remLen with
    | zero =>
        intro c hc states _ hex
        have hc6 : c = 6 := by omega
        subst hc6; obtain ⟨N, Clo, S1lo, S2lo, st, _, hinv⟩ := hex
        exact ⟨N, Clo, S1lo, S2lo, st, hinv⟩
    | succ r ih =>
        intro c hc states hrun hex
        have hc6 : c < 6 := by omega
        let cF : Fin 6 := ⟨c, hc6⟩
        set s := (supp L c3 (ord cF)).card
        set n := 13 - s
        have hdrop : prof.drop c = s :: prof.drop (c + 1) := by
          have hlen : prof.length = 6 := List.length_ofFn
          rw [List.drop_eq_getElem_cons (by omega)]
          congr 1; dsimp only [prof, s, cF]; rw [List.getElem_ofFn]
        rw [hdrop] at hrun
        dsimp only [runAggLoop] at hrun
        set resOpt := states.foldl (fun accOpt st =>
          match accOpt with
          | none => none
          | some acc =>
            match aggStepOne s0 s (13 - s) c (nbOf c) has5 uNeed6 s1lFirst st with
            | none => none
            | some nxt => some (nxt.foldl (fun a x => insertDedup x a) acc)) (some [])
        cases hres : resOpt with
        | none => rw [hres] at hrun; cases hrun
        | some nxtStates =>
            rw [hres] at hrun
            dsimp only [resOpt] at hres
            -- Note nbOf (c + 1) = if s == 12 then nbOf c else nbOf c + 1!
            have hnb_succ : nbOf (c + 1) = if s == 12 then nbOf c else nbOf c + 1 := by
              dsimp only [nbOf]
              have hpart : (Finset.univ.filter fun j : Fin 6 => j.1 < c + 1 ∧ (supp L c3 (ord j)).card ≠ 12) =
                  (Finset.univ.filter fun j : Fin 6 => j.1 < c ∧ (supp L c3 (ord j)).card ≠ 12) ∪
                  (if s = 12 then ∅ else {cF}) := by
                ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
                by_cases hs12 : s = 12
                · rw [if_pos hs12]; simp only [Finset.notMem_empty, or_false]
                  exact ⟨fun ⟨h1, h2⟩ => ⟨by
                    by_contra hge; have hjc : j = cF := Fin.ext (by dsimp [cF]; omega); exact h2 (hjc ▸ hs12), h2⟩,
                    fun ⟨h1, h2⟩ => ⟨by omega, h2⟩⟩
                · rw [if_neg hs12]; simp only [Finset.mem_singleton]
                  constructor
                  · rintro ⟨h1, h2⟩
                    by_cases hjc : j.1 < c; exact Or.inl ⟨hjc, h2⟩; exact Or.inr (Fin.ext (by dsimp [cF]; omega))
                  · rintro (⟨h1, h2⟩ | rfl); exact ⟨by omega, h2⟩; exact ⟨Nat.lt_succ_self c, hs12⟩
              rw [hpart]
              by_cases hs12 : s = 12
              · simp [hs12]
              · rw [if_neg hs12, if_neg (by simp [hs12]), Finset.card_union_of_disjoint
                  (Finset.disjoint_singleton_right.mpr (by simp [cF])), Finset.card_singleton]
            rw [← hnb_succ] at hrun
            -- Unpack the active witness state `st ∈ states`!
            obtain ⟨N, Clo, S1lo, S2lo, st, hst_mem, hinv⟩ := hex
            obtain ⟨_, hstep_ex⟩ := foldl_opt_spec_gen hres (fun _ => rfl) fun a b a' h => by
              cases h1 : aggStepOne s0 s (13 - s) c (nbOf c) has5 uNeed6 s1lFirst b with
              | none => rw [h1] at h; cases h
              | some nxt =>
                  rw [h1] at h; cases h
                  exact fun x hx => (foldl_insertDedup_mem nxt a x).mpr (Or.inl hx)
            obtain ⟨a0, a1, ha1, ha1_sub⟩ := hstep_ex st hst_mem
            cases hagg : aggStepOne s0 s (13 - s) c (nbOf c) has5 uNeed6 s1lFirst st with
            | none => rw [hagg] at ha1; cases ha1
            | some nxt =>
                rw [hagg] at ha1; cases ha1
                have hnxt_in : ∀ st' ∈ nxt, st' ∈ nxtStates := fun st' hst' =>
                  ha1_sub st' ((foldl_insertDedup_mem nxt a0 st').mpr (Or.inr hst'))
                -- Now unpack `st` and perform step `c → c + 1`!
                rcases st with ⟨cu, cl, s1u, s1l, s2l, hv, s1v, s2v⟩
                obtain ⟨hC, hzero, hClo_M, hS1lo_M, hS2lo_M, hdj_C1, hdj_C2, hdj_12,
                  hM_miss, hClo_c, hS1lo_c, hS2lo_c, hV10_le2, hHv_c, hS1v_c, hS2v_c, hu_tr, hH_bd⟩ := hinv
                refine ih (c + 1) (by omega) nxtStates hrun ?_
                -- Branch 1: `s = 12` (leave N unchanged; u gets missed at color ord cF!)
                by_cases hs12 : s = 12
                · dsimp only [aggStepOne] at hagg
                  rw [if_pos (by simp [hs12])] at hagg
                  by_cases hcu0 : cu > 0
                  · rw [if_pos hcu0] at hagg; cases hagg
                  · rw [if_neg hcu0] at hagg; cases hagg
                    have hcu_eq0 : cu = 0 := by omega
                    have huN_f : uNeed6 = false := by
                      by_contra hne; have ht : uNeed6 = true := Bool.eq_true_of_not_eq_false hne
                      have := (hu_tr.1 ht).2.1; omega
                    have hs1u_eq1 : s1u = 1 := by have := (hu_tr.2 huN_f); omega
                    refine ⟨N, Clo, S1lo, S2lo, (cu + s1u, cl, 0, s1l, s2l, hv, s1v, s2v),
                      hnxt_in _ (List.mem_cons_self ..), ?_⟩
                    have hmiss_same : ∀ v, missBefore N (c + 1) v = missBefore N c v := fun v => by
                      dsimp only [missBefore]; congr 1; ext j
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                      exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨by
                        by_contra hge; have hjc : j = cF := Fin.ext (by dsimp [cF]; omega); exact h2 (hjc ▸ hs12), h2, h3, h4⟩,
                        fun ⟨h1, h2, h3, h4⟩ => ⟨by omega, h2, h3, h4⟩⟩
                    have hmu_succ : (Finset.univ.filter fun j : Fin 6 => j.1 < c + 1 ∧ ¬ ∃ e ∈ N (ord j), u ∈ e).card =
                        (Finset.univ.filter fun j : Fin 6 => j.1 < c ∧ ¬ ∃ e ∈ N (ord j), u ∈ e).card + 1 := by
                      have heq : (Finset.univ.filter fun j : Fin 6 => j.1 < c + 1 ∧ ¬ ∃ e ∈ N (ord j), u ∈ e) =
                          insert cF (Finset.univ.filter fun j : Fin 6 => j.1 < c ∧ ¬ ∃ e ∈ N (ord j), u ∈ e) := by
                        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
                        constructor
                        · rintro ⟨h1, h2⟩
                          by_cases hlt : j.1 < c; exact Or.inr ⟨hlt, h2⟩; exact Or.inl (Fin.ext (by dsimp [cF]; omega))
                        · rintro (rfl | ⟨h1, h2⟩)
                          · exact ⟨Nat.lt_succ_self c, fun ⟨e, he, _⟩ => by rw [hzero cF le_rfl] at he; exact Finset.notMem_empty _ he⟩
                          · exact ⟨by omega, h2⟩
                      rw [heq, Finset.card_insert_of_notMem (by simp [cF])]
                    have hhv0 : hv = 0 := by
                      have hsc0 : c = 0 := by
                        have hle := hs_le_s0 cF; have h12 := hs_le12 0
                        by_contra hc0; have h0 := hord_dec 0 cF (Nat.zero_le _)
                        -- Two colors with s = 12 have minCost 8 + 8 + 4*2 = 24 > 23!
                        have hct : ∑ c : Fin 6, colorCost L c3 c ≤ 23 := sum_colorCost_le_23 L hsize hlin hcov h55 c3
                        have h012 : (supp L c3 (ord 0)).card = 12 := by omega
                        have hne0 : ord 0 ≠ ord cF := fun h => hc0 (congrArg Fin.val (ord.injective h)).symm
                        have hper : ∀ x : Fin 6, (if x = ord 0 ∨ x = ord cF then 8 else 2) ≤ colorCost L c3 x := fun x => by
                          have h1 : minCost6 (supp L c3 x).card ≤ colorCost L c3 x := (color_table_bounds L hle5 hW12 hno5 c3 hc3 x).1
                          split_ifs with h12'
                          · rcases h12' with rfl | rfl
                            · rw [h012] at h1; simpa [minCost6] using h1
                            · have hs12' : (supp L c3 (ord cF)).card = 12 := hs12
                              rw [hs12'] at h1; simpa [minCost6] using h1
                          · have hbd : 3 ≤ (supp L c3 x).card ∧ (supp L c3 x).card ≤ 12 := supp_card_bounds L hW12 hno5 c3 hc3 x
                            have : 2 ≤ minCost6 (supp L c3 x).card := by
                              have := hbd.1; have := hbd.2; interval_cases (supp L c3 x).card <;> simp [minCost6]
                            omega
                        have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 6))) fun x _ => hper x
                        have hsp1 := Finset.add_sum_erase (Finset.univ : Finset (Fin 6)) (fun x => if x = ord 0 ∨ x = ord cF then 8 else 2) (Finset.mem_univ (ord 0))
                        have hsp2 := Finset.add_sum_erase (Finset.univ.erase (ord 0)) (fun x => if x = ord 0 ∨ x = ord cF then 8 else 2) (Finset.mem_erase.mpr ⟨hne0.symm, Finset.mem_univ (ord cF)⟩)
                        have hrest : ∑ x ∈ (Finset.univ.erase (ord 0)).erase (ord cF), (if x = ord 0 ∨ x = ord cF then 8 else 2) = 8 := by
                          rw [Finset.sum_congr rfl fun x hx => if_neg (by
                            intro h; rcases h with rfl | rfl
                            · exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hx)).1 rfl
                            · exact (Finset.mem_erase.mp hx).1 rfl),
                            Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne0.symm, Finset.mem_univ _⟩),
                            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; rfl
                        rw [if_pos (Or.inl rfl)] at hsp1; rw [if_pos (Or.inr rfl)] at hsp2; omega
                      subst hsc0; rw [← hHv_c]
                      exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun v _ => by simp [missBefore])
                    refine ⟨hC, fun j hj => hzero j (by omega), hClo_M, hS1lo_M, hS2lo_M, hdj_C1, hdj_C2, hdj_12,
                      fun v hvM hd8 => by
                        obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hM_miss v hvM hd8
                        rw [hmiss_same]
                        exact ⟨h1, h2, h3, h4, fun h _ => h5 h (by omega), fun h1' h2' _ => h6 h1' h2' (by omega), fun h1' h2' h3' _ => h7 h1' h2' h3' (by omega)⟩,
                      hClo_c, hS1lo_c, fun hlt => hS2lo_c (by omega),
                      fun v hv => by rw [hmiss_same]; exact hV10_le2 v hv,
                      by simpa [hmiss_same] using hHv_c,
                      fun _ => by simpa [hmiss_same] using hS1v_c (by omega),
                      fun hlt => by simpa [hmiss_same] using hS2v_c (by omega),
                      ⟨fun ht => Bool.noConfusion (huN_f ▸ ht), fun _ => by rw [hmu_succ]; have := hu_tr.2 huN_f; omega⟩,
                      by simp [huN_f, hhv0, hcu_eq0, hs1u_eq1]⟩
                · -- Branch 2: `s < 12`! Construct the lex-max matching M on G_c = (remEdges L N)[V_c]!
                  set nb := nbOf c
                  set duC := (12 - nb) - s
                  set duS1 := (12 - nb) - s
                  set dLo := 8 - s
                  set dHv := (if s0 == 12 then Nat.min 10 (12 - nb) else Nat.min 10 (13 - nb)) - s
                  set dS1v := (if s0 == 12 then Nat.min 10 (11 - nb) else Nat.min 10 (12 - nb)) - s
                  set dS2v := (if s0 == 12 then Nat.min 10 (10 - nb) else Nat.min 10 (11 - nb)) - s
                  set no5B := aggNo5 has5 s s0
                  set ctot := cu + cl + hv
                  set dCmin :=
                    let a := if cu > 0 then duC else 99
                    let b := if cl > 0 then Nat.min a dLo else a
                    if hv > 0 then Nat.min b dHv else b
                  have hfailC : ¬ (ctot > 0 ∧ ctot > dCmin) :=
                    aggStepOne_dCmin s0 s n c nb has5 uNeed6 s1lFirst cu cl s1u s1l s2l hv s1v s2v nxt hagg hs12
                  · set Vc := Finset.univ \ supp L c3 (ord cF)
                    set Ec := remEdges L N
                    have hE2_c : ∀ e ∈ Ec, e.card = 2 := fun e he => hE2_L2 e (Finset.mem_sdiff.mp he).1
                    have hVc_card : Vc.card = n := by
                      rw [card_sdiff_sub (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
                    have hgDeg_c : ∀ v : Fin 13, degR L N v - s ≤ gDeg Ec Vc v := fun v => hgDeg_ge_rem N (ord cF) v
                    have huVc : u ∈ Vc := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => hu_notW (supp_subset_W L c3 _ h)⟩
                    -- Define current active subsets in Vc!
                    set Mrem := (Mset L).filter fun v => 8 ≤ degR L N v
                    set Hv := (V10 L).filter fun v => missBefore N c v = 2
                    set S1v := (V10 L).filter fun v => missBefore N c v = 1
                    set S2v := (V10 L).filter fun v => missBefore N c v = 0
                    set Call := (if cu > 0 then ({u} : Finset (Fin 13)) else ∅) ∪ (Mrem ∩ Clo) ∪ Hv
                    set U1 := if s1u > 0 then ({u} : Finset (Fin 13)) else ∅
                    set S2vUse := if c ≤ 4 then S2v else ∅
                    -- Nested 5-level priority chain Ps : Fin 5 → Finset (Fin 13) inside Vc!
                    let Ps : Fin 5 → Finset (Fin 13) := fun i =>
                      match i.1 with
                      | 0 => Call ∩ Vc
                      | 1 => (Call ∪ U1 ∪ S1v) ∩ Vc
                      | 2 => if !s1lFirst then (Call ∪ U1 ∪ S1v ∪ S2vUse) ∩ Vc
                             else (Call ∪ U1 ∪ S1v ∪ (Mrem ∩ S1lo)) ∩ Vc
                      | 3 => (Call ∪ U1 ∪ S1v ∪ S2vUse ∪ (Mrem ∩ S1lo)) ∩ Vc
                      | _ => (insert u (V10 L ∪ Mrem)) ∩ Vc
                    have hPs0 : Ps 0 = Call ∩ Vc := rfl
                    have hPs1 : Ps 1 = (Call ∪ U1 ∪ S1v) ∩ Vc := rfl
                    have hPs2 : Ps 2 = (if !s1lFirst then (Call ∪ U1 ∪ S1v ∪ S2vUse) ∩ Vc
                        else (Call ∪ U1 ∪ S1v ∪ (Mrem ∩ S1lo)) ∩ Vc) := rfl
                    have hPs3 : Ps 3 = (Call ∪ U1 ∪ S1v ∪ S2vUse ∪ (Mrem ∩ S1lo)) ∩ Vc := rfl
                    have hPs4 : Ps 4 = (insert u (V10 L ∪ Mrem)) ∩ Vc := rfl
                    have hPsub : ∀ i : Fin 5, Ps i ⊆ Vc := fun i => by
                      have h0 : Ps 0 ⊆ Vc := by rw [hPs0]; exact Finset.inter_subset_right
                      have h1 : Ps 1 ⊆ Vc := by rw [hPs1]; exact Finset.inter_subset_right
                      have h2 : Ps 2 ⊆ Vc := by rw [hPs2]; split_ifs <;> exact Finset.inter_subset_right
                      have h3 : Ps 3 ⊆ Vc := by rw [hPs3]; exact Finset.inter_subset_right
                      have h4 : Ps 4 ⊆ Vc := by rw [hPs4]; exact Finset.inter_subset_right
                      fin_cases i <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4
                    have hMono : ∀ i j : Fin 5, i.1 ≤ j.1 → Ps i ⊆ Ps j := fun i j hij => by
                      have hsub34 : (Call ∪ U1 ∪ S1v ∪ S2vUse ∪ (Mrem ∩ S1lo)) ⊆ insert u (V10 L ∪ Mrem) := by
                        have hU : ∀ (p : Prop) [Decidable p], (if p then ({u} : Finset (Fin 13)) else ∅) ⊆ insert u (V10 L ∪ Mrem) := by
                          intro p _; split_ifs
                          · exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)
                          · exact Finset.empty_subset _
                        have hV10 : V10 L ⊆ insert u (V10 L ∪ Mrem) := Finset.subset_union_left.trans (Finset.subset_insert _ _)
                        have hMr : Mrem ⊆ insert u (V10 L ∪ Mrem) := Finset.subset_union_right.trans (Finset.subset_insert _ _)
                        refine Finset.union_subset (Finset.union_subset (Finset.union_subset (Finset.union_subset ?_ (hU _))
                          ((Finset.filter_subset _ _).trans hV10)) ?_) (Finset.inter_subset_left.trans hMr)
                        · exact Finset.union_subset (Finset.union_subset (hU _) (Finset.inter_subset_left.trans hMr))
                            ((Finset.filter_subset _ _).trans hV10)
                        · dsimp only [S2vUse]; split_ifs
                          · exact (Finset.filter_subset _ _).trans hV10
                          · exact Finset.empty_subset _
                      have h01 : Ps 0 ⊆ Ps 1 := by rw [hPs0, hPs1]; exact Finset.inter_subset_inter_right (Finset.subset_union_left.trans Finset.subset_union_left)
                      have h12 : Ps 1 ⊆ Ps 2 := by rw [hPs1, hPs2]; split_ifs <;> exact Finset.inter_subset_inter_right Finset.subset_union_left
                      have h23 : Ps 2 ⊆ Ps 3 := by
                        rw [hPs2, hPs3]; split_ifs
                        · exact Finset.inter_subset_inter_right Finset.subset_union_left
                        · exact Finset.inter_subset_inter_right
                            (Finset.union_subset (Finset.subset_union_left.trans Finset.subset_union_left) Finset.subset_union_right)
                      have h34 : Ps 3 ⊆ Ps 4 := by rw [hPs3, hPs4]; exact Finset.inter_subset_inter_right hsub34
                      fin_cases i <;> fin_cases j <;> dsimp only at hij ⊢ <;> (try omega) <;> first
                        | exact Finset.Subset.rfl
                        | exact h01 | exact h12 | exact h23 | exact h34
                        | exact h01.trans h12 | exact h12.trans h23 | exact h23.trans h34
                        | exact (h01.trans h12).trans h23 | exact (h12.trans h23).trans h34
                        | exact ((h01.trans h12).trans h23).trans h34
                    -- Pick lex-max matching M on (Ec, Vc) with priority chain Ps!
                    obtain ⟨M, hM, hMmax⟩ := exists_lex_max_matching Ec Vc Ps
                    -- Degree lower bounds on G_c = (Ec, Vc)!
                    have hhits_u : hitsBefore N c u = nb := by
                      have h1 := hhits_add_miss N hC c u
                      have hav : availBefore c u = nb := by
                        dsimp only [availBefore, nb, nbOf]; congr 1; ext j
                        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                        exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, fun hs => hu_notW (supp_subset_W L c3 _ hs)⟩⟩
                      -- Note: missBefore N c u = 0!
                      -- Wait: if uNeed6 = true, mu = 0 so missBefore = 0!
                      -- If uNeed6 = false: s0 = 12 at j = 0, so at j = 0 (s = 12) it is excluded from missBefore!
                      -- And if mu = 1 with c ≥ 1, the 1 miss of u was at j = 0 (s = 12), so missBefore = 0!!
                      have hmu_miss0 : missBefore N c u = 0 := by
                        by_cases huN : uNeed6 = true
                        · have hmu0 := (hu_tr.1 huN).1
                          refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun j _ ⟨hjc, _, _, hnot⟩ => ?_)
                          have : j ∈ Finset.univ.filter fun j : Fin 6 => j.1 < c ∧ ¬ ∃ e ∈ N (ord j), u ∈ e :=
                            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjc, hnot⟩
                          have := Finset.card_pos.mpr ⟨j, this⟩; omega
                        · have huNf : uNeed6 = false := Bool.eq_false_iff.mpr huN
                          have hs012 : (supp L c3 (ord 0)).card = 12 := by
                            have := hs_le12 0; dsimp only [uNeed6] at huNf; rw [decide_eq_false_iff_not] at huNf; omega
                          by_cases hc0 : c = 0
                          · subst hc0; simp [missBefore]
                          · have h0_in : (0 : Fin 6) ∈ Finset.univ.filter fun j : Fin 6 => j.1 < c ∧ ¬ ∃ e ∈ N (ord j), u ∈ e := by
                              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, fun ⟨e, he, _⟩ => ?_⟩
                              have hsupW : supp L c3 (ord 0) = Wset L :=
                                Finset.eq_of_subset_of_card_le (supp_subset_W L c3 _) (by omega)
                              obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (hE2_L2 e (hC.1 _ he))
                              obtain ⟨u', _, hu's⟩ := exists_unique_not_mem_W L hW12
                              have ha : a = u' := Finset.mem_singleton.mp (hu's ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
                                hsupW ▸ fun h => Finset.disjoint_left.mp (hC.2.2.1 _ _ he) (Finset.mem_insert_self _ _) h⟩)
                              have hb : b = u' := Finset.mem_singleton.mp (hu's ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
                                hsupW ▸ fun h => Finset.disjoint_left.mp (hC.2.2.1 _ _ he) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) h⟩)
                              exact hab (ha.trans hb.symm)
                            have hmu_le1 := (hu_tr.2 huNf).1
                            have hmu_eq : (Finset.univ.filter fun j : Fin 6 => j.1 < c ∧ ¬ ∃ e ∈ N (ord j), u ∈ e) = {0} :=
                              (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr h0_in) (by simpa using hmu_le1)).symm
                            refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun j _ ⟨hjc, h12, _, hnot⟩ => ?_)
                            have hj0 : j = 0 := Finset.mem_singleton.mp (hmu_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjc, hnot⟩)
                            exact h12 (hj0 ▸ hs012)
                      omega
                    have hdegR_u : degR L N u = 12 - nb := by
                      have h1 := degR_add_hits L c3 N hC u
                      have h2 := deg2_not_mem_W L hsize hlin hcov hu_notW
                      rw [hhits_eq_before N c hzero u, hhits_u] at h1; omega
                    have hdu_ge : duC ≤ gDeg Ec Vc u := by
                      have := hgDeg_c u; rw [hdegR_u] at this; exact this
                    have hdM_ge : ∀ v ∈ Mrem, dLo ≤ gDeg Ec Vc v := fun v hv => by
                      have hd8 : 8 ≤ degR L N v := (Finset.mem_filter.mp hv).2
                      have := hgDeg_c v; dsimp only [dLo]; omega
                    -- V10 degree lower bound: for v ∈ V10 ∩ Vc with missBefore = m, deg_Gc(v) ≥ d(m)!
                    have hdV10_ge : ∀ v ∈ V10 L ∩ Vc,
                        (if s0 == 12 then Nat.min 10 (10 + missBefore N c v - nb)
                         else Nat.min 10 (11 + missBefore N c v - nb)) - s ≤ gDeg Ec Vc v := fun v hv => by
                      obtain ⟨hv10, hvVc⟩ := Finset.mem_inter.mp hv
                      have hvns : v ∉ supp L c3 (ord cF) := (Finset.mem_sdiff.mp hvVc).2
                      have hd10 : deg2 L v = 10 := (Finset.mem_filter.mp hv10).2
                      have h1 := degR_add_hits L c3 N hC v
                      rw [hd10, hhits_eq_before N c hzero v] at h1
                      have h2 := hhits_add_miss N hC c v
                      have hav_le : availBefore c v ≤ nb := Finset.card_le_card fun j hj => by
                        obtain ⟨_, h1, h2, _⟩ := Finset.mem_filter.mp hj
                        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩
                      have hdegR_ge : 10 + missBefore N c v - nb ≤ degR L N v := by omega
                      have hdegR_le10 : degR L N v ≤ 10 := by omega
                      by_cases hs012 : s0 = 12
                      · rw [if_pos (by simp [hs012])]
                        have := hgDeg_c v; simp only [Nat.min_def]; split_ifs <;> omega
                      · rw [if_neg (by simp [hs012])]
                        -- Split on unique color j_v of v: either j_v < c (availBefore = nb - 1) or j_v > c (bonus +1)!
                        obtain ⟨jv, hjv_in, hjv_uniq⟩ := hV10_uniq v hv10
                        have hjv_ne : jv ≠ cF := fun h => hvns (h ▸ hjv_in)
                        have hnb_eq_c : nb = c := by
                          dsimp only [nb, nbOf]
                          have heq : (Finset.univ.filter fun j : Fin 6 => j.1 < c ∧ (supp L c3 (ord j)).card ≠ 12) =
                              Finset.univ.filter fun j : Fin 6 => j.1 < c := by
                            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                            exact ⟨And.left, fun h => ⟨h, fun h12 => by have := hs_le_s0 j; have := hs_le12 0; omega⟩⟩
                          rw [heq]
                          refine Finset.card_bij (fun j _ => j.1) (fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
                            (fun _ _ _ _ h => Fin.ext h) (fun a ha => ⟨⟨a, by have := Finset.mem_range.mp ha; omega⟩,
                              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ha⟩, rfl⟩) |>.trans (Finset.card_range c)
                        by_cases hjlt : jv.1 < c
                        · have hav_lt : availBefore c v + 1 ≤ nb := by
                            have hj_in_nb : jv ∈ Finset.univ.filter fun j : Fin 6 => j.1 < c ∧ (supp L c3 (ord j)).card ≠ 12 :=
                              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjlt, fun h12 => by have := hs_le_s0 jv; have := hs_le12 0; omega⟩
                            have hsub : availBefore c v ≤ ((Finset.univ.filter fun j : Fin 6 => j.1 < c ∧ (supp L c3 (ord j)).card ≠ 12).erase jv).card :=
                              Finset.card_le_card fun j hj => Finset.mem_erase.mpr ⟨fun h => (Finset.mem_filter.mp hj).2.2.2 (h ▸ hjv_in),
                                Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.1, (Finset.mem_filter.mp hj).2.2.1⟩⟩
                            rw [Finset.card_erase_of_mem hj_in_nb] at hsub
                            have hpos : 1 ≤ nb := Finset.card_pos.mpr ⟨jv, hj_in_nb⟩
                            dsimp only [nb, nbOf] at hpos ⊢; omega
                          have := hgDeg_c v; simp only [Nat.min_def]; split_ifs <;> omega
                        · -- jv > c: since sorted descending, s_{jv} ≤ s_c ≤ s_c + 2, so max_sq_bonus_v10 gives +1!
                          have hle_sc : (supp L c3 (ord jv)).card ≤ (supp L c3 (ord cF)).card := hord_dec cF jv (by dsimp [cF]; omega)
                          obtain ⟨B, hBL, hvB, _, hB3, _⟩ := unique_block_of_deg2_ge_9 L hsize hlin hcov (hV10_subW hv10) (by omega)
                          have hBc : c3 ⟨B, hBL⟩ = ord jv := by
                            have hv_in : v ∈ supp L c3 (c3 ⟨B, hBL⟩) := (mem_supp_iff L c3 _ v).mpr ⟨⟨B, hBL⟩, hvB, rfl⟩
                            have := hjv_uniq (ord.symm (c3 ⟨B, hBL⟩)) (by dsimp only; rwa [Equiv.apply_symm_apply])
                            rw [← this, Equiv.apply_symm_apply]
                          have hBint : (B ∩ supp L c3 (ord cF)).Nonempty := by
                            by_contra hemp
                            have hdj : Disjoint B (supp L c3 (ord cF)) := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hemp)
                            have hmv := max_sq_move_block L c3 hc3 hmax ⟨B, hBL⟩ (ord cF) (fun h => hjv_ne (ord.injective (hBc.symm.trans h.symm))) hdj
                            rw [hBc, hB3 hd10] at hmv; omega
                          have hbon : degR L N v + 1 - s ≤ gDeg Ec Vc v := hgDeg_ge_rem_bonus N (ord cF) v hv10 hvns ⟨B, hBL, hvB, hBint⟩
                          have := hgDeg_c v
                          simp only [Nat.min_def]; split_ifs <;> omega
                    -- Step A1: Prove ALL of Ps 0 = Call ∩ Vc is matched (`Ps 0 ⊆ mVerts M`)!
                    have hP0_card : (Ps 0).card ≤ ctot := by
                      have hsub : Ps 0 ⊆ (if cu > 0 then ({u} : Finset (Fin 13)) else ∅) ∪ Clo ∪ Hv := fun v hv => by
                        rw [hPs0] at hv
                        have hvC := (Finset.mem_inter.mp hv).1
                        simp only [Call, Finset.mem_union, Finset.mem_inter] at hvC ⊢
                        rcases hvC with (h1 | ⟨_, h2⟩) | h3; exact Or.inl (Or.inl h1); exact Or.inl (Or.inr h2); exact Or.inr h3
                      have h1 := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
                        (Nat.add_le_add_right (Finset.card_union_le _ _) _))
                      have hcu_le : (if cu > 0 then ({u} : Finset (Fin 13)) else ∅).card ≤ cu := by split_ifs <;> simp <;> omega
                      omega
                    have hP0_matched : Ps 0 ⊆ mVerts M := by
                      refine lex_prefix_all_matched hE2_c hMono hPsub hM hMmax fun v hv0 => ?_
                      have hct_pos : ctot > 0 := by have := Finset.card_pos.mpr ⟨v, hv0⟩; omega
                      have hct_le : ctot ≤ dCmin := by by_contra hgt; exact hfailC ⟨hct_pos, by omega⟩
                      rw [hPs0] at hv0
                      have hvC := (Finset.mem_inter.mp hv0).1
                      have hvVc := (Finset.mem_inter.mp hv0).2
                      simp only [Call, Finset.mem_union, Finset.mem_inter] at hvC
                      rcases hvC with (hcu_m | ⟨hvM, hvClo⟩) | hvHv
                      · split_ifs at hcu_m with hcu_pos
                        · rw [Finset.mem_singleton.mp hcu_m]
                          have hd_le : dCmin ≤ duC := by
                            dsimp only [dCmin]; rw [if_pos hcu_pos]
                            split_ifs <;> first | exact le_rfl | exact Nat.min_le_left _ _ | exact (Nat.min_le_left _ _).trans (Nat.min_le_left _ _)
                          omega
                        · exact (Finset.notMem_empty _ hcu_m).elim
                      · have hcl_pos : cl > 0 := by have := Finset.card_pos.mpr ⟨v, hvClo⟩; omega
                        have hd_le : dCmin ≤ dLo := by
                          dsimp only [dCmin]; rw [if_pos hcl_pos]
                          split_ifs <;> first | exact Nat.min_le_right _ _ | exact (Nat.min_le_left _ _).trans (Nat.min_le_right _ _)
                        have := hdM_ge v hvM; omega
                      · have hhv_pos : hv > 0 := by have := Finset.card_pos.mpr ⟨v, hvHv⟩; omega
                        have hd_le : dCmin ≤ dHv := by
                          dsimp only [dCmin]; rw [if_pos hhv_pos]; exact Nat.min_le_right _ _
                        have h1 := hdV10_ge v (Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hvHv).1, hvVc⟩)
                        rw [(Finset.mem_filter.mp hvHv).2] at h1
                        simp only [Nat.reduceAdd] at h1; dsimp only [dHv] at hd_le; omega
                    -- Step A2: Define the actual unmatched subsets at step c!
                    set unmU := (U1 ∩ Vc) \ mVerts M
                    set unm1v := (S1v ∩ Vc) \ mVerts M
                    set unm2v := (S2vUse ∩ Vc) \ mVerts M
                    set unm1l := ((Mrem ∩ S1lo) ∩ Vc) \ mVerts M
                    set unm2l := ((Mrem ∩ S2lo) ∩ Vc) \ mVerts M
                    set unm3l := ((Mrem \ (Clo ∪ S1lo ∪ S2lo)) ∩ Vc) \ mVerts M
                    set qu := unmU.card
                    set q1v := unm1v.card
                    set q2v := unm2v.card
                    set q1l := unm1l.card
                    set q2l := unm2l.card
                    set q3l_real := unm3l.card
                    -- Pairwise disjointness of the 6 unmatched subsets!
                    have hdj_unm :
                        Disjoint unmU unm1v ∧ Disjoint unmU unm2v ∧ Disjoint unmU unm1l ∧ Disjoint unmU unm2l ∧ Disjoint unmU unm3l ∧
                        Disjoint unm1v unm2v ∧ Disjoint unm1v unm1l ∧ Disjoint unm1v unm2l ∧ Disjoint unm1v unm3l ∧
                        Disjoint unm2v unm1l ∧ Disjoint unm2v unm2l ∧ Disjoint unm2v unm3l ∧
                        Disjoint unm1l unm2l ∧ Disjoint unm1l unm3l ∧ Disjoint unm2l unm3l := by
                      have hU_u : ∀ v ∈ unmU, v = u := fun v hv => by
                        have h := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hv).1).1
                        dsimp only [U1] at h; split_ifs at h; exact Finset.mem_singleton.mp h; exact (Finset.notMem_empty _ h).elim
                      have h1v_W : ∀ v ∈ unm1v, v ∈ V10 L ∧ missBefore N c v = 1 := fun v hv =>
                        Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp hv).1).1
                      have h2v_W : ∀ v ∈ unm2v, v ∈ V10 L ∧ missBefore N c v = 0 := fun v hv => by
                        have h := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hv).1).1
                        dsimp only [S2vUse] at h; split_ifs at h; exact Finset.mem_filter.mp h; exact (Finset.notMem_empty _ h).elim
                      have h1l_M : ∀ v ∈ unm1l, v ∈ Mset L ∧ v ∈ S1lo := fun v hv => by
                        have h := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hv).1).1
                        exact ⟨(Finset.mem_filter.mp (Finset.mem_inter.mp h).1).1, (Finset.mem_inter.mp h).2⟩
                      have h2l_M : ∀ v ∈ unm2l, v ∈ Mset L ∧ v ∈ S2lo := fun v hv => by
                        have h := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hv).1).1
                        exact ⟨(Finset.mem_filter.mp (Finset.mem_inter.mp h).1).1, (Finset.mem_inter.mp h).2⟩
                      have h3l_M : ∀ v ∈ unm3l, v ∈ Mset L ∧ v ∉ S1lo ∧ v ∉ S2lo := fun v hv => by
                        have h := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hv).1).1
                        exact ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).1,
                          fun h1 => (Finset.mem_sdiff.mp h).2 (Finset.mem_union_left _ (Finset.mem_union_right _ h1)),
                          fun h2 => (Finset.mem_sdiff.mp h).2 (Finset.mem_union_right _ h2)⟩
                      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                      all_goals refine Finset.disjoint_left.mpr fun v h1 h2 => ?_
                      · exact hu_notW (hV10_subW (h1v_W v h2).1 |> fun hm => hU_u v h1 ▸ hm)
                      · exact hu_notW (hV10_subW (h2v_W v h2).1 |> fun hm => hU_u v h1 ▸ hm)
                      · exact hu_notW (hM_subW (h1l_M v h2).1 |> fun hm => hU_u v h1 ▸ hm)
                      · exact hu_notW (hM_subW (h2l_M v h2).1 |> fun hm => hU_u v h1 ▸ hm)
                      · exact hu_notW (hM_subW (h3l_M v h2).1 |> fun hm => hU_u v h1 ▸ hm)
                      · have := (h1v_W v h1).2; have := (h2v_W v h2).2; omega
                      · exact Finset.disjoint_left.mp hV10_M_dj (h1v_W v h1).1 (h1l_M v h2).1
                      · exact Finset.disjoint_left.mp hV10_M_dj (h1v_W v h1).1 (h2l_M v h2).1
                      · exact Finset.disjoint_left.mp hV10_M_dj (h1v_W v h1).1 (h3l_M v h2).1
                      · exact Finset.disjoint_left.mp hV10_M_dj (h2v_W v h1).1 (h1l_M v h2).1
                      · exact Finset.disjoint_left.mp hV10_M_dj (h2v_W v h1).1 (h2l_M v h2).1
                      · exact Finset.disjoint_left.mp hV10_M_dj (h2v_W v h1).1 (h3l_M v h2).1
                      · exact Finset.disjoint_left.mp hdj_12 (h1l_M v h1).2 (h2l_M v h2).2
                      · exact (h3l_M v h2).2.1 (h1l_M v h1).2
                      · exact (h3l_M v h2).2.2 (h2l_M v h1).2
                    -- Sum of all 6 unmatched counts ≤ (Ps 4 \ mVerts M).card!
                    set T_unm := Ps 4 \ mVerts M
                    have hsum6_le_T : qu + q1v + q2v + q1l + q2l + q3l_real ≤ T_unm.card := by
                      set U6 := unmU ∪ unm1v ∪ unm2v ∪ unm1l ∪ unm2l ∪ unm3l
                      have hsub : U6 ⊆ T_unm := fun v hv => by
                        simp only [U6, Finset.mem_union] at hv
                        have hv_nM : v ∉ mVerts M := by
                          rcases hv with ((((h | h) | h) | h) | h) | h <;> exact (Finset.mem_sdiff.mp h).2
                        have hv_Vc : v ∈ Vc := by
                          rcases hv with ((((h | h) | h) | h) | h) | h <;> exact (Finset.mem_inter.mp (Finset.mem_sdiff.mp h).1).2
                        dsimp only [T_unm]; rw [hPs4]
                        refine Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨?_, hv_Vc⟩, hv_nM⟩
                        rcases hv with ((((h | h) | h) | h) | h) | h
                        · have hu' := (Finset.mem_inter.mp (Finset.mem_sdiff.mp h).1).1
                          dsimp only [U1] at hu'; split_ifs at hu'; rw [Finset.mem_singleton.mp hu']; exact Finset.mem_insert_self _ _
                          exact (Finset.notMem_empty _ hu').elim
                        · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp h).1).1).1)
                        · have h2 := (Finset.mem_inter.mp (Finset.mem_sdiff.mp h).1).1
                          dsimp only [S2vUse] at h2; split_ifs at h2
                          exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_filter.mp h2).1)
                          exact (Finset.notMem_empty _ h2).elim
                        · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_inter.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp h).1).1).1)
                        · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_inter.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp h).1).1).1)
                        · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_sdiff.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp h).1).1).1)
                      have hc6 : U6.card = qu + q1v + q2v + q1l + q2l + q3l_real := by
                        dsimp only [U6]
                        rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hdj_unm.2.2.2.2.1, hdj_unm.2.2.2.2.2.2.2.2.1⟩, hdj_unm.2.2.2.2.2.2.2.2.2.2.2.1⟩, hdj_unm.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩, hdj_unm.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩),
                          Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hdj_unm.2.2.2.1, hdj_unm.2.2.2.2.2.2.2.1⟩, hdj_unm.2.2.2.2.2.2.2.2.2.2.1⟩, hdj_unm.2.2.2.2.2.2.2.2.2.2.2.2.1⟩),
                          Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hdj_unm.2.2.1, hdj_unm.2.2.2.2.2.2.1⟩, hdj_unm.2.2.2.2.2.2.2.2.2.1⟩),
                          Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdj_unm.2.1, hdj_unm.2.2.2.2.2.1⟩),
                          Finset.card_union_of_disjoint hdj_unm.1]
                      exact hc6 ▸ Finset.card_le_card hsub
                    -- Step A3: Prove `T_unm.card ≤ totUb`!
                    have hEc_nb0 : nb = 0 → Ec = L2 L := fun hnb0 => by
                      have hbi : Finset.univ.biUnion N = ∅ := by
                        ext e; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_exists]
                        intro x he
                        set j := ord.symm x
                        have hxj : ord j = x := Equiv.apply_symm_apply ord x
                        rw [← hxj] at he
                        by_cases hjlt : j.1 < c
                        · have h12 : (supp L c3 (ord j)).card = 12 := by
                            by_contra hne12
                            have : 0 < nb := Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjlt, hne12⟩⟩
                            omega
                          have hsupW : supp L c3 (ord j) = Wset L :=
                            Finset.eq_of_subset_of_card_le (supp_subset_W L c3 _) (by omega)
                          obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (hE2_L2 e (hC.1 _ he))
                          obtain ⟨u', _, hu's⟩ := exists_unique_not_mem_W L hW12
                          have ha := Finset.mem_singleton.mp (hu's ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
                            hsupW ▸ fun h => Finset.disjoint_left.mp (hC.2.2.1 _ _ he) (Finset.mem_insert_self _ _) h⟩)
                          have hb := Finset.mem_singleton.mp (hu's ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
                            hsupW ▸ fun h => Finset.disjoint_left.mp (hC.2.2.1 _ _ he) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) h⟩)
                          exact hab (ha.trans hb.symm)
                        · rw [hzero j (by omega)] at he; exact Finset.notMem_empty _ he
                      dsimp only [Ec, remEdges]; rw [hbi, Finset.sdiff_empty]
                    set uForces := aggUForces cu duC s1u duS1
                    set totUb := aggTotUb nb s n c no5B uForces dLo
                    have hT_le_totUb : T_unm.card ≤ totUb := by
                      have hT_le_V : T_unm.card ≤ (Vc \ mVerts M).card :=
                        Finset.card_le_card (Finset.sdiff_subset_sdiff (hPsub 4) (Finset.Subset.refl _))
                      have hM_ge1_of_uF : uForces = true → 1 ≤ M.card := fun huF => by
                        have hdu1 : 1 ≤ gDeg Ec Vc u := by
                          dsimp only [uForces, aggUForces] at huF
                          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at huF
                          rcases huF with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
                        obtain ⟨w, hw⟩ := Finset.card_pos.mp (by dsimp only [gDeg] at hdu1; omega : 0 < (Vc.filter fun w => ({u, w} : Finset (Fin 13)) ∈ Ec).card)
                        obtain ⟨hwVc, huw⟩ := Finset.mem_filter.mp hw
                        have hM1 : IsMatchOn Ec Vc {{u, w}} := ⟨Finset.singleton_subset_iff.mpr huw,
                          fun e he z hz => by
                            rw [Finset.mem_singleton.mp he] at hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                            rcases hz with rfl | rfl; exact huVc; exact hwVc,
                          fun e₁ h1 e₂ h2 hne => (hne ((Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm)).elim⟩
                        have := lex_max_card hMmax hM1; simpa using this
                      have hV_le_n2 : uForces = true → (Vc \ mVerts M).card ≤ n - 2 := fun huF => by
                        have h1 := hM_ge1_of_uF huF; have h2 := card_mVerts hE2_c hM
                        have h3 := Finset.card_sdiff_add_card_eq_card (mVerts_subset hM); omega
                      have hV_le_n : (Vc \ mVerts M).card ≤ n := by
                        have := Finset.card_le_card (Finset.sdiff_subset (s := Vc) (t := mVerts M)); omega
                      -- Helper for nb = 1 (N_prev is a single matching!)
                      have hEc_nb1 : nb ≤ 1 → ∀ e₁ ∈ Finset.univ.biUnion N, ∀ e₂ ∈ Finset.univ.biUnion N, e₁ ≠ e₂ → Disjoint e₁ e₂ := fun hnb1 e₁ h1 e₂ h2 hne => by
                        obtain ⟨x₁, _, h1x⟩ := Finset.mem_biUnion.mp h1
                        obtain ⟨x₂, _, h2x⟩ := Finset.mem_biUnion.mp h2
                        have hEqx : x₁ = x₂ := by
                          set j₁ := ord.symm x₁; set j₂ := ord.symm x₂
                          have h1_in : j₁ ∈ Finset.univ.filter fun j : Fin 6 => j.1 < c ∧ (supp L c3 (ord j)).card ≠ 12 := by
                            have hj1 : j₁.1 < c := by by_contra hge; rw [← Equiv.apply_symm_apply ord x₁, hzero j₁ (by omega)] at h1x; exact Finset.notMem_empty _ h1x
                            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj1, fun h12 => ?_⟩
                            have hsupW : supp L c3 (ord j₁) = Wset L := Finset.eq_of_subset_of_card_le (supp_subset_W L c3 _) (by omega)
                            obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (hE2_L2 e₁ (hC.1 _ h1x))
                            obtain ⟨u', _, hu's⟩ := exists_unique_not_mem_W L hW12
                            have h1' : {a, b} ∈ N (ord j₁) := by rwa [Equiv.apply_symm_apply]
                            have ha := Finset.mem_singleton.mp (hu's ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
                              hsupW ▸ fun h => Finset.disjoint_left.mp (hC.2.2.1 _ _ h1') (Finset.mem_insert_self _ _) h⟩)
                            have hb := Finset.mem_singleton.mp (hu's ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
                              hsupW ▸ fun h => Finset.disjoint_left.mp (hC.2.2.1 _ _ h1') (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) h⟩)
                            exact hab (ha.trans hb.symm)
                          have h2_in : j₂ ∈ Finset.univ.filter fun j : Fin 6 => j.1 < c ∧ (supp L c3 (ord j)).card ≠ 12 := by
                            have hj2 : j₂.1 < c := by by_contra hge; rw [← Equiv.apply_symm_apply ord x₂, hzero j₂ (by omega)] at h2x; exact Finset.notMem_empty _ h2x
                            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj2, fun h12 => ?_⟩
                            have hsupW : supp L c3 (ord j₂) = Wset L := Finset.eq_of_subset_of_card_le (supp_subset_W L c3 _) (by omega)
                            obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (hE2_L2 e₂ (hC.1 _ h2x))
                            obtain ⟨u', _, hu's⟩ := exists_unique_not_mem_W L hW12
                            have h2' : {a, b} ∈ N (ord j₂) := by rwa [Equiv.apply_symm_apply]
                            have ha := Finset.mem_singleton.mp (hu's ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
                              hsupW ▸ fun h => Finset.disjoint_left.mp (hC.2.2.1 _ _ h2') (Finset.mem_insert_self _ _) h⟩)
                            have hb := Finset.mem_singleton.mp (hu's ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
                              hsupW ▸ fun h => Finset.disjoint_left.mp (hC.2.2.1 _ _ h2') (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) h⟩)
                            exact hab (ha.trans hb.symm)
                          have hj12 : j₁ = j₂ := by
                            by_contra hne_j
                            have hsub : ({j₁, j₂} : Finset (Fin 6)) ⊆ Finset.univ.filter fun j : Fin 6 => j.1 < c ∧ (supp L c3 (ord j)).card ≠ 12 := fun z hz => by
                              simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl; exact h1_in; exact h2_in
                            have := Finset.card_le_card hsub; rw [Finset.card_pair hne_j] at this; dsimp only [nb, nbOf] at hnb1; omega
                          exact ord.symm.injective hj12
                        exact hC.2.1 x₁ e₁ h1x e₂ (hEqx ▸ h2x) hne
                      -- Helper for s = 6 & nb ≤ 1: uses s6_match_bound + lex_matroid_max!
                      have hs6_ub : nb ≤ 1 → s = 6 → T_unm.card ≤ 1 := fun hnb1 hs6 => by
                        have hno5V := no5_in_Vc_of_s67 L hsize hlin hcov h55 hle5 hW12 hno5 c3 hc3 hmax (ord cF) (Or.inl hs6)
                        have hNsub : Finset.univ.biUnion N ⊆ L2 L := Finset.biUnion_subset.mpr fun x _ => hC.1 x
                        obtain ⟨M', hM', hM'1⟩ := s6_match_bound L hsize hlin hcov hle5 hu_notW (supp_subset_W L c3 _) hs6 hNsub (hEc_nb1 hnb1) hno5V
                        -- Note Ps 4 ⊆ T_s6 := Vc.filter (fun v => 8 ≤ degR L N v) because nb ≤ 1 => degR(u) ≥ 11 ≥ 8, degR(V10) ≥ 9 ≥ 8, degR(Mrem) ≥ 8!
                        have hP4_sub_T : Ps 4 ⊆ Vc.filter fun v => 8 ≤ (Ec.filter fun e => v ∈ e).card := fun v hv => by
                          rw [hPs4] at hv
                          obtain ⟨hv1, hvVc⟩ := Finset.mem_inter.mp hv
                          refine Finset.mem_filter.mpr ⟨hvVc, ?_⟩
                          rcases Finset.mem_insert.mp hv1 with hvu | h2
                          · rw [hvu]; change 8 ≤ degR L N u; omega
                          · rcases Finset.mem_union.mp h2 with hv10 | hvM
                            · change 8 ≤ degR L N v
                              have h1 := degR_add_hits L c3 N hC v
                              have hd10 : deg2 L v = 10 := (Finset.mem_filter.mp hv10).2
                              have hh1 : hitsN N v ≤ nb := by
                                rw [hhits_eq_before N c hzero v]
                                have := hhits_add_miss N hC c v
                                have hav : availBefore c v ≤ nb := Finset.card_le_card fun j hj =>
                                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.1, (Finset.mem_filter.mp hj).2.2.1⟩
                                omega
                              omega
                            · exact (Finset.mem_filter.mp hvM).2
                        have hmat := lex_matroid_max hE2_c hMono hPsub hM hMmax 4 hM'
                        have hsp1 := Finset.card_sdiff_add_card_inter (Ps 4) (mVerts M)
                        have hsp2 := Finset.card_sdiff_add_card_inter (Ps 4) (mVerts M')
                        rw [Finset.inter_comm] at hsp1 hsp2
                        have hsub_sdiff : Ps 4 \ mVerts M' ⊆ (Vc.filter fun v => 8 ≤ (Ec.filter fun e => v ∈ e).card) \ mVerts M' :=
                          Finset.sdiff_subset_sdiff hP4_sub_T (Finset.Subset.refl _)
                        have hle_sdiff := Finset.card_le_card hsub_sdiff
                        dsimp only [Vc, Ec, remEdges] at hle_sdiff
                        dsimp only [T_unm]; omega
                      -- Helper for every v ∈ Ps 4 when nb = 0 or c ≤ 2: dLo ≤ gDeg Ec Vc v!
                      have hP4_deg_dLo : c ≤ 2 → ∀ v ∈ Ps 4, dLo ≤ gDeg Ec Vc v := fun hc2 v hv => by
                        rw [hPs4] at hv
                        obtain ⟨hv1, hvVc⟩ := Finset.mem_inter.mp hv
                        rcases Finset.mem_insert.mp hv1 with rfl | h2
                        · have hnb2 : nb ≤ 2 := by
                            have : nb ≤ c := by
                              dsimp only [nb, nbOf]
                              refine (Finset.card_le_card (s := Finset.univ.filter fun j : Fin 6 => j.1 < c ∧ (supp L c3 (ord j)).card ≠ 12)
                                (t := Finset.univ.filter fun j : Fin 6 => j.1 < c) fun j hj =>
                                Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.1⟩).trans ?_
                              have hbij : (Finset.univ.filter fun j : Fin 6 => j.1 < c).card = (Finset.range c).card :=
                                Finset.card_bij (fun j _ => j.1) (fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
                                  (fun _ _ _ _ h => Fin.ext h) (fun a ha => ⟨⟨a, by have := Finset.mem_range.mp ha; omega⟩,
                                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ha⟩, rfl⟩)
                              rw [hbij, Finset.card_range]
                            omega
                          dsimp only [dLo, duC] at hdu_ge ⊢; omega
                        · rcases Finset.mem_union.mp h2 with hv10 | hvM
                          · have h1 := degR_add_hits L c3 N hC v
                            have hd10 : deg2 L v = 10 := (Finset.mem_filter.mp hv10).2
                            have hh2 : hitsN N v ≤ 2 := by
                              rw [hhits_eq_before N c hzero v]
                              have hsub : hitsBefore N c v ≤ (Finset.univ.filter fun j : Fin 6 => j.1 < c).card :=
                                Finset.card_le_card fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.1⟩
                              have hbij : (Finset.univ.filter fun j : Fin 6 => j.1 < c).card = c :=
                                (Finset.card_bij (fun j _ => j.1) (fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
                                  (fun _ _ _ _ h => Fin.ext h) (fun a ha => ⟨⟨a, by have := Finset.mem_range.mp ha; omega⟩,
                                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ha⟩, rfl⟩)).trans (Finset.card_range c)
                              omega
                            have := hgDeg_c v; dsimp only [dLo]; omega
                          · exact hdM_ge v hvM
                      -- Now prove T_unm.card ≤ aggTotUb!
                      dsimp only [totUb, aggTotUb]
                      by_cases hnb0 : nb = 0
                      · simp only [hnb0, beq_self_eq_true, ite_true]
                        have hEc0 : Ec = L2 L := hEc_nb0 hnb0
                        have hM_ge1 : 1 ≤ M.card := by
                          obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem huVc, hVc_card]; have := hs_le12 cF; omega : 0 < (Vc.erase u).card)
                          have huw : ({u, w} : Finset (Fin 13)) ∈ Ec := hEc0 ▸ edge_of_not_mem_W L hsize hcov hu_notW (Finset.mem_erase.mp hw).1.symm
                          have hM1 : IsMatchOn Ec Vc {{u, w}} := ⟨Finset.singleton_subset_iff.mpr huw,
                            fun e he z hz => by
                              rw [Finset.mem_singleton.mp he] at hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                              rcases hz with rfl | rfl; exact huVc; exact Finset.mem_of_mem_erase hw,
                            fun e₁ h1 e₂ h2 hne => (hne ((Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm)).elim⟩
                          have := lex_max_card hMmax hM1; simpa using this
                        have hV_le_n2' : (Vc \ mVerts M).card ≤ n - 2 := by
                          have h2 := card_mVerts hE2_c hM; have h3 := Finset.card_sdiff_add_card_eq_card (mVerts_subset hM); omega
                        by_cases hs11 : s = 11
                        · rw [if_pos (by simp [hs11])]; omega
                        · rw [if_neg (by simp [hs11])]
                          by_cases hs1043 : s = 10 ∨ s = 4 ∨ s = 3
                          · rw [if_pos (by rcases hs1043 with h | h | h <;> simp [h])]
                            rcases hs1043 with hs10 | hs4 | hs3
                            · omega
                            · by_contra hgt; push Not at hgt
                              obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hgt
                              have hdx : 4 ≤ gDeg Ec Vc x := by
                                have := hP4_deg_dLo (by
                                  -- Wait: if nb = 0, then all j < c have s_j = 12, so c ≤ 1 ≤ 2!
                                  by_contra hc2; have hc1 : (0 : Fin 6).1 < c := by omega
                                  have h012 : (supp L c3 (ord 0)).card = 12 := by
                                    by_contra hne12
                                    have : 0 < nb := Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc1, hne12⟩⟩
                                    omega
                                  have h112 : (supp L c3 (ord 1)).card = 12 := by
                                    by_contra hne12
                                    have : 0 < nb := Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hne12⟩⟩
                                    omega
                                  have hct : ∑ c : Fin 6, colorCost L c3 c ≤ 23 := sum_colorCost_le_23 L hsize hlin hcov h55 c3
                                  have hne01 : ord 0 ≠ ord 1 := fun h => by have := ord.injective h; simp at this
                                  have hper : ∀ z : Fin 6, (if z = ord 0 ∨ z = ord 1 then 8 else 2) ≤ colorCost L c3 z := fun z => by
                                    have h1 : minCost6 (supp L c3 z).card ≤ colorCost L c3 z := (color_table_bounds L hle5 hW12 hno5 c3 hc3 z).1
                                    split_ifs with hz12
                                    · rcases hz12 with rfl | rfl; rw [h012] at h1; simpa [minCost6] using h1; rw [h112] at h1; simpa [minCost6] using h1
                                    · have hbd : 3 ≤ (supp L c3 z).card ∧ (supp L c3 z).card ≤ 12 := supp_card_bounds L hW12 hno5 c3 hc3 z
                                      have : 2 ≤ minCost6 (supp L c3 z).card := by have := hbd.1; have := hbd.2; interval_cases (supp L c3 z).card <;> simp [minCost6]
                                      omega
                                  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 6))) fun z _ => hper z
                                  have hsp1 := Finset.add_sum_erase (Finset.univ : Finset (Fin 6)) (fun z => if z = ord 0 ∨ z = ord 1 then 8 else 2) (Finset.mem_univ (ord 0))
                                  have hsp2 := Finset.add_sum_erase (Finset.univ.erase (ord 0)) (fun z => if z = ord 0 ∨ z = ord 1 then 8 else 2) (Finset.mem_erase.mpr ⟨hne01.symm, Finset.mem_univ (ord 1)⟩)
                                  have hrest : ∑ z ∈ (Finset.univ.erase (ord 0)).erase (ord 1), (if z = ord 0 ∨ z = ord 1 then 8 else 2) = 8 := by
                                    rw [Finset.sum_congr rfl fun z hz => if_neg (by intro h; rcases h with rfl | rfl; exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hz)).1 rfl; exact (Finset.mem_erase.mp hz).1 rfl),
                                      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne01.symm, Finset.mem_univ _⟩),
                                      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; rfl
                                  rw [if_pos (Or.inl rfl)] at hsp1; rw [if_pos (Or.inr rfl)] at hsp2; omega) x (Finset.mem_sdiff.mp hx).1
                                dsimp only [dLo] at this; omega
                              have hdy : 4 ≤ gDeg Ec Vc y := by
                                have := hP4_deg_dLo (by
                                  by_contra hc2
                                  have h012 : (supp L c3 (ord 0)).card = 12 := by
                                    by_contra hne12
                                    have : 0 < nb := Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hne12⟩⟩
                                    omega
                                  have h112 : (supp L c3 (ord 1)).card = 12 := by
                                    by_contra hne12
                                    have : 0 < nb := Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hne12⟩⟩
                                    omega
                                  have hct : ∑ c : Fin 6, colorCost L c3 c ≤ 23 := sum_colorCost_le_23 L hsize hlin hcov h55 c3
                                  have hne01 : ord 0 ≠ ord 1 := fun h => by have := ord.injective h; simp at this
                                  have hper : ∀ z : Fin 6, (if z = ord 0 ∨ z = ord 1 then 8 else 2) ≤ colorCost L c3 z := fun z => by
                                    have h1 : minCost6 (supp L c3 z).card ≤ colorCost L c3 z := (color_table_bounds L hle5 hW12 hno5 c3 hc3 z).1
                                    split_ifs with hz12
                                    · rcases hz12 with rfl | rfl; rw [h012] at h1; simpa [minCost6] using h1; rw [h112] at h1; simpa [minCost6] using h1
                                    · have hbd : 3 ≤ (supp L c3 z).card ∧ (supp L c3 z).card ≤ 12 := supp_card_bounds L hW12 hno5 c3 hc3 z
                                      have : 2 ≤ minCost6 (supp L c3 z).card := by have := hbd.1; have := hbd.2; interval_cases (supp L c3 z).card <;> simp [minCost6]
                                      omega
                                  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 6))) fun z _ => hper z
                                  have hsp1 := Finset.add_sum_erase (Finset.univ : Finset (Fin 6)) (fun z => if z = ord 0 ∨ z = ord 1 then 8 else 2) (Finset.mem_univ (ord 0))
                                  have hsp2 := Finset.add_sum_erase (Finset.univ.erase (ord 0)) (fun z => if z = ord 0 ∨ z = ord 1 then 8 else 2) (Finset.mem_erase.mpr ⟨hne01.symm, Finset.mem_univ (ord 1)⟩)
                                  have hrest : ∑ z ∈ (Finset.univ.erase (ord 0)).erase (ord 1), (if z = ord 0 ∨ z = ord 1 then 8 else 2) = 8 := by
                                    rw [Finset.sum_congr rfl fun z hz => if_neg (by intro h; rcases h with rfl | rfl; exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hz)).1 rfl; exact (Finset.mem_erase.mp hz).1 rfl),
                                      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne01.symm, Finset.mem_univ _⟩),
                                      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; rfl
                                  rw [if_pos (Or.inl rfl)] at hsp1; rw [if_pos (Or.inr rfl)] at hsp2; omega) y (Finset.mem_sdiff.mp hy).1
                                dsimp only [dLo] at this; omega
                              have hp := lex_pair_deg_le hE2_c hM hMmax
                                (Finset.mem_sdiff.mpr ⟨hPsub 4 (Finset.mem_sdiff.mp hx).1, (Finset.mem_sdiff.mp hx).2⟩)
                                (Finset.mem_sdiff.mpr ⟨hPsub 4 (Finset.mem_sdiff.mp hy).1, (Finset.mem_sdiff.mp hy).2⟩) hxy
                              omega
                            · by_contra hgt; push Not at hgt
                              obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hgt
                              have hdx : 5 ≤ gDeg Ec Vc x := by
                                have hxM := (Finset.mem_sdiff.mp hx).1
                                rw [hPs4] at hxM
                                have hdeg8 : 8 ≤ degR L N x := by
                                  obtain ⟨hx1, _⟩ := Finset.mem_inter.mp hxM
                                  rcases Finset.mem_insert.mp hx1 with rfl | h2
                                  · omega
                                  · rcases Finset.mem_union.mp h2 with hv10 | hvM
                                    · have := degR_add_hits L c3 N hC x; have hd10 : deg2 L x = 10 := (Finset.mem_filter.mp hv10).2
                                      have hh0 : hitsN N x = 0 := by rw [hhits_eq_before N c hzero x]; have := hhits_add_miss N hC c x; have : availBefore c x ≤ nb := Finset.card_le_card fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.1, (Finset.mem_filter.mp hj).2.2.1⟩; omega
                                      omega
                                    · exact (Finset.mem_filter.mp hvM).2
                                have := hgDeg_c x; omega
                              have hdy : 5 ≤ gDeg Ec Vc y := by
                                have hyM := (Finset.mem_sdiff.mp hy).1
                                rw [hPs4] at hyM
                                have hdeg8 : 8 ≤ degR L N y := by
                                  obtain ⟨hy1, _⟩ := Finset.mem_inter.mp hyM
                                  rcases Finset.mem_insert.mp hy1 with rfl | h2
                                  · omega
                                  · rcases Finset.mem_union.mp h2 with hv10 | hvM
                                    · have := degR_add_hits L c3 N hC y; have hd10 : deg2 L y = 10 := (Finset.mem_filter.mp hv10).2
                                      have hh0 : hitsN N y = 0 := by rw [hhits_eq_before N c hzero y]; have := hhits_add_miss N hC c y; have : availBefore c y ≤ nb := Finset.card_le_card fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.1, (Finset.mem_filter.mp hj).2.2.1⟩; omega
                                      omega
                                    · exact (Finset.mem_filter.mp hvM).2
                                have := hgDeg_c y; omega
                              have hp := lex_pair_deg_le hE2_c hM hMmax
                                (Finset.mem_sdiff.mpr ⟨hPsub 4 (Finset.mem_sdiff.mp hx).1, (Finset.mem_sdiff.mp hx).2⟩)
                                (Finset.mem_sdiff.mpr ⟨hPsub 4 (Finset.mem_sdiff.mp hy).1, (Finset.mem_sdiff.mp hy).2⟩) hxy
                              omega
                          · rw [if_neg (by simp only [Bool.or_eq_true, beq_iff_eq]; rintro ((h | h) | h) <;> exact hs1043 (by omega))]
                            by_cases hs975 : s = 9 ∨ s = 7 ∨ s = 5
                            · rw [if_pos (by rcases hs975 with h | h | h <;> simp [h])]
                              rcases hs975 with hs9 | hs7 | hs5
                              · omega
                              · -- s = 7, nb = 0: use s7_c0_match_bound!
                                have hno5V := no5_in_Vc_of_s67 L hsize hlin hcov h55 hle5 hW12 hno5 c3 hc3 hmax (ord cF) (Or.inr hs7)
                                have hM0 : IsMatchOn (L2 L) Vc M := hEc0 ▸ hM
                                have hmax0 : ∀ M', IsMatchOn (L2 L) Vc M' → lexScore Ps M' ≤ lexScore Ps M := fun M' hM' => hMmax M' (hEc0.symm ▸ hM')
                                have hbd7 := s7_c0_match_bound L hsize hlin hcov hle5 hu_notW (supp_subset_W L c3 _) hs7 hno5V hM0 hmax0
                                have hsub7 : Ps 4 ⊆ Vc.filter fun v => 8 ≤ deg2 L v := fun v hv => by
                                  rw [hPs4] at hv
                                  obtain ⟨hv1, hvVc⟩ := Finset.mem_inter.mp hv
                                  refine Finset.mem_filter.mpr ⟨hvVc, ?_⟩
                                  rcases Finset.mem_insert.mp hv1 with rfl | h2
                                  · have := deg2_not_mem_W L hsize hlin hcov hu_notW; omega
                                  · rcases Finset.mem_union.mp h2 with hv10 | hvM
                                    · have := (Finset.mem_filter.mp hv10).2; omega
                                    · have := (Finset.mem_filter.mp hvM).2; have := degR_add_hits L c3 N hC v; omega
                                exact (Finset.card_le_card (Finset.sdiff_subset_sdiff hsub7 (Finset.Subset.refl _))).trans hbd7
                              · -- s = 5, nb = 0: dLo = 3, n = 8 => pair_deg_le gives ≤ 2!
                                by_contra hgt; push Not at hgt
                                obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < T_unm.card)
                                have hdeg3 : ∀ v ∈ T_unm, 3 ≤ gDeg Ec Vc v := fun v hv => by
                                  have hdeg8 : 8 ≤ degR L N v := by
                                    have hvM := (Finset.mem_sdiff.mp hv).1
                                    rw [hPs4] at hvM
                                    obtain ⟨hv1, _⟩ := Finset.mem_inter.mp hvM
                                    rcases Finset.mem_insert.mp hv1 with rfl | h2
                                    · omega
                                    · rcases Finset.mem_union.mp h2 with hv10 | hvM
                                      · have := degR_add_hits L c3 N hC v; have hd10 : deg2 L v = 10 := (Finset.mem_filter.mp hv10).2
                                        have hh0 : hitsN N v = 0 := by rw [hhits_eq_before N c hzero v]; have := hhits_add_miss N hC c v; have : availBefore c v ≤ nb := Finset.card_le_card fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.1, (Finset.mem_filter.mp hj).2.2.1⟩; omega
                                        omega
                                      · exact (Finset.mem_filter.mp hvM).2
                                  have := hgDeg_c v; omega
                                have hp := lex_pair_deg_le hE2_c hM hMmax
                                  (Finset.mem_sdiff.mpr ⟨hPsub 4 (Finset.mem_sdiff.mp hx).1, (Finset.mem_sdiff.mp hx).2⟩)
                                  (Finset.mem_sdiff.mpr ⟨hPsub 4 (Finset.mem_sdiff.mp hy).1, (Finset.mem_sdiff.mp hy).2⟩) hxy
                                have := hdeg3 x hx; have := hdeg3 y hy; omega
                            · rw [if_neg (by simp only [Bool.or_eq_true, beq_iff_eq]; rintro ((h | h) | h) <;> exact hs975 (by omega))]
                              by_cases hs6 : s = 6
                              · split_ifs with hcond
                                · exact hs6_ub (by omega) hs6
                                · exact (hs6_ub (by omega) hs6).trans (by omega)
                              · rw [if_neg (by simp [hs6])]
                                -- Only remaining s ∈ {8}: n = 5, n - 2 = 3!
                                have : s = 8 := by have := hs_ge3 cF; have := hs_le12 cF; omega
                                omega
                      · rw [if_neg (by simp [hnb0])]
                        by_cases hs61 : nb = 1 ∧ s = 6 ∧ no5B = true
                        · rw [if_pos (by simp [hs61])]; exact hs6_ub (by omega) hs61.2.1
                        · rw [if_neg (by intro h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact hs61 ⟨h.1.1, h.1.2, h.2⟩)]
                          by_cases hc2 : c ≤ 2 ∧ dLo ≥ 1
                          · rw [if_pos (by simp [hc2])]
                            have hle_n2 : T_unm.card ≤ n - 2 := by
                              have hM1 : 1 ≤ M.card := by
                                -- If uForces, hM_ge1_of_uF; else if c ≤ 2 and dLo ≥ 1, s ≤ 7 so duC = 12 - nb - s ≥ 3 ≥ 1!
                                have hdu1 : 1 ≤ gDeg Ec Vc u := by
                                  have hnb2 : nb ≤ 2 := by
                                    have hsub : nb ≤ (Finset.univ.filter fun j : Fin 6 => j.1 < c).card :=
                                      Finset.card_le_card fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.1⟩
                                    have hbij : (Finset.univ.filter fun j : Fin 6 => j.1 < c).card = c :=
                                      (Finset.card_bij (fun j _ => j.1) (fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
                                        (fun _ _ _ _ h => Fin.ext h) (fun a ha => ⟨⟨a, by have := Finset.mem_range.mp ha; omega⟩,
                                          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ha⟩, rfl⟩)).trans (Finset.card_range c)
                                    omega
                                  dsimp only [dLo, duC] at hc2 hdu_ge; omega
                                obtain ⟨w, hw⟩ := Finset.card_pos.mp (by dsimp only [gDeg] at hdu1; omega : 0 < (Vc.filter fun w => ({u, w} : Finset (Fin 13)) ∈ Ec).card)
                                obtain ⟨hwVc, huw⟩ := Finset.mem_filter.mp hw
                                have hM1' : IsMatchOn Ec Vc {{u, w}} := ⟨Finset.singleton_subset_iff.mpr huw,
                                  fun e he z hz => by
                                    rw [Finset.mem_singleton.mp he] at hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                                    rcases hz with rfl | rfl; exact huVc; exact hwVc,
                                  fun e₁ h1 e₂ h2 hne => (hne ((Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm)).elim⟩
                                have := lex_max_card hMmax hM1'; simpa using this
                              have h2 := card_mVerts hE2_c hM; have h3 := Finset.card_sdiff_add_card_eq_card (mVerts_subset hM); omega
                            refine le_min hle_n2 ?_
                            by_cases h1 : T_unm.card ≤ 1
                            · split_ifs <;> omega
                            · push Not at h1
                              obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h1
                              have hdx := hP4_deg_dLo hc2.1 x (Finset.mem_sdiff.mp hx).1
                              have hdy := hP4_deg_dLo hc2.1 y (Finset.mem_sdiff.mp hy).1
                              have hp := lex_pair_deg_le hE2_c hM hMmax
                                (Finset.mem_sdiff.mpr ⟨hPsub 4 (Finset.mem_sdiff.mp hx).1, (Finset.mem_sdiff.mp hx).2⟩)
                                (Finset.mem_sdiff.mpr ⟨hPsub 4 (Finset.mem_sdiff.mp hy).1, (Finset.mem_sdiff.mp hy).2⟩) hxy
                              split_ifs <;> omega
                          · rw [if_neg (by simp [hc2])]
                            split_ifs with huF
                            · exact hT_le_V.trans (hV_le_n2 huF)
                            · exact hT_le_V.trans hV_le_n
                    -- Step A4: Verify EVERY guard of aggStepOne for (qu, q1v, q2v, q1l, q2l)!
                    have hqu_le : qu ≤ s1u := by
                      have h1 : qu ≤ U1.card := Finset.card_le_card (Finset.sdiff_subset.trans Finset.inter_subset_left)
                      dsimp only [U1] at h1; split_ifs at h1 <;> simp at h1 <;> omega
                    have hqu_nb0 : nb = 0 → qu = 0 := fun hnb0 => by
                      -- When nb = 0, if s1u = 1 then uNeed6 = false => s0 = 12, so c = 0 had s = 12 (handled in Branch 1),
                      -- and at c ≥ 1 with nb = 0, u already got 1 miss at c = 0 so cu = 1, s1u = 0!
                      by_contra hpos
                      have hs1u1 : s1u = 1 := by
                        have : s1u ≤ 1 := by
                          by_cases h : uNeed6 = true
                          · have := (hu_tr.1 h).2.2; omega
                          · have := hu_tr.2 (Bool.eq_false_iff.mpr h); omega
                        omega
                      have huNf : uNeed6 = false := by
                        by_contra hne; have ht : uNeed6 = true := Bool.eq_true_of_not_eq_false hne
                        have := (hu_tr.1 ht).2.2; omega
                      have hs012 : (supp L c3 (ord 0)).card = 12 := by
                        have := hs_le12 0; dsimp only [uNeed6] at huNf; rw [decide_eq_false_iff_not] at huNf; omega
                      have hc0 : c = 0 := by
                        by_contra hne0
                        have h0_in : (0 : Fin 6) ∈ Finset.univ.filter fun j : Fin 6 => j.1 < c ∧ ¬ ∃ e ∈ N (ord j), u ∈ e := by
                          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, fun ⟨e, he, _⟩ => ?_⟩
                          have hsupW : supp L c3 (ord 0) = Wset L := Finset.eq_of_subset_of_card_le (supp_subset_W L c3 _) (by omega)
                          obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (hE2_L2 e (hC.1 _ he))
                          obtain ⟨u', _, hu's⟩ := exists_unique_not_mem_W L hW12
                          have ha := Finset.mem_singleton.mp (hu's ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
                            hsupW ▸ fun h => Finset.disjoint_left.mp (hC.2.2.1 _ _ he) (Finset.mem_insert_self _ _) h⟩)
                          have hb := Finset.mem_singleton.mp (hu's ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
                            hsupW ▸ fun h => Finset.disjoint_left.mp (hC.2.2.1 _ _ he) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) h⟩)
                          exact hab (ha.trans hb.symm)
                        have hmu1 : 1 ≤ (Finset.univ.filter fun j : Fin 6 => j.1 < c ∧ ¬ ∃ e ∈ N (ord j), u ∈ e).card :=
                          Finset.card_pos.mpr ⟨0, h0_in⟩
                        have := hu_tr.2 huNf; omega
                      exact hs12 (by subst hc0; exact hs012)
                    have hS1v_eq : S1v.card = s1v := hS1v_c hc6
                    have hq1v_le : q1v ≤ Nat.min s1v (totUb - qu) := by
                      have h1 : q1v ≤ s1v := (Finset.card_le_card (Finset.sdiff_subset.trans Finset.inter_subset_left)).trans (by omega)
                      change T_unm.card ≤ totUb at hT_le_totUb
                      exact Nat.le_min.mpr ⟨h1, by omega⟩
                    -- Helper: exact `pairOk` check from pairwise disjoint unmatched subsets with degree lower bounds!
                    have hpair_unm : ∀ (A B : Finset (Fin 13)) (ds : List ℕ) (q : ℕ),
                        A ⊆ Vc \ mVerts M → ds.length ≤ q →
                        (∀ i j : Fin ds.length, i ≠ j → ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ ds[i] ≤ gDeg Ec Vc a ∧ ds[j] ≤ gDeg Ec Vc b) →
                        q ≤ (Vc \ mVerts M).card → pairOk n q ds = true := fun A _ ds q hA _ hex hqle => by
                      refine pairOk_of_le n q ds fun i j hij => ?_
                      obtain ⟨a, ha, b, hb, hab, hda, hdb⟩ := hex i j hij
                      have hp := lex_pair_deg_le hE2_c hM hMmax (hA ha) (hA hb) hab
                      omega
                    -- Even simpler: for any disjoint family `Fs : List (Finset (Fin 13) × ℕ)` of subsets of `Vc \ mVerts M`
                    -- where every `v ∈ F` has `d ≤ gDeg Ec Vc v`, `pairOk n q (Fs.flatMap fun (F, d) => repNat d F.card) = true`!
                    have hpair_blocks : ∀ (blocks : List (Finset (Fin 13) × ℕ)) (q : ℕ),
                        blocks.Pairwise (fun p₁ p₂ => Disjoint p₁.1 p₂.1) →
                        (∀ p ∈ blocks, p.1 ⊆ Vc \ mVerts M ∧ ∀ v ∈ p.1, p.2 ≤ gDeg Ec Vc v) →
                        (blocks.map fun p => p.1.card).sum ≤ q →
                        q ≤ (Vc \ mVerts M).card →
                        pairOk n q (blocks.flatMap fun p => repNat p.2 p.1.card) = true := by
                      intro blocks q hpw hok_b _ hqle
                      -- Build an explicit injection from Fin (ds.length) into Vc \ mVerts M matching each entry's degree bound!
                      have hbuild : ∀ (bs : List (Finset (Fin 13) × ℕ)),
                          bs.Pairwise (fun p₁ p₂ => Disjoint p₁.1 p₂.1) →
                          (∀ p ∈ bs, p.1 ⊆ Vc \ mVerts M ∧ ∀ v ∈ p.1, p.2 ≤ gDeg Ec Vc v) →
                          ∃ f : Fin (bs.flatMap fun p => repNat p.2 p.1.card).length → Fin 13,
                            Function.Injective f ∧
                            ∀ i, f i ∈ Vc \ mVerts M ∧ (bs.flatMap fun p => repNat p.2 p.1.card)[i] ≤ gDeg Ec Vc (f i) ∧
                              ∃ p ∈ bs, f i ∈ p.1 := by
                        intro bs
                        induction bs with
                        | nil => intro _ _; exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
                        | cons p rest ih =>
                            intro hpw_c hok_c
                            obtain ⟨hpdj, hpw_r⟩ := List.pairwise_cons.mp hpw_c
                            obtain ⟨f_r, hf_inj, hf_ok⟩ := ih hpw_r fun p' hp' => hok_c p' (List.mem_cons_of_mem _ hp')
                            have hp_ok := hok_c p (List.mem_cons_self ..)
                            -- Bijection Fin p.1.card ≃ p.1!
                            let e_p : Fin p.1.card ≃ p.1 := p.1.equivFin.symm
                            let l1 := repNat p.2 p.1.card
                            let l2 := rest.flatMap fun p' => repNat p'.2 p'.1.card
                            have hl1 : l1.length = p.1.card := length_repNat p.2 p.1.card
                            have hl2 : l2.length = (rest.flatMap fun p' => repNat p'.2 p'.1.card).length := rfl
                            have hlen_app : (l1 ++ l2).length = l1.length + l2.length := List.length_append
                            change ∃ f : Fin (l1 ++ l2).length → Fin 13,
                              Function.Injective f ∧
                              ∀ i, f i ∈ Vc \ mVerts M ∧ (l1 ++ l2)[i] ≤ gDeg Ec Vc (f i) ∧
                                ∃ p' ∈ p :: rest, f i ∈ p'.1
                            let f : Fin (l1 ++ l2).length → Fin 13 := fun i =>
                              if h : i.1 < l1.length then (e_p ⟨i.1, hl1 ▸ h⟩).1
                              else f_r ⟨i.1 - l1.length, by have := i.2; omega⟩
                            refine ⟨f, fun i j heq => ?_, fun i => ?_⟩
                            · dsimp only [f] at heq; split_ifs at heq with hi hj hj
                              · have h1 := e_p.injective (Subtype.ext heq); have h2 := congrArg Fin.val h1; exact Fin.ext h2
                              · exfalso
                                obtain ⟨p', hp', hfp'⟩ := (hf_ok ⟨j.1 - l1.length, by have := j.2; omega⟩).2.2
                                exact Finset.disjoint_left.mp (hpdj p' hp') (e_p ⟨i.1, hl1 ▸ hi⟩).2 (heq ▸ hfp')
                              · exfalso
                                obtain ⟨p', hp', hfp'⟩ := (hf_ok ⟨i.1 - l1.length, by have := i.2; omega⟩).2.2
                                exact Finset.disjoint_left.mp (hpdj p' hp') (e_p ⟨j.1, hl1 ▸ hj⟩).2 (heq.symm ▸ hfp')
                              · have := congrArg Fin.val (hf_inj heq); dsimp at this; exact Fin.ext (by omega)
                            · dsimp only [f]; split_ifs with hi
                              · have hm : (l1 ++ l2)[i] = p.2 := by
                                  change (l1 ++ l2)[i.1]'i.2 = p.2
                                  rw [List.getElem_append_left hi]
                                  exact ((mem_repNat p.2 p.1.card _).mp (List.getElem_mem hi)).2
                                rw [hm]
                                exact ⟨hp_ok.1 (e_p ⟨i.1, hl1 ▸ hi⟩).2, hp_ok.2 _ (e_p ⟨i.1, hl1 ▸ hi⟩).2,
                                  p, List.mem_cons_self .., (e_p ⟨i.1, hl1 ▸ hi⟩).2⟩
                              · have hm : (l1 ++ l2)[i] = l2[(⟨i.1 - l1.length, by have := i.2; omega⟩ : Fin l2.length)] := by
                                  change (l1 ++ l2)[i.1]'i.2 = l2[i.1 - l1.length]'(by have := i.2; omega)
                                  exact List.getElem_append_right (by omega)
                                rw [hm]
                                obtain ⟨h1, h2, p', hp', h3⟩ := hf_ok ⟨i.1 - l1.length, by have := i.2; omega⟩
                                exact ⟨h1, h2, p', List.mem_cons_of_mem _ hp', h3⟩
                      obtain ⟨f, hf_inj, hf_ok⟩ := hbuild blocks hpw hok_b
                      refine pairOk_of_le n q _ fun i j hij => ?_
                      have hfi := hf_ok i; have hfj := hf_ok j
                      have hp := lex_pair_deg_le hE2_c hM hMmax hfi.1 hfj.1 (fun h => hij (hf_inj h))
                      omega
                    -- Check P1 (q1H = qu + q1v) prefix bound, k46c5 bound, pairOk!
                    have hP1_unm_eq : Ps 1 \ mVerts M = unmU ∪ unm1v := by
                      ext v; simp only [hPs1, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union, unmU, unm1v]
                      constructor
                      · rintro ⟨⟨(hC_v | hU_v) | h1v_v, hvVc⟩, hvnM⟩
                        · exact (hvnM (hP0_matched (Finset.mem_inter.mpr ⟨hC_v, hvVc⟩))).elim
                        · exact Or.inl ⟨⟨hU_v, hvVc⟩, hvnM⟩
                        · exact Or.inr ⟨⟨h1v_v, hvVc⟩, hvnM⟩
                      · rintro (⟨⟨hU_v, hvVc⟩, hvnM⟩ | ⟨⟨h1v_v, hvVc⟩, hvnM⟩)
                        · exact ⟨⟨Or.inl (Or.inr hU_v), hvVc⟩, hvnM⟩
                        · exact ⟨⟨Or.inr h1v_v, hvVc⟩, hvnM⟩
                    have hP1_unm_card : (Ps 1 \ mVerts M).card = qu + q1v := by
                      rw [hP1_unm_eq, Finset.card_union_of_disjoint hdj_unm.1]
                    have hP1_card_le : (Ps 1).card ≤ ctot + s1u + s1v := by
                      have hsub : Ps 1 ⊆ (if cu > 0 then ({u} : Finset (Fin 13)) else ∅) ∪ Clo ∪ Hv ∪ U1 ∪ S1v := by
                        rw [hPs1]
                        refine Finset.inter_subset_left.trans (Finset.union_subset (Finset.union_subset ?_
                          (Finset.subset_union_right.trans Finset.subset_union_left)) Finset.subset_union_right)
                        exact Finset.union_subset (Finset.union_subset
                          (Finset.subset_union_left.trans (Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)))
                          (Finset.inter_subset_right.trans (Finset.subset_union_right.trans (Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)))))
                          (Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left))
                      have hcu_le : (if cu > 0 then ({u} : Finset (Fin 13)) else ∅).card ≤ cu := by split_ifs <;> simp <;> omega
                      have hs1u_le : U1.card ≤ s1u := by dsimp only [U1]; split_ifs <;> simp <;> omega
                      have h1 := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
                        (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
                          (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
                            (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _)) _))
                      omega
                    have hP1_qu_ok : ¬ (qu ≥ 1 ∧ duS1 + (qu + q1v) > ctot + s1u + s1v) := fun ⟨hq1, hgt⟩ => by
                      obtain ⟨v, hv⟩ := Finset.card_pos.mp hq1
                      have hvu : v = u := by
                        have h := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hv).1).1
                        dsimp only [U1] at h; split_ifs at h; exact Finset.mem_singleton.mp h; exact (Finset.notMem_empty _ h).elim
                      have hpx := lex_prefix_deg_le hE2_c hMono hPsub hM hMmax 1 (hP1_unm_eq.symm ▸ Finset.mem_union_left _ hv)
                      rw [hvu, hP1_unm_card] at hpx; omega
                    have hP1_q1v_ok : ¬ (q1v ≥ 1 ∧ dS1v + (qu + q1v) > ctot + s1u + s1v) := fun ⟨hq1, hgt⟩ => by
                      obtain ⟨v, hv⟩ := Finset.card_pos.mp hq1
                      have hv1v := Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp hv).1).1
                      have hvVc := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hv).1).2
                      have hdv := hdV10_ge v (Finset.mem_inter.mpr ⟨hv1v.1, hvVc⟩)
                      rw [hv1v.2] at hdv
                      have hpx := lex_prefix_deg_le hE2_c hMono hPsub hM hMmax 1 (hP1_unm_eq.symm ▸ Finset.mem_union_right _ hv)
                      rw [hP1_unm_card] at hpx; simp only [Nat.reduceAdd] at hdv; dsimp only [dS1v] at hgt; omega
                    -- k46 check at c = 5, s = 3 for q1v ≥ 2 => s1v ≥ 6!
                    have hk46_c5 : ¬ (c = 5 ∧ s = 3 ∧ q1v ≥ 2 ∧ s1v < 6) := fun ⟨hc5, hs3, hq2, hs1lt⟩ => by
                      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < unm1v.card)
                      have hV10_card : Vc.card = 10 := by omega
                      have hdx4 : 4 ≤ gDeg Ec Vc x := by
                        have hx1 := Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp hx).1).1
                        have h1 := degR_add_hits L c3 N hC x; have hd10 : deg2 L x = 10 := (Finset.mem_filter.mp hx1.1).2
                        rw [hd10, hhits_eq_before N c hzero x] at h1
                        have h2 := hhits_add_miss N hC c x
                        -- Since x ∈ Vc = univ \ supp(ord 5), x's unique color is < 5, so availBefore 5 x ≤ 4!
                        obtain ⟨jv, hjv_in, _⟩ := hV10_uniq x hx1.1
                        have hjv_lt5 : jv.1 < 5 := by
                          have : jv ≠ cF := fun h => (Finset.mem_sdiff.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp hx).1).2).2 (h ▸ hjv_in)
                          have hne : jv.1 ≠ c := fun h => this (Fin.ext (by dsimp [cF]; omega))
                          have := jv.2; omega
                        have hav4 : availBefore c x ≤ 4 := by
                          have hsub : Finset.univ.filter (fun j : Fin 6 => j.1 < c ∧ (supp L c3 (ord j)).card ≠ 12 ∧ x ∉ supp L c3 (ord j)) ⊆
                              (Finset.univ.erase cF).erase jv := fun j hj => by
                            obtain ⟨_, hjlt, _, hns⟩ := Finset.mem_filter.mp hj
                            exact Finset.mem_erase.mpr ⟨fun h => hns (h ▸ hjv_in),
                              Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp [cF] at this; omega, Finset.mem_univ _⟩⟩
                          have hne_jc : jv ≠ cF := fun h => by have := congrArg Fin.val h; dsimp [cF] at this; omega
                          exact (Finset.card_le_card hsub).trans (by
                            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne_jc, Finset.mem_univ _⟩),
                              Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin])
                        have := hgDeg_c x; omega
                      have hdy4 : 4 ≤ gDeg Ec Vc y := by
                        have hy1 := Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp hy).1).1
                        have h1 := degR_add_hits L c3 N hC y; have hd10 : deg2 L y = 10 := (Finset.mem_filter.mp hy1.1).2
                        rw [hd10, hhits_eq_before N c hzero y] at h1
                        have h2 := hhits_add_miss N hC c y
                        obtain ⟨jv, hjv_in, _⟩ := hV10_uniq y hy1.1
                        have hjv_lt5 : jv.1 < 5 := by
                          have : jv ≠ cF := fun h => (Finset.mem_sdiff.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp hy).1).2).2 (h ▸ hjv_in)
                          have hne : jv.1 ≠ c := fun h => this (Fin.ext (by dsimp [cF]; omega))
                          have := jv.2; omega
                        have hav4 : availBefore c y ≤ 4 := by
                          have hsub : Finset.univ.filter (fun j : Fin 6 => j.1 < c ∧ (supp L c3 (ord j)).card ≠ 12 ∧ y ∉ supp L c3 (ord j)) ⊆
                              (Finset.univ.erase cF).erase jv := fun j hj => by
                            obtain ⟨_, hjlt, _, hns⟩ := Finset.mem_filter.mp hj
                            exact Finset.mem_erase.mpr ⟨fun h => hns (h ▸ hjv_in),
                              Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp [cF] at this; omega, Finset.mem_univ _⟩⟩
                          have hne_jc : jv ≠ cF := fun h => by have := congrArg Fin.val h; dsimp [cF] at this; omega
                          exact (Finset.card_le_card hsub).trans (by
                            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne_jc, Finset.mem_univ _⟩),
                              Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin])
                        have := hgDeg_c y; omega
                      -- Every v ∈ Ps 1 with gDeg Ec Vc v ≤ 4 must lie in insert u S1v!
                      have hlow_in : ∀ v ∈ Ps 1, gDeg Ec Vc v ≤ 4 → v = u ∨ v ∈ S1v := fun v hv hd4 => by
                        rw [hPs1] at hv
                        obtain ⟨hv1, hvVc⟩ := Finset.mem_inter.mp hv
                        simp only [Call, U1, Finset.mem_union, Finset.mem_inter] at hv1
                        rcases hv1 with (((hcu_m | ⟨hvM, _⟩) | hvHv) | hs1u_m) | hv1v
                        · left; split_ifs at hcu_m; exact Finset.mem_singleton.mp hcu_m; exact (Finset.notMem_empty _ hcu_m).elim
                        · exfalso; have := hdM_ge v hvM; dsimp only [dLo] at this; omega
                        · exfalso
                          have hv10 := (Finset.mem_filter.mp hvHv).1
                          have hm2 := (Finset.mem_filter.mp hvHv).2
                          have h1 := degR_add_hits L c3 N hC v; have hd10 : deg2 L v = 10 := (Finset.mem_filter.mp hv10).2
                          rw [hd10, hhits_eq_before N c hzero v] at h1
                          have h2 := hhits_add_miss N hC c v
                          obtain ⟨jv, hjv_in, _⟩ := hV10_uniq v hv10
                          have hav4 : availBefore c v ≤ 4 := by
                            have hsub : Finset.univ.filter (fun j : Fin 6 => j.1 < c ∧ (supp L c3 (ord j)).card ≠ 12 ∧ v ∉ supp L c3 (ord j)) ⊆
                                (Finset.univ.erase cF).erase jv := fun j hj => by
                              obtain ⟨_, hjlt, _, hns⟩ := Finset.mem_filter.mp hj
                              exact Finset.mem_erase.mpr ⟨fun h => hns (h ▸ hjv_in),
                                Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp [cF] at this; omega, Finset.mem_univ _⟩⟩
                            have hne_jc : jv ≠ cF := fun h => (Finset.mem_sdiff.mp hvVc).2 (h ▸ hjv_in)
                            exact (Finset.card_le_card hsub).trans (by
                              rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne_jc, Finset.mem_univ _⟩),
                                Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin])
                          have := hgDeg_c v; omega
                        · left; split_ifs at hs1u_m; exact Finset.mem_singleton.mp hs1u_m; exact (Finset.notMem_empty _ hs1u_m).elim
                        · right; exact hv1v
                      rcases lex_k46_low_deg hE2_c hV10_card hMono hPsub hM hMmax 1
                          (hP1_unm_eq.symm ▸ Finset.mem_union_right _ hx)
                          (hP1_unm_eq.symm ▸ Finset.mem_union_right _ hy) hxy hdx4 hdy4 with
                          ⟨I, hIP1, hI6, hIind, hIdeg4⟩ | ⟨S8, hSP1, hS8, hSdeg4⟩
                      · -- Independent set I of size 6 in insert u S1v: every v ∈ I.erase u has its unique 3-block B_v ⊆ I.erase u, so 3 ∣ (I.erase u).card => u ∉ I => |S1v| ≥ 6!
                        have hI_er_sub : I.erase u ⊆ S1v := fun v hv => by
                          obtain ⟨hvu, hvI⟩ := Finset.mem_erase.mp hv
                          exact (hlow_in v (hIP1 hvI) (hIdeg4 v hvI)).resolve_left hvu
                        have hI_er_blk : ∀ v ∈ I.erase u, ∃ B ∈ L3 L, B.card = 3 ∧ v ∈ B ∧ B ⊆ I.erase u := fun v hv => by
                          have hv1v := hI_er_sub hv
                          have hv10 := (Finset.mem_filter.mp hv1v).1
                          have hm1 := (Finset.mem_filter.mp hv1v).2
                          have hd10 : deg2 L v = 10 := (Finset.mem_filter.mp hv10).2
                          obtain ⟨B, hBL, hvB, _, hB3, _⟩ := unique_block_of_deg2_ge_9 L hsize hlin hcov (hV10_subW hv10) (by omega)
                          -- v has hitsN N v ≤ 3 (since availBefore ≤ 4 and missBefore = 1), so degR L N v ≥ 7!
                          have h1 := degR_add_hits L c3 N hC v; rw [hd10, hhits_eq_before N c hzero v] at h1
                          have h2 := hhits_add_miss N hC c v
                          obtain ⟨jv, hjv_in, _⟩ := hV10_uniq v hv10
                          have hvVc := hPsub 1 (hIP1 (Finset.mem_of_mem_erase hv))
                          have hav4 : availBefore c v ≤ 4 := by
                            have hsub : Finset.univ.filter (fun j : Fin 6 => j.1 < c ∧ (supp L c3 (ord j)).card ≠ 12 ∧ v ∉ supp L c3 (ord j)) ⊆
                                (Finset.univ.erase cF).erase jv := fun j hj => by
                              obtain ⟨_, hjlt, _, hns⟩ := Finset.mem_filter.mp hj
                              exact Finset.mem_erase.mpr ⟨fun h => hns (h ▸ hjv_in),
                                Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp [cF] at this; omega, Finset.mem_univ _⟩⟩
                            have hne_jc : jv ≠ cF := fun h => (Finset.mem_sdiff.mp hvVc).2 (h ▸ hjv_in)
                            exact (Finset.card_le_card hsub).trans (by
                              rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne_jc, Finset.mem_univ _⟩),
                                Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin])
                          -- Every w ∈ univ \ I (7 vertices) MUST be adjacent to v in Ec (since degR ≥ 7 and ZERO neighbors in I!)!
                          -- Wait: v has degR L N v ≥ 7 edges in Ec, and ZERO of them go to I (since I is independent in Ec!),
                          -- so ALL 7 vertices of univ \ I MUST be adjacent to v in Ec ⊆ L2 L!
                          -- Hence B ∩ (univ \ I) = ∅, i.e., B ⊆ I! And u ∉ B (since u ∉ Wset L), so B ⊆ I.erase u!!
                          have hB_sub_I : B ⊆ I := fun w hwB => by
                            by_contra hwI
                            have hw_ne : w ≠ v := fun h => hwI (h ▸ Finset.mem_of_mem_erase hv)
                            have hnotL2 : ({v, w} : Finset (Fin 13)) ∉ L2 L := fun hL2 => by
                              have hne_b : B ≠ {v, w} := fun h => by have := hB3 hd10; rw [h, Finset.card_pair hw_ne.symm] at this; omega
                              have hsub2 : ({v, w} : Finset (Fin 13)) ⊆ B ∩ {v, w} := fun z hz => by
                                simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                                rcases hz with rfl | rfl; exact Finset.mem_inter.mpr ⟨hvB, Finset.mem_insert_self _ _⟩
                                exact Finset.mem_inter.mpr ⟨hwB, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
                              have := hlin B (Finset.mem_filter.mp hBL).1 {v, w} (Finset.mem_filter.mp hL2).1 hne_b
                              have := Finset.card_le_card hsub2; rw [Finset.card_pair hw_ne.symm] at this; omega
                            -- Count neighbors of v in Ec: they lie in (univ \ I).erase w (card = 6!), contradicting degR L N v ≥ 7!
                            have hnbr_le6 : degR L N v ≤ 6 := by
                              have hsub_n : (Finset.univ.filter fun z : Fin 13 => ({v, z} : Finset (Fin 13)) ∈ Ec) ⊆ (Finset.univ \ I).erase w := fun z hz => by
                                have hvz := (Finset.mem_filter.mp hz).2
                                refine Finset.mem_erase.mpr ⟨fun h => hnotL2 (Finset.mem_sdiff.mp (h ▸ hvz)).1,
                                  Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hzI => hIind v (Finset.mem_of_mem_erase hv) z hzI hvz⟩⟩
                              have hbij : degR L N v = (Finset.univ.filter fun z : Fin 13 => ({v, z} : Finset (Fin 13)) ∈ Ec).card := by
                                dsimp only [degR]
                                refine Finset.card_bij (fun e he =>
                                  let h2 := hE2_c e (Finset.mem_filter.mp he).1
                                  if Classical.choose (Finset.card_eq_two.mp h2) = v
                                  then Classical.choose (Classical.choose_spec (Finset.card_eq_two.mp h2))
                                  else Classical.choose (Finset.card_eq_two.mp h2))
                                  (fun e he => by
                                    obtain ⟨heR, hve⟩ := Finset.mem_filter.mp he
                                    set a := Classical.choose (Finset.card_eq_two.mp (hE2_c e heR))
                                    set b := Classical.choose (Classical.choose_spec (Finset.card_eq_two.mp (hE2_c e heR)))
                                    obtain ⟨_, heq'⟩ := Classical.choose_spec (Classical.choose_spec (Finset.card_eq_two.mp (hE2_c e heR)))
                                    change e = {a, b} at heq'
                                    have hve' : v ∈ ({a, b} : Finset (Fin 13)) := heq' ▸ hve
                                    simp only [Finset.mem_insert, Finset.mem_singleton] at hve'
                                    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                                    dsimp only; change ({v, if a = v then b else a} : Finset (Fin 13)) ∈ Ec
                                    split_ifs with hav; rw [← hav]; rwa [← heq']; rcases hve' with h | h; exact (hav h.symm).elim; rwa [h, Finset.pair_comm, ← heq'])
                                  (fun e₁ h1 e₂ h2 heq => by
                                    obtain ⟨he1, hv1⟩ := Finset.mem_filter.mp h1; obtain ⟨he2, hv2⟩ := Finset.mem_filter.mp h2
                                    have hrec : ∀ e (heR : e ∈ Ec) (hve : v ∈ e),
                                        e = {v, if Classical.choose (Finset.card_eq_two.mp (hE2_c e heR)) = v
                                          then Classical.choose (Classical.choose_spec (Finset.card_eq_two.mp (hE2_c e heR)))
                                          else Classical.choose (Finset.card_eq_two.mp (hE2_c e heR))} := fun e heR hve => by
                                      set a := Classical.choose (Finset.card_eq_two.mp (hE2_c e heR))
                                      set b := Classical.choose (Classical.choose_spec (Finset.card_eq_two.mp (hE2_c e heR)))
                                      obtain ⟨_, heq'⟩ := Classical.choose_spec (Classical.choose_spec (Finset.card_eq_two.mp (hE2_c e heR)))
                                      change e = {a, b} at heq'
                                      have hve' : v ∈ ({a, b} : Finset (Fin 13)) := heq' ▸ hve
                                      simp only [Finset.mem_insert, Finset.mem_singleton] at hve'
                                      change e = {v, if a = v then b else a}
                                      split_ifs with hav; rw [← hav]; exact heq'; rcases hve' with h | h; exact (hav h.symm).elim; rw [heq', h, Finset.pair_comm]
                                    rw [hrec e₁ he1 hv1, hrec e₂ he2 hv2, heq])
                                  (fun z hz => by
                                    obtain ⟨_, hvz⟩ := Finset.mem_filter.mp hz
                                    refine ⟨{v, z}, Finset.mem_filter.mpr ⟨hvz, Finset.mem_insert_self _ _⟩, ?_⟩
                                    set a := Classical.choose (Finset.card_eq_two.mp (hE2_c {v, z} hvz))
                                    set b := Classical.choose (Classical.choose_spec (Finset.card_eq_two.mp (hE2_c {v, z} hvz)))
                                    obtain ⟨hab, heq'⟩ := Classical.choose_spec (Classical.choose_spec (Finset.card_eq_two.mp (hE2_c {v, z} hvz)))
                                    have ham : a ∈ ({v, z} : Finset (Fin 13)) := heq'.symm ▸ Finset.mem_insert_self _ _
                                    have hbm : b ∈ ({v, z} : Finset (Fin 13)) := heq'.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
                                    simp only [Finset.mem_insert, Finset.mem_singleton] at ham hbm
                                    dsimp only; change (if a = v then b else a) = z
                                    split_ifs with hav
                                    · rcases hbm with h | h; exact (hab (hav.trans h.symm)).elim; exact h
                                    · exact ham.resolve_left hav)
                              rw [hbij]
                              exact (Finset.card_le_card hsub_n).trans (by
                                rw [Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwI⟩),
                                  card_sdiff_sub (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hI6])
                            omega
                          exact ⟨B, hBL, hB3 hd10, hvB, fun w hwB => Finset.mem_erase.mpr ⟨fun h => hu_notW (Finset.mem_biUnion.mpr ⟨B, hBL, h ▸ hwB⟩), hB_sub_I hwB⟩⟩
                        -- Hence I.erase u is a pairwise-disjoint union of 3-blocks, so 3 ∣ (I.erase u).card!
                        set Bs := (L3 L).filter fun B => B.card = 3 ∧ B ⊆ I.erase u
                        have hBs_eq : Bs.biUnion id = I.erase u := by
                          ext v; simp only [Finset.mem_biUnion, id, Bs, Finset.mem_filter]
                          exact ⟨fun ⟨B, ⟨_, _, hsub⟩, hvB⟩ => hsub hvB,
                            fun hv => by obtain ⟨B, hBL, hB3, hvB, hsub⟩ := hI_er_blk v hv; exact ⟨B, ⟨Finset.mem_filter.mp hBL, hB3, hsub⟩, hvB⟩⟩
                        have hBs_pd : (Bs : Set (Finset (Fin 13))).PairwiseDisjoint id := fun B₁ h1 B₂ h2 hne => by
                          refine Finset.disjoint_left.mpr fun v hv1 hv2 => ?_
                          have hv10 := (Finset.mem_filter.mp (hI_er_sub ((Finset.mem_filter.mp h1).2.2 hv1))).1
                          have hd10 : deg2 L v = 10 := (Finset.mem_filter.mp hv10).2
                          obtain ⟨B0, _, _, huniq, _, _⟩ := unique_block_of_deg2_ge_9 L hsize hlin hcov (hV10_subW hv10) (by omega)
                          exact hne ((huniq B₁ (Finset.mem_filter.mp h1).1 hv1).trans (huniq B₂ (Finset.mem_filter.mp h2).1 hv2).symm)
                        have hdiv3 : (I.erase u).card = 3 * Bs.card := by
                          rw [← hBs_eq, Finset.card_biUnion hBs_pd,
                            Finset.sum_congr rfl fun B hB => (Finset.mem_filter.mp hB).2.1, Finset.sum_const, smul_eq_mul, mul_comm]
                        have h6le : 6 ≤ (I.erase u).card := by
                          by_cases huI : u ∈ I
                          · rw [Finset.card_erase_of_mem huI, hI6] at hdiv3; omega
                          · rw [Finset.erase_eq_of_notMem huI, hI6]
                        have := Finset.card_le_card hI_er_sub; omega
                      · -- S8 of size ≥ 8 in insert u S1v: |S1v| ≥ 7 ≥ 6!
                        have hsub : S8.erase u ⊆ S1v := fun v hv =>
                          (hlow_in v (hSP1 (Finset.mem_of_mem_erase hv)) (hSdeg4 v (Finset.mem_of_mem_erase hv))).resolve_left (Finset.mem_erase.mp hv).1
                        have h7 : 7 ≤ (S8.erase u).card := by
                          by_cases huS : u ∈ S8; rw [Finset.card_erase_of_mem huS]; omega
                          rw [Finset.erase_eq_of_notMem huS]; omega
                        have := Finset.card_le_card hsub; omega
                    -- Check pairOk for dsH = repNat duS1 qu ++ repNat dS1v q1v!
                    have hdsH_ok : pairOk n (qu + q1v) (repNat duS1 qu ++ repNat dS1v q1v) = true := by
                      have h := hpair_blocks [(unmU, duS1), (unm1v, dS1v)] (qu + q1v)
                        (List.pairwise_cons.mpr ⟨fun p hp => by simp at hp; subst hp; exact hdj_unm.1, List.pairwise_singleton _ _⟩)
                        (fun p hp => by
                          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                          rcases hp with rfl | rfl
                          · refine ⟨fun v hv => Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp (Finset.mem_sdiff.mp hv).1).2, (Finset.mem_sdiff.mp hv).2⟩, fun v hv => ?_⟩
                            have hvu : v = u := by
                              have h := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hv).1).1
                              dsimp only [U1] at h; split_ifs at h; exact Finset.mem_singleton.mp h; exact (Finset.notMem_empty _ h).elim
                            rw [hvu]; exact hdu_ge
                          · refine ⟨fun v hv => Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp (Finset.mem_sdiff.mp hv).1).2, (Finset.mem_sdiff.mp hv).2⟩, fun v hv => ?_⟩
                            have hv1 := Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp hv).1).1
                            have h1 := hdV10_ge v (Finset.mem_inter.mpr ⟨hv1.1, (Finset.mem_inter.mp (Finset.mem_sdiff.mp hv).1).2⟩)
                            rw [hv1.2] at h1; simp only [Nat.reduceAdd] at h1; exact h1)
                        (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]; dsimp only [qu, q1v, q2v, q1l, q2l]; omega)
                        (by rw [← hP1_unm_card]; exact Finset.card_le_card (Finset.sdiff_subset_sdiff (hPsub 1) (Finset.Subset.refl _)))
                      simpa using h
                    -- Extract Hset invariant directly from aggStepOne_extract (without unfolding hagg)!
                    have hH_next : (hv + q1v) + (if uNeed6 then 0 else cu + qu) ≤ 1 :=
                      (aggStepOne_extract s0 s n c nb has5 uNeed6 s1lFirst cu cl s1u s1l s2l hv s1v s2v nxt hagg hs12
                        qu q1v hqu_le hqu_nb0 (show qu ≤ totUb by omega) hq1v_le hP1_qu_ok hP1_q1v_ok hk46_c5 hdsH_ok).1
                    -- Next, verify q2vCap, k46c4, and all inner guards for both !s1lFirst and s1lFirst!
                    have hq2v_s9 : nb = 0 → s = 9 → s0 = 9 → q2v = 0 := fun hnb0 hs9 hs09 => by
                      by_contra hpos
                      obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < unm2v.card)
                      have hv10 : v ∈ V10 L := by
                        have h := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hv).1).1
                        dsimp only [S2vUse] at h; split_ifs at h; exact (Finset.mem_filter.mp h).1; exact (Finset.notMem_empty _ h).elim
                      have hvVc := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hv).1).2
                      have hEc0 := hEc_nb0 hnb0
                      obtain ⟨e₁, e₂, he1L2, he2L2, hdj12, hdj1S, hdj2S⟩ :=
                        max_sq_s9_c0 L hsize hlin hcov hW12 u hu_notW c3 hc3 hmax (ord cF) hs9 (fun x => by
                          have := hs_le_s0 (ord.symm x); rw [Equiv.apply_symm_apply] at this; omega)
                          hv10 (Finset.mem_sdiff.mp hvVc).2
                      have he12_ne : e₁ ≠ e₂ := fun h => by
                        subst h
                        obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [hE2_L2 e₁ he1L2]; omega : 0 < e₁.card)
                        exact Finset.disjoint_left.mp hdj12 hx hx
                      have hM2_on : IsMatchOn Ec Vc {e₁, e₂} := ⟨fun e he => by
                        rw [hEc0]; simp only [Finset.mem_insert, Finset.mem_singleton] at he
                        rcases he with rfl | rfl; exact he1L2; exact he2L2,
                        fun e he z hz => by
                          simp only [Finset.mem_insert, Finset.mem_singleton] at he
                          rcases he with rfl | rfl
                          · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mp hdj1S hz⟩
                          · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mp hdj2S hz⟩,
                        fun a ha b hb hne => by
                          simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
                          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
                          · exact (hne rfl).elim
                          · exact hdj12
                          · exact hdj12.symm
                          · exact (hne rfl).elim⟩
                      have hM_ge2 : 2 ≤ M.card := by
                        have := lex_max_card hMmax hM2_on; rw [Finset.card_pair he12_ne] at this; exact this
                      have h1 := card_mVerts hE2_c hM; have h2 := Finset.card_sdiff_add_card_eq_card (mVerts_subset hM)
                      have h3 : 1 ≤ (Vc \ mVerts M).card := Finset.card_pos.mpr ⟨v, Finset.mem_sdiff.mpr ⟨hvVc, (Finset.mem_sdiff.mp hv).2⟩⟩
                      omega
                    have hq2v_le : q2v ≤ (if nb == 0 && s == 9 && s0 == 9 then 0 else if c ≤ 4 then Nat.min s2v (totUb - (qu + q1v)) else 0) := by
                      split_ifs with h9 hc4
                      · simp only [Bool.and_eq_true, beq_iff_eq] at h9; exact (hq2v_s9 h9.1.1 h9.1.2 h9.2).le
                      · have h1 : q2v ≤ s2v := by
                          have hle : q2v ≤ S2v.card := by
                            dsimp only [q2v, unm2v, S2vUse]; rw [if_pos hc4]
                            exact Finset.card_le_card (Finset.sdiff_subset.trans Finset.inter_subset_left)
                          have := hS2v_c (by omega); omega
                        exact Nat.le_min.mpr ⟨h1, by omega⟩
                      · dsimp only [q2v, unm2v, S2vUse]; rw [if_neg hc4]; simp
                    have hk46_c4 : ¬ (c = 4 ∧ s = 3 ∧ q2v ≥ 2 ∧ s2v < 6) := fun ⟨hc4, hs3, hq2, hs2lt⟩ => by
                      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < unm2v.card)
                      have hV10_card : Vc.card = 10 := by omega
                      have hdx4 : 4 ≤ gDeg Ec Vc x := by
                        have hx2 : x ∈ S2v := by have h := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hx).1).1; dsimp only [S2vUse] at h; rwa [if_pos (by omega)] at h
                        have h1 := hdV10_ge x (Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hx2).1, (Finset.mem_inter.mp (Finset.mem_sdiff.mp hx).1).2⟩)
                        rw [(Finset.mem_filter.mp hx2).2] at h1
                        have hnb_le4 : nb ≤ 4 := by
                          have hsub : nb ≤ (Finset.univ.filter fun j : Fin 6 => j.1 < c).card :=
                            Finset.card_le_card fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.1⟩
                          have hbij : (Finset.univ.filter fun j : Fin 6 => j.1 < c).card = c :=
                            (Finset.card_bij (fun j _ => j.1) (fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
                              (fun _ _ _ _ h => Fin.ext h) (fun a ha => ⟨⟨a, by have := Finset.mem_range.mp ha; omega⟩,
                                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ha⟩, rfl⟩)).trans (Finset.card_range c)
                          omega
                        have hnb_s012 : s0 = 12 → nb ≤ 3 := fun hs012 => by
                          have hsub : (Finset.univ.filter fun j : Fin 6 => j.1 < c ∧ (supp L c3 (ord j)).card ≠ 12) ⊆
                              (Finset.univ.filter fun j : Fin 6 => j.1 < c).erase 0 := fun j hj => by
                            obtain ⟨_, hjlt, hne12⟩ := Finset.mem_filter.mp hj
                            exact Finset.mem_erase.mpr ⟨fun h => hne12 (h ▸ hs012), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjlt⟩⟩
                          have hbij : (Finset.univ.filter fun j : Fin 6 => j.1 < c).card = c :=
                            (Finset.card_bij (fun j _ => j.1) (fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
                              (fun _ _ _ _ h => Fin.ext h) (fun a ha => ⟨⟨a, by have := Finset.mem_range.mp ha; omega⟩,
                                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ha⟩, rfl⟩)).trans (Finset.card_range c)
                          have := Finset.card_le_card hsub
                          rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩), hbij] at this
                          dsimp only [nb, nbOf]; omega
                        split_ifs at h1 with h12
                        · have := hnb_s012 (by simpa using h12); simp only [Nat.min_def] at h1; split_ifs at h1 <;> omega
                        · simp only [Nat.min_def] at h1; split_ifs at h1 <;> omega
                      have hdy4 : 4 ≤ gDeg Ec Vc y := by
                        have hy2 : y ∈ S2v := by have h := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hy).1).1; dsimp only [S2vUse] at h; rwa [if_pos (by omega)] at h
                        have h1 := hdV10_ge y (Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hy2).1, (Finset.mem_inter.mp (Finset.mem_sdiff.mp hy).1).2⟩)
                        rw [(Finset.mem_filter.mp hy2).2] at h1
                        have hnb_le4 : nb ≤ 4 := by
                          have hsub : nb ≤ (Finset.univ.filter fun j : Fin 6 => j.1 < c).card :=
                            Finset.card_le_card fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.1⟩
                          have hbij : (Finset.univ.filter fun j : Fin 6 => j.1 < c).card = c :=
                            (Finset.card_bij (fun j _ => j.1) (fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
                              (fun _ _ _ _ h => Fin.ext h) (fun a ha => ⟨⟨a, by have := Finset.mem_range.mp ha; omega⟩,
                                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ha⟩, rfl⟩)).trans (Finset.card_range c)
                          omega
                        have hnb_s012 : s0 = 12 → nb ≤ 3 := fun hs012 => by
                          have hsub : (Finset.univ.filter fun j : Fin 6 => j.1 < c ∧ (supp L c3 (ord j)).card ≠ 12) ⊆
                              (Finset.univ.filter fun j : Fin 6 => j.1 < c).erase 0 := fun j hj => by
                            obtain ⟨_, hjlt, hne12⟩ := Finset.mem_filter.mp hj
                            exact Finset.mem_erase.mpr ⟨fun h => hne12 (h ▸ hs012), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjlt⟩⟩
                          have hbij : (Finset.univ.filter fun j : Fin 6 => j.1 < c).card = c :=
                            (Finset.card_bij (fun j _ => j.1) (fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
                              (fun _ _ _ _ h => Fin.ext h) (fun a ha => ⟨⟨a, by have := Finset.mem_range.mp ha; omega⟩,
                                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ha⟩, rfl⟩)).trans (Finset.card_range c)
                          have := Finset.card_le_card hsub
                          rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩), hbij] at this
                          dsimp only [nb, nbOf]; omega
                        split_ifs at h1 with h12
                        · have := hnb_s012 (by simpa using h12); simp only [Nat.min_def] at h1; split_ifs at h1 <;> omega
                        · simp only [Nat.min_def] at h1; split_ifs at h1 <;> omega
                      -- Every v ∈ Ps 3 with gDeg Ec Vc v ≤ 4 MUST be in S2v!
                      have hlow_in : ∀ v ∈ Ps 3, gDeg Ec Vc v ≤ 4 → v ∈ S2v := fun v hv hd4 => by
                        rw [hPs3] at hv
                        obtain ⟨hv3, hvVc⟩ := Finset.mem_inter.mp hv
                        simp only [Call, U1, S2vUse, if_pos (by omega : c ≤ 4), Finset.mem_union, Finset.mem_inter] at hv3
                        have hnb_le4 : nb ≤ 4 := by
                          have hsub : nb ≤ (Finset.univ.filter fun j : Fin 6 => j.1 < c).card :=
                            Finset.card_le_card fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.1⟩
                          have hbij : (Finset.univ.filter fun j : Fin 6 => j.1 < c).card = c :=
                            (Finset.card_bij (fun j _ => j.1) (fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
                              (fun _ _ _ _ h => Fin.ext h) (fun a ha => ⟨⟨a, by have := Finset.mem_range.mp ha; omega⟩,
                                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ha⟩, rfl⟩)).trans (Finset.card_range c)
                          omega
                        have hnb_s012 : s0 = 12 → nb ≤ 3 := fun hs012 => by
                          have hsub : (Finset.univ.filter fun j : Fin 6 => j.1 < c ∧ (supp L c3 (ord j)).card ≠ 12) ⊆
                              (Finset.univ.filter fun j : Fin 6 => j.1 < c).erase 0 := fun j hj => by
                            obtain ⟨_, hjlt, hne12⟩ := Finset.mem_filter.mp hj
                            exact Finset.mem_erase.mpr ⟨fun h => hne12 (h ▸ hs012), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjlt⟩⟩
                          have hbij : (Finset.univ.filter fun j : Fin 6 => j.1 < c).card = c :=
                            (Finset.card_bij (fun j _ => j.1) (fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
                              (fun _ _ _ _ h => Fin.ext h) (fun a ha => ⟨⟨a, by have := Finset.mem_range.mp ha; omega⟩,
                                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ha⟩, rfl⟩)).trans (Finset.card_range c)
                          have := Finset.card_le_card hsub
                          rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩), hbij] at this
                          dsimp only [nb, nbOf]; omega
                        rcases hv3 with (((((hcu_m | ⟨hvM, _⟩) | hvHv) | hs1u_m) | hv1v) | hv2v) | ⟨hvM, _⟩
                        · exfalso; split_ifs at hcu_m
                          · rw [Finset.mem_singleton.mp hcu_m] at hd4; dsimp only [duC] at hdu_ge; omega
                          · exact Finset.notMem_empty _ hcu_m
                        · exfalso; have := hdM_ge v hvM; dsimp only [dLo] at this; omega
                        · exfalso
                          have h1 := hdV10_ge v (Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hvHv).1, hvVc⟩)
                          rw [(Finset.mem_filter.mp hvHv).2] at h1
                          split_ifs at h1 with h12
                          · have := hnb_s012 (by simpa using h12); simp only [Nat.min_def] at h1; split_ifs at h1 <;> omega
                          · simp only [Nat.min_def] at h1; split_ifs at h1 <;> omega
                        · exfalso; split_ifs at hs1u_m
                          · rw [Finset.mem_singleton.mp hs1u_m] at hd4; dsimp only [duC] at hdu_ge; omega
                          · exact Finset.notMem_empty _ hs1u_m
                        · exfalso
                          have h1 := hdV10_ge v (Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hv1v).1, hvVc⟩)
                          rw [(Finset.mem_filter.mp hv1v).2] at h1
                          split_ifs at h1 with h12
                          · have := hnb_s012 (by simpa using h12); simp only [Nat.min_def] at h1; split_ifs at h1 <;> omega
                          · simp only [Nat.min_def] at h1; split_ifs at h1 <;> omega
                        · exact hv2v
                        · exfalso; have := hdM_ge v hvM; dsimp only [dLo] at this; omega
                      have hxP3 : x ∈ Ps 3 \ mVerts M := by
                        rw [hPs3]
                        exact Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨
                          Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mp (Finset.mem_sdiff.mp hx).1).1),
                          (Finset.mem_inter.mp (Finset.mem_sdiff.mp hx).1).2⟩, (Finset.mem_sdiff.mp hx).2⟩
                      have hyP3 : y ∈ Ps 3 \ mVerts M := by
                        rw [hPs3]
                        exact Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨
                          Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mp (Finset.mem_sdiff.mp hy).1).1),
                          (Finset.mem_inter.mp (Finset.mem_sdiff.mp hy).1).2⟩, (Finset.mem_sdiff.mp hy).2⟩
                      rcases lex_k46_low_deg hE2_c hV10_card hMono hPsub hM hMmax 3 hxP3 hyP3 hxy hdx4 hdy4 with
                          ⟨I, hIP3, hI6, _, hIdeg4⟩ | ⟨S8, hSP3, hS8, hSdeg4⟩
                      · have hsub : I ⊆ S2v := fun v hv => hlow_in v (hIP3 hv) (hIdeg4 v hv)
                        have := Finset.card_le_card hsub; have := hS2v_c (by omega); omega
                      · have hsub : S8 ⊆ S2v := fun v hv => hlow_in v (hSP3 hv) (hSdeg4 v hv)
                        have := Finset.card_le_card hsub; have := hS2v_c (by omega); omega
                    -- Build the exact next state `ns` and prove `ns ∈ acc1'` (in both !s1lFirst and s1lFirst)!
                    set q3l := if c ≤ 2 then (totUb - (qu + q1v + q2v + q1l)) - q2l else 0
                    set ns : AggSt :=
                      if c ≥ 4 then (cu + qu, cl + q1l, s1u - qu, s1l - q1l, 0, hv + q1v, (s1v - q1v) + q2v, if c < 5 then s2v - q2v else 0)
                      else (cu + qu, cl + q1l, s1u - qu, (s1l - q1l) + q2l, (s2l - q2l) + q3l, hv + q1v, (s1v - q1v) + q2v, s2v - q2v)
                    have hns_in_nxt : ns ∈ nxt := by
                      have hns_eq : ns = aggNextSt c cu cl s1u s1l s2l hv s1v s2v qu q1v q2v q1l q2l totUb := rfl
                      rw [hns_eq]
                      have hq1v_le_s1v : q1v ≤ s1v :=
                        (Finset.card_le_card (Finset.sdiff_subset.trans Finset.inter_subset_left)).trans (hS1v_c (by omega)).le
                      have hq2v_c4 : ¬ c ≤ 4 → q2v = 0 := fun hc4 => by
                        dsimp only [q2v, unm2v, S2vUse]; rw [if_neg hc4]; simp
                      have hq2v_le_s2v : c ≤ 4 → q2v ≤ s2v := fun hc4 => by
                        have hle : q2v ≤ S2v.card := by
                          dsimp only [q2v, unm2v, S2vUse]; rw [if_pos hc4]
                          exact Finset.card_le_card (Finset.sdiff_subset.trans Finset.inter_subset_left)
                        have := hS2v_c (by omega); omega
                      have hP3_unm_eq : Ps 3 \ mVerts M = unmU ∪ unm1v ∪ unm2v ∪ unm1l := by
                        ext v; simp only [hPs3, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union, unmU, unm1v, unm2v, unm1l]
                        constructor
                        · rintro ⟨⟨(((hC_v | hU_v) | h1v_v) | h2v_v) | h1l_v, hvVc⟩, hvnM⟩
                          · exact (hvnM (hP0_matched (Finset.mem_inter.mpr ⟨hC_v, hvVc⟩))).elim
                          · exact Or.inl (Or.inl (Or.inl ⟨⟨hU_v, hvVc⟩, hvnM⟩))
                          · exact Or.inl (Or.inl (Or.inr ⟨⟨h1v_v, hvVc⟩, hvnM⟩))
                          · exact Or.inl (Or.inr ⟨⟨h2v_v, hvVc⟩, hvnM⟩)
                          · exact Or.inr ⟨⟨h1l_v, hvVc⟩, hvnM⟩
                        · rintro (((⟨⟨h, hvVc⟩, hvnM⟩ | ⟨⟨h, hvVc⟩, hvnM⟩) | ⟨⟨h, hvVc⟩, hvnM⟩) | ⟨⟨h, hvVc⟩, hvnM⟩)
                          · exact ⟨⟨Or.inl (Or.inl (Or.inl (Or.inr h))), hvVc⟩, hvnM⟩
                          · exact ⟨⟨Or.inl (Or.inl (Or.inr h)), hvVc⟩, hvnM⟩
                          · exact ⟨⟨Or.inl (Or.inr h), hvVc⟩, hvnM⟩
                          · exact ⟨⟨Or.inr h, hvVc⟩, hvnM⟩
                      have hP3_unm_card : (Ps 3 \ mVerts M).card = qu + q1v + q2v + q1l := by
                        rw [hP3_unm_eq,
                          Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hdj_unm.2.2.1, hdj_unm.2.2.2.2.2.2.1⟩, hdj_unm.2.2.2.2.2.2.2.2.2.1⟩),
                          Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdj_unm.2.1, hdj_unm.2.2.2.2.2.1⟩),
                          Finset.card_union_of_disjoint hdj_unm.1]
                      have hS2vUse_le : S2vUse.card ≤ if c ≤ 4 then s2v else 0 := by
                        dsimp only [S2vUse]; split_ifs with hc4; exact hS2v_c (by omega); simp
                      have hP3_card_le : (Ps 3).card ≤ ctot + s1u + s1v + (if c ≤ 4 then s2v else 0) + s1l := by
                        have hsub : Ps 3 ⊆ Ps 1 ∪ S2vUse ∪ S1lo := fun v hv => by
                          rw [hPs3] at hv
                          obtain ⟨hv3, hvVc⟩ := Finset.mem_inter.mp hv
                          simp only [hPs1, Finset.mem_union, Finset.mem_inter] at hv3 ⊢
                          rcases hv3 with (h1 | h2) | ⟨_, h3⟩
                          · exact Or.inl (Or.inl ⟨h1, hvVc⟩)
                          · exact Or.inl (Or.inr h2)
                          · exact Or.inr h3
                        have h1 := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
                          (Nat.add_le_add_right (Finset.card_union_le _ _) _))
                        omega
                      -- Common block property helper!
                      have hblk_U : unmU ⊆ Vc \ mVerts M ∧ ∀ v ∈ unmU, duS1 ≤ gDeg Ec Vc v :=
                        ⟨fun v hv => Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp (Finset.mem_sdiff.mp hv).1).2, (Finset.mem_sdiff.mp hv).2⟩,
                         fun v hv => by
                           have h := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hv).1).1
                           dsimp only [U1] at h; split_ifs at h; rw [Finset.mem_singleton.mp h]; exact hdu_ge
                           exact (Finset.notMem_empty _ h).elim⟩
                      have hblk_1v : unm1v ⊆ Vc \ mVerts M ∧ ∀ v ∈ unm1v, dS1v ≤ gDeg Ec Vc v :=
                        ⟨fun v hv => Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp (Finset.mem_sdiff.mp hv).1).2, (Finset.mem_sdiff.mp hv).2⟩,
                         fun v hv => by
                           have hv1 := Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp hv).1).1
                           have h1 := hdV10_ge v (Finset.mem_inter.mpr ⟨hv1.1, (Finset.mem_inter.mp (Finset.mem_sdiff.mp hv).1).2⟩)
                           rw [hv1.2] at h1; simp only [Nat.reduceAdd] at h1; exact h1⟩
                      have hblk_2v : unm2v ⊆ Vc \ mVerts M ∧ ∀ v ∈ unm2v, dS2v ≤ gDeg Ec Vc v :=
                        ⟨fun v hv => Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp (Finset.mem_sdiff.mp hv).1).2, (Finset.mem_sdiff.mp hv).2⟩,
                         fun v hv => by
                           have h := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hv).1).1
                           dsimp only [S2vUse] at h; split_ifs at h
                           · have hv2 := Finset.mem_filter.mp h
                             have h1 := hdV10_ge v (Finset.mem_inter.mpr ⟨hv2.1, (Finset.mem_inter.mp (Finset.mem_sdiff.mp hv).1).2⟩)
                             rw [hv2.2] at h1; simp only [Nat.add_zero] at h1; exact h1
                           · exact (Finset.notMem_empty _ h).elim⟩
                      have hblk_1l : unm1l ⊆ Vc \ mVerts M ∧ ∀ v ∈ unm1l, dLo ≤ gDeg Ec Vc v :=
                        ⟨fun v hv => Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp (Finset.mem_sdiff.mp hv).1).2, (Finset.mem_sdiff.mp hv).2⟩,
                         fun v hv => hdM_ge v (Finset.mem_inter.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp hv).1).1).1⟩
                      have hblk_2l : unm2l ⊆ Vc \ mVerts M ∧ ∀ v ∈ unm2l, dLo ≤ gDeg Ec Vc v :=
                        ⟨fun v hv => Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp (Finset.mem_sdiff.mp hv).1).2, (Finset.mem_sdiff.mp hv).2⟩,
                         fun v hv => hdM_ge v (Finset.mem_inter.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp hv).1).1).1⟩
                      have hq1l_le_s1l : q1l ≤ s1l :=
                        (Finset.card_le_card (Finset.sdiff_subset.trans (Finset.inter_subset_left.trans Finset.inter_subset_right))).trans (by omega)
                      have hq2l_le_s2l : c < 4 → q2l ≤ s2l := fun hc4 =>
                        (Finset.card_le_card (Finset.sdiff_subset.trans (Finset.inter_subset_left.trans Finset.inter_subset_right))).trans (hS2lo_c hc4)
                      have hVc_unm_ge : qu + q1v + q2v + q1l + q2l ≤ (Vc \ mVerts M).card :=
                        le_trans (by omega) (hsum6_le_T.trans (Finset.card_le_card (Finset.sdiff_subset_sdiff (hPsub 4) (Finset.Subset.refl _))))
                      by_cases hs1f : s1lFirst = false
                      · -- P2 = (Call ∪ U1 ∪ S1v ∪ S2vUse) ∩ Vc!
                        have hP2_unm_eq : Ps 2 \ mVerts M = unmU ∪ unm1v ∪ unm2v := by
                          ext v; simp only [hPs2, hs1f, Bool.not_false, ite_true, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union, unmU, unm1v, unm2v]
                          constructor
                          · rintro ⟨⟨((hC_v | hU_v) | h1v_v) | h2v_v, hvVc⟩, hvnM⟩
                            · exact (hvnM (hP0_matched (Finset.mem_inter.mpr ⟨hC_v, hvVc⟩))).elim
                            · exact Or.inl (Or.inl ⟨⟨hU_v, hvVc⟩, hvnM⟩)
                            · exact Or.inl (Or.inr ⟨⟨h1v_v, hvVc⟩, hvnM⟩)
                            · exact Or.inr ⟨⟨h2v_v, hvVc⟩, hvnM⟩
                          · rintro ((⟨⟨h, hvVc⟩, hvnM⟩ | ⟨⟨h, hvVc⟩, hvnM⟩) | ⟨⟨h, hvVc⟩, hvnM⟩)
                            · exact ⟨⟨Or.inl (Or.inl (Or.inr h)), hvVc⟩, hvnM⟩
                            · exact ⟨⟨Or.inl (Or.inr h), hvVc⟩, hvnM⟩
                            · exact ⟨⟨Or.inr h, hvVc⟩, hvnM⟩
                        have hP2_unm_card : (Ps 2 \ mVerts M).card = qu + q1v + q2v := by
                          rw [hP2_unm_eq, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdj_unm.2.1, hdj_unm.2.2.2.2.2.1⟩),
                            Finset.card_union_of_disjoint hdj_unm.1]
                        have hP2_card_le : (Ps 2).card ≤ ctot + s1u + s1v + (if c ≤ 4 then s2v else 0) := by
                          have hsub : Ps 2 ⊆ Ps 1 ∪ S2vUse := fun v hv => by
                            rw [hPs2, hs1f, Bool.not_false, if_pos rfl] at hv
                            obtain ⟨h12, hvVc⟩ := Finset.mem_inter.mp hv
                            rcases Finset.mem_union.mp h12 with h1 | h2
                            · exact Finset.mem_union_left _ (by rw [hPs1]; exact Finset.mem_inter.mpr ⟨h1, hvVc⟩)
                            · exact Finset.mem_union_right _ h2
                          have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _); omega
                        have hP2_ok : ¬ (q2v ≥ 1 ∧ dS2v + (qu + q1v + q2v) > ctot + s1u + s1v + (if c ≤ 4 then s2v else 0)) := fun ⟨hq1, hgt⟩ => by
                          obtain ⟨v, hv⟩ := Finset.card_pos.mp hq1
                          have hpx := lex_prefix_deg_le hE2_c hMono hPsub hM hMmax 2 (hP2_unm_eq.symm ▸ Finset.mem_union_right _ hv)
                          rw [hP2_unm_card] at hpx; have := hblk_2v.2 v hv; omega
                        have hP3_ok : ¬ (q1l ≥ 1 ∧ dLo + (qu + q1v + q2v + q1l) > ctot + s1u + s1v + (if c ≤ 4 then s2v else 0) + s1l) := fun ⟨hq1, hgt⟩ => by
                          obtain ⟨v, hv⟩ := Finset.card_pos.mp hq1
                          have hpx := lex_prefix_deg_le hE2_c hMono hPsub hM hMmax 3 (hP3_unm_eq.symm ▸ Finset.mem_union_right _ hv)
                          rw [hP3_unm_card] at hpx; have := hblk_1l.2 v hv; omega
                        have hds12_ok : pairOk n (qu + q1v + q2v) (repNat duS1 qu ++ repNat dS1v q1v ++ repNat dS2v q2v) = true := by
                          have h := hpair_blocks [(unmU, duS1), (unm1v, dS1v), (unm2v, dS2v)] (qu + q1v + q2v)
                            (by simp [List.pairwise_cons, hdj_unm.1, hdj_unm.2.1, hdj_unm.2.2.2.2.2.1])
                            (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl; exact hblk_U; exact hblk_1v; exact hblk_2v)
                            (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]; dsimp only [qu, q1v, q2v, q1l, q2l]; omega) (by omega)
                          simpa [List.append_assoc] using h
                        have hds123_ok : pairOk n (qu + q1v + q2v + q1l) (repNat duS1 qu ++ repNat dS1v q1v ++ repNat dS2v q2v ++ repNat dLo q1l) = true := by
                          have h := hpair_blocks [(unmU, duS1), (unm1v, dS1v), (unm2v, dS2v), (unm1l, dLo)] (qu + q1v + q2v + q1l)
                            (by simp [List.pairwise_cons, hdj_unm.1, hdj_unm.2.1, hdj_unm.2.2.1, hdj_unm.2.2.2.2.2.1, hdj_unm.2.2.2.2.2.2.1, hdj_unm.2.2.2.2.2.2.2.2.2.1])
                            (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl; exact hblk_U; exact hblk_1v; exact hblk_2v; exact hblk_1l)
                            (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]; dsimp only [qu, q1v, q2v, q1l, q2l]; omega) (by omega)
                          simpa [List.append_assoc] using h
                        have hds1234_ok : pairOk n (qu + q1v + q2v + q1l + q2l) (repNat duS1 qu ++ repNat dS1v q1v ++ repNat dS2v q2v ++ repNat dLo q1l ++ repNat dLo q2l) = true := by
                          have h := hpair_blocks [(unmU, duS1), (unm1v, dS1v), (unm2v, dS2v), (unm1l, dLo), (unm2l, dLo)] (qu + q1v + q2v + q1l + q2l)
                            (by simp [List.pairwise_cons, hdj_unm.1, hdj_unm.2.1, hdj_unm.2.2.1, hdj_unm.2.2.2.1, hdj_unm.2.2.2.2.2.1, hdj_unm.2.2.2.2.2.2.1, hdj_unm.2.2.2.2.2.2.2.1, hdj_unm.2.2.2.2.2.2.2.2.2.1, hdj_unm.2.2.2.2.2.2.2.2.2.2.1, hdj_unm.2.2.2.2.2.2.2.2.2.2.2.2.1])
                            (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl; exact hblk_U; exact hblk_1v; exact hblk_2v; exact hblk_1l; exact hblk_2l)
                            (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]; dsimp only [qu, q1v, q2v, q1l, q2l]; omega) (by omega)
                          simpa [List.append_assoc] using h
                        exact aggStepOne_mem_false s0 s n c nb has5 uNeed6 cu cl s1u s1l s2l hv s1v s2v nxt
                          (hs1f ▸ hagg) hs12 qu q1v q2v q1l q2l hqu_le hqu_nb0 (show qu + q1v + q2v + q1l + q2l ≤ totUb by omega)
                          hq1v_le_s1v hq2v_s9 hq2v_c4 hq2v_le_s2v hq1l_le_s1l hq2l_le_s2l
                          hP1_qu_ok hP1_q1v_ok hk46_c5 hdsH_ok hP2_ok hk46_c4 hds12_ok hP3_ok hds123_ok hds1234_ok
                      · have hs1t : s1lFirst = true := Bool.eq_true_of_not_eq_false (by assumption)
                        -- P2 = (Call ∪ U1 ∪ S1v ∪ (Mrem ∩ S1lo)) ∩ Vc!
                        have hP2_unm_eq : Ps 2 \ mVerts M = unmU ∪ unm1v ∪ unm1l := by
                          ext v; simp only [hPs2, hs1t, Bool.not_true, Bool.false_eq_true, ite_false, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union, unmU, unm1v, unm1l]
                          constructor
                          · rintro ⟨⟨((hC_v | hU_v) | h1v_v) | h1l_v, hvVc⟩, hvnM⟩
                            · exact (hvnM (hP0_matched (Finset.mem_inter.mpr ⟨hC_v, hvVc⟩))).elim
                            · exact Or.inl (Or.inl ⟨⟨hU_v, hvVc⟩, hvnM⟩)
                            · exact Or.inl (Or.inr ⟨⟨h1v_v, hvVc⟩, hvnM⟩)
                            · exact Or.inr ⟨⟨h1l_v, hvVc⟩, hvnM⟩
                          · rintro ((⟨⟨h, hvVc⟩, hvnM⟩ | ⟨⟨h, hvVc⟩, hvnM⟩) | ⟨⟨h, hvVc⟩, hvnM⟩)
                            · exact ⟨⟨Or.inl (Or.inl (Or.inr h)), hvVc⟩, hvnM⟩
                            · exact ⟨⟨Or.inl (Or.inr h), hvVc⟩, hvnM⟩
                            · exact ⟨⟨Or.inr h, hvVc⟩, hvnM⟩
                        have hP2_unm_card : (Ps 2 \ mVerts M).card = qu + q1v + q1l := by
                          rw [hP2_unm_eq, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdj_unm.2.2.1, hdj_unm.2.2.2.2.2.2.1⟩),
                            Finset.card_union_of_disjoint hdj_unm.1]
                        have hP2_card_le : (Ps 2).card ≤ ctot + s1u + s1v + s1l := by
                          have hsub : Ps 2 ⊆ Ps 1 ∪ S1lo := fun v hv => by
                            rw [hPs2, hs1t, Bool.not_true, if_neg Bool.false_ne_true] at hv
                            obtain ⟨h12, hvVc⟩ := Finset.mem_inter.mp hv
                            rcases Finset.mem_union.mp h12 with h1 | h2
                            · exact Finset.mem_union_left _ (by rw [hPs1]; exact Finset.mem_inter.mpr ⟨h1, hvVc⟩)
                            · exact Finset.mem_union_right _ (Finset.mem_inter.mp h2).2
                          have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _); omega
                        have hP2_ok : ¬ (q1l ≥ 1 ∧ dLo + (qu + q1v + q1l) > ctot + s1u + s1v + s1l) := fun ⟨hq1, hgt⟩ => by
                          obtain ⟨v, hv⟩ := Finset.card_pos.mp hq1
                          have hpx := lex_prefix_deg_le hE2_c hMono hPsub hM hMmax 2 (hP2_unm_eq.symm ▸ Finset.mem_union_right _ hv)
                          rw [hP2_unm_card] at hpx; have := hblk_1l.2 v hv; omega
                        have hP3_ok : ¬ (q2v ≥ 1 ∧ dS2v + (qu + q1v + q1l + q2v) > ctot + s1u + s1v + s1l + (if c ≤ 4 then s2v else 0)) := fun ⟨hq1, hgt⟩ => by
                          obtain ⟨v, hv⟩ := Finset.card_pos.mp hq1
                          have hpx := lex_prefix_deg_le hE2_c hMono hPsub hM hMmax 3 (hP3_unm_eq.symm ▸ Finset.mem_union_left _ (Finset.mem_union_right _ hv))
                          rw [hP3_unm_card] at hpx; have := hblk_2v.2 v hv; omega
                        have hds1_ok : pairOk n (qu + q1v + q1l) (repNat duS1 qu ++ repNat dS1v q1v ++ repNat dLo q1l) = true := by
                          have h := hpair_blocks [(unmU, duS1), (unm1v, dS1v), (unm1l, dLo)] (qu + q1v + q1l)
                            (by simp [List.pairwise_cons, hdj_unm.1, hdj_unm.2.2.1, hdj_unm.2.2.2.2.2.2.1])
                            (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl; exact hblk_U; exact hblk_1v; exact hblk_1l)
                            (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]; dsimp only [qu, q1v, q2v, q1l, q2l]; omega) (by omega)
                          simpa [List.append_assoc] using h
                        have hds12_ok : pairOk n (qu + q1v + q1l + q2v) (repNat duS1 qu ++ repNat dS1v q1v ++ repNat dLo q1l ++ repNat dS2v q2v) = true := by
                          have h := hpair_blocks [(unmU, duS1), (unm1v, dS1v), (unm1l, dLo), (unm2v, dS2v)] (qu + q1v + q1l + q2v)
                            (by simp [List.pairwise_cons, hdj_unm.1, hdj_unm.2.1, hdj_unm.2.2.1, hdj_unm.2.2.2.2.2.1, hdj_unm.2.2.2.2.2.2.1, hdj_unm.2.2.2.2.2.2.2.2.2.1.symm])
                            (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl; exact hblk_U; exact hblk_1v; exact hblk_1l; exact hblk_2v)
                            (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]; dsimp only [qu, q1v, q2v, q1l, q2l]; omega) (by omega)
                          simpa [List.append_assoc] using h
                        have hds123_ok : pairOk n (qu + q1v + q1l + q2v + q2l) (repNat duS1 qu ++ repNat dS1v q1v ++ repNat dLo q1l ++ repNat dS2v q2v ++ repNat dLo q2l) = true := by
                          have h := hpair_blocks [(unmU, duS1), (unm1v, dS1v), (unm1l, dLo), (unm2v, dS2v), (unm2l, dLo)] (qu + q1v + q1l + q2v + q2l)
                            (by simp [List.pairwise_cons, hdj_unm.1, hdj_unm.2.1, hdj_unm.2.2.1, hdj_unm.2.2.2.1, hdj_unm.2.2.2.2.2.1, hdj_unm.2.2.2.2.2.2.1, hdj_unm.2.2.2.2.2.2.2.1, hdj_unm.2.2.2.2.2.2.2.2.2.1.symm, hdj_unm.2.2.2.2.2.2.2.2.2.2.1, hdj_unm.2.2.2.2.2.2.2.2.2.2.2.2.1])
                            (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl; exact hblk_U; exact hblk_1v; exact hblk_1l; exact hblk_2v; exact hblk_2l)
                            (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]; dsimp only [qu, q1v, q2v, q1l, q2l]; omega) (by omega)
                          simpa [List.append_assoc] using h
                        exact aggStepOne_mem_true s0 s n c nb has5 uNeed6 cu cl s1u s1l s2l hv s1v s2v nxt
                          (hs1t ▸ hagg) hs12 qu q1v q2v q1l q2l hqu_le hqu_nb0 (show qu + q1v + q2v + q1l + q2l ≤ totUb by omega)
                          hq1v_le_s1v hq2v_s9 hq2v_c4 hq2v_le_s2v hq1l_le_s1l hq2l_le_s2l
                          hP1_qu_ok hP1_q1v_ok hk46_c5 hdsH_ok hP2_ok hds1_ok hP3_ok hk46_c4 hds12_ok hds123_ok
                    -- Step A5: Define `N'`, `Clo'`, `S1lo'`, `S2lo'` and prove `Inv (c + 1) N' Clo' S1lo' S2lo' ns`!
                    let N' : Fin 6 → Finset (Finset (Fin 13)) := fun x => if x = ord cF then M else N x
                    set Clo' := Clo ∪ unm1l
                    set S1lo' := if c ≥ 4 then S1lo \ unm1l else (S1lo \ unm1l) ∪ unm2l
                    set S2lo' := if c ≥ 4 then ∅ else (S2lo \ unm2l) ∪ (if c ≤ 2 then unm3l else ∅)
                    refine ⟨N', Clo', S1lo', S2lo', ns, hnxt_in ns hns_in_nxt, ?_⟩
                    -- Verify Compat L c3 N'!
                    have hC' : Compat L c3 N' := by
                      refine ⟨fun x => ?_, fun x e₁ h1 e₂ h2 hne => ?_, fun x e he => ?_, fun x₁ x₂ hne => ?_⟩
                      · dsimp only [N']; split_ifs; exact hM.1.trans Finset.sdiff_subset; exact hC.1 x
                      · dsimp only [N'] at h1 h2; split_ifs at h1 h2; exact hM.2.2 e₁ h1 e₂ h2 hne; exact hC.2.1 x e₁ h1 e₂ h2 hne
                      · dsimp only [N'] at he; split_ifs at he with hx
                        · subst hx; refine Finset.disjoint_left.mpr fun z hze hzS => (Finset.mem_sdiff.mp (hM.2.1 e he hze)).2 hzS
                        · exact hC.2.2.1 x e he
                      · dsimp only [N']; split_ifs with h1 h2
                        · exact (hne (h1.trans h2.symm)).elim
                        · refine Finset.disjoint_left.mpr fun e heM heN =>
                            (Finset.mem_sdiff.mp (hM.1 heM)).2 (Finset.mem_biUnion.mpr ⟨x₂, Finset.mem_univ _, heN⟩)
                        · refine Finset.disjoint_right.mpr fun e heM heN =>
                            (Finset.mem_sdiff.mp (hM.1 heM)).2 (Finset.mem_biUnion.mpr ⟨x₁, Finset.mem_univ _, heN⟩)
                        · exact hC.2.2.2 x₁ x₂ hne
                    have hzero' : ∀ j : Fin 6, c + 1 ≤ j.1 → N' (ord j) = ∅ := fun j hj => by
                      dsimp only [N']; rw [if_neg (fun h => by have := congrArg Fin.val (ord.injective h); dsimp [cF] at this; omega)]
                      exact hzero j (by omega)
                    -- Miss count update at step c -> c + 1!
                    have hmiss_succ : ∀ v, missBefore N' (c + 1) v =
                        missBefore N c v + if v ∈ Vc \ mVerts M then 1 else 0 := fun v => by
                      have hprev_eq : (Finset.univ.filter fun j : Fin 6 => j.1 < c ∧ (supp L c3 (ord j)).card ≠ 12 ∧
                          v ∉ supp L c3 (ord j) ∧ ¬ ∃ e ∈ N' (ord j), v ∈ e) =
                          (Finset.univ.filter fun j : Fin 6 => j.1 < c ∧ (supp L c3 (ord j)).card ≠ 12 ∧
                          v ∉ supp L c3 (ord j) ∧ ¬ ∃ e ∈ N (ord j), v ∈ e) := by
                        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                        have hne : j.1 < c → ord j ≠ ord cF := fun hj h => by have := congrArg Fin.val (ord.injective h); dsimp [cF] at this; omega
                        constructor
                        · rintro ⟨h1, h2, h3, h4⟩; refine ⟨h1, h2, h3, ?_⟩; dsimp only [N'] at h4; rwa [if_neg (hne h1)] at h4
                        · rintro ⟨h1, h2, h3, h4⟩; refine ⟨h1, h2, h3, ?_⟩; dsimp only [N']; rwa [if_neg (hne h1)]
                      have hpart : (Finset.univ.filter fun j : Fin 6 => j.1 < c + 1 ∧ (supp L c3 (ord j)).card ≠ 12 ∧
                          v ∉ supp L c3 (ord j) ∧ ¬ ∃ e ∈ N' (ord j), v ∈ e) =
                          (Finset.univ.filter fun j : Fin 6 => j.1 < c ∧ (supp L c3 (ord j)).card ≠ 12 ∧
                          v ∉ supp L c3 (ord j) ∧ ¬ ∃ e ∈ N' (ord j), v ∈ e) ∪
                          (if v ∈ Vc \ mVerts M then {cF} else ∅) := by
                        ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
                        by_cases hvm : v ∈ Vc \ mVerts M
                        · rw [if_pos hvm, Finset.mem_singleton]
                          constructor
                          · rintro ⟨h1, h2, h3, h4⟩
                            by_cases hjlt : j.1 < c; exact Or.inl ⟨hjlt, h2, h3, h4⟩; exact Or.inr (Fin.ext (by dsimp [cF]; omega))
                          · rintro (⟨h1, h2, h3, h4⟩ | rfl)
                            · exact ⟨by omega, h2, h3, h4⟩
                            · refine ⟨Nat.lt_succ_self c, hs12, (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hvm).1).2, fun ⟨e, he, hve⟩ => ?_⟩
                              dsimp only [N'] at he; rw [if_pos rfl] at he
                              exact (Finset.mem_sdiff.mp hvm).2 (Finset.mem_biUnion.mpr ⟨e, he, hve⟩)
                        · rw [if_neg hvm]; simp only [Finset.notMem_empty, or_false]
                          constructor
                          · rintro ⟨h1, h2, h3, h4⟩
                            refine ⟨by
                              by_contra hge; have hjc : j = cF := Fin.ext (by dsimp [cF]; omega); subst hjc
                              apply hvm; refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h3⟩, fun hvM => ?_⟩
                              obtain ⟨e, heM, hve⟩ := Finset.mem_biUnion.mp hvM
                              exact h4 ⟨e, by dsimp only [N']; rw [if_pos rfl]; exact heM, hve⟩, h2, h3, h4⟩
                          · rintro ⟨h1, h2, h3, h4⟩; exact ⟨by omega, h2, h3, h4⟩
                      dsimp only [missBefore]; rw [hpart, hprev_eq]
                      split_ifs with hvm
                      · rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr (by simp [cF])), Finset.card_singleton]
                      · simp
                    have hdegR_le_prev : ∀ v, degR L N' v ≤ degR L N v := fun v => by
                      dsimp only [degR, remEdges]
                      refine Finset.card_le_card (Finset.filter_subset_filter _ (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) ?_))
                      intro e he; obtain ⟨x, _, hex⟩ := Finset.mem_biUnion.mp he
                      refine Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _, ?_⟩
                      dsimp only [N']; split_ifs with hx
                      · subst hx; rw [hzero cF le_rfl] at hex; exact (Finset.notMem_empty _ hex).elim
                      · exact hex
                    -- Check disjointness and sizes of Clo', S1lo', S2lo'!
                    have hunm1l_sub_S1 : unm1l ⊆ S1lo := Finset.sdiff_subset.trans (Finset.inter_subset_left.trans Finset.inter_subset_right)
                    have hunm2l_sub_S2 : unm2l ⊆ S2lo := Finset.sdiff_subset.trans (Finset.inter_subset_left.trans Finset.inter_subset_right)
                    have hunm3l_sub_M : unm3l ⊆ Mset L := fun v hv => (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp hv).1).1).1).1
                    have hClo'_M : Clo' ⊆ Mset L := Finset.union_subset hClo_M (hunm1l_sub_S1.trans hS1lo_M)
                    have hS1lo'_M : S1lo' ⊆ Mset L := by
                      dsimp only [S1lo']; split_ifs
                      · exact Finset.sdiff_subset.trans hS1lo_M
                      · exact Finset.union_subset (Finset.sdiff_subset.trans hS1lo_M) (hunm2l_sub_S2.trans hS2lo_M)
                    have hS2lo'_M : S2lo' ⊆ Mset L := by
                      dsimp only [S2lo']; split_ifs
                      · exact Finset.empty_subset _
                      · exact Finset.union_subset (Finset.sdiff_subset.trans hS2lo_M) hunm3l_sub_M
                      · exact Finset.union_subset (Finset.sdiff_subset.trans hS2lo_M) (Finset.empty_subset _)
                    have hdj'_C1 : Disjoint Clo' S1lo' := by
                      dsimp only [Clo', S1lo']; split_ifs
                      · exact Finset.disjoint_union_left.mpr ⟨Finset.disjoint_of_subset_right Finset.sdiff_subset hdj_C1, Finset.disjoint_sdiff⟩
                      · exact Finset.disjoint_union_left.mpr
                          ⟨Finset.disjoint_union_right.mpr ⟨Finset.disjoint_of_subset_right Finset.sdiff_subset hdj_C1, Finset.disjoint_of_subset_right hunm2l_sub_S2 hdj_C2⟩,
                           Finset.disjoint_union_right.mpr ⟨Finset.disjoint_sdiff, hdj_unm.2.2.2.2.2.2.2.2.2.2.2.2.1⟩⟩
                    have hdj'_C2 : Disjoint Clo' S2lo' := by
                      dsimp only [Clo', S2lo']; split_ifs
                      · exact Finset.disjoint_empty_right _
                      · exact Finset.disjoint_union_left.mpr
                          ⟨Finset.disjoint_union_right.mpr ⟨Finset.disjoint_of_subset_right Finset.sdiff_subset hdj_C2,
                             Finset.disjoint_right.mpr fun v hv3 hvC => (Finset.mem_sdiff.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp hv3).1).1).2 (Finset.mem_union_left _ (Finset.mem_union_left _ hvC))⟩,
                           Finset.disjoint_union_right.mpr ⟨Finset.disjoint_of_subset_left hunm1l_sub_S1 (Finset.disjoint_of_subset_right Finset.sdiff_subset hdj_12), hdj_unm.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩⟩
                      · exact Finset.disjoint_union_left.mpr
                          ⟨Finset.disjoint_union_right.mpr ⟨Finset.disjoint_of_subset_right Finset.sdiff_subset hdj_C2, Finset.disjoint_empty_right _⟩,
                           Finset.disjoint_union_right.mpr ⟨Finset.disjoint_of_subset_left hunm1l_sub_S1 (Finset.disjoint_of_subset_right Finset.sdiff_subset hdj_12), Finset.disjoint_empty_right _⟩⟩
                    have hdj'_12 : Disjoint S1lo' S2lo' := by
                      dsimp only [S1lo', S2lo']; split_ifs
                      · exact Finset.disjoint_empty_right _
                      · exact Finset.disjoint_union_left.mpr
                          ⟨Finset.disjoint_union_right.mpr ⟨Finset.disjoint_of_subset_left Finset.sdiff_subset (Finset.disjoint_of_subset_right Finset.sdiff_subset hdj_12),
                             Finset.disjoint_right.mpr fun v hv3 hvS1 => (Finset.mem_sdiff.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp hv3).1).1).2 (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mp hvS1).1))⟩,
                           Finset.disjoint_union_right.mpr ⟨Finset.disjoint_sdiff, hdj_unm.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩⟩
                      · exact Finset.disjoint_union_left.mpr
                          ⟨Finset.disjoint_union_right.mpr ⟨Finset.disjoint_of_subset_left Finset.sdiff_subset (Finset.disjoint_of_subset_right Finset.sdiff_subset hdj_12), Finset.disjoint_empty_right _⟩,
                           Finset.disjoint_union_right.mpr ⟨Finset.disjoint_sdiff, Finset.disjoint_empty_right _⟩⟩
                    -- Verify Mset miss invariant at c + 1!
                    have hClo_matched : ∀ v ∈ Mrem ∩ Clo, v ∉ Vc \ mVerts M := fun v hv hvm =>
                      (Finset.mem_sdiff.mp hvm).2 (hP0_matched (Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_right _ hv), (Finset.mem_sdiff.mp hvm).1⟩))
                    have hM_miss' : ∀ v ∈ Mset L, 8 ≤ degR L N' v →
                        missBefore N' (c + 1) v ≤ 3 ∧
                        (v ∈ Clo' → missBefore N' (c + 1) v = 3) ∧
                        (v ∈ S1lo' → missBefore N' (c + 1) v = 2) ∧
                        (v ∈ S2lo' → missBefore N' (c + 1) v = 1) ∧
                        (v ∉ Clo' → c + 1 < 6 → missBefore N' (c + 1) v ≤ 2) ∧
                        (v ∉ Clo' → v ∉ S1lo' → c + 1 < 5 → missBefore N' (c + 1) v ≤ 1) ∧
                        (v ∉ Clo' → v ∉ S1lo' → v ∉ S2lo' → c + 1 < 4 → missBefore N' (c + 1) v = 0) := by
                      intro v hvM hd8'
                      have hd8 : 8 ≤ degR L N v := hd8'.trans (hdegR_le_prev v)
                      have hvMrem : v ∈ Mrem := Finset.mem_filter.mpr ⟨hvM, hd8⟩
                      obtain ⟨hm_le3, hm_C, hm_1, hm_2, hm_nC, hm_n1, hm_n2⟩ := hM_miss v hvM hd8
                      rw [hmiss_succ v]
                      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                      · by_cases hvC : v ∈ Clo
                        · rw [if_neg (hClo_matched v (Finset.mem_inter.mpr ⟨hvMrem, hvC⟩))]; omega
                        · have := hm_nC hvC hc6; split_ifs <;> omega
                      · intro hvC'; rcases Finset.mem_union.mp hvC' with hvC | hv1u
                        · rw [if_neg (hClo_matched v (Finset.mem_inter.mpr ⟨hvMrem, hvC⟩))]; exact hm_C hvC
                        · have hvm : v ∈ Vc \ mVerts M := Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp (Finset.mem_sdiff.mp hv1u).1).2, (Finset.mem_sdiff.mp hv1u).2⟩
                          rw [if_pos hvm, hm_1 (hunm1l_sub_S1 hv1u)]
                      · intro hv1'; dsimp only [S1lo'] at hv1'
                        have hnot_u1 : v ∈ S1lo \ unm1l → v ∉ Vc \ mVerts M := fun h hvm =>
                          (Finset.mem_sdiff.mp h).2 (Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hvMrem, (Finset.mem_sdiff.mp h).1⟩, (Finset.mem_sdiff.mp hvm).1⟩, (Finset.mem_sdiff.mp hvm).2⟩)
                        split_ifs at hv1'
                        · rw [if_neg (hnot_u1 hv1')]; exact hm_1 (Finset.mem_sdiff.mp hv1').1
                        · rcases Finset.mem_union.mp hv1' with hs | hu2
                          · rw [if_neg (hnot_u1 hs)]; exact hm_1 (Finset.mem_sdiff.mp hs).1
                          · have hvm : v ∈ Vc \ mVerts M := Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp (Finset.mem_sdiff.mp hu2).1).2, (Finset.mem_sdiff.mp hu2).2⟩
                            rw [if_pos hvm, hm_2 (hunm2l_sub_S2 hu2)]
                      · intro hv2'; dsimp only [S2lo'] at hv2'
                        have hnot_u2 : v ∈ S2lo \ unm2l → v ∉ Vc \ mVerts M := fun h hvm =>
                          (Finset.mem_sdiff.mp h).2 (Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hvMrem, (Finset.mem_sdiff.mp h).1⟩, (Finset.mem_sdiff.mp hvm).1⟩, (Finset.mem_sdiff.mp hvm).2⟩)
                        split_ifs at hv2' with hc4 hc2
                        · exact (Finset.notMem_empty _ hv2').elim
                        · rcases Finset.mem_union.mp hv2' with hs | hu3
                          · rw [if_neg (hnot_u2 hs)]; exact hm_2 (Finset.mem_sdiff.mp hs).1
                          · have hvm : v ∈ Vc \ mVerts M := Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp (Finset.mem_sdiff.mp hu3).1).2, (Finset.mem_sdiff.mp hu3).2⟩
                            have hnot_all := (Finset.mem_sdiff.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp hu3).1).1).2
                            rw [if_pos hvm, hm_n2 (fun h => hnot_all (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
                              (fun h => hnot_all (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
                              (fun h => hnot_all (Finset.mem_union_right _ h)) (by omega)]
                        · rcases Finset.mem_union.mp hv2' with hs | hemp
                          · rw [if_neg (hnot_u2 hs)]; exact hm_2 (Finset.mem_sdiff.mp hs).1
                          · exact (Finset.notMem_empty _ hemp).elim
                      · intro hvnC' hc5
                        have hvnC : v ∉ Clo := fun h => hvnC' (Finset.mem_union_left _ h)
                        by_cases hv1 : v ∈ S1lo
                        · have hnotm : v ∉ Vc \ mVerts M := fun hvm =>
                            hvnC' (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hvMrem, hv1⟩, (Finset.mem_sdiff.mp hvm).1⟩, (Finset.mem_sdiff.mp hvm).2⟩))
                          rw [if_neg hnotm]; have := hm_1 hv1; omega
                        · have := hm_n1 hvnC hv1 (by omega); split_ifs <;> omega
                      · intro hvnC' hvn1' hc4
                        have hvnC : v ∉ Clo := fun h => hvnC' (Finset.mem_union_left _ h)
                        have hvn1 : v ∉ S1lo := fun hv1 => by
                          by_cases hvm : v ∈ Vc \ mVerts M
                          · exact hvnC' (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hvMrem, hv1⟩, (Finset.mem_sdiff.mp hvm).1⟩, (Finset.mem_sdiff.mp hvm).2⟩))
                          · apply hvn1'; dsimp only [S1lo']; rw [if_neg (by omega)]
                            exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hv1, fun h => hvm (Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp (Finset.mem_sdiff.mp h).1).2, (Finset.mem_sdiff.mp h).2⟩)⟩)
                        by_cases hv2 : v ∈ S2lo
                        · have hnotm : v ∉ Vc \ mVerts M := fun hvm => by
                            apply hvn1'; dsimp only [S1lo']; rw [if_neg (by omega)]
                            exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hvMrem, hv2⟩, (Finset.mem_sdiff.mp hvm).1⟩, (Finset.mem_sdiff.mp hvm).2⟩)
                          rw [if_neg hnotm]; have := hm_2 hv2; omega
                        · have := hm_n2 hvnC hvn1 hv2 (by omega); split_ifs <;> omega
                      · intro hvnC' hvn1' hvn2' hc3
                        have hvnC : v ∉ Clo := fun h => hvnC' (Finset.mem_union_left _ h)
                        have hvn1 : v ∉ S1lo := fun hv1 => by
                          by_cases hvm : v ∈ Vc \ mVerts M
                          · exact hvnC' (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hvMrem, hv1⟩, (Finset.mem_sdiff.mp hvm).1⟩, (Finset.mem_sdiff.mp hvm).2⟩))
                          · apply hvn1'; dsimp only [S1lo']; rw [if_neg (by omega)]
                            exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hv1, fun h => hvm (Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp (Finset.mem_sdiff.mp h).1).2, (Finset.mem_sdiff.mp h).2⟩)⟩)
                        have hvn2 : v ∉ S2lo := fun hv2 => by
                          by_cases hvm : v ∈ Vc \ mVerts M
                          · apply hvn1'; dsimp only [S1lo']; rw [if_neg (by omega)]
                            exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hvMrem, hv2⟩, (Finset.mem_sdiff.mp hvm).1⟩, (Finset.mem_sdiff.mp hvm).2⟩)
                          · apply hvn2'; dsimp only [S2lo']; rw [if_neg (by omega)]
                            exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hv2, fun h => hvm (Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp (Finset.mem_sdiff.mp h).1).2, (Finset.mem_sdiff.mp h).2⟩)⟩)
                        have hnotm : v ∉ Vc \ mVerts M := fun hvm => by
                          apply hvn2'; dsimp only [S2lo']; rw [if_neg (by omega), if_pos (by omega)]
                          refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hvMrem, ?_⟩, (Finset.mem_sdiff.mp hvm).1⟩, (Finset.mem_sdiff.mp hvm).2⟩)
                          simp [hvnC, hvn1, hvn2]
                        rw [if_neg hnotm, hm_n2 hvnC hvn1 hvn2 (by omega)]
                    -- Check V10 miss invariant at c + 1!
                    have hV10_succ : (∀ v ∈ V10 L, missBefore N' (c + 1) v ≤ 2) ∧
                        ((V10 L).filter fun v => missBefore N' (c + 1) v = 2).card = hv + q1v ∧
                        (c + 1 < 6 → ((V10 L).filter fun v => missBefore N' (c + 1) v = 1).card = (s1v - q1v) + q2v) ∧
                        (c + 1 < 5 → ((V10 L).filter fun v => missBefore N' (c + 1) v = 0).card ≤ s2v - q2v) := by
                      have hHv_matched : ∀ v ∈ Hv, v ∉ Vc \ mVerts M := fun v hv hvm =>
                        (Finset.mem_sdiff.mp hvm).2 (hP0_matched (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ hv, (Finset.mem_sdiff.mp hvm).1⟩))
                      refine ⟨fun v hv => ?_, ?_, fun hc5 => ?_, fun hc4 => ?_⟩
                      · rw [hmiss_succ v]; have hle := hV10_le2 v hv
                        split_ifs with hvm
                        · by_cases hm2 : missBefore N c v = 2
                          · exact (hHv_matched v (Finset.mem_filter.mpr ⟨hv, hm2⟩) hvm).elim
                          · omega
                        · omega
                      · have heq : (V10 L).filter (fun v => missBefore N' (c + 1) v = 2) = Hv ∪ unm1v := by
                          ext v; simp only [Finset.mem_filter, Finset.mem_union, Hv, S1v, unm1v, Finset.mem_sdiff, Finset.mem_inter]
                          rw [hmiss_succ v]
                          constructor
                          · intro ⟨hv10, hm⟩; split_ifs at hm with hvm
                            · exact Or.inr ⟨⟨⟨hv10, by omega⟩, (Finset.mem_sdiff.mp hvm).1⟩, (Finset.mem_sdiff.mp hvm).2⟩
                            · exact Or.inl ⟨hv10, by omega⟩
                          · rintro (⟨hv10, hm2⟩ | ⟨⟨⟨hv10, hm1⟩, hvVc⟩, hvnM⟩)
                            · refine ⟨hv10, ?_⟩; rw [if_neg (hHv_matched v (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr hv10, hm2⟩))]; omega
                            · refine ⟨hv10, ?_⟩; rw [if_pos (Finset.mem_sdiff.mpr ⟨hvVc, hvnM⟩)]; omega
                        rw [heq, Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun v h1 h2 => by
                          have := (Finset.mem_filter.mp h1).2
                          have := (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp h2).1).1).2; omega), hHv_c]
                      · have heq : (V10 L).filter (fun v => missBefore N' (c + 1) v = 1) = (S1v \ unm1v) ∪ unm2v := by
                          ext v; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter, S1v, unm1v, unm2v, S2vUse, if_pos (by omega : c ≤ 4), S2v]
                          rw [hmiss_succ v]
                          constructor
                          · intro ⟨hv10, hm⟩; split_ifs at hm with hvm
                            · exact Or.inr ⟨⟨⟨hv10, by omega⟩, (Finset.mem_sdiff.mp hvm).1⟩, (Finset.mem_sdiff.mp hvm).2⟩
                            · exact Or.inl ⟨⟨hv10, by omega⟩, fun h => hvm (Finset.mem_sdiff.mpr ⟨h.1.2, h.2⟩)⟩
                          · rintro (⟨⟨hv10, hm1⟩, hnot⟩ | ⟨⟨⟨hv10, hm0⟩, hvVc⟩, hvnM⟩)
                            · refine ⟨hv10, ?_⟩; rw [if_neg (fun hvm => hnot ⟨⟨⟨hv10, hm1⟩, (Finset.mem_sdiff.mp hvm).1⟩, (Finset.mem_sdiff.mp hvm).2⟩)]; omega
                            · refine ⟨hv10, ?_⟩; rw [if_pos (Finset.mem_sdiff.mpr ⟨hvVc, hvnM⟩)]; omega
                        have hsub1 : unm1v ⊆ S1v := Finset.sdiff_subset.trans Finset.inter_subset_left
                        have hdj_s : Disjoint (S1v \ unm1v) unm2v := Finset.disjoint_left.mpr fun v h1 h2 => by
                          have := (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1).1).2
                          have h := (Finset.mem_inter.mp (Finset.mem_sdiff.mp h2).1).1
                          dsimp only [S2vUse] at h; rw [if_pos (by omega)] at h
                          have := (Finset.mem_filter.mp h).2; omega
                        rw [heq, Finset.card_union_of_disjoint hdj_s, card_sdiff_sub hsub1, hS1v_eq]
                      · have hsub : (V10 L).filter (fun v => missBefore N' (c + 1) v = 0) ⊆ S2v \ unm2v := fun v hv => by
                          obtain ⟨hv10, hm0⟩ := Finset.mem_filter.mp hv
                          rw [hmiss_succ v] at hm0
                          have hnotm : v ∉ Vc \ mVerts M := fun h => by rw [if_pos h] at hm0; omega
                          rw [if_neg hnotm] at hm0
                          refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hv10, by omega⟩, fun h2 =>
                            hnotm (Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp (Finset.mem_sdiff.mp h2).1).2, (Finset.mem_sdiff.mp h2).2⟩)⟩
                        have hunm2_sub : unm2v ⊆ S2v := by
                          dsimp only [unm2v, S2vUse]; rw [if_pos (by omega)]
                          exact Finset.sdiff_subset.trans Finset.inter_subset_left
                        have h1 := Finset.card_le_card hsub
                        rw [card_sdiff_sub hunm2_sub] at h1
                        have h2 := hS2v_c (by omega); omega
                    -- Check u tracking update at c + 1!
                    have hmu_succ : (Finset.univ.filter fun j : Fin 6 => j.1 < c + 1 ∧ ¬ ∃ e ∈ N' (ord j), u ∈ e).card =
                        (Finset.univ.filter fun j : Fin 6 => j.1 < c ∧ ¬ ∃ e ∈ N (ord j), u ∈ e).card + qu := by
                      have hqu_iff : u ∈ Vc \ mVerts M ↔ qu = 1 := by
                        constructor
                        · intro hum
                          have hcu0 : cu = 0 := by
                            by_contra hpos
                            exact (Finset.mem_sdiff.mp hum).2 (hP0_matched (Finset.mem_inter.mpr
                              ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (by rw [if_pos (by omega)]; exact Finset.mem_singleton_self _)), (Finset.mem_sdiff.mp hum).1⟩))
                          have hs1u1 : s1u = 1 := by
                            by_cases h : uNeed6 = true; have := (hu_tr.1 h).2.1; omega
                            have := hu_tr.2 (Bool.eq_false_iff.mpr h); omega
                          have heq : unmU = {u} := by
                            ext v; simp only [unmU, U1, if_pos (by omega : s1u > 0), Finset.mem_sdiff, Finset.mem_inter, Finset.mem_singleton]
                            exact ⟨fun ⟨⟨h, _⟩, _⟩ => h, fun h => ⟨⟨h, h.symm ▸ (Finset.mem_sdiff.mp hum).1⟩, h.symm ▸ (Finset.mem_sdiff.mp hum).2⟩⟩
                          dsimp only [qu]; rw [heq, Finset.card_singleton]
                        · intro hq1
                          obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < unmU.card)
                          have hvu : v = u := by
                            have h := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hv).1).1
                            dsimp only [U1] at h; split_ifs at h; exact Finset.mem_singleton.mp h; exact (Finset.notMem_empty _ h).elim
                          exact hvu ▸ Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp (Finset.mem_sdiff.mp hv).1).2, (Finset.mem_sdiff.mp hv).2⟩
                      have hprev_eq : (Finset.univ.filter fun j : Fin 6 => j.1 < c ∧ ¬ ∃ e ∈ N' (ord j), u ∈ e) =
                          (Finset.univ.filter fun j : Fin 6 => j.1 < c ∧ ¬ ∃ e ∈ N (ord j), u ∈ e) := by
                        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                        have hne : j.1 < c → ord j ≠ ord cF := fun hj h => by have := congrArg Fin.val (ord.injective h); dsimp [cF] at this; omega
                        exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by dsimp only [N'] at h2; rwa [if_neg (hne h1)] at h2⟩,
                          fun ⟨h1, h2⟩ => ⟨h1, by dsimp only [N']; rwa [if_neg (hne h1)]⟩⟩
                      have hpart : (Finset.univ.filter fun j : Fin 6 => j.1 < c + 1 ∧ ¬ ∃ e ∈ N' (ord j), u ∈ e) =
                          (Finset.univ.filter fun j : Fin 6 => j.1 < c ∧ ¬ ∃ e ∈ N' (ord j), u ∈ e) ∪
                          (if u ∈ Vc \ mVerts M then {cF} else ∅) := by
                        ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
                        by_cases hum : u ∈ Vc \ mVerts M
                        · rw [if_pos hum, Finset.mem_singleton]
                          exact ⟨fun ⟨h1, h2⟩ => if hlt : j.1 < c then Or.inl ⟨hlt, h2⟩ else Or.inr (Fin.ext (by dsimp [cF]; omega)),
                            fun h => h.elim (fun ⟨h1, h2⟩ => ⟨by omega, h2⟩) (fun h => h ▸ ⟨Nat.lt_succ_self c, fun ⟨e, he, hue⟩ => by
                              dsimp only [N'] at he; rw [if_pos rfl] at he; exact (Finset.mem_sdiff.mp hum).2 (Finset.mem_biUnion.mpr ⟨e, he, hue⟩)⟩)⟩
                        · rw [if_neg hum]; simp only [Finset.notMem_empty, or_false]
                          exact ⟨fun ⟨h1, h2⟩ => ⟨by
                              by_contra hge; have hjc : j = cF := Fin.ext (by dsimp [cF]; omega); subst hjc
                              apply hum; refine Finset.mem_sdiff.mpr ⟨huVc, fun huM => ?_⟩
                              obtain ⟨e, heM, hue⟩ := Finset.mem_biUnion.mp huM
                              exact h2 ⟨e, by dsimp only [N']; rw [if_pos rfl]; exact heM, hue⟩, h2⟩,
                            fun ⟨h1, h2⟩ => ⟨by omega, h2⟩⟩
                      rw [hpart, hprev_eq]
                      by_cases hum : u ∈ Vc \ mVerts M
                      · rw [if_pos hum, Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr (by simp [cF])), Finset.card_singleton, hqu_iff.mp hum]
                      · have hq0 : qu = 0 := by
                          have hle1 : qu ≤ 1 := by
                            have : qu ≤ ({u} : Finset (Fin 13)).card := Finset.card_le_card fun v hv => by
                              have h := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hv).1).1
                              dsimp only [U1] at h; split_ifs at h; exact h; exact (Finset.notMem_empty _ h).elim
                            simpa using this
                          by_contra hne; exact hum (hqu_iff.mpr (by omega))
                        rw [if_neg hum, Finset.union_empty, hq0, add_zero]
                    -- Check cardinalities of Clo', S1lo', S2lo' against ns!
                    have hClo'_c : Clo'.card = cl + q1l := by
                      dsimp only [Clo']; rw [Finset.card_union_of_disjoint (Finset.disjoint_of_subset_right hunm1l_sub_S1 hdj_C1), hClo_c]
                    have hS1lo'_c : S1lo'.card = if c ≥ 4 then s1l - q1l else (s1l - q1l) + q2l := by
                      dsimp only [S1lo']; split_ifs
                      · rw [card_sdiff_sub hunm1l_sub_S1, hS1lo_c]
                      · rw [Finset.card_union_of_disjoint (Finset.disjoint_of_subset_left Finset.sdiff_subset (Finset.disjoint_of_subset_right hunm2l_sub_S2 hdj_12)),
                          card_sdiff_sub hunm1l_sub_S1, hS1lo_c]
                    have hS2lo'_c : c + 1 < 4 → S2lo'.card ≤ (s2l - q2l) + q3l := fun hc3 => by
                      dsimp only [S2lo']; rw [if_neg (by omega), if_pos (by omega)]
                      have hdj : Disjoint (S2lo \ unm2l) unm3l := Finset.disjoint_right.mpr fun v hv3 hv2 =>
                        (Finset.mem_sdiff.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp hv3).1).1).2 (Finset.mem_union_right _ (Finset.mem_sdiff.mp hv2).1)
                      rw [Finset.card_union_of_disjoint hdj, card_sdiff_sub hunm2l_sub_S2]
                      have h1 := hS2lo_c (by omega)
                      have h2 : q3l_real ≤ q3l := by dsimp only [q3l]; rw [if_pos (by omega)]; omega
                      omega
                    -- Assemble Inv (c + 1) N' Clo' S1lo' S2lo' ns!
                    dsimp only [ns]
                    by_cases hc4 : c ≥ 4
                    · rw [if_pos hc4]
                      refine ⟨hC', hzero', hClo'_M, hS1lo'_M, hS2lo'_M, hdj'_C1, hdj'_C2, hdj'_12, hM_miss',
                        hClo'_c, by rw [hS1lo'_c, if_pos hc4], fun h => by omega,
                        hV10_succ.1, hV10_succ.2.1, hV10_succ.2.2.1, fun h => by omega,
                        ⟨fun ht => by rw [hmu_succ]; have := hu_tr.1 ht; have hq0 : qu = 0 := (by omega); omega,
                         fun hf => by rw [hmu_succ]; have := hu_tr.2 hf; have := hH_next; simp [hf] at this; omega⟩,
                        hH_next⟩
                    · rw [if_neg hc4]
                      refine ⟨hC', hzero', hClo'_M, hS1lo'_M, hS2lo'_M, hdj'_C1, hdj'_C2, hdj'_12, hM_miss',
                        hClo'_c, by rw [hS1lo'_c, if_neg hc4], hS2lo'_c,
                        hV10_succ.1, hV10_succ.2.1, hV10_succ.2.2.1, hV10_succ.2.2.2,
                        ⟨fun ht => by rw [hmu_succ]; have := hu_tr.1 ht; have hq0 : qu = 0 := (by omega); omega,
                         fun hf => by rw [hmu_succ]; have := hu_tr.2 hf; have := hH_next; simp [hf] at this; omega⟩,
                        hH_next⟩
  -- Initial state at c = 0:
  have hinit : Inv 0 (fun _ => ∅) ∅ ∅ ∅ (if uNeed6 then 1 else 0, 0, if uNeed6 then 0 else 1, 0, 0, 0, 0, maxV10Both prof) := by
    refine ⟨⟨fun _ => Finset.empty_subset _, fun _ _ h => (Finset.notMem_empty _ h).elim,
      fun _ _ h => (Finset.notMem_empty _ h).elim, fun _ _ _ => Finset.disjoint_empty_left _⟩,
      fun _ _ => rfl, Finset.empty_subset _, Finset.empty_subset _, Finset.empty_subset _,
      Finset.disjoint_empty_left _, Finset.disjoint_empty_left _, Finset.disjoint_empty_left _,
      fun _ _ _ => ⟨by simp [missBefore], fun h => (Finset.notMem_empty _ h).elim, fun h => (Finset.notMem_empty _ h).elim,
        fun h => (Finset.notMem_empty _ h).elim, fun _ _ => by simp [missBefore],
        fun _ _ _ => by simp [missBefore], fun _ _ _ _ => by simp [missBefore]⟩,
      rfl, rfl, fun _ => Nat.zero_le _,
      fun _ _ => by simp [missBefore],
      by simp [missBefore], fun _ => by simp [missBefore],
      fun _ => by
        have heq : (V10 L).filter (fun v => missBefore (fun _ => ∅) 0 v = 0) = V10 L := by
          ext v; simp [missBefore]
        rw [heq]; exact card_V10_le_maxV10Both L hsize hlin hcov hle5 hW12 hno5 c3 hc3 ord,
      ⟨fun ht => by simp [ht], fun hf => by simp [hf]⟩,
      by cases uNeed6 <;> simp⟩
  have hrun0 : runAggLoop s0 has5 uNeed6 s1lFirst (prof.drop 0) 0 (nbOf 0)
      [(if uNeed6 then 1 else 0, 0, if uNeed6 then 0 else 1, 0, 0, 0, 0, maxV10Both prof)] = true := by
    have hnb0 : nbOf 0 = 0 := by simp [nbOf]
    rw [List.drop_zero, hnb0]
    dsimp only [runAgg] at hok
    change runAggLoop s0 has5 (@decide (s0 ≤ 11) (Nat.decLe s0 11)) s1lFirst prof 0 0
      [(if s0 ≤ 11 then 1 else 0, 0, if s0 ≤ 11 then 0 else 1, 0, 0, 0, 0, maxV10Both prof)] = true at hok
    by_cases h11 : s0 ≤ 11
    · have huT : uNeed6 = true := by simp [uNeed6, h11]
      have hdT : @decide (s0 ≤ 11) (Nat.decLe s0 11) = true := by simp [h11]
      rw [if_pos h11, if_pos h11, hdT] at hok
      rw [huT, if_pos rfl, if_pos rfl]; exact hok
    · have huF : uNeed6 = false := by simp [uNeed6, h11]
      have hdF : @decide (s0 ≤ 11) (Nat.decLe s0 11) = false := by simp [h11]
      rw [if_neg h11, if_neg h11, hdF] at hok
      rw [huF, if_neg Bool.false_ne_true, if_neg Bool.false_ne_true]; exact hok
  obtain ⟨N, Clo, S1lo, S2lo, ⟨cu, cl, s1u, s1l, s2l, hv, s1v, s2v⟩, hinv6⟩ :=
    hloop 0 (by omega) _ hrun0 ⟨_, _, _, _, _, List.mem_cons_self .., hinit⟩
  obtain ⟨hC, _, _, _, _, _, _, _, hM_miss, _, _, _, hV10_le2, hHv_c, _, _, hu_tr, hH_bd⟩ := hinv6
  -- Extract final (Compat, degR ≤ 7, |Hset| ≤ 1, hu_cond) from Inv 6!
  have hfree_eq_missW : ∀ v ∈ Wset L, (freeCols L c3 N v).card = missBefore N 6 v := fun v hvW => by
    dsimp only [freeCols, usedCols, missBefore]
    refine Finset.card_bij (fun x _ => ord.symm x) (fun x hx => ?_) (fun _ _ _ _ h => ord.symm.injective h) (fun j hj => ?_)
    · obtain ⟨_, hnotU⟩ := Finset.mem_sdiff.mp hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hnotU
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (ord.symm x).2, fun h12 => ?_,
        by rw [Equiv.apply_symm_apply]; exact hnotU.1, by rw [Equiv.apply_symm_apply]; exact hnotU.2⟩
      have hsupW : supp L c3 (ord (ord.symm x)) = Wset L :=
        Finset.eq_of_subset_of_card_le (supp_subset_W L c3 _) (by omega)
      rw [Equiv.apply_symm_apply] at hsupW
      exact hnotU.1 (hsupW.symm ▸ hvW)
    · obtain ⟨_, _, _, hns, hne⟩ := Finset.mem_filter.mp hj
      exact ⟨ord j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_or]; exact ⟨hns, hne⟩⟩, Equiv.symm_apply_apply ord j⟩
  have hdegR_u_eq : degR L N u = 6 + (Finset.univ.filter fun j : Fin 6 => j.1 < 6 ∧ ¬ ∃ e ∈ N (ord j), u ∈ e).card := by
    have h1 := degR_add_hits L c3 N hC u
    have h2 := deg2_not_mem_W L hsize hlin hcov hu_notW
    have hhits_eq : hitsN N u + (Finset.univ.filter fun j : Fin 6 => j.1 < 6 ∧ ¬ ∃ e ∈ N (ord j), u ∈ e).card = 6 := by
      have hbij : hitsN N u = (Finset.univ.filter fun j : Fin 6 => ∃ e ∈ N (ord j), u ∈ e).card :=
        Finset.card_bij (fun x _ => ord.symm x) (fun x hx => by
          obtain ⟨_, e, he, hue⟩ := Finset.mem_filter.mp hx
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, by rwa [Equiv.apply_symm_apply], hue⟩)
          (fun _ _ _ _ h => ord.symm.injective h)
          (fun j hj => ⟨ord j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, Equiv.symm_apply_apply ord j⟩)
      rw [hbij]
      have hsp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 6))) (p := fun j => ∃ e ∈ N (ord j), u ∈ e)
      rw [Finset.card_univ, Fintype.card_fin] at hsp
      have heq : (Finset.univ.filter fun j : Fin 6 => j.1 < 6 ∧ ¬ ∃ e ∈ N (ord j), u ∈ e) =
          Finset.univ.filter fun j : Fin 6 => ¬ ∃ e ∈ N (ord j), u ∈ e := by
        ext j; simp
      rw [heq]; exact hsp
    omega
  have hdegR_le7 : ∀ v : Fin 13, degR L N v ≤ 7 := fun v => by
    by_cases hvu : v = u
    · subst v; rw [hdegR_u_eq]
      by_cases huN : uNeed6 = true; have := (hu_tr.1 huN).1; omega
      have := (hu_tr.2 (Bool.eq_false_iff.mpr huN)).1; omega
    · have hvW : v ∈ Wset L := by
        obtain ⟨u', _, hu's⟩ := exists_unique_not_mem_W L hW12
        have hu'eq : u' = u := (Finset.mem_singleton.mp (hu's ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu_notW⟩)).symm
        by_contra hnotW
        exact hvu (Finset.mem_singleton.mp (hu'eq ▸ hu's ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotW⟩))
      have hid := degR_exact_identity L hsize hlin hcov c3 hc3 N hC v
      rw [hfree_eq_missW v hvW] at hid
      by_cases hv10 : v ∈ V10 L
      · have hw1 : 1 ≤ wVert L v := (tVert_pos_of_mem_W L hvW).trans (tVert_le_wVert L v)
        have hm2 := hV10_le2 v hv10; omega
      · by_cases hvM : v ∈ Mset L
        · by_contra hgt; push Not at hgt
          have hm3 := (hM_miss v hvM hgt).1
          have hw2 : 2 ≤ wVert L v := by
            have hsum := deg2_add_sum_L3 L hsize hlin hcov v
            have hd9 : deg2 L v ≤ 9 := by
              rcases Finset.mem_union.mp hvM with h | h <;> have := (Finset.mem_filter.mp h).2 <;> omega
            have h1 : ∑ b ∈ (L3 L).filter (fun b => v ∈ b), (b.card - 1) = wVert L v + tVert L v := by
              dsimp only [wVert, tVert]
              rw [show ((L3 L).filter fun b => v ∈ b).card = ∑ _b ∈ (L3 L).filter (fun b => v ∈ b), 1 by simp,
                ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun b hb => by have := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2; omega
            have htw := tVert_le_wVert L v; omega
          omega
        · have hd7 : deg2 L v ≤ 7 := by
            have hsum := deg2_add_sum_L3 L hsize hlin hcov v
            have hpos := tVert_pos_of_mem_W L hvW
            obtain ⟨b, hb⟩ := Finset.card_pos.mp hpos
            have hb3 : 3 ≤ b.card := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
            have hge2 : 2 ≤ ∑ x ∈ (L3 L).filter (fun x => v ∈ x), (x.card - 1) :=
              le_trans (by omega) (Finset.single_le_sum (f := fun x : Finset (Fin 13) => x.card - 1) (fun _ _ => Nat.zero_le _) hb)
            have hne10 : deg2 L v ≠ 10 := fun h => hv10 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            have hne9 : deg2 L v ≠ 9 := fun h => hvM (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
            have hne8 : deg2 L v ≠ 8 := fun h => hvM (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
            omega
          have := degR_add_hits L c3 N hC v; omega
  have hH_le1 : (Hset L c3 N).card ≤ 1 := by
    have hsub : Hset L c3 N ⊆ ((V10 L).filter fun v => missBefore N 6 v = 2) ∪
        (if uNeed6 then ∅ else if cu = 1 then {u} else ∅) := fun v hv => by
      obtain ⟨hvT7, hfr2⟩ := Finset.mem_filter.mp hv
      have hd7 : degR L N v = 7 := (Finset.mem_filter.mp hvT7).2
      by_cases hvu : v = u
      · subst v; refine Finset.mem_union_right _ ?_
        by_cases huN : uNeed6 = true
        · exfalso; have := (hu_tr.1 huN).1; omega
        · have huNf : uNeed6 = false := Bool.eq_false_iff.mpr huN
          have hmu1 : (Finset.univ.filter fun j : Fin 6 => j.1 < 6 ∧ ¬ ∃ e ∈ N (ord j), u ∈ e).card = 1 := by omega
          have hcu1 : cu = 1 := by have := hu_tr.2 huNf; omega
          simp [huNf, hcu1]
      · refine Finset.mem_union_left _ ?_
        have hvW : v ∈ Wset L := by
          obtain ⟨u', _, hu's⟩ := exists_unique_not_mem_W L hW12
          have hu'eq : u' = u := (Finset.mem_singleton.mp (hu's ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu_notW⟩)).symm
          by_contra hnotW
          exact hvu (Finset.mem_singleton.mp (hu'eq ▸ hu's ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotW⟩))
        have hid := degR_exact_identity L hsize hlin hcov c3 hc3 N hC v
        rw [hfree_eq_missW v hvW] at hid hfr2
        have hw1 : wVert L v = 1 := by
          have := tVert_pos_of_mem_W L hvW; have := tVert_le_wVert L v; omega
        have ht1 : tVert L v = 1 := by have := tVert_pos_of_mem_W L hvW; have := tVert_le_wVert L v; omega
        have hd10 : deg2 L v = 10 := by
          have hsum := deg2_add_sum_L3 L hsize hlin hcov v
          have h1 : ∑ b ∈ (L3 L).filter (fun b => v ∈ b), (b.card - 1) = wVert L v + tVert L v := by
            dsimp only [wVert, tVert]
            rw [show ((L3 L).filter fun b => v ∈ b).card = ∑ _b ∈ (L3 L).filter (fun b => v ∈ b), 1 by simp,
              ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun b hb => by have := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2; omega
          omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd10⟩, by omega⟩
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2 : (if uNeed6 then (∅ : Finset (Fin 13)) else if cu = 1 then {u} else ∅).card ≤ if uNeed6 then 0 else cu := by
      split_ifs <;> simp <;> omega
    omega
  have hu_cond : u ∈ T7 L N → (Finset.univ.filter fun c : Fin 6 => 4 ≤ (supp L c3 c).card).card ≤ 3 := fun huT7 => by
    have hd7 : degR L N u = 7 := (Finset.mem_filter.mp huT7).2
    have huNf : uNeed6 = false := by
      by_contra hne; have ht : uNeed6 = true := Bool.eq_true_of_not_eq_false hne
      have := (hu_tr.1 ht).1; omega
    have hs012 : (supp L c3 (ord 0)).card = 12 := by
      have := hs_le12 0; dsimp only [uNeed6] at huNf; rw [decide_eq_false_iff_not] at huNf; omega
    exact card_s_ge4_le3_of_s12 L hsize hlin hcov h55 hle5 hW12 hno5 c3 hc3 hs012
  exact ⟨N, hC, hdegR_le7, hH_le1, hu_cond⟩

theorem solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R2_H1_R1.H1 := by
  intro L _L3 _L2 _W hsize hlin hcov h55 _ _ hle5 hW12 u hu_notW hno5 c3 _supp hc3 hmax hnotHard
  obtain ⟨ord, hprof_eq, hord_dec⟩ := exists_desc_equiv (fun c : Fin 6 => (supp L c3 c).card)
  set prof := List.ofFn fun i : Fin 6 => (supp L c3 (ord i)).card
  have hprof_feas : prof ∈ allFeasibleProfs := by
    refine mem_allFeasibleProfs prof List.length_ofFn (fun x hx => ?_) ?_ ?_
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
      exact supp_card_bounds L hW12 hno5 c3 hc3 (ord i)
    · dsimp only [prof]; change List.Pairwise (· ≥ ·) (List.ofFn ((fun c => (supp L c3 c).card) ∘ ord))
      rw [hprof_eq]; exact (sortNatDesc_perm_sorted _).2
    · have hsum : (prof.map minCost6).sum = ∑ c : Fin 6, minCost6 (supp L c3 c).card := by
        dsimp only [prof]; rw [List.map_ofFn, List.sum_ofFn]
        exact Equiv.sum_comp ord (fun c => minCost6 (supp L c3 c).card)
      rw [hsum]
      exact (Finset.sum_le_sum fun c _ => (color_table_bounds L hle5 hW12 hno5 c3 hc3 c).1).trans
        (sum_colorCost_le_23 L hsize hlin hcov h55 c3)
  have hprof_53 : prof ∈ aggProfs53 := by
    refine List.mem_filter.mpr ⟨hprof_feas, ?_⟩
    cases h : hardProfs5.elem prof with
    | false => rfl
    | true => exact (hnotHard ⟨ord, List.mem_of_elem_eq_true h⟩).elim
  have hok_or := List.all_eq_true.mp agg53_ok prof hprof_53
  rcases Bool.or_eq_true_iff.mp hok_or with hokF | hokT
  · exact agg_sound L hsize hlin hcov h55 hle5 hW12 u hu_notW hno5 c3 hc3 hmax ord hord_dec false hokF
  · exact agg_sound L hsize hlin hcov h55 hle5 hW12 u hu_notW hno5 c3 hc3 hmax ord hord_dec true hokT

end

end E19N13H3H1Agg

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R2_H1_R1.H1 :=
  E19N13H3H1Agg.solution
