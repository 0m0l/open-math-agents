import OMAReductions.R_srs_aaa_babb_R1
import Mathlib.Data.Finset.Max

/-!
# Proof of srs-aaa-babb.R1.H1 (All-Width Low-Multiplicity Exclusion)

Proves `OMA.R_srs_aaa_babb_R1.H1`: no normalized `1000`-first-return `R3` cycle
of any width `m >= 5` has every site firing a multiple of `3` times with at most
`6` firings per site (`forall j, f_j <= 6`).

Method: right-to-left circular cut-history automaton at multiplicity cap `6`.
For each cut `k`, `cutWord pos k p` records the cyclic chronological sequence of
firings at `{k + 1 (label 2), k (label 1), k - 1 (label 0, when k >= 1)}`.
- At the rightmost active site `R`, `cutWord pos (R + 1) p` is `[0, 0, 0]` or
  `[0, 0, 0, 0, 0, 0]`, both belonging to the 119-state canonical set `S119`.
- Tracking gap `k + 1` between consecutive `{k, k + 1}` firings establishes
  `SegMatch` between rotated cuts `k + 1` and `k`, which preserves membership
  (up to cyclic rotation) in `S119` whenever `f_{k - 1} <= 6`.
- Descending from `k = R + 1` to `k = 0` places `cutWord pos 0 p` in `S119` up
  to cyclic rotation, contradicting `count 0 = 0` and `count 2 = f_1 > 0`,
  since every state in `S119` with `count 0 = 0` has `count 2 = 0`.
-/

namespace SRS_R1_H1

private def CycEq (u v : List Nat) : Prop :=
  ∃ a b, u = a ++ b ∧ v = b ++ a

private lemma cycEq_refl (u : List Nat) : CycEq u u :=
  ⟨[], u, rfl, by simp⟩

private lemma cycEq_symm {u v : List Nat} (h : CycEq u v) : CycEq v u := by
  rcases h with ⟨a, b, hu, hv⟩
  exact ⟨b, a, hv, hu⟩

private lemma cycEq_trans {u v w : List Nat} (h1 : CycEq u v) (h2 : CycEq v w) : CycEq u w := by
  rcases h1 with ⟨a, b, rfl, hv1⟩
  rcases h2 with ⟨c, d, hv2, rfl⟩
  have hba : b ++ a = c ++ d := hv1.symm.trans hv2
  rcases List.append_eq_append_iff.mp hba with ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩
  · exact ⟨x, d ++ b, by simp [List.append_assoc], by simp [List.append_assoc]⟩
  · exact ⟨a ++ c, x, by simp [List.append_assoc], by simp [List.append_assoc]⟩

private lemma cycEq_count {u v : List Nat} (h : CycEq u v) (x : Nat) :
    u.count x = v.count x := by
  rcases h with ⟨a, b, rfl, rfl⟩
  simp only [List.count_append]
  omega

private lemma cycEq_drop_take (s : List Nat) (r : Nat) :
    CycEq s (s.drop r ++ s.take r) :=
  ⟨s.take r, s.drop r, (List.take_append_drop r s).symm, rfl⟩

private inductive SegMatch : List Nat → List Nat → Prop
  | nil : SegMatch [] []
  | step (z m l : Nat) (u v : List Nat) :
      l < 2 → (z + m) % 3 = l → SegMatch u v →
      SegMatch (List.replicate z 2 ++ l :: u) (List.replicate m 0 ++ (l + 1) :: v)

private lemma segMatch_append {u1 v1 u2 v2 : List Nat}
    (h1 : SegMatch u1 v1) (h2 : SegMatch u2 v2) :
    SegMatch (u1 ++ u2) (v1 ++ v2) := by
  induction h1 with
  | nil => exact h2
  | step z m l u v hl hmod _ ih =>
    simp only [List.append_assoc, List.cons_append]
    exact SegMatch.step z m l (u ++ u2) (v ++ v2) hl hmod ih

private lemma segMatch_split : ∀ {u v a b : List Nat},
    SegMatch u v → u = a ++ b → (∀ x, a.getLast? = some x → x < 2) →
    ∃ v1 v2, v = v1 ++ v2 ∧ SegMatch a v1 ∧ SegMatch b v2 := by
  intro u v a b hsm
  induction hsm generalizing a b with
  | nil =>
    intro heq _
    have hab : a = [] ∧ b = [] := List.append_eq_nil_iff.mp heq.symm
    exact ⟨[], [], rfl, hab.1 ▸ SegMatch.nil, hab.2 ▸ SegMatch.nil⟩
  | step z m l u' v' hl hmod hsm' ih =>
    intro heq ha_last
    cases ha : a with
    | nil =>
      rw [ha, List.nil_append] at heq
      exact ⟨[], List.replicate m 0 ++ (l + 1) :: v', rfl, SegMatch.nil,
        heq ▸ SegMatch.step z m l u' v' hl hmod hsm'⟩
    | cons a0 as =>
      rw [← ha]
      have hane : a ≠ [] := by rw [ha]; simp
      have hlen_gt : z < a.length := by
        by_contra hle
        have hle' : a.length ≤ z := by omega
        have hlt_a : a.length - 1 < a.length := by
          have : 0 < a.length := List.length_pos_of_ne_nil hane
          omega
        have hget_last : a[a.length - 1]'hlt_a = a.getLast hane := (List.getLast_eq_getElem hane).symm
        have hget_ab : (a ++ b)[a.length - 1]'(by simp; omega) = a[a.length - 1]'hlt_a :=
          List.getElem_append_left hlt_a
        have hget_rep : (List.replicate z 2 ++ l :: u')[a.length - 1]'(by rw [heq]; simp; omega) = 2 := by
          rw [List.getElem_append_left (by simp; omega)]
          simp only [List.getElem_replicate]
        have hval2 : a.getLast hane = 2 := by
          rw [← hget_last, ← hget_ab]
          have : (a ++ b)[a.length - 1]'(by simp; omega) =
              (List.replicate z 2 ++ l :: u')[a.length - 1]'(by rw [heq]; simp; omega) := by
            simp only [heq]
          rw [this, hget_rep]
        have hlt2 : a.getLast hane < 2 := ha_last (a.getLast hane) (List.getLast?_eq_some_getLast hane)
        omega
      have htake : a.take (z + 1) = List.replicate z 2 ++ [l] := by
        have h1 : (a ++ b).take (z + 1) = a.take (z + 1) := by
          rw [List.take_append_of_le_length (by omega)]
        rw [← h1, ← heq]
        have : List.replicate z 2 ++ l :: u' = (List.replicate z 2 ++ [l]) ++ u' := by
          simp [List.append_assoc]
        rw [this, List.take_left' (by simp)]
      have ha_eq : a = List.replicate z 2 ++ l :: a.drop (z + 1) := by
        have htd := (List.take_append_drop (z + 1) a).symm
        rw [htake] at htd
        simpa [List.append_assoc] using htd
      have hu'_eq : u' = a.drop (z + 1) ++ b := by
        rw [ha_eq] at heq
        simp only [List.append_assoc, List.cons_append] at heq
        have h1 := List.append_cancel_left heq
        exact (List.cons.inj h1).2
      have hdrop_last : ∀ x, (a.drop (z + 1)).getLast? = some x → x < 2 := by
        intro x hx
        have hne_d : a.drop (z + 1) ≠ [] := by
          intro hem; rw [hem] at hx; simp at hx
        have heq_l : a.getLast? = (a.drop (z + 1)).getLast? := by
          have ha_app : a = (List.replicate z 2 ++ [l]) ++ a.drop (z + 1) := by
            simpa [List.append_assoc] using ha_eq
          conv_lhs => rw [ha_app]
          exact List.getLast?_append_of_ne_nil (List.replicate z 2 ++ [l]) hne_d
        exact ha_last x (heq_l.trans hx)
      rcases ih hu'_eq hdrop_last with ⟨v1', v2, hv', hsm1, hsm2⟩
      refine ⟨List.replicate m 0 ++ (l + 1) :: v1', v2, ?_, ?_, hsm2⟩
      · rw [hv']; simp [List.append_assoc]
      · rw [ha_eq]
        exact SegMatch.step z m l (a.drop (z + 1)) v1' hl hmod hsm1

private lemma segMatch_cyc_align {u v s : List Nat}
    (hsm : SegMatch u v) (hcyc : CycEq u s) (hs_last : ∀ x, s.getLast? = some x → x < 2) :
    ∃ v', CycEq v v' ∧ SegMatch s v' := by
  rcases hcyc with ⟨a, b, rfl, rfl⟩
  have ha_last : ∀ x, a.getLast? = some x → x < 2 := by
    intro x hx
    have hane : a ≠ [] := by intro h; rw [h] at hx; simp at hx
    have hba : (b ++ a).getLast? = a.getLast? := List.getLast?_append_of_ne_nil b hane
    exact hs_last x (hba.trans hx)
  rcases segMatch_split hsm rfl ha_last with ⟨v1, v2, rfl, h1, h2⟩
  exact ⟨v2 ++ v1, ⟨v1, v2, rfl, rfl⟩, segMatch_append h2 h1⟩

private def parseSegsAux (z : Nat) : List Nat → Option (List (Nat × Nat))
  | [] => if z = 0 then some [] else none
  | x :: xs =>
      if x = 2 then parseSegsAux (z + 1) xs
      else if x < 2 then (parseSegsAux 0 xs).map (fun rest => (z, x) :: rest)
      else none

private lemma parseSegsAux_replicate2 (z k : Nat) (xs : List Nat) :
    parseSegsAux z (List.replicate k 2 ++ xs) = parseSegsAux (z + k) xs := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, parseSegsAux, ↓reduceIte]
    rw [ih (z + 1)]
    have : z + 1 + k = z + (k + 1) := by omega
    rw [this]

private def genFromSegs : List (Nat × Nat) → Nat → List (List Nat)
  | [], _ => [[]]
  | (z, l) :: rest, budget =>
      let m0 := (l + 3 - z % 3) % 3
      (List.range (budget / 3 + 1)).flatMap fun q =>
        let m := m0 + 3 * q
        if m ≤ budget then
          (genFromSegs rest (budget - m)).map (fun v => List.replicate m 0 ++ (l + 1) :: v)
        else []

private lemma segMatch_mem_genFromSegs {u v : List Nat} (h : SegMatch u v) :
    ∀ budget, v.count 0 ≤ budget →
    ∃ segs, parseSegsAux 0 u = some segs ∧ v ∈ genFromSegs segs budget := by
  induction h with
  | nil =>
    intro budget _
    exact ⟨[], rfl, by simp [genFromSegs]⟩
  | step z m l u' v' hl hmod _ ih =>
    intro budget hcnt
    have hcnt_eq : (List.replicate m 0 ++ (l + 1) :: v').count 0 = m + v'.count 0 := by
      simp only [List.count_append, List.count_replicate_self, List.count_cons, beq_iff_eq,
        Nat.succ_ne_zero, ↓reduceIte, Nat.add_zero]
    rw [hcnt_eq] at hcnt
    rcases ih (budget - m) (by omega) with ⟨rest, hparse, hmem⟩
    refine ⟨(z, l) :: rest, ?_, ?_⟩
    · rw [parseSegsAux_replicate2, Nat.zero_add]
      have hne2 : l ≠ 2 := by omega
      simp only [parseSegsAux, hne2, hl, ↓reduceIte, hparse, Option.map_some]
    · simp only [genFromSegs, List.mem_flatMap, List.mem_range]
      let m0 : Nat := (l + 3 - z % 3) % 3
      have hm0_le : m0 ≤ m := by dsimp only [m0]; omega
      have hm_eq : m0 + 3 * ((m - m0) / 3) = m := by dsimp only [m0]; omega
      have hq_lt : (m - m0) / 3 < budget / 3 + 1 := by dsimp only [m0]; omega
      refine ⟨(m - m0) / 3, hq_lt, ?_⟩
      change List.replicate m 0 ++ (l + 1) :: v' ∈
        if m0 + 3 * ((m - m0) / 3) ≤ budget then
          (genFromSegs rest (budget - (m0 + 3 * ((m - m0) / 3)))).map
            (fun v => List.replicate (m0 + 3 * ((m - m0) / 3)) 0 ++ (l + 1) :: v)
        else []
      have hm_le : m0 + 3 * ((m - m0) / 3) ≤ budget := by omega
      rw [if_pos hm_le, hm_eq, List.mem_map]
      exact ⟨v', hmem, rfl⟩

private def lexLt : List Nat → List Nat → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a < b then true else if b < a then false else lexLt as bs

private def endsLt2 (s : List Nat) : Bool :=
  match s.getLast? with
  | some x => decide (x < 2)
  | none => false

private def canonEnd (s : List Nat) : List Nat :=
  let rots := (List.range s.length).map (fun r => s.drop r ++ s.take r)
  let valid := rots.filter endsLt2
  match valid with
  | [] => s
  | x :: xs => xs.foldl (fun best cur => if lexLt cur best then cur else best) x

private lemma foldl_choice {α : Type} (f : α → α → α) (hf : ∀ a b, f a b = a ∨ f a b = b)
    (xs : List α) (x : α) : xs.foldl f x = x ∨ xs.foldl f x ∈ xs := by
  induction xs generalizing x with
  | nil => exact Or.inl rfl
  | cons y ys ih =>
    simp only [List.foldl_cons]
    rcases ih (f x y) with h | h
    · rw [h]
      rcases hf x y with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (by rw [h2]; exact List.mem_cons_self)
    · exact Or.inr (List.mem_cons_of_mem y h)

private lemma cycEq_canonEnd (s : List Nat) : CycEq s (canonEnd s) := by
  dsimp only [canonEnd]
  generalize hval : ((List.range s.length).map (fun r => s.drop r ++ s.take r)).filter endsLt2 = valid
  cases valid with
  | nil => exact cycEq_refl s
  | cons x xs =>
    have hch : xs.foldl (fun best cur => if lexLt cur best then cur else best) x = x ∨
        xs.foldl (fun best cur => if lexLt cur best then cur else best) x ∈ xs :=
      foldl_choice (fun best cur => if lexLt cur best then cur else best)
        (fun a b => by split_ifs <;> simp) xs x
    have hmem_v : xs.foldl (fun best cur => if lexLt cur best then cur else best) x ∈ x :: xs := by
      rcases hch with h | h
      · rw [h]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem x h
    rw [← hval, List.mem_filter, List.mem_map] at hmem_v
    rcases hmem_v.1 with ⟨r, _, hr⟩
    dsimp only
    rw [← hr]
    exact cycEq_drop_take s r

private def S119 : List (List Nat) := [
  [0, 0, 0],
  [0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 1, 1, 1],
  [0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1],
  [0, 0, 0, 0, 2, 0, 2, 0, 2, 1, 1, 1],
  [0, 0, 0, 0, 2, 0, 2, 0, 2, 1, 1, 1, 1, 1, 1],
  [0, 0, 0, 0, 2, 0, 2, 1, 1, 1, 0, 2, 1, 1, 1],
  [0, 0, 0, 0, 2, 1, 1, 0, 2, 1, 1, 0, 2, 1, 1],
  [0, 0, 0, 0, 2, 1, 1, 1, 0, 2, 0, 2, 1, 1, 1],
  [0, 0, 0, 0, 2, 1, 2, 0, 2, 1, 2, 0, 2, 1, 2, 1, 1, 1],
  [0, 0, 0, 1, 0, 0, 0, 1, 1],
  [0, 0, 0, 1, 0, 0, 0, 1, 1, 1, 1, 1],
  [0, 0, 0, 1, 0, 2, 0, 2, 0, 2, 1, 1],
  [0, 0, 0, 1, 0, 2, 0, 2, 0, 2, 1, 1, 1, 1, 1],
  [0, 0, 0, 1, 0, 2, 0, 2, 1, 1, 1, 0, 2, 1, 1],
  [0, 0, 0, 1, 0, 2, 1, 1, 0, 2, 1, 1, 0, 2, 1],
  [0, 0, 0, 1, 0, 2, 1, 1, 1, 0, 2, 0, 2, 1, 1],
  [0, 0, 0, 1, 0, 2, 1, 2, 0, 2, 1, 2, 0, 2, 1, 2, 1, 1],
  [0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 1, 1],
  [0, 0, 0, 1, 1, 0, 2, 0, 2, 0, 2, 1],
  [0, 0, 0, 1, 1, 0, 2, 0, 2, 0, 2, 1, 1, 1, 1],
  [0, 0, 0, 1, 1, 0, 2, 0, 2, 1, 1, 1, 0, 2, 1],
  [0, 0, 0, 1, 1, 0, 2, 1, 1, 1, 0, 2, 0, 2, 1],
  [0, 0, 0, 1, 1, 0, 2, 1, 2, 0, 2, 1, 2, 0, 2, 1, 2, 1],
  [0, 0, 0, 1, 1, 1],
  [0, 0, 0, 1, 1, 1, 0, 0, 0, 1, 1, 1],
  [0, 0, 0, 1, 1, 1, 0, 2, 0, 2, 0, 2, 1, 1, 1],
  [0, 0, 0, 1, 1, 1, 1, 0, 2, 0, 2, 0, 2, 1, 1],
  [0, 0, 0, 1, 1, 1, 1, 1, 0, 2, 0, 2, 0, 2, 1],
  [0, 0, 0, 1, 1, 1, 1, 1, 1],
  [0, 0, 0, 1, 1, 1, 2, 0, 2, 1, 2, 0, 2, 1, 2, 0, 2, 1],
  [0, 0, 0, 1, 1, 2, 0, 2, 1, 2, 0, 2, 1, 2, 0, 2, 1, 1],
  [0, 0, 0, 1, 2, 0, 2, 1, 2, 0, 2, 1, 2, 0, 2, 1, 1, 1],
  [0, 0, 0, 2, 0, 2, 0, 2, 0],
  [0, 0, 0, 2, 0, 2, 1, 1, 1, 0, 2, 0],
  [0, 0, 0, 2, 0, 2, 1, 1, 1, 1, 1, 1, 0, 2, 0],
  [0, 0, 0, 2, 0, 2, 1, 1, 1, 1, 2, 0, 2, 1, 2, 0, 2, 1],
  [0, 0, 0, 2, 0, 2, 1, 2, 0, 2, 1, 1, 1, 1, 2, 0, 2, 1],
  [0, 0, 0, 2, 0, 2, 1, 2, 0, 2, 1, 2, 0, 2, 1],
  [0, 0, 0, 2, 0, 2, 1, 2, 0, 2, 1, 2, 0, 2, 1, 1, 1, 1],
  [0, 0, 0, 2, 0, 2, 1, 2, 0, 2, 1, 2, 1, 1, 1, 0, 2, 1],
  [0, 0, 0, 2, 0, 2, 1, 2, 1, 1, 1, 0, 2, 1, 2, 0, 2, 1],
  [0, 0, 0, 2, 1, 1, 1, 0, 2, 0, 2, 0],
  [0, 0, 0, 2, 1, 1, 1, 0, 2, 1, 1, 1, 0, 2, 0],
  [0, 0, 0, 2, 1, 1, 1, 0, 2, 1, 2, 0, 2, 1, 2, 0, 2, 1],
  [0, 0, 0, 2, 1, 1, 1, 1, 1, 1, 0, 2, 0, 2, 0],
  [0, 0, 0, 2, 1, 1, 1, 1, 2, 0, 2, 1, 2, 0, 2, 1, 2, 0],
  [0, 0, 0, 2, 1, 2, 0, 2, 1, 1, 1, 1, 2, 0, 2, 1, 2, 0],
  [0, 0, 0, 2, 1, 2, 0, 2, 1, 2, 0, 2, 1, 1, 1, 1, 2, 0],
  [0, 0, 0, 2, 1, 2, 0, 2, 1, 2, 0, 2, 1, 2, 0],
  [0, 0, 0, 2, 1, 2, 0, 2, 1, 2, 1, 1, 1, 0, 2, 1, 2, 0],
  [0, 0, 0, 2, 1, 2, 1, 1, 1, 0, 2, 1, 2, 0, 2, 1, 2, 0],
  [0, 0, 1, 0, 0, 1, 0, 0, 1],
  [0, 0, 1, 0, 0, 1, 0, 0, 1, 1, 1, 1],
  [0, 0, 1, 0, 0, 1, 1, 1, 1, 2, 0, 2, 0, 2, 1],
  [0, 0, 1, 0, 0, 1, 2, 0, 2, 0, 2, 1],
  [0, 0, 1, 0, 0, 1, 2, 0, 2, 0, 2, 1, 1, 1, 1],
  [0, 0, 1, 0, 0, 1, 2, 0, 2, 1, 1, 1, 0, 2, 1],
  [0, 0, 1, 0, 0, 1, 2, 1, 1, 1, 0, 2, 0, 2, 1],
  [0, 0, 1, 1, 0, 2, 1, 1, 0, 2, 1, 1, 0, 2, 0],
  [0, 0, 1, 1, 0, 2, 1, 1, 0, 2, 2, 0, 2, 1, 2, 0, 2, 1],
  [0, 0, 1, 1, 1, 0, 2, 0, 2, 0, 2, 0],
  [0, 0, 1, 1, 1, 0, 2, 0, 2, 1, 1, 1, 0, 2, 0],
  [0, 0, 1, 1, 1, 0, 2, 0, 2, 1, 2, 0, 2, 1, 2, 0, 2, 1],
  [0, 0, 1, 1, 1, 0, 2, 1, 1, 1, 0, 2, 0, 2, 0],
  [0, 0, 1, 1, 1, 0, 2, 1, 2, 0, 2, 1, 2, 0, 2, 1, 2, 0],
  [0, 0, 1, 1, 1, 1, 0, 0, 1, 2, 0, 2, 0, 2, 1],
  [0, 0, 1, 1, 1, 1, 1, 1, 0, 2, 0, 2, 0, 2, 0],
  [0, 0, 1, 1, 1, 1, 2, 0, 2, 0, 2, 1, 2, 0, 2, 0, 2, 1],
  [0, 0, 1, 1, 1, 1, 2, 0, 2, 1, 2, 0, 2, 1, 2, 0, 2, 0],
  [0, 0, 1, 2, 0, 0, 1, 2, 0, 0, 1, 2, 1, 1, 1],
  [0, 0, 1, 2, 0, 0, 1, 2, 2, 0, 2, 0, 2, 1, 2, 1, 1, 1],
  [0, 0, 1, 2, 0, 2, 0, 2, 1, 1, 1, 1, 2, 0, 2, 0, 2, 1],
  [0, 0, 1, 2, 0, 2, 0, 2, 1, 2, 0, 2, 0, 2, 1],
  [0, 0, 1, 2, 0, 2, 0, 2, 1, 2, 0, 2, 0, 2, 1, 1, 1, 1],
  [0, 0, 1, 2, 0, 2, 0, 2, 1, 2, 0, 2, 1, 1, 1, 0, 2, 1],
  [0, 0, 1, 2, 0, 2, 0, 2, 1, 2, 1, 1, 1, 0, 2, 0, 2, 1],
  [0, 0, 1, 2, 0, 2, 1, 1, 1, 0, 2, 1, 2, 0, 2, 0, 2, 1],
  [0, 0, 1, 2, 0, 2, 1, 1, 1, 1, 2, 0, 2, 1, 2, 0, 2, 0],
  [0, 0, 1, 2, 0, 2, 1, 2, 0, 2, 1, 1, 1, 1, 2, 0, 2, 0],
  [0, 0, 1, 2, 0, 2, 1, 2, 0, 2, 1, 2, 0, 2, 0],
  [0, 0, 1, 2, 0, 2, 1, 2, 0, 2, 1, 2, 1, 1, 1, 0, 2, 0],
  [0, 0, 1, 2, 0, 2, 1, 2, 1, 1, 1, 0, 2, 1, 2, 0, 2, 0],
  [0, 0, 1, 2, 1, 1, 0, 2, 1, 1, 0, 2, 0, 0, 1],
  [0, 0, 1, 2, 1, 1, 0, 2, 1, 1, 0, 2, 2, 0, 2, 0, 2, 1],
  [0, 0, 1, 2, 1, 1, 0, 2, 2, 0, 2, 1, 2, 0, 2, 1, 0, 1],
  [0, 0, 1, 2, 1, 1, 1, 0, 2, 0, 2, 1, 2, 0, 2, 0, 2, 1],
  [0, 0, 1, 2, 1, 1, 1, 0, 2, 1, 2, 0, 2, 1, 2, 0, 2, 0],
  [0, 0, 1, 2, 2, 0, 2, 0, 2, 1, 2, 0, 0, 1, 2, 1, 1, 1],
  [0, 1, 1, 0, 2, 2, 1, 2, 0, 2, 1, 0, 1, 2, 1, 0, 2, 0],
  [0, 1, 1, 1, 1, 2, 0, 0, 1, 2, 0, 0, 1, 2, 0],
  [0, 1, 1, 1, 1, 2, 0, 0, 1, 2, 2, 0, 2, 0, 2, 1, 2, 0],
  [0, 1, 1, 1, 1, 2, 2, 0, 2, 0, 2, 1, 2, 0, 0, 1, 2, 0],
  [0, 1, 2, 0, 0, 1, 2, 0, 0, 1, 2, 0],
  [0, 1, 2, 0, 0, 1, 2, 1, 0, 2, 1, 1, 0, 2, 2, 0, 2, 1],
  [0, 1, 2, 0, 0, 1, 2, 1, 1, 0, 2, 0, 2, 1, 2, 0, 2, 1],
  [0, 1, 2, 0, 0, 1, 2, 1, 1, 1, 2, 0, 2, 0, 2, 1, 2, 0],
  [0, 1, 2, 0, 0, 1, 2, 2, 0, 2, 0, 2, 1, 1, 1, 1, 2, 0],
  [0, 1, 2, 0, 0, 1, 2, 2, 0, 2, 0, 2, 1, 2, 0],
  [0, 1, 2, 0, 0, 1, 2, 2, 0, 2, 1, 1, 1, 0, 2, 1, 2, 0],
  [0, 1, 2, 0, 0, 1, 2, 2, 1, 1, 1, 0, 2, 0, 2, 1, 2, 0],
  [0, 1, 2, 0, 2, 0, 2, 1, 2, 1, 1, 0, 2, 1, 1, 0, 2, 0],
  [0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 1, 1, 1],
  [0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 1, 1, 1, 1, 1, 1],
  [0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 1, 1, 1, 0, 2, 1, 1, 1],
  [0, 2, 0, 2, 0, 2, 0, 2, 1, 1, 0, 2, 1, 1, 0, 2, 1, 1],
  [0, 2, 0, 2, 0, 2, 0, 2, 1, 1, 1, 0, 2, 0, 2, 1, 1, 1],
  [0, 2, 0, 2, 0, 2, 1, 1, 1],
  [0, 2, 0, 2, 0, 2, 1, 1, 1, 0, 2, 0, 2, 0, 2, 1, 1, 1],
  [0, 2, 0, 2, 0, 2, 1, 1, 1, 1, 1, 1],
  [0, 2, 0, 2, 1, 1, 1, 0, 2, 1, 1, 1],
  [0, 2, 1, 1, 0, 2, 1, 1, 0, 2, 1, 1],
  [0, 2, 1, 2, 0, 2, 1, 2, 0, 2, 1, 2, 1, 1, 1],
  [1, 1, 1],
  [1, 1, 1, 1, 1, 1],
  [1, 1, 1, 2, 0, 2, 1, 2, 0, 2, 1, 2, 0, 2, 1],
  [2, 0, 2, 0, 2, 0],
  [2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0],
  [2, 0, 2, 1, 2, 0, 2, 1, 2, 0, 2, 1]
]

private def checkS119Props : Bool :=
  S119.all (fun s =>
    !s.isEmpty &&
    endsLt2 s &&
    !(decide (s.count 0 = 0) && decide (s.count 2 > 0)))

private def checkS119Closed : Bool :=
  S119.all (fun s =>
    match parseSegsAux 0 s with
    | some segs => (genFromSegs segs 6).all (fun v => S119.contains (canonEnd v))
    | none => false)

private theorem s119_seeds : [0, 0, 0] ∈ S119 ∧ [0, 0, 0, 0, 0, 0] ∈ S119 := by decide

private theorem s119_props : checkS119Props = true := by decide

private theorem s119_closed : checkS119Closed = true := by decide

private lemma s119_state_props {s : List Nat} (hs : s ∈ S119) :
    s ≠ [] ∧ (∀ x, s.getLast? = some x → x < 2) ∧ ¬ (s.count 0 = 0 ∧ 0 < s.count 2) := by
  have hall := List.all_eq_true.mp s119_props s hs
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff_exists_mem] at hall
  rcases hall with ⟨⟨hne, hend⟩, hno⟩
  refine ⟨?_, ?_, ?_⟩
  · intro hem; rw [hem] at hne; rcases hne with ⟨_, h⟩; cases h
  · intro x hx
    dsimp only [endsLt2] at hend
    rw [hx] at hend
    exact of_decide_eq_true hend
  · rintro ⟨h0, h2⟩
    have h0b : decide (s.count 0 = 0) = true := decide_eq_true h0
    have h2b : decide (s.count 2 > 0) = true := decide_eq_true h2
    rw [h0b, h2b] at hno
    simp at hno

private lemma s119_step {s u v : List Nat} (hs : s ∈ S119) (hcyc : CycEq u s)
    (hsm : SegMatch u v) (hcnt0 : v.count 0 ≤ 6) :
    ∃ t ∈ S119, CycEq v t := by
  have hsp := s119_state_props hs
  rcases segMatch_cyc_align hsm hcyc hsp.2.1 with ⟨v', hvv', hsm'⟩
  have hcnt0' : v'.count 0 ≤ 6 := by rw [← cycEq_count hvv' 0]; exact hcnt0
  rcases segMatch_mem_genFromSegs hsm' 6 hcnt0' with ⟨segs, hparse, hmem⟩
  have hcl := List.all_eq_true.mp s119_closed s hs
  rw [hparse] at hcl
  have hcont := List.all_eq_true.mp hcl v' hmem
  have htmem : canonEnd v' ∈ S119 := List.contains_iff_mem.mp hcont
  exact ⟨canonEnd v', htmem, cycEq_trans hvv' (cycEq_canonEnd v')⟩

private def cutEvent (k pval : Nat) : List Nat :=
  if pval = k + 1 then [2]
  else if pval = k then [1]
  else if 1 ≤ k ∧ pval = k - 1 then [0]
  else []

private def cutWord (pos : Nat → Nat) (k : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => cutWord pos k n ++ cutEvent k (pos n)

private lemma cutWord_count2 (pos : Nat → Nat) (k n : Nat) :
    (cutWord pos k n).count 2 = ((Finset.range n).filter (fun t => pos t = k + 1)).card := by
  induction n with
  | zero => simp [cutWord]
  | succ r ih =>
    have hnot : r ∉ (Finset.range r).filter (fun t => pos t = k + 1) := by
      simp only [Finset.mem_filter, Finset.mem_range]; omega
    simp only [cutWord, List.count_append, ih, Finset.range_add_one, Finset.filter_insert]
    by_cases h1 : pos r = k + 1
    · rw [if_pos h1, Finset.card_insert_of_notMem hnot]
      dsimp only [cutEvent]; rw [if_pos h1]; simp
    · rw [if_neg h1]
      dsimp only [cutEvent]; rw [if_neg h1]
      by_cases h2 : pos r = k
      · rw [if_pos h2]; simp
      · rw [if_neg h2]
        by_cases h3 : 1 ≤ k ∧ pos r = k - 1
        · rw [if_pos h3]; simp
        · rw [if_neg h3]; simp

private lemma cutWord_count1 (pos : Nat → Nat) (k n : Nat) :
    (cutWord pos k n).count 1 = ((Finset.range n).filter (fun t => pos t = k)).card := by
  induction n with
  | zero => simp [cutWord]
  | succ r ih =>
    have hnot : r ∉ (Finset.range r).filter (fun t => pos t = k) := by
      simp only [Finset.mem_filter, Finset.mem_range]; omega
    simp only [cutWord, List.count_append, ih, Finset.range_add_one, Finset.filter_insert]
    by_cases h1 : pos r = k + 1
    · have hne : pos r ≠ k := by omega
      rw [if_neg hne]
      dsimp only [cutEvent]; rw [if_pos h1]; simp
    · by_cases h2 : pos r = k
      · rw [if_pos h2, Finset.card_insert_of_notMem hnot]
        dsimp only [cutEvent]; rw [if_neg h1, if_pos h2]; simp
      · rw [if_neg h2]
        dsimp only [cutEvent]; rw [if_neg h1, if_neg h2]
        by_cases h3 : 1 ≤ k ∧ pos r = k - 1
        · rw [if_pos h3]; simp
        · rw [if_neg h3]; simp

private lemma cutWord_count0 (pos : Nat → Nat) (k n : Nat) :
    (cutWord pos k n).count 0 =
      if 1 ≤ k then ((Finset.range n).filter (fun t => pos t = k - 1)).card else 0 := by
  induction n with
  | zero => simp [cutWord]
  | succ r ih =>
    have hnot : r ∉ (Finset.range r).filter (fun t => pos t = k - 1) := by
      simp only [Finset.mem_filter, Finset.mem_range]; omega
    simp only [cutWord, List.count_append, ih, Finset.range_add_one, Finset.filter_insert]
    by_cases h1 : pos r = k + 1
    · dsimp only [cutEvent]; rw [if_pos h1]
      by_cases hk : 1 ≤ k
      · have hne : pos r ≠ k - 1 := by omega
        rw [if_pos hk, if_pos hk, if_neg hne]; simp
      · rw [if_neg hk, if_neg hk]; simp
    · by_cases h2 : pos r = k
      · dsimp only [cutEvent]; rw [if_neg h1, if_pos h2]
        by_cases hk : 1 ≤ k
        · have hne : pos r ≠ k - 1 := by omega
          rw [if_pos hk, if_pos hk, if_neg hne]; simp
        · rw [if_neg hk, if_neg hk]; simp
      · dsimp only [cutEvent]; rw [if_neg h1, if_neg h2]
        by_cases hk : 1 ≤ k
        · rw [if_pos hk, if_pos hk]
          by_cases h3 : pos r = k - 1
          · rw [if_pos ⟨hk, h3⟩, if_pos h3, Finset.card_insert_of_notMem hnot]; simp
          · have hnot3 : ¬ (1 ≤ k ∧ pos r = k - 1) := fun h => h3 h.2
            rw [if_neg hnot3, if_neg h3]; simp
        · have hnot3 : ¬ (1 ≤ k ∧ pos r = k - 1) := fun h => hk h.1
          rw [if_neg hk, if_neg hk, if_neg hnot3]; simp

private lemma cutWord_add (pos : Nat → Nat) (k a b : Nat) :
    cutWord pos k (a + b) = cutWord pos k a ++ cutWord (fun t => pos (a + t)) k b := by
  induction b with
  | zero => simp [cutWord]
  | succ r ih =>
    have : a + (r + 1) = (a + r) + 1 := by omega
    rw [this, cutWord, cutWord, ih, List.append_assoc]

private lemma cutWord_congr {pos1 pos2 : Nat → Nat} (k n : Nat)
    (h : ∀ t, t < n → pos1 t = pos2 t) :
    cutWord pos1 k n = cutWord pos2 k n := by
  induction n with
  | zero => rfl
  | succ r ih =>
    simp only [cutWord]
    rw [ih (fun t ht => h t (by omega)), h r (by omega)]

private lemma cutWord_shift (pos : Nat → Nat) (k p d : Nat) (hd : d < p) :
    CycEq (cutWord pos k p) (cutWord (fun t => pos ((t + d) % p)) k p) := by
  have hp_eq : d + (p - d) = p := by omega
  have hp_eq2 : (p - d) + d = p := by omega
  have h1 : cutWord pos k p = cutWord pos k d ++ cutWord (fun t => pos (d + t)) k (p - d) := by
    conv_lhs => rw [← hp_eq]
    exact cutWord_add pos k d (p - d)
  have h2 : cutWord (fun t => pos ((t + d) % p)) k p =
      cutWord (fun t => pos (d + t)) k (p - d) ++ cutWord pos k d := by
    have hadd := cutWord_add (fun t => pos ((t + d) % p)) k (p - d) d
    rw [hp_eq2] at hadd
    rw [hadd]
    congr 1
    · apply cutWord_congr
      intro t ht
      have hlt : t + d < p := by omega
      rw [Nat.mod_eq_of_lt hlt, Nat.add_comm]
    · apply cutWord_congr
      intro t ht
      have hmod : ((p - d) + t + d) % p = t := by
        have : (p - d) + t + d = t + p := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod]
  exact ⟨cutWord pos k d, cutWord (fun t => pos (d + t)) k (p - d), h1, h2⟩

private lemma fin3_add_one_val (x : Fin 3) : (x + 1).1 = (x.1 + 1) % 3 := by
  rcases x with ⟨v, hv⟩
  have hv' : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  rcases hv' with rfl | rfl | rfl <;> rfl

private lemma cycle_segMatch
    (m p k : Nat) (w : Nat → Fin m → Fin 3) (pos : Nat → Nat)
    (hp : 0 < p) (hk1 : k + 1 < m) (hcyc : w p = w 0)
    (hlast : pos (p - 1) = k ∨ pos (p - 1) = k + 1)
    (hstep : ∀ t, t < p → pos t + 1 < m ∧
      (∀ i : Fin m, i.1 = pos t → w t i = 1) ∧
      (∀ i : Fin m, i.1 = pos t + 1 → w t i = 0) ∧
      (∀ i : Fin m, w (t + 1) i =
        if i.1 = pos t ∨ i.1 = pos t + 1 then 0
        else if i.1 + 1 = pos t ∨ i.1 = pos t + 2 then w t i + 1
        else w t i)) :
    SegMatch (cutWord pos (k + 1) p) (cutWord pos k p) := by
  have hw0 : w 0 ⟨k + 1, hk1⟩ = 0 := by
    have hsp := (hstep (p - 1) (by omega)).2.2.2 ⟨k + 1, hk1⟩
    have hp1 : p - 1 + 1 = p := by omega
    rw [hp1, hcyc] at hsp
    dsimp only at hsp
    have hc : k + 1 = pos (p - 1) ∨ k + 1 = pos (p - 1) + 1 := by omega
    rw [if_pos hc] at hsp
    exact hsp
  have hinv : ∀ n, n ≤ p →
      ∃ (u_done v_done : List Nat) (z mc : Nat),
        SegMatch u_done v_done ∧
        cutWord pos (k + 1) n = u_done ++ List.replicate z 2 ∧
        cutWord pos k n = v_done ++ List.replicate mc 0 ∧
        (w n ⟨k + 1, hk1⟩).1 = (z + mc) % 3 := by
    intro n hn
    induction n with
    | zero =>
      refine ⟨[], [], 0, 0, SegMatch.nil, rfl, rfl, ?_⟩
      rw [hw0]; rfl
    | succ r ihr =>
      rcases ihr (by omega) with ⟨ud, vd, z, mc, hsm, hu, hv, hval⟩
      have hr : r < p := by omega
      have hs := hstep r hr
      have hupd := hs.2.2.2 ⟨k + 1, hk1⟩
      dsimp only at hupd
      simp only [cutWord, hu, hv]
      by_cases hA : pos r = k + 2
      · have he1 : cutEvent (k + 1) (pos r) = [2] := by
          dsimp only [cutEvent]; rw [if_pos (by omega)]
        have he0 : cutEvent k (pos r) = [] := by
          dsimp only [cutEvent]
          have h1 : pos r ≠ k + 1 := by omega
          have h2 : pos r ≠ k := by omega
          have h3 : ¬ (1 ≤ k ∧ pos r = k - 1) := by omega
          rw [if_neg h1, if_neg h2, if_neg h3]
        have hc1 : ¬ (k + 1 = pos r ∨ k + 1 = pos r + 1) := by omega
        have hc2 : k + 1 + 1 = pos r ∨ k + 1 = pos r + 2 := Or.inl (by omega)
        rw [if_neg hc1, if_pos hc2] at hupd
        refine ⟨ud, vd, z + 1, mc, hsm, ?_, ?_, ?_⟩
        · rw [he1, List.append_assoc, List.replicate_succ']
        · rw [he0, List.append_nil]
        · rw [hupd, fin3_add_one_val, hval]; omega
      · by_cases hB : pos r = k + 1
        · have he1 : cutEvent (k + 1) (pos r) = [1] := by
            dsimp only [cutEvent]; rw [if_neg (by omega), if_pos hB]
          have he0 : cutEvent k (pos r) = [2] := by
            dsimp only [cutEvent]; rw [if_pos hB]
          have hwr : w r ⟨k + 1, hk1⟩ = 1 := hs.2.1 ⟨k + 1, hk1⟩ (by dsimp only; omega)
          have hmod1 : (z + mc) % 3 = 1 := by
            rw [← hval, hwr]; rfl
          have hc1 : k + 1 = pos r ∨ k + 1 = pos r + 1 := Or.inl hB.symm
          rw [if_pos hc1] at hupd
          have hseg := segMatch_append hsm
            (SegMatch.step z mc 1 [] [] (by omega) hmod1 SegMatch.nil)
          refine ⟨ud ++ (List.replicate z 2 ++ [1]), vd ++ (List.replicate mc 0 ++ [2]),
            0, 0, hseg, ?_, ?_, ?_⟩
          · rw [he1]; simp [List.append_assoc]
          · rw [he0]; simp [List.append_assoc]
          · rw [hupd]; rfl
        · by_cases hC : pos r = k
          · have he1 : cutEvent (k + 1) (pos r) = [0] := by
              dsimp only [cutEvent]
              have h1 : pos r ≠ k + 1 + 1 := by omega
              have h2 : pos r ≠ k + 1 := by omega
              have h3 : 1 ≤ k + 1 ∧ pos r = k + 1 - 1 := ⟨by omega, by omega⟩
              rw [if_neg h1, if_neg h2, if_pos h3]
            have he0 : cutEvent k (pos r) = [1] := by
              dsimp only [cutEvent]; rw [if_neg hB, if_pos hC]
            have hwr : w r ⟨k + 1, hk1⟩ = 0 := hs.2.2.1 ⟨k + 1, hk1⟩ (by dsimp only; omega)
            have hmod0 : (z + mc) % 3 = 0 := by
              rw [← hval, hwr]; rfl
            have hc1 : k + 1 = pos r ∨ k + 1 = pos r + 1 := Or.inr (by omega)
            rw [if_pos hc1] at hupd
            have hseg := segMatch_append hsm
              (SegMatch.step z mc 0 [] [] (by omega) hmod0 SegMatch.nil)
            refine ⟨ud ++ (List.replicate z 2 ++ [0]), vd ++ (List.replicate mc 0 ++ [1]),
              0, 0, hseg, ?_, ?_, ?_⟩
            · rw [he1]; simp [List.append_assoc]
            · rw [he0]; simp [List.append_assoc]
            · rw [hupd]; rfl
          · by_cases hD : 1 ≤ k ∧ pos r = k - 1
            · have he1 : cutEvent (k + 1) (pos r) = [] := by
                dsimp only [cutEvent]
                have h1 : pos r ≠ k + 1 + 1 := by omega
                have h2 : pos r ≠ k + 1 := by omega
                have h3 : ¬ (1 ≤ k + 1 ∧ pos r = k + 1 - 1) := by omega
                rw [if_neg h1, if_neg h2, if_neg h3]
              have he0 : cutEvent k (pos r) = [0] := by
                dsimp only [cutEvent]; rw [if_neg hB, if_neg hC, if_pos hD]
              have hc1 : ¬ (k + 1 = pos r ∨ k + 1 = pos r + 1) := by omega
              have hc2 : k + 1 + 1 = pos r ∨ k + 1 = pos r + 2 := Or.inr (by omega)
              rw [if_neg hc1, if_pos hc2] at hupd
              refine ⟨ud, vd, z, mc + 1, hsm, ?_, ?_, ?_⟩
              · rw [he1, List.append_nil]
              · rw [he0, List.append_assoc, List.replicate_succ']
              · rw [hupd, fin3_add_one_val, hval]; omega
            · have he1 : cutEvent (k + 1) (pos r) = [] := by
                dsimp only [cutEvent]
                have h1 : pos r ≠ k + 1 + 1 := by omega
                have h2 : pos r ≠ k + 1 := by omega
                have h3 : ¬ (1 ≤ k + 1 ∧ pos r = k + 1 - 1) := by omega
                rw [if_neg h1, if_neg h2, if_neg h3]
              have he0 : cutEvent k (pos r) = [] := by
                dsimp only [cutEvent]; rw [if_neg hB, if_neg hC, if_neg hD]
              have hc1 : ¬ (k + 1 = pos r ∨ k + 1 = pos r + 1) := by omega
              have hc2 : ¬ (k + 1 + 1 = pos r ∨ k + 1 = pos r + 2) := by omega
              rw [if_neg hc1, if_neg hc2] at hupd
              refine ⟨ud, vd, z, mc, hsm, ?_, ?_, ?_⟩
              · rw [he1, List.append_nil]
              · rw [he0, List.append_nil]
              · rw [hupd, hval]
  rcases hinv (p - 1) (by omega) with ⟨ud, vd, z, mc, hsm, hu, hv, hval⟩
  have hp1 : p - 1 + 1 = p := by omega
  have hs := hstep (p - 1) (by omega)
  rw [← hp1]
  simp only [cutWord, hu, hv]
  rcases hlast with hC | hB
  · have he1 : cutEvent (k + 1) (pos (p - 1)) = [0] := by
      dsimp only [cutEvent]
      have h1 : pos (p - 1) ≠ k + 1 + 1 := by omega
      have h2 : pos (p - 1) ≠ k + 1 := by omega
      have h3 : 1 ≤ k + 1 ∧ pos (p - 1) = k + 1 - 1 := ⟨by omega, by omega⟩
      rw [if_neg h1, if_neg h2, if_pos h3]
    have he0 : cutEvent k (pos (p - 1)) = [1] := by
      dsimp only [cutEvent]; rw [if_neg (by omega), if_pos hC]
    have hwr : w (p - 1) ⟨k + 1, hk1⟩ = 0 := hs.2.2.1 ⟨k + 1, hk1⟩ (by dsimp only; omega)
    have hmod0 : (z + mc) % 3 = 0 := by rw [← hval, hwr]; rfl
    rw [he1, he0]
    simpa [List.append_assoc] using segMatch_append hsm
      (SegMatch.step z mc 0 [] [] (by omega) hmod0 SegMatch.nil)
  · have he1 : cutEvent (k + 1) (pos (p - 1)) = [1] := by
      dsimp only [cutEvent]; rw [if_neg (by omega), if_pos hB]
    have he0 : cutEvent k (pos (p - 1)) = [2] := by
      dsimp only [cutEvent]; rw [if_pos hB]
    have hwr : w (p - 1) ⟨k + 1, hk1⟩ = 1 := hs.2.1 ⟨k + 1, hk1⟩ (by dsimp only; omega)
    have hmod1 : (z + mc) % 3 = 1 := by rw [← hval, hwr]; rfl
    rw [he1, he0]
    simpa [List.append_assoc] using segMatch_append hsm
      (SegMatch.step z mc 1 [] [] (by omega) hmod1 SegMatch.nil)

private lemma cutWord_all_zero (pos : Nat → Nat) (k n : Nat)
    (hk : 1 ≤ k) (hno : ∀ t, t < n → pos t ≠ k + 1 ∧ pos t ≠ k) :
    cutWord pos k n = List.replicate ((Finset.range n).filter (fun t => pos t = k - 1)).card 0 := by
  induction n with
  | zero => simp [cutWord]
  | succ r ih =>
    have hnot : r ∉ (Finset.range r).filter (fun t => pos t = k - 1) := by
      simp only [Finset.mem_filter, Finset.mem_range]; omega
    have hnr := hno r (by omega)
    simp only [cutWord, ih (fun t ht => hno t (by omega)), Finset.range_add_one, Finset.filter_insert]
    dsimp only [cutEvent]
    rw [if_neg hnr.1, if_neg hnr.2]
    by_cases h3 : pos r = k - 1
    · rw [if_pos ⟨hk, h3⟩, if_pos h3, Finset.card_insert_of_notMem hnot, List.replicate_succ']
    · have hnot3 : ¬ (1 ≤ k ∧ pos r = k - 1) := fun h => h3 h.2
      rw [if_neg hnot3, if_neg h3, List.append_nil]

private lemma shifted_cycle
    (m p d : Nat) (w : Nat → Fin m → Fin 3) (pos : Nat → Nat)
    (hp : 0 < p) (hcyc : w p = w 0)
    (hstep : ∀ t, t < p → pos t + 1 < m ∧
      (∀ i : Fin m, i.1 = pos t → w t i = 1) ∧
      (∀ i : Fin m, i.1 = pos t + 1 → w t i = 0) ∧
      (∀ i : Fin m, w (t + 1) i =
        if i.1 = pos t ∨ i.1 = pos t + 1 then 0
        else if i.1 + 1 = pos t ∨ i.1 = pos t + 2 then w t i + 1
        else w t i)) :
    (fun t => w ((t + d) % p)) p = (fun t => w ((t + d) % p)) 0 ∧
    ∀ t, t < p → pos ((t + d) % p) + 1 < m ∧
      (∀ i : Fin m, i.1 = pos ((t + d) % p) → w ((t + d) % p) i = 1) ∧
      (∀ i : Fin m, i.1 = pos ((t + d) % p) + 1 → w ((t + d) % p) i = 0) ∧
      (∀ i : Fin m, w (((t + 1) + d) % p) i =
        if i.1 = pos ((t + d) % p) ∨ i.1 = pos ((t + d) % p) + 1 then 0
        else if i.1 + 1 = pos ((t + d) % p) ∨ i.1 = pos ((t + d) % p) + 2 then w ((t + d) % p) i + 1
        else w ((t + d) % p) i) := by
  refine ⟨?_, ?_⟩
  · dsimp only
    rw [Nat.add_mod_left, Nat.zero_add]
  · intro t _
    have hmod : (t + d) % p < p := Nat.mod_lt (t + d) hp
    have hs := hstep ((t + d) % p) hmod
    have hnext : w (((t + 1) + d) % p) = w ((t + d) % p + 1) := by
      have h1 : ((t + 1) + d) % p = ((t + d) % p + 1) % p := by
        have : (t + 1) + d = (t + d) + 1 := by omega
        rw [this]
        simp only [Nat.add_mod, Nat.mod_mod]
      by_cases hlt : (t + d) % p + 1 < p
      · rw [h1, Nat.mod_eq_of_lt hlt]
      · have heq : (t + d) % p + 1 = p := by omega
        rw [h1, heq, Nat.mod_self, hcyc]
    refine ⟨hs.1, hs.2.1, hs.2.2.1, fun i => ?_⟩
    rw [hnext]
    exact hs.2.2.2 i

private theorem main_proof : OMA.R_srs_aaa_babb_R1.H1 := by
  rintro ⟨m, p, w, pos, hm5, hp, hcyc, hpos0, hstep, _, _, hmod3, hle6⟩
  let Img : Finset Nat := (Finset.range p).image pos
  have hImg_ne : Img.Nonempty := ⟨pos 0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hp, rfl⟩⟩
  let R : Nat := Img.max' hImg_ne
  have hR_mem : R ∈ Img := Finset.max'_mem Img hImg_ne
  rcases Finset.mem_image.mp hR_mem with ⟨tR, htR, hposR⟩
  have htR' : tR < p := Finset.mem_range.mp htR
  have hR_lt : R + 1 < m := by rw [← hposR]; exact (hstep tR htR').1
  have hle_R : ∀ t, t < p → pos t ≤ R := by
    intro t ht
    exact Finset.le_max' Img (pos t) (Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr ht, rfl⟩)
  have hfR_pos : 0 < ((Finset.range p).filter (fun t => pos t = R)).card := by
    exact Finset.card_pos.mpr ⟨tR, Finset.mem_filter.mpr ⟨htR, hposR⟩⟩
  have hfR_36 : ((Finset.range p).filter (fun t => pos t = R)).card = 3 ∨
      ((Finset.range p).filter (fun t => pos t = R)).card = 6 := by
    have hdiv := hmod3 R
    have hle := hle6 R
    omega
  have hbase : ∃ s ∈ S119, CycEq (cutWord pos (R + 1) p) s := by
    have hall0 := cutWord_all_zero pos (R + 1) p (by omega) (fun t ht => by
      have := hle_R t ht; omega)
    simp only [Nat.add_sub_cancel] at hall0
    rcases hfR_36 with h3 | h6
    · rw [h3] at hall0
      exact ⟨[0, 0, 0], s119_seeds.1, by rw [hall0]; exact cycEq_refl _⟩
    · rw [h6] at hall0
      exact ⟨[0, 0, 0, 0, 0, 0], s119_seeds.2, by rw [hall0]; exact cycEq_refl _⟩
  have hdown : ∀ d, d ≤ R + 1 → ∃ s ∈ S119, CycEq (cutWord pos (R + 1 - d) p) s := by
    intro d
    induction d with
    | zero => intro _; simpa using hbase
    | succ r ih =>
      intro hr
      rcases ih (by omega) with ⟨s, hs, hcyc_s⟩
      let k : Nat := R + 1 - (r + 1)
      have hk_eq : R + 1 - r = k + 1 := by dsimp only [k]; omega
      rw [hk_eq] at hcyc_s
      have hsp := s119_state_props hs
      have hex_lt2 : ∃ t0, t0 < p ∧ (pos t0 = k ∨ pos t0 = k + 1) := by
        have hlast_ex : ∃ x, s.getLast? = some x := by
          cases hs_last : s.getLast? with
          | none => exact absurd (List.getLast?_eq_none_iff.mp hs_last) hsp.1
          | some x => exact ⟨x, rfl⟩
        rcases hlast_ex with ⟨x, hx⟩
        have hx_lt2 : x < 2 := hsp.2.1 x hx
        have hx_mem : x ∈ s := List.mem_of_getLast? hx
        have hx_cnt : 0 < s.count x := List.count_pos_iff.mpr hx_mem
        rw [← cycEq_count hcyc_s x] at hx_cnt
        have hx_cases : x = 0 ∨ x = 1 := by omega
        rcases hx_cases with rfl | rfl
        · rw [cutWord_count0 pos (k + 1) p] at hx_cnt
          simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel] at hx_cnt
          rcases Finset.card_pos.mp hx_cnt with ⟨t0, ht0⟩
          have hm := Finset.mem_filter.mp ht0
          exact ⟨t0, Finset.mem_range.mp hm.1, Or.inl hm.2⟩
        · rw [cutWord_count1 pos (k + 1) p] at hx_cnt
          rcases Finset.card_pos.mp hx_cnt with ⟨t0, ht0⟩
          have hm := Finset.mem_filter.mp ht0
          exact ⟨t0, Finset.mem_range.mp hm.1, Or.inr hm.2⟩
      rcases hex_lt2 with ⟨t0, ht0, hpost0⟩
      let dshift : Nat := (t0 + 1) % p
      have hd_lt : dshift < p := Nat.mod_lt (t0 + 1) hp
      let pos' : Nat → Nat := fun t => pos ((t + dshift) % p)
      let w' : Nat → Fin m → Fin 3 := fun t => w ((t + dshift) % p)
      have hsh := shifted_cycle m p dshift w pos hp hcyc hstep
      have hlast' : pos' (p - 1) = k ∨ pos' (p - 1) = k + 1 := by
        dsimp only [pos', dshift]
        have hmod : (p - 1 + (t0 + 1) % p) % p = t0 := by
          have h1 : (p - 1 + (t0 + 1) % p) % p = (p - 1 + (t0 + 1)) % p := by
            simp only [Nat.add_mod, Nat.mod_mod]
          have h2 : p - 1 + (t0 + 1) = t0 + p := by omega
          rw [h1, h2, Nat.add_mod_right, Nat.mod_eq_of_lt ht0]
        rw [hmod]
        exact hpost0
      have hsm := cycle_segMatch m p k w' pos' hp (by dsimp only [k]; omega) hsh.1 hlast' hsh.2
      have hcu := cutWord_shift pos (k + 1) p dshift hd_lt
      have hcv := cutWord_shift pos k p dshift hd_lt
      have hcyc_u_s : CycEq (cutWord pos' (k + 1) p) s := cycEq_trans (cycEq_symm hcu) hcyc_s
      have hcnt0_v : (cutWord pos' k p).count 0 ≤ 6 := by
        rw [← cycEq_count hcv 0, cutWord_count0]
        split_ifs
        · exact hle6 (k - 1)
        · omega
      rcases s119_step hs hcyc_u_s hsm hcnt0_v with ⟨t, ht, hv_t⟩
      exact ⟨t, ht, cycEq_trans hcv hv_t⟩
  rcases hdown (R + 1) le_rfl with ⟨s0, hs0, hcyc0⟩
  rw [Nat.sub_self] at hcyc0
  have hcnt0 : s0.count 0 = 0 := by
    rw [← cycEq_count hcyc0 0, cutWord_count0]
    simp
  have hpos1_ex : ∃ t, t < p ∧ pos t = 1 := by
    by_contra hno1
    have hzero_all : ∀ n, 1 ≤ n → n ≤ p → w n ⟨0, by omega⟩ = 0 := by
      intro n hn1 hnp
      induction n with
      | zero => omega
      | succ r ih =>
        by_cases hr0 : r = 0
        · subst hr0
          have h0 := (hstep 0 hp).2.2.2 ⟨0, by omega⟩
          dsimp only at h0
          have hc1 : 0 = pos 0 ∨ 0 = pos 0 + 1 := Or.inl hpos0.symm
          rw [if_pos hc1] at h0
          exact h0
        · have hr1 : 1 ≤ r := by omega
          have hprev := ih hr1 (by omega)
          have hupd := (hstep r (by omega)).2.2.2 ⟨0, by omega⟩
          dsimp only at hupd
          by_cases hpr0 : pos r = 0
          · have hc1 : 0 = pos r ∨ 0 = pos r + 1 := Or.inl hpr0.symm
            rw [if_pos hc1] at hupd
            exact hupd
          · have hpr1 : pos r ≠ 1 := fun h => hno1 ⟨r, by omega, h⟩
            have hc1 : ¬ (0 = pos r ∨ 0 = pos r + 1) := by omega
            have hc2 : ¬ (0 + 1 = pos r ∨ 0 = pos r + 2) := by omega
            rw [if_neg hc1, if_neg hc2] at hupd
            rw [hupd, hprev]
    have hwp0 : w p ⟨0, by omega⟩ = 0 := hzero_all p hp le_rfl
    have hw00 : w 0 ⟨0, by omega⟩ = 1 := (hstep 0 hp).2.1 ⟨0, by omega⟩ (by dsimp only; omega)
    rw [hcyc, hw00] at hwp0
    exact absurd hwp0 (by decide)
  have hcnt2 : 0 < s0.count 2 := by
    rw [← cycEq_count hcyc0 2, cutWord_count2]
    rcases hpos1_ex with ⟨t1, ht1, hp1⟩
    exact Finset.card_pos.mpr ⟨t1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht1, hp1⟩⟩
  exact (s119_state_props hs0).2.2 ⟨hcnt0, hcnt2⟩

end SRS_R1_H1

theorem OMA.solution : OMA.R_srs_aaa_babb_R1.H1 :=
  SRS_R1_H1.main_proof
