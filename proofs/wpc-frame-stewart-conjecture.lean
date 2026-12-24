import OMAStatements.S_wpc_frame_stewart_conjecture
import Mathlib

/-
Port of agolkjaoi, Frame–Stewart optimality for the multi-peg Tower of Hanoi.
https://github.com/agolkjaoi/frame-stewart-lean/tree/941154e5b43051f800da2db9b5345c36c0b02c5d
PALOMAR-2026-12-19-000099. Adapted for the Left to Solve move list and recurrence.

MIT License

Copyright (c) 2026 agolkjaoi

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
noncomputable section
namespace Hanoi
abbrev Board (n p : Nat) := Fin n → Fin p
abbrev Move (n p : Nat) := Fin n × Fin p
variable {n p : Nat}
def place (c : Board n p) (d : Fin n) (peg : Fin p) : Board n p :=
  fun i => if i = d then peg else c i
def Legal (c : Board n p) (m : Move n p) : Prop :=
  c m.1 ≠ m.2 ∧
    ∀ i, i < m.1 → c i ≠ c m.1 ∧ c i ≠ m.2
def run (c : Board n p) : List (Move n p) → Board n p
  | [] => c
  | (d, peg) :: ms => run (place c d peg) ms
def LegalPath (c : Board n p) : List (Move n p) → Prop
  | [] => True
  | (d, peg) :: ms => Legal c (d, peg) ∧ LegalPath (place c d peg) ms
def Throughout (P : Board n p → Prop) (c : Board n p) : List (Move n p) → Prop
  | [] => P c
  | (d, peg) :: ms => P c ∧ Throughout P (place c d peg) ms
theorem throughout_of_prefixes {A : Board n p → Prop} (c : Board n p) (ms : List (Move n p))
    (h : ∀ xs ys, ms = xs ++ ys → A (run c xs)) : Throughout A c ms := by
  induction ms generalizing c with
  | nil => exact h [] [] rfl
  | cons m ms ih =>
    exact ⟨h [] (m::ms) rfl, ih _ (fun xs ys eq => h (m::xs) ys (by simp [eq]))⟩
theorem Throughout.mono {A B : Board n p → Prop} {c : Board n p} {ms : List (Move n p)}
    (h : Throughout A c ms) (step : ∀ u, A u → B u) : Throughout B c ms := by
  induction ms generalizing c with
  | nil => exact step c h
  | cons _ _ ih => exact ⟨step c h.1,ih h.2⟩
def Evacuated (allowed : Fin p → Prop) (c : Board n p) : Prop :=
  ∀ i, allowed (c i)
structure Shortest (allowed : Fin p → Prop) (c : Board n p) (ms : List (Move n p)) : Prop where
  legal : LegalPath c ms
  evacuated : Evacuated allowed (run c ms)
  minimal : ∀ ks, LegalPath c ks → Evacuated allowed (run c ks) → ms.length ≤ ks.length
structure Pruned (allowed : Fin p → Prop) (c : Board n p) (ms : List (Move n p)) : Prop where
  legal : LegalPath c ms
  evacuated : Evacuated allowed (run c ms)
  minimal : ∀ ks, ks.Sublist ms → LegalPath c ks → Evacuated allowed (run c ks) → ms.length ≤ ks.length
theorem run_append (c : Board n p) (xs ys : List (Move n p)) :
    run c (xs ++ ys) = run (run c xs) ys := by
  induction xs generalizing c with
  | nil => rfl
  | cons m xs ih => exact ih _
theorem legalPath_append (c : Board n p) (xs ys : List (Move n p)) :
    LegalPath c (xs ++ ys) ↔ LegalPath c xs ∧ LegalPath (run c xs) ys := by
  induction xs generalizing c with
  | nil => simp [LegalPath, run]
  | cons m xs ih => simp [LegalPath, run, ih, and_assoc]
theorem run_stationary (c : Board n p) (i : Fin n) (ms : List (Move n p))
    (fixed : ∀ m ∈ ms, m.1 ≠ i) : run c ms i = c i := by
  induction ms generalizing c with
  | nil => rfl
  | cons m ms ih =>
    obtain ⟨d, dst⟩ := m
    have hd := fixed (d, dst) List.mem_cons_self
    have ht := ih (place c d dst) (fun m hm => fixed m (List.mem_cons_of_mem _ hm))
    simpa [run, place, Ne.symm hd] using ht
theorem blocked_larger_stays_off (c : Board n p) {i j : Fin n} (hij : i < j)
    (ms : List (Move n p)) (legal : LegalPath c ms) (fixed : ∀ m ∈ ms, m.1 ≠ i)
    (apart : c j ≠ c i) : run c ms j ≠ c i := by
  induction ms generalizing c with
  | nil => exact apart
  | cons m ms ih =>
    obtain ⟨d, dst⟩ := m
    have hd := fixed (d, dst) List.mem_cons_self
    have hi : place c d dst i = c i := by simp [place, Ne.symm hd]
    have hnext : place c d dst j ≠ place c d dst i := by
      rw [hi]
      by_cases hj : j = d
      · subst d
        simpa [place] using Ne.symm ((legal.1.2 i hij).2)
      · simpa [place, hj] using apart
    have ht := ih (place c d dst) legal.2 (fun m hm => fixed m (List.mem_cons_of_mem _ hm)) hnext
    simpa [run, hi] using ht
def belowIndex (b : Fin n) (i : Fin b.val) : Fin n :=
  ⟨i.val, Nat.lt_trans i.isLt b.isLt⟩
def belowBoard (b : Fin n) (c : Board n p) : Board b.val p := fun i => c (belowIndex b i)
def belowMoves (b : Fin n) : List (Move n p) → List (Move b.val p)
  | [] => []
  | (d, dst) :: ms =>
    if hd : d.val < b.val then (⟨d.val, hd⟩, dst) :: belowMoves b ms else belowMoves b ms
theorem below_place_kept (b d : Fin n) (hd : d.val < b.val) (c : Board n p) (dst : Fin p) :
    belowBoard b (place c d dst) = place (belowBoard b c) ⟨d.val, hd⟩ dst := by
  funext i
  simp only [belowBoard, place]
  have he : belowIndex b i = d ↔ i = ⟨d.val, hd⟩ := by simp [belowIndex, Fin.ext_iff]
  simp [he]
theorem below_place_dropped (b d : Fin n) (hd : ¬ d.val < b.val) (c : Board n p)
    (dst : Fin p) : belowBoard b (place c d dst) = belowBoard b c := by
  funext i
  have he : belowIndex b i ≠ d := by
    intro h
    exact hd ((congrArg Fin.val h) ▸ i.isLt)
  simp [belowBoard, place, he]
theorem project_below (b : Fin n) (c : Board n p) (ms : List (Move n p)) (h : LegalPath c ms) :
    LegalPath (belowBoard b c) (belowMoves b ms) ∧
    run (belowBoard b c) (belowMoves b ms) = belowBoard b (run c ms) := by
  induction ms generalizing c with
  | nil => exact ⟨True.intro, rfl⟩
  | cons m ms ih =>
    obtain ⟨d, dst⟩ := m
    obtain ⟨hl, he⟩ := ih (place c d dst) h.2
    by_cases hd : d.val < b.val
    · have hmove : Legal (belowBoard b c) (⟨d.val, hd⟩, dst) :=
        ⟨h.1.1, fun i hi => h.1.2 (belowIndex b i) hi⟩
      rw [below_place_kept b d hd] at hl he
      simpa [belowMoves, hd, LegalPath, run] using And.intro (And.intro hmove hl) he
    · rw [below_place_dropped b d hd] at hl he
      simpa [belowMoves, hd, run] using And.intro hl he
theorem below_retains_visit {b : Fin n} (i : Fin b.val) {ms : List (Move n p)}
    (moved : ∃ m ∈ ms, m.1 = belowIndex b i) :
    ∃ m ∈ belowMoves b ms, m.1 = i := by
  induction ms with
  | nil => simp at moved
  | cons m ms ih =>
    obtain ⟨d, dst⟩ := m
    obtain ⟨m, hm, hmoved⟩ := moved
    rcases List.mem_cons.mp hm with h | h
    · subst m
      change d = belowIndex b i at hmoved
      subst d
      simp [belowMoves, belowIndex, i.isLt]
    · obtain ⟨m', hm', hi⟩ := ih ⟨m, h, hmoved⟩
      refine ⟨m', ?_, hi⟩
      by_cases hd : d.val < b.val
      · simpa [belowMoves, hd] using Or.inr hm' (a := m' = (⟨d.val, hd⟩, dst))
      · simpa [belowMoves, hd] using hm'
theorem belowMoves_length_le (b : Fin n) (ms : List (Move n p)) :
    (belowMoves b ms).length ≤ ms.length := by
  induction ms with
  | nil => exact Nat.le_refl _
  | cons m ms ih =>
    obtain ⟨d,dst⟩ := m
    simp only [belowMoves,List.length_cons]
    split <;> (try simp only [List.length_cons]) <;> omega
def EssentialLowerBound (n p G : Nat) : Prop :=
  ∀ (c : Board n p) (ms : List (Move n p)), LegalPath c ms →
    (∀ i, ∃ m ∈ ms, m.1 = i) → G ≤ ms.length
theorem EssentialLowerBound.mono {u y G : Nat} (bound : EssentialLowerBound u p G)
    (le : u ≤ y) : EssentialLowerBound y p G := by
  induction le with
  | refl => exact bound
  | @step y _ ih =>
    intro c ms legal moved
    let b := Fin.last y
    have cost := ih (belowBoard b c) (belowMoves b ms) (project_below b c ms legal).1
      (fun i => below_retains_visit (b := b) i (moved (belowIndex b i)))
    exact Nat.le_trans cost (belowMoves_length_le b ms)
theorem Throughout.finish {A : Board n p → Prop} {c : Board n p} {ms : List (Move n p)}
    (h : Throughout A c ms) : A (run c ms) := by
  induction ms generalizing c with
  | nil => exact h
  | cons m ms ih => exact ih h.2
end Hanoi

namespace Hanoi
variable {n p h : Nat}
theorem path_backwards_counts (c : Board n p) (ms : List (Move n p)) (legal : LegalPath c ms) :
    ∃ back, LegalPath (run c ms) back ∧ run (run c ms) back = c ∧ back.length = ms.length ∧
      ∀ d, back.countP (fun m => m.1 == d)=ms.countP (fun m => m.1 == d) := by
  induction ms generalizing c with
  | nil => exact ⟨[], True.intro, rfl, rfl, by simp⟩
  | cons m ms ih =>
    obtain ⟨d, dst⟩ := m
    obtain ⟨step, tail⟩ := legal
    obtain ⟨back, hb, he, hl, counts⟩ := ih _ tail
    have undo : Legal (place c d dst) (d, c d) := by
      refine ⟨by simpa [place] using Ne.symm step.1, ?_⟩
      intro i hi
      change i < d at hi
      have hd : i ≠ d := by omega
      simpa [place, hd] using (step.2 i hi).symm
    have restore : place (place c d dst) d (c d) = c := by
      funext i
      by_cases hi : i = d <;> simp [place, hi]
    refine ⟨back ++ [(d, c d)], (legalPath_append ..).mpr ⟨hb, ?_⟩, ?_, ?_, ?_⟩
    · rw [show run c ((d, dst) :: ms) = run (place c d dst) ms from rfl, he]
      exact ⟨undo, True.intro⟩
    · simpa only [run_append, run, he] using restore
    · simp [hl]
    · intro i
      simp [List.countP_cons,counts]
theorem path_backwards_with_visits (c : Board n p) (ms : List (Move n p)) (legal : LegalPath c ms) :
    ∃ back, LegalPath (run c ms) back ∧ run (run c ms) back = c ∧ back.length = ms.length ∧
      ∀ d, (∃ m ∈ ms, m.1 = d) → ∃ a ∈ back, a.1 = d := by
  obtain ⟨back,hb,he,len,counts⟩ := path_backwards_counts c ms legal
  refine ⟨back,hb,he,len,fun d ⟨m,hm,eq⟩ => ?_⟩
  have pos : 0 < ms.countP (fun m => m.1 == d) := List.countP_pos_iff.mpr ⟨m,hm,by simp [eq]⟩
  rw [←counts] at pos
  obtain ⟨m,hm,eq⟩ := List.countP_pos_iff.mp pos
  exact ⟨m,hm,by simpa using eq⟩
theorem path_backwards (c : Board n p) (ms : List (Move n p)) (legal : LegalPath c ms) :
    ∃ back, LegalPath (run c ms) back ∧ run (run c ms) back = c ∧ back.length = ms.length := by
  obtain ⟨back,hl,he,hc,_⟩ := path_backwards_with_visits c ms legal
  exact ⟨back,hl,he,hc⟩
theorem project_selected_throughout (f : Fin h → Fin n)
    (order : ∀ i j, i < j → f i < f j) (charge : Fin n → Bool)
    (selected : ∀ i, charge (f i) = true)
    (c : Board n p) (ms : List (Move n p)) (legal : LegalPath c ms)
    (P : Board h p → Prop) (inv : Throughout (fun u => P (u ∘ f)) c ms) :
    ∃ replay, LegalPath (c ∘ f) replay ∧ run (c ∘ f) replay = (run c ms) ∘ f ∧
      replay.length ≤ ms.countP (fun m => charge m.1) ∧ Throughout P (c ∘ f) replay := by
  have inj (i j : Fin h) (he : f i = f j) : i = j := by
    by_cases hl : i < j
    · have := order i j hl; omega
    by_cases hr : j < i
    · have := order j i hr; omega
    omega
  induction ms generalizing c with
  | nil => exact ⟨[], True.intro, rfl, Nat.le_refl _, inv⟩
  | cons m ms ih =>
    obtain ⟨d, dst⟩ := m
    obtain ⟨step, tail⟩ := legal
    obtain ⟨replay, hl, he, count, stays⟩ := ih _ tail inv.2
    by_cases hit : ∃ i, f i = d
    · obtain ⟨i, rfl⟩ := hit
      have update : place c (f i) dst ∘ f = place (c ∘ f) i dst := by
        funext j
        by_cases hj : j = i
        · simp [place, hj]
        · have hne : f j ≠ f i := fun e => hj (inj j i e)
          simp [Function.comp_apply, place, hj, hne]
      rw [update] at hl he stays
      have hmove : Legal (c ∘ f) (i, dst) :=
        ⟨step.1, fun j hj => step.2 (f j) (order j i hj)⟩
      exact ⟨(i, dst) :: replay, ⟨hmove, hl⟩, he,
        by simpa [List.countP_cons, selected] using Nat.succ_le_succ count, inv.1, stays⟩
    · have update : place c d dst ∘ f = c ∘ f := by
        funext i
        have hne : f i ≠ d := fun e => hit ⟨i, e⟩
        simp [Function.comp_apply, place, hne]
      rw [update] at hl he stays
      refine ⟨replay, hl, he, ?_, stays⟩
      simp only [List.countP_cons]
      split <;> omega
theorem project_selected (f : Fin h → Fin n)
    (order : ∀ i j, i < j → f i < f j) (charge : Fin n → Bool)
    (selected : ∀ i, charge (f i) = true)
    (c : Board n p) (ms : List (Move n p)) (legal : LegalPath c ms) :
    ∃ replay, LegalPath (c ∘ f) replay ∧ run (c ∘ f) replay = (run c ms) ∘ f ∧
      replay.length ≤ ms.countP (fun m => charge m.1) := by
  obtain ⟨ys,hl,he,hc,_⟩ := project_selected_throughout f order charge selected c ms legal
    (fun _ => True) (throughout_of_prefixes c ms (fun _ _ _ => True.intro))
  exact ⟨ys,hl,he,hc⟩
theorem choose_below (x : Fin n) (keep : Fin n → Bool) (size : Nat)
    (enough : size ≤ ((List.finRange x.val).filter (keep ∘ belowIndex x)).length) :
    ∃ f : Fin size → Fin n, (∀ i j, i < j → f i < f j) ∧
      (∀ i, f i < x) ∧ ∀ i, keep (f i) = true := by
  let disks := (List.finRange x.val).filter (keep ∘ belowIndex x)
  have sorted : (List.finRange x.val).Pairwise (· < ·) := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    simpa using hij
  have sd : disks.Pairwise (· < ·) := sorted.filter _
  have within (i : Fin size) : i.val < disks.length := Nat.lt_of_lt_of_le i.isLt enough
  let atIndex (i : Fin size) := disks[i.val]'(within i)
  refine ⟨fun i => belowIndex x (atIndex i), ?_, fun i => (atIndex i).isLt, ?_⟩
  · intro i j hij
    exact List.pairwise_iff_getElem.mp sd _ _ (within i) (within j) hij
  · intro i
    have mem : atIndex i ∈ disks := List.getElem_mem (within i)
    exact (List.mem_filter.mp mem).2
def EvacuationLength (h : Nat) (P Q : Fin p) (l : Nat) : Prop :=
  ∃ ms : List (Move h p), LegalPath (fun _ => P) ms ∧
    Evacuated (fun peg => peg ≠ P ∧ peg ≠ Q) (run (fun _ => P) ms) ∧ ms.length = l
theorem least_witness {A : Nat → Prop} (ex : ∃ k, A k) :
    ∃ k, A k ∧ ∀ j, A j → k ≤ j := by
  obtain ⟨k, hk⟩ := ex
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases h : ∃ j, j < k ∧ A j
    · obtain ⟨j, hj, ha⟩ := h
      exact ih j hj ha
    · exact ⟨k, hk, fun j hj => by
        by_cases hlt : j < k
        · exact False.elim (h ⟨j, hlt, hj⟩)
        · omega⟩
noncomputable def evacuationDistance (h : Nat) (P Q : Fin p) : Nat := by
  classical
  exact if ex : ∃ k, EvacuationLength h P Q k then (least_witness ex).choose else 0
theorem evacuationDistance_spec {P Q : Fin p} {l : Nat} (feasible : EvacuationLength h P Q l) :
    EvacuationLength h P Q (evacuationDistance h P Q) ∧ evacuationDistance h P Q ≤ l := by
  have ex : ∃ k, EvacuationLength h P Q k := ⟨l, feasible⟩
  simp only [evacuationDistance, dif_pos ex]
  exact ⟨(least_witness ex).choose_spec.1, (least_witness ex).choose_spec.2 _ feasible⟩
theorem first_disk_move (b : Fin n) (ms : List (Move n p)) (visits : ∃ m ∈ ms, m.1 = b) :
    ∃ pre dst post, ms = pre ++ (b, dst) :: post ∧ ∀ m ∈ pre, m.1 ≠ b := by
  induction ms with
  | nil => simp at visits
  | cons m ms ih =>
    by_cases moves : m.1 = b
    · exact ⟨[], m.2, ms, by cases m; simp_all, by simp⟩
    · obtain ⟨a, ha, hd⟩ := visits
      rcases List.mem_cons.mp ha with h | h
      · exact False.elim (moves (h ▸ hd))
      · obtain ⟨pre, dst, post, eq, fixed⟩ := ih ⟨a, h, hd⟩
        refine ⟨m :: pre, dst, post, by simp [eq], ?_⟩
        intro a ha
        rcases List.mem_cons.mp ha with rfl | h
        · exact moves
        · exact fixed a h
theorem first_departure_charged (b : Fin n) (src : Fin p) (ms : List (Move n p))
    (legal : LegalPath (fun _ => src) ms) (visits : ∃ m ∈ ms, m.1 = b)
    (charge : Fin n → Bool) (selected : ∀ d, d ≤ b → charge d = true) :
    ∃ Q l, src ≠ Q ∧ EvacuationLength b.val src Q l ∧ l + 1 ≤ ms.countP (fun m => charge m.1) := by
  obtain ⟨pre, dst, post, rfl, fixed⟩ := first_disk_move b ms visits
  have ⟨hp, ht⟩ := (legalPath_append ..).mp legal
  have hm := ht.1
  have still := run_stationary (fun _ => src) b pre fixed
  have ⟨replay, hl, he, cost⟩ := project_selected (belowIndex b) (fun _ _ h => h)
    charge (fun i => selected _ (Nat.le_of_lt i.isLt)) _ pre hp
  have feasible : EvacuationLength b.val src dst replay.length := by
    refine ⟨replay, hl, ?_, rfl⟩
    change Evacuated _ (run ((fun _ => src) ∘ belowIndex b) replay)
    rw [he]
    intro i
    simpa [Function.comp_apply, still] using hm.2 (belowIndex b i) i.isLt
  refine ⟨dst, replay.length, by simpa [still] using hm.1, feasible, ?_⟩
  simp only [List.countP_append,List.countP_cons,selected b (Fin.le_refl b),if_true]
  omega
def withBase (c : Board n p) (base : Fin p) : Board (n+1) p :=
  Fin.lastCases (motive := fun _ => Fin p) base c
theorem base_const (P : Fin p) :
    withBase (n := n) (fun _ => P) P = fun _ => P := by
  funext i
  exact Fin.lastCases (by simp [withBase]) (fun j => by simp [withBase]) i
theorem lift_over_base (c : Board n p) (base : Fin p) (ms : List (Move n p))
    (legal : LegalPath c ms) :
    ∃ lifted, LegalPath (withBase c base) lifted ∧
      run (withBase c base) lifted = withBase (run c ms) base ∧ lifted.length = ms.length := by
  induction ms generalizing c with
  | nil => exact ⟨[], True.intro, rfl, rfl⟩
  | cons m ms ih =>
    obtain ⟨d, dst⟩ := m
    have ⟨step, tail⟩ := legal
    have update : place (withBase c base) d.castSucc dst = withBase (place c d dst) base := by
      funext i
      apply Fin.lastCases (motive := fun i =>
        place (withBase c base) d.castSucc dst i = withBase (place c d dst) base i) _ _ i
      · have ne : Fin.last n ≠ d.castSucc := by have := Fin.castSucc_lt_last d; omega
        simp [place, withBase, ne]
      · intro j; simp [place, withBase, Fin.castSucc_inj]
    have canMove : Legal (withBase c base) (d.castSucc, dst) := by
      refine ⟨by simpa [withBase] using step.1, ?_⟩
      intro i hi
      change i < d.castSucc at hi
      have small : i.val < n := Nat.lt_trans hi d.isLt
      let j : Fin n := ⟨i.val, small⟩
      have eq : i = j.castSucc := Fin.ext rfl
      have hj : j < d := hi
      simpa [eq, withBase] using step.2 j hj
    obtain ⟨rest, hl, he, hc⟩ := ih _ tail
    rw [← update] at hl he
    exact ⟨(d.castSucc, dst) :: rest, ⟨canMove, hl⟩, he, by simp [hc]⟩
theorem rename_pegs (σ : Fin p → Fin p) (inj : ∀ a b, σ a = σ b → a = b)
    (c : Board n p) (ms : List (Move n p)) (legal : LegalPath c ms) :
    ∃ mapped, LegalPath (σ ∘ c) mapped ∧ run (σ ∘ c) mapped = σ ∘ run c ms ∧
      mapped.length = ms.length := by
  have preserves {a b} (h : a ≠ b) : σ a ≠ σ b := fun e => h (inj a b e)
  induction ms generalizing c with
  | nil => exact ⟨[], True.intro, rfl, rfl⟩
  | cons m ms ih =>
    obtain ⟨d, dst⟩ := m
    have ⟨step, tail⟩ := legal
    have move : Legal (σ ∘ c) (d, σ dst) :=
      ⟨preserves step.1, fun i hi => ⟨preserves (step.2 i hi).1, preserves (step.2 i hi).2⟩⟩
    have update : place (σ ∘ c) d (σ dst) = σ ∘ place c d dst := by
      funext i
      by_cases hd : i = d <;> simp [Function.comp_apply, place, hd]
    obtain ⟨rest, hl, he, hc⟩ := ih _ tail
    rw [← update] at hl he
    exact ⟨(d,σ dst) :: rest, ⟨move, hl⟩, he, by simp [hc]⟩
theorem tower_from_evacuation {P Q : Fin p} (distinct : P ≠ Q) {l : Nat}
    (feasible : EvacuationLength h P Q l) :
    ∃ ms : List (Move (h+1) p), LegalPath (fun _ => P) ms ∧
      run (fun _ => P) ms = (fun _ => Q) ∧ ms.length = 2*l+1 := by
  obtain ⟨out, legal, empty, lengthEq⟩ := feasible
  let start : Board h p := fun _ => P
  let cleared := run start out
  let swap := fun a : Fin p => if a = P then Q else if a = Q then P else a
  have twice (a : Fin p) : swap (swap a) = a := by
    by_cases hp : a = P <;> by_cases hq : a = Q <;> simp_all [swap, Ne.symm distinct]
  have inj (a b : Fin p) (e : swap a = swap b) : a = b := by
    simpa only [twice] using congrArg swap e
  have stable : swap ∘ cleared = cleared := by
    funext i
    have ⟨u, v⟩ := empty i
    change cleared i ≠ P at u
    change cleared i ≠ Q at v
    simp [Function.comp_apply, swap, u, v]
  obtain ⟨back, hb, he, nb⟩ := path_backwards start out legal
  obtain ⟨ret, hr, er, nr⟩ := rename_pegs swap inj cleared back hb
  rw [stable] at hr er
  have endRet : run cleared ret = fun _ => Q := by
    change run cleared back = start at he
    simpa [he, start, Function.comp_def, swap] using er
  obtain ⟨first, hfirst, efirst, nfirst⟩ := lift_over_base start P out legal
  obtain ⟨last, hlast, elast, nlast⟩ := lift_over_base cleared Q ret hr
  rw [endRet, base_const] at elast
  change run (withBase start P) first = withBase cleared P at efirst
  have starts : withBase start P = fun _ => P := base_const P
  rw [starts] at hfirst efirst
  let big := Fin.last h
  have pivot : Legal (withBase cleared P) (big,Q) := by
    refine ⟨by simpa [withBase, big] using distinct, ?_⟩
    intro i hi
    change i < Fin.last h at hi
    let j : Fin h := ⟨i.val, hi⟩
    have eq : i = j.castSucc := Fin.ext rfl
    simpa [eq, withBase, big] using (show cleared j ≠ P ∧ cleared j ≠ Q from empty j)
  have switched : place (withBase cleared P) big Q = withBase cleared Q := by
    funext i
    apply Fin.lastCases (motive := fun i =>
      place (withBase cleared P) big Q i = withBase cleared Q i) _ _ i
    · simp [big, withBase, place]
    · intro j
      have ne : j.castSucc ≠ big := by have := Fin.castSucc_lt_last j; dsimp [big]; omega
      simp [place, withBase, ne]
  refine ⟨first ++ (big,Q) :: last, (legalPath_append ..).mpr ⟨hfirst, ?_⟩, ?_, ?_⟩
  · rw [efirst]
    exact ⟨pivot, switched ▸ hlast⟩
  · simpa only [run_append, efirst, run, switched] using elast
  · simp only [List.length_append, List.length_cons]
    omega
def TowerLowerBound (n p H : Nat) : Prop :=
  ∀ (P Q : Fin p), P ≠ Q → ∀ ms : List (Move n p), LegalPath (fun _ => P) ms →
    run (fun _ => P) ms = (fun _ => Q) → H ≤ ms.length
theorem tower_bound_at_evacuation {P Q : Fin p} {l H : Nat} (distinct : P ≠ Q)
    (feasible : EvacuationLength h P Q l) (lower : TowerLowerBound (h+1) p H) :
    H ≤ 2*l + 1 := by
  obtain ⟨ms, legal, reached, len⟩ := tower_from_evacuation distinct feasible
  simpa [len] using lower P Q distinct ms legal reached
theorem shortest_of_evacuation {A X : Fin p} {l : Nat} (path : EvacuationLength n A X l) :
    ∃ ms : List (Move n p), Shortest (fun q => q ≠ A ∧ q ≠ X) (fun _ => A) ms ∧ ms.length ≤ l := by
  obtain ⟨⟨ms,legal,finish,len⟩,best⟩ := evacuationDistance_spec path
  refine ⟨ms,⟨legal,finish,fun xs hx ex => ?_⟩,by omega⟩
  have feasible : EvacuationLength n A X xs.length := ⟨xs,hx,ex,rfl⟩
  rw [len]; exact (evacuationDistance_spec feasible).2
theorem short_evacuation_of_tower_failure {H : Nat} (failure : ¬ TowerLowerBound (n+1) p H) :
    ∃ (A X : Fin p) (ms : List (Move n p)), A ≠ X ∧
      Shortest (fun q => q ≠ A ∧ q ≠ X) (fun _ => A) ms ∧ 2*ms.length+1 < H := by
  classical
  simp only [TowerLowerBound,Classical.not_forall,Classical.not_imp,Nat.not_le] at failure
  obtain ⟨src,dst,ne,ms,legal,endEq,short⟩ := failure
  let b := Fin.last n
  have moved (peg : Fin p) (xs : List (Move (n+1) p)) (diff : run (fun _ => peg) xs b ≠ peg) :
      ∃ m ∈ xs, m.1=b := by
    by_cases h : ∃ m ∈ xs, m.1=b
    · exact h
    · exact False.elim (diff (run_stationary _ b xs (fun m hm eq => h ⟨m,hm,eq⟩)))
  obtain ⟨front,tgt,tail,rfl,fixed⟩ := first_disk_move b ms (moved src ms (by rw [endEq]; exact ne.symm))
  obtain ⟨hl,hr⟩ := (legalPath_append ..).mp legal
  have first := (legalPath_append (fun _ => src) front [(b,tgt)]).mpr ⟨hl,hr.1,True.intro⟩
  obtain ⟨q₁,l₁,ne₁,path₁,cost₁⟩ := first_departure_charged b src _ first
    ⟨_,List.mem_append_right _ (List.mem_cons_self (a := (b,tgt))),rfl⟩ (fun _ => true) (fun _ _ => rfl)
  obtain ⟨back,hb,restore,nb⟩ := path_backwards _ _ hr
  rw [run_append] at endEq
  rw [endEq] at hb restore
  have diff : run (fun _ => dst) back b ≠ dst := by rw [restore,run_stationary _ b front fixed]; exact ne
  obtain ⟨q₂,l₂,ne₂,path₂,cost₂⟩ := first_departure_charged b dst _ hb (moved dst back diff)
    (fun _ => true) (fun _ _ => rfl)
  simp at cost₁ cost₂ nb short
  by_cases left : l₁ ≤ l₂
  · obtain ⟨out,best,len⟩ := shortest_of_evacuation path₁
    exact ⟨src,q₁,out,ne₁,best,by omega⟩
  · obtain ⟨out,best,len⟩ := shortest_of_evacuation path₂
    exact ⟨dst,q₂,out,ne₂,best,by omega⟩
def throughBoard (x : Fin n) (c : Board n p) : Board (x.val+1) p :=
  fun i => c ⟨i.val, Nat.lt_of_lt_of_le i.isLt x.isLt⟩
def padded (n : Nat) (c : Board h p) (P : Fin p) : Board n p :=
  fun i => if hi : i.val < h then c ⟨i.val, hi⟩ else P
theorem lift_padded (c : Board h p) (P : Fin p) (ms : List (Move h p))
    (legal : LegalPath c ms) (hn : h ≤ n) :
    ∃ lifted, LegalPath (padded n c P) lifted ∧
      run (padded n c P) lifted = padded n (run c ms) P ∧ lifted.length = ms.length := by
  obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction extra with
  | zero =>
    have same (a : Board h p) : padded h a P = a := by funext i; simp [padded, i.isLt]
    exact ⟨ms, by simpa [same] using legal, by simp [same], rfl⟩
  | succ k ih =>
    have grow (a : Board h p) : padded (h+k+1) a P = withBase (padded (h+k) a P) P := by
      funext i
      apply Fin.lastCases (motive := fun i =>
        padded (h+k+1) a P i = withBase (padded (h+k) a P) P i) _ _ i
      · simp [padded, withBase, show ¬ h+k < h by omega]
      · intro j; simp [padded, withBase]
    obtain ⟨small, hl, he, hc⟩ := ih (by omega)
    obtain ⟨big, hb, endBig, nbig⟩ := lift_over_base _ P small hl
    refine ⟨big, ?_, ?_, nbig.trans hc⟩
    · change LegalPath (padded (h+k+1) c P) big
      rwa [grow]
    · change run (padded (h+k+1) c P) big = padded (h+k+1) (run c ms) P
      simpa only [grow, he] using endBig
def largerOutside (x b : Fin n) (P : Fin p) (mark : Board n p) (i : Fin n) : Bool :=
  decide (x < i ∧ i < b ∧ mark i ≠ P)
def countBelow (b : Fin n) (Y : Fin n → Bool) :=
  (List.finRange b.val).countP (Y ∘ belowIndex b)
theorem prepare_retained (x b : Fin n) (P : Fin p) (mark : Board n p)
    (prep : List (Move (x.val+1) p))
    (legal : LegalPath (throughBoard x mark) prep)
    (prepared : run (throughBoard x mark) prep = fun _ => P) :
    let Y := largerOutside x b P mark
    ∃ (f : Fin (b.val-countBelow b Y) → Fin n) (short : List (Move (b.val-countBelow b Y) p)),
      (∀ i j, i < j → f i < f j) ∧ (∀ i, f i < b) ∧ LegalPath (mark ∘ f) short ∧
      run (mark ∘ f) short = (fun _ => P) ∧ short.length ≤ prep.length := by
  let Y := largerOutside x b P mark
  let keep := fun i => !(Y i)
  have partition := List.length_eq_countP_add_countP (Y ∘ belowIndex b) (l := List.finRange b.val)
  have total : b.val = countBelow b Y + ((List.finRange b.val).filter (keep ∘ belowIndex b)).length := by
    simpa [countBelow, keep, Function.comp_def, List.countP_eq_length_filter] using partition
  obtain ⟨f, order, small, kept⟩ := choose_below b keep (b.val-countBelow b Y) (by omega)
  obtain ⟨lifted, hl, he, hc⟩ := lift_padded (throughBoard x mark) P prep legal x.isLt
  obtain ⟨short, hs, es, ns⟩ := project_selected f order (fun _ => true) (fun _ => rfl) _ _ hl
  have agree : padded n (throughBoard x mark) P ∘ f = mark ∘ f := by
    funext i
    by_cases hi : (f i).val < x.val+1
    · simp [Function.comp_apply, padded, hi, throughBoard]
    · have hg : x < f i := by omega
      have atP : mark (f i) = P := by
        have hk := kept i
        simpa [keep, Y, largerOutside, hg, small i] using hk
      simp [Function.comp_apply, padded, hi, atP]
  rw [agree] at hs es
  refine ⟨f, short, order, small, hs, ?_, ?_⟩
  · rw [es, he, prepared]
    funext i
    simp [Function.comp_apply, padded]
  · simpa [hc] using ns
end Hanoi

namespace Hanoi
variable {n p j k : Nat}
def movesOf (ds : List (Fin n)) (ms : List (Move n p)) :=
  ms.countP (fun m => decide (m.1 ∈ ds))
def weightSum {α : Type} (w : α → Nat) : List α → Nat
  | [] => 0
  | a :: as => w a + weightSum w as
theorem weight_counts_moves (ms : List (Move n p)) (ds : List (Fin n)) (nodup : ds.Nodup) :
    weightSum (fun d => movesOf [d] ms) ds = movesOf ds ms := by
  induction ds with
  | nil => simp [movesOf, weightSum]
  | cons d ds ih =>
    have ⟨fresh, tail⟩ := List.nodup_cons.mp nodup
    rw [weightSum, ih tail]
    clear ih
    induction ms with
    | nil => rfl
    | cons m ms im =>
      simp only [movesOf, List.countP_cons] at im ⊢
      by_cases hd : m.1 = d <;> by_cases ht : m.1 ∈ ds <;>
        simp_all [List.mem_cons] <;> omega
theorem movesOf_cons (ms : List (Move n p)) (d : Fin n) (ds : List (Fin n))
    (distinct : (d::ds).Nodup) : movesOf (d::ds) ms = movesOf [d] ms + movesOf ds ms := by
  rw [←weight_counts_moves ms _ distinct,←weight_counts_moves ms ds (List.nodup_cons.mp distinct).2]
  rfl
def Reach (a b : Board n p) (budget : Nat) : Prop :=
  ∃ ms, LegalPath a ms ∧ run a ms = b ∧ ms.length ≤ budget
theorem Reach.refl (a : Board n p) : Reach a a 0 := ⟨[], True.intro, rfl, Nat.le_refl _⟩
theorem Reach.weaken {a b : Board n p} {l L : Nat} (r : Reach a b l) (le : l ≤ L) : Reach a b L := by
  obtain ⟨ms, hl, he, hc⟩ := r
  exact ⟨ms, hl, he, Nat.le_trans hc le⟩
theorem Reach.trans {a b c : Board n p} {s t : Nat}
    (u : Reach a b s) (v : Reach b c t) : Reach a c (s+t) := by
  obtain ⟨xs, hx, rfl, lx⟩ := u
  obtain ⟨ys, hy, he, ly⟩ := v
  exact ⟨xs ++ ys, (legalPath_append ..).mpr ⟨hx,hy⟩, by rwa [run_append],
    by simpa using Nat.add_le_add lx ly⟩
theorem Reach.back {a b : Board n p} {s : Nat} (r : Reach a b s) : Reach b a s := by
  obtain ⟨ms, hl, rfl, hc⟩ := r
  obtain ⟨back, hb, he, hlen⟩ := path_backwards _ _ hl
  exact ⟨back, hb, he, hlen ▸ hc⟩
def joinRanks {α : Type} (lo : Fin j → α) (hi : Fin k → α) (i : Fin (j+k)) : α :=
  if h : i.val < j then lo ⟨i.val,h⟩ else hi ⟨i.val-j, by omega⟩
def omitPeg {k : Nat} (P a : Fin (k+2)) : Fin (k+1) :=
  if h : a.val < P.val then ⟨a.val, by have := P.isLt; omega⟩ else ⟨a.val-1, by have := a.isLt; omega⟩
theorem omit_inj {k : Nat} {P a b : Fin (k+2)} (ha : a ≠ P) (hb : b ≠ P)
    (e : omitPeg P a = omitPeg P b) : a = b := by
  have hv := congrArg Fin.val e
  unfold omitPeg at hv
  split at hv <;> split at hv <;> simp only at hv <;> omega
variable {sides : Nat}
theorem rank_order (ds : List (Fin n)) (sorted : ds.Pairwise (· < ·))
    (i t : Fin ds.length) (h : i < t) : ds.get i < ds.get t :=
  List.pairwise_iff_getElem.mp sorted _ _ i.isLt t.isLt h
theorem Reach.above_fixed {a b : Board j p} {l : Nat} (r : Reach a b l) (base : Board k p) :
    Reach (joinRanks a base) (joinRanks b base) l := by
  obtain ⟨ms, legal, rfl, cost⟩ := r
  suffices h : Reach (joinRanks a base) (joinRanks (run a ms) base) ms.length from h.weaken cost
  clear cost
  induction ms generalizing a with
  | nil => exact Reach.refl _
  | cons m ms ih =>
    obtain ⟨d,dst⟩ := m
    let t : Fin (j+k) := ⟨d.val, by omega⟩
    have here : joinRanks a base t = a d := by simp [t, joinRanks, d.isLt]
    have step : Legal (joinRanks a base) (t,dst) := by
      refine ⟨by simpa [here] using legal.1.1, ?_⟩
      intro i hi
      change i.val < d.val at hi
      have lo : i.val < j := Nat.lt_trans hi d.isLt
      simpa [t, joinRanks, lo, d.isLt] using legal.1.2 (⟨i.val,lo⟩ : Fin j) hi
    have update : place (joinRanks a base) t dst = joinRanks (place a d dst) base := by
      funext i
      by_cases hi : i.val < j
      · simp [joinRanks, place, hi, Fin.ext_iff, t]
      · have ne : i ≠ t := by intro e; exact hi (e ▸ d.isLt)
        simp [joinRanks, place, hi, ne]
    obtain ⟨rest, hl, he, len⟩ := ih legal.2
    rw [← update] at hl he
    exact ⟨(t,dst) :: rest, ⟨step, hl⟩, he, Nat.succ_le_succ len⟩
def EmptyPeg (c : Board j p) := ∃ q, ∀ i, c i ≠ q
structure TrackingCosts (j p F : Nat) : Prop where
  transfer : ∀ a b : Fin p, Reach (n := j) (fun _ => a) (fun _ => b) F
  gather : ∀ (c : Board j p), EmptyPeg c → ∀ a, Reach c (fun _ => a) (3*F)
abbrev FourPegCosts (j F : Nat) := TrackingCosts j 4 F
inductive MarkKind where
  | ordinary | designated | auxiliary
  deriving DecidableEq
structure ParkingBlock (n : Nat) (sides : Nat := 3) where
  park : Fin (sides+1)
  moves : List (Move n (sides+2))
  kind : MarkKind := .ordinary
def outsideCandidates (x b : Fin n) (P : Fin p) (mark : Board n p) :=
  ((List.finRange b.val).map (belowIndex b)).filter (largerOutside x b P mark)
theorem outsideCandidates_spec (x b : Fin n) (P : Fin p) (mark : Board n p) (ms : List (Move n p)) :
    let Y := outsideCandidates x b P mark
    Y.Nodup ∧ Y.length = countBelow b (largerOutside x b P mark) ∧
      (∀ d, d ∈ Y ↔ largerOutside x b P mark d = true) ∧
      movesOf Y ms = ms.countP (fun m => largerOutside x b P mark m.1) := by
  let Y := outsideCandidates x b P mark
  have mem (d : Fin n) : d ∈ Y ↔ largerOutside x b P mark d = true := by
    refine ⟨fun hm => (List.mem_filter.mp hm).2, fun hd => List.mem_filter.mpr ⟨?_,hd⟩⟩
    have below := (of_decide_eq_true hd).2.1
    let i : Fin b.val := ⟨d.val,below⟩
    have memRange : i ∈ List.finRange b.val := by
      have hi : i.val < (List.finRange b.val).length := by simp
      simpa using List.getElem_mem (l := List.finRange b.val) hi
    exact List.mem_map.mpr ⟨i,memRange,rfl⟩
  have sorted : ((List.finRange b.val).map (belowIndex b)).Pairwise (· < ·) := by
    apply List.pairwise_iff_getElem.mpr
    intro i t hi ht h
    simpa [belowIndex, Fin.lt_def] using h
  refine ⟨(sorted.filter _).imp (fun h => by omega), ?_, mem, ?_⟩
  · simp [outsideCandidates, countBelow, ← List.countP_eq_length_filter, List.countP_map, Function.comp_def]
  · unfold movesOf
    have eq : (fun m : Move n p => decide (m.1 ∈ Y)) = (fun m => largerOutside x b P mark m.1) := by
      funext m
      simp [mem m.1]
    exact congrArg (fun pred => ms.countP pred) eq
end Hanoi

namespace Hanoi
variable {j k p : Nat}
def lowPart (c : Board (j+k) p) : Board j p := fun i => c ⟨i.val, by omega⟩
def highPart (c : Board (j+k) p) : Board k p := fun i => c ⟨j+i.val, by omega⟩
theorem split_board (c : Board (j+k) p) : joinRanks (lowPart c) (highPart c) = c := by
  funext i
  simp only [joinRanks, lowPart, highPart]; split
  · rfl
  · congr 1; apply Fin.ext; simp only; omega
theorem uniform (a : Fin p) :
    joinRanks (j := j) (k := k) (fun _ => a) (fun _ => a) = fun _ => a := by
  funext i; simp [joinRanks]
def includePeg (P : Fin (p+1)) (a : Fin p) : Fin (p+1) :=
  if a.val < P.val then ⟨a.val, by omega⟩ else ⟨a.val+1, by omega⟩
def removePeg (P a : Fin (p+1)) (ha : a ≠ P) : Fin p :=
  if h : a.val < P.val then ⟨a.val, by have := P.isLt; omega⟩ else ⟨a.val-1, by have := a.isLt; omega⟩
theorem include_inj (P : Fin (p+1)) (a b : Fin p) (e : includePeg P a = includePeg P b) : a = b := by
  have v := congrArg Fin.val e
  unfold includePeg at v; split at v <;> split at v <;> simp only at v <;> omega
theorem include_other (P : Fin (p+1)) (a : Fin p) : P ≠ includePeg P a := by
  intro e; have v := congrArg Fin.val e
  unfold includePeg at v; split at v <;> simp only at v <;> omega
theorem include_remove (P a : Fin (p+1)) (h : a ≠ P) : includePeg P (removePeg P a h) = a := by
  apply Fin.ext
  by_cases ha : a.val < P.val
  · simp [includePeg, removePeg, ha]
  · have le : P.val ≤ a.val-1 := by omega
    simp [includePeg, removePeg, ha, show ¬a.val-1 < P.val by omega]; omega
theorem under_parked {a b : Board k p} {l : Nat} (r : Reach a b l) (P : Fin (p+1)) :
    Reach (joinRanks (j := j) (fun _ => P) (includePeg P ∘ a))
      (joinRanks (fun _ => P) (includePeg P ∘ b)) l := by
  obtain ⟨ms, hl, rfl, count⟩ := r
  suffices path : Reach (joinRanks (j := j) (fun _ => P) (includePeg P ∘ a))
      (joinRanks (fun _ => P) (includePeg P ∘ run a ms)) ms.length from path.weaken count
  clear count
  induction ms generalizing a with
  | nil => exact Reach.refl _
  | cons m ms ih =>
    obtain ⟨d,dst⟩ := m
    let t : Fin (j+k) := ⟨j+d.val, by omega⟩
    let board := fun c : Board k p => joinRanks (j := j) (fun _ => P) (includePeg P ∘ c)
    have large : ¬j+d.val < j := by omega
    have sub : j+d.val-j = d.val := by omega
    have here : board a t = includePeg P (a d) := by simp [board, t, joinRanks, large, sub]
    have step : Legal (board a) (t,includePeg P dst) := by
      refine ⟨?_, ?_⟩
      · rw [show (t,includePeg P dst).1 = t from rfl, here]
        exact fun eq => hl.1.1 (include_inj _ _ _ eq)
      · intro i hi
        change i.val < j+d.val at hi
        change board a i ≠ board a t ∧ board a i ≠ includePeg P dst
        rw [here]
        by_cases lo : i.val < j
        · simpa [board, joinRanks, lo] using And.intro (include_other P (a d)) (include_other P dst)
        · let e : Fin k := ⟨i.val-j, by omega⟩
          have less : e < d := by change i.val-j < d.val; omega
          have ⟨u,v⟩ := hl.1.2 e less
          simpa [board, joinRanks, lo, e] using And.intro
            (fun eq => u (include_inj _ _ _ eq)) (fun eq => v (include_inj _ _ _ eq))
    have update : place (board a) t (includePeg P dst) = board (place a d dst) := by
      funext i
      by_cases lo : i.val < j
      · have ne : i ≠ t := by intro eq; have := congrArg Fin.val eq; dsimp [t] at this; omega
        simp [board, joinRanks, lo, place, ne]
      · by_cases eq : i = t
        · subst i; simp [board, joinRanks, t, place, large, sub, Fin.ext_iff]
        · have ne : i.val-j ≠ d.val := by
            intro same
            apply eq; apply Fin.ext; change i.val = j+d.val; omega
          simp [board, joinRanks, lo, place, Fin.ext_iff, ne, eq, t, show i.val ≠ j+d.val by omega]
    obtain ⟨rest, legal, he, len⟩ := ih hl.2
    change LegalPath (board (place a d dst)) rest at legal
    change run (board (place a d dst)) rest = _ at he
    rw [← update] at legal he
    exact ⟨(t,includePeg P dst)::rest, ⟨step,legal⟩, he, Nat.succ_le_succ len⟩
def threeCost : Nat → Nat
  | 0 => 0
  | n+1 => 2*threeCost n+1
theorem threeCost_eq (n : Nat) : threeCost n = 2^n-1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [threeCost, ih, Nat.pow_succ]; have := Nat.two_pow_pos n; omega
theorem spare_peg {p : Nat} (hp : 3 ≤ p) (a b : Fin p) :
    ∃ s : Fin p, s ≠ a ∧ s ≠ b := by
  by_cases h0 : a.val ≠ 0 ∧ b.val ≠ 0
  · exact ⟨⟨0,by omega⟩, by simp [Fin.ext_iff]; omega, by simp [Fin.ext_iff]; omega⟩
  by_cases h1 : a.val ≠ 1 ∧ b.val ≠ 1
  · exact ⟨⟨1,by omega⟩, by simp [Fin.ext_iff]; omega, by simp [Fin.ext_iff]; omega⟩
  exact ⟨⟨2,by omega⟩, by simp [Fin.ext_iff]; omega, by simp [Fin.ext_iff]; omega⟩
theorem move_base {p n : Nat} (s old target : Fin (p+1))
    (so : s ≠ old) (st : s ≠ target) (different : old ≠ target) :
    Reach (joinRanks (j := n) (k := 1) (fun _ => s) (fun _ => old))
      (joinRanks (fun _ => s) (fun _ => target)) 1 := by
  let u := removePeg s old (Ne.symm so)
  let v := removePeg s target (Ne.symm st)
  have uv : u ≠ v := by
    intro eq
    have e := congrArg (includePeg s) eq
    exact different (by simpa [u,v,include_remove] using e)
  have one : Reach (n := 1) (fun _ => u) (fun _ => v) 1 := by
    refine ⟨[(0,v)], ⟨⟨uv, ?_⟩, True.intro⟩, ?_, Nat.le_refl _⟩
    · intro i hi; change i.val < 0 at hi; omega
    · funext i; have eq : i = 0 := by omega
      simp [run,place,eq]
  simpa only [Function.comp_def,u,v,include_remove] using under_parked (j := n) one s
theorem gather_three (n : Nat) (c : Board n 3) (target : Fin 3) :
    Reach c (fun _ => target) (threeCost n) := by
  induction n generalizing target with
  | zero =>
    have eq : c = fun _ => target := funext (fun i => Fin.elim0 i)
    rw [eq]; exact Reach.refl _
  | succ n ih =>
    let old := highPart (j := n) (k := 1) c 0
    have base : highPart (j := n) (k := 1) c = fun _ => old := by
      funext i; have eq : i = 0 := by omega
      rw [eq]
    by_cases same : old = target
    · have small := (ih (lowPart (k := 1) c) target).above_fixed (highPart (j := n) c)
      rw [split_board, base, same, uniform] at small
      exact small.weaken (by simp [threeCost]; omega)
    · obtain ⟨s, so, st⟩ := spare_peg (by decide) old target
      have s1 := (ih (lowPart (k := 1) c) s).above_fixed (highPart (j := n) c)
      rw [split_board, base] at s1
      have pivot := move_base (n := n) s old target so st same
      have s2 := (ih (fun _ => s) target).above_fixed (k := 1) (fun _ => target)
      rw [uniform] at s2
      exact ((s1.trans pivot).trans s2).weaken (by simp [threeCost]; omega)
theorem three_transfer (n : Nat) (a b : Fin 3) :
    Reach (n := n) (fun _ => a) (fun _ => b) (2^n-1) := by
  simpa only [threeCost_eq] using gather_three n (fun _ => a) b
inductive FourSplitPlan : Nat → Nat → Prop where
  | empty : FourSplitPlan 0 0
  | split {u f : Nat} (v : Nat) (small : FourSplitPlan u f) :
      FourSplitPlan (u+(v+1)) (2*f + (2^(v+1)-1))
theorem gather_around_park (c : Board k 4) (Q T : Fin 4)
    (outside : ∀ i, c i ≠ Q) (target : T ≠ Q) :
    Reach (joinRanks (j := j) (fun _ => Q) c) (joinRanks (fun _ => Q) (fun _ => T)) (2^k-1) := by
  let moved : Board k 3 := fun i => removePeg Q (c i) (outside i)
  have back : includePeg Q ∘ moved = c := by funext i; simp [moved, include_remove]
  have lifted := under_parked (j := j) (gather_three k moved (removePeg Q T target)) Q
  simpa [back, Function.comp_def, moved, include_remove, threeCost_eq] using lifted
theorem costs_of_four_plan {n f : Nat} (plan : FourSplitPlan n f) : FourPegCosts n f := by
  induction plan with
  | empty =>
    have unique (a b : Board 0 4) : a = b := funext (fun i => Fin.elim0 i)
    constructor
    · intro a b; rw [unique (fun _ : Fin 0 => a) (fun _ => b)]; exact Reach.refl _
    · intro c _ a; rw [unique c (fun _ => a)]; exact Reach.refl _
  | @split u f v _ ih =>
    let g := 2^(v+1)-1
    have transfer (a b : Fin 4) :
        Reach (n := u+(v+1)) (fun _ => a) (fun _ => b) (2*f+g) := by
      obtain ⟨Q,qa,qb⟩ := spare_peg (by decide) a b
      have first := (ih.transfer a Q).above_fixed (k := v+1) (fun _ => a)
      have middle := gather_around_park (j := u) (k := v+1) (fun _ => a) Q b (fun _ => Ne.symm qa) (Ne.symm qb)
      have last := (ih.transfer Q b).above_fixed (k := v+1) (fun _ => b)
      rw [uniform] at first last
      exact ((first.trans middle).trans last).weaken (by dsimp [g]; omega)
    refine ⟨transfer, ?_⟩
    intro c empty target
    obtain ⟨Q,unused⟩ := empty
    obtain ⟨alt,other,_⟩ := spare_peg (by decide) Q Q
    let T := if target = Q then alt else target
    have ht : T ≠ Q := by by_cases h : target = Q <;> simp [T, h, other]
    have lowEmpty : EmptyPeg (lowPart (j := u) (k := v+1) c) := ⟨Q, fun i => unused _⟩
    have small := (ih.gather _ lowEmpty Q).above_fixed (highPart c)
    rw [split_board] at small
    have middle := gather_around_park (j := u) (highPart (j := u) c) Q T (fun i => unused _) ht
    have last := (ih.transfer Q T).above_fixed (k := v+1) (fun _ => T)
    rw [uniform] at last
    exact (((small.trans middle).trans last).trans (transfer T target)).weaken (by dsimp [g]; omega)
theorem has_plan (n : Nat) : ∃ l, FourSplitPlan n l := by
  cases n with
  | zero => exact ⟨_, .empty⟩
  | succ n => exact ⟨2^(n+1)-1, by simpa using FourSplitPlan.split (u := 0) n .empty⟩
noncomputable def frameFour (n : Nat) := (least_witness (has_plan n)).choose
theorem frameFour_spec (n : Nat) :
    FourSplitPlan n (frameFour n) ∧ ∀ l, FourSplitPlan n l → frameFour n ≤ l :=
  (least_witness (has_plan n)).choose_spec
theorem frameFour_costs (n : Nat) : FourPegCosts n (frameFour n) :=
  costs_of_four_plan (frameFour_spec n).1
theorem split_transfer {p u k f g : Nat} (hp : 3 ≤ p+1)
    (small : ∀ a b : Fin (p+1), Reach (n := u) (fun _ => a) (fun _ => b) f)
    (large : ∀ a b : Fin p, Reach (n := k) (fun _ => a) (fun _ => b) g)
    (a b : Fin (p+1)) :
    Reach (n := u+k) (fun _ => a) (fun _ => b) (2*f+g) := by
  obtain ⟨s,sa,sb⟩ := spare_peg hp a b
  have first := (small a s).above_fixed (k := k) (fun _ => a)
  have mid := under_parked (j := u) (large (removePeg s a sa.symm) (removePeg s b sb.symm)) s
  simp only [Function.comp_def,include_remove] at mid
  have last := (small s b).above_fixed (k := k) (fun _ => b)
  rw [uniform] at first last
  exact ((first.trans mid).trans last).weaken (by omega)
theorem split_transfer_five {u f : Nat} (k : Nat)
    (small : ∀ a b : Fin 5, Reach (n := u) (fun _ => a) (fun _ => b) f) (a b : Fin 5) :
    Reach (n := u+k) (fun _ => a) (fun _ => b) (2*f+frameFour k) :=
  split_transfer (by decide) small (frameFour_costs k).transfer a b
def ChangingPath (n p f : Nat) := ∀ hole : Fin p, ∃ c d : Board n p,
  (∀ i, c i ≠ hole) ∧ (∀ i, c i ≠ d i) ∧ Reach c d f
def swapPeg (s t x : Fin p) := if x=s then t else if x=t then s else x
theorem swap_inj (s t a b : Fin p) (e : swapPeg s t a=swapPeg s t b) : a=b := by
  have twice (x : Fin p) : swapPeg s t (swapPeg s t x)=x := by
    by_cases eq : s=t
    · subst t; by_cases h : x=s <;> simp [swapPeg,h]
    · by_cases h : x=s <;> by_cases j : x=t <;> simp_all [swapPeg,Ne.symm eq]
  simpa only [twice] using congrArg (swapPeg s t) e
theorem rename_reach {n p f : Nat} {c d : Board n p} (path : Reach c d f)
    (σ : Fin p → Fin p) (inj : ∀ a b, σ a=σ b → a=b) : Reach (σ ∘ c) (σ ∘ d) f := by
  obtain ⟨ms,legal,last,price⟩ := path
  obtain ⟨xs,hx,ex,len⟩ := rename_pegs σ inj c ms legal
  rw [last] at ex
  exact ⟨xs,hx,ex,len ▸ price⟩
theorem transfer_on_any_pair {a b : Fin p} (ne : a ≠ b)
    (path : Reach (n := n) (fun _ => a) (fun _ => b) f) (s t : Fin p) :
    Reach (n := n) (fun _ => s) (fun _ => t) f := by
  by_cases st : s=t
  · subst t; exact (Reach.refl _).weaken (Nat.zero_le _)
  let v := swapPeg a s b
  have first : swapPeg a s a=s := by simp [swapPeg]
  have distinct : s ≠ v := fun e => ne (swap_inj a s _ _ (first.trans e))
  have twice := rename_reach (rename_reach path _ (swap_inj a s)) _ (swap_inj v t)
  change Reach (fun _ => swapPeg v t (swapPeg a s a)) (fun _ => swapPeg v t v) f at twice
  have fixed : swapPeg v t s=s := by simp [swapPeg,distinct,st]
  have target : swapPeg v t v=t := by simp [swapPeg]
  rwa [first,fixed,target] at twice
theorem changing_of_one_hole {n p f : Nat} {c d : Board n p} {h : Fin p}
    (empty : ∀ i, c i ≠ h) (changed : ∀ i, c i ≠ d i) (path : Reach c d f) :
    ChangingPath n p f := by
  intro hole
  let σ := swapPeg h hole
  have maps : σ h=hole := by simp [σ,swapPeg]
  exact ⟨σ ∘ c,σ ∘ d,fun i e => empty i (swap_inj h hole _ _ (e.trans maps.symm)),
    fun i e => changed i (swap_inj h hole _ _ e),rename_reach path σ (swap_inj h hole)⟩
theorem changing_single : ChangingPath 1 2 1 := by
  let c : Board 1 2 := fun _ => 0
  let d : Board 1 2 := fun _ => 1
  apply changing_of_one_hole (c := c) (d := d) (h := 1)
    (fun _ => (by decide : (0 : Fin 2) ≠ 1)) (fun _ => (by decide : (0 : Fin 2) ≠ 1))
  refine ⟨[(0,1)],⟨⟨by decide,?_⟩,True.intro⟩,?_,by decide⟩
  · intro i hi; have := i.isLt; change i.val < 0 at hi; omega
  · funext i; have eq : i=0 := by omega
    simp [c,d,run,place,eq]
theorem changing_extend {n p f j e : Nat} (old : ChangingPath n p f)
    {P Q : Fin (p+1)} (ne : P ≠ Q) (ev : EvacuationLength j P Q e) :
    ChangingPath (j+n+1) (p+1) (1+e+f) := by
  obtain ⟨a,b,hole,changed,middle⟩ := old (removePeg P Q ne.symm)
  obtain ⟨ms,legal,free,len⟩ := ev
  let small := run (fun _ => P) ms
  let c := joinRanks small (includePeg P ∘ a)
  let d := joinRanks (j := j) (fun _ => P) (includePeg P ∘ b)
  have cleared (i : Fin (j+n)) : c i ≠ P ∧ c i ≠ Q := by
    unfold c joinRanks
    split
    · exact free _
    · rename_i hi
      let t : Fin n := ⟨i.val-j,by omega⟩
      exact ⟨(include_other P _).symm,fun h => hole t
        (include_inj P _ _ (h.trans (include_remove P Q ne.symm).symm))⟩
  have moved (i : Fin (j+n)) : c i ≠ d i := by
    unfold c d joinRanks
    split
    · exact (free _).1
    · exact fun h => changed _ (include_inj P _ _ h)
  have gather : Reach small (fun _ => P) e :=
    (show Reach (fun _ => P) small e from ⟨ms,legal,rfl,Nat.le_of_eq len⟩).back
  have rest : Reach c d (e+f) :=
    (gather.above_fixed (includePeg P ∘ a)).trans (under_parked middle P)
  have pivot : Legal (withBase c Q) (Fin.last _,P) := by
    refine ⟨by simpa [withBase] using ne.symm,?_⟩
    intro i hi
    let t : Fin (j+n) := ⟨i.val,hi⟩
    have eq : i=t.castSucc := Fin.ext rfl
    simpa [eq,withBase] using And.intro (cleared t).2 (cleared t).1
  have switch : place (withBase c Q) (Fin.last _) P = withBase c P := by
    funext i
    refine Fin.lastCases ?_ (fun t => ?_) i
    · simp [withBase,place]
    · have other : t.castSucc ≠ Fin.last _ := by have := Fin.castSucc_lt_last t; omega
      simp [withBase,place,other]
  obtain ⟨xs,lx,ex,cost⟩ := rest
  obtain ⟨ys,ly,ey,cy⟩ := lift_over_base c P xs lx
  rw [ex] at ey
  apply changing_of_one_hole (c := withBase c Q) (d := withBase d P) (h := P)
  · intro i; exact Fin.lastCases (by simpa [withBase] using ne.symm)
      (fun t => by simpa [withBase] using (cleared t).1) i
  · intro i; exact Fin.lastCases (by simpa [withBase] using ne.symm)
      (fun t => by simpa [withBase] using moved t) i
  · exact ⟨(Fin.last _,P)::ys,⟨pivot,switch ▸ ly⟩,by simpa only [run,switch] using ey,
      by simp only [List.length_cons,cy]; omega⟩
theorem ChangingPath.lower_le {n p f G : Nat} (path : ChangingPath n p f) (hole : Fin p)
    (lower : EssentialLowerBound n p G) : G ≤ f := by
  obtain ⟨c,d,_,moved,ms,legal,last,cost⟩ := path hole
  apply Nat.le_trans (lower c ms legal ?_) cost
  intro i
  by_cases h : ∃ m ∈ ms, m.1=i
  · exact h
  · have idle := run_stationary c i ms (fun m hm eq => h ⟨m,hm,eq⟩)
    rw [last] at idle
    exact False.elim (moved i idle.symm)
def TwoEmpty (c : Board n p) := ∃ Q R, Q ≠ R ∧ ∀ i, c i ≠ Q ∧ c i ≠ R
theorem split_gather_two_empty (u k B C f : Nat)
    (gather : ∀ c : Board u (p+1), TwoEmpty c → ∀ t, Reach c (fun _ => t) B)
    (middle : ∀ c : Board k p, EmptyPeg c → ∀ t, Reach c (fun _ => t) C)
    (tower : ∀ a b : Fin (p+1), Reach (n := u) (fun _ => a) (fun _ => b) f)
    (c : Board (u+k) (p+1)) (empty : TwoEmpty c) (target : Fin (p+1)) :
    Reach c (fun _ => target) (B+C+f) := by
  obtain ⟨Q,R,diff,qt,free⟩ : ∃ Q R, Q ≠ R ∧ target ≠ Q ∧ ∀ i, c i ≠ Q ∧ c i ≠ R := by
    obtain ⟨a,b,ab,h⟩ := empty
    by_cases same : target=a
    · exact ⟨b,a,ab.symm,same ▸ ab,fun i => (h i).symm⟩
    · exact ⟨a,b,ab,same,h⟩
  have small := (gather (lowPart c) ⟨Q,R,diff,fun _ => free _⟩ Q).above_fixed (highPart c)
  rw [split_board] at small
  let hi : Board k p := fun i => removePeg Q (highPart (j := u) c i) (free _).1
  have hole : EmptyPeg hi := by
    refine ⟨removePeg Q R diff.symm,fun i eq => ?_⟩
    have same := congrArg (includePeg Q) eq
    simp only [hi,highPart,include_remove] at same
    exact (free _).2 same
  have mid := under_parked (j := u) (middle hi hole (removePeg Q target qt)) Q
  simp only [hi,highPart,Function.comp_def,include_remove] at mid
  have last := (tower Q target).above_fixed (k := k) (fun _ => target)
  rw [uniform] at last
  exact (small.trans mid).trans last
theorem split_gather_five (u k B f : Nat)
    (gather : ∀ c : Board u 5, TwoEmpty c → ∀ t, Reach c (fun _ => t) B)
    (tower : ∀ a b : Fin 5, Reach (n := u) (fun _ => a) (fun _ => b) f)
    (c : Board (u+k) 5) (empty : TwoEmpty c) (target : Fin 5) :
    Reach c (fun _ => target) (B+3*frameFour k+f) :=
  split_gather_two_empty u k B _ f gather (frameFour_costs k).gather tower c empty target
theorem gather_prefix_of_transfers (hp : 3 ≤ p+1) (t U : Nat)
    (tower : ∀ j, j < t → ∀ a b : Fin (p+1), Reach (n := j) (fun _ => a) (fun _ => b) U)
    (n : Nat) (c : Board n (p+1)) (target : Fin (p+1)) (fixed : ∀ i, t ≤ i.val → c i = target) :
    Reach c (fun _ => target) (min t n * (U+1)) := by
  induction n generalizing target with
  | zero =>
    have eq : c = fun _ => target := funext (fun i => Fin.elim0 i)
    rw [eq]; simpa using Reach.refl (n := 0) (fun _ => target)
  | succ n ih =>
    let old := highPart (j := n) (k := 1) c 0
    have base : highPart (j := n) (k := 1) c = fun _ => old := by
      funext i; have eq : i = 0 := by omega
      rw [eq]
    by_cases same : old = target
    · have r := (ih (lowPart (k := 1) c) target (fun i hi => fixed _ hi)).above_fixed (highPart (j := n) c)
      rw [split_board,base,same,uniform] at r
      exact r.weaken (Nat.mul_le_mul_right _ (by omega))
    · have lt : n < t := by
        apply Nat.lt_of_not_ge
        intro le
        exact same (fixed ⟨n+0,by omega⟩ (by simpa using le))
      obtain ⟨s,so,st⟩ := spare_peg hp old target
      have first := (ih (lowPart (k := 1) c) s (fun i hi => by have := i.isLt; omega)).above_fixed (highPart (j := n) c)
      rw [split_board,base] at first
      have last := (tower n lt s target).above_fixed (k := 1) (fun _ => target)
      rw [uniform] at last
      apply ((first.trans (move_base s old target so st same)).trans last).weaken
      rw [Nat.min_eq_right (by omega),Nat.min_eq_right (by omega),Nat.succ_mul]
      omega
theorem gather_five_prefix (t U : Nat)
    (tower : ∀ j, j < t → ∀ a b : Fin 5, Reach (n := j) (fun _ => a) (fun _ => b) U)
    (n : Nat) (c : Board n 5) (target : Fin 5) (fixed : ∀ i, t ≤ i.val → c i = target) :
    Reach c (fun _ => target) (min t n * (U+1)) :=
  gather_prefix_of_transfers (p := 4) (by decide) t U tower n c target fixed
theorem shorter_plan {n f : Nat} (plan : FourSplitPlan n f) (positive : 0 < n) :
    ∃ l, FourSplitPlan (n-1) l ∧ l ≤ f := by
  cases plan with
  | empty => omega
  | @split u s v small =>
    cases v with
    | zero => exact ⟨s, by simpa using small, by omega⟩
    | succ v =>
      refine ⟨2*s+(2^(v+1)-1), ?_, ?_⟩
      · simpa [← Nat.add_assoc] using FourSplitPlan.split v small
      · rw [Nat.pow_succ 2 (v+1)]; omega
theorem frameFour_mono {i j : Nat} (h : i ≤ j) : frameFour i ≤ frameFour j := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    have plan := (frameFour_spec (i+(d+1))).1
    obtain ⟨l, sm, le⟩ := shorter_plan plan (by omega)
    have min := (frameFour_spec (i+d)).2 l (by simpa [← Nat.add_assoc] using sm)
    exact Nat.le_trans (ih (by omega)) (Nat.le_trans min le)
end Hanoi

namespace Hanoi
inductive FiveSplitPlan : Nat → Nat → Prop where
  | empty : FiveSplitPlan 0 0
  | split {u f : Nat} (v : Nat) (small : FiveSplitPlan u f) :
      FiveSplitPlan (u+(v+1)) (2*f+frameFour (v+1))
theorem has_five_plan (n : Nat) : ∃ f, FiveSplitPlan n f := by
  cases n with
  | zero => exact ⟨_,.empty⟩
  | succ v => exact ⟨frameFour (v+1),by simpa using FiveSplitPlan.split (u := 0) v .empty⟩
noncomputable def frameFive (n : Nat) := (least_witness (has_five_plan n)).choose
theorem frameFive_spec (n : Nat) :
    FiveSplitPlan n (frameFive n) ∧ ∀ f, FiveSplitPlan n f → frameFive n ≤ f :=
  (least_witness (has_five_plan n)).choose_spec
theorem frameFive_transfer (n : Nat) (a b : Fin 5) :
    Reach (n := n) (fun _ => a) (fun _ => b) (frameFive n) := by
  suffices h : ∀ {j f}, FiveSplitPlan j f → ∀ s t : Fin 5, Reach (n := j) (fun _ => s) (fun _ => t) f from
    h (frameFive_spec n).1 a b
  intro j f plan
  induction plan with
  | empty =>
    intro s t
    have eq : (fun _ : Fin 0 => s) = (fun _ => t) := funext (fun i => Fin.elim0 i)
    rw [eq]; exact Reach.refl _
  | split v _ ih => exact split_transfer_five (v+1) ih
theorem frameFive_prepare (t n : Nat) (c : Board n 5) (target : Fin 5)
    (fixed : ∀ i, t ≤ i.val → c i = target) :
    Reach c (fun _ => target) (t*(frameFive t + 1)) := by
  have tower (j : Nat) (lt : j < t) (a b : Fin 5) :
      Reach (n := j) (fun _ => a) (fun _ => b) (frameFive t) := by
    let f : Fin j → Fin t := fun i => ⟨i.val,Nat.lt_trans i.isLt lt⟩
    obtain ⟨ms,hl,he,hc⟩ := frameFive_transfer t a b
    obtain ⟨replay,legal,last,cost⟩ := project_selected f (fun _ _ h => h)
      (fun _ => true) (fun _ => rfl) (fun _ => a) ms hl
    rw [he] at last
    refine ⟨replay,legal,last,Nat.le_trans ?_ hc⟩
    simpa using cost
  exact (gather_five_prefix t _ tower n c target fixed).weaken
    (Nat.mul_le_mul_right _ (Nat.min_le_left ..))
end Hanoi

namespace Hanoi.IntervalBound
def tri (v : Nat) := v * (v + 1) / 2
def four (v k : Nat) := if v = 0 then 0 else (v - 1 + k) * 2^v + 1
def distanceFormula (v k : Nat) := (four v k + 7) / 4
def sumFrom (f : Nat → Nat) (a : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => f a + sumFrom f (a+1) n
def block (w : Nat → Nat → Nat) (start v : Nat) :=
  sumFrom (fun k => if start ≤ tri v + k then w v k else 0) 0 (v+1)
theorem tri_succ (v : Nat) : tri (v+1) = tri v + v+1 := by
  simp only [tri,Nat.succ_mul,Nat.mul_succ]
  omega
def scale : Nat := 2^80
def rounded (v k : Nat) := scale / distanceFormula v k + 1
def cap (lo : Nat) :=
  sumFrom (block rounded lo) 0 40 + 9 * 2^40
structure Row where
  lo : Nat
  hi : Nat
  v : Nat
  k : Nat
def Row.j (r : Row) := tri r.v + r.k
def rows : List Row := [
  ⟨41,41,10,0⟩, ⟨42,42,9,8⟩, ⟨43,43,9,8⟩, ⟨44,44,9,8⟩,
  ⟨45,46,10,2⟩, ⟨47,49,10,7⟩, ⟨50,54,11,0⟩, ⟨55,62,12,0⟩,
  ⟨63,74,12,12⟩, ⟨75,92,14,0⟩, ⟨93,121,16,0⟩, ⟨122,170,19,0⟩,
  ⟨171,253,23,0⟩, ⟨254,399,28,24⟩]
def valid (r : Row) : Bool := decide (r.k ≤ r.v ∧ r.hi < r.j ∧ r.j ≤ 2*r.lo ∧
  4 * four r.v r.k * cap (2*r.lo-3) + scale < 4*(r.j-r.hi)*scale)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem checked_rows : rows.all valid = true := by decide
set_option maxRecDepth 10000 in
theorem covered : (List.range 359).all (fun i =>
    rows.any (fun r => decide (r.lo ≤ 41+i ∧ 41+i ≤ r.hi))) = true := by decide
end Hanoi.IntervalBound

namespace Hanoi.FrameLevels
open IntervalBound
def tet : Nat → Nat
  | 0 => 0
  | j+1 => tet j + tri (j+1)
theorem two_level_difference (u : Nat) : tet (u+2)=tet u+(u+2)^2 := by
  have adjacent (i : Nat) : tri i+tri (i+1)=(i+1)^2 := by
    induction i with
    | zero => decide
    | succ i ih =>
      rw [tri_succ (i+1)]
      have prev := tri_succ i
      simp only [Nat.pow_two,Nat.succ_mul,Nat.mul_succ] at ih ⊢
      omega
  change tet u+tri (u+1)+tri (u+2)=_
  rw [Nat.add_assoc,adjacent]
def costFour : Nat → Nat
  | 0 => 0
  | j+1 => 2*costFour j + (2^(j+1)-1)
def costFive : Nat → Nat
  | 0 => 0
  | j+1 => 2*costFive j + costFour (j+1)
theorem three_base (n : Nat) : n ≤ 2^n-1 := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ]; have := Nat.two_pow_pos n; omega
theorem double_slope (j n : Nat) : 2^(j+1)*n = 2*(2^j*n) := by
  rw [Nat.pow_succ]; ac_rfl
theorem three_support (j n : Nat) : (2^j-1) + 2^j*n ≤ (2^n-1) + 2^j*j := by
  induction j generalizing n with
  | zero => simpa using three_base n
  | succ j ih =>
    cases n with
    | zero =>
      have h := Nat.mul_le_mul_left (2^(j+1)) (show 1 ≤ j+1 by omega)
      simpa using Nat.le_trans (Nat.sub_le (2^(j+1)) 1) (by simpa using h : 2^(j+1) ≤ 2^(j+1)*(j+1))
    | succ n =>
      have h := ih n
      rw [Nat.mul_succ (2^(j+1)) n,Nat.mul_succ (2^(j+1)) j,double_slope j n,double_slope j j]
      rw [Nat.pow_succ 2 j,Nat.pow_succ 2 n]
      have := Nat.two_pow_pos n; have := Nat.two_pow_pos j; omega
theorem combine_support {j u U k K f F d D : Nat}
    (small : F+2^j*u ≤ f+2^j*U) (large : D+2^(j+1)*k ≤ d+2^(j+1)*K) :
    (2*F+D) + 2^(j+1)*(u+k) ≤ (2*f+d) + 2^(j+1)*(U+K) := by
  simp only [Nat.mul_add,double_slope] at large ⊢
  omega
theorem four_base {n f : Nat} (plan : FourSplitPlan n f) : n ≤ f := by
  induction plan with
  | empty => exact Nat.le_refl _
  | split v _ ih => have := three_base (v+1); omega
theorem four_plan_support (j : Nat) {n f : Nat} (plan : FourSplitPlan n f) :
    costFour j + 2^j*n ≤ f + 2^j*tri j := by
  induction j generalizing n f with
  | zero => simpa [tri,costFour] using four_base plan
  | succ j ih =>
    have size : tri (j+1) = tri j+(j+1) := by rw [tri_succ]; omega
    cases plan with
    | empty =>
      simpa only [size,costFour,Nat.zero_add,Nat.mul_zero,Nat.add_zero,Nat.pow_zero,Nat.sub_self] using
        combine_support (ih FourSplitPlan.empty) (three_support (j+1) 0)
    | split v small =>
      simpa only [size,costFour] using combine_support (ih small) (three_support (j+1) (v+1))
theorem four_support (j n : Nat) : costFour j + 2^j*n ≤ frameFour n + 2^j*tri j :=
  four_plan_support j (frameFour_spec n).1
theorem four_attained (j e : Nat) (room : e ≤ j+1) :
    FourSplitPlan (tri j+e) (costFour j+2^j*e) := by
  induction j generalizing e with
  | zero =>
    have h : e=0 ∨ e=1 := by omega
    rcases h with rfl | rfl
    · exact .empty
    · exact FourSplitPlan.split (u := 0) 0 .empty
  | succ j ih =>
    by_cases fit : e ≤ j+1
    · have plan := FourSplitPlan.split j (ih e fit)
      have sz : tri (j+1)+e = (tri j+e)+(j+1) := by rw [tri_succ]; omega
      rw [sz,costFour,double_slope]
      exact (show 2*costFour j + (2^(j+1)-1) + 2*(2^j*e) = 2*(costFour j+2^j*e)+(2^(j+1)-1) by omega) ▸ plan
    · have eq : e=j+2 := by omega
      subst e
      have plan := FourSplitPlan.split (j+1) (ih (j+1) (Nat.le_refl _))
      have sz : tri (j+1)+(j+2) = (tri j+(j+1))+(j+2) := by rw [tri_succ]; omega
      rw [sz,costFour,double_slope,Nat.mul_succ (2^j) (j+1)]
      have pow : 2^(j+2) = 2^(j+1)*2 := Nat.pow_succ ..
      have p := Nat.pow_succ 2 j
      have := Nat.two_pow_pos j
      exact (show 2*costFour j + (2^(j+1)-1) + 2*(2^j*(j+1)+2^j) =
        2*(costFour j+2^j*(j+1))+(2^(j+2)-1) by omega) ▸ plan
theorem four_level (j e : Nat) (room : e ≤ j+1) :
    frameFour (tri j+e) = costFour j+2^j*e := by
  have lower := four_support j (tri j+e)
  rw [Nat.mul_add] at lower
  exact Nat.le_antisymm ((frameFour_spec _).2 _ (four_attained j e room)) (by omega)
theorem five_base {n f : Nat} (plan : FiveSplitPlan n f) : n ≤ f := by
  induction plan with
  | empty => exact Nat.le_refl _
  | split v _ ih => have := four_base (frameFour_spec (v+1)).1; omega
theorem five_support (j n : Nat) :
    costFive j + 2^j*n ≤ frameFive n + 2^j*tet j := by
  suffices all : ∀ {m f}, FiveSplitPlan m f → costFive j + 2^j*m ≤ f + 2^j*tet j from
    all (frameFive_spec n).1
  induction j with
  | zero => intro m f plan; simpa [tet,costFive] using five_base plan
  | succ j ih =>
    intro m f plan
    cases plan with
    | empty =>
      have zero : frameFour 0 = 0 := Nat.eq_zero_of_le_zero ((frameFour_spec 0).2 0 .empty)
      simpa only [tet,costFive,zero,Nat.mul_zero,Nat.zero_add,Nat.add_zero] using
        combine_support (ih FiveSplitPlan.empty) (four_support (j+1) 0)
    | split v small =>
      exact combine_support (ih small) (four_support (j+1) (v+1))
theorem five_attained (j e : Nat) (room : e ≤ tri (j+1)) :
    FiveSplitPlan (tet j+e) (costFive j+2^j*e) := by
  induction j generalizing e with
  | zero =>
    change e ≤ 1 at room
    have h : e=0 ∨ e=1 := by omega
    rcases h with rfl | rfl
    · exact .empty
    · have plan := FiveSplitPlan.split (u := 0) 0 .empty
      have one : frameFour 1 = 1 := four_level 0 1 (by decide)
      simpa [tet,costFive,one] using plan
  | succ j ih =>
    let low := min e (tri (j+1))
    let high := e-low
    have sum : e = low+high := by dsimp [low,high]; omega
    have fits : high ≤ (j+1)+1 := by
      rw [tri_succ (j+1)] at room; dsimp [high,low]; omega
    let big := tri (j+1)+high
    have beq : big-1+1 = big := by dsimp [big]; rw [tri_succ]; omega
    have plan := FiveSplitPlan.split (big-1) (ih low (Nat.min_le_right ..))
    rw [beq] at plan
    have price : frameFour big = costFour (j+1)+2^(j+1)*high := four_level _ _ fits
    rw [price] at plan
    have sz : tet (j+1)+e = tet j+low+big := by simp only [tet,big]; omega
    rw [sz,costFive]
    have cost : 2*costFive j+costFour (j+1)+2^(j+1)*e =
        2*(costFive j+2^j*low)+(costFour (j+1)+2^(j+1)*high) := by
      rw [sum,Nat.mul_add,double_slope j low]; omega
    rw [cost]; exact plan
theorem five_level (j e : Nat) (room : e ≤ tri (j+1)) :
    frameFive (tet j+e) = costFive j+2^j*e := by
  have lower := five_support j (tet j+e)
  rw [Nat.mul_add] at lower
  exact Nat.le_antisymm ((frameFive_spec _).2 _ (five_attained j e room)) (by omega)
theorem costFour_succ (j : Nat) : costFour (j+1) = j*2^(j+1)+1 := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [costFour,ih,Nat.succ_mul j (2^(j+2)),Nat.pow_succ 2 (j+1),←Nat.mul_assoc j]
    have := Nat.two_pow_pos (j+1)
    omega
theorem tet_mono {i j : Nat} (le : i ≤ j) : tet i ≤ tet j := by
  induction le with | refl => exact Nat.le_refl _ | step _ ih => rw [tet]; omega
end Hanoi.FrameLevels

namespace Hanoi.FrameLevels
open IntervalBound
theorem gather_split (v e : Nat) (room : e ≤ tri (v+2)) :
    ∃ u k, u ≤ tri (v+1) ∧ k ≤ tri (v+2) ∧ tet (v+1)+e=tet v+u+k ∧
      frameFive (tet (v+1)+e)=2*frameFive (tet v+u)+frameFour k := by
  let u := min e (tri (v+1))
  let h := e-u
  have sum : e=u+h := by dsimp [u,h]; omega
  have small : u ≤ tri (v+1) := Nat.min_le_right ..
  have large : h ≤ v+2 := by rw [tri_succ (v+1)] at room; dsimp [h,u]; omega
  refine ⟨u,tri (v+1)+h,small,?_,?_,?_⟩
  · rw [tri_succ (v+1)]; omega
  · rw [tet]; omega
  · rw [five_level (v+1) e room,five_level v u small,four_level (v+1) h large,costFive,
      sum,Nat.mul_add,Nat.mul_add]
    have dbl : 2^(v+1)*u=2*(2^v*u) := by rw [Nat.pow_succ]; ac_rfl
    omega
theorem overhead_step (v : Nat) :
    8*(v+1)*2^v + 2*((v+1)*2^(v+2)+1) ≤ 8*(v+2)*2^(v+1) := by
  have twice : 2*((v+1)*2^(v+2)) = 8*(v+1)*2^v := by
    rw [Nat.pow_succ 2 (v+1),Nat.pow_succ 2 v]
    change _ = (2*2*2)*(v+1)*2^v
    ac_rfl
  have next : 8*(v+2)*2^(v+1) = 2*(8*(v+1)*2^v)+8*2^(v+1) := by
    rw [show v+2=(v+1)+1 by omega,Nat.mul_add 8,Nat.mul_one,Nat.add_mul,Nat.pow_succ 2 v]
    congr 1; ac_rfl
  rw [next,Nat.mul_add 2 _ 1,twice]
  have := Nat.two_pow_pos (v+1)
  omega
theorem prepare_three_pegs (w e : Nat) (room : e ≤ tri (w+1))
    (c : Board (tet w+e) 5) (empty : TwoEmpty c) (target : Fin 5) :
    Reach c (fun _ => target) (frameFive (tet w+e)+8*(w+1)*2^w) := by
  induction w generalizing e target with
  | zero =>
    change e ≤ 1 at room
    have general := frameFive_prepare (tet 0+e) (tet 0+e) c target (fun i hi => by have := i.isLt; omega)
    apply general.weaken
    rcases (show e=0 ∨ e=1 by omega) with rfl | rfl <;> simp [tet]
  | succ v ih =>
    obtain ⟨u,k,low,high,size,price⟩ := gather_split v e room
    have small := fun (b : Board (tet v+u) 5) (h : TwoEmpty b) (t : Fin 5) => ih u low b h t
    have gather := split_gather_five _ k _ _ small (frameFive_transfer (tet v+u))
    have cap := frameFour_mono high
    have top : frameFour (tri (v+2)) = (v+1)*2^(v+2)+1 := by
      simpa using (four_level (v+2) 0 (Nat.zero_le _)).trans (by simp [costFour_succ])
    rw [top] at cap
    have bound := overhead_step v
    revert c
    rw [price,size]
    intro c empty
    apply (gather c empty target).weaken
    change _ ≤ 2*frameFive (tet v+u)+frameFour k+8*(v+2)*2^(v+1)
    omega
end Hanoi.FrameLevels

namespace Hanoi.Essential
open FrameLevels IntervalBound
variable {n p q w : Nat}
def Visits (ms : List (Move n p)) (d : Fin n) : Prop := ∃ m ∈ ms, m.1 = d
def SeparatedSteps (f : Fin w → Fin n) (σ : Fin p → Fin q) :
    Board n p → List (Move n p) → Prop
  | _, [] => True
  | c, m::ms =>
    ((∃ i, m.1=f i) → ∀ a b, (a=m.2 ∨ ∃ j, a=c (f j)) →
      (b=m.2 ∨ ∃ j, b=c (f j)) → σ a=σ b → a=b) ∧
    SeparatedSteps f σ (place c m.1 m.2) ms
theorem replay_separated_counts (f : Fin w → Fin n) (order : ∀ i j, i < j → f i < f j)
    (σ : Fin p → Fin q)
    (c : Board n p) (ms : List (Move n p)) (legal : LegalPath c ms)
    (valid : SeparatedSteps f σ c ms) :
    ∃ path, LegalPath (σ ∘ c ∘ f) path ∧ run (σ ∘ c ∘ f) path = σ ∘ run c ms ∘ f ∧
      path.length ≤ ms.length ∧ ∀ i, movesOf [i] path=movesOf [f i] ms := by
  induction ms generalizing c with
  | nil => exact ⟨[], trivial, rfl, Nat.zero_le _, fun _ => rfl⟩
  | cons m ms ih =>
    obtain ⟨path,hl,he,hc,vis⟩ := ih _ legal.2 valid.2
    by_cases hit : ∃ i, m.1 = f i
    · obtain ⟨i,hi⟩ := hit
      have unique (j : Fin w) (eq : f j = f i) : j = i := by
        by_cases lt : i < j
        · have := order i j lt; omega
        by_cases gt : j < i
        · have := order j i gt; omega
        omega
      have inj := valid.1 ⟨i,hi⟩
      have update : σ ∘ place c m.1 m.2 ∘ f = place (σ ∘ c ∘ f) i (σ m.2) := by
        funext j
        by_cases hj : j = i
        · simp [hj,hi,place]
        · have ne : f j ≠ f i := fun h => hj (unique j h)
          simp [place,hi,hj,ne]
      have step : Legal (σ ∘ c ∘ f) (i,σ m.2) := by
        refine ⟨fun eq => legal.1.1 (hi ▸ inj _ _ (Or.inr ⟨i,rfl⟩) (Or.inl rfl) eq), ?_⟩
        intro j hj
        have clear := legal.1.2 (f j) (hi ▸ order j i hj)
        rw [hi] at clear
        exact ⟨fun eq => clear.1 (inj _ _ (Or.inr ⟨j,rfl⟩) (Or.inr ⟨i,rfl⟩) eq),
          fun eq => clear.2 (inj _ _ (Or.inr ⟨j,rfl⟩) (Or.inl rfl) eq)⟩
      rw [update] at hl he
      refine ⟨(i,σ m.2)::path,⟨step,hl⟩,he,Nat.succ_le_succ hc,?_⟩
      intro j
      have count := vis j
      by_cases eq : j=i
      · subst j; simpa [movesOf,List.countP_cons,hi] using count
      · have ne : f i ≠ f j := fun e => eq (unique j e.symm)
        simpa [movesOf,List.countP_cons,hi,ne,Ne.symm eq] using count
    · have update : σ ∘ place c m.1 m.2 ∘ f = σ ∘ c ∘ f := by
        funext i
        have ne : f i ≠ m.1 := fun e => hit ⟨i,e.symm⟩
        simp [place,ne]
      rw [update] at hl he
      refine ⟨path,hl,he,by simp; omega,?_⟩
      intro i
      have off : m.1 ≠ f i := fun e => hit ⟨i,e⟩
      simpa [movesOf,List.countP_cons,off] using vis i
theorem replay_counts (f : Fin w → Fin n) (order : ∀ i j, i < j → f i < f j)
    (S : Fin p → Prop) (σ : Fin p → Fin q)
    (inj : ∀ a b, S a → S b → σ a = σ b → a = b)
    (c : Board n p) (ms : List (Move n p)) (legal : LegalPath c ms)
    (valid : Throughout (fun u => ∀ i, S (u (f i))) c ms) :
    ∃ path, LegalPath (σ ∘ c ∘ f) path ∧ run (σ ∘ c ∘ f) path = σ ∘ run c ms ∘ f ∧
      path.length ≤ ms.length ∧ ∀ i, movesOf [i] path=movesOf [f i] ms := by
  apply replay_separated_counts f order σ c ms legal
  clear legal
  induction ms generalizing c with
  | nil => trivial
  | cons m ms ih =>
    refine ⟨?_,ih _ valid.2⟩
    intro ⟨i,hi⟩
    have after : ∀ j, S (place c m.1 m.2 (f j)) := by
      cases ms with | nil => exact valid.2 | cons _ _ => exact valid.2.1
    have active (a) (ha : a=m.2 ∨ ∃ j, a=c (f j)) : S a := by
      rcases ha with rfl | ⟨j,rfl⟩
      · simpa [hi,place] using after i
      · exact valid.1 j
    exact fun a b ha hb => inj a b (active a ha) (active b hb)
theorem replay (f : Fin w → Fin n) (order : ∀ i j, i < j → f i < f j)
    (S : Fin p → Prop) (σ : Fin p → Fin q)
    (inj : ∀ a b, S a → S b → σ a = σ b → a = b)
    (c : Board n p) (ms : List (Move n p)) (legal : LegalPath c ms)
    (valid : Throughout (fun u => ∀ i, S (u (f i))) c ms) :
    ∃ path, LegalPath (σ ∘ c ∘ f) path ∧ run (σ ∘ c ∘ f) path = σ ∘ run c ms ∘ f ∧
      path.length ≤ ms.length ∧ ∀ i, Visits ms (f i) → Visits path i := by
  obtain ⟨xs,hl,he,len,counts⟩ := replay_counts f order S σ inj c ms legal valid
  refine ⟨xs,hl,he,len,fun i ⟨m,hm,eq⟩ => ?_⟩
  have pos : 0 < movesOf [f i] ms := List.countP_pos_iff.mpr ⟨m,hm,by simp [eq]⟩
  rw [←counts] at pos
  obtain ⟨a,ha,e⟩ := List.countP_pos_iff.mp pos
  exact ⟨a,ha,by simpa using e⟩
theorem everywhere (c : Board n p) (ms : List (Move n p)) {P : Board n p → Prop}
    (all : ∀ b, P b) : Throughout P c ms :=
  throughout_of_prefixes _ _ (fun _ _ _ => all _)
theorem walk_to_visit (c : Board n p) (left right : List (Move n p))
    (legal : LegalPath c (left++right)) (b : Fin n) (hit : Visits (left++right) b) :
    ∃ path, LegalPath (run c left) path ∧ Visits path b ∧ path.length ≤ left.length+right.length := by
  obtain ⟨a,ha,e⟩ := hit
  have ⟨hl,hr⟩ := (legalPath_append ..).mp legal
  rcases List.mem_append.mp ha with before | after
  · obtain ⟨back,hb,_,len,vis⟩ := path_backwards_with_visits c left hl
    exact ⟨back,hb,vis b ⟨a,before,e⟩,by omega⟩
  · exact ⟨right,hr,⟨a,after,e⟩,by omega⟩
theorem tower_at_visit {v : Nat} (f : Fin (v+1) → Fin n) (order : ∀ i j, i < j → f i < f j)
    (c : Board n p) (left right : List (Move n p)) (legal : LegalPath c (left++right))
    (hit : Visits (left++right) (f (Fin.last v))) (P : Fin p) {B H : Nat}
    (prep : Reach (run c left ∘ f) (fun _ => P) B) (lower : TowerLowerBound (v+1) p H) :
    H+1 ≤ 2*(left.length+right.length+B) := by
  obtain ⟨path,hl,vis,hc⟩ := walk_to_visit c left right legal _ hit
  obtain ⟨ys,hy,_,cost,moved⟩ := replay f order (fun _ => True) id (fun _ _ _ _ e => e)
    _ path hl (everywhere _ _ (fun _ _ => trivial))
  obtain ⟨xs,hx,ex,nx⟩ := prep.back
  have ok : LegalPath (fun _ => P) (xs++ys) := (legalPath_append ..).mpr ⟨hx,ex ▸ hy⟩
  obtain ⟨a,ha,ea⟩ := moved (Fin.last v) vis
  obtain ⟨Q,l,ne,evac,k⟩ := first_departure_charged (Fin.last v) P _ ok
    ⟨a,List.mem_append_right _ ha,ea⟩ (fun _ => true) (by simp)
  have lb := tower_bound_at_evacuation ne evac lower
  simp at k
  omega
theorem third_peg (P Q : Fin 3) (ne : P ≠ Q) :
    ∃ R, P ≠ R ∧ ∀ x, x ≠ P → x ≠ Q → x = R := by
  obtain ⟨R,rp,rq⟩ := spare_peg (by decide) P Q
  refine ⟨R,rp.symm,?_⟩
  intro x xp xq
  simp only [ne_eq,Fin.ext_iff] at *
  omega
theorem three_tower (k : Nat) : TowerLowerBound k 3 (2^k-1) := by
  induction k with
  | zero => intro _ _ _ _ _ _; exact Nat.zero_le _
  | succ k ih =>
    apply Classical.byContradiction
    intro bad
    obtain ⟨P,Q,ms,ne,short,lt⟩ := short_evacuation_of_tower_failure bad
    obtain ⟨R,pr,third⟩ := third_peg P Q ne
    have endEq : run (fun _ => P) ms = fun _ => R := by
      funext i; exact third _ (short.evacuated i).1 (short.evacuated i).2
    have := ih P R pr ms short.legal endEq
    have := Nat.two_pow_pos k
    rw [Nat.pow_succ] at lt
    omega
theorem retained_size (L h y : Nat) (large : 4000 ≤ L)
    (big : h = 3*L^2/8) (outside : y ≤ tri (L+8)) :
    h+y+176*L ≤ L^2 := by
  have square := Nat.mul_le_mul_right L large
  simp only [tri,Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul] at *
  omega
theorem retained_cost (v w : Nat)
    (room : tet (v+1)+176*(v+3) ≤ w) :
    2*(21*2^(v+3)*(v+3)+(frameFive (tet v)+8*(v+1)*2^v)) < frameFive w+1 := by
  have support := five_support (v+1) w
  have mul := Nat.mul_le_mul_left (2^(v+1)) room
  have contact := five_level v 0 (Nat.zero_le _)
  simp only [Nat.add_zero,Nat.mul_zero] at contact
  rw [contact]
  change 2*(_ + (costFive v+_)) < _
  simp only [costFive, costFour_succ] at support
  have eq (x : Nat) : 2^(v+1)*x = 2*(2^v*x) := by rw [Nat.pow_succ]; ac_rfl
  rw [Nat.mul_add] at mul
  simp only [eq] at mul support
  have big : 2^v*(176*(v+3))=176*(2^v*(v+3)) := by ac_rfl
  have med : 21*2^(v+3)*(v+3)=168*(2^v*(v+3)) := by
    rw [Nat.pow_add]; change 21*(2^v*8)*(v+3)=(21*8)*(2^v*(v+3)); ac_rfl
  have tiny : 8*(v+1)*2^v=8*(2^v*(v+1)) := by ac_rfl
  have price : v*2^(v+1)=2*(2^v*v) := by rw [Nat.pow_succ]; ac_rfl
  rw [big] at mul
  rw [price] at support
  simp only [Nat.mul_add,Nat.mul_one] at mul
  rw [med,tiny]
  simp only [Nat.mul_add,Nat.mul_one]
  omega
theorem outside_of_gather_budget {D B : Nat} (F : Nat → Nat) (x b : Fin n)
    (Y : Nat) (c : Board n p) (left right : List (Move n p)) (a : Move n p)
    (legal : LegalPath c (left++a::right)) (big : b ≤ a.1)
    (allMoved : ∀ i, Visits (left++a::right) i) (budget : (left++a::right).length ≤ D)
    (smaller : ∀ k, k < n → TowerLowerBound k p (F k)) (P : Fin p)
    (gather : ∀ u : Board (x.val+1) p, TwoEmpty u → Reach u (fun _ => P) B)
    (price : ∀ y, y ≤ Y → 0 < b.val-y ∧ 2*(D+B) < F (b.val-y)+1)
    (top : x < b) : Y < (outsideCandidates x b P (run c left)).length := by
  apply Classical.byContradiction
  intro few
  have ny := (outsideCandidates_spec x b P (run c left) []).2.1
  have step := ((legalPath_append ..).mp legal).2.1
  let small := throughBoard x (run c left)
  have empty : TwoEmpty small := ⟨_,_,step.1,fun i => step.2 ⟨i.val,by omega⟩ (by
    change i.val < a.1.val; have := i.isLt; omega)⟩
  obtain ⟨prep,hl,he,cost⟩ := gather small empty
  have kept := prepare_retained x b P _ prep hl he
  dsimp only at kept
  have ⟨positive,lt⟩ := price _ (ny ▸ Nat.le_of_not_gt few)
  generalize hw : b.val-countBelow b (largerOutside x b P (run c left)) = w at kept positive lt
  cases w with
  | zero => omega
  | succ w =>
    obtain ⟨f,ys,order,_,hy,ey,cy⟩ := kept
    have bound := tower_at_visit f order c left (a::right) legal (allMoved _) P
      (⟨ys,hy,ey,Nat.le_trans cy cost⟩ : Reach _ _ B)
      (smaller (w+1) (by have := b.isLt; omega))
    simp only [List.length_append] at budget
    omega
theorem outside_of_retained_cost {v D : Nat} (x b : Fin n) (tiny : x.val+1 = tet v)
    (Y : Nat) (c : Board n 5) (left right : List (Move n 5)) (a : Move n 5)
    (legal : LegalPath c (left++a::right)) (big : b ≤ a.1)
    (allMoved : ∀ i, Visits (left++a::right) i) (budget : (left++a::right).length ≤ D)
    (smaller : ∀ k, k ≤ n → TowerLowerBound k 5 (frameFive k)) (P : Fin 5)
    (price : ∀ y, y ≤ Y → 0 < b.val-y ∧
      2*(D+(frameFive (tet v)+8*(v+1)*2^v)) < frameFive (b.val-y)+1)
    (top : x < b) : Y < (outsideCandidates x b P (run c left)).length := by
  refine outside_of_gather_budget frameFive x b Y c left right a legal big allMoved budget
    (fun k hk => smaller k (Nat.le_of_lt hk)) P ?_ price top
  rw [tiny]
  exact fun u e => prepare_three_pegs v 0 (Nat.zero_le _) u e P
set_option maxRecDepth 4096 in
theorem many_outside (v : Nat) (large : 4000 ≤ v+3) (level : tet (v+3) ≤ n)
    (x b : Fin n) (tiny : x.val+1 = tet v) (cut : n = b.val+3*(v+3)^2/8)
    (c : Board n 5) (left right : List (Move n 5)) (a : Move n 5)
    (legal : LegalPath c (left++a::right)) (big : b ≤ a.1)
    (allMoved : ∀ i, Visits (left++a::right) i)
    (budget : (left++a::right).length ≤ 21*2^(v+3)*(v+3))
    (smaller : ∀ k, k ≤ n → TowerLowerBound k 5 (frameFive k)) (P : Fin 5) :
    tri (v+3+8) < (outsideCandidates x b P (run c left)).length := by
  apply outside_of_retained_cost (v := v) (D := 21*2^(v+3)*(v+3)) x b tiny _ c left right a legal big allMoved budget smaller P
  · intro y hy
    have size := retained_size (v+3) _ y large rfl hy
    have levels := two_level_difference (v+1)
    change tet (v+3) = tet (v+1)+(v+3)^2 at levels
    have room : tet (v+1)+176*(v+3) ≤ b.val-y := by omega
    exact ⟨by omega,retained_cost v _ room⟩
  · have levels : tet (v+3)=tet (v+1)+(v+3)^2 := two_level_difference (v+1)
    have := tet_mono (show v ≤ v+1 by omega)
    omega
theorem barrier (s d : Fin n) (order : s < d) (c : Board n p)
    (ms : List (Move n p)) (legal : LegalPath c ms) (fixed : ¬ Visits ms s) :
    (c d = c s → ¬ Visits ms d) ∧ (c d ≠ c s → Throughout (fun u => u d ≠ c s) c ms) := by
  induction ms generalizing c with
  | nil => exact ⟨by simp [Visits],fun h => h⟩
  | cons m ms ih =>
    have ns : m.1 ≠ s := fun e => fixed ⟨_,List.mem_cons_self,e⟩
    have tail := ih _ legal.2 (fun ⟨a,ha,e⟩ => fixed ⟨a,List.mem_cons_of_mem _ ha,e⟩)
    have same : place c m.1 m.2 s = c s := by simp [place,Ne.symm ns]
    rw [same] at tail
    constructor
    · intro atPeg ⟨a,ha,eq⟩
      have nd : m.1 ≠ d := by
        intro e; exact (legal.1.2 s (e ▸ order)).1 (e ▸ atPeg.symm)
      have still : place c m.1 m.2 d = c s := by simp [place,Ne.symm nd,atPeg]
      rcases List.mem_cons.mp ha with rfl | ht
      · exact nd eq
      · exact tail.1 still ⟨a,ht,eq⟩
    · intro off
      refine ⟨off,tail.2 ?_⟩
      by_cases e : m.1 = d
      · simpa [place,e] using (legal.1.2 s (e ▸ order)).2.symm
      · simpa [place,Ne.symm e] using off
theorem order_get (ds : List (Fin n)) (sorted : ds.Pairwise (· < ·)) :
    ∀ i j, i < j → ds.get i < ds.get j :=
  fun i j h => List.pairwise_iff_getElem.mp sorted _ _ i.isLt j.isLt h
end Hanoi.Essential

namespace Hanoi.GrosuCut
open Essential
variable {n p : Nat}
def Covers (b : Nat) (ms : List (Move n p)) : Prop :=
  ∀ i : Fin n, i.val < b → Visits ms i
open FrameLevels IntervalBound
noncomputable def active (ms : List (Move n p)) : List (Fin n) := by
  classical
  exact (List.finRange n).filter (fun i => decide (Visits ms i))
end Hanoi.GrosuCut

namespace Hanoi.Replay
open Essential
variable {n p r m j : Nat}
abbrev Edge (p : Nat) := Fin p × Fin p
abbrev Word (p : Nat) := List (Edge p)
def edge (a b : Fin p) : Edge p := if a < b then (a,b) else (b,a)
theorem edge_symm (a b : Fin p) : edge a b = edge b a := by
  unfold edge
  split <;> split <;> first | rfl | (congr 1 <;> omega)
theorem edge_clear {a b s t x : Fin p} (e : edge a b = edge s t)
    (h : x ≠ a ∧ x ≠ b) : x ≠ s ∧ x ≠ t := by
  unfold edge at e
  split at e <;> split at e <;> simp only [Prod.mk.injEq] at e <;> omega
def word (c : Board n p) : List (Move n p) → Word p
  | [] => []
  | a::xs => edge (c a.1) a.2 :: word (place c a.1 a.2) xs
def high (r : Nat) (c : Board n p) : List (Move n p) → Word p
  | [] => []
  | a::xs =>
    let w := high r (place c a.1 a.2) xs
    if a.1.val < r then w else edge (c a.1) a.2 :: w
def Avoids (u : Fin p) (w : Word p) : Prop :=
  ∀ e ∈ w, e.1 ≠ u ∧ e.2 ≠ u
def Plays (j : Nat) (w : Word p) : Prop :=
  ∃ (c : Board j p) (xs : List (Move j p)), LegalPath c xs ∧
    (∀ i, Visits xs i) ∧ word c xs = w
@[simp] theorem length_word (c : Board n p) (xs : List (Move n p)) :
    (word c xs).length = xs.length := by
  induction xs generalizing c with
  | nil => rfl
  | cons a xs ih => simp [word,ih]
theorem word_append (c : Board n p) (xs ys : List (Move n p)) :
    word c (xs++ys) = word c xs ++ word (run c xs) ys := by
  induction xs generalizing c with
  | nil => rfl
  | cons a xs ih => simp [word,run,ih]
theorem visits_cons (x : Move n p) (xs : List (Move n p)) (i : Fin n) :
    Visits (x::xs) i ↔ x.1 = i ∨ Visits xs i := by
  simp [Visits]
theorem visits_append (xs ys : List (Move n p)) (i : Fin n) :
    Visits (xs++ys) i ↔ Visits xs i ∨ Visits ys i := by
  simp only [Visits, List.mem_append, or_and_right, exists_or]
theorem undo (c : Board n p) (a : Move n p) (step : Legal c a) :
    Legal (place c a.1 a.2) (a.1, c a.1) ∧
    place (place c a.1 a.2) a.1 (c a.1) = c := by
  obtain ⟨i,dst⟩ := a
  refine ⟨⟨by simpa [place] using Ne.symm step.1, ?_⟩, ?_⟩
  · intro k hk
    change k < i at hk
    simpa [place,Fin.ne_of_lt hk] using (step.2 k hk).symm
  · funext k
    by_cases h : k=i <;> simp [place,h]
theorem backwards (c : Board n p) (xs : List (Move n p)) (leg : LegalPath c xs) :
    ∃ ys, LegalPath (run c xs) ys ∧ run (run c xs) ys = c ∧
      word (run c xs) ys = (word c xs).reverse ∧ ∀ i, Visits ys i ↔ Visits xs i := by
  induction xs generalizing c with
  | nil => exact ⟨[],trivial,rfl,rfl,fun _ => Iff.rfl⟩
  | cons a xs ih =>
    obtain ⟨ys,ly,last,letters,seen⟩ := ih _ leg.2
    obtain ⟨back,restore⟩ := undo c a leg.1
    refine ⟨ys ++ [(a.1,c a.1)],(legalPath_append ..).mpr ⟨ly,?_⟩,?_,?_,?_⟩
    · rw [show run c (a::xs) = run (place c a.1 a.2) xs from rfl,last]
      exact ⟨back,trivial⟩
    · simpa only [run_append, run, last] using restore
    · simp only [word_append,run,word,letters,last,List.reverse_cons]
      simp [place,edge_symm (c a.1) a.2]
    · intro i
      rw [visits_append,seen, visits_cons]
      simp [Visits, or_comm]
theorem Plays.reverse {w : Word p} (h : Plays j w) : Plays j w.reverse := by
  obtain ⟨c,xs,hx,all,rfl⟩ := h
  obtain ⟨ys,hy,_,e,v⟩ := backwards c xs hx
  exact ⟨_,ys,hy,fun i => (v i).mpr (all i),e⟩
theorem locked (s : Fin n) (lt : s.val ≤ r) (c : Board n p)
    (xs : List (Move n p)) (leg : LegalPath c xs) (fix : ¬ Visits xs s) :
    Avoids (c s) (high r c xs) := by
  induction xs generalizing c with
  | nil => simp [Avoids,high]
  | cons a xs ih =>
    rw [visits_cons] at fix
    have ne : s ≠ a.1 := fun h => fix (.inl h.symm)
    have tail := ih _ leg.2 (fun h => fix (.inr h))
    rw [show place c a.1 a.2 s = c s by simp [place,ne]] at tail
    simp only [high]
    split
    · exact tail
    · intro e he
      rcases List.mem_cons.mp he with rfl | h
      · have ok : c s ≠ c a.1 ∧ c s ≠ a.2 := leg.1.2 s (show s < a.1 by omega)
        unfold edge
        split <;> simp only <;> omega
      · exact tail e h
def stack (c : Board r p) (v : Board m p) : Board (r+m) p :=
  fun i => Fin.addCases (motive := fun _ => Fin p) c v i
@[simp] theorem stack_left (c : Board r p) (v : Board m p) (i : Fin r) :
    stack c v (i.castAdd m) = c i := Fin.addCases_left (motive := fun _ => Fin p) i
@[simp] theorem stack_right (c : Board r p) (v : Board m p) (i : Fin m) :
    stack c v (Fin.natAdd r i) = v i := Fin.addCases_right (motive := fun _ => Fin p) i
def lower (c : Board (r+m) p) : Board r p := fun i => c (i.castAdd m)
def upper (c : Board (r+m) p) : Board m p := fun i => c (Fin.natAdd r i)
theorem stack_lower_upper (c : Board (r+m) p) : stack (lower c) (upper c) = c := by
  funext i
  induction i using Fin.addCases with
  | left i => simp [lower]
  | right i => simp [upper]
theorem place_left (c : Board r p) (v : Board m p) (i : Fin r) (b : Fin p) :
    place (stack c v) (i.castAdd m) b = stack (place c i b) v := by
  funext k
  induction k using Fin.addCases with
  | left k =>
    have eq : k.castAdd m = i.castAdd m ↔ k = i := by simp [Fin.ext_iff]
    simp [place,eq]
  | right k =>
    have ne : Fin.natAdd r k ≠ i.castAdd m := by simp [Fin.ext_iff]; omega
    simp [place,ne]
theorem place_right (c : Board r p) (v : Board m p) (i : Fin m) (b : Fin p) :
    place (stack c v) (Fin.natAdd r i) b = stack c (place v i b) := by
  funext k
  induction k using Fin.addCases with
  | right k =>
    have eq : Fin.natAdd r k = Fin.natAdd r i ↔ k = i := by simp [Fin.ext_iff]
    simp [place,eq]
  | left k =>
    have ne : k.castAdd m ≠ Fin.natAdd r i := by simp [Fin.ext_iff]; omega
    simp [place,ne]
theorem legal_left (c : Board r p) (v : Board m p) (i : Fin r) (b : Fin p) :
    Legal (stack c v) (i.castAdd m,b) ↔ Legal c (i,b) := by
  simp only [Legal,stack_left]
  constructor
  · rintro ⟨ne,h⟩
    exact ⟨ne,fun t ht => by simpa using h (t.castAdd m) ht⟩
  · rintro ⟨ne,h⟩
    refine ⟨ne,?_⟩
    intro t
    induction t using Fin.addCases with
    | left t => simpa only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd, stack_left, stack_right, Nat.add_lt_add_iff_left] using (h t)
    | right t => simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]; omega
theorem legal_right (c : Board r p) (v : Board m p) (i : Fin m) (b : Fin p) :
    Legal (stack c v) (Fin.natAdd r i,b) ↔
      Legal v (i,b) ∧ ∀ t, c t ≠ v i ∧ c t ≠ b := by
  simp only [Legal,stack_right]
  constructor
  · rintro ⟨ne,h⟩
    refine ⟨⟨ne,fun t ht => ?_⟩,fun t => ?_⟩
    · simpa using h (Fin.natAdd r t) (by simpa only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd, stack_left, stack_right, Nat.add_lt_add_iff_left] using ht)
    · simpa using h (t.castAdd m) (by simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]; omega)
  · rintro ⟨⟨ne,h⟩,clear⟩
    refine ⟨ne,?_⟩
    intro t
    induction t using Fin.addCases with
    | left t => intro _; simpa using clear t
    | right t => simpa only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd, stack_left, stack_right, Nat.add_lt_add_iff_left] using h t
theorem project (c : Board r p) (d : Board m p)
    (xs : List (Move (r+m) p)) (leg : LegalPath (stack c d) xs) :
    ∃ ys : List (Move m p), LegalPath d ys ∧ word d ys = high r (stack c d) xs ∧
      ∀ i, Visits xs (Fin.natAdd r i) → Visits ys i := by
  induction xs generalizing c d with
  | nil => exact ⟨[],trivial,rfl,fun _ h => by simp [Visits] at h⟩
  | cons a xs ih =>
    obtain ⟨i,b⟩ := a
    simp only [LegalPath] at leg
    induction i using Fin.addCases with
    | left i =>
      rw [place_left] at leg
      obtain ⟨ys,hy,e,h⟩ := ih _ _ leg.2
      refine ⟨ys,hy,by simp [high,place_left,e],?_⟩
      intro t vi
      rcases (visits_cons ..).mp vi with bad | v
      · simp [Fin.ext_iff] at bad; omega
      · exact h t v
    | right i =>
      rw [place_right,legal_right] at leg
      obtain ⟨ys,hy,e,h⟩ := ih _ _ leg.2
      refine ⟨(i,b)::ys,⟨leg.1.1,hy⟩,by simp [word,high,place_right,e, Nat.not_lt_of_le (Nat.le_add_right r i.val)],?_⟩
      intro t vi
      rw [visits_cons] at vi ⊢
      exact vi.imp (by simp [Fin.ext_iff]) (h t)
theorem substitute (c : Board r p) (d : Board m p) (xs : List (Move (r+m) p))
    (v : Board j p) (ys : List (Move j p))
    (leg : LegalPath (stack c d) xs) (ly : LegalPath v ys)
    (sub : (word v ys).Sublist (high r (stack c d) xs)) :
    ∃ zs : List (Move (r+j) p), LegalPath (stack c v) zs ∧
      (word (stack c v) zs).Sublist (word (stack c d) xs) ∧
      zs.length + (high r (stack c d) xs).length = xs.length + ys.length ∧
      (∀ i : Fin r, Visits xs (i.castAdd m) → Visits zs (i.castAdd j)) ∧
      (∀ i : Fin j, Visits ys i → Visits zs (Fin.natAdd r i)) := by
  induction xs generalizing c d v ys with
  | nil =>
    have len := sub.length_le
    simp [high] at len
    subst ys
    exact ⟨[],trivial,.refl _,rfl,fun _ h => by simp [Visits] at h,fun _ h => by simp [Visits] at h⟩
  | cons a xs ih =>
    obtain ⟨i,b⟩ := a
    simp only [LegalPath] at leg
    induction i using Fin.addCases with
    | left i =>
      rw [place_left,legal_left] at leg
      simp [high,place_left] at sub
      obtain ⟨zs,hz,w,len,lo,hi⟩ := ih _ _ _ _ leg.2 ly sub
      refine ⟨(i.castAdd j,b)::zs,?_,?_,?_,?_,?_⟩
      · simpa only [LegalPath,legal_left,place_left] using And.intro leg.1 hz
      · simp only [word,stack_left,place_left]
        exact .cons₂ _ w
      · simp [high,place_left]; omega
      · intro t h
        rw [visits_cons] at h ⊢
        exact h.imp (by simp [Fin.ext_iff]) (lo t)
      · intro t h
        exact (visits_cons ..).mpr (.inr (hi t h))
    | right i =>
      rw [place_right,legal_right] at leg
      have no : ¬ (Fin.natAdd r i).val < r := by simp
      simp only [high,no,if_false,place_right,stack_right] at sub
      have skip (t : Fin r) (h : Visits ((Fin.natAdd r i,b)::xs) (t.castAdd m)) :
          Visits xs (t.castAdd m) := by
        rcases (visits_cons ..).mp h with bad | h
        · simp [Fin.ext_iff] at bad; omega
        · exact h
      rcases List.sublist_cons_iff.mp sub with tail | ⟨rest,eq,tail⟩
      · obtain ⟨zs,hz,w,len,lo,hi⟩ := ih _ _ _ _ leg.2 ly tail
        refine ⟨zs,hz,?_,?_,fun t h => lo t (skip t h),hi⟩
        · simp only [word,stack_right,place_right]
          exact .cons _ w
        · simp only [high,no,if_false,place_right,List.length_cons]; omega
      · cases ys with
        | nil => simp [word] at eq
        | cons a ys =>
          obtain ⟨k,toPeg⟩ := a
          simp only [word,List.cons.injEq] at eq
          rw [← eq.2] at tail
          obtain ⟨zs,hz,w,len,lo,hi⟩ := ih _ _ _ _ leg.2 ly.2 tail
          refine ⟨(Fin.natAdd r k,toPeg)::zs,?_,?_,?_,?_,?_⟩
          · simp only [LegalPath,legal_right,place_right]
            exact ⟨⟨ly.1,fun t => edge_clear eq.1.symm (leg.1.2 t)⟩,hz⟩
          · simp only [word,stack_right,place_right,eq.1]
            exact .cons₂ _ w
          · simp only [high,no,if_false,place_right,List.length_cons]; omega
          · intro t h
            exact (visits_cons ..).mpr (.inr (lo t (skip t h)))
          · intro t h
            rw [visits_cons] at h ⊢
            exact h.imp (fun e => congrArg (Fin.natAdd r) e) (hi t)
theorem projectUpper (r : Nat) (c : Board (r+m) p)
    (xs : List (Move (r+m) p)) (leg : LegalPath c xs) :
    ∃ ys : List (Move m p), LegalPath (upper c) ys ∧ word (upper c) ys = high r c xs ∧
      ∀ i, Visits xs (Fin.natAdd r i) → Visits ys i := by
  have a := project (lower c) (upper c) xs (by rwa [stack_lower_upper])
  rwa [stack_lower_upper] at a
theorem reinsert (r : Nat) (c : Board (r+m) p) (xs : List (Move (r+m) p))
    (leg : LegalPath c xs) (cover : GrosuCut.Covers r xs)
    {V : Word p} (sub : V.Sublist (high r c xs)) (play : Plays j V) :
    ∃ W : Word p, Plays (r+j) W ∧ W.Sublist (word c xs) ∧
      W.length + (high r c xs).length = xs.length + V.length := by
  obtain ⟨v,ys,ly,all,rfl⟩ := play
  have a := substitute (lower c) (upper c) xs v ys (by rwa [stack_lower_upper]) ly
    (by rwa [stack_lower_upper])
  rw [stack_lower_upper] at a
  obtain ⟨zs,hz,w,len,lo,hi⟩ := a
  refine ⟨_,⟨_,zs,hz,?_,rfl⟩,w,by simpa⟩
  intro i
  induction i using Fin.addCases with
  | left i => exact lo i (cover _ i.isLt)
  | right i => exact hi i (all i)
end Hanoi.Replay

namespace Hanoi.Replay
open Essential GrosuCut
variable {n p r : Nat} {w : Word p}
structure Fork (n : Nat) (w : Word p) where
  low : Nat
  bound : low ≤ n
  u : Board n p
  v : Board n p
  xs : List (Move n p)
  ys : List (Move n p)
  P : Fin p
  Q : Fin p
  diff : P ≠ Q
  left : LegalPath u xs
  right : LegalPath v ys
  loL : Covers low xs
  loR : Covers low ys
  seen : ∀ i, Visits xs i ∨ Visits ys i
  common : ∀ i : Fin n, low ≤ i.val → u i = v i
  offL : Avoids P (high low u xs)
  offR : Avoids Q (high low v ys)
  pre : (word u xs).reverse <+: w
  suf : word v ys <:+ w
  len : xs.length + ys.length ≤ w.length + 1
def Fork.flip (f : Fork n w) : Fork n w.reverse :=
  ⟨f.low, f.bound, f.v, f.u, f.ys, f.xs, f.Q, f.P, f.diff.symm,
   f.right, f.left, f.loR, f.loL, fun i => (f.seen i).symm,
   fun i h => (f.common i h).symm, f.offR, f.offL, f.suf.reverse,
   by simpa using f.pre.reverse, by rw [List.length_reverse,Nat.add_comm]; exact f.len⟩
theorem Avoids.sub {t : Word p} {P : Fin p} (h : Avoids P w) (inc : t.Sublist w) : Avoids P t :=
  fun e he => h e (inc.subset he)
theorem Avoids.step {P a b : Fin p} (h : Avoids P (edge a b::w)) :
    (a ≠ P ∧ b ≠ P) ∧ Avoids P w := by
  have hh := h _ List.mem_cons_self
  refine ⟨?_,fun e he => h e (List.mem_cons_of_mem _ he)⟩
  unfold edge at hh
  split at hh <;> simp only at hh <;> omega
theorem Avoids.start {P : Fin p} {c : Board n p} {xs : List (Move n p)}
    (h : Avoids P (word c xs)) {i : Fin n} (v : Visits xs i) : c i ≠ P := by
  induction xs generalizing c with
  | nil => simp [Visits] at v
  | cons a xs ih =>
    rw [word] at h
    by_cases eq : i = a.1
    · exact eq.symm ▸ h.step.1.1
    · have a' := ih h.step.2 (((visits_cons ..).mp v).resolve_left (Ne.symm eq))
      simpa [place,eq] using a'
theorem high_sub (r : Nat) (c : Board n p) (xs : List (Move n p)) :
    (high r c xs).Sublist (word c xs) := by
  induction xs generalizing c with
  | nil => exact .refl _
  | cons a xs ih =>
    simp only [high,word]
    split
    · exact .cons _ (ih _)
    · exact .cons₂ _ (ih _)
structure EndBlock (n p : Nat) where
  atStart : Board n p
  moves : List (Move n p)
def EndBlock.Marks (L : EndBlock n p) (c : Board n p) (xs : List (Move n p)) :=
  ∃ before, xs = before ++ L.moves ∧ run c before = L.atStart
variable {L R : EndBlock n p}
theorem EndBlock.Marks.push {c : Board n p} {xs : List (Move n p)} {a : Move n p}
    (h : L.Marks c xs) (step : Legal c a) :
    L.Marks (place c a.1 a.2) ((a.1,c a.1)::xs) := by
  obtain ⟨us,rfl,e⟩ := h
  exact ⟨(a.1,c a.1)::us,rfl,by rw [run,(undo c a step).2]; exact e⟩
theorem EndBlock.Marks.pop {c : Board n p} {xs : List (Move n p)} {a : Move n p}
    (h : L.Marks c (a::xs)) (room : L.moves.length ≤ xs.length) :
    L.Marks (place c a.1 a.2) xs := by
  obtain ⟨us,e,r⟩ := h
  cases us with
  | nil =>
    have := congrArg List.length e
    simp only [List.length_cons,List.nil_append] at this
    omega
  | cons b us =>
    rw [List.cons_append] at e
    obtain ⟨rfl,rfl⟩ := List.cons.inj e
    exact ⟨us,rfl,r⟩
def Fits (n : Nat) (L R : EndBlock n p) (w : Word p) (u v : Nat) : Prop :=
  ∃ f : Fork n w, f.xs.length ≤ u ∧ f.ys.length ≤ v ∧ L.Marks f.u f.xs ∧ R.Marks f.v f.ys
variable {u v : Nat}
private structure Join (L R : EndBlock n p) (w : Word p) (r : Nat) (c : Board n p)
    (xs ys : List (Move n p)) : Prop where
  left : LegalPath c xs
  right : LegalPath c ys
  loL : Covers r xs
  loR : Covers r ys
  seen : ∀ i, Visits xs i ∨ Visits ys i
  eq : (word c xs).reverse ++ word c ys = w
  markL : L.Marks c xs
  markR : R.Marks c ys
variable {c : Board n p} {xs ys : List (Move n p)}
theorem Join.swap (h : Join L R w r c xs ys) : Join R L w.reverse r c ys xs :=
  ⟨h.right,h.left,h.loR,h.loL,fun i => (h.seen i).symm, by simp [← h.eq],h.markR,h.markL⟩
theorem Join.finish (h : Join L R w r c xs ys) (hu : xs.length ≤ u) (hv : ys.length ≤ v) (hr : r ≤ n)
    {P Q : Fin p} (ne : P ≠ Q) (a : Avoids P (high r c xs)) (b : Avoids Q (high r c ys)) :
    Fits n L R w u v := by
  refine ⟨⟨r,hr,c,c,xs,ys,P,Q,ne,h.left,h.right,h.loL,h.loR,h.seen,
    fun _ _ => rfl,a,b,?_,?_,?_⟩,hu,hv,h.markL,h.markR⟩
  · rw [← h.eq]; exact List.prefix_append ..
  · rw [← h.eq]; exact List.suffix_append ..
  · simp [← h.eq]
def Possible (n : Nat) (L R : EndBlock n p) (w : Word p) (u v r : Nat) : Prop :=
  ∃ c : Board n p, ∃ xs ys, Join L R w r c xs ys ∧ xs.length ≤ u ∧ ys.length ≤ v
theorem maximal {r : Nat} (hr : r ≤ n) (a : Possible n L R w u v r) :
    ∃ t, t ≤ n ∧ Possible n L R w u v t ∧ (t < n → ¬Possible n L R w u v (t+1)) := by
  by_cases improve : r < n ∧ Possible n L R w u v (r+1)
  · exact maximal (r := r+1) (by omega) improve.2
  · exact ⟨r,hr,a,fun lt b => improve ⟨lt,b⟩⟩
termination_by n-r
theorem grow {b : Fin n} (hb : b.val = r) (h : Covers r xs)
    (v : Visits xs b) : Covers (r+1) xs := by
  intro i hi
  by_cases e : i = b
  · exact e.symm ▸ v
  · exact h i (by omega)
theorem not_both (h : Join L R w r c xs ys) (hu : xs.length ≤ u) (hv : ys.length ≤ v) (no : ¬Possible n L R w u v (r+1))
    (b : Fin n) (hb : b.val = r) (a : Visits xs b) (d : Visits ys b) : False :=
  no ⟨c,xs,ys,{ h with loL := grow hb h.loL a, loR := grow hb h.loR d },hu,hv⟩
theorem Join.slide {a : Move n p} (h : Join L R w r c xs (a::ys))
    (tail : Covers r ys) (room : R.moves.length ≤ ys.length) : Join L R w r (place c a.1 a.2) ((a.1,c a.1)::xs) ys := by
  obtain ⟨step,restore⟩ := undo c a h.right.1
  refine ⟨⟨step,by rw [restore]; exact h.left⟩,h.right.2,
    fun i hi => (visits_cons ..).mpr (.inr (h.loL i hi)),tail,?_,?_,h.markL.push h.right.1,h.markR.pop room⟩
  · intro i
    have v := h.seen i
    rw [visits_cons] at v ⊢
    exact v.elim (fun l => .inl (.inr l)) (fun t => t.elim (fun e => .inl (.inl e)) Or.inr)
  · simp only [← h.eq,word,restore,List.reverse_cons,List.append_assoc,List.singleton_append]
    simp [place,edge_symm (c a.1) a.2]
theorem center {a : Move n p} (h : Join L R w r c xs (a::ys))
    (hu : xs.length < u) (hv : (a::ys).length ≤ v)
    (no : ¬Possible n L R w u v (r+1)) (tail : Covers r ys)
    (room : R.moves.length ≤ ys.length) (ha : a.1.val = r) (fix : ¬Visits xs a.1) : Fits n L R w u v := by
  have s := h.slide tail room
  have v : Visits ((a.1,c a.1)::xs) a.1 := (visits_cons ..).mpr (.inl rfl)
  have v' : Visits (a::ys) a.1 := (visits_cons ..).mpr (.inl rfl)
  have fixed : ¬Visits ys a.1 := not_both s (show ((a.1,c a.1)::xs).length ≤ u from hu)
    (Nat.le_trans (by simp) hv) no a.1 ha v
  refine ⟨⟨r+1,by omega,_,_,_,_,_,_,h.right.1.1,s.left,h.right,
    grow ha s.loL v,grow ha h.loR v',?_,?_,?_,?_,?_,?_,?_⟩,hu,hv,s.markL,h.markR⟩
  · intro i
    exact (h.seen i).imp (fun l => (visits_cons ..).mpr (.inr l)) id
  · intro i hi
    simp [place,show i ≠ a.1 by omega]
  · have restore := (undo c a h.right.1).2
    simp only [high,if_pos (show a.1.val < r+1 by omega),restore]
    exact locked _ (by omega) _ _ h.left fix
  · have off := locked a.1 (show a.1.val ≤ r+1 by omega) _ _ h.right.2 fixed
    rw [show place c a.1 a.2 a.1 = a.2 by simp [place]] at off
    simpa only [high,if_pos (show a.1.val < r+1 by omega)] using off
  · rw [← s.eq]; exact List.prefix_append ..
  · rw [← h.eq]; exact List.suffix_append ..
  · simp [← h.eq,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
theorem lastLow {a : Move n p} (h : Join L R w r c xs (a::ys))
    (hu : xs.length ≤ u) (hv : (a::ys).length ≤ v)
    (b : Fin n) (hb : b.val = r) (fix : ¬Visits xs b) (miss : ¬Covers r ys) :
    Fits n L R w u v := by
  have crit : a.1.val < r ∧ ¬Visits ys a.1 := by
    apply Classical.byContradiction
    intro fail
    apply miss
    intro i hi
    rcases (visits_cons ..).mp (h.loR i hi) with e | v
    · subst i; exact Classical.byContradiction (fun nv => fail ⟨hi,nv⟩)
    · exact v
  have vb : Visits ys b := by
    rcases (visits_cons ..).mp ((h.seen b).resolve_left fix) with e | v
    · omega
    · exact v
  have ne : c b ≠ a.2 := by
    have bar := barrier a.1 b (by omega) _ _ h.right.2 crit.2
    intro eq
    exact bar.1 (by simp [place,show b ≠ a.1 by omega,eq]) vb
  apply h.finish hu hv (by omega) ne (locked b (by omega) _ _ h.left fix)
  have off := locked a.1 (show a.1.val ≤ r by omega) _ _ h.right.2 crit.2
  rw [show place c a.1 a.2 a.1 = a.2 by simp [place]] at off
  simpa only [high,if_pos crit.1] using off
theorem seek (h : Join L R w r c xs ys) (no : ¬Possible n L R w u v (r+1))
    (limit : R.moves.length + u ≤ w.length)
    (bound : ∀ A B : Word p, A ++ B = w → A.length = u → ∃ P, Avoids P B)
    (hu : xs.length ≤ u) (hv : ys.length ≤ v)
    (b : Fin n) (hb : b.val = r) (fix : ¬Visits xs b) : Fits n L R w u v := by
  induction ys generalizing c xs with
  | nil => simpa [Visits] using (h.seen b).resolve_left fix
  | cons a ys ih =>
    by_cases full : xs.length = u
    · obtain ⟨P,off⟩ := bound _ _ h.eq (by simpa using full)
      have ne := off.start ((h.seen b).resolve_left fix)
      exact h.finish hu hv (by omega) ne (locked b (by omega) _ _ h.left fix)
        (off.sub (high_sub ..))
    have room : R.moves.length ≤ ys.length := by
      have len := congrArg List.length h.eq
      simp only [List.length_append,List.length_reverse,length_word,List.length_cons] at len
      omega
    by_cases tail : Covers r ys
    · by_cases eq : a.1 = b
      · subst b; exact center h (by omega) hv no tail room hb fix
      · apply ih (h.slide tail room) (by simp; omega) (Nat.le_trans (by simp) hv)
        rw [visits_cons]
        exact fun moved => fix (moved.resolve_left eq)
    · exact lastLow h hu hv b hb fix tail
theorem high_empty (h : n ≤ r) (c : Board n p) (xs : List (Move n p)) :
    high r c xs = [] := by
  induction xs generalizing c with
  | nil => rfl
  | cons a xs ih => simp only [high,if_pos (show a.1.val < r by omega),ih]
theorem fork_reserved (hp : 2 ≤ p) {U V : Word p} {P : Fin p}
    {c : Board n p} {ys : List (Move n p)}
    (ly : LegalPath c ys) (all : ∀ i, Visits ys i) (words : word c ys = (U++V).reverse)
    (away : Avoids P U) (mark : L.Marks c ys) (room : L.moves.length ≤ U.length) :
    ∃ f : Fork n (U ++ V), f.ys.length ≤ V.length ∧ L.Marks f.u f.xs := by
  let R : EndBlock n p := ⟨c,[]⟩
  have seed : Possible n L R (U ++ V) (U ++ V).length V.length 0 := by
    refine ⟨_,ys,[],⟨ly,trivial,fun _ hi => by omega,fun _ hi => by omega,
      fun i => .inl (all i),?_,mark,⟨[],rfl,rfl⟩⟩,?_,Nat.zero_le _⟩
    · simp [words,word]
    · have len := congrArg List.length words
      rw [List.length_reverse,length_word] at len
      exact Nat.le_of_eq len
  obtain ⟨r,hr,⟨d,xs,zs,h,hu,hv⟩,maxr⟩ := maximal (Nat.zero_le n) seed
  by_cases lt : r < n
  · have no := maxr lt
    let b : Fin n := ⟨r,lt⟩
    by_cases moved : Visits xs b
    · have no' : ¬Possible n R L (U ++ V).reverse V.length (U ++ V).length (r+1) := by
        rintro ⟨e,as,bs,h',ha,hb⟩
        exact no ⟨e,bs,as,by simpa using h'.swap,hb,ha⟩
      have bound : ∀ A B : Word p, A ++ B = (U ++ V).reverse →
          A.length = V.length → ∃ Q, Avoids Q B := by
        intro A B he len
        rw [List.reverse_append] at he
        have equal : B = U.reverse := List.append_inj_right he (by simpa using len)
        exact ⟨P,fun e mem => away e (List.mem_reverse.mp (equal ▸ mem))⟩
      obtain ⟨f,small,_,_,kept⟩ := seek h.swap no'
        (by rw [List.length_reverse,List.length_append]; omega) bound hv hu b rfl
        (not_both h hu hv no b rfl moved)
      have result : ∃ g : Fork n (U ++ V).reverse.reverse,
          g.ys.length ≤ V.length ∧ L.Marks g.u g.xs := ⟨f.flip,small,kept⟩
      rw [List.reverse_reverse] at result
      exact result
    · have bound : ∀ A B : Word p, A ++ B = U ++ V →
          A.length = (U ++ V).length → ∃ Q, Avoids Q B := by
        intro A B he len
        rw [← he,List.length_append] at len
        have empty := List.eq_nil_of_length_eq_zero (show B.length = 0 by omega)
        exact ⟨P,by simp [empty,Avoids]⟩
      obtain ⟨f,_,small,kept,_⟩ := seek h no (by simp [R]) bound hu hv b rfl moved
      exact ⟨f,small,kept⟩
  · have ne : (⟨0,by omega⟩ : Fin p) ≠ ⟨1,by omega⟩ := by simp
    obtain ⟨f,_,small,kept,_⟩ := h.finish hu hv hr ne
      (by simp [high_empty (show n ≤ r by omega),Avoids])
      (by simp [high_empty (show n ≤ r by omega),Avoids])
    exact ⟨f,small,kept⟩
theorem fork_after (hp : 2 ≤ p) {U V : Word p} {P : Fin p}
    (play : Plays n (U ++ V)) (away : Avoids P U) :
    ∃ f : Fork n (U ++ V), f.ys.length ≤ V.length := by
  obtain ⟨c,ms,leg,all,eq⟩ := play
  obtain ⟨ys,ly,_,words,seen⟩ := backwards c ms leg
  have mark : (EndBlock.mk (run (run c ms) ys) []).Marks (run c ms) ys :=
    ⟨ys,by simp,rfl⟩
  obtain ⟨f,small,_⟩ := fork_reserved hp ly (fun i => (seen i).mpr (all i))
    (by rw [words,eq]) away mark (Nat.zero_le _)
  exact ⟨f,small⟩
theorem fork (hp : 2 ≤ p) (c : Board n p) (ms : List (Move n p))
    (leg : LegalPath c ms) (all : ∀ i, Visits ms i) : Nonempty (Fork n (word c ms)) := by
  obtain ⟨f,_⟩ := fork_after (n := n) (P := ⟨0,by omega⟩)
    (U := []) (V := word c ms) hp ⟨c,ms,leg,all,rfl⟩ (by simp [Avoids])
  exact ⟨f⟩
end Hanoi.Replay

namespace Hanoi.Replay
open Essential GrosuCut
variable {p n μ K D : Nat} {w : Word p}
def Support (p μ K : Nat) : Prop :=
  ∀ {n} (c : Board n p) (xs : List (Move n p)), LegalPath c xs →
    (∀ i, Visits xs i) → μ*n ≤ xs.length + K
def PairPrice (p μ D : Nat) : Prop :=
  ∀ {m} (c : Board m p) (xs ys : List (Move m p)) (P Q : Fin p), P ≠ Q →
    LegalPath c xs → LegalPath c ys → Avoids P (word c xs) → Avoids Q (word c ys) →
    (∀ i, Visits xs i ∨ Visits ys i) →
    ∃ i j, ∃ X Y : Word p, Plays i X ∧ X.Sublist (word c xs) ∧
      Plays j Y ∧ Y.Sublist (word c ys) ∧
      2*μ*m + X.length + Y.length ≤ xs.length + ys.length + μ*(i+j) + D
theorem Support.play (s : Support p μ K) (h : Plays n w) : μ*n ≤ w.length + K := by
  obtain ⟨c,xs,hx,all,rfl⟩ := h
  rw [length_word]
  exact s c xs hx all
theorem liftPair {r : Nat} (hr : r ≤ n) (u v : Board n p)
    (xs ys : List (Move n p)) (P Q : Fin p) (diff : P ≠ Q)
    (left : LegalPath u xs) (right : LegalPath v ys)
    (loL : Covers r xs) (loR : Covers r ys)
    (seen : ∀ i, Visits xs i ∨ Visits ys i)
    (common : ∀ i : Fin n, r ≤ i.val → u i = v i)
    (offL : Avoids P (high r u xs)) (offR : Avoids Q (high r v ys))
    (q : PairPrice p μ D) :
    ∃ i j, ∃ X Y : Word p, Plays i X ∧ X.Sublist (word u xs) ∧
      Plays j Y ∧ Y.Sublist (word v ys) ∧
      2*μ*n + X.length + Y.length ≤ xs.length + ys.length + μ*(i+j) + D := by
  obtain ⟨m,e⟩ := Nat.exists_eq_add_of_le hr
  subst n
  obtain ⟨as,la,ea,va⟩ := projectUpper r u xs left
  obtain ⟨bs,lb,eb,vb⟩ := projectUpper r v ys right
  have eq : upper (r := r) u = upper (r := r) v :=
    funext (fun i => common (Fin.natAdd r i) (Nat.le_add_right ..))
  rw [← eq] at lb eb
  obtain ⟨i,j,A,B,pa,sa,pb,sb,cost⟩ := q (upper u) as bs P Q diff la lb
    (by rwa [ea]) (by rwa [eb]) (fun i => (seen (Fin.natAdd r i)).imp (va i) (vb i))
  rw [ea] at sa
  rw [eb] at sb
  obtain ⟨X,px,sx,lx⟩ := reinsert r u xs left loL sa pa
  obtain ⟨Y,py,sy,ly⟩ := reinsert r v ys right loR sb pb
  rw [← ea,length_word] at lx
  rw [← eb,length_word] at ly
  refine ⟨_,_,X,Y,px,sx,py,sy,?_⟩
  simp only [Nat.mul_add,Nat.mul_assoc] at cost ⊢
  omega
theorem Fork.price (f : Fork n w) (q : PairPrice p μ D) :
    ∃ i j, ∃ X Y : Word p, Plays i X ∧ X.Sublist (word f.u f.xs) ∧
      Plays j Y ∧ Y.Sublist (word f.v f.ys) ∧
      2*μ*n + X.length + Y.length ≤ w.length + 1 + μ*(i+j) + D := by
  obtain ⟨i,j,X,Y,x,s,y,t,h⟩ := liftPair f.bound f.u f.v f.xs f.ys f.P f.Q f.diff
    f.left f.right f.loL f.loR f.seen f.common f.offL f.offR q
  exact ⟨i,j,X,Y,x,s,y,t,by have := f.len; omega⟩
theorem Support.double (s : Support p μ K) (hp : 2 ≤ p) (q : PairPrice p μ D) :
    Support p (2*μ) (2*K + D + 1) := by
  intro n c xs leg all
  obtain ⟨f⟩ := fork hp c xs leg all
  obtain ⟨i,j,X,Y,x,_,y,_,h⟩ := f.price q
  have a := s.play x
  have b := s.play y
  rw [length_word,Nat.mul_add] at h
  omega
theorem Fork.rightPrice (f : Fork n w) (s : Support p μ K) (q : PairPrice p μ D) :
    ∃ j, ∃ Y : Word p, Plays j Y ∧ Y.Sublist (word f.v f.ys) ∧
      2*μ*n + Y.length ≤ w.length + μ*j + (K + D + 1) := by
  obtain ⟨i,j,X,Y,x,_,y,sub,h⟩ := f.price q
  have a := s.play x
  rw [Nat.mul_add] at h
  exact ⟨j,Y,y,sub,by omega⟩
theorem Support.free (s : Support p μ K) (hp : 2 ≤ p) (q : PairPrice p μ D)
    (h : Plays n w) : ∃ j, ∃ Y : Word p, Plays j Y ∧ Y.Sublist w ∧
      2*μ*n + Y.length ≤ w.length + μ*j + (K + D + 1) := by
  obtain ⟨c,xs,hx,all,rfl⟩ := h
  obtain ⟨f⟩ := fork hp c xs hx all
  obtain ⟨j,Y,y,sub,cost⟩ := f.rightPrice s q
  exact ⟨j,Y,y,sub.trans f.suf.sublist,cost⟩
end Hanoi.Replay

namespace Hanoi.Replay.Gates
open Essential
abbrev Mask (p : Nat) := Fin p → Prop
abbrev Request (p : Nat) := List (Mask p)
variable {n m p : Nat}
def ends (x y : Fin p) : Mask p := fun z => z = x ∨ z = y
inductive Reads : Board n p → List (Move n p) → Request p → Request p → Prop
  | done (c) : Reads c [] [] []
  | move {c xs W U i b} (leg : Legal c (i,b)) (rest : Reads (place c i b) xs W U) :
      Reads c ((i,b)::xs) W (ends (c i) b :: U)
  | see {c xs W U} {A : Mask p} (free : ∀ i, ¬ A (c i)) (rest : Reads c xs W U) :
      Reads c xs (A::W) (A::U)
variable {c : Board n p} {d : Board m p} {xs : List (Move n p)}
    {ys : List (Move m p)} {U V W : Request p}
theorem Reads.legal (h : Reads c xs W U) : LegalPath c xs := by
  induction h with
  | done => trivial
  | move leg _ ih => exact ⟨leg,ih⟩
  | see _ _ ih => exact ih
theorem Reads.length (h : Reads c xs W U) : U.length = W.length + xs.length := by
  induction h <;> simp only [List.length_nil, List.length_cons] <;> omega
theorem no_requests (c : Board n p) (xs : List (Move n p)) :
    (∃ U, Reads c xs [] U) ↔ LegalPath c xs := by
  constructor
  · rintro ⟨_,h⟩
    exact h.legal
  · intro h
    induction xs generalizing c with
    | nil => exact ⟨_,.done c⟩
    | cons a xs ih =>
      obtain ⟨i,b⟩ := a
      obtain ⟨_,tail⟩ := ih _ h.2
      exact ⟨_,.move h.1 tail⟩
def Joined (xs : List (Move n p)) (ys : List (Move m p))
    (zs : List (Move (n+m) p)) : Prop :=
  zs.length = xs.length + ys.length ∧
  (∀ i : Fin n, Visits zs (i.castAdd m) ↔ Visits xs i) ∧
  (∀ i : Fin m, Visits zs (Fin.natAdd n i) ↔ Visits ys i)
variable {zs : List (Move (n+m) p)}
theorem Joined.left (j : Joined xs ys zs) (i : Fin n) (b : Fin p) :
    Joined ((i,b)::xs) ys ((i.castAdd m,b)::zs) := by
  obtain ⟨len,l,r⟩ := j
  refine ⟨by simp [len,Nat.succ_add],?_,?_⟩
  · intro t
    rw [visits_cons,visits_cons,l]
    simp [Fin.ext_iff]
  · intro t
    rw [visits_cons,r]
    simp [Fin.ext_iff]; omega
theorem Joined.right (j : Joined xs ys zs) (i : Fin m) (b : Fin p) :
    Joined xs ((i,b)::ys) ((Fin.natAdd n i,b)::zs) := by
  obtain ⟨len,l,r⟩ := j
  refine ⟨by simp [len,Nat.add_assoc],?_,?_⟩
  · intro t
    rw [visits_cons,l]
    simp [Fin.ext_iff]; omega
  · intro t
    rw [visits_cons,visits_cons,r]
    simp [Fin.ext_iff]
theorem merge (lo : Reads c xs U V) (hi : Reads d ys W U) :
    ∃ zs, Reads (stack c d) zs W V ∧ Joined xs ys zs ∧
      run (stack c d) zs = stack (run c xs) (run d ys) := by
  induction lo generalizing d ys W with
  | done c =>
    cases hi
    exact ⟨[],.done _,⟨rfl,by simp [Visits],by simp [Visits]⟩,rfl⟩
  | @move c xs W U i b leg _ ih =>
    obtain ⟨z,zok,j,final⟩ := ih hi
    refine ⟨(i.castAdd m,b)::z,?_,j.left i b,?_⟩
    · rw [← stack_left c d i]
      exact .move ((legal_left ..).mpr leg) (by rw [place_left]; exact zok)
    · simpa only [run,place_left] using final
  | @see c xs W U A free _ ih =>
    cases hi with
    | @move d ys R _ i b leg tail =>
      obtain ⟨z,zok,j,final⟩ := ih tail
      refine ⟨(Fin.natAdd n i,b)::z,?_,j.right i b,?_⟩
      · rw [← stack_right c d i]
        apply Reads.move
        · exact (legal_right ..).mpr ⟨leg,fun a => by simpa [ends] using free a⟩
        · rw [place_right]
          exact zok
      · simpa only [run,place_right] using final
    | see clear tail =>
      obtain ⟨z,zok,j,final⟩ := ih tail
      refine ⟨z,.see ?_ zok,j,final⟩
      intro i
      induction i using Fin.addCases with
      | left i => simpa using free i
      | right i => simpa using clear i
theorem splitAt (h : Reads (stack c d) zs W V) :
    ∃ xs ys U, Reads c xs U V ∧ Reads d ys W U ∧ Joined xs ys zs ∧
      run (stack c d) zs = stack (run c xs) (run d ys) := by
  induction V generalizing c d zs W with
  | nil =>
    cases h
    exact ⟨[],[],[],.done _,.done _,⟨rfl,by simp [Visits],by simp [Visits]⟩,rfl⟩
  | cons A V ih =>
    cases h with
    | @move _ z R _ i b leg tail =>
      induction i using Fin.addCases with
      | left i =>
        rw [place_left] at tail
        obtain ⟨x,y,T,hx,hy,j,final⟩ := ih tail
        refine ⟨(i,b)::x,y,T,?_,hy,j.left i b,?_⟩
        · rw [stack_left]
          exact .move ((legal_left ..).mp leg) hx
        · simpa only [run,place_left] using final
      | right i =>
        rw [place_right] at tail
        obtain ⟨x,y,T,hx,hy,j,final⟩ := ih tail
        obtain ⟨legal,clear⟩ := (legal_right ..).mp leg
        refine ⟨x,(i,b)::y,ends (d i) b::T,?_,.move legal hy,j.right i b,?_⟩
        · rw [stack_right]
          exact .see (fun a => by simpa [ends] using clear a) hx
        · simpa only [run,place_right] using final
    | see free tail =>
      obtain ⟨x,y,T,hx,hy,j,final⟩ := ih tail
      exact ⟨x,y,A::T,.see (fun i => by simpa using free (i.castAdd m)) hx,
        .see (fun i => by simpa using free (Fin.natAdd n i)) hy,j,final⟩
def Emits (r : Nat) (W U : Request p) (cost : Nat) : Prop :=
  ∃ (c : Board r p) (xs : List (Move r p)), Reads c xs W U ∧ (∀ i, Visits xs i) ∧ xs.length = cost
def Feasible (r : Nat) (W : Request p) (cost : Nat) : Prop :=
  ∃ U, Emits r W U cost
theorem convolution (n m : Nat) (W : Request p) (t : Nat) :
    Feasible (n+m) W t ↔
    ∃ U a b, Feasible n U a ∧ Emits m W U b ∧ a+b=t := by
  constructor
  · rintro ⟨V,c,z,h,all,rfl⟩
    rw [← stack_lower_upper (r:=n) (m:=m) c] at h
    obtain ⟨x,y,U,hx,hy,⟨len,l,r⟩,_⟩ := splitAt h
    exact ⟨U,x.length,y.length,⟨V,_,x,hx,fun i => (l i).mp (all _),rfl⟩,
      ⟨_,y,hy,fun i => (r i).mp (all _),rfl⟩,len.symm⟩
  · rintro ⟨U,a,b,⟨V,c,x,hx,vx,rfl⟩,⟨d,y,hy,vy,rfl⟩,rfl⟩
    obtain ⟨z,hz,⟨len,l,r⟩,_⟩ := merge hx hy
    refine ⟨V,_,z,hz,?_,len⟩
    intro i
    induction i using Fin.addCases with
    | left i => exact (l i).mpr (vx i)
    | right i => exact (r i).mpr (vy i)
def Bound (μ : Nat) (W : Request p) (k : Nat) : Prop :=
  ∀ n a, Feasible n W a → μ*n ≤ a+k
def Price (μ : Nat) (P : Request p → Nat) : Prop :=
  ∀ W U b, Emits 1 W U b → μ + P U ≤ b + P W
theorem Price.bound {μ : Nat} {P : Request p → Nat} (h : Price μ P) (W : Request p) :
    Bound μ W (P W) := by
  intro r t f
  induction r generalizing W t with
  | zero => simp
  | succ n ih =>
    obtain ⟨U,a,b,lo,hi,rfl⟩ := (convolution n 1 W t).mp f
    have small := ih U a lo
    have big := h W U b hi
    rw [Nat.mul_succ]
    omega
namespace Example
def before (a b c d : Fin p) : Request p :=
  [ends a b, ends b c, ends c d, ends a d, ends a c, ends b c,
   ends b d, ends c d, ends b c, ends a b, ends a d]
def after (a b c d : Fin p) : Request p :=
  [ends a b, ends b c, ends d b, ends c d, ends a d, ends a c,
   ends b a, ends b c, ends b d, ends c d, ends b c, ends a c, ends a b, ends a d]
end Example
end Hanoi.Replay.Gates

namespace Hanoi.Replay
open Essential
variable {n p q k j μ L D : Nat} {w t : Word p}
def Score (μ : Nat) (w : Word p) (L D : Nat) : Prop :=
  ∃ j, ∃ V : Word p, Plays j V ∧ V.Sublist w ∧ L + V.length ≤ w.length + μ*j + D
theorem Score.weaken {L' D' : Nat} (s : Score μ w L D) (cost : L'+D ≤ L+D') :
    Score μ w L' D' := by
  obtain ⟨i,V,play,sub,h⟩ := s
  exact ⟨i,V,play,sub,by omega⟩
theorem Score.sub {L' D' : Nat} (s : Score μ w L D) (inc : w.Sublist t)
    (cost : L'+w.length+D ≤ L+t.length+D') : Score μ t L' D' := by
  obtain ⟨i,V,play,h,e⟩ := s
  exact ⟨i,V,play,h.trans inc,by omega⟩
theorem Score.mono (s : Score μ w L D) (inc : w.Sublist t) : Score μ t L D :=
  s.sub inc (by have := inc.length_le; omega)
theorem empty_play (p : Nat) : Plays 0 ([] : Word p) :=
  ⟨Fin.elim0,[],trivial,fun i => Fin.elim0 i,rfl⟩
theorem Score.empty (le : L ≤ w.length + D) : Score μ w L D :=
  ⟨0,[],empty_play p,List.nil_sublist _,by simpa⟩
theorem Plays.keep (play : Plays n w) (le : L ≤ μ*n + D) : Score μ w L D :=
  ⟨n,w,play,.refl _,by omega⟩
def liftPeg (P : Fin (k+2)) (a : Fin (k+1)) : Fin (k+2) :=
  if a.val < P.val then ⟨a.val, by omega⟩ else ⟨a.val+1, by omega⟩
theorem lift_omit (P a : Fin (k+2)) (h : a ≠ P) : liftPeg P (omitPeg P a) = a := by
  unfold liftPeg omitPeg
  by_cases lt : a.val < P.val
  · simp [lt]
  · have e : ¬a.val - 1 < P.val := by omega
    simp [lt,e,Fin.ext_iff]; omega
theorem lift_inj (P : Fin (k+2)) {a b : Fin (k+1)} (h : liftPeg P a = liftPeg P b) :
    a = b := by
  unfold liftPeg at h
  split at h <;> split at h <;> simp [Fin.ext_iff] at * <;> omega
def renameEdge (f : Fin p → Fin q) (e : Edge p) : Edge q := edge (f e.1) (f e.2)
@[simp] theorem rename_edge (f : Fin p → Fin q) (a b : Fin p) :
    renameEdge f (edge a b) = edge (f a) (f b) := by
  unfold renameEdge edge
  split <;> simp only <;> first | rfl | exact edge_symm _ _
theorem relabel (f : Fin p → Fin q) (ok : Fin p → Prop)
    (inj : ∀ a b, ok a → ok b → f a = f b → a = b)
    (c : Board n p) (xs : List (Move n p)) (leg : LegalPath c xs)
    (init : ∀ i, ok (c i)) (dests : ∀ a ∈ xs, ok a.2) :
    ∃ ys, LegalPath (f ∘ c) ys ∧ run (f ∘ c) ys = f ∘ run c xs ∧
      word (f ∘ c) ys = (word c xs).map (renameEdge f) ∧
      ∀ i, Visits xs i → Visits ys i := by
  induction xs generalizing c with
  | nil => exact ⟨[],trivial,rfl,rfl,fun _ h => by simp [Visits] at h⟩
  | cons a xs ih =>
    have hd := dests a List.mem_cons_self
    have eq : place (f ∘ c) a.1 (f a.2) = f ∘ place c a.1 a.2 := by
      funext i; by_cases e : i = a.1 <;> simp [place,e]
    obtain ⟨ys,ly,last,letters,v⟩ := ih _ leg.2
      (by intro i; by_cases e : i = a.1 <;> simp [place,e,hd,init])
      (fun b hb => dests _ (List.mem_cons_of_mem _ hb))
    refine ⟨(a.1,f a.2)::ys,⟨?_,by rwa [eq]⟩,?_,?_,?_⟩
    · refine ⟨fun h => leg.1.1 (inj _ _ (init _) hd h),?_⟩
      intro i hi
      have z := leg.1.2 i hi
      exact ⟨fun h => z.1 (inj _ _ (init _) (init _) h),fun h => z.2 (inj _ _ (init _) hd h)⟩
    · simp only [run,eq,last]
    · simp [word,eq,letters]
    · intro i h; rw [visits_cons] at h ⊢; exact h.imp id (v i)
theorem Plays.map (play : Plays n w) (f : Fin p → Fin q)
    (inj : ∀ ⦃a b⦄, f a = f b → a = b) : Plays n (w.map (renameEdge f)) := by
  obtain ⟨c,xs,hx,all,rfl⟩ := play
  obtain ⟨ys,ly,_,letters,v⟩ := relabel f (fun _ => True) (fun _ _ _ _ e => inj e)
    c xs hx (fun _ => trivial) (fun _ _ => trivial)
  exact ⟨_,ys,ly,fun i => v i (all i),letters⟩
theorem Score.map (s : Score μ w L D) (f : Fin p → Fin q)
    (inj : ∀ ⦃a b⦄, f a = f b → a = b) : Score μ (w.map (renameEdge f)) L D := by
  obtain ⟨i,V,h,sub,cost⟩ := s
  exact ⟨i,_,h.map f inj,sub.map _,by simpa⟩
theorem Avoids.dests {P : Fin p} {c : Board n p} {xs : List (Move n p)}
    (h : Avoids P (word c xs)) : ∀ a ∈ xs, a.2 ≠ P := by
  induction xs generalizing c with
  | nil => simp
  | cons a xs ih =>
    rw [word] at h
    intro b hb
    rcases List.mem_cons.mp hb with rfl | m
    · exact h.step.1.2
    · exact ih h.step.2 b m
theorem Avoids.restore {P : Fin (k+2)} {c : Board n (k+2)}
    {xs : List (Move n (k+2))} (h : Avoids P (word c xs)) :
    ((word c xs).map (renameEdge (omitPeg P))).map (renameEdge (liftPeg P)) = word c xs := by
  induction xs generalizing c with
  | nil => rfl
  | cons a xs ih =>
    rw [word] at h ⊢
    simp only [List.map_cons,rename_edge, lift_omit P _ h.step.1.1,
      lift_omit P _ h.step.1.2,ih h.step.2]
theorem shrink {P : Fin (k+2)} (c : Board n (k+2)) (xs : List (Move n (k+2)))
    (leg : LegalPath c xs) (away : Avoids P (word c xs)) (init : ∀ i, c i ≠ P) :
    ∃ ys, LegalPath (omitPeg P ∘ c) ys ∧ run (omitPeg P ∘ c) ys = omitPeg P ∘ run c xs ∧
      (word (omitPeg P ∘ c) ys).map (renameEdge (liftPeg P)) = word c xs ∧
      ∀ i, Visits xs i → Visits ys i := by
  obtain ⟨ys,ly,last,letters,v⟩ := relabel (omitPeg P) (· ≠ P) (fun _ _ => omit_inj)
    c xs leg init away.dests
  exact ⟨ys,ly,last,by rw [letters,away.restore],v⟩
theorem Plays.shrink {P : Fin (k+2)} {W : Word (k+2)} (play : Plays n W) (off : Avoids P W) :
    ∃ V : Word (k+1), Plays n V ∧ V.map (renameEdge (liftPeg P)) = W := by
  obtain ⟨c,xs,hx,all,rfl⟩ := play
  obtain ⟨ys,ly,_,letters,v⟩ := Replay.shrink c xs hx off (fun i => off.start (all i))
  exact ⟨_,⟨_,ys,ly,fun i => v i (all i),rfl⟩,letters⟩
theorem Support.freeOff {K B : Nat} (s : Support (k+1) μ K) (hp : 2 ≤ k+1)
    (q : PairPrice (k+1) μ B) {P : Fin (k+2)} {W : Word (k+2)}
    (play : Plays n W) (off : Avoids P W) :
    Score μ W (2*μ*n) (K+B+1) := by
  obtain ⟨V,hv,rfl⟩ := play.shrink off
  have price : Score μ V (2*μ*n) (K+B+1) := s.free hp q hv
  exact price.map _ (fun _ _ => lift_inj P)
@[simp] theorem high_zero (c : Board n p) (xs : List (Move n p)) : high 0 c xs = word c xs := by
  induction xs generalizing c with
  | nil => rfl
  | cons a xs ih => simp [high,word,ih]
def AtPeg (c : Board n p) (xs : List (Move n p)) (i : Fin n) (P : Fin p) : Prop :=
  ∃ us vs, xs = us ++ vs ∧ run c us i = P
noncomputable def work (S : Fin n → Prop) (xs : List (Move n p)) : Nat := by
  classical
  exact xs.countP (fun a => decide (S a.1))
theorem atPeg_cons {c : Board n p} {xs : List (Move n p)} {i : Fin n} {a : Move n p} {A : Fin p} :
    AtPeg c (a::xs) i A ↔ c i = A ∨ AtPeg (place c a.1 a.2) xs i A := by
  constructor
  · rintro ⟨us,vs,eq,e⟩
    cases us with
    | nil => exact .inl e
    | cons b us =>
      have h := List.cons.inj eq
      refine .inr ⟨us,vs,h.2,?_⟩
      rw [h.1]; exact e
  · rintro (e | ⟨us,vs,eq,e⟩)
    · exact ⟨[],_,rfl,e⟩
    · exact ⟨a::us,vs,by simp [eq],e⟩
theorem select_full (f : Fin k → Fin n) (ord : ∀ i j, i < j → f i < f j)
    (c : Board n p) (xs : List (Move n p)) (leg : LegalPath c xs) :
    ∃ ys, LegalPath (c ∘ f) ys ∧ run (c ∘ f) ys = run c xs ∘ f ∧
      (word (c ∘ f) ys).Sublist (word c xs) ∧
      (∀ i, Visits xs (f i) → Visits ys i) ∧
      ((∀ i, Visits xs i → ∃ j, f j = i) → ys.length = xs.length) ∧
      (∀ i A, AtPeg c xs (f i) A ↔ AtPeg (c ∘ f) ys i A) ∧
      (∀ S, (∀ i, S i ↔ ∃ j, f j = i) → ys.length = work S xs) ∧
      ∀ r s, (∀ i : Fin k, s ≤ i.val → r ≤ (f i).val) →
        (high s (c ∘ f) ys).Sublist (high r c xs) := by
  classical
  induction xs generalizing c with
  | nil => exact ⟨[],trivial,rfl,.refl _,fun _ h => by simp [Visits] at h,fun _ => rfl,
      by simp [AtPeg,run],fun _ _ => rfl,fun _ _ _ => .refl _⟩
  | cons a xs ih =>
    obtain ⟨ys,legal,last,sub,visit,len,obs,pay,hiSub⟩ := ih _ leg.2
    by_cases hit : ∃ i, f i = a.1
    · obtain ⟨i,hi⟩ := hit
      have same : ∀ j, f j = a.1 ↔ j = i := by
        intro j
        have a := ord i j
        have b := ord j i
        rw [← hi]
        exact ⟨fun _ => by omega,congrArg f⟩
      have update : place c a.1 a.2 ∘ f = place (c ∘ f) i a.2 := by
        funext j; simp [place,same]
      rw [update] at legal last sub obs hiSub
      have step : Legal (c ∘ f) (i,a.2) := by
        simp only [Legal,Function.comp_apply,hi]
        exact ⟨leg.1.1,fun j hj => leg.1.2 _ (by simpa only [hi] using ord j i hj)⟩
      refine ⟨(i,a.2)::ys,⟨step,legal⟩,last,?_,?_,?_,?_,?_,?_⟩
      · simp only [word,Function.comp_apply,hi]
        exact .cons₂ _ sub
      · intro j h
        rw [visits_cons] at h ⊢
        exact h.imp (fun e => ((same j).mp e.symm).symm) (visit j)
      · intro cover
        rw [List.length_cons,List.length_cons,len (fun j h => cover j ((visits_cons ..).mpr (.inr h)))]
      · intro j A
        rw [atPeg_cons,atPeg_cons,obs]
        rfl
      · intro S sel
        have mem := (sel _).mpr ⟨i,hi⟩
        rw [List.length_cons,pay S sel]
        simp [work,List.countP_cons,mem]
      · intro r s bound
        have tail := hiSub r s bound
        simp only [high,Function.comp_apply,hi]
        by_cases lo : i.val < s
        · rw [if_pos lo]
          split
          · exact tail
          · exact .cons _ tail
        · have hr : ¬a.1.val < r := by have := bound i (by omega); omega
          rw [if_neg lo,if_neg hr]
          exact .cons₂ _ tail
    · have update : place c a.1 a.2 ∘ f = c ∘ f := by
        funext j; simp [place,show f j ≠ a.1 from fun h => hit ⟨j,h⟩]
      rw [update] at legal last sub obs hiSub
      refine ⟨ys,legal,last,?_,?_,fun cov => False.elim (hit (cov _ ((visits_cons ..).mpr (.inl rfl)))),?_,?_,?_⟩
      · rw [word]; exact .cons _ sub
      · intro i h
        exact visit i (((visits_cons ..).mp h).resolve_left (fun e => hit ⟨i,e.symm⟩))
      · intro i A
        rw [atPeg_cons,obs]
        exact or_iff_right_of_imp (fun e => ⟨[],ys,rfl,e⟩)
      · intro S sel
        have miss := mt (sel _).mp hit
        rw [pay S sel]
        simp [work,List.countP_cons,miss]
      · intro r s bound
        simp only [high]
        split
        · exact hiSub r s bound
        · exact .cons _ (hiSub r s bound)
theorem select (f : Fin k → Fin n) (ord : ∀ i j, i < j → f i < f j)
    (c : Board n p) (xs : List (Move n p)) (leg : LegalPath c xs) :
    ∃ ys, LegalPath (c ∘ f) ys ∧ run (c ∘ f) ys = run c xs ∘ f ∧
      (word (c ∘ f) ys).Sublist (word c xs) ∧
      (∀ i, Visits xs (f i) → Visits ys i) ∧
      ((∀ i, Visits xs i → ∃ j, f j = i) → ys.length = xs.length) ∧
      ∀ r s, (∀ i : Fin k, s ≤ i.val → r ≤ (f i).val) →
        (high s (c ∘ f) ys).Sublist (high r c xs) := by
  obtain ⟨ys,ly,last,sub,hit,len,_,_,hi⟩ := select_full f ord c xs leg
  exact ⟨ys,ly,last,sub,hit,len,hi⟩
theorem rank_mem (i : Fin n) : i ∈ List.finRange n :=
  List.mem_iff_get.mpr ⟨⟨i.val,by simp⟩,by simp⟩
theorem rank_order (n : Nat) : (List.finRange n).Pairwise (· < ·) := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt; simpa [Fin.lt_def] using lt
noncomputable def ranks (A : Fin n → Prop) : List (Fin n) := by
  classical
  exact (List.finRange n).filter (fun i => decide (A i))
@[simp] theorem mem_ranks {A : Fin n → Prop} {i : Fin n} : i ∈ ranks A ↔ A i := by
  classical
  simp [ranks,rank_mem]
theorem ranks_sorted (A : Fin n → Prop) : (ranks A).Pairwise (· < ·) :=
  List.Pairwise.filter _ (rank_order n)
theorem selectRanks (A : Fin n → Prop) (c : Board n p) (xs : List (Move n p))
    (leg : LegalPath c xs) (vis : ∀ i, A i → Visits xs i) :
    ∃ ys, LegalPath (c ∘ (ranks A).get) ys ∧
      run (c ∘ (ranks A).get) ys = run c xs ∘ (ranks A).get ∧
      (word (c ∘ (ranks A).get) ys).Sublist (word c xs) ∧
      (∀ i, Visits ys i) ∧ ((∀ i, Visits xs i → A i) → ys.length = xs.length) := by
  obtain ⟨ys,ly,last,sub,h,len,_⟩ := select _ (order_get _ (ranks_sorted A)) c xs leg
  refine ⟨ys,ly,last,sub,fun i => h i (vis _ (mem_ranks.mp (List.get_mem ..))),?_⟩
  exact fun a => len (fun i vi => List.mem_iff_get.mp (mem_ranks.mpr (a i vi)))
noncomputable def count (A : Fin n → Prop) := (ranks A).length
theorem active (c : Board n p) (xs : List (Move n p)) (leg : LegalPath c xs) :
    Plays (count (Visits xs)) (word c xs) := by
  obtain ⟨ys,ly,_,sub,all,len⟩ := selectRanks (Visits xs) c xs leg (fun _ => id)
  exact ⟨_,ys,ly,all,sub.eq_of_length (by simp [len (fun _ => id)])⟩
theorem count_union {A B : Fin n → Prop} (cover : ∀ i, A i ∨ B i) :
    count A + count B = n + count (fun i => A i ∧ B i) := by
  classical
  have aux (ds : List (Fin n)) :
      (ds.filter (fun i => decide (A i))).length + (ds.filter (fun i => decide (B i))).length =
      ds.length + (ds.filter (fun i => decide (A i ∧ B i))).length := by
    induction ds with
    | nil => rfl
    | cons i ds ih =>
      have := cover i
      by_cases a : A i <;> by_cases b : B i <;>
        simp [List.filter,a,b] at ih this ⊢ <;> omega
  simpa [count,ranks] using aux (List.finRange n)
theorem count_compl (A : Fin n → Prop) :
    count A + count (fun i => ¬A i) = n := by
  have eq := count_union (A := A) (B := fun i => ¬A i) (fun i => Classical.em (A i))
  have zero : ranks (fun i => A i ∧ ¬A i) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    simp
  simpa only [count,zero,List.length_nil,Nat.add_zero] using eq
end Hanoi.Replay

namespace Hanoi.Grosu
open Essential FrameLevels IntervalBound
variable {n p a b G : Nat}
theorem ranks_sorted (n : Nat) : (List.finRange n).Pairwise (· < ·) := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt
  simpa using lt
theorem distinct_count {α : Type} [DecidableEq α] (ds xs : List α)
    (nodup : ds.Nodup) (sub : ∀ d ∈ ds, d ∈ xs) : ds.length ≤ xs.length := by
  induction xs generalizing ds with
  | nil =>
    cases ds with
    | nil => exact Nat.zero_le _
    | cons d ds => have := sub d List.mem_cons_self; contradiction
  | cons x xs ih =>
    have shorter := ih (ds.erase x) (nodup.erase _) (by
      intro d hd
      obtain ⟨ne,mem⟩ := nodup.mem_erase_iff.mp hd
      exact (List.mem_cons.mp (sub d mem)).resolve_left ne)
    by_cases mem : x ∈ ds
    · rw [List.length_erase_of_mem mem] at shorter
      simp only [List.length_cons]; omega
    · simpa [List.erase_of_not_mem mem] using Nat.le_step shorter
theorem disk_count (n p : Nat) : EssentialLowerBound n p n := by
  intro c ms legal all
  have h := distinct_count (List.finRange n) (ms.map Prod.fst)
    ((ranks_sorted n).imp (fun h => Fin.ne_of_lt h)) (fun d _ => List.mem_map.mpr (all d))
  simpa using h
theorem weaken {n p A B : Nat} (h : EssentialLowerBound n p A) (le : B ≤ A) :
    EssentialLowerBound n p B :=
  fun c ms legal all => Nat.le_trans le (h c ms legal all)
theorem stationary_of_zero (d : Fin n) (c : Board n p) (ms : List (Move n p))
    (zero : movesOf [d] ms=0) : run c ms d=c d := by
  apply run_stationary
  simpa [movesOf,List.countP_eq_zero] using zero
theorem single_at_cut (d : Fin n) (c : Board n p) (xs ys : List (Move n p))
    (one : movesOf [d] (xs++ys)=1) : run c xs d=c d ∨ run c xs d=run c (xs++ys) d := by
  by_cases zero : movesOf [d] xs=0
  · exact Or.inl (stationary_of_zero _ _ _ zero)
  · have split : movesOf [d] xs+movesOf [d] ys=1 := by simpa [movesOf] using one
    rw [run_append]
    exact Or.inr (stationary_of_zero _ _ _ (by omega)).symm
theorem one_move (d : Fin n) (c : Board n p) (ms : List (Move n p))
    (vis : Visits ms d) (one : movesOf [d] ms=1) :
    ∃ xs dst ys, ms=xs++(d,dst)::ys ∧ run c xs d=c d ∧ run c ms d=dst := by
  obtain ⟨xs,dst,ys,rfl,idle⟩ := first_disk_move d ms vis
  have tail : movesOf [d] ys=0 := by
    have count : movesOf [d] xs+(movesOf [d] ys+1)=1 := by
      simpa [movesOf,List.countP_append,List.countP_cons] using one
    omega
  refine ⟨xs,dst,ys,rfl,run_stationary _ _ _ idle,?_⟩
  rw [run_append,run,stationary_of_zero _ _ _ tail]; simp [place]
def edge (a b : Fin p) : Nat × Nat :=
  if a.val < b.val then (a.val,b.val) else (b.val,a.val)
def pegPairs : Nat → List (Nat × Nat)
  | 0 => []
  | k+1 => pegPairs k ++ (List.range k).map (fun a => (a,k))
theorem pairs_length (k : Nat) : (pegPairs (k+1)).length=tri k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pegPairs,List.length_append,List.length_map,List.length_range,ih,tri_succ]; omega
theorem pair_mem {a b : Nat} (lt : a < b) (p : Nat) (room : b < p) : (a,b) ∈ pegPairs p := by
  induction p with
  | zero => omega
  | succ p ih =>
    rw [pegPairs]
    by_cases last : b=p
    · subst b; exact List.mem_append_right _ (List.mem_map.mpr ⟨a,List.mem_range.mpr lt,rfl⟩)
    · exact List.mem_append_left _ (ih (by omega))
theorem single_changes (c : Board n p) (ms : List (Move n p)) (legal : LegalPath c ms)
    (d : Fin n) (vis : Visits ms d) (one : movesOf [d] ms=1) : c d ≠ run c ms d := by
  obtain ⟨xs,dst,ys,eq,src,last⟩ := one_move d c ms vis one
  have h := ((legalPath_append c xs ((d,dst)::ys)).mp (eq ▸ legal)).2.1.1
  simpa only [src,last] using h
theorem singles_distinct (c : Board n p) (ms : List (Move n p)) (legal : LegalPath c ms)
    (i j : Fin n) (vis : Visits ms j) (lt : i < j) (si : movesOf [i] ms=1) (sj : movesOf [j] ms=1) :
    edge (c i) (run c ms i) ≠ edge (c j) (run c ms j) := by
  obtain ⟨xs,dst,ys,eq,src,last⟩ := one_move j c ms vis sj
  have move := ((legalPath_append c xs ((j,dst)::ys)).mp (eq ▸ legal)).2.1
  have atCut := single_at_cut i c xs ((j,dst)::ys) (eq ▸ si)
  rw [←eq] at atCut
  have clear := move.2 i lt
  rw [src,←last] at clear
  have pairs (a b u v : Fin p) (eq : edge a b=edge u v) : (a=u ∨ a=v) ∧ (b=u ∨ b=v) := by
    by_cases h : a.val < b.val <;> by_cases t : u.val < v.val <;> simp_all [edge,Fin.ext_iff]
  intro same
  obtain ⟨start,finish⟩ := pairs _ _ _ _ same
  rcases atCut with h | h <;> rw [h] at clear
  · exact start.elim clear.1 clear.2
  · exact finish.elim clear.1 clear.2
theorem twice_minus_singles (ms : List (Move n p)) (ds : List (Fin n)) (nd : ds.Nodup)
    (all : ∀ d ∈ ds, Visits ms d) :
    2*ds.length ≤ movesOf ds ms+(ds.filter (fun d => decide (movesOf [d] ms=1))).length := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    have tail := ih (List.nodup_cons.mp nd).2 (fun u hu => all u (List.mem_cons_of_mem _ hu))
    obtain ⟨m,hm,e⟩ := all d List.mem_cons_self
    have paid : 0 < movesOf [d] ms := List.countP_pos_iff.mpr ⟨m,hm,by simp [e]⟩
    rw [movesOf_cons ms d ds nd]
    by_cases h : movesOf [d] ms=1
    · rw [List.filter_cons_of_pos (by simpa using h)]
      simp only [List.length_cons]; omega
    · rw [List.filter_cons_of_neg (by simpa using h)]
      simp only [List.length_cons]; omega
theorem singles_count (n p : Nat) (c : Board n (p+1)) (ms : List (Move n (p+1)))
    (legal : LegalPath c ms) (all : ∀ i, Visits ms i) :
    ((List.finRange n).filter (fun d => decide (movesOf [d] ms=1))).length ≤ tri p := by
  let allDisks := List.finRange n
  let one := fun d => decide (movesOf [d] ms=1)
  let singles := allDisks.filter one
  let label := fun d => edge (c d) (run c ms d)
  have unique : (singles.map label).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ ((ranks_sorted n).filter one)
    intro i j hi hj lt
    exact singles_distinct c ms legal i j (all j) lt (of_decide_eq_true (List.mem_filter.mp hi).2)
      (of_decide_eq_true (List.mem_filter.mp hj).2)
  have count := distinct_count (singles.map label) (pegPairs (p+1)) unique (by
    intro pair hp
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hp
    have ne := single_changes c ms legal d (all d) (of_decide_eq_true (List.mem_filter.mp hd).2)
    unfold label edge
    split
    · rename_i lt; exact pair_mem lt _ (run c ms d).isLt
    · rename_i ge
      exact pair_mem (by simp [Fin.ext_iff] at ne; omega) _ (c d).isLt)
  simp only [List.length_map,pairs_length] at count
  exact count
theorem twice_minus_pairs (n p : Nat) : EssentialLowerBound n (p+1) (2*n-tri p) := by
  intro c ms legal all
  let allDisks := List.finRange n
  let one := fun d => decide (movesOf [d] ms=1)
  let singles := allDisks.filter one
  have count : singles.length ≤ tri p := singles_count n p c ms legal all
  have bound := twice_minus_singles ms allDisks ((ranks_sorted n).imp Fin.ne_of_lt) (fun d _ => all d)
  have steps : movesOf allDisks ms ≤ ms.length := List.countP_le_length
  change 2*(List.finRange n).length ≤ movesOf allDisks ms+singles.length at bound
  rw [List.length_finRange] at bound; omega
end Hanoi.Grosu

namespace Hanoi.Replay
open Essential
variable {p n μ D : Nat} {w : Word p}
theorem pair_of_scores {X Y : Word p} {a b d e : Nat}
    (left : Score μ X a d) (right : Score μ Y b e)
    (enough : 2*μ*n + d + e ≤ a+b+D) :
    ∃ i j, ∃ U V : Word p, Plays i U ∧ U.Sublist X ∧
      Plays j V ∧ V.Sublist Y ∧
      2*μ*n + U.length + V.length ≤ X.length + Y.length + μ*(i+j) + D := by
  obtain ⟨i,U,pu,su,hu⟩ := left
  obtain ⟨j,V,pv,sv,hv⟩ := right
  exact ⟨i,j,U,V,pu,su,pv,sv,by rw [Nat.mul_add]; omega⟩
theorem Plays.size (h : Plays n w) : n ≤ w.length := by
  obtain ⟨c,xs,hx,all,rfl⟩ := h
  rw [length_word]
  exact Grosu.disk_count n p c xs hx all
theorem two_size {W : Word 2} (h : Plays n W) : n ≤ 1 := by
  obtain ⟨c,xs,hx,all,rfl⟩ := h
  by_cases hn : n ≤ 1
  · exact hn
  let d : Fin n := ⟨1,by omega⟩
  have no (b : Board n 2) (ys : List (Move n 2)) (leg : LegalPath b ys) : ¬Visits ys d := by
    induction ys generalizing b with
    | nil => simp [Visits]
    | cons a ys ih =>
      rw [visits_cons]
      intro v
      have eq := v.resolve_right (ih _ leg.2)
      let s : Fin n := ⟨0,by omega⟩
      have clear := leg.1.2 s (by rw [eq]; exact show s < d from Nat.zero_lt_succ _)
      have diff := leg.1.1
      omega
  exact False.elim (no c xs hx (all d))
theorem three_off_size {P : Fin 3} {W : Word 3} (h : Plays n W)
    (away : Avoids P W) : n ≤ 1 := by
  obtain ⟨_,v,_⟩ := h.shrink away
  exact two_size v
theorem pairThree (μ : Nat) : PairPrice 3 μ (2*μ) := by
  intro m c xs ys P Q _ lx ly ax ay seen
  have a := active c xs lx
  have b := active c ys ly
  have low := count_union seen
  have x := three_off_size a ax
  have y := three_off_size b ay
  have eq := Nat.mul_le_mul_left μ (show m ≤ count (Visits xs)+count (Visits ys) by omega)
  have small := Nat.mul_le_mul_left μ (show m ≤ 2 by omega)
  rw [Nat.mul_add] at eq
  rw [Nat.mul_comm μ 2] at small
  have result := pair_of_scores (n := m) (D := 2*μ)
    (a.keep (μ := μ) (D := 0) (Nat.le_refl _)) (b.keep (μ := μ) (D := 0) (Nat.le_refl _))
    (by rw [Nat.mul_assoc]; omega)
  simpa only [length_word] using result
def threeDeficit : Nat → Nat
  | 0 => 3
  | t+1 => 2*threeDeficit t + 2*2^(t+1) + 1
theorem threeLine (t : Nat) : Support 3 (2^(t+1)) (threeDeficit t) := by
  induction t with
  | zero =>
    intro n c xs leg all
    have h := Grosu.twice_minus_pairs n 2 c xs leg all
    change 2*n - 3 ≤ xs.length at h
    change 2*n ≤ xs.length + 3
    omega
  | succ t ih =>
    rw [Nat.pow_succ,Nat.mul_comm,threeDeficit]
    exact ih.double (by decide) (pairThree _)
theorem three_exact (t : Nat) : threeDeficit t + 1 = 2^(t+1)*(t+2) := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [threeDeficit,Nat.pow_succ 2 (t+1), Nat.mul_comm (2^(t+1)) 2, Nat.mul_assoc,
      show t.succ+2=t+2+1 from rfl,Nat.mul_add,Nat.mul_one]
    omega
theorem three_price_constant (t : Nat) :
    threeDeficit t + 2*2^(t+1) + 1 = 2^(t+1)*(t+4) := by
  have h := three_exact t
  rw [show t+4=t+2+2 from rfl,Nat.mul_add,Nat.mul_comm _ 2]
  omega
theorem freeThreeOff (t : Nat) {P : Fin 4} {W : Word 4} (h : Plays n W)
    (away : Avoids P W) : Score (2^(t+1)) W (2*2^(t+1)*n) (2^(t+1)*(t+4)) := by
  rw [← three_price_constant]
  exact Support.freeOff (threeLine t) (by decide) (pairThree _) h away
theorem suffix_trim {α : Type} {as bs cs : List α} (sub : as <:+ bs ++ cs)
    (bound : as.length ≤ cs.length) : as <:+ cs := by
  induction bs with
  | nil => simpa using sub
  | cons b bs ih =>
    obtain ⟨ds,h⟩ := sub
    cases ds with
    | nil =>
      have e := congrArg List.length h
      simp at e; omega
    | cons d ds =>
      exact ih ⟨ds,(List.cons.inj h).2⟩
end Hanoi.Replay

namespace Hanoi.Replay
open Essential FrameLevels
variable {n p k : Nat} {W : Word p}
def Tower (n : Nat) (A : Fin p) (w : Word p) : Prop :=
  ∃ xs : List (Move n p), LegalPath (fun _ => A) xs ∧ (∀ i, Visits xs i) ∧
    (word (fun _ => A) xs).Sublist w
theorem Tower.inc {A : Fin p} {U : Word p} (h : Tower n A U) (sub : U.Sublist W) :
    Tower n A W := by
  obtain ⟨xs,hx,all,w⟩ := h
  exact ⟨xs,hx,all,w.trans sub⟩
theorem Tower.shrink {w : Word (k+2)} {P A : Fin (k+2)} (h : Tower n A w)
    (off : Avoids P w) :
    ∃ V, Tower n (omitPeg P A) V ∧ (V.map (renameEdge (liftPeg P))).Sublist w := by
  obtain ⟨xs,hx,all,sub⟩ := h
  have a := off.sub sub
  obtain ⟨ys,hy,_,eq,vis⟩ := Replay.shrink _ xs hx a (fun i => a.start (all i))
  exact ⟨_,⟨ys,hy,fun i => vis i (all i),.refl _⟩,by simpa only [Function.comp_def,← eq] using sub⟩
theorem changeBase (c d : Board n p) (j : Fin n) (last : ∀ i, i ≠ j → i < j)
    (same : ∀ i, i ≠ j → c i = d i) (xs : List (Move n p)) (leg : LegalPath c xs)
    (fixed : ¬Visits xs j) :
    LegalPath d xs ∧ word d xs = word c xs ∧ ∀ i, i ≠ j → run c xs i = run d xs i := by
  induction xs generalizing c d with
  | nil => exact ⟨trivial,rfl,same⟩
  | cons a xs ih =>
    have ne : a.1 ≠ j := fun eq => fixed ⟨_,List.mem_cons_self,eq⟩
    have step : Legal d a := by
      have h := same a.1 ne
      refine ⟨by rw [← h]; exact leg.1.1,?_⟩
      intro i hi
      have lt := last _ ne
      rw [← h,← same i (by omega)]
      exact leg.1.2 i hi
    have next : ∀ i, i ≠ j → place c a.1 a.2 i = place d a.1 a.2 i :=
      fun i h => by simp [place,same i h]
    obtain ⟨ly,eq,after⟩ := ih _ _ next leg.2 (fun v => fixed ((visits_cons ..).mpr (.inr v)))
    exact ⟨⟨step,ly⟩,by simp [word,eq,same a.1 ne],after⟩
theorem towerArrival (c : Board n p) (j : Fin n) (A : Fin p)
    (others : ∀ i, i ≠ j → i < j ∧ c i = A)
    (xs : List (Move n p)) (leg : LegalPath c (xs ++ [(j,A)]))
    (idle : ∀ m ∈ xs, m.1 ≠ j) : Tower n A (word c (xs ++ [(j,A)])) := by
  let d : Board n p := fun _ => A
  obtain ⟨before,after⟩ := (legalPath_append ..).mp leg
  have old := run_stationary c j xs idle
  have new := run_stationary d j xs idle
  change run d xs j = A at new
  obtain ⟨ld,eq,last⟩ := changeBase c d j (fun i ne => (others i ne).1)
    (fun i ne => (others i ne).2) xs before (fun ⟨m,hm,e⟩ => idle m hm e)
  have step : Legal (run d xs) (j,c j) := by
    simp only [Legal,new,← old]
    exact ⟨after.1.1.symm,fun i lt => by
      rw [← last i (by omega)]; exact (after.1.2 i lt).symm⟩
  refine ⟨xs ++ [(j,c j)],(legalPath_append ..).mpr ⟨ld,step,trivial⟩,?_,?_⟩
  · intro i
    rw [visits_append]
    by_cases e : i = j
    · subst i; exact .inr ⟨_,List.mem_cons_self,rfl⟩
    · left
      apply Classical.byContradiction
      intro nv
      have fix := run_stationary c i xs (fun m hm e => nv ⟨m,hm,e⟩)
      exact (after.1.2 i (others i e).1).2 (fix.trans (others i e).2)
  · change (word d _).Sublist _
    simp only [word_append,word,new,old,eq,edge_symm A (c j)]
    exact .refl _
theorem toTower (c : Board n p) (xs : List (Move n p)) (leg : LegalPath c xs)
    (all : ∀ i, Visits xs i) (A : Fin p)
    (special : ∀ j, c j ≠ A → (∀ i, i ≠ j → i < j ∧ c i = A) ∧
      ∀ us B vs, xs = us ++ (j,B)::vs → (∀ m ∈ us, m.1 ≠ j) → B = A) :
    Tower n A (word c xs) := by
  by_cases tower : ∀ i, c i = A
  · have eq : c = fun _ => A := funext tower
    subst c; exact ⟨xs,leg,all,.refl _⟩
  obtain ⟨j,ne⟩ := Classical.not_forall.mp tower
  obtain ⟨us,B,vs,eq,idle⟩ := first_disk_move j xs (all j)
  have e := (special j ne).2 us B vs eq idle
  subst B
  have join : xs = (us ++ [(j,A)]) ++ vs := by simp [eq]
  rw [join] at leg ⊢
  rw [word_append]
  exact (towerArrival c j A (special j ne).1 us ((legalPath_append ..).mp leg).1 idle).inc
    (List.sublist_append_left ..)
theorem active_after (c : Board n p) (xs : List (Move n p)) (leg : LegalPath c xs)
    {i j : Fin n} (lt : i < j) (vj : Visits xs j) (together : run c xs i = run c xs j) :
    Visits xs i := by
  apply Classical.byContradiction
  intro nv
  have fix : ∀ m ∈ xs, m.1 ≠ i := fun m hm e => nv ⟨m,hm,e⟩
  have apart : c j ≠ c i := fun e => (barrier i j lt c xs leg nv).1 e vj
  exact blocked_larger_stays_off c lt xs leg fix apart
    (together.symm.trans (run_stationary c i xs fix))
theorem towerThreeSave (A : Fin 3) (xs : List (Move (k+2) 3))
    (leg : LegalPath (fun _ => A) xs) (all : ∀ i, Visits xs i) :
    ∃ V, Plays (k+2) V ∧ V.Sublist (word (fun _ => A) xs) ∧
      V.length + 2^k ≤ xs.length + 1 := by
  let c : Board (k+2) 3 := fun _ => A
  let b := Fin.last (k+1)
  let d : Fin (k+2) := ⟨k,by omega⟩
  have lt : d < b := by simp [d,b,Fin.lt_def]
  obtain ⟨us,B,vs,eq,idle⟩ := first_disk_move b xs (all b)
  subst xs
  have ⟨lu,lv⟩ := (legalPath_append ..).mp leg
  have vb : Visits us d := by
    apply Classical.byContradiction
    intro nv
    have ed := run_stationary c d us (fun m hm e => nv ⟨m,hm,e⟩)
    exact (lv.1.2 d lt).1 (ed.trans (run_stationary c b us idle).symm)
  obtain ⟨as,D,bs,eu,idled⟩ := first_disk_move d us vb
  subst us
  let rest := (d,D)::bs
  have pre : LegalPath c as := ((legalPath_append ..).mp lu).1
  have lr : LegalPath (run c as) rest := ((legalPath_append ..).mp lu).2
  have whole : LegalPath (run c as) (rest ++ (b,B)::vs) :=
    (legalPath_append ..).mpr ⟨lr,by rw [← run_append]; exact lv⟩
  have cover (i : Fin (k+2)) : Visits (rest ++ (b,B)::vs) i := by
    rw [visits_append]
    have vd : Visits rest d := ⟨_,List.mem_cons_self,rfl⟩
    by_cases ib : i = b
    · exact .inr ⟨_,List.mem_cons_self,ib.symm⟩
    by_cases id : i = d
    · exact .inl (id.symm ▸ vd)
    have bval : b.val = k+1 := rfl
    have dval : d.val = k := rfl
    apply Or.inl
    apply active_after _ _ lr (show i < d by omega) vd
    rw [← run_append]
    have hd := lv.1.2 d lt
    have hi := lv.1.2 i (show i < b by omega)
    have ne := lv.1.1
    change run c (as ++ (d,D)::bs) i = run c (as ++ (d,D)::bs) d
    dsimp only [c] at *
    omega
  have saved : 2^k ≤ as.length+1 := by
    let f : Fin (k+1) → Fin (k+2) := fun i => i.castAdd 1
    have cut : LegalPath c ([] ++ (as ++ [(d,D)])) :=
      ((legalPath_append c (as ++ [(d,D)]) bs).mp (by simpa using lu)).1
    have vis : Visits ([] ++ (as ++ [(d,D)])) (f (Fin.last k)) :=
      ⟨(d,D),by simp,rfl⟩
    have cost := tower_at_visit f (fun _ _ lt => lt) c [] _ cut vis A
      (Reach.refl _) (three_tower (k+1))
    have := Nat.two_pow_pos k
    simp only [List.length_append,List.length_cons,List.length_nil,Nat.pow_succ] at cost
    omega
  refine ⟨_,⟨_,_,whole,cover,rfl⟩,?_,?_⟩
  · rw [List.append_assoc,word_append _ as]
    exact List.sublist_append_right ..
  · simp only [length_word,rest,List.length_append,List.length_cons]
    omega
theorem towerThree (t : Nat) {A : Fin 3} {w : Word 3} (h : Tower n A w) :
    Score (2^(t+1)) w (2*2^(t+1)*n) (2^(t+1)*(t+2)+1) := by
  obtain ⟨xs,leg,all,inc⟩ := h
  apply Score.mono _ inc
  match n with
  | 0 => exact Score.empty (by simp)
  | 1 =>
    have x := Nat.mul_le_mul_left (2^(t+1)) (show 2 ≤ t+2 by omega)
    rw [Nat.mul_comm _ 2] at x
    exact Score.empty (by rw [Nat.mul_one]; omega)
  | k+2 =>
    obtain ⟨V,play,sub,len⟩ := towerThreeSave A xs leg all
    refine ⟨_,V,play,sub,?_⟩
    have line := three_support (t+1) k
    have ha := Nat.two_pow_pos (t+1)
    have hb := Nat.two_pow_pos k
    rw [length_word,Nat.mul_assoc]
    simp only [Nat.mul_add,Nat.mul_one] at line ⊢
    omega
theorem towerThreeOff (t : Nat) {P A : Fin 4} {w : Word 4} (h : Tower n A w)
    (off : Avoids P w) : Score (2^(t+1)) w (2*2^(t+1)*n) (2^(t+1)*(t+2)+1) := by
  obtain ⟨V,hv,sub⟩ := h.shrink off
  exact ((towerThree t hv).map _ (fun _ _ => lift_inj P)).mono sub
end Hanoi.Replay

namespace Hanoi.Replay
open Essential FrameLevels IntervalBound
variable {n p r : Nat} {A B : Fin p}
def OneEdge (A B : Fin p) (w : Word p) := ∀ e ∈ w, e = edge A B
theorem OneEdge.sub {U V : Word p} (h : OneEdge A B V) (inc : U.Sublist V) :
    OneEdge A B U := fun e he => h e (inc.subset he)
theorem edge_cases {a b : Fin p} (eq : edge a b = edge A B) :
    a = A ∧ b = B ∨ a = B ∧ b = A := by
  unfold edge at eq
  split at eq <;> split at eq <;> simp only [Prod.mk.injEq] at eq <;> omega
theorem OneEdge.tail {c : Board n p} {xs : List (Move n p)} {a : Move n p}
    (h : OneEdge A B (high r c (a::xs))) :
    OneEdge A B (high r (place c a.1 a.2) xs) := by
  simp only [high] at h
  split at h
  · exact h
  · exact fun e he => h e (List.mem_cons_of_mem _ he)
theorem OneEdge.head {c : Board n p} {xs : List (Move n p)} {a : Move n p}
    (h : OneEdge A B (high r c (a::xs))) (ge : r ≤ a.1.val) : edge (c a.1) a.2 = edge A B := by
  simp only [high,if_neg (Nat.not_lt_of_le ge)] at h
  exact h _ List.mem_cons_self
theorem OneEdge.starts {c : Board n p} {xs : List (Move n p)}
    (h : OneEdge A B (high r c xs)) {i : Fin n} (ge : r ≤ i.val) (v : Visits xs i) :
    c i = A ∨ c i = B := by
  induction xs generalizing c with
  | nil => simp [Visits] at v
  | cons a xs ih =>
    by_cases hi : a.1 = i
    · subst i; have := edge_cases (h.head ge); omega
    · have z := ih h.tail (((visits_cons ..).mp v).resolve_left hi)
      simpa [place,Ne.symm hi] using z
theorem OneEdge.blocks {c : Board n p} {xs : List (Move n p)}
    (h : OneEdge A B (high r c xs)) (leg : LegalPath c xs) {i j : Fin n}
    (ge : r ≤ i.val) (lt : i < j) (hi : c i = A ∨ c i = B) : ¬Visits xs j := by
  induction xs generalizing c with
  | nil => simp [Visits]
  | cons a xs ih =>
    intro v
    rcases (visits_cons ..).mp v with eq | seen
    · subst j
      have e := edge_cases (h.head (by omega))
      have clear := leg.1.2 i lt
      rcases e with ⟨ea,eb⟩ | ⟨ea,eb⟩
      · exact hi.elim (fun u => clear.1 (u.trans ea.symm)) (fun u => clear.2 (u.trans eb.symm))
      · exact hi.elim (fun u => clear.2 (u.trans eb.symm)) (fun u => clear.1 (u.trans ea.symm))
    · apply ih h.tail leg.2 _ seen
      by_cases eq : i = a.1
      · subst i; simp [place]; have := edge_cases (h.head ge); omega
      · simpa [place,eq] using hi
theorem OneEdge.first (c : Board n p) (us : List (Move n p)) {i : Fin n} {D : Fin p}
    {vs : List (Move n p)} (h : OneEdge A B (high i.val c (us ++ (i,D)::vs)))
    (idle : ∀ a ∈ us, a.1 ≠ i) (ne : c i ≠ A) : D = A := by
  induction us generalizing c with
  | nil =>
    have eq := edge_cases (OneEdge.head (a := (i,D)) (xs := vs) h (Nat.le_refl _))
    simp only at eq; omega
  | cons a us ih =>
    rw [List.cons_append] at h
    exact ih _ h.tail (fun b hb => idle b (List.mem_cons_of_mem _ hb))
      (by simpa [place,Ne.symm (idle _ List.mem_cons_self)] using ne)
theorem towerGroup (S : Fin n → Prop) (c : Board n p) (xs : List (Move n p))
    (leg : LegalPath c xs) (vis : ∀ i, S i → Visits xs i) (A : Fin p)
    (single : ∀ i : Fin n, S i → c i ≠ A → ∃ B, OneEdge A B (high i.val c xs)) :
    Tower (count S) A (word c xs) := by
  let f := (ranks S).get
  have order : ∀ i j, i < j → f i < f j := order_get _ (ranks_sorted S)
  obtain ⟨ys,ly,_,sub,hit,_,inc⟩ := select f order c xs leg
  have inS (i) : S (f i) := (mem_ranks (A := S)).mp (List.get_mem _ i)
  have all i := hit i (vis _ (inS i))
  have one (i) (ne : (c ∘ f) i ≠ A) :
      ∃ B, OneEdge A B (high i.val (c ∘ f) ys) := by
    obtain ⟨B,h⟩ := single _ (inS i) ne
    refine ⟨B,h.sub (inc _ _ ?_)⟩
    intro j hj
    by_cases eq : i = j
    · subst j; exact Nat.le_refl _
    · exact Nat.le_of_lt (order i j (by omega))
  apply Tower.inc _ sub
  apply toTower _ _ ly all
  intro j ne
  obtain ⟨B,h⟩ := one j ne
  have cj := h.starts (Nat.le_refl _) (all j)
  refine ⟨?_,fun us D vs eq idle => OneEdge.first _ us (eq ▸ h) idle ne⟩
  intro i diff
  have lt : i < j := by
    apply Classical.byContradiction
    intro bad
    exact h.blocks ly (Nat.le_refl _) (by omega) cj (all i)
  refine ⟨lt,?_⟩
  apply Classical.byContradiction
  intro ni
  obtain ⟨_,h'⟩ := one i ni
  exact h'.blocks ly (Nat.le_refl _) lt (h'.starts (Nat.le_refl _) (all i)) (all j)
theorem proper (c : Board n p) (xs : List (Move n p)) (leg : LegalPath c xs) :
    ∀ e ∈ word c xs, e.1 < e.2 := by
  induction xs generalizing c with
  | nil => simp [word]
  | cons a xs ih =>
    rw [word]
    intro e he
    rcases List.mem_cons.mp he with rfl | v
    · have ne : c a.1 ≠ a.2 := leg.1.1
      unfold edge; split <;> simp only <;> omega
    · exact ih _ leg.2 _ v
theorem OneEdge.of_four {P Q I : Fin 4} {W : Word 4} (diff : P ≠ Q)
    (ip : I ≠ P) (iq : I ≠ Q) (off : Avoids Q W) (locked : Avoids I W)
    (valid : ∀ e ∈ W, e.1 < e.2) : ∃ T, OneEdge P T W := by
  by_cases empty : W = []
  · exact ⟨P,by simp [empty,OneEdge]⟩
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil W empty
  have u := off _ ha
  have v := locked _ ha
  have lt := valid _ ha
  have ex : ∃ T, T ≠ P ∧ T ≠ I ∧ T ≠ Q := by
    by_cases h : a.1 = P
    · exact ⟨a.2,by omega,v.2,u.2⟩
    · exact ⟨a.1,h,v.1,u.1⟩
  obtain ⟨T,tp,ti,tq⟩ := ex
  have cover (b : Fin 4) (bq : b ≠ Q) (bi : b ≠ I) : b = P ∨ b = T := by omega
  refine ⟨T,?_⟩
  rintro ⟨b,d⟩ h
  have hb := cover b (off _ h).1 (locked _ h).1
  have hd := cover d (off _ h).2 (locked _ h).2
  have bd : b < d := valid _ h
  unfold edge; split <;> congr 1 <;> omega
theorem earlier (U V : Fin n → Prop) :
    (∀ i, U i → ∃ j, V j ∧ j ≤ i) ∨ (∀ j, V j → ∃ i, U i ∧ i ≤ j) := by
  apply Classical.or_iff_not_imp_left.mpr
  intro no
  obtain ⟨i,h⟩ := Classical.not_forall.mp no
  have hi : U i := Classical.byContradiction (fun neg => h (fun a => False.elim (neg a)))
  intro j hj
  exact ⟨i,hi,Nat.le_of_not_gt (fun gt => h (fun _ => ⟨j,hj,Nat.le_of_lt gt⟩))⟩
theorem fourTowerArm (c : Board n 4) (xs ys : List (Move n 4))
    (P Q : Fin 4) (diff : P ≠ Q) (ly : LegalPath c ys)
    (ax : Avoids P (word c xs)) (ay : Avoids Q (word c ys))
    (sep : ∀ i, Visits xs i → ¬Visits ys i)
    (earlierX : ∀ i, Visits ys i ∧ c i ≠ P → ∃ j, (Visits xs j ∧ c j ≠ Q) ∧ j ≤ i) :
    Tower (count (Visits ys)) P (word c ys) := by
  apply towerGroup _ _ _ ly (fun _ => id)
  intro i vi ne
  obtain ⟨j,⟨vj,off⟩,le⟩ := earlierX i ⟨vi,ne⟩
  have h := high_sub i.val c ys
  exact OneEdge.of_four diff (ax.start vj) off (ay.sub h) (locked j le c ys ly (sep j vj))
    (fun e he => proper c ys ly e (h.subset he))
theorem pairFour (t : Nat) :
    PairPrice 4 (2^(t+1)) (2*2^(t+1)*(t+3)+1) := by
  intro m c xs ys P Q diff lx ly ax ay seen
  let μ := 2^(t+1)
  let D := 2*μ*(t+3)+1
  have a := freeThreeOff t (active c xs lx) ax
  have b := freeThreeOff t (active c ys ly) ay
  have eq := count_union seen
  have normal : μ*(t+2) + μ*(t+4) = 2*μ*(t+3) := by
    simp only [Nat.mul_add,Nat.mul_assoc]; omega
  by_cases sep : ∀ i, Visits xs i → ¬Visits ys i
  · have tot := Nat.mul_le_mul_left (2*μ)
      (show m ≤ count (Visits xs) + count (Visits ys) by omega)
    rw [Nat.mul_add] at tot
    rcases earlier (fun i => Visits ys i ∧ c i ≠ P) (fun i => Visits xs i ∧ c i ≠ Q)
      with l | r
    · have cost := towerThreeOff t (fourTowerArm c xs ys P Q diff ly ax ay sep l) ay
      have paid := pair_of_scores (n := m) (D := D) a cost (by
        dsimp only [D,μ] at *; omega)
      simpa only [length_word] using paid
    · have cost := towerThreeOff t (fourTowerArm c ys xs Q P diff.symm lx ay ax
        (fun i hy hx => sep i hx hy) r) ax
      have paid := pair_of_scores (n := m) (D := D) cost b (by
        dsimp only [D,μ] at *; omega)
      simpa only [length_word] using paid
  · obtain ⟨i,h⟩ := Classical.not_forall.mp sep
    have both : Visits xs i ∧ Visits ys i :=
      Classical.byContradiction (fun no => h (fun x y => no ⟨x,y⟩))
    have pos : 0 < count (fun i => Visits xs i ∧ Visits ys i) :=
      List.length_pos_of_mem (mem_ranks.mpr both)
    have tot := Nat.mul_le_mul_left (2*μ)
      (show m+1 ≤ count (Visits xs) + count (Visits ys) by omega)
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_add] at tot
    have step : μ*(t+4) = μ*(t+3)+μ := by rw [show t+4=t+3+1 from rfl,Nat.mul_add,Nat.mul_one]
    have paid := pair_of_scores (n := m) (D := D) a b (by
      dsimp only [D,μ] at *
      rw [Nat.mul_assoc 2 _ (t+3)]
      omega)
    simpa only [length_word] using paid
def fourDeficit : Nat → Nat
  | 0 => 6
  | t+1 => 2*fourDeficit t + (2*2^(t+1)*(t+3)+1) + 1
theorem fourLine (t : Nat) : Support 4 (2^(t+1)) (fourDeficit t) := by
  induction t with
  | zero =>
    intro n c xs leg all
    have h := Grosu.twice_minus_pairs n 3 c xs leg all
    change 2*n - 6 ≤ xs.length at h
    change 2*n ≤ xs.length + 6
    omega
  | succ t ih =>
    rw [Nat.pow_succ,Nat.mul_comm,fourDeficit]
    exact ih.double (by decide) (pairFour t)
theorem four_price_constant (t : Nat) :
    fourDeficit t + (2*2^(t+1)*(t+3)+1) + 1 = 2^(t+1)*tri (t+4) := by
  induction t with
  | zero => decide
  | succ t ih =>
    change fourDeficit (t+1) + (2*2^(t+1+1)*(t+4)+1) + 1 = 2^(t+1+1)*tri (t+4+1)
    rw [fourDeficit,Nat.pow_succ 2 (t+1),Nat.mul_comm (2^(t+1)) 2,tri_succ (t+4)]
    simp only [Nat.mul_add,Nat.mul_assoc,Nat.mul_one] at ih ⊢
    omega
end Hanoi.Replay

namespace Hanoi.Grosu
open FrameLevels IntervalBound Essential
variable {n p : Nat}
end Hanoi.Grosu

namespace Hanoi.Grosu
open Essential FrameLevels IntervalBound
variable {n : Nat}
end Hanoi.Grosu

namespace Hanoi.Propagation
def width : Nat → Nat → Nat
  | 0, _ => 1
  | _+1, 0 => 1
  | i+1, l+1 => width (i+1) l + width i (l+1)
def start : Nat → Nat → Nat
  | 0, l => l
  | _+1, 0 => 0
  | i+1, l+1 => start (i+1) l + start i (l+1)
def base : Nat → Nat → Nat
  | 0, l => 2^l-1
  | _+1, 0 => 0
  | i+1, l+1 => 2*base (i+1) l + base i (l+1)
def cost (i l e : Nat) := base i l + 2^l*e
theorem cost_split (i l s t : Nat) :
    cost (i+1) (l+1) (s+t) = 2*cost (i+1) l s + cost i (l+1) t := by
  simp only [cost,base,Nat.mul_add,Nat.pow_succ]
  ac_rfl
def Towers (i n f : Nat) := ∀ a b : Fin (i+3), Reach (n := n) (fun _ => a) (fun _ => b) f
theorem empty_tower (i : Nat) : Towers i 0 0 := by
  intro a b
  have eq : (fun _ : Fin 0 => a) = (fun _ => b) := funext (fun x => Fin.elim0 x)
  rw [eq]
  exact Reach.refl _
theorem towers_split {i u k f g : Nat}
    (small : Towers (i+1) u f) (large : Towers i k g) : Towers (i+1) (u+k) (2*f+g) :=
  split_transfer (p := i+3) (by omega) small large
theorem feasible (i n : Nat) : Towers i n (2^n-1) := by
  induction i with
  | zero => exact three_transfer n
  | succ i ih => simpa using towers_split (empty_tower (i+1)) ih
noncomputable def distance (i n : Nat) :=
  (least_witness (A := Towers i n) ⟨_,feasible i n⟩).choose
theorem distance_spec (i n : Nat) :
    Towers i n (distance i n) ∧ ∀ f, Towers i n f → distance i n ≤ f :=
  (least_witness (A := Towers i n) ⟨_,feasible i n⟩).choose_spec
theorem tower_lower (i n : Nat) : TowerLowerBound n (i+3) (distance i n) := by
  intro a b ne ms legal last
  exact (distance_spec i n).2 ms.length
    (transfer_on_any_pair ne ⟨ms,legal,last,Nat.le_refl _⟩)
inductive Plan : Nat → Nat → Nat → Prop where
  | three (n : Nat) : Plan 0 n (2^n-1)
  | empty (i : Nat) : Plan (i+1) 0 0
  | split {i u k f g : Nat} (positive : 0 < k)
      (small : Plan (i+1) u f) (large : Plan i k g) : Plan (i+1) (u+k) (2*f+g)
theorem Plan.transfer {i n f : Nat} (plan : Plan i n f) : Towers i n f := by
  induction plan with
  | three n => exact three_transfer n
  | empty i => exact empty_tower _
  | split _ _ _ small large => exact towers_split small large
theorem zero_plan (i : Nat) : Plan i 0 0 := by
  cases i with
  | zero => exact .three 0
  | succ i => exact .empty i
theorem one_plan (i : Nat) : Plan i 1 1 := by
  induction i with
  | zero => exact .three 1
  | succ i ih => simpa using Plan.split (by decide : 0 < 1) (zero_plan (i+1)) ih
theorem start_positive (i l : Nat) : 0 < start i (l+1) := by
  induction i with
  | zero => rw [start]; omega
  | succ i ih => rw [start]; omega
theorem cell_plan (i l e : Nat) (room : e ≤ width i l) :
    Plan i (start i l+e) (cost i l e) := by
  induction i generalizing l e with
  | zero =>
    rw [width] at room
    rcases (show e=0 ∨ e=1 by omega) with rfl | rfl
    · simpa [cost,base,start] using Plan.three l
    · have := Nat.two_pow_pos l
      have eq : cost 0 l 1 = 2^(l+1)-1 := by simp [cost,base,Nat.pow_succ]; omega
      rw [eq,start]; exact .three (l+1)
  | succ i lower =>
    induction l generalizing e with
    | zero =>
      rw [width] at room
      rcases (show e=0 ∨ e=1 by omega) with rfl | rfl
      · simpa [start,cost,base] using zero_plan (i+1)
      · simpa [start,cost,base] using one_plan (i+1)
    | succ l previous =>
      let s := min e (width (i+1) l)
      let t := e-s
      have hs : s ≤ width (i+1) l := Nat.min_le_right ..
      have ht : t ≤ width i (l+1) := by rw [width] at room; dsimp [s,t]; omega
      have sum : e=s+t := by dsimp [s,t]; omega
      have h := Plan.split (by have := start_positive i l; omega : 0 < start i (l+1)+t)
        (previous s hs) (lower (l+1) t ht)
      rw [sum,cost_split]
      simpa only [start,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h
theorem plan_size {i n f : Nat} (plan : Plan i n f) : n ≤ f := by
  induction plan with
  | three n => simpa using FrameLevels.three_support 0 n
  | empty _ => exact Nat.le_refl _
  | split _ _ _ _ _ => omega
theorem plan_support (i l : Nat) {n f : Nat} (plan : Plan i n f) :
    base i l+2^l*n ≤ f+2^l*start i l := by
  induction i generalizing l n f with
  | zero =>
    cases plan with
    | three n => simpa only [start,base] using FrameLevels.three_support l n
  | succ i lower =>
    induction l generalizing n f with
    | zero => simpa [start,base] using plan_size plan
    | succ l previous =>
      cases plan with
      | empty =>
        simpa only [base,start,Nat.mul_zero,Nat.zero_add,Nat.add_zero] using
          FrameLevels.combine_support (previous (zero_plan (i+1))) (lower (l+1) (zero_plan i))
      | split _ small large =>
        simpa only [base,start] using FrameLevels.combine_support (previous small) (lower (l+1) large)
theorem optimal_split_cost (i l e : Nat) (room : e ≤ width i l) :
    Plan i (start i l+e) (cost i l e) ∧ ∀ f, Plan i (start i l+e) f → cost i l e ≤ f := by
  refine ⟨cell_plan i l e room, fun f plan => ?_⟩
  have h := plan_support i l plan
  rw [Nat.mul_add] at h
  unfold cost
  omega
noncomputable def gap (i l e : Nat) := cost i l e - distance i (start i l+e)
private structure Copies (W : Nat) (G : Nat → Nat) (w s d B : Nat) : Prop where
  fit : B*w ≤ W
  gain : ∀ k x, k ≤ B → k*w+x ≤ W → k*d ≤ G (k*s+x)
theorem width_pos (i l : Nat) : 0 < width i l := by
  induction i generalizing l with
  | zero => rw [width]; decide
  | succ i lower =>
    cases l with
    | zero => rw [width]; decide
    | succ l => rw [width]; have := lower (l+1); omega
inductive GroupOffsets (l : Nat) : Nat → Nat → Nat → Prop where
  | three (s : Nat) (room : s ≤ width 0 l) : GroupOffsets l 0 s (gap 0 l s)
  | more {i t d : Nat} (older : GroupOffsets l i t d) (s : Nat) (room : s ≤ width (i+1) l) :
      GroupOffsets l (i+1) (s+t) (gap (i+1) l s+d)
theorem evacuation_at_distance (i j : Nat) :
    ∃ (P Q : Fin (i+3)) (ms : List (Move j (i+3))), P ≠ Q ∧
      Shortest (fun q => q ≠ P ∧ q ≠ Q) (fun _ => P) ms ∧ 2*ms.length+1 ≤ distance i (j+1) := by
  let a : Fin (i+3) := ⟨0,by omega⟩
  let b : Fin (i+3) := ⟨1,by omega⟩
  obtain ⟨xs,hx,ex,price⟩ := (distance_spec i (j+1)).1 a b
  have fail : ¬ TowerLowerBound (j+1) (i+3) (distance i (j+1)+1) := by
    intro lower
    have := lower a b (by simp [a,b,Fin.ext_iff]) xs hx ex
    omega
  obtain ⟨P,Q,ms,ne,best,short⟩ := short_evacuation_of_tower_failure fail
  exact ⟨P,Q,ms,ne,best,by omega⟩
theorem extend_by_distance {i n u f : Nat} (pos : 0 < u) (old : ChangingPath n (i+2) f) :
    ∃ g, ChangingPath (u+n) (i+3) g ∧ 2*g ≤ 2*f+1+distance i u := by
  cases u with
  | zero => omega
  | succ j =>
    obtain ⟨P,Q,ms,ne,best,price⟩ := evacuation_at_distance i j
    have ev : EvacuationLength j P Q ms.length := ⟨ms,best.legal,best.evacuated,rfl⟩
    exact ⟨_,by simpa only [Nat.add_right_comm] using changing_extend old ne ev,by omega⟩
theorem essential_upper_of_groups {l i e d : Nat} (groups : GroupOffsets (l+1) i e d) :
    ∃ f, ChangingPath (start i (l+2)+e) (i+3) f ∧
      4*f+2*d+1 ≤ cost i (l+2) e+2*(i+3) := by
  induction groups with
  | three s room =>
    have trueBound := (distance_spec _ _).2 _ (cell_plan _ _ _ room).transfer
    obtain ⟨f,path,budget⟩ := extend_by_distance (i := 0) (u := start 0 (l+1)+s)
      (by rw [start]; omega) changing_single
    have comp : cost 0 (l+2) s = 2*cost 0 (l+1) s+1 := by
      have pow := Nat.two_pow_pos (l+1)
      have two : 2^(l+2)*s=2*(2^(l+1)*s) := by rw [Nat.pow_succ 2 (l+1)]; ac_rfl
      simp only [cost,base]
      rw [two,Nat.pow_succ 2 (l+1)]; omega
    refine ⟨f,?_,?_⟩
    · simpa only [start,Nat.add_right_comm] using path
    · rw [comp]; unfold gap; omega
  | @more i t d older s room ih =>
    obtain ⟨a,old,paid⟩ := ih
    have trueBound := (distance_spec _ _).2 _ (cell_plan _ _ _ room).transfer
    obtain ⟨f,path,budget⟩ := extend_by_distance
      (i := i+1) (u := start (i+1) (l+1)+s) (by have := start_positive (i+1) l; omega) old
    refine ⟨f,?_,?_⟩
    · rw [start]
      simpa only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using path
    · rw [cost_split]
      change 4*f+2*(gap (i+1) (l+1) s+d)+1 ≤ 2*cost (i+1) (l+1) s+cost i (l+2) t+2*(i+1+3)
      have saved : gap (i+1) (l+1) s+distance (i+1) (start (i+1) (l+1)+s)=cost (i+1) (l+1) s :=
        Nat.sub_add_cancel trueBound
      omega
theorem no_savings_of_essential_lower {l i e d G : Nat} (groups : GroupOffsets (l+1) i e d)
    (lower : EssentialLowerBound (start i (l+2)+e) (i+3) G)
    (sharp : cost i (l+2) e+2*(i+3) ≤ 4*G+1) : d=0 := by
  obtain ⟨f,path,upper⟩ := essential_upper_of_groups groups
  have := path.lower_le (⟨0,by omega⟩ : Fin (i+3)) lower
  omega
theorem offsets_cover (l i e : Nat) (room : e ≤ width i (l+1)) :
    ∃ d, GroupOffsets l i e d := by
  induction i generalizing e with
  | zero => exact ⟨_,.three e (by simpa only [width] using room)⟩
  | succ i smaller =>
    let s := min e (width (i+1) l)
    let t := e-s
    have ht : t ≤ width i (l+1) := by rw [width] at room; dsimp [t,s]; omega
    obtain ⟨d,old⟩ := smaller t ht
    have sum : s+t=e := by dsimp [s,t]; omega
    exact ⟨_,sum ▸ GroupOffsets.more old s (Nat.min_le_right ..)⟩
theorem essential_frame_upper (i l e : Nat) (room : e ≤ width i (l+2)) :
    ∃ f, ChangingPath (start i (l+2)+e) (i+3) f ∧ 4*f+1 ≤ cost i (l+2) e+2*(i+3) := by
  obtain ⟨d,groups⟩ := offsets_cover (l+1) i e room
  obtain ⟨f,path,upper⟩ := essential_upper_of_groups groups
  exact ⟨f,path,by omega⟩
theorem early_levels (i : Nat) :
    start i 1=1 ∧ base i 1=1 ∧ start i 2=i+2 ∧ base i 2=2*i+3 ∧
    start i 3=IntervalBound.tri (i+2) ∧ base i 3+2*(i+3)=4*start i 3+1 := by
  induction i with
  | zero => simp [start,base,IntervalBound.tri]
  | succ i ih =>
    obtain ⟨s1,c1,s2,c2,s3,c3⟩ := ih
    have nextS : start (i+1) 1=1 := by rw [start,start,s1]
    have nextC : base (i+1) 1=1 := by rw [base,base,c1]
    have nextS2 : start (i+1) 2=i+1+2 := by rw [start,nextS,s2]; omega
    have nextC2 : base (i+1) 2=2*(i+1)+3 := by rw [base,nextC,c2]; omega
    refine ⟨nextS,nextC,nextS2,nextC2,?_,?_⟩
    · rw [start,nextS2,s3]
      change (i+1+2)+IntervalBound.tri (i+2)=IntervalBound.tri ((i+2)+1)
      calc
        _ = IntervalBound.tri (i+2)+(i+2)+1 := by omega
        _ = _ := (IntervalBound.tri_succ (i+2)).symm
    · rw [base,start,nextC2,nextS2]
      change 2*(2*(i+1)+3)+base i 3+2*(i+1+3)=4*((i+1+2)+start i 3)+1
      omega
theorem essential_level_two (i e : Nat) (room : e ≤ width i 2) :
    let n := start i 2+e
    EssentialLowerBound n (i+3) n ∧ ChangingPath n (i+3) n := by
  obtain ⟨_,_,s,c,_,_⟩ := early_levels i
  obtain ⟨f,path,upper⟩ := essential_frame_upper i 0 e room
  change 4*f+1 ≤ base i 2+4*e+2*(i+3) at upper
  have lo := Grosu.disk_count (start i 2+e) (i+3)
  have pay := path.lower_le (⟨0,by omega⟩ : Fin (i+3)) lo
  have eq : f=start i 2+e := by omega
  exact ⟨lo,eq ▸ path⟩
theorem essential_level_three (i e : Nat) (room : e ≤ width i 3) :
    let n := start i 3+e
    let g := start i 3+2*e
    EssentialLowerBound n (i+3) g ∧ ChangingPath n (i+3) g := by
  obtain ⟨_,_,_,_,size,intercept⟩ := early_levels i
  obtain ⟨f,path,upper⟩ := essential_frame_upper i 1 e room
  change 4*f+1 ≤ base i 3+8*e+2*(i+3) at upper
  have lo := Grosu.twice_minus_pairs (start i 3+e) (i+2)
  rw [show 2*(start i 3+e)-IntervalBound.tri (i+2)=start i 3+2*e by omega] at lo
  have pay := path.lower_le (⟨0,by omega⟩ : Fin (i+3)) lo
  have eq : f=start i 3+2*e := by omega
  exact ⟨lo,eq ▸ path⟩
theorem tower_of_sharp_essential (i l s G : Nat) (room : s ≤ width i (l+1))
    (lower : EssentialLowerBound (start i (l+2)+s) (i+3) G)
    (sharp : cost i (l+2) s+2*(i+3) ≤ 4*G+1) :
    distance i (start i (l+1)+s) = cost i (l+1) s := by
  have groups : ∃ d, GroupOffsets (l+1) i s (gap i (l+1) s+d) := by
    cases i with
    | zero => exact ⟨0,by simpa using GroupOffsets.three s room⟩
    | succ i =>
      obtain ⟨d,old⟩ := offsets_cover (l+1) i 0 (Nat.zero_le _)
      exact ⟨d,by simpa only [Nat.add_zero] using GroupOffsets.more old s room⟩
  obtain ⟨d,data⟩ := groups
  have zero := no_savings_of_essential_lower data lower sharp
  have budget := (distance_spec _ _).2 _ (cell_plan _ _ _ room).transfer
  unfold gap at zero; omega
theorem next_start (i l : Nat) : start i (l+1) = start i l + width i l := by
  induction i generalizing l with
  | zero => simp [start,width]
  | succ i smaller =>
    induction l with
    | zero => simp [start,width,(early_levels i).1]
    | succ l previous =>
      have right := smaller (l+1)
      rw [start,width]
      change start (i+1) (l+1)+start i ((l+1)+1) =
        start (i+1) (l+1)+(width (i+1) l+width i (l+1))
      rw [right]
      have split : start (i+1) (l+1)=start (i+1) l+start i (l+1) := by rw [start]
      omega
theorem width_mono (i l : Nat) : width i l ≤ width i (l+1) := by
  cases i with
  | zero => simp [width]
  | succ i =>
    have step : width (i+1) (l+1)=width (i+1) l+width i (l+1) := by rw [width]
    rw [step]; omega
theorem optimal_through_pairs (i n : Nat) (room : n ≤ IntervalBound.tri (i+2)) :
    ∃ l e, n=start i l+e ∧ e ≤ width i l ∧ distance i n=cost i l e := by
  obtain ⟨s1,c1,s2,c2,s3,c3⟩ := early_levels i
  by_cases empty : n=0
  · subst n
    have sz : start i 0=0 := by cases i <;> rw [start]
    have price : cost i 0 0=0 := by cases i <;> simp [cost,base]
    refine ⟨0,0,by simp [sz],Nat.zero_le _,?_⟩
    rw [price]; exact Nat.eq_zero_of_le_zero ((distance_spec i 0).2 0 (empty_tower i))
  by_cases low : n ≤ start i 2
  · let e := n-start i 1
    have eq : n=start i 1+e := by dsimp [e]; omega
    have fit : e ≤ width i 1 := by
      have step : start i 2=start i 1+width i 1 := next_start i 1
      omega
    refine ⟨1,e,eq,fit,?_⟩
    rw [eq]
    apply tower_of_sharp_essential i 0 e (start i 2+e) fit
      (essential_level_two i e (Nat.le_trans fit (width_mono i 1))).1
    change base i 2+4*e+2*(i+3) ≤ 4*(start i 2+e)+1
    omega
  · let e := n-start i 2
    have eq : n=start i 2+e := by dsimp [e]; omega
    have fit : e ≤ width i 2 := by
      have step : start i 3=start i 2+width i 2 := next_start i 2
      omega
    refine ⟨2,e,eq,fit,?_⟩
    rw [eq]
    apply tower_of_sharp_essential i 1 e (start i 3+2*e) fit
      (essential_level_three i e (Nat.le_trans fit (width_mono i 2))).1
    change base i 3+8*e+2*(i+3) ≤ 4*(start i 3+2*e)+1
    omega
end Hanoi.Propagation

namespace Hanoi.Replay
open Essential IntervalBound FrameLevels Propagation
def QFive : Prop :=
  ∀ t : Nat, PairPrice 5 (2^(t+1)) (2^(t+2)*(tri (t+3)+1) + 1)
def deficit : Nat → Nat
  | 0 => 10
  | t+1 => 2*deficit t + (2^(t+2)*(tri (t+3)+1) + 1) + 1
theorem QFive.support (q : QFive) (t : Nat) : Support 5 (2^(t+1)) (deficit t) := by
  induction t with
  | zero =>
    intro n c xs leg all
    have h := Grosu.twice_minus_pairs n 4 c xs leg all
    change 2*n - 10 ≤ xs.length at h
    change 2*n ≤ xs.length + 10
    omega
  | succ t ih =>
    rw [Nat.pow_succ,Nat.mul_comm,deficit]
    exact ih.double (by decide) (q t)
theorem twice (l n : Nat) : 2^(l+1)*n = 2*(2^l*n) := by
  rw [Nat.pow_succ]; ac_rfl
theorem deficit_exact (t : Nat) :
    4*deficit t + costFive (t+3) + 9 = 2^(t+3)*tet (t+3) := by
  induction t with
  | zero => decide
  | succ t ih =>
    change 4*deficit (t+1) + costFive (t+3+1) + 9 = 2^(t+3+1)*tet (t+3+1)
    rw [deficit,costFive,costFour_succ,tet,tri_succ (t+3),
      Nat.mul_comm (t+3) (2^(t+3+1))]
    simp only [Nat.mul_add,twice,Nat.mul_one] at ih ⊢
    have pow : 2^(t+3) = 2^(t+2)*2 := Nat.pow_succ 2 (t+2)
    omega
theorem QFive.essential_cell (q : QFive) (t e : Nat) :
    EssentialLowerBound (tet (t+3)+e) 5 ((costFive (t+3) + 2^(t+3)*e + 12)/4) := by
  intro c xs leg all
  have h := q.support t c xs leg all
  have eq := deficit_exact t
  rw [Nat.mul_add] at h
  rw [twice,twice] at eq
  rw [twice,twice]
  omega
theorem startFour (l : Nat) : start 1 l = tri l := by
  induction l with
  | zero => rw [start]; rfl
  | succ l ih => rw [start,start,ih,tri_succ,Nat.add_assoc]
theorem startFive (l : Nat) : start 2 l = tet l := by
  induction l with
  | zero => rw [start]; rfl
  | succ l ih => rw [start,ih,startFour,tet]
theorem baseFour (l : Nat) : base 1 l = costFour l := by
  induction l with
  | zero => rw [base]; rfl
  | succ l ih => rw [base,base,ih,costFour]
theorem baseFive (l : Nat) : base 2 l = costFive l := by
  induction l with
  | zero => rw [base]; rfl
  | succ l ih => rw [base,ih,baseFour,costFive]
theorem QFive.lower (q : QFive) (l e : Nat) :
    EssentialLowerBound (start 2 (l+2)+e) 5 ((cost 2 (l+2) e + 12)/4) := by
  rw [startFive,cost,baseFive]
  cases l with
  | zero =>
    change EssentialLowerBound (4+e) 5 ((7+4*e+12)/4)
    rw [show (7+4*e+12)/4 = 4+e by omega]
    exact Grosu.disk_count _ _
  | succ t => exact q.essential_cell t e
end Hanoi.Replay

namespace Hanoi.Replay
open Essential FrameLevels IntervalBound Propagation
theorem four_deficit_exact (t : Nat) :
    4*fourDeficit t + costFour (t+3) + 7 = 2^(t+3)*tri (t+3) := by
  have line := four_price_constant t
  rw [tri_succ (t+3)] at line
  rw [costFour_succ, Nat.mul_comm (t+2) (2^(t+3))]
  have mul (n : Nat) : 2^(t+3)*n = 4*(2^(t+1)*n) := by
    rw [show t+3=t+1+2 by omega,Nat.pow_add,show 2^2=4 by decide]
    ac_rfl
  rw [mul,mul]
  simp only [Nat.mul_add,Nat.mul_assoc,Nat.mul_one] at line ⊢
  omega
theorem four_lower (l e : Nat) :
    EssentialLowerBound (start 1 (l+2)+e) 4 ((cost 1 (l+2) e+10)/4) := by
  rw [startFour,cost,baseFour]
  cases l with
  | zero =>
    change EssentialLowerBound (3+e) 4 ((5+4*e+10)/4)
    rw [show (5+4*e+10)/4 = 3+e by omega]
    exact Grosu.disk_count _ _
  | succ t =>
    intro c xs leg all
    have line := fourLine t c xs leg all
    have eq := four_deficit_exact t
    have mul (n : Nat) : 2^(t+3)*n = 4*(2^(t+1)*n) := by
      rw [show t+3=t+1+2 by omega,Nat.pow_add,show 2^2=4 by decide]
      ac_rfl
    change (costFour (t+3) + 2^(t+3)*e + 10)/4 ≤ xs.length
    change 2^(t+1)*(tri (t+3)+e) ≤ xs.length + fourDeficit t at line
    rw [Nat.mul_add] at line
    rw [mul] at eq ⊢
    omega
theorem widthFour (l : Nat) : width 1 l = l+1 := by
  have h := next_start 1 l
  rw [startFour,startFour,tri_succ,Nat.add_assoc] at h
  exact (Nat.add_left_cancel h).symm
theorem costFour_eq (l e : Nat) (room : e ≤ width 1 l) :
    cost 1 l e = frameFour (start 1 l+e) := by
  rw [widthFour] at room
  rw [cost,baseFour,startFour,four_level l e room]
theorem fourCell (n : Nat) : ∃ l e, n = tri l + e ∧ e < l+1 := by
  induction n with
  | zero => exact ⟨0,0,rfl,by decide⟩
  | succ n ih =>
    obtain ⟨l,e,eq,room⟩ := ih
    by_cases full : e = l
    · refine ⟨l+1,0,?_,by omega⟩
      rw [tri_succ]; omega
    · exact ⟨l,e+1,by omega,by omega⟩
theorem four_distance (n : Nat) : distance 1 n = frameFour n := by
  obtain ⟨l,e,h,room⟩ := fourCell n
  cases l with
  | zero =>
    change n = 0+e at h
    obtain ⟨j,s,eq,fit,dist⟩ := optimal_through_pairs 1 n
      (by change n ≤ 6; omega)
    exact dist.trans ((costFour_eq _ _ fit).trans (congrArg frameFour eq.symm))
  | succ t =>
    rw [← startFour] at h
    subst n
    rw [← widthFour] at room
    have room := Nat.le_of_lt room
    rw [← costFour_eq _ _ room]
    exact tower_of_sharp_essential 1 t e _ room (four_lower t e) (by omega)
theorem four_tower (n : Nat) : TowerLowerBound n 4 (frameFour n) := by
  rw [← four_distance]; exact tower_lower 1 n
end Hanoi.Replay

namespace Hanoi.Replay
open Essential IntervalBound
variable {m a b z t : Nat} {U V : Word 5}
def target (t : Nat) := 2^(t+2)*(tri (t+3)+1)+1
def Paid (t m : Nat) (U V : Word 5) : Prop :=
  ∃ i j, ∃ X Y : Word 5, Plays i X ∧ X.Sublist U ∧ Plays j Y ∧ Y.Sublist V ∧
    2*2^(t+1)*m + X.length + Y.length ≤
      U.length + V.length + 2^(t+1)*(i+j) + target t
theorem Paid.swap (h : Paid t m U V) : Paid t m V U := by
  obtain ⟨i,j,X,Y,px,sx,py,sy,pay⟩ := h
  exact ⟨j,i,Y,X,py,sy,px,sx,by rw [Nat.add_comm j i]; omega⟩
def freeCharge (t : Nat) := 2^(t+1)*tri (t+4)
def towerCharge (t : Nat) := 2^(t+1)*(tri (t+2)+1)+1
theorem charge_sum (t : Nat) : freeCharge t + towerCharge t = target t := by
  unfold freeCharge towerCharge target
  rw [Nat.pow_succ 2 (t+1),Nat.mul_comm (2^(t+1)) 2,Nat.mul_assoc 2,
    tri_succ (t+3),tri_succ (t+2)]
  simp only [Nat.mul_add,Nat.mul_one]
  omega
def Free (t a : Nat) (U : Word 5) :=
  Score (2^(t+1)) U (2*2^(t+1)*a) (freeCharge t)
def Strong (t b : Nat) (V : Word 5) :=
  Score (2^(t+1)) V (2*2^(t+1)*b) (towerCharge t)
theorem Paid.combine (left : Free t a U) (right : Strong t b V) (sz : m ≤ a+b) :
    Paid t m U V := by
  apply pair_of_scores left right
  have fit := Nat.mul_le_mul_left (2*2^(t+1)) sz
  rw [Nat.mul_add] at fit
  have := charge_sum t
  omega
theorem Paid.keep (left : Free t a U) (right : Plays b V)
    (sz : 2*m ≤ 2*a + b + (tri (t+2)+1)) : Paid t m U V := by
  have cost : Score (2^(t+1)) V (2^(t+1)*b) 0 := right.keep (Nat.le_refl _)
  apply pair_of_scores left cost
  have fit := Nat.mul_le_mul_left (2^(t+1)) sz
  rw [Nat.mul_add,Nat.mul_add,← Nat.mul_assoc,← Nat.mul_assoc _ 2 a,Nat.mul_comm _ 2] at fit
  have sum := charge_sum t
  unfold towerCharge at sum
  omega
structure Remaining (t m a b z : Nat) : Prop where
  union : a+b = m+z
  few : z ≤ t+2
  large : 2*(tri (t+3)+1)+z < m
  left : tri (t+2)+1+2*z < a
  right : tri (t+2)+1+2*z < b
end Hanoi.Replay

namespace Hanoi.Replay
open Essential GrosuCut FrameLevels IntervalBound
variable {p n r : Nat}
theorem high_append (r : Nat) (c : Board n p) (xs ys : List (Move n p)) :
    high r c (xs ++ ys) = high r c xs ++ high r (run c xs) ys := by
  induction xs generalizing c with
  | nil => rfl
  | cons a xs ih => simp [high,run,ih]; split <;> rfl
theorem high_idle (r : Nat) (c : Board n p) (xs : List (Move n p))
    (idle : ∀ i : Fin n, r ≤ i.val → ¬Visits xs i) : high r c xs = [] := by
  induction xs generalizing c with
  | nil => rfl
  | cons a xs ih =>
    have lo : a.1.val < r :=
      Nat.lt_of_not_le (fun ge => idle _ ge ⟨_,List.mem_cons_self,rfl⟩)
    rw [high,if_pos lo]
    exact ih _ (fun i ge v => idle i ge ((visits_cons ..).mpr (.inr v)))
def Saves (n : Nat) (w : Word p) (d : Nat) : Prop :=
  ∃ V, Plays n V ∧ V.Sublist w ∧ V.length + d ≤ w.length
theorem Saves.mono {w v : Word p} {d : Nat} (s : Saves n w d) (inc : w.Sublist v) :
    Saves n v d := by
  obtain ⟨U,pU,sub,h⟩ := s
  exact ⟨U,pU,sub.trans inc,Nat.le_trans h inc.length_le⟩
theorem AtPeg.final (c : Board n p) (xs : List (Move n p)) (i : Fin n) :
    AtPeg c xs i (run c xs i) := ⟨xs,[],by simp,rfl⟩
theorem AtPeg.suffix {c : Board n p} {xs ys : List (Move n p)} {i : Fin n} {P : Fin p}
    (h : AtPeg (run c xs) ys i P) : AtPeg c (xs++ys) i P := by
  obtain ⟨us,vs,eq,e⟩ := h
  exact ⟨xs++us,vs,by simp [eq],by rw [run_append,e]⟩
theorem AtPeg.front {c : Board n p} {xs : List (Move n p)} {i : Fin n} {P : Fin p}
    (h : AtPeg c xs i P) (ys : List (Move n p)) : AtPeg c (xs++ys) i P := by
  obtain ⟨us,vs,eq,e⟩ := h
  exact ⟨us,vs++ys,by simp [eq],e⟩
theorem AtPeg.split {c : Board n p} {xs ys : List (Move n p)} {i : Fin n} {P : Fin p}
    (h : AtPeg c (xs++ys) i P) : AtPeg c xs i P ∨ AtPeg (run c xs) ys i P := by
  obtain ⟨us,vs,eq,e⟩ := h
  rcases List.append_eq_append_iff.mp eq with ⟨bs,rfl,rfl⟩ | ⟨bs,rfl,rfl⟩
  · right; exact ⟨bs,_,rfl,by rwa [← run_append]⟩
  · left; exact ⟨_,bs,rfl,e⟩
theorem AtPeg.start_of_idle {c : Board n p} {xs : List (Move n p)} {i : Fin n} {P : Fin p}
    (h : AtPeg c xs i P) (idle : ¬Visits xs i) : c i = P := by
  obtain ⟨us,vs,rfl,eq⟩ := h
  rw [visits_append] at idle
  rw [run_stationary c i us (fun m hm e => idle (.inl ⟨m,hm,e⟩))] at eq
  exact eq
theorem AtPeg.activation {c : Board n p} {xs : List (Move n p)} {i j : Fin n} {P : Fin p}
    (h : AtPeg c xs j P) (leg : LegalPath c xs) (lt : i < j)
    (v : Visits xs j) (endAt : run c xs i = P) : Visits xs i := by
  apply Classical.byContradiction
  intro idle
  have b := barrier i j lt c xs leg idle
  have eq : c i = P := (run_stationary c i xs (fun a ha e => idle ⟨a,ha,e⟩)).symm.trans endAt
  obtain ⟨us,vs,rfl,e⟩ := h
  have sep := blocked_larger_stays_off c lt us ((legalPath_append ..).mp leg).1
    (fun m hm e => idle ⟨m,List.mem_append_left _ hm,e⟩) (fun z => b.1 z v)
  exact sep (e.trans eq.symm)
theorem high_length (r : Nat) (c : Board n p) (xs : List (Move n p)) :
    (high r c xs).length = xs.countP (fun a => decide (r ≤ a.1.val)) := by
  induction xs generalizing c with
  | nil => rfl
  | cons a xs ih =>
    by_cases h : r ≤ a.1.val
    · simp [high,List.countP_cons,h,Nat.not_lt_of_le h,ih]
    · simp [high,List.countP_cons,h,Nat.lt_of_not_le h,ih]
theorem clip_price (t k r a b : Nat)
    (lo : 2^(t+1)*r ≤ a + 2^(t+1)*(tri (t+1)+1)) (hi : 2^k-1 ≤ b) :
    2^(t+1)*(r+k+2) ≤ a+b+towerCharge t := by
  have pow := three_support (t+1) k
  have := Nat.two_pow_pos (t+1)
  have pos := Nat.two_pow_pos k
  rw [towerCharge,tri_succ (t+1)]
  simp only [Nat.mul_add,Nat.mul_one] at lo pow ⊢
  omega
theorem topRank (k : Nat) (A : Fin n → Prop) :
    ∃ r, r ≤ k ∧ (∀ i : Fin n, r ≤ i.val → i.val < k → ¬A i) ∧
      (r = 0 ∨ ∃ i : Fin n, r = i.val+1 ∧ A i) := by
  induction k with
  | zero => exact ⟨0,Nat.le_refl _,fun _ _ h => by omega,.inl rfl⟩
  | succ k ih =>
    by_cases hit : ∃ i : Fin n, i.val = k ∧ A i
    · obtain ⟨i,eq,h⟩ := hit
      exact ⟨_,Nat.le_refl _,fun _ l u => by omega,.inr ⟨i,by omega,h⟩⟩
    · obtain ⟨r,hr,maxr,w⟩ := ih
      refine ⟨r,by omega,?_,w⟩
      intro i lo hi v
      by_cases e : i.val = k
      · exact hit ⟨i,e,v⟩
      · exact maxr i lo (by omega) v
end Hanoi.Replay

namespace Hanoi.Replay
open Essential FrameLevels IntervalBound
variable {p n m t : Nat} {W : Word p}
theorem Plays.omit {k : Nat} {P : Fin (k+2)} {U : Word (k+2)} (play : Plays n U)
    (off : Avoids P U) : Plays n (U.map (renameEdge (omitPeg P))) := by
  obtain ⟨c,xs,hx,all,rfl⟩ := play
  obtain ⟨ys,ly,_,eq,v⟩ := relabel (omitPeg P) (· ≠ P) (fun _ _ => omit_inj)
    c xs hx (fun i => off.start (all i)) off.dests
  exact ⟨_,ys,ly,fun i => v i (all i),eq⟩
theorem Avoids.mapOmit {k : Nat} {P Q : Fin (k+2)} {U : Word (k+2)}
    (away : Avoids P U) (off : Avoids Q U) (ne : P ≠ Q) :
    Avoids (omitPeg P Q) (U.map (renameEdge (omitPeg P))) := by
  intro e he
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
  have l : omitPeg P a.1 ≠ omitPeg P Q :=
    fun h => (off a ha).1 (omit_inj (away a ha).1 ne.symm h)
  have r : omitPeg P a.2 ≠ omitPeg P Q :=
    fun h => (off a ha).2 (omit_inj (away a ha).2 ne.symm h)
  unfold renameEdge edge
  split <;> simp only <;> omega
end Hanoi.Replay

namespace Hanoi.Replay
open Essential
variable {m t : Nat} {c : Board m 5} {xs ys : List (Move m 5)} {P Q : Fin 5}
structure Arms (c : Board m 5) (xs ys : List (Move m 5)) (P Q : Fin 5) : Prop where
  ne : P ≠ Q
  left : LegalPath c xs
  right : LegalPath c ys
  offL : Avoids P (word c xs)
  offR : Avoids Q (word c ys)
  cover : ∀ i, Visits xs i ∨ Visits ys i
theorem Arms.swap (h : Arms c xs ys P Q) : Arms c ys xs Q P :=
  ⟨h.ne.symm,h.right,h.left,h.offR,h.offL,fun i => (h.cover i).symm⟩
theorem fourCover (a b d e x : Fin 4) (ab : a ≠ b) (ad : a ≠ d) (ae : a ≠ e)
    (bd : b ≠ d) (be : b ≠ e) (de : d ≠ e) (xb : x ≠ b) (xd : x ≠ d) :
    x = a ∨ x = e := by omega
theorem fiveCover {A B D E F x : Fin 5}
    (ab : A ≠ B) (ad : A ≠ D) (ae : A ≠ E) (af : A ≠ F)
    (bd : B ≠ D) (be : B ≠ E) (bf : B ≠ F)
    (de : D ≠ E) (df : D ≠ F) (ef : E ≠ F)
    (xb : x ≠ B) (xd : x ≠ D) (xf : x ≠ F) : x = A ∨ x = E := by
  have ne {i j : Fin 5} (a : i ≠ F) (b : j ≠ F) (h : i ≠ j) :
      omitPeg F i ≠ omitPeg F j := fun eq => h (omit_inj a b eq)
  exact (fourCover _ _ _ _ _ (ne af bf ab) (ne af df ad) (ne af ef ae) (ne bf df bd)
    (ne bf ef be) (ne df ef de) (ne xf bf xb) (ne xf df xd)).imp
    (omit_inj xf af) (omit_inj xf ef)
def Exterior (c : Board m 5) (ys : List (Move m 5)) (Q : Fin 5) (i : Fin m) :=
  ¬Visits ys i ∧ c i ≠ Q
structure OrderedArms (t : Nat) (c : Board m 5) (xs ys : List (Move m 5))
    (P Q : Fin 5) (f g : Fin m) : Prop extends Arms c xs ys P Q where
  sizes : Remaining t m (count (Visits xs)) (count (Visits ys))
    (count (fun i => Visits xs i ∧ Visits ys i))
  outerL : Exterior c ys Q f
  outerR : Exterior c xs P g
  firstL : ∀ i, Exterior c ys Q i → f ≤ i
  firstR : ∀ i, Exterior c xs P i → g ≤ i
  order : f < g
  early : ∀ j, j < g → Exterior c ys Q j → c j = c f
  spreadL : ∀ A, ∃ i, ¬Visits ys i ∧ c i ≠ A
  spreadR : ∀ A, ∃ i, ¬Visits xs i ∧ c i ≠ A
structure RightData (t : Nat) (c : Board m 5) (xs ys : List (Move m 5))
    (P Q : Fin 5) (f g : Fin m) : Prop where
  ne : P ≠ Q
  right : LegalPath c ys
  offR : Avoids Q (word c ys)
  startL : ∀ {i}, Visits xs i → c i ≠ P
  cover : ∀ i, Visits xs i ∨ Visits ys i
  few : count (fun i => Visits xs i ∧ Visits ys i) ≤ t+2
  outerL : Exterior c ys Q f
  outerR : Exterior c xs P g
  firstL : ∀ i, Exterior c ys Q i → f ≤ i
  firstR : ∀ i, Exterior c xs P i → g ≤ i
  order : f < g
  early : ∀ j, j < g → Exterior c ys Q j → c j = c f
theorem OrderedArms.data {f g : Fin m} (h : OrderedArms t c xs ys P Q f g) :
    RightData t c xs ys P Q f g :=
  ⟨h.ne,h.right,h.offR,fun v => h.offL.start v,h.cover,h.sizes.few,
    h.outerL,h.outerR,h.firstL,h.firstR,h.order,h.early⟩
end Hanoi.Replay

namespace Hanoi.Replay
open Essential
variable {n p : Nat}
theorem count_congr {A B : Fin n → Prop} (eq : ∀ i, A i ↔ B i) : count A = count B :=
  congrArg count (funext (fun i => propext (eq i)))
theorem count_add {A B : Fin n → Prop} (apart : ∀ i, A i → B i → False) :
    count (fun i => A i ∨ B i) = count A + count B := by
  classical
  have split (ds : List (Fin n)) :
      (ds.filter (fun i => decide (A i ∨ B i))).length =
        (ds.filter (fun i => decide (A i))).length + (ds.filter (fun i => decide (B i))).length := by
    induction ds with
    | nil => rfl
    | cons i ds ih =>
      have := apart i
      by_cases a : A i <;> by_cases b : B i <;>
        simp [List.filter,a,b] at this ih ⊢ <;> omega
  simpa [count,ranks] using split (List.finRange n)
theorem count_one (i : Fin n) : count (fun j => j = i) = 1 := by
  let A := fun j => j = i
  have pos : 0 < (ranks A).length := List.length_pos_of_mem
    ((mem_ranks (A := A) (i := i)).mpr rfl)
  have hi : (ranks A).length ≤ 1 := by
    apply Nat.le_of_not_gt
    intro large
    have eq (j : Fin (ranks A).length) : (ranks A).get j = i :=
      (mem_ranks (A := A)).mp (List.get_mem _ j)
    have lt := order_get _ (ranks_sorted A) ⟨0,pos⟩ ⟨1,large⟩ (by simp [Fin.lt_def])
    rw [eq,eq] at lt
    omega
  exact Nat.le_antisymm hi pos
theorem count_remove {A : Fin n → Prop} {i : Fin n} (a : A i) :
    count (fun j => A j ∧ j ≠ i) + 1 = count A := by
  rw [← count_one i,← count_add (fun _ h e => h.2 e)]
  apply count_congr
  intro j; by_cases eq : j = i <;> simp [eq,a]
theorem lift_off {k : Nat} (P : Fin (k+2)) (i : Fin (k+1)) : liftPeg P i ≠ P := by
  unfold liftPeg
  split <;> simp [Fin.ext_iff] <;> omega
def Outside (P Q A : Fin 5) := A ≠ P ∧ A ≠ Q
theorem thirdOutside (P Q A B : Fin 5) :
    ∃ T, Outside P Q T ∧ T ≠ A ∧ T ≠ B := by
  let R := omitPeg P Q
  let f := fun x => omitPeg R (omitPeg P x)
  obtain ⟨s,sa,sb⟩ := spare_peg (by decide) (f A) (f B)
  let T := liftPeg P (liftPeg R s)
  have unlift {k : Nat} (p : Fin (k+2)) (j : Fin (k+1)) : omitPeg p (liftPeg p j) = j :=
    lift_inj p (lift_omit p _ (lift_off p j))
  have tq : T ≠ Q := by
    intro eq
    have e := congrArg (omitPeg P) eq
    exact lift_off R s ((unlift P _).symm.trans e)
  have back : f T = s := by simp [T,f,unlift]
  exact ⟨T,⟨lift_off _ _,tq⟩,fun e => sa (back.symm.trans (congrArg f e)),
    fun e => sb (back.symm.trans (congrArg f e))⟩
variable {S : Fin n → Prop} {P Q I : Fin 5} {c : Board n 5} {xs : List (Move n 5)}
structure FreeGroup (S : Fin n → Prop) (c : Board n 5) (P Q : Fin 5) : Prop where
  out : ∀ i, S i → Outside P Q (c i)
  smaller : ∀ i, S i → ∀ j, j < i → ¬S j → c j = P ∨ c j = Q
structure Gather (S : Fin n → Prop) (c : Board n 5) (P Q I : Fin 5)
    (xs : List (Move n 5)) : Prop where
  legal : LegalPath c xs
  moves : ∀ a ∈ xs, S a.1 ∧ Outside P Q a.2
  finish : ∀ i, S i → run c xs i = I
theorem Gather.fixed (h : Gather S c P Q I xs) {i : Fin n} (no : ¬S i) :
    run c xs i = c i :=
  run_stationary _ _ _ (fun a ha e => no (e ▸ (h.moves a ha).1))
theorem FreeGroup.removeTop (h : FreeGroup S c P Q) (d : Fin n) (top : ∀ i, S i → i ≤ d) :
    FreeGroup (fun i => S i ∧ i ≠ d) c P Q := by
  refine ⟨fun i hi => h.out i hi.1,?_⟩
  intro i hi j lt no
  have := top i hi.1
  exact h.smaller i hi.1 j lt (fun sj => no ⟨sj,by omega⟩)
theorem FreeGroup.after (h : FreeGroup S c P Q)
    (moves : ∀ a ∈ xs, S a.1 ∧ Outside P Q a.2) :
    FreeGroup S (run c xs) P Q := by
  induction xs generalizing c with
  | nil => exact h
  | cons a xs ih =>
    obtain ⟨sa,ha⟩ := moves a List.mem_cons_self
    apply ih _ (fun b hb => moves b (List.mem_cons_of_mem _ hb))
    refine ⟨?_,?_⟩
    · intro i hi
      by_cases e : i = a.1
      · simpa [place,e] using ha
      · simpa [place,e] using h.out i hi
    · intro i hi j lt no
      have ne : j ≠ a.1 := fun e => no (e.symm ▸ sa)
      simpa [place,ne] using h.smaller i hi j lt no
theorem gather_bound (h : FreeGroup S c P Q) (out : Outside P Q I) :
    ∃ xs, Gather S c P Q I xs ∧ xs.length < 2^(count S) := by
  suffices main : ∀ z, ∀ (A : Fin n → Prop) (b : Board n 5) (T : Fin 5),
      count A = z → FreeGroup A b P Q → Outside P Q T →
      ∃ xs, Gather A b P Q T xs ∧ xs.length < 2^z from main _ _ _ _ rfl h out
  intro z
  induction z with
  | zero =>
    intro A b T sz _ _
    have no (i) : ¬A i := by
      intro hi
      have lt : 0 < count A := List.length_pos_of_mem (mem_ranks.mpr hi)
      omega
    exact ⟨[],⟨trivial,by simp,fun i hi => False.elim (no i hi)⟩,by simp⟩
  | succ z ih =>
    intro A b T sz free ot
    obtain ⟨r,_,off,hit⟩ := topRank n A
    rcases hit with rfl | ⟨d,rfl,hd⟩
    · have nil : ranks A = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        exact fun i hi => off i (Nat.zero_le _) i.isLt (mem_ranks.mp hi)
      simp [count,nil] at sz
    have top (i) (hi : A i) : i ≤ d :=
      Nat.le_of_not_gt (fun lt => off i lt i.isLt hi)
    let B := fun i => A i ∧ i ≠ d
    have size : count B = z := Nat.add_right_cancel ((count_remove hd).trans sz)
    have sub := free.removeTop d top
    by_cases here : b d = T
    · obtain ⟨ys,hy,len⟩ := ih B b T size sub ot
      refine ⟨ys,⟨hy.legal,fun a ha => ⟨(hy.moves _ ha).1.1,(hy.moves _ ha).2⟩,?_⟩,?_⟩
      · intro i hi
        by_cases e : i = d
        · subst i; exact (hy.fixed (i := d) (fun h => h.2 rfl)).trans here
        · exact hy.finish _ ⟨hi,e⟩
      · rw [Nat.pow_succ]; omega
    obtain ⟨R,orr,rs,rt⟩ := thirdOutside P Q (b d) T
    obtain ⟨us,hu,lenU⟩ := ih B b R size sub orr
    have hold : run b us d = b d := hu.fixed (fun h => h.2 rfl)
    have step : Legal (run b us) (d,T) := by
      simp only [Legal,hold]
      refine ⟨here,?_⟩
      intro i lt
      by_cases hi : A i
      · rw [hu.finish i ⟨hi,by omega⟩]; exact ⟨rs,rt⟩
      · rw [hu.fixed (fun hit => hi hit.1)]
        have := free.smaller d hd i lt hi
        have ho := free.out d hd
        unfold Outside at ho ot
        omega
    let pre := us ++ [(d,T)]
    have inc : ∀ a ∈ pre, A a.1 ∧ Outside P Q a.2 := by
      intro a ha
      rcases List.mem_append.mp ha with m | m
      · exact ⟨(hu.moves a m).1.1,(hu.moves a m).2⟩
      · rw [List.mem_singleton.mp m]; exact ⟨hd,ot⟩
    have ok : LegalPath b pre := (legalPath_append ..).mpr ⟨hu.legal,step,trivial⟩
    obtain ⟨vs,hv,lenV⟩ := ih B (run b pre) T size ((free.after inc).removeTop d top) ot
    refine ⟨pre ++ vs,⟨(legalPath_append ..).mpr ⟨ok,hv.legal⟩,?_,?_⟩,?_⟩
    · intro a ha
      rcases List.mem_append.mp ha with m | m
      · exact inc a m
      · exact ⟨(hv.moves a m).1.1,(hv.moves a m).2⟩
    · intro i hi
      rw [run_append]
      by_cases e : i = d
      · subst i
        rw [hv.fixed (fun h => h.2 rfl)]
        simp [pre,run_append,run,place]
      · exact hv.finish _ ⟨hi,e⟩
    · simp only [List.length_append,pre,List.length_cons,List.length_nil,Nat.pow_succ]
      omega
def Shared (xs ys : List (Move n 5)) (i : Fin n) := Visits xs i ∧ Visits ys i
variable {ys : List (Move n 5)} {t : Nat} {f g : Fin n}
theorem RightData.leftOut (h : RightData t c xs ys P Q f g) : Outside P Q (c f) :=
  ⟨h.startL ((h.cover _).resolve_right h.outerL.1),h.outerL.2⟩
theorem OrderedArms.leftOut (h : OrderedArms t c xs ys P Q f g) : Outside P Q (c f) :=
  h.data.leftOut
theorem RightData.sharedFree (h : RightData t c xs ys P Q f g)
    (small : ∀ i, Shared xs ys i → i < f) : FreeGroup (Shared xs ys) c P Q := by
  refine ⟨fun i s => ⟨h.startL s.1,h.offR.start s.2⟩,?_⟩
  intro i si j lt no
  have top := small i si
  have fg := h.order
  by_cases vx : Visits xs j
  · exact .inr (Classical.byContradiction (fun ne => by
      have := h.firstL j ⟨fun vy => no ⟨vx,vy⟩,ne⟩
      omega))
  · exact .inl (Classical.byContradiction (fun ne => by
      have := h.firstR j ⟨vx,ne⟩
      omega))
theorem OrderedArms.sharedFree (h : OrderedArms t c xs ys P Q f g)
    (small : ∀ i, Shared xs ys i → i < f) : FreeGroup (Shared xs ys) c P Q :=
  h.data.sharedFree small
theorem Avoids.reverse {w : Word p} {A : Fin p} (off : Avoids A w) : Avoids A w.reverse :=
  fun e he => off e (List.mem_reverse.mp he)
theorem Avoids.append {u v : Word p} {A : Fin p} (x : Avoids A u) (y : Avoids A v) :
    Avoids A (u++v) := fun e he => (List.mem_append.mp he).elim (x e) (y e)
theorem Avoids.single {A B C : Fin p} (x : A ≠ C) (y : B ≠ C) :
    Avoids C [edge A B] := by
  intro e he
  rw [List.mem_singleton.mp he]
  unfold edge; split
  · exact ⟨x,y⟩
  · exact ⟨y,x⟩
end Hanoi.Replay

namespace Hanoi.Replay
open Essential
variable {n t a y H : Nat} {c : Board n 5} {xs ys : List (Move n 5)}
  {P Q : Fin 5} {f g : Fin n} {U V : Word 5}
def Repay (t y H : Nat) (V : Word 5) : Prop :=
  Score (2^(t+1)) V (2*2^(t+1)*y + H + 1) (towerCharge t + 2*2^(t+1))
theorem balance (left : Score (2^(t+1)) U (2*2^(t+1)*(a+1)) (freeCharge t + (H+1)))
    (right : Repay t y H V) (size : a+y=n) : Paid t n U V := by
  apply pair_of_scores left right
  rw [← size,Nat.mul_add _ a y,Nat.mul_add _ a 1,Nat.mul_one]
  have := charge_sum t
  omega
def GatheringCost (c : Board n 5) (xs ys : List (Move n 5)) (P Q I : Fin 5) (H : Nat) : Prop :=
  (∃ us, Gather (Shared xs ys) c P Q I us ∧ us.length = H) ∧
    ∀ vs, Gather (Shared xs ys) c P Q I vs → H ≤ vs.length
def RightPrice : Prop :=
  ∀ {t n : Nat} {c : Board n 5} {xs ys : List (Move n 5)} {P Q : Fin 5} {f g : Fin n},
    OrderedArms t c xs ys P Q f g →
    ((∃ i, Shared xs ys i ∧ f < i) →
      Strong t (count (fun i => ¬Visits xs i)) (word c ys)) ∧
    ((∀ i, Shared xs ys i → i < f) →
      ∀ H, GatheringCost c xs ys P Q (c f) H → H < 2^(count (Shared xs ys)) →
        Repay t (count (fun i => ¬Visits xs i)) H (word c ys))
end Hanoi.Replay

namespace Hanoi.Replay
open Essential
variable {n p : Nat} {S B : Fin n → Prop} {P Q I : Fin 5} {c d : Board n 5}
  {xs : List (Move n 5)}
theorem work_append (S : Fin n → Prop) (xs ys : List (Move n p)) :
    work S (xs++ys) = work S xs + work S ys := by
  simp [work]
theorem work_mono {A C : Fin n → Prop} (sub : ∀ i, A i → C i) (ms : List (Move n p)) :
    work A ms ≤ work C ms := by
  classical
  induction ms with
  | nil => exact Nat.le_refl _
  | cons a ms ih =>
    by_cases h : A a.1
    · simpa [work,List.countP_cons,h,sub _ h] using ih
    · by_cases m : C a.1 <;> simp [work,List.countP_cons,h,m] at ih ⊢ <;> omega
structure InitialPart (B S : Fin n → Prop) : Prop where
  sub : ∀ i, B i → S i
  low : ∀ i, B i → ∀ j, S j → ¬B j → i < j
theorem InitialPart.free (init : InitialPart B S) (h : FreeGroup S c P Q) : FreeGroup B c P Q := by
  refine ⟨fun i hB => h.out _ (init.sub i hB),?_⟩
  intro i hi j lt no
  exact h.smaller _ (init.sub i hi) _ lt (fun s => by have := init.low i hi j s no; omega)
def Remainder (S B : Fin n → Prop) (i : Fin n) := S i ∧ ¬B i
theorem shadow_gather (first : InitialPart B S) (target : Outside P Q I)
    (path : LegalPath c xs)
    (avoids : ∀ i, Remainder S B i → ∀ A, AtPeg c xs i A → Outside P Q A)
    (finish : ∀ i, Remainder S B i → run c xs i = I)
    (free : FreeGroup S d P Q) (matchPos : ∀ i, Remainder S B i → d i = c i) :
    ∃ ys, Gather S d P Q I ys ∧ ys.length+1 ≤ 2^(count B)*(work (Remainder S B) xs+1) := by
  classical
  induction xs generalizing c d with
  | nil =>
    obtain ⟨ys,hy,len⟩ := gather_bound (first.free free) target
    refine ⟨ys,⟨hy.legal,fun a ha => ⟨first.sub _ (hy.moves a ha).1,(hy.moves a ha).2⟩,?_⟩,?_⟩
    · intro i hi
      by_cases hb : B i
      · exact hy.finish _ hb
      · rw [hy.fixed hb,matchPos _ ⟨hi,hb⟩]; exact finish _ ⟨hi,hb⟩
    · simpa [work] using! len
  | cons a xs ih =>
    have tail (i) (hi : Remainder S B i) (A) (v : AtPeg (place c a.1 a.2) xs i A) :
        Outside P Q A := avoids i hi _ (AtPeg.suffix (xs := [a]) (c := c) v)
    by_cases keep : Remainder S B a.1
    · have dst := tail _ keep a.2 ⟨[],xs,rfl,by simp [run,place]⟩
      obtain ⟨R,orr,rs,rt⟩ := thirdOutside P Q (c a.1) a.2
      obtain ⟨us,hu,len⟩ := gather_bound (first.free free) orr
      have ok (i) (hi : Remainder S B i) : run d us i = c i :=
        (hu.fixed hi.2).trans (matchPos i hi)
      have step : Legal (run d us) a := by
        rw [Legal,ok _ keep]
        refine ⟨path.1.1,?_⟩
        intro i hi
        by_cases hb : B i
        · rw [hu.finish i hb]; exact ⟨rs,rt⟩
        by_cases hs : S i
        · rw [ok _ ⟨hs,hb⟩]; exact path.1.2 i hi
        have outside := free.smaller _ keep.1 i hi hs
        have src : Outside P Q (c a.1) := matchPos _ keep ▸ free.out _ keep.1
        rw [hu.fixed hb]
        unfold Outside at src dst
        omega
      let pre := us++[a]
      have moves (b) (m : b ∈ pre) : S b.1 ∧ Outside P Q b.2 := by
        rcases List.mem_append.mp m with v | v
        · exact ⟨first.sub _ (hu.moves _ v).1,(hu.moves _ v).2⟩
        · rw [List.mem_singleton.mp v]; exact ⟨keep.1,dst⟩
      have post (i) (hi : Remainder S B i) : run d pre i = place c a.1 a.2 i := by
        simp only [pre,run_append,run,place,ok i hi]
      obtain ⟨ys,hy,pay⟩ := ih path.2 tail finish (free.after moves) post
      refine ⟨pre++ys,⟨(legalPath_append ..).mpr ⟨?_,hy.legal⟩,?_,?_⟩,?_⟩
      · exact (legalPath_append ..).mpr ⟨hu.legal,step,trivial⟩
      · intro b m
        exact (List.mem_append.mp m).elim (moves b) (hy.moves b)
      · rw [run_append]; exact hy.finish
      · simp only [pre,List.length_append,List.length_cons,List.length_nil]
        have add : work (Remainder S B) (a::xs) = work (Remainder S B) xs + 1 := by
          simp [work,List.countP_cons,keep]
        rw [add,Nat.mul_add _ _ 1,Nat.mul_one]
        omega
    · have eq (i) (hi : Remainder S B i) : d i = place c a.1 a.2 i := by
        have ne : i ≠ a.1 := fun e => keep (e ▸ hi)
        simp [place,ne,matchPos i hi]
      have rest := ih path.2 tail finish free eq
      simpa [work,List.countP_cons,keep] using rest
theorem Avoids.stays {c : Board n p} {xs : List (Move n p)} {P : Fin p}
    (off : Avoids P (word c xs)) {i : Fin n} (start : c i ≠ P) : ¬AtPeg c xs i P := by
  rintro ⟨us,vs,rfl,atP⟩
  rw [word_append] at off
  have clear := off.sub (List.sublist_append_left ..)
  clear off
  induction us generalizing c with
  | nil => exact start atP
  | cons a us ih =>
    rw [word] at clear
    apply ih _ atP clear.step.2
    by_cases e : i = a.1
    · simpa [place,e] using clear.step.1.2
    · simpa [place,e] using start
variable {ys us vs : List (Move n 5)} {f g : Fin n} {t H : Nat}
def Qualifies (c : Board n 5) (us : List (Move n 5)) (P I : Fin 5) (i : Fin n) :=
  AtPeg c us i P ∨ run c us i ≠ I
structure Eligible (B S : Fin n → Prop) (c : Board n 5) (us : List (Move n 5))
    (P I : Fin 5) : Prop where
  sub : ∀ i, B i → S i
  size : count B ≤ 2
  good : ∀ i, B i → Qualifies c us P I i ∨
    ∃ j, B j ∧ i < j ∧ Qualifies c us P I j
theorem RightData.gatherCost_bound (h : RightData t c xs ys P Q f g)
    (small : ∀ i, Shared xs ys i → i < f) (cut : ys = us++vs)
    (cost : GatheringCost c xs ys P Q (c f) H)
    (first : InitialPart B (Shared xs ys))
    (rest : ∀ i, Remainder (Shared xs ys) B i → ¬ Qualifies c us P (c f) i) :
    H+1 ≤ 2^(count B)*(work (Remainder (Shared xs ys) B) ys+1) := by
  have off := h.offR
  rw [cut,word_append] at off
  have keep := off.sub (List.sublist_append_left ..)
  have legal := h.right
  rw [cut] at legal
  have avoid (i) (hi : Remainder (Shared xs ys) B i) (A) (v : AtPeg c us i A) :
      Outside P Q A := by
    refine ⟨fun eq => rest i hi (.inl (eq ▸ v)),fun eq => ?_⟩
    exact keep.stays (h.offR.start hi.1.2) (eq ▸ v)
  have finish (i) (hi : Remainder (Shared xs ys) B i) : run c us i = c f :=
    Classical.byContradiction (fun ne => rest i hi (.inr ne))
  obtain ⟨zs,hz,pay⟩ := shadow_gather first h.leftOut ((legalPath_append ..).mp legal).1
    avoid finish (h.sharedFree small) (fun _ _ => rfl)
  have bound := cost.2 _ hz
  apply Nat.le_trans (Nat.le_trans (Nat.add_le_add_right bound 1) pay)
  apply Nat.mul_le_mul_left
  have l : work (Remainder (Shared xs ys) B) us ≤ work (Remainder (Shared xs ys) B) ys := by
    generalize Remainder (Shared xs ys) B = C
    rw [cut,work_append]; omega
  omega
theorem count_none (n : Nat) : count (fun _ : Fin n => False) = 0 := by
  have e : ranks (fun _ : Fin n => False) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    simp
  rw [count,e]; rfl
theorem count_two {i j : Fin n} (ne : i ≠ j) :
    count (fun d => d = i ∨ d = j) = 2 := by
  rw [count_add (A := fun d => d = i) (B := fun d => d = j)
    (fun _ a b => ne (a.symm.trans b)),count_one,count_one]
theorem RightData.recover (h : RightData t c xs ys P Q f g)
    (small : ∀ i, Shared xs ys i → i < f) (cut : ys = us++vs)
    (cost : GatheringCost c xs ys P Q (c f) H) (short : H < 2^(count (Shared xs ys))) :
    ∃ B, Eligible B (Shared xs ys) c us P (c f) ∧
      H ≤ 2^(t+1)*count B + work (Remainder (Shared xs ys) B) ys := by
  let S := Shared xs ys
  let C := Qualifies c us P (c f)
  have cap : H < 2^(t+1)*2 := by
    rw [← Nat.pow_succ]
    exact Nat.lt_of_lt_of_le short (Nat.pow_le_pow_right (by decide) h.few)
  by_cases ex : ∃ i, S i ∧ C i
  · obtain ⟨i,si,ci⟩ := ex
    by_cases second : ∃ j, S j ∧ i ≠ j ∧ (C j ∨ j < i)
    · obtain ⟨j,sj,ne,cj⟩ := second
      refine ⟨fun d => d = i ∨ d = j,⟨?_,by rw [count_two ne],?_⟩,?_⟩
      · rintro d (rfl|rfl)
        · exact si
        · exact sj
      · rintro d (rfl|rfl)
        · exact .inl ci
        · exact cj.elim Or.inl (fun lt => .inr ⟨i,.inl rfl,lt,ci⟩)
      · rw [count_two ne]; omega
    · let B := fun d => d = i
      have first : InitialPart B S := by
        refine ⟨fun d e => (show d=i from e).symm ▸ si,?_⟩
        intro d hd j sj nj
        change d = i at hd
        change j ≠ i at nj
        exact Nat.lt_of_not_ge (fun ge => second ⟨j,sj,nj.symm,.inr (by omega)⟩)
      have rest (j) (hj : Remainder S B j) : ¬ C j :=
        fun q => second ⟨j,hj.1,Ne.symm hj.2,.inl q⟩
      have bound := h.gatherCost_bound small cut cost first rest
      have one : count B = 1 := count_one i
      refine ⟨B,⟨first.sub,by omega,?_⟩,?_⟩
      · intro d eq; change d=i at eq; subst d; exact .inl ci
      · rw [one,Nat.pow_one] at bound
        rw [one,Nat.mul_one]; omega
  · let B := fun _ : Fin n => False
    have first : InitialPart B S :=
      ⟨fun _ e => False.elim e,fun _ e => False.elim e⟩
    have rest (j) (hj : Remainder S B j) : ¬ C j :=
      fun q => ex ⟨j,hj.1,q⟩
    have bound := h.gatherCost_bound small cut cost first rest
    have zero : count B = 0 := count_none n
    refine ⟨B,⟨first.sub,by omega,fun _ e => False.elim e⟩,?_⟩
    rw [zero,Nat.pow_zero,Nat.one_mul] at bound
    omega
theorem recover (h : OrderedArms t c xs ys P Q f g)
    (small : ∀ i, Shared xs ys i → i < f) (cut : ys = us++vs)
    (cost : GatheringCost c xs ys P Q (c f) H) (short : H < 2^(count (Shared xs ys))) :
    ∃ B, Eligible B (Shared xs ys) c us P (c f) ∧
      H ≤ 2^(t+1)*count B + work (Remainder (Shared xs ys) B) ys :=
  h.data.recover small cut cost short
end Hanoi.Replay

namespace Hanoi.Replay
open Essential
variable {n p k : Nat} {c : Board n p} {xs ys : List (Move n p)}
  {f : Fin k → Fin n} {S : Fin n → Prop}
theorem work_split {A B : Fin n → Prop}
    (apart : ∀ i, A i → B i → False) (all : ∀ i, Visits xs i → A i ∨ B i) :
    work A xs + work B xs = xs.length := by
  classical
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have h := ih (fun i v => all i ((visits_cons ..).mpr (.inr v)))
    have some := all a.1 ⟨a,List.mem_cons_self,rfl⟩
    have no := apart a.1
    by_cases u : A a.1 <;> by_cases v : B a.1 <;>
      simp [work,List.countP_cons,u,v] at h no some ⊢ <;> omega
theorem count_focus {A B : Fin n → Prop} (inside : ∀ i, B i → A i) :
    count (B ∘ (ranks A).get) = count B := by
  classical
  have map : (List.finRange (ranks A).length).map (ranks A).get = ranks A := by
    apply List.ext_getElem
    · simp
    · intro i hi hj; simp
  have eq : ((ranks A).filter (fun i => decide (B i))) = ranks B := by
    unfold ranks
    rw [List.filter_filter]
    apply List.filter_congr
    intro i _
    by_cases b : B i
    · simp [b,inside _ b]
    · simp [b]
  have e := congrArg List.length eq
  rw [← map,List.filter_map,List.length_map] at e
  simpa [count,ranks,Function.comp_def] using! e
theorem members (A : Fin n → Prop) (i : Fin n) :
    A i ↔ ∃ j, (ranks A).get j = i := mem_ranks.symm.trans List.mem_iff_get
theorem firstHigh (r : Nat) (xs : List (Move n p)) (hit : ∃ i : Fin n, r ≤ i.val ∧ Visits xs i) :
    ∃ us a vs, xs = us++a::vs ∧ r ≤ a.1.val ∧
      ∀ i : Fin n, r ≤ i.val → ¬Visits us i := by
  induction xs with
  | nil => simp [Visits] at hit
  | cons a xs ih =>
    by_cases hi : r ≤ a.1.val
    · exact ⟨[],a,xs,rfl,hi,by simp [Visits]⟩
    obtain ⟨i,ge,vi⟩ := hit
    have v := ((visits_cons ..).mp vi).resolve_left (fun eq => hi (eq.symm ▸ ge))
    obtain ⟨us,b,vs,eq,gb,off⟩ := ih ⟨_,ge,v⟩
    refine ⟨a::us,b,vs,by simp [eq],gb,?_⟩
    intro j hj see
    have e := ((visits_cons ..).mp see).resolve_right (off j hj)
    exact hi (e.symm ▸ hj)
theorem high_nil {r : Nat} (none : high r c xs = []) (i : Fin n) (ge : r ≤ i.val) :
    ¬Visits xs i := by
  induction xs generalizing c with
  | nil => simp [Visits]
  | cons a xs ih =>
    simp only [high] at none
    split at none
    · intro v
      have eq := ((visits_cons ..).mp v).resolve_right (ih none)
      omega
    · contradiction
structure Focus (S : Fin n → Prop) (f : Fin k → Fin n) (c : Board n p)
    (xs : List (Move n p)) (zs : List (Move k p)) : Prop where
  legal : LegalPath (c ∘ f) zs
  last : run (c ∘ f) zs = run c xs ∘ f
  letters : (word (c ∘ f) zs).Sublist (word c xs)
  hit : ∀ i, Visits xs (f i) → Visits zs i
  obs : ∀ i A, AtPeg c xs (f i) A ↔ AtPeg (c ∘ f) zs i A
  len : zs.length = work S xs
  upper : ∀ r s, (∀ i : Fin k, s ≤ i.val → r ≤ (f i).val) →
        (high s (c ∘ f) zs).Sublist (high r c xs)
theorem focus (ord : ∀ i j, i < j → f i < f j) (mem : ∀ i, S i ↔ ∃ j, f j = i)
    (leg : LegalPath c xs) : ∃ zs, Focus S f c xs zs := by
  obtain ⟨zs,lz,last,w,v,_,obs,pay,hi⟩ := select_full f ord c xs leg
  exact ⟨zs,lz,last,w,v,obs,pay S mem,hi⟩
theorem focusRanks (S : Fin n → Prop) (leg : LegalPath c xs) :
    ∃ zs, Focus S (ranks S).get c xs zs :=
  focus (order_get _ (ranks_sorted S)) (members S) leg
variable {us vs : List (Move k p)}
theorem Focus.append (u : Focus S f c xs us) (v : Focus S f (run c xs) ys vs) :
    Focus S f c (xs++ys) (us++vs) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · exact (legalPath_append ..).mpr ⟨u.legal,by rw [u.last]; exact v.legal⟩
  · rw [run_append,run_append,u.last,v.last]
  · rw [word_append,word_append,u.last]
    exact u.letters.append v.letters
  · intro i seen
    rw [visits_append] at seen ⊢
    exact seen.imp (u.hit _) (v.hit _)
  · intro i A
    constructor
    · intro seen
      rcases seen.split with a | b
      · exact ((u.obs i A).mp a).front _
      · apply AtPeg.suffix
        rw [u.last]; exact (v.obs i A).mp b
    · intro seen
      rcases seen.split with a | b
      · exact ((u.obs i A).mpr a).front _
      · rw [u.last] at b
        exact ((v.obs i A).mpr b).suffix
  · rw [List.length_append,work_append,u.len,v.len]
  · intro r s h
    rw [high_append,high_append,u.last]
    exact (u.upper r s h).append (v.upper r s h)
theorem focus_step {a : Move n p} (ord : ∀ i j, i < j → f i < f j)
    (mem : ∀ i, S i ↔ ∃ j, f j = i) (leg : LegalPath c [a]) (keep : S a.1) :
    ∃ b, f b.1 = a.1 ∧ Focus S f c [a] [b] := by
  classical
  obtain ⟨bs,h⟩ := focus ord mem leg
  have len := h.len
  simp [work,List.countP_cons,keep] at len
  obtain ⟨i,hi⟩ := (mem _).mp keep
  obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp len
  have hit := h.hit i ⟨a,List.mem_cons_self,hi.symm⟩
  have eq : b.1 = i := by simpa [Visits] using hit
  exact ⟨b,by rw [eq,hi],h⟩
theorem focusAt {a : Move n p} (ord : ∀ i j, i < j → f i < f j)
    (mem : ∀ i, S i ↔ ∃ j, f j = i) (leg : LegalPath c (xs++a::ys)) (keep : S a.1) :
    ∃ us b vs, f b.1 = a.1 ∧ Focus S f c xs us ∧
      Focus S f c (xs++a::ys) (us++b::vs) := by
  have ⟨lx,lr⟩ := (legalPath_append ..).mp leg
  obtain ⟨us,u⟩ := focus ord mem lx
  obtain ⟨b,eq,step⟩ := focus_step (a := a) (c := run c xs) ord mem ⟨lr.1,trivial⟩ keep
  obtain ⟨vs,v⟩ := focus ord mem lr.2
  exact ⟨us,b,vs,eq,u,u.append (step.append v)⟩
theorem rankCut (S : Fin n → Prop) (r : Nat)
    (ex : ∃ i : Fin n, S i ∧ r ≤ i.val) :
    ∃ s, s < (ranks S).length ∧ ∀ i : Fin (ranks S).length,
      s ≤ i.val ↔ r ≤ ((ranks S).get i).val := by
  obtain ⟨j,hj,ge⟩ := ex
  obtain ⟨k,rfl⟩ := (members S j).mp hj
  have pos : ∃ t, ∃ i : Fin (ranks S).length, t = i.val ∧ r ≤ ((ranks S).get i).val :=
    ⟨_,k,rfl,ge⟩
  obtain ⟨_,⟨i,rfl,h⟩,least⟩ := least_witness pos
  refine ⟨_,i.isLt,fun a => ⟨?_,fun ha => least _ ⟨a,rfl,ha⟩⟩⟩
  intro le
  by_cases same : i = a
  · subst a; exact h
  have e := order_get _ (ranks_sorted S) i a (by omega)
  omega
end Hanoi.Replay

namespace Hanoi.Replay
open Essential
variable {m n t r : Nat} {c : Board n 5} {xs ys us vs : List (Move n 5)}
  {P Q I : Fin 5} {B S : Fin n → Prop} {f g : Fin n}
def FirstEvent (c : Board n 5) (ys : List (Move n 5)) (r : Nat)
    (B : Fin n → Prop) (P I : Fin 5) :=
  ∃ us a vs, ys = us++a::vs ∧ r ≤ a.1.val ∧ high r c us = [] ∧
    Eligible B (fun _ => True) c us P I
structure Mixed (c : Board n 5) (ys : List (Move n 5)) (r : Nat)
    (B : Fin n → Prop) (P Q I : Fin 5) : Prop where
  ne : P ≠ Q
  out : Outside P Q I
  legal : LegalPath c ys
  all : ∀ i, Visits ys i
  off : Avoids Q (word c ys)
  locked : Avoids I (high r c ys)
  tower : ∀ i : Fin n, i.val < r → ¬B i → c i = P
  low : ∀ i : Fin n, B i → i.val < r
  extraAway : ∀ i, B i → c i ≠ P
  event : FirstEvent c ys r B P I
def credit (t b : Nat) := min (2^(t+1)*b) (2^(t+2)-1)
def MixedPrice : Prop :=
  ∀ {n r : Nat} {c : Board n 5} {ys : List (Move n 5)} {B : Fin n → Prop} {P Q I : Fin 5},
    Mixed c ys r B P Q I → ∀ t : Nat, Repay t (n-count B) (credit t (count B)) (word c ys)
theorem first_empty (big : r < n) (all : ∀ i, Visits ys i) :
    FirstEvent c ys r (fun _ => False) P I := by
  obtain ⟨us,a,vs,eq,ge,off⟩ := firstHigh r ys ⟨⟨r,big⟩,Nat.le_refl _,all _⟩
  exact ⟨us,a,vs,eq,ge,high_idle _ _ _ off,fun _ _ => trivial,
    by rw [count_none]; omega,fun _ bad => False.elim bad⟩
theorem RightData.onP (h : RightData t c xs ys P Q f g) (i : Fin n)
    (lo : i.val < f.val) (right : ¬ Visits xs i) : c i = P := by
  apply Classical.byContradiction
  intro ne
  have := h.firstR i ⟨right,ne⟩
  have := h.order
  omega
theorem OrderedArms.onP (h : OrderedArms t c xs ys P Q f g) (i : Fin n)
    (lo : i.val < f.val) (right : ¬ Visits xs i) : c i = P :=
  h.data.onP i lo right
theorem Focus.eligible {zs : List (Move (ranks S).length 5)} {X : Fin n → Prop}
    (u : Focus S (ranks S).get c us zs) (inside : ∀ i, B i → S i)
    (eligible : Eligible B X c us P I) :
    Eligible (B ∘ (ranks S).get) (fun _ => True) (c ∘ (ranks S).get) zs P I := by
  let F := (ranks S).get
  have ord := order_get _ (ranks_sorted S)
  have qual (i) (q : Qualifies c us P I (F i)) : Qualifies (c ∘ F) zs P I i := by
    rcases q with seen | neq
    · exact .inl ((u.obs i P).mp seen)
    · right; rw [u.last]; exact neq
  refine ⟨fun _ _ => trivial,by rw [count_focus inside]; exact eligible.size,?_⟩
  intro i bi
  rcases eligible.good (F i) bi with q | ⟨j,bj,lt,q⟩
  · exact .inl (qual i q)
  · obtain ⟨k,rfl⟩ := (members S _).mp (inside j bj)
    refine .inr ⟨k,bj,?_,qual k q⟩
    have le := ord k i
    unfold F at lt
    by_cases e : i = k
    · subst k; omega
    · omega
theorem MixedPrice.large_right (proof : MixedPrice) (h : RightData t c xs ys P Q f g)
    (big : ∃ i, Shared xs ys i ∧ f < i) :
    Strong t (count (fun i => ¬Visits xs i)) (word c ys) := by
  obtain ⟨i,si,fi⟩ := big
  let S := fun j => ¬Visits xs j ∨ j = i
  have sz : (ranks S).length = count (fun j => ¬Visits xs j)+1 := by
    change count S = _
    rw [← count_one i]
    exact count_add (fun j miss eq => miss ((show j=i from eq).symm ▸ si.1))
  obtain ⟨zs,z⟩ := focusRanks S h.right
  obtain ⟨r,hr,cut⟩ := rankCut S f.val ⟨i,.inr rfl,by omega⟩
  have all (j) : Visits zs j := by
    have mem : S ((ranks S).get j) := (members _ _).mpr ⟨j,rfl⟩
    exact z.hit j (mem.elim (h.cover _).resolve_left (fun eq => eq.symm ▸ si.2))
  have mix : Mixed (c ∘ (ranks S).get) zs r (fun _ => False) P Q (c f) := by
    have off := locked f (Nat.le_refl _) _ _ h.right h.outerL.1
    refine ⟨h.ne,h.leftOut,z.legal,all,h.offR.sub z.letters,
      off.sub (z.upper _ _ (fun j ge => (cut j).mp ge)),?_,fun _ bad => False.elim bad,fun _ bad => False.elim bad,
      first_empty hr all⟩
    intro j lo _
    have lt := Nat.lt_of_not_le (mt (cut j).mpr (Nat.not_le_of_lt lo))
    have mem : S ((ranks S).get j) := (members _ _).mpr ⟨j,rfl⟩
    exact h.onP _ lt (mem.resolve_right (fun e => by omega))
  have pay := proof mix t
  rw [count_none,Nat.sub_zero,credit,Nat.mul_zero,Nat.zero_min] at pay
  unfold Repay at pay
  have result := pay.mono z.letters
  rw [sz,Nat.mul_add _ _ 1,Nat.mul_one] at result
  exact result.weaken (by omega)
theorem MixedPrice.large (proof : MixedPrice) (h : OrderedArms t c xs ys P Q f g)
    (big : ∃ i, Shared xs ys i ∧ f < i) :
    Strong t (count (fun i => ¬Visits xs i)) (word c ys) :=
  proof.large_right h.data big
theorem MixedPrice.small_right (proof : MixedPrice) (h : RightData t c xs ys P Q f g)
    (small : ∀ i, Shared xs ys i → i < f)
    (H : Nat) (cost : GatheringCost c xs ys P Q (c f) H)
    (short : H < 2^(count (Shared xs ys))) :
    Repay t (count (fun i => ¬Visits xs i)) H (word c ys) := by
  have fg := h.order
  obtain ⟨us,a,vs,eq,highA,prior⟩ := firstHigh f.val ys
    ⟨g,by omega,(h.cover g).resolve_left h.outerR.1⟩
  obtain ⟨B,eligible,budget⟩ := h.recover small eq cost short
  let S := fun i => ¬Visits xs i ∨ B i
  let F := (ranks S).get
  have inside (i) (hi : B i) : S i := .inr hi
  have extra (i) (hi : B i) : i < f := small i (eligible.sub _ hi)
  have sz : (ranks S).length = count (fun j => ¬Visits xs j)+count B :=
    count_add (fun i miss bi => miss (eligible.sub i bi).1)
  have keep : S a.1 := by
    left
    intro va
    have vy : Visits ys a.1 := by
      rw [eq,visits_append]; exact .inr ⟨a,List.mem_cons_self,rfl⟩
    have := small _ ⟨va,vy⟩
    omega
  obtain ⟨r,_,cut⟩ := rankCut S f.val ⟨_,keep,highA⟩
  have leg := h.right
  rw [eq] at leg
  obtain ⟨ls,b,rs,head,first,full⟩ := focusAt (order_get _ (ranks_sorted S)) (members S) leg keep
  rw [← eq] at full
  have mix : Mixed (c ∘ F) (ls++b::rs) r (B ∘ F) P Q (c f) := by
    have off := locked f (Nat.le_refl _) _ _ h.right h.outerL.1
    refine ⟨h.ne,h.leftOut,full.legal,?_,h.offR.sub full.letters,
      off.sub (full.upper _ _ (fun j ge => (cut j).mp ge)),?_,?_,
      fun j bj => h.startL (eligible.sub (F j) bj).1,?_⟩
    · intro j
      have mem : S (F j) := (members S _).mpr ⟨j,rfl⟩
      exact full.hit j (mem.elim (h.cover _).resolve_left (fun bi => (eligible.sub _ bi).2))
    · intro j lo notB
      have mem : S (F j) := (members S _).mpr ⟨j,rfl⟩
      exact h.onP _ (Nat.lt_of_not_le (mt (cut j).mpr (Nat.not_le_of_lt lo)))
        (mem.resolve_right notB)
    · intro j bj
      have lt := extra _ bj
      exact Nat.lt_of_not_le (fun ge => (Nat.not_le_of_lt lt) ((cut j).mp ge))
    · refine ⟨ls,b,rs,rfl,(cut b.1).mpr (by rwa [head]),?_,first.eligible inside eligible⟩
      have sub := first.upper f.val r (fun j ge => (cut j).mp ge)
      rw [high_idle _ _ _ prior] at sub
      exact List.sublist_nil.mp sub
  have pay := proof mix t
  unfold F at pay
  rw [count_focus inside] at pay
  have size : (ranks S).length - count B = count (fun j => ¬Visits xs j) := by omega
  rw [size] at pay
  have residues : work S ys + work (Remainder (Shared xs ys) B) ys = ys.length := by
    apply work_split
    · intro i hi r
      exact hi.elim (fun no => no r.1.1) r.2
    · intro i vi
      by_cases b : B i
      · exact .inl (.inr b)
      by_cases v : Visits xs i
      · exact .inr ⟨⟨v,vi⟩,b⟩
      · exact .inl (.inl v)
  have cap : H < 2^(t+2) :=
    Nat.lt_of_lt_of_le short (Nat.pow_le_pow_right (by decide) h.few)
  apply Score.sub pay full.letters
  rw [length_word,length_word,full.len,credit]
  omega
theorem MixedPrice.small (proof : MixedPrice) (h : OrderedArms t c xs ys P Q f g)
    (small : ∀ i, Shared xs ys i → i < f)
    (H : Nat) (cost : GatheringCost c xs ys P Q (c f) H)
    (short : H < 2^(count (Shared xs ys))) :
    Repay t (count (fun i => ¬Visits xs i)) H (word c ys) :=
  proof.small_right h.data small H cost short
theorem MixedPrice.rightPrice (proof : MixedPrice) : RightPrice := by
  intro t n c xs ys P Q f g h
  exact ⟨proof.large h,proof.small h⟩
end Hanoi.Replay

namespace Hanoi.Replay
open Essential IntervalBound GrosuCut
variable {n p t k s b a : Nat} {P Q I : Fin 5} {W V : Word 5}
theorem threeOnFive (t : Nat) (play : Plays k V) (qi : Q ≠ I)
    (offQ : Avoids Q V) (offI : Avoids I V) :
    Score (2^(t+1)) V (2*2^(t+1)*k) (2^(t+1)*(t+4)) := by
  have h := freeThreeOff t (play.omit offQ) (offQ.mapOmit offI qi)
  have lift := h.map (liftPeg Q) (fun _ _ => lift_inj _)
  obtain ⟨c,xs,lx,all,rfl⟩ := play
  rw [offQ.restore] at lift
  exact lift
theorem line_price {d L : Nat} (hb : b ≤ n) (enough : 2*n ≤ a+s+2*k+b)
    (cleared : 2^(t+1)*a+d ≤ L + 2^(t+1)*(tri (t+1)+1)) :
    2*2^(t+1)*(n-b) + credit t b + 1 + (2^(t+1)*(t+4)+d) ≤
      L + 2^(t+1)*s + 2*2^(t+1)*k + (towerCharge t + 2*2^(t+1)) := by
  have hi := Nat.mul_le_mul_left (2^(t+1)) enough
  have e := congrArg (fun x => 2^(t+1)*x) (Nat.sub_add_cancel hb)
  have cap : credit t b ≤ 2^(t+1)*b := Nat.min_le_left _ _
  rw [towerCharge,tri_succ (t+1)]
  have prod (x : Nat) : 2^(t+1)*(2*x) = 2*(2^(t+1)*x) := by ac_rfl
  simp only [Nat.mul_add,Nat.mul_assoc,Nat.mul_one,prod] at e hi cleared ⊢
  omega
theorem reinsertScore {L D : Nat} (hs : s ≤ n) (c : Board n p) (xs : List (Move n p))
    (leg : LegalPath c xs) (all : Covers s xs)
    (score : Score (2^(t+1)) (high s c xs) L D) :
    Score (2^(t+1)) (word c xs) (L+2^(t+1)*s) D := by
  obtain ⟨m,e⟩ := Nat.exists_eq_add_of_le hs
  subst n
  obtain ⟨j,U,play,sub,pay⟩ := score
  obtain ⟨V,hv,inc,len⟩ := reinsert s _ _ leg all sub play
  exact ⟨_,V,hv,inc,by rw [length_word,Nat.mul_add]; omega⟩
theorem mixed_line {d : Nat} (c : Board n 5) (xs ys : List (Move n 5))
    (leg : LegalPath c (xs++ys)) (hs : s ≤ n) (all : Covers s ys)
    (hb : b ≤ n) (enough : 2*n ≤ a+s+2*k+b)
    (cleared : 2^(t+1)*a+d ≤ xs.length + 2^(t+1)*(tri (t+1)+1))
    (upper : Score (2^(t+1)) (high s (run c xs) ys) (2*2^(t+1)*k) (2^(t+1)*(t+4)+d)) :
    Repay t (n-b) (credit t b) (word c (xs++ys)) := by
  have add := reinsertScore hs _ _ ((legalPath_append ..).mp leg).2 all upper
  rw [word_append]
  apply Score.sub add (List.sublist_append_right ..)
  simp only [List.length_append,length_word]
  have pay := line_price hb enough cleared
  omega
theorem count_lt (hs : s ≤ n) : count (fun i : Fin n => i.val < s) = s := by
  induction s with
  | zero =>
    exact (count_congr (B := fun _ => False) (fun _ => by simp)).trans (count_none n)
  | succ s ih =>
    let j : Fin n := ⟨s,hs⟩
    rw [← count_remove (i := j) (A := fun i => i.val < s+1) (by simp [j])]
    have eq : count (fun i : Fin n => i.val < s+1 ∧ i ≠ j) =
        count (fun i : Fin n => i.val < s) :=
      count_congr (fun i => by simp [Fin.ext_iff,j]; omega)
    rw [eq,ih (by omega)]
theorem count_le (B : Fin n → Prop) : count B ≤ n := by
  have := count_compl B; omega
theorem count_single {A : Fin n → Prop} {i : Fin n} (hi : A i) (only : ∀ j, A j → j = i) :
    count A = 1 := by
  rw [← count_one i]
  exact count_congr (fun j => ⟨only j,fun e => e.symm ▸ hi⟩)
theorem count_zero {A : Fin n → Prop} (none : ∀ i, ¬ A i) : count A = 0 :=
  (count_congr (B := fun _ => False) (fun i => by simp [none i])).trans (count_none _)
theorem count_union_disjoint {A B C : Fin n → Prop} (eq : ∀ i, A i ↔ B i ∨ C i)
    (apart : ∀ i, B i → C i → False) : count A = count B + count C :=
  (count_congr eq).trans (count_add apart)
theorem count_at_least_two {A : Fin n → Prop} {i j : Fin n} (ai : A i) (aj : A j)
    (ne : i ≠ j) : 2 ≤ count A := by
  have pos : 0 < count (fun d => A d ∧ d ≠ j) :=
    List.length_pos_of_mem (mem_ranks.mpr ⟨ai,ne⟩)
  have := count_remove aj
  omega
theorem count_exhausted {A : Fin n → Prop} {i j : Fin n} (hi : A i) (hj : A j)
    (ne : i ≠ j) (small : count A ≤ 2) (d) (hd : A d) : d = i ∨ d = j := by
  by_cases eq : d = j
  · exact .inr eq
  left
  apply Classical.byContradiction
  intro bad
  have two := count_at_least_two (A := fun k => A k ∧ k ≠ j) ⟨hd,eq⟩ ⟨hi,ne⟩ bad
  have := count_remove hj
  omega
def Ordinary (B : Fin n → Prop) (s : Nat) (i : Fin n) := i.val < s ∧ ¬B i
def Retain (B C : Fin n → Prop) (s : Nat) (i : Fin n) := s ≤ i.val ∧ (¬B i ∨ C i)
theorem retain_size {B C : Fin n → Prop} (hs : s ≤ n)
    (small : count B ≤ 2)
    (good : ∀ i, B i → C i ∨ ∃ j, B j ∧ i < j ∧ C j) :
    2*n ≤ count (Ordinary B s) + s + 2*count (Retain B C s) + count B := by
  let E := fun i : Fin n => i.val < s ∧ B i
  let T := fun i : Fin n => s ≤ i.val ∧ B i
  let D := fun i : Fin n => s ≤ i.val ∧ B i ∧ ¬C i
  have sum := count_union_disjoint (A := B) (B := E) (C := T)
    (fun i => by unfold E T; by_cases b : B i <;> simp [b] <;> omega)
    (fun i l h => Nat.not_lt_of_ge h.1 l.1)
  have lo := count_union_disjoint (A := fun i : Fin n => i.val < s) (B := Ordinary B s) (C := E)
    (fun i => by unfold Ordinary E; by_cases b : B i <;> simp [b])
    (fun _ l h => l.2 h.2)
  have hi := count_union_disjoint (A := fun i : Fin n => ¬ i.val < s) (B := Retain B C s) (C := D)
    (fun i => by unfold Retain D; by_cases b : B i <;> by_cases c : C i <;> simp [b,c])
    (fun _ l h => l.2.elim (fun ne => ne h.2.1) (fun e => h.2.2 e))
  have total := count_compl (fun i : Fin n => i.val < s)
  have size := count_lt hs
  suffices extra : 2*count D ≤ count T by omega
  by_cases ex : ∃ i, D i
  · obtain ⟨i,ge,bi,bad⟩ := ex
    obtain ⟨j,bj,lt,cj⟩ := (good i bi).resolve_left bad
    have top : T j := ⟨by omega,bj⟩
    have two := count_at_least_two (A := T) ⟨ge,bi⟩ top (by omega)
    have single := count_single (A := D) (i := i) ⟨ge,bi,bad⟩ (by
      intro d hd
      exact (count_exhausted bi bj (by omega) small d hd.2.1).resolve_right
        (fun eq => hd.2.2 (eq.symm ▸ cj)))
    omega
  · rw [count_zero (A := D) (fun i v => ex ⟨i,v⟩)]; omega
open FrameLevels
theorem work_le {A : Fin n → Prop} (xs : List (Move n p)) : work A xs ≤ xs.length :=
  List.countP_le_length
theorem work_gap {A : Fin n → Prop} {xs : List (Move n p)} {i : Fin n}
    (seen : Visits xs i) (no : ¬A i) : work A xs + 1 ≤ xs.length := by
  obtain ⟨m,hm,eq⟩ := seen
  obtain ⟨ls,rs,rfl⟩ := List.append_of_mem hm
  rw [work_append,List.length_append,List.length_cons]
  have u := work_le (A := A) ls
  have v := work_le (A := A) rs
  have skip : work A (m::rs) = work A rs := by simp [work,List.countP_cons,eq,no]
  omega
theorem off_after {c : Board n 5} {xs : List (Move n 5)} (off : Avoids Q (word c xs))
    (i : Fin n) (ne : c i ≠ Q) : run c xs i ≠ Q :=
  fun eq => off.stays ne ⟨_,[],by simp,eq⟩
theorem clearPrice (t : Nat) {c : Board n 5} {xs : List (Move n 5)}
    (leg : LegalPath c xs) (off : Avoids Q (word c xs)) (A : Fin n → Prop)
    (pq : P ≠ Q) {D : Fin 5} (dq : D ≠ Q) (pd : P ≠ D)
    (init : ∀ i, A i → c i = P) (endAt : ∀ i, A i → run c xs i ≠ P ∧ run c xs i ≠ D) :
    2^(t+1)*(count A+1) ≤ work A xs + 2^(t+1)*(tri (t+1)+1) := by
  let f := (ranks A).get
  have mem i : A (f i) := (members _ _).mpr ⟨i,rfl⟩
  obtain ⟨ys,h⟩ := focusRanks A leg
  have initY i : c (f i) = P := init _ (mem i)
  obtain ⟨zs,lz,last,letters,_⟩ := shrink _ _ h.legal (off.sub h.letters)
    (fun i => by change c (f i) ≠ Q; rwa [initY])
  have len := congrArg List.length letters
  rw [List.length_map,length_word,length_word,h.len] at len
  rw [h.last] at last
  have start : omitPeg Q ∘ c ∘ f = fun _ => omitPeg Q P := by
    funext i; simp [initY]
  change LegalPath (omitPeg Q ∘ c ∘ f) zs at lz
  change run (omitPeg Q ∘ c ∘ f) zs = omitPeg Q ∘ run c xs ∘ f at last
  rw [start] at lz last
  have path : EvacuationLength (count A) (omitPeg Q P) (omitPeg Q D) (work A xs) := by
    refine ⟨zs,lz,?_,len⟩
    unfold count
    rw [last]
    intro i
    have e := endAt _ (mem i)
    have safe := off_after off (f i) (by rwa [initY])
    exact ⟨fun h => e.1 (omit_inj safe pq h),fun h => e.2 (omit_inj safe dq h)⟩
  have paid := tower_bound_at_evacuation (fun e => pd (omit_inj pq dq e)) path (four_tower _)
  have line := four_support (t+2) (count A+1)
  rw [costFour_succ,tri_succ (t+1),Nat.pow_succ 2 (t+1),Nat.mul_comm (2^(t+1)) 2,
    Nat.mul_comm (t+1) (2*2^(t+1))] at line
  simp only [Nat.mul_assoc,Nat.mul_add,Nat.mul_one] at line ⊢
  omega
theorem ordinary_step (B : Fin n → Prop) (d : Fin n) :
    count (Ordinary B (d.val+1)) ≤ count (Ordinary B d.val) + 1 := by
  by_cases b : B d
  · have eq : count (Ordinary B (d.val+1)) = count (Ordinary B d.val) := by
      apply count_congr
      intro i
      unfold Ordinary
      by_cases e : i = d
      · simp [e,b]
      · have same : i.val < d.val+1 ↔ i.val < d.val := by omega
        rw [same]
    omega
  · have eq := count_remove (A := Ordinary B (d.val+1)) (i := d) ⟨by omega,b⟩
    have same : count (fun i => Ordinary B (d.val+1) i ∧ i ≠ d) = count (Ordinary B d.val) := by
      apply count_congr
      intro i
      unfold Ordinary
      by_cases e : i = d
      · simp [e]
      · rw [show i.val < d.val+1 ↔ i.val < d.val by omega]; simp [e]
    omega
end Hanoi.Replay

namespace Hanoi.Replay
open Essential
variable {n r s : Nat} {P Q I : Fin 5} {c : Board n 5}
  {xs ys : List (Move n 5)} {B : Fin n → Prop}
theorem Avoids.parts {p : Nat} {A : Fin p} {U V : Word p} (h : Avoids A (U++V)) :
    Avoids A U ∧ Avoids A V := ⟨h.sub (List.sublist_append_left ..),h.sub (List.sublist_append_right ..)⟩
theorem avoids_pieces (h : Avoids I (high r c xs))
    (lo : ∀ i : Fin n, i.val < r → ¬AtPeg c xs i I) : Avoids I (word c xs) := by
  induction xs generalizing c with
  | nil => simp [word,Avoids]
  | cons a xs ih =>
    have low (i : Fin n) (hi : i.val < r) : ¬AtPeg (place c a.1 a.2) xs i I :=
      fun v => lo i hi (atPeg_cons.mpr (.inr v))
    rw [word]
    simp only [high] at h
    split at h
    · rename_i lt
      have u : c a.1 ≠ I := fun e => lo _ lt (atPeg_cons.mpr (.inl e))
      have v : a.2 ≠ I := fun e => low _ lt ⟨[],xs,rfl,by simp [place,run,e]⟩
      exact (Avoids.single u v).append (ih h low)
    · have e := h.step
      exact (Avoids.single e.1.1 e.1.2).append (ih e.2 low)
theorem Focus.off {S : Fin n → Prop} {zs : List (Move (ranks S).length 5)}
    (u : Focus S (ranks S).get c xs zs) (h : Avoids I (high r c xs))
    (lo : ∀ i : Fin n, S i → i.val < r → ¬AtPeg c xs i I) :
    Avoids I (word (c ∘ (ranks S).get) zs) := by
  have miss (j) (lt : ((ranks S).get j).val < r) :
      ¬AtPeg (c ∘ (ranks S).get) zs j I :=
    fun v => lo _ ((members S _).mpr ⟨j,rfl⟩) lt ((u.obs j I).mpr v)
  by_cases ex : ∃ i : Fin n, S i ∧ r ≤ i.val
  · obtain ⟨k,_,eq⟩ := rankCut _ _ ex
    exact avoids_pieces (h.sub (u.upper r k (fun i => (eq i).mp)))
      (fun i lt => miss i (Nat.lt_of_not_le (mt (eq i).mpr (Nat.not_le_of_lt lt))))
  · apply avoids_pieces (r := (ranks S).length)
    · rw [high_empty (Nat.le_refl _)]; simp [Avoids]
    · exact fun i _ => miss i (Nat.lt_of_not_le
        (fun le => ex ⟨_,(members S _).mpr ⟨i,rfl⟩,le⟩))
theorem high_nonempty (h : Avoids I (high r c xs)) (i : Fin n) (ge : r ≤ i.val)
    (vi : Visits xs i) : c i ≠ I ∧ high r c xs ≠ [] := by
  refine ⟨?_,fun eq => high_nil eq i ge vi⟩
  induction xs generalizing c with
  | nil => simp [Visits] at vi
  | cons a xs ih =>
    simp only [high] at h
    by_cases e : i = a.1
    · subst i; rw [if_neg (Nat.not_lt_of_le ge)] at h; exact h.step.1.1
    · have tail : Avoids I (high r (place c a.1 a.2) xs) := by
        split at h
        · exact h
        · exact h.step.2
      simpa [place,e] using ih tail (((visits_cons ..).mp vi).resolve_left (Ne.symm e))
theorem only_one_high (leg : LegalPath c xs)
    (qi : Q ≠ I) (pq : P ≠ Q) (pi : P ≠ I)
    (offQ : Avoids Q (high r c xs)) (offI : Avoids I (high r c xs))
    (offP : Avoids P (high r c xs))
    {j k : Fin n} (gj : r ≤ j.val) (gk : r ≤ k.val)
    (vj : Visits xs j) (vk : Visits xs k) : j = k := by
  obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil _ (high_nonempty offQ j gj vj).2
  have eq := offQ _ he
  have ei := offI _ he
  have ep := offP _ he
  have lt := proper _ _ leg _ ((high_sub _ _ _).subset he)
  have cover {a} (aq : a ≠ Q) (ai : a ≠ I) (ap : a ≠ P) : a = e.1 ∨ a = e.2 :=
    fiveCover eq.1 ei.1 (Fin.ne_of_lt lt) ep.1 qi eq.2.symm pq.symm ei.2.symm pi.symm ep.2 aq ai ap
  have one : OneEdge e.1 e.2 (high r c xs) := by
    rintro ⟨a,b⟩ h
    have ab : a < b := proper _ _ leg _ ((high_sub _ _ _).subset h)
    have ha : a = e.1 ∨ a = e.2 := cover (offQ _ h).1 (offI _ h).1 (offP _ h).1
    have hb : b = e.1 ∨ b = e.2 := cover (offQ _ h).2 (offI _ h).2 (offP _ h).2
    unfold edge; rw [if_pos lt]; congr 1 <;> omega
  by_cases a : j < k
  · exact False.elim (one.blocks leg gj a (one.starts gj vj) vk)
  by_cases b : k < j
  · exact False.elim (one.blocks leg gk b (one.starts gk vk) vj)
  omega
def TwoHigh (r : Nat) (xs : List (Move n 5)) : Prop :=
  ∃ j k : Fin n, r ≤ j.val ∧ r ≤ k.val ∧ j ≠ k ∧ Visits xs j ∧ Visits xs k
theorem active_outside (leg : LegalPath c xs) (qi : Q ≠ I)
    (offQ : Avoids Q (word c xs)) (offI : Avoids I (high r c xs)) (two : TwoHigh r xs)
    {i : Fin n} (low : i.val < r) (iq : c i ≠ Q) (ii : c i ≠ I) : Visits xs i := by
  apply Classical.byContradiction
  intro fixed
  obtain ⟨j,k,gj,gk,ne,vj,vk⟩ := two
  exact ne (only_one_high leg qi iq ii (offQ.sub (high_sub ..)) offI
    (locked i (Nat.le_of_lt low) c xs leg fixed) gj gk vj vk)
theorem two_of_all (big : r+2 ≤ n) (all : ∀ i : Fin n, r ≤ i.val → Visits xs i) :
    TwoHigh r xs :=
  ⟨⟨r,by omega⟩,⟨r+1,by omega⟩,Nat.le_refl _,by simp,by simp,all _ (Nat.le_refl _),all _ (by simp)⟩
theorem upperEarly (t : Nat) (S : Fin n → Prop) (above : ∀ i : Fin n, S i → s ≤ i.val)
    (leg : LegalPath c xs) (seen : ∀ i, S i → Visits xs i)
    (qi : Q ≠ I) (offQ : Avoids Q (word c xs)) (offI : Avoids I (high r c xs))
    (lo : ∀ i : Fin n, S i → i.val < r → ¬AtPeg c xs i I) :
    Score (2^(t+1)) (high s c xs) (2*2^(t+1)*count S) (2^(t+1)*(t+4)+0) := by
  obtain ⟨as,h⟩ := focusRanks S leg
  have all i := h.hit i (seen _ ((members _ _).mpr ⟨i,rfl⟩))
  have inc := h.upper s 0 (fun i _ => above _ ((members _ _).mpr ⟨i,rfl⟩))
  rw [high_zero] at inc
  exact (threeOnFive t ⟨_,_,h.legal,all,rfl⟩ qi (offQ.sub h.letters) (h.off offI lo)).mono inc
end Hanoi.Replay

namespace Hanoi.Replay
open Essential IntervalBound GrosuCut
variable {n r t : Nat} {c : Board n 5} {us vs xs ys : List (Move n 5)}
  {a : Move n 5} {P Q I : Fin 5} {B : Fin n → Prop}
structure Stage (c : Board n 5) (us : List (Move n 5)) (a : Move n 5) (vs : List (Move n 5))
    (r : Nat) (B : Fin n → Prop) (P Q I : Fin 5) : Prop extends Mixed c (us++a::vs) r B P Q I where
  highA : r ≤ a.1.val
  prior : high r c us = []
  elig : Eligible B (fun _ => True) c us P I
def Touch (u : Board n 5) (a : Move n 5) (P : Fin 5) := u a.1 = P ∨ a.2 = P
theorem departure {i : Fin n} (init : c i = P) (final : run c xs i ≠ P) :
    ∃ ls D rs, xs = ls++(i,D)::rs ∧ (∀ m ∈ ls, m.1 ≠ i) ∧ run c ls i = P := by
  have seen : Visits xs i := by
    apply Classical.byContradiction
    intro no
    exact final ((run_stationary _ _ _ (fun a ha e => no ⟨a,ha,e⟩)).trans init)
  obtain ⟨ls,D,rs,eq,idle⟩ := first_disk_move _ _ seen
  exact ⟨ls,D,rs,eq,idle,(run_stationary _ _ _ idle).trans init⟩
theorem cleanSuffix (mix : Mixed c (xs++ys) r B P Q I) :
    LegalPath (run c xs) ys ∧ Avoids Q (word (run c xs) ys) ∧
    (∀ i, run c xs i ≠ Q) ∧ Avoids I (high r (run c xs) ys) := by
  have q := mix.off
  have l := mix.locked
  rw [word_append] at q
  rw [high_append] at l
  exact ⟨((legalPath_append ..).mp mix.legal).2,q.parts.2,
    fun i => off_after q.parts.1 i (mix.off.start (mix.all i)),l.parts.2⟩
namespace Stage
variable (h : Stage c us a vs r B P Q I)
include h
theorem highSeen (i : Fin n) (ge : r ≤ i.val) : Visits (a::vs) i :=
  ((visits_append ..).mp (h.all i)).resolve_left (high_nil h.prior i ge)
theorem touches (q : Fin n) (low : q.val < r)
    (away : run c us q ≠ I) (ap : run c us q ≠ P) : Touch (run c us) a P := by
  obtain ⟨leg,off,qoff,lock⟩ := cleanSuffix h.toMixed
  have lt : q < a.1 := Nat.lt_of_lt_of_le low h.highA
  have b := leg.1.2 q lt
  have diff : run c us a.1 ≠ a.2 := leg.1.1
  rw [word] at off
  rw [high,if_neg (Nat.not_lt_of_le h.highA)] at lock
  have z : run c us a.1 ≠ Q ∧ a.2 ≠ Q := off.step.1
  have y : run c us a.1 ≠ I ∧ a.2 ≠ I := lock.step.1
  exact (fiveCover z.1 y.1 diff b.1.symm h.out.2.symm z.2.symm (qoff q).symm
    y.2.symm away.symm b.2.symm h.ne h.out.1.symm ap.symm).imp Eq.symm Eq.symm
theorem retained {s : Nat}
    (miss : ∀ i : Fin n, s ≤ i.val → i.val < r →
      ¬((¬B i ∨ Qualifies c us P I i) ∧ AtPeg (run c us) (a::vs) i I))
    (big : r+2 ≤ n) :
    (∀ i, Retain B (Qualifies c us P I) s i → Visits (a::vs) i) ∧
    ∀ i : Fin n, Retain B (Qualifies c us P I) s i → i.val < r →
      ¬AtPeg (run c us) (a::vs) i I := by
  have avoid (i) (sel : Retain B (Qualifies c us P I) s i) (lo : i.val < r)
      (atI : AtPeg (run c us) (a::vs) i I) := miss i sel.1 lo ⟨sel.2,atI⟩
  refine ⟨?_,avoid⟩
  intro i hi
  by_cases lt : i.val < r
  · obtain ⟨leg,off,init,lock⟩ := cleanSuffix h.toMixed
    exact active_outside leg h.out.2.symm off lock (two_of_all big h.highSeen)
      lt (init i) (fun e => avoid i hi lt ⟨[],_,rfl,e⟩)
  · exact h.highSeen i (Nat.le_of_not_gt lt)
theorem early (t : Nat) {s : Nat} (hs : s ≤ n) (big : r+2 ≤ n)
    (miss : ∀ i : Fin n, s ≤ i.val → i.val < r →
      ¬((¬B i ∨ Qualifies c us P I i) ∧ AtPeg (run c us) (a::vs) i I))
    (ls ds : List (Move n 5)) (split : us = ls++ds)
    (all : Covers s (ds++(a::vs)))
    (pay : 2^(t+1)*count (Ordinary B s) ≤ ls.length + 2^(t+1)*(tri (t+1)+1)) :
    Repay t (n-count B) (credit t (count B)) (word c (us++a::vs)) := by
  obtain ⟨leg,off,_,lock⟩ := cleanSuffix h.toMixed
  obtain ⟨seen,safe⟩ := h.retained miss big
  have upper := upperEarly (s := s) t _ (fun _ sel => sel.1) leg seen h.out.2.symm off lock safe
  have size := retain_size hs h.elig.size h.elig.good
  have lx := h.legal
  rw [split,run_append] at upper
  rw [split] at size
  rw [split,List.append_assoc] at lx ⊢
  apply mixed_line (d := 0) _ _ _ lx hs all (count_le _) size pay
  rw [high_append]
  exact upper.mono (List.sublist_append_right ..)
end Stage
end Hanoi.Replay

namespace Hanoi.Replay
open Essential IntervalBound
variable {n p r t : Nat} {c : Board n 5} {P Q I D : Fin 5}
  {xs ys us vs : List (Move n 5)} {a : Move n 5} {B : Fin n → Prop}
def liftMoves (xs : List (Move n p)) : List (Move (n+1) p) :=
  xs.map (fun a => (a.1.castSucc,a.2))
theorem liftPath {c : Board n p} {xs : List (Move n p)} (A : Fin p) (leg : LegalPath c xs) :
    LegalPath (withBase c A) (liftMoves xs) ∧
    run (withBase c A) (liftMoves xs) = withBase (run c xs) A ∧
    word (withBase c A) (liftMoves xs) = word c xs ∧
    (∀ r, high r (withBase c A) (liftMoves xs) = high r c xs) ∧
    ∀ i : Fin n, Visits xs i → Visits (liftMoves xs) i.castSucc := by
  induction xs generalizing c with
  | nil => exact ⟨trivial,rfl,rfl,fun _ => rfl,fun _ v => by simp [Visits] at v⟩
  | cons a xs ih =>
    obtain ⟨i,d⟩ := a
    have e : place (withBase c A) i.castSucc d = withBase (place c i d) A := by
      funext j
      induction j using Fin.lastCases with
      | last => simp [withBase,place,Fin.ne_of_gt (Fin.castSucc_lt_last i)]
      | cast j => simp [withBase,place,Fin.castSucc_inj]
    have step : Legal (withBase c A) (i.castSucc,d) := by
      refine ⟨by simpa [withBase] using leg.1.1,?_⟩
      intro j lt
      induction j using Fin.lastCases with
      | last => have := Fin.le_last i.castSucc; change Fin.last n < i.castSucc at lt; omega
      | cast j => simpa [withBase] using leg.1.2 j lt
    obtain ⟨ly,last,w,hi,v⟩ := ih leg.2
    rw [show liftMoves ((i,d)::xs) = (i.castSucc,d)::liftMoves xs from rfl]
    refine ⟨⟨step,by rwa [e]⟩,?_,?_,?_,?_⟩
    · simp only [run,e,last]
    · simp only [word,e,w]; simp [withBase]
    · intro r
      simp only [high,e,hi]; simp [withBase]
    · intro j h
      rw [visits_cons] at h ⊢
      exact h.imp (fun eq => congrArg Fin.castSucc eq) (v j)
theorem appendBase {U V : Fin p} {c : Board n p} {xs : List (Move n p)}
    (leg : LegalPath c xs) (ne : U ≠ V)
    (clear : ∀ i, run c xs i ≠ U ∧ run c xs i ≠ V) :
    LegalPath (withBase c U) (liftMoves xs ++ [(Fin.last n,V)]) ∧
    word (withBase c U) (liftMoves xs ++ [(Fin.last n,V)]) = word c xs ++ [edge U V] ∧
    ∀ r, r ≤ n → high r (withBase c U) (liftMoves xs ++ [(Fin.last n,V)]) =
      high r c xs ++ [edge U V] := by
  obtain ⟨lx,last,w,hi,_⟩ := liftPath U leg
  refine ⟨(legalPath_append ..).mpr ⟨lx,?_⟩,?_,?_⟩
  · rw [last]
    refine ⟨⟨by simpa [withBase] using ne,?_⟩,trivial⟩
    intro j lt
    induction j using Fin.lastCases with
    | last => exact False.elim ((Fin.lt_irrefl _) lt)
    | cast j => simpa [withBase] using clear j
  · rw [word_append,w,last]; simp [word,withBase]
  · intro r hr
    rw [high_append,hi,last]; simp [high,withBase,Nat.not_lt_of_le hr]
theorem endpoint (leg : LegalPath c [a]) (off : Avoids Q (word c [a])) (touch : Touch c a P) :
    ∃ D, P ≠ D ∧ D ≠ Q ∧ edge (c a.1) a.2 = edge P D ∧ ∀ i, i < a.1 → c i ≠ P ∧ c i ≠ D := by
  rw [word] at off
  rcases touch with e | e
  · subst P; exact ⟨_,leg.1.1,off.step.1.2,rfl,leg.1.2⟩
  · subst P; exact ⟨_,leg.1.1.symm,off.step.1.1,edge_symm ..,fun i lt => (leg.1.2 i lt).symm⟩
theorem count_ordinary {B : Fin n → Prop} (low : ∀ i : Fin n, B i → i.val < r)
    (hr : r ≤ n) : count (Ordinary B r) + count B = r := by
  apply Eq.trans _ (count_lt hr)
  rw [← count_add (fun i (h : Ordinary B r i) (b : B i) => h.2 b)]
  apply count_congr
  intro i; by_cases b : B i <;> simp [Ordinary,b]
  exact low i b
theorem touches_later (leg : LegalPath c xs) (qi : Q ≠ I) (pq : P ≠ Q) (pi : P ≠ I)
    (offQ : Avoids Q (word c xs)) (offI : Avoids I (high r c xs)) (two : TwoHigh r xs) :
    ∃ ls b rs, xs = ls++b::rs ∧ r ≤ b.1.val ∧ Touch (run c ls) b P := by
  have bad : ¬ Avoids P (high r c xs) := by
    intro offP
    obtain ⟨i,j,gi,gj,ne,vi,vj⟩ := two
    exact ne (only_one_high leg qi pq pi (offQ.sub (high_sub ..)) offI offP gi gj vi vj)
  clear leg offQ offI two
  induction xs generalizing c with
  | nil => exact False.elim (bad (by simp [high,Avoids]))
  | cons m ms ih =>
    by_cases hit : r ≤ m.1.val ∧ Touch c m P
    · exact ⟨[],m,ms,rfl,hit⟩
    have tail : ¬ Avoids P (high r (place c m.1 m.2) ms) := by
      intro ok
      apply bad
      simp only [high]
      split
      · exact ok
      · rename_i ge
        exact (Avoids.single (fun e => hit ⟨Nat.le_of_not_gt ge,.inl e⟩)
          (fun e => hit ⟨Nat.le_of_not_gt ge,.inr e⟩)).append ok
    obtain ⟨ls,b,rs,eq,ge,u⟩ := ih tail
    exact ⟨m::ls,b,rs,by simp [eq],ge,u⟩
end Hanoi.Replay

namespace Hanoi.Replay
open Essential
variable {n r k t : Nat} {c : Board n 5} {P Q I D : Fin 5}
  {xs ys us vs : List (Move n 5)} {a : Move n 5} {B : Fin n → Prop}
structure Observation (c : Board n 5) (xs ys : List (Move n 5)) (B : Fin n → Prop)
    (P Q I D : Fin 5) : Prop where
  ne : P ≠ Q
  out : Outside P Q I
  pd : P ≠ D
  dq : D ≠ Q
  legal : LegalPath c (xs++ys)
  off : Avoids Q (word c (xs++ys))
  tower : ∀ i, ¬B i → c i = P
  extraAway : ∀ i, B i → c i ≠ P
  middle : ∀ i, run c xs i = I ∨ run c xs i = P
  clear : ∀ i, run c (xs++ys) i ≠ P ∧ run c (xs++ys) i ≠ D
  size : count B ≤ 2
  eligible : ∀ i, B i → AtPeg c xs i P ∨ ∃ j, B j ∧ i < j ∧ AtPeg c xs j P
def ObservationPrice : Prop :=
  ∀ {n : Nat} {c : Board n 5} {xs ys : List (Move n 5)} {B : Fin n → Prop} {P Q I D : Fin 5},
    Observation c xs ys B P Q I D → ∀ t : Nat,
      Score (2^(t+1)) (word c (xs++ys) ++ [edge P D])
        (2*2^(t+1)*(n-count B+1) + 2^(t+1)*count B) (towerCharge t)
namespace Stage
variable (h : Stage c us a vs r B P Q I)
include h
theorem parked (nt : ¬Touch (run c us) a P) (i : Fin n) (lo : i.val < r) :
    run c us i = I ∨ run c us i = P := by
  apply Classical.or_iff_not_imp_left.mpr
  exact fun away => Classical.byContradiction (fun ap => nt (h.touches i lo away ap))
theorem visited (nt : ¬Touch (run c us) a P) {i : Fin n} (hi : B i)
    (qual : Qualifies c us P I i) : AtPeg c us i P := by
  rcases qual with v | off
  · exact v
  · exact ⟨us,[],by simp,(h.parked nt i (h.low i hi)).resolve_left off⟩
theorem observed (nt : ¬Touch (run c us) a P) (i : Fin n) (hi : B i) :
    AtPeg c us i P ∨ ∃ j, B j ∧ i < j ∧ AtPeg c us j P := by
  rcases h.elig.good i hi with q | ⟨j,hj,lt,q⟩
  · exact .inl (h.visited nt hi q)
  · exact .inr ⟨j,hj,lt,h.visited nt hj q⟩
theorem observe (proof : ObservationPrice) (t : Nat) (nt : ¬Touch (run c us) a P)
    (size : n = k+2) (le : k ≤ r) (lowB : ∀ i : Fin n, B i → i.val < k)
    (ls : List (Move n 5)) (b : Move n 5) (rs : List (Move n 5))
    (split : vs = ls++b::rs) (large : k ≤ b.1.val) (touch : Touch (run c (us++a::ls)) b P) :
    Repay t (n-count B) (credit t (count B)) (word c (us++a::vs)) := by
  let S := fun i : Fin n => i.val < k
  let F := (ranks S).get
  have short (i) : (F i).val < k := (members S _).mpr ⟨i,rfl⟩
  have len : (ranks S).length = k := count_lt (by omega)
  have sub : ∀ i, B i → S i := lowB
  have countB := count_focus sub
  have whole : us++a::vs = (us++a::ls)++b::rs := by simp [split]
  have path := h.legal
  have avoid := h.off
  rw [whole] at path avoid ⊢
  rw [word_append,word] at avoid
  have ⟨pre,tail⟩ := (legalPath_append ..).mp path
  obtain ⟨D,pd,dq,e,clear⟩ := endpoint (a := b) (c := run c (us++a::ls))
    ⟨tail.1,trivial⟩ (by rw [word]; exact Avoids.single avoid.parts.2.step.1.1 avoid.parts.2.step.1.2) touch
  have ⟨first,second⟩ := (legalPath_append ..).mp pre
  obtain ⟨as,u⟩ := focusRanks S first
  obtain ⟨bs,v⟩ := focusRanks S second
  have w := u.append v
  have obs : Observation (c ∘ F) as bs (B ∘ F) P Q I D := by
    refine ⟨h.ne,h.out,pd,dq,w.legal,avoid.parts.1.sub w.letters,?_,?_,?_,?_,?_,?_⟩
    · exact fun i no => h.tower _ (Nat.lt_of_lt_of_le (short i) le) no
    · exact fun i hi => h.extraAway (F i) hi
    · intro i
      rw [show run (c ∘ F) as = run c us ∘ F from u.last]
      exact h.parked nt _ (Nat.lt_of_lt_of_le (short i) le)
    · intro i
      rw [show run (c ∘ F) (as++bs) = run c (us++a::ls) ∘ F from w.last]
      exact clear _ (Nat.lt_of_lt_of_le (short i) large)
    · rw [show count (B ∘ F) = count B from countB]; exact h.elig.size
    · intro i hi
      rcases h.observed nt (F i) hi with p | ⟨j,bj,lt,p⟩
      · exact .inl ((u.obs i P).mp p)
      · obtain ⟨d,rfl⟩ := (members S j).mp (sub _ bj)
        refine .inr ⟨d,bj,?_,(u.obs d P).mp p⟩
        have back := order_get _ (ranks_sorted S) d i
        unfold F at lt
        by_cases eq : i = d
        · subst d; omega
        · omega
  have price := proof obs t
  rw [show count (B ∘ F) = count B from countB,
    show (ranks S).length-count B = k-count B by omega] at price
  have gap := work_gap (A := S) (xs := us++a::ls) (i := a.1)
    ((visits_append ..).mpr (.inr ⟨_,List.mem_cons_self,rfl⟩))
    (fun l => Nat.not_lt_of_ge (Nat.le_trans le h.highA) l)
  have small := count_le (B ∘ F)
  rw [show count (B ∘ F) = count B from countB,len] at small
  rw [word_append,word,e]
  apply Score.sub price (w.letters.append (.cons₂ _ (List.nil_sublist _)))
  unfold F
  simp only [List.length_append,List.length_cons,List.length_nil,length_word]
  simp only [List.length_append,List.length_cons] at gap
  have l := w.len
  rw [List.length_append] at l
  have cap : credit t (count B) ≤ 2^(t+1)*count B := Nat.min_le_left ..
  rw [show n-count B = k-count B+1+1 by omega,Nat.mul_add _ (k-count B+1) 1,Nat.mul_one]
  omega
theorem two (proof : ObservationPrice) (t : Nat) (size : n = r+2)
    (nt : ¬Touch (run c us) a P) :
    Repay t (n-count B) (credit t (count B)) (word c (us++a::vs)) := by
  obtain ⟨leg,off,_,lock⟩ := cleanSuffix h.toMixed
  have two := two_of_all (show r+2 ≤ n by omega) h.highSeen
  obtain ⟨ls,b,rs,eq,ge,touch⟩ := touches_later leg h.out.2.symm h.ne h.out.1.symm off lock two
  cases ls with
  | nil =>
    have ea : a = b := (List.cons.inj eq).1
    subst b; exact False.elim (nt touch)
  | cons d ls =>
    have eqs := List.cons.inj eq
    obtain ⟨rfl,split⟩ := eqs
    exact h.observe proof t nt size (Nat.le_refl _) h.low ls b rs split ge
      (by rw [run_append]; exact touch)
end Stage
end Hanoi.Replay

namespace Hanoi.Replay
open Essential GrosuCut IntervalBound
variable {n p r : Nat}
variable {c : Board n 5} {P Q I J T : Fin 5} {B : Fin n → Prop}
  {xs us vs : List (Move n 5)} {a : Move n 5}
end Hanoi.Replay

namespace Hanoi.Replay
open Essential GrosuCut IntervalBound
variable {n p r j a b t k g : Nat} {P D : Fin p} {c : Board n p}
  {xs ys zs : List (Move n p)} {V : Word p}
theorem Savings.insert (hr : r ≤ n) (leg : LegalPath c (xs++ys))
    (pd : P ≠ D) (clear : ∀ i, run c (xs++ys) i ≠ P ∧ run c (xs++ys) i ≠ D)
    (lo : Covers r ys)
    (save : Saves j (high r (run c xs) ys ++ [edge P D]) b) :
    Saves (r+j) (word c (xs++ys) ++ [edge P D]) (xs.length+b) := by
  obtain ⟨m,e⟩ := Nat.exists_eq_add_of_le hr
  subst n
  rw [run_append] at clear
  obtain ⟨l,w,h⟩ := appendBase ((legalPath_append ..).mp leg).2 pd clear
  have all : Covers r (liftMoves ys ++ [(Fin.last (r+m),D)]) := by
    intro i hi
    induction i using Fin.lastCases with
    | last => simp at hi
    | cast i => exact (visits_append ..).mpr (.inl
        ((liftPath P ((legalPath_append ..).mp leg).2).2.2.2.2 i (lo i hi)))
  obtain ⟨W,play,sub,len⟩ := save
  rw [← h r hr] at sub len
  obtain ⟨U,u,inc,eq⟩ := reinsert (m := m+1) r _ _ l all sub play
  rw [word_append,List.append_assoc]
  rw [w] at inc
  refine ⟨U,u,inc.trans (List.sublist_append_right ..),?_⟩
  simp only [liftMoves,List.length_map,List.length_append,List.length_cons,List.length_nil,
    length_word] at len eq ⊢
  omega
theorem Savings.price (hb : b ≤ n) (save : Saves j V a)
    (enough : n+1 ≤ j+g) (paid : 2^(t+1)*(n-b+1+g) ≤ a + towerCharge t) :
    Score (2^(t+1)) V (2*2^(t+1)*(n-b+1)+2^(t+1)*b) (towerCharge t) := by
  obtain ⟨W,play,sub,len⟩ := save
  refine ⟨j,W,play,sub,?_⟩
  have h := Nat.mul_le_mul_left (2^(t+1)) (show n-b+1+b ≤ j+g by omega)
  simp only [Nat.mul_add,Nat.mul_assoc,Nat.mul_one] at h paid ⊢
  omega
theorem work_disjoint {A C : Fin n → Prop} (apart : ∀ i, A i → C i → False)
    (xs : List (Move n p)) : work A xs + work C xs ≤ xs.length := by
  have u := work_mono (C := fun i => ¬ A i) (fun i h a => apart i a h) xs
  have e := work_split (A := A) (B := fun i => ¬ A i) (xs := xs)
    (fun _ h no => no h) (fun i _ => Classical.em (A i))
  omega
theorem work_high {A : Fin n → Prop} (ge : ∀ i : Fin n, A i → r ≤ i.val)
    (c : Board n p) (xs : List (Move n p)) : work A xs ≤ (high r c xs).length := by
  rw [high_length]
  apply Nat.le_trans (work_mono (C := fun i => r ≤ i.val) ge xs)
  apply Nat.le_of_eq
  unfold work
  congr 1
  funext a
  exact decide_eq_decide.mpr Iff.rfl
theorem gap_high {A : Fin n → Prop} (ge : ∀ i : Fin n, A i → r ≤ i.val)
    (c : Board n p) {i : Fin n} (mv : Visits xs i) (gi : r ≤ i.val) (no : ¬ A i) :
    work A xs + 1 ≤ (high r c xs).length := by
  obtain ⟨m,hm,e⟩ := mv
  obtain ⟨ls,rs,rfl⟩ := List.append_of_mem hm
  have ha := work_high ge c ls
  have hb := work_high ge (place (run c ls) m.1 m.2) rs
  rw [work_append,high_append,List.length_append,high,if_neg (by omega),List.length_cons]
  have skip : work A (m::rs) = work A rs := by simp [work,List.countP_cons,e,no]
  omega
theorem Savings.combine {A : Fin n → Prop} (hr : r ≤ n) (hb : b ≤ n)
    (leg : LegalPath c (xs++ys++zs))
    (pd : P ≠ D) (clear : ∀ i, run c (xs++ys++zs) i ≠ P ∧ run c (xs++ys++zs) i ≠ D)
    (lo : Covers r (ys++zs)) (ge : ∀ i : Fin n, A i → r ≤ i.val)
    (low : 2^(t+1)*a ≤ work (fun i => i.val < r) xs + 2^(t+1)*(tri (t+1)+1))
    (transfer : 2^(count A)-1 ≤ work A (xs++ys))
    (save : Saves j (high r (run c xs) ys ++
      (high r (run c (xs++ys)) zs ++ [edge P D])) (work A ys))
    (enough : n+1 ≤ r+j+g) (cnt : n-b+1+g ≤ a+count A+2) :
    Score (2^(t+1)) (word c (xs++ys++zs) ++ [edge P D])
      (2*2^(t+1)*(n-b+1)+2^(t+1)*b) (towerCharge t) := by
  rw [List.append_assoc] at leg clear ⊢
  rw [run_append,← List.append_assoc,← high_append] at save
  refine Savings.price hb (Savings.insert hr leg pd clear lo save) enough ?_
  have h := clip_price t _ _ _ _ low transfer
  have w := work_disjoint (A := fun i : Fin n => i.val < r) (C := A)
    (fun i lt hi => Nat.not_lt_of_ge (ge i hi) lt) xs
  rw [work_append] at h
  exact Nat.le_trans (Nat.mul_le_mul_left _ cnt) (by omega)
theorem upperPlay {A : Fin n → Prop} (leg : LegalPath c xs)
    (pd : P ≠ D) (clear : ∀ i, run c xs i ≠ P ∧ run c xs i ≠ D)
    (ge : ∀ i : Fin n, A i → r ≤ i.val) (all : ∀ i, A i → Visits xs i) :
    ∃ W, Plays (count A+1) W ∧ W.Sublist (high r c xs ++ [edge P D]) := by
  change ∃ W, Plays ((ranks A).length+1) W ∧ W.Sublist (high r c xs ++ [edge P D])
  obtain ⟨ys,h⟩ := focusRanks A leg
  have mem (j) : A ((ranks A).get j) := (members A _).mpr ⟨j,rfl⟩
  have sub := h.upper r 0 (fun j _ => ge _ (mem j))
  rw [high_zero] at sub
  obtain ⟨l,w,_⟩ := appendBase h.legal pd (by rw [h.last]; exact fun j => clear _)
  refine ⟨_,⟨_,_,l,?_,w⟩,sub.append (.refl _)⟩
  intro i
  rw [visits_append]
  induction i using Fin.lastCases with
  | last => exact .inr ⟨_,List.mem_cons_self,rfl⟩
  | cast j => exact .inl ((liftPath P h.legal).2.2.2.2 j (h.hit _ (all _ (mem j))))
theorem upperSave {A S : Fin n → Prop} (leg : LegalPath c (ys++zs))
    (pd : P ≠ D) (clear : ∀ i, run c (ys++zs) i ≠ P ∧ run c (ys++zs) i ≠ D)
    (ge : ∀ i : Fin n, A i → r ≤ i.val) (gs : ∀ i : Fin n, S i → r ≤ i.val)
    (all : ∀ i, S i → Visits zs i) :
    Saves (count S+1) (high r c ys ++
      (high r (run c ys) zs ++ [edge P D])) (work A ys) := by
  rw [run_append] at clear
  obtain ⟨W,play,sub⟩ := upperPlay ((legalPath_append ..).mp leg).2 pd clear gs all
  refine ⟨W,play,sub.trans (List.sublist_append_right ..),?_⟩
  rw [List.length_append]
  have := work_high ge c ys
  have := sub.length_le
  omega
theorem stackIdle {L : Fin p} (leg : LegalPath c xs) (off : Avoids L (word c xs)) :
    ∃ ys, LegalPath (stack (fun _ : Fin 1 => L) c) ys ∧
      word (stack (fun _ : Fin 1 => L) c) ys = word c xs ∧
      ∀ i, Visits xs i → Visits ys (Fin.natAdd 1 i) := by
  induction xs generalizing c with
  | nil => exact ⟨[],trivial,rfl,fun _ h => by simp [Visits] at h⟩
  | cons a xs ih =>
    obtain ⟨i,b⟩ := a
    rw [word] at off
    obtain ⟨ys,ly,w,h⟩ := ih leg.2 off.step.2
    refine ⟨(Fin.natAdd 1 i,b)::ys,?_,?_,?_⟩
    · simp only [LegalPath,legal_right,place_right]
      exact ⟨⟨leg.1,fun _ => ⟨off.step.1.1.symm,off.step.1.2.symm⟩⟩,ly⟩
    · simp only [word,stack_right,place_right,w]
    · intro j v
      rw [visits_cons] at v ⊢
      exact v.imp (congrArg (Fin.natAdd 1)) (h j)
theorem Plays.park {U L : Fin p} (play : Plays n V) (ne : U ≠ L)
    (off : Avoids L V) : Plays (1+n) (edge U L::V) := by
  obtain ⟨c,xs,leg,all,rfl⟩ := play
  obtain ⟨ys,ly,w,h⟩ := stackIdle leg off
  let z : Fin 1 := 0
  let f : Board 1 p := fun _ => U
  have eq : place f z L = fun _ => L := by
    funext i
    have : i = z := by omega
    simp [place,this]
  refine ⟨stack f c,(z.castAdd n,L)::ys,?_,?_,?_⟩
  · simp only [LegalPath,legal_left,place_left,eq]
    exact ⟨⟨ne,fun i hi => by change i < z at hi; omega⟩,ly⟩
  · intro i
    rw [visits_cons]
    induction i using Fin.addCases with
    | left i => exact .inl (congrArg (fun j : Fin 1 => j.castAdd n) (show z = i by omega))
    | right i => exact .inr (h i (all _))
  · simp only [word,stack_left,place_left,eq,w]; rfl
theorem arrivalLetter {i : Fin n} {L : Fin p} (ge : r ≤ i.val)
    (init : c i ≠ L) (atL : run c xs i = L) :
    ∃ U, U ≠ L ∧ edge U L ∈ high r c xs := by
  induction xs generalizing c with
  | nil => exact False.elim (init atL)
  | cons a xs ih =>
    by_cases hit : place c a.1 a.2 i = L
    · have eq : i = a.1 := by
        by_cases e : i = a.1
        · exact e
        · simp [place,e] at hit; contradiction
      subst i
      simp [place] at hit
      exact ⟨_,init,by rw [high,if_neg (Nat.not_lt_of_ge ge),hit]; exact List.mem_cons_self⟩
    · obtain ⟨U,ne,m⟩ := ih hit atL
      exact ⟨U,ne,by rw [high]; split; exact m; exact List.mem_cons_of_mem _ m⟩
theorem avoids_band {L : Fin p} {s : Nat} (h : Avoids L (high s c xs))
    (lo : ∀ i : Fin n, r ≤ i.val → i.val < s → Visits xs i → ¬AtPeg c xs i L) :
    Avoids L (high r c xs) := by
  induction xs generalizing c with
  | nil => simp [high,Avoids]
  | cons a xs ih =>
    have miss (i : Fin n) (ge : r ≤ i.val) (lt : i.val < s) (v : Visits xs i) :
        ¬AtPeg (place c a.1 a.2) xs i L :=
      fun w => lo i ge lt ((visits_cons ..).mpr (.inr v)) (atPeg_cons.mpr (.inr w))
    have tail : Avoids L (high s (place c a.1 a.2) xs) := by
      rw [high] at h; split at h; exact h; exact h.step.2
    have good := ih tail miss
    rw [high]; split
    · exact good
    · rename_i ge
      by_cases lt : a.1.val < s
      · have no := lo _ (Nat.le_of_not_gt ge) lt ⟨_,List.mem_cons_self,rfl⟩
        have u : c a.1 ≠ L := fun e => no (atPeg_cons.mpr (.inl e))
        have v : a.2 ≠ L := fun e => no (atPeg_cons.mpr
          (.inr ⟨[],xs,rfl,by simp [place,run,e]⟩))
        exact (Avoids.single u v).append good
      · rw [high,if_neg lt] at h
        exact (Avoids.single h.step.1.1 h.step.1.2).append good
theorem parkedSave {A S : Fin n → Prop} {e : Fin n} {L U : Fin p}
    (leg : LegalPath c (ys++zs))
    (pd : P ≠ D) (clear : ∀ i, run c (ys++zs) i ≠ P ∧ run c (ys++zs) i ≠ D)
    (ge : ∀ i : Fin n, A i → r ≤ i.val) (gs : ∀ i : Fin n, S i → r ≤ i.val)
    (all : ∀ i, S i → Visits zs i)
    (arrive : edge U L ∈ high r c ys) (ne : U ≠ L)
    (mv : Visits ys e) (big : r ≤ e.val) (no : ¬A e)
    (off : Avoids L (high r (run c ys) zs ++ [edge P D])) :
    Saves (1+(count S+1)) (high r c ys ++
      (high r (run c ys) zs ++ [edge P D])) (work A ys) := by
  rw [run_append] at clear
  obtain ⟨W,play,sub⟩ := upperPlay ((legalPath_append ..).mp leg).2 pd clear gs all
  refine ⟨edge U L::W,play.park ne (off.sub sub),?_,?_⟩
  · exact (List.singleton_sublist.mpr arrive).append sub
  · rw [List.length_cons,List.length_append]
    have := gap_high ge c mv big no
    have := sub.length_le
    omega
end Hanoi.Replay

namespace Hanoi.Replay
open Essential IntervalBound GrosuCut
variable {n r t : Nat} {P Q I D U L R : Fin 5}
  {c : Board n 5} {xs ys zs : List (Move n 5)} {B A : Fin n → Prop}
theorem transferPrice (leg : LegalPath c xs) (off : Avoids Q (word c xs))
    (pq : P ≠ Q) (pl : P ≠ L) (lq : L ≠ Q) (pu : P ≠ U) (lu : L ≠ U) (uq : U ≠ Q)
    (init : ∀ i, A i → c i = P)
    (miss : ∀ i, A i → ¬ AtPeg c xs i L)
    (clear : ∀ i, A i → run c xs i ≠ P ∧ run c xs i ≠ U) :
    2^(count A)-1 ≤ work A xs := by
  by_cases ex : ∃ i, A i
  case neg =>
    rw [count_zero (fun i h => ex ⟨i,h⟩)]
    exact Nat.zero_le _
  obtain ⟨d,hd⟩ := ex
  let T := run c xs d
  have tp : T ≠ P := (clear d hd).1
  have avoid (i) (hi : A i) : ¬ AtPeg c xs i Q :=
    off.stays (by rw [init _ hi]; exact pq)
  have atEnd (i) (hi : A i) : run c xs i ≠ L ∧ run c xs i ≠ Q :=
    ⟨fun e => miss i hi ⟨_,[],by simp,e⟩,fun e => avoid i hi ⟨_,[],by simp,e⟩⟩
  have ⟨tl,tq⟩ := atEnd _ hd
  have tu : T ≠ U := (clear _ hd).2
  have finish (i) (hi : A i) : run c xs i = T := by
    have ⟨il,iq⟩ := atEnd i hi
    have ⟨ip,iu⟩ := clear i hi
    exact (fiveCover tp tq tl tu pq pl pu lq.symm uq.symm lu ip iq iu).resolve_right il
  obtain ⟨ys,h⟩ := focusRanks A leg
  let f := (ranks A).get
  have mem i : A (f i) := (members _ _).mpr ⟨i,rfl⟩
  let σ : Fin 5 → Fin 3 := omitPeg (omitPeg Q L) ∘ omitPeg Q
  have inj (x y : Fin 5) (hx : x ≠ L ∧ x ≠ Q) (hy : y ≠ L ∧ y ≠ Q) (e : σ x = σ y) : x = y :=
    omit_inj hx.2 hy.2 (omit_inj (fun eq => hx.1 (omit_inj hx.2 lq eq))
      (fun eq => hy.1 (omit_inj hy.2 lq eq)) e)
  have valid : Throughout (fun b => ∀ i, b (id i) ≠ L ∧ b (id i) ≠ Q) (c ∘ f) ys := by
    apply throughout_of_prefixes
    intro us vs eq i
    exact ⟨fun e => miss _ (mem i) ((h.obs i L).mpr ⟨_,_,eq,e⟩),
      fun e => avoid _ (mem i) ((h.obs i Q).mpr ⟨_,_,eq,e⟩)⟩
  obtain ⟨zs,lz,last,len,_⟩ := replay id (fun _ _ lt => lt)
    (fun x => x ≠ L ∧ x ≠ Q) σ inj (c ∘ f) ys h.legal valid
  have start : σ ∘ (c ∘ f) ∘ id = fun _ => σ P := by
    funext i; exact congrArg σ (init _ (mem i))
  have endAt : σ ∘ run (c ∘ f) ys ∘ id = fun _ => σ T := by
    rw [show run (c ∘ f) ys = run c xs ∘ f from h.last]
    funext i; exact congrArg σ (finish _ (mem i))
  rw [start] at lz last
  rw [endAt] at last
  have h3 := three_tower _ _ _ (fun e => tp (inj T P ⟨tl,tq⟩ ⟨pl,pq⟩ e.symm)) zs lz last
  rw [h.len] at len
  exact Nat.le_trans h3 len
theorem beforeDeparture (t : Nat) {d : Fin n}
    (leg : LegalPath c (xs++(d,U)::ys)) (off : Avoids Q (word c (xs++(d,U)::ys)))
    (pq : P ≠ Q) (init : ∀ i, ¬B i → c i = P) (fromP : run c xs d = P) :
    2^(t+1)*count (Ordinary B (d.val+1)) ≤
      work (fun i => i.val < d.val+1) xs + 2^(t+1)*(tri (t+1)+1) := by
  have parts := (legalPath_append ..).mp leg
  have step : Legal (run c xs) (d,U) := parts.2.1
  simp only [Legal,fromP] at step
  rw [word_append,word] at off
  apply Nat.le_trans (Nat.mul_le_mul_left _ (ordinary_step B d))
  have lo := clearPrice t parts.1 off.parts.1 (Ordinary B d.val) pq off.parts.2.step.1.2 step.1
    (fun j hj => init j hj.2) (fun j hj => step.2 j hj.1)
  exact Nat.le_trans lo (Nat.add_le_add_right (work_mono
    (fun i (hi : Ordinary B d.val i) => Nat.lt_succ_of_lt hi.1) _) _)
def Clearing (t : Nat) (B : Fin n → Prop) (P D : Fin 5) (c : Board n 5)
    (xs : List (Move n 5)) : Prop :=
  Score (2^(t+1)) (word c xs ++ [edge P D])
    (2*2^(t+1)*(n-count B+1) + 2^(t+1)*count B) (towerCharge t)
namespace Observation
variable (h : Observation c xs ys B P Q I D)
include h
theorem away (i : Fin n) : c i ≠ Q := by
  by_cases v : Visits xs i
  · exact h.off.start ((visits_append ..).mpr (.inl v))
  have e := run_stationary c i xs (fun m hm eq => v ⟨m,hm,eq⟩)
  have u := h.middle i
  rw [e] at u
  exact u.elim (fun s => s.symm ▸ h.out.2) (fun s => s.symm ▸ h.ne)
end Observation
end Hanoi.Replay

namespace Hanoi.Replay
open Essential IntervalBound GrosuCut
variable {n r : Nat} {P Q I D U L R : Fin 5} {m : Fin n}
  {c : Board n 5} {xs ys zs as bs : List (Move n 5)} {B : Fin n → Prop}
structure Window (c : Board n 5) (xs ys zs : List (Move n 5)) (B : Fin n → Prop)
    (P Q I D U R L : Fin 5) (m : Fin n) : Prop extends Observation c xs (ys++zs) B P Q I D where
  top : m.val+1 = n
  pl : P ≠ L
  lq : L ≠ Q
  ld : L ≠ D
  pu : P ≠ U
  lu : L ≠ U
  uq : U ≠ Q
  before : ∀ i, i < m → run c (xs++ys) i ≠ P ∧ run c (xs++ys) i ≠ U
  ends : ∀ i, run c (xs++ys++zs) i = R ∨ run c (xs++ys++zs) i = L
  move : Visits zs m
  reach : AtPeg (run c (xs++ys)) zs m R
def Relevant (c : Board n 5) (xs ys zs : List (Move n 5)) (B : Fin n → Prop)
    (P L : Fin 5) (i : Fin n) : Prop :=
  (¬B i ∧ AtPeg c (xs++ys++zs) i L) ∨
    (AtPeg c xs i P ∧ AtPeg (run c xs) (ys++zs) i L)
structure Route (c : Board n 5) (xs ys zs : List (Move n 5)) (B : Fin n → Prop)
    (P Q I D U R L : Fin 5) (m : Fin n) (r : Nat) : Prop
    extends Window c xs ys zs B P Q I D U R L m where
  bound : r ≤ m.val
  miss : ∀ i : Fin n, r ≤ i.val → i.val < m.val → ¬ Relevant c xs ys zs B P L i
  hit : r = 0 ∨ ∃ i : Fin n, r = i.val+1 ∧ Relevant c xs ys zs B P L i
def ExceptionAt (c : Board n 5) (xs : List (Move n 5)) (B : Fin n → Prop)
    (P : Fin 5) (r : Nat) (e : Fin n) : Prop := r ≤ e.val ∧ B e ∧ ¬AtPeg c xs e P
namespace Route
variable (h : Route c xs ys zs B P Q I D U R L m r)
include h
theorem path : LegalPath c (xs++ys++zs) := by rw [List.append_assoc]; exact h.legal
theorem avoid : Avoids Q (word c (xs++ys++zs)) := by rw [List.append_assoc]; exact h.off
theorem last (i) : run c (xs++ys++zs) i ≠ P ∧ run c (xs++ys++zs) i ≠ D := by
  rw [List.append_assoc]; exact h.clear i
theorem exception {e} (he : ExceptionAt c xs B P r e) :
    ∃ z, B z ∧ e < z ∧ AtPeg c xs z P ∧ run c xs e = I ∧ ∀ i, B i → i = e ∨ i = z := by
  obtain ⟨_,be,no⟩ := he
  obtain ⟨z,bz,lt,v⟩ := (h.eligible _ be).resolve_left no
  exact ⟨z,bz,lt,v,(h.middle e).resolve_right (fun eq => no ⟨_,[],by simp,eq⟩),
    count_exhausted be bz (Fin.ne_of_lt lt) h.size⟩
theorem initial {d : Fin n} (rel : Relevant c xs ys zs B P L d) :
    ∃ us vs, xs = us++vs ∧ run c us d = P ∧
      AtPeg (run c us) (vs++ys++zs) d L ∧ (B d ∨ us = []) := by
  by_cases b : B d
  · obtain ⟨⟨us,vs,eq,v⟩,onL⟩ := rel.resolve_left (fun a => a.1 b)
    rw [eq,run_append] at onL
    exact ⟨us,vs,eq,v,by rw [List.append_assoc]; exact onL.suffix,.inl b⟩
  · refine ⟨[],xs,rfl,h.tower _ b,?_,.inr rfl⟩
    rcases rel with ⟨_,hl⟩ | ⟨_,hl⟩
    · exact hl
    · rw [List.append_assoc]; exact hl.suffix
theorem beforeMiddle {d : Fin n} (rd : r = d.val+1)
    (split : xs++ys = as++bs)
    (idle : B d ∨ ¬Visits as d)
    {e : Fin n} (he : ExceptionAt c xs B P r e) : AtPeg (run c as) bs e I := by
  obtain ⟨z,bz,lt,v,onI,ex⟩ := h.exception he
  have er := he.1
  have nb : ¬B d := by intro bd; have := ex d bd; omega
  have init := h.tower d nb
  have fixed := idle.resolve_left nb
  rcases List.append_eq_append_iff.mp split with ⟨us,eqa,_⟩ | ⟨us,eqx,eqb⟩
  · have still : ¬Visits xs d := by
      rw [eqa,visits_append] at fixed
      exact fun u => fixed (.inl u)
    obtain ⟨ls,rs,eq,atP⟩ := v
    have l := ((legalPath_append ..).mp h.legal).1
    rw [eq] at l still
    have away := blocked_larger_stays_off c (show d < z by omega) ls
      ((legalPath_append ..).mp l).1 (fun a ha eq => still ⟨a,List.mem_append_left _ ha,eq⟩)
      (fun eq => h.extraAway _ bz (eq.trans init))
    exact False.elim (away (atP.trans init.symm))
  · rw [eqx,run_append] at onI
    exact ⟨us,ys,eqb,onI⟩
theorem lowerStart (t : Nat) :
    ∃ as bs, xs++ys = as++bs ∧
      2^(t+1)*count (Ordinary B r) ≤ work (fun i => i.val < r) as +
        2^(t+1)*(tri (t+1)+1) ∧
      Covers r (bs++zs) ∧
      ∀ e, ExceptionAt c xs B P r e → AtPeg (run c as) bs e I := by
  have hr := h.bound
  rcases h.hit with r0 | ⟨d,rd,rel⟩
  · have emp : count (Ordinary B r) = 0 := count_zero (fun i h => by have := h.1; omega)
    refine ⟨[],xs++ys,rfl,by simp [emp],fun i lt => by omega,?_⟩
    intro e he
    obtain ⟨_,_,_,_,onI,_⟩ := h.exception he
    exact ⟨xs,ys,rfl,onI⟩
  obtain ⟨us,vs,eq,atP,onL,init⟩ := h.initial rel
  have endP := (h.before d (by omega)).1
  rw [eq,List.append_assoc,run_append] at endP
  obtain ⟨ls,F,rs,eqs,fix,start⟩ := departure atP endP
  let as := us++ls
  let bs := (d,F)::rs
  have split : xs++ys = as++bs := by simp [as,bs,eq,eqs]
  have l := h.path
  have off := h.avoid
  rw [split,List.append_assoc] at l off
  have orig : run c as d = P := by rw [show as = us++ls from rfl,run_append]; exact start
  have lo := beforeDeparture t (B := B) (xs := as) (ys := rs++zs) l off h.ne h.tower orig
  rw [← rd] at lo
  refine ⟨as,bs,split,lo,?_,fun e => h.beforeMiddle (e := e) rd split ?_⟩
  · have seen : AtPeg (run c as) (bs++zs) d L := by
      rw [eqs,List.append_assoc] at onL
      rw [show as = us++ls from rfl,run_append]
      exact onL.split.resolve_left (fun earlier => h.pl
        (atP.symm.trans (earlier.start_of_idle (fun ⟨a,ha,e⟩ => fix a ha e))))
    have vd : Visits (bs++zs) d := ⟨_,List.mem_cons_self,rfl⟩
    have vm : Visits (bs++zs) m := (visits_append ..).mpr (.inr h.move)
    have reach := h.reach
    rw [split,run_append] at reach
    intro i lt
    by_cases e : i = d
    · exact e.symm ▸ vd
    have endAt := h.ends i
    rw [split,List.append_assoc,run_append] at endAt
    have tail := ((legalPath_append ..).mp l).2
    rcases endAt with onR | onL
    · exact reach.suffix.activation tail (by omega) vm onR
    · exact seen.activation tail (by omega) vd onL
  · exact init.imp_right (fun u => by
      rw [show as = us++ls from rfl,u,List.nil_append]
      exact fun ⟨m,hm,e⟩ => fix m hm e)
end Route
end Hanoi.Replay

namespace Hanoi.Replay
open Essential IntervalBound GrosuCut
variable {n r k : Nat} {P Q I D U L R : Fin 5} {m : Fin n}
  {c : Board n 5} {xs ys zs as bs : List (Move n 5)} {B A : Fin n → Prop}
def Band (r k : Nat) (i : Fin n) := r ≤ i.val ∧ i.val < k
theorem count_band (hr : r ≤ k) (hk : k ≤ n) :
    r + count (Band (n := n) r k) = k := by
  have eq : count (fun i : Fin n => i.val < k) =
      count (fun i : Fin n => i.val < r) + count (Band (n := n) r k) := by
    apply count_union_disjoint
    · intro i; unfold Band; omega
    · intro i h v; have := v.1; omega
  rwa [count_lt hk,count_lt (Nat.le_trans hr hk),eq_comm] at eq
theorem count_upper (hr : r ≤ n) : r + count (fun i : Fin n => r ≤ i.val) = n := by
  have eq := count_compl (fun i : Fin n => i.val < r)
  rw [count_lt hr] at eq
  simpa using eq
def MovingBand (B : Fin n → Prop) (r : Nat) (m : Fin n) (i : Fin n) :=
  Band r m.val i ∧ ¬B i
namespace Route
variable (h : Route c xs ys zs B P Q I D U R L m r)
include h
theorem ordinaryCount :
    n-count B+1 ≤ count (Ordinary B r) + count (MovingBand B r m) + 2 := by
  have hr := h.bound
  have eq : count (Ordinary B m.val) =
      count (Ordinary B r) + count (MovingBand B r m) := by
    apply count_union_disjoint
    · intro i
      unfold Ordinary MovingBand Band
      by_cases b : B i <;> simp [b] <;> omega
    · intro i h v; have := v.1.1; have := h.1; omega
  have step := ordinary_step B m
  rw [h.top,eq] at step
  have all := count_ordinary (B := B) (r := n) (fun i _ => i.isLt) (Nat.le_refl _)
  omega
theorem ordinaryTransfer : 2^(count (MovingBand B r m))-1 ≤ work (MovingBand B r m) (xs++ys) := by
  have off := h.avoid
  rw [word_append] at off
  apply transferPrice ((legalPath_append ..).mp h.path).1 off.parts.1
    h.ne h.pl h.lq h.pu h.lu h.uq
  · exact fun i hi => h.tower _ hi.2
  · exact fun i hi v => h.miss i hi.1.1 hi.1.2 (.inl ⟨hi.2,v.front zs⟩)
  · exact fun i hi => h.before i hi.1.2
theorem lateMiss (i : Fin n) (ge : r ≤ i.val) (lt : i < m)
    (seen : AtPeg c xs i P) : ¬AtPeg (run c xs) (ys++zs) i L :=
  fun v => h.miss i ge lt (.inr ⟨seen,v⟩)
theorem finalMove (i : Fin n) (lt : i < m)
    (fin : run c (xs++ys++zs) i = R) : Visits zs i := by
  rw [run_append] at fin
  exact h.reach.activation ((legalPath_append ..).mp h.path).2 lt h.move fin
theorem inactive {e : Fin n} (ge : r ≤ e.val) (no : ¬Visits zs e) :
    ExceptionAt c xs B P r e ∧ run c (xs++ys) e = L := by
  have top := h.top
  have ne : e ≠ m := fun eq => no (eq.symm ▸ h.move)
  have lt : e < m := by omega
  have onL := (h.ends e).resolve_left (fun eq => no (h.finalMove e lt eq))
  have b : B e := Classical.byContradiction (fun bad =>
    h.miss _ ge lt (.inl ⟨bad,_,[],by simp,onL⟩))
  have miss : ¬AtPeg c xs e P := by
    intro v
    rw [List.append_assoc,run_append] at onL
    exact h.lateMiss _ ge lt v ⟨_,[],by simp,onL⟩
  rw [run_append,run_stationary _ _ _ (fun a ha e => no ⟨a,ha,e⟩)] at onL
  exact ⟨⟨ge,b,miss⟩,onL⟩
theorem seenOthers {e : Fin n} (he : ExceptionAt c xs B P r e)
    (i : Fin n) (ne : i ≠ e) : AtPeg c xs i P := by
  by_cases b : B i
  · obtain ⟨z,_,_,v,_,ex⟩ := h.exception he
    exact ((ex i b).resolve_left ne).symm ▸ v
  · exact ⟨[],xs,rfl,h.tower _ b⟩
theorem othersMove {e : Fin n} (he : ExceptionAt c xs B P r e)
    (i : Fin n) (ge : r ≤ i.val) (ne : i ≠ e) : Visits zs i := by
  apply Classical.byContradiction
  intro no
  exact (h.inactive ge no).1.2.2 (h.seenOthers he i ne)
theorem extraCount {e : Fin n} (he : ExceptionAt c xs B P r e) :
    n-count B+1+1 ≤ count (Ordinary B r) +
      count (fun i => Band r m.val i ∧ i ≠ e) + 2 := by
  obtain ⟨z,bz,lt,_,_,ex⟩ := h.exception he
  have er := he.1
  have top := h.top
  have b := count_at_least_two he.2.1 bz (Fin.ne_of_lt lt)
  have lo : count (Ordinary B r) = r := by
    apply Eq.trans _ (count_lt (show r ≤ n by omega))
    apply count_congr
    intro i
    exact ⟨fun a => a.1,fun a => ⟨a,fun bi => by have := ex _ bi; omega⟩⟩
  have hi := count_band (n := n) h.bound (Nat.le_of_lt m.isLt)
  have removed := count_remove (A := Band r m.val) (i := e) ⟨er,by omega⟩
  omega
theorem extraTransfer {e : Fin n} (he : ExceptionAt c xs B P r e) (li : L = I) :
    2^count (fun i => Band r m.val i ∧ i ≠ e)-1 ≤
      work (fun i => Band r m.val i ∧ i ≠ e) (xs++ys) := by
  let A := fun i => Band r m.val i ∧ i ≠ e
  have off := h.off
  rw [word_append,word_append] at off
  have miss (i) (hi : A i) := h.lateMiss i hi.1.1 hi.1.2 (h.seenOthers he i hi.2)
  rw [work_append]
  apply Nat.le_trans _ (Nat.le_add_left ..)
  have l := ((legalPath_append ..).mp h.legal).2
  apply transferPrice ((legalPath_append ..).mp l).1 off.parts.2.parts.1
    h.ne h.pl h.lq h.pu h.lu h.uq
  · intro i hi
    exact (h.middle i).resolve_left (fun eq => miss _ hi ⟨[],_,rfl,eq.trans li.symm⟩)
  · exact fun i hi v => miss i hi (v.front _)
  · intro i hi
    rw [← run_append]; exact h.before _ hi.1.2
theorem noLaterL {e : Fin n} (he : ExceptionAt c xs B P r e)
    (stay : run c (xs++ys) e = L) (idle : ¬Visits zs e) :
    Avoids L (high r (run c (xs++ys)) zs ++ [edge P D]) := by
  have top := h.top
  have l := ((legalPath_append ..).mp h.path).2
  have lock := locked e (r := m.val) (by omega) _ _ l idle
  rw [stay] at lock
  refine (avoids_band lock ?_).append (Avoids.single h.pl h.ld.symm)
  intro i ge lt v onL
  have ne : i ≠ e := fun eq => idle (eq ▸ v)
  rw [run_append] at onL
  exact h.lateMiss _ ge lt (h.seenOthers he i ne) onL.suffix
theorem finish {g j : Nat} (t : Nat) (A : Fin n → Prop)
    (ge : ∀ i, A i → r ≤ i.val)
    (paid : 2^count A-1 ≤ work A (xs++ys))
    (cnt : n-count B+1+g ≤ count (Ordinary B r)+count A+2)
    (enough : n+1 ≤ r+j+g)
    (save : ∀ as bs, xs++ys = as++bs →
      (∀ e, ExceptionAt c xs B P r e → AtPeg (run c as) bs e I) →
      LegalPath (run c as) (bs++zs) →
      (∀ i, run (run c as) (bs++zs) i ≠ P ∧ run (run c as) (bs++zs) i ≠ D) →
      Saves j (high r (run c as) bs ++
        (high r (run c (as++bs)) zs ++ [edge P D])) (work A bs)) :
    Clearing t B P D c (xs++ys++zs) := by
  obtain ⟨as,bs,eq,low,lo,mid⟩ := h.lowerStart t
  have leg := h.path
  have clear := h.last
  rw [eq] at leg clear paid ⊢
  refine Savings.combine (Nat.le_trans h.bound (Nat.le_of_lt m.isLt)) (count_le B)
    leg h.pd clear lo ge low paid (save as bs eq mid ?_ ?_) enough cnt
  · rw [List.append_assoc] at leg
    exact ((legalPath_append ..).mp leg).2
  · rw [List.append_assoc,run_append] at clear
    exact clear
theorem full (t : Nat) (all : ∀ i : Fin n, r ≤ i.val → Visits zs i) :
    Clearing t B P D c (xs++ys++zs) := by
  have sz := count_upper (Nat.le_trans h.bound (Nat.le_of_lt m.isLt))
  refine h.finish (g := 0) (j := count (fun i : Fin n => r ≤ i.val)+1)
    t (MovingBand B r m) (fun i hi => hi.1.1) h.ordinaryTransfer h.ordinaryCount
    (by omega) ?_
  intro as bs _ _ leg clear
  rw [run_append]
  exact upperSave leg h.pd clear (fun i hi => hi.1.1) (fun i hi => hi) all
theorem skipExtra (t : Nat) {e : Fin n} (he : ExceptionAt c xs B P r e) (li : L = I) :
    Clearing t B P D c (xs++ys++zs) := by
  have sz := count_upper (Nat.le_trans h.bound (Nat.le_of_lt m.isLt))
  have minus := count_remove (A := fun i => r ≤ i.val) (i := e) he.1
  refine h.finish (g := 1) (j := count (fun i => r ≤ i.val ∧ i ≠ e)+1) t _
    (fun i hi => hi.1.1) (h.extraTransfer he li) (h.extraCount he) (by omega) ?_
  intro as bs _ _ leg clear
  rw [run_append]
  exact upperSave leg h.pd clear (fun i hi => hi.1.1) (fun i hi => hi.1)
    (fun i hi => h.othersMove he i hi.1 hi.2)
theorem park (t : Nat) {e : Fin n} (he : ExceptionAt c xs B P r e)
    (stay : run c (xs++ys) e = L) (idle : ¬Visits zs e) (li : L ≠ I) :
    Clearing t B P D c (xs++ys++zs) := by
  have sz := count_upper (Nat.le_trans h.bound (Nat.le_of_lt m.isLt))
  have minus := count_remove (A := fun i => r ≤ i.val) (i := e) he.1
  refine h.finish (g := 0) (j := 1+(count (fun i => r ≤ i.val ∧ i ≠ e)+1))
    t (MovingBand B r m) (fun i hi => hi.1.1) h.ordinaryTransfer h.ordinaryCount
    (by omega) ?_
  intro as bs eq mid leg clear
  have off := h.noLaterL he stay idle
  rw [eq,run_append] at stay off
  have v := mid e he
  have mv : Visits bs e := by
    apply Classical.byContradiction
    intro no
    rw [run_stationary _ _ _ (fun a ha eq => no ⟨a,ha,eq⟩)] at stay
    exact li (stay.symm.trans (v.start_of_idle no))
  obtain ⟨ls,rs,split,onI⟩ := v
  have arrive : ∃ F, F ≠ L ∧ edge F L ∈ high r (run c as) bs := by
    rw [split,run_append] at stay
    obtain ⟨F,ne,mem⟩ := arrivalLetter he.1 (fun eq => li (eq.symm.trans onI)) stay
    rw [split,high_append]
    exact ⟨F,ne,List.mem_append_right _ mem⟩
  obtain ⟨F,ne,mem⟩ := arrive
  rw [run_append]
  exact parkedSave leg h.pd clear (fun i hi => hi.1.1) (fun i hi => hi.1)
    (fun i hi => h.othersMove he i hi.1 hi.2) mem ne mv he.1
    (fun a => a.2 he.2.1) off
theorem price (t : Nat) : Clearing t B P D c (xs++ys++zs) := by
  by_cases bad : ∃ i : Fin n, r ≤ i.val ∧ ¬ Visits zs i
  · obtain ⟨e,ge,idle⟩ := bad
    obtain ⟨he,stay⟩ := h.inactive ge idle
    by_cases li : L = I
    · exact h.skipExtra t he li
    · exact h.park t he stay idle li
  · exact h.full t (fun i ge => Classical.byContradiction (fun idle => bad ⟨i,ge,idle⟩))
end Route
end Hanoi.Replay

namespace Hanoi.Replay
open Essential Propagation
end Hanoi.Replay

namespace Hanoi.Replay
open Essential Propagation IntervalBound
theorem Support.suffix {p n μ K D : Nat} {U V : Word p} {P : Fin p}
    (s : Support p μ K) (hp : 2 ≤ p) (q : PairPrice p μ D)
    (play : Plays n (U ++ V)) (off : Avoids P U) :
    Score μ V (2*μ*n) (K+D+1+U.length) := by
  obtain ⟨f,sz⟩ := fork_after hp play off
  have suffix : word f.v f.ys <:+ V :=
    suffix_trim f.suf (by rwa [length_word])
  obtain ⟨j,Y,ok,inc,price⟩ := f.rightPrice s q
  rw [List.length_append] at price
  exact ⟨j,Y,ok,inc.trans suffix.sublist,by omega⟩
namespace General
def K : Nat → Nat → Nat
  | 0, t => threeDeficit t
  | i+1, 0 => tri (i+3)
  | i+1, t+1 => 2*K (i+1) t + (K i (t+1) + (i+2)) + 1
def charge : Nat → Nat → Nat
  | 0, t => 2*2^(t+1)
  | i+1, t => K i (t+1) + (i+2)
def Price (i t : Nat) := PairPrice (i+3) (2^(t+1)) (charge i t)
def AllPrices (i : Nat) := ∀ t, Price i t
theorem step (i t : Nat) :
    K i (t+1) = 2*K i t + charge i t + 1 := by
  cases i <;> simp only [K,charge,threeDeficit]
theorem seed (i : Nat) : K i 0 = tri (i+2) := by
  cases i with
  | zero => rw [K]; decide
  | succ i => rw [K]
theorem scale (t n : Nat) : 2^(t+3)*n = 4*(2^(t+1)*n) := by
  rw [show t+3=t+1+2 by omega,Nat.pow_add,show 2^2=4 by decide]
  ac_rfl
theorem exact_constant (i t : Nat) :
    4*K i t + base i (t+3) + 2*i+5 = 2^(t+3)*start i (t+3) := by
  induction i generalizing t with
  | zero =>
    rw [K,base,start,scale,show t+3=t+2+1 by omega,Nat.mul_add,Nat.mul_one]
    have h := three_exact t
    have pow : 2^(t+2+1) = 4*2^(t+1) := by simpa using scale t 1
    rw [pow]
    have := Nat.two_pow_pos (t+1)
    omega
  | succ i lower =>
    induction t with
    | zero =>
      have ⟨_,_,_,_,s,b⟩ := early_levels (i+1)
      rw [seed]
      simp only [Nat.zero_add,show (2:Nat)^3=8 by decide]
      omega
    | succ t ih =>
      have h := lower (t+1)
      rw [show t+1+3=t+3+1 by omega] at h ⊢
      rw [step,charge,base,start,Nat.mul_add (2^(t+3+1))]
      have twice : 2^(t+3+1)*start (i+1) (t+3) = 2*(2^(t+3)*start (i+1) (t+3)) := by
        rw [Nat.pow_succ]; ac_rfl
      rw [twice]
      omega
theorem line (i t : Nat) (prices : ∀ j, j < t → Price i j) :
    Support (i+3) (2^(t+1)) (K i t) := by
  induction t with
  | zero =>
    intro n c xs leg all
    rw [seed]
    have count := Grosu.twice_minus_pairs n (i+2) c xs leg all
    change 2*n ≤ xs.length + tri (i+2)
    omega
  | succ t ih =>
    have old : Support (i+3) (2^(t+1)) (K i t) := @ih (fun j hj => prices j (by omega))
    rw [step,Nat.pow_succ 2 (t+1),Nat.mul_comm _ 2]
    intro n c xs leg all
    exact old.double (by omega) (prices t (by omega)) c xs leg all
theorem cell_exists (i n : Nat) (hn : start i 2 ≤ n) :
    ∃ t e, n = start i (t+2)+e ∧ e < width i (t+2) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero => exact ⟨0,0,rfl,width_pos _ _⟩
  | succ k ih =>
    obtain ⟨t,e,eq,room⟩ := ih (by omega)
    rw [← Nat.add_assoc,eq]
    by_cases full : e+1 = width i (t+2)
    · refine ⟨t+1,0,?_,width_pos ..⟩
      rw [show t+1+2=t+2+1 by omega,next_start i (t+2)]
      omega
    · exact ⟨t,e+1,rfl,by omega⟩
theorem three : AllPrices 0 := by
  intro t
  unfold Price
  rw [charge]
  intro m
  exact pairThree _
theorem four : AllPrices 1 := by
  intro t
  have h := three_exact (t+1)
  rw [show t+1+2 = t+3 by omega, Nat.pow_succ 2 (t+1),Nat.mul_comm _ 2] at h
  have eq : charge 1 t = 2*2^(t+1)*(t+3)+1 := by
    rw [charge,K]; omega
  unfold Price
  rw [eq]
  intro m
  exact pairFour t
def A (i t : Nat) := K i t + charge i t + 1
theorem adjacent (i l : Nat) :
    base i (l+1) = cost i l (width i l) := by
  have a := (optimal_split_cost i l (width i l) (Nat.le_refl _)).2
  have b := (optimal_split_cost i (l+1) 0 (Nat.zero_le _)).2
  rw [← next_start] at a
  rw [Nat.add_zero] at b
  have h := cell_plan i (l+1) 0 (Nat.zero_le _)
  have g := cell_plan i l (width i l) (Nat.le_refl _)
  rw [Nat.add_zero] at h
  rw [← next_start] at g
  have left := b _ g
  have right := a _ h
  simpa only [cost,Nat.mul_zero,Nat.add_zero] using Nat.le_antisymm left right
end General
end Hanoi.Replay

namespace Hanoi.Replay
open Essential GrosuCut Propagation
variable {n p r C : Nat} {g : Nat → Nat}
def TowerClip (p : Nat) (g : Nat → Nat) (C : Nat) : Prop :=
  ∀ {n} {P : Fin p} {W : Word p}, Tower n P W →
    ∃ V, Plays n V ∧ V.Sublist W ∧ 4*V.length + g n ≤ 4*W.length + C
theorem avoid_high {c : Board n p} {xs : List (Move n p)} {L : Fin p}
    (off : ∀ j, r ≤ j.val → ¬AtPeg c xs j L) : Avoids L (high r c xs) := by
  induction xs generalizing c with
  | nil => simp [high,Avoids]
  | cons a xs ih =>
    have tail := ih (c := place c a.1 a.2) (fun j h t => off j h (atPeg_cons.mpr (.inr t)))
    simp only [high]
    split
    · exact tail
    next ge =>
      have no := off a.1 (by omega)
      have src : c a.1 ≠ L := fun h => no (atPeg_cons.mpr (.inl h))
      have dst : a.2 ≠ L := fun h =>
        no (atPeg_cons.mpr (.inr ⟨[],xs,rfl,by simp [run,place,h]⟩))
      exact (Avoids.single src dst).append tail
theorem visitor_cut (c : Board n p) (P X : Fin p) (m : Fin n) (xs : List (Move n p))
    (cm : c m = P) (last : m.val+1 = n) (pos : 0 < m.val)
    (idle : ¬Visits xs m)
    (clear : ∀ j, j < m → run c xs j ≠ P ∧ run c xs j ≠ X) :
    ∃ (d : Fin n) (L : Fin p), d < m ∧ L ≠ P ∧ L ≠ X ∧
      (∀ j, d < j → ¬AtPeg c xs j L) ∧
      ∀ j, j < m → ∃ k, d ≤ k ∧ k < m ∧
        AtPeg c xs k (run c xs j) := by
  let F (u : Nat) := ∃ j, j < m ∧ ∀ k, AtPeg c xs k (run c xs j) → k.val ≤ u
  have top (j) (lt : j < m) : ∃ k, k < m ∧ AtPeg c xs k (run c xs j) ∧
      ∀ i, AtPeg c xs i (run c xs j) → i ≤ k := by
    obtain ⟨r,_,above,h⟩ := topRank n (fun i => AtPeg c xs i (run c xs j))
    rcases h with rfl | ⟨k,rfl,v⟩
    · exact False.elim (above j (Nat.zero_le _) j.isLt (AtPeg.final ..))
    have ne : k ≠ m := by
      intro eq
      subst k
      exact (clear j lt).1 ((v.start_of_idle idle).symm.trans cm)
    exact ⟨k,by omega,v,fun i seen => Nat.le_of_not_gt (fun gt => above i gt i.isLt seen)⟩
  obtain ⟨u,⟨j,lt,up⟩,min⟩ := least_witness (A := F)
    ⟨n,⟨0,by omega⟩,pos,fun k _ => Nat.le_of_lt k.isLt⟩
  obtain ⟨d,small,seen,largest⟩ := top j lt
  have du := up d seen
  refine ⟨d,_,small,(clear _ lt).1,(clear _ lt).2,?_,?_⟩
  · intro k gt hit
    exact (Nat.not_le_of_gt gt) (largest k hit)
  intro i hi
  obtain ⟨v,vm,hit,bound⟩ := top i hi
  have uv := min v.val ⟨i,hi,bound⟩
  exact ⟨v,by omega,vm,hit⟩
theorem clip_upper {q : Nat} (prev : TowerClip (q+1) g C)
    (hr : r ≤ n) (P L : Fin (q+2)) (xs : List (Move n (q+2)))
    {c : Board n (q+2)} (base : ∀ j, r ≤ j.val → c j = P)
    (leg : LegalPath c xs) (live : ∀ i, r ≤ i.val → Visits xs i)
    (off : Avoids L (high r c xs)) :
    (q = 1 → n-r ≤ 1) ∧ ∃ V, Plays (n-r) V ∧ V.Sublist (high r c xs) ∧
      4*V.length + g (n-r) ≤ 4*(high r c xs).length + C := by
  obtain ⟨h,e⟩ := Nat.exists_eq_add_of_le hr
  subst n
  rw [Nat.add_sub_cancel_left]
  obtain ⟨ys,ly,eq,hit⟩ := projectUpper r (m := h) _ _ leg
  have same : upper (r := r) c = fun _ => P := funext (fun j => base _ (by simp))
  rw [same] at ly eq
  have tower : Tower h P (high r c xs) :=
    ⟨ys,ly,fun i => hit i (live _ (by simp)),by rw [← eq]⟩
  obtain ⟨V,tower',sub⟩ := tower.shrink off
  refine ⟨?_,?_⟩
  · intro hq
    subst q
    obtain ⟨as,la,all,sub⟩ := tower'
    exact two_size (W := word (fun _ => omitPeg L P) as) ⟨_,as,la,all,rfl⟩
  obtain ⟨Z,play,inc,gain⟩ := prev tower'
  have size := sub.length_le
  rw [List.length_map] at size
  exact ⟨_,play.map _ (fun _ _ => lift_inj L),(inc.map _).trans sub,by rw [List.length_map]; omega⟩
theorem start_low {i : Nat} (P : Fin (i+3)) (d : Fin n)
    (xs : List (Move n (i+3))) (leg : LegalPath (fun _ => P) xs)
    (seen : Visits xs d) :
    ∃ as bs, xs = as ++ bs ∧ distance i (d.val+1) ≤ 2*as.length + 1 ∧
      high (d.val+1) (fun _ => P) as = [] ∧ ¬Visits as d ∧ Visits bs d := by
  obtain ⟨as,D,bs,rfl,idle⟩ := first_disk_move d xs seen
  have la := ((legalPath_append ..).mp leg).1
  have cut : LegalPath (fun _ => P) (as ++ [(d,D)]) :=
    ((legalPath_append _ (as ++ [(d,D)]) bs).mp (by simpa using leg)).1
  let f : Fin (d.val+1) → Fin n := Fin.castLE d.isLt
  have vis : Visits ([] ++ (as ++ [(d,D)])) (f (Fin.last d.val)) :=
    ⟨(d,D),by simp,rfl⟩
  have cost := tower_at_visit f (fun _ _ lt => lt) _ [] (as ++ [(d,D)]) cut vis P
    (Reach.refl _) (tower_lower i _)
  simp only [List.length_nil,List.length_append,List.length_cons,Nat.mul_assoc 2] at cost
  have fix : ¬Visits as d := fun ⟨a,h,e⟩ => idle a h e
  refine ⟨as,(d,D)::bs,rfl,by omega,?_,fix,⟨_,List.mem_cons_self,rfl⟩⟩
  exact high_idle _ _ _ (fun i hi => (barrier d i hi _ _ la fix).1 rfl)
theorem clip_join {a b : Nat} (c : Board n p) (as bs : List (Move n p))
    (leg : LegalPath c (as++bs)) (hr : r ≤ n)
    (lo : Covers r bs) (saved : b ≤ 2*as.length+1)
    (empty : high r c as = [])
    {V : Word p} (play : Plays (n-r) V)
    (sub : V.Sublist (high r c (as++bs)))
    (cost : 4*V.length + g (n-r) ≤ 4*(high r c (as++bs)).length + C)
    (split : a ≤ 2*b + g (n-r)) :
    ∃ W, Plays n W ∧ W.Sublist (word c (as++bs)) ∧
      4*W.length + a ≤ 4*(word c (as++bs)).length + (C+2) := by
  rw [high_append,empty,List.nil_append] at sub cost
  obtain ⟨m,e⟩ := Nat.exists_eq_add_of_le hr
  subst n
  rw [Nat.add_sub_cancel_left] at play cost split
  obtain ⟨W,h,inc,len⟩ := reinsert r _ _ ((legalPath_append ..).mp leg).2 lo sub play
  refine ⟨W,h,?_,?_⟩
  · rw [word_append]; exact inc.trans (List.sublist_append_right ..)
  rw [length_word,List.length_append]
  omega
theorem clip_departure {i : Nat} (prev : TowerClip (i+2) g C)
    (split : ∀ r k, 0 < k → (i=0 → k≤1) →
      distance i (r+k) ≤ 2*distance i r + g k)
    (P X : Fin (i+3)) (m : Fin n) (last : m.val+1=n) (pos : 0 < m.val)
    (xs : List (Move n (i+3))) (leg : LegalPath (fun _ => P) (xs++[(m,X)]))
    (idle : ¬Visits xs m) :
    ∃ V, Plays n V ∧ V.Sublist (word (fun _ => P) (xs++[(m,X)])) ∧
      4*V.length + distance i n ≤ 4*(word (fun _ => P) (xs++[(m,X)])).length + (C+2) := by
  let c : Board n (i+3) := fun _ => P
  have ⟨lx,step⟩ := (legalPath_append c xs [(m,X)]).mp leg
  have old : run c xs m=P := run_stationary c m xs (fun a h e => idle ⟨a,h,e⟩)
  have clear (j) (lt : j < m) : run c xs j ≠ P ∧ run c xs j ≠ X := by
    rw [← old]; exact step.1.2 j lt
  have moved (j) (lt : j < m) : Visits xs j := by
    apply Classical.byContradiction
    intro no
    exact (clear j lt).1 (run_stationary _ j xs (fun a h e => no ⟨a,h,e⟩))
  have live (j) : Visits (xs++[(m,X)]) j := by
    rw [visits_append]
    by_cases eq : j = m
    · exact .inr ⟨_,List.mem_cons_self,eq.symm⟩
    exact .inl (moved j (by omega))
  obtain ⟨d,L,small,lp,ll,off,hit⟩ := visitor_cut c P X m xs rfl last pos idle clear
  have safe : Avoids L (high (d.val+1) c (xs++[(m,X)])) := by
    rw [high_append]
    apply Avoids.append (avoid_high off)
    simp only [high,old,if_neg (show ¬m.val < d.val+1 by omega)]
    exact Avoids.single lp.symm ll.symm
  obtain ⟨tiny,V,play,inc,cost⟩ := clip_upper (q := i+1) prev (show d.val+1 ≤ n from d.isLt) P L _ (c := c) (fun _ _ => rfl) leg (fun j _ => live j) safe
  obtain ⟨as,bs,rfl,saved,empty,fixed,active⟩ := start_low P d _ lx (moved d small)
  have hi (k) (ge : d ≤ k) : ¬Visits as k := by
    by_cases e : k=d
    · exact e.symm ▸ fixed
    exact (barrier d k (by omega) c as ((legalPath_append ..).mp lx).1 fixed).1 rfl
  have lo : Covers (d.val+1) (bs++[(m,X)]) := by
    intro i low
    rw [visits_append]
    left
    by_cases eq : i=d
    · exact eq.symm ▸ active
    obtain ⟨k,ge,km,on⟩ := hit i (by omega)
    have seen := on.split.resolve_left (fun early => (clear i (by omega)).1
      (early.start_of_idle (hi k ge)).symm)
    have v := ((visits_append ..).mp (moved k km)).resolve_left (hi k ge)
    apply seen.activation ((legalPath_append ..).mp lx).2 (show i < k by omega) v
    rw [run_append]
  rw [List.append_assoc] at leg inc cost ⊢
  exact clip_join c _ _ leg (show d.val+1 ≤ n from d.isLt) lo saved empty play inc cost (by
    have h := split (d.val+1) (n-(d.val+1)) (by omega) (fun e => tiny (by omega))
    rwa [Nat.add_sub_of_le (show d.val+1 ≤ n from d.isLt)] at h)
theorem TowerClip.step {i : Nat} (prev : TowerClip (i+2) g C)
    (split : ∀ r k, 0 < k → (i=0 → k≤1) →
      distance i (r+k) ≤ 2*distance i r + g k) :
    TowerClip (i+3) (distance i) (C+2) := by
  intro n P W tower
  obtain ⟨xs,lx,all,sub⟩ := tower
  by_cases small : n ≤ 1
  · have plan := (distance_spec i (start i 0+n)).2 _ (cell_plan i 0 n (by
      cases i <;> simpa [width] using small)).transfer
    have price : distance i n ≤ n := by cases i <;> simpa [start,cost,base] using plan
    exact ⟨_,⟨_,xs,lx,all,rfl⟩,sub,by have := sub.length_le; omega⟩
  let m : Fin n := ⟨n-1,by omega⟩
  obtain ⟨us,X,vs,rfl,idle⟩ := first_disk_move m xs (all m)
  rw [List.append_cons] at lx sub
  rw [word_append] at sub
  have front := (List.sublist_append_left ..).trans sub
  obtain ⟨V,h,i,len⟩ := clip_departure prev split P X m (by simp [m]; omega)
    (by simp [m]; omega) us ((legalPath_append ..).mp lx).1
    (fun ⟨a,mv,e⟩ => idle _ mv e)
  exact ⟨V,h,i.trans front,by have := front.length_le; omega⟩
end Hanoi.Replay

namespace Hanoi.Replay.AllPegWitness
open Essential Propagation General Gates
def cap : Nat → Nat → Nat
  | 0, _ => 0
  | _+1, 0 => 0
  | t+1, a+1 => cap (t+1) a + 2*cap t (a+1) + a
@[simp] theorem one (t : Nat) : cap t 1 = 0 := by
  induction t with
  | zero => simp [cap]
  | succ t ih => rw [cap,cap,ih]
theorem two (t : Nat) : cap t 2 + 1 = 2^t := by
  induction t with
  | zero => simp [cap]
  | succ t ih =>
    rw [cap,one,Nat.pow_succ]
    change 0 + 2*cap t 2 + 1 + 1 = _
    omega
theorem second (t a : Nat) :
    cap (t+1) (a+2) + cap (t+1) a + 2*cap t (a+1) =
    2*cap (t+1) (a+1) + 2*cap t (a+2) + 1 := by
  rw [cap,cap]
  rw [show a+1+1 = a+2 by rfl]
  omega
theorem agree (i t : Nat) : cap (t+1) (i+3) = General.K i t := by
  induction i generalizing t with
  | zero =>
    induction t with
    | zero => simp [cap,General.K,threeDeficit]
    | succ t ih =>
      have eq := two (t+1+1)
      rw [Nat.pow_succ 2 (t+1)] at eq
      rw [cap,ih,General.K,General.K,threeDeficit]
      change cap (t+1+1) 2 + 2*threeDeficit t + 2 = _
      omega
  | succ i lower =>
    induction t with
    | zero =>
      rw [cap,lower,seed,seed,show i+1+2 = i+2+1 by rfl,IntervalBound.tri_succ (i+2)]
      simp only [cap]
      omega
    | succ t ih =>
      rw [cap,lower,ih,General.K]; omega
variable {p n m a t : Nat}
theorem active_path {n p f : Nat} (path : ChangingPath n p f) (hole : Fin p) :
    ∃ (c : Board n p) (xs : List (Move n p)), LegalPath c xs ∧ (∀ i, Visits xs i) ∧
      xs.length ≤ f := by
  obtain ⟨c,d,_,moved,ms,legal,last,cost⟩ := path hole
  refine ⟨c,ms,legal,?_,cost⟩
  intro i
  by_cases h : Visits ms i
  · exact h
  · have idle := run_stationary c i ms (fun m hm eq => h ⟨m,hm,eq⟩)
    rw [last] at idle
    exact False.elim (moved i idle.symm)
theorem supply (t a : Nat) :
    ∃ (n : Nat) (c : Board n a) (xs : List (Move n a)), LegalPath c xs ∧ (∀ i, Visits xs i) ∧
      xs.length + cap t a ≤ 2^t*n := by
  by_cases easy : cap t a = 0
  · exact ⟨0,fun i => Fin.elim0 i,[],trivial,fun i => Fin.elim0 i,by simp [easy]⟩
  cases t with
  | zero => exact False.elim (easy (by simp [cap]))
  | succ t =>
    match a with
    | 0 => exact False.elim (easy (by simp [cap]))
    | 1 => exact False.elim (easy (one _))
    | 2 =>
      refine ⟨1,fun _ => 0,[(0,1)],⟨⟨by decide,fun i h => by omega⟩,trivial⟩,
        fun i => ⟨_,List.mem_cons_self,by omega⟩,?_⟩
      simp only [List.length_cons,List.length_nil,Nat.mul_one]
      have := two (t+1)
      omega
    | i+3 =>
      obtain ⟨f,path,up⟩ := essential_frame_upper i (t+1) 0 (Nat.zero_le _)
      obtain ⟨c,xs,leg,all,lo⟩ := active_path path ⟨0, by omega⟩
      refine ⟨_,c,xs,leg,all,?_⟩
      have eq := exact_constant i t
      rw [scale] at eq
      simp only [cost, Nat.mul_zero, Nat.add_zero] at up
      rw [agree]
      change xs.length + General.K i t ≤ 2^(t+1)*start i (t+3)
      change 4*f+1 ≤ base i (t+3)+2*(i+3) at up
      omega
variable {c : Board n p} {d : Board m p} {xs : List (Move n p)} {ys : List (Move m p)}
  {D : Mask p} {R W U V : Request p}
def StartsOff (D : Mask p) (c : Board n p) := ∀ i, ¬ D (c i)
def Upgrade : Prop :=
  ∀ t, (∀ a, Support a (2^t) (cap t a)) → ∀ a, Support a (2^(t+1)) (cap (t+1) a)
theorem lines (hyp : Upgrade) (t a : Nat) : Support a (2^t) (cap t a) := by
  induction t generalizing a with
  | zero =>
    intro n c xs leg all
    simpa [cap] using Grosu.disk_count n a c xs leg all
  | succ t ih => exact hyp t ih a
theorem cell_bound (hyp : Upgrade) (i t e : Nat) :
    EssentialLowerBound (start i (t+3)+e) (i+3) ((cost i (t+3) e+2*i+8)/4) := by
  intro c xs leg all
  have h := lines hyp (t+1) (i+3) c xs leg all
  rw [agree,Nat.mul_add] at h
  have he := exact_constant i t
  rw [scale] at he
  rw [cost,scale]
  omega
theorem tower (hyp : Upgrade) (i n : Nat) :
    Plan i n (distance i n) ∧ (∀ f, Plan i n f → distance i n ≤ f) ∧
      TowerLowerBound n (i+3) (distance i n) := by
  refine ⟨?_,fun _ plan => (distance_spec ..).2 _ plan.transfer,tower_lower _ _⟩
  by_cases low : n ≤ IntervalBound.tri (i+2)
  · obtain ⟨l,e,rfl,room,eq⟩ := optimal_through_pairs i n low
    rw [eq]
    exact cell_plan i l e room
  have ⟨_,_,_,_,size,_⟩ := early_levels i
  have next : start i 3 = start i 2 + width i 2 := next_start i 2
  obtain ⟨t,e,rfl,lt⟩ := cell_exists i n (by omega)
  have room := Nat.le_of_lt lt
  have eq := tower_of_sharp_essential i (t+1) e _ room (cell_bound hyp i t e)
    (by rw [show t+1+2=t+3 by omega]; omega)
  rw [eq]
  exact cell_plan _ _ _ room
theorem small (m p : Nat) (room : m < p) : ChangingPath m p m := by
  induction m generalizing p with
  | zero =>
    intro hole
    let c : Board 0 p := fun i => Fin.elim0 i
    exact ⟨c,c,fun i => Fin.elim0 i,fun i => Fin.elim0 i,Reach.refl _⟩
  | succ m ih =>
    cases p with
    | zero => omega
    | succ p =>
      let P : Fin (p+1) := ⟨0,by omega⟩
      let Q : Fin (p+1) := ⟨1,by omega⟩
      have ev : EvacuationLength 0 P Q 0 := ⟨[],trivial,fun i => Fin.elim0 i,rfl⟩
      simpa [Nat.one_add] using changing_extend (ih p (by omega)) (by simp [P,Q]) ev
end Hanoi.Replay.AllPegWitness
namespace Hanoi.Replay.AllPegWitness.Prepared
open Essential Gates
variable {p a t n : Nat} {D E S : Mask p} {A R W U V : Request p} {b : Int}
  {c : Board n p} {xs : List (Move n p)}
def Within (D : Mask p) (A : Request p) : Prop :=
  ∀ M ∈ A, ∀ x, M x → D x
def Limit (t : Nat) (D : Mask p) (W : Request p) (b : Int) : Prop :=
  ∀ (A : Request p), Within D A → ∀ (U : Request p), U.Sublist (A ++ W) →
    ∀ n l, Emits n [] U l → ((2^t*n : Nat) : Int) ≤ l + b
theorem weaken (old : Limit t D R b) (sub : W.Sublist R) : Limit t D W b :=
  fun A ok U inc => old A ok U (inc.trans (sub.append_left A))
theorem absorb (old : Limit t D W b) (smaller : ∀ x, E x → D x)
    (prep : Within D R) : Limit t E (R ++ W) b := by
  intro A ok U inc
  rw [← List.append_assoc] at inc
  refine old (A++R) ?_ U inc
  intro M h x hx
  rcases List.mem_append.mp h with l | r
  · exact smaller _ (ok M l x hx)
  · exact prep M r x hx
theorem wait_on (rr : Reads c xs W V) (start : StartsOff D c)
    (ok : Within D A) : Reads c xs (A++W) (A++V) := by
  induction A with
  | nil => exact rr
  | cons M A ih =>
    refine .see (fun i h => start i (ok M List.mem_cons_self _ h)) ?_
    exact ih (fun N mem => ok N (List.mem_cons_of_mem M mem))
theorem select_reads (rd : Reads c xs R V) (sub : U.Sublist R) :
    ∃ Z, Reads c xs U Z ∧ Z.Sublist V := by
  induction rd generalizing U with
  | done => cases sub; exact ⟨_,.done _,.refl _⟩
  | move leg _ ih =>
    obtain ⟨_,hz,inc⟩ := ih sub
    exact ⟨_,.move leg hz,inc.cons₂ _⟩
  | see free _ ih =>
    cases sub with
    | cons _ h =>
      obtain ⟨_,hz,inc⟩ := ih h
      exact ⟨_,hz,inc.cons _⟩
    | cons_cons _ h =>
      obtain ⟨_,hz,inc⟩ := ih h
      exact ⟨_,.see free hz,inc.cons₂ _⟩
theorem split_limit (old : Limit t D R b)
    (rd : Reads c xs W V) (sub : V.Sublist R) (start : StartsOff D c)
    (all : ∀ i, Visits xs i) :
    Limit t D W (b - ((2^t*n : Nat) : Int) + xs.length) := by
  intro A ok U inc m l replay
  obtain ⟨d,ys,hi,hits,rfl⟩ := replay
  obtain ⟨Z,lo,keep⟩ := select_reads (wait_on rd start ok) inc
  obtain ⟨zs,merged,⟨len,left,right⟩,_⟩ := Gates.merge lo hi
  have active : ∀ i, Visits zs i := by
    intro i
    induction i using Fin.addCases with
    | left i => exact (left i).mpr (all i)
    | right i => exact (right i).mpr (hits i)
  have h := old A ok Z (keep.trans (sub.append_left A)) (n+m) zs.length
    ⟨_,_,merged,active,rfl⟩
  rw [Nat.mul_add,len] at h
  omega
theorem within_iff (rd : Reads c xs [] V) :
    Within S V ↔ ∀ e ∈ word c xs, S e.1 ∧ S e.2 := by
  induction xs generalizing c V with
  | nil => cases rd; simp [Within,word]
  | cons z xs ih =>
    obtain ⟨i,y⟩ := z
    cases rd with
    | move leg tail =>
      have step : (S (edge (c i) y).1 ∧ S (edge (c i) y).2) ↔ (S (c i) ∧ S y) := by
        unfold edge; split <;> simp [and_comm]
      rw [word,List.forall_mem_cons,step,← ih tail]
      unfold Within
      rw [List.forall_mem_cons]
      simp [ends,or_imp,forall_and]
theorem initial_limit (old : Support a (2^t) (cap t a))
    (f : Fin p → Fin a) (inj : ∀ x y, S x → S y → f x = f y → x = y)
    (inc : ∀ x, D x → S x) (rangeW : Within S W) :
    Limit t D W (cap t a) := by
  intro A ok U sub n l replay
  obtain ⟨c,xs,rd,all,rfl⟩ := replay
  have inS : Within S U := by
    intro M h x hx
    rcases List.mem_append.mp (sub.subset h) with m | m
    · exact inc _ (ok M m x hx)
    · exact rangeW M m x hx
  have edges := (within_iff rd).mp inS
  have away : ∀ P, ¬S P → Avoids P (word c xs) := by
    intro P out e m
    obtain ⟨u,v⟩ := edges e m
    exact ⟨fun eq => out (eq ▸ u),fun eq => out (eq ▸ v)⟩
  have initS : ∀ i, S (c i) :=
    fun i => Classical.byContradiction fun h => (away _ h).start (all i) rfl
  have destS : ∀ z ∈ xs, S z.2 :=
    fun z m => Classical.byContradiction fun h => (away _ h).dests z m rfl
  obtain ⟨ys,leg,_,letters,hit⟩ := relabel f S inj c xs rd.legal initS destS
  have h := old _ _ leg (fun i => hit _ (all i))
  have len := congrArg List.length letters
  simp only [length_word,List.length_map] at len
  omega
theorem absorbed (lim : Limit t D W b)
    (f : Fin a → Fin p) (inj : ∀ i j, f i = f j → i = j)
    (inside : ∀ i, D (f i)) : (cap t a : Int) ≤ b := by
  obtain ⟨n,c,xs,leg,all,pay⟩ := supply t a
  obtain ⟨ys,ok,_,letters,hit⟩ := relabel f (fun _ => True) (fun i j _ _ => inj i j)
    c xs leg (fun _ => trivial) (fun _ _ => trivial)
  obtain ⟨A,rd⟩ := (no_requests _ _).mpr ok
  have typed : Within D A := by
    rw [within_iff rd,letters]
    intro e he
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp he
    unfold renameEdge edge
    split <;> exact ⟨inside _,inside _⟩
  have h := lim A typed A (List.sublist_append_left ..) n ys.length
    ⟨_,ys,rd,fun i => hit i (all i),rfl⟩
  have len := congrArg List.length letters
  simp only [length_word,List.length_map] at len
  omega
end Hanoi.Replay.AllPegWitness.Prepared

namespace Hanoi.Replay.AllPegWitness
open Essential Gates Prepared
variable {p t : Nat} {x y z : Fin p} {L R S D E : Mask p}
  {A B C W U V P Q X Y Z : Request p} {M : Mask p} {b u : Int}
def Free (x : Fin p) (A : Request p) := ∀ M ∈ A, ¬ M x
theorem Free.append (h : Free x A) (g : Free x B) : Free x (A++B) := by
  intro M m
  exact (List.mem_append.mp m).elim (h M) (g M)
inductive Walk : Fin p → Request p → Request p → Fin p → Prop
  | nil (x : Fin p) : Walk x [] [] x
  | see {x y : Fin p} {A B : Request p} {M : Mask p} (clear : ¬ M x) (rest : Walk x A B y) :
      Walk x (M::A) (M::B) y
  | go {x z y : Fin p} {A B : Request p} (ne : x ≠ z) (rest : Walk z A B y) :
      Walk x (ends x z::A) B y
namespace Walk
theorem append (h : Walk x A B y) (g : Walk y U V z) :
    Walk x (A++U) (B++V) z := by
  induction h with
  | nil => exact g
  | see ok _ ih => exact .see ok (ih g)
  | go ne _ ih => exact .go ne (ih g)
theorem rev (h : Walk x A B y) : Walk y A.reverse B.reverse x := by
  induction h with
  | nil => exact .nil _
  | see ok _ ih =>
    rw [List.reverse_cons,List.reverse_cons]
    exact ih.append (.see ok (.nil _))
  | @go a b _ _ _ ne _ ih =>
    have eq : ends a b = ends b a := by funext i; simp [ends,or_comm]
    rw [List.reverse_cons,eq]
    simpa using ih.append (.go ne.symm (.nil _))
theorem sub (h : Walk x A B y) : B.Sublist A := by
  induction h with
  | nil => exact .refl _
  | see _ _ ih => exact ih.cons₂ _
  | go _ _ ih => exact ih.cons _
theorem size (h : Walk x A B y) : B.length ≤ A.length := h.sub.length_le
theorem fixed (h : Walk x A B y) (eq : B.length = A.length) :
    x = y ∧ B = A ∧ Free x A := by
  induction h with
  | nil => exact ⟨rfl,rfl,by simp [Free]⟩
  | see ok _ ih =>
    obtain ⟨rfl,rfl,f⟩ := ih (by simpa using eq)
    exact ⟨rfl,rfl,by simpa [Free] using And.intro ok f⟩
  | go _ h _ =>
    have := h.size
    simp only [List.length_cons] at eq
    omega
theorem untouched (h : Walk x A B y) (free : Free x A) : x = y ∧ B = A := by
  induction h with
  | nil => exact ⟨rfl,rfl⟩
  | see _ _ ih =>
    obtain ⟨rfl,rfl⟩ := ih (fun M hm => free M (List.mem_cons_of_mem _ hm))
    exact ⟨rfl,rfl⟩
  | go _ _ _ => exact False.elim (free _ List.mem_cons_self (.inl rfl))
theorem cut (h : Walk x (A++B) U y) :
    ∃ z X Y, U = X++Y ∧ Walk x A X z ∧ Walk z B Y y := by
  induction A generalizing x U with
  | nil => exact ⟨_,[],_,rfl,.nil _,h⟩
  | cons m A ih =>
    rw [List.cons_append] at h
    cases h with
    | see ok g =>
      obtain ⟨z,X,Y,rfl,l,r⟩ := ih g
      exact ⟨z,m::X,Y,rfl,.see ok l,r⟩
    | go ne g =>
      obtain ⟨z,X,Y,rfl,l,r⟩ := ih g
      exact ⟨z,X,Y,rfl,.go ne l,r⟩
theorem first (h : Walk x A B y) (lt : B.length < A.length) :
    ∃ P z Q V, A = P ++ ends x z :: Q ∧ B = P ++ V ∧ Free x P ∧ x ≠ z ∧ Walk z Q V y := by
  induction h with
  | nil => simp at lt
  | @see _ _ _ _ m ok _ ih =>
    obtain ⟨P,z,Q,V,rfl,rfl,f,n,g⟩ := ih (by simpa using lt)
    refine ⟨m::P,z,Q,V,rfl,rfl,?_,n,g⟩
    exact (List.forall_mem_cons.mpr ⟨ok,f⟩)
  | go ne h _ => exact ⟨[],_,_,_,rfl,rfl,by simp [Free],ne,h⟩
theorem idle (f : Free x A) : Walk x A A x := by
  induction A with
  | nil => exact .nil _
  | cons m A ih =>
    exact .see (f _ List.mem_cons_self)
      (ih fun M hm => f _ (List.mem_cons_of_mem _ hm))
theorem kept (h : Walk x W (P++M::Q) y) :
    ∃ a A B, W = A++M::B ∧ Walk x A P a ∧ ¬ M a ∧ Walk a B Q y := by
  generalize eq : P++M::Q = Z at h
  induction h generalizing P with
  | nil => simp at eq
  | @see _ _ _ _ m ok g ih =>
    cases P with
    | nil =>
      simp only [List.nil_append,List.cons.injEq] at eq
      rcases eq with ⟨rfl,rfl⟩
      exact ⟨_,[],_,rfl,.nil _,ok,g⟩
    | cons p ps =>
      simp only [List.cons_append,List.cons.injEq] at eq
      obtain ⟨rfl,ep⟩ := eq
      obtain ⟨a,A,B,rfl,l,f,r⟩ := ih ep
      exact ⟨a,p::A,B,rfl,.see ok l,f,r⟩
  | @go x z _ _ _ ne _ ih =>
    obtain ⟨a,A,B,rfl,l,f,r⟩ := ih eq
    exact ⟨a,ends x z::A,B,rfl,.go ne l,f,r⟩
theorem read (h : Walk x A B y) :
    ∃ xs : List (Move 1 p), Reads (fun _ => x) xs B A ∧ run (fun _ => x) xs = (fun _ => y) ∧
      A.length = B.length + xs.length := by
  induction h with
  | nil => exact ⟨[],.done _,rfl,rfl⟩
  | see ok _ ih =>
    obtain ⟨xs,h,e,l⟩ := ih
    exact ⟨xs,.see (fun _ => ok) h,e,by simp [l,Nat.succ_add]⟩
  | @go a z y A B ne _ ih =>
    obtain ⟨xs,h,e,l⟩ := ih
    have put : place (fun _ : Fin 1 => a) 0 z = (fun _ => z) := by
      funext i; simp [place,show i=0 by omega]
    refine ⟨(0,z)::xs,.move ⟨ne,fun i lt => by omega⟩ (by rwa [put]),?_,?_⟩
    · simpa only [run,put] using e
    · simp [l,Nat.add_assoc]
theorem of_reads {c : Board 1 p} {xs : List (Move 1 p)}
    (rd : Reads c xs B A) : Walk (c 0) A B (run c xs 0) := by
  induction rd with
  | done => exact .nil _
  | see f _ ih => exact .see (f _) ih
  | @move c xs W U i b leg _ ih =>
    have h : i = 0 := by omega
    subst i
    rw [show place c 0 b 0 = b by simp [place]] at ih
    exact .go leg.1 ih
theorem collect (h : Walk x A B y) (lt : B.length < A.length)
    (start : ¬ D x) (bound : Limit t D A b) :
    Limit t D B (b - ((2^t : Nat) : Int) + (A.length : Int) - B.length) := by
  obtain ⟨xs,rd,_,len⟩ := h.read
  have all : ∀ i, Visits xs i := by
    cases xs with
    | nil => simp at len; omega
    | cons m xs => exact fun i => ⟨_,List.mem_cons_self,by omega⟩
  have pay := split_limit bound rd (.refl _) (fun _ => start) all
  rw [Nat.mul_one] at pay
  rw [show b - ((2^t : Nat) : Int) + (A.length : Int) - B.length =
    b - ((2^t : Nat) : Int) + xs.length by omega]
  exact pay
end Walk
end Hanoi.Replay.AllPegWitness

namespace Hanoi.Replay.AllPegWitness
open Essential Gates Prepared
variable {p t : Nat} {x y z : Fin p} {L R S D E : Mask p}
  {A B C W U V P Q X Y Z : Request p} {M : Mask p} {b u : Int}
variable {g h : Int} {i j : Fin p}
def Bill (t : Nat) (L R : Mask p) (A C : Request p) (u : Int) : Prop :=
  ∃ l r, Limit t L A l ∧ Limit t R C.reverse r ∧ l+r ≤ u
def Pin (S L : Mask p) (A : Request p) := ∃ x, S x ∧ ¬ L x ∧ Free x A
structure Window (t : Nat) (L R : Mask p) (A B C : Request p) (u : Int) : Prop where
  gap : ∀ P Q, B = P++Q → Bill t L R (A++P) (Q++C) (u+1)
  atMove : ∀ P M Q, B = P++M::Q → Bill t L R (A++P++[M]) (M::(Q++C)) u
def Zone (t : Nat) (S L R : Mask p) (W : Request p) (u : Int) : Prop :=
  ∃ A B C, W=A++B++C ∧ Pin S L A ∧ Pin S R C ∧ Window t L R A B C u
theorem Bill.flip (f : Bill t L R A C u) : Bill t R L C.reverse A.reverse u := by
  obtain ⟨l,r,a,c,e⟩ := f
  exact ⟨r,l,c,by simpa using a,by omega⟩
theorem Pin.rev (f : Pin S L A) : Pin S L A.reverse := by
  obtain ⟨x,s,l,g⟩ := f
  exact ⟨x,s,l,by simpa [Free] using g⟩
theorem Pin.shrink (f : Pin S L A) (sub : X.Sublist A) : Pin S L X := by
  obtain ⟨x,s,l,g⟩ := f
  exact ⟨x,s,l,fun M h => g _ (sub.subset h)⟩
theorem Window.rev (f : Window t L R A B C u) :
    Window t R L C.reverse B.reverse A.reverse u := by
  constructor
  · intro P Q eq
    have r := congrArg List.reverse eq
    simp only [List.reverse_append,List.reverse_reverse] at r
    simpa using (f.gap _ _ r).flip
  · intro P M Q eq
    have r := congrArg List.reverse eq
    simp only [List.reverse_append,List.reverse_reverse,List.reverse_cons,List.append_assoc,
      List.singleton_append] at r
    simpa [List.reverse_append,List.append_assoc] using (f.atMove _ _ _ r).flip
theorem Zone.rev (f : Zone t S L R W u) : Zone t S R L W.reverse u := by
  obtain ⟨A,B,C,rfl,l,r,z⟩ := f
  exact ⟨_,_,_,by simp [List.append_assoc],r.rev,l.rev,z.rev⟩
theorem Window.trim (f : Window t L R A (P++B) C u) :
    Window t L R (A++P) B C u := by
  constructor
  · intro X Y e
    simpa [List.append_assoc] using f.gap (P++X) Y (by simp [e,List.append_assoc])
  · intro X M Y e
    simpa [List.append_assoc] using f.atMove (P++X) M Y (by simp [e,List.append_assoc])
theorem Window.of_bill (f : Bill t L R (A++B++C) (A++B++C) u) :
    Window t L R A B C u := by
  obtain ⟨l,r,left,right,h⟩ := f
  constructor
  · intro P Q e
    subst B
    refine ⟨l,r,weaken left ?_,weaken right (List.Sublist.reverse ?_),by omega⟩
    · rw [← List.append_assoc]
      exact (List.sublist_append_left ..).trans (List.sublist_append_left ..)
    · simp only [List.append_assoc]
      exact (List.sublist_append_right ..).trans (List.sublist_append_right ..)
  · intro P M Q e
    subst B
    refine ⟨l,r,weaken left ?_,weaken right (List.Sublist.reverse ?_),h⟩
    · simp [List.append_assoc]
    · simp only [List.append_assoc,List.cons_append]
      exact (List.sublist_append_right ..).trans (List.sublist_append_right ..)
theorem Zone.start (l : Pin S L []) (r : Pin S R [])
    (f : Bill t L R W W u) : Zone t S L R W u :=
  ⟨[],W,[],by simp,l,r,Window.of_bill (by simpa using f)⟩
theorem Zone.absorbLeft (z : Zone t S L R W u) (le : ∀ x, E x → L x)
    (pr : Within L P) : Zone t S E R (P++W) u := by
  obtain ⟨A,B,C,rfl,⟨x,s,no,free⟩,r,f⟩ := z
  have extra : Free x P := fun M mem mx => no (pr M mem x mx)
  refine ⟨P++A,B,C,by simp [List.append_assoc],⟨x,s,fun h => no (le _ h),extra.append free⟩,r,?_⟩
  constructor
  · intro X Y eq
    obtain ⟨l,d,lo,hi,sum⟩ := f.gap X Y eq
    exact ⟨l,d,by simpa [List.append_assoc] using absorb lo le pr,hi,sum⟩
  · intro X M Y eq
    obtain ⟨l,d,lo,hi,sum⟩ := f.atMove X M Y eq
    exact ⟨l,d,by simpa [List.append_assoc] using absorb lo le pr,hi,sum⟩
def Credit (t : Nat) (L : Mask p) (x : Fin p) (g : Int) : Prop :=
  g=0 ∨ (¬L x ∧ g=((2^t : Nat) : Int))
def Paid (g : Int) (A X : Request p) : Prop := g=0 ∨ X.length < A.length
theorem Paid.more (f : Paid g A X) (s : Y.length ≤ B.length) : Paid g (A++B) (X++Y) := by
  simp only [Paid,List.length_append] at *
  omega
theorem Paid.back (f : Paid g C Z) (s : Y.length ≤ B.length) : Paid g (B++C) (Y++Z) := by
  simp only [Paid,List.length_append] at *
  omega
theorem Walk.lower (l : Walk x A X i) (pay : Credit t L x g) (use : Paid g A X)
    (f : Limit t L A b) : Limit t L X (b-g+(A.length : Int)-X.length) := by
  by_cases zero : g=0
  · have lim := weaken f l.sub
    intro a w u s n k e
    have := lim a w u s n k e
    have sz := l.size
    omega
  obtain ⟨no,rfl⟩ := pay.resolve_left zero
  exact l.collect (use.resolve_left zero) no f
theorem Bill.delete (f : Bill t L R A C u) (l : Walk x A X i) (r : Walk j C Z y)
    (lc : Credit t L x g) (rc : Credit t R y h) (lp : Paid g A X) (rp : Paid h C Z)
    (eq : u-g-h+(A.length : Int)-X.length+C.length-Z.length=b) :
    Bill t L R X Z b := by
  obtain ⟨a,d,lo,hi,sum⟩ := f
  have rev : Paid h C.reverse Z.reverse := by simpa [Paid] using rp
  refine ⟨_,_,l.lower lc lp lo,r.rev.lower rc rev hi,?_⟩
  simp only [List.length_reverse]
  omega
theorem Walk.gap (m : Walk i B (P++Q) j) :
    ∃ a U V, B = U++V ∧ Walk i U P a ∧ Walk a V Q j := by
  cases Q with
  | nil =>
    rw [List.append_nil] at m
    exact ⟨_,_,[],(List.append_nil _).symm,m,.nil _⟩
  | cons z zs =>
    obtain ⟨a,U,V,rfl,l,f,r⟩ := m.kept
    exact ⟨a,U,_,rfl,l,.see f r⟩
def debit (u g h : Int) (W U : Request p) := u-g-h+(W.length : Int)-U.length
theorem Window.project (f : Window t L R A B C u)
    (l : Walk x A X i) (m : Walk i B Y j) (r : Walk j C Z y)
    (lc : Credit t L x g) (rc : Credit t R y h) (lp : Paid g A X) (rp : Paid h C Z) :
    Window t L R X Y Z (debit u g h (A++B++C) (X++Y++Z)) := by
  constructor
  · intro P Q e
    subst Y
    obtain ⟨a,U,V,rfl,left,right⟩ := m.gap
    apply (f.gap U V rfl).delete (l.append left) (right.append r) lc rc
      (lp.more left.size) (rp.back right.size)
    simp only [debit,List.length_append]; omega
  · intro P M Q e
    subst Y
    obtain ⟨a,U,V,rfl,left,no,right⟩ := m.kept
    have one : Walk a [M] [M] a := .see no (.nil _)
    apply (f.atMove U M V rfl).delete ((l.append left).append one)
      (.see no (right.append r)) lc rc ((lp.more left.size).more one.size) _
    · simp only [debit,List.length_append,List.length_cons,List.length_nil]; omega
    · exact rp.back (B:=M::V) (Y:=M::Q) (by
        simp only [List.length_cons]; have := right.size; omega)
theorem Window.empty (f : Bill t L R A C (u+1)) : Window t L R A [] C u := by
  constructor
  · intro P Q eq
    simp only [eq_comm,List.append_eq_nil_iff] at eq
    obtain ⟨rfl,rfl⟩ := eq
    simpa using f
  · intro P M Q eq; simp at eq
def Earn (t : Nat) (S L : Mask p) (x : Fin p) (g : Int) :=
  Credit t L x g ∧ (g ≠ 0 → S x)
def Ready (t : Nat) (S L R : Mask p) (x y : Fin p) (g h u : Int) (C Z : Request p) : Prop :=
  ∀ {A B X Y : Request p} {i j : Fin p},
    Window t L R A B C u →
    Walk x A X i → Walk i B Y j → Walk j C Z y →
    Pin S L X → Pin S R Z → Paid g A X → Paid h (B++C) (Y++Z) →
    Zone t S L R (X++Y++Z) (debit u g h (A++B++C) (X++Y++Z))
theorem trimLeft (lc : Earn t S L x g) (rc : Earn t S R y h)
    (next : Ready t S L R x y g h u C Z)
    (f : Window t L R A B C u) (l : Walk x A X i) (m : Walk i B Y j) (r : Walk j C Z y)
    (pin : Pin S L X) (endpin : Pin S R Z)
    (lp : Paid g (A++B) (X++Y)) (rp : Paid h (B++C) (Y++Z)) :
    Zone t S L R (X++Y++Z) (debit u g h (A++B++C) (X++Y++Z)) := by
  by_cases done : Paid g A X
  · exact next f l m r pin endpin done rp
  have nz : g ≠ 0 := fun e => done (.inl e)
  have eq : X.length = A.length := by have := l.size; unfold Paid at done; omega
  obtain ⟨ei,ex,free⟩ := l.fixed eq
  subst i X
  have lt : Y.length < B.length := by
    simp only [Paid,List.length_append] at lp; omega
  obtain ⟨P,z,Q,V,rfl,rfl,ok,ne,w⟩ := m.first lt
  let T := ends x z
  have segment : Walk x (P++[T]) P z := by
    simpa using (Walk.idle ok).append (.go ne (.nil _))
  have left := l.append segment
  have paid : Paid g (A++(P++[T])) (A++P) := .inr (by simp)
  have newpin : Pin S L (A++P) :=
    ⟨x,lc.2 nz,(lc.1.resolve_left nz).1,free.append ok⟩
  by_cases more : Paid h (Q++C) (V++Z)
  · have win : Window t L R (A++(P++[T])) Q C u := by
      apply Window.trim
      simpa [T] using f
    simpa only [T,List.append_assoc,List.singleton_append] using
      next win left w r newpin endpin paid more
  have nr : h ≠ 0 := fun e => more (.inl e)
  have tail := w.append r
  have equal : (V++Z).length = (Q++C).length := by
    have := tail.size; unfold Paid at more; omega
  obtain ⟨ey,back,idle⟩ := tail.fixed equal
  subst z
  have newend : Pin S R (V++Z) :=
    ⟨_,rc.2 nr,(rc.1.resolve_left nr).1,by rwa [back]⟩
  have right : Walk x (T::(Q++C)) (V++Z) y := .go ne tail
  have core := f.atMove P T Q rfl
  refine ⟨A++P,[],V++Z,by simp [List.append_assoc],newpin,newend,Window.empty ?_⟩
  rw [List.append_assoc A P [T]] at core
  apply core.delete left right lc.1 rc.1 paid (.inr (by simp [equal]))
  simp only [debit,List.length_append,List.length_cons,List.length_nil] at *
  omega
theorem Window.delete (f : Window t L R A B C u)
    (l : Walk x A X i) (m : Walk i B Y j) (r : Walk j C Z y)
    (lc : Earn t S L x g) (rc : Earn t S R y h)
    (pin : Pin S L A) (endpin : Pin S R C)
    (lp : Paid g (A++B) (X++Y)) (rp : Paid h (B++C) (Y++Z)) :
    Zone t S L R (X++Y++Z) (debit u g h (A++B++C) (X++Y++Z)) := by
  apply trimLeft lc rc _ f l m r (pin.shrink l.sub) (endpin.shrink r.sub) lp rp
  intro A B X Y i j win l m r lpin rpin left right
  have e : debit u g h (A++B++C) (X++Y++Z) =
      debit u h g (C.reverse++B.reverse++A.reverse) (Z.reverse++Y.reverse++X.reverse) := by
    simp only [debit,List.length_append,List.length_reverse]
    omega
  rw [e]
  suffices q : Zone t S R L (Z.reverse++Y.reverse++X.reverse)
      (debit u h g (C.reverse++B.reverse++A.reverse) (Z.reverse++Y.reverse++X.reverse)) by
    simpa only [List.reverse_append,List.reverse_reverse,List.append_assoc] using q.rev
  apply trimLeft rc lc _ win.rev r.rev m.rev l.rev rpin.rev lpin.rev
  · simp only [Paid,List.length_append,List.length_reverse] at right ⊢; omega
  · exact (show Paid g A.reverse X.reverse by simpa [Paid] using left).back m.rev.size
  intro D F I J a b w d q s pd ps paid _
  exact ⟨I,J,_,rfl,pd,ps,w.project d q s rc.1 lc.1 paid (by simpa [Paid] using left)⟩
end Hanoi.Replay.AllPegWitness

open Classical
namespace Hanoi.Replay.AllPegWitness
open Essential Gates Prepared
variable {p t : Nat} {x y z : Fin p} {L R S D E : Mask p}
  {A B C W U V P Q X Y Z : Request p} {M : Mask p} {b u : Int}
variable {g h : Int} {a r : Nat}
def Part (D S : Mask p) := ∀ x, D x → S x
def minus (S : Mask p) (x : Fin p) : Mask p := fun i => S i ∧ i ≠ x
def blank : Mask p := fun _ => False
def whole : Mask p := fun _ => True
def points (S : Mask p) := (List.finRange p).filter (fun i => decide (S i))
def num (S : Mask p) := (points S).length
@[simp] theorem has (x : Fin p) : x ∈ points S ↔ S x := by
  simp [points,rank_mem x]
theorem order (S : Mask p) : (points S).Pairwise (· < ·) :=
  (rank_order _).filter _
theorem distinct (i j : Fin (num S))
    (e : (points S).get i = (points S).get j) : i=j := by
  have h := List.pairwise_iff_getElem.mp (order S)
  change Fin (points S).length at i j
  rw [List.get_eq_getElem,List.get_eq_getElem] at e
  by_cases lt : i.val < j.val
  · exact False.elim ((Fin.ne_of_lt (h _ _ i.isLt j.isLt lt)) e)
  by_cases gt : j.val < i.val
  · exact False.elim ((Fin.ne_of_lt (h _ _ j.isLt i.isLt gt)) e.symm)
  omega
theorem num_sub (sx : S x) : num (minus S x)+1 = num S := by
  have nd : (points S).Nodup := (order S).imp (fun h => Fin.ne_of_lt h)
  have eq : points (minus S x) = (points S).erase x := by
    rw [nd.erase_eq_filter]
    unfold points
    rw [List.filter_filter]
    congr 1
    funext i
    by_cases h : S i <;> by_cases g : i = x <;> simp [minus,h,g]
  have mem : x ∈ points S := (has _).mpr sx
  rw [num,eq,List.length_erase_of_mem mem,num]
  have := List.length_pos_of_mem mem
  omega
theorem part_size (sub : Part D S) : num D ≤ num S := by
  have eq : points D = (points S).filter (fun i => decide (D i)) := by
    unfold points
    rw [List.filter_filter]
    congr 1
    funext i
    by_cases h : D i
    · simp [h,sub i h]
    · simp [h]
  rw [num,eq]
  exact List.filter_sublist.length_le
@[simp] theorem num_whole : num (whole (p:=p)) = p := by
  have e : points (whole (p:=p)) = List.finRange p := List.filter_eq_self.mpr (by
    simp [whole]; exact fun _ => @decide_eq_true True (propDecidable True) trivial)
  rw [num,e,List.length_finRange]
@[simp] theorem num_blank : num (blank (p:=p)) = 0 := by
  simp [num,points,blank]; exact fun _ => @decide_eq_false False (propDecidable False) (fun h => h)
theorem restrict_num (sx : S x) : ∃ f : Fin p → Fin (num S),
    ∀ i j, S i → S j → f i = f j → i=j := by
  have pos := List.length_pos_of_mem ((has _).mpr sx)
  have ex (i : Fin p) (h : S i) : ∃ j : Fin (num S), (points S).get j = i :=
    List.get_of_mem ((has _).mpr h)
  let f (i : Fin p) : Fin (num S) := if h : S i then (ex i h).choose else ⟨0,pos⟩
  have eq (i) (h : S i) : (points S).get (f i) = i := by
    simpa [f,h] using (ex i h).choose_spec
  exact ⟨f,fun i j a b e => (eq i a).symm.trans
    ((congrArg (points S).get e).trans (eq j b))⟩
def Old (t p : Nat) := ∀ a, a ≤ p → Support a (2^t) (cap t a)
theorem limit_here (old : Old t p) (sx : S x) (part : Part L S) (inS : Within S W) :
    Limit t L W (cap t (num S)) := by
  obtain ⟨f,inj⟩ := restrict_num sx
  have sz : num S ≤ p := by simpa using part_size (S:=whole) (D:=S) (fun _ _ => trivial)
  exact initial_limit (old _ sz) f inj part inS
theorem limit_full (f : Limit t S W b) : (cap t (num S) : Int) ≤ b :=
  absorbed f (points S).get distinct (fun i => (has _).mp (List.get_mem _ i))
theorem limit_nil (f : Limit t L W b) : 0 ≤ b := by
  have h := f [] (by simp [Within]) [] (List.nil_sublist _) 0 0
    ⟨fun i => Fin.elim0 i,[],.done _,fun i => Fin.elim0 i,rfl⟩
  simpa using h
theorem Walk.source (f : Walk x A X y) (less : X.length < A.length) (ins : Within S A) :
    S x := by
  obtain ⟨P,z,Q,V,rfl,_,_,_,_⟩ := f.first less
  exact ins (ends x z) (by simp) x (.inl rfl)
theorem mono_cap (t : Nat) {i j : Nat} (h : i ≤ j) : cap t i ≤ cap t j := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step j _ ih =>
    apply Nat.le_trans ih
    cases t <;> simp [cap] <;> omega
theorem rise (t a : Nat) :
    cap (t+1) (a+1) = cap (t+1) a + 2*cap t (a+1) + a := by rw [cap]
def link (t : Nat) (S : Mask p) : Int := cap (t+1) (num S)
def low (t : Nat) (S : Mask p) : Int := cap t (num S)
def costOf (t : Nat) (S : Mask p) (u : Int) := link t S - 2*low t S + u
def rankOf (S : Mask p) := 3^(num S)
structure Bag (t : Nat) (L R S : Mask p) (W : Request p) (u : Int) : Prop where
  left : Part L S
  right : Part R S
  inside : Within S W
  zone : Zone t S L R W u
  tiny : num S = 1 → 0 ≤ u
theorem Bag.turn (b : Bag t L R S W u) : Bag t R L S W.reverse u :=
  ⟨b.right,b.left,by simpa [Within] using b.inside,b.zone.rev,b.tiny⟩
theorem Bag.extendL (b : Bag t L R S W u) (le : Part E L) (prep : Within L P) :
    Bag t E R S (P++W) u := by
  refine ⟨fun x h => b.left x (le x h),b.right,?_,b.zone.absorbLeft le prep,b.tiny⟩
  intro M m x h
  rcases List.mem_append.mp m with z|z
  · exact b.left _ (prep _ z _ h)
  · exact b.inside _ z _ h
theorem Bag.extendR (b : Bag t L R S W u) (le : Part E R) (prep : Within R P) :
    Bag t L E S (W++P) u := by
  simpa using (b.turn.extendL le (P:=P.reverse) (by simpa [Within] using prep)).turn
theorem Bag.empty (b : Bag t L R S [] u) : link t R ≤ costOf t S u := by
  obtain ⟨A,B,C,_,_,⟨x,s,no,_⟩,win⟩ := b.zone
  obtain ⟨_,_,l,r,ineq⟩ := win.gap [] B rfl
  have lb := limit_nil l
  have rb := limit_nil r
  have sz := num_sub s
  have sm := part_size (S:=minus S x) (D:=R)
    (fun y hy => ⟨b.right _ hy,fun eq => no (eq ▸ hy)⟩)
  have m := mono_cap (t+1) sm
  unfold costOf link low
  rw [← sz,rise]
  by_cases pos : num (minus S x) = 0
  · rw [pos,one]
    rw [pos] at m
    have := b.tiny (by omega)
    omega
  · omega
theorem Walk.two_pegs (f : Walk x A X y) (less : X.length < A.length) (ins : Within S A) :
    2 ≤ num S := by
  have s := f.source less ins
  obtain ⟨P,z,Q,V,rfl,_,_,ne,_⟩ := f.first less
  have zS : S z := ins (ends x z) (by simp) z (.inr rfl)
  have zE : minus S x z := ⟨zS,ne.symm⟩
  have pos : 0 < num (minus S x) := List.length_pos_of_mem ((has z).mpr zE)
  have := num_sub s
  omega
def Divide (t : Nat) (L R S : Mask p) (W : Request p) (u : Int) : Prop :=
  ∃ x y A C, W = A++C ∧ S x ∧ ¬L x ∧ S y ∧ ¬R y ∧ x ≠ y ∧
    Free x A ∧ Free y C ∧ Bill t L R A C (u+1)
theorem Divide.turn (d : Divide t L R S W u) : Divide t R L S W.reverse u := by
  obtain ⟨x,y,A,C,rfl,s,l,t,r,n,f,g,b⟩ := d
  exact ⟨y,x,C.reverse,A.reverse,by simp,t,r,s,l,n.symm,by simpa [Free] using g,
    by simpa [Free] using f,b.flip⟩
theorem can_pay (solid : ¬Divide t L R S (A++B++C) u)
    (f : Window t L R A B C u) (pin : Pin S R C)
    (l : Walk x (A++B) X i) (r : Walk i C Z y)
    (lc : Earn t S L x g) (req : g ≠ 0 → X.length+Z.length < (A++B).length+C.length ∨ R y) :
    Paid g (A++B) X := by
  by_cases nz : g=0
  · exact .inl nz
  right
  apply Nat.lt_of_not_ge
  intro bad
  obtain ⟨eq,ex,off⟩ := l.fixed (Nat.le_antisymm l.size bad)
  subst i
  obtain ⟨z,sz,no,free⟩ := pin
  have ne : x ≠ z := by
    rintro rfl
    obtain ⟨rfl,ey⟩ := r.untouched free
    rcases req nz with lt|ry
    · rw [ex,ey] at lt; omega
    · exact no ry
  exact solid ⟨_,_,_,_,rfl,lc.2 nz,(lc.1.resolve_left nz).1,sz,no,ne,off,free,
    by simpa using f.gap B [] (by simp)⟩
def unitCredit (t : Nat) : Int := (2^t : Nat)
def port (t : Nat) (L : Mask p) (x : Fin p) : Int := if L x then unitCredit t else 0
structure Pays (t : Nat) (L R : Mask p) (x y : Fin p) (W U : Request p) (v : Int) : Prop where
  left : port t L x - port t R y ≤ v
  right : port t R y - port t L x ≤ v
  active : U.length < W.length → 2*unitCredit t - port t L x - port t R y ≤ v
theorem credit_exists (ins : Within S W) (l : Part L S) (r : Part R S)
    (w : Walk x W U y) (t : Nat) :
    ∃ g h, Earn t S L x g ∧ Earn t S R y h ∧
      (g ≠ 0 → U.length < W.length ∨ R y) ∧
      (h ≠ 0 → U.length < W.length ∨ L x) ∧ Pays t L R x y W U (g+h) := by
  have pos : 0 ≤ unitCredit t := Int.ofNat_nonneg _
  by_cases act : U.length < W.length
  · have a := w.source act ins
    have c : S y := w.rev.source (by simpa using act) (by simpa [Within] using ins)
    refine ⟨unitCredit t-port t L x,unitCredit t-port t R y,?_,?_,fun _ => .inl act,
      fun _ => .inl act,?_⟩
    · by_cases e : L x
      · exact ⟨.inl (by simp [port,e]),fun _ => a⟩
      · exact ⟨.inr ⟨e,by simp [port,e,unitCredit]⟩,fun _ => a⟩
    · by_cases e : R y
      · exact ⟨.inl (by simp [port,e]),fun _ => c⟩
      · exact ⟨.inr ⟨e,by simp [port,e,unitCredit]⟩,fun _ => c⟩
    · constructor <;> unfold port <;> split <;> split <;> omega
  obtain ⟨ey,_,_⟩ := w.fixed (by have := w.size; omega)
  subst y
  have z (D : Mask p) : Earn t S D x 0 := ⟨.inl rfl,fun h => False.elim (h rfl)⟩
  by_cases a : L x <;> by_cases b : R x
  · exact ⟨0,0,z _,z _,by simp,by simp,by constructor <;> simp [port,a,b,act]⟩
  · refine ⟨0,unitCredit t,z _,⟨.inr ⟨b,rfl⟩,fun _ => l _ a⟩,by simp,fun _ => .inr a,?_⟩
    constructor <;> simp only [port,if_pos a,if_neg b] <;> omega
  · refine ⟨unitCredit t,0,⟨.inr ⟨a,rfl⟩,fun _ => r _ b⟩,z _,fun _ => .inr b,by simp,?_⟩
    constructor <;> simp only [port,if_neg a,if_pos b] <;> omega
  · exact ⟨0,0,z _,z _,by simp,by simp,by constructor <;> simp [port,a,b,act]⟩
theorem Bag.project (bag : Bag t L R S W u) (w : Walk x W U y)
    (solid : ¬ Divide t L R S W u) :
    ∃ v, Bag t L R S U v ∧ Pays t L R x y W U
      (costOf t S u - costOf t S v + W.length - U.length) := by
  obtain ⟨g,h,lc,rc,lreq,rreq,pay⟩ := credit_exists bag.inside bag.left bag.right w t
  have small : num S = 1 → 0 ≤ debit u g h W U := by
    intro one
    have lt : ¬U.length < W.length := fun h => by have := w.two_pegs h bag.inside; omega
    obtain ⟨e,_,_⟩ := w.fixed (by have := w.size; omega)
    subst y
    have gn : g=0 := by
      by_cases nz : g=0
      · exact nz
      have r := bag.right _ ((lreq nz).resolve_left lt)
      obtain ⟨_,_,_,_,_,⟨z,zs,no,_⟩,_⟩ := bag.zone
      have ne : x ≠ z := fun eq => no (eq ▸ (lreq nz).resolve_left lt)
      have mem : minus S z x := ⟨r,ne⟩
      have pos : 0 < num (minus S z) := List.length_pos_of_mem ((has x).mpr mem)
      have := num_sub zs; omega
    have hn : h=0 := by
      by_cases nz : h=0
      · exact nz
      have l := bag.left _ ((rreq nz).resolve_left lt)
      obtain ⟨_,_,_,_,⟨z,zs,no,_⟩,_⟩ := bag.zone
      have ne : x ≠ z := fun eq => no (eq ▸ (rreq nz).resolve_left lt)
      have mem : minus S z x := ⟨l,ne⟩
      have pos : 0 < num (minus S z) := List.length_pos_of_mem ((has x).mpr mem)
      have := num_sub zs; omega
    have := bag.tiny one
    have := w.size
    unfold debit; omega
  refine ⟨debit u g h W U,⟨bag.left,bag.right,fun M h => bag.inside M (w.sub.subset h),?_,small⟩,?_⟩
  · obtain ⟨A,B,C,eq,left,right,f⟩ := bag.zone
    subst W
    obtain ⟨j,P,Z,e,ab,r⟩ := w.cut
    subst U
    obtain ⟨i,X,Y,e,l,m⟩ := ab.cut
    subst P
    have lp := can_pay solid f right (l.append m) r lc (fun nz => by
      simpa only [List.length_append] using lreq nz)
    have s : ¬Divide t R L S (C.reverse++B.reverse++A.reverse) u := by
      intro d; exact solid (by simpa [List.append_assoc] using d.turn)
    have rp := can_pay s f.rev left.rev (r.rev.append m.rev) l.rev rc (fun nz => by
      simp only [List.length_append,List.length_reverse] at *
      rcases rreq nz with q|q
      · exact .inl (by omega)
      · exact .inr q)
    apply f.delete l m r lc rc left right lp
    simp only [Paid,List.length_append,List.length_reverse] at rp ⊢; omega
  · rw [show costOf t S u - costOf t S (debit u g h W U) + W.length - U.length =
        g+h by unfold costOf debit; omega]
    exact pay
end Hanoi.Replay.AllPegWitness

open Classical
namespace Hanoi.Replay.AllPegWitness
open Essential Gates Prepared
variable {p t : Nat} {x y z : Fin p} {L R S D E : Mask p}
  {A B C W U V P Q X Y Z : Request p} {M : Mask p} {b u : Int}
variable {g h : Int} {a r : Nat}
variable {r₁ r₂ k k' : Nat} {c d e : Int}
@[simp] theorem link_blank : link t (blank (p:=p)) = 0 := by simp [link,cap]
inductive Chain (t : Nat) : Mask p → Mask p → Request p → Nat → Int → Prop
  | single {L R S : Mask p} {W : Request p} {u : Int} (b : Bag t L R S W u) :
      Chain t L R W (rankOf S) (costOf t S u)
  | glue {L D R : Mask p} {A B : Request p} {i j : Nat} {c d : Int}
      (l : Chain t L D A i c) (r : Chain t D R B j d) :
      Chain t L R (A++B) (i+j) (c+d-link t D)
theorem Chain.turn (q : Chain t L R W k c) : Chain t R L W.reverse k c := by
  induction q with
  | single b => exact .single b.turn
  | @glue _ _ _ _ _ i j u v _ _ l r =>
    rw [List.reverse_append,Nat.add_comm i j,Int.add_comm u v]
    exact .glue r l
theorem Chain.extendR (q : Chain t L R W k c) (sub : Part E R) (prep : Within R P) :
    Chain t L E (W++P) k c := by
  induction q with
  | single b => exact .single (b.extendR sub prep)
  | glue l _ _ ih =>
    rw [List.append_assoc]
    exact .glue l (ih sub prep)
theorem Chain.empty (q : Chain t L R [] k c) : link t R ≤ c := by
  generalize eq : ([] : Request p) = W at q
  induction q with
  | @single _ _ _ V _ b =>
    subst V
    exact b.empty
  | glue _ _ l r =>
    rw [eq_comm,List.append_eq_nil_iff] at eq
    have := l eq.1.symm
    have := r eq.2.symm
    omega
def Side (t : Nat) (L R : Mask p) (W : Request p) (k : Nat) (c : Int) : Prop :=
  Chain t L R W k c ∨ (L=blank ∧ R=blank ∧ W=[] ∧ k=0 ∧ c=0)
theorem Side.turn (q : Side t L R W k c) : Side t R L W.reverse k c := by
  rcases q with w|⟨rfl,rfl,rfl,rfl,rfl⟩
  · exact .inl w.turn
  · exact .inr ⟨rfl,rfl,rfl,rfl,rfl⟩
theorem Side.join (q : Side t L D A r₁ c) (r : Chain t D R B r₂ d) :
    Chain t L R (A++B) (r₁+r₂) (c+d-link t D) := by
  rcases q with w|⟨rfl,rfl,rfl,rfl,rfl⟩
  · exact .glue w r
  · simpa using r
theorem Side.before (q : Side t D R B r₂ d) (l : Chain t L D A r₁ c) :
    Chain t L R (A++B) (r₁+r₂) (c+d-link t D) := by
  rcases q with w|⟨rfl,rfl,rfl,rfl,rfl⟩
  · exact .glue l w
  · simpa using l
def Reduce (t : Nat) (L R : Mask p) (W : Request p) (k : Nat) (c : Int) : Prop :=
  ∀ {P Q i j l r}, Side t blank L P i l → Side t R blank Q j r →
    ∃ k' b, Chain t blank blank (P++W++Q) k' b ∧
      k' < i+k+j ∧ b ≤ l+c+r-link t L-link t R
theorem Reduce.left (red : Reduce t L D A r₁ c) (b : Chain t D R B r₂ d) :
    Reduce t L R (A++B) (r₁+r₂) (c+d-link t D) := by
  intro P Q i j l r pre post
  obtain ⟨k,u,net,lt,le⟩ := red pre (.inl (post.before b))
  exact ⟨k,u,by simpa [List.append_assoc] using net,by omega,by omega⟩
theorem Reduce.right (red : Reduce t D R B r₂ d) (a : Chain t L D A r₁ c) :
    Reduce t L R (A++B) (r₁+r₂) (c+d-link t D) := by
  intro P Q i j l r pre post
  obtain ⟨k,u,net,lt,le⟩ := red (.inl (pre.join a)) post
  exact ⟨k,u,by simpa [List.append_assoc] using net,by omega,by omega⟩
theorem full_or_pin (sub : Part L S) : L=S ∨ Pin S L [] := by
  by_cases h : ∀ i, S i → L i
  · exact .inl (by funext i; exact propext ⟨sub i,h i⟩)
  simp only [Classical.not_forall,Classical.not_imp] at h
  obtain ⟨i,s,no⟩ := h
  exact .inr ⟨i,s,no,by simp [Free]⟩
theorem attach (old : Old t p) (pre : Side t blank L P k c)
    (outside : Part L E) (inner : Part D E) (privatePeg : Pin E D [])
    (inside : Within E A) (bound : Limit t L A b) :
    ∃ i l, Chain t blank D (P++A) i l ∧ i ≤ k+rankOf E ∧
      l ≤ c + (link t E-low t E+b) - link t L := by
  obtain ⟨x,s,no,f⟩ := privatePeg
  have privatePeg : Pin E D [] := ⟨x,s,no,f⟩
  rcases full_or_pin outside with eq|priv
  · subst L
    have lower : low t E ≤ b := limit_full bound
    rcases pre with net|⟨_,e,_⟩
    · exact ⟨_,_,net.extendR inner inside,by omega,by omega⟩
    · subst E; exact False.elim s
  · have right := limit_here old s inner (W:=A.reverse) (by simpa [Within] using inside)
    have bag : Bag t L D E A (b+low t E) := by
      refine ⟨outside,inner,inside,Zone.start priv privatePeg ⟨b,low t E,bound,right,by omega⟩,?_⟩
      intro _
      have := limit_nil bound
      have h : 0 ≤ low t E := Int.ofNat_nonneg _
      omega
    exact ⟨_,_,pre.join (.single bag),by omega,by unfold costOf; omega⟩
theorem attachRight (old : Old t p) (post : Side t R blank Q k c)
    (outside : Part R E) (inner : Part D E) (privatePeg : Pin E D [])
    (inside : Within E A) (bound : Limit t R A.reverse b) :
    ∃ i l, Chain t D blank (A++Q) i l ∧ i ≤ k+rankOf E ∧
      l ≤ c + (link t E-low t E+b) - link t R := by
  obtain ⟨i,l,net,h,e⟩ := attach old post.turn outside inner privatePeg
    (A:=A.reverse) (by simpa [Within] using inside) bound
  exact ⟨i,l,by simpa using net.turn,h,e⟩
theorem balance (e : num E+1=num S) (f : num D+1=num S)
    (i : num L+1=num E) (t : Nat) (sum : g+h ≤ u+1) :
    rankOf E + rankOf D < rankOf S ∧
    (link t E-low t E+g) + (link t D-low t D+h) - link t L ≤ costOf t S u := by
  have d : num D=num L+1 := by omega
  have s : num S=num L+2 := by omega
  constructor
  · unfold rankOf
    rw [← i,d,s,Nat.pow_succ 3 (num L+1)]
    have := Nat.pow_pos (show 0 < 3 by decide) (n:=num L+1)
    omega
  · unfold costOf link low
    rw [← i,d,s]
    have := second t (num L)
    omega
theorem Divide.reduce (div : Divide t L R S W u) (bag : Bag t L R S W u)
    (old : Old t p) : Reduce t L R W (rankOf S) (costOf t S u) := by
  obtain ⟨x,y,A,B,rfl,sx,nl,sy,nr,ne,fa,fb,l,r,bl,br,sum⟩ := div
  let E := minus S x
  let F := minus S y
  let I := minus E y
  have e : Part L E := fun z h => ⟨bag.left z h,fun eq => nl (eq ▸ h)⟩
  have f : Part R F := fun z h => ⟨bag.right z h,fun eq => nr (eq ▸ h)⟩
  have ie : Part I E := fun _ h => h.1
  have jf : Part I F := fun _ h => ⟨h.1.1,h.2⟩
  have ey : E y := ⟨sy,ne.symm⟩
  have fx : F x := ⟨sx,ne⟩
  have privE : Pin E I [] := ⟨y,ey,fun h => h.2 rfl,by simp [Free]⟩
  have privF : Pin F I [] := ⟨x,fx,fun h => h.1.2 rfl,by simp [Free]⟩
  have iA : Within E A := by
    intro M m z h
    exact ⟨bag.inside M (List.mem_append_left _ m) _ h,fun eq => fa M m (eq ▸ h)⟩
  have iB : Within F B := by
    intro M m z h
    exact ⟨bag.inside M (List.mem_append_right _ m) _ h,fun eq => fb M m (eq ▸ h)⟩
  intro P Q k j b d pre post
  obtain ⟨r₁,c₁,left,h₁,b₁⟩ := attach old pre e ie privE iA bl
  obtain ⟨r₂,c₂,right,h₂,b₂⟩ := attachRight old post f jf privF iB br
  obtain ⟨rank,pay⟩ := balance (E:=E) (D:=F) (L:=I) (num_sub sx) (num_sub sy)
    (num_sub ey) t sum
  refine ⟨r₁+r₂,c₁+c₂-link t I,?_,?_,?_⟩
  · simpa only [List.append_assoc] using left.glue right
  · omega
  · omega
theorem Pays.join (a : Pays t L D x z A X g) (b : Pays t D R z y B Y h)
    (l : X.length ≤ A.length) (_r : Y.length ≤ B.length) :
    Pays t L R x y (A++B) (X++Y) (g+h) := by
  obtain ⟨p,q,e⟩ := a
  obtain ⟨s,d,f⟩ := b
  refine ⟨by omega,by omega,?_⟩
  simp only [List.length_append]
  intro lt
  by_cases yes : X.length < A.length
  · have := e yes; omega
  · have := f (by omega); omega
theorem Chain.step (net : Chain t L R W k c) (old : Old t p) (walk : Walk x W U y) :
    Reduce t L R W k c ∨
      ∃ b, Chain t L R U k b ∧ Pays t L R x y W U (c-b+W.length-U.length) := by
  induction net generalizing x y U with
  | @single L R S W u bag =>
    by_cases div : Divide t L R S W u
    · exact .inl (div.reduce bag old)
    · obtain ⟨v,newBag,pay⟩ := bag.project walk div
      exact .inr ⟨_,.single newBag,pay⟩
  | @glue L D R A B i j a b left right ihL ihR =>
    obtain ⟨z,X,Y,rfl,l,r⟩ := walk.cut
    rcases ihL l with red|⟨c,nl,pl⟩
    · exact .inl (red.left right)
    rcases ihR r with red|⟨d,nr,pr⟩
    · exact .inl (red.right left)
    refine .inr ⟨_,nl.glue nr,?_⟩
    have e : a+b-link t D-(c+d-link t D) + (A++B).length - (X++Y).length =
        (a-c+A.length-X.length)+(b-d+B.length-Y.length) := by
      simp only [List.length_append]; omega
    rw [e]
    exact pl.join pr l.size r.size
end Hanoi.Replay.AllPegWitness

open Classical
namespace Hanoi.Replay.AllPegWitness
open Essential Gates Prepared
variable {p t : Nat} {x y z : Fin p} {L R S D E : Mask p}
  {A B C W U V P Q X Y Z : Request p} {M : Mask p} {b u : Int}
variable {g h : Int} {a r : Nat}
variable {r₁ r₂ k k' : Nat} {c d e : Int}
theorem peel {n length : Nat} (emit : Emits (1+n) [] W length) :
    ∃ x y U, Walk x W U y ∧ U.length < W.length ∧ Emits n [] U U.length := by
  obtain ⟨c,zs,rd,all,_⟩ := emit
  rw [← stack_lower_upper (r:=1) (m:=n) c] at rd
  obtain ⟨xs,ys,U,l,r,⟨_,hit,hit'⟩,_⟩ := Gates.splitAt rd
  have seen : Visits xs 0 := (hit 0).mp (all _)
  obtain ⟨_,mem,_⟩ := seen
  have pos := List.length_pos_of_mem mem
  refine ⟨_,_,_,Walk.of_reads l,?_,_,ys,r,fun i => (hit' i).mp (all _),?_⟩
  · have := l.length; omega
  · simpa using r.length.symm
theorem zero_emits {length : Nat} (emit : Emits 0 [] W length) : W=[] := by
  obtain ⟨c,zs,rd,_,_⟩ := emit
  cases zs with
  | nil => cases rd; rfl
  | cons z zs => exact Fin.elim0 z.1
theorem Reduce.closed (cut : Reduce t blank blank W k c) :
    ∃ k' b, Chain t blank blank W k' b ∧ k' < k ∧ b ≤ c := by
  have emp : Side t (blank (p:=p)) blank [] 0 0 := .inr ⟨rfl,rfl,rfl,rfl,rfl⟩
  simpa using cut emp emp
theorem chain_bound (old : Old t p) (n : Nat) (k : Nat)
    (net : Chain t blank blank W k c) (emit : Emits n [] W W.length) :
    2*unitCredit t*n ≤ (W.length : Int)+c := by
  induction n generalizing W k c with
  | zero =>
    have e := zero_emits emit
    subst W
    have h := net.empty
    simpa using h
  | succ n lower =>
    induction k using Nat.strongRecOn generalizing W c with
    | ind k ih =>
      rw [Nat.add_comm n 1] at emit
      obtain ⟨x,y,U,walk,lt,tail⟩ := peel emit
      rcases net.step old walk with cut|⟨b,next,pay⟩
      · obtain ⟨k',b,next,less,le⟩ := cut.closed
        rw [Nat.add_comm 1 n] at emit
        have bound := ih k' less next emit
        omega
      · have paid := pay.active lt
        have empty (z : Fin p) : port t blank z = 0 := by
          unfold port
          exact if_neg (fun h => h)
        simp only [empty] at paid
        have h := lower k next tail
        rw [Int.natCast_succ,Int.mul_add,Int.mul_one]
        omega
theorem first_chain (old : Old t p) (x : Fin p) (W : Request p) :
    Chain t blank blank W (rankOf (whole (p:=p))) (cap (t+1) p) := by
  let S : Mask p := whole
  have f : Pin S blank [] := ⟨x,trivial,fun h => h,by simp [Free]⟩
  have introL (A : Request p) : Limit t blank A (low t S) :=
    limit_here old (x:=x) (S:=S) trivial (fun _ _ => trivial) (fun _ _ _ _ => trivial)
  have bag : Bag t blank blank S W (low t S + low t S) := by
    refine ⟨fun _ _ => trivial,fun _ _ => trivial,fun _ _ _ _ => trivial,
      Zone.start f f ⟨_,_,introL _,introL _,by omega⟩,?_⟩
    intro _
    have : 0 ≤ low t S := Int.ofNat_nonneg _
    omega
  have eq : costOf t S (low t S+low t S) = cap (t+1) p := by
    unfold costOf link
    rw [show num S = p from num_whole]
    omega
  rw [← eq]
  exact .single bag
theorem upgrade : Upgrade := by
  intro t ih p n c xs leg all
  cases n with
  | zero => simp
  | succ n =>
    obtain ⟨W,rd⟩ := (no_requests c xs).mpr leg
    have len : W.length = xs.length := by simpa using rd.length
    have old : Old t p := fun a _ => ih a
    have paid := chain_bound old (n+1) _ (first_chain old (c 0) W)
      ⟨c,xs,rd,all,len.symm⟩
    rw [len] at paid
    rw [Nat.pow_succ,Nat.mul_comm _ 2]
    have eq : 2*unitCredit t*((n+1 : Nat) : Int) =
        ((2*2^t*(n+1) : Nat) : Int) := by simp [unitCredit]
    rw [eq] at paid
    omega
end Hanoi.Replay.AllPegWitness

namespace Hanoi
open Propagation Replay.AllPegWitness
theorem all_plans_exist (i n : Nat) : ∃ f, Plan i n f := by
  induction i with
  | zero => exact ⟨_,.three n⟩
  | succ i ih =>
    obtain ⟨g,large⟩ := ih
    by_cases h : n = 0
    · exact ⟨0,h.symm ▸ Plan.empty i⟩
    · exact ⟨_,by simpa using Plan.split (Nat.pos_of_ne_zero h) (.empty i) large⟩
noncomputable def frameStewart (p n : Nat) :=
  (least_witness (all_plans_exist (p-3) n)).choose
theorem frameStewart_spec (i n : Nat) :
    Plan i n (frameStewart (i+3) n) ∧ ∀ f, Plan i n f → frameStewart (i+3) n ≤ f := by
  exact (least_witness (all_plans_exist i n)).choose_spec
def FrameStewartRecurrence (F : Nat → Nat → Nat) : Prop :=
  (∀ n, F 3 n = 2^n-1) ∧
  (∀ i, F (i+4) 0 = 0) ∧
  (∀ i u k, 0 < k → F (i+4) (u+k) ≤ 2*F (i+4) u + F (i+3) k) ∧
  (∀ i n, 0 < n → ∃ u k, 0 < k ∧ n = u+k ∧ F (i+4) n = 2*F (i+4) u + F (i+3) k)
theorem frameStewart_recurrence : FrameStewartRecurrence frameStewart := by
  have split (i u k : Nat) (hk : 0 < k) :
      frameStewart (i+4) (u+k) ≤ 2*frameStewart (i+4) u + frameStewart (i+3) k :=
    (frameStewart_spec (i+1) _).2 _ (.split hk (frameStewart_spec (i+1) u).1
      (frameStewart_spec i k).1)
  refine ⟨?_,fun i => Nat.eq_zero_of_le_zero ((frameStewart_spec (i+1) 0).2 0 (.empty i)),
    split,?_⟩
  · have base : ∀ n f, Plan 0 n f → f = 2^n-1 := by
      intro n f h
      cases h
      rfl
    exact fun n => base n _ (frameStewart_spec 0 n).1
  intro i
  suffices step : ∀ n f, Plan (i+1) n f → 0 < n → f = frameStewart (i+4) n →
      ∃ u k, 0 < k ∧ n = u+k ∧
        frameStewart (i+4) n = 2*frameStewart (i+4) u + frameStewart (i+3) k from
    fun n hn => step n _ (frameStewart_spec (i+1) n).1 hn rfl
  intro n f plan hn eq
  cases plan with
  | empty => omega
  | @split _ u k a b hk small large =>
    have first : frameStewart (i+4) u ≤ a := (frameStewart_spec (i+1) u).2 _ small
    have second := (frameStewart_spec i k).2 _ large
    exact ⟨u,k,hk,rfl,Nat.le_antisymm (split i u k hk) (by omega)⟩
theorem FrameStewartRecurrence.unique {F G : Nat → Nat → Nat} (f : FrameStewartRecurrence F)
    (g : FrameStewartRecurrence G) (p n : Nat) (hp : 3 ≤ p) : F p n = G p n := by
  obtain ⟨i,rfl⟩ : ∃ i, p = i+3 := ⟨p-3,by omega⟩
  induction i generalizing n with
  | zero => exact (f.1 n).trans (g.1 n).symm
  | succ i lower =>
    change F (i+4) n = G (i+4) n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases zero : n = 0
      · rw [zero,f.2.1,g.2.1]
      obtain ⟨u,k,hk,ek,ef⟩ := f.2.2.2 i n (by omega)
      obtain ⟨v,j,hj,ej,eg⟩ := g.2.2.2 i n (by omega)
      have hf := f.2.2.1 i v j hj
      have hg := g.2.2.1 i u k hk
      rw [← ej,ih v (by omega),lower j (by omega)] at hf
      rw [← ek,← ih u (by omega),← lower k (by omega)] at hg
      omega
theorem frameStewart_distance (i n : Nat) : distance i n = frameStewart (i+3) n :=
  Nat.le_antisymm ((tower upgrade i n).2.1 _ (frameStewart_spec i n).1)
    ((frameStewart_spec i n).2 _ (tower upgrade i n).1)
theorem frame_stewart_exact (p n : Nat) (hp : 3 ≤ p) (a b : Fin p) (ab : a ≠ b) :
    (∃ ms : List (Move n p), LegalPath (fun _ => a) ms ∧
      run (fun _ => a) ms = (fun _ => b) ∧ ms.length = frameStewart p n) ∧
    (∀ ms : List (Move n p), LegalPath (fun _ => a) ms →
      run (fun _ => a) ms = (fun _ => b) → frameStewart p n ≤ ms.length) := by
  obtain ⟨i,rfl⟩ : ∃ i, p = i+3 := ⟨p-3,by omega⟩
  have lower := tower_lower i n a b ab
  rw [frameStewart_distance] at lower
  obtain ⟨ms,leg,last,len⟩ := (frameStewart_spec i n).1.transfer a b
  exact ⟨⟨ms,leg,last,Nat.le_antisymm len (lower ms leg last)⟩,lower⟩
end Hanoi

end

namespace TowerPort
open OMA.S_wpc_frame_stewart_conjecture

theorem three (n : ℕ) : fs 3 n = 2^n - 1 := by rw [fs]

theorem fs_zero (p : ℕ) : fs p 0 = 0 := by
  rcases p with _|(_|(_|(_|i)))
  all_goals rw [fs] <;> simp

theorem fs_one (p : ℕ) (hp : 3 ≤ p := by omega) : fs p 1 = 1 := by
  rcases p with _|(_|(_|(_|i)))
  all_goals first | omega | rw [fs] <;> simp

theorem split_le (i u k : ℕ) (hu : 0 < u) (hk : 0 < k) :
    fs (i+4) (u+k) ≤ 2*fs (i+4) u + fs (i+3) k := by
  rw [fs, if_neg (by omega)]
  apply Nat.sInf_le
  exact ⟨⟨u,Finset.mem_Ico.mpr ⟨hu,by omega⟩⟩, by simp⟩

theorem split_attained (i n : ℕ) (hn : 2 ≤ n) :
    ∃ u k, 0<u ∧ 0<k ∧ n=u+k ∧ fs (i+4) n = 2* fs (i+4) u+fs (i+3) k := by
  let v : Finset.Ico 1 n := ⟨1, Finset.mem_Ico.mpr ⟨le_rfl,hn⟩⟩
  let f := fun j : Finset.Ico 1 n => 2 * fs (i+4) j.1 + fs (i+3) (n-j.1)
  have hne : (Set.range f).Nonempty := ⟨f v,v,rfl⟩
  obtain ⟨j,hj⟩ := Nat.sInf_mem hne
  have bounds := Finset.mem_Ico.mp j.2
  refine ⟨j.1,n-j.1,bounds.1,by omega,by omega,?_⟩
  rw [fs, if_neg (by omega)]
  exact hj.symm

/-- More pegs cannot increase the official recurrence. This is a fact about
the recurrence alone, so it does not assume the optimality being proved. -/
theorem extra_peg (p n : ℕ) (hp : 3 ≤ p) :
    fs (p + 1) n ≤ fs p n := by
  induction n using Nat.strongRecOn generalizing p with
  | ind n ih =>
    by_cases hn : 2 ≤ n
    · by_cases h : p = 3
      · subst p
        obtain ⟨r, rfl⟩ : ∃ r, n = r + 2 := ⟨n - 2, by omega⟩
        have hsplit := split_le 0 1 (r + 1) (by decide) (by omega)
        rw [show 1 + (r + 1) = r + 2 by omega, fs_one 4, three] at hsplit
        rw [three, Nat.pow_succ 2 (r + 1)]
        have pow := Nat.pow_le_pow_right (n := 2) (by decide) (show 1 ≤ r + 1 by omega)
        rw [Nat.pow_one] at pow
        exact hsplit.trans (by omega)
      · obtain ⟨i, rfl⟩ : ∃ i, p = i + 4 := ⟨p - 4, by omega⟩
        obtain ⟨u, k, hu, hk, rfl, eq⟩ := split_attained i n hn
        have small := ih u (by omega) (i + 4) (by omega)
        have big := ih k (by omega) (i + 3) (by omega)
        rw [eq]
        exact (split_le (i + 1) u k hu hk).trans
          (Nat.add_le_add (Nat.mul_le_mul_left 2 small) big)
    · rcases show n = 0 ∨ n = 1 by omega with rfl | rfl
      · rw [fs_zero, fs_zero]
      · rw [fs_one (p+1), fs_one p]

/-- The list model also permits the empty first part. Its price is just the
cost on one fewer peg, which cannot undercut the official minimum. -/
theorem recurrence : Hanoi.FrameStewartRecurrence fs := by
  refine ⟨three, fun i ↦ fs_zero _, ?_, ?_⟩
  · intro i u k hk
    by_cases hu : u = 0
    · subst u
      rw [Nat.zero_add, fs_zero, Nat.mul_zero, Nat.zero_add]
      exact extra_peg (i + 3) k (by omega)
    · exact split_le i u k (by omega) hk
  · intro i n hn
    by_cases he : n = 1
    · subst n
      refine ⟨0, 1, Nat.zero_lt_one, rfl, ?_⟩
      rw [fs_zero, fs_one (i+4), fs_one (i+3)]
    · obtain ⟨u, k, _, hk, eq, hs⟩ := split_attained i n (by omega)
      exact ⟨u, k, hk, eq, hs⟩

theorem value_eq (p n : ℕ) (hp : 3 ≤ p) :
    fs p n = Hanoi.frameStewart p n :=
  Hanoi.FrameStewartRecurrence.unique recurrence Hanoi.frameStewart_recurrence p n hp

variable {n p : ℕ}
theorem placeEq (c : Hanoi.Board n p) (d : Fin n) (b : Fin p) :
    Hanoi.place c d b = Function.update c d b := by
  funext i
  by_cases hi : i = d <;> simp [Hanoi.place,hi]

theorem toReach (c : Hanoi.Board n p) (ms : List (Hanoi.Move n p)) (h : Hanoi.LegalPath c ms) :
    ReachIn c (Hanoi.run c ms) ms.length := by
  induction ms generalizing c with
  | nil => exact ⟨[c],rfl,rfl,rfl, by simp⟩
  | cons m ms ih =>
    rcases m with ⟨d,b⟩
    obtain ⟨l,hl,hh,ht,hchain⟩ := ih (Hanoi.place c d b) h.2
    cases l with
    | nil => simp at hh
    | cons y ys =>
      have eq : y = Hanoi.place c d b := Option.some.inj hh
      subst y
      refine ⟨c::Hanoi.place c d b::ys,by simp only [List.length_cons] at *; omega,rfl,?_,?_⟩
      · simpa [Hanoi.run] using ht
      · exact List.isChain_cons_cons.mpr ⟨⟨d,b,Ne.symm h.1.1,placeEq ..,h.1.2⟩,hchain⟩

theorem ofChain (tail : List (Hanoi.Board n p)) (x y : Hanoi.Board n p)
    (last : (x::tail).getLast? = some y) (chain : (x::tail).IsChain Move) :
    ∃ ms, Hanoi.LegalPath x ms ∧ Hanoi.run x ms = y ∧ ms.length = tail.length := by
  induction tail generalizing x with
  | nil =>
    exact ⟨[],trivial,Option.some.inj last,rfl⟩
  | cons z zs ih =>
    obtain ⟨⟨d,b,hb,eq,hlegal⟩,hc⟩ := List.isChain_cons_cons.mp chain
    rw [← placeEq] at eq
    subst z
    obtain ⟨ms,hl,hr,hlen⟩ := ih _ (by simpa using last) hc
    exact ⟨(d,b)::ms,⟨⟨Ne.symm hb,hlegal⟩,hl⟩,hr,congrArg Nat.succ hlen⟩

theorem ofReach (x y : Hanoi.Board n p) (m : ℕ) (h : ReachIn x y m) :
    ∃ ms, Hanoi.LegalPath x ms ∧ Hanoi.run x ms = y ∧ ms.length = m := by
  obtain ⟨l,hl,hh,ht,hchain⟩ := h
  cases l with
  | nil => simp at hh
  | cons z zs =>
    have eq : z = x := Option.some.inj hh
    subst z
    rw [← Nat.succ.inj hl]
    exact ofChain zs x y ht hchain

end TowerPort

open TowerPort OMA.S_wpc_frame_stewart_conjecture

theorem OMA.solution : type_of% @OMA.S_wpc_frame_stewart_conjecture.main := by
  intro p hp n
  have h3 : 3 ≤ p := by omega
  let a : Fin p := ⟨0, by omega⟩
  let b : Fin p := ⟨p-1, by omega⟩
  have ab : a ≠ b := by
    intro e
    have := congrArg Fin.val e
    dsimp [a,b] at this
    omega
  obtain ⟨⟨ms,hl,hr,hlen⟩,lower⟩ := Hanoi.frame_stewart_exact p n h3 a b ab
  rw [value_eq p n h3]
  let S := {m : ℕ | ∃ (_ : 0 < p), ReachIn (fun _ : Fin n => a) (fun _ => b) m}
  change sInf S = Hanoi.frameStewart p n
  have mem : Hanoi.frameStewart p n ∈ S := by
    refine ⟨by omega, ?_⟩
    have h := toReach _ _ hl
    rwa [hr,hlen] at h
  refine Nat.le_antisymm (Nat.sInf_le mem) ?_
  obtain ⟨_,h⟩ := Nat.sInf_mem (show S.Nonempty from ⟨_,mem⟩)
  obtain ⟨xs,hx,hy,hz⟩ := ofReach _ _ _ h
  exact (lower xs hx hy).trans_eq hz

