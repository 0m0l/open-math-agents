import OMAStatements.S_wp_vertex_coloring_game
import Mathlib

/-
The losing interval construction and the two strategies below are from
Cinna Davis's solved-conjectures project, Zhu’s vertex coloring game questions.
https://itsdavis.com/ and https://github.com/1337isnot1337/solved-conjectures/blob/main/results/zhu-coloring-game/reversal.md
https://github.com/1337isnot1337/solved-conjectures/tree/d1f6b6026bf600cc730547dfcf244f7b195c28ce/results/zhu-coloring-game
Source modules from lean/Conjectures/ZhuColoringGame at the same revision.
Adapted to the pinned version of Lean, combined into one file, and applied to
the two palettes using a proof that the strategies agree with AliceWinsFrom.

MIT License

Copyright (c) 2026 Repository contributors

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

-- Game
section
/-!
# The vertex coloring game on a finite simple graph

Positions are partial colorings `V → Option (Fin n)` with palette `Fin n`.
A move colors a blank vertex with a color absent from its colored neighbours.
Alice moves first from the empty board.  The play is won by Alice when every
vertex is colored and by Bob as soon as some blank vertex has no available color.

`AliceWinsIn G R t p` / `BobWinsIn G R t p` are the inductive winning-strategy
predicates for the game restricted to the vertex set `R` (moves only in `R`,
termination tested in `R`); `t = true` means Alice is to move.  The real game is
the case `R = Set.univ`.
-/


namespace ZhuColoringGame

open Set

variable {V : Type*} {n : ℕ}

/-- A position of the coloring game with palette `Fin n`. -/
abbrev Pos (V : Type*) (n : ℕ) := V → Option (Fin n)

section Defs
variable (G : SimpleGraph V)

/-- Coloring the blank vertex `v` with `a` is legal. -/
def Legal (p : Pos V n) (v : V) (a : Fin n) : Prop :=
  p v = none ∧ ∀ w, G.Adj v w → p w ≠ some a

/-- Some blank vertex of `R` has no available color. -/
def BlockedIn (R : Set V) (p : Pos V n) : Prop :=
  ∃ v ∈ R, p v = none ∧ ∀ a : Fin n, ∃ w, G.Adj v w ∧ p w = some a

/-- Every vertex of `R` is colored. -/
def CompleteIn (R : Set V) (p : Pos V n) : Prop := ∀ v ∈ R, p v ≠ none

/-- Adjacent colored vertices have distinct colors. -/
def Proper (p : Pos V n) : Prop := ∀ v w a, G.Adj v w → p v = some a → p w ≠ some a

variable [DecidableEq V]

/-- The position after coloring `v` with `a`. -/
def play (p : Pos V n) (v : V) (a : Fin n) : Pos V n := Function.update p v (some a)

/-- Alice has a winning strategy in the game restricted to `R`; `true` = Alice to move. -/
inductive AliceWinsIn (R : Set V) : Bool → Pos V n → Prop
  | done {t : Bool} {p : Pos V n} : CompleteIn R p → AliceWinsIn R t p
  | alice {p : Pos V n} (v : V) (a : Fin n) : ¬ BlockedIn G R p → v ∈ R → Legal G p v a →
      AliceWinsIn R false (play p v a) → AliceWinsIn R true p
  | bob {p : Pos V n} : ¬ BlockedIn G R p →
      (∀ v ∈ R, ∀ a, Legal G p v a → AliceWinsIn R true (play p v a)) → AliceWinsIn R false p

/-- Bob has a winning strategy in the game restricted to `R`; `true` = Alice to move. -/
inductive BobWinsIn (R : Set V) : Bool → Pos V n → Prop
  | blocked {t : Bool} {p : Pos V n} : BlockedIn G R p → BobWinsIn R t p
  | bob {p : Pos V n} (v : V) (a : Fin n) : v ∈ R → Legal G p v a →
      BobWinsIn R true (play p v a) → BobWinsIn R false p
  | alice {p : Pos V n} : ¬ CompleteIn R p →
      (∀ v ∈ R, ∀ a, Legal G p v a → BobWinsIn R false (play p v a)) → BobWinsIn R true p

/-- Alice wins the coloring game on `G` with `n` colors (empty board, Alice first). -/
def AliceWins (n : ℕ) : Prop :=
  AliceWinsIn G Set.univ true (fun _ : V => (none : Option (Fin n)))

/-- Bob wins the coloring game on `G` with `n` colors (empty board, Alice first). -/
def BobWins (n : ℕ) : Prop :=
  BobWinsIn G Set.univ true (fun _ : V => (none : Option (Fin n)))

/-- The game chromatic number: the least palette size with which Alice wins. -/
noncomputable def gameChromaticNumber : ℕ := sInf {n : ℕ | AliceWins G n}

end Defs

variable {G : SimpleGraph V} [DecidableEq V]

@[simp] lemma play_self (p : Pos V n) (v : V) (a : Fin n) : play p v a v = some a := by
  simp [play]

lemma play_ne {p : Pos V n} {v w : V} (a : Fin n) (h : w ≠ v) : play p v a w = p w := by
  simp [play, h]

lemma play_apply (p : Pos V n) (v : V) (a : Fin n) (w : V) :
    play p v a w = if w = v then some a else p w := by
  by_cases h : w = v <;> simp [play, h]

lemma play_eq_none {p : Pos V n} {v w : V} {a : Fin n} :
    play p v a w = none ↔ w ≠ v ∧ p w = none := by
  by_cases h : w = v <;> simp [play_apply, h]

lemma play_eq_some {p : Pos V n} {v w : V} {a b : Fin n} :
    play p v a w = some b ↔ (w = v ∧ a = b) ∨ (w ≠ v ∧ p w = some b) := by
  by_cases h : w = v <;> simp [play_apply, h]

omit [DecidableEq V] in
lemma Legal.ne {p : Pos V n} {v : V} {a : Fin n} (hl : Legal G p v a) {x : V} {b : Fin n}
    (hx : p x = some b) : x ≠ v := by
  rintro rfl; rw [hl.1] at hx; cases hx

lemma play_of_some {p : Pos V n} {v : V} {a : Fin n} (hl : Legal G p v a) {x : V} {b : Fin n}
    (hx : p x = some b) : play p v a x = some b := by
  rw [play_ne _ (hl.ne hx)]; exact hx

lemma play_keep {p : Pos V n} {v : V} {a : Fin n} (hv : p v = none) {x : V} {b : Fin n}
    (hx : p x = some b) : play p v a x = some b := by
  rw [play_ne _ (by rintro rfl; rw [hv] at hx; cases hx)]; exact hx

lemma play_ne_none {p : Pos V n} {v x : V} {a : Fin n} (hx : p x ≠ none) :
    play p v a x ≠ none := by
  by_cases h : x = v
  · subst h; simp
  · rw [play_ne _ h]; exact hx

lemma play_comm {p : Pos V n} {v w : V} {a b : Fin n} (h : v ≠ w) :
    play (play p v a) w b = play (play p w b) v a := by
  unfold play; exact Function.update_comm h _ _ _

lemma Legal.play_other {p : Pos V n} {x y : V} {a b : Fin n} (hx : Legal G p x a)
    (hy : Legal G p y b) (hxy : x ≠ y) (hadj : ¬ G.Adj y x ∨ a ≠ b) :
    Legal G (play p x a) y b := by
  refine ⟨by rw [play_ne _ (Ne.symm hxy)]; exact hy.1, fun w hw => ?_⟩
  by_cases hwx : w = x
  · subst hwx; rw [play_self]
    rcases hadj with h | h
    · exact absurd hw h
    · exact fun h' => h (Option.some.inj h')
  · rw [play_ne _ hwx]; exact hy.2 w hw

lemma Proper.play {p : Pos V n} (hp : Proper G p) {v : V} {a : Fin n} (h : Legal G p v a) :
    Proper G (play p v a) := by
  intro x y c hxy hx hy
  rw [play_eq_some] at hx hy
  rcases hx with ⟨rfl, rfl⟩ | ⟨hxv, hx⟩ <;> rcases hy with ⟨rfl, hc⟩ | ⟨hyv, hy⟩
  · exact G.irrefl hxy
  · exact h.2 y hxy hy
  · subst hc; exact h.2 x hxy.symm hx
  · exact hp x y c hxy hx hy

lemma BlockedIn.play {R : Set V} {p : Pos V n} (hb : BlockedIn G R p) {v : V} {a : Fin n}
    (h : Legal G p v a) : BlockedIn G R (play p v a) := by
  obtain ⟨u, hu, hun, hall⟩ := hb
  have huv : u ≠ v := by
    rintro rfl
    obtain ⟨w, hw, hwa⟩ := hall a
    exact h.2 w hw hwa
  refine ⟨u, hu, by rw [play_ne _ huv]; exact hun, fun c => ?_⟩
  obtain ⟨w, hw, hwc⟩ := hall c
  have hwv : w ≠ v := by rintro rfl; rw [h.1] at hwc; cases hwc
  exact ⟨w, hw, by rw [play_ne _ hwv]; exact hwc⟩

lemma not_blocked_of_play {R : Set V} {p : Pos V n} {v : V} {a : Fin n} (h : Legal G p v a)
    (hb : ¬ BlockedIn G R (play p v a)) : ¬ BlockedIn G R p := fun h' => hb (h'.play h)

/-! ### Blank counts -/

/-- Number of blank vertices of `S`. -/
noncomputable def blanks (S : Set V) (p : Pos V n) : ℕ := {v | v ∈ S ∧ p v = none}.ncard

lemma blanks_play_mem [Finite V] {S : Set V} {p : Pos V n} {v : V} {a : Fin n} (hv : v ∈ S)
    (hb : p v = none) : blanks S (play p v a) + 1 = blanks S p := by
  unfold blanks
  have : {w | w ∈ S ∧ play p v a w = none} = {w | w ∈ S ∧ p w = none} \ {v} := by
    ext w; simp only [play_eq_none, mem_ofPred_eq, mem_sdiff, mem_singleton_iff]; tauto
  rw [this]
  exact Set.ncard_sdiff_singleton_add_one ⟨hv, hb⟩ (Set.toFinite _)

lemma blanks_play_not_mem {S : Set V} {p : Pos V n} {v : V} {a : Fin n} (hv : v ∉ S) :
    blanks S (play p v a) = blanks S p := by
  unfold blanks
  congr 1; ext w; simp only [play_eq_none, mem_ofPred_eq]
  constructor
  · rintro ⟨h1, -, h3⟩; exact ⟨h1, h3⟩
  · rintro ⟨h1, h3⟩; exact ⟨h1, fun h => hv (h ▸ h1), h3⟩

lemma blanks_play_lt [Finite V] {S : Set V} {p : Pos V n} {v : V} {a : Fin n} (hv : v ∈ S)
    (hb : p v = none) : blanks S (play p v a) < blanks S p := by
  have := blanks_play_mem (a := a) hv hb; omega

omit [DecidableEq V] in
lemma exists_blank_of_blanks_ne_zero {S : Set V} {p : Pos V n} (h : blanks S p ≠ 0) :
    ∃ v ∈ S, p v = none := by
  obtain ⟨v, hv⟩ := Set.nonempty_of_ncard_ne_zero h
  exact ⟨v, hv.1, hv.2⟩

omit [DecidableEq V] in
lemma blanks_eq_zero [Finite V] {S : Set V} {p : Pos V n} :
    blanks S p = 0 ↔ CompleteIn S p := by
  unfold blanks CompleteIn
  rw [Set.ncard_eq_zero (Set.toFinite _)]
  constructor
  · intro h v hv hn
    have : v ∈ ({v | v ∈ S ∧ p v = none} : Set V) := ⟨hv, hn⟩
    rw [h] at this; exact this
  · intro h; ext v; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    exact h v

lemma Even.blanks_play [Finite V] {S : Set V} {p : Pos V n} {v : V} {a : Fin n} (hv : v ∈ S)
    (hb : p v = none) (h : Even (blanks S p)) : ¬ Even (blanks S (play p v a)) := by
  have := blanks_play_mem (a := a) hv hb
  rw [← this] at h
  intro h'; exact Nat.not_even_one ((Nat.even_add.mp h).mp h')

lemma Odd.blanks_play [Finite V] {S : Set V} {p : Pos V n} {v : V} {a : Fin n} (hv : v ∈ S)
    (hb : p v = none) (h : ¬ Even (blanks S p)) : Even (blanks S (play p v a)) := by
  have := blanks_play_mem (a := a) hv hb
  rw [← this] at h
  by_contra h'
  exact h (by rcases Nat.not_even_iff_odd.mp h' with ⟨k, hk⟩; exact ⟨k + 1, by omega⟩)

/-! ### Exclusivity and determinacy -/

theorem AliceWinsIn.not_bobWinsIn {R : Set V} {t : Bool} {p : Pos V n}
    (ha : AliceWinsIn G R t p) (hb : BobWinsIn G R t p) : False := by
  induction ha with
  | done hc =>
    cases hb with
    | blocked h => obtain ⟨v, hv, hn, -⟩ := h; exact hc v hv hn
    | bob v a hv hl _ => exact hc v hv hl.1
    | alice hnc _ => exact hnc hc
  | alice v a hnb hv hl _ ih =>
    cases hb with
    | blocked h => exact hnb h
    | alice _ hall => exact ih (hall v hv a hl)
  | bob hnb _ ih =>
    cases hb with
    | blocked h => exact hnb h
    | bob v a hv hl h => exact ih v hv a hl h

omit [DecidableEq V] in
lemma exists_legal_of_not_blocked {R : Set V} {p : Pos V n} (hnb : ¬ BlockedIn G R p)
    {v : V} (hv : v ∈ R) (hn : p v = none) : ∃ a, Legal G p v a := by
  by_contra h
  push Not at h
  apply hnb
  refine ⟨v, hv, hn, fun a => ?_⟩
  have := h a
  simp only [Legal, hn, true_and, not_forall, not_not] at this
  obtain ⟨w, hw, hwa⟩ := this
  exact ⟨w, hw, hwa⟩

/-- Finite coloring games are determined. -/
theorem bobWinsIn_of_not_aliceWinsIn [Finite V] (R : Set V) :
    ∀ (t : Bool) (p : Pos V n), ¬ AliceWinsIn G R t p → BobWinsIn G R t p := by
  suffices ∀ N, ∀ (t : Bool) (p : Pos V n), blanks R p = N →
      ¬ AliceWinsIn G R t p → BobWinsIn G R t p from fun t p => this _ t p rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro t p hN hA
  by_cases hc : CompleteIn R p
  · exact absurd (AliceWinsIn.done hc) hA
  by_cases hbl : BlockedIn G R p
  · exact BobWinsIn.blocked hbl
  cases t with
  | true =>
    refine BobWinsIn.alice hc (fun v hv a hl => ih _ ?_ _ _ rfl ?_)
    · rw [← hN]; exact blanks_play_lt hv hl.1
    · exact fun h => hA (AliceWinsIn.alice v a hbl hv hl h)
  | false =>
    by_contra hB
    apply hA
    refine AliceWinsIn.bob hbl (fun v hv a hl => ?_)
    by_contra h'
    exact hB (BobWinsIn.bob v a hv hl (ih _ (by rw [← hN]; exact blanks_play_lt hv hl.1) _ _ rfl h'))

theorem bobWins_iff_not_aliceWins [Finite V] (n : ℕ) : BobWins G n ↔ ¬ AliceWins G n :=
  ⟨fun hb ha => ha.not_bobWinsIn hb, fun h => bobWinsIn_of_not_aliceWinsIn _ _ _ h⟩

/-! ### Locality -/

/-- `p` and `p'` agree on `R` and on all neighbours of blank vertices of `R`. -/
def Agree (G : SimpleGraph V) (R : Set V) (p p' : Pos V n) : Prop :=
  (∀ v ∈ R, p v = p' v) ∧ ∀ v ∈ R, p v = none → ∀ w, G.Adj v w → p w = p' w

omit [DecidableEq V] in
lemma Agree.legal_iff {R : Set V} {p p' : Pos V n} (h : Agree G R p p') {v : V} (hv : v ∈ R)
    (a : Fin n) : Legal G p v a ↔ Legal G p' v a := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(h.1 v hv) ▸ h1, fun w hw => ?_⟩
    rw [← h.2 v hv h1 w hw]; exact h2 w hw
  · rintro ⟨h1, h2⟩
    have h1' : p v = none := (h.1 v hv).trans h1
    refine ⟨h1', fun w hw => ?_⟩
    rw [h.2 v hv h1' w hw]; exact h2 w hw

omit [DecidableEq V] in
lemma Agree.blocked_iff {R : Set V} {p p' : Pos V n} (h : Agree G R p p') :
    BlockedIn G R p ↔ BlockedIn G R p' := by
  constructor
  · rintro ⟨v, hv, hn, hall⟩
    refine ⟨v, hv, (h.1 v hv) ▸ hn, fun a => ?_⟩
    obtain ⟨w, hw, hwa⟩ := hall a
    exact ⟨w, hw, (h.2 v hv hn w hw) ▸ hwa⟩
  · rintro ⟨v, hv, hn, hall⟩
    have hn' : p v = none := (h.1 v hv).trans hn
    refine ⟨v, hv, hn', fun a => ?_⟩
    obtain ⟨w, hw, hwa⟩ := hall a
    exact ⟨w, hw, (h.2 v hv hn' w hw).trans hwa⟩

omit [DecidableEq V] in
lemma Agree.complete_iff {R : Set V} {p p' : Pos V n} (h : Agree G R p p') :
    CompleteIn R p ↔ CompleteIn R p' := by
  constructor
  · intro hc v hv; rw [← h.1 v hv]; exact hc v hv
  · intro hc v hv; rw [h.1 v hv]; exact hc v hv

lemma Agree.play₂ {R : Set V} {p p' : Pos V n} (h : Agree G R p p') {v : V} (a : Fin n) :
    Agree G R (play p v a) (play p' v a) := by
  constructor
  · intro w hw
    by_cases hwv : w = v
    · subst hwv; simp
    · rw [play_ne _ hwv, play_ne _ hwv]; exact h.1 w hw
  · intro w hw hn x hx
    rw [play_eq_none] at hn
    by_cases hxv : x = v
    · subst hxv; simp
    · rw [play_ne _ hxv, play_ne _ hxv]; exact h.2 w hw hn.2 x hx

lemma Agree.play_out {R : Set V} {p : Pos V n} {v : V} (hv : v ∉ R)
    (hnb : ∀ u ∈ R, p u = none → ¬ G.Adj u v) (a : Fin n) : Agree G R p (play p v a) := by
  constructor
  · intro w hw; rw [play_ne (v := v) _ (fun h : w = v => hv (h ▸ hw))]
  · intro w hw hn x hx
    rw [play_ne (v := v) _ (fun h : x = v => hnb w hw hn (h ▸ hx))]

theorem AliceWinsIn.agree {R : Set V} {t : Bool} {p : Pos V n} (ha : AliceWinsIn G R t p) :
    ∀ {p'}, Agree G R p p' → AliceWinsIn G R t p' := by
  induction ha with
  | done hc => intro p' h; exact AliceWinsIn.done (h.complete_iff.mp hc)
  | alice v a hnb hv hl _ ih =>
    intro p' h
    exact AliceWinsIn.alice v a (fun hb => hnb (h.blocked_iff.mpr hb)) hv
      ((h.legal_iff hv a).mp hl) (ih (h.play₂ a))
  | bob hnb _ ih =>
    intro p' h
    exact AliceWinsIn.bob (fun hb => hnb (h.blocked_iff.mpr hb))
      (fun v hv a hl => ih v hv a ((h.legal_iff hv a).mpr hl) (h.play₂ a))

theorem BobWinsIn.agree {R : Set V} {t : Bool} {p : Pos V n} (hb : BobWinsIn G R t p) :
    ∀ {p'}, Agree G R p p' → BobWinsIn G R t p' := by
  induction hb with
  | blocked hbl => intro p' h; exact BobWinsIn.blocked (h.blocked_iff.mp hbl)
  | bob v a hv hl _ ih =>
    intro p' h
    exact BobWinsIn.bob v a hv ((h.legal_iff hv a).mp hl) (ih (h.play₂ a))
  | alice hnc _ ih =>
    intro p' h
    exact BobWinsIn.alice (fun hc => hnc (h.complete_iff.mpr hc))
      (fun v hv a hl => ih v hv a ((h.legal_iff hv a).mpr hl) (h.play₂ a))

/-! ### Enlarging the region when everything else is colored -/

theorem AliceWinsIn.mono {R R' : Set V} {t : Bool} {p : Pos V n} (ha : AliceWinsIn G R t p)
    (hRR : R ⊆ R') (hout : ∀ v ∈ R', v ∉ R → p v ≠ none) : AliceWinsIn G R' t p := by
  induction ha with
  | @done t p hc =>
    exact AliceWinsIn.done (fun v hv => by by_cases h : v ∈ R; exacts [hc v h, hout v hv h])
  | @alice p v a hnb hv hl _ ih =>
    refine AliceWinsIn.alice v a ?_ (hRR hv) hl (ih ?_)
    · rintro ⟨u, hu, hun, hall⟩
      by_cases h : u ∈ R
      · exact hnb ⟨u, h, hun, hall⟩
      · exact hout u hu h hun
    · intro w hw hwR; rw [play_ne (v := v) _ (fun h : w = v => hwR (h ▸ hv))]; exact hout w hw hwR
  | @bob p hnb _ ih =>
    refine AliceWinsIn.bob ?_ (fun v hv a hl => ?_)
    · rintro ⟨u, hu, hun, hall⟩
      by_cases h : u ∈ R
      · exact hnb ⟨u, h, hun, hall⟩
      · exact hout u hu h hun
    · have hvR : v ∈ R := by by_contra h; exact hout v hv h hl.1
      refine ih v hvR a hl ?_
      intro w hw hwR; rw [play_ne (v := v) _ (fun h : w = v => hwR (h ▸ hvR))]; exact hout w hw hwR

theorem BobWinsIn.mono {R R' : Set V} {t : Bool} {p : Pos V n} (hb : BobWinsIn G R t p)
    (hRR : R ⊆ R') (hout : ∀ v ∈ R', v ∉ R → p v ≠ none) : BobWinsIn G R' t p := by
  induction hb with
  | @blocked t p hbl =>
    obtain ⟨u, hu, hun, hall⟩ := hbl
    exact BobWinsIn.blocked ⟨u, hRR hu, hun, hall⟩
  | @bob p v a hv hl _ ih =>
    refine BobWinsIn.bob v a (hRR hv) hl (ih ?_)
    intro w hw hwR; rw [play_ne (v := v) _ (fun h : w = v => hwR (h ▸ hv))]; exact hout w hw hwR
  | @alice p hnc _ ih =>
    refine BobWinsIn.alice (fun hc => hnc (fun v hv => hc v (hRR hv))) (fun v hv a hl => ?_)
    have hvR : v ∈ R := by by_contra h; exact hout v hv h hl.1
    refine ih v hvR a hl ?_
    intro w hw hwR; rw [play_ne (v := v) _ (fun h : w = v => hwR (h ▸ hvR))]; exact hout w hw hwR

/-! ### Invariant (strategy) lemmas -/

theorem aliceWinsIn_of_inv [Finite V] (R : Set V) (I : Pos V n → Prop)
    (hnb : ∀ p, I p → ¬ BlockedIn G R p)
    (hstep : ∀ p, I p → ∀ v ∈ R, ∀ a, Legal G p v a →
      CompleteIn R (play p v a) ∨ ∃ v' ∈ R, ∃ a', Legal G (play p v a) v' a' ∧
        I (play (play p v a) v' a')) :
    ∀ p, I p → AliceWinsIn G R false p := by
  suffices ∀ N, ∀ p, blanks R p = N → I p → AliceWinsIn G R false p from
    fun p => this _ p rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro p hN hI
  refine AliceWinsIn.bob (hnb p hI) (fun v hv a hl => ?_)
  rcases hstep p hI v hv a hl with hc | ⟨v', hv', a', hl', hI'⟩
  · exact AliceWinsIn.done hc
  · refine AliceWinsIn.alice v' a' (not_blocked_of_play hl' (hnb _ hI')) hv' hl'
      (ih _ ?_ _ rfl hI')
    rw [← hN]
    exact lt_trans (blanks_play_lt hv' hl'.1) (blanks_play_lt hv hl.1)

theorem bobWinsIn_of_inv [Finite V] (R : Set V) (J : Pos V n → Prop)
    (hnc : ∀ p, J p → ¬ CompleteIn R p)
    (hstep : ∀ p, J p → ∀ v ∈ R, ∀ a, Legal G p v a →
      BlockedIn G R (play p v a) ∨ ∃ v' ∈ R, ∃ a', Legal G (play p v a) v' a' ∧
        (BlockedIn G R (play (play p v a) v' a') ∨ J (play (play p v a) v' a'))) :
    ∀ p, J p → BobWinsIn G R true p := by
  suffices ∀ N, ∀ p, blanks R p = N → J p → BobWinsIn G R true p from
    fun p => this _ p rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro p hN hJ
  refine BobWinsIn.alice (hnc p hJ) (fun v hv a hl => ?_)
  rcases hstep p hJ v hv a hl with hb | ⟨v', hv', a', hl', hb' | hJ'⟩
  · exact BobWinsIn.blocked hb
  · exact BobWinsIn.bob v' a' hv' hl' (BobWinsIn.blocked hb')
  · refine BobWinsIn.bob v' a' hv' hl' (ih _ ?_ _ rfl hJ')
    rw [← hN]
    exact lt_trans (blanks_play_lt hv' hl'.1) (blanks_play_lt hv hl.1)

/-! ### Bob pairs moves outside a region -/

/-- No blank vertex of `R` is adjacent to a blank vertex of `E`. -/
def NoBlankEdge (G : SimpleGraph V) (R E : Set V) (p : Pos V n) : Prop :=
  ∀ u ∈ R, p u = none → ∀ w ∈ E, p w = none → ¬ G.Adj u w

lemma NoBlankEdge.play {R E : Set V} {p : Pos V n} (h : NoBlankEdge G R E p) (v : V) (a : Fin n) :
    NoBlankEdge G R E (play p v a) := by
  intro u hu hun w hw hwn
  rw [play_eq_none] at hun hwn
  exact h u hu hun.2 w hw hwn.2

theorem bobWinsIn_pair [Finite V] {R R' : Set V} (hRR : R ⊆ R') :
    ∀ p : Pos V n, NoBlankEdge G R (R' \ R) p →
      (BobWinsIn G R false p → Even (blanks (R' \ R) p) → BobWinsIn G R' false p) ∧
      (BobWinsIn G R true p → Even (blanks (R' \ R) p) → BobWinsIn G R' true p) ∧
      (BobWinsIn G R true p → ¬ Even (blanks (R' \ R) p) → BobWinsIn G R' false p) := by
  suffices ∀ N, ∀ p : Pos V n, blanks R' p = N → NoBlankEdge G R (R' \ R) p →
      (BobWinsIn G R false p → Even (blanks (R' \ R) p) → BobWinsIn G R' false p) ∧
      (BobWinsIn G R true p → Even (blanks (R' \ R) p) → BobWinsIn G R' true p) ∧
      (BobWinsIn G R true p → ¬ Even (blanks (R' \ R) p) → BobWinsIn G R' false p) from
    fun p => this _ p rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro p hN hE
  have hlt : ∀ {v a}, v ∈ R' → p v = none → blanks R' (play p v a) < N := fun hv hn => by
    rw [← hN]; exact blanks_play_lt hv hn
  -- the three parts
  refine ⟨?_, ?_, ?_⟩
  · intro hb hev
    cases hb with
    | blocked hbl =>
      obtain ⟨u, hu, hun, hall⟩ := hbl
      exact BobWinsIn.blocked ⟨u, hRR hu, hun, hall⟩
    | bob v a hv hl h =>
      refine BobWinsIn.bob v a (hRR hv) hl ?_
      refine ((ih _ (hlt (hRR hv) hl.1) _ rfl (hE.play v a)).2.1 h) ?_
      rwa [blanks_play_not_mem (fun h' => h'.2 hv)]
  · intro hb hev
    cases hb with
    | blocked hbl =>
      obtain ⟨u, hu, hun, hall⟩ := hbl
      exact BobWinsIn.blocked ⟨u, hRR hu, hun, hall⟩
    | alice hnc hall =>
      refine BobWinsIn.alice (fun hc => hnc (fun v hv => hc v (hRR hv))) (fun v hv a hl => ?_)
      by_cases hvR : v ∈ R
      · refine ((ih _ (hlt hv hl.1) _ rfl (hE.play v a)).1 (hall v hvR a hl)) ?_
        rwa [blanks_play_not_mem (fun h' => h'.2 hvR)]
      · have hag : Agree G R p (play p v a) :=
          Agree.play_out hvR (fun u hu hun huv => hE u hu hun v ⟨hv, hvR⟩ hl.1 huv) a
        refine ((ih _ (hlt hv hl.1) _ rfl (hE.play v a)).2.2
          (BobWinsIn.alice hnc hall |>.agree hag)) ?_
        exact Even.blanks_play ⟨hv, hvR⟩ hl.1 hev
  · intro hb hodd
    have hne : blanks (R' \ R) p ≠ 0 := fun h => hodd (h ▸ ⟨0, rfl⟩)
    obtain ⟨w, hw, hwn⟩ := exists_blank_of_blanks_ne_zero hne
    by_cases hbl : BlockedIn G R' p
    · exact BobWinsIn.blocked hbl
    obtain ⟨a, hl⟩ := exists_legal_of_not_blocked hbl hw.1 hwn
    refine BobWinsIn.bob w a hw.1 hl ?_
    have hag : Agree G R p (play p w a) :=
      Agree.play_out hw.2 (fun u hu hun huv => hE u hu hun w hw hwn huv) a
    refine ((ih _ (hlt hw.1 hwn) _ rfl (hE.play w a)).2.1 (hb.agree hag)) ?_
    exact Odd.blanks_play hw hwn hodd

/-! ### Alice answers in the same region -/

lemma AliceWinsIn.not_blocked_false {R : Set V} {p : Pos V n} (h : AliceWinsIn G R false p) :
    ¬ BlockedIn G R p := by
  cases h with
  | done hc => rintro ⟨v, hv, hn, -⟩; exact hc v hv hn
  | bob hnb _ => exact hnb

theorem aliceWinsIn_union [Finite V] {R₁ R₂ : Set V} (hdis : Disjoint R₁ R₂) :
    ∀ p : Pos V n, NoBlankEdge G R₁ R₂ p → AliceWinsIn G R₁ false p → AliceWinsIn G R₂ false p →
      Even (blanks R₁ p) → Even (blanks R₂ p) → AliceWinsIn G (R₁ ∪ R₂) false p := by
  suffices ∀ N, ∀ p : Pos V n, blanks (R₁ ∪ R₂) p = N → NoBlankEdge G R₁ R₂ p →
      AliceWinsIn G R₁ false p → AliceWinsIn G R₂ false p →
      Even (blanks R₁ p) → Even (blanks R₂ p) → AliceWinsIn G (R₁ ∪ R₂) false p from
    fun p => this _ p rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro p hN hE h1 h2 e1 e2
  have hnb : ¬ BlockedIn G (R₁ ∪ R₂) p := by
    rintro ⟨u, hu | hu, hun, hall⟩
    · exact h1.not_blocked_false ⟨u, hu, hun, hall⟩
    · exact h2.not_blocked_false ⟨u, hu, hun, hall⟩
  refine AliceWinsIn.bob hnb (fun v hv a hl => ?_)
  -- generic reply step, for the region containing v
  have key : ∀ {S T : Set V}, v ∈ S → AliceWinsIn G S false p → AliceWinsIn G T false p →
      Even (blanks S p) → Even (blanks T p) → (S = R₁ ∧ T = R₂ ∨ S = R₂ ∧ T = R₁) →
      AliceWinsIn G (R₁ ∪ R₂) true (play p v a) := by
    intro S T hvS hS hT eS eT hST
    have hdST : Disjoint S T := by
      rcases hST with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [hdis, hdis.symm]
    have hvT : v ∉ T := fun hvT => Set.disjoint_left.mp hdST hvS hvT
    have hnoST : ∀ u ∈ T, p u = none → ¬ G.Adj u v := by
      intro u hu hun huv
      rcases hST with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hE v hvS hl.1 u hu hun huv.symm
      · exact hE u hu hun v hvS hl.1 huv
    have hT' : AliceWinsIn G T false (play p v a) := hT.agree (Agree.play_out hvT hnoST a)
    have eT' : Even (blanks T (play p v a)) := by rwa [blanks_play_not_mem hvT]
    have oS : ¬ Even (blanks S (play p v a)) := Even.blanks_play hvS hl.1 eS
    cases hS with
    | done hc => exact absurd hl.1 (hc v hvS)
    | bob _ hall =>
      cases hall v hvS a hl with
      | done hc =>
        exfalso; apply oS
        rw [blanks_eq_zero.mpr hc]; exact ⟨0, rfl⟩
      | alice v' a' hnb' hv' hl' hS' =>
        have hv'T : v' ∉ T := fun hv'T => Set.disjoint_left.mp hdST hv' hv'T
        have hnoST' : ∀ u ∈ T, play p v a u = none → ¬ G.Adj u v' := by
          intro u hu hun huv
          have hv'n : p v' = none := (play_eq_none.mp hl'.1).2
          have hun' := (play_eq_none.mp hun).2
          rcases hST with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hE v' hv' hv'n u hu hun' huv.symm
          · exact hE u hu hun' v' hv' hv'n huv
        have hT'' := hT'.agree (Agree.play_out hv'T hnoST' a')
        have eT'' : Even (blanks T (play (play p v a) v' a')) := by
          rwa [blanks_play_not_mem hv'T]
        have eS'' : Even (blanks S (play (play p v a) v' a')) := Odd.blanks_play hv' hl'.1 oS
        have hlt : blanks (R₁ ∪ R₂) (play (play p v a) v' a') < N := by
          have hv'U : v' ∈ R₁ ∪ R₂ := by
            rcases hST with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            exacts [Or.inl hv', Or.inr hv']
          rw [← hN]
          exact lt_trans (blanks_play_lt hv'U hl'.1) (blanks_play_lt hv hl.1)
        refine AliceWinsIn.alice v' a' ?_ ?_ hl' ?_
        · intro hb
          obtain ⟨u, hu, hun, hall'⟩ := hb.play hl'
          rcases hST with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rcases hu with hu | hu
            · exact hS'.not_blocked_false ⟨u, hu, hun, hall'⟩
            · exact hT''.not_blocked_false ⟨u, hu, hun, hall'⟩
          · rcases hu with hu | hu
            · exact hT''.not_blocked_false ⟨u, hu, hun, hall'⟩
            · exact hS'.not_blocked_false ⟨u, hu, hun, hall'⟩
        · rcases hST with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          exacts [Or.inl hv', Or.inr hv']
        · rcases hST with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ih _ hlt _ rfl ((hE.play v a).play v' a') hS' hT'' eS'' eT''
          · exact ih _ hlt _ rfl ((hE.play v a).play v' a') hT'' hS' eT'' eS''
  rcases hv with hv | hv
  · exact key hv h1 h2 e1 e2 (Or.inl ⟨rfl, rfl⟩)
  · exact key hv h2 h1 e2 e1 (Or.inr ⟨rfl, rfl⟩)

/-! ### A won game yields a proper coloring -/

omit [DecidableEq V] in
lemma colorable_of_complete {p : Pos V n} (hc : CompleteIn Set.univ p) (hp : Proper G p) :
    G.Colorable n := by
  refine ⟨SimpleGraph.Coloring.mk (fun v => (p v).get (Option.isSome_iff_ne_none.mpr
    (hc v trivial))) ?_⟩
  intro v w hvw heq
  apply hp v w ((p v).get (Option.isSome_iff_ne_none.mpr (hc v trivial))) hvw (by simp)
  rw [← Option.some_get (Option.isSome_iff_ne_none.mpr (hc w trivial)), ← heq, Option.some_get]

theorem AliceWinsIn.colorable {t : Bool} {p : Pos V n}
    (ha : AliceWinsIn G Set.univ t p) (hp : Proper G p) : G.Colorable n := by
  induction ha with
  | done hc => exact colorable_of_complete hc hp
  | alice v a _ _ hl _ ih => exact ih (hp.play hl)
  | @bob p hnb hall ih =>
    by_cases hc : CompleteIn Set.univ p
    · exact colorable_of_complete hc hp
    · simp only [CompleteIn, not_forall, not_not] at hc
      obtain ⟨v, -, hvn⟩ := hc
      obtain ⟨a, hl⟩ := exists_legal_of_not_blocked hnb trivial hvn
      exact ih v trivial a hl (hp.play hl)

/-! ### Parity via a fixed-point-free involution -/

theorem even_ncard_of_invol {W : Type*} (σ : W → W) (hσ : ∀ x, σ (σ x) = x) :
    ∀ (S : Set W), S.Finite → (∀ x ∈ S, σ x ∈ S ∧ σ x ≠ x) → Even S.ncard := by
  suffices ∀ N, ∀ (S : Set W), S.Finite → S.ncard = N → (∀ x ∈ S, σ x ∈ S ∧ σ x ≠ x) →
      Even N from fun S hS h => this _ S hS rfl h
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro S hS hN hinv
  rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · rw [Set.ncard_empty] at hN; subst hN; exact ⟨0, rfl⟩
  · have hsub : ({x, σ x} : Set W) ⊆ S := by
      intro y hy
      rcases hy with rfl | hy
      · exact hx
      · rw [Set.mem_singleton_iff] at hy; subst hy; exact (hinv x hx).1
    have h2 : ({x, σ x} : Set W).ncard = 2 := Set.ncard_pair (hinv x hx).2.symm
    have hcard := Set.ncard_sdiff_add_ncard_of_subset hsub hS
    rw [h2, hN] at hcard
    have := ih _ (by omega) (S \ {x, σ x}) (hS.sdiff) rfl (by
      intro y hy
      simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hy ⊢
      refine ⟨⟨(hinv y hy.1).1, fun h => hy.2.2 ?_, fun h => hy.2.1 ?_⟩, (hinv y hy.1).2⟩
      · rw [← h, hσ]
      · rw [← hσ y, h, hσ])
    obtain ⟨r, hr⟩ := this
    exact ⟨r + 1, by omega⟩

omit [DecidableEq V] in
lemma blanks_of_all_blank {S : Set V} {p : Pos V n} (h : ∀ v ∈ S, p v = none) :
    blanks S p = S.ncard := by
  unfold blanks; congr 1; ext v; simp only [Set.mem_ofPred_eq]
  exact ⟨fun h' => h'.1, fun h' => ⟨h', h v h'⟩⟩

/-! ### Available colors from few forbidden colors -/

open Classical in
/-- The colors present on neighbours of `v`. -/
noncomputable def forb (G : SimpleGraph V) (p : Pos V n) (v : V) : Finset (Fin n) :=
  Finset.univ.filter (fun a => ∃ w, G.Adj v w ∧ p w = some a)

omit [DecidableEq V] in
lemma mem_forb {p : Pos V n} {v : V} {a : Fin n} :
    a ∈ forb G p v ↔ ∃ w, G.Adj v w ∧ p w = some a := by
  classical
  simp [forb]

omit [DecidableEq V] in
lemma legal_iff_not_mem_forb {p : Pos V n} {v : V} {a : Fin n} (hv : p v = none) :
    Legal G p v a ↔ a ∉ forb G p v := by
  rw [mem_forb]; simp [Legal, hv]

lemma exists_not_mem_of_card_lt {s : Finset (Fin n)} (h : s.card < n) : ∃ a, a ∉ s := by
  by_contra hc
  push Not at hc
  have : s = Finset.univ := Finset.eq_univ_iff_forall.mpr hc
  rw [this, Finset.card_univ, Fintype.card_fin] at h
  exact lt_irrefl _ h

omit [DecidableEq V] in
lemma exists_legal_of_forb_card {p : Pos V n} {v : V} (hv : p v = none)
    (h : (forb G p v).card < n) : ∃ a, Legal G p v a := by
  obtain ⟨a, ha⟩ := exists_not_mem_of_card_lt h
  exact ⟨a, (legal_iff_not_mem_forb hv).mpr ha⟩

lemma forb_play_subset {p : Pos V n} {v x : V} {a : Fin n} :
    forb G (play p v a) x ⊆ insert a (forb G p x) := by
  intro c hc
  rw [mem_forb] at hc
  obtain ⟨w, hw, hwc⟩ := hc
  rw [play_eq_some] at hwc
  rcases hwc with ⟨-, rfl⟩ | ⟨-, hwc⟩
  · exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (mem_forb.mpr ⟨w, hw, hwc⟩)

lemma forb_card_play_le {p : Pos V n} {v x : V} {a : Fin n} :
    (forb G (play p v a) x).card ≤ (forb G p x).card + 1 :=
  (Finset.card_le_card forb_play_subset).trans (Finset.card_insert_le _ _)

lemma forb_play_of_mem {p : Pos V n} {v x : V} {a : Fin n} (ha : a ∈ forb G p x) :
    forb G (play p v a) x ⊆ forb G p x := by
  intro c hc
  rcases Finset.mem_insert.mp (forb_play_subset hc) with rfl | h
  · exact ha
  · exact h

lemma forb_play_of_not_adj {p : Pos V n} {v x : V} {a : Fin n} (h : ¬ G.Adj x v) :
    forb G (play p v a) x ⊆ forb G p x := by
  intro c hc
  rw [mem_forb] at hc ⊢
  obtain ⟨w, hw, hwc⟩ := hc
  have hwv : w ≠ v := by rintro rfl; exact h hw
  exact ⟨w, hw, by rwa [play_ne _ hwv] at hwc⟩

end ZhuColoringGame
end

-- Graph
section
/-!
# The construction of `reversal.md`

Parameters: `k` (target chromatic number) and `h` (tree height; `h = L - 4`).
`m = k - 3`.

* `z` : the hub vertex of Section 5;
* `cl i j` : the two cliques of order `k - 1` joined to `z`;
* in each of the three copies `c : Fin 3` of the board `F`:
  `u c i` (the set `U`, 3 vertices), `a c i` (`A`, `m` vertices), `bb c i` (`B`, `m` vertices),
  `b c` (the vertex `b`), and `2k` complete binary trees `t` of height `h`, whose internal
  vertices are `node c t π` (`π` a word of length `< h`) and whose leaves are replaced by the
  fourteen-vertex gadget `lf c t w q` (`w` a word of length `h`, `q : LPos`).

Inside a leaf: core parts `X = {x 0, x 1, x 2}` and `Y = {y 0, …, y 6}`, complete bipartite;
satellite `sx` sees all of `X`; satellite `sp j` sees the pair `y (2j), y (2j+1)`.
-/


namespace ZhuColoringGame

/-- Positions inside a leaf gadget. -/
inductive LPos
  | x (i : Fin 3)
  | y (i : Fin 7)
  | sx
  | sp (j : Fin 3)
  deriving DecidableEq, Fintype

namespace LPos

/-- Core vertices. -/
def IsCore : LPos → Prop
  | x _ => True
  | y _ => True
  | _ => False

/-- Satellites. -/
def IsSat : LPos → Prop
  | sx => True
  | sp _ => True
  | _ => False

/-- Directed adjacency inside a leaf. -/
def Adj0 : LPos → LPos → Prop
  | x _, y _ => True
  | sx, x _ => True
  | sp j, y i => i.val = 2 * j.val ∨ i.val = 2 * j.val + 1
  | _, _ => False

/-- Symmetric adjacency inside a leaf. -/
def LAdj (q q' : LPos) : Prop := Adj0 q q' ∨ Adj0 q' q

end LPos

/-- The vertex type. -/
inductive Vx (k h : ℕ)
  | z
  | cl (i : Fin 2) (j : Fin (k - 1))
  | u (c : Fin 3) (i : Fin 3)
  | a (c : Fin 3) (i : Fin (k - 3))
  | bb (c : Fin 3) (i : Fin (k - 3))
  | b (c : Fin 3)
  | node (c : Fin 3) (t : Fin (2 * k)) (π : List Bool) (hπ : π.length < h)
  | lf (c : Fin 3) (t : Fin (2 * k)) (w : List Bool) (hw : w.length = h) (q : LPos)
  deriving DecidableEq

namespace Vx

variable {k h : ℕ}

/-- The set `W` of copy `c` (satellites, internal vertices, `B` and `b`). -/
def IsW (c : Fin 3) : Vx k h → Prop
  | bb c' _ => c' = c
  | b c' => c' = c
  | node c' _ _ _ => c' = c
  | lf c' _ _ _ q => c' = c ∧ q.IsSat
  | _ => False

/-- Neighbours of the hub. -/
def ZNbr : Vx k h → Prop
  | cl _ _ => True
  | bb _ _ => True
  | b _ => True
  | node _ _ _ _ => True
  | lf _ _ _ _ q => q.IsSat
  | _ => False

/-- Directed edge relation, symmetrised by `SimpleGraph.fromRel`. -/
def E0 : Vx k h → Vx k h → Prop
  | z, w => ZNbr w
  | cl i j, cl i' j' => i = i' ∧ j ≠ j'
  | u c _, w => IsW c w
  | a c _, lf c' _ _ _ q => c = c' ∧ q.IsSat
  | a c _, b c' => c = c'
  | bb c _, lf c' _ _ _ q => c = c' ∧ q.IsCore
  | b c, lf c' _ _ _ q => c = c' ∧ q.IsCore
  | node c t π _, lf c' t' w _ q => c = c' ∧ t = t' ∧ π <+: w ∧ q.IsCore
  | lf c t w _ q, lf c' t' w' _ q' => c = c' ∧ t = t' ∧ w = w' ∧ LPos.Adj0 q q'
  | _, _ => False

end Vx

open Vx

/-- The graph `G` of Section 5 (for parameters `k`, `h = L - 4`). -/
def Gr (k h : ℕ) : SimpleGraph (Vx k h) := SimpleGraph.fromRel Vx.E0

variable {k h : ℕ}

lemma gr_adj {x y : Vx k h} : (Gr k h).Adj x y ↔ x ≠ y ∧ (E0 x y ∨ E0 y x) := by
  simp [Gr, SimpleGraph.fromRel_adj]

namespace LPos

lemma ladj_symm {q q' : LPos} : LAdj q q' ↔ LAdj q' q := by unfold LAdj; tauto

@[simp] lemma ladj_x_y (i : Fin 3) (j : Fin 7) : LAdj (x i) (y j) := Or.inl trivial
@[simp] lemma ladj_y_x (i : Fin 3) (j : Fin 7) : LAdj (y j) (x i) := Or.inr trivial
@[simp] lemma ladj_sx_x (i : Fin 3) : LAdj sx (x i) := Or.inl trivial
@[simp] lemma ladj_x_sx (i : Fin 3) : LAdj (x i) sx := Or.inr trivial

lemma ladj_x {i : Fin 3} {q : LPos} : LAdj (x i) q ↔ (∃ j, q = y j) ∨ q = sx := by
  cases q <;> simp [LAdj, Adj0]

lemma ladj_y {j : Fin 7} {q : LPos} :
    LAdj (y j) q ↔ (∃ i, q = x i) ∨ ∃ s : Fin 3, q = sp s ∧ (j.val = 2 * s.val ∨ j.val = 2 * s.val + 1) := by
  cases q <;> simp [LAdj, Adj0]

lemma ladj_sx {q : LPos} : LAdj sx q ↔ ∃ i, q = x i := by
  cases q <;> simp [LAdj, Adj0]

lemma ladj_sp {s : Fin 3} {q : LPos} :
    LAdj (sp s) q ↔ ∃ j : Fin 7, q = y j ∧ (j.val = 2 * s.val ∨ j.val = 2 * s.val + 1) := by
  cases q <;> simp [LAdj, Adj0]

lemma ladj_irrefl (q : LPos) : ¬ LAdj q q := by cases q <;> simp [LAdj, Adj0]

@[simp] lemma adj0_irrefl (q : LPos) : ¬ Adj0 q q := by cases q <;> simp [Adj0]

end LPos

open LPos

@[simp] lemma isCore_x (i : Fin 3) : (LPos.x i).IsCore := trivial
@[simp] lemma isCore_y (i : Fin 7) : (LPos.y i).IsCore := trivial
@[simp] lemma isSat_sx : LPos.sx.IsSat := trivial
@[simp] lemma isSat_sp (j : Fin 3) : (LPos.sp j).IsSat := trivial
@[simp] lemma not_isCore_sx : ¬ LPos.sx.IsCore := id
@[simp] lemma not_isCore_sp (j : Fin 3) : ¬ (LPos.sp j).IsCore := id
@[simp] lemma not_isSat_x (i : Fin 3) : ¬ (LPos.x i).IsSat := id
@[simp] lemma not_isSat_y (i : Fin 7) : ¬ (LPos.y i).IsSat := id

instance : DecidablePred LPos.IsCore := fun q => by cases q <;> simp [LPos.IsCore] <;> infer_instance
instance : DecidablePred LPos.IsSat := fun q => by cases q <;> simp [LPos.IsSat] <;> infer_instance
instance (q q' : LPos) : Decidable (LPos.Adj0 q q') := by
  cases q <;> cases q' <;> simp [LPos.Adj0] <;> infer_instance
instance (q q' : LPos) : Decidable (LPos.LAdj q q') := by unfold LPos.LAdj; infer_instance

/-- Core vertices in the same part: an opposite vertex of one is opposite to the other. -/
lemma ladj_same_part : ∀ q q' r : LPos, q.IsCore → q'.IsCore → r.IsCore → ¬ LPos.LAdj q q' →
    LPos.LAdj q r → LPos.LAdj q' r := by decide

lemma core_or_sat (q : LPos) : q.IsCore ∨ q.IsSat := by cases q <;> simp
lemma not_sat_of_core {q : LPos} (h : q.IsCore) : ¬ q.IsSat := by cases q <;> simp_all
lemma not_core_of_sat {q : LPos} (h : q.IsSat) : ¬ q.IsCore := by cases q <;> simp_all


lemma adj_z {x : Vx k h} : (Gr k h).Adj z x ↔ ZNbr x := by
  cases x <;> simp [gr_adj, E0, ZNbr, IsW]

lemma adj_cl {i : Fin 2} {j : Fin (k - 1)} {x : Vx k h} :
    (Gr k h).Adj (cl i j) x ↔ x = z ∨ ∃ j', j' ≠ j ∧ x = cl i j' := by
  cases x <;> simp [gr_adj, E0, ZNbr, IsW]; aesop

lemma adj_u {c i : Fin 3} {x : Vx k h} : (Gr k h).Adj (u c i) x ↔ IsW c x := by
  cases x <;> simp [gr_adj, E0, ZNbr, IsW]

lemma adj_a {c : Fin 3} {i : Fin (k - 3)} {x : Vx k h} :
    (Gr k h).Adj (a c i) x ↔ x = b c ∨ ∃ t w hw q, LPos.IsSat q ∧ x = lf c t w hw q := by
  cases x <;> simp [gr_adj, E0, ZNbr, IsW] <;> aesop

lemma adj_bb {c : Fin 3} {i : Fin (k - 3)} {x : Vx k h} :
    (Gr k h).Adj (bb c i) x ↔ x = z ∨ (∃ j, x = u c j) ∨
      ∃ t w hw q, LPos.IsCore q ∧ x = lf c t w hw q := by
  cases x <;> simp [gr_adj, E0, ZNbr, IsW] <;> aesop

lemma adj_b {c : Fin 3} {x : Vx k h} :
    (Gr k h).Adj (b c) x ↔ x = z ∨ (∃ j, x = u c j) ∨ (∃ j, x = a c j) ∨
      ∃ t w hw q, LPos.IsCore q ∧ x = lf c t w hw q := by
  cases x <;> simp [gr_adj, E0, ZNbr, IsW] <;> aesop

lemma adj_node {c : Fin 3} {t : Fin (2 * k)} {π : List Bool} {hπ : π.length < h} {x : Vx k h} :
    (Gr k h).Adj (node c t π hπ) x ↔ x = z ∨ (∃ j, x = u c j) ∨
      ∃ w hw q, LPos.IsCore q ∧ π <+: w ∧ x = lf c t w hw q := by
  cases x <;> simp [gr_adj, E0, ZNbr, IsW] <;> aesop

lemma adj_core {c : Fin 3} {t : Fin (2 * k)} {w : List Bool} {hw : w.length = h} {q : LPos}
    (hq : q.IsCore) {x : Vx k h} :
    (Gr k h).Adj (lf c t w hw q) x ↔ (∃ q', LAdj q q' ∧ x = lf c t w hw q') ∨
      (∃ j, x = bb c j) ∨ x = b c ∨ ∃ π hπ, π <+: w ∧ x = node c t π hπ := by
  cases x <;> simp [gr_adj, E0, ZNbr, IsW, LAdj, not_sat_of_core hq] <;> aesop

lemma adj_sat {c : Fin 3} {t : Fin (2 * k)} {w : List Bool} {hw : w.length = h} {q : LPos}
    (hq : q.IsSat) {x : Vx k h} :
    (Gr k h).Adj (lf c t w hw q) x ↔ (∃ q', LAdj q q' ∧ x = lf c t w hw q') ∨
      x = z ∨ (∃ j, x = u c j) ∨ (∃ j, x = a c j) := by
  cases x <;> simp [gr_adj, E0, ZNbr, IsW, LAdj, not_core_of_sat hq] <;> aesop

/-! ### Finiteness -/

/-- Encoding of a word of bounded length. -/
def encW (h : ℕ) (π : List Bool) : Fin h → Bool := fun i => π.getD i false

lemma encW_inj {π π' : List Bool} (hl : π.length = π'.length) (he : encW h π = encW h π')
    (hh : π.length ≤ h) : π = π' := by
  apply List.ext_getElem hl
  intro i h1 h2
  have := congrFun he ⟨i, by omega⟩
  simp only [encW] at this
  rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this

/-- An injective code into a finite type. -/
def Vx.code : Vx k h → Unit ⊕ (Fin 2 × Fin (k - 1)) ⊕ (Fin 3 × Fin 3) ⊕ (Fin 3 × Fin (k - 3)) ⊕
    (Fin 3 × Fin (k - 3)) ⊕ Fin 3 ⊕ (Fin 3 × Fin (2 * k) × Fin h × (Fin h → Bool)) ⊕
    (Fin 3 × Fin (2 * k) × (Fin h → Bool) × LPos)
  | z => Sum.inl ()
  | cl i j => Sum.inr (Sum.inl (i, j))
  | u c i => Sum.inr (Sum.inr (Sum.inl (c, i)))
  | a c i => Sum.inr (Sum.inr (Sum.inr (Sum.inl (c, i))))
  | bb c i => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (c, i)))))
  | b c => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl c)))))
  | node c t π hπ => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl
      (c, t, ⟨π.length, hπ⟩, encW h π)))))))
  | lf c t w _ q => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
      (c, t, encW h w, q)))))))

lemma Vx.code_injective : Function.Injective (Vx.code (k := k) (h := h)) := by
  intro x y hxy
  cases x <;> cases y <;> simp [Vx.code] at hxy ⊢ <;> try tauto
  · obtain ⟨rfl, rfl, h1, h2⟩ := hxy
    exact ⟨rfl, rfl, encW_inj h1 h2 (by omega)⟩
  · obtain ⟨rfl, rfl, h1, rfl⟩ := hxy
    rename_i hw1 _ _ hw2
    exact ⟨rfl, rfl, encW_inj (by omega) h1 (by omega), rfl⟩

instance : Finite (Vx k h) := Finite.of_injective _ Vx.code_injective

noncomputable instance : Fintype (Vx k h) := Fintype.ofFinite _

/-! ### Regions -/

/-- Membership in copy `c` of the board `F`. -/
def Vx.InF (c : Fin 3) : Vx k h → Prop
  | u c' _ => c' = c
  | a c' _ => c' = c
  | bb c' _ => c' = c
  | b c' => c' = c
  | node c' _ _ _ => c' = c
  | lf c' _ _ _ _ => c' = c
  | _ => False

/-- Copy `c` of the board `F`. -/
def Fset (k h : ℕ) (c : Fin 3) : Set (Vx k h) := {v | v.InF c}

/-- The two added cliques. -/
def Cliq (k h : ℕ) : Set (Vx k h) := {v | ∃ i j, v = cl i j}

/-- The fourteen vertices of one leaf gadget. -/
def leafSet (c : Fin 3) (t : Fin (2 * k)) (w : List Bool) (hw : w.length = h) : Set (Vx k h) :=
  {v | ∃ q, v = lf c t w hw q}

@[simp] lemma mem_Fset_u {c c' : Fin 3} {i : Fin 3} : (u c' i : Vx k h) ∈ Fset k h c ↔ c' = c := Iff.rfl
@[simp] lemma mem_Fset_a {c c' : Fin 3} {i} : (a c' i : Vx k h) ∈ Fset k h c ↔ c' = c := Iff.rfl
@[simp] lemma mem_Fset_bb {c c' : Fin 3} {i} : (bb c' i : Vx k h) ∈ Fset k h c ↔ c' = c := Iff.rfl
@[simp] lemma mem_Fset_b {c c' : Fin 3} : (b c' : Vx k h) ∈ Fset k h c ↔ c' = c := Iff.rfl
@[simp] lemma mem_Fset_node {c c' : Fin 3} {t π hπ} :
    (node c' t π hπ : Vx k h) ∈ Fset k h c ↔ c' = c := Iff.rfl
@[simp] lemma mem_Fset_lf {c c' : Fin 3} {t w hw q} :
    (lf c' t w hw q : Vx k h) ∈ Fset k h c ↔ c' = c := Iff.rfl
@[simp] lemma not_mem_Fset_z {c : Fin 3} : (z : Vx k h) ∉ Fset k h c := id
@[simp] lemma not_mem_Fset_cl {c : Fin 3} {i j} : (cl i j : Vx k h) ∉ Fset k h c := id

/-! ### A fixed-point-free involution, for parity -/

/-- Pairing of the fourteen leaf positions. -/
def LPos.swap : LPos → LPos
  | .x i => if i = 0 then .x 1 else if i = 1 then .x 0 else .y 6
  | .y j => if j = 6 then .x 2 else if j.val % 2 = 0 then .y (j + 1) else .y (j - 1)
  | .sx => .sp 0
  | .sp j => if j = 0 then .sx else if j = 1 then .sp 2 else .sp 1

lemma LPos.swap_swap : ∀ q : LPos, q.swap.swap = q := by decide
lemma LPos.swap_ne : ∀ q : LPos, q.swap ≠ q := by decide
lemma LPos.swap_core : ∀ q : LPos, q.IsCore → q.swap.IsCore := by decide

/-- Pairing of trees `t ↔ t + k`. -/
def tsw (t : Fin (2 * k)) : Fin (2 * k) :=
  ⟨(t.val + k) % (2 * k), Nat.mod_lt _ (by have := t.isLt; omega)⟩

lemma tsw_tsw (t : Fin (2 * k)) : tsw (tsw t) = t := by
  have := t.isLt
  ext; simp only [tsw]
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [show t.val + k + k = t.val + 2 * k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt this]

lemma tsw_ne (t : Fin (2 * k)) : tsw t ≠ t := by
  have := t.isLt
  intro he
  have he' := congrArg Fin.val he
  simp only [tsw] at he'
  by_cases ht : t.val < k
  · rw [Nat.mod_eq_of_lt (show t.val + k < 2 * k by omega)] at he'; omega
  · rw [show t.val + k = (t.val - k) + 2 * k by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (show t.val - k < 2 * k by omega)] at he'; omega

/-- The involution. -/
def Vx.sw : Vx k h → Vx k h
  | z => z
  | cl i j => cl i.rev j
  | u c i => if i = 0 then u c 1 else if i = 1 then u c 0 else b c
  | b c => u c 2
  | a c i => bb c i
  | bb c i => a c i
  | node c t π hπ => node c (tsw t) π hπ
  | lf c t w hw q => lf c t w hw q.swap

lemma Vx.sw_sw (x : Vx k h) : x.sw.sw = x := by
  cases x with
  | z => rfl
  | cl i j => simp [sw]
  | u c i =>
    fin_cases i <;> simp [sw]
  | b c => simp [sw]
  | a c i => simp [sw]
  | bb c i => simp [sw]
  | node c t π hπ => simp [sw, tsw_tsw]
  | lf c t w hw q => simp [sw, LPos.swap_swap]

lemma Vx.sw_ne {x : Vx k h} (hx : x ≠ z) : x.sw ≠ x := by
  cases x with
  | z => exact absurd rfl hx
  | cl i j => simp only [sw, ne_eq, cl.injEq, and_true]; fin_cases i <;> decide
  | u c i => fin_cases i <;> simp [sw]
  | b c => simp [sw]
  | a c i => simp [sw]
  | bb c i => simp [sw]
  | node c t π hπ => simp [sw, tsw_ne]
  | lf c t w hw q => simp [sw, LPos.swap_ne]

lemma Vx.inF_sw {c : Fin 3} {x : Vx k h} : x.sw.InF c ↔ x.InF c := by
  cases x with
  | u c' i => fin_cases i <;> simp [sw, InF]
  | _ => simp [sw, InF]

lemma even_ncard_of_sw {S : Set (Vx k h)} (hS : ∀ x ∈ S, x.sw ∈ S) (hz : z ∉ S) :
    Even S.ncard :=
  even_ncard_of_invol Vx.sw Vx.sw_sw S (Set.toFinite _)
    (fun x hx => ⟨hS x hx, Vx.sw_ne (fun h => hz (h ▸ hx))⟩)

lemma even_Fset (c : Fin 3) : Even (Fset k h c).ncard :=
  even_ncard_of_sw (fun _ hx => Vx.inF_sw.mpr hx) not_mem_Fset_z

lemma even_Cliq : Even (Cliq k h).ncard :=
  even_ncard_of_sw (by rintro _ ⟨i, j, rfl⟩; exact ⟨i.rev, j, rfl⟩) (by rintro ⟨i, j, h⟩; cases h)

lemma even_leafSet (c : Fin 3) (t : Fin (2 * k)) (w : List Bool) (hw : w.length = h) :
    Even (leafSet c t w hw).ncard :=
  even_ncard_of_sw (by rintro _ ⟨q, rfl⟩; exact ⟨q.swap, rfl⟩) (by rintro ⟨q, h⟩; cases h)

lemma even_compl_Fset (c : Fin 3) : Even ((Set.univ \ Fset k h c) \ {z}).ncard :=
  even_ncard_of_sw (by
    intro x hx
    simp only [Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_singleton_iff] at hx ⊢
    refine ⟨fun h' => hx.1 (Vx.inF_sw.mp h'), fun h' => hx.2 ?_⟩
    rw [← Vx.sw_sw x, h']; rfl) (by simp)

/-! ### Connectivity and the clique -/

lemma gr_connected [NeZero k] : (Gr k h).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨z, fun x => ?_⟩
  have hz : ∀ y : Vx k h, ZNbr y → (Gr k h).Reachable z y := fun y hy => (adj_z.mpr hy).reachable
  have hb : ∀ c : Fin 3, (Gr k h).Reachable z (b c) := fun c => hz _ trivial
  cases x with
  | z => rfl
  | cl i j => exact hz _ trivial
  | u c i => exact (hb c).trans (adj_b.mpr (Or.inr (Or.inl ⟨i, rfl⟩))).reachable
  | a c i => exact (hb c).trans (adj_b.mpr (Or.inr (Or.inr (Or.inl ⟨i, rfl⟩)))).reachable
  | bb c i => exact hz _ trivial
  | b c => exact hb c
  | node c t π hπ => exact hz _ trivial
  | lf c t w hw q =>
    rcases core_or_sat q with hq | hq
    · exact (hb c).trans (adj_b.mpr (Or.inr (Or.inr (Or.inr ⟨t, w, hw, q, hq, rfl⟩)))).reachable
    · exact hz _ hq

/-- The clique `{z} ∪ (first added clique)`. -/
def bigClique (k h : ℕ) : Finset (Vx k h) :=
  insert z (Finset.univ.image (fun j : Fin (k - 1) => (cl 0 j : Vx k h)))

lemma bigClique_card (hk : 1 ≤ k) : (bigClique k h).card = k := by
  unfold bigClique
  rw [Finset.card_insert_of_notMem (by simp), Finset.card_image_of_injective _ (by
    intro j j' hj; simpa using hj), Finset.card_univ, Fintype.card_fin]
  omega

lemma bigClique_isClique : (Gr k h).IsClique (bigClique k h : Set (Vx k h)) := by
  intro x hx y hy hxy
  simp only [bigClique, Finset.coe_insert, Finset.coe_image, Finset.coe_univ, Set.image_univ,
    Set.mem_insert_iff, Set.mem_range] at hx hy
  rcases hx with rfl | ⟨j, rfl⟩ <;> rcases hy with rfl | ⟨j', rfl⟩
  · exact absurd rfl hxy
  · exact adj_z.mpr trivial
  · exact adj_cl.mpr (Or.inl rfl)
  · exact adj_cl.mpr (Or.inr ⟨j', fun h => hxy (h ▸ rfl), rfl⟩)

end ZhuColoringGame
end

-- Board
section
/-!
# Neighbourhood facts used by both strategies
-/


namespace ZhuColoringGame

open Vx LPos

variable {k h n : ℕ}

lemma isW_zNbr {c : Fin 3} {x : Vx k h} (hx : IsW c x) : ZNbr x := by
  cases x <;> simp_all [IsW, ZNbr]

lemma isW_adj_z {c : Fin 3} {x : Vx k h} (hx : IsW c x) : (Gr k h).Adj z x :=
  adj_z.mpr (isW_zNbr hx)

lemma isW_inF {c : Fin 3} {x : Vx k h} (hx : IsW c x) : x ∈ Fset k h c := by
  cases x <;> simp_all [IsW, Fset, InF]

@[simp] lemma isW_bb {c c' : Fin 3} {i : Fin (k - 3)} : IsW c (bb c' i : Vx k h) ↔ c' = c := Iff.rfl
@[simp] lemma isW_b {c c' : Fin 3} : IsW c (b c' : Vx k h) ↔ c' = c := Iff.rfl
@[simp] lemma isW_node {c c' : Fin 3} {t π hπ} : IsW c (node c' t π hπ : Vx k h) ↔ c' = c := Iff.rfl
@[simp] lemma isW_lf {c c' : Fin 3} {t w hw q} :
    IsW c (lf c' t w hw q : Vx k h) ↔ c' = c ∧ q.IsSat := Iff.rfl
@[simp] lemma not_isW_u {c c' : Fin 3} {i : Fin 3} : ¬ IsW c (u c' i : Vx k h) := id
@[simp] lemma not_isW_a {c c' : Fin 3} {i : Fin (k - 3)} : ¬ IsW c (a c' i : Vx k h) := id
@[simp] lemma not_isW_z {c : Fin 3} : ¬ IsW c (z : Vx k h) := id
@[simp] lemma not_isW_cl {c : Fin 3} {i j} : ¬ IsW c (cl i j : Vx k h) := id

/-- Every vertex of `W` other than `b` has its neighbourhood inside that of `b`. -/
lemma adj_b_of_isW {c : Fin 3} {x y : Vx k h} (hx : IsW c x) (hxb : x ≠ b c)
    (hxy : (Gr k h).Adj x y) : (Gr k h).Adj (b c) y := by
  cases x with
  | bb c' i =>
    simp only [isW_bb] at hx; subst hx
    rcases adj_bb.mp hxy with h | h | h
    · exact adj_b.mpr (Or.inl h)
    · exact adj_b.mpr (Or.inr (Or.inl h))
    · exact adj_b.mpr (Or.inr (Or.inr (Or.inr h)))
  | b c' => simp only [isW_b] at hx; subst hx; exact absurd rfl hxb
  | node c' t π hπ =>
    simp only [isW_node] at hx; subst hx
    rcases adj_node.mp hxy with h | h | ⟨w, hw, q, hq, -, rfl⟩
    · exact adj_b.mpr (Or.inl h)
    · exact adj_b.mpr (Or.inr (Or.inl h))
    · exact adj_b.mpr (Or.inr (Or.inr (Or.inr ⟨t, w, hw, q, hq, rfl⟩)))
  | lf c' t w hw q =>
    obtain ⟨rfl, hq⟩ := hx
    rcases (adj_sat hq).mp hxy with ⟨q', hq', rfl⟩ | h | h | h
    · have : q'.IsCore := by
        cases q <;> simp_all [ladj_sx, ladj_sp] <;> aesop
      exact adj_b.mpr (Or.inr (Or.inr (Or.inr ⟨t, w, hw, q', this, rfl⟩)))
    · exact adj_b.mpr (Or.inl h)
    · exact adj_b.mpr (Or.inr (Or.inl h))
    · exact adj_b.mpr (Or.inr (Or.inr (Or.inl h)))
  | _ => exact absurd hx id

lemma forb_subset_forb_b {c : Fin 3} {x : Vx k h} (hx : IsW c x) (hxb : x ≠ b c)
    (p : Pos (Vx k h) n) : forb (Gr k h) p x ⊆ forb (Gr k h) p (b c) := by
  intro a ha
  rw [mem_forb] at ha ⊢
  obtain ⟨y, hy, hya⟩ := ha
  exact ⟨y, adj_b_of_isW hx hxb hy, hya⟩

/-- The color of `b` is permanently available on the rest of `W` (fact 3). -/
lemma legal_color_b {c : Fin 3} {x : Vx k h} {p : Pos (Vx k h) n} {f : Fin n}
    (hp : Proper (Gr k h) p) (hb : p (b c) = some f) (hx : IsW c x) (hxb : x ≠ b c)
    (hxn : p x = none) : Legal (Gr k h) p x f :=
  ⟨hxn, fun _y hy => hp _ _ _ (adj_b_of_isW hx hxb hy) hb⟩

/-- No vertex of `W` carries the hub color. -/
lemma isW_ne_hub {c : Fin 3} {x : Vx k h} {p : Pos (Vx k h) n} {c0 : Fin n}
    (hp : Proper (Gr k h) p) (hz : p z = some c0) (hx : IsW c x) : p x ≠ some c0 :=
  hp _ _ _ (isW_adj_z hx) hz

/-- No vertex of `W` carries a color used on `U`. -/
lemma isW_ne_U {c : Fin 3} {x : Vx k h} {p : Pos (Vx k h) n} {i : Fin 3} {a : Fin n}
    (hp : Proper (Gr k h) p) (hu : p (u c i) = some a) (hx : IsW c x) : p x ≠ some a :=
  hp _ _ _ (adj_u.mpr hx) hu

/-- Vertices of `X` in a leaf have identical neighbourhoods. -/
lemma adj_x_iff {c : Fin 3} {t : Fin (2 * k)} {w : List Bool} {hw : w.length = h}
    (i i' : Fin 3) {y : Vx k h} :
    (Gr k h).Adj (lf c t w hw (.x i)) y ↔ (Gr k h).Adj (lf c t w hw (.x i')) y := by
  rw [adj_core (isCore_x i), adj_core (isCore_x i')]
  simp only [ladj_x]

/-- Neighbours of a core vertex: the opposite part of its leaf, or vertices of `W`. -/
lemma core_nbr {c : Fin 3} {t : Fin (2 * k)} {w : List Bool} {hw : w.length = h} {q : LPos}
    (hq : q.IsCore) {y : Vx k h} (hy : (Gr k h).Adj (lf c t w hw q) y) :
    (∃ q', q'.IsCore ∧ LAdj q q' ∧ y = lf c t w hw q') ∨ IsW c y := by
  rcases (adj_core hq).mp hy with ⟨q', hq', rfl⟩ | ⟨j, rfl⟩ | rfl | ⟨π, hπ, -, rfl⟩
  · rcases core_or_sat q' with h' | h'
    · exact Or.inl ⟨q', h', hq', rfl⟩
    · exact Or.inr ⟨rfl, h'⟩
  · exact Or.inr rfl
  · exact Or.inr rfl
  · exact Or.inr rfl

/-- Two vertices of the same part of a core share all neighbours except satellites. -/
lemma adj_same_part {c : Fin 3} {t : Fin (2 * k)} {w : List Bool} {hw : w.length = h}
    {q q' : LPos} (hq : q.IsCore) (hq' : q'.IsCore) (hpart : ¬ LAdj q q') {y : Vx k h}
    (hy : (Gr k h).Adj (lf c t w hw q) y) (hys : ¬ IsW c y ∨ ∀ s, y ≠ lf c t w hw s ∨ ¬ s.IsSat) :
    (Gr k h).Adj (lf c t w hw q') y := by
  rw [adj_core hq'] 
  rcases (adj_core hq).mp hy with ⟨r, hr, rfl⟩ | h1 | h1 | h1
  · left; refine ⟨r, ?_, rfl⟩
    rcases core_or_sat r with hrc | hrs
    · cases q <;> cases q' <;> cases r <;> simp_all [ladj_x, ladj_y]
    · exfalso
      rcases hys with h2 | h2
      · exact h2 ⟨rfl, hrs⟩
      · rcases h2 r with h3 | h3
        · exact h3 rfl
        · exact h3 hrs
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr (Or.inl h1))
  · exact Or.inr (Or.inr (Or.inr h1))

/-- Neighbours of a vertex of `F` lie in `F` or are the hub. -/
lemma nbr_of_inF {c : Fin 3} {x y : Vx k h} (hx : x ∈ Fset k h c) (hy : (Gr k h).Adj x y) :
    y ∈ Fset k h c ∨ y = z := by
  cases x with
  | u c' i =>
    simp only [mem_Fset_u] at hx; subst hx
    exact Or.inl (isW_inF (adj_u.mp hy))
  | a c' i =>
    simp only [mem_Fset_a] at hx; subst hx
    rcases adj_a.mp hy with rfl | ⟨t, w, hw, q, -, rfl⟩ <;> simp
  | bb c' i =>
    simp only [mem_Fset_bb] at hx; subst hx
    rcases adj_bb.mp hy with rfl | ⟨j, rfl⟩ | ⟨t, w, hw, q, -, rfl⟩ <;> simp
  | b c' =>
    simp only [mem_Fset_b] at hx; subst hx
    rcases adj_b.mp hy with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨t, w, hw, q, -, rfl⟩ <;> simp
  | node c' t π hπ =>
    simp only [mem_Fset_node] at hx; subst hx
    rcases adj_node.mp hy with rfl | ⟨j, rfl⟩ | ⟨w, hw, q, -, -, rfl⟩ <;> simp
  | lf c' t w hw q =>
    simp only [mem_Fset_lf] at hx; subst hx
    rcases core_or_sat q with hq | hq
    · rcases (adj_core hq).mp hy with ⟨r, -, rfl⟩ | ⟨j, rfl⟩ | rfl | ⟨π, hπ, -, rfl⟩ <;> simp
    · rcases (adj_sat hq).mp hy with ⟨r, -, rfl⟩ | rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ <;> simp
  | _ => exact absurd hx id

end ZhuColoringGame
end

-- Alice21
section
/-!
# Section 2.1: Alice's defense with three protected colors
-/


namespace ZhuColoringGame

open Vx LPos

variable {k h n : ℕ}

/-- A leaf of one of the trees of a copy. -/
structure Leaf (k h : ℕ) where
  t : Fin (2 * k)
  w : List Bool
  hw : w.length = h

/-- The vertex at position `q` of leaf `L` in copy `c`. -/
abbrev Leaf.v (L : Leaf k h) (c : Fin 3) (q : LPos) : Vx k h := lf c L.t L.w L.hw q

lemma Leaf.v_inj {L : Leaf k h} {c : Fin 3} {q q' : LPos} : L.v c q = L.v c q' ↔ q = q' := by
  simp [Leaf.v]

lemma lf_eq_leaf_v {L : Leaf k h} {c c' : Fin 3} {t w hw q q'} :
    (lf c' t w hw q : Vx k h) = L.v c q' ↔ c' = c ∧ t = L.t ∧ w = L.w ∧ q = q' := by
  simp [Leaf.v]

lemma Leaf.adj_v {L : Leaf k h} {c : Fin 3} {q q' : LPos} :
    (Gr k h).Adj (L.v c q) (L.v c q') ↔ LAdj q q' := by
  rcases core_or_sat q with hq | hq
  · rw [Leaf.v, adj_core hq]; simp [Leaf.v]
  · rw [Leaf.v, adj_sat hq]; simp [Leaf.v]

/-- The three protected colors of Section 2.1. -/
structure Cfg21 (n : ℕ) where
  c0 : Fin n
  c1 : Fin n
  c2 : Fin n

def Cfg21.P (C : Cfg21 n) (a : Fin n) : Prop := a = C.c0 ∨ a = C.c1 ∨ a = C.c2

section
variable (c : Fin 3) (C : Cfg21 n) (p : Pos (Vx k h) n) (L : Leaf k h)

/-- Part `X` has a colored vertex (identical neighbourhoods secure all of `X`). -/
def SecX : Prop := ∃ i, p (L.v c (.x i)) ≠ none

/-- Part `Y` is secured. -/
def SecY : Prop :=
  (∀ j, p (L.v c (.y j)) ≠ none) ∨ (∃ j a, p (L.v c (.y j)) = some a ∧ C.P a) ∨
    ((∀ i, p (L.v c (.x i)) ≠ none) ∧ ∃ a, C.P a ∧ ∀ i, p (L.v c (.x i)) ≠ some a)

/-- A safe core. -/
def Safe : Prop := SecX c p L ∧ SecY c C p L

/-- At most one of the three colors is represented in the core. -/
def AtMostOne : Prop :=
  ∀ q q' a a', q.IsCore → q'.IsCore → p (L.v c q) = some a → p (L.v c q') = some a' →
    C.P a → C.P a' → a = a'

/-- Persistent facts. -/
structure Base21 : Prop where
  proper : Proper (Gr k h) p
  hz : p z = some C.c0
  hu1 : ∃ i, p (u c i) = some C.c1
  hu2 : ∃ i, p (u c i) = some C.c2
  d01 : C.c0 ≠ C.c1
  d02 : C.c0 ≠ C.c2
  d12 : C.c1 ≠ C.c2

/-- The invariant of Section 2.1 before Bob's turns. -/
structure Inv21 : Prop where
  base : Base21 c C p
  leaf : ∀ L : Leaf k h, Safe c C p L ∨ AtMostOne c C p L
  hb : p (b c) ≠ none ∨ (forb (Gr k h) p (b c)).card ≤ 4
  par : Even (blanks (Fset k h c) p)

end

variable {c : Fin 3} {C : Cfg21 n} {p : Pos (Vx k h) n} {L : Leaf k h}

lemma Base21.after (hB : Base21 c C p) {v : Vx k h} {a : Fin n} (hl : Legal (Gr k h) p v a) :
    Base21 c C (play p v a) := by
  obtain ⟨hp, hz, ⟨i1, h1⟩, ⟨i2, h2⟩, d01, d02, d12⟩ := hB
  exact ⟨hp.play hl, play_of_some hl hz, ⟨i1, play_of_some hl h1⟩,
    ⟨i2, play_of_some hl h2⟩, d01, d02, d12⟩

/-- No vertex of `W` carries a protected color. -/
lemma Base21.W_ne (hB : Base21 c C p) {y : Vx k h} (hy : IsW c y) {a : Fin n} (ha : C.P a) :
    p y ≠ some a := by
  rcases ha with rfl | rfl | rfl
  · exact isW_ne_hub hB.proper hB.hz hy
  · obtain ⟨i, hi⟩ := hB.hu1; exact isW_ne_U hB.proper hi hy
  · obtain ⟨i, hi⟩ := hB.hu2; exact isW_ne_U hB.proper hi hy

lemma Base21.P_mem_forb_b (hB : Base21 c C p) {a : Fin n} (ha : C.P a) :
    a ∈ forb (Gr k h) p (b c) := by
  rw [mem_forb]
  rcases ha with rfl | rfl | rfl
  · exact ⟨z, adj_b.mpr (Or.inl rfl), hB.hz⟩
  · obtain ⟨i, hi⟩ := hB.hu1; exact ⟨u c i, adj_b.mpr (Or.inr (Or.inl ⟨i, rfl⟩)), hi⟩
  · obtain ⟨i, hi⟩ := hB.hu2; exact ⟨u c i, adj_b.mpr (Or.inr (Or.inl ⟨i, rfl⟩)), hi⟩

/-- A protected color absent from the opposite part is legal at a blank core vertex. -/
lemma Base21.legal_core (hB : Base21 c C p) {q : LPos} (hq : q.IsCore) {a : Fin n} (ha : C.P a)
    (hn : p (L.v c q) = none) (hopp : ∀ q', q'.IsCore → LAdj q q' → p (L.v c q') ≠ some a) :
    Legal (Gr k h) p (L.v c q) a := by
  refine ⟨hn, fun y hy => ?_⟩
  rcases core_nbr hq hy with ⟨q', hq', hqq', rfl⟩ | hW
  · exact hopp q' hq' hqq'
  · exact hB.W_ne hW ha

/-- A color on one vertex of `X` is legal on the others. -/
lemma legal_x_of_x (hp : Proper (Gr k h) p) {i i' : Fin 3} {a : Fin n}
    (h' : p (L.v c (.x i')) = some a) (hn : p (L.v c (.x i)) = none) :
    Legal (Gr k h) p (L.v c (.x i)) a :=
  ⟨hn, fun _y hy => hp _ _ _ ((adj_x_iff i i').mp hy) h'⟩

/-- A color used in a part is legal on any other vertex of that part, unless the vertex's own
satellite (the only other neighbour outside the shared ones) carries it. -/
lemma legal_same_part (hp : Proper (Gr k h) p) {q q' : LPos} (hq : q.IsCore) (hq' : q'.IsCore)
    (hpart : ¬ LAdj q q') {a : Fin n} (h' : p (L.v c q') = some a) (hn : p (L.v c q) = none)
    (hsat : ∀ s, s.IsSat → LAdj q s → p (L.v c s) ≠ some a) :
    Legal (Gr k h) p (L.v c q) a := by
  refine ⟨hn, fun y hy => ?_⟩
  by_cases hys : ∃ s, s.IsSat ∧ y = L.v c s
  · obtain ⟨s, hs, rfl⟩ := hys
    exact hsat s hs (Leaf.adj_v.mp hy)
  · push Not at hys
    refine hp _ _ _ (adj_same_part (c := c) hq hq' hpart hy ?_) h'
    right; intro s
    by_cases hs : s.IsSat
    · left; intro h; exact hys s hs h
    · right; exact hs

lemma Safe.after (hS : Safe c C p L) {v : Vx k h} {a : Fin n} (hv : p v = none) :
    Safe c C (play p v a) L := by
  have mono : ∀ x, p x ≠ none → play p v a x ≠ none := fun x hx => play_ne_none hx
  have mono' : ∀ x b, p x = some b → play p v a x = some b := by
    intro x b hx; rw [play_ne _ (by rintro rfl; rw [hv] at hx; cases hx)]; exact hx
  obtain ⟨⟨i, hi⟩, hY⟩ := hS
  refine ⟨⟨i, mono _ hi⟩, ?_⟩
  rcases hY with hY | ⟨j, b', hj, hb'⟩ | ⟨hX, b', hb', hXb⟩
  · exact Or.inl (fun j => mono _ (hY j))
  · exact Or.inr (Or.inl ⟨j, b', mono' _ _ hj, hb'⟩)
  · refine Or.inr (Or.inr ⟨fun i => mono _ (hX i), b', hb', fun i h => ?_⟩)
    have : v ≠ L.v c (.x i) := fun he => hX i (he ▸ hv)
    rw [play_ne _ (Ne.symm this)] at h
    exact hXb i h

lemma AtMostOne.after (hA : AtMostOne c C p L) {v : Vx k h} {a : Fin n}
    (hv : ∀ q, q.IsCore → v ≠ L.v c q) : AtMostOne c C (play p v a) L := by
  intro q q' a1 a2 hq hq' h1 h2 hP1 hP2
  rw [play_ne _ (Ne.symm (hv q hq))] at h1
  rw [play_ne _ (Ne.symm (hv q' hq'))] at h2
  exact hA q q' a1 a2 hq hq' h1 h2 hP1 hP2

/-- Two protected colors on opposite parts make a core safe. -/
lemma safe_of_opp {q q' : LPos} (hq : q.IsCore) (hq' : q'.IsCore) (hqq : LAdj q q') {a a' : Fin n}
    (h1 : p (L.v c q) = some a) (h2 : p (L.v c q') = some a') (hP : C.P a) (hP' : C.P a') :
    Safe c C p L := by
  cases q <;> cases q' <;> simp_all [LAdj, Adj0]
  · rename_i i j
    exact ⟨⟨i, by simp [h1]⟩, Or.inr (Or.inl ⟨j, a', h2, hP'⟩)⟩
  · rename_i j i
    exact ⟨⟨i, by simp [h2]⟩, Or.inr (Or.inl ⟨j, a, h1, hP⟩)⟩

/-- The three protected colors are distinct, so a protected color avoids any given one. -/
lemma Cfg21.exists_ne (hB : Base21 c C p) (d : Fin n) : ∃ e, C.P e ∧ e ≠ d := by
  by_cases h : C.c0 = d
  · exact ⟨C.c1, Or.inr (Or.inl rfl), fun h' => hB.d01 (h.trans h'.symm)⟩
  · exact ⟨C.c0, Or.inl rfl, h⟩

lemma Cfg21.exists_ne₂ (hB : Base21 c C p) (d d' : Fin n) : ∃ e, C.P e ∧ e ≠ d ∧ e ≠ d' := by
  by_cases h0 : C.c0 ≠ d ∧ C.c0 ≠ d'
  · exact ⟨C.c0, Or.inl rfl, h0⟩
  by_cases h1 : C.c1 ≠ d ∧ C.c1 ≠ d'
  · exact ⟨C.c1, Or.inr (Or.inl rfl), h1⟩
  by_cases h2 : C.c2 ≠ d ∧ C.c2 ≠ d'
  · exact ⟨C.c2, Or.inr (Or.inr rfl), h2⟩
  exfalso
  simp only [not_and_or, not_not] at h0 h1 h2
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    first | exact hB.d01 (h0.trans h1.symm) | exact hB.d02 (h0.trans h2.symm) | exact hB.d12 (h1.trans h2.symm)

lemma Leaf.v_eq_v {L L' : Leaf k h} {c : Fin 3} {q q' : LPos} :
    L.v c q = L'.v c q' ↔ L = L' ∧ q = q' := by
  cases L; cases L'
  simp only [Leaf.v, lf.injEq, true_and, Leaf.mk.injEq]
  constructor
  · rintro ⟨rfl, rfl, rfl⟩; exact ⟨⟨rfl, rfl⟩, rfl⟩
  · rintro ⟨⟨rfl, rfl⟩, rfl⟩; exact ⟨rfl, rfl, rfl⟩

lemma not_core_of_ne_leaf {L L' : Leaf k h} {c : Fin 3} {q : LPos} (hne : L ≠ L') :
    ∀ _r, _r.IsCore → L.v c q ≠ L'.v c _r := fun _r _ he => hne (Leaf.v_eq_v.mp he).1

lemma opt_ne_none {o : Option (Fin n)} (h : o ≠ none) : ∃ a, o = some a :=
  Option.ne_none_iff_exists'.mp h

/-- Every blank core vertex of a safe or nearly empty core has a legal color. -/
lemma legal_core_of_leaf (hB : Base21 c C p) (hL : Safe c C p L ∨ AtMostOne c C p L)
    {q : LPos} (hq : q.IsCore) (hn : p (L.v c q) = none) : ∃ a, Legal (Gr k h) p (L.v c q) a := by
  rcases hL with ⟨⟨i', hi'⟩, hY⟩ | hA
  · cases q with
    | x i =>
      obtain ⟨a, ha⟩ := opt_ne_none hi'
      exact ⟨a, legal_x_of_x hB.proper ha hn⟩
    | y j =>
      rcases hY with hY | ⟨j', a, hj', hP⟩ | ⟨hX, a, hP, hXa⟩
      · exact absurd hn (hY j)
      · refine ⟨a, hB.legal_core hq hP hn (fun q' hq' hqq' => ?_)⟩
        obtain ⟨i, rfl⟩ : ∃ i, q' = .x i := by
          rcases ladj_y.mp hqq' with h' | ⟨s, rfl, -⟩
          · exact h'
          · exact absurd hq' (by simp)
        exact hB.proper _ _ _ (Leaf.adj_v.mpr (by simp)) hj'
      · refine ⟨a, hB.legal_core hq hP hn (fun q' hq' hqq' => ?_)⟩
        obtain ⟨i, rfl⟩ : ∃ i, q' = .x i := by
          rcases ladj_y.mp hqq' with h' | ⟨s, rfl, -⟩
          · exact h'
          · exact absurd hq' (by simp)
        exact hXa i
    | sx => exact absurd hq (by simp)
    | sp _ => exact absurd hq (by simp)
  · -- some protected color is absent from the whole core
    have key : ∃ a, C.P a ∧ ∀ r, r.IsCore → p (L.v c r) ≠ some a := by
      by_cases h0 : ∃ r, r.IsCore ∧ p (L.v c r) = some C.c0
      · obtain ⟨r, hr, hr0⟩ := h0
        refine ⟨C.c1, Or.inr (Or.inl rfl), fun r' hr' hr1 => hB.d01 ?_⟩
        exact hA r r' _ _ hr hr' hr0 hr1 (Or.inl rfl) (Or.inr (Or.inl rfl))
      · push Not at h0
        exact ⟨C.c0, Or.inl rfl, h0⟩
    obtain ⟨a, hP, ha⟩ := key
    exact ⟨a, hB.legal_core hq hP hn (fun q' hq' _ => ha q' hq')⟩

/-- Blank vertices of `W` have a legal color under the count condition at `b`. -/
lemma legal_W (hB : Base21 c C p) {v : Vx k h} (hW : IsW c v) (hvn : p v = none)
    (hb : p (b c) ≠ none ∨ (forb (Gr k h) p (b c)).card < n) : ∃ a, Legal (Gr k h) p v a := by
  by_cases hvb : v = b c
  · subst hvb
    rcases hb with hb | hb
    · exact absurd hvn hb
    · exact exists_legal_of_forb_card hvn hb
  · rcases hb with hb | hb
    · obtain ⟨f, hf⟩ := opt_ne_none hb
      exact ⟨f, legal_color_b hB.proper hf hW hvb hvn⟩
    · exact exists_legal_of_forb_card hvn
        (lt_of_le_of_lt (Finset.card_le_card (forb_subset_forb_b hW hvb p)) hb)

lemma isW_or_core_or_UA {v : Vx k h} (hv : v ∈ Fset k h c) :
    (∃ i, v = u c i) ∨ (∃ i, v = a c i) ∨ IsW c v ∨
      ∃ (L : Leaf k h) (q : LPos), q.IsCore ∧ v = L.v c q := by
  cases v with
  | u c' i => simp only [mem_Fset_u] at hv; subst hv; exact Or.inl ⟨i, rfl⟩
  | a c' i => simp only [mem_Fset_a] at hv; subst hv; exact Or.inr (Or.inl ⟨i, rfl⟩)
  | bb c' i => simp only [mem_Fset_bb] at hv; subst hv; exact Or.inr (Or.inr (Or.inl rfl))
  | b c' => simp only [mem_Fset_b] at hv; subst hv; exact Or.inr (Or.inr (Or.inl rfl))
  | node c' t π hπ => simp only [mem_Fset_node] at hv; subst hv; exact Or.inr (Or.inr (Or.inl rfl))
  | lf c' t w hw q =>
    simp only [mem_Fset_lf] at hv; subst hv
    rcases core_or_sat q with hq | hq
    · exact Or.inr (Or.inr (Or.inr ⟨⟨t, w, hw⟩, q, hq, rfl⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, hq⟩))
  | z => exact absurd hv id
  | cl _ _ => exact absurd hv id

lemma legal_hub_U (hB : Base21 c C p) {i : Fin 3} (hn : p (u c i) = none) :
    Legal (Gr k h) p (u c i) C.c0 :=
  ⟨hn, fun _y hy => isW_ne_hub hB.proper hB.hz (adj_u.mp hy)⟩

lemma legal_hub_A (hB : Base21 c C p) {i : Fin (k - 3)} (hn : p (a c i) = none) :
    Legal (Gr k h) p (a c i) C.c0 := by
  refine ⟨hn, fun y hy => isW_ne_hub (c := c) hB.proper hB.hz ?_⟩
  rcases adj_a.mp hy with rfl | ⟨t, w, hw, q, hq, rfl⟩
  · exact rfl
  · exact ⟨rfl, hq⟩

theorem Inv21.not_blocked (hn6 : 6 ≤ n) (hI : Inv21 c C p) :
    ¬ BlockedIn (Gr k h) (Fset k h c) p := by
  rintro ⟨v, hv, hvn, hall⟩
  suffices ∃ a, Legal (Gr k h) p v a by
    obtain ⟨a, hl⟩ := this
    obtain ⟨w, hw, hwa⟩ := hall a
    exact hl.2 w hw hwa
  rcases isW_or_core_or_UA hv with ⟨i, rfl⟩ | ⟨i, rfl⟩ | hW | ⟨L, q, hq, rfl⟩
  · exact ⟨_, legal_hub_U hI.base hvn⟩
  · exact ⟨_, legal_hub_A hI.base hvn⟩
  · exact legal_W hI.base hW hvn (hI.hb.imp id (fun h => by omega))
  · exact legal_core_of_leaf hI.base (hI.leaf L) hq hvn

/-- Alice's free move once `b` is colored. -/
lemma free_move (hB : Base21 c C p) (hok : ∀ L, Safe c C p L ∨ AtMostOne c C p L)
    (hbc : p (b c) ≠ none) {v : Vx k h} (hv : v ∈ Fset k h c) (hvn : p v = none) :
    ∃ a, Legal (Gr k h) p v a ∧ ∀ L, Safe c C (play p v a) L ∨ AtMostOne c C (play p v a) L := by
  -- moves off the cores preserve every leaf condition
  have off : ∀ a, (∀ L : Leaf k h, ∀ r, r.IsCore → v ≠ L.v c r) →
      ∀ L, Safe c C (play p v a) L ∨ AtMostOne c C (play p v a) L := by
    intro a hoff L
    rcases hok L with hS | hA
    · exact Or.inl (hS.after hvn)
    · exact Or.inr (hA.after (hoff L))
  rcases isW_or_core_or_UA hv with ⟨i, rfl⟩ | ⟨i, rfl⟩ | hW | ⟨L0, q, hq, rfl⟩
  · exact ⟨_, legal_hub_U hB hvn, off _ (fun L r _ => by simp [Leaf.v])⟩
  · exact ⟨_, legal_hub_A hB hvn, off _ (fun L r _ => by simp [Leaf.v])⟩
  · have hvb : v ≠ b c := fun h => hbc (h ▸ hvn)
    obtain ⟨f, hf⟩ := opt_ne_none hbc
    refine ⟨f, legal_color_b hB.proper hf hW hvb hvn, off _ (fun L r hr he => ?_)⟩
    subst he
    exact not_sat_of_core hr hW.2
  · -- a core vertex of leaf L0
    have other : ∀ a, ∀ L, L ≠ L0 → Safe c C (play p (L0.v c q) a) L ∨
        AtMostOne c C (play p (L0.v c q) a) L := by
      intro a L hL
      rcases hok L with hS | hA
      · exact Or.inl (hS.after hvn)
      · exact Or.inr (hA.after (not_core_of_ne_leaf (Ne.symm hL)))
    suffices ∃ a, Legal (Gr k h) p (L0.v c q) a ∧ (Safe c C (play p (L0.v c q) a) L0 ∨
        AtMostOne c C (play p (L0.v c q) a) L0) by
      obtain ⟨a, hl, h0⟩ := this
      refine ⟨a, hl, fun L => ?_⟩
      by_cases hL : L = L0
      · subst hL; exact h0
      · exact other a L hL
    rcases hok L0 with hS | hA
    · obtain ⟨a, hl⟩ := legal_core_of_leaf hB (Or.inl hS) hq hvn
      exact ⟨a, hl, Or.inl (hS.after hvn)⟩
    · by_cases hex : ∃ q', q'.IsCore ∧ ∃ d, p (L0.v c q') = some d ∧ C.P d
      · obtain ⟨q', hq', d, hd, hPd⟩ := hex
        by_cases hqq : LAdj q q'
        · obtain ⟨e, hPe, hed⟩ := C.exists_ne hB d
          have hl : Legal (Gr k h) p (L0.v c q) e := by
            refine hB.legal_core hq hPe hvn (fun r hr _ hre => hed ?_)
            exact hA r q' e d hr hq' hre hd hPe hPd
          refine ⟨e, hl, Or.inl ?_⟩
          exact safe_of_opp hq hq' hqq (play_self _ _ _) (play_of_some hl hd) hPe hPd
        · have hl : Legal (Gr k h) p (L0.v c q) d :=
            legal_same_part hB.proper hq hq' hqq hd hvn
              (fun s hs _ => hB.W_ne (show IsW c (L0.v c s) from ⟨rfl, hs⟩) hPd)
          refine ⟨d, hl, Or.inr ?_⟩
          intro r r' a1 a2 hr hr' h1 h2 hP1 hP2
          have key : ∀ r'' a'', r''.IsCore → play p (L0.v c q) d (L0.v c r'') = some a'' →
              C.P a'' → a'' = d := by
            intro r'' a'' hr'' h'' hP''
            rcases play_eq_some.mp h'' with ⟨-, rfl⟩ | ⟨-, h''⟩
            · rfl
            · exact hA r'' q' a'' d hr'' hq' h'' hd hP'' hPd
          rw [key r a1 hr h1 hP1, key r' a2 hr' h2 hP2]
      · push Not at hex
        have hl : Legal (Gr k h) p (L0.v c q) C.c0 :=
          hB.legal_core hq (Or.inl rfl) hvn (fun r hr _ hre => hex r hr C.c0 hre (Or.inl rfl))
        refine ⟨C.c0, hl, Or.inr ?_⟩
        intro r r' a1 a2 hr hr' h1 h2 hP1 hP2
        have key : ∀ r'' a'', r''.IsCore → play p (L0.v c q) C.c0 (L0.v c r'') = some a'' →
            C.P a'' → a'' = C.c0 := by
          intro r'' a'' hr'' h'' hP''
          rcases play_eq_some.mp h'' with ⟨-, rfl⟩ | ⟨-, h''⟩
          · rfl
          · exact absurd hP'' (hex r'' hr'' a'' h'')
        rw [key r a1 hr h1 hP1, key r' a2 hr' h2 hP2]

/-- The compulsory reply: a second protected color on one side of an unsafe core. -/
lemma comp_move (hB : Base21 c C p) {q : LPos} (hq : q.IsCore) {a : Fin n}
    (hl : Legal (Gr k h) p (L.v c q) a) (hA : AtMostOne c C p L)
    (hS : ¬ Safe c C (play p (L.v c q) a) L) (hA' : ¬ AtMostOne c C (play p (L.v c q) a) L) :
    ∃ q', ∃ e, Legal (Gr k h) (play p (L.v c q) a) (L.v c q') e ∧ C.P e ∧
      Safe c C (play (play p (L.v c q) a) (L.v c q') e) L := by
  set p1 := play p (L.v c q) a with hp1
  have hB1 : Base21 c C p1 := hB.after hl
  -- extract the old protected color
  have hold : C.P a ∧ ∃ r, r.IsCore ∧ r ≠ q ∧ ∃ d, p (L.v c r) = some d ∧ C.P d ∧ d ≠ a := by
    simp only [AtMostOne, not_forall] at hA'
    obtain ⟨r1, r2, a1, a2, hr1, hr2, h1, h2, hP1, hP2, hne⟩ := hA'
    rcases play_eq_some.mp h1 with ⟨he1, rfl⟩ | ⟨hne1, h1'⟩ <;>
      rcases play_eq_some.mp h2 with ⟨he2, rfl⟩ | ⟨hne2, h2'⟩
    · exact absurd rfl hne
    · refine ⟨hP1, r2, hr2, fun h => hne2 (h ▸ rfl), a2, h2', hP2, fun h => hne h.symm⟩
    · refine ⟨hP2, r1, hr1, fun h => hne1 (h ▸ rfl), a1, h1', hP1, hne⟩
    · exact absurd (hA r1 r2 a1 a2 hr1 hr2 h1' h2' hP1 hP2) hne
  obtain ⟨hPa, r, hr, hrq, d, hd, hPd, hda⟩ := hold
  have hd1 : p1 (L.v c r) = some d := play_of_some hl hd
  have ha1 : p1 (L.v c q) = some a := play_self _ _ _
  have hqr : ¬ LAdj q r := fun h => hS (safe_of_opp hq hr h ha1 hd1 hPa hPd)
  -- protected colors in the core of p1 are a or d
  have hcore : ∀ r' e, r'.IsCore → p1 (L.v c r') = some e → C.P e → e = a ∨ e = d := by
    intro r' e hr' he hPe
    rcases play_eq_some.mp he with ⟨-, rfl⟩ | ⟨-, he'⟩
    · exact Or.inl rfl
    · exact Or.inr (hA r' r e d hr' hr he' hd hPe hPd)
  obtain ⟨e, hPe, hea, hed⟩ := C.exists_ne₂ hB a d
  have hopp_ok : ∀ q', q'.IsCore → p1 (L.v c q') = none → LAdj q q' →
      Legal (Gr k h) p1 (L.v c q') e := by
    intro q' hq' hn' hqq'
    refine hB1.legal_core hq' hPe hn' (fun r' hr' _ hre => ?_)
    rcases hcore r' e hr' hre hPe with h | h
    · exact hea h
    · exact hed h
  cases q with
  | x i =>
    -- an opposite blank exists in Y
    by_cases hY : ∀ j, p1 (L.v c (.y j)) ≠ none
    · exact absurd ⟨⟨i, by simp [ha1]⟩, Or.inl hY⟩ hS
    push Not at hY
    obtain ⟨j, hj⟩ := hY
    have hlj := hopp_ok (.y j) (by simp) hj (by simp)
    exact ⟨.y j, e, hlj, hPe, safe_of_opp (isCore_x i) (isCore_y j) (by simp)
      (play_of_some hlj ha1) (play_self _ _ _) hPa hPe⟩
  | y j =>
    by_cases hX : ∃ i, p1 (L.v c (.x i)) ≠ none
    · exact absurd ⟨hX, Or.inr (Or.inl ⟨j, a, ha1, hPa⟩)⟩ hS
    push Not at hX
    have hlx := hopp_ok (.x 0) (by simp) (hX 0) (by simp)
    exact ⟨.x 0, e, hlx, hPe, safe_of_opp (isCore_y j) (isCore_x 0) (by simp)
      (play_of_some hlx ha1) (play_self _ _ _) hPa hPe⟩
  | sx => exact absurd hq (by simp)
  | sp _ => exact absurd hq (by simp)

/-- One round of the Section 2.1 defense. -/
theorem Inv21.step (hn6 : 6 ≤ n) (hI : Inv21 c C p) {v : Vx k h} (hv : v ∈ Fset k h c) {a : Fin n}
    (hl : Legal (Gr k h) p v a) :
    ∃ v' ∈ Fset k h c, ∃ a', Legal (Gr k h) (play p v a) v' a' ∧
      Inv21 c C (play (play p v a) v' a') := by
  set p1 := play p v a with hp1
  have hB1 : Base21 c C p1 := hI.base.after hl
  have hodd : ¬ Even (blanks (Fset k h c) p1) := Even.blanks_play hv hl.1 hI.par
  have hpar2 : ∀ v' a', v' ∈ Fset k h c → p1 v' = none →
      Even (blanks (Fset k h c) (play p1 v' a')) := fun v' a' hv' hn' => Odd.blanks_play hv' hn' hodd
  by_cases hcomp : ∃ (L : Leaf k h) (q : LPos), q.IsCore ∧ v = L.v c q ∧
      ¬ Safe c C p1 L ∧ ¬ AtMostOne c C p1 L
  · obtain ⟨L, q, hq, rfl, hS, hA'⟩ := hcomp
    have hA : AtMostOne c C p L := by
      rcases hI.leaf L with h' | h'
      · exact absurd (h'.after hl.1) hS
      · exact h'
    obtain ⟨q', e, hl', hPe, hS2⟩ := comp_move hI.base hq hl hA hS hA'
    refine ⟨L.v c q', by simp [Leaf.v], e, hl', ⟨hB1.after hl', fun L' => ?_, ?_, ?_⟩⟩
    · by_cases hL : L' = L
      · subst hL; exact Or.inl hS2
      · rcases hI.leaf L' with h' | h'
        · exact Or.inl ((h'.after hl.1).after hl'.1)
        · exact Or.inr ((h'.after (not_core_of_ne_leaf (Ne.symm hL))).after
            (not_core_of_ne_leaf (Ne.symm hL)))
    · rcases hI.hb with hb | hb
      · exact Or.inl (play_ne_none (play_ne_none hb))
      · right
        have hPa : C.P a := by
          by_contra hPa
          apply hA'
          intro r r' a1 a2 hr hr' h1 h2 hP1 hP2
          rcases play_eq_some.mp h1 with ⟨-, rfl⟩ | ⟨-, h1'⟩
          · exact absurd hP1 hPa
          rcases play_eq_some.mp h2 with ⟨-, rfl⟩ | ⟨-, h2'⟩
          · exact absurd hP2 hPa
          exact hA r r' a1 a2 hr hr' h1' h2' hP1 hP2
        have h1 : forb (Gr k h) p1 (b c) ⊆ forb (Gr k h) p (b c) :=
          forb_play_of_mem (hI.base.P_mem_forb_b hPa)
        have h2 : forb (Gr k h) (play p1 (L.v c q') e) (b c) ⊆ forb (Gr k h) p1 (b c) :=
          forb_play_of_mem (hB1.P_mem_forb_b hPe)
        exact (Finset.card_le_card (h2.trans h1)).trans hb
    · exact hpar2 _ _ (by simp [Leaf.v]) hl'.1
  · -- no compulsory reply: every leaf is fine after Bob's move
    have hok : ∀ L, Safe c C p1 L ∨ AtMostOne c C p1 L := by
      intro L
      by_cases hvL : ∃ q, q.IsCore ∧ v = L.v c q
      · obtain ⟨q, hq, hvq⟩ := hvL
        by_contra hno
        push Not at hno
        exact hcomp ⟨L, q, hq, hvq, hno.1, hno.2⟩
      · push Not at hvL
        rcases hI.leaf L with h' | h'
        · exact Or.inl (h'.after hl.1)
        · exact Or.inr (h'.after (fun r hr he => hvL r hr he))
    by_cases hb1 : p1 (b c) = none
    · have hb0 : p (b c) = none := (play_eq_none.mp hb1).2
      have hcard : (forb (Gr k h) p1 (b c)).card < n := by
        rcases hI.hb with hb | hb
        · exact absurd hb0 hb
        · have : (forb (Gr k h) p1 (b c)).card ≤ (forb (Gr k h) p (b c)).card + 1 :=
            forb_card_play_le
          omega
      obtain ⟨f, hf⟩ := exists_legal_of_forb_card hb1 hcard
      refine ⟨b c, by simp, f, hf, ⟨hB1.after hf, fun L => ?_, Or.inl (by simp), ?_⟩⟩
      · rcases hok L with h' | h'
        · exact Or.inl (h'.after hb1)
        · exact Or.inr (h'.after (fun r _ he => by simp [Leaf.v] at he))
      · exact hpar2 _ _ (by simp) hb1
    · have hne : blanks (Fset k h c) p1 ≠ 0 := fun h0 => hodd (h0 ▸ ⟨0, rfl⟩)
      obtain ⟨v', hv', hvn'⟩ := exists_blank_of_blanks_ne_zero hne
      obtain ⟨a', hl', hok'⟩ := free_move hB1 hok hb1 hv' hvn'
      exact ⟨v', hv', a', hl', ⟨hB1.after hl', hok', Or.inl (play_ne_none hb1),
        hpar2 _ _ hv' hvn'⟩⟩

/-- **Section 2.1.** From the three-protected-color invariant Alice wins on the copy. -/
theorem Inv21.win (hn6 : 6 ≤ n) (hI : Inv21 c C p) : AliceWinsIn (Gr k h) (Fset k h c) false p :=
  aliceWinsIn_of_inv (Fset k h c) (Inv21 c C) (fun _ h => h.not_blocked hn6)
    (fun _ h _v hv _a hl => Or.inr (h.step hn6 hv hl)) p hI

end ZhuColoringGame
end

-- Alice22
section
/-!
# Section 2.2: Alice's defense with two protected colors and `m` remaining colors
-/


namespace ZhuColoringGame

open Vx LPos Finset

variable {k h n : ℕ}

/-- The colors of Section 2.2: `c0` (hub), `pp` (the nonzero color on `U`), `f` (color of `b`). -/
structure Cfg22 (n : ℕ) where
  c0 : Fin n
  pp : Fin n
  f : Fin n

/-- The remaining colors `C`. -/
def Cfg22.Cs (C : Cfg22 n) (e : Fin n) : Prop := e ≠ C.c0 ∧ e ≠ C.pp ∧ e ≠ C.f

section
variable (c : Fin 3) (C : Cfg22 n) (p : Pos (Vx k h) n)

/-- A color is assigned when it has been used on `A` or `B`. -/
def Assigned (e : Fin n) : Prop := ∃ i, p (Vx.a c i) = some e ∨ p (bb c i) = some e

open Classical in
/-- Unassigned colors of `C`. -/
noncomputable def unas : Finset (Fin n) := univ.filter (fun e => C.Cs e ∧ ¬ Assigned c p e)

open Classical in
/-- Number of blank vertices of `A`. -/
noncomputable def blA : ℕ := (univ.filter (fun i : Fin (k - 3) => p (Vx.a c i) = none)).card

open Classical in
/-- Number of blank vertices of `B`. -/
noncomputable def blB : ℕ := (univ.filter (fun i : Fin (k - 3) => p (bb c i) = none)).card

/-- The invariant of Section 2.2, apart from the side and parity conditions. -/
structure Pre22 : Prop where
  proper : Proper (Gr k h) p
  hz : p z = some C.c0
  hU : ∀ i, p (u c i) = some C.c0 ∨ p (u c i) = some C.pp
  hUp : ∃ i, p (u c i) = some C.pp
  hpc : C.pp ≠ C.c0
  hb : p (b c) = some C.f
  cntA : (unas c C p).card ≤ blA c p
  cntB : (unas c C p).card ≤ blB c p
  hun : ∀ e, C.Cs e → ¬ Assigned c p e → ∀ (L : Leaf k h) q, p (L.v c q) ≠ some e
  hcoreA : ∀ (L : Leaf k h) q e, q.IsCore → p (L.v c q) = some e → C.Cs e →
    ∃ i, p (Vx.a c i) = some e

/-- In a started core with only one represented part, that part avoids `c0` and `pp`. -/
def Sides22 : Prop :=
  (∀ L : Leaf k h, (∀ j, p (L.v c (.y j)) = none) →
    ∀ i, p (L.v c (.x i)) ≠ some C.c0 ∧ p (L.v c (.x i)) ≠ some C.pp) ∧
  (∀ L : Leaf k h, (∀ i, p (L.v c (.x i)) = none) →
    ∀ j, p (L.v c (.y j)) ≠ some C.c0 ∧ p (L.v c (.y j)) ≠ some C.pp)

/-- The invariant of Section 2.2 before Bob's turns. -/
structure Inv22 : Prop where
  pre : Pre22 c C p
  sides : Sides22 c C p
  par : Even (blanks (Fset k h c) p)

end

variable {c : Fin 3} {C : Cfg22 n} {p : Pos (Vx k h) n}

/-! ### Counting lemmas -/

lemma Assigned.play {e : Fin n} (hA : Assigned c p e) {v : Vx k h} {a' : Fin n} (hv : p v = none) :
    Assigned c (play p v a') e := by
  obtain ⟨i, hi | hi⟩ := hA
  · exact ⟨i, Or.inl (play_keep hv hi)⟩
  · exact ⟨i, Or.inr (play_keep hv hi)⟩

lemma unas_play_subset {v : Vx k h} {a' : Fin n} (hv : p v = none) :
    unas c C (play p v a') ⊆ unas c C p := by
  classical
  intro e he
  simp only [unas, mem_filter, mem_univ, true_and] at he ⊢
  exact ⟨he.1, fun h' => he.2 (h'.play hv)⟩

lemma assigned_play_off {v : Vx k h} {a' e : Fin n} (hvA : ∀ i, v ≠ Vx.a c i)
    (hvB : ∀ i, v ≠ bb c i) : Assigned c (play p v a') e ↔ Assigned c p e := by
  unfold Assigned
  simp only [play_ne _ (fun h => hvA _ h.symm), play_ne _ (fun h => hvB _ h.symm)]

lemma unas_play_off {v : Vx k h} {a' : Fin n} (hvA : ∀ i, v ≠ Vx.a c i)
    (hvB : ∀ i, v ≠ bb c i) : unas c C (play p v a') = unas c C p := by
  classical
  ext e; simp only [unas, mem_filter, mem_univ, true_and, assigned_play_off hvA hvB]

lemma assigned_play_AB {v : Vx k h} {a' e : Fin n} (hv : p v = none)
    (hvAB : (∃ i, v = Vx.a c i) ∨ ∃ i, v = bb c i) :
    Assigned c (play p v a') e ↔ Assigned c p e ∨ e = a' := by
  constructor
  · rintro ⟨i, hi | hi⟩
    · rcases play_eq_some.mp hi with ⟨-, rfl⟩ | ⟨-, hi⟩
      · exact Or.inr rfl
      · exact Or.inl ⟨i, Or.inl hi⟩
    · rcases play_eq_some.mp hi with ⟨-, rfl⟩ | ⟨-, hi⟩
      · exact Or.inr rfl
      · exact Or.inl ⟨i, Or.inr hi⟩
  · rintro (h' | rfl)
    · exact h'.play hv
    · rcases hvAB with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact ⟨i, Or.inl (play_self _ _ _)⟩
      · exact ⟨i, Or.inr (play_self _ _ _)⟩

lemma unas_play_AB {v : Vx k h} {a' : Fin n} (hv : p v = none)
    (hvAB : (∃ i, v = Vx.a c i) ∨ ∃ i, v = bb c i) :
    unas c C (play p v a') = (unas c C p).erase a' := by
  classical
  ext e
  simp only [unas, mem_filter, mem_univ, true_and, mem_erase, assigned_play_AB hv hvAB]
  tauto

lemma blA_play_A {i : Fin (k - 3)} {a' : Fin n} (hn : p (Vx.a c i) = none) :
    blA c (play p (Vx.a c i) a') + 1 = blA c p := by
  classical
  unfold blA
  have : univ.filter (fun j : Fin (k - 3) => play p (Vx.a c i) a' (Vx.a c j) = none) =
      (univ.filter (fun j : Fin (k - 3) => p (Vx.a c j) = none)).erase i := by
    ext j; simp only [mem_filter, mem_univ, true_and, mem_erase, play_eq_none, ne_eq,
      Vx.a.injEq, true_and]
  rw [this, card_erase_add_one (by simpa using hn)]

lemma blA_play_off {v : Vx k h} {a' : Fin n} (hv : ∀ i, v ≠ Vx.a c i) :
    blA c (play p v a') = blA c p := by
  classical
  unfold blA; congr 1; ext j
  simp only [mem_filter, mem_univ, true_and, play_ne _ (fun h => hv _ h.symm)]

lemma blB_play_B {i : Fin (k - 3)} {a' : Fin n} (hn : p (bb c i) = none) :
    blB c (play p (bb c i) a') + 1 = blB c p := by
  classical
  unfold blB
  have : univ.filter (fun j : Fin (k - 3) => play p (bb c i) a' (bb c j) = none) =
      (univ.filter (fun j : Fin (k - 3) => p (bb c j) = none)).erase i := by
    ext j; simp only [mem_filter, mem_univ, true_and, mem_erase, play_eq_none, ne_eq,
      Vx.bb.injEq, true_and]
  rw [this, card_erase_add_one (by simpa using hn)]

lemma blB_play_off {v : Vx k h} {a' : Fin n} (hv : ∀ i, v ≠ bb c i) :
    blB c (play p v a') = blB c p := by
  classical
  unfold blB; congr 1; ext j
  simp only [mem_filter, mem_univ, true_and, play_ne _ (fun h => hv _ h.symm)]

lemma exists_blank_A (h0 : 0 < blA c p) : ∃ i, p (Vx.a c i) = none := by
  classical
  obtain ⟨i, hi⟩ := card_pos.mp h0
  exact ⟨i, by simpa using hi⟩

lemma exists_blank_B (h0 : 0 < blB c p) : ∃ i, p (bb c i) = none := by
  classical
  obtain ⟨i, hi⟩ := card_pos.mp h0
  exact ⟨i, by simpa using hi⟩

lemma mem_unas {e : Fin n} : e ∈ unas c C p ↔ C.Cs e ∧ ¬ Assigned c p e := by
  classical
  simp [unas]

/-! ### Basic consequences of the invariant -/

lemma Pre22.f_ne_c0 (hP : Pre22 c C p) : C.f ≠ C.c0 := fun h =>
  hP.proper _ _ _ (adj_b.mpr (Or.inl rfl)) hP.hb (by rw [h]; exact hP.hz)

lemma Pre22.f_ne_pp (hP : Pre22 c C p) : C.f ≠ C.pp := fun h => by
  obtain ⟨i, hi⟩ := hP.hUp
  exact hP.proper _ _ _ (adj_b.mpr (Or.inr (Or.inl ⟨i, rfl⟩))) hP.hb (by rw [h]; exact hi)

lemma Pre22.W_ne_c0 (hP : Pre22 c C p) {y : Vx k h} (hy : IsW c y) : p y ≠ some C.c0 :=
  isW_ne_hub hP.proper hP.hz hy

lemma Pre22.W_ne_pp (hP : Pre22 c C p) {y : Vx k h} (hy : IsW c y) : p y ≠ some C.pp := by
  obtain ⟨i, hi⟩ := hP.hUp; exact isW_ne_U hP.proper hi hy

lemma Pre22.core_cases (hP : Pre22 c C p) {L : Leaf k h} {q : LPos} (hq : q.IsCore) {e : Fin n}
    (he : p (L.v c q) = some e) : e = C.c0 ∨ e = C.pp ∨ C.Cs e := by
  by_cases h0 : e = C.c0
  · exact Or.inl h0
  by_cases h1 : e = C.pp
  · exact Or.inr (Or.inl h1)
  refine Or.inr (Or.inr ⟨h0, h1, fun hf => ?_⟩)
  have hadj : (Gr k h).Adj (L.v c q) (b c) := (adj_core hq).mpr (Or.inr (Or.inr (Or.inl rfl)))
  exact hP.proper _ _ _ hadj he (hf ▸ hP.hb)

lemma Pre22.sat_ne (hP : Pre22 c C p) {L : Leaf k h} {q s : LPos} (hq : q.IsCore) {e : Fin n}
    (he : p (L.v c q) = some e) (hs : s.IsSat) : p (L.v c s) ≠ some e := by
  have hW : IsW c (L.v c s) := ⟨rfl, hs⟩
  rcases hP.core_cases hq he with rfl | rfl | hCs
  · exact hP.W_ne_c0 hW
  · exact hP.W_ne_pp hW
  · obtain ⟨i, hi⟩ := hP.hcoreA L q e hq he hCs
    exact hP.proper _ _ _ (adj_a.mpr (Or.inr ⟨L.t, L.w, L.hw, s, hs, rfl⟩)) hi

lemma Pre22.legal_part (hP : Pre22 c C p) {L : Leaf k h} {q q' : LPos} (hq : q.IsCore)
    (hq' : q'.IsCore) (hpart : ¬ LAdj q q') {e : Fin n} (he : p (L.v c q') = some e)
    (hn : p (L.v c q) = none) : Legal (Gr k h) p (L.v c q) e :=
  legal_same_part hP.proper hq hq' hpart he hn (fun _s hs _ => hP.sat_ne hq' he hs)

lemma Pre22.legal_core_c0 (hP : Pre22 c C p) {L : Leaf k h} {q : LPos} (hq : q.IsCore)
    (hn : p (L.v c q) = none) (hopp : ∀ q', q'.IsCore → LAdj q q' → p (L.v c q') ≠ some C.c0) :
    Legal (Gr k h) p (L.v c q) C.c0 := by
  refine ⟨hn, fun y hy => ?_⟩
  rcases core_nbr hq hy with ⟨q', hq', hqq', rfl⟩ | hW
  · exact hopp q' hq' hqq'
  · exact hP.W_ne_c0 hW

lemma Pre22.legal_A_c0 (hP : Pre22 c C p) {i : Fin (k - 3)} (hn : p (Vx.a c i) = none) :
    Legal (Gr k h) p (Vx.a c i) C.c0 := by
  refine ⟨hn, fun y hy => hP.W_ne_c0 ?_⟩
  rcases adj_a.mp hy with rfl | ⟨t, w, hw, q, hq, rfl⟩
  · exact rfl
  · exact ⟨rfl, hq⟩

/-- Opposite parts: own part blank means the other part avoids `c0`. -/
lemma Sides22.opp_ne (hS : Sides22 c C p) {L : Leaf k h} {q : LPos} (hq : q.IsCore)
    (hown : ∀ q', q'.IsCore → ¬ LAdj q q' → p (L.v c q') = none) :
    ∀ q', q'.IsCore → LAdj q q' → p (L.v c q') ≠ some C.c0 ∧ p (L.v c q') ≠ some C.pp := by
  intro q' hq' hqq'
  cases q with
  | x i =>
    obtain ⟨j, rfl⟩ : ∃ j, q' = .y j := by
      rcases ladj_x.mp hqq' with h' | rfl
      · exact h'
      · exact absurd hq' (by simp)
    exact hS.2 L (fun i' => hown (.x i') (by simp) (by simp [LAdj, Adj0])) j
  | y j =>
    obtain ⟨i, rfl⟩ : ∃ i, q' = .x i := by
      rcases ladj_y.mp hqq' with h' | ⟨s, rfl, -⟩
      · exact h'
      · exact absurd hq' (by simp)
    exact hS.1 L (fun j' => hown (.y j') (by simp) (by simp [LAdj, Adj0])) i
  | sx => exact absurd hq (by simp)
  | sp _ => exact absurd hq (by simp)

theorem Inv22.not_blocked (hI : Inv22 c C p) : ¬ BlockedIn (Gr k h) (Fset k h c) p := by
  rintro ⟨v, hv, hvn, hall⟩
  suffices ∃ e, Legal (Gr k h) p v e by
    obtain ⟨e, hl⟩ := this
    obtain ⟨w, hw, hwe⟩ := hall e
    exact hl.2 w hw hwe
  have hP := hI.pre
  rcases isW_or_core_or_UA hv with ⟨i, rfl⟩ | ⟨i, rfl⟩ | hW | ⟨L, q, hq, rfl⟩
  · rcases hP.hU i with h' | h' <;> rw [h'] at hvn <;> cases hvn
  · exact ⟨_, hP.legal_A_c0 hvn⟩
  · have hvb : v ≠ b c := fun h' => by rw [h', hP.hb] at hvn; cases hvn
    exact ⟨_, legal_color_b hP.proper hP.hb hW hvb hvn⟩
  · by_cases hrep : ∃ q', q'.IsCore ∧ ¬ LAdj q q' ∧ p (L.v c q') ≠ none
    · obtain ⟨q', hq', hpart, hne⟩ := hrep
      obtain ⟨e, he⟩ := opt_ne_none hne
      exact ⟨e, hP.legal_part hq hq' hpart he hvn⟩
    · push Not at hrep
      exact ⟨_, hP.legal_core_c0 hq hvn (fun q' hq' hqq' =>
        (hI.sides.opp_ne hq hrep q' hq' hqq').1)⟩

/-! ### Preservation -/

lemma Pre22.after (hP : Pre22 c C p) {v : Vx k h} {e : Fin n} (hl : Legal (Gr k h) p v e)
    (hcnt : (unas c C (play p v e)).card ≤ blA c (play p v e) ∧
      (unas c C (play p v e)).card ≤ blB c (play p v e))
    (hcs : C.Cs e → ¬ Assigned c p e → ∀ (L : Leaf k h) q, v ≠ L.v c q)
    (hcA : ∀ (L : Leaf k h) q, q.IsCore → v = L.v c q → C.Cs e → ∃ i, p (Vx.a c i) = some e) :
    Pre22 c C (play p v e) := by
  refine ⟨hP.proper.play hl, play_of_some hl hP.hz, fun i => ?_, ?_, hP.hpc,
    play_of_some hl hP.hb, hcnt.1, hcnt.2, ?_, ?_⟩
  · rcases hP.hU i with h' | h'
    · exact Or.inl (play_of_some hl h')
    · exact Or.inr (play_of_some hl h')
  · obtain ⟨i, hi⟩ := hP.hUp; exact ⟨i, play_of_some hl hi⟩
  · intro e' hCs hna L q h'
    rcases play_eq_some.mp h' with ⟨hvq, rfl⟩ | ⟨-, h''⟩
    · exact hcs hCs (fun ha => hna (ha.play hl.1)) L q hvq.symm
    · exact hP.hun e' hCs (fun ha => hna (ha.play hl.1)) L q h''
  · intro L q e' hq h' hCs
    rcases play_eq_some.mp h' with ⟨hvq, rfl⟩ | ⟨-, h''⟩
    · obtain ⟨i, hi⟩ := hcA L q hq hvq.symm hCs
      exact ⟨i, play_keep hl.1 hi⟩
    · obtain ⟨i, hi⟩ := hP.hcoreA L q e' hq h'' hCs
      exact ⟨i, play_keep hl.1 hi⟩

lemma Sides22.after (hS : Sides22 c C p) {v : Vx k h} {e : Fin n} (_hv : p v = none)
    (hsX : ∀ (L : Leaf k h) i, v = L.v c (.x i) → (∀ j, p (L.v c (.y j)) = none) →
      e ≠ C.c0 ∧ e ≠ C.pp)
    (hsY : ∀ (L : Leaf k h) j, v = L.v c (.y j) → (∀ i, p (L.v c (.x i)) = none) →
      e ≠ C.c0 ∧ e ≠ C.pp) :
    Sides22 c C (play p v e) := by
  constructor
  · intro L hY i
    have hY' : ∀ j, p (L.v c (.y j)) = none := fun j => (play_eq_none.mp (hY j)).2
    by_cases hvx : L.v c (.x i) = v
    · rw [hvx, play_self]
      obtain ⟨h1, h2⟩ := hsX L i hvx.symm hY'
      exact ⟨fun h' => h1 (Option.some.inj h'), fun h' => h2 (Option.some.inj h')⟩
    · rw [play_ne _ hvx]; exact hS.1 L hY' i
  · intro L hX j
    have hX' : ∀ i, p (L.v c (.x i)) = none := fun i => (play_eq_none.mp (hX i)).2
    by_cases hvy : L.v c (.y j) = v
    · rw [hvy, play_self]
      obtain ⟨h1, h2⟩ := hsY L j hvy.symm hX'
      exact ⟨fun h' => h1 (Option.some.inj h'), fun h' => h2 (Option.some.inj h')⟩
    · rw [play_ne _ hvy]; exact hS.2 L hX' j

lemma Sides22.off (hS : Sides22 c C p) {v : Vx k h} {e : Fin n} (hv : p v = none)
    (hoff : ∀ (L : Leaf k h) q, q.IsCore → v ≠ L.v c q) : Sides22 c C (play p v e) :=
  hS.after hv (fun L i h' _ => absurd h' (hoff L _ (by simp)))
    (fun L j h' _ => absurd h' (hoff L _ (by simp)))

lemma lf_ne_A {L : Leaf k h} {q : LPos} {i : Fin (k - 3)} : L.v c q ≠ Vx.a c i := by simp [Leaf.v]
lemma lf_ne_B {L : Leaf k h} {q : LPos} {i : Fin (k - 3)} : L.v c q ≠ bb c i := by simp [Leaf.v]

/-- Assigning an unassigned color on a blank vertex of `A`. -/
lemma Pre22.assign_A (hP : Pre22 c C p) {e : Fin n} (he : e ∈ unas c C p) {i : Fin (k - 3)}
    (hi : p (Vx.a c i) = none) :
    Legal (Gr k h) p (Vx.a c i) e ∧ Pre22 c C (play p (Vx.a c i) e) := by
  obtain ⟨hCs, hna⟩ := mem_unas.mp he
  have hl : Legal (Gr k h) p (Vx.a c i) e := by
    refine ⟨hi, fun y hy => ?_⟩
    rcases adj_a.mp hy with rfl | ⟨t, w, hw, q, hq, rfl⟩
    · rw [hP.hb]; exact fun h' => hCs.2.2 (Option.some.inj h').symm
    · exact hP.hun e hCs hna ⟨t, w, hw⟩ q
  refine ⟨hl, hP.after hl ⟨?_, ?_⟩ (fun _ _ L q h' => lf_ne_A h'.symm)
    (fun L q _ h' _ => absurd h'.symm lf_ne_A)⟩
  · rw [unas_play_AB hi (Or.inl ⟨i, rfl⟩), card_erase_of_mem he]
    have := blA_play_A (a' := e) hi; have := hP.cntA; omega
  · rw [unas_play_AB hi (Or.inl ⟨i, rfl⟩), card_erase_of_mem he,
      blB_play_off (fun j => by simp)]
    have := hP.cntB; omega

/-- Assigning an unassigned color on a blank vertex of `B`. -/
lemma Pre22.assign_B (hP : Pre22 c C p) {e : Fin n} (he : e ∈ unas c C p) {i : Fin (k - 3)}
    (hi : p (bb c i) = none) :
    Legal (Gr k h) p (bb c i) e ∧ Pre22 c C (play p (bb c i) e) := by
  obtain ⟨hCs, hna⟩ := mem_unas.mp he
  have hl : Legal (Gr k h) p (bb c i) e := by
    refine ⟨hi, fun y hy => ?_⟩
    rcases adj_bb.mp hy with rfl | ⟨j, rfl⟩ | ⟨t, w, hw, q, hq, rfl⟩
    · rw [hP.hz]; exact fun h' => hCs.1 (Option.some.inj h').symm
    · rcases hP.hU j with h' | h' <;> rw [h']
      · exact fun h'' => hCs.1 (Option.some.inj h'').symm
      · exact fun h'' => hCs.2.1 (Option.some.inj h'').symm
    · exact hP.hun e hCs hna ⟨t, w, hw⟩ q
  refine ⟨hl, hP.after hl ⟨?_, ?_⟩ (fun _ _ L q h' => lf_ne_B h'.symm)
    (fun L q _ h' _ => absurd h'.symm lf_ne_B)⟩
  · rw [unas_play_AB hi (Or.inr ⟨i, rfl⟩), card_erase_of_mem he,
      blA_play_off (fun j => by simp)]
    have := hP.cntA; omega
  · rw [unas_play_AB hi (Or.inr ⟨i, rfl⟩), card_erase_of_mem he]
    have := blB_play_B (a' := e) hi; have := hP.cntB; omega

/-! ### Free moves -/

/-- Vertices of untouched cores. -/
def UT (c : Fin 3) (p : Pos (Vx k h) n) : Set (Vx k h) :=
  {v | ∃ (L : Leaf k h) (q : LPos), q.IsCore ∧ v = L.v c q ∧ ∀ q', q'.IsCore → p (L.v c q') = none}

lemma exists_blank_off_UT (hodd : ¬ Even (blanks (Fset k h c) p)) :
    ∃ v ∈ Fset k h c, p v = none ∧ v ∉ UT c p := by
  by_contra hno
  push Not at hno
  apply hodd
  have : {v | v ∈ Fset k h c ∧ p v = none} = UT c p := by
    ext v; constructor
    · rintro ⟨hv, hn⟩; exact hno v hv hn
    · rintro ⟨L, q, hq, rfl, hall⟩; exact ⟨by simp [Leaf.v], hall q hq⟩
  unfold blanks; rw [this]
  refine even_ncard_of_sw ?_ (by rintro ⟨L, q, -, h', -⟩; simp [Leaf.v] at h')
  rintro _ ⟨L, q, hq, rfl, hall⟩
  exact ⟨L, q.swap, LPos.swap_core q hq, rfl, hall⟩

theorem Pre22.free (hP : Pre22 c C p) (hS : Sides22 c C p)
    (hodd : ¬ Even (blanks (Fset k h c) p)) :
    ∃ v' ∈ Fset k h c, ∃ e, Legal (Gr k h) p v' e ∧ Inv22 c C (play p v' e) := by
  by_cases hr : 0 < (unas c C p).card
  · obtain ⟨e, he⟩ := card_pos.mp hr
    obtain ⟨i, hi⟩ := exists_blank_A (lt_of_lt_of_le hr hP.cntA)
    obtain ⟨hl, hP'⟩ := hP.assign_A he hi
    exact ⟨_, by simp, e, hl, hP', hS.off hi (fun L q _ h' => (lf_ne_A h'.symm)),
      Odd.blanks_play (by simp) hi hodd⟩
  have hr0 : (unas c C p).card = 0 := by omega
  have hcnt0 : ∀ v e, p v = none → (unas c C (play p v e)).card ≤ blA c (play p v e) ∧
      (unas c C (play p v e)).card ≤ blB c (play p v e) := by
    intro v e hv
    have := card_le_card (unas_play_subset (c := c) (C := C) (a' := e) hv)
    omega
  have hcs0 : ∀ e, C.Cs e → ¬ Assigned c p e → False := by
    intro e hCs hna
    have : e ∈ unas c C p := mem_unas.mpr ⟨hCs, hna⟩
    rw [card_eq_zero.mp hr0] at this; simp at this
  obtain ⟨v, hv, hvn, hvT⟩ := exists_blank_off_UT hodd
  have hpar := Odd.blanks_play (a := C.c0) hv hvn hodd
  rcases isW_or_core_or_UA hv with ⟨i, rfl⟩ | ⟨i, rfl⟩ | hW | ⟨L, q, hq, rfl⟩
  · rcases hP.hU i with h' | h' <;> rw [h'] at hvn <;> cases hvn
  · have hl := hP.legal_A_c0 hvn
    exact ⟨_, hv, _, hl, hP.after hl (hcnt0 _ _ hvn) (fun h' _ => absurd rfl h'.1)
      (fun L q _ h' _ => absurd h'.symm lf_ne_A), hS.off hvn (fun L q _ h' => lf_ne_A h'.symm),
      hpar⟩
  · have hvb : v ≠ b c := fun h' => by rw [h', hP.hb] at hvn; cases hvn
    have hl := legal_color_b hP.proper hP.hb hW hvb hvn
    refine ⟨_, hv, _, hl, hP.after hl (hcnt0 _ _ hvn) (fun h' _ => absurd rfl h'.2.2)
      (fun L q _ _ h' => absurd rfl h'.2.2), hS.off hvn ?_, Odd.blanks_play hv hvn hodd⟩
    intro L q hq h'; subst h'; exact not_sat_of_core hq hW.2
  · -- a core vertex of a touched leaf
    have htouch : ∃ q', q'.IsCore ∧ p (L.v c q') ≠ none := by
      by_contra h'; push Not at h'; exact hvT ⟨L, q, hq, rfl, h'⟩
    have hpar' : ∀ e, Even (blanks (Fset k h c) (play p (L.v c q) e)) :=
      fun e => Odd.blanks_play hv hvn hodd
    by_cases hrep : ∃ q', q'.IsCore ∧ ¬ LAdj q q' ∧ p (L.v c q') ≠ none
    · obtain ⟨q', hq', hpart, hne⟩ := hrep
      obtain ⟨e, he⟩ := opt_ne_none hne
      have hl := hP.legal_part hq hq' hpart he hvn
      refine ⟨_, hv, e, hl, hP.after hl (hcnt0 _ _ hvn) (fun hCs hna => (hcs0 e hCs hna).elim)
        (fun L' q'' _ _ hCs => hP.hcoreA L q' e hq' he hCs), hS.after hvn ?_ ?_, hpar' e⟩
      · intro L' i hvx hY
        obtain ⟨rfl, rfl⟩ := Leaf.v_eq_v.mp hvx
        obtain ⟨i', rfl⟩ : ∃ i', q' = .x i' := by
          cases q' <;> simp_all [LAdj, Adj0]
        obtain ⟨h1, h2⟩ := hS.1 L hY i'
        exact ⟨fun h' => h1 (h' ▸ he), fun h' => h2 (h' ▸ he)⟩
      · intro L' j hvy hX
        obtain ⟨rfl, rfl⟩ := Leaf.v_eq_v.mp hvy
        obtain ⟨j', rfl⟩ : ∃ j', q' = .y j' := by
          cases q' <;> simp_all [LAdj, Adj0]
        obtain ⟨h1, h2⟩ := hS.2 L hX j'
        exact ⟨fun h' => h1 (h' ▸ he), fun h' => h2 (h' ▸ he)⟩
    · push Not at hrep
      obtain ⟨q', hq', hne⟩ := htouch
      have hqq' : LAdj q q' := by
        by_contra h'; exact hne (hrep q' hq' h')
      have hl := hP.legal_core_c0 hq hvn (fun r hr hqr => (hS.opp_ne hq hrep r hr hqr).1)
      refine ⟨_, hv, _, hl, hP.after hl (hcnt0 _ _ hvn) (fun h' _ => absurd rfl h'.1)
        (fun _ _ _ _ h' => absurd rfl h'.1), hS.after hvn ?_ ?_, hpar' _⟩
      · intro L' i hvx hY
        obtain ⟨rfl, rfl⟩ := Leaf.v_eq_v.mp hvx
        obtain ⟨j, rfl⟩ : ∃ j, q' = .y j := by
          cases q' <;> simp_all [LAdj, Adj0]
        exact absurd (hY j) hne
      · intro L' j hvy hX
        obtain ⟨rfl, rfl⟩ := Leaf.v_eq_v.mp hvy
        obtain ⟨i, rfl⟩ : ∃ i, q' = .x i := by
          cases q' <;> simp_all [LAdj, Adj0]
        exact absurd (hX i) hne

/-! ### One round of the Section 2.2 defense -/

lemma core_not_adj_A {L : Leaf k h} {q : LPos} (hq : q.IsCore) {i : Fin (k - 3)} :
    ¬ (Gr k h).Adj (L.v c q) (Vx.a c i) := by
  intro h'; rcases (adj_core hq).mp h' with ⟨_, _, h''⟩ | ⟨_, h''⟩ | h'' | ⟨_, _, _, h''⟩ <;>
    simp at h''

lemma sat_not_adj_B {L : Leaf k h} {q : LPos} (hq : q.IsSat) {i : Fin (k - 3)} :
    ¬ (Gr k h).Adj (L.v c q) (bb c i) := by
  intro h'; rcases (adj_sat hq).mp h' with ⟨_, _, h''⟩ | h'' | ⟨_, h''⟩ | ⟨_, h''⟩ <;>
    simp at h''

lemma A_not_adj_B {i j : Fin (k - 3)} : ¬ (Gr k h).Adj (Vx.a c i) (bb c j) := by
  intro h'; rcases adj_a.mp h' with h'' | ⟨_, _, _, _, _, h''⟩ <;> simp at h''

theorem Inv22.step (hI : Inv22 c C p) {v : Vx k h} (hv : v ∈ Fset k h c) {e : Fin n}
    (hl : Legal (Gr k h) p v e) :
    ∃ v' ∈ Fset k h c, ∃ e', Legal (Gr k h) (play p v e) v' e' ∧
      Inv22 c C (play (play p v e) v' e') := by
  have hP := hI.pre
  have hS := hI.sides
  have hodd : ¬ Even (blanks (Fset k h c) (play p v e)) := Even.blanks_play hv hl.1 hI.par
  have hpar2 : ∀ v' e', v' ∈ Fset k h c → play p v e v' = none →
      Even (blanks (Fset k h c) (play (play p v e) v' e')) :=
    fun v' e' hv' hn' => Odd.blanks_play hv' hn' hodd
  -- R1: an unassigned color in a core
  by_cases hc1 : ∃ (L : Leaf k h) (q : LPos), q.IsCore ∧ v = L.v c q ∧ C.Cs e ∧ ¬ Assigned c p e
  · obtain ⟨L, q, hq, rfl, hCs, hna⟩ := hc1
    have he : e ∈ unas c C p := mem_unas.mpr ⟨hCs, hna⟩
    obtain ⟨i, hi⟩ := exists_blank_A (lt_of_lt_of_le (card_pos.mpr ⟨e, he⟩) hP.cntA)
    obtain ⟨hlA, hP'⟩ := hP.assign_A he hi
    have hne : L.v c q ≠ Vx.a c i := lf_ne_A
    have hlv : Legal (Gr k h) (play p (Vx.a c i) e) (L.v c q) e :=
      hlA.play_other hl hne.symm (Or.inl (core_not_adj_A hq))
    have hlA' : Legal (Gr k h) (play p (L.v c q) e) (Vx.a c i) e :=
      hl.play_other hlA hne (Or.inl (fun h' => core_not_adj_A hq h'.symm))
    refine ⟨Vx.a c i, by simp, e, hlA', ?_⟩
    rw [play_comm hne]
    have hassig : Assigned c (play p (Vx.a c i) e) e := ⟨i, Or.inl (play_self _ _ _)⟩
    refine ⟨hP'.after hlv ⟨?_, ?_⟩ (fun _ h' => absurd hassig h')
      (fun _ _ _ _ _ => ⟨i, play_self _ _ _⟩), ?_, ?_⟩
    · rw [unas_play_off (fun _ => lf_ne_A) (fun _ => lf_ne_B), blA_play_off (fun _ => lf_ne_A)]
      exact hP'.cntA
    · rw [unas_play_off (fun _ => lf_ne_A) (fun _ => lf_ne_B), blB_play_off (fun _ => lf_ne_B)]
      exact hP'.cntB
    · refine (hS.off hi (fun L' r _ h' => lf_ne_A h'.symm)).after hlv.1
        (fun _ _ _ _ => ⟨hCs.1, hCs.2.1⟩) (fun _ _ _ _ => ⟨hCs.1, hCs.2.1⟩)
    · rw [← play_comm hne]; exact hpar2 _ _ (by simp) (by rw [play_ne _ hne.symm]; exact hi)
  -- R2: an unassigned color on a satellite
  by_cases hc2 : ∃ (L : Leaf k h) (q : LPos), q.IsSat ∧ v = L.v c q ∧ C.Cs e ∧ ¬ Assigned c p e
  · obtain ⟨L, q, hq, rfl, hCs, hna⟩ := hc2
    have he : e ∈ unas c C p := mem_unas.mpr ⟨hCs, hna⟩
    obtain ⟨i, hi⟩ := exists_blank_B (lt_of_lt_of_le (card_pos.mpr ⟨e, he⟩) hP.cntB)
    obtain ⟨hlB, hP'⟩ := hP.assign_B he hi
    have hne : L.v c q ≠ bb c i := lf_ne_B
    have hlv : Legal (Gr k h) (play p (bb c i) e) (L.v c q) e :=
      hlB.play_other hl hne.symm (Or.inl (sat_not_adj_B hq))
    have hlB' : Legal (Gr k h) (play p (L.v c q) e) (bb c i) e :=
      hl.play_other hlB hne (Or.inl (fun h' => sat_not_adj_B hq h'.symm))
    refine ⟨bb c i, by simp, e, hlB', ?_⟩
    rw [play_comm hne]
    have hassig : Assigned c (play p (bb c i) e) e := ⟨i, Or.inr (play_self _ _ _)⟩
    refine ⟨hP'.after hlv ⟨?_, ?_⟩ (fun _ h' => absurd hassig h') ?_, ?_, ?_⟩
    · rw [unas_play_off (fun _ => lf_ne_A) (fun _ => lf_ne_B), blA_play_off (fun _ => lf_ne_A)]
      exact hP'.cntA
    · rw [unas_play_off (fun _ => lf_ne_A) (fun _ => lf_ne_B), blB_play_off (fun _ => lf_ne_B)]
      exact hP'.cntB
    · intro L' q' hq' h' _
      obtain ⟨-, rfl⟩ := Leaf.v_eq_v.mp h'
      exact absurd hq (not_sat_of_core hq')
    · refine (hS.off hi (fun L' r _ h' => lf_ne_B h'.symm)).off hlv.1 ?_
      intro L' r hr h'
      obtain ⟨-, rfl⟩ := Leaf.v_eq_v.mp h'
      exact not_sat_of_core hr hq
    · rw [← play_comm hne]; exact hpar2 _ _ (by simp) (by rw [play_ne _ hne.symm]; exact hi)
  -- R3: a move on A that does not assign, while colors remain
  by_cases hc3 : (∃ i, v = Vx.a c i) ∧ ¬ (C.Cs e ∧ ¬ Assigned c p e) ∧ 0 < (unas c C p).card
  · obtain ⟨⟨i, rfl⟩, hnr, hr⟩ := hc3
    obtain ⟨e', he'⟩ := card_pos.mp hr
    obtain ⟨j, hj⟩ := exists_blank_B (lt_of_lt_of_le hr hP.cntB)
    obtain ⟨hlB, hP'⟩ := hP.assign_B he' hj
    have hne : (Vx.a c i : Vx k h) ≠ bb c j := by simp
    have hlv : Legal (Gr k h) (play p (bb c j) e') (Vx.a c i) e :=
      hlB.play_other hl hne.symm (Or.inl A_not_adj_B)
    have hlB' : Legal (Gr k h) (play p (Vx.a c i) e) (bb c j) e' :=
      hl.play_other hlB hne (Or.inl (fun h' => A_not_adj_B h'.symm))
    refine ⟨bb c j, by simp, e', hlB', ?_⟩
    rw [play_comm hne]
    have hee' : e ≠ e' := by
      rintro rfl; exact hnr (mem_unas.mp he')
    have heu : e ∉ unas c C (play p (bb c j) e') := by
      intro h'
      obtain ⟨hCs, hna⟩ := mem_unas.mp h'
      exact hnr ⟨hCs, fun ha => hna (ha.play hj)⟩
    have hun_eq : unas c C (play (play p (bb c j) e') (Vx.a c i) e) =
        unas c C (play p (bb c j) e') := by
      rw [unas_play_AB hlv.1 (Or.inl ⟨i, rfl⟩), erase_eq_of_notMem heu]
    have hc1 := unas_play_AB (C := C) (a' := e') hj (Or.inr ⟨j, rfl⟩)
    refine ⟨hP'.after hlv ⟨?_, ?_⟩ (fun _ _ L q h' => lf_ne_A h'.symm)
      (fun L q _ h' _ => absurd h'.symm lf_ne_A), ?_, ?_⟩
    · rw [hun_eq, hc1, card_erase_of_mem he']
      have h1 := blA_play_A (p := play p (bb c j) e') (a' := e) hlv.1
      have h2 := blA_play_off (c := c) (p := p) (a' := e') (v := bb c j) (fun _ => by simp)
      have := hP.cntA; omega
    · rw [hun_eq, blB_play_off (fun _ => by simp)]; exact hP'.cntB
    · exact (hS.off hj (fun L r _ h' => lf_ne_B h'.symm)).off hlv.1
        (fun L r _ h' => lf_ne_A h'.symm)
    · rw [← play_comm hne]; exact hpar2 _ _ (by simp) (by rw [play_ne _ hne.symm]; exact hj)
  -- R4: a move on B that does not assign, while colors remain
  by_cases hc4 : (∃ i, v = bb c i) ∧ ¬ (C.Cs e ∧ ¬ Assigned c p e) ∧ 0 < (unas c C p).card
  · obtain ⟨⟨i, rfl⟩, hnr, hr⟩ := hc4
    obtain ⟨e', he'⟩ := card_pos.mp hr
    obtain ⟨j, hj⟩ := exists_blank_A (lt_of_lt_of_le hr hP.cntA)
    obtain ⟨hlA, hP'⟩ := hP.assign_A he' hj
    have hne : (bb c i : Vx k h) ≠ Vx.a c j := by simp
    have hlv : Legal (Gr k h) (play p (Vx.a c j) e') (bb c i) e :=
      hlA.play_other hl hne.symm (Or.inl (fun h' => A_not_adj_B h'.symm))
    have hlA' : Legal (Gr k h) (play p (bb c i) e) (Vx.a c j) e' :=
      hl.play_other hlA hne (Or.inl A_not_adj_B)
    refine ⟨Vx.a c j, by simp, e', hlA', ?_⟩
    rw [play_comm hne]
    have heu : e ∉ unas c C (play p (Vx.a c j) e') := by
      intro h'
      obtain ⟨hCs, hna⟩ := mem_unas.mp h'
      exact hnr ⟨hCs, fun ha => hna (ha.play hj)⟩
    have hun_eq : unas c C (play (play p (Vx.a c j) e') (bb c i) e) =
        unas c C (play p (Vx.a c j) e') := by
      rw [unas_play_AB hlv.1 (Or.inr ⟨i, rfl⟩), erase_eq_of_notMem heu]
    have hc1 := unas_play_AB (C := C) (a' := e') hj (Or.inl ⟨j, rfl⟩)
    refine ⟨hP'.after hlv ⟨?_, ?_⟩ (fun _ _ L q h' => lf_ne_B h'.symm)
      (fun L q _ h' _ => absurd h'.symm lf_ne_B), ?_, ?_⟩
    · rw [hun_eq, blA_play_off (fun _ => by simp)]; exact hP'.cntA
    · rw [hun_eq, hc1, card_erase_of_mem he']
      have h1 := blB_play_B (p := play p (Vx.a c j) e') (a' := e) hlv.1
      have h2 := blB_play_off (c := c) (p := p) (a' := e') (v := Vx.a c j) (fun _ => by simp)
      have := hP.cntB; omega
    · exact (hS.off hj (fun L r _ h' => lf_ne_A h'.symm)).off hlv.1
        (fun L r _ h' => lf_ne_B h'.symm)
    · rw [← play_comm hne]; exact hpar2 _ _ (by simp) (by rw [play_ne _ hne.symm]; exact hj)
  -- R5: first use of c0 or pp in a core whose opposite part is blank
  have hoffAB : ∀ (L : Leaf k h) (q : LPos) (x : Fin n) (pp' : Pos (Vx k h) n),
      (unas c C (play pp' (L.v c q) x)).card = (unas c C pp').card ∧
      blA c (play pp' (L.v c q) x) = blA c pp' ∧ blB c (play pp' (L.v c q) x) = blB c pp' :=
    fun L q x pp' => ⟨by rw [unas_play_off (fun _ => lf_ne_A) (fun _ => lf_ne_B)],
      blA_play_off (fun _ => lf_ne_A), blB_play_off (fun _ => lf_ne_B)⟩
  have notCs : ∀ x : Fin n, (x = C.c0 ∨ x = C.pp) → ¬ C.Cs x := by
    rintro x (rfl | rfl) hx
    · exact hx.1 rfl
    · exact hx.2.1 rfl
  by_cases hc5 : ∃ (L : Leaf k h) (q : LPos), q.IsCore ∧ v = L.v c q ∧ (e = C.c0 ∨ e = C.pp) ∧
      ∀ q', q'.IsCore → LAdj q q' → p (L.v c q') = none
  · obtain ⟨L, q, hq, rfl, hepp, hopp⟩ := hc5
    set e'' := if e = C.c0 then C.pp else C.c0 with he''
    have he''1 : e'' ≠ e := by
      rw [he'']; split_ifs with h'
      · exact fun h'' => hP.hpc (h''.trans h')
      · exact fun h'' => h' h''.symm
    have he''2 : e'' = C.c0 ∨ e'' = C.pp := by rw [he'']; split_ifs <;> simp
    have hP1 : Pre22 c C (play p (L.v c q) e) := hP.after hl
      ⟨by rw [(hoffAB L q e p).1, (hoffAB L q e p).2.1]; exact hP.cntA,
       by rw [(hoffAB L q e p).1, (hoffAB L q e p).2.2]; exact hP.cntB⟩
      (fun h' => absurd h' (notCs e hepp)) (fun _ _ _ _ h' => absurd h' (notCs e hepp))
    -- the opposite vertex
    obtain ⟨qo, hqo, hqqo, hqo_eq, hqx, hqy⟩ : ∃ qo, qo.IsCore ∧ LAdj q qo ∧
        (∀ r, r.IsCore → LAdj qo r → ¬ LAdj q r) ∧ (∀ i, q = .x i → qo = .y 6) ∧
        (∀ j, q = .y j → qo = .x 0) := by
      cases q with
      | x i => exact ⟨.y 6, by simp, by simp, fun r hr hr' => by
          cases r <;> simp_all [LAdj, Adj0], fun _ _ => rfl, fun _ h' => (by cases h')⟩
      | y j => exact ⟨.x 0, by simp, by simp, fun r hr hr' => by
          cases r <;> simp_all [LAdj, Adj0], fun _ h' => (by cases h'), fun _ _ => rfl⟩
      | sx => exact absurd hq (by simp)
      | sp _ => exact absurd hq (by simp)
    have hne : L.v c q ≠ L.v c qo := fun h' => ladj_irrefl q (Leaf.v_inj.mp h' ▸ hqqo)
    have hqon : p (L.v c qo) = none := hopp qo hqo hqqo
    -- vertices in the part of q avoid c0 and pp
    have hpart : ∀ r, r.IsCore → ¬ LAdj q r → p (L.v c r) ≠ some C.c0 ∧ p (L.v c r) ≠ some C.pp := by
      intro r hr hqr
      cases q with
      | x i =>
        obtain ⟨i', rfl⟩ : ∃ i', r = .x i' := by cases r <;> simp_all [LAdj, Adj0]
        exact hS.1 L (fun j => hopp (.y j) (by simp) (by simp)) i'
      | y j =>
        obtain ⟨j', rfl⟩ : ∃ j', r = .y j' := by cases r <;> simp_all [LAdj, Adj0]
        exact hS.2 L (fun i => hopp (.x i) (by simp) (by simp)) j'
      | sx => exact absurd hq (by simp)
      | sp _ => exact absurd hq (by simp)
    have hlo : Legal (Gr k h) (play p (L.v c q) e) (L.v c qo) e'' := by
      refine ⟨by rw [play_ne _ hne.symm]; exact hqon, fun y hy => ?_⟩
      rcases core_nbr hqo hy with ⟨r, hr, hqor, rfl⟩ | hW
      · have hqr := hqo_eq r hr hqor
        by_cases hrq : r = q
        · subst hrq; rw [play_self]; exact fun h' => he''1 (Option.some.inj h').symm
        · rw [play_ne _ (fun h' => hrq (Leaf.v_inj.mp h'))]
          rcases he''2 with h' | h'
          · rw [h']; exact (hpart r hr hqr).1
          · rw [h']; exact (hpart r hr hqr).2
      · rcases he''2 with h' | h'
        · rw [h']; exact hP1.W_ne_c0 hW
        · rw [h']; exact hP1.W_ne_pp hW
    refine ⟨L.v c qo, by simp [Leaf.v], e'', hlo, ⟨?_, ?_, ?_⟩⟩
    · refine hP1.after hlo ⟨?_, ?_⟩ (fun h' => absurd h' (notCs e'' he''2))
        (fun _ _ _ _ h' => absurd h' (notCs e'' he''2))
      · rw [(hoffAB L qo e'' _).1, (hoffAB L qo e'' _).2.1]; exact hP1.cntA
      · rw [(hoffAB L qo e'' _).1, (hoffAB L qo e'' _).2.2]; exact hP1.cntB
    · -- sides: the leaf L now has both parts represented
      have hval : ∀ L' : Leaf k h, L' ≠ L → ∀ r,
          play (play p (L.v c q) e) (L.v c qo) e'' (L'.v c r) = p (L'.v c r) := by
        intro L' hL' r
        rw [play_ne _ (fun h' => hL' (Leaf.v_eq_v.mp h').1),
          play_ne _ (fun h' => hL' (Leaf.v_eq_v.mp h').1)]
      have hq2 : play (play p (L.v c q) e) (L.v c qo) e'' (L.v c q) = some e := by
        rw [play_ne _ hne, play_self]
      have hqo2 : play (play p (L.v c q) e) (L.v c qo) e'' (L.v c qo) = some e'' := play_self _ _ _
      constructor
      · intro L' hY i
        by_cases hL : L' = L
        · subst hL; exfalso
          rcases (show (∃ i', q = .x i') ∨ ∃ j', q = .y j' by
            cases q <;> simp_all) with ⟨i', rfl⟩ | ⟨j', rfl⟩
          · have hq6 := hqx i' rfl; subst hq6; rw [hY 6] at hqo2; cases hqo2
          · rw [hY j'] at hq2; cases hq2
        · rw [hval L' hL]
          exact hS.1 L' (fun j => by rw [← hval L' hL]; exact hY j) i
      · intro L' hX j
        by_cases hL : L' = L
        · subst hL; exfalso
          rcases (show (∃ i', q = .x i') ∨ ∃ j', q = .y j' by
            cases q <;> simp_all) with ⟨i', rfl⟩ | ⟨j', rfl⟩
          · rw [hX i'] at hq2; cases hq2
          · have hq0 := hqy j' rfl; subst hq0; rw [hX 0] at hqo2; cases hqo2
        · rw [hval L' hL]
          exact hS.2 L' (fun i => by rw [← hval L' hL]; exact hX i) j
    · exact hpar2 _ _ (by simp [Leaf.v]) hlo.1
  -- free move
  have hcnt : (unas c C (play p v e)).card ≤ blA c (play p v e) ∧
      (unas c C (play p v e)).card ≤ blB c (play p v e) := by
    by_cases hvA : ∃ i, v = Vx.a c i
    · obtain ⟨i, rfl⟩ := hvA
      have hB' := blB_play_off (c := c) (p := p) (a' := e) (v := Vx.a c i) (fun _ => by simp)
      by_cases hred : C.Cs e ∧ ¬ Assigned c p e
      · have he : e ∈ unas c C p := mem_unas.mpr hred
        rw [unas_play_AB hl.1 (Or.inl ⟨i, rfl⟩), card_erase_of_mem he, hB']
        have := blA_play_A (a' := e) hl.1; have := hP.cntA; have := hP.cntB; omega
      · have h0 : (unas c C p).card = 0 := by
          by_contra h0; exact hc3 ⟨⟨i, rfl⟩, hred, Nat.pos_of_ne_zero h0⟩
        have := card_le_card (unas_play_subset (c := c) (C := C) (a' := e) hl.1); omega
    by_cases hvB : ∃ i, v = bb c i
    · obtain ⟨i, rfl⟩ := hvB
      have hA' := blA_play_off (c := c) (p := p) (a' := e) (v := bb c i) (fun _ => by simp)
      by_cases hred : C.Cs e ∧ ¬ Assigned c p e
      · have he : e ∈ unas c C p := mem_unas.mpr hred
        rw [unas_play_AB hl.1 (Or.inr ⟨i, rfl⟩), card_erase_of_mem he, hA']
        have := blB_play_B (a' := e) hl.1; have := hP.cntA; have := hP.cntB; omega
      · have h0 : (unas c C p).card = 0 := by
          by_contra h0; exact hc4 ⟨⟨i, rfl⟩, hred, Nat.pos_of_ne_zero h0⟩
        have := card_le_card (unas_play_subset (c := c) (C := C) (a' := e) hl.1); omega
    push Not at hvA hvB
    rw [unas_play_off hvA hvB, blA_play_off hvA, blB_play_off hvB]
    exact ⟨hP.cntA, hP.cntB⟩
  have hP1 : Pre22 c C (play p v e) := by
    refine hP.after hl hcnt ?_ ?_
    · intro hCs hna L q hvq
      rcases core_or_sat q with hq | hq
      · exact hc1 ⟨L, q, hq, hvq, hCs, hna⟩
      · exact hc2 ⟨L, q, hq, hvq, hCs, hna⟩
    · intro L q hq hvq hCs
      have hA : Assigned c p e := by
        by_contra hna; exact hc1 ⟨L, q, hq, hvq, hCs, hna⟩
      obtain ⟨i, hi | hi⟩ := hA
      · exact ⟨i, hi⟩
      · subst hvq
        exact absurd hi (hl.2 _ ((adj_core hq).mpr (Or.inr (Or.inl ⟨i, rfl⟩))))
  have hS1 : Sides22 c C (play p v e) := by
    refine hS.after hl.1 ?_ ?_
    · intro L i hvx hY
      by_contra hce
      have hce' : e = C.c0 ∨ e = C.pp := by
        by_contra h'; push Not at h'; exact hce h'
      refine hc5 ⟨L, .x i, by simp, hvx, hce', fun q' hq' hqq' => ?_⟩
      obtain ⟨j, rfl⟩ : ∃ j, q' = .y j := by
        rcases ladj_x.mp hqq' with h' | rfl
        · exact h'
        · exact absurd hq' (by simp)
      exact hY j
    · intro L j hvy hX
      by_contra hce
      have hce' : e = C.c0 ∨ e = C.pp := by
        by_contra h'; push Not at h'; exact hce h'
      refine hc5 ⟨L, .y j, by simp, hvy, hce', fun q' hq' hqq' => ?_⟩
      obtain ⟨i, rfl⟩ : ∃ i, q' = .x i := by
        rcases ladj_y.mp hqq' with h' | ⟨s, rfl, -⟩
        · exact h'
        · exact absurd hq' (by simp)
      exact hX i
  exact hP1.free hS1 hodd

/-- **Section 2.2.** From the two-protected-color invariant Alice wins on the copy. -/
theorem Inv22.win (hI : Inv22 c C p) : AliceWinsIn (Gr k h) (Fset k h c) false p :=
  aliceWinsIn_of_inv (Fset k h c) (Inv22 c C) (fun _ h => h.not_blocked)
    (fun _ h _v hv _a hl => Or.inr (h.step hv hl)) p hI

end ZhuColoringGame
end

-- AliceOpen
section
/-!
# Section 2.3: reaching one of the two defenses
-/


namespace ZhuColoringGame

open Vx LPos Finset

variable {k h n : ℕ}

/-- Iterated moves. -/
def plays {V : Type*} [DecidableEq V] (p : Pos V n) : List (V × Fin n) → Pos V n
  | [] => p
  | (v, col) :: l => plays (play p v col) l

lemma plays_some {V : Type*} [DecidableEq V] :
    ∀ (l : List (V × Fin n)) (p : Pos V n) (w : V) (col : Fin n),
      plays p l w = some col → (w, col) ∈ l ∨ p w = some col
  | [], p, w, col, h' => Or.inr h'
  | (v, c') :: l, p, w, col, h' => by
    rcases plays_some l (play p v c') w col h' with h1 | h1
    · exact Or.inl (List.mem_cons_of_mem _ h1)
    · rcases play_eq_some.mp h1 with ⟨rfl, rfl⟩ | ⟨-, h2⟩
      · exact Or.inl List.mem_cons_self
      · exact Or.inr h2

lemma fresh_of_card {s : Finset (Fin n)} (h : s.card < n) : ∃ a, a ∉ s :=
  exists_not_mem_of_card_lt h

lemma fresh1 (hn : 2 ≤ n) (x : Fin n) : ∃ a, a ≠ x := by
  obtain ⟨a, ha⟩ := fresh_of_card (s := {x}) (by simp; omega)
  exact ⟨a, by simpa using ha⟩

lemma fresh2 (hn : 3 ≤ n) (x y : Fin n) : ∃ a, a ≠ x ∧ a ≠ y := by
  obtain ⟨a, ha⟩ := fresh_of_card (s := {x, y}) (lt_of_le_of_lt (card_insert_le _ _)
    (by simp; omega))
  exact ⟨a, by simpa using ha⟩

lemma fresh3 (hn : 4 ≤ n) (x y z : Fin n) : ∃ a, a ≠ x ∧ a ≠ y ∧ a ≠ z := by
  have : ({x, y, z} : Finset (Fin n)).card < n :=
    lt_of_le_of_lt (card_insert_le _ _) (lt_of_le_of_lt (Nat.succ_le_succ (card_insert_le _ _))
      (by simp; omega))
  obtain ⟨a, ha⟩ := fresh_of_card this
  exact ⟨a, by simpa using ha⟩

lemma fresh4 (hn : 5 ≤ n) (x y z w : Fin n) : ∃ a, a ≠ x ∧ a ≠ y ∧ a ≠ z ∧ a ≠ w := by
  have h1 : ({x, y, z, w} : Finset (Fin n)).card ≤ 4 := by
    refine (card_insert_le _ _).trans ?_
    refine Nat.succ_le_succ ((card_insert_le _ _).trans ?_)
    refine Nat.succ_le_succ ((card_insert_le _ _).trans ?_)
    simp
  obtain ⟨a, ha⟩ := fresh_of_card (s := {x, y, z, w}) (by omega)
  exact ⟨a, by simpa using ha⟩

lemma card_le_four (x y z w : Fin n) : ({x, y, z, w} : Finset (Fin n)).card ≤ 4 := by
  refine (card_insert_le _ _).trans ?_
  refine Nat.succ_le_succ ((card_insert_le _ _).trans ?_)
  refine Nat.succ_le_succ ((card_insert_le _ _).trans ?_)
  simp

lemma card_le_five (x y z w t : Fin n) : ({x, y, z, w, t} : Finset (Fin n)).card ≤ 5 :=
  (card_insert_le _ _).trans (Nat.succ_le_succ (card_le_four _ _ _ _))

/-- Colors present on `F ∪ {z}`. -/
def ColorsIn (c : Fin 3) (p : Pos (Vx k h) n) (T : Finset (Fin n)) : Prop :=
  ∀ w, (w ∈ Fset k h c ∨ w = z) → ∀ x, p w = some x → x ∈ T

lemma ColorsIn.play {c : Fin 3} {p : Pos (Vx k h) n} {T : Finset (Fin n)} (hT : ColorsIn c p T)
    (v : Vx k h) (a : Fin n) : ColorsIn c (play p v a) (insert a T) := by
  intro w hw x hx
  rcases play_eq_some.mp hx with ⟨-, rfl⟩ | ⟨-, hx'⟩
  · exact mem_insert_self _ _
  · exact mem_insert_of_mem (hT w hw x hx')

lemma ColorsIn.legal {c : Fin 3} {p : Pos (Vx k h) n} {T : Finset (Fin n)} (hT : ColorsIn c p T)
    (hcard : T.card < n) {v : Vx k h} (hv : v ∈ Fset k h c) (hn : p v = none) :
    ∃ a, Legal (Gr k h) p v a := by
  refine exists_legal_of_forb_card hn (lt_of_le_of_lt (card_le_card ?_) hcard)
  intro x hx
  obtain ⟨w, hw, hwx⟩ := mem_forb.mp hx
  exact hT w (nbr_of_inF hv hw) x hwx

lemma ColorsIn.not_blocked {c : Fin 3} {p : Pos (Vx k h) n} {T : Finset (Fin n)}
    (hT : ColorsIn c p T) (hcard : T.card < n) : ¬ BlockedIn (Gr k h) (Fset k h c) p := by
  rintro ⟨v, hv, hvn, hall⟩
  obtain ⟨a, hl⟩ := hT.legal hcard hv hvn
  obtain ⟨w, hw, hwa⟩ := hall a
  exact hl.2 w hw hwa

lemma ColorsIn.mono {c : Fin 3} {p : Pos (Vx k h) n} {T T' : Finset (Fin n)}
    (hT : ColorsIn c p T) (h' : T ⊆ T') : ColorsIn c p T' :=
  fun w hw x hx => h' (hT w hw x hx)

lemma not_adj_b_of_isW {c : Fin 3} {w : Vx k h} (hw : IsW c w) : ¬ (Gr k h).Adj (b c) w := by
  intro h'
  rcases adj_b.mp h' with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨t, w', hw', q, hq, rfl⟩
  · exact hw
  · exact hw
  · exact hw
  · exact not_sat_of_core hq hw.2

lemma forb_subset_of {c : Fin 3} {p : Pos (Vx k h) n} {T : Finset (Fin n)}
    (h' : ∀ w, (Gr k h).Adj (b c) w → ∀ x, p w = some x → x ∈ T) :
    forb (Gr k h) p (b c) ⊆ T := by
  intro x hx
  obtain ⟨w, hw, hwx⟩ := mem_forb.mp hx
  exact h' w hw x hwx

lemma fin3_cases (i : Fin 3) : i ≠ i + 1 ∧ i ≠ i + 2 ∧ i + 1 ≠ i + 2 := by
  fin_cases i <;> decide

lemma fin3_all (i j : Fin 3) : j = i ∨ j = i + 1 ∨ j = i + 2 := by
  fin_cases i <;> fin_cases j <;> decide

/-- Starting position of a copy: everything in it blank, the hub colored `c0`. -/
structure Start (c : Fin 3) (c0 : Fin n) (p : Pos (Vx k h) n) : Prop where
  proper : Proper (Gr k h) p
  hz : p z = some c0
  blank : ∀ v ∈ Fset k h c, p v = none

lemma Start.colorsIn {c : Fin 3} {c0 : Fin n} {p : Pos (Vx k h) n} (H : Start c c0 p) :
    ColorsIn c p {c0} := by
  rintro w (hw | rfl) x hx
  · rw [H.blank w hw] at hx; cases hx
  · rw [H.hz] at hx; cases hx; simp

lemma Start.par {c : Fin 3} {c0 : Fin n} {p : Pos (Vx k h) n} (H : Start c c0 p) :
    Even (blanks (Fset k h c) p) := by
  rw [blanks_of_all_blank H.blank]; exact even_Fset c


lemma ColorsIn.legal_fresh {c : Fin 3} {p : Pos (Vx k h) n} {T : Finset (Fin n)}
    (hT : ColorsIn c p T) {v : Vx k h} (hv : v ∈ Fset k h c) (hn : p v = none) {x : Fin n}
    (hx : x ∉ T) : Legal (Gr k h) p v x := by
  refine ⟨hn, fun w hw hwx => hx ?_⟩
  exact hT w (nbr_of_inF hv hw) x hwx

lemma Start.forb_b {c : Fin 3} {c0 : Fin n} {p : Pos (Vx k h) n} (H : Start c c0 p) :
    forb (Gr k h) p (b c) ⊆ {c0} := by
  intro x hx
  obtain ⟨w, hw, hwx⟩ := mem_forb.mp hx
  rcases nbr_of_inF (c := c) (by simp) hw with hF | rfl
  · rw [H.blank w hF] at hwx; cases hwx
  · rw [H.hz] at hwx; cases hwx; simp

lemma forb_sub_play {p : Pos (Vx k h) n} {x : Vx k h} {S : Finset (Fin n)}
    (hS : forb (Gr k h) p x ⊆ S) (v : Vx k h) (y : Fin n) :
    forb (Gr k h) (play p v y) x ⊆ insert y S :=
  fun _ hc => (Finset.insert_subset_insert _ hS) (forb_play_subset hc)

lemma forb_sub_play_na {p : Pos (Vx k h) n} {x : Vx k h} {S : Finset (Fin n)}
    (hS : forb (Gr k h) p x ⊆ S) {v : Vx k h} (hv : ¬ (Gr k h).Adj x v) (y : Fin n) :
    forb (Gr k h) (play p v y) x ⊆ S :=
  (forb_play_of_not_adj hv).trans hS

lemma play_some_cases {p : Pos (Vx k h) n} {v w : Vx k h} {x y : Fin n}
    (hw : play p v x w = some y) : (w = v ∧ y = x) ∨ p w = some y := by
  rcases play_eq_some.mp hw with ⟨h1, h2⟩ | ⟨-, h2⟩
  · exact Or.inl ⟨h1, h2.symm⟩
  · exact Or.inr h2

lemma play_none_of {p : Pos (Vx k h) n} {v w : Vx k h} {x : Fin n} (hw : p w = none)
    (hne : w ≠ v) : play p v x w = none := by
  rw [play_ne _ hne]; exact hw

lemma even2 {c : Fin 3} {p : Pos (Vx k h) n} (he : Even (blanks (Fset k h c) p)) {v w : Vx k h}
    {x y : Fin n} (hv : v ∈ Fset k h c) (hvn : p v = none) (hw : w ∈ Fset k h c)
    (hwn : play p v x w = none) : Even (blanks (Fset k h c) (play (play p v x) w y)) :=
  Odd.blanks_play hw hwn (Even.blanks_play hv hvn he)

lemma leaf_ne_u {L : Leaf k h} {c c' : Fin 3} {q : LPos} {i : Fin 3} : L.v c q ≠ u c' i := by
  simp [Leaf.v]

lemma leaf_ne_b {L : Leaf k h} {c c' : Fin 3} {q : LPos} : L.v c q ≠ b c' := by
  simp [Leaf.v]

lemma leaf_mem {L : Leaf k h} {c : Fin 3} {q : LPos} : L.v c q ∈ Fset k h c := by
  simp [Leaf.v]

lemma u_ne_u {c : Fin 3} {i j : Fin 3} (h' : i ≠ j) : (u c i : Vx k h) ≠ u c j := by
  simp [h']

variable {c : Fin 3} {c0 : Fin n} {p : Pos (Vx k h) n}

/-- Case B of the opening: Bob first plays a nonzero color on `U`. -/
lemma open_caseB (hn6 : 6 ≤ n) (H : Start c c0 p) {i : Fin 3} {a0 : Fin n}
    (hl : Legal (Gr k h) p (u c i) a0) (ha : a0 ≠ c0) :
    AliceWinsIn (Gr k h) (Fset k h c) true (play p (u c i) a0) := by
  obtain ⟨hj1, -, -⟩ := fin3_cases i
  obtain ⟨q, hq0, hqa⟩ := fresh2 (by omega) c0 a0
  set p1 := play p (u c i) a0 with hp1
  have hT1 : ColorsIn c p1 {a0, c0} := H.colorsIn.play _ _
  have hn1 : p1 (u c (i + 1)) = none := play_none_of (H.blank _ (by simp)) (u_ne_u (Ne.symm hj1))
  have hl2 : Legal (Gr k h) p1 (u c (i + 1)) q := hT1.legal_fresh (by simp) hn1 (by simp [hq0, hqa])
  refine AliceWinsIn.alice _ _ (hT1.not_blocked (lt_of_le_of_lt Finset.card_le_two (by omega)))
    (by simp) hl2 ?_
  refine Inv21.win (C := ⟨c0, a0, q⟩) hn6 ⟨⟨(H.proper.play hl).play hl2, ?_, ⟨i, ?_⟩, ⟨i + 1, ?_⟩,
    Ne.symm ha, Ne.symm hq0, Ne.symm hqa⟩, ?_, ?_, ?_⟩
  · exact play_of_some hl2 (play_of_some hl H.hz)
  · exact play_of_some hl2 (play_self _ _ _)
  · exact play_self _ _ _
  · intro L; right
    intro q1 q2 a1 a2 hq1 hq2 h1 h2 _ _
    rw [play_ne _ leaf_ne_u, hp1, play_ne _ leaf_ne_u, H.blank _ leaf_mem] at h1
    cases h1
  · right
    exact (Finset.card_le_card (forb_sub_play (forb_sub_play H.forb_b _ _) _ _)).trans
      (Finset.card_le_three.trans (by omega))
  · exact even2 H.par (by simp) hl.1 (by simp) hn1


lemma Start.leaf_none (H : Start c c0 p) (L : Leaf k h) (q : LPos) : p (L.v c q) = none :=
  H.blank _ leaf_mem

lemma unas_card_le (C : Cfg22 n) (h01 : C.c0 ≠ C.pp) (h0f : C.c0 ≠ C.f) (hpf : C.pp ≠ C.f) :
    (unas c C p).card ≤ n - 3 := by
  classical
  unfold unas
  have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (fun e => C.Cs e ∧ ¬ Assigned c p e)
  have h2 : ({C.c0, C.pp, C.f} : Finset (Fin n)) ⊆
      Finset.univ.filter (fun e => ¬ (C.Cs e ∧ ¬ Assigned c p e)) := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    simp only [Cfg22.Cs]
    rcases he with rfl | rfl | rfl <;> simp
  have h3 : ({C.c0, C.pp, C.f} : Finset (Fin n)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h01, h0f]), Finset.card_pair hpf]
  have := Finset.card_le_card h2
  simp only [Finset.card_univ, Fintype.card_fin] at h1
  have key : (Finset.univ.filter (fun e => C.Cs e ∧ ¬ Assigned c p e)).card ≤ n - 3 := by omega
  convert key

lemma blA_full (hA : ∀ i, p (Vx.a c i) = none) : blA c p = k - 3 := by
  classical
  unfold blA
  rw [Finset.filter_true_of_mem (fun i _ => hA i)]
  simp

lemma blB_full (hB : ∀ i, p (bb c i) = none) : blB c p = k - 3 := by
  classical
  unfold blB
  rw [Finset.filter_true_of_mem (fun i _ => hB i)]
  simp


lemma ins_self (x : Fin n) : (insert x {x} : Finset (Fin n)) = {x} :=
  Finset.insert_eq_of_mem (Finset.mem_singleton_self _)

/-- Case A of the opening: Bob first plays the hub color on `U`. -/
lemma open_caseA (hn6 : 6 ≤ n) (hnk : n ≤ k) (H : Start c c0 p) {i : Fin 3}
    (hl : Legal (Gr k h) p (u c i) c0) :
    AliceWinsIn (Gr k h) (Fset k h c) true (play p (u c i) c0) := by
  obtain ⟨hj1, hj2, h12⟩ := fin3_cases i
  obtain ⟨pc, hpc⟩ := fresh1 (by omega) c0
  set p1 := play p (u c i) c0 with hp1
  have hT1 : ColorsIn c p1 {c0} := by
    have := H.colorsIn.play (u c i) c0; rwa [ins_self] at this
  have hforb1 : forb (Gr k h) p1 (b c) ⊆ {c0} := by
    have := forb_sub_play H.forb_b (u c i) c0; rwa [ins_self] at this
  have hn1 : p1 (u c (i + 1)) = none := play_none_of (H.blank _ (by simp)) (u_ne_u (Ne.symm hj1))
  have hl2 : Legal (Gr k h) p1 (u c (i + 1)) pc := hT1.legal_fresh (by simp) hn1 (by simp [hpc])
  refine AliceWinsIn.alice _ _ (hT1.not_blocked (by simp; omega)) (by simp) hl2 ?_
  set p2 := play p1 (u c (i + 1)) pc with hp2
  have hT2 : ColorsIn c p2 {pc, c0} := hT1.play _ _
  have hpr2 : Proper (Gr k h) p2 := (H.proper.play hl).play hl2
  have hz2 : p2 z = some c0 := play_of_some hl2 (play_of_some hl H.hz)
  have hu0 : p2 (u c i) = some c0 := play_of_some hl2 (play_self _ _ _)
  have hu1 : p2 (u c (i + 1)) = some pc := play_self _ _ _
  have hleaf2 : ∀ (L : Leaf k h) q, p2 (L.v c q) = none := by
    intro L q; rw [hp2, play_ne _ leaf_ne_u, hp1, play_ne _ leaf_ne_u]; exact H.leaf_none L q
  have hev2 : Even (blanks (Fset k h c) p2) := even2 H.par (by simp) hl.1 (by simp) hn1
  have hforb2 : forb (Gr k h) p2 (b c) ⊆ {pc, c0} := forb_sub_play hforb1 _ _
  have hblank2 : ∀ w ∈ Fset k h c, w ≠ u c i → w ≠ u c (i + 1) → p2 w = none := by
    intro w hw h1 h2; rw [hp2, play_ne _ h2, hp1, play_ne _ h1]; exact H.blank w hw
  refine AliceWinsIn.bob (hT2.not_blocked (lt_of_le_of_lt Finset.card_le_two (by omega))) ?_
  intro v hv e hl3
  set p3 := play p2 v e with hp3
  have hT3 : ColorsIn c p3 {e, pc, c0} := hT2.play _ _
  have hpr3 := hpr2.play hl3
  have hodd3 : ¬ Even (blanks (Fset k h c) p3) := Even.blanks_play hv hl3.1 hev2
  by_cases hvl : v = u c (i + 2)
  · subst hvl
    obtain ⟨f, hfe, hfp, hf0⟩ := fresh3 (by omega) e pc c0
    have hnb3 : p3 (b c) = none := play_none_of (hblank2 _ (by simp) (by simp) (by simp)) (by simp)
    have hl4 : Legal (Gr k h) p3 (b c) f := hT3.legal_fresh (by simp) hnb3 (by simp [hfe, hfp, hf0])
    refine AliceWinsIn.alice _ _ (hT3.not_blocked (lt_of_le_of_lt Finset.card_le_three (by omega)))
      (by simp) hl4 ?_
    have hpr4 := hpr3.play hl4
    have hz4 : play p3 (b c) f z = some c0 := play_of_some hl4 (play_of_some hl3 hz2)
    have hev4 := Odd.blanks_play (a := f) (by simp) hnb3 hodd3
    have hleaf4 : ∀ (L : Leaf k h) q, play p3 (b c) f (L.v c q) = none := by
      intro L q; rw [play_ne _ leaf_ne_b, hp3, play_ne _ leaf_ne_u]; exact hleaf2 L q
    have hu2' : play p3 (b c) f (u c (i + 2)) = some e := play_of_some hl4 (play_self _ _ _)
    have hu0' := play_of_some hl4 (play_of_some hl3 hu0)
    have hu1' := play_of_some hl4 (play_of_some hl3 hu1)
    by_cases he : e = c0 ∨ e = pc
    · have hA : ∀ j, play p3 (b c) f (Vx.a c j) = none := by
        intro j; rw [play_ne _ (by simp), hp3, play_ne _ (by simp)]
        exact hblank2 _ (by simp) (by simp) (by simp)
      have hB : ∀ j, play p3 (b c) f (bb c j) = none := by
        intro j; rw [play_ne _ (by simp), hp3, play_ne _ (by simp)]
        exact hblank2 _ (by simp) (by simp) (by simp)
      refine Inv22.win (C := ⟨c0, pc, f⟩) ⟨⟨hpr4, hz4, ?_, ⟨i + 1, hu1'⟩, hpc, play_self _ _ _,
        ?_, ?_, ?_, ?_⟩, ?_, hev4⟩
      · intro j
        rcases fin3_all i j with rfl | rfl | rfl
        · exact Or.inl hu0'
        · exact Or.inr hu1'
        · rcases he with rfl | rfl
          · exact Or.inl hu2'
          · exact Or.inr hu2'
      · refine (unas_card_le _ (Ne.symm hpc) (Ne.symm hf0) (Ne.symm hfp)).trans ?_
        rw [blA_full hA]; omega
      · refine (unas_card_le _ (Ne.symm hpc) (Ne.symm hf0) (Ne.symm hfp)).trans ?_
        rw [blB_full hB]; omega
      · intro e' _ _ L q; rw [hleaf4]; simp
      · intro L q e' _ h'; rw [hleaf4] at h'; cases h'
      · exact ⟨fun L _ i' => by simp [hleaf4], fun L _ j => by simp [hleaf4]⟩
    · push Not at he
      refine Inv21.win (C := ⟨c0, pc, e⟩) hn6 ⟨⟨hpr4, hz4, ⟨i + 1, hu1'⟩, ⟨i + 2, hu2'⟩,
        Ne.symm hpc, Ne.symm he.1, Ne.symm he.2⟩, ?_, Or.inl (by simp [play_self]), hev4⟩
      intro L; right; intro q1 q2 a1 a2 _ _ h1; rw [hleaf4] at h1; cases h1
  · obtain ⟨q, hqe, hqp, hq0⟩ := fresh3 (by omega) e pc c0
    have hn3 : p3 (u c (i + 2)) = none :=
      play_none_of (hblank2 _ (by simp) (u_ne_u (Ne.symm hj2)) (u_ne_u (Ne.symm h12)))
        (fun h' => hvl h'.symm)
    have hl4 : Legal (Gr k h) p3 (u c (i + 2)) q :=
      hT3.legal_fresh (by simp) hn3 (by simp [hqe, hqp, hq0])
    refine AliceWinsIn.alice _ _ (hT3.not_blocked (lt_of_le_of_lt Finset.card_le_three (by omega)))
      (by simp) hl4 ?_
    refine Inv21.win (C := ⟨c0, pc, q⟩) hn6 ⟨⟨hpr3.play hl4,
      play_of_some hl4 (play_of_some hl3 hz2), ⟨i + 1, play_of_some hl4 (play_of_some hl3 hu1)⟩,
      ⟨i + 2, play_self _ _ _⟩, Ne.symm hpc, Ne.symm hq0, Ne.symm hqp⟩, ?_, ?_,
      Odd.blanks_play (by simp) hn3 hodd3⟩
    · intro L; right
      have key : ∀ q' a', play p3 (u c (i + 2)) q (L.v c q') = some a' → a' = e := by
        intro q' a' h'
        rw [play_ne _ leaf_ne_u, hp3] at h'
        rcases play_some_cases h' with ⟨-, rfl⟩ | h'
        · rfl
        · rw [hleaf2] at h'; cases h'
      intro q1 q2 a1 a2 _ _ h1 h2 _ _
      rw [key _ _ h1, key _ _ h2]
    · by_cases hb4 : play p3 (u c (i + 2)) q (b c) = none
      · right
        exact (Finset.card_le_card (forb_sub_play (forb_sub_play hforb2 _ _) _ _)).trans
          Finset.card_le_four
      · left; exact hb4


/-! ### Case C: Bob starts outside `U` -/

lemma col_play {Q : Vx k h → Fin n → Prop} {p : Pos (Vx k h) n}
    (hcol : ∀ w ∈ Fset k h c, ∀ x, p w = some x → Q w x) (v : Vx k h) (y : Fin n) :
    ∀ w ∈ Fset k h c, ∀ x, play p v y w = some x → (w = v ∧ x = y) ∨ Q w x := by
  intro w hw x hx
  rcases play_some_cases hx with h' | h'
  · exact Or.inl h'
  · exact Or.inr (hcol w hw x h')

lemma blank_of_col {Q : Vx k h → Fin n → Prop} {p : Pos (Vx k h) n}
    (hcol : ∀ w ∈ Fset k h c, ∀ x, p w = some x → Q w x) {w : Vx k h} (hw : w ∈ Fset k h c)
    (hQ : ∀ x, ¬ Q w x) : p w = none := by
  rcases hp : p w with _ | x
  · rfl
  · exact absurd (hcol w hw x hp) (hQ x)

/-- The exceptional configuration: Bob's two moves put `c0` and `pc` in one part of a core. -/
def ExcC (c : Fin 3) (c0 pc : Fin n) (v v' : Vx k h) (a0 e : Fin n) : Prop :=
  ∃ (L : Leaf k h) (q1 q2 : LPos), q1.IsCore ∧ q2.IsCore ∧ ¬ LAdj q1 q2 ∧ v = L.v c q1 ∧
    v' = L.v c q2 ∧ a0 ≠ e ∧ (a0 = c0 ∨ a0 = pc) ∧ (e = c0 ∨ e = pc)

lemma exists_l {v' : Vx k h} : ∃ l : Fin 3, l ≠ 0 ∧ u c l ≠ v' := by
  by_cases h1 : u c 1 = v'
  · exact ⟨2, by decide, fun h2 => by rw [← h1] at h2; simp at h2⟩
  · exact ⟨1, by decide, h1⟩

section CaseC
variable {pc a0 e : Fin n} {v v' : Vx k h}

/-- Hypotheses on the position after Bob's second move in case C. -/
structure MidC (c : Fin 3) (c0 pc : Fin n) (v v' : Vx k h) (a0 e : Fin n) (p : Pos (Vx k h) n) :
    Prop where
  proper : Proper (Gr k h) p
  hz : p z = some c0
  hu0 : p (u c 0) = some pc
  hpc : pc ≠ c0
  hT : ColorsIn c p {e, pc, a0, c0}
  hforb : forb (Gr k h) p (b c) ⊆ {e, pc, c0}
  hcol : ∀ w ∈ Fset k h c, ∀ x, p w = some x →
    (w = v ∧ x = a0) ∨ (w = v' ∧ x = e) ∨ (w = u c 0 ∧ x = pc)
  hodd : ¬ Even (blanks (Fset k h c) p)
  hvU : ∀ j, v ≠ u c j
  hv : p v = some a0
  hv' : p v' = some e

lemma MidC.leaf {M : MidC c c0 pc v v' a0 e p} {L : Leaf k h} {q : LPos} {x : Fin n}
    (hx : p (L.v c q) = some x) : (L.v c q = v ∧ x = a0) ∨ (L.v c q = v' ∧ x = e) := by
  rcases M.hcol _ leaf_mem x hx with h' | h' | ⟨h', -⟩
  · exact Or.inl h'
  · exact Or.inr h'
  · exact absurd h' leaf_ne_u

lemma open_C_ord (hn6 : 6 ≤ n) (M : MidC c c0 pc v v' a0 e p)
    (hnexc : ¬ ExcC c c0 pc v v' a0 e) : AliceWinsIn (Gr k h) (Fset k h c) true p := by
  obtain ⟨l, hl0, hlv⟩ := exists_l (c := c) (v' := v')
  have hn3 : p (u c l) = none := by
    refine blank_of_col M.hcol (by simp) (fun x => ?_)
    rintro (⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩)
    · exact M.hvU l h'.symm
    · exact hlv h'
    · simp at h'; exact hl0 h'
  obtain ⟨q, hqe, hqp, hqa, hq0⟩ := fresh4 (by omega) e pc a0 c0
  have hl4 : Legal (Gr k h) p (u c l) q := M.hT.legal_fresh (by simp) hn3 (by simp [hqe, hqp, hqa, hq0])
  refine AliceWinsIn.alice _ _ (M.hT.not_blocked (lt_of_le_of_lt Finset.card_le_four (by omega)))
    (by simp) hl4 ?_
  have key : ∀ (L : Leaf k h) q' x, play p (u c l) q (L.v c q') = some x →
      (L.v c q' = v ∧ x = a0) ∨ (L.v c q' = v' ∧ x = e) := by
    intro L q' x hx
    rw [play_ne _ leaf_ne_u] at hx
    exact M.leaf hx
  refine Inv21.win (C := ⟨c0, pc, q⟩) hn6 ⟨⟨M.proper.play hl4, play_of_some hl4 M.hz,
    ⟨0, play_of_some hl4 M.hu0⟩, ⟨l, play_self _ _ _⟩, Ne.symm M.hpc, Ne.symm hq0, Ne.symm hqp⟩,
    ?_, ?_, Odd.blanks_play (by simp) hn3 M.hodd⟩
  · intro L
    by_cases hS : Safe c ⟨c0, pc, q⟩ (play p (u c l) q) L
    · exact Or.inl hS
    right
    intro q1 q2 a1 a2 hq1 hq2 h1 h2 hP1 hP2
    have mixed : ∀ q1 q2 : LPos, q1.IsCore → q2.IsCore → L.v c q1 = v → L.v c q2 = v' →
        Cfg21.P ⟨c0, pc, q⟩ a0 → Cfg21.P ⟨c0, pc, q⟩ e → a0 = e := by
      intro q1 q2 hq1 hq2 e1 e2 hP1 hP2
      by_contra hne
      have hP1' : a0 = c0 ∨ a0 = pc := by
        rcases hP1 with h' | h' | h'
        · exact Or.inl h'
        · exact Or.inr h'
        · exact absurd h'.symm hqa
      have hP2' : e = c0 ∨ e = pc := by
        rcases hP2 with h' | h' | h'
        · exact Or.inl h'
        · exact Or.inr h'
        · exact absurd h'.symm hqe
      by_cases hadj : LAdj q1 q2
      · refine hS (safe_of_opp hq1 hq2 hadj (a := a0) (a' := e) ?_ ?_ hP1 hP2)
        · rw [e1]; exact play_of_some hl4 M.hv
        · rw [e2]; exact play_of_some hl4 M.hv'
      · exact hnexc ⟨L, q1, q2, hq1, hq2, hadj, e1.symm, e2.symm, hne, hP1', hP2'⟩
    rcases key L q1 a1 h1 with ⟨e1, rfl⟩ | ⟨e1, rfl⟩ <;>
      rcases key L q2 a2 h2 with ⟨e2, rfl⟩ | ⟨e2, rfl⟩
    · rfl
    · exact mixed q1 q2 hq1 hq2 e1 e2 hP1 hP2
    · exact (mixed q2 q1 hq2 hq1 e2 e1 hP2 hP1).symm
    · rfl
  · by_cases hb4 : play p (u c l) q (b c) = none
    · right
      exact (Finset.card_le_card (forb_sub_play M.hforb _ _)).trans Finset.card_le_four
    · left; exact hb4


lemma fin3_third : ∀ i1 i2 : Fin 3, i1 ≠ i2 →
    ∃ i3, i3 ≠ i1 ∧ i3 ≠ i2 ∧ ∀ i, i = i1 ∨ i = i2 ∨ i = i3 := by decide

lemma isW_leaf_core {L : Leaf k h} {q : LPos} (hq : q.IsCore) : ¬ IsW c (L.v c q) := by
  simp only [Leaf.v, isW_lf, true_and]; exact not_sat_of_core hq

/-- The key fact after the exceptional core: other leaves carry only Bob's latest move. -/
lemma MidC.other_leaf (M : MidC c c0 pc v v' a0 e p) {L L' : Leaf k h} (hL : L' ≠ L)
    (hv : ∃ q, v = L.v c q) (hv' : ∃ q, v' = L.v c q) {w : Vx k h} {d : Fin n} (hw : ∃ q, w = L.v c q)
    {v'' : Vx k h} {e'' : Fin n} {l : Fin 3} {qq : Fin n} {q' : LPos} {y : Fin n}
    (hy : play (play (play p w d) v'' e'') (u c l) qq (L'.v c q') = some y) :
    L'.v c q' = v'' ∧ y = e'' := by
  rw [play_ne _ leaf_ne_u] at hy
  rcases play_some_cases hy with h' | hy
  · exact h'
  rcases play_some_cases hy with ⟨h', -⟩ | hy
  · obtain ⟨q, rfl⟩ := hw; exact absurd (Leaf.v_eq_v.mp h').1 hL
  rcases M.leaf hy with ⟨h', -⟩ | ⟨h', -⟩
  · obtain ⟨q, rfl⟩ := hv; exact absurd (Leaf.v_eq_v.mp h').1 hL
  · obtain ⟨q, rfl⟩ := hv'; exact absurd (Leaf.v_eq_v.mp h').1 hL

lemma open_C_excX (hn6 : 6 ≤ n) (M : MidC c c0 pc v v' a0 e p) {L : Leaf k h} {i1 i2 : Fin 3}
    (hv : v = L.v c (.x i1)) (hv' : v' = L.v c (.x i2)) (hne : a0 ≠ e) (ha : a0 = c0 ∨ a0 = pc)
    (he : e = c0 ∨ e = pc) : AliceWinsIn (Gr k h) (Fset k h c) true p := by
  have hi12 : i1 ≠ i2 := by
    rintro rfl; have := M.hv; rw [hv, ← hv', M.hv'] at this; exact hne (Option.some_inj.mp this).symm
  obtain ⟨i3, h31, h32, hall⟩ := fin3_third i1 i2 hi12
  have hc0 : ∃ i0, p (L.v c (.x i0)) = some c0 := by
    rcases ha with ha | ha
    · exact ⟨i1, hv ▸ ha ▸ M.hv⟩
    · rcases he with he | he
      · exact ⟨i2, hv' ▸ he ▸ M.hv'⟩
      · exact absurd (ha.trans he.symm) hne
  obtain ⟨i0, hi0⟩ := hc0
  have hn3 : p (L.v c (.x i3)) = none := by
    refine blank_of_col M.hcol leaf_mem (fun y => ?_)
    rintro (⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩)
    · rw [hv, Leaf.v_inj] at h'; simp at h'; exact h31 h'
    · rw [hv', Leaf.v_inj] at h'; simp at h'; exact h32 h'
    · exact leaf_ne_u h'
  have hl4 : Legal (Gr k h) p (L.v c (.x i3)) c0 := legal_x_of_x M.proper hi0 hn3
  have hT' : ColorsIn c p {pc, c0} := M.hT.mono (by
    intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy ⊢
    rcases ha with rfl | rfl <;> rcases he with rfl | rfl <;> tauto)
  refine AliceWinsIn.alice _ _ (hT'.not_blocked (lt_of_le_of_lt Finset.card_le_two (by omega)))
    leaf_mem hl4 ?_
  set p4 := play p (L.v c (.x i3)) c0 with hp4
  have hT4 : ColorsIn c p4 {c0, pc, c0} := hT'.play _ _
  refine AliceWinsIn.bob (hT4.not_blocked (lt_of_le_of_lt Finset.card_le_three (by omega))) ?_
  intro v'' hv'' e'' hl5
  set p5 := play p4 v'' e'' with hp5
  have hT5 : ColorsIn c p5 {e'', c0, pc, c0} := hT4.play _ _
  obtain ⟨l, hl0, hlv⟩ := exists_l (c := c) (v' := v'')
  have hn5 : p5 (u c l) = none := by
    refine play_none_of ?_ hlv
    rw [hp4, play_ne _ (Ne.symm leaf_ne_u)]
    refine blank_of_col M.hcol (by simp) (fun y => ?_)
    rintro (⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩)
    · exact M.hvU l h'.symm
    · rw [hv'] at h'; exact leaf_ne_u h'.symm
    · simp at h'; exact hl0 h'
  obtain ⟨q, hqe, hq0, hqp⟩ := fresh3 (by omega) e'' c0 pc
  have hl6 : Legal (Gr k h) p5 (u c l) q := hT5.legal_fresh (by simp) hn5 (by simp [hqe, hq0, hqp])
  refine AliceWinsIn.alice _ _ (hT5.not_blocked (lt_of_le_of_lt Finset.card_le_four (by omega)))
    (by simp) hl6 ?_
  have lift : ∀ w y, p w = some y → play p5 (u c l) q w = some y := fun w y hw =>
    play_of_some hl6 (play_of_some hl5 (play_of_some hl4 hw))
  refine Inv21.win (C := ⟨c0, pc, q⟩) hn6 ⟨⟨(((M.proper.play hl4).play hl5).play hl6), lift _ _ M.hz,
    ⟨0, lift _ _ M.hu0⟩, ⟨l, play_self _ _ _⟩, Ne.symm M.hpc, Ne.symm hq0, Ne.symm hqp⟩, ?_, ?_, ?_⟩
  · intro L'
    by_cases hL : L' = L
    · subst hL; left
      have hx6 : ∀ i, ∃ y, (y = c0 ∨ y = pc) ∧ play p5 (u c l) q (L'.v c (.x i)) = some y := by
        intro i
        rcases hall i with rfl | rfl | rfl
        · exact ⟨a0, ha, lift _ _ (hv ▸ M.hv)⟩
        · exact ⟨e, he, lift _ _ (hv' ▸ M.hv')⟩
        · exact ⟨c0, Or.inl rfl, play_of_some hl6 (play_of_some hl5 (play_self _ _ _))⟩
      have hx6' : ∀ i, play p5 (u c l) q (L'.v c (.x i)) ≠ none := by
        intro i; obtain ⟨y, -, hy⟩ := hx6 i; rw [hy]; simp
      refine ⟨⟨i1, hx6' i1⟩, Or.inr (Or.inr ⟨hx6', q, Or.inr (Or.inr rfl), fun i hi => ?_⟩)⟩
      obtain ⟨y, hy, hy'⟩ := hx6 i
      rw [hy'] at hi; cases hi
      rcases hy with hy | hy
      · exact hq0 hy
      · exact hqp hy
    · right
      intro q1 q2 a1 a2 _ _ h1 h2 _ _
      rw [(M.other_leaf hL ⟨_, hv⟩ ⟨_, hv'⟩ ⟨_, rfl⟩ h1).2, (M.other_leaf hL ⟨_, hv⟩ ⟨_, hv'⟩ ⟨_, rfl⟩ h2).2]
  · by_cases hb6 : play p5 (u c l) q (b c) = none
    · right
      have hsub : forb (Gr k h) (play p5 (u c l) q) (b c) ⊆ {q, e'', pc, c0} := by
        intro y hy
        have := forb_sub_play (forb_sub_play (forb_sub_play M.hforb _ _) _ _) _ _ hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
        rcases he with rfl | rfl <;> tauto
      exact (Finset.card_le_card hsub).trans Finset.card_le_four
    · left; exact hb6
  · exact Odd.blanks_play (by simp) hn5 (Even.blanks_play hv'' hl5.1
      (Odd.blanks_play leaf_mem hn3 M.hodd))

lemma open_C_excY (hn6 : 6 ≤ n) (M : MidC c c0 pc v v' a0 e p) {L : Leaf k h} {j1 j2 : Fin 7}
    (hv : v = L.v c (.y j1)) (hv' : v' = L.v c (.y j2)) (hne : a0 ≠ e) (ha : a0 = c0 ∨ a0 = pc)
    (he : e = c0 ∨ e = pc) : AliceWinsIn (Gr k h) (Fset k h c) true p := by
  have hn3 : p (L.v c (.x 0)) = none := by
    refine blank_of_col M.hcol leaf_mem (fun y => ?_)
    rintro (⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩)
    · rw [hv, Leaf.v_inj] at h'; cases h'
    · rw [hv', Leaf.v_inj] at h'; cases h'
    · exact leaf_ne_u h'
  have hT' : ColorsIn c p {pc, c0} := M.hT.mono (by
    intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy ⊢
    rcases ha with rfl | rfl <;> rcases he with rfl | rfl <;> tauto)
  obtain ⟨d, hdp, hd0⟩ := fresh2 (by omega) pc c0
  have hl4 : Legal (Gr k h) p (L.v c (.x 0)) d := hT'.legal_fresh leaf_mem hn3 (by simp [hdp, hd0])
  refine AliceWinsIn.alice _ _ (hT'.not_blocked (lt_of_le_of_lt Finset.card_le_two (by omega)))
    leaf_mem hl4 ?_
  set p4 := play p (L.v c (.x 0)) d with hp4
  have hT4 : ColorsIn c p4 {d, pc, c0} := hT'.play _ _
  refine AliceWinsIn.bob (hT4.not_blocked (lt_of_le_of_lt Finset.card_le_three (by omega))) ?_
  intro v'' hv'' e'' hl5
  set p5 := play p4 v'' e'' with hp5
  have hT5 : ColorsIn c p5 {e'', d, pc, c0} := hT4.play _ _
  obtain ⟨l, hl0, hlv⟩ := exists_l (c := c) (v' := v'')
  have hn5 : p5 (u c l) = none := by
    refine play_none_of ?_ hlv
    rw [hp4, play_ne _ (Ne.symm leaf_ne_u)]
    refine blank_of_col M.hcol (by simp) (fun y => ?_)
    rintro (⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩)
    · exact M.hvU l h'.symm
    · rw [hv'] at h'; exact leaf_ne_u h'.symm
    · simp at h'; exact hl0 h'
  obtain ⟨q, hq0, hqp, hl6, hqd⟩ : ∃ q, q ≠ c0 ∧ q ≠ pc ∧ Legal (Gr k h) p5 (u c l) q ∧
      (q = d ∨ e'' = d) := by
    by_cases hW : IsW c v'' ∧ e'' = d
    · obtain ⟨q, hqd, hqp, hq0⟩ := fresh3 (by omega) d pc c0
      refine ⟨q, hq0, hqp, hT5.legal_fresh (by simp) hn5 ?_, Or.inr hW.2⟩
      rw [hW.2]; simp [hqd, hqp, hq0]
    · refine ⟨d, hd0, hdp, ⟨hn5, fun w hw hwd => ?_⟩, Or.inl rfl⟩
      have hwW := adj_u.mp hw
      rcases play_some_cases hwd with ⟨rfl, rfl⟩ | hwd
      · exact hW ⟨hwW, rfl⟩
      rcases play_some_cases hwd with ⟨rfl, -⟩ | hwd
      · exact isW_leaf_core (isCore_x 0) hwW
      rcases M.hcol w (isW_inF hwW) d hwd with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
      · rw [hv] at hwW; exact isW_leaf_core (isCore_y _) hwW
      · rw [hv'] at hwW; exact isW_leaf_core (isCore_y _) hwW
      · exact not_isW_u hwW
  refine AliceWinsIn.alice _ _ (hT5.not_blocked (lt_of_le_of_lt Finset.card_le_four (by omega)))
    (by simp) hl6 ?_
  have lift : ∀ w y, p w = some y → play p5 (u c l) q w = some y := fun w y hw =>
    play_of_some hl6 (play_of_some hl5 (play_of_some hl4 hw))
  refine Inv21.win (C := ⟨c0, pc, q⟩) hn6 ⟨⟨(((M.proper.play hl4).play hl5).play hl6), lift _ _ M.hz,
    ⟨0, lift _ _ M.hu0⟩, ⟨l, play_self _ _ _⟩, Ne.symm M.hpc, Ne.symm hq0, Ne.symm hqp⟩, ?_, ?_, ?_⟩
  · intro L'
    by_cases hL : L' = L
    · subst hL; left
      have hx0 : play p5 (u c l) q (L'.v c (.x 0)) = some d :=
        play_of_some hl6 (play_of_some hl5 (play_self _ _ _))
      refine ⟨⟨0, by rw [hx0]; simp⟩, Or.inr (Or.inl ?_)⟩
      rcases ha with ha | ha
      · exact ⟨j1, c0, lift _ _ (hv ▸ ha ▸ M.hv), Or.inl rfl⟩
      · rcases he with he | he
        · exact ⟨j2, c0, lift _ _ (hv' ▸ he ▸ M.hv'), Or.inl rfl⟩
        · exact absurd (ha.trans he.symm) hne
    · right
      intro q1 q2 a1 a2 _ _ h1 h2 _ _
      rw [(M.other_leaf hL ⟨_, hv⟩ ⟨_, hv'⟩ ⟨_, rfl⟩ h1).2, (M.other_leaf hL ⟨_, hv⟩ ⟨_, hv'⟩ ⟨_, rfl⟩ h2).2]
  · by_cases hb6 : play p5 (u c l) q (b c) = none
    · right
      have hsub := forb_sub_play (forb_sub_play (forb_sub_play M.hforb (L.v c (.x 0)) d) v'' e'')
        (u c l) q
      rcases hqd with rfl | rfl
      · have h4 : forb (Gr k h) (play p5 (u c l) q) (b c) ⊆ {e'', q, pc, c0} := by
          intro y hy; have := hsub hy
          simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases he with rfl | rfl <;> tauto
        exact (Finset.card_le_card h4).trans Finset.card_le_four
      · have h4 : forb (Gr k h) (play p5 (u c l) q) (b c) ⊆ {q, e'', pc, c0} := by
          intro y hy; have := hsub hy
          simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases he with rfl | rfl <;> tauto
        exact (Finset.card_le_card h4).trans Finset.card_le_four
    · left; exact hb6
  · exact Odd.blanks_play (by simp) hn5 (Even.blanks_play hv'' hl5.1
      (Odd.blanks_play leaf_mem hn3 M.hodd))


end CaseC

/-- Case C of the opening: Bob starts outside `U`. -/
lemma open_caseC (hn6 : 6 ≤ n) (H : Start c c0 p) {v : Vx k h} (hv : v ∈ Fset k h c)
    (hvU : ∀ j, v ≠ u c j) {a0 : Fin n} (hl : Legal (Gr k h) p v a0) :
    AliceWinsIn (Gr k h) (Fset k h c) true (play p v a0) := by
  set p1 := play p v a0 with hp1
  have hT1 : ColorsIn c p1 {a0, c0} := H.colorsIn.play _ _
  have hn1 : p1 (u c 0) = none := play_none_of (H.blank _ (by simp)) (fun h' => hvU 0 h'.symm)
  obtain ⟨pc, hpc, hl2, hbadj⟩ : ∃ pc, pc ≠ c0 ∧ Legal (Gr k h) p1 (u c 0) pc ∧
      ((Gr k h).Adj (b c) v → a0 = c0 ∨ a0 = pc) := by
    by_cases hc : a0 ≠ c0 ∧ ¬ IsW c v
    · refine ⟨a0, hc.1, ⟨hn1, fun w hw hwa => ?_⟩, fun _ => Or.inr rfl⟩
      have hwW := adj_u.mp hw
      rcases play_some_cases hwa with ⟨rfl, -⟩ | hwa
      · exact hc.2 hwW
      · rw [H.blank w (isW_inF hwW)] at hwa; cases hwa
    · obtain ⟨pc, hpa, hp0⟩ := fresh2 (by omega) a0 c0
      refine ⟨pc, hp0, hT1.legal_fresh (by simp) hn1 (by simp [hpa, hp0]), fun hadj => ?_⟩
      by_cases ha0 : a0 = c0
      · exact Or.inl ha0
      · exact absurd hadj (not_adj_b_of_isW (by by_contra hW; exact hc ⟨ha0, hW⟩))
  refine AliceWinsIn.alice _ _ (hT1.not_blocked (lt_of_le_of_lt Finset.card_le_two (by omega)))
    (by simp) hl2 ?_
  set p2 := play p1 (u c 0) pc with hp2
  have hT2 : ColorsIn c p2 {pc, a0, c0} := hT1.play _ _
  have hforb2 : forb (Gr k h) p2 (b c) ⊆ {pc, c0} := by
    by_cases hadj : (Gr k h).Adj (b c) v
    · intro y hy
      have := forb_sub_play (forb_sub_play H.forb_b v a0) (u c 0) pc hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
      rcases hbadj hadj with rfl | rfl <;> tauto
    · have := forb_sub_play (forb_sub_play_na H.forb_b hadj a0) (u c 0) pc
      exact this
  refine AliceWinsIn.bob (hT2.not_blocked (lt_of_le_of_lt Finset.card_le_three (by omega))) ?_
  intro v' hv' e hl3
  have hcol0 : ∀ w ∈ Fset k h c, ∀ x, p w = some x → False := by
    intro w hw x hx; rw [H.blank w hw] at hx; cases hx
  have hcol3 := col_play (col_play (col_play hcol0 v a0) (u c 0) pc) v' e
  have M : MidC c c0 pc v v' a0 e (play p2 v' e) := by
    refine ⟨((H.proper.play hl).play hl2).play hl3,
      play_of_some hl3 (play_of_some hl2 (play_of_some hl H.hz)),
      play_of_some hl3 (play_self _ _ _), hpc, hT2.play _ _, ?_, ?_,
      Even.blanks_play hv' hl3.1 (even2 H.par hv hl.1 (by simp) hl2.1), hvU,
      play_of_some hl3 (play_of_some hl2 (play_self _ _ _)), play_self _ _ _⟩
    · exact forb_sub_play hforb2 _ _
    · intro w hw x hx
      rcases hcol3 w hw x hx with h' | h' | h' | h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr h')
      · exact Or.inl h'
      · exact h'.elim
  by_cases hexc : ExcC c c0 pc v v' a0 e
  · obtain ⟨L, q1, q2, hq1, hq2, hadj, rfl, rfl, hne, ha, he⟩ := hexc
    cases q1 with
    | x i1 =>
      cases q2 with
      | x i2 => exact open_C_excX hn6 M rfl rfl hne ha he
      | y j2 => exact absurd (Or.inl trivial) hadj
      | _ => simp at hq2
    | y j1 =>
      cases q2 with
      | x i2 => exact absurd (Or.inr trivial) hadj
      | y j2 => exact open_C_excY hn6 M rfl rfl hne ha he
      | _ => simp at hq2
    | _ => simp at hq1
  · exact open_C_ord hn6 M hexc

/-- **Section 2.3.** From a blank copy with the hub colored `c0`, Alice (with `6 ≤ n ≤ k`
colors) wins the game restricted to the copy, Bob to move. -/
theorem Start.win (hn6 : 6 ≤ n) (hnk : n ≤ k) (H : Start c c0 p) :
    AliceWinsIn (Gr k h) (Fset k h c) false p := by
  refine AliceWinsIn.bob (H.colorsIn.not_blocked (by simp; omega)) ?_
  intro v hv a0 hl
  by_cases hU : ∃ j, v = u c j
  · obtain ⟨j, rfl⟩ := hU
    by_cases ha : a0 = c0
    · subst ha; exact open_caseA hn6 hnk H hl
    · exact open_caseB hn6 H hl ha
  · push Not at hU
    exact open_caseC hn6 H hv hU hl

end ZhuColoringGame
end

-- AliceMain
section
/-!
# Section 5, Alice's half: with `k` colors Alice wins on `G`
-/


namespace ZhuColoringGame

open Vx LPos

variable {k h n : ℕ}

lemma inF_unique {v : Vx k h} {c c' : Fin 3} (h1 : v ∈ Fset k h c) (h2 : v ∈ Fset k h c') :
    c = c' := by
  cases v <;> simp_all [Fset, InF]

lemma not_cliq_of_inF {v : Vx k h} {c : Fin 3} (h1 : v ∈ Fset k h c) : v ∉ Cliq k h := by
  rintro ⟨i, j, rfl⟩; exact not_mem_Fset_cl h1

lemma z_not_cliq : (z : Vx k h) ∉ Cliq k h := by
  rintro ⟨i, j, h'⟩; cases h'

/-- No edges between two regions gives `NoBlankEdge` at every position. -/
lemma noBlankEdge_of {R₁ R₂ : Set (Vx k h)} (hE : ∀ x ∈ R₁, ∀ y ∈ R₂, ¬ (Gr k h).Adj x y)
    (p : Pos (Vx k h) n) : NoBlankEdge (Gr k h) R₁ R₂ p :=
  fun x hx _ y hy _ => hE x hx y hy

lemma noEdge_F {c : Fin 3} {R : Set (Vx k h)} (hR : ∀ y ∈ R, y ∉ Fset k h c ∧ y ≠ z) :
    ∀ x ∈ Fset k h c, ∀ y ∈ R, ¬ (Gr k h).Adj x y := by
  intro x hx y hy hxy
  rcases nbr_of_inF hx hxy with h' | h'
  · exact (hR y hy).1 h'
  · exact (hR y hy).2 h'

/-- A blank clique vertex sees at most `k - 1` colors. -/
lemma forb_cl_card (p : Pos (Vx k h) n) (i : Fin 2) (j : Fin (k - 1)) :
    (forb (Gr k h) p (cl i j)).card ≤ k - 1 := by
  classical
  set S : Finset (Option (Fin n)) :=
    insert (p z) ((Finset.univ.erase j).image (fun j' => p (cl i j'))) with hS
  have hsub : (forb (Gr k h) p (cl i j)).image some ⊆ S := by
    intro o ho
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ho
    obtain ⟨w, hw, hwx⟩ := mem_forb.mp hx
    rcases adj_cl.mp hw with rfl | ⟨j', hj', rfl⟩
    · rw [hS, ← hwx]; exact Finset.mem_insert_self _ _
    · rw [hS, ← hwx]
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j', by simp [hj'], rfl⟩)
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (Option.some_injective _)] at h1
  have h2 : S.card ≤ k - 1 := by
    refine (Finset.card_insert_le _ _).trans ?_
    have := Finset.card_image_le (s := Finset.univ.erase j) (f := fun j' => p (cl i j'))
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at this
    have : 0 < k - 1 := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
    omega
  exact h1.trans h2

lemma cliq_not_blocked (hn : k ≤ n) (p : Pos (Vx k h) n) : ¬ BlockedIn (Gr k h) (Cliq k h) p := by
  rintro ⟨v, ⟨i, j, rfl⟩, hvn, hall⟩
  obtain ⟨x, hx⟩ := exists_legal_of_forb_card hvn
    (lt_of_le_of_lt (forb_cl_card p i j) (by have := j.isLt; omega))
  obtain ⟨w, hw, hwx⟩ := hall x
  exact hx.2 w hw hwx

/-- Alice pairs moves inside the added cliques. -/
theorem cliq_win (hn : k ≤ n) : ∀ p : Pos (Vx k h) n, Even (blanks (Cliq k h) p) →
    AliceWinsIn (Gr k h) (Cliq k h) false p := by
  refine aliceWinsIn_of_inv _ _ (fun p _ => cliq_not_blocked hn p) ?_
  intro p hev v hv a hl
  have hodd := Even.blanks_play (a := a) hv hl.1 hev
  have hne : blanks (Cliq k h) (play p v a) ≠ 0 := fun h' => hodd (h' ▸ ⟨0, rfl⟩)
  obtain ⟨w, hw, hwn⟩ := exists_blank_of_blanks_ne_zero hne
  obtain ⟨a', hl'⟩ := exists_legal_of_not_blocked (cliq_not_blocked hn _) hw hwn
  exact Or.inr ⟨w, hw, a', hl', Odd.blanks_play hw hwn hodd⟩

lemma ncard_union_even {R₁ R₂ : Set (Vx k h)} (hd : Disjoint R₁ R₂) (h1 : Even R₁.ncard)
    (h2 : Even R₂.ncard) : Even (R₁ ∪ R₂).ncard := by
  rw [Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _)]; exact h1.add h2

/-- **Alice wins with `k` colors** (Sections 2 and 5). -/
theorem aliceWins_k (hk : 6 ≤ k) : AliceWins (Gr k h) k := by
  set c0 : Fin k := ⟨0, by omega⟩
  set p0 : Pos (Vx k h) k := play (fun _ => none) z c0 with hp0
  have hp0z : ∀ v, v ≠ z → p0 v = none := fun v hv => by rw [hp0, play_ne _ hv]
  have H : ∀ c, Start c c0 p0 := by
    intro c
    refine ⟨?_, play_self _ _ _, fun v hv => hp0z v (by rintro rfl; exact not_mem_Fset_z hv)⟩
    intro v w x hvw hv hw
    have hv' : v = z := by
      by_contra hne; rw [hp0z v hne] at hv; cases hv
    have hw' : w = z := by
      by_contra hne; rw [hp0z w hne] at hw; cases hw
    exact hvw.ne (hv'.trans hw'.symm)
  have hblank : ∀ R : Set (Vx k h), z ∉ R → blanks R p0 = R.ncard := fun R hR =>
    blanks_of_all_blank (fun v hv => hp0z v (by rintro rfl; exact hR hv))
  have hF : ∀ c, z ∉ Fset k h c := fun c => not_mem_Fset_z
  have hdFF : ∀ c c', c ≠ c' → Disjoint (Fset k h c) (Fset k h c') :=
    fun c c' hcc => Set.disjoint_left.mpr (fun v h1 h2 => hcc (inF_unique h1 h2))
  -- the union of the copies
  set R01 := Fset k h 0 ∪ Fset k h 1
  set R012 := R01 ∪ Fset k h 2
  have hd01 : Disjoint (Fset k h 0) (Fset k h 1) := hdFF 0 1 (by decide)
  have hd012 : Disjoint R01 (Fset k h 2) :=
    Set.disjoint_union_left.mpr ⟨hdFF 0 2 (by decide), hdFF 1 2 (by decide)⟩
  have hdC : Disjoint R012 (Cliq k h) := by
    refine Set.disjoint_left.mpr (fun v hv hC => ?_)
    rcases hv with (hv | hv) | hv <;> exact not_cliq_of_inF hv hC
  have hz01 : z ∉ R01 := by rintro (h' | h') <;> exact not_mem_Fset_z h'
  have hz012 : z ∉ R012 := by rintro (h' | h'); exacts [hz01 h', not_mem_Fset_z h']
  have e01 : Even R01.ncard := ncard_union_even hd01 (even_Fset 0) (even_Fset 1)
  have e012 : Even R012.ncard := ncard_union_even hd012 e01 (even_Fset 2)
  have W01 : AliceWinsIn (Gr k h) R01 false p0 := by
    refine aliceWinsIn_union hd01 p0 (noBlankEdge_of (noEdge_F (fun y hy => ⟨fun h' => ?_, ?_⟩)) _)
      ((H 0).win hk le_rfl) ((H 1).win hk le_rfl) ?_ ?_
    · exact absurd (inF_unique h' hy) (by decide)
    · rintro rfl; exact not_mem_Fset_z hy
    · rw [hblank _ (hF 0)]; exact even_Fset 0
    · rw [hblank _ (hF 1)]; exact even_Fset 1
  have W012 : AliceWinsIn (Gr k h) R012 false p0 := by
    refine aliceWinsIn_union hd012 p0 (noBlankEdge_of ?_ _) W01 ((H 2).win hk le_rfl) ?_ ?_
    · rintro x (hx | hx) y hy
      · exact noEdge_F (fun y hy => ⟨fun h' => absurd (inF_unique h' hy) (by decide),
          by rintro rfl; exact not_mem_Fset_z hy⟩) x hx y hy
      · exact noEdge_F (fun y hy => ⟨fun h' => absurd (inF_unique h' hy) (by decide),
          by rintro rfl; exact not_mem_Fset_z hy⟩) x hx y hy
    · rw [hblank _ hz01]; exact e01
    · rw [hblank _ (hF 2)]; exact even_Fset 2
  have Wall : AliceWinsIn (Gr k h) (R012 ∪ Cliq k h) false p0 := by
    refine aliceWinsIn_union hdC p0 (noBlankEdge_of ?_ _) W012 (cliq_win le_rfl p0 ?_) ?_ ?_
    · intro x hx y hy
      have hx' : ∃ c, x ∈ Fset k h c := by
        rcases hx with (hx | hx) | hx; exacts [⟨0, hx⟩, ⟨1, hx⟩, ⟨2, hx⟩]
      obtain ⟨c, hc⟩ := hx'
      exact noEdge_F (fun y hy => ⟨fun h' => not_cliq_of_inF h' hy,
        by rintro rfl; exact z_not_cliq hy⟩) x hc y hy
    · rw [hblank _ z_not_cliq]; exact even_Cliq
    · rw [hblank _ hz012]; exact e012
    · rw [hblank _ z_not_cliq]; exact even_Cliq
  refine AliceWinsIn.alice z c0 ?_ trivial ⟨rfl, fun w _ h' => by cases h'⟩ ?_
  · rintro ⟨v, -, -, hall⟩
    obtain ⟨w, -, hw⟩ := hall c0
    cases hw
  · refine Wall.mono (Set.subset_univ _) (fun v _ hv => ?_)
    have : v = z := by
      by_contra hne
      apply hv
      cases v with
      | z => exact absurd rfl hne
      | cl i j => exact Or.inr ⟨i, j, rfl⟩
      | u c i => exact Or.inl (by fin_cases c <;> simp [R012, R01])
      | a c i => exact Or.inl (by fin_cases c <;> simp [R012, R01])
      | bb c i => exact Or.inl (by fin_cases c <;> simp [R012, R01])
      | b c => exact Or.inl (by fin_cases c <;> simp [R012, R01])
      | node c t π hπ => exact Or.inl (by fin_cases c <;> simp [R012, R01])
      | lf c t w hw q => exact Or.inl (by fin_cases c <;> simp [R012, R01])
    subst this
    rw [hp0, play_self]; simp


lemma proper_empty : Proper (Gr k h) (fun _ => (none : Option (Fin n))) :=
  fun _ _ _ _ h' => by cases h'

theorem colorable_k (hk : 6 ≤ k) : (Gr k h).Colorable k :=
  (aliceWins_k hk).colorable proper_empty

theorem not_colorable_lt (hk : 1 ≤ k) {n : ℕ} (hn : n < k) : ¬ (Gr k h).Colorable n := by
  intro hc
  have := bigClique_isClique.card_le_of_colorable hc
  rw [bigClique_card hk] at this; omega

theorem chromaticNumber_Gr (hk : 6 ≤ k) : (Gr k h).chromaticNumber = k := by
  refine le_antisymm (colorable_k hk).chromaticNumber_le ?_
  have := (bigClique_isClique (k := k) (h := h)).card_le_chromaticNumber
  rwa [bigClique_card (by omega)] at this

theorem gameChromaticNumber_Gr (hk : 6 ≤ k) : gameChromaticNumber (Gr k h) = k := by
  refine le_antisymm (Nat.sInf_le (aliceWins_k hk)) (le_csInf ⟨k, aliceWins_k hk⟩ ?_)
  intro n hn
  by_contra hlt
  exact not_colorable_lt (by omega) (by omega) ((show AliceWins (Gr k h) n from hn).colorable
    proper_empty)

end ZhuColoringGame
end

-- BobLeaf
section
/-!
# Section 4: the leaf attack

Inside one leaf, with all of its outside neighbours colored, every core vertex admits exactly
the three colors `c0, pp, vv`, and `vv`, `ff` are not used outside next to the satellites.
Bob, to move on the blank leaf, wins the game restricted to the leaf.
-/


namespace ZhuColoringGame

open Vx LPos

variable {k h n : ℕ}

/-- The vertex set of a leaf. -/
abbrev Leaf.set (L : Leaf k h) (c : Fin 3) : Set (Vx k h) := leafSet c L.t L.w L.hw

lemma Leaf.v_mem_set {L : Leaf k h} {c : Fin 3} {q : LPos} : L.v c q ∈ L.set c := ⟨q, rfl⟩

lemma Leaf.mem_set {L : Leaf k h} {c : Fin 3} {v : Vx k h} : v ∈ L.set c ↔ ∃ q, v = L.v c q :=
  Iff.rfl

lemma leaf_nbr_cases {L : Leaf k h} {c : Fin 3} {q : LPos} {w : Vx k h}
    (hw : (Gr k h).Adj (L.v c q) w) :
    (∃ q', w = L.v c q' ∧ LAdj q q') ∨ ∀ q', w ≠ L.v c q' := by
  by_cases h' : ∃ q', w = L.v c q'
  · obtain ⟨q', rfl⟩ := h'
    exact Or.inl ⟨q', rfl, Leaf.adj_v.mp hw⟩
  · push Not at h'; exact Or.inr h'

section
variable (c : Fin 3) (L : Leaf k h) (c0 pp vv ff : Fin n) (p : Pos (Vx k h) n)

/-- The environment of the leaf attack. -/
structure LeafEnv : Prop where
  d0p : c0 ≠ pp
  d0v : c0 ≠ vv
  dpv : pp ≠ vv
  dfv : ff ≠ vv
  core_out : ∀ q, q.IsCore → ∀ w, (Gr k h).Adj (L.v c q) w → (∀ q', w ≠ L.v c q') →
    ∀ x, p w = some x → x ≠ c0 ∧ x ≠ pp ∧ x ≠ vv
  core_blk : ∀ q, q.IsCore → ∀ x, x ≠ c0 → x ≠ pp → x ≠ vv →
    ∃ w, (∀ q', w ≠ L.v c q') ∧ (Gr k h).Adj (L.v c q) w ∧ p w = some x
  sat_out : ∀ s, s.IsSat → ∀ w, (Gr k h).Adj (L.v c s) w → (∀ q', w ≠ L.v c q') →
    p w ≠ some vv ∧ p w ≠ some ff

end

variable {c : Fin 3} {L : Leaf k h} {c0 pp vv ff : Fin n} {p : Pos (Vx k h) n}

lemma LeafEnv.after (E : LeafEnv c L c0 pp vv ff p) {v : Vx k h} (hv : v ∈ L.set c) (a : Fin n) :
    LeafEnv c L c0 pp vv ff (play p v a) := by
  obtain ⟨q0, rfl⟩ := hv
  have out : ∀ w, (∀ q', w ≠ L.v c q') → play p (L.v c q0) a w = p w :=
    fun w hw => play_ne _ (hw q0)
  refine ⟨E.d0p, E.d0v, E.dpv, E.dfv, ?_, ?_, ?_⟩
  · intro q hq w hw hwo x hx; rw [out w hwo] at hx; exact E.core_out q hq w hw hwo x hx
  · intro q hq x h0 hp hv
    obtain ⟨w, hwo, hw, hx⟩ := E.core_blk q hq x h0 hp hv
    exact ⟨w, hwo, hw, by rw [out w hwo]; exact hx⟩
  · intro s hs w hw hwo; rw [out w hwo]; exact E.sat_out s hs w hw hwo

lemma LeafEnv.legal_core (E : LeafEnv c L c0 pp vv ff p) {q : LPos} (hq : q.IsCore) {x : Fin n}
    (hx : x = c0 ∨ x = pp ∨ x = vv) (hn : p (L.v c q) = none)
    (hnb : ∀ q', LAdj q q' → p (L.v c q') ≠ some x) : Legal (Gr k h) p (L.v c q) x := by
  refine ⟨hn, fun w hw hwx => ?_⟩
  rcases leaf_nbr_cases hw with ⟨q', rfl, hqq⟩ | hwo
  · exact hnb q' hqq hwx
  · obtain ⟨h0, hp, hv⟩ := E.core_out q hq w hw hwo x hwx
    rcases hx with rfl | rfl | rfl
    · exact h0 rfl
    · exact hp rfl
    · exact hv rfl

lemma LeafEnv.legal_sat (E : LeafEnv c L c0 pp vv ff p) {s : LPos} (hs : s.IsSat) {x : Fin n}
    (hx : x = vv ∨ x = ff) (hn : p (L.v c s) = none)
    (hnb : ∀ q', LAdj s q' → p (L.v c q') ≠ some x) : Legal (Gr k h) p (L.v c s) x := by
  refine ⟨hn, fun w hw hwx => ?_⟩
  rcases leaf_nbr_cases hw with ⟨q', rfl, hqq⟩ | hwo
  · exact hnb q' hqq hwx
  · obtain ⟨hv, hf⟩ := E.sat_out s hs w hw hwo
    rcases hx with rfl | rfl
    · exact hv hwx
    · exact hf hwx

lemma LeafEnv.core_color (E : LeafEnv c L c0 pp vv ff p) {q : LPos} (hq : q.IsCore) {x : Fin n}
    (hl : Legal (Gr k h) p (L.v c q) x) : x = c0 ∨ x = pp ∨ x = vv := by
  by_contra hne
  push Not at hne
  obtain ⟨w, -, hw, hwx⟩ := E.core_blk q hq x hne.1 hne.2.1 hne.2.2
  exact hl.2 w hw hwx

/-- A blank core vertex seeing `c0`, `pp`, `vv` inside the leaf is blocked. -/
lemma LeafEnv.blocked (E : LeafEnv c L c0 pp vv ff p) {q : LPos} (hq : q.IsCore)
    (hn : p (L.v c q) = none) (h0 : ∃ q', LAdj q q' ∧ p (L.v c q') = some c0)
    (hp : ∃ q', LAdj q q' ∧ p (L.v c q') = some pp) (hv : ∃ q', LAdj q q' ∧ p (L.v c q') = some vv) :
    BlockedIn (Gr k h) (L.set c) p := by
  refine ⟨L.v c q, Leaf.v_mem_set, hn, fun x => ?_⟩
  by_cases hx : x = c0 ∨ x = pp ∨ x = vv
  · rcases hx with rfl | rfl | rfl
    · obtain ⟨q', hqq, h'⟩ := h0; exact ⟨_, Leaf.adj_v.mpr hqq, h'⟩
    · obtain ⟨q', hqq, h'⟩ := hp; exact ⟨_, Leaf.adj_v.mpr hqq, h'⟩
    · obtain ⟨q', hqq, h'⟩ := hv; exact ⟨_, Leaf.adj_v.mpr hqq, h'⟩
  · push Not at hx
    obtain ⟨w, -, hw, hwx⟩ := E.core_blk q hq x hx.1 hx.2.1 hx.2.2
    exact ⟨w, hw, hwx⟩


/-! ### The delay potential -/

/-- The two vertices of `Y` seen by satellite `sp s`. -/
def ya (s : Fin 3) : Fin 7 := ⟨2 * s.val, by omega⟩
def yb (s : Fin 3) : Fin 7 := ⟨2 * s.val + 1, by omega⟩

lemma ladj_y_sp : ∀ (j : Fin 7) (s : Fin 3), LAdj (y j) (sp s) ↔ j = ya s ∨ j = yb s := by
  decide

lemma ladj_sp_y : ∀ (s : Fin 3) (j : Fin 7), LAdj (sp s) (y j) ↔ j = ya s ∨ j = yb s := by
  decide

lemma ya_ne_yb : ∀ s s' : Fin 3, ya s ≠ yb s' := by decide
lemma ya_inj : ∀ s s' : Fin 3, ya s = ya s' → s = s' := by decide
lemma yb_inj : ∀ s s' : Fin 3, yb s = yb s' → s = s' := by decide

section
variable (c : Fin 3) (L : Leaf k h) (vv : Fin n) (p : Pos (Vx k h) n)

/-- Vertices whose coloring counts as a delay. -/
def Del : LPos → Prop
  | sp _ => True
  | y j => ∀ s : Fin 3, LAdj (y j) (sp s) → p (L.v c (sp s)) ≠ some vv
  | _ => False

open Classical in
/-- The delay potential. -/
noncomputable def Phi : ℕ :=
  (Finset.univ.filter (fun q : LPos => p (L.v c q) = none ∧ Del c L vv p q)).card

end

lemma del_play_iff {q0 : LPos} {x : Fin n}
    (hq0 : ∀ s, q0 = sp s → x ≠ vv ∧ p (L.v c (sp s)) ≠ some vv) (q : LPos) :
    Del c L vv (play p (L.v c q0) x) q ↔ Del c L vv p q := by
  cases q with
  | y j =>
    simp only [Del]
    refine forall_congr' (fun s => imp_congr_right (fun _ => ?_))
    by_cases hs : q0 = sp s
    · subst hs
      rw [play_self]
      obtain ⟨h1, h2⟩ := hq0 s rfl
      simp only [ne_eq, Option.some.injEq]
      exact ⟨fun _ => h2, fun _ => h1⟩
    · rw [play_ne _ (by rw [Ne, Leaf.v_inj]; exact Ne.symm hs)]
  | _ => simp [Del]

lemma phi_play1 {q0 : LPos} (hn : p (L.v c q0) = none) (hD : Del c L vv p q0) {x : Fin n}
    (hq0 : ∀ s, q0 = sp s → x ≠ vv ∧ p (L.v c (sp s)) ≠ some vv) :
    Phi c L vv (play p (L.v c q0) x) + 1 = Phi c L vv p := by
  classical
  unfold Phi
  have : (Finset.univ.filter (fun q : LPos =>
      play p (L.v c q0) x (L.v c q) = none ∧ Del c L vv (play p (L.v c q0) x) q)) =
      (Finset.univ.filter (fun q : LPos => p (L.v c q) = none ∧ Del c L vv p q)).erase q0 := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, del_play_iff hq0]
    by_cases hq : q = q0
    · subst hq; simp
    · rw [play_ne _ (by rw [Ne, Leaf.v_inj]; exact hq)]; tauto
  convert Finset.card_erase_add_one (s := Finset.univ.filter
    (fun q : LPos => p (L.v c q) = none ∧ Del c L vv p q)) (a := q0) (by simp [hn, hD])

lemma phi_play3 {s : Fin 3} (hn : p (L.v c (sp s)) = none) (ha : p (L.v c (y (ya s))) = none)
    (hb : p (L.v c (y (yb s))) = none) :
    Phi c L vv (play p (L.v c (sp s)) vv) + 3 = Phi c L vv p := by
  classical
  unfold Phi
  set S := Finset.univ.filter (fun q : LPos => p (L.v c q) = none ∧ Del c L vv p q) with hS
  have hDa : ∀ j, (j = ya s ∨ j = yb s) → Del c L vv p (y j) := by
    intro j hj s' hs'
    have : s' = s := by
      rcases (ladj_y_sp j s').mp hs' with h1 | h1 <;> rcases hj with h2 | h2 <;> rw [h1] at h2
      · exact ya_inj _ _ h2
      · exact absurd h2 (ya_ne_yb _ _)
      · exact absurd h2.symm (ya_ne_yb _ _)
      · exact yb_inj _ _ h2
    subst this; rw [hn]; simp
  have m1 : sp s ∈ S := by rw [hS, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hn, trivial⟩
  have m2 : y (ya s) ∈ S.erase (sp s) := by simp [hS, ha, hDa _ (Or.inl rfl)]
  have m3 : y (yb s) ∈ (S.erase (sp s)).erase (y (ya s)) := by
    have : yb s ≠ ya s := fun h => ya_ne_yb s s h.symm
    simp [hS, hb, hDa _ (Or.inr rfl), this]
  have : (Finset.univ.filter (fun q : LPos =>
      play p (L.v c (sp s)) vv (L.v c q) = none ∧ Del c L vv (play p (L.v c (sp s)) vv) q)) =
      ((S.erase (sp s)).erase (y (ya s))).erase (y (yb s)) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, hS]
    by_cases hq : q = sp s
    · subst hq; simp
    rw [play_ne _ (by rw [Ne, Leaf.v_inj]; exact hq)]
    cases q with
    | y j =>
      simp only [Del]
      by_cases hj : j = ya s ∨ j = yb s
      · have hfalse : ¬ ∀ s' : Fin 3, LAdj (y j) (sp s') →
            play p (L.v c (sp s)) vv (L.v c (sp s')) ≠ some vv := by
          intro hall; exact hall s ((ladj_y_sp j s).mpr hj) (play_self _ _ _)
        rcases hj with rfl | rfl <;> simp [hfalse, ya_ne_yb]
      · have hiff : (∀ s' : Fin 3, LAdj (y j) (sp s') →
            play p (L.v c (sp s)) vv (L.v c (sp s')) ≠ some vv) ↔
            (∀ s' : Fin 3, LAdj (y j) (sp s') → p (L.v c (sp s')) ≠ some vv) := by
          refine forall_congr' (fun s' => imp_congr_right (fun hs' => ?_))
          have : s' ≠ s := by rintro rfl; exact hj ((ladj_y_sp j s').mp hs')
          rw [play_ne _ (by rw [Ne, Leaf.v_inj]; simp [this])]
        push Not at hj
        rw [hiff]
        simp [hj.1, hj.2]
    | sp s' => simp [Del, hq]
    | x i => simp [Del]
    | sx => simp [Del]
  rw [this, Finset.card_erase_of_mem m3, Finset.card_erase_of_mem m2, Finset.card_erase_of_mem m1]
  have : 1 ≤ S.card := Finset.card_pos.mpr ⟨_, m1⟩
  have : 2 ≤ S.card := by
    have := Finset.card_erase_of_mem m1
    have := Finset.card_pos.mpr ⟨_, m2⟩
    omega
  have : 3 ≤ S.card := by
    have := Finset.card_erase_of_mem m1
    have := Finset.card_erase_of_mem m2
    have := Finset.card_pos.mpr ⟨_, m3⟩
    omega
  omega


/-! ### The delay phase -/

section
variable (c : Fin 3) (L : Leaf k h) (c0 pp vv ff : Fin n) (p : Pos (Vx k h) n)

/-- Positions of the delay phase: a reserved pair `r` whose satellite has `vv`. -/
structure Delay (r : Fin 3) : Prop where
  env : LeafEnv c L c0 pp vv ff p
  hsx : p (L.v c sx) = some vv
  hX : ∀ i, p (L.v c (x i)) = none
  hY : ∀ j, p (L.v c (y j)) = none ∨ p (L.v c (y j)) = some vv
  hr : p (L.v c (sp r)) = some vv
  hra : p (L.v c (y (ya r))) = none
  hrb : p (L.v c (y (yb r))) = none

end

lemma even_of_succ {a b : ℕ} (h : a + 1 = b) (hb : ¬ Even b) : Even a := by
  subst h; rcases Nat.even_or_odd a with h' | h'
  · exact h'
  · exact absurd (h'.add_one) hb

lemma odd_of_succ {a b : ℕ} (h : a + 1 = b) (hb : Even b) : ¬ Even a := by
  subst h; intro h'; exact Nat.not_even_one ((Nat.even_add.mp hb).mp h')

lemma odd_of_add3 {a b : ℕ} (h : a + 3 = b) (hb : Even b) : ¬ Even a := by
  subst h; intro h'
  have : Even 3 := (Nat.even_add.mp hb).mp h'
  exact absurd this (by decide)

lemma v_ne {L : Leaf k h} {c : Fin 3} {q q' : LPos} (hq : q ≠ q') : L.v c q ≠ L.v c q' := by
  rw [Ne, Leaf.v_inj]; exact hq

lemma Delay.after {r : Fin 3} (D : Delay c L c0 pp vv ff p r) {q0 : LPos} {x : Fin n}
    (hX : ∀ i, q0 ≠ LPos.x i) (hsx : q0 ≠ sx) (hY : ∀ j, q0 = y j → x = vv)
    (hr : q0 ≠ sp r) (hra : q0 ≠ y (ya r)) (hrb : q0 ≠ y (yb r)) :
    Delay c L c0 pp vv ff (play p (L.v c q0) x) r := by
  refine ⟨D.env.after Leaf.v_mem_set x, ?_, fun i => ?_, fun j => ?_, ?_, ?_, ?_⟩
  · rw [play_ne _ (v_ne (Ne.symm hsx))]; exact D.hsx
  · rw [play_ne _ (v_ne (Ne.symm (hX i)))]; exact D.hX i
  · by_cases hj : q0 = y j
    · subst hj; rw [play_self, hY j rfl]; exact Or.inr rfl
    · rw [play_ne _ (v_ne (Ne.symm hj))]; exact D.hY j
  · rw [play_ne _ (v_ne (Ne.symm hr))]; exact D.hr
  · rw [play_ne _ (v_ne (Ne.symm hra))]; exact D.hra
  · rw [play_ne _ (v_ne (Ne.symm hrb))]; exact D.hrb

/-- Bob can always answer with a delay when the potential is odd. -/
lemma Delay.bob {r : Fin 3} (D : Delay c L c0 pp vv ff p r) (hodd : ¬ Even (Phi c L vv p)) :
    ∃ q0 x, Legal (Gr k h) p (L.v c q0) x ∧ Delay c L c0 pp vv ff (play p (L.v c q0) x) r ∧
      Even (Phi c L vv (play p (L.v c q0) x)) := by
  classical
  have hpos : Phi c L vv p ≠ 0 := fun h' => hodd (h' ▸ ⟨0, rfl⟩)
  unfold Phi at hpos
  obtain ⟨q0, hq0⟩ := Finset.card_ne_zero.mp hpos
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq0
  obtain ⟨hn, hD⟩ := hq0
  cases q0 with
  | x i => exact absurd hD id
  | sx => exact absurd hD id
  | sp s =>
    have hsr : s ≠ r := by rintro rfl; rw [D.hr] at hn; cases hn
    refine ⟨sp s, ff, D.env.legal_sat (isSat_sp s) (Or.inr rfl) hn ?_, ?_, ?_⟩
    · intro q' hq' h'
      obtain ⟨j, rfl, -⟩ := ladj_sp.mp hq'
      rcases D.hY j with h2 | h2 <;> rw [h2] at h'
      · cases h'
      · exact D.env.dfv (Option.some_inj.mp h').symm
    · exact D.after (by simp) (by simp) (by simp) (by simp [hsr]) (by simp) (by simp)
    · refine even_of_succ (phi_play1 hn hD ?_) hodd
      intro s' hs'; cases hs'; exact ⟨D.env.dfv, by rw [hn]; simp⟩
  | y j =>
    have hjr : ∀ t, (t = ya r ∨ t = yb r) → j ≠ t := by
      rintro t ht rfl
      exact hD r ((ladj_y_sp _ r).mpr ht) D.hr
    refine ⟨y j, vv, D.env.legal_core (isCore_y j) (Or.inr (Or.inr rfl)) hn ?_, ?_, ?_⟩
    · intro q' hq' h'
      rcases ladj_y.mp hq' with ⟨i, rfl⟩ | ⟨s, rfl, hs⟩
      · rw [D.hX i] at h'; cases h'
      · exact hD s hq' h'
    · refine D.after (by simp) (by simp) (by intro j' hj'; rfl) (by simp) ?_ ?_
      · simp only [ne_eq, LPos.y.injEq]; exact hjr _ (Or.inl rfl)
      · simp only [ne_eq, LPos.y.injEq]; exact hjr _ (Or.inr rfl)
    · refine even_of_succ (phi_play1 hn hD ?_) hodd
      intro s' hs'; cases hs'


lemma fin3_succ_ne (i : Fin 3) : i + 1 ≠ i := by fin_cases i <;> decide

lemma other_color (E : LeafEnv c L c0 pp vv ff p) {x : Fin n} (hx : x = c0 ∨ x = pp) :
    ∃ e', ((x = c0 ∧ e' = pp) ∨ (x = pp ∧ e' = c0)) ∧ e' ≠ vv ∧ (e' = c0 ∨ e' = pp ∨ e' = vv) := by
  rcases hx with rfl | rfl
  · exact ⟨pp, Or.inl ⟨rfl, rfl⟩, E.dpv, Or.inr (Or.inl rfl)⟩
  · exact ⟨c0, Or.inr ⟨rfl, rfl⟩, E.d0v, Or.inl rfl⟩

/-- Two core vertices `q1, q2` adjacent to the core vertex `q` and carrying `c0, pp` in some
order, plus a `vv` neighbour, block `q`. -/
lemma LeafEnv.blocked2 (E : LeafEnv c L c0 pp vv ff p) {q q1 q2 q3 : LPos} (hq : q.IsCore)
    (hn : p (L.v c q) = none) (h1 : LAdj q q1) (h2 : LAdj q q2) (h3 : LAdj q q3) {x e' : Fin n}
    (he : (x = c0 ∧ e' = pp) ∨ (x = pp ∧ e' = c0)) (hx1 : p (L.v c q1) = some x)
    (hx2 : p (L.v c q2) = some e') (hx3 : p (L.v c q3) = some vv) :
    BlockedIn (Gr k h) (L.set c) p := by
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact E.blocked hq hn ⟨q1, h1, hx1⟩ ⟨q2, h2, hx2⟩ ⟨q3, h3, hx3⟩
  · exact E.blocked hq hn ⟨q2, h2, hx2⟩ ⟨q1, h1, hx1⟩ ⟨q3, h3, hx3⟩

/-- The delay phase is won by Bob. -/
theorem delay_win : ∀ p : Pos (Vx k h) n,
    (∃ r, Delay c L c0 pp vv ff p r ∧ Even (Phi c L vv p)) →
    BobWinsIn (Gr k h) (L.set c) true p := by
  refine bobWinsIn_of_inv _ _ ?_ ?_
  · rintro p ⟨r, D, -⟩ hc
    exact hc _ (Leaf.v_mem_set (q := LPos.x 0)) (D.hX 0)
  rintro p ⟨r, D, hev⟩ v hv col hl
  obtain ⟨q, rfl⟩ := hv
  right
  cases q with
  | sx => exact absurd (hl.1.symm.trans D.hsx) (by simp)
  | x i =>
    have hx := D.env.core_color (isCore_x i) hl
    have hx' : col = c0 ∨ col = pp := by
      rcases hx with h' | h' | h'
      · exact Or.inl h'
      · exact Or.inr h'
      · subst h'; exact absurd D.hsx (hl.2 _ (Leaf.adj_v.mpr (ladj_x_sx i)))
    obtain ⟨e', he', hev', he3⟩ := other_color D.env hx'
    have E1 := D.env.after (Leaf.v_mem_set (q := LPos.x i)) col
    have hn1 : play p (L.v c (LPos.x i)) col (L.v c (LPos.x (i + 1))) = none := by
      rw [play_ne _ (v_ne (by simp))]; exact D.hX _
    have hl2 : Legal (Gr k h) (play p (L.v c (LPos.x i)) col) (L.v c (LPos.x (i + 1))) e' := by
      refine E1.legal_core (isCore_x _) he3 hn1 (fun q' hq' h' => ?_)
      rcases ladj_x.mp hq' with ⟨j, rfl⟩ | rfl
      · rw [play_ne _ (v_ne (by simp))] at h'
        rcases D.hY j with h2 | h2 <;> rw [h2] at h'
        · cases h'
        · exact hev' (Option.some_inj.mp h').symm
      · rw [play_ne _ (v_ne (by simp)), D.hsx] at h'
        exact hev' (Option.some_inj.mp h').symm
    refine ⟨_, Leaf.v_mem_set, e', hl2, Or.inl ?_⟩
    refine (E1.after Leaf.v_mem_set e').blocked2 (q := y (ya r)) (isCore_y _) ?_
      (ladj_y_x i _) (ladj_y_x (i + 1) _) ((ladj_y_sp _ r).mpr (Or.inl rfl)) he' ?_ (play_self _ _ _) ?_
    · rw [play_ne _ (v_ne (by simp)), play_ne _ (v_ne (by simp))]; exact D.hra
    · rw [play_ne _ (v_ne (by simp)), play_self]
    · rw [play_ne _ (v_ne (by simp)), play_ne _ (v_ne (by simp))]; exact D.hr
  | y j =>
    have hx := D.env.core_color (isCore_y j) hl
    rcases hx with hx | hx | hx
    rotate_left 2
    · -- a delay with `vv`
      subst col
      have hjr : (j = ya r ∨ j = yb r) → False := fun ht =>
        hl.2 _ (Leaf.adj_v.mpr ((ladj_y_sp j r).mpr ht)) D.hr
      have hD : Del c L vv p (y j) := fun s hs => hl.2 _ (Leaf.adj_v.mpr hs)
      have D1 : Delay c L c0 pp vv ff (play p (L.v c (y j)) vv) r :=
        D.after (by simp) (by simp) (by intro j' h'; rfl) (by simp)
          (by simp only [ne_eq, LPos.y.injEq]; exact fun h' => hjr (Or.inl h'))
          (by simp only [ne_eq, LPos.y.injEq]; exact fun h' => hjr (Or.inr h'))
      have hodd := odd_of_succ (phi_play1 (x := vv) hl.1 hD (by intro s hs; cases hs)) hev
      obtain ⟨q0, col', hl', D2, hev2⟩ := D1.bob hodd
      exact ⟨_, Leaf.v_mem_set, col', hl', Or.inr ⟨r, D2, hev2⟩⟩
    all_goals
      obtain ⟨e', he', hev', he3⟩ := other_color D.env (by first | exact Or.inl hx | exact Or.inr hx)
      have E1 := D.env.after (Leaf.v_mem_set (q := y j)) col
      obtain ⟨t, ht, htj⟩ : ∃ t, (t = ya r ∨ t = yb r) ∧ t ≠ j := by
        by_cases h' : j = ya r
        · exact ⟨yb r, Or.inr rfl, by rw [h']; exact fun h2 => ya_ne_yb r r h2.symm⟩
        · exact ⟨ya r, Or.inl rfl, Ne.symm h'⟩
      have hn1 : play p (L.v c (y j)) col (L.v c (y t)) = none := by
        rw [play_ne _ (v_ne (by simp [htj]))]
        rcases ht with rfl | rfl
        · exact D.hra
        · exact D.hrb
      have hl2 : Legal (Gr k h) (play p (L.v c (y j)) col) (L.v c (y t)) e' := by
        refine E1.legal_core (isCore_y _) he3 hn1 (fun q' hq' h' => ?_)
        rcases ladj_y.mp hq' with ⟨i, rfl⟩ | ⟨s, rfl, hs⟩
        · rw [play_ne _ (v_ne (by simp)), D.hX i] at h'; cases h'
        · have : s = r := by
            have h3 := (ladj_y_sp t s).mp hq'
            rcases ht with rfl | rfl <;> rcases h3 with h3 | h3
            · exact (ya_inj _ _ h3).symm
            · exact absurd h3 (ya_ne_yb _ _)
            · exact absurd h3.symm (ya_ne_yb _ _)
            · exact (yb_inj _ _ h3).symm
          subst this
          rw [play_ne _ (v_ne (by simp)), D.hr] at h'
          exact hev' (Option.some_inj.mp h').symm
      refine ⟨_, Leaf.v_mem_set, e', hl2, Or.inl ?_⟩
      refine (E1.after Leaf.v_mem_set e').blocked2 (q := LPos.x 0) (isCore_x _) ?_
        (ladj_x_y 0 j) (ladj_x_y 0 t) (ladj_x_sx 0) he' ?_ (play_self _ _ _) ?_
      · rw [play_ne _ (v_ne (by simp)), play_ne _ (v_ne (by simp))]; exact D.hX 0
      · rw [play_ne _ (v_ne (by simp [Ne.symm htj])), play_self]
      · rw [play_ne _ (v_ne (by simp)), play_ne _ (v_ne (by simp))]; exact D.hsx
  | sp s =>
    have hsr : s ≠ r := by rintro rfl; exact absurd (hl.1.symm.trans D.hr) (by simp)
    have D1 : Delay c L c0 pp vv ff (play p (L.v c (sp s)) col) r :=
      D.after (by simp) (by simp) (by simp) (by simp [hsr]) (by simp) (by simp)
    have hodd : ¬ Even (Phi c L vv (play p (L.v c (sp s)) col)) := by
      by_cases hxv : col = vv
      · subst hxv
        have hya : p (L.v c (y (ya s))) = none := by
          rcases D.hY (ya s) with h' | h'
          · exact h'
          · exact absurd h' (hl.2 _ (Leaf.adj_v.mpr ((ladj_sp_y s _).mpr (Or.inl rfl))))
        have hyb : p (L.v c (y (yb s))) = none := by
          rcases D.hY (yb s) with h' | h'
          · exact h'
          · exact absurd h' (hl.2 _ (Leaf.adj_v.mpr ((ladj_sp_y s _).mpr (Or.inr rfl))))
        exact odd_of_add3 (phi_play3 hl.1 hya hyb) hev
      · refine odd_of_succ (phi_play1 hl.1 trivial ?_) hev
        intro s' hs'; cases hs'; exact ⟨hxv, by rw [hl.1]; simp⟩
    obtain ⟨q0, col', hl', D2, hev2⟩ := D1.bob hodd
    exact ⟨_, Leaf.v_mem_set, col', hl', Or.inr ⟨r, D2, hev2⟩⟩


/-! ### The opening of the leaf attack -/

lemma pick_pair : ∀ q : LPos, ∃ s : Fin 3, q ≠ sp s ∧ q ≠ y (ya s) ∧ q ≠ y (yb s) := by decide

/-- Two colors `c0, pp` in `X` and all pairs untouched: Bob wins with Alice to move. -/
lemma xdouble_win (E : LeafEnv c L c0 pp vv ff p) {i1 i2 : Fin 3}
    (hx1 : p (L.v c (LPos.x i1)) = some c0) (hx2 : p (L.v c (LPos.x i2)) = some pp)
    (hU : ∀ s, p (L.v c (sp s)) = none ∧ p (L.v c (y (ya s))) = none ∧
      p (L.v c (y (yb s))) = none) :
    BobWinsIn (Gr k h) (L.set c) true p := by
  refine BobWinsIn.alice (fun hc => hc _ (Leaf.v_mem_set (q := sp 0)) (hU 0).1) ?_
  rintro v ⟨q, rfl⟩ col hl
  obtain ⟨s, h1, h2, h3⟩ := pick_pair q
  obtain ⟨hs, ha, hb⟩ := hU s
  have E1 := E.after (Leaf.v_mem_set (q := q)) col
  have hl2 : Legal (Gr k h) (play p (L.v c q) col) (L.v c (sp s)) vv := by
    refine E1.legal_sat (isSat_sp s) (Or.inl rfl) (by rw [play_ne _ (v_ne (Ne.symm h1))]; exact hs)
      (fun q' hq' h' => ?_)
    obtain ⟨j, rfl, hj⟩ := ladj_sp.mp hq'
    have hj' : j = ya s ∨ j = yb s := (ladj_sp_y s j).mp hq'
    rcases hj' with rfl | rfl
    · rw [play_ne _ (v_ne (Ne.symm h2)), ha] at h'; cases h'
    · rw [play_ne _ (v_ne (Ne.symm h3)), hb] at h'; cases h'
  refine BobWinsIn.bob _ vv Leaf.v_mem_set hl2 (BobWinsIn.blocked ?_)
  refine (E1.after Leaf.v_mem_set vv).blocked (q := y (ya s)) (isCore_y _) ?_
    ⟨LPos.x i1, ladj_y_x _ _, play_of_some hl2 (play_of_some hl hx1)⟩
    ⟨LPos.x i2, ladj_y_x _ _, play_of_some hl2 (play_of_some hl hx2)⟩
    ⟨sp s, (ladj_y_sp _ s).mpr (Or.inl rfl), play_self _ _ _⟩
  rw [play_ne _ (v_ne (by simp)), play_ne _ (v_ne (Ne.symm h2))]; exact ha

lemma phi_st1 (hblank : ∀ q, q ≠ sx → p (L.v c q) = none) (hsx : p (L.v c sx) = some vv) :
    Phi c L vv p = 10 := by
  classical
  unfold Phi
  have key : ∀ q : LPos, (p (L.v c q) = none ∧ Del c L vv p q) ↔
      (q.IsSat ∧ q ≠ sx) ∨ (∃ j, q = y j) := by
    intro q
    cases q with
    | x i => simp [Del]
    | sx => simp [hsx, Del]
    | sp s => simp [Del, hblank (sp s) (by simp)]
    | y j =>
      simp only [Del, hblank (y j) (by simp), true_and]
      refine ⟨fun _ => Or.inr ⟨j, rfl⟩, fun _ s _ => ?_⟩
      rw [hblank (sp s) (by simp)]; simp
  rw [Finset.filter_congr (fun q _ => key q)]
  decide

/-- After Bob's first move `vv` on the satellite of `X`, Bob wins. -/
lemma st1_win (E : LeafEnv c L c0 pp vv ff p) (hsx : p (L.v c sx) = some vv)
    (hblank : ∀ q, q ≠ sx → p (L.v c q) = none) :
    BobWinsIn (Gr k h) (L.set c) true p := by
  refine BobWinsIn.alice (fun hc => hc _ (Leaf.v_mem_set (q := sp 0)) (hblank _ (by simp))) ?_
  rintro v ⟨q, rfl⟩ col hl
  have E1 := E.after (Leaf.v_mem_set (q := q)) col
  -- the delay case, shared by moves on `Y` with `vv` and on the satellites `sp`
  have delay : (∀ i, q ≠ LPos.x i) → q ≠ sx → (∀ j, q = y j → col = vv) →
      (∀ s, q = sp s → col = vv → p (L.v c (y (ya s))) = none ∧ p (L.v c (y (yb s))) = none) →
      BobWinsIn (Gr k h) (L.set c) false (play p (L.v c q) col) := by
    intro hqx hqsx hqy hqsp
    obtain ⟨r, h1, h2, h3⟩ := pick_pair q
    have hn1 : play p (L.v c q) col (L.v c (sp r)) = none := by
      rw [play_ne _ (v_ne (Ne.symm h1))]; exact hblank _ (by simp)
    have hna : play p (L.v c q) col (L.v c (y (ya r))) = none := by
      rw [play_ne _ (v_ne (Ne.symm h2))]; exact hblank _ (by simp)
    have hnb : play p (L.v c q) col (L.v c (y (yb r))) = none := by
      rw [play_ne _ (v_ne (Ne.symm h3))]; exact hblank _ (by simp)
    have hl2 : Legal (Gr k h) (play p (L.v c q) col) (L.v c (sp r)) vv := by
      refine E1.legal_sat (isSat_sp r) (Or.inl rfl) hn1 (fun q' hq' h' => ?_)
      obtain ⟨j, rfl, -⟩ := ladj_sp.mp hq'
      rcases (ladj_sp_y r j).mp hq' with rfl | rfl
      · rw [hna] at h'; cases h'
      · rw [hnb] at h'; cases h'
    refine BobWinsIn.bob _ vv Leaf.v_mem_set hl2 (delay_win (c0 := c0) (pp := pp) (vv := vv) (ff := ff) _ ⟨r, ?_, ?_⟩)
    · refine ⟨E1.after Leaf.v_mem_set vv, ?_, fun i => ?_, fun j => ?_, play_self _ _ _, ?_, ?_⟩
      · rw [play_ne _ (v_ne (by simp)), play_ne _ (v_ne (Ne.symm hqsx))]; exact hsx
      · rw [play_ne _ (v_ne (by simp)), play_ne _ (v_ne (Ne.symm (hqx i)))]
        exact hblank _ (by simp)
      · rw [play_ne _ (v_ne (by simp))]
        by_cases hj : q = y j
        · subst hj; rw [play_self, hqy j rfl]; exact Or.inr rfl
        · rw [play_ne _ (v_ne (Ne.symm hj))]; exact Or.inl (hblank _ (by simp))
      · rw [play_ne _ (v_ne (by simp))]; exact hna
      · rw [play_ne _ (v_ne (by simp))]; exact hnb
    · have h10 := phi_st1 hblank hsx
      have h2' := phi_play3 (vv := vv) hn1 hna hnb
      have h1' : Phi c L vv (play p (L.v c q) col) + 1 = Phi c L vv p ∨
          Phi c L vv (play p (L.v c q) col) + 3 = Phi c L vv p := by
        cases q with
        | x i => exact absurd rfl (hqx i)
        | sx => exact absurd rfl hqsx
        | y j =>
          left
          refine phi_play1 hl.1 (fun s _ => by rw [hblank _ (by simp)]; simp) ?_
          intro s hs; cases hs
        | sp s =>
          by_cases hcv : col = vv
          · subst hcv; right
            obtain ⟨ha, hb⟩ := hqsp s rfl rfl
            exact phi_play3 hl.1 ha hb
          · left
            refine phi_play1 hl.1 trivial ?_
            intro s' hs'; cases hs'; exact ⟨hcv, by rw [hl.1]; simp⟩
      rw [Nat.even_iff]; omega
  cases q with
  | sx => exact absurd (hl.1.symm.trans hsx) (by simp)
  | sp s =>
    refine delay (by simp) (by simp) (by simp) ?_
    intro s' hs' hcv; cases hs'
    exact ⟨hblank _ (by simp), hblank _ (by simp)⟩
  | x i =>
    have hx := E.core_color (isCore_x i) hl
    have hx' : col = c0 ∨ col = pp := by
      rcases hx with h' | h' | h'
      · exact Or.inl h'
      · exact Or.inr h'
      · subst h'; exact absurd hsx (hl.2 _ (Leaf.adj_v.mpr (ladj_x_sx i)))
    obtain ⟨e', he', hev', he3⟩ := other_color E hx'
    have hl2 : Legal (Gr k h) (play p (L.v c (LPos.x i)) col) (L.v c (LPos.x (i + 1))) e' := by
      refine E1.legal_core (isCore_x _) he3
        (by rw [play_ne _ (v_ne (by simp))]; exact hblank _ (by simp))
        (fun q' hq' h' => ?_)
      rcases ladj_x.mp hq' with ⟨j, rfl⟩ | rfl
      · rw [play_ne _ (v_ne (by simp)), hblank _ (by simp)] at h'; cases h'
      · rw [play_ne _ (v_ne (by simp)), hsx] at h'
        exact hev' (Option.some_inj.mp h').symm
    refine BobWinsIn.bob _ e' Leaf.v_mem_set hl2 ?_
    have hU : ∀ s, play (play p (L.v c (LPos.x i)) col) (L.v c (LPos.x (i + 1))) e'
        (L.v c (sp s)) = none ∧
        play (play p (L.v c (LPos.x i)) col) (L.v c (LPos.x (i + 1))) e' (L.v c (y (ya s))) = none ∧
        play (play p (L.v c (LPos.x i)) col) (L.v c (LPos.x (i + 1))) e' (L.v c (y (yb s))) = none := by
      intro s
      refine ⟨?_, ?_, ?_⟩ <;>
        rw [play_ne _ (v_ne (by simp)), play_ne _ (v_ne (by simp))] <;> exact hblank _ (by simp)
    have hxi : play (play p (L.v c (LPos.x i)) col) (L.v c (LPos.x (i + 1))) e'
        (L.v c (LPos.x i)) = some col := by
      rw [play_ne _ (v_ne (by simp [Ne.symm (fin3_succ_ne i)])), play_self]
    have hxi1 : play (play p (L.v c (LPos.x i)) col) (L.v c (LPos.x (i + 1))) e'
        (L.v c (LPos.x (i + 1))) = some e' := play_self _ _ _
    have E2 := E1.after (Leaf.v_mem_set (q := LPos.x (i + 1))) e'
    rcases he' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact xdouble_win E2 hxi hxi1 hU
    · exact xdouble_win E2 hxi1 hxi hU
  | y j =>
    have hx := E.core_color (isCore_y j) hl
    by_cases hcv : col = vv
    · subst hcv
      exact delay (by simp) (by simp) (by intro j' _; rfl) (by simp)
    have hx' : col = c0 ∨ col = pp := by
      rcases hx with h' | h' | h'
      · exact Or.inl h'
      · exact Or.inr h'
      · exact absurd h' hcv
    obtain ⟨e', he', hev', he3⟩ := other_color E hx'
    obtain ⟨t, htj⟩ : ∃ t : Fin 7, t ≠ j := ⟨if j = 0 then 1 else 0, by split_ifs with h0 <;> [simp [h0]; exact fun h2 => h0 h2.symm]⟩
    have hl2 : Legal (Gr k h) (play p (L.v c (y j)) col) (L.v c (y t)) e' := by
      refine E1.legal_core (isCore_y _) he3
        (by rw [play_ne _ (v_ne (by simp [htj]))]; exact hblank _ (by simp))
        (fun q' hq' h' => ?_)
      rcases ladj_y.mp hq' with ⟨i, rfl⟩ | ⟨s, rfl, -⟩
      · rw [play_ne _ (v_ne (by simp)), hblank _ (by simp)] at h'; cases h'
      · rw [play_ne _ (v_ne (by simp)), hblank _ (by simp)] at h'; cases h'
    refine BobWinsIn.bob _ e' Leaf.v_mem_set hl2 (BobWinsIn.blocked ?_)
    refine (E1.after Leaf.v_mem_set e').blocked2 (q := LPos.x 0) (isCore_x _) ?_
      (ladj_x_y 0 j) (ladj_x_y 0 t) (ladj_x_sx 0) he' ?_ (play_self _ _ _) ?_
    · rw [play_ne _ (v_ne (by simp)), play_ne _ (v_ne (by simp))]; exact hblank _ (by simp)
    · rw [play_ne _ (v_ne (by simp [Ne.symm htj])), play_self]
    · rw [play_ne _ (v_ne (by simp)), play_ne _ (v_ne (by simp))]; exact hsx

/-- **Section 4.** On a blank leaf in the environment of the attack, Bob (to move) wins the game
restricted to the leaf. -/
theorem leaf_win (E : LeafEnv c L c0 pp vv ff p) (hall : ∀ q, p (L.v c q) = none) :
    BobWinsIn (Gr k h) (L.set c) false p := by
  have hl : Legal (Gr k h) p (L.v c sx) vv := by
    refine E.legal_sat isSat_sx (Or.inl rfl) (hall _) (fun q' hq' h' => ?_)
    rw [hall] at h'; cases h'
  refine BobWinsIn.bob _ vv Leaf.v_mem_set hl (st1_win (E.after Leaf.v_mem_set vv) (play_self _ _ _)
    (fun q hq => ?_))
  rw [play_ne _ (v_ne hq)]; exact hall q

end ZhuColoringGame
end

-- BobDesc
section
/-!
# Section 3.2: reaching a leaf

Bob descends an untouched tree, removing the unwanted colors at the internal vertices, and then
attacks the leaf he reaches, pairing all moves elsewhere in the copy.
-/


namespace ZhuColoringGame

open Vx LPos

variable {k h n : ℕ}

/-- The controls `U ∪ A ∪ B ∪ {b}` of copy `c`. -/
def IsCtrl (c : Fin 3) : Vx k h → Prop
  | u c' _ => c' = c
  | a c' _ => c' = c
  | bb c' _ => c' = c
  | b c' => c' = c
  | _ => False

@[simp] lemma isCtrl_u {c c' : Fin 3} {i : Fin 3} : IsCtrl c (u c' i : Vx k h) ↔ c' = c := Iff.rfl
@[simp] lemma isCtrl_a {c c' : Fin 3} {i} : IsCtrl c (a c' i : Vx k h) ↔ c' = c := Iff.rfl
@[simp] lemma isCtrl_bb {c c' : Fin 3} {i} : IsCtrl c (bb c' i : Vx k h) ↔ c' = c := Iff.rfl
@[simp] lemma isCtrl_b {c c' : Fin 3} : IsCtrl c (b c' : Vx k h) ↔ c' = c := Iff.rfl
@[simp] lemma not_isCtrl_node {c c' : Fin 3} {t π hπ} : ¬ IsCtrl c (node c' t π hπ : Vx k h) := id
@[simp] lemma not_isCtrl_lf {c c' : Fin 3} {t w hw q} : ¬ IsCtrl c (lf c' t w hw q : Vx k h) := id
@[simp] lemma not_isCtrl_z {c : Fin 3} : ¬ IsCtrl c (z : Vx k h) := id

lemma isCtrl_inF {c : Fin 3} {v : Vx k h} (hv : IsCtrl c v) : v ∈ Fset k h c := by
  cases v <;> simp_all [IsCtrl, Fset, InF]

/-- Vertices of the subtree of tree `t` (copy `c`) below the internal vertex `π`. -/
def InSub (c : Fin 3) (t : Fin (2 * k)) (π : List Bool) (v : Vx k h) : Prop :=
  (∃ ρ hρ, π <+: ρ ∧ v = node c t ρ hρ) ∨ (∃ w hw q, π <+: w ∧ v = lf c t w hw q)

lemma InSub.parent {c : Fin 3} {t : Fin (2 * k)} {π : List Bool} {β : Bool} {v : Vx k h}
    (hv : InSub c t (π ++ [β]) v) : InSub c t π v := by
  rcases hv with ⟨ρ, hρ, hp, rfl⟩ | ⟨w, hw, q, hp, rfl⟩
  · exact Or.inl ⟨ρ, hρ, (List.prefix_append _ _).trans hp, rfl⟩
  · exact Or.inr ⟨w, hw, q, (List.prefix_append _ _).trans hp, rfl⟩

lemma prefix_children {π ρ : List Bool} (h1 : π ++ [false] <+: ρ) (h2 : π ++ [true] <+: ρ) :
    False := by
  have := List.prefix_of_prefix_length_le h1 h2 (by simp)
  have := this.eq_of_length (by simp)
  simp at this

lemma InSub.children {c : Fin 3} {t : Fin (2 * k)} {π : List Bool} {v : Vx k h}
    (h1 : InSub c t (π ++ [false]) v) (h2 : InSub c t (π ++ [true]) v) : False := by
  rcases h1 with ⟨ρ, hρ, hp, rfl⟩ | ⟨w, hw, q, hp, rfl⟩
  · rcases h2 with ⟨ρ', hρ', hp', he⟩ | ⟨w', hw', q', hp', he⟩
    · simp only [node.injEq] at he; obtain ⟨-, -, rfl⟩ := he; exact prefix_children hp hp'
    · cases he
  · rcases h2 with ⟨ρ', hρ', hp', he⟩ | ⟨w', hw', q', hp', he⟩
    · cases he
    · simp only [lf.injEq] at he; obtain ⟨-, -, rfl, -⟩ := he; exact prefix_children hp hp'

/-- The value of a colored vertex is unchanged by a legal move. -/
lemma play_eq_of_colored {G : SimpleGraph (Vx k h)} {p : Pos (Vx k h) n} {v w : Vx k h}
    {x : Fin n} (hl : Legal G p w x) (hv : p v ≠ none) : play p w x v = p v :=
  play_ne _ (fun h' => hv (h' ▸ hl.1))

lemma blanks_split {S T : Set (Vx k h)} (hST : S ⊆ T) (p : Pos (Vx k h) n) :
    blanks T p = blanks (T \ S) p + blanks S p := by
  unfold blanks
  rw [← Set.ncard_union_eq (by
      rw [Set.disjoint_left]; rintro v ⟨⟨-, hv⟩, -⟩ ⟨hv', -⟩; exact hv hv')
    (Set.toFinite _) (Set.toFinite _)]
  congr 1; ext v
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_sdiff]
  constructor
  · rintro ⟨hv, hn⟩; by_cases hs : v ∈ S
    · exact Or.inr ⟨hs, hn⟩
    · exact Or.inl ⟨⟨hv, hs⟩, hn⟩
  · rintro (⟨⟨hv, -⟩, hn⟩ | ⟨hs, hn⟩)
    · exact ⟨hv, hn⟩
    · exact ⟨hST hs, hn⟩

section
variable (c : Fin 3) (t : Fin (2 * k)) (c0 pp vv ff : Fin n) (sched : ℕ → Fin n)
  (π : List Bool) (p : Pos (Vx k h) n)

/-- Bob's position during the descent, before his move at the internal vertex `π`. -/
structure DescInv : Prop where
  proper : Proper (Gr k h) p
  hz : p z = some c0
  par : Even (blanks (Fset k h c) p)
  hlen : π.length ≤ h
  ctrl : ∀ v, IsCtrl c v → p v ≠ none
  hU : ∀ i, p (u c i) = some c0 ∨ p (u c i) = some pp
  hb : p (b c) = some ff
  hvv : ∀ v, IsCtrl c v → p v ≠ some vv
  hBpp : ∀ j, p (bb c j) ≠ some pp
  d0p : c0 ≠ pp
  d0v : c0 ≠ vv
  dpv : pp ≠ vv
  dfv : ff ≠ vv
  dfp : ff ≠ pp
  df0 : ff ≠ c0
  hsched : ∀ i, sched i = ff ∨ (sched i ≠ c0 ∧ sched i ≠ pp ∧ sched i ≠ vv)
  hcover : ∀ x, x ≠ c0 → x ≠ pp → x ≠ vv →
    (∃ j, p (bb c j) = some x) ∨ x = ff ∨ ∃ i < h, sched i = x
  hanc : ∀ ρ hρ, ρ <+: π → ρ.length < π.length → p (node c t ρ hρ) = some (sched ρ.length)
  hsub : ∀ v, InSub c t π v → p v = none

end

variable {c : Fin 3} {t : Fin (2 * k)} {c0 pp vv ff : Fin n} {sched : ℕ → Fin n}
  {π : List Bool} {p : Pos (Vx k h) n}

/-- At depth `h` Bob attacks the leaf and pairs every other move in the copy. -/
theorem DescInv.leaf_entry (D : DescInv c t c0 pp vv ff sched π p) (hl : π.length = h) :
    BobWinsIn (Gr k h) (Fset k h c) false p := by
  set L : Leaf k h := ⟨t, π, hl⟩
  have hLv : ∀ q, L.v c q = lf c t π hl q := fun q => rfl
  have E : LeafEnv c L c0 pp vv ff p := by
    refine ⟨D.d0p, D.d0v, D.dpv, D.dfv, ?_, ?_, ?_⟩
    · intro q hq w hw hwo x hx
      rcases (adj_core hq).mp hw with ⟨q', -, rfl⟩ | ⟨j, rfl⟩ | rfl | ⟨ρ, hρ, hpre, rfl⟩
      · exact absurd rfl (hwo q')
      · refine ⟨fun h' => isW_ne_hub (c := c) D.proper D.hz (by simp) (h' ▸ hx), fun h' => D.hBpp j (h' ▸ hx),
          fun h' => D.hvv _ (by simp) (h' ▸ hx)⟩
      · rw [D.hb] at hx; cases hx
        exact ⟨D.df0, D.dfp, D.dfv⟩
      · have hlt : ρ.length < π.length := by rw [hl]; exact hρ
        rw [D.hanc ρ hρ hpre hlt] at hx; cases hx
        rcases D.hsched ρ.length with h' | h'
        · rw [h']; exact ⟨D.df0, D.dfp, D.dfv⟩
        · exact h'
    · intro q hq x h0 hp hv
      rcases D.hcover x h0 hp hv with ⟨j, hj⟩ | rfl | ⟨i, hi, rfl⟩
      · exact ⟨bb c j, fun q' => by simp, (adj_core hq).mpr (Or.inr (Or.inl ⟨j, rfl⟩)), hj⟩
      · exact ⟨b c, fun q' => by simp, (adj_core hq).mpr (Or.inr (Or.inr (Or.inl rfl))), D.hb⟩
      · have hlen : (π.take i).length = i := by simp; omega
        have hρ : (π.take i).length < h := by rw [hlen]; exact hi
        refine ⟨node c t (π.take i) hρ, fun q' => by simp, (adj_core hq).mpr
          (Or.inr (Or.inr (Or.inr ⟨π.take i, hρ, List.take_prefix _ _, rfl⟩))), ?_⟩
        rw [D.hanc _ hρ (List.take_prefix _ _) (by rw [hlen, hl]; exact hi), hlen]
    · intro s hs w hw hwo
      rcases (adj_sat hs).mp hw with ⟨q', -, rfl⟩ | rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
      · exact absurd rfl (hwo q')
      · rw [D.hz]; exact ⟨fun h' => D.d0v (Option.some_inj.mp h'),
          fun h' => D.df0 (Option.some_inj.mp h').symm⟩
      · rcases D.hU j with h' | h' <;> rw [h']
        · exact ⟨fun h2 => D.d0v (Option.some_inj.mp h2),
            fun h2 => D.df0 (Option.some_inj.mp h2).symm⟩
        · exact ⟨fun h2 => D.dpv (Option.some_inj.mp h2),
            fun h2 => D.dfp (Option.some_inj.mp h2).symm⟩
      · exact ⟨D.hvv _ (by simp), fun h' => D.proper _ _ _
          (adj_b.mpr (Or.inr (Or.inr (Or.inl ⟨j, rfl⟩)))) D.hb h'⟩
  have hall : ∀ q, p (L.v c q) = none := fun q =>
    D.hsub _ (Or.inr ⟨π, hl, q, List.prefix_refl _, rfl⟩)
  have hsubF : L.set c ⊆ Fset k h c := by rintro _ ⟨q, rfl⟩; simp
  have hNB : NoBlankEdge (Gr k h) (L.set c) (Fset k h c \ L.set c) p := by
    rintro _ ⟨q, rfl⟩ hun w ⟨hwF, hwL⟩ hwn hadj
    have hwo : ∀ q', w ≠ L.v c q' := fun q' h' => hwL ⟨q', h'⟩
    rcases core_or_sat q with hq | hq
    · rcases (adj_core hq).mp hadj with ⟨q', -, rfl⟩ | ⟨j, rfl⟩ | rfl | ⟨ρ, hρ, hpre, rfl⟩
      · exact hwo q' rfl
      · exact D.ctrl _ (by simp) hwn
      · exact D.ctrl _ (by simp) hwn
      · rw [D.hanc ρ hρ hpre (by rw [hl]; exact hρ)] at hwn; cases hwn
    · rcases (adj_sat hq).mp hadj with ⟨q', -, rfl⟩ | rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
      · exact hwo q' rfl
      · rw [D.hz] at hwn; cases hwn
      · exact D.ctrl _ (by simp) hwn
      · exact D.ctrl _ (by simp) hwn
  have hev : Even (blanks (Fset k h c \ L.set c) p) := by
    have h1 := blanks_split hsubF p
    have h2 : blanks (L.set c) p = (L.set c).ncard := blanks_of_all_blank (by
      rintro _ ⟨q, rfl⟩; exact hall q)
    have h3 := even_leafSet (k := k) (h := h) c t π hl
    have h4 := D.par
    rw [h1, h2] at h4
    exact (Nat.even_add.mp h4).mpr h3
  exact (bobWinsIn_pair hsubF p hNB).1 (leaf_win E hall) hev


/-- **Section 3.2.** From any descent position Bob wins the game restricted to the copy. -/
theorem desc_win : ∀ d (π : List Bool) (p : Pos (Vx k h) n), h - π.length = d →
    DescInv c t c0 pp vv ff sched π p → BobWinsIn (Gr k h) (Fset k h c) false p := by
  intro d
  induction d with
  | zero =>
    intro π p hd D
    exact D.leaf_entry (le_antisymm D.hlen (by omega))
  | succ d ih =>
    intro π p hd D
    have hlt : π.length < h := by omega
    set nd : Vx k h := node c t π hlt
    set s := sched π.length
    have hnd : p nd = none := D.hsub _ (Or.inl ⟨π, hlt, List.prefix_refl _, rfl⟩)
    have hl1 : Legal (Gr k h) p nd s := by
      rcases D.hsched π.length with hs | ⟨h0, hp, hv⟩
      · rw [show s = ff from hs]
        exact legal_color_b D.proper D.hb rfl (by simp [nd]) hnd
      · refine ⟨hnd, fun w hw hwx => ?_⟩
        rcases adj_node.mp hw with rfl | ⟨j, rfl⟩ | ⟨w', hw', q, hq, hpre, rfl⟩
        · rw [D.hz] at hwx; exact h0 (Option.some_inj.mp hwx).symm
        · rcases D.hU j with h' | h' <;> rw [h'] at hwx
          · exact h0 (Option.some_inj.mp hwx).symm
          · exact hp (Option.some_inj.mp hwx).symm
        · rw [D.hsub _ (Or.inr ⟨w', hw', q, hpre, rfl⟩)] at hwx; cases hwx
    -- a blank vertex remains (a leaf below `π`)
    set wfull := π ++ List.replicate (h - π.length) false
    have hwfull : wfull.length = h := by simp [wfull]; omega
    have hnc : ¬ CompleteIn (Fset k h c) (play p nd s) := by
      intro hc
      refine hc (lf c t wfull hwfull (LPos.x 0)) (by simp) ?_
      rw [play_ne _ (by simp [nd])]
      exact D.hsub _ (Or.inr ⟨wfull, hwfull, _, List.prefix_append _ _, rfl⟩)
    refine BobWinsIn.bob nd s (by simp [nd]) hl1 (BobWinsIn.alice hnc ?_)
    intro w0 hw0 y hly
    obtain ⟨β, hβ⟩ : ∃ β : Bool, ¬ InSub c t (π ++ [β]) w0 := by
      by_cases h' : InSub c t (π ++ [false]) w0
      · exact ⟨true, fun h2 => InSub.children h' h2⟩
      · exact ⟨false, h'⟩
    set p2 := play (play p nd s) w0 y
    have keep : ∀ v, p v ≠ none → p2 v = p v := fun v hv => by
      show play (play p nd s) w0 y v = p v
      rw [play_eq_of_colored hly (play_ne_none hv), play_eq_of_colored hl1 hv]
    have keep' : ∀ v x, p v = some x → p2 v = some x := fun v x hv => by
      rw [keep v (by rw [hv]; simp)]; exact hv
    refine ih (π ++ [β]) p2 (by simp; omega) ⟨(D.proper.play hl1).play hly, keep' _ _ D.hz,
      even2 D.par (by simp [nd]) hnd hw0 hly.1, by simp; omega,
      fun v hv => by rw [keep v (D.ctrl v hv)]; exact D.ctrl v hv,
      fun i => by rcases D.hU i with h' | h'; exacts [Or.inl (keep' _ _ h'), Or.inr (keep' _ _ h')],
      keep' _ _ D.hb, fun v hv => by rw [keep v (D.ctrl v hv)]; exact D.hvv v hv,
      fun j => by rw [keep _ (D.ctrl _ (by simp))]; exact D.hBpp j,
      D.d0p, D.d0v, D.dpv, D.dfv, D.dfp, D.df0, D.hsched, ?_, ?_, ?_⟩
    · intro x h0 hp hv
      rcases D.hcover x h0 hp hv with ⟨j, hj⟩ | h' | h'
      · exact Or.inl ⟨j, keep' _ _ hj⟩
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr h')
    · intro ρ hρ hpre hlen
      rcases List.prefix_concat_iff.mp hpre with h' | h'
      · subst h'; simp at hlen
      · by_cases hρπ : ρ.length = π.length
        · have := h'.eq_of_length hρπ
          subst this
          exact play_of_some hly (play_self _ _ _)
        · exact keep' _ _ (D.hanc ρ hρ h' (by have := h'.length_le; omega))
    · intro v hv
      have hv1 : InSub c t π v := hv.parent
      have hvnd : v ≠ nd := by
        rintro rfl
        rcases hv with ⟨ρ, hρ, hpre, he⟩ | ⟨w, hw, q, hpre, he⟩
        · simp only [nd, node.injEq] at he; obtain ⟨-, -, rfl⟩ := he
          have := hpre.length_le; simp at this
        · simp [nd] at he
      have hvw0 : v ≠ w0 := by rintro rfl; exact hβ hv
      show play (play p nd s) w0 y v = none
      rw [play_ne _ hvw0, play_ne _ hvnd]; exact D.hsub v hv1

end ZhuColoringGame
end

-- BobCount
section
/-!
# Counting on the controls (Section 3.1)
-/


namespace ZhuColoringGame

open Vx LPos Finset

variable {k h n : ℕ}

open Classical in
/-- Number of colored vertices satisfying `P`. -/
noncomputable def cnt (P : Vx k h → Prop) (p : Pos (Vx k h) n) : ℕ :=
  (univ.filter (fun v => P v ∧ p v ≠ none)).card

open Classical in
lemma cnt_play (P : Vx k h → Prop) {p : Pos (Vx k h) n} {v : Vx k h} (hv : p v = none)
    (x : Fin n) : cnt P (play p v x) = cnt P p + (if P v then 1 else 0) := by
  classical
  unfold cnt
  by_cases hP : P v
  · simp only [hP, ↓reduceIte]
    have : univ.filter (fun w => P w ∧ play p v x w ≠ none) =
        insert v (univ.filter (fun w => P w ∧ p w ≠ none)) := by
      ext w; by_cases hw : w = v
      · subst hw; simp [hP]
      · simp [play_ne _ hw, hw]
    rw [this, card_insert_of_notMem (by simp [hv])]
  · simp only [hP, ↓reduceIte, add_zero]
    congr 1; ext w; by_cases hw : w = v
    · subst hw; simp [hP]
    · simp [play_ne _ hw]

/-- Colored controls. -/
noncomputable abbrev Cc (c : Fin 3) (p : Pos (Vx k h) n) : ℕ := cnt (IsCtrl c) p

/-- Colored non-control vertices of the copy. -/
noncomputable abbrev Oc (c : Fin 3) (p : Pos (Vx k h) n) : ℕ :=
  cnt (fun v => v ∈ Fset k h c ∧ ¬ IsCtrl c v) p

/-- A color used on a control. -/
def CtrlColor (c : Fin 3) (p : Pos (Vx k h) n) (x : Fin n) : Prop :=
  ∃ v, IsCtrl c v ∧ p v = some x

open Classical in
/-- Number of nonzero colors used on the controls. -/
noncomputable def Kc (c : Fin 3) (c0 : Fin n) (p : Pos (Vx k h) n) : ℕ :=
  (univ.filter (fun x : Fin n => x ≠ c0 ∧ CtrlColor c p x)).card

lemma ctrlColor_play {c : Fin 3} {p : Pos (Vx k h) n} {v : Vx k h} {x y : Fin n}
    (hy : CtrlColor c (play p v x) y) : y = x ∨ CtrlColor c p y := by
  obtain ⟨w, hw, hwy⟩ := hy
  rcases play_some_cases hwy with ⟨-, rfl⟩ | h'
  · exact Or.inl rfl
  · exact Or.inr ⟨w, hw, h'⟩

lemma Kc_play_le {c : Fin 3} {c0 : Fin n} (p : Pos (Vx k h) n) (v : Vx k h) (x : Fin n) :
    Kc c c0 (play p v x) ≤ Kc c c0 p + 1 := by
  classical
  unfold Kc
  refine (card_le_card (fun y hy => ?_)).trans (card_insert_le x _)
  simp only [mem_filter, mem_univ, true_and] at hy
  rcases ctrlColor_play hy.2 with rfl | h'
  · exact mem_insert_self _ _
  · exact mem_insert_of_mem (by simp [hy.1, h'])

lemma Kc_play_same {c : Fin 3} {c0 : Fin n} (p : Pos (Vx k h) n) (v : Vx k h) {x : Fin n}
    (hx : x = c0 ∨ CtrlColor c p x) : Kc c c0 (play p v x) ≤ Kc c c0 p := by
  classical
  unfold Kc
  refine card_le_card (fun y hy => ?_)
  simp only [mem_filter, mem_univ, true_and] at hy ⊢
  rcases ctrlColor_play hy.2 with rfl | h'
  · rcases hx with h2 | h2
    · exact absurd h2 hy.1
    · exact ⟨hy.1, h2⟩
  · exact ⟨hy.1, h'⟩

lemma Kc_play_nonctrl {c : Fin 3} {c0 : Fin n} (p : Pos (Vx k h) n) {v : Vx k h}
    (hv : ¬ IsCtrl c v) (x : Fin n) : Kc c c0 (play p v x) ≤ Kc c c0 p := by
  classical
  unfold Kc
  refine card_le_card (fun y hy => ?_)
  simp only [mem_filter, mem_univ, true_and] at hy ⊢
  obtain ⟨w, hw, hwy⟩ := hy.2
  have : w ≠ v := by rintro rfl; exact hv hw
  exact ⟨hy.1, w, hw, by rwa [play_ne _ this] at hwy⟩

/-- There are `2k - 2` controls. -/
lemma Cc_le (hk : 3 ≤ k) (c : Fin 3) (p : Pos (Vx k h) n) : Cc c p ≤ 2 * k - 2 := by
  classical
  unfold Cc cnt
  have hsub : univ.filter (fun v => IsCtrl c v ∧ p v ≠ none) ⊆
      ((univ.image (u c : Fin 3 → Vx k h) ∪ univ.image (a c : Fin (k - 3) → Vx k h)) ∪
        univ.image (bb c : Fin (k - 3) → Vx k h)) ∪ {(b c : Vx k h)} := by
    intro v hv
    simp only [mem_filter, mem_univ, true_and] at hv
    cases v <;> simp_all [IsCtrl]
  refine (card_le_card hsub).trans ?_
  refine (card_union_le _ _).trans ?_
  have h1 := (card_union_le (univ.image (u c : Fin 3 → Vx k h) ∪
    univ.image (a c : Fin (k - 3) → Vx k h)) (univ.image (bb c : Fin (k - 3) → Vx k h)))
  have h2 := card_union_le (univ.image (u c : Fin 3 → Vx k h))
    (univ.image (a c : Fin (k - 3) → Vx k h))
  have h3 := card_image_le (s := (univ : Finset (Fin 3))) (f := (u c : Fin 3 → Vx k h))
  have h4 := card_image_le (s := (univ : Finset (Fin (k - 3)))) (f := (a c : Fin (k - 3) → Vx k h))
  have h5 := card_image_le (s := (univ : Finset (Fin (k - 3)))) (f := (bb c : Fin (k - 3) → Vx k h))
  simp only [card_univ, Fintype.card_fin, card_singleton] at h3 h4 h5 ⊢
  omega

end ZhuColoringGame
end

-- BobEnd
section
/-!
# End of the control phase: choosing the tree, the kept colors and the schedule
-/


namespace ZhuColoringGame

open Vx LPos Finset

variable {k h n : ℕ}

/-- At most one vertex of `U` has a color other than `c0`, and then some vertex has `c0`. -/
def UOk (c : Fin 3) (c0 : Fin n) (p : Pos (Vx k h) n) : Prop :=
  (∀ i j, p (u c i) ≠ none → p (u c i) ≠ some c0 → p (u c j) ≠ none → p (u c j) ≠ some c0 →
    i = j) ∧
  ((∃ i, p (u c i) ≠ none ∧ p (u c i) ≠ some c0) → ∃ j, p (u c j) = some c0)

lemma getD_cases (l : List (Fin n)) (i : ℕ) (d : Fin n) : l.getD i d ∈ l ∨ l.getD i d = d := by
  by_cases hi : i < l.length
  · left; rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
  · right; rw [List.getD_eq_default _ _ (by omega)]

lemma treeOf_inj {c : Fin 3} {t t' : Fin (2 * k)} {v : Vx k h} (h1 : InSub c t [] v)
    (h2 : InSub c t' [] v) : t = t' := by
  rcases h1 with ⟨ρ, hρ, -, rfl⟩ | ⟨w, hw, q, -, rfl⟩ <;>
    rcases h2 with ⟨ρ', hρ', -, he⟩ | ⟨w', hw', q', -, he⟩ <;> simp_all

/-- **End of Section 3.1.** With all controls colored, few colors on them and few touched
vertices, Bob wins the game restricted to the copy. -/
theorem ctrl_end_win (hk : 6 ≤ k) (hnk : k + 1 ≤ n) (hnh : n ≤ h + 4) {c : Fin 3} {c0 : Fin n}
    {p : Pos (Vx k h) n} (hp : Proper (Gr k h) p) (hz : p z = some c0)
    (hpar : Even (blanks (Fset k h c) p)) (hctrl : ∀ v, IsCtrl c v → p v ≠ none)
    (hU : UOk c c0 p) (hK : Kc c c0 p ≤ k - 1) (hO : Oc c p ≤ 2 * k - 2) :
    BobWinsIn (Gr k h) (Fset k h c) false p := by
  classical
  -- the unused color `vv`
  obtain ⟨vv, hv0, hvc⟩ : ∃ vv, vv ≠ c0 ∧ ¬ CtrlColor c p vv := by
    by_contra hall
    push Not at hall
    have : (univ.erase c0) ⊆ univ.filter (fun x : Fin n => x ≠ c0 ∧ CtrlColor c p x) := by
      intro x hx
      have hx0 := ne_of_mem_erase hx
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨hx0, hall x hx0⟩
    have h1 := card_le_card this
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at h1
    unfold Kc at hK
    omega
  have hvv : ∀ v, IsCtrl c v → p v ≠ some vv := fun v hv h' => hvc ⟨v, hv, h'⟩
  -- an untouched tree
  obtain ⟨t, ht⟩ : ∃ t : Fin (2 * k), ∀ v, InSub c t [] v → p v = none := by
    by_contra hall
    push Not at hall
    choose f hf1 hf2 using hall
    have hinj : Function.Injective f := fun t1 t2 he =>
      treeOf_inj (hf1 t1) (he ▸ hf1 t2)
    have hsub : univ.image f ⊆ univ.filter (fun v => (v ∈ Fset k h c ∧ ¬ IsCtrl c v) ∧
        p v ≠ none) := by
      intro v hv
      obtain ⟨t, -, rfl⟩ := mem_image.mp hv
      simp only [mem_filter, mem_univ, true_and]
      refine ⟨?_, hf2 t⟩
      rcases hf1 t with ⟨ρ, hρ, -, he⟩ | ⟨w, hw, q, -, he⟩ <;> rw [he] <;> simp
    have h1 := card_le_card hsub
    rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin] at h1
    unfold Oc cnt at hO
    simp only at hO
    omega
  -- the color of `b`
  obtain ⟨ff, hff⟩ : ∃ ff, p (b c) = some ff := opt_ne_none (hctrl _ (by simp))
  have hf0 : ff ≠ c0 := fun h' => isW_ne_hub (c := c) hp hz (by simp) (h' ▸ hff)
  have hfv : ff ≠ vv := fun h' => hvv _ (by simp) (h' ▸ hff)
  -- the color `pp`
  obtain ⟨pp, hp0, hpv, hpf, hUpp, hBpp⟩ : ∃ pp, c0 ≠ pp ∧ pp ≠ vv ∧ ff ≠ pp ∧
      (∀ i, p (u c i) = some c0 ∨ p (u c i) = some pp) ∧ ∀ j, p (bb c j) ≠ some pp := by
    by_cases hx : ∃ i, p (u c i) ≠ none ∧ p (u c i) ≠ some c0
    · obtain ⟨i, hi1, hi2⟩ := hx
      obtain ⟨x, hx⟩ := opt_ne_none hi1
      refine ⟨x, fun h' => hi2 (h' ▸ hx), fun h' => hvv _ (by simp) (h' ▸ hx),
        fun h' => hp _ _ _ (adj_b.mpr (Or.inr (Or.inl ⟨i, rfl⟩))) hff (h' ▸ hx), fun j => ?_,
        fun j h' => hp _ _ _ (adj_bb.mpr (Or.inr (Or.inl ⟨i, rfl⟩))) h' hx⟩
      by_cases hj : p (u c j) = some c0
      · exact Or.inl hj
      · right
        have := hU.1 i j hi1 hi2 (hctrl _ (by simp)) hj
        subst this; exact hx
    · push Not at hx
      set S : Finset (Fin n) := insert c0 (insert vv (insert ff
        (univ.image (fun j : Fin (k - 3) => (p (bb c j)).getD c0)))) with hS
      have hcard : S.card < n := by
        have := card_image_le (s := (univ : Finset (Fin (k - 3))))
          (f := fun j : Fin (k - 3) => (p (bb c j)).getD c0)
        simp only [card_univ, Fintype.card_fin] at this
        have h2 : S.card ≤ 3 + (k - 3) := by
          rw [hS]
          refine (card_insert_le _ _).trans ?_
          refine (Nat.succ_le_succ (card_insert_le _ _)).trans ?_
          refine (Nat.succ_le_succ (Nat.succ_le_succ (card_insert_le _ _))).trans ?_
          omega
        omega
      obtain ⟨pp, hpp⟩ := exists_not_mem_of_card_lt hcard
      simp only [hS, mem_insert, mem_image, mem_univ, true_and, not_or, not_exists] at hpp
      obtain ⟨h1, h2, h3, h4⟩ := hpp
      refine ⟨pp, Ne.symm h1, h2, Ne.symm h3, fun i => Or.inl (hx i (hctrl _ (by simp))), ?_⟩
      intro j h'
      exact h4 j (by rw [h']; rfl)
  -- the schedule
  set D : Finset (Fin n) := univ.filter (fun x => x ≠ c0 ∧ x ≠ pp ∧ x ≠ vv ∧ x ≠ ff ∧
    ¬ ∃ j, p (bb c j) = some x) with hD
  have hDcard : D.card ≤ h := by
    have hsub : D ⊆ (((univ.erase c0).erase pp).erase vv).erase ff := by
      intro x hx
      simp only [hD, mem_filter, mem_univ, true_and] at hx
      simp [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1]
    have := card_le_card hsub
    rw [card_erase_of_mem (by simp [hf0, hpf, hfv]),
      card_erase_of_mem (by simp [Ne.symm hpv, hv0]),
      card_erase_of_mem (by simp [Ne.symm hp0]), card_erase_of_mem (mem_univ _), card_univ,
      Fintype.card_fin] at this
    omega
  set sched : ℕ → Fin n := fun i => D.toList.getD i ff with hsch
  have D0 : DescInv c t c0 pp vv ff sched [] p := by
    refine ⟨hp, hz, hpar, by simp, hctrl, hUpp, hff, hvv, hBpp, hp0, hv0.symm, hpv, hfv, hpf,
      hf0, ?_, ?_, ?_, ?_⟩
    · intro i
      rcases getD_cases D.toList i ff with h' | h'
      · right
        have := (mem_toList.mp h')
        simp only [hD, mem_filter, mem_univ, true_and] at this
        exact ⟨this.1, this.2.1, this.2.2.1⟩
      · left; exact h'
    · intro x h0 hp' hv'
      by_cases hB : ∃ j, p (bb c j) = some x
      · exact Or.inl hB
      by_cases hxf : x = ff
      · exact Or.inr (Or.inl hxf)
      right; right
      have hxD : x ∈ D.toList := mem_toList.mpr (by push Not at hB; simp [hD, h0, hp', hv', hxf, hB])
      obtain ⟨i, hi, hix⟩ := List.mem_iff_getElem.mp hxD
      refine ⟨i, ?_, ?_⟩
      · rw [length_toList] at hi; omega
      · simp only [hsch]; rw [List.getD_eq_getElem _ _ hi, hix]
    · intro ρ hρ _ hlen; simp at hlen
    · exact ht
  exact desc_win _ [] p rfl D0

end ZhuColoringGame
end

-- BobND
section
/-!
# The no-deviation bookkeeping of Section 3.1
-/


namespace ZhuColoringGame

open Vx LPos Finset

variable {k h n : ℕ}

section
variable (c : Fin 3) (c0 : Fin n) (p : Pos (Vx k h) n)

open Classical in
noncomputable def n0U : ℕ := (univ.filter (fun i : Fin 3 => p (u c i) = some c0)).card
open Classical in
noncomputable def n1U : ℕ :=
  (univ.filter (fun i : Fin 3 => p (u c i) ≠ none ∧ p (u c i) ≠ some c0)).card
open Classical in
noncomputable def nA : ℕ := (univ.filter (fun i : Fin (k - 3) => p (a c i) ≠ none)).card
open Classical in
noncomputable def nB : ℕ := (univ.filter (fun j : Fin (k - 3) => p (bb c j) ≠ none)).card
open Classical in
/-- Colored vertices of `B` whose color is on `A` (Bob's copies). -/
noncomputable def cpB : ℕ :=
  (univ.filter (fun j : Fin (k - 3) => ∃ x, p (bb c j) = some x ∧ ∃ i, p (a c i) = some x)).card

/-- The structure while Alice has not deviated (`e = 0` before Bob's turns). -/
structure NoDev (e : ℕ) : Prop where
  hA : ∀ i x, p (a c i) = some x → x ≠ c0 ∧ ∀ j, p (u c j) ≠ some x
  hB : ∀ j x, p (bb c j) = some x → x ≠ c0 ∧ ∀ j', p (u c j') ≠ some x
  heq : n0U c c0 p + cpB c p = n1U c c0 p + nA c p + (nB c p - cpB c p) + e
  hcp : cpB c p ≤ nB c p

end

variable {c : Fin 3} {c0 : Fin n} {p : Pos (Vx k h) n}

open Classical in
lemma icnt_play {m : ℕ} (f : Fin m → Vx k h) (hf : Function.Injective f)
    (R : Option (Fin n) → Prop) (hR : ¬ R none) {v : Vx k h} (hv : p v = none) (x : Fin n) :
    (univ.filter (fun i => R (play p v x (f i)))).card =
      (univ.filter (fun i => R (p (f i)))).card + (if (∃ i, f i = v) ∧ R (some x) then 1 else 0) := by
  by_cases hc : (∃ i, f i = v) ∧ R (some x)
  · simp only [hc, and_self, ↓reduceIte]
    obtain ⟨⟨i0, rfl⟩, hRx⟩ := hc
    have : univ.filter (fun i => R (play p (f i0) x (f i))) =
        insert i0 (univ.filter (fun i => R (p (f i)))) := by
      ext i; by_cases hi : i = i0
      · subst hi; simp [hRx]
      · simp [play_ne _ (fun h' => hi (hf h')), hi]
    rw [this, card_insert_of_notMem (by simp [hv, hR])]
  · simp only [hc, ↓reduceIte, add_zero]
    congr 1; ext i
    by_cases hi : f i = v
    · subst hi; simp only [mem_filter, mem_univ, true_and, play_self, hv]
      push Not at hc
      exact ⟨fun h' => absurd h' (hc ⟨i, rfl⟩), fun h' => absurd h' hR⟩
    · simp [play_ne _ hi]

lemma u_inj : Function.Injective (u c : Fin 3 → Vx k h) := fun i j h' => by simpa using h'
lemma a_inj : Function.Injective (a c : Fin (k - 3) → Vx k h) := fun i j h' => by simpa using h'
lemma bb_inj : Function.Injective (bb c : Fin (k - 3) → Vx k h) := fun i j h' => by simpa using h'

lemma n0U_play {v : Vx k h} (hv : p v = none) (x : Fin n) :
    n0U c c0 (play p v x) = n0U c c0 p + (if (∃ i, u c i = v) ∧ x = c0 then 1 else 0) := by
  classical
  unfold n0U
  have := icnt_play (u c) u_inj (fun o => o = some c0) (by simp) hv x
  simp only [Option.some.injEq] at this
  convert this using 2 <;> (try congr 1); ext; simp

lemma n1U_play {v : Vx k h} (hv : p v = none) (x : Fin n) :
    n1U c c0 (play p v x) = n1U c c0 p + (if (∃ i, u c i = v) ∧ x ≠ c0 then 1 else 0) := by
  classical
  unfold n1U
  have := icnt_play (u c) u_inj (fun o => o ≠ none ∧ o ≠ some c0) (by simp) hv x
  simp only [ne_eq, reduceCtorEq, not_false_eq_true, Option.some.injEq, true_and] at this
  convert this using 2

lemma nA_play {v : Vx k h} (hv : p v = none) (x : Fin n) :
    nA c (play p v x) = nA c p + (if ∃ i, a c i = v then 1 else 0) := by
  classical
  unfold nA
  have := icnt_play (a c) a_inj (fun o => o ≠ none) (by simp) hv x
  simp only [ne_eq, reduceCtorEq, not_false_eq_true, and_true] at this
  convert this using 2

lemma nB_play {v : Vx k h} (hv : p v = none) (x : Fin n) :
    nB c (play p v x) = nB c p + (if ∃ j, bb c j = v then 1 else 0) := by
  classical
  unfold nB
  have := icnt_play (bb c) bb_inj (fun o => o ≠ none) (by simp) hv x
  simp only [ne_eq, reduceCtorEq, not_false_eq_true, and_true] at this
  convert this using 2

/-- A move off `A ∪ B`, or on `A`/`B` with a color new to `A ∪ B`, does not change `cpB` except by
the new copy. -/
lemma cpB_play_off {v : Vx k h} (_hv : p v = none) (hA : ∀ i, v ≠ a c i) (hB : ∀ j, v ≠ bb c j)
    (x : Fin n) : cpB c (play p v x) = cpB c p := by
  classical
  unfold cpB
  congr 1; ext j
  simp only [mem_filter, mem_univ, true_and]
  rw [play_ne _ (fun h' => hB j h'.symm)]
  refine exists_congr (fun y => and_congr_right (fun _ => exists_congr (fun i => ?_)))
  rw [play_ne _ (fun h' => hA i h'.symm)]

lemma cpB_play_A_fresh {v : Vx k h} (hv : p v = none) {i0 : Fin (k - 3)} (hvi : v = a c i0)
    {x : Fin n} (hx : ∀ j, p (bb c j) ≠ some x) : cpB c (play p v x) = cpB c p := by
  classical
  subst hvi
  unfold cpB
  congr 1; ext j
  simp only [mem_filter, mem_univ, true_and]
  rw [play_ne _ (by simp)]
  constructor
  · rintro ⟨y, hy, i, hi⟩
    refine ⟨y, hy, i, ?_⟩
    by_cases hii : i = i0
    · subst hii; rw [play_self] at hi; cases hi; exact absurd hy (hx j)
    · rwa [play_ne _ (by simp [hii])] at hi
  · rintro ⟨y, hy, i, hi⟩
    refine ⟨y, hy, i, ?_⟩
    have : i ≠ i0 := by rintro rfl; rw [hv] at hi; cases hi
    rwa [play_ne _ (by simp [this])]

lemma cpB_play_B {v : Vx k h} (hv : p v = none) {j0 : Fin (k - 3)} (hvj : v = bb c j0) (x : Fin n) :
    cpB c (play p v x) = cpB c p + (if ∃ i, p (a c i) = some x then 1 else 0) := by
  classical
  subst hvj
  unfold cpB
  have hAeq : ∀ i, play p (bb c j0) x (a c i) = p (a c i) := fun i => play_ne _ (by simp)
  simp only [hAeq]
  by_cases hc : ∃ i, p (a c i) = some x
  · simp only [hc, ↓reduceIte]
    have : univ.filter (fun j => ∃ y, play p (bb c j0) x (bb c j) = some y ∧
        ∃ i, p (a c i) = some y) =
        insert j0 (univ.filter (fun j => ∃ y, p (bb c j) = some y ∧ ∃ i, p (a c i) = some y)) := by
      ext j; by_cases hj : j = j0
      · subst hj; simp [hc]
      · simp [play_ne _ (by simp [hj] : bb c j ≠ (bb c j0 : Vx k h)), hj]
    rw [this, card_insert_of_notMem (by simp [hv])]
  · simp only [hc, ↓reduceIte, add_zero]
    congr 1; ext j; by_cases hj : j = j0
    · subst hj; simp only [mem_filter, mem_univ, true_and, play_self, hv]
      constructor
      · rintro ⟨y, hy, hy'⟩; cases hy; exact absurd hy' hc
      · rintro ⟨y, hy, -⟩; cases hy
    · simp [play_ne _ (by simp [hj] : bb c j ≠ (bb c j0 : Vx k h))]


lemma NoDev.bobU {e : ℕ} (N : NoDev c c0 p e) {i : Fin 3} (hv : p (u c i) = none) :
    NoDev c c0 (play p (u c i) c0) (e + 1) := by
  have hAe : ∀ i', play p (u c i) c0 (a c i') = p (a c i') := fun i' => play_ne _ (by simp)
  have hBe : ∀ j, play p (u c i) c0 (bb c j) = p (bb c j) := fun j => play_ne _ (by simp)
  have hUe : ∀ j y, play p (u c i) c0 (u c j) = some y → y = c0 ∨ p (u c j) = some y := by
    intro j y h'; rcases play_some_cases h' with ⟨-, rfl⟩ | h2
    · exact Or.inl rfl
    · exact Or.inr h2
  refine ⟨fun i' y hy => ?_, fun j y hy => ?_, ?_, ?_⟩
  · rw [hAe] at hy
    obtain ⟨h1, h2⟩ := N.hA i' y hy
    refine ⟨h1, fun j h3 => ?_⟩
    rcases hUe j y h3 with h4 | h4
    · exact h1 h4
    · exact h2 j h4
  · rw [hBe] at hy
    obtain ⟨h1, h2⟩ := N.hB j y hy
    refine ⟨h1, fun j' h3 => ?_⟩
    rcases hUe j' y h3 with h4 | h4
    · exact h1 h4
    · exact h2 j' h4
  · rw [n0U_play hv, n1U_play hv, nA_play hv, nB_play hv,
      cpB_play_off hv (by simp) (by simp)]
    simp only [exists_apply_eq_apply, true_and, ne_eq, not_true_eq_false, and_false, ↓reduceIte,
      add_zero]
    have h1 : ¬ ∃ i', a c i' = (u c i : Vx k h) := by simp
    have h2 : ¬ ∃ j, bb c j = (u c i : Vx k h) := by simp
    simp only [h1, h2, ↓reduceIte, add_zero]
    have := N.heq; omega
  · rw [nB_play hv, cpB_play_off hv (by simp) (by simp)]
    have h2 : ¬ ∃ j, bb c j = (u c i : Vx k h) := by simp
    simp only [h2, ↓reduceIte, add_zero]; exact N.hcp

lemma NoDev.bobCopy {e : ℕ} (N : NoDev c c0 p e) {j0 : Fin (k - 3)} (hv : p (bb c j0) = none)
    {i0 : Fin (k - 3)} {x : Fin n} (hx : p (a c i0) = some x) :
    NoDev c c0 (play p (bb c j0) x) (e + 1) := by
  have hAe : ∀ i', play p (bb c j0) x (a c i') = p (a c i') := fun i' => play_ne _ (by simp)
  have hUe : ∀ j, play p (bb c j0) x (u c j) = p (u c j) := fun j => play_ne _ (by simp)
  refine ⟨fun i' y hy => ?_, fun j y hy => ?_, ?_, ?_⟩
  · rw [hAe] at hy; simp only [hUe]; exact N.hA i' y hy
  · simp only [hUe]
    rcases play_some_cases hy with ⟨-, rfl⟩ | h2
    · exact N.hA i0 y hx
    · exact N.hB j y h2
  · rw [n0U_play hv, n1U_play hv, nA_play hv, nB_play hv, cpB_play_B hv rfl]
    have h1 : ¬ ∃ i', u c i' = (bb c j0 : Vx k h) := by simp
    have h2 : ¬ ∃ i', a c i' = (bb c j0 : Vx k h) := by simp
    have h3 : ∃ i, p (a c i) = some x := ⟨i0, hx⟩
    simp only [h1, h2, h3, false_and, exists_apply_eq_apply, ↓reduceIte, add_zero]
    have := N.heq; have := N.hcp; omega
  · rw [nB_play hv, cpB_play_B hv rfl]
    have h3 : ∃ i, p (a c i) = some x := ⟨i0, hx⟩
    simp only [h3, exists_apply_eq_apply, ↓reduceIte]
    have := N.hcp; omega

lemma NoDev.alice {e : ℕ} (N : NoDev c c0 p (e + 1)) {w : Vx k h} (hw : IsCtrl c w)
    (hwb : w ≠ b c) (hn : p w = none) {y : Fin n} (hy0 : y ≠ c0) (hyc : ¬ CtrlColor c p y) :
    NoDev c c0 (play p w y) e := by
  have notc : ∀ v, IsCtrl c v → p v ≠ some y := fun v hv h' => hyc ⟨v, hv, h'⟩
  have back : ∀ v z, play p w y v = some z → p v = some z ∨ (v = w ∧ z = y) := by
    intro v z h'; rcases play_some_cases h' with h2 | h2
    · exact Or.inr h2
    · exact Or.inl h2
  refine ⟨fun i z hz => ?_, fun j z hz => ?_, ?_, ?_⟩
  · rcases back _ _ hz with h1 | ⟨rfl, rfl⟩
    · obtain ⟨h2, h3⟩ := N.hA i z h1
      refine ⟨h2, fun j h4 => ?_⟩
      rcases back _ _ h4 with h5 | ⟨-, rfl⟩
      · exact h3 j h5
      · exact notc _ (by simp) h1
    · refine ⟨hy0, fun j h4 => ?_⟩
      rcases back _ _ h4 with h5 | ⟨h6, -⟩
      · exact notc _ (by simp) h5
      · simp at h6
  · rcases back _ _ hz with h1 | ⟨rfl, rfl⟩
    · obtain ⟨h2, h3⟩ := N.hB j z h1
      refine ⟨h2, fun j' h4 => ?_⟩
      rcases back _ _ h4 with h5 | ⟨-, rfl⟩
      · exact h3 j' h5
      · exact notc _ (by simp) h1
    · refine ⟨hy0, fun j' h4 => ?_⟩
      rcases back _ _ h4 with h5 | ⟨h6, -⟩
      · exact notc _ (by simp) h5
      · simp at h6
  all_goals
    have hcases : (∃ i, w = u c i) ∨ (∃ i, w = a c i) ∨ (∃ j, w = bb c j) := by
      cases w <;> simp_all [IsCtrl]
    have heq := N.heq
    have hcp := N.hcp
    rcases hcases with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨j, rfl⟩
    · try rw [n0U_play hn, n1U_play hn, nA_play hn]
      rw [nB_play hn, cpB_play_off hn (by simp) (by simp)]
      have h1 : ¬ ∃ i', a c i' = (u c i : Vx k h) := by simp
      have h2 : ¬ ∃ j, bb c j = (u c i : Vx k h) := by simp
      simp only [h1, h2, hy0, exists_apply_eq_apply, true_and, and_false, ne_eq, not_false_eq_true,
        ↓reduceIte, add_zero]
      omega
    · try rw [n0U_play hn, n1U_play hn, nA_play hn]
      rw [nB_play hn,
        cpB_play_A_fresh hn rfl (fun j => notc _ (by simp))]
      have h1 : ¬ ∃ i', u c i' = (a c i : Vx k h) := by simp
      have h2 : ¬ ∃ j, bb c j = (a c i : Vx k h) := by simp
      simp only [h1, h2, false_and, exists_apply_eq_apply, ↓reduceIte, add_zero]
      omega
    · try rw [n0U_play hn, n1U_play hn, nA_play hn]
      rw [nB_play hn, cpB_play_B hn rfl]
      have h1 : ¬ ∃ i', u c i' = (bb c j : Vx k h) := by simp
      have h2 : ¬ ∃ i', a c i' = (bb c j : Vx k h) := by simp
      have h3 : ¬ ∃ i, p (a c i) = some y := fun ⟨i, hi⟩ => notc _ (by simp) hi
      simp only [h1, h2, h3, false_and, exists_apply_eq_apply, ↓reduceIte, add_zero]
      omega

end ZhuColoringGame
end

-- BobCtrl
section
/-!
# The control phase (Section 3.1)

Bob colors controls until all `2k - 2` of them are colored, following the three rules of
Section 3.1.  The potential `2 Kc + Oc + 2 d ≤ Cc + 2 r` (with ghost flags `d` for an Alice
deviation on the controls and `r` for Bob's single possibly new color in rule 1) yields the two
bounds needed by `ctrl_end_win`.
-/


namespace ZhuColoringGame

open Vx LPos Finset

variable {k h n : ℕ}

section counts
variable {c : Fin 3} {c0 : Fin n} {p : Pos (Vx k h) n}

lemma cnt_zero {P : Vx k h → Prop} (h0 : cnt P p = 0) {v : Vx k h} (hv : P v) : p v = none := by
  classical
  by_contra hne
  have hpos : 0 < cnt P p := by
    unfold cnt; exact Finset.card_pos.mpr ⟨v, by simp [hv, hne]⟩
  omega

lemma nU_sum : n0U c c0 p + n1U c c0 p =
    (univ.filter (fun i : Fin 3 => p (u c i) ≠ none)).card := by
  classical
  unfold n0U n1U
  rw [← card_union_of_disjoint]
  · congr 1; ext i; simp only [mem_union, mem_filter, mem_univ, true_and]
    constructor
    · rintro (h' | ⟨h', -⟩)
      · rw [h']; simp
      · exact h'
    · intro h'; by_cases h2 : p (u c i) = some c0
      · exact Or.inl h2
      · exact Or.inr ⟨h', h2⟩
  · rw [disjoint_left]; intro i h1 h2
    simp only [mem_filter, mem_univ, true_and] at h1 h2
    exact h2.2 h1

lemma nU_le_two (hb : ∃ i, p (u c i) = none) : n0U c c0 p + n1U c c0 p ≤ 2 := by
  classical
  rw [nU_sum]
  obtain ⟨i, hi⟩ := hb
  have : (univ.filter (fun i : Fin 3 => p (u c i) ≠ none)).card < (univ : Finset (Fin 3)).card :=
    card_lt_card ⟨subset_univ _, fun h' => by have := h' (mem_univ i); simp [hi] at this⟩
  simp only [card_univ, Fintype.card_fin] at this
  omega

lemma nU_eq_three (hf : ∀ i, p (u c i) ≠ none) : n0U c c0 p + n1U c c0 p = 3 := by
  classical
  rw [nU_sum, filter_true_of_mem (fun i _ => hf i)]; simp

lemma n0U_play_u {i : Fin 3} (hv : p (u c i) = none) :
    n0U c c0 (play p (u c i) c0) = n0U c c0 p + 1 := by
  rw [n0U_play hv]; simp

lemma n1U_play_u {i : Fin 3} (hv : p (u c i) = none) :
    n1U c c0 (play p (u c i) c0) = n1U c c0 p := by
  rw [n1U_play hv]; simp

lemma n0U_play_off {v : Vx k h} (hv : p v = none) (hu : ∀ i, v ≠ u c i) (x : Fin n) :
    n0U c c0 (play p v x) = n0U c c0 p := by
  have : ¬ ∃ i, u c i = v := fun ⟨i, hi⟩ => hu i hi.symm
  rw [n0U_play hv]; simp [this]

lemma n1U_play_off {v : Vx k h} (hv : p v = none) (hu : ∀ i, v ≠ u c i) (x : Fin n) :
    n1U c c0 (play p v x) = n1U c c0 p := by
  have : ¬ ∃ i, u c i = v := fun ⟨i, hi⟩ => hu i hi.symm
  rw [n1U_play hv]; simp [this]

lemma exists_blank_bb (hlt : nB c p < k - 3) : ∃ j, p (bb c j) = none := by
  classical
  by_contra hall
  have hall' : ∀ j, p (bb c j) ≠ none := fun j h' => hall ⟨j, h'⟩
  unfold nB at hlt
  rw [filter_true_of_mem (fun j _ => hall' j)] at hlt
  simp at hlt

lemma nA_le : nA c p ≤ k - 3 := by
  classical
  unfold nA; exact (card_le_univ _).trans (by simp)

lemma exists_A_colored (h1 : 1 ≤ nA c p) : ∃ i x, p (a c i) = some x := by
  classical
  unfold nA at h1
  obtain ⟨i, hi⟩ := card_pos.mp h1
  simp only [mem_filter, mem_univ, true_and] at hi
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp hi
  exact ⟨i, x, hx⟩

lemma nB_le_cpB (hall : ∀ j y, p (bb c j) = some y → ∃ i, p (a c i) = some y) :
    nB c p ≤ cpB c p := by
  classical
  unfold nB cpB
  apply card_le_card
  intro j hj
  simp only [mem_filter, mem_univ, true_and] at hj ⊢
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp hj
  exact ⟨y, hy, hall j y hy⟩

lemma uok_of (h1 : n1U c c0 p ≤ 1) (h2 : n1U c c0 p ≤ n0U c c0 p) : UOk c c0 p := by
  classical
  refine ⟨fun i j hi1 hi2 hj1 hj2 => ?_, fun ⟨i, hi1, hi2⟩ => ?_⟩
  · unfold n1U at h1
    exact card_le_one.mp h1 i (by simp [hi1, hi2]) j (by simp [hj1, hj2])
  · have : 1 ≤ n1U c c0 p := by unfold n1U; exact card_pos.mpr ⟨i, by simp [hi1, hi2]⟩
    have h3 : 0 < n0U c c0 p := by omega
    unfold n0U at h3
    obtain ⟨j, hj⟩ := card_pos.mp h3
    exact ⟨j, by simpa using hj⟩

lemma cnt_eq_zero_of {P : Vx k h → Prop} (hP : ∀ v, P v → p v = none) : cnt P p = 0 := by
  classical
  unfold cnt
  rw [card_eq_zero]
  ext v
  simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_and, not_not]
  exact hP v

lemma Kc_pos {f : Fin n} (hb : p (b c) = some f) (hf : f ≠ c0) : 1 ≤ Kc c c0 p := by
  classical
  unfold Kc
  exact card_pos.mpr ⟨f, by simp only [mem_filter, mem_univ, true_and]; exact ⟨hf, b c, by simp, hb⟩⟩

end counts

/-- The invariant at Bob's turns of the control phase. -/
structure CtrlInv (c : Fin 3) (c0 : Fin n) (p : Pos (Vx k h) n) (r d : ℕ) : Prop where
  proper : Proper (Gr k h) p
  hz : p z = some c0
  par : Even (blanks (Fset k h c) p)
  hU1 : n1U c c0 p ≤ 1
  hU2 : n1U c c0 p ≤ n0U c c0 p
  hr : r ≤ 1
  hd : d ≤ 1
  phi : 2 * Kc c c0 p + Oc c p + 2 * d ≤ Cc c p + 2 * r
  hr1 : r = 1 → d = 1 ∨ 1 ≤ Oc c p
  hr2 : r = 1 → p (b c) ≠ none
  hnd : d = 0 → Oc c p = 0 → p (b c) = none → NoDev c c0 p 0

/-- The invariant at Alice's turns of the control phase. -/
structure AftInv (c : Fin 3) (c0 : Fin n) (p : Pos (Vx k h) n) (r d : ℕ) : Prop where
  proper : Proper (Gr k h) p
  hz : p z = some c0
  par : ¬ Even (blanks (Fset k h c) p)
  hU1 : n1U c c0 p ≤ 1
  hU2 : n1U c c0 p ≤ n0U c c0 p
  hU3 : (∃ i, p (u c i) = none) → n1U c c0 p + 1 ≤ n0U c c0 p
  hr : r ≤ 1
  hd : d ≤ 1
  phi : 2 * Kc c c0 p + Oc c p + 2 * d + 1 ≤ Cc c p + 2 * r
  hr1 : r = 1 → d = 1 ∨ 1 ≤ Oc c p
  hr2 : r = 1 → p (b c) ≠ none
  hnd : d = 0 → Oc c p = 0 → p (b c) = none → NoDev c c0 p 1

variable {c : Fin 3} {c0 : Fin n} {p q : Pos (Vx k h) n} {r d : ℕ}

/-- Any Alice move in the copy restores the invariant (with an updated deviation flag). -/
lemma AftInv.alice (A : AftInv c c0 q r d) {w : Vx k h} (hw : w ∈ Fset k h c) {y : Fin n}
    (hl : Legal (Gr k h) q w y) : ∃ d', CtrlInv c c0 (play q w y) r d' := by
  classical
  have hn := hl.1
  have hzw : z ≠ w := by rintro rfl; exact not_mem_Fset_z hw
  have hCc := cnt_play (IsCtrl c) hn y
  have hOc := cnt_play (fun v => v ∈ Fset k h c ∧ ¬ IsCtrl c v) hn y
  have hU : n1U c c0 (play q w y) ≤ 1 ∧ n1U c c0 (play q w y) ≤ n0U c c0 (play q w y) := by
    rw [n0U_play hn, n1U_play hn]
    by_cases hwu : ∃ i, u c i = w
    · obtain ⟨i, rfl⟩ := hwu
      have h3 := A.hU3 ⟨i, hn⟩
      have h4 := nU_le_two (c0 := c0) (⟨i, hn⟩ : ∃ i', q (u c i') = none)
      split_ifs <;> omega
    · simp only [hwu, false_and, ↓reduceIte, add_zero]; exact ⟨A.hU1, A.hU2⟩
  have common : ∀ d', d' ≤ 1 →
      2 * Kc c c0 (play q w y) + Oc c (play q w y) + 2 * d' ≤ Cc c (play q w y) + 2 * r →
      (r = 1 → d' = 1 ∨ 1 ≤ Oc c (play q w y)) →
      (d' = 0 → Oc c (play q w y) = 0 → play q w y (b c) = none →
        NoDev c c0 (play q w y) 0) → CtrlInv c c0 (play q w y) r d' :=
    fun d' hd' hphi hr1 hnd =>
      ⟨A.proper.play hl, by rw [play_ne _ hzw]; exact A.hz, Odd.blanks_play hw hn A.par, hU.1, hU.2,
        A.hr, hd', hphi, hr1, fun h' => play_ne_none (A.hr2 h'), hnd⟩
  have hphi := A.phi
  by_cases hc : IsCtrl c w
  · have hOc' : Oc c (play q w y) = Oc c q := by simp only [hc, not_true_eq_false, and_false, ↓reduceIte, add_zero] at hOc; exact hOc
    have hCc' : Cc c (play q w y) = Cc c q + 1 := by simp only [hc, ↓reduceIte] at hCc; exact hCc
    by_cases hf : y ≠ c0 ∧ ¬ CtrlColor c q y
    · refine ⟨d, common d A.hd ?_ ?_ ?_⟩
      · have := Kc_play_le (c := c) (c0 := c0) q w y; omega
      · rw [hOc']; exact A.hr1
      · intro hd0 hO0 hbn
        rw [hOc'] at hO0
        obtain ⟨hwb, hbq⟩ := play_eq_none.mp hbn
        exact (A.hnd hd0 hO0 hbq).alice hc (Ne.symm hwb) hn hf.1 hf.2
    · have hy : y = c0 ∨ CtrlColor c q y := by
        rcases not_and_or.mp hf with h' | h'
        · exact Or.inl (not_not.mp h')
        · exact Or.inr (not_not.mp h')
      refine ⟨1, common 1 le_rfl ?_ ?_ ?_⟩
      · have := Kc_play_same (c := c) (c0 := c0) q w hy; omega
      · intro _; left; rfl
      · intro h'; exact absurd h' one_ne_zero
  · have hOc' : Oc c (play q w y) = Oc c q + 1 := by simp only [hc, hw, not_false_eq_true, and_self, ↓reduceIte] at hOc; exact hOc
    have hCc' : Cc c (play q w y) = Cc c q := by simp only [hc, ↓reduceIte, add_zero] at hCc; exact hCc
    refine ⟨d, common d A.hd ?_ ?_ ?_⟩
    · have := Kc_play_nonctrl (c0 := c0) q hc y; omega
    · intro _; right; omega
    · intro _ h0; omega

/-- Packaging a Bob control move. -/
lemma aft_of (I : CtrlInv c c0 p r d) {v : Vx k h} (hv : IsCtrl c v) {x : Fin n}
    (hl : Legal (Gr k h) p v x) {r' : ℕ} (hr' : r' ≤ 1)
    (hK : Kc c c0 (play p v x) + r ≤ Kc c c0 p + r')
    (hU : n1U c c0 (play p v x) ≤ 1 ∧ n1U c c0 (play p v x) ≤ n0U c c0 (play p v x) ∧
      ((∃ i, play p v x (u c i) = none) → n1U c c0 (play p v x) + 1 ≤ n0U c c0 (play p v x)))
    (hr1 : r' = 1 → d = 1 ∨ 1 ≤ Oc c p) (hr2 : r' = 1 → play p v x (b c) ≠ none)
    (hnd : d = 0 → Oc c p = 0 → play p v x (b c) = none → NoDev c c0 (play p v x) 1) :
    AftInv c c0 (play p v x) r' d := by
  classical
  have hCc : Cc c (play p v x) = Cc c p + 1 := by
    have := cnt_play (IsCtrl c) hl.1 x; simp only [hv, ↓reduceIte] at this; exact this
  have hOc : Oc c (play p v x) = Oc c p := by
    have := cnt_play (fun w => w ∈ Fset k h c ∧ ¬ IsCtrl c w) hl.1 x
    simp only [hv, not_true_eq_false, and_false, ↓reduceIte, add_zero] at this; exact this
  have hzv : z ≠ v := by rintro rfl; exact not_isCtrl_z hv
  refine ⟨I.proper.play hl, by rw [play_ne _ hzv]; exact I.hz,
    Even.blanks_play (isCtrl_inF hv) hl.1 I.par, hU.1, hU.2.1, hU.2.2, hr', I.hd, ?_, ?_, hr2, ?_⟩
  · rw [hCc, hOc]; have := I.phi; omega
  · rw [hOc]; exact hr1
  · rw [hOc]; exact hnd

/-- **Bob's control move** (rules of Section 3.1). -/
theorem CtrlInv.bob (I : CtrlInv c c0 p r d) (hbl : ∃ v, IsCtrl c v ∧ p v = none) :
    BlockedIn (Gr k h) (Fset k h c) p ∨
      ∃ v x r', IsCtrl c v ∧ Legal (Gr k h) p v x ∧ AftInv c c0 (play p v x) r' d := by
  classical
  by_cases hUb : ∃ i, p (u c i) = none
  · -- a blank vertex of `U` gets the hub color
    obtain ⟨i, hi⟩ := hUb
    have hl : Legal (Gr k h) p (u c i) c0 :=
      ⟨hi, fun w hw => isW_ne_hub I.proper I.hz (adj_u.mp hw)⟩
    refine Or.inr ⟨u c i, c0, r, by simp, hl, aft_of I (by simp) hl I.hr ?_ ?_ I.hr1 ?_ ?_⟩
    · have := Kc_play_same (c := c) (c0 := c0) p (u c i) (x := c0) (Or.inl rfl); omega
    · rw [n0U_play_u hi, n1U_play_u hi]
      have := I.hU1; have := I.hU2
      exact ⟨by omega, by omega, fun _ => by omega⟩
    · intro h'; exact play_ne_none (I.hr2 h')
    · intro hd0 hO0 hbn
      have hbp : p (b c) = none := by rwa [play_ne _ (by simp)] at hbn
      exact (I.hnd hd0 hO0 hbp).bobU hi
  have hUf : ∀ i, p (u c i) ≠ none := fun i h' => hUb ⟨i, h'⟩
  have hUoff : ∀ v x, p v = none → (∀ i, v ≠ u c i) →
      n1U c c0 (play p v x) ≤ 1 ∧ n1U c c0 (play p v x) ≤ n0U c c0 (play p v x) ∧
      ((∃ i, play p v x (u c i) = none) →
        n1U c c0 (play p v x) + 1 ≤ n0U c c0 (play p v x)) := by
    intro v x hv hvu
    rw [n0U_play_off hv hvu, n1U_play_off hv hvu]
    exact ⟨I.hU1, I.hU2, fun ⟨i, hi⟩ => absurd (play_eq_none.mp hi).2 (hUf i)⟩
  by_cases hbc : p (b c) = none
  · have hr0 : r = 0 := by
      have := I.hr
      by_contra h'
      exact I.hr2 (by omega) hbc
    by_cases hdev : d = 1 ∨ 1 ≤ Oc c p
    · -- rule 1
      by_cases hB : BlockedIn (Gr k h) (Fset k h c) p
      · exact Or.inl hB
      obtain ⟨x, hl⟩ := exists_legal_of_not_blocked hB (isCtrl_inF (by simp : IsCtrl c (b c))) hbc
      refine Or.inr ⟨b c, x, 1, by simp, hl,
        aft_of I (by simp) hl le_rfl ?_ (hUoff _ x hbc (by simp)) (fun _ => hdev)
          (fun _ => by simp) (fun _ _ h' => by simp at h')⟩
      have := Kc_play_le (c := c) (c0 := c0) p (b c) x; omega
    have hd0 : d = 0 := by have := I.hd; omega
    have hO0 : Oc c p = 0 := by omega
    have N := I.hnd hd0 hO0 hbc
    have hcore : ∀ t w hw q, LPos.IsCore q → p (lf c t w hw q) = none :=
      fun t w hw q hq => cnt_zero hO0 (P := fun v => v ∈ Fset k h c ∧ ¬ IsCtrl c v)
        ⟨by simp, by simp⟩
    by_cases hC2 : ∃ j y, p (bb c j) = some y ∧ ∀ i, p (a c i) ≠ some y
    · -- rule 2
      obtain ⟨j, y, hy, hyA⟩ := hC2
      have hl : Legal (Gr k h) p (b c) y := by
        refine ⟨hbc, fun w hw => ?_⟩
        rcases adj_b.mp hw with rfl | ⟨j', rfl⟩ | ⟨i, rfl⟩ | ⟨t, w', hw', q, hq, rfl⟩
        · rw [I.hz]; exact fun h' => (N.hB j y hy).1 (Option.some.inj h').symm
        · exact (N.hB j y hy).2 j'
        · exact hyA i
        · rw [hcore t w' hw' q hq]; simp
      refine Or.inr ⟨b c, y, r, by simp, hl, aft_of I (by simp) hl I.hr ?_
        (hUoff _ y hbc (by simp)) I.hr1 (fun h' => absurd h' (by omega))
        (fun _ _ h' => by simp at h')⟩
      have := Kc_play_same (c := c) (c0 := c0) p (b c) (x := y) (Or.inr ⟨bb c j, by simp, hy⟩)
      omega
    · -- rule 3
      have hall : ∀ j y, p (bb c j) = some y → ∃ i, p (a c i) = some y := fun j y hy => by
        by_contra h'
        exact hC2 ⟨j, y, hy, fun i hi => h' ⟨i, hi⟩⟩
      have h1 := nB_le_cpB hall
      have h2 := N.hcp
      have h3 := N.heq
      have h4 := nU_eq_three (c0 := c0) hUf
      have h5 := I.hU1
      have h6 := nA_le (c := c) (p := p)
      have hA1 : 1 ≤ nA c p := by omega
      have hB1 : nB c p < k - 3 := by omega
      obtain ⟨i, x, hx⟩ := exists_A_colored hA1
      obtain ⟨j, hj⟩ := exists_blank_bb hB1
      have hl : Legal (Gr k h) p (bb c j) x := by
        refine ⟨hj, fun w hw => ?_⟩
        rcases adj_bb.mp hw with rfl | ⟨j', rfl⟩ | ⟨t, w', hw', q, hq, rfl⟩
        · rw [I.hz]; exact fun h' => (N.hA i x hx).1 (Option.some.inj h').symm
        · exact (N.hA i x hx).2 j'
        · rw [hcore t w' hw' q hq]; simp
      refine Or.inr ⟨bb c j, x, r, by simp, hl, aft_of I (by simp) hl I.hr ?_
        (hUoff _ x hj (by simp)) I.hr1 (fun h' => absurd h' (by omega))
        (fun _ _ _ => N.bobCopy hj hx)⟩
      have := Kc_play_same (c := c) (c0 := c0) p (bb c j) (x := x) (Or.inr ⟨a c i, by simp, hx⟩)
      omega
  · obtain ⟨ff, hff⟩ := Option.ne_none_iff_exists'.mp hbc
    by_cases hAb : ∃ i, p (a c i) = none
    · obtain ⟨i, hi⟩ := hAb
      have hW : ∀ w, (Gr k h).Adj (a c i) w → IsW c w := by
        intro w hw
        rcases adj_a.mp hw with rfl | ⟨t, w', hw', q, hq, rfl⟩
        · simp
        · exact ⟨rfl, hq⟩
      have hl : Legal (Gr k h) p (a c i) c0 :=
        ⟨hi, fun w hw => isW_ne_hub I.proper I.hz (hW w hw)⟩
      refine Or.inr ⟨a c i, c0, r, by simp, hl, aft_of I (by simp) hl I.hr ?_
        (hUoff _ c0 hi (by simp)) I.hr1 (fun h' => play_ne_none (I.hr2 h'))
        (fun _ _ h' => absurd h' (play_ne_none hbc))⟩
      have := Kc_play_same (c := c) (c0 := c0) p (a c i) (x := c0) (Or.inl rfl); omega
    · obtain ⟨j, hj⟩ : ∃ j, p (bb c j) = none := by
        obtain ⟨v, hv, hvn⟩ := hbl
        cases v with
        | u c' i => simp only [isCtrl_u] at hv; subst hv; exact absurd hvn (hUf i)
        | a c' i => simp only [isCtrl_a] at hv; subst hv; exact absurd ⟨i, hvn⟩ hAb
        | bb c' j => simp only [isCtrl_bb] at hv; subst hv; exact ⟨j, hvn⟩
        | b c' => simp only [isCtrl_b] at hv; subst hv; exact absurd hvn hbc
        | _ => exact absurd hv id
      have hl : Legal (Gr k h) p (bb c j) ff := legal_color_b I.proper hff (by simp) (by simp) hj
      refine Or.inr ⟨bb c j, ff, r, by simp, hl, aft_of I (by simp) hl I.hr ?_
        (hUoff _ ff hj (by simp)) I.hr1 (fun h' => play_ne_none (I.hr2 h'))
        (fun _ _ h' => absurd h' (play_ne_none hbc))⟩
      have := Kc_play_same (c := c) (c0 := c0) p (bb c j) (x := ff) (Or.inr ⟨b c, by simp, hff⟩)
      omega

/-- **Section 3.1.** From the control-phase invariant Bob wins the game restricted to the copy. -/
theorem ctrl_win (hk : 6 ≤ k) (hnk : k + 1 ≤ n) (hnh : n ≤ h + 4) :
    ∀ N (p : Pos (Vx k h) n) r d, blanks (Fset k h c) p = N → CtrlInv c c0 p r d →
      BobWinsIn (Gr k h) (Fset k h c) false p := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro p r d hN I
  by_cases hall : ∀ v, IsCtrl c v → p v ≠ none
  · have hCc := Cc_le (by omega : 3 ≤ k) c p
    obtain ⟨f, hf⟩ := Option.ne_none_iff_exists'.mp (hall (b c) (by simp))
    have hf0 : f ≠ c0 := fun h' =>
      isW_ne_hub I.proper I.hz (c := c) (x := b c) (by simp) (h' ▸ hf)
    have hK1 := Kc_pos hf hf0
    have hphi := I.phi
    have hd := I.hd
    have hKO : Kc c c0 p ≤ k - 1 ∧ Oc c p ≤ 2 * k - 2 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp I.hr with h0 | h1
      · subst h0; omega
      · rcases I.hr1 h1 with h2 | h2 <;> subst h1 <;> omega
    exact ctrl_end_win hk hnk hnh I.proper I.hz I.par hall (uok_of I.hU1 I.hU2) hKO.1 hKO.2
  · have hbl : ∃ v, IsCtrl c v ∧ p v = none := by
      by_contra h'
      exact hall (fun v hv hn => h' ⟨v, hv, hn⟩)
    rcases I.bob hbl with hB | ⟨v, x, r', hv, hl, A⟩
    · exact BobWinsIn.blocked hB
    · refine BobWinsIn.bob v x (isCtrl_inF hv) hl (BobWinsIn.alice ?_ ?_)
      · intro hc; apply A.par; rw [blanks_eq_zero.mpr hc]; exact ⟨0, rfl⟩
      · intro w hw y hl'
        obtain ⟨d', I'⟩ := A.alice hw hl'
        refine ih _ ?_ _ _ _ rfl I'
        rw [← hN]
        exact lt_trans (blanks_play_lt hw hl'.1) (blanks_play_lt (isCtrl_inF hv) hl.1)

/-- **Section 3.1, start.** With the hub colored `c0` and the copy blank, Bob (to move) wins
the game restricted to the copy. -/
theorem ctrl_start (hk : 6 ≤ k) (hnk : k + 1 ≤ n) (hnh : n ≤ h + 4) (hp : Proper (Gr k h) p)
    (hz : p z = some c0) (hall : ∀ v ∈ Fset k h c, p v = none) :
    BobWinsIn (Gr k h) (Fset k h c) false p := by
  classical
  have hu : ∀ i, p (u c i) = none := fun i => hall _ (by simp)
  have ha : ∀ i, p (a c i) = none := fun i => hall _ (by simp)
  have hb' : ∀ j, p (bb c j) = none := fun j => hall _ (by simp)
  have e0 : n0U c c0 p = 0 := by simp [n0U, hu]
  have e1 : n1U c c0 p = 0 := by simp [n1U, hu]
  have eA : nA c p = 0 := by simp [nA, ha]
  have eB : nB c p = 0 := by simp [nB, hb']
  have eP : cpB c p = 0 := by simp [cpB, hb']
  have eC : Cc c p = 0 := cnt_eq_zero_of (fun v hv => hall v (isCtrl_inF hv))
  have eO : Oc c p = 0 := cnt_eq_zero_of (fun v hv => hall v hv.1)
  have eK : Kc c c0 p = 0 := by
    unfold Kc; rw [card_eq_zero]
    ext x
    simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_and]
    rintro - ⟨w, hw, hwx⟩; rw [hall w (isCtrl_inF hw)] at hwx; cases hwx
  have hND : NoDev c c0 p 0 := by
    refine ⟨fun i x hx => ?_, fun j x hx => ?_, by omega, by omega⟩
    · rw [ha i] at hx; cases hx
    · rw [hb' j] at hx; cases hx
  exact ctrl_win hk hnk hnh _ p 0 0 rfl
    ⟨hp, hz, by rw [blanks_of_all_blank hall]; exact even_Fset c, by omega, by omega, by omega,
      by omega, by omega, fun h' => absurd h' (by omega), fun h' => absurd h' (by omega),
      fun _ _ _ => hND⟩

end ZhuColoringGame
end

-- BobMain
section
/-!
# Section 5, Bob's half: with `ℓ` colors, `k < ℓ ≤ h + 4`, Bob wins on `G`
-/


namespace ZhuColoringGame

open Vx LPos

variable {k h n : ℕ}

lemma blanks_drop_z {R : Set (Vx k h)} {p : Pos (Vx k h) n} (hz : p z ≠ none) :
    blanks R p = blanks (R \ {z}) p := by
  unfold blanks; congr 1; ext v
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by rintro rfl; exact hz h2⟩, h2⟩
  · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩

/-- Bob, to move, wins the whole game once the hub is colored, a copy of `F` is blank and the
exterior blanks are even in number. -/
theorem bob_from (hk : 6 ≤ k) (hnk : k + 1 ≤ n) (hnh : n ≤ h + 4) {c : Fin 3} {c0 : Fin n}
    {p : Pos (Vx k h) n} (hp : Proper (Gr k h) p) (hz : p z = some c0)
    (hall : ∀ v ∈ Fset k h c, p v = none)
    (hev : Even (blanks ((Set.univ \ Fset k h c) \ {z}) p)) :
    BobWinsIn (Gr k h) Set.univ false p := by
  have hE : NoBlankEdge (Gr k h) (Fset k h c) (Set.univ \ Fset k h c) p := by
    intro x hx _ y hy hyn hxy
    rcases nbr_of_inF hx hxy with h' | rfl
    · exact hy.2 h'
    · rw [hz] at hyn; cases hyn
  refine (bobWinsIn_pair (Set.subset_univ _) p hE).1 (ctrl_start hk hnk hnh hp hz hall) ?_
  rwa [blanks_drop_z (by rw [hz]; simp)]

/-- Two vertices leave some copy of `F` untouched. -/
lemma exists_free_copy (v w : Vx k h) : ∃ c : Fin 3, v ∉ Fset k h c ∧ w ∉ Fset k h c := by
  by_contra hcon
  have H : ∀ c : Fin 3, v ∈ Fset k h c ∨ w ∈ Fset k h c := by
    intro c; by_contra h'; exact hcon ⟨c, fun h1 => h' (Or.inl h1), fun h2 => h' (Or.inr h2)⟩
  rcases H 0 with h0 | h0 <;> rcases H 1 with h1 | h1 <;> rcases H 2 with h2 | h2 <;>
    first
    | exact absurd (inF_unique h0 h1) (by decide)
    | exact absurd (inF_unique h0 h2) (by decide)
    | exact absurd (inF_unique h1 h2) (by decide)

/-- **Bob wins with `n` colors for `k < n ≤ h + 4`** (Sections 3, 4 and 5). -/
theorem bobWins_Gr (hk : 6 ≤ k) (hnk : k + 1 ≤ n) (hnh : n ≤ h + 4) : BobWins (Gr k h) n := by
  classical
  have hE0 : ∀ c : Fin 3,
      Even (blanks ((Set.univ \ Fset k h c) \ {z}) (fun _ : Vx k h => (none : Option (Fin n)))) :=
    fun c => by rw [blanks_of_all_blank (fun _ _ => rfl)]; exact even_compl_Fset c
  have hzE : ∀ c : Fin 3, (z : Vx k h) ∉ (Set.univ \ Fset k h c) \ {z} :=
    fun c h' => h'.2 rfl
  unfold BobWins
  refine BobWinsIn.alice (fun hc => hc (u 0 0) trivial rfl) (fun v _ a hl => ?_)
  by_cases hvz : v = z
  · -- Alice opened at the hub
    subst hvz
    refine bob_from hk hnk hnh (c := 0) (c0 := a) (proper_empty.play hl) (play_self _ _ _) ?_ ?_
    · intro w hw; rw [play_ne _ (by rintro rfl; exact not_mem_Fset_z hw)]
    · rw [blanks_play_not_mem (hzE 0)]; exact hE0 0
  · -- Bob colors the hub
    obtain ⟨x, hx⟩ : ∃ x : Fin n, x ≠ a := by
      obtain ⟨x, hx⟩ := exists_not_mem_of_card_lt (s := {a}) (by simp; omega)
      exact ⟨x, by simpa using hx⟩
    have hlz : Legal (Gr k h) (play (fun _ => none) v a) z x := by
      refine ⟨by rw [play_ne _ (Ne.symm hvz)], fun w hw => ?_⟩
      by_cases hwv : w = v
      · subst hwv; rw [play_self]; exact fun h' => hx (Option.some.inj h').symm
      · rw [play_ne _ hwv]; simp
    refine BobWinsIn.bob z x trivial hlz (BobWinsIn.alice (fun hc => ?_) (fun w _ y hl' => ?_))
    · obtain ⟨c, hc1, -⟩ := exists_free_copy v v
      have h1 : (u c 0 : Vx k h) ≠ z := by simp
      have h2 : (u c 0 : Vx k h) ≠ v := by rintro rfl; exact hc1 (by simp)
      exact hc (u c 0) trivial (by rw [play_ne _ h1, play_ne _ h2])
    · obtain ⟨c, hcv, hcw⟩ := exists_free_copy v w
      have hwz : w ≠ z := by rintro rfl; have := hl'.1; rw [play_self] at this; cases this
      have hp2 := ((proper_empty.play hl).play hlz).play hl'
      refine bob_from hk hnk hnh (c := c) (c0 := x) hp2 ?_ ?_ ?_
      · rw [play_ne _ (Ne.symm hwz), play_self]
      · intro t ht
        have h1 : t ≠ w := by rintro rfl; exact hcw ht
        have h2 : t ≠ z := by rintro rfl; exact not_mem_Fset_z ht
        have h3 : t ≠ v := by rintro rfl; exact hcv ht
        rw [play_ne _ h1, play_ne _ h2, play_ne _ h3]
      · have hvE : v ∈ (Set.univ \ Fset k h c) \ {z} := ⟨⟨trivial, hcv⟩, hvz⟩
        have hwE : w ∈ (Set.univ \ Fset k h c) \ {z} := ⟨⟨trivial, hcw⟩, hwz⟩
        have e1 := Even.blanks_play (a := a) hvE rfl (hE0 c)
        have e2 : ¬ Even (blanks ((Set.univ \ Fset k h c) \ {z})
            (play (play (fun _ => none) v a) z x)) := by
          rw [blanks_play_not_mem (hzE c)]; exact e1
        exact Odd.blanks_play hwE hl'.1 e2

end ZhuColoringGame
end

open OMA.S_wp_vertex_coloring_game
open ZhuColoringGame

namespace GameTransfer

variable {V : Type*} {G : SimpleGraph V} {n : ℕ}

lemma ready {p : Pos V n} : NoBlockedVertex G p ↔ ¬ BlockedIn G Set.univ p := by
  classical
  constructor
  · rintro h ⟨v, _, hv, all⟩
    obtain ⟨a, _, ha⟩ := h v hv
    obtain ⟨w, hw, he⟩ := all a
    exact ha w hw he
  · intro h v hv
    exact exists_legal_of_not_blocked h (Set.mem_univ v) hv

variable [DecidableEq V]

lemma fromZhu {b : Bool} {p : Pos V n} (h : AliceWinsIn G Set.univ b p) :
    AliceWinsFrom G n (if b then .alice else .bob) p := by
  induction h with
  | @done t p h =>
    refine .complete _ _ (fun v => ?_)
    exact Option.ne_none_iff_exists'.mp (h v (Set.mem_univ _))
  | alice v a h _ hl _ ih => exact .alice _ (ready.mpr h) v a hl ih
  | bob h _ ih => exact .bob _ (ready.mpr h) (fun v c hl => ih v (Set.mem_univ _) c hl)

lemma toZhu {t : Player} {p : Pos V n} (h : AliceWinsFrom G n t p) :
    AliceWinsIn G Set.univ (match t with | .alice => true | .bob => false) p := by
  induction h with
  | complete t p h =>
    refine .done (fun v _ => ?_)
    obtain ⟨a, ha⟩ := h v
    simp [ha]
  | alice p h v a hl _ ih => exact .alice v a (ready.mp h) (Set.mem_univ _) hl ih
  | bob p h _ ih => exact .bob (ready.mp h) (fun v _ c hl => ih v c hl)

-- Transport strategies along a change of vertex labels, including a universe lift.
lemma relabel {W : Type*} [DecidableEq W] {H : SimpleGraph W} (e : W ≃ V)
    (adj : ∀ x y, H.Adj x y ↔ G.Adj (e x) (e y))
    {t : Player} {p : Pos V n} (h : AliceWinsFrom G n t p) :
    AliceWinsFrom H n t (p ∘ e) := by
  have leg {q : Pos V n} {v : W} {a : Fin n} :
      LegalMove H (q ∘ e) v a ↔ LegalMove G q (e v) a := by
    constructor
    · rintro ⟨hv, hw⟩
      refine ⟨hv, fun w he => ?_⟩
      obtain ⟨w, rfl⟩ := e.surjective w
      exact hw w ((adj v w).mpr he)
    · rintro ⟨hv, hw⟩
      exact ⟨hv, fun w he => hw (e w) ((adj v w).mp he)⟩
  have ok {q : Pos V n} (hq : NoBlockedVertex G q) : NoBlockedVertex H (q ∘ e) := by
    intro v hv
    obtain ⟨a, ha⟩ := hq (e v) hv
    exact ⟨a, leg.mpr ha⟩
  have upd (q : Pos V n) (v : W) (a : Fin n) :
      Function.update q (e v) (some a) ∘ e = Function.update (q ∘ e) v (some a) := by
    funext w
    by_cases hw : w = v
    · subst w
      simp
    simp [hw, e.injective.ne hw]
  induction h with
  | complete t q hq => exact .complete _ _ (fun v => hq (e v))
  | alice q hq v a hl _ ih =>
    obtain ⟨w, rfl⟩ := e.surjective v
    rw [upd] at ih
    exact .alice _ (ok hq) w a (leg.mpr hl) ih
  | bob q hq _ ih =>
    refine .bob _ (ok hq) (fun v a hl => ?_)
    rw [← upd]
    exact ih (e v) a (leg.mp hl)

end GameTransfer

theorem OMA.disproof : ¬ (type_of% @OMA.S_wp_vertex_coloring_game.main) := by
  intro mono
  let G := Gr 6 3
  let H := G.comap (ULift.down : ULift (Vx 6 3) → Vx 6 3)
  have h6 : AliceWins G 6 := aliceWins_k (by decide)
  have a6 : AliceWinsFrom H 6 .alice (fun _ => none) :=
    GameTransfer.relabel Equiv.ulift (fun _ _ => Iff.rfl) (GameTransfer.fromZhu h6)
  have a7 := mono _ H 6 a6
  have h7 : AliceWins G 7 :=
    GameTransfer.toZhu (GameTransfer.relabel (H := G) Equiv.ulift.symm (fun _ _ => Iff.rfl) a7)
  exact (bobWins_iff_not_aliceWins 7).mp (bobWins_Gr (k := 6) (h := 3) (by decide) (by decide) (by decide)) h7
