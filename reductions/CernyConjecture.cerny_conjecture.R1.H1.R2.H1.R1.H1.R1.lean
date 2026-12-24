import OMAReductions.R_CernyConjecture_cerny_conjecture_R1_H1_R2_H1_R1
import Mathlib

/-!
# Transporting a missing state and a duplicate in the Černý conjecture

This refines the transitive permutation case in @absane's PR #291795, following
the extension approach used there (the circular case builds on @RiverMint78).
The argument here is combinatorial. It needs no circular letter.

A letter a omitting d and duplicating c induces an arrow x → g(x) whenever
g sends d to c and commutes with the permutation letters. To grow a set S
across this arrow, transport d to x by a permutation word of length < n.
That word transports c to g(x) at the same time. If x is outside S and g(x)
inside, prepending a increases the preimage by one. Thus a strongly connected
graph of such arrows gives the quadratic bound. Different arrows may use
different letters and maps. The residual case has a nontrivial cut with no
incoming arrow.
-/
-- Credit: @pankajarm

namespace OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R2_H1_R1_H1_R1

/-- In the permutation action each destination is reachable in fewer than n steps. -/
def H1 : Prop :=
  ∀ {α σ : Type} [Fintype σ] (M : DFA α σ),
    (∀ x y : σ, ∃ w : List α, (∀ a ∈ w, Function.Bijective (fun q => M.step q a)) ∧
      M.evalFrom x w = y) →
    ∀ x y : σ, ∃ w : List α, w.length < Fintype.card σ ∧
      (∀ a ∈ w, Function.Bijective (fun q => M.step q a)) ∧ M.evalFrom x w = y

/-- A missing output transported outside and an extra output transported inside give growth. -/
def H2 : Prop :=
  ∀ {α σ : Type} [Fintype σ] (M : DFA α σ) (a : α) (u d : σ) (w : List α) (S : Finset σ),
    Set.BijOn (fun q => M.step q a) {u}ᶜ {d}ᶜ →
    Function.Bijective (fun q => M.evalFrom q w) →
    M.evalFrom d w ∉ S → M.evalFrom (M.step u a) w ∈ S →
    ∃ T : Finset σ, S.card < T.card ∧ ∀ q ∈ T, M.evalFrom q (a :: w) ∈ S

/-- One initial collision and at most n−2 extensions suffice. -/
def H3 : Prop :=
  ∀ {α σ : Type} [Fintype σ] (M : DFA α σ), 2 ≤ Fintype.card σ → M.IsSynchronizing →
    (∀ S : Finset σ, 0 < S.card → S.card < Fintype.card σ →
      ∃ (w : List α) (T : Finset σ), w.length ≤ Fintype.card σ ∧
        S.card < T.card ∧ ∀ q ∈ T, M.evalFrom q w ∈ S) →
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card σ - 1)^2

/-- The remaining case has a proper nonempty set with no incoming arrow. -/
def H4 : Prop :=
  ∀ {α σ : Type} [Fintype σ] (M : DFA α σ),
    4 ≤ Fintype.card σ → M.IsSynchronizing →
    (∀ x y, ∃ w : List α, M.evalFrom x w = y) →
    (¬ ∀ x y : σ, ∃ w : List α, M.evalFrom x w = M.evalFrom y w ∧ w.length ≤ Fintype.card σ) →
    (¬ ∃ (a : α) (x y : σ), ∀ q, M.step q a = x ∨ M.step q a = y) →
    (¬ ∃ (_ : LinearOrder σ), ∀ a : α, Monotone (fun q => M.step q a)) →
    (∃ a : α, Function.Bijective (fun q => M.step q a)) →
    (¬ ∃ b : α, ∀ x y : σ, ∃ k : ℕ, (fun q => M.step q b)^[k] x = y) →
    (∀ x y : σ, ∃ w : List α, (∀ a ∈ w, Function.Bijective (fun q => M.step q a)) ∧
      M.evalFrom x w = y) →
    (∃ S : Finset σ, 0 < S.card ∧ S.card < Fintype.card σ ∧
      ∀ (a : α) (u d : σ) (g : σ → σ), Set.BijOn (fun q => M.step q a) {u}ᶜ {d}ᶜ →
        g d = M.step u a →
        (∀ b : α, Function.Bijective (fun q => M.step q b) →
          ∀ q, g (M.step q b) = M.step (g q) b) →
        ∀ x : σ, x ∉ S → g x ∉ S) →
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card σ - 1)^2

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R2_H1_R1.H1 := by
  intro reach grow expand tail α σ inst M hn hs hconn hpair hrank horder hperm hcirc ht
  classical
  by_cases ext : ∀ S : Finset σ, 0 < S.card → S.card < Fintype.card σ →
      ∃ (w : List α) (T : Finset σ), w.length ≤ Fintype.card σ ∧
        S.card < T.card ∧ ∀ q ∈ T, M.evalFrom q w ∈ S
  · exact expand M (by omega) hs ext
  apply tail M hn hs hconn hpair hrank horder hperm hcirc ht
  simp only [not_forall, not_exists, _root_.not_imp] at ext
  obtain ⟨S,hpos,hsmall,bad⟩ := ext
  refine ⟨S,hpos,hsmall,?_⟩
  intro a u d g ha hd hcomm x hx hinside
  obtain ⟨w,hl,hw,hxw⟩ := reach M ht d x
  have act : ∀ v : List α, (∀ b ∈ v, Function.Bijective (fun q => M.step q b)) →
      Function.Bijective (fun q => M.evalFrom q v) ∧
      ∀ q, g (M.evalFrom q v) = M.evalFrom (g q) v := by
    intro v
    induction v with
    | nil => exact fun _ => ⟨Function.bijective_id, fun _ => rfl⟩
    | cons b v ih =>
      intro hv
      have hb := hv b List.mem_cons_self
      obtain ⟨hbij,heq⟩ := ih (fun c hc => hv c (List.mem_cons_of_mem b hc))
      refine ⟨hbij.comp hb, ?_⟩
      intro q
      rw [DFA.evalFrom_cons, DFA.evalFrom_cons, heq, hcomm b hb]
  obtain ⟨bij,eq⟩ := act w hw
  have hin : M.evalFrom (M.step u a) w ∈ S := by rwa [← hd, ← eq, hxw]
  obtain ⟨T,hT,him⟩ := grow M a u d w S ha bij (by rwa [hxw]) hin
  exact bad (a :: w) T ⟨by simpa using hl, hT, him⟩

end OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R2_H1_R1_H1_R1
