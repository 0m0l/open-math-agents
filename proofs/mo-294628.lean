import OMAStatements.S_mo_294628
import Mathlib

namespace OMA.MO294628

open OMA.S_mo_294628

open OMA.S_mo_294628

theorem main' : 
    ∀ {D : Tower} {A B : Type} (j : B → Section D) (f : A → B),
    (∀ n U, D.Op n U → (∃ p, U p) → ∃ a, U ((j (f a)).val n)) →
    ∀ W, limitOpen j W → (∃ x, W x) → ∃ a, W (f a)
    := by
  intro D A B j f h W hlim hne
  have lift : ∀ (n : Nat) (U : D.C n → Prop), D.Op n U → ∀ m, n ≤ m → ∃ U' : D.C m → Prop, D.Op m U' ∧ ∀ s : OMA.S_mo_294628.Section D, U' (s.val m) ↔ U (s.val n) := by
    intro n U hU m hm
    induction m, hm using Nat.le_induction with
    | base => exact ⟨U, hU, fun s => Iff.rfl⟩
    | succ k _ ih =>
      obtain ⟨U', hU', hiff⟩ := ih
      refine ⟨fun p => U' (D.res k p), D.cont k U' hU', fun s => ?_⟩
      show U' (D.res k (s.val (k + 1))) ↔ U (s.val n)
      rw [s.compat k]
      exact hiff s
  have claim : ∀ L : List (OMA.S_mo_294628.Test D), ∃ (N : Nat) (V : D.C N → Prop), D.Op N V ∧ ∀ s : OMA.S_mo_294628.Section D, V (s.val N) ↔ OMA.S_mo_294628.passes s L := by
    intro L
    induction L with
    | nil =>
      refine ⟨0, fun _ => True, D.all 0, fun s => ⟨fun _ => ?_, fun _ => trivial⟩⟩
      intro t ht
      exact absurd ht List.not_mem_nil
    | cons t L' ih =>
      obtain ⟨N, V, hV, hiff⟩ := ih
      obtain ⟨U1, hU1, h1⟩ := lift t.n t.U t.op (max t.n N) (le_max_left _ _)
      obtain ⟨U2, hU2, h2⟩ := lift N V hV (max t.n N) (le_max_right _ _)
      refine ⟨max t.n N, fun p => U1 p ∧ U2 p, D.inter _ U1 U2 hU1 hU2, fun s => ?_⟩
      show U1 (s.val (max t.n N)) ∧ U2 (s.val (max t.n N)) ↔ OMA.S_mo_294628.passes s (t :: L')
      rw [h1 s, h2 s, hiff s]
      unfold OMA.S_mo_294628.passes
      constructor
      · rintro ⟨h0, hr⟩ t' ht'
        rcases List.mem_cons.mp ht' with rfl | h'
        · exact h0
        · exact hr t' h'
      · intro hh
        exact ⟨hh t (List.mem_cons.mpr (Or.inl rfl)), fun t' ht' => hh t' (List.mem_cons.mpr (Or.inr ht'))⟩
  obtain ⟨x, hx⟩ := hne
  obtain ⟨L, hpass, hall⟩ := hlim x hx
  obtain ⟨N, V, hV, hiff⟩ := claim L
  obtain ⟨a, ha⟩ := h N V hV ⟨(j x).val N, (hiff (j x)).mpr hpass⟩
  exact ⟨a, hall (f a) ((hiff (j (f a))).mp ha)⟩

end OMA.MO294628

theorem OMA.solution : type_of% @OMA.S_mo_294628.main := by
  exact OMA.MO294628.main'
