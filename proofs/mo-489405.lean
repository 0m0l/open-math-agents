import OMAStatements.S_mo_489405
import Mathlib.Order.Monotone.Basic

theorem OMA.solution : type_of% @OMA.S_mo_489405.main := by
  intro P inst
  constructor
  · intro h D hne hc hd
    obtain ⟨f, rfl⟩ := hc.exists_eq_range hne
    have step (x : Set.range f) (n : ℕ) :
        ∃ y : Set.range f, y.val ≤ x.val ∧ y.val ≤ f n := by
      obtain ⟨z, hz, hx, hn⟩ := hd x.val x.property (f n) (Set.mem_range_self n)
      exact ⟨⟨z, hz⟩, hx, hn⟩
    let g : ℕ → Set.range f := Nat.rec ⟨f 0, Set.mem_range_self 0⟩
      (fun n x => (step x (n + 1)).choose)
    have hg : Antitone (fun n => (g n).val) :=
      antitone_nat_of_succ_le fun n => (step (g n) (n + 1)).choose_spec.1
    obtain ⟨q, hq⟩ := h _ hg
    refine ⟨q, ?_⟩
    rintro _ ⟨n, rfl⟩
    cases n with
    | zero => exact hq 0
    | succ n => exact le_trans (hq (n + 1)) (step (g n) (n + 1)).choose_spec.2
  · intro h f hf
    have hd : DirectedOn (· ≥ ·) (Set.range f) := by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      exact ⟨f (max i j), Set.mem_range_self _, hf (le_max_left _ _), hf (le_max_right _ _)⟩
    obtain ⟨q, hq⟩ := h (Set.range f) (Set.range_nonempty f) (Set.countable_range f) hd
    exact ⟨q, fun n => hq _ (Set.mem_range_self n)⟩
