import OMAStatements.S_mo_451709

open OMA.S_mo_451709

private theorem exists_least (P : ℕ → Prop) (h : ∃ n : ℕ, P n) :
    ∃ m : ℕ, P m ∧ ∀ k : ℕ, P k → m ≤ k := by
  by_contra hno
  have hall : ∀ n : ℕ, ¬ P n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      apply hno
      refine ⟨n, hn, ?_⟩
      intro k hk
      by_contra hlt
      exact ih k (Nat.lt_of_not_ge hlt) hk
  rcases h with ⟨n, hn⟩
  exact hall n hn

theorem OMA.solution : type_of% @OMA.S_mo_451709.main := by
  intro S Proof neg hneg
  refine ⟨?_, ?_, ?_⟩
  · intro s ⟨⟨x, hxs, hlt1⟩, ⟨y, hyns, hlt2⟩⟩
    have hxy : x < y := hlt1 y hyns
    have hxs' : Proof x (neg (neg s)) := by rwa [hneg s]
    have hyx : y < x := hlt2 x hxs'
    exact Nat.lt_irrefl x (Nat.lt_trans hxy hyx)
  · intro hexpl hdisj s
    rcases exists_least (fun x => Proof x s) (hexpl s) with ⟨x, hxs, hxmin⟩
    rcases exists_least (fun y => Proof y (neg s)) (hexpl (neg s)) with ⟨y, hyns, hymin⟩
    have hne : x ≠ y := by
      intro heq
      subst heq
      exact hdisj x s ⟨hxs, hyns⟩
    rcases Nat.lt_or_gt_of_ne hne with hxy | hyx
    · left
      refine ⟨x, hxs, fun z hz => Nat.lt_of_lt_of_le hxy (hymin z hz)⟩
    · right
      refine ⟨y, hyns, fun z hz => ?_⟩
      rw [hneg s] at hz
      exact Nat.lt_of_lt_of_le hyx (hxmin z hz)
  · intro s c ⟨x, hxc, hxs⟩ hge
    exact ⟨x, hxs, fun y hy => Nat.lt_of_lt_of_le hxc (hge y hy)⟩
