import OMAStatements.S_mo_221314

open OMA.S_mo_221314

theorem OMA.solution : type_of% @OMA.S_mo_221314.main := by
  classical
  constructor
  · intro A _ B f p compat sep
    have bound (x y : A) : ∃ k : ℕ, ∀ n ≥ k, f n x = f n y → x = y := by
      by_cases h : x = y
      · exact ⟨0, fun _ _ _ => h⟩
      obtain ⟨k, hk⟩ := not_forall.mp (fun e => h (sep x y e))
      refine ⟨k, fun n hn => ?_⟩
      induction n, hn using Nat.le_induction with
      | base => exact fun e => (hk e).elim
      | succ n _ ih =>
        intro e
        apply ih
        rw [← compat n x, ← compat n y, e]
    choose k hk using bound
    refine ⟨Finset.univ.sup (fun x => Finset.univ.sup (k x)), ?_⟩
    intro n hn x y e
    apply hk x y n _ e
    exact le_trans (Finset.le_sup (f := k x) (Finset.mem_univ y))
      (le_trans (Finset.le_sup (f := fun z => Finset.univ.sup (k z)) (Finset.mem_univ x)) hn)
  · intro A _ _ _ N
    let f : ℕ → A → A × A := fun n a => if N ≤ n then (a, 0) else (0, 0)
    let p : ℕ → A × A → A × A := fun n x => f n x.1
    have add (n : ℕ) (x y : A) : f n (x + y) = f n x + f n y := by
      by_cases h : N ≤ n <;> simp [f, h]
    refine ⟨p, f, fun n x y => add n x.1 y.1, add, ?_, ?_, ?_, ?_⟩
    · intro a n
      by_cases h : N ≤ n
      · simp [p, f, h, Nat.le_succ_of_le h]
      · simp [p, f, h]
    · intro x hx
      have stable (n : ℕ) (h : N ≤ n) : (x n).1 = (x N).1 := by
        induction n, h using Nat.le_induction with
        | base => rfl
        | succ n hn ih =>
          exact (show (x (n+1)).1 = (x n).1 by
            simpa [p, f, hn] using congrArg Prod.fst (hx n)).trans ih
      refine ⟨(x N).1, ?_, ?_⟩
      · intro n
        refine Eq.trans ?_ (hx n)
        by_cases h : N ≤ n
        · simp [p, stable _ (Nat.le_succ_of_le h)]
        · simp [p, f, h]
      · intro a ha
        simpa [f] using congrArg Prod.fst (ha N)
    · intro n
      by_cases h : N ≤ n
      · exact ⟨fun _ => h, fun _ a b e => by simpa [f, h] using e⟩
      · obtain ⟨a, b, hab⟩ := exists_pair_ne A
        exact ⟨fun inj => (hab (inj (by simp [f, h]))).elim, fun e => (h e).elim⟩
    · intro n surj
      obtain ⟨a, ha⟩ := exists_ne (0 : A)
      obtain ⟨b, hb⟩ := surj (0, a)
      apply ha
      by_cases h : N ≤ n <;> simpa [f, h] using congrArg Prod.snd hb.symm
