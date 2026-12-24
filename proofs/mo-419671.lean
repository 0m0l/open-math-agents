import OMAStatements.S_mo_419671

theorem OMA.solution : type_of% @OMA.S_mo_419671.main := fun h => by
  let radoLe (p q : ℕ × ℕ) : Prop := (p.1 = q.1 ∧ p.2 ≤ q.2) ∨ p.1 + 1 + p.2 < q.1
  let rado : Preorder (ℕ × ℕ) :=
    { le := radoLe, lt p q := radoLe p q ∧ ¬ radoLe q p, lt_iff_le_not_ge _ _ := Iff.rfl,
      le_refl _ := Or.inl ⟨rfl, le_rfl⟩,
      le_trans _ _ _ hpq hqr := by
        rcases hpq with ⟨h1, h2⟩ | h1 <;> rcases hqr with ⟨h3, h4⟩ | h3
        · exact Or.inl ⟨h1.trans h3, h2.trans h4⟩
        all_goals exact Or.inr (by omega) }
  have hwqo : ∀ s : ℕ → ℕ × ℕ, ∃ i k, i < k ∧ radoLe (s i) (s k) := fun s => by
    by_cases hbig : ∃ j, 0 < j ∧ (s 0).1 + 1 + (s 0).2 < (s j).1
    · obtain ⟨j, hj, h⟩ := hbig; exact ⟨0, j, hj, Or.inr h⟩
    · simp only [not_exists, not_and, not_lt] at hbig
      let g : ℕ → Fin ((s 0).1 + 1 + (s 0).2 + 1) :=
        fun j => ⟨(s (j + 1)).1, Nat.lt_succ_of_le (hbig (j + 1) (Nat.succ_pos j))⟩
      obtain ⟨c, hc⟩ := Finite.exists_infinite_fiber g
      have hS : (g ⁻¹' {c}).Infinite := Set.infinite_coe_iff.mp hc
      obtain ⟨j0, hj0, hmin⟩ := WellFounded.has_min
        (InvImage.wf (fun j => (s (j + 1)).2) wellFounded_lt) (g ⁻¹' {c}) hS.nonempty
      obtain ⟨j1, hj1, hlt⟩ := hS.exists_gt j0
      exact ⟨j0 + 1, j1 + 1, by omega, Or.inl ⟨congrArg Fin.val (hj0.trans hj1.symm), not_lt.mp (hmin j1 hj1)⟩⟩
  have hray : ¬ ∃ p : ℕ → ℕ, Function.Injective p ∧ ∀ t, (SimpleGraph.starGraph 0).Adj (p t) (p (t + 1)) := by
    rintro ⟨p, hinj, hadj⟩
    have h0 := hadj 0; have h1 := hadj 1; have h2 := hadj 2
    simp only [SimpleGraph.starGraph_adj] at h0 h1 h2; norm_num at h0 h1 h2
    have : p 0 ≠ p 2 := fun e => by exact absurd (hinj e) (by norm_num)
    have : p 1 ≠ p 3 := fun e => by exact absurd (hinj e) (by norm_num)
    omega
  obtain ⟨i, j, hij, f, -, -, hlab⟩ := @h (ℕ × ℕ) rado inferInstance hwqo
    (fun _ => ℕ) (fun _ => SimpleGraph.starGraph 0) (fun _ => 0) (fun n v => (n, v))
    (fun _ => inferInstance) (fun _ => SimpleGraph.isTree_starGraph 0) (fun _ => hray)
  rcases hlab (j - i - 1) with ⟨h3, -⟩ | h3 <;> dsimp at h3 <;> omega
