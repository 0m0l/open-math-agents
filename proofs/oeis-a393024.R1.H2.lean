import OMAReductions.R_oeis_a393024_R1

-- Step oeis-a393024.R1.H2: hypothesis H2 of reduction oeis-a393024.R1
-- Credit: @aniket-yamle
-- H2 := ∀ r b : ℕ, 1 < b → r < b ^ 3 → (∃ (u : Fin 2) (l : List (ℕ × ℕ)), (∀ p ∈ l, 2 ≤ p.1 ∧ 3 ≤ p.2) ∧     l.Pairwise (fun p s => p.1 < s.1 ∧ s.2 < p.2) ∧     u.val + (l.map (fun p => p.1 ^ p.2)).sum = r) → IsTerm (r + b ^ 2)

open OMA.S_oeis_a393024

private theorem ordered_sum_term (l : List (ℕ × ℕ)) (hl : 0 < l.length)
    (hb : ∀ p ∈ l, 0 < p.1 ∧ 1 < p.2)
    (ho : l.Pairwise (fun p q => p.1 < q.1 ∧ q.2 < p.2))
    (hc : (l.get ⟨0,hl⟩).1 = 1 → ∀ y : ℕ, 1 < y →
      (∀ h : 1 < l.length, (l.get ⟨1,h⟩).2 < y) → (l.get ⟨0,hl⟩).2 ≤ y) :
    IsTerm (l.map (fun p => p.1 ^ p.2)).sum := by
  refine ⟨l.length,hl,(fun i => (l.get i).1),(fun i => (l.get i).2),
    (fun i => (hb _ (List.get_mem _ _)).1),
    (fun i j h => (List.pairwise_iff_get.mp ho i j h).1),
    (fun i j h => (List.pairwise_iff_get.mp ho i j h).2),
    (fun i => (hb _ (List.get_mem _ _)).2),hc,?_⟩
  rw [← Fin.sum_ofFn]
  exact congrArg List.sum (List.ofFn_getElem_eq_map l (fun p => p.1 ^ p.2))

private theorem optional_one (a : ℕ × ℕ) (t : List (ℕ × ℕ)) (u : Fin 2)
    (bounds : ∀ p ∈ a :: t, 2 ≤ p.1 ∧ 2 ≤ p.2)
    (order : (a :: t).Pairwise (fun p q => p.1 < q.1 ∧ q.2 < p.2)) :
    IsTerm (u.val + ((a :: t).map (fun p => p.1 ^ p.2)).sum) := by
  have ha := bounds a (by simp)
  have basic : ∀ p ∈ a :: t, 0 < p.1 ∧ 1 < p.2 := by
    intro p hp
    have := bounds p hp
    omega
  by_cases hz : u.val = 0
  · rw [hz, zero_add]
    apply ordered_sum_term _ (by simp) basic order
    change a.1 = 1 → _
    omega
  · have hu : u.val = 1 := by omega
    let v : ℕ × ℕ := (1,a.2+1)
    have hv : ∀ p ∈ a :: t, v.1 < p.1 ∧ p.2 < v.2 := by
      intro p hp
      obtain rfl | hp := List.mem_cons.mp hp
      · exact ⟨ha.1, Nat.lt_succ_self _⟩
      · exact ⟨(bounds _ (by simp [hp])).1,
          Nat.lt_succ_of_lt ((List.pairwise_cons.mp order).1 p hp).2⟩
    have h := ordered_sum_term (v :: a :: t) (by simp)
      (by intro p hp; rcases List.mem_cons.mp hp with rfl | hm
          · exact ⟨Nat.zero_lt_one, by dsimp [v]; omega⟩
          · exact basic p hm)
      (List.pairwise_cons.mpr ⟨hv,order⟩)
      (by intro _ y _ hy; exact hy (by simp))
    simpa [v,hu] using h

theorem OMA.solution : OMA.R_oeis_a393024_R1.H2 := by
  rintro r b hb hr ⟨u,l,bounds,order,total⟩
  let L := l ++ [(b,2)]
  have large : ∀ p ∈ l, p.1 < b := by
    intro p hp
    have h1 := bounds p hp
    have h2 := Nat.pow_le_pow_right (by omega : 0 < p.1) h1.2
    have hm : p.1 ^ p.2 ∈ l.map (fun a => a.1 ^ a.2) := List.mem_map.mpr ⟨p,hp,rfl⟩
    have hs := List.le_sum_of_mem hm
    by_contra! hn
    have h3 := Nat.pow_le_pow_left hn 3
    omega
  have bL : ∀ p ∈ L, 2 ≤ p.1 ∧ 2 ≤ p.2 := by
    intro p hp
    rcases List.mem_append.mp hp with hm | hm
    · have := bounds p hm
      omega
    · obtain rfl := List.mem_singleton.mp hm
      exact ⟨hb,le_rfl⟩
  have oL : L.Pairwise (fun p q => p.1 < q.1 ∧ q.2 < p.2) := by
    apply List.pairwise_append.mpr
    refine ⟨order,by simp,?_⟩
    intro p hp q hq
    obtain rfl := List.mem_singleton.mp hq
    exact ⟨large p hp,(bounds p hp).2⟩
  have eq : u.val + (L.map (fun p => p.1 ^ p.2)).sum = r + b^2 := by
    simp [L] 
    omega
  rw [← eq]
  have nonempty : L ≠ [] := by simp [L]
  obtain ⟨a,t,he⟩ := List.exists_cons_of_ne_nil nonempty
  rw [he] at bL oL ⊢
  exact optional_one a t u bL oL
