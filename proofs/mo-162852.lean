import OMAStatements.S_mo_162852
import Mathlib

/-! `table s k` is exactly the set of states reachable from `s` with at most `k` picks (drops are
free), and the reversal is always reachable with at most `n` picks: move the coins one at a time
to the left stack in the order `n-1, n-2, …, 0`, parking the coins above on the right stack and
picking them back with one pick each, then pick the whole left stack. So `answer n` counts the
`k < n` below the least number of picks, which is that least number. -/

namespace OMA.P162852

open OMA.S_mo_162852

theorem self_mem_falls (h l r : List ℕ) : (h, l, r) ∈ falls h l r := by
  cases h with
  | nil => simp [falls]
  | cons a h => simp [falls]

theorem falls_run (h : List ℕ) : ∀ (l r : List ℕ) (t u : State) (j : ℕ),
    t ∈ falls h l r → Run t j u → Run (h, l, r) j u := by
  induction h with
  | nil =>
    intro l r t u j ht hr
    simp [falls] at ht
    subst ht; exact hr
  | cons a h ih =>
    intro l r t u j ht hr
    simp only [falls, Finset.mem_insert, Finset.mem_union] at ht
    rcases ht with ht | ht | ht
    · subst ht; exact hr
    · exact Run.drop (Drop.left a h l r) (ih _ _ t u j ht hr)
    · exact Run.drop (Drop.right a h l r) (ih _ _ t u j ht hr)

theorem falls_drop {s t : State} (hd : Drop s t) :
    falls t.1 t.2.1 t.2.2 ⊆ falls s.1 s.2.1 s.2.2 := by
  cases hd with
  | left a h l r =>
    intro x hx
    simp only [falls, Finset.mem_insert, Finset.mem_union]
    exact Or.inr (Or.inl hx)
  | right a h l r =>
    intro x hx
    simp only [falls, Finset.mem_insert, Finset.mem_union]
    exact Or.inr (Or.inr hx)

theorem lifts_sound {t u : State} (hu : u ∈ lifts t) : Pick t u := by
  obtain ⟨h, l, r⟩ := t
  simp only [lifts, Finset.mem_union, Finset.mem_image, Finset.mem_range] at hu
  rcases hu with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · have hp : l.take (i + 1) ≠ [] :=
      List.ne_nil_of_length_pos (by rw [List.length_take]; omega)
    have := Pick.left h (l.take (i + 1)) (l.drop (i + 1)) r hp
    rwa [List.take_append_drop] at this
  · have hp : r.take (i + 1) ≠ [] :=
      List.ne_nil_of_length_pos (by rw [List.length_take]; omega)
    have := Pick.right h l (r.take (i + 1)) (r.drop (i + 1)) hp
    rwa [List.take_append_drop] at this

theorem lifts_complete {t u : State} (hp : Pick t u) : u ∈ lifts t := by
  cases hp with
  | left h p q r hp =>
    have hlen : 0 < p.length := List.length_pos_iff.2 hp
    simp only [lifts, Finset.mem_union, Finset.mem_image, Finset.mem_range]
    left
    refine ⟨p.length - 1, by simp; omega, ?_⟩
    have h1 : p.length - 1 + 1 = p.length := by omega
    rw [h1, List.take_left' rfl, List.drop_left' rfl]
  | right h l p q hp =>
    have hlen : 0 < p.length := List.length_pos_iff.2 hp
    simp only [lifts, Finset.mem_union, Finset.mem_image, Finset.mem_range]
    right
    refine ⟨p.length - 1, by simp; omega, ?_⟩
    have h1 : p.length - 1 + 1 = p.length := by omega
    rw [h1, List.take_left' rfl, List.drop_left' rfl]

theorem run_decomp {s u : State} {k : ℕ} (hr : Run s k u) :
    (k = 0 ∧ u ∈ falls s.1 s.2.1 s.2.2) ∨
      ∃ k', k = k' + 1 ∧ ∃ t ∈ falls s.1 s.2.1 s.2.2, ∃ v ∈ lifts t, Run v k' u := by
  induction hr with
  | done s =>
    left; exact ⟨rfl, self_mem_falls _ _ _⟩
  | drop hd _ ih =>
    rcases ih with ⟨rfl, hu⟩ | ⟨k', rfl, t, ht, v, hv, hrv⟩
    · left; exact ⟨rfl, falls_drop hd hu⟩
    · right; exact ⟨k', rfl, t, falls_drop hd ht, v, hv, hrv⟩
  | @pick s t u k hp hr _ =>
    right
    exact ⟨k, rfl, s, self_mem_falls _ _ _, t, lifts_complete hp, hr⟩

theorem falls_sub_table (s : State) (k : ℕ) :
    falls s.1 s.2.1 s.2.2 ⊆ table s k := by
  cases k with
  | zero => simp [table]
  | succ k => intro x hx; simp only [table]; exact Finset.mem_union_left _ hx

theorem table_complete : ∀ (j : ℕ) (s u : State), Run s j u → ∀ k, j ≤ k → u ∈ table s k := by
  intro j
  induction j with
  | zero =>
    intro s u hr k _
    rcases run_decomp hr with ⟨_, hu⟩ | ⟨k', hk', _⟩
    · exact falls_sub_table s k hu
    · omega
  | succ j ih =>
    intro s u hr k hk
    rcases run_decomp hr with ⟨hk0, _⟩ | ⟨k', hk', t, ht, v, hv, hrv⟩
    · omega
    · obtain ⟨k'', rfl⟩ : ∃ k'', k = k'' + 1 := ⟨k - 1, by omega⟩
      have hk'eq : k' = j := by omega
      subst hk'eq
      have := ih v u hrv k'' (by omega)
      simp only [table]
      apply Finset.mem_union_right
      simp only [Finset.mem_biUnion]
      exact ⟨t, ht, v, hv, this⟩

theorem table_sound : ∀ (k : ℕ) (s u : State), u ∈ table s k → ∃ j ≤ k, Run s j u := by
  intro k
  induction k with
  | zero =>
    intro s u hu
    simp only [table] at hu
    exact ⟨0, le_rfl, falls_run s.1 s.2.1 s.2.2 u u 0 hu (Run.done u)⟩
  | succ k ih =>
    intro s u hu
    simp only [table, Finset.mem_union, Finset.mem_biUnion] at hu
    rcases hu with hu | ⟨t, ht, v, hv, hu⟩
    · exact ⟨0, by omega, falls_run s.1 s.2.1 s.2.2 u u 0 hu (Run.done u)⟩
    · obtain ⟨j, hj, hr⟩ := ih v u hu
      refine ⟨j + 1, by omega, ?_⟩
      exact falls_run s.1 s.2.1 s.2.2 t u (j + 1) ht (Run.pick (lifts_sound hv) hr)

theorem drops_r (xs : List ℕ) : ∀ (h l r : List ℕ) (j : ℕ) (u : State),
    Run (h, l, xs.reverse ++ r) j u → Run (xs ++ h, l, r) j u := by
  induction xs with
  | nil => intro h l r j u hr; simpa using hr
  | cons a xs ih =>
    intro h l r j u hr
    refine Run.drop (Drop.right a (xs ++ h) l r) (ih h l (a :: r) j u ?_)
    simpa using hr

theorem strategy : ∀ (m : ℕ) (L : List ℕ) (j : ℕ) (u : State),
    Run ([], List.range (m + 1) ++ L, []) j u → Run (List.range (m + 1), L, []) (j + m) u := by
  intro m
  induction m with
  | zero =>
    intro L j u hr
    simp only [Nat.add_zero]
    exact Run.drop (Drop.left 0 [] L []) (by simpa using hr)
  | succ m ih =>
    intro L j u hr
    have h1 : List.range (m + 1 + 1) ++ L = List.range (m + 1) ++ ((m + 1) :: L) := by
      rw [List.range_succ]; simp
    rw [h1] at hr
    have h2 := ih ((m + 1) :: L) j u hr
    have hp : (List.range (m + 1)).reverse ≠ [] := by simp
    have h3 : Run ([], (m + 1) :: L, (List.range (m + 1)).reverse) (j + m + 1) u := by
      have hpick := Pick.right [] ((m + 1) :: L) (List.range (m + 1)).reverse [] hp
      simp only [List.append_nil, List.reverse_reverse] at hpick
      exact Run.pick hpick h2
    have h4 : Run ([m + 1], L, (List.range (m + 1)).reverse) (j + m + 1) u :=
      Run.drop (Drop.left (m + 1) [] L _) h3
    have h5 := drops_r (List.range (m + 1)) [m + 1] L [] (j + m + 1) u (by simpa using h4)
    rw [show List.range (m + 1 + 1) = List.range (m + 1) ++ [m + 1] from List.range_succ]
    have : j + (m + 1) = j + m + 1 := by omega
    rw [this]
    exact h5

theorem reachable (n : ℕ) : ∃ j ≤ n, Run (initial n) j (flipped n) := by
  cases n with
  | zero => exact ⟨0, le_rfl, by simpa [initial, flipped] using Run.done (([], [], []) : State)⟩
  | succ m =>
    refine ⟨1 + m, by omega, ?_⟩
    apply strategy m [] 1
    have hp : List.range (m + 1) ≠ [] := by simp
    have hpick := Pick.left [] (List.range (m + 1)) [] [] hp
    simp only [List.append_nil] at hpick
    simp only [List.append_nil]
    exact Run.pick hpick (Run.done _)

theorem count_lemma (m N : ℕ) (hm : m ≤ N) :
    (∑ k ∈ Finset.range N, if m ≤ k then 0 else 1) = m := by
  have : ∀ k, (if m ≤ k then 0 else 1) = (if k < m then 1 else 0) := by
    intro k; split_ifs <;> omega
  simp only [this]
  rw [Finset.sum_boole]
  have hf : (Finset.range N).filter (fun k => k < m) = Finset.range m := by
    ext k; simp; omega
  simp [hf]

end OMA.P162852

open OMA.S_mo_162852 OMA.P162852 in
theorem OMA.solution : type_of% @OMA.S_mo_162852.main := by
  intro n
  classical
  have hex : ∃ j, Run (initial n) j (flipped n) := by
    obtain ⟨j, -, hj⟩ := reachable n; exact ⟨j, hj⟩
  set m := Nat.find hex with hm
  have hmn : m ≤ n := by
    obtain ⟨j, hj, hr⟩ := reachable n
    exact (Nat.find_min' hex hr).trans hj
  have key : ∀ k, (flipped n ∈ table (initial n) k ↔ m ≤ k) := by
    intro k
    constructor
    · intro hk
      obtain ⟨j, hj, hr⟩ := table_sound k _ _ hk
      exact (Nat.find_min' hex hr).trans hj
    · intro hk
      exact table_complete m _ _ (Nat.find_spec hex) k hk
  have hans : answer n = m := by
    unfold answer
    simp only [key]
    exact count_lemma m n hmn
  rw [hans]
  exact ⟨Nat.find_spec hex, fun k hk => Nat.find_min' hex hk⟩
