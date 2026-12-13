import OMAStatements.S_mo_282373

open OMA.S_mo_282373 ZFSet

universe u

private lemma tower_isTransitive (a : Ordinal.{u}) (n : ℕ) : (tower a n).IsTransitive := by
  induction n with
  | zero => exact (ZFSet.isOrdinal_toZFSet a).isTransitive
  | succ n ih => exact ih.powerset

private lemma tower_mono_ordinal {a b : Ordinal.{u}} (hab : a ≤ b) (n : ℕ) :
    tower a n ⊆ tower b n := by
  induction n with
  | zero => exact Ordinal.toZFSet_monotone hab
  | succ n ih =>
      intro z hz
      exact mem_powerset.2 ((mem_powerset.1 hz).trans ih)

private lemma tower_mono_height (a : Ordinal.{u}) : Monotone (tower a) :=
  monotone_nat_of_le_succ fun n => (tower_isTransitive a n).subset_powerset

private lemma tower_generated (a : Ordinal.{u}) (n : ℕ) : G (tower a n) := by
  induction n with
  | zero => exact G.ord a
  | succ n ih => exact G.power ih

theorem OMA.solution : type_of% @OMA.S_mo_282373.main := by
  intro x
  constructor
  · intro hx
    induction hx with
    | ord a => exact ⟨a, 0, le_rfl⟩
    | @pair x y _ _ ihx ihy =>
        obtain ⟨a, m, hx⟩ := ihx
        obtain ⟨b, n, hy⟩ := ihy
        let c := max a b
        let k := max m n
        have hx' : x ⊆ tower c k :=
          hx.trans ((tower_mono_ordinal (le_max_left a b) m).trans
            (tower_mono_height c (le_max_left m n)))
        have hy' : y ⊆ tower c k :=
          hy.trans ((tower_mono_ordinal (le_max_right a b) n).trans
            (tower_mono_height c (le_max_right m n)))
        refine ⟨c, k + 1, ?_⟩
        intro z hz
        rcases mem_pair.1 hz with rfl | rfl
        · exact mem_powerset.2 hx'
        · exact mem_powerset.2 hy'
    | union _ ih =>
        obtain ⟨a, n, hx⟩ := ih
        refine ⟨a, n, ?_⟩
        intro z hz
        obtain ⟨y, hy, hzy⟩ := mem_sUnion.1 hz
        exact (tower_isTransitive a n).mem_trans hzy (hx hy)
    | sub _ hyx ih =>
        obtain ⟨a, n, hx⟩ := ih
        exact ⟨a, n, hyx.trans hx⟩
    | power _ ih =>
        obtain ⟨a, n, hx⟩ := ih
        refine ⟨a, n + 1, ?_⟩
        intro z hz
        exact mem_powerset.2 ((mem_powerset.1 hz).trans hx)
  · rintro ⟨a, n, hx⟩
    exact G.sub (tower_generated a n) hx
