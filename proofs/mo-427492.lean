import OMAStatements.S_mo_427492

open OMA.S_mo_427492

namespace OMA.X_mo_427492

variable {d : ℕ}

private lemma shortest_le_cost (w : Lattice d → ℕ) (v : List (Lattice d)) :
    shortest w v.sum ≤ Cost w v := by
  classical
  exact Nat.find_min' (exists_cost w v.sum) ⟨v, rfl, rfl⟩

private lemma shortest_le_weight (w : Lattice d → ℕ) (x : Lattice d) :
    shortest w x ≤ w x := by simpa [Cost] using shortest_le_cost w [x]

private lemma shortest_attains (w : Lattice d → ℕ) (x : Lattice d) :
    Attains w x (shortest w x) := by
  classical
  exact Nat.find_spec (exists_cost w x)

private lemma cost_ge_length {ℓ : Lattice d → ℕ} (h : IsLength ℓ) (v : List (Lattice d)) :
    ℓ v.sum ≤ Cost ℓ v := by
  induction v with
  | nil => simp [Cost, h.1]
  | cons x v ih =>
    simp only [List.sum_cons, Cost, List.map_cons] at *
    exact (h.2.2 x v.sum).trans (Nat.add_le_add_left ih _)

private lemma length_shortest (w : Lattice d → ℕ) (hs : ∀ x, w (-x) = w x) :
    IsLength (shortest w) := by
  constructor
  · simpa [Cost] using shortest_le_cost w []
  constructor
  · have hl (x : Lattice d) : shortest w (-x) ≤ shortest w x := by
      obtain ⟨v, hv, hc⟩ := shortest_attains w x
      have hh (v : List (Lattice d)) : (v.map Neg.neg).sum = -v.sum := by
        induction v with
        | nil => simp
        | cons y v ih => simp [ih, add_comm]
      have hw (v : List (Lattice d)) : Cost w (v.map Neg.neg) = Cost w v := by
        simp [Cost, List.map_map, Function.comp_def, hs]
      simpa [hh v, hw v, hv, hc] using shortest_le_cost w (v.map Neg.neg)
    intro x
    exact le_antisymm (hl x) (by simpa using hl (-x))
  · intro x y
    obtain ⟨u, hu, huc⟩ := shortest_attains w x
    obtain ⟨v, hv, hvc⟩ := shortest_attains w y
    simpa [Cost, hu, hv, ← huc, ← hvc] using shortest_le_cost w (u ++ v)

private lemma finite_sublevel {ℓ : Lattice d → ℕ} (h : Proper ℓ) (n : ℕ) :
    {x | ℓ x ≤ n}.Finite := by
  have he : {x | ℓ x ≤ n} = ⋃ j ∈ Set.Iic n, {x | ℓ x = j} := by
    ext x
    simp
  rw [he]
  exact (Set.finite_Iic n).biUnion fun j _ => h j

private lemma nonzero_summand (w : Lattice d → ℕ) (v : List (Lattice d)) :
    v.sum = 0 ∨ ∃ y z, y ≠ 0 ∧ v.sum = y + z ∧ w y + shortest w z ≤ Cost w v := by
  induction v with
  | nil => simp
  | cons y v ih =>
    by_cases hy : y = 0
    · subst y
      rcases ih with hz | ⟨y, z, hy, he, hh⟩
      · exact Or.inl (by simpa using hz)
      · right
        refine ⟨y, z, hy, by simpa using he, ?_⟩
        exact hh.trans (by simp [Cost])
    · exact Or.inr ⟨y, v.sum, hy, rfl,
        by simpa [Cost] using Nat.add_le_add_left (shortest_le_cost w v) (w y)⟩

end OMA.X_mo_427492

open OMA.X_mo_427492

theorem OMA.solution : type_of% @OMA.S_mo_427492.main := by
  intro d
  constructor
  · intro ℓ
    constructor
    · intro h
      refine ⟨ℓ, h.2.1, funext fun x => le_antisymm ?_ (shortest_le_weight ℓ x)⟩
      obtain ⟨v, hv, hc⟩ := shortest_attains ℓ x
      simpa [hv, hc] using cost_ge_length h v
    · rintro ⟨w, hs, rfl⟩
      exact length_shortest w hs
  · intro w hs
    constructor
    · intro h
      constructor
      · intro x hx
        by_contra! hw
        have hw0 : w x = 0 := by omega
        have hzero (j : ℕ) : shortest w (j • x) = 0 := by
          induction j with
          | zero => simpa using (length_shortest w hs).1
          | succ j ih =>
            rw [succ_nsmul]
            have hh := (length_shortest w hs).2.2 (j • x) x
            have hx' := shortest_le_weight w x
            omega
        obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
        have hinj : Function.Injective (fun j : ℕ => j • x) := by
          intro j k he
          have he' := congrFun he i
          change (j : ℤ) * x i = (k : ℤ) * x i at he'
          have hi' : x i ≠ 0 := hi
          exact_mod_cast (mul_right_cancel₀ hi' he')
        exact (Set.infinite_range_of_injective hinj) ((h 0).subset (Set.range_subset_iff.mpr hzero))
      · intro n
        exact (finite_sublevel h n).subset fun x hx => (shortest_le_weight w x).trans hx
    · rintro ⟨h₀, hfin⟩
      have hsub (n : ℕ) : {x | shortest w x ≤ n}.Finite := by
        induction n using Nat.strong_induction_on with
        | h n ih =>
          let Y : Set (Lattice d) := {y | w y ≤ n ∧ y ≠ 0}
          have hY : Y.Finite := (hfin n).subset fun y hy => hy.1
          let T : Lattice d → Set (Lattice d) := fun y =>
            (fun z => y + z) '' {z | shortest w z ≤ n - w y}
          have hT : (⋃ y ∈ Y, T y).Finite :=
            hY.biUnion fun y hy => (ih (n - w y) (by have := h₀ y hy.2; have := hy.1; omega)).image _
          refine ((Set.finite_singleton 0).union hT).subset ?_
          intro x hx
          change shortest w x ≤ n at hx
          obtain ⟨v, hv, hc⟩ := shortest_attains w x
          rcases nonzero_summand w v with h | ⟨y, z, hy, he, hh⟩
          · exact Or.inl (hv.symm.trans h)
          · have hy₁ : w y + shortest w z ≤ n := hh.trans (hc ▸ hx)
            exact Or.inr (Set.mem_iUnion₂.mpr ⟨y, ⟨by omega, hy⟩, z, by change shortest w z ≤ n - w y; omega, he.symm.trans hv⟩)
      intro n
      exact (hsub n).subset fun x hx => le_of_eq hx
