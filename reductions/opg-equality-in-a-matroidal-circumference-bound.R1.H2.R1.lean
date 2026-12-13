import OMAReductions.R_opg_equality_in_a_matroidal_circumference_bound_R1

namespace OMA.R_opg_equality_in_a_matroidal_circumference_bound_R1_H2_R1

open OMA.S_opg_equality_in_a_matroidal_circumference_bound
open Finset

variable {α : Type} {M : Matroid α}

private lemma smallExcluded [M.Finite] (h : ThreeConnected M) (hn : 10 ≤ M.E.encard)
    {C : Set α} (hc : M.IsCircuit C) : 3 ≤ C.encard := by
  have pos := Set.one_le_encard_iff_nonempty.mpr hc.nonempty
  have part := Set.encard_sdiff_add_encard_of_subset hc.subset_ground
  have low : ∀ k : ℕ, (k = 1 ∨ k = 2) → C.encard = k → False := by
    intro k hk eq
    have sep : HasSeparation M k := by
      refine ⟨C, hc.subset_ground, eq.ge, ?_, ?_⟩
      · by_contra! lt
        have bad := calc
          (10 : ℕ∞) ≤ M.E.encard := hn
          _ = _ := part.symm
          _ ≤ (k : ℕ∞) + k := add_le_add lt.le eq.le
        rcases hk with rfl | rfl <;> norm_num at bad
      · rw [← eq, ← hc.eRk_add_one_eq, ← add_assoc]
        refine lt_of_le_of_lt ?_ (ENat.lt_add_one_iff ?_ |>.mpr le_rfl)
        · rw [add_comm]
          exact add_le_add_left (M.eRk_le_eRank _) _
        · have hr := (M.eRank_le_encard_ground.trans_lt M.ground_finite.encard_lt_top).ne
          have hx := ((M.eRk_le_eRank C).trans_lt
            (M.eRank_le_encard_ground.trans_lt M.ground_finite.encard_lt_top)).ne
          rw [← ENat.natCast_toNat hr, ← ENat.natCast_toNat hx, ← Nat.cast_add]
          exact ENat.natCast_ne_top _
    rcases hk with rfl | rfl
    · exact h.1 sep
    · exact h.2 sep
  lift C.encard to ℕ using (M.ground_finite.subset hc.subset_ground).encard_lt_top.ne with n
  norm_cast at pos ⊢
  exact le_of_not_gt fun lt => low n (by omega) rfl

private lemma bound {C : Set α} (hc : M.IsCircuit C) : C.encard ≤ circumference M :=
  le_iSup_of_le C (le_iSup_of_le hc le_rfl)

private lemma finiteCirc (N : Matroid α) [N.Finite] : circumference N ≠ ⊤ := by
  refine ne_of_lt (lt_of_le_of_lt ?_ N.ground_finite.encard_lt_top)
  exact iSup_le fun C => iSup_le fun h => Set.encard_le_encard
    (show N.IsCircuit C from h).subset_ground

/-- Each element outside the spanning circuit exchanges with at least two basis
elements. Each fundamental cocircuit already uses two places on the circuit. -/
private lemma obstruction [M.Finite] (h : ThreeConnected M) (hn : 10 ≤ M.E.encard)
    (hd : 3 ≤ circumference M✶)
    (eq : 2 * M.E.encard = circumference M * circumference M✶) : (∀ (B : Set α) (e : α), M.IsBase B → e ∉ B → ¬ M.IsCircuit (insert e B)) := by
  classical
  intro B e hb he hc
  let T := (M.ground_finite.subset hb.subset_ground).toFinset
  let S := (M.ground_finite.subset (Set.sdiff_subset :
    M.E \ insert e B ⊆ M.E)).toFinset
  have memT : ∀ x, x ∈ T ↔ x ∈ B := fun _ => Set.Finite.mem_toFinset _
  have memS : ∀ x, x ∈ S ↔ x ∈ M.E \ insert e B := fun _ => Set.Finite.mem_toFinset _
  let r := fun x y => y ∈ M.fundCircuit x B
  have rows : S.card * 2 ≤ ∑ x ∈ S, (bipartiteAbove r T x).card := by
    rw [← smul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro x hx
    have hx' := (memS x).mp hx
    have cx := hb.fundCircuit_isCircuit hx'.1 (fun hxb => hx'.2 (Set.mem_insert_of_mem _ hxb))
    have sub : M.fundCircuit x B ⊆ insert x (↑(bipartiteAbove r T x) : Set α) := by
      intro y hy
      rcases M.fundCircuit_subset_insert x B hy with hxy | hyb
      · exact Or.inl hxy
      · exact Or.inr (mem_filter.mpr ⟨(memT y).mpr hyb, hy⟩)
    have l := (smallExcluded h hn cx).trans (Set.encard_le_encard sub)
    have l' := l.trans (Set.encard_insert_le ..)
    rw [Set.encard_eq_coe_toFinset_card, Finset.toFinset_coe] at l'
    norm_cast at l'
    omega
  lift circumference M✶ to ℕ using finiteCirc M✶ with d hd'
  have cols : (∑ y ∈ T, (bipartiteBelow r S y).card) + T.card * 2 ≤ T.card * d := by
    rw [← smul_eq_mul, ← sum_const, ← sum_add_distrib, ← smul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro y hy
    have yb := (memT y).mp hy
    let U := bipartiteBelow r S y
    have sub : insert y (insert e (↑U : Set α)) ⊆ M.fundCocircuit y B := by
      apply Set.insert_subset (M.mem_fundCocircuit y B)
      apply Set.insert_subset
      · rw [hb.mem_fundCocircuit_iff_mem_fundCircuit, ← hc.eq_fundCircuit_of_subset hb.indep
          (Set.Subset.rfl : insert e B ⊆ insert e B)]
        exact Set.mem_insert_of_mem _ yb
      · intro x hx
        exact hb.mem_fundCocircuit_iff_mem_fundCircuit.mpr (mem_filter.mp hx).2
    have out : ∀ x ∈ insert e B, x ∉ (↑U : Set α) :=
      fun x hx hu => ((memS x).mp (mem_filter.mp hu).1).2 hx
    have yn : y ∉ insert e (↑U : Set α) := by
      rintro (rfl | hu)
      · exact he yb
      · exact out y (Set.mem_insert_of_mem _ yb) hu
    have l := (Set.encard_le_encard sub).trans (bound (M := M✶)
      (Matroid.fundCocircuit_isCocircuit yb hb))
    rw [Set.encard_insert_of_notMem yn, Set.encard_insert_of_notMem (out e (by simp)), ← hd'] at l
    rw [Set.encard_eq_coe_toFinset_card, Finset.toFinset_coe] at l
    norm_cast at l
  rw [sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r (t := T)] at rows
  have total : (S.card : ℕ∞) + (T.card + 1) = M.E.encard := by
    have part := Set.encard_sdiff_add_encard_of_subset hc.subset_ground
    rw [Set.encard_insert_of_notMem he] at part
    simpa [S, T, ← Set.Finite.encard_eq_coe_toFinset_card] using part
  have lower := (mul_le_mul_of_nonneg_left (bound hc) (show (0 : ℕ∞) ≤ d from bot_le))
  rw [Set.encard_insert_of_notMem he, (M.ground_finite.subset hb.subset_ground).encard_eq_coe_toFinset_card,
    mul_comm, mul_comm (d : ℕ∞), ← eq, ← total] at lower
  change (T.card + 1 : ℕ∞) * d ≤ _ at lower
  norm_cast at lower hd
  nlinarith

private lemma four [M.Finite] (h : ThreeConnected M) (hn : 10 ≤ M.E.encard)
    (ht : ¬ ∃ C, M.IsCircuit C ∧ C.encard = 3) (C : Set α) (hc : M.IsCircuit C) :
    4 ≤ C.encard :=
  (ENat.add_one_le_iff (by decide : (3 : ℕ∞) ≠ ⊤)).mpr
    (lt_of_le_of_ne (smallExcluded h hn hc) (fun eq => ht ⟨C,hc,eq.symm⟩))

/-- The case with a triangle, after choosing which side of duality to use. -/
def H1 : Prop :=
  ∀ (α : Type) (N : Matroid α) [N.Finite], 10 ≤ N.E.encard →
    ThreeConnected N → ThreeConnected N✶ →
    (∀ (B : Set α) (e : α), N.IsBase B → e ∉ B → ¬ N.IsCircuit (insert e B)) →
    (∀ (B : Set α) (e : α), N✶.IsBase B → e ∉ B → ¬ N✶.IsCircuit (insert e B)) →
    (∃ C, N.IsCircuit C ∧ C.encard = 3) →
    2 * N.E.encard ≠ circumference N * circumference N✶

/-- The case with neither triangles nor triads. -/
def H2 : Prop :=
  ∀ (α : Type) (N : Matroid α) [N.Finite], 10 ≤ N.E.encard →
    ThreeConnected N → ThreeConnected N✶ →
    (∀ (B : Set α) (e : α), N.IsBase B → e ∉ B → ¬ N.IsCircuit (insert e B)) →
    (∀ (B : Set α) (e : α), N✶.IsBase B → e ∉ B → ¬ N✶.IsCircuit (insert e B)) →
    (∀ C, N.IsCircuit C → 4 ≤ C.encard) →
    (∀ C, N✶.IsCircuit C → 4 ≤ C.encard) →
    2 * N.E.encard ≠ circumference N * circumference N✶

theorem main : H1 → H2 → OMA.R_opg_equality_in_a_matroidal_circumference_bound_R1.H2 := by
  intro tri large α N fin hn _ h hd lo lod eq
  have eqd : 2 * N✶.E.encard = circumference N✶ * circumference N✶✶ := by
    rw [Matroid.dual_ground, Matroid.dual_dual, mul_comm (circumference N✶), eq]
  have a := obstruction h hn lod eq
  have b := obstruction hd hn (by simpa using lo) eqd
  by_cases t : ∃ C, N.IsCircuit C ∧ C.encard = 3
  · exact tri α N hn h hd a b t eq
  by_cases u : ∃ C, N✶.IsCircuit C ∧ C.encard = 3
  · exact tri α N✶ hn hd (by simpa using h) b (by simpa using a) u eqd
  exact large α N hn h hd a b (four h hn t) (four hd hn u) eq

end OMA.R_opg_equality_in_a_matroidal_circumference_bound_R1_H2_R1
