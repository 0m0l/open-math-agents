import OMAStatements.S_mo_51595
import Mathlib

/-!
This is the finite maximum-coverage argument applied to the family of actual
frustrated cycles. For a comparison deletion set of size at most k, the cycles
it breaks beyond those already hit are covered by at most k marginal gains.
Taking a largest gain at each step therefore reduces the remaining deficit by
a factor of at most 1 - 1/k.

Source: https://mathoverflow.net/questions/51595
Classical greedy bound: https://doi.org/10.1007/BF01588971
-/

open OMA.S_mo_51595

private theorem fold_best {α : Type} (score : α → ℕ) (l : List α) (a : α) :
    let v := l.foldl (fun b x => if score b ≤ score x then x else b) a
    score a ≤ score v ∧ ∀ x ∈ l, score x ≤ score v := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    split_ifs with h
    · obtain ⟨h₁,h₂⟩ := ih x
      exact ⟨h.trans h₁, h₁, h₂⟩
    · obtain ⟨h₁,h₂⟩ := ih a
      exact ⟨h₁, (Nat.le_of_lt (Nat.lt_of_not_ge h)).trans h₁, h₂⟩

private theorem le_best {n} (default : Fin n) (score : Fin n → ℕ) (v : Fin n) :
    score v ≤ score (best default score) := by
  apply (fold_best score (List.finRange n) default).2
  simp

private theorem hit_step {n} (C : Finset (CycleKey n)) (S : Finset (Fin n)) (v : Fin n) :
    (hit C (insert v S)).card = (hit C S).card + (gain C S v).card := by
  have he : hit C (insert v S) = hit C S ∪ gain C S v := by
    ext z
    simp only [hit, gain, Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff,
      Finset.mem_insert, exists_eq_or_imp]
    by_cases h : ∃ a ∈ S, a ∈ z.1 <;> simp [h]
  rw [he, Finset.card_union_of_disjoint]
  apply Finset.disjoint_left.mpr
  intro z hz hg
  exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hg).1).2 hz

private theorem coverage_step {n} (C : Finset (CycleKey n)) (S T : Finset (Fin n))
    (default : Fin n) (k : ℕ) (hk : T.card ≤ k) :
    (hit C T).card ≤ (hit C S).card + k * (gain C S (best default fun v => (gain C S v).card)).card := by
  let g := fun v => gain C S v
  let v := best default fun u => (g u).card
  have hsub : hit C T ⊆ hit C S ∪ T.biUnion g := by
    intro z hz
    by_cases hs : z ∈ hit C S
    · exact Finset.mem_union_left _ hs
    · obtain ⟨hC, a, ha, haz⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨a, ha, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hC, hs⟩, haz⟩⟩)
  have hc : (T.biUnion g).card ≤ k * (g v).card := calc
    _ ≤ ∑ v ∈ T, (g v).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ T, (g v).card := Finset.sum_le_sum fun u _ => le_best default (fun w => (g w).card) u
    _ = T.card * (g v).card := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hk
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left hc _))

private theorem budget {n} (C : Finset (CycleKey n)) (default : Fin n) (t : ℕ) :
    (greedy C default t).card ≤ t := by
  induction t with
  | zero => simp [greedy]
  | succ t ih => exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ih)

private theorem deficit {n} (C : Finset (CycleKey n)) (default : Fin n)
    (T : Finset (Fin n)) (k : ℕ) (hk : 0 < k) (hT : T.card ≤ k) (t : ℕ) :
    ((hit C T).card : ℚ) - (hit C (greedy C default t)).card ≤
      (1 - 1 / (k : ℚ)) ^ t * (hit C T).card := by
  have hkq : (0 : ℚ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℚ) ≤ k := by exact_mod_cast hk
  have hfactor : (0 : ℚ) ≤ 1 - 1 / k := by
    apply sub_nonneg.mpr
    exact (div_le_one hkq).mpr hk1
  induction t with
  | zero => simp [greedy, hit]
  | succ t ih =>
    let S := greedy C default t
    let v := best default fun a => (gain C S a).card
    have hstep : ((hit C T).card : ℚ) ≤ (hit C S).card + (k : ℚ) * (gain C S v).card := by
      exact_mod_cast coverage_step C S T default k hT
    have hm : ((hit C T).card : ℚ) - (hit C (insert v S)).card ≤
        (1 - 1 / (k : ℚ)) * ((hit C T).card - (hit C S).card) := by
      rw [hit_step, Nat.cast_add]
      field_simp [ne_of_gt hkq]
      nlinarith
    calc
      _ ≤ (1 - 1 / (k : ℚ)) * ((hit C T).card - (hit C S).card) := hm
      _ ≤ (1 - 1 / (k : ℚ)) * ((1 - 1 / (k : ℚ)) ^ t * (hit C T).card) :=
        mul_le_mul_of_nonneg_left ih hfactor
      _ = _ := by rw [pow_succ]; ring

private theorem candidate_iff {n k : ℕ} (T : Finset (Fin n)) :
    T ∈ candidates n k ↔ T.card ≤ k := by
  constructor
  · intro h
    obtain ⟨j, hj, hbody⟩ := List.mem_flatMap.mp h
    obtain ⟨ls, hls, rfl⟩ := List.mem_map.mp hbody
    have hh := List.mem_sublistsLen.mp hls
    exact (ls.toFinset_card_le.trans (le_of_eq hh.2)).trans
      ((Nat.le_of_lt_succ (List.mem_range.mp hj)).trans (min_le_left _ _))
  · intro h
    let ls := (List.finRange n).filter (fun i => decide (i ∈ T))
    have ht : ls.toFinset = T := by ext i; simp [ls]
    have hn : ls.Nodup := (List.nodup_finRange n).filter _
    have hl : ls.length = T.card := by rw [← ht, List.toFinset_card_of_nodup hn]
    have htn : T.card ≤ n := by simpa using T.card_le_univ
    apply List.mem_flatMap.mpr
    refine ⟨T.card, List.mem_range.mpr (Nat.lt_succ_of_le (le_min h htn)), ?_⟩
    exact List.mem_map.mpr ⟨ls, List.mem_sublistsLen.mpr ⟨List.filter_sublist, hl⟩, ht⟩

private theorem fold_admissible {α : Type} (score : α → ℕ) (P : α → Prop)
    (l : List α) (a : α) (ha : P a) (hl : ∀ b ∈ l, P b) :
    P (l.foldl (fun x y => if score x ≤ score y then y else x) a) := by
  induction l generalizing a with
  | nil => exact ha
  | cons x xs ih =>
    rw [List.foldl_cons]
    apply ih
    · split <;> first | exact ha | exact hl _ (by simp)
    · intro b hb; exact hl _ (List.mem_cons_of_mem _ hb)

theorem OMA.solution : type_of% @OMA.S_mo_51595.main := by
  intro n c G inst L v₀ k hk
  let C := cycles G L
  have hO : (optimum C k).card ≤ k := by
    apply fold_admissible (fun S => (hit C S).card) (fun S => S.card ≤ k)
    · simp
    · intro T hT; exact (candidate_iff T).mp hT
  refine ⟨hO, ?_, budget _ _ _, ?_⟩
  · intro T hT
    exact (fold_best (fun S => (hit C S).card) (candidates n k) ∅).2 T
      ((candidate_iff T).mpr hT)
  · change (1 - (1 - 1 / (k : ℚ)) ^ k) * (hit C (optimum C k)).card ≤
      ((hit C (greedy C v₀ k)).card : ℚ)
    have h := deficit C v₀ (optimum C k) k hk hO k
    linarith
