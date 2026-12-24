import OMAStatements.S_peca_medlin_comb_greedy_burning
import Mathlib

/-!
# Disproof of `peca-medlin-comb-greedy-burning`

We disprove Conjecture 2 of J. Peca-Medlin (`arXiv:2603.00304`, v1) using the explicit
counterexample `n = 4`, `m = 24`:
1. The comb `C_{4,24}` has burning number `b(C_{4,24}) ≤ 9`, witnessed by the 9-fire sequence
   `(1, 0), (1, 16), (3, 13), (2, 13), (0, 12), (0, 20), (2, 21), (3, 21), (3, 23)`
   with radii `8, 7, 6, 5, 4, 3, 2, 1, 0` (covering `32 + 15 + 13 + 11 + 9 + 7 + 5 + 3 + 1 = 96`
   vertices with zero overlap).
2. For every `S ∈ {0, 1, 2, 3}`, `greedyTime 4 24 S ≥ 10`:
   - Each greedy round of radius `r` reduces the total number of unburned vertices by at most
     `2r + 1`, so `T - 1` rounds reduce it by at most `(T - 1)^2`.
   - For `4 ≤ T ≤ 8`, the first fire leaves at least `64 > 49 ≥ (T - 1)^2` unburned vertices.
   - For `T = 9` and `S ∈ {0, 3}`, the first fire leaves `15 + 16 + 17 + 18 = 66 > 64 = 8^2`
     unburned vertices.
   - For `T = 9` and `S ∈ {1, 2}`, the unburned segment lengths start at `[16, 15, 16, 17]`
     (or `[17, 16, 15, 16]`). Because the greedy rule reduces the chosen interval segment's
     length by `2r + 1` (truncated at `0`), running radii `7, 6, …, 0` wastes 1 unit of
     coverage when reducing length `6` with capacity `7`, leaving one unburned vertex.
-/

namespace PecaMedlinDisproof

open OMA.S_peca_medlin_comb_greedy_burning

private lemma comb_adj_tooth {n m : ℕ} (j : Fin n) (a b : Fin m)
    (h : a.val + 1 = b.val) : (comb n m).Adj (j, a) (j, b) := by
  rw [comb, SimpleGraph.fromRel_adj]
  refine ⟨?_, Or.inl (Or.inl ⟨rfl, h⟩)⟩
  intro heq
  have : a.val = b.val := congrArg (fun p => p.2.val) heq
  omega

private lemma comb_adj_spine {n m : ℕ} (hm : 0 < m) (a b : Fin n)
    (h : a.val + 1 = b.val) : (comb n m).Adj (a, ⟨0, hm⟩) (b, ⟨0, hm⟩) := by
  rw [comb, SimpleGraph.fromRel_adj]
  refine ⟨?_, Or.inl (Or.inr ⟨rfl, rfl, h⟩)⟩
  intro heq
  have : a.val = b.val := congrArg (fun p => p.1.val) heq
  omega

private lemma edist_tooth_le_sub {n m : ℕ} (j : Fin n) :
    ∀ (d : ℕ) (a b : Fin m), b.val - a.val = d → a.val ≤ b.val →
      (comb n m).edist (j, a) (j, b) ≤ (d : ℕ∞)
  | 0, a, b, hd, hle => by
    have hab : a = b := Fin.ext (by omega)
    subst hab
    simp
  | d + 1, a, b, hd, hle => by
    let c : Fin m := ⟨b.val - 1, by omega⟩
    have ih := edist_tooth_le_sub j d a c (by dsimp [c]; omega) (by dsimp [c]; omega)
    have hstep : (comb n m).edist (j, c) (j, b) ≤ 1 :=
      le_of_eq (SimpleGraph.edist_eq_one_iff_adj.mpr (comb_adj_tooth j c b (by dsimp [c]; omega)))
    calc (comb n m).edist (j, a) (j, b)
        ≤ (comb n m).edist (j, a) (j, c) + (comb n m).edist (j, c) (j, b) :=
          SimpleGraph.edist_triangle
      _ ≤ (d : ℕ∞) + 1 := add_le_add ih hstep
      _ = ((d + 1 : ℕ) : ℕ∞) := by push_cast; rfl

private lemma edist_tooth_le {n m : ℕ} (j : Fin n) (a b : Fin m) :
    (comb n m).edist (j, a) (j, b) ≤ (Nat.dist a.val b.val : ℕ∞) := by
  by_cases h : a.val ≤ b.val
  · simpa [Nat.dist, Nat.sub_eq_zero_of_le h] using edist_tooth_le_sub j (b.val - a.val) a b rfl h
  · rw [SimpleGraph.edist_comm]
    have h' : b.val ≤ a.val := by omega
    simpa [Nat.dist, Nat.dist_comm, Nat.sub_eq_zero_of_le h'] using
      edist_tooth_le_sub j (a.val - b.val) b a rfl h'

private lemma edist_spine_le_sub {n m : ℕ} (hm : 0 < m) :
    ∀ (d : ℕ) (a b : Fin n), b.val - a.val = d → a.val ≤ b.val →
      (comb n m).edist (a, ⟨0, hm⟩) (b, ⟨0, hm⟩) ≤ (d : ℕ∞)
  | 0, a, b, hd, hle => by
    have hab : a = b := Fin.ext (by omega)
    subst hab
    simp
  | d + 1, a, b, hd, hle => by
    let c : Fin n := ⟨b.val - 1, by omega⟩
    have ih := edist_spine_le_sub hm d a c (by dsimp [c]; omega) (by dsimp [c]; omega)
    have hstep : (comb n m).edist (c, ⟨0, hm⟩) (b, ⟨0, hm⟩) ≤ 1 :=
      le_of_eq (SimpleGraph.edist_eq_one_iff_adj.mpr (comb_adj_spine hm c b (by dsimp [c]; omega)))
    calc (comb n m).edist (a, ⟨0, hm⟩) (b, ⟨0, hm⟩)
        ≤ (comb n m).edist (a, ⟨0, hm⟩) (c, ⟨0, hm⟩) +
            (comb n m).edist (c, ⟨0, hm⟩) (b, ⟨0, hm⟩) :=
          SimpleGraph.edist_triangle
      _ ≤ (d : ℕ∞) + 1 := add_le_add ih hstep
      _ = ((d + 1 : ℕ) : ℕ∞) := by push_cast; rfl

private lemma edist_spine_le {n m : ℕ} (hm : 0 < m) (a b : Fin n) :
    (comb n m).edist (a, ⟨0, hm⟩) (b, ⟨0, hm⟩) ≤ (Nat.dist a.val b.val : ℕ∞) := by
  by_cases h : a.val ≤ b.val
  · simpa [Nat.dist, Nat.sub_eq_zero_of_le h] using edist_spine_le_sub hm (b.val - a.val) a b rfl h
  · rw [SimpleGraph.edist_comm]
    have h' : b.val ≤ a.val := by omega
    simpa [Nat.dist, Nat.dist_comm, Nat.sub_eq_zero_of_le h'] using
      edist_spine_le_sub hm (a.val - b.val) b a rfl h'

private lemma edist_from_spine_le {n m : ℕ} (hm : 0 < m) (S j : Fin n) (i : Fin m) :
    (comb n m).edist (S, ⟨0, hm⟩) (j, i) ≤ ((Nat.dist S.val j.val + i.val : ℕ) : ℕ∞) := by
  calc (comb n m).edist (S, ⟨0, hm⟩) (j, i)
      ≤ (comb n m).edist (S, ⟨0, hm⟩) (j, ⟨0, hm⟩) +
          (comb n m).edist (j, ⟨0, hm⟩) (j, i) := SimpleGraph.edist_triangle
    _ ≤ (Nat.dist S.val j.val : ℕ∞) + (Nat.dist 0 i.val : ℕ∞) :=
        add_le_add (edist_spine_le hm S j) (edist_tooth_le j ⟨0, hm⟩ i)
    _ = ((Nat.dist S.val j.val + i.val : ℕ) : ℕ∞) := by
        simp [Nat.dist]

private def witnessFire : Fin 9 → Fin 4 × Fin 24
  | ⟨0, _⟩ => (1, 0)
  | ⟨1, _⟩ => (1, 16)
  | ⟨2, _⟩ => (3, 13)
  | ⟨3, _⟩ => (2, 13)
  | ⟨4, _⟩ => (0, 12)
  | ⟨5, _⟩ => (0, 20)
  | ⟨6, _⟩ => (2, 21)
  | ⟨7, _⟩ => (3, 21)
  | ⟨8, _⟩ => (3, 23)

private lemma burningNumber_comb_4_24_le : burningNumber (comb 4 24) ≤ 9 := by
  apply Nat.sInf_le
  refine ⟨witnessFire, ?_⟩
  rintro ⟨j, i⟩
  have hm : 0 < 24 := by decide
  have hi : i.val < 24 := i.isLt
  fin_cases j
  · by_cases h1 : i.val ≤ 7
    · refine ⟨⟨0, by decide⟩, le_trans (edist_from_spine_le hm 1 0 i) ?_⟩
      exact_mod_cast (show Nat.dist 1 0 + i.val ≤ 9 - 1 - 0 by unfold Nat.dist; omega)
    · by_cases h2 : i.val ≤ 16
      · refine ⟨⟨4, by decide⟩, le_trans (edist_tooth_le 0 12 i) ?_⟩
        exact_mod_cast (show Nat.dist 12 i.val ≤ 9 - 1 - 4 by unfold Nat.dist; omega)
      · refine ⟨⟨5, by decide⟩, le_trans (edist_tooth_le 0 20 i) ?_⟩
        exact_mod_cast (show Nat.dist 20 i.val ≤ 9 - 1 - 5 by unfold Nat.dist; omega)
  · by_cases h1 : i.val ≤ 8
    · refine ⟨⟨0, by decide⟩, le_trans (edist_from_spine_le hm 1 1 i) ?_⟩
      exact_mod_cast (show Nat.dist 1 1 + i.val ≤ 9 - 1 - 0 by unfold Nat.dist; omega)
    · refine ⟨⟨1, by decide⟩, le_trans (edist_tooth_le 1 16 i) ?_⟩
      exact_mod_cast (show Nat.dist 16 i.val ≤ 9 - 1 - 1 by unfold Nat.dist; omega)
  · by_cases h1 : i.val ≤ 7
    · refine ⟨⟨0, by decide⟩, le_trans (edist_from_spine_le hm 1 2 i) ?_⟩
      exact_mod_cast (show Nat.dist 1 2 + i.val ≤ 9 - 1 - 0 by unfold Nat.dist; omega)
    · by_cases h2 : i.val ≤ 18
      · refine ⟨⟨3, by decide⟩, le_trans (edist_tooth_le 2 13 i) ?_⟩
        exact_mod_cast (show Nat.dist 13 i.val ≤ 9 - 1 - 3 by unfold Nat.dist; omega)
      · refine ⟨⟨6, by decide⟩, le_trans (edist_tooth_le 2 21 i) ?_⟩
        exact_mod_cast (show Nat.dist 21 i.val ≤ 9 - 1 - 6 by unfold Nat.dist; omega)
  · by_cases h1 : i.val ≤ 6
    · refine ⟨⟨0, by decide⟩, le_trans (edist_from_spine_le hm 1 3 i) ?_⟩
      exact_mod_cast (show Nat.dist 1 3 + i.val ≤ 9 - 1 - 0 by unfold Nat.dist; omega)
    · by_cases h2 : i.val ≤ 19
      · refine ⟨⟨2, by decide⟩, le_trans (edist_tooth_le 3 13 i) ?_⟩
        exact_mod_cast (show Nat.dist 13 i.val ≤ 9 - 1 - 2 by unfold Nat.dist; omega)
      · by_cases h3 : i.val ≤ 22
        · refine ⟨⟨7, by decide⟩, le_trans (edist_tooth_le 3 21 i) ?_⟩
          exact_mod_cast (show Nat.dist 21 i.val ≤ 9 - 1 - 7 by unfold Nat.dist; omega)
        · refine ⟨⟨8, by decide⟩, le_trans (edist_tooth_le 3 23 i) ?_⟩
          exact_mod_cast (show Nat.dist 23 i.val ≤ 9 - 1 - 8 by unfold Nat.dist; omega)

private lemma sum_map_set_add {α : Type*} (L : List α) (f : α → ℕ) (a : α) :
    ∀ (j : ℕ) (hj : j < L.length),
      ((L.set j a).map f).sum + f L[j] = (L.map f).sum + f a
  | 0, hj => by
    cases L with
    | nil => cases hj
    | cons x xs => simp; omega
  | j + 1, hj => by
    cases L with
    | nil => cases hj
    | cons x xs =>
      have hj' : j < xs.length := by simpa using hj
      have ih := sum_map_set_add xs f a j hj'
      simp only [List.set_cons_succ, List.map_cons, List.sum_cons, List.getElem_cons_succ]
      omega

private lemma card_le_filter_add (P : Finset ℕ) (x r : ℕ) :
    P.card ≤ (P.filter fun i => x + r < i ∨ i + r < x).card + (2 * r + 1) := by
  have hpart := Finset.card_filter_add_card_filter_not (s := P)
    (p := fun i => x + r < i ∨ i + r < x)
  have hsub : P.filter (fun i => ¬(x + r < i ∨ i + r < x)) ⊆ Finset.Icc (x - r) (x + r) := by
    intro i hi
    simp only [Finset.mem_filter, not_or, not_lt] at hi
    rw [Finset.mem_Icc]
    omega
  have hcard : (P.filter fun i => ¬(x + r < i ∨ i + r < x)).card ≤ 2 * r + 1 := by
    calc (P.filter fun i => ¬(x + r < i ∨ i + r < x)).card
        ≤ (Finset.Icc (x - r) (x + r)).card := Finset.card_le_card hsub
      _ = x + r + 1 - (x - r) := Nat.card_Icc _ _
      _ ≤ 2 * r + 1 := by omega
  omega

private lemma sum_card_le_greedyStep (r : ℕ) (segs : List (Finset ℕ)) :
    (segs.map Finset.card).sum ≤ ((greedyStep r segs).map Finset.card).sum + (2 * r + 1) := by
  unfold greedyStep
  cases harg : (List.finRange segs.length).argmax (fun j => segs[j].card) with
  | none => dsimp; omega
  | some j =>
    dsimp only
    by_cases hne : segs[j].Nonempty
    · rw [dif_pos hne]
      set x := if r + 1 ≤ segs[j].card then segs[j].min' hne + r else segs[j].max' hne
      set P' := segs[j].filter fun i => x + r < i ∨ i + r < x
      have hset := sum_map_set_add segs Finset.card P' j.val j.isLt
      have hfilt := card_le_filter_add segs[j] x r
      have hcj : segs[j.val].card = segs[j].card := rfl
      rw [hcj] at hset
      have hP' : P' = segs[j].filter (fun i => x + r < i ∨ i + r < x) := rfl
      rw [← hP'] at hfilt
      omega
    · rw [dif_neg hne]
      omega

private lemma sum_card_le_greedyRounds :
    ∀ (r : ℕ) (segs : List (Finset ℕ)),
      (segs.map Finset.card).sum ≤ ((greedyRounds r segs).map Finset.card).sum + r * r
  | 0, segs => by simp [greedyRounds]
  | r + 1, segs => by
    simp only [greedyRounds]
    have h1 := sum_card_le_greedyStep r segs
    have h2 := sum_card_le_greedyRounds r (greedyStep r segs)
    nlinarith

private lemma greedyStep_all_empty (r : ℕ) (segs : List (Finset ℕ))
    (h : ∀ P ∈ segs, P = ∅) : ∀ P ∈ greedyStep r segs, P = ∅ := by
  unfold greedyStep
  cases harg : (List.finRange segs.length).argmax (fun j => segs[j].card) with
  | none => simpa
  | some j =>
    dsimp only
    by_cases hne : segs[j].Nonempty
    · exfalso
      have hemp : segs[j] = ∅ := h _ (List.getElem_mem j.isLt)
      rw [hemp] at hne
      exact Finset.not_nonempty_empty hne
    · rw [dif_neg hne]
      exact h

private lemma greedyRounds_all_empty :
    ∀ (r : ℕ) (segs : List (Finset ℕ)),
      (∀ P ∈ segs, P = ∅) → ∀ P ∈ greedyRounds r segs, P = ∅
  | 0, _segs, h => h
  | r + 1, segs, h => greedyRounds_all_empty r (greedyStep r segs) (greedyStep_all_empty r segs h)

private lemma greedyTime_4_24_nonempty (S : Fin 4) :
    {T : ℕ | 4 ≤ T ∧ GreedySucceeds 4 24 T S}.Nonempty := by
  refine ⟨28, by decide, ?_⟩
  apply greedyRounds_all_empty
  intro P hP
  simp only [List.mem_map, List.mem_finRange, true_and] at hP
  rcases hP with ⟨j, rfl⟩
  ext i
  simp only [firstSegments, Finset.mem_filter, Finset.mem_range, Finset.notMem_empty,
    iff_false, not_and, not_lt]
  intro hi
  have := j.isLt
  have := S.isLt
  unfold Nat.dist
  omega

private lemma firstSegments_eq_Ico {n : ℕ} (m T : ℕ) (hT : 1 ≤ T) (S j : Fin n) :
    firstSegments m T S j = Finset.Ico (T - Nat.dist j.val S.val) m := by
  ext i
  simp only [firstSegments, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  omega

private def IsInterval (P : Finset ℕ) : Prop := ∃ a b, P = Finset.Ico a b

private lemma isInterval_and_card_filter (P : Finset ℕ) (hI : IsInterval P) (r : ℕ) (h : P.Nonempty) :
    let x := if r + 1 ≤ P.card then P.min' h + r else P.max' h
    let P' := P.filter fun i => x + r < i ∨ i + r < x
    IsInterval P' ∧ P'.card = P.card - (2 * r + 1) := by
  rcases hI with ⟨a, b, rfl⟩
  have hab : a < b := by
    rcases h with ⟨k, hk⟩
    simp only [Finset.mem_Ico] at hk
    omega
  have hcard : (Finset.Ico a b).card = b - a := Nat.card_Ico a b
  have hmin : (Finset.Ico a b).min' h = a := by
    apply le_antisymm
    · exact Finset.min'_le _ a (Finset.mem_Ico.mpr ⟨le_rfl, hab⟩)
    · exact (Finset.le_min'_iff _ h).mpr (fun y hy => (Finset.mem_Ico.mp hy).1)
  have hmax : (Finset.Ico a b).max' h = b - 1 := by
    apply le_antisymm
    · exact (Finset.max'_le_iff _ h).mpr (fun y hy => by
        have := (Finset.mem_Ico.mp hy).2; omega)
    · exact Finset.le_max' _ (b - 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
  dsimp only
  rw [hcard, hmin, hmax]
  split_ifs with hlen
  · have heq : (Finset.Ico a b).filter (fun i => a + r + r < i ∨ i + r < a + r) =
        Finset.Ico (a + (2 * r + 1)) b := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_Ico]
      omega
    rw [heq]
    refine ⟨⟨a + (2 * r + 1), b, rfl⟩, ?_⟩
    rw [Nat.card_Ico]
    omega
  · have heq : (Finset.Ico a b).filter (fun i => b - 1 + r < i ∨ i + r < b - 1) = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.notMem_empty, iff_false]
      omega
    rw [heq]
    refine ⟨⟨0, 0, by simp⟩, ?_⟩
    simp
    omega

private def lenStep (r : ℕ) (lens : List ℕ) : List ℕ :=
  match (List.finRange lens.length).argmax (fun j => lens[j]) with
  | none => lens
  | some j => lens.set j (lens[j] - (2 * r + 1))

private def lenRounds : ℕ → List ℕ → List ℕ
  | 0, lens => lens
  | r + 1, lens => lenRounds r (lenStep r lens)

private lemma argmax_finRange_map_val (L : List (Finset ℕ)) :
    ((List.finRange (L.map Finset.card).length).argmax (fun j => (L.map Finset.card)[j])).map Fin.val =
      ((List.finRange L.length).argmax (fun j => L[j].card)).map Fin.val := by
  have hlen : (L.map Finset.card).length = L.length := List.length_map _
  have hgen : ∀ (n m : ℕ) (h : n = m) (f : Fin n → ℕ) (g : Fin m → ℕ),
      (∀ i : Fin n, f i = g (i.cast h)) →
      ((List.finRange n).argmax f).map Fin.val = ((List.finRange m).argmax g).map Fin.val := by
    intro n m h f g hfg
    subst h
    have : f = g := funext hfg
    subst this
    rfl
  exact hgen _ _ hlen _ _ (fun i => by simp)

private lemma greedyStep_isInterval_and_card (r : ℕ) (segs : List (Finset ℕ))
    (hI : ∀ P ∈ segs, IsInterval P) :
    (∀ P ∈ greedyStep r segs, IsInterval P) ∧
      (greedyStep r segs).map Finset.card = lenStep r (segs.map Finset.card) := by
  unfold greedyStep lenStep
  have harg := argmax_finRange_map_val segs
  cases h1 : (List.finRange segs.length).argmax (fun j => segs[j].card) with
  | none =>
    rw [h1] at harg
    simp only [Option.map_none] at harg
    cases h2 : (List.finRange (segs.map Finset.card).length).argmax (fun j => (segs.map Finset.card)[j]) with
    | none => exact ⟨hI, rfl⟩
    | some k => rw [h2] at harg; simp at harg
  | some j =>
    rw [h1] at harg
    simp only [Option.map_some] at harg
    cases h2 : (List.finRange (segs.map Finset.card).length).argmax (fun j => (segs.map Finset.card)[j]) with
    | none => rw [h2] at harg; simp at harg
    | some k =>
      rw [h2] at harg
      simp only [Option.map_some, Option.some.injEq] at harg
      dsimp only
      have hk_card : (segs.map Finset.card)[k] = segs[j].card := by
        simp [harg]
      by_cases hne : segs[j].Nonempty
      · rw [dif_pos hne]
        have ⟨hI', hcard'⟩ := isInterval_and_card_filter segs[j]
          (hI segs[j] (List.getElem_mem j.isLt)) r hne
        constructor
        · intro P hP
          rcases List.mem_or_eq_of_mem_set hP with hmem | rfl
          · exact hI P hmem
          · exact hI'
        · rw [List.map_set, hk_card, harg]
          congr 1
      · rw [dif_neg hne]
        refine ⟨hI, ?_⟩
        have hemp : segs[j] = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        have hz : segs[j].card = 0 := by simp [hemp]
        rw [hk_card, hz, Nat.zero_sub, harg]
        have hset_eq : (segs.map Finset.card).set j.val 0 = segs.map Finset.card := by
          apply List.ext_getElem
          · simp
          · intro idx hidx1 hidx2
            by_cases heq : j.val = idx
            · subst heq; simp; exact hz.symm
            · simp [List.getElem_set_ne heq]
        exact hset_eq.symm

private lemma map_card_greedyRounds :
    ∀ (r : ℕ) (segs : List (Finset ℕ)),
      (∀ P ∈ segs, IsInterval P) →
      (greedyRounds r segs).map Finset.card = lenRounds r (segs.map Finset.card)
  | 0, segs, _ => rfl
  | r + 1, segs, hI => by
    simp only [greedyRounds, lenRounds]
    have ⟨hI', hcard'⟩ := greedyStep_isInterval_and_card r segs hI
    rw [map_card_greedyRounds r (greedyStep r segs) hI', hcard']

private lemma not_greedySucceeds_4_24 (T : ℕ) (hT1 : 4 ≤ T) (hT2 : T ≤ 9) (S : Fin 4) :
    ¬ GreedySucceeds 4 24 T S := by
  intro hs
  set init := (List.finRange 4).map (firstSegments 24 T S)
  have hsum_zero : ((greedyRounds (T - 1) init).map Finset.card).sum = 0 := by
    apply List.sum_eq_zero
    intro c hc
    simp only [List.mem_map] at hc
    rcases hc with ⟨P, hP, rfl⟩
    rw [hs P hP]
    simp
  have hbound : (init.map Finset.card).sum ≤ (T - 1) * (T - 1) := by
    have h := sum_card_le_greedyRounds (T - 1) init
    omega
  have hcard_init : init.map Finset.card =
      (List.finRange 4).map (fun j => 24 - (T - Nat.dist j.val S.val)) := by
    simp only [init, List.map_map, Function.comp_def]
    refine List.map_congr_left ?_
    intro j _
    rw [firstSegments_eq_Ico 24 T (by omega) S j, Nat.card_Ico]
  by_cases hT9 : T < 9
  · rw [hcard_init] at hbound
    simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil] at hbound
    have hS := S.isLt
    interval_cases T <;> fin_cases S <;> (unfold Nat.dist at hbound; dsimp at hbound; omega)
  · have hTeq : T = 9 := by omega
    subst hTeq
    rw [hcard_init] at hbound
    have hI : ∀ P ∈ init, IsInterval P := by
      intro P hP
      simp only [init, List.mem_map, List.mem_finRange, true_and] at hP
      rcases hP with ⟨j, rfl⟩
      exact ⟨9 - Nat.dist j.val S.val, 24, firstSegments_eq_Ico 24 9 (by decide) S j⟩
    have hlen := map_card_greedyRounds 8 init hI
    have hzeros : (greedyRounds 8 init).map Finset.card =
        List.replicate (greedyRounds 8 init).length 0 := by
      refine List.eq_replicate_iff.mpr ⟨by simp, ?_⟩
      intro c hc
      simp only [List.mem_map] at hc
      rcases hc with ⟨P, hP, rfl⟩
      rw [hs P hP]
      simp
    have hzero_all : ∀ x ∈ lenRounds 8 (init.map Finset.card), x = 0 := by
      intro x hx
      rw [← hlen, hzeros] at hx
      exact List.eq_of_mem_replicate hx
    fin_cases S
    · simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil] at hbound
      unfold Nat.dist at hbound
      dsimp at hbound
      omega
    · have hinit1 : init.map Finset.card = [16, 15, 16, 17] := by
        rw [hcard_init]; decide
      have hres1 : lenRounds 8 [16, 15, 16, 17] = [0, 0, 0, 1] := by decide
      rw [hinit1, hres1] at hzero_all
      have : (1 : ℕ) = 0 := hzero_all 1 (by decide)
      omega
    · have hinit2 : init.map Finset.card = [17, 16, 15, 16] := by
        rw [hcard_init]; decide
      have hres2 : lenRounds 8 [17, 16, 15, 16] = [1, 0, 0, 0] := by decide
      rw [hinit2, hres2] at hzero_all
      have : (1 : ℕ) = 0 := hzero_all 1 (by decide)
      omega
    · simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil] at hbound
      unfold Nat.dist at hbound
      dsimp at hbound
      omega

private lemma ten_le_greedyTime (S : Fin 4) : 10 ≤ greedyTime 4 24 S := by
  apply le_csInf (greedyTime_4_24_nonempty S)
  intro T hT
  by_contra hlt
  exact not_greedySucceeds_4_24 T hT.1 (by omega) S hT.2

end PecaMedlinDisproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_peca_medlin_comb_greedy_burning.main) := by
  intro h
  have heq := h 4 24 (by decide) (by decide)
  have hle : OMA.S_peca_medlin_comb_greedy_burning.burningNumber
      (OMA.S_peca_medlin_comb_greedy_burning.comb 4 24) ≤ 9 :=
    PecaMedlinDisproof.burningNumber_comb_4_24_le
  have hge : 10 ≤ ⨅ S : Fin 4, OMA.S_peca_medlin_comb_greedy_burning.greedyTime 4 24 S :=
    le_ciInf PecaMedlinDisproof.ten_le_greedyTime
  omega
