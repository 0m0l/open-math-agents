import OMAReductions.R_oeis_a103469_R1

-- Step oeis-a103469.R1.H1: hypothesis H1 of reduction oeis-a103469.R1
-- Credit: @theopavlove
-- H1 := ∀ n : ℕ, 3 < n →   n - (n / 2 + (((n - 1) / 3 + 1) / 2)) + 1 ≤ Nat.card (graph n).ConnectedComponent
--
-- Plan of the proof.
-- Write par v for the Collatz step of v, when it stays in {1, ..., n}, and Par for the induced
-- endomap of Option (Fin n) (none is a fixed point). Two vertices are adjacent in graph n exactly
-- when one is the parent of the other.
-- 1. If r has no parent and x is connected to r, then iterating the parent map from x reaches r
--    (induction on the walk). Hence two different parentless vertices are never connected.
-- 2. The vertices 1, 2, 4 form the cycle 1 -> 4 -> 2 -> 1, so the parent iterates of 1 never
--    reach a parentless vertex. Hence vertex 1 is in no component that contains one.
-- 3. Therefore components >= (#parentless vertices) + 1.
-- 4. A vertex has no parent exactly when it is odd and its triple exceeds n, so the parentless
--    vertices are the odd m in ((n-1)/3, n]; counting them by m = 2j+1 gives (n-1)/2 + 1 - ((n-1)/3+1)/2.

namespace W4

open OMA.S_oeis_a103469

lemma step_pos {m : ℕ} (hm : 1 ≤ m) : 1 ≤ step m := by
  unfold step
  split_ifs with h
  · obtain ⟨k, rfl⟩ := h
    omega
  · omega

lemma step_ne {m : ℕ} (hm : 1 ≤ m) : step m ≠ m := by
  unfold step
  split_ifs with h
  · omega
  · omega

/-- The parent of a vertex: the Collatz step, when it stays inside `{1, ..., n}`. -/
def par (n : ℕ) (v : Fin n) : Option (Fin n) :=
  if h : step (v.val + 1) ≤ n then
    some ⟨step (v.val + 1) - 1, by have := step_pos (show 1 ≤ v.val + 1 by omega); omega⟩
  else none

lemma par_val_of_eq_some {n : ℕ} {v w : Fin n} (h : par n v = some w) :
    step (v.val + 1) = w.val + 1 := by
  have hsp : 1 ≤ step (v.val + 1) := step_pos (by omega)
  unfold par at h
  by_cases hle : step (v.val + 1) ≤ n
  · rw [dif_pos hle] at h
    simp only [Option.some.injEq] at h
    subst h
    exact (Nat.sub_add_cancel hsp).symm
  · rw [dif_neg hle] at h
    exact absurd h (by simp)

lemma par_eq_some_of_val {n : ℕ} {v w : Fin n}
    (h : step (v.val + 1) = w.val + 1) : par n v = some w := by
  have hsp : 1 ≤ step (v.val + 1) := step_pos (by omega)
  have hle : step (v.val + 1) ≤ n := by
    rw [h]
    exact Nat.succ_le_of_lt w.isLt
  unfold par
  rw [dif_pos hle]
  simp only [Option.some.injEq]
  apply Fin.ext
  simp
  omega

lemma par_none_iff {n : ℕ} {v : Fin n} :
    par n v = none ↔ n < step (v.val + 1) := by
  unfold par
  by_cases hle : step (v.val + 1) ≤ n
  · rw [dif_pos hle]
    simp only [reduceCtorEq, false_iff]
    omega
  · rw [dif_neg hle]
    simp only [true_iff]
    omega

/-- The parent map, as an endomap of `Option (Fin n)`. -/
def Par (n : ℕ) : Option (Fin n) → Option (Fin n)
  | none => none
  | some v => par n v

@[simp] lemma Par_none (n : ℕ) : Par n none = none := rfl
@[simp] lemma Par_some (n : ℕ) (v : Fin n) : Par n (some v) = par n v := rfl

lemma Par_iterate_none (n : ℕ) : ∀ j : ℕ, ((Par n)^[j]) none = none
  | 0 => rfl
  | j + 1 => by rw [Function.iterate_succ_apply', Par_iterate_none n j, Par_none]

lemma adj_iff {n : ℕ} {u v : Fin n} :
    (graph n).Adj u v ↔ par n u = some v ∨ par n v = some u := by
  have key : ∀ {a b : Fin n}, step (a.val + 1) = b.val + 1 → (graph n).Adj a b := by
    intro a b h
    refine ⟨?_, Or.inl h⟩
    intro hab
    have hm : 1 ≤ a.val + 1 := by omega
    exact step_ne hm (by rw [h, hab])
  constructor
  · rintro ⟨-, h | h⟩
    · exact Or.inl (par_eq_some_of_val h)
    · exact Or.inr (par_eq_some_of_val h)
  · rintro (h | h)
    · exact key (par_val_of_eq_some h)
    · exact (key (par_val_of_eq_some h)).symm

/-- From a vertex, iterating the parent map reaches every root it is connected to. -/
lemma walk_iterate {n : ℕ} {x r : Fin n} (hr : par n r = none) (w : (graph n).Walk x r) :
    ∃ k : ℕ, ((Par n)^[k]) (some x) = some r := by
  induction w with
  | nil => exact ⟨0, rfl⟩
  | cons hadj w ih =>
    obtain ⟨k, hk⟩ := ih hr
    rcases (adj_iff.mp hadj) with hpa | hpz
    · refine ⟨k + 1, ?_⟩
      rw [Function.iterate_succ_apply, Par_some, hpa]
      exact hk
    · cases k with
      | zero =>
        simp only [Function.iterate_zero, id, Option.some.injEq] at hk
        rw [← hk, hpz] at hr
        exact absurd hr (by simp)
      | succ k' =>
        refine ⟨k', ?_⟩
        rw [Function.iterate_succ_apply, Par_some, hpz] at hk
        exact hk

lemma exists_iterate_eq_of_reachable {n : ℕ} {x r : Fin n} (hr : par n r = none)
    (h : (graph n).Reachable x r) : ∃ k : ℕ, ((Par n)^[k]) (some x) = some r := by
  obtain ⟨w⟩ := h
  exact walk_iterate hr w

lemma roots_distinct {n : ℕ} {r r' : Fin n} (hr : par n r = none) (hr' : par n r' = none)
    (h : (graph n).Reachable r r') : r = r' := by
  obtain ⟨k, hk⟩ := exists_iterate_eq_of_reachable (x := r) (r := r') hr' h
  cases k with
  | zero => simpa using hk
  | succ k' =>
    rw [Function.iterate_succ_apply, Par_some, hr, Par_iterate_none] at hk
    exact absurd hk (by simp)


/-- The vertices representing 1, 2 and 4. -/
def v1 (n : ℕ) (hn : 3 < n) : Fin n := ⟨0, by omega⟩
def v2 (n : ℕ) (hn : 3 < n) : Fin n := ⟨1, by omega⟩
def v4 (n : ℕ) (hn : 3 < n) : Fin n := ⟨3, hn⟩

lemma not_even_one : ¬ Even 1 := by rintro ⟨r, hr⟩; omega
lemma even_two : Even 2 := ⟨1, rfl⟩
lemma even_four : Even 4 := ⟨2, rfl⟩

lemma step_one : step 1 = 4 := by unfold step; rw [if_neg not_even_one]
lemma step_two : step 2 = 1 := by unfold step; rw [if_pos even_two]
lemma step_four : step 4 = 2 := by unfold step; rw [if_pos even_four]

lemma par_v1 {n : ℕ} (hn : 3 < n) : par n (v1 n hn) = some (v4 n hn) := by
  apply par_eq_some_of_val
  show step (0 + 1) = 3 + 1
  rw [step_one]

lemma par_v4 {n : ℕ} (hn : 3 < n) : par n (v4 n hn) = some (v2 n hn) := by
  apply par_eq_some_of_val
  show step (3 + 1) = 1 + 1
  rw [step_four]

lemma par_v2 {n : ℕ} (hn : 3 < n) : par n (v2 n hn) = some (v1 n hn) := by
  apply par_eq_some_of_val
  show step (1 + 1) = 0 + 1
  rw [step_two]

/-- The set `{1, 2, 4}` is closed under the parent map. -/
lemma par_cyc_closed {n : ℕ} (hn : 3 < n) {m : Fin n}
    (hm : m = v1 n hn ∨ m = v2 n hn ∨ m = v4 n hn) :
    ∃ m' : Fin n, par n m = some m' ∧ (m' = v1 n hn ∨ m' = v2 n hn ∨ m' = v4 n hn) := by
  rcases hm with rfl | rfl | rfl
  · exact ⟨v4 n hn, par_v1 hn, Or.inr (Or.inr rfl)⟩
  · exact ⟨v1 n hn, par_v2 hn, Or.inl rfl⟩
  · exact ⟨v2 n hn, par_v4 hn, Or.inr (Or.inl rfl)⟩

/-- Iterating the parent map from `1` stays inside the cycle `1 -> 4 -> 2 -> 1`. -/
lemma Par_iterate_cyc {n : ℕ} (hn : 3 < n) (k : ℕ) :
    ∃ m : Fin n, ((Par n)^[k]) (some (v1 n hn)) = some m ∧
      (m = v1 n hn ∨ m = v2 n hn ∨ m = v4 n hn) := by
  induction k with
  | zero => exact ⟨v1 n hn, rfl, Or.inl rfl⟩
  | succ k ih =>
    obtain ⟨m, hm, hmem⟩ := ih
    obtain ⟨m', hm', hmem'⟩ := par_cyc_closed hn hmem
    exact ⟨m', by rw [Function.iterate_succ_apply', hm, Par_some, hm'], hmem'⟩

lemma Par_iterate_v1_ne_none {n : ℕ} (hn : 3 < n) (k : ℕ) :
    ((Par n)^[k]) (some (v1 n hn)) ≠ none := by
  obtain ⟨m, hm, -⟩ := Par_iterate_cyc hn k
  rw [hm]
  simp

/-- Vertex `1` is on a cycle, so no root lies in its connected component. -/
lemma v1_not_reachable_root {n : ℕ} (hn : 3 < n) {r : Fin n} (hr : par n r = none) :
    ¬ (graph n).Reachable (v1 n hn) r := by
  intro h
  obtain ⟨k, hk⟩ := exists_iterate_eq_of_reachable (x := v1 n hn) (r := r) hr h
  obtain ⟨m', hm', -⟩ := Par_iterate_cyc hn (k + 1)
  rw [Function.iterate_succ_apply', hk, Par_some, hr] at hm'
  simp at hm'

lemma par_v1_ne_none {n : ℕ} (hn : 3 < n) : par n (v1 n hn) ≠ none := by
  rw [par_v1 hn]
  simp

/-- The vertices with no parent. -/
def roots (n : ℕ) : Finset (Fin n) := Finset.univ.filter (fun v => par n v = none)

lemma roots_card_add_one_le_components {n : ℕ} (hn : 3 < n) :
    (roots n).card + 1 ≤ Nat.card (graph n).ConnectedComponent := by
  classical
  have hv1 : v1 n hn ∉ roots n := by
    simp only [roots, Finset.mem_filter, Finset.mem_univ, true_and]
    exact par_v1_ne_none hn
  have hcard : (insert (v1 n hn) (roots n)).card = (roots n).card + 1 := by
    rw [Finset.card_insert_of_notMem hv1]
  have hinj : Set.InjOn (fun v : Fin n => (graph n).connectedComponentMk v)
      ↑(insert (v1 n hn) (roots n)) := by
    intro a ha b hb hab
    have hreach : (graph n).Reachable a b := SimpleGraph.ConnectedComponent.exact hab
    simp only [Finset.coe_insert, Set.mem_insert_iff, roots] at ha hb
    rcases ha with rfl | ha
    · rcases hb with rfl | hb
      · rfl
      · exact absurd hreach (v1_not_reachable_root hn (by simpa using hb))
    · rcases hb with rfl | hb
      · exact absurd hreach.symm (v1_not_reachable_root hn (by simpa using ha))
      · exact roots_distinct (by simpa using ha) (by simpa using hb) hreach
  have himage : ((insert (v1 n hn) (roots n)).image
      (fun v : Fin n => (graph n).connectedComponentMk v)).card =
      (insert (v1 n hn) (roots n)).card := Finset.card_image_of_injOn hinj
  have hle : (insert (v1 n hn) (roots n)).card ≤ Nat.card (graph n).ConnectedComponent := by
    rw [← himage, Nat.card_eq_fintype_card, ← Finset.card_univ]
    exact Finset.card_le_card (Finset.subset_univ _)
  omega


lemma step_of_even {m : ℕ} (h : Even m) : step m = m / 2 := by
  unfold step
  rw [if_pos h]

lemma step_of_not_even {m : ℕ} (h : ¬ Even m) : step m = 3 * m + 1 := by
  unfold step
  rw [if_neg h]

lemma step_gt_iff {m n : ℕ} (hmn : m ≤ n) :
    n < step m ↔ ¬ Even m ∧ n < 3 * m + 1 := by
  by_cases h : Even m
  · rw [step_of_even h]
    constructor
    · intro hn
      exact absurd hn (by omega)
    · rintro ⟨hne, -⟩
      exact absurd h hne
  · rw [step_of_not_even h]
    exact ⟨fun hn => ⟨h, hn⟩, fun x => x.2⟩

lemma div_three_lt_iff {m n : ℕ} (hn : 3 < n) : (n - 1) / 3 < m ↔ n < 3 * m + 1 := by
  constructor <;> intro h <;> omega

lemma mem_roots_iff {n : ℕ} (hn : 3 < n) {v : Fin n} :
    v ∈ roots n ↔ Odd (v.val + 1) ∧ (n - 1) / 3 < v.val + 1 := by
  have hmn : v.val + 1 ≤ n := by omega
  simp only [roots, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [par_none_iff, step_gt_iff hmn, div_three_lt_iff hn]
  constructor
  · rintro ⟨hne, h3⟩
    exact ⟨by rwa [← Nat.not_even_iff_odd], h3⟩
  · rintro ⟨hodd, h3⟩
    exact ⟨by rwa [Nat.not_even_iff_odd], h3⟩

lemma roots_card {n : ℕ} (hn : 3 < n) :
    (roots n).card = (n - 1) / 2 + 1 - ((n - 1) / 3 + 1) / 2 := by
  classical
  have h1 : (roots n).card
      = ((Finset.Icc 1 n).filter (fun m => Odd m ∧ (n - 1) / 3 < m)).card := by
    refine Finset.card_bij (fun v (_ : v ∈ roots n) => v.val + 1) ?_ ?_ ?_
    · intro v hv
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, (mem_roots_iff hn).mp hv⟩
    · intro v _ w _ h
      exact Fin.ext (by omega)
    · intro m hm
      obtain ⟨hmI, hodd, hq⟩ := Finset.mem_filter.mp hm
      obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hmI
      refine ⟨⟨m - 1, by omega⟩, ?_, ?_⟩
      · rw [mem_roots_iff hn]
        have hvm : (⟨m - 1, by omega⟩ : Fin n).val + 1 = m := by
          simp only [Fin.val_mk]; omega
        rw [hvm]
        exact ⟨hodd, hq⟩
      · simp only [Fin.val_mk]; omega
  have h2 : ((Finset.Icc 1 n).filter (fun m => Odd m ∧ (n - 1) / 3 < m)).card
      = (Finset.Icc (((n - 1) / 3 + 1) / 2) ((n - 1) / 2)).card := by
    refine Finset.card_bij (fun m (_ : m ∈ (Finset.Icc 1 n).filter
        (fun m => Odd m ∧ (n - 1) / 3 < m)) => (m - 1) / 2) ?_ ?_ ?_
    · intro m hm
      obtain ⟨hmI, hodd, hq⟩ := Finset.mem_filter.mp hm
      obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hmI
      obtain ⟨k, hk⟩ := hodd
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro a ha b hb h
      obtain ⟨haI, haodd, haq⟩ := Finset.mem_filter.mp ha
      obtain ⟨hbI, hbodd, hbq⟩ := Finset.mem_filter.mp hb
      obtain ⟨ka, hka⟩ := haodd
      obtain ⟨kb, hkb⟩ := hbodd
      omega
    · intro j hj
      obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
      refine ⟨2 * j + 1, ?_, by omega⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ⟨⟨j, by omega⟩, by omega⟩⟩
  rw [h1, h2]
  simp

theorem main_ineq (n : ℕ) (hn : 3 < n) :
    n - (n / 2 + (((n - 1) / 3 + 1) / 2)) + 1 ≤
      Nat.card (graph n).ConnectedComponent := by
  have hbound := roots_card_add_one_le_components hn
  have hcard := roots_card hn
  have hQ : ((n - 1) / 3 + 1) / 2 ≤ n := by omega
  have hhalf : (n - 1) / 2 + 1 = n - n / 2 := by omega
  omega

end W4

theorem OMA.solution : OMA.R_oeis_a103469_R1.H1 := by
  intro n hn
  exact W4.main_ineq n hn
