import OMAReductions.R_oeis_a322605_R1
import Mathlib

/-!
# oeis-a322605.R1.H1

The first Ulam numbers up to 47 are computed from the `sInf` definition (each `next` value is
the least admissible candidate, checked by the kernel). Every list `ulamL k` is strictly
decreasing, because the sum of its two largest entries has a unique representation, so later
entries exceed 47. Hence Ulam numbers up to 44 are exactly the listed ones and the property is
decided for `k ≤ 44`.
-/

namespace A322605F

open OMA.S_oeis_a322605

lemma next_eq (l : List ℕ) (v : ℕ) (h1 : l.headD 0 < v) (h2 : reps l v = 1)
    (h3 : ∀ p, p < v → l.headD 0 < p → reps l p ≠ 1) : next l = v := by
  unfold next
  have hv : v ∈ {p : ℕ | l.headD 0 < p ∧ reps l p = 1} := ⟨h1, h2⟩
  apply le_antisymm (Nat.sInf_le hv)
  apply le_csInf ⟨v, hv⟩
  intro p hp
  by_contra hlt
  push Not at hlt
  exact h3 p hlt hp.1 hp.2

lemma step (k : ℕ) (L : List ℕ) (v : ℕ) (h : ulamL k = L) (h1 : L.headD 0 < v)
    (h2 : reps L v = 1) (h3 : ∀ p, p < v → L.headD 0 < p → reps L p ≠ 1) :
    ulamL (k + 1) = v :: L := by
  show next (ulamL k) :: ulamL k = v :: L
  rw [h, next_eq L v h1 h2 h3]

lemma u0 : ulamL 0 = [2, 1] := rfl

lemma u1 : ulamL 1 = [3, 2, 1] :=
  step 0 _ 3 u0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma u2 : ulamL 2 = [4, 3, 2, 1] :=
  step 1 _ 4 u1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma u3 : ulamL 3 = [6, 4, 3, 2, 1] :=
  step 2 _ 6 u2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma u4 : ulamL 4 = [8, 6, 4, 3, 2, 1] :=
  step 3 _ 8 u3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma u5 : ulamL 5 = [11, 8, 6, 4, 3, 2, 1] :=
  step 4 _ 11 u4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma u6 : ulamL 6 = [13, 11, 8, 6, 4, 3, 2, 1] :=
  step 5 _ 13 u5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma u7 : ulamL 7 = [16, 13, 11, 8, 6, 4, 3, 2, 1] :=
  step 6 _ 16 u6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma u8 : ulamL 8 = [18, 16, 13, 11, 8, 6, 4, 3, 2, 1] :=
  step 7 _ 18 u7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma u9 : ulamL 9 = [26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] :=
  step 8 _ 26 u8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma u10 : ulamL 10 = [28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] :=
  step 9 _ 28 u9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma u11 : ulamL 11 = [36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] :=
  step 10 _ 36 u10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma u12 : ulamL 12 = [38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] :=
  step 11 _ 38 u11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma u13 : ulamL 13 = [47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] :=
  step 12 _ 47 u12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def LK : List ℕ := [47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1]

lemma reps_top (a b : ℕ) (t : List ℕ) (hs : (a :: b :: t).Pairwise (· > ·)) :
    reps (a :: b :: t) (b + a) = 1 := by
  unfold reps
  rw [Finset.card_eq_one]
  refine ⟨(b, a), ?_⟩
  have hab : b < a := (List.pairwise_cons.mp hs).1 b (by simp)
  have hbt : ∀ z ∈ t, b > z := (List.pairwise_cons.mp (List.pairwise_cons.mp hs).2).1
  ext ⟨x, y⟩
  simp only [Finset.mem_filter, Finset.mem_product, List.mem_toFinset, Finset.mem_singleton,
    Prod.mk.injEq]
  constructor
  · rintro ⟨⟨hx, hy⟩, hxy, hsum⟩
    have hx' : x = a ∨ x = b ∨ x < b := by
      rcases List.mem_cons.mp hx with h | h
      · exact Or.inl h
      · rcases List.mem_cons.mp h with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (hbt x h))
    have hy' : y = a ∨ y = b ∨ y < b := by
      rcases List.mem_cons.mp hy with h | h
      · exact Or.inl h
      · rcases List.mem_cons.mp h with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (hbt y h))
    omega
  · rintro ⟨rfl, rfl⟩
    simp only [List.mem_cons, true_or, or_true, and_self, true_and, and_true]
    exact hab

lemma inv (k : ℕ) : ∃ a b t, ulamL k = a :: b :: t ∧ (a :: b :: t).Pairwise (· > ·) ∧ 0 < b := by
  induction k with
  | zero => exact ⟨2, 1, [], rfl, by decide, by decide⟩
  | succ k ih =>
    obtain ⟨a, b, t, he, hs, hb⟩ := ih
    have hne : ({p : ℕ | (ulamL k).headD 0 < p ∧ reps (ulamL k) p = 1} : Set ℕ).Nonempty := by
      refine ⟨b + a, ?_, ?_⟩
      · rw [he]; simp only [List.headD_cons]; have := (List.pairwise_cons.mp hs).1 b (by simp); omega
      · rw [he]; exact reps_top a b t hs
    have hm := Nat.sInf_mem hne
    have hgt : a < next (ulamL k) := by
      have := hm.1
      rw [he] at this
      simpa [next, he] using this
    have hab : b < a := (List.pairwise_cons.mp hs).1 b (by simp)
    refine ⟨next (ulamL k), a, b :: t, ?_, ?_, by omega⟩
    · show next (ulamL k) :: ulamL k = _
      rw [he]
    · rw [List.pairwise_cons]
      refine ⟨fun z hz => ?_, hs⟩
      rcases List.mem_cons.mp hz with h | h
      · omega
      · have := (List.pairwise_cons.mp hs).1 z h
        omega

lemma head_lt (k : ℕ) : (ulamL k).headD 0 < (ulamL (k + 1)).headD 0 := by
  obtain ⟨a, b, t, he, hs, -⟩ := inv (k + 1)
  obtain ⟨a', b', t', he', hs', -⟩ := inv k
  have e : ulamL (k + 1) = next (ulamL k) :: ulamL k := rfl
  rw [e, he'] at he
  simp only [List.cons.injEq] at he
  obtain ⟨h1, h2, h3⟩ := he
  rw [show ulamL (k + 1) = a :: b :: t by rw [e, he', h1, h2, h3], he']
  simp only [List.headD_cons]
  have := (List.pairwise_cons.mp hs).1 b (by simp)
  omega

lemma sub (k j : ℕ) : ∀ x ∈ ulamL k, x ∈ ulamL (k + j) := by
  induction j with
  | zero => intro x hx; exact hx
  | succ j ih =>
    intro x hx
    show x ∈ next (ulamL (k + j)) :: ulamL (k + j)
    exact List.mem_cons_of_mem _ (ih x hx)

lemma tail (j : ℕ) : 47 ≤ (ulamL (13 + j)).headD 0 ∧
    ∀ x ∈ ulamL (13 + j), x ∈ LK ∨ 47 ≤ x := by
  induction j with
  | zero =>
    rw [Nat.add_zero, u13]
    exact ⟨le_rfl, fun x hx => Or.inl hx⟩
  | succ j ih =>
    have hl := head_lt (13 + j)
    rw [show 13 + (j + 1) = 13 + j + 1 by omega]
    refine ⟨by omega, ?_⟩
    intro x hx
    have e : ulamL (13 + j + 1) = next (ulamL (13 + j)) :: ulamL (13 + j) := rfl
    rw [e] at hx
    rcases List.mem_cons.mp hx with h | h
    · right
      have : (ulamL (13 + j + 1)).headD 0 = next (ulamL (13 + j)) := by rw [e]; rfl
      omega
    · exact ih.2 x h

lemma isU (u : ℕ) (hu : u ≤ 44) : IsUlam u ↔ u ∈ LK := by
  constructor
  · rintro ⟨k, hk⟩
    rcases Nat.lt_or_ge k 14 with h | h
    · have := sub k (13 - k) u hk
      rw [show k + (13 - k) = 13 by omega, u13] at this
      exact this
    · have := (tail (k - 13)).2 u (by rw [show 13 + (k - 13) = k by omega]; exact hk)
      rcases this with h' | h'
      · exact h'
      · omega
  · intro h
    exact ⟨13, by rw [u13]; exact h⟩

set_option maxRecDepth 100000 in
lemma comp : ∀ k, k < 45 → (((∃ u, u < k ∧ (u ∈ LK ∧ k ≤ 2 * u)) ∧
    ∀ u, u < k → (u ∈ LK ∧ k ≤ 2 * u → k - u ∈ LK)) ↔
    k ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 17, 19, 24, 29, 34, 39, 44} : Finset ℕ)) := by
  decide +kernel

end A322605F

open OMA.S_oeis_a322605 A322605F in
theorem OMA.solution : OMA.R_oeis_a322605_R1.H1 := by
  intro k hk
  have e : P k ↔ ((∃ u, u < k ∧ (u ∈ LK ∧ k ≤ 2 * u)) ∧
      ∀ u, u < k → (u ∈ LK ∧ k ≤ 2 * u → k - u ∈ LK)) := by
    unfold P
    constructor
    · rintro ⟨⟨u, hu, h1, h2⟩, h⟩
      refine ⟨⟨u, h2, (isU u (by omega)).mp hu, h1⟩, fun v hv ⟨hv1, hv2⟩ => ?_⟩
      exact (isU _ (by omega)).mp (h v ((isU v (by omega)).mpr hv1) hv2 hv)
    · rintro ⟨⟨u, h2, hu, h1⟩, h⟩
      refine ⟨⟨u, (isU u (by omega)).mpr hu, h1, h2⟩, fun v hv1 hv2 hv => ?_⟩
      exact (isU _ (by omega)).mpr (h v hv ⟨(isU v (by omega)).mp hv1, hv2⟩)
  rw [e]
  exact comp k (by omega)
