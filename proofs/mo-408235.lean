import OMAStatements.S_mo_408235
import Mathlib

open OMA.S_mo_408235

def mo408235_tab : List (List ℕ) := [[1, 4, 9, 16, 25], [3, 8, 15, 24], [7, 14, 23], [1, 6, 13, 22], [5, 12, 21, 32], [4, 11, 20, 31], [3, 10, 19, 30], [2, 9, 18, 29], [1, 17, 28], [7, 16, 27], [6, 15, 26], [5, 14, 25], [4, 13, 24], [3, 12, 23], [2, 11, 22], [1, 10, 21], [9, 20], [8, 19, 32], [7, 31], [6, 17, 30], [5, 16, 29], [4, 15, 28], [3, 14, 27], [2, 13, 26], [1, 12, 25], [11, 24], [10, 23], [9, 22], [8, 21], [7, 20], [6, 19], [5, 18], [4, 17]]

def mo408235_nb (x : ℕ) : List ℕ := mo408235_tab.getD x []

def mo408235_B : Fin 32 → ℕ := ![32, 4, 21, 28, 8, 1, 15, 10, 26, 23, 2, 14, 22, 27, 9, 16, 20, 29, 7, 18, 31, 5, 11, 25, 24, 12, 13, 3, 6, 30, 19, 17]

def mo408235_B2 : Fin 32 → ℕ := ![32, 17, 19, 30, 6, 3, 13, 12, 24, 25, 11, 5, 31, 18, 7, 29, 20, 16, 9, 27, 22, 14, 2, 23, 26, 10, 15, 1, 8, 28, 21, 4]

lemma mo408235_memF : ∀ x y : Fin 33, 1 ≤ (y : ℕ) → (x : ℕ) ≠ y → IsSquare ((x : ℕ) + y) →
    (y : ℕ) ∈ mo408235_nb x := by
  decide +kernel

lemma mo408235_mem (x y : ℕ) (hx : x ≤ 32) (hy1 : 1 ≤ y) (hy : y ≤ 32) (hne : x ≠ y)
    (hs : IsSquare (x + y)) : y ∈ mo408235_nb x :=
  mo408235_memF ⟨x, by omega⟩ ⟨y, by omega⟩ hy1 hne hs

lemma mo408235_hB2 : ∀ k : Fin 32, mo408235_B2 k = mo408235_B (-k) := by decide +kernel


/-- The path `a k, ..., a 1, a 0` (most recent first). -/
def mR (f : ℕ → ℕ) : ℕ → List ℕ
  | 0 => [f 0]
  | k + 1 => f (k + 1) :: mR f k

/-- `a` read cyclically on `ℕ`. -/
def mF (a : Fin 32 → ℕ) (k : ℕ) : ℕ := a ⟨k % 32, Nat.mod_lt _ (by norm_num)⟩

/-- Depth-first search: every extension of the path `p` by `n` more fresh neighbours either gets
stuck or, closing the circle at `32`, is one of the two known arrangements. -/
def mD : ℕ → List ℕ → Bool
  | 0, p => !decide (IsSquare (p.headD 0 + 32)) || p == mR (mF mo408235_B) 31 || p == mR (mF mo408235_B2) 31
  | n + 1, p => (mo408235_nb (p.headD 0)).all fun x => decide (x ∈ p) || mD n (x :: p)

lemma mUp {n : ℕ} {p : List ℕ} (h : ∀ x ∈ mo408235_nb (p.headD 0), x ∉ p → mD n (x :: p) = true) :
    mD (n + 1) p = true := by
  simp only [mD, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  intro x hx
  by_cases hp : x ∈ p
  · exact Or.inl hp
  · exact Or.inr (h x hx hp)

set_option maxHeartbeats 0 in
/-- The search from `32`, split after three steps into separately kernel-checked subtrees. -/
lemma mTop : mD 31 [32] = true := by
  refine mUp fun x hx hnx => ?_
  have h : x ∈ [4, 17] := hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · refine mUp fun y hy hny => ?_
    have h : y ∈ [5, 12, 21, 32] := hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · refine mUp fun z hz hnz => ?_
      have h : z ∈ [4, 11, 20, 31] := hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl
      · exact absurd (by simp) hnz
      · decide +kernel
      · decide +kernel
      · decide +kernel
    · refine mUp fun z hz hnz => ?_
      have h : z ∈ [4, 13, 24] := hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · exact absurd (by simp) hnz
      · decide +kernel
      · decide +kernel
    · refine mUp fun z hz hnz => ?_
      have h : z ∈ [4, 15, 28] := hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · exact absurd (by simp) hnz
      · decide +kernel
      · decide +kernel
    · exact absurd (by simp) hny
  · refine mUp fun y hy hny => ?_
    have h : y ∈ [8, 19, 32] := hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · refine mUp fun z hz hnz => ?_
      have h : z ∈ [1, 17, 28] := hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · decide +kernel
      · exact absurd (by simp) hnz
      · decide +kernel
    · refine mUp fun z hz hnz => ?_
      have h : z ∈ [6, 17, 30] := hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · decide +kernel
      · exact absurd (by simp) hnz
      · decide +kernel
    · exact absurd (by simp) hny

lemma mStep {n : ℕ} {p : List ℕ} {x : ℕ} (h : mD (n + 1) p = true) (hx : x ∈ mo408235_nb (p.headD 0))
    (hn : x ∉ p) : mD n (x :: p) = true := by
  simp only [mD, List.all_eq_true] at h
  simpa [hn] using h x hx

lemma mRmem (a : ℕ → ℕ) : ∀ k x, x ∈ mR a k → ∃ j ≤ k, x = a j
  | 0, x, h => ⟨0, le_rfl, by simpa [mR] using h⟩
  | k + 1, x, h => by
    simp only [mR, List.mem_cons] at h
    rcases h with h | h
    · exact ⟨k + 1, le_rfl, h⟩
    · obtain ⟨j, hj, e⟩ := mRmem a k x h
      exact ⟨j, by omega, e⟩

lemma mReq2 (a b : ℕ → ℕ) : ∀ k, mR a k = mR b k → ∀ j ≤ k, a j = b j
  | 0, h, j, hj => by
    obtain rfl : j = 0 := by omega
    simpa [mR] using h
  | k + 1, h, j, hj => by
    simp only [mR, List.cons.injEq] at h
    rcases Nat.lt_or_ge j (k + 1) with hj' | hj'
    · exact mReq2 a b k h.2 j (by omega)
    · obtain rfl : j = k + 1 := by omega
      exact h.1

lemma mReq (a b : Fin 32 → ℕ) (h : mR (mF a) 31 = mR (mF b) 31) : a = b := by
  funext i
  have := mReq2 _ _ 31 h i.val (by have := i.isLt; omega)
  simpa [mF, Nat.mod_eq_of_lt i.isLt] using this

lemma mo408235_classify (c : Fin 32 → ℕ) (hc : IsSquareCircle 32 c) :
    ∃ k : Fin 32, (∀ i, c i = mo408235_B (i + k)) ∨ (∀ i, c i = mo408235_B (k - i)) := by
  obtain ⟨hinj, hrange, hsq⟩ := hc
  have hsub : Finset.univ.image c ⊆ Finset.Icc 1 32 := by
    intro x hx
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx
    obtain ⟨i, rfl⟩ := hx
    simp [Finset.mem_Icc, hrange i]
  have hcard : (Finset.univ.image c).card = 32 := by
    rw [Finset.card_image_of_injective _ hinj]; simp
  have heq := Finset.eq_of_subset_of_card_le hsub (by simp [hcard])
  have h32 : (32 : ℕ) ∈ Finset.univ.image c := by rw [heq]; simp
  simp only [Finset.mem_image, Finset.mem_univ, true_and] at h32
  obtain ⟨j, hj⟩ := h32
  have hrot : ∀ i : Fin 32, finRotate 32 i = i + 1 := fun i => finRotate_apply i
  set a : Fin 32 → ℕ := fun k => c (j + k) with ha_def
  have ha : ∀ k : Fin 32, IsSquare (a k + a (k + 1)) := by
    intro k
    have := hsq (j + k)
    rw [hrot, add_assoc] at this
    exact this
  have hinjA : ∀ p q : Fin 32, p ≠ q → a p ≠ a q :=
    fun p q hpq h => hpq (add_left_cancel (hinj h))
  have hsucc : ∀ k : Fin 32, k + 1 ≠ k := by decide
  have hm : ∀ k : Fin 32, a (k + 1) ∈ mo408235_nb (a k) := by
    intro k
    apply mo408235_mem
    · exact (hrange _).2
    · exact (hrange _).1
    · exact (hrange _).2
    · exact fun h => hinjA k (k + 1) (hsucc k).symm h
    · exact ha k
  have h00 : a 0 = 32 := by simp [a, hj]
  have hd : ∀ k, (mR (mF a) k).headD 0 = mF a k := fun k => by cases k <;> rfl
  have fresh : ∀ k, k + 1 < 32 → mF a (k + 1) ∉ mR (mF a) k := fun k hk hmem => by
    obtain ⟨j, hj, e⟩ := mRmem _ k _ hmem
    refine hinjA _ _ (fun h => ?_) e
    have : (k + 1) % 32 = j % 32 := congrArg Fin.val h
    omega
  have inv : ∀ k, k < 32 → mD (31 - k) (mR (mF a) k) = true := by
    intro k
    induction k with
    | zero => intro _; rw [show mR (mF a) 0 = [32] from congrArg (· :: []) h00]; exact mTop
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      rw [show 31 - k = 31 - (k + 1) + 1 by omega] at h1
      have e1 : (⟨k % 32, Nat.mod_lt _ (by norm_num)⟩ + 1 : Fin 32) =
          ⟨(k + 1) % 32, Nat.mod_lt _ (by norm_num)⟩ := Fin.ext (by simp [Fin.val_add]; try omega)
      have hx := hm ⟨k % 32, Nat.mod_lt _ (by norm_num)⟩
      rw [e1] at hx
      exact mStep h1 (by rw [hd]; exact hx) (fresh k hk)
  have h : mD 0 (mR (mF a) 31) = true := inv 31 (by norm_num)
  simp only [mD, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_false_iff_not] at h
  have hs := ha ⟨31, by norm_num⟩
  rw [show (⟨31, by norm_num⟩ + 1 : Fin 32) = 0 by decide, h00] at hs
  have hh : (mR (mF a) 31).headD 0 = a ⟨31, by norm_num⟩ := rfl
  have key : a = mo408235_B ∨ a = mo408235_B2 := by
    rcases h with (h | h) | h
    · exact absurd (by rw [hh]; exact hs) h
    · exact Or.inl (mReq a _ h)
    · exact Or.inr (mReq a _ h)
  rcases key with hk | hk
  · refine ⟨-j, Or.inl fun i => ?_⟩
    have := congrFun hk (i - j)
    simp only [a, add_sub_cancel] at this
    rw [this, sub_eq_add_neg]
  · refine ⟨j, Or.inr fun i => ?_⟩
    have := congrFun hk (i - j)
    simp only [a, add_sub_cancel] at this
    rw [this, mo408235_hB2, neg_sub]

theorem OMA.solution : type_of% @OMA.S_mo_408235.main := by
  intro c d hc hd
  obtain ⟨k1, hc1 | hc1⟩ := mo408235_classify c hc <;>
    obtain ⟨k2, hd2 | hd2⟩ := mo408235_classify d hd
  · have e : ∀ y, mo408235_B y = c (y - k1) := fun y => by rw [hc1]; congr 1; abel
    exact ⟨k2 - k1, Or.inl fun i => by rw [hd2, e]; congr 1; abel⟩
  · have e : ∀ y, mo408235_B y = c (y - k1) := fun y => by rw [hc1]; congr 1; abel
    exact ⟨k2 - k1, Or.inr fun i => by rw [hd2, e]; congr 1; abel⟩
  · have e : ∀ y, mo408235_B y = c (k1 - y) := fun y => by rw [hc1]; congr 1; abel
    exact ⟨k1 - k2, Or.inr fun i => by rw [hd2, e]; congr 1; abel⟩
  · have e : ∀ y, mo408235_B y = c (k1 - y) := fun y => by rw [hc1]; congr 1; abel
    exact ⟨k1 - k2, Or.inl fun i => by rw [hd2, e]; congr 1; abel⟩
