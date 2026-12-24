import OMAReductions.R_opg_non_edges_vs_feedback_edge_sets_in_digraphs_R2_H2_R1

-- Step opg-non-edges-vs-feedback-edge-sets-in-digraphs.R2.H2.R1.H2: hypothesis H2 of reduction opg-non-edges-vs-feedback-edge-sets-in-digraphs.R2.H2.R1
-- Credit: @scipher888
-- Proof of Chudnovsky–Seymour–Sullivan (Combinatorica 28 (2008), arXiv:math/0702147, Theorem 5.1):
-- every 3-free circular interval digraph satisfies 4 * β(G) ≤ orderedNonEdges(G).

open OMA.S_opg_non_edges_vs_feedback_edge_sets_in_digraphs
open Finset BigOperators

namespace CSSCircInt

/-! ### Part 0: Cyclic distance and arithmetic on `Fin n` -/

def cdist {n : ℕ} (a b : Fin n) : ℕ :=
  if a.val ≤ b.val then b.val - a.val else b.val + n - a.val

def addMod {n : ℕ} [NeZero n] (a : Fin n) (k : ℕ) : Fin n :=
  ⟨(a.val + k) % n, Nat.mod_lt _ (NeZero.pos n)⟩

def rotEquiv {n : ℕ} [NeZero n] (r : ℕ) : Fin n ≃ Fin n where
  toFun a := addMod a r
  invFun a := addMod a (n - r % n)
  left_inv a := by
    ext
    simp only [addMod]
    have hn : 0 < n := NeZero.pos n
    have hr : r % n < n := Nat.mod_lt r hn
    have h1 : ((a.val + r) % n + (n - r % n)) % n = (a.val + r + (n - r % n)) % n := by
      rw [Nat.mod_add_mod]
    rw [h1]
    have h2 : a.val + r + (n - r % n) = a.val + (r / n + 1) * n := by
      have hdiv := Nat.div_add_mod r n
      have hmul : (r / n + 1) * n = n * (r / n) + n := by ring
      omega
    rw [h2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt a.isLt]
  right_inv a := by
    ext
    simp only [addMod]
    have hn : 0 < n := NeZero.pos n
    have hr : r % n < n := Nat.mod_lt r hn
    have h1 : ((a.val + (n - r % n)) % n + r) % n = (a.val + (n - r % n) + r) % n := by
      rw [Nat.mod_add_mod]
    rw [h1]
    have h2 : a.val + (n - r % n) + r = a.val + (r / n + 1) * n := by
      have hdiv := Nat.div_add_mod r n
      have hmul : (r / n + 1) * n = n * (r / n) + n := by ring
      omega
    rw [h2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt a.isLt]

lemma cdist_lt {n : ℕ} (a b : Fin n) : cdist a b < n := by
  unfold cdist; split <;> omega

lemma cdist_self {n : ℕ} (a : Fin n) : cdist a a = 0 := by
  unfold cdist; simp

lemma cdist_eq_zero {n : ℕ} (a b : Fin n) : cdist a b = 0 ↔ a = b := by
  unfold cdist
  constructor
  · intro h; ext; split_ifs at h <;> omega
  · rintro rfl; simp

lemma cdist_pos {n : ℕ} {a b : Fin n} (h : a ≠ b) : 0 < cdist a b := by
  by_contra h0
  exact h ((cdist_eq_zero a b).mp (by omega))

lemma cdist_add_symm {n : ℕ} {a b : Fin n} (h : a ≠ b) : cdist a b + cdist b a = n := by
  unfold cdist
  have hne : a.val ≠ b.val := fun hv => h (Fin.ext hv)
  split_ifs <;> omega

lemma sbtw_iff_cdist {n : ℕ} (a b c : Fin n) :
    @sbtw _ (LT.toSBtw _) a b c ↔ 0 < cdist a b ∧ cdist a b < cdist a c := by
  change (a < b ∧ b < c) ∨ (b < c ∧ c < a) ∨ (c < a ∧ a < b) ↔ _
  simp only [Fin.lt_def, cdist]
  split_ifs <;> omega

lemma cdist_addMod {n : ℕ} [NeZero n] (a : Fin n) {k : ℕ} (hk : k < n) :
    cdist a (addMod a k) = k := by
  change (if a.val ≤ (a.val + k) % n then (a.val + k) % n - a.val
    else (a.val + k) % n + n - a.val) = k
  by_cases h : a.val + k < n
  · have hmod : (a.val + k) % n = a.val + k := Nat.mod_eq_of_lt h
    rw [hmod]; split_ifs <;> omega
  · have hlt : a.val + k - n < n := by omega
    have hmod : (a.val + k) % n = a.val + k - n := by
      rw [← Nat.mod_eq_of_lt hlt]
      conv_lhs => rw [show a.val + k = (a.val + k - n) + n by omega]
      rw [Nat.add_mod_right]
    rw [hmod]; split_ifs <;> omega

lemma addMod_cdist {n : ℕ} [NeZero n] (a b : Fin n) : addMod a (cdist a b) = b := by
  ext
  simp only [addMod, cdist]
  split_ifs
  · rw [show a.val + (b.val - a.val) = b.val by omega, Nat.mod_eq_of_lt b.isLt]
  · rw [show a.val + (b.val + n - a.val) = b.val + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt b.isLt]

lemma addMod_add {n : ℕ} [NeZero n] (a : Fin n) (k l : ℕ) :
    addMod (addMod a k) l = addMod a (k + l) := by
  ext; simp only [addMod, Nat.mod_add_mod, Nat.add_assoc]

lemma addMod_zero {n : ℕ} [NeZero n] (a : Fin n) : addMod a 0 = a := by
  ext; simp [addMod, Nat.mod_eq_of_lt a.isLt]

lemma addMod_n {n : ℕ} [NeZero n] (a : Fin n) : addMod a n = a := by
  ext; simp [addMod, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]

lemma cdist_rot {n : ℕ} [NeZero n] (r : ℕ) (a b : Fin n) :
    cdist (addMod a r) (addMod b r) = cdist a b := by
  have h1 : addMod (addMod a r) (cdist a b) = addMod b r := by
    rw [addMod_add, Nat.add_comm r, ← addMod_add, addMod_cdist]
  rw [← h1, cdist_addMod _ (cdist_lt a b)]

lemma cdist_add_eq {n : ℕ} (a b c : Fin n) (h : cdist a b ≤ cdist a c) :
    cdist a b + cdist b c = cdist a c := by
  simp only [cdist] at h ⊢
  split_ifs at h ⊢ <;> omega

lemma cdist_triangle_of_lt {n : ℕ} (a b c : Fin n) (h : cdist a b + cdist b c < n) :
    cdist a c = cdist a b + cdist b c := by
  simp only [cdist] at h ⊢
  split_ifs at h ⊢ <;> omega

lemma cdist_le_of_addMod_le {n : ℕ} [NeZero n] (a b : Fin n) (k : ℕ) (hk : k ≤ cdist a b) :
    cdist (addMod a k) b = cdist a b - k := by
  have hlt : k < n := lt_of_le_of_lt hk (cdist_lt a b)
  have h1 := cdist_add_eq a (addMod a k) b (by rw [cdist_addMod a hlt]; exact hk)
  rw [cdist_addMod a hlt] at h1
  omega

/-! ### Part 1: Chudnovsky–Seymour–Sullivan Lemma 4.1 (`circlemma`) -/

def cutEdge (t : ℕ) (k i j : Fin (3 * t + 1)) : Prop :=
  1 ≤ cdist i j ∧ cdist i j ≤ t ∧ cdist i k < cdist i j

def nonEdge (t : ℕ) (i j : Fin (3 * t + 1)) : Prop :=
  t < cdist i j ∧ cdist i j < 2 * t + 1

instance (t : ℕ) (k i j : Fin (3 * t + 1)) : Decidable (cutEdge t k i j) := by
  unfold cutEdge; infer_instance

instance (t : ℕ) (i j : Fin (3 * t + 1)) : Decidable (nonEdge t i j) := by
  unfold nonEdge; infer_instance

def cutSum (t : ℕ) (w : Fin (3 * t + 1) → ℕ) (k : Fin (3 * t + 1)) : ℕ :=
  ∑ i : Fin (3 * t + 1), ∑ j : Fin (3 * t + 1), if cutEdge t k i j then w i * w j else 0

def nonEdgeSum (t : ℕ) (w : Fin (3 * t + 1) → ℕ) : ℕ :=
  ∑ i : Fin (3 * t + 1), ∑ j : Fin (3 * t + 1), if nonEdge t i j then w i * w j else 0

lemma cutSum_rot (t r : ℕ) (w : Fin (3 * t + 1) → ℕ) (k : Fin (3 * t + 1)) :
    cutSum t (fun i => w (addMod i r)) k = cutSum t w (addMod k r) := by
  unfold cutSum
  have h1 : ∀ i j : Fin (3 * t + 1),
      (if cutEdge t k i j then w (addMod i r) * w (addMod j r) else 0) =
      (if cutEdge t (addMod k r) (addMod i r) (addMod j r) then w (addMod i r) * w (addMod j r) else 0) := by
    intro i j
    have hiff : cutEdge t k i j ↔ cutEdge t (addMod k r) (addMod i r) (addMod j r) := by
      unfold cutEdge; rw [cdist_rot, cdist_rot]
    by_cases h : cutEdge t k i j
    · rw [if_pos h, if_pos (hiff.mp h)]
    · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]
  simp_rw [h1]
  have hL := (rotEquiv r).sum_comp (fun i : Fin (3 * t + 1) =>
    ∑ j : Fin (3 * t + 1), if cutEdge t (addMod k r) i j then w i * w j else 0)
  rw [← hL]
  apply Finset.sum_congr rfl; intro i _
  have hR := (rotEquiv r).sum_comp (fun j : Fin (3 * t + 1) =>
    if cutEdge t (addMod k r) (addMod i r) j then w (addMod i r) * w j else 0)
  exact hR

lemma nonEdgeSum_rot (t r : ℕ) (w : Fin (3 * t + 1) → ℕ) :
    nonEdgeSum t (fun i => w (addMod i r)) = nonEdgeSum t w := by
  unfold nonEdgeSum
  have h1 : ∀ i j : Fin (3 * t + 1),
      (if nonEdge t i j then w (addMod i r) * w (addMod j r) else 0) =
      (if nonEdge t (addMod i r) (addMod j r) then w (addMod i r) * w (addMod j r) else 0) := by
    intro i j
    have hiff : nonEdge t i j ↔ nonEdge t (addMod i r) (addMod j r) := by
      unfold nonEdge; rw [cdist_rot]
    by_cases h : nonEdge t i j
    · rw [if_pos h, if_pos (hiff.mp h)]
    · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]
  simp_rw [h1]
  have hL := (rotEquiv r).sum_comp (fun i : Fin (3 * t + 1) =>
    ∑ j : Fin (3 * t + 1), if nonEdge t i j then w i * w j else 0)
  rw [← hL]
  apply Finset.sum_congr rfl; intro i _
  exact (rotEquiv r).sum_comp (fun j : Fin (3 * t + 1) =>
    if nonEdge t (addMod i r) j then w (addMod i r) * w j else 0)

lemma circlemma_base (w : Fin 4 → ℕ) :
    ∃ k : Fin 4, 4 * cutSum 1 w k ≤ nonEdgeSum 1 w := by
  have h0 : cutSum 1 w 0 = w 0 * w 1 := by
    simp [cutSum, cutEdge, cdist, Fin.sum_univ_four]
  have h2 : cutSum 1 w 2 = w 2 * w 3 := by
    simp [cutSum, cutEdge, cdist, Fin.sum_univ_four]
  have hne : nonEdgeSum 1 w = 2 * (w 0 * w 2 + w 1 * w 3) := by
    simp [nonEdgeSum, nonEdge, cdist, Fin.sum_univ_four]
    ring
  by_cases h : w 0 * w 1 ≤ w 2 * w 3
  · refine ⟨0, ?_⟩
    rw [h0, hne]
    nlinarith [sq_nonneg ((w 0 : ℤ) * w 2 - w 1 * w 3)]
  · refine ⟨2, ?_⟩
    rw [h2, hne]
    nlinarith [sq_nonneg ((w 0 : ℤ) * w 2 - w 1 * w 3)]

def cval (t i : ℕ) : ℕ :=
  if i = 3 * t then 0
  else if i ≤ t then i
  else if i ≤ 2 * t then i - 1
  else i - 2

def collapseMap (t : ℕ) (ht : 2 ≤ t) (i : Fin (3 * t + 1)) : Fin (3 * (t - 1) + 1) :=
  ⟨cval t i.val, by
    unfold cval; have := i.isLt; split_ifs <;> omega⟩

def liftCut (t : ℕ) (ht : 2 ≤ t) (kp : Fin (3 * (t - 1) + 1)) : Fin (3 * t + 1) :=
  if h1 : kp.val < t then ⟨kp.val, by omega⟩
  else if h2 : kp.val < 2 * t - 1 then ⟨kp.val + 1, by omega⟩
  else ⟨kp.val + 2, by have := kp.isLt; omega⟩

lemma cval_bounds (t : ℕ) (ht : 2 ≤ t) (i : ℕ) (hi1 : 0 < i) (hi2 : i ≤ 3 * t) :
    (i = 3 * t ∧ cval t i = 0) ∨
    (1 ≤ i ∧ i ≤ t ∧ cval t i = i) ∨
    (t + 1 ≤ i ∧ i ≤ 2 * t ∧ cval t i = i - 1) ∨
    (2 * t + 1 ≤ i ∧ i ≤ 3 * t - 1 ∧ cval t i = i - 2) := by
  unfold cval; split_ifs <;> omega

lemma collapse_cutEdge (t : ℕ) (ht : 2 ≤ t) (kp : Fin (3 * (t - 1) + 1))
    (i j : Fin (3 * t + 1)) (hi : i.val ≠ 0) (hj : j.val ≠ 0)
    (h : cutEdge t (liftCut t ht kp) i j) :
    cutEdge (t - 1) kp (collapseMap t ht i) (collapseMap t ht j) := by
  have hi_lt := i.isLt; have hj_lt := j.isLt; have hkp_lt := kp.isLt
  have hkv_cases : (kp.val < t ∧ (liftCut t ht kp).val = kp.val) ∨
      (t ≤ kp.val ∧ kp.val < 2 * t - 1 ∧ (liftCut t ht kp).val = kp.val + 1) ∨
      (2 * t - 1 ≤ kp.val ∧ kp.val ≤ 3 * t - 3 ∧ (liftCut t ht kp).val = kp.val + 2) := by
    unfold liftCut; split_ifs <;> simp <;> omega
  -- Extract pure-Nat inequalities from h
  unfold cutEdge cdist at h
  set kv := (liftCut t ht kp).val
  have hcases : (i.val < j.val ∧ j.val - i.val ≤ t ∧ i.val ≤ kv ∧ kv < j.val) ∨
      (j.val < i.val ∧ j.val + (3 * t + 1) - i.val ≤ t ∧ (i.val ≤ kv ∨ kv < j.val)) := by
    split_ifs at h <;> omega
  unfold cutEdge cdist
  change (1 ≤ (if cval t i.val ≤ cval t j.val then cval t j.val - cval t i.val
      else cval t j.val + (3 * (t - 1) + 1) - cval t i.val)) ∧
    ((if cval t i.val ≤ cval t j.val then cval t j.val - cval t i.val
      else cval t j.val + (3 * (t - 1) + 1) - cval t i.val) ≤ t - 1) ∧
    ((if cval t i.val ≤ kp.val then kp.val - cval t i.val
      else kp.val + (3 * (t - 1) + 1) - cval t i.val) <
     (if cval t i.val ≤ cval t j.val then cval t j.val - cval t i.val
      else cval t j.val + (3 * (t - 1) + 1) - cval t i.val))
  rcases hcases with ⟨hij, hd, hik, hkj⟩ | ⟨hji, hd, hwrap⟩
  · -- No wraparound: 1 ≤ i < j ≤ 3*t, i ≤ kv < j, j - i ≤ t
    by_cases hj3t : j.val = 3 * t
    · -- i ≥ 2*t, j = 3*t -> cval j = 0, cval i in [2*t-1, 3*t-3]
      have hcj : cval t j.val = 0 := by unfold cval; rw [if_pos hj3t]
      have hci : cval t i.val = if i.val = 2 * t then 2 * t - 1 else i.val - 2 := by
        unfold cval; split_ifs <;> omega
      rw [hcj, hci]
      rcases hkv_cases with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> (split_ifs <;> omega)
    · -- 1 ≤ i < j < 3*t, both in [1, 3*t-1]
      have hi_b := cval_bounds t ht i.val (by omega) (by omega)
      have hj_b := cval_bounds t ht j.val (by omega) (by omega)
      -- cval is monotone on [1, 3*t-1] so cval i ≤ cval j!
      have hmono : cval t i.val ≤ cval t j.val := by
        unfold cval; split_ifs <;> omega
      rw [if_pos hmono]
      have hk_in : cval t i.val ≤ kp.val ∧ kp.val < cval t j.val := by
        unfold cval
        rcases hkv_cases with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> (split_ifs <;> omega)
      rw [if_pos hk_in.1]
      unfold cval at hmono hk_in ⊢
      rcases hkv_cases with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> (split_ifs at hmono hk_in ⊢ <;> omega)
  · -- Wraparound: 2*t + 2 ≤ i ≤ 3*t, 1 ≤ j ≤ t - 1
    have hcj : cval t j.val = j.val := by unfold cval; split_ifs <;> omega
    by_cases hi3t : i.val = 3 * t
    · have hci : cval t i.val = 0 := by unfold cval; rw [if_pos hi3t]
      rw [hci, hcj]
      rcases hkv_cases with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> (split_ifs <;> omega)
    · have hci : cval t i.val = i.val - 2 := by unfold cval; split_ifs <;> omega
      rw [hci, hcj]
      rcases hkv_cases with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> (split_ifs <;> omega)

lemma collapse_nonEdge (t : ℕ) (ht : 2 ≤ t)
    (i j : Fin (3 * t + 1)) (hi : i.val ≠ 0) (hj : j.val ≠ 0)
    (h : nonEdge (t - 1) (collapseMap t ht i) (collapseMap t ht j)) :
    nonEdge t i j := by
  have hi_b := cval_bounds t ht i.val (by omega) (by have := i.isLt; omega)
  have hj_b := cval_bounds t ht j.val (by omega) (by have := j.isLt; omega)
  unfold nonEdge cdist at h ⊢
  change (t - 1 < (if cval t i.val ≤ cval t j.val then cval t j.val - cval t i.val
      else cval t j.val + (3 * (t - 1) + 1) - cval t i.val)) ∧
    ((if cval t i.val ≤ cval t j.val then cval t j.val - cval t i.val
      else cval t j.val + (3 * (t - 1) + 1) - cval t i.val) < 2 * (t - 1) + 1) at h
  set ci := cval t i.val
  set cj := cval t j.val
  rcases hi_b with ⟨hi1, hci⟩ | ⟨hi1, hi2, hci⟩ | ⟨hi1, hi2, hci⟩ | ⟨hi1, hi2, hci⟩ <;>
  rcases hj_b with ⟨hj1, hcj⟩ | ⟨hj1, hj2, hcj⟩ | ⟨hj1, hj2, hcj⟩ | ⟨hj1, hj2, hcj⟩ <;>
  (split_ifs at h ⊢ <;> omega)

lemma circlemma_zero (t : ℕ) (ht : 2 ≤ t) (w : Fin (3 * t + 1) → ℕ)
    (hz : ∃ h : Fin (3 * t + 1), w h = 0)
    (ih : ∀ m : Fin (3 * (t - 1) + 1) → ℕ,
      ∃ kp : Fin (3 * (t - 1) + 1), 4 * cutSum (t - 1) m kp ≤ nonEdgeSum (t - 1) m) :
    ∃ k : Fin (3 * t + 1), 4 * cutSum t w k ≤ nonEdgeSum t w := by
  rcases hz with ⟨h0, hw0⟩
  let w' : Fin (3 * t + 1) → ℕ := fun i => w (addMod i h0.val)
  have hw'0 : w' 0 = 0 := by
    have : addMod (0 : Fin (3 * t + 1)) h0.val = h0 := by
      ext; simp [addMod, Nat.mod_eq_of_lt h0.isLt]
    simpa [w', this] using hw0
  suffices ∃ k, 4 * cutSum t w' k ≤ nonEdgeSum t w' by
    rcases this with ⟨k, hk⟩
    refine ⟨addMod k h0.val, ?_⟩
    rwa [cutSum_rot, nonEdgeSum_rot] at hk
  let φ := collapseMap t ht
  let m : Fin (3 * (t - 1) + 1) → ℕ :=
    fun p => ∑ i ∈ Finset.univ.filter (fun i : Fin (3 * t + 1) => i.val ≠ 0 ∧ φ i = p), w' i
  obtain ⟨kp, hkp⟩ := ih m
  let k := liftCut t ht kp
  refine ⟨k, ?_⟩
  have hsum_expand : ∀ (P : Fin (3 * (t - 1) + 1) → Fin (3 * (t - 1) + 1) → Prop)
      [∀ p q, Decidable (P p q)],
      (∑ p : Fin (3 * (t - 1) + 1), ∑ q : Fin (3 * (t - 1) + 1),
        if P p q then m p * m q else 0) =
      ∑ i : Fin (3 * t + 1), ∑ j : Fin (3 * t + 1),
        if i.val ≠ 0 ∧ j.val ≠ 0 ∧ P (φ i) (φ j) then w' i * w' j else 0 := by
    intro P _
    have hmul : ∀ p q, (if P p q then m p * m q else 0) =
        ∑ i : Fin (3 * t + 1), ∑ j : Fin (3 * t + 1),
          if (i.val ≠ 0 ∧ φ i = p) ∧ (j.val ≠ 0 ∧ φ j = q) ∧ P p q then w' i * w' j else 0 := by
      intro p q
      by_cases hpq : P p q
      · rw [if_pos hpq]
        dsimp only [m]
        rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _
        split_ifs <;> simp_all
      · rw [if_neg hpq]
        symm
        apply Finset.sum_eq_zero; intro i _
        apply Finset.sum_eq_zero; intro j _
        rw [if_neg (fun h => hpq h.2.2)]
    simp_rw [hmul]
    let f : Fin (3 * (t - 1) + 1) → Fin (3 * (t - 1) + 1) → Fin (3 * t + 1) → Fin (3 * t + 1) → ℕ :=
      fun p q i j => if (i.val ≠ 0 ∧ φ i = p) ∧ (j.val ≠ 0 ∧ φ j = q) ∧ P p q then w' i * w' j else 0
    have hswap : (∑ p, ∑ q, ∑ i, ∑ j, f p q i j) = ∑ i, ∑ j, ∑ p, ∑ q, f p q i j := by
      calc
        ∑ p, ∑ q, ∑ i, ∑ j, f p q i j
            = ∑ p, ∑ i, ∑ q, ∑ j, f p q i j := by
              apply Finset.sum_congr rfl; intro p _; exact Finset.sum_comm
        _ = ∑ i, ∑ p, ∑ q, ∑ j, f p q i j := Finset.sum_comm
        _ = ∑ i, ∑ p, ∑ j, ∑ q, f p q i j := by
              apply Finset.sum_congr rfl; intro i _
              apply Finset.sum_congr rfl; intro p _; exact Finset.sum_comm
        _ = ∑ i, ∑ j, ∑ p, ∑ q, f p q i j := by
              apply Finset.sum_congr rfl; intro i _; exact Finset.sum_comm
    change (∑ p, ∑ q, ∑ i, ∑ j, f p q i j) = _
    rw [hswap]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    dsimp only [f]
    by_cases hij : i.val ≠ 0 ∧ j.val ≠ 0 ∧ P (φ i) (φ j)
    · rw [if_pos hij]
      rw [Finset.sum_eq_single (φ i)]
      · rw [Finset.sum_eq_single (φ j)]
        · simp [hij]
        · intro q _ hq; simp [hq.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro p _ hp
        apply Finset.sum_eq_zero; intro q _; simp [hp.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hij]
      apply Finset.sum_eq_zero; intro p _
      apply Finset.sum_eq_zero; intro q _
      split_ifs with hcond
      · exfalso
        have hP : P (φ i) (φ j) := by rw [hcond.1.2, hcond.2.1.2]; exact hcond.2.2
        exact hij ⟨hcond.1.1, hcond.2.1.1, hP⟩
      · rfl
  have hcut_le : cutSum t w' k ≤ cutSum (t - 1) m kp := by
    unfold cutSum
    rw [hsum_expand (cutEdge (t - 1) kp)]
    apply Finset.sum_le_sum; intro i _
    apply Finset.sum_le_sum; intro j _
    by_cases hi : i.val = 0
    · have hi0 : i = 0 := Fin.ext hi
      simp [hi0, hw'0]
    · by_cases hj : j.val = 0
      · have hj0 : j = 0 := Fin.ext hj
        simp [hj0, hw'0]
      · by_cases h1 : cutEdge t k i j
        · rw [if_pos h1, if_pos ⟨hi, hj, collapse_cutEdge t ht kp i j hi hj h1⟩]
        · rw [if_neg h1]; exact Nat.zero_le _
  have hne_le : nonEdgeSum (t - 1) m ≤ nonEdgeSum t w' := by
    unfold nonEdgeSum
    rw [hsum_expand (nonEdge (t - 1))]
    apply Finset.sum_le_sum; intro i _
    apply Finset.sum_le_sum; intro j _
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (collapse_nonEdge t ht i j h1.1 h1.2.1 h1.2.2) h2
    · exact Nat.zero_le _
    · exact le_rfl
  omega

def linTerm (t : ℕ) (w : Fin (3 * t + 1) → ℕ) : ℕ :=
  ∑ i : Fin t, (t - i.val) * (w ⟨3 * t - i.val, by omega⟩ + w ⟨i.val, by omega⟩)

lemma cutEdge_last_iff (t : ℕ) (i j : Fin (3 * t + 1)) :
    cutEdge t ⟨3 * t, by omega⟩ i j ↔
      2 * t + 1 ≤ i.val ∧ j.val < t ∧ i.val - j.val ≥ 2 * t + 1 := by
  unfold cutEdge cdist
  have hi := i.isLt; have hj := j.isLt
  dsimp only
  split_ifs <;> omega

lemma cutSum_last_lin_coeff (t : ℕ) (w : Fin (3 * t + 1) → ℕ) :
    (∑ i : Fin (3 * t + 1), ∑ j : Fin (3 * t + 1),
      if cutEdge t ⟨3 * t, by omega⟩ i j then w i + w j else 0) = linTerm t w := by
  let s := 3 * t + 1
  let klast : Fin s := ⟨3 * t, by omega⟩
  have hsplit : (∑ i : Fin s, ∑ j : Fin s, if cutEdge t klast i j then w i + w j else 0) =
      (∑ i : Fin s, w i * (∑ j : Fin s, if cutEdge t klast i j then 1 else 0)) +
      (∑ j : Fin s, w j * (∑ i : Fin s, if cutEdge t klast i j then 1 else 0)) := by
    have h1 : ∀ i j : Fin s,
        (if cutEdge t klast i j then w i + w j else 0) =
        (if cutEdge t klast i j then w i else 0) + (if cutEdge t klast i j then w j else 0) := by
      intro i j; split_ifs <;> simp
    simp_rw [h1, Finset.sum_add_distrib]
    congr 1
    · apply Finset.sum_congr rfl; intro i _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; split_ifs <;> simp
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; split_ifs <;> simp
  rw [hsplit]
  have hcnt_i : ∀ i : Fin s, (∑ j : Fin s, if cutEdge t klast i j then 1 else 0) =
      if 2 * t + 1 ≤ i.val then i.val - 2 * t else 0 := by
    intro i
    dsimp only [klast]
    simp_rw [cutEdge_last_iff]
    by_cases hi : 2 * t + 1 ≤ i.val
    · rw [if_pos hi, ← Finset.card_filter]
      have hcard : (Finset.univ.filter (fun j : Fin s =>
          2 * t + 1 ≤ i.val ∧ j.val < t ∧ i.val - j.val ≥ 2 * t + 1)).card =
          (Finset.range (i.val - 2 * t)).card := by
        refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          rw [Finset.mem_range]; omega
        · intro a _ b _ hab; exact Fin.ext hab
        · intro m hm
          rw [Finset.mem_range] at hm
          have := i.isLt
          exact ⟨⟨m, by omega⟩, by simp; omega, rfl⟩
      rw [hcard, Finset.card_range]
    · rw [if_neg hi]; apply Finset.sum_eq_zero; intro j _; rw [if_neg (by omega)]
  have hcnt_j : ∀ j : Fin s, (∑ i : Fin s, if cutEdge t klast i j then 1 else 0) =
      if j.val < t then t - j.val else 0 := by
    intro j
    dsimp only [klast]
    simp_rw [cutEdge_last_iff]
    by_cases hj : j.val < t
    · rw [if_pos hj, ← Finset.card_filter]
      have hcard : (Finset.univ.filter (fun i : Fin s =>
          2 * t + 1 ≤ i.val ∧ j.val < t ∧ i.val - j.val ≥ 2 * t + 1)).card =
          (Finset.range (t - j.val)).card := by
        refine Finset.card_bij (fun i _ => i.val - (2 * t + 1 + j.val)) ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          have := i.isLt; rw [Finset.mem_range]; omega
        · intro a ha b hb hab
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          exact Fin.ext (by omega)
        · intro m hm
          rw [Finset.mem_range] at hm
          exact ⟨⟨2 * t + 1 + j.val + m, by omega⟩, by simp; omega, by dsimp; omega⟩
      rw [hcard, Finset.card_range]
    · rw [if_neg hj]; apply Finset.sum_eq_zero; intro i _; rw [if_neg (by omega)]
  simp_rw [hcnt_i, hcnt_j]
  have hA : (∑ i : Fin s, w i * (if 2 * t + 1 ≤ i.val then i.val - 2 * t else 0)) =
      ∑ r : Fin t, (t - r.val) * w ⟨3 * t - r.val, by omega⟩ := by
    have hfilt : (∑ i : Fin s, w i * (if 2 * t + 1 ≤ i.val then i.val - 2 * t else 0)) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin s => 2 * t + 1 ≤ i.val), w i * (i.val - 2 * t) := by
      rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro i _; split_ifs <;> simp
    rw [hfilt]
    refine Finset.sum_bij (fun i hi => ⟨3 * t - i.val, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have := i.isLt; omega⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a ha b hb hab
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      have hval : 3 * t - a.val = 3 * t - b.val := congrArg Fin.val hab
      have := a.isLt; have := b.isLt; exact Fin.ext (by omega)
    · intro r _
      have hr := r.isLt
      exact ⟨⟨3 * t - r.val, by omega⟩, by simp; omega, Fin.ext (by dsimp; omega)⟩
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      have ha' := a.isLt
      have hsub : (⟨3 * t - (3 * t - a.val), by omega⟩ : Fin s) = a := Fin.ext (by dsimp; omega)
      dsimp only
      rw [hsub, Nat.mul_comm]
      congr 1; omega
  have hB : (∑ j : Fin s, w j * (if j.val < t then t - j.val else 0)) =
      ∑ r : Fin t, (t - r.val) * w ⟨r.val, by omega⟩ := by
    have hfilt : (∑ j : Fin s, w j * (if j.val < t then t - j.val else 0)) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin s => j.val < t), w j * (t - j.val) := by
      rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro j _; split_ifs <;> simp
    rw [hfilt]
    refine Finset.sum_bij (fun j hj => ⟨j.val, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; exact hj⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a _ b _ hab
      have hval : a.val = b.val := congrArg (Fin.val (n := t)) hab
      exact Fin.ext hval
    · intro r _
      have hr := r.isLt
      exact ⟨⟨r.val, by omega⟩, by simp [hr], Fin.ext rfl⟩
    · intro a _; dsimp only; rw [Nat.mul_comm]
  rw [hA, hB, ← Finset.sum_add_distrib]
  unfold linTerm
  apply Finset.sum_congr rfl; intro r _; ring

lemma cutSum_last_card (t : ℕ) :
    2 * (∑ i : Fin (3 * t + 1), ∑ j : Fin (3 * t + 1),
      if cutEdge t ⟨3 * t, by omega⟩ i j then (1 : ℕ) else 0) = t * (t + 1) := by
  have h := cutSum_last_lin_coeff t (fun _ => 1)
  have h1 : (∑ i : Fin (3 * t + 1), ∑ j : Fin (3 * t + 1),
      if cutEdge t ⟨3 * t, by omega⟩ i j then (1 : ℕ) + 1 else 0) =
      2 * (∑ i : Fin (3 * t + 1), ∑ j : Fin (3 * t + 1),
        if cutEdge t ⟨3 * t, by omega⟩ i j then (1 : ℕ) else 0) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; split_ifs <;> omega
  rw [← h1, h]
  unfold linTerm
  have h2 : (∑ i : Fin t, (t - i.val) * (1 + 1)) = 2 * ∑ i ∈ Finset.range t, (t - i) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (t - i) * (1 + 1)) t, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _; ring
  rw [h2]
  clear h h1 h2
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ']
    have : (∑ k ∈ Finset.range t, (t + 1 - (k + 1))) = ∑ k ∈ Finset.range t, (t - k) := by
      apply Finset.sum_congr rfl; intro k _; omega
    rw [this]; simp only [Nat.sub_zero]; linarith

lemma cutSum_last_add_const (t x : ℕ) (w : Fin (3 * t + 1) → ℕ) :
    2 * cutSum t (fun i => w i + x) ⟨3 * t, by omega⟩ =
      2 * cutSum t w ⟨3 * t, by omega⟩ + 2 * x * linTerm t w + t * (t + 1) * x * x := by
  let s := 3 * t + 1
  let klast : Fin s := ⟨3 * t, by omega⟩
  have hexp : cutSum t (fun i => w i + x) klast =
      cutSum t w klast +
      x * (∑ i : Fin s, ∑ j : Fin s, if cutEdge t klast i j then w i + w j else 0) +
      x * x * (∑ i : Fin s, ∑ j : Fin s, if cutEdge t klast i j then (1 : ℕ) else 0) := by
    unfold cutSum
    simp only [Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _
    split_ifs <;> ring
  rw [hexp, cutSum_last_lin_coeff]
  have hcard := cutSum_last_card t
  nlinarith

lemma cutSum_add_const_bound (t K : ℕ) (w : Fin (3 * t + 1) → ℕ) (k : Fin (3 * t + 1)) :
    cutSum t (fun i => K * w i + 1) k =
      K * K * cutSum t w k + K * linTerm t (fun i => w (addMod i (k.val + 1))) +
        (∑ i : Fin (3 * t + 1), ∑ j : Fin (3 * t + 1), if cutEdge t ⟨3 * t, by omega⟩ i j then 1 else 0) := by
  let s := 3 * t + 1
  let r := k.val + 1
  have hr : addMod (⟨3 * t, by omega⟩ : Fin s) r = k := by
    ext
    simp only [addMod, r]
    have hk := k.isLt
    rw [show 3 * t + (k.val + 1) = k.val + s by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
  have hrot : cutSum t (fun i => K * w i + 1) k =
      cutSum t (fun i => K * w (addMod i r) + 1) ⟨3 * t, by omega⟩ := by
    have h := cutSum_rot t r (fun i => K * w i + 1) ⟨3 * t, by omega⟩
    rw [hr] at h; exact h.symm
  rw [hrot]
  let w' : Fin s → ℕ := fun i => w (addMod i r)
  have hcut' : cutSum t w' ⟨3 * t, by omega⟩ = cutSum t w k := by
    have h := cutSum_rot t r w ⟨3 * t, by omega⟩
    rw [hr] at h; exact h
  rw [← hcut']
  let klast : Fin s := ⟨3 * t, by omega⟩
  have hexp : cutSum t (fun i => K * w' i + 1) klast =
      K * K * cutSum t w' klast +
      K * (∑ i : Fin s, ∑ j : Fin s, if cutEdge t klast i j then w' i + w' j else 0) +
      (∑ i : Fin s, ∑ j : Fin s, if cutEdge t klast i j then (1 : ℕ) else 0) := by
    unfold cutSum
    simp only [Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _
    split_ifs <;> ring
  rw [hexp, cutSum_last_lin_coeff]

lemma nonEdge_row_card (t : ℕ) (i : Fin (3 * t + 1)) :
    (∑ j : Fin (3 * t + 1), if nonEdge t i j then (1 : ℕ) else 0) = t := by
  rw [← Finset.card_filter]
  have hcard : (Finset.univ.filter (fun j : Fin (3 * t + 1) => nonEdge t i j)).card = (Finset.range t).card := by
    refine Finset.card_bij (fun j _ => cdist i j - (t + 1)) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      unfold nonEdge at hj
      rw [Finset.mem_range]; omega
    · intro j1 hj1 j2 hj2 heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
      unfold nonEdge at hj1 hj2
      have hcd : cdist i j1 = cdist i j2 := by omega
      rw [← addMod_cdist i j1, ← addMod_cdist i j2, hcd]
    · intro m hm
      rw [Finset.mem_range] at hm
      refine ⟨addMod i (t + 1 + m), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        unfold nonEdge
        rw [cdist_addMod i (by omega)]; omega
      · rw [cdist_addMod i (by omega)]; omega
  rw [hcard, Finset.card_range]

lemma nonEdgeSum_add_const (t x : ℕ) (w : Fin (3 * t + 1) → ℕ) :
    nonEdgeSum t (fun i => w i + x) =
      nonEdgeSum t w + 2 * x * t * (∑ i : Fin (3 * t + 1), w i) + (3 * t + 1) * t * x * x := by
  let s := 3 * t + 1
  have hsymm : ∀ i j : Fin s, nonEdge t i j ↔ nonEdge t j i := by
    intro i j
    unfold nonEdge
    by_cases h : i = j
    · subst h; simp [cdist_self]
    · have hadd := cdist_add_symm h; omega
  have hexp : nonEdgeSum t (fun i => w i + x) =
      nonEdgeSum t w +
      x * (∑ i : Fin s, w i * (∑ j : Fin s, if nonEdge t i j then 1 else 0)) +
      x * (∑ j : Fin s, w j * (∑ i : Fin s, if nonEdge t i j then 1 else 0)) +
      x * x * (∑ i : Fin s, ∑ j : Fin s, if nonEdge t i j then (1 : ℕ) else 0) := by
    unfold nonEdgeSum
    have h1 : (∑ i : Fin s, w i * (∑ j : Fin s, if nonEdge t i j then 1 else 0)) =
        ∑ i : Fin s, ∑ j : Fin s, if nonEdge t i j then w i else 0 := by
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; split_ifs <;> simp
    have h2 : (∑ j : Fin s, w j * (∑ i : Fin s, if nonEdge t i j then 1 else 0)) =
        ∑ i : Fin s, ∑ j : Fin s, if nonEdge t i j then w j else 0 := by
      calc
        ∑ j : Fin s, w j * (∑ i : Fin s, if nonEdge t i j then 1 else 0)
            = ∑ j : Fin s, ∑ i : Fin s, if nonEdge t i j then w j else 0 := by
              apply Finset.sum_congr rfl; intro j _
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; split_ifs <;> simp
        _ = ∑ i : Fin s, ∑ j : Fin s, if nonEdge t i j then w j else 0 := Finset.sum_comm
    rw [h1, h2]
    simp only [Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _
    by_cases h : nonEdge t i j <;> simp [h] <;> ring
  rw [hexp]
  have hcol : ∀ j : Fin (3 * t + 1), (∑ i : Fin (3 * t + 1), if nonEdge t i j then (1 : ℕ) else 0) = t := by
    intro j; simp_rw [hsymm]; exact nonEdge_row_card t j
  dsimp only [s]
  simp_rw [nonEdge_row_card, hcol]
  have hsum1 : (∑ i : Fin (3 * t + 1), w i * t) = t * (∑ i : Fin (3 * t + 1), w i) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
  have hsum2 : (∑ _i : Fin (3 * t + 1), t) = (3 * t + 1) * t := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [hsum1, hsum2]; ring

/-- CSS Lemma 4.1 Step (3) for strictly positive weights `w i > 0`. -/
lemma circlemma_step3_pos (t : ℕ) (w : Fin (3 * t + 1) → ℕ)
    (hpos : ∀ i, 0 < w i)
    (hmin : ∀ k : Fin (3 * t + 1), cutSum t w ⟨3 * t, by omega⟩ ≤ cutSum t w k) :
    2 * linTerm t w ≤ t * ∑ i : Fin (3 * t + 1), w i := by
  let s := 3 * t + 1
  let klast : Fin s := ⟨3 * t, by omega⟩
  have hbound_k : ∀ k : Fin t,
      (∑ j ∈ Finset.univ.filter (fun j : Fin s => k.val + 2 * t + 1 ≤ j.val), w j) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin s => j.val ≤ k.val), w j) ≤
      ∑ j ∈ Finset.univ.filter (fun j : Fin s => k.val + 1 ≤ j.val ∧ j.val ≤ k.val + 2 * t), w j := by
    intro k
    have hk_lt := k.isLt
    let kf : Fin s := ⟨k.val, by omega⟩
    let kf2 : Fin s := ⟨2 * t + k.val, by omega⟩
    -- Part A: compare cutSum k and cutSum klast
    have hdiffA : (cutSum t w kf : ℤ) - (cutSum t w klast : ℤ) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin s => i.val ≤ k.val), (w i : ℤ) *
          ((∑ j ∈ Finset.univ.filter (fun j : Fin s => k.val + 1 ≤ j.val ∧ j.val ≤ i.val + t), (w j : ℤ)) -
           (∑ j ∈ Finset.univ.filter (fun j : Fin s => i.val + 2 * t + 1 ≤ j.val), (w j : ℤ))) := by
      unfold cutSum
      push_cast
      rw [← Finset.sum_sub_distrib]
      have hpoint : ∀ i j : Fin s,
          ((if cutEdge t kf i j then (w i : ℤ) * w j else 0) -
           (if cutEdge t klast i j then (w i : ℤ) * w j else 0)) =
          (if i.val ≤ k.val ∧ k.val + 1 ≤ j.val ∧ j.val ≤ i.val + t then (w i : ℤ) * w j else 0) -
          (if j.val ≤ k.val ∧ j.val + 2 * t + 1 ≤ i.val then (w i : ℤ) * w j else 0) := by
        intro i j
        have hc1 : cutEdge t kf i j ↔
            (i.val ≤ k.val ∧ k.val + 1 ≤ j.val ∧ j.val ≤ i.val + t) ∨
            (2 * t + 1 + k.val + 1 ≤ i.val ∧ k.val + 1 ≤ j.val ∧ j.val + 2 * t + 1 ≤ i.val) := by
          unfold cutEdge cdist; dsimp only [kf]; have := i.isLt; have := j.isLt; split_ifs <;> omega
        have hc2 : cutEdge t klast i j ↔
            (j.val ≤ k.val ∧ j.val + 2 * t + 1 ≤ i.val) ∨
            (2 * t + 1 + k.val + 1 ≤ i.val ∧ k.val + 1 ≤ j.val ∧ j.val + 2 * t + 1 ≤ i.val) := by
          unfold cutEdge cdist; dsimp only [klast]; have := i.isLt; have := j.isLt; split_ifs <;> omega
        have hdisj1 : ¬ ((i.val ≤ k.val ∧ k.val + 1 ≤ j.val ∧ j.val ≤ i.val + t) ∧
            (j.val ≤ k.val ∧ j.val + 2 * t + 1 ≤ i.val)) := by omega
        have hdisj2 : ¬ ((i.val ≤ k.val ∧ k.val + 1 ≤ j.val ∧ j.val ≤ i.val + t) ∧
            (2 * t + 1 + k.val + 1 ≤ i.val ∧ k.val + 1 ≤ j.val ∧ j.val + 2 * t + 1 ≤ i.val)) := by omega
        have hdisj3 : ¬ ((j.val ≤ k.val ∧ j.val + 2 * t + 1 ≤ i.val) ∧
            (2 * t + 1 + k.val + 1 ≤ i.val ∧ k.val + 1 ≤ j.val ∧ j.val + 2 * t + 1 ≤ i.val)) := by omega
        by_cases p1 : i.val ≤ k.val ∧ k.val + 1 ≤ j.val ∧ j.val ≤ i.val + t
        · have np2 : ¬ (j.val ≤ k.val ∧ j.val + 2 * t + 1 ≤ i.val) := fun h => hdisj1 ⟨p1, h⟩
          have np3 : ¬ (2 * t + 1 + k.val + 1 ≤ i.val ∧ k.val + 1 ≤ j.val ∧ j.val + 2 * t + 1 ≤ i.val) :=
            fun h => hdisj2 ⟨p1, h⟩
          rw [if_pos (hc1.mpr (Or.inl p1)), if_neg (fun h => by rcases hc2.mp h with h | h; exact np2 h; exact np3 h),
            if_pos p1, if_neg np2]
        · by_cases p2 : j.val ≤ k.val ∧ j.val + 2 * t + 1 ≤ i.val
          · have np3 : ¬ (2 * t + 1 + k.val + 1 ≤ i.val ∧ k.val + 1 ≤ j.val ∧ j.val + 2 * t + 1 ≤ i.val) :=
              fun h => hdisj3 ⟨p2, h⟩
            rw [if_neg (fun h => by rcases hc1.mp h with h | h; exact p1 h; exact np3 h),
              if_pos (hc2.mpr (Or.inl p2)), if_neg p1, if_pos p2]
          · by_cases p3 : 2 * t + 1 + k.val + 1 ≤ i.val ∧ k.val + 1 ≤ j.val ∧ j.val + 2 * t + 1 ≤ i.val
            · rw [if_pos (hc1.mpr (Or.inr p3)), if_pos (hc2.mpr (Or.inr p3)), if_neg p1, if_neg p2]; ring
            · rw [if_neg (fun h => by rcases hc1.mp h with h | h; exact p1 h; exact p3 h),
                if_neg (fun h => by rcases hc2.mp h with h | h; exact p2 h; exact p3 h),
                if_neg p1, if_neg p2]
      calc
        ∑ i : Fin s, ((∑ j : Fin s, if cutEdge t kf i j then (w i : ℤ) * w j else 0) -
                      (∑ j : Fin s, if cutEdge t klast i j then (w i : ℤ) * w j else 0))
            = ∑ i : Fin s, ∑ j : Fin s,
                ((if cutEdge t kf i j then (w i : ℤ) * w j else 0) -
                 (if cutEdge t klast i j then (w i : ℤ) * w j else 0)) := by
              apply Finset.sum_congr rfl; intro i _; rw [Finset.sum_sub_distrib]
        _ = (∑ i : Fin s, ∑ j : Fin s,
              if i.val ≤ k.val ∧ k.val + 1 ≤ j.val ∧ j.val ≤ i.val + t then (w i : ℤ) * w j else 0) -
            (∑ i : Fin s, ∑ j : Fin s,
              if j.val ≤ k.val ∧ j.val + 2 * t + 1 ≤ i.val then (w i : ℤ) * w j else 0) := by
              simp_rw [hpoint, Finset.sum_sub_distrib]
        _ = (∑ i : Fin s, ∑ j : Fin s,
              if i.val ≤ k.val ∧ k.val + 1 ≤ j.val ∧ j.val ≤ i.val + t then (w i : ℤ) * w j else 0) -
            (∑ i : Fin s, ∑ j : Fin s,
              if i.val ≤ k.val ∧ i.val + 2 * t + 1 ≤ j.val then (w i : ℤ) * w j else 0) := by
              congr 1; rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro i _
              apply Finset.sum_congr rfl; intro j _
              split_ifs <;> ring
        _ = _ := by
              rw [← Finset.sum_sub_distrib, Finset.sum_filter]
              apply Finset.sum_congr rfl; intro i _
              by_cases hi : i.val ≤ k.val
              · rw [if_pos hi, mul_sub, Finset.mul_sum, Finset.mul_sum,
                  Finset.sum_filter, Finset.sum_filter]
                congr 1 <;> (apply Finset.sum_congr rfl; intro j _; simp [hi])
              · rw [if_neg hi]; simp [hi]
    have hA_nonneg : 0 ≤ (cutSum t w kf : ℤ) - (cutSum t w klast : ℤ) :=
      sub_nonneg.mpr (Int.ofNat_le.mpr (hmin kf))
    let a : Fin s → ℤ := fun i =>
      (∑ j ∈ Finset.univ.filter (fun j : Fin s => k.val + 1 ≤ j.val ∧ j.val ≤ i.val + t), (w j : ℤ)) -
      (∑ j ∈ Finset.univ.filter (fun j : Fin s => i.val + 2 * t + 1 ≤ j.val), (w j : ℤ))
    have ha_le : ∀ i : Fin s, i.val ≤ k.val → a i ≤ a kf := by
      intro i hi
      dsimp only [a, kf]
      have h1 : (∑ j ∈ Finset.univ.filter (fun j : Fin s => k.val + 1 ≤ j.val ∧ j.val ≤ i.val + t), (w j : ℤ)) ≤
          ∑ j ∈ Finset.univ.filter (fun j : Fin s => k.val + 1 ≤ j.val ∧ j.val ≤ k.val + t), (w j : ℤ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega
        · intro j _ _; positivity
      have h2 : (∑ j ∈ Finset.univ.filter (fun j : Fin s => k.val + 2 * t + 1 ≤ j.val), (w j : ℤ)) ≤
          ∑ j ∈ Finset.univ.filter (fun j : Fin s => i.val + 2 * t + 1 ≤ j.val), (w j : ℤ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega
        · intro j _ _; positivity
      linarith
    have ha_kf_nonneg : 0 ≤ a kf := by
      by_contra hlt
      push Not at hlt
      have hsum_neg : (∑ i ∈ Finset.univ.filter (fun i : Fin s => i.val ≤ k.val), (w i : ℤ) * a i) < 0 := by
        have hlt0 : (∑ i ∈ Finset.univ.filter (fun i : Fin s => i.val ≤ k.val), (w i : ℤ) * a i) <
            ∑ _i ∈ Finset.univ.filter (fun i : Fin s => i.val ≤ k.val), (0 : ℤ) := by
          apply Finset.sum_lt_sum_of_nonempty ⟨kf, by simp [kf]⟩
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          have hwi : (0 : ℤ) < w i := by exact_mod_cast hpos i
          have hai : a i < 0 := lt_of_le_of_lt (ha_le i hi) hlt
          nlinarith
        simpa using hlt0
      rw [hdiffA] at hA_nonneg
      linarith
    -- Part B: compare cutSum (2*t + k) and cutSum klast
    have hdiffB : (cutSum t w kf2 : ℤ) - (cutSum t w klast : ℤ) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin s => 2 * t + 1 + k.val ≤ i.val), (w i : ℤ) *
          ((∑ j ∈ Finset.univ.filter (fun j : Fin s => i.val - t ≤ j.val ∧ j.val ≤ 2 * t + k.val), (w j : ℤ)) -
           (∑ j ∈ Finset.univ.filter (fun j : Fin s => j.val + 2 * t + 1 ≤ i.val), (w j : ℤ))) := by
      unfold cutSum
      push_cast
      rw [← Finset.sum_sub_distrib]
      have hpoint : ∀ i j : Fin s,
          ((if cutEdge t kf2 i j then (w i : ℤ) * w j else 0) -
           (if cutEdge t klast i j then (w i : ℤ) * w j else 0)) =
          (if 2 * t + 1 + k.val ≤ j.val ∧ j.val - t ≤ i.val ∧ i.val ≤ 2 * t + k.val then (w i : ℤ) * w j else 0) -
          (if 2 * t + 1 + k.val ≤ i.val ∧ j.val + 2 * t + 1 ≤ i.val then (w i : ℤ) * w j else 0) := by
        intro i j
        have hc1 : cutEdge t kf2 i j ↔
            (2 * t + 1 + k.val ≤ j.val ∧ j.val - t ≤ i.val ∧ i.val ≤ 2 * t + k.val) ∨
            (2 * t + 1 ≤ i.val ∧ i.val ≤ 2 * t + k.val ∧ j.val + 2 * t + 1 ≤ i.val) := by
          unfold cutEdge cdist; dsimp only [kf2]; have := i.isLt; have := j.isLt; split_ifs <;> omega
        have hc2 : cutEdge t klast i j ↔
            (2 * t + 1 + k.val ≤ i.val ∧ j.val + 2 * t + 1 ≤ i.val) ∨
            (2 * t + 1 ≤ i.val ∧ i.val ≤ 2 * t + k.val ∧ j.val + 2 * t + 1 ≤ i.val) := by
          unfold cutEdge cdist; dsimp only [klast]; have := i.isLt; have := j.isLt; split_ifs <;> omega
        have hdisj1 : ¬ ((2 * t + 1 + k.val ≤ j.val ∧ j.val - t ≤ i.val ∧ i.val ≤ 2 * t + k.val) ∧
            (2 * t + 1 + k.val ≤ i.val ∧ j.val + 2 * t + 1 ≤ i.val)) := by omega
        have hdisj2 : ¬ ((2 * t + 1 + k.val ≤ j.val ∧ j.val - t ≤ i.val ∧ i.val ≤ 2 * t + k.val) ∧
            (2 * t + 1 ≤ i.val ∧ i.val ≤ 2 * t + k.val ∧ j.val + 2 * t + 1 ≤ i.val)) := by omega
        have hdisj3 : ¬ ((2 * t + 1 + k.val ≤ i.val ∧ j.val + 2 * t + 1 ≤ i.val) ∧
            (2 * t + 1 ≤ i.val ∧ i.val ≤ 2 * t + k.val ∧ j.val + 2 * t + 1 ≤ i.val)) := by omega
        by_cases p1 : 2 * t + 1 + k.val ≤ j.val ∧ j.val - t ≤ i.val ∧ i.val ≤ 2 * t + k.val
        · have np2 : ¬ (2 * t + 1 + k.val ≤ i.val ∧ j.val + 2 * t + 1 ≤ i.val) := fun h => hdisj1 ⟨p1, h⟩
          have np3 : ¬ (2 * t + 1 ≤ i.val ∧ i.val ≤ 2 * t + k.val ∧ j.val + 2 * t + 1 ≤ i.val) :=
            fun h => hdisj2 ⟨p1, h⟩
          rw [if_pos (hc1.mpr (Or.inl p1)), if_neg (fun h => by rcases hc2.mp h with h | h; exact np2 h; exact np3 h),
            if_pos p1, if_neg np2]
        · by_cases p2 : 2 * t + 1 + k.val ≤ i.val ∧ j.val + 2 * t + 1 ≤ i.val
          · have np3 : ¬ (2 * t + 1 ≤ i.val ∧ i.val ≤ 2 * t + k.val ∧ j.val + 2 * t + 1 ≤ i.val) :=
              fun h => hdisj3 ⟨p2, h⟩
            rw [if_neg (fun h => by rcases hc1.mp h with h | h; exact p1 h; exact np3 h),
              if_pos (hc2.mpr (Or.inl p2)), if_neg p1, if_pos p2]
          · by_cases p3 : 2 * t + 1 ≤ i.val ∧ i.val ≤ 2 * t + k.val ∧ j.val + 2 * t + 1 ≤ i.val
            · rw [if_pos (hc1.mpr (Or.inr p3)), if_pos (hc2.mpr (Or.inr p3)), if_neg p1, if_neg p2]; ring
            · rw [if_neg (fun h => by rcases hc1.mp h with h | h; exact p1 h; exact p3 h),
                if_neg (fun h => by rcases hc2.mp h with h | h; exact p2 h; exact p3 h),
                if_neg p1, if_neg p2]
      calc
        ∑ i : Fin s, ((∑ j : Fin s, if cutEdge t kf2 i j then (w i : ℤ) * w j else 0) -
                      (∑ j : Fin s, if cutEdge t klast i j then (w i : ℤ) * w j else 0))
            = ∑ i : Fin s, ∑ j : Fin s,
                ((if cutEdge t kf2 i j then (w i : ℤ) * w j else 0) -
                 (if cutEdge t klast i j then (w i : ℤ) * w j else 0)) := by
              apply Finset.sum_congr rfl; intro i _; rw [Finset.sum_sub_distrib]
        _ = (∑ i : Fin s, ∑ j : Fin s,
              if 2 * t + 1 + k.val ≤ j.val ∧ j.val - t ≤ i.val ∧ i.val ≤ 2 * t + k.val then (w i : ℤ) * w j else 0) -
            (∑ i : Fin s, ∑ j : Fin s,
              if 2 * t + 1 + k.val ≤ i.val ∧ j.val + 2 * t + 1 ≤ i.val then (w i : ℤ) * w j else 0) := by
              simp_rw [hpoint, Finset.sum_sub_distrib]
        _ = (∑ i : Fin s, ∑ j : Fin s,
              if 2 * t + 1 + k.val ≤ i.val ∧ i.val - t ≤ j.val ∧ j.val ≤ 2 * t + k.val then (w i : ℤ) * w j else 0) -
            (∑ i : Fin s, ∑ j : Fin s,
              if 2 * t + 1 + k.val ≤ i.val ∧ j.val + 2 * t + 1 ≤ i.val then (w i : ℤ) * w j else 0) := by
              congr 1; rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro i _
              apply Finset.sum_congr rfl; intro j _
              split_ifs <;> ring
        _ = _ := by
              rw [← Finset.sum_sub_distrib, Finset.sum_filter]
              apply Finset.sum_congr rfl; intro i _
              by_cases hi : 2 * t + 1 + k.val ≤ i.val
              · rw [if_pos hi, mul_sub, Finset.mul_sum, Finset.mul_sum,
                  Finset.sum_filter, Finset.sum_filter]
                congr 1 <;> (apply Finset.sum_congr rfl; intro j _; simp [hi])
              · rw [if_neg hi]; simp [hi]
    have hB_nonneg : 0 ≤ (cutSum t w kf2 : ℤ) - (cutSum t w klast : ℤ) :=
      sub_nonneg.mpr (Int.ofNat_le.mpr (hmin kf2))
    let kf2' : Fin s := ⟨2 * t + 1 + k.val, by omega⟩
    let b : Fin s → ℤ := fun i =>
      (∑ j ∈ Finset.univ.filter (fun j : Fin s => i.val - t ≤ j.val ∧ j.val ≤ 2 * t + k.val), (w j : ℤ)) -
      (∑ j ∈ Finset.univ.filter (fun j : Fin s => j.val + 2 * t + 1 ≤ i.val), (w j : ℤ))
    have hb_le : ∀ i : Fin s, 2 * t + 1 + k.val ≤ i.val → b i ≤ b kf2' := by
      intro i hi
      dsimp only [b, kf2']
      have h1 : (∑ j ∈ Finset.univ.filter (fun j : Fin s => i.val - t ≤ j.val ∧ j.val ≤ 2 * t + k.val), (w j : ℤ)) ≤
          ∑ j ∈ Finset.univ.filter (fun j : Fin s => (2 * t + 1 + k.val) - t ≤ j.val ∧ j.val ≤ 2 * t + k.val), (w j : ℤ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega
        · intro j _ _; positivity
      have h2 : (∑ j ∈ Finset.univ.filter (fun j : Fin s => j.val + 2 * t + 1 ≤ 2 * t + 1 + k.val), (w j : ℤ)) ≤
          ∑ j ∈ Finset.univ.filter (fun j : Fin s => j.val + 2 * t + 1 ≤ i.val), (w j : ℤ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega
        · intro j _ _; positivity
      linarith
    have hb_nonneg : 0 ≤ b kf2' := by
      by_contra hlt
      push Not at hlt
      have hsum_neg : (∑ i ∈ Finset.univ.filter (fun i : Fin s => 2 * t + 1 + k.val ≤ i.val), (w i : ℤ) * b i) < 0 := by
        have hlt0 : (∑ i ∈ Finset.univ.filter (fun i : Fin s => 2 * t + 1 + k.val ≤ i.val), (w i : ℤ) * b i) <
            ∑ _i ∈ Finset.univ.filter (fun i : Fin s => 2 * t + 1 + k.val ≤ i.val), (0 : ℤ) := by
          apply Finset.sum_lt_sum_of_nonempty ⟨kf2', by simp [kf2']⟩
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          have hwi : (0 : ℤ) < w i := by exact_mod_cast hpos i
          have hbi : b i < 0 := lt_of_le_of_lt (hb_le i hi) hlt
          nlinarith
        simpa using hlt0
      rw [hdiffB] at hB_nonneg
      linarith
    -- Combine ha_kf_nonneg and hb_nonneg
    have hdisj : Disjoint
        (Finset.univ.filter (fun j : Fin s => k.val + 1 ≤ j.val ∧ j.val ≤ k.val + t))
        (Finset.univ.filter (fun j : Fin s => (2 * t + 1 + k.val) - t ≤ j.val ∧ j.val ≤ 2 * t + k.val)) := by
      rw [Finset.disjoint_left]; intro j h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
    have hunion :
        (Finset.univ.filter (fun j : Fin s => k.val + 1 ≤ j.val ∧ j.val ≤ k.val + t)) ∪
        (Finset.univ.filter (fun j : Fin s => (2 * t + 1 + k.val) - t ≤ j.val ∧ j.val ≤ 2 * t + k.val)) =
        Finset.univ.filter (fun j : Fin s => k.val + 1 ≤ j.val ∧ j.val ≤ k.val + 2 * t) := by
      ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have hfil_eq :
        Finset.univ.filter (fun j : Fin s => j.val + 2 * t + 1 ≤ 2 * t + 1 + k.val) =
        Finset.univ.filter (fun j : Fin s => j.val ≤ k.val) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have hsum_union :
        (∑ j ∈ Finset.univ.filter (fun j : Fin s => k.val + 1 ≤ j.val ∧ j.val ≤ k.val + 2 * t), (w j : ℤ)) =
        (∑ j ∈ Finset.univ.filter (fun j : Fin s => k.val + 1 ≤ j.val ∧ j.val ≤ k.val + t), (w j : ℤ)) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin s => (2 * t + 1 + k.val) - t ≤ j.val ∧ j.val ≤ 2 * t + k.val), (w j : ℤ)) := by
      rw [← hunion, Finset.sum_union hdisj]
    dsimp only [a, b, kf, kf2'] at ha_kf_nonneg hb_nonneg
    rw [hfil_eq] at hb_nonneg
    have hZ :
        (∑ j ∈ Finset.univ.filter (fun j : Fin s => k.val + 2 * t + 1 ≤ j.val), (w j : ℤ)) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin s => j.val ≤ k.val), (w j : ℤ)) ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin s => k.val + 1 ≤ j.val ∧ j.val ≤ k.val + 2 * t), (w j : ℤ) := by
      linarith
    exact_mod_cast hZ
  -- For each k < t, the three filters partition Fin s, so 2 * LHS_k ≤ ∑ w
  have hhalf : ∀ k : Fin t,
      2 * ((∑ j ∈ Finset.univ.filter (fun j : Fin s => k.val + 2 * t + 1 ≤ j.val), w j) +
           (∑ j ∈ Finset.univ.filter (fun j : Fin s => j.val ≤ k.val), w j)) ≤ ∑ j : Fin s, w j := by
    intro k
    have hpart :
        (∑ j ∈ Finset.univ.filter (fun j : Fin s => k.val + 2 * t + 1 ≤ j.val), w j) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin s => j.val ≤ k.val), w j) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin s => k.val + 1 ≤ j.val ∧ j.val ≤ k.val + 2 * t), w j) =
        ∑ j : Fin s, w j := by
      rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j _
      have hj := j.isLt; have hk := k.isLt
      split_ifs <;> omega
    have hbk := hbound_k k
    omega
  -- Sum over k : Fin t
  have hsum_k :
      ∑ k : Fin t,
        ((∑ j ∈ Finset.univ.filter (fun j : Fin s => k.val + 2 * t + 1 ≤ j.val), w j) +
         (∑ j ∈ Finset.univ.filter (fun j : Fin s => j.val ≤ k.val), w j)) =
      linTerm t w := by
    rw [Finset.sum_add_distrib]
    have h1 : (∑ k : Fin t, ∑ j ∈ Finset.univ.filter (fun j : Fin s => k.val + 2 * t + 1 ≤ j.val), w j) =
        ∑ r : Fin t, (t - r.val) * w ⟨3 * t - r.val, by omega⟩ := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      have hcnt : ∀ j : Fin s, (∑ k : Fin t, if k.val + 2 * t + 1 ≤ j.val then w j else 0) =
          if 2 * t + 1 ≤ j.val then (j.val - 2 * t) * w j else 0 := by
        intro j
        by_cases hj : 2 * t + 1 ≤ j.val
        · rw [if_pos hj]
          have hcard : (Finset.univ.filter (fun k : Fin t => k.val + 2 * t + 1 ≤ j.val)).card =
              j.val - 2 * t := by
            have hc : (Finset.univ.filter (fun k : Fin t => k.val + 2 * t + 1 ≤ j.val)).card =
                (Finset.range (j.val - 2 * t)).card := by
              refine Finset.card_bij (fun k _ => k.val) ?_ ?_ ?_
              · intro k hk
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
                rw [Finset.mem_range]; omega
              · intro a _ b _ hab; exact Fin.ext hab
              · intro m hm
                rw [Finset.mem_range] at hm
                have := j.isLt
                exact ⟨⟨m, by omega⟩, by simp; omega, rfl⟩
            rw [hc, Finset.card_range]
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, hcard]
        · rw [if_neg hj]; apply Finset.sum_eq_zero; intro k _; split_ifs <;> omega
      simp_rw [hcnt]
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun j hj => ⟨3 * t - j.val, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; have := j.isLt; omega⟩)
        ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a ha b hb hab
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        have hval : 3 * t - a.val = 3 * t - b.val := congrArg (Fin.val (n := t)) hab
        have := a.isLt; have := b.isLt; exact Fin.ext (by omega)
      · intro r _
        have hr := r.isLt
        exact ⟨⟨3 * t - r.val, by omega⟩, by simp; omega, Fin.ext (by dsimp; omega)⟩
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have hj' := j.isLt
        have hsub : (⟨3 * t - (3 * t - j.val), by omega⟩ : Fin s) = j := Fin.ext (by dsimp; omega)
        dsimp only
        rw [hsub]
        congr 1; omega
    have h2 : (∑ k : Fin t, ∑ j ∈ Finset.univ.filter (fun j : Fin s => j.val ≤ k.val), w j) =
        ∑ r : Fin t, (t - r.val) * w ⟨r.val, by omega⟩ := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      have hcnt : ∀ j : Fin s, (∑ k : Fin t, if j.val ≤ k.val then w j else 0) =
          if j.val < t then (t - j.val) * w j else 0 := by
        intro j
        by_cases hj : j.val < t
        · rw [if_pos hj]
          have hcard : (Finset.univ.filter (fun k : Fin t => j.val ≤ k.val)).card = t - j.val := by
            have hc : (Finset.univ.filter (fun k : Fin t => j.val ≤ k.val)).card =
                (Finset.range (t - j.val)).card := by
              refine Finset.card_bij (fun k _ => k.val - j.val) ?_ ?_ ?_
              · intro k hk
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
                have := k.isLt; rw [Finset.mem_range]; omega
              · intro a ha b hb hab
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
                exact Fin.ext (by omega)
              · intro m hm
                rw [Finset.mem_range] at hm
                exact ⟨⟨j.val + m, by omega⟩, by simp, by dsimp; omega⟩
            rw [hc, Finset.card_range]
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, hcard]
        · rw [if_neg hj]; apply Finset.sum_eq_zero; intro k _; have := k.isLt; split_ifs <;> omega
      simp_rw [hcnt]
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun j hj => ⟨j.val, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; exact hj⟩)
        ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ hab
        have hval : a.val = b.val := congrArg (Fin.val (n := t)) hab
        exact Fin.ext hval
      · intro r _
        have hr := r.isLt
        exact ⟨⟨r.val, by omega⟩, by simp [hr], Fin.ext rfl⟩
      · intro j _; rfl
    rw [h1, h2, ← Finset.sum_add_distrib]
    unfold linTerm
    apply Finset.sum_congr rfl; intro r _; ring
  calc
    2 * linTerm t w
        = ∑ k : Fin t, 2 * ((∑ j ∈ Finset.univ.filter (fun j : Fin s => k.val + 2 * t + 1 ≤ j.val), w j) +
                            (∑ j ∈ Finset.univ.filter (fun j : Fin s => j.val ≤ k.val), w j)) := by
          rw [← hsum_k, Finset.mul_sum]
    _ ≤ ∑ _k : Fin t, ∑ j : Fin s, w j := Finset.sum_le_sum (fun k _ => hhalf k)
    _ = t * ∑ j : Fin s, w j := by simp

/-- Chudnovsky–Seymour–Sullivan Lemma 4.1 (`circlemma`) for all `t ≥ 1`. -/
theorem circlemma : ∀ (t : ℕ), 1 ≤ t → ∀ (w : Fin (3 * t + 1) → ℕ),
    ∃ k : Fin (3 * t + 1), 4 * cutSum t w k ≤ nonEdgeSum t w := by
  intro t ht
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases ht0 : t = 0
    · subst ht0; exact circlemma_base
    · have ht1 : 1 ≤ t := by omega
      have ih' : ∀ m : Fin (3 * (t + 1 - 1) + 1) → ℕ,
          ∃ kp, 4 * cutSum (t + 1 - 1) m kp ≤ nonEdgeSum (t + 1 - 1) m := by
        simpa using ih ht1
      intro w
      let T := t + 1
      have hT2 : 2 ≤ T := by omega
      obtain ⟨hmin, -, hmin_le⟩ :=
        Finset.exists_min_image Finset.univ w Finset.univ_nonempty
      let x := w hmin
      let m : Fin (3 * T + 1) → ℕ := fun i => w i - x
      have hm_zero : ∃ h, m h = 0 := ⟨hmin, by simp [m, x]⟩
      have hw_eq : w = fun i => m i + x := by
        funext i
        have hle : x ≤ w i := hmin_le i (Finset.mem_univ i)
        dsimp only [m]; omega
      -- Perturb m to strictly positive m' = K * m + 1 so step (3) holds without tie issues
      let M := ∑ i : Fin (3 * T + 1), m i
      let K := 2 * T * (3 * T + 1) * (M + 1) + 1
      let m' : Fin (3 * T + 1) → ℕ := fun i => K * m i + 1
      obtain ⟨k0, -, hk0_min⟩ :=
        Finset.exists_min_image Finset.univ (fun k => cutSum T m' k) Finset.univ_nonempty
      -- Rotate so k0 becomes 3*T
      let r := k0.val + 1
      let mr : Fin (3 * T + 1) → ℕ := fun i => m (addMod i r)
      let mr' : Fin (3 * T + 1) → ℕ := fun i => m' (addMod i r)
      have hklast_rot : addMod (⟨3 * T, by omega⟩ : Fin (3 * T + 1)) r = k0 := by
        ext; simp only [addMod, r]
        have hk0 := k0.isLt
        rw [show 3 * T + (k0.val + 1) = k0.val + (3 * T + 1) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hk0]
      have hmr'_min : ∀ k : Fin (3 * T + 1), cutSum T mr' ⟨3 * T, by omega⟩ ≤ cutSum T mr' k := by
        intro k
        rw [cutSum_rot, cutSum_rot, hklast_rot]
        exact hk0_min (addMod k r) (Finset.mem_univ _)
      have hstep3' : 2 * linTerm T mr' ≤ T * ∑ i : Fin (3 * T + 1), mr' i :=
        circlemma_step3_pos T mr' (fun i => by dsimp only [mr', m']; omega) hmr'_min
      -- Extract 2 * linTerm T mr ≤ T * ∑ mr from hstep3'
      have hlin_mr' : linTerm T mr' = K * linTerm T mr + T * (T + 1) := by
        unfold linTerm
        have h1 : ∀ i : Fin T,
            (T - i.val) * (mr' ⟨3 * T - i.val, by omega⟩ + mr' ⟨i.val, by omega⟩) =
            K * ((T - i.val) * (mr ⟨3 * T - i.val, by omega⟩ + mr ⟨i.val, by omega⟩)) +
            2 * (T - i.val) := by
          intro i; dsimp only [mr', mr, m']; ring
        simp_rw [h1]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        have htri : (∑ i : Fin T, 2 * (T - i.val)) = T * (T + 1) := by
          have := cutSum_last_card T
          have hlin1 := cutSum_last_lin_coeff T (fun _ => 1)
          have h2 : (∑ i : Fin (3 * T + 1), ∑ j : Fin (3 * T + 1),
              if cutEdge T ⟨3 * T, by omega⟩ i j then (1 : ℕ) + 1 else 0) =
              2 * (∑ i : Fin (3 * T + 1), ∑ j : Fin (3 * T + 1),
                if cutEdge T ⟨3 * T, by omega⟩ i j then (1 : ℕ) else 0) := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; split_ifs <;> omega
          rw [← h2, hlin1] at this
          unfold linTerm at this
          have h3 : (∑ i : Fin T, (T - i.val) * (1 + 1)) = ∑ i : Fin T, 2 * (T - i.val) := by
            apply Finset.sum_congr rfl; intro i _; ring
          rw [← h3]; exact this
        rw [htri]
      have hsum_mr' : (∑ i : Fin (3 * T + 1), mr' i) = K * (∑ i : Fin (3 * T + 1), mr i) + (3 * T + 1) := by
        dsimp only [mr', mr, m']
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp
      have hstep3 : 2 * linTerm T mr ≤ T * ∑ i : Fin (3 * T + 1), mr i := by
        rw [hlin_mr', hsum_mr'] at hstep3'
        have hK_big : T * (3 * T + 1) < K := by
          have h1 : T * (3 * T + 1) ≤ T * (3 * T + 1) * (M + 1) :=
            Nat.le_mul_of_pos_right _ (Nat.succ_pos M)
          have h2 : 2 * T * (3 * T + 1) * (M + 1) = 2 * (T * (3 * T + 1) * (M + 1)) := by ring
          dsimp only [K]; omega
        by_contra hgt
        push Not at hgt
        have h1 : K * (T * ∑ i : Fin (3 * T + 1), mr i + 1) ≤ K * (2 * linTerm T mr) :=
          Nat.mul_le_mul_left K (by omega)
        have h2 : 2 * (K * linTerm T mr + T * (T + 1)) = K * (2 * linTerm T mr) + 2 * T * (T + 1) := by ring
        have h3 : T * (K * (∑ i : Fin (3 * T + 1), mr i) + (3 * T + 1)) =
            K * (T * ∑ i : Fin (3 * T + 1), mr i) + T * (3 * T + 1) := by ring
        have h4 : K * (T * ∑ i : Fin (3 * T + 1), mr i + 1) =
            K * (T * ∑ i : Fin (3 * T + 1), mr i) + K := by ring
        omega
      -- Also klast minimizes cutSum T mr (since K > max linTerm)
      have hmr_min : ∀ k : Fin (3 * T + 1), cutSum T mr ⟨3 * T, by omega⟩ ≤ cutSum T mr k := by
        intro k
        have hle := hmr'_min k
        have he1 := cutSum_add_const_bound T K mr ⟨3 * T, by omega⟩
        have he2 := cutSum_add_const_bound T K mr k
        have hmr'_eq : mr' = fun i => K * mr i + 1 := rfl
        rw [hmr'_eq, he1, he2] at hle
        have hlin_bound : ∀ u : Fin (3 * T + 1) → ℕ, (∑ i, u i) = M → linTerm T u < K := by
          intro u hu
          have hle1 : linTerm T u ≤ T * (T * (M + M)) := by
            unfold linTerm
            calc
              ∑ i : Fin T, (T - i.val) * (u ⟨3 * T - i.val, by omega⟩ + u ⟨i.val, by omega⟩)
                  ≤ ∑ _i : Fin T, T * (M + M) := by
                    apply Finset.sum_le_sum; intro i _
                    have h1 : u ⟨3 * T - i.val, by omega⟩ ≤ M := by
                      rw [← hu]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
                    have h2 : u ⟨i.val, by omega⟩ ≤ M := by
                      rw [← hu]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
                    have h3 : T - i.val ≤ T := Nat.sub_le _ _
                    nlinarith
              _ = T * (T * (M + M)) := by simp
          have hK_gt : T * (T * (M + M)) < K := by dsimp only [K]; nlinarith
          exact lt_of_le_of_lt hle1 hK_gt
        have hsum_mr_rot : ∀ q : ℕ, (∑ i : Fin (3 * T + 1), mr (addMod i q)) = M := by
          intro q
          calc
            (∑ i : Fin (3 * T + 1), mr (addMod i q)) = ∑ i : Fin (3 * T + 1), mr i :=
              (rotEquiv q).sum_comp mr
            _ = ∑ i : Fin (3 * T + 1), m i := (rotEquiv r).sum_comp m
            _ = M := rfl
        have hlb2 := hlin_bound (fun i => mr (addMod i (k.val + 1))) (hsum_mr_rot (k.val + 1))
        have hK_pos : 0 < K := by dsimp only [K]; omega
        by_contra hgt
        push Not at hgt
        have h1 : K * K * (cutSum T mr k + 1) ≤ K * K * cutSum T mr ⟨3 * T, by omega⟩ := by
          nlinarith
        nlinarith
      -- Apply circlemma_zero to mr (which has a zero entry)
      have hmr_zero : ∃ h, mr h = 0 := by
        rcases hm_zero with ⟨h, hh⟩
        refine ⟨(rotEquiv r).symm h, ?_⟩
        change m ((rotEquiv r) ((rotEquiv r).symm h)) = 0
        rw [Equiv.apply_symm_apply]; exact hh
      obtain ⟨k_zero, hk_zero⟩ := circlemma_zero T hT2 mr hmr_zero ih'
      have hmr_good : 4 * cutSum T mr ⟨3 * T, by omega⟩ ≤ nonEdgeSum T mr :=
        le_trans (Nat.mul_le_mul_left 4 (hmr_min k_zero)) hk_zero
      -- Combine cutSum_last_add_const, nonEdgeSum_add_const, hmr_good, and hstep3
      let wr : Fin (3 * T + 1) → ℕ := fun i => w (addMod i r)
      have hwr_eq : wr = fun i => mr i + x := by
        funext i; dsimp only [wr, mr]; rw [hw_eq]
      have hwr_good : 4 * cutSum T wr ⟨3 * T, by omega⟩ ≤ nonEdgeSum T wr := by
        rw [hwr_eq]
        have hc := cutSum_last_add_const T x mr
        have hne := nonEdgeSum_add_const T x mr
        have hsq1 : 2 * T * (T + 1) ≤ (3 * T + 1) * T := by
          have hT1 : 1 ≤ T := by omega
          have : 2 * T * (T + 1) = 2 * (T * T) + 2 * T := by ring
          have : (3 * T + 1) * T = 3 * (T * T) + T := by ring
          have : T ≤ T * T := Nat.le_mul_self T
          omega
        have hsq : 2 * (T * (T + 1) * x * x) ≤ (3 * T + 1) * T * x * x := by
          have h2 : 2 * (T * (T + 1) * x * x) = 2 * T * (T + 1) * x * x := by ring
          rw [h2]
          exact Nat.mul_le_mul_right x (Nat.mul_le_mul_right x hsq1)
        have hlin_x : 2 * (2 * x * linTerm T mr) ≤ 2 * x * T * (∑ i : Fin (3 * T + 1), mr i) := by
          have h1 : 2 * (2 * x * linTerm T mr) = 2 * x * (2 * linTerm T mr) := by ring
          have h2 : 2 * x * T * (∑ i : Fin (3 * T + 1), mr i) = 2 * x * (T * ∑ i : Fin (3 * T + 1), mr i) := by ring
          rw [h1, h2]
          exact Nat.mul_le_mul_left (2 * x) hstep3
        have hc2 : 4 * cutSum T (fun i => mr i + x) ⟨3 * T, by omega⟩ =
            2 * (2 * cutSum T (fun i => mr i + x) ⟨3 * T, by omega⟩) := by ring
        rw [hc2, hc, hne]
        omega
      refine ⟨addMod ⟨3 * T, by omega⟩ r, ?_⟩
      have hc_rot := cutSum_rot T r w ⟨3 * T, by omega⟩
      have hne_rot := nonEdgeSum_rot T r w
      change 4 * cutSum T (fun i => w (addMod i r)) ⟨3 * T, by omega⟩ ≤
        nonEdgeSum T (fun i => w (addMod i r)) at hwr_good
      rw [hc_rot, hne_rot] at hwr_good
      exact hwr_good

/-! ### Part 2: Maximal 3-free circular interval digraphs -/

def IsCircInt {n : ℕ} (G : Digraph (Fin n)) : Prop :=
  ∀ u v w : Fin n, @sbtw _ (LT.toSBtw _) u v w → G.Adj u w → G.Adj u v ∧ G.Adj v w

def IsThreeFree {n : ℕ} (G : Digraph (Fin n)) : Prop :=
  ∀ (m : ℕ) (c : Fin m → Fin n), m ≤ 3 → ¬ IsDirectedCycle G c

lemma no_loop {n : ℕ} {G : Digraph (Fin n)} (h : IsThreeFree G) (u : Fin n) : ¬ G.Adj u u := by
  intro huu
  refine h 1 (fun _ => u) (by omega) ⟨by omega, fun a b _ => Subsingleton.elim a b, fun a => ?_⟩
  simpa using huu

lemma no_2cyc {n : ℕ} {G : Digraph (Fin n)} (h : IsThreeFree G) {u v : Fin n}
    (huv : G.Adj u v) : ¬ G.Adj v u := by
  intro hvu
  have hne : u ≠ v := fun heq => no_loop h u (heq ▸ huv)
  let c : Fin 2 → Fin n := ![u, v]
  refine h 2 c (by omega) ⟨by omega, ?_, ?_⟩
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp [c, hne, hne.symm] at hab ⊢
  · intro a
    fin_cases a
    · change G.Adj (c 0) (c (finRotate 2 0))
      have hrot : finRotate 2 0 = 1 := by decide
      rw [hrot]; simpa [c] using huv
    · change G.Adj (c 1) (c (finRotate 2 1))
      have hrot : finRotate 2 1 = 0 := by decide
      rw [hrot]; simpa [c] using hvu

lemma no_3cyc {n : ℕ} {G : Digraph (Fin n)} (h : IsThreeFree G) {u v w : Fin n}
    (huv : G.Adj u v) (hvw : G.Adj v w) : ¬ G.Adj w u := by
  intro hwu
  have huv_ne : u ≠ v := fun heq => no_loop h u (heq ▸ huv)
  have hvw_ne : v ≠ w := fun heq => no_loop h v (heq ▸ hvw)
  have hwu_ne : w ≠ u := fun heq => no_loop h w (heq ▸ hwu)
  let c : Fin 3 → Fin n := ![u, v, w]
  refine h 3 c (by omega) ⟨by omega, ?_, ?_⟩
  · intro a b hab
    fin_cases a <;> fin_cases b <;>
      simp [c, huv_ne, huv_ne.symm, hvw_ne, hvw_ne.symm, hwu_ne, hwu_ne.symm] at hab ⊢
  · intro a
    fin_cases a
    · change G.Adj (c 0) (c (finRotate 3 0))
      have hrot : finRotate 3 0 = 1 := by decide
      rw [hrot]; simpa [c] using huv
    · change G.Adj (c 1) (c (finRotate 3 1))
      have hrot : finRotate 3 1 = 2 := by decide
      rw [hrot]; simpa [c] using hvw
    · change G.Adj (c 2) (c (finRotate 3 2))
      have hrot : finRotate 3 2 = 0 := by decide
      rw [hrot]; simpa [c] using hwu

lemma threeFree_of_no123 {n : ℕ} {G : Digraph (Fin n)}
    (h1 : ∀ u, ¬ G.Adj u u)
    (h2 : ∀ u v, G.Adj u v → ¬ G.Adj v u)
    (h3 : ∀ u v w, G.Adj u v → G.Adj v w → ¬ G.Adj w u) :
    IsThreeFree G := by
  intro m c hm ⟨hm1, _, hadj⟩
  have hm_cases : m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases hm_cases with rfl | rfl | rfl
  · exact h1 (c 0) (by simpa using hadj 0)
  · have h01 : G.Adj (c 0) (c 1) := by
      have hrot : finRotate 2 0 = 1 := by decide
      simpa [hrot] using hadj 0
    have h10 : G.Adj (c 1) (c 0) := by
      have hrot : finRotate 2 1 = 0 := by decide
      simpa [hrot] using hadj 1
    exact h2 (c 0) (c 1) h01 h10
  · have h01 : G.Adj (c 0) (c 1) := by
      have hrot : finRotate 3 0 = 1 := by decide
      simpa [hrot] using hadj 0
    have h12 : G.Adj (c 1) (c 2) := by
      have hrot : finRotate 3 1 = 2 := by decide
      simpa [hrot] using hadj 1
    have h20 : G.Adj (c 2) (c 0) := by
      have hrot : finRotate 3 2 = 0 := by decide
      simpa [hrot] using hadj 2
    exact h3 (c 0) (c 1) (c 2) h01 h12 h20

lemma acyclic_of_rank {V : Type} (G : Digraph V) (r : V → ℕ)
    (hr : ∀ u v, G.Adj u v → r u < r v) :
    ∀ (m : ℕ) (c : Fin m → V), ¬ IsDirectedCycle G c := by
  intro m c ⟨hm1, _, hadj⟩
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm1⟩, Finset.mem_univ _⟩
  obtain ⟨i0, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun i => r (c i)) hne
  have hlt := hr (c i0) (c (finRotate m i0)) (hadj i0)
  have hle := hmax (finRotate m i0) (Finset.mem_univ _)
  omega

lemma acyclic_of_cut {n : ℕ} [NeZero n] (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (h1 : ∀ u, ¬ G.Adj u u) (k : Fin n) :
    let F := Finset.univ.filter (fun p : Fin n × Fin n => G.Adj p.1 p.2 ∧ cdist p.1 k < cdist p.1 p.2)
    ∀ (m : ℕ) (c : Fin m → Fin n), ¬ IsDirectedCycle (deleteArcs G F) c := by
  intro F
  let base := addMod k 1
  apply acyclic_of_rank (deleteArcs G F) (fun u => cdist base u)
  intro u v ⟨huv, hnotF⟩
  have hne : u ≠ v := fun heq => h1 u (heq ▸ huv)
  have hle : cdist u v ≤ cdist u k := by
    by_contra hgt
    push Not at hgt
    exact hnotF (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, hgt⟩)
  have hpos : 0 < cdist u v := cdist_pos hne
  have hbu : cdist base u + cdist u k = n - 1 := by
    by_cases huk : u = k
    · subst huk
      have hkn : n ≥ 2 := by
        by_contra hlt
        have : n = 1 := by have := NeZero.pos n; omega
        exact hne (Fin.ext (by have := u.isLt; have := v.isLt; omega))
      have hbk : cdist (addMod u 1) u = n - 1 := by
        have hne1 : u ≠ addMod u 1 := by
          intro heq
          have := congrArg (cdist u) heq
          rw [cdist_self, cdist_addMod u (by omega)] at this; omega
        have hs := cdist_add_symm hne1
        rw [cdist_addMod u (by omega)] at hs; omega
      simp [base, cdist_self, hbk]
    · have hn2 : 2 ≤ n := by
        have := cdist_pos huk; have := cdist_lt u k; omega
      have hkb : cdist k base = 1 := cdist_addMod k (by omega)
      have hku : 1 ≤ cdist k u := cdist_pos (Ne.symm huk)
      have h1' : cdist k base + cdist base u = cdist k u :=
        cdist_add_eq k base u (by omega)
      have h2' := cdist_add_symm huk
      omega
  have htri : cdist base u + cdist u v < n := by omega
  have heq := cdist_triangle_of_lt base u v htri
  omega

def addArc {n : ℕ} (G : Digraph (Fin n)) (u v : Fin n) : Digraph (Fin n) where
  Adj a b := G.Adj a b ∨ (a = u ∧ b = v)

instance {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj] (u v : Fin n) :
    DecidableRel (addArc G u v).Adj := by
  intro a b; unfold addArc; infer_instance

lemma addArc_circInt {n : ℕ} {G : Digraph (Fin n)} (hci : IsCircInt G) {u v : Fin n}
    (hmid : ∀ w : Fin n, @sbtw _ (LT.toSBtw _) u w v → G.Adj u w ∧ G.Adj w v) :
    IsCircInt (addArc G u v) := by
  intro a b c habc hac
  rcases hac with hac | ⟨rfl, rfl⟩
  · exact ⟨Or.inl (hci a b c habc hac).1, Or.inl (hci a b c habc hac).2⟩
  · exact ⟨Or.inl (hmid b habc).1, Or.inl (hmid b habc).2⟩

lemma addArc_threeFree {n : ℕ} {G : Digraph (Fin n)} (h3 : IsThreeFree G) {u v : Fin n}
    (hne : u ≠ v) (hnvu : ¬ G.Adj v u)
    (hno3 : ∀ w : Fin n, ¬ (G.Adj v w ∧ G.Adj w u)) :
    IsThreeFree (addArc G u v) := by
  apply threeFree_of_no123
  · intro a ha
    rcases ha with ha | ⟨rfl, heq⟩
    · exact no_loop h3 a ha
    · exact hne heq
  · intro a b hab hba
    rcases hab with hab | ⟨rfl, rfl⟩
    · rcases hba with hba | ⟨rfl, rfl⟩
      · exact no_2cyc h3 hab hba
      · exact hnvu hab
    · rcases hba with hba | ⟨heq, _⟩
      · exact hnvu hba
      · exact hne heq.symm
  · intro a b c hab hbc hca
    rcases hab with hab | ⟨rfl, rfl⟩
    · rcases hbc with hbc | ⟨rfl, rfl⟩
      · rcases hca with hca | ⟨rfl, rfl⟩
        · exact no_3cyc h3 hab hbc hca
        · exact hno3 b ⟨hab, hbc⟩
      · rcases hca with hca | ⟨heq1, heq2⟩
        · exact hno3 a ⟨hca, hab⟩
        · exact hne heq1.symm
    · rcases hbc with hbc | ⟨heq, _⟩
      · rcases hca with hca | ⟨heq1, heq2⟩
        · exact hno3 c ⟨hbc, hca⟩
        · exact hne heq2
      · exact hne heq.symm

def IsMaximal {n : ℕ} (G : Digraph (Fin n)) : Prop :=
  ∀ u v : Fin n, u ≠ v → ¬ G.Adj u v → ¬ G.Adj v u →
    ¬ (IsCircInt (addArc G u v) ∧ IsThreeFree (addArc G u v))

lemma orderedNonEdges_addArc_lt {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    {u v : Fin n} (hne : u ≠ v) (hnuv : ¬ G.Adj u v) (hnvu : ¬ G.Adj v u) :
    orderedNonEdges (addArc G u v) < orderedNonEdges G := by
  unfold orderedNonEdges
  apply Finset.card_lt_card
  have hsub : Finset.univ.filter (fun p : Fin n × Fin n =>
      p.1 ≠ p.2 ∧ ¬ (addArc G u v).Adj p.1 p.2 ∧ ¬ (addArc G u v).Adj p.2 p.1) ⊆
      Finset.univ.filter (fun p : Fin n × Fin n =>
      p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨-, hne', h1, h2⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne', fun h => h1 (Or.inl h), fun h => h2 (Or.inl h)⟩
  rw [Finset.ssubset_iff_of_subset hsub]
  refine ⟨(u, v), ?_, ?_⟩
  · simp [hne, hnuv, hnvu]
  · simp [addArc]

def outDeg {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj] (u : Fin n) : ℕ :=
  (Finset.univ.filter (fun w : Fin n => G.Adj u w)).card

def inDeg {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj] (u : Fin n) : ℕ :=
  (Finset.univ.filter (fun w : Fin n => G.Adj w u)).card

lemma adj_iff_cdist_le_outDeg {n : ℕ} [NeZero n] {G : Digraph (Fin n)} [DecidableRel G.Adj]
    (hci : IsCircInt G) (h3 : IsThreeFree G) (u w : Fin n) :
    G.Adj u w ↔ 1 ≤ cdist u w ∧ cdist u w ≤ outDeg G u := by
  let S := Finset.univ.filter (fun x : Fin n => G.Adj u x)
  by_cases hS : S.Nonempty
  · obtain ⟨x0, hx0, hmax⟩ := Finset.exists_max_image S (fun x => cdist u x) hS
    set d := cdist u x0
    have hd_lt : d < n := cdist_lt u x0
    have hmem : ∀ x : Fin n, G.Adj u x ↔ 1 ≤ cdist u x ∧ cdist u x ≤ d := by
      intro x
      constructor
      · intro hux
        have hne : u ≠ x := fun heq => no_loop h3 u (heq ▸ hux)
        exact ⟨cdist_pos hne, hmax x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hux⟩)⟩
      · rintro ⟨h1, h2⟩
        rcases eq_or_lt_of_le h2 with heq | hlt
        · have hx : x = x0 := by
            rw [← addMod_cdist u x, ← addMod_cdist u x0, heq]
          rw [hx]; exact (Finset.mem_filter.mp hx0).2
        · have hsbtw : @sbtw _ (LT.toSBtw _) u x x0 := (sbtw_iff_cdist u x x0).mpr ⟨h1, hlt⟩
          exact (hci u x x0 hsbtw (Finset.mem_filter.mp hx0).2).1
    have hcard : outDeg G u = d := by
      unfold outDeg
      have hsub : Finset.univ.filter (fun x : Fin n => G.Adj u x) =
          (Finset.Icc 1 d).attach.image (fun m => addMod u m.val) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists, Finset.mem_Icc, hmem]
        constructor
        · intro ⟨h1, h2⟩; exact ⟨cdist u x, ⟨h1, h2⟩, addMod_cdist u x⟩
        · rintro ⟨m, ⟨h1, h2⟩, rfl⟩; rw [cdist_addMod u (by omega)]; exact ⟨h1, h2⟩
      rw [hsub, Finset.card_image_of_injective]
      · rw [Finset.card_attach, Nat.card_Icc]; omega
      · intro a b hab
        have ha := Finset.mem_Icc.mp a.2
        have hb := Finset.mem_Icc.mp b.2
        have hc := congrArg (cdist u) hab
        rw [cdist_addMod u (by omega), cdist_addMod u (by omega)] at hc
        exact Subtype.ext hc
    rw [hcard]; exact hmem w
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    dsimp only [S] at hS
    have hdeg0 : outDeg G u = 0 := by unfold outDeg; rw [hS]; simp
    rw [hdeg0]
    constructor
    · intro h
      have hw : w ∈ Finset.univ.filter (fun x : Fin n => G.Adj u x) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
      rw [hS] at hw; exact False.elim (Finset.notMem_empty _ hw)
    · intro ⟨h1, h2⟩; omega

lemma adj_iff_cdist_le_inDeg {n : ℕ} [NeZero n] {G : Digraph (Fin n)} [DecidableRel G.Adj]
    (hci : IsCircInt G) (h3 : IsThreeFree G) (w u : Fin n) :
    G.Adj w u ↔ 1 ≤ cdist w u ∧ cdist w u ≤ inDeg G u := by
  let S := Finset.univ.filter (fun x : Fin n => G.Adj x u)
  by_cases hS : S.Nonempty
  · obtain ⟨x0, hx0, hmax⟩ := Finset.exists_max_image S (fun x => cdist x u) hS
    set d := cdist x0 u
    have hd_lt : d < n := cdist_lt x0 u
    have hmem : ∀ x : Fin n, G.Adj x u ↔ 1 ≤ cdist x u ∧ cdist x u ≤ d := by
      intro x
      constructor
      · intro hxu
        have hne : x ≠ u := fun heq => no_loop h3 u (heq ▸ hxu)
        exact ⟨cdist_pos hne, hmax x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxu⟩)⟩
      · rintro ⟨h1, h2⟩
        rcases eq_or_lt_of_le h2 with heq | hlt
        · have hx : x = x0 := by
            have hne1 : x ≠ u := fun heq' => by rw [heq', cdist_self] at h1; omega
            have hne2 : x0 ≠ u := fun heq' => by
              have : d = 0 := by dsimp only [d]; rw [heq', cdist_self]
              omega
            have hs1 := cdist_add_symm hne1
            have hs2 := cdist_add_symm hne2
            have hux : cdist u x = cdist u x0 := by omega
            rw [← addMod_cdist u x, ← addMod_cdist u x0, hux]
          rw [hx]; exact (Finset.mem_filter.mp hx0).2
        · have hne_x : x ≠ u := fun heq' => by rw [heq', cdist_self] at h1; omega
          have hne_x0 : x0 ≠ u := fun heq' => by
            have : d = 0 := by dsimp only [d]; rw [heq', cdist_self]
            omega
          have hne_xx0 : x0 ≠ x := fun heq' => by
            have : cdist x u = d := by dsimp only [d]; rw [heq']
            omega
          have hcx : cdist x0 x = d - cdist x u := by
            have hs1 := cdist_add_symm hne_x
            have hs2 := cdist_add_symm hne_x0
            have hle : cdist u x0 ≤ cdist u x := by omega
            have ha := cdist_add_eq u x0 x hle
            omega
          have hsbtw : @sbtw _ (LT.toSBtw _) x0 x u :=
            (sbtw_iff_cdist x0 x u).mpr ⟨by omega, by omega⟩
          exact (hci x0 x u hsbtw (Finset.mem_filter.mp hx0).2).2
    have hcard : inDeg G u = d := by
      unfold inDeg
      have hsub : Finset.univ.filter (fun x : Fin n => G.Adj x u) =
          (Finset.Icc 1 d).attach.image (fun m => addMod u (n - m.val)) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists, Finset.mem_Icc, hmem]
        constructor
        · intro ⟨h1, h2⟩
          have hne : x ≠ u := fun heq => by rw [heq, cdist_self] at h1; omega
          have hs := cdist_add_symm hne
          refine ⟨cdist x u, ⟨h1, h2⟩, ?_⟩
          rw [show n - cdist x u = cdist u x by omega, addMod_cdist]
        · rintro ⟨m, ⟨h1, h2⟩, rfl⟩
          have hne : addMod u (n - m) ≠ u := by
            intro heq
            have hc := congrArg (cdist u) heq
            rw [cdist_addMod u (by omega), cdist_self] at hc; omega
          have hs := cdist_add_symm hne
          rw [cdist_addMod u (by omega)] at hs
          omega
      rw [hsub, Finset.card_image_of_injective]
      · rw [Finset.card_attach, Nat.card_Icc]; omega
      · intro a b hab
        have ha := Finset.mem_Icc.mp a.2
        have hb := Finset.mem_Icc.mp b.2
        have hc := congrArg (cdist u) hab
        rw [cdist_addMod u (by omega), cdist_addMod u (by omega)] at hc
        exact Subtype.ext (by omega)
    rw [hcard]; exact hmem w
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    dsimp only [S] at hS
    have hdeg0 : inDeg G u = 0 := by unfold inDeg; rw [hS]; simp
    rw [hdeg0]
    constructor
    · intro h
      have hw : w ∈ Finset.univ.filter (fun x : Fin n => G.Adj x u) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
      rw [hS] at hw; exact False.elim (Finset.notMem_empty _ hw)
    · intro ⟨h1, h2⟩; omega

lemma outDeg_add_inDeg_lt {n : ℕ} [NeZero n] {G : Digraph (Fin n)} [DecidableRel G.Adj]
    (_hci : IsCircInt G) (h3 : IsThreeFree G) (u : Fin n) :
    outDeg G u + inDeg G u < n := by
  have hdisj : Disjoint
      (Finset.univ.filter (fun w : Fin n => G.Adj u w))
      (Finset.univ.filter (fun w : Fin n => G.Adj w u)) := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact no_2cyc h3 h1 h2
  have hsub : (Finset.univ.filter (fun w : Fin n => G.Adj u w)) ∪
      (Finset.univ.filter (fun w : Fin n => G.Adj w u)) ⊆ Finset.univ.erase u := by
    intro w hw
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase, and_true] at hw ⊢
    rintro rfl
    rcases hw with h | h <;> exact no_loop h3 w h
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem (Finset.mem_univ u),
    Finset.card_univ, Fintype.card_fin] at hc
  have hn : 0 < n := NeZero.pos n
  unfold outDeg inDeg; omega

/-- Maximal 3-free circular interval theorem: `∃ F, ... ∧ 4 * F.card ≤ orderedNonEdges G`. -/
lemma maximal_circInt_bound {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (hci : IsCircInt G) (h3 : IsThreeFree G) (hmax : IsMaximal G) :
    ∃ F : Finset (Fin n × Fin n), (∀ p ∈ F, G.Adj p.1 p.2) ∧
      (∀ (m : ℕ) (c : Fin m → Fin n), ¬ IsDirectedCycle (deleteArcs G F) c) ∧
      4 * F.card ≤ orderedNonEdges G := by
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨∅, by simp, ?_, by simp⟩
    intro m c ⟨hm1, _, _⟩
    exact Fin.elim0 (c ⟨0, hm1⟩)
  have : NeZero n := ⟨hn0⟩
  -- Subcase A: some vertex has outDeg = 0 or inDeg = 0 -> G itself is acyclic!
  by_cases hdeg : ∃ v : Fin n, outDeg G v = 0 ∨ inDeg G v = 0
  · rcases hdeg with ⟨v, hv | hv⟩
    · refine ⟨∅, by simp, ?_, by simp⟩
      have hno_out : ∀ w, ¬ G.Adj v w := fun w h => by
        have := (adj_iff_cdist_le_outDeg hci h3 v w).mp h; omega
      apply acyclic_of_rank (deleteArcs G ∅) (fun u => cdist (addMod v 1) u)
      intro u w ⟨huw, _⟩
      have hne : u ≠ w := fun heq => no_loop h3 u (heq ▸ huw)
      have huv : u ≠ v := fun heq => hno_out w (heq ▸ huw)
      have hnot_sbtw : ¬ @sbtw _ (LT.toSBtw _) u v w := fun hs => hno_out w (hci u v w hs huw).2
      rw [sbtw_iff_cdist] at hnot_sbtw
      have h1 : cdist u w ≤ cdist u v := by
        have hpos := cdist_pos huv; omega
      have hn2 : 2 ≤ n := by have := cdist_pos hne; have := cdist_lt u w; omega
      have hvb : cdist v (addMod v 1) = 1 := cdist_addMod v (by omega)
      have hbu : cdist (addMod v 1) u + cdist u v = n - 1 := by
        have hvu := cdist_pos (Ne.symm huv)
        have ha := cdist_add_eq v (addMod v 1) u (by omega)
        have hs := cdist_add_symm huv
        omega
      have htri := cdist_triangle_of_lt (addMod v 1) u w (by omega)
      have hpos := cdist_pos hne
      omega
    · refine ⟨∅, by simp, ?_, by simp⟩
      have hno_in : ∀ w, ¬ G.Adj w v := fun w h => by
        have := (adj_iff_cdist_le_inDeg hci h3 w v).mp h; omega
      apply acyclic_of_rank (deleteArcs G ∅) (fun u => cdist v u)
      intro u w ⟨huw, _⟩
      have hne : u ≠ w := fun heq => no_loop h3 u (heq ▸ huw)
      have hwv : w ≠ v := fun heq => hno_in u (heq ▸ huw)
      by_cases huv : u = v
      · subst huv; rw [cdist_self]; exact cdist_pos (Ne.symm hwv)
      · have hnot_sbtw : ¬ @sbtw _ (LT.toSBtw _) u v w := fun hs => hno_in u (hci u v w hs huw).1
        rw [sbtw_iff_cdist] at hnot_sbtw
        have h1 : cdist u w ≤ cdist u v := by have := cdist_pos huv; omega
        have hs := cdist_add_symm huv
        have htri : cdist v u + cdist u w < n := by
          have : cdist u w ≠ cdist u v := by
            intro heq
            exact hwv (by rw [← addMod_cdist u w, ← addMod_cdist u v, heq])
          omega
        have heq := cdist_triangle_of_lt v u w htri
        have hpos := cdist_pos hne
        omega
  -- Subcase B: every vertex has outDeg ≥ 1 and inDeg ≥ 1
  push Not at hdeg
  have hout_pos : ∀ v : Fin n, 1 ≤ outDeg G v := fun v => by have := (hdeg v).1; omega
  have hin_pos : ∀ v : Fin n, 1 ≤ inDeg G v := fun v => by have := (hdeg v).2; omega
  have hn3 : 3 ≤ n := by
    have := outDeg_add_inDeg_lt hci h3 ⟨0, NeZero.pos n⟩
    have := hout_pos ⟨0, NeZero.pos n⟩
    have := hin_pos ⟨0, NeZero.pos n⟩
    omega
  have hadj_succ : ∀ u : Fin n, G.Adj u (addMod u 1) := fun u => by
    rw [adj_iff_cdist_le_outDeg hci h3, cdist_addMod u (by omega)]
    exact ⟨le_rfl, hout_pos u⟩
  have hout_step : ∀ u : Fin n, outDeg G u ≤ outDeg G (addMod u 1) + 1 := by
    intro u
    by_cases h1 : outDeg G u = 1
    · omega
    · have hge2 : 2 ≤ outDeg G u := by have := hout_pos u; omega
      have hlt : outDeg G u < n := by have := outDeg_add_inDeg_lt hci h3 u; omega
      let w := addMod u (outDeg G u)
      have huw : G.Adj u w := by
        rw [adj_iff_cdist_le_outDeg hci h3, cdist_addMod u hlt]; exact ⟨by omega, le_rfl⟩
      have hsbtw : @sbtw _ (LT.toSBtw _) u (addMod u 1) w := by
        rw [sbtw_iff_cdist, cdist_addMod u (by omega), cdist_addMod u hlt]; omega
      have hsw : G.Adj (addMod u 1) w := (hci u (addMod u 1) w hsbtw huw).2
      have hcd : cdist (addMod u 1) w = outDeg G u - 1 := by
        have h := cdist_le_of_addMod_le u w 1 (by rw [cdist_addMod u hlt]; omega)
        rw [cdist_addMod u hlt] at h; exact h
      have := (adj_iff_cdist_le_outDeg hci h3 (addMod u 1) w).mp hsw
      omega
  have hin_step : ∀ u : Fin n, inDeg G (addMod u 1) ≤ inDeg G u + 1 := by
    intro u
    let v := addMod u 1
    change inDeg G v ≤ inDeg G u + 1
    by_cases h1 : inDeg G v = 1
    · omega
    · have hge2 : 2 ≤ inDeg G v := by have := hin_pos v; omega
      have hlt : inDeg G v < n := by have := outDeg_add_inDeg_lt hci h3 v; omega
      let w := addMod v (n - inDeg G v)
      have hwv_cd : cdist w v = inDeg G v := by
        have hne : w ≠ v := by
          intro heq
          have hc := congrArg (cdist v) heq
          rw [cdist_addMod v (by omega), cdist_self] at hc; omega
        have hs := cdist_add_symm hne
        rw [cdist_addMod v (by omega)] at hs; omega
      have hwv : G.Adj w v := by
        rw [adj_iff_cdist_le_inDeg hci h3, hwv_cd]; exact ⟨by omega, le_rfl⟩
      have hwu_cd : cdist w u = inDeg G v - 1 := by
        have hne_wu : w ≠ u := by
          intro heq
          have : cdist u v = 1 := cdist_addMod u (by omega)
          rw [← heq] at this; omega
        have huv_cd : cdist u v = 1 := cdist_addMod u (by omega)
        have hwu_lt : cdist w u + cdist u v < n := by
          have hne_vu : v ≠ u := by
            intro heq; have := congrArg (cdist u) heq
            rw [cdist_addMod u (by omega), cdist_self] at this; omega
          have hs1 := cdist_add_symm hne_wu
          have hvu : cdist v u = n - 1 := by
            have := cdist_add_symm (Ne.symm hne_vu); omega
          have hvw : cdist v w = n - inDeg G v := cdist_addMod v (by omega)
          have ha := cdist_add_eq v w u (by omega)
          omega
        have htri := cdist_triangle_of_lt w u v hwu_lt
        omega
      have hsbtw : @sbtw _ (LT.toSBtw _) w u v := by
        rw [sbtw_iff_cdist]; omega
      have hwu : G.Adj w u := (hci w u v hsbtw hwv).1
      have := (adj_iff_cdist_le_inDeg hci h3 w u).mp hwu
      omega
  -- CSS (2): for adjacent pair (i, i+1), outDeg drops iff inDeg rises
  have htwin_iff : ∀ i : Fin n,
      outDeg G i = outDeg G (addMod i 1) + 1 ↔ inDeg G (addMod i 1) = inDeg G i + 1 := by
    intro i
    let v := addMod i 1
    constructor
    · intro hout_eq
      have hin_le : inDeg G v ≤ inDeg G i + 1 := hin_step i
      by_contra hne
      have hne' : inDeg G v ≠ inDeg G i + 1 := hne
      have hin_lt : inDeg G v ≤ inDeg G i := by omega
      have hinv_lt : inDeg G v + 1 < n := by
        have := outDeg_add_inDeg_lt hci h3 i
        have := hout_pos i; omega
      let u := addMod v (n - (inDeg G v + 1))
      have huv_cd : cdist u v = inDeg G v + 1 := by
        have hne_uv : u ≠ v := by
          intro heq
          have hc := congrArg (cdist v) heq
          rw [cdist_addMod v (by omega), cdist_self] at hc; omega
        have hs := cdist_add_symm hne_uv
        rw [cdist_addMod v (by omega)] at hs; omega
      have hui_cd : cdist u i = inDeg G v := by
        have hvu : cdist v i = n - 1 := by
          have hne_iv : i ≠ v := by
            intro heq; have := congrArg (cdist i) heq
            rw [cdist_addMod i (by omega), cdist_self] at this; omega
          have hs := cdist_add_symm hne_iv
          rw [cdist_addMod i (by omega)] at hs; omega
        have hvu_eq := cdist_add_eq v u i (by rw [cdist_addMod v (by omega)]; omega)
        rw [cdist_addMod v (by omega)] at hvu_eq
        omega
      have hui : G.Adj u i := by
        rw [adj_iff_cdist_le_inDeg hci h3, hui_cd]
        exact ⟨hin_pos v, hin_lt⟩
      have hiv : G.Adj i v := hadj_succ i
      have huv_ne : u ≠ v := fun heq => by rw [heq, cdist_self] at huv_cd; omega
      have hnuv : ¬ G.Adj u v := fun h => by
        have := (adj_iff_cdist_le_inDeg hci h3 u v).mp h; omega
      have hnvu : ¬ G.Adj v u := fun h => no_3cyc h3 hui hiv h
      apply hmax u v huv_ne hnuv hnvu
      refine ⟨addArc_circInt hci ?_, addArc_threeFree h3 huv_ne hnvu ?_⟩
      · intro w hw
        rw [sbtw_iff_cdist] at hw
        rcases eq_or_lt_of_le (show cdist u w ≤ inDeg G v by omega) with heq | hlt
        · have hwi : w = i := by rw [← addMod_cdist u w, ← addMod_cdist u i, heq, hui_cd]
          rw [hwi]; exact ⟨hui, hiv⟩
        · have hsbtw1 : @sbtw _ (LT.toSBtw _) u w i := (sbtw_iff_cdist u w i).mpr ⟨hw.1, by omega⟩
          have huw : G.Adj u w := (hci u w i hsbtw1 hui).1
          have hwv_cd : cdist w v = cdist u v - cdist u w := by
            have := cdist_add_eq u w v (le_of_lt hw.2); omega
          have hwv : G.Adj w v := by
            rw [adj_iff_cdist_le_inDeg hci h3, hwv_cd]; omega
          exact ⟨huw, hwv⟩
      · intro w ⟨hvw, hwu⟩
        have hvw_cd := (adj_iff_cdist_le_outDeg hci h3 v w).mp hvw
        have hiv_cd : cdist i v = 1 := cdist_addMod i (by omega)
        have hout_eq' : outDeg G i = outDeg G v + 1 := hout_eq
        have hiw_lt : cdist i v + cdist v w < n := by
          have := outDeg_add_inDeg_lt hci h3 i; omega
        have hiw_cd := cdist_triangle_of_lt i v w hiw_lt
        have hiw : G.Adj i w := by
          rw [adj_iff_cdist_le_outDeg hci h3, hiw_cd]; omega
        exact no_3cyc h3 hui hiw hwu
    · intro hin_eq
      have hout_le : outDeg G i ≤ outDeg G v + 1 := hout_step i
      by_contra hne
      have hout_lt : outDeg G i ≤ outDeg G v := by
        have hne' : outDeg G i ≠ outDeg G v + 1 := hne
        omega
      have hout_n : outDeg G i + 1 < n := by
        have := outDeg_add_inDeg_lt hci h3 v
        have := hin_pos v; omega
      let w := addMod i (outDeg G i + 1)
      have hiw_cd : cdist i w = outDeg G i + 1 := cdist_addMod i hout_n
      have hvw_cd : cdist v w = outDeg G i := by
        have h := cdist_le_of_addMod_le i w 1 (by omega)
        rw [hiw_cd] at h; exact h
      have hvw : G.Adj v w := by
        rw [adj_iff_cdist_le_outDeg hci h3, hvw_cd]
        exact ⟨hout_pos i, hout_lt⟩
      have hiv : G.Adj i v := hadj_succ i
      have hiw_ne : i ≠ w := fun heq => by rw [heq, cdist_self] at hiw_cd; omega
      have hniw : ¬ G.Adj i w := fun h => by
        have := (adj_iff_cdist_le_outDeg hci h3 i w).mp h; omega
      have hnwi : ¬ G.Adj w i := fun h => no_3cyc h3 hiv hvw h
      apply hmax i w hiw_ne hniw hnwi
      refine ⟨addArc_circInt hci ?_, addArc_threeFree h3 hiw_ne hnwi ?_⟩
      · intro x hx
        rw [sbtw_iff_cdist] at hx
        rcases eq_or_lt_of_le (show 1 ≤ cdist i x by omega) with heq | hgt
        · have hxv : x = v := by
            rw [← addMod_cdist i x, ← heq]
          rw [hxv]; exact ⟨hiv, hvw⟩
        · have hix : G.Adj i x := by
            rw [adj_iff_cdist_le_outDeg hci h3]; omega
          have hvx_cd : cdist v x = cdist i x - 1 := cdist_le_of_addMod_le i x 1 (by omega)
          have hsbtw2 : @sbtw _ (LT.toSBtw _) v x w :=
            (sbtw_iff_cdist v x w).mpr ⟨by omega, by omega⟩
          exact ⟨hix, (hci v x w hsbtw2 hvw).2⟩
      · intro x ⟨hwx, hxi⟩
        have hxi_cd := (adj_iff_cdist_le_inDeg hci h3 x i).mp hxi
        have hiv_cd : cdist i v = 1 := cdist_addMod i (by omega)
        have hin_eq' : inDeg G v = inDeg G i + 1 := hin_eq
        have hxv_lt : cdist x i + cdist i v < n := by
          have := outDeg_add_inDeg_lt hci h3 v; omega
        have hxv_cd := cdist_triangle_of_lt x i v hxv_lt
        have hxv : G.Adj x v := by
          rw [adj_iff_cdist_le_inDeg hci h3, hxv_cd]; omega
        exact no_3cyc h3 hvw hwx hxv
  -- Define boundaries B := {i | outDeg i ≠ outDeg (i+1) + 1}
  let B : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => outDeg G i ≠ outDeg G (addMod i 1) + 1)
  have hB_nonempty : B.Nonempty := by
    by_contra hE
    rw [Finset.not_nonempty_iff_eq_empty] at hE
    have hall : ∀ i : Fin n, outDeg G i = outDeg G (addMod i 1) + 1 := by
      intro i
      by_contra hne
      have : i ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
      rw [hE] at this; exact Finset.notMem_empty _ this
    have hsum1 : (∑ i : Fin n, outDeg G i) = ∑ i : Fin n, (outDeg G (addMod i 1) + 1) :=
      Finset.sum_congr rfl (fun i _ => hall i)
    have hsum2 : (∑ i : Fin n, outDeg G (addMod i 1)) = ∑ i : Fin n, outDeg G i :=
      Equiv.sum_comp (rotEquiv 1) (outDeg G)
    rw [Finset.sum_add_distrib, hsum2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one] at hsum1
    omega
  set s := B.card
  have hs_pos : 0 < s := Finset.card_pos.mpr hB_nonempty
  have : NeZero s := ⟨by omega⟩
  let b : Fin s ↪o Fin n := B.orderEmbOfFin rfl
  have hb_mem : ∀ h : Fin s, b h ∈ B := fun h => B.orderEmbOfFin_mem rfl h
  have hb_mem_iff : ∀ u : Fin n, u ∈ B ↔ ∃ h : Fin s, b h = u := by
    intro u
    constructor
    · intro hu
      have : u ∈ Set.range b := by rw [Finset.range_orderEmbOfFin]; exact hu
      exact this
    · rintro ⟨h, rfl⟩; exact hb_mem h
  -- Key properties of lastOut and firstIn
  let lastOut (u : Fin n) : Fin n := addMod u (outDeg G u)
  let firstIn (u : Fin n) : Fin n := addMod u (n - inDeg G u)
  have hlastOut_twin : ∀ u : Fin n, u ∉ B → lastOut u = lastOut (addMod u 1) := by
    intro u hu
    have heq : outDeg G u = outDeg G (addMod u 1) + 1 := by
      by_contra hne; exact hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
    dsimp only [lastOut]
    rw [addMod_add, show 1 + outDeg G (addMod u 1) = outDeg G u by omega]
  have hlastOut_mem_B : ∀ u : Fin n, lastOut u ∈ B := by
    intro u
    let y := lastOut u
    by_contra hy
    have heq : outDeg G y = outDeg G (addMod y 1) + 1 := by
      by_contra hne; exact hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
    have hin_eq : inDeg G (addMod y 1) = inDeg G y + 1 := (htwin_iff y).mp heq
    have hout_lt : outDeg G u + 1 < n := by
      have := outDeg_add_inDeg_lt hci h3 u; have := hin_pos u; omega
    have huy : G.Adj u y := by
      rw [adj_iff_cdist_le_outDeg hci h3, cdist_addMod u (by omega)]
      exact ⟨hout_pos u, le_rfl⟩
    have huy_in := (adj_iff_cdist_le_inDeg hci h3 u y).mp huy
    have huy1_cd : cdist u (addMod y 1) = outDeg G u + 1 := by
      dsimp only [y, lastOut]; rw [addMod_add, cdist_addMod u hout_lt]
    have huy1 : G.Adj u (addMod y 1) := by
      rw [adj_iff_cdist_le_inDeg hci h3, huy1_cd, hin_eq]
      have : cdist u y = outDeg G u := cdist_addMod u (by omega)
      omega
    have := (adj_iff_cdist_le_outDeg hci h3 u (addMod y 1)).mp huy1
    omega
  -- Block assignment: block u is the unique h minimizing cdist u (b h)
  have hblock_ex : ∀ u : Fin n, ∃ h : Fin s, ∀ h' : Fin s, cdist u (b h) ≤ cdist u (b h') :=
    fun u => by
      obtain ⟨h, -, hm⟩ := Finset.exists_min_image Finset.univ (fun h : Fin s => cdist u (b h))
        Finset.univ_nonempty
      exact ⟨h, fun h' => hm h' (Finset.mem_univ h')⟩
  let block (u : Fin n) : Fin s := Classical.choose (hblock_ex u)
  have hblock_min : ∀ u : Fin n, ∀ h' : Fin s, cdist u (b (block u)) ≤ cdist u (b h') :=
    fun u => Classical.choose_spec (hblock_ex u)
  have hblock_b : ∀ h : Fin s, block (b h) = h := by
    intro h
    have hle := hblock_min (b h) h
    rw [cdist_self] at hle
    exact b.injective ((cdist_eq_zero _ _).mp (Nat.eq_zero_of_le_zero hle)).symm
  -- No boundary strictly between u and b (block u), so lastOut u = lastOut (b (block u))
  have hno_B_between : ∀ u : Fin n, ∀ k : ℕ, k < cdist u (b (block u)) → addMod u k ∉ B := by
    intro u k hk hmem
    obtain ⟨h', hh'⟩ := (hb_mem_iff _).mp hmem
    have hle := hblock_min u h'
    rw [hh', cdist_addMod u (lt_trans hk (cdist_lt _ _))] at hle
    omega
  have hlastOut_block : ∀ u : Fin n, lastOut u = lastOut (b (block u)) := by
    intro u
    suffices ∀ d : ℕ, ∀ x : Fin n, cdist x (b (block u)) = d →
        (∀ k < d, addMod x k ∉ B) → lastOut x = lastOut (b (block u)) by
      exact this (cdist u (b (block u))) u rfl (hno_B_between u)
    intro d
    induction d with
    | zero =>
      intro x hx _
      rw [(cdist_eq_zero x _).mp hx]
    | succ d ih =>
      intro x hx hno
      have hx_notB : x ∉ B := by
        have := hno 0 (by omega); rwa [addMod_zero] at this
      rw [hlastOut_twin x hx_notB]
      apply ih (addMod x 1)
      · have := cdist_le_of_addMod_le x (b (block u)) 1 (by omega); omega
      · intro k hk
        rw [addMod_add]
        exact hno (1 + k) (by omega)
  -- Cyclic order of b : Fin s ↪o Fin n agrees with Fin s cyclic order!
  have hb_cdist_mono : ∀ h h1 h2 : Fin s, cdist h h1 < cdist h h2 →
      cdist (b h) (b h1) < cdist (b h) (b h2) := by
    intro h h1 h2 hlt
    have hlt_lt : ∀ x y : Fin s, x < y → b x < b y := fun x y hxy => b.strictMono hxy
    simp only [cdist] at hlt ⊢
    by_cases h_1 : h.val ≤ h1.val <;> by_cases h_2 : h.val ≤ h2.val
    · rw [if_pos h_1, if_pos h_2] at hlt
      have h12 : h1 < h2 := Fin.lt_def.mpr (by omega)
      have hb1 : (b h).val ≤ (b h1).val := b.monotone (Fin.le_def.mpr h_1)
      have hb2 : (b h).val ≤ (b h2).val := b.monotone (Fin.le_def.mpr h_2)
      have hb12 : (b h1).val < (b h2).val := hlt_lt h1 h2 h12
      rw [if_pos hb1, if_pos hb2]; omega
    · have hb1 : (b h).val ≤ (b h1).val := b.monotone (Fin.le_def.mpr h_1)
      have hb2 : ¬ (b h).val ≤ (b h2).val := by
        have : h2 < h := Fin.lt_def.mpr (by omega)
        have := hlt_lt h2 h this; exact not_le_of_gt this
      rw [if_pos hb1, if_neg hb2]
      have := (b h1).isLt; have := (b h2).isLt; omega
    · simp only [if_neg h_1, if_pos h_2] at hlt; omega
    · rw [if_neg h_1, if_neg h_2] at hlt
      have h12 : h1 < h2 := Fin.lt_def.mpr (by omega)
      have hb1 : ¬ (b h).val ≤ (b h1).val := not_le_of_gt (hlt_lt h1 h (Fin.lt_def.mpr (by omega)))
      have hb2 : ¬ (b h).val ≤ (b h2).val := not_le_of_gt (hlt_lt h2 h (Fin.lt_def.mpr (by omega)))
      have hb12 : (b h1).val < (b h2).val := hlt_lt h1 h2 h12
      rw [if_neg hb1, if_neg hb2]; omega
  -- Define t_h := cdist h (block (lastOut (b h)))
  let jump (h : Fin s) : Fin s := block (lastOut (b h))
  have hb_jump : ∀ h : Fin s, b (jump h) = lastOut (b h) := by
    intro h
    obtain ⟨h', hh'⟩ := (hb_mem_iff _).mp (hlastOut_mem_B (b h))
    have : jump h = h' := by dsimp only [jump]; rw [← hh', hblock_b]
    rw [this, hh']
  let stepLen (h : Fin s) : ℕ := cdist h (jump h)
  -- For every h, stepLen h ≥ 1 (cannot have lastOut (b h) = b h since outDeg ≥ 1)
  have hstep_pos : ∀ h : Fin s, 1 ≤ stepLen h := by
    intro h
    by_contra h0
    dsimp only [stepLen] at h0
    have hze : jump h = h := ((cdist_eq_zero h (jump h)).mp (by omega)).symm
    have heq : lastOut (b h) = b h := by rw [← hb_jump h, hze]
    have hc := congrArg (cdist (b h)) heq
    have hout_lt : outDeg G (b h) < n := by have := outDeg_add_inDeg_lt hci h3 (b h); omega
    rw [cdist_addMod (b h) hout_lt, cdist_self] at hc
    have := hout_pos (b h); omega
  -- Crucially: stepLen h ≤ stepLen (addMod h 1)!
  have hblock_succ_b : ∀ h : Fin s, block (addMod (b h) 1) = addMod h 1 := by
    intro h
    by_cases hs1 : s = 1
    · exact Fin.ext (by have := (block (addMod (b h) 1)).isLt; have := (addMod h 1).isLt; omega)
    · have hs2 : 2 ≤ s := by omega
      have hne_bh : b h ≠ addMod (b h) 1 := by
        intro heq; have hc := congrArg (cdist (b h)) heq
        rw [cdist_self, cdist_addMod (b h) (by omega)] at hc; omega
      have hcd1 : ∀ h' : Fin s, h' ≠ h →
          cdist (addMod (b h) 1) (b h') = cdist (b h) (b h') - 1 := by
        intro h' hh'
        have hpos : 1 ≤ cdist (b h) (b h') := cdist_pos (fun heq => hh' (b.injective heq).symm)
        exact cdist_le_of_addMod_le (b h) (b h') 1 hpos
      have hmin_eq : ∀ h' : Fin s, cdist (addMod (b h) 1) (b (addMod h 1)) ≤
          cdist (addMod (b h) 1) (b h') := by
        intro h'
        by_cases hh' : h' = h
        · rw [hh']
          have hba : cdist (addMod (b h) 1) (b h) = n - 1 := by
            have hs := cdist_add_symm hne_bh
            rw [cdist_addMod (b h) (by omega)] at hs; omega
          have := cdist_lt (addMod (b h) 1) (b (addMod h 1))
          omega
        · by_cases ha : h' = addMod h 1
          · rw [ha]
          · have hne1 : addMod h 1 ≠ h := by
              intro heq; have := congrArg (cdist h) heq
              rw [cdist_addMod h (by omega), cdist_self] at this; omega
            rw [hcd1 (addMod h 1) hne1, hcd1 h' hh']
            have hlt_s : cdist h (addMod h 1) < cdist h h' := by
              rw [cdist_addMod h (by omega)]
              have hpos := cdist_pos (Ne.symm hh')
              have hne_cd : cdist h h' ≠ 1 := by
                intro heq
                exact ha (by rw [← addMod_cdist h h', heq])
              omega
            have := hb_cdist_mono h (addMod h 1) h' hlt_s
            omega
      have hle1 := hblock_min (addMod (b h) 1) (addMod h 1)
      have hle2 := hmin_eq (block (addMod (b h) 1))
      have hcd_eq : cdist (addMod (b h) 1) (b (block (addMod (b h) 1))) =
          cdist (addMod (b h) 1) (b (addMod h 1)) := le_antisymm hle1 hle2
      have hbeq : b (block (addMod (b h) 1)) = b (addMod h 1) := by
        rw [← addMod_cdist (addMod (b h) 1) (b (block (addMod (b h) 1))),
          ← addMod_cdist (addMod (b h) 1) (b (addMod h 1)), hcd_eq]
      exact b.injective hbeq
  have hstep_mono : ∀ h : Fin s, stepLen h ≤ stepLen (addMod h 1) := by
    intro h
    by_cases hs1 : s = 1
    · have : addMod h 1 = h := Fin.ext (by have := (addMod h 1).isLt; have := h.isLt; omega)
      rw [this]
    · have hs2 : 2 ≤ s := by omega
      have hnot_eq : outDeg G (b h) ≠ outDeg G (addMod (b h) 1) + 1 :=
        (Finset.mem_filter.mp (hb_mem h)).2
      have hstep := hout_step (b h)
      have hout_le : outDeg G (b h) ≤ outDeg G (addMod (b h) 1) := by omega
      have hlo_eq : lastOut (addMod (b h) 1) = lastOut (b (addMod h 1)) := by
        rw [hlastOut_block (addMod (b h) 1), hblock_succ_b h]
      -- So cdist (b h) (b (jump h)) < cdist (b h) (b (jump (addMod h 1)))!
      have hlt_lo : cdist (b h) (b (jump h)) < cdist (b h) (b (jump (addMod h 1))) := by
        rw [hb_jump h, hb_jump (addMod h 1), ← hlo_eq]
        have h1 : cdist (b h) (lastOut (b h)) = outDeg G (b h) := by
          have := outDeg_add_inDeg_lt hci h3 (b h)
          exact cdist_addMod (b h) (by omega)
        have h2 : cdist (b h) (lastOut (addMod (b h) 1)) = 1 + outDeg G (addMod (b h) 1) := by
          dsimp only [lastOut]
          rw [addMod_add]
          have hlt_n : 1 + outDeg G (addMod (b h) 1) < n := by
            have := outDeg_add_inDeg_lt hci h3 (addMod (b h) 1)
            have := hin_pos (addMod (b h) 1)
            -- Could 1 + outDeg (b h + 1) = n? No, outDeg (b h + 1) + inDeg (b h + 1) < n and inDeg ≥ 1
            by_cases h2' : inDeg G (addMod (b h) 1) ≥ 2
            · omega
            · -- Wait: if inDeg (b h + 1) = 1, can outDeg (b h + 1) = n - 2? Yes, then 1 + (n - 2) = n - 1 < n!
              omega
          exact cdist_addMod (b h) hlt_n
        omega
      -- Convert cdist (b h) ... back to cdist h ...
      have hlt_s : cdist h (jump h) < cdist h (jump (addMod h 1)) := by
        by_contra hge
        push Not at hge
        rcases eq_or_lt_of_le hge with heq | hlt'
        · have heqj : jump h = jump (addMod h 1) := by
            rw [← addMod_cdist h (jump h), ← addMod_cdist h (jump (addMod h 1)), heq]
          rw [heqj] at hlt_lo; omega
        · have := hb_cdist_mono h (jump (addMod h 1)) (jump h) hlt'
          omega
      have h1 : cdist h (addMod h 1) = 1 := cdist_addMod h (by omega)
      have h2 : cdist h (addMod h 1) ≤ cdist h (jump (addMod h 1)) := by
        have := hstep_pos h; omega
      have ha := cdist_add_eq h (addMod h 1) (jump (addMod h 1)) h2
      dsimp only [stepLen]; omega
  -- Around the cycle, stepLen is constant = t!
  set t := stepLen ⟨0, hs_pos⟩
  have hstep_const : ∀ h : Fin s, stepLen h = t := by
    have hstep_add : ∀ k : ℕ, ∀ h : Fin s, stepLen h ≤ stepLen (addMod h k) := by
      intro k
      induction k with
      | zero => intro h; rw [addMod_zero]
      | succ k ih =>
        intro h
        rw [show k + 1 = k + 1 from rfl, ← addMod_add]
        exact le_trans (ih h) (hstep_mono (addMod h k))
    intro h
    have h1 : t ≤ stepLen h := by
      have := hstep_add h.val ⟨0, hs_pos⟩
      have heq : addMod (⟨0, hs_pos⟩ : Fin s) h.val = h := by
        ext; simp [addMod, Nat.mod_eq_of_lt h.isLt]
      rwa [heq] at this
    have h2 : stepLen h ≤ t := by
      have := hstep_add (cdist h ⟨0, hs_pos⟩) h
      rwa [addMod_cdist] at this
    exact le_antisymm h2 h1
  have ht_pos : 1 ≤ t := hstep_pos ⟨0, hs_pos⟩
  have hjump_eq : ∀ h : Fin s, jump h = addMod h t := by
    intro h
    have := hstep_const h
    dsimp only [stepLen] at this
    rw [← this, addMod_cdist]
  -- Helper: inter-block adjacency characterization!
  have hadj_block : ∀ h1 h2 : Fin s, h1 ≠ h2 →
      (1 ≤ cdist h1 h2 ∧ cdist h1 h2 ≤ t) →
      ∀ u v : Fin n, block u = h1 → block v = h2 → G.Adj u v := by
    intro h1 h2 hne ⟨hlo, hhi⟩ u v hu hv
    have hlo_u : lastOut u = b (addMod h1 t) := by
      rw [hlastOut_block u, hu, ← hb_jump h1, hjump_eq h1]
    have hcd_uv_le : cdist u v ≤ cdist u (lastOut u) := by
      -- First: cdist u (b h1) ≤ cdist u v? Yes, by hblock_min!
      have hmin_u : cdist u (b h1) ≤ cdist u (b h2) := by rw [← hu]; exact hblock_min u h2
      have hcd_b1_b2 : cdist (b h1) (b h2) ≤ cdist (b h1) (b (addMod h1 t)) := by
        rcases eq_or_lt_of_le hhi with heq | hlt
        · have : h2 = addMod h1 t := by rw [← addMod_cdist h1 h2, heq]
          rw [this]
        · have ht_lt_s : t < s := by
            have := cdist_lt h1 (jump h1); rw [← hstep_const h1]; exact this
          have : cdist h1 h2 < cdist h1 (addMod h1 t) := by rw [cdist_addMod h1 ht_lt_s]; exact hlt
          exact le_of_lt (hb_cdist_mono h1 h2 (addMod h1 t) this)
      -- Since block v = h2, v is between b (h2 - 1) and b h2, so cdist (b h1) v ≤ cdist (b h1) (b h2)
      have hcd_b1_v : cdist (b h1) v ≤ cdist (b h1) (b h2) := by
        by_contra hgt
        push Not at hgt
        have hlt_v : cdist v (b h1) < cdist v (b h2) := by
          have hne_v1 : v ≠ b h1 := fun heq => hne (by rw [← hv, heq, hblock_b])
          have hne_v2 : v ≠ b h2 := fun heq => by rw [heq] at hgt; omega
          have hne_12 : b h1 ≠ b h2 := fun heq => hne (b.injective heq)
          have hsym1 := cdist_add_symm hne_v1
          have hsym2 := cdist_add_symm hne_v2
          have h3' := cdist_add_eq (b h1) (b h2) v (le_of_lt hgt)
          have h4 := cdist_add_symm (fun heq => hne_v2 heq.symm)
          have h5 := cdist_pos hne_12
          omega
        have := hblock_min v h1
        rw [hv] at this; omega
      have hcd_u_last : cdist u (lastOut u) = cdist u (b h1) + cdist (b h1) (b (addMod h1 t)) := by
        rw [hlo_u]
        have hmin_last : cdist u (b h1) ≤ cdist u (b (addMod h1 t)) := by
          have := hblock_min u (addMod h1 t); rwa [hu] at this
        exact (cdist_add_eq u (b h1) (b (addMod h1 t)) hmin_last).symm
      have htri : cdist u (b h1) + cdist (b h1) v < n := by
        have := cdist_lt u (lastOut u)
        omega
      have hcd_uv := cdist_triangle_of_lt u (b h1) v htri
      omega
    have huv_ne : u ≠ v := fun heq => hne (by rw [← hu, ← hv, heq])
    have hout_lt : outDeg G u < n := by have := outDeg_add_inDeg_lt hci h3 u; omega
    have hcd_lo : cdist u (lastOut u) = outDeg G u := cdist_addMod u hout_lt
    rw [adj_iff_cdist_le_outDeg hci h3]
    exact ⟨cdist_pos huv_ne, by omega⟩
  -- Prove 3 * t + 1 ≤ s (since G is 3-free!)
  have hs_ge : 3 * t + 1 ≤ s := by
    by_contra hlt
    push Not at hlt
    have ht_lt_s : t < s := by
      have := cdist_lt (⟨0, hs_pos⟩ : Fin s) (jump ⟨0, hs_pos⟩)
      rw [← hstep_const ⟨0, hs_pos⟩]; exact this
    let h0 : Fin s := ⟨0, hs_pos⟩
    let h1 : Fin s := addMod h0 t
    let h2 : Fin s := addMod h1 t
    have h01 : cdist h0 h1 = t := cdist_addMod h0 ht_lt_s
    have h12 : cdist h1 h2 = t := cdist_addMod h1 ht_lt_s
    by_cases h2t : 2 * t < s
    · have h02 : cdist h0 h2 = 2 * t := by
        dsimp only [h2, h1]; rw [addMod_add, show t + t = 2 * t by omega, cdist_addMod h0 h2t]
      have hne01 : h0 ≠ h1 := fun heq => by rw [heq, cdist_self] at h01; omega
      have hne12 : h1 ≠ h2 := fun heq => by rw [heq, cdist_self] at h12; omega
      have hne20 : h2 ≠ h0 := fun heq => by rw [heq, cdist_self] at h02; omega
      have h20 : cdist h2 h0 = s - 2 * t := by
        have := cdist_add_symm (Ne.symm hne20); omega
      have ha01 := hadj_block h0 h1 hne01 ⟨by omega, by omega⟩ (b h0) (b h1) (hblock_b _) (hblock_b _)
      have ha12 := hadj_block h1 h2 hne12 ⟨by omega, by omega⟩ (b h1) (b h2) (hblock_b _) (hblock_b _)
      have ha20 := hadj_block h2 h0 hne20 ⟨by omega, by omega⟩ (b h2) (b h0) (hblock_b _) (hblock_b _)
      exact no_3cyc h3 ha01 ha12 ha20
    · -- 2 * t ≥ s, so cdist h1 h0 = s - t ≤ t -> 2-cycle!
      have hne01 : h0 ≠ h1 := fun heq => by rw [heq, cdist_self] at h01; omega
      have h10 : cdist h1 h0 = s - t := by
        have := cdist_add_symm hne01; omega
      have ha01 := hadj_block h0 h1 hne01 ⟨by omega, by omega⟩ (b h0) (b h1) (hblock_b _) (hblock_b _)
      have ha10 := hadj_block h1 h0 hne01.symm ⟨by omega, by omega⟩ (b h1) (b h0) (hblock_b _) (hblock_b _)
      exact no_2cyc h3 ha01 ha10
  -- Prove s ≤ 3 * t + 1 (since G is maximal!)
  have hs_le : s ≤ 3 * t + 1 := by
    by_contra hgt
    push Not at hgt
    let h0 : Fin s := ⟨0, hs_pos⟩
    let u := b h0
    let v := addMod (lastOut u) 1
    have hout_lt : outDeg G u + 1 < n := by
      have := outDeg_add_inDeg_lt hci h3 u; have := hin_pos u; omega
    have huv_cd : cdist u v = outDeg G u + 1 := by
      dsimp only [v, lastOut]; rw [addMod_add, cdist_addMod u hout_lt]
    have hv_block : block v = addMod h0 (t + 1) := by
      have h1 : lastOut u = b (addMod h0 t) := by
        rw [← hb_jump h0, hjump_eq h0]
      dsimp only [v]
      rw [h1, hblock_succ_b (addMod h0 t), addMod_add]
    have huv_ne : u ≠ v := fun heq => by rw [heq, cdist_self] at huv_cd; omega
    have hnuv : ¬ G.Adj u v := fun h => by
      have := (adj_iff_cdist_le_outDeg hci h3 u v).mp h; omega
    have hnvu : ¬ G.Adj v u := by
      intro hvu
      have hlast_v : lastOut v = b (addMod h0 (2 * t + 1)) := by
        rw [hlastOut_block v, hv_block, ← hb_jump _, hjump_eq _, addMod_add]
        congr 2; omega
      -- Wait: if G.Adj v u, then u is between v and lastOut v, so cdist (block v) h0 ≤ t!
      -- Easier: v is in block (t+1), and lastOut v = b (2*t+1), so cdist v u ≤ cdist v (b (2*t+1))!
      -- Wait: cdist (b (t+1)) (b (2*t+1)) < cdist (b (t+1)) (b 0) since t < s - (t+1)!
      have hcd_vu_le : cdist v u ≤ cdist v (lastOut v) := by
        have hv_lt : outDeg G v < n := by have := outDeg_add_inDeg_lt hci h3 v; omega
        rw [cdist_addMod v hv_lt]
        exact ((adj_iff_cdist_le_outDeg hci h3 v u).mp hvu).2
      have hmin_v1 : cdist v (b (addMod h0 (t + 1))) ≤ cdist v (b (addMod h0 (2 * t + 1))) := by
        rw [← hv_block]; exact hblock_min v _
      have hmin_v2 : cdist v (b (addMod h0 (t + 1))) ≤ cdist v u := by
        dsimp only [u]; rw [← hv_block]; exact hblock_min v h0
      have h1 := cdist_add_eq v (b (addMod h0 (t + 1))) (b (addMod h0 (2 * t + 1))) hmin_v1
      have h2 := cdist_add_eq v (b (addMod h0 (t + 1))) u hmin_v2
      have hlt_b : cdist (b (addMod h0 (t + 1))) (b (addMod h0 (2 * t + 1))) <
          cdist (b (addMod h0 (t + 1))) (b h0) := by
        apply hb_cdist_mono
        have hcd1 : cdist (addMod h0 (t + 1)) (addMod h0 (2 * t + 1)) = t := by
          rw [show addMod h0 (2 * t + 1) = addMod (addMod h0 (t + 1)) t by
            rw [addMod_add]; congr 1; omega, cdist_addMod _ (by omega)]
        have hcd2 : cdist (addMod h0 (t + 1)) h0 = s - (t + 1) := by
          have hne' : addMod h0 (t + 1) ≠ h0 := by
            intro heq; have := congrArg (cdist h0) heq
            rw [cdist_addMod h0 (by omega), cdist_self] at this; omega
          have hs' := cdist_add_symm hne'
          rw [cdist_addMod h0 (by omega)] at hs'; omega
        omega
      rw [hlast_v] at hcd_vu_le
      dsimp only [u] at h2 hcd_vu_le
      omega
    apply hmax u v huv_ne hnuv hnvu
    refine ⟨addArc_circInt hci ?_, addArc_threeFree h3 huv_ne hnvu ?_⟩
    · intro w hw
      rw [sbtw_iff_cdist] at hw
      have huw : G.Adj u w := by
        rw [adj_iff_cdist_le_outDeg hci h3]; omega
      -- w is strictly between u = b h0 and v = addMod (b (addMod h0 t)) 1,
      -- so w is in one of blocks h0+1 .. h0+t!
      have hw_cd : cdist u w ≤ cdist u (b (addMod h0 t)) := by
        have h1 : lastOut u = b (addMod h0 t) := by rw [← hb_jump h0, hjump_eq h0]
        have h2 : cdist u (lastOut u) = outDeg G u := cdist_addMod u (by omega)
        rw [← h1, h2]; omega
      have hbw_ne : block w ≠ h0 := by
        intro heq
        -- If block w = h0, then cdist w u ≤ cdist w (b (addMod h0 t)), impossible since 0 < cdist u w ≤ cdist u (b (addMod h0 t))
        have hmin_w : cdist w u ≤ cdist w (b (addMod h0 t)) := by
          have := hblock_min w (addMod h0 t); rwa [heq] at this
        have hne_uw : u ≠ w := fun h => by rw [h, cdist_self] at hw; omega
        have hne_ub : u ≠ b (addMod h0 t) := fun h => by
          have := b.injective h
          have hc := congrArg (cdist h0) this
          rw [cdist_self, cdist_addMod h0 (by omega)] at hc; omega
        have hs1 := cdist_add_symm hne_uw
        have ha := cdist_add_eq u w (b (addMod h0 t)) hw_cd
        have hlt_ub := cdist_lt u (b (addMod h0 t))
        omega
      have hbw_le : cdist h0 (block w) ≤ t := by
        by_contra hgt_w
        push Not at hgt_w
        have hlt_b : cdist u (b (addMod h0 t)) < cdist u (b (block w)) := by
          dsimp only [u]
          apply hb_cdist_mono
          rw [cdist_addMod h0 (by omega)]; exact hgt_w
        -- But cdist u w ≤ cdist u (b (addMod h0 t)) < cdist u (b (block w)), so cdist w (b (addMod h0 t)) < cdist w (b (block w))!
        have ha1 := cdist_add_eq u w (b (addMod h0 t)) hw_cd
        have ha2 := cdist_add_eq u w (b (block w)) (le_of_lt (lt_of_le_of_lt hw_cd hlt_b))
        have hmin_w := hblock_min w (addMod h0 t)
        omega
      have hbw_ne_v : block w ≠ block v := by
        rw [hv_block]
        intro heq
        rw [heq, cdist_addMod h0 (by omega)] at hbw_le; omega
      have hwv_cd_s : 1 ≤ cdist (block w) (block v) ∧ cdist (block w) (block v) ≤ t := by
        rw [hv_block]
        have ha := cdist_add_eq h0 (block w) (addMod h0 (t + 1)) (by
          rw [cdist_addMod h0 (by omega)]; omega)
        rw [cdist_addMod h0 (by omega)] at ha
        have hpos_w := cdist_pos (Ne.symm hbw_ne)
        omega
      exact ⟨huw, hadj_block (block w) (block v) hbw_ne_v hwv_cd_s w v rfl rfl⟩
    · -- No w with G.Adj v w ∧ G.Adj w u!
      intro w ⟨hvw, hwu⟩
      -- Since G.Adj v w: cdist v w ≤ cdist v (b (addMod h0 (2*t+1)))
      -- Let q = block w! Then cdist (t+1) q ≤ t, AND since G.Adj w u, cdist q 0 ≤ t!
      -- Wait: check cdist (block v) (block w) ≤ t:
      have hq_le1 : cdist (addMod h0 (t + 1)) (block w) ≤ t := by
        by_contra hgt1
        push Not at hgt1
        have hlast_v : lastOut v = b (addMod h0 (2 * t + 1)) := by
          rw [hlastOut_block v, hv_block, ← hb_jump _, hjump_eq _, addMod_add]
          congr 2; omega
        have hcd_vw_le : cdist v w ≤ cdist v (lastOut v) := by
          have hv_lt : outDeg G v < n := by have := outDeg_add_inDeg_lt hci h3 v; omega
          rw [cdist_addMod v hv_lt]
          exact ((adj_iff_cdist_le_outDeg hci h3 v w).mp hvw).2
        -- Wait: cdist v (b (2*t+1)) < cdist v (b (block w)) since block v = t+1!
        have hlt_b : cdist (b (addMod h0 (t + 1))) (b (addMod h0 (2 * t + 1))) <
            cdist (b (addMod h0 (t + 1))) (b (block w)) := by
          apply hb_cdist_mono
          rw [show addMod h0 (2 * t + 1) = addMod (addMod h0 (t + 1)) t by
            rw [addMod_add]; congr 1; omega, cdist_addMod _ (by omega)]
          exact hgt1
        have hmin1 : cdist v (b (addMod h0 (t + 1))) ≤ cdist v (b (addMod h0 (2 * t + 1))) := by
          rw [← hv_block]; exact hblock_min v _
        have hmin2 : cdist v (b (addMod h0 (t + 1))) ≤ cdist v (b (block w)) := by
          rw [← hv_block]; exact hblock_min v _
        have ha1 := cdist_add_eq v (b (addMod h0 (t + 1))) (b (addMod h0 (2 * t + 1))) hmin1
        have ha2 := cdist_add_eq v (b (addMod h0 (t + 1))) (b (block w)) hmin2
        rw [hlast_v] at hcd_vw_le
        have ha3 := cdist_add_eq v w (b (addMod h0 (2 * t + 1))) hcd_vw_le
        have ha4 := cdist_add_eq v w (b (block w)) (by omega)
        have hmin_w := hblock_min w (addMod h0 (2 * t + 1))
        omega
      -- And since G.Adj w u (where u = b h0): cdist (block w) h0 ≤ t!
      have hq_le2 : cdist (block w) h0 ≤ t := by
        by_contra hgt2
        push Not at hgt2
        have hlast_w : lastOut w = b (addMod (block w) t) := by
          rw [hlastOut_block w, ← hb_jump _, hjump_eq _]
        have hcd_wu_le : cdist w u ≤ cdist w (lastOut w) := by
          have hw_lt : outDeg G w < n := by have := outDeg_add_inDeg_lt hci h3 w; omega
          rw [cdist_addMod w hw_lt]
          exact ((adj_iff_cdist_le_outDeg hci h3 w u).mp hwu).2
        have hlt_b : cdist (b (block w)) (b (addMod (block w) t)) <
            cdist (b (block w)) (b h0) := by
          apply hb_cdist_mono
          rw [cdist_addMod _ (by omega)]; exact hgt2
        have hmin1 := hblock_min w (addMod (block w) t)
        have hmin2 := hblock_min w h0
        have ha1 := cdist_add_eq w (b (block w)) (b (addMod (block w) t)) hmin1
        have ha2 := cdist_add_eq w (b (block w)) u hmin2
        rw [hlast_w] at hcd_wu_le
        dsimp only [u] at hcd_wu_le ha2
        omega
      -- Combine: cdist h0 (t+1) + cdist (t+1) (block w) + cdist (block w) h0 = s (or 0)!
      have hcd_0_v : cdist h0 (addMod h0 (t + 1)) = t + 1 := cdist_addMod h0 (by omega)
      have htri : cdist h0 (addMod h0 (t + 1)) + cdist (addMod h0 (t + 1)) (block w) < s := by omega
      have hcd_0_w := cdist_triangle_of_lt h0 (addMod h0 (t + 1)) (block w) htri
      have hne_w0 : block w ≠ h0 := fun heq => by rw [heq, cdist_self] at hcd_0_w; omega
      have hsym := cdist_add_symm hne_w0
      omega
  -- Therefore s = 3 * t + 1!
  have hs_eq : s = 3 * t + 1 := le_antisymm hs_le hs_ge
  -- Reindex Fin s ≃ Fin (3 * t + 1) cleanly via finCongr hs_eq
  let e : Fin s ≃ Fin (3 * t + 1) := finCongr hs_eq
  let w : Fin (3 * t + 1) → ℕ := fun i => (Finset.univ.filter (fun u : Fin n => e (block u) = i)).card
  obtain ⟨k, hk⟩ := circlemma t ht_pos w
  let bk : Fin n := b (e.symm k)
  let F : Finset (Fin n × Fin n) :=
    Finset.univ.filter (fun p : Fin n × Fin n => G.Adj p.1 p.2 ∧ cdist p.1 bk < cdist p.1 p.2)
  have hcdist_e : ∀ h1 h2 : Fin s, cdist (e h1) (e h2) = cdist h1 h2 := by
    intro h1 h2; unfold cdist; simp [e, hs_eq]
  -- Every arc (u, v) ∈ F satisfies cutEdge t k (e (block u)) (e (block v))!
  have hF_cut : ∀ p ∈ F, cutEdge t k (e (block p.1)) (e (block p.2)) := by
    intro ⟨u, v⟩ hp
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rcases hp with ⟨huv, hcross⟩
    have hu_lt : outDeg G u < n := by have := outDeg_add_inDeg_lt hci h3 u; omega
    have huv_le : cdist u v ≤ cdist u (lastOut u) := by
      rw [cdist_addMod u hu_lt]; exact ((adj_iff_cdist_le_outDeg hci h3 u v).mp huv).2
    have hlo_u : lastOut u = b (addMod (block u) t) := by
      rw [hlastOut_block u, ← hb_jump _, hjump_eq _]
    -- Show block u ≠ block v (intra-block arcs cannot cross any boundary bk!)
    have hbu_ne_bv : block u ≠ block v := by
      intro heq
      -- Since cdist u (b (block u)) ≤ cdist u bk < cdist u v:
      have hmin_u := hblock_min u (e.symm k)
      have hcd_ub_lt : cdist u (b (block u)) < cdist u v := lt_of_le_of_lt hmin_u hcross
      -- Wait: if u -> v crosses b (block u) and block v = block u, then cdist v (b (block u)) < cdist v u!
      -- Wait: cdist u (b (block u)) < cdist u v -> cdist (b (block u)) v = cdist u v - cdist u (b (block u)) > 0!
      -- Wait: since cdist u (b (block u)) < cdist u v ≤ cdist u (lastOut u), and u -> v passes b (block u) AND v -> b (block u) has NO boundary between v and b (block u):
      -- If u ≠ b (block u): sbtw u (b (block u)) v -> G.Adj (b (block u)) v!
      -- If u = b (block u): G.Adj (b (block u)) v directly!
      have hbu_v : G.Adj (b (block u)) v := by
        by_cases hu_b : u = b (block u)
        · rwa [← hu_b]
        · have hsbtw : @sbtw _ (LT.toSBtw _) u (b (block u)) v :=
            (sbtw_iff_cdist u (b (block u)) v).mpr ⟨cdist_pos hu_b, hcd_ub_lt⟩
          exact (hci u (b (block u)) v hsbtw huv).2
      -- Now v is in block (block u), so either v = b (block u) (impossible, loop!) or
      -- cdist v (b (block u)) < cdist v (b (addMod (block u) 1)) -> wait, G.Adj v (b (block u))!
      -- Why does G.Adj v (b (block u)) hold when v ≠ b (block u) and block v = block u?
      -- Because lastOut v = lastOut (b (block u)), so cdist v (lastOut v) = cdist v (b (block u)) + cdist (b (block u)) (lastOut (b (block u))) ≥ cdist v (b (block u))!
      have hv_ne_b : v ≠ b (block u) := fun h => no_loop h3 _ (h ▸ hbu_v)
      have hv_bu : G.Adj v (b (block u)) := by
        have hv_lt : outDeg G v < n := by have := outDeg_add_inDeg_lt hci h3 v; omega
        rw [adj_iff_cdist_le_outDeg hci h3]
        refine ⟨cdist_pos hv_ne_b, ?_⟩
        have hlo_v : lastOut v = b (addMod (block u) t) := by
          rw [hlastOut_block v, heq, ← hb_jump _, hjump_eq _]
        have hmin_v : cdist v (b (block u)) ≤ cdist v (b (addMod (block u) t)) := by
          have := hblock_min v (addMod (block u) t); rwa [← heq] at this
        have hcd_lo_v : cdist v (lastOut v) = outDeg G v := cdist_addMod v hv_lt
        rw [← hcd_lo_v, hlo_v]; exact hmin_v
      exact no_2cyc h3 hbu_v hv_bu
    -- Now show 1 ≤ cdist (block u) (block v) ≤ t
    have hcd_uv_s : 1 ≤ cdist (block u) (block v) ∧ cdist (block u) (block v) ≤ t := by
      refine ⟨cdist_pos hbu_ne_bv, ?_⟩
      by_contra hgt
      push Not at hgt
      have hlt_b : cdist (b (block u)) (b (addMod (block u) t)) <
          cdist (b (block u)) (b (block v)) := by
        apply hb_cdist_mono; rw [cdist_addMod _ (by omega)]; exact hgt
      have hmin1 := hblock_min u (addMod (block u) t)
      have hmin2 := hblock_min u (block v)
      have ha1 := cdist_add_eq u (b (block u)) (b (addMod (block u) t)) hmin1
      have ha2 := cdist_add_eq u (b (block u)) (b (block v)) hmin2
      rw [hlo_u] at huv_le
      have ha3 := cdist_add_eq u v (b (addMod (block u) t)) huv_le
      have ha4 := cdist_add_eq u v (b (block v)) (by omega)
      have hmin_v := hblock_min v (addMod (block u) t)
      omega
    -- Finally show cdist (block u) (e.symm k) < cdist (block u) (block v)
    have hcd_uk_lt : cdist (block u) (e.symm k) < cdist (block u) (block v) := by
      by_contra hge
      push Not at hge
      have hle_b : cdist (b (block u)) (b (block v)) ≤ cdist (b (block u)) bk := by
        dsimp only [bk]
        rcases eq_or_lt_of_le hge with heq | hlt
        · have : block v = e.symm k := by
            rw [← addMod_cdist (block u) (block v), ← addMod_cdist (block u) (e.symm k), heq]
          rw [this]
        · exact le_of_lt (hb_cdist_mono (block u) (block v) (e.symm k) hlt)
      have hmin1 := hblock_min u (block v)
      have hmin2 := hblock_min u (e.symm k)
      have ha1 := cdist_add_eq u (b (block u)) (b (block v)) hmin1
      have ha2 := cdist_add_eq u (b (block u)) bk hmin2
      -- Also cdist u v ≤ cdist u (b (block v))!
      -- Wait: if cdist u (b (block v)) < cdist u v, then since cdist u bk < cdist u v and cdist u (b (block v)) ≤ cdist u bk,
      -- cdist v (b (block v)) = n - (cdist u v - cdist u (b (block v)))? Wait: check cdist u v ≤ cdist u (b (block v))!
      have huv_le_bv : cdist u v ≤ cdist u (b (block v)) := by
        by_contra hgt_v
        push Not at hgt_v
        -- Since block u ≠ block v and cdist u (b (block v)) < cdist u v,
        -- walking forward from v hits b (block u) BEFORE b (block v), contradicting hblock_min v!
        have hlt_vu : cdist v (b (block u)) < cdist v (b (block v)) := by
          have hne_vu : v ≠ b (block u) := fun heq => hbu_ne_bv (by rw [heq, hblock_b])
          have hne_vbv : v ≠ b (block v) := fun heq => by
            have := congrArg (cdist u) heq.symm; omega
          have ha_ubv := cdist_add_eq u (b (block u)) (b (block v)) hmin1
          have ha_uv := cdist_add_eq u (b (block v)) v (le_of_lt hgt_v)
          have ha_u_bu_v := cdist_add_eq u (b (block u)) v (le_of_lt (lt_of_le_of_lt hmin1 hgt_v))
          have hs1 := cdist_add_symm (Ne.symm hne_vu)
          have hs2 := cdist_add_symm (Ne.symm hne_vbv)
          have hpos_b : 0 < cdist (b (block u)) (b (block v)) :=
            cdist_pos (fun heq => hbu_ne_bv (b.injective heq))
          omega
        have := hblock_min v (block u)
        omega
      omega
    unfold cutEdge
    rw [show k = e (e.symm k) from (e.apply_symm_apply k).symm, hcdist_e, hcdist_e]
    exact ⟨hcd_uv_s.1, hcd_uv_s.2, hcd_uk_lt⟩
  -- Every pair (u, v) with nonEdge t (e (block u)) (e (block v)) is an ordered non-edge of G!
  have hNE_sub : ∀ u v : Fin n, nonEdge t (e (block u)) (e (block v)) →
      u ≠ v ∧ ¬ G.Adj u v ∧ ¬ G.Adj v u := by
    intro u v hne_t
    unfold nonEdge at hne_t
    rw [hcdist_e] at hne_t
    have hbu_ne_bv : block u ≠ block v := fun heq => by rw [heq, cdist_self] at hne_t; omega
    have huv_ne : u ≠ v := fun heq => hbu_ne_bv (congrArg block heq)
    have hnot_adj : ∀ x y : Fin n, t < cdist (block x) (block y) → ¬ G.Adj x y := by
      intro x y hgt hxy
      have hx_lt : outDeg G x < n := by have := outDeg_add_inDeg_lt hci h3 x; omega
      have hxy_le : cdist x y ≤ cdist x (lastOut x) := by
        rw [cdist_addMod x hx_lt]; exact ((adj_iff_cdist_le_outDeg hci h3 x y).mp hxy).2
      have hlo_x : lastOut x = b (addMod (block x) t) := by
        rw [hlastOut_block x, ← hb_jump _, hjump_eq _]
      have hlt_b : cdist (b (block x)) (b (addMod (block x) t)) <
          cdist (b (block x)) (b (block y)) := by
        apply hb_cdist_mono; rw [cdist_addMod _ (by omega)]; exact hgt
      have hmin1 := hblock_min x (addMod (block x) t)
      have hmin2 := hblock_min x (block y)
      have ha1 := cdist_add_eq x (b (block x)) (b (addMod (block x) t)) hmin1
      have ha2 := cdist_add_eq x (b (block x)) (b (block y)) hmin2
      rw [hlo_x] at hxy_le
      have ha3 := cdist_add_eq x y (b (addMod (block x) t)) hxy_le
      have ha4 := cdist_add_eq x y (b (block y)) (by omega)
      have hmin_y := hblock_min y (addMod (block x) t)
      omega
    have hsym := cdist_add_symm hbu_ne_bv
    exact ⟨huv_ne, hnot_adj u v hne_t.1, hnot_adj v u (by omega)⟩
  -- Compare cardinalities via double sum over blocks
  have hsum_blocks : ∀ (P : Fin (3 * t + 1) → Fin (3 * t + 1) → Prop) [∀ i j, Decidable (P i j)],
      (Finset.univ.filter (fun p : Fin n × Fin n => P (e (block p.1)) (e (block p.2)))).card =
      ∑ i : Fin (3 * t + 1), ∑ j : Fin (3 * t + 1), if P i j then w i * w j else 0 := by
    intro P _
    have h1 : (Finset.univ.filter (fun p : Fin n × Fin n => P (e (block p.1)) (e (block p.2)))).card =
        ∑ u : Fin n, ∑ v : Fin n, if P (e (block u)) (e (block v)) then (1 : ℕ) else 0 := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
    rw [h1]
    have h2 : ∀ i j : Fin (3 * t + 1), (if P i j then w i * w j else 0) =
        ∑ u : Fin n, ∑ v : Fin n,
          if e (block u) = i ∧ e (block v) = j ∧ P i j then (1 : ℕ) else 0 := by
      intro i j
      by_cases hij : P i j
      · rw [if_pos hij]
        dsimp only [w]
        rw [Finset.card_filter, Finset.card_filter, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro u _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro v _
        split_ifs <;> simp_all
      · rw [if_neg hij]
        symm
        apply Finset.sum_eq_zero; intro u _
        apply Finset.sum_eq_zero; intro v _
        rw [if_neg (fun h => hij h.2.2)]
    simp_rw [h2]
    let g : Fin (3 * t + 1) → Fin (3 * t + 1) → Fin n → Fin n → ℕ :=
      fun i j u v => if e (block u) = i ∧ e (block v) = j ∧ P i j then (1 : ℕ) else 0
    have hswap : (∑ u, ∑ v, ∑ i, ∑ j, g i j u v) = ∑ i, ∑ j, ∑ u, ∑ v, g i j u v := by
      calc
        ∑ u, ∑ v, ∑ i, ∑ j, g i j u v
            = ∑ u, ∑ i, ∑ v, ∑ j, g i j u v := by
              apply Finset.sum_congr rfl; intro u _; exact Finset.sum_comm
        _ = ∑ i, ∑ u, ∑ v, ∑ j, g i j u v := Finset.sum_comm
        _ = ∑ i, ∑ u, ∑ j, ∑ v, g i j u v := by
              apply Finset.sum_congr rfl; intro i _
              apply Finset.sum_congr rfl; intro u _; exact Finset.sum_comm
        _ = ∑ i, ∑ j, ∑ u, ∑ v, g i j u v := by
              apply Finset.sum_congr rfl; intro i _; exact Finset.sum_comm
    rw [← hswap]
    apply Finset.sum_congr rfl; intro u _
    apply Finset.sum_congr rfl; intro v _
    dsimp only [g]
    rw [Finset.sum_eq_single (e (block u))]
    · rw [Finset.sum_eq_single (e (block v))]
      · simp
      · intro j _ hj; rw [if_neg (fun h => hj h.2.1.symm)]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro i _ hi
      apply Finset.sum_eq_zero; intro j _; rw [if_neg (fun h => hi h.1.symm)]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hF_card_le : F.card ≤ cutSum t w k := by
    unfold cutSum
    rw [← hsum_blocks (cutEdge t k)]
    apply Finset.card_le_card
    intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF_cut p hp⟩
  have hNE_le : nonEdgeSum t w ≤ orderedNonEdges G := by
    unfold nonEdgeSum orderedNonEdges
    rw [← hsum_blocks (nonEdge t)]
    apply Finset.card_le_card
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact hNE_sub p.1 p.2 hp
  refine ⟨F, fun p hp => (Finset.mem_filter.mp hp).2.1, acyclic_of_cut G (no_loop h3) bk, ?_⟩
  omega

/-! ### Part 3: Induction on `orderedNonEdges G` -/

theorem circInt_bound {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (hci : IsCircInt G) (h3 : IsThreeFree G) :
    ∃ F : Finset (Fin n × Fin n), (∀ p ∈ F, G.Adj p.1 p.2) ∧
      (∀ (m : ℕ) (c : Fin m → Fin n), ¬ IsDirectedCycle (deleteArcs G F) c) ∧
      4 * F.card ≤ orderedNonEdges G := by
  suffices ∀ g : ℕ, ∀ (G : Digraph (Fin n)) [DecidableRel G.Adj],
      orderedNonEdges G = g → IsCircInt G → IsThreeFree G →
      ∃ F : Finset (Fin n × Fin n), (∀ p ∈ F, G.Adj p.1 p.2) ∧
        (∀ (m : ℕ) (c : Fin m → Fin n), ¬ IsDirectedCycle (deleteArcs G F) c) ∧
        4 * F.card ≤ orderedNonEdges G by
    exact this (orderedNonEdges G) G rfl hci h3
  intro g
  induction g using Nat.strong_induction_on with
  | h g ih =>
    intro G _ hg hci h3
    by_cases hmax : IsMaximal G
    · exact maximal_circInt_bound G hci h3 hmax
    · unfold IsMaximal at hmax
      push Not at hmax
      rcases hmax with ⟨u, v, hne, hnuv, hnvu, hci', h3'⟩
      have hlt : orderedNonEdges (addArc G u v) < g := by
        rw [← hg]; exact orderedNonEdges_addArc_lt G hne hnuv hnvu
      obtain ⟨F', -, hacyc', hcard'⟩ := ih (orderedNonEdges (addArc G u v)) hlt (addArc G u v) rfl hci' h3'
      let F := F'.filter (fun p => G.Adj p.1 p.2)
      refine ⟨F, fun p hp => (Finset.mem_filter.mp hp).2, ?_, ?_⟩
      · intro m c ⟨hm1, hinj, hadj⟩
        refine hacyc' m c ⟨hm1, hinj, fun i => ?_⟩
        have h := hadj i
        refine ⟨Or.inl h.1, fun hmem => h.2 (Finset.mem_filter.mpr ⟨hmem, h.1⟩)⟩
      · have hsub : F.card ≤ F'.card := Finset.card_filter_le _ _
        omega

end CSSCircInt

theorem OMA.solution : OMA.R_opg_non_edges_vs_feedback_edge_sets_in_digraphs_R2_H2_R1.H2 := by
  intro V _ _ G _ hno3 _ _ _ _ _ _ order hord
  let n := Fintype.card V
  let G' : Digraph (Fin n) := { Adj a b := G.Adj (order.symm a) (order.symm b) }
  have : DecidableRel G'.Adj := fun a b => inferInstanceAs (Decidable (G.Adj (order.symm a) (order.symm b)))
  have hci : CSSCircInt.IsCircInt G' := by
    intro a b c habc hac
    have h := hord (order.symm a) (order.symm b) (order.symm c)
      (by simpa only [Equiv.apply_symm_apply] using habc) hac
    exact h
  have h3 : CSSCircInt.IsThreeFree G' := by
    intro m c hm ⟨hm1, hinj, hadj⟩
    refine hno3 m (fun i => order.symm (c i)) hm ⟨hm1, order.symm.injective.comp hinj, hadj⟩
  obtain ⟨F', hF'_adj, hF'_acyc, hF'_card⟩ := CSSCircInt.circInt_bound G' hci h3
  let F : Finset (V × V) := F'.image (fun p => (order.symm p.1, order.symm p.2))
  have hinj_pair : Function.Injective (fun p : Fin n × Fin n => (order.symm p.1, order.symm p.2)) := by
    intro p q hpq
    simp only [Prod.mk.injEq] at hpq
    exact Prod.ext (order.symm.injective hpq.1) (order.symm.injective hpq.2)
  have hF_card : F.card = F'.card := Finset.card_image_of_injective F' hinj_pair
  have hNE_eq : orderedNonEdges G' = orderedNonEdges G := by
    unfold orderedNonEdges
    let e : Fin n × Fin n ≃ V × V := Equiv.prodCongr order.symm order.symm
    have hsub : Finset.univ.filter (fun p : V × V => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1) =
        (Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2 ∧ ¬ G'.Adj p.1 p.2 ∧ ¬ G'.Adj p.2 p.1)).image e := by
      ext ⟨u, v⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, e, Equiv.prodCongr_apply]
      constructor
      · intro h
        refine ⟨(order u, order v), ?_, by simp⟩
        refine ⟨fun heq => h.1 (order.injective heq), ?_, ?_⟩
        · simpa [G'] using h.2.1
        · simpa [G'] using h.2.2
      · rintro ⟨⟨a, b⟩, ⟨hab, h1, h2⟩, heq⟩
        simp only [Prod.map_apply, Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        exact ⟨fun h => hab (order.symm.injective h), h1, h2⟩
    rw [hsub, Finset.card_image_of_injective _ e.injective]
  refine ⟨F, ?_, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
    exact hF'_adj q hq
  · intro m c ⟨hm1, hinj, hadj⟩
    refine hF'_acyc m (fun i => order (c i)) ⟨hm1, order.injective.comp hinj, fun i => ?_⟩
    have h := hadj i
    refine ⟨by simpa [G'] using h.1, fun hmem => h.2 ?_⟩
    exact Finset.mem_image.mpr ⟨(order (c i), order (c (finRotate m i))), hmem, by simp⟩
  · rw [hF_card, ← hNE_eq]; exact hF'_card
