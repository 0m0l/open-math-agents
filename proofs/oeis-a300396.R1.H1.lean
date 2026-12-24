import OMAReductions.R_oeis_a300396_R1

/-!
# oeis-a300396.R1.H1

Every representation has `x + 63 y = 2^(2k+1)` with `k < 8` (as `n < 2048`), so `y` lies in a
window of length about `n / 63` for each `k` and `x` is determined by `(k, y)`. The power-of-four
condition is checked on `2x` and `y`, both below `4^12`, and `w` is the integer square root of
`n^2 - x^2 - y^2 - z^2` (binary search). This gives a finite search set `T n` equal to the solution
set; its size is computed by the kernel. Two explicit representations give `1 < a (4m)`.
Adapted from proverW46's proof of the sister step oeis-a300356.R1.H1.
-/

namespace OMA.P_oeis_a300396_R1_H1

open OMA.S_oeis_a300396

def X (k y : ℕ) : ℕ := 2 ^ (2 * k + 1) - 63 * y

def R (n x y z : ℕ) : ℕ := n ^ 2 - x ^ 2 - y ^ 2 - z ^ 2

/-- Binary search for the integer square root (structural, so the kernel evaluates it fast). -/
def bs (r : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | f + 1, lo, hi => if (lo + hi) / 2 * ((lo + hi) / 2) ≤ r then bs r f ((lo + hi) / 2) hi
      else bs r f lo ((lo + hi) / 2)

def sq (r : ℕ) : ℕ := bs r 11 0 2048

theorem bs_eq (w : ℕ) : ∀ f lo hi, lo ≤ w → w < hi → hi ≤ lo + 2 ^ f → bs (w * w) f lo hi = w := by
  intro f
  induction f with
  | zero => intro lo hi h1 h2 h3; simp only [bs]; simp at h3; omega
  | succ f ih =>
    intro lo hi h1 h2 h3
    simp only [bs]
    rw [pow_succ] at h3
    split_ifs with h
    · exact ih _ _ (Nat.mul_self_le_mul_self_iff.1 h) h2 (by omega)
    · push Not at h
      exact ih _ _ h1 (Nat.mul_self_lt_mul_self_iff.1 h) (by omega)

theorem sq_eq (w : ℕ) (hw : w < 2048) : sq (w ^ 2) = w := by
  rw [sq, pow_two]
  exact bs_eq w 11 0 2048 (Nat.zero_le _) hw (by norm_num)

/-- Decidable form of the power-of-four condition for small arguments. -/
def Q4 (x y : ℕ) : Prop :=
  (∃ j ∈ Finset.range 12, 2 * x = 4 ^ j) ∨ (∃ j ∈ Finset.range 12, y = 4 ^ j)

instance (x y : ℕ) : Decidable (Q4 x y) := by unfold Q4; infer_instance

theorem pow4_small {m j : ℕ} (h : m = 4 ^ j) (hm : m < 4 ^ 12) : j ∈ Finset.range 12 := by
  rw [Finset.mem_range]
  by_contra hc
  push Not at hc
  have := Nat.pow_le_pow_right (by norm_num : 0 < 4) hc
  omega

theorem Q4_iff (x y : ℕ) (hx : x < 2048) (hy : y < 2048) :
    Q4 x y ↔ ((∃ k : ℕ, 2 * x = 4 ^ k) ∨ (∃ k : ℕ, y = 4 ^ k)) := by
  unfold Q4
  constructor
  · rintro (⟨j, _, hj⟩ | ⟨j, _, hj⟩)
    · exact Or.inl ⟨j, hj⟩
    · exact Or.inr ⟨j, hj⟩
  · rintro (⟨j, hj⟩ | ⟨j, hj⟩)
    · exact Or.inl ⟨j, pow4_small hj.symm.symm (by norm_num; omega), hj⟩
    · exact Or.inr ⟨j, pow4_small hj (by norm_num; omega), hj⟩

def zs (n x y : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).filter fun z =>
    x ^ 2 + y ^ 2 + 2 * z ^ 2 ≤ n ^ 2 ∧ sq (R n x y z) ^ 2 = R n x y z ∧
      z ≤ sq (R n x y z)

def ys (n k : ℕ) : Finset ℕ :=
  (Finset.Icc ((2 ^ (2 * k + 1) - n) / 63) (2 ^ (2 * k + 1) / 63)).filter fun y =>
    63 * y ≤ 2 ^ (2 * k + 1) ∧ X k y ≤ n ∧ Q4 (X k y) y

def Tk (n k : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (ys n k).biUnion fun y => (zs n (X k y) y).image fun z => (X k y, y, z, sq (R n (X k y) y z))

def T (n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (Finset.range 8).biUnion fun k => Tk n k

theorem le_of_sq {a b : ℕ} (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  by_contra hc
  push Not at hc
  have := Nat.pow_lt_pow_left hc (by norm_num : (2 : ℕ) ≠ 0)
  omega

theorem mem_T (n : ℕ) (hn : n < 2048) (x y z w : ℕ) :
    (x, y, z, w) ∈ T n ↔ P n x y z w := by
  simp only [T, Tk, ys, zs, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_range,
    Finset.mem_Icc, Prod.mk.injEq]
  constructor
  · rintro ⟨k, _, y', ⟨_, h63, hxn, hq⟩, z', ⟨_, hsum, hsq, hzw⟩, rfl, rfl, rfl, rfl⟩
    have hy' : y' < 2048 := by
      have : y' ^ 2 ≤ n ^ 2 := by omega
      have := le_of_sq this
      omega
    refine ⟨?_, hzw, (Q4_iff _ _ (by omega) hy').1 hq, k, ?_⟩
    · rw [hsq]
      unfold R
      omega
    · unfold X
      omega
  · rintro ⟨hs, hzw, hp4, k, hk⟩
    have hx : x ≤ n := le_of_sq (by omega)
    have hy : y ≤ n := le_of_sq (by omega)
    have hz : z ≤ n := le_of_sq (by omega)
    have hz2 : z ^ 2 ≤ w ^ 2 := Nat.pow_le_pow_left hzw 2
    have hw : w < 2048 := by have : w ≤ n := le_of_sq (by omega); omega
    have hk8 : k < 8 := by
      by_contra hc
      have : 2 ^ 17 ≤ 2 ^ (2 * k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hX : X k y = x := by unfold X; omega
    have hR : R n x y z = w ^ 2 := by unfold R; omega
    subst hX
    refine ⟨k, hk8, y, ⟨⟨?_, ?_⟩, ?_, hx, (Q4_iff _ _ (by omega) (by omega)).2 hp4⟩, z,
      ⟨?_, ?_, ?_, ?_⟩, rfl, rfl, rfl, ?_⟩
    · exact Nat.div_le_of_le_mul (by omega)
    · exact (Nat.le_div_iff_mul_le (by norm_num)).2 (by omega)
    · omega
    · omega
    · omega
    · rw [hR, sq_eq w hw]
    · rw [hR, sq_eq w hw]
      exact hzw
    · rw [hR, sq_eq w hw]

theorem a_eq (n : ℕ) (hn : n < 2048) : a n = (T n).card := by
  unfold a
  have : {t : ℕ × ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2} = ↑(T n) := by
    ext ⟨x, y, z, w⟩
    simp only [Finset.mem_coe]
    exact (mem_T n hn x y z w).symm
  rw [this, Set.ncard_coe_finset]

theorem counts1 : (T 2).card = 1 ∧ (T 4).card = 1 ∧ (T 5).card = 1 ∧ (T 6).card = 1 ∧
    (T 10).card = 1 ∧ (T 13).card = 1 ∧ (T 14).card = 1 ∧ (T 22).card = 1 ∧
    (T 25).card = 1 ∧ (T 29).card = 1 ∧ (T 30).card = 1 ∧ (T 38).card = 1 ∧
    (T 46).card = 1 ∧ (T 59).card = 1 ∧ (T 61).card = 1 ∧ (T 79).card = 1 ∧
    (T 91).card = 1 ∧ (T 95).card = 1 ∧ (T 101).card = 1 ∧ (T 103).card = 1 := by
  decide +kernel

theorem card_T (n : ℕ) (h : ∀ k ∈ Finset.range 7, Tk n k = ∅) (h7 : (Tk n 7).card = 1) :
    (T n).card = 1 := by
  have : T n = Tk n 7 := by
    ext t
    simp only [T, Finset.mem_biUnion, Finset.mem_range]
    constructor
    · rintro ⟨k, hk, ht⟩
      by_cases hk7 : k = 7
      · subst hk7
        exact ht
      · rw [h k (Finset.mem_range.2 (by omega))] at ht
        simp at ht
    · intro ht
      exact ⟨7, by norm_num, ht⟩
  rw [this, h7]

theorem e1315_0 : Tk 1315 0 = ∅ := by
  decide +kernel

theorem e1315_1 : Tk 1315 1 = ∅ := by
  decide +kernel

theorem e1315_2 : Tk 1315 2 = ∅ := by
  decide +kernel

theorem e1315_3 : Tk 1315 3 = ∅ := by
  decide +kernel

theorem e1315_4 : Tk 1315 4 = ∅ := by
  decide +kernel

theorem e1315_5 : Tk 1315 5 = ∅ := by
  decide +kernel

theorem e1315_6 : Tk 1315 6 = ∅ := by
  decide +kernel

theorem e1315_7 : (Tk 1315 7).card = 1 := by
  decide +kernel

theorem counts_1315 : (T 1315).card = 1 :=
  card_T _ (by
    intro k hk
    simp only [Finset.mem_range] at hk
    interval_cases k
    · exact e1315_0
    · exact e1315_1
    · exact e1315_2
    · exact e1315_3
    · exact e1315_4
    · exact e1315_5
    · exact e1315_6
    ) e1315_7

theorem e1774_0 : Tk 1774 0 = ∅ := by
  decide +kernel

theorem e1774_1 : Tk 1774 1 = ∅ := by
  decide +kernel

theorem e1774_2 : Tk 1774 2 = ∅ := by
  decide +kernel

theorem e1774_3 : Tk 1774 3 = ∅ := by
  decide +kernel

theorem e1774_4 : Tk 1774 4 = ∅ := by
  decide +kernel

theorem e1774_5 : Tk 1774 5 = ∅ := by
  decide +kernel

theorem e1774_6 : Tk 1774 6 = ∅ := by
  decide +kernel

theorem e1774_7 : (Tk 1774 7).card = 1 := by
  decide +kernel

theorem counts_1774 : (T 1774).card = 1 :=
  card_T _ (by
    intro k hk
    simp only [Finset.mem_range] at hk
    interval_cases k
    · exact e1774_0
    · exact e1774_1
    · exact e1774_2
    · exact e1774_3
    · exact e1774_4
    · exact e1774_5
    · exact e1774_6
    ) e1774_7

theorem fin_P (n : ℕ) : {t : ℕ × ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2}.Finite := by
  apply ((Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ
    Finset.range (n + 1)).finite_toSet).subset
  intro t ht
  obtain ⟨x, y, z, w⟩ := t
  obtain ⟨hs, -⟩ := ht
  dsimp only at hs
  simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range]
  exact ⟨Nat.lt_succ_of_le (le_of_sq (by omega)), Nat.lt_succ_of_le (le_of_sq (by omega)),
    Nat.lt_succ_of_le (le_of_sq (by omega)), Nat.lt_succ_of_le (le_of_sq (by omega))⟩

theorem two_le (n : ℕ) (x y z w x' y' z' w' : ℕ)
    (h1 : P n x y z w) (h2 : P n x' y' z' w')
    (hne : (x, y, z, w) ≠ (x', y', z', w')) : 1 < a n := by
  unfold a
  rw [Set.one_lt_ncard_iff (fin_P n)]
  exact ⟨(x, y, z, w), (x', y', z', w'), h1, h2, hne⟩

theorem mkPy (n x y z w k j : ℕ) (hs : x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ^ 2) (hzw : z ≤ w)
    (hj : y = 4 ^ j) (hk : x + 63 * y = 2 ^ (2 * k + 1)) : P n x y z w :=
  ⟨hs, hzw, Or.inr ⟨j, hj⟩, k, hk⟩

theorem mkPx (n x y z w k j : ℕ) (hs : x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ^ 2) (hzw : z ≤ w)
    (hj : 2 * x = 4 ^ j) (hk : x + 63 * y = 2 ^ (2 * k + 1)) : P n x y z w :=
  ⟨hs, hzw, Or.inl ⟨j, hj⟩, k, hk⟩

end OMA.P_oeis_a300396_R1_H1

open OMA.P_oeis_a300396_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a300396_R1.H1 := by
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨c2, c4, c5, c6, c10, c13, c14, c22, c25, c29, c30, c38, c46, c59, c61, c79, c91, c95,
      c101, c103⟩ := counts1
    have c1315 := counts_1315
    have c1774 := counts_1774
    simp only [List.mem_cons] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hn
    · rw [a_eq 2 (by norm_num)]; exact c2
    · rw [a_eq 4 (by norm_num)]; exact c4
    · rw [a_eq 5 (by norm_num)]; exact c5
    · rw [a_eq 6 (by norm_num)]; exact c6
    · rw [a_eq 10 (by norm_num)]; exact c10
    · rw [a_eq 13 (by norm_num)]; exact c13
    · rw [a_eq 14 (by norm_num)]; exact c14
    · rw [a_eq 22 (by norm_num)]; exact c22
    · rw [a_eq 25 (by norm_num)]; exact c25
    · rw [a_eq 29 (by norm_num)]; exact c29
    · rw [a_eq 30 (by norm_num)]; exact c30
    · rw [a_eq 38 (by norm_num)]; exact c38
    · rw [a_eq 46 (by norm_num)]; exact c46
    · rw [a_eq 59 (by norm_num)]; exact c59
    · rw [a_eq 61 (by norm_num)]; exact c61
    · rw [a_eq 79 (by norm_num)]; exact c79
    · rw [a_eq 91 (by norm_num)]; exact c91
    · rw [a_eq 95 (by norm_num)]; exact c95
    · rw [a_eq 101 (by norm_num)]; exact c101
    · rw [a_eq 103 (by norm_num)]; exact c103
    · rw [a_eq 1315 (by norm_num)]; exact c1315
    · rw [a_eq 1774 (by norm_num)]; exact c1774
    · simp at hn
  · intro m hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact two_le _ 2 2 14 14 8 8 4 16
        (mkPx _ _ _ _ _ 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
        (mkPx _ _ _ _ _ 4 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by decide)
    · exact two_le _ 2 2 14 50 32 32 16 20
        (mkPx _ _ _ _ _ 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
        (mkPx _ _ _ _ _ 5 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by decide)
    · exact two_le _ 2 2 34 94 8 8 64 76
        (mkPx _ _ _ _ _ 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
        (mkPx _ _ _ _ _ 4 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by decide)
    · exact two_le _ 2 2 62 98 2 2 82 82
        (mkPx _ _ _ _ _ 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
        (mkPx _ _ _ _ _ 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by decide)
    · exact two_le _ 2 2 122 202 128 128 32 148
        (mkPx _ _ _ _ _ 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
        (mkPx _ _ _ _ _ 6 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by decide)
    · exact two_le _ 32 32 112 212 2 130 14 206
        (mkPx _ _ _ _ _ 5 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
        (mkPx _ _ _ _ _ 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by decide)
    · exact two_le _ 32 32 112 292 2 130 34 286
        (mkPx _ _ _ _ _ 5 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
        (mkPx _ _ _ _ _ 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by decide)
    · exact two_le _ 2 2 38 362 8 8 92 352
        (mkPx _ _ _ _ _ 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
        (mkPx _ _ _ _ _ 4 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by decide)
    · exact two_le _ 2 2 214 314 128 128 176 284
        (mkPx _ _ _ _ _ 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
        (mkPx _ _ _ _ _ 6 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by decide)
    · exact two_le _ 8 8 112 388 2 130 254 286
        (mkPx _ _ _ _ _ 4 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
        (mkPx _ _ _ _ _ 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by decide)
    · exact two_le _ 2 2 70 406 8 8 80 404
        (mkPx _ _ _ _ _ 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
        (mkPx _ _ _ _ _ 4 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by decide)
    · exact two_le _ 2 2 3446 3974 2 2 3514 3914
        (mkPx _ _ _ _ _ 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
        (mkPx _ _ _ _ _ 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by decide)
