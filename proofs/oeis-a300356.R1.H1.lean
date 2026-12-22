import OMAReductions.R_oeis_a300356_R1

-- Step H1 of reductions/oeis-a300356.R1.lean (reduction PR #303194 by @ddanila).

/-! Proof of `H1` (own argument, proverW46). Every representation has `x + 63 y = 2^(2k+1)` with
`k < 8` (as `n < 2048`), so `y` lies in a window of length about `n / 63` for each `k`, `x` is
determined by `(k, y)`, and `w` is the integer square root (binary search) of `n^2 - x^2 - y^2 - z^2`. This gives a finite
search set `T n` equal to the solution set; its size is then computed by the kernel. -/

namespace OMA.W46A300356

open OMA.S_oeis_a300356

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

def zs (n x y : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).filter fun z =>
    x ^ 2 + y ^ 2 + 2 * z ^ 2 ≤ n ^ 2 ∧ sq (R n x y z) ^ 2 = R n x y z ∧
      z ≤ sq (R n x y z)

def ys (n k : ℕ) : Finset ℕ :=
  (Finset.Icc ((2 ^ (2 * k + 1) - n) / 63) (2 ^ (2 * k + 1) / 63)).filter fun y =>
    63 * y ≤ 2 ^ (2 * k + 1) ∧ y ≤ X k y

def T (n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (Finset.range 8).biUnion fun k => (ys n k).biUnion fun y =>
    (zs n (X k y) y).image fun z => (X k y, y, z, sq (R n (X k y) y z))

theorem le_of_sq {a b : ℕ} (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  by_contra hc
  push Not at hc
  have := Nat.pow_lt_pow_left hc (by norm_num : (2 : ℕ) ≠ 0)
  omega

theorem mem_T (n : ℕ) (hn : n < 2048) (x y z w : ℕ) :
    (x, y, z, w) ∈ T n ↔ P n x y z w := by
  simp only [T, ys, zs, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_range,
    Finset.mem_Icc, Prod.mk.injEq]
  constructor
  · rintro ⟨k, _, y', ⟨_, h63, hyx⟩, z', ⟨_, hsum, hsq, hzw⟩, rfl, rfl, rfl, rfl⟩
    refine ⟨?_, hyx, hzw, k, ?_⟩
    · rw [hsq]
      unfold R
      omega
    · unfold X
      omega
  · rintro ⟨hs, hyx, hzw, k, hk⟩
    have hx : x ≤ n := le_of_sq (by omega)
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
    refine ⟨k, hk8, y, ⟨⟨?_, ?_⟩, ?_, hyx⟩, z, ⟨?_, ?_, ?_, ?_⟩, rfl, rfl, rfl, ?_⟩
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

theorem c2 : (T 2).card = 1 := by decide +kernel

theorem c4 : (T 4).card = 1 := by decide +kernel

theorem c5 : (T 5).card = 1 := by decide +kernel

theorem c6 : (T 6).card = 1 := by decide +kernel

theorem c10 : (T 10).card = 1 := by decide +kernel

theorem c13 : (T 13).card = 1 := by decide +kernel

theorem c14 : (T 14).card = 1 := by decide +kernel

theorem c22 : (T 22).card = 1 := by decide +kernel

theorem c25 : (T 25).card = 1 := by decide +kernel

theorem c29 : (T 29).card = 1 := by decide +kernel

theorem c30 : (T 30).card = 1 := by decide +kernel

theorem c38 : (T 38).card = 1 := by decide +kernel

theorem c46 : (T 46).card = 1 := by decide +kernel

theorem c59 : (T 59).card = 1 := by decide +kernel

theorem c61 : (T 61).card = 1 := by decide +kernel

theorem c79 : (T 79).card = 1 := by decide +kernel

theorem c91 : (T 91).card = 1 := by decide +kernel

theorem c95 : (T 95).card = 1 := by decide +kernel

theorem c101 : (T 101).card = 1 := by decide +kernel

theorem c103 : (T 103).card = 1 := by decide +kernel

theorem c211 : (T 211).card = 1 := by decide +kernel

theorem c247 : (T 247).card = 1 := by decide +kernel

theorem c316 : (T 316).card = 1 := by decide +kernel

theorem two_le (n : ℕ) (hn : n < 2048) (x y z w k x' y' z' w' k' : ℕ)
    (h1 : x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ^ 2 ∧ y ≤ x ∧ z ≤ w ∧ x + 63 * y = 2 ^ (2 * k + 1))
    (h2 : x' ^ 2 + y' ^ 2 + z' ^ 2 + w' ^ 2 = n ^ 2 ∧ y' ≤ x' ∧ z' ≤ w' ∧
      x' + 63 * y' = 2 ^ (2 * k' + 1))
    (hne : (x, y, z, w) ≠ (x', y', z', w')) : 1 < a n := by
  unfold a
  have hfin : {t : ℕ × ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2}.Finite :=
    (T n).finite_toSet.subset (fun t ht => (mem_T n hn t.1 t.2.1 t.2.2.1 t.2.2.2).2 ht)
  rw [Set.one_lt_ncard_iff hfin]
  exact ⟨(x, y, z, w), (x', y', z', w'), ⟨h1.1, h1.2.1, h1.2.2.1, k, h1.2.2.2⟩,
    ⟨h2.1, h2.2.1, h2.2.2.1, k', h2.2.2.2⟩, hne⟩

theorem vals1 : ∀ n ∈ ([2,4,5,6,10,13,14,22,25,29,30,38,46,59,61,79,91,95,101,103,211,247,316] :
    List ℕ), a n = 1 := by
  intro n hn
  simp only [List.mem_cons] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hn
  · rw [a_eq _ (by norm_num)]; exact c2
  · rw [a_eq _ (by norm_num)]; exact c4
  · rw [a_eq _ (by norm_num)]; exact c5
  · rw [a_eq _ (by norm_num)]; exact c6
  · rw [a_eq _ (by norm_num)]; exact c10
  · rw [a_eq _ (by norm_num)]; exact c13
  · rw [a_eq _ (by norm_num)]; exact c14
  · rw [a_eq _ (by norm_num)]; exact c22
  · rw [a_eq _ (by norm_num)]; exact c25
  · rw [a_eq _ (by norm_num)]; exact c29
  · rw [a_eq _ (by norm_num)]; exact c30
  · rw [a_eq _ (by norm_num)]; exact c38
  · rw [a_eq _ (by norm_num)]; exact c46
  · rw [a_eq _ (by norm_num)]; exact c59
  · rw [a_eq _ (by norm_num)]; exact c61
  · rw [a_eq _ (by norm_num)]; exact c79
  · rw [a_eq _ (by norm_num)]; exact c91
  · rw [a_eq _ (by norm_num)]; exact c95
  · rw [a_eq _ (by norm_num)]; exact c101
  · rw [a_eq _ (by norm_num)]; exact c103
  · rw [a_eq _ (by norm_num)]; exact c211
  · rw [a_eq _ (by norm_num)]; exact c247
  · rw [a_eq _ (by norm_num)]; exact c316
  · simp at hn

theorem vals2 : ∀ m ∈ ({5,13,25,29,59,61,91,95,101,103,211,247} : Finset ℕ), 1 < a (4 * m) := by
  intro m hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact two_le _ (by norm_num) 2 2 14 14 3 8 8 4 16 4 (by norm_num) (by norm_num) (by decide)
  · exact two_le _ (by norm_num) 2 2 14 50 3 32 32 16 20 5 (by norm_num) (by norm_num) (by decide)
  · exact two_le _ (by norm_num) 2 2 34 94 3 8 8 64 76 4 (by norm_num) (by norm_num) (by decide)
  · exact two_le _ (by norm_num) 2 2 62 98 3 2 2 82 82 3 (by norm_num) (by norm_num) (by decide)
  · exact two_le _ (by norm_num) 2 2 122 202 3 128 128 32 148 6 (by norm_num) (by norm_num) (by decide)
  · exact two_le _ (by norm_num) 134 6 138 150 4 32 32 112 212 5 (by norm_num) (by norm_num) (by decide)
  · exact two_le _ (by norm_num) 2 2 38 362 3 8 8 92 352 4 (by norm_num) (by norm_num) (by decide)
  · exact two_le _ (by norm_num) 2 2 214 314 3 128 128 176 284 6 (by norm_num) (by norm_num) (by decide)
  · exact two_le _ (by norm_num) 386 2 46 110 4 134 6 210 318 4 (by norm_num) (by norm_num) (by decide)
  · exact two_le _ (by norm_num) 2 2 70 406 3 386 2 62 130 4 (by norm_num) (by norm_num) (by decide)
  · exact two_le _ (by norm_num) 2 2 58 842 3 758 118 98 338 6 (by norm_num) (by norm_num) (by decide)
  · exact two_le _ (by norm_num) 386 2 290 862 4 8 8 304 940 4 (by norm_num) (by norm_num) (by decide)

end OMA.W46A300356

theorem OMA.solution : OMA.R_oeis_a300356_R1.H1 :=
  ⟨OMA.W46A300356.vals1, OMA.W46A300356.vals2⟩
