import OMAReductions.R_oeis_a291150_R2

/-!
# oeis-a291150.R2.H1

For `n ≤ 435` we have `z ≤ 29` and `w ≤ 14`. A finite search set lists every tuple with
`x ≤ y ≤ z` and `x^2 + y^2 + z^2 + 4 w^2 = 2n + 1` (`w` by a binary-search square root); it has
85 elements over the 18 listed values. For each value the kernel checks that every candidate except
one has `2^x + 2^y + 2^z + 1` divisible by a listed small number (largest factor used: 3209), and
`norm_num` proves the remaining value prime (largest: 8404993). Hence `a n = 1`.
The search-set template (binary-search square root, membership lemma) is adapted from the sister
steps oeis-a300356.R1.H1 / oeis-a300396.R1.H1; reduction by @ddanila.
-/

namespace OMA.P_oeis_a291150_R2_H1

open OMA.S_oeis_a291150

/-- Binary search for the integer square root (structural, so the kernel evaluates it fast). -/
def bs (r : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | f + 1, lo, hi => if (lo + hi) / 2 * ((lo + hi) / 2) ≤ r then bs r f ((lo + hi) / 2) hi
      else bs r f lo ((lo + hi) / 2)

def sq (r : ℕ) : ℕ := bs r 4 0 16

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

theorem sq_eq (w : ℕ) (hw : w < 16) : sq (w ^ 2) = w := by
  rw [sq, pow_two]
  exact bs_eq w 4 0 16 (Nat.zero_le _) hw (by norm_num)

def R (n x y z : ℕ) : ℕ := 2 * n + 1 - x ^ 2 - y ^ 2 - z ^ 2

def cand (n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (Finset.range 30).biUnion fun z => (Finset.range (z + 1)).biUnion fun y =>
    ((Finset.range (y + 1)).filter fun x => x ^ 2 + y ^ 2 + z ^ 2 ≤ 2 * n + 1 ∧
      R n x y z % 4 = 0 ∧ sq (R n x y z / 4) ^ 2 = R n x y z / 4).image
        fun x => (x, y, z, sq (R n x y z / 4))

set_option maxRecDepth 8000 in
theorem mem_cand (n : ℕ) (hn : n ≤ 435) (x y z w : ℕ) :
    (x, y, z, w) ∈ cand n ↔ x ^ 2 + y ^ 2 + z ^ 2 + 4 * w ^ 2 = 2 * n + 1 ∧ x ≤ y ∧ y ≤ z := by
  constructor
  · intro h
    rw [cand, Finset.mem_biUnion] at h
    obtain ⟨c, hc, h⟩ := h
    rw [Finset.mem_biUnion] at h
    obtain ⟨b, hb, h⟩ := h
    rw [Finset.mem_image] at h
    obtain ⟨a', ha, he⟩ := h
    rw [Finset.mem_filter, Finset.mem_range] at ha
    rw [Finset.mem_range] at hb
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl, rfl⟩ := he
    obtain ⟨ha, hle, h4, hsq⟩ := ha
    refine ⟨?_, by omega, by omega⟩
    rw [hsq]
    unfold R at h4 ⊢
    omega
  · rintro ⟨hs, hxy, hyz⟩
    have hz : z < 30 := by
      by_contra hc
      push Not at hc
      have := Nat.pow_le_pow_left hc 2
      norm_num at this
      omega
    have hw : w < 16 := by
      by_contra hc
      push Not at hc
      have := Nat.pow_le_pow_left hc 2
      norm_num at this
      omega
    have hR : R n x y z = 4 * w ^ 2 := by unfold R; omega
    have hR4 : R n x y z / 4 = w ^ 2 := by rw [hR]; omega
    rw [cand, Finset.mem_biUnion]
    refine ⟨z, Finset.mem_range.2 hz, ?_⟩
    rw [Finset.mem_biUnion]
    refine ⟨y, Finset.mem_range.2 (by omega), ?_⟩
    rw [Finset.mem_image]
    refine ⟨x, ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, by omega, by rw [hR]; omega, by rw [hR4, sq_eq w hw]⟩
    · rw [hR4, sq_eq w hw]

def v (t : ℕ × ℕ × ℕ × ℕ) : ℕ := 2 ^ t.1 + 2 ^ t.2.1 + 2 ^ t.2.2.1 + 1

/-- Small factors used by the compositeness certificates. -/
def Fs : List ℕ := [2, 5, 7, 11, 13, 17, 19, 23, 47, 67, 71, 79, 103, 131, 227, 449, 797, 1181, 1201, 2081, 2531, 3209]

theorem mkP {n x y z w : ℕ} (h1 : x ^ 2 + y ^ 2 + z ^ 2 + 4 * w ^ 2 = 2 * n + 1) (h2 : x ≤ y)
    (h3 : y ≤ z) (h4 : (2 ^ x + 2 ^ y + 2 ^ z + 1).Prime) : P n x y z w := by
  unfold P
  exact ⟨h1, h2, h3, h4⟩

set_option maxRecDepth 8000 in
theorem one_of (n : ℕ) (hn : n ≤ 435) (x0 y0 z0 w0 : ℕ) (hs : P n x0 y0 z0 w0)
    (hc : ∀ t ∈ cand n, t = (x0, y0, z0, w0) ∨ ∃ q ∈ Fs, 1 < q ∧ q < v t ∧ v t % q = 0) :
    a n = 1 := by
  unfold a
  rw [Set.ncard_eq_one]
  refine ⟨(x0, y0, z0, w0), ?_⟩
  ext ⟨x, y, z, w⟩
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · intro hP
    obtain ⟨hsum, hxy, hyz, hpr⟩ := hP
    rcases hc (x, y, z, w) ((mem_cand n hn x y z w).2 ⟨hsum, hxy, hyz⟩) with h | ⟨q, -, h1, h2, h3⟩
    · exact h
    · exfalso
      have hd : q ∣ 2 ^ x + 2 ^ y + 2 ^ z + 1 := Nat.dvd_of_mod_eq_zero h3
      unfold v at h2
      dsimp only at h2
      rcases hpr.eq_one_or_self_of_dvd q hd with h | h
      · omega
      · omega
  · intro h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    exact hs

theorem c0 : ∀ t ∈ cand 0, t = (0, 0, 1, 0) ∨ ∃ q ∈ Fs, 1 < q ∧ q < v t ∧ v t % q = 0 := by
  decide +kernel

theorem c1 : ∀ t ∈ cand 1, t = (1, 1, 1, 0) ∨ ∃ q ∈ Fs, 1 < q ∧ q < v t ∧ v t % q = 0 := by
  decide +kernel

theorem c2 : ∀ t ∈ cand 2, t = (0, 0, 1, 1) ∨ ∃ q ∈ Fs, 1 < q ∧ q < v t ∧ v t % q = 0 := by
  decide +kernel

theorem c3 : ∀ t ∈ cand 3, t = (1, 1, 1, 1) ∨ ∃ q ∈ Fs, 1 < q ∧ q < v t ∧ v t % q = 0 := by
  decide +kernel

theorem c5 : ∀ t ∈ cand 5, t = (1, 1, 3, 0) ∨ ∃ q ∈ Fs, 1 < q ∧ q < v t ∧ v t % q = 0 := by
  decide +kernel

theorem c7 : ∀ t ∈ cand 7, t = (1, 1, 3, 1) ∨ ∃ q ∈ Fs, 1 < q ∧ q < v t ∧ v t % q = 0 := by
  decide +kernel

theorem c11 : ∀ t ∈ cand 11, t = (1, 3, 3, 1) ∨ ∃ q ∈ Fs, 1 < q ∧ q < v t ∧ v t % q = 0 := by
  decide +kernel

theorem c14 : ∀ t ∈ cand 14, t = (2, 3, 4, 0) ∨ ∃ q ∈ Fs, 1 < q ∧ q < v t ∧ v t % q = 0 := by
  decide +kernel

theorem c15 : ∀ t ∈ cand 15, t = (1, 1, 5, 1) ∨ ∃ q ∈ Fs, 1 < q ∧ q < v t ∧ v t % q = 0 := by
  decide +kernel

theorem c21 : ∀ t ∈ cand 21, t = (1, 1, 5, 2) ∨ ∃ q ∈ Fs, 1 < q ∧ q < v t ∧ v t % q = 0 := by
  decide +kernel

theorem c23 : ∀ t ∈ cand 23, t = (1, 1, 3, 3) ∨ ∃ q ∈ Fs, 1 < q ∧ q < v t ∧ v t % q = 0 := by
  decide +kernel

theorem c35 : ∀ t ∈ cand 35, t = (1, 3, 5, 3) ∨ ∃ q ∈ Fs, 1 < q ∧ q < v t ∧ v t % q = 0 := by
  decide +kernel

theorem c41 : ∀ t ∈ cand 41, t = (1, 3, 3, 4) ∨ ∃ q ∈ Fs, 1 < q ∧ q < v t ∧ v t % q = 0 := by
  decide +kernel

theorem c43 : ∀ t ∈ cand 43, t = (1, 5, 5, 3) ∨ ∃ q ∈ Fs, 1 < q ∧ q < v t ∧ v t % q = 0 := by
  decide +kernel

theorem c59 : ∀ t ∈ cand 59, t = (1, 3, 3, 5) ∨ ∃ q ∈ Fs, 1 < q ∧ q < v t ∧ v t % q = 0 := by
  decide +kernel

theorem c71 : ∀ t ∈ cand 71, t = (1, 5, 9, 3) ∨ ∃ q ∈ Fs, 1 < q ∧ q < v t ∧ v t % q = 0 := by
  decide +kernel

theorem c309 : ∀ t ∈ cand 309, t = (5, 13, 13, 8) ∨ ∃ q ∈ Fs, 1 < q ∧ q < v t ∧ v t % q = 0 := by
  decide +kernel

theorem c435 : ∀ t ∈ cand 435, t = (13, 13, 23, 1) ∨ ∃ q ∈ Fs, 1 < q ∧ q < v t ∧ v t % q = 0 := by
  decide +kernel

end OMA.P_oeis_a291150_R2_H1

open OMA.P_oeis_a291150_R2_H1 in
theorem OMA.solution : OMA.R_oeis_a291150_R2.H1 := by
  intro n hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact one_of 0 (by norm_num) 0 0 1 0
      (mkP (by norm_num) (by norm_num) (by norm_num) (by norm_num)) c0
  · exact one_of 1 (by norm_num) 1 1 1 0
      (mkP (by norm_num) (by norm_num) (by norm_num) (by norm_num)) c1
  · exact one_of 2 (by norm_num) 0 0 1 1
      (mkP (by norm_num) (by norm_num) (by norm_num) (by norm_num)) c2
  · exact one_of 3 (by norm_num) 1 1 1 1
      (mkP (by norm_num) (by norm_num) (by norm_num) (by norm_num)) c3
  · exact one_of 5 (by norm_num) 1 1 3 0
      (mkP (by norm_num) (by norm_num) (by norm_num) (by norm_num)) c5
  · exact one_of 7 (by norm_num) 1 1 3 1
      (mkP (by norm_num) (by norm_num) (by norm_num) (by norm_num)) c7
  · exact one_of 11 (by norm_num) 1 3 3 1
      (mkP (by norm_num) (by norm_num) (by norm_num) (by norm_num)) c11
  · exact one_of 14 (by norm_num) 2 3 4 0
      (mkP (by norm_num) (by norm_num) (by norm_num) (by norm_num)) c14
  · exact one_of 15 (by norm_num) 1 1 5 1
      (mkP (by norm_num) (by norm_num) (by norm_num) (by norm_num)) c15
  · exact one_of 21 (by norm_num) 1 1 5 2
      (mkP (by norm_num) (by norm_num) (by norm_num) (by norm_num)) c21
  · exact one_of 23 (by norm_num) 1 1 3 3
      (mkP (by norm_num) (by norm_num) (by norm_num) (by norm_num)) c23
  · exact one_of 35 (by norm_num) 1 3 5 3
      (mkP (by norm_num) (by norm_num) (by norm_num) (by norm_num)) c35
  · exact one_of 41 (by norm_num) 1 3 3 4
      (mkP (by norm_num) (by norm_num) (by norm_num) (by norm_num)) c41
  · exact one_of 43 (by norm_num) 1 5 5 3
      (mkP (by norm_num) (by norm_num) (by norm_num) (by norm_num)) c43
  · exact one_of 59 (by norm_num) 1 3 3 5
      (mkP (by norm_num) (by norm_num) (by norm_num) (by norm_num)) c59
  · exact one_of 71 (by norm_num) 1 5 9 3
      (mkP (by norm_num) (by norm_num) (by norm_num) (by norm_num)) c71
  · exact one_of 309 (by norm_num) 5 13 13 8
      (mkP (by norm_num) (by norm_num) (by norm_num) (by norm_num)) c309
  · exact one_of 435 (by norm_num) 13 13 23 1
      (mkP (by norm_num) (by norm_num) (by norm_num) (by norm_num)) c435
