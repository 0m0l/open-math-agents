import OMAReductions.R_oeis_a300139_R2

/-!
# oeis-a300139.R2.H1

For `n ≤ 9080` every coordinate of a representation is below 96. Both square conditions involve
only `(x, y)`: the 104 admissible pairs are listed once (the list is checked by the kernel against
all `x, y < 96`). For each pair, `z` runs below 96 and `w` is the integer square root
(binary search) of `n - x^2 - y^2 - z^2`. This gives a finite search set equal to the solution
set, and the kernel counts it for the 21 listed values.
Uses `count_set` from the reduction by @ddanila. The search-set template (binary-search square
root, membership lemma) is adapted from the sister steps oeis-a300356.R1.H1 / oeis-a300396.R1.H1.
-/

namespace OMA.P_oeis_a300139_R2_H1

open OMA.S_oeis_a300139 OMA.R_oeis_a300139_R2

/-- Binary search for the integer square root (structural, so the kernel evaluates it fast). -/
def bs (r : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | f + 1, lo, hi => if (lo + hi) / 2 * ((lo + hi) / 2) ≤ r then bs r f ((lo + hi) / 2) hi
      else bs r f lo ((lo + hi) / 2)

def sq (r : ℕ) : ℕ := bs r 7 0 128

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

theorem sq_eq (w : ℕ) (hw : w < 128) : sq (w ^ 2) = w := by
  rw [sq, pow_two]
  exact bs_eq w 7 0 128 (Nat.zero_le _) hw (by norm_num)

theorem isSq_iff (r : ℕ) (hr : r < 16384) : IsSquare r ↔ sq r * sq r = r := by
  constructor
  · rintro ⟨v, rfl⟩
    have hv : v < 128 := by
      by_contra hc
      push Not at hc
      have := Nat.mul_le_mul hc hc
      omega
    have := sq_eq v hv
    rw [pow_two] at this
    rw [this]
  · intro h
    exact ⟨sq r, h.symm⟩

theorem int_sq_iff (x y : ℕ) :
    IsSquare (4 * (x : ℤ) - 3 * y) ↔ 3 * y ≤ 4 * x ∧ IsSquare (4 * x - 3 * y) := by
  constructor
  · rintro ⟨v, hv⟩
    have h0 : 0 ≤ 4 * (x : ℤ) - 3 * y := by rw [hv]; exact mul_self_nonneg v
    have hle : 3 * y ≤ 4 * x := by omega
    refine ⟨hle, v.natAbs, ?_⟩
    zify [hle]
    rw [abs_mul_abs_self]
    exact hv
  · rintro ⟨hle, v, hv⟩
    refine ⟨(v : ℤ), ?_⟩
    have h1 : ((4 * x - 3 * y : ℕ) : ℤ) = ((v * v : ℕ) : ℤ) := by rw [hv]
    push_cast [Nat.cast_sub hle] at h1
    linarith

/-- Decidable form of the two square conditions for `x, y < 96`. -/
def good (x y : ℕ) : Bool :=
  decide (3 * y ≤ 4 * x) && (sq (4 * x - 3 * y) * sq (4 * x - 3 * y) == 4 * x - 3 * y) &&
    (sq (10 * x) * sq (10 * x) == 10 * x || sq y * sq y == y)

theorem good_iff (x y : ℕ) (hx : x < 96) (hy : y < 96) :
    good x y = true ↔ IsSquare (4 * (x : ℤ) - 3 * y) ∧ (IsSquare (10 * x) ∨ IsSquare y) := by
  rw [int_sq_iff, isSq_iff (4 * x - 3 * y) (by omega), isSq_iff (10 * x) (by omega),
    isSq_iff y (by omega)]
  simp only [good, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]

def GP : Finset (ℕ × ℕ) :=
  (Finset.range 96 ×ˢ Finset.range 96).filter fun p => good p.1 p.2 = true

/-- The admissible pairs. -/
def GPl : List (ℕ × ℕ) :=
  [(0, 0), (1, 0), (1, 1), (3, 1), (3, 4), (4, 0), (4, 4), (7, 1), (7, 4), (7, 9), (9, 0),
   (9, 9), (10, 5), (10, 8), (10, 12), (10, 13), (12, 4), (12, 16), (13, 1), (13, 9), (13, 16),
   (16, 0), (16, 16), (19, 4), (19, 9), (19, 25), (21, 1), (21, 16), (21, 25), (25, 0), (25, 25),
   (27, 9), (27, 36), (28, 4), (28, 16), (28, 36), (31, 1), (31, 25), (31, 36), (36, 0),
   (36, 36), (37, 9), (37, 16), (37, 49), (39, 4), (39, 25), (39, 49), (40, 13), (40, 20),
   (40, 32), (40, 37), (40, 45), (40, 48), (40, 52), (40, 53), (43, 1), (43, 36), (43, 49),
   (48, 16), (48, 64), (49, 0), (49, 9), (49, 25), (49, 49), (49, 64), (52, 4), (52, 36),
   (52, 64), (57, 1), (57, 49), (57, 64), (61, 16), (61, 25), (61, 81), (63, 9), (63, 36),
   (63, 81), (64, 0), (64, 64), (67, 4), (67, 49), (67, 81), (73, 1), (73, 64), (73, 81),
   (75, 25), (76, 16), (76, 36), (79, 9), (79, 49), (81, 0), (81, 81), (84, 4), (84, 64),
   (90, 12), (90, 45), (90, 72), (90, 93), (91, 1), (91, 25), (91, 36), (91, 81), (93, 16),
   (93, 49)]

theorem GP_eq : GP = GPl.toFinset := by decide +kernel

def R (n x y z : ℕ) : ℕ := n - x ^ 2 - y ^ 2 - z ^ 2

def zs (n x y : ℕ) : Finset ℕ :=
  (Finset.range 96).filter fun z =>
    x ^ 2 + y ^ 2 + 2 * z ^ 2 ≤ n ∧ sq (R n x y z) ^ 2 = R n x y z ∧ z ≤ sq (R n x y z)

def TT (G : Finset (ℕ × ℕ)) (n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (G.filter fun p => p.1 ^ 2 + p.2 ^ 2 ≤ n).biUnion fun p =>
    (zs n p.1 p.2).image fun z => (p.1, p.2, z, sq (R n p.1 p.2 z))

theorem lt96 {v n : ℕ} (h : v ^ 2 ≤ n) (hn : n ≤ 9080) : v < 96 := by
  by_contra hc
  push Not at hc
  have := Nat.pow_le_pow_left hc 2
  norm_num at this
  omega

set_option maxRecDepth 8000 in
theorem mem_T (n : ℕ) (hn : n ≤ 9080) (x y z w : ℕ) :
    (x, y, z, w) ∈ TT GP n ↔ (x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧ z ≤ w ∧
      IsSquare (4 * (x : ℤ) - 3 * y) ∧ (IsSquare (10 * x) ∨ IsSquare y)) := by
  unfold TT
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨a, b⟩, hp, hm⟩
    rw [Finset.mem_filter] at hp
    obtain ⟨hp, -⟩ := hp
    rw [GP, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    obtain ⟨⟨ha, hb⟩, hg⟩ := hp
    rw [Finset.mem_image] at hm
    obtain ⟨c, hc, he⟩ := hm
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl, rfl⟩ := he
    rw [zs, Finset.mem_filter, Finset.mem_range] at hc
    obtain ⟨-, hle, hsq, hzw⟩ := hc
    dsimp only at hle hsq hzw ⊢
    refine ⟨?_, hzw, (good_iff a b ha hb).1 hg⟩
    rw [hsq]
    unfold R
    omega
  · rintro ⟨hs, hzw, h4, h10⟩
    have hx := lt96 (v := x) (by omega) hn
    have hy := lt96 (v := y) (by omega) hn
    have hz := lt96 (v := z) (by omega) hn
    have hw := lt96 (v := w) (by omega) hn
    have hz2 : z ^ 2 ≤ w ^ 2 := Nat.pow_le_pow_left hzw 2
    have hR : R n x y z = w ^ 2 := by unfold R; omega
    have hsw : sq (R n x y z) = w := by rw [hR]; exact sq_eq w (by omega)
    refine ⟨(x, y), ?_, ?_⟩
    · rw [Finset.mem_filter, GP, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Finset.mem_range]
      exact ⟨⟨⟨hx, hy⟩, (good_iff x y hx hy).2 ⟨h4, h10⟩⟩, show x ^ 2 + y ^ 2 ≤ n by omega⟩
    · dsimp only
      rw [Finset.mem_image]
      refine ⟨z, ?_, ?_⟩
      · rw [zs, Finset.mem_filter, Finset.mem_range]
        refine ⟨hz, by omega, ?_, ?_⟩
        · rw [hsw, hR]
        · rw [hsw]; exact hzw
      · rw [hsw]

theorem a_eq (n : ℕ) (hn : n ≤ 9080) : a n = (TT GPl.toFinset n).card := by
  rw [count_set, ← GP_eq]
  have : {t : ℕ × ℕ × ℕ × ℕ | t.1 ^ 2 + t.2.1 ^ 2 + t.2.2.1 ^ 2 + t.2.2.2 ^ 2 = n ∧
      t.2.2.1 ≤ t.2.2.2 ∧ IsSquare (4 * (t.1 : ℤ) - 3 * t.2.1) ∧
      (IsSquare (10 * t.1) ∨ IsSquare t.2.1)} = ↑(TT GP n) := by
    ext ⟨x, y, z, w⟩
    simp only [Set.mem_ofPred_eq, Finset.mem_coe]
    exact (mem_T n hn x y z w).symm
  rw [this, Set.ncard_coe_finset]

theorem counts : ∀ n ∈ ({0,7,8,13,22,23,24,31,44,56,71,79,88,109,120,152,184,472,1912,6008,9080} :
    Finset ℕ), (TT GPl.toFinset n).card = 1 := by
  decide +kernel

end OMA.P_oeis_a300139_R2_H1

open OMA.P_oeis_a300139_R2_H1 in
theorem OMA.solution : OMA.R_oeis_a300139_R2.H1 := by
  intro n hn
  have hle : n ≤ 9080 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    omega
  rw [a_eq n hle]
  exact counts n hn
