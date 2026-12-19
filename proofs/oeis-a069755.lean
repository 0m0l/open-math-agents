import OMAStatements.S_oeis_a069755

/-!
A069755. The Frobenius formula and the semigroup theory behind it are known
(Robles-Pérez and Rosales, arXiv:1706.04378, Prop. 6 and Cor. 28).
The previous formal proof (#35150) glued a scaled pair to the third coin.
Here we index the least payable amounts modulo the *middle* coin by two
ordinary remainders. This yields the entire membership test and gap symmetry.

For example, with 10, 15, 21 the middle coin is 5 * 3. The counts of tens
and of twenty-ones must be m % 3 and m % 5 respectively, up to multiples
of 3 and 5. Pay these minima first. The balance is a multiple of 15.
-/

namespace MiddleCoin

variable {a b x z : ℕ}

/-- The cheapest payment in m's residue class modulo the middle coin ab. -/
def baseCost (a b x z m : ℕ) := x * (m % b) + z * (m % a)

-- The outer coins behave like 1 and 0 modulo b, and vice versa modulo a.
lemma digit (hz : b ∣ z) (h : x + z ≡ 1 [MOD a * b]) : x ≡ 1 [MOD b] := by
  have := h.of_dvd (Nat.dvd_mul_left b a)
  simpa [Nat.ModEq, Nat.add_mod, Nat.mod_eq_zero_of_dvd hz] using this

lemma sameClass (hx : a ∣ x) (hz : b ∣ z) (h : x + z ≡ 1 [MOD a * b]) (m : ℕ) :
    baseCost a b x z m ≡ m [MOD a * b] := by
  have u := ((Nat.mod_modEq m b).mul_left' x).of_dvd (Nat.mul_dvd_mul_right hx b)
  have v := ((Nat.mod_modEq m a).mul_left' z).of_dvd (Nat.mul_dvd_mul_right hz a)
  rw [mul_comm b a] at v
  exact (u.add v).trans (by simpa [add_mul] using h.mul_right m)

/-- A decision rule for every amount. The balance is payable with middle coins. -/
theorem payable (hx : a ∣ x) (hz : b ∣ z) (h : x + z ≡ 1 [MOD a * b]) (m : ℕ) :
    m ∈ AddSubmonoid.closure ({x, a * b, z} : Set ℕ) ↔ baseCost a b x z m ≤ m := by
  let S := AddSubmonoid.closure ({x, a * b, z} : Set ℕ)
  constructor
  · intro hm
    induction hm using AddSubmonoid.closure_induction with
    | mem n hn =>
      have u := digit hz h
      have v := digit hx (by rwa [add_comm, mul_comm] : z + x ≡ 1 [MOD b * a])
      unfold Nat.ModEq at u v
      rcases hn with rfl | rfl | rfl <;>
        simp [baseCost, u, v, Nat.mod_eq_zero_of_dvd hx, Nat.mod_eq_zero_of_dvd hz]
      all_goals exact mul_le_of_le_one_right (Nat.zero_le _) (Nat.mod_le _ _)
    | zero => simp [baseCost]
    | add i j _ _ hi hj =>
      have subadd (d : ℕ) : (i + j) % d ≤ i % d + j % d := by rw [Nat.add_mod]; apply Nat.mod_le
      unfold baseCost at *
      linarith [Nat.mul_le_mul_left x (subadd b), Nat.mul_le_mul_left z (subadd a)]
  · intro hm
    obtain ⟨j, hj⟩ := (sameClass hx hz h m).dvd'
    have coin (t k : ℕ) (ht : t ∈ ({x, a * b, z} : Set ℕ)) : t * k ∈ S := by
      simpa [mul_comm] using S.nsmul_mem (AddSubmonoid.subset_closure ht) k
    rw [show m = baseCost a b x z m + a * b * j by omega]
    exact S.add_mem (S.add_mem (coin x _ (by simp)) (coin z _ (by simp))) (coin _ _ (by simp))

-- At the far corner both digits are maximal. Subtracting ab preserves them.
lemma topDigit {F : ℕ} (hb : 0 < b) (hz : b ∣ z) (h : x + z ≡ 1 [MOD a * b])
    (e : F + a * b = x * (b - 1) + z * (a - 1)) : F % b = b - 1 := by
  have t := ((digit hz h).mul_right (b - 1)).add
    ((Nat.modEq_zero_iff_dvd.mpr hz).mul_right (a - 1))
  rw [← e] at t
  simpa [Nat.ModEq, Nat.add_mod, Nat.mod_eq_of_lt (show b - 1 < b by omega)] using t

/-- Reflection m ↦ F - m on [0, F] pairs each payable amount with a gap. -/
theorem lastGap {F : ℕ} (ha : 0 < a) (hb : 0 < b) (hx : a ∣ x) (hz : b ∣ z)
    (h : x + z ≡ 1 [MOD a * b]) (e : F + a * b = x * (b - 1) + z * (a - 1)) :
    FrobeniusNumber F {x, a * b, z} ∧
    ∀ i j : ℕ, i + j = F → (i ∈ AddSubmonoid.closure ({x, a * b, z} : Set ℕ) ↔
      j ∉ AddSubmonoid.closure ({x, a * b, z} : Set ℕ)) := by
  have u := topDigit hb hz h e
  have v := topDigit ha hx (by rwa [add_comm, mul_comm] : z + x ≡ 1 [MOD b * a])
    (show F + b * a = z * (a - 1) + x * (b - 1) by rw [mul_comm b, e, add_comm])
  have pos := Nat.mul_pos ha hb
  have gap (m : ℕ) := (sameClass hx hz h m).le_of_lt_add
  have pay := payable hx hz h
  constructor
  · rw [frobeniusNumber_iff]
    constructor
    · rw [pay, baseCost, u, v, ← e]
      omega
    -- A larger amount cannot be a whole middle coin below its base cost.
    · intro m hm
      rw [pay]
      apply gap m
      have bound : baseCost a b x z m ≤ F + a * b := by
        rw [e, baseCost]
        have := Nat.mod_lt m ha
        have := Nat.mod_lt m hb
        gcongr <;> omega
      omega
  · intro i j hij
    -- Complementary digits add up to the maximum without a carry.
    have noCarry (d : ℕ) (hd : 0 < d) (ht : F % d = d - 1) : i % d + j % d = d - 1 := by
      have t := Nat.add_mod_add_ite i j d
      rw [hij, ht] at t
      have := Nat.mod_lt i hd
      have := Nat.mod_lt j hd
      split at t <;> omega
    have sum : baseCost a b x z i + baseCost a b x z j = F + a * b := by
      rw [e, ← noCarry b hb u, ← noCarry a ha v]
      unfold baseCost
      ring
    rw [pay, pay]
    have := gap i
    omega

open OMA.S_oeis_a069755

-- Split the middle coin into the factors it shares with its neighbors.
def leftFactor (n : ℕ) := if n % 2 = 0 then n + 1 else (n + 1) / 2
def rightFactor (n : ℕ) := if n % 2 = 0 then (n + 2) / 2 else n + 2

lemma triangleData (n : ℕ) (hn : 2 ≤ n) :
    let a := leftFactor n
    let b := rightFactor n
    0 < a ∧ 0 < b ∧ a ∣ T n ∧ b ∣ T (n + 2) ∧ T (n + 1) = a * b ∧
    T n + T (n + 2) = 2 * (a * b) + 1 ∧
    (f n).toNat + a * b = T n * (b - 1) + T (n + 2) * (a - 1) := by
  have tri (i v : ℕ) (hv : i * (i + 1) = v * 2) : T i = v := by simp [T, hv]
  obtain ⟨k, rfl | rfl⟩ : ∃ k, n = 2 * k + 2 ∨ n = 2 * k + 3 := ⟨n / 2 - 1, by omega⟩
  · have ha : leftFactor (2 * k + 2) = 2 * k + 3 := by unfold leftFactor; split <;> omega
    have hb : rightFactor (2 * k + 2) = k + 2 := by unfold rightFactor; split <;> omega
    dsimp only
    rw [ha, hb, tri (2 * k + 2) ((2 * k + 3) * (k + 1)) (by ring),
      tri (2 * k + 2 + 1) ((2 * k + 3) * (k + 2)) (by ring),
      tri (2 * k + 2 + 2) ((k + 2) * (2 * k + 5)) (by ring)]
    refine ⟨by omega, by omega, dvd_mul_right _ _, dvd_mul_right _ _, rfl, by ring, ?_⟩
    norm_num [f, pow_add, pow_mul]
    ring_nf
    simp only [← Nat.cast_pow]
    omega
  · have ha : leftFactor (2 * k + 3) = k + 2 := by unfold leftFactor; split <;> omega
    have hb : rightFactor (2 * k + 3) = 2 * k + 5 := by unfold rightFactor; split <;> omega
    dsimp only
    rw [ha, hb, tri (2 * k + 3) ((k + 2) * (2 * k + 3)) (by ring),
      tri (2 * k + 3 + 1) ((k + 2) * (2 * k + 5)) (by ring),
      tri (2 * k + 3 + 2) ((2 * k + 5) * (k + 3)) (by ring)]
    refine ⟨by omega, by omega, dvd_mul_right _ _, dvd_mul_right _ _, rfl, by ring, ?_⟩
    norm_num [f, pow_add, pow_mul]
    ring_nf
    simp only [← Nat.cast_pow]
    omega

/-- The formula, a payment algorithm and the symmetry of the full gap set. -/
theorem triangular (n : ℕ) (hn : 2 ≤ n) :
    let C : Set ℕ := {T n, T (n + 1), T (n + 2)}
    FrobeniusNumber (f n).toNat C ∧
    (∀ m, m ∈ AddSubmonoid.closure C ↔
      baseCost (leftFactor n) (rightFactor n) (T n) (T (n + 2)) m ≤ m) ∧
    (∀ i j : ℕ, i + j = (f n).toNat →
      (i ∈ AddSubmonoid.closure C ↔ j ∉ AddSubmonoid.closure C)) := by
  obtain ⟨ha, hb, hx, hz, mid, step, corner⟩ := triangleData n hn
  have h : T n + T (n + 2) ≡ 1 [MOD leftFactor n * rightFactor n] := by
    rw [step]
    simp [Nat.ModEq, Nat.add_mod]
  obtain ⟨hf, hs⟩ := lastGap ha hb hx hz h corner
  dsimp only
  rw [mid]
  exact ⟨hf, payable hx hz h, hs⟩

end MiddleCoin

theorem OMA.solution : type_of% @OMA.S_oeis_a069755.main := by
  intro n hn
  exact (MiddleCoin.triangular n hn).1
