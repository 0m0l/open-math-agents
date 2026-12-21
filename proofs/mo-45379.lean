import OMAStatements.S_mo_45379

open scoped BigOperators
open OMA.S_mo_45379

namespace MO45379

section SkewAlgebra

variable {K : Type*} [CommRing K]

/-- Raising to the `q^i`-th power preserves addition, assuming `x ↦ x^q` is additive. -/
lemma pow_q_pow_add (q : ℕ) (hq : ∀ a b : K, (a + b) ^ q = a ^ q + b ^ q) :
    ∀ (i : ℕ) (a b : K), (a + b) ^ (q ^ i) = a ^ (q ^ i) + b ^ (q ^ i)
  | 0, a, b => by simp
  | i + 1, a, b => by
    rw [pow_succ, pow_mul, pow_mul, pow_mul, pow_q_pow_add q hq i a b, hq]

/-- Raising to the `q^i`-th power as a ring homomorphism, assuming `x ↦ x^q` is additive. -/
def powQHom (q : ℕ) (hq : ∀ a b : K, (a + b) ^ q = a ^ q + b ^ q) (hqpos : 0 < q) (i : ℕ) :
    K →+* K where
  toFun := fun x => x ^ (q ^ i)
  map_one' := one_pow _
  map_mul' := fun x y => mul_pow x y _
  map_zero' := zero_pow (pow_ne_zero i hqpos.ne')
  map_add' := pow_q_pow_add q hq i

lemma powQHom_apply (q : ℕ) (hq : ∀ a b : K, (a + b) ^ q = a ^ q + b ^ q) (hqpos : 0 < q)
    (i : ℕ) (x : K) :
    powQHom q hq hqpos i x = x ^ (q ^ i) := rfl

lemma pow_q_pow_neg (q : ℕ) (hq : ∀ a b : K, (a + b) ^ q = a ^ q + b ^ q) (hqpos : 0 < q)
    (i : ℕ) (a : K) :
    (-a) ^ (q ^ i) = -(a ^ (q ^ i)) :=
  (powQHom q hq hqpos i).map_neg a

lemma pow_q_pow_sub (q : ℕ) (hq : ∀ a b : K, (a + b) ^ q = a ^ q + b ^ q) (hqpos : 0 < q)
    (i : ℕ) (a b : K) :
    (a - b) ^ (q ^ i) = a ^ (q ^ i) - b ^ (q ^ i) :=
  (powQHom q hq hqpos i).map_sub a b

lemma pow_q_pow_sum {ι : Type*} (q : ℕ) (hq : ∀ a b : K, (a + b) ^ q = a ^ q + b ^ q)
    (hqpos : 0 < q) (i : ℕ) (s : Finset ι) (f : ι → K) :
    (∑ j ∈ s, f j) ^ (q ^ i) = ∑ j ∈ s, (f j) ^ (q ^ i) :=
  map_sum (powQHom q hq hqpos i) f s

lemma sum_range_eq_add_two {M : Type*} [AddCommMonoid M] {m a b : ℕ} {f : ℕ → M}
    (ha : a ≤ m) (hb : b ≤ m) (hab : a ≠ b)
    (hzero : ∀ i ≤ m, i ≠ a → i ≠ b → f i = 0) :
    ∑ i ∈ Finset.range (m + 1), f i = f a + f b := by
  rw [Finset.sum_eq_add a b]
  · exact hab
  · intro i hi hia
    exact hzero i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hia.1 hia.2
  · intro ha'; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le ha)) ha'
  · intro hb'; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hb)) hb'

/-- The multiplicative identity series `1 + 0·τ + ...`. -/
def skewOne : ℕ → K := fun k => if k = 0 then 1 else 0

lemma skewPow_zero_eq (q : ℕ) (x : ℕ → K) : skewPow q x 0 = skewOne := rfl

lemma skewMul_congr (q : ℕ) {x₁ x₂ y₁ y₂ : ℕ → K} {k : ℕ}
    (hx : ∀ i ≤ k, x₁ i = x₂ i) (hy : ∀ i ≤ k, y₁ i = y₂ i) :
    skewMul q x₁ y₁ k = skewMul q x₂ y₂ k := by
  unfold skewMul
  refine Finset.sum_congr rfl fun i hi => ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [hx i hik, hy (k - i) (Nat.sub_le k i)]

lemma skewMul_one_right (q : ℕ) (hqpos : 0 < q) (x : ℕ → K) (k : ℕ) :
    skewMul q x skewOne k = x k := by
  unfold skewMul skewOne
  rw [Finset.sum_eq_single k]
  · simp
  · intro i hi hne
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hsub : k - i ≠ 0 := by omega
    simp [hsub, zero_pow (pow_ne_zero i hqpos.ne')]
  · intro hk
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hk

lemma skewMul_one_left (q : ℕ) (y : ℕ → K) (k : ℕ) :
    skewMul q skewOne y k = y k := by
  unfold skewMul skewOne
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i _ hne
    simp [hne]
  · intro h0
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos k)) h0

lemma skewMul_add_left (q : ℕ) (x₁ x₂ y : ℕ → K) (k : ℕ) :
    skewMul q (fun i => x₁ i + x₂ i) y k = skewMul q x₁ y k + skewMul q x₂ y k := by
  unfold skewMul
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma skewMul_sub_left (q : ℕ) (x₁ x₂ y : ℕ → K) (k : ℕ) :
    skewMul q (fun i => x₁ i - x₂ i) y k = skewMul q x₁ y k - skewMul q x₂ y k := by
  unfold skewMul
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma skewMul_add_right (q : ℕ) (hq : ∀ a b : K, (a + b) ^ q = a ^ q + b ^ q)
    (x y₁ y₂ : ℕ → K) (k : ℕ) :
    skewMul q x (fun i => y₁ i + y₂ i) k = skewMul q x y₁ k + skewMul q x y₂ k := by
  unfold skewMul
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pow_q_pow_add q hq]
  ring

lemma skewMul_sub_right (q : ℕ) (hq : ∀ a b : K, (a + b) ^ q = a ^ q + b ^ q) (hqpos : 0 < q)
    (x y₁ y₂ : ℕ → K) (k : ℕ) :
    skewMul q x (fun i => y₁ i - y₂ i) k = skewMul q x y₁ k - skewMul q x y₂ k := by
  unfold skewMul
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pow_q_pow_sub q hq hqpos]
  ring

lemma skewMul_sum_left {ι : Type*} (q : ℕ) (s : Finset ι) (x : ι → ℕ → K) (y : ℕ → K) (k : ℕ) :
    skewMul q (fun i => ∑ j ∈ s, x j i) y k = ∑ j ∈ s, skewMul q (x j) y k := by
  unfold skewMul
  simp_rw [Finset.sum_mul]
  exact Finset.sum_comm

lemma skewMul_sum_right {ι : Type*} (q : ℕ) (hq : ∀ a b : K, (a + b) ^ q = a ^ q + b ^ q)
    (hqpos : 0 < q) (s : Finset ι) (x : ℕ → K) (y : ι → ℕ → K) (k : ℕ) :
    skewMul q x (fun i => ∑ j ∈ s, y j i) k = ∑ j ∈ s, skewMul q x (y j) k := by
  unfold skewMul
  simp_rw [pow_q_pow_sum q hq hqpos, Finset.mul_sum]
  exact Finset.sum_comm

lemma skewMul_assoc (q : ℕ) (hq : ∀ a b : K, (a + b) ^ q = a ^ q + b ^ q) (hqpos : 0 < q)
    (x y z : ℕ → K) (k : ℕ) :
    skewMul q (skewMul q x y) z k = skewMul q x (skewMul q y z) k := by
  unfold skewMul
  simp_rw [Finset.sum_mul, pow_q_pow_sum q hq hqpos, Finset.mul_sum, mul_pow, ← pow_mul, ← pow_add]
  have hL : ∑ a ∈ Finset.range (k + 1), ∑ i ∈ Finset.range (a + 1),
        x i * y (a - i) ^ q ^ i * z (k - a) ^ q ^ a =
      ∑ p ∈ (Finset.range (k + 1)).sigma (fun a => Finset.range (a + 1)),
        x p.2 * y (p.1 - p.2) ^ q ^ p.2 * z (k - p.1) ^ q ^ p.1 := by
    rw [Finset.sum_sigma]
  have hR : ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k - i + 1),
        x i * (y j ^ q ^ i * z (k - i - j) ^ q ^ (j + i)) =
      ∑ p ∈ (Finset.range (k + 1)).sigma (fun i => Finset.range (k - i + 1)),
        x p.1 * (y p.2 ^ q ^ p.1 * z (k - p.1 - p.2) ^ q ^ (p.2 + p.1)) := by
    rw [Finset.sum_sigma]
  rw [hL, hR]
  refine Finset.sum_bij (fun p _ => ⟨p.2, p.1 - p.2⟩) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
    omega
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    rcases p₁ with ⟨a₁, i₁⟩
    rcases p₂ with ⟨a₂, i₂⟩
    dsimp only at hp₁ hp₂ heq
    have h1 : a₁ = a₂ := by omega
    subst h1
    have h2 : i₁ = i₂ := heq.1
    subst h2
    rfl
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    refine ⟨⟨p.1 + p.2, p.1⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_range]
      omega
    · rcases p with ⟨i, j⟩
      simp only [Nat.add_sub_cancel_left]
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    have hsub : k - p.2 - (p.1 - p.2) = k - p.1 := by omega
    have hadd : p.1 - p.2 + p.2 = p.1 := by omega
    rw [hsub, hadd, mul_assoc]

lemma skewPow_eq_zero_of_lt (q : ℕ) (hqpos : 0 < q) (p : ℕ → K) (hp0 : p 0 = 0) :
    ∀ j k : ℕ, k < j → skewPow q p j k = 0
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | j + 1, k, h => by
    change skewMul q p (skewPow q p j) k = 0
    unfold skewMul
    refine Finset.sum_eq_zero fun i hi => ?_
    by_cases hi0 : i = 0
    · subst hi0
      simp [hp0]
    · have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hk : k - i < j := by omega
      rw [skewPow_eq_zero_of_lt q hqpos p hp0 j (k - i) hk,
        zero_pow (pow_ne_zero i hqpos.ne'), mul_zero]

lemma skewPow_succ_right (q : ℕ) (hq : ∀ a b : K, (a + b) ^ q = a ^ q + b ^ q) (hqpos : 0 < q)
    (p : ℕ → K) : ∀ j k : ℕ, skewMul q (skewPow q p j) p k = skewPow q p (j + 1) k
  | 0, k => by
    change skewMul q skewOne p k = skewMul q p skewOne k
    rw [skewMul_one_left, skewMul_one_right q hqpos]
  | j + 1, k => by
    change skewMul q (skewMul q p (skewPow q p j)) p k = skewMul q p (skewPow q p (j + 1)) k
    rw [skewMul_assoc q hq hqpos]
    exact skewMul_congr q (fun _ _ => rfl) (fun i _ => skewPow_succ_right q hq hqpos p j i)

/-- The strictly positive negated tail of a series `f`. -/
def negPos (f : ℕ → K) : ℕ → K := fun i => if i = 0 then 0 else -f i

lemma negPos_zero (f : ℕ → K) : negPos f 0 = 0 := rfl

lemma eq_skewOne_sub_negPos {f : ℕ → K} (hf0 : f 0 = 1) (i : ℕ) :
    f i = skewOne i - negPos f i := by
  by_cases hi : i = 0
  · subst hi; simp [skewOne, negPos, hf0]
  · simp [skewOne, negPos, hi]

/-- The inverse of a unipotent series `f` (`f 0 = 1`) modulo `τ^(n+1)`. -/
def skewInv (q n : ℕ) (f : ℕ → K) (k : ℕ) : K :=
  ∑ j ∈ Finset.range (n + 1), skewPow q (negPos f) j k

lemma skewInv_zero (q n : ℕ) (hqpos : 0 < q) (f : ℕ → K) :
    skewInv q n f 0 = 1 := by
  unfold skewInv
  rw [Finset.sum_eq_single 0]
  · simp [skewPow]
  · intro j _ hj0
    exact skewPow_eq_zero_of_lt q hqpos (negPos f) (negPos_zero f) j 0 (Nat.pos_of_ne_zero hj0)
  · intro h0
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h0

lemma skewMul_skewInv (q n : ℕ) (hq : ∀ a b : K, (a + b) ^ q = a ^ q + b ^ q) (hqpos : 0 < q)
    {f : ℕ → K} (hf0 : f 0 = 1) {k : ℕ} (hk : k ≤ n) :
    skewMul q f (skewInv q n f) k = skewOne k := by
  have hcongr : skewMul q f (skewInv q n f) k =
      skewMul q (fun i => skewOne i - negPos f i) (skewInv q n f) k :=
    skewMul_congr q (fun i _ => eq_skewOne_sub_negPos hf0 i) (fun _ _ => rfl)
  rw [hcongr, skewMul_sub_left, skewMul_one_left]
  unfold skewInv
  rw [skewMul_sum_right q hq hqpos]
  have htel : ∑ j ∈ Finset.range (n + 1), skewPow q (negPos f) j k -
      ∑ j ∈ Finset.range (n + 1), skewMul q (negPos f) (skewPow q (negPos f) j) k =
      skewPow q (negPos f) 0 k - skewPow q (negPos f) (n + 1) k := by
    have hsub := Finset.sum_range_sub' (fun j => skewPow q (negPos f) j k) (n + 1)
    rw [Finset.sum_sub_distrib] at hsub
    exact hsub
  rw [htel, skewPow_zero_eq,
    skewPow_eq_zero_of_lt q hqpos (negPos f) (negPos_zero f) (n + 1) k (by omega), sub_zero]

lemma skewInv_skewMul (q n : ℕ) (hq : ∀ a b : K, (a + b) ^ q = a ^ q + b ^ q) (hqpos : 0 < q)
    {f : ℕ → K} (hf0 : f 0 = 1) {k : ℕ} (hk : k ≤ n) :
    skewMul q (skewInv q n f) f k = skewOne k := by
  have hcongr : skewMul q (skewInv q n f) f k =
      skewMul q (skewInv q n f) (fun i => skewOne i - negPos f i) k :=
    skewMul_congr q (fun _ _ => rfl) (fun i _ => eq_skewOne_sub_negPos hf0 i)
  rw [hcongr, skewMul_sub_right q hq hqpos, skewMul_one_right q hqpos]
  unfold skewInv
  rw [skewMul_sum_left]
  have hrw : ∀ j ∈ Finset.range (n + 1),
      skewMul q (skewPow q (negPos f) j) (negPos f) k = skewPow q (negPos f) (j + 1) k :=
    fun j _ => skewPow_succ_right q hq hqpos (negPos f) j k
  rw [Finset.sum_congr rfl hrw]
  have hsub := Finset.sum_range_sub' (fun j => skewPow q (negPos f) j k) (n + 1)
  rw [Finset.sum_sub_distrib] at hsub
  rw [hsub, skewPow_zero_eq,
    skewPow_eq_zero_of_lt q hqpos (negPos f) (negPos_zero f) (n + 1) k (by omega), sub_zero]

lemma skewInv_unique (q n : ℕ) (hq : ∀ a b : K, (a + b) ^ q = a ^ q + b ^ q) (hqpos : 0 < q)
    {f g : ℕ → K} (hf0 : f 0 = 1) (hfg : ∀ i ≤ n, skewMul q f g i = skewOne i)
    {k : ℕ} (hk : k ≤ n) :
    g k = skewInv q n f k := by
  calc
    g k = skewMul q skewOne g k := (skewMul_one_left q g k).symm
    _ = skewMul q (skewMul q (skewInv q n f) f) g k :=
      skewMul_congr q (fun i hi => (skewInv_skewMul q n hq hqpos hf0 (hi.trans hk)).symm)
        (fun _ _ => rfl)
    _ = skewMul q (skewInv q n f) (skewMul q f g) k := skewMul_assoc q hq hqpos _ _ _ k
    _ = skewMul q (skewInv q n f) skewOne k :=
      skewMul_congr q (fun _ _ => rfl) (fun i hi => hfg i (hi.trans hk))
    _ = skewInv q n f k := skewMul_one_right q hqpos _ k

lemma skewMul_zero_coeff (q : ℕ) (f g : ℕ → K) (hf0 : f 0 = 1) (hg0 : g 0 = 1) :
    skewMul q f g 0 = 1 := by
  simp [skewMul, hf0, hg0]

lemma skewInv_skewMul_eq (q n : ℕ) (hq : ∀ a b : K, (a + b) ^ q = a ^ q + b ^ q) (hqpos : 0 < q)
    {f g : ℕ → K} (hf0 : f 0 = 1) (hg0 : g 0 = 1) {k : ℕ} (hk : k ≤ n) :
    skewInv q n (skewMul q f g) k = skewMul q (skewInv q n g) (skewInv q n f) k := by
  symm
  refine skewInv_unique q n hq hqpos (skewMul_zero_coeff q f g hf0 hg0) (fun i hi => ?_) hk
  calc
    skewMul q (skewMul q f g) (skewMul q (skewInv q n g) (skewInv q n f)) i
      = skewMul q f (skewMul q g (skewMul q (skewInv q n g) (skewInv q n f))) i :=
        skewMul_assoc q hq hqpos _ _ _ i
    _ = skewMul q f (skewMul q (skewMul q g (skewInv q n g)) (skewInv q n f)) i :=
        skewMul_congr q (fun _ _ => rfl) (fun j _ => (skewMul_assoc q hq hqpos _ _ _ j).symm)
    _ = skewMul q f (skewMul q skewOne (skewInv q n f)) i :=
        skewMul_congr q (fun _ _ => rfl) fun j hj =>
          skewMul_congr q (fun r hr => skewMul_skewInv q n hq hqpos hg0 ((hr.trans hj).trans hi))
            (fun _ _ => rfl)
    _ = skewMul q f (skewInv q n f) i :=
        skewMul_congr q (fun _ _ => rfl) (fun j _ => skewMul_one_left q _ j)
    _ = skewOne i := skewMul_skewInv q n hq hqpos hf0 hi

/-- Coefficient-wise `q^n`-Frobenius on series. -/
def frobSeries (q n : ℕ) (f : ℕ → K) : ℕ → K := fun k => (f k) ^ (q ^ n)

lemma frobSeries_zero_coeff (q n : ℕ) {f : ℕ → K} (hf0 : f 0 = 1) :
    frobSeries q n f 0 = 1 := by
  simp [frobSeries, hf0]

lemma frobSeries_skewMul (q n : ℕ) (hq : ∀ a b : K, (a + b) ^ q = a ^ q + b ^ q) (hqpos : 0 < q)
    (f g : ℕ → K) (k : ℕ) :
    frobSeries q n (skewMul q f g) k = skewMul q (frobSeries q n f) (frobSeries q n g) k := by
  unfold frobSeries skewMul
  rw [pow_q_pow_sum q hq hqpos]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (q ^ i) (q ^ n)]

/-- The Lang map `Φ(g) * g⁻¹` on unipotent series modulo `τ^(n+1)`. -/
def langSeries (q n : ℕ) (g : ℕ → K) : ℕ → K :=
  skewMul q (frobSeries q n g) (skewInv q n g)

/-- Right-invariance of `langSeries` under `Φ`-fixed unipotent series. -/
lemma langSeries_mul_fixed (q n : ℕ) (hq : ∀ a b : K, (a + b) ^ q = a ^ q + b ^ q) (hqpos : 0 < q)
    {g h : ℕ → K} (hg0 : g 0 = 1) (hh0 : h 0 = 1)
    (hfix : ∀ i ≤ n, (h i) ^ (q ^ n) = h i) {k : ℕ} (hk : k ≤ n) :
    langSeries q n (skewMul q g h) k = langSeries q n g k := by
  unfold langSeries
  calc
    skewMul q (frobSeries q n (skewMul q g h)) (skewInv q n (skewMul q g h)) k
      = skewMul q (skewMul q (frobSeries q n g) (frobSeries q n h))
          (skewMul q (skewInv q n h) (skewInv q n g)) k :=
        skewMul_congr q (fun i _ => frobSeries_skewMul q n hq hqpos g h i)
          (fun i hi => skewInv_skewMul_eq q n hq hqpos hg0 hh0 (hi.trans hk))
    _ = skewMul q (skewMul q (frobSeries q n g) h)
          (skewMul q (skewInv q n h) (skewInv q n g)) k :=
        skewMul_congr q (fun i hi => skewMul_congr q (fun _ _ => rfl)
          (fun j hj => hfix j ((hj.trans hi).trans hk))) (fun _ _ => rfl)
    _ = skewMul q (frobSeries q n g)
          (skewMul q h (skewMul q (skewInv q n h) (skewInv q n g))) k :=
        skewMul_assoc q hq hqpos _ _ _ k
    _ = skewMul q (frobSeries q n g)
          (skewMul q (skewMul q h (skewInv q n h)) (skewInv q n g)) k :=
        skewMul_congr q (fun _ _ => rfl) (fun j _ => (skewMul_assoc q hq hqpos _ _ _ j).symm)
    _ = skewMul q (frobSeries q n g) (skewMul q skewOne (skewInv q n g)) k :=
        skewMul_congr q (fun _ _ => rfl) fun j hj =>
          skewMul_congr q (fun r hr => skewMul_skewInv q n hq hqpos hh0 ((hr.trans hj).trans hk))
            (fun _ _ => rfl)
    _ = skewMul q (frobSeries q n g) (skewInv q n g) k :=
        skewMul_congr q (fun _ _ => rfl) (fun j _ => skewMul_one_left q _ j)

/-- Left-conjugation formula `langSeries (u * g) = Φ(u) * langSeries g * u⁻¹`. -/
lemma langSeries_mul_left (q n : ℕ) (hq : ∀ a b : K, (a + b) ^ q = a ^ q + b ^ q) (hqpos : 0 < q)
    {u g : ℕ → K} (hu0 : u 0 = 1) (hg0 : g 0 = 1) {k : ℕ} (hk : k ≤ n) :
    langSeries q n (skewMul q u g) k =
      skewMul q (skewMul q (frobSeries q n u) (langSeries q n g)) (skewInv q n u) k := by
  unfold langSeries
  calc
    skewMul q (frobSeries q n (skewMul q u g)) (skewInv q n (skewMul q u g)) k
      = skewMul q (skewMul q (frobSeries q n u) (frobSeries q n g))
          (skewMul q (skewInv q n g) (skewInv q n u)) k :=
        skewMul_congr q (fun i _ => frobSeries_skewMul q n hq hqpos u g i)
          (fun i hi => skewInv_skewMul_eq q n hq hqpos hu0 hg0 (hi.trans hk))
    _ = skewMul q (frobSeries q n u)
          (skewMul q (frobSeries q n g) (skewMul q (skewInv q n g) (skewInv q n u))) k :=
        skewMul_assoc q hq hqpos _ _ _ k
    _ = skewMul q (frobSeries q n u)
          (skewMul q (skewMul q (frobSeries q n g) (skewInv q n g)) (skewInv q n u)) k :=
        skewMul_congr q (fun _ _ => rfl) (fun j _ => (skewMul_assoc q hq hqpos _ _ _ j).symm)
    _ = skewMul q (skewMul q (frobSeries q n u)
          (skewMul q (frobSeries q n g) (skewInv q n g))) (skewInv q n u) k :=
        (skewMul_assoc q hq hqpos _ _ _ k).symm

/-- Elementary unipotent element `1 + t · τ^d` (for `d ≥ 1`). -/
def elemSeries (d : ℕ) (t : K) : ℕ → K :=
  fun i => if i = 0 then 1 else if i = d then t else 0

lemma elemSeries_zero {d : ℕ} (t : K) : elemSeries d t 0 = 1 := by
  simp [elemSeries]

lemma frobSeries_elemSeries (q n : ℕ) (hqpos : 0 < q) {d : ℕ} (t : K) (i : ℕ) :
    frobSeries q n (elemSeries d t) i = elemSeries d (t ^ (q ^ n)) i := by
  unfold frobSeries elemSeries
  split_ifs
  · exact one_pow _
  · rfl
  · exact zero_pow (pow_ne_zero n hqpos.ne')

lemma skewMul_elemSeries_elemSeries (q : ℕ) (hqpos : 0 < q) {d : ℕ} (hd : 0 < d) (a b : K)
    {i : ℕ} (hi : i < 2 * d) :
    skewMul q (elemSeries d a) (elemSeries d b) i = elemSeries d (a + b) i := by
  unfold skewMul elemSeries
  by_cases hi0 : i = 0
  · subst hi0; simp
  · by_cases hid : i = d
    · rw [hid]
      rw [sum_range_eq_add_two (Nat.zero_le d) le_rfl hd.ne]
      · simp [hd.ne', add_comm]
      · intro j _ hj0 hjd
        simp [hj0, hjd]
    · simp only [hi0, ↓reduceIte, hid]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hji : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      by_cases hj0 : j = 0
      · rw [hj0]
        simp [hi0, hid]
      · by_cases hjd : j = d
        · rw [hjd]
          have hsub0 : i - d ≠ 0 := by omega
          have hsubd : i - d ≠ d := by omega
          simp [hsub0, hsubd, zero_pow (pow_ne_zero d hqpos.ne')]
        · simp [hj0, hjd]

lemma skewInv_elemSeries (q n : ℕ) (hq : ∀ a b : K, (a + b) ^ q = a ^ q + b ^ q) (hqpos : 0 < q)
    {d : ℕ} (hd : 0 < d) (h2d : n < 2 * d) (t : K) {i : ℕ} (hi : i ≤ n) :
    skewInv q n (elemSeries d t) i = elemSeries d (-t) i := by
  symm
  refine skewInv_unique q n hq hqpos (elemSeries_zero t) (fun j hj => ?_) hi
  rw [skewMul_elemSeries_elemSeries q hqpos hd t (-t) (by omega), add_neg_cancel]
  unfold elemSeries skewOne
  split_ifs <;> rfl

/-- Left multiplication by `1 + a τ^n` adds `a` to the degree-`n` coefficient. -/
lemma skewMul_elemSeries_top_left (q n : ℕ) (hn : 0 < n) (a : K)
    {w : ℕ → K} (hw0 : w 0 = 1) :
    skewMul q (elemSeries n a) w n = w n + a := by
  unfold skewMul elemSeries
  rw [sum_range_eq_add_two (Nat.zero_le n) le_rfl hn.ne]
  · simp [hn.ne', hw0]
  · intro j _ hj0 hjn
    simp [hj0, hjn]

/-- Right multiplication by `1 + b τ^n` adds `b` to the degree-`n` coefficient. -/
lemma skewMul_elemSeries_top_right (q n : ℕ) (hn : 0 < n) (hqpos : 0 < q) (b : K)
    {w : ℕ → K} (hw0 : w 0 = 1) :
    skewMul q w (elemSeries n b) n = w n + b := by
  unfold skewMul elemSeries
  rw [sum_range_eq_add_two (Nat.zero_le n) le_rfl hn.ne]
  · simp [hn.ne', hw0, add_comm]
  · intro j hjn' hj0 hjn
    have hsub0 : n - j ≠ 0 := by omega
    have hsubn : n - j ≠ n := by omega
    simp [hsub0, hsubn, zero_pow (pow_ne_zero j hqpos.ne')]

/-- Central shift: multiplying on the left by `1 + t τ^n` shifts `langSeries` at `n` by `t^(q^n) - t`. -/
lemma langSeries_central_shift (q n : ℕ) (hn : 0 < n)
    (hq : ∀ a b : K, (a + b) ^ q = a ^ q + b ^ q) (hqpos : 0 < q)
    (t : K) {g : ℕ → K} (hg0 : g 0 = 1) :
    langSeries q n (skewMul q (elemSeries n t) g) n = langSeries q n g n + (t ^ (q ^ n) - t) := by
  rw [langSeries_mul_left q n hq hqpos (elemSeries_zero t) hg0 le_rfl]
  have hw0 : langSeries q n g 0 = 1 := by
    unfold langSeries
    exact skewMul_zero_coeff q _ _ (frobSeries_zero_coeff q n hg0) (skewInv_zero q n hqpos g)
  have h1 : skewMul q (skewMul q (frobSeries q n (elemSeries n t)) (langSeries q n g))
      (skewInv q n (elemSeries n t)) n =
      skewMul q (skewMul q (elemSeries n (t ^ (q ^ n))) (langSeries q n g))
        (elemSeries n (-t)) n :=
    skewMul_congr q
      (fun i _ => skewMul_congr q (fun j _ => frobSeries_elemSeries q n hqpos t j) (fun _ _ => rfl))
      (fun i hi => skewInv_elemSeries q n hq hqpos hn (by omega) t hi)
  rw [h1]
  have hmid0 : skewMul q (elemSeries n (t ^ (q ^ n))) (langSeries q n g) 0 = 1 :=
    skewMul_zero_coeff q _ _ (elemSeries_zero _) hw0
  rw [skewMul_elemSeries_top_right q n hn hqpos (-t) hmid0,
    skewMul_elemSeries_top_left q n hn (t ^ (q ^ n)) hw0]
  ring

/-- Vanishing up to level `k`: `f 0 = 1` and `f i = 0` for `0 < i < k`. -/
def VanishesBelow (k : ℕ) (f : ℕ → K) : Prop :=
  f 0 = 1 ∧ ∀ i, 0 < i → i < k → f i = 0

lemma vanishesBelow_skewMul (q k : ℕ) {f g : ℕ → K}
    (hf : VanishesBelow k f) (hg : VanishesBelow k g) :
    VanishesBelow k (skewMul q f g) := by
  refine ⟨skewMul_zero_coeff q f g hf.1 hg.1, fun i hi0 hik => ?_⟩
  unfold skewMul
  refine Finset.sum_eq_zero fun j hj => ?_
  have hji : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  by_cases hj0 : j = 0
  · subst hj0
    simp [hg.2 i hi0 hik]
  · rw [hf.2 j (Nat.pos_of_ne_zero hj0) (by omega), zero_mul]

lemma vanishesBelow_frobSeries (q n k : ℕ) (hqpos : 0 < q) {f : ℕ → K}
    (hf : VanishesBelow k f) :
    VanishesBelow k (frobSeries q n f) := by
  refine ⟨frobSeries_zero_coeff q n hf.1, fun i hi0 hik => ?_⟩
  unfold frobSeries
  rw [hf.2 i hi0 hik, zero_pow (pow_ne_zero n hqpos.ne')]

lemma vanishesBelow_skewPow_negPos (q k : ℕ) {f : ℕ → K}
    (hf : VanishesBelow k f) :
    ∀ j i, 0 < i → i < k → skewPow q (negPos f) j i = 0
  | 0, i, hi0, _ => by simp [skewPow, hi0.ne']
  | j + 1, i, hi0, hik => by
    change skewMul q (negPos f) (skewPow q (negPos f) j) i = 0
    unfold skewMul
    refine Finset.sum_eq_zero fun r hr => ?_
    have hri : r ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    by_cases hr0 : r = 0
    · subst hr0; simp [negPos]
    · have hne : negPos f r = 0 := by
        simp [negPos, hr0, hf.2 r (Nat.pos_of_ne_zero hr0) (by omega)]
      rw [hne, zero_mul]

lemma vanishesBelow_skewInv (q n k : ℕ) (hqpos : 0 < q) {f : ℕ → K}
    (hf : VanishesBelow k f) :
    VanishesBelow k (skewInv q n f) := by
  refine ⟨skewInv_zero q n hqpos f, fun i hi0 hik => ?_⟩
  unfold skewInv
  exact Finset.sum_eq_zero fun j _ => vanishesBelow_skewPow_negPos q k hf j i hi0 hik

lemma skewInv_at_level (q n k : ℕ) (hq : ∀ a b : K, (a + b) ^ q = a ^ q + b ^ q) (hqpos : 0 < q)
    (hk0 : 0 < k) (hkn : k ≤ n) {f : ℕ → K} (hf : VanishesBelow k f) :
    skewInv q n f k = -f k := by
  have hmul := skewMul_skewInv q n hq hqpos hf.1 hkn
  have hinv := vanishesBelow_skewInv q n k hqpos hf
  unfold skewMul skewOne at hmul
  rw [if_neg hk0.ne'] at hmul
  rw [sum_range_eq_add_two (Nat.zero_le k) le_rfl hk0.ne] at hmul
  · simp only [hf.1, hinv.1, Nat.sub_zero, Nat.sub_self, pow_zero, pow_one, one_mul, one_pow,
      mul_one] at hmul
    exact eq_neg_of_add_eq_zero_left hmul
  · intro i hile hi0 hik
    rw [hf.2 i (Nat.pos_of_ne_zero hi0) (by omega), zero_mul]

lemma langSeries_at_level (q n k : ℕ) (hq : ∀ a b : K, (a + b) ^ q = a ^ q + b ^ q) (hqpos : 0 < q)
    (hk0 : 0 < k) (hkn : k ≤ n) {g : ℕ → K} (hg : VanishesBelow k g) :
    langSeries q n g k = (g k) ^ (q ^ n) - g k := by
  unfold langSeries skewMul
  have hfrob := vanishesBelow_frobSeries q n k hqpos hg
  have hinv := vanishesBelow_skewInv q n k hqpos hg
  rw [sum_range_eq_add_two (Nat.zero_le k) le_rfl hk0.ne]
  · simp only [hfrob.1, hinv.1, Nat.sub_zero, Nat.sub_self, pow_zero, pow_one, one_mul, one_pow,
      mul_one]
    rw [skewInv_at_level q n k hq hqpos hk0 hkn hg]
    unfold frobSeries
    ring
  · intro i hile hi0 hik
    rw [hfrob.2 i (Nat.pos_of_ne_zero hi0) (by omega), zero_mul]

lemma skewMul_elemSeries_left_at_top (q n k : ℕ)
    (hk0 : 0 < k) (h2k : 2 * k < n) (a : K) (w : ℕ → K) :
    skewMul q (elemSeries (n - k) a) w n = w n + a * (w k) ^ (q ^ (n - k)) := by
  unfold skewMul elemSeries
  have hne : (0 : ℕ) ≠ n - k := by omega
  rw [sum_range_eq_add_two (Nat.zero_le n) (Nat.sub_le n k) hne]
  · have hsub : n - (n - k) = k := by omega
    simp [hne.symm, hsub]
  · intro i _ hi0 hink
    simp [hi0, hink]

lemma skewMul_elemSeries_left_at_k (q n k : ℕ)
    (h2k : 2 * k < n) (a : K) (w : ℕ → K) :
    skewMul q (elemSeries (n - k) a) w k = w k := by
  unfold skewMul elemSeries
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i hi hi0
    have hile : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hne : i ≠ n - k := by omega
    simp [hi0, hne]
  · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos k)) h0

lemma skewMul_elemSeries_right_at_top (q n k : ℕ) (hqpos : 0 < q)
    (h2k : 2 * k < n) (b : K) (w : ℕ → K) :
    skewMul q w (elemSeries (n - k) b) n = w n + w k * b ^ (q ^ k) := by
  unfold skewMul elemSeries
  have hkn : k ≠ n := by omega
  rw [sum_range_eq_add_two (by omega) le_rfl hkn]
  · have hnk0 : n - k ≠ 0 := by omega
    simp [hnk0, add_comm]
  · intro i hile hik hin
    have hsub0 : n - i ≠ 0 := by omega
    have hsubnk : n - i ≠ n - k := by omega
    simp [hsub0, hsubnk, zero_pow (pow_ne_zero i hqpos.ne')]

/-- Step-`k` left-translation formula for `g ∈ U_{n, k}` (`1 ≤ k`, `2k < n`). -/
lemma langSeries_step_shift (q n k : ℕ) (hq : ∀ a b : K, (a + b) ^ q = a ^ q + b ^ q)
    (hqpos : 0 < q) (hk0 : 0 < k) (h2k : 2 * k < n) (t : K) {g : ℕ → K}
    (hg : VanishesBelow k g) :
    langSeries q n (skewMul q (elemSeries (n - k) t) g) n =
      langSeries q n g n +
        t ^ (q ^ n) * ((g k) ^ (q ^ n) - g k) ^ (q ^ (n - k)) -
        ((g k) ^ (q ^ n) - g k) * t ^ (q ^ k) := by
  have hwk : langSeries q n g k = (g k) ^ (q ^ n) - g k :=
    langSeries_at_level q n k hq hqpos hk0 (by omega) hg
  rw [langSeries_mul_left q n hq hqpos (elemSeries_zero t) hg.1 le_rfl]
  have h1 : skewMul q (skewMul q (frobSeries q n (elemSeries (n - k) t)) (langSeries q n g))
      (skewInv q n (elemSeries (n - k) t)) n =
      skewMul q (skewMul q (elemSeries (n - k) (t ^ (q ^ n))) (langSeries q n g))
        (elemSeries (n - k) (-t)) n :=
    skewMul_congr q
      (fun i _ => skewMul_congr q (fun j _ => frobSeries_elemSeries q n hqpos t j) (fun _ _ => rfl))
      (fun i hi => skewInv_elemSeries q n hq hqpos (by omega) (by omega) t hi)
  rw [h1]
  rw [skewMul_elemSeries_right_at_top q n k hqpos h2k (-t),
    skewMul_elemSeries_left_at_top q n k hk0 h2k (t ^ (q ^ n)),
    skewMul_elemSeries_left_at_k q n k h2k (t ^ (q ^ n)) (langSeries q n g),
    hwk, pow_q_pow_neg q hq hqpos]
  ring

/-- Base case: if `2 * m0 > n` and `g ∈ U_{n, m0}`, then `langSeries q n g n = (g n)^(q^n) - g n`. -/
lemma langSeries_high_level (q n m0 : ℕ) (hq : ∀ a b : K, (a + b) ^ q = a ^ q + b ^ q)
    (hqpos : 0 < q) (hn : 0 < n) (hm0 : n < 2 * m0) {g : ℕ → K}
    (hg : VanishesBelow m0 g) :
    langSeries q n g n = (g n) ^ (q ^ n) - g n := by
  have hinv_eq : ∀ i ≤ n, skewInv q n g i = if i = 0 then 1 else -g i := by
    intro i hi
    symm
    refine skewInv_unique q n hq hqpos (g := fun r => if r = 0 then 1 else -g r) hg.1
      (fun j hj => ?_) hi
    by_cases hj0 : j = 0
    · subst hj0; simp [skewMul, skewOne, hg.1]
    · unfold skewMul skewOne
      rw [if_neg hj0]
      rw [sum_range_eq_add_two (Nat.zero_le j) le_rfl (Ne.symm hj0)]
      · simp [hj0, hg.1]
      · intro r hrle hr0 hrj
        by_cases hrm : r < m0
        · rw [hg.2 r (Nat.pos_of_ne_zero hr0) hrm, zero_mul]
        · have hsub : j - r < m0 := by omega
          have hsub0 : 0 < j - r := by omega
          dsimp only
          rw [if_neg hsub0.ne', hg.2 (j - r) hsub0 hsub, neg_zero,
            zero_pow (pow_ne_zero r hqpos.ne'), mul_zero]
  unfold langSeries
  rw [skewMul_congr q (fun _ _ => rfl) hinv_eq]
  unfold skewMul
  rw [sum_range_eq_add_two (Nat.zero_le n) le_rfl hn.ne]
  · simp [hn.ne', frobSeries, hg.1]
    ring
  · intro r hrle hr0 hrn
    by_cases hrm : r < m0
    · have hf := vanishesBelow_frobSeries q n m0 hqpos hg
      rw [hf.2 r (Nat.pos_of_ne_zero hr0) hrm, zero_mul]
    · have hsub : n - r < m0 := by omega
      have hsub0 : 0 < n - r := by omega
      dsimp only
      rw [if_neg hsub0.ne', hg.2 (n - r) hsub0 hsub, neg_zero,
        zero_pow (pow_ne_zero r hqpos.ne'), mul_zero]

/-- Trace-commutativity identity for any `q`-Frobenius-invariant additive map `tr`. -/
lemma trace_skewMul_comm {A : Type*} [AddCommMonoid A]
    (q n : ℕ) (tr : K →+ A) (htr : ∀ x : K, tr (x ^ q) = tr x)
    (c : K) (hc : c ^ q = c) (u v : ℕ → K) :
    tr (c * skewMul q u v n) = tr (c * skewMul q (frobSeries q n v) u n) := by
  have htr_pow : ∀ r : ℕ, ∀ x : K, tr (x ^ (q ^ r)) = tr x := by
    intro r
    induction r with
    | zero => intro x; simp
    | succ r ih =>
      intro x
      rw [pow_succ, pow_mul, htr, ih]
  have hc_pow : ∀ r : ℕ, c ^ (q ^ r) = c := by
    intro r
    induction r with
    | zero => simp
    | succ r ih => rw [pow_succ, pow_mul, ih, hc]
  unfold skewMul frobSeries
  rw [Finset.mul_sum, Finset.mul_sum, map_sum, map_sum]
  rw [← Finset.sum_range_reflect (fun i => tr (c * (v i ^ (q ^ n) * u (n - i) ^ (q ^ i)))) (n + 1)]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hidx : n + 1 - 1 - i = n - i := by omega
  have hsub : n - (n - i) = i := by omega
  rw [hidx, hsub]
  rw [← htr_pow (n - i) (c * (u i * v (n - i) ^ (q ^ i)))]
  rw [mul_pow, mul_pow, hc_pow (n - i), ← pow_mul, ← pow_add]
  have hexp : i + (n - i) = n := by omega
  rw [hexp]
  congr 1
  ring

/-- For `c^q = c`, `tr (c * langSeries q n g n) = 0`. -/
lemma trace_langSeries_eq_zero {A : Type*} [AddCommMonoid A]
    (q n : ℕ) (hn : 0 < n) (hq : ∀ a b : K, (a + b) ^ q = a ^ q + b ^ q) (hqpos : 0 < q)
    (tr : K →+ A) (htr : ∀ x : K, tr (x ^ q) = tr x)
    (c : K) (hc : c ^ q = c) {g : ℕ → K} (hg0 : g 0 = 1) :
    tr (c * langSeries q n g n) = 0 := by
  unfold langSeries
  rw [← trace_skewMul_comm q n tr htr c hc (skewInv q n g) g]
  rw [skewInv_skewMul q n hq hqpos hg0 le_rfl]
  simp [skewOne, hn.ne']

end SkewAlgebra

section LangTopBridge

variable {K : Type*} [Field K]

/-- Embed a tuple `x : Fin n → K` into a unipotent series `1 + x_0 τ + ... + x_{n-1} τ^n`. -/
def tupleToSeries {n : ℕ} (x : Fin n → K) : ℕ → K :=
  fun i => if i = 0 then 1 else if hi : 0 < i ∧ i ≤ n then x ⟨i - 1, by omega⟩ else 0

lemma tupleToSeries_zero {n : ℕ} (x : Fin n → K) : tupleToSeries x 0 = 1 := by
  simp [tupleToSeries]

lemma tupleToSeries_succ {n : ℕ} (x : Fin n → K) (j : Fin n) :
    tupleToSeries x (j.1 + 1) = x j := by
  have hj : 0 < j.1 + 1 ∧ j.1 + 1 ≤ n := ⟨Nat.succ_pos _, j.2⟩
  simp [tupleToSeries, hj]

/-- Extract the coordinates `(f 1, ..., f n)` of a series `f`. -/
def seriesToTuple (n : ℕ) (f : ℕ → K) : Fin n → K :=
  fun j => f (j.1 + 1)

lemma seriesToTuple_tupleToSeries {n : ℕ} (x : Fin n → K) :
    seriesToTuple n (tupleToSeries x) = x := by
  funext j
  exact tupleToSeries_succ x j

lemma tupleToSeries_seriesToTuple {n : ℕ} {f : ℕ → K} (hf0 : f 0 = 1) {i : ℕ} (hi : i ≤ n) :
    tupleToSeries (seriesToTuple n f) i = f i := by
  by_cases hi0 : i = 0
  · subst hi0; simp [tupleToSeries, hf0]
  · have hpos : 0 < i ∧ i ≤ n := ⟨Nat.pos_of_ne_zero hi0, hi⟩
    have hsub : i - 1 + 1 = i := by omega
    simp [tupleToSeries, hi0, hpos, seriesToTuple, hsub]

/-- `langTop q x` equals `langSeries q n (tupleToSeries x) n`. -/
lemma langTop_eq_langSeries (q : ℕ) (hq : ∀ a b : K, (a + b) ^ q = a ^ q + b ^ q) (hqpos : 0 < q)
    {n : ℕ} (x : Fin n → K) :
    langTop q x = langSeries q n (tupleToSeries x) n := by
  unfold langTop langSeries skewInv
  rw [skewMul_sum_right q hq hqpos]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine skewMul_congr q ?_ ?_
  · intro i _
    unfold frobSeries tupleToSeries
    by_cases hi0 : i = 0
    · subst hi0; simp
    · simp [hi0]
  · intro i _
    have hfun : (fun r => -(if hi : 0 < r ∧ r ≤ n then x ⟨r - 1, by omega⟩ else 0)) =
        negPos (tupleToSeries x) := by
      funext r
      unfold negPos tupleToSeries
      by_cases hr0 : r = 0
      · subst hr0; simp
      · simp [hr0]
    rw [hfun]

end LangTopBridge

section FiniteFieldHelpers

lemma add_pow_p_pow {K : Type*} [CommRing K] {p : ℕ} [Fact p.Prime] [CharP K p] :
    ∀ (s : ℕ) (a b : K), (a + b) ^ (p ^ s) = a ^ (p ^ s) + b ^ (p ^ s)
  | 0, a, b => by simp
  | s + 1, a, b => by
    rw [pow_succ, pow_mul, pow_mul, pow_mul, add_pow_p_pow s a b]
    simpa [frobenius_def] using (frobenius K p).map_add (a ^ (p ^ s)) (b ^ (p ^ s))

/-- Primality of `n`: if `α^(q^n) = α` and `α^q ≠ α`, then `α^(q^r) ≠ α` for `0 < r < n`. -/
lemma pow_q_ne_of_prime {K : Type*} [CommRing K] {q n r : ℕ} (hn : n.Prime)
    (hr0 : 0 < r) (hrn : r < n) {α : K} (hE : α ^ (q ^ n) = α) (hF : α ^ q ≠ α) :
    α ^ (q ^ r) ≠ α := by
  intro hEq
  have hpow : ∀ t a : ℕ, α ^ (q ^ t) = α → α ^ (q ^ (t * a)) = α := by
    intro t a ht
    induction a with
    | zero => simp
    | succ a ih =>
      rw [Nat.mul_succ, pow_add, pow_mul, ih, ht]
  have hcop : Nat.Coprime r n := (hn.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hr0 hrn)).symm
  have hex : ∃ u v : ℕ, r * u = n * v + 1 := by
    have : NeZero n := ⟨hn.ne_zero⟩
    have : Fact (1 < n) := ⟨hn.one_lt⟩
    have hinv : IsUnit (r : ZMod n) := (ZMod.isUnit_iff_coprime r n).mpr hcop
    let u := (hinv.unit⁻¹ : (ZMod n)ˣ).val.val
    have hu_mod : ((r * u : ℕ) : ZMod n) = 1 := by
      push_cast
      have hcast : (u : ZMod n) = ((hinv.unit⁻¹ : (ZMod n)ˣ) : ZMod n) := by
        dsimp only [u]
        exact ZMod.natCast_zmod_val _
      rw [hcast]
      have h1 : (hinv.unit : ZMod n) * ((hinv.unit⁻¹ : (ZMod n)ˣ) : ZMod n) = 1 := by
        exact_mod_cast Units.mul_inv hinv.unit
      exact h1
    have hmod : (r * u) % n = 1 := by
      have h1 : ((r * u : ℕ) : ZMod n).val = (1 : ZMod n).val := congrArg ZMod.val hu_mod
      rw [ZMod.val_natCast, ZMod.val_one] at h1
      exact h1
    refine ⟨u, (r * u) / n, ?_⟩
    have hdiv := Nat.div_add_mod (r * u) n
    omega
  rcases hex with ⟨u, v, huv⟩
  have h1 : α ^ (q ^ (r * u)) = α := hpow r u hEq
  have h2 : α ^ (q ^ (n * v + 1)) = α ^ q := by
    rw [pow_succ, pow_mul, hpow n v hE]
  rw [huv, h2] at h1
  exact hF h1

/-- Divisibility `a - 1 ∣ a ^ m - 1` in `ℕ`. -/
lemma nat_sub_one_dvd_pow_sub_one (a m : ℕ) (ha : 1 ≤ a) :
    a - 1 ∣ a ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : a ^ (m + 1) - 1 = (a ^ m - 1) * a + (a - 1) := by
      have hm1 : 1 ≤ a ^ m := Nat.one_le_pow m a ha
      zify [hm1, ha, Nat.one_le_pow (m + 1) a ha]
      ring
    rw [h1]
    exact dvd_add (dvd_mul_of_dvd_left ih a) dvd_rfl

/-- In a finite field of order `p^N`, for any `d ∣ N` (`0 < d`), the set `{c | c^(p^d) = c}` has card `p^d`. -/
lemma card_fixed_pow_prime_pow {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {p N d : ℕ} (hp : p.Prime) (hcard : Fintype.card K = p ^ N)
    (hd0 : 0 < d) (hdN : d ∣ N) :
    (Finset.univ.filter (fun c : K => c ^ (p ^ d) = c)).card = p ^ d := by
  have hpd1 : 1 < p ^ d := one_lt_pow₀ hp.one_lt hd0.ne'
  have hpN1 : 1 < p ^ N := by
    rcases hdN with ⟨r, rfl⟩
    have hr0 : 0 < r := by
      by_contra hr
      have hr0' : r = 0 := by omega
      subst hr0'
      have hle : 2 ≤ Fintype.card K := Fintype.one_lt_card
      rw [hcard] at hle
      simp at hle
    exact one_lt_pow₀ hp.one_lt (mul_ne_zero hd0.ne' hr0.ne')
  have hzero_mem : (0 : K) ∈ Finset.univ.filter (fun c : K => c ^ (p ^ d) = c) := by
    simp [zero_pow (pow_ne_zero d hp.ne_zero)]
  have hcard_units : Fintype.card Kˣ = p ^ N - 1 := by
    rw [Fintype.card_units, hcard]
  have hdvd : p ^ d - 1 ∣ p ^ N - 1 := by
    rcases hdN with ⟨r, rfl⟩
    rw [pow_mul]
    exact nat_sub_one_dvd_pow_sub_one (p ^ d) r (le_of_lt hpd1)
  rcases hdvd with ⟨Q, hQ⟩
  have hQpos : 0 < Q := by
    by_contra hQ0
    have hQ0' : Q = 0 := by omega
    rw [hQ0', mul_zero] at hQ
    omega
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hord : orderOf g = p ^ N - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcard_units]
  have hunits_card :
      (Finset.univ.filter (fun u : Kˣ => u ^ (p ^ d - 1) = 1)).card = p ^ d - 1 := by
    have hfin : (Finset.univ : Finset (Fin (p ^ d - 1))).card = p ^ d - 1 := Finset.card_fin _
    conv_rhs => rw [← hfin]
    symm
    refine Finset.card_bij (fun j _ => g ^ (j.1 * Q)) ?_ ?_ ?_
    · intro j _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← pow_mul, mul_assoc, mul_comm Q, ← hQ, ← hord, mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]
    · intro j₁ _ j₂ _ heq
      have hmod : j₁.1 * Q % orderOf g = j₂.1 * Q % orderOf g := by
        have h1 : g ^ (j₁.1 * Q) = g ^ (j₂.1 * Q) := heq
        rwa [pow_eq_pow_iff_modEq] at h1
      have hlt1 : j₁.1 * Q < orderOf g := by
        rw [hord, hQ]
        exact Nat.mul_lt_mul_of_pos_right j₁.2 hQpos
      have hlt2 : j₂.1 * Q < orderOf g := by
        rw [hord, hQ]
        exact Nat.mul_lt_mul_of_pos_right j₂.2 hQpos
      rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right hQpos hmod)
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      have hmem : u ∈ Subgroup.zpowers g := hg u
      rcases hmem with ⟨z, rfl⟩
      dsimp only at hu ⊢
      have hord_pos : 0 < orderOf g := by omega
      let r : ℕ := (z % (orderOf g : ℤ)).toNat
      have hr_lt : r < orderOf g := by
        have h1 : 0 ≤ z % (orderOf g : ℤ) := Int.emod_nonneg z (by omega)
        have h2 : z % (orderOf g : ℤ) < (orderOf g : ℤ) := Int.emod_lt_of_pos z (by omega)
        omega
      have hzg : g ^ z = g ^ r := by
        rw [← zpow_natCast, zpow_eq_zpow_iff_modEq]
        have h1 : 0 ≤ z % (orderOf g : ℤ) := Int.emod_nonneg z (by omega)
        have hr_eq : (r : ℤ) = z % (orderOf g : ℤ) := Int.toNat_of_nonneg h1
        rw [Int.ModEq, hr_eq, Int.emod_emod]
      rw [hzg] at hu ⊢
      rw [← pow_mul, orderOf_dvd_iff_pow_eq_one.symm] at hu
      rw [hord, hQ] at hu
      have hQdvd : Q ∣ r := by
        have hmul_dvd : Q * (p ^ d - 1) ∣ r * (p ^ d - 1) := by
          simpa [mul_comm] using hu
        exact (Nat.mul_dvd_mul_iff_right (by omega : 0 < p ^ d - 1)).mp hmul_dvd
      rcases hQdvd with ⟨j, hj⟩
      have hj_lt : j < p ^ d - 1 := by
        rw [hord, hQ, hj, mul_comm Q j] at hr_lt
        exact Nat.lt_of_mul_lt_mul_right hr_lt
      exact ⟨⟨j, hj_lt⟩, Finset.mem_univ _, by rw [hj, mul_comm]⟩
  -- Relate nonzero elements of `filter` to `Kˣ`.
  have hnonzero_card :
      ((Finset.univ.filter (fun c : K => c ^ (p ^ d) = c)).erase 0).card = p ^ d - 1 := by
    rw [← hunits_card]
    refine Finset.card_bij (fun c hc => Units.mk0 c (Finset.ne_of_mem_erase hc)) ?_ ?_ ?_
    · intro c hc
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      apply Units.ext
      simp only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]
      have hmul : c ^ (p ^ d - 1) * c = 1 * c := by
        rw [← pow_succ, Nat.sub_add_cancel (le_of_lt hpd1), one_mul, hc.2]
      exact mul_right_cancel₀ hc.1 hmul
    · intro c₁ hc₁ c₂ hc₂ heq
      have h := congrArg Units.val heq
      simpa using h
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      refine ⟨(u : K), ?_, by simp⟩
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨u.ne_zero, ?_⟩
      have h1 : (u : K) ^ (p ^ d - 1) = 1 := by
        simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hu
      calc
        (u : K) ^ (p ^ d) = (u : K) ^ (p ^ d - 1 + 1) := by rw [Nat.sub_add_cancel (le_of_lt hpd1)]
        _ = (u : K) ^ (p ^ d - 1) * (u : K) := pow_succ _ _
        _ = (u : K) := by rw [h1, one_mul]
  have hcard_add := Finset.card_erase_add_one hzero_mem
  rw [hnonzero_card] at hcard_add
  omega

/-- Frobenius `x ↦ x^p` as a `ZMod p`-algebra equivalence on a finite field of char `p`. -/
noncomputable def frobAlgEquiv (K : Type*) [Field K] [Fintype K] {p : ℕ} [Fact p.Prime]
    [Algebra (ZMod p) K] [CharP K p] : K ≃ₐ[ZMod p] K :=
  AlgEquiv.ofBijective
    { toFun := fun x => x ^ p
      map_one' := one_pow p
      map_mul' := fun x y => mul_pow x y p
      map_zero' := zero_pow (Fact.out : p.Prime).ne_zero
      map_add' := fun x y => by
        simpa [frobenius_def] using (frobenius K p).map_add x y
      commutes' := fun r => by
        rw [← map_pow, ZMod.pow_card] }
    ((Finite.injective_iff_bijective (f := (frobenius K p))).mp (frobenius K p).injective)

lemma trace_pow_p {K : Type*} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime]
    [Algebra (ZMod p) K] [CharP K p] (x : K) :
    Algebra.trace (ZMod p) K (x ^ p) = Algebra.trace (ZMod p) K x := by
  let e := frobAlgEquiv K (p := p)
  have he : e x = x ^ p := rfl
  rw [← he]
  unfold Algebra.trace
  change LinearMap.trace (ZMod p) K (Algebra.lmul (ZMod p) K (e x)) =
      LinearMap.trace (ZMod p) K (Algebra.lmul (ZMod p) K x)
  have hconj : Algebra.lmul (ZMod p) K (e x) =
      e.toLinearEquiv.conj (Algebra.lmul (ZMod p) K x) := by
    ext y
    change e x * y = e (x * e.symm y)
    rw [map_mul, AlgEquiv.apply_symm_apply]
  rw [hconj, LinearMap.trace_conj']

lemma trace_pow_p_pow {K : Type*} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime]
    [Algebra (ZMod p) K] [CharP K p] :
    ∀ (r : ℕ) (x : K), Algebra.trace (ZMod p) K (x ^ (p ^ r)) = Algebra.trace (ZMod p) K x
  | 0, x => by simp
  | r + 1, x => by
    rw [pow_succ, pow_mul, trace_pow_p, trace_pow_p_pow r x]

lemma exists_trace_ne_zero {K : Type*} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime]
    [Algebra (ZMod p) K] :
    ∃ y : K, Algebra.trace (ZMod p) K y ≠ 0 := by
  obtain ⟨y, hy⟩ := Algebra.trace_surjective (ZMod p) K 1
  exact ⟨y, by rw [hy]; exact one_ne_zero⟩

end FiniteFieldHelpers

section CharacterSums

/-- Canonical primitive `p`-th root of unity in `ℂ`. -/
noncomputable def zetaP (p : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))

lemma zetaP_pow_p (p : ℕ) (hp : p ≠ 0) : zetaP p ^ p = 1 := by
  unfold zetaP
  rw [← Complex.exp_nat_mul]
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  have hmul : (p : ℂ) * (2 * Real.pi * Complex.I / (p : ℂ)) = 2 * Real.pi * Complex.I := by
    field_simp [hpC]
  rw [hmul, Complex.exp_two_pi_mul_I]

lemma zetaP_pow_mod (p : ℕ) (hp : p ≠ 0) (k : ℕ) : zetaP p ^ (k % p) = zetaP p ^ k := by
  have h := Nat.div_add_mod k p
  conv_rhs => rw [← h]
  rw [pow_add, pow_mul, zetaP_pow_p p hp, one_pow, one_mul]

lemma zetaP_pow_ne_one {p k : ℕ} (hk0 : 0 < k) (hkp : k < p) : zetaP p ^ k ≠ 1 := by
  unfold zetaP
  rw [← Complex.exp_nat_mul]
  intro h
  rw [Complex.exp_eq_one_iff] at h
  rcases h with ⟨n, hn⟩
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  have hrat : (k : ℂ) = (n : ℂ) * (p : ℂ) := by
    have hmul : (k : ℂ) * (2 * Real.pi * Complex.I) = (n : ℂ) * (2 * Real.pi * Complex.I) * (p : ℂ) := by
      have h1 := congrArg (fun z => z * (p : ℂ)) hn
      have h2 : (k : ℂ) * (2 * Real.pi * Complex.I / (p : ℂ)) * (p : ℂ) =
          (k : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [hp0]
      rw [h2] at h1
      exact h1
    have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hpi) hI
    have hmul' : (k : ℂ) * (2 * Real.pi * Complex.I) = ((n : ℂ) * (p : ℂ)) * (2 * Real.pi * Complex.I) := by
      linear_combination hmul
    exact mul_right_cancel₀ h2piI hmul'
  have hint : (k : ℤ) = n * (p : ℤ) := by
    exact_mod_cast hrat
  have hn_pos : 0 < n := by
    by_contra hnle
    have h1 : n * (p : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
    omega
  have hge : (p : ℤ) ≤ n * (p : ℤ) := by nlinarith
  omega

/-- Standard additive character `z ↦ exp(2πi Tr_{K/F_p}(z) / p)` on a finite field `K`. -/
noncomputable def psi {K : Type*} [Field K] [Fintype K] (p : ℕ) [Algebra (ZMod p) K] (z : K) : ℂ :=
  zetaP p ^ (Algebra.trace (ZMod p) K z).val

lemma psi_zero {K : Type*} [Field K] [Fintype K] (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K] :
    psi p (0 : K) = 1 := by
  unfold psi
  simp

lemma psi_add {K : Type*} [Field K] [Fintype K] (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]
    (x y : K) :
    psi p (x + y) = psi p x * psi p y := by
  unfold psi
  rw [map_add, ZMod.val_add, zetaP_pow_mod p (Fact.out : p.Prime).ne_zero, pow_add]

lemma psi_pow_p_pow {K : Type*} [Field K] [Fintype K] (p : ℕ) [Fact p.Prime]
    [Algebra (ZMod p) K] [CharP K p] (r : ℕ) (x : K) :
    psi p (x ^ (p ^ r)) = psi p x := by
  unfold psi
  rw [trace_pow_p_pow]

lemma sum_psi_mul {K : Type*} [Field K] [Fintype K] [DecidableEq K] (p : ℕ) [Fact p.Prime]
    [Algebra (ZMod p) K] (c : K) :
    ∑ t : K, psi p (c * t) = if c = 0 then (Fintype.card K : ℂ) else 0 := by
  by_cases hc : c = 0
  · subst hc
    simp [psi_zero]
  · rw [if_neg hc]
    obtain ⟨y, hy⟩ := exists_trace_ne_zero (K := K) (p := p)
    have hval_pos : 0 < (Algebra.trace (ZMod p) K y).val := by
      by_contra h0
      have h0' : (Algebra.trace (ZMod p) K y).val = 0 := by omega
      exact hy ((ZMod.val_eq_zero _).mp h0')
    have hval_lt : (Algebra.trace (ZMod p) K y).val < p := ZMod.val_lt _
    have hpsi_ne : psi p y ≠ 1 := zetaP_pow_ne_one hval_pos hval_lt
    have hshift : ∑ t : K, psi p (c * t) = ∑ t : K, psi p (c * (t + y / c)) :=
      (Fintype.sum_equiv (Equiv.addRight (y / c))
        (fun t => psi p (c * (t + y / c))) (fun t => psi p (c * t)) fun _ => rfl).symm
    have hmul_eq : ∑ t : K, psi p (c * (t + y / c)) = psi p y * ∑ t : K, psi p (c * t) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      have h1 : c * (t + y / c) = c * t + y := by
        rw [mul_add, mul_div_cancel₀ y hc]
      rw [h1, psi_add, mul_comm]
    have hfix : (1 - psi p y) * ∑ t : K, psi p (c * t) = 0 := by
      linear_combination hshift + hmul_eq
    have hne : (1 : ℂ) - psi p y ≠ 0 := sub_ne_zero.mpr hpsi_ne.symm
    exact (mul_eq_zero.mp hfix).resolve_left hne

lemma sum_psi_mul_pow {K : Type*} [Field K] [Fintype K] [DecidableEq K] (p : ℕ) [Fact p.Prime]
    [Algebra (ZMod p) K] [CharP K p] (r : ℕ) (c : K) :
    ∑ t : K, psi p (c * t ^ (p ^ r)) = if c = 0 then (Fintype.card K : ℂ) else 0 := by
  have hbij : Function.Bijective (fun t : K => t ^ (p ^ r)) := by
    have hinj : Function.Injective (fun t : K => t ^ (p ^ r)) := by
      let hhom : K →+* K :=
        powQHom p (fun a b => by simpa [frobenius_def] using (frobenius K p).map_add a b)
          (Fact.out : p.Prime).pos r
      change Function.Injective hhom
      exact hhom.injective
    exact (Finite.injective_iff_bijective).mp hinj
  rw [← sum_psi_mul (K := K) p c]
  exact Fintype.sum_equiv (Equiv.ofBijective _ hbij) _ _ fun _ => rfl

end CharacterSums

section PointCountMain

/-- Filtered subset of tuples `Fin n → K` whose first `k - 1` coordinates vanish. -/
noncomputable def Uset {K : Type*} [Field K] [Fintype K] (n k : ℕ) : Finset (Fin n → K) := by
  classical
  exact Finset.univ.filter (fun x => VanishesBelow k (tupleToSeries x))

lemma mem_Uset_iff {K : Type*} [Field K] [Fintype K] {n k : ℕ} {x : Fin n → K} :
    x ∈ Uset n k ↔ VanishesBelow k (tupleToSeries x) := by
  classical
  simp [Uset]

lemma Uset_one_eq_univ {K : Type*} [Field K] [Fintype K] (n : ℕ) :
    Uset (K := K) n 1 = Finset.univ := by
  ext x
  rw [mem_Uset_iff]
  simp only [Finset.mem_univ, iff_true]
  refine ⟨tupleToSeries_zero x, fun i hi0 hi1 => by omega⟩

lemma card_Uset {K : Type*} [Field K] [Fintype K] {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (Uset (K := K) n k).card = (Fintype.card K) ^ (n + 1 - k) := by
  classical
  rw [← Fintype.card_fin (n + 1 - k), ← Fintype.card_fun, ← Fintype.card_coe (Uset (K := K) n k)]
  refine Fintype.card_congr
    { toFun := fun (x : ↥(Uset (K := K) n k)) j => x.1 ⟨j.1 + (k - 1), by omega⟩
      invFun := fun y =>
        ⟨fun i => if hi : i.1 + 1 < k then 0 else y ⟨i.1 - (k - 1), by omega⟩, by
          rw [mem_Uset_iff]
          refine ⟨tupleToSeries_zero _, fun r hr0 hrk => ?_⟩
          have hrle : r ≤ n := by omega
          have hpos : 0 < r ∧ r ≤ n := ⟨hr0, hrle⟩
          simp only [tupleToSeries, hr0.ne', ↓reduceIte, hpos]
          have hlt : r - 1 + 1 < k := by omega
          simp [hlt]⟩
      left_inv := fun x => by
        apply Subtype.ext
        funext i
        dsimp only
        by_cases hi : i.1 + 1 < k
        · rw [dif_pos hi]
          have hv := (mem_Uset_iff.mp x.2).2 (i.1 + 1) (Nat.succ_pos _) hi
          rw [tupleToSeries_succ] at hv
          exact hv.symm
        · rw [dif_neg hi]
          exact congrArg x.1 (Fin.ext (by dsimp only; omega))
      right_inv := fun y => by
        funext j
        dsimp only
        have hnot : ¬ (j.1 + (k - 1) + 1 < k) := by omega
        rw [dif_neg hnot]
        exact congrArg y (Fin.ext (by dsimp only; omega)) }

/-- Left-multiplication by `1 + t τ^d` on tuples `Fin n → K`. -/
def leftShift {K : Type*} [Field K] (q n d : ℕ) (t : K) (x : Fin n → K) : Fin n → K :=
  seriesToTuple n (skewMul q (elemSeries d t) (tupleToSeries x))

lemma leftShift_invol {K : Type*} [Field K] {q n d : ℕ}
    (hq : ∀ a b : K, (a + b) ^ q = a ^ q + b ^ q) (hqpos : 0 < q)
    (hd : 0 < d) (h2d : n < 2 * d) (t : K) (x : Fin n → K) :
    leftShift q n d (-t) (leftShift q n d t x) = x := by
  funext j
  unfold leftShift seriesToTuple
  have hj1 : j.1 + 1 ≤ n := j.2
  have h0 : skewMul q (elemSeries d t) (tupleToSeries x) 0 = 1 :=
    skewMul_zero_coeff q _ _ (elemSeries_zero t) (tupleToSeries_zero x)
  calc
    skewMul q (elemSeries d (-t)) (tupleToSeries (seriesToTuple n
        (skewMul q (elemSeries d t) (tupleToSeries x)))) (j.1 + 1)
      = skewMul q (elemSeries d (-t)) (skewMul q (elemSeries d t) (tupleToSeries x)) (j.1 + 1) :=
        skewMul_congr q (fun _ _ => rfl) (fun i hi => tupleToSeries_seriesToTuple h0 (hi.trans hj1))
    _ = skewMul q (skewMul q (elemSeries d (-t)) (elemSeries d t)) (tupleToSeries x) (j.1 + 1) :=
        (skewMul_assoc q hq hqpos _ _ _ _).symm
    _ = skewMul q skewOne (tupleToSeries x) (j.1 + 1) := by
        refine skewMul_congr q (fun i hi => ?_) (fun _ _ => rfl)
        rw [skewMul_elemSeries_elemSeries q hqpos hd (-t) t (by omega), neg_add_cancel]
        unfold elemSeries skewOne
        split_ifs <;> rfl
    _ = tupleToSeries x (j.1 + 1) := skewMul_one_left q _ _
    _ = x j := tupleToSeries_succ x j

lemma leftShift_mem_Uset {K : Type*} [Field K] [Fintype K] {q n k d : ℕ}
    (hkd : k ≤ d) (t : K) {x : Fin n → K} (hx : x ∈ Uset n k) :
    leftShift q n d t x ∈ Uset n k := by
  rw [mem_Uset_iff] at hx ⊢
  have hel : VanishesBelow k (elemSeries d t) := by
    refine ⟨elemSeries_zero t, fun i hi0 hik => ?_⟩
    unfold elemSeries
    have hne : i ≠ d := by omega
    simp [hi0.ne', hne]
  have hmul := vanishesBelow_skewMul q k hel hx
  refine ⟨tupleToSeries_zero _, fun i hi0 hik => ?_⟩
  by_cases hin : i ≤ n
  · rw [leftShift, tupleToSeries_seriesToTuple hmul.1 hin]
    exact hmul.2 i hi0 hik
  · simp [tupleToSeries, hi0.ne', hin]

/-- Exact character sum over `Uset n k`. -/
noncomputable def charSum {K : Type*} [Field K] [Fintype K] (p q n : ℕ) [Algebra (ZMod p) K]
    (α : K) (k : ℕ) : ℂ :=
  ∑ x ∈ Uset (K := K) n k, psi p (α * langTop q x)

/-- Central shift kills `charSum p q n β 1` whenever `β^(q^n) ≠ β`. -/
lemma charSum_eq_zero_of_not_fixed {K : Type*} [Field K] [Fintype K] [DecidableEq K] {p s n : ℕ}
    [Fact p.Prime] [Algebra (ZMod p) K] [CharP K p] (hn : 0 < n)
    (β : K) (hβ : β ^ ((p ^ s) ^ n) ≠ β) :
    charSum (K := K) p (p ^ s) n β 1 = 0 := by
  set q := p ^ s
  have hq : ∀ a b : K, (a + b) ^ q = a ^ q + b ^ q := add_pow_p_pow s
  have hqpos : 0 < q := pow_pos (Fact.out : p.Prime).pos s
  have hcard_ne : (Fintype.card K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h1 : (Fintype.card K : ℂ) * charSum (K := K) p q n β 1 =
      ∑ t : K, ∑ x ∈ Uset (K := K) n 1, psi p (β * langTop q (leftShift q n n t x)) := by
    rw [← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun t _ => ?_
    unfold charSum
    rw [Uset_one_eq_univ]
    let e : (Fin n → K) ≃ (Fin n → K) :=
      { toFun := leftShift q n n t
        invFun := leftShift q n n (-t)
        left_inv := leftShift_invol hq hqpos hn (by omega) t
        right_inv := fun x => by
          have := leftShift_invol hq hqpos hn (by omega) (-t) x
          simpa using this }
    exact (Fintype.sum_equiv e _ _ fun _ => rfl).symm
  have h2 : ∑ t : K, ∑ x ∈ Uset (K := K) n 1, psi p (β * langTop q (leftShift q n n t x)) =
      charSum (K := K) p q n β 1 * ∑ t : K, psi p ((β - β ^ (q ^ n)) * t ^ (q ^ n)) := by
    rw [Finset.sum_comm]
    unfold charSum
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [langTop_eq_langSeries q hq hqpos, langTop_eq_langSeries q hq hqpos]
    have h0 : skewMul q (elemSeries n t) (tupleToSeries x) 0 = 1 :=
      skewMul_zero_coeff q _ _ (elemSeries_zero t) (tupleToSeries_zero x)
    have hcongr : langSeries q n (tupleToSeries (leftShift q n n t x)) n =
        langSeries q n (skewMul q (elemSeries n t) (tupleToSeries x)) n := by
      unfold langSeries
      refine skewMul_congr q ?_ ?_
      · intro i hi
        unfold frobSeries leftShift
        rw [tupleToSeries_seriesToTuple h0 hi]
      · intro i hi
        symm
        refine skewInv_unique q n hq hqpos (tupleToSeries_zero _) (fun j hj => ?_) hi
        unfold leftShift
        rw [skewMul_congr q (fun r hr => tupleToSeries_seriesToTuple h0 (hr.trans hj)) (fun _ _ => rfl)]
        exact skewMul_skewInv q n hq hqpos h0 hj
    rw [hcongr, langSeries_central_shift q n hn hq hqpos t (tupleToSeries_zero x),
      mul_add, psi_add]
    congr 1
    have hsub : β * (t ^ (q ^ n) - t) = β * t ^ (q ^ n) + -(β * t) := by ring
    rw [hsub, psi_add]
    have hpow_eq : (-(β * t)) ^ (p ^ (s * n)) = -(β ^ (q ^ n) * t ^ (q ^ n)) := by
      have hneg := pow_q_pow_neg q hq hqpos n (β * t)
      have hqn : q ^ n = p ^ (s * n) := (pow_mul p s n).symm
      rw [← hqn, hneg, mul_pow]
    rw [← psi_pow_p_pow p (s * n) (-(β * t)), hpow_eq, ← psi_add]
    congr 1
    ring
  rw [h2] at h1
  have hsum0 : ∑ t : K, psi p ((β - β ^ (q ^ n)) * t ^ (q ^ n)) = 0 := by
    have hrw : (fun t : K => psi p ((β - β ^ (q ^ n)) * t ^ (q ^ n))) =
        fun t : K => psi p ((β - β ^ (q ^ n)) * t ^ (p ^ (s * n))) := by
      funext t; simp [q, pow_mul]
    rw [hrw, sum_psi_mul_pow p (s * n), if_neg (sub_ne_zero.mpr hβ.symm)]
  rw [hsum0, mul_zero] at h1
  exact (mul_eq_zero.mp h1).resolve_left hcard_ne

/-- For `α^q = α`, every term of `charSum` equals `1`, so `charSum = (card K)^n`. -/
lemma charSum_of_fixed_q {K : Type*} [Field K] [Fintype K] {p s n : ℕ}
    [Fact p.Prime] [Algebra (ZMod p) K] [CharP K p] (hn : 0 < n)
    (α : K) (hα : α ^ (p ^ s) = α) :
    charSum (K := K) p (p ^ s) n α 1 = ((Fintype.card K : ℂ) ^ n) := by
  set q := p ^ s
  have hq : ∀ a b : K, (a + b) ^ q = a ^ q + b ^ q := add_pow_p_pow s
  have hqpos : 0 < q := pow_pos (Fact.out : p.Prime).pos s
  unfold charSum
  rw [Uset_one_eq_univ]
  have hterm : ∀ x : Fin n → K, psi p (α * langTop q x) = 1 := by
    intro x
    rw [langTop_eq_langSeries q hq hqpos]
    unfold psi
    have htr0 := trace_langSeries_eq_zero q n hn hq hqpos
      (Algebra.trace (ZMod p) K).toAddMonoidHom
      (fun z => trace_pow_p_pow s z) α hα (tupleToSeries_zero x)
    change Algebra.trace (ZMod p) K (α * langSeries q n (tupleToSeries x) n) = 0 at htr0
    rw [htr0]
    simp
  simp [hterm]

/-- Induction step `k → k + 1` for `charSum` when `α ∈ E \ F`, `1 ≤ k`, `2k < n`. -/
lemma charSum_step {K : Type*} [Field K] [Fintype K] [DecidableEq K] {p s n k : ℕ}
    [Fact p.Prime] [Algebra (ZMod p) K] [CharP K p] (hn : n.Prime)
    (hk0 : 0 < k) (h2k : 2 * k < n)
    (α : K) (hE : α ^ ((p ^ s) ^ n) = α) (hF : α ^ (p ^ s) ≠ α) :
    charSum (K := K) p (p ^ s) n α k =
      ((Finset.univ.filter (fun c : K => c ^ ((p ^ s) ^ n) = c)).card : ℂ) *
        charSum (K := K) p (p ^ s) n α (k + 1) := by
  set q := p ^ s
  have hq : ∀ a b : K, (a + b) ^ q = a ^ q + b ^ q := add_pow_p_pow s
  have hqpos : 0 < q := pow_pos (Fact.out : p.Prime).pos s
  have hcard_ne : (Fintype.card K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hA : (Fintype.card K : ℂ) * charSum (K := K) p q n α k =
      ∑ t : K, ∑ x ∈ Uset (K := K) n k, psi p (α * langTop q (leftShift q n (n - k) t x)) := by
    rw [← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun t _ => ?_
    unfold charSum
    symm
    refine Finset.sum_bij (fun x _ => leftShift q n (n - k) t x) ?_ ?_ ?_ ?_
    · intro x hx
      exact leftShift_mem_Uset (by omega) t hx
    · intro x₁ _ x₂ _ heq
      have h1 := congrArg (leftShift q n (n - k) (-t)) heq
      rw [leftShift_invol hq hqpos (by omega) (by omega),
          leftShift_invol hq hqpos (by omega) (by omega)] at h1
      exact h1
    · intro y hy
      refine ⟨leftShift q n (n - k) (-t) y, leftShift_mem_Uset (by omega) (-t) hy, ?_⟩
      have := leftShift_invol (q := q) (n := n) (d := n - k) hq hqpos (by omega) (by omega) (-t) y
      simpa using this
    · intro _ _; rfl
  have hB : ∑ t : K, ∑ x ∈ Uset (K := K) n k, psi p (α * langTop q (leftShift q n (n - k) t x)) =
      (Fintype.card K : ℂ) *
        ∑ x ∈ (Uset (K := K) n k).filter
            (fun x => (x ⟨k - 1, by omega⟩) ^ (q ^ n) = x ⟨k - 1, by omega⟩),
          psi p (α * langTop q x) := by
    rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hxv : VanishesBelow k (tupleToSeries x) := mem_Uset_iff.mp hx
    set w : K := (x ⟨k - 1, by omega⟩) ^ (q ^ n) - x ⟨k - 1, by omega⟩
    have hgk : tupleToSeries x k = x ⟨k - 1, by omega⟩ := by
      have hk1 : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk1]
      exact tupleToSeries_succ x ⟨k - 1, by omega⟩
    have hinner : ∑ t : K, psi p (α * langTop q (leftShift q n (n - k) t x)) =
        psi p (α * langTop q x) *
          ∑ t : K, psi p ((α - α ^ (q ^ (n - k))) * w ^ (q ^ (n - k)) * t ^ (q ^ n)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [langTop_eq_langSeries q hq hqpos, langTop_eq_langSeries q hq hqpos]
      have h0 : skewMul q (elemSeries (n - k) t) (tupleToSeries x) 0 = 1 :=
        skewMul_zero_coeff q _ _ (elemSeries_zero t) (tupleToSeries_zero x)
      have hcongr : langSeries q n (tupleToSeries (leftShift q n (n - k) t x)) n =
          langSeries q n (skewMul q (elemSeries (n - k) t) (tupleToSeries x)) n := by
        unfold langSeries
        refine skewMul_congr q ?_ ?_
        · intro i hi
          unfold frobSeries leftShift
          rw [tupleToSeries_seriesToTuple h0 hi]
        · intro i hi
          symm
          refine skewInv_unique q n hq hqpos (tupleToSeries_zero _) (fun j hj => ?_) hi
          unfold leftShift
          rw [skewMul_congr q (fun r hr => tupleToSeries_seriesToTuple h0 (hr.trans hj)) (fun _ _ => rfl)]
          exact skewMul_skewInv q n hq hqpos h0 hj
      rw [hcongr, langSeries_step_shift q n k hq hqpos hk0 h2k t hxv, hgk]
      have hsplit : α * (langSeries q n (tupleToSeries x) n +
          t ^ (q ^ n) * w ^ (q ^ (n - k)) - w * t ^ (q ^ k)) =
          α * langSeries q n (tupleToSeries x) n +
            (α * (t ^ (q ^ n) * w ^ (q ^ (n - k))) + -(α * (w * t ^ (q ^ k)))) := by ring
      rw [hsplit, psi_add, psi_add]
      congr 1
      have hpow_eq : (-(α * (w * t ^ (q ^ k)))) ^ (p ^ (s * (n - k))) =
          -(α ^ (q ^ (n - k)) * w ^ (q ^ (n - k)) * t ^ (q ^ n)) := by
        have hneg := pow_q_pow_neg q hq hqpos (n - k) (α * (w * t ^ (q ^ k)))
        have hqnk : q ^ (n - k) = p ^ (s * (n - k)) := (pow_mul p s (n - k)).symm
        have hsub : k + (n - k) = n := by omega
        calc
          (-(α * (w * t ^ (q ^ k)))) ^ (p ^ (s * (n - k)))
            = (-(α * (w * t ^ (q ^ k)))) ^ (q ^ (n - k)) := by rw [← hqnk]
          _ = -((α * (w * t ^ (q ^ k))) ^ (q ^ (n - k))) := hneg
          _ = -(α ^ (q ^ (n - k)) * (w ^ (q ^ (n - k)) * (t ^ (q ^ k)) ^ (q ^ (n - k)))) := by
              rw [mul_pow, mul_pow]
          _ = -(α ^ (q ^ (n - k)) * w ^ (q ^ (n - k)) * t ^ (q ^ n)) := by
              have ht : (t ^ (q ^ k)) ^ (q ^ (n - k)) = t ^ (q ^ n) := by
                rw [← pow_mul, ← pow_add, hsub]
              rw [ht, mul_assoc]
      rw [← psi_pow_p_pow p (s * (n - k)) (-(α * (w * t ^ (q ^ k)))), hpow_eq, ← psi_add]
      congr 1
      ring
    rw [hinner]
    have hsum_t : ∑ t : K, psi p ((α - α ^ (q ^ (n - k))) * w ^ (q ^ (n - k)) * t ^ (q ^ n)) =
        if (x ⟨k - 1, by omega⟩) ^ (q ^ n) = x ⟨k - 1, by omega⟩ then (Fintype.card K : ℂ) else 0 := by
      have hrw : (fun t : K => psi p ((α - α ^ (q ^ (n - k))) * w ^ (q ^ (n - k)) * t ^ (q ^ n))) =
          fun t : K => psi p ((α - α ^ (q ^ (n - k))) * w ^ (q ^ (n - k)) * t ^ (p ^ (s * n))) := by
        funext t; simp [q, pow_mul]
      rw [hrw, sum_psi_mul_pow p (s * n)]
      have hα_ne : α - α ^ (q ^ (n - k)) ≠ 0 :=
        sub_ne_zero.mpr (pow_q_ne_of_prime hn (by omega) (by omega) hE hF).symm
      have hiff : (α - α ^ (q ^ (n - k))) * w ^ (q ^ (n - k)) = 0 ↔
          (x ⟨k - 1, by omega⟩) ^ (q ^ n) = x ⟨k - 1, by omega⟩ := by
        rw [mul_eq_zero, or_iff_right hα_ne, pow_eq_zero_iff (pow_ne_zero _ hqpos.ne'), sub_eq_zero]
      by_cases hw0 : (x ⟨k - 1, by omega⟩) ^ (q ^ n) = x ⟨k - 1, by omega⟩
      · rw [if_pos (hiff.mpr hw0), if_pos hw0]
      · rw [if_neg (mt hiff.mp hw0), if_neg hw0]
    rw [hsum_t]
    split_ifs <;> ring
  have hrestrict : charSum (K := K) p q n α k =
      ∑ x ∈ (Uset (K := K) n k).filter
          (fun x => (x ⟨k - 1, by omega⟩) ^ (q ^ n) = x ⟨k - 1, by omega⟩),
        psi p (α * langTop q x) :=
    mul_left_cancel₀ hcard_ne (hA.trans hB)
  -- Step B: right-factorization bijection `E × Uset n (k + 1) ≃ filter (Uset n k)`.
  rw [hrestrict]
  set Eset : Finset K := Finset.univ.filter (fun c : K => c ^ (q ^ n) = c)
  have hprod : (Eset.card : ℂ) * charSum (K := K) p q n α (k + 1) =
      ∑ p_cy ∈ Eset ×ˢ Uset (K := K) n (k + 1), psi p (α * langTop q p_cy.2) := by
    unfold charSum
    rw [Finset.sum_product]
    dsimp only
    rw [Finset.sum_const, nsmul_eq_mul]
  rw [hprod]
  symm
  refine Finset.sum_bij
    (fun (p_cy : K × (Fin n → K)) _ =>
      seriesToTuple n (skewMul q (tupleToSeries p_cy.2) (elemSeries k p_cy.1)))
    ?_ ?_ ?_ ?_
  · intro ⟨c, y⟩ hcy
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, Eset] at hcy
    rcases hcy with ⟨hcE, hyU⟩
    have hyv : VanishesBelow (k + 1) (tupleToSeries y) := mem_Uset_iff.mp hyU
    have hyv_k : VanishesBelow k (tupleToSeries y) :=
      ⟨hyv.1, fun i hi0 hik => hyv.2 i hi0 (by omega)⟩
    have hel : VanishesBelow k (elemSeries k c) :=
      ⟨elemSeries_zero c, fun i hi0 hik => by simp [elemSeries, hi0.ne', hik.ne]⟩
    have hmulv := vanishesBelow_skewMul q k hyv_k hel
    have hk_val : skewMul q (tupleToSeries y) (elemSeries k c) k = c := by
      unfold skewMul elemSeries
      rw [sum_range_eq_add_two (Nat.zero_le k) le_rfl hk0.ne]
      · simp [hk0.ne', hyv.1, hyv.2 k hk0 (Nat.lt_succ_self k)]
      · intro i hile hi0 hik
        rw [hyv.2 i (Nat.pos_of_ne_zero hi0) (by omega), zero_mul]
    simp only [Finset.mem_filter, mem_Uset_iff]
    refine ⟨⟨tupleToSeries_zero _, fun i hi0 hik => ?_⟩, ?_⟩
    · by_cases hin : i ≤ n
      · rw [tupleToSeries_seriesToTuple hmulv.1 hin]
        exact hmulv.2 i hi0 hik
      · simp [tupleToSeries, hi0.ne', hin]
    · simp only [seriesToTuple]
      have hk1 : k - 1 + 1 = k := by omega
      rw [hk1, hk_val]
      exact hcE
  · intro ⟨c₁, y₁⟩ h₁ ⟨c₂, y₂⟩ h₂ heq
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, Eset] at h₁ h₂
    have hy₁ : VanishesBelow (k + 1) (tupleToSeries y₁) := mem_Uset_iff.mp h₁.2
    have hy₂ : VanishesBelow (k + 1) (tupleToSeries y₂) := mem_Uset_iff.mp h₂.2
    have hk_eq : ∀ (c : K) (y : Fin n → K), VanishesBelow (k + 1) (tupleToSeries y) →
        seriesToTuple n (skewMul q (tupleToSeries y) (elemSeries k c)) ⟨k - 1, by omega⟩ = c := by
      intro c y hy
      simp only [seriesToTuple]
      have hk1 : k - 1 + 1 = k := by omega
      rw [hk1]
      unfold skewMul elemSeries
      rw [sum_range_eq_add_two (Nat.zero_le k) le_rfl hk0.ne]
      · simp [hk0.ne', hy.1, hy.2 k hk0 (Nat.lt_succ_self k)]
      · intro i hile hi0 hik
        rw [hy.2 i (Nat.pos_of_ne_zero hi0) (by omega), zero_mul]
    have hc_eq : c₁ = c₂ := by
      have h := congrFun heq ⟨k - 1, by omega⟩
      rw [hk_eq c₁ y₁ hy₁, hk_eq c₂ y₂ hy₂] at h
      exact h
    subst hc_eq
    have hy_eq : y₁ = y₂ := by
      funext j
      have hj1 : j.1 + 1 ≤ n := j.2
      have hmul_eq : ∀ i ≤ n, skewMul q (tupleToSeries y₁) (elemSeries k c₁) i =
          skewMul q (tupleToSeries y₂) (elemSeries k c₁) i := by
        intro i hi
        by_cases hi0 : i = 0
        · subst hi0
          rw [skewMul_zero_coeff q _ _ hy₁.1 (elemSeries_zero _),
              skewMul_zero_coeff q _ _ hy₂.1 (elemSeries_zero _)]
        · have h := congrFun heq ⟨i - 1, by omega⟩
          simp only [seriesToTuple] at h
          have hi1 : i - 1 + 1 = i := by omega
          rwa [hi1] at h
      calc
        y₁ j = tupleToSeries y₁ (j.1 + 1) := (tupleToSeries_succ y₁ j).symm
        _ = skewMul q (tupleToSeries y₁) skewOne (j.1 + 1) := (skewMul_one_right q hqpos _ _).symm
        _ = skewMul q (tupleToSeries y₁)
              (skewMul q (elemSeries k c₁) (skewInv q n (elemSeries k c₁))) (j.1 + 1) :=
            skewMul_congr q (fun _ _ => rfl)
              (fun i hi => (skewMul_skewInv q n hq hqpos (elemSeries_zero c₁) (hi.trans hj1)).symm)
        _ = skewMul q (skewMul q (tupleToSeries y₁) (elemSeries k c₁))
              (skewInv q n (elemSeries k c₁)) (j.1 + 1) :=
            (skewMul_assoc q hq hqpos _ _ _ _).symm
        _ = skewMul q (skewMul q (tupleToSeries y₂) (elemSeries k c₁))
              (skewInv q n (elemSeries k c₁)) (j.1 + 1) :=
            skewMul_congr q (fun i hi => hmul_eq i (hi.trans hj1)) (fun _ _ => rfl)
        _ = skewMul q (tupleToSeries y₂)
              (skewMul q (elemSeries k c₁) (skewInv q n (elemSeries k c₁))) (j.1 + 1) :=
            skewMul_assoc q hq hqpos _ _ _ _
        _ = skewMul q (tupleToSeries y₂) skewOne (j.1 + 1) :=
            skewMul_congr q (fun _ _ => rfl)
              (fun i hi => skewMul_skewInv q n hq hqpos (elemSeries_zero c₁) (hi.trans hj1))
        _ = tupleToSeries y₂ (j.1 + 1) := skewMul_one_right q hqpos _ _
        _ = y₂ j := tupleToSeries_succ y₂ j
    rw [hy_eq]
  · intro x hx
    simp only [Finset.mem_filter, mem_Uset_iff] at hx
    rcases hx with ⟨hxv, hxE⟩
    set c : K := x ⟨k - 1, by omega⟩
    set y : Fin n → K := seriesToTuple n (skewMul q (tupleToSeries x) (skewInv q n (elemSeries k c)))
    have hel : VanishesBelow k (elemSeries k c) :=
      ⟨elemSeries_zero c, fun i hi0 hik => by simp [elemSeries, hi0.ne', hik.ne]⟩
    have hinv_v : VanishesBelow k (skewInv q n (elemSeries k c)) :=
      vanishesBelow_skewInv q n k hqpos hel
    have hprod_v : VanishesBelow k (skewMul q (tupleToSeries x) (skewInv q n (elemSeries k c))) :=
      vanishesBelow_skewMul q k hxv hinv_v
    have hy_mem : y ∈ Uset (K := K) n (k + 1) := by
      rw [mem_Uset_iff]
      refine ⟨tupleToSeries_zero y, fun i hi0 hik1 => ?_⟩
      have hin : i ≤ n := by omega
      rw [tupleToSeries_seriesToTuple hprod_v.1 hin]
      by_cases hik : i < k
      · exact hprod_v.2 i hi0 hik
      · have hi_eq : i = k := by omega
        rw [hi_eq]
        unfold skewMul
        rw [sum_range_eq_add_two (Nat.zero_le k) le_rfl hk0.ne]
        · simp only [Nat.sub_zero, Nat.sub_self, pow_zero, pow_one, hxv.1, hinv_v.1, one_mul,
            one_pow, mul_one]
          rw [skewInv_at_level q n k hq hqpos hk0 (by omega) hel]
          have hxk : tupleToSeries x k = c := by
            have hk1 : k = (k - 1) + 1 := by omega
            conv_lhs => rw [hk1]
            exact tupleToSeries_succ x ⟨k - 1, by omega⟩
          have helk : elemSeries k c k = c := by simp [elemSeries, hk0.ne']
          rw [hxk, helk]
          simp
        · intro r hrle hr0 hrk
          rw [hxv.2 r (Nat.pos_of_ne_zero hr0) (by omega), zero_mul]
    refine ⟨(c, y), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, Eset]
      exact ⟨hxE, hy_mem⟩
    · funext j
      have hj1 : j.1 + 1 ≤ n := j.2
      simp only [seriesToTuple]
      calc
        skewMul q (tupleToSeries y) (elemSeries k c) (j.1 + 1)
          = skewMul q (skewMul q (tupleToSeries x) (skewInv q n (elemSeries k c)))
              (elemSeries k c) (j.1 + 1) :=
            skewMul_congr q (fun i hi => tupleToSeries_seriesToTuple hprod_v.1 (hi.trans hj1))
              (fun _ _ => rfl)
        _ = skewMul q (tupleToSeries x)
              (skewMul q (skewInv q n (elemSeries k c)) (elemSeries k c)) (j.1 + 1) :=
            skewMul_assoc q hq hqpos _ _ _ _
        _ = skewMul q (tupleToSeries x) skewOne (j.1 + 1) :=
            skewMul_congr q (fun _ _ => rfl)
              (fun i hi => skewInv_skewMul q n hq hqpos (elemSeries_zero c) (hi.trans hj1))
        _ = tupleToSeries x (j.1 + 1) := skewMul_one_right q hqpos _ _
        _ = x j := tupleToSeries_succ x j
  · intro ⟨c, y⟩ hcy
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, Eset] at hcy
    rcases hcy with ⟨hcE, _⟩
    dsimp only
    rw [langTop_eq_langSeries q hq hqpos, langTop_eq_langSeries q hq hqpos]
    have h0 : skewMul q (tupleToSeries y) (elemSeries k c) 0 = 1 :=
      skewMul_zero_coeff q _ _ (tupleToSeries_zero y) (elemSeries_zero c)
    have hcongr : langSeries q n
        (tupleToSeries (seriesToTuple n (skewMul q (tupleToSeries y) (elemSeries k c)))) n =
        langSeries q n (skewMul q (tupleToSeries y) (elemSeries k c)) n := by
      unfold langSeries
      refine skewMul_congr q ?_ ?_
      · intro i hi
        unfold frobSeries
        rw [tupleToSeries_seriesToTuple h0 hi]
      · intro i hi
        symm
        refine skewInv_unique q n hq hqpos (tupleToSeries_zero _) (fun j hj => ?_) hi
        rw [skewMul_congr q (fun r hr => tupleToSeries_seriesToTuple h0 (hr.trans hj)) (fun _ _ => rfl)]
        exact skewMul_skewInv q n hq hqpos h0 hj
    rw [hcongr]
    have hfix : ∀ i ≤ n, (elemSeries k c i) ^ (q ^ n) = elemSeries k c i := by
      intro i _
      unfold elemSeries
      split_ifs
      · exact one_pow _
      · exact hcE
      · exact zero_pow (pow_ne_zero n hqpos.ne')
    rw [langSeries_mul_fixed q n hq hqpos (tupleToSeries_zero y) (elemSeries_zero c) hfix le_rfl]

/-- Base case of the induction at `m0 = (n + 1) / 2` for odd `n ≥ 3`. -/
lemma charSum_high_level {K : Type*} [Field K] [Fintype K] {p s n m0 : ℕ}
    [Fact p.Prime] [Algebra (ZMod p) K] [CharP K p] (hn : 0 < n) (hm0_1 : 1 ≤ m0)
    (hm0_le : m0 ≤ n) (h2m0 : n < 2 * m0)
    (α : K) (hE : α ^ ((p ^ s) ^ n) = α) :
    charSum (K := K) p (p ^ s) n α m0 = ((Fintype.card K : ℂ) ^ (n + 1 - m0)) := by
  set q := p ^ s
  have hq : ∀ a b : K, (a + b) ^ q = a ^ q + b ^ q := add_pow_p_pow s
  have hqpos : 0 < q := pow_pos (Fact.out : p.Prime).pos s
  unfold charSum
  have hterm : ∀ x ∈ Uset (K := K) n m0, psi p (α * langTop q x) = 1 := by
    intro x hx
    rw [langTop_eq_langSeries q hq hqpos,
      langSeries_high_level q n m0 hq hqpos hn h2m0 (mem_Uset_iff.mp hx)]
    set z : K := tupleToSeries x n
    have hsub : α * (z ^ (q ^ n) - z) = (α * z) ^ (q ^ n) + -(α * z) := by
      rw [mul_pow, hE]
      ring
    rw [hsub, psi_add]
    have hpow : (α * z) ^ (q ^ n) = (α * z) ^ (p ^ (s * n)) := by simp [q, pow_mul]
    rw [hpow, psi_pow_p_pow p (s * n), ← psi_add, add_neg_cancel, psi_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_Uset hm0_1 hm0_le]
  simp

/-- Exact formula for `pointCount p s n m` for prime `n ≥ 3` and `m ≥ 1`. -/
theorem pointCount_eq (p s n m : ℕ) [Fact p.Prime] (hs : 0 < s)
    (hn : n.Prime) (hn3 : 3 ≤ n) (hm : 0 < m) :
    let q := p ^ s
    let a := q ^ (n * (n - 1) / 2)
    let b := q ^ (n * (n - 1))
    pointCount p s n m = a * (q ^ n - q) * a ^ m + q * b ^ m := by
  classical
  intro q a b
  have hp : p.Prime := Fact.out
  have hqpos : 0 < q := pow_pos hp.pos s
  have hn_odd : n % 2 = 1 := by
    have h2 : n ≠ 2 := by omega
    exact (hn.eq_two_or_odd).resolve_left h2
  set K := GaloisField p (s * n * m)
  let : Fintype K := Fintype.ofFinite K
  let : DecidableEq K := Classical.decEq K
  have hsnm : 0 < s * n * m := Nat.mul_pos (Nat.mul_pos hs hn.pos) hm
  have hcardK : Fintype.card K = p ^ (s * n * m) := by
    rw [Fintype.card_eq_nat_card]
    exact GaloisField.card p (s * n * m) hsnm.ne'
  have hcardK_q : Fintype.card K = q ^ (n * m) := by
    rw [hcardK, mul_assoc, pow_mul]
  set Eset : Finset K := Finset.univ.filter (fun c : K => c ^ (q ^ n) = c)
  set Fset : Finset K := Finset.univ.filter (fun c : K => c ^ q = c)
  have hEcard : Eset.card = q ^ n := by
    have hrw : Eset = Finset.univ.filter (fun c : K => c ^ (p ^ (s * n)) = c) := by
      ext c; simp [Eset, q, pow_mul]
    rw [hrw, card_fixed_pow_prime_pow hp hcardK (Nat.mul_pos hs hn.pos) ⟨m, rfl⟩, pow_mul]
  have hFcard : Fset.card = q := by
    have hrw : Fset = Finset.univ.filter (fun c : K => c ^ (p ^ s) = c) := rfl
    rw [hrw, card_fixed_pow_prime_pow hp hcardK hs ⟨n * m, mul_assoc s n m⟩]
  have hFsubE : Fset ⊆ Eset := by
    intro c hc
    simp only [Fset, Eset, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    have hpow : ∀ r : ℕ, c ^ (q ^ r) = c := by
      intro r
      induction r with
      | zero => simp
      | succ r ih => rw [pow_succ, pow_mul, ih, hc]
    exact hpow n
  have hEFcard : (Eset \ Fset).card = q ^ n - q := by
    rw [Finset.card_sdiff_of_subset hFsubE, hEcard, hFcard]
  -- Character orthogonality for `pointCount p s n m`.
  have hpc_eq : (pointCount p s n m : ℂ) * (Fintype.card K : ℂ) =
      ∑ β : K, charSum (K := K) p q n β 1 := by
    unfold pointCount
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hLHS : ((Finset.univ.filter (fun x : Fin n → K => langTop q x = 0)).card : ℂ) *
        (Fintype.card K : ℂ) =
        ∑ x : Fin n → K, if langTop q x = 0 then (Fintype.card K : ℂ) else 0 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hLHS]
    trans ∑ x : Fin n → K, ∑ β : K, psi p (β * langTop q x)
    · refine Finset.sum_congr rfl fun x _ => ?_
      have hcomm : (fun β : K => psi p (β * langTop q x)) = fun β : K => psi p (langTop q x * β) := by
        funext β; rw [mul_comm β (langTop q x)]
      rw [hcomm, sum_psi_mul p (langTop q x)]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun β _ => ?_
      unfold charSum
      rw [Uset_one_eq_univ]
  -- Restrict outer sum to `Eset`, then split into `Fset` and `Eset \ Fset`.
  have hsum_E : ∑ β : K, charSum (K := K) p q n β 1 =
      ∑ α ∈ Eset, charSum (K := K) p q n α 1 := by
    symm
    refine Finset.sum_subset (Finset.subset_univ Eset) fun β _ hβ => ?_
    simp only [Eset, Finset.mem_filter, Finset.mem_univ, true_and] at hβ
    exact charSum_eq_zero_of_not_fixed hn.pos β hβ
  have hsplit : ∑ α ∈ Eset, charSum (K := K) p q n α 1 =
      ∑ α ∈ Fset, charSum (K := K) p q n α 1 + ∑ α ∈ Eset \ Fset, charSum (K := K) p q n α 1 := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hFsubE]
  -- Evaluate `Fset` part.
  have hsum_F : ∑ α ∈ Fset, charSum (K := K) p q n α 1 =
      (q : ℂ) * ((Fintype.card K : ℂ) ^ n) := by
    have hterm : ∀ α ∈ Fset, charSum (K := K) p q n α 1 = (Fintype.card K : ℂ) ^ n := by
      intro α hα
      simp only [Fset, Finset.mem_filter, Finset.mem_univ, true_and] at hα
      exact charSum_of_fixed_q hn.pos α hα
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hFcard]
  -- Evaluate `Eset \ Fset` part via induction down from `m0 = (n + 1) / 2`.
  set m0 : ℕ := (n + 1) / 2
  have hm0_eq : 2 * m0 = n + 1 := by omega
  have hsum_EF_elem : ∀ α ∈ Eset \ Fset,
      charSum (K := K) p q n α 1 =
        ((q ^ n : ℕ) : ℂ) ^ ((n - 1) / 2) * (Fintype.card K : ℂ) ^ ((n + 1) / 2) := by
    intro α hα
    simp only [Finset.mem_sdiff, Eset, Fset, Finset.mem_filter, Finset.mem_univ, true_and] at hα
    rcases hα with ⟨hαE, hαF⟩
    have hind : ∀ j ≤ m0 - 1,
        charSum (K := K) p q n α (m0 - j) =
          ((q ^ n : ℕ) : ℂ) ^ j * charSum (K := K) p q n α m0 := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hj
        have hk0 : 0 < m0 - (j + 1) := by omega
        have h2k : 2 * (m0 - (j + 1)) < n := by omega
        have hstep := charSum_step hn hk0 h2k α hαE hαF
        rw [hEcard] at hstep
        have hsucc : m0 - (j + 1) + 1 = m0 - j := by omega
        rw [hsucc, ih (by omega)] at hstep
        rw [hstep, pow_succ]
        ring
    have h1 := hind (m0 - 1) le_rfl
    have hm0_sub : m0 - (m0 - 1) = 1 := by omega
    have hm0_sub1 : m0 - 1 = (n - 1) / 2 := by omega
    rw [hm0_sub, hm0_sub1] at h1
    rw [h1, charSum_high_level hn.pos (by omega) (by omega) (by omega) α hαE]
    have hexp : n + 1 - m0 = (n + 1) / 2 := by omega
    rw [hexp]
  have hsum_EF : ∑ α ∈ Eset \ Fset, charSum (K := K) p q n α 1 =
      ((q ^ n - q : ℕ) : ℂ) *
        (((q ^ n : ℕ) : ℂ) ^ ((n - 1) / 2) * (Fintype.card K : ℂ) ^ ((n + 1) / 2)) := by
    rw [Finset.sum_congr rfl hsum_EF_elem, Finset.sum_const, nsmul_eq_mul, hEFcard]
  -- Combine in `ℂ`, simplify exponents in `ℕ`, and cancel `Fintype.card K ≠ 0`.
  have hcomb : (pointCount p s n m : ℂ) * (Fintype.card K : ℂ) =
      ((a * (q ^ n - q) * a ^ m + q * b ^ m : ℕ) : ℂ) * (Fintype.card K : ℂ) := by
    rw [hpc_eq, hsum_E, hsplit, hsum_F, hsum_EF]
    -- Compare the two `ℕ` powers explicitly!
    have hexp1 : n * ((n - 1) / 2) + n * m * ((n + 1) / 2) =
        n * (n - 1) / 2 + n * (n - 1) / 2 * m + n * m := by
      have hdiv1 : n * (n - 1) / 2 = n * ((n - 1) / 2) := by
        have heven : 2 ∣ n - 1 := by omega
        rcases heven with ⟨r, hr⟩
        have hr1 : (n - 1) / 2 = r := by omega
        have hr2 : n * (n - 1) / 2 = n * r := by
          have hmul2 : n * (n - 1) = 2 * (n * r) := by rw [hr]; ring
          rw [hmul2, Nat.mul_div_right _ (by omega)]
        rw [hr1, hr2]
      have hsub1 : (n + 1) / 2 = (n - 1) / 2 + 1 := by omega
      rw [hdiv1, hsub1]
      ring
    have hexp2 : n * m * n = n * (n - 1) * m + n * m := by
      zify [hn.pos]
      ring
    have hq_pow : ∀ u v : ℕ, (q ^ u) ^ v = q ^ (u * v) := fun u v => (pow_mul q u v).symm
    have hterm1_nat : (q ^ n) ^ ((n - 1) / 2) * (q ^ (n * m)) ^ ((n + 1) / 2) =
        a * a ^ m * q ^ (n * m) := by
      dsimp only [a]
      rw [hq_pow, hq_pow, hq_pow, ← pow_add, ← pow_add, ← pow_add, hexp1]
    have hterm2_nat : (q ^ (n * m)) ^ n = b ^ m * q ^ (n * m) := by
      dsimp only [b]
      rw [hq_pow, hq_pow, ← pow_add, hexp2]
    rw [hcardK_q]
    have ht1C : ((q ^ n : ℕ) : ℂ) ^ ((n - 1) / 2) * ((q ^ (n * m) : ℕ) : ℂ) ^ ((n + 1) / 2) =
        ((a * a ^ m * q ^ (n * m) : ℕ) : ℂ) := by
      exact_mod_cast hterm1_nat
    have ht2C : ((q ^ (n * m) : ℕ) : ℂ) ^ n = ((b ^ m * q ^ (n * m) : ℕ) : ℂ) := by
      exact_mod_cast hterm2_nat
    rw [ht1C, ht2C]
    push_cast
    ring
  have hcard_ne : (Fintype.card K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hEqC : (pointCount p s n m : ℂ) = ((a * (q ^ n - q) * a ^ m + q * b ^ m : ℕ) : ℂ) :=
    mul_right_cancel₀ hcard_ne hcomb
  exact_mod_cast hEqC

end PointCountMain

section PowerSeriesExp

/-- If `constantCoeff f = 0`, then `coeff k (f ^ d) = 0` for all `k < d`. -/
lemma coeff_pow_eq_zero_of_lt {f : PowerSeries ℚ} (hf0 : PowerSeries.constantCoeff f = 0) :
    ∀ d k : ℕ, k < d → PowerSeries.coeff k (f ^ d) = 0
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | d + 1, k, h => by
    rw [pow_succ, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hsum : p.1 + p.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    by_cases hp2 : p.2 = 0
    · rw [hp2, PowerSeries.coeff_zero_eq_constantCoeff, hf0, mul_zero]
    · rw [coeff_pow_eq_zero_of_lt hf0 d p.1 (by omega), zero_mul]

/-- Explicit finite sum formula for the `k`-th coefficient of `subst f (exp ℚ)`. -/
lemma coeff_subst_exp {f : PowerSeries ℚ} (hf0 : PowerSeries.constantCoeff f = 0) (k : ℕ) :
    PowerSeries.coeff k (PowerSeries.subst f (PowerSeries.exp ℚ)) =
      ∑ j ∈ Finset.range (k + 1), ((j.factorial : ℚ)⁻¹) * PowerSeries.coeff k (f ^ j) := by
  have hsub : PowerSeries.HasSubst f := PowerSeries.HasSubst.of_constantCoeff_zero hf0
  change MvPowerSeries.coeff (Finsupp.single () k) (PowerSeries.subst f (PowerSeries.exp ℚ)) = _
  rw [PowerSeries.coeff_subst hsub]
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (k + 1))]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [PowerSeries.coeff_exp]
    change (1 / (j.factorial : ℚ)) • PowerSeries.coeff k (f ^ j) = _
    rw [smul_eq_mul, one_div]
  · intro j hj
    simp only [Function.mem_support, ne_eq] at hj
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hge
    have hlt : k < j := by omega
    have hz : MvPowerSeries.coeff (Finsupp.single () k) (f ^ j) = 0 :=
      coeff_pow_eq_zero_of_lt hf0 j k hlt
    rw [hz, smul_zero] at hj
    exact hj rfl

/-- Constant term of `subst f (exp ℚ)` is `1` when `constantCoeff f = 0`. -/
lemma constantCoeff_subst_exp {f : PowerSeries ℚ} (hf0 : PowerSeries.constantCoeff f = 0) :
    PowerSeries.constantCoeff (PowerSeries.subst f (PowerSeries.exp ℚ)) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_subst_exp hf0 0]
  simp

/-- Formal derivative of a power series over `ℚ`. -/
noncomputable def psDeriv (P : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun k => ((k + 1 : ℕ) : ℚ) * PowerSeries.coeff (k + 1) P

lemma coeff_psDeriv (P : PowerSeries ℚ) (k : ℕ) :
    PowerSeries.coeff k (psDeriv P) = ((k + 1 : ℕ) : ℚ) * PowerSeries.coeff (k + 1) P := by
  simp [psDeriv]

lemma psDeriv_add (P Q : PowerSeries ℚ) : psDeriv (P + Q) = psDeriv P + psDeriv Q := by
  ext k
  simp [coeff_psDeriv, mul_add]

lemma psDeriv_sub (P Q : PowerSeries ℚ) : psDeriv (P - Q) = psDeriv P - psDeriv Q := by
  ext k
  simp [coeff_psDeriv, mul_sub]

lemma psDeriv_one : psDeriv (1 : PowerSeries ℚ) = 0 := by
  ext k
  simp [coeff_psDeriv, PowerSeries.coeff_one]

lemma psDeriv_C_mul_X (c : ℚ) : psDeriv (PowerSeries.C c * PowerSeries.X) = PowerSeries.C c := by
  ext k
  rw [coeff_psDeriv, PowerSeries.coeff_C_mul, PowerSeries.coeff_X, PowerSeries.coeff_C]
  by_cases hk : k = 0
  · subst hk; simp
  · simp [hk]

lemma psDeriv_mul (P Q : PowerSeries ℚ) :
    psDeriv (P * Q) = psDeriv P * Q + P * psDeriv Q := by
  ext k
  rw [coeff_psDeriv, PowerSeries.coeff_mul, map_add, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  rw [Finset.mul_sum]
  -- Split `(k + 1) = p.1 + p.2` on `antidiagonal (k + 1)`.
  have hsplit : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (k + 1),
      ((k + 1 : ℕ) : ℚ) * (PowerSeries.coeff p.1 P * PowerSeries.coeff p.2 Q) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (k + 1),
        ((p.1 : ℚ) * PowerSeries.coeff p.1 P * PowerSeries.coeff p.2 Q) +
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (k + 1),
        (PowerSeries.coeff p.1 P * ((p.2 : ℚ) * PowerSeries.coeff p.2 Q)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hsum : p.1 + p.2 = k + 1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have hcast : ((k + 1 : ℕ) : ℚ) = (p.1 : ℚ) + (p.2 : ℚ) := by exact_mod_cast hsum.symm
    rw [hcast]
    ring
  rw [hsplit]
  congr 1
  · rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun a b => (a : ℚ) * PowerSeries.coeff a P * PowerSeries.coeff b Q),
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun a b => PowerSeries.coeff a (psDeriv P) * PowerSeries.coeff b Q)]
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coeff_psDeriv]
    have hsub : k + 1 - (i + 1) = k - i := by omega
    rw [hsub]
  · rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun a b => PowerSeries.coeff a P * ((b : ℚ) * PowerSeries.coeff b Q)),
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun a b => PowerSeries.coeff a P * PowerSeries.coeff b (psDeriv Q))]
    rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, Nat.cast_zero, zero_mul, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hsub : k + 1 - i = (k - i) + 1 := by omega
    rw [hsub, coeff_psDeriv]

lemma psDeriv_pow (P : PowerSeries ℚ) :
    ∀ j : ℕ, psDeriv (P ^ (j + 1)) = ((j + 1 : ℕ) : ℚ) • (P ^ j * psDeriv P)
  | 0 => by simp
  | j + 1 => by
    rw [pow_succ, psDeriv_mul, psDeriv_pow P j, smul_mul_assoc]
    have hcomm : P ^ j * psDeriv P * P = P ^ (j + 1) * psDeriv P := by
      rw [pow_succ]; ring
    rw [hcomm]
    conv_rhs => rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul]

/-- If `psDeriv H = 0` and `constantCoeff H = 1`, then `H = 1`. -/
lemma eq_one_of_psDeriv_eq_zero {H : PowerSeries ℚ} (hD : psDeriv H = 0)
    (h0 : PowerSeries.constantCoeff H = 1) : H = 1 := by
  ext k
  cases k with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff, h0, PowerSeries.constantCoeff_one]
  | succ k =>
    have hk := congrArg (PowerSeries.coeff k) hD
    rw [coeff_psDeriv, map_zero] at hk
    have hne : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hzero : PowerSeries.coeff (k + 1) H = 0 := (mul_eq_zero.mp hk).resolve_left hne
    rw [hzero, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero k)]

/-- Derivative of `subst f (exp ℚ)` equals `subst f (exp ℚ) * psDeriv f`. -/
lemma psDeriv_subst_exp {f : PowerSeries ℚ} (hf0 : PowerSeries.constantCoeff f = 0) :
    psDeriv (PowerSeries.subst f (PowerSeries.exp ℚ)) =
      PowerSeries.subst f (PowerSeries.exp ℚ) * psDeriv f := by
  ext k
  rw [coeff_psDeriv, coeff_subst_exp hf0 (k + 1), Finset.mul_sum]
  rw [Finset.sum_range_succ']
  simp only [pow_zero, PowerSeries.coeff_one, Nat.succ_ne_zero, ↓reduceIte, mul_zero, add_zero]
  have hL : ∑ j ∈ Finset.range (k + 1),
      ((k + 1 : ℕ) : ℚ) * ((((j + 1).factorial : ℚ)⁻¹) * PowerSeries.coeff (k + 1) (f ^ (j + 1))) =
      ∑ j ∈ Finset.range (k + 1),
        ((j.factorial : ℚ)⁻¹) * PowerSeries.coeff k (f ^ j * psDeriv f) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have hderiv : ((k + 1 : ℕ) : ℚ) * PowerSeries.coeff (k + 1) (f ^ (j + 1)) =
        ((j + 1 : ℕ) : ℚ) * PowerSeries.coeff k (f ^ j * psDeriv f) := by
      have h1 := congrArg (PowerSeries.coeff k) (psDeriv_pow f j)
      rw [coeff_psDeriv, map_smul, smul_eq_mul] at h1
      exact h1
    have hfac : ((j + 1).factorial : ℚ) = ((j + 1 : ℕ) : ℚ) * (j.factorial : ℚ) := by
      exact_mod_cast Nat.factorial_succ j
    have hj1 : ((j + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
    calc
      ((k + 1 : ℕ) : ℚ) * ((((j + 1).factorial : ℚ)⁻¹) * PowerSeries.coeff (k + 1) (f ^ (j + 1)))
        = (((j + 1).factorial : ℚ)⁻¹) * (((k + 1 : ℕ) : ℚ) * PowerSeries.coeff (k + 1) (f ^ (j + 1))) := by
            ring
      _ = (((j + 1 : ℕ) : ℚ) * (j.factorial : ℚ))⁻¹ *
            (((j + 1 : ℕ) : ℚ) * PowerSeries.coeff k (f ^ j * psDeriv f)) := by
            rw [hfac, hderiv]
      _ = ((j.factorial : ℚ)⁻¹) * PowerSeries.coeff k (f ^ j * psDeriv f) := by
            field_simp [hj1]
  rw [hL]
  -- Now compare with `coeff k (subst f (exp ℚ) * psDeriv f)`.
  rw [PowerSeries.coeff_mul]
  simp_rw [PowerSeries.coeff_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hsum : p.1 + p.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [coeff_subst_exp hf0 p.1, Finset.sum_mul]
  simp_rw [mul_assoc]
  symm
  refine Finset.sum_subset (Finset.range_mono (by omega : p.1 + 1 ≤ k + 1)) fun j hj hnot => ?_
  rw [Finset.mem_range] at hj hnot
  have hlt : p.1 < j := by omega
  rw [coeff_pow_eq_zero_of_lt hf0 j p.1 hlt, zero_mul, mul_zero]

/-- Exponential addition law: `subst (f + g) (exp ℚ) = subst f (exp ℚ) * subst g (exp ℚ)`. -/
lemma subst_exp_add {f g : PowerSeries ℚ}
    (hf0 : PowerSeries.constantCoeff f = 0) (hg0 : PowerSeries.constantCoeff g = 0) :
    PowerSeries.subst (f + g) (PowerSeries.exp ℚ) =
      PowerSeries.subst f (PowerSeries.exp ℚ) * PowerSeries.subst g (PowerSeries.exp ℚ) := by
  have hfg0 : PowerSeries.constantCoeff (f + g) = 0 := by simp [hf0, hg0]
  -- Define `H := subst (f + g) (exp ℚ) * subst (-f) (exp ℚ) * subst (-g) (exp ℚ)` or prove via `psDeriv`!
  -- First show `subst f (exp ℚ) * subst (-f) (exp ℚ) = 1` via `psDeriv`.
  have hmul_neg : ∀ h : PowerSeries ℚ, PowerSeries.constantCoeff h = 0 →
      PowerSeries.subst h (PowerSeries.exp ℚ) * PowerSeries.subst (-h) (PowerSeries.exp ℚ) = 1 := by
    intro h hh0
    have hneg0 : PowerSeries.constantCoeff (-h) = 0 := by simp [hh0]
    refine eq_one_of_psDeriv_eq_zero ?_ ?_
    · rw [psDeriv_mul, psDeriv_subst_exp hh0, psDeriv_subst_exp hneg0]
      have hdneg : psDeriv (-h) = -psDeriv h := by
        ext k; simp [coeff_psDeriv]
      rw [hdneg]
      ring
    · rw [map_mul, constantCoeff_subst_exp hh0, constantCoeff_subst_exp hneg0, mul_one]
  -- Now `H := subst (f + g) (exp ℚ) * subst (-f) (exp ℚ) * subst (-g) (exp ℚ)` has `psDeriv H = 0` and `coeff 0 = 1`.
  have hnf0 : PowerSeries.constantCoeff (-f) = 0 := by simp [hf0]
  have hng0 : PowerSeries.constantCoeff (-g) = 0 := by simp [hg0]
  have hH1 : PowerSeries.subst (f + g) (PowerSeries.exp ℚ) *
      PowerSeries.subst (-f) (PowerSeries.exp ℚ) *
      PowerSeries.subst (-g) (PowerSeries.exp ℚ) = 1 := by
    refine eq_one_of_psDeriv_eq_zero ?_ ?_
    · rw [psDeriv_mul, psDeriv_mul, psDeriv_subst_exp hfg0, psDeriv_subst_exp hnf0,
        psDeriv_subst_exp hng0, psDeriv_add]
      have hdf : psDeriv (-f) = -psDeriv f := by ext k; simp [coeff_psDeriv]
      have hdg : psDeriv (-g) = -psDeriv g := by ext k; simp [coeff_psDeriv]
      rw [hdf, hdg]
      ring
    · simp [constantCoeff_subst_exp hfg0, constantCoeff_subst_exp hnf0, constantCoeff_subst_exp hng0]
  calc
    PowerSeries.subst (f + g) (PowerSeries.exp ℚ)
      = (PowerSeries.subst (f + g) (PowerSeries.exp ℚ) *
          PowerSeries.subst (-f) (PowerSeries.exp ℚ) *
          PowerSeries.subst (-g) (PowerSeries.exp ℚ)) *
          (PowerSeries.subst f (PowerSeries.exp ℚ) *
            PowerSeries.subst g (PowerSeries.exp ℚ)) := by
        have h1 := hmul_neg f hf0
        have h2 := hmul_neg g hg0
        calc
          PowerSeries.subst (f + g) (PowerSeries.exp ℚ)
            = PowerSeries.subst (f + g) (PowerSeries.exp ℚ) * 1 * 1 := by ring
          _ = PowerSeries.subst (f + g) (PowerSeries.exp ℚ) *
                (PowerSeries.subst f (PowerSeries.exp ℚ) *
                  PowerSeries.subst (-f) (PowerSeries.exp ℚ)) *
                (PowerSeries.subst g (PowerSeries.exp ℚ) *
                  PowerSeries.subst (-g) (PowerSeries.exp ℚ)) := by rw [h1, h2]
          _ = _ := by ring
    _ = PowerSeries.subst f (PowerSeries.exp ℚ) * PowerSeries.subst g (PowerSeries.exp ℚ) := by
        rw [hH1, one_mul]

lemma subst_exp_nsmul {f : PowerSeries ℚ} (hf0 : PowerSeries.constantCoeff f = 0) :
    ∀ M : ℕ, PowerSeries.subst (M • f) (PowerSeries.exp ℚ) =
      (PowerSeries.subst f (PowerSeries.exp ℚ)) ^ M
  | 0 => by
    simp only [zero_smul, pow_zero]
    refine eq_one_of_psDeriv_eq_zero ?_ (constantCoeff_subst_exp (by simp))
    rw [psDeriv_subst_exp (by simp)]
    have hd0 : psDeriv (0 : PowerSeries ℚ) = 0 := by ext k; simp [coeff_psDeriv]
    rw [hd0, mul_zero]
  | M + 1 => by
    rw [succ_nsmul, subst_exp_add _ hf0, subst_exp_nsmul hf0 M, pow_succ]
    simp [hf0]

/-- Logarithm series `-log(1 - c T) = ∑_{m≥1} c^m T^m / m`. -/
noncomputable def logGeom (c : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun
    | 0 => 0
    | m + 1 => (c : ℚ) ^ (m + 1) / ((m + 1 : ℕ) : ℚ)

lemma constantCoeff_logGeom (c : ℕ) : PowerSeries.constantCoeff (logGeom c) = 0 := by
  simp [logGeom]

lemma one_sub_mul_geometricFactor (c : ℕ) :
    (1 - PowerSeries.C (c : ℚ) * PowerSeries.X) * geometricFactor c = 1 := by
  ext k
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_one]
  cases k with
  | zero =>
    simp [geometricFactor, PowerSeries.coeff_mul, PowerSeries.coeff_X]
  | succ k =>
    have hmul : PowerSeries.coeff (k + 1) (PowerSeries.C (c : ℚ) * PowerSeries.X * geometricFactor c) =
        (c : ℚ) * PowerSeries.coeff k (geometricFactor c) := by
      rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
    rw [hmul]
    simp [geometricFactor, pow_succ']

lemma psDeriv_logGeom (c : ℕ) :
    psDeriv (logGeom c) = PowerSeries.C (c : ℚ) * geometricFactor c := by
  ext k
  rw [coeff_psDeriv, PowerSeries.coeff_C_mul]
  simp only [logGeom, geometricFactor, PowerSeries.coeff_mk]
  have hk1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  rw [mul_div_cancel₀ _ hk1, pow_succ']

lemma subst_logGeom_exp (c : ℕ) :
    PowerSeries.subst (logGeom c) (PowerSeries.exp ℚ) = geometricFactor c := by
  set F := PowerSeries.subst (logGeom c) (PowerSeries.exp ℚ)
  have h1 : (1 - PowerSeries.C (c : ℚ) * PowerSeries.X) * F = 1 := by
    refine eq_one_of_psDeriv_eq_zero ?_ ?_
    · rw [psDeriv_mul, psDeriv_sub, psDeriv_one, psDeriv_C_mul_X, zero_sub,
        psDeriv_subst_exp (constantCoeff_logGeom c), psDeriv_logGeom c]
      have hgeom := one_sub_mul_geometricFactor c
      calc
        -PowerSeries.C (c : ℚ) * F +
            (1 - PowerSeries.C (c : ℚ) * PowerSeries.X) *
              (F * (PowerSeries.C (c : ℚ) * geometricFactor c))
          = -PowerSeries.C (c : ℚ) * F +
              PowerSeries.C (c : ℚ) * F *
                ((1 - PowerSeries.C (c : ℚ) * PowerSeries.X) * geometricFactor c) := by ring
        _ = -PowerSeries.C (c : ℚ) * F + PowerSeries.C (c : ℚ) * F * 1 := by rw [hgeom]
        _ = 0 := by ring
    · rw [map_mul, map_sub, map_one, map_mul, PowerSeries.constantCoeff_X, mul_zero, sub_zero,
        one_mul, constantCoeff_subst_exp (constantCoeff_logGeom c)]
  calc
    F = 1 * F := (one_mul F).symm
    _ = ((1 - PowerSeries.C (c : ℚ) * PowerSeries.X) * geometricFactor c) * F := by
        rw [one_sub_mul_geometricFactor c]
    _ = geometricFactor c * ((1 - PowerSeries.C (c : ℚ) * PowerSeries.X) * F) := by ring
    _ = geometricFactor c := by rw [h1, mul_one]

end PowerSeriesExp

/-- Full proof of `OMA.S_mo_45379.main`. -/
theorem main_proof : type_of% @OMA.S_mo_45379.main := by
  intro p s n _ hs hn hn3
  dsimp only
  set q := p ^ s
  set a := q ^ (n * (n - 1) / 2)
  set b := q ^ (n * (n - 1))
  unfold zeta
  dsimp only
  trans PowerSeries.subst ((a * (q ^ n - q)) • logGeom a + q • logGeom b) (PowerSeries.exp ℚ)
  · congr 1
    ext k
    cases k with
    | zero =>
      simp [logGeom]
    | succ m =>
      have hpc : pointCount p s n (m + 1) = a * (q ^ n - q) * a ^ (m + 1) + q * b ^ (m + 1) :=
        pointCount_eq p s n (m + 1) hs hn hn3 (Nat.succ_pos m)
      rw [PowerSeries.coeff_mk, map_add, map_nsmul, map_nsmul]
      simp only [logGeom, PowerSeries.coeff_mk, nsmul_eq_mul]
      rw [hpc]
      push_cast
      ring
  · rw [subst_exp_add, subst_exp_nsmul (constantCoeff_logGeom a),
      subst_exp_nsmul (constantCoeff_logGeom b), subst_logGeom_exp a, subst_logGeom_exp b]
    · simp [constantCoeff_logGeom]
    · simp [constantCoeff_logGeom]

end MO45379

theorem OMA.solution : type_of% @OMA.S_mo_45379.main := MO45379.main_proof
