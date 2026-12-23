import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H2.R3.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H1: hypothesis H1 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H2.R3.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1
-- Credit: @dr-jun
-- H1 := let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>     ∀ xs ys : List (ℕ × ℕ),       List.Forall₂ (fun s x =>         x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧       (ys.foldr (fun x rest cutoff =>         cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))         (fun _ : ℕ => True) next) ∧ ys.length = remaining →       ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →       let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod       n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False   closes [(3,5,true),(5,2,false),(37,1,false),(43,1,false),(83,1,false)] 85 4 (10^21)

namespace ProofH1

open Finset
open scoped BigOperators

/-- `x` is the sum of a subset of `S`. -/
def IsSubSum (S : Finset ℕ) (x : ℕ) : Prop :=
  ∃ T ⊆ S, ∑ i ∈ T, i = x

/-- `x` is a subset sum of the proper divisors of `m`. -/
def ProperSS (m x : ℕ) : Prop :=
  IsSubSum m.properDivisors x

/-- Sum of proper divisors of `m`. -/
def spd (m : ℕ) : ℕ :=
  ∑ i ∈ m.properDivisors, i

/-- Sum of all divisors of `m`. -/
def sig (m : ℕ) : ℕ :=
  ∑ i ∈ m.divisors, i

private lemma spd_add_self (m : ℕ) : spd m + m = sig m := by
  unfold spd sig
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]

private lemma properSS_zero (m : ℕ) : ProperSS m 0 :=
  ⟨∅, Finset.empty_subset _, by simp⟩

private lemma properSS_spd (m : ℕ) : ProperSS m (spd m) :=
  ⟨m.properDivisors, Finset.Subset.refl _, rfl⟩

private lemma properSS_sub {m x : ℕ} (hx : ProperSS m x) : ProperSS m (spd m - x) := by
  rcases hx with ⟨T, hT, rfl⟩
  refine ⟨m.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have h := Finset.sum_sdiff hT (f := id)
  change ∑ i ∈ m.properDivisors \ T, i + ∑ i ∈ T, i = spd m at h
  omega

private lemma isSubSum_mono {S₁ S₂ : Finset ℕ} (h : S₁ ⊆ S₂) {x : ℕ} (hx : IsSubSum S₁ x) :
    IsSubSum S₂ x := by
  rcases hx with ⟨T, hT, rfl⟩
  exact ⟨T, hT.trans h, rfl⟩

private lemma properSS_mono_dvd {m n x : ℕ} (hd : m ∣ n) (hn : 0 < n) (hx : ProperSS m x) :
    ProperSS n x := by
  apply isSubSum_mono _ hx
  intro d hd_m
  rw [Nat.mem_properDivisors] at hd_m ⊢
  exact ⟨hd_m.1.trans hd, lt_of_lt_of_le hd_m.2 (Nat.le_of_dvd hn hd)⟩

private lemma isSubSum_insert_of_mem {S : Finset ℕ} {d x : ℕ} (hx : IsSubSum S x) :
    IsSubSum (insert d S) x :=
  isSubSum_mono (Finset.subset_insert d S) hx

private lemma isSubSum_insert_add {S : Finset ℕ} {d x : ℕ} (hd : d ∉ S) (hx : IsSubSum S x) :
    IsSubSum (insert d S) (x + d) := by
  rcases hx with ⟨T, hT, rfl⟩
  refine ⟨insert d T, Finset.insert_subset_insert d hT, ?_⟩
  rw [Finset.sum_insert (fun h => hd (hT h)), add_comm]

private lemma isSubSum_insert_interval {S : Finset ℕ} {d a b : ℕ} (hd : d ∉ S)
    (hcov : ∀ x, a ≤ x → x ≤ b → IsSubSum S x) (hlink : a + d ≤ b + 1) :
    ∀ x, a ≤ x → x ≤ b + d → IsSubSum (insert d S) x := by
  intro x hxa hxb
  by_cases h : x ≤ b
  · exact isSubSum_insert_of_mem (hcov x hxa h)
  · have hxd : a ≤ x - d ∧ x - d ≤ b := by omega
    have hsum := isSubSum_insert_add hd (hcov (x - d) hxd.1 hxd.2)
    rwa [Nat.sub_add_cancel (by omega)] at hsum

private def smallList : List ℕ :=
  [0, 1, 3, 4, 5, 6, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]

private def baseList6075 : List ℕ :=
  [1, 3, 5, 9, 15, 25, 27, 45, 75, 81, 135, 225, 243, 405, 675, 1215, 2025]

private def canSubSum : List ℕ → ℕ → Bool
  | [], x => x == 0
  | d :: ds, x => canSubSum ds x || (d ≤ x && canSubSum ds (x - d))

private lemma isSubSum_of_canSubSum : ∀ (ds : List ℕ) (x : ℕ),
    ds.Nodup → canSubSum ds x = true → IsSubSum ds.toFinset x
  | [], x, _, h => by
    simp [canSubSum] at h
    exact ⟨∅, Finset.empty_subset _, by simp [h]⟩
  | d :: ds, x, hnd, h => by
    rw [List.nodup_cons] at hnd
    have hmem : d ∉ ds.toFinset := by simpa using hnd.1
    simp only [List.toFinset_cons]
    simp only [canSubSum, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h1 | ⟨hdx, h2⟩
    · exact isSubSum_insert_of_mem (isSubSum_of_canSubSum ds x hnd.2 h1)
    · have := isSubSum_insert_add hmem (isSubSum_of_canSubSum ds (x - d) hnd.2 h2)
      rwa [Nat.sub_add_cancel hdx] at this

private lemma small_in_S7 : ∀ x ∈ smallList, IsSubSum ([1, 3, 5, 9, 15, 25, 27] : List ℕ).toFinset x := by
  intro x hx
  have hcheck : smallList.all (canSubSum [1, 3, 5, 9, 15, 25, 27]) = true := by decide
  rw [List.all_eq_true] at hcheck
  exact isSubSum_of_canSubSum _ _ (by decide) (hcheck x hx)

private def subSumMask : List ℕ → ℕ
  | [] => 1
  | d :: ds => let m := subSumMask ds; m ||| (m <<< d)

private lemma isSubSum_of_mask : ∀ (ds : List ℕ) (x : ℕ),
    ds.Nodup → (subSumMask ds).testBit x = true → IsSubSum ds.toFinset x
  | [], x, _, h => by
    cases x with
    | zero => exact ⟨∅, Finset.empty_subset _, rfl⟩
    | succ k => simp [subSumMask, Nat.testBit_succ] at h
  | d :: ds, x, hnd, h => by
    rw [List.nodup_cons] at hnd
    have hmem : d ∉ ds.toFinset := by simpa using hnd.1
    simp only [List.toFinset_cons]
    simp only [subSumMask, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at h
    rcases h with h1 | ⟨hdx, h2⟩
    · exact isSubSum_insert_of_mem (isSubSum_of_mask ds x hnd.2 h1)
    · have := isSubSum_insert_add hmem (isSubSum_of_mask ds (x - d) hnd.2 h2)
      rwa [Nat.sub_add_cancel hdx] at this

private lemma interval_in_S8 : ∀ x, 23 ≤ x → x ≤ 107 →
    IsSubSum ([1, 3, 5, 9, 15, 25, 27, 45] : List ℕ).toFinset x := by
  intro x h1 h2
  have hmask : ∀ y, 23 ≤ y → y ≤ 107 → (subSumMask [1, 3, 5, 9, 15, 25, 27, 45]).testBit y = true := by
    intro y hy1 hy2
    have hc : (List.range' 23 85).all (fun z => (subSumMask [1, 3, 5, 9, 15, 25, 27, 45]).testBit z) = true := by
      decide
    exact List.all_eq_true.mp hc y (List.mem_range'.mpr ⟨y - 23, by omega, by omega⟩)
  exact isSubSum_of_mask _ x (by decide) (hmask x h1 h2)

private lemma baseList6075_subset : baseList6075.toFinset ⊆ (6075 : ℕ).properDivisors := by
  intro d hd
  have hcheck : baseList6075.all (fun d => d < 6075 && 6075 % d == 0) = true := by decide
  rw [List.all_eq_true] at hcheck
  have h := hcheck d (by simpa using hd)
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rw [Nat.mem_properDivisors]
  exact ⟨Nat.dvd_of_mod_eq_zero h.2, h.1⟩

private lemma properSS_6075_small : ∀ x ∈ smallList, ProperSS 6075 x := by
  intro x hx
  apply isSubSum_mono _ (small_in_S7 x hx)
  intro d hd
  apply baseList6075_subset
  simp only [List.mem_toFinset, baseList6075] at hd ⊢
  simp [List.mem_cons] at hd ⊢
  tauto

private lemma properSS_6075_interval : ∀ x, 23 ≤ x → x ≤ 5186 → ProperSS 6075 x := by
  have step : ∀ (ds : List ℕ) (d b : ℕ),
      d ∉ ds → (∀ x, 23 ≤ x → x ≤ b → IsSubSum ds.toFinset x) → 23 + d ≤ b + 1 →
      ∀ x, 23 ≤ x → x ≤ b + d → IsSubSum (d :: ds).toFinset x := by
    intro ds d b hnd hcov hlink
    simp only [List.toFinset_cons]
    exact isSubSum_insert_interval (by simpa using hnd) hcov hlink
  have h8 := interval_in_S8
  have h9 := step _ 75 107 (by decide) h8 (by omega)
  have h10 := step _ 81 (107 + 75) (by decide) h9 (by omega)
  have h11 := step _ 135 (107 + 75 + 81) (by decide) h10 (by omega)
  have h12 := step _ 225 (107 + 75 + 81 + 135) (by decide) h11 (by omega)
  have h13 := step _ 243 (107 + 75 + 81 + 135 + 225) (by decide) h12 (by omega)
  have h14 := step _ 405 (107 + 75 + 81 + 135 + 225 + 243) (by decide) h13 (by omega)
  have h15 := step _ 675 (107 + 75 + 81 + 135 + 225 + 243 + 405) (by decide) h14 (by omega)
  have h16 := step _ 1215 (107 + 75 + 81 + 135 + 225 + 243 + 405 + 675) (by decide) h15 (by omega)
  have h17 := step _ 2025 (107 + 75 + 81 + 135 + 225 + 243 + 405 + 675 + 1215) (by decide) h16 (by omega)
  intro x h1 h2
  apply isSubSum_mono _ (h17 x h1 (by change x ≤ 5186 at h2; omega))
  intro d hd
  apply baseList6075_subset
  have hmem : ∀ d ∈ ([2025, 1215, 675, 405, 243, 225, 135, 81, 75, 1, 3, 5, 9, 15, 25, 27, 45] : List ℕ),
      d ∈ baseList6075 := by decide
  exact List.mem_toFinset.mpr (hmem d (List.mem_toFinset.mp hd))

private lemma sig_prime_pow (p e : ℕ) (hp : p.Prime) :
    sig (p ^ e) = ∑ j ∈ Finset.range (e + 1), p ^ j := by
  rw [sig, Nat.divisors_prime_pow hp]
  simp

private lemma sig_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) : sig (a * b) = sig a * sig b := by
  unfold sig
  rw [Nat.divisors_mul, Finset.sum_mul_sum]
  open scoped Pointwise in
  rw [show a.divisors * b.divisors = (a.divisors ×ˢ b.divisors).image (fun p : ℕ × ℕ => p.1 * p.2) by
    ext z
    simp only [Finset.mem_mul, Finset.mem_image, Finset.mem_product, Prod.exists]
    constructor
    · rintro ⟨x, hx, y, hy, rfl⟩; exact ⟨x, y, ⟨hx, hy⟩, rfl⟩
    · rintro ⟨x, y, ⟨hx, hy⟩, rfl⟩; exact ⟨x, hx, y, hy, rfl⟩]
  rw [Finset.sum_image]
  · rw [Finset.sum_product]
  · intro ⟨x, y⟩ hxy ⟨x', y'⟩ hxy' heq
    simp only [Finset.mem_coe, Finset.mem_product] at hxy hxy'
    simp only at heq
    have hx_a : x ∣ a := Nat.dvd_of_mem_divisors hxy.1
    have hx'_a : x' ∣ a := Nat.dvd_of_mem_divisors hxy'.1
    have hy_b : y ∣ b := Nat.dvd_of_mem_divisors hxy.2
    have hy'_b : y' ∣ b := Nat.dvd_of_mem_divisors hxy'.2
    have h1 : x ∣ x' := ((h.coprime_dvd_left hx_a).coprime_dvd_right hy'_b).dvd_of_dvd_mul_right ⟨y, heq.symm⟩
    have h2 : x' ∣ x := ((h.coprime_dvd_left hx'_a).coprime_dvd_right hy_b).dvd_of_dvd_mul_right ⟨y', heq⟩
    have hxx : x = x' := Nat.dvd_antisymm h1 h2
    have hpos : 0 < x' := Nat.pos_of_mem_divisors hxy'.1
    have hyy : y = y' := Nat.eq_of_mul_eq_mul_left hpos (by rw [hxx] at heq; exact heq)
    exact Prod.ext hxx hyy

private lemma sig_6075 : sig 6075 = 11284 := by
  have h3 : sig (3 ^ 5) = 364 := by
    rw [sig_prime_pow 3 5 (by decide)]; simp [Finset.sum_range_succ]
  have h5 : sig (5 ^ 2) = 31 := by
    rw [sig_prime_pow 5 2 (by decide)]; simp [Finset.sum_range_succ]
  have heq : (6075 : ℕ) = 3 ^ 5 * 5 ^ 2 := by norm_num
  have hcop : Nat.Coprime (3 ^ 5) (5 ^ 2) :=
    ((Nat.coprime_primes (by decide) (by decide)).mpr (by decide)).pow 5 2
  rw [heq, sig_mul_coprime hcop, h3, h5]

private lemma spd_6075 : spd 6075 = 5209 := by
  have h : spd 6075 + 6075 = 5209 + 6075 := by
    rw [spd_add_self, sig_6075]
  exact Nat.add_right_cancel h

private lemma sig_ge_of_dvd {d m : ℕ} (hd : d ∣ m) (hm : 0 < m) :
    (m / d) * sig d ≤ sig m := by
  rcases hd with ⟨k, rfl⟩
  have hk : 0 < k := Nat.pos_of_mul_pos_left hm
  have hd_pos : 0 < d := Nat.pos_of_mul_pos_right hm
  rw [Nat.mul_div_cancel_left k hd_pos, sig, sig, Finset.mul_sum]
  calc ∑ x ∈ d.divisors, k * x
      = ∑ y ∈ d.divisors.image (k * ·), y := by
        rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hk h)]
    _ ≤ ∑ y ∈ (d * k).divisors, y := by
        apply Finset.sum_le_sum_of_subset
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
        rw [Nat.mem_divisors] at hx ⊢
        exact ⟨by rw [mul_comm d k]; exact Nat.mul_dvd_mul_left k hx.1, ne_of_gt hm⟩

private lemma three_mul_le_two_sig {m : ℕ} (hd : 6075 ∣ m) (hm : 0 < m) :
    3 * m ≤ 2 * sig m := by
  have h1 := sig_ge_of_dvd hd hm
  rw [sig_6075] at h1
  have hq : 6075 * (m / 6075) = m := Nat.mul_div_cancel' hd
  omega

/-- Coverage invariant: `[23, spd m - 23]` is in `ProperSS m`, and `smallList ⊆ ProperSS m`. -/
def Cov (m : ℕ) : Prop :=
  (∀ x, 23 ≤ x → x ≤ spd m - 23 → ProperSS m x) ∧
  (∀ x ∈ smallList, ProperSS m x)

private lemma small_gap2 {x : ℕ} (hx : x ≤ 21) :
    x ∈ smallList ∨ x + 1 ∈ smallList := by
  interval_cases x <;> decide

private lemma cov_gap2' {m x : ℕ} (hcov : Cov m) (hspd : 46 ≤ spd m) (hx : x ≤ spd m) :
    ProperSS m x ∨ (x < spd m ∧ ProperSS m (x + 1)) := by
  by_cases h1 : x ≤ 21
  · rcases small_gap2 h1 with hs | hs
    · exact Or.inl (hcov.2 x hs)
    · exact Or.inr ⟨by omega, hcov.2 (x + 1) hs⟩
  · by_cases h2 : x = 22
    · exact Or.inr ⟨by omega, by rw [h2]; exact hcov.1 23 le_rfl (by omega)⟩
    · by_cases h3 : x ≤ spd m - 23
      · exact Or.inl (hcov.1 x (by omega) h3)
      · by_cases htop : x = spd m
        · exact Or.inl (htop ▸ properSS_spd m)
        · have hsub : spd m - x ≤ 22 := by omega
          have hpred : ∀ t, 1 ≤ t → t ≤ 22 → t ∈ smallList ∨ t - 1 ∈ smallList := by
            intro t ht1 ht2; interval_cases t <;> decide
          rcases hpred (spd m - x) (by omega) hsub with hs | hs
          · left
            have := properSS_sub (hcov.2 (spd m - x) hs)
            rwa [Nat.sub_sub_self hx] at this
          · right
            refine ⟨by omega, ?_⟩
            have := properSS_sub (hcov.2 (spd m - x - 1) hs)
            have heq : spd m - (spd m - x - 1) = x + 1 := by omega
            rwa [heq] at this

private lemma cov_6075 : Cov 6075 := by
  refine ⟨fun x h1 h2 => properSS_6075_interval x h1 (by rw [spd_6075] at h2; omega),
    properSS_6075_small⟩

private lemma sumset_mul_step {A B : ℕ → Prop} {U M q : ℕ}
    (hA : ∀ x, 23 ≤ x → x ≤ U → A x)
    (hB : ∀ b, b ≤ M → B b ∨ (b < M ∧ B (b + 1)))
    (hB0 : B 0)
    (hU : 23 ≤ U) (hq : 2 * q ≤ U - 22) (hqpos : 0 < q) :
    ∀ z, 23 ≤ z → z ≤ q * M + U → ∃ a b, A a ∧ B b ∧ a + q * b = z := by
  intro z hz1 hz2
  by_cases hzu : z ≤ U
  · exact ⟨z, 0, hA z hz1 hzu, hB0, by simp⟩
  · let b0 := (z - U + q - 1) / q
    have hdiv := Nat.div_add_mod (z - U + q - 1) q
    have hmod : (z - U + q - 1) % q < q := Nat.mod_lt _ hqpos
    have hb0_lo : z - U ≤ q * b0 := by
      change q * b0 + (z - U + q - 1) % q = z - U + q - 1 at hdiv
      omega
    have hb0_hi : q * b0 < z - U + q := by
      change q * b0 + (z - U + q - 1) % q = z - U + q - 1 at hdiv
      omega
    have hb0_le : b0 ≤ M := by
      by_contra hgt
      have hM : M + 1 ≤ b0 := by omega
      have : q * (M + 1) ≤ q * b0 := Nat.mul_le_mul_left q hM
      rw [mul_add, mul_one] at this
      omega
    rcases hB b0 hb0_le with hb | ⟨_, hb⟩
    · refine ⟨z - q * b0, b0, hA _ ?_ ?_, hb, ?_⟩ <;> omega
    · have hqb1 : q * (b0 + 1) = q * b0 + q := by ring
      refine ⟨z - q * (b0 + 1), b0 + 1, hA _ ?_ ?_, hb, ?_⟩ <;> omega

private def IsSumPow (m p : ℕ) : ℕ → ℕ → Prop
  | 0, x => ProperSS m x
  | k + 1, x => ∃ a b, IsSumPow m p k a ∧ ProperSS m b ∧ a + p ^ (k + 1) * b = x

private lemma isSumPow_to_finset {m p e : ℕ} (hp : p.Prime) (hnd : ¬ p ∣ m) :
    ∀ k ≤ e, ∀ x, IsSumPow m p k x →
      ∃ T ⊆ (Finset.range (k + 1)).biUnion (fun j => m.properDivisors.image (p ^ j * ·)),
        ∑ i ∈ T, i = x
  | 0, _, x, hx => by
    rcases hx with ⟨T, hT, rfl⟩
    refine ⟨T, ?_, rfl⟩
    simpa using hT
  | k + 1, hk, x, ⟨a, b, ha, hb, hab⟩ => by
    obtain ⟨Ta, hTa, hsuma⟩ := isSumPow_to_finset hp hnd k (Nat.le_of_succ_le hk) a ha
    rcases hb with ⟨Tb, hTb, hsumb⟩
    let Tb' := Tb.image (p ^ (k + 1) * ·)
    have hdisj : Disjoint Ta Tb' := by
      rw [Finset.disjoint_left]
      intro y hya hyb
      have h1 := hTa hya
      rw [Finset.mem_biUnion] at h1
      rcases h1 with ⟨j, hj, h1'⟩
      rcases Finset.mem_image.mp h1' with ⟨d1, hd1, rfl⟩
      rcases Finset.mem_image.mp hyb with ⟨d2, hd2, heq⟩
      have hd1_m : d1 ∣ m := Nat.dvd_of_mem_divisors (Nat.properDivisors_subset_divisors hd1)
      have hnot_d1 : ¬ p ∣ d1 := fun hd => hnd (hd.trans hd1_m)
      have hjlt : j < k + 1 := Finset.mem_range.mp hj
      have hpow_dvd : p ^ (j + 1) ∣ p ^ (k + 1) := Nat.pow_dvd_pow p (by omega)
      have : p ^ (j + 1) ∣ p ^ j * d1 := by
        rw [← heq]
        exact hpow_dvd.trans (dvd_mul_right _ _)
      rw [pow_succ] at this
      have hp_pos : 0 < p ^ j := Nat.pow_pos hp.pos
      exact hnot_d1 (Nat.dvd_of_mul_dvd_mul_left hp_pos this)
    refine ⟨Ta ∪ Tb', ?_, ?_⟩
    · intro y hy
      rw [Finset.mem_union] at hy
      rcases hy with hya | hyb
      · have := hTa hya
        rw [Finset.mem_biUnion] at this ⊢
        rcases this with ⟨j, hj, h'⟩
        exact ⟨j, Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega), h'⟩
      · rcases Finset.mem_image.mp hyb with ⟨d, hd, rfl⟩
        rw [Finset.mem_biUnion]
        exact ⟨k + 1, Finset.mem_range.mpr (by omega), Finset.mem_image_of_mem _ (hTb hd)⟩
    · rw [Finset.sum_union hdisj, hsuma, ← hab]
      congr 1
      rw [Finset.sum_image (fun u _ v _ h => Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hp.pos) h)]
      rw [← Finset.mul_sum, hsumb]

private lemma properSS_of_isSumPow {m p e : ℕ} (hp : p.Prime) (hnd : ¬ p ∣ m)
    {x : ℕ} (hx : IsSumPow m p e x) : ProperSS (m * p ^ e) x := by
  obtain ⟨T, hT, hsum⟩ := isSumPow_to_finset hp hnd e le_rfl x hx
  refine ⟨T, hT.trans ?_, hsum⟩
  intro y hy
  rw [Finset.mem_biUnion] at hy
  rcases hy with ⟨j, hj, hy'⟩
  rcases Finset.mem_image.mp hy' with ⟨d, hd, rfl⟩
  rw [Nat.mem_properDivisors] at hd ⊢
  have hjle : j ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  refine ⟨by rw [mul_comm (p ^ j) d]; exact mul_dvd_mul hd.1 (Nat.pow_dvd_pow p hjle), ?_⟩
  have h1 : p ^ j * d < p ^ j * m := Nat.mul_lt_mul_of_pos_left hd.2 (Nat.pow_pos hp.pos)
  have h2 : p ^ j * m ≤ p ^ e * m := Nat.mul_le_mul_right m (Nat.pow_le_pow_right hp.pos hjle)
  linarith

private lemma spd_mul_prime_pow {m p e : ℕ} (hp : p.Prime) (hnd : ¬ p ∣ m) :
    spd (m * p ^ e) = sig m * (∑ j ∈ Finset.range e, p ^ j) + p ^ e * spd m := by
  have hcop : Nat.Coprime m (p ^ e) := (hp.coprime_iff_not_dvd.mpr hnd).symm.pow_right e
  have h1 := spd_add_self (m * p ^ e)
  have h2 : sig (m * p ^ e) = sig m * ∑ j ∈ Finset.range (e + 1), p ^ j := by
    rw [sig_mul_coprime hcop, sig_prime_pow p e hp]
  rw [h2, Finset.sum_range_succ, mul_add] at h1
  have h3 := spd_add_self m
  have h4 : sig m * p ^ e = p ^ e * spd m + m * p ^ e := by
    rw [← h3]; ring
  rw [h4] at h1
  linarith

private lemma nat_geom_sum_mul (p e : ℕ) (hp : 1 ≤ p) :
    (∑ j ∈ Finset.range e, p ^ j) * (p - 1) + 1 = p ^ e := by
  induction e with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, add_mul, pow_succ]
    have h1 : p ^ k * (p - 1) + p ^ k = p ^ k * p := by
      have := Nat.sub_add_cancel hp
      calc p ^ k * (p - 1) + p ^ k = p ^ k * ((p - 1) + 1) := by rw [mul_add, mul_one]
        _ = p ^ k * p := by rw [this]
    omega

private lemma cov_mul_prime_pow {m p e : ℕ} (hcov : Cov m) (h6075 : 6075 ∣ m)
    (hp : p.Prime) (hnd : ¬ p ∣ m) (hp3 : 3 ≤ p) (he : 0 < e) (hbound : 2 * p ≤ spd m - 45) :
    Cov (m * p ^ e) := by
  have hm : 0 < m := by
    by_contra h
    have h0 : m = 0 := by omega
    subst h0
    simp [spd] at hbound
    omega
  have hspd_m : 5209 ≤ spd m := by
    have h1 := sig_ge_of_dvd h6075 hm
    have hsm := spd_add_self m
    have hq : 6075 * (m / 6075) = m := Nat.mul_div_cancel' h6075
    have hpos_q : 1 ≤ m / 6075 := by
      rcases Nat.eq_zero_or_pos (m / 6075) with h0 | hpos
      · rw [h0] at hq; omega
      · exact hpos
    rw [sig_6075] at h1
    omega
  have hsmall : ∀ x ∈ smallList, ProperSS (m * p ^ e) x := fun x hx =>
    properSS_mono_dvd (dvd_mul_right m (p ^ e)) (Nat.mul_pos hm (Nat.pow_pos hp.pos)) (hcov.2 x hx)
  have hind : ∀ k, ∀ x, 23 ≤ x → x ≤ (∑ j ∈ Finset.range (k + 1), p ^ j) * spd m - 23 →
      IsSumPow m p k x := by
    intro k
    induction k with
    | zero =>
      intro x hx1 hx2
      simp at hx2
      exact hcov.1 x hx1 hx2
    | succ k ih =>
      set S := ∑ j ∈ Finset.range (k + 1), p ^ j with hS_def
      have hS_ge : p ^ k ≤ S :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
      have hS_pos : 1 ≤ S := le_trans (Nat.one_le_pow k p (by omega)) hS_ge
      have hS_spd : 5209 ≤ S * spd m := Nat.mul_le_mul hS_pos hspd_m
      have hU_ge : 23 ≤ S * spd m - 23 := by omega
      have hq_le : 2 * p ^ (k + 1) ≤ (S * spd m - 23) - 22 := by
        have h1 : 2 * p + 45 ≤ spd m := by omega
        have h2 : p ^ k * (2 * p + 45) ≤ S * spd m := Nat.mul_le_mul hS_ge h1
        have h3 : 45 ≤ 45 * p ^ k := by
          have := Nat.one_le_pow k p (by omega)
          nlinarith
        have h4 : p ^ (k + 1) = p ^ k * p := pow_succ p k
        have h5 : p ^ k * (2 * p + 45) = 2 * p ^ (k + 1) + 45 * p ^ k := by rw [h4]; ring
        omega
      have hstep := sumset_mul_step (A := IsSumPow m p k) (B := ProperSS m)
        (U := S * spd m - 23) (M := spd m) (q := p ^ (k + 1))
        ih (fun b hb => cov_gap2' hcov (by omega) hb) (properSS_zero m)
        hU_ge hq_le (Nat.pow_pos hp.pos)
      intro z hz1 hz2
      apply hstep z hz1
      rw [Finset.sum_range_succ, ← hS_def, add_mul] at hz2
      omega
  have hhalf : spd (m * p ^ e) ≤ 2 * ((∑ j ∈ Finset.range (e + 1), p ^ j) * spd m - 23) := by
    rw [spd_mul_prime_pow hp hnd, Finset.sum_range_succ]
    have h3m := three_mul_le_two_sig h6075 hm
    have hsm := spd_add_self m
    have hsig_le : sig m ≤ 3 * spd m := by omega
    set T := ∑ j ∈ Finset.range e, p ^ j
    have hgeom : T * (p - 1) + 1 = p ^ e := nat_geom_sum_mul p e (by omega)
    have hsum_le : 2 * T ≤ p ^ e := by
      have h2p : 2 ≤ p - 1 := by omega
      have hmul : T * 2 ≤ T * (p - 1) := Nat.mul_le_mul_left T h2p
      omega
    have hpe_ge : 3 ≤ p ^ e := by
      calc 3 ≤ p := hp3
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ e := Nat.pow_le_pow_right (by omega) he
    have hbig : 46 ≤ p ^ e * spd m := by nlinarith
    have h1 : sig m * T ≤ 3 * spd m * T := Nat.mul_le_mul_right T hsig_le
    have h2 : 2 * (spd m * T) ≤ p ^ e * spd m := by nlinarith
    have h3 : 23 ≤ (T + p ^ e) * spd m := by nlinarith
    have h5 : 2 * (T + p ^ e) * spd m = 2 * (spd m * T) + 2 * (p ^ e * spd m) := by ring
    have h6 : 3 * spd m * T = 2 * (spd m * T) + spd m * T := by ring
    have h7 : 2 * ((T + p ^ e) * spd m - 23) = 2 * ((T + p ^ e) * spd m) - 46 := by omega
    rw [h7]
    have h8 : 2 * ((T + p ^ e) * spd m) = 2 * (T + p ^ e) * spd m := by ring
    rw [h8, h5]
    have h9 : sig m * T + p ^ e * spd m + 46 ≤ 2 * (spd m * T) + 2 * (p ^ e * spd m) := by nlinarith
    omega
  refine ⟨?_, hsmall⟩
  intro x hx1 hx2
  by_cases hmid : x ≤ (∑ j ∈ Finset.range (e + 1), p ^ j) * spd m - 23
  · exact properSS_of_isSumPow hp hnd (hind e x hx1 hmid)
  · have hsym : 23 ≤ spd (m * p ^ e) - x ∧
        spd (m * p ^ e) - x ≤ (∑ j ∈ Finset.range (e + 1), p ^ j) * spd m - 23 := by omega
    have h := properSS_of_isSumPow hp hnd (hind e (spd (m * p ^ e) - x) hsym.1 hsym.2)
    have hsub := properSS_sub h
    rwa [Nat.sub_sub_self (by omega)] at hsub

/-! ## Finite prime-power check for `(2, 1, 1, 2)` and `(4, 1, 1, 2)` -/

private def okBad (s : ℕ) : Bool :=
  s % 3 != 0 && s % 5 != 0 && s % 37 != 0 && s % 43 != 0 && s % 83 != 0

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]

private def isPrimeB (p : ℕ) : Bool :=
  smallPrimes.all fun d => d * d > p || p % d != 0

private lemma isPrimeB_of_prime {p : ℕ} (hp : p.Prime) : isPrimeB p = true := by
  rw [isPrimeB, List.all_eq_true]
  intro d hd
  have hd2 : 2 ≤ d := by
    simp only [smallPrimes, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne]
  by_cases h2 : d * d > p
  · exact Or.inl h2
  · right
    intro hmod
    have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
    rcases hp.eq_one_or_self_of_dvd d hdvd with h | h
    · omega
    · nlinarith

private def cands : List (ℕ × ℕ × ℕ) :=
  [(89, 7921, 8011), (97, 97, 98), (101, 10201, 10303), (103, 103, 104), (107, 11449, 11557),
   (113, 12769, 12883), (127, 127, 128), (131, 17161, 17293), (151, 151, 152), (157, 157, 158),
   (163, 163, 164), (181, 181, 182), (193, 193, 194), (211, 211, 212), (223, 223, 224),
   (241, 241, 242), (271, 271, 272), (277, 277, 278), (283, 283, 284), (307, 307, 308),
   (313, 313, 314), (337, 337, 338), (367, 367, 368), (373, 373, 374), (397, 397, 398),
   (421, 421, 422), (433, 433, 434), (457, 457, 458), (463, 463, 464), (487, 487, 488),
   (523, 523, 524), (541, 541, 542), (547, 547, 548), (571, 571, 572), (577, 577, 578),
   (607, 607, 608), (613, 613, 614), (631, 631, 632), (643, 643, 644), (661, 661, 662),
   (673, 673, 674), (691, 691, 692), (727, 727, 728), (733, 733, 734), (751, 751, 752),
   (757, 757, 758), (787, 787, 788), (811, 811, 812), (823, 823, 824), (853, 853, 854),
   (877, 877, 878), (883, 883, 884), (907, 907, 908), (937, 937, 938), (967, 967, 968),
   (991, 991, 992), (997, 997, 998), (1021, 1021, 1022), (1033, 1033, 1034), (1051, 1051, 1052),
   (1063, 1063, 1064), (1087, 1087, 1088), (1093, 1093, 1094), (1123, 1123, 1124),
   (1153, 1153, 1154), (1171, 1171, 1172), (1201, 1201, 1202), (1213, 1213, 1214),
   (1231, 1231, 1232), (1237, 1237, 1238), (1291, 1291, 1292), (1297, 1297, 1298),
   (1303, 1303, 1304)]

private def checkRange1Go : ℕ → ℕ → Bool
  | _, 0 => true
  | q, n + 1 => (!(okBad (1 + q) && isPrimeB q) || cands.contains (q, q, 1 + q)) && checkRange1Go (q + 1) n

private lemma checkRange1Go_spec : ∀ s len q, checkRange1Go s len = true → s ≤ q → q < s + len →
    (!(okBad (1 + q) && isPrimeB q) || cands.contains (q, q, 1 + q)) = true
  | _, 0, _, _, h1, h2 => by omega
  | s, n + 1, q, hc, h1, h2 => by
    simp only [checkRange1Go, Bool.and_eq_true] at hc
    by_cases hq : q = s
    · subst hq; exact hc.1
    · exact checkRange1Go_spec (s + 1) n q hc.2 (by omega) (by omega)

private lemma checkRange1_all :
    (checkRange1Go 89 40 && checkRange1Go 129 40 && checkRange1Go 169 40 && checkRange1Go 209 40 &&
     checkRange1Go 249 40 && checkRange1Go 289 40 && checkRange1Go 329 40 && checkRange1Go 369 40 &&
     checkRange1Go 409 40 && checkRange1Go 449 40 && checkRange1Go 489 40 && checkRange1Go 529 40 &&
     checkRange1Go 569 40 && checkRange1Go 609 40 && checkRange1Go 649 40 && checkRange1Go 689 40 &&
     checkRange1Go 729 40 && checkRange1Go 769 40 && checkRange1Go 809 40 && checkRange1Go 849 40 &&
     checkRange1Go 889 40 && checkRange1Go 929 40 && checkRange1Go 969 40 && checkRange1Go 1009 40 &&
     checkRange1Go 1049 40 && checkRange1Go 1089 40 && checkRange1Go 1129 40 && checkRange1Go 1169 40 &&
     checkRange1Go 1209 40 && checkRange1Go 1249 40 && checkRange1Go 1289 30) = true := by decide

private lemma mem_cands_1 {p : ℕ} (hp : p.Prime) (hlo : 89 ≤ p) (hhi : p ≤ 1318)
    (hok : okBad (1 + p) = true) : (p, p, 1 + p) ∈ cands := by
  have hall := checkRange1_all
  simp only [Bool.and_eq_true] at hall
  rcases hall with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c0, c1⟩, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩, c9⟩,
    c10⟩, c11⟩, c12⟩, c13⟩, c14⟩, c15⟩, c16⟩, c17⟩, c18⟩, c19⟩, c20⟩, c21⟩, c22⟩, c23⟩, c24⟩,
    c25⟩, c26⟩, c27⟩, c28⟩, c29⟩, c30⟩
  have h : (!(okBad (1 + p) && isPrimeB p) || cands.contains (p, p, 1 + p)) = true := by
    have hd := Nat.div_add_mod (p - 89) 40
    have hm := Nat.mod_lt (p - 89) (by omega : 0 < 40)
    set k := (p - 89) / 40 with hk_def
    have hk_le : k ≤ 30 := by omega
    interval_cases k
    · exact checkRange1Go_spec 89 40 p c0 (by omega) (by omega)
    · exact checkRange1Go_spec 129 40 p c1 (by omega) (by omega)
    · exact checkRange1Go_spec 169 40 p c2 (by omega) (by omega)
    · exact checkRange1Go_spec 209 40 p c3 (by omega) (by omega)
    · exact checkRange1Go_spec 249 40 p c4 (by omega) (by omega)
    · exact checkRange1Go_spec 289 40 p c5 (by omega) (by omega)
    · exact checkRange1Go_spec 329 40 p c6 (by omega) (by omega)
    · exact checkRange1Go_spec 369 40 p c7 (by omega) (by omega)
    · exact checkRange1Go_spec 409 40 p c8 (by omega) (by omega)
    · exact checkRange1Go_spec 449 40 p c9 (by omega) (by omega)
    · exact checkRange1Go_spec 489 40 p c10 (by omega) (by omega)
    · exact checkRange1Go_spec 529 40 p c11 (by omega) (by omega)
    · exact checkRange1Go_spec 569 40 p c12 (by omega) (by omega)
    · exact checkRange1Go_spec 609 40 p c13 (by omega) (by omega)
    · exact checkRange1Go_spec 649 40 p c14 (by omega) (by omega)
    · exact checkRange1Go_spec 689 40 p c15 (by omega) (by omega)
    · exact checkRange1Go_spec 729 40 p c16 (by omega) (by omega)
    · exact checkRange1Go_spec 769 40 p c17 (by omega) (by omega)
    · exact checkRange1Go_spec 809 40 p c18 (by omega) (by omega)
    · exact checkRange1Go_spec 849 40 p c19 (by omega) (by omega)
    · exact checkRange1Go_spec 889 40 p c20 (by omega) (by omega)
    · exact checkRange1Go_spec 929 40 p c21 (by omega) (by omega)
    · exact checkRange1Go_spec 969 40 p c22 (by omega) (by omega)
    · exact checkRange1Go_spec 1009 40 p c23 (by omega) (by omega)
    · exact checkRange1Go_spec 1049 40 p c24 (by omega) (by omega)
    · exact checkRange1Go_spec 1089 40 p c25 (by omega) (by omega)
    · exact checkRange1Go_spec 1129 40 p c26 (by omega) (by omega)
    · exact checkRange1Go_spec 1169 40 p c27 (by omega) (by omega)
    · exact checkRange1Go_spec 1209 40 p c28 (by omega) (by omega)
    · exact checkRange1Go_spec 1249 40 p c29 (by omega) (by omega)
    · exact checkRange1Go_spec 1289 30 p c30 (by omega) (by omega)
  rw [hok, isPrimeB_of_prime hp] at h
  simpa using h

private lemma mem_cands_2 {p : ℕ} (hp : p.Prime) (hlo : 89 ≤ p) (hhi : p ≤ 131)
    (hok : okBad (1 + p + p * p) = true) : (p, p * p, 1 + p + p * p) ∈ cands := by
  have hcheck : (List.range' 89 43).all (fun q =>
      !(isPrimeB q && okBad (1 + q + q * q)) || cands.contains (q, q * q, 1 + q + q * q)) = true := by
    decide
  rw [List.all_eq_true] at hcheck
  have h := hcheck p (List.mem_range'.mpr ⟨p - 89, by omega, by omega⟩)
  rw [isPrimeB_of_prime hp, hok] at h
  simpa using h

private def BOUND21 : ℕ := 1000000000000000000000

private def checkOne (n3 s3 p3 : ℕ) : Bool :=
  if 2 * n3 ≤ s3 then true
  else
    let rem := 2 * n3 - s3
    let ok1 (d : ℕ) :=
      !(d < s3 && (s3 - d) % rem == 0 && p3 < (s3 - d) / rem && n3 * ((s3 - d) / rem) < BOUND21)
    let ok2 := (cands.take 8).all fun (p4, pe4, sp4) =>
      !(p3 < p4 && pe4 == p4 * p4 && n3 * pe4 < BOUND21) ||
        (s3 * sp4 != 2 * n3 * pe4 + 2 && s3 * sp4 != 2 * n3 * pe4 + 22)
    ok1 2 && ok1 22 && ok2

private def checkTriples (nx sx : ℕ) : Bool :=
  cands.all fun (p1, pe1, sp1) =>
    if BOUND21 ≤ nx * (p1 * p1 * p1 * p1) ||
        sx * (p1 * p1 * p1 * p1) ≤ 2 * nx * ((p1 - 1) * (p1 - 1) * (p1 - 1) * (p1 - 1)) then true
    else
      let n1 := nx * pe1; let s1 := sx * sp1
      cands.all fun (p2, pe2, sp2) =>
        if p2 ≤ p1 || BOUND21 ≤ n1 * (p2 * p2 * p2) ||
            s1 * (p2 * p2 * p2) ≤ 2 * n1 * ((p2 - 1) * (p2 - 1) * (p2 - 1)) then true
        else
          let n2 := n1 * pe2; let s2 := s1 * sp2
          cands.all fun (p3, pe3, sp3) =>
            if p3 ≤ p2 || BOUND21 ≤ n2 * (p3 * p3) ||
                s2 * (p3 * p3) ≤ 2 * n2 * ((p3 - 1) * (p3 - 1)) then true
            else checkOne (n2 * pe3) (s2 * sp3) p3

private lemma checkTriples_2112 : checkTriples 66584423925 131558531104 = true := by
  decide

private lemma checkTriples_4112 : checkTriples 1664610598125 3314426219104 = true := by
  decide

private lemma sig_pp_mul_le {p a q : ℕ} (hp : p.Prime) (hq : 2 ≤ q) (hqp : q ≤ p) :
    sig (p ^ a) * (q - 1) ≤ p ^ a * q := by
  rw [sig_prime_pow p a hp]
  have hgeom : (∑ j ∈ Finset.range (a + 1), p ^ j) * (p - 1) + 1 = p ^ (a + 1) :=
    nat_geom_sum_mul p (a + 1) hp.pos
  have h1 : (∑ j ∈ Finset.range (a + 1), p ^ j) * (p - 1) ≤ p ^ a * p := by
    rw [pow_succ] at hgeom; omega
  -- sig(p^a) / p^a ≤ p/(p-1) ≤ q/(q-1)
  have h2 : (∑ j ∈ Finset.range (a + 1), p ^ j) * (p - 1) * (q - 1) ≤ p ^ a * p * (q - 1) :=
    Nat.mul_le_mul_right (q - 1) h1
  have h3 : p * (q - 1) ≤ q * (p - 1) := by
    zify [show 1 ≤ p by linarith, show 1 ≤ q by linarith]
    nlinarith
  have h4 : p ^ a * (p * (q - 1)) ≤ p ^ a * (q * (p - 1)) := Nat.mul_le_mul_left _ h3
  have h5 : (∑ j ∈ Finset.range (a + 1), p ^ j) * (q - 1) * (p - 1) ≤ p ^ a * q * (p - 1) := by
    linarith
  exact Nat.le_of_mul_le_mul_right h5 (by have := hp.two_le; omega)

private lemma prime_ge_steps {p1 p2 p3 p4 : ℕ}
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (h1 : 85 ≤ p1) (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4) :
    89 ≤ p1 ∧ 97 ≤ p2 ∧ 101 ≤ p3 ∧ 103 ≤ p4 := by
  have g1 : 89 ≤ p1 := by
    by_contra h; have : p1 < 89 := by omega
    interval_cases p1 <;> norm_num at hp1
  have g2 : 97 ≤ p2 := by
    by_contra h; have : p2 < 97 := by omega
    have : 90 ≤ p2 := by omega
    interval_cases p2 <;> norm_num at hp2
  have g3 : 101 ≤ p3 := by
    by_contra h; have : p3 < 101 := by omega
    have : 98 ≤ p3 := by omega
    interval_cases p3 <;> norm_num at hp3
  have g4 : 103 ≤ p4 := by
    by_contra h; have : p4 < 103 := by omega
    have : 102 ≤ p4 := by omega
    interval_cases p4 <;> norm_num at hp4
  exact ⟨g1, g2, g3, g4⟩

private lemma okBad_of_dvd {n s d : ℕ} (hdiff : s = 2 * n + d) (hd : d = 2 ∨ d = 22)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h37 : 37 ∣ n) (h43 : 43 ∣ n) (h83 : 83 ∣ n)
    {t : ℕ} (ht : t ∣ s) : okBad t = true := by
  have nq : ∀ q, q ∣ n → (q = 3 ∨ q = 5 ∨ q = 37 ∨ q = 43 ∨ q = 83) → t % q ≠ 0 := by
    intro q hqn hq hmod
    have hqs : q ∣ s := (Nat.dvd_of_mod_eq_zero hmod).trans ht
    have hqd : q ∣ d := by
      have hsub : s - 2 * n = d := by omega
      rw [← hsub]
      exact Nat.dvd_sub hqs (dvd_mul_of_dvd_right hqn 2)
    have hnd : ¬ q ∣ d := by
      rcases hd with rfl | rfl
      · rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide
      · rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide
    exact hnd hqd
  simp [okBad, nq 3 h3 (by decide), nq 5 h5 (by decide), nq 37 h37 (by decide),
    nq 43 h43 (by decide), nq 83 h83 (by decide)]

private lemma kill_2112_or_4112
    {nx sx p1 a1 p2 a2 p3 a3 p4 a4 : ℕ}
    (hcheck : checkTriples nx sx = true)
    (hnx_eq : nx = 66584423925 ∨ nx = 1664610598125)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (h89 : 89 ≤ p1) (h97 : 97 ≤ p2) (h101 : 101 ≤ p3) (h103 : 103 ≤ p4)
    (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (ha1 : 0 < a1) (ha2 : 0 < a2) (ha3 : 0 < a3) (ha4 : 0 < a4)
    (hbound : nx * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 < 10 ^ 21)
    (habund : 2 * (nx * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) <
        sx * sig (p1 ^ a1) * sig (p2 ^ a2) * sig (p3 ^ a3) * sig (p4 ^ a4))
    (hdef3 : sx * sig (p1 ^ a1) * sig (p2 ^ a2) * sig (p3 ^ a3) <
        2 * (nx * p1 ^ a1 * p2 ^ a2 * p3 ^ a3))
    (hdiff : sx * sig (p1 ^ a1) * sig (p2 ^ a2) * sig (p3 ^ a3) * sig (p4 ^ a4) =
        2 * (nx * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) + 2 ∨
      sx * sig (p1 ^ a1) * sig (p2 ^ a2) * sig (p3 ^ a3) * sig (p4 ^ a4) =
        2 * (nx * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) + 22)
    (hok1 : okBad (sig (p1 ^ a1)) = true)
    (hok2 : okBad (sig (p2 ^ a2)) = true)
    (hok3 : okBad (sig (p3 ^ a3)) = true) : False := by
  have hnx_ge : 66584423925 ≤ nx := by rcases hnx_eq with rfl | rfl <;> omega
  have hpa_ge : ∀ p a, 0 < p → 0 < a → p ≤ p ^ a := fun p a hp ha =>
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ a := Nat.pow_le_pow_right hp ha
  have hp1_le : p1 ≤ p1 ^ a1 := hpa_ge p1 a1 hp1.pos ha1
  have hp2_le : p2 ≤ p2 ^ a2 := hpa_ge p2 a2 hp2.pos ha2
  have hp3_le : p3 ≤ p3 ^ a3 := hpa_ge p3 a3 hp3.pos ha3
  have hp4_le : p4 ≤ p4 ^ a4 := hpa_ge p4 a4 hp4.pos ha4
  have ha_le2 : ∀ q e r1 r2 r3, 89 ≤ q → 89 ≤ r1 → 97 ≤ r2 → 101 ≤ r3 →
      nx * q ^ e * r1 * r2 * r3 < 10 ^ 21 → e ≤ 2 := by
    intro q e r1 r2 r3 hq hr1 hr2 hr3 hlt
    by_contra hgt
    have hq3 : 89 ^ 3 ≤ q ^ e :=
      calc 89 ^ 3 ≤ 89 ^ e := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ ≤ q ^ e := Nat.pow_le_pow_left hq e
    have hmul : 66584423925 * 89 ^ 3 * 89 * 97 * 101 ≤ nx * q ^ e * r1 * r2 * r3 := by gcongr
    norm_num at hmul hlt
    omega
  have ha1_2 : a1 ≤ 2 := ha_le2 p1 a1 p2 p3 p4 h89 (by omega) (by omega) (by omega)
    (lt_of_le_of_lt (by gcongr) hbound)
  have ha2_2 : a2 ≤ 2 := ha_le2 p2 a2 p1 p3 p4 (by omega) h89 (by omega) (by omega)
    (lt_of_le_of_lt (by
      have : nx * p2 ^ a2 * p1 * p3 * p4 = nx * p1 * p2 ^ a2 * p3 * p4 := by ring
      rw [this]; gcongr) hbound)
  have ha3_2 : a3 ≤ 2 := ha_le2 p3 a3 p1 p2 p4 (by omega) h89 h97 (by omega)
    (lt_of_le_of_lt (by
      have : nx * p3 ^ a3 * p1 * p2 * p4 = nx * p1 * p2 * p3 ^ a3 * p4 := by ring
      rw [this]; gcongr) hbound)
  have ha4_2 : a4 ≤ 2 := ha_le2 p4 a4 p1 p2 p3 (by omega) h89 h97 h101
    (lt_of_le_of_lt (by
      have : nx * p4 ^ a4 * p1 * p2 * p3 = nx * p1 * p2 * p3 * p4 ^ a4 := by ring
      rw [this]; gcongr) hbound)
  -- a_i = 2 → p_i ≤ 131
  have ha2_p_le : ∀ q r1 r2 r3, 89 ≤ r1 → 97 ≤ r2 → 101 ≤ r3 →
      nx * q ^ 2 * r1 * r2 * r3 < 10 ^ 21 → q ≤ 131 := by
    intro q r1 r2 r3 hr1 hr2 hr3 hlt
    by_contra hgt
    have : 66584423925 * 132 ^ 2 * 89 * 97 * 101 ≤ nx * q ^ 2 * r1 * r2 * r3 := by
      gcongr; omega
    norm_num at this hlt
    omega
  -- p1^4 bound, p2^3 bound, p3^2 bound
  have hp1_4 : nx * p1 ^ 4 < 10 ^ 21 := by
    have : nx * p1 ^ 4 ≤ nx * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
      calc nx * p1 ^ 4 = nx * p1 * p1 * p1 * p1 := by ring
        _ ≤ nx * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by gcongr <;> omega
    omega
  have hp2_3 : nx * p1 ^ a1 * p2 ^ 3 < 10 ^ 21 := by
    have : nx * p1 ^ a1 * p2 ^ 3 ≤ nx * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
      calc nx * p1 ^ a1 * p2 ^ 3 = nx * p1 ^ a1 * p2 * p2 * p2 := by ring
        _ ≤ nx * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by gcongr <;> omega
    omega
  have hp3_2 : nx * p1 ^ a1 * p2 ^ a2 * p3 ^ 2 < 10 ^ 21 := by
    have : nx * p1 ^ a1 * p2 ^ a2 * p3 ^ 2 ≤ nx * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
      calc nx * p1 ^ a1 * p2 ^ a2 * p3 ^ 2 = nx * p1 ^ a1 * p2 ^ a2 * p3 * p3 := by ring
        _ ≤ nx * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by gcongr; omega
    omega
  have hp1_ub : p1 ≤ 1318 := by
    by_contra hgt
    have : 66584423925 * 1319 ^ 4 ≤ nx * p1 ^ 4 := by gcongr; omega
    norm_num at this hp1_4; omega
  have hp2_ub : p2 ≤ 1318 := by
    by_contra hgt
    have : 66584423925 * 89 * 1319 ^ 3 ≤ nx * p1 ^ a1 * p2 ^ 3 := by gcongr <;> omega
    norm_num at this hp2_3; omega
  have hp3_ub : p3 ≤ 1318 := by
    by_contra hgt
    have : 66584423925 * 89 * 97 * 1319 ^ 2 ≤ nx * p1 ^ a1 * p2 ^ a2 * p3 ^ 2 := by gcongr <;> omega
    norm_num at this hp3_2; omega
  -- Membership in cands
  have mem_of_a : ∀ p a, p.Prime → 89 ≤ p → p ≤ 1318 → 1 ≤ a → a ≤ 2 →
      (a = 2 → p ≤ 131) → okBad (sig (p ^ a)) = true → (p, p ^ a, sig (p ^ a)) ∈ cands := by
    intro p a hp hlo hhi h1 h2 h2p hok
    interval_cases a
    · have hs : sig (p ^ 1) = 1 + p := by rw [sig_prime_pow p 1 hp]; simp [Finset.sum_range_succ]
      rw [hs] at hok ⊢
      simpa using mem_cands_1 hp hlo hhi hok
    · have hs : sig (p ^ 2) = 1 + p + p * p := by
        rw [sig_prime_pow p 2 hp]; norm_num [Finset.sum_range_succ]; ring
      rw [hs] at hok ⊢
      simpa [sq] using mem_cands_2 hp hlo (h2p rfl) hok
  have hm1 : (p1, p1 ^ a1, sig (p1 ^ a1)) ∈ cands :=
    mem_of_a p1 a1 hp1 h89 hp1_ub ha1 ha1_2
      (fun h => ha2_p_le p1 p2 p3 p4 (by omega) (by omega) (by omega)
        (lt_of_le_of_lt (by rw [← h]; gcongr) hbound)) hok1
  have hm2 : (p2, p2 ^ a2, sig (p2 ^ a2)) ∈ cands :=
    mem_of_a p2 a2 hp2 (by omega) hp2_ub ha2 ha2_2
      (fun h => ha2_p_le p2 p1 p3 p4 h89 (by omega) (by omega)
        (lt_of_le_of_lt (by
          have : nx * p2 ^ 2 * p1 * p3 * p4 = nx * p1 * p2 ^ a2 * p3 * p4 := by rw [h]; ring
          rw [this]; gcongr) hbound)) hok2
  have hm3 : (p3, p3 ^ a3, sig (p3 ^ a3)) ∈ cands :=
    mem_of_a p3 a3 hp3 (by omega) hp3_ub ha3 ha3_2
      (fun h => ha2_p_le p3 p1 p2 p4 h89 h97 (by omega)
        (lt_of_le_of_lt (by
          have : nx * p3 ^ 2 * p1 * p2 * p4 = nx * p1 * p2 * p3 ^ a3 * p4 := by rw [h]; ring
          rw [this]; gcongr) hbound)) hok3
  -- Ratio bounds for p1, p2, p3
  have hr1 : 2 * nx * (p1 - 1) ^ 4 < sx * p1 ^ 4 := by
    have b1 := sig_pp_mul_le (a := a1) hp1 (by omega) le_rfl
    have b2 := sig_pp_mul_le (a := a2) hp2 (by omega) (by omega : p1 ≤ p2)
    have b3 := sig_pp_mul_le (a := a3) hp3 (by omega) (by omega : p1 ≤ p3)
    have b4 := sig_pp_mul_le (a := a4) hp4 (by omega) (by omega : p1 ≤ p4)
    have hprod : (sig (p1 ^ a1) * sig (p2 ^ a2) * sig (p3 ^ a3) * sig (p4 ^ a4)) * (p1 - 1) ^ 4 ≤
        (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) * p1 ^ 4 := by
      calc _ = (sig (p1 ^ a1) * (p1 - 1)) * (sig (p2 ^ a2) * (p1 - 1)) *
              (sig (p3 ^ a3) * (p1 - 1)) * (sig (p4 ^ a4) * (p1 - 1)) := by ring
        _ ≤ (p1 ^ a1 * p1) * (p2 ^ a2 * p1) * (p3 ^ a3 * p1) * (p4 ^ a4 * p1) := by gcongr
        _ = _ := by ring
    have hmul := Nat.mul_lt_mul_of_pos_right habund (Nat.pow_pos (n := 4) (by omega : 0 < p1 - 1))
    have hpos : 0 < p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by positivity
    have hfin : 2 * nx * (p1 - 1) ^ 4 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) <
        sx * p1 ^ 4 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by
      calc _ = 2 * (nx * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) * (p1 - 1) ^ 4 := by ring
        _ < sx * (sig (p1 ^ a1) * sig (p2 ^ a2) * sig (p3 ^ a3) * sig (p4 ^ a4) * (p1 - 1) ^ 4) := by
          linarith
        _ ≤ sx * ((p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) * p1 ^ 4) := Nat.mul_le_mul_left sx hprod
        _ = _ := by ring
    exact Nat.lt_of_mul_lt_mul_right hfin
  set n1 := nx * p1 ^ a1
  set s1 := sx * sig (p1 ^ a1)
  have hr2 : 2 * n1 * (p2 - 1) ^ 3 < s1 * p2 ^ 3 := by
    have b2 := sig_pp_mul_le (a := a2) hp2 (by omega) le_rfl
    have b3 := sig_pp_mul_le (a := a3) hp3 (by omega) (by omega : p2 ≤ p3)
    have b4 := sig_pp_mul_le (a := a4) hp4 (by omega) (by omega : p2 ≤ p4)
    have hprod : (sig (p2 ^ a2) * sig (p3 ^ a3) * sig (p4 ^ a4)) * (p2 - 1) ^ 3 ≤
        (p2 ^ a2 * p3 ^ a3 * p4 ^ a4) * p2 ^ 3 := by
      calc _ = (sig (p2 ^ a2) * (p2 - 1)) * (sig (p3 ^ a3) * (p2 - 1)) * (sig (p4 ^ a4) * (p2 - 1)) := by ring
        _ ≤ (p2 ^ a2 * p2) * (p3 ^ a3 * p2) * (p4 ^ a4 * p2) := by gcongr
        _ = _ := by ring
    have hmul := Nat.mul_lt_mul_of_pos_right habund (Nat.pow_pos (n := 3) (by omega : 0 < p2 - 1))
    have hfin : 2 * n1 * (p2 - 1) ^ 3 * (p2 ^ a2 * p3 ^ a3 * p4 ^ a4) <
        s1 * p2 ^ 3 * (p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by
      calc _ = 2 * (n1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) * (p2 - 1) ^ 3 := by ring
        _ < s1 * sig (p2 ^ a2) * sig (p3 ^ a3) * sig (p4 ^ a4) * (p2 - 1) ^ 3 := hmul
        _ = s1 * ((sig (p2 ^ a2) * sig (p3 ^ a3) * sig (p4 ^ a4)) * (p2 - 1) ^ 3) := by ring
        _ ≤ s1 * ((p2 ^ a2 * p3 ^ a3 * p4 ^ a4) * p2 ^ 3) := Nat.mul_le_mul_left s1 hprod
        _ = _ := by ring
    exact Nat.lt_of_mul_lt_mul_right hfin
  set n2 := n1 * p2 ^ a2
  set s2 := s1 * sig (p2 ^ a2)
  have hr3 : 2 * n2 * (p3 - 1) ^ 2 < s2 * p3 ^ 2 := by
    have b3 := sig_pp_mul_le (a := a3) hp3 (by omega) le_rfl
    have b4 := sig_pp_mul_le (a := a4) hp4 (by omega) (by omega : p3 ≤ p4)
    have hprod : (sig (p3 ^ a3) * sig (p4 ^ a4)) * (p3 - 1) ^ 2 ≤ (p3 ^ a3 * p4 ^ a4) * p3 ^ 2 := by
      calc _ = (sig (p3 ^ a3) * (p3 - 1)) * (sig (p4 ^ a4) * (p3 - 1)) := by ring
        _ ≤ (p3 ^ a3 * p3) * (p4 ^ a4 * p3) := by gcongr
        _ = _ := by ring
    have hmul := Nat.mul_lt_mul_of_pos_right habund (Nat.pow_pos (n := 2) (by omega : 0 < p3 - 1))
    have hfin : 2 * n2 * (p3 - 1) ^ 2 * (p3 ^ a3 * p4 ^ a4) <
        s2 * p3 ^ 2 * (p3 ^ a3 * p4 ^ a4) := by
      calc _ = 2 * (n2 * p3 ^ a3 * p4 ^ a4) * (p3 - 1) ^ 2 := by ring
        _ < s2 * sig (p3 ^ a3) * sig (p4 ^ a4) * (p3 - 1) ^ 2 := hmul
        _ = s2 * ((sig (p3 ^ a3) * sig (p4 ^ a4)) * (p3 - 1) ^ 2) := by ring
        _ ≤ s2 * ((p3 ^ a3 * p4 ^ a4) * p3 ^ 2) := Nat.mul_le_mul_left s2 hprod
        _ = _ := by ring
    exact Nat.lt_of_mul_lt_mul_right hfin
  have hne1 : ¬ (decide (BOUND21 ≤ nx * (p1 * p1 * p1 * p1)) ||
      decide (sx * (p1 * p1 * p1 * p1) ≤ 2 * nx * ((p1 - 1) * (p1 - 1) * (p1 - 1) * (p1 - 1)))) = true := by
    have e1 : p1 * p1 * p1 * p1 = p1 ^ 4 := by ring
    have e2 : (p1 - 1) * (p1 - 1) * (p1 - 1) * (p1 - 1) = (p1 - 1) ^ 4 := by ring
    have hlt1 : nx * (p1 * p1 * p1 * p1) < BOUND21 := by
      rw [e1]; exact lt_of_lt_of_le hp1_4 (by unfold BOUND21; norm_num)
    have hlt2 : 2 * nx * ((p1 - 1) * (p1 - 1) * (p1 - 1) * (p1 - 1)) < sx * (p1 * p1 * p1 * p1) := by
      rwa [e1, e2]
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le]
    exact ⟨hlt1, hlt2⟩
  have hne2 : ¬ (decide (p2 ≤ p1) || decide (BOUND21 ≤ n1 * (p2 * p2 * p2)) ||
      decide (s1 * (p2 * p2 * p2) ≤ 2 * n1 * ((p2 - 1) * (p2 - 1) * (p2 - 1)))) = true := by
    have e1 : p2 * p2 * p2 = p2 ^ 3 := by ring
    have e2 : (p2 - 1) * (p2 - 1) * (p2 - 1) = (p2 - 1) ^ 3 := by ring
    have hlt1 : n1 * (p2 * p2 * p2) < BOUND21 := by
      rw [e1]; exact lt_of_lt_of_le hp2_3 (by unfold BOUND21; norm_num)
    have hlt2 : 2 * n1 * ((p2 - 1) * (p2 - 1) * (p2 - 1)) < s1 * (p2 * p2 * p2) := by
      rwa [e1, e2]
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le]
    exact ⟨⟨h12, hlt1⟩, hlt2⟩
  have hne3 : ¬ (decide (p3 ≤ p2) || decide (BOUND21 ≤ n2 * (p3 * p3)) ||
      decide (s2 * (p3 * p3) ≤ 2 * n2 * ((p3 - 1) * (p3 - 1)))) = true := by
    have e1 : p3 * p3 = p3 ^ 2 := by ring
    have e2 : (p3 - 1) * (p3 - 1) = (p3 - 1) ^ 2 := by ring
    have hlt1 : n2 * (p3 * p3) < BOUND21 := by
      rw [e1]; exact lt_of_lt_of_le hp3_2 (by unfold BOUND21; norm_num)
    have hlt2 : 2 * n2 * ((p3 - 1) * (p3 - 1)) < s2 * (p3 * p3) := by
      rwa [e1, e2]
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le]
    exact ⟨⟨h23, hlt1⟩, hlt2⟩
  have hc1 := List.all_eq_true.mp hcheck _ hm1
  change (if _ then true else _) = true at hc1
  rw [if_neg hne1] at hc1
  have hc2 := List.all_eq_true.mp hc1 _ hm2
  change (if _ then true else _) = true at hc2
  rw [if_neg hne2] at hc2
  have hc3 := List.all_eq_true.mp hc2 _ hm3
  change (if _ then true else _) = true at hc3
  rw [if_neg hne3] at hc3
  set n3 := n2 * p3 ^ a3
  set s3 := s2 * sig (p3 ^ a3)
  have hc3' : checkOne n3 s3 p3 = true := hc3
  simp only [checkOne, if_neg (by omega : ¬ 2 * n3 ≤ s3), Bool.and_eq_true, BOUND21] at hc3'
  rcases hc3' with ⟨⟨hok_d2, hok_d22⟩, hok_a2⟩
  interval_cases a4
  · have hs4 : sig (p4 ^ 1) = p4 + 1 := by
      have := sig_prime_pow p4 1 hp4; simpa [Finset.sum_range_succ, add_comm] using this
    rw [hs4] at hdiff
    rw [pow_one] at hdiff hbound
    have hrem : 0 < 2 * n3 - s3 := by omega
    have check_d : ∀ d, s3 * (p4 + 1) = 2 * (n3 * p4) + d →
        ((decide (d < s3) && (s3 - d) % (2 * n3 - s3) == 0 &&
          decide (p3 < (s3 - d) / (2 * n3 - s3)) &&
          decide (n3 * ((s3 - d) / (2 * n3 - s3)) < 1000000000000000000000)) = false) → False := by
      intro d hd_eq hokd
      have hmul_eq : (2 * n3 - s3) * p4 = s3 - d := by
        have : s3 * p4 + s3 = 2 * n3 * p4 + d := by linarith
        rw [Nat.sub_mul]
        omega
      have hds3 : d < s3 := by
        have : 0 < (2 * n3 - s3) * p4 := Nat.mul_pos hrem hp4.pos
        omega
      have hmod : (s3 - d) % (2 * n3 - s3) = 0 := by rw [← hmul_eq]; simp
      have hdiv : (s3 - d) / (2 * n3 - s3) = p4 := by rw [← hmul_eq, Nat.mul_div_cancel_left _ hrem]
      rw [hdiv, hmod] at hokd
      have hbound' : n3 * p4 < 1000000000000000000000 := by norm_num at hbound ⊢; exact hbound
      simp only [hds3, h34, hbound', decide_true, beq_self_eq_true, Bool.and_self] at hokd
      exact Bool.noConfusion hokd
    rcases hdiff with h2 | h22
    · exact check_d 2 h2 (Bool.not_eq_true' _ |>.mp hok_d2)
    · exact check_d 22 h22 (Bool.not_eq_true' _ |>.mp hok_d22)
  · have hok4 : okBad (sig (p4 ^ 2)) = true := by
      have hq : 3 ∣ nx ∧ 5 ∣ nx ∧ 37 ∣ nx ∧ 43 ∣ nx ∧ 83 ∣ nx := by
        rcases hnx_eq with rfl | rfl <;> norm_num
      have hq_n : 3 ∣ n3 * p4 ^ 2 ∧ 5 ∣ n3 * p4 ^ 2 ∧ 37 ∣ n3 * p4 ^ 2 ∧
          43 ∣ n3 * p4 ^ 2 ∧ 83 ∣ n3 * p4 ^ 2 := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hq.1 _) _) _) _
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hq.2.1 _) _) _) _
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hq.2.2.1 _) _) _) _
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hq.2.2.2.1 _) _) _) _
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hq.2.2.2.2 _) _) _) _
      rcases hdiff with h2 | h22
      · exact okBad_of_dvd h2 (Or.inl rfl) hq_n.1 hq_n.2.1 hq_n.2.2.1 hq_n.2.2.2.1 hq_n.2.2.2.2
          (dvd_mul_left _ _)
      · exact okBad_of_dvd h22 (Or.inr rfl) hq_n.1 hq_n.2.1 hq_n.2.2.1 hq_n.2.2.2.1 hq_n.2.2.2.2
          (dvd_mul_left _ _)
    have hp4_131 : p4 ≤ 131 := ha2_p_le p4 p1 p2 p3 h89 h97 h101
      (lt_of_le_of_lt (by
        have heq : nx * p4 ^ 2 * p1 * p2 * p3 = nx * p1 * p2 * p3 * p4 ^ 2 := by ring
        rw [heq]
        calc nx * p1 * p2 * p3 * p4 ^ 2 ≤ nx * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ 2 := by gcongr
          _ = n3 * p4 ^ 2 := by ring) hbound)
    have hm4_t : (p4, p4 ^ 2, sig (p4 ^ 2)) ∈ cands.take 8 := by
      have hcheck8 : (List.range' 89 43).all (fun q =>
          !(isPrimeB q && okBad (1 + q + q * q)) || (cands.take 8).contains (q, q * q, 1 + q + q * q)) = true := by
        decide
      rw [List.all_eq_true] at hcheck8
      have hs : sig (p4 ^ 2) = 1 + p4 + p4 * p4 := by
        rw [sig_prime_pow p4 2 hp4]; norm_num [Finset.sum_range_succ]; ring
      have h := hcheck8 p4 (List.mem_range'.mpr ⟨p4 - 89, by omega, by omega⟩)
      rw [isPrimeB_of_prime hp4, show okBad (1 + p4 + p4 * p4) = true by rwa [← hs]] at h
      have hmem : (p4, p4 * p4, 1 + p4 + p4 * p4) ∈ cands.take 8 := by simpa using h
      rw [← hs] at hmem
      simpa [sq] using hmem
    have h4 := List.all_eq_true.mp hok_a2 _ hm4_t
    have hbound' : n3 * (p4 * p4) < 1000000000000000000000 := by
      have : n3 * (p4 * p4) = n3 * p4 ^ 2 := by ring
      rw [this]; exact hbound
    simp only [h34, sq, beq_self_eq_true, Bool.and_true, decide_true,
      hbound', Bool.not_true, Bool.false_or] at h4
    simp only [Bool.and_eq_true, bne_iff_ne] at h4
    rcases hdiff with h2 | h22
    · exact h4.1 (by rw [← sq]; linarith)
    · exact h4.2 (by rw [← sq]; linarith)

private lemma not_coprime_22_of_exps {e5 e37 e43 e83 : ℕ}
    (he5 : 2 ≤ e5) (he37 : 1 ≤ e37) (he43 : 1 ≤ e43) (he83 : 1 ≤ e83)
    (hb : 3 ^ 5 * 5 ^ e5 * 37 ^ e37 * 43 ^ e43 * 83 ^ e83 < 11134729232726) :
    (∃ q ∈ ([3, 5, 37, 43, 83] : List ℕ),
      q ∣ sig (3 ^ 5) * sig (5 ^ e5) * sig (37 ^ e37) * sig (43 ^ e43) * sig (83 ^ e83)) ∨
      (e5 = 2 ∧ e37 = 1 ∧ e43 = 1 ∧ e83 = 2) ∨ (e5 = 4 ∧ e37 = 1 ∧ e43 = 1 ∧ e83 = 2) := by
  have he5_ub : e5 ≤ 7 := by
    by_contra h
    have h1 : 5 ^ 8 ≤ 5 ^ e5 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 37 ≤ 37 ^ e37 := Nat.le_self_pow (by omega : e37 ≠ 0) 37
    have h3 : 43 ≤ 43 ^ e43 := Nat.le_self_pow (by omega : e43 ≠ 0) 43
    have h4 : 83 ≤ 83 ^ e83 := Nat.le_self_pow (by omega : e83 ≠ 0) 83
    have : 3 ^ 5 * 5 ^ 8 * 37 * 43 * 83 ≤ 3 ^ 5 * 5 ^ e5 * 37 ^ e37 * 43 ^ e43 * 83 ^ e83 := by gcongr
    have hval : (11134729232726 : ℕ) ≤ 3 ^ 5 * 5 ^ 8 * 37 * 43 * 83 := by norm_num
    omega
  have he37_ub : e37 ≤ 3 := by
    by_contra h
    have h1 : 5 ^ 2 ≤ 5 ^ e5 := Nat.pow_le_pow_right (by norm_num) he5
    have h2 : 37 ^ 4 ≤ 37 ^ e37 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 43 ≤ 43 ^ e43 := Nat.le_self_pow (by omega : e43 ≠ 0) 43
    have h4 : 83 ≤ 83 ^ e83 := Nat.le_self_pow (by omega : e83 ≠ 0) 83
    have : 3 ^ 5 * 5 ^ 2 * 37 ^ 4 * 43 * 83 ≤ 3 ^ 5 * 5 ^ e5 * 37 ^ e37 * 43 ^ e43 * 83 ^ e83 := by gcongr
    have hval : (11134729232726 : ℕ) ≤ 3 ^ 5 * 5 ^ 2 * 37 ^ 4 * 43 * 83 := by norm_num
    omega
  have he43_ub : e43 ≤ 3 := by
    by_contra h
    have h1 : 5 ^ 2 ≤ 5 ^ e5 := Nat.pow_le_pow_right (by norm_num) he5
    have h2 : 37 ≤ 37 ^ e37 := Nat.le_self_pow (by omega : e37 ≠ 0) 37
    have h3 : 43 ^ 4 ≤ 43 ^ e43 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h4 : 83 ≤ 83 ^ e83 := Nat.le_self_pow (by omega : e83 ≠ 0) 83
    have : 3 ^ 5 * 5 ^ 2 * 37 * 43 ^ 4 * 83 ≤ 3 ^ 5 * 5 ^ e5 * 37 ^ e37 * 43 ^ e43 * 83 ^ e83 := by gcongr
    have hval : (11134729232726 : ℕ) ≤ 3 ^ 5 * 5 ^ 2 * 37 * 43 ^ 4 * 83 := by norm_num
    omega
  have he83_ub : e83 ≤ 3 := by
    by_contra h
    have h1 : 5 ^ 2 ≤ 5 ^ e5 := Nat.pow_le_pow_right (by norm_num) he5
    have h2 : 37 ≤ 37 ^ e37 := Nat.le_self_pow (by omega : e37 ≠ 0) 37
    have h3 : 43 ≤ 43 ^ e43 := Nat.le_self_pow (by omega : e43 ≠ 0) 43
    have h4 : 83 ^ 4 ≤ 83 ^ e83 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : 3 ^ 5 * 5 ^ 2 * 37 * 43 * 83 ^ 4 ≤ 3 ^ 5 * 5 ^ e5 * 37 ^ e37 * 43 ^ e43 * 83 ^ e83 := by gcongr
    have hval : (11134729232726 : ℕ) ≤ 3 ^ 5 * 5 ^ 2 * 37 * 43 * 83 ^ 4 := by norm_num
    omega
  by_cases h83_1 : e83 = 1
  · left; refine ⟨3, by simp, ?_⟩
    subst h83_1
    have : sig (83 ^ 1) = 84 := by rw [sig_prime_pow 83 1 (by decide)]; simp [Finset.sum_range_succ]
    rw [this]; exact dvd_mul_of_dvd_right (by norm_num) _
  · by_cases h5_odd : e5 % 2 = 1
    · left; refine ⟨3, by simp, ?_⟩
      have h3_s : 3 ∣ sig (5 ^ e5) := by
        rw [sig_prime_pow 5 e5 (by decide)]
        interval_cases e5 <;> simp_all [Finset.sum_range_succ]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h3_s _) _) _) _
    · interval_cases e5 <;> interval_cases e83 <;> interval_cases e37 <;> interval_cases e43
      all_goals try (exfalso; omega)
      all_goals try (right; left; exact ⟨rfl, rfl, rfl, rfl⟩)
      all_goals try (right; right; exact ⟨rfl, rfl, rfl, rfl⟩)
      all_goals
        left
        rw [sig_prime_pow 3 5 (by decide), sig_prime_pow 5 _ (by decide),
            sig_prime_pow 37 _ (by decide), sig_prime_pow 43 _ (by decide),
            sig_prime_pow 83 _ (by decide)]
        exact ⟨3, by simp, by norm_num [Finset.sum_range_succ]⟩

def H1 : Prop :=
  let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  closes [(3,5,true),(5,2,false),(37,1,false),(43,1,false),(83,1,false)] 85 4 (10^21)

private lemma small_or_bad {d : ℕ} (h1 : 1 ≤ d) (h2 : d ≤ 22)
    (hnd : d ∉ ([2, 7, 11, 22] : List ℕ)) : d ∈ smallList := by
  have hlt_all : (List.range' 1 22).all (fun k =>
      decide (k ∈ ([2, 7, 11, 22] : List ℕ)) || decide (k ∈ smallList)) = true := by decide
  have h0 := List.all_eq_true.mp hlt_all d
    (List.mem_range'.mpr ⟨d - 1, by omega, by omega⟩)
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h0
  exact h0.resolve_left hnd

private lemma sub_eq_sub_two_mul {a b c : ℕ} (h : a + b = c) : a - b = c - 2 * b := by omega

private lemma sig_eq_2n_add_2_or_22 {k sp sg : ℕ}
    (hsum : sp + k = sg) (hab : k < sp) (h4 : 4 ∣ sg) (ho : Odd k)
    (hsmall : sp - k ∈ ([2, 7, 11, 22] : List ℕ)) :
    sg = 2 * k + 2 ∨ sg = 2 * k + 22 := by
  rcases h4 with ⟨m, hm⟩
  rcases ho with ⟨t, ht⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hsmall
  rcases hsmall with h | h | h | h <;> omega

private lemma nx_lt_bound {nx n : ℕ} (hmul : nx * (89 * 97 * 101 * 103) ≤ n) (hb : n < 10 ^ 21) :
    nx < 11134729232726 := by omega

private lemma spd_ge_of_6075 {m : ℕ} (hd : 6075 ∣ m) (hm : 0 < m) : 5209 ≤ spd m := by
  have h1 := sig_ge_of_dvd hd hm
  have hsm := spd_add_self m
  have hq : 6075 * (m / 6075) = m := Nat.mul_div_cancel' hd
  have hpos_q : 1 ≤ m / 6075 := by
    rcases Nat.eq_zero_or_pos (m / 6075) with h0 | hpos
    · rw [h0] at hq; omega
    · exact hpos
  rw [sig_6075] at h1
  omega

private lemma cov_35_5k : ∀ k : ℕ, Cov (3 ^ 5 * 5 ^ (2 + k)) := by
  intro k
  induction k with
  | zero => simpa [show (3 ^ 5 * 5 ^ 2 : ℕ) = 6075 by norm_num] using cov_6075
  | succ k ih =>
    set m := 3 ^ 5 * 5 ^ (2 + k)
    have hm_eq : 3 ^ 5 * 5 ^ (2 + (k + 1)) = 5 * m := by simp only [m]; ring
    rw [hm_eq]
    have h6m : 6075 ∣ m := by
      rw [show (6075 : ℕ) = 3 ^ 5 * 5 ^ 2 by norm_num]
      exact Nat.mul_dvd_mul_left _ (Nat.pow_dvd_pow 5 (Nat.le_add_right 2 k))
    have hm_pos : 0 < m := by positivity
    have hspd_m : 5209 ≤ spd m := spd_ge_of_6075 h6m hm_pos
    have hsig_5m : sig (5 * m) = 364 + 5 * sig m := by
      have hcop_35 : Nat.Coprime (3 ^ 5) (5 ^ (2 + k)) :=
        ((Nat.coprime_primes (by decide) (by decide)).mpr (by decide)).pow 5 (2 + k)
      have hcop_35' : Nat.Coprime (3 ^ 5) (5 ^ (2 + k + 1)) :=
        ((Nat.coprime_primes (by decide) (by decide)).mpr (by decide)).pow 5 (2 + k + 1)
      have h5eq : 5 * m = 3 ^ 5 * 5 ^ (2 + k + 1) := by simp only [m]; ring
      rw [h5eq, sig_mul_coprime hcop_35', sig_mul_coprime hcop_35]
      have hs35 : sig (3 ^ 5) = 364 := by
        rw [sig_prime_pow 3 5 (by decide)]; norm_num [Finset.sum_range_succ]
      have hs5 : sig (5 ^ (2 + k + 1)) = 1 + 5 * sig (5 ^ (2 + k)) := by
        rw [sig_prime_pow 5 (2 + k + 1) (by decide), sig_prime_pow 5 (2 + k) (by decide)]
        rw [Finset.sum_range_succ']
        simp [Finset.mul_sum, pow_succ', add_comm]
      rw [hs35, hs5]; ring
    have hspd_5m : spd (5 * m) = 364 + 5 * spd m := by
      have h1 := spd_add_self m
      have h2 := spd_add_self (5 * m)
      omega
    have hmono : ∀ x, ProperSS m x → ProperSS (5 * m) x := by
      rintro x ⟨T, hT, rfl⟩
      refine ⟨T, ?_, rfl⟩
      intro d hd
      have hd' := hT hd
      rw [Nat.mem_properDivisors] at hd' ⊢
      exact ⟨dvd_mul_of_dvd_right hd'.1 5, by omega⟩
    have hmid : ∀ z, 127 ≤ z → z ≤ 5 * spd m - 115 → ProperSS (5 * m) z := by
      intro z hz1 hz2
      have hrem : ∃ r, r ∈ ([0, 1, 12, 3, 4] : List ℕ) ∧ z % 5 = r % 5 ∧ r ≤ 12 := by
        have : z % 5 < 5 := Nat.mod_lt z (by norm_num)
        interval_cases (z % 5)
        · exact ⟨0, by decide, by norm_num, by norm_num⟩
        · exact ⟨1, by decide, by norm_num, by norm_num⟩
        · exact ⟨12, by decide, by norm_num, by norm_num⟩
        · exact ⟨3, by decide, by norm_num, by norm_num⟩
        · exact ⟨4, by decide, by norm_num, by norm_num⟩
      rcases hrem with ⟨r, hr_mem, hrmod, hr12⟩
      have hb_eq : r + 5 * ((z - r) / 5) = z := by omega
      set b := (z - r) / 5
      have hb_lo : 23 ≤ b := by omega
      have hb_hi : b ≤ spd m - 23 := by omega
      rcases ih.1 b hb_lo hb_hi with ⟨T, hT, hsumT⟩
      have hR : ∃ R : Finset ℕ, R ⊆ ({1, 3, 9} : Finset ℕ) ∧ ∑ x ∈ R, x = r := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr_mem
        rcases hr_mem with rfl | rfl | rfl | rfl | rfl
        · exact ⟨∅, by decide, by decide⟩
        · exact ⟨{1}, by decide, by decide⟩
        · exact ⟨{3, 9}, by decide, by decide⟩
        · exact ⟨{3}, by decide, by decide⟩
        · exact ⟨{1, 3}, by decide, by decide⟩
      rcases hR with ⟨R, hRsub, hsumR⟩
      let T5 := T.image (5 * ·)
      have hdisj : Disjoint R T5 := by
        rw [Finset.disjoint_left]
        intro x hxR hxT
        rcases Finset.mem_image.mp hxT with ⟨y, _, rfl⟩
        have hx139 := hRsub hxR
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx139
        rcases hx139 with h | h | h <;> omega
      refine ⟨R ∪ T5, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_union.mp hx with hxR | hxT
        · have hx139 := hRsub hxR
          rw [Nat.mem_properDivisors]
          have h3m : 3 ^ 5 ∣ m := dvd_mul_right _ _
          have hxm : x ∣ 5 * m := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx139
            rcases hx139 with rfl | rfl | rfl
            · exact one_dvd _
            · exact dvd_mul_of_dvd_right (dvd_trans (by norm_num : 3 ∣ 3 ^ 5) h3m) 5
            · exact dvd_mul_of_dvd_right (dvd_trans (by norm_num : 9 ∣ 3 ^ 5) h3m) 5
          have hxlt : x < 5 * m := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx139
            have : 6075 ≤ m := Nat.le_of_dvd hm_pos h6m
            rcases hx139 with rfl | rfl | rfl <;> omega
          exact ⟨hxm, hxlt⟩
        · rcases Finset.mem_image.mp hxT with ⟨y, hy, rfl⟩
          have hy' := hT hy
          rw [Nat.mem_properDivisors] at hy' ⊢
          exact ⟨Nat.mul_dvd_mul_left 5 hy'.1, by omega⟩
      · rw [Finset.sum_union hdisj, hsumR, Finset.sum_image (fun a _ b _ h => by omega),
          ← Finset.mul_sum, hsumT, hb_eq]
    refine ⟨fun z hz1 hz2 => ?_, fun x hx => hmono x (ih.2 x hx)⟩
    by_cases h1 : z ≤ spd m - 23
    · exact hmono z (ih.1 z hz1 h1)
    · by_cases h2 : z ≤ 5 * spd m - 115
      · exact hmid z (by omega) h2
      · have hsub := hmono (spd (5 * m) - z) (ih.1 (spd (5 * m) - z) (by omega) (by omega))
        have := properSS_sub hsub
        rwa [Nat.sub_sub_self (by omega)] at this

private lemma two_mul_lt_of_lt_spd {a b c : ℕ} (hsum : b + a = c) (hab : a < b) : 2 * a < c := by omega

private lemma sig_lt_two_mul_of_spd {a b c : ℕ} (hsum : b + a = c) (hdef : b < a) : c < 2 * a := by omega

private lemma h1_finish
    {n nx e5 e37 e43 e83 p1 a1 p2 a2 p3 a3 p4 a4 : ℕ}
    (hn_eq : n = nx * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)
    (hnx_def : nx = 3 ^ 5 * 5 ^ e5 * 37 ^ e37 * 43 ^ e43 * 83 ^ e83)
    (he2_le : 2 ≤ e5) (he3_le : 1 ≤ e37) (he4_le : 1 ≤ e43) (he5_le : 1 ≤ e83)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (h89 : 89 ≤ p1) (h97 : 97 ≤ p2) (h101 : 101 ≤ p3) (h103 : 103 ≤ p4)
    (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (ha1 : 0 < a1) (ha2 : 0 < a2) (ha3 : 0 < a3) (ha4 : 0 < a4)
    (hbound : n < 10 ^ 21) (hab : n < spd n)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hd_2_22 : sig n = 2 * n + 2 ∨ sig n = 2 * n + 22)
    (hcop_pp : ∀ q1 q2 e1 e2, q1.Prime → q2.Prime → q1 ≠ q2 → Nat.Coprime (q1 ^ e1) (q2 ^ e2))
    (hcop_nx_p : ∀ p a, p.Prime → 89 ≤ p → Nat.Coprime nx (p ^ a))
    (hsig_nx : sig nx = sig (3 ^ 5) * sig (5 ^ e5) * sig (37 ^ e37) * sig (43 ^ e43) * sig (83 ^ e83))
    (hsig_n : sig n = sig nx * sig (p1 ^ a1) * sig (p2 ^ a2) * sig (p3 ^ a3) * sig (p4 ^ a4)) :
    False := by
  have hnx_ub : nx < 11134729232726 := by
    have hys : 89 * 97 * 101 * 103 ≤ p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
      calc 89 * 97 * 101 * 103 ≤ p1 * p2 * p3 * p4 := by gcongr
        _ ≤ p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
          gcongr
          · exact Nat.le_self_pow (Nat.ne_of_gt ha1) p1
          · exact Nat.le_self_pow (Nat.ne_of_gt ha2) p2
          · exact Nat.le_self_pow (Nat.ne_of_gt ha3) p3
          · exact Nat.le_self_pow (Nat.ne_of_gt ha4) p4
    have hmul : nx * (89 * 97 * 101 * 103) ≤ n := by
      rw [hn_eq]; calc nx * (89 * 97 * 101 * 103) ≤ nx * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by gcongr
        _ = _ := by ring
    exact nx_lt_bound hmul hbound
  have hcase := not_coprime_22_of_exps he2_le he3_le he4_le he5_le (hnx_def ▸ hnx_ub)
  rcases hcase with ⟨q, hq_mem, hq_sig⟩ | ⟨he5_eq, he37_eq, he43_eq, he83_eq⟩ | ⟨he5_eq, he37_eq, he43_eq, he83_eq⟩
  · have hq_n : q ∣ n := by
      rw [hn_eq, hnx_def]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq_mem
      rcases hq_mem with rfl | rfl | rfl | rfl | rfl
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (dvd_pow_self 3 (by omega)) _) _) _) _) _) _) _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (dvd_mul_of_dvd_right (dvd_pow_self 5 (by omega)) _) _) _) _) _) _) _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (dvd_mul_of_dvd_right (dvd_pow_self 37 (by omega)) _) _) _) _) _) _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left
            (dvd_mul_of_dvd_right (dvd_pow_self 43 (by omega)) _) _) _) _) _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_right (dvd_pow_self 83 (by omega)) _) _) _) _) _
    have hq_sn : q ∣ sig n := by
      rw [hsig_n, hsig_nx]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hq_sig _) _) _) _
    have hq_d : q ∣ 2 ∨ q ∣ 22 := by
      rcases hd_2_22 with h2 | h22
      · left; rw [show (2 : ℕ) = sig n - 2 * n by omega]; exact Nat.dvd_sub hq_sn (dvd_mul_of_dvd_right hq_n 2)
      · right; rw [show (22 : ℕ) = sig n - 2 * n by omega]; exact Nat.dvd_sub hq_sn (dvd_mul_of_dvd_right hq_n 2)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq_mem
    rcases hq_mem with rfl | rfl | rfl | rfl | rfl <;> omega
  · subst he5_eq he37_eq he43_eq he83_eq
    have hnx_val : nx = 66584423925 := by rw [hnx_def]; norm_num
    have hsx_val : sig nx = 131558531104 := by
      rw [hsig_nx, sig_prime_pow 3 5 (by decide), sig_prime_pow 5 2 (by decide),
          sig_prime_pow 37 1 (by decide), sig_prime_pow 43 1 (by decide), sig_prime_pow 83 2 (by decide)]
      norm_num [Finset.sum_range_succ]
    have hdef3 : sig nx * sig (p1 ^ a1) * sig (p2 ^ a2) * sig (p3 ^ a3) <
        2 * (nx * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := by
      have hd_mem : nx * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 ∈ n.properDivisors := by
        rw [Nat.mem_properDivisors, hn_eq]
        refine ⟨dvd_mul_right _ _, ?_⟩
        have hpa : 1 < p4 ^ a4 := by
          calc 1 < p4 := hp4.one_lt
            _ = p4 ^ 1 := (pow_one p4).symm
            _ ≤ p4 ^ a4 := Nat.pow_le_pow_right hp4.pos ha4
        have hd_pos : 0 < nx * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
          rw [hnx_val]; positivity
        nlinarith
      have hdef := hprim _ hd_mem
      have hspd_d := spd_add_self (nx * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
      have hsig_d : sig (nx * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) =
          sig nx * sig (p1 ^ a1) * sig (p2 ^ a2) * sig (p3 ^ a3) := by
        rw [sig_mul_coprime (by
          apply Nat.Coprime.mul_left; apply Nat.Coprime.mul_left
          · exact hcop_nx_p p3 a3 hp3 (by omega)
          · exact hcop_pp _ _ _ _ hp1 hp3 (by omega)
          · exact hcop_pp _ _ _ _ hp2 hp3 (by omega))]
        rw [sig_mul_coprime (by
          apply Nat.Coprime.mul_left
          · exact hcop_nx_p p2 a2 hp2 (by omega)
          · exact hcop_pp _ _ _ _ hp1 hp2 (by omega))]
        rw [sig_mul_coprime (hcop_nx_p p1 a1 hp1 h89)]
      unfold Nat.Deficient at hdef
      have hdef' : spd (nx * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) < nx * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := hdef
      exact hsig_d ▸ sig_lt_two_mul_of_spd hspd_d hdef'
    have hq_n : 3 ∣ n ∧ 5 ∣ n ∧ 37 ∣ n ∧ 43 ∣ n ∧ 83 ∣ n := by
      rw [hn_eq, hnx_val]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by norm_num) _) _) _) _
    have hok : ∀ t, t ∣ sig n → okBad t = true := fun t ht => by
      rcases hd_2_22 with h2 | h22
      · exact okBad_of_dvd h2 (Or.inl rfl) hq_n.1 hq_n.2.1 hq_n.2.2.1 hq_n.2.2.2.1 hq_n.2.2.2.2 ht
      · exact okBad_of_dvd h22 (Or.inr rfl) hq_n.1 hq_n.2.1 hq_n.2.2.1 hq_n.2.2.2.1 hq_n.2.2.2.2 ht
    have h2n_lt : 2 * n < sig n := two_mul_lt_of_lt_spd (spd_add_self n) hab
    have hbound' := hbound
    have hdef3' := hdef3
    have hsig_n' := hsig_n
    rw [hsx_val] at hsig_n' hdef3'
    rw [hn_eq, hnx_val] at hbound' h2n_lt hsig_n'
    rw [hnx_val] at hdef3'
    have hd_2_22' := hd_2_22
    rw [hn_eq, hnx_val, hsig_n'] at hd_2_22'
    exact kill_2112_or_4112 checkTriples_2112 (Or.inl rfl) hp1 hp2 hp3 hp4 h89 h97 h101 h103
      h12 h23 h34 ha1 ha2 ha3 ha4 hbound' (hsig_n' ▸ h2n_lt) hdef3' hd_2_22'
      (hok _ (by rw [hsig_n]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _))
      (hok _ (by rw [hsig_n]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _))
      (hok _ (by rw [hsig_n]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _))
  · subst he5_eq he37_eq he43_eq he83_eq
    have hnx_val : nx = 1664610598125 := by rw [hnx_def]; norm_num
    have hsx_val : sig nx = 3314426219104 := by
      rw [hsig_nx, sig_prime_pow 3 5 (by decide), sig_prime_pow 5 4 (by decide),
          sig_prime_pow 37 1 (by decide), sig_prime_pow 43 1 (by decide), sig_prime_pow 83 2 (by decide)]
      norm_num [Finset.sum_range_succ]
    have hdef3 : sig nx * sig (p1 ^ a1) * sig (p2 ^ a2) * sig (p3 ^ a3) <
        2 * (nx * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := by
      have hd_mem : nx * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 ∈ n.properDivisors := by
        rw [Nat.mem_properDivisors, hn_eq]
        refine ⟨dvd_mul_right _ _, ?_⟩
        have hpa : 1 < p4 ^ a4 := by
          calc 1 < p4 := hp4.one_lt
            _ = p4 ^ 1 := (pow_one p4).symm
            _ ≤ p4 ^ a4 := Nat.pow_le_pow_right hp4.pos ha4
        have hd_pos : 0 < nx * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
          rw [hnx_val]; positivity
        nlinarith
      have hdef := hprim _ hd_mem
      have hspd_d := spd_add_self (nx * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
      have hsig_d : sig (nx * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) =
          sig nx * sig (p1 ^ a1) * sig (p2 ^ a2) * sig (p3 ^ a3) := by
        rw [sig_mul_coprime (by
          apply Nat.Coprime.mul_left; apply Nat.Coprime.mul_left
          · exact hcop_nx_p p3 a3 hp3 (by omega)
          · exact hcop_pp _ _ _ _ hp1 hp3 (by omega)
          · exact hcop_pp _ _ _ _ hp2 hp3 (by omega))]
        rw [sig_mul_coprime (by
          apply Nat.Coprime.mul_left
          · exact hcop_nx_p p2 a2 hp2 (by omega)
          · exact hcop_pp _ _ _ _ hp1 hp2 (by omega))]
        rw [sig_mul_coprime (hcop_nx_p p1 a1 hp1 h89)]
      unfold Nat.Deficient at hdef
      change spd _ < _ at hdef
      omega
    have hq_n : 3 ∣ n ∧ 5 ∣ n ∧ 37 ∣ n ∧ 43 ∣ n ∧ 83 ∣ n := by
      rw [hn_eq, hnx_val]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by norm_num) _) _) _) _
    have hok : ∀ t, t ∣ sig n → okBad t = true := fun t ht => by
      rcases hd_2_22 with h2 | h22
      · exact okBad_of_dvd h2 (Or.inl rfl) hq_n.1 hq_n.2.1 hq_n.2.2.1 hq_n.2.2.2.1 hq_n.2.2.2.2 ht
      · exact okBad_of_dvd h22 (Or.inr rfl) hq_n.1 hq_n.2.1 hq_n.2.2.1 hq_n.2.2.2.1 hq_n.2.2.2.2 ht
    have h2n_lt : 2 * n < sig n := two_mul_lt_of_lt_spd (spd_add_self n) hab
    have hbound' := hbound
    have hdef3' := hdef3
    have hsig_n' := hsig_n
    rw [hsx_val] at hsig_n' hdef3'
    rw [hn_eq, hnx_val] at hbound' h2n_lt hsig_n'
    rw [hnx_val] at hdef3'
    have hd_2_22' := hd_2_22
    rw [hn_eq, hnx_val, hsig_n'] at hd_2_22'
    exact kill_2112_or_4112 checkTriples_4112 (Or.inr rfl) hp1 hp2 hp3 hp4 h89 h97 h101 h103
      h12 h23 h34 ha1 ha2 ha3 ha4 hbound' (hsig_n' ▸ h2n_lt) hdef3' hd_2_22'
      (hok _ (by rw [hsig_n]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _))
      (hok _ (by rw [hsig_n]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _))
      (hok _ (by rw [hsig_n]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _))

theorem h1_proof : H1 := by
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨_, hpw⟩
  dsimp only
  intro hbound hweird hprim
  -- Destructure xs and ys
  rcases xs with _ | ⟨⟨q1, e3⟩, _ | ⟨⟨q2, e5⟩, _ | ⟨⟨q3, e37⟩, _ | ⟨⟨q4, e43⟩, _ | ⟨⟨q5, e83⟩, _ | ⟨_, _⟩⟩⟩⟩⟩⟩
  · cases hxs
  · cases hxs with | cons _ hxs => cases hxs
  · cases hxs with | cons _ hxs => cases hxs with | cons _ hxs => cases hxs
  · cases hxs with | cons _ hxs => cases hxs with | cons _ hxs => cases hxs with | cons _ hxs => cases hxs
  · cases hxs with | cons _ hxs => cases hxs with | cons _ hxs => cases hxs with | cons _ hxs => cases hxs with | cons _ hxs => cases hxs
  swap
  · cases hxs with | cons _ hxs => cases hxs with | cons _ hxs => cases hxs with | cons _ hxs => cases hxs with | cons _ hxs => cases hxs with | cons _ hxs => cases hxs
  rcases hxs with _ | ⟨h1, hxs⟩
  rcases hxs with _ | ⟨h2, hxs⟩
  rcases hxs with _ | ⟨h3, hxs⟩
  rcases hxs with _ | ⟨h4, hxs⟩
  rcases hxs with _ | ⟨h5, _⟩
  rcases h1 with ⟨_, hq1, _, he1_eq⟩
  rcases h2 with ⟨_, hq2, he2_le, _⟩
  rcases h3 with ⟨_, hq3, he3_le, _⟩
  rcases h4 with ⟨_, hq4, he4_le, _⟩
  rcases h5 with ⟨_, hq5, he5_le, _⟩
  simp only at hq1 hq2 hq3 hq4 hq5 he1_eq he2_le he3_le he4_le he5_le
  have he1_5 : e3 = 5 := (he1_eq trivial).symm
  have hq1' : q1 = 3 := hq1.symm
  have hq2' : q2 = 5 := hq2.symm
  have hq3' : q3 = 37 := hq3.symm
  have hq4' : q4 = 43 := hq4.symm
  have hq5' : q5 = 83 := hq5.symm
  subst hq1' hq2' hq3' hq4' hq5' he1_5
  cases ys with | nil => simp at hlen | cons y1 ys =>
  cases ys with | nil => simp at hlen | cons y2 ys =>
  cases ys with | nil => simp at hlen | cons y3 ys =>
  cases ys with | nil => simp at hlen | cons y4 ys =>
  cases ys with | cons _ _ => simp at hlen | nil =>
  rcases y1 with ⟨p1, a1⟩; rcases y2 with ⟨p2, a2⟩; rcases y3 with ⟨p3, a3⟩; rcases y4 with ⟨p4, a4⟩
  simp only [List.foldr_cons, List.foldr_nil] at hys
  rcases hys with ⟨h85, _, hp1, _, ha1, hcut2, _, hp2, _, ha2, hcut3, _, hp3, _, ha3, hcut4, _, hp4, _, ha4, _⟩
  have h12 : p1 < p2 := by omega
  have h23 : p2 < p3 := by omega
  have h34 : p3 < p4 := by omega
  obtain ⟨h89, h97, h101, h103⟩ := prime_ge_steps hp1 hp2 hp3 hp4 h85 h12 h23 h34
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one] at hbound hweird hprim
  set n := 3 ^ 5 * (5 ^ e5 * (37 ^ e37 * (43 ^ e43 * (83 ^ e83 *
      (p1 ^ a1 * (p2 ^ a2 * (p3 ^ a3 * p4 ^ a4))))))) with hn_def
  set nx := 3 ^ 5 * 5 ^ e5 * 37 ^ e37 * 43 ^ e43 * 83 ^ e83 with hnx_def
  have hn_eq : n = nx * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by rw [hn_def, hnx_def]; ring
  -- Coprimality helpers
  have hcop_pp : ∀ q1 q2 e1 e2, q1.Prime → q2.Prime → q1 ≠ q2 → Nat.Coprime (q1 ^ e1) (q2 ^ e2) :=
    fun q1 q2 e1 e2 h1 h2 hne => ((Nat.coprime_primes h1 h2).mpr hne).pow e1 e2
  have hp_gt : ∀ p, 89 ≤ p → p ≠ 3 ∧ p ≠ 5 ∧ p ≠ 37 ∧ p ≠ 43 ∧ p ≠ 83 := fun p h => by omega
  have ⟨np1_3, np1_5, np1_37, np1_43, np1_83⟩ := hp_gt p1 h89
  have ⟨np2_3, np2_5, np2_37, np2_43, np2_83⟩ := hp_gt p2 (by omega)
  have ⟨np3_3, np3_5, np3_37, np3_43, np3_83⟩ := hp_gt p3 (by omega)
  have ⟨np4_3, np4_5, np4_37, np4_43, np4_83⟩ := hp_gt p4 (by omega)
  -- Exact sig factorization
  have hsig_nx : sig nx = sig (3 ^ 5) * sig (5 ^ e5) * sig (37 ^ e37) * sig (43 ^ e43) * sig (83 ^ e83) := by
    rw [hnx_def]
    rw [sig_mul_coprime (by
      apply Nat.Coprime.mul_left; apply Nat.Coprime.mul_left; apply Nat.Coprime.mul_left
      · exact hcop_pp _ _ _ _ (by decide) (by decide) (by decide)
      · exact hcop_pp _ _ _ _ (by decide) (by decide) (by decide)
      · exact hcop_pp _ _ _ _ (by decide) (by decide) (by decide)
      · exact hcop_pp _ _ _ _ (by decide) (by decide) (by decide))]
    rw [sig_mul_coprime (by
      apply Nat.Coprime.mul_left; apply Nat.Coprime.mul_left
      · exact hcop_pp _ _ _ _ (by decide) (by decide) (by decide)
      · exact hcop_pp _ _ _ _ (by decide) (by decide) (by decide)
      · exact hcop_pp _ _ _ _ (by decide) (by decide) (by decide))]
    rw [sig_mul_coprime (by
      apply Nat.Coprime.mul_left
      · exact hcop_pp _ _ _ _ (by decide) (by decide) (by decide)
      · exact hcop_pp _ _ _ _ (by decide) (by decide) (by decide))]
    rw [sig_mul_coprime (hcop_pp _ _ _ _ (by decide) (by decide) (by decide))]
  have hcop_nx_p : ∀ p a, p.Prime → 89 ≤ p → Nat.Coprime nx (p ^ a) := by
    intro p a hp hlo
    rw [hnx_def]
    apply Nat.Coprime.mul_left; apply Nat.Coprime.mul_left; apply Nat.Coprime.mul_left; apply Nat.Coprime.mul_left
    · exact hcop_pp _ _ _ _ (by decide) hp (by omega)
    · exact hcop_pp _ _ _ _ (by decide) hp (by omega)
    · exact hcop_pp _ _ _ _ (by decide) hp (by omega)
    · exact hcop_pp _ _ _ _ (by decide) hp (by omega)
    · exact hcop_pp _ _ _ _ (by decide) hp (by omega)
  have hsig_n : sig n = sig nx * sig (p1 ^ a1) * sig (p2 ^ a2) * sig (p3 ^ a3) * sig (p4 ^ a4) := by
    rw [hn_eq]
    rw [sig_mul_coprime (by
      apply Nat.Coprime.mul_left; apply Nat.Coprime.mul_left; apply Nat.Coprime.mul_left
      · exact hcop_nx_p p4 a4 hp4 (by omega)
      · exact hcop_pp _ _ _ _ hp1 hp4 (by omega)
      · exact hcop_pp _ _ _ _ hp2 hp4 (by omega)
      · exact hcop_pp _ _ _ _ hp3 hp4 (by omega))]
    rw [sig_mul_coprime (by
      apply Nat.Coprime.mul_left; apply Nat.Coprime.mul_left
      · exact hcop_nx_p p3 a3 hp3 (by omega)
      · exact hcop_pp _ _ _ _ hp1 hp3 (by omega)
      · exact hcop_pp _ _ _ _ hp2 hp3 (by omega))]
    rw [sig_mul_coprime (by
      apply Nat.Coprime.mul_left
      · exact hcop_nx_p p2 a2 hp2 (by omega)
      · exact hcop_pp _ _ _ _ hp1 hp2 (by omega))]
    rw [sig_mul_coprime (hcop_nx_p p1 a1 hp1 h89)]
  -- Build Cov n by applying cov_mul_prime_pow step by step!
  have hspd_ge : ∀ m, 6075 ∣ m → 0 < m → 5209 ≤ spd m := fun _ hd hm => spd_ge_of_6075 hd hm
  have hcov_step : ∀ {m p e}, Cov m → 6075 ∣ m → p.Prime → Nat.Coprime m (p ^ e) →
      3 ≤ p → 0 < e → 2 * p ≤ spd m - 45 → Cov (m * p ^ e) := by
    intro m p e hc h6 hp hcop hp3 he hbp
    have hnd : ¬ p ∣ m := fun hd => by
      have : p ∣ Nat.gcd m (p ^ e) := Nat.dvd_gcd hd (dvd_pow_self p (by omega))
      rw [hcop.gcd_eq_one] at this
      exact hp.not_dvd_one this
    exact cov_mul_prime_pow hc h6 hp hnd hp3 he hbp
  have h6075_5 : 6075 ∣ 3 ^ 5 * 5 ^ e5 := by
    rw [show (6075 : ℕ) = 3 ^ 5 * 5 ^ 2 by norm_num]
    exact Nat.mul_dvd_mul_left _ (Nat.pow_dvd_pow 5 he2_le)
  have hm0 : Cov (3 ^ 5 * 5 ^ e5) := by
    have heq : 3 ^ 5 * 5 ^ e5 = 3 ^ 5 * 5 ^ (2 + (e5 - 2)) := by
      rw [Nat.add_sub_cancel' he2_le]
    rw [heq]; exact cov_35_5k (e5 - 2)
  have h37_cop : Nat.Coprime (3 ^ 5 * 5 ^ e5) (37 ^ e37) :=
    Nat.Coprime.mul_left (hcop_pp _ _ _ _ (by decide) (by decide) (by decide))
      (hcop_pp _ _ _ _ (by decide) (by decide) (by decide))
  have hm1 : Cov (3 ^ 5 * 5 ^ e5 * 37 ^ e37) :=
    hcov_step hm0 h6075_5 (by decide) h37_cop (by omega) he3_le
      (by have := hspd_ge _ h6075_5 (by positivity); omega)
  have h6075_m1 : 6075 ∣ 3 ^ 5 * 5 ^ e5 * 37 ^ e37 := dvd_mul_of_dvd_left h6075_5 _
  have h43_cop : Nat.Coprime (3 ^ 5 * 5 ^ e5 * 37 ^ e37) (43 ^ e43) :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (hcop_pp _ _ _ _ (by decide) (by decide) (by decide))
      (hcop_pp _ _ _ _ (by decide) (by decide) (by decide)))
      (hcop_pp _ _ _ _ (by decide) (by decide) (by decide))
  have hm2 : Cov (3 ^ 5 * 5 ^ e5 * 37 ^ e37 * 43 ^ e43) :=
    hcov_step hm1 h6075_m1 (by decide) h43_cop (by omega) he4_le
      (by have := hspd_ge _ h6075_m1 (by positivity); omega)
  have h6075_m2 : 6075 ∣ 3 ^ 5 * 5 ^ e5 * 37 ^ e37 * 43 ^ e43 := dvd_mul_of_dvd_left h6075_m1 _
  have h83_cop : Nat.Coprime (3 ^ 5 * 5 ^ e5 * 37 ^ e37 * 43 ^ e43) (83 ^ e83) :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (hcop_pp _ _ _ _ (by decide) (by decide) (by decide))
      (hcop_pp _ _ _ _ (by decide) (by decide) (by decide)))
      (hcop_pp _ _ _ _ (by decide) (by decide) (by decide)))
      (hcop_pp _ _ _ _ (by decide) (by decide) (by decide))
  have hm_nx : Cov nx :=
    hcov_step hm2 h6075_m2 (by decide) h83_cop (by omega) he5_le
      (by have := hspd_ge _ h6075_m2 (by positivity); omega)
  have h6075_nx : 6075 ∣ nx := dvd_mul_of_dvd_left h6075_m2 _
  have hnx_min : 802221975 ≤ nx := by
    rw [hnx_def]
    calc 802221975 = 3 ^ 5 * 5 ^ 2 * 37 ^ 1 * 43 ^ 1 * 83 ^ 1 := by norm_num
      _ ≤ 3 ^ 5 * 5 ^ e5 * 37 ^ e37 * 43 ^ e43 * 83 ^ e83 := by gcongr <;> norm_num
  have hspd_nx : 600000000 ≤ spd nx := by
    have h1 := sig_ge_of_dvd h6075_nx (by omega)
    have hsm := spd_add_self nx
    have hq : 6075 * (nx / 6075) = nx := Nat.mul_div_cancel' h6075_nx
    have hq_ge : 132053 ≤ nx / 6075 := by omega
    rw [sig_6075] at h1
    omega
  have hp_ub_all : p1 ≤ 2000000 ∧ p2 ≤ 2000000 ∧ p3 ≤ 2000000 ∧ p4 ≤ 2000000 := by
    have ha1p : p1 ≤ p1 ^ a1 := by
      calc p1 = p1 ^ 1 := (pow_one p1).symm
        _ ≤ p1 ^ a1 := Nat.pow_le_pow_right hp1.pos ha1
    have ha2p : p2 ≤ p2 ^ a2 := by
      calc p2 = p2 ^ 1 := (pow_one p2).symm
        _ ≤ p2 ^ a2 := Nat.pow_le_pow_right hp2.pos ha2
    have ha3p : p3 ≤ p3 ^ a3 := by
      calc p3 = p3 ^ 1 := (pow_one p3).symm
        _ ≤ p3 ^ a3 := Nat.pow_le_pow_right hp3.pos ha3
    have ha4p : p4 ≤ p4 ^ a4 := by
      calc p4 = p4 ^ 1 := (pow_one p4).symm
        _ ≤ p4 ^ a4 := Nat.pow_le_pow_right hp4.pos ha4
    have h3 : n < 10 ^ 21 := by rwa [hn_def] at hbound
    have hbase : 802221975 * 89 * 97 * 101 = 699483813327675 := by norm_num
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h1 : nx * p1 * 89 * 97 * 101 ≤ n := by
        rw [hn_eq]
        calc nx * p1 * 89 * 97 * 101 ≤ nx * p1 * p2 * p3 * p4 := by gcongr <;> omega
          _ ≤ nx * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by gcongr
      have h2 : 802221975 * 89 * 97 * 101 * p1 ≤ n := by
        calc _ = 802221975 * p1 * 89 * 97 * 101 := by ring
          _ ≤ nx * p1 * 89 * 97 * 101 := by gcongr
          _ ≤ n := h1
      rw [hbase] at h2; omega
    · have h1 : nx * p2 * 89 * 97 * 101 ≤ n := by
        rw [hn_eq]
        calc nx * p2 * 89 * 97 * 101 = nx * 89 * p2 * 97 * 101 := by ring
          _ ≤ nx * p1 * p2 * p3 * p4 := by gcongr <;> omega
          _ ≤ nx * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by gcongr
      have h2 : 802221975 * 89 * 97 * 101 * p2 ≤ n := by
        calc _ = 802221975 * p2 * 89 * 97 * 101 := by ring
          _ ≤ nx * p2 * 89 * 97 * 101 := by gcongr
          _ ≤ n := h1
      rw [hbase] at h2; omega
    · have h1 : nx * p3 * 89 * 97 * 101 ≤ n := by
        rw [hn_eq]
        calc nx * p3 * 89 * 97 * 101 = nx * 89 * 97 * p3 * 101 := by ring
          _ ≤ nx * p1 * p2 * p3 * p4 := by gcongr <;> omega
          _ ≤ nx * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by gcongr
      have h2 : 802221975 * 89 * 97 * 101 * p3 ≤ n := by
        calc _ = 802221975 * p3 * 89 * 97 * 101 := by ring
          _ ≤ nx * p3 * 89 * 97 * 101 := by gcongr
          _ ≤ n := h1
      rw [hbase] at h2; omega
    · have h1 : nx * p4 * 89 * 97 * 101 ≤ n := by
        rw [hn_eq]
        calc nx * p4 * 89 * 97 * 101 = nx * 89 * 97 * 101 * p4 := by ring
          _ ≤ nx * p1 * p2 * p3 * p4 := by gcongr <;> omega
          _ ≤ nx * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by gcongr
      have h2 : 802221975 * 89 * 97 * 101 * p4 ≤ n := by
        calc _ = 802221975 * p4 * 89 * 97 * 101 := by ring
          _ ≤ nx * p4 * 89 * 97 * 101 := by gcongr
          _ ≤ n := h1
      rw [hbase] at h2; omega
  have hcov_1 : Cov (nx * p1 ^ a1) :=
    hcov_step hm_nx h6075_nx hp1 (hcop_nx_p p1 a1 hp1 h89) (by omega) ha1
      (by have := hp_ub_all.1; omega)
  have h6075_1 : 6075 ∣ nx * p1 ^ a1 := dvd_mul_of_dvd_left h6075_nx _
  have hspd_1 : 600000000 ≤ spd (nx * p1 ^ a1) := by
    have hle : nx * 1 ≤ nx * p1 ^ a1 := Nat.mul_le_mul_left nx (Nat.one_le_pow _ _ hp1.pos)
    have h1 := sig_ge_of_dvd h6075_1 (by omega)
    have hsm := spd_add_self (nx * p1 ^ a1)
    have hq : 6075 * (nx * p1 ^ a1 / 6075) = nx * p1 ^ a1 := Nat.mul_div_cancel' h6075_1
    have hq_ge : 132053 ≤ nx * p1 ^ a1 / 6075 := by omega
    rw [sig_6075] at h1; omega
  have hcov_2 : Cov (nx * p1 ^ a1 * p2 ^ a2) :=
    hcov_step hcov_1 h6075_1 hp2
      (Nat.Coprime.mul_left (hcop_nx_p p2 a2 hp2 (by omega)) (hcop_pp _ _ _ _ hp1 hp2 (by omega)))
      (by omega) ha2 (by have := hp_ub_all.2.1; omega)
  have h6075_2 : 6075 ∣ nx * p1 ^ a1 * p2 ^ a2 := dvd_mul_of_dvd_left h6075_1 _
  have hspd_2 : 600000000 ≤ spd (nx * p1 ^ a1 * p2 ^ a2) := by
    have hle : nx ≤ nx * p1 ^ a1 * p2 ^ a2 :=
      le_trans (by simpa using Nat.mul_le_mul_left nx (Nat.one_le_pow a1 p1 hp1.pos))
        (by simpa using Nat.mul_le_mul_left (nx * p1 ^ a1) (Nat.one_le_pow a2 p2 hp2.pos))
    have h1 := sig_ge_of_dvd h6075_2 (by omega)
    have hsm := spd_add_self (nx * p1 ^ a1 * p2 ^ a2)
    have hq : 6075 * (nx * p1 ^ a1 * p2 ^ a2 / 6075) = nx * p1 ^ a1 * p2 ^ a2 := Nat.mul_div_cancel' h6075_2
    have hq_ge : 132053 ≤ nx * p1 ^ a1 * p2 ^ a2 / 6075 := by omega
    rw [sig_6075] at h1; omega
  have hcov_3 : Cov (nx * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) :=
    hcov_step hcov_2 h6075_2 hp3
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left (hcop_nx_p p3 a3 hp3 (by omega))
        (hcop_pp _ _ _ _ hp1 hp3 (by omega))) (hcop_pp _ _ _ _ hp2 hp3 (by omega)))
      (by omega) ha3 (by have := hp_ub_all.2.2.1; omega)
  have h6075_3 : 6075 ∣ nx * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := dvd_mul_of_dvd_left h6075_2 _
  have hspd_3 : 600000000 ≤ spd (nx * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := by
    have hle : nx ≤ nx * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 :=
      le_trans (le_trans (by simpa using Nat.mul_le_mul_left nx (Nat.one_le_pow a1 p1 hp1.pos))
        (by simpa using Nat.mul_le_mul_left (nx * p1 ^ a1) (Nat.one_le_pow a2 p2 hp2.pos)))
        (by simpa using Nat.mul_le_mul_left (nx * p1 ^ a1 * p2 ^ a2) (Nat.one_le_pow a3 p3 hp3.pos))
    have h1 := sig_ge_of_dvd h6075_3 (by omega)
    have hsm := spd_add_self (nx * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
    have hq : 6075 * (nx * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 / 6075) = nx * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 :=
      Nat.mul_div_cancel' h6075_3
    have hq_ge : 132053 ≤ nx * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 / 6075 := by omega
    rw [sig_6075] at h1; omega
  have hcov_n : Cov n := by
    rw [hn_eq]
    exact hcov_step hcov_3 h6075_3 hp4
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
        (hcop_nx_p p4 a4 hp4 (by omega)) (hcop_pp _ _ _ _ hp1 hp4 (by omega)))
        (hcop_pp _ _ _ _ hp2 hp4 (by omega))) (hcop_pp _ _ _ _ hp3 hp4 (by omega)))
      (by omega) ha4 (by have := hp_ub_all.2.2.2; omega)
  -- Weirdness ⇒ sig n - 2 * n ∈ {2, 7, 11, 22}
  have hab : n < spd n := hweird.1
  have hn_pos : 0 < n := by rw [hn_eq]; positivity
  have hnot_pp : ¬ ProperSS n n := fun ⟨T, hT, hs⟩ => hweird.2 ⟨hn_pos, T, hT, hs⟩
  have hnot_diff : ¬ ProperSS n (spd n - n) := fun h => by
    have := properSS_sub h
    rw [Nat.sub_sub_self (by omega)] at this
    exact hnot_pp this
  have hsmall_d : spd n - n ∈ ([2, 7, 11, 22] : List ℕ) := by
    by_contra h
    by_cases h1 : 23 ≤ spd n - n
    · exact hnot_diff (hcov_n.1 (spd n - n) h1 (by have := hspd_ge n (hn_eq.symm ▸ dvd_mul_of_dvd_left h6075_3 _) hn_pos; omega))
    · have hle22 : spd n - n ≤ 22 := by omega
      have hpos : 1 ≤ spd n - n := by omega
      exact hnot_diff (hcov_n.2 _ (small_or_bad hpos hle22 h))
  -- mod 4: 4 | sig(3^5) | sig(n) and n is odd ⇒ spd n - n = 2 ∨ spd n - n = 22
  have hsig_diff : spd n - n = sig n - 2 * n := sub_eq_sub_two_mul (spd_add_self n)
  have h4_sig : 4 ∣ sig n := by
    have hs35 : sig (3 ^ 5) = 364 := by
      rw [sig_prime_pow 3 5 (by decide)]; norm_num [Finset.sum_range_succ]
    have h364 : 364 ∣ sig n := by
      rw [hsig_n, hsig_nx, hs35]
      refine dvd_mul_of_dvd_left ?_ _
      refine dvd_mul_of_dvd_left ?_ _
      refine dvd_mul_of_dvd_left ?_ _
      refine dvd_mul_of_dvd_left ?_ _
      refine dvd_mul_of_dvd_left ?_ _
      refine dvd_mul_of_dvd_left ?_ _
      refine dvd_mul_of_dvd_left ?_ _
      exact dvd_mul_right 364 _
    exact dvd_trans (by norm_num : 4 ∣ 364) h364
  have hn_odd : Odd n := by
    have hne1 : p1 ≠ 2 := Nat.ne_of_gt (lt_of_lt_of_le (by norm_num : 2 < 89) h89)
    have hne2 : p2 ≠ 2 := Nat.ne_of_gt (lt_of_lt_of_le (by norm_num : 2 < 97) h97)
    have hne3 : p3 ≠ 2 := Nat.ne_of_gt (lt_of_lt_of_le (by norm_num : 2 < 101) h101)
    have hne4 : p4 ≠ 2 := Nat.ne_of_gt (lt_of_lt_of_le (by norm_num : 2 < 103) h103)
    rw [hn_eq, hnx_def]
    exact ((((Odd.mul (Odd.mul (Odd.mul (Odd.mul (by decide : Odd (3 ^ 5))
      (Odd.pow (by decide))) (Odd.pow (by decide))) (Odd.pow (by decide))) (Odd.pow (by decide))).mul
      ((hp1.odd_of_ne_two hne1).pow)).mul ((hp2.odd_of_ne_two hne2).pow)).mul
      ((hp3.odd_of_ne_two hne3).pow)).mul ((hp4.odd_of_ne_two hne4).pow)
  have hd_2_22 : sig n = 2 * n + 2 ∨ sig n = 2 * n + 22 :=
    sig_eq_2n_add_2_or_22 (spd_add_self n) hab h4_sig hn_odd hsmall_d
  exact h1_finish hn_eq hnx_def he2_le he3_le he4_le he5_le hp1 hp2 hp3 hp4 h89 h97 h101 h103
    h12 h23 h34 ha1 ha2 ha3 ha4 (by simpa only [← hn_def] using hbound) hab hprim hd_2_22
    hcop_pp hcop_nx_p hsig_nx hsig_n

end ProofH1


theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 :=
  ProofH1.h1_proof
