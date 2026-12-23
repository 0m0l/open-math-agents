import OMAReductions.R_OeisA41_noPowerPartitionNumber_R1_H1_R1_H2_R1
import Mathlib

/-
# A carry-free check of partition numbers through 100000

Credit: @William7743 with OpenAI Codex.
This extends the proof through 5000 by @prathameshnium. The generating
function, pentagonal tree, extraction lemmas and Newton inversion
are adapted from that file:
https://github.com/lefttosolve2/open-math-agents/blob/bcf3a8555171b84eea3968d0033823ac8bfa497f/proofs/OeisA41.noPowerPartitionNumber.R1.H1.R1.H1.lean
The new finite target is from @ordinarybob in
https://github.com/lefttosolve2/open-math-agents/pull/189359.

Use radix 2^1184. A simultaneous induction avoids carrying without
requiring a global estimate for the partition function. Suppose every
earlier digit has been identified and verified below 2^1152. Euler's
identity has coefficients of magnitude at most one, so the next
partition number is below the radix. Read this digit from a prefix
of the inverse modulo a power of the radix and continue.

For every digit larger than one the kernel verifies a nonsquare
residue modulo a small integer. Each bit table is itself checked on
all residue classes. Segment checks bound the peak memory.
-/

namespace PartitionRange

open PowerSeries PowerSeries.WithPiTopology

def sgn (j : ℕ) : ℤ := if j % 2 = 0 then 1 else -1

/-- The pentagonal number of `j`. -/
def pP (j : ℕ) : ℕ := pentagonal (j : ℤ)

/-- The pentagonal number of `-j`. -/
def pN (j : ℕ) : ℕ := pentagonal (-(j : ℤ))

/-- The terms of index `j` and `-j` of the pentagonal series truncated at degree `N`, at `b`. -/
def term (N b j : ℕ) : ℤ :=
  sgn j * ((if pP j ≤ N then ((b ^ pP j : ℕ) : ℤ) else 0) +
    (if 0 < j ∧ pN j ≤ N then ((b ^ pN j : ℕ) : ℤ) else 0))

/-- `term N b j`, divided by `b ^ pP j`. -/
def leaf (N b j : ℕ) : ℤ :=
  sgn j * ((if pP j ≤ N then 1 else 0) +
    (if 0 < j ∧ pN j ≤ N then ((b ^ (pN j - pP j) : ℕ) : ℤ) else 0))

/-- A pair `(v, o)` with `v * b ^ o` the sum of `term N b j` for `lo ≤ j < lo + len`.
The balanced split keeps every intermediate number small. -/
def node (N b : ℕ) : ℕ → ℕ → ℕ → ℤ × ℕ
  | 0, lo, len => (∑ i ∈ Finset.range len, term N b (lo + i), 0)
  | d + 1, lo, len =>
    if len = 0 then (0, 0) else
    if len = 1 then (leaf N b lo, pP lo) else
    let l := node N b d lo (len / 2)
    let r := node N b d (lo + len / 2) (len - len / 2)
    let o := min l.2 r.2
    (l.1 * ((b ^ (l.2 - o) : ℕ) : ℤ) + r.1 * ((b ^ (r.2 - o) : ℕ) : ℤ), o)

/- Correctness of the tree -/

lemma pP_le_pN (j : ℕ) : pP j ≤ pN j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [pP, pN]
  · exact (pentagonal_lt_pentagonal_neg (by exact_mod_cast hj)).le

lemma leaf_spec (N b j : ℕ) : leaf N b j * ((b ^ pP j : ℕ) : ℤ) = term N b j := by
  have h := pP_le_pN j
  have hp : (b ^ pN j : ℕ) = b ^ (pN j - pP j) * b ^ pP j := by
    rw [← pow_add, Nat.sub_add_cancel h]
  unfold leaf term
  rw [hp]
  push_cast
  split_ifs <;> ring

lemma node_spec (N b : ℕ) (d : ℕ) : ∀ lo len : ℕ,
    (node N b d lo len).1 * ((b ^ (node N b d lo len).2 : ℕ) : ℤ) =
      ∑ i ∈ Finset.range len, term N b (lo + i) := by
  induction d with
  | zero => intro lo len; simp [node]
  | succ d ih =>
    intro lo len
    rw [node]
    split_ifs with h0 h1
    · simp [h0]
    · subst h1
      simpa using leaf_spec N b lo
    · dsimp only
      have hl := ih lo (len / 2)
      have hr := ih (lo + len / 2) (len - len / 2)
      set l := node N b d lo (len / 2)
      set r := node N b d (lo + len / 2) (len - len / 2)
      have hsplit : len = len / 2 + (len - len / 2) := by omega
      have hsum : ∑ i ∈ Finset.range len, term N b (lo + i) =
          ∑ i ∈ Finset.range (len / 2), term N b (lo + i) +
            ∑ i ∈ Finset.range (len - len / 2), term N b (lo + len / 2 + i) := by
        conv_lhs => rw [hsplit]
        rw [Finset.sum_range_add]
        simp only [add_assoc]
      rw [hsum]
      have e1 : ((b ^ (l.2 - min l.2 r.2) : ℕ) : ℤ) * ((b ^ min l.2 r.2 : ℕ) : ℤ) =
          ((b ^ l.2 : ℕ) : ℤ) := by
        rw [← Nat.cast_mul, ← pow_add, Nat.sub_add_cancel (min_le_left _ _)]
      have e2 : ((b ^ (r.2 - min l.2 r.2) : ℕ) : ℤ) * ((b ^ min l.2 r.2 : ℕ) : ℤ) =
          ((b ^ r.2 : ℕ) : ℤ) := by
        rw [← Nat.cast_mul, ← pow_add, Nat.sub_add_cancel (min_le_right _ _)]
      rw [← hl, ← hr]
      linear_combination l.1 * e1 + r.1 * e2

/- The pentagonal series, truncated and evaluated -/

lemma negOnePow_natCast (j : ℕ) : ((Int.negOnePow (j : ℤ) : ℤˣ) : ℤ) = sgn j := by
  unfold sgn
  split_ifs with h
  · rw [Int.negOnePow_even _ ((Int.even_coe_nat j).2 (Nat.even_iff.2 h))]; rfl
  · rw [Int.negOnePow_odd _ ((Int.odd_coe_nat j).2 (Nat.odd_iff.2 (by omega)))]; rfl

lemma coeff_pP (j : ℕ) : coeff (pP j) (pentagonalSeries ℤ) = sgn j := by
  rw [pP, coeff_pentagonalSeries_pentagonal]
  simp [negOnePow_natCast]

lemma coeff_pN (j : ℕ) : coeff (pN j) (pentagonalSeries ℤ) = sgn j := by
  rw [pN, coeff_pentagonalSeries_pentagonal, Int.negOnePow_neg]
  simp [negOnePow_natCast]

lemma abs_coeff_le_one (i : ℕ) : |coeff i (pentagonalSeries ℤ)| ≤ 1 := by
  by_cases hi : i ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := hi
    rw [coeff_pentagonalSeries_pentagonal]
    rcases Int.even_or_odd k with h | h
    · rw [Int.negOnePow_even _ h]; simp
    · rw [Int.negOnePow_odd _ h]; simp
  · rw [coeff_pentagonalSeries_eq_zero _ hi]; simp

lemma pP_inj : Function.Injective pP := fun a c h => by
  have := pentagonal_injective h
  exact_mod_cast this

lemma pN_inj : Function.Injective pN := fun a c h => by
  have := pentagonal_injective h
  have : (a : ℤ) = c := by linarith
  exact_mod_cast this

/-- The truncated pentagonal series at `b`, as a sparse sum. -/
lemma sum_reindex (N J b : ℕ) (hJ1 : N < pentagonal ((J : ℤ) + 1))
    (hJ2 : N < pentagonal (-((J : ℤ) + 1))) :
    ∑ i ∈ Finset.range (N + 1), coeff i (pentagonalSeries ℤ) * (b : ℤ) ^ i =
      ∑ j ∈ Finset.range (J + 1), term N b j := by
  set P := pentagonalSeries ℤ
  set A := ((Finset.range (J + 1)).filter (fun j => pP j ≤ N)).image pP
  set B := ((Finset.range (J + 1)).filter (fun j => 0 < j ∧ pN j ≤ N)).image pN
  have hA : ∑ j ∈ Finset.range (J + 1), (if pP j ≤ N then sgn j * ((b ^ pP j : ℕ) : ℤ) else 0) =
      ∑ i ∈ A, coeff i P * (b : ℤ) ^ i := by
    rw [Finset.sum_image (fun x _ y _ h => pP_inj h), Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp [P, coeff_pP]
  have hB : ∑ j ∈ Finset.range (J + 1),
      (if 0 < j ∧ pN j ≤ N then sgn j * ((b ^ pN j : ℕ) : ℤ) else 0) =
      ∑ i ∈ B, coeff i P * (b : ℤ) ^ i := by
    rw [Finset.sum_image (fun x _ y _ h => pN_inj h), Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp [P, coeff_pN]
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro i hiA hiB
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hiA
    obtain ⟨c, hc, hac⟩ := Finset.mem_image.1 hiB
    have hc0 := (Finset.mem_filter.1 hc).2.1
    have h := pentagonal_injective hac
    omega
  have hterm : ∀ j, term N b j = (if pP j ≤ N then sgn j * ((b ^ pP j : ℕ) : ℤ) else 0) +
      (if 0 < j ∧ pN j ≤ N then sgn j * ((b ^ pN j : ℕ) : ℤ) else 0) := by
    intro j; unfold term; split_ifs <;> ring
  rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_add_distrib, hA, hB,
    ← Finset.sum_union hdisj]
  symm
  apply Finset.sum_subset
  · intro i hi
    rcases Finset.mem_union.1 hi with h | h
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h
      exact Finset.mem_range.2 (by have := (Finset.mem_filter.1 ha).2; omega)
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h
      exact Finset.mem_range.2 (by have := (Finset.mem_filter.1 ha).2.2; omega)
  · intro i hi hni
    have hiN : i ≤ N := by have := Finset.mem_range.1 hi; omega
    by_contra hne
    have hc : coeff i P ≠ 0 := left_ne_zero_of_mul hne
    have hr : i ∈ Set.range pentagonal := by
      by_contra h
      exact hc (coeff_pentagonalSeries_eq_zero _ h)
    obtain ⟨k, rfl⟩ := hr
    rcases le_or_gt 0 k with hk | hk
    · obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = j := ⟨k.toNat, by omega⟩
      have hjJ : j ≤ J := by
        by_contra hjJ
        have := pentagonal_strictMonoOn.monotoneOn (a := (J : ℤ) + 1) (b := (j : ℤ))
          (by simp only [Set.mem_Ici]; positivity) (by simp) (by omega)
        omega
      apply hni
      apply Finset.mem_union_left
      exact Finset.mem_image.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hiN⟩, rfl⟩
    · obtain ⟨c, rfl⟩ : ∃ c : ℕ, k = -(c : ℤ) := ⟨(-k).toNat, by omega⟩
      have hc0 : 0 < c := by omega
      have hcJ : c ≤ J := by
        by_contra hcJ
        have := pentagonal_strictAntiOn.antitoneOn (a := -(c : ℤ)) (b := -((J : ℤ) + 1))
          (by simp only [Set.mem_Iic]; omega) (by simp only [Set.mem_Iic]; omega) (by omega)
        omega
      apply hni
      apply Finset.mem_union_right
      exact Finset.mem_image.2
        ⟨c, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hc0, hiN⟩, rfl⟩

/- Reading coefficients off as digits -/

lemma digits_aux (b : ℤ) (hb : 0 < b) : ∀ (L : ℕ) (d : ℕ → ℤ), (∀ i < L, 0 ≤ d i ∧ d i < b) →
    0 ≤ ∑ i ∈ Finset.range L, d i * b ^ i ∧ ∑ i ∈ Finset.range L, d i * b ^ i < b ^ L ∧
      ∀ m < L, (∑ i ∈ Finset.range L, d i * b ^ i) / b ^ m % b = d m := by
  intro L
  induction L with
  | zero => intro d _; simp
  | succ L ih =>
    intro d hd
    obtain ⟨h0, h1, h2⟩ := ih (fun i => d (i + 1)) (fun i hi => hd (i + 1) (by omega))
    set S := ∑ i ∈ Finset.range L, d (i + 1) * b ^ i
    have hsum : ∑ i ∈ Finset.range (L + 1), d i * b ^ i = d 0 + b * S := by
      rw [Finset.sum_range_succ', Finset.mul_sum]
      simp only [pow_succ, pow_zero, mul_one]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    obtain ⟨hd0, hd1⟩ := hd 0 (by omega)
    rw [hsum]
    refine ⟨by positivity, ?_, ?_⟩
    · have : S ≤ b ^ L - 1 := by omega
      calc d 0 + b * S ≤ (b - 1) + b * (b ^ L - 1) := by nlinarith
        _ = b ^ (L + 1) - 1 := by ring
        _ < b ^ (L + 1) := by omega
    · intro m hm
      rcases m with _ | m
      · rw [pow_zero, Int.ediv_one, Int.add_mul_emod_self_left]
        exact Int.emod_eq_of_lt hd0 hd1
      · have hdiv : (d 0 + b * S) / b = S := by
          rw [Int.add_mul_ediv_left _ _ hb.ne', Int.ediv_eq_zero_of_lt hd0 hd1, zero_add]
        rw [pow_succ', ← Int.ediv_ediv_of_nonneg hb.le, hdiv]
        exact h2 m (by omega)

/- The generating function -/

lemma partitionNumber_eq_card (n : ℕ) :
    (Nat.partitionNumber n : ℤ) = ((Nat.Partition.restricted n (fun _ => True)).card : ℤ) := by
  simp [Nat.partitionNumber, Nat.Partition.restricted]

lemma gf : PowerSeries.mk (fun n => (Nat.partitionNumber n : ℤ)) * pentagonalSeries ℤ = 1 := by
  have h1 : PowerSeries.mk (fun n => (Nat.partitionNumber n : ℤ)) =
      PowerSeries.mk (fun n => ((Nat.Partition.restricted n (fun _ => True)).card : ℤ)) := by
    ext n
    simp only [coeff_mk]
    exact partitionNumber_eq_card n
  rw [h1, Nat.Partition.powerSeriesMk_card_restricted_eq_tprod ℤ (fun _ => True),
    ← tprod_one_sub_X_pow ℤ,
    ← (Nat.Partition.multipliable_powerSeriesMk_card_restricted ℤ (fun _ => True)).tprod_mul
      (multipliable_one_sub_X_pow ℤ)]
  simp only [↓reduceIte, pow_mul]
  conv in fun b ↦ _ =>
    ext b
    rw [tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (by simp)]
  exact tprod_one

lemma eval_trunc_gen (f : PowerSeries ℤ) (N : ℕ) (x : ℤ) :
    (trunc (N + 1) f).eval x = ∑ i ∈ Finset.range (N + 1), coeff i f * x ^ i := by
  rw [Polynomial.eval_eq_sum_range' (natDegree_trunc_lt _ N)]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [coeff_trunc, if_pos (Finset.mem_range.1 hi)]

/-- The truncated generating function times the truncated pentagonal series is `1` modulo
`b ^ (N + 1)`, after substituting `X = b`. -/
lemma kronecker_inverse (N : ℕ) (b : ℤ) :
    b ^ (N + 1) ∣ (∑ i ∈ Finset.range (N + 1), (Nat.partitionNumber i : ℤ) * b ^ i) *
      (∑ i ∈ Finset.range (N + 1), coeff i (pentagonalSeries ℤ) * b ^ i) - 1 := by
  set PG := PowerSeries.mk (fun n => (Nat.partitionNumber n : ℤ)) with hPG
  have hcoef : ∀ d < N + 1,
      (trunc (N + 1) PG * trunc (N + 1) (pentagonalSeries ℤ) - 1).coeff d = 0 := by
    intro d hd
    have h := trunc_trunc_mul_trunc (n := N + 1) PG (pentagonalSeries ℤ)
    rw [gf, trunc_one] at h
    have h' := congrArg (fun q : Polynomial ℤ => q.coeff d) h
    simp only [coeff_trunc, if_pos hd, ← Polynomial.coe_mul, Polynomial.coeff_coe] at h'
    rw [Polynomial.coeff_sub, h', sub_self]
  have hdvd := Polynomial.eval_dvd (x := b) (Polynomial.X_pow_dvd_iff.mpr hcoef)
  simp only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_one, eval_trunc_gen] at hdvd
  simpa [hPG] using hdvd

theorem next_bound (k D : ℕ) (small : ∀ i < k, Nat.partitionNumber i < D) :
    Nat.partitionNumber k ≤ k * D + 1 := by
  let P := PowerSeries.mk (fun n => (Nat.partitionNumber n : ℤ))
  let E := pentagonalSeries ℤ
  have h := congrArg (coeff k) (show P * E = 1 from gf)
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i P * coeff j E),Finset.sum_range_succ,coeff_one] at h
  have c : coeff 0 E = 1 := by
    simpa [pP,sgn,pentagonal] using coeff_pP 0
  simp only [P,coeff_mk,Nat.sub_self,c,mul_one] at h
  have bound : -(k:ℤ)*D ≤ ∑ i ∈ Finset.range k,
      (Nat.partitionNumber i : ℤ) * coeff (k-i) E := by
    have b (i : ℕ) (hi : i ∈ Finset.range k) :
        -(D:ℤ) ≤ (Nat.partitionNumber i : ℤ) * coeff (k-i) E := by
      have low : (-1:ℤ) ≤ coeff (k-i) E := (abs_le.mp (abs_coeff_le_one (k-i))).1
      have less := small i (Finset.mem_range.mp hi)
      have nn := Int.natCast_nonneg (Nat.partitionNumber i)
      nlinarith
    simpa [Finset.sum_const] using (Finset.sum_le_sum b)
  have hi : (Nat.partitionNumber k : ℤ) ≤ (k:ℤ)*D + 1 := by
    split at h <;> linarith
  exact_mod_cast hi

lemma mod_pow_digit (b y h m : ℕ) (hm : m < h) : y % b ^ h / b ^ m % b = y / b ^ m % b := by
  have e : b ^ h = b ^ m * b ^ (h - m) := by rw [← pow_add, Nat.add_sub_of_le hm.le]
  rw [e, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (dvd_pow_self b (by omega))]

/-- It suffices to control the prefix ending at the digit being read. -/
lemma prefix_digit (b N k y : ℕ) (pos : 0 < b) (le : k ≤ N)
    (d : ℕ → ℕ)
    (cong : (∑ i ∈ Finset.range (N+1), d i * b^i) ≡ y [MOD b^(N+1)])
    (small : ∀ i ≤ k, d i < b) : y / b^k % b = d k := by
  have same := cong.of_dvd (pow_dvd_pow b (Nat.succ_le_succ le))
  rw [← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_succ le)] at same
  have multiple : b^(k+1) ∣ ∑ i ∈ Finset.Ico (k+1) (N+1), d i * b^i := by
    apply Finset.dvd_sum
    intro i h
    exact dvd_mul_of_dvd_right (pow_dvd_pow b (Finset.mem_Ico.mp h).1) _
  have pref : (∑ i ∈ Finset.range (k+1), d i * b^i) ≡ y [MOD b^(k+1)] := by
    exact (Nat.ModEq.add_left _ (Nat.modEq_zero_iff_dvd.mpr multiple)).symm.trans same
  let z := ∑ i ∈ Finset.range (k+1), d i * b^i
  have read := (digits_aux (b:ℤ) (by exact_mod_cast pos) (k+1) (fun i => (d i:ℤ))
    (fun i hi => ⟨Int.natCast_nonneg _,by exact_mod_cast small i (by omega)⟩)).2.2
      k (Nat.lt_succ_self _)
  have dig : z / b^k % b = d k := by
    apply Int.ofNat_inj.mp
    unfold z
    push_cast
    exact read
  rw [← mod_pow_digit b y (k+1) k (by omega),← pref,
    mod_pow_digit b z (k+1) k (by omega)]
  exact dig

theorem unpack (b D N y : ℕ) (cong : (∑ i ∈ Finset.range (N+1),
      Nat.partitionNumber i * b^i) ≡ y [MOD b^(N+1)])
    (margin : N*D + 1 < b) (cert : ∀ i ≤ N, y/b^i%b < D) :
    ∀ k ≤ N, y/b^k%b = Nat.partitionNumber k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro le
    apply prefix_digit b N k y (by omega) le _ cong
    intro i hi
    have prev (j) (hj : j < i) : Nat.partitionNumber j < D := by
      rw [← ih j (by omega) (by omega)]
      exact cert j (by omega)
    apply lt_of_le_of_lt (next_bound i D prev)
    exact lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_right D (hi.trans le)) _) margin

/-- A bit is set precisely on the square residues used by the test.
The proof only requires that a square can never fail this test. -/
def may (m mask d : ℕ) : Bool := mask.testBit (d%m)

def possible (d : ℕ) : Bool :=
  may 960 0x200000200001002000002000202000200001200010002000002000203000200000210000002010002000202000211000200000002001002000212000200000200001002010003000202000201001200000002000002010202000200000210000002000003000202000210000200010002001002010213 d &&
  may 1001 0x91000042002418a0100488110018014064010200108800c00301280c18228042020058004020411100102002400a100400a81021800408408032010085040030608001902a402000008184240401120140000014013044828002000100c0088324108050800807200809002442060010190260010122041002c14213 d &&
  may 323 0x20853400e2003c1816880a4221020401898041b02232116400bc8857020aa301500828c58460b0213 d &&
  may 667 0x5000b0a6224144150209298011590a448a0448240812d002319080038044408081a205231d0226380081780900884230200663c100d38289078430480866a204c53c000a384011708640814c52001823812253 d &&
  may 1147 0x10180432240a842240741e00108a30b100d459120000a6e484402d0104a211801907100408896800700ec88022113000001a1202a000e48511884106a098021d07252010892a08100e4c9068043820c04022432056200611a0c108a0d9920847a62438022c0065021080aa2d1001445970002866c08401c1400e211a921041002418870840240c9c002835212010693 d &&
  may 1763 0x24802800c536300600c4a2102040731498040819328a088000ce430100046d82002006079941080191e420a50008366016a006431822502068981488001c0e029018832304420a003000800522088118018840c0a50185803016a026b100035022540000a8109ac40814109b4001220e43230034050249400a83994ca00141c52030002026e1302100435c84142028ba840ac41c1f6201480223a20221003459c048020a8ca00d0041d07000a0803a38211031050414a01020c80a9418c40505620a488382a40323104058820960008d014da44050a020b1082a10613 d &&
  may 2491 0x350004029b084a2606203410504c1003002080902a8098015090351c0080a324e03ae00406498425c2020012a9290430190153490860004c06ba00502c0440740020d9301200025192610190042204a25800004280c4b2c0020511a12d8401102241190828100087280054408c0e38000888020070425090703100868304ea01800d4688945400008990a1aa80240305030d0002300aa5380090088147680120c0080eb84251a20420708222446033010c4280c08180180490a14c04000b24419a0062064ca72c100020184d3820a819009668435180440cb00603240260610842c95033020a8192a98180151204135c08402204a5ba0044041d072c0100103a8c38421010011560822140c80aa10c42880460401a009120230024130643810808360ca71c00c068944538202001188628430130302d3 d &&
  may 3599 0x60000212108a442441000432446021086040a40a211181000a050859009401824029238046c0305081013602500206940008d01b1081308010ca01400038210292440c4207cd201420a40060386840a51521080931480520b001804798002046c020607400000a18060712e48400591001b09c14800242101c4090a100044006ce22452804806071600a6900a10c033989510204208105980b9050002048e620748280020e066402c0100041f218909a2020100e119080412402064c0246208d0800b1e44261142100051d011980b2000124b9099446801028670066825882010a2406511300800258901a280210205282914544410502125408ac0040280402e415310c0900811d22b20183420128b014c4001850216688c8820c92800a10431001e29400582222181e30801245004104c92002002c886021cc080411a004113c4940a096218381b10a0404c0105c4700500840800e826482814b1041731084900a40103a38923000404301cd40512000806088ee02cd0010000435411c2000218323b909b0420420781504468a50000788e4a25052004132441512220008187212b805240002cf105540a98000906c0aec0581081431c05520362100a59923b d

def limit : ℕ := 2^1152

def okSq (d : ℕ) : Bool :=
  decide (d < limit) && (d == 1 || !(possible d))

theorem sieve_sound (m mask : ℕ) (positive : 0 < m)
    (checked : (List.range m).all (fun t => may m mask (t^2)) = true)
    (a : ℕ) : may m mask (a^2) = true := by
  have test := List.all_eq_true.mp checked (a % m) (List.mem_range.mpr (Nat.mod_lt a positive))
  unfold may at *
  rwa [Nat.pow_mod]

theorem square_passes (a : ℕ) : possible (a^2) = true := by
  unfold possible
  simp only [Bool.and_eq_true]
  repeat' first | constructor | exact sieve_sound _ _ (by decide) (by decide +kernel) a

lemma nonsquare_of_ok (d : ℕ) (h : okSq d = true) :
    d < limit ∧ ¬ ∃ c : ℕ, 1 < c ∧ c ^ 2 = d := by
  simp only [okSq,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,beq_iff_eq] at h
  refine ⟨h.1,?_⟩
  rintro ⟨c,hc,rfl⟩
  rcases h.2 with small | notok
  · nlinarith
  · simp [square_passes] at notok

def newt (e : ℤ) (b N : ℕ) : ℕ → ℕ → ℤ → ℤ
  | 0, _, y => y
  | s + 1, m, y =>
    let m' := min (2 * m) (N + 1)
    let M : ℤ := ((b ^ m' : ℕ) : ℤ)
    newt e b N s m' (y * (2 - e % M * y) % M)

def N0 : ℕ := 100000

/-- The number of pentagonal index pairs below the degree. -/
def J0 : ℕ := 258

/-- The base of the substitution. -/
def bb : ℕ := 2 ^ 1184

/-- `E(bb)`, the truncated pentagonal series at `bb`. -/
def Ev : ℤ := (node N0 bb 20 0 (J0 + 1)).1 * ((bb ^ (node N0 bb 20 0 (J0 + 1)).2 : ℕ) : ℤ)

/-- The modulus `bb ^ (N0 + 1)`. -/
def BB : ℤ := ((bb ^ (N0 + 1) : ℕ) : ℤ)

/-- The inverse of `E(bb)` modulo `BB`. -/
def xinv : ℤ := newt Ev bb N0 17 1 1

def chk (b f : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (motive:=fun _ => ℕ → ℕ → Bool) (fun _ _ => false)
    (fun _ prev len y =>
      if len ≤ 1 then okSq (y % b)
      else
        let l := len/2
        let p := b^l
        prev l (y%p) && prev (len-l) (y/p)) f

def invOK : Bool :=
  decide (0 ≤ xinv) && decide (xinv < BB) && decide (Ev*xinv % BB = 1)

def segment (i : ℕ) : Bool :=
  let lo := i*6251
  let len := min 6251 (N0+1-lo)
  chk bb 16 len ((xinv.toNat / bb^lo) % bb^len)

lemma chk_spec (b : ℕ) : ∀ f len y, chk b f len y = true →
    ∀ m < len, okSq (y / b ^ m % b) = true := by
  intro f
  induction f with
  | zero => intro len y h; simp [chk] at h
  | succ f ih =>
    intro len y h m hm
    simp only [chk] at h
    split_ifs at h with hl
    · obtain rfl : m = 0 := by omega
      simpa using h
    · rw [Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := h
      by_cases hmh : m < len / 2
      · have := ih _ _ h1 m hmh
        rwa [mod_pow_digit b y (len / 2) m hmh] at this
      · have := ih _ _ h2 (m - len / 2) (by omega)
        rwa [Nat.div_div_eq_div_mul, ← pow_add, Nat.add_sub_of_le (by omega)] at this

theorem coverage (table : ∀ i : Fin 16, segment i.val = true) :
    ∀ k ≤ N0, okSq (xinv.toNat / bb^k % bb) = true := by
  intro k hk
  let i : Fin 16 := ⟨k/6251, by unfold N0 at hk;omega⟩
  have h := table i
  let lo := i.val*6251
  let len := min 6251 (N0+1-lo)
  have le : lo ≤ k := Nat.div_mul_le_self k 6251
  have lt : k-lo < len := by
    dsimp [lo,len,i]
    omega
  have s := chk_spec bb 16 len ((xinv.toNat / bb^lo) % bb^len) h (k-lo) lt
  rw [mod_pow_digit _ _ _ _ lt,Nat.div_div_eq_div_mul,← pow_add,Nat.add_sub_of_le le] at s
  exact s

lemma bb_pos : 1 < bb := by decide +kernel

lemma Ev_eq : Ev = ∑ i ∈ Finset.range (N0 + 1), coeff i (pentagonalSeries ℤ) * (bb : ℤ) ^ i := by
  have h := node_spec N0 bb 20 0 (J0 + 1)
  simp only [zero_add] at h
  unfold Ev
  rw [sum_reindex N0 J0 bb (by decide) (by decide)]
  exact h

theorem real_partition (hInv : invOK = true) (good : ∀ k ≤ N0, okSq (xinv.toNat / bb^k % bb) = true)
    (k : ℕ) (hk : k ≤ N0) :
    ¬ ∃ c : ℕ, 1 < c ∧ c ^ 2 = Nat.partitionNumber k := by
  simp only [invOK,Bool.and_eq_true,decide_eq_true_eq] at hInv
  obtain ⟨⟨h0,_⟩,h2⟩ := hInv
  have hx : (xinv.toNat : ℤ) = xinv := Int.toNat_of_nonneg h0
  have hBB : BB = (bb : ℤ) ^ (N0 + 1) := by rw [BB,Nat.cast_pow]
  have hB1 : (1 : ℤ) < BB := by
    rw [BB]
    exact_mod_cast Nat.one_lt_pow (by norm_num [N0]) bb_pos
  let P := ∑ i ∈ Finset.range (N0+1), (Nat.partitionNumber i : ℤ) * (bb:ℤ)^i
  have e1 : P * Ev ≡ 1 [ZMOD BB] := by
    rw [hBB,Ev_eq]
    exact (Int.modEq_iff_dvd.mpr (kronecker_inverse N0 bb)).symm
  have e2 : Ev * xinv ≡ 1 [ZMOD BB] := by
    unfold Int.ModEq
    rw [h2,Int.emod_eq_of_lt (by norm_num) hB1]
  have e3 : P ≡ xinv [ZMOD BB] := by
    calc
      P = P * 1 := (mul_one _).symm
      _ ≡ P * (Ev * xinv) [ZMOD BB] := (e2.mul_left P).symm
      _ = (P * Ev) * xinv := (mul_assoc _ _ _).symm
      _ ≡ 1 * xinv [ZMOD BB] := e1.mul_right xinv
      _ = xinv := one_mul _
  have congr : (∑ i ∈ Finset.range (N0+1), Nat.partitionNumber i * bb^i)
      ≡ xinv.toNat [MOD bb^(N0+1)] := by
    apply Int.natCast_modEq_iff.mp
    rw [hx,← show BB = ((bb^(N0+1) : ℕ):ℤ) from rfl]
    push_cast
    exact e3
  have margin : N0 * limit + 1 < bb := by unfold bb N0 limit;decide +kernel
  have eq := unpack bb limit N0 xinv.toNat congr margin
    (fun i hi => (nonsquare_of_ok _ (good i hi)).1) k hk
  rw [← eq]
  exact (nonsquare_of_ok _ (good k hk)).2

theorem inv_true : invOK = true := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem segments : ∀ i : Fin 16, segment i.val = true := by
  intro i
  fin_cases i <;> decide +kernel

/-- The finite theorem also covers the earlier range from 0 to 5000. -/
theorem no_square (k : ℕ) (hk : k ≤ 100000) :
    ¬ ∃ b : ℕ, 1 < b ∧ b^2 = Nat.partitionNumber k :=
  real_partition inv_true (coverage segments) k hk

end PartitionRange

theorem OMA.solution : OMA.R_OeisA41_noPowerPartitionNumber_R1_H1_R1_H2_R1.H3 := by
  intro k _ hk
  exact PartitionRange.no_square k hk
