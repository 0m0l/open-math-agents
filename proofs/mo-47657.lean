import OMAStatements.S_mo_47657
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Tactic.Ring

open OMA.S_mo_47657

namespace OMA.P_mo_47657

open MvPolynomial

lemma diffOp_X {K : Type*} [Field K] (k : ℕ) :
    diffOp K (X k) = (X (k + 1) : MvPolynomial ℕ K) :=
  MvPolynomial.mkDerivation_X K _ k

lemma diffOp_mul {K : Type*} [Field K] (p q : MvPolynomial ℕ K) :
    diffOp K (p * q) = diffOp K p * q + p * diffOp K q := by
  rw [(diffOp K).leibniz p q, smul_eq_mul, smul_eq_mul, add_comm, mul_comm q]

lemma diffOp_pow {K : Type*} [Field K] (p : MvPolynomial ℕ K) (n : ℕ) :
    diffOp K (p ^ n) = (n : K) • (p ^ (n - 1) * diffOp K p) := by
  rw [(diffOp K).leibniz_pow p n, smul_eq_mul, ← Nat.cast_smul_eq_nsmul K]

lemma diffPow_zero {K : Type*} [Field K] (f : MvPolynomial ℕ K) :
    diffPow 0 f = f := rfl

lemma diffPow_succ {K : Type*} [Field K] (r : ℕ) (f : MvPolynomial ℕ K) :
    diffPow (r + 1) f = diffOp K (diffPow r f) :=
  Function.iterate_succ_apply' (diffOp K) r f

lemma diffPow_X {K : Type*} [Field K] (r k : ℕ) :
    diffPow r (X k : MvPolynomial ℕ K) = X (k + r) := by
  induction r with
  | zero => simp [diffPow_zero]
  | succ r ih => rw [diffPow_succ, ih, diffOp_X, add_assoc]

lemma diffPow_mul {K : Type*} [Field K] (r : ℕ) (f g : MvPolynomial ℕ K) :
    diffPow r (f * g) = ∑ j ∈ Finset.range (r + 1),
      r.choose j • (diffPow j f * diffPow (r - j) g) := by
  induction r with
  | zero => simp [diffPow_zero]
  | succ r ih =>
    rw [diffPow_succ, ih, map_sum]
    have hstep : ∀ j ∈ Finset.range (r + 1),
        diffOp K (r.choose j • (diffPow j f * diffPow (r - j) g)) =
          r.choose j • (diffPow (j + 1) f * diffPow (r - j) g) +
          r.choose j • (diffPow j f * diffPow (r + 1 - j) g) := by
      intro j hj
      rw [Finset.mem_range] at hj
      have hjle : j ≤ r := Nat.lt_succ_iff.mp hj
      rw [map_nsmul, diffOp_mul, nsmul_add, ← diffPow_succ, ← diffPow_succ,
        Nat.sub_add_comm hjle]
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
    rw [Finset.sum_range_succ, Nat.sub_self, Nat.choose_self]
    rw [Finset.sum_range_succ' (fun j => r.choose j • (diffPow j f * diffPow (r + 1 - j) g))]
    simp only [Nat.sub_zero, Nat.choose_zero_right]
    have hcomb : (∑ j ∈ Finset.range r, r.choose j • (diffPow (j + 1) f * diffPow (r - j) g)) +
        ∑ j ∈ Finset.range r, r.choose (j + 1) • (diffPow (j + 1) f * diffPow (r + 1 - (j + 1)) g) =
        ∑ j ∈ Finset.range r, (r + 1).choose (j + 1) •
          (diffPow (j + 1) f * diffPow (r + 1 - (j + 1)) g) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Nat.succ_sub_succ, ← add_nsmul, Nat.choose_succ_succ]
    have hrhs : ∑ j ∈ Finset.range (r + 2),
        (r + 1).choose j • (diffPow j f * diffPow (r + 1 - j) g) =
        1 • (diffPow 0 f * diffPow (r + 1) g) +
        (∑ j ∈ Finset.range r, (r + 1).choose (j + 1) •
          (diffPow (j + 1) f * diffPow (r + 1 - (j + 1)) g)) +
        1 • (diffPow (r + 1) f * diffPow 0 g) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ', Nat.choose_self, Nat.sub_self,
        Nat.choose_zero_right, Nat.sub_zero]
      abel
    rw [hrhs]
    calc
      (∑ x ∈ Finset.range r, r.choose x • (diffPow (x + 1) f * diffPow (r - x) g)) +
          1 • (diffPow (r + 1) f * diffPow 0 g) +
        ((∑ k ∈ Finset.range r, r.choose (k + 1) • (diffPow (k + 1) f * diffPow (r + 1 - (k + 1)) g)) +
          1 • (diffPow 0 f * diffPow (r + 1) g))
        = 1 • (diffPow 0 f * diffPow (r + 1) g) +
          ((∑ x ∈ Finset.range r, r.choose x • (diffPow (x + 1) f * diffPow (r - x) g)) +
            ∑ k ∈ Finset.range r, r.choose (k + 1) • (diffPow (k + 1) f * diffPow (r + 1 - (k + 1)) g)) +
          1 • (diffPow (r + 1) f * diffPow 0 g) := by abel
      _ = _ := by rw [hcomb]

def monoDeg (s : ℕ →₀ ℕ) : ℕ := s.sum fun _ n => n

def monoWeight (s : ℕ →₀ ℕ) : ℕ := s.sum fun i n => i * n

def monoParity (s : ℕ →₀ ℕ) : ℕ := s.sum fun i n => (i % 2) * n

@[simp] lemma monoDeg_zero : monoDeg 0 = 0 := Finsupp.sum_zero_index

@[simp] lemma monoDeg_single (i n : ℕ) : monoDeg (Finsupp.single i n) = n := by
  simp [monoDeg, Finsupp.sum_single_index]

lemma monoDeg_add (s t : ℕ →₀ ℕ) : monoDeg (s + t) = monoDeg s + monoDeg t :=
  Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

@[simp] lemma monoWeight_zero : monoWeight 0 = 0 := Finsupp.sum_zero_index

@[simp] lemma monoWeight_single (i n : ℕ) : monoWeight (Finsupp.single i n) = i * n := by
  simp [monoWeight, Finsupp.sum_single_index]

lemma monoWeight_add (s t : ℕ →₀ ℕ) : monoWeight (s + t) = monoWeight s + monoWeight t :=
  Finsupp.sum_add_index' (fun _ => mul_zero _) (fun _ _ _ => mul_add _ _ _)

@[simp] lemma monoParity_zero : monoParity 0 = 0 := Finsupp.sum_zero_index

@[simp] lemma monoParity_single (i n : ℕ) : monoParity (Finsupp.single i n) = (i % 2) * n := by
  simp [monoParity, Finsupp.sum_single_index]

lemma monoParity_add (s t : ℕ →₀ ℕ) : monoParity (s + t) = monoParity s + monoParity t :=
  Finsupp.sum_add_index' (fun _ => mul_zero _) (fun _ _ _ => mul_add _ _ _)

noncomputable def testPhi (K : Type*) [Field K] (m : ℕ) (p : MvPolynomial ℕ K) : K :=
  ∑ s ∈ p.support,
    if monoDeg s = 2 ∧ monoWeight s = 2 * m + 2 then
      p.coeff s * (-1 : K) ^ (monoParity s / 2)
    else 0

lemma testPhi_eq_sum_subset {K : Type*} [Field K] (m : ℕ) (p : MvPolynomial ℕ K)
    {S : Finset (ℕ →₀ ℕ)} (hS : p.support ⊆ S) :
    testPhi K m p = ∑ s ∈ S,
      if monoDeg s = 2 ∧ monoWeight s = 2 * m + 2 then
        p.coeff s * (-1 : K) ^ (monoParity s / 2)
      else 0 := by
  unfold testPhi
  refine Finset.sum_subset hS fun s _ hs => ?_
  rw [notMem_support_iff.mp hs]
  split_ifs <;> simp

lemma testPhi_zero {K : Type*} [Field K] (m : ℕ) :
    testPhi K m 0 = 0 := by
  simp [testPhi]

lemma testPhi_add {K : Type*} [Field K] (m : ℕ) (p q : MvPolynomial ℕ K) :
    testPhi K m (p + q) = testPhi K m p + testPhi K m q := by
  classical
  set S := p.support ∪ q.support
  rw [testPhi_eq_sum_subset m (p + q) (Finset.Subset.trans support_add Finset.Subset.rfl)]
  rw [testPhi_eq_sum_subset m p Finset.subset_union_left]
  rw [testPhi_eq_sum_subset m q Finset.subset_union_right]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [coeff_add]
  split_ifs <;> ring

lemma testPhi_smul {K : Type*} [Field K] (m : ℕ) (a : K) (p : MvPolynomial ℕ K) :
    testPhi K m (a • p) = a * testPhi K m p := by
  have hsub : (a • p).support ⊆ p.support := by
    intro s hs
    rw [mem_support_iff, coeff_smul, smul_eq_mul] at hs
    exact mem_support_iff.mpr (right_ne_zero_of_mul hs)
  rw [testPhi_eq_sum_subset m (a • p) hsub]
  unfold testPhi
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [coeff_smul, smul_eq_mul]
  split_ifs <;> ring

lemma testPhi_nsmul {K : Type*} [Field K] (m n : ℕ) (p : MvPolynomial ℕ K) :
    testPhi K m (n • p) = (n : K) * testPhi K m p := by
  induction n with
  | zero => simp [testPhi_zero]
  | succ n ih =>
    rw [succ_nsmul, testPhi_add, ih, Nat.cast_succ]
    ring

lemma testPhi_sum {K : Type*} [Field K] {ι : Type*} (m : ℕ) (s : Finset ι)
    (f : ι → MvPolynomial ℕ K) :
    testPhi K m (∑ i ∈ s, f i) = ∑ i ∈ s, testPhi K m (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [testPhi_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, testPhi_add, ih]

lemma testPhi_monomial {K : Type*} [Field K] (m : ℕ) (s : ℕ →₀ ℕ) (c : K) :
    testPhi K m (monomial s c) =
      if monoDeg s = 2 ∧ monoWeight s = 2 * m + 2 then
        c * (-1 : K) ^ (monoParity s / 2)
      else 0 := by
  classical
  rw [testPhi_eq_sum_subset m (monomial s c) support_monomial_subset]
  simp

lemma testPhi_eq_zero_of_deg_ge_three {K : Type*} [Field K] (m : ℕ) {p : MvPolynomial ℕ K}
    (hp : ∀ u ∈ p.support, 3 ≤ monoDeg u) : testPhi K m p = 0 := by
  unfold testPhi
  refine Finset.sum_eq_zero fun u hu => ?_
  have h3 := hp u hu
  split_ifs with h
  · omega
  · rfl

lemma support_nsmul_subset {K : Type*} [Field K] (n : ℕ) (p : MvPolynomial ℕ K) :
    (n • p).support ⊆ p.support := by
  induction n with
  | zero => simp
  | succ n ih =>
    classical
    rw [succ_nsmul]
    exact Finset.Subset.trans support_add (Finset.union_subset ih Finset.Subset.rfl)

lemma diffPow_X_sq {K : Type*} [Field K] (r k : ℕ) :
    diffPow r (X k ^ 2 : MvPolynomial ℕ K) =
      ∑ j ∈ Finset.range (r + 1), r.choose j • (X (k + j) * X (k + (r - j))) := by
  rw [sq, diffPow_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [diffPow_X, diffPow_X]

lemma deg_ge_two_of_diffIdeal_sq {K : Type*} [Field K] (S : Set ℕ) {p : MvPolynomial ℕ K}
    (hp : p ∈ diffIdealGen { q : MvPolynomial ℕ K | ∃ k ∈ S, q = X k ^ 2 }) :
    ∀ u ∈ p.support, 2 ≤ monoDeg u := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
  · rintro _ ⟨q, ⟨k, _, rfl⟩, r, rfl⟩ u hu
    rw [diffPow_X_sq] at hu
    classical
    have hu' := Finset.mem_biUnion.mp (MvPolynomial.support_sum hu)
    rcases hu' with ⟨j, _, hj⟩
    have hj' : u ∈ (X (k + j) * X (k + (r - j)) : MvPolynomial ℕ K).support :=
      support_nsmul_subset _ _ hj
    rw [X, X, monomial_mul, one_mul] at hj'
    have hmon := support_monomial_subset hj'
    rw [Finset.mem_singleton] at hmon
    subst hmon
    simp [monoDeg_add]
  · intro u hu; simp at hu
  · intro x y _ _ hx hy u hu
    rcases Finset.mem_union.mp (support_add hu) with hu' | hu'
    · exact hx u hu'
    · exact hy u hu'
  · intro c x _ hx u hu
    classical
    have hu' := support_mul c x hu
    rcases Finset.mem_add.mp hu' with ⟨s, _, t, ht, rfl⟩
    rw [monoDeg_add]
    have := hx t ht
    omega

lemma testPhi_mul_eq_zero {K : Type*} [Field K] (m : ℕ) {c p : MvPolynomial ℕ K}
    (hp_deg : ∀ u ∈ p.support, 2 ≤ monoDeg u) (hp_phi : testPhi K m p = 0) :
    testPhi K m (c * p) = 0 := by
  rw [c.as_sum, Finset.sum_mul, testPhi_sum]
  refine Finset.sum_eq_zero fun s _ => ?_
  by_cases hs : s = 0
  · subst hs
    rw [monomial_zero', C_mul', testPhi_smul, hp_phi, mul_zero]
  · refine testPhi_eq_zero_of_deg_ge_three m fun u hu => ?_
    classical
    rcases Finset.mem_add.mp (support_mul _ _ hu) with ⟨s', hs', t, ht, rfl⟩
    have hs'_eq : s' = s := Finset.mem_singleton.mp (support_monomial_subset hs')
    have hdeg_s : 1 ≤ monoDeg s' := by
      rw [hs'_eq]
      have hne : s.support.Nonempty := Finsupp.support_nonempty_iff.mpr hs
      rcases hne with ⟨i, hi⟩
      have hi_pos : 1 ≤ s i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
      have hle : s i ≤ monoDeg s :=
        Finset.single_le_sum (f := fun x => s x) (fun _ _ => Nat.zero_le _) hi
      exact le_trans hi_pos hle
    have hdeg_t := hp_deg t ht
    rw [monoDeg_add]
    omega

lemma testPhi_diffPow_X_sq {K : Type*} [Field K] (m k r : ℕ) (hk : k ≤ m) :
    testPhi K m (diffPow r (X k ^ 2 : MvPolynomial ℕ K)) = 0 := by
  rw [diffPow_X_sq, testPhi_sum]
  by_cases hw : 2 * k + r = 2 * m + 2
  · have hr_pos : 1 ≤ r := by omega
    have hsum : ∀ j ∈ Finset.range (r + 1),
        testPhi K m (r.choose j • (X (k + j) * X (k + (r - j)) : MvPolynomial ℕ K)) =
          (-1 : K) ^ k * ((r.choose j : K) * (-1 : K) ^ j) := by
      intro j hj
      rw [Finset.mem_range] at hj
      have hjle : j ≤ r := Nat.lt_succ_iff.mp hj
      rw [testPhi_nsmul, X, X, monomial_mul, one_mul, testPhi_monomial]
      have hdeg : monoDeg (Finsupp.single (k + j) 1 + Finsupp.single (k + (r - j)) 1) = 2 := by
        simp [monoDeg_add]
      have hwt : monoWeight (Finsupp.single (k + j) 1 + Finsupp.single (k + (r - j)) 1) = 2 * m + 2 := by
        simp only [monoWeight_add, monoWeight_single, mul_one]
        omega
      rw [if_pos ⟨hdeg, hwt⟩, one_mul]
      have hpar_eq : (k + j) % 2 = (k + (r - j)) % 2 := by
        have heven : (k + j + (k + (r - j))) % 2 = 0 := by omega
        omega
      have hpar : monoParity (Finsupp.single (k + j) 1 + Finsupp.single (k + (r - j)) 1) / 2 =
          (k + j) % 2 := by
        simp only [monoParity_add, monoParity_single, mul_one, ← hpar_eq]
        omega
      rw [hpar]
      have hneg : ((-1 : K) ^ ((k + j) % 2)) = (-1 : K) ^ (k + j) := by
        rcases Nat.mod_two_eq_zero_or_one (k + j) with h0 | h1
        · rw [h0, pow_zero]
          obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero h0
          rw [hq, pow_mul]
          norm_num
        · rw [h1, pow_one]
          have hodd : k + j = 2 * ((k + j) / 2) + 1 := by omega
          rw [hodd, pow_add, pow_mul]
          norm_num
      rw [hneg, pow_add]
      ring
    rw [Finset.sum_congr rfl hsum, ← Finset.mul_sum]
    have hbin : ∑ j ∈ Finset.range (r + 1), (r.choose j : K) * (-1 : K) ^ j = (1 + (-1 : K)) ^ r := by
      calc
        ∑ j ∈ Finset.range (r + 1), (r.choose j : K) * (-1 : K) ^ j
          = ∑ j ∈ Finset.range (r + 1), (-1 : K) ^ j * (1 : K) ^ (r - j) * (r.choose j : K) :=
            Finset.sum_congr rfl fun j _ => by ring
        _ = ((-1 : K) + 1) ^ r := (add_pow (-1 : K) (1 : K) r).symm
        _ = (1 + (-1 : K)) ^ r := by ring
    rw [hbin]
    simp [zero_pow (by omega : r ≠ 0)]
  · refine Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_range] at hj
    have hjle : j ≤ r := Nat.lt_succ_iff.mp hj
    rw [testPhi_nsmul, X, X, monomial_mul, one_mul, testPhi_monomial]
    have hwt : monoWeight (Finsupp.single (k + j) 1 + Finsupp.single (k + (r - j)) 1) ≠ 2 * m + 2 := by
      simp only [monoWeight_add, monoWeight_single, mul_one]
      omega
    rw [if_neg (fun h => hwt h.2), mul_zero]

lemma testPhi_eq_zero_of_mem_I {K : Type*} [Field K] (m : ℕ) {p : MvPolynomial ℕ K}
    (hp : p ∈ diffIdealGen { q : MvPolynomial ℕ K | ∃ k ≤ m, q = X k ^ 2 }) :
    testPhi K m p = 0 := by
  refine Submodule.span_induction ?_ (testPhi_zero m) ?_ ?_ hp
  · rintro _ ⟨q, ⟨k, hk, rfl⟩, r, rfl⟩
    exact testPhi_diffPow_X_sq m k r hk
  · intro x y _ _ hx hy
    rw [testPhi_add, hx, hy, add_zero]
  · intro c x hx_mem hx_phi
    have hx_deg : ∀ u ∈ x.support, 2 ≤ monoDeg u :=
      deg_ge_two_of_diffIdeal_sq { k | k ≤ m } hx_mem
    exact testPhi_mul_eq_zero m hx_deg hx_phi

lemma diffOp_mem_diffIdealGen {K : Type*} [Field K] (S : Set (MvPolynomial ℕ K))
    {p : MvPolynomial ℕ K} (hp : p ∈ diffIdealGen S) :
    diffOp K p ∈ diffIdealGen S := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
  · rintro _ ⟨f, hf, r, rfl⟩
    exact Ideal.subset_span ⟨f, hf, r + 1, (diffPow_succ r f).symm⟩
  · simp
  · intro x y _ _ hx hy
    rw [map_add]
    exact Ideal.add_mem _ hx hy
  · intro c x hx_mem hx_diff
    rw [smul_eq_mul, diffOp_mul]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ (diffOp K c) hx_mem) (Ideal.mul_mem_left _ c hx_diff)

lemma diff_pow_mem_of_pow_mem {K : Type*} [Field K] [CharZero K]
    (J : Ideal (MvPolynomial ℕ K)) (hJ : ∀ p ∈ J, diffOp K p ∈ J)
    {a : MvPolynomial ℕ K} {N : ℕ} (hN : 1 ≤ N) (ha : a ^ N ∈ J) :
    (diffOp K a) ^ (2 * N - 1) ∈ J := by
  have hbase : a ^ (N - 1) * diffOp K a ∈ J := by
    have h1 := hJ (a ^ N) ha
    rw [diffOp_pow, smul_eq_C_mul] at h1
    have hne : (N : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2 := Ideal.mul_mem_left J (C ((N : K)⁻¹)) h1
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hne, map_one, one_mul] at h2
    exact h2
  have hstep : ∀ t ≤ N - 1, a ^ (N - 1 - t) * (diffOp K a) ^ (2 * t + 1) ∈ J := by
    intro t
    induction t with
    | zero =>
      intro _
      simpa using hbase
    | succ t ih =>
      intro ht
      have ht0 : t ≤ N - 1 := Nat.le_of_succ_le ht
      have hcur := ih ht0
      set m := N - 1 - t
      set p := 2 * t + 1
      have hm_pos : 1 ≤ m := by omega
      have hdiff := hJ _ hcur
      rw [diffOp_mul, diffOp_pow, diffOp_pow] at hdiff
      have hmul := Ideal.mul_mem_right (diffOp K a) J hdiff
      have hterm2 : (p : K) • (a ^ m * ((diffOp K a) ^ (p - 1) * diffOp K (diffOp K a))) *
          diffOp K a ∈ J := by
        have heq : (p : K) • (a ^ m * ((diffOp K a) ^ (p - 1) * diffOp K (diffOp K a))) *
            diffOp K a =
            (C (p : K) * diffOp K (diffOp K a)) * (a ^ m * (diffOp K a) ^ p) := by
          rw [smul_eq_C_mul]
          have hp_eq : (diffOp K a) ^ (p - 1) * diffOp K a = (diffOp K a) ^ p := by
            have hp1 : p - 1 + 1 = p := by omega
            rw [← pow_succ, hp1]
          calc
            C (p : K) * (a ^ m * ((diffOp K a) ^ (p - 1) * diffOp K (diffOp K a))) * diffOp K a
              = C (p : K) * diffOp K (diffOp K a) * (a ^ m * ((diffOp K a) ^ (p - 1) * diffOp K a)) := by
                ring
            _ = C (p : K) * diffOp K (diffOp K a) * (a ^ m * (diffOp K a) ^ p) := by
                rw [hp_eq]
        rw [heq]
        exact Ideal.mul_mem_left J _ hcur
      have hsub := Ideal.sub_mem J hmul hterm2
      have hterm1 : ((m : K) • (a ^ (m - 1) * diffOp K a) * (diffOp K a) ^ p +
          a ^ m * ((p : K) • ((diffOp K a) ^ (p - 1) * diffOp K (diffOp K a)))) * diffOp K a -
          (p : K) • (a ^ m * ((diffOp K a) ^ (p - 1) * diffOp K (diffOp K a))) * diffOp K a =
          C (m : K) * (a ^ (m - 1) * (diffOp K a) ^ (p + 2)) := by
        rw [smul_eq_C_mul, smul_eq_C_mul, smul_eq_C_mul]
        ring
      rw [hterm1] at hsub
      have hne : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hfin := Ideal.mul_mem_left J (C ((m : K)⁻¹)) hsub
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hne, map_one, one_mul] at hfin
      have hsub_eq : N - 1 - (t + 1) = m - 1 := by omega
      have hpow_eq : 2 * (t + 1) + 1 = p + 2 := by omega
      rw [hsub_eq, hpow_eq]
      exact hfin
  have hdone := hstep (N - 1) le_rfl
  have h0 : N - 1 - (N - 1) = 0 := Nat.sub_self _
  have h1 : 2 * (N - 1) + 1 = 2 * N - 1 := by omega
  rw [h0, pow_zero, one_mul, h1] at hdone
  exact hdone

lemma exists_pow_X_mem_I0 {K : Type*} [Field K] [CharZero K] (k : ℕ) :
    ∃ N : ℕ, 1 ≤ N ∧ (X k ^ N : MvPolynomial ℕ K) ∈
      diffIdealGen ({X 0 ^ 2} : Set (MvPolynomial ℕ K)) := by
  induction k with
  | zero =>
    refine ⟨2, by omega, Ideal.subset_span ⟨X 0 ^ 2, rfl, 0, rfl⟩⟩
  | succ k ih =>
    rcases ih with ⟨N, hN, hk⟩
    refine ⟨2 * N - 1, by omega, ?_⟩
    have hdiff := diff_pow_mem_of_pow_mem _ (fun _ hp => diffOp_mem_diffIdealGen _ hp) hN hk
    rwa [diffOp_X] at hdiff

lemma vars_pderiv_subset {K : Type*} [Field K] (i : ℕ) (p : MvPolynomial ℕ K) :
    (pderiv i p).vars ⊆ p.vars := by
  intro j hj
  rw [mem_vars_iff_mem_support] at hj ⊢
  rcases hj with ⟨u, hu, hju⟩
  have hcoeff : coeff (u + Finsupp.single i 1) p ≠ 0 := by
    intro h0
    have := coeff_pderiv p u (i := i)
    rw [h0, zero_mul] at this
    exact (mem_support_iff.mp hu) this
  refine ⟨u + Finsupp.single i 1, mem_support_iff.mpr hcoeff, ?_⟩
  rw [Finsupp.mem_support_iff] at hju ⊢
  simp [hju]

lemma diffOp_eq_sum_pderiv {K : Type*} [Field K] {S : Finset ℕ} {f : MvPolynomial ℕ K}
    (hf : f.vars ⊆ S) :
    diffOp K f = ∑ i ∈ S, pderiv i f * X (i + 1) := by
  rw [f.as_sum, map_sum]
  have hterm : ∀ s ∈ f.support,
      diffOp K (monomial s (f.coeff s)) = ∑ i ∈ S, pderiv i (monomial s (f.coeff s)) * X (i + 1) := by
    intro s hs
    have hs_vars : s.support ⊆ S := Finset.Subset.trans (support_subset_vars_of_mem_support hs) hf
    rw [diffOp, mkDerivation_monomial]
    have hsum : s.sum (fun i k => monomial (s - Finsupp.single i 1) (k : K) • (X (i + 1) : MvPolynomial ℕ K)) =
        ∑ i ∈ S, monomial (s - Finsupp.single i 1) (s i : K) * X (i + 1) := by
      unfold Finsupp.sum
      rw [← Finset.sum_subset hs_vars]
      · refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only
        rw [smul_eq_mul]
      · intro i _ hi
        rw [Finsupp.notMem_support_iff.mp hi, Nat.cast_zero, monomial_zero, zero_mul]
    rw [hsum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pderiv_monomial, ← smul_mul_assoc, smul_monomial, smul_eq_mul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_mul, ← map_sum, ← f.as_sum]

lemma vars_diffOp_le {K : Type*} [Field K] {p : MvPolynomial ℕ K} {M : ℕ}
    (hp : ∀ i ∈ p.vars, i ≤ M) : ∀ i ∈ (diffOp K p).vars, i ≤ M + 1 := by
  have hp_sub : p.vars ⊆ Finset.range (M + 1) := fun i hi =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (hp i hi))
  rw [diffOp_eq_sum_pderiv hp_sub]
  intro j hj
  classical
  have hj' := Finset.mem_biUnion.mp (vars_sum_subset _ _ hj)
  rcases hj' with ⟨i, hi, hji⟩
  rw [Finset.mem_range] at hi
  rcases Finset.mem_union.mp (vars_mul _ _ hji) with h1 | h2
  · exact Nat.le_succ_of_le (hp j (vars_pderiv_subset i p h1))
  · rw [vars_X, Finset.mem_singleton] at h2
    omega

lemma diffPow_succ_decomp {K : Type*} [Field K] (g : MvPolynomial ℕ K) (d : ℕ)
    (hg : ∀ i ∈ g.vars, i ≤ d) (s : ℕ) :
    ∃ Q : MvPolynomial ℕ K, (∀ i ∈ Q.vars, i ≤ d + s) ∧
      diffPow (s + 1) g = pderiv d g * X (d + s + 1) + Q := by
  induction s with
  | zero =>
    have hg_sub : g.vars ⊆ Finset.range (d + 1) := fun i hi =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (hg i hi))
    refine ⟨∑ i ∈ Finset.range d, pderiv i g * X (i + 1), ?_, ?_⟩
    · intro j hj
      classical
      rcases Finset.mem_biUnion.mp (vars_sum_subset _ _ hj) with ⟨i, hi, hji⟩
      rw [Finset.mem_range] at hi
      rcases Finset.mem_union.mp (vars_mul _ _ hji) with h1 | h2
      · exact Nat.le_trans (hg j (vars_pderiv_subset i g h1)) (Nat.le_add_right d 0)
      · rw [vars_X, Finset.mem_singleton] at h2
        omega
    · rw [diffPow_succ, diffPow_zero, diffOp_eq_sum_pderiv hg_sub, Finset.sum_range_succ, add_comm]
  | succ s ih =>
    rcases ih with ⟨Q, hQ, heq⟩
    refine ⟨diffOp K (pderiv d g) * X (d + s + 1) + diffOp K Q, ?_, ?_⟩
    · intro j hj
      classical
      rcases Finset.mem_union.mp (vars_add_subset _ _ hj) with h1 | h2
      · rcases Finset.mem_union.mp (vars_mul _ _ h1) with h1a | h1b
        · have hpd : ∀ i ∈ (pderiv d g).vars, i ≤ d := fun i hi => hg i (vars_pderiv_subset d g hi)
          have hle := vars_diffOp_le hpd j h1a
          omega
        · rw [vars_X, Finset.mem_singleton] at h1b
          omega
      · have hle := vars_diffOp_le hQ j h2
        omega
    · rw [diffPow_succ, heq, map_add, diffOp_mul, diffOp_X]
      have hadd : d + (s + 1) + 1 = d + s + 1 + 1 := by omega
      rw [hadd]
      ring

lemma pderiv_ne_zero_of_mem_vars {K : Type*} [Field K] [CharZero K]
    {g : MvPolynomial ℕ K} {d : ℕ} (hd : d ∈ g.vars) : pderiv d g ≠ 0 := by
  rw [mem_vars_iff_mem_support] at hd
  rcases hd with ⟨s, hs, hds⟩
  have hs_d : 1 ≤ s d := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hds)
  set m := s - Finsupp.single d 1
  have hm_add : m + Finsupp.single d 1 = s := by
    ext i
    by_cases hi : i = d
    · subst hi; simp [m]; omega
    · simp [m, hi]
  intro h0
  have hc := coeff_pderiv g m (i := d)
  rw [h0, coeff_zero, hm_add] at hc
  have hne1 : g.coeff s ≠ 0 := mem_support_iff.mp hs
  have hne2 : ((m d : K) + 1) ≠ 0 := by
    have : ((m d + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    simpa using this
  exact mul_ne_zero hne1 hne2 hc.symm

lemma leading_monomial_diffPow_has_small_var {K : Type*} [Field K] [CharZero K]
    {g : MvPolynomial ℕ K} (hgI : g ∈ diffIdealGen ({X 0 ^ 2} : Set (MvPolynomial ℕ K)))
    (hg0 : g ≠ 0) {D : ℕ} (hgD : ∀ i ∈ g.vars, i ≤ D) (r : ℕ)
    {mg : ℕ →₀ ℕ} (hmg : IsLeadingMonomial (diffPow r g) mg) :
    ∃ i ≤ D, 1 ≤ mg i := by
  have hg_deg : ∀ u ∈ g.support, 2 ≤ monoDeg u := by
    have hsub : ({X 0 ^ 2} : Set (MvPolynomial ℕ K)) =
        { q | ∃ k ∈ ({0} : Set ℕ), q = X k ^ 2 } := by
      ext q; simp [eq_comm]
    rw [hsub] at hgI
    exact deg_ge_two_of_diffIdeal_sq {0} hgI
  have hvars_ne : g.vars.Nonempty := by
    have hsup : g.support.Nonempty := support_nonempty.mpr hg0
    rcases hsup with ⟨u, hu⟩
    have hdeg := hg_deg u hu
    have hu_ne : u ≠ 0 := by
      intro h0; subst h0; simp at hdeg
    rcases Finsupp.support_nonempty_iff.mpr hu_ne with ⟨i, hi⟩
    exact ⟨i, (mem_vars_iff_mem_support i).mpr ⟨u, hu, hi⟩⟩
  set d := g.vars.max' hvars_ne
  have hd_mem : d ∈ g.vars := Finset.max'_mem g.vars hvars_ne
  have hd_max : ∀ i ∈ g.vars, i ≤ d := fun i hi => Finset.le_max' g.vars i hi
  have hd_le_D : d ≤ D := hgD d hd_mem
  cases r with
  | zero =>
    rw [diffPow_zero] at hmg
    have hdeg := hg_deg mg hmg.1
    have hmg_ne : mg ≠ 0 := by
      intro h0; subst h0; simp at hdeg
    rcases Finsupp.support_nonempty_iff.mpr hmg_ne with ⟨i, hi⟩
    have hi_vars : i ∈ g.vars := (mem_vars_iff_mem_support i).mpr ⟨mg, hmg.1, hi⟩
    exact ⟨i, hgD i hi_vars, Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)⟩
  | succ s =>
    rcases diffPow_succ_decomp g d hd_max s with ⟨Q, hQ, heq⟩
    set P := pderiv d g
    set n := d + s + 1
    have hP_ne : P ≠ 0 := pderiv_ne_zero_of_mem_vars hd_mem
    have hP_vars : ∀ i ∈ P.vars, i ≤ d := fun i hi => hd_max i (vars_pderiv_subset d g hi)
    have hP_deg : ∀ u ∈ P.support, 1 ≤ monoDeg u := by
      intro u hu
      have hcoeff : coeff (u + Finsupp.single d 1) g ≠ 0 := by
        intro h0
        have := coeff_pderiv g u (i := d)
        rw [h0, zero_mul] at this
        exact (mem_support_iff.mp hu) this
      have h2 := hg_deg _ (mem_support_iff.mpr hcoeff)
      rw [monoDeg_add, monoDeg_single] at h2
      omega
    have hQ_n_zero : ∀ w ∈ Q.support, w n = 0 := by
      intro w hw
      refine mem_support_notMem_vars_zero hw ?_
      intro hn
      have := hQ n hn
      omega
    have hPX_vars : ∀ i ∈ (P * X n).vars, i ≤ n := by
      intro i hi
      classical
      rcases Finset.mem_union.mp (vars_mul _ _ hi) with h1 | h2
      · exact le_trans (hP_vars i h1) (by omega)
      · rw [vars_X, Finset.mem_singleton] at h2
        omega
    have hdiff_vars : ∀ u ∈ (diffPow (s + 1) g).support, ∀ j, n < j → u j = 0 := by
      intro u hu j hj
      refine mem_support_notMem_vars_zero hu ?_
      rw [heq]
      intro hj_vars
      classical
      rcases Finset.mem_union.mp (vars_add_subset _ _ hj_vars) with h1 | h2
      · exact absurd (hPX_vars j h1) (by omega)
      · exact absurd (hQ j h2) (by omega)
    have hm0_exists : ∃ v0 ∈ P.support, v0 + Finsupp.single n 1 ∈ (diffPow (s + 1) g).support := by
      rcases support_nonempty.mpr hP_ne with ⟨v0, hv0⟩
      refine ⟨v0, hv0, ?_⟩
      rw [heq, mem_support_iff, coeff_add, coeff_mul_X]
      have hQ0 : Q.coeff (v0 + Finsupp.single n 1) = 0 := by
        rw [← notMem_support_iff]
        intro hc
        have := hQ_n_zero _ hc
        simp at this
      rw [hQ0, add_zero]
      exact mem_support_iff.mp hv0
    rcases hm0_exists with ⟨v0, _, hm0⟩
    have hmg_n_pos : 1 ≤ mg n := by
      by_contra h0
      have hmg_n : mg n = 0 := by omega
      have hne : v0 + Finsupp.single n 1 ≠ mg := by
        intro heq_m
        have hval : (v0 + Finsupp.single n 1 : ℕ →₀ ℕ) n = mg n :=
          congrArg (fun x : ℕ →₀ ℕ => x n) heq_m
        simp [hmg_n] at hval
      rcases hmg.2 _ hm0 hne with ⟨k, hk1, hk2⟩
      rcases lt_trichotomy k n with hkn | rfl | hkn
      · have heq_n := hk2 n hkn
        simp [hmg_n] at heq_n
      · simp [hmg_n] at hk1
      · have hz1 := hdiff_vars _ hm0 k hkn
        have hz2 := hdiff_vars _ hmg.1 k hkn
        omega
    have hmg_in_PX : mg ∈ (P * X n).support := by
      rw [heq] at hmg
      rcases Finset.mem_union.mp (support_add hmg.1) with h1 | h2
      · exact h1
      · exfalso
        have := hQ_n_zero mg h2
        omega
    rw [support_mul_X] at hmg_in_PX
    rcases Finset.mem_map.mp hmg_in_PX with ⟨v, hv, hv_eq⟩
    have hv_deg := hP_deg v hv
    have hv_ne : v ≠ 0 := by
      intro h0; subst h0; simp at hv_deg
    rcases Finsupp.support_nonempty_iff.mpr hv_ne with ⟨i, hi⟩
    have hi_le : i ≤ D := le_trans (hP_vars i ((mem_vars_iff_mem_support i).mpr ⟨v, hv, hi⟩)) hd_le_D
    refine ⟨i, hi_le, ?_⟩
    have hi_pos : 1 ≤ v i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
    have hmg_eq : mg = v + Finsupp.single n 1 := hv_eq.symm
    rw [hmg_eq]
    change 1 ≤ (v + Finsupp.single n 1 : ℕ →₀ ℕ) i
    simp only [Finsupp.add_apply]
    omega

end OMA.P_mo_47657

theorem OMA.solution : type_of% @OMA.S_mo_47657.main := by
  intro K _ _
  constructor
  · intro m
    refine lt_of_le_of_ne ?_ ?_
    · refine Ideal.span_mono ?_
      rintro _ ⟨f, ⟨k, hk, rfl⟩, r, rfl⟩
      exact ⟨MvPolynomial.X k ^ 2, ⟨k, Nat.le_succ_of_le hk, rfl⟩, r, rfl⟩
    · intro heq
      have hmem : (MvPolynomial.X (m + 1) ^ 2 : MvPolynomial ℕ K) ∈
          diffIdealGen { p : MvPolynomial ℕ K | ∃ k ≤ m + 1, p = MvPolynomial.X k ^ 2 } :=
        Ideal.subset_span ⟨MvPolynomial.X (m + 1) ^ 2, ⟨m + 1, le_rfl, rfl⟩, 0, rfl⟩
      rw [← heq] at hmem
      have h0 := OMA.P_mo_47657.testPhi_eq_zero_of_mem_I m hmem
      have h1 : OMA.P_mo_47657.testPhi K m (MvPolynomial.X (m + 1) ^ 2) ≠ 0 := by
        rw [sq, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul,
          OMA.P_mo_47657.testPhi_monomial]
        have hdeg : OMA.P_mo_47657.monoDeg
            (Finsupp.single (m + 1) 1 + Finsupp.single (m + 1) 1) = 2 := by
          simp [OMA.P_mo_47657.monoDeg_add]
        have hwt : OMA.P_mo_47657.monoWeight
            (Finsupp.single (m + 1) 1 + Finsupp.single (m + 1) 1) = 2 * m + 2 := by
          simp only [OMA.P_mo_47657.monoWeight_add, OMA.P_mo_47657.monoWeight_single, mul_one]
          omega
        rw [if_pos ⟨hdeg, hwt⟩, one_mul]
        exact pow_ne_zero _ (by norm_num)
      exact h1 h0
  · intro G hG
    set D : ℕ := G.sup fun g => g.vars.sup id
    set k : ℕ := D + 1
    rcases OMA.P_mo_47657.exists_pow_X_mem_I0 (K := K) k with ⟨N, _, hXk⟩
    have hXk_ne : (MvPolynomial.X k ^ N : MvPolynomial ℕ K) ≠ 0 := by
      rw [MvPolynomial.X_pow_eq_monomial]
      simp
    have hXk_lm : IsLeadingMonomial (MvPolynomial.X k ^ N : MvPolynomial ℕ K) (Finsupp.single k N) := by
      refine ⟨?_, ?_⟩
      · rw [MvPolynomial.X_pow_eq_monomial]
        simp
      · intro u hu hne
        rw [MvPolynomial.X_pow_eq_monomial] at hu
        exfalso
        exact hne (Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hu))
    rcases hG.2 (MvPolynomial.X k ^ N) hXk hXk_ne (Finsupp.single k N) hXk_lm with
      ⟨g, hgG, r, mg, hmg, hle⟩
    have hgI : g ∈ diffIdealGen ({MvPolynomial.X 0 ^ 2} : Set (MvPolynomial ℕ K)) := hG.1 hgG
    have hg0 : g ≠ 0 := by
      intro h0
      subst h0
      have hdiff0 : ∀ t, diffPow t (0 : MvPolynomial ℕ K) = 0 := by
        intro t
        induction t with
        | zero => rfl
        | succ t ih => rw [OMA.P_mo_47657.diffPow_succ, ih, map_zero]
      have hmem := hmg.1
      rw [hdiff0 r, MvPolynomial.support_zero] at hmem
      simp at hmem
    have hgD : ∀ i ∈ g.vars, i ≤ D := fun i hi =>
      le_trans (Finset.le_sup (f := id) hi) (Finset.le_sup (f := fun g => g.vars.sup id) hgG)
    rcases OMA.P_mo_47657.leading_monomial_diffPow_has_small_var hgI hg0 hgD r hmg with
      ⟨i, hiD, himg⟩
    have hle_i : mg i ≤ Finsupp.single k N i := hle i
    have hik : i ≠ k := by omega
    rw [Finsupp.single_eq_of_ne hik] at hle_i
    omega
