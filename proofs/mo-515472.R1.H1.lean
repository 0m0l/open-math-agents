import OMAReductions.R_mo_515472_R1
import Mathlib

namespace Mo515472Proof

open scoped BigOperators

def myPascal (n p : ℕ) : Matrix (Fin n) (Fin n) (ZMod p) :=
  Matrix.of fun i j : Fin n => (i.val.choose j.val : ZMod p)

def myGenerated (n p : ℕ) : Submonoid (Matrix (Fin n) (Fin n) (ZMod p)) :=
  Submonoid.closure ({myPascal n p, (myPascal n p).transpose} : Set _)

def MyIrreducibleAction (n p : ℕ) : Prop :=
  ∀ W : Submodule (ZMod p) (Fin n → ZMod p),
    (∀ v ∈ W, (myPascal n p).mulVec v ∈ W) →
    (∀ v ∈ W, (myPascal n p).transpose.mulVec v ∈ W) →
    W = ⊥ ∨ W = ⊤

lemma mem_pascal (n p : ℕ) : myPascal n p ∈ myGenerated n p :=
  Submonoid.subset_closure (by simp)

lemma mem_transpose (n p : ℕ) : (myPascal n p).transpose ∈ myGenerated n p :=
  Submonoid.subset_closure (by simp)

lemma myPascal_above (n p : ℕ) {i j : Fin n} (hij : i < j) : myPascal n p i j = 0 := by
  simp [myPascal, Nat.choose_eq_zero_of_lt (show i.val < j.val from hij)]

lemma myPascal_diag (n p : ℕ) (i : Fin n) : myPascal n p i i = 1 := by
  simp [myPascal]

lemma det_myPascal (n p : ℕ) : (myPascal n p).det = 1 := by
  have htri : (myPascal n p).IsLowerTriangular := fun i j hij => myPascal_above n p hij
  rw [Matrix.det_of_isLowerTriangular _ htri]
  simp [myPascal_diag]

lemma det_of_mem {n p : ℕ} {A : Matrix (Fin n) (Fin n) (ZMod p)}
    (hA : A ∈ myGenerated n p) : A.det = 1 := by
  refine Submonoid.closure_induction (motive := fun B _ => B.det = 1) ?_ (by simp) ?_ hA
  · intro B hB
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hB
    rcases hB with rfl | rfl
    · exact det_myPascal n p
    · rw [Matrix.det_transpose, det_myPascal]
  · intro B C _ _ hB hC
    rw [Matrix.det_mul, hB, hC, one_mul]

lemma transpose_mem {n p : ℕ} {A : Matrix (Fin n) (Fin n) (ZMod p)}
    (hA : A ∈ myGenerated n p) : A.transpose ∈ myGenerated n p := by
  refine Submonoid.closure_induction (motive := fun B _ => B.transpose ∈ myGenerated n p)
    ?_ (by simp) ?_ hA
  · intro B hB
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hB
    rcases hB with rfl | rfl
    · exact mem_transpose n p
    · simpa using mem_pascal n p
  · intro B C _ _ hB hC
    rw [Matrix.transpose_mul]
    exact (myGenerated n p).mul_mem hC hB

lemma exists_inv_mem {n p : ℕ} [NeZero p] {A : Matrix (Fin n) (Fin n) (ZMod p)}
    (hA : A ∈ myGenerated n p) :
    ∃ B ∈ myGenerated n p, A * B = 1 ∧ B * A = 1 := by
  classical
  have hdet : IsUnit A.det := by
    rw [det_of_mem hA]
    exact isUnit_one
  have hunit : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr hdet
  let u : (Matrix (Fin n) (Fin n) (ZMod p))ˣ := hunit.unit
  have hu : (u : Matrix (Fin n) (Fin n) (ZMod p)) = A := hunit.unit_spec
  let N : ℕ := Fintype.card (Matrix (Fin n) (Fin n) (ZMod p))ˣ
  have hN : 0 < N := Fintype.card_pos
  have hpow1 : u ^ N = 1 := pow_card_eq_one
  refine ⟨A ^ (N - 1), (myGenerated n p).pow_mem hA (N - 1), ?_, ?_⟩
  · calc
      A * A ^ (N - 1) = A ^ (1 + (N - 1)) := by rw [pow_add, pow_one]
      _ = A ^ N := by congr 1; omega
      _ = ((u ^ N : (Matrix (Fin n) (Fin n) (ZMod p))ˣ) : Matrix (Fin n) (Fin n) (ZMod p)) := by
        rw [Units.val_pow_eq_pow_val, hu]
      _ = 1 := by rw [hpow1, Units.val_one]
  · calc
      A ^ (N - 1) * A = A ^ (N - 1 + 1) := by rw [pow_add, pow_one]
      _ = A ^ N := by congr 1; omega
      _ = ((u ^ N : (Matrix (Fin n) (Fin n) (ZMod p))ˣ) : Matrix (Fin n) (Fin n) (ZMod p)) := by
        rw [Units.val_pow_eq_pow_val, hu]
      _ = 1 := by rw [hpow1, Units.val_one]

lemma sum_choose_mul_choose {a b m : ℕ} (ha : a < m) :
    ∑ r ∈ Finset.range m, a.choose r * b.choose r = (a + b).choose a := by
  have hsub : ∑ r ∈ Finset.range (a + 1), a.choose r * b.choose r = (b + a).choose a := by
    rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Nat.choose_symm (Finset.mem_range_succ_iff.mp hr), mul_comm]
  rw [← Finset.sum_subset (Finset.range_mono (by omega : a + 1 ≤ m)), hsub, add_comm]
  intro r _ hr
  rw [Finset.mem_range] at hr
  rw [Nat.choose_eq_zero_of_lt (by omega : a < r), zero_mul]

lemma choose_mul_succ_eq : ∀ M i : ℕ, M.choose (i + 1) * (i + 1) = M.choose i * (M - i)
  | 0, _ => by simp
  | M + 1, 0 => by simp
  | M + 1, i + 1 => by
    rw [Nat.choose_succ_succ M (i + 1), Nat.choose_succ_succ M i]
    have ih1 := choose_mul_succ_eq M i
    have ih2 := choose_mul_succ_eq M (i + 1)
    by_cases hle : i + 1 ≤ M
    · calc
        (M.choose (i + 1) + M.choose (i + 2)) * (i + 2)
            = M.choose (i + 1) * (i + 1) + (M.choose (i + 1) + M.choose (i + 2) * (i + 2)) := by ring
        _ = M.choose i * (M - i) + (M.choose (i + 1) + M.choose (i + 1) * (M - (i + 1))) := by
            rw [ih1, ih2]
        _ = M.choose i * (M - i) + M.choose (i + 1) * (1 + (M - (i + 1))) := by ring
        _ = (M.choose i + M.choose (i + 1)) * (M + 1 - (i + 1)) := by
            have h1 : 1 + (M - (i + 1)) = M - i := by omega
            have h2 : M + 1 - (i + 1) = M - i := by omega
            rw [h1, h2]
            ring
    · have hgt1 : M < i + 1 := by omega
      have hgt2 : M < i + 2 := by omega
      have hsub : M + 1 - (i + 1) = 0 := by omega
      rw [Nat.choose_eq_zero_of_lt hgt1, Nat.choose_eq_zero_of_lt hgt2, hsub]
      simp

lemma succ_mul_choose_eq' : ∀ M i : ℕ, (M + 1).choose (i + 1) * (i + 1) = (M + 1) * M.choose i
  | 0, 0 => by simp
  | 0, i + 1 => by
    rw [Nat.choose_eq_zero_of_lt (by omega : 1 < i + 2)]
    simp
  | M + 1, 0 => by simp [mul_comm]
  | M + 1, i + 1 => by
    rw [Nat.choose_succ_succ (M + 1) (i + 1), Nat.choose_succ_succ M i]
    have ih1 := succ_mul_choose_eq' M i
    have ih2 := succ_mul_choose_eq' M (i + 1)
    calc
      ((M + 1).choose (i + 1) + (M + 1).choose (i + 2)) * (i + 2)
          = (M + 1).choose (i + 1) * (i + 1) + (M + 1).choose (i + 1) +
              (M + 1).choose (i + 2) * (i + 2) := by ring
      _ = (M + 1) * M.choose i + (M + 1).choose (i + 1) + (M + 1) * M.choose (i + 1) := by
          rw [ih1, ih2]
      _ = (M + 1) * M.choose i + (M.choose i + M.choose (i + 1)) +
            (M + 1) * M.choose (i + 1) := by rw [Nat.choose_succ_succ M i]
      _ = (M + 2) * (M.choose i + M.choose (i + 1)) := by ring

lemma natCast_ne_zero_of_pos_lt {p m : ℕ} (_hp : p.Prime) (hm0 : 0 < m) (hmp : m < p) :
    ((m : ℕ) : ZMod p) ≠ 0 := by
  intro hz
  have hdvd : p ∣ m := (ZMod.natCast_eq_zero_iff m p).mp hz
  exact Nat.not_dvd_of_pos_of_lt hm0 hmp hdvd

lemma choose_add_mod_prime {p : ℕ} [Fact p.Prime] :
    ∀ {i k : ℕ}, i < p → k < p →
      (((i + k).choose i : ℕ) : ZMod p) = (-1 : ZMod p) ^ i * (((p - 1 - k).choose i : ℕ) : ZMod p)
  | 0, _, _, _ => by simp
  | i + 1, k, hi, hk => by
    have hp : p.Prime := Fact.out
    have ih := choose_add_mod_prime (p := p) (i := i) (k := k) (by omega) hk
    have hne : ((i + 1 : ℕ) : ZMod p) ≠ 0 := natCast_ne_zero_of_pos_lt hp (by omega) hi
    apply mul_right_cancel₀ hne
    have hL_nat : (i + k + 1).choose (i + 1) * (i + 1) = (i + k + 1) * (i + k).choose i :=
      succ_mul_choose_eq' (i + k) i
    have hL : (((i + 1 + k).choose (i + 1) : ℕ) : ZMod p) * ((i + 1 : ℕ) : ZMod p) =
        ((i + k + 1 : ℕ) : ZMod p) * (((i + k).choose i : ℕ) : ZMod p) := by
      have heq : i + 1 + k = i + k + 1 := by omega
      rw [heq, ← Nat.cast_mul, hL_nat, Nat.cast_mul]
    have hR_nat : (p - 1 - k).choose (i + 1) * (i + 1) =
        (p - 1 - k).choose i * (p - 1 - k - i) := choose_mul_succ_eq (p - 1 - k) i
    have hR : (-1 : ZMod p) ^ (i + 1) * (((p - 1 - k).choose (i + 1) : ℕ) : ZMod p) *
          ((i + 1 : ℕ) : ZMod p) =
        (-1 : ZMod p) ^ (i + 1) * (((p - 1 - k).choose i : ℕ) : ZMod p) *
          ((p - 1 - k - i : ℕ) : ZMod p) := by
      rw [mul_assoc, ← Nat.cast_mul, hR_nat, Nat.cast_mul, mul_assoc]
    rw [hL, ih, hR]
    by_cases hle : i ≤ p - 1 - k
    · have hsum_nat : (p - 1 - k - i) + (i + k + 1) = p := by omega
      have hsum : ((p - 1 - k - i : ℕ) : ZMod p) = -((i + k + 1 : ℕ) : ZMod p) := by
        apply eq_neg_of_add_eq_zero_left
        rw [← Nat.cast_add, hsum_nat, ZMod.natCast_self]
      rw [hsum, pow_succ]
      ring
    · have hlt : p - 1 - k < i := by omega
      rw [Nat.choose_eq_zero_of_lt hlt]
      simp

lemma hockey_stick : ∀ N j : ℕ, ∑ k ∈ Finset.range (N + 1), k.choose j = (N + 1).choose (j + 1)
  | 0, 0 => by simp
  | 0, j + 1 => by
    rw [Nat.choose_eq_zero_of_lt (by omega : 1 < j + 2)]
    simp
  | N + 1, j => by
    rw [Finset.sum_range_succ, hockey_stick N j, Nat.choose_succ_succ (N + 1) j, add_comm]

lemma sum_choose_sub_mul_choose :
    ∀ N i j : ℕ,
      ∑ k ∈ Finset.range (N + 1), (N - k).choose i * k.choose j = (N + 1).choose (i + j + 1)
  | 0, 0, 0 => by simp
  | 0, 0, j + 1 => by
    simp only [zero_add]
    rw [Nat.choose_eq_zero_of_lt (by omega : 1 < j + 2)]
    simp
  | 0, i + 1, j => by
    simp only [zero_add]
    rw [Nat.choose_eq_zero_of_lt (by omega : 1 < i + 1 + j + 1)]
    simp
  | N + 1, 0, j => by simpa using hockey_stick (N + 1) j
  | N + 1, i + 1, j => by
    rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, Nat.choose_zero_succ, zero_mul, add_zero]
    have hsplit : ∀ k ∈ Finset.range (N + 1),
        (N + 1 - k).choose (i + 1) * k.choose j =
          (N - k).choose i * k.choose j + (N - k).choose (i + 1) * k.choose j := by
      intro k hk
      rw [Finset.mem_range] at hk
      have hsub : N + 1 - k = N - k + 1 := by omega
      rw [hsub, Nat.choose_succ_succ (N - k) i, add_mul]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib,
      sum_choose_sub_mul_choose N i j, sum_choose_sub_mul_choose N (i + 1) j]
    have hidx : i + 1 + j + 1 = (i + j + 1) + 1 := by omega
    rw [hidx, ← Nat.choose_succ_succ (N + 1) (i + j + 1)]

lemma choose_prime_zmod {p m : ℕ} (hp : p.Prime) (hm1 : 1 ≤ m) (hm2 : m < 2 * p) :
    ((p.choose m : ℕ) : ZMod p) = if m = p then 1 else 0 := by
  by_cases hmp : m = p
  · subst hmp
    simp
  · rw [if_neg hmp]
    by_cases hlt : m < p
    · exact (ZMod.natCast_eq_zero_iff _ _).mpr (hp.dvd_choose_self (by omega) hlt)
    · rw [Nat.choose_eq_zero_of_lt (by omega : p < m), Nat.cast_zero]

def wMat (n p : ℕ) : Matrix (Fin n) (Fin n) (ZMod p) :=
  myPascal n p * (myPascal n p).transpose * myPascal n p

lemma wMat_mem (n p : ℕ) : wMat n p ∈ myGenerated n p :=
  (myGenerated n p).mul_mem ((myGenerated n p).mul_mem (mem_pascal n p) (mem_transpose n p))
    (mem_pascal n p)

lemma pascal_mul_transpose_apply {n p : ℕ} (i k : Fin n) :
    (myPascal n p * (myPascal n p).transpose) i k = (((i.val + k.val).choose i.val : ℕ) : ZMod p) := by
  rw [Matrix.mul_apply]
  simp only [myPascal, Matrix.of_apply, Matrix.transpose_apply]
  rw [Fin.sum_univ_eq_sum_range
    (fun r => ((i.val.choose r : ℕ) : ZMod p) * ((k.val.choose r : ℕ) : ZMod p)) n]
  simp_rw [← Nat.cast_mul]
  rw [← Nat.cast_sum, sum_choose_mul_choose i.isLt]

lemma wMat_apply {n p : ℕ} [Fact p.Prime] (hnp : n < p) (i j : Fin n) :
    wMat n p i j =
      (-1 : ZMod p) ^ i.val * (if i.val + j.val + 1 = p then 1 else 0) -
        (-1 : ZMod p) ^ i.val *
          ∑ k ∈ Finset.Ico n p,
            (((p - 1 - k).choose i.val : ℕ) : ZMod p) * ((k.choose j.val : ℕ) : ZMod p) := by
  have hp : p.Prime := Fact.out
  change (myPascal n p * (myPascal n p).transpose * myPascal n p) i j = _
  rw [Matrix.mul_apply]
  simp_rw [pascal_mul_transpose_apply]
  simp only [myPascal, Matrix.of_apply]
  rw [Fin.sum_univ_eq_sum_range
    (fun k => (((i.val + k).choose i.val : ℕ) : ZMod p) * ((k.choose j.val : ℕ) : ZMod p)) n]
  have hcongr : ∑ k ∈ Finset.range n,
        (((i.val + k).choose i.val : ℕ) : ZMod p) * ((k.choose j.val : ℕ) : ZMod p) =
      (-1 : ZMod p) ^ i.val *
        ∑ k ∈ Finset.range n,
          (((p - 1 - k).choose i.val : ℕ) : ZMod p) * ((k.choose j.val : ℕ) : ZMod p) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [choose_add_mod_prime (p := p) (i.isLt.trans hnp) (hk.trans hnp), mul_assoc]
  rw [hcongr]
  have hfull : ∑ k ∈ Finset.range p,
        (((p - 1 - k).choose i.val : ℕ) : ZMod p) * ((k.choose j.val : ℕ) : ZMod p) =
      (if i.val + j.val + 1 = p then 1 else 0) := by
    have hp1 : p = (p - 1) + 1 := by have := hp.pos; omega
    have hrange : Finset.range p = Finset.range ((p - 1) + 1) := congrArg Finset.range hp1
    rw [hrange]
    simp_rw [← Nat.cast_mul]
    rw [← Nat.cast_sum, sum_choose_sub_mul_choose (p - 1) i.val j.val, ← hp1]
    exact choose_prime_zmod hp (by omega) (by have := i.isLt; have := j.isLt; omega)
  have hsplit := Finset.sum_range_add_sum_Ico
    (fun k => (((p - 1 - k).choose i.val : ℕ) : ZMod p) * ((k.choose j.val : ℕ) : ZMod p))
    (le_of_lt hnp)
  rw [hfull] at hsplit
  linear_combination (-1 : ZMod p) ^ i.val * hsplit

def row0Trans {n p : ℕ} (hn : 0 < n) (v : Fin n → ZMod p) : Matrix (Fin n) (Fin n) (ZMod p) :=
  1 + Matrix.of fun i j => if i = ⟨0, hn⟩ then v j else 0

lemma row0Trans_zero {n p : ℕ} (hn : 0 < n) : row0Trans (p := p) hn 0 = 1 := by
  ext i j
  simp [row0Trans]

lemma row0Trans_mul {n p : ℕ} (hn : 0 < n) {v w : Fin n → ZMod p}
    (hv : v ⟨0, hn⟩ = 0) :
    row0Trans hn v * row0Trans hn w = row0Trans hn (v + w) := by
  ext i j
  simp only [row0Trans, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    Matrix.add_apply, Matrix.of_apply, Pi.add_apply]
  have hzero : (Matrix.of (fun a b : Fin n => if a = ⟨0, hn⟩ then v b else 0) *
      Matrix.of (fun a b : Fin n => if a = ⟨0, hn⟩ then w b else 0)) i j = 0 := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    simp only [Matrix.of_apply]
    by_cases hk : k = ⟨0, hn⟩
    · subst hk
      simp [hv]
    · simp [hk]
  rw [hzero]
  by_cases hi : i = ⟨0, hn⟩
  · simp [hi]
    ring
  · simp [hi]

lemma row0Trans_pow {n p : ℕ} (hn : 0 < n) {v : Fin n → ZMod p} (hv : v ⟨0, hn⟩ = 0) :
    ∀ m : ℕ, (row0Trans hn v) ^ m = row0Trans hn ((m : ZMod p) • v)
  | 0 => by simp [row0Trans_zero]
  | m + 1 => by
    rw [pow_succ, row0Trans_pow hn hv m]
    have hmv : ((m : ZMod p) • v) ⟨0, hn⟩ = 0 := by simp [hv]
    rw [row0Trans_mul hn hmv, Nat.cast_succ, add_smul, one_smul]

lemma row0Trans_smul_mem {n p : ℕ} [NeZero p] (hn : 0 < n) {v : Fin n → ZMod p}
    (hv : v ⟨0, hn⟩ = 0) (hmem : row0Trans hn v ∈ myGenerated n p) (c : ZMod p) :
    row0Trans hn (c • v) ∈ myGenerated n p := by
  have hpow := (myGenerated n p).pow_mem hmem c.val
  rw [row0Trans_pow hn hv c.val, ZMod.natCast_zmod_val] at hpow
  exact hpow

lemma row0Trans_conj_transpose {n p : ℕ} [NeZero p] (hn : 0 < n) {v : Fin n → ZMod p}
    (hv : v ⟨0, hn⟩ = 0) (hmem : row0Trans hn v ∈ myGenerated n p) :
    (myPascal n p).mulVec v ⟨0, hn⟩ = 0 ∧
      row0Trans hn ((myPascal n p).mulVec v) ∈ myGenerated n p := by
  let z0 : Fin n := ⟨0, hn⟩
  have h0 : (myPascal n p).mulVec v z0 = 0 := by
    rw [Matrix.mulVec, dotProduct]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k = z0
    · subst hk
      rw [hv, mul_zero]
    · have hgt : z0 < k := by
        have : 0 ≠ k.val := fun e => hk (Fin.ext e.symm)
        change 0 < k.val
        omega
      rw [myPascal_above n p hgt, zero_mul]
  refine ⟨h0, ?_⟩
  set Q := (myPascal n p).transpose
  have hQ : Q ∈ myGenerated n p := mem_transpose n p
  obtain ⟨Qi, hQi, _, hQiQ⟩ := exists_inv_mem hQ
  have hprod : Qi * row0Trans hn v * Q ∈ myGenerated n p :=
    (myGenerated n p).mul_mem ((myGenerated n p).mul_mem hQi hmem) hQ
  suffices heq : Qi * row0Trans hn v * Q = row0Trans hn ((myPascal n p).mulVec v) by
    exact heq ▸ hprod
  have hQe0 : ∀ i : Fin n, Q i z0 = (1 : Matrix (Fin n) (Fin n) (ZMod p)) i z0 := by
    intro i
    by_cases hi : i = z0
    · subst hi
      simp [Q, myPascal_diag]
    · have hgt : z0 < i := by
        have : 0 ≠ i.val := fun e => hi (Fin.ext e.symm)
        change 0 < i.val
        omega
      simp [Q, hi, myPascal_above n p hgt]
  have hQie0 : ∀ i : Fin n, Qi i z0 = if i = z0 then 1 else 0 := by
    intro i
    have h1 := congrFun (congrFun hQiQ i) z0
    rw [Matrix.mul_apply] at h1
    have hsum : ∑ k : Fin n, Qi i k * Q k z0 = Qi i z0 := by
      rw [Finset.sum_eq_single z0]
      · simp [hQe0 z0]
      · intro k _ hk
        rw [hQe0 k]
        simp [hk]
      · simp
    rw [hsum] at h1
    simpa [Matrix.one_apply] using h1
  ext i j
  have hstep : (Qi * row0Trans hn v * Q) i j =
      (Qi * Q) i j + (Qi * Matrix.of (fun a b : Fin n => if a = ⟨0, hn⟩ then v b else 0) * Q) i j := by
    simp only [row0Trans, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.add_apply]
  rw [hstep, hQiQ]
  simp only [row0Trans, Matrix.add_apply]
  congr 1
  rw [Matrix.mul_apply]
  have hinner : ∀ b : Fin n,
      (Qi * Matrix.of (fun a c : Fin n => if a = ⟨0, hn⟩ then v c else 0)) i b =
        (if i = ⟨0, hn⟩ then 1 else 0) * v b := by
    intro b
    rw [Matrix.mul_apply, Finset.sum_eq_single z0]
    · simp [z0, hQie0 i]
    · intro k _ hk
      simp [z0, hk]
    · simp
  simp_rw [hinner, mul_assoc, ← Finset.mul_sum]
  have hvQ : ∑ b : Fin n, v b * Q b j = (myPascal n p).mulVec v j := by
    simp only [Q, Matrix.transpose_apply, Matrix.mulVec, dotProduct, mul_comm]
  rw [hvQ]
  by_cases hi : i = ⟨0, hn⟩ <;> simp [hi]

def FirstAt {n p : ℕ} (v : Fin n → ZMod p) (i : Fin n) : Prop :=
  (∀ j < i, v j = 0) ∧ v i ≠ 0

def myDelta (n p : ℕ) : Matrix (Fin n) (Fin n) (ZMod p) := myPascal n p - 1

lemma myDelta_above (n p : ℕ) {i j : Fin n} (hij : i ≤ j) : myDelta n p i j = 0 := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · simp [myDelta, myPascal_diag]
  · simp [myDelta, myPascal_above n p hlt, hlt.ne]

lemma myDelta_below {n p : ℕ} (hp : p.Prime) (hnp : n < p) (i : Fin n) (hi : i.val + 1 < n) :
    myDelta n p ⟨i.val + 1, hi⟩ i ≠ 0 := by
  have hne : (⟨i.val + 1, hi⟩ : Fin n) ≠ i := by
    intro e
    have := congrArg Fin.val e
    change i.val + 1 = i.val at this
    omega
  have hcast : ((i.val + 1 : ℕ) : ZMod p) ≠ 0 :=
    natCast_ne_zero_of_pos_lt hp (by omega) (hi.trans hnp)
  simpa [myDelta, myPascal, Matrix.one_apply, hne, Nat.choose_succ_self_right] using hcast

lemma myDelta_forward {n p : ℕ} [Fact p.Prime] (hnp : n < p)
    {i : Fin n} (hi : i.val + 1 < n) {v : Fin n → ZMod p} (hv : FirstAt v i) :
    FirstAt ((myDelta n p).mulVec v) ⟨i.val + 1, hi⟩ := by
  have hp : p.Prime := Fact.out
  constructor
  · intro j hj
    change ∑ k : Fin n, myDelta n p j k * v k = 0
    apply Finset.sum_eq_zero
    intro k _
    by_cases hlow : k < i
    · rw [hv.1 k hlow, mul_zero]
    · rw [myDelta_above n p (show j ≤ k by
          change j.val ≤ k.val
          change j.val < i.val + 1 at hj
          rw [not_lt] at hlow
          change i.val ≤ k.val at hlow
          omega), zero_mul]
  · change (∑ k : Fin n, myDelta n p ⟨i.val + 1, hi⟩ k * v k) ≠ 0
    rw [Finset.sum_eq_single i]
    · exact mul_ne_zero (myDelta_below hp hnp i hi) hv.2
    · intro k _ hk
      by_cases hlow : k < i
      · rw [hv.1 k hlow, mul_zero]
      · rw [myDelta_above n p (show (⟨i.val + 1, hi⟩ : Fin n) ≤ k from by
            change i.val + 1 ≤ k.val
            have hgt : i < k := lt_of_le_of_ne (le_of_not_gt hlow) (Ne.symm hk)
            exact hgt), zero_mul]
    · simp

lemma row0_all_transvections {n p : ℕ} [Fact p.Prime] (hn3 : 3 ≤ n) (hnp : n < p)
    {u : Fin n → ZMod p} (hu0 : u ⟨0, by omega⟩ = 0) (hu1 : u ⟨1, by omega⟩ ≠ 0)
    (humem : row0Trans (by omega) u ∈ myGenerated n p) :
    ∀ (j : Fin n), j ≠ ⟨0, by omega⟩ → ∀ c : ZMod p,
      Matrix.transvection ⟨0, by omega⟩ j c ∈ myGenerated n p := by
  have hn0 : 0 < n := by omega
  have hn1 : 1 < n := by omega
  let z0 : Fin n := ⟨0, hn0⟩
  let V : Submodule (ZMod p) (Fin n → ZMod p) :=
    { carrier := { v | v z0 = 0 ∧ row0Trans hn0 v ∈ myGenerated n p }
      zero_mem' := ⟨rfl, by rw [row0Trans_zero]; exact (myGenerated n p).one_mem⟩
      add_mem' := fun {a b} ha hb =>
        ⟨by simp [ha.1, hb.1], by rw [← row0Trans_mul hn0 ha.1]; exact (myGenerated n p).mul_mem ha.2 hb.2⟩
      smul_mem' := fun c {a} ha =>
        ⟨by simp [ha.1], row0Trans_smul_mem hn0 ha.1 ha.2 c⟩ }
  have hadv : ∀ v ∈ V, (myDelta n p).mulVec v ∈ V := by
    intro v hv
    have hpv : (myPascal n p).mulVec v ∈ V := row0Trans_conj_transpose hn0 hv.1 hv.2
    have heq : (myDelta n p).mulVec v = (myPascal n p).mulVec v - v := by
      rw [myDelta, Matrix.sub_mulVec, Matrix.one_mulVec]
    rw [heq]
    exact V.sub_mem hpv hv
  have huV : u ∈ V := ⟨hu0, humem⟩
  have huFirst : FirstAt u ⟨1, hn1⟩ := by
    refine ⟨?_, hu1⟩
    intro j hj
    have hj0 : j = z0 := by
      ext
      change j.val < 1 at hj
      dsimp [z0]
      omega
    rw [hj0]
    exact hu0
  have hstep : ∀ d : ℕ, ∀ hd : 1 + d < n, ∃ y ∈ V, FirstAt y ⟨1 + d, hd⟩ := by
    intro d
    induction d with
    | zero =>
      intro hd
      exact ⟨u, huV, by simpa using huFirst⟩
    | succ d ih =>
      intro hd
      obtain ⟨y, hyV, hyF⟩ := ih (by omega)
      exact ⟨(myDelta n p).mulVec y, hadv y hyV,
        by simpa only [show 1 + d + 1 = 1 + (d + 1) by omega] using myDelta_forward hnp hd hyF⟩
  have hspan : ∀ m : ℕ, ∀ v : Fin n → ZMod p, v z0 = 0 →
      (∀ i : Fin n, i.val < n - m → v i = 0) → v ∈ V := by
    intro m
    induction m with
    | zero =>
      intro v _ hvlow
      have hv0 : v = 0 := funext fun i => hvlow i (by simp [i.isLt])
      exact hv0 ▸ V.zero_mem
    | succ m ih =>
      intro v hvz0 hvlow
      by_cases hmn : n - (m + 1) = 0
      · apply ih v hvz0
        intro i hi
        have hi0 : i = z0 := by ext; dsimp [z0]; omega
        rw [hi0]
        exact hvz0
      · have hlt : n - (m + 1) < n := by omega
        let idx : Fin n := ⟨n - (m + 1), hlt⟩
        obtain ⟨y, hyV, hyF⟩ := hstep (n - (m + 1) - 1) (by omega)
        have hidx_eq : (⟨1 + (n - (m + 1) - 1), by omega⟩ : Fin n) = idx := by
          ext; simp [idx]; omega
        have hyIdx : FirstAt y idx := hidx_eq ▸ hyF
        let a : ZMod p := v idx * (y idx)⁻¹
        have hdiff : v - a • y ∈ V := by
          apply ih (v - a • y) (by simp [hvz0, hyV.1])
          intro i hi
          by_cases heq : i = idx
          · subst heq
            simp [a, mul_assoc, inv_mul_cancel₀ hyIdx.2]
          · have hlt_i : i < idx := by
              change i.val < n - (m + 1)
              have hne : i.val ≠ n - (m + 1) := fun e => heq (Fin.ext e)
              omega
            simp [hvlow i hlt_i, hyIdx.1 i hlt_i]
        simpa using V.add_mem hdiff (V.smul_mem a hyV)
  intro j hj c
  let v : Fin n → ZMod p := fun k => if k = j then c else 0
  have hvz0 : v z0 = 0 := if_neg (Ne.symm hj)
  have hvV : v ∈ V := hspan n v hvz0 (by intro i hi; simp at hi)
  have heq : row0Trans hn0 v = Matrix.transvection z0 j c := by
    ext a b
    simp only [row0Trans, Matrix.transvection, Matrix.single, Matrix.add_apply, Matrix.of_apply,
      v, z0]
    by_cases ha : a = ⟨0, hn0⟩ <;> by_cases hb : j = b <;> simp [ha, hb, eq_comm]
  exact heq ▸ hvV.2

lemma transvection_transpose {n p : ℕ} (i j : Fin n) (c : ZMod p) :
    (Matrix.transvection i j c).transpose = Matrix.transvection j i c := by
  ext a b
  simp only [Matrix.transvection, Matrix.transpose_apply, Matrix.add_apply, Matrix.one_apply,
    Matrix.single]
  by_cases hab : a = b <;> by_cases h1 : i = b <;> by_cases h2 : j = a <;>
    simp [hab, eq_comm, h1, h2]

lemma transvec_mul_apply {n p : ℕ} (u v r s : Fin n) (c : ZMod p)
    (M : Matrix (Fin n) (Fin n) (ZMod p)) :
    (Matrix.transvection u v c * M) r s = M r s + if r = u then c * M v s else 0 := by
  by_cases hru : r = u
  · subst hru
    simp
  · rw [if_neg hru, add_zero]
    exact Matrix.transvection_mul_apply_of_ne u v r s hru c M

lemma transvection_commutator {n p : ℕ} {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (c : ZMod p) :
    Matrix.transvection i j c * Matrix.transvection j k 1 *
      Matrix.transvection i j (-c) * Matrix.transvection j k (-1) =
      Matrix.transvection i k c := by
  have hassoc : Matrix.transvection i j c * Matrix.transvection j k (1 : ZMod p) *
        Matrix.transvection i j (-c) * Matrix.transvection j k (-1) =
      Matrix.transvection i j c *
        (Matrix.transvection j k 1 *
          (Matrix.transvection i j (-c) * Matrix.transvection j k (-1))) := by
    simp [Matrix.mul_assoc]
  rw [hassoc]
  refine Matrix.ext fun r s => ?_
  simp_rw [transvec_mul_apply]
  simp only [Matrix.transvection, Matrix.single, Matrix.add_apply, Matrix.one_apply,
    Matrix.of_apply]
  by_cases hri : r = i
  · subst hri
    by_cases hsk : k = s
    · subst hsk
      simp only [hij, hij.symm, hjk, hik, hik.symm, ↓reduceIte, and_self, false_and]
      ring
    · simp only [hij, hij.symm, hjk, hik.symm, hsk, ↓reduceIte, and_self, and_false]
      ring
  · by_cases hrj : r = j
    · subst hrj
      by_cases hsk : k = s
      · subst hsk
        simp only [hij, hij.symm, hjk, hik.symm, ↓reduceIte, and_self, false_and]
        ring
      · simp only [hij, hij.symm, hjk, hik.symm, hsk, ↓reduceIte, and_self, and_false]
        ring
    · simp only [hri, Ne.symm hri, hrj, Ne.symm hrj, ↓reduceIte, false_and, add_zero]

lemma all_transvections_of_row0 {n p : ℕ} [Fact p.Prime] (hn3 : 3 ≤ n)
    (hrow0 : ∀ (j : Fin n), j ≠ ⟨0, by omega⟩ → ∀ c : ZMod p,
      Matrix.transvection ⟨0, by omega⟩ j c ∈ myGenerated n p) :
    ∀ (i j : Fin n), i ≠ j → ∀ c : ZMod p,
      Matrix.transvection i j c ∈ myGenerated n p := by
  let z0 : Fin n := ⟨0, by omega⟩
  have hcol0 : ∀ (i : Fin n), i ≠ z0 → ∀ c : ZMod p,
      Matrix.transvection i z0 c ∈ myGenerated n p := by
    intro i hi c
    rw [← transvection_transpose z0 i c]
    exact transpose_mem (hrow0 i hi c)
  intro i j hij c
  by_cases hi : i = z0
  · subst hi
    exact hrow0 j (Ne.symm hij) c
  · by_cases hj : j = z0
    · subst hj
      exact hcol0 i hi c
    · rw [← transvection_commutator hi (Ne.symm hj) hij c]
      exact (myGenerated n p).mul_mem
        ((myGenerated n p).mul_mem
          ((myGenerated n p).mul_mem (hcol0 i hi c) (hrow0 j hj 1))
          (hcol0 i hi (-c)))
        (hrow0 j hj (-1))

lemma diag_pair_eq_transvections {n p : ℕ} [Fact p.Prime] {i j : Fin n} (hij : i ≠ j)
    {a : ZMod p} (ha : a ≠ 0) :
    Matrix.diagonal (fun k => if k = i then a else if k = j then a⁻¹ else 1) =
      (Matrix.transvection i j a * Matrix.transvection j i (-a⁻¹) * Matrix.transvection i j a) *
      (Matrix.transvection i j (-1) * Matrix.transvection j i 1 * Matrix.transvection i j (-1)) := by
  have hassoc :
      (Matrix.transvection i j a * Matrix.transvection j i (-a⁻¹) * Matrix.transvection i j a) *
        (Matrix.transvection i j (-1) * Matrix.transvection j i 1 * Matrix.transvection i j (-1)) =
      Matrix.transvection i j a *
        (Matrix.transvection j i (-a⁻¹) *
          (Matrix.transvection i j a *
            (Matrix.transvection i j (-1) *
              (Matrix.transvection j i 1 * Matrix.transvection i j (-1))))) := by
    simp [Matrix.mul_assoc]
  rw [hassoc]
  refine Matrix.ext fun r s => ?_
  simp_rw [transvec_mul_apply]
  simp only [Matrix.transvection, Matrix.single, Matrix.diagonal, Matrix.add_apply,
    Matrix.one_apply, Matrix.of_apply]
  by_cases hri : r = i
  · subst hri
    by_cases hsi : s = r
    · subst hsi
      simp only [hij, hij.symm, ↓reduceIte, and_self, and_false]
      field_simp [ha]
      ring
    · by_cases hsj : j = s
      · subst hsj
        simp only [hij, hij.symm, ↓reduceIte, and_self, false_and]
        field_simp [ha]
        ring
      · simp only [hij, hij.symm, Ne.symm hsi, hsj, ↓reduceIte, and_self, and_false]
        field_simp [ha]
        ring
  · by_cases hrj : r = j
    · subst hrj
      by_cases hsi : i = s
      · subst hsi
        simp only [hij, hij.symm, ↓reduceIte, and_self, and_false]
        field_simp [ha]
        ring
      · by_cases hsj : s = r
        · subst hsj
          simp only [hij, hij.symm, ↓reduceIte, and_self, false_and]
          field_simp [ha]
          ring
        · simp only [hij, hij.symm, hsi, Ne.symm hsj, ↓reduceIte, and_self, and_false]
          field_simp [ha]
          ring
    · by_cases hrs : r = s
      · subst hrs
        simp only [hri, Ne.symm hri, hrj, ↓reduceIte, false_and, add_zero]
      · simp only [hrs, hri, Ne.symm hri, hrj, ↓reduceIte, false_and, add_zero]

lemma sl_of_all_transvections {n p : ℕ} [Fact p.Prime] (hn3 : 3 ≤ n)
    (htrans : ∀ (i j : Fin n), i ≠ j → ∀ c : ZMod p,
      Matrix.transvection i j c ∈ myGenerated n p) :
    ∀ A : Matrix (Fin n) (Fin n) (ZMod p), A.det = 1 → A ∈ myGenerated n p := by
  let z0 : Fin n := ⟨0, by omega⟩
  have hdiag_pair : ∀ (j : Fin n), z0 ≠ j → ∀ {a : ZMod p}, a ≠ 0 →
      Matrix.diagonal (fun k => if k = z0 then a else if k = j then a⁻¹ else 1) ∈
        myGenerated n p := by
    intro j hj a ha
    rw [diag_pair_eq_transvections hj ha]
    exact (myGenerated n p).mul_mem
      ((myGenerated n p).mul_mem
        ((myGenerated n p).mul_mem (htrans z0 j hj a) (htrans j z0 hj.symm (-a⁻¹)))
        (htrans z0 j hj a))
      ((myGenerated n p).mul_mem
        ((myGenerated n p).mul_mem (htrans z0 j hj (-1)) (htrans j z0 hj.symm 1))
        (htrans z0 j hj (-1)))
  have hdiag_step : ∀ (m : ℕ) (D : Fin n → ZMod p),
      (Matrix.diagonal D).det = 1 → (∀ k : Fin n, m + 1 ≤ k.val → D k = 1) →
      Matrix.diagonal D ∈ myGenerated n p := by
    intro m
    induction m with
    | zero =>
      intro D hdet hones
      rw [Matrix.det_diagonal] at hdet
      have hz0_eq : D z0 = 1 := by
        rw [← Finset.mul_prod_erase Finset.univ D (Finset.mem_univ z0)] at hdet
        have hprod1 : ∏ k ∈ Finset.univ.erase z0, D k = 1 := by
          apply Finset.prod_eq_one
          intro k hk
          have hne : k ≠ z0 := (Finset.mem_erase.mp hk).1
          apply hones k
          have : k.val ≠ 0 := fun e => hne (Fin.ext e)
          omega
        rw [hprod1, mul_one] at hdet
        exact hdet
      have hD1 : D = fun _ => 1 := by
        ext k
        by_cases hk : k = z0
        · subst hk; exact hz0_eq
        · apply hones k
          have : k.val ≠ 0 := fun e => hk (Fin.ext e)
          omega
      rw [hD1, Matrix.diagonal_one]
      exact (myGenerated n p).one_mem
    | succ m ih =>
      intro D hdet hones
      by_cases hmn : m + 1 < n
      · let idx : Fin n := ⟨m + 1, hmn⟩
        have hidx_ne : z0 ≠ idx := by
          intro e
          have := congrArg Fin.val e
          change 0 = m + 1 at this
          omega
        have ha : D idx ≠ 0 := by
          rw [Matrix.det_diagonal] at hdet
          intro hz
          have : (∏ k : Fin n, D k) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ idx) hz
          rw [hdet] at this
          exact one_ne_zero this
        let D' : Fin n → ZMod p := fun k =>
          if k = z0 then D z0 * D idx else if k = idx then 1 else D k
        let Wd : Fin n → ZMod p := fun k =>
          if k = z0 then (D idx)⁻¹ else if k = idx then (D idx)⁻¹⁻¹ else 1
        have hWd_mem : Matrix.diagonal Wd ∈ myGenerated n p :=
          hdiag_pair idx hidx_ne (inv_ne_zero ha)
        have hmul : Matrix.diagonal D' * Matrix.diagonal Wd = Matrix.diagonal D := by
          rw [Matrix.diagonal_mul_diagonal]
          congr 1
          ext k
          by_cases hk0 : k = z0
          · subst hk0
            simp [D', Wd, mul_assoc, mul_inv_cancel₀ ha]
          · by_cases hki : k = idx
            · subst hki
              simp [D', Wd, hk0]
            · simp [D', Wd, hk0, hki]
        have hdet' : (Matrix.diagonal D').det = 1 := by
          have h1 := congrArg Matrix.det hmul
          rw [Matrix.det_mul, det_of_mem hWd_mem, mul_one, hdet] at h1
          exact h1
        have hones' : ∀ k : Fin n, m + 1 ≤ k.val → D' k = 1 := by
          intro k hk
          have hk0 : k ≠ z0 := by
            intro e; subst e; simp [z0] at hk
          by_cases hki : k = idx
          · subst hki; simp [D', hk0]
          · have hk2 : m + 2 ≤ k.val := by
              have : k.val ≠ m + 1 := fun e => hki (Fin.ext e)
              omega
            simp [D', hk0, hki, hones k hk2]
        rw [← hmul]
        exact (myGenerated n p).mul_mem (ih D' hdet' hones') hWd_mem
      · exact ih D hdet fun k hk => hones k (by have := k.isLt; omega)
  intro A hAdet
  refine Matrix.diagonal_transvection_induction (fun M => M ∈ myGenerated n p) A ?_ ?_ ?_
  · intro D hD
    rw [hAdet] at hD
    exact hdiag_step n D hD (fun k hk => by have := k.isLt; omega)
  · intro t
    exact htrans t.i t.j t.hij t.c
  · intro B C hB hC
    exact (myGenerated n p).mul_mem hB hC

lemma case_p_eq_n_add_one {n p : ℕ} [Fact p.Prime] (hn3 : 3 ≤ n) (hp_eq : p = n + 1) :
    ∀ A : Matrix (Fin n) (Fin n) (ZMod p), A.det = 1 → A ∈ myGenerated n p := by
  have hp : p.Prime := Fact.out
  have hp5 : 5 ≤ p := by
    by_contra hlt
    have : p = 4 := by omega
    subst this
    exact absurd hp (by decide)
  have hodd_p : Odd p := hp.odd_of_ne_two (by omega)
  have heven_n : Even n := by
    rcases hodd_p with ⟨k, hk⟩
    refine ⟨k, by omega⟩
  have hpow_n : (-1 : ZMod p) ^ n = 1 := heven_n.neg_one_pow
  have hnp : n < p := by omega
  have hn0 : 0 < n := by omega
  have hn1 : 1 < n := by omega
  let z0 : Fin n := ⟨0, hn0⟩
  have hchoose_n : ∀ j : Fin n, ((n.choose j.val : ℕ) : ZMod p) = (-1 : ZMod p) ^ j.val := by
    intro j
    have h0 := choose_add_mod_prime (p := p) (i := j.val) (k := 0) (j.isLt.trans hnp) (by omega)
    have hsub : p - 1 - 0 = n := by omega
    rw [add_zero, Nat.choose_self, Nat.cast_one, hsub] at h0
    calc
      ((n.choose j.val : ℕ) : ZMod p) =
          (-1 : ZMod p) ^ j.val * ((-1 : ZMod p) ^ j.val * ((n.choose j.val : ℕ) : ZMod p)) := by
        rw [← mul_assoc, ← pow_add, ← two_mul, (even_two_mul j.val).neg_one_pow, one_mul]
      _ = (-1 : ZMod p) ^ j.val := by rw [← h0, mul_one]
  have hw0 : ∀ j : Fin n, wMat n p z0 j = -((-1 : ZMod p) ^ j.val) := by
    intro j
    rw [wMat_apply hnp z0 j]
    have hij : ¬ (z0.val + j.val + 1 = p) := by
      have := j.isLt
      simp [z0]
      omega
    have hIco : Finset.Ico n p = {n} := by rw [hp_eq, Nat.Ico_succ_singleton]
    rw [if_neg hij, hIco, Finset.sum_singleton]
    have hsub : p - 1 - n = 0 := by omega
    simp [z0, hsub, hchoose_n j]
  have hwi : ∀ (i j : Fin n), i ≠ z0 →
      wMat n p i j = if j.val = n - i.val then (-1 : ZMod p) ^ i.val else 0 := by
    intro i j hi
    rw [wMat_apply hnp i j]
    have hi_pos : 0 < i.val := by
      have : i.val ≠ 0 := fun e => hi (Fin.ext e)
      omega
    have hIco : Finset.Ico n p = {n} := by rw [hp_eq, Nat.Ico_succ_singleton]
    have hsub : p - 1 - n = 0 := by omega
    rw [hIco, Finset.sum_singleton, hsub, Nat.choose_eq_zero_of_lt hi_pos]
    simp only [Nat.cast_zero, zero_mul, mul_zero, sub_zero]
    have hcond : (i.val + j.val + 1 = p) ↔ (j.val = n - i.val) := by
      have := i.isLt; have := j.isLt; omega
    by_cases hc : j.val = n - i.val
    · rw [if_pos (hcond.mpr hc), if_pos hc, mul_one]
    · rw [if_neg (mt hcond.mp hc), if_neg hc, mul_zero]
  let u : Fin n → ZMod p := fun j => if j = z0 then 0 else (-1 : ZMod p) ^ j.val - 1
  have hw2 : wMat n p * wMat n p = row0Trans hn0 u := by
    ext i j
    rw [Matrix.mul_apply]
    by_cases hi : i = z0
    · subst hi
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0)]
      rw [hw0 z0, hw0 j]
      by_cases hj : j = z0
      · subst hj
        have herase : ∑ k ∈ Finset.univ.erase z0, wMat n p z0 k * wMat n p k z0 = 0 := by
          apply Finset.sum_eq_zero
          intro k hk
          have hk0 : k ≠ z0 := (Finset.mem_erase.mp hk).1
          rw [hwi k z0 hk0, if_neg (by have := k.isLt; simp [z0]; omega), mul_zero]
        rw [herase]
        simp [row0Trans, u, z0]
      · let k0 : Fin n := ⟨n - j.val, by
          have := j.isLt; have : j.val ≠ 0 := fun e => hj (Fin.ext e); omega⟩
        have hk0_ne : k0 ≠ z0 := by
          intro e
          have := congrArg Fin.val e
          simp [k0, z0] at this
          have := j.isLt
          omega
        have hk0_mem : k0 ∈ Finset.univ.erase z0 := Finset.mem_erase.mpr ⟨hk0_ne, Finset.mem_univ k0⟩
        rw [Finset.sum_eq_single k0]
        · rw [hw0 k0, hwi k0 j hk0_ne, if_pos (by simp [k0]; omega)]
          have h1 : -((-1 : ZMod p) ^ k0.val) * (-1 : ZMod p) ^ k0.val = -1 := by
            rw [neg_mul, ← pow_add, ← two_mul, (even_two_mul k0.val).neg_one_pow]
          rw [h1]
          simp [row0Trans, Ne.symm hj, u, hj, z0]
          ring
        · intro k hk hkne
          have hkz0 : k ≠ z0 := (Finset.mem_erase.mp hk).1
          have hne_val : j.val ≠ n - k.val := by
            intro e
            apply hkne
            ext
            simp [k0]
            omega
          rw [hwi k j hkz0, if_neg hne_val, mul_zero]
        · intro hnot; exact absurd hk0_mem hnot
    · let k0 : Fin n := ⟨n - i.val, by
        have := i.isLt
        have : i.val ≠ 0 := fun e => hi (Fin.ext e)
        omega⟩
      have hk0_ne : k0 ≠ z0 := by
        intro e
        have := congrArg Fin.val e
        simp [k0, z0] at this
        have := i.isLt
        omega
      rw [Finset.sum_eq_single k0]
      · rw [hwi i k0 hi, if_pos rfl, hwi k0 j hk0_ne]
        have hcond : (j.val = n - k0.val) ↔ (i = j) := by
          constructor
          · intro e; ext; simp [k0] at e; have := i.isLt; omega
          · rintro rfl; simp [k0]; have := i.isLt; omega
        by_cases hij_eq : i = j
        · rw [if_pos (hcond.mpr hij_eq), ← pow_add]
          have hsum_exp : i.val + k0.val = n := by simp [k0]
          rw [hsum_exp, hpow_n]
          subst hij_eq
          simp [row0Trans, z0, hi]
        · rw [if_neg (mt hcond.mp hij_eq), mul_zero]
          simp [row0Trans, z0, hi, hij_eq]
      · intro k _ hkne
        have hne_val : k.val ≠ n - i.val := fun e => hkne (Fin.ext e)
        rw [hwi i k hi, if_neg hne_val, zero_mul]
      · simp
  have hu0 : u z0 = 0 := by simp [u]
  have hu1 : u ⟨1, hn1⟩ ≠ 0 := by
    have hne : (⟨1, hn1⟩ : Fin n) ≠ z0 := by
      intro e; have := congrArg Fin.val e; simp [z0] at this
    simp only [u, if_neg hne, pow_one]
    have h2 : (-1 : ZMod p) - 1 = -((2 : ℕ) : ZMod p) := by norm_num
    rw [h2, neg_ne_zero]
    exact natCast_ne_zero_of_pos_lt hp (by omega) (by omega)
  have humem : row0Trans hn0 u ∈ myGenerated n p :=
    hw2 ▸ (myGenerated n p).mul_mem (wMat_mem n p) (wMat_mem n p)
  exact sl_of_all_transvections hn3
    (all_transvections_of_row0 hn3 (row0_all_transvections hn3 hnp hu0 hu1 humem))

def UpperTwoBlock {n p : ℕ} (hn3 : 3 ≤ n) (M : Matrix (Fin n) (Fin n) (ZMod p))
    (a b c d : ZMod p) : Prop :=
  M ⟨0, by omega⟩ ⟨0, by omega⟩ = a ∧
  M ⟨0, by omega⟩ ⟨1, by omega⟩ = b ∧
  M ⟨1, by omega⟩ ⟨0, by omega⟩ = c ∧
  M ⟨1, by omega⟩ ⟨1, by omega⟩ = d ∧
  ∀ (i j : Fin n), 2 ≤ i.val → M i j = (1 : Matrix (Fin n) (Fin n) (ZMod p)) i j

lemma sum_fin_split_two {n : ℕ} {R : Type*} [AddCommMonoid R] (hn3 : 3 ≤ n)
    (f : Fin n → R) (hzero : ∀ k : Fin n, 2 ≤ k.val → f k = 0) :
    ∑ k : Fin n, f k = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hne : i1 ≠ i0 := by intro e; have := congrArg Fin.val e; simp [i0, i1] at this
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i1⟩)]
  have hrest : ∑ k ∈ (Finset.univ.erase i0).erase i1, f k = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have hk1 : k ≠ i1 := (Finset.mem_erase.mp hk).1
    have hk0 : k ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    apply hzero k
    have h0 : k.val ≠ 0 := fun e => hk0 (Fin.ext e)
    have h1 : k.val ≠ 1 := fun e => hk1 (Fin.ext e)
    omega
  rw [hrest, add_zero]

lemma upperTwoBlock_mul {n p : ℕ} (hn3 : 3 ≤ n) {M₁ M₂ : Matrix (Fin n) (Fin n) (ZMod p)}
    {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ZMod p}
    (h1 : UpperTwoBlock hn3 M₁ a₁ b₁ c₁ d₁)
    (h2 : UpperTwoBlock hn3 M₂ a₂ b₂ c₂ d₂) :
    UpperTwoBlock hn3 (M₁ * M₂)
      (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂) (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) := by
  rcases h1 with ⟨ha1, hb1, hc1, hd1, hbot1⟩
  rcases h2 with ⟨ha2, hb2, hc2, hd2, hbot2⟩
  have hcol_lt2 : ∀ (k j : Fin n), 2 ≤ k.val → j.val < 2 → M₂ k j = 0 := by
    intro k j hk hj
    rw [hbot2 k j hk]
    have hne : k ≠ j := by intro e; subst e; omega
    simp [hne]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.mul_apply, sum_fin_split_two hn3]
    · rw [ha1, hb1, ha2, hc2]
    · intro k hk; rw [hcol_lt2 k ⟨0, by omega⟩ hk (by simp), mul_zero]
  · rw [Matrix.mul_apply, sum_fin_split_two hn3]
    · rw [ha1, hb1, hb2, hd2]
    · intro k hk; rw [hcol_lt2 k ⟨1, by omega⟩ hk (by simp), mul_zero]
  · rw [Matrix.mul_apply, sum_fin_split_two hn3]
    · rw [hc1, hd1, ha2, hc2]
    · intro k hk; rw [hcol_lt2 k ⟨0, by omega⟩ hk (by simp), mul_zero]
  · rw [Matrix.mul_apply, sum_fin_split_two hn3]
    · rw [hc1, hd1, hb2, hd2]
    · intro k hk; rw [hcol_lt2 k ⟨1, by omega⟩ hk (by simp), mul_zero]
  · intro i j hi
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [hbot1 i i hi, Matrix.one_apply_eq, one_mul, hbot2 i j hi]
    · intro k _ hki
      rw [hbot1 i k hi, Matrix.one_apply_ne hki.symm, zero_mul]
    · simp

lemma transpose_pow_upper {n p : ℕ} (hn3 : 3 ≤ n) :
    ∀ m : ℕ,
      ((myPascal n p).transpose ^ m) ⟨0, by omega⟩ ⟨0, by omega⟩ = 1 ∧
      ((myPascal n p).transpose ^ m) ⟨0, by omega⟩ ⟨1, by omega⟩ = (m : ZMod p) ∧
      ((myPascal n p).transpose ^ m) ⟨1, by omega⟩ ⟨0, by omega⟩ = 0 ∧
      ((myPascal n p).transpose ^ m) ⟨1, by omega⟩ ⟨1, by omega⟩ = 1 ∧
      ∀ (i j : Fin n), j < i → ((myPascal n p).transpose ^ m) i j = 0
  | 0 => by
    refine ⟨by simp, by simp, ?_, by simp, ?_⟩
    · have hne : (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := by
        intro e; have := congrArg Fin.val e; simp at this
      simp [hne]
    · intro i j hij
      simp [hij.ne']
  | m + 1 => by
    obtain ⟨h00, h01, h10, h11, htri⟩ := transpose_pow_upper hn3 m
    have hQtri : ∀ (i j : Fin n), j < i → (myPascal n p).transpose i j = 0 :=
      fun i j hij => myPascal_above n p hij
    have hQdiag : ∀ i : Fin n, (myPascal n p).transpose i i = 1 :=
      fun i => myPascal_diag n p i
    have hQ01 : (myPascal n p).transpose ⟨0, by omega⟩ ⟨1, by omega⟩ = 1 := by simp [myPascal]
    rw [pow_succ]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [Matrix.mul_apply, sum_fin_split_two hn3]
      · rw [h00, h01, hQdiag, hQtri ⟨1, by omega⟩ ⟨0, by omega⟩ (by change 0 < 1; omega)]
        ring
      · intro k hk
        rw [hQtri k ⟨0, by omega⟩ (by change 0 < k.val; omega), mul_zero]
    · rw [Matrix.mul_apply, sum_fin_split_two hn3]
      · rw [h00, h01, hQ01, hQdiag, Nat.cast_succ]
        ring
      · intro k hk
        rw [hQtri k ⟨1, by omega⟩ (by change 1 < k.val; omega), mul_zero]
    · rw [Matrix.mul_apply, sum_fin_split_two hn3]
      · rw [h10, h11, hQdiag, hQtri ⟨1, by omega⟩ ⟨0, by omega⟩ (by change 0 < 1; omega)]
        ring
      · intro k hk
        rw [hQtri k ⟨0, by omega⟩ (by change 0 < k.val; omega), mul_zero]
    · rw [Matrix.mul_apply, sum_fin_split_two hn3]
      · rw [h10, h11, hQ01, hQdiag]
        ring
      · intro k hk
        rw [hQtri k ⟨1, by omega⟩ (by change 1 < k.val; omega), mul_zero]
    · intro i j hij
      rw [Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro k _
      by_cases hki : k < i
      · rw [htri i k hki, zero_mul]
      · have hjk : j < k := lt_of_lt_of_le hij (le_of_not_gt hki)
        rw [hQtri k j hjk, mul_zero]

lemma upperTwoBlock_conj_Q {n p : ℕ} [NeZero p] (hn3 : 3 ≤ n)
    {M : Matrix (Fin n) (Fin n) (ZMod p)} (hM_mem : M ∈ myGenerated n p)
    {a b c d : ZMod p} (hM : UpperTwoBlock hn3 M a b c d) (x : ZMod p) :
    ∃ H ∈ myGenerated n p,
      UpperTwoBlock hn3 H
        (a + x * c) (b + x * (d - a) - x ^ 2 * c) c (d - x * c) := by
  have hn0 : 0 < n := by omega
  have hn1 : 1 < n := by omega
  let z0 : Fin n := ⟨0, hn0⟩
  let z1 : Fin n := ⟨1, hn1⟩
  obtain ⟨hq00, hq01, hq10, hq11, hqtri⟩ := transpose_pow_upper (p := p) hn3 x.val
  rw [ZMod.natCast_zmod_val] at hq01
  set Qm := (myPascal n p).transpose ^ x.val
  have hQm_mem : Qm ∈ myGenerated n p := (myGenerated n p).pow_mem (mem_transpose n p) x.val
  obtain ⟨Qmi, hQmi_mem, hQmQmi, hQmiQm⟩ := exists_inv_mem hQm_mem
  have hQmi_col0 : ∀ i : Fin n, 1 ≤ i.val → Qmi i z0 = 0 := by
    intro i hi
    have h1 := congrFun (congrFun hQmiQm i) z0
    rw [Matrix.mul_apply, Finset.sum_eq_single z0] at h1
    · rw [hq00, mul_one] at h1
      have hne : i ≠ z0 := by intro e; subst e; simp [z0] at hi
      simpa [Matrix.one_apply, hne] using h1
    · intro k _ hk
      have hpos : z0 < k := by
        have : k.val ≠ 0 := fun e => hk (Fin.ext e)
        change 0 < k.val; omega
      rw [hqtri k z0 hpos, mul_zero]
    · simp
  have hQmi_00 : Qmi z0 z0 = 1 := by
    have h1 := congrFun (congrFun hQmiQm z0) z0
    rw [Matrix.mul_apply, Finset.sum_eq_single z0] at h1
    · rw [hq00, mul_one] at h1
      simpa using h1
    · intro k _ hk
      have hpos : z0 < k := by
        have : k.val ≠ 0 := fun e => hk (Fin.ext e)
        change 0 < k.val; omega
      rw [hqtri k z0 hpos, mul_zero]
    · simp
  have hQmi_col1 : ∀ i : Fin n, 2 ≤ i.val → Qmi i z1 = 0 := by
    intro i hi
    have h1 := congrFun (congrFun hQmiQm i) z1
    rw [Matrix.mul_apply, sum_fin_split_two hn3] at h1
    · change Qmi i z0 * Qm z0 z1 + Qmi i z1 * Qm z1 z1 = (1 : Matrix _ _ _) i z1 at h1
      rw [hQmi_col0 i (by omega), zero_mul, zero_add, hq11, mul_one] at h1
      have hne : i ≠ z1 := by intro e; subst e; simp [z1] at hi
      simpa [Matrix.one_apply, hne] using h1
    · intro k hk
      rw [hqtri k z1 (by change 1 < k.val; omega), mul_zero]
  have hQmi_11 : Qmi z1 z1 = 1 := by
    have h1 := congrFun (congrFun hQmiQm z1) z1
    rw [Matrix.mul_apply, sum_fin_split_two hn3] at h1
    · change Qmi z1 z0 * Qm z0 z1 + Qmi z1 z1 * Qm z1 z1 = (1 : Matrix _ _ _) z1 z1 at h1
      rw [hQmi_col0 z1 (by simp [z1]), zero_mul, zero_add, hq11, mul_one] at h1
      simpa using h1
    · intro k hk
      rw [hqtri k z1 (by change 1 < k.val; omega), mul_zero]
  have hQmi_01 : Qmi z0 z1 = -x := by
    have h1 := congrFun (congrFun hQmiQm z0) z1
    rw [Matrix.mul_apply, sum_fin_split_two hn3] at h1
    · change Qmi z0 z0 * Qm z0 z1 + Qmi z0 z1 * Qm z1 z1 = (1 : Matrix _ _ _) z0 z1 at h1
      rw [hQmi_00, one_mul, hq01, hq11, mul_one] at h1
      have hne : z0 ≠ z1 := by
        intro e; have := congrArg Fin.val e; simp [z0, z1] at this
      simp only [Matrix.one_apply, hne, ↓reduceIte] at h1
      linear_combination h1
    · intro k hk
      rw [hqtri k z1 (by change 1 < k.val; omega), mul_zero]
  refine ⟨Qm * M * Qmi,
    (myGenerated n p).mul_mem ((myGenerated n p).mul_mem hQm_mem hM_mem) hQmi_mem, ?_⟩
  rcases hM with ⟨ha, hb, hc, hd, hbot⟩
  have hQmM_lt2 : ∀ (i j : Fin n), i.val < 2 → j.val < 2 →
      (Qm * M) i j = Qm i z0 * M z0 j + Qm i z1 * M z1 j := by
    intro i j _ hj
    rw [Matrix.mul_apply, sum_fin_split_two hn3]
    intro k hk
    rw [hbot k j hk]
    have hne : k ≠ j := by intro e; subst e; omega
    simp [hne]
  have hQmM_bot : ∀ (i j : Fin n), 2 ≤ i.val → (Qm * (M - 1)) i j = 0 := by
    intro i j hi
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk2 : 2 ≤ k.val
    · rw [Matrix.sub_apply, hbot k j hk2, sub_self, mul_zero]
    · rw [hqtri i k (by change k.val < i.val; omega), zero_mul]
  have hH_bot : ∀ (i j : Fin n), 2 ≤ i.val →
      (Qm * M * Qmi) i j = (1 : Matrix (Fin n) (Fin n) (ZMod p)) i j := by
    intro i j hi
    have hdecomp : Qm * M * Qmi = Qm * Qmi + Qm * (M - 1) * Qmi := by
      simp [Matrix.mul_sub, Matrix.sub_mul, add_sub_cancel]
    rw [hdecomp, hQmQmi, Matrix.add_apply]
    have hz : (Qm * (M - 1) * Qmi) i j = 0 := by
      rw [Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro k _
      rw [hQmM_bot i k hi, zero_mul]
    rw [hz, add_zero]
  have hH_lt2 : ∀ (i j : Fin n), i.val < 2 → j.val < 2 →
      (Qm * M * Qmi) i j =
        (Qm * M) i z0 * Qmi z0 j + (Qm * M) i z1 * Qmi z1 j := by
    intro i j _ hj
    rw [Matrix.mul_apply, sum_fin_split_two hn3]
    intro k hk
    by_cases hj0 : j = z0
    · rw [hj0, hQmi_col0 k (by omega), mul_zero]
    · have hj1 : j = z1 := by
        ext
        have : j.val ≠ 0 := fun e => hj0 (Fin.ext e)
        dsimp [z1]
        omega
      rw [hj1, hQmi_col1 k hk, mul_zero]
  refine ⟨?_, ?_, ?_, ?_, hH_bot⟩
  · change (Qm * M * Qmi) z0 z0 = a + x * c
    rw [hH_lt2 z0 z0 (by simp [z0]) (by simp [z0]),
      hQmM_lt2 z0 z0 (by simp [z0]) (by simp [z0]),
      hQmM_lt2 z0 z1 (by simp [z0]) (by simp [z1]),
      hq00, hq01, ha, hb, hc, hd, hQmi_00, hQmi_col0 z1 (by simp [z1])]
    ring
  · change (Qm * M * Qmi) z0 z1 = b + x * (d - a) - x ^ 2 * c
    rw [hH_lt2 z0 z1 (by simp [z0]) (by simp [z1]),
      hQmM_lt2 z0 z0 (by simp [z0]) (by simp [z0]),
      hQmM_lt2 z0 z1 (by simp [z0]) (by simp [z1]),
      hq00, hq01, ha, hb, hc, hd, hQmi_01, hQmi_11]
    ring
  · change (Qm * M * Qmi) z1 z0 = c
    rw [hH_lt2 z1 z0 (by simp [z1]) (by simp [z0]),
      hQmM_lt2 z1 z0 (by simp [z1]) (by simp [z0]),
      hQmM_lt2 z1 z1 (by simp [z1]) (by simp [z1]),
      hq10, hq11, ha, hb, hc, hd, hQmi_00, hQmi_col0 z1 (by simp [z1])]
    ring
  · change (Qm * M * Qmi) z1 z1 = d - x * c
    rw [hH_lt2 z1 z1 (by simp [z1]) (by simp [z1]),
      hQmM_lt2 z1 z0 (by simp [z1]) (by simp [z0]),
      hQmM_lt2 z1 z1 (by simp [z1]) (by simp [z1]),
      hq10, hq11, ha, hb, hc, hd, hQmi_01, hQmi_11]
    ring

lemma upperTwoBlock_sq_eq_row0Trans {n p : ℕ} (hn3 : 3 ≤ n)
    {K : Matrix (Fin n) (Fin n) (ZMod p)} {c : ZMod p}
    (hK : UpperTwoBlock hn3 K (-1) c 0 (-1)) :
    ∃ u : Fin n → ZMod p,
      u ⟨0, by omega⟩ = 0 ∧ u ⟨1, by omega⟩ = -2 * c ∧ K * K = row0Trans (by omega) u := by
  have hn0 : 0 < n := by omega
  have hn1 : 1 < n := by omega
  let z0 : Fin n := ⟨0, hn0⟩
  let z1 : Fin n := ⟨1, hn1⟩
  have hK2 : UpperTwoBlock hn3 (K * K) 1 (-2 * c) 0 1 := by
    have h := upperTwoBlock_mul hn3 hK hK
    convert h using 1 <;> ring
  rcases hK with ⟨ha, hb, hc0, hd, hbot⟩
  rcases hK2 with ⟨ha2, hb2, hc2, hd2, hbot2⟩
  let u : Fin n → ZMod p := fun j => if j = z0 then 0 else (K * K) z0 j
  have hz1_ne0 : z1 ≠ z0 := by intro e; have := congrArg Fin.val e; simp [z0, z1] at this
  refine ⟨u, by simp [u, z0], ?_, ?_⟩
  · change (if z1 = z0 then 0 else (K * K) z0 z1) = -2 * c
    rw [if_neg hz1_ne0]
    exact hb2
  · ext i j
    by_cases hi0 : i = z0
    · rw [hi0]
      by_cases hj0 : j = z0
      · rw [hj0]
        simp only [row0Trans, z0, Matrix.add_apply, Matrix.one_apply_eq, Matrix.of_apply,
          ↓reduceIte, u, add_zero]
        exact ha2
      · change (K * K) z0 j = (1 : Matrix _ _ _) z0 j + (if z0 = z0 then u j else 0)
        simp [Ne.symm hj0, u, hj0]
    · have hRHS : row0Trans hn0 u i j = (1 : Matrix (Fin n) (Fin n) (ZMod p)) i j := by
        simp [row0Trans, z0, hi0]
      rw [hRHS]
      by_cases hi1 : i = z1
      · rw [hi1]
        by_cases hj2 : 2 ≤ j.val
        · have hj_ne1 : z1 ≠ j := by intro e; subst e; simp [z1] at hj2
          simp only [Matrix.one_apply, hj_ne1, ↓reduceIte]
          rw [Matrix.mul_apply]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0)]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hz1_ne0, Finset.mem_univ z1⟩)]
          have hj_mem : j ∈ (Finset.univ.erase z0).erase z1 := by
            refine Finset.mem_erase.mpr ⟨hj_ne1.symm, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ j⟩⟩
            intro e; subst e; simp [z0] at hj2
          rw [Finset.sum_eq_single j]
          · change K z1 z0 * K z0 j + (K z1 z1 * K z1 j + K z1 j * K j j) = 0
            rw [hc0, zero_mul, hd, hbot j j hj2, Matrix.one_apply_eq, mul_one]
            ring
          · intro k hk hkj
            have hk0 : k ≠ z0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
            have hk1 : k ≠ z1 := (Finset.mem_erase.mp hk).1
            have hk2 : 2 ≤ k.val := by
              have h0 : k.val ≠ 0 := fun e => hk0 (Fin.ext e)
              have h1 : k.val ≠ 1 := fun e => hk1 (Fin.ext e)
              omega
            rw [hbot k j hk2, Matrix.one_apply_ne hkj, mul_zero]
          · intro hnot; exact absurd hj_mem hnot
        · by_cases hj0 : j = z0
          · rw [hj0]
            simp only [Matrix.one_apply, hz1_ne0, ↓reduceIte]
            exact hc2
          · have hj1 : j = z1 := by
              ext; have : j.val ≠ 0 := fun e => hj0 (Fin.ext e); dsimp [z1]; omega
            rw [hj1, Matrix.one_apply_eq]
            exact hd2
      · have hi2 : 2 ≤ i.val := by
          have h0 : i.val ≠ 0 := fun e => hi0 (Fin.ext e)
          have h1 : i.val ≠ 1 := fun e => hi1 (Fin.ext e)
          omega
        exact hbot2 i j hi2

lemma case_p_eq_n_add_two {n p : ℕ} [Fact p.Prime] (hn3 : 3 ≤ n) (hp_eq : p = n + 2) :
    ∀ A : Matrix (Fin n) (Fin n) (ZMod p), A.det = 1 → A ∈ myGenerated n p := by
  have hp : p.Prime := Fact.out
  have hp5 : 5 ≤ p := by omega
  have hodd_p : Odd p := hp.odd_of_ne_two (by omega)
  have heven_n1 : Even (n + 1) := by
    rcases hodd_p with ⟨k, hk⟩
    refine ⟨k, by omega⟩
  have hpow_n1 : (-1 : ZMod p) ^ (n + 1) = 1 := heven_n1.neg_one_pow
  have hnp : n < p := by omega
  have hIco : Finset.Ico n p = {n, n + 1} := by
    ext k
    simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]
    omega
  have hn_cast : ((n : ℕ) : ZMod p) = -2 := by
    apply eq_neg_of_add_eq_zero_left
    have : n + 2 = p := hp_eq.symm
    have hcast : ((n : ℕ) : ZMod p) + 2 = ((n + 2 : ℕ) : ZMod p) := by push_cast; ring
    rw [hcast, this, ZMod.natCast_self]
  have hn1_cast : ((n + 1 : ℕ) : ZMod p) = -1 := by
    have : ((n + 1 : ℕ) : ZMod p) = ((n : ℕ) : ZMod p) + 1 := by push_cast; ring
    rw [this, hn_cast]
    ring
  have hw_ge2 : ∀ (i j : Fin n), 2 ≤ i.val →
      wMat n p i j = if j.val = n + 1 - i.val then (-1 : ZMod p) ^ i.val else 0 := by
    intro i j hi
    rw [wMat_apply hnp i j, hIco, Finset.sum_pair (by omega : n ≠ n + 1)]
    have hsub1 : p - 1 - n = 1 := by omega
    have hsub2 : p - 1 - (n + 1) = 0 := by omega
    rw [hsub1, hsub2, Nat.choose_eq_zero_of_lt (by omega : 1 < i.val),
      Nat.choose_eq_zero_of_lt (by omega : 0 < i.val)]
    simp only [Nat.cast_zero, zero_mul, add_zero, mul_zero, sub_zero]
    have hcond : (i.val + j.val + 1 = p) ↔ (j.val = n + 1 - i.val) := by
      have := i.isLt; have := j.isLt; omega
    by_cases hc : j.val = n + 1 - i.val
    · rw [if_pos (hcond.mpr hc), if_pos hc, mul_one]
    · rw [if_neg (mt hcond.mp hc), if_neg hc, mul_zero]
  have hw_lt2 : ∀ (i j : Fin n), i.val < 2 → j.val < 2 →
      wMat n p i j =
        -((-1 : ZMod p) ^ i.val) *
          ((((1 : ℕ).choose i.val : ℕ) : ZMod p) * ((n.choose j.val : ℕ) : ZMod p) +
           (((0 : ℕ).choose i.val : ℕ) : ZMod p) * (((n + 1).choose j.val : ℕ) : ZMod p)) := by
    intro i j hi hj
    rw [wMat_apply hnp i j, hIco, Finset.sum_pair (by omega : n ≠ n + 1)]
    have hne_p : ¬ (i.val + j.val + 1 = p) := by omega
    have hsub1 : p - 1 - n = 1 := by omega
    have hsub2 : p - 1 - (n + 1) = 0 := by omega
    rw [if_neg hne_p, hsub1, hsub2]
    ring
  let z0 : Fin n := ⟨0, by omega⟩
  let z1 : Fin n := ⟨1, by omega⟩
  have hw00 : wMat n p z0 z0 = -2 := by
    rw [hw_lt2 z0 z0 (by simp [z0]) (by simp [z0])]
    simp [z0]; ring
  have hw01 : wMat n p z0 z1 = 3 := by
    rw [hw_lt2 z0 z1 (by simp [z0]) (by simp [z1])]
    simp [z0, z1, hn_cast, hn1_cast]; ring
  have hw10 : wMat n p z1 z0 = 1 := by
    rw [hw_lt2 z1 z0 (by simp [z1]) (by simp [z0])]
    simp [z0, z1]
  have hw11 : wMat n p z1 z1 = -2 := by
    rw [hw_lt2 z1 z1 (by simp [z1]) (by simp [z1])]
    simp [z1, hn_cast]
  let S := wMat n p * wMat n p
  have hS_mem : S ∈ myGenerated n p := (myGenerated n p).mul_mem (wMat_mem n p) (wMat_mem n p)
  have hS_block : UpperTwoBlock hn3 S 7 (-12) (-4) 7 := by
    have hcol_lt2 : ∀ (k j : Fin n), 2 ≤ k.val → j.val < 2 → wMat n p k j = 0 := by
      intro k j hk hj
      rw [hw_ge2 k j hk, if_neg (by have := k.isLt; omega)]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · change (wMat n p * wMat n p) z0 z0 = 7
      rw [Matrix.mul_apply, sum_fin_split_two hn3]
      · rw [hw00, hw01, hw10]; ring
      · intro k hk; rw [hcol_lt2 k z0 hk (by simp [z0]), mul_zero]
    · change (wMat n p * wMat n p) z0 z1 = -12
      rw [Matrix.mul_apply, sum_fin_split_two hn3]
      · rw [hw00, hw01, hw11]; ring
      · intro k hk; rw [hcol_lt2 k z1 hk (by simp [z1]), mul_zero]
    · change (wMat n p * wMat n p) z1 z0 = -4
      rw [Matrix.mul_apply, sum_fin_split_two hn3]
      · rw [hw10, hw11, hw00]; ring
      · intro k hk; rw [hcol_lt2 k z0 hk (by simp [z0]), mul_zero]
    · change (wMat n p * wMat n p) z1 z1 = 7
      rw [Matrix.mul_apply, sum_fin_split_two hn3]
      · rw [hw10, hw11, hw01]; ring
      · intro k hk; rw [hcol_lt2 k z1 hk (by simp [z1]), mul_zero]
    · intro i j hi
      change (wMat n p * wMat n p) i j = _
      rw [Matrix.mul_apply]
      let k0 : Fin n := ⟨n + 1 - i.val, by have := i.isLt; omega⟩
      have hk0_ge2 : 2 ≤ k0.val := by simp [k0]; have := i.isLt; omega
      rw [Finset.sum_eq_single k0]
      · rw [hw_ge2 i k0 hi, if_pos rfl, hw_ge2 k0 j hk0_ge2]
        have hcond : (j.val = n + 1 - k0.val) ↔ (i = j) := by
          constructor
          · intro e; ext; simp [k0] at e; have := i.isLt; omega
          · rintro rfl; simp [k0]; have := i.isLt; omega
        by_cases hij_eq : i = j
        · rw [if_pos (hcond.mpr hij_eq), ← pow_add]
          have hsum_exp : i.val + k0.val = n + 1 := by simp [k0]; have := i.isLt; omega
          rw [hsum_exp, hpow_n1]
          subst hij_eq
          simp
        · rw [if_neg (mt hcond.mp hij_eq), mul_zero]
          simp [hij_eq]
      · intro k _ hkne
        have hne_val : k.val ≠ n + 1 - i.val := fun e => hkne (Fin.ext e)
        rw [hw_ge2 i k hi, if_neg hne_val, zero_mul]
      · simp
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    have h2c : ((2 : ℕ) : ZMod p) ≠ 0 := natCast_ne_zero_of_pos_lt hp (by omega) (by omega)
    simpa using h2c
  by_cases h7 : (7 : ZMod p) = 0
  · obtain ⟨H1, hH1_mem, hH1_blk⟩ := upperTwoBlock_conj_Q hn3 hS_mem hS_block (-2)
    obtain ⟨H2, hH2_mem, hH2_blk⟩ := upperTwoBlock_conj_Q hn3 hS_mem hS_block 3
    have hK_mem : S * H1 * H2 ∈ myGenerated n p :=
      (myGenerated n p).mul_mem ((myGenerated n p).mul_mem hS_mem hH1_mem) hH2_mem
    have hK_raw := upperTwoBlock_mul hn3 (upperTwoBlock_mul hn3 hS_block hH1_blk) hH2_blk
    have hK_blk : UpperTwoBlock hn3 (S * H1 * H2) (-1) 1 0 (-1) := by
      rcases hK_raw with ⟨e1, e2, e3, e4, e5⟩
      refine ⟨?_, ?_, ?_, ?_, e5⟩
      · linear_combination e1 - 132 * h7
      · linear_combination e2 + 633 * h7
      · linear_combination e3 + 76 * h7
      · linear_combination e4 - 364 * h7
    obtain ⟨u, hu0, hu1, hK2_eq⟩ := upperTwoBlock_sq_eq_row0Trans hn3 hK_blk
    have hu1_ne : u ⟨1, by omega⟩ ≠ 0 := by
      rw [hu1]
      simpa using neg_ne_zero.mpr h2_ne
    have humem : row0Trans (by omega) u ∈ myGenerated n p :=
      hK2_eq ▸ (myGenerated n p).mul_mem hK_mem hK_mem
    exact sl_of_all_transvections hn3
      (all_transvections_of_row0 hn3 (row0_all_transvections hn3 hnp hu0 hu1_ne humem))
  · let x : ZMod p := 7 * (2 : ZMod p)⁻¹
    obtain ⟨Hx, hHx_mem, hHx_blk⟩ := upperTwoBlock_conj_Q hn3 hS_mem hS_block x
    have hK_mem : S * Hx ∈ myGenerated n p := (myGenerated n p).mul_mem hS_mem hHx_mem
    have hK_raw := upperTwoBlock_mul hn3 hS_block hHx_blk
    have h2inv : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h2_ne
    have hK_blk : UpperTwoBlock hn3 (S * Hx) (-1) 7 0 (-1) := by
      rcases hK_raw with ⟨e1, e2, e3, e4, e5⟩
      dsimp only [x] at e1 e2 e3 e4
      refine ⟨?_, ?_, ?_, ?_, e5⟩
      · linear_combination e1 - 98 * h2inv
      · linear_combination e2 + (686 * (2 : ZMod p)⁻¹ + 175) * h2inv
      · linear_combination e3 + 56 * h2inv
      · linear_combination e4 - (392 * (2 : ZMod p)⁻¹ + 98) * h2inv
    obtain ⟨u, hu0, hu1, hK2_eq⟩ := upperTwoBlock_sq_eq_row0Trans hn3 hK_blk
    have hu1_ne : u ⟨1, by omega⟩ ≠ 0 := by
      rw [hu1]
      exact mul_ne_zero (neg_ne_zero.mpr h2_ne) h7
    have humem : row0Trans (by omega) u ∈ myGenerated n p :=
      hK2_eq ▸ (myGenerated n p).mul_mem hK_mem hK_mem
    exact sl_of_all_transvections hn3
      (all_transvections_of_row0 hn3 (row0_all_transvections hn3 hnp hu0 hu1_ne humem))

theorem prove_H1 :
    ∀ n p : ℕ, 3 ≤ n → n < p → p ≤ n + 2 → p.Prime → MyIrreducibleAction n p →
      ∀ A : Matrix (Fin n) (Fin n) (ZMod p), A.det = 1 → A ∈ myGenerated n p := by
  intro n p hn3 hnp hp_le hp _hirr A hAdet
  let _ : Fact p.Prime := ⟨hp⟩
  by_cases hp1 : p = n + 1
  · exact case_p_eq_n_add_one hn3 hp1 A hAdet
  · have hp2 : p = n + 2 := by omega
    exact case_p_eq_n_add_two hn3 hp2 A hAdet

end Mo515472Proof

theorem OMA.solution : OMA.R_mo_515472_R1.H1 := Mo515472Proof.prove_H1
