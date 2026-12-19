import OMAReductions.R_mo_492147_R1

-- Proof of mo-492147.R1.H1
-- Credit: @pankajarm (maha1)

namespace Mo492147R1H1Proof

open Finset Filter OMA.S_mo_492147
open scoped Topology

/-! ### Part 1: Three-Vandermonde Binomial Identity -/

private lemma vandermonde_range (m n k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), m.choose i * n.choose (k - i) = (m + n).choose k := by
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => m.choose i * n.choose j) k]

private lemma vandermonde_range_rev (m n k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), m.choose (k - j) * n.choose j = (m + n).choose k := by
  have h := vandermonde_range n m k
  rw [add_comm n m] at h
  rw [← h]
  refine Finset.sum_congr rfl fun j _ => mul_comm _ _

private lemma choose_three_vandermonde {n p q : ℕ} (hp : p ≤ n) (hq : q ≤ n) :
    ∑ k ∈ Finset.range (n + 1),
      (n + k).choose k * n.choose k * k.choose p * k.choose q * (p + q).choose k =
    n.choose p * (n + p).choose p * n.choose q * (n + q).choose q := by
  let S := (Finset.range (n + 1)).filter (fun k => p ≤ k ∧ q ≤ k ∧ k ≤ p + q)
  have hS :
      ∑ k ∈ Finset.range (n + 1),
        (n + k).choose k * n.choose k * k.choose p * k.choose q * (p + q).choose k =
      n.choose p * (p + q).choose q *
        ∑ k ∈ S, (n + k).choose n * (n - p).choose (k - p) * p.choose (k - q) := by
    rw [Finset.mul_sum]
    rw [← Finset.sum_filter_of_ne (p := fun k => p ≤ k ∧ q ≤ k ∧ k ≤ p + q)]
    · refine Finset.sum_congr rfl fun k hk => ?_
      simp only [S, Finset.mem_filter, Finset.mem_range] at hk
      rcases hk with ⟨_, hpk, hqk, _⟩
      have h1 : (n + k).choose k = (n + k).choose n := Nat.choose_symm_add.symm
      have h2 : n.choose k * k.choose p = n.choose p * (n - p).choose (k - p) :=
        Nat.choose_mul hpk
      have h3 : (p + q).choose k * k.choose q = (p + q).choose q * p.choose (k - q) := by
        have := Nat.choose_mul (n := p + q) (k := k) (s := q) hqk
        simpa [Nat.add_sub_cancel] using this
      calc
        (n + k).choose k * n.choose k * k.choose p * k.choose q * (p + q).choose k
            = (n + k).choose k * (n.choose k * k.choose p) * ((p + q).choose k * k.choose q) := by
              ring
        _ = (n + k).choose n * (n.choose p * (n - p).choose (k - p)) *
              ((p + q).choose q * p.choose (k - q)) := by
              rw [h1, h2, h3]
        _ = n.choose p * (p + q).choose q *
              ((n + k).choose n * (n - p).choose (k - p) * p.choose (k - q)) := by
              ring
    · intro k _ hne
      refine ⟨?_, ?_, ?_⟩
      · by_contra hlt
        exact hne (by simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hlt)])
      · by_contra hlt
        exact hne (by simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hlt)])
      · by_contra hlt
        exact hne (by simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hlt)])
  rw [hS]
  have hstep2 :
      ∑ k ∈ S, (n + k).choose n * (n - p).choose (k - p) * p.choose (k - q) =
      ∑ j ∈ Finset.range (n - p + 1),
        (n + p).choose (n - j) * (n - p).choose j * (n - j).choose (n - q) := by
    have hexpand :
        ∑ k ∈ S, (n + k).choose n * (n - p).choose (k - p) * p.choose (k - q) =
        ∑ k ∈ S, ∑ j ∈ Finset.range (n - p + 1),
          (n + p).choose (n - j) * (n - p).choose j *
            ((n - p - j).choose (n - k) * p.choose (k - q)) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [S, Finset.mem_filter, Finset.mem_range] at hk
      rcases hk with ⟨hkn, hpk, hqk, hkpq⟩
      have hnk : n + k = (n + p) + (k - p) := by omega
      have hv : (n + k).choose n =
          ∑ j ∈ Finset.range (n - p + 1), (n + p).choose (n - j) * (k - p).choose j := by
        rw [hnk, ← vandermonde_range_rev (n + p) (k - p) n]
        symm
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj => ?_
        simp only [Finset.mem_range] at hj
        have : k - p < j := by omega
        simp [Nat.choose_eq_zero_of_lt this]
      rw [hv, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [Finset.mem_range] at hj
      have hmul : (n - p).choose (k - p) * (k - p).choose j =
          (n - p).choose j * (n - p - j).choose (n - k) := by
        by_cases hjk : j ≤ k - p
        · rw [Nat.choose_mul hjk]
          congr 1
          have hsub : k - p - j ≤ n - p - j := by omega
          rw [← Nat.choose_symm hsub]
          congr 1
          omega
        · have hjk' : k - p < j := Nat.lt_of_not_ge hjk
          rw [Nat.choose_eq_zero_of_lt hjk', mul_zero]
          have hgt : n - p - j < n - k := by omega
          rw [Nat.choose_eq_zero_of_lt hgt, mul_zero]
      calc
        (n + p).choose (n - j) * (k - p).choose j * (n - p).choose (k - p) * p.choose (k - q)
            = (n + p).choose (n - j) * ((n - p).choose (k - p) * (k - p).choose j) * p.choose (k - q) := by
              ring
        _ = (n + p).choose (n - j) * ((n - p).choose j * (n - p - j).choose (n - k)) * p.choose (k - q) := by
              rw [hmul]
        _ = (n + p).choose (n - j) * (n - p).choose j * ((n - p - j).choose (n - k) * p.choose (k - q)) := by
              ring
    rw [hexpand, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_range] at hj
    rw [← Finset.mul_sum]
    congr 1
    let R := (Finset.range (n - q + 1)).filter (fun r => p ≤ n - r ∧ n - r ≤ p + q)
    have hR_eq :
        ∑ r ∈ Finset.range (n - q + 1), (n - p - j).choose r * p.choose (n - q - r) =
        ∑ r ∈ R, (n - p - j).choose r * p.choose (n - q - r) := by
      rw [← Finset.sum_filter_of_ne (p := fun r => p ≤ n - r ∧ n - r ≤ p + q)]
      intro r hr hne
      simp only [Finset.mem_range] at hr
      constructor
      · by_contra hlt
        have hgt : n - p - j < r := by omega
        exact hne (by simp [Nat.choose_eq_zero_of_lt hgt])
      · by_contra hlt
        have hgt : p < n - q - r := by omega
        exact hne (by simp [Nat.choose_eq_zero_of_lt hgt])
    have hbij :
        ∑ k ∈ S, (n - p - j).choose (n - k) * p.choose (k - q) =
        ∑ r ∈ R, (n - p - j).choose r * p.choose (n - q - r) := by
      refine Finset.sum_nbij' (fun k => n - k) (fun r => n - r) ?_ ?_ ?_ ?_ ?_
      · intro k hk
        simp only [S, R, Finset.mem_filter, Finset.mem_range] at hk ⊢
        omega
      · intro r hr
        simp only [S, R, Finset.mem_filter, Finset.mem_range] at hr ⊢
        omega
      · intro k hk
        simp only [S, Finset.mem_filter, Finset.mem_range] at hk
        omega
      · intro r hr
        simp only [R, Finset.mem_filter, Finset.mem_range] at hr
        omega
      · intro k hk
        simp only [S, Finset.mem_filter, Finset.mem_range] at hk
        have : n - q - (n - k) = k - q := by omega
        rw [this]
    rw [hbij, ← hR_eq, vandermonde_range]
    have : n - p - j + p = n - j := by omega
    rw [this]
  rw [hstep2]
  have hstep3 :
      ∑ j ∈ Finset.range (n - p + 1),
        (n + p).choose (n - j) * (n - p).choose j * (n - j).choose (n - q) =
      (n + p).choose (n - q) * (n + q).choose q := by
    let M := min (n - p) q
    have htrim1 :
        ∑ j ∈ Finset.range (n - p + 1),
          (n + p).choose (n - j) * (n - p).choose j * (n - j).choose (n - q) =
        ∑ j ∈ Finset.range (M + 1),
          (n + p).choose (n - j) * (n - p).choose j * (n - j).choose (n - q) := by
      symm
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun j hj1 hj2 => ?_
      simp only [Finset.mem_range] at hj1 hj2
      have hlt : n - j < n - q := by omega
      simp [Nat.choose_eq_zero_of_lt hlt]
    have htrim2 :
        ∑ j ∈ Finset.range (q + 1), (n - p).choose j * (p + q).choose (q - j) =
        ∑ j ∈ Finset.range (M + 1), (n - p).choose j * (p + q).choose (q - j) := by
      symm
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun j hj1 hj2 => ?_
      simp only [Finset.mem_range] at hj1 hj2
      have hlt : n - p < j := by omega
      simp [Nat.choose_eq_zero_of_lt hlt]
    have hmain :
        ∑ j ∈ Finset.range (M + 1),
          (n + p).choose (n - j) * (n - p).choose j * (n - j).choose (n - q) =
        (n + p).choose (n - q) *
          ∑ j ∈ Finset.range (M + 1), (n - p).choose j * (p + q).choose (q - j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [Finset.mem_range] at hj
      have hmul : (n + p).choose (n - j) * (n - j).choose (n - q) =
          (n + p).choose (n - q) * (p + q).choose (q - j) := by
        have hle : n - q ≤ n - j := by omega
        have := Nat.choose_mul (n := n + p) (k := n - j) (s := n - q) hle
        have hsub1 : n + p - (n - q) = p + q := by omega
        have hsub2 : n - j - (n - q) = q - j := by omega
        rw [hsub1, hsub2] at this
        exact this
      calc
        (n + p).choose (n - j) * (n - p).choose j * (n - j).choose (n - q)
            = ((n + p).choose (n - j) * (n - j).choose (n - q)) * (n - p).choose j := by ring
        _ = ((n + p).choose (n - q) * (p + q).choose (q - j)) * (n - p).choose j := by rw [hmul]
        _ = (n + p).choose (n - q) * ((n - p).choose j * (p + q).choose (q - j)) := by ring
    rw [htrim1, hmain, ← htrim2, vandermonde_range]
    have : n - p + (p + q) = n + q := by omega
    rw [this]
  rw [hstep3]
  have hfinal : (p + q).choose q * (n + p).choose (n - q) = (n + p).choose p * n.choose q := by
    have h1 : (n + p).choose (n - q) = (n + p).choose (p + q) := by
      have hle : n - q ≤ n + p := by omega
      rw [← Nat.choose_symm hle]
      congr 1; omega
    have h2 : (p + q).choose q = (p + q).choose p := Nat.choose_symm_add.symm
    rw [h1, h2, mul_comm]
    have h3 := Nat.choose_mul (n := n + p) (k := p + q) (s := p) (by omega)
    have hs1 : n + p - p = n := by omega
    have hs2 : p + q - p = q := by omega
    rw [hs1, hs2] at h3
    exact h3
  calc
    n.choose p * (p + q).choose q * ((n + p).choose (n - q) * (n + q).choose q)
        = n.choose p * ((p + q).choose q * (n + p).choose (n - q)) * (n + q).choose q := by ring
    _ = n.choose p * ((n + p).choose p * n.choose q) * (n + q).choose q := by rw [hfinal]
    _ = n.choose p * (n + p).choose p * n.choose q * (n + q).choose q := by ring

/-! ### Part 2: Homogenized Legendre Product Identity in any CommRing -/

private lemma legendre_single_homog {R : Type*} [CommRing R] (n : ℕ) (a u : R) :
    ∑ i ∈ Finset.range (n + 1), (n.choose i : R) ^ 2 * a ^ i * (u + a) ^ (n - i) =
    ∑ p ∈ Finset.range (n + 1), ((n.choose p * (n + p).choose p : ℕ) : R) * a ^ p * u ^ (n - p) := by
  have hexp :
      ∑ i ∈ Finset.range (n + 1), (n.choose i : R) ^ 2 * a ^ i * (u + a) ^ (n - i) =
      ∑ i ∈ Finset.range (n + 1), ∑ p ∈ Finset.range (n + 1),
        if i ≤ p then
          ((n.choose i ^ 2 * (n - i).choose (p - i) : ℕ) : R) * a ^ p * u ^ (n - p)
        else 0 := by
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [Finset.mem_range] at hi
    rw [add_comm u a, add_pow, Finset.mul_sum]
    rw [← Finset.sum_filter]
    refine Finset.sum_nbij' (fun r => i + r) (fun p => p - i) ?_ ?_ ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢
      omega
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
      omega
    · intro r _
      omega
    · intro p hp
      simp only [Finset.mem_filter] at hp
      omega
    · intro r hr
      simp only [Finset.mem_range] at hr
      have hsub1 : i + r - i = r := by omega
      have hsub2 : n - (i + r) = n - i - r := by omega
      rw [hsub1, hsub2]
      push_cast
      rw [pow_add]
      ring
  rw [hexp, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp => ?_
  simp only [Finset.mem_range] at hp
  rw [← Finset.sum_filter]
  have hfilt : (Finset.range (n + 1)).filter (fun i => i ≤ p) = Finset.range (p + 1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hfilt]
  simp only [← Finset.sum_mul]
  congr 2
  have hsum :
      ∑ i ∈ Finset.range (p + 1), n.choose i ^ 2 * (n - i).choose (p - i) =
      n.choose p * (n + p).choose p := by
    have hstep :
        ∑ i ∈ Finset.range (p + 1), n.choose i ^ 2 * (n - i).choose (p - i) =
        n.choose p * ∑ i ∈ Finset.range (p + 1), n.choose i * p.choose (p - i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      simp only [Finset.mem_range] at hi
      have h1 : n.choose p * p.choose i = n.choose i * (n - i).choose (p - i) :=
        Nat.choose_mul (by omega)
      have h2 : p.choose (p - i) = p.choose i := Nat.choose_symm (by omega)
      rw [h2]
      calc
        n.choose i ^ 2 * (n - i).choose (p - i)
            = n.choose i * (n.choose i * (n - i).choose (p - i)) := by ring
        _ = n.choose i * (n.choose p * p.choose i) := by rw [← h1]
        _ = n.choose p * (n.choose i * p.choose i) := by ring
    rw [hstep, vandermonde_range]
  have hcast :
      (∑ i ∈ Finset.range (p + 1), ((n.choose i ^ 2 * (n - i).choose (p - i) : ℕ) : R)) =
      ((n.choose p * (n + p).choose p : ℕ) : R) := by
    rw [← Nat.cast_sum]
    exact congrArg (Nat.cast : ℕ → R) hsum
  exact hcast

private lemma legendre_rhs_inner {R : Type*} [CommRing R] (k : ℕ) (a u b v : R) :
    ∑ r ∈ Finset.range (k + 1),
      (k.choose r : R) ^ 2 * a ^ r * (u + a) ^ (k - r) * b ^ (k - r) * (v + b) ^ r =
    ∑ p ∈ Finset.range (k + 1), ∑ q ∈ Finset.range (k + 1),
      ((k.choose p * k.choose q * (p + q).choose k : ℕ) : R) *
        a ^ p * u ^ (k - p) * b ^ q * v ^ (k - q) := by
  have hexp :
      ∑ r ∈ Finset.range (k + 1),
        (k.choose r : R) ^ 2 * a ^ r * (u + a) ^ (k - r) * b ^ (k - r) * (v + b) ^ r =
      ∑ r ∈ Finset.range (k + 1), ∑ p ∈ Finset.range (k + 1), ∑ q ∈ Finset.range (k + 1),
        if r ≤ p ∧ k - r ≤ q then
          ((k.choose r ^ 2 * (k - r).choose (p - r) * r.choose (q - (k - r)) : ℕ) : R) *
            a ^ p * u ^ (k - p) * b ^ q * v ^ (k - q)
        else 0 := by
    refine Finset.sum_congr rfl fun r hr => ?_
    simp only [Finset.mem_range] at hr
    have h1 : (u + a) ^ (k - r) =
        ∑ p ∈ Finset.range (k + 1),
          if r ≤ p then ((k - r).choose (p - r) : R) * a ^ (p - r) * u ^ (k - p) else 0 := by
      rw [add_comm u a, add_pow, ← Finset.sum_filter]
      refine Finset.sum_nbij' (fun d => r + d) (fun p => p - r) ?_ ?_ ?_ ?_ ?_
      · intro d hd; simp only [Finset.mem_filter, Finset.mem_range] at hd ⊢; omega
      · intro p hp; simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢; omega
      · intro d _; omega
      · intro p hp; simp only [Finset.mem_filter] at hp; omega
      · intro d hd
        simp only [Finset.mem_range] at hd
        have hs1 : r + d - r = d := by omega
        have hs2 : k - (r + d) = k - r - d := by omega
        rw [hs1, hs2]; ring
    have h2 : (v + b) ^ r =
        ∑ q ∈ Finset.range (k + 1),
          if k - r ≤ q then (r.choose (q - (k - r)) : R) * b ^ (q - (k - r)) * v ^ (k - q) else 0 := by
      rw [add_comm v b, add_pow, ← Finset.sum_filter]
      refine Finset.sum_nbij' (fun d => k - r + d) (fun q => q - (k - r)) ?_ ?_ ?_ ?_ ?_
      · intro d hd; simp only [Finset.mem_filter, Finset.mem_range] at hd ⊢; omega
      · intro q hq; simp only [Finset.mem_filter, Finset.mem_range] at hq ⊢; omega
      · intro d _; omega
      · intro q hq; simp only [Finset.mem_filter] at hq; omega
      · intro d hd
        simp only [Finset.mem_range] at hd
        have hs1 : k - r + d - (k - r) = d := by omega
        have hs2 : k - (k - r + d) = r - d := by omega
        rw [hs1, hs2]; ring
    have hrearr :
        (k.choose r : R) ^ 2 * a ^ r * (u + a) ^ (k - r) * b ^ (k - r) * (v + b) ^ r =
        ((k.choose r : R) ^ 2 * a ^ r * b ^ (k - r)) * ((u + a) ^ (k - r) * (v + b) ^ r) := by ring
    rw [hrearr, h1, h2, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    simp only [Finset.mem_range] at hp hq
    by_cases hrp : r ≤ p
    · by_cases hkrq : k - r ≤ q
      · rw [if_pos hrp, if_pos hkrq, if_pos (And.intro hrp hkrq)]
        have hp_eq : r + (p - r) = p := by omega
        have hq_eq : (k - r) + (q - (k - r)) = q := by omega
        push_cast
        calc
          (k.choose r : R) ^ 2 * a ^ r * b ^ (k - r) *
              (((k - r).choose (p - r) : R) * a ^ (p - r) * u ^ (k - p) *
                ((r.choose (q - (k - r)) : R) * b ^ (q - (k - r)) * v ^ (k - q)))
              = (k.choose r : R) ^ 2 * ((k - r).choose (p - r) : R) * (r.choose (q - (k - r)) : R) *
                  (a ^ r * a ^ (p - r)) * u ^ (k - p) * (b ^ (k - r) * b ^ (q - (k - r))) * v ^ (k - q) := by
                ring
          _ = (k.choose r : R) ^ 2 * ((k - r).choose (p - r) : R) * (r.choose (q - (k - r)) : R) *
                  a ^ p * u ^ (k - p) * b ^ q * v ^ (k - q) := by
                rw [← pow_add, ← pow_add, hp_eq, hq_eq]
      · rw [if_pos hrp, if_neg hkrq, if_neg (fun h => hkrq h.2)]
        ring
    · simp [hrp]
  rw [hexp, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q hq => ?_
  simp only [Finset.mem_range] at hp hq
  have hterm :
      ∑ r ∈ Finset.range (k + 1),
        (if r ≤ p ∧ k - r ≤ q then
          ((k.choose r ^ 2 * (k - r).choose (p - r) * r.choose (q - (k - r)) : ℕ) : R) *
            a ^ p * u ^ (k - p) * b ^ q * v ^ (k - q)
        else 0) =
      ((∑ r ∈ Finset.range (k + 1), k.choose p * k.choose q * (p.choose r * q.choose (k - r)) : ℕ) : R) *
        a ^ p * u ^ (k - p) * b ^ q * v ^ (k - q) := by
    rw [Nat.cast_sum]
    simp only [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r hr => ?_
    simp only [Finset.mem_range] at hr
    by_cases hcond : r ≤ p ∧ k - r ≤ q
    · rw [if_pos hcond]
      rcases hcond with ⟨hrp, hkrq⟩
      have h1 : k.choose r * (k - r).choose (p - r) = k.choose p * p.choose r :=
        (Nat.choose_mul hrp).symm
      have h2 : k.choose r * r.choose (q - (k - r)) = k.choose q * q.choose (k - r) := by
        have h := (Nat.choose_mul (n := k) (k := q) (s := k - r) hkrq).symm
        rwa [Nat.choose_symm (by omega : r ≤ k), Nat.sub_sub_self (by omega : r ≤ k)] at h
      have hnat : k.choose r ^ 2 * (k - r).choose (p - r) * r.choose (q - (k - r)) =
          k.choose p * k.choose q * (p.choose r * q.choose (k - r)) := by
        calc
          k.choose r ^ 2 * (k - r).choose (p - r) * r.choose (q - (k - r))
              = (k.choose r * (k - r).choose (p - r)) * (k.choose r * r.choose (q - (k - r))) := by ring
          _ = (k.choose p * p.choose r) * (k.choose q * q.choose (k - r)) := by rw [h1, h2]
          _ = k.choose p * k.choose q * (p.choose r * q.choose (k - r)) := by ring
      rw [hnat]
    · rw [if_neg hcond]
      have hzero : p.choose r * q.choose (k - r) = 0 := by
        by_cases hrp : r ≤ p
        · have hlt : q < k - r := by omega
          simp [Nat.choose_eq_zero_of_lt hlt]
        · have hlt : p < r := by omega
          simp [Nat.choose_eq_zero_of_lt hlt]
      have h0 : k.choose p * k.choose q * (p.choose r * q.choose (k - r)) = 0 := by
        rw [hzero, mul_zero]
      rw [h0, Nat.cast_zero]
      ring
  rw [hterm]
  congr 4
  have hsum :
      ∑ r ∈ Finset.range (k + 1), k.choose p * k.choose q * (p.choose r * q.choose (k - r)) =
      k.choose p * k.choose q * (p + q).choose k := by
    rw [← Finset.mul_sum, vandermonde_range]
  exact congrArg (Nat.cast : ℕ → R) hsum

private lemma legendre_homog {R : Type*} [CommRing R] (n : ℕ) (a u b v : R) :
    (∑ i ∈ Finset.range (n + 1), (n.choose i : R) ^ 2 * a ^ i * (u + a) ^ (n - i)) *
    (∑ j ∈ Finset.range (n + 1), (n.choose j : R) ^ 2 * b ^ j * (v + b) ^ (n - j)) =
    ∑ k ∈ Finset.range (n + 1), ((n + k).choose k * n.choose k : R) * (u * v) ^ (n - k) *
      ∑ r ∈ Finset.range (k + 1),
        (k.choose r : R) ^ 2 * a ^ r * (u + a) ^ (k - r) * b ^ (k - r) * (v + b) ^ r := by
  rw [legendre_single_homog n a u, legendre_single_homog n b v]
  have hrhs :
      ∑ k ∈ Finset.range (n + 1), ((n + k).choose k * n.choose k : R) * (u * v) ^ (n - k) *
        ∑ r ∈ Finset.range (k + 1),
          (k.choose r : R) ^ 2 * a ^ r * (u + a) ^ (k - r) * b ^ (k - r) * (v + b) ^ r =
      ∑ k ∈ Finset.range (n + 1), ∑ p ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (n + 1),
        (((n + k).choose k * n.choose k * k.choose p * k.choose q * (p + q).choose k : ℕ) : R) *
          (a ^ p * u ^ (n - p) * b ^ q * v ^ (n - q)) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_range] at hk
    rw [legendre_rhs_inner k a u b v, Finset.mul_sum]
    refine Finset.sum_subset_zero_on_sdiff (Finset.range_mono (by omega)) ?_ ?_
    · intro p hp
      simp only [Finset.mem_sdiff, Finset.mem_range] at hp
      have hlt : k < p := by omega
      refine Finset.sum_eq_zero fun q _ => ?_
      simp [Nat.choose_eq_zero_of_lt hlt]
    · intro p hp
      simp only [Finset.mem_range] at hp
      rw [Finset.mul_sum]
      refine Finset.sum_subset_zero_on_sdiff (Finset.range_mono (by omega)) ?_ ?_
      · intro q hq
        simp only [Finset.mem_sdiff, Finset.mem_range] at hq
        have hlt : k < q := by omega
        simp [Nat.choose_eq_zero_of_lt hlt]
      · intro q hq
        simp only [Finset.mem_range] at hq
        have hpu : (n - k) + (k - p) = n - p := by omega
        have hqv : (n - k) + (k - q) = n - q := by omega
        rw [mul_pow]
        push_cast
        calc
          ((n + k).choose k : R) * (n.choose k : R) * (u ^ (n - k) * v ^ (n - k)) *
              ((k.choose p : R) * (k.choose q : R) * ((p + q).choose k : R) *
                a ^ p * u ^ (k - p) * b ^ q * v ^ (k - q))
              = ((n + k).choose k : R) * (n.choose k : R) * (k.choose p : R) * (k.choose q : R) *
                  ((p + q).choose k : R) *
                  (a ^ p * (u ^ (n - k) * u ^ (k - p)) * b ^ q * (v ^ (n - k) * v ^ (k - q))) := by
                ring
          _ = ((n + k).choose k : R) * (n.choose k : R) * (k.choose p : R) * (k.choose q : R) *
                  ((p + q).choose k : R) *
                  (a ^ p * u ^ (n - p) * b ^ q * v ^ (n - q)) := by
                rw [← pow_add, ← pow_add, hpu, hqv]
  rw [hrhs, Finset.sum_comm]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  simp only [Finset.mem_range] at hp hq
  rw [← Finset.sum_mul]
  have hcast :
      (∑ k ∈ Finset.range (n + 1),
        (((n + k).choose k * n.choose k * k.choose p * k.choose q * (p + q).choose k : ℕ) : R)) =
      ((n.choose p * (n + p).choose p * n.choose q * (n + q).choose q : ℕ) : R) := by
    rw [← Nat.cast_sum]
    exact congrArg (Nat.cast : ℕ → R)
      (choose_three_vandermonde (n := n) (p := p) (q := q) (by omega) (by omega))
  rw [hcast]
  push_cast
  ring

/-! ### Part 3: Polynomial Extraction of a_n(x) -/

private def dCoeff (k s : ℕ) : ℕ :=
  ∑ r ∈ Finset.range (k + 1), (k.choose r) ^ 2 * (2 * s + k).choose (s + r)

private noncomputable def cCoeff (k s : ℕ) : ℝ :=
  (-1 : ℝ) ^ s * (((2 * k).choose k * (2 * k + s).choose s * dCoeff k s : ℕ) : ℝ)

private lemma coeff_one_add_X_pow_mul_X_pow (m d n : ℕ) (hd : d ≤ n) :
    ((1 + Polynomial.X : Polynomial ℝ) ^ m * Polynomial.X ^ d).coeff n =
      (m.choose (n - d) : ℝ) := by
  have hn : n = (n - d) + d := by omega
  conv_lhs => rw [hn]
  rw [Polynomial.coeff_mul_X_pow, add_comm (1 : Polynomial ℝ) Polynomial.X, add_pow]
  rw [Polynomial.finsetSum_coeff]
  have hsum :
      ∑ i ∈ Finset.range (m + 1),
        (Polynomial.X ^ i * (1 : Polynomial ℝ) ^ (m - i) * (m.choose i : Polynomial ℝ)).coeff (n - d) =
      ∑ i ∈ Finset.range (m + 1), if i = n - d then (m.choose i : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [one_pow, mul_one]
    rw [mul_comm, ← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul_X_pow]
    by_cases h : i = n - d <;> simp [h, eq_comm]
  rw [hsum]
  by_cases hle : n - d ≤ m
  · rw [Finset.sum_ite_eq' (Finset.range (m + 1)) (n - d)]
    simp [Finset.mem_range, Nat.lt_succ_iff.mpr hle]
  · rw [Finset.sum_eq_zero]
    · exact (Nat.cast_eq_zero.mpr (Nat.choose_eq_zero_of_lt (by omega))).symm
    · intro i hi
      simp only [Finset.mem_range] at hi
      rw [if_neg (by omega)]

private lemma choose_nk_mul (n k s : ℕ) (hks : k + s ≤ n) :
    (n + k).choose k * n.choose k * (n - k).choose s =
    (2 * k).choose k * (2 * k + s).choose s * (n + k).choose (2 * k + s) := by
  have h1 : (n + k).choose (2 * k) * (2 * k).choose k = (n + k).choose k * n.choose k := by
    have := Nat.choose_mul (n := n + k) (k := 2 * k) (s := k) (by omega)
    have hs1 : n + k - k = n := by omega
    have hs2 : 2 * k - k = k := by omega
    rw [hs1, hs2] at this
    exact this
  have h2 : (n + k).choose (2 * k + s) * (2 * k + s).choose (2 * k) =
      (n + k).choose (2 * k) * (n - k).choose s := by
    have := Nat.choose_mul (n := n + k) (k := 2 * k + s) (s := 2 * k) (by omega)
    have hs1 : n + k - 2 * k = n - k := by omega
    have hs2 : 2 * k + s - 2 * k = s := by omega
    rw [hs1, hs2] at this
    exact this
  have h3 : (2 * k + s).choose (2 * k) = (2 * k + s).choose s := by
    rw [← Nat.choose_symm (by omega : 2 * k ≤ 2 * k + s)]
    congr 1; omega
  rw [← h1]
  calc
    (n + k).choose (2 * k) * (2 * k).choose k * (n - k).choose s
        = (2 * k).choose k * ((n + k).choose (2 * k) * (n - k).choose s) := by ring
    _ = (2 * k).choose k * ((n + k).choose (2 * k + s) * (2 * k + s).choose (2 * k)) := by rw [← h2]
    _ = (2 * k).choose k * (2 * k + s).choose s * (n + k).choose (2 * k + s) := by rw [h3]; ring

private lemma a_eq_sum_ks (n : ℕ) (x : ℝ) :
    a n x =
    ∑ k ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (n - k + 1),
      cCoeff k s * ((n + k).choose (2 * k + s) : ℝ) * x ^ (k + s) * (1 - x) ^ s := by
  let P1 : Polynomial ℝ := Polynomial.C x * (1 + Polynomial.X)
  let U1 : Polynomial ℝ := 1 - P1
  let V1 : Polynomial ℝ := Polynomial.X - P1
  have hUA : U1 + P1 = 1 := by simp [U1]
  have hVB : V1 + P1 = Polynomial.X := by simp [V1]
  have hUV : U1 * V1 = Polynomial.X + Polynomial.C (-(x * (1 - x))) * (1 + Polynomial.X) ^ 2 := by
    simp only [U1, V1, P1, map_neg, map_mul, map_sub, map_one]
    ring
  have hid := congrArg (fun p : Polynomial ℝ => p.coeff n) (legendre_homog n P1 U1 P1 V1)
  rw [hUA, hVB] at hid
  have hlhs :
      ((∑ i ∈ Finset.range (n + 1), ((n.choose i : Polynomial ℝ)) ^ 2 * P1 ^ i * 1 ^ (n - i)) *
       (∑ j ∈ Finset.range (n + 1), ((n.choose j : Polynomial ℝ)) ^ 2 * P1 ^ j * Polynomial.X ^ (n - j))).coeff n =
      a n x := by
    rw [Finset.sum_mul, Polynomial.finsetSum_coeff]
    unfold a
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mul_sum, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_range] at hi hj
    simp only [one_pow, mul_one, P1, mul_pow]
    have hpoly :
        (n.choose i : Polynomial ℝ) ^ 2 * (Polynomial.C x ^ i * (1 + Polynomial.X) ^ i) *
          ((n.choose j : Polynomial ℝ) ^ 2 * (Polynomial.C x ^ j * (1 + Polynomial.X) ^ j) *
            Polynomial.X ^ (n - j)) =
        Polynomial.C (((n.choose i) ^ 2 * (n.choose j) ^ 2 : ℕ) * x ^ (i + j)) *
          ((1 + Polynomial.X) ^ (i + j) * Polynomial.X ^ (n - j)) := by
      simp only [map_mul, map_pow, map_natCast]
      push_cast
      rw [pow_add, pow_add]
      ring
    rw [hpoly, Polynomial.coeff_C_mul, coeff_one_add_X_pow_mul_X_pow (i + j) (n - j) n (by omega)]
    have hsub : n - (n - j) = j := by omega
    have hsym : (i + j).choose j = (i + j).choose i := Nat.choose_symm_add.symm
    rw [hsub, hsym]
    push_cast
    ring
  have hrhs :
      (∑ k ∈ Finset.range (n + 1),
        (((n + k).choose k : Polynomial ℝ) * (n.choose k : Polynomial ℝ)) * (U1 * V1) ^ (n - k) *
        ∑ r ∈ Finset.range (k + 1),
          ((k.choose r : Polynomial ℝ)) ^ 2 * P1 ^ r * 1 ^ (k - r) * P1 ^ (k - r) * Polynomial.X ^ r).coeff n =
      ∑ k ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (n - k + 1),
        cCoeff k s * ((n + k).choose (2 * k + s) : ℝ) * x ^ (k + s) * (1 - x) ^ s := by
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_range] at hk
    have hpow : (U1 * V1) ^ (n - k) =
        ∑ s ∈ Finset.range (n - k + 1),
          (Polynomial.C (-(x * (1 - x))) * (1 + Polynomial.X) ^ 2) ^ s *
            Polynomial.X ^ (n - k - s) * ((n - k).choose s : Polynomial ℝ) := by
      rw [hUV, add_comm Polynomial.X _, add_pow]
    have hdist :
        (((n + k).choose k : Polynomial ℝ) * (n.choose k : Polynomial ℝ)) * (U1 * V1) ^ (n - k) *
          ∑ r ∈ Finset.range (k + 1),
            ((k.choose r : Polynomial ℝ)) ^ 2 * P1 ^ r * 1 ^ (k - r) * P1 ^ (k - r) * Polynomial.X ^ r =
        ∑ s ∈ Finset.range (n - k + 1),
          (((n + k).choose k : Polynomial ℝ) * (n.choose k : Polynomial ℝ)) *
            ((Polynomial.C (-(x * (1 - x))) * (1 + Polynomial.X) ^ 2) ^ s *
              Polynomial.X ^ (n - k - s) * ((n - k).choose s : Polynomial ℝ)) *
          ∑ r ∈ Finset.range (k + 1),
            ((k.choose r : Polynomial ℝ)) ^ 2 * P1 ^ r * 1 ^ (k - r) * P1 ^ (k - r) * Polynomial.X ^ r := by
      rw [hpow]
      conv_lhs => arg 1; rw [Finset.mul_sum]
      rw [Finset.sum_mul]
    rw [hdist, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun s hs => ?_
    simp only [Finset.mem_range] at hs
    rw [Finset.mul_sum, Polynomial.finsetSum_coeff]
    have hinner :
        ∑ r ∈ Finset.range (k + 1),
          ((((n + k).choose k : Polynomial ℝ) * (n.choose k : Polynomial ℝ)) *
            ((Polynomial.C (-(x * (1 - x))) * (1 + Polynomial.X) ^ 2) ^ s *
              Polynomial.X ^ (n - k - s) * ((n - k).choose s : Polynomial ℝ)) *
            (((k.choose r : Polynomial ℝ)) ^ 2 * P1 ^ r * 1 ^ (k - r) * P1 ^ (k - r) * Polynomial.X ^ r)).coeff n =
        ∑ r ∈ Finset.range (k + 1),
          (-1 : ℝ) ^ s * (((n + k).choose k * n.choose k * (n - k).choose s : ℕ) : ℝ) *
            ((k.choose r ^ 2 * (2 * s + k).choose (s + r) : ℕ) : ℝ) * x ^ (k + s) * (1 - x) ^ s := by
      refine Finset.sum_congr rfl fun r hr => ?_
      simp only [Finset.mem_range] at hr
      have hpoly :
          (((n + k).choose k : Polynomial ℝ) * (n.choose k : Polynomial ℝ)) *
            ((Polynomial.C (-(x * (1 - x))) * (1 + Polynomial.X) ^ 2) ^ s *
              Polynomial.X ^ (n - k - s) * ((n - k).choose s : Polynomial ℝ)) *
            (((k.choose r : Polynomial ℝ)) ^ 2 * P1 ^ r * 1 ^ (k - r) * P1 ^ (k - r) * Polynomial.X ^ r) =
          Polynomial.C ((-1 : ℝ) ^ s * (((n + k).choose k * n.choose k * (n - k).choose s * k.choose r ^ 2 : ℕ) : ℝ) *
              x ^ (k + s) * (1 - x) ^ s) *
            ((1 + Polynomial.X) ^ (2 * s + k) * Polynomial.X ^ (n - k - s + r)) := by
        have hkr : r + (k - r) = k := by omega
        simp only [one_pow, mul_one, P1, mul_pow, map_mul, map_pow, map_neg, map_natCast, map_one]
        push_cast
        rw [show (1 + Polynomial.X) ^ (2 * s + k) = ((1 + Polynomial.X) ^ 2) ^ s * ((1 + Polynomial.X) ^ r * (1 + Polynomial.X) ^ (k - r)) by
          rw [← pow_mul, ← pow_add, ← pow_add, hkr]]
        rw [show Polynomial.X ^ (n - k - s + r) = Polynomial.X ^ (n - k - s) * Polynomial.X ^ r by
          rw [pow_add]]
        rw [show Polynomial.C x ^ (k + s) = Polynomial.C x ^ s * (Polynomial.C x ^ r * Polynomial.C x ^ (k - r)) by
          rw [← pow_add, ← pow_add, hkr, add_comm]]
        rw [show (-(Polynomial.C x * Polynomial.C (1 - x))) ^ s =
            (-1 : Polynomial ℝ) ^ s * (Polynomial.C x ^ s * Polynomial.C (1 - x) ^ s) by
          rw [neg_eq_neg_one_mul, mul_pow, mul_pow]]
        ring
      rw [hpoly, Polynomial.coeff_C_mul,
        coeff_one_add_X_pow_mul_X_pow (2 * s + k) (n - k - s + r) n (by omega)]
      have hsym : (2 * s + k).choose (n - (n - k - s + r)) = (2 * s + k).choose (s + r) := by
        have hsub : n - (n - k - s + r) = k + s - r := by omega
        rw [hsub, ← Nat.choose_symm (by omega : k + s - r ≤ 2 * s + k)]
        congr 1; omega
      rw [hsym]
      push_cast
      ring
    rw [hinner]
    unfold cCoeff dCoeff
    have hcm := choose_nk_mul n k s (by omega)
    have hcmR : (((n + k).choose k * n.choose k * (n - k).choose s : ℕ) : ℝ) =
        (((2 * k).choose k * (2 * k + s).choose s * (n + k).choose (2 * k + s) : ℕ) : ℝ) := by
      exact_mod_cast hcm
    simp only [hcmR]
    simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    ring
  rw [← hlhs, hid, hrhs]

/-! ### Part 4: Negative Binomial Series -/

private lemma hockey_stick (m r : ℕ) :
    ∑ i ∈ Finset.range (r + 1), (i + m).choose m = (r + m + 1).choose (m + 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : r + 1 + m = r + m + 1 := by omega
    rw [h1, add_comm]
    exact (Nat.choose_succ_succ (r + m + 1) m).symm

private lemma hasSum_choose_mul_pow {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (m : ℕ) :
    HasSum (fun r : ℕ => ((r + m).choose m : ℝ) * t ^ r) (1 / (1 - t) ^ (m + 1)) := by
  induction m with
  | zero =>
    simpa [one_div] using hasSum_geometric_of_lt_one ht0 ht1
  | succ m ih =>
    have hgeo : HasSum (fun j : ℕ => t ^ j) (1 / (1 - t)) := by
      simpa [one_div] using hasSum_geometric_of_lt_one ht0 ht1
    have hnorm1 : Summable (fun i : ℕ => ‖((i + m).choose m : ℝ) * t ^ i‖) := by
      have : (fun i : ℕ => ‖((i + m).choose m : ℝ) * t ^ i‖) =
          (fun i : ℕ => ((i + m).choose m : ℝ) * t ^ i) := by
        ext i; exact Real.norm_of_nonneg (by positivity)
      rw [this]
      exact ih.summable
    have hnorm2 : Summable (fun j : ℕ => ‖t ^ j‖) := by
      have : (fun j : ℕ => ‖t ^ j‖) = (fun j : ℕ => t ^ j) := by
        ext j; exact Real.norm_of_nonneg (by positivity)
      rw [this]
      exact hgeo.summable
    have hprod_sum :
        Summable (fun p : ℕ × ℕ => ((p.1 + m).choose m : ℝ) * t ^ p.1 * t ^ p.2) :=
      Summable.mul_of_nonneg ih.summable hgeo.summable
        (fun _ => by positivity) (fun _ => by positivity)
    have hprod_hasSum :
        HasSum (fun p : ℕ × ℕ => ((p.1 + m).choose m : ℝ) * t ^ p.1 * t ^ p.2)
          ((1 / (1 - t) ^ (m + 1)) * (1 / (1 - t))) := by
      have heq : (1 / (1 - t) ^ (m + 1)) * (1 / (1 - t)) =
          ∑' p : ℕ × ℕ, ((p.1 + m).choose m : ℝ) * t ^ p.1 * t ^ p.2 := by
        rw [← ih.tsum_eq, ← hgeo.tsum_eq, tsum_mul_tsum_of_summable_norm hnorm1 hnorm2]
      rw [heq]
      exact hprod_sum.hasSum
    let e : (Σ r : ℕ, Fin (r + 1)) ≃ ℕ × ℕ :=
      { toFun := fun s => (s.2.val, s.1 - s.2.val)
        invFun := fun p => ⟨p.1 + p.2, ⟨p.1, by omega⟩⟩
        left_inv := fun ⟨r, i⟩ => by
          have hi : i.val ≤ r := Nat.lt_succ_iff.mp i.isLt
          have hr : i.val + (r - i.val) = r := by omega
          exact Sigma.ext hr ((Fin.heq_ext_iff (by dsimp; omega)).mpr rfl)
        right_inv := fun ⟨a, b⟩ => by simp }
    have hsigma_hasSum :
        HasSum (fun s : Σ r : ℕ, Fin (r + 1) =>
          ((s.2.val + m).choose m : ℝ) * t ^ s.2.val * t ^ (s.1 - s.2.val))
          ((1 / (1 - t) ^ (m + 1)) * (1 / (1 - t))) :=
      (e.hasSum_iff).mpr hprod_hasSum
    have hfiber : ∀ r : ℕ,
        HasSum (fun i : Fin (r + 1) => ((i.val + m).choose m : ℝ) * t ^ i.val * t ^ (r - i.val))
          (((r + (m + 1)).choose (m + 1) : ℝ) * t ^ r) := by
      intro r
      convert hasSum_fintype (fun i : Fin (r + 1) =>
        ((i.val + m).choose m : ℝ) * t ^ i.val * t ^ (r - i.val)) using 1
      have hfin :
          ∑ i : Fin (r + 1), ((i.val + m).choose m : ℝ) * t ^ i.val * t ^ (r - i.val) =
          (∑ i ∈ Finset.range (r + 1), ((i + m).choose m : ℝ)) * t ^ r := by
        rw [Finset.sum_mul, Finset.sum_range]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hi : i.val ≤ r := Nat.lt_succ_iff.mp i.isLt
        rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hi]
      rw [hfin]
      have hhs : (∑ i ∈ Finset.range (r + 1), ((i + m).choose m : ℝ)) =
          ((r + (m + 1)).choose (m + 1) : ℝ) := by
        have h := hockey_stick m r
        have h1 : r + m + 1 = r + (m + 1) := by omega
        rw [h1] at h
        exact_mod_cast h
      rw [hhs]
    have hres := hsigma_hasSum.sigma hfiber
    have hval : (1 / (1 - t) ^ (m + 1)) * (1 / (1 - t)) = 1 / (1 - t) ^ (m + 1 + 1) := by
      have h1t : 1 - t ≠ 0 := by linarith
      rw [pow_succ]
      field_simp [h1t]
      ring
    rwa [hval] at hres

/-! ### Part 5: Bounds and Double-Series Identity -/

private lemma abs_cCoeff_le (k s : ℕ) :
    |cCoeff k s| ≤ ((2 * k + s).choose s : ℝ) * (32 : ℝ) ^ k * (4 : ℝ) ^ s := by
  unfold cCoeff dCoeff
  have h1 : |(-1 : ℝ) ^ s| = 1 := by simp
  rw [abs_mul, h1, one_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  have h2k : ((2 * k).choose k : ℝ) ≤ (4 : ℝ) ^ k := by
    have hle : (2 * k).choose k ≤ 2 ^ (2 * k) := Nat.choose_le_two_pow (2 * k) k
    have h4 : (2 ^ (2 * k) : ℕ) = 4 ^ k := by rw [pow_mul]; norm_num
    rw [h4] at hle
    exact_mod_cast hle
  have hd : (∑ r ∈ Finset.range (k + 1), (k.choose r) ^ 2 * (2 * s + k).choose (s + r) : ℕ) ≤
      8 ^ k * 4 ^ s := by
    calc
      ∑ r ∈ Finset.range (k + 1), (k.choose r) ^ 2 * (2 * s + k).choose (s + r)
          ≤ ∑ r ∈ Finset.range (k + 1), (k.choose r) ^ 2 * 2 ^ (2 * s + k) := by
            refine Finset.sum_le_sum fun r _ => Nat.mul_le_mul_left _ (Nat.choose_le_two_pow _ _)
      _ = (∑ r ∈ Finset.range (k + 1), (k.choose r) ^ 2) * 2 ^ (2 * s + k) := by
            rw [← Finset.sum_mul]
      _ ≤ 4 ^ k * (4 ^ s * 2 ^ k) := by
            have hsq : ∑ r ∈ Finset.range (k + 1), (k.choose r) ^ 2 = (2 * k).choose k := by
              have hv := vandermonde_range k k k
              have h2 : k + k = 2 * k := by omega
              rw [h2] at hv
              rw [← hv]
              refine Finset.sum_congr rfl fun r hr => ?_
              simp only [Finset.mem_range] at hr
              rw [Nat.choose_symm (by omega : r ≤ k), sq]
            have h4k : (2 * k).choose k ≤ 4 ^ k := by
              have := Nat.choose_le_two_pow (2 * k) k
              rwa [pow_mul] at this
            have h2sk : 2 ^ (2 * s + k) = 4 ^ s * 2 ^ k := by
              rw [pow_add, pow_mul]; norm_num
            rw [hsq, h2sk]
            exact Nat.mul_le_mul_right _ h4k
      _ = 8 ^ k * 4 ^ s := by
            have : 4 ^ k * 2 ^ k = 8 ^ k := by rw [← mul_pow]; norm_num
            calc 4 ^ k * (4 ^ s * 2 ^ k) = (4 ^ k * 2 ^ k) * 4 ^ s := by ring
            _ = 8 ^ k * 4 ^ s := by rw [this]
  have hdR : ((∑ r ∈ Finset.range (k + 1), (k.choose r) ^ 2 * (2 * s + k).choose (s + r) : ℕ) : ℝ) ≤
      (8 : ℝ) ^ k * (4 : ℝ) ^ s := by
    exact_mod_cast hd
  rw [Nat.cast_mul, Nat.cast_mul]
  calc
    ((2 * k).choose k : ℝ) * ((2 * k + s).choose s : ℝ) *
        ((∑ r ∈ Finset.range (k + 1), (k.choose r) ^ 2 * (2 * s + k).choose (s + r) : ℕ) : ℝ)
        ≤ (4 : ℝ) ^ k * ((2 * k + s).choose s : ℝ) * ((8 : ℝ) ^ k * (4 : ℝ) ^ s) := by
          gcongr
    _ = ((2 * k + s).choose s : ℝ) * ((4 : ℝ) * 8) ^ k * (4 : ℝ) ^ s := by
          rw [mul_pow]; ring
    _ = ((2 * k + s).choose s : ℝ) * (32 : ℝ) ^ k * (4 : ℝ) ^ s := by norm_num

private lemma summable_choose_weighted {u v : ℝ} (hu0 : 0 ≤ u) (hv0 : 0 ≤ v)
    (hv1 : v < 1) (huv : u / (1 - v) ^ 2 < 1) :
    Summable (fun p : ℕ × ℕ => ((2 * p.1 + p.2).choose p.2 : ℝ) * u ^ p.1 * v ^ p.2) := by
  have h1v : 1 - v ≠ 0 := by linarith
  have hinner : ∀ k : ℕ,
      HasSum (fun s : ℕ => ((2 * k + s).choose s : ℝ) * u ^ k * v ^ s)
        (u ^ k / (1 - v) ^ (2 * k + 1)) := by
    intro k
    have hs := hasSum_choose_mul_pow hv0 hv1 (2 * k)
    have heq : (fun s : ℕ => ((2 * k + s).choose s : ℝ) * u ^ k * v ^ s) =
        (fun s : ℕ => u ^ k * (((s + 2 * k).choose (2 * k) : ℝ) * v ^ s)) := by
      ext s
      have hsym : (2 * k + s).choose s = (s + 2 * k).choose (2 * k) := by
        rw [add_comm (2 * k) s, ← Nat.choose_symm (by omega : 2 * k ≤ s + 2 * k)]
        congr 1; omega
      rw [hsym]; ring
    rw [heq]
    have hmul := hs.mul_left (u ^ k)
    rwa [mul_one_div] at hmul
  have houter : Summable (fun k : ℕ => u ^ k / (1 - v) ^ (2 * k + 1)) := by
    have hgeo : Summable (fun k : ℕ => (u / (1 - v) ^ 2) ^ k) :=
      summable_geometric_of_lt_one (by positivity) huv
    have h1 := hgeo.mul_left (1 / (1 - v))
    have heq : (fun k : ℕ => 1 / (1 - v) * (u / (1 - v) ^ 2) ^ k) =
        (fun k : ℕ => u ^ k / (1 - v) ^ (2 * k + 1)) := by
      ext k
      rw [div_pow, ← pow_mul, mul_comm 2 k, pow_succ]
      field_simp [h1v]
    rwa [← heq]
  refine (summable_prod_of_nonneg (fun p => by positivity)).mpr ?_
  refine ⟨fun k => (hinner k).summable, ?_⟩
  simpa [fun k => (hinner k).tsum_eq] using houter

private lemma summable_abs_cCoeff_mul {p q : ℝ} (hp0 : 0 ≤ p) (hq0 : 0 ≤ q)
    (hq1 : 4 * q < 1) (hpq : 32 * p / (1 - 4 * q) ^ 2 < 1) :
    Summable (fun z : ℕ × ℕ => |cCoeff z.1 z.2| * p ^ z.1 * q ^ z.2) := by
  have hdom := summable_choose_weighted (u := 32 * p) (v := 4 * q)
    (by positivity) (by positivity) hq1 hpq
  refine Summable.of_nonneg_of_le (fun z => by positivity) (fun z => ?_) hdom
  have hc := abs_cCoeff_le z.1 z.2
  calc
    |cCoeff z.1 z.2| * p ^ z.1 * q ^ z.2
        ≤ (((2 * z.1 + z.2).choose z.2 : ℝ) * (32 : ℝ) ^ z.1 * (4 : ℝ) ^ z.2) * p ^ z.1 * q ^ z.2 := by
          gcongr
    _ = ((2 * z.1 + z.2).choose z.2 : ℝ) * (32 * p) ^ z.1 * (4 * q) ^ z.2 := by
          rw [mul_pow, mul_pow]; ring

private noncomputable def Pfn (t x : ℝ) : ℝ := t * x / (1 - t) ^ 2
private noncomputable def Qfn (t x : ℝ) : ℝ := t * x * (1 - x) / (1 - t)

private lemma PQ_bounds {t x : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1 / 7) (hx0 : 0 ≤ x) (hx : x ≤ 1 / 10) :
    0 ≤ Pfn t x ∧ Pfn t x ≤ 7 / 360 ∧ 0 ≤ Qfn t x ∧ Qfn t x ≤ 1 / 60 := by
  have h1t : (6 / 7 : ℝ) ≤ 1 - t := by linarith
  have h1t_pos : (0 : ℝ) < 1 - t := by linarith
  have h1x : 0 ≤ 1 - x := by linarith
  refine ⟨by unfold Pfn; positivity, ?_, by unfold Qfn; positivity, ?_⟩
  · unfold Pfn
    have hnum : t * x ≤ (1 / 7) * (1 / 10) := by nlinarith
    have hden : (6 / 7 : ℝ) ^ 2 ≤ (1 - t) ^ 2 := by nlinarith
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  · unfold Qfn
    have htx : t * x ≤ (1 / 7) * (1 / 10) := by nlinarith
    have h1x1 : 1 - x ≤ 1 := by linarith
    have hnum : t * x * (1 - x) ≤ (1 / 7) * (1 / 10) := by nlinarith [mul_nonneg ht0 hx0]
    rw [div_le_iff₀ h1t_pos]
    nlinarith

private lemma one_sub_mul_G_eq_PQ_sum {t x : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1 / 7)
    (hx0 : 0 ≤ x) (hx : x ≤ 1 / 10) :
    (1 - t) * (∑' n : ℕ, a n x * t ^ n) =
    ∑' p : ℕ × ℕ, cCoeff p.1 p.2 * Pfn t x ^ p.1 * Qfn t x ^ p.2 := by
  have h1t_pos : (0 : ℝ) < 1 - t := by linarith
  have ht1 : t < 1 := by linarith
  have h1x : 0 ≤ 1 - x := by linarith
  obtain ⟨hP0, hPmax, hQ0, hQmax⟩ := PQ_bounds ht0 ht hx0 hx
  have h4Q : 4 * Qfn t x < 1 := by linarith
  have h32P : 32 * Pfn t x / (1 - 4 * Qfn t x) ^ 2 < 1 := by
    have hd : (14 / 15 : ℝ) ≤ 1 - 4 * Qfn t x := by linarith
    have hd2 : (14 / 15 : ℝ) ^ 2 ≤ (1 - 4 * Qfn t x) ^ 2 := by nlinarith
    rw [div_lt_one (by positivity)]
    nlinarith
  have hPQ_abs : Summable (fun p : ℕ × ℕ => |cCoeff p.1 p.2| * Pfn t x ^ p.1 * Qfn t x ^ p.2) :=
    summable_abs_cCoeff_mul hP0 hQ0 h4Q h32P
  let f : ℕ → ℕ × ℕ → ℝ := fun n p =>
    if p.1 + p.2 ≤ n then
      cCoeff p.1 p.2 * ((n + p.1).choose (2 * p.1 + p.2) : ℝ) *
        x ^ (p.1 + p.2) * (1 - x) ^ p.2 * t ^ n
    else 0
  have hinner_abs : ∀ p : ℕ × ℕ,
      HasSum (fun n : ℕ => |f n p|)
        ((1 / (1 - t)) * (|cCoeff p.1 p.2| * Pfn t x ^ p.1 * Qfn t x ^ p.2)) := by
    intro ⟨k, s⟩
    have hzero : ∑ i ∈ Finset.range (k + s), |f i (k, s)| = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      simp only [Finset.mem_range] at hi
      simp [f, show ¬ (k + s ≤ i) by omega]
    have htail : HasSum (fun r : ℕ => |f (r + (k + s)) (k, s)|)
        ((1 / (1 - t)) * (|cCoeff k s| * Pfn t x ^ k * Qfn t x ^ s)) := by
      have hnb := hasSum_choose_mul_pow ht0 ht1 (2 * k + s)
      have heq : (fun r : ℕ => |f (r + (k + s)) (k, s)|) =
          (fun r : ℕ => (|cCoeff k s| * x ^ (k + s) * (1 - x) ^ s * t ^ (k + s)) *
            (((r + (2 * k + s)).choose (2 * k + s) : ℝ) * t ^ r)) := by
        ext r
        have hle : k + s ≤ r + (k + s) := by omega
        have hadd : r + (k + s) + k = r + (2 * k + s) := by omega
        simp only [f, if_pos hle, hadd]
        have hnc : |(((r + (2 * k + s)).choose (2 * k + s) : ℕ) : ℝ)| =
            (((r + (2 * k + s)).choose (2 * k + s) : ℕ) : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
        have hnx : |x ^ (k + s)| = x ^ (k + s) := abs_of_nonneg (pow_nonneg hx0 _)
        have hn1x : |(1 - x) ^ s| = (1 - x) ^ s := abs_of_nonneg (pow_nonneg h1x _)
        have hnt : |t ^ (r + (k + s))| = t ^ (r + (k + s)) := abs_of_nonneg (pow_nonneg ht0 _)
        rw [abs_mul, abs_mul, abs_mul, abs_mul, hnc, hnx, hn1x, hnt, pow_add]
        ring
      rw [heq]
      have hval : (|cCoeff k s| * x ^ (k + s) * (1 - x) ^ s * t ^ (k + s)) *
            (1 / (1 - t) ^ (2 * k + s + 1)) =
          (1 / (1 - t)) * (|cCoeff k s| * Pfn t x ^ k * Qfn t x ^ s) := by
        unfold Pfn Qfn
        rw [div_pow, div_pow, mul_pow, mul_pow, mul_pow, ← pow_mul, pow_add, pow_add, pow_add,
          pow_succ]
        field_simp [h1t_pos.ne']
        ring
      rw [← hval]
      exact hnb.mul_left _
    exact (hasSum_nat_add_iff' (k + s) (f := fun n => |f n (k, s)|)).mp (by simpa [hzero] using htail)
  have hinner_val : ∀ p : ℕ × ℕ,
      HasSum (fun n : ℕ => f n p)
        ((1 / (1 - t)) * (cCoeff p.1 p.2 * Pfn t x ^ p.1 * Qfn t x ^ p.2)) := by
    intro ⟨k, s⟩
    have hzero : ∑ i ∈ Finset.range (k + s), f i (k, s) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      simp only [Finset.mem_range] at hi
      simp [f, show ¬ (k + s ≤ i) by omega]
    have htail : HasSum (fun r : ℕ => f (r + (k + s)) (k, s))
        ((1 / (1 - t)) * (cCoeff k s * Pfn t x ^ k * Qfn t x ^ s)) := by
      have hnb := hasSum_choose_mul_pow ht0 ht1 (2 * k + s)
      have heq : (fun r : ℕ => f (r + (k + s)) (k, s)) =
          (fun r : ℕ => (cCoeff k s * x ^ (k + s) * (1 - x) ^ s * t ^ (k + s)) *
            (((r + (2 * k + s)).choose (2 * k + s) : ℝ) * t ^ r)) := by
        ext r
        have hle : k + s ≤ r + (k + s) := by omega
        have hadd : r + (k + s) + k = r + (2 * k + s) := by omega
        simp only [f, if_pos hle, hadd, pow_add]
        ring
      rw [heq]
      have hval : (cCoeff k s * x ^ (k + s) * (1 - x) ^ s * t ^ (k + s)) *
            (1 / (1 - t) ^ (2 * k + s + 1)) =
          (1 / (1 - t)) * (cCoeff k s * Pfn t x ^ k * Qfn t x ^ s) := by
        unfold Pfn Qfn
        rw [div_pow, div_pow, mul_pow, mul_pow, mul_pow, ← pow_mul, pow_add, pow_add, pow_add,
          pow_succ]
        field_simp [h1t_pos.ne']
        ring
      rw [← hval]
      exact hnb.mul_left _
    exact (hasSum_nat_add_iff' (k + s) (f := fun n => f n (k, s))).mp (by simpa [hzero] using htail)
  have hsum_abs_prod : Summable (fun z : (ℕ × ℕ) × ℕ => |f z.2 z.1|) := by
    refine (summable_prod_of_nonneg (fun _ => abs_nonneg _)).mpr ?_
    refine ⟨fun p => (hinner_abs p).summable, ?_⟩
    simpa [fun p => (hinner_abs p).tsum_eq] using hPQ_abs.mul_left (1 / (1 - t))
  have hsum_uncurry : Summable (Function.uncurry (fun (p : ℕ × ℕ) (n : ℕ) => f n p)) :=
    Summable.of_abs hsum_abs_prod
  have hsum_p : ∀ n : ℕ, ∑' p : ℕ × ℕ, f n p = a n x * t ^ n := by
    intro n
    rw [tsum_eq_sum (s := Finset.range (n + 1) ×ˢ Finset.range (n + 1))]
    · rw [Finset.sum_product, a_eq_sum_ks n x, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [Finset.mem_range] at hk
      rw [Finset.sum_mul]
      symm
      refine Finset.sum_subset_zero_on_sdiff (Finset.range_mono (by omega)) ?_ ?_
      · intro s hs
        simp only [Finset.mem_sdiff, Finset.mem_range] at hs
        simp [f, show ¬ (k + s ≤ n) by omega]
      · intro s hs
        simp only [Finset.mem_range] at hs
        simp [f, show k + s ≤ n by omega]
    · intro ⟨k, s⟩ hnot
      simp only [Finset.mem_product, Finset.mem_range] at hnot
      simp [f, show ¬ (k + s ≤ n) by omega]
  have hcomm := hsum_uncurry.tsum_comm
  simp_rw [hsum_p, fun p => (hinner_val p).tsum_eq] at hcomm
  rw [tsum_mul_left] at hcomm
  rw [hcomm]
  field_simp [h1t_pos.ne']

/-! ### Part 6: Term-by-Term Differentiation and Main Theorem -/

private lemma nat_le_ten_mul_pow (k : ℕ) : (k : ℝ) ≤ 10 * (11 / 10 : ℝ) ^ k := by
  have hb := one_add_mul_le_pow (a := (1 / 10 : ℝ)) (by norm_num) k
  have h1 : (1 : ℝ) + 1 / 10 = 11 / 10 := by norm_num
  rw [h1] at hb
  linarith

private lemma a_bound {x : ℝ} (hx : 0 ≤ x) (hsmall : x ≤ 1 / 8) (n : ℕ) :
    a n x ≤ (25 / 4 : ℝ) ^ n := by
  let b (i : ℕ) : ℝ := (1 / 4 : ℝ) ^ i * n.choose i
  have hb : ∑ i ∈ Finset.range (n + 1), b i = (5 / 4 : ℝ) ^ n := by
    have h := add_pow (1 / 4 : ℝ) 1 n
    norm_num only [one_pow, mul_one, show (1 / 4 : ℝ) + 1 = 5 / 4 by norm_num] at h
    exact h.symm
  have hterm (i j : ℕ) :
      (((n.choose i) ^ 2 * (n.choose j) ^ 2 * (i + j).choose i : ℕ) : ℝ) * x ^ (i + j) ≤
      (2 : ℝ) ^ n * b i * ((2 : ℝ) ^ n * b j) := by
    push_cast
    have hc1 : (n.choose i : ℝ) ≤ 2 ^ n := by exact_mod_cast Nat.choose_le_two_pow n i
    have hc2 : (n.choose j : ℝ) ≤ 2 ^ n := by exact_mod_cast Nat.choose_le_two_pow n j
    have hc3 : ((i + j).choose i : ℝ) ≤ 2 ^ (i + j) := by
      exact_mod_cast Nat.choose_le_two_pow (i + j) i
    have hxpow : x ^ (i + j) ≤ (1 / 8 : ℝ) ^ (i + j) := pow_le_pow_left₀ hx hsmall _
    have h28 : (2 : ℝ) ^ (i + j) * (1 / 8 : ℝ) ^ (i + j) = (1 / 4 : ℝ) ^ i * (1 / 4 : ℝ) ^ j := by
      rw [← mul_pow, pow_add]; norm_num
    calc
      (n.choose i : ℝ) ^ 2 * (n.choose j : ℝ) ^ 2 * ((i + j).choose i : ℝ) * x ^ (i + j)
          ≤ ((2 : ℝ) ^ n * (n.choose i : ℝ)) * ((2 : ℝ) ^ n * (n.choose j : ℝ)) *
              ((2 : ℝ) ^ (i + j) * (1 / 8 : ℝ) ^ (i + j)) := by
            have h1 : (n.choose i : ℝ) ^ 2 ≤ (2 : ℝ) ^ n * (n.choose i : ℝ) := by
              rw [sq]; gcongr
            have h2 : (n.choose j : ℝ) ^ 2 ≤ (2 : ℝ) ^ n * (n.choose j : ℝ) := by
              rw [sq]; gcongr
            have h3 : ((i + j).choose i : ℝ) * x ^ (i + j) ≤ (2 : ℝ) ^ (i + j) * (1 / 8 : ℝ) ^ (i + j) := by
              gcongr
            have h12 : (n.choose i : ℝ) ^ 2 * (n.choose j : ℝ) ^ 2 ≤
                ((2 : ℝ) ^ n * (n.choose i : ℝ)) * ((2 : ℝ) ^ n * (n.choose j : ℝ)) := by
              gcongr
            calc
              (n.choose i : ℝ) ^ 2 * (n.choose j : ℝ) ^ 2 * ((i + j).choose i : ℝ) * x ^ (i + j)
                  = ((n.choose i : ℝ) ^ 2 * (n.choose j : ℝ) ^ 2) * (((i + j).choose i : ℝ) * x ^ (i + j)) := by ring
              _ ≤ (((2 : ℝ) ^ n * (n.choose i : ℝ)) * ((2 : ℝ) ^ n * (n.choose j : ℝ))) *
                    ((2 : ℝ) ^ (i + j) * (1 / 8 : ℝ) ^ (i + j)) := by gcongr
      _ = (2 : ℝ) ^ n * b i * ((2 : ℝ) ^ n * b j) := by
            rw [h28]; simp only [b]; ring
  unfold a
  calc
    ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
        (((n.choose i) ^ 2 * (n.choose j) ^ 2 * (i + j).choose i : ℕ) : ℝ) * x ^ (i + j)
        ≤ ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
            (2 : ℝ) ^ n * b i * ((2 : ℝ) ^ n * b j) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
    _ = ((2 : ℝ) ^ n * ∑ i ∈ Finset.range (n + 1), b i) ^ 2 := by
          simp only [← Finset.mul_sum, ← Finset.sum_mul, sq]
    _ = (25 / 4 : ℝ) ^ n := by
          rw [hb, ← mul_pow, ← pow_mul]
          rw [show (2 : ℝ) * (5 / 4) = 5 / 2 by norm_num, mul_comm n 2, pow_mul]
          norm_num

private lemma a_nonneg {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : 0 ≤ a n x := by
  unfold a; positivity

private lemma hasDerivAt_PQ_series {p q p' q' : ℝ → ℝ} {S : Set ℝ} {y₀ : ℝ}
    (hS_open : IsOpen S) (hS_conn : IsPreconnected S) (hy₀ : y₀ ∈ S)
    (hp_deriv : ∀ y ∈ S, HasDerivAt p (p' y) y)
    (hq_deriv : ∀ y ∈ S, HasDerivAt q (q' y) y)
    (hp_bnd : ∀ y ∈ S, 0 ≤ p y ∧ p y ≤ 7 / 360)
    (hq_bnd : ∀ y ∈ S, 0 ≤ q y ∧ q y ≤ 1 / 60)
    (hp'_bnd : ∀ y ∈ S, |p' y| ≤ 1)
    (hq'_bnd : ∀ y ∈ S, |q' y| ≤ 1) :
    HasDerivAt
      (fun y => ∑' z : ℕ × ℕ, cCoeff z.1 z.2 * p y ^ z.1 * q y ^ z.2)
      (∑' z : ℕ × ℕ, cCoeff z.1 z.2 *
        (((z.1 : ℝ) * p y₀ ^ (z.1 - 1) * p' y₀) * q y₀ ^ z.2 +
          p y₀ ^ z.1 * ((z.2 : ℝ) * q y₀ ^ (z.2 - 1) * q' y₀))) y₀ := by
  let g : ℕ × ℕ → ℝ → ℝ := fun z y => cCoeff z.1 z.2 * p y ^ z.1 * q y ^ z.2
  let g' : ℕ × ℕ → ℝ → ℝ := fun z y =>
    cCoeff z.1 z.2 *
      (((z.1 : ℝ) * p y ^ (z.1 - 1) * p' y) * q y ^ z.2 +
        p y ^ z.1 * ((z.2 : ℝ) * q y ^ (z.2 - 1) * q' y))
  let P0 : ℝ := 7 / 360
  let Q0 : ℝ := 1 / 60
  let u : ℕ × ℕ → ℝ := fun z =>
    |cCoeff z.1 z.2| * ((10 / P0 + 10 / Q0) * ((11 / 10 : ℝ) * P0) ^ z.1 * ((11 / 10 : ℝ) * Q0) ^ z.2)
  have hu_sum : Summable u := by
    have hP0 : 0 ≤ (11 / 10 : ℝ) * P0 := by norm_num [P0]
    have hQ0 : 0 ≤ (11 / 10 : ℝ) * Q0 := by norm_num [Q0]
    have h4Q : 4 * ((11 / 10 : ℝ) * Q0) < 1 := by norm_num [Q0]
    have h32P : 32 * ((11 / 10 : ℝ) * P0) / (1 - 4 * ((11 / 10 : ℝ) * Q0)) ^ 2 < 1 := by
      norm_num [P0, Q0]
    have hbase := summable_abs_cCoeff_mul hP0 hQ0 h4Q h32P
    have hmul := hbase.mul_left (10 / P0 + 10 / Q0)
    have heq : (fun z : ℕ × ℕ => (10 / P0 + 10 / Q0) *
          (|cCoeff z.1 z.2| * ((11 / 10 : ℝ) * P0) ^ z.1 * ((11 / 10 : ℝ) * Q0) ^ z.2)) = u := by
      ext z; simp only [u]; ring
    rwa [← heq]
  have hderiv : ∀ z : ℕ × ℕ, ∀ y ∈ S, HasDerivAt (g z) (g' z y) y := by
    intro ⟨k, s⟩ y hy
    have hpk : HasDerivAt (fun w => p w ^ k) ((k : ℝ) * p y ^ (k - 1) * p' y) y :=
      (hp_deriv y hy).pow k
    have hqs : HasDerivAt (fun w => q w ^ s) ((s : ℝ) * q y ^ (s - 1) * q' y) y :=
      (hq_deriv y hy).pow s
    have hprod := (hpk.mul hqs).const_mul (cCoeff k s)
    have hfun : (fun w => cCoeff k s * ((fun w => p w ^ k) * fun w => q w ^ s) w) = g (k, s) := by
      ext w; simp only [g, Pi.mul_apply]; ring
    rw [hfun] at hprod
    exact hprod.congr_deriv (by simp only [g'])
  have hnorm : ∀ z : ℕ × ℕ, ∀ y ∈ S, ‖g' z y‖ ≤ u z := by
    intro ⟨k, s⟩ y hy
    obtain ⟨hp0, hpmax⟩ := hp_bnd y hy
    obtain ⟨hq0, hqmax⟩ := hq_bnd y hy
    have hp' := hp'_bnd y hy
    have hq' := hq'_bnd y hy
    rw [Real.norm_eq_abs]
    simp only [g', u]
    rw [abs_mul]
    have hterm1 : |((k : ℝ) * p y ^ (k - 1) * p' y) * q y ^ s| ≤
        (10 / P0) * ((11 / 10 : ℝ) * P0) ^ k * ((11 / 10 : ℝ) * Q0) ^ s := by
      cases k with
      | zero =>
        simp
        positivity
      | succ k' =>
        have hP0pos : (0 : ℝ) < P0 := by norm_num [P0]
        have h1 : |p y ^ k'| ≤ P0 ^ k' := by
          rw [abs_of_nonneg (pow_nonneg hp0 _)]
          exact pow_le_pow_left₀ hp0 hpmax _
        have h2 : |q y ^ s| ≤ Q0 ^ s := by
          rw [abs_of_nonneg (pow_nonneg hq0 _)]
          exact pow_le_pow_left₀ hq0 hqmax _
        have h3 : Q0 ^ s ≤ ((11 / 10 : ℝ) * Q0) ^ s :=
          pow_le_pow_left₀ (by norm_num [Q0]) (by norm_num [Q0]) _
        have hk := nat_le_ten_mul_pow (k' + 1)
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        calc
          ((k' + 1 : ℕ) : ℝ) * |p y ^ (k' + 1 - 1)| * |p' y| * |q y ^ s|
              ≤ (10 * (11 / 10 : ℝ) ^ (k' + 1)) * P0 ^ k' * 1 * ((11 / 10 : ℝ) * Q0) ^ s := by
                have h23 : |q y ^ s| ≤ ((11 / 10 : ℝ) * Q0) ^ s := h2.trans h3
                simp only [Nat.add_sub_cancel]
                gcongr
          _ = (10 / P0) * ((11 / 10 : ℝ) * P0) ^ (k' + 1) * ((11 / 10 : ℝ) * Q0) ^ s := by
                rw [mul_pow (11 / 10 : ℝ) P0, pow_succ P0 k']
                field_simp [hP0pos.ne']
    have hterm2 : |p y ^ k * ((s : ℝ) * q y ^ (s - 1) * q' y)| ≤
        (10 / Q0) * ((11 / 10 : ℝ) * P0) ^ k * ((11 / 10 : ℝ) * Q0) ^ s := by
      cases s with
      | zero =>
        simp
        positivity
      | succ s' =>
        have hQ0pos : (0 : ℝ) < Q0 := by norm_num [Q0]
        have h1 : |p y ^ k| ≤ P0 ^ k := by
          rw [abs_of_nonneg (pow_nonneg hp0 _)]
          exact pow_le_pow_left₀ hp0 hpmax _
        have h2 : P0 ^ k ≤ ((11 / 10 : ℝ) * P0) ^ k :=
          pow_le_pow_left₀ (by norm_num [P0]) (by norm_num [P0]) _
        have h3 : |q y ^ s'| ≤ Q0 ^ s' := by
          rw [abs_of_nonneg (pow_nonneg hq0 _)]
          exact pow_le_pow_left₀ hq0 hqmax _
        have hs := nat_le_ten_mul_pow (s' + 1)
        have hsn : |((s' + 1 : ℕ) : ℝ)| = ((s' + 1 : ℕ) : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
        rw [abs_mul, abs_mul, abs_mul, hsn]
        calc
          |p y ^ k| * (((s' + 1 : ℕ) : ℝ) * |q y ^ (s' + 1 - 1)| * |q' y|)
              ≤ ((11 / 10 : ℝ) * P0) ^ k * ((10 * (11 / 10 : ℝ) ^ (s' + 1)) * Q0 ^ s' * 1) := by
                have h12 : |p y ^ k| ≤ ((11 / 10 : ℝ) * P0) ^ k := h1.trans h2
                simp only [Nat.add_sub_cancel]
                gcongr
          _ = (10 / Q0) * ((11 / 10 : ℝ) * P0) ^ k * ((11 / 10 : ℝ) * Q0) ^ (s' + 1) := by
                rw [mul_pow (11 / 10 : ℝ) Q0, pow_succ Q0 s']
                field_simp [hQ0pos.ne']
    have htri := abs_add_le
      (((k : ℝ) * p y ^ (k - 1) * p' y) * q y ^ s)
      (p y ^ k * ((s : ℝ) * q y ^ (s - 1) * q' y))
    have hsum_le :
        |((k : ℝ) * p y ^ (k - 1) * p' y) * q y ^ s + p y ^ k * ((s : ℝ) * q y ^ (s - 1) * q' y)| ≤
        (10 / P0 + 10 / Q0) * ((11 / 10 : ℝ) * P0) ^ k * ((11 / 10 : ℝ) * Q0) ^ s := by
      linarith
    exact mul_le_mul_of_nonneg_left hsum_le (abs_nonneg _)
  have hg0_sum : Summable (fun z : ℕ × ℕ => g z y₀) := by
    obtain ⟨hp0, hpmax⟩ := hp_bnd y₀ hy₀
    obtain ⟨hq0, hqmax⟩ := hq_bnd y₀ hy₀
    have h4Q : 4 * q y₀ < 1 := by linarith
    have h32P : 32 * p y₀ / (1 - 4 * q y₀) ^ 2 < 1 := by
      have hd : (14 / 15 : ℝ) ≤ 1 - 4 * q y₀ := by linarith
      have hd2 : (14 / 15 : ℝ) ^ 2 ≤ (1 - 4 * q y₀) ^ 2 := by nlinarith
      rw [div_lt_one (by positivity)]
      nlinarith
    have habs := summable_abs_cCoeff_mul hp0 hq0 h4Q h32P
    refine Summable.of_abs ?_
    have heq : (fun z : ℕ × ℕ => |g z y₀|) =
        (fun z : ℕ × ℕ => |cCoeff z.1 z.2| * p y₀ ^ z.1 * q y₀ ^ z.2) := by
      ext z
      simp only [g, abs_mul, abs_of_nonneg (pow_nonneg hp0 _), abs_of_nonneg (pow_nonneg hq0 _)]
    rwa [heq]
  exact hasDerivAt_tsum_of_isPreconnected hu_sum hS_open hS_conn hderiv hnorm hy₀ hg0_sum hy₀

private theorem target_proof :
    let F (j : ℝ) := ∑' n : ℕ, a n (1 / (j + 2)) / j ^ n
    ∀ j : ℝ, 8 < j →
      HasDerivAt F ((j * F j - 2 * (j ^ 2 + j + 1) *
        (∑' n : ℕ, (n : ℝ) * (a n (1 / (j + 2)) / j ^ n))) / (j * (j + 1) * (j + 2))) j := by
  intro F j₀ hj₀
  let x₀ : ℝ := 1 / (j₀ + 2)
  have hx₀0 : 0 ≤ x₀ := by unfold x₀; positivity
  have hx₀10 : x₀ ≤ 1 / 10 := by
    unfold x₀
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hj0_pos : 0 < j₀ := by linarith
  have hj0_sub : j₀ - 1 ≠ 0 := by linarith
  have hj0_add1 : j₀ + 1 ≠ 0 := by linarith
  have hj0_add2 : j₀ + 2 ≠ 0 := by linarith
  let p₁ : ℝ → ℝ := fun j => Pfn (1 / j) (1 / (j + 2))
  let q₁ : ℝ → ℝ := fun j => Qfn (1 / j) (1 / (j + 2))
  let p₁' : ℝ → ℝ := fun j => -(2 * j ^ 2 + 2 * j + 2) / ((j - 1) ^ 3 * (j + 2) ^ 2)
  let q₁' : ℝ → ℝ := fun j => -(2 * j ^ 2 + 2 * j + 2) / ((j - 1) ^ 2 * (j + 2) ^ 3)
  have hp₁_eq : ∀ j : ℝ, 8 < j → p₁ j = j / ((j - 1) ^ 2 * (j + 2)) := by
    intro j hj
    unfold p₁ Pfn
    field_simp [show j ≠ 0 by linarith, show j - 1 ≠ 0 by linarith, show j + 2 ≠ 0 by linarith]
  have hq₁_eq : ∀ j : ℝ, 8 < j → q₁ j = (j + 1) / ((j - 1) * (j + 2) ^ 2) := by
    intro j hj
    unfold q₁ Qfn
    field_simp [show j ≠ 0 by linarith, show j - 1 ≠ 0 by linarith, show j + 2 ≠ 0 by linarith]
    ring
  have hp₁_deriv : ∀ j ∈ Set.Ioo (8 : ℝ) (j₀ + 1), HasDerivAt p₁ (p₁' j) j := by
    intro j hj
    have hj8 : 8 < j := hj.1
    have hjm1 : 0 < j - 1 := by linarith
    have hjp2 : 0 < j + 2 := by linarith
    have hnum : HasDerivAt (fun w : ℝ => w) 1 j := hasDerivAt_id j
    have h1 : HasDerivAt (fun w : ℝ => (w - 1) ^ 2) (2 * (j - 1) ^ (2 - 1) * 1) j :=
      ((hasDerivAt_id j).sub_const 1).pow 2
    have h2 : HasDerivAt (fun w : ℝ => w + 2) 1 j := (hasDerivAt_id j).add_const 2
    have hden : HasDerivAt (fun w : ℝ => (w - 1) ^ 2 * (w + 2))
        ((2 * (j - 1) ^ 1 * 1) * (j + 2) + (j - 1) ^ 2 * 1) j := by
      have hm := h1.mul h2
      have hfn : ((fun w : ℝ => (w - 1) ^ 2) * fun w : ℝ => w + 2) = fun w => (w - 1) ^ 2 * (w + 2) := rfl
      rw [hfn] at hm
      exact hm.congr_deriv (by ring)
    have hdiv := hnum.div hden (by positivity : (j - 1) ^ 2 * (j + 2) ≠ 0)
    have hcongr : p₁ =ᶠ[𝓝 j] fun w => w / ((w - 1) ^ 2 * (w + 2)) := by
      filter_upwards [isOpen_Ioi.mem_nhds hj8] with w hw using hp₁_eq w hw
    refine (hdiv.congr_of_eventuallyEq hcongr).congr_deriv ?_
    unfold p₁'
    field_simp [hjm1.ne', hjp2.ne']
    ring
  have hq₁_deriv : ∀ j ∈ Set.Ioo (8 : ℝ) (j₀ + 1), HasDerivAt q₁ (q₁' j) j := by
    intro j hj
    have hj8 : 8 < j := hj.1
    have hjm1 : 0 < j - 1 := by linarith
    have hjp2 : 0 < j + 2 := by linarith
    have hnum : HasDerivAt (fun w : ℝ => w + 1) 1 j := (hasDerivAt_id j).add_const 1
    have h1 : HasDerivAt (fun w : ℝ => w - 1) 1 j := (hasDerivAt_id j).sub_const 1
    have h2 : HasDerivAt (fun w : ℝ => (w + 2) ^ 2) (2 * (j + 2) ^ (2 - 1) * 1) j :=
      ((hasDerivAt_id j).add_const 2).pow 2
    have hden : HasDerivAt (fun w : ℝ => (w - 1) * (w + 2) ^ 2)
        (1 * (j + 2) ^ 2 + (j - 1) * (2 * (j + 2) ^ 1 * 1)) j := by
      have hm := h1.mul h2
      have hfn : ((fun w : ℝ => w - 1) * fun w : ℝ => (w + 2) ^ 2) = fun w => (w - 1) * (w + 2) ^ 2 := rfl
      rw [hfn] at hm
      exact hm.congr_deriv (by ring)
    have hdiv := hnum.div hden (by positivity : (j - 1) * (j + 2) ^ 2 ≠ 0)
    have hcongr : q₁ =ᶠ[𝓝 j] fun w => (w + 1) / ((w - 1) * (w + 2) ^ 2) := by
      filter_upwards [isOpen_Ioi.mem_nhds hj8] with w hw using hq₁_eq w hw
    refine (hdiv.congr_of_eventuallyEq hcongr).congr_deriv ?_
    unfold q₁'
    field_simp [hjm1.ne', hjp2.ne']
    ring
  have hH₁_deriv := hasDerivAt_PQ_series
    (p := p₁) (q := q₁) (p' := p₁') (q' := q₁') (S := Set.Ioo 8 (j₀ + 1)) (y₀ := j₀)
    isOpen_Ioo isPreconnected_Ioo ⟨hj₀, by linarith⟩ hp₁_deriv hq₁_deriv
    (fun j hj => by
      have h1 : (0 : ℝ) ≤ 1 / j := by have := hj.1; positivity
      have h2 : 1 / j ≤ 1 / 7 := by rw [div_le_div_iff₀ (by linarith [hj.1]) (by norm_num)]; linarith [hj.1]
      have h3 : (0 : ℝ) ≤ 1 / (j + 2) := by have := hj.1; positivity
      have h4 : 1 / (j + 2) ≤ 1 / 10 := by rw [div_le_div_iff₀ (by linarith [hj.1]) (by norm_num)]; linarith [hj.1]
      exact ⟨(PQ_bounds h1 h2 h3 h4).1, (PQ_bounds h1 h2 h3 h4).2.1⟩)
    (fun j hj => by
      have h1 : (0 : ℝ) ≤ 1 / j := by have := hj.1; positivity
      have h2 : 1 / j ≤ 1 / 7 := by rw [div_le_div_iff₀ (by linarith [hj.1]) (by norm_num)]; linarith [hj.1]
      have h3 : (0 : ℝ) ≤ 1 / (j + 2) := by have := hj.1; positivity
      have h4 : 1 / (j + 2) ≤ 1 / 10 := by rw [div_le_div_iff₀ (by linarith [hj.1]) (by norm_num)]; linarith [hj.1]
      exact ⟨(PQ_bounds h1 h2 h3 h4).2.2.1, (PQ_bounds h1 h2 h3 h4).2.2.2⟩)
    (fun j hj => by
      have hj8 : 8 < j := hj.1
      have hjm1 : 0 < j - 1 := by linarith
      have hjp2 : 0 < j + 2 := by linarith
      unfold p₁'
      rw [abs_div, abs_neg, abs_of_pos (by nlinarith : (0 : ℝ) < 2 * j ^ 2 + 2 * j + 2),
        abs_of_pos (by positivity : (0 : ℝ) < (j - 1) ^ 3 * (j + 2) ^ 2)]
      rw [div_le_one (by positivity)]
      have hc1 : (7 : ℝ) ^ 2 ≤ (j - 1) ^ 2 := by nlinarith
      have hc2 : (7 : ℝ) ^ 3 ≤ (j - 1) ^ 3 := by nlinarith
      have hc3 : 2 * j ^ 2 + 2 * j + 2 ≤ 3 * (j + 2) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (j + 2)])
    (fun j hj => by
      have hj8 : 8 < j := hj.1
      have hjm1 : 0 < j - 1 := by linarith
      have hjp2 : 0 < j + 2 := by linarith
      unfold q₁'
      rw [abs_div, abs_neg, abs_of_pos (by nlinarith : (0 : ℝ) < 2 * j ^ 2 + 2 * j + 2),
        abs_of_pos (by positivity : (0 : ℝ) < (j - 1) ^ 2 * (j + 2) ^ 3)]
      rw [div_le_one (by positivity)]
      have hc1 : (7 : ℝ) ^ 2 ≤ (j - 1) ^ 2 := by nlinarith
      have hc2 : (10 : ℝ) * (j + 2) ^ 2 ≤ (j + 2) ^ 3 := by nlinarith [sq_nonneg (j + 2)]
      have hc3 : 2 * j ^ 2 + 2 * j + 2 ≤ 3 * (j + 2) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (j + 2)])
  let p₂ : ℝ → ℝ := fun t => Pfn t x₀
  let q₂ : ℝ → ℝ := fun t => Qfn t x₀
  let p₂' : ℝ → ℝ := fun t => x₀ * (1 + t) / (1 - t) ^ 3
  let q₂' : ℝ → ℝ := fun t => x₀ * (1 - x₀) / (1 - t) ^ 2
  have hp₂_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 7), HasDerivAt p₂ (p₂' t) t := by
    intro t ht
    have h1t : 0 < 1 - t := by linarith [ht.2]
    have h1 : HasDerivAt (fun w : ℝ => w * x₀) (1 * x₀) t := (hasDerivAt_id t).mul_const x₀
    have hsub : HasDerivAt (fun w : ℝ => 1 - w) (-1) t := by
      have h := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
      have hfn : ((fun _ : ℝ => (1 : ℝ)) - id) = fun w => 1 - w := rfl
      rw [hfn] at h
      exact h.congr_deriv (by ring)
    have h2 : HasDerivAt (fun w : ℝ => (1 - w) ^ 2) (2 * (1 - t) ^ (2 - 1) * (-1)) t := hsub.pow 2
    have hdiv := h1.div h2 (by positivity : (1 - t) ^ 2 ≠ 0)
    refine hdiv.congr_deriv ?_
    unfold p₂'
    field_simp [h1t.ne']
    ring
  have hq₂_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 7), HasDerivAt q₂ (q₂' t) t := by
    intro t ht
    have h1t : 0 < 1 - t := by linarith [ht.2]
    have h1 : HasDerivAt (fun w : ℝ => w * x₀ * (1 - x₀)) (1 * (x₀ * (1 - x₀))) t := by
      have : (fun w : ℝ => w * x₀ * (1 - x₀)) = (fun w : ℝ => w * (x₀ * (1 - x₀))) := by ext w; ring
      rw [this]
      exact (hasDerivAt_id t).mul_const _
    have h2 : HasDerivAt (fun w : ℝ => 1 - w) (-1) t := by
      have h := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
      have hfn : ((fun _ : ℝ => (1 : ℝ)) - id) = fun w => 1 - w := rfl
      rw [hfn] at h
      exact h.congr_deriv (by ring)
    have hdiv := h1.div h2 h1t.ne'
    refine hdiv.congr_deriv ?_
    unfold q₂'
    field_simp [h1t.ne']
    ring
  have ht0_mem : 1 / j₀ ∈ Set.Ioo (0 : ℝ) (1 / 7) := by
    refine ⟨by positivity, ?_⟩
    rw [div_lt_div_iff₀ hj0_pos (by norm_num)]
    linarith
  have hH₂_deriv := hasDerivAt_PQ_series
    (p := p₂) (q := q₂) (p' := p₂') (q' := q₂') (S := Set.Ioo (0 : ℝ) (1 / 7)) (y₀ := 1 / j₀)
    isOpen_Ioo isPreconnected_Ioo ht0_mem hp₂_deriv hq₂_deriv
    (fun t ht => ⟨(PQ_bounds ht.1.le ht.2.le hx₀0 hx₀10).1, (PQ_bounds ht.1.le ht.2.le hx₀0 hx₀10).2.1⟩)
    (fun t ht => ⟨(PQ_bounds ht.1.le ht.2.le hx₀0 hx₀10).2.2.1, (PQ_bounds ht.1.le ht.2.le hx₀0 hx₀10).2.2.2⟩)
    (fun t ht => by
      unfold p₂'
      have h1t : (6 / 7 : ℝ) < 1 - t := by linarith [ht.2]
      have h1t_pos : (0 : ℝ) < 1 - t := by linarith
      rw [abs_div, abs_of_nonneg (by nlinarith [ht.1] : 0 ≤ x₀ * (1 + t)),
        abs_of_pos (by positivity : 0 < (1 - t) ^ 3)]
      rw [div_le_one (by positivity)]
      have hc1 : (6 / 7 : ℝ) ^ 2 ≤ (1 - t) ^ 2 := by nlinarith
      have hc2 : (6 / 7 : ℝ) ^ 3 ≤ (1 - t) ^ 3 := by nlinarith
      nlinarith [ht.1, ht.2])
    (fun t ht => by
      unfold q₂'
      have h1t : (6 / 7 : ℝ) < 1 - t := by linarith [ht.2]
      have h1t_pos : (0 : ℝ) < 1 - t := by linarith
      rw [abs_div, abs_of_nonneg (by nlinarith : 0 ≤ x₀ * (1 - x₀)),
        abs_of_pos (by positivity : 0 < (1 - t) ^ 2)]
      rw [div_le_one (by positivity)]
      nlinarith [ht.1, ht.2])
  let α : ℝ := -2 * (j₀ ^ 2 + j₀ + 1) / (j₀ ^ 2 * (j₀ + 1) * (j₀ + 2))
  have hp_ratio : p₁' j₀ = α * p₂' (1 / j₀) := by
    unfold p₁' p₂' α x₀
    field_simp [hj0_pos.ne', hj0_sub, hj0_add1, hj0_add2]
  have hq_ratio : q₁' j₀ = α * q₂' (1 / j₀) := by
    unfold q₁' q₂' α x₀
    field_simp [hj0_pos.ne', hj0_sub, hj0_add1, hj0_add2]
    ring
  have hderiv_rel :
      (∑' z : ℕ × ℕ, cCoeff z.1 z.2 *
        (((z.1 : ℝ) * p₁ j₀ ^ (z.1 - 1) * p₁' j₀) * q₁ j₀ ^ z.2 +
          p₁ j₀ ^ z.1 * ((z.2 : ℝ) * q₁ j₀ ^ (z.2 - 1) * q₁' j₀))) =
      α * (∑' z : ℕ × ℕ, cCoeff z.1 z.2 *
        (((z.1 : ℝ) * p₂ (1 / j₀) ^ (z.1 - 1) * p₂' (1 / j₀)) * q₂ (1 / j₀) ^ z.2 +
          p₂ (1 / j₀) ^ z.1 * ((z.2 : ℝ) * q₂ (1 / j₀) ^ (z.2 - 1) * q₂' (1 / j₀)))) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun ⟨k, s⟩ => ?_
    have hp_eq : p₁ j₀ = p₂ (1 / j₀) := rfl
    have hq_eq : q₁ j₀ = q₂ (1 / j₀) := rfl
    rw [hp_eq, hq_eq, hp_ratio, hq_ratio]
    ring
  have hG₂_deriv :
      HasDerivAt (fun t : ℝ => ∑' n : ℕ, a n x₀ * t ^ n)
        (∑' n : ℕ, (n : ℝ) * a n x₀ * (1 / j₀) ^ (n - 1)) (1 / j₀) := by
    let uG : ℕ → ℝ := fun n => (n : ℝ) * (25 / 4 : ℝ) ^ n * (1 / 7 : ℝ) ^ (n - 1)
    have huG : Summable uG := by
      have hdom : Summable (fun n : ℕ => 70 * ((11 / 10 : ℝ) * (25 / 4) * (1 / 7)) ^ n) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 70
      refine Summable.of_nonneg_of_le (fun n => by unfold uG; positivity) (fun n => ?_) hdom
      cases n with
      | zero => simp [uG]
      | succ n' =>
        unfold uG
        have hn := nat_le_ten_mul_pow (n' + 1)
        simp only [Nat.add_sub_cancel]
        calc
          ((n' + 1 : ℕ) : ℝ) * (25 / 4 : ℝ) ^ (n' + 1) * (1 / 7 : ℝ) ^ n'
              ≤ (10 * (11 / 10 : ℝ) ^ (n' + 1)) * (25 / 4 : ℝ) ^ (n' + 1) * (1 / 7 : ℝ) ^ n' := by
                gcongr
          _ = 70 * ((11 / 10 : ℝ) * (25 / 4) * (1 / 7)) ^ (n' + 1) := by
                rw [mul_pow, mul_pow, pow_succ (1 / 7 : ℝ)]
                ring
    have hsum0 : Summable (fun n : ℕ => a n x₀ * (1 / j₀) ^ n) := by
      have hdom : Summable (fun n : ℕ => ((25 / 4 : ℝ) * (1 / 7)) ^ n) :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      refine Summable.of_nonneg_of_le (fun n => mul_nonneg (a_nonneg hx₀0 n) (by positivity)) (fun n => ?_) hdom
      rw [mul_pow]
      have ha := a_bound hx₀0 (by linarith) n
      have ht : (1 / j₀) ^ n ≤ (1 / 7 : ℝ) ^ n := pow_le_pow_left₀ (by positivity) ht0_mem.2.le _
      gcongr
    have hderiv_n : ∀ n : ℕ, ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 7),
        HasDerivAt (fun w : ℝ => a n x₀ * w ^ n) ((n : ℝ) * a n x₀ * t ^ (n - 1)) t := by
      intro n t _
      have h1 := ((hasDerivAt_id t).pow n).const_mul (a n x₀)
      have hfn : (fun w : ℝ => a n x₀ * (id ^ n) w) = fun w => a n x₀ * w ^ n := rfl
      rw [hfn] at h1
      exact h1.congr_deriv (by simp only [id_eq]; ring)
    have hnorm_n : ∀ n : ℕ, ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 7),
        ‖(n : ℝ) * a n x₀ * t ^ (n - 1)‖ ≤ uG n := by
      intro n t ht
      have ht0 : 0 ≤ t ^ (n - 1) := pow_nonneg ht.1.le _
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (a_nonneg hx₀0 n)) ht0)]
      unfold uG
      have ha := a_bound hx₀0 (by linarith) n
      have htpow : t ^ (n - 1) ≤ (1 / 7 : ℝ) ^ (n - 1) := pow_le_pow_left₀ ht.1.le ht.2.le _
      gcongr
    exact hasDerivAt_tsum_of_isPreconnected huG isOpen_Ioo isPreconnected_Ioo
      hderiv_n hnorm_n ht0_mem hsum0 ht0_mem
  have hH₂_eq : (fun t : ℝ => ∑' z : ℕ × ℕ, cCoeff z.1 z.2 * p₂ t ^ z.1 * q₂ t ^ z.2) =ᶠ[𝓝 (1 / j₀)]
      (fun t : ℝ => (1 - t) * ∑' n : ℕ, a n x₀ * t ^ n) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht0_mem] with t ht
    exact (one_sub_mul_G_eq_PQ_sum ht.1.le ht.2.le hx₀0 hx₀10).symm
  have hH₂_prod :
      HasDerivAt (fun t : ℝ => (1 - t) * ∑' n : ℕ, a n x₀ * t ^ n)
        ((-1) * (∑' n : ℕ, a n x₀ * (1 / j₀) ^ n) +
          (1 - 1 / j₀) * (∑' n : ℕ, (n : ℝ) * a n x₀ * (1 / j₀) ^ (n - 1))) (1 / j₀) := by
    have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) (1 / j₀) := by
      have h := (hasDerivAt_const (1 / j₀) (1 : ℝ)).sub (hasDerivAt_id (1 / j₀))
      have hfn : ((fun _ : ℝ => (1 : ℝ)) - id) = fun t => 1 - t := rfl
      rw [hfn] at h
      exact h.congr_deriv (by ring)
    exact h1.mul hG₂_deriv
  have hH₂_unique :
      (∑' z : ℕ × ℕ, cCoeff z.1 z.2 *
        (((z.1 : ℝ) * p₂ (1 / j₀) ^ (z.1 - 1) * p₂' (1 / j₀)) * q₂ (1 / j₀) ^ z.2 +
          p₂ (1 / j₀) ^ z.1 * ((z.2 : ℝ) * q₂ (1 / j₀) ^ (z.2 - 1) * q₂' (1 / j₀)))) =
      -F j₀ + (j₀ - 1) * (∑' n : ℕ, (n : ℝ) * (a n x₀ / j₀ ^ n)) := by
    have hu := (hH₂_deriv.congr_of_eventuallyEq hH₂_eq.symm).unique hH₂_prod
    rw [hu]
    have hF_eq : (∑' n : ℕ, a n x₀ * (1 / j₀) ^ n) = F j₀ := by
      refine tsum_congr fun n => ?_
      rw [one_div, inv_pow, div_eq_mul_inv]
    have hS1_eq : (1 - 1 / j₀) * (∑' n : ℕ, (n : ℝ) * a n x₀ * (1 / j₀) ^ (n - 1)) =
        (j₀ - 1) * (∑' n : ℕ, (n : ℝ) * (a n x₀ / j₀ ^ n)) := by
      rw [← tsum_mul_left, ← tsum_mul_left]
      refine tsum_congr fun n => ?_
      cases n with
      | zero => simp
      | succ n' =>
        simp only [Nat.add_sub_cancel, one_div, inv_pow, pow_succ]
        field_simp [hj0_pos.ne']
    rw [hF_eq, hS1_eq]
    ring
  have hH₁_eq : (fun j : ℝ => (1 - 1 / j) * F j) =ᶠ[𝓝 j₀]
      (fun j : ℝ => ∑' z : ℕ × ℕ, cCoeff z.1 z.2 * p₁ j ^ z.1 * q₁ j ^ z.2) := by
    filter_upwards [isOpen_Ioi.mem_nhds hj₀] with j hj
    have hj8 : 8 < j := hj
    have h1 : (0 : ℝ) ≤ 1 / j := by positivity
    have h2 : 1 / j ≤ 1 / 7 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have h3 : (0 : ℝ) ≤ 1 / (j + 2) := by positivity
    have h4 : 1 / (j + 2) ≤ 1 / 10 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have hF : F j = ∑' n : ℕ, a n (1 / (j + 2)) * (1 / j) ^ n := by
      refine tsum_congr fun n => ?_
      rw [one_div_pow, mul_one_div]
    rw [hF]
    exact one_sub_mul_G_eq_PQ_sum h1 h2 h3 h4
  have hH₁_at : HasDerivAt (fun j : ℝ => (1 - 1 / j) * F j)
      (α * (-F j₀ + (j₀ - 1) * (∑' n : ℕ, (n : ℝ) * (a n x₀ / j₀ ^ n)))) j₀ := by
    have := hH₁_deriv.congr_of_eventuallyEq hH₁_eq
    rwa [hderiv_rel, hH₂_unique] at this
  have hF_eq_near : F =ᶠ[𝓝 j₀] fun j : ℝ => (j / (j - 1)) * ((1 - 1 / j) * F j) := by
    filter_upwards [isOpen_Ioi.mem_nhds hj₀] with j hj
    have hj8 : 8 < j := hj
    field_simp [show j ≠ 0 by linarith, show j - 1 ≠ 0 by linarith]
  have hfactor : HasDerivAt (fun j : ℝ => j / (j - 1)) (-1 / (j₀ - 1) ^ 2) j₀ := by
    have h1 : HasDerivAt (fun j : ℝ => j) 1 j₀ := hasDerivAt_id j₀
    have h2 : HasDerivAt (fun j : ℝ => j - 1) 1 j₀ := (hasDerivAt_id j₀).sub_const 1
    refine (h1.div h2 hj0_sub).congr_deriv ?_
    field_simp [hj0_sub]
    ring
  have hfinal := (hfactor.mul hH₁_at).congr_of_eventuallyEq hF_eq_near
  refine hfinal.congr_deriv ?_
  unfold α x₀
  field_simp [hj0_pos.ne', hj0_sub, hj0_add1, hj0_add2]
  ring

end Mo492147R1H1Proof

theorem OMA.solution : OMA.R_mo_492147_R1.H1 :=
  Mo492147R1H1Proof.target_proof
