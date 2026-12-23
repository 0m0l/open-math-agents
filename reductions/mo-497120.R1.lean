import OMAStatements.S_mo_497120

/-!
Congruences for Domb numbers twisted by Lucas sequences — R1 Reduction

Source: https://mathoverflow.net/questions/497120
Credit: @jarrettbranch

This reduction establishes unconditional algebraic, combinatorial, and Legendre-Jacobi foundations
for Domb numbers `D_n` and the Pell-Lucas pair `(u_n, v_n)`, resolves all primes `3 < p ≤ 13`
(`p = 5, 7, 11, 13`, including the ramified prime `p = 13`) unconditionally, and splits the
unramified regime `17 ≤ p` into the `u`-twisted and `v`-twisted supercongruences:
1. Pell-Lucas discriminant and Domb divisibility foundations:
   - `lucas_step` and `lucas_v_from_u`: `2 * u (n + 1) = 11 * u n + v n`,
     `2 * v (n + 1) = 117 * u n + 11 * v n`, and `v (n + 1) = 2 * u (n + 2) - 11 * u (n + 1)`.
   - `pell_lucas_norm`: `v n ^ 2 - 117 * u n ^ 2 = 4` (`117 = 3^2 * 13`) for all `n : ℕ`.
   - `domb_pos`, `even_centralBinom_of_pos`, and `four_dvd_domb`: `0 < D n` for all `n : ℕ`, and
     `4 ∣ D n` for all `1 ≤ n`.
2. Unramified Jacobi symbol factorization (`17 ≤ p`):
   - `jacobiSym_39`: `jacobiSym n 39 = jacobiSym n 3 * jacobiSym n 13`.
   - `jacobiSym_three_mem`, `jacobiSym_thirteen_mem`, and `jacobiSym_39_eq_neg_one_iff`:
     for primes `17 ≤ p`, `jacobiSym p 3 ∈ {-1, 1}`, `jacobiSym p 13 ∈ {-1, 1}`, and
     `jacobiSym p 39 = -1 ↔ jacobiSym p 3 = - jacobiSym p 13`.
3. Complete unconditional verification for all primes `3 < p ≤ 13` (`sun_five`, `sun_seven`,
   `sun_eleven`, `sun_thirteen`), eliminating the ramified prime `p = 13`.
4. Two-way unramified (`17 ≤ p`) decomposition:
   - `H1`: `u`-twisted modulo-`p²` and modulo-`p³` Domb-Lucas supercongruences (`17 ≤ p`).
   - `H2`: `v`-twisted modulo-`p²` Domb-Lucas supercongruence (`17 ≤ p`,
     `jacobiSym p 3 = - jacobiSym p 13`).
-/

namespace OMA.R_mo_497120_R1

open OMA.S_mo_497120

private lemma lucas_step_pair (n : ℕ) :
    (2 * u (n + 1) = 11 * u n + v n ∧ 2 * v (n + 1) = 117 * u n + 11 * v n) ∧
      (2 * u (n + 2) = 11 * u (n + 1) + v (n + 1) ∧
        2 * v (n + 2) = 117 * u (n + 1) + 11 * v (n + 1)) := by
  induction n with
  | zero => decide
  | succ m ih =>
    refine ⟨ih.2, ?_, ?_⟩
    · have hu : u (m + 3) = 11 * u (m + 2) - u (m + 1) := rfl
      have hv : v (m + 2) = 11 * v (m + 1) - v m := rfl
      have hu2 : u (m + 2) = 11 * u (m + 1) - u m := rfl
      linarith [ih.1.1, ih.2.1, hu, hv, hu2]
    · have hv3 : v (m + 3) = 11 * v (m + 2) - v (m + 1) := rfl
      have hu2 : u (m + 2) = 11 * u (m + 1) - u m := rfl
      have hv2 : v (m + 2) = 11 * v (m + 1) - v m := rfl
      linarith [ih.1.2, ih.2.2, hv3, hu2, hv2]

private lemma lucas_step (n : ℕ) :
    2 * u (n + 1) = 11 * u n + v n ∧ 2 * v (n + 1) = 117 * u n + 11 * v n :=
  (lucas_step_pair n).1

private lemma lucas_v_from_u (n : ℕ) :
    v (n + 1) = 2 * u (n + 2) - 11 * u (n + 1) := by
  linarith [(lucas_step (n + 1)).1]

private lemma pell_lucas_norm (n : ℕ) :
    v n ^ 2 - 117 * u n ^ 2 = 4 := by
  induction n with
  | zero => decide
  | succ m ih =>
    rcases lucas_step m with ⟨hu, hv⟩
    have hmul4 : 4 * (v (m + 1) ^ 2 - 117 * u (m + 1) ^ 2) =
        4 * (v m ^ 2 - 117 * u m ^ 2) := by
      calc 4 * (v (m + 1) ^ 2 - 117 * u (m + 1) ^ 2)
          = (2 * v (m + 1)) ^ 2 - 117 * (2 * u (m + 1)) ^ 2 := by ring
        _ = (117 * u m + 11 * v m) ^ 2 - 117 * (11 * u m + v m) ^ 2 := by rw [hu, hv]
        _ = 4 * (v m ^ 2 - 117 * u m ^ 2) := by ring
    linarith

private lemma domb_pos (n : ℕ) : 0 < D n := by
  unfold D
  have h0_mem : (0 : ℕ) ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.succ_pos n)
  have h0_pos : (0 : ℤ) <
      (((n.choose 0) ^ 2 * (2 * 0).choose 0 * (2 * (n - 0)).choose (n - 0) : ℕ) : ℤ) := by
    have hc_pos : 0 < (2 * n).choose n := Nat.choose_pos (by omega)
    simpa using hc_pos
  have hle : (((n.choose 0) ^ 2 * (2 * 0).choose 0 * (2 * (n - 0)).choose (n - 0) : ℕ) : ℤ) ≤
      ∑ k ∈ Finset.range (n + 1),
        (((n.choose k) ^ 2 * (2 * k).choose k * (2 * (n - k)).choose (n - k) : ℕ) : ℤ) :=
    Finset.single_le_sum
      (f := fun k => (((n.choose k) ^ 2 * (2 * k).choose k * (2 * (n - k)).choose (n - k) : ℕ) : ℤ))
      (fun _ _ => Nat.cast_nonneg _) h0_mem
  linarith

private lemma even_centralBinom_of_pos {m : ℕ} (hm : 1 ≤ m) :
    2 ∣ (2 * m).choose m := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨r, rfl⟩
  have h2r : 2 * (r + 1) = (2 * r + 1) + 1 := by omega
  rw [h2r, Nat.choose_succ_succ (2 * r + 1) r]
  have hsymm : (2 * r + 1).choose (r + 1) = (2 * r + 1).choose r := by
    have hsub : 2 * r + 1 - r = r + 1 := by omega
    rw [← hsub]
    exact Nat.choose_symm (by omega : r ≤ 2 * r + 1)
  rw [hsymm]
  exact ⟨(2 * r + 1).choose r, by ring⟩

private lemma four_dvd_domb {n : ℕ} (hn : 1 ≤ n) : (4 : ℤ) ∣ D n := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨m, rfl⟩
  unfold D
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  have hend0 : (((m + 1).choose 0) ^ 2 * (2 * 0).choose 0 *
      (2 * (m + 1 - 0)).choose (m + 1 - 0)) = (2 * (m + 1)).choose (m + 1) := by simp
  have hend1 : (((m + 1).choose (m + 1)) ^ 2 * (2 * (m + 1)).choose (m + 1) *
      (2 * (m + 1 - (m + 1))).choose (m + 1 - (m + 1))) = (2 * (m + 1)).choose (m + 1) := by simp
  rw [hend0, hend1]
  have hrearrange : (∑ x ∈ Finset.range m,
        ((((m + 1).choose (x + 1)) ^ 2 * (2 * (x + 1)).choose (x + 1) *
          (2 * (m + 1 - (x + 1))).choose (m + 1 - (x + 1)) : ℕ) : ℤ)) +
      (((2 * (m + 1)).choose (m + 1) : ℕ) : ℤ) +
      (((2 * (m + 1)).choose (m + 1) : ℕ) : ℤ) =
      (∑ x ∈ Finset.range m,
        ((((m + 1).choose (x + 1)) ^ 2 * (2 * (x + 1)).choose (x + 1) *
          (2 * (m + 1 - (x + 1))).choose (m + 1 - (x + 1)) : ℕ) : ℤ)) +
      2 * (((2 * (m + 1)).choose (m + 1) : ℕ) : ℤ) := by ring
  rw [hrearrange]
  apply dvd_add
  · refine Finset.dvd_sum (fun x hx => ?_)
    have hx_lt : x < m := Finset.mem_range.mp hx
    rcases even_centralBinom_of_pos (Nat.succ_pos x) with ⟨a, ha⟩
    rcases even_centralBinom_of_pos (by omega : 1 ≤ m + 1 - (x + 1)) with ⟨b, hb⟩
    refine ⟨(((m + 1).choose (x + 1)) ^ 2 * a * b : ℕ), ?_⟩
    rw [ha, hb]
    push_cast
    ring
  · rcases even_centralBinom_of_pos (Nat.succ_pos m) with ⟨c, hc⟩
    refine ⟨(c : ℤ), ?_⟩
    rw [hc]
    push_cast
    ring

private lemma jacobiSym_39 (n : ℤ) :
    jacobiSym n 39 = jacobiSym n 3 * jacobiSym n 13 := by
  have h39 : (39 : ℕ) = 3 * 13 := by decide
  rw [h39]
  exact jacobiSym.mul_right' n (by decide) (by decide)

private lemma jacobiSym_prime_odd_dichotomy {p q : ℕ} (hp : p.Prime) (hq_pos : 1 ≤ q)
    (hgt : q < p) :
    jacobiSym p q = 1 ∨ jacobiSym p q = -1 := by
  have hne0 : jacobiSym p q ≠ 0 := by
    intro h0
    have hngcd := (jacobiSym.eq_zero_iff.mp h0).2
    have hnot_dvd : ¬ (p ∣ q) := by
      intro hdvd
      have hle : p ≤ q := Nat.le_of_dvd hq_pos hdvd
      omega
    have hcop : Nat.Coprime p q := hp.coprime_iff_not_dvd.mpr hnot_dvd
    exact hngcd hcop
  rcases jacobiSym.trichotomy p q with h0 | h1 | hm1
  · exact absurd h0 hne0
  · exact Or.inl h1
  · exact Or.inr hm1

private lemma jacobiSym_three_mem {p : ℕ} (hp : p.Prime) (hp17 : 17 ≤ p) :
    jacobiSym p 3 = 1 ∨ jacobiSym p 3 = -1 :=
  jacobiSym_prime_odd_dichotomy hp (by decide) (by omega)

private lemma jacobiSym_thirteen_mem {p : ℕ} (hp : p.Prime) (hp17 : 17 ≤ p) :
    jacobiSym p 13 = 1 ∨ jacobiSym p 13 = -1 :=
  jacobiSym_prime_odd_dichotomy hp (by decide) (by omega)

private lemma jacobiSym_39_eq_neg_one_iff {p : ℕ} (hp : p.Prime) (hp17 : 17 ≤ p) :
    jacobiSym p 39 = -1 ↔ jacobiSym p 3 = - jacobiSym p 13 := by
  rw [jacobiSym_39]
  rcases jacobiSym_three_mem hp hp17 with h3 | h3 <;>
    rcases jacobiSym_thirteen_mem hp hp17 with h13 | h13 <;>
    rw [h3, h13] <;> omega

private lemma sun_five :
    ((jacobiSym 5 3 = 1 ∨ jacobiSym 5 13 = 1) →
      (5 : ℤ) ^ 2 ∣ ∑ k ∈ Finset.range 5, D k * u k) ∧
    (jacobiSym 5 3 = 1 → jacobiSym 5 13 = 1 →
      (5 : ℤ) ^ 3 ∣ ∑ k ∈ Finset.range 5, D k * u k) ∧
    (jacobiSym 5 39 = -1 → (5 : ℤ) ^ 2 ∣ ∑ k ∈ Finset.range 5, D k * v k) := by
  have hj3 : jacobiSym 5 3 = -1 := by norm_num
  have hj13 : jacobiSym 5 13 = -1 := by norm_num
  have hj39 : jacobiSym 5 39 = 1 := by norm_num
  rw [hj3, hj13, hj39]
  decide

private lemma sun_seven :
    ((jacobiSym 7 3 = 1 ∨ jacobiSym 7 13 = 1) →
      (7 : ℤ) ^ 2 ∣ ∑ k ∈ Finset.range 7, D k * u k) ∧
    (jacobiSym 7 3 = 1 → jacobiSym 7 13 = 1 →
      (7 : ℤ) ^ 3 ∣ ∑ k ∈ Finset.range 7, D k * u k) ∧
    (jacobiSym 7 39 = -1 → (7 : ℤ) ^ 2 ∣ ∑ k ∈ Finset.range 7, D k * v k) := by
  have hj13 : jacobiSym 7 13 = -1 := by norm_num
  have hdu : (7 : ℤ) ^ 2 ∣ ∑ k ∈ Finset.range 7, D k * u k := by decide
  have hdv : (7 : ℤ) ^ 2 ∣ ∑ k ∈ Finset.range 7, D k * v k := by decide
  refine ⟨fun _ => hdu, fun _ h13 => ?_, fun _ => hdv⟩
  rw [hj13] at h13
  exact absurd h13 (by decide)

private lemma sun_eleven :
    ((jacobiSym 11 3 = 1 ∨ jacobiSym 11 13 = 1) →
      (11 : ℤ) ^ 2 ∣ ∑ k ∈ Finset.range 11, D k * u k) ∧
    (jacobiSym 11 3 = 1 → jacobiSym 11 13 = 1 →
      (11 : ℤ) ^ 3 ∣ ∑ k ∈ Finset.range 11, D k * u k) ∧
    (jacobiSym 11 39 = -1 → (11 : ℤ) ^ 2 ∣ ∑ k ∈ Finset.range 11, D k * v k) := by
  have hj3 : jacobiSym 11 3 = -1 := by norm_num
  have hj13 : jacobiSym 11 13 = -1 := by norm_num
  have hj39 : jacobiSym 11 39 = 1 := by norm_num
  rw [hj3, hj13, hj39]
  decide

private lemma sun_thirteen :
    ((jacobiSym 13 3 = 1 ∨ jacobiSym 13 13 = 1) →
      (13 : ℤ) ^ 2 ∣ ∑ k ∈ Finset.range 13, D k * u k) ∧
    (jacobiSym 13 3 = 1 → jacobiSym 13 13 = 1 →
      (13 : ℤ) ^ 3 ∣ ∑ k ∈ Finset.range 13, D k * u k) ∧
    (jacobiSym 13 39 = -1 → (13 : ℤ) ^ 2 ∣ ∑ k ∈ Finset.range 13, D k * v k) := by
  have hj13 : jacobiSym 13 13 = 0 := by norm_num
  have hj39 : jacobiSym 13 39 = 0 := by norm_num
  have hdu : (13 : ℤ) ^ 2 ∣ ∑ k ∈ Finset.range 13, D k * u k := by decide
  refine ⟨fun _ => hdu, fun _ h13 => ?_, fun h39 => ?_⟩
  · rw [hj13] at h13
    exact absurd h13 (by decide)
  · rw [hj39] at h39
    exact absurd h39 (by decide)

/-- Z.-W. Sun's `u`-twisted Domb-Lucas modulo-`p²` and modulo-`p³` supercongruences for unramified
primes `17 ≤ p`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 17 ≤ p →
    (((jacobiSym p 3 = 1 ∨ jacobiSym p 13 = 1) →
        (p : ℤ) ^ 2 ∣ ∑ k ∈ Finset.range p, OMA.S_mo_497120.D k * OMA.S_mo_497120.u k) ∧
     (jacobiSym p 3 = 1 → jacobiSym p 13 = 1 →
        (p : ℤ) ^ 3 ∣ ∑ k ∈ Finset.range p, OMA.S_mo_497120.D k * OMA.S_mo_497120.u k))

/-- Z.-W. Sun's `v`-twisted Domb-Lucas modulo-`p²` supercongruence for unramified primes `17 ≤ p`
with opposite Legendre symbols `jacobiSym p 3 = - jacobiSym p 13`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 17 ≤ p → jacobiSym p 3 = - jacobiSym p 13 →
    (p : ℤ) ^ 2 ∣ ∑ k ∈ Finset.range p, OMA.S_mo_497120.D k * OMA.S_mo_497120.v k

theorem main :
    H1 → H2 → type_of% @OMA.S_mo_497120.main := by
  intro h1 h2 p hp hp3
  by_cases hp17 : 17 ≤ p
  · rcases h1 p hp hp17 with ⟨hu2, hu3⟩
    refine ⟨hu2, hu3, fun hj39 => ?_⟩
    exact h2 p hp hp17 ((jacobiSym_39_eq_neg_one_iff hp hp17).mp hj39)
  · have hp_le16 : p ≤ 16 := by omega
    interval_cases p
    · exact absurd hp (by decide)
    · exact sun_five
    · exact absurd hp (by decide)
    · exact sun_seven
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
    · exact sun_eleven
    · exact absurd hp (by decide)
    · exact sun_thirteen
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)

end OMA.R_mo_497120_R1
