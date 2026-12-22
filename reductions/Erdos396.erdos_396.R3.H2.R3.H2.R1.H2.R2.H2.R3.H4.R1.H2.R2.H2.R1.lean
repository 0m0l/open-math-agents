import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R3_H4_R1_H2_R2
import Mathlib

namespace OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R3_H4_R1_H2_R2_H2_R1

open Finset
open scoped BigOperators Classical

private theorem central_factorization_eq_carries {p m b : ℕ}
    (hp : p.Prime) (hb : Nat.log p (2 * m) < b) :
    (Nat.centralBinom m).factorization p =
      ((Ico 1 b).filter (fun j =>
        p ^ j ≤ m % p ^ j + m % p ^ j)).card := by
  rw [Nat.centralBinom_eq_two_mul_choose]
  simpa only [show 2 * m - m = m by omega] using
    (Nat.factorization_choose hp (show m ≤ 2 * m by omega) hb)

private theorem central_factorization_le_shift {p m i : ℕ}
    (hp : p.Prime) (hi : i < p) (hd : p ∣ m) :
    (Nat.centralBinom m).factorization p ≤
      (Nat.centralBinom (m + i)).factorization p := by
  let b := 2 * (m + i) + 1
  have hm : Nat.log p (2 * m) < b :=
    (Nat.log_le_self p (2 * m)).trans_lt (by dsimp [b]; omega)
  have hmi : Nat.log p (2 * (m + i)) < b :=
    (Nat.log_le_self p (2 * (m + i))).trans_lt (by dsimp [b]; omega)
  rw [central_factorization_eq_carries hp hm,
    central_factorization_eq_carries hp hmi]
  apply card_le_card
  intro j hj
  obtain ⟨hjI, hjcarry⟩ := mem_filter.mp hj
  have hj0 : j ≠ 0 := by
    have hj1 := (mem_Ico.mp hjI).1
    omega
  have hpow : p ∣ p ^ j := dvd_pow_self p hj0
  have hpowpos : 0 < p ^ j := pow_pos hp.pos _
  have hrem : p ∣ m % p ^ j := by
    obtain ⟨a, ha⟩ := hpow
    have hprod : p ∣ p ^ j * (m / p ^ j) :=
      ⟨a * (m / p ^ j), by rw [← Nat.mul_assoc, ← ha]⟩
    have hsub : m - p ^ j * (m / p ^ j) = m % p ^ j := by
      have h := Nat.mod_add_div m (p ^ j)
      omega
    exact hsub ▸ Nat.dvd_sub hd hprod
  have hlt := Nat.mod_lt m hpowpos
  have hgap : p ≤ p ^ j - m % p ^ j :=
    Nat.le_of_dvd (by omega) (Nat.dvd_sub hpow hrem)
  have hipow : i < p ^ j := hi.trans_le (Nat.le_of_dvd hpowpos hpow)
  have hsum : m % p ^ j + i < p ^ j := by omega
  have hshift : (m + i) % p ^ j = m % p ^ j + i := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt hipow, Nat.mod_eq_of_lt hsum]
  apply mem_filter.mpr
  refine ⟨hjI, ?_⟩
  rw [hshift]
  omega

private theorem block_sum_le {k n p B : ℕ} (hn : k < n) (hp : k < p)
    (hterm : ∀ i ≤ k, p ∣ n - i → (n - i).factorization p ≤ B) :
    ∑ i ∈ range (k + 1), (n - i).factorization p ≤ B := by
  have hzero (j : ℕ) (hd : ¬ p ∣ n - j) : (n - j).factorization p = 0 := by
    first
    | exact Nat.factorization_eq_zero_of_not_dvd hd
    | by_contra h
      apply hd
      first
      | exact Nat.dvd_of_factorization_pos (Nat.pos_of_ne_zero h)
      | exact Nat.dvd_of_factorization_pos h
  by_cases hex : ∃ i ∈ range (k + 1), p ∣ n - i
  · obtain ⟨i, hi, hdi⟩ := hex
    have hin := mem_range.mp hi
    have honly : ∀ j ∈ range (k + 1), j ≠ i →
        (n - j).factorization p = 0 := by
      intro j hj hji
      apply hzero
      intro hdj
      have hjn := mem_range.mp hj
      rcases lt_or_gt_of_ne hji with h | h
      · have hbound : p ≤ (n - j) - (n - i) :=
          Nat.le_of_dvd (by omega) (Nat.dvd_sub hdj hdi)
        omega
      · have hbound : p ≤ (n - i) - (n - j) :=
          Nat.le_of_dvd (by omega) (Nat.dvd_sub hdi hdj)
        omega
    rw [sum_eq_single_of_mem i hi honly]
    exact hterm i (by omega) hdi
  · have hz : (∑ i ∈ range (k + 1), (n - i).factorization p) = 0 := by
      apply sum_eq_zero
      intro j hj
      exact hzero j (fun hd => hex ⟨j, hj, hd⟩)
    rw [hz]
    exact Nat.zero_le B

def H1 : Prop :=
  ∀ k : ℕ, ∃ D : ℕ, 0 < D ∧
    ∀ r : ℕ, 0 < r → ∀ L : ℕ, ∃ X : ℕ, L ≤ X ∧
      X ≤ D * ((range X).filter (fun n =>
        k < n ∧ Nat.factorial (k + 1) ^ (k + 1) ∣ n + 1 ∧
          ∀ i p : ℕ, i ≤ k → p.Prime → k + 1 < p → p ∣ n - i →
            X < p ^ r →
            (n - i).factorization p ≤
              ((Ico 1 (2 * (n - i) + 1)).filter (fun j =>
                p ^ j ≤ (n - i) % p ^ j + (n - i) % p ^ j)).card)).card

def H2 : Prop :=
  ∀ A : ℕ, 0 < A → ∃ r : ℕ, 0 < r ∧ ∃ L : ℕ, ∀ X : ℕ, L ≤ X →
    A * ((range X).filter (fun m =>
      ∃ p : ℕ, p.Prime ∧ p ^ r ≤ X ∧
        (Nat.centralBinom m).factorization p < m.factorization p)).card < X

theorem main : H1 → H2 →
    OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R3_H4_R1_H2_R2.H2 := by
  classical
  intro h1 h2 k
  obtain ⟨D, hD, hlarge⟩ := h1 k
  obtain ⟨r, hr, L, hsmall⟩ := h2 (D * (k + 1)) (by positivity)
  obtain ⟨X, hX, hgoodCount⟩ := hlarge r hr L
  let good := (range X).filter (fun n =>
    k < n ∧ Nat.factorial (k + 1) ^ (k + 1) ∣ n + 1 ∧
      ∀ i p : ℕ, i ≤ k → p.Prime → k + 1 < p → p ∣ n - i →
        X < p ^ r →
        (n - i).factorization p ≤
          ((Ico 1 (2 * (n - i) + 1)).filter (fun j =>
            p ^ j ≤ (n - i) % p ^ j + (n - i) % p ^ j)).card)
  let exceptional := (range X).filter (fun m =>
    ∃ p : ℕ, p.Prime ∧ p ^ r ≤ X ∧
      (Nat.centralBinom m).factorization p < m.factorization p)
  let bad := (range (k + 1)).biUnion (fun i => exceptional.image (fun m => m + i))
  have hcount : bad.card ≤ (k + 1) * exceptional.card := by
    calc
      bad.card ≤ ∑ i ∈ range (k + 1), (exceptional.image (fun m => m + i)).card :=
        card_biUnion_le
      _ ≤ ∑ _i ∈ range (k + 1), exceptional.card :=
        sum_le_sum (fun _ _ => card_image_le)
      _ = (k + 1) * exceptional.card := by simp [nsmul_eq_mul]
  have hscaled : D * bad.card < D * good.card := by
    calc
      D * bad.card ≤ D * ((k + 1) * exceptional.card) := Nat.mul_le_mul_left D hcount
      _ = (D * (k + 1)) * exceptional.card := by rw [Nat.mul_assoc]
      _ < X := hsmall X hX
      _ ≤ D * good.card := hgoodCount
  have hcard : bad.card < good.card := lt_of_not_ge (fun h =>
    (not_lt_of_ge (Nat.mul_le_mul_left D h)) hscaled)
  have hwitness : ∃ n ∈ good, n ∉ bad := by
    by_contra h
    apply (not_le_of_gt hcard)
    apply card_le_card
    intro n hn
    by_contra hnBad
    exact h ⟨n, hn, hnBad⟩
  obtain ⟨n, hng, hnb⟩ := hwitness
  simp only [good, mem_filter, mem_range] at hng
  obtain ⟨hnX, hkn, ⟨t, ht⟩, hnLarge⟩ := hng
  refine ⟨t, n, by simpa only [Nat.mul_comm] using ht, hkn, ?_⟩
  intro p hp hkp _hpn
  apply block_sum_le hkn (show k < p by omega)
  intro i hi hdiv
  have hlocal :
      (n - i).factorization p ≤ (Nat.centralBinom (n - i)).factorization p := by
    by_cases hpx : X < p ^ r
    · have hb : Nat.log p (2 * (n - i)) < 2 * (n - i) + 1 :=
        (Nat.log_le_self p (2 * (n - i))).trans_lt (by omega)
      rw [central_factorization_eq_carries hp hb]
      exact hnLarge i p hi hp hkp hdiv hpx
    · apply le_of_not_gt
      intro hfail
      apply hnb
      change n ∈ (range (k + 1)).biUnion (fun j => exceptional.image (fun m => m + j))
      apply mem_biUnion.mpr
      refine ⟨i, mem_range.mpr (by omega), mem_image.mpr ?_⟩
      refine ⟨n - i, ?_, Nat.sub_add_cancel (show i ≤ n by omega)⟩
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), p, hp, le_of_not_gt hpx, hfail⟩
  refine hlocal.trans ?_
  simpa only [Nat.sub_add_cancel (show i ≤ n by omega)] using
    (central_factorization_le_shift (m := n - i) hp (show i < p by omega) hdiv)

end OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R3_H4_R1_H2_R2_H2_R1
