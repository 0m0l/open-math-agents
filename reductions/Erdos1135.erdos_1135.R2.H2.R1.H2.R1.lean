import OMAReductions.R_Erdos1135_erdos_1135_R2_H2_R1

/-! Separate the verified cycle range through eighteen minima from the remaining middle range. -/

-- Reduction Erdos1135.erdos_1135.R2.H2.R1.H2.R1 of step Erdos1135.erdos_1135.R2.H2.R1.H2
-- Credit: @Hiphex

namespace OMA.R_Erdos1135_erdos_1135_R2_H2_R1_H2_R1

open Finset Function

def H1 : Prop :=
  let T := fun v : ℕ => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2
  ∀ (n k : ℕ), 8192 < n → n % 4 = 3 → n % 3 ≠ 0 → 0 < k →
    (∀ i : ℕ, n ≤ T^[i] n) → Set.InjOn (fun i => T^[i] n) (Set.Iio k) →
    let s := ((range k).filter fun i => T^[i] n % 2 = 1).card
    let m := ((range k).filter fun i => T^[i] n % 2 = 0 ∧ T^[i + 1] n % 2 = 1).card
    200 ≤ s → 3 ^ s < 2 ^ k → (n - 2) * (2 ^ k) ^ 6 ≤ (n - 2 + 2 * s) * (3 ^ s) ^ 6 →
    2 ≤ m → m ≤ 18 → T^[k] n ≠ n

def H2 : Prop :=
  let T := fun v : ℕ => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2
  ∀ (n k : ℕ), 8192 < n → n % 4 = 3 → n % 3 ≠ 0 → 0 < k →
    (∀ i : ℕ, n ≤ T^[i] n) → Set.InjOn (fun i => T^[i] n) (Set.Iio k) →
    let s := ((range k).filter fun i => T^[i] n % 2 = 1).card
    let m := ((range k).filter fun i => T^[i] n % 2 = 0 ∧ T^[i + 1] n % 2 = 1).card
    200 ≤ s → 3 ^ s < 2 ^ k → (n - 2) * (2 ^ k) ^ 6 ≤ (n - 2 + 2 * s) * (3 ^ s) ^ 6 →
    19 ≤ m → m ≤ 91 → T^[k] n ≠ n

theorem main : H1 → H2 → OMA.R_Erdos1135_erdos_1135_R2_H2_R1.H2 := by
  intro small large n k hn hfour hthree hk hmin hinj s m hs hgap sixth hm hmax
  by_cases hsmall : m ≤ 18
  · exact small n k hn hfour hthree hk hmin hinj hs hgap sixth hm hsmall
  · exact large n k hn hfour hthree hk hmin hinj hs hgap sixth (by omega : 19 ≤ m) hmax

end OMA.R_Erdos1135_erdos_1135_R2_H2_R1_H2_R1
