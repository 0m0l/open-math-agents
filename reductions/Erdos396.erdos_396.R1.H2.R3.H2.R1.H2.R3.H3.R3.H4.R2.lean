import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R3_H3_R3

/-!
A reduction using digit counts on a factorial progression.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R3_H3_R3_H4_R2

open Finset
open scoped BigOperators

def H1 : Prop := by
  classical
  exact
    ∀ k : ℕ, 17 ≤ k → ∃ A : ℕ, 0 < A ∧
      ∀ R B T₀ : ℕ, 2 ≤ R → k + 1 ≤ B →
        ∃ T : ℕ, T₀ ≤ T ∧
          T / A < ((range T).filter fun t =>
            let n := B.factorial ^ ((k + 1) * (k + 1) + 1) * (t + k + 2) - 1
            ∀ p i : ℕ, p.Prime → B < p → i ≤ k → p ∣ n - i →
              2 * n < p ^ R → ∃ r : ℕ, p ≤ 2 * (n / p ^ r % p)).card

def H2 : Prop := by
  classical
  exact
    ∀ k A : ℕ, 17 ≤ k → 0 < A →
      ∃ R B T₀ : ℕ, 2 ≤ R ∧ k + 1 ≤ B ∧
        ∀ T : ℕ, T₀ ≤ T →
          ((range T).filter fun t =>
            let n := B.factorial ^ ((k + 1) * (k + 1) + 1) * (t + k + 2) - 1
            ∃ p i : ℕ, p.Prime ∧ B < p ∧ i ≤ k ∧
              (p ^ 2 ∣ n - i ∨
                (p ∣ n - i ∧ p ^ R ≤ 2 * n ∧
                  ¬ ∃ r : ℕ, p ≤ 2 * (n / p ^ r % p)))).card ≤ T / A

theorem main : H1 → H2 →
    OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R3_H3_R3.H4 := by
  classical
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  unfold OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R3_H3_R3.H4
  intro _ _ _ _ _ k hk

  have digitCarry (n p r : ℕ) (hdigit : p ≤ 2 * (n / p ^ r % p)) :
      p ^ (r + 1) ≤ 2 * (n % p ^ (r + 1)) := by
    let q := p ^ r
    have hdiv : n / q / p = n / (q * p) := by
      rw [Nat.div_div_eq_div_mul]
    have hsplit :
        q * (n / q % p) + (q * p) * (n / (q * p)) = q * (n / q) := calc
      _ = q * (n / q % p) + (q * p) * (n / q / p) := by rw [hdiv]
      _ = q * (n / q % p + p * (n / q / p)) := by
        rw [Nat.mul_add, Nat.mul_assoc]
      _ = _ := congrArg (fun d : ℕ => q * d) (Nat.mod_add_div (n / q) p)
    have hrem : n % (q * p) = n % q + q * (n / q % p) := by
      have hcancel :
          n % (q * p) + (q * p) * (n / (q * p)) =
            (n % q + q * (n / q % p)) + (q * p) * (n / (q * p)) := calc
        _ = n := Nat.mod_add_div _ _
        _ = n % q + q * (n / q) := (Nat.mod_add_div _ _).symm
        _ = _ := by rw [← hsplit, Nat.add_assoc]
      exact Nat.add_right_cancel hcancel
    calc
      p ^ (r + 1) = q * p := pow_succ p r
      _ ≤ q * (2 * (n / q % p)) := Nat.mul_le_mul_left q hdigit
      _ = 2 * (q * (n / q % p)) := by ac_rfl
      _ ≤ 2 * (n % (q * p)) := by
        rw [hrem]
        exact Nat.mul_le_mul_left 2 (le_add_of_nonneg_left (Nat.zero_le _))
      _ = 2 * (n % p ^ (r + 1)) := by rw [pow_succ]

  obtain ⟨A, hA, hgood⟩ := h1 k hk
  obtain ⟨R, B, T₀, hR, hB, hbad⟩ := h2 k A hk hA
  obtain ⟨T, hT, hgoodT⟩ := hgood R B T₀ hR hB

  let L : ℕ := (k + 1) * (k + 1) + 1
  let M : ℕ := B.factorial ^ L
  let value (t : ℕ) : ℕ := M * (t + k + 2) - 1
  let good := (range T).filter fun t =>
    ∀ p i : ℕ, p.Prime → B < p → i ≤ k → p ∣ value t - i →
      2 * value t < p ^ R → ∃ r : ℕ, p ≤ 2 * (value t / p ^ r % p)
  let bad := (range T).filter fun t =>
    ∃ p i : ℕ, p.Prime ∧ B < p ∧ i ≤ k ∧
      (p ^ 2 ∣ value t - i ∨
        (p ∣ value t - i ∧ p ^ R ≤ 2 * value t ∧
          ¬ ∃ r : ℕ, p ≤ 2 * (value t / p ^ r % p)))

  have hgoodCard : T / A < good.card := hgoodT
  have hbadCard : bad.card ≤ T / A := hbad T hT
  have ht : ∃ t ∈ good, t ∉ bad := by
    by_contra h
    have hsub : good ⊆ bad := by
      intro t ht
      by_contra htb
      exact h ⟨t, ht, htb⟩
    have hcard := Finset.card_le_card hsub
    omega
  obtain ⟨t, htGood, htBad⟩ := ht

  let n := value t
  have htRange : t ∈ range T := (Finset.mem_filter.mp htGood).1
  have htDigit :
      ∀ p i : ℕ, p.Prime → B < p → i ≤ k → p ∣ n - i →
        2 * n < p ^ R → ∃ r : ℕ, p ≤ 2 * (n / p ^ r % p) :=
    (Finset.mem_filter.mp htGood).2
  have htExclusion :
      ¬ ∃ p i : ℕ, p.Prime ∧ B < p ∧ i ≤ k ∧
        (p ^ 2 ∣ n - i ∨
          (p ∣ n - i ∧ p ^ R ≤ 2 * n ∧
            ¬ ∃ r : ℕ, p ≤ 2 * (n / p ^ r % p))) := by
    intro h
    exact htBad (Finset.mem_filter.mpr ⟨htRange, h⟩)

  have hM : 0 < M := pow_pos (Nat.factorial_pos B) L
  have hMone : 1 ≤ M := by omega
  have hproduct : t + k + 2 ≤ M * (t + k + 2) := by
    simpa only [one_mul] using Nat.mul_le_mul_right (t + k + 2) hMone
  have hn : k < n := by
    change k < M * (t + k + 2) - 1
    omega
  have hnAdd : n + 1 = M * (t + k + 2) := by
    change M * (t + k + 2) - 1 + 1 = M * (t + k + 2)
    omega

  have powDvd (p a b : ℕ) (hab : a ≤ b) : p ^ a ∣ p ^ b := by
    have he : a + (b - a) = b := by omega
    refine ⟨p ^ (b - a), ?_⟩
    rw [← pow_add, he]
  have ltPow (p : ℕ) (hp : 2 ≤ p) (j : ℕ) : j < p ^ j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ]
      have hmul := Nat.mul_le_mul_left (p ^ j) hp
      omega
  have valLt (p m e : ℕ) (hp : p.Prime) (hm : 0 < m)
      (he : ¬ p ^ e ∣ m) : padicValNat p m < e := by
    letI : Fact p.Prime := ⟨hp⟩
    have hm₀ : m ≠ 0 := by omega
    have hd : p ^ padicValNat p m ∣ m := by
      first
      | exact pow_padicValNat_dvd
      | exact pow_padicValNat_dvd p m
      | exact?
    by_contra h
    have hle : e ≤ padicValNat p m := by omega
    exact he (dvd_trans (powDvd p e _ hle) hd)

  let carries (p : ℕ) :=
    (Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)
  have carryMem (p j : ℕ) (hp : p.Prime) (hj : 0 < j)
      (hc : p ^ j ≤ 2 * (n % p ^ j)) : j ∈ carries p := by
    have hjp := ltPow p hp.two_le j
    have hr := Nat.mod_le n (p ^ j)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr (by omega), hc⟩

  have smallDvd (p j : ℕ) (hp : p.Prime) (hpB : p ≤ B) (hj : j ≤ L) :
      p ^ j ∣ n + 1 := by
    obtain ⟨d, hd⟩ := Nat.dvd_factorial hp.pos hpB
    have hpow : p ^ L ∣ M := by
      refine ⟨d ^ L, ?_⟩
      change B.factorial ^ L = p ^ L * d ^ L
      rw [hd, mul_pow]
    rw [hnAdd]
    exact dvd_trans (powDvd p j L hj)
      (dvd_trans hpow ⟨t + k + 2, rfl⟩)

  have smallCarries (p : ℕ) (hp : p.Prime) (hpB : p ≤ B) :
      L ≤ (carries p).card := by
    have hs : Icc 1 L ⊆ carries p := by
      intro j hj
      obtain ⟨hj₁, hjL⟩ := Finset.mem_Icc.mp hj
      have hone : 1 < p ^ j := lt_of_le_of_lt hj₁ (ltPow p hp.two_le j)
      have hr : n % p ^ j < p ^ j := Nat.mod_lt _ (pow_pos hp.pos _)
      have hz : (n + 1) % p ^ j = 0 :=
        Nat.mod_eq_zero_of_dvd (smallDvd p j hp hpB hjL)
      have hwrapped : (n % p ^ j + 1) % p ^ j = 0 := calc
        _ = (n % p ^ j + 1 % p ^ j) % p ^ j :=
          congrArg (fun a : ℕ => (n % p ^ j + a) % p ^ j)
            (Nat.mod_eq_of_lt hone).symm
        _ = (n + 1) % p ^ j := (Nat.add_mod n 1 (p ^ j)).symm
        _ = 0 := hz
      have he : n % p ^ j + 1 = p ^ j := by
        apply le_antisymm (Nat.succ_le_of_lt hr)
        apply le_of_not_gt
        intro hlt
        exact Nat.succ_ne_zero _ ((Nat.mod_eq_of_lt hlt).symm.trans hwrapped)
      have hpos : 1 ≤ n % p ^ j :=
        Nat.le_of_lt_succ (lt_of_lt_of_eq hone he.symm)
      apply carryMem p j hp hj₁
      calc
        p ^ j = n % p ^ j + 1 := he.symm
        _ ≤ n % p ^ j + n % p ^ j := Nat.add_le_add_left hpos _
        _ = 2 * (n % p ^ j) := (two_mul _).symm
    simpa [Nat.card_Icc] using Finset.card_le_card hs

  have hL : k + 2 ≤ L := by
    have hk₁ : 1 ≤ k + 1 := by omega
    have hmul : k + 1 ≤ (k + 1) * (k + 1) := by
      simpa only [mul_one] using Nat.mul_le_mul_left (k + 1) hk₁
    change k + 2 ≤ (k + 1) * (k + 1) + 1
    omega
  have smallVal (p : ℕ) (hp : p.Prime) (hpB : p ≤ B) (i : ℕ) (hi : i ≤ k) :
      padicValNat p (n - i) ≤ k + 1 := by
    have hno : ¬ p ^ (k + 2) ∣ n - i := by
      intro hd
      have hdiff : (n + 1) - (n - i) = i + 1 := by omega
      have hsub := Nat.dvd_sub (smallDvd p (k + 2) hp hpB hL) hd
      rw [hdiff] at hsub
      have hle := Nat.le_of_dvd (show 0 < i + 1 from by omega) hsub
      have hlt := ltPow p hp.two_le (k + 2)
      omega
    have hv := valLt p (n - i) (k + 2) hp (by omega) hno
    omega

  refine ⟨n, hn, ?_, ?_⟩
  · intro p hp hpk
    have hpB : p ≤ B := by omega
    have hsum : (∑ i ∈ range (k + 1), padicValNat p (n - i)) ≤ L := calc
      _ ≤ ∑ _i ∈ range (k + 1), (k + 1) := by
        apply Finset.sum_le_sum
        intro i hi
        have hir := Finset.mem_range.mp hi
        exact smallVal p hp hpB i (by omega)
      _ ≤ L := by
        have he : (∑ _i ∈ range (k + 1), (k + 1)) = (k + 1) * (k + 1) := by
          simp [Finset.sum_const]
        rw [he]
        exact Nat.le_succ _
    exact hsum.trans (smallCarries p hp hpB)
  · intro p hp _ i hi hd
    change padicValNat p (n - i) ≤ (carries p).card
    by_cases hpB : p ≤ B
    · have hv := smallVal p hp hpB i hi
      have hvL : padicValNat p (n - i) ≤ L := by omega
      exact hvL.trans (smallCarries p hp hpB)
    · have hBp : B < p := by omega
      have hsq : ¬ p ^ 2 ∣ n - i := by
        intro hs
        exact htExclusion ⟨p, i, hp, hBp, hi, Or.inl hs⟩
      have hv := valLt p (n - i) 2 hp (by omega) hsq
      have hc : ∃ r : ℕ, p ≤ 2 * (n / p ^ r % p) := by
        by_cases hlarge : 2 * n < p ^ R
        · exact htDigit p i hp hBp hi hd hlarge
        · by_contra hnone
          exact htExclusion ⟨p, i, hp, hBp, hi, Or.inr ⟨hd, by omega, hnone⟩⟩
      obtain ⟨r, hr⟩ := hc
      have hcard : 0 < (carries p).card :=
        Finset.card_pos.mpr ⟨r + 1, carryMem p (r + 1) hp (Nat.succ_pos r)
          (digitCarry n p r hr)⟩
      omega

end OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R3_H3_R3_H4_R2
