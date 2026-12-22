import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R2_H3_R2_H4_R1

namespace OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R2_H3_R2_H4_R1_H2_R2

open Finset
open scoped BigOperators

def H1 : Prop := by
  classical
  exact
    ∀ k : ℕ, 17 ≤ k →
      ∃ T : ℕ, ∀ t ≥ T, ∃ Y : ℕ, ∀ X ≥ Y,
        let b := t ^ 2
        let A := (Ico X (2 * X)).filter
          (fun n => k < n ∧ b.factorial ^ 2 ∣ n + 1)
        t * (A.filter fun n =>
          ∃ p i : ℕ, p.Prime ∧ b < p ∧ i ≤ k ∧ p ∣ n - i ∧
            (p ^ 2 ∣ n - i ∨
              (p ^ b ≤ X ∧ ∀ j ∈ Icc 1 (Nat.log p X / 2),
                2 * (n % p ^ j) < p ^ j))).card ≤ A.card

def H2 : Prop := by
  classical
  exact
    ∀ k : ℕ, 17 ≤ k → ∀ T : ℕ,
      ∃ t ≥ T, ∀ Y : ℕ, ∃ X ≥ Y,
        let b := t ^ 2
        let A := (Ico X (2 * X)).filter
          (fun n => k < n ∧ b.factorial ^ 2 ∣ n + 1)
        A.card < t * (A.filter fun n =>
          ∀ p i m : ℕ, p.Prime → b < p → X < p ^ b → i ≤ k →
            n = p * m + i → ∃ a : ℕ, p ^ a ≤ 2 * (m % p ^ a)).card

theorem main : H1 → H2 →
    OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R2_H3_R2_H4_R1.H2 := by
  classical
  intro h1 h2 _q1 q2 q3 _q4 _q5 k hk
  have pow_dvd_factor {p m e : ℕ} (hp : p.Prime) (hm : m ≠ 0) :
      p ^ e ∣ m ↔ e ≤ m.factorization p := by
    first
    | exact hp.pow_dvd_iff_le_factorization hm
    | exact?

  have factorial_power (p : ℕ) (hp : p.Prime) (m : ℕ) :
      p ^ (∑ i ∈ range m, (i + 1).factorization p) ∣ m.factorial := by
    induction m with
    | zero => simp
    | succ m ih =>
        rw [Finset.sum_range_succ, pow_add, Nat.factorial_succ]
        have hnext : p ^ ((m + 1).factorization p) ∣ m + 1 :=
          (pow_dvd_factor hp (by omega)).2 le_rfl
        simpa only [Nat.mul_comm (m + 1) m.factorial] using
          (Nat.mul_dvd_mul ih hnext)

  have index_le_power (p : ℕ) (hp : 2 ≤ p) (j : ℕ) : j ≤ p ^ j := by
    induction j with
    | zero => simp
    | succ j ih =>
        have hpos : 0 < p ^ j := pow_pos (by omega) _
        rw [pow_succ]
        calc
          j + 1 ≤ p ^ j * 2 := by omega
          _ ≤ p ^ j * p := Nat.mul_le_mul_left _ hp

  have lift_carry {n p m i a : ℕ} (hp : 0 < p) (hi : i < p)
      (he : n = p * m + i) (hc : p ^ a ≤ 2 * (m % p ^ a)) :
      p ^ (a + 1) ≤ 2 * (n % p ^ (a + 1)) := by
    let d := p ^ a
    let r := p * (m % d) + i
    have hd : 0 < d := pow_pos hp _
    have hmod := Nat.mod_lt m hd
    have hr : r < p * d := by
      calc
        r < p * (m % d) + p := Nat.add_lt_add_left hi _
        _ = p * (m % d + 1) := by ring
        _ ≤ p * d := Nat.mul_le_mul_left _ (by omega)
    have he' : n = r + (p * d) * (m / d) := by
      calc
        n = p * m + i := he
        _ = p * (m % d + d * (m / d)) + i :=
          congrArg (fun z : ℕ => p * z + i) (Nat.mod_add_div m d).symm
        _ = r + (p * d) * (m / d) := by
          dsimp only [r]
          ring
    have hz : ((p * d) * (m / d)) % (p * d) = 0 :=
      Nat.mod_eq_zero_of_dvd ⟨_, rfl⟩
    have hrem : n % (p * d) = r := by
      rw [he', Nat.add_mod, hz, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hr]
    have hpow : p ^ (a + 1) = p * d := by
      rw [pow_succ]
      exact Nat.mul_comm _ _
    rw [hpow, hrem]
    calc
      p * d ≤ p * (2 * (m % d)) := Nat.mul_le_mul_left _ hc
      _ = 2 * (p * (m % d)) := by ring
      _ ≤ 2 * r := by
        dsimp only [r]
        omega

  obtain ⟨T, hT⟩ := h1 k hk
  obtain ⟨t, ht, hfar⟩ := h2 k hk (T + 2 * k + 4)
  obtain ⟨Y, hY⟩ := hT t (by omega)
  obtain ⟨X, hYX, hgood⟩ := hfar Y
  let b := t ^ 2
  have htb : t ≤ b := by
    change t ≤ t ^ 2
    simpa only [pow_two, Nat.mul_one] using
      (Nat.mul_le_mul_left t (show 1 ≤ t by omega))
  have hkb : k + 1 ≤ b := by omega
  let A := (Ico X (2 * X)).filter
    (fun n => k < n ∧ b.factorial ^ 2 ∣ n + 1)
  let bad (n : ℕ) : Prop :=
    ∃ p i : ℕ, p.Prime ∧ b < p ∧ i ≤ k ∧ p ∣ n - i ∧
      (p ^ 2 ∣ n - i ∨
        (p ^ b ≤ X ∧ ∀ j ∈ Icc 1 (Nat.log p X / 2),
          2 * (n % p ^ j) < p ^ j))
  let good (n : ℕ) : Prop :=
    ∀ p i m : ℕ, p.Prime → b < p → X < p ^ b → i ≤ k →
      n = p * m + i → ∃ a : ℕ, p ^ a ≤ 2 * (m % p ^ a)
  let B := A.filter bad
  let G := A.filter good
  have hB : t * B.card ≤ A.card := hY X hYX
  have hG : A.card < t * G.card := hgood
  have hcard : B.card < G.card := by
    apply lt_of_not_ge
    intro hle
    exact (not_le_of_gt hG) ((Nat.mul_le_mul_left t hle).trans hB)
  obtain ⟨n, hnG, hnB⟩ : ∃ n ∈ G, n ∉ B := by
    by_contra h
    have hsub : G ⊆ B := by
      intro n hn
      by_contra hn'
      exact h ⟨n, hn, hn'⟩
    exact (not_le_of_gt hcard) (Finset.card_le_card hsub)
  change n ∈ A.filter good at hnG
  change n ∉ A.filter bad at hnB
  obtain ⟨hnA, hlarge⟩ := Finset.mem_filter.mp hnG
  have hnone : ¬ bad n := fun h => hnB (Finset.mem_filter.mpr ⟨hnA, h⟩)
  change n ∈ (Ico X (2 * X)).filter
    (fun m => k < m ∧ b.factorial ^ 2 ∣ m + 1) at hnA
  obtain ⟨_, hkn, hnM⟩ := Finset.mem_filter.mp hnA

  have carry_mem {p j : ℕ} (hp : p.Prime) (hj : 1 ≤ j)
      (hc : p ^ j ≤ 2 * (n % p ^ j)) :
      j ∈ (Ico 1 (2 * n + 1)).filter (fun a => p ^ a ≤ 2 * (n % p ^ a)) := by
    have hjn := (index_le_power p hp.two_le j).trans (q2 n p j hp hj hc)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj, by omega⟩, hc⟩

  have hsmall (p : ℕ) (hp : p.Prime) (hpb : p ≤ b) :
      (∑ i ∈ range (k + 1), (n - i).factorization p) ≤
        ((Ico 1 (2 * n + 1)).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card := by
    let s := ∑ i ∈ range (k + 1), (i + 1).factorization p
    have hpF : p ∣ b.factorial := Nat.dvd_factorial hp.pos hpb
    have lift_dvd {e : ℕ} (he : p ^ e ∣ b.factorial) : p ^ (e + 1) ∣ n + 1 := by
      apply dvd_trans _ hnM
      rw [pow_succ, pow_two]
      exact Nat.mul_dvd_mul he hpF
    have hsF : p ^ s ∣ b.factorial :=
      (factorial_power p hp (k + 1)).trans (Nat.factorial_dvd_factorial hkb)
    have hs : (∑ i ∈ range (k + 1), (n - i).factorization p) ≤ s := by
      change (∑ i ∈ range (k + 1), (n - i).factorization p) ≤
        ∑ i ∈ range (k + 1), (i + 1).factorization p
      apply Finset.sum_le_sum
      intro i hi
      have hik := Finset.mem_range.mp hi
      let e := (i + 1).factorization p
      change (n - i).factorization p ≤ e
      by_contra h
      have hd : p ^ (e + 1) ∣ n - i :=
        (pow_dvd_factor hp (by omega)).2 (by omega)
      have he : p ^ e ∣ i + 1 := (pow_dvd_factor hp (by omega)).2 le_rfl
      have hiF : i + 1 ∣ b.factorial := Nat.dvd_factorial (by omega) (by omega)
      have hsub := Nat.dvd_sub (lift_dvd (he.trans hiF)) hd
      rw [show n + 1 - (n - i) = i + 1 by omega] at hsub
      have hbad : e + 1 ≤ e := (pow_dvd_factor hp (by omega)).1 hsub
      omega
    have hsub : Icc 1 (s + 1) ⊆
        (Ico 1 (2 * n + 1)).filter (fun j => p ^ j ≤ 2 * (n % p ^ j)) := by
      intro j hj
      exact carry_mem hp (Finset.mem_Icc.mp hj).1
        (q3 n p (s + 1) hp (by omega) (lift_dvd hsF) j hj)
    have hc := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hc
    exact hs.trans (by omega)

  refine ⟨n, hkn, fun p hp hpk => hsmall p hp (by omega), ?_⟩
  intro p hp _hkp i hi hpi
  by_cases hpb : p ≤ b
  · have hir : i ∈ range (k + 1) := Finset.mem_range.mpr (by omega)
    exact (Finset.single_le_sum (f := fun a : ℕ => (n - a).factorization p)
      (fun _ _ => Nat.zero_le _) hir).trans (hsmall p hp hpb)
  · have hbp : b < p := lt_of_not_ge hpb
    have hone : (n - i).factorization p ≤ 1 := by
      apply le_of_not_gt
      intro h
      have hsquare : p ^ 2 ∣ n - i :=
        (pow_dvd_factor hp (by omega)).2 (by omega)
      exact hnone ⟨p, i, hp, hbp, hi, hpi, Or.inl hsquare⟩
    apply hone.trans
    apply Finset.card_pos.mpr
    by_cases hcut : p ^ b ≤ X
    · have hcarry : ∃ j ∈ Icc 1 (Nat.log p X / 2),
          p ^ j ≤ 2 * (n % p ^ j) := by
        by_contra h
        apply hnone
        refine ⟨p, i, hp, hbp, hi, hpi, Or.inr ⟨hcut, ?_⟩⟩
        intro j hj
        exact lt_of_not_ge (fun hc => h ⟨j, hj, hc⟩)
      obtain ⟨j, hj, hc⟩ := hcarry
      exact ⟨j, carry_mem hp (Finset.mem_Icc.mp hj).1 hc⟩
    · obtain ⟨m, hm⟩ := hpi
      have he : n = p * m + i := by omega
      obtain ⟨a, ha⟩ := hlarge p i m hp hbp (lt_of_not_ge hcut) hi he
      exact ⟨a + 1, carry_mem hp (by omega) (lift_carry hp.pos (by omega) he ha)⟩

end OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R2_H3_R2_H4_R1_H2_R2
