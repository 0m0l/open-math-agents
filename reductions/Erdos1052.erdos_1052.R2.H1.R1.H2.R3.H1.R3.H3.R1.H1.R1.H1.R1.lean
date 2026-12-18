import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H1_R3_H3_R1_H1_R1

open scoped BigOperators

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H1_R3_H3_R1_H1_R1_H1_R1

private theorem mem_factors {t p : ℕ} (ht : t ≠ 0) :
    p ∈ t.primeFactors ↔ p.Prime ∧ p ∣ t := by
  first
  | exact Nat.mem_primeFactors_of_ne_zero ht
  | simp [Nat.mem_primeFactors, ht, and_assoc, and_left_comm, and_comm]

private theorem adjoin_odd_prime {t p : ℕ} (ht : t ≠ 0)
    (hp : p.Prime) (hp₂ : p ≠ 2) (hpt : ¬p ∣ t) :
    (t * p).primeFactors = insert p t.primeFactors ∧
    (∀ z : ℕ, z ≠ p → (t * p).factorization z = t.factorization z) ∧
    ((t * p).primeFactors.filter
      (fun z => z ≠ 2 ∧ (t * p).factorization z = 1)) =
      insert p (t.primeFactors.filter (fun z => z ≠ 2 ∧ t.factorization z = 1)) ∧
    (∏ z ∈ (t * p).primeFactors, (1 + z ^ (t * p).factorization z)) =
      (∏ z ∈ t.primeFactors, (1 + z ^ t.factorization z)) * (p + 1) := by
  have hpnot : p ∉ t.primeFactors := fun h => hpt ((mem_factors ht).mp h).2
  have hpf : (t * p).primeFactors = insert p t.primeFactors := by
    ext z
    rw [mem_factors (mul_ne_zero ht hp.ne_zero), Finset.mem_insert, mem_factors ht]
    constructor
    · rintro ⟨hz, hd⟩
      rcases hz.dvd_mul.mp hd with hzt | hzp
      · exact Or.inr ⟨hz, hzt⟩
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hz hp).mp hzp)
    · rintro (hzp | ⟨hz, hzt⟩)
      · subst z
        exact ⟨hp, ⟨t, Nat.mul_comm t p⟩⟩
      · exact ⟨hz, hzt.trans ⟨p, rfl⟩⟩
  have hf : (t * p).factorization = t.factorization + Finsupp.single p 1 := by
    rw [Nat.factorization_mul ht hp.ne_zero, hp.factorization]
  have hzero : t.factorization p = 0 := by
    by_contra h
    have hd : p ^ 1 ∣ p ^ t.factorization p := pow_dvd_pow p (by omega)
    exact hpt (by simpa only [pow_one] using hd.trans (Nat.ordProj_dvd t p))
  have hnew : (t * p).factorization p = 1 := by
    simp [hf, Finsupp.add_apply, hzero]
  have hother (z : ℕ) (hz : z ≠ p) :
      (t * p).factorization z = t.factorization z := by
    simp [hf, Finsupp.add_apply, Finsupp.single_apply, hz, Ne.symm hz]
  refine ⟨hpf, hother, ?_, ?_⟩
  · ext z
    by_cases hz : z = p
    · subst z
      simp [hpf, Finset.mem_filter, hp₂, hnew]
    · simp [hpf, Finset.mem_filter, Finset.mem_insert, hz, hother z hz]
  · have hprod :
        (∏ z ∈ t.primeFactors, (1 + z ^ (t * p).factorization z)) =
          ∏ z ∈ t.primeFactors, (1 + z ^ t.factorization z) := by
      apply Finset.prod_congr rfl
      intro z hz
      rw [hother z (fun h => hpnot (h ▸ hz))]
    rw [hpf, Finset.prod_insert hpnot, hnew, pow_one, hprod] <;> ac_rfl

def H1 : Prop := ∃ Q : ℕ, ∀ n s b q : ℕ,
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) = 2 * n →
  4 ≤ S.card → s ∈ S → b ∈ S → s < b → s ∣ b + 1 →
  q ∈ n.primeFactors → q ≠ 2 → 2 ≤ n.factorization q →
  q ∣ s + 1 → q ≤ Q

def H2 : Prop := ∃ Q : ℕ, ∀ n s b q : ℕ,
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) = 2 * n →
  4 ≤ S.card → s ∈ S → b ∈ S → s < b →
  q ∈ n.primeFactors → q ≠ 2 → 2 ≤ n.factorization q →
  ¬q ∣ s + 1 → s * q ∣ b + 1 → q ≤ Q

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H1_R3_H3_R1_H1_R1.H1 := by
  rintro ⟨Q₁, cut₁⟩ ⟨Q₂, cut₂⟩
  refine ⟨max Q₁ Q₂, ?_⟩
  intro m hm hcount
  let U := ∏ z ∈ m.primeFactors, (1 + z ^ m.factorization z)
  let g := (2 * m).gcd U
  let a := 2 * m / g
  let b := U / g
  let k := a - (b + 1)
  let s := (b + 1) / k
  change b.Prime → s.Prime → s ≠ 2 → s < b → ¬s ∣ m → ¬b ∣ m →
    0 < k → k ∣ b + 1 →
    ∀ q ∈ m.primeFactors, q ≠ 2 → 2 ≤ m.factorization q → q ∣ a → q ≤ max Q₁ Q₂
  intro hb hs hs₂ hsb hsm hbm hk hkb q hq hq₂ hqe hqa

  have hle : b + 1 ≤ a := by
    change 0 < a - (b + 1) at hk
    omega
  have hks : k * s = b + 1 := by
    rw [Nat.mul_comm k]
    exact Nat.div_mul_cancel hkb
  have ha : a = k * (s + 1) := by
    calc
      a = k + (b + 1) := (Nat.sub_add_cancel hle).symm
      _ = k * (s + 1) := by
        rw [Nat.mul_add, Nat.mul_one, hks]
        exact Nat.add_comm k (b + 1)
  have hratio : a * s = (s + 1) * (b + 1) := by
    calc
      a * s = (k * (s + 1)) * s := congrArg (fun x : ℕ => x * s) ha
      _ = (s + 1) * (k * s) := by ac_rfl
      _ = (s + 1) * (b + 1) := by rw [hks]
  have hA : a * g = 2 * m := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hU : b * g = U := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hbalance : U * (s + 1) * (b + 1) = 2 * (m * s * b) := by
    calc
      U * (s + 1) * (b + 1) = U * (a * s) := by rw [Nat.mul_assoc U, hratio]
      _ = (b * g) * (a * s) := congrArg (fun x : ℕ => x * (a * s)) hU.symm
      _ = (a * g) * (s * b) := by ac_rfl
      _ = 2 * (m * s * b) := by rw [hA] <;> ac_rfl

  have hm₀ : m ≠ 0 := ne_of_gt hm
  have hb₂ : b ≠ 2 := by
    have hsmin := hs.two_le
    omega
  have hms : m * s ≠ 0 := mul_ne_zero hm₀ hs.ne_zero
  have hbms : ¬b ∣ m * s := by
    intro hd
    exact (hb.dvd_mul.mp hd).elim hbm (Nat.not_dvd_of_pos_of_lt hs.pos hsb)
  obtain ⟨hfₛ, heₛ, hSₛ, hUₛ⟩ := adjoin_odd_prime hm₀ hs hs₂ hsm
  obtain ⟨hfᵦ, heᵦ, hSᵦ, hUᵦ⟩ := adjoin_odd_prime hms hb hb₂ hbms

  let n := m * s * b
  let S := m.primeFactors.filter (fun z => z ≠ 2 ∧ m.factorization z = 1)
  let T := (m * s).primeFactors.filter (fun z => z ≠ 2 ∧ (m * s).factorization z = 1)
  let V := n.primeFactors.filter (fun z => z ≠ 2 ∧ n.factorization z = 1)
  change T = insert s S at hSₛ
  change V = insert b T at hSᵦ
  have hsS : s ∉ S := fun h => hsm
    ((mem_factors hm₀).mp (Finset.mem_filter.mp h).1).2
  have hbT : b ∉ T := fun h => hbms
    ((mem_factors hms).mp (Finset.mem_filter.mp h).1).2
  have hcard : 4 ≤ V.card := by
    change 2 ≤ S.card at hcount
    rw [hSᵦ, Finset.card_insert_of_notMem hbT, hSₛ, Finset.card_insert_of_notMem hsS]
    omega
  have hsV : s ∈ V := by rw [hSᵦ, hSₛ] <;> simp
  have hbV : b ∈ V := by rw [hSᵦ] <;> simp
  have hperfect : (∏ z ∈ n.primeFactors, (1 + z ^ n.factorization z)) = 2 * n := by
    change (∏ z ∈ (m * s * b).primeFactors, (1 + z ^ (m * s * b).factorization z)) =
      2 * (m * s * b)
    rw [hUᵦ, hUₛ]
    exact hbalance

  have hqm := (mem_factors hm₀).mp hq
  have hqs : q ≠ s := fun h => hsm (h ▸ hqm.2)
  have hqb : q ≠ b := fun h => hbm (h ▸ hqm.2)
  have hqn : q ∈ n.primeFactors := by
    change q ∈ (m * s * b).primeFactors
    rw [hfᵦ, hfₛ]
    exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr hq)))
  have hqen : 2 ≤ n.factorization q := by
    change 2 ≤ (m * s * b).factorization q
    rw [heᵦ q hqb, heₛ q hqs]
    exact hqe

  by_cases hsmall : q ∣ s + 1
  · have hsd : s ∣ b + 1 := ⟨k, hks.symm.trans (Nat.mul_comm k s)⟩
    exact le_trans (cut₁ n s b q hperfect hcard hsV hbV hsb hsd hqn hq₂ hqen hsmall)
      (le_max_left Q₁ Q₂)
  · have hqprod : q ∣ k * (s + 1) := by
      rw [← ha]
      exact hqa
    obtain ⟨d, hd⟩ := (hqm.1.dvd_mul.mp hqprod).resolve_right hsmall
    have hpair : s * q ∣ b + 1 := by
      refine ⟨d, ?_⟩
      calc
        b + 1 = k * s := hks.symm
        _ = (q * d) * s := congrArg (fun x : ℕ => x * s) hd
        _ = (s * q) * d := by ac_rfl
    exact le_trans (cut₂ n s b q hperfect hcard hsV hbV hsb hqn hq₂ hqen hsmall hpair)
      (le_max_right Q₁ Q₂)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H1_R3_H3_R1_H1_R1_H1_R1
