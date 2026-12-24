import OMAStatements.S_mo_322761
import Mathlib
-- Credit: @pankajarm
-- Proof of the Kohnen-Skoruppa identities for V_N^* V_N on index-1 Jacobi coefficients:
-- explicit prime-power formula, CRT multiplicativity of local counts, Hecke algebra relations.
namespace OMA.X148W4b

open OMA.S_mo_322761

theorem hk_one (k : ℕ) (c : ℤ → ℚ) (D : ℤ) :
    heckeOp k 1 c D = if D % 4 = 0 ∨ D % 4 = 1 then c D else 0 := by
  simp [heckeOp]

theorem hk_pow (k p b : ℕ) (hp : p.Prime) (hb : 1 ≤ b) (c : ℤ → ℚ) (D : ℤ) :
    heckeOp k (p ^ b) c D = heckePrimePow k p b
      (fun D => if D % 4 = 0 ∨ D % 4 = 1 then c D else 0) D := by
  have h1 : (p ^ b).primeFactors = {p} := Nat.primeFactors_prime_pow (by omega) hp
  simp [heckeOp, h1, Finset.sort_singleton, hp.factorization_self]

theorem part3 (k : ℕ) (c : ℤ → ℚ) (p a : ℕ) (hp : Nat.Prime p) (ha : 1 ≤ a) (D : ℤ) :
    heckeOp k (p ^ (a + 1)) c D =
      heckePrime k p (heckeOp k (p ^ a) c) D -
        ((p : ℚ) ^ (2 * k - 3)) * heckeOp k (p ^ (a - 1)) c D := by
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  rw [hk_pow k p _ hp (by omega)]
  have e1 : (fun D => heckeOp k (p ^ (a' + 1)) c D) = heckePrimePow k p (a' + 1)
      (fun D => if D % 4 = 0 ∨ D % 4 = 1 then c D else 0) := by
    funext E; exact hk_pow k p _ hp (by omega) c E
  rw [show heckeOp k (p ^ (a' + 1)) c = _ from e1]
  simp only [Nat.add_sub_cancel]
  show heckePrime k p _ D - _ = _
  congr 2
  rcases Nat.eq_zero_or_pos a' with h | h
  · subst h
    simp [heckePrimePow, hk_one]
    intro h1 h2 h3; omega
  · rw [hk_pow k p _ hp h]

end OMA.X148W4b
namespace OMA.X148W4b

open OMA.S_mo_322761

theorem par_of (x D : ℤ) (h : 4 ∣ x ^ 2 - D) : (x - D) % 2 = 0 := by
  have h1 : x ^ 2 % 4 = (x % 4) ^ 2 % 4 := by rw [pow_two, pow_two, Int.mul_emod]
  have h2 : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  rcases h2 with h2 | h2 | h2 | h2 <;> rw [h2] at h1 <;> norm_num at h1 <;> omega

theorem four_of (x D : ℤ) (hD : D % 4 = 0 ∨ D % 4 = 1) (h : (x - D) % 2 = 0) :
    4 ∣ x ^ 2 - D := by
  have h1 : x ^ 2 % 4 = (x % 4) ^ 2 % 4 := by rw [pow_two, pow_two, Int.mul_emod]
  have h2 : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  rcases h2 with h2 | h2 | h2 | h2 <;> rw [h2] at h1 <;> norm_num at h1 <;> omega

theorem cop4 (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) : IsCoprime (4 : ℤ) (p : ℤ) := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  have : Nat.Coprime (2 ^ 2) p :=
    Nat.Coprime.pow_left 2 ((Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm hp2))
  simpa [Int.gcd] using this

theorem count_odd (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (D : ℤ) (hD : D % 4 = 0 ∨ D % 4 = 1) :
    ((((Finset.range (2 * p)).filter
      (fun s : ℕ => (4 * (p : ℤ)) ∣ ((s : ℤ) ^ 2 - D))).card : ℕ) : ℤ) = jacobiSym D p + 1 := by
  have := Fact.mk hp
  rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym, ← quadraticChar_card_sqrts
    (by rw [ZMod.ringChar_zmod_n]; exact hp2)]
  congr 1
  apply Finset.card_bij (fun (s : ℕ) _ => (s : ZMod p))
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_range] at hs
    simp only [Set.toFinset_ofPred, Finset.mem_filter, Finset.mem_univ, true_and]
    have : (p : ℤ) ∣ (s : ℤ) ^ 2 - D := dvd_trans (Dvd.intro_left 4 rfl) hs.2
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at this
    push_cast at this
    exact (sub_eq_zero.mp this)
  · intro s1 hs1 s2 hs2 h
    simp only [Finset.mem_filter, Finset.mem_range] at hs1 hs2
    rw [ZMod.natCast_eq_natCast_iff'] at h
    have e1 := par_of _ _ (dvd_trans (Dvd.intro _ rfl) hs1.2)
    have e2 := par_of _ _ (dvd_trans (Dvd.intro _ rfl) hs2.2)
    have q1 := Nat.div_add_mod s1 p
    have q2 := Nat.div_add_mod s2 p
    have l1 : s1 / p < 2 := Nat.div_lt_of_lt_mul (by linarith [hs1.1])
    have l2 : s2 / p < 2 := Nat.div_lt_of_lt_mul (by linarith [hs2.1])
    have hodd : p % 2 = 1 := (hp.eq_one_or_self_of_dvd 2 |> fun _ => by
      rcases hp.eq_two_or_odd with h | h
      · exact absurd h hp2
      · exact h)
    interval_cases hq1 : s1 / p <;> interval_cases hq2 : s2 / p <;> omega
  · intro x hx
    simp only [Set.toFinset_ofPred, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hodd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with h | h
      · exact absurd h hp2
      · exact h
    have hv := ZMod.val_lt x
    by_cases hpar : ((x.val : ℤ) - D) % 2 = 0
    · refine ⟨x.val, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, IsCoprime.mul_dvd (cop4 p hp hp2) (four_of _ _ hD hpar) ?_⟩
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      simp [hx]
    · refine ⟨x.val + p, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, IsCoprime.mul_dvd (cop4 p hp hp2) (four_of _ _ hD (by push_cast; omega)) ?_⟩
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      simp [hx]

end OMA.X148W4b
namespace OMA.X148W4b

open OMA.S_mo_322761

theorem count_two (D : ℤ) (hD : D % 4 = 0 ∨ D % 4 = 1) :
    ((((Finset.range (2 * 2)).filter
      (fun s : ℕ => (4 * ((2 : ℕ) : ℤ)) ∣ ((s : ℤ) ^ 2 - D))).card : ℕ) : ℤ) =
      kroneckerPrime D 2 + 1 := by
  rw [Finset.card_filter]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, kroneckerPrime]
  push_cast
  norm_num
  split_ifs <;> omega

theorem count_all (p : ℕ) (hp : p.Prime) (D : ℤ) (hD : D % 4 = 0 ∨ D % 4 = 1) :
    ((((Finset.range (2 * p)).filter
      (fun s : ℕ => (4 * (p : ℤ)) ∣ ((s : ℤ) ^ 2 - D))).card : ℕ) : ℤ) =
      kroneckerPrime D p + 1 := by
  by_cases h2 : p = 2
  · subst h2; exact count_two D hD
  · rw [count_odd p hp h2 D hD, kroneckerPrime, if_neg h2]

end OMA.X148W4b
namespace OMA.X148W4b

open OMA.S_mo_322761

theorem vn_scaled (k p : ℕ) (hp : p.Prime) (c : ℤ → ℚ) (D : ℤ) (s : ℕ)
    (h4 : (4 : ℤ) ∣ (s : ℤ) ^ 2 - D) :
    VN k p c ((p : ℤ) ^ 2 * D) ((p : ℤ) * (s : ℤ)) =
      c ((p : ℤ) ^ 2 * D) + (p : ℚ) ^ (k - 1) * c D := by
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have e : ((p : ℤ) * s) ^ 2 - (p : ℤ) ^ 2 * D = (p : ℤ) ^ 2 * ((s : ℤ) ^ 2 - D) := by ring
  have hg : Int.gcd ((p : ℤ) * s) p = p := by
    rw [Int.gcd_comm]; simp [Int.gcd_mul_right_right]
  have hd1 : (4 * (p : ℤ)) ∣ (p : ℤ) ^ 2 * ((s : ℤ) ^ 2 - D) := by
    rw [pow_two, mul_assoc, mul_comm (4 : ℤ)]
    exact mul_dvd_mul_left _ (dvd_mul_of_dvd_right h4 _)
  have hd2 : (4 * (p : ℤ) * (p : ℤ)) ∣ (p : ℤ) ^ 2 * ((s : ℤ) ^ 2 - D) := by
    rw [pow_two, mul_comm (4 : ℤ), mul_assoc, mul_comm (4 : ℤ), ← mul_assoc]
    exact mul_dvd_mul_left _ h4
  rw [VN, if_pos (by rw [e]; exact hd1), hg, hp.divisors,
    Finset.sum_pair (Ne.symm hp.one_lt.ne')]
  simp only [Nat.cast_one, mul_one, one_pow, one_mul, EuclideanDomain.div_one]
  rw [if_pos (by rw [e]; exact hd1), if_pos (by rw [e]; exact hd2)]
  rw [Int.mul_ediv_cancel_left _ (pow_ne_zero 2 hp0)]

theorem vn_plain (k p : ℕ) (hp : p.Prime) (c : ℤ → ℚ) (D : ℤ) (s : ℕ) :
    VN k p c D (s : ℤ) =
      if (4 * (p : ℤ)) ∣ ((s : ℤ) ^ 2 - D) then
        c D + (if p ∣ s ∧ (4 * (p : ℤ) * (p : ℤ)) ∣ ((s : ℤ) ^ 2 - D) then
          (p : ℚ) ^ (k - 1) * c (D / (p : ℤ) ^ 2) else 0)
      else 0 := by
  rw [VN]
  split_ifs with h1 h2
  · have hg : Int.gcd (s : ℤ) p = p := by
      rw [Int.gcd_natCast_natCast]; exact Nat.gcd_eq_right h2.1
    rw [hg, hp.divisors, Finset.sum_pair (Ne.symm hp.one_lt.ne')]
    simp only [Nat.cast_one, mul_one, one_pow, one_mul, EuclideanDomain.div_one]
    rw [if_pos h1, if_pos h2.2]
  · by_cases hs : p ∣ s
    · have hg : Int.gcd (s : ℤ) p = p := by
        rw [Int.gcd_natCast_natCast]; exact Nat.gcd_eq_right hs
      rw [hg, hp.divisors, Finset.sum_pair (Ne.symm hp.one_lt.ne')]
      simp only [Nat.cast_one, mul_one, one_pow, one_mul, EuclideanDomain.div_one]
      rw [if_pos h1, if_neg (fun h => h2 ⟨hs, h⟩)]
    · have hg : Int.gcd (s : ℤ) p = 1 := by
        rw [Int.gcd_natCast_natCast]
        exact Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).mpr hs)
      rw [hg]
      simp [h1]
  · rfl

end OMA.X148W4b
namespace OMA.X148W4b

open OMA.S_mo_322761

theorem cond_eq (p : ℕ) (hp : p.Prime) (D : ℤ) :
    ((4 * (p : ℤ)) ∣ (((0 : ℕ) : ℤ) ^ 2 - D) ∧ p ∣ 0 ∧
        (4 * (p : ℤ) * (p : ℤ)) ∣ (((0 : ℕ) : ℤ) ^ 2 - D)) ∨
      ((4 * (p : ℤ)) ∣ (((p : ℕ) : ℤ) ^ 2 - D) ∧ p ∣ p ∧
        (4 * (p : ℤ) * (p : ℤ)) ∣ (((p : ℕ) : ℤ) ^ 2 - D)) ↔
      ((p : ℤ) ^ 2 ∣ D ∧ ((D / (p : ℤ) ^ 2) % 4 = 0 ∨ (D / (p : ℤ) ^ 2) % 4 = 1)) := by
  have hp0 : (p : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hp.ne_zero)
  have key : ∀ m : ℤ, (4 * (p : ℤ) * (p : ℤ)) ∣ (p : ℤ) ^ 2 * m ↔ 4 ∣ m := by
    intro m
    rw [show 4 * (p : ℤ) * (p : ℤ) = (p : ℤ) ^ 2 * 4 by ring]
    exact mul_dvd_mul_iff_left hp0
  constructor
  · rintro (⟨_, _, h⟩ | ⟨_, _, h⟩)
    · have h2 : (p : ℤ) ^ 2 ∣ D := by
        have := dvd_trans (show (p : ℤ) ^ 2 ∣ 4 * (p : ℤ) * (p : ℤ) from ⟨4, by ring⟩) h
        simpa using this
      obtain ⟨E, rfl⟩ := h2
      rw [Int.mul_ediv_cancel_left _ hp0]
      have : 4 * (p : ℤ) * (p : ℤ) ∣ (p : ℤ) ^ 2 * (-E) := by simpa [mul_neg] using h
      rw [key] at this
      refine ⟨⟨E, rfl⟩, by omega⟩
    · have h2 : (p : ℤ) ^ 2 ∣ D := by
        have := dvd_trans (show (p : ℤ) ^ 2 ∣ 4 * (p : ℤ) * (p : ℤ) from ⟨4, by ring⟩) h
        have h3 : (p : ℤ) ^ 2 ∣ ((p : ℕ) : ℤ) ^ 2 := dvd_refl _
        have := dvd_sub h3 this
        simpa using this
      obtain ⟨E, rfl⟩ := h2
      rw [Int.mul_ediv_cancel_left _ hp0]
      have : 4 * (p : ℤ) * (p : ℤ) ∣ (p : ℤ) ^ 2 * (1 - E) := by
        rw [mul_sub, mul_one]; exact h
      rw [key] at this
      refine ⟨⟨E, rfl⟩, by omega⟩
  · rintro ⟨⟨E, rfl⟩, hE⟩
    rw [Int.mul_ediv_cancel_left _ hp0] at hE
    rcases hE with hE | hE
    · left
      have : 4 * (p : ℤ) * (p : ℤ) ∣ (p : ℤ) ^ 2 * (-E) := by rw [key]; omega
      refine ⟨dvd_trans (Dvd.intro (p : ℤ) rfl : (4 * (p : ℤ)) ∣ 4 * (p : ℤ) * (p : ℤ)) (by simpa [mul_neg] using this), dvd_zero _,
        by simpa [mul_neg] using this⟩
    · right
      have : 4 * (p : ℤ) * (p : ℤ) ∣ (p : ℤ) ^ 2 * (1 - E) := by rw [key]; omega
      have this' : 4 * (p : ℤ) * (p : ℤ) ∣ ((p : ℕ) : ℤ) ^ 2 - (p : ℤ) ^ 2 * E := by
        rw [← mul_one ((p : ℤ) ^ 2)] at this
        simpa [mul_sub] using this
      exact ⟨dvd_trans (Dvd.intro (p : ℤ) rfl : (4 * (p : ℤ)) ∣ 4 * (p : ℤ) * (p : ℤ)) this', dvd_refl _, this'⟩

theorem cond_ex (p : ℕ) (hp : p.Prime) (D : ℤ) :
    ¬ (((4 * (p : ℤ)) ∣ (((0 : ℕ) : ℤ) ^ 2 - D) ∧ p ∣ 0 ∧
        (4 * (p : ℤ) * (p : ℤ)) ∣ (((0 : ℕ) : ℤ) ^ 2 - D)) ∧
      ((4 * (p : ℤ)) ∣ (((p : ℕ) : ℤ) ^ 2 - D) ∧ p ∣ p ∧
        (4 * (p : ℤ) * (p : ℤ)) ∣ (((p : ℕ) : ℤ) ^ 2 - D))) := by
  rintro ⟨⟨_, _, h1⟩, ⟨_, _, h2⟩⟩
  have := dvd_sub h2 h1
  simp only [CharP.cast_eq_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_sub, sub_neg_eq_add, sub_add_cancel] at this
  have hp0 : (p : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hp.ne_zero)
  rw [show 4 * (p : ℤ) * (p : ℤ) = (p : ℤ) ^ 2 * 4 by ring] at this
  have := Int.le_of_dvd (by positivity) this
  have h4 : (p : ℤ) ^ 2 * 4 > (p : ℤ) ^ 2 := by
    have : (0 : ℤ) < (p : ℤ) ^ 2 := by positivity
    linarith
  linarith

end OMA.X148W4b
namespace OMA.X148W4b

open OMA.S_mo_322761

theorem sum_pdvd (p : ℕ) (hp : p.Prime) (P : ℕ → Prop) [DecidablePred P] (X : ℚ)
    (hP : ∀ s, P s → p ∣ s) :
    ∑ s ∈ Finset.range (2 * p), (if P s then X else 0) =
      (if P 0 then X else 0) + (if P p then X else 0) := by
  have hp1 := hp.one_lt
  rw [show (if P 0 then X else 0) + (if P p then X else 0) =
      ∑ s ∈ Finset.range (2 * p), ((if s = 0 then (if P 0 then X else 0) else 0) +
        (if s = p then (if P p then X else 0) else 0)) by
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp only [Finset.mem_range, show 0 < 2 * p by omega, show p < 2 * p by omega, if_true]]
  apply Finset.sum_congr rfl
  intro s hs
  rw [Finset.mem_range] at hs
  by_cases h0 : s = 0
  · subst h0; simp [show (0 : ℕ) ≠ p by omega]
  · by_cases h1 : s = p
    · subst h1; simp [h0]
    · rw [if_neg h0, if_neg h1, if_neg]
      · simp
      · intro hPs
        obtain ⟨q, rfl⟩ := hP _ hPs
        have : q < 2 := by nlinarith
        interval_cases q <;> simp_all

theorem ite_comb {A B C : Prop} [Decidable A] [Decidable B] [Decidable C] (X : ℚ)
    (e : A ∨ B ↔ C) (ex : ¬(A ∧ B)) :
    (if A then X else 0) + (if B then X else 0) = if C then X else 0 := by
  by_cases a : A <;> by_cases b : B <;> simp_all

theorem part5 (k : ℕ) (hk : 2 ≤ k) (c : ℤ → ℚ) (p : ℕ) (hp : Nat.Prime p) (D : ℤ) :
    VNStar k p (VN k p c) D =
      heckePrime k p c D +
        ((p : ℚ) + 1) * ((p : ℚ) ^ (k - 2)) *
          (if D % 4 = 0 ∨ D % 4 = 1 then c D else 0) := by
  by_cases hD : D % 4 = 0 ∨ D % 4 = 1
  swap
  · rw [VNStar, heckePrime, if_neg hD, if_neg hD, if_neg hD]; simp
  rw [VNStar, if_pos hD, heckePrime, if_pos hD, if_pos hD, hp.divisors,
    Finset.sum_pair (Ne.symm hp.one_lt.ne')]
  simp only [Nat.div_one, Nat.div_self hp.pos, Nat.cast_one, one_pow, one_mul, mul_one]
  have hq1 : (p : ℚ) ^ (k - 1) = p * p ^ (k - 2) := by
    rw [← pow_succ']; congr 1; omega
  have hq2 : (p : ℚ) ^ (2 * k - 3) = p ^ (k - 2) * (p * p ^ (k - 2)) := by
    rw [← pow_succ', ← pow_add]; congr 1; omega
  have t1 : (∑ x ∈ Finset.range 2,
      if (4 : ℤ) ∣ (x : ℤ) ^ 2 - D then VN k p c ((p : ℤ) ^ 2 * D) ((p : ℤ) * (x : ℤ)) else 0) =
      c ((p : ℤ) ^ 2 * D) + (p : ℚ) ^ (k - 1) * c D := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rcases hD with h | h
    · rw [if_pos (by push_cast; omega), if_neg (by push_cast; omega),
        vn_scaled k p hp c D 0 (by push_cast; omega)]
      ring
    · rw [if_neg (by push_cast; omega), if_pos (by push_cast; omega),
        vn_scaled k p hp c D 1 (by push_cast; omega)]
      ring
  have t2 : (∑ x ∈ Finset.range (2 * p),
      if 4 * (p : ℤ) ∣ (x : ℤ) ^ 2 - D then VN k p c D (x : ℤ) else 0) =
      ((kroneckerPrime D p : ℚ) + 1) * c D +
        (if (p : ℤ) ^ 2 ∣ D ∧ ((D / (p : ℤ) ^ 2) % 4 = 0 ∨ (D / (p : ℤ) ^ 2) % 4 = 1) then
          (p : ℚ) ^ (k - 1) * c (D / (p : ℤ) ^ 2) else 0) := by
    rw [Finset.sum_congr rfl (fun x _ => by rw [vn_plain k p hp c D x])]
    rw [Finset.sum_congr rfl (g := fun x : ℕ =>
      (if 4 * (p : ℤ) ∣ (x : ℤ) ^ 2 - D then c D else 0) +
      (if (4 * (p : ℤ) ∣ (x : ℤ) ^ 2 - D ∧ p ∣ x ∧ (4 * (p : ℤ) * (p : ℤ)) ∣ ((x : ℤ) ^ 2 - D))
        then (p : ℚ) ^ (k - 1) * c (D / (p : ℤ) ^ 2) else 0)) (fun x _ => by
      split_ifs <;> simp_all)]
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      sum_pdvd p hp _ _ (fun s hs => hs.2.1)]
    have hc : (((Finset.range (2 * p)).filter
        (fun s : ℕ => (4 * (p : ℤ)) ∣ ((s : ℤ) ^ 2 - D))).card : ℚ) =
        (kroneckerPrime D p : ℚ) + 1 := by
      exact_mod_cast count_all p hp D hD
    rw [hc]
    congr 1
    exact ite_comb _ (cond_eq p hp D) (cond_ex p hp D)
  rw [t1, t2, hq1, hq2]
  split_ifs <;> ring

end OMA.X148W4b

namespace OMA.X151W4c

open OMA.S_mo_322761

theorem sq_mod4 (x : ℤ) : x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := by
  have h1 : x ^ 2 % 4 = (x % 4) ^ 2 % 4 := by rw [pow_two, pow_two, Int.mul_emod]
  have h2 : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  rcases h2 with h2 | h2 | h2 | h2 <;> rw [h2] at h1 <;> norm_num at h1 <;> omega

theorem dsc_sq_mul (x E : ℤ) (h : E % 4 = 0 ∨ E % 4 = 1) :
    (x ^ 2 * E) % 4 = 0 ∨ (x ^ 2 * E) % 4 = 1 := by
  rw [Int.mul_emod]
  rcases sq_mod4 x with h1 | h1 <;> rcases h with h2 | h2 <;> rw [h1, h2] <;> norm_num

theorem odd_sq_mod8 (x : ℤ) (hx : x % 2 = 1) : x ^ 2 % 8 = 1 := by
  have h1 : x ^ 2 % 8 = (x % 8) ^ 2 % 8 := by rw [pow_two, pow_two, Int.mul_emod]
  have h2 : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 := by omega
  rcases h2 with h2 | h2 | h2 | h2 <;> rw [h2] at h1 <;> norm_num at h1 <;> omega

theorem mod8_odd_sq (x E : ℤ) (hx : x % 2 = 1) : (x ^ 2 * E) % 8 = E % 8 := by
  rw [Int.mul_emod, odd_sq_mod8 x hx]; simp

theorem prime_odd (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) : (p : ℤ) % 2 = 1 := by
  rcases hp.eq_two_or_odd with h | h
  · exact absurd h h2
  · omega

theorem kr_mul_sq (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (D : ℤ) :
    kroneckerPrime ((p : ℤ) ^ 2 * D) q = kroneckerPrime D q := by
  unfold kroneckerPrime
  by_cases h2 : q = 2
  · subst h2
    have hpo := prime_odd p hp hpq
    have h8 := mod8_odd_sq (p : ℤ) D hpo
    have e2 : ((p : ℤ) ^ 2 * D) % 2 = D % 2 := by omega
    simp only [if_true, e2, h8]
  · rw [if_neg h2, if_neg h2, jacobiSym.mul_left, jacobiSym.sq_one', one_mul]
    have : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
    simpa [Int.gcd] using this

theorem dsc_aux (x y : ℕ) (hx : x.Prime) (hy : y.Prime) (hxy : x ≠ y) (D : ℤ)
    (hD : D % 4 = 0 ∨ D % 4 = 1) (hdv : (y : ℤ) ^ 2 ∣ D) :
    (((x : ℤ) ^ 2 * (D / (y : ℤ) ^ 2)) % 4 = 0 ∨ ((x : ℤ) ^ 2 * (D / (y : ℤ) ^ 2)) % 4 = 1) ↔
      ((D / (y : ℤ) ^ 2) % 4 = 0 ∨ (D / (y : ℤ) ^ 2) % 4 = 1) := by
  obtain ⟨t, rfl⟩ := hdv
  have hy0 : (y : ℤ) ^ 2 ≠ 0 := by have := hy.pos; positivity
  rw [Int.mul_ediv_cancel_left _ hy0]
  by_cases h2 : x = 2
  · subst h2
    have hyo := prime_odd y hy (Ne.symm hxy)
    have h8 := mod8_odd_sq (y : ℤ) t hyo
    have ht : t % 4 = 0 ∨ t % 4 = 1 := by omega
    exact ⟨fun _ => ht, fun h => dsc_sq_mul _ _ h⟩
  · have hxo := prime_odd x hx h2
    have h8 := mod8_odd_sq (x : ℤ) t hxo
    omega

theorem dbl_dir (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (D : ℤ) :
    (((p : ℤ) ^ 2 ∣ D ∧ ((D / (p : ℤ) ^ 2) % 4 = 0 ∨ (D / (p : ℤ) ^ 2) % 4 = 1)) ∧
      ((q : ℤ) ^ 2 ∣ D / (p : ℤ) ^ 2 ∧
        ((D / (p : ℤ) ^ 2 / (q : ℤ) ^ 2) % 4 = 0 ∨ (D / (p : ℤ) ^ 2 / (q : ℤ) ^ 2) % 4 = 1))) →
    (((q : ℤ) ^ 2 ∣ D ∧ ((D / (q : ℤ) ^ 2) % 4 = 0 ∨ (D / (q : ℤ) ^ 2) % 4 = 1)) ∧
      ((p : ℤ) ^ 2 ∣ D / (q : ℤ) ^ 2 ∧
        ((D / (q : ℤ) ^ 2 / (p : ℤ) ^ 2) % 4 = 0 ∨ (D / (q : ℤ) ^ 2 / (p : ℤ) ^ 2) % 4 = 1))) := by
  rintro ⟨⟨⟨a, rfl⟩, _⟩, ⟨hq2, ht⟩⟩
  have hp0 : (p : ℤ) ^ 2 ≠ 0 := by have := hp.pos; positivity
  have hq0 : (q : ℤ) ^ 2 ≠ 0 := by have := hq.pos; positivity
  rw [Int.mul_ediv_cancel_left _ hp0] at hq2 ht
  obtain ⟨t, rfl⟩ := hq2
  rw [Int.mul_ediv_cancel_left _ hq0] at ht
  have e1 : (p : ℤ) ^ 2 * ((q : ℤ) ^ 2 * t) / (q : ℤ) ^ 2 = (p : ℤ) ^ 2 * t := by
    rw [show (p : ℤ) ^ 2 * ((q : ℤ) ^ 2 * t) = (q : ℤ) ^ 2 * ((p : ℤ) ^ 2 * t) by ring,
      Int.mul_ediv_cancel_left _ hq0]
  rw [e1, Int.mul_ediv_cancel_left _ hp0]
  refine ⟨⟨⟨(p : ℤ) ^ 2 * t, by ring⟩, dsc_sq_mul _ _ ht⟩, ⟨⟨t, rfl⟩, ht⟩⟩

theorem cop_sq (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    IsCoprime ((q : ℤ) ^ 2) ((p : ℤ) ^ 2) := by
  have : IsCoprime (q : ℤ) (p : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes hq hp).mpr (Ne.symm hpq))
  exact this.pow

theorem guard_eq (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (D : ℤ)
    (hD : D % 4 = 0 ∨ D % 4 = 1) :
    ((q : ℤ) ^ 2 ∣ (p : ℤ) ^ 2 * D ∧
      ((p : ℤ) ^ 2 * D / (q : ℤ) ^ 2 % 4 = 0 ∨ (p : ℤ) ^ 2 * D / (q : ℤ) ^ 2 % 4 = 1)) ↔
    ((q : ℤ) ^ 2 ∣ D ∧ (D / (q : ℤ) ^ 2 % 4 = 0 ∨ D / (q : ℤ) ^ 2 % 4 = 1)) := by
  have hcop := cop_sq p q hp hq hpq
  constructor
  · rintro ⟨h1, h2⟩
    have hQ : (q : ℤ) ^ 2 ∣ D := hcop.dvd_of_dvd_mul_left h1
    rw [Int.mul_ediv_assoc _ hQ] at h2
    exact ⟨hQ, (dsc_aux p q hp hq hpq D hD hQ).1 h2⟩
  · rintro ⟨hQ, h2⟩
    refine ⟨dvd_mul_of_dvd_right hQ _, ?_⟩
    rw [Int.mul_ediv_assoc _ hQ]
    exact (dsc_aux p q hp hq hpq D hD hQ).2 h2

theorem kr_div (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (D : ℤ)
    (h : (p : ℤ) ^ 2 ∣ D) : kroneckerPrime (D / (p : ℤ) ^ 2) q = kroneckerPrime D q := by
  obtain ⟨a, rfl⟩ := h
  have hp0 : (p : ℤ) ^ 2 ≠ 0 := by have := hp.pos; positivity
  rw [Int.mul_ediv_cancel_left _ hp0, kr_mul_sq p q hp hq hpq]

theorem hp_comm (k p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (c : ℤ → ℚ) (D : ℤ) :
    heckePrime k p (heckePrime k q c) D = heckePrime k q (heckePrime k p c) D := by
  simp only [heckePrime]
  by_cases hD : D % 4 = 0 ∨ D % 4 = 1
  · rw [if_pos hD, if_pos hD, if_pos (dsc_sq_mul _ _ hD), if_pos (dsc_sq_mul _ _ hD), if_pos hD,
      if_pos hD]
    simp only [guard_eq p q hp hq hpq D hD, guard_eq q p hq hp (Ne.symm hpq) D hD]
    rw [kr_mul_sq p q hp hq hpq, kr_mul_sq q p hq hp (Ne.symm hpq),
      show (q : ℤ) ^ 2 * ((p : ℤ) ^ 2 * D) = (p : ℤ) ^ 2 * ((q : ℤ) ^ 2 * D) by ring]
    have hp0 : (0 : ℤ) ≤ (p : ℤ) ^ 2 := by positivity
    have hq0 : (0 : ℤ) ≤ (q : ℤ) ^ 2 := by positivity
    have eDiv : D / (p : ℤ) ^ 2 / (q : ℤ) ^ 2 = D / (q : ℤ) ^ 2 / (p : ℤ) ^ 2 := by
      rw [Int.ediv_ediv_of_nonneg hp0, Int.ediv_ediv_of_nonneg hq0, mul_comm]
    rw [eDiv]
    by_cases hG1 : (p : ℤ) ^ 2 ∣ D ∧ (D / (p : ℤ) ^ 2 % 4 = 0 ∨ D / (p : ℤ) ^ 2 % 4 = 1) <;>
    by_cases hG2 : (q : ℤ) ^ 2 ∣ D ∧ (D / (q : ℤ) ^ 2 % 4 = 0 ∨ D / (q : ℤ) ^ 2 % 4 = 1)
    · simp only [if_pos hG1, if_pos hG1.2, if_pos hG2, if_pos hG2.2]
      rw [kr_div p q hp hq hpq D hG1.1, kr_div q p hq hp (Ne.symm hpq) D hG2.1,
        Int.mul_ediv_assoc _ hG1.1, Int.mul_ediv_assoc _ hG2.1]
      by_cases hI : (p : ℤ) ^ 2 ∣ D / (q : ℤ) ^ 2 ∧
          (D / (q : ℤ) ^ 2 / (p : ℤ) ^ 2 % 4 = 0 ∨ D / (q : ℤ) ^ 2 / (p : ℤ) ^ 2 % 4 = 1)
      · have hI' := (dbl_dir q p hq hp D ⟨hG2, hI⟩).2
        rw [eDiv] at hI'
        simp only [if_pos hI, if_pos hI']
        ring
      · have hI' : ¬ ((q : ℤ) ^ 2 ∣ D / (p : ℤ) ^ 2 ∧
            (D / (q : ℤ) ^ 2 / (p : ℤ) ^ 2 % 4 = 0 ∨ D / (q : ℤ) ^ 2 / (p : ℤ) ^ 2 % 4 = 1)) := by
          intro h
          rw [← eDiv] at h
          exact hI (dbl_dir p q hp hq D ⟨hG1, h⟩).2
        simp only [if_neg hI', if_neg hI]
        ring
    · simp only [if_pos hG1, if_pos hG1.2, if_neg hG2]
      rw [kr_div p q hp hq hpq D hG1.1, Int.mul_ediv_assoc _ hG1.1]
      have hI' : ¬ ((q : ℤ) ^ 2 ∣ D / (p : ℤ) ^ 2 ∧
            (D / (q : ℤ) ^ 2 / (p : ℤ) ^ 2 % 4 = 0 ∨ D / (q : ℤ) ^ 2 / (p : ℤ) ^ 2 % 4 = 1)) := by
        intro h
        rw [← eDiv] at h
        exact hG2 (dbl_dir p q hp hq D ⟨hG1, h⟩).1
      simp only [if_neg hI']
      ring
    · simp only [if_neg hG1, if_pos hG2, if_pos hG2.2]
      rw [kr_div q p hq hp (Ne.symm hpq) D hG2.1, Int.mul_ediv_assoc _ hG2.1]
      have hI' : ¬ ((p : ℤ) ^ 2 ∣ D / (q : ℤ) ^ 2 ∧
            (D / (q : ℤ) ^ 2 / (p : ℤ) ^ 2 % 4 = 0 ∨ D / (q : ℤ) ^ 2 / (p : ℤ) ^ 2 % 4 = 1)) := by
        intro h
        exact hG1 (dbl_dir q p hq hp D ⟨hG2, h⟩).1
      simp only [if_neg hI']
      ring
    · simp only [if_neg hG1, if_neg hG2]
      ring
  · rw [if_neg hD, if_neg hD]

def filt (c : ℤ → ℚ) : ℤ → ℚ := fun D => if D % 4 = 0 ∨ D % 4 = 1 then c D else 0

theorem hp_filt_out (k p : ℕ) (c : ℤ → ℚ) : filt (heckePrime k p c) = heckePrime k p c := by
  funext D; simp only [filt, heckePrime]; split_ifs <;> simp_all

theorem hp_filt_in (k p : ℕ) (hp : p.Prime) (c : ℤ → ℚ) :
    heckePrime k p (filt c) = heckePrime k p c := by
  funext D
  simp only [heckePrime, filt]
  by_cases hD : D % 4 = 0 ∨ D % 4 = 1
  · rw [if_pos hD, if_pos hD, if_pos hD, if_pos (dsc_sq_mul _ _ hD)]
    by_cases hG : (p : ℤ) ^ 2 ∣ D ∧ (D / (p : ℤ) ^ 2 % 4 = 0 ∨ D / (p : ℤ) ^ 2 % 4 = 1)
    · simp only [if_pos hG, if_pos hG.2]
    · simp only [if_neg hG]
  · rw [if_neg hD, if_neg hD]

theorem hp_lin (k p : ℕ) (f g : ℤ → ℚ) (x : ℚ) :
    heckePrime k p (fun D => f D - x * g D) = fun D => heckePrime k p f D - x * heckePrime k p g D := by
  funext D
  simp only [heckePrime]
  split_ifs <;> ring

theorem filt_lin (f g : ℤ → ℚ) (x : ℚ) :
    filt (fun D => f D - x * g D) = fun D => filt f D - x * filt g D := by
  funext D; simp only [filt]; split_ifs <;> ring

theorem hpp_zero (k p : ℕ) (f : ℤ → ℚ) : heckePrimePow k p 0 f = filt f := by
  funext D; rfl

theorem hpp_one (k p : ℕ) (f : ℤ → ℚ) : heckePrimePow k p 1 f = heckePrime k p f := by
  funext D; rfl

theorem hpp_two (k p a : ℕ) (f : ℤ → ℚ) : heckePrimePow k p (a + 2) f =
    fun D => heckePrime k p (heckePrimePow k p (a + 1) f) D -
      ((p : ℚ) ^ (2 * k - 3)) * heckePrimePow k p a f D := by
  funext D; rfl

theorem op_comm_hpp (k p : ℕ) (S : (ℤ → ℚ) → (ℤ → ℚ))
    (h1 : ∀ f, S (heckePrime k p f) = heckePrime k p (S f))
    (h2 : ∀ f, S (filt f) = filt (S f))
    (h3 : ∀ f g x, S (fun D => f D - x * g D) = fun D => S f D - x * S g D) :
    ∀ a f, S (heckePrimePow k p a f) = heckePrimePow k p a (S f) := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a IH =>
    intro f
    match a, IH with
    | 0, _ => rw [hpp_zero, hpp_zero, h2]
    | 1, _ => rw [hpp_one, hpp_one, h1]
    | a + 2, IH =>
      rw [hpp_two, hpp_two, h3, h1, IH (a + 1) (by omega), IH a (by omega)]

theorem hpp_filt_out (k p : ℕ) (a : ℕ) (f : ℤ → ℚ) :
    filt (heckePrimePow k p a f) = heckePrimePow k p a f := by
  match a with
  | 0 => rw [hpp_zero]; funext D; simp only [filt]; split_ifs <;> rfl
  | 1 => rw [hpp_one, hp_filt_out]
  | a + 2 =>
    rw [hpp_two, filt_lin, hp_filt_out, hpp_filt_out k p a f]

theorem hpp_lin (k p a : ℕ) (f g : ℤ → ℚ) (x : ℚ) :
    heckePrimePow k p a (fun D => f D - x * g D) =
      fun D => heckePrimePow k p a f D - x * heckePrimePow k p a g D := by
  induction a using Nat.strong_induction_on generalizing f g with
  | _ a IH =>
    match a, IH with
    | 0, _ => rw [hpp_zero, hpp_zero, hpp_zero, filt_lin]
    | 1, _ => rw [hpp_one, hpp_one, hpp_one, hp_lin]
    | a + 2, IH =>
      rw [hpp_two, hpp_two, hpp_two, IH (a + 1) (by omega), hp_lin, IH a (by omega)]
      funext D; ring

theorem hpp_filt_in (k p : ℕ) (hp : p.Prime) (a : ℕ) (f : ℤ → ℚ) :
    heckePrimePow k p a (filt f) = heckePrimePow k p a f := by
  induction a using Nat.strong_induction_on with
  | _ a IH =>
    match a, IH with
    | 0, _ => rw [hpp_zero, hpp_zero]; funext D; simp only [filt]; split_ifs <;> rfl
    | 1, _ => rw [hpp_one, hpp_one, hp_filt_in k p hp]
    | a + 2, IH => rw [hpp_two, hpp_two, IH (a + 1) (by omega), IH a (by omega)]

theorem hp_hpp_comm (k p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (b : ℕ)
    (f : ℤ → ℚ) : heckePrime k p (heckePrimePow k q b f) = heckePrimePow k q b (heckePrime k p f) :=
  op_comm_hpp k q (heckePrime k p)
    (fun f => funext fun D => hp_comm k p q hp hq hpq f D)
    (fun f => by rw [hp_filt_in k p hp, hp_filt_out])
    (fun f g x => hp_lin k p f g x) b f

theorem hpp_comm (k p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (a b : ℕ)
    (f : ℤ → ℚ) :
    heckePrimePow k p a (heckePrimePow k q b f) = heckePrimePow k q b (heckePrimePow k p a f) :=
  (op_comm_hpp k p (heckePrimePow k q b)
    (fun f => (hp_hpp_comm k p q hp hq hpq b f).symm)
    (fun f => by rw [hpp_filt_in k q hq, hpp_filt_out])
    (fun f g x => hpp_lin k q b f g x) a f).symm

theorem fold_filt (k N : ℕ) : ∀ (l : List ℕ) (init : ℤ → ℚ), filt init = init →
    filt (l.foldl (fun acc p => heckePrimePow k p (N.factorization p) acc) init) =
      l.foldl (fun acc p => heckePrimePow k p (N.factorization p) acc) init
  | [], _, h => h
  | p :: l, init, _ => fold_filt k N l _ (hpp_filt_out k p _ init)

theorem heckeOp_filt (k n : ℕ) (c : ℤ → ℚ) : filt (heckeOp k n c) = heckeOp k n c :=
  fold_filt k n _ (filt c) (by funext D; simp only [filt]; split_ifs <;> rfl)

theorem fac_eq (m n p : ℕ) (hm : m ≠ 0) (hn : n ≠ 0) (hmn : Nat.Coprime m n)
    (hp : p ∈ n.primeFactors) : (m * n).factorization p = n.factorization p := by
  rw [Nat.factorization_mul hm hn, Finsupp.add_apply]
  have : ¬ p ∣ m := by
    intro h
    have hp' := Nat.prime_of_mem_primeFactors hp
    have h2 : p ∣ Nat.gcd m n := Nat.dvd_gcd h (Nat.dvd_of_mem_primeFactors hp)
    rw [hmn] at h2
    exact hp'.one_lt.ne' (Nat.dvd_one.mp h2)
  rw [Nat.factorization_eq_zero_of_not_dvd this, zero_add]

theorem part2 (k : ℕ) (c : ℤ → ℚ) (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (hmn : Nat.Coprime m n)
    (D : ℤ) : heckeOp k (m * n) c D = heckeOp k m (heckeOp k n c) D := by
  have hm0 : m ≠ 0 := by omega
  have hn0 : n ≠ 0 := by omega
  have hperm : List.Perm ((m * n).primeFactors.sort (· ≤ ·))
      (n.primeFactors.sort (· ≤ ·) ++ m.primeFactors.sort (· ≤ ·)) := by
    apply List.perm_of_nodup_nodup_toFinset_eq (Finset.sort_nodup _ _)
    · rw [List.nodup_append]
      refine ⟨Finset.sort_nodup _ _, Finset.sort_nodup _ _, ?_⟩
      intro a ha b hb hab
      subst hab
      rw [Finset.mem_sort] at ha hb
      exact Finset.disjoint_left.mp hmn.disjoint_primeFactors hb ha
    · rw [List.toFinset_append, Finset.sort_toFinset, Finset.sort_toFinset, Finset.sort_toFinset,
        Nat.primeFactors_mul hm0 hn0, Finset.union_comm]
  have hcomm : ∀ x ∈ (m * n).primeFactors.sort (· ≤ ·), ∀ y ∈ (m * n).primeFactors.sort (· ≤ ·),
      ∀ z : ℤ → ℚ,
      heckePrimePow k y ((m * n).factorization y)
        (heckePrimePow k x ((m * n).factorization x) z) =
      heckePrimePow k x ((m * n).factorization x)
        (heckePrimePow k y ((m * n).factorization y) z) := by
    intro x hx y hy z
    rw [Finset.mem_sort] at hx hy
    by_cases hxy : x = y
    · subst hxy; rfl
    · exact hpp_comm k y x (Nat.prime_of_mem_primeFactors hy) (Nat.prime_of_mem_primeFactors hx)
        (Ne.symm hxy) _ _ z
  have e1 : heckeOp k (m * n) c = heckeOp k m (heckeOp k n c) := by
    show List.foldl _ _ _ = List.foldl _ _ _
    rw [hperm.foldl_eq' hcomm, List.foldl_append]
    rw [List.foldl_ext _ (fun acc p => heckePrimePow k p (m.factorization p) acc) _
      (l := m.primeFactors.sort (· ≤ ·)) (fun a b hb => by
        rw [Finset.mem_sort] at hb
        rw [mul_comm m n, fac_eq n m b hn0 hm0 hmn.symm hb])]
    rw [List.foldl_ext _ (fun acc p => heckePrimePow k p (n.factorization p) acc) _
      (l := n.primeFactors.sort (· ≤ ·)) (fun a b hb => by rw [Finset.mem_sort] at hb; rw [fac_eq m n b hm0 hn0 hmn hb])]
    have h2 := heckeOp_filt k n c
    unfold heckeOp at h2 ⊢
    congr 1
    exact h2.symm
  rw [e1]

end OMA.X151W4c

namespace OMA.X152W6

open OMA.S_mo_322761 OMA.X148W4b OMA.X151W4c

def rho (p n : ℕ) (E : ℤ) : ℕ :=
  ((Finset.range (2 * p ^ n)).filter (fun s : ℕ => 4 * (p : ℤ) ^ n ∣ (s : ℤ) ^ 2 - E)).card

theorem card_scale (M R : ℕ) (hM : 0 < M) (Q : ℕ → Prop) [DecidablePred Q] :
    ((Finset.range (M * R)).filter (fun s => M ∣ s ∧ Q s)).card =
      ((Finset.range R).filter (fun s => Q (M * s))).card := by
  symm
  apply Finset.card_bij (fun s _ => M * s)
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_range] at hs ⊢
    exact ⟨(Nat.mul_lt_mul_left hM).mpr hs.1, dvd_mul_right _ _, hs.2⟩
  · intro a _ b _ h; exact Nat.eq_of_mul_eq_mul_left hM h
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_range] at hs
    obtain ⟨h1, ⟨t, rfl⟩, h2⟩ := hs
    refine ⟨t, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨lt_of_mul_lt_mul_left h1 (Nat.zero_le _), h2⟩

theorem period_iter (L : ℕ) (P : ℕ → Prop) (hP : ∀ s, P (s + L) ↔ P s) :
    ∀ t s, P (L * t + s) ↔ P s := by
  intro t
  induction t with
  | zero => intro s; simp
  | succ t ih => intro s; rw [show L * (t + 1) + s = (L * t + s) + L by ring, hP, ih]

theorem card_period (L t : ℕ) (P : ℕ → Prop) [DecidablePred P] (hP : ∀ s, P (s + L) ↔ P s) :
    ((Finset.range (L * t)).filter P).card = t * ((Finset.range L).filter P).card := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.card_filter, show L * (t + 1) = L * t + L by ring, Finset.sum_range_add,
      ← Finset.card_filter, ih, Finset.card_filter]
    have : ∀ x ∈ Finset.range L, (if P (L * t + x) then 1 else 0) = (if P x then 1 else 0) :=
      fun x _ => if_congr (period_iter L P hP t x) rfl rfl
    rw [Finset.sum_congr rfl this]
    ring

theorem sum_blocks (L t : ℕ) (f : ℕ → ℕ) :
    ∑ x ∈ Finset.range (L * t), f x = ∑ i ∈ Finset.range t, ∑ s ∈ Finset.range L, f (L * i + s) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show L * (t + 1) = L * t + L by ring, Finset.sum_range_add, ih, Finset.sum_range_succ]

theorem lin_count (p : ℕ) (hp : p.Prime) (u x : ℤ) (hx : ¬ (p : ℤ) ∣ x) :
    ((Finset.range p).filter (fun i : ℕ => (p : ℤ) ∣ u + x * i)).card = 1 := by
  have := Fact.mk hp
  have hx' : (x : ZMod p) ≠ 0 := by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  rw [Finset.card_eq_one]
  refine ⟨((-(u : ZMod p)) * (x : ZMod p)⁻¹).val, ?_⟩
  ext i
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
  constructor
  · rintro ⟨hi, hd⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hd
    push_cast at hd
    have : (i : ZMod p) = -(u : ZMod p) * (x : ZMod p)⁻¹ := by
      field_simp
      linear_combination hd
    rw [← this, ZMod.val_natCast, Nat.mod_eq_of_lt hi]
  · rintro rfl
    refine ⟨ZMod.val_lt _, ?_⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val]
    field_simp
    ring

theorem rho_zero (p : ℕ) (E : ℤ) (hE : E % 4 = 0 ∨ E % 4 = 1) : rho p 0 E = 1 := by
  unfold rho
  rw [Finset.card_eq_one]
  simp only [pow_zero, mul_one]
  rcases hE with h | h
  · refine ⟨0, ?_⟩
    ext s
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      interval_cases s
      · rfl
      · exfalso; push_cast at h2; omega
    · rintro rfl; push_cast; refine ⟨by norm_num, ?_⟩; omega
  · refine ⟨1, ?_⟩
    ext s
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      interval_cases s
      · exfalso; push_cast at h2; omega
      · rfl
    · rintro rfl; push_cast; refine ⟨by norm_num, ?_⟩; omega

theorem rho_nd (p n : ℕ) (E : ℤ) (hE : ¬ (E % 4 = 0 ∨ E % 4 = 1)) : rho p n E = 0 := by
  unfold rho
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro s _ h
  have := dvd_trans (Dvd.intro _ rfl) h
  have h2 := sq_mod4 (s : ℤ)
  omega

theorem rho_one (p : ℕ) (hp : p.Prime) (E : ℤ) (hE : E % 4 = 0 ∨ E % 4 = 1) :
    (rho p 1 E : ℤ) = kroneckerPrime E p + 1 := by
  rw [← count_all p hp E hE, rho]
  simp only [pow_one]

end OMA.X152W6

namespace OMA.X152W6

open OMA.S_mo_322761 OMA.X148W4b OMA.X151W4c

theorem pdvd_of_sq (p : ℕ) (hp : p.Prime) (s : ℤ) (h : (p : ℤ) ∣ s ^ 2) : (p : ℤ) ∣ s :=
  (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow h

theorem rho_sq (p : ℕ) (hp : p.Prime) (n : ℕ) (E : ℤ) (hE : (p : ℤ) ^ 2 ∣ E) :
    rho p (n + 2) E = p * rho p n (E / (p : ℤ) ^ 2) := by
  obtain ⟨F, rfl⟩ := hE
  have hp0 : (p : ℤ) ^ 2 ≠ 0 := by have := hp.pos; positivity
  rw [Int.mul_ediv_cancel_left _ hp0]
  unfold rho
  have e1 : ((Finset.range (2 * p ^ (n + 2))).filter
      (fun s : ℕ => 4 * (p : ℤ) ^ (n + 2) ∣ (s : ℤ) ^ 2 - (p : ℤ) ^ 2 * F)) =
      ((Finset.range (p * (2 * p ^ (n + 1)))).filter
      (fun s : ℕ => p ∣ s ∧ 4 * (p : ℤ) ^ (n + 2) ∣ (s : ℤ) ^ 2 - (p : ℤ) ^ 2 * F)) := by
    rw [show p * (2 * p ^ (n + 1)) = 2 * p ^ (n + 2) by ring]
    apply Finset.filter_congr
    intro s _
    constructor
    · intro h
      refine ⟨?_, h⟩
      have h1 : (p : ℤ) ∣ (s : ℤ) ^ 2 - (p : ℤ) ^ 2 * F :=
        dvd_trans ⟨4 * (p : ℤ) ^ (n + 1), by ring⟩ h
      have h2 : (p : ℤ) ∣ (s : ℤ) ^ 2 := by
        have := dvd_add h1 (show (p : ℤ) ∣ (p : ℤ) ^ 2 * F from ⟨p * F, by ring⟩)
        simpa using this
      exact Int.natCast_dvd_natCast.mp (pdvd_of_sq p hp _ h2)
    · exact fun h => h.2
  rw [e1, card_scale p _ hp.pos]
  have e2 : ((Finset.range (2 * p ^ (n + 1))).filter
      (fun s : ℕ => 4 * (p : ℤ) ^ (n + 2) ∣ ((p * s : ℕ) : ℤ) ^ 2 - (p : ℤ) ^ 2 * F)) =
      ((Finset.range (2 * p ^ n * p)).filter
      (fun s : ℕ => 4 * (p : ℤ) ^ n ∣ (s : ℤ) ^ 2 - F)) := by
    rw [show 2 * p ^ n * p = 2 * p ^ (n + 1) by ring]
    apply Finset.filter_congr
    intro s _
    push_cast
    rw [show ((p : ℤ) * s) ^ 2 - (p : ℤ) ^ 2 * F = (p : ℤ) ^ 2 * ((s : ℤ) ^ 2 - F) by ring,
      show 4 * (p : ℤ) ^ (n + 2) = (p : ℤ) ^ 2 * (4 * (p : ℤ) ^ n) by ring]
    exact mul_dvd_mul_iff_left hp0
  rw [e2, card_period]
  intro s
  push_cast
  rw [show ((s : ℤ) + 2 * (p : ℤ) ^ n) ^ 2 - F =
    ((s : ℤ) ^ 2 - F) + 4 * (p : ℤ) ^ n * (s + (p : ℤ) ^ n) by ring]
  exact (dvd_add_left (dvd_mul_right _ _))

theorem rho_ram (p : ℕ) (hp : p.Prime) (n : ℕ) (E : ℤ) (h1 : (p : ℤ) ∣ E)
    (h2 : ¬ (p : ℤ) ^ 2 ∣ E) : rho p (n + 2) E = 0 := by
  unfold rho
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro s _ h
  have hd1 : (p : ℤ) ∣ (s : ℤ) ^ 2 - E := dvd_trans ⟨4 * (p : ℤ) ^ (n + 1), by ring⟩ h
  have hs : (p : ℤ) ∣ (s : ℤ) := pdvd_of_sq p hp _ (by simpa using dvd_add hd1 h1)
  have hd2 : (p : ℤ) ^ 2 ∣ (s : ℤ) ^ 2 - E := dvd_trans ⟨4 * (p : ℤ) ^ n, by ring⟩ h
  have hs2 : (p : ℤ) ^ 2 ∣ (s : ℤ) ^ 2 := pow_dvd_pow_of_dvd hs 2
  exact h2 (by simpa using dvd_sub hs2 hd2)

theorem rho_unit (p : ℕ) (hp : p.Prime) (n : ℕ) (E : ℤ) (hE : ¬ (p : ℤ) ∣ E) :
    rho p (n + 2) E = rho p (n + 1) E := by
  unfold rho
  rw [Finset.card_filter, Finset.card_filter,
    show 2 * p ^ (n + 2) = 2 * p ^ (n + 1) * p by ring, sum_blocks, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  have key : ∀ i : ℕ, ((((2 * p ^ (n + 1) * i + s : ℕ) : ℤ) ^ 2 - E) =
      ((s : ℤ) ^ 2 - E) + 4 * (p : ℤ) ^ (n + 1) * ((s : ℤ) * i + (p : ℤ) ^ (n + 1) * i ^ 2)) := by
    intro i; push_cast; ring
  by_cases hQ : 4 * (p : ℤ) ^ (n + 1) ∣ (s : ℤ) ^ 2 - E
  · rw [if_pos hQ]
    obtain ⟨u, hu⟩ := hQ
    have hsp : ¬ (p : ℤ) ∣ (s : ℤ) := by
      intro h
      apply hE
      have h1 : (p : ℤ) ∣ (s : ℤ) ^ 2 - E := by rw [hu]; exact ⟨4 * (p : ℤ) ^ n * u, by ring⟩
      have h2 : (p : ℤ) ∣ (s : ℤ) ^ 2 := dvd_pow h two_ne_zero
      simpa using dvd_sub h2 h1
    rw [← Finset.card_filter]
    have hfc : ((Finset.range p).filter
        (fun i : ℕ => 4 * (p : ℤ) ^ (n + 2) ∣ (((2 * p ^ (n + 1) * i + s : ℕ) : ℤ) ^ 2 - E))) =
        ((Finset.range p).filter (fun i : ℕ => (p : ℤ) ∣ u + s * i)) := by
      apply Finset.filter_congr
      intro i _
      rw [key, hu, ← mul_add, show 4 * (p : ℤ) ^ (n + 2) = 4 * (p : ℤ) ^ (n + 1) * p by ring]
      have h0 : 4 * (p : ℤ) ^ (n + 1) ≠ 0 := by have := hp.pos; positivity
      rw [mul_dvd_mul_iff_left h0]
      rw [show u + ((s : ℤ) * i + (p : ℤ) ^ (n + 1) * i ^ 2) =
        (u + s * i) + (p : ℤ) * ((p : ℤ) ^ n * i ^ 2) by ring]
      exact dvd_add_left (dvd_mul_right _ _)
    rw [hfc, lin_count p hp u s hsp]
  · rw [if_neg hQ]
    apply Finset.sum_eq_zero
    intro i _
    rw [if_neg]
    intro h
    apply hQ
    rw [key] at h
    have h' := dvd_trans (show 4 * (p : ℤ) ^ (n + 1) ∣ 4 * (p : ℤ) ^ (n + 2) from ⟨(p : ℤ), by ring⟩) h
    exact (dvd_add_left (dvd_mul_right _ _)).mp h'

theorem rho_gen (p : ℕ) (hp : p.Prime) (m l : ℕ) (D : ℤ) :
    ((Finset.range (p ^ m * (2 * p ^ l))).filter
      (fun s : ℕ => p ^ m ∣ s ∧ 4 * (p : ℤ) ^ (2 * m + l) ∣ (s : ℤ) ^ 2 - D)).card =
      if (p : ℤ) ^ (2 * m) ∣ D then rho p l (D / (p : ℤ) ^ (2 * m)) else 0 := by
  rw [card_scale _ _ (pow_pos hp.pos m)]
  have hp0 : (p : ℤ) ^ (2 * m) ≠ 0 := by have := hp.pos; positivity
  split_ifs with h
  · obtain ⟨F, rfl⟩ := h
    rw [Int.mul_ediv_cancel_left _ hp0, rho]
    congr 1
    apply Finset.filter_congr
    intro s _
    push_cast
    rw [show ((p : ℤ) ^ m * s) ^ 2 - (p : ℤ) ^ (2 * m) * F = (p : ℤ) ^ (2 * m) * ((s : ℤ) ^ 2 - F) by
      ring, show 4 * (p : ℤ) ^ (2 * m + l) = (p : ℤ) ^ (2 * m) * (4 * (p : ℤ) ^ l) by ring]
    exact mul_dvd_mul_iff_left hp0
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro s _ hs
    apply h
    push_cast at hs
    have h1 : (p : ℤ) ^ (2 * m) ∣ ((p : ℤ) ^ m * s) ^ 2 - D := dvd_trans ⟨4 * (p : ℤ) ^ l, by ring⟩ hs
    have h2 : (p : ℤ) ^ (2 * m) ∣ ((p : ℤ) ^ m * s) ^ 2 := ⟨(s : ℤ) ^ 2, by ring⟩
    simpa using dvd_sub h2 h1

end OMA.X152W6

namespace OMA.X152W6

open OMA.S_mo_322761 OMA.X148W4b OMA.X151W4c

theorem gcd_one_iff (p : ℕ) (hp : p.Prime) (E : ℤ) : Int.gcd E p = 1 ↔ ¬ (p : ℤ) ∣ E := by
  rw [← Int.isCoprime_iff_gcd_eq_one, isCoprime_comm]
  exact _root_.Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hp)

theorem kr_zero (p : ℕ) (hp : p.Prime) (E : ℤ) (h : (p : ℤ) ∣ E) : kroneckerPrime E p = 0 := by
  unfold kroneckerPrime
  by_cases h2 : p = 2
  · subst h2
    have : E % 2 = 0 := by omega
    simp [this]
  · rw [if_neg h2]
    have := NeZero.mk hp.ne_zero
    rw [jacobiSym.eq_zero_iff_not_coprime, Ne, gcd_one_iff p hp]
    exact not_not.mpr h

theorem kr_sq (p : ℕ) (hp : p.Prime) (E : ℤ) (h : ¬ (p : ℤ) ∣ E) :
    kroneckerPrime E p * kroneckerPrime E p = 1 := by
  unfold kroneckerPrime
  by_cases h2 : p = 2
  · subst h2
    have : E % 2 ≠ 0 := by omega
    simp only [if_true, if_neg this]
    split_ifs <;> norm_num
  · rw [if_neg h2, ← pow_two]
    exact jacobiSym.sq_one ((gcd_one_iff p hp E).mpr h)

theorem rho_one_eq (p : ℕ) (hp : p.Prime) (E : ℤ) (hE : E % 4 = 0 ∨ E % 4 = 1) :
    (rho p 1 E : ℚ) = kroneckerPrime E p + 1 := by
  exact_mod_cast rho_one p hp E hE

theorem rho_unit_all (p : ℕ) (hp : p.Prime) (E : ℤ) (hE : ¬ (p : ℤ) ∣ E) :
    ∀ n, rho p (n + 1) E = rho p 1 E := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [rho_unit p hp n E hE, ih]

theorem not_disc_div (p : ℕ) (E : ℤ) (h2 : (p : ℤ) ^ 2 ∣ E)
    (hg : ¬ ((p : ℤ) ^ 2 ∣ E ∧ ((E / (p : ℤ) ^ 2) % 4 = 0 ∨ (E / (p : ℤ) ^ 2) % 4 = 1))) :
    ¬ ((E / (p : ℤ) ^ 2) % 4 = 0 ∨ (E / (p : ℤ) ^ 2) % 4 = 1) := fun h => hg ⟨h2, h⟩

theorem rho_rec (p : ℕ) (hp : p.Prime) (n : ℕ) (E : ℤ) (hE : E % 4 = 0 ∨ E % 4 = 1) :
    (rho p (n + 2) E : ℚ) = (kroneckerPrime E p : ℚ) * rho p (n + 1) E +
      (p : ℚ) * (if ((p : ℤ) ^ 2 ∣ E ∧ ((E / (p : ℤ) ^ 2) % 4 = 0 ∨ (E / (p : ℤ) ^ 2) % 4 = 1))
        then (rho p n (E / (p : ℤ) ^ 2) : ℚ) else 0) := by
  by_cases h1 : (p : ℤ) ∣ E
  · rw [kr_zero p hp E h1]
    by_cases h2 : (p : ℤ) ^ 2 ∣ E
    · rw [rho_sq p hp n E h2]
      split_ifs with hg
      · push_cast; ring
      · rw [rho_nd p n _ (not_disc_div p E h2 hg)]; simp
    · rw [rho_ram p hp n E h1 h2, if_neg (fun h => h2 h.1)]; simp
  · have hg : ¬ ((p : ℤ) ^ 2 ∣ E ∧ ((E / (p : ℤ) ^ 2) % 4 = 0 ∨ (E / (p : ℤ) ^ 2) % 4 = 1)) :=
      fun h => h1 (dvd_trans (dvd_pow_self _ two_ne_zero) h.1)
    rw [if_neg hg, rho_unit_all p hp E h1 (n + 1), rho_unit_all p hp E h1 n, rho_one_eq p hp E hE]
    have hk : (kroneckerPrime E p : ℚ) * kroneckerPrime E p = 1 := by
      exact_mod_cast kr_sq p hp E h1
    linear_combination -hk

def sig (p n : ℕ) (E : ℤ) : ℚ := ∑ i ∈ Finset.range (n + 1), (p : ℚ) ^ (n - i) * (rho p i E : ℚ)

theorem sig_succ (p n : ℕ) (E : ℤ) : sig p (n + 1) E = p * sig p n E + rho p (n + 1) E := by
  unfold sig
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [show n + 1 - i = (n - i) + 1 by omega, pow_succ]
  ring

theorem sig_nd (p n : ℕ) (E : ℤ) (hE : ¬ (E % 4 = 0 ∨ E % 4 = 1)) : sig p n E = 0 := by
  unfold sig
  apply Finset.sum_eq_zero
  intro i _
  rw [rho_nd p i E hE]; simp

theorem sig_zero (p : ℕ) (E : ℤ) (hE : E % 4 = 0 ∨ E % 4 = 1) : sig p 0 E = 1 := by
  simp [sig, rho_zero p E hE]

theorem sig_one (p : ℕ) (hp : p.Prime) (E : ℤ) (hE : E % 4 = 0 ∨ E % 4 = 1) :
    sig p 1 E = p + 1 + kroneckerPrime E p := by
  rw [sig_succ, sig_zero p E hE, rho_one_eq p hp E hE]; ring

theorem sig_M (p : ℕ) (hp : p.Prime) (E : ℤ) (hE : E % 4 = 0 ∨ E % 4 = 1) (n : ℕ) :
    sig p (n + 2) E = (p : ℚ) ^ (n + 2) + (p : ℚ) ^ (n + 1) +
      (kroneckerPrime E p : ℚ) * sig p (n + 1) E +
      (p : ℚ) * (if ((p : ℤ) ^ 2 ∣ E ∧ ((E / (p : ℤ) ^ 2) % 4 = 0 ∨ (E / (p : ℤ) ^ 2) % 4 = 1))
        then sig p n (E / (p : ℤ) ^ 2) else 0) := by
  induction n with
  | zero =>
    rw [sig_succ, sig_one p hp E hE, rho_rec p hp 0 E hE, rho_one_eq p hp E hE]
    split_ifs with hg
    · rw [sig_zero _ _ hg.2]
      rw [rho_zero _ _ hg.2]
      push_cast; ring
    · ring
  | succ n ih =>
    rw [sig_succ p (n + 2), rho_rec p hp (n + 1) E hE]
    have h2 := sig_succ p (n + 1) E
    split_ifs with hg
    · rw [if_pos hg] at ih
      have h3 := sig_succ p n (E / (p : ℤ) ^ 2)
      linear_combination (p : ℚ) * ih - (kroneckerPrime E p : ℚ) * h2 - (p : ℚ) * h3
    · rw [if_neg hg] at ih
      linear_combination (p : ℚ) * ih - (kroneckerPrime E p : ℚ) * h2

theorem sig_p2 (p : ℕ) (hp : p.Prime) (E : ℤ) (hE : E % 4 = 0 ∨ E % 4 = 1) (n : ℕ) :
    sig p (n + 2) ((p : ℤ) ^ 2 * E) = (p : ℚ) ^ (n + 2) + (p : ℚ) ^ (n + 1) + p * sig p n E := by
  have hE' := dsc_sq_mul (p : ℤ) E hE
  have hp0 : (p : ℤ) ^ 2 ≠ 0 := by have := hp.pos; positivity
  have hr : ∀ m, rho p (m + 2) ((p : ℤ) ^ 2 * E) = p * rho p m E := by
    intro m
    rw [rho_sq p hp m _ ⟨E, rfl⟩, Int.mul_ediv_cancel_left _ hp0]
  have h1 : (rho p 1 ((p : ℤ) ^ 2 * E) : ℚ) = 1 := by
    rw [rho_one_eq p hp _ hE', kr_zero p hp _ ⟨(p : ℤ) * E, by ring⟩]; simp
  induction n with
  | zero =>
    rw [sig_succ, sig_succ, sig_zero _ _ hE', h1, hr, sig_zero _ _ hE, rho_zero _ _ hE]
    push_cast; ring
  | succ n ih =>
    rw [sig_succ p (n + 2), ih, hr, sig_succ p n]
    push_cast; ring

theorem sig_p2_one (p : ℕ) (hp : p.Prime) (E : ℤ) (hE : E % 4 = 0 ∨ E % 4 = 1) :
    sig p 1 ((p : ℤ) ^ 2 * E) = p + 1 := by
  rw [sig_one p hp _ (dsc_sq_mul _ _ hE), kr_zero p hp _ ⟨(p : ℤ) * E, by ring⟩]; simp

end OMA.X152W6

namespace OMA.X152W6

open OMA.S_mo_322761 OMA.X148W4b OMA.X151W4c

def coefA (k p a r : ℕ) (E : ℤ) : ℚ :=
  if r ≤ a then ((p : ℚ) ^ (k - 2)) ^ (a - r) * sig p (a - r) E else 0

def coefB (k p a q : ℕ) (E : ℤ) : ℚ :=
  if q + 1 ≤ a then ((p : ℚ) ^ (k - 2)) ^ (a + q + 1) * (p : ℚ) ^ (q + 1) *
    (if (p : ℤ) ^ (2 * (q + 1)) ∣ E then sig p (a - q - 1) (E / (p : ℤ) ^ (2 * (q + 1))) else 0)
  else 0

theorem coefA_eq (k p a r n : ℕ) (E : ℤ) (h : a = r + n) :
    coefA k p a r E = ((p : ℚ) ^ (k - 2)) ^ n * sig p n E := by
  rw [coefA, if_pos (by omega), show a - r = n by omega]

theorem coefA_out (k p a r : ℕ) (E : ℤ) (h : a < r) : coefA k p a r E = 0 := by
  rw [coefA, if_neg (by omega)]

theorem coefB_eq (k p a q n : ℕ) (E : ℤ) (h : a = q + 1 + n) :
    coefB k p a q E = ((p : ℚ) ^ (k - 2)) ^ (2 * q + 2 + n) * (p : ℚ) ^ (q + 1) *
      (if (p : ℤ) ^ (2 * (q + 1)) ∣ E then sig p n (E / (p : ℤ) ^ (2 * (q + 1))) else 0) := by
  rw [coefB, if_pos (by omega), show a - q - 1 = n by omega, show a + q + 1 = 2 * q + 2 + n by omega]

theorem coefB_out (k p a q : ℕ) (E : ℤ) (h : a ≤ q) : coefB k p a q E = 0 := by
  rw [coefB, if_neg (by omega)]

theorem kr_coefB (k p a q : ℕ) (hp : p.Prime) (E : ℤ) :
    (kroneckerPrime E p : ℚ) * coefB k p a q E = 0 := by
  by_cases h : (p : ℤ) ∣ E
  · rw [kr_zero p hp E h]; simp
  · rw [coefB]
    split_ifs with h1 h2
    · exfalso; exact h (dvd_trans (dvd_pow_self _ (by omega)) h2)
    · simp
    · simp

theorem p2_div (p : ℕ) (hp : p.Prime) (D : ℤ) (q : ℕ) :
    (p : ℤ) ^ 2 * D / (p : ℤ) ^ (2 * (q + 2)) = D / (p : ℤ) ^ (2 * (q + 1)) := by
  have hp0 : (0 : ℤ) < (p : ℤ) ^ 2 := by have := hp.pos; positivity
  rw [show (p : ℤ) ^ (2 * (q + 2)) = (p : ℤ) ^ 2 * (p : ℤ) ^ (2 * (q + 1)) by ring,
    Int.mul_ediv_mul_of_pos _ _ hp0]

theorem p2_dvd (p : ℕ) (hp : p.Prime) (D : ℤ) (q : ℕ) :
    (p : ℤ) ^ (2 * (q + 2)) ∣ (p : ℤ) ^ 2 * D ↔ (p : ℤ) ^ (2 * (q + 1)) ∣ D := by
  have hp0 : (p : ℤ) ^ 2 ≠ 0 := by have := hp.pos; positivity
  rw [show (p : ℤ) ^ (2 * (q + 2)) = (p : ℤ) ^ 2 * (p : ℤ) ^ (2 * (q + 1)) by ring]
  exact mul_dvd_mul_iff_left hp0

theorem div_div_p2 (p : ℕ) (D : ℤ) (q : ℕ) :
    D / (p : ℤ) ^ 2 / (p : ℤ) ^ (2 * (q + 1)) = D / (p : ℤ) ^ (2 * (q + 2)) := by
  rw [Int.ediv_ediv_of_nonneg (by positivity)]
  congr 1; ring

theorem GA (p n : ℕ) (D : ℤ) :
    (if ((p : ℤ) ^ 2 ∣ D ∧ ((D / (p : ℤ) ^ 2) % 4 = 0 ∨ (D / (p : ℤ) ^ 2) % 4 = 1))
      then sig p n (D / (p : ℤ) ^ 2) else 0) =
    if (p : ℤ) ^ (2 * (0 + 1)) ∣ D then sig p n (D / (p : ℤ) ^ (2 * (0 + 1))) else 0 := by
  simp only [zero_add, mul_one]
  by_cases h : (p : ℤ) ^ 2 ∣ D
  · rw [if_pos h]
    by_cases h2 : (D / (p : ℤ) ^ 2) % 4 = 0 ∨ (D / (p : ℤ) ^ 2) % 4 = 1
    · rw [if_pos ⟨h, h2⟩]
    · rw [if_neg (fun hh => h2 hh.2), sig_nd p n _ h2]
  · rw [if_neg h, if_neg (fun hh => h hh.1)]

theorem GB (p n : ℕ) (hp : p.Prime) (D : ℤ) (q : ℕ) :
    (if ((p : ℤ) ^ 2 ∣ D ∧ ((D / (p : ℤ) ^ 2) % 4 = 0 ∨ (D / (p : ℤ) ^ 2) % 4 = 1))
      then (if (p : ℤ) ^ (2 * (q + 1)) ∣ D / (p : ℤ) ^ 2 then
        sig p n (D / (p : ℤ) ^ 2 / (p : ℤ) ^ (2 * (q + 1))) else 0) else 0) =
    if (p : ℤ) ^ (2 * (q + 2)) ∣ D then sig p n (D / (p : ℤ) ^ (2 * (q + 2))) else 0 := by
  rw [div_div_p2]
  have hp0 : (p : ℤ) ^ 2 ≠ 0 := by have := hp.pos; positivity
  by_cases h : (p : ℤ) ^ (2 * (q + 2)) ∣ D
  · rw [if_pos h]
    have h2 : (p : ℤ) ^ 2 ∣ D := dvd_trans ⟨(p : ℤ) ^ (2 * (q + 1)), by ring⟩ h
    obtain ⟨Y, rfl⟩ := h2
    rw [Int.mul_ediv_cancel_left _ hp0]
    have h3 : (p : ℤ) ^ (2 * (q + 1)) ∣ Y := (p2_dvd p hp Y q).mp h
    by_cases hY : Y % 4 = 0 ∨ Y % 4 = 1
    · rw [if_pos ⟨⟨Y, rfl⟩, hY⟩, if_pos h3]
    · rw [if_neg (fun hh => hY hh.2)]
      obtain ⟨Z, rfl⟩ := h3
      have hZ : ¬ (Z % 4 = 0 ∨ Z % 4 = 1) := by
        intro hz
        apply hY
        have := dsc_sq_mul ((p : ℤ) ^ (q + 1)) Z hz
        rwa [← pow_mul, mul_comm (q + 1) 2] at this
      rw [sig_nd p n _ (by
        rw [show (p : ℤ) ^ 2 * ((p : ℤ) ^ (2 * (q + 1)) * Z) = (p : ℤ) ^ (2 * (q + 2)) * Z by ring,
          Int.mul_ediv_cancel_left _ (by have := hp.pos; positivity)]
        exact hZ)]
  · rw [if_neg h]
    split_ifs with h1 h2
    · exfalso; apply h
      obtain ⟨Y, hY⟩ := h1.1
      rw [hY, Int.mul_ediv_cancel_left _ hp0] at h2
      rw [hY, p2_dvd p hp Y q]; exact h2
    · rfl
    · rfl

end OMA.X152W6

namespace OMA.X152W6

open OMA.S_mo_322761 OMA.X148W4b OMA.X151W4c

theorem p2_dvd' (p : ℕ) (hp : p.Prime) (D : ℤ) (m m' : ℕ) (h : m = m' + 1) :
    (p : ℤ) ^ (2 * m) ∣ (p : ℤ) ^ 2 * D ↔ (p : ℤ) ^ (2 * m') ∣ D := by
  have hp0 : (p : ℤ) ^ 2 ≠ 0 := by have := hp.pos; positivity
  rw [h, show (p : ℤ) ^ (2 * (m' + 1)) = (p : ℤ) ^ 2 * (p : ℤ) ^ (2 * m') by ring]
  exact mul_dvd_mul_iff_left hp0

theorem p2_div' (p : ℕ) (hp : p.Prime) (D : ℤ) (m m' : ℕ) (h : m = m' + 1) :
    (p : ℤ) ^ 2 * D / (p : ℤ) ^ (2 * m) = D / (p : ℤ) ^ (2 * m') := by
  have hp0 : (0 : ℤ) < (p : ℤ) ^ 2 := by have := hp.pos; positivity
  rw [h, show (p : ℤ) ^ (2 * (m' + 1)) = (p : ℤ) ^ 2 * (p : ℤ) ^ (2 * m') by ring,
    Int.mul_ediv_mul_of_pos _ _ hp0]

theorem div_div_p2' (p : ℕ) (D : ℤ) (m m' : ℕ) (h : m = m' + 1) :
    D / (p : ℤ) ^ 2 / (p : ℤ) ^ (2 * m') = D / (p : ℤ) ^ (2 * m) := by
  rw [Int.ediv_ediv_of_nonneg (by positivity), h]
  congr 1; ring

theorem IA (k p : ℕ) (hp : p.Prime) (b r : ℕ) (D : ℤ) (hD : D % 4 = 0 ∨ D % 4 = 1) :
    coefA k p (b + 2) (r + 1) D = coefA k p (b + 1) r ((p : ℤ) ^ 2 * D) +
      (p : ℚ) ^ (k - 2) * (kroneckerPrime D p : ℚ) * coefA k p (b + 1) (r + 1) D +
      (p : ℚ) * ((p : ℚ) ^ (k - 2)) ^ 2 *
        (if ((p : ℤ) ^ 2 ∣ D ∧ ((D / (p : ℤ) ^ 2) % 4 = 0 ∨ (D / (p : ℤ) ^ 2) % 4 = 1))
          then coefA k p (b + 1) (r + 2) (D / (p : ℤ) ^ 2) else 0) -
      (p : ℚ) * ((p : ℚ) ^ (k - 2)) ^ 2 * coefA k p b (r + 1) D := by
  have hD' := dsc_sq_mul (p : ℤ) D hD
  rcases (show b + 1 < r ∨ r = b + 1 ∨ r = b ∨ ∃ t, b = r + t + 1 by
    rcases Nat.lt_or_ge (b + 1) r with h | h
    · exact Or.inl h
    · rcases Nat.lt_or_ge r b with h' | h'
      · exact Or.inr (Or.inr (Or.inr ⟨b - r - 1, by omega⟩))
      · omega) with h | h | h | ⟨t, h⟩
  · rw [coefA_out k p (b + 2) (r + 1) D (by omega), coefA_out k p (b + 1) r _ (by omega),
      coefA_out k p (b + 1) (r + 1) D (by omega), coefA_out k p (b + 1) (r + 2) _ (by omega),
      coefA_out k p b (r + 1) D (by omega)]
    simp
  · subst h
    rw [coefA_eq k p (b + 2) (b + 1 + 1) 0 D (by omega), coefA_eq k p (b + 1) (b + 1) 0 _ (by omega),
      coefA_out k p (b + 1) (b + 1 + 1) D (by omega), coefA_out k p (b + 1) (b + 1 + 2) _ (by omega),
      coefA_out k p b (b + 1 + 1) D (by omega)]
    rw [sig_zero _ _ hD, sig_zero _ _ hD']
    simp
  · subst h
    rw [coefA_eq k p (r + 2) (r + 1) 1 D (by omega), coefA_eq k p (r + 1) r 1 _ (by omega),
      coefA_eq k p (r + 1) (r + 1) 0 D (by omega), coefA_out k p (r + 1) (r + 2) _ (by omega),
      coefA_out k p r (r + 1) D (by omega)]
    rw [sig_zero _ _ hD, sig_one p hp _ hD, sig_p2_one p hp _ hD]
    simp; ring
  · subst h
    rw [coefA_eq k p (r + t + 1 + 2) (r + 1) (t + 2) D (by omega),
      coefA_eq k p (r + t + 1 + 1) r (t + 2) _ (by omega),
      coefA_eq k p (r + t + 1 + 1) (r + 1) (t + 1) D (by omega),
      coefA_eq k p (r + t + 1 + 1) (r + 2) t _ (by omega),
      coefA_eq k p (r + t + 1) (r + 1) t D (by omega)]
    rw [sig_M p hp D hD t, sig_p2 p hp D hD t]
    split_ifs <;> ring

theorem IB (k p : ℕ) (hp : p.Prime) (b q : ℕ) (D : ℤ) (hD : D % 4 = 0 ∨ D % 4 = 1) :
    coefB k p (b + 2) (q + 1) D = coefB k p (b + 1) (q + 2) ((p : ℤ) ^ 2 * D) +
      (p : ℚ) ^ (k - 2) * (kroneckerPrime D p : ℚ) * coefB k p (b + 1) (q + 1) D +
      (p : ℚ) * ((p : ℚ) ^ (k - 2)) ^ 2 *
        (if ((p : ℤ) ^ 2 ∣ D ∧ ((D / (p : ℤ) ^ 2) % 4 = 0 ∨ (D / (p : ℤ) ^ 2) % 4 = 1))
          then coefB k p (b + 1) q (D / (p : ℤ) ^ 2) else 0) -
      (p : ℚ) * ((p : ℚ) ^ (k - 2)) ^ 2 * coefB k p b (q + 1) D := by
  rw [mul_assoc ((p : ℚ) ^ (k - 2)), kr_coefB k p _ _ hp, mul_zero, add_zero]
  have key : ∀ n, (b + 1 = q + 1 + n) →
      (p : ℚ) * ((p : ℚ) ^ (k - 2)) ^ 2 *
        (if ((p : ℤ) ^ 2 ∣ D ∧ ((D / (p : ℤ) ^ 2) % 4 = 0 ∨ (D / (p : ℤ) ^ 2) % 4 = 1))
          then coefB k p (b + 1) q (D / (p : ℤ) ^ 2) else 0) =
      ((p : ℚ) ^ (k - 2)) ^ (2 * (q + 1) + 2 + n) * (p : ℚ) ^ (q + 1 + 1) *
        (if (p : ℤ) ^ (2 * (q + 1 + 1)) ∣ D then sig p n (D / (p : ℤ) ^ (2 * (q + 1 + 1))) else 0) := by
    intro n hn
    rw [coefB_eq k p _ _ n _ hn]
    have := GB p n hp D q
    rw [show (if ((p : ℤ) ^ 2 ∣ D ∧ ((D / (p : ℤ) ^ 2) % 4 = 0 ∨ (D / (p : ℤ) ^ 2) % 4 = 1))
        then ((p : ℚ) ^ (k - 2)) ^ (2 * q + 2 + n) * (p : ℚ) ^ (q + 1) *
          (if (p : ℤ) ^ (2 * (q + 1)) ∣ D / (p : ℤ) ^ 2 then
            sig p n (D / (p : ℤ) ^ 2 / (p : ℤ) ^ (2 * (q + 1))) else 0) else 0) =
        ((p : ℚ) ^ (k - 2)) ^ (2 * q + 2 + n) * (p : ℚ) ^ (q + 1) *
        (if ((p : ℤ) ^ 2 ∣ D ∧ ((D / (p : ℤ) ^ 2) % 4 = 0 ∨ (D / (p : ℤ) ^ 2) % 4 = 1))
          then (if (p : ℤ) ^ (2 * (q + 1)) ∣ D / (p : ℤ) ^ 2 then
            sig p n (D / (p : ℤ) ^ 2 / (p : ℤ) ^ (2 * (q + 1))) else 0) else 0) by
      split_ifs <;> simp]
    rw [this]
    rw [show q + 1 + 1 = q + 2 from rfl]
    rw [show 2 * (q + 1) + 2 + n = (2 * q + 2 + n) + 2 by ring, pow_add]
    ring
  rcases (show b + 1 ≤ q ∨ (∃ t, b = q + t ∧ t ≤ 1) ∨ ∃ t, b = q + 2 + t by
    rcases Nat.lt_or_ge b q with h | h
    · exact Or.inl (by omega)
    · rcases Nat.lt_or_ge b (q + 2) with h' | h'
      · exact Or.inr (Or.inl ⟨b - q, by omega, by omega⟩)
      · exact Or.inr (Or.inr ⟨b - q - 2, by omega⟩)) with
    h | ⟨t, h, ht⟩ | ⟨t, h⟩
  · rw [coefB_out k p (b + 2) (q + 1) D (by omega), coefB_out k p (b + 1) (q + 2) _ (by omega),
      coefB_out k p (b + 1) q _ (by omega), coefB_out k p b (q + 1) _ (by omega)]
    simp
  · rw [key t (by omega), coefB_eq k p (b + 2) (q + 1) t D (by omega),
      coefB_out k p (b + 1) (q + 2) _ (by omega), coefB_out k p b (q + 1) _ (by omega)]
    ring
  · rw [key (t + 2) (by omega), coefB_eq k p (b + 2) (q + 1) (t + 2) D (by omega),
      coefB_eq k p (b + 1) (q + 2) t _ (by omega), coefB_eq k p b (q + 1) t _ (by omega)]
    simp only [p2_dvd' p hp D (q + 2 + 1) (q + 1 + 1) rfl, p2_div' p hp D (q + 2 + 1) (q + 1 + 1) rfl]
    rw [show 2 * (q + 2) + 2 + t = (2 * (q + 1) + 2 + t) + 2 by ring, pow_add,
      show q + 2 + 1 = (q + 1 + 1) + 1 from rfl, pow_succ (p : ℚ) (q + 1 + 1)]
    ring

theorem I0 (k p : ℕ) (hp : p.Prime) (b : ℕ) (D : ℤ) (hD : D % 4 = 0 ∨ D % 4 = 1) :
    coefA k p (b + 2) 0 D = coefB k p (b + 1) 0 ((p : ℤ) ^ 2 * D) +
      (p : ℚ) ^ (k - 2) * (kroneckerPrime D p : ℚ) * coefA k p (b + 1) 0 D +
      (p : ℚ) * ((p : ℚ) ^ (k - 2)) ^ 2 *
        (if ((p : ℤ) ^ 2 ∣ D ∧ ((D / (p : ℤ) ^ 2) % 4 = 0 ∨ (D / (p : ℤ) ^ 2) % 4 = 1))
          then coefA k p (b + 1) 1 (D / (p : ℤ) ^ 2) else 0) -
      (p : ℚ) * ((p : ℚ) ^ (k - 2)) ^ 2 * coefA k p b 0 D +
      ((p : ℚ) ^ (b + 2) + (p : ℚ) ^ (b + 1)) * ((p : ℚ) ^ (k - 2)) ^ (b + 2) := by
  have hp0 : (p : ℤ) ^ 2 ≠ 0 := by have := hp.pos; positivity
  rw [coefA_eq k p _ _ (b + 2) _ (by omega), coefB_eq k p _ _ b _ (by omega),
    coefA_eq k p _ _ (b + 1) _ (by omega), coefA_eq k p (b + 1) 1 b _ (by omega),
    coefA_eq k p b 0 b _ (by omega)]
  simp only [zero_add, mul_one, mul_zero, pow_one]
  rw [if_pos (dvd_mul_right _ _), Int.mul_ediv_cancel_left _ hp0, sig_M p hp D hD b]
  split_ifs <;> ring

theorem IB0 (k p : ℕ) (hp : p.Prime) (b : ℕ) (D : ℤ) (hD : D % 4 = 0 ∨ D % 4 = 1) :
    coefB k p (b + 2) 0 D = coefB k p (b + 1) 1 ((p : ℤ) ^ 2 * D) +
      (p : ℚ) ^ (k - 2) * (kroneckerPrime D p : ℚ) * coefB k p (b + 1) 0 D +
      (p : ℚ) * ((p : ℚ) ^ (k - 2)) ^ 2 *
        (if ((p : ℤ) ^ 2 ∣ D ∧ ((D / (p : ℤ) ^ 2) % 4 = 0 ∨ (D / (p : ℤ) ^ 2) % 4 = 1))
          then coefA k p (b + 1) 0 (D / (p : ℤ) ^ 2) else 0) -
      (p : ℚ) * ((p : ℚ) ^ (k - 2)) ^ 2 * coefB k p b 0 D := by
  rw [mul_assoc ((p : ℚ) ^ (k - 2)), kr_coefB k p _ _ hp, mul_zero, add_zero]
  have key : (p : ℚ) * ((p : ℚ) ^ (k - 2)) ^ 2 *
        (if ((p : ℤ) ^ 2 ∣ D ∧ ((D / (p : ℤ) ^ 2) % 4 = 0 ∨ (D / (p : ℤ) ^ 2) % 4 = 1))
          then coefA k p (b + 1) 0 (D / (p : ℤ) ^ 2) else 0) = coefB k p (b + 2) 0 D := by
    rw [coefB_eq k p _ _ (b + 1) _ (by omega), ← GA p (b + 1) D]
    split_ifs with h
    · rw [coefA_eq k p _ _ (b + 1) _ (by omega)]; ring
    · simp
  rw [key]
  rcases Nat.eq_zero_or_pos b with h | h
  · subst h
    rw [coefB_out k p 1 1 _ (by omega), coefB_out k p 0 0 _ (by omega)]; ring
  · obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    rw [coefB_eq k p (b' + 1 + 1) 1 b' _ (by omega), coefB_eq k p (b' + 1) 0 b' _ (by omega)]
    simp only [p2_dvd' p hp D (1 + 1) (0 + 1) rfl, p2_div' p hp D (1 + 1) (0 + 1) rfl]
    rw [show 2 * 1 + 2 + b' = (2 * 0 + 2 + b') + 2 by ring, pow_add]
    ring

end OMA.X152W6

namespace OMA.X152W6

open OMA.S_mo_322761 OMA.X148W4b OMA.X151W4c

def FA (k p : ℕ) (c : ℤ → ℚ) (a : ℕ) (E : ℤ) : ℚ :=
  ∑ r ∈ Finset.range (a + 1), coefA k p a r E * c ((p : ℤ) ^ (2 * r) * E)

def FB (k p : ℕ) (c : ℤ → ℚ) (a : ℕ) (E : ℤ) : ℚ :=
  ∑ q ∈ Finset.range a, coefB k p a q E * c (E / (p : ℤ) ^ (2 * (q + 1)))

def FF (k p : ℕ) (c : ℤ → ℚ) (a : ℕ) (E : ℤ) : ℚ :=
  if E % 4 = 0 ∨ E % 4 = 1 then FA k p c a E + FB k p c a E else 0

theorem FA_ext (k p : ℕ) (c : ℤ → ℚ) (a : ℕ) (E : ℤ) (M : ℕ) (h : a + 1 ≤ M) :
    FA k p c a E = ∑ r ∈ Finset.range M, coefA k p a r E * c ((p : ℤ) ^ (2 * r) * E) := by
  apply Finset.sum_subset (Finset.range_subset_range.mpr h)
  intro r hr hn
  simp only [Finset.mem_range] at hr hn
  rw [coefA_out k p a r E (by omega), zero_mul]

theorem FB_ext (k p : ℕ) (c : ℤ → ℚ) (a : ℕ) (E : ℤ) (M : ℕ) (h : a ≤ M) :
    FB k p c a E = ∑ q ∈ Finset.range M, coefB k p a q E * c (E / (p : ℤ) ^ (2 * (q + 1))) := by
  apply Finset.sum_subset (Finset.range_subset_range.mpr h)
  intro r hr hn
  simp only [Finset.mem_range] at hr hn
  rw [coefB_out k p a r E (by omega), zero_mul]

theorem F_rec (k p : ℕ) (hk : 2 ≤ k) (hp : p.Prime) (c : ℤ → ℚ) (b : ℕ) (D : ℤ) :
    FF k p c (b + 2) D = heckePrime k p (FF k p c (b + 1)) D -
      (p : ℚ) ^ (2 * k - 3) * FF k p c b D +
      ((p : ℚ) ^ (b + 2) + (p : ℚ) ^ (b + 1)) * ((p : ℚ) ^ (k - 2)) ^ (b + 2) *
        (if D % 4 = 0 ∨ D % 4 = 1 then c D else 0) := by
  have hP3 : (p : ℚ) ^ (2 * k - 3) = p * ((p : ℚ) ^ (k - 2)) ^ 2 := by
    rw [← pow_mul, ← pow_succ']; congr 1; omega
  have hp0 : (p : ℤ) ^ 2 ≠ 0 := by have := hp.pos; positivity
  by_cases hD : D % 4 = 0 ∨ D % 4 = 1
  swap
  · simp only [FF, heckePrime, if_neg hD]; ring
  rw [heckePrime, if_pos hD]
  simp only [FF, if_pos hD, if_pos (dsc_sq_mul _ _ hD)]
  rw [hP3]
  have eA2 : FA k p c (b + 2) D = coefA k p (b + 2) 0 D * c D +
      ∑ r ∈ Finset.range (b + 2), coefA k p (b + 2) (r + 1) D * c ((p : ℤ) ^ (2 * (r + 1)) * D) := by
    rw [FA, Finset.sum_range_succ', add_comm]
    simp only [mul_zero, pow_zero, one_mul]
  have eB2 : FB k p c (b + 2) D = coefB k p (b + 2) 0 D * c (D / (p : ℤ) ^ 2) +
      ∑ q ∈ Finset.range (b + 2), coefB k p (b + 2) (q + 1) D * c (D / (p : ℤ) ^ (2 * (q + 2))) := by
    rw [FB_ext k p c (b + 2) D (b + 2 + 1) (by omega), Finset.sum_range_succ', add_comm]
  have eA1p : FA k p c (b + 1) ((p : ℤ) ^ 2 * D) =
      ∑ r ∈ Finset.range (b + 2), coefA k p (b + 1) r ((p : ℤ) ^ 2 * D) *
        c ((p : ℤ) ^ (2 * (r + 1)) * D) := by
    rw [FA]
    apply Finset.sum_congr rfl
    intro r _
    congr 2
    ring
  have eB1p : FB k p c (b + 1) ((p : ℤ) ^ 2 * D) =
      coefB k p (b + 1) 0 ((p : ℤ) ^ 2 * D) * c D +
      coefB k p (b + 1) 1 ((p : ℤ) ^ 2 * D) * c (D / (p : ℤ) ^ 2) +
      ∑ q ∈ Finset.range (b + 2), coefB k p (b + 1) (q + 2) ((p : ℤ) ^ 2 * D) *
        c (D / (p : ℤ) ^ (2 * (q + 2))) := by
    rw [FB_ext k p c (b + 1) _ (b + 2 + 1 + 1) (by omega), Finset.sum_range_succ',
      Finset.sum_range_succ']
    rw [p2_div' p hp D (0 + 1 + 1) (0 + 1) rfl]
    have e0 : (p : ℤ) ^ 2 * D / (p : ℤ) ^ (2 * (0 + 1)) = D := by
      simp only [zero_add, mul_one]; exact Int.mul_ediv_cancel_left _ hp0
    rw [e0]
    have e1 : ∀ q : ℕ, (p : ℤ) ^ 2 * D / (p : ℤ) ^ (2 * (q + 1 + 1 + 1)) =
        D / (p : ℤ) ^ (2 * (q + 2)) := fun q => p2_div' p hp D _ _ rfl
    simp only [e1]
    simp only [zero_add, mul_one]
    ring
  have eA1 : FA k p c (b + 1) D = coefA k p (b + 1) 0 D * c D +
      ∑ r ∈ Finset.range (b + 2), coefA k p (b + 1) (r + 1) D * c ((p : ℤ) ^ (2 * (r + 1)) * D) := by
    rw [FA_ext k p c (b + 1) D (b + 2 + 1) (by omega), Finset.sum_range_succ', add_comm]
    simp only [mul_zero, pow_zero, one_mul]
  have eB1 : FB k p c (b + 1) D = coefB k p (b + 1) 0 D * c (D / (p : ℤ) ^ 2) +
      ∑ q ∈ Finset.range (b + 2), coefB k p (b + 1) (q + 1) D * c (D / (p : ℤ) ^ (2 * (q + 2))) := by
    rw [FB_ext k p c (b + 1) D (b + 2 + 1) (by omega), Finset.sum_range_succ', add_comm]
  have eA0 : FA k p c b D = coefA k p b 0 D * c D +
      ∑ r ∈ Finset.range (b + 2), coefA k p b (r + 1) D * c ((p : ℤ) ^ (2 * (r + 1)) * D) := by
    rw [FA_ext k p c b D (b + 2 + 1) (by omega), Finset.sum_range_succ', add_comm]
    simp only [mul_zero, pow_zero, one_mul]
  have eB0 : FB k p c b D = coefB k p b 0 D * c (D / (p : ℤ) ^ 2) +
      ∑ q ∈ Finset.range (b + 2), coefB k p b (q + 1) D * c (D / (p : ℤ) ^ (2 * (q + 2))) := by
    rw [FB_ext k p c b D (b + 2 + 1) (by omega), Finset.sum_range_succ', add_comm]
  rw [eA2, eB2, eA1p, eB1p, eA1, eB1, eA0, eB0]
  have hSA := Finset.sum_congr (s₁ := Finset.range (b + 2)) rfl (fun r _ =>
    show coefA k p (b + 2) (r + 1) D * c ((p : ℤ) ^ (2 * (r + 1)) * D) =
      coefA k p (b + 1) r ((p : ℤ) ^ 2 * D) * c ((p : ℤ) ^ (2 * (r + 1)) * D) +
      (p : ℚ) ^ (k - 2) * (kroneckerPrime D p : ℚ) *
        (coefA k p (b + 1) (r + 1) D * c ((p : ℤ) ^ (2 * (r + 1)) * D)) +
      (p : ℚ) * ((p : ℚ) ^ (k - 2)) ^ 2 *
        ((if ((p : ℤ) ^ 2 ∣ D ∧ ((D / (p : ℤ) ^ 2) % 4 = 0 ∨ (D / (p : ℤ) ^ 2) % 4 = 1))
          then coefA k p (b + 1) (r + 2) (D / (p : ℤ) ^ 2) else 0) * c ((p : ℤ) ^ (2 * (r + 1)) * D)) -
      (p : ℚ) * ((p : ℚ) ^ (k - 2)) ^ 2 * (coefA k p b (r + 1) D * c ((p : ℤ) ^ (2 * (r + 1)) * D)) by
    rw [IA k p hp b r D hD]; ring)
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum] at hSA
  have hSB := Finset.sum_congr (s₁ := Finset.range (b + 2)) rfl (fun q _ =>
    show coefB k p (b + 2) (q + 1) D * c (D / (p : ℤ) ^ (2 * (q + 2))) =
      coefB k p (b + 1) (q + 2) ((p : ℤ) ^ 2 * D) * c (D / (p : ℤ) ^ (2 * (q + 2))) +
      (p : ℚ) ^ (k - 2) * (kroneckerPrime D p : ℚ) *
        (coefB k p (b + 1) (q + 1) D * c (D / (p : ℤ) ^ (2 * (q + 2)))) +
      (p : ℚ) * ((p : ℚ) ^ (k - 2)) ^ 2 *
        ((if ((p : ℤ) ^ 2 ∣ D ∧ ((D / (p : ℤ) ^ 2) % 4 = 0 ∨ (D / (p : ℤ) ^ 2) % 4 = 1))
          then coefB k p (b + 1) q (D / (p : ℤ) ^ 2) else 0) * c (D / (p : ℤ) ^ (2 * (q + 2)))) -
      (p : ℚ) * ((p : ℚ) ^ (k - 2)) ^ 2 * (coefB k p b (q + 1) D * c (D / (p : ℤ) ^ (2 * (q + 2)))) by
    rw [IB k p hp b q D hD]; ring)
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum] at hSB
  have h0 := I0 k p hp b D hD
  have hB0 := IB0 k p hp b D hD
  by_cases hG : ((p : ℤ) ^ 2 ∣ D ∧ ((D / (p : ℤ) ^ 2) % 4 = 0 ∨ (D / (p : ℤ) ^ 2) % 4 = 1))
  · simp only [if_pos hG] at hSA hSB h0 hB0 ⊢
    rw [if_pos hG.2]
    have eA1q : FA k p c (b + 1) (D / (p : ℤ) ^ 2) =
        coefA k p (b + 1) 0 (D / (p : ℤ) ^ 2) * c (D / (p : ℤ) ^ 2) +
        coefA k p (b + 1) 1 (D / (p : ℤ) ^ 2) * c D +
        ∑ r ∈ Finset.range (b + 2), coefA k p (b + 1) (r + 2) (D / (p : ℤ) ^ 2) *
          c ((p : ℤ) ^ (2 * (r + 1)) * D) := by
      rw [FA_ext k p c (b + 1) _ (b + 2 + 1 + 1) (by omega), Finset.sum_range_succ',
        Finset.sum_range_succ']
      obtain ⟨Y, hY⟩ := hG.1
      rw [hY, Int.mul_ediv_cancel_left _ hp0]
      have e1 : ∀ r : ℕ, (p : ℤ) ^ (2 * (r + 1 + 1)) * Y = (p : ℤ) ^ (2 * (r + 1)) * ((p : ℤ) ^ 2 * Y) :=
        fun r => by ring
      simp only [e1]
      simp only [zero_add, mul_one, mul_zero, pow_zero, one_mul]
      ring
    have eB1q : FB k p c (b + 1) (D / (p : ℤ) ^ 2) =
        ∑ q ∈ Finset.range (b + 2), coefB k p (b + 1) q (D / (p : ℤ) ^ 2) *
          c (D / (p : ℤ) ^ (2 * (q + 2))) := by
      rw [FB_ext k p c (b + 1) _ (b + 2) (by omega)]
      apply Finset.sum_congr rfl
      intro q _
      rw [div_div_p2' p D (q + 2) (q + 1) rfl]
    rw [eA1q, eB1q]
    linear_combination hSA + hSB + c D * h0 + c (D / (p : ℤ) ^ 2) * hB0
  · simp only [if_neg hG, zero_mul, Finset.sum_const_zero, mul_zero, add_zero] at hSA hSB h0 hB0 ⊢
    linear_combination hSA + hSB + c D * h0 + c (D / (p : ℤ) ^ 2) * hB0

end OMA.X152W6

namespace OMA.X152W6

open OMA.S_mo_322761 OMA.X148W4b OMA.X151W4c

theorem dvd_gcd_iff' (N : ℕ) (r : ℤ) (e : ℕ) : e ∣ Int.gcd r N ↔ (e : ℤ) ∣ r ∧ e ∣ N := by
  constructor
  · intro h
    have h' : (e : ℤ) ∣ (Int.gcd r N : ℤ) := Int.natCast_dvd_natCast.mpr h
    exact ⟨dvd_trans h' (Int.gcd_dvd_left _ _),
      Int.natCast_dvd_natCast.mp (dvd_trans h' (Int.gcd_dvd_right _ _))⟩
  · rintro ⟨h1, h2⟩
    exact Int.dvd_gcd h1 (Int.natCast_dvd_natCast.mpr h2)

theorem gcd_div_sum (N : ℕ) (hN : 0 < N) (r : ℤ) (f : ℕ → ℚ) :
    ∑ e ∈ (Int.gcd r N).divisors, f e = ∑ e ∈ N.divisors, if (e : ℤ) ∣ r then f e else 0 := by
  rw [← Finset.sum_filter]
  have hg : Int.gcd r N ≠ 0 := by
    intro h; rw [Int.gcd_eq_zero_iff] at h; omega
  congr 1
  ext e
  simp only [Nat.mem_divisors, Finset.mem_filter, dvd_gcd_iff']
  constructor
  · rintro ⟨⟨h1, h2⟩, _⟩; exact ⟨⟨h2, by omega⟩, h1⟩
  · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨⟨h2, h1⟩, hg⟩

theorem vn_term (k N d : ℕ) (hN : 0 < N) (hd : d ∣ N) (c : ℤ → ℚ) (D : ℤ) (s : ℕ) :
    (if 4 * (d : ℤ) ∣ (s : ℤ) ^ 2 - D then
      VN k N c (((N / d : ℕ) : ℤ) ^ 2 * D) (((N / d : ℕ) : ℤ) * (s : ℤ)) else 0) =
    ∑ e ∈ N.divisors, if (4 * (d : ℤ) ∣ (s : ℤ) ^ 2 - D ∧ (e : ℤ) ∣ ((N / d : ℕ) : ℤ) * s ∧
      4 * (N : ℤ) * (e : ℤ) ∣ ((N / d : ℕ) : ℤ) ^ 2 * ((s : ℤ) ^ 2 - D)) then
        (e : ℚ) ^ (k - 1) * c (((N / d : ℕ) : ℤ) ^ 2 * D / (e : ℤ) ^ 2) else 0 := by
  have hMd : ((N / d : ℕ) : ℤ) * d = N := by exact_mod_cast Nat.div_mul_cancel hd
  have e1 : (((N / d : ℕ) : ℤ) * (s : ℤ)) ^ 2 - ((N / d : ℕ) : ℤ) ^ 2 * D =
      ((N / d : ℕ) : ℤ) ^ 2 * ((s : ℤ) ^ 2 - D) := by ring
  by_cases h4 : 4 * (d : ℤ) ∣ (s : ℤ) ^ 2 - D
  · rw [if_pos h4, VN, e1, if_pos]
    · rw [gcd_div_sum N hN]
      apply Finset.sum_congr rfl
      intro e _
      by_cases h1 : (e : ℤ) ∣ ((N / d : ℕ) : ℤ) * s
      · by_cases h2 : 4 * (N : ℤ) * (e : ℤ) ∣ ((N / d : ℕ) : ℤ) ^ 2 * ((s : ℤ) ^ 2 - D)
        · rw [if_pos h1, if_pos h2, if_pos ⟨h4, h1, h2⟩]
        · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 h.2.2)]
      · rw [if_neg h1, if_neg (fun h => h1 h.2.1)]
    · obtain ⟨t, ht⟩ := h4
      rw [ht, ← hMd]
      exact ⟨((N / d : ℕ) : ℤ) * t, by ring⟩
  · rw [if_neg h4]
    symm
    apply Finset.sum_eq_zero
    intro e _
    rw [if_neg (fun h => h4 h.1)]

theorem vv_expand (k N : ℕ) (hN : 0 < N) (c : ℤ → ℚ) (D : ℤ) (hD : D % 4 = 0 ∨ D % 4 = 1) :
    VNStar k N (VN k N c) D = ∑ d ∈ N.divisors, ∑ e ∈ N.divisors,
      (d : ℚ) ^ (k - 2) * (e : ℚ) ^ (k - 1) *
        ((((Finset.range (2 * d)).filter (fun s : ℕ => 4 * (d : ℤ) ∣ (s : ℤ) ^ 2 - D ∧
          (e : ℤ) ∣ ((N / d : ℕ) : ℤ) * s ∧
          4 * (N : ℤ) * (e : ℤ) ∣ ((N / d : ℕ) : ℤ) ^ 2 * ((s : ℤ) ^ 2 - D))).card : ℚ) *
          c (((N / d : ℕ) : ℤ) ^ 2 * D / (e : ℤ) ^ 2)) := by
  rw [VNStar, if_pos hD]
  apply Finset.sum_congr rfl
  intro d hd
  have hdN : d ∣ N := Nat.dvd_of_mem_divisors hd
  rw [Finset.sum_congr rfl (fun s _ => vn_term k N d hN hdN c D s), Finset.sum_comm,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  ring

end OMA.X152W6

namespace OMA.X152W6

open OMA.S_mo_322761 OMA.X148W4b OMA.X151W4c

def cnt (p a i j : ℕ) (D : ℤ) : ℕ :=
  ((Finset.range (2 * p ^ i)).filter (fun s : ℕ => 4 * (p : ℤ) ^ i ∣ (s : ℤ) ^ 2 - D ∧
    (p : ℤ) ^ j ∣ (p : ℤ) ^ (a - i) * s ∧
    4 * (p : ℤ) ^ a * (p : ℤ) ^ j ∣ ((p : ℤ) ^ (a - i)) ^ 2 * ((s : ℤ) ^ 2 - D))).card

def TT (k p : ℕ) (c : ℤ → ℚ) (a : ℕ) (D : ℤ) (i j : ℕ) : ℚ :=
  ((p : ℚ) ^ i) ^ (k - 2) * ((p : ℚ) ^ j) ^ (k - 1) * (cnt p a i j D : ℚ) *
    c (((p : ℤ) ^ (a - i)) ^ 2 * D / ((p : ℤ) ^ j) ^ 2)

theorem vv_pa (k p a : ℕ) (hp : p.Prime) (c : ℤ → ℚ) (D : ℤ) (hD : D % 4 = 0 ∨ D % 4 = 1) :
    VNStar k (p ^ a) (VN k (p ^ a) c) D =
      ∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (a + 1), TT k p c a D i j := by
  rw [vv_expand k _ (pow_pos hp.pos a) c D hD, Nat.divisors_prime_pow hp a, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Function.Embedding.coeFn_mk]
  rw [Finset.mem_range] at hi
  rw [Nat.pow_div (by omega) hp.pos, TT, cnt]
  push_cast
  ring

end OMA.X152W6

namespace OMA.X152W6

open OMA.S_mo_322761 OMA.X148W4b OMA.X151W4c

theorem tri1 (a : ℕ) (f : ℕ → ℕ → ℚ) :
    ∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (a + 1 - i), f i j =
      ∑ r ∈ Finset.range (a + 1), ∑ i ∈ Finset.range (a + 1 - r), f i (a - r - i) := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  apply Finset.sum_nbij' (fun x => ⟨a - x.1 - x.2, x.1⟩) (fun y => ⟨y.2, a - y.1 - y.2⟩)
  · rintro ⟨x1, x2⟩ hx; simp only [Finset.mem_sigma, Finset.mem_range] at hx ⊢; omega
  · rintro ⟨x1, x2⟩ hx; simp only [Finset.mem_sigma, Finset.mem_range] at hx ⊢; omega
  · rintro ⟨x1, x2⟩ hx; simp only [Finset.mem_sigma, Finset.mem_range] at hx ⊢
    simp only [Sigma.mk.injEq, heq_eq_eq, and_true, true_and] at *
    omega
  · rintro ⟨x1, x2⟩ hx; simp only [Finset.mem_sigma, Finset.mem_range] at hx ⊢
    simp only [Sigma.mk.injEq, heq_eq_eq, and_true, true_and] at *
    omega
  · rintro ⟨x1, x2⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_range] at hx
    simp only
    congr 1; omega

theorem tri2 (a : ℕ) (f : ℕ → ℕ → ℚ) :
    ∑ i ∈ Finset.range (a + 1), ∑ q ∈ Finset.range i, f i q =
      ∑ q ∈ Finset.range a, ∑ l ∈ Finset.range (a - q), f (l + q + 1) q := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  apply Finset.sum_nbij' (fun x => ⟨x.2, x.1 - x.2 - 1⟩) (fun y => ⟨y.2 + y.1 + 1, y.1⟩)
  · rintro ⟨x1, x2⟩ hx; simp only [Finset.mem_sigma, Finset.mem_range] at hx ⊢; omega
  · rintro ⟨x1, x2⟩ hx; simp only [Finset.mem_sigma, Finset.mem_range] at hx ⊢; omega
  · rintro ⟨x1, x2⟩ hx; simp only [Finset.mem_sigma, Finset.mem_range] at hx ⊢
    simp only [Sigma.mk.injEq, heq_eq_eq, and_true, true_and] at *
    omega
  · rintro ⟨x1, x2⟩ hx; simp only [Finset.mem_sigma, Finset.mem_range] at hx ⊢
    simp only [Sigma.mk.injEq, heq_eq_eq, and_true, true_and] at *
    omega
  · rintro ⟨x1, x2⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_range] at hx
    simp only
    congr 1; omega

theorem cntA (p : ℕ) (i j r : ℕ) (D : ℤ) : cnt p (i + j + r) i j D = rho p i D := by
  unfold cnt rho
  congr 1
  apply Finset.filter_congr
  intro s _
  rw [show i + j + r - i = j + r by omega]
  constructor
  · exact fun h => h.1
  · intro h
    refine ⟨h, dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _, ?_⟩
    obtain ⟨t, ht⟩ := h
    rw [ht]
    exact ⟨(p : ℤ) ^ r * t, by ring⟩

theorem cntB (p : ℕ) (hp : p.Prime) (u l q : ℕ) (D : ℤ) :
    cnt p (u + l + q + 1) (l + q + 1) (u + q + 1) D =
      if (p : ℤ) ^ (2 * (q + 1)) ∣ D then rho p l (D / (p : ℤ) ^ (2 * (q + 1))) else 0 := by
  rw [← rho_gen p hp (q + 1) l D]
  unfold cnt
  rw [show u + l + q + 1 - (l + q + 1) = u by omega,
    show 2 * p ^ (l + q + 1) = p ^ (q + 1) * (2 * p ^ l) by ring]
  congr 1
  apply Finset.filter_congr
  intro s _
  have hu : (p : ℤ) ^ u ≠ 0 := by have := hp.pos; positivity
  have c2 : (p : ℤ) ^ (u + q + 1) ∣ (p : ℤ) ^ u * s ↔ p ^ (q + 1) ∣ s := by
    rw [show (p : ℤ) ^ (u + q + 1) = (p : ℤ) ^ u * (p : ℤ) ^ (q + 1) by ring,
      mul_dvd_mul_iff_left hu, ← Int.natCast_dvd_natCast]
    push_cast; rfl
  have c3 : 4 * (p : ℤ) ^ (u + l + q + 1) * (p : ℤ) ^ (u + q + 1) ∣
      ((p : ℤ) ^ u) ^ 2 * ((s : ℤ) ^ 2 - D) ↔ 4 * (p : ℤ) ^ (2 * (q + 1) + l) ∣ (s : ℤ) ^ 2 - D := by
    rw [show 4 * (p : ℤ) ^ (u + l + q + 1) * (p : ℤ) ^ (u + q + 1) =
      ((p : ℤ) ^ u) ^ 2 * (4 * (p : ℤ) ^ (2 * (q + 1) + l)) by ring,
      mul_dvd_mul_iff_left (pow_ne_zero 2 hu)]
  rw [c2, c3]
  constructor
  · rintro ⟨_, h2, h3⟩; exact ⟨h2, h3⟩
  · rintro ⟨h2, h3⟩
    exact ⟨dvd_trans ⟨(p : ℤ) ^ (q + 1), by ring⟩ h3, h2, h3⟩

theorem argA (p : ℕ) (hp : p.Prime) (i j r : ℕ) (D : ℤ) :
    ((p : ℤ) ^ (i + j + r - i)) ^ 2 * D / ((p : ℤ) ^ j) ^ 2 = (p : ℤ) ^ (2 * r) * D := by
  have h0 : ((p : ℤ) ^ j) ^ 2 ≠ 0 := by have := hp.pos; positivity
  rw [show i + j + r - i = j + r by omega,
    show ((p : ℤ) ^ (j + r)) ^ 2 * D = ((p : ℤ) ^ j) ^ 2 * ((p : ℤ) ^ (2 * r) * D) by ring,
    Int.mul_ediv_cancel_left _ h0]

theorem argB (p : ℕ) (hp : p.Prime) (u l q : ℕ) (D : ℤ) :
    ((p : ℤ) ^ (u + l + q + 1 - (l + q + 1))) ^ 2 * D / ((p : ℤ) ^ (u + q + 1)) ^ 2 =
      D / (p : ℤ) ^ (2 * (q + 1)) := by
  have h0 : (0 : ℤ) < ((p : ℤ) ^ u) ^ 2 := by have := hp.pos; positivity
  rw [show u + l + q + 1 - (l + q + 1) = u by omega,
    show ((p : ℤ) ^ (u + q + 1)) ^ 2 = ((p : ℤ) ^ u) ^ 2 * (p : ℤ) ^ (2 * (q + 1)) by ring,
    Int.mul_ediv_mul_of_pos _ _ h0]

theorem TT_A (k p : ℕ) (hk : 2 ≤ k) (hp : p.Prime) (c : ℤ → ℚ) (i n r : ℕ) (D : ℤ) :
    TT k p c (i + n + r) D i n =
      ((p : ℚ) ^ (k - 2)) ^ (i + n) * ((p : ℚ) ^ n * (rho p i D : ℚ)) *
        c ((p : ℤ) ^ (2 * r) * D) := by
  rw [TT, cntA, argA p hp, show k - 1 = (k - 2) + 1 by omega]
  ring

theorem TT_B (k p : ℕ) (hk : 2 ≤ k) (hp : p.Prime) (c : ℤ → ℚ) (u l q : ℕ) (D : ℤ) :
    TT k p c (u + l + q + 1) D (l + q + 1) (u + q + 1) =
      ((p : ℚ) ^ (k - 2)) ^ (2 * q + 2 + (u + l)) * (p : ℚ) ^ (q + 1) *
        (if (p : ℤ) ^ (2 * (q + 1)) ∣ D then
          (p : ℚ) ^ u * (rho p l (D / (p : ℤ) ^ (2 * (q + 1))) : ℚ) else 0) *
        c (D / (p : ℤ) ^ (2 * (q + 1))) := by
  rw [TT, cntB p hp, argB p hp, show k - 1 = (k - 2) + 1 by omega]
  split_ifs
  · ring
  · simp

end OMA.X152W6

namespace OMA.X152W6

open OMA.S_mo_322761 OMA.X148W4b OMA.X151W4c

theorem FA_tri (k p : ℕ) (hk : 2 ≤ k) (hp : p.Prime) (c : ℤ → ℚ) (a : ℕ) (D : ℤ) :
    FA k p c a D = ∑ r ∈ Finset.range (a + 1), ∑ i ∈ Finset.range (a + 1 - r),
      TT k p c a D i (a - r - i) := by
  rw [FA]
  apply Finset.sum_congr rfl
  intro r hr
  rw [Finset.mem_range] at hr
  rw [coefA_eq k p a r (a - r) D (by omega), sig, Finset.mul_sum, Finset.sum_mul,
    show a - r + 1 = a + 1 - r by omega]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  have ha : a = i + (a - r - i) + r := by omega
  have := TT_A k p hk hp c i (a - r - i) r D
  rw [← ha] at this
  rw [this, show a - r - i = a - r - i from rfl, show i + (a - r - i) = a - r by omega]

theorem FB_tri (k p : ℕ) (hk : 2 ≤ k) (hp : p.Prime) (c : ℤ → ℚ) (a : ℕ) (D : ℤ) :
    FB k p c a D = ∑ q ∈ Finset.range a, ∑ l ∈ Finset.range (a - q),
      TT k p c a D (l + q + 1) (a + 1 - (l + q + 1) + q) := by
  rw [FB]
  apply Finset.sum_congr rfl
  intro q hq
  rw [Finset.mem_range] at hq
  rw [coefB_eq k p a q (a - q - 1) D (by omega)]
  by_cases hdv : (p : ℤ) ^ (2 * (q + 1)) ∣ D
  · rw [if_pos hdv, sig, Finset.mul_sum, Finset.sum_mul,
      show a - q - 1 + 1 = a - q by omega]
    apply Finset.sum_congr rfl
    intro l hl
    rw [Finset.mem_range] at hl
    have ha : a = (a - q - 1 - l) + l + q + 1 := by omega
    have hj : a + 1 - (l + q + 1) + q = (a - q - 1 - l) + q + 1 := by omega
    have := TT_B k p hk hp c (a - q - 1 - l) l q D
    rw [← ha, if_pos hdv] at this
    rw [hj, this, show a - q - 1 - l = a - q - 1 - l from rfl,
      show (a - q - 1 - l) + l = a - q - 1 by omega]
  · rw [if_neg hdv, mul_zero, zero_mul]
    symm
    apply Finset.sum_eq_zero
    intro l hl
    rw [Finset.mem_range] at hl
    have ha : a = (a - q - 1 - l) + l + q + 1 := by omega
    have hj : a + 1 - (l + q + 1) + q = (a - q - 1 - l) + q + 1 := by omega
    have := TT_B k p hk hp c (a - q - 1 - l) l q D
    rw [← ha, if_neg hdv] at this
    rw [hj, this]
    simp

theorem vv_FF (k p : ℕ) (hk : 2 ≤ k) (hp : p.Prime) (c : ℤ → ℚ) (a : ℕ) (D : ℤ) :
    VNStar k (p ^ a) (VN k (p ^ a) c) D = FF k p c a D := by
  by_cases hD : D % 4 = 0 ∨ D % 4 = 1
  swap
  · rw [VNStar, if_neg hD, FF, if_neg hD]
  rw [vv_pa k p a hp c D hD, FF, if_pos hD, FA_tri k p hk hp, FB_tri k p hk hp]
  have hs : ∀ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (a + 1), TT k p c a D i j =
      ∑ j ∈ Finset.range (a + 1 - i), TT k p c a D i j +
        ∑ q ∈ Finset.range i, TT k p c a D i (a + 1 - i + q) := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [← Finset.sum_range_add_sum_Ico _ (show a + 1 - i ≤ a + 1 by omega),
      Finset.sum_Ico_eq_sum_range, show a + 1 - (a + 1 - i) = i by omega]
  rw [Finset.sum_congr rfl hs, Finset.sum_add_distrib, tri1, tri2]

end OMA.X152W6

namespace OMA.X152W6

open OMA.S_mo_322761 OMA.X148W4b OMA.X151W4c

def RR (k p : ℕ) (c : ℤ → ℚ) (b : ℕ) (D : ℤ) : ℚ :=
  ∑ j ∈ Finset.range (b + 1), dedekindPsi (p ^ j) * ((p ^ j : ℕ) : ℚ) ^ (k - 2) *
    heckeOp k (p ^ (b - j)) c D

theorem psi_pp (p : ℕ) (hp : p.Prime) (j : ℕ) :
    dedekindPsi (p ^ (j + 1)) = (p : ℚ) ^ (j + 1) + (p : ℚ) ^ j := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [dedekindPsi, Nat.primeFactors_prime_pow (by omega) hp, Finset.prod_singleton]
  push_cast
  field_simp
  ring

theorem psi_one : dedekindPsi 1 = 1 := by
  simp [dedekindPsi]

theorem hp_sum (k p : ℕ) (s : Finset ℕ) (g : ℕ → ℤ → ℚ) (D : ℤ) :
    heckePrime k p (fun E => ∑ j ∈ s, g j E) D = ∑ j ∈ s, heckePrime k p (g j) D := by
  simp only [heckePrime]
  split_ifs <;> simp [Finset.sum_add_distrib, Finset.mul_sum]

theorem hp_smul (k p : ℕ) (x : ℚ) (f : ℤ → ℚ) (D : ℤ) :
    heckePrime k p (fun E => x * f E) D = x * heckePrime k p f D := by
  simp only [heckePrime]
  split_ifs <;> ring

theorem hk_T1 (k p : ℕ) (hp : p.Prime) (c : ℤ → ℚ) (D : ℤ) :
    heckePrime k p (heckeOp k 1 c) D = heckeOp k (p ^ 1) c D := by
  rw [hk_pow k p 1 hp le_rfl]
  have : heckeOp k 1 c = fun D => if D % 4 = 0 ∨ D % 4 = 1 then c D else 0 :=
    funext fun D => hk_one k c D
  rw [this]
  rfl

theorem hk_rec (k p : ℕ) (hp : p.Prime) (c : ℤ → ℚ) (a : ℕ) (D : ℤ) :
    heckePrime k p (heckeOp k (p ^ (a + 1)) c) D =
      heckeOp k (p ^ (a + 2)) c D + (p : ℚ) ^ (2 * k - 3) * heckeOp k (p ^ a) c D := by
  have := part3 k c p (a + 1) hp (by omega) D
  rw [show a + 1 + 1 = a + 2 from rfl, show a + 1 - 1 = a by omega] at this
  linarith

theorem R_rec (k p : ℕ) (hk : 2 ≤ k) (hp : p.Prime) (c : ℤ → ℚ) (b : ℕ) (D : ℤ) :
    RR k p c (b + 2) D = heckePrime k p (RR k p c (b + 1)) D -
      (p : ℚ) ^ (2 * k - 3) * RR k p c b D +
      ((p : ℚ) ^ (b + 2) + (p : ℚ) ^ (b + 1)) * ((p : ℚ) ^ (k - 2)) ^ (b + 2) *
        (if D % 4 = 0 ∨ D % 4 = 1 then c D else 0) := by
  rw [show RR k p c (b + 1) = fun E => ∑ j ∈ Finset.range (b + 1 + 1),
    dedekindPsi (p ^ j) * ((p ^ j : ℕ) : ℚ) ^ (k - 2) * heckeOp k (p ^ (b + 1 - j)) c E from rfl,
    hp_sum]
  rw [Finset.sum_congr rfl (fun j _ => hp_smul k p _ (heckeOp k (p ^ (b + 1 - j)) c) D)]
  have h1 : ∑ j ∈ Finset.range (b + 1), dedekindPsi (p ^ j) * ((p ^ j : ℕ) : ℚ) ^ (k - 2) *
      heckePrime k p (heckeOp k (p ^ (b + 1 - j)) c) D =
      ∑ j ∈ Finset.range (b + 1), dedekindPsi (p ^ j) * ((p ^ j : ℕ) : ℚ) ^ (k - 2) *
        heckeOp k (p ^ (b + 2 - j)) c D +
      (p : ℚ) ^ (2 * k - 3) * ∑ j ∈ Finset.range (b + 1),
        dedekindPsi (p ^ j) * ((p ^ j : ℕ) : ℚ) ^ (k - 2) * heckeOp k (p ^ (b - j)) c D := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    rw [show b + 1 - j = (b - j) + 1 by omega, hk_rec k p hp, show b + 2 - j = (b - j) + 2 by omega]
    ring
  unfold RR
  rw [Finset.sum_range_succ (n := b + 1), h1, Finset.sum_range_succ (n := b + 2),
    Finset.sum_range_succ (n := b + 1)]
  rw [show b + 1 - (b + 1) = 0 by omega, show b + 2 - (b + 1) = 1 by omega,
    show b + 2 - (b + 2) = 0 by omega, pow_zero, hk_T1 k p hp, hk_one, psi_pp p hp (b + 1)]
  push_cast
  rw [← pow_mul, ← pow_mul, mul_comm (b + 2) (k - 2)]
  ring

theorem FF_RR (k p : ℕ) (hk : 2 ≤ k) (hp : p.Prime) (c : ℤ → ℚ) :
    ∀ b, FF k p c b = RR k p c b ∧ FF k p c (b + 1) = RR k p c (b + 1) := by
  intro b
  induction b with
  | zero =>
    constructor
    · funext D
      rw [FF, RR, FA, FB]
      simp only [zero_add, Finset.sum_range_one, Finset.range_zero, Finset.sum_empty, add_zero,
        mul_zero, pow_zero, Nat.sub_zero, psi_one, Nat.cast_one, one_pow, mul_one, one_mul]
      rw [hk_one]
      split_ifs with hD
      · rw [coefA_eq k p 0 0 0 D rfl, sig_zero p D hD]; simp
      · rfl
    · funext D
      rw [show (0 + 1 : ℕ) = 1 from rfl, ← vv_FF k p hk hp c 1 D, pow_one, part5 k hk c p hp D]
      simp only [RR, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, psi_one,
        Nat.cast_one, one_pow, mul_one, one_mul, Nat.sub_zero, Nat.sub_self, pow_one]
      rw [hk_one, show heckeOp k p c D = heckeOp k (p ^ 1) c D by rw [pow_one],
        hk_pow k p 1 hp le_rfl]
      have := psi_pp p hp 0
      simp only [zero_add, pow_one, pow_zero] at this
      rw [this]
      show _ = heckePrime k p (filt c) D + _
      rw [hp_filt_in k p hp]
  | succ b ih =>
    refine ⟨ih.2, ?_⟩
    funext D
    rw [show b + 1 + 1 = b + 2 from rfl, F_rec k p hk hp c b D, R_rec k p hk hp c b D, ih.2, ih.1]

theorem part1_pp (k : ℕ) (hk : 2 ≤ k) (c : ℤ → ℚ) (p : ℕ) (hp : p.Prime) (a : ℕ) (D : ℤ) :
    VNStar k (p ^ a) (VN k (p ^ a) c) D =
      ∑ t ∈ (p ^ a).divisors, dedekindPsi t * ((t : ℚ) ^ (k - 2)) * heckeOp k (p ^ a / t) c D := by
  rw [vv_FF k p hk hp c a D, (FF_RR k p hk hp c a).1, RR, Nat.divisors_prime_pow hp a,
    Finset.sum_map]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  simp only [Function.Embedding.coeFn_mk]
  rw [Nat.pow_div (by omega) hp.pos]

end OMA.X152W6

namespace OMA.X152W6

open OMA.S_mo_322761 OMA.X148W4b OMA.X151W4c

def cq (L m : ℕ) (X : ℤ) : ℕ :=
  ((Finset.range L).filter (fun x : ℕ => (m : ℤ) ∣ (x : ℤ) ^ 2 - X)).card

theorem cq_per (L m : ℕ) (hm1 : m ∣ 2 * L) (hm2 : m ∣ L ^ 2) (X : ℤ) (x : ℕ) :
    (m : ℤ) ∣ ((x % L : ℕ) : ℤ) ^ 2 - X ↔ (m : ℤ) ∣ (x : ℤ) ^ 2 - X := by
  have e := Nat.mod_add_div x L
  have h1 : (m : ℤ) ∣ 2 * (L : ℤ) := by exact_mod_cast hm1
  have h2 : (m : ℤ) ∣ (L : ℤ) ^ 2 := by exact_mod_cast hm2
  have key : (x : ℤ) ^ 2 - X = (((x % L : ℕ) : ℤ) ^ 2 - X) +
      (2 * (L : ℤ) * ((x % L : ℕ) * (x / L : ℕ)) + (L : ℤ) ^ 2 * ((x / L : ℕ) : ℤ) ^ 2) := by
    have : (x : ℤ) = ((x % L : ℕ) : ℤ) + (L : ℤ) * ((x / L : ℕ) : ℤ) := by exact_mod_cast e.symm
    rw [this]; ring
  rw [key]
  exact (dvd_add_left (dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_left h2 _))).symm

theorem cq_congr (L m : ℕ) (X X' : ℤ) (h : (m : ℤ) ∣ X - X') : cq L m X = cq L m X' := by
  unfold cq
  congr 1
  apply Finset.filter_congr
  intro x _
  rw [show (x : ℤ) ^ 2 - X' = ((x : ℤ) ^ 2 - X) + (X - X') by ring]
  exact (dvd_add_left h).symm

theorem cq_le (L m u : ℕ) (hL : 0 < L) (hLm : L ∣ m) (hm1 : m ∣ 2 * L) (hm2 : m ∣ L ^ 2)
    (hu : Nat.Coprime u m) (X : ℤ) : cq L m X ≤ cq L m ((u : ℤ) ^ 2 * X) := by
  unfold cq
  apply Finset.card_le_card_of_injOn (fun x => (u * x) % L)
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hx ⊢
    refine ⟨Nat.mod_lt _ hL, ?_⟩
    rw [cq_per L m hm1 hm2]
    push_cast
    rw [show ((u : ℤ) * x) ^ 2 - (u : ℤ) ^ 2 * X = (u : ℤ) ^ 2 * ((x : ℤ) ^ 2 - X) by ring]
    exact dvd_mul_of_dvd_right hx.2 _
  · intro x hx y hy hxy
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hx hy
    have huL : Nat.gcd L u = 1 := Nat.Coprime.symm (Nat.Coprime.coprime_dvd_right hLm hu)
    have := Nat.ModEq.cancel_left_of_coprime huL hxy
    unfold Nat.ModEq at this
    rwa [Nat.mod_eq_of_lt hx.1, Nat.mod_eq_of_lt hy.1] at this

theorem cq_inv (L m u : ℕ) (hL : 0 < L) (hLm : L ∣ m) (hm1 : m ∣ 2 * L) (hm2 : m ∣ L ^ 2)
    (hu : Nat.Coprime u m) (X : ℤ) : cq L m ((u : ℤ) ^ 2 * X) = cq L m X := by
  rcases Nat.lt_or_ge 1 m with hm | hm
  · obtain ⟨u', _, hu'⟩ := Nat.exists_mul_mod_eq_one_of_coprime hu hm
    have hc : Nat.Coprime (u * u') m := by
      rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hu']; exact Nat.gcd_one_left m
    have hu'c : Nat.Coprime u' m := Nat.Coprime.coprime_mul_left hc
    apply le_antisymm
    · calc cq L m ((u : ℤ) ^ 2 * X) ≤ cq L m ((u' : ℤ) ^ 2 * ((u : ℤ) ^ 2 * X)) :=
            cq_le L m u' hL hLm hm1 hm2 hu'c _
        _ = cq L m X := by
          apply cq_congr
          have h1 : (m : ℤ) ∣ (u : ℤ) * u' - 1 := by
            have := Nat.mod_add_div (u * u') m
            rw [hu'] at this
            generalize u * u' / m = q at this
            exact ⟨(q : ℤ), by
              have h' : ((u : ℤ) * u') = 1 + (m : ℤ) * (q : ℤ) := by
                exact_mod_cast this.symm
              linarith⟩
          rw [show (u' : ℤ) ^ 2 * ((u : ℤ) ^ 2 * X) - X = ((u : ℤ) * u' - 1) * (((u : ℤ) * u' + 1) * X)
            by ring]
          exact dvd_mul_of_dvd_left h1 _
    · exact cq_le L m u hL hLm hm1 hm2 hu X
  · interval_cases m
    · rw [Nat.coprime_zero_right] at hu; subst hu; simp
    · apply cq_congr; simp

theorem crt_count (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (co : Nat.Coprime a b)
    (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q]
    (hP : ∀ x, P (x % a) ↔ P x) (hQ : ∀ x, Q (x % b) ↔ Q x) :
    ((Finset.range (a * b)).filter (fun t => P t ∧ Q t)).card =
      ((Finset.range a).filter P).card * ((Finset.range b).filter Q).card := by
  rw [← Finset.card_product]
  apply Finset.card_bij' (fun t _ => (t % a, t % b))
    (fun y _ => (Nat.chineseRemainder co y.1 y.2 : ℕ))
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_product] at ht ⊢
    exact ⟨⟨Nat.mod_lt _ ha, (hP t).mpr ht.2.1⟩, ⟨Nat.mod_lt _ hb, (hQ t).mpr ht.2.2⟩⟩
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_product] at hy ⊢
    have h1 := (Nat.chineseRemainder co y.1 y.2).prop.1
    have h2 := (Nat.chineseRemainder co y.1 y.2).prop.2
    have hlt := Nat.chineseRemainder_lt_mul co y.1 y.2 ha.ne' hb.ne'
    generalize (Nat.chineseRemainder co y.1 y.2 : ℕ) = r at h1 h2 hlt ⊢
    unfold Nat.ModEq at h1 h2
    rw [Nat.mod_eq_of_lt hy.1.1] at h1
    rw [Nat.mod_eq_of_lt hy.2.1] at h2
    refine ⟨hlt, ?_, ?_⟩
    · rw [← hP, h1]; exact hy.1.2
    · rw [← hQ, h2]; exact hy.2.2
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_range] at ht
    have := Nat.chineseRemainder_modEq_unique co (z := t) (a := t % a) (b := t % b)
      (Nat.mod_modEq t a).symm (Nat.mod_modEq t b).symm
    unfold Nat.ModEq at this
    rw [Nat.mod_eq_of_lt ht.1, Nat.mod_eq_of_lt (Nat.chineseRemainder_lt_mul co _ _ ha.ne' hb.ne')]
      at this
    exact this.symm
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_product] at hy
    have h1 := (Nat.chineseRemainder co y.1 y.2).prop.1
    have h2 := (Nat.chineseRemainder co y.1 y.2).prop.2
    generalize (Nat.chineseRemainder co y.1 y.2 : ℕ) = r at h1 h2 ⊢
    unfold Nat.ModEq at h1 h2
    rw [Nat.mod_eq_of_lt hy.1.1] at h1
    rw [Nat.mod_eq_of_lt hy.2.1] at h2
    exact Prod.ext h1 h2

end OMA.X152W6

namespace OMA.X152W6

open OMA.S_mo_322761 OMA.X148W4b OMA.X151W4c

def rg (h : ℕ) (Y : ℤ) : ℕ := cq (2 * h) (4 * h) Y

theorem cq_nd (L h : ℕ) (Y : ℤ) (hY : ¬ (Y % 4 = 0 ∨ Y % 4 = 1)) : cq L (4 * h) Y = 0 := by
  unfold cq
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro s _ hs
  have : (4 : ℤ) ∣ (s : ℤ) ^ 2 - Y := dvd_trans ⟨(h : ℤ), by push_cast; ring⟩ hs
  have h2 := sq_mod4 (s : ℤ)
  omega

theorem rg_nd (h : ℕ) (Y : ℤ) (hY : ¬ (Y % 4 = 0 ∨ Y % 4 = 1)) : rg h Y = 0 := cq_nd _ _ _ hY

theorem cq24 (Y : ℤ) (hY : Y % 4 = 0 ∨ Y % 4 = 1) : cq 2 4 Y = 1 := by
  unfold cq
  rw [Finset.card_eq_one]
  rcases hY with h | h
  · refine ⟨0, ?_⟩
    ext s
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      interval_cases s
      · rfl
      · exfalso; push_cast at h2; omega
    · rintro rfl; push_cast; refine ⟨by norm_num, ?_⟩; omega
  · refine ⟨1, ?_⟩
    ext s
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      interval_cases s
      · exfalso; push_cast at h2; omega
      · rfl
    · rintro rfl; push_cast; refine ⟨by norm_num, ?_⟩; omega

theorem odd_cop4 (h : ℕ) (hh : h % 2 = 1) : Nat.Coprime h 4 := by
  have : Nat.Coprime h 2 := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]; omega
  simpa using Nat.Coprime.pow_right 2 this

theorem rg_odd (h : ℕ) (hh : h % 2 = 1) (Y : ℤ) (hY : Y % 4 = 0 ∨ Y % 4 = 1) :
    rg h Y = cq h h Y := by
  have hpos : 0 < h := by omega
  have hc : IsCoprime (h : ℤ) ((4 : ℕ) : ℤ) := Nat.isCoprime_iff_coprime.mpr (odd_cop4 h hh)
  have e1 : rg h Y = ((Finset.range (h * 2)).filter
      (fun t : ℕ => (h : ℤ) ∣ (t : ℤ) ^ 2 - Y ∧ ((4 : ℕ) : ℤ) ∣ (t : ℤ) ^ 2 - Y)).card := by
    unfold rg cq
    rw [show 2 * h = h * 2 by ring]
    congr 1
    apply Finset.filter_congr
    intro t _
    rw [show ((4 * h : ℕ) : ℤ) = (h : ℤ) * ((4 : ℕ) : ℤ) by push_cast; ring]
    exact ⟨fun H => ⟨dvd_trans (dvd_mul_right _ _) H, dvd_trans (dvd_mul_left _ _) H⟩,
      fun H => IsCoprime.mul_dvd hc H.1 H.2⟩
  rw [e1, crt_count h 2 hpos (by norm_num) (Nat.Coprime.coprime_dvd_right (by norm_num) (odd_cop4 h hh))
    _ _ (cq_per h h (dvd_mul_left _ _) (Dvd.intro_left _ (pow_two h).symm) Y)
    (cq_per 2 4 (by norm_num) (by norm_num) Y)]
  have := cq24 Y hY
  unfold cq at this
  rw [this, mul_one]
  rfl

theorem rg_mul_odd (h1 h2 : ℕ) (hh : h1 % 2 = 1) (h2pos : 0 < h2) (co : Nat.Coprime h1 h2)
    (Y : ℤ) : rg (h1 * h2) Y = rg h1 Y * rg h2 Y := by
  by_cases hY : Y % 4 = 0 ∨ Y % 4 = 1
  swap
  · rw [rg_nd _ _ hY, rg_nd _ _ hY]; simp
  have hpos : 0 < h1 := by omega
  have co2 : Nat.Coprime h1 (2 * h2) :=
    Nat.Coprime.mul_right (Nat.Coprime.coprime_dvd_right (by norm_num) (odd_cop4 h1 hh)) co
  have co4 : Nat.Coprime h1 (4 * h2) := Nat.Coprime.mul_right (odd_cop4 h1 hh) co
  have hc : IsCoprime (h1 : ℤ) ((4 * h2 : ℕ) : ℤ) := Nat.isCoprime_iff_coprime.mpr co4
  have e1 : rg (h1 * h2) Y = ((Finset.range (h1 * (2 * h2))).filter
      (fun t : ℕ => (h1 : ℤ) ∣ (t : ℤ) ^ 2 - Y ∧ ((4 * h2 : ℕ) : ℤ) ∣ (t : ℤ) ^ 2 - Y)).card := by
    unfold rg cq
    rw [show 2 * (h1 * h2) = h1 * (2 * h2) by ring]
    congr 1
    apply Finset.filter_congr
    intro t _
    rw [show ((4 * (h1 * h2) : ℕ) : ℤ) = (h1 : ℤ) * ((4 * h2 : ℕ) : ℤ) by push_cast; ring]
    exact ⟨fun H => ⟨dvd_trans (dvd_mul_right _ _) H, dvd_trans (dvd_mul_left _ _) H⟩,
      fun H => IsCoprime.mul_dvd hc H.1 H.2⟩
  rw [e1, crt_count h1 (2 * h2) hpos (by omega) co2
    _ _ (cq_per h1 h1 (dvd_mul_left _ _) (Dvd.intro_left _ (pow_two h1).symm) Y)
    (cq_per (2 * h2) (4 * h2) ⟨1, by ring⟩ ⟨h2, by ring⟩ Y), rg_odd h1 hh Y hY]
  rfl

theorem rg_mul (h1 h2 : ℕ) (h1pos : 0 < h1) (h2pos : 0 < h2) (co : Nat.Coprime h1 h2)
    (Y : ℤ) : rg (h1 * h2) Y = rg h1 Y * rg h2 Y := by
  by_cases hh : h1 % 2 = 1
  · exact rg_mul_odd h1 h2 hh h2pos co Y
  · have hh2 : h2 % 2 = 1 := by
      by_contra hc
      have d1 : 2 ∣ h1 := by omega
      have d2 : 2 ∣ h2 := by omega
      have h3 := Nat.dvd_gcd d1 d2
      rw [Nat.Coprime.gcd_eq_one co] at h3
      omega
    rw [mul_comm h1 h2, rg_mul_odd h2 h1 hh2 h1pos co.symm Y, mul_comm]

theorem rg_inv (h u : ℕ) (hpos : 0 < h) (co : Nat.Coprime u h) (Y : ℤ)
    (hY : Y % 4 = 0 ∨ Y % 4 = 1) : rg h ((u : ℤ) ^ 2 * Y) = rg h Y := by
  by_cases hu : u % 2 = 1
  · unfold rg
    exact cq_inv (2 * h) (4 * h) u (by omega) ⟨2, by ring⟩ ⟨1, by ring⟩ ⟨h, by ring⟩
      (Nat.Coprime.mul_right (Nat.Coprime.symm (odd_cop4 u hu).symm) co) Y
  · have hh : h % 2 = 1 := by
      by_contra hc
      have d1 : 2 ∣ u := by omega
      have d2 : 2 ∣ h := by omega
      have h3 := Nat.dvd_gcd d1 d2
      rw [Nat.Coprime.gcd_eq_one co] at h3
      omega
    rw [rg_odd h hh _ (dsc_sq_mul _ _ hY), rg_odd h hh _ hY]
    exact cq_inv h h u hpos dvd_rfl (dvd_mul_left _ _) (Dvd.intro_left _ (pow_two h).symm) co Y

theorem nd_odd_sq (u : ℕ) (hu : u % 2 = 1) (Y : ℤ) (hY : ¬ (Y % 4 = 0 ∨ Y % 4 = 1)) :
    ¬ (((u : ℤ) ^ 2 * Y) % 4 = 0 ∨ ((u : ℤ) ^ 2 * Y) % 4 = 1) := by
  have := mod8_odd_sq (u : ℤ) Y (by omega)
  omega

end OMA.X152W6

namespace OMA.X152W6

open OMA.S_mo_322761 OMA.X148W4b OMA.X151W4c

def cntG (N d e : ℕ) (D : ℤ) : ℕ :=
  ((Finset.range (2 * d)).filter (fun s : ℕ => 4 * (d : ℤ) ∣ (s : ℤ) ^ 2 - D ∧
    (e : ℤ) ∣ ((N / d : ℕ) : ℤ) * s ∧
    4 * (N : ℤ) * (e : ℤ) ∣ ((N / d : ℕ) : ℤ) ^ 2 * ((s : ℤ) ^ 2 - D))).card

theorem rg_gen_aux (f h : ℕ) (hf : 0 < f) (D : ℤ) :
    ((Finset.range (f * (2 * h))).filter
      (fun s : ℕ => f ∣ s ∧ 4 * (f : ℤ) ^ 2 * (h : ℤ) ∣ (s : ℤ) ^ 2 - D)).card =
      if (f : ℤ) ^ 2 ∣ D then rg h (D / (f : ℤ) ^ 2) else 0 := by
  rw [card_scale _ _ hf]
  have hp0 : (f : ℤ) ^ 2 ≠ 0 := by positivity
  split_ifs with hd
  · obtain ⟨F, rfl⟩ := hd
    rw [Int.mul_ediv_cancel_left _ hp0, rg, cq]
    congr 1
    apply Finset.filter_congr
    intro s _
    push_cast
    rw [show ((f : ℤ) * s) ^ 2 - (f : ℤ) ^ 2 * F = (f : ℤ) ^ 2 * ((s : ℤ) ^ 2 - F) by ring,
      show 4 * (f : ℤ) ^ 2 * (h : ℤ) = (f : ℤ) ^ 2 * (4 * h) by ring]
    exact mul_dvd_mul_iff_left hp0
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro s _ hs
    apply hd
    push_cast at hs
    have h1 : (f : ℤ) ^ 2 ∣ ((f : ℤ) * s) ^ 2 - D := dvd_trans ⟨4 * h, by ring⟩ hs
    have h2 : (f : ℤ) ^ 2 ∣ ((f : ℤ) * s) ^ 2 := ⟨(s : ℤ) ^ 2, by ring⟩
    simpa using dvd_sub h2 h1

theorem cntG_eq (N d e g f w' h : ℕ) (hN : 0 < N) (hdN : d ∣ N) (hw : N / d = g * w')
    (he : e = g * f) (hdf : d = f * h) (cop : Nat.Coprime f w') (D : ℤ) :
    cntG N d e D = if (f : ℤ) ^ 2 ∣ D then rg h (D / (f : ℤ) ^ 2) else 0 := by
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdN hN
  have hNd : N = d * (g * w') := by rw [← hw, Nat.mul_div_cancel' hdN]
  have hgw : 0 < g * w' := by
    rcases Nat.eq_zero_or_pos (g * w') with h0 | h0
    · rw [h0, mul_zero] at hNd; omega
    · exact h0
  have hg : 0 < g := Nat.pos_of_mul_pos_right hgw
  have hw' : 0 < w' := Nat.pos_of_mul_pos_left hgw
  have hf : 0 < f := by
    rcases Nat.eq_zero_or_pos f with h0 | h0
    · rw [h0, zero_mul] at hdf; omega
    · exact h0
  have hh : 0 < h := by
    rcases Nat.eq_zero_or_pos h with h0 | h0
    · rw [h0, mul_zero] at hdf; omega
    · exact h0
  have icop : IsCoprime (f : ℤ) (w' : ℤ) := Nat.isCoprime_iff_coprime.mpr cop
  have gz : (g : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
  have wz : (w' : ℤ) ≠ 0 := by exact_mod_cast hw'.ne'
  have dz : (d : ℤ) ≠ 0 := by exact_mod_cast hdpos.ne'
  have e1 : cntG N d e D = ((Finset.range (f * (2 * h))).filter
      (fun s : ℕ => f ∣ s ∧ 4 * (f : ℤ) ^ 2 * (h : ℤ) ∣ (s : ℤ) ^ 2 - D)).card := by
    unfold cntG
    rw [show 2 * d = f * (2 * h) by rw [hdf]; ring]
    congr 1
    apply Finset.filter_congr
    intro s _
    rw [hw, hNd, he, hdf]
    push_cast
    constructor
    · rintro ⟨h1, h2, h3⟩
      have hfs : (f : ℤ) ∣ (s : ℤ) := by
        have : (f : ℤ) ∣ (w' : ℤ) * s := by
          rw [show (g : ℤ) * w' * s = (g : ℤ) * ((w' : ℤ) * s) by ring] at h2
          exact (mul_dvd_mul_iff_left gz).mp h2
        exact icop.dvd_of_dvd_mul_left this
      refine ⟨Int.natCast_dvd_natCast.mp hfs, ?_⟩
      obtain ⟨t, ht⟩ := h1
      rw [ht] at h3 ⊢
      have h4 : (f : ℤ) ∣ (w' : ℤ) * t := by
        rw [show 4 * ((f : ℤ) * h * ((g : ℤ) * w')) * ((g : ℤ) * f) =
            ((g : ℤ) * (g : ℤ) * w' * (4 * f * h)) * f by ring,
          show ((g : ℤ) * w') ^ 2 * (4 * ((f : ℤ) * h) * t) =
            ((g : ℤ) * (g : ℤ) * w' * (4 * f * h)) * (w' * t) by ring] at h3
        have hz : (g : ℤ) * (g : ℤ) * w' * (4 * f * h) ≠ 0 := by
          have : (f : ℤ) ≠ 0 := by exact_mod_cast hf.ne'
          have : (h : ℤ) ≠ 0 := by exact_mod_cast hh.ne'
          positivity
        exact (mul_dvd_mul_iff_left hz).mp h3
      obtain ⟨t', ht'⟩ := icop.dvd_of_dvd_mul_left h4
      rw [ht']
      exact ⟨t', by ring⟩
    · rintro ⟨h1, h2⟩
      have hfs : (f : ℤ) ∣ (s : ℤ) := Int.natCast_dvd_natCast.mpr h1
      obtain ⟨t, ht⟩ := h2
      refine ⟨⟨(f : ℤ) * t, by rw [ht]; ring⟩, ?_, ?_⟩
      · rw [show (g : ℤ) * w' * s = (g : ℤ) * ((w' : ℤ) * s) by ring]
        exact mul_dvd_mul_left _ (dvd_mul_of_dvd_right hfs _)
      · rw [ht]
        exact ⟨(w' : ℤ) * t, by ring⟩
  rw [e1, rg_gen_aux f h hf D]

end OMA.X152W6

namespace OMA.X152W6

open OMA.S_mo_322761 OMA.X148W4b OMA.X151W4c

theorem decomp (N d e : ℕ) (hN : 0 < N) (hd : d ∣ N) (he : e ∣ N) :
    ∃ g f w' h : ℕ, N / d = g * w' ∧ e = g * f ∧ d = f * h ∧ Nat.Coprime f w' := by
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd hN
  have hwpos : 0 < N / d := Nat.div_pos (Nat.le_of_dvd hN hd) hdpos
  have hg : 0 < Nat.gcd e (N / d) := Nat.gcd_pos_of_pos_right _ hwpos
  have cop := Nat.coprime_div_gcd_div_gcd hg
  obtain ⟨f, hf⟩ := Nat.gcd_dvd_left e (N / d)
  obtain ⟨w', hw⟩ := Nat.gcd_dvd_right e (N / d)
  have h1 : e ∣ d * (N / d) := by rw [Nat.mul_div_cancel' hd]; exact he
  generalize Nat.gcd e (N / d) = g at hg cop hf hw
  generalize N / d = w at hw h1 cop ⊢
  subst hf hw
  rw [Nat.mul_div_cancel_left _ hg, Nat.mul_div_cancel_left _ hg] at cop
  refine ⟨g, f, w', d / f, rfl, rfl, ?_, cop⟩
  symm
  apply Nat.mul_div_cancel'
  apply Nat.Coprime.dvd_of_dvd_mul_right cop
  rw [show d * (g * w') = g * (d * w') by ring] at h1
  exact Nat.dvd_of_mul_dvd_mul_left hg h1

theorem rg_key (h1 h2 f2 v1 : ℕ) (h1pos : 0 < h1) (h2pos : 0 < h2) (c12 : Nat.Coprime h1 h2)
    (cf : Nat.Coprime f2 h1) (cv : Nat.Coprime v1 h2) (cfv : Nat.Coprime f2 v1) (Y : ℤ) :
    (rg (h1 * h2) Y : ℚ) = (rg h1 ((f2 : ℤ) ^ 2 * Y) : ℚ) * (rg h2 ((v1 : ℤ) ^ 2 * Y) : ℚ) := by
  by_cases hY : Y % 4 = 0 ∨ Y % 4 = 1
  · rw [rg_mul h1 h2 h1pos h2pos c12, rg_inv h1 f2 h1pos cf Y hY, rg_inv h2 v1 h2pos cv Y hY]
    push_cast; ring
  · rw [rg_nd _ _ hY]
    by_cases hf : f2 % 2 = 1
    · rw [rg_nd _ _ (nd_odd_sq f2 hf Y hY)]; simp
    · have hv : v1 % 2 = 1 := by
        by_contra hc
        have d1 : 2 ∣ f2 := by omega
        have d2 : 2 ∣ v1 := by omega
        have h3 := Nat.dvd_gcd d1 d2
        rw [Nat.Coprime.gcd_eq_one cfv] at h3
        omega
      rw [rg_nd _ (v1 ^ 2 * Y) (nd_odd_sq v1 hv Y hY)]; simp

end OMA.X152W6

namespace OMA.X152W6

open OMA.S_mo_322761 OMA.X148W4b OMA.X151W4c

theorem term_id (k M N d1 e1 d2 e2 : ℕ) (hM : 0 < M) (hN : 0 < N) (co : Nat.Coprime M N)
    (hd1 : d1 ∣ M) (he1 : e1 ∣ M) (hd2 : d2 ∣ N) (he2 : e2 ∣ N) (c : ℤ → ℚ) (D : ℤ) :
    ((d1 * d2 : ℕ) : ℚ) ^ (k - 2) * ((e1 * e2 : ℕ) : ℚ) ^ (k - 1) *
      ((cntG (M * N) (d1 * d2) (e1 * e2) D : ℚ) *
        c ((((M * N) / (d1 * d2) : ℕ) : ℤ) ^ 2 * D / ((e1 * e2 : ℕ) : ℤ) ^ 2)) =
    (d1 : ℚ) ^ (k - 2) * (e1 : ℚ) ^ (k - 1) * ((cntG M d1 e1 D : ℚ) *
      ((d2 : ℚ) ^ (k - 2) * (e2 : ℚ) ^ (k - 1) *
        ((cntG N d2 e2 (((M / d1 : ℕ) : ℤ) ^ 2 * D / (e1 : ℤ) ^ 2) : ℚ) *
          c (((N / d2 : ℕ) : ℤ) ^ 2 * (((M / d1 : ℕ) : ℤ) ^ 2 * D / (e1 : ℤ) ^ 2) /
            (e2 : ℤ) ^ 2)))) := by
  have he1pos : 0 < e1 := Nat.pos_of_dvd_of_pos he1 hM
  have he2pos : 0 < e2 := Nat.pos_of_dvd_of_pos he2 hN
  have hd1pos : 0 < d1 := Nat.pos_of_dvd_of_pos hd1 hM
  have hd2pos : 0 < d2 := Nat.pos_of_dvd_of_pos hd2 hN
  obtain ⟨g1, f1, v1, h1, hw1, rfl, rfl, cop1⟩ := decomp M d1 e1 hM hd1 he1
  obtain ⟨g2, f2, v2, h2, hw2, rfl, rfl, cop2⟩ := decomp N d2 e2 hN hd2 he2
  have hg1 : 0 < g1 := Nat.pos_of_mul_pos_right he1pos
  have hf1 : 0 < f1 := Nat.pos_of_mul_pos_left he1pos
  have hg2 : 0 < g2 := Nat.pos_of_mul_pos_right he2pos
  have hf2 : 0 < f2 := Nat.pos_of_mul_pos_left he2pos
  have hh1 : 0 < h1 := Nat.pos_of_mul_pos_left hd1pos
  have hh2 : 0 < h2 := Nat.pos_of_mul_pos_left hd2pos
  have f2N : f2 ∣ N := dvd_trans (dvd_mul_right _ _) hd2
  have h1M : h1 ∣ M := dvd_trans (dvd_mul_left _ _) hd1
  have h2N : h2 ∣ N := dvd_trans (dvd_mul_left _ _) hd2
  have f1M : f1 ∣ M := dvd_trans (dvd_mul_right _ _) hd1
  have v1M : v1 ∣ M := dvd_trans (Dvd.intro_left g1 hw1.symm) (Nat.div_dvd_of_dvd hd1)
  have v2N : v2 ∣ N := dvd_trans (Dvd.intro_left g2 hw2.symm) (Nat.div_dvd_of_dvd hd2)
  have cMN : ∀ a b : ℕ, a ∣ M → b ∣ N → Nat.Coprime a b := fun a b ha hb =>
    Nat.Coprime.coprime_dvd_left ha (Nat.Coprime.coprime_dvd_right hb co)
  have hMN : (M * N) / (f1 * h1 * (f2 * h2)) = (g1 * g2) * (v1 * v2) := by
    rw [← Nat.div_mul_div_comm hd1 hd2, hw1, hw2]; ring
  have cop12 : Nat.Coprime (f1 * f2) (v1 * v2) :=
    Nat.Coprime.mul (Nat.Coprime.mul_right cop1 (cMN f1 v2 f1M v2N))
      (Nat.Coprime.mul_right (cMN v1 f2 v1M f2N).symm cop2)
  rw [cntG_eq (M * N) (f1 * h1 * (f2 * h2)) (g1 * f1 * (g2 * f2)) (g1 * g2) (f1 * f2) (v1 * v2)
      (h1 * h2) (Nat.mul_pos hM hN) (mul_dvd_mul hd1 hd2) hMN (by ring) (by ring) cop12 D,
    cntG_eq M _ _ g1 f1 v1 h1 hM hd1 hw1 rfl rfl cop1 D,
    cntG_eq N _ _ g2 f2 v2 h2 hN hd2 hw2 rfl rfl cop2 _, hMN, hw1, hw2]
  have gz1 : (g1 : ℤ) ≠ 0 := by exact_mod_cast hg1.ne'
  have gz2 : (g2 : ℤ) ≠ 0 := by exact_mod_cast hg2.ne'
  have fz1 : (f1 : ℤ) ≠ 0 := by exact_mod_cast hf1.ne'
  have fz2 : (f2 : ℤ) ≠ 0 := by exact_mod_cast hf2.ne'
  push_cast
  by_cases A : (f1 : ℤ) ^ 2 ∣ D
  · obtain ⟨E, rfl⟩ := A
    have eD1 : ((g1 : ℤ) * v1) ^ 2 * ((f1 : ℤ) ^ 2 * E) / ((g1 : ℤ) * f1) ^ 2 = (v1 : ℤ) ^ 2 * E := by
      rw [show ((g1 : ℤ) * v1) ^ 2 * ((f1 : ℤ) ^ 2 * E) = ((g1 : ℤ) * f1) ^ 2 * ((v1 : ℤ) ^ 2 * E) by
        ring, Int.mul_ediv_cancel_left _ (by positivity)]
    rw [eD1, Int.mul_ediv_cancel_left _ (by positivity), if_pos (dvd_mul_right _ _)]
    have icop : IsCoprime ((f2 : ℤ) ^ 2) ((v1 : ℤ) ^ 2) :=
      IsCoprime.pow (Nat.isCoprime_iff_coprime.mpr (cMN v1 f2 v1M f2N).symm)
    by_cases B : (f2 : ℤ) ^ 2 ∣ E
    · obtain ⟨Y, rfl⟩ := B
      rw [if_pos ⟨Y, by ring⟩, if_pos ⟨(v1 : ℤ) ^ 2 * Y, by ring⟩]
      have q1 : (f1 : ℤ) ^ 2 * ((f2 : ℤ) ^ 2 * Y) / ((f1 : ℤ) * f2) ^ 2 = Y := by
        rw [show (f1 : ℤ) ^ 2 * ((f2 : ℤ) ^ 2 * Y) = ((f1 : ℤ) * f2) ^ 2 * Y by ring,
          Int.mul_ediv_cancel_left _ (by positivity)]
      have q2 : (f2 : ℤ) ^ 2 * Y = (f2 : ℤ) ^ 2 * Y := rfl
      have q3 : (v1 : ℤ) ^ 2 * ((f2 : ℤ) ^ 2 * Y) / (f2 : ℤ) ^ 2 = (v1 : ℤ) ^ 2 * Y := by
        rw [show (v1 : ℤ) ^ 2 * ((f2 : ℤ) ^ 2 * Y) = (f2 : ℤ) ^ 2 * ((v1 : ℤ) ^ 2 * Y) by ring,
          Int.mul_ediv_cancel_left _ (by positivity)]
      have q4 : ((g1 : ℤ) * g2 * ((v1 : ℤ) * v2)) ^ 2 * ((f1 : ℤ) ^ 2 * ((f2 : ℤ) ^ 2 * Y)) /
          ((g1 : ℤ) * f1 * ((g2 : ℤ) * f2)) ^ 2 = ((v1 : ℤ) * v2) ^ 2 * Y := by
        rw [show ((g1 : ℤ) * g2 * ((v1 : ℤ) * v2)) ^ 2 * ((f1 : ℤ) ^ 2 * ((f2 : ℤ) ^ 2 * Y)) =
          ((g1 : ℤ) * f1 * ((g2 : ℤ) * f2)) ^ 2 * (((v1 : ℤ) * v2) ^ 2 * Y) by ring,
          Int.mul_ediv_cancel_left _ (by positivity)]
      have q5 : ((g2 : ℤ) * v2) ^ 2 * ((v1 : ℤ) ^ 2 * ((f2 : ℤ) ^ 2 * Y)) / ((g2 : ℤ) * f2) ^ 2 =
          ((v1 : ℤ) * v2) ^ 2 * Y := by
        rw [show ((g2 : ℤ) * v2) ^ 2 * ((v1 : ℤ) ^ 2 * ((f2 : ℤ) ^ 2 * Y)) =
          ((g2 : ℤ) * f2) ^ 2 * (((v1 : ℤ) * v2) ^ 2 * Y) by ring,
          Int.mul_ediv_cancel_left _ (by positivity)]
      rw [q1, q3, q4, q5, rg_key h1 h2 f2 v1 hh1 hh2 (cMN h1 h2 h1M h2N) (cMN h1 f2 h1M f2N).symm
        (cMN v1 h2 v1M h2N) (cMN v1 f2 v1M f2N).symm Y]
      ring
    · rw [if_neg, if_neg]
      · simp
      · intro H; exact B (icop.dvd_of_dvd_mul_left H)
      · intro H
        apply B
        rw [show ((f1 : ℤ) * f2) ^ 2 = (f1 : ℤ) ^ 2 * (f2 : ℤ) ^ 2 by ring] at H
        exact (mul_dvd_mul_iff_left (by positivity)).mp H
  · rw [if_neg A, if_neg (fun H => A (dvd_trans ⟨(f2 : ℤ) ^ 2, by ring⟩ H))]
    simp

end OMA.X152W6

namespace OMA.X152W6

open OMA.S_mo_322761 OMA.X148W4b OMA.X151W4c

theorem vv_expandG (k N : ℕ) (hN : 0 < N) (c : ℤ → ℚ) (D : ℤ) :
    VNStar k N (VN k N c) D = ∑ d ∈ N.divisors, ∑ e ∈ N.divisors,
      (d : ℚ) ^ (k - 2) * (e : ℚ) ^ (k - 1) *
        ((cntG N d e D : ℚ) * c (((N / d : ℕ) : ℤ) ^ 2 * D / (e : ℤ) ^ 2)) := by
  by_cases hD : D % 4 = 0 ∨ D % 4 = 1
  · rw [vv_expand k N hN c D hD]
    rfl
  · rw [VNStar, if_neg hD]
    symm
    apply Finset.sum_eq_zero
    intro d _
    apply Finset.sum_eq_zero
    intro e _
    have : cntG N d e D = 0 := by
      unfold cntG
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro s _ hs
      have : (4 : ℤ) ∣ (s : ℤ) ^ 2 - D := dvd_trans (dvd_mul_right _ _) hs.1
      have h2 := sq_mod4 (s : ℤ)
      omega
    rw [this]; simp

theorem divsum (M N : ℕ) (co : Nat.Coprime M N) (F : ℕ → ℚ) :
    ∑ d ∈ (M * N).divisors, F d = ∑ a ∈ M.divisors, ∑ b ∈ N.divisors, F (a * b) := by
  rw [Nat.divisors_mul, Finset.mul_def, Finset.sum_image (Nat.Coprime.mul_injOn_divisors co),
    Finset.sum_product]

theorem part4 (k : ℕ) (c : ℤ → ℚ) (M N : ℕ) (hM : 1 ≤ M) (hN : 1 ≤ N) (co : Nat.Coprime M N)
    (D : ℤ) : VNStar k (M * N) (VN k (M * N) c) D =
      VNStar k M (VN k M (VNStar k N (VN k N c))) D := by
  rw [vv_expandG k (M * N) (by positivity) c D, vv_expandG k M hM _ D, divsum M N co]
  apply Finset.sum_congr rfl
  intro d1 hd1
  rw [Finset.sum_congr rfl (fun d2 _ => divsum M N co _), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e1 he1
  rw [vv_expandG k N hN c, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d2 hd2
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e2 he2
  exact term_id k M N d1 e1 d2 e2 hM hN co (Nat.dvd_of_mem_divisors hd1)
    (Nat.dvd_of_mem_divisors he1) (Nat.dvd_of_mem_divisors hd2) (Nat.dvd_of_mem_divisors he2) c D

end OMA.X152W6

namespace OMA.X152W6

open OMA.S_mo_322761 OMA.X148W4b OMA.X151W4c

def LIN (S : (ℤ → ℚ) → (ℤ → ℚ)) : Prop :=
  ∀ f g x, S (fun D => f D - x * g D) = fun D => S f D - x * S g D

theorem lin_zero (S : (ℤ → ℚ) → (ℤ → ℚ)) (h : LIN S) : S (fun _ => 0) = fun _ => 0 := by
  have := h (fun _ => 0) (fun _ => 0) 1
  simp only [mul_zero, sub_zero, one_mul, sub_self] at this
  exact this

theorem lin_add (S : (ℤ → ℚ) → (ℤ → ℚ)) (h : LIN S) (f g : ℤ → ℚ) :
    S (fun D => f D + g D) = fun D => S f D + S g D := by
  have := h f g (-1)
  simp only [neg_one_mul, sub_neg_eq_add] at this
  exact this

theorem lin_smul (S : (ℤ → ℚ) → (ℤ → ℚ)) (h : LIN S) (x : ℚ) (f : ℤ → ℚ) :
    S (fun D => x * f D) = fun D => x * S f D := by
  have := h (fun _ => 0) f (-x)
  simp only [neg_mul, sub_neg_eq_add, zero_add] at this
  rw [this, lin_zero S h]
  funext D; ring

theorem lin_sum (S : (ℤ → ℚ) → (ℤ → ℚ)) (h : LIN S) (s : Finset ℕ) (x : ℕ → ℚ)
    (f : ℕ → ℤ → ℚ) :
    S (fun D => ∑ j ∈ s, x j * f j D) = fun D => ∑ j ∈ s, x j * S (f j) D := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact lin_zero S h
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [lin_add S h (fun D => x a * f a D) (fun D => ∑ j ∈ s, x j * f j D), ih, lin_smul S h]

theorem lin_comp (S T : (ℤ → ℚ) → (ℤ → ℚ)) (hS : LIN S) (hT : LIN T) : LIN (fun f => T (S f)) := by
  intro f g x
  simp only
  rw [hS, hT]

theorem fold_lin (k n : ℕ) : ∀ l : List ℕ,
    LIN (fun g => l.foldl (fun acc p => heckePrimePow k p (n.factorization p) acc) g)
  | [] => fun f g x => rfl
  | p :: l => by
    have := lin_comp _ _ (fun f g x => hpp_lin k p (n.factorization p) f g x) (fold_lin k n l)
    exact this

theorem heckeOp_lin (k n : ℕ) : LIN (heckeOp k n) := by
  have : heckeOp k n = fun c => (n.primeFactors.sort (· ≤ ·)).foldl
      (fun acc p => heckePrimePow k p (n.factorization p) acc) (filt c) := rfl
  rw [this]
  exact lin_comp _ _ (fun f g x => filt_lin f g x) (fold_lin k n _)

theorem psi_mul (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) (co : Nat.Coprime a b) :
    dedekindPsi (a * b) = dedekindPsi a * dedekindPsi b := by
  unfold dedekindPsi
  rw [Nat.Coprime.primeFactors_mul co, Finset.prod_union (Nat.Coprime.disjoint_primeFactors co)]
  push_cast
  ring

end OMA.X152W6

namespace OMA.X152W6

open OMA.S_mo_322761 OMA.X148W4b OMA.X151W4c

theorem part1 (k : ℕ) (hk : 2 ≤ k) : ∀ N : ℕ, 1 ≤ N → ∀ (c : ℤ → ℚ) (D : ℤ),
    VNStar k N (VN k N c) D =
      ∑ t ∈ N.divisors, dedekindPsi t * ((t : ℚ) ^ (k - 2)) * heckeOp k (N / t) c D := by
  intro N
  induction N using Nat.recOnPrimeCoprime with
  | zero => intro h; omega
  | prime_pow p n hp => intro _ c D; exact part1_pp k hk c p hp n D
  | coprime a b ha hb co Pa Pb =>
    intro _ c D
    rw [part4 k c a b (by omega) (by omega) co, Pa (by omega)]
    have hbf : VNStar k b (VN k b c) = fun E => ∑ t ∈ b.divisors,
        (dedekindPsi t * (t : ℚ) ^ (k - 2)) * heckeOp k (b / t) c E :=
      funext fun E => Pb (by omega) c E
    rw [hbf, divsum a b co]
    apply Finset.sum_congr rfl
    intro t1 ht1
    have := congrFun (lin_sum _ (heckeOp_lin k (a / t1)) b.divisors
      (fun t => dedekindPsi t * (t : ℚ) ^ (k - 2)) (fun t => heckeOp k (b / t) c)) D
    rw [this, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t2 ht2
    have h1 : t1 ∣ a := Nat.dvd_of_mem_divisors ht1
    have h2 : t2 ∣ b := Nat.dvd_of_mem_divisors ht2
    have ct : Nat.Coprime t1 t2 :=
      Nat.Coprime.coprime_dvd_left h1 (Nat.Coprime.coprime_dvd_right h2 co)
    have t1pos : 0 < t1 := Nat.pos_of_mem_divisors ht1
    have t2pos : 0 < t2 := Nat.pos_of_mem_divisors ht2
    have q1 : 1 ≤ a / t1 := Nat.div_pos (Nat.le_of_dvd (by omega) h1) t1pos
    have q2 : 1 ≤ b / t2 := Nat.div_pos (Nat.le_of_dvd (by omega) h2) t2pos
    have cq' : Nat.Coprime (a / t1) (b / t2) :=
      Nat.Coprime.coprime_dvd_left (Nat.div_dvd_of_dvd h1)
        (Nat.Coprime.coprime_dvd_right (Nat.div_dvd_of_dvd h2) co)
    rw [← Nat.div_mul_div_comm h1 h2, part2 k c _ _ q1 q2 cq', psi_mul t1 t2 t1pos.ne' t2pos.ne' ct]
    push_cast
    ring

end OMA.X152W6

theorem OMA.solution : type_of% @OMA.S_mo_322761.main := by
  intro k hk c
  exact ⟨fun N hN D => OMA.X152W6.part1 k hk N hN c D,
    fun m n hm hn hmn D => OMA.X151W4c.part2 k c m n hm hn hmn D,
    fun p a hp ha D => OMA.X148W4b.part3 k c p a hp ha D,
    fun M N hM hN co D => OMA.X152W6.part4 k c M N hM hN co D,
    fun p hp D => OMA.X148W4b.part5 k hk c p hp D⟩
