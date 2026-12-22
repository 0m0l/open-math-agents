import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3_H1_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R2.H4.R3.H1.R1.H2.R1.H1.R1
-- of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R2.H4.R3.H1.R1.H2.R1.H1
-- Credit: @fyzmesa

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3_H1_R1_H2_R1_H1_R1

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3_H1_R1
  (residual_weight)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3_H1_R1_H2_R1
  (composite_of_div)

def H1 : Prop :=
  ∃ A : ℕ, ∀ a e : ℕ, 20 ≤ a → a % 8 = 4 → a.Coprime 4849845 →
    256 ≤ e → e % 256 = 0 → ∀ S : Finset ℕ,
    (∀ p ∈ S, p.Prime ∧ 1450 < p ∧ ¬ 3 ∣ p + 1 ∧ ¬ 7 ∣ p + 1) →
    (∀ c ∈ ({5, 13, 67} : Finset ℕ), ∃! p, p ∈ S ∧ c ∣ p + 1) →
    (2 ^ a + 1) * (17 ^ e + 1) * (∏ p ∈ S, (p + 1)) =
      2 ^ (a - 8) * 17 ^ (e - 1) * 4355 * ∏ p ∈ S, p →
    (∀ q : ℕ, q.Prime → q ∉ ({2, 5, 13, 17, 67} : Finset ℕ) →
      (q ∣ 2 ^ a + 1 → q ∈ S ∧ 8 ∣ q - 1 ∧ ∀ p ∈ S, ¬ q ∣ p + 1) ∧
      (q ∣ 17 ^ e + 1 → q ∈ S ∧ 512 ∣ q - 1 ∧ ∀ p ∈ S, ¬ q ∣ p + 1) ∧
      (∀ p ∈ S, q ∣ p + 1 → q ∈ S ∧ ¬ q ^ 2 ∣ p + 1) ∧
      (∀ p1 ∈ S, ∀ p2 ∈ S, q ∣ p1 + 1 → q ∣ p2 + 1 → p1 = p2)) →
    (1663 ∈ S ∧ (∀ p ∈ S, 1663 ≤ p) ∧
      18223 ∈ S ∧ (∀ p ∈ S.erase 1663, 18223 ≤ p) ∧
      (∃! p, p ∈ S ∧ 2 * 1663 ∣ p + 1) ∧
      (∃ M ∈ S, 1663 < M ∧ (∀ p ∈ S, p ≤ M) ∧
        ((M ∣ 2 ^ a + 1 ∧ 8 ∣ M - 1) ∨ (M ∣ 17 ^ e + 1 ∧ 512 ∣ M - 1)))) →
    (1 + 1 / (2 : ℚ) ^ a) * (1 + 1 / (17 : ℚ) ^ e) *
      ∏ p ∈ S, (1 + 1 / (p : ℚ)) = 4355 / 4352 → a ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ a e : ℕ, 20 ≤ a → a % 8 = 4 → a.Coprime 4849845 →
    256 ≤ e → e % 256 = 0 → ∀ S : Finset ℕ,
    (∀ p ∈ S, p.Prime ∧ 1450 < p ∧ ¬ 3 ∣ p + 1 ∧ ¬ 7 ∣ p + 1) →
    (∀ c ∈ ({5, 13, 67} : Finset ℕ), ∃! p, p ∈ S ∧ c ∣ p + 1) →
    (2 ^ a + 1) * (17 ^ e + 1) * (∏ p ∈ S, (p + 1)) =
      2 ^ (a - 8) * 17 ^ (e - 1) * 4355 * ∏ p ∈ S, p →
    (∀ q : ℕ, q.Prime → q ∉ ({2, 5, 13, 17, 67} : Finset ℕ) →
      (q ∣ 2 ^ a + 1 → q ∈ S ∧ 8 ∣ q - 1 ∧ ∀ p ∈ S, ¬ q ∣ p + 1) ∧
      (q ∣ 17 ^ e + 1 → q ∈ S ∧ 512 ∣ q - 1 ∧ ∀ p ∈ S, ¬ q ∣ p + 1) ∧
      (∀ p ∈ S, q ∣ p + 1 → q ∈ S ∧ ¬ q ^ 2 ∣ p + 1) ∧
      (∀ p1 ∈ S, ∀ p2 ∈ S, q ∣ p1 + 1 → q ∣ p2 + 1 → p1 = p2)) →
    (1663 ∈ S ∧ (∀ p ∈ S, 1663 ≤ p) ∧
      20479 ∈ S ∧ (∀ p ∈ S.erase 1663, 20479 ≤ p) ∧
      (∃! p, p ∈ S ∧ 2 * 1663 ∣ p + 1) ∧
      (∃ M ∈ S, 1663 < M ∧ (∀ p ∈ S, p ≤ M) ∧
        ((M ∣ 2 ^ a + 1 ∧ 8 ∣ M - 1) ∨ (M ∣ 17 ^ e + 1 ∧ 512 ∣ M - 1)))) →
    (1 + 1 / (2 : ℚ) ^ a) * (1 + 1 / (17 : ℚ) ^ e) *
      ∏ p ∈ S, (1 + 1 / (p : ℚ)) = 4355 / 4352 → a ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ a e : ℕ, 20 ≤ a → a % 8 = 4 → a.Coprime 4849845 →
    256 ≤ e → e % 256 = 0 → ∀ S : Finset ℕ,
    (∀ p ∈ S, p.Prime ∧ 1450 < p ∧ ¬ 3 ∣ p + 1 ∧ ¬ 7 ∣ p + 1) →
    (∀ c ∈ ({5, 13, 67} : Finset ℕ), ∃! p, p ∈ S ∧ c ∣ p + 1) →
    (2 ^ a + 1) * (17 ^ e + 1) * (∏ p ∈ S, (p + 1)) =
      2 ^ (a - 8) * 17 ^ (e - 1) * 4355 * ∏ p ∈ S, p →
    (∀ q : ℕ, q.Prime → q ∉ ({2, 5, 13, 17, 67} : Finset ℕ) →
      (q ∣ 2 ^ a + 1 → q ∈ S ∧ 8 ∣ q - 1 ∧ ∀ p ∈ S, ¬ q ∣ p + 1) ∧
      (q ∣ 17 ^ e + 1 → q ∈ S ∧ 512 ∣ q - 1 ∧ ∀ p ∈ S, ¬ q ∣ p + 1) ∧
      (∀ p ∈ S, q ∣ p + 1 → q ∈ S ∧ ¬ q ^ 2 ∣ p + 1) ∧
      (∀ p1 ∈ S, ∀ p2 ∈ S, q ∣ p1 + 1 → q ∣ p2 + 1 → p1 = p2)) →
    (1663 ∈ S ∧ (∀ p ∈ S, 1663 ≤ p) ∧
      34303 ∈ S ∧ (∀ p ∈ S.erase 1663, 34303 ≤ p) ∧
      (∃! p, p ∈ S ∧ 2 * 1663 ∣ p + 1) ∧
      (∃ M ∈ S, 1663 < M ∧ (∀ p ∈ S, p ≤ M) ∧
        ((M ∣ 2 ^ a + 1 ∧ 8 ∣ M - 1) ∨ (M ∣ 17 ^ e + 1 ∧ 512 ∣ M - 1)))) →
    (1 + 1 / (2 : ℚ) ^ a) * (1 + 1 / (17 : ℚ) ^ e) *
      ∏ p ∈ S, (1 + 1 / (p : ℚ)) = 4355 / 4352 → a ≤ A

section

private def bFn (t j : ℕ) : ℕ :=
  if j = 0 then (if t < 131071 then 131071 else if t < 524287 then 524287 else 3000000)
  else if j = 1 then 1114111
  else if j = 2 then 2367487
  else if j = 3 then (if t < 78607 then 78607 else 3000000)
  else 2672671

private theorem bFn_ge_four (t j : ℕ) : 4 ≤ bFn t j := by
  dsimp [bFn]
  split_ifs <;> omega

private theorem bFn_le_3000000 (t j : ℕ) : bFn t j ≤ 3000000 := by
  dsimp [bFn]
  split_ifs <;> omega

private theorem cutoff_all {t p k j : ℕ} (ht12 : 12000 ≤ t) (hp : p.Prime)
    (ht : t < p) (hj : j < 5) (eq : p + 1 = 2 ^ k * 17 ^ j) :
    bFn t j ≤ p := by
  by_contra! small
  have hle3 : p < 3000000 := lt_of_lt_of_le small (bFn_le_3000000 t j)
  have hk : k < 22 := by
    by_contra! large
    have hpow := Nat.pow_le_pow_right (n := 2) (by decide : 0 < 2) large
    have hprod := Nat.le_mul_of_pos_right (2 ^ k) (by positivity : 0 < 17 ^ j)
    omega
  have tab : ∀ k0 : Fin 22, ∀ j0 : Fin 5,
      let r := 2 ^ k0.val * 17 ^ j0.val - 1
      12000 < r → r < 3000000 →
      ((r = 78607 ∧ j0.val = 3) ∨ (r = 131071 ∧ j0.val = 0) ∨
        (r = 524287 ∧ j0.val = 0) ∨ (r = 1114111 ∧ j0.val = 1) ∨
        (r = 2367487 ∧ j0.val = 2) ∨ (r = 2672671 ∧ j0.val = 4)) ∨
      ∃ d ∈ ({3, 7, 13, 43, 71, 79, 157, 167, 179, 223} : Finset ℕ),
        1 < d ∧ d < r ∧ d ∣ r := by
    decide +kernel
  have h := tab ⟨k, hk⟩ ⟨j, hj⟩
  dsimp only at h
  have ep : 2 ^ k * 17 ^ j - 1 = p := by omega
  rw [ep] at h
  have hmem := (h (by omega) hle3).resolve_right (fun bad => composite_of_div bad hp)
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    ((dsimp [bFn] at small; try split_ifs at small) <;> omega)

private theorem find_least6 {a e t l : ℕ} {P C D : Finset ℕ} {R : ℚ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 17 ^ e * ∏ p ∈ P, p)
    (eq : (1 + 1 / (2 : ℚ) ^ a) * (1 + 1 / (17 : ℚ) ^ e) *
      ∏ p ∈ P \ C, (1 + 1 / (p : ℚ)) = R)
    (available : ∀ p ∈ P \ C, ∀ c ∈ C, c ∣ p + 1 → c ∈ D)
    (ha : 20 ≤ a) (he : 6 ≤ e) (ht : 4 ≤ t) (hl : 1 ≤ l)
    (b : ℕ → ℕ) (hb : ∀ j < l, 4 ≤ b j)
    (lo : ∀ p ∈ P \ C, t < p → ∀ k j : ℕ, j < l → p + 1 = 2 ^ k * 17 ^ j → b j ≤ p)
    (limit : (1 + 1 / (2 : ℚ) ^ 20) * (1 + 1 / (17 : ℚ) ^ 6) *
      (((∏ j ∈ Finset.range l, (((b j : ℕ) : ℚ) + 1) / (((b j : ℕ) : ℚ) - 3)) *
        ((17 : ℚ) ^ l / (17 ^ l - 3))) * (((t : ℚ) + 1) / ((t : ℚ) - 1)) ^ D.card) < R) :
    ∃ p ∈ P \ C, p ≤ t ∧ ∀ q ∈ P \ C, p ≤ q := by
  classical
  have existsSmall : ∃ p ∈ P \ C, p ≤ t := by
    by_contra! far
    have weight := residual_weight hP E available ht (fun p hp => (far p hp).le) hl b hb
      (fun p hp => lo p hp (far p hp))
    have pow2 : (2 : ℚ) ^ 20 ≤ 2 ^ a := pow_le_pow_right₀ (by norm_num) ha
    have pow17 : (17 : ℚ) ^ 6 ≤ 17 ^ e := pow_le_pow_right₀ (by norm_num) he
    have s2 := add_le_add_right (one_div_le_one_div_of_le (by positivity) pow2) 1
    have s17 := add_le_add_right (one_div_le_one_div_of_le (by positivity) pow17) 1
    have hprod : (0 : ℚ) ≤ ∏ p ∈ P \ C, (1 + 1 / (p : ℚ)) :=
      Finset.prod_nonneg fun _ _ => by positivity
    have le := mul_le_mul (mul_le_mul s2 s17 (by positivity) (by positivity)) weight hprod
      (by positivity)
    rw [eq] at le
    exact (not_lt_of_ge le) limit
  obtain ⟨x, hx, hxt⟩ := existsSmall
  let Q := P \ C
  have ne : Q.Nonempty := ⟨x, hx⟩
  exact ⟨Q.min' ne, Q.min'_mem ne, (Q.min'_le x hx).trans hxt, fun q hq => Q.min'_le q hq⟩

private theorem least_shape_D {a e q : ℕ} {P C D : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 17 ^ e * ∏ p ∈ P, p)
    (hq : q ∈ P \ C) (least : ∀ p ∈ P \ C, q ≤ p)
    (available : ∀ c ∈ C, c ∣ q + 1 → c ∈ D)
    (hD_prime : ∀ d ∈ D, d.Prime ∧ d ≠ 2 ∧ d ≠ 17)
    (hD_sqfree : ∀ d ∈ D, ¬ d ^ 2 ∣ q + 1) :
    ∃ k j : ℕ, ∃ U : Finset ℕ, U ⊆ D ∧ q + 1 = 2 ^ k * 17 ^ j * ∏ d ∈ U, d := by
  classical
  obtain ⟨close, _, _, _, _, _, _⟩ := facts hP (prime_dvd_prime_pow (by decide : Nat.Prime 17)) E
  have hqP : q ∈ P := (Finset.mem_sdiff.mp hq).1
  have hq_prime : q.Prime := (hP q hqP).1
  have hq_ne2 : q ≠ 2 := (hP q hqP).2
  let U := D.filter (fun d => d ∣ q + 1)
  have hU_sub : U ⊆ D := Finset.filter_subset _ _
  refine ⟨(q + 1).factorization 2, (q + 1).factorization 17, U, hU_sub, ?_⟩
  have hU_pos : 0 < ∏ d ∈ U, d :=
    Finset.prod_pos fun d hd => (hD_prime d (hU_sub hd)).1.pos
  apply Nat.eq_of_factorization_eq (Nat.succ_ne_zero q) (by positivity)
  intro r
  rw [Nat.factorization_mul (by positivity) hU_pos.ne',
      Nat.factorization_mul (by positivity) (by positivity),
      Finsupp.add_apply, Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two,
      Nat.Prime.factorization_pow (by decide : Nat.Prime 17),
      Finsupp.single_apply, Finsupp.single_apply]
  have hprod_fac : (∏ d ∈ U, d).factorization r = if r ∈ U then 1 else 0 := by
    rw [Nat.factorization_prod (fun d hd => (hD_prime d (hU_sub hd)).1.ne_zero)]
    simp only [Finset.sum_apply']
    have hterm : ∀ d ∈ U, d.factorization r = if d = r then 1 else 0 := by
      intro d hd
      rw [(hD_prime d (hU_sub hd)).1.factorization, Finsupp.single_apply]
    rw [Finset.sum_congr rfl hterm]
    simp only [Finset.sum_ite_eq']
  rw [hprod_fac]
  by_cases hr2 : r = 2
  · subst hr2
    have hnotU : 2 ∉ U := fun h => (hD_prime 2 (hU_sub h)).2.1 rfl
    simp [hnotU]
  · by_cases hr17 : r = 17
    · subst hr17
      have hnotU : 17 ∉ U := fun h => (hD_prime 17 (hU_sub h)).2.2 rfl
      simp [hnotU]
    · simp only [Ne.symm hr2, Ne.symm hr17, ↓reduceIte, zero_add, add_zero]
      by_cases hrU : r ∈ U
      · rw [if_pos hrU]
        have hrD : r ∈ D := hU_sub hrU
        have hr_prime : r.Prime := (hD_prime r hrD).1
        have hr_dvd : r ∣ q + 1 := (Finset.mem_filter.mp hrU).2
        have hr_nsq : ¬ r ^ 2 ∣ q + 1 := hD_sqfree r hrD
        have hge1 : 1 ≤ (q + 1).factorization r :=
          (hr_prime.dvd_iff_one_le_factorization (Nat.succ_ne_zero q)).mp hr_dvd
        have hlt2 : (q + 1).factorization r < 2 := by
          by_contra! hge2
          exact hr_nsq ((hr_prime.pow_dvd_iff_le_factorization (Nat.succ_ne_zero q)).mpr hge2)
        exact Nat.le_antisymm (Nat.lt_succ_iff.mp hlt2) hge1
      · rw [if_neg hrU]
        by_cases hrp : r.Prime
        · apply Nat.factorization_eq_zero_of_not_dvd
          intro hdvd
          have hr17' : r ∉ ({17} : Finset ℕ) := by simp [hr17]
          have hrP : r ∈ P := close r hrp hr2 hr17' q hqP hdvd
          have h2q : 2 ∣ q + 1 := by
            have := hq_prime.eq_two_or_odd.resolve_left hq_ne2
            omega
          have hcop : Nat.Coprime 2 r := (Nat.coprime_primes Nat.prime_two hrp).mpr (Ne.symm hr2)
          have hle : 2 * r ≤ q + 1 := Nat.le_of_dvd (Nat.succ_pos q) (hcop.mul_dvd_of_dvd_of_dvd h2q hdvd)
          have hr2_le : 2 ≤ r := hrp.two_le
          have hr_lt_q : r < q := by omega
          have hrC : r ∈ C := by
            by_contra hnotC
            have := least r (Finset.mem_sdiff.mpr ⟨hrP, hnotC⟩)
            omega
          have hrD : r ∈ D := available r hrC hdvd
          exact hrU (Finset.mem_filter.mpr ⟨hrD, hdvd⟩)
        · exact Nat.factorization_eq_zero_of_not_prime (q + 1) hrp

private def lhsNum (t dlen : ℕ) : ℕ :=
  (2 ^ 20 + 1) * (17 ^ 6 + 1) *
    (bFn t 0 + 1) * (bFn t 1 + 1) * (bFn t 2 + 1) * (bFn t 3 + 1) * (bFn t 4 + 1) *
    (17 ^ 5) * (t + 1) ^ dlen

private def lhsDen (t dlen : ℕ) : ℕ :=
  (2 ^ 20) * (17 ^ 6) *
    (bFn t 0 - 3) * (bFn t 1 - 3) * (bFn t 2 - 3) * (bFn t 3 - 3) * (bFn t 4 - 3) *
    (17 ^ 5 - 3) * (t - 1) ^ dlen

private def subsetProds : List ℕ → List ℕ
  | [] => [1]
  | d :: ds =>
    let ps := subsetProds ds
    ps ++ ps.map (fun x => d * x)

private theorem prod_mem_subsetProds : ∀ (D : List ℕ) (U : Finset ℕ),
    (∀ x ∈ U, x ∈ D) → (∏ x ∈ U, x) ∈ subsetProds D
  | [], U, hU => by
    have hU0 : U = ∅ := Finset.eq_empty_of_forall_notMem fun x hx => by
      simpa using hU x hx
    subst hU0
    simp [subsetProds]
  | d :: ds, U, hU => by
    classical
    simp only [subsetProds, List.mem_append, List.mem_map]
    by_cases hd : d ∈ U
    · right
      refine ⟨∏ x ∈ U.erase d, x, ?_, ?_⟩
      · apply prod_mem_subsetProds ds (U.erase d)
        intro x hx
        obtain ⟨hne, hxU⟩ := Finset.mem_erase.mp hx
        exact (List.mem_cons.mp (hU x hxU)).resolve_left hne
      · exact Finset.mul_prod_erase U id hd
    · left
      apply prod_mem_subsetProds ds U
      intro x hx
      exact (List.mem_cons.mp (hU x hx)).resolve_left (fun h => hd (h ▸ hx))

private def witnesses : List ℕ :=
  [2, 3, 5, 7, 11, 13, 19, 23, 29, 43, 53, 61, 67, 71, 73, 79, 83, 157, 167, 173, 179, 181, 191, 223]

private def isCompositeW (q : ℕ) : Bool :=
  witnesses.any (fun d => decide (1 < d ∧ d < q ∧ q % d = 0))

private theorem not_prime_of_isCompositeW {q : ℕ} (h : isCompositeW q = true) : ¬ q.Prime := by
  simp only [isCompositeW, List.any_eq_true, decide_eq_true_eq] at h
  obtain ⟨d, _, h1, h2, hmod⟩ := h
  intro hp
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hmod) with rfl | rfl <;> omega

private def checkVal (lo t num den : ℕ) (D allowed : List ℕ) (val : ℕ) : Bool :=
  if val ≤ lo + 1 || t + 1 < val then true
  else
    let q := val - 1
    decide (val % 3 = 0 ∨ val % 7 = 0) ||
    decide (num * q ≤ (q + 1) * den) ||
    isCompositeW q ||
    D.contains q ||
    allowed.contains q

private def checkAllVals (lo t num den : ℕ) (D allowed : List ℕ) : Bool :=
  (subsetProds D).all fun prod_d =>
    (List.range 5).all fun j =>
      (List.range 20).all fun k =>
        checkVal lo t num den D allowed (2 ^ k * 17 ^ j * prod_d)

private inductive RefuteTree
  | node (t : ℕ) (children : List (ℕ × RefuteTree)) : RefuteTree

mutual
private def checkTree (lo : ℕ) (D : List ℕ) (num den : ℕ) : RefuteTree → Bool
  | .node t children =>
    decide (12000 ≤ t ∧ t ≤ 1000000) &&
    decide (lhsNum t D.length * den < num * lhsDen t D.length) &&
    checkAllVals lo t num den D (children.map Prod.fst) &&
    checkChildren D num den children

private def checkChildren (D : List ℕ) (num den : ℕ) : List (ℕ × RefuteTree) → Bool
  | [] => true
  | (q, sub) :: rest =>
    let D' := q :: D.filter (fun d => decide ((q + 1) % d ≠ 0))
    let n' := num * q
    let d' := den * (q + 1)
    let g := Nat.gcd n' d'
    checkTree q D' (n' / g) (d' / g) sub && checkChildren D num den rest
end

private theorem checkChildren_mem {D : List ℕ} {num den : ℕ} {children : List (ℕ × RefuteTree)}
    (h : checkChildren D num den children = true) {q : ℕ} {sub : RefuteTree}
    (hmem : (q, sub) ∈ children) :
    let D' := q :: D.filter (fun d => decide ((q + 1) % d ≠ 0))
    let n' := num * q
    let d' := den * (q + 1)
    let g := Nat.gcd n' d'
    checkTree q D' (n' / g) (d' / g) sub = true := by
  induction children with
  | nil => cases hmem
  | cons hd tl ih =>
    rcases hd with ⟨q0, sub0⟩
    simp only [checkChildren, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hmem with heq | htl
    · cases heq; exact h.1
    · exact ih h.2 htl

private theorem limit_of_lhsNum {t dlen num den : ℕ} {D : Finset ℕ}
    (ht : 4 ≤ t) (hcard : D.card ≤ dlen) (hden : 0 < den)
    (hlt : lhsNum t dlen * den < num * lhsDen t dlen) :
    (1 + 1 / (2 : ℚ) ^ 20) * (1 + 1 / (17 : ℚ) ^ 6) *
      (((∏ j ∈ Finset.range 5, (((bFn t j : ℕ) : ℚ) + 1) / (((bFn t j : ℕ) : ℚ) - 3)) *
        ((17 : ℚ) ^ 5 / (17 ^ 5 - 3))) * (((t : ℚ) + 1) / ((t : ℚ) - 1)) ^ D.card) <
      (num : ℚ) / (den : ℚ) := by
  have ht1 : (1 : ℚ) ≤ ((t : ℚ) + 1) / ((t : ℚ) - 1) := by
    rw [le_div_iff₀ (by exact_mod_cast (by omega : 0 < (t : ℤ) - 1))]
    linarith
  have hpow_le : (((t : ℚ) + 1) / ((t : ℚ) - 1)) ^ D.card ≤
      (((t : ℚ) + 1) / ((t : ℚ) - 1)) ^ dlen :=
    pow_le_pow_right₀ ht1 hcard
  have hprod_pos : (0 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ 20) * (1 + 1 / (17 : ℚ) ^ 6) *
      ((∏ j ∈ Finset.range 5, (((bFn t j : ℕ) : ℚ) + 1) / (((bFn t j : ℕ) : ℚ) - 3)) *
        ((17 : ℚ) ^ 5 / (17 ^ 5 - 3))) := by
    have hbpos : ∀ j ∈ Finset.range 5,
        (0 : ℚ) ≤ (((bFn t j : ℕ) : ℚ) + 1) / (((bFn t j : ℕ) : ℚ) - 3) := by
      intro j _
      have := bFn_ge_four t j
      have h1 : (0 : ℚ) < ((bFn t j : ℕ) : ℚ) - 3 := by
        have : (4 : ℚ) ≤ (bFn t j : ℕ) := by exact_mod_cast this
        linarith
      positivity
    have := Finset.prod_nonneg hbpos
    positivity
  have hstep1 : (1 + 1 / (2 : ℚ) ^ 20) * (1 + 1 / (17 : ℚ) ^ 6) *
      (((∏ j ∈ Finset.range 5, (((bFn t j : ℕ) : ℚ) + 1) / (((bFn t j : ℕ) : ℚ) - 3)) *
        ((17 : ℚ) ^ 5 / (17 ^ 5 - 3))) * (((t : ℚ) + 1) / ((t : ℚ) - 1)) ^ D.card) ≤
      (1 + 1 / (2 : ℚ) ^ 20) * (1 + 1 / (17 : ℚ) ^ 6) *
      (((∏ j ∈ Finset.range 5, (((bFn t j : ℕ) : ℚ) + 1) / (((bFn t j : ℕ) : ℚ) - 3)) *
        ((17 : ℚ) ^ 5 / (17 ^ 5 - 3))) * (((t : ℚ) + 1) / ((t : ℚ) - 1)) ^ dlen) := by
    have := mul_le_mul_of_nonneg_left hpow_le hprod_pos
    linarith
  refine lt_of_le_of_lt hstep1 ?_
  have hb_cast : ∀ j : ℕ, (((bFn t j - 3 : ℕ) : ℚ)) = ((bFn t j : ℕ) : ℚ) - 3 := fun j =>
    Nat.cast_sub (by have := bFn_ge_four t j; omega)
  have ht_cast : (((t - 1 : ℕ) : ℚ)) = (t : ℚ) - 1 := Nat.cast_sub (by omega)
  have h17_cast : (((17 ^ 5 - 3 : ℕ) : ℚ)) = (17 : ℚ) ^ 5 - 3 := by norm_num
  have hb_ne : ∀ j : ℕ, ((bFn t j : ℕ) : ℚ) - 3 ≠ 0 := by
    intro j
    have : (4 : ℚ) ≤ (bFn t j : ℕ) := by exact_mod_cast bFn_ge_four t j
    linarith
  have ht_ne : (t : ℚ) - 1 ≠ 0 := by
    have : (4 : ℚ) ≤ t := by exact_mod_cast ht
    linarith
  have hden_pos : (0 : ℚ) < (den : ℚ) := by exact_mod_cast hden
  have hlhsDen_pos : (0 : ℚ) < (lhsDen t dlen : ℚ) := by
    have h0 : 0 < lhsDen t dlen := by
      dsimp [lhsDen]
      have h0 : 0 < bFn t 0 - 3 := by have := bFn_ge_four t 0; omega
      have h1 : 0 < bFn t 1 - 3 := by have := bFn_ge_four t 1; omega
      have h2 : 0 < bFn t 2 - 3 := by have := bFn_ge_four t 2; omega
      have h3 : 0 < bFn t 3 - 3 := by have := bFn_ge_four t 3; omega
      have h4 : 0 < bFn t 4 - 3 := by have := bFn_ge_four t 4; omega
      have ht0 : 0 < t - 1 := by omega
      have h170 : 0 < 17 ^ 5 - 3 := by decide
      positivity
    exact_mod_cast h0
  have heq_rat : (1 + 1 / (2 : ℚ) ^ 20) * (1 + 1 / (17 : ℚ) ^ 6) *
      (((∏ j ∈ Finset.range 5, (((bFn t j : ℕ) : ℚ) + 1) / (((bFn t j : ℕ) : ℚ) - 3)) *
        ((17 : ℚ) ^ 5 / (17 ^ 5 - 3))) * (((t : ℚ) + 1) / ((t : ℚ) - 1)) ^ dlen) =
      (lhsNum t dlen : ℚ) / (lhsDen t dlen : ℚ) := by
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, lhsNum, lhsDen]
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
    simp only [Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat,
      hb_cast 0, hb_cast 1, hb_cast 2, hb_cast 3, hb_cast 4, ht_cast, h17_cast]
    have h0 := hb_ne 0; have h1 := hb_ne 1; have h2 := hb_ne 2
    have h3 := hb_ne 3; have h4 := hb_ne 4
    have h17_ne : (17 : ℚ) ^ 5 - 3 ≠ 0 := by norm_num
    rw [div_pow]
    field_simp
  rw [heq_rat, div_lt_div_iff₀ hlhsDen_pos hden_pos]
  exact_mod_cast hlt

private theorem step_candidates {a e t num den lo : ℕ} {P C : Finset ℕ} {D allowed : List ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hno37 : ∀ p ∈ P \ C, ¬ 3 ∣ p + 1 ∧ ¬ 7 ∣ p + 1)
    (E : (2 ^ a + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 17 ^ e * ∏ p ∈ P, p)
    (eq : (1 + 1 / (2 : ℚ) ^ a) * (1 + 1 / (17 : ℚ) ^ e) *
      ∏ p ∈ P \ C, (1 + 1 / (p : ℚ)) = (num : ℚ) / (den : ℚ))
    (hden : 0 < den)
    (hlo : ∀ p ∈ P \ C, lo < p)
    (hDC : D.toFinset ⊆ C)
    (available : ∀ p ∈ P \ C, ∀ c ∈ C, c ∣ p + 1 → c ∈ D.toFinset)
    (hD_prime : ∀ d ∈ D.toFinset, d.Prime ∧ d ≠ 2 ∧ d ≠ 17)
    (hD_sqfree : ∀ p ∈ P \ C, ∀ d ∈ D.toFinset, ¬ d ^ 2 ∣ p + 1)
    (ha : 20 ≤ a) (he : 6 ≤ e)
    (ht_lo : 12000 ≤ t) (ht_hi : t ≤ 1000000)
    (hlt : lhsNum t D.length * den < num * lhsDen t D.length)
    (hchk : checkAllVals lo t num den D allowed = true) :
    ∃ q ∈ P \ C, q ∈ allowed ∧ ∀ p ∈ P \ C, q ≤ p := by
  have hlim := limit_of_lhsNum (D := D.toFinset) (by omega) (List.toFinset_card_le D) hden hlt
  obtain ⟨q, hqPC, hq_le_t, hq_least⟩ := find_least6 (l := 5) (b := bFn t)
    hP E eq available ha he (by omega) (by decide)
    (fun j _ => bFn_ge_four t j)
    (fun p hp ht k j hj hjk => cutoff_all ht_lo (hP p (Finset.mem_sdiff.mp hp).1).1 ht hj hjk)
    hlim
  obtain ⟨k, j, U, hUD, hq_eq⟩ := least_shape_D hP E hqPC hq_least
    (available q hqPC) hD_prime (hD_sqfree q hqPC)
  have hq_lo : lo < q := hlo q hqPC
  have hU_mem : ∀ x ∈ U, x ∈ D := fun x hx => List.mem_toFinset.mp (hUD hx)
  have hprod_mem : (∏ x ∈ U, x) ∈ subsetProds D := prod_mem_subsetProds D U hU_mem
  have hprod_pos : 0 < ∏ x ∈ U, x :=
    Finset.prod_pos fun x hx => (hD_prime x (hUD hx)).1.pos
  have hprod_ge1 : 1 ≤ ∏ x ∈ U, x := hprod_pos
  have hj5 : j < 5 := by
    by_contra! hge5
    have h17 := Nat.pow_le_pow_right (n := 17) (by decide : 0 < 17) hge5
    have h2 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    have : 17 ^ 5 ≤ 2 ^ k * 17 ^ j * ∏ x ∈ U, x := by
      calc 17 ^ 5 ≤ 17 ^ j := h17
        _ = 1 * 17 ^ j * 1 := by ring
        _ ≤ 2 ^ k * 17 ^ j * ∏ x ∈ U, x := by gcongr
    omega
  have hk20 : k < 20 := by
    by_contra! hge20
    have h2 := Nat.pow_le_pow_right (n := 2) (by decide : 0 < 2) hge20
    have h17 : 1 ≤ 17 ^ j := Nat.one_le_pow j 17 (by decide)
    have : 2 ^ 20 ≤ 2 ^ k * 17 ^ j * ∏ x ∈ U, x := by
      calc 2 ^ 20 ≤ 2 ^ k := h2
        _ = 2 ^ k * 1 * 1 := by ring
        _ ≤ 2 ^ k * 17 ^ j * ∏ x ∈ U, x := by gcongr
    omega
  simp only [checkAllVals, List.all_eq_true] at hchk
  have hcv := hchk (∏ x ∈ U, x) hprod_mem j (List.mem_range.mpr hj5) k (List.mem_range.mpr hk20)
  rw [← hq_eq] at hcv
  have hrange : (q + 1 ≤ lo + 1 || t + 1 < q + 1) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    omega
  simp only [checkVal, hrange, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel,
    Bool.or_eq_true, decide_eq_true_eq, List.contains_eq_mem] at hcv
  rcases hcv with ((((h37 | hbud) | hcomp) | hqD) | hmem)
  · exfalso
    have ⟨hn3, hn7⟩ := hno37 q hqPC
    rcases h37 with h3 | h7
    · exact hn3 (Nat.dvd_of_mod_eq_zero h3)
    · exact hn7 (Nat.dvd_of_mod_eq_zero h7)
  · exfalso
    have hq_pos : (0 : ℚ) < (q : ℚ) := by exact_mod_cast (hP q (Finset.mem_sdiff.mp hqPC).1).1.pos
    have hmul := Finset.mul_prod_erase (P \ C) (fun p : ℕ => 1 + 1 / (p : ℚ)) hqPC
    have hrem_ge : (1 : ℚ) ≤ ∏ p ∈ (P \ C).erase q, (1 + 1 / (p : ℚ)) :=
      Finset.one_le_prod fun p _ => by linarith [show (0 : ℚ) ≤ 1 / (p : ℚ) by positivity]
    have h2_gt : (1 : ℚ) < 1 + 1 / (2 : ℚ) ^ a := by
      linarith [show (0 : ℚ) < 1 / (2 : ℚ) ^ a by positivity]
    have h17_ge : (1 : ℚ) ≤ 1 + 1 / (17 : ℚ) ^ e := by
      linarith [show (0 : ℚ) ≤ 1 / (17 : ℚ) ^ e by positivity]
    have h1q_pos : (0 : ℚ) < 1 + 1 / (q : ℚ) := by positivity
    have hstrict : 1 + 1 / (q : ℚ) < (num : ℚ) / (den : ℚ) := by
      rw [← eq, ← hmul]
      calc 1 + 1 / (q : ℚ)
          = 1 * 1 * ((1 + 1 / (q : ℚ)) * 1) := by ring
        _ < (1 + 1 / (2 : ℚ) ^ a) * (1 + 1 / (17 : ℚ) ^ e) *
            ((1 + 1 / (q : ℚ)) * ∏ p ∈ (P \ C).erase q, (1 + 1 / (p : ℚ))) := by
          have h12 : (1 : ℚ) < (1 + 1 / (2 : ℚ) ^ a) * (1 + 1 / (17 : ℚ) ^ e) := by nlinarith
          have h34 : 1 + 1 / (q : ℚ) ≤
              (1 + 1 / (q : ℚ)) * ∏ p ∈ (P \ C).erase q, (1 + 1 / (p : ℚ)) := by nlinarith
          nlinarith
    have hq_eq_div : 1 + 1 / (q : ℚ) = ((q : ℚ) + 1) / (q : ℚ) := by field_simp
    rw [hq_eq_div, div_lt_div_iff₀ hq_pos (by exact_mod_cast hden)] at hstrict
    have hbudQ : (num : ℚ) * (q : ℚ) ≤ ((q : ℚ) + 1) * (den : ℚ) := by exact_mod_cast hbud
    linarith
  · exfalso
    exact not_prime_of_isCompositeW hcomp (hP q (Finset.mem_sdiff.mp hqPC).1).1
  · exfalso
    exact (Finset.mem_sdiff.mp hqPC).2 (hDC (List.mem_toFinset.mpr hqD))
  · exact ⟨q, hqPC, hmem, hq_least⟩

private theorem sound_checkTree {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (h17 : 17 ∉ P)
    (E : (2 ^ a + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 17 ^ e * ∏ p ∈ P, p)
    (ha : 20 ≤ a) (he : 6 ≤ e)
    (hno37_all : ∀ p ∈ P, p ∉ ({3, 5, 7, 13, 67} : Finset ℕ) → ¬ 3 ∣ p + 1 ∧ ¬ 7 ∣ p + 1)
    (huniq_all : ∀ d ∈ P, d ≠ 3 → d ≠ 7 → ∀ p1 ∈ P, ∀ p2 ∈ P,
      p1 ∉ ({3, 5, 7, 13, 67} : Finset ℕ) → p2 ∉ ({3, 5, 7, 13, 67} : Finset ℕ) →
      d ∣ p1 + 1 → d ∣ p2 + 1 → p1 = p2)
    (hsqfree_all : ∀ d ∈ P, d ≠ 3 → d ≠ 7 → ∀ p ∈ P,
      p ∉ ({3, 5, 7, 13, 67} : Finset ℕ) → ¬ d ^ 2 ∣ p + 1)
    (tr : RefuteTree) :
    ∀ (C : Finset ℕ) (D : List ℕ) (lo num den : ℕ),
      ({3, 5, 7, 13, 67} : Finset ℕ) ⊆ C →
      C ⊆ P →
      D.toFinset ⊆ C →
      (∀ d ∈ D.toFinset, d ≠ 3 ∧ d ≠ 7) →
      0 < den →
      (1 + 1 / (2 : ℚ) ^ a) * (1 + 1 / (17 : ℚ) ^ e) *
        ∏ p ∈ P \ C, (1 + 1 / (p : ℚ)) = (num : ℚ) / (den : ℚ) →
      (∀ p ∈ P \ C, lo < p) →
      (∀ p ∈ P \ C, ∀ c ∈ C, c ∣ p + 1 → c ∈ D.toFinset) →
      checkTree lo D num den tr = true →
      False := by
  match tr with
  | .node t children =>
    intro C D lo num den hC0 hCP hDC hD_ok hden hR hlo hav hchk
    simp only [checkTree, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨⟨⟨ht_lo, ht_hi⟩, hlt⟩, hall⟩, hch⟩ := hchk
    have hno37 : ∀ p ∈ P \ C, ¬ 3 ∣ p + 1 ∧ ¬ 7 ∣ p + 1 := fun p hp =>
      hno37_all p (Finset.mem_sdiff.mp hp).1 (fun h => (Finset.mem_sdiff.mp hp).2 (hC0 h))
    have hD_prime : ∀ d ∈ D.toFinset, d.Prime ∧ d ≠ 2 ∧ d ≠ 17 := fun d hd =>
      ⟨(hP d (hCP (hDC hd))).1, (hP d (hCP (hDC hd))).2, fun h => h17 (h ▸ hCP (hDC hd))⟩
    have hD_sqfree : ∀ p ∈ P \ C, ∀ d ∈ D.toFinset, ¬ d ^ 2 ∣ p + 1 := fun p hp d hd =>
      hsqfree_all d (hCP (hDC hd)) (hD_ok d hd).1 (hD_ok d hd).2
        p (Finset.mem_sdiff.mp hp).1 (fun h => (Finset.mem_sdiff.mp hp).2 (hC0 h))
    obtain ⟨q, hqPC, hq_mem, hq_least⟩ := step_candidates hP hno37 E hR hden hlo hDC hav
      hD_prime hD_sqfree ha he ht_lo ht_hi hlt hall
    obtain ⟨⟨q', sub⟩, hpair_mem, hq_eq⟩ := List.mem_map.mp hq_mem
    dsimp only at hq_eq
    subst q
    have hsub_chk := checkChildren_mem hch hpair_mem
    dsimp only at hsub_chk
    have hqP : q' ∈ P := (Finset.mem_sdiff.mp hqPC).1
    have hq_notC : q' ∉ C := (Finset.mem_sdiff.mp hqPC).2
    have hq_notC0 : q' ∉ ({3, 5, 7, 13, 67} : Finset ℕ) := fun h => hq_notC (hC0 h)
    have hq_prime : q'.Prime := (hP q' hqP).1
    let C' := insert q' C
    let D' := q' :: D.filter (fun d => decide ((q' + 1) % d ≠ 0))
    let n' := num * q'
    let d' := den * (q' + 1)
    let g := Nat.gcd n' d'
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right n' (Nat.mul_pos hden (Nat.succ_pos q'))
    have hden'_pos : 0 < d' / g := Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos hden (Nat.succ_pos q')) (Nat.gcd_dvd_right n' d')) hg_pos
    have hC0' : ({3, 5, 7, 13, 67} : Finset ℕ) ⊆ C' := hC0.trans (Finset.subset_insert q' C)
    have hCP' : C' ⊆ P := Finset.insert_subset_iff.mpr ⟨hqP, hCP⟩
    have hDC' : D'.toFinset ⊆ C' := by
      intro x hx
      simp only [D', List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, List.mem_filter] at hx
      rcases hx with rfl | ⟨hxD, _⟩
      · exact Finset.mem_insert_self _ C
      · exact Finset.mem_insert_of_mem (hDC (List.mem_toFinset.mpr hxD))
    have hD_ok' : ∀ d ∈ D'.toFinset, d ≠ 3 ∧ d ≠ 7 := by
      intro d hd
      simp only [D', List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, List.mem_filter] at hd
      rcases hd with rfl | ⟨hdD, _⟩
      · exact ⟨fun h => hq_notC0 (by simp [h]), fun h => hq_notC0 (by simp [h])⟩
      · exact hD_ok d (List.mem_toFinset.mpr hdD)
    have hPC' : P \ C' = (P \ C).erase q' := by
      ext x
      simp only [C', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]
      tauto
    have hR' : (1 + 1 / (2 : ℚ) ^ a) * (1 + 1 / (17 : ℚ) ^ e) *
        ∏ p ∈ P \ C', (1 + 1 / (p : ℚ)) = ((n' / g : ℕ) : ℚ) / ((d' / g : ℕ) : ℚ) := by
      rw [hPC']
      have hmul := Finset.mul_prod_erase (P \ C) (fun p : ℕ => 1 + 1 / (p : ℚ)) hqPC
      have hq_posQ : (0 : ℚ) < (q' : ℚ) := by exact_mod_cast hq_prime.pos
      have h1q_ne : (1 + 1 / (q' : ℚ)) ≠ 0 := by positivity
      have h1q_eq : 1 + 1 / (q' : ℚ) = ((q' : ℚ) + 1) / (q' : ℚ) := by field_simp
      have hprod_eq : (1 + 1 / (2 : ℚ) ^ a) * (1 + 1 / (17 : ℚ) ^ e) *
          ∏ p ∈ (P \ C).erase q', (1 + 1 / (p : ℚ)) =
          ((num : ℚ) * (q' : ℚ)) / ((den : ℚ) * ((q' : ℚ) + 1)) := by
        have hstep : (1 + 1 / (2 : ℚ) ^ a) * (1 + 1 / (17 : ℚ) ^ e) *
            ((1 + 1 / (q' : ℚ)) * ∏ p ∈ (P \ C).erase q', (1 + 1 / (p : ℚ))) =
            (num : ℚ) / (den : ℚ) := by rwa [hmul]
        have hstep2 : (1 + 1 / (q' : ℚ)) *
            ((1 + 1 / (2 : ℚ) ^ a) * (1 + 1 / (17 : ℚ) ^ e) *
              ∏ p ∈ (P \ C).erase q', (1 + 1 / (p : ℚ))) = (num : ℚ) / (den : ℚ) := by
          linarith
        rw [h1q_eq] at hstep2
        have hden_ne : (den : ℚ) ≠ 0 := by exact_mod_cast hden.ne'
        have hq1_ne : (q' : ℚ) + 1 ≠ 0 := by positivity
        field_simp at hstep2 ⊢
        linarith
      rw [hprod_eq]
      have hn_eq : (n' / g) * g = n' := Nat.div_mul_cancel (Nat.gcd_dvd_left n' d')
      have hd_eq : (d' / g) * g = d' := Nat.div_mul_cancel (Nat.gcd_dvd_right n' d')
      have hg_ne : (g : ℚ) ≠ 0 := by exact_mod_cast hg_pos.ne'
      have hd'_ne : ((d' / g : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hden'_pos.ne'
      have hden_ne : (den : ℚ) ≠ 0 := by exact_mod_cast hden.ne'
      have hq1_ne : (q' : ℚ) + 1 ≠ 0 := by positivity
      have hnQ : ((n' / g : ℕ) : ℚ) * (g : ℚ) = (num : ℚ) * (q' : ℚ) := by
        exact_mod_cast hn_eq
      have hdQ : ((d' / g : ℕ) : ℚ) * (g : ℚ) = (den : ℚ) * ((q' : ℚ) + 1) := by
        exact_mod_cast hd_eq
      rw [div_eq_div_iff (by positivity) hd'_ne]
      apply mul_right_cancel₀ hg_ne
      calc (num : ℚ) * (q' : ℚ) * ((d' / g : ℕ) : ℚ) * (g : ℚ)
          = (num : ℚ) * (q' : ℚ) * (((d' / g : ℕ) : ℚ) * (g : ℚ)) := by ring
        _ = (num : ℚ) * (q' : ℚ) * ((den : ℚ) * ((q' : ℚ) + 1)) := by rw [hdQ]
        _ = ((n' / g : ℕ) : ℚ) * (g : ℚ) * ((den : ℚ) * ((q' : ℚ) + 1)) := by rw [← hnQ]
        _ = ((n' / g : ℕ) : ℚ) * ((den : ℚ) * ((q' : ℚ) + 1)) * (g : ℚ) := by ring
    have hlo' : ∀ p ∈ P \ C', q' < p := by
      intro p hp
      rw [hPC'] at hp
      obtain ⟨hp_ne, hpPC⟩ := Finset.mem_erase.mp hp
      exact lt_of_le_of_ne (hq_least p hpPC) hp_ne.symm
    have hav' : ∀ p ∈ P \ C', ∀ c ∈ C', c ∣ p + 1 → c ∈ D'.toFinset := by
      intro p hp c hc hcp
      rw [hPC'] at hp
      obtain ⟨hp_ne, hpPC⟩ := Finset.mem_erase.mp hp
      simp only [D', List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, List.mem_filter,
        decide_eq_true_eq]
      rcases Finset.mem_insert.mp hc with rfl | hcC
      · left; rfl
      · right
        have hcD : c ∈ D := List.mem_toFinset.mp (hav p hpPC c hcC hcp)
        refine ⟨hcD, fun hmod => ?_⟩
        have hcq : c ∣ q' + 1 := Nat.dvd_of_mod_eq_zero hmod
        have hc_ok := hD_ok c (List.mem_toFinset.mpr hcD)
        have hp_notC0 : p ∉ ({3, 5, 7, 13, 67} : Finset ℕ) :=
          fun h => (Finset.mem_sdiff.mp hpPC).2 (hC0 h)
        have heq := huniq_all c (hCP hcC) hc_ok.1 hc_ok.2 p (Finset.mem_sdiff.mp hpPC).1 q' hqP
          hp_notC0 hq_notC0 hcp hcq
        exact hp_ne heq
    exact sound_checkTree hP h17 E ha he hno37_all huniq_all hsqfree_all sub
      C' D' q' (n' / g) (d' / g) hC0' hCP' hDC' hD_ok' hden'_pos
      hR' hlo' hav' hsub_chk
termination_by sizeOf tr
decreasing_by
  have hlt := List.sizeOf_lt_of_mem hpair_mem
  simp only [Prod.mk.sizeOf_spec, RefuteTree.node.sizeOf_spec] at hlt ⊢
  omega

private def tree_6967 : RefuteTree :=
  .node 20000 [
    (13933, .node 25000 [(16381, .node 35000 [(20479, .node 40000 [])]), (20479, .node 30000 [])]),
    (16381, .node 25000 [(20479, .node 30000 [])])]

private def tree_1741 : RefuteTree :=
  .node 79000 [
    (20479, .node 132000 [
      (55711, .node 150000 [
        (78607, .node 400000 [(131071, .node 600000 [(524287, .node 800000 [])])]),
        (131071, .node 300000 [])]),
      (78607, .node 180000 [
        (118387, .node 250000 [
          (131071, .node 500000 [(236773, .node 525000 [(524287, .node 600000 [])])]),
          (236773, .node 300000 [])]),
        (131071, .node 300000 [])]),
      (118387, .node 132000 [(131071, .node 200000 [])]),
      (131071, .node 180000 [])]),
    (34819, .node 79000 [(78607, .node 132000 [(131071, .node 132000 [])])]),
    (55711, .node 79000 [
      (78607, .node 132000 [
        (81919, .node 132000 [(131071, .node 180000 [])]),
        (92479, .node 132000 [(131071, .node 180000 [])]),
        (131071, .node 150000 [])])]),
    (78607, .node 100000 [
      (81919, .node 132000 [
        (118387, .node 132000 [(131071, .node 150000 [])]),
        (131071, .node 132000 [])]),
      (92479, .node 132000 [
        (118387, .node 132000 [(131071, .node 150000 [])]),
        (131071, .node 132000 [])])])]

private def tree_1663_78607 : RefuteTree :=
  .node 150000 [
    (81919, .node 200000 [
      (113083, .node 250000 [(131071, .node 400000 [])]),
      (131071, .node 300000 [(222841, .node 250000 [])])]),
    (92479, .node 180000 [
      (113083, .node 250000 [
        (131071, .node 400000 [(184957, .node 500000 [(369913, .node 500000 [])])]),
        (184957, .node 300000 [])]),
      (131071, .node 300000 [
        (184957, .node 400000 [(222841, .node 300000 []), (369913, .node 400000 [])]),
        (222841, .node 250000 [])])]),
    (113083, .node 180000 [
      (131071, .node 300000 [
        (174079, .node 300000 []),
        (182239, .node 250000 []),
        (196519, .node 300000 [])]),
      (174079, .node 200000 [])]),
    (131071, .node 250000 [
      (133039, .node 200000 []),
      (174079, .node 250000 [(222841, .node 250000 [])]),
      (182239, .node 200000 []),
      (196519, .node 250000 [(222841, .node 250000 [])]),
      (222841, .node 250000 [])]),
    (133039, .node 150000 [])]

private def tree_1663_81919 : RefuteTree :=
  .node 132000 [
    (113083, .node 132000 [(131071, .node 200000 [])]),
    (131071, .node 180000 [])]

private def tree_1663_92479 : RefuteTree :=
  .node 132000 [
    (113083, .node 132000 [(131071, .node 200000 [(184957, .node 250000 [])])]),
    (131071, .node 180000 [])]

private def tree_1663_113083 : RefuteTree :=
  .node 132000 [(131071, .node 180000 [(174079, .node 180000 [])])]

private def tree_1663_131071 : RefuteTree :=
  .node 132000 []

private def tree_1663_133039 : RefuteTree :=
  .node 150000 []

private theorem chk_6967 :
    checkTree 6967 [5, 6967, 8191] 285333485 285212672 tree_6967 = true := by
  decide +kernel

private theorem chk_1741 :
    checkTree 1741 [5, 1741] 8705 8704 tree_1741 = true := by
  decide +kernel

private theorem chk_1663_step :
    (lhsNum 150000 3 * 557056 < 557105 * lhsDen 150000 3) ∧
    checkAllVals 1663 150000 557105 557056 [5, 67, 1663]
      [18223, 20479, 34303, 78607, 81919, 92479, 113083, 131071, 133039] = true := by
  decide +kernel

private theorem chk_1663_78607 :
    checkTree 78607 [78607, 5, 67, 1663] 43792352735 43789058048 tree_1663_78607 = true := by
  decide +kernel

private theorem chk_1663_81919 :
    checkTree 81919 [81919, 67, 1663] 9127496899 9126805504 tree_1663_81919 = true := by
  decide +kernel

private theorem chk_1663_92479 :
    checkTree 92479 [92479, 67, 1663] 10304102659 10303307776 tree_1663_92479 = true := by
  decide +kernel

private theorem chk_1663_113083 :
    checkTree 113083 [113083, 5, 67] 37882805 37879808 tree_1663_113083 = true := by
  decide +kernel

private theorem chk_1663_131071 :
    checkTree 131071 [131071, 5, 67, 1663] 73020309455 73014444032 tree_1663_131071 = true := by
  decide +kernel

private theorem chk_1663_133039 :
    checkTree 133039 [133039, 67] 8913613 8912896 tree_1663_133039 = true := by
  decide +kernel

end

set_option maxHeartbeats 1600000 in
theorem main :
    H1 → H2 → H3 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3_H1_R1_H2_R1.H1 := by
  classical
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩
  refine ⟨max A1 (max A2 A3), fun a e ha ha8 cop he he256 S hS hsupp E_S hforest hmin eqQ => ?_⟩
  let C0 : Finset ℕ := {3, 5, 7, 13, 67}
  let P := C0 ∪ S
  have hdisj : Disjoint C0 S := by
    rw [Finset.disjoint_left]
    intro x hx hxS
    have hgt := (hS x hxS).2.1
    simp only [C0, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> omega
  have hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := by
    intro p hp
    rcases Finset.mem_union.mp hp with hpC | hpS
    · simp only [C0, Finset.mem_insert, Finset.mem_singleton] at hpC
      rcases hpC with rfl | rfl | rfl | rfl | rfl <;> decide
    · have hp1 := (hS p hpS).1
      have hpgt := (hS p hpS).2.1
      exact ⟨hp1, by omega⟩
  have h17P : 17 ∉ P := by
    intro h
    rcases Finset.mem_union.mp h with hC | hS'
    · simp only [C0, Finset.mem_insert, Finset.mem_singleton] at hC
      omega
    · have := (hS 17 hS').2.1
      omega
  have E_P : (2 ^ a + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 17 ^ e * ∏ p ∈ P, p := by
    rw [Finset.prod_union hdisj, Finset.prod_union hdisj,
        show (∏ p ∈ C0, (p + 1)) = 182784 by decide,
        show (∏ p ∈ C0, p) = 91455 by decide,
        Nat.add_comm 1 (17 ^ e)]
    have hpow2 : 2 ^ (a + 1) = 512 * 2 ^ (a - 8) := by
      rw [show (512 : ℕ) = 2 ^ 9 by norm_num, ← pow_add]
      congr 1; omega
    have hpow17 : 17 ^ e = 17 * 17 ^ (e - 1) := by
      conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ, mul_comm]
    calc (2 ^ a + 1) * (17 ^ e + 1) * (182784 * ∏ x ∈ S, (x + 1))
        = 182784 * ((2 ^ a + 1) * (17 ^ e + 1) * ∏ x ∈ S, (x + 1)) := by ring
      _ = 182784 * (2 ^ (a - 8) * 17 ^ (e - 1) * 4355 * ∏ x ∈ S, x) := by rw [E_S]
      _ = (512 * 2 ^ (a - 8)) * (17 * 17 ^ (e - 1)) * (91455 * ∏ x ∈ S, x) := by ring
      _ = 2 ^ (a + 1) * 17 ^ e * (91455 * ∏ x ∈ S, x) := by rw [← hpow2, ← hpow17]
  obtain ⟨_, _, _, _, _, S6, _, _⟩ :=
    facts hP (prime_dvd_prime_pow (by decide : Nat.Prime 17)) E_P
  have hno37_all : ∀ p ∈ P, p ∉ C0 → ¬ 3 ∣ p + 1 ∧ ¬ 7 ∣ p + 1 := by
    intro p hp hpC0
    have hpS : p ∈ S := (Finset.mem_union.mp hp).resolve_left hpC0
    exact ⟨(hS p hpS).2.2.1, (hS p hpS).2.2.2⟩
  have huniq_all : ∀ d ∈ P, d ≠ 3 → d ≠ 7 → ∀ p1 ∈ P, ∀ p2 ∈ P,
      p1 ∉ C0 → p2 ∉ C0 → d ∣ p1 + 1 → d ∣ p2 + 1 → p1 = p2 := by
    intro d hd hd3 hd7 p1 hp1 p2 hp2 hp1C0 hp2C0 hd1 hd2
    have hp1S : p1 ∈ S := (Finset.mem_union.mp hp1).resolve_left hp1C0
    have hp2S : p2 ∈ S := (Finset.mem_union.mp hp2).resolve_left hp2C0
    by_cases hd51367 : d ∈ ({5, 13, 67} : Finset ℕ)
    · obtain ⟨_, _, huniq⟩ := hsupp d hd51367
      exact (huniq p1 ⟨hp1S, hd1⟩).trans (huniq p2 ⟨hp2S, hd2⟩).symm
    · have hdN : d ∉ ({2, 5, 13, 17, 67} : Finset ℕ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hd51367 ⊢
        have hd2 := (hP d hd).2
        have hd17 : d ≠ 17 := fun h => h17P (h ▸ hd)
        tauto
      exact (hforest d (hP d hd).1 hdN).2.2.2 p1 hp1S p2 hp2S hd1 hd2
  have hsqfree_all : ∀ d ∈ P, d ≠ 3 → d ≠ 7 → ∀ p ∈ P, p ∉ C0 → ¬ d ^ 2 ∣ p + 1 := by
    intro d hd hd3 hd7 p hp hpC0
    rw [sq]
    have hd2 := (hP d hd).2
    have hd17 : d ∉ ({17} : Finset ℕ) := by
      simp only [Finset.mem_singleton]
      exact fun h => h17P (h ▸ hd)
    exact S6 d (hP d hd).1 hd2 hd17 p hp
  have hrefute := sound_checkTree hP h17P E_P ha (by omega : 6 ≤ e) hno37_all huniq_all hsqfree_all
  obtain ⟨r, hr_list, hrS, hr_least, hr6967, hr_parent, hmax_witness⟩ := hmin
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr_list
  rcases hr_list with rfl | rfl | rfl
  · -- Case r = 1663
    let C : Finset ℕ := insert 1663 C0
    have hPC : P \ C = S.erase 1663 := by
      ext x
      simp only [P, C, Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨hC0S, hnot⟩
        push_neg at hnot
        exact ⟨hnot.1, hC0S.resolve_left hnot.2⟩
      · rintro ⟨hne, hxS⟩
        exact ⟨Or.inr hxS, fun h => h.elim hne (fun hC => Finset.disjoint_left.mp hdisj hC hxS)⟩
    have hC0C : C0 ⊆ C := Finset.subset_insert 1663 C0
    have hCP : C ⊆ P := Finset.insert_subset_iff.mpr ⟨Finset.mem_union_right C0 hrS, Finset.subset_union_left⟩
    have hR : (1 + 1 / (2 : ℚ) ^ a) * (1 + 1 / (17 : ℚ) ^ e) *
        ∏ p ∈ P \ C, (1 + 1 / (p : ℚ)) = ((557105 : ℕ) : ℚ) / ((557056 : ℕ) : ℚ) := by
      rw [hPC]
      have hmul := Finset.mul_prod_erase S (fun p : ℕ => 1 + 1 / (p : ℚ)) hrS
      have hval : (1 + 1 / ((1663 : ℕ) : ℚ)) = 1664 / 1663 := by push_cast; norm_num
      rw [← hmul, hval] at eqQ
      push_cast
      linarith
    have hlo : ∀ p ∈ P \ C, 1663 < p := by
      intro p hp
      rw [hPC] at hp
      obtain ⟨hne, hpS⟩ := Finset.mem_erase.mp hp
      exact lt_of_le_of_ne (hr_least p hpS) hne.symm
    have hav : ∀ p ∈ P \ C, ∀ c ∈ C, c ∣ p + 1 → c ∈ ([5, 67, 1663] : List ℕ).toFinset := by
      intro p hp c hc hcp
      rw [hPC] at hp
      obtain ⟨hp_ne, hpS⟩ := Finset.mem_erase.mp hp
      simp only [C, C0, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
      · simp
      · exact False.elim ((hS p hpS).2.2.1 hcp)
      · simp
      · exact False.elim ((hS p hpS).2.2.2 hcp)
      · exfalso
        obtain ⟨_, _, huniq13⟩ := hsupp 13 (by simp)
        exact hp_ne (huniq13 p ⟨hpS, hcp⟩ ▸ (huniq13 1663 ⟨hrS, by norm_num⟩).symm)
      · simp
    have hD_prime : ∀ d ∈ ([5, 67, 1663] : List ℕ).toFinset, d.Prime ∧ d ≠ 2 ∧ d ≠ 17 := by
      intro d hd
      simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl <;> norm_num
    have hD_sqfree : ∀ p ∈ P \ C, ∀ d ∈ ([5, 67, 1663] : List ℕ).toFinset, ¬ d ^ 2 ∣ p + 1 := by
      intro p hp d hd
      have hdC : d ∈ C := by
        simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl <;> simp [C, C0]
      have hd_ok : d ≠ 3 ∧ d ≠ 7 := by
        simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl <;> decide
      exact hsqfree_all d (hCP hdC) hd_ok.1 hd_ok.2 p (Finset.mem_sdiff.mp hp).1
        (fun h => (Finset.mem_sdiff.mp hp).2 (hC0C h))
    have hno37 : ∀ p ∈ P \ C, ¬ 3 ∣ p + 1 ∧ ¬ 7 ∣ p + 1 := fun p hp =>
      hno37_all p (Finset.mem_sdiff.mp hp).1 (fun h => (Finset.mem_sdiff.mp hp).2 (hC0C h))
    have hDC : ([5, 67, 1663] : List ℕ).toFinset ⊆ C := by
      intro d hd
      simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl <;> simp [C, C0]
    obtain ⟨q, hqPC, hq_mem, hq_least⟩ := step_candidates hP hno37 E_P hR (by decide) hlo hDC hav
      hD_prime hD_sqfree ha (by omega : 6 ≤ e) (by decide) (by decide)
      chk_1663_step.1 chk_1663_step.2
    have hq_erase : q ∈ S.erase 1663 := hPC ▸ hqPC
    obtain ⟨hq_ne, hqS⟩ := Finset.mem_erase.mp hq_erase
    have hq_leastS : ∀ p ∈ S.erase 1663, q ≤ p := fun p hp => hq_least p (hPC.symm ▸ hp)
    have push_refute : ∀ (D' : List ℕ) (num' den' : ℕ) (tr : RefuteTree),
        D'.toFinset ⊆ insert q C →
        (∀ d ∈ D'.toFinset, d ≠ 3 ∧ d ≠ 7) →
        0 < den' →
        ((557105 : ℚ) / 557056) = (1 + 1 / (q : ℚ)) * ((num' : ℚ) / (den' : ℚ)) →
        (∀ d ∈ ([5, 67, 1663] : List ℕ).toFinset, ¬ d ∣ q + 1 → d ∈ D'.toFinset) →
        q ∈ D'.toFinset →
        checkTree q D' num' den' tr = true →
        False := by
      intro D' num' den' tr hDC' hD_ok' hden' hR_eq hD_keep hqD' hchk
      let C' := insert q C
      have hPC' : P \ C' = (P \ C).erase q := by
        ext x
        simp only [C', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]
        exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3⟩, fun ⟨h2, h1, h3⟩ => ⟨h1, h2, h3⟩⟩
      have hR' : (1 + 1 / (2 : ℚ) ^ a) * (1 + 1 / (17 : ℚ) ^ e) *
          ∏ p ∈ P \ C', (1 + 1 / (p : ℚ)) = (num' : ℚ) / (den' : ℚ) := by
        rw [hPC']
        have hmul := Finset.mul_prod_erase (P \ C) (fun p : ℕ => 1 + 1 / (p : ℚ)) hqPC
        have h1q_pos : (0 : ℚ) < 1 + 1 / (q : ℚ) := by positivity
        have hstep : (1 + 1 / (q : ℚ)) *
            ((1 + 1 / (2 : ℚ) ^ a) * (1 + 1 / (17 : ℚ) ^ e) *
              ∏ p ∈ (P \ C).erase q, (1 + 1 / (p : ℚ))) =
            (1 + 1 / (q : ℚ)) * ((num' : ℚ) / (den' : ℚ)) := by
          rw [← hR_eq]
          have : (1 + 1 / (2 : ℚ) ^ a) * (1 + 1 / (17 : ℚ) ^ e) *
              ((1 + 1 / (q : ℚ)) * ∏ p ∈ (P \ C).erase q, (1 + 1 / (p : ℚ))) =
              557105 / 557056 := by
            rw [hmul]; simpa using hR
          linarith
        exact mul_left_cancel₀ h1q_pos.ne' hstep
      have hlo' : ∀ p ∈ P \ C', q < p := by
        intro p hp
        rw [hPC'] at hp
        obtain ⟨hne, hpPC⟩ := Finset.mem_erase.mp hp
        exact lt_of_le_of_ne (hq_least p hpPC) hne.symm
      have hav' : ∀ p ∈ P \ C', ∀ c ∈ C', c ∣ p + 1 → c ∈ D'.toFinset := by
        intro p hp c hc hcp
        rw [hPC'] at hp
        obtain ⟨hp_ne, hpPC⟩ := Finset.mem_erase.mp hp
        rcases Finset.mem_insert.mp hc with rfl | hcC
        · exact hqD'
        · have hcD := hav p hpPC c hcC hcp
          apply hD_keep c hcD
          intro hcq
          have hc_ok : c ≠ 3 ∧ c ≠ 7 := by
            simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hcD
            rcases hcD with rfl | rfl | rfl <;> decide
          have hp_notC0 : p ∉ C0 := fun h => (Finset.mem_sdiff.mp hpPC).2 (hC0C h)
          have hq_notC0 : q ∉ C0 := fun h => (Finset.mem_sdiff.mp hqPC).2 (hC0C h)
          exact hp_ne (huniq_all c (hCP hcC) hc_ok.1 hc_ok.2 p (Finset.mem_sdiff.mp hpPC).1
            q (Finset.mem_sdiff.mp hqPC).1 hp_notC0 hq_notC0 hcp hcq)
      exact hrefute tr C' D' q num' den' (hC0C.trans (Finset.subset_insert q C))
        (Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hqPC).1, hCP⟩)
        hDC' hD_ok' hden' hR' hlo' hav' hchk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq_mem
    rcases hq_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (h1 a e ha ha8 cop he he256 S hS hsupp E_S hforest
        ⟨hrS, hr_least, hqS, hq_leastS, hr_parent, hmax_witness⟩ eqQ).trans (le_max_left _ _)
    · exact (h2 a e ha ha8 cop he he256 S hS hsupp E_S hforest
        ⟨hrS, hr_least, hqS, hq_leastS, hr_parent, hmax_witness⟩ eqQ).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    · exact (h3 a e ha ha8 cop he he256 S hS hsupp E_S hforest
        ⟨hrS, hr_least, hqS, hq_leastS, hr_parent, hmax_witness⟩ eqQ).trans
        ((le_max_right _ _).trans (le_max_right _ _))
    · exact False.elim (push_refute [78607, 5, 67, 1663] 43792352735 43789058048 tree_1663_78607
        (by intro d hd; simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl | rfl | rfl <;> simp [C, C0])
        (by intro d hd; simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl | rfl | rfl <;> decide)
        (by decide) (by norm_num)
        (by intro d hd _; simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hd ⊢; rcases hd with rfl | rfl | rfl <;> simp)
        (by simp) chk_1663_78607)
    · exact False.elim (push_refute [81919, 67, 1663] 9127496899 9126805504 tree_1663_81919
        (by intro d hd; simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl | rfl <;> simp [C, C0])
        (by intro d hd; simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl | rfl <;> decide)
        (by decide) (by norm_num)
        (by intro d hd hnd; simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hd ⊢; rcases hd with rfl | rfl | rfl; { exact False.elim (hnd (by norm_num)) }; { simp }; { simp })
        (by simp) chk_1663_81919)
    · exact False.elim (push_refute [92479, 67, 1663] 10304102659 10303307776 tree_1663_92479
        (by intro d hd; simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl | rfl <;> simp [C, C0])
        (by intro d hd; simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl | rfl <;> decide)
        (by decide) (by norm_num)
        (by intro d hd hnd; simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hd ⊢; rcases hd with rfl | rfl | rfl; { exact False.elim (hnd (by norm_num)) }; { simp }; { simp })
        (by simp) chk_1663_92479)
    · exact False.elim (push_refute [113083, 5, 67] 37882805 37879808 tree_1663_113083
        (by intro d hd; simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl | rfl <;> simp [C, C0])
        (by intro d hd; simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl | rfl <;> decide)
        (by decide) (by norm_num)
        (by intro d hd hnd; simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hd ⊢; rcases hd with rfl | rfl | rfl; { simp }; { simp }; { exact False.elim (hnd (by norm_num)) })
        (by simp) chk_1663_113083)
    · exact False.elim (push_refute [131071, 5, 67, 1663] 73020309455 73014444032 tree_1663_131071
        (by intro d hd; simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl | rfl | rfl <;> simp [C, C0])
        (by intro d hd; simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl | rfl | rfl <;> decide)
        (by decide) (by norm_num)
        (by intro d hd _; simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hd ⊢; rcases hd with rfl | rfl | rfl <;> simp)
        (by simp) chk_1663_131071)
    · exact False.elim (push_refute [133039, 67] 8913613 8912896 tree_1663_133039
        (by intro d hd; simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl <;> simp [C, C0])
        (by intro d hd; simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl <;> decide)
        (by decide) (by norm_num)
        (by intro d hd hnd; simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hd ⊢; rcases hd with rfl | rfl | rfl; { exact False.elim (hnd (by norm_num)) }; { simp }; { exact False.elim (hnd (by norm_num)) })
        (by simp) chk_1663_133039)
  · -- Case r = 1741
    exfalso
    let C : Finset ℕ := insert 1741 C0
    have hPC : P \ C = S.erase 1741 := by
      ext x
      simp only [P, C, Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨hC0S, hnot⟩
        push_neg at hnot
        exact ⟨hnot.1, hC0S.resolve_left hnot.2⟩
      · rintro ⟨hne, hxS⟩
        exact ⟨Or.inr hxS, fun h => h.elim hne (fun hC => Finset.disjoint_left.mp hdisj hC hxS)⟩
    have hR : (1 + 1 / (2 : ℚ) ^ a) * (1 + 1 / (17 : ℚ) ^ e) *
        ∏ p ∈ P \ C, (1 + 1 / (p : ℚ)) = ((8705 : ℕ) : ℚ) / ((8704 : ℕ) : ℚ) := by
      rw [hPC]
      have hmul := Finset.mul_prod_erase S (fun p : ℕ => 1 + 1 / (p : ℚ)) hrS
      have hval : (1 + 1 / ((1741 : ℕ) : ℚ)) = 1742 / 1741 := by push_cast; norm_num
      rw [← hmul, hval] at eqQ
      push_cast
      linarith
    have hlo : ∀ p ∈ P \ C, 1741 < p := by
      intro p hp
      rw [hPC] at hp
      obtain ⟨hne, hpS⟩ := Finset.mem_erase.mp hp
      exact lt_of_le_of_ne (hr_least p hpS) hne.symm
    have hav : ∀ p ∈ P \ C, ∀ c ∈ C, c ∣ p + 1 → c ∈ ([5, 1741] : List ℕ).toFinset := by
      intro p hp c hc hcp
      rw [hPC] at hp
      obtain ⟨hp_ne, hpS⟩ := Finset.mem_erase.mp hp
      simp only [C, C0, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
      · simp
      · exact False.elim ((hS p hpS).2.2.1 hcp)
      · simp
      · exact False.elim ((hS p hpS).2.2.2 hcp)
      · exfalso
        obtain ⟨_, _, huniq13⟩ := hsupp 13 (by simp)
        exact hp_ne (huniq13 p ⟨hpS, hcp⟩ ▸ (huniq13 1741 ⟨hrS, by norm_num⟩).symm)
      · exfalso
        obtain ⟨_, _, huniq67⟩ := hsupp 67 (by simp)
        exact hp_ne (huniq67 p ⟨hpS, hcp⟩ ▸ (huniq67 1741 ⟨hrS, by norm_num⟩).symm)
    exact hrefute tree_1741 C [5, 1741] 1741 8705 8704
      (Finset.subset_insert 1741 C0)
      (Finset.insert_subset_iff.mpr ⟨Finset.mem_union_right C0 hrS, Finset.subset_union_left⟩)
      (by intro d hd; simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl <;> simp [C, C0])
      (by intro d hd; simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl <;> decide)
      (by decide) hR hlo hav chk_1741
  · -- Case r = 6967 (with 8191 ∈ S)
    exfalso
    have h8191S : 8191 ∈ S := hr6967 rfl
    let C : Finset ℕ := insert 8191 (insert 6967 C0)
    have hPC : P \ C = (S.erase 6967).erase 8191 := by
      ext x
      simp only [P, C, Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨hC0S, hnot⟩
        push_neg at hnot
        exact ⟨hnot.1, hnot.2.1, hC0S.resolve_left hnot.2.2⟩
      · rintro ⟨hne1, hne2, hxS⟩
        exact ⟨Or.inr hxS, fun h => h.elim hne1 (fun h2 => h2.elim hne2 (fun hC => Finset.disjoint_left.mp hdisj hC hxS))⟩
    have hR : (1 + 1 / (2 : ℚ) ^ a) * (1 + 1 / (17 : ℚ) ^ e) *
        ∏ p ∈ P \ C, (1 + 1 / (p : ℚ)) = ((285333485 : ℕ) : ℚ) / ((285212672 : ℕ) : ℚ) := by
      rw [hPC]
      have hmul1 := Finset.mul_prod_erase S (fun p : ℕ => 1 + 1 / (p : ℚ)) hrS
      have h8191_er : 8191 ∈ S.erase 6967 := Finset.mem_erase.mpr ⟨by decide, h8191S⟩
      have hmul2 := Finset.mul_prod_erase (S.erase 6967) (fun p : ℕ => 1 + 1 / (p : ℚ)) h8191_er
      have hval1 : (1 + 1 / ((6967 : ℕ) : ℚ)) = 6968 / 6967 := by push_cast; norm_num
      have hval2 : (1 + 1 / ((8191 : ℕ) : ℚ)) = 8192 / 8191 := by push_cast; norm_num
      rw [← hmul1, ← hmul2, hval1, hval2] at eqQ
      push_cast
      linarith
    have hlo : ∀ p ∈ P \ C, 6967 < p := by
      intro p hp
      rw [hPC] at hp
      obtain ⟨_, h2⟩ := Finset.mem_erase.mp hp
      obtain ⟨hne6, hpS⟩ := Finset.mem_erase.mp h2
      exact lt_of_le_of_ne (hr_least p hpS) hne6.symm
    have hav : ∀ p ∈ P \ C, ∀ c ∈ C, c ∣ p + 1 → c ∈ ([5, 6967, 8191] : List ℕ).toFinset := by
      intro p hp c hc hcp
      rw [hPC] at hp
      obtain ⟨_, h2⟩ := Finset.mem_erase.mp hp
      obtain ⟨hp_ne6, hpS⟩ := Finset.mem_erase.mp h2
      simp only [C, C0, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp
      · simp
      · exact False.elim ((hS p hpS).2.2.1 hcp)
      · simp
      · exact False.elim ((hS p hpS).2.2.2 hcp)
      · exfalso
        obtain ⟨_, _, huniq13⟩ := hsupp 13 (by simp)
        exact hp_ne6 (huniq13 p ⟨hpS, hcp⟩ ▸ (huniq13 6967 ⟨hrS, by norm_num⟩).symm)
      · exfalso
        obtain ⟨_, _, huniq67⟩ := hsupp 67 (by simp)
        exact hp_ne6 (huniq67 p ⟨hpS, hcp⟩ ▸ (huniq67 6967 ⟨hrS, by norm_num⟩).symm)
    exact hrefute tree_6967 C [5, 6967, 8191] 6967 285333485 285212672
      ((Finset.subset_insert 6967 C0).trans (Finset.subset_insert 8191 _))
      (Finset.insert_subset_iff.mpr ⟨Finset.mem_union_right C0 h8191S,
        Finset.insert_subset_iff.mpr ⟨Finset.mem_union_right C0 hrS, Finset.subset_union_left⟩⟩)
      (by intro d hd; simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl | rfl <;> simp [C, C0])
      (by intro d hd; simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl | rfl <;> decide)
      (by decide) hR hlo hav chk_6967

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3_H1_R1_H2_R1_H1_R1
