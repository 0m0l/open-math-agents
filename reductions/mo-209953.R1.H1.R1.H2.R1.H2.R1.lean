import OMAReductions.R_mo_209953_R1_H1_R1_H2_R1
import Mathlib

/-!
# Separation of the classification from the arithmetic

The claim is a recognition statement for alternating groups among finite simple groups. This file
splits it into three inputs of different nature.

* `H1` is the part that needs the classification of finite simple groups. It gives only orders and
  two facts on centralizers. For a group of Lie type and any prime `p` there is an element whose
  centralizer has order prime to `p` (a consequence of the theorem of Michler and Willems on blocks
  of defect zero). For a sporadic group, with `c` the largest prime divisor of the order, there is
  an element whose centralizer has order `c`.
* `H2` is a statement on natural numbers only.
* `H3` concerns simple groups of order 20160. There are two, and only one is alternating.

Proved here: a group in the second family has order dividing the order of the alternating group
of degree `n` (`card_dvd_of_defect`), the 27 sporadic orders are impossible (`sporadic_false`),
and no class size of the alternating group of degree 8 is a multiple of 4032 (`no_4032`).

Credit: @bigdegenenergy
-/

open Subgroup Finset

namespace OMA.R_mo_209953_R1_H1_R1_H2_R1_H2_R1

theorem class_mul_centralizer {G : Type*} [Group G] [Finite G] (x : G) :
    (conjugatesOf x).ncard * Nat.card (Subgroup.centralizer {x}) = Nat.card G := by
  classical
  let _ := Fintype.ofFinite G
  have he : MulAction.orbit (ConjAct G) x = conjugatesOf x :=
    ConjAct.orbit_eq_carrier_conjClasses x
  have h := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (ConjAct G) x
  simp only [← Nat.card_eq_fintype_card] at h
  rw [he] at h
  rw [Subgroup.nat_card_centralizer_nat_card_stabilizer]
  exact h

theorem two_mul_alt {m : ℕ} (hm : 2 ≤ m) :
    2 * Nat.card (alternatingGroup (Fin m)) = m.factorial := by
  let _ : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr hm
  have he := two_mul_nat_card_alternatingGroup (α := Fin m)
  rwa [Nat.card_perm, Nat.card_fin] at he

/-- If for each prime `p` some centralizer in `S` has order prime to `p`, and the class sizes of
`S` divide class sizes of `A`, then the order of `S` divides the order of `A`. -/
theorem card_dvd_of_defect {S A : Type*} [Group S] [Finite S] [Group A] [Finite A]
    (hd : ∀ p : ℕ, p.Prime → ∃ s : S, ¬ p ∣ Nat.card (centralizer {s}))
    (hc : ∀ s : S, ∃ t : A, (conjugatesOf s).ncard ∣ (conjugatesOf t).ncard) :
    Nat.card S ∣ Nat.card A := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hk
  obtain ⟨s, hs⟩ := hd p hp
  obtain ⟨t, ht⟩ := hc s
  rw [← class_mul_centralizer s] at hk
  have h1 : (p ^ k).Coprime (Nat.card (centralizer {s})) :=
    Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hp).mpr hs)
  exact (h1.dvd_of_dvd_mul_right hk).trans (ht.trans (Dvd.intro _ (class_mul_centralizer t)))

/-- The numerical check for the sporadic orders. -/
theorem sporadic_check : ∀ e ∈ ([(7920, 11), (95040, 11), (443520, 11), (10200960, 23), (244823040, 23), (175560, 19),
  (604800, 7), (50232960, 19), (86775571046077562880, 43), (44352000, 11),
  (898128000, 11), (448345497600, 13), (495766656000, 23), (42305421312000, 23),
  (4157776806543360000, 23), (64561751654400, 13), (4089470473293004800, 23),
  (1255205709190661721292800, 29), (4030387200, 17), (273030912000000, 19),
  (90745943887872000, 31), (4154781481226426191177580544000000, 47),
  (808017424794512875886459904961710757005754368000000000, 71), (145926144000, 29),
  (460815505920, 31), (51765179004000000, 67), (17971200, 13)] : List (ℕ × ℕ)),
    e.2 ∈ [7, 11, 13, 17, 19, 23, 29, 31, 43, 47, 67, 71] ∧ e.2 ∣ e.1 ∧
    e.1 ∣ (Nat.factorial 71) ^ 10 ∧
    ∀ n ∈ List.range 144, (n = 8 ∨ 13 ≤ n) → e.2 ≤ n →
      (∃ r ∈ [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
        83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139], r ≤ n ∧ n < 2 * r ∧ ¬ r ∣ e.1) ∨
      ¬ 2 * (e.1 / e.2) ∣ Nat.factorial n := by
  decide +kernel

theorem sporadic_false {n N c m : ℕ} (hn : n = 8 ∨ 13 ≤ n)
    (hs : ∀ r : ℕ, r.Prime → r ∣ N → r ≤ n)
    (hb : ∀ r : ℕ, r.Prime → r ≤ n → n < 2 * r → r ∣ N)
    (hm : m * c = N) (hmn : 2 * m ∣ n.factorial)
    (he : (N, c) ∈ ([(7920, 11), (95040, 11), (443520, 11), (10200960, 23), (244823040, 23), (175560, 19),
  (604800, 7), (50232960, 19), (86775571046077562880, 43), (44352000, 11),
  (898128000, 11), (448345497600, 13), (495766656000, 23), (42305421312000, 23),
  (4157776806543360000, 23), (64561751654400, 13), (4089470473293004800, 23),
  (1255205709190661721292800, 29), (4030387200, 17), (273030912000000, 19),
  (90745943887872000, 31), (4154781481226426191177580544000000, 47),
  (808017424794512875886459904961710757005754368000000000, 71), (145926144000, 29),
  (460815505920, 31), (51765179004000000, 67), (17971200, 13)] : List (ℕ × ℕ))) : False := by
  obtain ⟨h1, h2, h3, h4⟩ := sporadic_check _ he
  dsimp only at h1 h2 h3 h4
  have hc : c.Prime := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
    rcases h1 with h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> norm_num
  have hcn : c ≤ n := hs c hc h2
  have hlt : n < 144 := by
    obtain ⟨r, hr, hlo, hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (n / 2) (by omega)
    have h5 := hb r hr (by omega) (by omega)
    have h6 := hr.dvd_factorial.mp (hr.dvd_of_dvd_pow (h5.trans h3))
    omega
  have hq : N / c = m := by rw [← hm]; exact Nat.mul_div_cancel _ hc.pos
  rcases h4 n (List.mem_range.mpr hlt) hn hcn with ⟨r, hr, hrn, hnr, hrN⟩ | h
  · refine hrN (hb r ?_ hrn hnr)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
      h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> norm_num
  · exact h (hq ▸ hmn)

/-- An element of order 5 of the alternating group of degree 8 commutes with a 3-cycle, so no
class size is a multiple of 4032. -/
theorem no_4032 (t : alternatingGroup (Fin 8)) : ¬ 4032 ∣ (conjugatesOf t).ncard := by
  classical
  rintro ⟨k, hk⟩
  have hA : Nat.card (alternatingGroup (Fin 8)) = 20160 := by
    have := two_mul_alt (m := 8) (by norm_num)
    have h8 : Nat.factorial 8 = 40320 := by decide
    omega
  have h1 := class_mul_centralizer t
  rw [hA, hk] at h1
  have h2 : k * Nat.card (centralizer {t}) = 5 := by
    have : 4032 * (k * Nat.card (centralizer {t})) = 4032 * 5 := by rw [← mul_assoc, h1]
    exact Nat.eq_of_mul_eq_mul_left (by norm_num) this
  have h3 : Nat.card (centralizer {t}) ∣ 5 := Dvd.intro_left _ h2
  have ht : t ∈ centralizer {t} := Subgroup.mem_centralizer_singleton_iff.mpr rfl
  have h4 : orderOf t ∣ 5 := by
    have := orderOf_dvd_natCard (⟨t, ht⟩ : centralizer {t})
    rw [← Subgroup.orderOf_coe] at this
    exact this.trans h3
  have ht1 : t ≠ 1 := by
    rintro rfl
    have htop : centralizer {(1 : alternatingGroup (Fin 8))} = ⊤ := by
      rw [eq_top_iff]
      intro y _
      rw [Subgroup.mem_centralizer_singleton_iff, mul_one, one_mul]
    rw [htop, Subgroup.card_top, hA] at h3
    revert h3; decide
  have h5 : orderOf (t : Equiv.Perm (Fin 8)) = 5 := by
    rw [Subgroup.orderOf_coe]
    exact ((Nat.dvd_prime (by norm_num)).mp h4).resolve_left (fun h => ht1 (orderOf_eq_one_iff.mp h))
  have h6 : (t : Equiv.Perm (Fin 8)).cycleType = {5} := by
    obtain ⟨j, hj⟩ := Equiv.Perm.cycleType_prime_order (σ := (t : Equiv.Perm (Fin 8)))
      (by rw [h5]; norm_num)
    rw [h5] at hj
    have hsum := (t : Equiv.Perm (Fin 8)).sum_cycleType_le
    rw [hj, Multiset.sum_replicate, Fintype.card_fin, smul_eq_mul] at hsum
    have : j = 0 := by omega
    rw [hj, this]
    rfl
  have h7 : Nat.card (centralizer {(t : Equiv.Perm (Fin 8))}) = 30 := by
    rw [Equiv.Perm.nat_card_centralizer, h6]
    simp [Nat.factorial]
  have h8 : 30 ≤ 2 * Nat.card (centralizer {t}) := by
    rw [← h7]
    let C := centralizer {(t : Equiv.Perm (Fin 8))}
    let D := (alternatingGroup (Fin 8)).subgroupOf C
    have h9 : D.index ≤ 2 := by
      have h10 : D.index ∣ (alternatingGroup (Fin 8)).index :=
        Subgroup.relIndex_dvd_index_of_normal _ _
      rw [alternatingGroup.index_eq_two] at h10
      exact Nat.le_of_dvd (by norm_num) h10
    have h11 : Nat.card D ≤ Nat.card (centralizer {t}) := by
      let φ : D → centralizer {t} := fun y =>
        ⟨⟨((y : C) : Equiv.Perm (Fin 8)), Subgroup.mem_subgroupOf.mp y.property⟩,
          Subgroup.mem_centralizer_singleton_iff.mpr (Subtype.ext
            (Subgroup.mem_centralizer_singleton_iff.mp (y : C).property))⟩
      apply Nat.card_le_card_of_injective φ
      intro a b hab
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun z : centralizer {t} =>
        ((z : alternatingGroup (Fin 8)) : Equiv.Perm (Fin 8))) hab
    calc Nat.card C = D.index * Nat.card D := (D.index_mul_card).symm
      _ ≤ 2 * Nat.card (centralizer {t}) := Nat.mul_le_mul h9 h11
  have h12 := Nat.le_of_dvd (by norm_num) h3
  omega

/-- **Classification input.** A finite nonabelian simple group is alternating, or it has the order
of a group of Lie type and for each prime `p` it has an element whose centralizer has order prime
to `p`, or it has the order of a sporadic group (the Tits group included) and an element whose
centralizer has order the largest prime divisor of the group order. -/
def H1 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], ¬ IsMulCommutative S →
    (∃ m, Nonempty (S ≃* alternatingGroup (Fin m))) ∨
    ((∀ p, p.Prime → ∃ s : S, ¬ p ∣ Nat.card (centralizer {s})) ∧
    let N := Nat.card S
    ∃ q, IsPrimePow q ∧
    let f := fun l : List ℕ => (l.map (q ^ · - 1)).prod
    let g := fun k : ℕ => ∏ i ∈ Icc 1 k, (q ^ (2 * i) - 1)
    (∃ k ≥ 1, N * (k + 1).gcd (q - 1) = q ^ (k * (k + 1) / 2) * f (List.range' 2 k)) ∨
    (∃ k ≥ 2, N * (k + 1).gcd (q + 1) = q ^ (k * (k + 1) / 2) *
      ∏ i ∈ Icc 2 (k + 1), (if Even i then q ^ i - 1 else q ^ i + 1)) ∨
    (∃ k ≥ 2, N * (q - 1).gcd 2 = q ^ (k * k) * g k) ∨
    (∃ k ≥ 4, N * (q ^ k - 1).gcd 4 = q ^ (k * (k - 1)) * (q ^ k - 1) * g (k - 1) ∨
      N * (q ^ k + 1).gcd 4 = q ^ (k * (k - 1)) * (q ^ k + 1) * g (k - 1)) ∨
    N = q ^ 6 * f [6, 2] ∨ N * f [4] = q ^ 12 * f [12, 6, 2] ∨
    N = q ^ 24 * f [12, 8, 6, 2] ∨
    N * (q - 1).gcd 3 = q ^ 36 * f [12, 9, 8, 6, 5, 2] ∨
    N * (q + 1).gcd 3 * f [9, 5] = q ^ 36 * f [18, 12, 10, 8, 6, 2] ∨
    N * (q - 1).gcd 2 = q ^ 63 * f [18, 14, 12, 10, 8, 6, 2] ∨
    N = q ^ 120 * f [30, 24, 20, 18, 14, 12, 8, 2] ∨
    ∃ k, Odd k ∧ (q = 3 ^ k ∧ N * f [3] = q ^ 3 * f [6, 1] ∨ q = 2 ^ k ∧
      (N * f [2] = q ^ 2 * f [4, 1] ∨ N * f [6, 3] = q ^ 12 * f [12, 6, 4, 1]))) ∨
    ∃ s : S, (Nat.card S, Nat.card (centralizer {s})) ∈
      ([(7920, 11), (95040, 11), (443520, 11), (10200960, 23), (244823040, 23), (175560, 19),
  (604800, 7), (50232960, 19), (86775571046077562880, 43), (44352000, 11),
  (898128000, 11), (448345497600, 13), (495766656000, 23), (42305421312000, 23),
  (4157776806543360000, 23), (64561751654400, 13), (4089470473293004800, 23),
  (1255205709190661721292800, 29), (4030387200, 17), (273030912000000, 19),
  (90745943887872000, 31), (4154781481226426191177580544000000, 47),
  (808017424794512875886459904961710757005754368000000000, 71), (145926144000, 29),
  (460815505920, 31), (51765179004000000, 67), (17971200, 13)] : List (ℕ × ℕ))

/-- **Arithmetic input.** For `n = 8` and for `n ≥ 13`, if the order `N` of a group of Lie type
divides `n! / 2` and is divisible by all primes in `(n / 2, n]`, then `n = 8` and `N = 20160`. -/
def H2 : Prop :=
  ∀ n N : ℕ, (n = 8 ∨ 13 ≤ n) → 2 * N ∣ n.factorial →
    (∀ r : ℕ, r.Prime → r ≤ n → n < 2 * r → r ∣ N) →
    (∃ q, IsPrimePow q ∧
    let f := fun l : List ℕ => (l.map (q ^ · - 1)).prod
    let g := fun k : ℕ => ∏ i ∈ Icc 1 k, (q ^ (2 * i) - 1)
    (∃ k ≥ 1, N * (k + 1).gcd (q - 1) = q ^ (k * (k + 1) / 2) * f (List.range' 2 k)) ∨
    (∃ k ≥ 2, N * (k + 1).gcd (q + 1) = q ^ (k * (k + 1) / 2) *
      ∏ i ∈ Icc 2 (k + 1), (if Even i then q ^ i - 1 else q ^ i + 1)) ∨
    (∃ k ≥ 2, N * (q - 1).gcd 2 = q ^ (k * k) * g k) ∨
    (∃ k ≥ 4, N * (q ^ k - 1).gcd 4 = q ^ (k * (k - 1)) * (q ^ k - 1) * g (k - 1) ∨
      N * (q ^ k + 1).gcd 4 = q ^ (k * (k - 1)) * (q ^ k + 1) * g (k - 1)) ∨
    N = q ^ 6 * f [6, 2] ∨ N * f [4] = q ^ 12 * f [12, 6, 2] ∨
    N = q ^ 24 * f [12, 8, 6, 2] ∨
    N * (q - 1).gcd 3 = q ^ 36 * f [12, 9, 8, 6, 5, 2] ∨
    N * (q + 1).gcd 3 * f [9, 5] = q ^ 36 * f [18, 12, 10, 8, 6, 2] ∨
    N * (q - 1).gcd 2 = q ^ 63 * f [18, 14, 12, 10, 8, 6, 2] ∨
    N = q ^ 120 * f [30, 24, 20, 18, 14, 12, 8, 2] ∨
    ∃ k, Odd k ∧ (q = 3 ^ k ∧ N * f [3] = q ^ 3 * f [6, 1] ∨ q = 2 ^ k ∧
      (N * f [2] = q ^ 2 * f [4, 1] ∨ N * f [6, 3] = q ^ 12 * f [12, 6, 4, 1]))) →
    n = 8 ∧ N = 20160

/-- **Order 20160.** A simple group of order 20160 without an element whose centralizer has
order 5 is alternating. (The other simple group of this order is `PSL(3, 4)`, where the elements
of order 5 have centralizers of order 5.) -/
def H3 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], Nat.card S = 20160 →
    (∀ s : S, Nat.card (centralizer {s}) ≠ 5) → ∃ m : ℕ, Nonempty (S ≃* alternatingGroup (Fin m))

theorem main : H1 → H2 → H3 → OMA.R_mo_209953_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 h3 n hn S _ _ _ hnc hs hb hc
  rcases h1 S hnc with h | ⟨hd, hL⟩ | ⟨s, hsp⟩
  · exact h
  · have hdvd := card_dvd_of_defect hd hc
    have h2n : 2 * Nat.card S ∣ n.factorial := by
      rw [← two_mul_alt (m := n) (by omega)]
      exact mul_dvd_mul_left 2 hdvd
    obtain ⟨rfl, hN⟩ := h2 n (Nat.card S) hn h2n hb hL
    refine h3 S hN fun s hs5 => ?_
    obtain ⟨t, ht⟩ := hc s
    apply no_4032 t
    have := class_mul_centralizer s
    rw [hN, hs5] at this
    have h4 : (conjugatesOf s).ncard = 4032 := by omega
    rwa [h4] at ht
  · exfalso
    obtain ⟨t, ht⟩ := hc s
    refine sporadic_false hn hs hb (class_mul_centralizer s) ?_ hsp
    rw [← two_mul_alt (m := n) (by omega)]
    exact mul_dvd_mul_left 2 (ht.trans (Dvd.intro _ (class_mul_centralizer t)))

end OMA.R_mo_209953_R1_H1_R1_H2_R1_H2_R1
