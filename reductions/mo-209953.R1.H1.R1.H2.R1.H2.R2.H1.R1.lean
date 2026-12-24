import OMAReductions.R_mo_209953_R1_H1_R1_H2_R1_H2_R2
import Mathlib

/-!
# Classification input: odd order, even order, defect zero, order 20160

The claim collects several theorems on finite simple groups. This file separates them.

* `H1` is the odd order theorem for simple groups.
* `H2` is the classification for noncyclic Sylow 2-subgroups, orders only.
* `H3` is the existence of an element whose centralizer has order prime to `p`, only for a prime
  `p` such that the subgroups of order `p` form at least two conjugacy classes.
* `H4` is about simple groups of order 20160 only.

Proved here: the centralizer statement if the subgroups of order `p` are all conjugate, for
example if a Sylow `p`-subgroup is cyclic or generalized quaternion
(`exists_centralizer_not_dvd`), and the fact that a Sylow 2-subgroup of a nonabelian simple group
of even order is not cyclic (`sylow_two_not_cyclic`).

Credit: @bigdegenenergy
-/

open Subgroup Finset

namespace OMA.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1

/-- If all subgroups of prime order `p` of a finite nonabelian simple group are conjugate, some
element has a centralizer of order prime to `p`. Otherwise each element commutes with a conjugate
of a fixed element `z` of order `p`, so the conjugates of the centralizer of `z` cover the group,
and `z` is central. -/
theorem exists_centralizer_not_dvd {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]
    (hnc : ¬ IsMulCommutative G) {p : ℕ} (hp : p.Prime)
    (hconj : ∀ x y : G, orderOf x = p → orderOf y = p → ∃ g : G, g * x * g⁻¹ ∈ zpowers y) :
    ∃ s : G, ¬ p ∣ Nat.card (centralizer {s}) := by
  by_contra! h
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := G) p
    ((h 1).trans (Subgroup.card_subgroup_dvd_card _))
  have hcov : centralizer {z} = ⊤ := by
    apply OMA.R_mo_209953_R1_H1_R1.eq_top_of_conjugates_cover
    intro x
    obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := centralizer {x}) p (h x)
    rw [← Subgroup.orderOf_coe] at hy
    obtain ⟨g, hg⟩ := hconj z y hz hy
    have hyx : zpowers (y : G) ≤ centralizer {x} := by
      rw [Subgroup.zpowers_le]; exact y.property
    have hc := Subgroup.mem_centralizer_singleton_iff.mp (hyx hg)
    refine ⟨g⁻¹, Subgroup.mem_centralizer_singleton_iff.mpr ?_⟩
    calc g⁻¹ * x * g⁻¹⁻¹ * z = g⁻¹ * (x * (g * z * g⁻¹)) * g := by group
      _ = g⁻¹ * ((g * z * g⁻¹) * x) * g := by rw [hc]
      _ = z * (g⁻¹ * x * g⁻¹⁻¹) := by group
  have hzc : z ∈ center G := by
    rw [Subgroup.mem_center_iff]
    intro g
    exact Subgroup.mem_centralizer_singleton_iff.mp (hcov ▸ Subgroup.mem_top g)
  rcases (inferInstance : (center G).Normal).eq_bot_or_eq_top with hb | ht
  · rw [hb, Subgroup.mem_bot] at hzc
    rw [hzc, orderOf_one] at hz
    exact hp.one_lt.ne hz
  · exact hnc ⟨⟨fun a b => (Subgroup.mem_center_iff.mp (ht ▸ Subgroup.mem_top b) a)⟩⟩

/-- Burnside transfer: a Sylow 2-subgroup of a nonabelian simple group of even order is not
cyclic. -/
theorem sylow_two_not_cyclic {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]
    (hnc : ¬ IsMulCommutative G) (h2 : 2 ∣ Nat.card G) (P : Sylow 2 G) : ¬ IsCyclic P := by
  intro hP
  have hmin : (Nat.card G).minFac = 2 := (Nat.minFac_eq_two_iff _).mpr h2
  have hc := IsCyclic.isComplement' hmin hP
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hdP : 2 ∣ Nat.card P := P.dvd_card_of_dvd_card h2
  rcases (inferInstance : (MonoidHom.transferSylow P
      (hP.normalizer_le_centralizer hmin)).ker.Normal).eq_bot_or_eq_top with hb | ht
  · rw [hb, Subgroup.isComplement'_bot_left] at hc
    have hcomm := hP.isMulCommutative
    refine hnc ⟨⟨fun a b => ?_⟩⟩
    have hm : ∀ c : G, c ∈ (P : Subgroup G) := fun c => by rw [hc]; exact Subgroup.mem_top c
    have := hcomm.is_comm.comm (⟨a, hm a⟩ : P) ⟨b, hm b⟩
    exact congrArg Subtype.val this
  · rw [ht, Subgroup.isComplement'_top_left] at hc
    have h1 : Nat.card (P : Subgroup G) = 1 := by rw [hc, Subgroup.card_bot]
    rw [show Nat.card P = 1 from h1] at hdP
    omega

/-- **Odd order.** A finite simple group of odd order is commutative (Feit and Thompson). -/
def H1 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], Odd (Nat.card S) → IsMulCommutative S

/-- **Even order.** A finite nonabelian simple group with noncyclic Sylow 2-subgroups is
alternating, or it has the order of a group of Lie type, or it has the order of a sporadic group
(the Tits group included) and an element whose centralizer has order the largest prime divisor of
the group order. -/
def H2 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], ¬ IsMulCommutative S →
  (∀ P : Sylow 2 S, ¬ IsCyclic P) →
  (∃ m, Nonempty (S ≃* alternatingGroup (Fin m))) ∨
  (let N := Nat.card S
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

/-- **Defect zero.** If a finite nonabelian simple group has two subgroups of prime order `p` that
are not conjugate, it is alternating, or some element has a centralizer of order prime to `p`
(Michler and Willems for the groups of Lie type), or the group is sporadic as in `H2`. -/
def H3 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], ¬ IsMulCommutative S →
  ∀ p, p.Prime → ∀ x y : S, orderOf x = p → orderOf y = p →
  (∀ g : S, g * x * g⁻¹ ∉ zpowers y) →
  (∃ m, Nonempty (S ≃* alternatingGroup (Fin m))) ∨
  (∃ s : S, ¬ p ∣ Nat.card (centralizer {s})) ∨
  ∃ s : S, (Nat.card S, Nat.card (centralizer {s})) ∈
  ([(7920, 11), (95040, 11), (443520, 11), (10200960, 23), (244823040, 23), (175560, 19),
  (604800, 7), (50232960, 19), (86775571046077562880, 43), (44352000, 11),
  (898128000, 11), (448345497600, 13), (495766656000, 23), (42305421312000, 23),
  (4157776806543360000, 23), (64561751654400, 13), (4089470473293004800, 23),
  (1255205709190661721292800, 29), (4030387200, 17), (273030912000000, 19),
  (90745943887872000, 31), (4154781481226426191177580544000000, 47),
  (808017424794512875886459904961710757005754368000000000, 71), (145926144000, 29),
  (460815505920, 31), (51765179004000000, 67), (17971200, 13)] : List (ℕ × ℕ))

/-- **Order 20160.** A simple group of order 20160 without an element whose centralizer has
order 5 is alternating. -/
def H4 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], Nat.card S = 20160 →
    (∀ s : S, Nat.card (centralizer {s}) ≠ 5) → ∃ m : ℕ, Nonempty (S ≃* alternatingGroup (Fin m))

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_209953_R1_H1_R1_H2_R1_H2_R2.H1 := by
  intro h1 h2 h3 h4 S _ _ _ hnc
  by_cases hA : ∃ m, Nonempty (S ≃* alternatingGroup (Fin m))
  · exact Or.inl hA
  have heven : 2 ∣ Nat.card S := by
    by_contra h
    exact hnc (h1 S (Nat.not_even_iff_odd.mp fun he => h he.two_dvd))
  rcases h2 S hnc (sylow_two_not_cyclic hnc heven) with h | hL | hsp
  · exact Or.inl h
  · by_cases hd : ∀ p, p.Prime → ∃ s : S, ¬ p ∣ Nat.card (centralizer {s})
    · refine Or.inr (Or.inl ⟨hd, fun hN => ?_, hL⟩)
      by_contra! h5
      exact hA (h4 S hN h5)
    · push Not at hd
      obtain ⟨p, hp, hpd⟩ := hd
      by_cases hconj : ∀ x y : S, orderOf x = p → orderOf y = p → ∃ g : S, g * x * g⁻¹ ∈ zpowers y
      · obtain ⟨s, hs⟩ := exists_centralizer_not_dvd hnc hp hconj
        exact absurd (hpd s) hs
      · push Not at hconj
        obtain ⟨x, y, hx, hy, hxy⟩ := hconj
        rcases h3 S hnc p hp x y hx hy hxy with h | ⟨s, hs⟩ | hsp
        · exact Or.inl h
        · exact absurd (hpd s) hs
        · exact Or.inr (Or.inr hsp)
  · exact Or.inr (Or.inr hsp)

end OMA.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1
