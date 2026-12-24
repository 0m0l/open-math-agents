import OMAReductions.R_mo_209953_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-!
# Classification input: minimal odd order, even order, defect zero

The claim collects several theorems on finite simple groups. This file separates them and proves
the elementary part of each one.

* `H1` is the odd order theorem for a minimal simple group: all proper subgroups are solvable.
* `H2` is the classification for even order, orders only. Each nontrivial Sylow subgroup may be
  assumed not to be central in its normalizer.
* `H3` is the existence of an element whose centralizer has order prime to `p`. It is needed only
  if there are commuting elements `x`, `y` of order `p`, with `y` central in a Sylow `p`-subgroup,
  such that no conjugate of `x` is a power of `y`.

Credit: @bigdegenenergy
-/

open Subgroup Finset

namespace OMA.R_mo_209953_R1_H1_R1_H2_R1_H2_R1_H1_R1

/-- If every element of a finite nonabelian simple group commutes with an element of prime order
`p`, there are commuting elements `x`, `y` of order `p` such that `y` is central in a Sylow
`p`-subgroup and no conjugate of `x` is a power of `y`. Otherwise the conjugates of the
centralizer of one element of order `p` cover the group, so this element is central. -/
theorem exists_commuting_pair {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]
    (hnc : ¬ IsMulCommutative G) {p : ℕ} (hp : p.Prime)
    (h : ∀ s : G, p ∣ Nat.card (centralizer {s})) :
    ∃ x y : G, orderOf x = p ∧ orderOf y = p ∧ x * y = y * x ∧
      (∃ P : Sylow p G, y ∈ P ∧ ∀ u ∈ P, u * y = y * u) ∧ ∀ g : G, g * x * g⁻¹ ∉ zpowers y := by
  have : Fact p.Prime := ⟨hp⟩
  have hpG : p ∣ Nat.card G := (h 1).trans (Subgroup.card_subgroup_dvd_card _)
  let P : Sylow p G := default
  have hdP : p ∣ Nat.card P := P.dvd_card_of_dvd_card hpG
  have hnt : Nontrivial P := by
    rw [← Finite.one_lt_card_iff_nontrivial]
    exact lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd Nat.card_pos hdP)
  have hcn : Nontrivial (center P) := P.isPGroup'.center_nontrivial
  have hdc : p ∣ Nat.card (center P) := by
    obtain ⟨k, hk, hc⟩ := (P.isPGroup'.to_subgroup (center P)).nontrivial_iff_card.mp hcn
    rw [hc]
    exact dvd_pow_self p hk.ne'
  obtain ⟨z0, hz0⟩ := exists_prime_orderOf_dvd_card' (G := center P) p hdc
  rw [← Subgroup.orderOf_coe, ← Subgroup.orderOf_coe] at hz0
  set z : G := ((z0 : P) : G) with hzdef
  have hzP : z ∈ P := (z0 : P).property
  have hzc : ∀ u ∈ P, u * z = z * u := fun u hu =>
    congrArg Subtype.val (Subgroup.mem_center_iff.mp z0.property ⟨u, hu⟩)
  by_cases hall : ∀ y : G, orderOf y = p → ∃ g : G, g * y * g⁻¹ ∈ zpowers z
  · exfalso
    have hcov : centralizer {z} = ⊤ := by
      apply OMA.R_mo_209953_R1_H1_R1.eq_top_of_conjugates_cover
      intro s
      obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := centralizer {s}) p (h s)
      rw [← Subgroup.orderOf_coe] at hy
      obtain ⟨g, hg⟩ := hall y hy
      have ho : orderOf (g * (y : G) * g⁻¹) = p := by
        rw [← hy]
        exact orderOf_injective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective (y : G)
      have heq : zpowers (g * (y : G) * g⁻¹) = zpowers z := by
        apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hg)
        rw [Nat.card_zpowers, Nat.card_zpowers, ho, hz0]
      have hzm : z ∈ zpowers (g * (y : G) * g⁻¹) := heq ▸ mem_zpowers z
      have hle : zpowers (g * (y : G) * g⁻¹) ≤ centralizer {g * s * g⁻¹} := by
        rw [Subgroup.zpowers_le, Subgroup.mem_centralizer_singleton_iff]
        have hc := Subgroup.mem_centralizer_singleton_iff.mp y.property
        calc g * (y : G) * g⁻¹ * (g * s * g⁻¹) = g * ((y : G) * s) * g⁻¹ := by group
          _ = g * (s * (y : G)) * g⁻¹ := by rw [hc]
          _ = g * s * g⁻¹ * (g * (y : G) * g⁻¹) := by group
      exact ⟨g, Subgroup.mem_centralizer_singleton_iff.mpr
        (Subgroup.mem_centralizer_singleton_iff.mp (hle hzm)).symm⟩
    have hzz : z ∈ center G := by
      rw [Subgroup.mem_center_iff]
      intro g
      exact Subgroup.mem_centralizer_singleton_iff.mp (hcov ▸ Subgroup.mem_top g)
    rcases (inferInstance : (center G).Normal).eq_bot_or_eq_top with hb | ht
    · rw [hb, Subgroup.mem_bot] at hzz
      rw [hzz, orderOf_one] at hz0
      exact hp.one_lt.ne hz0
    · exact hnc ⟨⟨fun a b => (Subgroup.mem_center_iff.mp (ht ▸ Subgroup.mem_top b) a)⟩⟩
  · push Not at hall
    obtain ⟨x, hx, hxz⟩ := hall
    have hpx : IsPGroup p (zpowers x) :=
      IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hx, pow_one])
    obtain ⟨Q, hQ⟩ := hpx.exists_le_sylow
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G Q P
    have hxP : g * x * g⁻¹ ∈ P := by
      rw [← hg]
      exact Subgroup.smul_mem_pointwise_smul x (MulAut.conj g) (Q : Subgroup G)
        (hQ (mem_zpowers x))
    refine ⟨g * x * g⁻¹, z, ?_, hz0, hzc _ hxP, ⟨P, hzP, hzc⟩, fun a ha => ?_⟩
    · rw [← hx]
      exact orderOf_injective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective x
    · apply hxz (a * g)
      have : a * g * x * (a * g)⁻¹ = a * (g * x * g⁻¹) * a⁻¹ := by group
      rwa [this]

/-- Burnside transfer: in a nonabelian simple group no nontrivial Sylow subgroup is central in
its normalizer. -/
theorem sylow_not_central {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]
    (hnc : ¬ IsMulCommutative G) {p : ℕ} (hp : p.Prime) (hd : p ∣ Nat.card G) (P : Sylow p G) :
    ¬ normalizer (P : Set G) ≤ centralizer (P : Set G) := by
  intro hP
  have : Fact p.Prime := ⟨hp⟩
  have hc := MonoidHom.ker_transferSylow_isComplement' P hP
  have hdP : p ∣ Nat.card P := P.dvd_card_of_dvd_card hd
  rcases (inferInstance : (MonoidHom.transferSylow P hP).ker.Normal).eq_bot_or_eq_top with hb | ht
  · rw [hb, Subgroup.isComplement'_bot_left] at hc
    refine hnc ⟨⟨fun a b => ?_⟩⟩
    have hm : ∀ c : G, c ∈ (P : Subgroup G) := fun c => by rw [hc]; exact Subgroup.mem_top c
    exact (Subgroup.mem_centralizer_iff.mp (hP (Subgroup.le_normalizer (hm b))) a (hm a))
  · rw [ht, Subgroup.isComplement'_top_left] at hc
    have h1 : Nat.card (P : Subgroup G) = 1 := by rw [hc, Subgroup.card_bot]
    rw [show Nat.card P = 1 from h1] at hdP
    exact hp.one_lt.ne' (Nat.dvd_one.mp hdP)

/-- The odd order theorem follows from its statement for a minimal simple group. -/
theorem odd_solvable (h1 : ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S],
    Odd (Nat.card S) → (∀ K : Subgroup S, K ≠ ⊤ → Group.IsSolvable K) → IsMulCommutative S) :
    ∀ k : ℕ, ∀ (G : Type) [Group G] [Finite G], Nat.card G = k → Odd k → Group.IsSolvable G := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro G _ _ hk hodd
    have hsub : ∀ K : Subgroup G, K ≠ ⊤ → Group.IsSolvable K := by
      intro K hK
      have hdvd : Nat.card K ∣ k := hk ▸ Subgroup.card_subgroup_dvd_card K
      have hlt : Nat.card K < k := by
        rw [← hk]
        refine lt_of_le_of_ne (Subgroup.card_le_card_group K) fun he => hK ?_
        exact Subgroup.eq_top_of_card_eq K he
      exact ih _ hlt K rfl (hodd.of_dvd_nat hdvd)
    by_cases hs : ∃ K : Subgroup G, K.Normal ∧ K ≠ ⊥ ∧ K ≠ ⊤
    · obtain ⟨K, hKn, hKb, hKt⟩ := hs
      have hK := hsub K hKt
      have hmul : K.index * Nat.card K = k := by rw [K.index_mul_card, hk]
      have hK1 : 1 < Nat.card K := (Subgroup.one_lt_card_iff_ne_bot K).mpr hKb
      have hi : 0 < K.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
      have : Group.IsSolvable K := hK
      have hq : Group.IsSolvable (G ⧸ K) :=
        ih K.index (by nlinarith) (G ⧸ K) rfl (hodd.of_dvd_nat (Dvd.intro _ hmul))
      exact Group.isSolvable_of_ker_le_range K.subtype (QuotientGroup.mk' K) (by simp)
    · push Not at hs
      rcases subsingleton_or_nontrivial G with hG | hG
      · infer_instance
      · have : IsSimpleGroup G := ⟨fun K hK => by
          by_cases hb : K = ⊥
          · exact Or.inl hb
          · exact Or.inr (hs K hK hb)⟩
        have hc := h1 G (hk ▸ hodd) hsub
        exact Group.isSolvable_of_comm fun a b => hc.is_comm.comm a b

/-- **Odd order.** A finite simple group of odd order with solvable proper subgroups is commutative
(Feit and Thompson). -/
def H1 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], Odd (Nat.card S) →
    (∀ K : Subgroup S, K ≠ ⊤ → Group.IsSolvable K) → IsMulCommutative S

/-- **Even order.** A finite nonabelian simple group of even order is alternating, or it has the
order of a group of Lie type, or it has the order of a sporadic group (the Tits group included)
and an element whose centralizer has order the largest prime divisor of the group order. -/
def H2 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], ¬ IsMulCommutative S → 2 ∣ Nat.card S →
  (∀ p, p.Prime → p ∣ Nat.card S → ∀ P : Sylow p S, ¬ normalizer P ≤ centralizer (P : Set S)) →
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
  ∃ s : S, (Nat.card S, Nat.card (centralizer {s})) ∈ ([(7920, 11), (95040, 11), (443520, 11),
  (10200960, 23), (244823040, 23), (175560, 19), (604800, 7), (50232960, 19),
  (86775571046077562880, 43), (44352000, 11), (898128000, 11), (448345497600, 13), (495766656000,
  23), (42305421312000, 23), (4157776806543360000, 23), (64561751654400, 13),
  (4089470473293004800, 23), (1255205709190661721292800, 29), (4030387200, 17), (273030912000000,
  19), (90745943887872000, 31), (4154781481226426191177580544000000, 47),
  (808017424794512875886459904961710757005754368000000000, 71), (145926144000, 29), (460815505920,
  31), (51765179004000000, 67), (17971200, 13)] : List (ℕ × ℕ))

/-- **Defect zero.** Let `x`, `y` be commuting elements of prime order `p` in a finite nonabelian
simple group, with `y` central in a Sylow `p`-subgroup and no conjugate of `x` a power of `y`.
Then the group is alternating, or some element has a centralizer of order prime to `p` (Michler
and Willems for the groups of Lie type), or the group is sporadic as in `H2`. -/
def H3 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], ¬ IsMulCommutative S →
  ∀ p, p.Prime → ∀ x y : S, orderOf x = p → orderOf y = p → x * y = y * x →
  (∃ P : Sylow p S, y ∈ P ∧ ∀ u ∈ P, u * y = y * u) → (∀ g : S, g * x * g⁻¹ ∉ zpowers y) →
  (∃ m, Nonempty (S ≃* alternatingGroup (Fin m))) ∨
  (∃ s : S, ¬ p ∣ Nat.card (centralizer {s})) ∨
  ∃ s : S, (Nat.card S, Nat.card (centralizer {s})) ∈ ([(7920, 11), (95040, 11), (443520, 11),
  (10200960, 23), (244823040, 23), (175560, 19), (604800, 7), (50232960, 19),
  (86775571046077562880, 43), (44352000, 11), (898128000, 11), (448345497600, 13), (495766656000,
  23), (42305421312000, 23), (4157776806543360000, 23), (64561751654400, 13),
  (4089470473293004800, 23), (1255205709190661721292800, 29), (4030387200, 17), (273030912000000,
  19), (90745943887872000, 31), (4154781481226426191177580544000000, 47),
  (808017424794512875886459904961710757005754368000000000, 71), (145926144000, 29), (460815505920,
  31), (51765179004000000, 67), (17971200, 13)] : List (ℕ × ℕ))

theorem main : H1 → H2 → H3 → OMA.R_mo_209953_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3 S _ _ _ hnc
  have heven : 2 ∣ Nat.card S := by
    by_contra h
    have hodd : Odd (Nat.card S) := Nat.not_even_iff_odd.mp fun he => h he.two_dvd
    exact hnc (h1 S hodd fun K _ =>
      odd_solvable h1 _ K rfl (hodd.of_dvd_nat (Subgroup.card_subgroup_dvd_card K)))
  rcases h2 S hnc heven (fun p hp hd P => sylow_not_central hnc hp hd P) with h | hL | hsp
  · exact Or.inl h
  · by_cases hd : ∀ p, p.Prime → ∃ s : S, ¬ p ∣ Nat.card (centralizer {s})
    · exact Or.inr (Or.inl ⟨hd, hL⟩)
    · push Not at hd
      obtain ⟨p, hp, hpd⟩ := hd
      obtain ⟨x, y, hx, hy, hxy, hP, hn⟩ := exists_commuting_pair hnc hp hpd
      rcases h3 S hnc p hp x y hx hy hxy hP hn with h | ⟨s, hs⟩ | hsp
      · exact Or.inl h
      · exact absurd (hpd s) hs
      · exact Or.inr (Or.inr hsp)
  · exact Or.inr (Or.inr hsp)

end OMA.R_mo_209953_R1_H1_R1_H2_R1_H2_R1_H1_R1
