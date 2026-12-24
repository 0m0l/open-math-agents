import OMAReductions.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1
import Mathlib

/-!
# Odd order: minimal simple groups, nilpotent centralizers or not

The claim is the odd order theorem for simple groups. By induction it is enough to treat a group
whose proper subgroups are solvable (`odd_solvable`). The centralizers then give two cases.

* `H1`: the centralizer of each nontrivial element is nilpotent (Suzuki 1957; Feit, Hall and
  Thompson 1960).
* `H2`: the centralizer of some element of prime order is not nilpotent (Feit and Thompson 1963).

In `H2` the following is proved here and given as a hypothesis. No nontrivial Sylow subgroup is
central in its normalizer. If a prime `p` divides the order, then `p ^ 3` divides it, or some
prime divisor of the order divides `p ^ 2 - 1`.

Credit: @bigdegenenergy
-/

open Subgroup

namespace OMA.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1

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

/-- An automorphism of prime order `q` of a group of order `p` or `p ^ 2`, `q ≠ p`, forces
`q ∣ p ^ 2 - 1`, by counting fixed points. -/
theorem prime_dvd_of_aut {P : Type*} [Group P] [Finite P] {p q k : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hqp : q ≠ p) (hk : k ≤ 2) (hP : Nat.card P = p ^ k) (φ : MulAut P)
    (hφ : orderOf φ = q) : q ∣ p ^ 2 - 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have hz : IsPGroup q (zpowers φ) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hφ, pow_one])
  have hmod := hz.card_modEq_card_fixedPoints P
  let F : Subgroup P := MonoidHom.eqLocus φ.toMonoidHom (MonoidHom.id P)
  have hF : Nat.card (MulAction.fixedPoints (zpowers φ) P) = Nat.card F := by
    apply Nat.card_congr
    refine Equiv.subtypeEquivRight fun a => ⟨fun h => h ⟨φ, mem_zpowers φ⟩, fun h g => ?_⟩
    have h1 : φ ∈ MulAction.stabilizer (MulAut P) a := h
    exact (Subgroup.zpowers_le.mpr h1) g.2
  rw [hF, hP] at hmod
  obtain ⟨j, hj, hjc⟩ := (Nat.dvd_prime_pow hp).mp (hP ▸ Subgroup.card_subgroup_dvd_card F)
  rw [hjc] at hmod
  have hlt : j ≠ k := by
    intro h
    have htop : F = ⊤ := Subgroup.eq_top_of_card_eq F (by rw [hjc, hP, h])
    have h1 : φ = 1 := by
      ext a
      have ha : a ∈ F := htop ▸ Subgroup.mem_top a
      exact ha
    rw [h1, orderOf_one] at hφ
    exact hq.one_lt.ne hφ
  have hd : q ∣ p ^ k - p ^ j := (Nat.modEq_iff_dvd' (Nat.pow_le_pow_right hp.pos hj)).mp hmod.symm
  have hfac : p ^ k - p ^ j = p ^ j * (p ^ (k - j) - 1) := by
    rw [Nat.mul_sub, ← pow_add, Nat.add_sub_cancel' hj, mul_one]
  rw [hfac] at hd
  rcases hq.dvd_mul.mp hd with h | h
  · exact absurd ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h)) hqp
  · refine h.trans ?_
    have h2 : k - j ∣ 2 := by
      have : k - j = 1 ∨ k - j = 2 := by omega
      rcases this with h | h <;> simp [h]
    exact Nat.pow_sub_one_dvd_pow_sub_one p h2

/-- If a nontrivial Sylow `p`-subgroup is not central in its normalizer, then `p ^ 3` divides the
group order, or some prime divisor of the group order divides `p ^ 2 - 1`. -/
theorem cube_dvd_or {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) (P : Sylow p G)
    (hP : ¬ normalizer (P : Set G) ≤ centralizer (P : Set G)) :
    p ^ 3 ∣ Nat.card G ∨ ∃ q, q.Prime ∧ q ∣ Nat.card G ∧ q ∣ p ^ 2 - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨h3, hno⟩ := hcon
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp P.isPGroup'
  have hk2 : k ≤ 2 := by
    by_contra h
    exact h3 (((pow_dvd_pow p (by omega)).trans hk.symm.dvd).trans
      (Subgroup.card_subgroup_dvd_card (P : Subgroup G)))
  have hcomm : IsMulCommutative P := by
    have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases this with h | h | h
    · rw [h, pow_zero] at hk
      have := (Nat.card_eq_one_iff_unique.mp hk).1
      exact ⟨⟨fun a b => Subsingleton.elim _ _⟩⟩
    · rw [h, pow_one] at hk
      have := isCyclic_of_prime_card hk
      exact IsCyclic.isMulCommutative
    · rw [h] at hk
      exact IsPGroup.isMulCommutative_of_card_eq_prime_sq hk
  have hPC : (P : Subgroup G) ≤ centralizer (P : Set G) := fun a ha =>
    Subgroup.mem_centralizer_iff.mpr fun b hb =>
      congrArg Subtype.val (hcomm.is_comm.comm (⟨b, hb⟩ : P) ⟨a, ha⟩)
  apply hP
  let f := (P : Subgroup G).normalizerMonoidHom
  have hker : f.ker = (centralizer (P : Set G)).subgroupOf (normalizer (P : Set G)) :=
    (P : Subgroup G).normalizerMonoidHom_ker
  have hcard : Nat.card f.range = (centralizer (P : Set G)).relIndex (normalizer (P : Set G)) := by
    rw [← Subgroup.index_ker, hker]; rfl
  have hone : Nat.card f.range = 1 := by
    by_contra hne
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne
    have : Fact q.Prime := ⟨hq⟩
    obtain ⟨φ, hφ⟩ := exists_prime_orderOf_dvd_card' (G := f.range) q hqd
    rw [← Subgroup.orderOf_coe] at hφ
    have hqp : q ≠ p := by
      rintro rfl
      rw [hcard] at hqd
      have h1 := hqd.trans (Subgroup.relIndex_dvd_of_le_left (normalizer (P : Set G)) hPC)
      have h2 := Subgroup.relIndex_mul_index (Subgroup.le_normalizer (H := (P : Subgroup G)))
      exact P.not_dvd_index (h2 ▸ h1.mul_right _)
    refine hno q hq ?_ (prime_dvd_of_aut hp hq hqp hk2 hk φ hφ)
    exact hqd.trans ((Subgroup.card_range_dvd f).trans (Subgroup.card_subgroup_dvd_card _))
  rw [hcard] at hone
  exact Subgroup.relIndex_eq_one.mp hone

/-- If the centralizer of some nontrivial element is not nilpotent, then this holds for an element
of prime order. -/
theorem exists_prime_order {G : Type*} [Group G] [Finite G] {x : G} (hx : x ≠ 1)
    (hn : ¬ Group.IsNilpotent (centralizer {x})) :
    ∃ y : G, (orderOf y).Prime ∧ ¬ Group.IsNilpotent (centralizer {y}) := by
  have h1 : orderOf x ≠ 1 := fun h => hx (orderOf_eq_one_iff.mp h)
  obtain ⟨p, hp, m, hm⟩ := Nat.exists_prime_and_dvd h1
  have hpos := orderOf_pos x
  have hm0 : m ≠ 0 := by rintro rfl; omega
  have ho : orderOf (x ^ m) = p := by
    rw [orderOf_pow_of_dvd hm0 ⟨p, by rw [hm, mul_comm]⟩, hm]
    exact Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hm0)
  refine ⟨x ^ m, ho ▸ hp, fun h => hn ?_⟩
  have hle : centralizer {x} ≤ centralizer {x ^ m} := fun g hg =>
    Subgroup.mem_centralizer_singleton_iff.mpr
      (show Commute g (x ^ m) from
        Commute.pow_right (Subgroup.mem_centralizer_singleton_iff.mp hg) m)
  have := h
  have h2 : Group.IsNilpotent ((centralizer {x}).subgroupOf (centralizer {x ^ m})) :=
    inferInstance
  exact Group.nilpotent_of_mulEquiv (Subgroup.subgroupOfEquivOfLe hle)

/-- **Nilpotent centralizers** (Suzuki; Feit, Hall and Thompson). A finite simple group of odd
order with solvable proper subgroups is commutative if the centralizer of each nontrivial element
is nilpotent. -/
def H1 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], Odd (Nat.card S) →
  (∀ K : Subgroup S, K ≠ ⊤ → Group.IsSolvable K) →
  (∀ x : S, x ≠ 1 → Group.IsNilpotent (centralizer {x})) → IsMulCommutative S

/-- **The general case** (Feit and Thompson). There is no finite nonabelian simple group of odd
order with solvable proper subgroups in which some element of prime order has a centralizer that
is not nilpotent. -/
def H2 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], Odd (Nat.card S) →
  (∀ K : Subgroup S, K ≠ ⊤ → Group.IsSolvable K) →
  (∀ p, p.Prime → p ∣ Nat.card S → (∀ P : Sylow p S, ¬ normalizer P ≤ centralizer (P : Set S)) ∧
    (p ^ 3 ∣ Nat.card S ∨ ∃ q, q.Prime ∧ q ∣ Nat.card S ∧ q ∣ p ^ 2 - 1)) →
  ¬ ∃ x : S, (orderOf x).Prime ∧ ¬ Group.IsNilpotent (centralizer {x})

theorem main : H1 → H2 → OMA.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1.H1 := by
  intro h1 h2 S _ _ _ hS
  have key : ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], Odd (Nat.card S) →
      (∀ K : Subgroup S, K ≠ ⊤ → Group.IsSolvable K) → IsMulCommutative S := by
    intro S _ _ _ hodd hsol
    by_contra hnc
    have hloc : ∀ p, p.Prime → p ∣ Nat.card S →
        (∀ P : Sylow p S, ¬ normalizer P ≤ centralizer (P : Set S)) ∧
        (p ^ 3 ∣ Nat.card S ∨ ∃ q, q.Prime ∧ q ∣ Nat.card S ∧ q ∣ p ^ 2 - 1) := by
      intro p hp hd
      have hP := fun P : Sylow p S => sylow_not_central hnc hp hd P
      exact ⟨hP, cube_dvd_or hp default (hP default)⟩
    by_cases hcn : ∀ x : S, x ≠ 1 → Group.IsNilpotent (centralizer {x})
    · exact hnc (h1 S hodd hsol hcn)
    · push Not at hcn
      obtain ⟨x, hx, hn⟩ := hcn
      exact h2 S hodd hsol hloc (exists_prime_order hx hn)
  exact key S hS fun K _ =>
    odd_solvable key _ K rfl (hS.of_dvd_nat (Subgroup.card_subgroup_dvd_card K))

end OMA.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1
