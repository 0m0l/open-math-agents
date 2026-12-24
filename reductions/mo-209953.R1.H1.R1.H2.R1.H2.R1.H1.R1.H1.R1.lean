import OMAReductions.R_mo_209953_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-!
# Minimal simple groups of odd order: the three classical stages

The claim is the odd order theorem for a group whose proper subgroups are solvable. This file
splits it by the structure of the centralizers of nontrivial elements.

* `H1`: all of them are commutative (Suzuki 1957).
* `H2`: all of them are nilpotent, and some Sylow subgroup is not commutative (Feit, Hall and
  Thompson 1960).
* `H3`: the centralizer of some element of prime order is not nilpotent (Feit and Thompson 1963).

In each case the following is proved here and given as a hypothesis. No nontrivial Sylow subgroup
is central in its normalizer. If a prime `p` divides the order, then `p ^ 3` divides it, or some
prime divisor of the order divides `p ^ 2 - 1`. So `p ^ 3` divides it for the smallest `p`.

Credit: @bigdegenenergy
-/

open Subgroup

namespace OMA.R_mo_209953_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1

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

/-- A finite nilpotent group with commutative Sylow subgroups is commutative. -/
theorem comm_of_sylow {G : Type*} [Group G] [Finite G] (hn : Group.IsNilpotent G)
    (h : ∀ p, p.Prime → ∀ P : Sylow p G, IsMulCommutative P) : IsMulCommutative G := by
  obtain ⟨e⟩ := (Group.isNilpotent_of_finite_tfae (G := G)).out 0 4 |>.mp hn
  refine ⟨⟨fun a b => ?_⟩⟩
  obtain ⟨a, rfl⟩ := e.surjective a
  obtain ⟨b, rfl⟩ := e.surjective b
  rw [← map_mul, ← map_mul]
  congr 1
  funext p P
  exact (h p (Nat.prime_of_mem_primeFactors p.2) P).is_comm.comm _ _

/-- If all centralizers of nontrivial elements are nilpotent and one of them is not commutative,
then some Sylow subgroup is not commutative. -/
theorem exists_sylow_not_comm {G : Type*} [Group G] [Finite G] {x : G}
    (hn : Group.IsNilpotent (centralizer {x})) (hx : ¬ IsMulCommutative (centralizer {x})) :
    ∃ p, p.Prime ∧ ∃ P : Sylow p G, ¬ IsMulCommutative P := by
  by_contra hcon
  push Not at hcon
  refine hx (comm_of_sylow hn fun p hp Q => ?_)
  have hQ : IsPGroup p ((Q : Subgroup (centralizer {x})).map (centralizer {x}).subtype) :=
    Q.isPGroup'.map _
  obtain ⟨P, hP⟩ := hQ.exists_le_sylow
  refine ⟨⟨fun a b => ?_⟩⟩
  have hm : ∀ c : Q, ((c : centralizer {x}) : G) ∈ (P : Subgroup G) := fun c =>
    hP (Subgroup.mem_map_of_mem _ c.2)
  have := congrArg Subtype.val ((hcon p hp P).is_comm.comm ⟨_, hm a⟩ ⟨_, hm b⟩)
  exact Subtype.ext (Subtype.ext this)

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

/-- **Commutative centralizers** (Suzuki). A finite simple group of odd order with solvable proper
subgroups is commutative if the centralizer of each nontrivial element is commutative. -/
def H1 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], Odd (Nat.card S) →
  (∀ K : Subgroup S, K ≠ ⊤ → Group.IsSolvable K) →
  (∀ p, p.Prime → p ∣ Nat.card S → (∀ P : Sylow p S, ¬ normalizer P ≤ centralizer (P : Set S)) ∧
    (p ^ 3 ∣ Nat.card S ∨ ∃ q, q.Prime ∧ q ∣ Nat.card S ∧ q ∣ p ^ 2 - 1)) →
  (∀ x : S, x ≠ 1 → IsMulCommutative (centralizer {x})) → IsMulCommutative S

/-- **Nilpotent centralizers** (Feit, Hall and Thompson). There is no finite nonabelian simple
group of odd order with solvable proper subgroups in which the centralizer of each nontrivial
element is nilpotent and some Sylow subgroup is not commutative. -/
def H2 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], Odd (Nat.card S) →
  (∀ K : Subgroup S, K ≠ ⊤ → Group.IsSolvable K) →
  (∀ p, p.Prime → p ∣ Nat.card S → (∀ P : Sylow p S, ¬ normalizer P ≤ centralizer (P : Set S)) ∧
    (p ^ 3 ∣ Nat.card S ∨ ∃ q, q.Prime ∧ q ∣ Nat.card S ∧ q ∣ p ^ 2 - 1)) →
  (∀ x : S, x ≠ 1 → Group.IsNilpotent (centralizer {x})) →
  ¬ ∃ p, p.Prime ∧ ∃ P : Sylow p S, ¬ IsMulCommutative P

/-- **The general case** (Feit and Thompson). There is no finite nonabelian simple group of odd
order with solvable proper subgroups in which some element of prime order has a centralizer that
is not nilpotent. -/
def H3 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], Odd (Nat.card S) →
  (∀ K : Subgroup S, K ≠ ⊤ → Group.IsSolvable K) →
  (∀ p, p.Prime → p ∣ Nat.card S → (∀ P : Sylow p S, ¬ normalizer P ≤ centralizer (P : Set S)) ∧
    (p ^ 3 ∣ Nat.card S ∨ ∃ q, q.Prime ∧ q ∣ Nat.card S ∧ q ∣ p ^ 2 - 1)) →
  ¬ ∃ x : S, (orderOf x).Prime ∧ ¬ Group.IsNilpotent (centralizer {x})

theorem main : H1 → H2 → H3 → OMA.R_mo_209953_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 h3 S _ _ _ hodd hsol
  by_contra hnc
  have hloc : ∀ p, p.Prime → p ∣ Nat.card S →
      (∀ P : Sylow p S, ¬ normalizer P ≤ centralizer (P : Set S)) ∧
      (p ^ 3 ∣ Nat.card S ∨ ∃ q, q.Prime ∧ q ∣ Nat.card S ∧ q ∣ p ^ 2 - 1) := by
    intro p hp hd
    have hP := fun P : Sylow p S => OMA.R_mo_209953_R1_H1_R1_H2_R1_H2_R1_H1_R1.sylow_not_central hnc hp hd P
    exact ⟨hP, cube_dvd_or hp default (hP default)⟩
  by_cases hcn : ∀ x : S, x ≠ 1 → Group.IsNilpotent (centralizer {x})
  · refine hnc (h1 S hodd hsol hloc fun x hx => ?_)
    by_contra hx'
    exact h2 S hodd hsol hloc hcn (exists_sylow_not_comm (hcn x hx) hx')
  · push Not at hcn
    obtain ⟨x, hx, hn⟩ := hcn
    exact h3 S hodd hsol hloc (exists_prime_order hx hn)

end OMA.R_mo_209953_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
