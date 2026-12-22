import OMAStatements.S_mo_296422
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_296422_R1

open scoped Pointwise

/-- An infinite group of exponent `p` with only prime-order nontrivial proper
subgroups is noncommutative and has cyclic proper subgroups. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] (p : ℕ), p.Prime → Infinite G →
    (∀ g : G, g ^ p = 1) →
    (∀ H : Subgroup G, H ≠ ⊤ → H ≠ ⊥ → Nat.card H = p) →
    (¬ ∀ a b : G, a * b = b * a) ∧
    ∀ H : Subgroup G, H ≠ ⊤ → IsCyclic H

/-- The remaining construction problem: a Tarski monster of prime exponent. -/
def H2 : Prop :=
  ∃ (p : ℕ) (G : Type) (_ : Group G), p.Prime ∧ Infinite G ∧
    (∀ g : G, g ^ p = 1) ∧
    ∀ H : Subgroup G, H ≠ ⊤ → H ≠ ⊥ → Nat.card H = p

theorem tarski_special_case : H1 := by
  intro G inst p hp hinf hexp hcard
  let : Infinite G := hinf
  let : Fact p.Prime := ⟨hp⟩
  constructor
  · intro hcomm
    have hfinite (g : G) : (Subgroup.zpowers g : Set G).Finite :=
      (isOfFinOrder_iff_pow_eq_one.mpr ⟨p, hp.pos, hexp g⟩).finite_zpowers
    obtain ⟨x, hx⟩ := exists_ne (1 : G)
    obtain ⟨y, hy⟩ := (hfinite x).exists_notMem
    -- In a commutative group the join is the product of the two finite cyclic subgroups.
    let K := Subgroup.zpowers x ⊔ Subgroup.zpowers y
    have hnorm : Subgroup.zpowers y ≤ Subgroup.normalizer (Subgroup.zpowers x : Set G) := by
      intro z _
      exact Subgroup.mem_normalizer_iff'.mpr fun w => by rw [hcomm w z]
    have hKfinite : (K : Set G).Finite := by
      change (↑(Subgroup.zpowers x ⊔ Subgroup.zpowers y) : Set G).Finite
      rw [Subgroup.coe_mul_of_right_le_normalizer_left _ _ hnorm]
      exact (hfinite x).mul (hfinite y)
    obtain ⟨z, hz⟩ := hKfinite.exists_notMem
    have hKtop : K ≠ ⊤ := by
      intro h
      exact hz (show z ∈ K by simp [h])
    have hxK : x ∈ K :=
      (le_sup_left : Subgroup.zpowers x ≤ K) (Subgroup.mem_zpowers x)
    have hyK : y ∈ K :=
      (le_sup_right : Subgroup.zpowers y ≤ K) (Subgroup.mem_zpowers y)
    have hKbot : K ≠ ⊥ := by
      intro h
      exact hx (by simpa [h] using hxK)
    -- The nonidentity element x must generate the prime-order subgroup K.
    let xK : K := ⟨x, hxK⟩
    have hxK' : xK ≠ 1 := fun h => hx (congrArg Subtype.val h)
    obtain ⟨n, hn⟩ := mem_zpowers_of_prime_card (hcard K hKtop hKbot)
      (g' := (⟨y, hyK⟩ : K)) hxK'
    exact hy ⟨n, congrArg Subtype.val hn⟩
  · intro H hH
    by_cases h : H = ⊥
    · subst H
      exact isCyclic_of_subsingleton
    · exact isCyclic_of_prime_card (hcard H hH h)

theorem main : H1 → H2 → type_of% @OMA.S_mo_296422.main := by
  intro h1 h2
  obtain ⟨p, G, inst, hp, hinf, hexp, hcard⟩ := h2
  obtain ⟨hnoncomm, hcyclic⟩ := h1 G p hp hinf hexp hcard
  refine ⟨G, inst, hinf, hnoncomm, ?_⟩
  intro H hH a ha b hb
  let : IsCyclic H := hcyclic H hH
  let : IsMulCommutative H := IsCyclic.isMulCommutative
  exact setLike_mul_comm ha hb

end OMA.R_mo_296422_R1
