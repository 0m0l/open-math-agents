import OMAReductions.R_mo_206188_R3
import Mathlib

/-!
# Distinct maximal indices above a minimal normal subgroup

Credit: @a458312. This continues mo-206188.R3, based on the root desk
note #2351566 of @HamsaOmar-dev. Reference: Harper and Quick,
"The probability of generating finite and profinite groups",
https://arxiv.org/abs/2601.16650, especially Sections 3.1, 3.3 and 3.4.

H1 is a divisor estimate, H2 describes the indices for nonsimple minimal
normal subgroups, and H3 sums the resulting two families of powers.
H4 is the remaining almost simple zeta estimate at exponent two. In
particular, H4 has no distinct-index condition and counts all conjugates.
The proof below supplies the sign and degree-10 restrictions, and the
orbit argument passing from the squared zeta sum to distinct indices.
-/

namespace OMA.R_mo_206188_R3_H3_R1
open Subgroup MulAction
open scoped Pointwise

/-- Arithmetic bound for at most three primes. The excluded pair is impossible
because it would give a subgroup of index seven in the simple group A10. -/
def H1 : Prop :=
  ∀ n : ℕ, 100 < n → n.primeFactors.card ≤ 3 → ∀ A : Finset ℕ,
    (∀ d ∈ A, 1 < d ∧ d ∣ n ∧ 2*n ∣ d.factorial ∧ (n = 259200 → d ≠ 10)) →
    101 * (∑ d ∈ A, n/d) < 100*n

/-- Uniform index structure. No uniqueness condition on minimal normals of G.
The two alternatives correspond to proper projections and subdirect products. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (N : Subgroup G) [N.Normal],
    (∀ L : Subgroup G, L.Normal → L ≤ N → L = ⊥ ∨ L = N) →
    ¬ IsSimpleGroup N → 3 < (Nat.card N).primeFactors.card →
    ∃ b k : ℕ, 6 ≤ b ∧ 2 ≤ k ∧ Nat.card N = b^k ∧
      ∀ M : Subgroup G, IsCoatom M → ¬ N ≤ M →
        (∃ r : ℕ, 2 ≤ r ∧ M.index = r^k) ∨ (∃ e : ℕ, 1 ≤ e ∧ M.index = b^e)

/-- Summability of the union of a family of perfect powers and a geometric progression. -/
def H3 : Prop :=
  ∀ (b k : ℕ), 6 ≤ b → 2 ≤ k → ∀ A : Finset ℕ,
    (∀ d ∈ A, (∃ r : ℕ, 2 ≤ r ∧ d = r^k) ∨ (∃ e : ℕ, 1 ≤ e ∧ d = b^e)) →
    (∑ d ∈ A, (1 : ℚ)/d) < 100/101

/-- The maximal-subgroup zeta estimate for almost simple groups with a socle
whose order has at least four distinct prime factors. -/
def H4 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (N : Subgroup G) [N.Normal] [IsSimpleGroup N],
    (∀ L : Subgroup G, L.Normal → L ≠ ⊥ → N ≤ L) →
    3 < (Nat.card N).primeFactors.card →
    ∀ T : Finset (Subgroup G), (∀ M ∈ T, IsCoatom M ∧ ¬ N ≤ M) →
      (∑ M ∈ T, (1 : ℚ)/(M.index : ℚ)^2) < 100/101

lemma rescale (n : ℕ) (hn : 100 < n) (A : Finset ℕ) (dv : ∀ d ∈ A, d ∣ n)
    (lt : (∑ d ∈ A, (1 : ℚ)/d) < 100/101) :
    101 * (∑ d ∈ A, n/d) < 100*n := by
  have eq : (∑ d ∈ A, (1 : ℚ)/d) * n = (∑ d ∈ A, ((n/d : ℕ) : ℚ)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun d hd => ?_
    have h := dv d hd
    have pos : 0 < d := Nat.pos_of_dvd_of_pos h (by omega)
    rw [Nat.cast_div h (by positivity), div_mul_eq_mul_div, one_mul]
  have hp : (0 : ℚ) < n := by exact_mod_cast (show 0 < n by omega)
  have h := mul_lt_mul_of_pos_right lt hp
  rw [eq] at h
  have l : (101 : ℚ) * (∑ d ∈ A, ((n/d : ℕ) : ℚ)) < 100*n := by linarith
  exact_mod_cast l

lemma no_seven {X : Type} [Fintype X] [DecidableEq X] (hX : Nat.card X = 10)
    (L : Subgroup (alternatingGroup X)) (h : Nat.card L = 259200) : False := by
  have : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have : IsSimpleGroup (alternatingGroup X) := alternatingGroup.isSimpleGroup (by omega)
  have size : Nat.card (alternatingGroup X) = 1814400 := by
    rw [nat_card_alternatingGroup, hX]
    decide
  have hi := L.index_mul_card
  rw [h, size] at hi
  have idx : L.index = 7 := by omega
  have hc : L.normalCore = ⊥ := by
    rcases L.normalCore_normal.eq_bot_or_eq_top with he | he
    · exact he
    · have hL : L = ⊤ := top_unique (he ▸ L.normalCore_le)
      have := index_eq_one.mpr hL
      omega
  have hd : L.normalCore.index ∣ L.index.factorial := by
    rw [normalCore_eq_ker, index_ker, index_eq_card, ← Nat.card_perm]
    exact card_subgroup_dvd_card (MulAction.toPermHom (alternatingGroup X) (_ ⧸ L)).range
  rw [hc, index_bot, size, idx] at hd
  exact (by decide : ¬ 1814400 ∣ Nat.factorial 7) hd

lemma action_test {G : Type} [Group G] [Finite G] {N M : Subgroup G} [N.Normal]
    (hmin : ∀ L : Subgroup G, L.Normal → L ≤ N → L = ⊥ ∨ L = N)
    (large : 2 < Nat.card N) (hm : IsCoatom M) (hn : ¬ N ≤ M) :
    2 * Nat.card N ∣ M.index.factorial ∧ (Nat.card N = 259200 → M.index ≠ 10) := by
  classical
  let X := G ⧸ M
  let _ := Fintype.ofFinite X
  have : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp
    (by change 1 < Nat.card (G ⧸ M)
        rw [← index_eq_card]
        exact M.one_lt_index_of_ne_top hm.1)
  let p := MulAction.toPermHom G X
  have hs : Nat.card (N.map p) = Nat.card N := by
    have hc : M.normalCore ⊓ N = ⊥ := by
      rcases hmin (M.normalCore ⊓ N) inferInstance inf_le_right with h | h
      · exact h
      · exact (hn ((h ▸ inf_le_left : N ≤ M.normalCore).trans M.normalCore_le)).elim
    rw [← relIndex_ker, show p.ker = M.normalCore from (normalCore_eq_ker M).symm,
      ← inf_relIndex_right, hc, relIndex_bot_left]
  let L := (alternatingGroup X).comap p
  have hL : N ≤ L := by
    rcases hmin (L ⊓ N) inferInstance inf_le_right with h | h
    · have eq : L.relIndex N = Nat.card N := by
        rw [← inf_relIndex_right, h, relIndex_bot_left]
      have hdiv := relIndex_dvd_index_of_normal L N
      have hsmall : L.index ∣ 2 := by
        rw [← alternatingGroup.index_eq_two (α := X)]
        unfold L
        rw [index_comap]
        exact relIndex_dvd_index_of_normal _ _
      rw [eq] at hdiv
      exact (large.not_ge (Nat.le_of_dvd (by decide) (hdiv.trans hsmall))).elim
    · exact (h ▸ inf_le_left : N ≤ L)
  have div := card_dvd_of_le (map_le_iff_le_comap.mpr hL :
    N.map p ≤ alternatingGroup X)
  rw [hs] at div
  constructor
  · rw [index_eq_card, ← Nat.card_perm, ← two_mul_nat_card_alternatingGroup]
    exact Nat.mul_dvd_mul_left 2 div
  · intro hn0 he
    have le : N.map p ≤ alternatingGroup X := map_le_iff_le_comap.mpr hL
    exact no_seven ((index_eq_card M).symm.trans he)
      ((N.map p).subgroupOf (alternatingGroup X))
      ((Nat.card_congr (subgroupOfEquivOfLe le).toEquiv).trans (hs.trans hn0))


/-- Count a conjugacy class with the orbit-stabilizer theorem. Every
nontrivial maximal subgroup missing the monolith is self-normalizing. -/
lemma zeta (external : H4) {G : Type} [Group G] [Finite G] {N : Subgroup G}
    [N.Normal] [IsSimpleGroup N]
    (least : ∀ L : Subgroup G, L.Normal → L ≠ ⊥ → N ≤ L)
    (many : 3 < (Nat.card N).primeFactors.card)
    (S : Finset (Subgroup G)) (hS : ∀ M ∈ S, IsCoatom M ∧ ¬ N ≤ M)
    (inj : Set.InjOn Subgroup.index (S : Set (Subgroup G)))
    (nz : (⊥ : Subgroup G) ∉ S) :
    (∑ M ∈ S, (1 : ℚ)/M.index) < 100/101 := by
  classical
  let _ : MulAction G (Subgroup G) := MulAction.compHom (Subgroup G) (MulAut.conj : G →* MulAut G)
  have sm (g : G) (M : Subgroup G) :
      g • M = M.map ((MulAut.conj g) : G →* G) := rfl
  have stabil (M : Subgroup G) (hm : M ∈ S) : stabilizer G M = M := by
    have e : stabilizer G M = normalizer M := by
      ext g
      rw [mem_stabilizer_iff, sm, mem_normalizer_iff_map_conj_eq]
    rw [e]
    apply le_antisymm _ M.le_normalizer
    by_contra h
    have ht := (hS M hm).1.lt_iff.mp (lt_of_le_not_ge M.le_normalizer h)
    exact (hS M hm).2 (least M (normalizer_eq_top_iff.mp ht) (by rintro rfl; exact nz hm))
  let C (M : Subgroup G) := (orbit G M).toFinite.toFinset
  have card : ∀ M ∈ S, (C M).card = M.index := by
    intro M hM
    unfold C
    rw [← Set.ncard_eq_toFinset_card, ← Nat.card_coe_set_eq,
      Nat.card_congr (orbitEquivQuotientStabilizer G M), stabil M hM, index_eq_card]
  have info : ∀ M ∈ S, ∀ U ∈ C M, U.index = M.index ∧ IsCoatom U ∧ ¬ N ≤ U := by
    intro M hm U hu
    obtain ⟨g, rfl⟩ := mem_orbit_iff.mp ((orbit G M).toFinite.mem_toFinset.mp hu)
    rw [sm]
    refine ⟨M.index_map_equiv _, ((MulAut.conj g).mapSubgroup.isCoatom_iff M).mpr (hS M hm).1, ?_⟩
    intro h
    apply (hS M hm).2
    have hh := (Subgroup.Normal.map_conj_eq N g).trans_le h
    exact (MulAut.conj g).mapSubgroup.le_iff_le.mp hh
  have dis : (S : Set (Subgroup G)).PairwiseDisjoint C := by
    intro M hm L hl ne
    apply Finset.disjoint_left.mpr
    intro U hU hU'
    exact ne (inj hm hl ((info M hm U hU).1.symm.trans (info L hl U hU').1))
  have ok : ∀ U ∈ S.biUnion C, IsCoatom U ∧ ¬ N ≤ U := by
    intro U hu
    obtain ⟨M, hm, hU⟩ := Finset.mem_biUnion.mp hu
    exact (info M hm U hU).2
  have lt := external G N least many (S.biUnion C) ok
  rw [Finset.sum_biUnion dis] at lt
  apply lt_of_eq_of_lt _ lt
  apply Finset.sum_congr rfl
  intro M hm
  have pos : (0 : ℚ) < M.index := by
    exact_mod_cast Nat.pos_of_ne_zero (index_ne_zero_of_finite (H := M))
  symm
  calc
    _ = ∑ _U ∈ C M, (1 : ℚ) / (M.index : ℚ)^2 :=
      Finset.sum_congr rfl fun U hU => by rw [(info M hm U hU).1]
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, card M hm]
      field_simp

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_206188_R3.H3 := by
  classical
  intro arith shape powers simple G _ _ N _ least hn S hS inj
  have minimal : ∀ L : Subgroup G, L.Normal → L ≤ N → L = ⊥ ∨ L = N :=
    fun L hl le => or_iff_not_imp_left.mpr fun h => le_antisymm le (least L hl h)
  let A := S.image Subgroup.index
  have dvd : ∀ d ∈ A, d ∣ Nat.card N := by
    intro d hd
    obtain ⟨M, hM, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hm, h⟩ := hS M hM
    exact ⟨Nat.card ↥(M ⊓ N : Subgroup G), by
      rw [mul_comm]
      exact (OMA.R_mo_206188_R3.supplement_size
        (codisjoint_iff.mp (hm.not_le_iff_codisjoint.mp h))).symm⟩
  suffices weight : 101 * (∑ d ∈ A, Nat.card N / d) < 100 * Nat.card N by
    unfold A at weight
    rwa [Finset.sum_image inj] at weight
  by_cases few : (Nat.card N).primeFactors.card ≤ 3
  · apply arith (Nat.card N) hn few A
    intro d hd
    have nd := dvd d hd
    obtain ⟨M, hM, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hm, h⟩ := hS M hM
    exact ⟨M.one_lt_index_of_ne_top hm.1, nd, action_test minimal (by omega) hm h⟩
  have many := lt_of_not_ge few
  apply rescale (Nat.card N) hn A dvd
  by_cases single : IsSimpleGroup N
  · by_cases bot : (⊥ : Subgroup G) ∈ S
    · have hsmall : A ⊆ {Nat.card G} := by
        intro d hd
        obtain ⟨M, hM, rfl⟩ := Finset.mem_image.mp hd
        have hbot : M = ⊥ := by
          by_contra h
          exact (hS M hM).1.1 ((hS _ bot).1.lt_iff.mp (bot_lt_iff_ne_bot.mpr h))
        rw [hbot, index_bot]
        exact Finset.mem_singleton_self _
      have hG : (100 : ℚ) < Nat.card G := by
        exact_mod_cast lt_of_lt_of_le hn (card_le_card_group N)
      apply lt_of_le_of_lt (Finset.sum_le_sum_of_subset_of_nonneg hsmall
        (fun _ _ _ => by positivity))
      rw [Finset.sum_singleton, div_lt_div_iff₀ (by linarith : 0 < (Nat.card G : ℚ)) (by norm_num)]
      linarith
    · unfold A
      rw [Finset.sum_image inj]
      exact zeta simple least many S hS inj bot
  · obtain ⟨b, k, hb, hk, _, indices⟩ := shape G N minimal single many
    apply powers b k hb hk A
    intro d hd
    obtain ⟨M, hM, rfl⟩ := Finset.mem_image.mp hd
    exact indices M (hS M hM).1 (hS M hM).2

end OMA.R_mo_206188_R3_H3_R1
