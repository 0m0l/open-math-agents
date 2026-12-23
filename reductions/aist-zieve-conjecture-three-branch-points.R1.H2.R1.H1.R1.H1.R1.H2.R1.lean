import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H1_R1

-- Reduction aist-zieve-conjecture-three-branch-points.R1.H2.R1.H1.R1.H1.R1.H2.R1
-- of step aist-zieve-conjecture-three-branch-points.R1.H2.R1.H1.R1.H1.R1.H2
-- Credit: @pokemonlover1234
--
-- Mathematical overview:
-- Normalizes H2 (d >= 8, a.card = 3, 1 not in a, 1 in b or 1 in c, 3 <= b.card <= c.card,
-- b.card + c.card = d - 1) by ordering a = {a1, a2, a3} with 2 <= a1 <= a2 <= a3 and swapping
-- b and c WLOG (via (x, y, z) |-> (x⁻¹, z⁻¹, y⁻¹)) so that K := (b.filter (2 <= .)).card <=
-- (c.filter (2 <= .)).card. Since K >= 1, splits the problem cleanly into two sub-regimes:
-- - H1: high-K single-face regime (K >= a1 + a2 - 1), star-core regime (K = 1), and
--       quadratic-black regime (forall y in c, y <= 2).
-- - H2: general interior regime (2 <= K <= a1 + a2 - 2 and exists y in c, 3 <= y).

namespace OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H1_R1_H2_R1

open Equiv Equiv.Perm
open OMA.S_aist_zieve_conjecture_three_branch_points

private lemma fullCycleType_inv {d : ℕ} (p : Perm (Fin d)) :
    fullCycleType p⁻¹ = fullCycleType p := by
  simp [fullCycleType]

private lemma realizable_swap_bc {d : ℕ} {a b c : Multiset ℕ}
    (h : ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = c ∧ fullCycleType z = b ∧
      x * y * z = 1 ∧ Transitive x y z) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases h with ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
  refine ⟨x⁻¹, z⁻¹, y⁻¹, by rw [fullCycleType_inv, hx], by rw [fullCycleType_inv, hz],
    by rw [fullCycleType_inv, hy], ?_, ?_⟩
  · have h1 : y * z = x⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using hxyz)
    have h2 : z⁻¹ * y⁻¹ = x := by
      have := congrArg Inv.inv h1
      simpa [mul_inv_rev] using this
    rw [mul_assoc, h2, inv_mul_cancel]
  · intro i j
    rcases htr i j with ⟨g, hg, hgj⟩
    refine ⟨g, ?_, hgj⟩
    have hsub : Subgroup.closure ({x, y, z} : Set (Perm (Fin d))) ≤
        Subgroup.closure ({x⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d))) := by
      rw [Subgroup.closure_le]
      intro u hu
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
      rcases hu with rfl | rfl | rfl
      · simpa using Subgroup.inv_mem _
          (Subgroup.subset_closure (by simp : u⁻¹ ∈ ({u⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d)))))
      · simpa using Subgroup.inv_mem _
          (Subgroup.subset_closure (by simp : u⁻¹ ∈ ({x⁻¹, z⁻¹, u⁻¹} : Set (Perm (Fin d)))))
      · simpa using Subgroup.inv_mem _
          (Subgroup.subset_closure (by simp : u⁻¹ ∈ ({x⁻¹, u⁻¹, y⁻¹} : Set (Perm (Fin d)))))
    exact hsub hg

private lemma sort_three {d : ℕ} {a : Multiset ℕ} (ha : Branch d a) (hcard : a.card = 3)
    (hno1 : 1 ∉ a) :
    ∃ a1 a2 a3 : ℕ, 2 ≤ a1 ∧ a1 ≤ a2 ∧ a2 ≤ a3 ∧ a1 + a2 + a3 = d ∧ a = {a1, a2, a3} := by
  have hpos : ∀ x ∈ a, 2 ≤ x := fun x hx => by
    have h1 := ha.1 x hx
    have hne : x ≠ 1 := fun h => hno1 (h ▸ hx)
    omega
  rcases Multiset.card_eq_three.mp hcard with ⟨x, y, z, rfl⟩
  have hsum : x + y + z = d := by
    have := ha.2.1; simp at this; omega
  have hx : 2 ≤ x := hpos x (by simp)
  have hy : 2 ≤ y := hpos y (by simp)
  have hz : 2 ≤ z := hpos z (by simp)
  have hperm : ∀ u v w : ℕ, ({u, v, w} : Multiset ℕ) = {x, y, z} →
      2 ≤ u → u ≤ v → v ≤ w → u + v + w = d →
      ∃ a1 a2 a3 : ℕ, 2 ≤ a1 ∧ a1 ≤ a2 ∧ a2 ≤ a3 ∧ a1 + a2 + a3 = d ∧
        ({x, y, z} : Multiset ℕ) = {a1, a2, a3} :=
    fun u v w heq hu huv hvw hs => ⟨u, v, w, hu, huv, hvw, hs, heq.symm⟩
  have hswap : ∀ p q r : ℕ, ({p, q, r} : Multiset ℕ) = {p} + {q} + {r} := fun p q r => by
    ext k; simp [Multiset.count_cons, Multiset.count_singleton]
  by_cases hxy : x ≤ y
  · by_cases hyz : y ≤ z
    · exact hperm x y z rfl hx hxy hyz hsum
    · by_cases hxz : x ≤ z
      · exact hperm x z y (by rw [hswap, hswap]; abel) hx hxz (by omega) (by omega)
      · exact hperm z x y (by rw [hswap, hswap]; abel) hz (by omega) hxy (by omega)
  · by_cases hxz : x ≤ z
    · exact hperm y x z (by rw [hswap, hswap]; abel) hy (by omega) hxz (by omega)
    · by_cases hyz : y ≤ z
      · exact hperm y z x (by rw [hswap, hswap]; abel) hy hyz (by omega) (by omega)
      · exact hperm z y x (by rw [hswap, hswap]; abel) hz (by omega) (by omega) (by omega)

private lemma filter_ge2_pos {d : ℕ} {b c : Multiset ℕ} (hb : Branch d b)
    (hcard : b.card + c.card = d - 1) (hc3 : 3 ≤ c.card) :
    1 ≤ (b.filter (2 ≤ ·)).card := by
  by_contra h0
  have hcard0 : (b.filter (2 ≤ ·)).card = 0 := by omega
  have hall1 : ∀ x ∈ b, x = 1 := fun x hx => by
    have h1 := hb.1 x hx
    by_contra hne
    have hge2 : 2 ≤ x := by omega
    have hmem : x ∈ b.filter (2 ≤ ·) := Multiset.mem_filter.mpr ⟨hx, hge2⟩
    have hpos : 0 < (b.filter (2 ≤ ·)).card :=
      Multiset.card_pos.mpr (by intro h; rw [h] at hmem; simp at hmem)
    omega
  have hbeq : b = Multiset.replicate b.card 1 := Multiset.eq_replicate.mpr ⟨rfl, hall1⟩
  have hsum : b.sum = b.card := by
    conv_lhs => rw [hbeq]
    simp
  have := hb.2.1
  omega

/-- Normalized H2 branches 1-3: high-K single-face (K >= a1 + a2 - 1), star-core (K = 1),
    or quadratic-black (all parts of c are at most 2). -/
def H1 : Prop :=
  ∀ (d a1 a2 a3 : ℕ), 8 ≤ d → 2 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a1 + a2 + a3 = d →
  ∀ a b c : Multiset ℕ,
    Branch d a → Branch d b → Branch d c →
    a = {a1, a2, a3} → (1 ∈ b ∨ 1 ∈ c) →
    3 ≤ b.card → 3 ≤ c.card → b.card + c.card = d - 1 →
    (b.filter (2 ≤ ·)).card ≤ (c.filter (2 ≤ ·)).card →
    (a1 + a2 - 1 ≤ (b.filter (2 ≤ ·)).card ∨
     (b.filter (2 ≤ ·)).card = 1 ∨
     (∀ y ∈ c, y ≤ 2)) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z

/-- Normalized H2 branch 4: interior regime 2 <= K <= a1 + a2 - 2 with a black vertex of degree >= 3. -/
def H2 : Prop :=
  ∀ (d a1 a2 a3 : ℕ), 8 ≤ d → 2 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a1 + a2 + a3 = d →
  ∀ a b c : Multiset ℕ,
    Branch d a → Branch d b → Branch d c →
    a = {a1, a2, a3} → (1 ∈ b ∨ 1 ∈ c) →
    3 ≤ b.card → 3 ≤ c.card → b.card + c.card = d - 1 →
    (b.filter (2 ≤ ·)).card ≤ (c.filter (2 ≤ ·)).card →
    2 ≤ (b.filter (2 ≤ ·)).card →
    (b.filter (2 ≤ ·)).card ≤ a1 + a2 - 2 →
    (∃ y ∈ c, 3 ≤ y) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z

theorem main : H1 → H2 → OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 d hd8 a b c ha hb hc ha3 hno1 h1bc hb3 hbc hsum _ _ _ _ _
  rcases sort_three ha ha3 hno1 with ⟨a1, a2, a3, ha1, h12, h23, hasum, ha_eq⟩
  have hdisp : ∀ b' c' : Multiset ℕ,
      Branch d b' → Branch d c' → (1 ∈ b' ∨ 1 ∈ c') →
      3 ≤ b'.card → 3 ≤ c'.card → b'.card + c'.card = d - 1 →
      (b'.filter (2 ≤ ·)).card ≤ (c'.filter (2 ≤ ·)).card →
      ∃ x y z : Perm (Fin d),
        fullCycleType x = a ∧ fullCycleType y = b' ∧ fullCycleType z = c' ∧
        x * y * z = 1 ∧ Transitive x y z := by
    intro b' c' hb' hc' h1' hb'3 hc'3 hsum' hk
    have hKpos := filter_ge2_pos hb' hsum' hc'3
    by_cases hbr13 : a1 + a2 - 1 ≤ (b'.filter (2 ≤ ·)).card ∨
        (b'.filter (2 ≤ ·)).card = 1 ∨ (∀ y ∈ c', y ≤ 2)
    · exact h1 d a1 a2 a3 hd8 ha1 h12 h23 hasum a b' c' ha hb' hc' ha_eq h1' hb'3 hc'3 hsum' hk hbr13
    · push Not at hbr13
      rcases hbr13 with ⟨hKle, hKne1, y, hyc, hygt⟩
      exact h2 d a1 a2 a3 hd8 ha1 h12 h23 hasum a b' c' ha hb' hc' ha_eq h1' hb'3 hc'3 hsum' hk
        (by omega) (by omega) ⟨y, hyc, by omega⟩
  by_cases hk : (b.filter (2 ≤ ·)).card ≤ (c.filter (2 ≤ ·)).card
  · exact hdisp b c hb hc h1bc hb3 (le_trans hb3 hbc) hsum hk
  · exact realizable_swap_bc (hdisp c b hc hb h1bc.symm (le_trans hb3 hbc) hb3 (by omega) (by omega))

end OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H1_R1_H2_R1
