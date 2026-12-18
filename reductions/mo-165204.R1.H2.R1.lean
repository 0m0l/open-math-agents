import OMAReductions.R_mo_165204_R1

-- Reduction mo-165204.R1.H2.R1 of step mo-165204.R1.H2
-- Credit: @para1lel

/-!
# Classification-and-orbit reduction for non-3-transitive 2-transitive groups with an n-cycle

Target: `OMA.R_mo_165204_R1.H2`, every doubly transitive subgroup `G ≤ S_{m+3}` containing an
`(m+3)`-cycle and not 3-transitive has a `Stab01 G`-orbit on `{x | 2 ≤ x}` preserved by
`Norm01 G`.

We prove three parts unconditionally in this file:
1. **Sharply 2-transitive case (`sharply_two_transitive_case`):** if `Stab01 G = {1}` (the affine
   `AGL_1(p)` regime), Frobenius fixed-point counting shows that the fixed-point-free elements
   together with `1` form a characteristic subset `K` of cardinality `n = m + 3`, which must
   equal `⟨c⟩` for the `n`-cycle `c ∈ G`. Double transitivity then forces every nonzero power of
   `c` to be conjugate to `c`, so `n` is prime and every `ν ∈ Norm01 G` acts trivially on `⟨c⟩`,
   giving `ν = 1`.
2. **Unique-orbit-size invariance (`preserved_of_unique_orbit_card`):** every `ν ∈ Norm01 G`
   normalizes `Stab01 G` and hence sends each `Stab01 G`-orbit to a `Stab01 G`-orbit of the same
   cardinality; therefore any `Stab01 G`-orbit on `{x | 2 ≤ x}` whose cardinality is unique among
   all `Stab01 G`-orbits on `{x | 2 ≤ x}` is preserved by `Norm01 G`.
3. **Sporadic `PSL(2, 11)` degree-11 case (`paley_biplane_case`):** for any group permutation-
   isomorphic to the automorphism group of the Paley `(11, 5, 2)` biplane on `Fin 11`, explicit
   generators prove 2-transitivity and show that the two-point stabilizer has exactly two orbits
   on the remaining 9 points, `{3, 4, 7}` of size 3 and `{2, 5, 6, 8, 9, 10}` of size 6, yielding
   a unique-cardinality orbit.

The remaining work splits cleanly into two independent, genuinely substantive hypotheses:
* `H1`: The Feit (1973) / Jones (2002) classification of non-3-transitive, non-sharply-2-transitive
  2-transitive permutation groups containing an `n`-cycle (either the Paley biplane group
  `PSL(2, 11)` of degree 11, or a projective collineation group containing `PSL_d(q)` for `d ≥ 3`).
* `H2`: The projective two-point stabilizer orbit theorem in dimension `d ≥ 3` (completely
  self-contained linear algebra over finite fields: the line through `a, b` minus `{a, b}` has
  cardinality `q - 1`, strictly smaller than its complement of cardinality `(q^d - q^2)/(q - 1)`).
-/

namespace OMA.R_mo_165204_R1_H2_R1

open OMA.S_mo_165204 (DoublyTransitive IsNCycle Stab01 Norm01 orbitOf)

/-! ### Part 1: Normalizer action on `Stab01 G`-orbits and unique-cardinality invariance -/

private lemma perm_inv_apply_eq {α : Type*} {g : Equiv.Perm α} {a b : α} (h : g a = b) :
    g⁻¹ b = a := by
  rw [← h]
  exact g.symm_apply_apply a

private lemma fin_zero_ne_one {m : ℕ} : (0 : Fin (m + 3)) ≠ 1 := by
  intro h
  have hv := congrArg Fin.val h
  change 0 = 1 at hv
  omega

private lemma card_filter_add_not {α : Type*} [DecidableEq α] (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  · rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_filter] at hx1 hx2
    exact hx2.2 hx1.2

private lemma norm01_conj_mem_stab01 {n : ℕ} [NeZero n] {G : Subgroup (Equiv.Perm (Fin n))}
    {ν g : Equiv.Perm (Fin n)} (hν : ν ∈ Norm01 G) (hg : g ∈ Stab01 G) :
    ν * g * ν⁻¹ ∈ Stab01 G := by
  refine ⟨?_, ?_, ?_⟩
  · exact (Subgroup.mem_normalizer_iff.mp hν.1 g).mp hg.1
  · change ν (g (ν⁻¹ 0)) = 0
    rw [perm_inv_apply_eq hν.2.1, hg.2.1, hν.2.1]
  · change ν (g (ν⁻¹ 1)) = 1
    rw [perm_inv_apply_eq hν.2.2, hg.2.2, hν.2.2]

private lemma norm01_inv_mem {n : ℕ} [NeZero n] {G : Subgroup (Equiv.Perm (Fin n))}
    {ν : Equiv.Perm (Fin n)} (hν : ν ∈ Norm01 G) : ν⁻¹ ∈ Norm01 G := by
  refine ⟨inv_mem hν.1, perm_inv_apply_eq hν.2.1, perm_inv_apply_eq hν.2.2⟩

private lemma norm01_image_orbitOf {n : ℕ} [NeZero n] {G : Subgroup (Equiv.Perm (Fin n))}
    {ν : Equiv.Perm (Fin n)} (hν : ν ∈ Norm01 G) (x : Fin n) :
    ν '' orbitOf (Stab01 G) x = orbitOf (Stab01 G) (ν x) := by
  ext y
  constructor
  · rintro ⟨z, ⟨g, hg, rfl⟩, rfl⟩
    refine ⟨ν * g * ν⁻¹, norm01_conj_mem_stab01 hν hg, ?_⟩
    simp [Equiv.Perm.mul_apply]
  · rintro ⟨h, hh, rfl⟩
    refine ⟨(ν⁻¹ * h * ν) x, ⟨ν⁻¹ * h * ν, ?_, rfl⟩, ?_⟩
    · simpa using norm01_conj_mem_stab01 (norm01_inv_mem hν) hh
    · simp [Equiv.Perm.mul_apply]

private lemma orbitOf_eq_of_mem {n : ℕ} [NeZero n] {G : Subgroup (Equiv.Perm (Fin n))}
    {x y : Fin n} (hy : y ∈ orbitOf (Stab01 G) x) :
    orbitOf (Stab01 G) y = orbitOf (Stab01 G) x := by
  obtain ⟨g, ⟨hgG, hg0, hg1⟩, rfl⟩ := hy
  ext z
  constructor
  · rintro ⟨h, ⟨hhG, hh0, hh1⟩, rfl⟩
    exact ⟨h * g, ⟨mul_mem hhG hgG, by simp [Equiv.Perm.mul_apply, hg0, hh0],
      by simp [Equiv.Perm.mul_apply, hg1, hh1]⟩, rfl⟩
  · rintro ⟨h, ⟨hhG, hh0, hh1⟩, rfl⟩
    have hg0' : g⁻¹ 0 = 0 := perm_inv_apply_eq hg0
    have hg1' : g⁻¹ 1 = 1 := perm_inv_apply_eq hg1
    refine ⟨h * g⁻¹, ⟨mul_mem hhG (inv_mem hgG), ?_, ?_⟩, ?_⟩
    · change h (g⁻¹ 0) = 0; rw [hg0', hh0]
    · change h (g⁻¹ 1) = 1; rw [hg1', hh1]
    · simp [Equiv.Perm.mul_apply]

private lemma two_le_iff_ne_zero_one {m : ℕ} (x : Fin (m + 3)) :
    (2 : Fin (m + 3)) ≤ x ↔ x ≠ 0 ∧ x ≠ 1 := by
  have h2 : ((2 : Fin (m + 3)) : ℕ) = 2 := by
    change (2 % (m + 3)) = 2
    exact Nat.mod_eq_of_lt (by omega)
  constructor
  · intro h
    have hv : 2 ≤ x.val := by
      change ((2 : Fin (m + 3)) : ℕ) ≤ x.val at h
      omega
    exact ⟨fun h0 => by subst h0; change (0 : ℕ) ≥ 2 at hv; omega,
      fun h1 => by subst h1; change (1 : ℕ) ≥ 2 at hv; omega⟩
  · rintro ⟨h0, h1⟩
    have hv0 : x.val ≠ 0 := fun h => h0 (Fin.ext h)
    have hv1 : x.val ≠ 1 := fun h => h1 (Fin.ext h)
    change ((2 : Fin (m + 3)) : ℕ) ≤ x.val
    omega

private lemma preserved_of_unique_orbit_card {m : ℕ} {G : Subgroup (Equiv.Perm (Fin (m + 3)))}
    {x : Fin (m + 3)} (hx : (2 : Fin (m + 3)) ≤ x)
    (huniq : ∀ y : Fin (m + 3), (2 : Fin (m + 3)) ≤ y →
      (orbitOf (Stab01 G) y).ncard = (orbitOf (Stab01 G) x).ncard →
      y ∈ orbitOf (Stab01 G) x) :
    ∀ ν ∈ Norm01 G, ν '' orbitOf (Stab01 G) x = orbitOf (Stab01 G) x := by
  intro ν hν
  rw [norm01_image_orbitOf hν]
  have hx01 := (two_le_iff_ne_zero_one x).mp hx
  have hνx : (2 : Fin (m + 3)) ≤ ν x := by
    rw [two_le_iff_ne_zero_one]
    exact ⟨fun h => hx01.1 (ν.injective (h.trans hν.2.1.symm)),
      fun h => hx01.2 (ν.injective (h.trans hν.2.2.symm))⟩
  have hcard : (orbitOf (Stab01 G) (ν x)).ncard = (orbitOf (Stab01 G) x).ncard := by
    rw [← norm01_image_orbitOf hν, Set.ncard_image_of_injective _ ν.injective]
  exact orbitOf_eq_of_mem (huniq (ν x) hνx hcard)

/-! ### Part 2: Unconditional proof of the sharply 2-transitive case (`Stab01 G = {1}`) -/

private lemma ncycle_orderOf {n : ℕ} {c : Equiv.Perm (Fin n)} (hc : IsNCycle c) :
    orderOf c = n := by
  rw [hc.1.orderOf]
  have hsupp : c.support = Finset.univ := by
    ext x
    simp [Equiv.Perm.mem_support, hc.2 x]
  rw [hsupp, Finset.card_univ, Fintype.card_fin]

private lemma ncycle_pow_fixed_eq_one {n : ℕ} {c : Equiv.Perm (Fin n)} (hc : IsNCycle c)
    {k : ℕ} {x : Fin n} (hfix : (c ^ k) x = x) : c ^ k = 1 := by
  apply Equiv.ext
  intro y
  have hsc : c.SameCycle x y := hc.1.sameCycle (hc.2 x) (hc.2 y)
  obtain ⟨j, -, -, rfl⟩ := hsc.exists_pow_eq c
  have hcomm : (c ^ k) * (c ^ j) = (c ^ j) * (c ^ k) := by
    rw [← pow_add, ← pow_add, add_comm]
  calc (c ^ k) ((c ^ j) x) = ((c ^ k) * (c ^ j)) x := rfl
    _ = ((c ^ j) * (c ^ k)) x := by rw [hcomm]
    _ = (c ^ j) ((c ^ k) x) := rfl
    _ = (c ^ j) x := by rw [hfix]
    _ = (1 : Equiv.Perm (Fin n)) ((c ^ j) x) := rfl

private lemma ncycle_pow_no_fix {n : ℕ} {c : Equiv.Perm (Fin n)} (hc : IsNCycle c)
    {k : ℕ} (hk0 : 0 < k) (hkn : k < n) (x : Fin n) : (c ^ k) x ≠ x := by
  intro hfix
  have h1 : c ^ k = 1 := ncycle_pow_fixed_eq_one hc hfix
  have hdvd : orderOf c ∣ k := orderOf_dvd_of_pow_eq_one h1
  rw [ncycle_orderOf hc] at hdvd
  have hle : n ≤ k := Nat.le_of_dvd hk0 hdvd
  omega

private lemma ncycle_pow_eval_inj {n : ℕ} {c : Equiv.Perm (Fin n)} (hc : IsNCycle c)
    (x : Fin n) {i j : ℕ} (hi : i < n) (hj : j < n) (heq : (c ^ i) x = (c ^ j) x) :
    i = j := by
  wlog hle : j ≤ i generalizing i j
  · exact (this hj hi heq.symm (by omega)).symm
  by_contra hne
  have hpos : 0 < i - j := by omega
  have hlt : i - j < n := by omega
  have hfix : (c ^ (i - j)) ((c ^ j) x) = (c ^ j) x := by
    calc (c ^ (i - j)) ((c ^ j) x) = ((c ^ (i - j)) * (c ^ j)) x := rfl
      _ = (c ^ (i - j + j)) x := by rw [← pow_add]
      _ = (c ^ i) x := by rw [Nat.sub_add_cancel hle]
      _ = (c ^ j) x := heq
  exact ncycle_pow_no_fix hc hpos hlt ((c ^ j) x) hfix

private lemma sharply_two_transitive_two_fix {m : ℕ} {G : Subgroup (Equiv.Perm (Fin (m + 3)))}
    (h2 : DoublyTransitive G) (hsharp : ∀ g ∈ Stab01 G, g = 1)
    {g : Equiv.Perm (Fin (m + 3))} (hg : g ∈ G) {a b : Fin (m + 3)} (hab : a ≠ b)
    (ha : g a = a) (hb : g b = b) : g = 1 := by
  obtain ⟨h, hh, hh0, hh1⟩ := h2 0 1 a b fin_zero_ne_one hab
  have hconj : h⁻¹ * g * h ∈ Stab01 G := by
    refine ⟨mul_mem (mul_mem (inv_mem hh) hg) hh, ?_, ?_⟩
    · change h⁻¹ (g (h 0)) = 0
      rw [hh0, ha, perm_inv_apply_eq hh0]
    · change h⁻¹ (g (h 1)) = 1
      rw [hh1, hb, perm_inv_apply_eq hh1]
  have h1 : h⁻¹ * g * h = 1 := hsharp _ hconj
  calc g = h * (h⁻¹ * g * h) * h⁻¹ := by group
    _ = h * 1 * h⁻¹ := by rw [h1]
    _ = 1 := by group

private lemma sharply_two_transitive_card_G {m : ℕ} {G : Subgroup (Equiv.Perm (Fin (m + 3)))}
    [Fintype G] (h2 : DoublyTransitive G) (hsharp : ∀ g ∈ Stab01 G, g = 1) :
    Fintype.card G = (m + 3) * (m + 2) := by
  classical
  let T : Finset (Fin (m + 3) × Fin (m + 3)) := Finset.univ.filter (fun p => p.1 ≠ p.2)
  have hcardT : T.card = (m + 3) * (m + 2) := by
    have hdiag : (Finset.univ.filter (fun p : Fin (m + 3) × Fin (m + 3) => p.1 = p.2)).card =
        m + 3 := by
      have heq : Finset.univ.filter (fun p : Fin (m + 3) × Fin (m + 3) => p.1 = p.2) =
          Finset.univ.image (fun x : Fin (m + 3) => (x, x)) := by
        ext ⟨a, b⟩; simp [eq_comm]
      rw [heq, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
        Finset.card_univ, Fintype.card_fin]
    have htot := card_filter_add_not (Finset.univ : Finset (Fin (m + 3) × Fin (m + 3)))
      (fun p => p.1 = p.2)
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, hdiag] at htot
    have hT_eq : T = Finset.univ.filter (fun p : Fin (m + 3) × Fin (m + 3) => ¬ p.1 = p.2) := by
      ext p; simp [T]
    rw [hT_eq]
    have hmul : (m + 3) * (m + 3) = (m + 3) + (m + 3) * (m + 2) := by ring
    omega
  have hbij : Fintype.card G = T.card := by
    rw [← Fintype.card_coe T]
    refine Fintype.card_of_bijective (f := fun g : G => (⟨(g.1 0, g.1 1), ?_⟩ : T)) ⟨?_, ?_⟩
    · simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
      intro heq
      exact fin_zero_ne_one (g.1.injective heq)
    · intro g₁ g₂ h
      have h0 : g₁.1 0 = g₂.1 0 := congrArg (fun p : T => p.1.1) h
      have h1 : g₁.1 1 = g₂.1 1 := congrArg (fun p : T => p.1.2) h
      have hmem : g₂.1⁻¹ * g₁.1 ∈ Stab01 G := by
        refine ⟨mul_mem (inv_mem g₂.2) g₁.2, ?_, ?_⟩
        · change g₂.1⁻¹ (g₁.1 0) = 0; rw [h0, perm_inv_apply_eq rfl]
        · change g₂.1⁻¹ (g₁.1 1) = 1; rw [h1, perm_inv_apply_eq rfl]
      have hinv := hsharp _ hmem
      apply Subtype.ext
      calc g₁.1 = g₂.1 * (g₂.1⁻¹ * g₁.1) := by group
        _ = g₂.1 * 1 := by rw [hinv]
        _ = g₂.1 := mul_one _
    · rintro ⟨⟨a, b⟩, hab⟩
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hab
      obtain ⟨g, hg, hg0, hg1⟩ := h2 0 1 a b fin_zero_ne_one hab
      exact ⟨⟨g, hg⟩, Subtype.ext (Prod.ext hg0 hg1)⟩
  rw [hbij, hcardT]

private lemma sharply_two_transitive_card_stab_ne_one {m : ℕ}
    {G : Subgroup (Equiv.Perm (Fin (m + 3)))} [Fintype G]
    (h2 : DoublyTransitive G) (hsharp : ∀ g ∈ Stab01 G, g = 1) (x : Fin (m + 3)) :
    (Finset.univ.filter (fun g : G => g.1 ≠ 1 ∧ g.1 x = x)).card = m + 1 := by
  classical
  obtain ⟨y, hyx⟩ : ∃ y : Fin (m + 3), y ≠ x := by
    by_cases h : x = 0
    · exact ⟨1, by rw [h]; exact fin_zero_ne_one.symm⟩
    · exact ⟨0, Ne.symm h⟩
  let S : Finset G := Finset.univ.filter (fun g : G => g.1 x = x)
  let U : Finset (Fin (m + 3)) := Finset.univ.erase x
  have hcardS : S.card = m + 2 := by
    have hcardU : U.card = m + 2 := by
      simp [U, Finset.card_erase_of_mem (Finset.mem_univ x)]
    have hbij : S.card = U.card := by
      refine Finset.card_bij (fun g _ => g.1 y) ?_ ?_ ?_
      · intro g hg
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hg
        simp only [U, Finset.mem_erase, Finset.mem_univ, and_true]
        intro hgy
        exact hyx (g.1.injective (hgy.trans hg.symm))
      · intro g₁ hg₁ g₂ hg₂ heq
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hg₁ hg₂
        have h1 : g₂.1⁻¹ * g₁.1 = 1 :=
          sharply_two_transitive_two_fix h2 hsharp (mul_mem (inv_mem g₂.2) g₁.2)
            hyx.symm
            (by change g₂.1⁻¹ (g₁.1 x) = x; rw [hg₁, perm_inv_apply_eq hg₂])
            (by change g₂.1⁻¹ (g₁.1 y) = y; rw [heq, perm_inv_apply_eq rfl])
        apply Subtype.ext
        calc g₁.1 = g₂.1 * (g₂.1⁻¹ * g₁.1) := by group
          _ = g₂.1 := by rw [h1, mul_one]
      · intro z hz
        simp only [U, Finset.mem_erase, Finset.mem_univ, and_true] at hz
        obtain ⟨g, hg, hgx, hgy⟩ := h2 x y x z hyx.symm hz.symm
        exact ⟨⟨g, hg⟩, by simp [S, hgx], hgy⟩
    rw [hbij, hcardU]
  have h1mem : (1 : G) ∈ S := by simp [S]
  have hfilt : Finset.univ.filter (fun g : G => g.1 ≠ 1 ∧ g.1 x = x) = S.erase (1 : G) := by
    ext ⟨g, hg⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
      Subtype.ext_iff, OneMemClass.coe_one]
  rw [hfilt, Finset.card_erase_of_mem h1mem, hcardS]
  omega

private lemma sharply_two_transitive_kernel_eq_powers {m : ℕ}
    {G : Subgroup (Equiv.Perm (Fin (m + 3)))}
    (h2 : DoublyTransitive G) {c : Equiv.Perm (Fin (m + 3))} (hcG : c ∈ G) (hc : IsNCycle c)
    (hsharp : ∀ g ∈ Stab01 G, g = 1) :
    ∀ g ∈ G, (g = 1 ∨ ∀ x, g x ≠ x) → ∃ k < m + 3, g = c ^ k := by
  classical
  let K : Finset G := Finset.univ.filter (fun g : G => g.1 = 1 ∨ ∀ x, g.1 x ≠ x)
  let F : Finset G := Finset.univ.filter (fun g : G => g.1 ≠ 1 ∧ ∃ x, g.1 x = x)
  let Fx : Fin (m + 3) → Finset G := fun x => Finset.univ.filter (fun g : G => g.1 ≠ 1 ∧ g.1 x = x)
  have hF_eq : F = Finset.univ.biUnion Fx := by
    ext g
    simp [F, Fx]
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (m + 3)))) Fx := by
    intro x _ y _ hxy
    change Disjoint (Fx x) (Fx y)
    rw [Finset.disjoint_left]
    intro g hgx hgy
    simp only [Fx, Finset.mem_filter, Finset.mem_univ, true_and] at hgx hgy
    exact hgx.1 (sharply_two_transitive_two_fix h2 hsharp g.2 hxy hgx.2 hgy.2)
  have hcardF : F.card = (m + 3) * (m + 1) := by
    rw [hF_eq, Finset.card_biUnion hdisj]
    have : ∀ x : Fin (m + 3), (Fx x).card = m + 1 :=
      sharply_two_transitive_card_stab_ne_one h2 hsharp
    simp [this]
  have hcardK : K.card = m + 3 := by
    have hcompl : F = Finset.univ.filter (fun g : G => ¬ (g.1 = 1 ∨ ∀ x, g.1 x ≠ x)) := by
      ext g
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_forall, not_not]
    have hsum := card_filter_add_not (Finset.univ : Finset G)
      (fun g : G => g.1 = 1 ∨ ∀ x, g.1 x ≠ x)
    rw [← hcompl, Finset.card_univ, sharply_two_transitive_card_G h2 hsharp, hcardF] at hsum
    have hK_eq : K = Finset.univ.filter (fun g : G => g.1 = 1 ∨ ∀ x, g.1 x ≠ x) := rfl
    rw [← hK_eq] at hsum
    have hmul : (m + 3) * (m + 2) = (m + 3) + (m + 3) * (m + 1) := by ring
    omega
  let P : Finset G := (Finset.range (m + 3)).image (fun k => (⟨c ^ k, pow_mem hcG k⟩ : G))
  have hP_sub : P ⊆ K := by
    intro g hg
    simp only [P, Finset.mem_image, Finset.mem_range] at hg
    obtain ⟨k, hkm, rfl⟩ := hg
    simp only [K, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hk0 : k = 0
    · left; simp [hk0]
    · right; exact ncycle_pow_no_fix hc (Nat.pos_of_ne_zero hk0) hkm
  have hP_card : P.card = m + 3 := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj heq
    simp only [Finset.mem_coe, Finset.mem_range] at hi hj
    have hpow : c ^ i = c ^ j := congrArg Subtype.val heq
    exact ncycle_pow_eval_inj hc 0 hi hj (congrFun (congrArg DFunLike.coe hpow) 0)
  have hPK : P = K := Finset.eq_of_subset_of_card_le hP_sub (by rw [hcardK, hP_card])
  intro g hg hcond
  have hgK : (⟨g, hg⟩ : G) ∈ K := by simp [K, hcond]
  rw [← hPK] at hgK
  simp only [P, Finset.mem_image, Finset.mem_range] at hgK
  obtain ⟨k, hkm, hk⟩ := hgK
  exact ⟨k, hkm, (congrArg Subtype.val hk).symm⟩

private lemma conj_pow_eq {G : Type*} [Group G] (ν c : G) (t : ℕ) :
    ν * c ^ t * ν⁻¹ = (ν * c * ν⁻¹) ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, pow_succ, ← ih]
    group

private lemma sharply_two_transitive_case {m : ℕ} {G : Subgroup (Equiv.Perm (Fin (m + 3)))}
    (h2 : DoublyTransitive G) {c : Equiv.Perm (Fin (m + 3))} (hcG : c ∈ G) (hc : IsNCycle c)
    (hsharp : ∀ g ∈ Stab01 G, g = 1) :
    ∃ x : Fin (m + 3), (2 : Fin (m + 3)) ≤ x ∧
      ∀ ν ∈ Norm01 G, ν '' orbitOf (Stab01 G) x = orbitOf (Stab01 G) x := by
  have hker := sharply_two_transitive_kernel_eq_powers h2 hcG hc hsharp
  have hconj_pow : ∀ ν ∈ Subgroup.normalizer (G : Set (Equiv.Perm (Fin (m + 3)))),
      ∃ r < m + 3, ν * c * ν⁻¹ = c ^ r := by
    intro ν hν
    have hmem : ν * c * ν⁻¹ ∈ G := (Subgroup.mem_normalizer_iff.mp hν c).mp hcG
    apply hker _ hmem
    right
    intro x hx
    have hfix : c (ν⁻¹ x) = ν⁻¹ x := by
      have : ν (c (ν⁻¹ x)) = ν (ν⁻¹ x) := by
        simpa [Equiv.Perm.mul_apply] using hx
      exact ν.injective this
    exact hc.2 (ν⁻¹ x) hfix
  have hprime : (m + 3).Prime := by
    rw [Nat.prime_def_lt]
    refine ⟨by omega, ?_⟩
    intro d hdlt hdvd
    by_contra hd1
    have hd0 : 0 < d := Nat.pos_of_ne_zero fun h => by subst h; simp at hdvd
    have hcd0 : (c ^ d) 0 ≠ 0 := ncycle_pow_no_fix hc hd0 hdlt 0
    obtain ⟨g, hgG, hg0, hg1⟩ := h2 0 (c 0) 0 ((c ^ d) 0) (hc.2 0).symm hcd0.symm
    have hgN : g ∈ Subgroup.normalizer (G : Set (Equiv.Perm (Fin (m + 3)))) :=
      Subgroup.mem_normalizer_iff.mpr fun h =>
        ⟨fun hh => mul_mem (mul_mem hgG hh) (inv_mem hgG),
         fun hh => by simpa [mul_assoc] using mul_mem (mul_mem (inv_mem hgG) hh) hgG⟩
    obtain ⟨s, hslt, hgs⟩ := hconj_pow g hgN
    have hs0 : (c ^ s) 0 = (c ^ d) 0 := by
      calc (c ^ s) 0 = (g * c * g⁻¹) 0 := by rw [hgs]
        _ = g (c (g⁻¹ 0)) := rfl
        _ = g (c 0) := by rw [perm_inv_apply_eq hg0]
        _ = (c ^ d) 0 := hg1
    have hsd : s = d := ncycle_pow_eval_inj hc 0 hslt hdlt hs0
    rw [hsd] at hgs
    have hord : orderOf (c ^ d) = orderOf c := by
      rw [← hgs, orderOf_eq_orderOf_iff]
      intro t
      rw [← conj_pow_eq]
      constructor
      · intro h1
        calc c ^ t = g⁻¹ * (g * c ^ t * g⁻¹) * g := by group
          _ = g⁻¹ * 1 * g := by rw [h1]
          _ = 1 := by group
      · intro h1
        rw [h1]
        group
    rw [orderOf_pow' c hd0.ne', ncycle_orderOf hc, Nat.gcd_eq_right hdvd] at hord
    have hq : (m + 3) / d = m + 3 := hord
    have hmul : d * ((m + 3) / d) = m + 3 := Nat.mul_div_cancel' hdvd
    rw [hq] at hmul
    have hd_eq : d = 1 := by nlinarith
    exact hd1 hd_eq
  refine ⟨2, le_rfl, ?_⟩
  intro ν hν
  have hν_eq_one : ν = 1 := by
    obtain ⟨r, hrlt, hνc⟩ := hconj_pow ν hν.1
    have hpow_act : ∀ t : ℕ, ν ((c ^ t) 0) = (c ^ (r * t)) 0 := by
      intro t
      have hconj_t : ν * c ^ t * ν⁻¹ = c ^ (r * t) := by
        rw [conj_pow_eq, hνc, ← pow_mul]
      calc ν ((c ^ t) 0) = ν ((c ^ t) (ν⁻¹ 0)) := by rw [perm_inv_apply_eq hν.2.1]
        _ = (ν * c ^ t * ν⁻¹) 0 := rfl
        _ = (c ^ (r * t)) 0 := by rw [hconj_t]
    have hsc01 : c.SameCycle 0 1 := hc.1.sameCycle (hc.2 0) (hc.2 1)
    obtain ⟨k0, -, -, hk0⟩ := hsc01.exists_pow_eq c
    let k := k0 % (m + 3)
    have hklt : k < m + 3 := Nat.mod_lt k0 (by omega)
    have hk_eq : (c ^ k) 0 = 1 := by
      have hmod : c ^ k = c ^ k0 := by
        calc c ^ (k0 % (m + 3)) = c ^ (k0 % orderOf c) := by rw [ncycle_orderOf hc]
          _ = c ^ k0 := pow_mod_orderOf c k0
      rw [hmod, hk0]
    have hkpos : 0 < k := by
      by_contra h0
      have hk0' : k = 0 := by omega
      rw [hk0', pow_zero] at hk_eq
      exact fin_zero_ne_one hk_eq
    have hrk_eq : (c ^ (r * k)) 0 = (c ^ k) 0 := by
      rw [← hpow_act k, hk_eq, hν.2.2]
    have hr_pos : 0 < r := by
      by_contra hr0
      have hr0' : r = 0 := by omega
      rw [hr0', zero_mul, pow_zero] at hrk_eq
      exact fin_zero_ne_one (hrk_eq.trans hk_eq)
    have hrk_mod : (r * k) % (m + 3) = k := by
      apply ncycle_pow_eval_inj hc 0 (Nat.mod_lt _ (by omega)) hklt
      have hmod : c ^ ((r * k) % (m + 3)) = c ^ (r * k) := by
        calc c ^ ((r * k) % (m + 3)) = c ^ ((r * k) % orderOf c) := by rw [ncycle_orderOf hc]
          _ = c ^ (r * k) := pow_mod_orderOf c (r * k)
      rw [hmod, hrk_eq]
    have hdvd_sub : (m + 3) ∣ (r - 1) * k := by
      have h1 : r * k = (r - 1) * k + k := by
        cases r with
        | zero => omega
        | succ r' => simp [Nat.succ_mul]
      have hmod0 : ((r - 1) * k + k) % (m + 3) = k % (m + 3) := by
        rw [← h1, hrk_mod, Nat.mod_eq_of_lt hklt]
      have hcongr : (r - 1) * k + k ≡ 0 + k [MOD (m + 3)] := by
        simpa [Nat.ModEq] using hmod0
      have h0 : (r - 1) * k ≡ 0 [MOD (m + 3)] := Nat.ModEq.add_right_cancel' k hcongr
      exact Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using h0)
    have hr1 : r = 1 := by
      rcases hprime.dvd_mul.mp hdvd_sub with hd1 | hdk
      · by_contra hne
        have hpos : 0 < r - 1 := by omega
        have hle := Nat.le_of_dvd hpos hd1
        omega
      · have hle := Nat.le_of_dvd hkpos hdk
        omega
    apply Equiv.ext
    intro y
    have hsc0y : c.SameCycle 0 y := hc.1.sameCycle (hc.2 0) (hc.2 y)
    obtain ⟨t, -, -, rfl⟩ := hsc0y.exists_pow_eq c
    rw [hpow_act t, hr1, one_mul]
    rfl
  rw [hν_eq_one]
  simp

/-! ### Part 3: Unconditional proof of the sporadic `PSL(2, 11)` Paley biplane case -/

private def isPaleyQR (x : Fin 11) : Bool :=
  decide (x.val ∈ ({1, 3, 4, 5, 9} : Finset ℕ))

private def IsPaleyAut (h : Equiv.Perm (Fin 11)) : Prop :=
  ∀ k : Fin 11, ∃ j : Fin 11, ∀ x : Fin 11,
    (x - k).val ∈ ({1, 3, 4, 5, 9} : Finset ℕ) ↔
    (h x - j).val ∈ ({1, 3, 4, 5, 9} : Finset ℕ)

private def paleyAutSubgroup : Subgroup (Equiv.Perm (Fin 11)) where
  carrier := {h | IsPaleyAut h}
  mul_mem' := by
    intro a b ha hb k
    obtain ⟨j₁, hj₁⟩ := hb k
    obtain ⟨j₂, hj₂⟩ := ha j₁
    exact ⟨j₂, fun x => (hj₁ x).trans (hj₂ (b x))⟩
  one_mem' := fun k => ⟨k, fun _ => Iff.rfl⟩
  inv_mem' := by
    intro a ha k
    have hfin : ∃ j : Fin 11, ∀ x : Fin 11,
        (x - j).val ∈ ({1, 3, 4, 5, 9} : Finset ℕ) ↔
        (a x - k).val ∈ ({1, 3, 4, 5, 9} : Finset ℕ) := by
      have hmap : ∀ u : Fin 11, ∃ v : Fin 11, ∀ x : Fin 11,
          (x - u).val ∈ ({1, 3, 4, 5, 9} : Finset ℕ) ↔
          (a x - v).val ∈ ({1, 3, 4, 5, 9} : Finset ℕ) := ha
      choose f hf using hmap
      have hfinj : Function.Injective f := by
        intro u₁ u₂ heq
        have hiff : ∀ x : Fin 11,
            (x - u₁).val ∈ ({1, 3, 4, 5, 9} : Finset ℕ) ↔
            (x - u₂).val ∈ ({1, 3, 4, 5, 9} : Finset ℕ) := fun x =>
          (hf u₁ x).trans (by rw [heq]; exact (hf u₂ x).symm)
        have hdec : ∀ a b : Fin 11,
            (∀ x : Fin 11, isPaleyQR (x - a) = isPaleyQR (x - b)) → a = b := by decide
        apply hdec u₁ u₂
        intro x
        exact decide_eq_decide.mpr (hiff x)
      have hfsurj : Function.Surjective f := Finite.injective_iff_surjective.mp hfinj
      obtain ⟨j, rfl⟩ := hfsurj k
      exact ⟨j, hf j⟩
    obtain ⟨j, hj⟩ := hfin
    refine ⟨j, fun x => ?_⟩
    simpa using (hj (a⁻¹ x)).symm

private def paleyFunG2 : Fin 11 → Fin 11
  | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 5 | ⟨3, _⟩ => 3 | ⟨4, _⟩ => 7
  | ⟨5, _⟩ => 2 | ⟨6, _⟩ => 8 | ⟨7, _⟩ => 4 | ⟨8, _⟩ => 6 | ⟨9, _⟩ => 10
  | ⟨10, _⟩ => 9

private def paleyFunG3 : Fin 11 → Fin 11
  | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 9 | ⟨3, _⟩ => 4 | ⟨4, _⟩ => 7
  | ⟨5, _⟩ => 8 | ⟨6, _⟩ => 2 | ⟨7, _⟩ => 3 | ⟨8, _⟩ => 10 | ⟨9, _⟩ => 6
  | ⟨10, _⟩ => 5

private def paleyFunT : Fin 11 → Fin 11 := fun x => x + 1

private def paleyFunM3 : Fin 11 → Fin 11 := fun x => 3 * x

private def paleyFunS : Fin 11 → Fin 11
  | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 9 | ⟨3, _⟩ => 7 | ⟨4, _⟩ => 10
  | ⟨5, _⟩ => 3 | ⟨6, _⟩ => 6 | ⟨7, _⟩ => 5 | ⟨8, _⟩ => 4 | ⟨9, _⟩ => 1
  | ⟨10, _⟩ => 8

private lemma paleyFun_bij_check :
    Function.Bijective paleyFunG2 ∧ Function.Bijective paleyFunG3 ∧
    Function.Bijective paleyFunT ∧ Function.Bijective paleyFunM3 ∧
    Function.Bijective paleyFunS := by decide

private lemma paleyFun_aut_check :
    (∀ k : Fin 11, ∃ j : Fin 11, ∀ x : Fin 11, isPaleyQR (x - k) = isPaleyQR (paleyFunG2 x - j)) ∧
    (∀ k : Fin 11, ∃ j : Fin 11, ∀ x : Fin 11, isPaleyQR (x - k) = isPaleyQR (paleyFunG3 x - j)) ∧
    (∀ k : Fin 11, ∃ j : Fin 11, ∀ x : Fin 11, isPaleyQR (x - k) = isPaleyQR (paleyFunT x - j)) ∧
    (∀ k : Fin 11, ∃ j : Fin 11, ∀ x : Fin 11, isPaleyQR (x - k) = isPaleyQR (paleyFunM3 x - j)) ∧
    (∀ k : Fin 11, ∃ j : Fin 11, ∀ x : Fin 11, isPaleyQR (x - k) = isPaleyQR (paleyFunS x - j)) := by
  decide

private noncomputable def paleyG2 : Equiv.Perm (Fin 11) :=
  Equiv.ofBijective paleyFunG2 paleyFun_bij_check.1

private noncomputable def paleyG3 : Equiv.Perm (Fin 11) :=
  Equiv.ofBijective paleyFunG3 paleyFun_bij_check.2.1

private noncomputable def paleyT : Equiv.Perm (Fin 11) :=
  Equiv.ofBijective paleyFunT paleyFun_bij_check.2.2.1

private noncomputable def paleyM3 : Equiv.Perm (Fin 11) :=
  Equiv.ofBijective paleyFunM3 paleyFun_bij_check.2.2.2.1

private noncomputable def paleyS : Equiv.Perm (Fin 11) :=
  Equiv.ofBijective paleyFunS paleyFun_bij_check.2.2.2.2

private lemma isPaleyAut_of_check {f : Fin 11 → Fin 11} (hb : Function.Bijective f)
    (h : ∀ k : Fin 11, ∃ j : Fin 11, ∀ x : Fin 11, isPaleyQR (x - k) = isPaleyQR (f x - j)) :
    Equiv.ofBijective f hb ∈ paleyAutSubgroup := by
  intro k
  obtain ⟨j, hj⟩ := h k
  exact ⟨j, fun x => by simpa [isPaleyQR] using congrArg (· = true) (hj x)⟩

private lemma paleyAut_doublyTransitive : DoublyTransitive paleyAutSubgroup := by
  have hT : paleyT ∈ paleyAutSubgroup := isPaleyAut_of_check _ paleyFun_aut_check.2.2.1
  have hM3 : paleyM3 ∈ paleyAutSubgroup := isPaleyAut_of_check _ paleyFun_aut_check.2.2.2.1
  have hS : paleyS ∈ paleyAutSubgroup := isPaleyAut_of_check _ paleyFun_aut_check.2.2.2.2
  have hM3pow : ∀ k : ℕ, ∀ x : Fin 11, (paleyM3 ^ k) x = (3 : Fin 11) ^ k * x := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [pow_succ', Equiv.Perm.mul_apply, ih]
      change 3 * ((3 : Fin 11) ^ k * x) = (3 : Fin 11) ^ (k + 1) * x
      rw [pow_succ', mul_assoc]
  have hTpow : ∀ k : ℕ, ∀ x : Fin 11, (paleyT ^ k) x = x + Fin.ofNat 11 k := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [pow_succ', Equiv.Perm.mul_apply, ih]
      change (x + Fin.ofNat 11 k) + 1 = x + Fin.ofNat 11 (k + 1)
      apply Fin.ext
      simp only [Fin.val_add, Fin.val_ofNat, Fin.val_one]
      omega
  have h01_to : ∀ a b : Fin 11, a ≠ b → ∃ g ∈ paleyAutSubgroup, g 0 = a ∧ g 1 = b := by
    intro a b hab
    have hd : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
    have hpow : ∀ z : Fin 11, z ≠ 0 →
        ∃ r : Fin 5, (3 : Fin 11) ^ r.val * 1 = z ∨ (3 : Fin 11) ^ r.val * 2 = z := by decide
    obtain ⟨r, hr | hr⟩ := hpow (b - a) hd
    · refine ⟨paleyT ^ a.val * paleyM3 ^ r.val, mul_mem (pow_mem hT a.val) (pow_mem hM3 r.val),
        ?_, ?_⟩
      · rw [Equiv.Perm.mul_apply, hM3pow, mul_zero, hTpow, zero_add]
        exact Fin.ext (Nat.mod_eq_of_lt a.isLt)
      · rw [Equiv.Perm.mul_apply, hM3pow, hr, hTpow]
        have ha : Fin.ofNat 11 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
        rw [ha, sub_add_cancel]
    · refine ⟨paleyT ^ a.val * (paleyM3 ^ r.val * paleyS),
        mul_mem (pow_mem hT a.val) (mul_mem (pow_mem hM3 r.val) hS), ?_, ?_⟩
      · have hS0 : paleyS 0 = 0 := rfl
        rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hS0, hM3pow, mul_zero, hTpow, zero_add]
        exact Fin.ext (Nat.mod_eq_of_lt a.isLt)
      · have hS1 : paleyS 1 = 2 := rfl
        rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hS1, hM3pow, hr, hTpow]
        have ha : Fin.ofNat 11 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
        rw [ha, sub_add_cancel]
  intro a b c d hab hcd
  obtain ⟨g₁, hg₁, h10, h11⟩ := h01_to a b hab
  obtain ⟨g₂, hg₂, h20, h21⟩ := h01_to c d hcd
  refine ⟨g₂ * g₁⁻¹, mul_mem hg₂ (inv_mem hg₁), ?_, ?_⟩
  · change g₂ (g₁⁻¹ a) = c
    rw [perm_inv_apply_eq h10, h20]
  · change g₂ (g₁⁻¹ b) = d
    rw [perm_inv_apply_eq h11, h21]

private lemma paleyAut_stab01_orbits :
    orbitOf (Stab01 paleyAutSubgroup) 3 = ({3, 4, 7} : Set (Fin 11)) ∧
    ∀ y : Fin 11, (2 : Fin 11) ≤ y → y ∉ ({3, 4, 7} : Set (Fin 11)) →
      orbitOf (Stab01 paleyAutSubgroup) y = ({2, 5, 6, 8, 9, 10} : Set (Fin 11)) := by
  have hG2 : paleyG2 ∈ Stab01 paleyAutSubgroup :=
    ⟨isPaleyAut_of_check _ paleyFun_aut_check.1, rfl, rfl⟩
  have hG3 : paleyG3 ∈ Stab01 paleyAutSubgroup :=
    ⟨isPaleyAut_of_check _ paleyFun_aut_check.2.1, rfl, rfl⟩
  have hmem_pres : ∀ g ∈ Stab01 paleyAutSubgroup, ∀ x : Fin 11,
      x ∈ ({3, 4, 7} : Set (Fin 11)) → g x ∈ ({3, 4, 7} : Set (Fin 11)) := by
    intro g ⟨hg, hg0, hg1⟩ x hx
    have hblk : ∀ k : Fin 11,
        (0 - k).val ∈ ({1, 3, 4, 5, 9} : Finset ℕ) ∧ (1 - k).val ∈ ({1, 3, 4, 5, 9} : Finset ℕ) ↔
        k = 7 ∨ k = 8 := by decide
    have hcompl : ∀ z : Fin 11, z ∈ ({3, 4, 7} : Set (Fin 11)) ↔
        ¬ ((z - 7).val ∈ ({1, 3, 4, 5, 9} : Finset ℕ) ∨
           (z - 8).val ∈ ({1, 3, 4, 5, 9} : Finset ℕ)) := by decide
    rw [hcompl] at hx ⊢
    intro hbad
    have hmap : ∀ k : Fin 11, (k = 7 ∨ k = 8) → ∃ j : Fin 11, (j = 7 ∨ j = 8) ∧
        ∀ u : Fin 11, (u - k).val ∈ ({1, 3, 4, 5, 9} : Finset ℕ) ↔
          (g u - j).val ∈ ({1, 3, 4, 5, 9} : Finset ℕ) := by
      intro k hk
      obtain ⟨j, hj⟩ := hg k
      refine ⟨j, ?_, hj⟩
      rw [← hblk] at hk ⊢
      exact ⟨by simpa [hg0] using (hj 0).mp hk.1, by simpa [hg1] using (hj 1).mp hk.2⟩
    obtain ⟨j₁, hj₁, hf₁⟩ := hmap 7 (Or.inl rfl)
    obtain ⟨j₂, hj₂, hf₂⟩ := hmap 8 (Or.inr rfl)
    have hneq : j₁ ≠ j₂ := by
      intro heq
      have h2iff : ((2 : Fin 11) - 7).val ∈ ({1, 3, 4, 5, 9} : Finset ℕ) ↔
          ((2 : Fin 11) - 8).val ∈ ({1, 3, 4, 5, 9} : Finset ℕ) :=
        (hf₁ 2).trans (by rw [heq]; exact (hf₂ 2).symm)
      exact absurd h2iff (by decide)
    rcases hbad with h7 | h8
    · rcases hj₁ with rfl | rfl
      · exact hx (Or.inl ((hf₁ x).mpr h7))
      · rcases hj₂ with rfl | rfl
        · exact hx (Or.inr ((hf₂ x).mpr h7))
        · exact hneq rfl
    · rcases hj₁ with rfl | rfl
      · rcases hj₂ with rfl | rfl
        · exact hneq rfl
        · exact hx (Or.inr ((hf₂ x).mpr h8))
      · exact hx (Or.inl ((hf₁ x).mpr h8))
  have hinv_pres : ∀ g ∈ Stab01 paleyAutSubgroup, ∀ x : Fin 11,
      x ∉ ({3, 4, 7} : Set (Fin 11)) → g x ∉ ({3, 4, 7} : Set (Fin 11)) := by
    intro g hg x hx hgx
    have hgi : g⁻¹ ∈ Stab01 paleyAutSubgroup :=
      ⟨inv_mem hg.1, perm_inv_apply_eq hg.2.1, perm_inv_apply_eq hg.2.2⟩
    have := hmem_pres g⁻¹ hgi (g x) hgx
    simp at this
    exact hx this
  have hStab_mul : ∀ a ∈ Stab01 paleyAutSubgroup, ∀ b ∈ Stab01 paleyAutSubgroup,
      a * b ∈ Stab01 paleyAutSubgroup := fun a ha b hb =>
    ⟨mul_mem ha.1 hb.1, by simp [Equiv.Perm.mul_apply, ha.2.1, hb.2.1],
      by simp [Equiv.Perm.mul_apply, ha.2.2, hb.2.2]⟩
  have hStab_one : (1 : Equiv.Perm (Fin 11)) ∈ Stab01 paleyAutSubgroup :=
    ⟨one_mem _, rfl, rfl⟩
  have horb3 : orbitOf (Stab01 paleyAutSubgroup) 3 = ({3, 4, 7} : Set (Fin 11)) := by
    ext y
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact hmem_pres g hg 3 (by simp)
    · intro hy
      rcases hy with rfl | rfl | rfl
      · exact ⟨1, hStab_one, rfl⟩
      · exact ⟨paleyG3, hG3, rfl⟩
      · exact ⟨paleyG3 * paleyG3, hStab_mul _ hG3 _ hG3, rfl⟩
  have horb2 : orbitOf (Stab01 paleyAutSubgroup) 2 = ({2, 5, 6, 8, 9, 10} : Set (Fin 11)) := by
    ext y
    constructor
    · rintro ⟨g, hg, rfl⟩
      have hnot : g 2 ∉ ({3, 4, 7} : Set (Fin 11)) := hinv_pres g hg 2 (by decide)
      have h0 : g 2 ≠ 0 := fun h => (by decide : (2 : Fin 11) ≠ 0) (g.injective (h.trans hg.2.1.symm))
      have h1 : g 2 ≠ 1 := fun h => (by decide : (2 : Fin 11) ≠ 1) (g.injective (h.trans hg.2.2.symm))
      have hdec : ∀ z : Fin 11, z ≠ 0 → z ≠ 1 → z ∉ ({3, 4, 7} : Set (Fin 11)) →
          z ∈ ({2, 5, 6, 8, 9, 10} : Set (Fin 11)) := by decide
      exact hdec (g 2) h0 h1 hnot
    · intro hy
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨1, hStab_one, rfl⟩
      · exact ⟨paleyG2, hG2, rfl⟩
      · exact ⟨paleyG3 * paleyG3, hStab_mul _ hG3 _ hG3, rfl⟩
      · exact ⟨paleyG3 * paleyG2, hStab_mul _ hG3 _ hG2, rfl⟩
      · exact ⟨paleyG3, hG3, rfl⟩
      · exact ⟨paleyG3 * (paleyG3 * paleyG2), hStab_mul _ hG3 _ (hStab_mul _ hG3 _ hG2), rfl⟩
  refine ⟨horb3, ?_⟩
  intro y hy2 hynot
  have hy26 : y ∈ ({2, 5, 6, 8, 9, 10} : Set (Fin 11)) := by
    have h01 := (two_le_iff_ne_zero_one y).mp hy2
    have hdec : ∀ z : Fin 11, z ≠ 0 → z ≠ 1 → z ∉ ({3, 4, 7} : Set (Fin 11)) →
        z ∈ ({2, 5, 6, 8, 9, 10} : Set (Fin 11)) := by decide
    exact hdec y h01.1 h01.2 hynot
  rw [← horb2] at hy26 ⊢
  exact orbitOf_eq_of_mem hy26

private lemma paley_biplane_case {m : ℕ} {G : Subgroup (Equiv.Perm (Fin (m + 3)))}
    (e : Fin (m + 3) ≃ Fin 11)
    (he : ∀ g : Equiv.Perm (Fin (m + 3)), g ∈ G ↔
      ∀ k : Fin 11, ∃ j : Fin 11, ∀ x : Fin 11,
        (x - k).val ∈ ({1, 3, 4, 5, 9} : Finset ℕ) ↔
        (e (g (e.symm x)) - j).val ∈ ({1, 3, 4, 5, 9} : Finset ℕ)) :
    ∃ x : Fin (m + 3), (2 : Fin (m + 3)) ≤ x ∧
      ∀ ν ∈ Norm01 G, ν '' orbitOf (Stab01 G) x = orbitOf (Stab01 G) x := by
  have he01 : e 0 ≠ e 1 := fun h => fin_zero_ne_one (e.injective h)
  obtain ⟨τ, hτ, hτ0, hτ1⟩ := paleyAut_doublyTransitive (e 0) (e 1) 0 1 he01 (by decide)
  let e' : Fin (m + 3) ≃ Fin 11 := e.trans τ
  have he'0 : e' 0 = 0 := hτ0
  have he'1 : e' 1 = 1 := hτ1
  have hconj : ∀ g : Equiv.Perm (Fin (m + 3)),
      g ∈ G ↔ Equiv.permCongr e' g ∈ paleyAutSubgroup := by
    intro g
    have hstep : Equiv.permCongr e' g = τ * Equiv.permCongr e g * τ⁻¹ := by
      apply Equiv.ext
      intro z
      simp [e', Equiv.permCongr_apply, Equiv.Perm.mul_apply]
    rw [hstep, show (τ * Equiv.permCongr e g * τ⁻¹ ∈ paleyAutSubgroup) ↔
      Equiv.permCongr e g ∈ paleyAutSubgroup from
      ⟨fun h => by simpa [mul_assoc] using mul_mem (mul_mem (inv_mem hτ) h) hτ,
       fun h => mul_mem (mul_mem hτ h) (inv_mem hτ)⟩]
    exact he g
  have horb_map : ∀ u : Fin (m + 3),
      e' '' orbitOf (Stab01 G) u = orbitOf (Stab01 paleyAutSubgroup) (e' u) := by
    intro u
    ext z
    constructor
    · rintro ⟨y, ⟨g, ⟨hgG, hg0, hg1⟩, rfl⟩, rfl⟩
      refine ⟨Equiv.permCongr e' g, ⟨(hconj g).mp hgG, ?_, ?_⟩, ?_⟩
      · rw [Equiv.permCongr_apply, ← he'0, e'.symm_apply_apply, hg0]
      · rw [Equiv.permCongr_apply, ← he'1, e'.symm_apply_apply, hg1]
      · rw [Equiv.permCongr_apply, e'.symm_apply_apply]
    · rintro ⟨h, ⟨hhP, hh0, hh1⟩, rfl⟩
      let g : Equiv.Perm (Fin (m + 3)) := Equiv.permCongr e'.symm h
      have hcg : Equiv.permCongr e' g = h := by
        apply Equiv.ext
        intro w
        simp [g, Equiv.permCongr_apply]
      refine ⟨g u, ⟨g, ⟨(hconj g).mpr (by rw [hcg]; exact hhP), ?_, ?_⟩, rfl⟩, ?_⟩
      · simp [g, Equiv.permCongr_apply, he'0, hh0, Equiv.symm_apply_eq]
      · simp [g, Equiv.permCongr_apply, he'1, hh1, Equiv.symm_apply_eq]
      · simp [g, Equiv.permCongr_apply]
  let x : Fin (m + 3) := e'.symm 3
  have hx2 : (2 : Fin (m + 3)) ≤ x := by
    rw [two_le_iff_ne_zero_one]
    exact ⟨fun h => (by decide : (3 : Fin 11) ≠ 0) (by rw [← he'0, ← h]; simp [x]),
      fun h => (by decide : (3 : Fin 11) ≠ 1) (by rw [← he'1, ← h]; simp [x])⟩
  refine ⟨x, hx2, preserved_of_unique_orbit_card hx2 ?_⟩
  intro y hy2 hcard
  have hy01 := (two_le_iff_ne_zero_one y).mp hy2
  have hey2 : (2 : Fin 11) ≤ e' y := by
    rw [two_le_iff_ne_zero_one]
    exact ⟨fun h => hy01.1 (e'.injective (h.trans he'0.symm)),
      fun h => hy01.2 (e'.injective (h.trans he'1.symm))⟩
  have hnc_x : (orbitOf (Stab01 G) x).ncard = 3 := by
    rw [← Set.ncard_image_of_injective _ e'.injective, horb_map x]
    simp only [x, Equiv.apply_symm_apply, paleyAut_stab01_orbits.1]
    have : ({3, 4, 7} : Set (Fin 11)) = ↑({3, 4, 7} : Finset (Fin 11)) := by ext; simp
    rw [this, Set.ncard_coe_finset]
    decide
  by_cases hmem3 : e' y ∈ ({3, 4, 7} : Set (Fin 11))
  · have hmem_img : e' y ∈ e' '' orbitOf (Stab01 G) x := by
      rw [horb_map x]
      simpa [x, paleyAut_stab01_orbits.1] using hmem3
    obtain ⟨w, hw, hew⟩ := hmem_img
    rwa [e'.injective hew] at hw
  · exfalso
    have hnc_y : (orbitOf (Stab01 G) y).ncard = 6 := by
      rw [← Set.ncard_image_of_injective _ e'.injective, horb_map y,
        paleyAut_stab01_orbits.2 (e' y) hey2 hmem3]
      have : ({2, 5, 6, 8, 9, 10} : Set (Fin 11)) = ↑({2, 5, 6, 8, 9, 10} : Finset (Fin 11)) := by
        ext; simp
      rw [this, Set.ncard_coe_finset]
      decide
    omega

private def conjSubgroup {α β : Type*} (e : α ≃ β) (G : Subgroup (Equiv.Perm α)) :
    Subgroup (Equiv.Perm β) where
  carrier := {h | Equiv.permCongr e.symm h ∈ G}
  mul_mem' := by
    intro a b ha hb
    have hmul : Equiv.permCongr e.symm (a * b) =
        Equiv.permCongr e.symm a * Equiv.permCongr e.symm b := by
      apply Equiv.ext
      intro z
      simp [Equiv.permCongr_apply, Equiv.Perm.mul_apply]
    change Equiv.permCongr e.symm (a * b) ∈ G
    rw [hmul]
    exact mul_mem ha hb
  one_mem' := by
    have hone : Equiv.permCongr e.symm (1 : Equiv.Perm β) = 1 := by
      apply Equiv.ext
      intro z
      simp [Equiv.permCongr_apply]
    change Equiv.permCongr e.symm 1 ∈ G
    rw [hone]
    exact one_mem G
  inv_mem' := by
    intro a ha
    have hinv : Equiv.permCongr e.symm a⁻¹ = (Equiv.permCongr e.symm a)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      apply Equiv.ext
      intro z
      simp [Equiv.permCongr_apply, Equiv.Perm.mul_apply]
    change Equiv.permCongr e.symm a⁻¹ ∈ G
    rw [hinv]
    exact inv_mem ha

/-! ### Part 4: Reduction hypotheses and assembly -/

/-- Feit-Jones classification for non-3-transitive, non-sharply-2-transitive 2-transitive
permutation groups containing an `n`-cycle: every such group is permutation-isomorphic either to
the Paley biplane automorphism group `PSL(2, 11)` of degree `11`, or to a projective collineation
group containing `PSL_d(q)` acting on `PG(d - 1, q)` with `d ≥ 3`. -/
def H1 : Prop :=
  ∀ (m : ℕ) (G : Subgroup (Equiv.Perm (Fin (m + 3)))),
    DoublyTransitive G → (∃ g ∈ G, IsNCycle g) →
    ¬ (∀ a b c d e f : Fin (m + 3),
      a ≠ b → a ≠ c → b ≠ c → d ≠ e → d ≠ f → e ≠ f →
      ∃ g ∈ G, g a = d ∧ g b = e ∧ g c = f) →
    (∃ g ∈ Stab01 G, g ≠ 1) →
    (∃ e : Fin (m + 3) ≃ Fin 11,
      ∀ g : Equiv.Perm (Fin (m + 3)), g ∈ G ↔
        ∀ k : Fin 11, ∃ j : Fin 11, ∀ x : Fin 11,
          (x - k).val ∈ ({1, 3, 4, 5, 9} : Finset ℕ) ↔
          (e (g (e.symm x)) - j).val ∈ ({1, 3, 4, 5, 9} : Finset ℕ)) ∨
    (∃ (p r d : ℕ) (_ : Fact p.Prime), 0 < r ∧ 3 ≤ d ∧
      ∃ e : Fin (m + 3) ≃ Projectivization (GaloisField p r) (Fin d → GaloisField p r),
        (∀ A : Matrix.SpecialLinearGroup (Fin d) (GaloisField p r),
          ∃ g ∈ G, ∀ x : Projectivization (GaloisField p r) (Fin d → GaloisField p r),
            (e (g (e.symm x))).rep ∈ Submodule.span (GaloisField p r) {A.1.mulVec x.rep}) ∧
        (∀ g ∈ G, ∀ x y z : Projectivization (GaloisField p r) (Fin d → GaloisField p r),
          z.rep ∈ Submodule.span (GaloisField p r) ({x.rep, y.rep} : Set (Fin d → GaloisField p r)) →
          (e (g (e.symm z))).rep ∈ Submodule.span (GaloisField p r)
            ({(e (g (e.symm x))).rep, (e (g (e.symm y))).rep} :
              Set (Fin d → GaloisField p r))))

/-- Projective two-point stabilizer orbit theorem in dimension `d ≥ 3`: for any subgroup `H` of
projective collineations of `PG(d - 1, q)` containing the action of `SL_d(q)` and any two distinct
points `a ≠ b`, the two-point stabilizer `H_{a,b}` has an orbit on the remaining points whose
cardinality is strictly different from that of every other `H_{a,b}`-orbit on the remaining points
(namely the line through `a, b` minus `{a, b}` of size `q - 1` vs its complement of size
`(q^d - q^2)/(q - 1)`). -/
def H2 : Prop :=
  ∀ (p r d : ℕ) [Fact p.Prime], 0 < r → 3 ≤ d →
    ∀ (H : Subgroup (Equiv.Perm (Projectivization (GaloisField p r) (Fin d → GaloisField p r)))),
      (∀ A : Matrix.SpecialLinearGroup (Fin d) (GaloisField p r),
        ∃ h ∈ H, ∀ x, (h x).rep ∈ Submodule.span (GaloisField p r) {A.1.mulVec x.rep}) →
      (∀ h ∈ H, ∀ x y z,
        z.rep ∈ Submodule.span (GaloisField p r) ({x.rep, y.rep} : Set (Fin d → GaloisField p r)) →
        (h z).rep ∈ Submodule.span (GaloisField p r)
          ({(h x).rep, (h y).rep} : Set (Fin d → GaloisField p r))) →
      ∀ (a b : Projectivization (GaloisField p r) (Fin d → GaloisField p r)), a ≠ b →
        ∃ c, c ≠ a ∧ c ≠ b ∧
          ∀ y, y ≠ a → y ≠ b →
            Set.ncard {z | ∃ h ∈ H, h a = a ∧ h b = b ∧ h y = z} =
            Set.ncard {z | ∃ h ∈ H, h a = a ∧ h b = b ∧ h c = z} →
            ∃ h ∈ H, h a = a ∧ h b = b ∧ h c = y

theorem main : H1 → H2 → OMA.R_mo_165204_R1.H2 := by
  intro hclass hproj m G h2 ⟨c, hcG, hc⟩ hnot3
  by_cases hnt : ∃ g ∈ Stab01 G, g ≠ 1
  · rcases hclass m G h2 ⟨c, hcG, hc⟩ hnot3 hnt with
      ⟨e, he⟩ | ⟨p, r, d, hp, hr, hd, e, hSL, hColl⟩
    · exact paley_biplane_case e he
    · have : Fact p.Prime := hp
      let H := conjSubgroup e G
      have hH_mem : ∀ g : Equiv.Perm (Fin (m + 3)), g ∈ G → Equiv.permCongr e g ∈ H := by
        intro g hg
        change Equiv.permCongr e.symm (Equiv.permCongr e g) ∈ G
        have hback : Equiv.permCongr e.symm (Equiv.permCongr e g) = g := by
          apply Equiv.ext; intro z; simp [Equiv.permCongr_apply]
        rwa [hback]
      have hH_SL : ∀ A : Matrix.SpecialLinearGroup (Fin d) (GaloisField p r),
          ∃ h ∈ H, ∀ x, (h x).rep ∈ Submodule.span (GaloisField p r) {A.1.mulVec x.rep} := by
        intro A
        obtain ⟨g, hg, hgx⟩ := hSL A
        refine ⟨Equiv.permCongr e g, hH_mem g hg, fun x => ?_⟩
        simpa [Equiv.permCongr_apply] using hgx x
      have hH_Coll : ∀ h ∈ H, ∀ x y z,
          z.rep ∈ Submodule.span (GaloisField p r) ({x.rep, y.rep} : Set (Fin d → GaloisField p r)) →
          (h z).rep ∈ Submodule.span (GaloisField p r)
            ({(h x).rep, (h y).rep} : Set (Fin d → GaloisField p r)) := by
        intro h hh x y z hz
        have hg : Equiv.permCongr e.symm h ∈ G := hh
        have hstep := hColl (Equiv.permCongr e.symm h) hg x y z hz
        simpa [Equiv.permCongr_apply] using hstep
      have he01 : e 0 ≠ e 1 := fun h => fin_zero_ne_one (e.injective h)
      obtain ⟨c₀, hc₀a, hc₀b, huniq⟩ := hproj p r d hr hd H hH_SL hH_Coll (e 0) (e 1) he01
      let x : Fin (m + 3) := e.symm c₀
      have hx2 : (2 : Fin (m + 3)) ≤ x := by
        rw [two_le_iff_ne_zero_one]
        exact ⟨fun h => hc₀a (by rw [← h]; simp [x]), fun h => hc₀b (by rw [← h]; simp [x])⟩
      have horb_img : ∀ u : Fin (m + 3),
          e '' orbitOf (Stab01 G) u = {z | ∃ h ∈ H, h (e 0) = e 0 ∧ h (e 1) = e 1 ∧ h (e u) = z} := by
        intro u
        ext z
        constructor
        · rintro ⟨w, ⟨g, ⟨hgG, hg0, hg1⟩, rfl⟩, rfl⟩
          refine ⟨Equiv.permCongr e g, hH_mem g hgG, ?_, ?_, ?_⟩
          · simp [Equiv.permCongr_apply, hg0]
          · simp [Equiv.permCongr_apply, hg1]
          · simp [Equiv.permCongr_apply]
        · rintro ⟨h, hhH, hh0, hh1, rfl⟩
          let g : Equiv.Perm (Fin (m + 3)) := Equiv.permCongr e.symm h
          refine ⟨g u, ⟨g, ⟨hhH, ?_, ?_⟩, rfl⟩, ?_⟩
          · simp [g, Equiv.permCongr_apply, hh0]
          · simp [g, Equiv.permCongr_apply, hh1]
          · simp [g, Equiv.permCongr_apply]
      refine ⟨x, hx2, preserved_of_unique_orbit_card hx2 ?_⟩
      intro y hy2 hcard
      have hy01 := (two_le_iff_ne_zero_one y).mp hy2
      have hey_a : e y ≠ e 0 := fun h => hy01.1 (e.injective h)
      have hey_b : e y ≠ e 1 := fun h => hy01.2 (e.injective h)
      have hcard' :
          Set.ncard {z | ∃ h ∈ H, h (e 0) = e 0 ∧ h (e 1) = e 1 ∧ h (e y) = z} =
          Set.ncard {z | ∃ h ∈ H, h (e 0) = e 0 ∧ h (e 1) = e 1 ∧ h c₀ = z} := by
        rw [← horb_img y, show c₀ = e x by simp [x], ← horb_img x,
          Set.ncard_image_of_injective _ e.injective,
          Set.ncard_image_of_injective _ e.injective]
        exact hcard
      obtain ⟨h, hhH, hh0, hh1, hhc⟩ := huniq (e y) hey_a hey_b hcard'
      have hmem : e y ∈ e '' orbitOf (Stab01 G) x := by
        rw [horb_img x]
        exact ⟨h, hhH, hh0, hh1, by simpa [x] using hhc⟩
      obtain ⟨w, hw, hew⟩ := hmem
      rwa [e.injective hew] at hw
  · push Not at hnt
    exact sharply_two_transitive_case h2 hcG hc hnt

end OMA.R_mo_165204_R1_H2_R1
