import OMAReductions.R_arxiv_2110_09029_R1

/-!
# Reduction of arxiv-2110.09029.R1.H2: X-shift, degree-1 closure, and quadratic binomials

Reduces hypothesis `OMA.R_arxiv_2110_09029_R1.H2` (Conjecture 1.5(b) of arXiv:2110.09029 for
polynomials `f : Polynomial ℤ` with `2 ≤ f.natDegree`) by proving unconditionally:
1. **Shifting out factors of `X`** (`exists_shift_factor`): removing any factor `X^r` divides the
   polynomial down to `h` with `h.coeff 0 ≠ 0`, `irr h ≤ irr f`, and identical ordered identities
   (via surjectivity of `α`).
2. **Shifted degree-1 closure** (`case_natDegree_one`): after shifting, any linear polynomial
   `h = a₀ + a₁ X` forces `G` abelian (Fitting height `≤ 1 ≤ irr f`).
3. **Power-automorphism central difference and FPF quotient on `G ⧸ Z(G)`**
   (`inv_mul_mem_center_of_pow_aut`, `comm_of_fpf_sq_eq_one`, `induced_center_aut_fpf`).
4. **Quadratic binomial closure** (`case_quadratic_binomial`): every polynomial `a₀ + a₂ X²`
   forces `α²` to be a power automorphism, hence `ᾱ² = 1` on `G ⧸ Z(G)`, so `G ⧸ Z(G)` is abelian
   and `G` is nilpotent of class `≤ 2` (Fitting height `≤ 1 ≤ irr f`).

Splits the remaining cases into:
- `H1`: degree-`2` polynomials with all three coefficients nonzero (`a₀ ≠ 0`, `a₁ ≠ 0`, `a₂ ≠ 0`).
- `H2`: degree-`≥ 3` polynomials with nonzero constant term (`f.coeff 0 ≠ 0`).
-/

namespace OMA.R_arxiv_2110_09029_R1_H2_R1

open OMA.S_arxiv_2110_09029
open OMA.R_arxiv_2110_09029_R1

/-! ### Section 1: Shifting out factors of `X` -/

private lemma isOrderedIdentity_X_mul {G : Type} [Group G] (α : MulAut G)
    {h : Polynomial ℤ} (hh : h ≠ 0) :
    IsOrderedIdentity α (Polynomial.X * h) ↔ IsOrderedIdentity α h := by
  have hdeg : (Polynomial.X * h).natDegree = h.natDegree + 1 := Polynomial.natDegree_X_mul hh
  have hprod : ∀ g : G,
      ((List.range ((Polynomial.X * h).natDegree + 1)).map
        (fun i => ((α ^ i) g) ^ (Polynomial.X * h).coeff i)).prod =
      ((List.range (h.natDegree + 1)).map
        (fun i => ((α ^ i) (α g)) ^ h.coeff i)).prod := by
    intro g
    rw [hdeg, List.range_succ_eq_map, List.map_cons, List.prod_cons,
      Polynomial.coeff_X_mul_zero, zpow_zero, one_mul, List.map_map]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_apply, Nat.succ_eq_add_one, Polynomial.coeff_X_mul, pow_succ,
      MulAut.mul_apply]
  constructor
  · intro hid g
    obtain ⟨g0, rfl⟩ := α.surjective g
    simpa [hprod g0] using hid g0
  · intro hid g
    rw [hprod g]
    exact hid (α g)

private lemma irr_X_mul {h : Polynomial ℤ} (hh : h ≠ 0) :
    irr (Polynomial.X * h) = 1 + irr h := by
  unfold irr
  have hq0 : h.map (Int.castRingHom ℚ) ≠ 0 := by
    intro hz
    exact hh (Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
      (by simpa using hz))
  have hX_irr : Irreducible (Polynomial.X : Polynomial ℚ) :=
    Polynomial.irreducible_of_degree_eq_one Polynomial.degree_X
  rw [Polynomial.map_mul, Polynomial.map_X,
    UniqueFactorizationMonoid.normalizedFactors_mul Polynomial.X_ne_zero hq0,
    Multiset.card_add, UniqueFactorizationMonoid.normalizedFactors_irreducible hX_irr]
  simp

private lemma one_le_irr_of_natDegree_pos {f : Polynomial ℤ} (hdeg : 1 ≤ f.natDegree) :
    1 ≤ irr f := by
  unfold irr
  set q : Polynomial ℚ := f.map (Int.castRingHom ℚ)
  have hqdeg : q.natDegree = f.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective f
  have hq0 : q ≠ 0 := by
    intro hz
    rw [hz, Polynomial.natDegree_zero] at hqdeg
    omega
  have hqnu : ¬ IsUnit q := by
    intro hu
    have h0 : q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  have hne : UniqueFactorizationMonoid.normalizedFactors q ≠ 0 := by
    intro hz
    exact hqnu ((UniqueFactorizationMonoid.normalizedFactors_eq_zero_iff hq0).mp hz)
  exact Nat.succ_le_of_lt (Multiset.card_pos.mpr hne)

private lemma exists_shift_factor :
    ∀ (n : ℕ) (f : Polynomial ℤ), f ≠ 0 → f.natDegree ≤ n →
      ∃ h : Polynomial ℤ, h ≠ 0 ∧ h.coeff 0 ≠ 0 ∧ irr h ≤ irr f ∧
        ∀ (G : Type) [Group G] (α : MulAut G),
          IsOrderedIdentity α f → IsOrderedIdentity α h := by
  intro n
  induction n with
  | zero =>
    intro f hf hle
    have hdeg0 : f.natDegree = 0 := Nat.eq_zero_of_le_zero hle
    have hc0 : f.coeff 0 ≠ 0 := by
      rw [← hdeg0]
      exact Polynomial.leadingCoeff_ne_zero.mpr hf
    exact ⟨f, hf, hc0, le_rfl, fun _ _ _ hid => hid⟩
  | succ n ih =>
    intro f hf hle
    by_cases hc0 : f.coeff 0 ≠ 0
    · exact ⟨f, hf, hc0, le_rfl, fun _ _ _ hid => hid⟩
    · push Not at hc0
      let f' : Polynomial ℤ := f.divX
      have hX_mul : Polynomial.X * f' = f := by
        have hspec := Polynomial.X_mul_divX_add f
        rw [hc0, map_zero, add_zero] at hspec
        exact hspec
      have hf'0 : f' ≠ 0 := by
        intro hz
        rw [hz, mul_zero] at hX_mul
        exact hf hX_mul.symm
      have hdeg_pos : 1 ≤ f.natDegree := by
        by_contra hlt
        have h0 : f.natDegree = 0 := by omega
        have hlc : f.coeff 0 ≠ 0 := by
          rw [← h0]
          exact Polynomial.leadingCoeff_ne_zero.mpr hf
        exact hlc hc0
      have hdeg_f' : f'.natDegree ≤ n := by
        have hd : f'.natDegree = f.natDegree - 1 := Polynomial.natDegree_divX_eq_natDegree_tsub_one
        omega
      obtain ⟨h, hh0, hhc0, hirr_le, hred⟩ := ih f' hf'0 hdeg_f'
      have hirr_f : irr f = 1 + irr f' := by
        rw [← hX_mul]
        exact irr_X_mul hf'0
      refine ⟨h, hh0, hhc0, by omega, ?_⟩
      intro G _ α hid
      rw [← hX_mul] at hid
      exact hred G α ((isOrderedIdentity_X_mul α hf'0).mp hid)

/-! ### Section 2: Degree-1 closure (for shifted linear polynomials) -/

private lemma case_natDegree_one (f : Polynomial ℤ) (hdeg : f.natDegree = 1) :
    ∃ k : ℕ, 0 < k ∧
      ∀ (G : Type) [Group G] [Finite G] (α : MulAut G),
        (∀ g : G, α g = g → g = 1) → Nat.Coprime (Nat.card G) k →
        IsOrderedIdentity α f → FittingHeightLE G (irr f) := by
  have hf : f ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hdeg
    exact absurd hdeg (by decide)
  have ha1 : f.coeff 1 ≠ 0 := by
    rw [← hdeg]
    exact Polynomial.leadingCoeff_ne_zero.mpr hf
  refine ⟨(f.coeff 1).natAbs, Int.natAbs_pos.mpr ha1, ?_⟩
  intro G _ _ α hfpf hcop hid
  have hrel : ∀ g : G, (α g) ^ (f.coeff 1) = g ^ (-f.coeff 0) := by
    intro g
    have hg := hid g
    rw [hdeg] at hg
    simp only [Nat.reduceAdd, List.range_succ, List.range_zero, List.map_append, List.map_cons,
      List.map_nil, List.prod_append, List.prod_cons, List.prod_nil, pow_zero, pow_one,
      MulAut.one_apply, mul_one, one_mul] at hg
    rw [zpow_neg]
    exact eq_inv_of_mul_eq_one_right hg
  obtain ⟨u, hu⟩ := exists_zpow_left_inv_of_coprime (G := G) hcop
  let c : ℤ := (-f.coeff 0) * u
  have hα_pow : ∀ g : G, α g = g ^ c := by
    intro g
    calc α g = ((α g) ^ (f.coeff 1)) ^ u := (hu (α g)).symm
      _ = (g ^ (-f.coeff 0)) ^ u := by rw [hrel g]
      _ = g ^ c := by rw [← zpow_mul]
  have hcomm_diff : ∀ g h : G, (g⁻¹ * α g) * α h = α h * (g⁻¹ * α g) := by
    intro g h
    have hconj : g * α h * g⁻¹ = α g * α h * (α g)⁻¹ := by
      calc g * α h * g⁻¹ = g * h ^ c * g⁻¹ := by rw [hα_pow h]
        _ = (MulAut.conj g) (h ^ c) := rfl
        _ = ((MulAut.conj g) h) ^ c := map_zpow (MulAut.conj g) h c
        _ = (g * h * g⁻¹) ^ c := rfl
        _ = α (g * h * g⁻¹) := (hα_pow (g * h * g⁻¹)).symm
        _ = α g * α h * (α g)⁻¹ := by simp
    calc (g⁻¹ * α g) * α h = g⁻¹ * (α g * α h * (α g)⁻¹) * α g := by group
      _ = g⁻¹ * (g * α h * g⁻¹) * α g := by rw [← hconj]
      _ = α h * (g⁻¹ * α g) := by group
  have hcomm : ∀ x y : G, x * y = y * x := by
    intro x y
    obtain ⟨g, rfl⟩ := (inv_mul_aut_bijective α hfpf).2 x
    obtain ⟨h, rfl⟩ := α.surjective y
    exact hcomm_diff g h
  rw [irr_eq_one_of_natDegree_eq_one hdeg]
  exact fittingHeightLE_one_of_comm G hcomm

/-! ### Section 3: Power automorphisms, FPF quotients, and FPF involutions -/

private lemma inv_mul_mem_center_of_pow_aut {G : Type} [Group G]
    (β : MulAut G) (c : ℤ) (hpow : ∀ g : G, β g = g ^ c) (g : G) :
    g⁻¹ * β g ∈ Subgroup.center G := by
  rw [Subgroup.mem_center_iff]
  intro y
  obtain ⟨h, rfl⟩ := β.surjective y
  have hconj : g * β h * g⁻¹ = β g * β h * (β g)⁻¹ := by
    calc g * β h * g⁻¹ = g * h ^ c * g⁻¹ := by rw [hpow h]
      _ = (MulAut.conj g) (h ^ c) := rfl
      _ = ((MulAut.conj g) h) ^ c := map_zpow (MulAut.conj g) h c
      _ = (g * h * g⁻¹) ^ c := rfl
      _ = β (g * h * g⁻¹) := (hpow (g * h * g⁻¹)).symm
      _ = β g * β h * (β g)⁻¹ := by simp
  calc β h * (g⁻¹ * β g) = g⁻¹ * (g * β h * g⁻¹) * β g := by group
    _ = g⁻¹ * (β g * β h * (β g)⁻¹) * β g := by rw [hconj]
    _ = (g⁻¹ * β g) * β h := by group

private lemma comm_of_fpf_sq_eq_one {Q : Type} [Group Q] [Finite Q]
    (β : MulAut Q) (hfpf : ∀ x : Q, β x = x → x = 1)
    (hsq : ∀ x : Q, β (β x) = x) : ∀ x y : Q, x * y = y * x := by
  have hinv : ∀ y : Q, β y = y⁻¹ := by
    intro y
    obtain ⟨x, rfl⟩ := (inv_mul_aut_bijective β hfpf).2 y
    calc β (x⁻¹ * β x) = (β x)⁻¹ * β (β x) := by simp
      _ = (β x)⁻¹ * x := by rw [hsq x]
      _ = (x⁻¹ * β x)⁻¹ := by group
  intro x y
  apply inv_injective
  calc (x * y)⁻¹ = β (x * y) := (hinv (x * y)).symm
    _ = β x * β y := map_mul β x y
    _ = x⁻¹ * y⁻¹ := by rw [hinv x, hinv y]
    _ = (y * x)⁻¹ := by group

private lemma center_map_le_center {G : Type} [Group G] (α : MulAut G) :
    Subgroup.center G ≤ Subgroup.comap α.toMonoidHom (Subgroup.center G) := by
  intro z hz
  change α z ∈ Subgroup.center G
  rw [Subgroup.mem_center_iff] at hz ⊢
  intro y
  obtain ⟨g, rfl⟩ := α.surjective y
  calc α g * α z = α (g * z) := (map_mul α g z).symm
    _ = α (z * g) := by rw [hz g]
    _ = α z * α g := map_mul α z g

private lemma induced_center_aut_fpf {G : Type} [Group G] [Finite G]
    (α : MulAut G) (hfpf : ∀ g : G, α g = g → g = 1) :
    ∃ αbar : MulAut (G ⧸ Subgroup.center G),
      (∀ g : G, αbar (QuotientGroup.mk g) = QuotientGroup.mk (α g)) ∧
      (∀ q : G ⧸ Subgroup.center G, αbar q = q → q = 1) := by
  let toF := QuotientGroup.map (Subgroup.center G) (Subgroup.center G)
    α.toMonoidHom (center_map_le_center α)
  let invF := QuotientGroup.map (Subgroup.center G) (Subgroup.center G)
    α.symm.toMonoidHom (center_map_le_center α.symm)
  let αbar : MulAut (G ⧸ Subgroup.center G) :=
    { toFun := toF
      invFun := invF
      left_inv := fun q => QuotientGroup.induction_on q fun g => by
        change QuotientGroup.mk (α.symm (α g)) = QuotientGroup.mk g
        simp
      right_inv := fun q => QuotientGroup.induction_on q fun g => by
        change QuotientGroup.mk (α (α.symm g)) = QuotientGroup.mk g
        simp
      map_mul' := toF.map_mul }
  let αZ : MulAut (Subgroup.center G) :=
    { toFun := fun z => ⟨α z.1, center_map_le_center α z.2⟩
      invFun := fun z => ⟨α.symm z.1, center_map_le_center α.symm z.2⟩
      left_inv := fun z => Subtype.ext (α.symm_apply_apply z.1)
      right_inv := fun z => Subtype.ext (α.apply_symm_apply z.1)
      map_mul' := fun z1 z2 => Subtype.ext (map_mul α z1.1 z2.1) }
  have hαZ_fpf : ∀ z : Subgroup.center G, αZ z = z → z = 1 := by
    intro z hz
    exact Subtype.ext (hfpf z.1 (congrArg Subtype.val hz))
  refine ⟨αbar, fun _ => rfl, ?_⟩
  intro q hq
  refine QuotientGroup.induction_on q (fun g hg => ?_) hq
  change QuotientGroup.mk (α g) = QuotientGroup.mk g at hg
  have hmem : g⁻¹ * α g ∈ Subgroup.center G := by
    have h1 := QuotientGroup.eq.mp hg
    have h2 : (α g)⁻¹ * g ∈ Subgroup.center G := h1
    have h3 : ((α g)⁻¹ * g)⁻¹ ∈ Subgroup.center G := Subgroup.inv_mem _ h2
    have heq : ((α g)⁻¹ * g)⁻¹ = g⁻¹ * α g := by group
    exact heq ▸ h3
  obtain ⟨z, hz⟩ := (inv_mul_aut_bijective αZ hαZ_fpf).2 ⟨g⁻¹ * α g, hmem⟩
  have hzval : z.1⁻¹ * α z.1 = g⁻¹ * α g := congrArg Subtype.val hz
  have hfix : α (g * z.1⁻¹) = g * z.1⁻¹ := by
    calc α (g * z.1⁻¹) = α g * (α z.1)⁻¹ := by simp
      _ = g * (g⁻¹ * α g) * (α z.1)⁻¹ := by group
      _ = g * (z.1⁻¹ * α z.1) * (α z.1)⁻¹ := by rw [← hzval]
      _ = g * z.1⁻¹ := by group
  have hgz : g = z.1 := eq_of_mul_inv_eq_one (hfpf (g * z.1⁻¹) hfix)
  exact (QuotientGroup.eq_one_iff g).mpr (hgz ▸ z.2)

/-! ### Section 4: Quadratic binomial closure (`a₀ + a₂ X²`) -/

private lemma case_quadratic_binomial (f : Polynomial ℤ)
    (hdeg : f.natDegree = 2) (hc1 : f.coeff 1 = 0) :
    ∃ k : ℕ, 0 < k ∧
      ∀ (G : Type) [Group G] [Finite G] (α : MulAut G),
        (∀ g : G, α g = g → g = 1) → Nat.Coprime (Nat.card G) k →
        IsOrderedIdentity α f → FittingHeightLE G (irr f) := by
  have hf : f ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hdeg
    exact absurd hdeg (by decide)
  have ha2 : f.coeff 2 ≠ 0 := by
    rw [← hdeg]
    exact Polynomial.leadingCoeff_ne_zero.mpr hf
  refine ⟨(f.coeff 2).natAbs, Int.natAbs_pos.mpr ha2, ?_⟩
  intro G _ _ α hfpf hcop hid
  have hrel : ∀ g : G, ((α ^ 2) g) ^ (f.coeff 2) = g ^ (-f.coeff 0) := by
    intro g
    have hg := hid g
    rw [hdeg] at hg
    simp only [Nat.reduceAdd, List.range_succ, List.range_zero, List.map_append, List.map_cons,
      List.map_nil, List.prod_append, List.prod_cons, List.prod_nil, pow_zero, hc1, zpow_zero,
      MulAut.one_apply, mul_one, one_mul] at hg
    rw [zpow_neg]
    exact eq_inv_of_mul_eq_one_right hg
  obtain ⟨u, hu⟩ := exists_zpow_left_inv_of_coprime (G := G) hcop
  let c : ℤ := (-f.coeff 0) * u
  have hpow2 : ∀ g : G, (α ^ 2) g = g ^ c := by
    intro g
    calc (α ^ 2) g = (((α ^ 2) g) ^ (f.coeff 2)) ^ u := (hu ((α ^ 2) g)).symm
      _ = (g ^ (-f.coeff 0)) ^ u := by rw [hrel g]
      _ = g ^ c := by rw [← zpow_mul]
  have hcent : ∀ g : G, g⁻¹ * (α ^ 2) g ∈ Subgroup.center G :=
    inv_mul_mem_center_of_pow_aut (α ^ 2) c hpow2
  obtain ⟨αbar, hαbar_mk, hαbar_fpf⟩ := induced_center_aut_fpf α hfpf
  have hsq : ∀ q : G ⧸ Subgroup.center G, αbar (αbar q) = q := by
    intro q
    refine QuotientGroup.induction_on q fun g => ?_
    rw [hαbar_mk, hαbar_mk]
    have h2 : α (α g) = (α ^ 2) g := by rw [pow_two]; rfl
    rw [h2, QuotientGroup.eq]
    have hm := Subgroup.inv_mem (Subgroup.center G) (hcent g)
    have heq : (g⁻¹ * (α ^ 2) g)⁻¹ = ((α ^ 2) g)⁻¹ * g := by group
    exact heq ▸ hm
  have hcomm := comm_of_fpf_sq_eq_one αbar hαbar_fpf hsq
  let _ : CommGroup (G ⧸ Subgroup.center G) :=
    { (inferInstance : Group (G ⧸ Subgroup.center G)) with mul_comm := hcomm }
  have hnilQ : Group.IsNilpotent (G ⧸ Subgroup.center G) := inferInstance
  haveI : Group.IsNilpotent G := Group.of_quotient_center_nilpotent hnilQ
  exact fittingHeightLE_mono (one_le_irr_of_natDegree_pos (by omega))
    (fittingHeightLE_one_of_isNilpotent G)

/-! ### Section 5: Hypotheses and main reduction theorem -/

/-- Remaining degree-`2` case: quadratic polynomials with all three coefficients nonzero
(`a₀ ≠ 0`, `a₁ ≠ 0`, `a₂ ≠ 0`). -/
def H1 : Prop :=
  ∀ f : Polynomial ℤ, f.natDegree = 2 → f.coeff 0 ≠ 0 → f.coeff 1 ≠ 0 →
    ∃ k : ℕ, 0 < k ∧
      ∀ (G : Type) [Group G] [Finite G] (α : MulAut G),
        (∀ g : G, α g = g → g = 1) → Nat.Coprime (Nat.card G) k →
        IsOrderedIdentity α f → FittingHeightLE G (irr f)

/-- Remaining degree-`≥ 3` case with nonzero constant term (`f.coeff 0 ≠ 0`). -/
def H2 : Prop :=
  ∀ f : Polynomial ℤ, 3 ≤ f.natDegree → f.coeff 0 ≠ 0 →
    ∃ k : ℕ, 0 < k ∧
      ∀ (G : Type) [Group G] [Finite G] (α : MulAut G),
        (∀ g : G, α g = g → g = 1) → Nat.Coprime (Nat.card G) k →
        IsOrderedIdentity α f → FittingHeightLE G (irr f)

theorem main : H1 → H2 → OMA.R_arxiv_2110_09029_R1.H2 := by
  intro h1 h2 f hdeg
  have hf0 : f ≠ 0 := by
    intro hz
    rw [hz, Polynomial.natDegree_zero] at hdeg
    omega
  obtain ⟨h, hh0, hhc0, hirr_le, hred⟩ := exists_shift_factor f.natDegree f hf0 le_rfl
  have hlift : (∃ k : ℕ, 0 < k ∧
      ∀ (G : Type) [Group G] [Finite G] (α : MulAut G),
        (∀ g : G, α g = g → g = 1) → Nat.Coprime (Nat.card G) k →
        IsOrderedIdentity α h → FittingHeightLE G (irr h)) →
      ∃ k : ℕ, 0 < k ∧
        ∀ (G : Type) [Group G] [Finite G] (α : MulAut G),
          (∀ g : G, α g = g → g = 1) → Nat.Coprime (Nat.card G) k →
          IsOrderedIdentity α f → FittingHeightLE G (irr f) := by
    rintro ⟨k, hk, hspec⟩
    exact ⟨k, hk, fun G _ _ α hfpf hcop hid =>
      fittingHeightLE_mono hirr_le (hspec G α hfpf hcop (hred G α hid))⟩
  apply hlift
  by_cases hd0 : h.natDegree = 0
  · exact case_natDegree_zero h hh0 hd0
  · by_cases hd1 : h.natDegree = 1
    · exact case_natDegree_one h hd1
    · by_cases hd2 : h.natDegree = 2
      · by_cases hc1 : h.coeff 1 = 0
        · exact case_quadratic_binomial h hd2 hc1
        · exact h1 h hd2 hhc0 hc1
      · exact h2 h (by omega) hhc0

end OMA.R_arxiv_2110_09029_R1_H2_R1
