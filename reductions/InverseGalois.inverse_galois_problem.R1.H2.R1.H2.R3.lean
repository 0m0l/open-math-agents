import OMAReductions.R_InverseGalois_inverse_galois_problem_R1_H2_R1

/-!
Reduce integral polynomial realization to three problems for finite Galois
groups. In the presence of a minimal abelian normal subgroup N and a
proper supplement M, the conjugates of one element of prime order in N
give a quotient map from a regular wreath product onto the whole group.
Without a proper supplement, surjectivity modulo N already suffices.
The argument allows the realization of the quotient to vary.

For a finite Galois cover, passing to the fixed field of the kernel and
clearing denominators in a primitive element gives the required monic
integer polynomial.
-/

namespace OMA.R_InverseGalois_inverse_galois_problem_R1_H2_R1_H2_R3

open Polynomial IntermediateField

/-- A prime cyclic base, with the regular action of an already realizable group. -/
def H1 : Prop :=
  ∀ (D M : Type) [Group D] [Group M] [Finite D] [Finite M],
    (Nat.card D).Prime →
    (∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K) (_ : FiniteDimensional ℚ K)
      (_ : IsGalois ℚ K) (π : Gal(K/ℚ) →* M), Function.Surjective π) →
    ∃ (L : Type) (_ : Field L) (_ : Algebra ℚ L) (_ : FiniteDimensional ℚ L)
      (_ : IsGalois ℚ L) (π : Gal(L/ℚ) →* RegularWreathProduct D M), Function.Surjective π

/-- Weak lifting for a minimal abelian normal subgroup with no proper supplement.
Only one realization of the quotient needs to lift. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (N : Subgroup G) [N.Normal],
    N ≠ ⊥ → (∀ a b : N, a * b = b * a) →
    (∀ J : Subgroup G, J.Normal → J ≠ ⊥ → J ≤ N → J = N) →
    (∀ M : Subgroup G, N ⊔ M = ⊤ → M = ⊤) →
    (∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K) (_ : FiniteDimensional ℚ K)
      (_ : IsGalois ℚ K) (π : Gal(K/ℚ) →* (G ⧸ N)), Function.Surjective π) →
    ∃ (L : Type) (_ : Field L) (_ : Algebra ℚ L) (_ : FiniteDimensional ℚ L)
      (_ : IsGalois ℚ L) (f : Gal(L/ℚ) →* G),
      Function.Surjective ((QuotientGroup.mk' N).comp f)

/-- The residual groups have no nontrivial abelian normal subgroup. -/
def H3 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] [Nontrivial G],
    (∀ A : Subgroup G, A.Normal → (∀ a b : A, a * b = b * a) → A = ⊥) →
    ∃ (L : Type) (_ : Field L) (_ : Algebra ℚ L) (_ : FiniteDimensional ℚ L)
      (_ : IsGalois ℚ L) (π : Gal(L/ℚ) →* G), Function.Surjective π

section

private def Covered (G : Type) [Group G] : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : Algebra ℚ L) (_ : FiniteDimensional ℚ L)
    (_ : IsGalois ℚ L) (π : Gal(L/ℚ) →* G), Function.Surjective π

private theorem integral_generator (K : Type) [Field K] [Algebra ℚ K]
    [FiniteDimensional ℚ K] [IsGalois ℚ K] :
    ∃ y : K, IsIntegral ℤ y ∧ ℚ⟮y⟯ = ⊤ := by
  obtain ⟨x, hx⟩ := Field.exists_primitive_element ℚ K
  obtain ⟨m, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
    (nonZeroDivisors ℤ) x (Algebra.IsIntegral.isIntegral (R := ℚ) x)
  refine ⟨m • x, hm, top_unique ?_⟩
  rw [← hx, adjoin_simple_le_iff]
  let E := ℚ⟮m • x⟯
  have hmx : (m.val : K) * x ∈ E := by
    simpa only [E, Submonoid.smul_def, zsmul_eq_mul] using
      (mem_adjoin_simple_self ℚ (m • x))
  have hm0 : m.val ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp m.property
  have : CharZero K := Algebra.charZero_of_charZero ℚ K
  have hp : (m.val : K) ≠ 0 := Int.cast_ne_zero.mpr hm0
  simpa only [inv_mul_cancel_left₀ hp] using E.mul_mem (E.inv_mem (E.intCast_mem m.val)) hmx

private theorem polynomial_of_cover {G : Type} [Group G] (h : Covered G) :
    ∃ f : ℤ[X], f.Monic ∧ Irreducible (f.map (Int.castRingHom ℚ)) ∧
      Nonempty (G ≃* (f.map (Int.castRingHom ℚ)).Gal) := by
  obtain ⟨L, _, _, _, _, f, hf⟩ := h
  let K := fixedField f.ker
  let : Algebra ℚ K := K.algebra'
  have : IsGalois ℚ K := IsGalois.of_fixedField_normal_subgroup f.ker
  let e : G ≃* Gal(K/ℚ) := (QuotientGroup.quotientKerEquivOfSurjective f hf).symm.trans
    (IsGalois.normalAutEquivQuotient f.ker)
  obtain ⟨y, hy, hgen⟩ := integral_generator K
  refine ⟨minpoly ℤ y, minpoly.monic hy, ?_⟩
  change Irreducible ((minpoly ℤ y).map (algebraMap ℤ ℚ)) ∧
    Nonempty (G ≃* ((minpoly ℤ y).map (algebraMap ℤ ℚ)).Gal)
  rw [← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hy]
  have hi := Algebra.IsIntegral.isIntegral (R := ℚ) y
  have : IsSplittingField ℚ K (minpoly ℚ y) := by
    refine ⟨Normal.splits inferInstance y, adjoin_eq_top_iff.mp (top_unique ?_)⟩
    rw [← hgen, adjoin_simple_le_iff]
    exact IntermediateField.subset_adjoin ℚ _ (mem_rootSet.mpr
      ⟨minpoly.ne_zero hi, minpoly.aeval ℚ y⟩)
  exact ⟨minpoly.irreducible hi, ⟨e.trans (IsSplittingField.algEquiv K (minpoly ℚ y)).autCongr⟩⟩

variable {G : Type} [Group G]

private theorem weak_lift {N : Subgroup G} [N.Normal]
    (hN : ∀ M : Subgroup G, N ⊔ M = ⊤ → M = ⊤)
    {B : Type} [Group B] (f : B →* G)
    (hs : Function.Surjective ((QuotientGroup.mk' N).comp f)) :
    Function.Surjective f := by
  apply MonoidHom.range_eq_top.mp
  apply hN
  refine top_unique fun x _ => ?_
  obtain ⟨b, hb⟩ := hs (QuotientGroup.mk' N x)
  exact Subgroup.mem_sup_of_normal_left.mpr
    ⟨x / f b, QuotientGroup.eq_iff_div_mem.mp hb.symm, f b, ⟨b, rfl⟩, div_mul_cancel _ _⟩

private theorem abelian_minimal {A : Subgroup G} [Finite G] (ha : A.Normal)
    (hne : A ≠ ⊥) (hc : ∀ a b : A, a * b = b * a) :
    ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ (∀ a b : N, a * b = b * a) ∧
      ∀ J : Subgroup G, J.Normal → J ≠ ⊥ → J ≤ N → J = N := by
  classical
  let _ := Fintype.ofFinite (Subgroup G)
  let S := Finset.univ.filter fun J : Subgroup G => J.Normal ∧ J ≠ ⊥ ∧ J ≤ A
  have hm : ∀ J, J ∈ S ↔ J.Normal ∧ J ≠ ⊥ ∧ J ≤ A := by simp [S]
  obtain ⟨N, hN, hmin⟩ := Finset.exists_min_image S (fun J => Nat.card J)
    ⟨A, (hm A).mpr ⟨ha, hne, le_rfl⟩⟩
  obtain ⟨hn, hn0, hle⟩ := (hm N).mp hN
  refine ⟨N, hn, hn0, ?_, fun J hj hj0 hjn => Subgroup.eq_of_le_of_card_ge hjn
    (hmin J ((hm J).mpr ⟨hj, hj0, hjn.trans hle⟩))⟩
  intro a b
  exact Subtype.ext (congrArg A.subtype (hc ⟨a, hle a.property⟩ ⟨b, hle b.property⟩))

/-- The product of the conjugate coordinates is equivariant under translation.
Its image contains a nonidentity element of N, and together with M it is
invariant under conjugation by all of G. -/
private theorem wreath_quotient (N M : Subgroup G) [N.Normal] [Finite M]
    (hc : ∀ a b : N, a * b = b * a)
    (hmin : ∀ J : Subgroup G, J.Normal → J ≠ ⊥ → J ≤ N → J = N)
    (hs : N ⊔ M = ⊤) (a : N) (ha : a ≠ 1) :
    ∃ f : RegularWreathProduct (Subgroup.zpowers a) M →* G, Function.Surjective f := by
  classical
  let _ := Fintype.ofFinite M
  let _ : CommGroup N := { (inferInstance : Group N) with mul_comm := hc }
  let D := Subgroup.zpowers a
  let act : G →* MulAut N := MulAut.conjNormal
  let P (u : M → D) : N := ∏ i : M, act i (u i)
  have shift (m : M) (u : M → D) :
      P (fun i => u (m⁻¹ * i)) = act m (P u) := by
    unfold P
    rw [map_prod]
    refine Fintype.prod_equiv (Equiv.mulLeft m⁻¹) _ _ ?_
    intro i
    change act i (u (m⁻¹ * i)) = act m (act (↑(m⁻¹ * i) : G) (u (m⁻¹ * i)))
    rw [← MulAut.mul_apply, ← map_mul, Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_cancel_left]
  have add (u v : M → D) : P (u * v) = P u * P v := by
    simp only [P, Pi.mul_apply, Subgroup.coe_mul, map_mul, Finset.prod_mul_distrib]
  let f : RegularWreathProduct D M →* G :=
    MonoidHom.mk' (fun w => (P w.left : G) * (w.right : G)) (by
      intro u v
      rw [RegularWreathProduct.mul_left, RegularWreathProduct.mul_right, add, shift,
        Subgroup.coe_mul, Subgroup.coe_mul]
      change ((P u.left : G) * (↑u.right * ↑(P v.left) * (↑u.right : G)⁻¹)) *
        (↑u.right * ↑v.right) = _
      group)
  have hm : M ≤ f.range := by
    intro m hm
    refine ⟨⟨1, ⟨m, hm⟩⟩, ?_⟩
    change (P 1 : G) * m = m
    simp [P]
  have hmem : (a : G) ∈ f.range := by
    let b : D := ⟨a, Subgroup.mem_zpowers a⟩
    refine ⟨⟨Pi.mulSingle 1 b, 1⟩, ?_⟩
    have hP : P (Pi.mulSingle 1 b) = a := by
      unfold P
      rw [Finset.prod_eq_single_of_mem 1 (Finset.mem_univ _)]
      · simp [b]
      · intro i _ hi
        simp [Pi.mulSingle_eq_of_ne hi]
    change (P (Pi.mulSingle 1 b) : G) * ((1 : M) : G) = a
    rw [hP, Subgroup.coe_one, mul_one]
  have hn : (N ⊓ f.range).Normal := by
    constructor
    intro x hx g
    obtain ⟨n, hn, m, hM, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp
      (show g ∈ N ⊔ M by rw [hs]; exact Subgroup.mem_top _)
    have hy := (inferInstance : N.Normal).conj_mem x hx.1 m
    have comm : n * (m * x * m⁻¹) = (m * x * m⁻¹) * n :=
      congrArg N.subtype (hc ⟨n, hn⟩ ⟨_, hy⟩)
    rw [show n * m * x * (n * m)⁻¹ = m * x * m⁻¹ by
      rw [show n * m * x * (n * m)⁻¹ = n * (m * x * m⁻¹) * n⁻¹ by group, comm]
      group]
    exact ⟨hy, f.range.mul_mem (f.range.mul_mem (hm hM) hx.2) (f.range.inv_mem (hm hM))⟩
  have hne : N ⊓ f.range ≠ ⊥ := by
    intro h
    have h' : (a : G) ∈ N ⊓ f.range := ⟨a.property, hmem⟩
    rw [h] at h'
    exact ha (Subtype.ext (Subgroup.mem_bot.mp h'))
  have hle : N ≤ f.range := (hmin _ hn hne inf_le_left).symm.le.trans inf_le_right
  exact ⟨f, MonoidHom.range_eq_top.mp (top_unique (hs ▸ sup_le hle hm))⟩

private theorem covered_of_supplement (h1 : H1) (N M : Subgroup G) [N.Normal]
    [Finite G] (hn : N ≠ ⊥) (hc : ∀ a b : N, a * b = b * a)
    (hmin : ∀ J : Subgroup G, J.Normal → J ≠ ⊥ → J ≤ N → J = N)
    (hs : N ⊔ M = ⊤) (hm : Covered M) : Covered G := by
  classical
  let _ := Fintype.ofFinite N
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd
    (show Nat.card N ≠ 1 from fun h => hn (Subgroup.card_eq_one.mp h))
  have : Fact p.Prime := ⟨hp⟩
  rw [Nat.card_eq_fintype_card] at hd
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card p hd
  have ha1 : a ≠ 1 := fun h => hp.ne_one (by simpa [h] using ha.symm)
  obtain ⟨f, hf⟩ := wreath_quotient N M hc hmin hs a ha1
  obtain ⟨L, _, _, _, _, π, hπ⟩ := h1 (Subgroup.zpowers a) M
    (by rw [Nat.card_zpowers, ha]; exact hp) hm
  exact ⟨L, inferInstance, inferInstance, inferInstance, inferInstance,
    f.comp π, hf.comp hπ⟩

private theorem all_covered (h1 : H1) (h2 : H2) (h3 : H3)
    (n : ℕ) (G : Type) [Group G] [Finite G] (hg : Nat.card G = n) : Covered G := by
  induction n using Nat.strong_induction_on generalizing G with
  | h n ih =>
    rcases subsingleton_or_nontrivial G with h | h
    · exact ⟨ℚ, inferInstance, inferInstance, inferInstance, inferInstance,
        1, fun g => ⟨1, Subsingleton.elim _ g⟩⟩
    by_cases hrad : ∀ A : Subgroup G, A.Normal → (∀ a b : A, a * b = b * a) → A = ⊥
    · exact h3 G hrad
    push Not at hrad
    obtain ⟨A, hA, hc, hne⟩ := hrad
    obtain ⟨N, hN, hn, hcomm, hmin⟩ := abelian_minimal hA hne hc
    by_cases hns : ∀ M : Subgroup G, N ⊔ M = ⊤ → M = ⊤
    · have hlt : Nat.card (G ⧸ N) < n := by
        rw [← hg, N.card_eq_card_quotient_mul_card_subgroup]
        exact lt_mul_of_one_lt_right Nat.card_pos ((Subgroup.one_lt_card_iff_ne_bot N).mpr hn)
      obtain ⟨L, _, _, _, _, f, hf⟩ := h2 G N hn hcomm hmin hns (ih _ hlt _ rfl)
      exact ⟨L, inferInstance, inferInstance, inferInstance, inferInstance,
        f, weak_lift hns f hf⟩
    push Not at hns
    obtain ⟨M, hs, hm⟩ := hns
    have hlt : Nat.card M < n := by
      rw [← hg]
      exact lt_of_le_of_ne M.card_le_card_group (mt M.card_eq_iff_eq_top.mp hm)
    exact covered_of_supplement h1 N M hn hcomm hmin hs (ih _ hlt _ rfl)

end

theorem main : H1 → H2 → H3 → OMA.R_InverseGalois_inverse_galois_problem_R1_H2_R1.H2 := by
  intro h1 h2 h3 n H _ _
  exact polynomial_of_cover (all_covered h1 h2 h3 _ H rfl)

end OMA.R_InverseGalois_inverse_galois_problem_R1_H2_R1_H2_R3
