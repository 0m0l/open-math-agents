import OMAReductions.R_wp_dade_s_conjecture_R1_H2_R2
import Mathlib

/-!
# Defect-zero exclusion for normal `p`-chains (`wp-dade-s-conjecture.R1.H2.R2.H1`)

Proves `OMA.R_wp_dade_s_conjecture_R1_H2_R2.H1`: for every finite (non-solvable) group `G`, prime
`p ∣ |G|`, maximal ideal `P` of `AlgebraicIntegers = integralClosure ℤ ℂ` containing `p`,
irreducible character `χ` lying in the same `P`-block as some `ψ` of positive defect, and normal
`p`-chain `C` of `G`, we have `localCount p 0 P χ (chainNormalizer C) = 0`.

## Proof outline
Suppose for contradiction that `φ : IrreducibleCharacter H` (`H := chainNormalizer C`) satisfies
`defect p φ = 0` and `InducesToBlock P H φ χ`.
1. **Empty chain `C = []`:** `H = ⊤ ≃* G`. Transporting `φ` to `φ_G` on `G` gives
   `restrictedCentralValue ⊤ φ g = centralValue φ_G g`, hence `SameBlock P φ_G ψ`. Since
   `defect p φ_G = 0 < defect p ψ`, the degrees `φ_G.degree` and `ψ.degree` differ, so their
   irreducible `ℂ`-representations are non-isomorphic. By Schur orthogonality
   (`Representation.char_orthonormal`), grouping sums by conjugacy classes yields
   `|G| / φ_G.degree = ∑_K (centralValue φ_G g_K - centralValue ψ g_K) * φ_G(g_K⁻¹)`.
   Every `φ_G(g_K⁻¹)` lies in `AlgebraicIntegers` and every difference lies in `P`, so
   `m := |G| / φ_G.degree ∈ ℕ` satisfies `(m : AlgebraicIntegers) ∈ P`. Because `defect p φ_G = 0`,
   `¬ (p ∣ m)`, so `Nat.Coprime p m` yields `1 ∈ P`, contradicting `P.IsMaximal`.
2. **Non-empty chain `C = Q :: L`:** Normality of `C` gives `Q ≤ H ≤ normalizer Q`, so `Q_H` is a
   nontrivial normal `p`-subgroup of `H`, and its center `A` is a nontrivial normal abelian
   `p`-subgroup of `H` (`p ∣ |A|`). We prove Itô's theorem `φ.degree * |A| ∣ |H|`:
   - By minimal `A`-invariant subspace + algebraic closure of `ℂ`, `ρ|_A` admits a linear character
     `λ : A →* ℂ` with nonzero eigenspace `V_λ`.
   - Under the conjugation action of `H` on `A →* ℂ`, let `T = stabilizer H λ` (`A ≤ T`). The
     orbit eigenspaces `{V_μ | μ ∈ H • λ}` are independent and span `V`, giving
     `φ.degree = [H : T] * finrank ℂ V_λ` and irreducibility of `ρ_T` on `V_λ`.
   - On `V_λ`, every `a ∈ A_T` acts as `λ a • id`, so the summand `ψ_T(t⁻¹) • ρ_T(t)` is constant
     on left cosets of `A_T` in `T`. Summing over a transversal `R` of `T ⧸ A_T` inside
     `AlgebraicIntegers[T]` gives `F(z_R) = (|T ⧸ A_T| / finrank ℂ V_λ) • id`, proving
     `finrank ℂ V_λ ∣ |T ⧸ A_T|` by integrality, hence `φ.degree * |A| ∣ |H|`.
   Thus `1 ≤ padicValNat p |A| ≤ defect p φ`, contradicting `defect p φ = 0`.

## Attribution
- Classical complex character theory (Schur orthogonality, Frobenius divisibility, Itô's theorem).
- Integrality argument on `AlgebraicIntegers[G]` (`character_integral` and `MonoidAlgebra.basis`)
  adapted from `proofs/mo-253135.lean` (PR `#206074`, `@kent234535`).
- Defining reduction `R1.H2.R2` (`@jjjojjji`, PR `#283517`), parent reduction `R1` (`@gdyan2022`,
  PR `#178034`), and statement (`@AkiRA-COM-FP`, PR `#43766`).
- Proof assembly and formalization of Case 1 and Itô's theorem (Case 2): `@bdolan02`.
-/

namespace DadeDefectZero

open OMA.S_wp_dade_s_conjecture Subgroup Module Submodule
open scoped BigOperators MonoidAlgebra

/- ### Basic character and integrality helpers -/

private lemma character_integral {G V : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (g : G) : IsIntegral ℤ (ρ.character g) := by
  let f := ρ g
  change IsIntegral ℤ (LinearMap.trace ℂ V f)
  rw [End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits f.charpoly)]
  apply IsIntegral.multiset_sum
  intro z hz
  have he := (End.hasEigenvalue_iff_isRoot_charpoly f z).2 (Polynomial.isRoot_of_mem_roots hz)
  obtain ⟨x, hx⟩ := he.exists_hasEigenvector
  have hf : f ^ orderOf g = 1 := by
    change ρ g ^ orderOf g = 1
    rw [← map_pow, pow_orderOf_eq_one, map_one]
  have hz' : z ^ orderOf g = 1 := by
    apply smul_left_injective ℂ hx.2
    simpa [hf] using (hx.pow_apply (orderOf g)).symm
  refine ⟨Polynomial.X ^ orderOf g - 1,
    (Polynomial.monic_X_pow_sub_C (1 : ℤ) (orderOf_pos g).ne'), ?_⟩
  simp [hz']

private lemma char_eq_of_isConj {G V : Type*} [Group G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) {g h : G} (hc : IsConj g h) :
    ρ.character h = ρ.character g := by
  rw [isConj_iff] at hc
  obtain ⟨c, rfl⟩ := hc
  rw [show c * g * c⁻¹ = c * (g * c⁻¹) by group, ρ.char_mul_comm, mul_assoc, inv_mul_cancel,
    mul_one]

private lemma irredChar_eq_of_isConj {G : Type*} [Group G] (χ : IrreducibleCharacter G)
    {g h : G} (hc : IsConj g h) : χ.values h = χ.values g := by
  obtain ⟨ρ, _, hval⟩ := χ.realized
  rw [hval]
  exact char_eq_of_isConj ρ hc

private lemma irredChar_integral {G : Type*} [Group G] [Fintype G]
    (χ : IrreducibleCharacter G) (g : G) : IsIntegral ℤ (χ.values g) := by
  obtain ⟨ρ, _, hval⟩ := χ.realized
  rw [hval]
  exact character_integral ρ g

private lemma congruent_trans {P : Ideal AlgebraicIntegers} {x y z : ℂ}
    (h1 : Congruent P x y) (h2 : Congruent P y z) : Congruent P x z := by
  rcases h1 with ⟨a, ha, hax⟩
  rcases h2 with ⟨b, hb, hby⟩
  refine ⟨a + b, P.add_mem ha hb, ?_⟩
  push_cast
  rw [hax, hby]
  ring

private lemma sameBlock_trans {G : Type*} [Group G] {P : Ideal AlgebraicIntegers}
    {χ₁ χ₂ χ₃ : IrreducibleCharacter G}
    (h1 : SameBlock P χ₁ χ₂) (h2 : SameBlock P χ₂ χ₃) : SameBlock P χ₁ χ₃ :=
  fun g => congruent_trans (h1 g) (h2 g)

private lemma exists_transport_top {G : Type*} [Group G] (φ : IrreducibleCharacter (⊤ : Subgroup G)) :
    ∃ φ_G : IrreducibleCharacter G,
      φ_G.degree = φ.degree ∧ ∀ g : G, φ_G.values g = φ.values ⟨g, trivial⟩ := by
  obtain ⟨ρ, hρ_irr, hρ_val⟩ := φ.realized
  let e : (⊤ : Subgroup G) ≃* G := Subgroup.topEquiv
  let ρ' : Representation ℂ G (Fin φ.degree → ℂ) := ρ.comp e.symm.toMonoidHom
  let eSub : Subrepresentation ρ ≃o Subrepresentation ρ' :=
    { toFun := fun S =>
        { toSubmodule := S.toSubmodule
          apply_mem_toSubmodule := fun g v hv => S.apply_mem_toSubmodule (e.symm g) hv }
      invFun := fun T =>
        { toSubmodule := T.toSubmodule
          apply_mem_toSubmodule := fun g v hv => by
            simpa [ρ'] using T.apply_mem_toSubmodule (e g) hv }
      left_inv := fun S => by cases S; rfl
      right_inv := fun T => by cases T; rfl
      map_rel_iff' := Iff.rfl }
  have hρ'_irr : ρ'.IsIrreducible := (OrderIso.isSimpleOrder_iff eSub).mp hρ_irr
  refine ⟨⟨φ.degree, φ.positive, ρ'.character, ⟨ρ', hρ'_irr, rfl⟩⟩, rfl, fun g => ?_⟩
  simp only [ρ', Representation.character, hρ_val, e, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom]
  rfl

private lemma restrictedCentralValue_top_eq {G : Type*} [Group G] [Finite G]
    (φ : IrreducibleCharacter (⊤ : Subgroup G)) (φ_G : IrreducibleCharacter G)
    (hdeg : φ_G.degree = φ.degree) (hval : ∀ g : G, φ_G.values g = φ.values ⟨g, trivial⟩) (g : G) :
    restrictedCentralValue ⊤ φ g = centralValue φ_G g := by
  classical
  let : Fintype G := Fintype.ofFinite G
  unfold restrictedCentralValue centralValue
  rw [hdeg]
  congr 1
  have hsum1 :
      (@Finset.sum (⊤ : Subgroup G) ℂ _ (@Finset.univ (⊤ : Subgroup G) (Fintype.ofFinite _))
        (fun h : (⊤ : Subgroup G) =>
          @ite ℂ (IsConj g (h : G)) (Classical.propDecidable _) (φ.values h) 0)) =
      ∑ h : G, if IsConj g h then φ_G.values h else 0 := by
    have h1 :
        (@Finset.sum (⊤ : Subgroup G) ℂ _ (@Finset.univ (⊤ : Subgroup G) (Fintype.ofFinite _))
          (fun h : (⊤ : Subgroup G) =>
            @ite ℂ (IsConj g (h : G)) (Classical.propDecidable _) (φ.values h) 0)) =
        ∑ᶠ h : (⊤ : Subgroup G),
          @ite ℂ (IsConj g (h : G)) (Classical.propDecidable _) (φ.values h) 0 :=
      (@finsum_eq_sum_of_fintype (⊤ : Subgroup G) ℂ _ (Fintype.ofFinite _) _).symm
    have h2 :
        (∑ h : G, if IsConj g h then φ_G.values h else 0) =
        ∑ᶠ h : G, if IsConj g h then φ_G.values h else 0 :=
      (finsum_eq_sum_of_fintype _).symm
    rw [h1, h2]
    rw [← finsum_comp_equiv Subgroup.topEquiv.symm.toEquiv]
    apply finsum_congr
    intro x
    have hx : Subgroup.topEquiv.symm.toEquiv x = ⟨x, trivial⟩ := rfl
    by_cases hc : IsConj g x
    · rw [if_pos (show IsConj g ↑(Subgroup.topEquiv.symm.toEquiv x) from hc), if_pos hc, hx, hval x]
    · rw [if_neg (show ¬ IsConj g ↑(Subgroup.topEquiv.symm.toEquiv x) from hc), if_neg hc]
  rw [hsum1, ← Finset.sum_filter]
  have hcongr : ∑ x ∈ Finset.univ.filter (fun h : G => IsConj g h), φ_G.values x =
      ∑ _x ∈ Finset.univ.filter (fun h : G => IsConj g h), φ_G.values g :=
    Finset.sum_congr rfl (fun x hx => irredChar_eq_of_isConj φ_G (Finset.mem_filter.mp hx).2)
  rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hcard : (Finset.univ.filter (fun h : G => IsConj g h)).card =
      Nat.card {h : G // IsConj g h} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hcard]

/- ### Case 1: Empty chain (`C = []`) via Schur orthogonality mod `P` -/

private lemma case_empty_chain {G : Type} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    {P : Ideal AlgebraicIntegers} (hPmax : P.IsMaximal) (hpP : (p : AlgebraicIntegers) ∈ P)
    {χ ψ : IrreducibleCharacter G} (hχψ : SameBlock P χ ψ) (hψ_def : 0 < defect p ψ)
    (φ : IrreducibleCharacter (⊤ : Subgroup G))
    (hφ_def : defect p φ = 0) (hφ_ind : InducesToBlock P ⊤ φ χ) : False := by
  classical
  let : Fintype G := Fintype.ofFinite G
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨φ_G, hdeg, hval⟩ := exists_transport_top φ
  have hφG_def : defect p φ_G = 0 := by
    have hcard : Nat.card (⊤ : Subgroup G) = Nat.card G := Nat.card_congr Subgroup.topEquiv.toEquiv
    unfold defect at hφ_def ⊢
    rwa [hcard, ← hdeg] at hφ_def
  have hblk_χ : SameBlock P φ_G χ := by
    intro g
    rw [← restrictedCentralValue_top_eq φ φ_G hdeg hval g]
    exact hφ_ind g
  have hblk : SameBlock P φ_G ψ := sameBlock_trans hblk_χ hχψ
  have hdeg_ne : φ_G.degree ≠ ψ.degree := by
    intro heq
    unfold defect at hφG_def hψ_def
    rw [heq] at hφG_def
    omega
  obtain ⟨ρ, hρ_irr, hρ_val⟩ := φ_G.realized
  obtain ⟨σ, hσ_irr, hσ_val⟩ := ψ.realized
  have : ρ.IsIrreducible := hρ_irr
  have : σ.IsIrreducible := hσ_irr
  have hno_equiv : ¬ Nonempty (Representation.Equiv ρ σ) := by
    rintro ⟨e⟩
    have hfr := e.toLinearEquiv.finrank_eq
    simp only [Module.finrank_fin_fun] at hfr
    exact hdeg_ne hfr
  have hG_ne : (Nat.card G : ℂ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := G)).ne'
  let : Invertible (Nat.card G : ℂ) := invertibleOfNonzero hG_ne
  have hsum_self : ∑ g : G, φ_G.values g * φ_G.values g⁻¹ = (Nat.card G : ℂ) := by
    have h := Representation.char_orthonormal ρ ρ
    rw [if_pos ⟨Representation.Equiv.refl ρ⟩, inv_mul_eq_iff_eq_mul₀ hG_ne, mul_one] at h
    simpa [hρ_val] using h
  have hsum_orth : ∑ g : G, ψ.values g * φ_G.values g⁻¹ = 0 := by
    have h := Representation.char_orthonormal σ ρ
    rw [if_neg hno_equiv, inv_mul_eq_iff_eq_mul₀ hG_ne, mul_zero] at h
    simpa [hρ_val, hσ_val] using h
  -- Group sums by conjugacy classes `ConjClasses G`
  let rep : ConjClasses G → G := fun c => Quotient.out c
  have hmk_rep : ∀ c : ConjClasses G, ConjClasses.mk (rep c) = c := fun c => Quotient.out_eq c
  have hclass_sum : ∀ (f : G → ℂ), (∀ g h, IsConj g h → f h = f g) →
      ∑ g : G, f g = ∑ c : ConjClasses G, (Nat.card {h : G // IsConj (rep c) h} : ℂ) * f (rep c) := by
    intro f hf
    rw [← Finset.sum_fiberwise_of_maps_to (g := ConjClasses.mk) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hfilt : Finset.univ.filter (fun g : G => ConjClasses.mk g = c) =
        Finset.univ.filter (fun h : G => IsConj (rep c) h) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      conv_lhs => rw [← hmk_rep c]
      rw [ConjClasses.mk_eq_mk_iff_isConj]
      exact ⟨fun h => h.symm, fun h => h.symm⟩
    rw [hfilt]
    have hconst : ∑ x ∈ Finset.univ.filter (fun h : G => IsConj (rep c) h), f x =
        ∑ _x ∈ Finset.univ.filter (fun h : G => IsConj (rep c) h), f (rep c) :=
      Finset.sum_congr rfl (fun x hx => hf _ _ (Finset.mem_filter.mp hx).2)
    rw [hconst, Finset.sum_const, nsmul_eq_mul]
    congr 1
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hinv_conj : ∀ g h : G, IsConj g h → IsConj g⁻¹ h⁻¹ := by
    intro g h hc
    rw [isConj_iff] at hc ⊢
    obtain ⟨c, rfl⟩ := hc
    exact ⟨c, by group⟩
  have hcf_self : ∑ c : ConjClasses G, centralValue φ_G (rep c) * φ_G.values (rep c)⁻¹ =
      (Nat.card G : ℂ) / (φ_G.degree : ℂ) := by
    have h1 := hclass_sum (fun g => φ_G.values g * φ_G.values g⁻¹) (fun g h hc => by
      rw [irredChar_eq_of_isConj φ_G hc, irredChar_eq_of_isConj φ_G (hinv_conj g h hc)])
    rw [hsum_self] at h1
    have hd_ne : (φ_G.degree : ℂ) ≠ 0 := by exact_mod_cast φ_G.positive.ne'
    rw [eq_div_iff hd_ne, Finset.sum_mul, h1]
    refine Finset.sum_congr rfl fun c _ => ?_
    unfold centralValue
    field_simp [hd_ne]
  have hcf_orth : ∑ c : ConjClasses G, centralValue ψ (rep c) * φ_G.values (rep c)⁻¹ = 0 := by
    have h1 := hclass_sum (fun g => ψ.values g * φ_G.values g⁻¹) (fun g h hc => by
      rw [irredChar_eq_of_isConj ψ hc, irredChar_eq_of_isConj φ_G (hinv_conj g h hc)])
    rw [hsum_orth] at h1
    have hd_ne : (ψ.degree : ℂ) ≠ 0 := by exact_mod_cast ψ.positive.ne'
    apply mul_right_cancel₀ hd_ne
    rw [zero_mul, Finset.sum_mul, h1]
    refine Finset.sum_congr rfl fun c _ => ?_
    unfold centralValue
    field_simp [hd_ne]
  -- Subtracting puts `|G| / φ_G.degree` into the ideal `P`
  have hdiff_eq : (Nat.card G : ℂ) / (φ_G.degree : ℂ) =
      ∑ c : ConjClasses G, (centralValue φ_G (rep c) - centralValue ψ (rep c)) *
        φ_G.values (rep c)⁻¹ := by
    have hsub : ∑ c : ConjClasses G, (centralValue φ_G (rep c) - centralValue ψ (rep c)) *
          φ_G.values (rep c)⁻¹ =
        (∑ c : ConjClasses G, centralValue φ_G (rep c) * φ_G.values (rep c)⁻¹) -
        (∑ c : ConjClasses G, centralValue ψ (rep c) * φ_G.values (rep c)⁻¹) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c _ => by ring
    rw [hsub, hcf_self, hcf_orth, sub_zero]
  choose a haP haval using fun c : ConjClasses G => hblk (rep c)
  let b : ConjClasses G → AlgebraicIntegers := fun c =>
    ⟨φ_G.values (rep c)⁻¹, irredChar_integral φ_G (rep c)⁻¹⟩
  let s : AlgebraicIntegers := ∑ c : ConjClasses G, a c * b c
  have hsP : s ∈ P := P.sum_mem (fun c _ => P.mul_mem_right (b c) (haP c))
  have hs_val : (s : ℂ) = (Nat.card G : ℂ) / (φ_G.degree : ℂ) := by
    rw [hdiff_eq]
    change ((∑ c : ConjClasses G, a c * b c : AlgebraicIntegers) : ℂ) = _
    rw [AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [MulMemClass.coe_mul, haval c]
  -- Deduce `m := |G| / φ_G.degree ∈ ℕ` with `(m : AlgebraicIntegers) ∈ P`
  let q : ℚ := (Nat.card G : ℚ) / (φ_G.degree : ℚ)
  have hqC : (q : ℂ) = (s : ℂ) := by
    rw [hs_val]
    simp [q]
  have hs_int : IsIntegral ℤ (s : ℂ) := s.2
  have hqint : IsIntegral ℤ q :=
    (isIntegral_algebraMap_iff (algebraMap ℚ ℂ).injective).1 (by
      change IsIntegral ℤ (q : ℂ)
      rw [hqC]
      exact hs_int)
  obtain ⟨mZ, hmZ⟩ := IsIntegrallyClosed.isIntegral_iff.1 hqint
  have hmZ_nonneg : 0 ≤ mZ := by
    have hq_nonneg : (0 : ℚ) ≤ q := by positivity
    have h1 : (0 : ℚ) ≤ (mZ : ℚ) := by simpa [← hmZ] using hq_nonneg
    exact_mod_cast h1
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, mZ = (m : ℤ) := ⟨mZ.toNat, (Int.toNat_of_nonneg hmZ_nonneg).symm⟩
  have hm_mul : m * φ_G.degree = Nat.card G := by
    have h1 : (m : ℚ) * (φ_G.degree : ℚ) = (Nat.card G : ℚ) := by
      have hd_ne : (φ_G.degree : ℚ) ≠ 0 := by exact_mod_cast φ_G.positive.ne'
      have hq' : (m : ℚ) = (Nat.card G : ℚ) / (φ_G.degree : ℚ) := by simpa [q] using hmZ
      rw [hq', div_mul_cancel₀ _ hd_ne]
    exact_mod_cast h1
  have hmP : (m : AlgebraicIntegers) ∈ P := by
    have heq : (m : AlgebraicIntegers) = s := by
      apply Subtype.ext
      rw [← hqC, ← hmZ]
      simp
    rwa [heq]
  have hm_pos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · simp only [zero_mul] at hm_mul
      exact absurd hm_mul.symm (Nat.card_pos (α := G)).ne'
    · exact hmpos
  have hndvd_m : ¬ p ∣ m := by
    intro hdvd
    have hv_m : 1 ≤ padicValNat p m :=
      (padicValNat_dvd_iff_le hm_pos.ne').mp (by simpa using hdvd)
    have hv_mul : padicValNat p (Nat.card G) = padicValNat p m + padicValNat p φ_G.degree := by
      rw [← hm_mul, padicValNat.mul hm_pos.ne' φ_G.positive.ne']
    unfold defect at hφG_def
    omega
  have hcop : Nat.Coprime p m := hp.coprime_iff_not_dvd.mpr hndvd_m
  have hbez : (1 : ℤ) = (p : ℤ) * Nat.gcdA p m + (m : ℤ) * Nat.gcdB p m := by
    have h := Nat.gcd_eq_gcd_ab p m
    rw [hcop.gcd_eq_one] at h
    simpa using h
  have hone : (1 : AlgebraicIntegers) ∈ P := by
    have hcast : (1 : AlgebraicIntegers) =
        (p : AlgebraicIntegers) * (Nat.gcdA p m : AlgebraicIntegers) +
        (m : AlgebraicIntegers) * (Nat.gcdB p m : AlgebraicIntegers) := by
      exact_mod_cast hbez
    rw [hcast]
    exact P.add_mem (P.mul_mem_right _ hpP) (P.mul_mem_right _ hmP)
  exact hPmax.ne_top (Ideal.eq_top_iff_one P |>.mpr hone)

/- ### Case 2: Non-empty chain (`C = Q :: L`) via Itô's theorem -/

private lemma exists_common_eigenvector {A V : Type*} [Group A] [Finite A]
    (hcomm : ∀ a b : A, a * b = b * a)
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
    (ρ : Representation ℂ A V) :
    ∃ (lam : A →* ℂ) (v : V), v ≠ 0 ∧ ∀ a : A, ρ a v = lam a • v := by
  classical
  -- Choose a minimal nonzero `A`-invariant subspace `W` of `V`
  let S : Set ℕ := {k | ∃ W : Submodule ℂ V,
    W ≠ ⊥ ∧ (∀ a : A, ∀ w ∈ W, ρ a w ∈ W) ∧ finrank ℂ W = k}
  have hSne : S.Nonempty := ⟨finrank ℂ (⊤ : Submodule ℂ V), ⊤, top_ne_bot, fun _ _ _ => trivial, rfl⟩
  obtain ⟨W, hWne, hWinv, hWdim⟩ := Nat.find_spec hSne
  have hWmin : ∀ U : Submodule ℂ V, U ≤ W → U ≠ ⊥ → (∀ a : A, ∀ u ∈ U, ρ a u ∈ U) → U = W := by
    intro U hUW hUne hUinv
    have hle : finrank ℂ U ≤ finrank ℂ W := Submodule.finrank_mono hUW
    have hge : finrank ℂ W ≤ finrank ℂ U := by
      rw [hWdim]
      exact Nat.find_min' hSne ⟨U, hUne, hUinv, rfl⟩
    exact Submodule.eq_of_le_of_finrank_eq hUW (le_antisymm hle hge)
  have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hWne
  -- Every `a : A` acts on `W` by a scalar `μ a`
  have hscalar : ∀ a : A, ∃ μ : ℂ, ∀ w ∈ W, ρ a w = μ • w := by
    intro a
    let fa : End ℂ W := (ρ a).restrict (fun w hw => hWinv a w hw)
    obtain ⟨μ, heig⟩ := fa.exists_eigenvalue
    obtain ⟨⟨x, hxW⟩, hxeig⟩ := heig.exists_hasEigenvector
    have hx_ne : x ≠ 0 := fun h0 => hxeig.2 (Subtype.ext h0)
    have hx_eq : ρ a x = μ • x := congrArg Subtype.val hxeig.apply_eq_smul
    let E : Submodule ℂ V :=
      { carrier := {w : V | w ∈ W ∧ ρ a w = μ • w}
        add_mem' := fun {u v} hu hv => ⟨W.add_mem hu.1 hv.1, by rw [map_add, hu.2, hv.2, smul_add]⟩
        zero_mem' := ⟨W.zero_mem, by simp⟩
        smul_mem' := fun c {u} hu =>
          ⟨W.smul_mem c hu.1, by rw [map_smul, hu.2, smul_comm]⟩ }
    have hEW : E ≤ W := fun _ hw => hw.1
    have hEne : E ≠ ⊥ := by
      intro hbot
      have hxE : x ∈ E := ⟨hxW, hx_eq⟩
      rw [hbot, Submodule.mem_bot] at hxE
      exact hx_ne hxE
    have hEinv : ∀ b : A, ∀ u ∈ E, ρ b u ∈ E := by
      intro b u hu
      refine ⟨hWinv b u hu.1, ?_⟩
      have hcomm_ab : ρ a (ρ b u) = ρ b (ρ a u) := by
        change (ρ a * ρ b) u = (ρ b * ρ a) u
        rw [← map_mul, ← map_mul, hcomm a b]
      rw [hcomm_ab, hu.2, map_smul]
    have hEeq : E = W := hWmin E hEW hEne hEinv
    exact ⟨μ, fun w hw => (hEeq ▸ hw : w ∈ E).2⟩
  choose μ hμ using hscalar
  obtain ⟨v, hvW, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWne
  let lam : A →* ℂ :=
    { toFun := μ
      map_one' := by
        apply smul_left_injective ℂ hv_ne
        have h1 := hμ 1 v hvW
        simpa using h1.symm
      map_mul' := fun a b => by
        apply smul_left_injective ℂ hv_ne
        have hab := hμ (a * b) v hvW
        have hb := hμ b v hvW
        have ha := hμ a (ρ b v) (hWinv b v hvW)
        rw [map_mul] at hab
        change ρ a (ρ b v) = μ (a * b) • v at hab
        rw [ha, hb, smul_smul] at hab
        exact hab.symm }
  exact ⟨lam, v, hv_ne, fun a => hμ a v hvW⟩

private lemma finset_sup_induction {ι V : Type*} [DecidableEq ι]
    [AddCommGroup V] [Module ℂ V]
    {s : Finset ι} {M : ι → Submodule ℂ V} {P : V → Prop}
    (h0 : P 0) (hmem : ∀ i ∈ s, ∀ y ∈ M i, P y)
    (hadd : ∀ x y, P x → P y → P (x + y)) {v : V} (hv : v ∈ s.sup M) : P v := by
  induction s using Finset.induction_on generalizing v with
  | empty =>
    simp only [Finset.sup_empty, Submodule.mem_bot] at hv
    exact hv ▸ h0
  | insert a s ha ih =>
    rw [Finset.sup_insert, Submodule.mem_sup] at hv
    obtain ⟨x, hx, y, hy, rfl⟩ := hv
    exact hadd x y (hmem a (Finset.mem_insert_self a s) x hx)
      (ih (fun i hi => hmem i (Finset.mem_insert_of_mem hi)) hy)

private lemma mem_finset_sup_of_mem {ι V : Type*} [AddCommGroup V] [Module ℂ V]
    {s : Finset ι} {M : ι → Submodule ℂ V}
    {i : ι} (hi : i ∈ s) {v : V} (hv : v ∈ M i) : v ∈ s.sup M :=
  (Finset.le_sup hi : M i ≤ s.sup M) hv

private lemma finrank_map_of_injective {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (f : V →ₗ[ℂ] W) (hf : Function.Injective f) (M : Submodule ℂ V) :
    finrank ℂ (M.map f) = finrank ℂ M := by
  have heq : M.map f = LinearMap.range (f.comp M.subtype) := by
    ext x
    simp [Submodule.mem_map, LinearMap.mem_range]
  rw [heq]
  exact LinearMap.finrank_range_of_inj (hf.comp Subtype.val_injective)

private lemma subrep_ext {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ G V} {U₁ U₂ : Subrepresentation ρ}
    (h : U₁.toSubmodule = U₂.toSubmodule) : U₁ = U₂ := by
  cases U₁; cases U₂; cases h; rfl

private lemma finrank_finset_sup_le_sum {ι V : Type*} [DecidableEq ι]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (s : Finset ι) (M : ι → Submodule ℂ V) :
    finrank ℂ ↥(s.sup M) ≤ ∑ i ∈ s, finrank ℂ (M i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sup_insert, Finset.sum_insert ha]
    have h := Submodule.finrank_sup_add_finrank_inf_eq (M a) (s.sup M)
    omega

private lemma finrank_finset_sup_eq_sum {ι V : Type*} [DecidableEq ι]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (s : Finset ι) (M : ι → Submodule ℂ V)
    (hind : ∀ t ⊆ s, ∀ a ∈ s, a ∉ t → M a ⊓ t.sup M = ⊥) :
    finrank ℂ ↥(s.sup M) = ∑ i ∈ s, finrank ℂ (M i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sup_insert, Finset.sum_insert ha]
    have hinf : M a ⊓ s.sup M = ⊥ :=
      hind s (Finset.subset_insert a s) a (Finset.mem_insert_self a s) ha
    have h := Submodule.finrank_sup_add_finrank_inf_eq (M a) (s.sup M)
    rw [hinf, finrank_bot, add_zero] at h
    rw [h, ih (fun t ht b hb hbt =>
      hind t (ht.trans (Finset.subset_insert a s)) b (Finset.mem_insert_of_mem hb) hbt)]

private lemma eigenspaces_disjoint {A V : Type*} [Group A]
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ A V)
    (eig : (A →* ℂ) → Submodule ℂ V)
    (heig : ∀ μ v, v ∈ eig μ ↔ ∀ a : A, ρ a v = μ a • v) :
    ∀ (t : Finset (A →* ℂ)) (μ : A →* ℂ), μ ∉ t → eig μ ⊓ t.sup eig = ⊥ := by
  classical
  intro t
  induction t using Finset.induction_on with
  | empty => intro μ _; simp
  | insert ν t hνt ih =>
    intro μ hμ
    have hμne : μ ≠ ν := fun h => hμ (h ▸ Finset.mem_insert_self ν t)
    have hμt : μ ∉ t := fun h => hμ (Finset.mem_insert_of_mem h)
    rw [Finset.sup_insert, eq_bot_iff]
    intro v ⟨hvμ, hvsup⟩
    change v ∈ eig μ at hvμ
    change v ∈ eig ν ⊔ t.sup eig at hvsup
    rw [Submodule.mem_sup] at hvsup
    obtain ⟨w, hwν, u, hut, rfl⟩ := hvsup
    have hne : ∃ a : A, μ a ≠ ν a := by
      by_contra hall
      push Not at hall
      exact hμne (MonoidHom.ext hall)
    obtain ⟨a, ha⟩ := hne
    -- Apply `ρ a - ν a • id` to `w + u ∈ eig μ`
    have hmem_eig : ρ a (w + u) - ν a • (w + u) = (μ a - ν a) • (w + u) := by
      rw [(heig μ (w + u)).mp hvμ a, sub_smul]
    have hwu_eval : ρ a (w + u) - ν a • (w + u) = ρ a u - ν a • u := by
      rw [map_add, (heig ν w).mp hwν a, smul_add]
      abel
    have hinv_t : ∀ x ∈ t.sup eig, ρ a x ∈ t.sup eig := by
      intro x hx
      refine finset_sup_induction (P := fun v => ρ a v ∈ t.sup eig) (by simp)
        (fun i hi y hy => ?_)
        (fun y z hy hz => by rw [map_add]; exact Submodule.add_mem _ hy hz) hx
      rw [(heig i y).mp hy a]
      exact Submodule.smul_mem _ _ (mem_finset_sup_of_mem hi hy)
    have h1 : (μ a - ν a) • (w + u) ∈ t.sup eig := by
      rw [← hmem_eig, hwu_eval]
      exact Submodule.sub_mem _ (hinv_t u hut) (Submodule.smul_mem _ _ hut)
    have h2 : w + u ∈ t.sup eig := by
      have hne0 : μ a - ν a ≠ 0 := sub_ne_zero.mpr ha
      simpa [smul_smul, inv_mul_cancel₀ hne0] using Submodule.smul_mem _ (μ a - ν a)⁻¹ h1
    have h3 : w + u ∈ eig μ ⊓ t.sup eig := ⟨hvμ, h2⟩
    rw [ih μ hμt] at h3
    exact h3

private lemma irred_degree_dvd_index_of_scalar_subgroup {T V : Type*} [Group T] [Fintype T]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
    (ρ : Representation ℂ T V) [ρ.IsIrreducible]
    (A : Subgroup T) (lam : A →* ℂ) (hscalar : ∀ a : A, ∀ v : V, ρ (a : T) v = lam a • v) :
    finrank ℂ V ∣ A.index := by
  classical
  let R := AlgebraicIntegers
  let F : R[T] →+* End ℂ V :=
    ρ.asAlgebraHom.toRingHom.comp (MonoidAlgebra.mapRingHom T R.val.toRingHom)
  -- First compute `F z` on the full group sum `z = ∑ t : T, χ(t⁻¹) [t]`
  let z : R[T] := ∑ t : T, MonoidAlgebra.single t ⟨ρ.character t⁻¹, character_integral ρ t⁻¹⟩
  have hz : F z = ∑ t : T, ρ.character t⁻¹ • ρ t := by
    simp [F, z, Representation.asAlgebraHom, MonoidAlgebra.lift_single]
  have hcomm (h : T) : F z * ρ h = ρ h * F z := by
    rw [hz, Finset.sum_mul, Finset.mul_sum]
    refine (Equiv.sum_comp (Equiv.mulLeft h) (fun t : T ↦ ρ.character t⁻¹ • ρ t * ρ h)).symm.trans ?_
    refine (Finset.sum_congr rfl fun t _ ↦ ?_).trans
      ((Equiv.sum_comp (Equiv.mulRight h) (fun t : T ↦ ρ h * (ρ.character t⁻¹ • ρ t))).trans rfl)
    rw [smul_mul_assoc, mul_smul_comm, ← map_mul, ← map_mul]
    change ρ.character (h * t)⁻¹ • ρ (h * t * h) = ρ.character (t * h)⁻¹ • ρ (h * (t * h))
    simp only [mul_inv_rev, mul_assoc]
    rw [ρ.char_mul_comm (t⁻¹) (h⁻¹)]
  let I : Representation.IntertwiningMap ρ ρ :=
    { toLinearMap := F z
      isIntertwining' := hcomm }
  obtain ⟨c, hc⟩ := Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
    |>.2 I
  have heq_full : algebraMap ℂ (End ℂ V) c = F z :=
    congrArg Representation.IntertwiningMap.toLinearMap hc
  have hT_ne : (Nat.card T : ℂ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := T)).ne'
  let : Invertible (Nat.card T : ℂ) := invertibleOfNonzero hT_ne
  have hsum : ∑ t : T, ρ.character t * ρ.character t⁻¹ = (Fintype.card T : ℂ) := by
    have h := Representation.char_orthonormal ρ ρ
    rw [if_pos ⟨Representation.Equiv.refl ρ⟩, inv_mul_eq_iff_eq_mul₀ hT_ne, mul_one,
      ← Fintype.card_eq_nat_card] at h
    exact h
  have htrace := congrArg (LinearMap.trace ℂ V) heq_full
  rw [hz, map_sum] at htrace
  have hcmul : c * (finrank ℂ V : ℂ) = (Fintype.card T : ℂ) := by
    rw [← hsum]
    simpa [Algebra.algebraMap_eq_smul_one, LinearMap.trace_one, Representation.character,
      smul_eq_mul, mul_comm] using htrace
  -- Now show the summand `ρ.character t⁻¹ • ρ t` is constant on left cosets `t * a` (`a ∈ A`)
  have hcoset_inv : ∀ (t : T) (a : A),
      ρ.character (t * (a : T))⁻¹ • ρ (t * (a : T)) = ρ.character t⁻¹ • ρ t := by
    intro t a
    have hρa : ρ (a : T) = lam a • (1 : End ℂ V) := by
      ext v; simp [hscalar a v]
    have hρainv : ρ ((a : T)⁻¹) = lam a⁻¹ • (1 : End ℂ V) := by
      have ha' : (a : T)⁻¹ = ((a⁻¹ : A) : T) := rfl
      rw [ha']; ext v; exact hscalar a⁻¹ v
    have hρ_ta : ρ (t * (a : T)) = lam a • ρ t := by
      rw [map_mul, hρa, mul_smul_comm, mul_one]
    have hch_ta : ρ.character (t * (a : T))⁻¹ = lam a⁻¹ * ρ.character t⁻¹ := by
      simp only [Representation.character, mul_inv_rev, map_mul, hρainv, smul_mul_assoc, one_mul,
        map_smul, smul_eq_mul]
    rw [hch_ta, hρ_ta, smul_smul]
    have hlam_mul : lam a⁻¹ * lam a = 1 := by
      rw [← map_mul, inv_mul_cancel, map_one]
    rw [show lam a⁻¹ * ρ.character t⁻¹ * lam a = (lam a⁻¹ * lam a) * ρ.character t⁻¹ by ring,
      hlam_mul, one_mul]
  -- Partition `T ≃ (T ⧸ A) × A` via `q.out * a`
  let eCoset : (T ⧸ A) × A ≃ T :=
    { toFun := fun p => p.1.out * (p.2 : T)
      invFun := fun t =>
        let q : T ⧸ A := QuotientGroup.mk t
        have hmem : q.out⁻¹ * t ∈ A := by
          have hq : (QuotientGroup.mk q.out : T ⧸ A) = QuotientGroup.mk t := Quotient.out_eq q
          exact QuotientGroup.leftRel_apply.mp (Quotient.exact hq)
        (q, ⟨q.out⁻¹ * t, hmem⟩)
      left_inv := fun ⟨q, a⟩ => by
        have hq : (QuotientGroup.mk (q.out * (a : T)) : T ⧸ A) = q := by
          calc (QuotientGroup.mk (q.out * (a : T)) : T ⧸ A)
              = QuotientGroup.mk q.out := QuotientGroup.eq.mpr (by
                  rw [mul_inv_rev, inv_mul_cancel_right]; exact A.inv_mem a.2)
            _ = q := Quotient.out_eq q
        refine Prod.ext hq ?_
        apply Subtype.ext
        dsimp only
        rw [hq]
        group
      right_inv := fun t => by
        dsimp only
        group }
  let zR : R[T] := ∑ q : T ⧸ A,
    MonoidAlgebra.single q.out ⟨ρ.character q.out⁻¹, character_integral ρ q.out⁻¹⟩
  have hzR : F zR = ∑ q : T ⧸ A, ρ.character q.out⁻¹ • ρ q.out := by
    simp [F, zR, Representation.asAlgebraHom, MonoidAlgebra.lift_single]
  have hscale : F z = (Fintype.card A : ℂ) • F zR := by
    rw [hz, hzR, ← Equiv.sum_comp eCoset, Fintype.sum_prod_type]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hinner : ∑ a : A, ρ.character (q.out * (a : T))⁻¹ • ρ (q.out * (a : T)) =
        ∑ _a : A, ρ.character q.out⁻¹ • ρ q.out :=
      Finset.sum_congr rfl (fun a _ => hcoset_inv q.out a)
    have hnsmul : ∀ (n : ℕ) (x : End ℂ V), n • x = (n : ℂ) • x := by
      intro n x
      induction n with
      | zero => simp
      | succ n ih => rw [succ_nsmul, ih, Nat.cast_succ, add_smul, one_smul]
    change ∑ a : A, ρ.character (q.out * (a : T))⁻¹ • ρ (q.out * (a : T)) =
        (Fintype.card A : ℂ) • (ρ.character q.out⁻¹ • ρ q.out)
    rw [hinner, Finset.sum_const, Finset.card_univ, hnsmul]
  have hcard_mul : Fintype.card T = Fintype.card (T ⧸ A) * Fintype.card A := by
    rw [← Fintype.card_prod]
    exact Fintype.card_congr eCoset.symm
  have hA_ne : (Fintype.card A : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  have hd_ne : (finrank ℂ V : ℂ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := ℂ) (M := V)).ne'
  let qRat : ℚ := (Fintype.card (T ⧸ A) : ℚ) / (finrank ℂ V : ℚ)
  have hqR_eq : algebraMap ℂ (End ℂ V) (qRat : ℂ) = F zR := by
    have hmulA : (Fintype.card A : ℂ) • algebraMap ℂ (End ℂ V) (qRat : ℂ) =
        (Fintype.card A : ℂ) • F zR := by
      rw [← hscale, ← heq_full]
      have hsc : (Fintype.card A : ℂ) * (qRat : ℂ) = c := by
        apply mul_right_cancel₀ hd_ne
        rw [hcmul, hcard_mul]
        push_cast [qRat]
        field_simp [hd_ne]
      rw [Algebra.smul_def, ← map_mul, hsc]
    exact smul_right_injective (End ℂ V) hA_ne hmulA
  have hint_q : IsIntegral ℤ (qRat : ℂ) := by
    have : Module.Finite R R[T] := Module.Finite.of_basis (MonoidAlgebra.basis T R)
    have hi : IsIntegral ℤ zR := isIntegral_trans zR (IsIntegral.of_finite R zR)
    refine (isIntegral_algebraMap_iff (FaithfulSMul.algebraMap_injective ℂ (End ℂ V))).1 ?_
    rw [hqR_eq]
    exact map_isIntegral_int F hi
  have hqint : IsIntegral ℤ qRat :=
    (isIntegral_algebraMap_iff (algebraMap ℚ ℂ).injective).1 hint_q
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.1 hqint
  have hdiv : (finrank ℂ V : ℤ) ∣ (Fintype.card (T ⧸ A) : ℤ) := by
    refine ⟨m, ?_⟩
    have h1 : (m : ℚ) * (finrank ℂ V : ℚ) = (Fintype.card (T ⧸ A) : ℚ) := by
      have hq' : (m : ℚ) = (Fintype.card (T ⧸ A) : ℚ) / (finrank ℂ V : ℚ) := by
        simpa [qRat] using hm
      rw [hq', div_mul_cancel₀ _ (by exact_mod_cast (Module.finrank_pos (R := ℂ) (M := V)).ne')]
    have h2 : m * (finrank ℂ V : ℤ) = (Fintype.card (T ⧸ A) : ℤ) := by exact_mod_cast h1
    linarith
  have hdiv_nat : finrank ℂ V ∣ Fintype.card (T ⧸ A) := by exact_mod_cast hdiv
  simpa [Subgroup.index_eq_card, Nat.card_eq_fintype_card] using hdiv_nat

private lemma ito_divisibility {H V : Type*} [Group H] [Fintype H]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
    (ρ : Representation ℂ H V) [ρ.IsIrreducible]
    (A : Subgroup H) [hAnorm : A.Normal] (hAcomm : ∀ a b : A, a * b = b * a) :
    finrank ℂ V * Nat.card A ∣ Nat.card H := by
  classical
  -- Step 1: find a linear character `lam : A →* ℂ` with nonzero eigenspace
  obtain ⟨lam, v0, hv0_ne, hv0_eig⟩ := exists_common_eigenvector hAcomm (ρ.comp A.subtype)
  -- Conjugation action of `H` on `A →* ℂ`: `(h • μ) a = μ (h⁻¹ * a * h)`
  let conjA : H → A →* A := fun h =>
    { toFun := fun a => ⟨h⁻¹ * (a : H) * h, hAnorm.conj_mem' (a : H) a.2 h⟩
      map_one' := by apply Subtype.ext; simp
      map_mul' := fun a b => by apply Subtype.ext; dsimp; group }
  let act : H → (A →* ℂ) → (A →* ℂ) := fun h μ => μ.comp (conjA h)
  let : MulAction H (A →* ℂ) :=
    { smul := act
      one_smul := fun μ => by
        ext a
        change μ ⟨1⁻¹ * (a : H) * 1, _⟩ = μ a
        congr 1; apply Subtype.ext; simp
      mul_smul := fun h1 h2 μ => by
        ext a
        change μ ⟨(h1 * h2)⁻¹ * (a : H) * (h1 * h2), _⟩ =
          μ ⟨h2⁻¹ * (h1⁻¹ * (a : H) * h1) * h2, _⟩
        congr 1; apply Subtype.ext; dsimp; group }
  -- Eigenspaces `eig μ`
  let eig : (A →* ℂ) → Submodule ℂ V := fun μ =>
    { carrier := {v : V | ∀ a : A, ρ (a : H) v = μ a • v}
      add_mem' := fun {x y} hx hy a => by rw [map_add, hx a, hy a, smul_add]
      zero_mem' := fun a => by simp
      smul_mem' := fun c {x} hx a => by rw [map_smul, hx a, smul_comm] }
  have heig_iff : ∀ μ v, v ∈ eig μ ↔ ∀ a : A, ρ (a : H) v = μ a • v := fun _ _ => Iff.rfl
  have hmap_eig : ∀ (h : H) (μ : A →* ℂ) (v : V), v ∈ eig μ → ρ h v ∈ eig (h • μ) := by
    intro h μ v hv a
    have hha : (a : H) * h = h * (conjA h a : H) := by dsimp [conjA]; group
    calc ρ (a : H) (ρ h v) = (ρ (a : H) * ρ h) v := rfl
      _ = ρ ((a : H) * h) v := by rw [← map_mul]
      _ = ρ (h * (conjA h a : H)) v := by rw [hha]
      _ = ρ h (ρ (conjA h a : H) v) := by rw [map_mul]; rfl
      _ = ρ h (μ (conjA h a) • v) := by rw [hv (conjA h a)]
      _ = (h • μ) a • ρ h v := by rw [map_smul]; rfl
  have hmap_eig_eq : ∀ (h : H) (μ : A →* ℂ), (eig μ).map (ρ h) = eig (h • μ) := by
    intro h μ
    apply le_antisymm
    · rintro _ ⟨v, hv, rfl⟩
      exact hmap_eig h μ v hv
    · intro w hw
      refine ⟨ρ h⁻¹ w, ?_, ?_⟩
      · have h1 := hmap_eig h⁻¹ (h • μ) w hw
        simpa [inv_smul_smul] using h1
      · change (ρ h * ρ h⁻¹) w = w
        rw [← map_mul, mul_inv_cancel, map_one]; rfl
  -- Orbit finset `O` and inertia subgroup `T = stabilizer H lam`
  let T : Subgroup H := MulAction.stabilizer H lam
  have hAT : A ≤ T := by
    intro a ha
    change act a lam = lam
    ext b
    change lam ⟨a⁻¹ * (b : H) * a, _⟩ = lam b
    have hcomm_ab : (⟨a⁻¹ * (b : H) * a, hAnorm.conj_mem' (b : H) b.2 a⟩ : A) = b := by
      apply Subtype.ext
      have hc := congrArg Subtype.val (hAcomm ⟨a, ha⟩ b)
      dsimp at hc ⊢
      calc a⁻¹ * (b : H) * a = a⁻¹ * (a * (b : H)) := by rw [mul_assoc, ← hc]
        _ = (b : H) := by group
    rw [hcomm_ab]
  let O : Finset (A →* ℂ) := Finset.univ.image (fun h : H => h • lam)
  have hO_mem : ∀ μ, μ ∈ O ↔ ∃ h : H, h • lam = μ := by
    intro μ; simp [O]
  have hlamO : lam ∈ O := (hO_mem lam).mpr ⟨1, one_smul H lam⟩
  have hVlam_ne : eig lam ≠ ⊥ := by
    intro hbot
    have hv : v0 ∈ eig lam := hv0_eig
    rw [hbot, Submodule.mem_bot] at hv
    exact hv0_ne hv
  -- `O.sup eig = ⊤` by irreducibility of `ρ`
  have hO_inv : ∀ h : H, ∀ v ∈ O.sup eig, ρ h v ∈ O.sup eig := by
    intro h v hv
    refine finset_sup_induction (P := fun v => ρ h v ∈ O.sup eig) (by simp)
      (fun μ hμ y hy => ?_)
      (fun y z hy hz => by rw [map_add]; exact Submodule.add_mem _ hy hz) hv
    obtain ⟨g, rfl⟩ := (hO_mem μ).mp hμ
    have hmem : h • (g • lam) ∈ O := (hO_mem _).mpr ⟨h * g, by rw [mul_smul]⟩
    exact mem_finset_sup_of_mem hmem (hmap_eig h (g • lam) y hy)
  let S_sub : Subrepresentation ρ :=
    { toSubmodule := O.sup eig
      apply_mem_toSubmodule := hO_inv }
  have hS_ne : S_sub ≠ ⊥ := by
    intro hbot
    apply hVlam_ne
    rw [eq_bot_iff]
    intro v hv
    have hvS : v ∈ S_sub.toSubmodule := mem_finset_sup_of_mem hlamO hv
    rw [hbot] at hvS
    exact hvS
  have hS_top : S_sub = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top S_sub).resolve_left hS_ne
  have hO_sup_top : O.sup eig = ⊤ := congrArg Subrepresentation.toSubmodule hS_top
  -- Dimension formula `finrank ℂ V = O.card * finrank ℂ (eig lam)`
  have hdim_eq : ∀ μ ∈ O, finrank ℂ (eig μ) = finrank ℂ (eig lam) := by
    intro μ hμ
    obtain ⟨h, rfl⟩ := (hO_mem μ).mp hμ
    rw [← hmap_eig_eq h lam]
    have hinj : Function.Injective (ρ h) := by
      intro x y hxy
      have := congrArg (ρ h⁻¹) hxy
      change (ρ h⁻¹ * ρ h) x = (ρ h⁻¹ * ρ h) y at this
      rw [← map_mul, inv_mul_cancel, map_one] at this
      exact this
    exact finrank_map_of_injective (ρ h) hinj (eig lam)
  have hind : ∀ t ⊆ O, ∀ μ ∈ O, μ ∉ t → eig μ ⊓ t.sup eig = ⊥ :=
    fun t _ μ _ hμt => eigenspaces_disjoint (ρ.comp A.subtype) eig heig_iff t μ hμt
  have hfinrank_V : finrank ℂ V = O.card * finrank ℂ (eig lam) := by
    have h1 := finrank_finset_sup_eq_sum O eig hind
    rw [hO_sup_top, finrank_top] at h1
    rw [h1, Finset.sum_congr rfl (fun μ hμ => hdim_eq μ hμ), Finset.sum_const, smul_eq_mul]
  -- `O.card = T.index`
  have hO_card : O.card = T.index := by
    have heq1 : O.card = Nat.card (MulAction.orbit H lam) := by
      rw [← Fintype.card_coe O, ← Nat.card_eq_fintype_card]
      refine Nat.card_congr
        { toFun := fun ⟨μ, hμ⟩ => ⟨μ, (hO_mem μ).mp hμ⟩
          invFun := fun ⟨μ, hμ⟩ => ⟨μ, (hO_mem μ).mpr hμ⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
    rw [heq1, Subgroup.index_eq_card]
    exact Nat.card_congr (MulAction.orbitEquivQuotientStabilizer H lam)
  -- Restrict `ρ` to `T` on `eig lam` and prove irreducibility
  have hT_inv : ∀ t : T, ∀ w ∈ eig lam, ρ (t : H) w ∈ eig lam := by
    intro t w hw
    have ht : (t : H) • lam = lam := t.2
    rw [← ht]
    exact hmap_eig (t : H) lam w hw
  let ρT : Representation ℂ T (eig lam) :=
    { toFun := fun t => (ρ (t : H)).restrict (fun w hw => hT_inv t w hw)
      map_one' := by ext ⟨w, hw⟩; simp
      map_mul' := fun t1 t2 => by ext ⟨w, hw⟩; simp [map_mul] }
  have hρT_irr : ρT.IsIrreducible := by
    have : Nontrivial (Subrepresentation ρT) := by
      refine ⟨⊥, ⊤, fun h => hVlam_ne ?_⟩
      have h1 := congrArg Subrepresentation.toSubmodule h
      change (⊥ : Submodule ℂ (eig lam)) = ⊤ at h1
      rw [eq_bot_iff]
      intro v hv
      have h2 : (⟨v, hv⟩ : eig lam) ∈ (⊤ : Submodule ℂ (eig lam)) := trivial
      rw [← h1, Submodule.mem_bot] at h2
      exact congrArg Subtype.val h2
    refine ⟨fun U => ?_⟩
    by_cases hUbot : U = ⊥
    · exact Or.inl hUbot
    · right
      let W : Submodule ℂ V := U.toSubmodule.map (eig lam).subtype
      have hW_le : W ≤ eig lam := Submodule.map_subtype_le (eig lam) U.toSubmodule
      have hW_ne : W ≠ ⊥ := by
        intro hbot
        apply hUbot
        apply subrep_ext
        change U.toSubmodule = ⊥
        rw [eq_bot_iff]
        intro x hx
        have hxW : (x : V) ∈ W := ⟨x, hx, rfl⟩
        rw [hbot, Submodule.mem_bot] at hxW
        rw [Submodule.mem_bot]
        exact Subtype.ext hxW
      have hW_Tinv : ∀ t : T, W.map (ρ (t : H)) = W := by
        intro t
        apply le_antisymm
        · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
          exact ⟨ρT t x, U.apply_mem_toSubmodule t hx, rfl⟩
        · rintro _ ⟨x, hx, rfl⟩
          refine ⟨(ρT t⁻¹ x : V), ⟨ρT t⁻¹ x, U.apply_mem_toSubmodule t⁻¹ hx, rfl⟩, ?_⟩
          change (ρ (t : H) * ρ (t : H)⁻¹) (x : V) = (x : V)
          rw [← map_mul, mul_inv_cancel, map_one]; rfl
      -- Well-defined translates `W_μ = W.map (ρ h)` for `h • lam = μ`
      choose hrep hhrep using fun μ : O => (hO_mem μ.1).mp μ.2
      let Wμ : O → Submodule ℂ V := fun μ => W.map (ρ (hrep μ))
      have hWμ_eq : ∀ (h : H) (μ : O), h • lam = μ.1 → W.map (ρ h) = Wμ μ := by
        intro h μ hμ
        have ht : (hrep μ)⁻¹ * h ∈ T := by
          change ((hrep μ)⁻¹ * h) • lam = lam
          rw [mul_smul, hμ, ← hhrep μ, inv_smul_smul]
        have hcomp : ρ h = ρ (hrep μ) ∘ₗ ρ ((hrep μ)⁻¹ * h) := by
          ext v; change ρ h v = (ρ (hrep μ) * ρ ((hrep μ)⁻¹ * h)) v
          rw [← map_mul, mul_inv_cancel_left]
        rw [hcomp, Submodule.map_comp, hW_Tinv ⟨(hrep μ)⁻¹ * h, ht⟩]
      let Wtot : Submodule ℂ V := Finset.univ.sup Wμ
      have hWtot_inv : ∀ h : H, ∀ v ∈ Wtot, ρ h v ∈ Wtot := by
        intro h v hv
        refine finset_sup_induction (P := fun v => ρ h v ∈ Wtot) (by simp)
          (fun μ _ y hy => ?_)
          (fun y z hy hz => by rw [map_add]; exact Submodule.add_mem _ hy hz) hv
        have hmemO : h • μ.1 ∈ O := (hO_mem _).mpr ⟨h * hrep μ, by rw [mul_smul, hhrep μ]⟩
        let μ' : O := ⟨h • μ.1, hmemO⟩
        have hy' : ρ h y ∈ W.map (ρ (h * hrep μ)) := by
          rcases hy with ⟨w, hw, rfl⟩
          exact ⟨w, hw, by rw [map_mul]; rfl⟩
        rw [hWμ_eq (h * hrep μ) μ' (by rw [mul_smul, hhrep μ])] at hy'
        exact mem_finset_sup_of_mem (Finset.mem_univ μ') hy'
      let Wsub : Subrepresentation ρ :=
        { toSubmodule := Wtot
          apply_mem_toSubmodule := hWtot_inv }
      have hWsub_ne : Wsub ≠ ⊥ := by
        intro hbot
        apply hW_ne
        rw [eq_bot_iff]
        intro w hw
        have hw1 : w ∈ Wμ ⟨lam, hlamO⟩ := by
          rw [← hWμ_eq 1 ⟨lam, hlamO⟩ (one_smul H lam)]
          exact ⟨w, hw, by simp⟩
        have hw2 : w ∈ Wsub.toSubmodule := mem_finset_sup_of_mem (Finset.mem_univ (⟨lam, hlamO⟩ : O)) hw1
        rw [hbot] at hw2
        exact hw2
      have hWtot_top : Wtot = ⊤ :=
        congrArg Subrepresentation.toSubmodule ((IsSimpleOrder.eq_bot_or_eq_top Wsub).resolve_left hWsub_ne)
      -- Compare dimensions: `O.card * finrank (eig lam) = finrank Wtot ≤ O.card * finrank W`
      have hdim_Wμ : ∀ μ : O, finrank ℂ (Wμ μ) = finrank ℂ W := by
        intro μ
        have hinj : Function.Injective (ρ (hrep μ)) := by
          intro x y hxy
          have := congrArg (ρ (hrep μ)⁻¹) hxy
          change (ρ (hrep μ)⁻¹ * ρ (hrep μ)) x = (ρ (hrep μ)⁻¹ * ρ (hrep μ)) y at this
          rw [← map_mul, inv_mul_cancel, map_one] at this
          exact this
        exact finrank_map_of_injective (ρ (hrep μ)) hinj W
      have hle_sum := finrank_finset_sup_le_sum Finset.univ Wμ
      change finrank ℂ ↥Wtot ≤ _ at hle_sum
      rw [hWtot_top, finrank_top, hfinrank_V,
        Finset.sum_congr rfl (fun μ _ => hdim_Wμ μ), Finset.sum_const, Finset.card_univ,
        Fintype.card_coe O, smul_eq_mul] at hle_sum
      have hOpos : 0 < O.card := Finset.card_pos.mpr ⟨lam, hlamO⟩
      have hW_ge : finrank ℂ (eig lam) ≤ finrank ℂ W := Nat.le_of_mul_le_mul_left hle_sum hOpos
      have hW_eq : W = eig lam :=
        Submodule.eq_of_le_of_finrank_eq hW_le (le_antisymm (Submodule.finrank_mono hW_le) hW_ge)
      apply subrep_ext
      change U.toSubmodule = ⊤
      rw [eq_top_iff]
      intro x _
      have hxW : (x : V) ∈ W := hW_eq.symm ▸ x.2
      rcases hxW with ⟨y, hy, hxy⟩
      have : y = x := Subtype.ext hxy
      exact this ▸ hy
  -- Apply scalar-subgroup Frobenius divisibility on `(T, A_T, ρT)`
  have : ρT.IsIrreducible := hρT_irr
  have : Nontrivial (eig lam) := Submodule.nontrivial_iff_ne_bot.mpr hVlam_ne
  let A_T : Subgroup T := A.subgroupOf T
  let lam_T : A_T →* ℂ :=
    { toFun := fun a => lam ⟨(a : T), a.2⟩
      map_one' := lam.map_one
      map_mul' := fun a b => lam.map_mul ⟨(a : T), a.2⟩ ⟨(b : T), b.2⟩ }
  have hAT_scalar : ∀ (a : A_T) (v : eig lam), ρT (a : T) v = lam_T a • v := by
    intro a v
    apply Subtype.ext
    exact v.2 ⟨(a : T), a.2⟩
  have hdiv_T : finrank ℂ (eig lam) ∣ A_T.index :=
    irred_degree_dvd_index_of_scalar_subgroup ρT A_T lam_T hAT_scalar
  -- Combine `finrank V = T.index * finrank (eig lam)` and `finrank (eig lam) ∣ A_T.index`
  have hcard_AT : Nat.card A_T = Nat.card A := by
    refine Nat.card_congr ?_
    exact
      { toFun := fun a => ⟨(a : T), a.2⟩
        invFun := fun a => ⟨⟨a.1, hAT a.2⟩, a.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hlag_T : A_T.index * Nat.card A_T = Nat.card T := Subgroup.index_mul_card A_T
  have hlag_H : T.index * Nat.card T = Nat.card H := Subgroup.index_mul_card T
  obtain ⟨k, hk⟩ := hdiv_T
  refine ⟨k, ?_⟩
  calc Nat.card H = T.index * Nat.card T := hlag_H.symm
    _ = T.index * (A_T.index * Nat.card A_T) := by rw [hlag_T]
    _ = T.index * (finrank ℂ (eig lam) * k * Nat.card A) := by rw [hk, hcard_AT]
    _ = T.index * finrank ℂ (eig lam) * Nat.card A * k := by ring
    _ = finrank ℂ V * Nat.card A * k := by rw [hfinrank_V, hO_card]

private lemma case_nonempty_chain {G : Type} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    {Q : Subgroup G} {L : List (Subgroup G)}
    (hC : IsPChain p (Q :: L))
    (hCnorm : ∀ A ∈ Q :: L, ∀ B ∈ Q :: L, B ≤ normalizer (A : Set G))
    (φ : IrreducibleCharacter (chainNormalizer (Q :: L)))
    (hφ_def : defect p φ = 0) : False := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let H := chainNormalizer (Q :: L)
  let : Fintype H := Fintype.ofFinite H
  have hQmem : Q ∈ Q :: L := List.mem_cons_self ..
  have hQne : Q ≠ ⊥ := (hC.2 Q hQmem).1
  have hQp : IsPGroup p Q := (hC.2 Q hQmem).2
  have hQleH : Q ≤ H := by
    intro q hq
    rw [OMA.R_wp_dade_s_conjecture_R1_H2_R2.stab]
    intro B hB
    exact hCnorm B hB Q hQmem hq
  have hHleN : H ≤ normalizer (Q : Set G) := by
    intro h hh
    exact (OMA.R_wp_dade_s_conjecture_R1_H2_R2.stab (Q :: L) h).mp hh Q hQmem
  let Q_H : Subgroup H := Q.subgroupOf H
  have hQH_norm : Q_H.Normal := by
    refine ⟨fun q hq h => ?_⟩
    have hh : (h : G) ∈ normalizer (Q : Set G) := hHleN h.2
    have hmem : (h : G) * (q : G) * (h : G)⁻¹ ∈ Q := (Subgroup.mem_normalizer_iff.mp hh (q : G)).mp hq
    exact hmem
  have hQH_p : IsPGroup p Q_H := by
    have e : Q_H ≃* Q :=
      { toFun := fun x => ⟨(x : H), x.2⟩
        invFun := fun x => ⟨⟨x.1, hQleH x.2⟩, x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl }
    exact hQp.of_surjective e.symm.toMonoidHom e.symm.surjective
  have hQH_nt : Nontrivial Q_H := by
    have hQnt : Nontrivial Q := (Subgroup.nontrivial_iff_ne_bot Q).mpr hQne
    obtain ⟨x, hx⟩ := exists_ne (1 : Q)
    refine ⟨⟨⟨x.1, hQleH x.2⟩, x.2⟩, 1, fun h => hx ?_⟩
    exact Subtype.ext (congrArg (fun z : Q_H => (z : H).1) h)
  -- Take the center of `Q_H` mapped into `H`
  let Z : Subgroup Q_H := Subgroup.center Q_H
  have : Nontrivial Z := hQH_p.center_nontrivial
  let A : Subgroup H := Z.map Q_H.subtype
  have hA_norm : A.Normal := by
    refine ⟨fun a ha h => ?_⟩
    rcases Subgroup.mem_map.mp ha with ⟨z, hz, rfl⟩
    have hconj_mem : h * (z : H) * h⁻¹ ∈ Q_H := hQH_norm.conj_mem (z : H) z.2 h
    refine Subgroup.mem_map.mpr ⟨⟨h * (z : H) * h⁻¹, hconj_mem⟩, ?_, rfl⟩
    rw [Subgroup.mem_center_iff]
    intro y
    apply Subtype.ext
    have hy' : h⁻¹ * (y : H) * h ∈ Q_H := hQH_norm.conj_mem' (y : H) y.2 h
    have hcomm_z := congrArg Subtype.val
      (Subgroup.mem_center_iff.mp hz ⟨h⁻¹ * (y : H) * h, hy'⟩)
    dsimp at hcomm_z ⊢
    calc (y : H) * (h * (z : H) * h⁻¹) = h * ((h⁻¹ * (y : H) * h) * (z : H)) * h⁻¹ := by group
      _ = h * ((z : H) * (h⁻¹ * (y : H) * h)) * h⁻¹ := by rw [hcomm_z]
      _ = (h * (z : H) * h⁻¹) * (y : H) := by group
  have : A.Normal := hA_norm
  have hA_comm : ∀ a b : A, a * b = b * a := by
    intro a b
    rcases Subgroup.mem_map.mp a.2 with ⟨za, hza, ha_eq⟩
    rcases Subgroup.mem_map.mp b.2 with ⟨zb, _, hb_eq⟩
    apply Subtype.ext
    change (a : H) * (b : H) = (b : H) * (a : H)
    rw [← ha_eq, ← hb_eq]
    exact (congrArg Subtype.val (Subgroup.mem_center_iff.mp hza zb)).symm
  have hA_p : IsPGroup p A := hQH_p.to_le (by
    rintro a ha
    rcases Subgroup.mem_map.mp ha with ⟨z, _, rfl⟩
    exact z.2)
  have : Nontrivial A := by
    obtain ⟨z, hz⟩ := exists_ne (1 : Z)
    refine ⟨⟨((z : Q_H) : H), Subgroup.mem_map_of_mem Q_H.subtype z.2⟩, 1, fun h => hz ?_⟩
    apply Subtype.ext; apply Subtype.ext
    exact congrArg (fun x : A => (x : H)) h
  have hp_dvd_A : p ∣ Nat.card A := by
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hA_p
    have hgt : 1 < Nat.card A := Finite.one_lt_card
    rw [hk] at hgt ⊢
    have hkpos : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · simp at hgt
      · exact hpos
    exact dvd_pow_self p hkpos.ne'
  -- Apply Itô's theorem to `φ`'s irreducible representation
  obtain ⟨ρ, hρ_irr, _⟩ := φ.realized
  have : ρ.IsIrreducible := hρ_irr
  have : Nontrivial (Fin φ.degree → ℂ) := by
    have : Nonempty (Fin φ.degree) := ⟨⟨0, φ.positive⟩⟩
    exact inferInstance
  have hito := ito_divisibility ρ A hA_comm
  simp only [Module.finrank_fin_fun] at hito
  have hApos : 0 < Nat.card A := Nat.card_pos
  have hHpos : 0 < Nat.card H := Nat.card_pos
  have hv_A : 1 ≤ padicValNat p (Nat.card A) :=
    (padicValNat_dvd_iff_le hApos.ne').mp (by simpa using hp_dvd_A)
  have hv_le : padicValNat p (φ.degree * Nat.card A) ≤ padicValNat p (Nat.card H) :=
    (padicValNat_dvd_iff_le hHpos.ne').mp (dvd_trans pow_padicValNat_dvd hito)
  rw [padicValNat.mul φ.positive.ne' hApos.ne'] at hv_le
  unfold defect at hφ_def
  change padicValNat p (Nat.card H) - padicValNat p φ.degree = 0 at hφ_def
  omega

theorem h1_proof : OMA.R_wp_dade_s_conjecture_R1_H2_R2.H1 := by
  intro G _ _ _ p hp _ _ P hPmax hpP χ ⟨ψ, hχψ, hψ_def⟩ C hC hCnorm
  unfold localCount
  suffices hemp : IsEmpty {φ : IrreducibleCharacter (chainNormalizer C) //
      defect p φ = 0 ∧ InducesToBlock P (chainNormalizer C) φ χ} by
    exact @Nat.card_of_isEmpty _ hemp
  refine ⟨fun ⟨φ, hφ_def, hφ_ind⟩ => ?_⟩
  cases C with
  | nil => exact case_empty_chain hp hPmax hpP hχψ hψ_def φ hφ_def hφ_ind
  | cons Q L => exact case_nonempty_chain hp hC hCnorm φ hφ_def

end DadeDefectZero

theorem OMA.solution : OMA.R_wp_dade_s_conjecture_R1_H2_R2.H1 :=
  DadeDefectZero.h1_proof
