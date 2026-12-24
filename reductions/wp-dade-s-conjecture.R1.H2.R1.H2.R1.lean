import OMAReductions.R_wp_dade_s_conjecture_R1_H2_R1

/-!
# Character degrees in blocks with Sylow subgroups of prime order

Pair the difference of two central characters with the inverse values of the
first character. Summing by conjugacy classes puts the pairing in the chosen
maximal ideal. Orthogonality evaluates it as the group order divided by the
first degree when the degrees differ. Cancelling one factor of p then rules
out mixed defects in the global block. The two remaining questions concern
local degrees and equality of the unrestricted counts.
-/

open OMA.S_wp_dade_s_conjecture

namespace OMA.R_wp_dade_s_conjecture_R1_H2_R1_H2_R1

variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
private theorem values_conj (χ : IrreducibleCharacter G) {x y : G} (h : IsConj x y) :
    χ.values y = χ.values x ∧ χ.values y⁻¹ = χ.values x⁻¹ := by
  obtain ⟨ρ, _, he⟩ := χ.realized
  obtain ⟨u, rfl⟩ := isConj_iff.mp h
  rw [he, ρ.char_conj, mul_inv_rev, mul_inv_rev, inv_inv, ← mul_assoc, ρ.char_conj]
  exact ⟨rfl, rfl⟩

/-- A finite-order operator has algebraic integer trace. -/
theorem values_integral (χ : IrreducibleCharacter G) (g : G) :
    IsIntegral ℤ (χ.values g) := by
  obtain ⟨ρ, _, he⟩ := χ.realized
  let b := Pi.basisFun ℂ (Fin χ.degree)
  rw [he, Representation.character, LinearMap.trace_eq_matrix_trace ℂ b,
    Matrix.trace_eq_sum_roots_charpoly, LinearMap.charpoly_toMatrix]
  apply IsIntegral.multiset_sum
  intro x hx
  have eigen := (Module.End.hasEigenvalue_iff_isRoot_charpoly (ρ g) x).mpr
    ((Polynomial.mem_roots (LinearMap.charpoly_monic _).ne_zero).mp hx)
  have h := eigen.pow (Nat.card G)
  rw [← map_pow, pow_card_eq_one', map_one] at h
  apply IsIntegral.of_pow (Nat.card_pos (α := G))
  obtain ⟨v, hv, hn⟩ := h.exists_hasEigenvector
  have hv' : v = x ^ Nat.card G • v := Module.End.mem_eigenspace_iff.mp hv
  have h1 : x ^ Nat.card G = 1 := smul_left_injective ℂ hn (hv'.symm.trans (one_smul ℂ v).symm)
  rw [h1]
  exact isIntegral_one

private theorem inner_sums [Fintype G] (χ ψ : IrreducibleCharacter G)
    (hne : χ.degree ≠ ψ.degree) :
    (∑ g : G, χ.values g * χ.values g⁻¹) = (Nat.card G : ℂ) ∧
    (∑ g : G, ψ.values g * χ.values g⁻¹) = 0 := by
  classical
  obtain ⟨ρ, hρ, he⟩ := χ.realized
  obtain ⟨σ, hσ, hf⟩ := ψ.realized
  have hn : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  let _ := invertibleOfNonzero hn
  have h₁ := Representation.char_orthonormal ρ ρ
  have h₂ := Representation.char_orthonormal σ ρ
  rw [if_pos (show Nonempty (ρ.Equiv ρ) from ⟨.refl ρ⟩)] at h₁
  rw [if_neg (show ¬ Nonempty (ρ.Equiv σ) from by
    rintro ⟨e⟩
    exact hne (by simpa using e.toLinearEquiv.finrank_eq))] at h₂
  rw [he, hf]
  exact ⟨by simpa [mul_inv_cancel_left₀ hn] using congrArg ((Nat.card G : ℂ) * ·) h₁, (mul_eq_zero.mp h₂).resolve_left (inv_ne_zero hn)⟩

private theorem pair_by_classes [Fintype G] (χ ψ : IrreducibleCharacter G)
    (P : Ideal AlgebraicIntegers) (h : SameBlock P χ ψ) :
    ∃ a : AlgebraicIntegers, a ∈ P ∧
      (a : ℂ) = ∑ g : G, (χ.values g * χ.values g⁻¹ / χ.degree -
        ψ.values g * χ.values g⁻¹ / ψ.degree) := by
  classical
  let f (g : G) := χ.values g * χ.values g⁻¹ / χ.degree -
    ψ.values g * χ.values g⁻¹ / ψ.degree
  let _ := Fintype.ofFinite (ConjClasses G)
  have aux (c : ConjClasses G) : ∃ a : AlgebraicIntegers, a ∈ P ∧
      (a : ℂ) = ∑ y : {y : G // ConjClasses.mk y = c}, f y := by
    obtain ⟨x, rfl⟩ := ConjClasses.mk_surjective c
    obtain ⟨b, hb, he⟩ := h x
    let u : AlgebraicIntegers := ⟨χ.values x⁻¹, values_integral χ x⁻¹⟩
    refine ⟨u * b, P.mul_mem_left _ hb, ?_⟩
    let F := {y : G // ConjClasses.mk y = ConjClasses.mk x}
    have hcard : Nat.card F = Nat.card {y : G // IsConj x y} := by
      apply Nat.card_congr
      exact Equiv.subtypeEquiv (Equiv.refl G) (fun y => by
        simp only [Equiv.refl_apply, ← ConjClasses.mk_eq_mk_iff_isConj, eq_comm])
    have hc (y : F) : f y = f x := by
      have hy := ConjClasses.mk_eq_mk_iff_isConj.mp y.property.symm
      simp only [f, (values_conj χ hy).1, (values_conj χ hy).2, (values_conj ψ hy).1]
    change χ.values x⁻¹ * (b : ℂ) = ∑ y : F, f y
    rw [he, Finset.sum_congr rfl (fun y _ => hc y), Finset.sum_const, Finset.card_univ,
      ← Nat.card_eq_fintype_card, hcard, nsmul_eq_mul]
    unfold f centralValue
    ring
  choose a ha he using aux
  refine ⟨∑ c, a c, P.sum_mem fun c _ => ha c, ?_⟩
  change (AlgebraicIntegers.val (∑ c, a c)) = ∑ g : G, f g
  rw [map_sum, ← Fintype.sum_fiberwise ConjClasses.mk f]
  exact Finset.sum_congr rfl fun c _ => he c

/-- Distinct degrees in one block force an extra factor of p in the
group order if the first degree is divisible by p. -/
theorem degree_obstruction {p : ℕ} (hp : p.Prime) (hdiv : p ∣ Nat.card G)
    (P : Ideal AlgebraicIntegers) (hmax : P.IsMaximal) (hpP : (p : AlgebraicIntegers) ∈ P)
    (χ ψ : IrreducibleCharacter G) (h : SameBlock P χ ψ)
    (hne : χ.degree ≠ ψ.degree) (hd : p ∣ χ.degree) : p ^ 2 ∣ Nat.card G := by
  let _ := Fintype.ofFinite G
  obtain ⟨a, ha, he⟩ := pair_by_classes χ ψ P h
  obtain ⟨h₁, h₂⟩ := inner_sums χ ψ hne
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div, h₁, h₂, zero_div,
    sub_zero] at he
  obtain ⟨d, hd⟩ := hd
  have eq := (eq_div_iff (Nat.cast_ne_zero.mpr χ.positive.ne')).mp he
  rw [hd, Nat.cast_mul] at eq
  have div (n : ℕ) (hn : (n : AlgebraicIntegers) ∈ P) : p ∣ n := by
    have : CharP (AlgebraicIntegers ⧸ P) p :=
      (CharP.charP_iff_prime_eq_zero hp).mpr (by
        rw [← map_natCast (Ideal.Quotient.mk P)]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr hpP)
    exact (CharP.cast_eq_zero_iff (AlgebraicIntegers ⧸ P) p _).mp (by
      rw [← map_natCast (Ideal.Quotient.mk P)]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hn)
  obtain ⟨m, hm⟩ := hdiv
  rw [hm, Nat.cast_mul] at eq
  have hc : (m : ℂ) = a.val * d := by
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero : (p : ℂ) ≠ 0)
    rw [← eq]
    ring
  have hmP : (m : AlgebraicIntegers) ∈ P := by
    have hm' : (m : AlgebraicIntegers) = a * d := by
      apply Subtype.ext
      change AlgebraicIntegers.val (m : AlgebraicIntegers) = AlgebraicIntegers.val (a * d)
      rw [map_mul, map_natCast, map_natCast]
      exact hc
    rw [hm']
    exact Ideal.mul_mem_right _ _ ha
  rw [sq, hm]
  exact Nat.mul_dvd_mul_left p (div m hmP)

omit [Finite G] in
private theorem irrep_ext {χ ψ : IrreducibleCharacter G}
    (hd : χ.degree = ψ.degree) (hv : χ.values = ψ.values) : χ = ψ := by
  cases χ
  cases ψ
  cases hd
  cases hv
  rfl

omit [Finite G] in
private def pull {K : Type} [Group K] (e : K ≃* G) (χ : IrreducibleCharacter G) :
    IrreducibleCharacter K where
  degree := χ.degree
  positive := χ.positive
  values := fun k => χ.values (e k)
  realized := by
    obtain ⟨ρ, hρ, he⟩ := χ.realized
    let σ := ρ.comp e.toMonoidHom
    let u : Subrepresentation ρ ≃o Subrepresentation σ := {
      toFun := fun S => {
        toSubmodule := S.toSubmodule
        apply_mem_toSubmodule := fun k _ hv => S.apply_mem_toSubmodule (e k) hv }
      invFun := fun S => {
        toSubmodule := S.toSubmodule
        apply_mem_toSubmodule := fun g _ hv => by
          obtain ⟨k, rfl⟩ := e.surjective g
          exact S.apply_mem_toSubmodule k hv }
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
    refine ⟨σ, (OrderIso.isSimpleOrder_iff u).mp hρ, ?_⟩
    rw [he]
    rfl

private def topChars : IrreducibleCharacter (⊤ : Subgroup G) ≃ IrreducibleCharacter G where
  toFun := pull Subgroup.topEquiv.symm
  invFun := pull Subgroup.topEquiv
  left_inv := fun _ => irrep_ext rfl rfl
  right_inv := fun _ => irrep_ext rfl rfl

private theorem top_value (φ : IrreducibleCharacter (⊤ : Subgroup G)) (x : G) :
    restrictedCentralValue ⊤ φ x = centralValue (topChars φ) x := by
  classical
  let _ := Fintype.ofFinite (⊤ : Subgroup G)
  let A := {y : (⊤ : Subgroup G) // IsConj x (y : G)}
  have hc : Nat.card A = Nat.card {g : G // IsConj x g} :=
    Nat.card_congr (Equiv.subtypeEquiv Subgroup.topEquiv.toEquiv fun _ => Iff.rfl)
  have hv (y : A) : φ.values y.val = (topChars φ).values x :=
    (values_conj (topChars φ) y.property).1
  unfold restrictedCentralValue centralValue
  rw [← Finset.sum_filter, Finset.sum_subtype _ (by
    intro y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] : ∀ y : (⊤ : Subgroup G),
      y ∈ Finset.univ.filter (fun z : (⊤ : Subgroup G) => IsConj x (z : G)) ↔ IsConj x (y : G))]
  rw [Finset.sum_congr rfl (fun y _ => hv y), Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, hc, nsmul_eq_mul]
  rfl

private theorem degree_unit {p : ℕ} (hp : p.Prime) (hv : padicValNat p (Nat.card G) = 1)
    (P : Ideal AlgebraicIntegers) (hmax : P.IsMaximal) (hpP : (p : AlgebraicIntegers) ∈ P)
    (χ : IrreducibleCharacter G)
    (hw : ∃ ψ : IrreducibleCharacter G, SameBlock P χ ψ ∧ 0 < defect p ψ)
    (θ : IrreducibleCharacter G) (ht : SameBlock P θ χ) : ¬ p ∣ θ.degree := by
  obtain ⟨ψ, hψ, hd⟩ := hw
  let _ : Fact p.Prime := ⟨hp⟩
  have bound (n : ℕ) (hn : n ≠ 0) (h : p ∣ n) : 1 ≤ padicValNat p n :=
    (padicValNat_dvd_iff_le hn).mp (by simpa using h)
  intro hdθ
  have hne : θ.degree ≠ ψ.degree := by
    intro e
    rw [e] at hdθ
    have := bound _ ψ.positive.ne' hdθ
    unfold defect at hd
    omega
  have link : SameBlock P θ ψ := by
    intro x
    obtain ⟨a, ha, ea⟩ := ht x
    obtain ⟨b, hb, eb⟩ := hψ x
    refine ⟨a + b, P.add_mem ha hb, ?_⟩
    change (a : ℂ) + (b : ℂ) = _
    rw [ea, eb]
    ring
  have hG := (Nat.card_pos (α := G)).ne'
  have hdiv : p ∣ Nat.card G := by
    by_contra hn
    rw [padicValNat.eq_zero_of_not_dvd hn] at hv
    omega
  have htwo := degree_obstruction hp hdiv P hmax hpP θ ψ link hne hdθ
  have := (padicValNat_dvd_iff_le hG).mp htwo
  omega

/-- At full defect the unrestricted global block count suffices. -/
theorem top_count {p : ℕ} (hp : p.Prime) (hv : padicValNat p (Nat.card G) = 1)
    (P : Ideal AlgebraicIntegers) (hmax : P.IsMaximal) (hpP : (p : AlgebraicIntegers) ∈ P)
    (χ : IrreducibleCharacter G)
    (hw : ∃ ψ : IrreducibleCharacter G, SameBlock P χ ψ ∧ 0 < defect p ψ) (d : ℕ) :
    localCount p d P χ ⊤ =
    if d = 1 then Nat.card {θ : IrreducibleCharacter G // SameBlock P θ χ} else 0 := by
  have hi (φ : IrreducibleCharacter (⊤ : Subgroup G)) :
      InducesToBlock P ⊤ φ χ ↔ SameBlock P (topChars φ) χ := by
    simp only [InducesToBlock, SameBlock, top_value]
  have hd (φ : IrreducibleCharacter (⊤ : Subgroup G)) (h : InducesToBlock P ⊤ φ χ) :
      defect p φ = 1 := by
    have hu : ¬ p ∣ φ.degree := degree_unit hp hv P hmax hpP χ hw _ ((hi φ).mp h)
    rw [defect, Subgroup.card_top, hv, padicValNat.eq_zero_of_not_dvd hu, Nat.sub_zero]
  split
  · subst d
    apply Nat.card_congr
    apply Equiv.subtypeEquiv topChars
    intro φ
    exact ⟨fun h => (hi φ).mp h.2, fun h => ⟨hd φ ((hi φ).mpr h), (hi φ).mpr h⟩⟩
  · rename_i hne
    have : IsEmpty {φ : IrreducibleCharacter (⊤ : Subgroup G) //
        defect p φ = d ∧ InducesToBlock P ⊤ φ χ} :=
      ⟨fun φ => hne (φ.property.1.symm.trans (hd φ.val φ.property.2))⟩
    simp [localCount]

private theorem normalizer_count (unit :
    ∀ (L : Type) [Group L] [Finite L] (p : ℕ), p.Prime →
      padicValNat p (Nat.card L) = 1 →
      ∀ (A : Subgroup L), A.Normal → Nat.card A = p →
      ∀ φ : IrreducibleCharacter L, ¬ p ∣ φ.degree) {p : ℕ} (hp : p.Prime)
    (hv : padicValNat p (Nat.card G) = 1) (S : Sylow p G)
    (P : Ideal AlgebraicIntegers) (χ : IrreducibleCharacter G) (d : ℕ) :
    let N := Subgroup.normalizer (S.toSubgroup : Set G)
    localCount p d P χ N =
      if d = 1 then Nat.card {φ : IrreducibleCharacter N // InducesToBlock P N φ χ} else 0 := by
  intro N
  let _ : Fact p.Prime := ⟨hp⟩
  have hs : Nat.card S.toSubgroup = p := by
    rw [S.card_eq_multiplicity, Nat.factorization_def _ hp, hv, pow_one]
  have hle : S.toSubgroup ≤ N := Subgroup.le_normalizer
  have hvN : padicValNat p (Nat.card N) = 1 := by
    have upper : padicValNat p (Nat.card N) ≤ padicValNat p (Nat.card G) :=
      (padicValNat_dvd_iff_le (Nat.card_pos (α := G)).ne').mp
        (pow_padicValNat_dvd.trans N.card_subgroup_dvd_card)
    have lower : 1 ≤ padicValNat p (Nat.card N) := by
      apply (padicValNat_dvd_iff_le (Nat.card_pos (α := N)).ne').mp
      rw [pow_one, ← hs]
      exact Subgroup.card_dvd_of_le hle
    omega
  have hA : Nat.card (S.toSubgroup.subgroupOf N) = p :=
    (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv).trans hs
  have hd (φ : IrreducibleCharacter N) : defect p φ = 1 := by
    have hu := unit N p hp hvN _ Subgroup.normal_in_normalizer hA φ
    rw [defect, hvN, padicValNat.eq_zero_of_not_dvd hu, Nat.sub_zero]
  split
  · subst d
    simp only [localCount, hd, true_and]
  · rename_i hne
    have : IsEmpty {φ : IrreducibleCharacter N // defect p φ = d ∧ InducesToBlock P N φ χ} :=
      ⟨fun φ => hne (φ.property.1.symm.trans (hd φ.val))⟩
    simp [localCount]

/-- The local degree question has no block or ambient-group data.
The normal subgroup of prime order is a full Sylow subgroup. -/
def H1 : Prop :=
  ∀ (L : Type) [Group L] [Finite L] (p : ℕ), p.Prime →
    padicValNat p (Nat.card L) = 1 →
    ∀ (A : Subgroup L), A.Normal → Nat.card A = p →
    ∀ φ : IrreducibleCharacter L, ¬ p ∣ φ.degree

/-- Compare entire character sets, with no defect filters on either side.
The global block is represented by a character of degree prime to p. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], ¬ Group.IsSolvable G → ∀ (p : ℕ),
    p.Prime → padicValNat p (Nat.card G) = 1 → TrivialPCore (G := G) p →
    ∀ (S : Sylow p G) (P : Ideal AlgebraicIntegers),
      P.IsMaximal → (p : AlgebraicIntegers) ∈ P →
    ∀ χ : IrreducibleCharacter G, ¬ p ∣ χ.degree →
      Nat.card {θ : IrreducibleCharacter G // SameBlock P θ χ} =
        Nat.card {φ : IrreducibleCharacter (Subgroup.normalizer (S.toSubgroup : Set G)) //
          InducesToBlock P (Subgroup.normalizer (S.toSubgroup : Set G)) φ χ}

theorem main : H1 → H2 → OMA.R_wp_dade_s_conjecture_R1_H2_R1.H2 := by
  intro unit compare G _ _ hn p hp hv hc S P hmax hpP χ hw d _
  have hr : SameBlock P χ χ := fun _ => ⟨0, P.zero_mem, by simp⟩
  have hu := degree_unit hp hv P hmax hpP χ hw χ hr
  rw [top_count hp hv P hmax hpP χ hw, normalizer_count unit hp hv S]
  simp only [compare G hn p hp hv hc S P hmax hpP χ hu]

end OMA.R_wp_dade_s_conjecture_R1_H2_R1_H2_R1

