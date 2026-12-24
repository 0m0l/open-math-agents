import OMAReductions.R_mo_423065_R1_H2_R1

-- Reduction mo-423065.R1.H2.R1.H1.R1 of step mo-423065.R1.H2.R1.H1
-- Credit: Claude Opus 5.6 (for @asieke)

/-!
# mo-423065, two `p`-groups: two solved families

* **Nested case.** If `B` itself has exactly one conjugacy class of subgroups isomorphic to `A`,
  then `G = B` works, since `B` is its only subgroup isomorphic to `B`. This covers, for example,
  two cyclic `p`-groups, and a group of order two with a generalized quaternion group.
* **Hyperplane case.** Let `A` and `B` be elementary abelian with `|B| = p * |A|`, `|B| = p ^ n` and
  `F = 𝔽_{p^n}`. Then `G = F ⋊ Fˣ` works. Copies of `A` are the hyperplanes of `F` over `𝔽_p`.
  By nondegeneracy of the trace form each one is `{x | Tr (a x) = 0}` with `a ≠ 0`, and
  multiplication by units permutes these transitively.

The affine group and the lemmas on its translation subgroup come from the parent reduction
`mo-423065.R1.H2.R1` (credit: @dhruvpendharkar). The remaining pairs are split into `H1` (both
groups abelian) and `H2` (at least one nonabelian). Both are open.
-/

namespace OMA.R_mo_423065_R1_H2_R1_H1_R1

open SemidirectProduct OMA.S_mo_423065 OMA.R_mo_423065_R1_H2_R1

/-- Remaining pairs of abelian `p`-groups. -/
def H1 : Prop :=
  ∀ (A B : Type) [Group A] [Group B] [Finite A] [Finite B], IsEmpty (A ≃* B) →
    ∀ p : ℕ, p.Prime → IsPGroup p A → IsPGroup p B → 1 < Nat.card A → 1 < Nat.card B →
    (¬ (Nat.card A = p ∧ (∀ x y : B, x * y = y * x) ∧ ∀ x : B, x ^ p = 1) ∧
     ¬ (Nat.card B = p ∧ (∀ x y : A, x * y = y * x) ∧ ∀ x : A, x ^ p = 1) ∧
     ¬ UniqueClass B A ∧ ¬ UniqueClass A B ∧
     ¬ ((∀ x y : A, x * y = y * x) ∧ (∀ x : A, x ^ p = 1) ∧
      (∀ x y : B, x * y = y * x) ∧ (∀ x : B, x ^ p = 1) ∧ Nat.card B = p * Nat.card A) ∧
     ¬ ((∀ x y : B, x * y = y * x) ∧ (∀ x : B, x ^ p = 1) ∧
      (∀ x y : A, x * y = y * x) ∧ (∀ x : A, x ^ p = 1) ∧ Nat.card A = p * Nat.card B)) → ((∀ x y : A, x * y = y * x) ∧ ∀ x y : B, x * y = y * x) →
      ∃ (G : Type) (_ : Group G) (_ : Finite G), UniqueClass G A ∧ UniqueClass G B

/-- Remaining pairs of `p`-groups that are not both abelian. -/
def H2 : Prop :=
  ∀ (A B : Type) [Group A] [Group B] [Finite A] [Finite B], IsEmpty (A ≃* B) →
    ∀ p : ℕ, p.Prime → IsPGroup p A → IsPGroup p B → 1 < Nat.card A → 1 < Nat.card B →
    (¬ (Nat.card A = p ∧ (∀ x y : B, x * y = y * x) ∧ ∀ x : B, x ^ p = 1) ∧
     ¬ (Nat.card B = p ∧ (∀ x y : A, x * y = y * x) ∧ ∀ x : A, x ^ p = 1) ∧
     ¬ UniqueClass B A ∧ ¬ UniqueClass A B ∧
     ¬ ((∀ x y : A, x * y = y * x) ∧ (∀ x : A, x ^ p = 1) ∧
      (∀ x y : B, x * y = y * x) ∧ (∀ x : B, x ^ p = 1) ∧ Nat.card B = p * Nat.card A) ∧
     ¬ ((∀ x y : B, x * y = y * x) ∧ (∀ x : B, x ^ p = 1) ∧
      (∀ x y : A, x * y = y * x) ∧ (∀ x : A, x ^ p = 1) ∧ Nat.card A = p * Nat.card B)) → ¬ ((∀ x y : A, x * y = y * x) ∧ ∀ x y : B, x * y = y * x) →
      ∃ (G : Type) (_ : Group G) (_ : Finite G), UniqueClass G A ∧ UniqueClass G B

/-- A finite group is its only subgroup isomorphic to itself. -/
lemma uniqueClass_self (B : Type) [Group B] [Finite B] : UniqueClass B B := by
  refine ⟨⊤, ⟨Subgroup.topEquiv⟩, ?_⟩
  rintro K ⟨e⟩
  refine ⟨1, ?_⟩
  rw [Subgroup.eq_top_of_card_eq K (Nat.card_congr e.toEquiv)]
  ext x
  simp

section Affine

variable {p n : ℕ} [hp : Fact p.Prime]

/-- Every subset of `F` which is the set of translations in a subgroup of order `p ^ m`, where
`n = m + 1`, is the kernel of `x ↦ Tr (a x)` for some `a ≠ 0`. -/
lemma hyperplane_eq (m : ℕ) (hn : n = m + 1)
    (φ : (GaloisField p n)ˣ →* MulAut (Multiplicative (GaloisField p n)))
    (K : Subgroup (Multiplicative (GaloisField p n) ⋊[φ] (GaloisField p n)ˣ))
    (hK : Nat.card K = p ^ m) :
    ∃ a : GaloisField p n, a ≠ 0 ∧ ∀ x : GaloisField p n,
      (inl (Multiplicative.ofAdd x) : Multiplicative (GaloisField p n) ⋊[φ] (GaloisField p n)ˣ) ∈ K ↔
        Algebra.trace (ZMod p) (GaloisField p n) (a * x) = 0 := by
  have hn0 : n ≠ 0 := by omega
  have hle := le_range_inl hn0 φ K m hK
  let S : Submodule (ZMod p) (GaloisField p n) :=
    AddSubgroup.toZModSubmodule p (Subgroup.toAddSubgroup' (K.comap inl))
  have hS : ∀ x, x ∈ S ↔ (inl (Multiplicative.ofAdd x) :
      Multiplicative (GaloisField p n) ⋊[φ] (GaloisField p n)ˣ) ∈ K := fun x => Iff.rfl
  have hcard : Nat.card S = p ^ m := by
    rw [← hK]
    refine Nat.card_congr (Equiv.ofBijective
      (fun x : S => (⟨inl (Multiplicative.ofAdd x.1), (hS x.1).mp x.2⟩ : K)) ⟨?_, ?_⟩)
    · intro x y h
      exact Subtype.ext (Multiplicative.ofAdd.injective (inl_injective (congrArg Subtype.val h)))
    · rintro ⟨k, hk⟩
      obtain ⟨x, rfl⟩ := hle hk
      exact ⟨⟨Multiplicative.toAdd x, (hS _).mpr hk⟩, rfl⟩
  have hF : Module.finrank (ZMod p) (GaloisField p n) = n := GaloisField.finrank p hn0
  have hrS : Module.finrank (ZMod p) S = m := by
    have h := Module.natCard_eq_pow_finrank (K := ZMod p) (V := S)
    rw [hcard, Nat.card_zmod] at h
    exact (Nat.pow_right_injective hp.out.two_le h).symm
  have hlt : S < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun h => ?_
    rw [h, finrank_top, hF] at hrS
    omega
  obtain ⟨f, hf0, hf⟩ := Submodule.exists_le_ker_of_lt_top S hlt
  have hker : S = LinearMap.ker f := by
    refine Submodule.eq_of_le_of_finrank_le hf ?_
    have h1 := LinearMap.finrank_range_add_finrank_ker f
    have h2 : LinearMap.range f = ⊤ := LinearMap.range_eq_top.mpr (LinearMap.surjective hf0)
    rw [h2, finrank_top, Module.finrank_self, hF] at h1
    omega
  let T := (Algebra.traceForm (ZMod p) (GaloisField p n)).toDual
    (traceForm_nondegenerate (ZMod p) (GaloisField p n))
  have hT : ∀ x, f x = Algebra.trace (ZMod p) (GaloisField p n) (T.symm f * x) := by
    intro x
    have h : T (T.symm f) x = f x := by rw [LinearEquiv.apply_symm_apply]
    rw [← h]
    rfl
  refine ⟨T.symm f, fun h => hf0 ((LinearEquiv.map_eq_zero_iff T.symm).mp h), fun x => ?_⟩
  rw [← hS, hker, LinearMap.mem_ker, hT]

/-- In `F ⋊ Fˣ` the subgroups of order `p ^ (n - 1)` form one conjugacy class. -/
lemma uniqueClass_hyperplane (m : ℕ) (hn : n = m + 1)
    (φ : (GaloisField p n)ˣ →* MulAut (Multiplicative (GaloisField p n)))
    (hφ : ∀ u x, φ u x = Multiplicative.ofAdd ((u : GaloisField p n) * Multiplicative.toAdd x))
    (A : Type) [Group A] [Finite A] (hcomm : ∀ x y : A, x * y = y * x) (hexp : ∀ x : A, x ^ p = 1)
    (hA : Nat.card A = p ^ m) :
    UniqueClass (Multiplicative (GaloisField p n) ⋊[φ] (GaloisField p n)ˣ) A := by
  have hn0 : n ≠ 0 := by omega
  have := finite_sdp φ
  -- a copy of `A` inside the translations
  obtain ⟨K₀, hK₀, ⟨e₀⟩⟩ : ∃ K : Subgroup (Multiplicative (GaloisField p n) ⋊[φ] (GaloisField p n)ˣ),
      Nat.card K = p ^ m ∧ Nonempty (K ≃* A) := by
    have hdvd : p ^ m ∣ Nat.card (Multiplicative (GaloisField p n) ⋊[φ] (GaloisField p n)ˣ) := by
      rw [SemidirectProduct.card, card_mult_F hn0]
      exact Dvd.dvd.mul_right (pow_dvd_pow p (by omega)) _
    obtain ⟨K, hK⟩ := Sylow.exists_subgroup_card_pow_prime p hdvd
    refine ⟨K, hK, ?_⟩
    have hle := le_range_inl hn0 φ K m hK
    have hKc : ∀ x y : K, x * y = y * x := by
      rintro ⟨x, hx⟩ ⟨y, hy⟩
      obtain ⟨a, rfl⟩ := hle hx
      obtain ⟨b, rfl⟩ := hle hy
      apply Subtype.ext
      change inl a * inl b = inl b * inl a
      rw [← map_mul, ← map_mul, mul_comm]
    have hKe : ∀ x : K, x ^ p = 1 := by
      rintro ⟨x, hx⟩
      obtain ⟨a, rfl⟩ := hle hx
      apply Subtype.ext
      change (inl a) ^ p = 1
      have : a ^ p = 1 := by
        apply Multiplicative.toAdd.injective
        rw [toAdd_pow, toAdd_one, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
      rw [← map_pow, this, map_one]
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · have h1 : Nat.card K = 1 := by rw [hK, h0, pow_zero]
      have h2 : Nat.card A = 1 := by rw [hA, h0, pow_zero]
      have := (Nat.card_eq_one_iff_unique.mp h1).1
      have := (Nat.card_eq_one_iff_unique.mp h2).1
      exact ⟨{ toFun := fun _ => 1, invFun := fun _ => 1,
               left_inv := fun _ => Subsingleton.elim _ _,
               right_inv := fun _ => Subsingleton.elim _ _,
               map_mul' := fun _ _ => Subsingleton.elim _ _ }⟩
    · obtain ⟨e⟩ := elemAb_equiv (p := p) h0.ne' K hKc hKe hK
      obtain ⟨e'⟩ := elemAb_equiv (p := p) h0.ne' A hcomm hexp hA
      exact ⟨e.symm.trans e'⟩
  refine ⟨K₀, ⟨e₀⟩, ?_⟩
  rintro K ⟨eK⟩
  have hK : Nat.card K = p ^ m := by rw [Nat.card_congr eK.toEquiv, hA]
  obtain ⟨a, ha, hKa⟩ := hyperplane_eq m hn φ K hK
  obtain ⟨b, hb, hKb⟩ := hyperplane_eq m hn φ K₀ hK₀
  -- multiplication by `b / a` carries `{Tr (b x) = 0}` onto `{Tr (a x) = 0}`
  let u : (GaloisField p n)ˣ := Units.mk0 (b / a) (div_ne_zero hb ha)
  have hconj : ∀ x : GaloisField p n, MulAut.conj (inr u :
      Multiplicative (GaloisField p n) ⋊[φ] (GaloisField p n)ˣ) (inl (Multiplicative.ofAdd x)) =
        inl (Multiplicative.ofAdd (b / a * x)) := by
    intro x
    rw [MulAut.conj_apply, ← map_inv, ← inl_aut, hφ]
    rfl
  refine ⟨inr u, (Subgroup.eq_of_le_of_card_ge ?_ ?_).symm⟩
  · rintro _ ⟨k, hk, rfl⟩
    obtain ⟨x, rfl⟩ := le_range_inl hn0 φ K₀ m hK₀ hk
    have hx := (hKb (Multiplicative.toAdd x)).mp hk
    change MulAut.conj _ (inl (Multiplicative.ofAdd (Multiplicative.toAdd x))) ∈ K
    rw [hconj, hKa, show a * (b / a * Multiplicative.toAdd x) = b * Multiplicative.toAdd x by
      field_simp]
    exact hx
  · rw [hK, ← hK₀]
    exact (Nat.card_congr (K₀.equivMapOfInjective _ (MulAut.conj _).injective).toEquiv).le

end Affine

/-- **Hyperplane case.** -/
theorem hyperplane_case (A B : Type) [Group A] [Group B] [Finite A] [Finite B] (p : ℕ)
    (hp : p.Prime) (h : ((∀ x y : A, x * y = y * x) ∧ (∀ x : A, x ^ p = 1) ∧
      (∀ x y : B, x * y = y * x) ∧ (∀ x : B, x ^ p = 1) ∧ Nat.card B = p * Nat.card A)) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G), UniqueClass G A ∧ UniqueClass G B := by
  have := Fact.mk hp
  obtain ⟨hAc, hAe, hBc, hBe, hBA⟩ := h
  have hpg : IsPGroup p A := fun g => ⟨1, by rw [pow_one]; exact hAe g⟩
  obtain ⟨m, hm⟩ := hpg.exists_card_eq
  have hB : Nat.card B = p ^ (m + 1) := by rw [hBA, hm, pow_succ']
  obtain ⟨φ, hφ⟩ : ∃ φ : (GaloisField p (m + 1))ˣ →* MulAut (Multiplicative (GaloisField p (m + 1))),
      ∀ u x, φ u x = Multiplicative.ofAdd ((u : GaloisField p (m + 1)) * Multiplicative.toAdd x) :=
    ⟨{ toFun := fun u => AddEquiv.toMultiplicative (DistribMulAction.toAddEquiv _ u)
       map_one' := by ext x; simp
       map_mul' := fun u v => by ext x; simp [mul_smul] }, fun _ _ => rfl⟩
  obtain ⟨eB⟩ := elemAb_equiv (p := p) (Nat.succ_ne_zero m) B hBc hBe hB
  exact ⟨_, inferInstance, finite_sdp φ, uniqueClass_hyperplane m rfl φ hφ A hAc hAe hm,
    uniqueClass_translations (Nat.succ_ne_zero m) φ B eB⟩

theorem main : H1 → H2 → OMA.R_mo_423065_R1_H2_R1.H1 := by
  intro h1 h2 A B _ _ _ _ hAB p hp hpA hpB hA hB c1 c2
  by_cases n1 : UniqueClass B A
  · exact ⟨B, inferInstance, inferInstance, n1, uniqueClass_self B⟩
  by_cases n2 : UniqueClass A B
  · exact ⟨A, inferInstance, inferInstance, uniqueClass_self A, n2⟩
  by_cases n3 : ((∀ x y : A, x * y = y * x) ∧ (∀ x : A, x ^ p = 1) ∧
      (∀ x y : B, x * y = y * x) ∧ (∀ x : B, x ^ p = 1) ∧ Nat.card B = p * Nat.card A)
  · exact hyperplane_case A B p hp n3
  by_cases n4 : ((∀ x y : B, x * y = y * x) ∧ (∀ x : B, x ^ p = 1) ∧
      (∀ x y : A, x * y = y * x) ∧ (∀ x : A, x ^ p = 1) ∧ Nat.card A = p * Nat.card B)
  · obtain ⟨G, iG, fG, hb, ha⟩ := hyperplane_case B A p hp n4
    exact ⟨G, iG, fG, ha, hb⟩
  by_cases hab : (∀ x y : A, x * y = y * x) ∧ ∀ x y : B, x * y = y * x
  · exact h1 A B hAB p hp hpA hpB hA hB ⟨c1, c2, n1, n2, n3, n4⟩ hab
  · exact h2 A B hAB p hp hpA hpB hA hB ⟨c1, c2, n1, n2, n3, n4⟩ hab

end OMA.R_mo_423065_R1_H2_R1_H1_R1
