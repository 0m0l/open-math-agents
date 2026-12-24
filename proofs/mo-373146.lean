import OMAStatements.S_mo_373146

/-!
# Disproof of MO 373146 (Question 1)

On `X = ℙ¹_ℚ`, take `N = O(-2)` (`GN = [[x²]]`) and `P = O(2)` (`GP = [[x⁻²]]`), with Čech
1-cocycles `e₁ = [[1]]` and `e₂ = [[2(x⁻¹ + x)]]` in `H¹(ℙ¹_ℚ, O(-4))`.

1. Both extensions `E(e₁)` and `E(e₂)` are isomorphic to `O ⊕ O` via explicit determinant-1
   trivializing matrices over `ℚ[x]` and `ℚ[x⁻¹]`, hence `E(e₁) ≅ E(e₂)`.
2. `SE1` and `SE2` are non-isomorphic short exact sequences even up to arbitrary bundle
   automorphisms of `N` and `P`, because `e₁` and `e₂` are linearly independent in
   `H¹(ℙ¹_ℚ, O(-4))` (comparing the `x¹` coefficient of the `(0, 1)` gluing entry forces the
   automorphism of `P` to vanish).
3. Specializing `Def1` and `Def2` on `ℙ¹_ℚ × 𝔸¹_ℚ` at `t = 1/3` yields bundles over `ℙ¹_ℚ` with
   cocycles `(2/3)(x⁻¹ + 1 + x)` and `(4/3)x⁻¹ + 1/3 + (4/3)x`. The fiber `Def1|_{t=1/3}(-1)`
   admits the explicit nonzero global section `v₀ = (2/3, 1 - x)`, `v₁ = (2/3, x⁻¹ - 1)`, whereas
   every global section of `Def2|_{t=1/3}(-1)` vanishes (its `2 × 2` Hankel system `α + 4β = 0`,
   `4α + β = 0` has determinant `-15 ≠ 0`). Hence `Def1 ≇ Def2`.
-/

namespace MO373146Proof

open OMA.S_mo_373146
open LaurentPolynomial AddMonoidAlgebra

private abbrev LP (R : Type*) [CommRing R] := LaurentPolynomial R
private abbrev Idx := Fin 1 ⊕ Fin 1

private def i0 : Idx := Sum.inl 0
private def i1 : Idx := Sum.inr 0

-- Basic coefficient lemmas for LaurentPolynomial = AddMonoidAlgebra R ℤ

private lemma lp_ext {R : Type*} [CommRing R] {f g : LP R}
    (h : ∀ n : ℤ, f.coeff n = g.coeff n) : f = g :=
  AddMonoidAlgebra.ext (Finsupp.ext h)

private lemma lp_coeff_zero {R : Type*} [CommRing R] (n : ℤ) :
    (0 : LP R).coeff n = 0 := by
  simp

private lemma lp_coeff_add {R : Type*} [CommRing R] (f g : LP R) (n : ℤ) :
    (f + g).coeff n = f.coeff n + g.coeff n := by
  simp [AddMonoidAlgebra.coeff_add]

private lemma lp_coeff_neg {R : Type*} [CommRing R] (f : LP R) (n : ℤ) :
    (-f).coeff n = -(f.coeff n) := by
  simp [AddMonoidAlgebra.coeff_neg]

private lemma lp_T_eq_single {R : Type*} [CommRing R] (m : ℤ) :
    (T m : LP R) = single m (1 : R) := by
  rw [single_eq_C_mul_T, map_one, one_mul]

private lemma lp_C_eq_single {R : Type*} [CommRing R] (c : R) :
    (C c : LP R) = single (0 : ℤ) c := by
  rw [single_eq_C_mul_T, T_zero, mul_one]

private lemma lp_coeff_T {R : Type*} [CommRing R] (m n : ℤ) :
    (T m : LP R).coeff n = if m = n then 1 else 0 := by
  rw [lp_T_eq_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

private lemma lp_coeff_C {R : Type*} [CommRing R] (c : R) (n : ℤ) :
    (C c : LP R).coeff n = if 0 = n then c else 0 := by
  rw [lp_C_eq_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

private lemma lp_coeff_single_mul {R : Type*} [CommRing R] (m : ℤ) (c : R) (f : LP R) (n : ℤ) :
    (single m c * f).coeff n = c * f.coeff (n - m) := by
  rw [AddMonoidAlgebra.coeff_mul, AddMonoidAlgebra.coeff_single]
  rw [Finsupp.sum_single_index (by simp)]
  rw [Finsupp.sum]
  by_cases hmem : n - m ∈ f.coeff.support
  · rw [Finset.sum_eq_single (n - m)]
    · have hm : m + (n - m) = n := by omega
      simp [hm]
    · intro b _ hb
      have hne : m + b ≠ n := by omega
      simp [hne]
    · intro h; exact absurd hmem h
  · rw [Finset.sum_eq_zero]
    · have hf0 : f.coeff (n - m) = 0 := Finsupp.notMem_support_iff.mp hmem
      rw [hf0, mul_zero]
    · intro b hb
      have hne : m + b ≠ n := by
        intro heq
        apply hmem
        have : b = n - m := by omega
        rwa [← this]
      simp [hne]

private lemma lp_coeff_C_mul {R : Type*} [CommRing R] (c : R) (f : LP R) (n : ℤ) :
    (C c * f).coeff n = c * f.coeff n := by
  rw [lp_C_eq_single, lp_coeff_single_mul, sub_zero]

private lemma lp_coeff_T_mul {R : Type*} [CommRing R] (m : ℤ) (f : LP R) (n : ℤ) :
    (T m * f).coeff n = f.coeff (n - m) := by
  rw [lp_T_eq_single, lp_coeff_single_mul, one_mul]

private lemma lp_coeff_mul_T {R : Type*} [CommRing R] (f : LP R) (m n : ℤ) :
    (f * T m).coeff n = f.coeff (n - m) := by
  rw [mul_comm, lp_coeff_T_mul]

private lemma lp_mapLP_single {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (m : ℤ) (c : R) : mapLP φ (single m c) = single m (φ c) := by
  change AddMonoidAlgebra.liftNC (C.comp φ).toAddMonoidHom
      (AddMonoidAlgebra.of S ℤ) (single m c) = _
  rw [AddMonoidAlgebra.liftNC_single]
  simp only [RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe, RingHom.comp_apply]
  rw [single_eq_C_mul_T]
  rfl

private lemma lp_coeff_finset_sum {R : Type*} [CommRing R] {α : Type*} [DecidableEq α]
    (s : Finset α) (g : α → LP R) (n : ℤ) :
    (∑ a ∈ s, g a).coeff n = ∑ a ∈ s, (g a).coeff n := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, lp_coeff_add, ih]

private lemma lp_eq_sum_single {R : Type*} [CommRing R] (f : LP R) :
    f = ∑ m ∈ f.coeff.support, single m (f.coeff m) := by
  apply lp_ext
  intro n
  rw [lp_coeff_finset_sum]
  by_cases hn : n ∈ f.coeff.support
  · rw [Finset.sum_eq_single n]
    · rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
    · intro b _ hb
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg hb]
    · intro h; exact absurd hn h
  · rw [Finset.sum_eq_zero]
    · exact Finsupp.notMem_support_iff.mp hn
    · intro b hb
      have hbn : b ≠ n := fun h => hn (h ▸ hb)
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg hbn]

private lemma lp_coeff_mapLP {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (f : LP R) (n : ℤ) : (mapLP φ f).coeff n = φ (f.coeff n) := by
  conv_lhs => rw [lp_eq_sum_single f]
  rw [map_sum, lp_coeff_finset_sum]
  by_cases hn : n ∈ f.coeff.support
  · rw [Finset.sum_eq_single n]
    · rw [lp_mapLP_single, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
    · intro b _ hb
      rw [lp_mapLP_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg hb]
    · intro h; exact absurd hn h
  · rw [Finset.sum_eq_zero]
    · rw [Finsupp.notMem_support_iff.mp hn, map_zero]
    · intro b hb
      have hbn : b ≠ n := fun h => hn (h ▸ hb)
      rw [lp_mapLP_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg hbn]

private lemma lp_mapLP_C {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (c : R) :
    mapLP φ (C c) = C (φ c) := by
  rw [lp_C_eq_single, lp_mapLP_single, lp_C_eq_single]

-- 2×2 matrix helpers on Fin 1 ⊕ Fin 1

private lemma sum_idx {α : Type*} [AddCommMonoid α] (f : Idx → α) :
    ∑ x : Idx, f x = f i0 + f i1 := by
  simp [Fintype.sum_sum_type, i0, i1]

private lemma idx_eq_cases (x : Idx) : x = i0 ∨ x = i1 := by
  rcases x with a | a <;> fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma mat_idx_ext {α : Type*} (A B : Matrix Idx Idx α)
    (h00 : A i0 i0 = B i0 i0) (h01 : A i0 i1 = B i0 i1)
    (h10 : A i1 i0 = B i1 i0) (h11 : A i1 i1 = B i1 i1) : A = B := by
  ext r c
  rcases idx_eq_cases r with rfl | rfl <;> rcases idx_eq_cases c with rfl | rfl <;> assumption

private lemma mul_idx_apply {α : Type*} [NonUnitalNonAssocSemiring α]
    (A B : Matrix Idx Idx α) (r c : Idx) :
    (A * B) r c = A r i0 * B i0 c + A r i1 * B i1 c := by
  rw [Matrix.mul_apply, sum_idx]

private lemma mat_fin1_ext {α : Type*} (A B : Matrix (Fin 1) (Fin 1) α)
    (h : A 0 0 = B 0 0) : A = B := by
  ext r c
  fin_cases r; fin_cases c
  exact h

-- Subalgebra closure of InPos and InNeg

private lemma inPos_zero {R : Type*} [CommRing R] : InPos (0 : LP R) := by
  intro n _; exact lp_coeff_zero n

private lemma inPos_one {R : Type*} [CommRing R] : InPos (1 : LP R) := by
  intro n hn
  rw [← T_zero, lp_coeff_T]
  simp [ne_of_gt hn]

private lemma inPos_C {R : Type*} [CommRing R] (c : R) : InPos (C c : LP R) := by
  intro n hn
  rw [lp_coeff_C]
  simp [ne_of_gt hn]

private lemma inPos_T {R : Type*} [CommRing R] (m : ℤ) (hm : 0 ≤ m) :
    InPos (T m : LP R) := by
  intro n hn
  rw [lp_coeff_T]
  have hne : m ≠ n := by omega
  simp [hne]

private lemma inPos_add {R : Type*} [CommRing R] {f g : LP R}
    (hf : InPos f) (hg : InPos g) : InPos (f + g) := by
  intro n hn
  rw [lp_coeff_add, hf n hn, hg n hn, add_zero]

private lemma inPos_neg {R : Type*} [CommRing R] {f : LP R} (hf : InPos f) :
    InPos (-f) := by
  intro n hn
  rw [lp_coeff_neg, hf n hn, neg_zero]

private lemma inPos_sub {R : Type*} [CommRing R] {f g : LP R}
    (hf : InPos f) (hg : InPos g) : InPos (f - g) := by
  rw [sub_eq_add_neg]; exact inPos_add hf (inPos_neg hg)

private lemma inPos_C_mul {R : Type*} [CommRing R] (c : R) {f : LP R} (hf : InPos f) :
    InPos (C c * f) := by
  intro n hn
  rw [lp_coeff_C_mul, hf n hn, mul_zero]

private lemma inPos_mul {R : Type*} [CommRing R] {f g : LP R}
    (hf : InPos f) (hg : InPos g) : InPos (f * g) := by
  intro n hn
  rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
  apply Finset.sum_eq_zero
  intro m₁ _
  rw [Finsupp.sum]
  apply Finset.sum_eq_zero
  intro m₂ _
  split_ifs with hsum
  · by_cases h1 : m₁ < 0
    · rw [hf m₁ h1, zero_mul]
    · have h2 : m₂ < 0 := by omega
      rw [hg m₂ h2, mul_zero]
  · rfl

private lemma inNeg_zero {R : Type*} [CommRing R] : InNeg (0 : LP R) := by
  intro n _; exact lp_coeff_zero n

private lemma inNeg_one {R : Type*} [CommRing R] : InNeg (1 : LP R) := by
  intro n hn
  rw [← T_zero, lp_coeff_T]
  simp [ne_of_lt hn]

private lemma inNeg_C {R : Type*} [CommRing R] (c : R) : InNeg (C c : LP R) := by
  intro n hn
  rw [lp_coeff_C]
  simp [ne_of_lt hn]

private lemma inNeg_T {R : Type*} [CommRing R] (m : ℤ) (hm : m ≤ 0) :
    InNeg (T m : LP R) := by
  intro n hn
  rw [lp_coeff_T]
  have hne : m ≠ n := by omega
  simp [hne]

private lemma inNeg_add {R : Type*} [CommRing R] {f g : LP R}
    (hf : InNeg f) (hg : InNeg g) : InNeg (f + g) := by
  intro n hn
  rw [lp_coeff_add, hf n hn, hg n hn, add_zero]

private lemma inNeg_neg {R : Type*} [CommRing R] {f : LP R} (hf : InNeg f) :
    InNeg (-f) := by
  intro n hn
  rw [lp_coeff_neg, hf n hn, neg_zero]

private lemma inNeg_sub {R : Type*} [CommRing R] {f g : LP R}
    (hf : InNeg f) (hg : InNeg g) : InNeg (f - g) := by
  rw [sub_eq_add_neg]; exact inNeg_add hf (inNeg_neg hg)

private lemma inNeg_C_mul {R : Type*} [CommRing R] (c : R) {f : LP R} (hf : InNeg f) :
    InNeg (C c * f) := by
  intro n hn
  rw [lp_coeff_C_mul, hf n hn, mul_zero]

private lemma inNeg_mul {R : Type*} [CommRing R] {f g : LP R}
    (hf : InNeg f) (hg : InNeg g) : InNeg (f * g) := by
  intro n hn
  rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
  apply Finset.sum_eq_zero
  intro m₁ _
  rw [Finsupp.sum]
  apply Finset.sum_eq_zero
  intro m₂ _
  split_ifs with hsum
  · by_cases h1 : 0 < m₁
    · rw [hf m₁ h1, zero_mul]
    · have h2 : 0 < m₂ := by omega
      rw [hg m₂ h2, mul_zero]
  · rfl

private lemma coeff_eq_zero_of_inPos_inNeg {R : Type*} [CommRing R] {f : LP R}
    (hp : InPos f) (hn : InNeg f) : f = C (f.coeff 0) := by
  apply lp_ext
  intro m
  rw [lp_coeff_C]
  split_ifs with h
  · subst h; rfl
  · rcases lt_or_gt_of_ne (Ne.symm h) with hlt | hgt
    · exact hp m hlt
    · exact hn m hgt

-- Counterexample data over ℚ

private noncomputable def GN0 : Matrix (Fin 1) (Fin 1) (LP ℚ) :=
  Matrix.of fun _ _ => T 2

private noncomputable def GP0 : Matrix (Fin 1) (Fin 1) (LP ℚ) :=
  Matrix.of fun _ _ => T (-2)

private noncomputable def e1 : Matrix (Fin 1) (Fin 1) (LP ℚ) :=
  Matrix.of fun _ _ => 1

private noncomputable def e2 : Matrix (Fin 1) (Fin 1) (LP ℚ) :=
  Matrix.of fun _ _ => C (2 : ℚ) * (T (-1) + T 1)

private lemma isVB_GN0 : IsVB GN0 := by
  refine ⟨Matrix.of fun _ _ => T (-2), ?_, ?_⟩ <;>
  · apply mat_fin1_ext
    rw [Matrix.mul_apply, Fin.sum_univ_one]
    simp only [GN0, Matrix.of_apply, Matrix.one_apply_eq]
    rw [← T_add]; norm_num

private lemma isVB_GP0 : IsVB GP0 := by
  refine ⟨Matrix.of fun _ _ => T 2, ?_, ?_⟩ <;>
  · apply mat_fin1_ext
    rw [Matrix.mul_apply, Fin.sum_univ_one]
    simp only [GP0, Matrix.of_apply, Matrix.one_apply_eq]
    rw [← T_add]; norm_num

private noncomputable def mk2 (a b c d : LP ℚ) : Matrix Idx Idx (LP ℚ) :=
  Matrix.of fun r s => match r, s with
    | Sum.inl _, Sum.inl _ => a
    | Sum.inl _, Sum.inr _ => b
    | Sum.inr _, Sum.inl _ => c
    | Sum.inr _, Sum.inr _ => d

private lemma matInPos_mk2 {a b c d : LP ℚ}
    (ha : InPos a) (hb : InPos b) (hc : InPos c) (hd : InPos d) :
    MatInPos (mk2 a b c d) := by
  intro r s
  rcases idx_eq_cases r with rfl | rfl <;> rcases idx_eq_cases s with rfl | rfl <;>
    simpa [mk2, i0, i1]

private lemma matInNeg_mk2 {a b c d : LP ℚ}
    (ha : InNeg a) (hb : InNeg b) (hc : InNeg c) (hd : InNeg d) :
    MatInNeg (mk2 a b c d) := by
  intro r s
  rcases idx_eq_cases r with rfl | rfl <;> rcases idx_eq_cases s with rfl | rfl <;>
    simpa [mk2, i0, i1]

private lemma extTrans_entries (e : Matrix (Fin 1) (Fin 1) (LP ℚ)) :
    extTrans GN0 GP0 e i0 i0 = T 2 ∧
    extTrans GN0 GP0 e i0 i1 = e 0 0 ∧
    extTrans GN0 GP0 e i1 i0 = 0 ∧
    extTrans GN0 GP0 e i1 i1 = T (-2) := by
  simp [extTrans, GN0, GP0, i0, i1, Matrix.fromBlocks]

private lemma isVBIso_trans {R : Type*} [CommRing R] {I J K : Type*}
    [Fintype I] [Fintype J] [Fintype K] [DecidableEq I] [DecidableEq J] [DecidableEq K]
    {G : Matrix I I (LP R)} {H : Matrix J J (LP R)} {L : Matrix K K (LP R)}
    (h1 : IsVBIso G H) (h2 : IsVBIso H L) : IsVBIso G L := by
  rcases h1 with ⟨φ₀, φ₁, ψ₀, ψ₁, hφ, hψ, hl0, hl1, hr0, hr1⟩
  rcases h2 with ⟨α₀, α₁, β₀, β₁, hα, hβ, al0, al1, ar0, ar1⟩
  refine ⟨α₀ * φ₀, α₁ * φ₁, ψ₀ * β₀, ψ₁ * β₁, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro k i
      rw [Matrix.mul_apply]
      clear hl0 hl1 hr0 hr1 al0 al1 ar0 ar1
      induction (Finset.univ : Finset J) using Finset.induction_on with
      | empty => simpa using inPos_zero
      | @insert j s hj ih =>
        rw [Finset.sum_insert hj]
        exact inPos_add (inPos_mul (hα.1 k j) (hφ.1 j i)) ih
    · intro k i
      rw [Matrix.mul_apply]
      clear hl0 hl1 hr0 hr1 al0 al1 ar0 ar1
      induction (Finset.univ : Finset J) using Finset.induction_on with
      | empty => simpa using inNeg_zero
      | @insert j s hj ih =>
        rw [Finset.sum_insert hj]
        exact inNeg_add (inNeg_mul (hα.2.1 k j) (hφ.2.1 j i)) ih
    · calc (α₁ * φ₁) * G = α₁ * (φ₁ * G) := Matrix.mul_assoc _ _ _
        _ = α₁ * (H * φ₀) := by rw [hφ.2.2]
        _ = (α₁ * H) * φ₀ := (Matrix.mul_assoc _ _ _).symm
        _ = (L * α₀) * φ₀ := by rw [hα.2.2]
        _ = L * (α₀ * φ₀) := Matrix.mul_assoc _ _ _
  · refine ⟨?_, ?_, ?_⟩
    · intro i k
      rw [Matrix.mul_apply]
      induction (Finset.univ : Finset J) using Finset.induction_on with
      | empty => simpa using inPos_zero
      | @insert j s hj ih =>
        rw [Finset.sum_insert hj]
        exact inPos_add (inPos_mul (hψ.1 i j) (hβ.1 j k)) ih
    · intro i k
      rw [Matrix.mul_apply]
      induction (Finset.univ : Finset J) using Finset.induction_on with
      | empty => simpa using inNeg_zero
      | @insert j s hj ih =>
        rw [Finset.sum_insert hj]
        exact inNeg_add (inNeg_mul (hψ.2.1 i j) (hβ.2.1 j k)) ih
    · calc (ψ₁ * β₁) * L = ψ₁ * (β₁ * L) := Matrix.mul_assoc _ _ _
        _ = ψ₁ * (H * β₀) := by rw [hβ.2.2]
        _ = (ψ₁ * H) * β₀ := (Matrix.mul_assoc _ _ _).symm
        _ = (G * ψ₀) * β₀ := by rw [hψ.2.2]
        _ = G * (ψ₀ * β₀) := Matrix.mul_assoc _ _ _
  · calc (ψ₀ * β₀) * (α₀ * φ₀) = ψ₀ * ((β₀ * α₀) * φ₀) := by
          simp only [Matrix.mul_assoc]
      _ = ψ₀ * φ₀ := by rw [al0, Matrix.one_mul]
      _ = 1 := hl0
  · calc (ψ₁ * β₁) * (α₁ * φ₁) = ψ₁ * ((β₁ * α₁) * φ₁) := by
          simp only [Matrix.mul_assoc]
      _ = ψ₁ * φ₁ := by rw [al1, Matrix.one_mul]
      _ = 1 := hl1
  · calc (α₀ * φ₀) * (ψ₀ * β₀) = α₀ * ((φ₀ * ψ₀) * β₀) := by
          simp only [Matrix.mul_assoc]
      _ = α₀ * β₀ := by rw [hr0, Matrix.one_mul]
      _ = 1 := ar0
  · calc (α₁ * φ₁) * (ψ₁ * β₁) = α₁ * ((φ₁ * ψ₁) * β₁) := by
          simp only [Matrix.mul_assoc]
      _ = α₁ * β₁ := by rw [hr1, Matrix.one_mul]
      _ = 1 := ar1

private lemma isVBIso_symm {R : Type*} [CommRing R] {I J : Type*}
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {G : Matrix I I (LP R)} {H : Matrix J J (LP R)}
    (h : IsVBIso G H) : IsVBIso H G := by
  rcases h with ⟨φ₀, φ₁, ψ₀, ψ₁, hφ, hψ, hl0, hl1, hr0, hr1⟩
  exact ⟨ψ₀, ψ₁, φ₀, φ₁, hψ, hφ, hr0, hr1, hl0, hl1⟩

-- Trivialization of extTrans GN0 GP0 e1 ≅ O ⊕ O

private lemma ext1_iso_triv : IsVBIso (extTrans GN0 GP0 e1) (1 : Matrix Idx Idx (LP ℚ)) := by
  let A1 := mk2 (T 2) 1 (-1) 0
  let A1i := mk2 0 (-1) 1 (T 2)
  let B1 := mk2 1 0 (-T (-2)) 1
  let B1i := mk2 1 0 (T (-2)) 1
  have hA1pos : MatInPos A1 :=
    matInPos_mk2 (inPos_T 2 (by omega)) inPos_one (inPos_neg inPos_one) inPos_zero
  have hA1ipos : MatInPos A1i :=
    matInPos_mk2 inPos_zero (inPos_neg inPos_one) inPos_one (inPos_T 2 (by omega))
  have hB1neg : MatInNeg B1 :=
    matInNeg_mk2 inNeg_one inNeg_zero (inNeg_neg (inNeg_T (-2) (by omega))) inNeg_one
  have hB1ineg : MatInNeg B1i :=
    matInNeg_mk2 inNeg_one inNeg_zero (inNeg_T (-2) (by omega)) inNeg_one
  have hA1l : A1i * A1 = 1 := by
    apply mat_idx_ext <;>
      simp [mul_idx_apply, A1, A1i, mk2, Matrix.one_apply_eq,
        Matrix.one_apply_ne (by decide : i0 ≠ i1), Matrix.one_apply_ne (by decide : i1 ≠ i0),
        i0, i1]
  have hA1r : A1 * A1i = 1 := by
    apply mat_idx_ext <;>
      simp [mul_idx_apply, A1, A1i, mk2, Matrix.one_apply_eq,
        Matrix.one_apply_ne (by decide : i0 ≠ i1), Matrix.one_apply_ne (by decide : i1 ≠ i0),
        i0, i1]
  have hB1l : B1i * B1 = 1 := by
    apply mat_idx_ext <;>
      simp [mul_idx_apply, B1, B1i, mk2, Matrix.one_apply_eq,
        Matrix.one_apply_ne (by decide : i0 ≠ i1), Matrix.one_apply_ne (by decide : i1 ≠ i0),
        i0, i1]
  have hB1r : B1 * B1i = 1 := by
    apply mat_idx_ext <;>
      simp [mul_idx_apply, B1, B1i, mk2, Matrix.one_apply_eq,
        Matrix.one_apply_ne (by decide : i0 ≠ i1), Matrix.one_apply_ne (by decide : i1 ≠ i0),
        i0, i1]
  have hglue : B1 * extTrans GN0 GP0 e1 = 1 * A1 := by
    rw [Matrix.one_mul]
    have he := extTrans_entries e1
    have hTm22 : (T (-2) : LP ℚ) * T 2 = 1 := by rw [← T_add]; norm_num
    apply mat_idx_ext
    · rw [mul_idx_apply, he.1, he.2.2.1]; simp [B1, A1, mk2, i0, i1]
    · rw [mul_idx_apply, he.2.1, he.2.2.2]; simp [B1, A1, mk2, e1, i0, i1]
    · rw [mul_idx_apply, he.1, he.2.2.1]
      simp only [B1, A1, mk2, i0, i1, Matrix.of_apply, mul_zero, add_zero, neg_mul]
      rw [hTm22]
    · rw [mul_idx_apply, he.2.1, he.2.2.2]; simp [B1, A1, mk2, e1, i0, i1]
  have hglue_inv : B1i * 1 = extTrans GN0 GP0 e1 * A1i := by
    calc B1i * 1 = B1i * (A1 * A1i) := by rw [hA1r]
      _ = B1i * (B1 * extTrans GN0 GP0 e1 * A1i) := by rw [← Matrix.one_mul A1, ← hglue]
      _ = (B1i * B1) * (extTrans GN0 GP0 e1 * A1i) := by simp only [Matrix.mul_assoc]
      _ = extTrans GN0 GP0 e1 * A1i := by rw [hB1l, Matrix.one_mul]
  exact ⟨A1, B1, A1i, B1i, ⟨hA1pos, hB1neg, hglue⟩, ⟨hA1ipos, hB1ineg, hglue_inv⟩,
    hA1l, hB1l, hA1r, hB1r⟩

-- Trivialization of extTrans GN0 GP0 e2 ≅ O ⊕ O

private lemma ext2_iso_triv : IsVBIso (extTrans GN0 GP0 e2) (1 : Matrix Idx Idx (LP ℚ)) := by
  let A2 := mk2 (1 - T 2) (-(C (2 : ℚ) * T 1)) (C (1 / 2 : ℚ) * T 1) 1
  let A2i := mk2 1 (C (2 : ℚ) * T 1) (-(C (1 / 2 : ℚ) * T 1)) (1 - T 2)
  let B2 := mk2 (T (-2) - 1) (-(C (2 : ℚ) * T (-1))) (C (1 / 2 : ℚ) * T (-1)) (-1)
  let B2i := mk2 (-1) (C (2 : ℚ) * T (-1)) (-(C (1 / 2 : ℚ) * T (-1))) (T (-2) - 1)
  have hA2pos : MatInPos A2 :=
    matInPos_mk2 (inPos_sub inPos_one (inPos_T 2 (by omega)))
      (inPos_neg (inPos_C_mul _ (inPos_T 1 (by omega))))
      (inPos_C_mul _ (inPos_T 1 (by omega))) inPos_one
  have hA2ipos : MatInPos A2i :=
    matInPos_mk2 inPos_one (inPos_C_mul _ (inPos_T 1 (by omega)))
      (inPos_neg (inPos_C_mul _ (inPos_T 1 (by omega))))
      (inPos_sub inPos_one (inPos_T 2 (by omega)))
  have hB2neg : MatInNeg B2 :=
    matInNeg_mk2 (inNeg_sub (inNeg_T (-2) (by omega)) inNeg_one)
      (inNeg_neg (inNeg_C_mul _ (inNeg_T (-1) (by omega))))
      (inNeg_C_mul _ (inNeg_T (-1) (by omega))) (inNeg_neg inNeg_one)
  have hB2ineg : MatInNeg B2i :=
    matInNeg_mk2 (inNeg_neg inNeg_one)
      (inNeg_C_mul _ (inNeg_T (-1) (by omega)))
      (inNeg_neg (inNeg_C_mul _ (inNeg_T (-1) (by omega))))
      (inNeg_sub (inNeg_T (-2) (by omega)) inNeg_one)
  have hc2h : (C (2 : ℚ) : LP ℚ) * C (1 / 2 : ℚ) = 1 := by
    rw [← map_mul]; norm_num
  have hch2 : (C (1 / 2 : ℚ) : LP ℚ) * C (2 : ℚ) = 1 := by
    rw [← map_mul]; norm_num
  have hT11 : (T 1 : LP ℚ) * T 1 = T 2 := by rw [← T_add]; norm_num
  have hTm1m1 : (T (-1) : LP ℚ) * T (-1) = T (-2) := by rw [← T_add]; norm_num
  have hTm22 : (T (-2) : LP ℚ) * T 2 = 1 := by rw [← T_add]; norm_num
  have hTm2m1 : (T (-2) : LP ℚ) * T (-1) = T (-3) := by rw [← T_add]; norm_num
  have hTm1m2 : (T (-1) : LP ℚ) * T (-2) = T (-3) := by rw [← T_add]; norm_num
  have hTm21 : (T (-2) : LP ℚ) * T 1 = T (-1) := by rw [← T_add]; norm_num
  have hTm12 : (T (-1) : LP ℚ) * T 2 = T 1 := by rw [← T_add]; norm_num
  have hTm11 : (T (-1) : LP ℚ) * T 1 = 1 := by rw [← T_add]; norm_num
  have hA2l : A2i * A2 = 1 := by
    apply mat_idx_ext
    · simp only [mul_idx_apply, A2, A2i, mk2, i0, i1, Matrix.of_apply, Matrix.one_apply_eq]
      linear_combination (T 1 * T 1) * hc2h + hT11
    · simp only [mul_idx_apply, A2, A2i, mk2, i0, i1, Matrix.of_apply,
        Matrix.one_apply_ne (by decide : i0 ≠ i1)]
      ring
    · simp only [mul_idx_apply, A2, A2i, mk2, i0, i1, Matrix.of_apply,
        Matrix.one_apply_ne (by decide : i1 ≠ i0)]
      ring
    · simp only [mul_idx_apply, A2, A2i, mk2, i0, i1, Matrix.of_apply, Matrix.one_apply_eq]
      linear_combination (T 1 * T 1) * hch2 + hT11
  have hA2r : A2 * A2i = 1 := by
    apply mat_idx_ext
    · simp only [mul_idx_apply, A2, A2i, mk2, i0, i1, Matrix.of_apply, Matrix.one_apply_eq]
      linear_combination (T 1 * T 1) * hc2h + hT11
    · simp only [mul_idx_apply, A2, A2i, mk2, i0, i1, Matrix.of_apply,
        Matrix.one_apply_ne (by decide : i0 ≠ i1)]
      ring
    · simp only [mul_idx_apply, A2, A2i, mk2, i0, i1, Matrix.of_apply,
        Matrix.one_apply_ne (by decide : i1 ≠ i0)]
      ring
    · simp only [mul_idx_apply, A2, A2i, mk2, i0, i1, Matrix.of_apply, Matrix.one_apply_eq]
      linear_combination (T 1 * T 1) * hch2 + hT11
  have hB2l : B2i * B2 = 1 := by
    apply mat_idx_ext
    · simp only [mul_idx_apply, B2, B2i, mk2, i0, i1, Matrix.of_apply, Matrix.one_apply_eq]
      linear_combination (T (-1) * T (-1)) * hc2h + hTm1m1
    · simp only [mul_idx_apply, B2, B2i, mk2, i0, i1, Matrix.of_apply,
        Matrix.one_apply_ne (by decide : i0 ≠ i1)]
      ring
    · simp only [mul_idx_apply, B2, B2i, mk2, i0, i1, Matrix.of_apply,
        Matrix.one_apply_ne (by decide : i1 ≠ i0)]
      ring
    · simp only [mul_idx_apply, B2, B2i, mk2, i0, i1, Matrix.of_apply, Matrix.one_apply_eq]
      linear_combination (T (-1) * T (-1)) * hch2 + hTm1m1
  have hB2r : B2 * B2i = 1 := by
    apply mat_idx_ext
    · simp only [mul_idx_apply, B2, B2i, mk2, i0, i1, Matrix.of_apply, Matrix.one_apply_eq]
      linear_combination (T (-1) * T (-1)) * hc2h + hTm1m1
    · simp only [mul_idx_apply, B2, B2i, mk2, i0, i1, Matrix.of_apply,
        Matrix.one_apply_ne (by decide : i0 ≠ i1)]
      ring
    · simp only [mul_idx_apply, B2, B2i, mk2, i0, i1, Matrix.of_apply,
        Matrix.one_apply_ne (by decide : i1 ≠ i0)]
      ring
    · simp only [mul_idx_apply, B2, B2i, mk2, i0, i1, Matrix.of_apply, Matrix.one_apply_eq]
      linear_combination (T (-1) * T (-1)) * hch2 + hTm1m1
  have hglue : B2 * extTrans GN0 GP0 e2 = 1 * A2 := by
    rw [Matrix.one_mul]
    have he := extTrans_entries e2
    apply mat_idx_ext
    · rw [mul_idx_apply, he.1, he.2.2.1]
      simp only [B2, A2, mk2, i0, i1, Matrix.of_apply]
      linear_combination hTm22
    · rw [mul_idx_apply, he.2.1, he.2.2.2]
      simp only [B2, A2, mk2, e2, i0, i1, Matrix.of_apply]
      linear_combination C (2 : ℚ) * hTm2m1 + C (2 : ℚ) * hTm21 - C (2 : ℚ) * hTm1m2
    · rw [mul_idx_apply, he.1, he.2.2.1]
      simp only [B2, A2, mk2, i0, i1, Matrix.of_apply]
      linear_combination C (1 / 2 : ℚ) * hTm12
    · rw [mul_idx_apply, he.2.1, he.2.2.2]
      simp only [B2, A2, mk2, e2, i0, i1, Matrix.of_apply]
      linear_combination (T (-1) * T (-1) + T (-1) * T 1) * hch2 + hTm1m1 + hTm11
  have hglue_inv : B2i * 1 = extTrans GN0 GP0 e2 * A2i := by
    calc B2i * 1 = B2i * (A2 * A2i) := by rw [hA2r]
      _ = B2i * (B2 * extTrans GN0 GP0 e2 * A2i) := by rw [← Matrix.one_mul A2, ← hglue]
      _ = (B2i * B2) * (extTrans GN0 GP0 e2 * A2i) := by simp only [Matrix.mul_assoc]
      _ = extTrans GN0 GP0 e2 * A2i := by rw [hB2l, Matrix.one_mul]
  exact ⟨A2, B2, A2i, B2i, ⟨hA2pos, hB2neg, hglue⟩, ⟨hA2ipos, hB2ineg, hglue_inv⟩,
    hA2l, hB2l, hA2r, hB2r⟩

private lemma ext1_iso_ext2 :
    IsVBIso (extTrans GN0 GP0 e1) (extTrans GN0 GP0 e2) :=
  isVBIso_trans ext1_iso_triv (isVBIso_symm ext2_iso_triv)

-- Non-isomorphism of SE1 and SE2 even up to arbitrary automorphisms of N and P

private lemma not_sesIso_e1_e2 : ¬ IsSESIso GN0 GP0 e1 e2 := by
  rintro ⟨α₀, α₁, α₀', α₁', β₀, β₁, β₀', β₁', γ₀, γ₁, γ₀', γ₁',
    hα, _, _, _, _, _, hβ, _, _, _, _, _, hγ, _, _, _, hγr0, _,
    _, hinc1, hproj0, _⟩
  have hα_eq : α₁ 0 0 = α₀ 0 0 := by
    have h : (α₁ * GN0) 0 0 = (GN0 * α₀) 0 0 := congr_fun (congr_fun hα.2.2 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_one, GN0, Matrix.of_apply] at h
    have hmul : α₁ 0 0 * T 2 * T (-2) = T 2 * α₀ 0 0 * T (-2) :=
      congr_arg (· * T (-2)) h
    have hT : (T 2 : LP ℚ) * T (-2) = 1 := by rw [← T_add]; norm_num
    linear_combination hmul - (α₁ 0 0 - α₀ 0 0) * hT
  have hα_const : α₀ 0 0 = C ((α₀ 0 0).coeff 0) :=
    coeff_eq_zero_of_inPos_inNeg (hα.1 0 0) (hα_eq ▸ hα.2.1 0 0)
  have hγ_eq : γ₁ 0 0 = γ₀ 0 0 := by
    have h : (γ₁ * GP0) 0 0 = (GP0 * γ₀) 0 0 := congr_fun (congr_fun hγ.2.2 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_one, GP0, Matrix.of_apply] at h
    have hmul : γ₁ 0 0 * T (-2) * T 2 = T (-2) * γ₀ 0 0 * T 2 :=
      congr_arg (· * T 2) h
    have hT : (T (-2) : LP ℚ) * T 2 = 1 := by rw [← T_add]; norm_num
    linear_combination hmul - (γ₁ 0 0 - γ₀ 0 0) * hT
  have hγ_const : γ₀ 0 0 = C ((γ₀ 0 0).coeff 0) :=
    coeff_eq_zero_of_inPos_inNeg (hγ.1 0 0) (hγ_eq ▸ hγ.2.1 0 0)
  have hβ1_00 : β₁ i0 i0 = α₁ 0 0 := by
    have h : (β₁ * extIncl (R := ℚ) (Fin 1) (Fin 1)) i0 0 =
        (extIncl (R := ℚ) (Fin 1) (Fin 1) * α₁) i0 0 := congr_fun (congr_fun hinc1 i0) 0
    simpa [Matrix.mul_apply, sum_idx, extIncl, i0, i1] using h
  have hβ0_11 : β₀ i1 i1 = γ₀ 0 0 := by
    have h : (extProj (R := ℚ) (Fin 1) (Fin 1) * β₀) 0 i1 =
        (γ₀ * extProj (R := ℚ) (Fin 1) (Fin 1)) 0 i1 := congr_fun (congr_fun hproj0 0) i1
    simpa [Matrix.mul_apply, sum_idx, extProj, i0, i1] using h
  have hglue01 :
      β₁ i0 i0 * 1 + β₁ i0 i1 * T (-2) =
      T 2 * β₀ i0 i1 + (C (2 : ℚ) * (T (-1) + T 1)) * β₀ i1 i1 := by
    have h : (β₁ * extTrans GN0 GP0 e1) i0 i1 =
        (extTrans GN0 GP0 e2 * β₀) i0 i1 := congr_fun (congr_fun hβ.2.2 i0) i1
    have he1 := extTrans_entries e1
    have he2 := extTrans_entries e2
    rw [mul_idx_apply, mul_idx_apply, he1.2.1, he1.2.2.2, he2.1, he2.2.1] at h
    simpa [e1, e2] using h
  have hc1 : (β₁ i0 i0 * 1 + β₁ i0 i1 * T (-2)).coeff 1 =
      (T 2 * β₀ i0 i1 + (C (2 : ℚ) * (T (-1) + T 1)) * β₀ i1 i1).coeff 1 :=
    congr_arg (fun f : LP ℚ => f.coeff 1) hglue01
  rw [hβ1_00, hα_eq, hα_const, hβ0_11, hγ_const] at hc1
  simp only [mul_one, lp_coeff_add, lp_coeff_C, lp_coeff_mul_T, lp_coeff_T_mul] at hc1
  have hu1 : (β₁ i0 i1).coeff (1 - (-2)) = 0 := hβ.2.1 i0 i1 (1 - (-2)) (by omega)
  have hu0 : (β₀ i0 i1).coeff (1 - 2) = 0 := hβ.1 i0 i1 (1 - 2) (by omega)
  rw [hu1, hu0] at hc1
  have hrhs : (C (2 : ℚ) * (T (-1) + T 1) * C ((γ₀ 0 0).coeff 0)).coeff 1 =
      2 * (γ₀ 0 0).coeff 0 := by
    have hrew : (C (2 : ℚ) : LP ℚ) * (T (-1) + T 1) * C ((γ₀ 0 0).coeff 0) =
        C (2 * (γ₀ 0 0).coeff 0) * T (-1) + C (2 * (γ₀ 0 0).coeff 0) * T 1 := by
      rw [map_mul]; ring
    rw [hrew, lp_coeff_add, lp_coeff_C_mul, lp_coeff_C_mul, lp_coeff_T, lp_coeff_T]
    simp
  rw [hrhs] at hc1
  have hc_zero : (γ₀ 0 0).coeff 0 = 0 := by
    have : (0 : ℚ) = 2 * (γ₀ 0 0).coeff 0 := by simpa using hc1
    linarith
  have hγ0_zero : γ₀ 0 0 = 0 := by
    rw [hγ_const, hc_zero, map_zero]
  have h1 : (γ₀ * γ₀') 0 0 = (1 : Matrix (Fin 1) (Fin 1) (LP ℚ)) 0 0 :=
    congr_fun (congr_fun hγr0 0) 0
  simp [Matrix.mul_apply, hγ0_zero] at h1

-- Specialization at t = 1/3

private noncomputable def evalThird : LP (Polynomial ℚ) →+* LP ℚ :=
  mapLP (Polynomial.evalRingHom (1 / 3 : ℚ))

private lemma evalThird_inPos {f : LP (Polynomial ℚ)} (hf : InPos f) :
    InPos (evalThird f) := by
  intro n hn
  rw [evalThird, lp_coeff_mapLP, hf n hn, map_zero]

private lemma evalThird_inNeg {f : LP (Polynomial ℚ)} (hf : InNeg f) :
    InNeg (evalThird f) := by
  intro n hn
  rw [evalThird, lp_coeff_mapLP, hf n hn, map_zero]

private lemma evalThird_pullback (f : LP ℚ) :
    evalThird (mapLP Polynomial.C f) = f := by
  apply lp_ext
  intro n
  rw [evalThird, lp_coeff_mapLP, lp_coeff_mapLP]
  simp

private lemma map_evalThird_mul {I J K : Type*} [Fintype J]
    (A : Matrix I J (LP (Polynomial ℚ))) (B : Matrix J K (LP (Polynomial ℚ))) :
    (A * B).map evalThird = A.map evalThird * B.map evalThird := by
  ext i k
  simp [Matrix.mul_apply, map_sum, map_mul]

private lemma map_evalThird_one {I : Type*} [DecidableEq I] :
    (1 : Matrix I I (LP (Polynomial ℚ))).map evalThird = 1 := by
  ext i j
  by_cases h : i = j
  · subst h; simp
  · simp [h]

private lemma isVBIso_map_evalThird {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    {G : Matrix I I (LP (Polynomial ℚ))} {H : Matrix J J (LP (Polynomial ℚ))}
    (h : IsVBIso G H) : IsVBIso (G.map evalThird) (H.map evalThird) := by
  rcases h with ⟨φ₀, φ₁, ψ₀, ψ₁, hφ, hψ, hl0, hl1, hr0, hr1⟩
  refine ⟨φ₀.map evalThird, φ₁.map evalThird, ψ₀.map evalThird, ψ₁.map evalThird,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun i j => evalThird_inPos (hφ.1 i j), fun i j => evalThird_inNeg (hφ.2.1 i j), ?_⟩
    rw [← map_evalThird_mul, ← map_evalThird_mul, hφ.2.2]
  · refine ⟨fun i j => evalThird_inPos (hψ.1 i j), fun i j => evalThird_inNeg (hψ.2.1 i j), ?_⟩
    rw [← map_evalThird_mul, ← map_evalThird_mul, hψ.2.2]
  · rw [← map_evalThird_mul, hl0, map_evalThird_one]
  · rw [← map_evalThird_mul, hl1, map_evalThird_one]
  · rw [← map_evalThird_mul, hr0, map_evalThird_one]
  · rw [← map_evalThird_mul, hr1, map_evalThird_one]

private noncomputable def eDef1Third : Matrix (Fin 1) (Fin 1) (LP ℚ) :=
  Matrix.of fun _ _ => C (2 / 3 : ℚ) * (T (-1) + 1 + T 1)

private noncomputable def eDef2Third : Matrix (Fin 1) (Fin 1) (LP ℚ) :=
  Matrix.of fun _ _ => C (4 / 3 : ℚ) * T (-1) + C (1 / 3 : ℚ) + C (4 / 3 : ℚ) * T 1

private lemma def1_evalThird :
    (defTrans GN0 GP0 e1 e2).map evalThird = extTrans GN0 GP0 eDef1Third := by
  apply mat_idx_ext
  · simp [defTrans, extTrans, pullbackMat, GN0, i0, evalThird_pullback]
  · simp only [defTrans, extTrans, defCocycle, pullbackMat, e1, e2, eDef1Third,
      i0, i1, Matrix.map_apply, Matrix.fromBlocks_apply₁₂, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
    simp only [map_add, map_mul, evalThird_pullback]
    have h1 : evalThird (C ((1 : Polynomial ℚ) - Polynomial.X)) = C (2 / 3 : ℚ) := by
      rw [evalThird, lp_mapLP_C]
      congr 1; simp; norm_num
    have h2 : evalThird (C (Polynomial.X : Polynomial ℚ)) = C (1 / 3 : ℚ) := by
      rw [evalThird, lp_mapLP_C]
      congr 1; simp
    rw [h1, h2]
    have hc : (C (1 / 3 : ℚ) : LP ℚ) * C (2 : ℚ) = C (2 / 3 : ℚ) := by
      rw [← map_mul]; norm_num
    linear_combination (T (-1) + T 1) * hc
  · simp [defTrans, extTrans, i0, i1]
  · simp [defTrans, extTrans, pullbackMat, GP0, i1, evalThird_pullback]

private lemma def2_evalThird :
    (defTrans GN0 GP0 e2 e1).map evalThird = extTrans GN0 GP0 eDef2Third := by
  apply mat_idx_ext
  · simp [defTrans, extTrans, pullbackMat, GN0, i0, evalThird_pullback]
  · simp only [defTrans, extTrans, defCocycle, pullbackMat, e1, e2, eDef2Third,
      i0, i1, Matrix.map_apply, Matrix.fromBlocks_apply₁₂, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
    simp only [map_add, map_mul, evalThird_pullback]
    have h1 : evalThird (C ((1 : Polynomial ℚ) - Polynomial.X)) = C (2 / 3 : ℚ) := by
      rw [evalThird, lp_mapLP_C]
      congr 1; simp; norm_num
    have h2 : evalThird (C (Polynomial.X : Polynomial ℚ)) = C (1 / 3 : ℚ) := by
      rw [evalThird, lp_mapLP_C]
      congr 1; simp
    rw [h1, h2]
    have hc : (C (2 / 3 : ℚ) : LP ℚ) * C (2 : ℚ) = C (4 / 3 : ℚ) := by
      rw [← map_mul]; norm_num
    linear_combination (T (-1) + T 1) * hc
  · simp [defTrans, extTrans, i0, i1]
  · simp [defTrans, extTrans, pullbackMat, GP0, i1, evalThird_pullback]

-- Distinguish the fibers at t = 1/3 via H⁰(E(-1))

private lemma not_iso_def_third :
    ¬ IsVBIso (extTrans GN0 GP0 eDef1Third) (extTrans GN0 GP0 eDef2Third) := by
  rintro ⟨φ₀, φ₁, ψ₀, ψ₁, hφ, _, hl0, _, _, _⟩
  let v0 : Idx → LP ℚ := fun x => match x with
    | Sum.inl _ => C (2 / 3 : ℚ)
    | Sum.inr _ => 1 - T 1
  let v1 : Idx → LP ℚ := fun x => match x with
    | Sum.inl _ => C (2 / 3 : ℚ)
    | Sum.inr _ => T (-1) - 1
  have hv0_pos : ∀ x, InPos (v0 x) := by
    intro x; rcases idx_eq_cases x with rfl | rfl
    · exact inPos_C _
    · exact inPos_sub inPos_one (inPos_T 1 (by omega))
  have hv1_neg : ∀ x, InNeg (v1 x) := by
    intro x; rcases idx_eq_cases x with rfl | rfl
    · exact inNeg_C _
    · exact inNeg_sub (inNeg_T (-1) (by omega)) inNeg_one
  have hv_glue : v1 = (T 1 : LP ℚ) • (extTrans GN0 GP0 eDef1Third).mulVec v0 := by
    funext x
    have he := extTrans_entries eDef1Third
    rcases idx_eq_cases x with rfl | rfl
    · rw [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, sum_idx, he.1, he.2.1]
      simp only [eDef1Third, Matrix.of_apply, v0, v1, i0, i1]
      have h1 : (T 1 : LP ℚ) * T (-1) = 1 := by rw [← T_add]; norm_num
      have h2 : (T (-1) : LP ℚ) * T 1 = 1 := by rw [← T_add]; norm_num
      have h3 : (T 1 : LP ℚ) * T 1 = T 2 := by rw [← T_add]; norm_num
      linear_combination -C (2 / 3 : ℚ) * (h1 - T 1 * h2 - T 1 * h3)
    · rw [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, sum_idx, he.2.2.1, he.2.2.2]
      simp only [v0, v1, i0, i1]
      have h1 : (T 1 : LP ℚ) * T (-2) = T (-1) := by rw [← T_add]; norm_num
      have h2 : (T (-1) : LP ℚ) * T 1 = 1 := by rw [← T_add]; norm_num
      linear_combination -(1 - T 1) * h1 + h2
  let w0 : Idx → LP ℚ := φ₀.mulVec v0
  let w1 : Idx → LP ℚ := φ₁.mulVec v1
  have hw0_pos : ∀ x, InPos (w0 x) := by
    intro x
    simp only [w0, Matrix.mulVec, dotProduct, sum_idx]
    exact inPos_add (inPos_mul (hφ.1 x i0) (hv0_pos i0)) (inPos_mul (hφ.1 x i1) (hv0_pos i1))
  have hw1_neg : ∀ x, InNeg (w1 x) := by
    intro x
    simp only [w1, Matrix.mulVec, dotProduct, sum_idx]
    exact inNeg_add (inNeg_mul (hφ.2.1 x i0) (hv1_neg i0)) (inNeg_mul (hφ.2.1 x i1) (hv1_neg i1))
  have hw_glue : w1 = (T 1 : LP ℚ) • (extTrans GN0 GP0 eDef2Third).mulVec w0 := by
    calc w1 = φ₁.mulVec ((T 1 : LP ℚ) • (extTrans GN0 GP0 eDef1Third).mulVec v0) := by
          rw [← hv_glue]
      _ = (T 1 : LP ℚ) • (φ₁ * extTrans GN0 GP0 eDef1Third).mulVec v0 := by
          rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec]
      _ = (T 1 : LP ℚ) • (extTrans GN0 GP0 eDef2Third * φ₀).mulVec v0 := by rw [hφ.2.2]
      _ = (T 1 : LP ℚ) • (extTrans GN0 GP0 eDef2Third).mulVec w0 := by rw [Matrix.mulVec_mulVec]
  have he2 := extTrans_entries eDef2Third
  have hs : w1 i1 = T (-1) * w0 i1 := by
    have h := congr_fun hw_glue i1
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, sum_idx,
      he2.2.2.1, he2.2.2.2, zero_mul, zero_add] at h
    have hT : (T 1 : LP ℚ) * T (-2) = T (-1) := by rw [← T_add]; norm_num
    rw [h, ← mul_assoc, hT]
  have hq_deg : ∀ n : ℤ, n ≠ 0 → n ≠ 1 → (w0 i1).coeff n = 0 := by
    intro n hn0 hn1
    by_cases hneg : n < 0
    · exact hw0_pos i1 n hneg
    · have hpos : 0 < n - 1 := by omega
      have h1 := hw1_neg i1 (n - 1) hpos
      rw [hs, lp_coeff_T_mul] at h1
      have hidx : n - 1 - (-1) = n := by omega
      rwa [hidx] at h1
  let α : ℚ := (w0 i1).coeff 0
  let β : ℚ := (w0 i1).coeff 1
  have hq_eq : w0 i1 = C α + C β * T 1 := by
    apply lp_ext
    intro n
    rw [lp_coeff_add, lp_coeff_C, lp_coeff_C_mul, lp_coeff_T]
    by_cases h0 : n = 0
    · subst h0; simp [α]
    · by_cases h1 : n = 1
      · subst h1; simp [β]
      · simp [Ne.symm h0, Ne.symm h1, hq_deg n h0 h1]
  have hr : w1 i0 = T 3 * w0 i0 +
      (C (4 / 3 : ℚ) + C (1 / 3 : ℚ) * T 1 + C (4 / 3 : ℚ) * T 2) * w0 i1 := by
    have h := congr_fun hw_glue i0
    rw [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, sum_idx, he2.1, he2.2.1] at h
    simp only [eDef2Third, Matrix.of_apply] at h
    have hT3 : (T 1 : LP ℚ) * T 2 = T 3 := by rw [← T_add]; norm_num
    have hT0 : (T 1 : LP ℚ) * T (-1) = 1 := by rw [← T_add]; norm_num
    have hT2 : (T 1 : LP ℚ) * T 1 = T 2 := by rw [← T_add]; norm_num
    rw [h]
    linear_combination (w0 i0) * hT3 +
      C (4 / 3 : ℚ) * (w0 i1) * hT0 + C (4 / 3 : ℚ) * (w0 i1) * hT2
  have hr_expand : w1 i0 = T 3 * w0 i0 +
      (C (4 / 3 * α) + C (1 / 3 * α + 4 / 3 * β) * T 1 +
       C (4 / 3 * α + 1 / 3 * β) * T 2 + C (4 / 3 * β) * T 3) := by
    rw [hr, hq_eq]
    have hT2 : (T 1 : LP ℚ) * T 1 = T 2 := by rw [← T_add]; norm_num
    have hT3 : (T 2 : LP ℚ) * T 1 = T 3 := by rw [← T_add]; norm_num
    simp only [map_add, map_mul]
    linear_combination C (1 / 3 : ℚ) * C β * hT2 + C (4 / 3 : ℚ) * C β * hT3
  have hc1 : (1 / 3 : ℚ) * α + (4 / 3 : ℚ) * β = 0 := by
    have h := congr_arg (fun f : LP ℚ => f.coeff 1) hr_expand
    rw [hw1_neg i0 1 (by omega)] at h
    simp only [lp_coeff_add, lp_coeff_T_mul, lp_coeff_C, lp_coeff_C_mul, lp_coeff_T] at h
    have hp := hw0_pos i0 (1 - 3) (by omega)
    rw [hp] at h
    simpa using h.symm
  have hc2 : (4 / 3 : ℚ) * α + (1 / 3 : ℚ) * β = 0 := by
    have h := congr_arg (fun f : LP ℚ => f.coeff 2) hr_expand
    rw [hw1_neg i0 2 (by omega)] at h
    simp only [lp_coeff_add, lp_coeff_T_mul, lp_coeff_C, lp_coeff_C_mul, lp_coeff_T] at h
    have hp := hw0_pos i0 (2 - 3) (by omega)
    rw [hp] at h
    simpa using h.symm
  have hα0 : α = 0 := by linarith
  have hβ0 : β = 0 := by linarith
  have hq0 : w0 i1 = 0 := by rw [hq_eq, hα0, hβ0]; simp
  have hp0 : w0 i0 = 0 := by
    apply lp_ext
    intro n
    rw [lp_coeff_zero]
    by_cases hneg : n < 0
    · exact hw0_pos i0 n hneg
    · have hpos : 0 < n + 3 := by omega
      have h := hw1_neg i0 (n + 3) hpos
      rw [hr, hq0, mul_zero, add_zero, lp_coeff_T_mul] at h
      have hidx : n + 3 - 3 = n := by omega
      rwa [hidx] at h
  have hw0_zero : w0 = 0 := by
    funext x
    rcases idx_eq_cases x with rfl | rfl
    · exact hp0
    · exact hq0
  have hv0_zero : v0 = 0 := by
    calc v0 = (1 : Matrix Idx Idx (LP ℚ)).mulVec v0 := (Matrix.one_mulVec v0).symm
      _ = (ψ₀ * φ₀).mulVec v0 := by rw [hl0]
      _ = ψ₀.mulVec w0 := by rw [Matrix.mulVec_mulVec]
      _ = ψ₀.mulVec 0 := by rw [hw0_zero]
      _ = 0 := Matrix.mulVec_zero ψ₀
  have hbad := congr_arg (fun f : LP ℚ => f.coeff 0) (congr_fun hv0_zero i0)
  rw [Pi.zero_apply, lp_coeff_zero] at hbad
  simp [v0, i0] at hbad

private lemma not_def_iso :
    ¬ IsVBIso (defTrans GN0 GP0 e1 e2) (defTrans GN0 GP0 e2 e1) := by
  intro hiso
  have h3 := isVBIso_map_evalThird hiso
  rw [def1_evalThird, def2_evalThird] at h3
  exact not_iso_def_third h3

end MO373146Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_373146.main) := by
  intro hmain
  have h := hmain ℚ 1 1 MO373146Proof.GN0 MO373146Proof.GP0 MO373146Proof.e1 MO373146Proof.e2
    MO373146Proof.isVB_GN0 MO373146Proof.isVB_GP0
    MO373146Proof.ext1_iso_ext2 MO373146Proof.not_sesIso_e1_e2
  exact MO373146Proof.not_def_iso h
