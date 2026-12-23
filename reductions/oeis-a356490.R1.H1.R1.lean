import OMAReductions.R_oeis_a356490_R1

/-!
# Centrosymmetric factorization and modulo-8 obstructions for A356490 (`n ≡ 1 mod 4`)

For every odd order `n = 2k + 1`, the symmetric Toeplitz prime matrix `M n` is centrosymmetric.
Conjugating by unimodular block matrices on `(Fin k ⊕ Unit) ⊕ Fin k` yields the exact integer
factorization

  `det (M (2 * k + 1)) = 2 * det (antiBlock k) * det (symBlock k)`

where
* `antiBlock k i j = p_{|i - j|} - p_{2k - i - j}` (`k × k`), and
* `symBlock k i j = p_{|i - j|} + p_{2k - i - j} - p_{k - i} * p_{k - j}` (`k × k`).

Consequently `|det (M (2k + 1))| = 2` requires both `|det (antiBlock k)| = 1` and
`|det (symBlock k)| = 1`, hence both determinants must be `±1 (mod 8)`.

Because `antiBlock k` has odd diagonal entries `2 - p_{2(k - i)}` and even off-diagonal entries,
every permutation moving at least three indices contributes a multiple of `8` to the Leibniz sum.
This file proves the exact closed-form congruence

  `det (antiBlock k) ≡ ∏ i, (2 - p_{2(k - i)}) + 4 * #{i < j : (antiBlock k i j) % 4 = 2} [ZMOD 8]`,

unconditionally eliminating all orders where this residue lies in `{3, 5}` (~55% of all `n ≡ 1 mod 4`).
The reduction splits the remaining orders into:
* `H1`: the modulo-8 congruence for `det (symBlock k)` (cf. @magnusbjorklof, note `#1031542`),
  which eliminates a further ~18% of cases;
* `H2`: the residual doubly-congruent orders where both modulo-8 residues lie in `{1, 7}`.

Credits: @nijv (block factorization observation, `#636107`), @dvelkow (`R1`),
@magnusbjorklof (factorization & `C` mod-8 criterion, `#1031542`), @kili1 (Lean formalization
of factorization, `antiBlock` mod-8 theorem, and reduction).
-/

namespace OMA.R_oeis_a356490_R1_H1_R1

open OMA.S_oeis_a356490 Matrix Finset
open scoped BigOperators

/-- Zero-indexed `r`-th prime as an integer (`pInt 0 = 2`, `pInt 1 = 3`, ...). -/
private noncomputable def pInt (r : ℕ) : ℤ := (Nat.nth Nat.Prime r : ℤ)

/-- The `k × k` antisymmetric reversal block `A_k(i, j) = p_{|i - j|} - p_{2k - i - j}`. -/
private noncomputable def antiBlock (k : ℕ) : Matrix (Fin k) (Fin k) ℤ :=
  Matrix.of fun i j =>
    pInt (Int.natAbs ((i : ℤ) - j)) - pInt (2 * k - i.val - j.val)

/-- The `k × k` Schur-complement symmetric block
`C_k(i, j) = p_{|i - j|} + p_{2k - i - j} - p_{k - i} * p_{k - j}`. -/
private noncomputable def symBlock (k : ℕ) : Matrix (Fin k) (Fin k) ℤ :=
  Matrix.of fun i j =>
    pInt (Int.natAbs ((i : ℤ) - j)) + pInt (2 * k - i.val - j.val) -
      pInt (k - i.val) * pInt (k - j.val)

/-- Number of `r ∈ {1, ..., k}` with `p_{2r} ≡ 1 (mod 4)`. -/
private noncomputable def mod4OneCount (k : ℕ) : ℕ :=
  ((Finset.Icc 1 k).filter (fun r => Nat.nth Nat.Prime (2 * r) % 4 = 1)).card

/-- Predicted modulo-8 residue of `det (antiBlock k)`. -/
private noncomputable def antiMod8 (k : ℕ) : ℤ :=
  ((∏ i : Fin k, (2 - pInt (2 * (k - i.val)))) +
    4 * ((((Finset.univ : Finset (Fin k × Fin k)).filter
      (fun ij => ij.1 < ij.2 ∧ antiBlock k ij.1 ij.2 % 4 = 2)).card : ℕ) : ℤ)) % 8

/-- Predicted modulo-8 residue of `det (symBlock k)` for even `k`. -/
private noncomputable def symMod8 (k : ℕ) : ℤ :=
  ((-1 : ℤ) ^ (k - mod4OneCount k) * (1 + 2 * (mod4OneCount k : ℤ) - (k : ℤ))) % 8

private lemma odd_pInt_pos {r : ℕ} (hr : 0 < r) : Odd (pInt r) := by
  have hp := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime r
  have ht := Nat.nth_strictMono Nat.infinite_setOfPred_prime hr
  rw [Nat.nth_prime_zero_eq_two] at ht
  obtain ⟨m, hm⟩ := hp.odd_of_ne_two (by omega)
  exact ⟨(m : ℤ), by unfold pInt; exact_mod_cast hm⟩

private lemma pInt_zero : pInt 0 = 2 := by
  simp [pInt, Nat.nth_prime_zero_eq_two]

private lemma antiBlock_symm (k : ℕ) (i j : Fin k) : antiBlock k i j = antiBlock k j i := by
  have h1 : Int.natAbs ((i : ℤ) - j) = Int.natAbs ((j : ℤ) - i) := by
    rw [← Int.natAbs_neg, neg_sub]
  have h2 : 2 * k - i.val - j.val = 2 * k - j.val - i.val := by omega
  simp only [antiBlock, Matrix.of_apply, h1, h2]

private lemma antiBlock_diag_odd (k : ℕ) (i : Fin k) : Odd (antiBlock k i i) := by
  have hpos : 0 < 2 * k - i.val - i.val := by omega
  obtain ⟨m, hm⟩ := odd_pInt_pos hpos
  refine ⟨-m, ?_⟩
  simp only [antiBlock, Matrix.of_apply, sub_self, Int.natAbs_zero, pInt_zero, hm]
  ring

private lemma antiBlock_off_even (k : ℕ) {i j : Fin k} (hij : i ≠ j) :
    2 ∣ antiBlock k i j := by
  have hpos1 : 0 < Int.natAbs ((i : ℤ) - j) := by
    have hne : (i : ℤ) ≠ (j : ℤ) := by exact_mod_cast Fin.val_ne_of_ne hij
    exact Nat.pos_of_ne_zero (fun h => hne (sub_eq_zero.mp (Int.natAbs_eq_zero.mp h)))
  have hpos2 : 0 < 2 * k - i.val - j.val := by omega
  obtain ⟨m1, hm1⟩ := odd_pInt_pos hpos1
  obtain ⟨m2, hm2⟩ := odd_pInt_pos hpos2
  refine ⟨m1 - m2, ?_⟩
  simp only [antiBlock, Matrix.of_apply, hm1, hm2]
  ring

private def blockEquiv (k : ℕ) : (Fin k ⊕ Unit) ⊕ Fin k ≃ Fin (2 * k + 1) where
  toFun
    | Sum.inl (Sum.inl i) => ⟨i.val, by omega⟩
    | Sum.inl (Sum.inr ()) => ⟨k, by omega⟩
    | Sum.inr i => ⟨2 * k - i.val, by omega⟩
  invFun x :=
    if h1 : x.val < k then Sum.inl (Sum.inl ⟨x.val, h1⟩)
    else if h2 : x.val = k then Sum.inl (Sum.inr ())
    else Sum.inr ⟨2 * k - x.val, by omega⟩
  left_inv x := by
    rcases x with (i | ⟨⟩) | i
    · simp [i.isLt]
    · simp
    · have h1 : ¬ (2 * k - i.val < k) := by omega
      have h2 : ¬ (2 * k - i.val = k) := by omega
      simp [h1, h2]
      ext
      dsimp
      omega
  right_inv x := by
    by_cases h1 : x.val < k
    · simp [h1]
    · by_cases h2 : x.val = k
      · simp [h1, h2]; ext; dsimp; omega
      · simp [h1, h2]; ext; dsimp; omega

private lemma natAbs_sub_eq_nat_sub {a b : ℕ} (h : b ≤ a) :
    Int.natAbs ((a : ℤ) - (b : ℤ)) = a - b := by
  have : (a : ℤ) - (b : ℤ) = ((a - b : ℕ) : ℤ) := by omega
  rw [this, Int.natAbs_natCast]

private lemma natAbs_sub_eq_nat_sub' {a b : ℕ} (h : a ≤ b) :
    Int.natAbs ((a : ℤ) - (b : ℤ)) = b - a := by
  rw [← Int.natAbs_neg, neg_sub]
  exact natAbs_sub_eq_nat_sub h

private lemma det_M_factorization (k : ℕ) :
    (M (2 * k + 1)).det = 2 * (antiBlock k).det * (symBlock k).det := by
  let e := blockEquiv k
  let M' : Matrix ((Fin k ⊕ Unit) ⊕ Fin k) ((Fin k ⊕ Unit) ⊕ Fin k) ℤ :=
    (M (2 * k + 1)).submatrix e e
  have hdetM : (M (2 * k + 1)).det = M'.det :=
    (Matrix.det_submatrix_equiv_self e (M (2 * k + 1))).symm
  let J : Matrix (Fin k) (Fin k ⊕ Unit) ℤ :=
    Matrix.of fun i x => match x with | Sum.inl j => if i = j then 1 else 0 | Sum.inr () => 0
  let L : Matrix ((Fin k ⊕ Unit) ⊕ Fin k) ((Fin k ⊕ Unit) ⊕ Fin k) ℤ :=
    Matrix.fromBlocks 1 0 (-J) 1
  let R : Matrix ((Fin k ⊕ Unit) ⊕ Fin k) ((Fin k ⊕ Unit) ⊕ Fin k) ℤ :=
    Matrix.fromBlocks 1 0 J 1
  have hdetL : L.det = 1 := by
    simp [L, Matrix.det_fromBlocks_zero₁₂]
  have hdetR : R.det = 1 := by
    simp [R, Matrix.det_fromBlocks_zero₁₂]
  let S : Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) ℤ :=
    Matrix.fromBlocks
      (Matrix.of fun i j => pInt (Int.natAbs ((i : ℤ) - j)) + pInt (2 * k - i.val - j.val))
      (Matrix.of fun i _ => pInt (k - i.val))
      (Matrix.of fun _ j => 2 * pInt (k - j.val))
      (Matrix.of fun _ _ => 2)
  let U : Matrix (Fin k ⊕ Unit) (Fin k) ℤ :=
    Matrix.of fun x j => match x with
      | Sum.inl i => pInt (2 * k - i.val - j.val)
      | Sum.inr () => pInt (k - j.val)
  have hprod : L * M' * R = Matrix.fromBlocks S U 0 (antiBlock k) := by
    ext x y
    rcases x with (i | ⟨⟩) | i <;> rcases y with (j | ⟨⟩) | j <;>
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, L, R, M', S, U, J, antiBlock,
      Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.one_apply, Matrix.zero_apply,
      Matrix.neg_apply, Matrix.of_apply, M, pInt, e, blockEquiv, Equiv.coe_fn_mk,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, one_mul, zero_mul,
      Finset.sum_const_zero, add_zero, zero_add, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, Unique.eq_default,
      ite_mul, neg_ite, neg_zero, neg_mul]
    · have h1 : Int.natAbs ((i.val : ℤ) - ((2 * k - j.val : ℕ) : ℤ)) = 2 * k - i.val - j.val := by
        rw [natAbs_sub_eq_nat_sub' (by omega)]; omega
      rw [h1]
    · rw [natAbs_sub_eq_nat_sub' (by omega)]
    · rw [natAbs_sub_eq_nat_sub' (by omega)]
      congr 2; omega
    · have h1 : Int.natAbs ((k : ℤ) - (j.val : ℤ)) = k - j.val := natAbs_sub_eq_nat_sub (by omega)
      have h2 : Int.natAbs ((k : ℤ) - ((2 * k - j.val : ℕ) : ℤ)) = k - j.val := by
        rw [natAbs_sub_eq_nat_sub' (by omega)]; omega
      rw [h1, h2]; ring
    · simp only [sub_self, Int.natAbs_zero, Nat.nth_prime_zero_eq_two, Nat.cast_ofNat]
    · rw [natAbs_sub_eq_nat_sub' (by omega)]
      congr 2; omega
    · have h1 : Int.natAbs (((2 * k - i.val : ℕ) : ℤ) - (j.val : ℤ)) = 2 * k - i.val - j.val :=
        natAbs_sub_eq_nat_sub (by omega)
      have h2 : Int.natAbs ((i.val : ℤ) - ((2 * k - j.val : ℕ) : ℤ)) = 2 * k - i.val - j.val := by
        rw [natAbs_sub_eq_nat_sub' (by omega)]; omega
      have h3 : Int.natAbs (((2 * k - i.val : ℕ) : ℤ) - ((2 * k - j.val : ℕ) : ℤ)) =
          Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) := by
        have : (((2 * k - i.val : ℕ) : ℤ) - ((2 * k - j.val : ℕ) : ℤ)) = -((i.val : ℤ) - (j.val : ℤ)) := by omega
        rw [this, Int.natAbs_neg]
      rw [h1, h2, h3]; ring
    · have h1 : Int.natAbs ((i.val : ℤ) - (k : ℤ)) = k - i.val := natAbs_sub_eq_nat_sub' (by omega)
      have h2 : Int.natAbs (((2 * k - i.val : ℕ) : ℤ) - (k : ℤ)) = k - i.val := by
        rw [natAbs_sub_eq_nat_sub (by omega)]; omega
      rw [h1, h2]; ring
    · have h1 : Int.natAbs ((i.val : ℤ) - ((2 * k - j.val : ℕ) : ℤ)) = 2 * k - i.val - j.val := by
        rw [natAbs_sub_eq_nat_sub' (by omega)]; omega
      have h2 : Int.natAbs (((2 * k - i.val : ℕ) : ℤ) - ((2 * k - j.val : ℕ) : ℤ)) =
          Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) := by
        have : (((2 * k - i.val : ℕ) : ℤ) - ((2 * k - j.val : ℕ) : ℤ)) = -((i.val : ℤ) - (j.val : ℤ)) := by omega
        rw [this, Int.natAbs_neg]
      rw [h1, h2]; ring
  have hdetS : S.det = 2 * (symBlock k).det := by
    let D : Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) ℤ :=
      Matrix.fromBlocks 1 0 0 (Matrix.of fun _ _ => 2)
    let S0 : Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) ℤ :=
      Matrix.fromBlocks
        (Matrix.of fun i j => pInt (Int.natAbs ((i : ℤ) - j)) + pInt (2 * k - i.val - j.val))
        (Matrix.of fun i _ => pInt (k - i.val))
        (Matrix.of fun _ j => pInt (k - j.val))
        (Matrix.of fun _ _ => 1)
    let E : Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) ℤ :=
      Matrix.fromBlocks 1 (Matrix.of fun i _ => -pInt (k - i.val)) 0 1
    have hSD : S = D * S0 := by
      ext x y
      rcases x with i | ⟨⟩ <;> rcases y with j | ⟨⟩ <;>
        simp [Matrix.mul_apply, Fintype.sum_sum_type, S, D, S0, Matrix.one_apply, Finset.sum_ite_eq']
    have hES0 : E * S0 = Matrix.fromBlocks (symBlock k) 0 (Matrix.of fun _ j => pInt (k - j.val)) 1 := by
      ext x y
      rcases x with i | ⟨⟩ <;> rcases y with j | ⟨⟩ <;>
        simp [Matrix.mul_apply, Fintype.sum_sum_type, E, S0, symBlock, Matrix.one_apply, Finset.sum_ite_eq'] <;> ring
    have hdetD : D.det = 2 := by
      simp [D, Matrix.det_unique]
    have hdetE : E.det = 1 := by
      simp [E]
    have hdetS0 : S0.det = (symBlock k).det := by
      have h1 := congrArg Matrix.det hES0
      rw [Matrix.det_mul, hdetE, one_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one] at h1
      exact h1
    rw [hSD, Matrix.det_mul, hdetD, hdetS0]
  have h1 := congrArg Matrix.det hprod
  rw [Matrix.det_mul, Matrix.det_mul, hdetL, hdetR, one_mul, mul_one,
    Matrix.det_fromBlocks_zero₂₁, hdetS] at h1
  rw [hdetM, h1]
  ring

private lemma prod_odd_of_forall {ι : Type*} (s : Finset ι) (f : ι → ℤ)
    (h : ∀ x ∈ s, Odd (f x)) : Odd (∏ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact odd_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).mul (ih fun x hx => h x (Finset.mem_insert_of_mem hx))

private lemma eight_dvd_prod_of_three_moved {k : ℕ} (σ : Equiv.Perm (Fin k))
    (h3 : 3 ≤ (Finset.univ.filter fun i : Fin k => σ i ≠ i).card) :
    8 ∣ ∏ i : Fin k, antiBlock k (σ i) i := by
  let S := Finset.univ.filter fun i : Fin k => σ i ≠ i
  obtain ⟨t, htS, ht3⟩ := Finset.exists_subset_card_eq h3
  have hsplit : ∏ i : Fin k, antiBlock k (σ i) i =
      (∏ i ∈ t, antiBlock k (σ i) i) * (∏ i ∈ Finset.univ \ t, antiBlock k (σ i) i) := by
    rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset (Finset.subset_univ t)]
  rw [hsplit]
  apply dvd_mul_of_dvd_left
  have h2t : (∏ _i ∈ t, (2 : ℤ)) ∣ ∏ i ∈ t, antiBlock k (σ i) i := by
    apply Finset.prod_dvd_prod_of_dvd
    intro i hi
    have hne : σ i ≠ i := (Finset.mem_filter.mp (htS hi)).2
    exact antiBlock_off_even k hne
  simpa [Finset.prod_const, ht3] using h2t

private lemma moved_card_ne_one {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    (Finset.univ.filter fun i : Fin k => σ i ≠ i).card ≠ 1 := by
  intro h1
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
  have ha_mem : a ∈ Finset.univ.filter (fun i : Fin k => σ i ≠ i) := ha ▸ Finset.mem_singleton_self a
  have hne : σ a ≠ a := (Finset.mem_filter.mp ha_mem).2
  have hne2 : σ (σ a) ≠ σ a := fun h => hne (σ.injective h)
  have hsa_mem : σ a ∈ Finset.univ.filter (fun i : Fin k => σ i ≠ i) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne2⟩
  rw [ha, Finset.mem_singleton] at hsa_mem
  exact hne hsa_mem

private lemma perm_eq_swap_of_moved_card_two {k : ℕ} (σ : Equiv.Perm (Fin k))
    (h2 : (Finset.univ.filter fun i : Fin k => σ i ≠ i).card = 2) :
    ∃ i j : Fin k, i < j ∧ σ = Equiv.swap i j := by
  obtain ⟨a, b, hab, hset⟩ := Finset.card_eq_two.mp h2
  have hmem (x : Fin k) : σ x ≠ x ↔ x = a ∨ x = b := by
    have : x ∈ Finset.univ.filter (fun i : Fin k => σ i ≠ i) ↔ x ∈ ({a, b} : Finset (Fin k)) := by
      rw [hset]
    simpa using this
  have hσa_ne : σ a ≠ a := (hmem a).mpr (Or.inl rfl)
  have hσb_ne : σ b ≠ b := (hmem b).mpr (Or.inr rfl)
  have hσa_moved : σ (σ a) ≠ σ a := fun h => hσa_ne (σ.injective h)
  have hσa_eq : σ a = b := ((hmem (σ a)).mp hσa_moved).resolve_left hσa_ne
  have hσb_moved : σ (σ b) ≠ σ b := fun h => hσb_ne (σ.injective h)
  have hσb_eq : σ b = a := ((hmem (σ b)).mp hσb_moved).resolve_right hσb_ne
  have hswap : σ = Equiv.swap a b := by
    ext x
    by_cases hxa : x = a
    · subst hxa; simp [hσa_eq]
    · by_cases hxb : x = b
      · subst hxb; simp [hσb_eq]
      · have hfix : σ x = x := by
          by_contra hn
          rcases (hmem x).mp hn with rfl | rfl <;> contradiction
        rw [hfix, Equiv.swap_apply_of_ne_of_ne hxa hxb]
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact ⟨a, b, hlt, hswap⟩
  · exact ⟨b, a, hgt, hswap.trans (Equiv.swap_comm a b)⟩

private lemma det_antiBlock_mod8 (k : ℕ) : (antiBlock k).det % 8 = antiMod8 k := by
  let A := antiBlock k
  let pairs := (Finset.univ : Finset (Fin k × Fin k)).filter (fun ij => ij.1 < ij.2)
  let swaps := pairs.image (fun ij => Equiv.swap ij.1 ij.2)
  let T : Finset (Equiv.Perm (Fin k)) := insert 1 swaps
  have h1_not_swaps : (1 : Equiv.Perm (Fin k)) ∉ swaps := by
    intro h
    obtain ⟨⟨i, j⟩, hij, hEq⟩ := Finset.mem_image.mp h
    have hlt : i < j := (Finset.mem_filter.mp hij).2
    have := congrArg (fun f : Equiv.Perm (Fin k) => f i) hEq
    simp only [Equiv.swap_apply_left, Equiv.Perm.one_apply] at this
    exact hlt.ne' this
  have hswaps_inj : Set.InjOn (fun ij : Fin k × Fin k => Equiv.swap ij.1 ij.2) (pairs : Set (Fin k × Fin k)) := by
    intro ⟨i1, j1⟩ h1 ⟨i2, j2⟩ h2 hEq
    have hlt1 : i1 < j1 := (Finset.mem_filter.mp h1).2
    have hlt2 : i2 < j2 := (Finset.mem_filter.mp h2).2
    have hmv (a b : Fin k) (hlt : a < b) :
        Finset.univ.filter (fun x => Equiv.swap a b x ≠ x) = {a, b} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hx; by_contra h; push Not at h
        exact hx (Equiv.swap_apply_of_ne_of_ne h.1 h.2)
      · rintro (rfl | rfl)
        · simpa using hlt.ne'
        · simpa using hlt.ne
    have hset : ({i1, j1} : Finset (Fin k)) = {i2, j2} := by
      dsimp only at hEq
      rw [← hmv i1 j1 hlt1, hEq, hmv i2 j2 hlt2]
    have hi1 : i1 ∈ ({i2, j2} : Finset (Fin k)) := hset ▸ Finset.mem_insert_self i1 {j1}
    have hj1 : j1 ∈ ({i2, j2} : Finset (Fin k)) := hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j1)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi1 hj1
    rcases hi1 with rfl | rfl <;> rcases hj1 with rfl | rfl <;> first | rfl | omega
  have hrest_dvd : 8 ∣ ∑ σ ∈ Finset.univ \ T, (Equiv.Perm.sign σ : ℤ) * ∏ i : Fin k, A (σ i) i := by
    apply Finset.dvd_sum
    intro σ hσ
    have hnotT : σ ∉ T := (Finset.mem_sdiff.mp hσ).2
    have hne1 : σ ≠ 1 := fun h => hnotT (h ▸ Finset.mem_insert_self _ _)
    have hcard0 : (Finset.univ.filter fun i : Fin k => σ i ≠ i).card ≠ 0 := by
      intro h0
      apply hne1
      apply Equiv.ext
      intro i
      by_contra hne
      simp only [Equiv.Perm.one_apply] at hne
      have : i ∈ Finset.univ.filter (fun i : Fin k => σ i ≠ i) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
      rw [Finset.card_eq_zero.mp h0] at this
      exact Finset.notMem_empty _ this
    have hcard1 := moved_card_ne_one σ
    have hcard2 : (Finset.univ.filter fun i : Fin k => σ i ≠ i).card ≠ 2 := by
      intro h2
      obtain ⟨i, j, hlt, rfl⟩ := perm_eq_swap_of_moved_card_two σ h2
      exact hnotT (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩))
    exact dvd_mul_of_dvd_right (eight_dvd_prod_of_three_moved σ (by omega)) _
  have hdet_split : A.det = (∏ i : Fin k, A i i) +
      (∑ ij ∈ pairs, -(∏ i : Fin k, A (Equiv.swap ij.1 ij.2 i) i)) +
      (∑ σ ∈ Finset.univ \ T, (Equiv.Perm.sign σ : ℤ) * ∏ i : Fin k, A (σ i) i) := by
    rw [Matrix.det_apply']
    simp only [Int.cast_id]
    have hU : T ∪ (Finset.univ \ T) = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ T)
    rw [show (∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : ℤ) * ∏ i : Fin k, A (σ i) i) =
        (∑ σ ∈ T, (Equiv.Perm.sign σ : ℤ) * ∏ i : Fin k, A (σ i) i) +
        (∑ σ ∈ Finset.univ \ T, (Equiv.Perm.sign σ : ℤ) * ∏ i : Fin k, A (σ i) i) by
      rw [← Finset.sum_union disjoint_sdiff_self_right, hU]]
    congr 1
    rw [show T = insert 1 swaps from rfl, Finset.sum_insert h1_not_swaps]
    congr 1
    · simp only [Equiv.Perm.sign_one, Equiv.Perm.one_apply, Units.val_one, one_mul]
    · rw [Finset.sum_image hswaps_inj]
      apply Finset.sum_congr rfl
      intro ⟨i, j⟩ hij
      have hne : i ≠ j := (Finset.mem_filter.mp hij).2.ne
      rw [Equiv.Perm.sign_swap hne]
      simp
  have hterm_mod8 : ∀ ij ∈ pairs,
      (-(∏ x : Fin k, A (Equiv.swap ij.1 ij.2 x) x)) % 8 =
        (if A ij.1 ij.2 % 4 = 2 then 4 else 0) % 8 := by
    intro ⟨i, j⟩ hij
    have hlt : i < j := (Finset.mem_filter.mp hij).2
    have hne : i ≠ j := hlt.ne
    let rest := (Finset.univ.erase i).erase j
    have hrest_eq : ∏ x : Fin k, A (Equiv.swap i j x) x =
        A i j * A i j * ∏ x ∈ rest, A x x := by
      have hi_mem : i ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ i
      have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j⟩
      rw [← Finset.mul_prod_erase _ _ hi_mem, ← Finset.mul_prod_erase _ _ hj_mem]
      have hsym : A j i = A i j := antiBlock_symm k j i
      rw [Equiv.swap_apply_left, Equiv.swap_apply_right, hsym, ← mul_assoc]
      congr 1
      apply Finset.prod_congr rfl
      intro x hx
      have hxj : x ≠ j := (Finset.mem_erase.mp hx).1
      have hxi : x ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      rw [Equiv.swap_apply_of_ne_of_ne hxi hxj]
    rw [hrest_eq]
    have hodd : Odd (∏ x ∈ rest, A x x) := prod_odd_of_forall rest (fun x => A x x) fun x _ => antiBlock_diag_odd k x
    obtain ⟨q, hq⟩ := hodd
    obtain ⟨t, ht⟩ := antiBlock_off_even k hne
    change A i j = 2 * t at ht
    dsimp only
    rw [hq, ht]
    by_cases hte : t % 2 = 1
    · have h4 : (2 * t) % 4 = 2 := by omega
      simp only [h4, ↓reduceIte]
      have : 8 ∣ (-(2 * t * (2 * t) * (2 * q + 1))) - 4 := by
        obtain ⟨u, rfl⟩ : ∃ u, t = 2 * u + 1 := ⟨t / 2, by omega⟩
        exact ⟨-(2 * u + 1) ^ 2 * q - 2 * u * (u + 1) - 1, by ring⟩
      omega
    · have h4 : (2 * t) % 4 ≠ 2 := by omega
      simp only [h4, ↓reduceIte]
      have : 8 ∣ -(2 * t * (2 * t) * (2 * q + 1)) := by
        obtain ⟨u, rfl⟩ : ∃ u, t = 2 * u := ⟨t / 2, by omega⟩
        refine ⟨-(2 * u * u * (2 * q + 1)), by ring⟩
      omega
  have hsum_mod8 : (∑ ij ∈ pairs, -(∏ x : Fin k, A (Equiv.swap ij.1 ij.2 x) x)) % 8 =
      (4 * ((((Finset.univ : Finset (Fin k × Fin k)).filter
        (fun ij => ij.1 < ij.2 ∧ A ij.1 ij.2 % 4 = 2)).card : ℕ) : ℤ)) % 8 := by
    have h1 : (∑ ij ∈ pairs, -(∏ x : Fin k, A (Equiv.swap ij.1 ij.2 x) x)) % 8 =
        (∑ ij ∈ pairs, if A ij.1 ij.2 % 4 = 2 then (4 : ℤ) else 0) % 8 := by
      have aux : ∀ (f1 f2 : Fin k × Fin k → ℤ) (s : Finset (Fin k × Fin k)),
          (∀ x ∈ s, f1 x % 8 = f2 x % 8) →
          (∑ x ∈ s, f1 x) % 8 = (∑ x ∈ s, f2 x) % 8 := fun f1 f2 s h => by
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          have h1 := h a (Finset.mem_insert_self _ _)
          have h2 := ih fun x hx => h x (Finset.mem_insert_of_mem hx)
          omega
      exact aux _ _ pairs hterm_mod8
    rw [h1]
    congr 1
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hcard_eq : (pairs.filter (fun ij => A ij.1 ij.2 % 4 = 2)).card =
        ((Finset.univ : Finset (Fin k × Fin k)).filter
          (fun ij => ij.1 < ij.2 ∧ A ij.1 ij.2 % 4 = 2)).card := by
      congr 1
      ext ij
      simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hcard_eq]
  have hdiag_eq : (∏ i : Fin k, A i i) = ∏ i : Fin k, (2 - pInt (2 * (k - i.val))) := by
    apply Finset.prod_congr rfl
    intro i _
    simp only [A, antiBlock, Matrix.of_apply, sub_self, Int.natAbs_zero, pInt_zero]
    congr 2; omega
  obtain ⟨m, hm⟩ := hrest_dvd
  rw [hdet_split, hdiag_eq, hm]
  unfold antiMod8
  dsimp only [A] at hsum_mod8 ⊢
  omega

/-- Modulo-8 congruence for `det (symBlock k)` at even `k ≥ 2` (cf. `@magnusbjorklof`, `#1031542`). -/
def H1 : Prop :=
  ∀ k : ℕ, 2 ≤ k → Even k → (symBlock k).det % 8 = symMod8 k

/-- Residual doubly-congruent cases: both modulo-8 residues lie in `{1, 7}`. -/
def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k → Even k →
    (antiMod8 k = 1 ∨ antiMod8 k = 7) →
    (symMod8 k = 1 ∨ symMod8 k = 7) →
    (antiBlock k).det.natAbs ≠ 1 ∨ (symBlock k).det.natAbs ≠ 1

theorem main : H1 → H2 → OMA.R_oeis_a356490_R1.H1 := by
  intro h1 h2 n hn5 hn4 hdet2
  obtain ⟨k, hk⟩ : ∃ k : ℕ, n = 2 * k + 1 ∧ 2 ≤ k ∧ Even k :=
    ⟨n / 2, by omega, by omega, ⟨n / 4, by omega⟩⟩
  rcases hk with ⟨rfl, hk2, hkeven⟩
  have hfac := det_M_factorization k
  have hprod : (antiBlock k).det.natAbs * (symBlock k).det.natAbs = 1 := by
    have hnat := congrArg Int.natAbs hfac
    rw [hdet2, Int.natAbs_mul, Int.natAbs_mul] at hnat
    have h2 : (2 : ℤ).natAbs = 2 := rfl
    rw [h2] at hnat
    nlinarith
  have hA1 : (antiBlock k).det.natAbs = 1 := Nat.eq_one_of_mul_eq_one_right hprod
  have hC1 : (symBlock k).det.natAbs = 1 := Nat.eq_one_of_mul_eq_one_left hprod
  have hAmod : antiMod8 k = 1 ∨ antiMod8 k = 7 := by
    rw [← det_antiBlock_mod8 k]
    rcases Int.natAbs_eq_iff.mp hA1 with h | h <;> simp [h]
  have hCmod : symMod8 k = 1 ∨ symMod8 k = 7 := by
    rw [← h1 k hk2 hkeven]
    rcases Int.natAbs_eq_iff.mp hC1 with h | h <;> simp [h]
  rcases h2 k hk2 hkeven hAmod hCmod with hA | hC
  · exact hA hA1
  · exact hC hC1

end OMA.R_oeis_a356490_R1_H1_R1
