import OMAReductions.R_oeis_a399358_R1

-- Credit: @sturdy4days. The target is from @SantaDemolisher’s reduction.

namespace CurveCountProof

open Finset OMA.S_oeis_a399358

/-- The residue representatives used by the OEIS definition enumerate the affine field points. -/
theorem pointCount_field (p : ℕ) [NeZero p] : pointCount p =
    ((Finset.univ : Finset (ZMod p × ZMod p)).filter
      (fun xy => xy.2 ^ 2 = xy.1 ^ 3 + 7)).card + 1 := by
  -- The residue equivalence is from @Rolandjg, Left to Solve board note 555639.
  have cast_iff (x y : ℕ) : y ^ 2 % p = (x ^ 3 + 7) % p ↔
      (y : ZMod p) ^ 2 = (x : ZMod p) ^ 3 + 7 := by
    rw [← ZMod.natCast_eq_natCast_iff']
    norm_cast
  unfold pointCount
  congr 1
  apply Finset.card_nbij' (fun xy => ((xy.1 : ZMod p), (xy.2 : ZMod p)))
    (fun xy => (xy.1.val, xy.2.val))
  · intro xy hxy
    exact mem_filter.mpr ⟨mem_univ _, (cast_iff _ _).mp (mem_filter.mp hxy).2⟩
  · intro xy hxy
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr xy.1.val_lt, mem_range.mpr xy.2.val_lt⟩,
      (cast_iff _ _).mpr ?_⟩
    simpa only [ZMod.natCast_zmod_val] using (mem_filter.mp hxy).2
  · intro xy hxy
    obtain ⟨hx, hy⟩ := mem_product.mp (mem_filter.mp hxy).1
    exact Prod.ext (ZMod.val_natCast_of_lt (mem_range.mp hx))
      (ZMod.val_natCast_of_lt (mem_range.mp hy))
  · intro xy _
    exact Prod.ext (ZMod.natCast_zmod_val _) (ZMod.natCast_zmod_val _)

end CurveCountProof

namespace CurveCountProof

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f29c9f5d6c9a47b6d440eb78150d0b1fcf526ecd/proofs/SatoTateConjecture.satoTate_conjecture.R1.H1.R1.H1.lean#L411-L416 (via LTS Wiki)
private lemma natCard_sqrts {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (a : F) :
    (Nat.card {z : F // z ^ 2 = a} : ℤ) = 1 + quadraticChar F a := by
  have h := quadraticChar_card_sqrts hF a
  rw [← Nat.card_eq_card_toFinset] at h
  rw [add_comm]
  exact h

theorem card_square_fiber {p : ℕ} [Fact p.Prime] (hp : 3 < p)
    (hp6 : p % 6 = 1) (a : ZMod p) :
    ((Finset.univ.filter (fun y : ZMod p => y ^ 2 = a)).card : ZMod p) =
      1 + a ^ ((p - 1) / 2) := by
  have hc : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have h := natCard_sqrts hc a
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
  have z := congrArg (fun k : ℤ => (k : ZMod p)) h
  push_cast at z
  rw [quadraticChar_eq_pow_of_char_ne_two' hc, ZMod.card] at z
  rwa [show p / 2 = (p - 1) / 2 by omega] at z

end CurveCountProof

open Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f29c9f5d6c9a47b6d440eb78150d0b1fcf526ecd/proofs/AgohGiuga.agoh_giuga.R1.H2.R1.H1.lean#L16-L30 (via LTS Wiki)
private theorem sum_pow_zmod {p : ℕ} [Fact p.Prime] (k : ℕ) (hk : k ≠ 0) :
    ∑ x : ZMod p, x ^ k = if p - 1 ∣ k then -1 else 0 := by
  classical
  let φ : (ZMod p)ˣ ↪ ZMod p := ⟨fun x ↦ x, Units.val_injective⟩
  have hmap : univ.map φ = univ \ {0} := by
    ext x
    simpa only [mem_map, mem_univ, Function.Embedding.coeFn_mk, true_and, mem_sdiff,
      mem_singleton, φ] using! isUnit_iff_ne_zero
  have hu := FiniteField.sum_pow_units (ZMod p) k
  rw [ZMod.card] at hu
  calc ∑ x : ZMod p, x ^ k = ∑ x ∈ univ \ {(0 : ZMod p)}, x ^ k := by
        rw [← sum_sdiff ({0} : Finset (ZMod p)).subset_univ, sum_singleton, zero_pow hk,
          add_zero]
    _ = ∑ x : (ZMod p)ˣ, ((x : ZMod p) ^ k) := by simp [φ, ← hmap, univ.sum_map φ]
    _ = _ := hu

theorem curve_binomial_sum {p : ℕ} [Fact p.Prime] (hmod : p % 6 = 1) (hp : 3 < p) :
    (∑ x : ZMod p, (x ^ 3 + 7) ^ ((p - 1) / 2)) =
      -(((p - 1) / 2).choose ((p - 1) / 3) : ZMod p) * 7 ^ ((p - 1) / 6) := by
  classical
  let m := (p-1)/2
  let j := (p-1)/3
  have hzero : ∀ i ∈ range (m+1), i ≠ j → (∑ x : ZMod p, x ^ (3*i)) = 0 := by
    intro i hi hij
    have hir := mem_range.mp hi
    by_cases h : i = 0
    · subst i
      simp [ZMod.card]
    · rw [sum_pow_zmod _ (by omega), if_neg]
      intro hd
      have hl : 3*i < 2*(p-1) := by dsimp [m] at hir; omega
      have he := Nat.eq_of_dvd_of_lt_two_mul (by omega : 3*i ≠ 0) hd hl
      dsimp [j] at hij
      omega
  have hJ : 3*j = p-1 := by dsimp [j]; omega
  have hsum : (∑ x : ZMod p, x ^ (3*j)) = -1 := by
    rw [hJ, sum_pow_zmod _ (by omega), if_pos (dvd_refl _)]
  have hdiff : m-j = (p-1)/6 := by dsimp [m, j]; omega
  change (∑ x : ZMod p, (x ^ 3 + 7) ^ m) = -(m.choose j : ZMod p) * 7 ^ ((p-1)/6)
  simp_rw [add_pow, ← pow_mul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul]
  rw [Finset.sum_eq_single_of_mem j (by apply mem_range.mpr; dsimp [j,m]; omega)]
  · rw [hsum, hdiff]
    ring
  · intro i hi hij
    rw [hzero i hi hij, zero_mul, zero_mul]

namespace CurveCountProof

open Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f29c9f5d6c9a47b6d440eb78150d0b1fcf526ecd/reductions/opg-coloring-the-union-of-degenerate-graphs.R1.lean#L238-L244 (via LTS Wiki)
lemma sum_filter_eq_card_product {V : Type*} [DecidableEq V] (S : Finset V)
    (P : V → V → Prop) [DecidableRel P] :
    (∑ u ∈ S, (S.filter fun w => P u w).card) =
      ((S ×ˢ S).filter fun p => P p.1 p.2).card := by
  rw [Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.card_filter]

end CurveCountProof

open Finset CurveCountProof OMA.S_oeis_a399358 in
theorem OMA.solution : OMA.R_oeis_a399358_R1.H3 := by
  intro p hp hmod hlarge
  let : Fact p.Prime := ⟨hp⟩
  have hcount := sum_filter_eq_card_product (Finset.univ : Finset (ZMod p))
    (fun x y => y ^ 2 = x ^ 3 + 7)
  simp only [univ_product_univ] at hcount
  apply (ZMod.natCast_eq_natCast_iff _ _ p).mp
  rw [pointCount_field, ← hcount]
  push_cast
  simp_rw [card_square_fiber hlarge hmod]
  rw [Finset.sum_add_distrib, curve_binomial_sum hmod hlarge]
  simp [ZMod.card, neg_mul]
