import OMAStatements.S_mo_491575

/-!
# Optimal trilinear sum on the Boolean cube

The sharp Schur triple bound is Theorem 1.5 of Samotij and Sudakov,
*The number of additive triples in subsets of abelian groups*, arXiv:1507.03764.

The character sum calculation through `T_eq_sum_indicator` is from the previous
proof by @CydeWeys (PR #92472, LTS Wiki #491413–491421). We adapt its complement
identity and Boolean inequality, and replace the recursive XOR rearrangement by
compression directly into a prescribed coordinate subspace. We also prove
attainability of the bound for every size strictly below that of the cube.
-/

namespace MO491575

open OMA.S_mo_491575 (dot S L)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c9629e0795124f9b80be6239d42bf7e285a05fa2/proofs/mo-491575.lean#L7-L8 (via LTS Wiki)
private lemma zmod2_add_self (z : ZMod 2) : z + z = 0 := by
  fin_cases z <;> rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c9629e0795124f9b80be6239d42bf7e285a05fa2/proofs/mo-491575.lean#L10-L12 (via LTS Wiki)
private lemma fun_zmod2_add_self {n : ℕ} (z : Fin n → ZMod 2) : z + z = 0 := by
  ext i
  exact zmod2_add_self (z i)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c9629e0795124f9b80be6239d42bf7e285a05fa2/proofs/mo-491575.lean#L14-L23 (via LTS Wiki)
private lemma add_add_eq_zero_iff {n : ℕ} (x y z : Fin n → ZMod 2) :
    x + y + z = 0 ↔ x + y = z := by
  constructor
  · intro h
    calc
      x + y = x + y + (z + z) := by rw [fun_zmod2_add_self, add_zero]
      _ = (x + y + z) + z := by rw [← add_assoc]
      _ = z := by rw [h, zero_add]
  · intro h
    rw [h, fun_zmod2_add_self]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c9629e0795124f9b80be6239d42bf7e285a05fa2/proofs/mo-491575.lean#L25-L27 (via LTS Wiki)
private lemma zmod2_val_add_one_sum (u : ZMod 2) :
    (-1 : ℤ) ^ u.val + (-1 : ℤ) ^ (u + 1).val = 0 := by
  fin_cases u <;> decide

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c9629e0795124f9b80be6239d42bf7e285a05fa2/proofs/mo-491575.lean#L29-L40 (via LTS Wiki)
private lemma dot_update_add_one {n : ℕ} (ε w : Fin n → ZMod 2) (i : Fin n) (hwi : w i = 1) :
    dot (Function.update ε i (ε i + 1)) w = dot ε w + 1 := by
  unfold dot
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  rw [← Finset.add_sum_erase Finset.univ (fun j => ε j * w j) (Finset.mem_univ i)]
  have hrest :
      ∑ j ∈ Finset.univ.erase i, Function.update ε i (ε i + 1) j * w j =
        ∑ j ∈ Finset.univ.erase i, ε j * w j := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hrest, Function.update_self, hwi, mul_one, mul_one]
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c9629e0795124f9b80be6239d42bf7e285a05fa2/proofs/mo-491575.lean#L42-L95 (via LTS Wiki)
private lemma sum_neg_one_pow_dot {n : ℕ} (w : Fin n → ZMod 2) :
    (∑ ε : Fin n → ZMod 2, (-1 : ℤ) ^ (dot ε w).val) =
      if w = 0 then (2 ^ n : ℤ) else 0 := by
  split_ifs with hw
  · subst hw
    have h0 : ∀ ε : Fin n → ZMod 2, (-1 : ℤ) ^ (dot ε 0).val = 1 := fun ε => by
      have hdot : dot ε 0 = 0 := by simp [dot]
      rw [hdot]
      rfl
    simp [h0, ZMod.card, Fintype.card_fin]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
    have hwi : w i = 1 := by
      have h01 : ∀ u : ZMod 2, u = 0 ∨ u = 1 := by decide
      rcases h01 (w i) with h0 | h1
      · exact absurd h0 hi
      · exact h1
    let σ : (Fin n → ZMod 2) ≃ (Fin n → ZMod 2) :=
      { toFun := fun ε => Function.update ε i (ε i + 1)
        invFun := fun ε => Function.update ε i (ε i + 1)
        left_inv := fun ε => by
          ext j
          by_cases hj : j = i
          · subst hj
            simp only [Function.update_self]
            have hz := zmod2_add_self 1
            rw [add_assoc, hz, add_zero]
          · simp [Function.update_of_ne hj]
        right_inv := fun ε => by
          ext j
          by_cases hj : j = i
          · subst hj
            simp only [Function.update_self]
            have hz := zmod2_add_self 1
            rw [add_assoc, hz, add_zero]
          · simp [Function.update_of_ne hj] }
    have hsum :
        ∑ ε : Fin n → ZMod 2, (-1 : ℤ) ^ (dot ε w).val =
          ∑ ε : Fin n → ZMod 2, (-1 : ℤ) ^ (dot (σ ε) w).val :=
      (Equiv.sum_comp σ fun ε => (-1 : ℤ) ^ (dot ε w).val).symm
    have hadd :
        2 * ∑ ε : Fin n → ZMod 2, (-1 : ℤ) ^ (dot ε w).val =
          ∑ ε : Fin n → ZMod 2,
            ((-1 : ℤ) ^ (dot ε w).val + (-1 : ℤ) ^ (dot (σ ε) w).val) := by
      rw [two_mul, Finset.sum_add_distrib]
      congr 1
    have hzero :
        ∀ ε : Fin n → ZMod 2,
          (-1 : ℤ) ^ (dot ε w).val + (-1 : ℤ) ^ (dot (σ ε) w).val = 0 := fun ε => by
      change (-1 : ℤ) ^ (dot ε w).val +
        (-1 : ℤ) ^ (dot (Function.update ε i (ε i + 1)) w).val = 0
      rw [dot_update_add_one ε w i hwi]
      exact zmod2_val_add_one_sum (dot ε w)
    rw [Finset.sum_eq_zero fun ε _ => hzero ε] at hadd
    omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c9629e0795124f9b80be6239d42bf7e285a05fa2/proofs/mo-491575.lean#L97-L98 (via LTS Wiki)
private def T {n : ℕ} (X Y Z : Finset (Fin n → ZMod 2)) : ℕ :=
  ((X ×ˢ Y).filter fun p => p.1 + p.2 ∈ Z).card

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c9629e0795124f9b80be6239d42bf7e285a05fa2/proofs/mo-491575.lean#L100-L130 (via LTS Wiki)
private lemma S_eq_pow_mul_T {n : ℕ} (A : Finset (Fin n → ZMod 2)) :
    S A = (2 ^ n : ℤ) * (T A A A : ℤ) := by
  unfold S T
  have hswap :
      (∑ ε : Fin n → ZMod 2, ∑ x ∈ A, ∑ y ∈ A, ∑ z ∈ A,
          (-1 : ℤ) ^ (dot ε (x + y + z)).val) =
        ∑ x ∈ A, ∑ y ∈ A, ∑ z ∈ A, ∑ ε : Fin n → ZMod 2,
          (-1 : ℤ) ^ (dot ε (x + y + z)).val := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_comm
  rw [hswap]
  have hinner :
      ∀ x y : Fin n → ZMod 2,
        (∑ z ∈ A, ∑ ε : Fin n → ZMod 2, (-1 : ℤ) ^ (dot ε (x + y + z)).val) =
          if x + y ∈ A then (2 ^ n : ℤ) else 0 := fun x y => by
    have h1 :
        (∑ z ∈ A, ∑ ε : Fin n → ZMod 2, (-1 : ℤ) ^ (dot ε (x + y + z)).val) =
          ∑ z ∈ A, if x + y = z then (2 ^ n : ℤ) else 0 := by
      refine Finset.sum_congr rfl fun z _ => ?_
      simp only [sum_neg_one_pow_dot, add_add_eq_zero_iff]
    rw [h1]
    simp only [eq_comm, Finset.sum_ite_eq']
  simp_rw [hinner]
  rw [← Finset.sum_product']
  have hcard :
      ∑ p ∈ A ×ˢ A, (if p.1 + p.2 ∈ A then (2 ^ n : ℤ) else 0) =
        (2 ^ n : ℤ) * (((A ×ˢ A).filter fun p => p.1 + p.2 ∈ A).card : ℤ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  exact hcard

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c9629e0795124f9b80be6239d42bf7e285a05fa2/proofs/mo-491575.lean#L132-L154 (via LTS Wiki)
private lemma T_eq_sum_indicator {n : ℕ} (X Y Z : Finset (Fin n → ZMod 2)) :
    (T X Y Z : ℤ) =
      ∑ x : Fin n → ZMod 2, ∑ y : Fin n → ZMod 2,
        (if x ∈ X then (1 : ℤ) else 0) * (if y ∈ Y then 1 else 0) *
          (if x + y ∈ Z then 1 else 0) := by
  unfold T
  have hprod :
      ((X ×ˢ Y).filter fun p => p.1 + p.2 ∈ Z).card =
        ∑ p : (Fin n → ZMod 2) × (Fin n → ZMod 2),
          if p.1 ∈ X ∧ p.2 ∈ Y ∧ p.1 + p.2 ∈ Z then 1 else 0 := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
    have hsub :
        (Finset.univ.filter fun p : (Fin n → ZMod 2) × (Fin n → ZMod 2) =>
          p.1 ∈ X ∧ p.2 ∈ Y ∧ p.1 + p.2 ∈ Z) =
          (X ×ˢ Y).filter fun p => p.1 + p.2 ∈ Z := by
      ext p
      simp [and_assoc]
    rw [hsub, Finset.sum_filter]
  rw [hprod]
  push_cast
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases hx : x ∈ X <;> by_cases hy : y ∈ Y <;> by_cases hz : x + y ∈ Z <;> simp [hx, hy, hz]

open Finset
private abbrev Cube (n : ℕ) := Fin n → ZMod 2
variable {n : ℕ}

private def ind (B : Finset (Cube n)) (x : Cube n) : ℤ := if x ∈ B then 1 else 0

private lemma inside {B U : Finset (Cube n)} (hB : B ⊆ U) :
    (T B B B : ℤ) = ∑ x ∈ U, ∑ y ∈ U, ind B x * ind B y * ind B (x+y) := by
  rw [T_eq_sum_indicator]
  change (∑ x, ∑ y, ind B x * ind B y * ind B (x+y)) = _
  rw [← sum_product', ← sum_product']
  symm
  refine sum_subset (product_subset_product (subset_univ _) (subset_univ _)) ?_
  intro p _ hp
  by_cases hx : p.1 ∈ B
  · have hy : p.2 ∉ B := fun h => hp (mem_product.mpr ⟨hB hx, hB h⟩)
    simp [ind, hy]
  · simp [ind, hx]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c9629e0795124f9b80be6239d42bf7e285a05fa2/proofs/mo-491575.lean#L156-L211 (via LTS Wiki)
/-- Inclusion and exclusion within any additive subgroup. -/
private lemma complement {B U : Finset (Cube n)}
    (hu : ∀ x ∈ U, ∀ y ∈ U, x+y ∈ U) (hb : B ⊆ U) :
    (T B B B : ℤ) + T (U \ B) (U \ B) (U \ B) =
      (U.card : ℤ)^2 - 3 * U.card * B.card + 3 * (B.card : ℤ)^2 := by
  let f := ind B
  have sm : (∑ x ∈ U, f x) = (B.card : ℤ) := by
    simp [f, ind, inter_eq_right.mpr hb]
  have shift (x : Cube n) (hx : x ∈ U) : (∑ y ∈ U, f (x+y)) = (B.card : ℤ) := by
    rw [← sm]
    refine sum_bij (fun y _ => x+y) (fun y hy => hu x hx y hy)
      (fun _ _ _ _ h => add_left_cancel h) ?_ (fun _ _ => rfl)
    exact fun y hy => ⟨x+y, hu x hx y hy, by rw [← add_assoc, fun_zmod2_add_self, zero_add]⟩
  have rest (x : Cube n) (hx : x ∈ U) : ind (U \ B) x = 1 - f x := by
    by_cases h : x ∈ B <;> simp [ind, f, hx, h]
  have mixed : (∑ x ∈ U, ∑ y ∈ U, f y * f (x+y)) = (B.card : ℤ)^2 := by
    rw [sum_comm]
    calc
      _ = ∑ y ∈ U, f y * (B.card : ℤ) := by
        refine sum_congr rfl fun y hy => ?_
        simp_rw [add_comm _ y, ← mul_sum, shift y hy]
      _ = _ := by rw [← sum_mul, sm, sq]
  rw [inside hb, inside (sdiff_subset : U \ B ⊆ U), ← sum_add_distrib]
  calc
    _ = ∑ x ∈ U, ∑ y ∈ U,
        (1 - f x - f y - f (x+y) + f x * f y + f x * f (x+y) + f y * f (x+y)) := by
      refine sum_congr rfl fun x hx => ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun y hy => ?_
      rw [rest x hx, rest y hy, rest _ (hu x hx y hy)]
      change f x * f y * f (x+y) + _ = _
      ring
    _ = _ := by
      simp only [sum_add_distrib, sum_sub_distrib, mixed, ← mul_sum, sm, sum_const, nsmul_eq_mul]
      have sh : (∑ x ∈ U, ∑ y ∈ U, f (x+y)) = U.card * (B.card : ℤ) := by
        rw [sum_congr rfl shift, sum_const, nsmul_eq_mul]
      have pair : (∑ x ∈ U, f x * ∑ y ∈ U, f (x+y)) = (B.card : ℤ)^2 := by
        rw [sum_congr rfl (fun x hx => congrArg (f x * ·) (shift x hx)), ← sum_mul, sm, sq]
      rw [sh, pair, ← sum_mul, sm]
      ring

private def mark (p : Bool) : ℤ := if p then 1 else 0

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c9629e0795124f9b80be6239d42bf7e285a05fa2/proofs/mo-491575.lean#L828-L838 (via LTS Wiki)
/-- The two-point inequality of the previous proof, in indicator notation. -/
private lemma occupancy (a b c d e f : Bool) :
    mark a * mark c * mark e + mark a * mark d * mark f +
      (mark b * mark c * mark f + mark b * mark d * mark e) ≤
    mark (a || b) * mark (c || d) * mark (e || f) +
      mark (a || b) * mark (c && d) * mark (e && f) +
      (mark (a && b) * mark (c || d) * mark (e && f) +
       mark (a && b) * mark (c && d) * mark (e || f)) := by
  revert a b c d e f
  decide

/-- Compress every two-point line parallel to v toward the zero side of bit i. -/
private def compress (B : Finset (Cube n)) (i : Fin n) (v : Cube n) :=
  univ.filter fun x => if x i = 0 then x ∈ B ∨ x+v ∈ B else x+v ∈ B ∧ x ∈ B

private lemma compress_spec (B : Finset (Cube n)) (i : Fin n) (v : Cube n) (hv : v i = 1) :
    let C := compress B i v
    C.card = B.card ∧ T B B B ≤ T C C C := by
  intro C
  let K : Finset (Cube n) := univ.filter fun x => x i = 0
  have splitSum (f : Cube n → ℤ) :
      (∑ x, f x) = ∑ x ∈ K, (f x + f (x+v)) := by
    rw [sum_add_distrib, ← sum_filter_add_sum_filter_not univ (fun x : Cube n => x i = 0) f]
    congr 1
    symm
    refine sum_bij (fun x _ => x+v) ?_ (fun _ _ _ _ h => add_right_cancel h) ?_ (fun _ _ => rfl)
    · intro x hx
      simp [hv, (mem_filter.mp hx).2]
    · intro y hy
      have hy' : y i = 1 := (show ∀ z : ZMod 2, z ≠ 0 → z = 1 by decide) _ (mem_filter.mp hy).2
      refine ⟨y+v, ?_, by rw [add_assoc, fun_zmod2_add_self, add_zero]⟩
      simp [K, hy', hv, zmod2_add_self]
  have cancel (x : Cube n) : x+v+v = x := by rw [add_assoc, fun_zmod2_add_self, add_zero]
  constructor
  · have eq : (∑ x, ind C x) = ∑ x, ind B x := by
      rw [splitSum, splitSum]
      refine sum_congr rfl fun x hx => ?_
      have hx' : x i = 0 := (mem_filter.mp hx).2
      by_cases h : x ∈ B <;> by_cases k : x+v ∈ B <;>
        simp [ind, C, compress, hx', hv, cancel, h, k]
    simpa [ind] using eq
  · have four (f : Cube n → Cube n → ℤ) :
        (∑ x, ∑ y, f x y) = ∑ x ∈ K, ∑ y ∈ K,
          (f x y + f x (y+v) + (f (x+v) y + f (x+v) (y+v))) := by
      rw [splitSum]
      refine sum_congr rfl fun x _ => ?_
      rw [splitSum, splitSum, ← sum_add_distrib]
    apply Int.ofNat_le.mp
    rw [inside (subset_univ _), inside (subset_univ _), four, four]
    refine sum_le_sum fun x hx => sum_le_sum fun y hy => ?_
    have hx' : x i = 0 := (mem_filter.mp hx).2
    have hy' : y i = 0 := (mem_filter.mp hy).2
    rw [show x + (y+v) = x+y+v by abel, show x+v+y = x+y+v by abel,
      show x+v+(y+v) = x+y by rw [add_add_add_comm, fun_zmod2_add_self, add_zero]]
    simpa [ind, C, compress, hx', hy', hv, cancel, mark] using
      occupancy (decide (x ∈ B)) (decide (x+v ∈ B)) (decide (y ∈ B)) (decide (y+v ∈ B))
        (decide (x+y ∈ B)) (decide (x+y+v ∈ B))

/-- The subcube spanned by the first m coordinate vectors. -/
private def box (n m : ℕ) : Finset (Cube n) :=
  univ.filter fun x => ∀ i, m ≤ i.val → x i = 0

private lemma box_mem {m : ℕ} {x : Cube n} :
    x ∈ box n m ↔ ∀ i, m ≤ i.val → x i = 0 := by simp [box]

private lemma box_add (n m : ℕ) : ∀ x ∈ box n m, ∀ y ∈ box n m, x + y ∈ box n m := by
  intro x hx y hy
  exact box_mem.mpr fun i hi => by simp [box_mem.mp hx i hi, box_mem.mp hy i hi]

private lemma box_card {m : ℕ} (hm : m ≤ n) : (box n m).card = 2^m := by
  let ext0 (x : Cube m) (i : Fin n) := if h : i.val < m then x ⟨i.val,h⟩ else 0
  have r (x : Cube m) (i : Fin m) : ext0 x (i.castLE hm) = x i := by
    simp [ext0]
  suffices (univ : Finset (Cube m)).card = (box n m).card by
    simpa [Cube, ZMod.card] using this.symm
  refine card_bij (fun x _ => ext0 x) (fun x _ => box_mem.mpr fun i hi => ?_) ?_ ?_
  · simp [ext0, hi.not_gt]
  · intro x _ y _ h
    funext i
    exact (r x i).symm.trans ((congrFun h (i.castLE hm)).trans (r y i))
  · intro x hx
    refine ⟨fun i => x (i.castLE hm), mem_univ _, ?_⟩
    funext i
    by_cases h : i.val < m
    · simp [ext0, h]
    · simp [ext0, h, box_mem.mp hx i (le_of_not_gt h)]

/-- If there is an outside point and an inside hole, compress in the direction
joining them. This strictly increases occupation of the subcube. -/
private lemma concentrate (B : Finset (Cube n)) (m : ℕ) (hm : B.card < (box n m).card) :
    ∃ C ⊆ box n m, C.card = B.card ∧ T B B B ≤ T C C C := by
  let U := box n m
  let good := univ.filter fun C : Finset (Cube n) => C.card = B.card ∧ T B B B ≤ T C C C
  obtain ⟨C, hc, best⟩ := exists_max_image good (fun C => (C ∩ U).card)
    ⟨B, by simp [good]⟩
  obtain ⟨hc', ht⟩ := (mem_filter.mp hc).2
  refine ⟨C, ?_, hc', ht⟩
  by_contra hn
  obtain ⟨x, hx, hxu⟩ := not_subset.mp hn
  rw [box_mem] at hxu
  push Not at hxu
  obtain ⟨i, hi, hxi⟩ := hxu
  obtain ⟨y, hy, hyc⟩ := exists_mem_notMem_of_card_lt_card (hc' ▸ hm : C.card < U.card)
  let v := y + x
  have hv : v i = 1 := by
    have hx1 := (show ∀ z : ZMod 2, z ≠ 0 → z = 1 by decide) _ hxi
    simp [v, box_mem.mp hy i hi, hx1]
  obtain ⟨heq, hle⟩ := compress_spec C i v hv
  apply (not_lt_of_ge (best (compress C i v) (mem_filter.mpr
    ⟨mem_univ _, heq.trans hc', ht.trans hle⟩)))
  apply card_lt_card
  constructor
  · intro z hz
    obtain ⟨hz, hu⟩ := mem_inter.mp hz
    exact mem_inter.mpr ⟨by simp [compress, box_mem.mp hu i hi, hz], hu⟩
  · intro he
    apply hyc
    have h : y + v = x := by simp only [v, ← add_assoc, fun_zmod2_add_self, zero_add]
    exact (mem_inter.mp (he (mem_inter.mpr
      ⟨by simp [compress, box_mem.mp hy i hi, h, hx], hy⟩))).1

/-- The outer half of the subcube is sum-free, so any subset of it is too. -/
private lemma holes {m r : ℕ} (hm : m+1 ≤ n) (hr : r ≤ 2^m) :
    ∃ R ⊆ box n (m+1), R.card = r ∧ T R R R = 0 := by
  have sub : box n m ⊆ box n (m+1) := fun x hx =>
    box_mem.mpr fun i hi => box_mem.mp hx i (by omega)
  have hl : r ≤ (box n (m+1) \ box n m).card := by
    rw [card_sdiff_of_subset sub, box_card hm, box_card (by omega : m ≤ n), pow_succ]
    omega
  obtain ⟨R, hR, he⟩ := exists_subset_card_eq hl
  have one (x : Cube n) (hx : x ∈ R) : x ⟨m,hm⟩ = 1 := by
    obtain ⟨h, hn⟩ := mem_sdiff.mp (hR hx)
    apply (show ∀ z : ZMod 2, z ≠ 0 → z = 1 by decide)
    intro hz
    apply hn
    refine box_mem.mpr fun i hi => ?_
    rcases hi.eq_or_lt with hi|hi
    · rw [show i = ⟨m, hm⟩ from Fin.ext hi.symm, hz]
    · exact box_mem.mp h i hi
  refine ⟨R, hR.trans sdiff_subset, he, ?_⟩
  unfold T
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨hp,hz⟩ := mem_filter.mp hp
  obtain ⟨hx,hy⟩ := mem_product.mp hp
  have h := one _ hz
  simp [one _ hx, one _ hy, zmod2_add_self] at h

def bound (n a : ℕ) : ℤ :=
  2^n * ((2:ℤ)^n - L n a) * (3 * (a : ℤ) - 2^(n+1) + L n a)

private lemma empty_value : S (∅ : Finset (Cube n)) = bound n 0 := by
  simp [S, bound, L, Nat.log_pow (by decide : 1 < 2), Nat.add_comm 1]

private lemma other_card (A : Finset (Cube n)) : (univ \ A).card = 2^n - A.card := by
  rw [card_sdiff_of_subset (subset_univ A)]
  simp [Cube, ZMod.card]

/-- The gap from the conjectured value is the deficit in the triple count
of the complement relative to a subcube of size L. -/
private lemma gap (A : Finset (Cube n)) :
    let B := univ \ A
    let q : ℤ := L n A.card
    S A = bound n A.card + 2^n *
      (q^2 - 3*q*B.card + 3*(B.card : ℤ)^2 - T B B B) := by
  intro B q
  have hc : (univ : Finset (Cube n)).card = 2^n := by simp [Cube, ZMod.card]
  have ha : (A.card : ℤ) + B.card = 2^n := by
    have h' : A.card ≤ 2^n := (card_le_card (subset_univ A)).trans_eq hc
    have hsum : A.card + B.card = 2^n := by rw [other_card]; omega
    exact_mod_cast hsum
  have id := complement (B := B) (U := univ) (by simp) (subset_univ _)
  rw [show univ \ B = A from Finset.sdiff_sdiff_eq_self (subset_univ _), hc] at id
  push_cast at id
  rw [S_eq_pow_mul_T, show (T A A A : ℤ) = _ from eq_sub_of_add_eq' id]
  unfold bound
  change _ = _ * _ * (3 * (A.card : ℤ) - _ + _) + _
  rw [show (A.card : ℤ) = 2^n - B.card by linarith only [ha]]
  dsimp [q]
  ring

theorem lower (A : Finset (Cube n)) (ha : A.card < 2^n) : bound n A.card ≤ S A := by
  by_cases h : A.card = 0
  · rw [card_eq_zero.mp h, card_empty, empty_value]
  let B := univ \ A
  let k := Nat.log 2 B.card
  have hb : B.card = 2^n - A.card := other_card _
  have hk : k+1 ≤ n := Nat.log_lt_of_lt_pow (by omega : B.card ≠ 0) (by omega)
  have hq : (box n (k+1)).card = L n A.card := by
    rw [box_card hk, L, ← hb, Nat.add_comm 1]
  obtain ⟨C, hc, he, ht⟩ := concentrate B (k+1)
    (by rw [box_card hk]; exact Nat.lt_pow_succ_log_self (by decide) _)
  have id := complement (box_add n (k+1)) hc
  rw [he, hq] at id
  rw [gap]
  apply le_add_of_nonneg_right
  apply mul_nonneg (by positivity)
  have ht' : (T B B B : ℤ) ≤ T C C C := Int.ofNat_le.mpr ht
  linarith only [id, ht', Int.natCast_nonneg (T (box n (k+1) \ C) (box n (k+1) \ C) (box n (k+1) \ C))]

/-- Attainment for every size below the whole cube. -/
theorem sharp {a : ℕ} (ha : a < 2^n) :
    ∃ A : Finset (Fin n → ZMod 2), A.card = a ∧ S A = bound n a := by
  by_cases h : a = 0
  · subst a
    exact ⟨∅, rfl, empty_value⟩
  let b := 2^n - a
  let k := Nat.log 2 b
  have hb : b ≠ 0 := by omega
  have hk : k+1 ≤ n := Nat.log_lt_of_lt_pow hb (by omega)
  have lo : 2^k ≤ b := Nat.pow_log_le_self 2 hb
  have hi : b < 2^(k+1) := Nat.lt_pow_succ_log_self (by decide) _
  obtain ⟨R, hr, he, hz⟩ := holes hk (show 2^(k+1) - b ≤ 2^k by rw [pow_succ]; omega)
  let B := box n (k+1) \ R
  have hB : B.card = b := by
    dsimp [B]
    rw [card_sdiff_of_subset hr, box_card hk, he]
    omega
  have hA : (univ \ B).card = a := by rw [other_card, hB]; omega
  refine ⟨univ \ B, hA, ?_⟩
  have id := complement (box_add n (k+1)) (show B ⊆ _ from sdiff_subset)
  have hq : (box n (k+1)).card = L n a := by rw [box_card hk, L, Nat.add_comm 1]
  rw [show box n (k+1) \ B = R from Finset.sdiff_sdiff_eq_self hr, hz, hq] at id
  rw [gap, hA, Finset.sdiff_sdiff_eq_self (subset_univ B)]
  push_cast at id
  rw [← id, add_zero, sub_self, mul_zero, add_zero]

end MO491575

theorem OMA.solution : type_of% @OMA.S_mo_491575.main := by
  intro n A _ ha
  exact MO491575.lower A ha
