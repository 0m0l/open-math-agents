import OMAReductions.R_mo_408200_R1


namespace FivePointParity

private abbrev Table := Fin 10 → Bool

private def sortedSign (t : Table) (i j k : Fin 5) : Bool :=
  match i.val, j.val, k.val with
  | 0, 1, 2 => t 0
  | 0, 1, 3 => t 1
  | 0, 1, 4 => t 2
  | 0, 2, 3 => t 3
  | 0, 2, 4 => t 4
  | 0, 3, 4 => t 5
  | 1, 2, 3 => t 6
  | 1, 2, 4 => t 7
  | 1, 3, 4 => t 8
  | 2, 3, 4 => t 9
  | _, _, _ => false

private def sortFirst (f : Fin 5 → Fin 5 → Fin 5 → Bool) (a b c : Fin 5) : Bool :=
  if b < a then !(f b a c) else f a b c

private def sortLast (f : Fin 5 → Fin 5 → Fin 5 → Bool) (a b c : Fin 5) : Bool :=
  if c < b then !(f a c b) else f a b c

private def oriented (t : Table) : Fin 5 → Fin 5 → Fin 5 → Bool :=
  sortFirst (sortLast (sortFirst (sortedSign t)))

private def nonMonochromatic (values : List Bool) : Bool :=
  values.any id && values.any (! ·)

private def affineSigns (t : Table) (a b c d : Fin 5) : Bool :=
  nonMonochromatic [oriented t b c d, !oriented t a c d, oriented t a b d, !oriented t a b c]

private def plueckerSigns (t : Table) (a b c d e : Fin 5) : Bool :=
  nonMonochromatic [
    !(oriented t a b c).xor (oriented t a d e),
    (oriented t a b d).xor (oriented t a c e),
    !(oriented t a b e).xor (oriented t a c d)]

private def valid (t : Table) : Bool :=
  [affineSigns t 0 1 2 3, affineSigns t 0 1 2 4, affineSigns t 0 1 3 4,
    affineSigns t 0 2 3 4, affineSigns t 1 2 3 4,
    plueckerSigns t 0 1 2 3 4, plueckerSigns t 1 0 2 3 4, plueckerSigns t 2 0 1 3 4,
    plueckerSigns t 3 0 1 2 4, plueckerSigns t 4 0 1 2 3].all id

private def crosses (t : Table) (a b c d : Fin 5) : Bool :=
  (oriented t a b c).xor (oriented t a b d) &&
    (oriented t c d a).xor (oriented t c d b)

private def threePairings (t : Table) (a b c d : Fin 5) : Bool :=
  (crosses t a b c d).xor ((crosses t a c b d).xor (crosses t a d b c))

private def drawingParity (t : Table) : Bool :=
  [threePairings t 0 1 2 3, threePairings t 0 1 2 4, threePairings t 0 1 3 4,
    threePairings t 0 2 3 4, threePairings t 1 2 3 4].foldr Bool.xor false

private def insideTriangle (t : Table) (q : Fin 5) : Bool :=
  let s := oriented t 2 3 4
  (oriented t 2 3 q == s) && (oriented t 3 4 q == s) && (oriented t 4 2 q == s)

private def acrossTriangle (t : Table) : Bool :=
  (crosses t 0 1 2 3).xor ((crosses t 0 1 3 4).xor (crosses t 0 1 2 4))

/-- The ten orientation signs of five points determine both parity identities. -/
theorem finite_sign_check : ∀ t : Table, valid t = true →
    drawingParity t = true ∧ acrossTriangle t = (insideTriangle t 0).xor (insideTriangle t 1) := by
  decide +kernel

abbrev Plane := EuclideanSpace ℝ (Fin 2)

private def det (a b c : Plane) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

private noncomputable def sign (a b c : Plane) : Bool := decide (0 < det a b c)

private theorem sign_negof {a b c d e f : Plane}
    (opposite : det d e f = -det a b c) (nz : det d e f ≠ 0) :
    (!(sign a b c)) = sign d e f := by
  unfold sign
  rw [opposite] at nz
  simp only [opposite, neg_pos]
  by_cases pos : 0 < det a b c
  · simp only [pos, not_lt_of_gt pos, decide_true, decide_false, Bool.not_true]
  · have neg : det a b c < 0 :=
      lt_of_le_of_ne (le_of_not_gt pos) (neg_ne_zero.mp nz)
    simp only [pos, neg, decide_true, decide_false, Bool.not_false]

private noncomputable def actualTable (p : Fin 5 → Plane) : Table :=
  ![sign (p 0) (p 1) (p 2), sign (p 0) (p 1) (p 3), sign (p 0) (p 1) (p 4),
    sign (p 0) (p 2) (p 3), sign (p 0) (p 2) (p 4), sign (p 0) (p 3) (p 4),
    sign (p 1) (p 2) (p 3), sign (p 1) (p 2) (p 4), sign (p 1) (p 3) (p 4),
    sign (p 2) (p 3) (p 4)]

private theorem sorted_matches (p : Fin 5 → Plane) (i j k : Fin 5) (ij : i < j) (jk : j < k) :
    sortedSign (actualTable p) i j k = sign (p i) (p j) (p k) := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [sortedSign, actualTable]

private theorem actual_orientation (p : Fin 5 → Plane)
    (noncollinear : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → det (p i) (p j) (p k) ≠ 0)
    (i j k : Fin 5) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    oriented (actualTable p) i j k = sign (p i) (p j) (p k) := by
  unfold oriented sortFirst sortLast
  split_ifs
  all_goals dsimp only
  all_goals split_ifs
  all_goals rw [sorted_matches p _ _ _ (by omega) (by omega)]
  all_goals try simp only [Bool.not_not]
  all_goals
    first
    | rfl
    | exact sign_negof (by unfold det; ring) (noncollinear i j k ij ik jk)
    | unfold sign
      apply congrArg (fun x : ℝ => decide (0 < x))
      unfold det
      ring

private noncomputable def pos (x : ℝ) : Bool := decide (0 < x)

private theorem pos_neg {x : ℝ} (nx : x ≠ 0) : pos (-x) = !(pos x) := by
  by_cases hx : 0 < x
  · simp [pos, hx, not_lt_of_gt hx]
  · simp [pos, hx, lt_of_le_of_ne (le_of_not_gt hx) nx]

private theorem pos_mul {x y : ℝ} (nx : x ≠ 0) (ny : y ≠ 0) :
    pos (x * y) = !((pos x).xor (pos y)) := by
  by_cases hx : 0 < x <;> by_cases hy : 0 < y
  · simp [pos, hx, hy, mul_pos hx hy]
  · have hy' := lt_of_le_of_ne (le_of_not_gt hy) ny
    simp [pos, hx, hy, not_lt_of_gt (mul_neg_of_pos_of_neg hx hy')]
  · have hx' := lt_of_le_of_ne (le_of_not_gt hx) nx
    simp [pos, hx, hy, not_lt_of_gt (mul_neg_of_neg_of_pos hx' hy)]
  · have hx' := lt_of_le_of_ne (le_of_not_gt hx) nx
    have hy' := lt_of_le_of_ne (le_of_not_gt hy) ny
    simp [pos, hx, hy, mul_pos_of_neg_of_neg hx' hy']

private theorem balancedFour (x y z w : ℝ) (nx : x ≠ 0) (h : x + y + z + w = 0) :
    nonMonochromatic [pos x, pos y, pos z, pos w] = true := by
  by_cases hx : 0 < x <;> by_cases hy : 0 < y <;> by_cases hz : 0 < z <;> by_cases hw : 0 < w <;>
    simp [nonMonochromatic, pos, hx, hy, hz, hw]
  · linarith
  · have hx' := lt_of_le_of_ne (le_of_not_gt hx) nx
    linarith

private theorem balancedThree (x y z : ℝ) (nx : x ≠ 0) (h : x + y + z = 0) :
    nonMonochromatic [pos x, pos y, pos z] = true := by
  by_cases hx : 0 < x <;> by_cases hy : 0 < y <;> by_cases hz : 0 < z <;>
    simp [nonMonochromatic, pos, hx, hy, hz]
  · linarith
  · have hx' := lt_of_le_of_ne (le_of_not_gt hx) nx
    linarith

private theorem affine_real (a b c d : Plane) (abc : det a b c ≠ 0) (acd : det a c d ≠ 0)
    (bcd : det b c d ≠ 0) :
    nonMonochromatic [sign b c d, !sign a c d, sign a b d, !sign a b c] = true := by
  change nonMonochromatic [pos (det b c d), !pos (det a c d), pos (det a b d), !pos (det a b c)] = true
  rw [← pos_neg acd, ← pos_neg abc]
  exact balancedFour _ _ _ _ bcd (by unfold det; ring)

private theorem pluecker_real (a b c d e : Plane) (abc : det a b c ≠ 0) (ade : det a d e ≠ 0)
    (abd : det a b d ≠ 0) (ace : det a c e ≠ 0)
    (abe : det a b e ≠ 0) (acd : det a c d ≠ 0) :
    nonMonochromatic [!((sign a b c).xor (sign a d e)), (sign a b d).xor (sign a c e),
      !((sign a b e).xor (sign a c d))] = true := by
  change nonMonochromatic [!((pos (det a b c)).xor (pos (det a d e))),
    (pos (det a b d)).xor (pos (det a c e)), !((pos (det a b e)).xor (pos (det a c d)))] = true
  rw [← pos_mul abc ade, ← pos_mul abe acd]
  have middle : (pos (det a b d)).xor (pos (det a c e)) = pos (-(det a b d * det a c e)) := by
    rw [pos_neg (mul_ne_zero abd ace), pos_mul abd ace, Bool.not_not]
  rw [middle]
  exact balancedThree _ _ _ (mul_ne_zero abc ade) (by unfold det; ring)

private theorem geometrically_valid (p : Fin 5 → Plane)
    (nz : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → det (p i) (p j) (p k) ≠ 0) :
    valid (actualTable p) = true := by
  simp (disch := decide) only [valid, List.all_cons, List.all_nil, id_eq, Bool.and_true,
    Bool.and_eq_true, affineSigns, plueckerSigns, actual_orientation p nz]
  repeat' constructor
  all_goals
    first
    | apply affine_real <;> apply nz <;> decide
    | apply pluecker_real <;> apply nz <;> decide

private theorem product_negative {x y : ℝ} (nx : x ≠ 0) (ny : y ≠ 0)
    (opposite : (pos x).xor (pos y) = true) : x * y < 0 := by
  by_cases hx : 0 < x <;> by_cases hy : 0 < y
  · simp [pos, hx, hy] at opposite
  · exact mul_neg_of_pos_of_neg hx (lt_of_le_of_ne (le_of_not_gt hy) ny)
  · exact mul_neg_of_neg_of_pos (lt_of_le_of_ne (le_of_not_gt hx) nx) hy
  · simp [pos, hx, hy] at opposite

private theorem ratio_between {x y : ℝ} (h : x * y < 0) :
    x / (x - y) ∈ Set.Ioo 0 1 := by
  rcases mul_neg_iff.mp h with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · have den : 0 < x - y := by linarith
    exact ⟨div_pos hx den, (div_lt_one den).mpr (by linarith)⟩
  · have den : x - y < 0 := by linarith
    exact ⟨div_pos_of_neg_of_neg hx den, (div_lt_iff_of_neg den).mpr (by linarith)⟩

private theorem proper_crossing {a b c d : Plane}
    (nz1 : det a b c ≠ 0) (nz2 : det a b d ≠ 0) (nz3 : det c d a ≠ 0) (nz4 : det c d b ≠ 0)
    (side1 : (sign a b c).xor (sign a b d) = true)
    (side2 : (sign c d a).xor (sign c d b) = true) :
    (segment ℝ a b ∩ segment ℝ c d).Nonempty := by
  let t := det c d a / (det c d a - det c d b)
  let s := det a b c / (det a b c - det a b d)
  have ht : t ∈ Set.Icc 0 1 := Set.Ioo_subset_Icc_self (ratio_between (product_negative nz3 nz4 side2))
  have hs : s ∈ Set.Icc 0 1 := Set.Ioo_subset_Icc_self (ratio_between (product_negative nz1 nz2 side1))
  have den : det a b c - det a b d ≠ 0 := by
    intro zero
    have same := sub_eq_zero.mp zero
    exact (by simp [sign, same] : (sign a b c).xor (sign a b d) ≠ true) side1
  have den_eq : det c d a - det c d b = -(det a b c - det a b d) := by
    unfold det
    ring
  have meet : AffineMap.lineMap a b t = AffineMap.lineMap c d s := by
    ext i
    have two : i = 0 ∨ i = 1 := by omega
    rcases two with rfl | rfl <;>
      simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, t, s, den_eq] <;>
      field_simp [den] <;> unfold det <;> ring
  refine ⟨AffineMap.lineMap a b t, ?_, ?_⟩
  · rw [segment_eq_image_lineMap]
    exact ⟨t, ht, rfl⟩
  · rw [segment_eq_image_lineMap]
    exact ⟨s, hs, meet.symm⟩

private def bit : Bool → ZMod 2
  | false => 0
  | true => 1

private theorem bit_false : bit false = 0 := rfl

private theorem bit_true : bit true = 1 := rfl

private theorem bit_xor (a b : Bool) : bit (a.xor b) = bit a + bit b := by
  cases a <;> cases b <;> decide

private noncomputable def crossingBit (a b c d : Plane) : Bool :=
  (sign a b c).xor (sign a b d) && (sign c d a).xor (sign c d b)

private noncomputable def chord (a b c d : Plane) : ZMod 2 := bit (crossingBit a b c d)

private noncomputable def inside (a b c x : Plane) : ZMod 2 :=
  bit ((sign a b x == sign a b c) && (sign b c x == sign a b c) && (sign c a x == sign a b c))

private theorem triangle_parity (p : Fin 5 → Plane)
    (nz : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → det (p i) (p j) (p k) ≠ 0) :
    chord (p 0) (p 1) (p 2) (p 3) + chord (p 0) (p 1) (p 3) (p 4) + chord (p 0) (p 1) (p 2) (p 4) =
      inside (p 2) (p 3) (p 4) (p 0) + inside (p 2) (p 3) (p 4) (p 1) := by
  have parity := congrArg bit (finite_sign_check _ (geometrically_valid p nz)).2
  simpa (disch := decide) only [acrossTriangle, insideTriangle, crosses, actual_orientation p nz,
    bit_xor, chord, crossingBit, inside, add_assoc] using parity

private noncomputable def threeChords (a b c d : Plane) : ZMod 2 :=
  chord a b c d + (chord a c b d + chord a d b c)

private noncomputable def straightTotal (p : Fin 5 → Plane) : ZMod 2 :=
  [threeChords (p 0) (p 1) (p 2) (p 3), threeChords (p 0) (p 1) (p 2) (p 4),
    threeChords (p 0) (p 1) (p 3) (p 4), threeChords (p 0) (p 2) (p 3) (p 4),
    threeChords (p 1) (p 2) (p 3) (p 4)].sum

private theorem straight_parity (p : Fin 5 → Plane)
    (nz : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → det (p i) (p j) (p k) ≠ 0) :
    straightTotal p = 1 := by
  have parity := congrArg bit (finite_sign_check _ (geometrically_valid p nz)).1
  simpa (disch := decide) only [drawingParity, threePairings, crosses, actual_orientation p nz,
    List.foldr_cons, List.foldr_nil, bit_xor, bit_false, bit_true, straightTotal, threeChords,
    chord, crossingBit, List.sum_cons, List.sum_nil] using parity

private theorem pair_symmetry (a b c d : Plane) : chord a b c d = chord c d a b := by
  unfold chord crossingBit
  rw [Bool.and_comm]

private noncomputable def bentPair (a m b c n d : Plane) : ZMod 2 :=
  chord a m c n + chord a m n d + chord m b c n + chord m b n d

private theorem two_bends_parity (a m b c n d : Plane)
    (first : chord c n a m + chord c n m b + chord c n a b =
      inside a m b c + inside a m b n)
    (second : chord n d a m + chord n d m b + chord n d a b =
      inside a m b n + inside a m b d)
    (third : chord a b c n + chord a b n d + chord a b c d =
      inside c n d a + inside c n d b) :
    bentPair a m b c n d = chord a b c d + inside a m b c + inside a m b d +
      inside c n d a + inside c n d b := by
  rw [pair_symmetry c n a m, pair_symmetry c n m b, pair_symmetry c n a b] at first
  rw [pair_symmetry n d a m, pair_symmetry n d m b, pair_symmetry n d a b] at second
  unfold bentPair
  have two : (2 : ZMod 2) = 0 := by decide
  linear_combination (norm := (ring_nf; simp only [two, mul_zero, sub_zero])) first + second + third

private theorem five_distinct {α : Type*} (a b c d e : α)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (ae : a ≠ e)
    (bc : b ≠ c) (bd : b ≠ d) (be : b ≠ e) (cd : c ≠ d) (ce : c ≠ e) (de : d ≠ e) :
    Function.Injective (![a, b, c, d, e] : Fin 5 → α) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all

private abbrev Label := Fin 5 ⊕ Fin 5 × Fin 5

private abbrev DeterminantsNonzero (p : Label → Plane) : Prop :=
  ∀ i j k, i ≠ j → i ≠ k → j ≠ k → det (p i) (p j) (p k) ≠ 0

private theorem triangle_on_labels (p : Label → Plane) (nz : DeterminantsNonzero p)
    (x y a b c : Label) (distinct : Function.Injective (![x, y, a, b, c] : Fin 5 → Label)) :
    chord (p x) (p y) (p a) (p b) + chord (p x) (p y) (p b) (p c) +
      chord (p x) (p y) (p a) (p c) =
        inside (p a) (p b) (p c) (p x) + inside (p a) (p b) (p c) (p y) := by
  exact triangle_parity (p ∘ ![x, y, a, b, c])
    (fun i j k ij ik jk => nz _ _ _ (fun h => ij (distinct h))
      (fun h => ik (distinct h)) (fun h => jk (distinct h)))

private abbrev center (p : Label → Plane) (i : Fin 5) : Plane := p (Sum.inl i)

private abbrev bend (p : Label → Plane) (i j : Fin 5) : Plane := p (Sum.inr (i, j))

private noncomputable def routePair (p : Label → Plane) (i j k l : Fin 5) : ZMod 2 :=
  bentPair (center p i) (bend p i j) (center p j) (center p k) (bend p k l) (center p l)

private noncomputable def correction (p : Label → Plane) (i j k : Fin 5) : ZMod 2 :=
  inside (center p i) (bend p i j) (center p j) (center p k)

private theorem route_pair_parity (p : Label → Plane) (nz : DeterminantsNonzero p) (i j k l : Fin 5)
    (ij : i ≠ j) (kl : k ≠ l) (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l) :
    routePair p i j k l =
      chord (center p i) (center p j) (center p k) (center p l) +
        correction p i j k + correction p i j l + correction p k l i + correction p k l j := by
  apply two_bends_parity <;> apply triangle_on_labels p nz <;> apply five_distinct <;>
    simp [ij, kl, ik, il, jk, jl, ik.symm, il.symm, jk.symm, jl.symm]

private noncomputable def threeRoutes (p : Label → Plane) (a b c d : Fin 5) : ZMod 2 :=
  routePair p a b c d + (routePair p a c b d + routePair p a d b c)

private noncomputable def routesTotal (p : Label → Plane) : ZMod 2 :=
  [threeRoutes p 0 1 2 3, threeRoutes p 0 1 2 4, threeRoutes p 0 1 3 4,
    threeRoutes p 0 2 3 4, threeRoutes p 1 2 3 4].sum

private theorem route_parity (p : Label → Plane) (nz : DeterminantsNonzero p) :
    routesTotal p = 1 := by
  have same : routesTotal p = straightTotal (center p) := by
    simp (disch := decide) only [routesTotal, straightTotal, List.sum_cons, List.sum_nil,
      threeRoutes, threeChords, route_pair_parity p nz]
    ring_nf
    have two : (2 : ZMod 2) = 0 := by decide
    simp only [two, mul_zero, add_zero]
  rw [same]
  exact straight_parity _ (fun i j k ij ik jk =>
    nz _ _ _ (fun h => ij (Sum.inl.inj h)) (fun h => ik (Sum.inl.inj h)) (fun h => jk (Sum.inl.inj h)))

private theorem chord_zero {a b c d : Plane}
    (nz1 : det a b c ≠ 0) (nz2 : det a b d ≠ 0) (nz3 : det c d a ≠ 0) (nz4 : det c d b ≠ 0)
    (absent : ¬ (segment ℝ a b ∩ segment ℝ c d).Nonempty) : chord a b c d = 0 := by
  cases h : crossingBit a b c d
  · simp only [chord, h, bit_false]
  · rw [crossingBit, Bool.and_eq_true] at h
    exact (absent (proper_crossing nz1 nz2 nz3 nz4 h.1 h.2)).elim

private def path (p : Label → Plane) (i j : Fin 5) : Set Plane :=
  segment ℝ (center p i) (bend p i j) ∪ segment ℝ (center p j) (bend p i j)

private theorem route_zero (p : Label → Plane) (nz : DeterminantsNonzero p) (i j k l : Fin 5)
    (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l)
    (apart : ¬ (path p i j ∩ path p k l).Nonempty) : routePair p i j k l = 0 := by
  have zeroPiece (a b c d : Label) (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
      (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
      (left : segment ℝ (p a) (p b) ⊆ path p i j) (right : segment ℝ (p c) (p d) ⊆ path p k l) :
      chord (p a) (p b) (p c) (p d) = 0 :=
    chord_zero (nz a b c ab ac bc) (nz a b d ab ad bd) (nz c d a cd ac.symm ad.symm)
      (nz c d b cd bc.symm bd.symm) fun ⟨x, hl, hr⟩ => apart ⟨x, left hl, right hr⟩
  have front (a b : Fin 5) : segment ℝ (center p a) (bend p a b) ⊆ path p a b :=
    Set.subset_union_left
  have back (a b : Fin 5) : segment ℝ (bend p a b) (center p b) ⊆ path p a b := by
    rw [segment_symm]
    exact Set.subset_union_right
  have h₁ : chord (center p i) (bend p i j) (center p k) (bend p k l) = 0 :=
    zeroPiece (Sum.inl i) (Sum.inr (i, j)) (Sum.inl k) (Sum.inr (k, l))
      (by simp) (by simp [ik]) (by simp) (by simp) (by simp [ik]) (by simp)
      (front i j) (front k l)
  have h₂ : chord (center p i) (bend p i j) (bend p k l) (center p l) = 0 :=
    zeroPiece (Sum.inl i) (Sum.inr (i, j)) (Sum.inr (k, l)) (Sum.inl l)
      (by simp) (by simp) (by simp [il]) (by simp [ik]) (by simp) (by simp)
      (front i j) (back k l)
  have h₃ : chord (bend p i j) (center p j) (center p k) (bend p k l) = 0 :=
    zeroPiece (Sum.inr (i, j)) (Sum.inl j) (Sum.inl k) (Sum.inr (k, l))
      (by simp) (by simp) (by simp [ik]) (by simp [jk]) (by simp) (by simp)
      (back i j) (front k l)
  have h₄ : chord (bend p i j) (center p j) (bend p k l) (center p l) = 0 :=
    zeroPiece (Sum.inr (i, j)) (Sum.inl j) (Sum.inr (k, l)) (Sum.inl l)
      (by simp) (by simp [ik]) (by simp) (by simp) (by simp [jl]) (by simp)
      (back i j) (back k l)
  simp only [routePair, bentPair, h₁, h₂, h₃, h₄, add_zero]

theorem independent_crossing (p : Label → Plane) (nz : DeterminantsNonzero p) :
    ∃ i j k l, i < j ∧ k < l ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧
      (path p i j ∩ path p k l).Nonempty := by
  by_contra absent
  have zero (i j k l : Fin 5)
      (ij : i < j) (kl : k < l) (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l) :
      routePair p i j k l = 0 :=
    route_zero p nz i j k l ik il jk jl fun h =>
      absent ⟨i, j, k, l, ij, kl, ik, il, jk, jl, h⟩
  have total_zero : routesTotal p = 0 := by
    simp (disch := decide) only [routesTotal, threeRoutes, zero, List.sum_cons, List.sum_nil, add_zero]
  have one : (1 : ZMod 2) = 0 := (route_parity p nz).symm.trans total_zero
  exact one_ne_zero one


end FivePointParity

open OMA.S_mo_408200
open Set Polynomial
open scoped Topology Polynomial

namespace RectangleDrawingPerturbation

private def parabola (x : ℝ) : Plane := !₂[x, x ^ 2]

private def orientation (a b c : Plane) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

private theorem orientation_parabola (a b c : ℝ) :
    orientation (parabola a) (parabola b) (parabola c) =
      (b - a) * (c - a) * (c - b) := by
  simp [orientation, parabola]
  ring

private def generic {ι : Type*} (p : ι → Plane) : Prop :=
  Function.Injective p ∧ ∀ i j k, i ≠ j → i ≠ k → j ≠ k → orientation (p i) (p j) (p k) ≠ 0

private noncomputable def target {ι : Type*} [Fintype ι] (i : ι) : Plane :=
  parabola (((Fintype.equivFin ι) i).val : ℝ)

private theorem target_separates {ι : Type*} [Fintype ι] {i j : ι} (h : i ≠ j) :
    target i 0 ≠ target j 0 := by
  intro eq
  apply h
  apply (Fintype.equivFin ι).injective
  apply Fin.ext
  have realEq : (((Fintype.equivFin ι) i).val : ℝ) = (((Fintype.equivFin ι) j).val : ℝ) := by
    simpa [target, parabola] using eq
  exact_mod_cast realEq

private theorem target_orientation {ι : Type*} [Fintype ι] {i j k : ι}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : orientation (target i) (target j) (target k) ≠ 0 := by
  rw [target, target, target, orientation_parabola]
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (target_separates hij.symm))
    (sub_ne_zero.mpr (target_separates hik.symm))) (sub_ne_zero.mpr (target_separates hjk.symm))

private noncomputable def move {ι : Type*} [Fintype ι] (p : ι → Plane) (t : ℝ) (i : ι) : Plane :=
  AffineMap.lineMap (p i) (target i) t

private theorem continuous_move {ι : Type*} [Fintype ι] (p : ι → Plane) (i : ι) :
    Continuous (fun t => move p t i) := AffineMap.lineMap_continuous

private theorem move_zero {ι : Type*} [Fintype ι] (p : ι → Plane) (i : ι) :
    move p 0 i = p i := by simp [move]

private theorem move_one {ι : Type*} [Fintype ι] (p : ι → Plane) (i : ι) :
    move p 1 i = target i := by simp [move]

private noncomputable def coordinate {ι : Type*} [Fintype ι] (p : ι → Plane)
    (i : ι) (k : Fin 2) : ℝ[X] :=
  (1 - X) * C (p i k) + X * C (target i k)

private theorem eval_coordinate {ι : Type*} [Fintype ι] (p : ι → Plane) (i : ι) (k : Fin 2)
    (t : ℝ) : (coordinate p i k).eval t = move p t i k := by
  simp [coordinate, move, AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply]
  exact mul_comm _ _

private noncomputable def orientationPoly {ι : Type*} [Fintype ι] (p : ι → Plane) (i j k : ι) : ℝ[X] :=
  (coordinate p j 0 - coordinate p i 0) * (coordinate p k 1 - coordinate p i 1) -
    (coordinate p j 1 - coordinate p i 1) * (coordinate p k 0 - coordinate p i 0)

private theorem eval_orientation {ι : Type*} [Fintype ι] (p : ι → Plane) (i j k : ι) (t : ℝ) :
    (orientationPoly p i j k).eval t = orientation (move p t i) (move p t j) (move p t k) := by
  simp [orientationPoly, orientation, eval_coordinate]

private def rootsOfNonzero (f : ℝ[X]) : Set ℝ := {t | f ≠ 0 ∧ f.IsRoot t}

private theorem finite_rootsOfNonzero (f : ℝ[X]) : (rootsOfNonzero f).Finite := by
  by_cases zero : f = 0
  · simp [rootsOfNonzero, zero]
  · exact (Polynomial.finite_setOfPred_isRoot zero).subset fun _ ht => ht.2

private theorem generic_arbitrarily_close {ι : Type*} [Fintype ι] (p : ι → Plane)
    {ε : ℝ} (positive : 0 < ε) : ∃ t ∈ Ioo 0 ε, generic (move p t) := by
  let pairPoly (i j : ι) := coordinate p i 0 - coordinate p j 0
  let bad : Set ℝ :=
    (⋃ i, ⋃ j, rootsOfNonzero (pairPoly i j)) ∪
      (⋃ i, ⋃ j, ⋃ k, rootsOfNonzero (orientationPoly p i j k))
  have finite : bad.Finite :=
    (Set.finite_iUnion fun _ => Set.finite_iUnion fun _ => finite_rootsOfNonzero _).union
      (Set.finite_iUnion fun _ => Set.finite_iUnion fun _ =>
        Set.finite_iUnion fun _ => finite_rootsOfNonzero _)
  obtain ⟨t, near, outside⟩ := ((Set.Ioo_infinite positive).sdiff finite).nonempty
  refine ⟨t, near, ?_, ?_⟩
  · intro i j coincide
    by_contra different
    have nonzero : pairPoly i j ≠ 0 := by
      intro zero
      have atOne := congrArg (Polynomial.eval (1 : ℝ)) zero
      simp only [pairPoly, eval_sub, eval_coordinate, move_one, eval_zero, sub_eq_zero] at atOne
      exact target_separates different atOne
    apply outside
    refine Or.inl (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, nonzero, ?_⟩⟩)
    simp [Polynomial.IsRoot, pairPoly, eval_coordinate, coincide]
  · intro i j k hij hik hjk zeroAtT
    have nonzero : orientationPoly p i j k ≠ 0 := by
      intro zero
      have atOne := congrArg (Polynomial.eval (1 : ℝ)) zero
      simp only [eval_orientation, move_one, eval_zero] at atOne
      exact target_orientation hij hik hjk atOne
    apply outside
    exact Or.inr (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j,
      Set.mem_iUnion.mpr ⟨k, nonzero, (eval_orientation _ _ _ _ _).trans zeroAtT⟩⟩⟩)

private theorem closed_segment_intersection {a b c d : ℝ → Plane}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (hd : Continuous d) :
    IsClosed {t | (segment ℝ (a t) (b t) ∩ segment ℝ (c t) (d t)).Nonempty} := by
  let I := Icc (0 : ℝ) 1
  let lineA (x : ℝ × (I × I)) := AffineMap.lineMap (a x.1) (b x.1) (x.2.1 : ℝ)
  let lineB (x : ℝ × (I × I)) := AffineMap.lineMap (c x.1) (d x.1) (x.2.2 : ℝ)
  have contA : Continuous lineA := by
    unfold lineA
    simp only [AffineMap.lineMap_apply_module]
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_snd.fst)).smul
      (ha.comp continuous_fst)).add
      ((continuous_subtype_val.comp continuous_snd.fst).smul (hb.comp continuous_fst))
  have contB : Continuous lineB := by
    unfold lineB
    simp only [AffineMap.lineMap_apply_module]
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_snd.snd)).smul
      (hc.comp continuous_fst)).add
      ((continuous_subtype_val.comp continuous_snd.snd).smul (hd.comp continuous_fst))
  change IsClosed {t | (segment ℝ (a t) (b t) ∩ segment ℝ (c t) (d t)).Nonempty}
  have eq : {t | (segment ℝ (a t) (b t) ∩ segment ℝ (c t) (d t)).Nonempty} =
      Prod.fst '' {x : ℝ × (I × I) | lineA x = lineB x} := by
    ext t
    constructor
    · rintro ⟨z, ha, hb⟩
      rw [segment_eq_image_lineMap] at ha hb
      obtain ⟨u, hu, huz⟩ := ha
      obtain ⟨v, hv, hvz⟩ := hb
      exact ⟨⟨t, ⟨u, hu⟩, ⟨v, hv⟩⟩, huz.trans hvz.symm, rfl⟩
    · rintro ⟨⟨r, u, v⟩, same, rfl⟩
      refine ⟨lineA (r, u, v), ?_, ?_⟩
      · rw [segment_eq_image_lineMap]
        exact ⟨u, u.property, rfl⟩
      · rw [segment_eq_image_lineMap]
        exact ⟨v, v.property, same.symm⟩
  rw [eq]
  exact isClosedMap_fst_of_compactSpace _ (isClosed_eq contA contB)

private def twoSegments (x bend y : Plane) : Set Plane :=
  segment ℝ x bend ∪ segment ℝ y bend

private theorem closed_route_intersection {a b c d e f : ℝ → Plane}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c)
    (hd : Continuous d) (he : Continuous e) (hf : Continuous f) :
    IsClosed {t | (twoSegments (a t) (b t) (c t) ∩ twoSegments (d t) (e t) (f t)).Nonempty} := by
  convert (((closed_segment_intersection ha hb hd he).union
    (closed_segment_intersection ha hb hf he)).union
      ((closed_segment_intersection hc hb hd he).union
        (closed_segment_intersection hc hb hf he))) using 1
  ext t
  simp [twoSegments, Set.union_inter_distrib_right, Set.inter_union_distrib_left]
  tauto

private def crossing (c : Fin 5 → Plane) (w : Fin 5 → Fin 5 → Plane) : Prop :=
  ∃ i j k l, i < j ∧ k < l ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧
    (twoSegments (c i) (w i j) (c j) ∩ twoSegments (c k) (w k l) (c l)).Nonempty

private theorem closed_crossing_times (c : ℝ → Fin 5 → Plane) (w : ℝ → Fin 5 → Fin 5 → Plane)
    (hc : ∀ i, Continuous fun t => c t i) (hw : ∀ i j, Continuous fun t => w t i j) :
    IsClosed {t | crossing (c t) (w t)} := by
  classical
  let bad (i j k l : Fin 5) : Set ℝ :=
    if i < j ∧ k < l ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l then
      {t | (twoSegments (c t i) (w t i j) (c t j) ∩ twoSegments (c t k) (w t k l) (c t l)).Nonempty}
    else ∅
  have closed (i j k l : Fin 5) : IsClosed (bad i j k l) := by
    unfold bad
    split_ifs
    · exact closed_route_intersection (hc i) (hw i j) (hc j) (hc k) (hw k l) (hc l)
    · exact isClosed_empty
  have mem_bad (i j k l : Fin 5) (t : ℝ) :
      t ∈ bad i j k l ↔ i < j ∧ k < l ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧
        (twoSegments (c t i) (w t i j) (c t j) ∩ twoSegments (c t k) (w t k l) (c t l)).Nonempty := by
    unfold bad
    split_ifs with h
    · exact ⟨fun ht => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2, ht⟩,
        fun ht => ht.2.2.2.2.2.2⟩
    · exact ⟨False.elim, fun ht => h ⟨ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2.1,
        ht.2.2.2.2.2.1⟩⟩
  have eq : {t | crossing (c t) (w t)} = ⋃ i, ⋃ j, ⋃ k, ⋃ l, bad i j k l := by
    ext t
    simp only [Set.mem_ofPred_eq, crossing, Set.mem_iUnion, mem_bad]
  rw [eq]
  exact isClosed_iUnion_of_finite fun _ => isClosed_iUnion_of_finite fun _ =>
    isClosed_iUnion_of_finite fun _ => isClosed_iUnion_of_finite fun _ => closed _ _ _ _

private theorem perturb (c : Fin 5 → Plane) (w : Fin 5 → Fin 5 → Plane)
    (avoid : ¬ crossing c w) :
    ∃ c' w', generic (Sum.elim c' (Function.uncurry w')) ∧ ¬ crossing c' w' := by
  let p : Fin 5 ⊕ (Fin 5 × Fin 5) → Plane := Sum.elim c (Function.uncurry w)
  let cAt (t : ℝ) (i : Fin 5) := move p t (Sum.inl i)
  let wAt (t : ℝ) (i j : Fin 5) := move p t (Sum.inr (i, j))
  have closed := closed_crossing_times cAt wAt
    (fun i => continuous_move p (Sum.inl i)) (fun i j => continuous_move p (Sum.inr (i, j)))
  have goodAtZero : (0 : ℝ) ∈ {t | crossing (cAt t) (wAt t)}ᶜ := by
    have c0 : cAt 0 = c := by funext i; simp [cAt, p, move_zero]
    have w0 : wAt 0 = w := by funext i j; simp [wAt, p, move_zero]
    simpa [c0, w0] using avoid
  obtain ⟨ε, positive, good⟩ := Metric.isOpen_iff.mp closed.isOpen_compl 0 goodAtZero
  obtain ⟨t, near, general⟩ := generic_arbitrarily_close p positive
  have inside : t ∈ Metric.ball (0 : ℝ) ε := by
    simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos near.1] using near.2
  have assembled : Sum.elim (cAt t) (Function.uncurry (wAt t)) = move p t := by
    funext x
    cases x <;> rfl
  exact ⟨cAt t, wAt t, assembled.symm ▸ general, good inside⟩

end RectangleDrawingPerturbation

namespace RectangleCliqueWitness

open OMA.S_mo_408200

section ContactDrawing

private def side (R : Rectangle) : Fin 2 → Plane := ![R.firstSide, R.secondSide]

private theorem length_pos (R : Rectangle) (i : Fin 2) : 0 < ‖side R i‖ := by
  apply norm_pos_iff.mpr
  fin_cases i
  · exact R.firstSide_ne
  · exact R.secondSide_ne

private noncomputable def axis (R : Rectangle) (i : Fin 2) : Plane :=
  ‖side R i‖⁻¹ • side R i

private theorem axisOrthonormal (R : Rectangle) : Orthonormal ℝ (axis R) := by
  refine ⟨?_, ?_⟩
  · intro i
    rw [axis, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (length_pos R i)),
      inv_mul_cancel₀ (length_pos R i).ne']
  · intro i j hij
    have reverseOrthogonal : inner ℝ R.secondSide R.firstSide = 0 := by
      rw [real_inner_comm]
      exact R.perpendicular
    fin_cases i <;> fin_cases j <;>
      simp [axis, side, real_inner_smul_left, real_inner_smul_right, R.perpendicular,
        reverseOrthogonal] at hij ⊢

private theorem scale_axis (R : Rectangle) (i : Fin 2) :
    ‖side R i‖ • axis R i = side R i := by
  simp [axis, smul_smul, mul_inv_cancel₀ (length_pos R i).ne']

private theorem coord_axis_side (R : Rectangle) (i j : Fin 2) :
    inner ℝ (axis R i) (side R j) = ‖side R j‖ * (if i = j then 1 else 0) := by
  conv_lhs => rw [← scale_axis R j]
  rw [real_inner_smul_right, orthonormal_iff_ite.mp (axisOrthonormal R)]

private noncomputable def coord (R : Rectangle) (q : Plane) (i : Fin 2) : ℝ :=
  inner ℝ (axis R i) (q - R.origin)

private theorem coord_decompose (R : Rectangle) (q : Plane) :
    coord R q 0 • axis R 0 + coord R q 1 • axis R 1 = q - R.origin := by
  let v := basisOfOrthonormalOfCardEqFinrank (axisOrthonormal R)
    (by simp)
  let b := v.toOrthonormalBasis (by simpa [v] using axisOrthonormal R)
  have basis_eq : (b : Fin 2 → Plane) = axis R := by simp [b, v]
  have hb := b.sum_repr' (q - R.origin)
  simpa only [Fin.sum_univ_two, basis_eq, coord] using hb

private theorem weak_coords_in_rectangle (R : Rectangle) (z : Plane)
    (inside : ∀ i, coord R z i ∈ Set.Icc 0 ‖side R i‖) : z ∈ R.points := by
  have unitInterval (i : Fin 2) :
      coord R z i / ‖side R i‖ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (inside i).1 (length_pos R i).le,
      (div_le_one (length_pos R i)).mpr (inside i).2⟩
  refine ⟨coord R z 0 / ‖side R 0‖, unitInterval 0,
    coord R z 1 / ‖side R 1‖, unitInterval 1, ?_⟩
  have scale (i : Fin 2) : (coord R z i / ‖side R i‖) • side R i = coord R z i • axis R i := by
    calc
      _ = (coord R z i / ‖side R i‖) • (‖side R i‖ • axis R i) :=
        congrArg (fun v : Plane => (coord R z i / ‖side R i‖) • v) (scale_axis R i).symm
      _ = _ := by rw [smul_smul, div_mul_cancel₀ _ (length_pos R i).ne']
  change z = R.origin + (coord R z 0 / ‖side R 0‖) • side R 0 +
      (coord R z 1 / ‖side R 1‖) • side R 1
  rw [scale 0, scale 1, add_assoc, coord_decompose]
  abel

private theorem strict_coords_interior (R : Rectangle) (q : Plane)
    (inside : ∀ i, coord R q i ∈ Set.Ioo 0 ‖side R i‖) : q ∈ interior R.points := by
  let U := (fun z : Plane => coord R z 0) ⁻¹' Set.Ioo 0 ‖side R 0‖ ∩
    (fun z : Plane => coord R z 1) ⁻¹' Set.Ioo 0 ‖side R 1‖
  have cont (i : Fin 2) : Continuous (fun z : Plane => coord R z i) :=
    continuous_const.inner (continuous_id.sub continuous_const)
  have openU : IsOpen U := (isOpen_Ioo.preimage (cont 0)).inter (isOpen_Ioo.preimage (cont 1))
  apply interior_maximal _ openU ⟨inside 0, inside 1⟩
  rintro z ⟨h0, h1⟩
  apply weak_coords_in_rectangle R z
  intro i
  fin_cases i
  · exact Set.Ioo_subset_Icc_self h0
  · exact Set.Ioo_subset_Icc_self h1

private theorem coords_on_rectangle (R : Rectangle) {p : Plane} (hp : p ∈ R.points) :
    ∀ i, coord R p i ∈ Set.Icc 0 ‖side R i‖ := by
  obtain ⟨a, ha, b, hb, eq⟩ := hp
  have eq' : p - R.origin = a • side R 0 + b • side R 1 := by rw [eq]; abel
  have lower_upper (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (i : Fin 2) :
      t * ‖side R i‖ ∈ Set.Icc 0 ‖side R i‖ :=
    ⟨mul_nonneg ht.1 (length_pos R i).le, by
      simpa using mul_le_mul_of_nonneg_right ht.2 (length_pos R i).le⟩
  intro i
  simp only [coord, eq', inner_add_right, real_inner_smul_right, coord_axis_side]
  fin_cases i
  · simpa using lower_upper a ha 0
  · simpa using lower_upper b hb 1

private theorem corner_point (R : Rectangle) {q : Plane} (hq : q ∈ R.corners) : q ∈ R.points := by
  simp only [Rectangle.corners, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact ⟨0, by norm_num, 0, by norm_num, by simp⟩
  · exact ⟨1, by norm_num, 0, by norm_num, by simp⟩
  · exact ⟨0, by norm_num, 1, by norm_num, by simp⟩
  · exact ⟨1, by norm_num, 1, by norm_num, by simp⟩

private theorem contact_point {R S : Rectangle} (h : Touch R S) : ∃ q, q ∈ R.points ∧ q ∈ S.points := by
  rcases h with ⟨q, hR, hS⟩ | ⟨q, hq, -⟩
  · exact ⟨q, corner_point R hR, corner_point S hS⟩
  · exact ⟨q, hq.1, hq.2⟩

private theorem rectangle_convex (R : Rectangle) : Convex ℝ R.points := by
  intro x hx y hy a b ha hb hab
  apply weak_coords_in_rectangle
  intro i
  have affine : a • x + b • y - R.origin =
      a • (x - R.origin) + b • (y - R.origin) := by
    rw [smul_sub, smul_sub]
    calc
      _ = (a • x + b • y) - (a • R.origin + b • R.origin) := by
        rw [← add_smul, hab, one_smul]
      _ = _ := by abel
  change inner ℝ (axis R i) (a • x + b • y - R.origin) ∈ _
  rw [affine, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  change a * coord R x i + b * coord R y i ∈ _
  have hx' := coords_on_rectangle R hx i
  have hy' := coords_on_rectangle R hy i
  refine ⟨add_nonneg (mul_nonneg ha hx'.1) (mul_nonneg hb hy'.1), ?_⟩
  calc
    _ ≤ a * ‖side R i‖ + b * ‖side R i‖ :=
      add_le_add (mul_le_mul_of_nonneg_left hx'.2 ha) (mul_le_mul_of_nonneg_left hy'.2 hb)
    _ = ‖side R i‖ := by rw [← add_mul, hab, one_mul]

private noncomputable def center (R : Rectangle) : Plane :=
  R.origin + (2 : ℝ)⁻¹ • (R.firstSide + R.secondSide)

private theorem center_interior (R : Rectangle) : center R ∈ interior R.points := by
  apply strict_coords_interior
  intro i
  have eq : center R - R.origin = (2 : ℝ)⁻¹ • (side R 0 + side R 1) := by
    simp [center, side]
  have coord_eq : coord R (center R) i = ‖side R i‖ / 2 := by
    rw [coord, eq, real_inner_smul_right, inner_add_right]
    simp only [coord_axis_side]
    fin_cases i <;> simp <;> ring
  rw [coord_eq]
  exact ⟨by linarith [length_pos R i], by linarith [length_pos R i]⟩

private theorem interior_disjoint_points {R S : Rectangle}
    (packing : Disjoint (interior R.points) (interior S.points)) :
    Disjoint (interior R.points) S.points := by
  refine Set.disjoint_left.mpr fun z hzR hzS => ?_
  have closureS : z ∈ closure (interior S.points) := by
    rw [(rectangle_convex S).closure_interior_eq_closure_of_nonempty_interior
      ⟨center S, center_interior S⟩]
    exact subset_closure hzS
  have close := (mem_closure_iff.mp closureS) (interior R.points) isOpen_interior hzR
  obtain ⟨w, hw⟩ := close
  exact Set.disjoint_left.mp packing hw.1 hw.2

private theorem on_route_interior_or_endpoint {R : Rectangle} {q z : Plane}
    (hq : q ∈ R.points) (hz : z ∈ segment ℝ (center R) q) :
    z ∈ interior R.points ∨ z = q := by
  rw [← insert_endpoints_openSegment] at hz
  simp only [Set.mem_insert_iff] at hz
  rcases hz with rfl | rfl | hopen
  · exact Or.inl (center_interior R)
  · exact Or.inr rfl
  · exact Or.inl ((rectangle_convex R).openSegment_interior_self_subset_interior
      (center_interior R) hq hopen)

private theorem intersecting_routes_have_same_endpoint {R S : Rectangle} {p q z : Plane}
    (packing : Disjoint (interior R.points) (interior S.points))
    (hp : p ∈ R.points) (hq : q ∈ S.points)
    (hpz : z ∈ segment ℝ (center R) p) (hqz : z ∈ segment ℝ (center S) q) :
    z = p ∧ z = q := by
  have zR := (rectangle_convex R).segment_subset (interior_subset (center_interior R)) hp hpz
  have zS := (rectangle_convex S).segment_subset (interior_subset (center_interior S)) hq hqz
  constructor
  · exact (on_route_interior_or_endpoint hp hpz).resolve_left
      (fun zRi => Set.disjoint_left.mp (interior_disjoint_points packing) zRi zS)
  · exact (on_route_interior_or_endpoint hq hqz).resolve_left
      (fun zSi => Set.disjoint_left.mp (interior_disjoint_points packing.symm) zSi zR)

private noncomputable def edgeRoute (R S : Rectangle) (p : Plane) : Set Plane :=
  segment ℝ (center R) p ∪ segment ℝ (center S) p

/-- Two contact routes with distinct rectangle endpoints can meet only at a
point belonging to all four rectangles. -/
private theorem crossing_contact_routes_share_four {R S T U : Rectangle} {p q z : Plane}
    (rst : Disjoint (interior R.points) (interior T.points))
    (rsu : Disjoint (interior R.points) (interior U.points))
    (sst : Disjoint (interior S.points) (interior T.points))
    (ssu : Disjoint (interior S.points) (interior U.points))
    (hp : p ∈ R.points ∩ S.points) (hq : q ∈ T.points ∩ U.points)
    (hz : z ∈ edgeRoute R S p ∩ edgeRoute T U q) :
    z ∈ R.points ∩ S.points ∩ T.points ∩ U.points := by
  have common : z = p ∧ z = q := by
    rcases hz.1 with hR | hS <;> rcases hz.2 with hT | hU
    · exact intersecting_routes_have_same_endpoint rst hp.1 hq.1 hR hT
    · exact intersecting_routes_have_same_endpoint rsu hp.1 hq.2 hR hU
    · exact intersecting_routes_have_same_endpoint sst hp.2 hq.1 hS hT
    · exact intersecting_routes_have_same_endpoint ssu hp.2 hq.2 hS hU
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · simpa only [common.1] using hp.1
  · simpa only [common.1] using hp.2
  · simpa only [common.2] using hq.1
  · simpa only [common.2] using hq.2

end ContactDrawing

set_option maxHeartbeats 600000 in
theorem witness : OMA.R_mo_408200_R1.H3 := by
  intro R packing touches
  classical
  let w (a b : Fin 5) : Plane :=
    if different : a ≠ b then (contact_point (touches a b different)).choose else center (R a)
  have contact (a b : Fin 5) (hne : a ≠ b) : w a b ∈ (R a).points ∩ (R b).points := by
    change w a b ∈ (R a).points ∧ w a b ∈ (R b).points
    simpa only [w, dif_pos hne] using (contact_point (touches a b hne)).choose_spec
  have crosses : RectangleDrawingPerturbation.crossing (center ∘ R) w := by
    by_contra avoiding
    obtain ⟨c', w', general, noCrossing⟩ :=
      RectangleDrawingPerturbation.perturb (center ∘ R) w avoiding
    let vertices : FivePointParity.Label → Plane := Sum.elim c' (Function.uncurry w')
    have nz : FivePointParity.DeterminantsNonzero vertices := general.2
    have crossing : RectangleDrawingPerturbation.crossing c' w' :=
      FivePointParity.independent_crossing vertices nz
    exact noCrossing crossing
  obtain ⟨i, j, k, l, hij, hkl, hik, hil, hjk, hjl, z, hz⟩ := crosses
  have membership := crossing_contact_routes_share_four
    (packing i k hik) (packing i l hil) (packing j k hjk) (packing j l hjl)
    (contact i j hij.ne) (contact k l hkl.ne) hz
  let used : Finset (Fin 5) := {i, j, k, l}
  have count : used.card = 4 := by
    simp [used, hij.ne, hkl.ne, hik, hil, hjk, hjl]
  have smaller : used.card < (Finset.univ : Finset (Fin 5)).card := by simp [count]
  obtain ⟨missing, hm⟩ := Finset.sdiff_nonempty_of_card_lt_card smaller
  have fresh := (Finset.mem_sdiff.mp hm).2
  have cover : insert missing used = Finset.univ := Finset.eq_univ_of_card _ (by
    simp [Finset.card_insert_of_notMem fresh, count])
  refine ⟨z, missing, fun a ha => ?_⟩
  have listed : a ∈ used := by
    have in_insert : a ∈ insert missing used := by rw [cover]; exact Finset.mem_univ _
    exact (Finset.mem_insert.mp in_insert).resolve_left ha
  simp only [used, Finset.mem_insert, Finset.mem_singleton] at listed
  rcases listed with rfl | rfl | rfl | rfl
  · exact membership.1.1.1
  · exact membership.1.1.2
  · exact membership.1.2
  · exact membership.2

end RectangleCliqueWitness

theorem OMA.solution : OMA.R_mo_408200_R1.H3 := RectangleCliqueWitness.witness
