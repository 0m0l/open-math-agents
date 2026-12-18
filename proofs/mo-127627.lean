import OMAStatements.S_mo_127627
open OMA.S_mo_127627 Matrix
namespace Grass
noncomputable section
abbrev I := Fin 7
instance five : Fact (Nat.Prime 5) := ⟨by decide⟩
abbrev K := PadicAlgCl 5

open scoped Classical
def valF (x : K) : WithTop ℝ :=
  if x = 0 then ⊤ else ↑(-Real.log ‖x‖ / Real.log 5)

def val : AddValuation K (WithTop ℝ) := by
  refine AddValuation.of valF (by simp [valF]) (by simp [valF]) ?_ ?_
  · intro x y
    by_cases hx : x = 0
    · simp [hx]
    by_cases hy : y = 0
    · simp [hy]
    by_cases h : x + y = 0
    · simp [h, valF]
    simp only [valF, if_neg hx, if_neg hy, if_neg h, ← WithTop.coe_min, WithTop.coe_le_coe]
    have H := IsUltrametricDist.norm_add_le_max x y
    have L : 0 < Real.log 5 := Real.log_pos (by norm_num)
    rcases le_max_iff.mp H with H|H
    · exact min_le_of_left_le (div_le_div_of_nonneg_right
        (neg_le_neg (Real.log_le_log (norm_pos_iff.mpr h) H)) L.le)
    · exact min_le_of_right_le (div_le_div_of_nonneg_right
        (neg_le_neg (Real.log_le_log (norm_pos_iff.mpr h) H)) L.le)
  · intro x y
    by_cases hx : x = 0
    · simp [hx, valF]
    by_cases hy : y = 0
    · simp [hy, valF]
    simp [valF, hx, hy, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hx)
      (norm_ne_zero_iff.mpr hy), add_comm, add_div, WithTop.coe_add]

lemma castNorm (z : ℤ) : ‖(z : K)‖ = ‖(z : ℚ_[5])‖ := by
  simpa using PadicAlgCl.norm_extends 5 (z : ℚ_[5])

lemma unitNorm (z : ℤ) (h : ¬ (5 : ℤ) ∣ z) : ‖(z : K)‖ = 1 := by
  rw [castNorm]
  exact le_antisymm (Padic.norm_int_le_one _) (not_lt.mp fun H =>
    h (by simpa using Padic.norm_intCast_lt_one_iff.mp H))

lemma evalVal (z : ℤ) (h : ¬ (25 : ℤ) ∣ z) :
    (z : K) ≠ 0 ∧ negativeValuationCoordinate (val (z : K)) =
      if (5 : ℤ) ∣ z then -1 else 0 := by
  have hz : (z : K) ≠ 0 := by exact_mod_cast (show z ≠ 0 from fun e => h (e ▸ dvd_zero _))
  refine ⟨hz, ?_⟩
  change -(valF (z : K)).untopD 0 = _
  rw [valF, if_neg hz]
  by_cases H : (5 : ℤ) ∣ z
  · rw [if_pos H]
    obtain ⟨k,rfl⟩ := H
    have hk : ¬ (5 : ℤ) ∣ k := by
      rintro ⟨l,rfl⟩
      exact h ⟨l, by ring⟩
    have hp : ‖(5 : K)‖ = (5 : ℝ)⁻¹ := by
      simpa using (castNorm 5).trans (by simpa using Padic.norm_p (p := 5))
    simp [norm_mul, unitNorm k hk, hp, Real.log_inv,
      div_self (Real.log_pos (show (1 : ℝ) < 5 by norm_num)).ne']
  · simp [H, unitNorm z H]

lemma sym (X : PairCoordinates 7) (i j : I) : pairValue X i j = pairValue X j i := by
  unfold pairValue
  split_ifs <;> first | rfl | omega

def cost (x y z : ℝ) : ℝ := min (x+y) (min (x+z) (y+z)) / 2

lemma fold (r x : ℝ) (l : List ℝ) :
    r ≤ l.foldl min x ↔ r ≤ x ∧ ∀ y ∈ l, r ≤ y := by
  induction l generalizing x with
  | nil => simp
  | cons a l ih => simp [ih, and_assoc]

lemma tour (X : PairCoordinates 7) (a b c d : I) :
    cyclicTourHalfLength X [a,b,c,d] =
    (pairValue X a b + pairValue X b c + pairValue X c d + pairValue X d a) / 2 := by
  change (_ + (_ + (_ + (_ + 0)))) / 2 = _
  ring

lemma bound (X : PairCoordinates 7) (r : ℝ) (a b c d : I) :
    r ≤ listMin ([a,b,c,d].permutations.map (cyclicTourHalfLength X)) ↔
    ∀ l ∈ [a,b,c,d].permutations', r ≤ cyclicTourHalfLength X l := by
  rw [← show (∀ l ∈ [a,b,c,d].permutations, r ≤ cyclicTourHalfLength X l) ↔
      (∀ l ∈ [a,b,c,d].permutations', r ≤ cyclicTourHalfLength X l) from by
        simp only [(List.permutations_perm_permutations' [a,b,c,d]).mem_iff]]
  generalize he : [a,b,c,d].permutations = L
  cases L with
  | nil =>
    have h : [a,b,c,d] ∈ [a,b,c,d].permutations := List.mem_permutations.mpr (.refl _)
    simp [he] at h
  | cons x xs => simp [listMin, fold]

set_option maxHeartbeats 1500000 in
lemma four (X : PairCoordinates 7) (a b c d : I) :
    listMin ([a,b,c,d].permutations.map (cyclicTourHalfLength X)) =
      cost (pairValue X a b + pairValue X c d) (pairValue X a c + pairValue X b d)
        (pairValue X a d + pairValue X b c) := by
  apply eq_of_forall_le_iff
  intro r
  rw [bound]
  simp only [List.permutations', List.permutations'Aux, List.flatMap_cons, List.flatMap_nil,
    List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.forall_mem_cons,
    List.not_mem_nil, false_implies, implies_true, and_true, tour,
    sym X b a, sym X c a, sym X d a, sym X c b, sym X d b, sym X d c, cost,
    le_div_iff₀ (show (0:ℝ) < 2 by norm_num), le_min_iff,
    add_assoc, add_comm, add_left_comm]
  tauto

lemma orderList {m : ℕ} (s : SubsetIndex m 7) :
    subsetVertices s.val = List.ofFn (s.val.orderEmbOfFin s.property) := by
  apply List.ext_getElem
  · simp [subsetVertices, s.property]
  · intro i hi hj
    simp [subsetVertices, Finset.orderEmbOfFin_apply]

lemma minBound (X : PairCoordinates 7) (r : ℝ) (L : List I) :
    r ≤ listMin (L.permutations.map (cyclicTourHalfLength X)) ↔
    ∀ l, l.Perm L → r ≤ cyclicTourHalfLength X l := by
  simp only [← List.mem_permutations]
  have h : L ∈ L.permutations := List.mem_permutations.mpr (.refl _)
  cases he : L.permutations with
  | nil => simp [he] at h
  | cons x xs => simp [listMin, fold]

lemma calcFour (Y : PairCoordinates 7) (a b c d : I)
    (h : [a,b,c,d].Nodup) :
    subtreeWeight Y {a,b,c,d} =
      cost (pairValue Y a b + pairValue Y c d) (pairValue Y a c + pairValue Y b d)
        (pairValue Y a d + pairValue Y b c) := by
  have hp : (subsetVertices {a,b,c,d}).Perm [a,b,c,d] := by
    apply (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) h).mpr
    simp
  rw [← four]
  unfold subtreeWeight
  apply eq_of_forall_le_iff
  intro r
  rw [minBound, minBound]
  exact ⟨fun H l e => H l (e.trans hp.symm), fun H l e => H l (e.trans hp)⟩

def B : Matrix (Fin 4) I ℤ :=
  !![0,1,0,1,2,0,2; 0,0,1,1,1,1,1; 0,0,20,5,11,17,7; 1,1,15,20,20,15,5]

def det3 (a b c : I) : ℤ :=
  B 1 a * B 2 b * B 3 c - B 1 a * B 2 c * B 3 b - B 1 b * B 2 a * B 3 c +
  B 1 b * B 2 c * B 3 a + B 1 c * B 2 a * B 3 b - B 1 c * B 2 b * B 3 a

def D (a b c d : I) : ℤ :=
  B 0 a * det3 b c d - B 0 b * det3 a c d + B 0 c * det3 a b d - B 0 d * det3 a b c

lemma detB (f : Fin 4 → I) :
    (B.submatrix id f).det = D (f 0) (f 1) (f 2) (f 3) := by
  rw [det_succ_row_zero]
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, det_fin_three]
  change  (-1:ℤ)^0 * B 0 (f 0) * det3 (f 1) (f 2) (f 3) +
    ((-1:ℤ)^1 * B 0 (f 1) * det3 (f 0) (f 2) (f 3) +
    ((-1:ℤ)^2 * B 0 (f 2) * det3 (f 0) (f 1) (f 3) +
    ((-1:ℤ)^3 * B 0 (f 3) * det3 (f 0) (f 1) (f 2) + 0))) = _
  unfold D
  ring

def edge (i j : I) : ℤ :=
  (if i < 2 ∧ 2 ≤ j ∨ (2 ≤ i ∧ i < 4 ∧ 5 ≤ j) then 4 else 0) - 3 +
  (if i = 4 ∨ j = 4 then 2 else 0)

def X : PairCoordinates 7 := fun p => (edge p.val.1 p.val.2 : ℝ) / 2

def score (a b c d : I) : ℤ :=
  let x := edge a b + edge c d
  let y := edge a c + edge b d
  let z := edge a d + edge b c
  min (x+y) (min (x+z) (y+z))

set_option maxHeartbeats 3000000 in
lemma table : ∀ a b c d : I, a < b → b < c → c < d →
    (¬ (25 : ℤ) ∣ D a b c d) ∧ score a b c d = if (5 : ℤ) ∣ D a b c d then -4 else 0 := by
  decide +kernel

lemma edgeVal {a b : I} (h : a < b) : pairValue X a b = (edge a b : ℝ) / 2 := by
  simp [pairValue, h, X]

lemma costEdge (a b c d : I) (ab : a < b) (bc : b < c) (cd : c < d) :
    cost (pairValue X a b + pairValue X c d) (pairValue X a c + pairValue X b d)
      (pairValue X a d + pairValue X b c) = (score a b c d : ℝ) / 4 := by
  rw [edgeVal ab, edgeVal cd, edgeVal (ab.trans bc), edgeVal (bc.trans cd),
    edgeVal (ab.trans (bc.trans cd)), edgeVal bc]
  simp only [cost, score, Int.cast_min, Int.cast_add, ← add_div,
    min_div_div_right (show (0:ℝ) ≤ 2 by norm_num)]
  ring

def A := B.map (Int.castRingHom K)

lemma minorA (s : SubsetIndex 4 7) :
    maximalMinor A s ≠ 0 ∧ dissimilarityMap 4 7 X s =
      negativeValuationCoordinate (val (maximalMinor A s)) := by
  let f := s.val.orderEmbOfFin s.property
  have E : maximalMinor A s = (D (f 0) (f 1) (f 2) (f 3) : K) := by
    rw [← detB f]
    exact ((Int.castRingHom K).map_det (B.submatrix id f)).symm
  have ab := f.strictMono (show (0:Fin 4) < 1 by decide)
  have bc := f.strictMono (show (1:Fin 4) < 2 by decide)
  have cd := f.strictMono (show (2:Fin 4) < 3 by decide)
  obtain ⟨h,t⟩ := table _ _ _ _ ab bc cd
  obtain ⟨n,e⟩ := evalVal _ h
  rw [E]
  refine ⟨n, ?_⟩
  unfold dissimilarityMap subtreeWeight
  rw [orderList s]
  simp only [List.ofFn_succ, List.ofFn_zero]
  change listMin ([f 0,f 1,f 2,f 3].permutations.map (cyclicTourHalfLength X)) = _
  rw [four, costEdge _ _ _ _ ab bc cd, t, e]
  split <;> norm_num

lemma realizable : InTropicalGrassmannian 4 7 (dissimilarityMap 4 7 X) := by
  refine ⟨K, inferInstance, inferInstance, inferInstance, val, A, ?_, minorA⟩
  let s : SubsetIndex 4 7 := ⟨{0,1,2,3}, by decide⟩
  let f := s.val.orderEmbOfFin s.property
  have u : IsUnit (A.submatrix id f) :=
    (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (minorA s).1)
  have r := A.rank_submatrix_le id f
  rw [rank_of_isUnit _ u, Fintype.card_fin] at r
  exact le_antisymm (by simpa using A.rank_le_card_height) r

def distW (w : MCoordinates 2 7) := pairValue (pairVectorOfSubsetVector w)

section
variable {F : Type} [Field F] (v : AddValuation F (WithTop ℝ))
  (M : Matrix (Fin 2) I F) (w : MCoordinates 2 7)

def wedge (i j : I) := M 0 i * M 1 j - M 0 j * M 1 i

lemma wedgeVal (H : ∀ s, maximalMinor M s ≠ 0 ∧
    w s = negativeValuationCoordinate (v (maximalMinor M s)))
    (i j : I) (h : i ≠ j) : v (wedge M i j) = ↑(-distW w i j) := by
  suffices aux : ∀ a b : I, a < b → v (wedge M a b) = ↑(-distW w a b) by
    rcases lt_or_gt_of_ne h with h|h
    · exact aux i j h
    · rw [show wedge M i j = -wedge M j i by unfold wedge; ring, v.map_neg, aux j i h]
      unfold distW
      rw [sym _ j i]
  intro a b hab
  let s : SubsetIndex 2 7 := ⟨{a,b}, Finset.card_pair hab.ne⟩
  have E : maximalMinor M s = wedge M a b := by
    have e : ![a,b] = ⇑(s.val.orderEmbOfFin s.property) := by
      apply Finset.orderEmbOfFin_unique
      · intro x
        fin_cases x <;> simp [s]
      · intro x y hxy
        fin_cases x <;> fin_cases y <;> first | exact hab | contradiction
    unfold maximalMinor
    rw [← e, det_fin_two]
    rfl
  obtain ⟨hn, hw⟩ := H s
  rw [E] at hn hw
  have e : distW w a b = w s := by simp [distW, pairValue, hab, pairVectorOfSubsetVector, s]
  rw [e, hw]
  have ne : v (wedge M a b) ≠ ⊤ := by
    intro ht
    have hh := v.map_mul (wedge M a b) (wedge M a b)⁻¹
    rw [mul_inv_cancel₀ hn, v.map_one, ht, top_add] at hh
    exact WithTop.coe_ne_top (a := (0:ℝ)) hh
  generalize v (wedge M a b) = z at *
  cases z <;> simp_all only [ne_eq, not_true_eq_false, negativeValuationCoordinate,
    WithTop.untopD_coe, neg_neg]

end

lemma contW (a b : I) : Continuous (fun w => distW w a b) := by
  unfold distW pairValue pairVectorOfSubsetVector
  split_ifs <;> fun_prop

lemma pl (w : MCoordinates 2 7) (hw : w ∈ tropicalGrassmannian 2 7)
    (a b c d : I) (h : [a,b,c,d].Nodup) :
    distW w a b + distW w c d ≤
    max (distW w a c + distW w b d) (distW w a d + distW w b c) := by
  refine closure_minimal (s := {w | InTropicalGrassmannian 2 7 w})
    (t := {w | distW w a b + distW w c d ≤
    max (distW w a c + distW w b d) (distW w a d + distW w b c)}) ?_
    (isClosed_le ((contW a b).add (contW c d))
      (((contW a c).add (contW b d)).max ((contW a d).add (contW b c)))) hw
  rintro u ⟨F, f, ac, ch, v, M, _, H⟩
  simp at h
  have P := v.map_add (wedge M a c * wedge M b d) (-(wedge M a d * wedge M b c))
  rw [show wedge M a c * wedge M b d + -(wedge M a d * wedge M b c) =
      wedge M a b * wedge M c d by unfold wedge; ring,
    v.map_neg, v.map_mul, v.map_mul, v.map_mul,
    wedgeVal v M u H a c (by tauto), wedgeVal v M u H b d (by tauto),
    wedgeVal v M u H a d (by tauto), wedgeVal v M u H b c (by tauto),
    wedgeVal v M u H a b (by tauto), wedgeVal v M u H c d (by tauto),
    ← WithTop.coe_add, ← WithTop.coe_add, ← WithTop.coe_add, ← WithTop.coe_min,
    WithTop.coe_le_coe] at P
  simp only [Set.mem_ofPred_eq]
  rcases min_le_iff.mp P with p|p
  · exact le_max_of_le_left (by linarith)
  · exact le_max_of_le_right (by linarith)

lemma reduceCost (x y z : ℝ) (h : x ≤ max y z) :
    cost x y z = (x + min y z) / 2 := by
  unfold cost
  grind

def crossTerm (a b c d : ℝ) := min (a+d) (c+b)

lemma crossLe (a b c d e f g h : ℝ) :
    min (crossTerm a b e f + crossTerm c d g h)
      (crossTerm a b g h + crossTerm c d e f) ≤
    crossTerm a b c d + crossTerm e f g h := by
  unfold crossTerm
  grind

def U (p q i j : I) := subtreeWeight X {p,q,i,j}

lemma getU (w : MCoordinates 2 7) (hw : w ∈ tropicalGrassmannian 2 7)
    (E : dissimilarityMap 4 7 (pairVectorOfSubsetVector w) = dissimilarityMap 4 7 X)
    (p q i j : I) (h : [p,q,i,j].Nodup) :
    U p q i j = (distW w p q + distW w i j +
      crossTerm (distW w p i) (distW w q i) (distW w p j) (distW w q j)) / 2 := by
  have hc : ({p,q,i,j} : Finset I).card = 4 := by
    simpa using List.toFinset_card_of_nodup h
  have e := congrFun E ⟨{p,q,i,j},hc⟩
  change subtreeWeight (pairVectorOfSubsetVector w) {p,q,i,j} = U p q i j at e
  rw [← e, calcFour _ _ _ _ _ h]
  exact reduceCost _ _ _ (pl w hw p q i j h)

lemma forceSplit (w : MCoordinates 2 7) (hw : w ∈ tropicalGrassmannian 2 7)
    (E : dissimilarityMap 4 7 (pairVectorOfSubsetVector w) = dissimilarityMap 4 7 X)
    (p q a b c d : I) (h : [p,q,a,b,c,d].Nodup)
    (H : U p q a b + U p q c d <
      min (U p q a c + U p q b d) (U p q a d + U p q b c)) :
    distW w a b + distW w c d < distW w a d + distW w b c := by
  simp at h
  have P := pl w hw a c b d (by simp; grind)
  unfold distW at P
  rw [sym _ c b] at P
  change distW w a c + distW w b d ≤
    max (distW w a b + distW w c d) (distW w a d + distW w b c) at P
  have u := getU w hw E p q
  rw [u a b (by simp; tauto), u c d (by simp; tauto),
      u a c (by simp; tauto), u b d (by simp; tauto),
      u a d (by simp; tauto), u b c (by simp; tauto)] at H
  have L := crossLe (distW w p a) (distW w q a) (distW w p b) (distW w q b)
    (distW w p c) (distW w q c) (distW w p d) (distW w q d)
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp H
  by_contra! hn
  rw [max_eq_left hn] at P
  rcases min_le_iff.mp L with l|l
  · linarith only [h₁,l,P]
  · linarith only [h₂,l,hn]

def testCost (p q i j : I) := cost (pairValue X p q + pairValue X i j)
    (pairValue X p i + pairValue X q j) (pairValue X p j + pairValue X q i)

lemma uCost (p q i j : I) (h : [p,q,i,j].Nodup) : U p q i j = testCost p q i j :=
  calcFour X p q i j h

set_option maxHeartbeats 1500000 in
lemma first :
    U 1 3 0 2 + U 1 3 4 5 < min (U 1 3 0 4 + U 1 3 2 5) (U 1 3 0 5 + U 1 3 2 4) := by
  simp (disch := decide) only [uCost]
  norm_num [testCost, cost, pairValue, X, edge, Fin.ext_iff, Fin.lt_def, Fin.le_def, min_def]

set_option maxHeartbeats 1500000 in
lemma second :
    U 1 6 0 5 + U 1 6 4 2 < min (U 1 6 0 4 + U 1 6 5 2) (U 1 6 0 2 + U 1 6 5 4) := by
  simp (disch := decide) only [uCost]
  norm_num [testCost, cost, pairValue, X, edge, Fin.ext_iff, Fin.lt_def, Fin.le_def, min_def]

end
end Grass

open Grass

theorem OMA.solution : type_of% @OMA.S_mo_127627.main := by
  intro E
  have H : dissimilarityMap 4 7 X ∈ dissimilarityImageOfTreeSpace 4 7 := by
    unfold DissimilarityGrassmannianEquality at E
    rw [E]
    exact ⟨subset_closure realizable, X, rfl⟩
  obtain ⟨_, ⟨w, hw, rfl⟩, e⟩ := H
  have h₁ := forceSplit w hw e 1 3 0 2 4 5 (by decide) Grass.first
  have h₂ := forceSplit w hw e 1 6 0 5 4 2 (by decide) Grass.second
  unfold distW at h₁ h₂
  rw [Grass.sym _ 4 2, Grass.sym _ 5 4] at h₂
  exact lt_asymm h₁ h₂
