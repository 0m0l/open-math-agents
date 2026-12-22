import OMAReductions.R_oeis_a072567_R1
import Mathlib

-- Credit: @Qwert-ly
-- The board counting and ProjectiveBoard foundation below are adapted
-- from the merged proofs/oeis-a072567.R1.H1.lean. The deletion and
-- deficit arguments build on the desk notes of @radiatus-generis.

namespace OMA.R_oeis_a072567_R1_H2_R1

open OMA.S_oeis_a072567

def H1 : Prop :=
  ∀ n : ℕ, 2 < n →
    (¬ ∃ p k h : ℕ, p.Prime ∧ 0 < k ∧ h ≤ 4 ∧ n = p^k*p^k+p^k+1-h) →
    (∃ p k : ℕ, p.Prime ∧ 0 < k ∧
      ((p^k < 16 ∧ n = p^k*p^k+p^k+1-5) ∨
       (p^k < 25 ∧ n = p^k*p^k+p^k+1-6) ∨
       (p = 2 ∧ p^k < 36 ∧ n = p^k*p^k+p^k+1-7))) →
    ∃ B : Matrix (Fin n) (Fin n) Bool, B.IsSymm ∧ rectangleFree B ∧
      ∀ A : Matrix (Fin n) (Fin n) Bool, rectangleFree A → numberOfOnes A ≤ numberOfOnes B

def H2 : Prop :=
  ∀ n : ℕ, 2 < n →
    (¬ ∃ p k h : ℕ, p.Prime ∧ 0 < k ∧ (h ≤ 6 ∨ (p = 2 ∧ h = 7)) ∧ n = p^k*p^k+p^k+1-h) →
    ∃ B : Matrix (Fin n) (Fin n) Bool, B.IsSymm ∧ rectangleFree B ∧
      ∀ A : Matrix (Fin n) (Fin n) Bool, rectangleFree A → numberOfOnes A ≤ numberOfOnes B

section Helpers

private def optimalAt (n : ℕ) : Prop :=
  ∃ B : Matrix (Fin n) (Fin n) Bool, B.IsSymm ∧ rectangleFree B ∧
    ∀ A : Matrix (Fin n) (Fin n) Bool, rectangleFree A → numberOfOnes A ≤ numberOfOnes B

private theorem oneBoard : optimalAt 1 := by
  let B : Matrix (Fin 1) (Fin 1) Bool := fun _ _ => true
  refine ⟨B, by apply Matrix.IsSymm.ext; intros; rfl, ?_, ?_⟩
  · intro i j _ _ hij
    exact (hij (Subsingleton.elim _ _)).elim
  · intro A _
    unfold numberOfOnes
    apply Finset.card_le_card
    intro p _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩

private theorem twoBoard : optimalAt 2 := by
  let B : Matrix (Fin 2) (Fin 2) Bool := fun i j => decide (i = 0 ∨ j = 0)
  refine ⟨B, ?_, ?_, ?_⟩
  · apply Matrix.IsSymm.ext
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  · unfold rectangleFree B
    decide
  · intro A hA
    have hb : numberOfOnes B = 3 := by unfold B numberOfOnes; decide
    rw [hb]
    let S := Finset.univ.filter fun p : Fin 2 × Fin 2 => A p.1 p.2 = true
    change S.card ≤ 3
    by_contra! h
    have he : S = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      (by simp; omega)
    have ht (i j : Fin 2) : A i j = true := by
      have hm : (i,j) ∈ S := by rw [he]; exact Finset.mem_univ _
      exact (Finset.mem_filter.mp hm).2
    exact hA 0 1 0 1 (by decide) (by decide) ⟨ht _ _,ht _ _,ht _ _,ht _ _⟩

namespace RectFreeCounting

private def rowNeighbors {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool) (i : Fin n) :
    Finset (Fin n) := Finset.univ.filter fun j => A i j = true

private def rowDegree {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool) (i : Fin n) :
    ℕ := (rowNeighbors A i).card

private theorem sum_rowDegree {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool) :
    ∑ i, rowDegree A i = numberOfOnes A := by
  classical
  simp only [rowDegree, rowNeighbors, numberOfOnes, Finset.card_eq_sum_ones,
    Finset.sum_filter, Fintype.sum_prod_type]

private def rectangleFreeRect {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) : Prop :=
  ∀ i i' j j', i ≠ i' → j ≠ j' →
    ¬ (A i j = true ∧ A i j' = true ∧ A i' j = true ∧ A i' j' = true)

private def colNeighbors {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) (s : Finset (Fin m))
    (j : Fin n) : Finset (Fin m) := s.filter fun i => A i j = true

private def colDegree {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) (s : Finset (Fin m))
    (j : Fin n) : ℕ := (colNeighbors A s j).card

private theorem selected_pair_bound {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool)
    (hA : rectangleFreeRect A) (s : Finset (Fin m)) :
    (∑ j, colDegree A s j * (colDegree A s j - 1)) ≤ s.card * (s.card - 1) := by
  classical
  have hd : (↑(Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint
      (fun j => (colNeighbors A s j).offDiag) := by
    intro j _ j' _ hne
    change Disjoint (colNeighbors A s j).offDiag (colNeighbors A s j').offDiag
    rw [Finset.disjoint_left]
    intro p hp hp'
    obtain ⟨h1, h2, h3⟩ := Finset.mem_offDiag.mp hp
    obtain ⟨h4, h5, _⟩ := Finset.mem_offDiag.mp hp'
    simp only [colNeighbors, Finset.mem_filter] at h1 h2 h4 h5
    exact hA p.1 p.2 j j' h3 hne ⟨h1.2,h4.2,h2.2,h5.2⟩
  have hs : Finset.univ.biUnion (fun j => (colNeighbors A s j).offDiag) ⊆
      s.offDiag := by
    intro p hp
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hp
    exact Finset.offDiag_mono (Finset.filter_subset _ _) hj
  calc
    (∑ j, colDegree A s j * (colDegree A s j - 1)) =
        ∑ j, ((colNeighbors A s j).offDiag).card := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.offDiag_card]
      unfold colDegree
      rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    _ = (Finset.univ.biUnion fun j => (colNeighbors A s j).offDiag).card :=
      (Finset.card_biUnion hd).symm
    _ ≤ s.offDiag.card := Finset.card_le_card hs
    _ = s.card * (s.card - 1) := by simp [Finset.offDiag_card, Nat.mul_sub_left_distrib]

private def rowIndicator {n : ℕ} (B : Matrix (Fin n) (Fin n) Bool) (i j : Fin n) : ℕ :=
  if B i j = true then 1 else 0

private theorem rowDegree_eq_indicator {n : ℕ} (B : Matrix (Fin n) (Fin n) Bool) (i : Fin n) :
    rowDegree B i = ∑ j, rowIndicator B i j := by
  simp only [rowDegree, rowNeighbors, Finset.card_eq_sum_ones, Finset.sum_filter, rowIndicator]

end RectFreeCounting

namespace RectangleResearch

open RectFreeCounting
open Finset

private def w {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool) (i j : Fin n) : ℤ :=
  if A i j = true then 1 else 0

private def d {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool) (i : Fin n) : ℤ :=
  (rowDegree A i : ℤ)

private def a {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool) (H : Finset (Fin n)) (j : Fin n) : ℤ :=
  (colDegree A H j : ℤ)

private def c {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool) (j : Fin n) : ℤ :=
  a A univ j

private def E {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool) : ℤ :=
  (numberOfOnes A : ℤ)

private theorem d_sum {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool) (i : Fin n) :
    d A i = ∑ j, w A i j := by
  unfold d
  rw [rowDegree_eq_indicator, Nat.cast_sum]
  apply sum_congr rfl
  intro j _
  by_cases h : A i j = true <;> simp [rowIndicator, w, h]

private theorem a_sum {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool) (H : Finset (Fin n)) (j : Fin n) :
    a A H j = ∑ i ∈ H, w A i j := by
  unfold a colDegree colNeighbors
  rw [card_eq_sum_ones, Nat.cast_sum, sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases h : A i j = true <;> simp [w, h]

private theorem c_sum {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool) (j : Fin n) :
    c A j = ∑ i, w A i j := a_sum A univ j

private theorem E_rows {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool) :
    ∑ i, d A i = E A := by
  unfold d E
  rw [← Nat.cast_sum, sum_rowDegree]

private theorem E_cols {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool) :
    ∑ j, c A j = E A := by
  rw [← E_rows]
  simp_rw [c_sum, d_sum]
  exact sum_comm

private theorem selected_sum {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool) (H : Finset (Fin n)) :
    ∑ j, a A H j = ∑ i ∈ H, d A i := by
  simp_rw [a_sum,d_sum]
  exact sum_comm

private theorem transpose_free {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool) (hA : rectangleFree A) :
    rectangleFree A.transpose := by
  intro i i' j j' hi hj hr
  exact hA j j' i i' hj hi ⟨hr.1, hr.2.2.1, hr.2.1, hr.2.2.2⟩

private theorem transpose_d {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool) (i : Fin n) :
    d A.transpose i = c A i := by
  rw [d_sum, c_sum]
  rfl

private theorem transpose_c {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool) (i : Fin n) :
    c A.transpose i = d A i := by
  rw [c_sum, d_sum]
  rfl

private theorem transpose_E {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool) :
    E A.transpose = E A := by
  rw [← E_rows A.transpose, ← E_cols A]
  simp_rw [transpose_d]

private theorem int_pair_bound {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool)
    (hA : rectangleFree A) (H : Finset (Fin n)) :
    ∑ j, a A H j * (a A H j - 1) ≤ (H.card : ℤ) * ((H.card : ℤ) - 1) := by
  have hposcast (k : ℕ) : ((k*(k-1) : ℕ):ℤ) = (k:ℤ)*((k:ℤ)-1) := by
    by_cases hk : k = 0
    · simp [hk]
    · rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have hb := Int.ofNat_le.mpr (selected_pair_bound A hA H)
  rw [Nat.cast_sum, hposcast] at hb
  simp_rw [hposcast] at hb
  exact hb

private theorem localNat {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool) (hA : rectangleFree A)
    (i : Fin n) :
    ∑ j ∈ rowNeighbors A i, (colDegree A univ j - 1) ≤ n - 1 := by
  classical
  let S := rowNeighbors A i
  let T (j : Fin n) := (colNeighbors A univ j).erase i
  have hd : (↑S : Set (Fin n)).PairwiseDisjoint T := by
    intro j hj j' hj' hne
    change Disjoint (T j) (T j')
    rw [disjoint_left]
    intro k hk hk'
    have hjA : A i j = true := (mem_filter.mp hj).2
    have hj'A : A i j' = true := (mem_filter.mp hj').2
    have hkA : A k j = true := (mem_filter.mp (mem_erase.mp hk).2).2
    have hk'A : A k j' = true := (mem_filter.mp (mem_erase.mp hk').2).2
    exact hA i k j j' (Ne.symm (mem_erase.mp hk).1) hne ⟨hjA,hj'A,hkA,hk'A⟩
  have hsub : S.biUnion T ⊆ (univ : Finset (Fin n)).erase i := by
    intro k hk
    obtain ⟨j,_,hm⟩ := mem_biUnion.mp hk
    exact mem_erase.mpr ⟨(mem_erase.mp hm).1, mem_univ _⟩
  have hcard (j : Fin n) (hj : j ∈ S) : (T j).card = colDegree A univ j - 1 := by
    apply card_erase_of_mem
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩
  calc
    ∑ j ∈ rowNeighbors A i, (colDegree A univ j - 1) = ∑ j ∈ S, (T j).card := by
      apply sum_congr rfl
      intro j hj
      exact (hcard j hj).symm
    _ = (S.biUnion T).card := (card_biUnion hd).symm
    _ ≤ ((univ : Finset (Fin n)).erase i).card := card_le_card hsub
    _ = n-1 := by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]

private theorem local_int {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool) (hA : rectangleFree A)
    (i : Fin n) :
    ∑ j, w A i j * (c A j - 1) ≤ (n : ℤ) - 1 := by
  classical
  have hn : 1 ≤ n := by have := i.isLt; omega
  have hb := Int.ofNat_le.mpr (localNat A hA i)
  rw [Nat.cast_sum, Nat.cast_sub hn, Nat.cast_one] at hb
  have hc (j : Fin n) (hj : j ∈ rowNeighbors A i) :
      ((colDegree A univ j - 1 : ℕ):ℤ) = c A j - 1 := by
    have hmem : i ∈ colNeighbors A univ j := mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩
    have hp : 1 ≤ colDegree A univ j := card_pos.mpr ⟨i,hmem⟩
    rw [Nat.cast_sub hp, Nat.cast_one]
    rfl
  rw [show (∑ j ∈ rowNeighbors A i, ((colDegree A univ j - 1 : ℕ):ℤ)) =
      ∑ j ∈ rowNeighbors A i, (c A j - 1) from sum_congr rfl hc] at hb
  unfold rowNeighbors at hb
  rw [sum_filter] at hb
  convert hb using 1
  apply sum_congr rfl
  intro j _
  by_cases h : A i j = true <;> simp [w,h]

private theorem weighted_bound {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool)
    (hA : rectangleFree A) (H : Finset (Fin n)) (q : ℤ) :
    q * (∑ i ∈ H, d A i) - (H.card : ℤ)*((n:ℤ)-1) ≤
      ∑ j, a A H j * (q+1-c A j) := by
  have hsum : ∑ i ∈ H, ∑ j, w A i j * (c A j - 1) ≤
      ∑ _i ∈ H, ((n:ℤ)-1) := sum_le_sum fun i _ => local_int A hA i
  rw [sum_const, nsmul_eq_mul, sum_comm (s := H)] at hsum
  simp_rw [← sum_mul, ← a_sum] at hsum
  have hid : (∑ j, a A H j * (q+1-c A j)) =
      q*(∑ i ∈ H, d A i) - ∑ j, a A H j*(c A j-1) := by
    rw [← selected_sum A H, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    ring
  rw [hid]
  linarith

private theorem top_set {α : Type*} [Fintype α] (f : α → ℤ) (m : ℕ)
    (hm : m ≤ Fintype.card α) :
    ∃ H : Finset α, H.card = m ∧ ∀ i ∈ H, ∀ j ∉ H, f j ≤ f i := by
  classical
  obtain ⟨U, hsub, hcard⟩ := exists_subset_card_eq (s := (univ : Finset α))
    (by simpa using hm)
  have hne : ((univ : Finset α).powersetCard m).Nonempty :=
    ⟨U, mem_powersetCard.mpr ⟨hsub,hcard⟩⟩
  obtain ⟨H, hH, hmax⟩ := exists_max_image _ (fun S => ∑ i ∈ S, f i) hne
  have hc := (mem_powersetCard.mp hH).2
  refine ⟨H,hc,?_⟩
  intro i hi j hj
  let H' := insert j (H.erase i)
  have hnot : j ∉ H.erase i := fun h => hj (mem_of_mem_erase h)
  have hc' : H'.card = m := by
    rw [show H' = insert j (H.erase i) from rfl, card_insert_of_notMem hnot,
      card_erase_of_mem hi, hc]
    have := card_pos.mpr ⟨i,hi⟩
    omega
  have hb := hmax H' (mem_powersetCard.mpr ⟨subset_univ _, hc'⟩)
  change (∑ k ∈ insert j (H.erase i), f k) ≤ ∑ k ∈ H, f k at hb
  rw [sum_insert hnot] at hb
  have he := sum_erase_add H f hi
  omega

private theorem int_mul_pred_nonneg (z : ℤ) : 0 ≤ z*(z-1) := by
  by_cases h : 0 < z
  · exact mul_nonneg (by omega) (by omega)
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

private theorem deviation_bound {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool)
    (hA : rectangleFree A) (H : Finset (Fin n)) (r : ℤ) :
    2*r*(∑ i ∈ H, d A i) - (n:ℤ)*r*(r+1) +
      ∑ j, (a A H j-r)*(a A H j-r-1) ≤ (H.card:ℤ)*((H.card:ℤ)-1) := by
  have he : (∑ j, a A H j*(a A H j-1)) =
      2*r*(∑ i ∈ H, d A i) - (n:ℤ)*r*(r+1) +
      ∑ j, (a A H j-r)*(a A H j-r-1) := by
    rw [← selected_sum A H, mul_sum]
    have hconst : (n:ℤ)*r*(r+1) =
        ∑ _j : Fin n, r*(r+1) := by simp [nsmul_eq_mul]; ring
    rw [hconst, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    ring
  rw [← he]
  exact int_pair_bound A hA H

private theorem compl_card {α : Type*} [Fintype α] [DecidableEq α] (H : Finset α) :
    (((univ : Finset α) \ H).card : ℤ) = (Fintype.card α : ℤ) - (H.card : ℤ) := by
  rw [card_sdiff_of_subset (subset_univ _), card_univ,
    Nat.cast_sub (card_le_univ _)]

private theorem compl_card_fin {n : ℕ} (H : Finset (Fin n)) :
    (((univ : Finset (Fin n)) \ H).card : ℤ) = (n : ℤ) - H.card := by
  simpa using compl_card H

private def deficit {α : Type*} [Fintype α] (f : α → ℤ) (q : ℤ) : ℤ :=
  ∑ i,max (q-f i) 0

end RectangleResearch

namespace ProjectiveBoard

private abbrev Pt (K : Type*) := Sum (K × K) (Option K)

private def x {K : Type*} [Zero K] [One K] : Pt K → K
  | .inl _ => 1
  | .inr _ => 0

private def y {K : Type*} [Zero K] [One K] : Pt K → K
  | .inl p => p.1
  | .inr (some _) => 1
  | .inr none => 0

private def z {K : Type*} [Zero K] [One K] : Pt K → K
  | .inl p => p.2
  | .inr (some t) => t
  | .inr none => 1

private def dot {K : Type*} [Field K] (u v : Pt K) : K :=
  x u * x v + y u * y v + z u * z v

private theorem eq_of_minors {K : Type*} [Field K] (u v : Pt K)
    (hxy : x u * y v - y u * x v = 0)
    (hxz : x u * z v - z u * x v = 0)
    (hyz : y u * z v - z u * y v = 0) : u = v := by
  rcases u with ⟨a,b⟩ | (_ | a)
  all_goals rcases v with ⟨c,d⟩ | (_ | c)
  all_goals simp [x,y,z] at hxy hxz hyz ⊢
  all_goals try contradiction
  all_goals try constructor
  all_goals try first | exact (sub_eq_zero.mp hxy).symm | exact (sub_eq_zero.mp hxz).symm | exact (sub_eq_zero.mp hyz).symm

private theorem annihilate_minors {K : Type*} [Field K]
    (a b c d e f r s t R S T : K)
    (h1 : a*r+b*s+c*t = 0) (h2 : d*r+e*s+f*t = 0)
    (h3 : a*R+b*S+c*T = 0) (h4 : d*R+e*S+f*T = 0)
    (hD : a*e-b*d ≠ 0) :
    r*S-s*R = 0 ∧ r*T-t*R = 0 ∧ s*T-t*S = 0 := by
  have hRT : (a*e-b*d)*(r*T-t*R) = 0 := by
    linear_combination e*T*h1 - b*T*h2 - e*t*h3 + b*t*h4
  have hST : (a*e-b*d)*(s*T-t*S) = 0 := by
    linear_combination a*T*h2 - d*T*h1 - a*t*h4 + d*t*h3
  have hRS : (a*e-b*d)*(r*S-s*R) = 0 := by
    have H : (a*e-b*d)*(r*S-s*R) = (b*f-c*e)*(t*S-s*T) := by
      linear_combination e*S*h1 - b*S*h2 - e*s*h3 + b*s*h4
    have hs : s*T-t*S = 0 := (mul_eq_zero.mp hST).resolve_left hD
    have hrev : t*S-s*T = 0 := by linear_combination -hs
    rw [H, hrev, mul_zero]
  exact ⟨(mul_eq_zero.mp hRS).resolve_left hD,
    (mul_eq_zero.mp hRT).resolve_left hD, (mul_eq_zero.mp hST).resolve_left hD⟩

private theorem unique_common_neighbor {K : Type*} [Field K] (u v w z' : Pt K)
    (huv : u ≠ v) (h1 : dot u w = 0) (h2 : dot v w = 0)
    (h3 : dot u z' = 0) (h4 : dot v z' = 0) : w = z' := by
  unfold dot at h1 h2 h3 h4
  by_cases hxy : x u * y v - y u * x v = 0
  · by_cases hxz : x u * z v - z u * x v = 0
    · have hyz : y u * z v - z u * y v ≠ 0 :=
        fun h => huv (eq_of_minors u v hxy hxz h)
      have h := annihilate_minors (y u) (z u) (x u) (y v) (z v) (x v)
        (y w) (z w) (x w) (y z') (z z') (x z')
        (by linear_combination h1) (by linear_combination h2)
        (by linear_combination h3) (by linear_combination h4) hyz
      exact eq_of_minors w z' (by linear_combination -h.2.1)
        (by linear_combination -h.2.2) h.1
    · have h := annihilate_minors (x u) (z u) (y u) (x v) (z v) (y v)
        (x w) (z w) (y w) (x z') (z z') (y z')
        (by linear_combination h1) (by linear_combination h2)
        (by linear_combination h3) (by linear_combination h4) hxz
      exact eq_of_minors w z' h.2.1 h.1 (by linear_combination -h.2.2)
  · have h := annihilate_minors (x u) (y u) (z u) (x v) (y v) (z v)
      (x w) (y w) (z w) (x z') (y z') (z z') h1 h2 h3 h4 hxy
    exact eq_of_minors w z' h.1 h.2.1 h.2.2


variable {K : Type*} [Field K] [Fintype K]
private theorem card_param {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (p : β → Prop) [DecidablePred p] (f : α → β) (hinj : Function.Injective f)
    (h : ∀ b : β, p b ↔ ∃ a : α, f a = b) :
    (Finset.univ.filter p).card = Fintype.card α := by
  have hh : Finset.univ.filter p = Finset.univ.image f := by
    ext b
    simp [h]
  rw [hh, Finset.card_image_of_injective _ hinj, Finset.card_univ]

private theorem linear_eq_iff {a b c : K} (hc : c ≠ 0) :
    a + c * b = 0 ↔ b = -a / c := by
  rw [eq_div_iff hc, mul_comm b c]
  constructor
  · intro h
    calc
      c * b = (a + c * b) - a := by rw [add_comm a, add_sub_cancel_right]
      _ = -a := by rw [h]; simp
  · intro h
    rw [h, add_neg_cancel]

set_option maxHeartbeats 1000000 in
private theorem card_projective_line [DecidableEq K] (A B C : K)
    (h : A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0) :
    (Finset.univ.filter fun v : Pt K => A * x v + B * y v + C * z v = 0).card =
      Fintype.card K + 1 := by
  classical
  by_cases hC : C = 0
  · by_cases hB : B = 0
    · have hA : A ≠ 0 := by
        rcases h with hA | hB' | hC'
        · exact hA
        · exact False.elim (hB' hB)
        · exact False.elim (hC' hC)
      let f : Option K → Pt K := Sum.inr
      have hi : Function.Injective f := by
        intro a b hab
        exact Sum.inr.inj hab
      rw [← Fintype.card_option]
      apply card_param _ f hi
      intro v
      cases v with
      | inl p => simp [x, y, hA, hB, hC, f]
      | inr o => simp [x, hB, hC, f]
    · let f : Option K → Pt K
        | some t => .inl (-A / B, t)
        | none => .inr none
      have hi : Function.Injective f := by
        intro a b hab
        cases a <;> cases b <;> simpa [f] using hab
      rw [← Fintype.card_option]
      apply card_param _ f hi
      intro v
      cases v with
      | inl p =>
          rcases p with ⟨s, t⟩
          simp only [x, y, z, mul_one, hC, zero_mul, add_zero, linear_eq_iff hB]
          constructor
          · intro hs
            exact ⟨some t, by simp [f, hs]⟩
          · rintro ⟨o, ho⟩
            cases o <;> simp [f] at ho
            exact ho.1.symm
      | inr o =>
          cases o with
          | none =>
              constructor
              · intro _
                exact ⟨none, rfl⟩
              · intro _
                simp [x, y, z, hC]
          | some t =>
              simp [x, y, z, hB, hC]
              intro o
              cases o <;> simp [f]
  · let f : Option K → Pt K
      | some t => .inl (t, -(A + B * t) / C)
      | none => .inr (some (-B / C))
    have hi : Function.Injective f := by
      intro a b hab
      cases a <;> cases b <;> simp [f] at hab ⊢
      first | exact hab.1 | exact hab
    rw [← Fintype.card_option]
    apply card_param _ f hi
    intro v
    cases v with
    | inl p =>
        rcases p with ⟨s, t⟩
        simp only [x, y, z, mul_one, linear_eq_iff hC]
        constructor
        · intro ht
          exact ⟨some s, by simp [f, ht]⟩
        · rintro ⟨o, ho⟩
          cases o <;> simp [f] at ho
          rcases ho with ⟨rfl, ht⟩
          simpa using ht.symm
    | inr o =>
        cases o with
        | none =>
            simp [x, y, z, hC]
            intro o
            cases o <;> simp [f]
        | some t =>
            simp only [x, y, z, mul_zero, mul_one, zero_add, linear_eq_iff hC]
            constructor
            · intro ht
              exact ⟨none, by simp [f, ht]⟩
            · rintro ⟨o, ho⟩
              cases o <;> simp [f] at ho
              exact ho.symm

private theorem card_neighbors [DecidableEq K] (u : Pt K) :
    (Finset.univ.filter fun v : Pt K => dot u v = 0).card = Fintype.card K + 1 := by
  apply card_projective_line
  cases u with
  | inl p => simp [x]
  | inr o => cases o <;> simp [x, y, z]


end ProjectiveBoard


namespace ProjectiveBoard
open RectFreeCounting

private def dotNeg {K : Type*} [Field K] (u v : Pt K) : K :=
  x u * x v - y u * y v + z u * z v

private def flipY {K : Type*} [Field K] : Pt K → Pt K
  | .inl (a,b) => .inl (-a,b)
  | .inr (some t) => .inr (some (-t))
  | .inr none => .inr none

private theorem flipY_inj {K : Type*} [Field K] : Function.Injective (flipY (K := K)) := by
  have hinv (u : Pt K) : flipY (flipY u) = u := by
    rcases u with ⟨a,b⟩ | (_ | a) <;> simp [flipY]
  intro a b h
  rw [← hinv a, ← hinv b, h]

private theorem signed_zero {K : Type*} [Field K] (u v : Pt K) :
    dotNeg u v = 0 ↔ dot (flipY u) v = 0 := by
  rcases u with ⟨a,b⟩ | (_ | a)
  · simp [dotNeg, dot, flipY, x,y,z, neg_mul, sub_eq_add_neg]
  · simp [dotNeg, dot, flipY, x,y,z]
  · simp only [dotNeg,dot,flipY,x,y,z,zero_mul,one_mul,zero_add,zero_sub,neg_mul]
    constructor <;> intro h <;> linear_combination -h

private theorem signed_symm {K : Type*} [Field K] (u v : Pt K) : dotNeg u v = dotNeg v u := by
  unfold dotNeg
  ring


open RectangleResearch Finset

private noncomputable def si {K : Type*} [Field K] (u v : Pt K) : ℤ := by
  classical
  exact if dotNeg u v=0 then 1 else 0

private theorem si_symm {K : Type*} [Field K] (u v : Pt K) : si u v = si v u := by
  unfold si
  rw [signed_symm u v]

private theorem si_row_sum {K : Type*} [Field K] [Fintype K] (u : Pt K) :
    (∑ v,si u v) = (Fintype.card K:ℤ)+1 := by
  classical
  have h : (univ.filter fun v : Pt K => dotNeg u v = 0) =
      univ.filter (fun v : Pt K => dot (flipY u) v = 0) := by
    ext v
    simp [signed_zero]
  have hcount : (univ.filter fun v : Pt K => dotNeg u v = 0).card = Fintype.card K+1 := by
    rw [h]
    exact card_neighbors (flipY u)
  have hc := congrArg (fun x : ℕ => (x:ℤ)) hcount
  rw [card_eq_sum_ones,Nat.cast_sum,Nat.cast_add,Nat.cast_one,sum_filter] at hc
  convert hc using 1
  apply sum_congr rfl
  intro v _
  by_cases ht : dotNeg u v=0 <;> simp [si,ht]

private theorem principal_count {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → α → ℤ) (h : ∀ i j,f i j=f j i) (r : ℤ)
    (hreg : ∀ i,∑ j,f i j=r)
    (D : Finset α) :
    (∑ i ∈ univ \ D,∑ j ∈ univ \ D,f i j) =
      (Fintype.card α:ℤ)*r-2*(D.card:ℤ)*r+(∑ i ∈ D,∑ j ∈ D,f i j) := by
  let S := (univ : Finset α) \ D
  have h1 : (∑ i ∈ S,∑ j ∈ S,f i j)+(∑ i ∈ S,∑ j ∈ D,f i j) =
      (∑ i ∈ S,∑ j,f i j) := by
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    exact sum_sdiff (subset_univ _) (f := f i)
  have h2 : (∑ i ∈ D,∑ j ∈ S,f i j)+(∑ i ∈ D,∑ j ∈ D,f i j) =
      (∑ i ∈ D,∑ j,f i j) := by
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    exact sum_sdiff (subset_univ _) (f := f i)
  have hs : (∑ i ∈ S,∑ j ∈ D,f i j)=(∑ i ∈ D,∑ j ∈ S,f i j) := by
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    exact h j i
  simp_rw [hreg,sum_const,nsmul_eq_mul] at h1 h2
  have hc : (S.card:ℤ) = (Fintype.card α:ℤ)-(D.card:ℤ) := compl_card D
  change (∑ i ∈ S,∑ j ∈ S,f i j)=_
  rw [hc] at h1
  linarith

private theorem principal_projective {K : Type*} [Field K] [Fintype K]
    (D : Finset (Pt K)) (n : ℕ)
    (hn : n=Fintype.card K*Fintype.card K+Fintype.card K+1-D.card) :
    ∃ B : Matrix (Fin n) (Fin n) Bool, B.IsSymm ∧ rectangleFree B ∧
      E B =
      ((Fintype.card K:ℤ)*(Fintype.card K:ℤ)+(Fintype.card K:ℤ)+1)*
        ((Fintype.card K:ℤ)+1) -
        2*(D.card:ℤ)*((Fintype.card K:ℤ)+1) + ∑ i ∈ D,∑ j ∈ D,si i j := by
  classical
  let S := (univ : Finset (Pt K)) \ D
  have hP : Fintype.card (Pt K) = Fintype.card K*Fintype.card K+Fintype.card K+1 := by
    simp [Pt,add_assoc]
  have hc : Fintype.card ↥S = n := by
    rw [Fintype.card_coe]
    unfold S
    rw [card_sdiff_of_subset (subset_univ _),card_univ,hP,hn]
  let e : Fin n ≃ ↥S := (Fintype.equivFinOfCardEq hc).symm
  let B : Matrix (Fin n) (Fin n) Bool := fun i j => decide (dotNeg (e i).val (e j).val=0)
  refine ⟨B,?_,?_,?_⟩
  · apply Matrix.IsSymm.ext
    intro i j
    change decide (dotNeg (e j).val (e i).val=0)=decide (dotNeg (e i).val (e j).val=0)
    rw [signed_symm (e j).val (e i).val]
  · intro i i' j j' hii hjj hr
    have heinj : Function.Injective (fun i => (e i).val) :=
      fun _ _ he => e.injective (Subtype.ext he)
    have hp : flipY (e i).val ≠ flipY (e i').val :=
      fun h => hii (heinj (flipY_inj h))
    have hw := unique_common_neighbor (flipY (e i).val) (flipY (e i').val)
        (e j).val (e j').val hp
        ((signed_zero _ _).mp (of_decide_eq_true hr.1))
        ((signed_zero _ _).mp (of_decide_eq_true hr.2.2.1))
        ((signed_zero _ _).mp (of_decide_eq_true hr.2.1))
        ((signed_zero _ _).mp (of_decide_eq_true hr.2.2.2))
    exact hjj (heinj hw)
  · rw [←E_rows B]
    simp_rw [d_sum]
    have heq (i j : Fin n) : w B i j = si (e i).val (e j).val := by
      unfold w si
      change (if decide (dotNeg (e i).val (e j).val=0)=true then (1:ℤ) else 0) = _
      simp
    simp_rw [heq]
    have hi (u : ↥S) : (∑ j : Fin n,si u.val (e j).val)=∑ j ∈ S,si u.val j := by
      rw [Equiv.sum_comp e (fun v : ↥S => si u.val v.val),sum_coe_sort]
    simp_rw [hi]
    rw [Equiv.sum_comp e (fun u : ↥S => ∑ j ∈ S,si u.val j),sum_coe_sort S (fun i => ∑ j ∈ S,si i j)]
    have hcount := principal_count (fun u v : Pt K => si u v)
      si_symm ((Fintype.card K:ℤ)+1) si_row_sum D
    rw [hP] at hcount
    push_cast at hcount
    exact hcount

end ProjectiveBoard

namespace RectangleResearch
open RectFreeCounting Finset

private theorem local_deficit_neighbor {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool)
    (hA : rectangleFree A) (q : ℤ) (i : Fin n) :
    d A i*(q-1)-(∑ j,w A i j*max (q-c A j) 0)≤(n:ℤ)-1 := by
  have hpoint (j : Fin n) :
      w A i j*(q-1)-w A i j*max (q-c A j) 0≤w A i j*(c A j-1) := by
    have hm := le_max_left (q-c A j) 0
    by_cases hj : A i j=true
    · simp [w,hj]
      linarith
    · simp [w,hj]
  have h := sum_le_sum (fun j (_ : j∈(univ : Finset (Fin n))) => hpoint j)
  rw [sum_sub_distrib,←sum_mul,←d_sum] at h
  exact h.trans (local_int A hA i)

private theorem local_deficit_total {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool)
    (hA : rectangleFree A) (q : ℤ) (i : Fin n) :
    d A i*(q-1)-deficit (c A) q≤(n:ℤ)-1 := by
  have hp : (∑ j,w A i j*max (q-c A j) 0)≤deficit (c A) q := by
    unfold deficit
    apply sum_le_sum
    intro j _
    by_cases hj : A i j=true <;> simp [w,hj]
  linarith [local_deficit_neighbor A hA q i]

private theorem large_count_deficit {n : ℕ} {q h : ℤ} (hq : 1≤q)
    (hn : (n:ℤ)=q*q+q+1-h)
    (A : Matrix (Fin n) (Fin n) Bool) (hA : rectangleFree A) :
    (h-2)*((univ.filter fun i => q+1<d A i).card:ℤ)≤(q-1)*deficit (c A) q := by
  classical
  let L := (univ : Finset (Fin n)).filter fun i => q+1<d A i
  let δ (j : Fin n) := max (q-c A j) 0
  have hδ (j : Fin n) : 0≤δ j := le_max_right _ _
  have hlocal (i : Fin n) (hi : i∈L) : h-2≤∑ j,w A i j*δ j := by
    have hd : q+2≤d A i := by have := (mem_filter.mp hi).2; omega
    have hp := mul_le_mul_of_nonneg_right hd (show 0≤q-1 by omega)
    have h := local_deficit_neighbor A hA q i
    change d A i*(q-1)-(∑ j,w A i j*δ j)≤(n:ℤ)-1 at h
    rw [hn] at h
    have heq : (q+2)*(q-1)=q*q+q-2 := by ring
    linarith
  have hlo : (h-2)*(L.card:ℤ)≤∑ i∈L,∑ j,w A i j*δ j := by
    calc
      _=∑ _i∈L,(h-2) := by rw [sum_const,nsmul_eq_mul]; ring
      _≤_ := sum_le_sum hlocal
  rw [sum_comm (s:=L)] at hlo
  simp_rw [←sum_mul,←a_sum] at hlo
  have hsub (j : Fin n) : a A L j≤c A j := by
    rw [a_sum,c_sum]
    apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
    intro i _ _
    by_cases h : A i j=true <;> simp [w,h]
  have hup : (∑ j,a A L j*δ j)≤(q-1)*deficit (c A) q := by
    unfold deficit
    rw [mul_sum]
    apply sum_le_sum
    intro j _
    by_cases hz : q≤c A j
    · have he : δ j=0 := max_eq_right (by omega)
      change a A L j*δ j≤(q-1)*δ j
      rw [he]
      simp
    · have hmin : c A j≤q-1 := by omega
      exact mul_le_mul_of_nonneg_right ((hsub j).trans hmin) (hδ j)
  exact hlo.trans hup

private theorem large_degree_cap {n : ℕ} {q h : ℤ}
    (hq : 4≤q) (hn : (n:ℤ)=q*q+q+1-h)
    (A : Matrix (Fin n) (Fin n) Bool) (hA : rectangleFree A)
    (hD : deficit (c A) q<q+h-3) :
    ∀ i,d A i≤q+2 := by
  intro i
  by_contra! hbad
  have hb := local_deficit_total A hA q i
  have hp := mul_le_mul_of_nonneg_right (show q+3≤d A i by omega) (show 0≤q-1 by omega)
  rw [hn] at hb
  have he : (q+3)*(q-1)=q*q+2*q-3 := by ring
  linarith

private theorem deficit_transpose {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool) (q : ℤ) :
    deficit (d A.transpose) q=deficit (c A) q := by
  unfold deficit
  simp_rw [transpose_d]

private theorem deficit_transpose_col {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool) (q : ℤ) :
    deficit (c A.transpose) q=deficit (d A) q := by
  unfold deficit
  simp_rw [transpose_c]


-- If the leading rows fall short, the complementary degrees are at most q.
-- A selected degree below q would make the entire complement too sparse.
private theorem short_top {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool)
    (H : Finset (Fin n)) (q m : ℤ)
    (htop : ∀ i ∈ H, ∀ j ∉ H, d A j ≤ d A i)
    (hE : q*n+m ≤ E A) (hsize : 2*(H.card:ℤ) ≤ n+m)
    (hs : (∑ i ∈ H, d A i) < (q+1)*(H.card:ℤ)) :
    deficit (d A) q < (H.card:ℤ)-m := by
  let R := (univ : Finset (Fin n)) \ H
  have hc : (R.card:ℤ) = (n:ℤ)-H.card := compl_card_fin H
  have he : (∑ j ∈ R, d A j) + (∑ i ∈ H, d A i) = E A := by
    rw [← E_rows]
    exact sum_sdiff (subset_univ H)
  have hi : ∀ i ∈ H, q ≤ d A i := by
    intro i h
    by_contra! hbad
    have hu : (∑ j ∈ R, d A j) ≤ ∑ _j ∈ R, (q-1) := by
      apply sum_le_sum
      intro j hj
      have := htop i h j (mem_sdiff.mp hj).2
      omega
    rw [sum_const,nsmul_eq_mul,hc] at hu
    linarith
  have hj : ∀ j ∈ R, d A j ≤ q := by
    intro j h
    by_contra! hbad
    have hl : (∑ _i ∈ H, (q+1)) ≤ ∑ i ∈ H, d A i := by
      apply sum_le_sum
      intro i hi
      have := htop i hi j (mem_sdiff.mp h).2
      omega
    rw [sum_const,nsmul_eq_mul] at hl
    linarith
  have hd : deficit (d A) q = ∑ j ∈ R, (q-d A j) := by
    unfold deficit
    rw [← sum_sdiff (subset_univ H)]
    have hz : (∑ i ∈ H, max (q-d A i) 0) = 0 := by
      apply sum_eq_zero
      intro i h
      exact max_eq_right (sub_nonpos.mpr (hi i h))
    rw [hz,add_zero]
    apply sum_congr rfl
    intro j h
    exact max_eq_left (sub_nonneg.mpr (hj j h))
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,hc] at hd
  linarith

private def slack (n q k y : ℤ) : ℤ :=
  y*(y-1)-2*k*(q+1)*y+n*k*(k+1)

private theorem deficit_cap {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool)
    (hA : rectangleFree A) (q m k b : ℤ)
    (hm : 0 ≤ m) (hb : 0 ≤ b) (hk : 0 ≤ k)
    (hs : m+2*b+2 ≤ n) (hgap : slack n q k (m+b+1) < 0)
    (hE : q*n+m ≤ E A) : deficit (d A) q ≤ b := by
  obtain ⟨H,hc,ht⟩ := top_set (d A) (m+b+1).toNat (by rw [Fintype.card_fin]; omega)
  have hy : (H.card:ℤ) = m+b+1 := by omega
  have hdev := deviation_bound A hA H k
  have hz : 0 ≤ ∑ j, (a A H j-k)*(a A H j-k-1) :=
    sum_nonneg fun j _ => int_mul_pred_nonneg _
  have hshort : (∑ i ∈ H, d A i) < (q+1)*(H.card:ℤ) := by
    by_contra! he
    have hh := mul_le_mul_of_nonneg_left he hk
    unfold slack at hgap
    rw [← hy] at hgap
    linarith only [hdev,hz,hh,hgap]
  have := short_top A H q m ht hE (by omega) hshort
  omega

private theorem weight_point (q v D : ℤ) (hv : v ≤ q+2)
    (hd : max (q-v) 0 ≤ D) :
    (q+1-v)*(q+1-v-1) ≤
      2*(if q+1<v then (1:ℤ) else 0) + (D+1)*max (q-v) 0 := by
  by_cases h : q+1<v
  · rw [if_pos h,max_eq_right (by omega : q-v ≤ 0),show v=q+2 by omega]
    exact le_of_eq (by ring)
  rw [if_neg h]
  by_cases hq : v ≤ q
  · rw [max_eq_left (by omega : 0 ≤ q-v)] at hd ⊢
    linarith only [mul_nonneg (show 0 ≤ D-(q-v) by omega) (show 0 ≤ q-v by omega)]
  · rw [max_eq_right (by omega : q-v ≤ 0),show v=q+1 by omega]
    exact le_of_eq (by ring)

private theorem weight_sum {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool)
    (q D : ℤ) (hD : 0 ≤ D) (hc : deficit (c A) q ≤ D)
    (hv : ∀ j, c A j ≤ q+2) :
    (∑ j, (q+1-c A j)*(q+1-c A j-1)) ≤
      2*((univ.filter fun j => q+1<c A j).card:ℤ)+(D+1)*D := by
  have hpt (j : Fin n) : max (q-c A j) 0 ≤ D := by
    apply le_trans _ hc
    unfold deficit
    exact single_le_sum (f := fun i => max (q-c A i) 0)
      (fun i _ => le_max_right _ _) (mem_univ j)
  have ht := sum_le_sum (fun j (_ : j ∈ (univ : Finset (Fin n))) =>
    weight_point q (c A j) D (hv j) (hpt j))
  rw [sum_add_distrib,← mul_sum,← mul_sum, sum_boole] at ht
  apply ht.trans
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hc (by omega))

private theorem signed_product (u k W : ℤ) :
    2*(u*W) ≤ 2*(k+1)*W + (u-k)*(u-k-1) + W*(W-1) := by
  linarith only [int_mul_pred_nonneg (u-k-W)]


private theorem weighted_estimate {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool)
    (hA : rectangleFree A) (q m k D : ℤ) (hq : 1 ≤ q) (hk : 0 ≤ k)
    (hE : q*n+m ≤ E A) (hD : 0 ≤ D) (hc : deficit (c A) q ≤ D)
    (hv : ∀ j, c A j ≤ q+2) (H : Finset (Fin n))
    (hs : (q+1)*(H.card:ℤ) ≤ ∑ i ∈ H, d A i) :
    2*((q*(q+1)-((n:ℤ)-1))*(H.card:ℤ) - (k+1)*(n-m)) ≤
      slack n q k H.card + 2*((univ.filter fun j => q+1<c A j).card:ℤ) + (D+1)*D := by
  have hw := weighted_bound A hA H q
  have hd := deviation_bound A hA H k
  have hsq := weight_sum A q D hD hc hv
  have hp := sum_le_sum (fun j (_ : j ∈ (univ : Finset (Fin n))) =>
    signed_product (a A H j) k (q+1-c A j))
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,← mul_sum] at hp
  have hsum : (∑ j, (q+1-c A j)) ≤ (n:ℤ)-m := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,E_cols]
    linarith
  have hu := mul_le_mul_of_nonneg_left hsum (show 0 ≤ k+1 by omega)
  have hl := mul_le_mul_of_nonneg_left hs (show 0 ≤ q+k by omega)
  unfold slack
  linarith only [hw,hd,hsq,hp,hu,hl]

-- The constant gap is twice G minus twice S. The slope inequality
-- absorbs every column of degree q+2, even at the largest deficit.
private theorem gap_contradiction (N q h m k b D C : ℤ)
    (hh : 2 < h) (hD : 0 ≤ D) (hb : D ≤ b)
    (hg : slack N q k m < 2*(h*m-(k+1)*(N-m)))
    (hl : q-1 ≤ (h-2)*(k*(q+1)-m+h-b))
    (hc : (h-2)*C ≤ (q-1)*D)
    (hw : 2*(h*(m+D)-(k+1)*(N-m)) ≤ slack N q k (m+D)+2*C+(D+1)*D) :
    False := by
  have hs : C ≤ (k*(q+1)-m+h-b)*D := by
    apply le_of_mul_le_mul_left _ (show 0 < h-2 by omega)
    linarith only [hc,mul_le_mul_of_nonneg_right hl hD]
  unfold slack at hg hw
  linarith only [hg,hw,hs,mul_le_mul_of_nonneg_right hb hD]

private theorem oriented_bound {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool)
    (hA : rectangleFree A) (q h m k b : ℤ)
    (hn : (n:ℤ) = q*q+q+1-h) (hq : 4 ≤ q) (hh : 2 < h)
    (hm : 0 ≤ m) (hk : 0 ≤ k) (hs : m+2*b+2 ≤ n) (hbq : b < q+h-3)
    (hg : slack n q k m < 2*(h*m-(k+1)*(n-m)))
    (hl : q-1 ≤ (h-2)*(k*(q+1)-m+h-b))
    (he : q*n+m ≤ E A) (hr : deficit (d A) q ≤ b)
    (hc : deficit (c A) q ≤ deficit (d A) q) : False := by
  let D := deficit (d A) q
  have hd : 0 ≤ D := by
    unfold D deficit
    exact sum_nonneg fun _ _ => le_max_right _ _
  have hdb : D ≤ b := hr
  have hat := transpose_free A hA
  have hct : deficit (c A.transpose) q < q+h-3 := by
    rw [deficit_transpose_col]
    exact lt_of_le_of_lt hr hbq
  have hv := large_degree_cap (by omega : 4 ≤ q) hn A.transpose hat hct
  have hlarge := large_count_deficit (by omega : 1 ≤ q) hn A.transpose hat
  simp_rw [transpose_d] at hv
  rw [deficit_transpose_col] at hlarge
  simp_rw [transpose_d] at hlarge
  obtain ⟨H,hcard,ht⟩ := top_set (d A) (m+D).toNat (by rw [Fintype.card_fin]; omega)
  have hy : (H.card:ℤ) = m+D := by omega
  have hsum : (q+1)*(H.card:ℤ) ≤ ∑ i ∈ H, d A i := by
    by_contra! hbad
    have Hlt : D < (H.card:ℤ)-m := short_top A H q m ht he (by omega) hbad
    omega
  have hw := weighted_estimate A hA q m k D (by omega) hk he hd hc hv H hsum
  rw [hy,show q*(q+1)-((n:ℤ)-1) = h by rw [hn]; ring] at hw
  exact gap_contradiction n q h m k b D _ hh hd hdb hg hl hlarge hw

private theorem upper {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool)
    (hA : rectangleFree A) (q h m k b : ℤ)
    (hn : (n:ℤ) = q*q+q+1-h) (hq : 4 ≤ q) (hh : 2 < h)
    (hm : 0 ≤ m) (hk : 0 ≤ k) (hb : 0 ≤ b)
    (hs : m+2*b+2 ≤ n) (hbq : b < q+h-3)
    (hf : slack n q k (m+b+1) < 0)
    (hg : slack n q k m < 2*(h*m-(k+1)*(n-m)))
    (hl : q-1 ≤ (h-2)*(k*(q+1)-m+h-b)) :
    E A ≤ q*n+m-1 := by
  by_contra! hbad
  have he : q*n+m ≤ E A := by omega
  have hat := transpose_free A hA
  have het : q*n+m ≤ E A.transpose := by rw [transpose_E]; exact he
  have hr := deficit_cap A hA q m k b hm hb hk hs hf he
  have ht := deficit_cap A.transpose hat q m k b hm hb hk hs hf het
  rcases le_total (deficit (c A) q) (deficit (d A) q) with hc | hc
  · exact oriented_bound A hA q h m k b hn hq hh hm hk hs hbq hg hl he hr hc
  · apply oriented_bound A.transpose hat q h m k b hn hq hh hm hk hs hbq hg hl het ht
    rw [deficit_transpose_col,deficit_transpose]
    exact hc

-- Use the same expression for the upper bound and principal deletion count.
private theorem numerical_bound {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool)
    (hA : rectangleFree A) (q h I : ℤ)
    (hn : (n:ℤ) = q*q+q+1-h)
    (casesQ : (h=5 ∧ I=12 ∧ 16≤q) ∨ (h=6 ∧ I=16 ∧ 25≤q) ∨
      (h=7 ∧ I=21 ∧ 36≤q)) :
    E A ≤ (q*q+q+1)*(q+1)-2*h*(q+1)+I := by
  rcases casesQ with ⟨rfl,rfl,hq⟩ | ⟨rfl,rfl,hq⟩ | ⟨rfl,rfl,hq⟩
  · refine le_trans (upper A hA q 5 (q*q-4*q+4) (q-4) 5 hn
      (by omega) (by decide) ?_ (by omega) (by decide) ?_ (by omega) ?_ ?_ ?_) ?_
    · nlinarith [sq_nonneg (q-4)]
    · linarith
    · unfold slack
      rw [hn]
      linarith
    · unfold slack
      rw [hn]
      linarith
    · linarith
    · rw [hn]
      exact le_of_eq (by ring)
  · refine le_trans (upper A hA q 6 (q*q-5*q+6) (q-5) 10 hn
      (by omega) (by decide) ?_ (by omega) (by decide) ?_ (by omega) ?_ ?_ ?_) ?_
    · nlinarith [sq_nonneg (q-5)]
    · linarith
    · unfold slack
      rw [hn]
      linarith
    · unfold slack
      rw [hn]
      linarith
    · linarith
    · rw [hn]
      exact le_of_eq (by ring)
  · refine le_trans (upper A hA q 7 (q*q-6*q+9) (q-6) 20 hn
      (by omega) (by decide) ?_ (by omega) (by decide) ?_ (by omega) ?_ ?_ ?_) ?_
    · nlinarith [sq_nonneg (q-6)]
    · linarith
    · unfold slack
      rw [hn]
      linarith
    · unfold slack
      rw [hn]
      linarith
    · linarith
    · rw [hn]
      exact le_of_eq (by ring)

end RectangleResearch

open ProjectiveBoard RectangleResearch Finset

private theorem scaled_entry {K : Type*} [Field K] [DecidableEq K] (u v : Pt K)
    (s : K) (hs : s ≠ 0) (r : K) (he : s * dotNeg u v = r) :
    si u v = if r = 0 then 1 else 0 := by
  classical
  unfold si
  by_cases h : dotNeg u v = 0
  · rw [if_pos h,if_pos (show r = 0 by rw [← he,h,mul_zero])]
  · rw [if_neg h,if_neg (show r ≠ 0 by rw [← he]; exact mul_ne_zero hs h)]

set_option maxHeartbeats 3000000 in
private theorem five (K : Type*) [Field K] [Fintype K] (hq : 4 ≤ Fintype.card K) :
    ∃ D : Finset (Pt K), D.card = 5 ∧ (∑ i ∈ D, ∑ j ∈ D, si i j) = 12 := by
  classical

  let S : Finset K := {0,1,-1}
  have hc : S.card ≤ 3 := by
    have hu := card_insert_le (0:K) ({1,-1} : Finset K)
    have hv := card_insert_le (1:K) ({-1} : Finset K)
    rw [card_singleton] at hv
    unfold S
    omega
  obtain ⟨t,ht⟩ : ∃ t : K, t ∉ S := by
    by_contra! hall
    have hu : (univ : Finset K) ⊆ S := fun i _ => hall i
    have := card_le_card hu
    rw [card_univ] at this
    omega
  simp [S] at ht
  have ht0 : t ≠ 0 := ht.1
  have ht1 : t*t ≠ 1 := by
    intro he
    have hz : (t-1)*(t+1) = 0 := by linear_combination he
    rcases mul_eq_zero.mp hz with h | h
    · exact ht.2.1 (sub_eq_zero.mp h)
    · exact ht.2.2 (by linear_combination h)
  have hi : t⁻¹*t⁻¹ ≠ 1 := by
    intro he
    apply ht1
    calc
      t*t = t*t*(t⁻¹*t⁻¹) := by rw [he,mul_one]
      _ = (t*t⁻¹)*(t*t⁻¹) := by ring
      _ = 1 := by rw [mul_inv_cancel₀ ht0,one_mul]
  let p1 : Pt K := .inl (0,0)
  let p2 : Pt K := .inr none
  let p3 : Pt K := .inr (some 0)
  let p4 : Pt K := .inr (some t)
  let p5 : Pt K := .inr (some t⁻¹)
  have e11 : si p1 p1 = 0 := by
    simp only [si,p1,dotNeg,x,y,z,zero_mul,mul_zero,one_mul,mul_one,
      sub_zero,sub_self,zero_sub,zero_add,add_zero,mul_inv_cancel₀ ht0,inv_mul_cancel₀ ht0]
    <;> simp [show ∀ v : K, -1+v=0 ↔ v=1 from fun v => by
      rw [add_comm,← sub_eq_add_neg,sub_eq_zero],ht0,ht1,hi]
  have e12 : si p1 p2 = 1 := by
    simp only [si,p1,p2,dotNeg,x,y,z,zero_mul,mul_zero,one_mul,mul_one,
      sub_zero,sub_self,zero_sub,zero_add,add_zero,mul_inv_cancel₀ ht0,inv_mul_cancel₀ ht0]
    <;> simp [show ∀ v : K, -1+v=0 ↔ v=1 from fun v => by
      rw [add_comm,← sub_eq_add_neg,sub_eq_zero],ht0,ht1,hi]
  have e13 : si p1 p3 = 1 := by
    simp only [si,p1,p3,dotNeg,x,y,z,zero_mul,mul_zero,one_mul,mul_one,
      sub_zero,sub_self,zero_sub,zero_add,add_zero,mul_inv_cancel₀ ht0,inv_mul_cancel₀ ht0]
    <;> simp [show ∀ v : K, -1+v=0 ↔ v=1 from fun v => by
      rw [add_comm,← sub_eq_add_neg,sub_eq_zero],ht0,ht1,hi]
  have e14 : si p1 p4 = 1 := by
    simp only [si,p1,p4,dotNeg,x,y,z,zero_mul,mul_zero,one_mul,mul_one,
      sub_zero,sub_self,zero_sub,zero_add,add_zero,mul_inv_cancel₀ ht0,inv_mul_cancel₀ ht0]
    <;> simp [show ∀ v : K, -1+v=0 ↔ v=1 from fun v => by
      rw [add_comm,← sub_eq_add_neg,sub_eq_zero],ht0,ht1,hi]
  have e15 : si p1 p5 = 1 := by
    simp only [si,p1,p5,dotNeg,x,y,z,zero_mul,mul_zero,one_mul,mul_one,
      sub_zero,sub_self,zero_sub,zero_add,add_zero,mul_inv_cancel₀ ht0,inv_mul_cancel₀ ht0]
    <;> simp [show ∀ v : K, -1+v=0 ↔ v=1 from fun v => by
      rw [add_comm,← sub_eq_add_neg,sub_eq_zero],ht0,ht1,hi]
  have e21 : si p2 p1 = 1 := (si_symm _ _).trans e12
  have e22 : si p2 p2 = 0 := by
    simp only [si,p2,dotNeg,x,y,z,zero_mul,mul_zero,one_mul,mul_one,
      sub_zero,sub_self,zero_sub,zero_add,add_zero,mul_inv_cancel₀ ht0,inv_mul_cancel₀ ht0]
    <;> simp [show ∀ v : K, -1+v=0 ↔ v=1 from fun v => by
      rw [add_comm,← sub_eq_add_neg,sub_eq_zero],ht0,ht1,hi]
  have e23 : si p2 p3 = 1 := by
    simp only [si,p2,p3,dotNeg,x,y,z,zero_mul,mul_zero,one_mul,mul_one,
      sub_zero,sub_self,zero_sub,zero_add,add_zero,mul_inv_cancel₀ ht0,inv_mul_cancel₀ ht0]
    <;> simp [show ∀ v : K, -1+v=0 ↔ v=1 from fun v => by
      rw [add_comm,← sub_eq_add_neg,sub_eq_zero],ht0,ht1,hi]
  have e24 : si p2 p4 = 0 := by
    simp only [si,p2,p4,dotNeg,x,y,z,zero_mul,mul_zero,one_mul,mul_one,
      sub_zero,sub_self,zero_sub,zero_add,add_zero,mul_inv_cancel₀ ht0,inv_mul_cancel₀ ht0]
    <;> simp [show ∀ v : K, -1+v=0 ↔ v=1 from fun v => by
      rw [add_comm,← sub_eq_add_neg,sub_eq_zero],ht0,ht1,hi]
  have e25 : si p2 p5 = 0 := by
    simp only [si,p2,p5,dotNeg,x,y,z,zero_mul,mul_zero,one_mul,mul_one,
      sub_zero,sub_self,zero_sub,zero_add,add_zero,mul_inv_cancel₀ ht0,inv_mul_cancel₀ ht0]
    <;> simp [show ∀ v : K, -1+v=0 ↔ v=1 from fun v => by
      rw [add_comm,← sub_eq_add_neg,sub_eq_zero],ht0,ht1,hi]
  have e31 : si p3 p1 = 1 := (si_symm _ _).trans e13
  have e32 : si p3 p2 = 1 := (si_symm _ _).trans e23
  have e33 : si p3 p3 = 0 := by
    simp only [si,p3,dotNeg,x,y,z,zero_mul,mul_zero,one_mul,mul_one,
      sub_zero,sub_self,zero_sub,zero_add,add_zero,mul_inv_cancel₀ ht0,inv_mul_cancel₀ ht0]
    <;> simp [show ∀ v : K, -1+v=0 ↔ v=1 from fun v => by
      rw [add_comm,← sub_eq_add_neg,sub_eq_zero],ht0,ht1,hi]
  have e34 : si p3 p4 = 0 := by
    simp only [si,p3,p4,dotNeg,x,y,z,zero_mul,mul_zero,one_mul,mul_one,
      sub_zero,sub_self,zero_sub,zero_add,add_zero,mul_inv_cancel₀ ht0,inv_mul_cancel₀ ht0]
    <;> simp [show ∀ v : K, -1+v=0 ↔ v=1 from fun v => by
      rw [add_comm,← sub_eq_add_neg,sub_eq_zero],ht0,ht1,hi]
  have e35 : si p3 p5 = 0 := by
    simp only [si,p3,p5,dotNeg,x,y,z,zero_mul,mul_zero,one_mul,mul_one,
      sub_zero,sub_self,zero_sub,zero_add,add_zero,mul_inv_cancel₀ ht0,inv_mul_cancel₀ ht0]
    <;> simp [show ∀ v : K, -1+v=0 ↔ v=1 from fun v => by
      rw [add_comm,← sub_eq_add_neg,sub_eq_zero],ht0,ht1,hi]
  have e41 : si p4 p1 = 1 := (si_symm _ _).trans e14
  have e42 : si p4 p2 = 0 := (si_symm _ _).trans e24
  have e43 : si p4 p3 = 0 := (si_symm _ _).trans e34
  have e44 : si p4 p4 = 0 := by
    simp only [si,p4,dotNeg,x,y,z,zero_mul,mul_zero,one_mul,mul_one,
      sub_zero,sub_self,zero_sub,zero_add,add_zero,mul_inv_cancel₀ ht0,inv_mul_cancel₀ ht0]
    <;> simp [show ∀ v : K, -1+v=0 ↔ v=1 from fun v => by
      rw [add_comm,← sub_eq_add_neg,sub_eq_zero],ht0,ht1,hi]
  have e45 : si p4 p5 = 1 := by
    simp only [si,p4,p5,dotNeg,x,y,z,zero_mul,mul_zero,one_mul,mul_one,
      sub_zero,sub_self,zero_sub,zero_add,add_zero,mul_inv_cancel₀ ht0,inv_mul_cancel₀ ht0]
    <;> simp [show ∀ v : K, -1+v=0 ↔ v=1 from fun v => by
      rw [add_comm,← sub_eq_add_neg,sub_eq_zero],ht0,ht1,hi]
  have e51 : si p5 p1 = 1 := (si_symm _ _).trans e15
  have e52 : si p5 p2 = 0 := (si_symm _ _).trans e25
  have e53 : si p5 p3 = 0 := (si_symm _ _).trans e35
  have e54 : si p5 p4 = 1 := (si_symm _ _).trans e45
  have e55 : si p5 p5 = 0 := by
    simp only [si,p5,dotNeg,x,y,z,zero_mul,mul_zero,one_mul,mul_one,
      sub_zero,sub_self,zero_sub,zero_add,add_zero,mul_inv_cancel₀ ht0,inv_mul_cancel₀ ht0]
    <;> simp [show ∀ v : K, -1+v=0 ↔ v=1 from fun v => by
      rw [add_comm,← sub_eq_add_neg,sub_eq_zero],ht0,ht1,hi]
  -- Distinct incidence rows certify distinct points.
  have ne12 : p1 ≠ p2 := by
    intro he
    have htst : si p1 p1 = si p2 p1 := congrArg (fun p => si p p1) he
    linarith only [htst,e11,e21]
  have ne13 : p1 ≠ p3 := by
    intro he
    have htst : si p1 p1 = si p3 p1 := congrArg (fun p => si p p1) he
    linarith only [htst,e11,e31]
  have ne14 : p1 ≠ p4 := by
    intro he
    have htst : si p1 p1 = si p4 p1 := congrArg (fun p => si p p1) he
    linarith only [htst,e11,e41]
  have ne15 : p1 ≠ p5 := by
    intro he
    have htst : si p1 p1 = si p5 p1 := congrArg (fun p => si p p1) he
    linarith only [htst,e11,e51]
  have ne23 : p2 ≠ p3 := by
    intro he
    have htst : si p2 p2 = si p3 p2 := congrArg (fun p => si p p2) he
    linarith only [htst,e22,e32]
  have ne24 : p2 ≠ p4 := by
    intro he
    have htst : si p2 p3 = si p4 p3 := congrArg (fun p => si p p3) he
    linarith only [htst,e23,e43]
  have ne25 : p2 ≠ p5 := by
    intro he
    have htst : si p2 p3 = si p5 p3 := congrArg (fun p => si p p3) he
    linarith only [htst,e23,e53]
  have ne34 : p3 ≠ p4 := by
    intro he
    have htst : si p3 p2 = si p4 p2 := congrArg (fun p => si p p2) he
    linarith only [htst,e32,e42]
  have ne35 : p3 ≠ p5 := by
    intro he
    have htst : si p3 p2 = si p5 p2 := congrArg (fun p => si p p2) he
    linarith only [htst,e32,e52]
  have ne45 : p4 ≠ p5 := by
    intro he
    have htst : si p4 p4 = si p5 p4 := congrArg (fun p => si p p4) he
    linarith only [htst,e44,e54]
  have hmem1 : p1 ∉ ({p2,p3,p4,p5} : Finset (Pt K)) := by simp [ne12,ne13,ne14,ne15]
  have hmem2 : p2 ∉ ({p3,p4,p5} : Finset (Pt K)) := by simp [ne23,ne24,ne25]
  have hmem3 : p3 ∉ ({p4,p5} : Finset (Pt K)) := by simp [ne34,ne35]
  have hmem4 : p4 ∉ ({p5} : Finset (Pt K)) := by simp [ne45]
  let D : Finset (Pt K) := {p1,p2,p3,p4,p5}
  refine ⟨D,?_,?_⟩
  · simp only [D,card_insert_of_notMem hmem1, card_insert_of_notMem hmem2, card_insert_of_notMem hmem3, card_insert_of_notMem hmem4,card_singleton]
    <;> decide
  · simp only [D,sum_insert hmem1, sum_insert hmem2, sum_insert hmem3, sum_insert hmem4,sum_singleton,
      e11,e12,e13,e14,e15,
      e21,e22,e23,e24,e25,
      e31,e32,e33,e34,e35,
      e41,e42,e43,e44,e45,
      e51,e52,e53,e54,e55]
    <;> norm_num

set_option maxHeartbeats 3000000 in
private theorem oddSix (K : Type*) [Field K] [Fintype K] (h2 : (2:K) ≠ 0) :
    ∃ D : Finset (Pt K), D.card = 6 ∧ (∑ i ∈ D, ∑ j ∈ D, si i j) = 16 := by
  classical
  let t : K := (2:K)⁻¹
  have ht : 2*t = 1 := mul_inv_cancel₀ h2
  let p1 : Pt K := .inl (1,0)
  let p2 : Pt K := .inl (1,t)
  let p3 : Pt K := .inl (2,2)
  let p4 : Pt K := .inr (some 1)
  let p5 : Pt K := .inl (1,1)
  let p6 : Pt K := .inl (3*t,1)
  have e11 : si p1 p1 = 1 := by
    have he : (1:K) * dotNeg p1 p1 = 0 := by
      simp only [p1,dotNeg,x,y,z]
      ring
    rw [scaled_entry _ _ _ one_ne_zero _ he]
    simp
  have e12 : si p1 p2 = 1 := by
    have he : (2:K) * dotNeg p1 p2 = 0 := by
      simp only [p1,p2,dotNeg,x,y,z]
      ring
    rw [scaled_entry _ _ _ h2 _ he]
    simp
  have e13 : si p1 p3 = 0 := by
    have he : (1:K) * dotNeg p1 p3 = -1 := by
      simp only [p1,p3,dotNeg,x,y,z]
      ring
    rw [scaled_entry _ _ _ one_ne_zero _ he]
    simp
  have e14 : si p1 p4 = 0 := by
    have he : (1:K) * dotNeg p1 p4 = -1 := by
      simp only [p1,p4,dotNeg,x,y,z]
      ring
    rw [scaled_entry _ _ _ one_ne_zero _ he]
    simp
  have e15 : si p1 p5 = 1 := by
    have he : (1:K) * dotNeg p1 p5 = 0 := by
      simp only [p1,p5,dotNeg,x,y,z]
      ring
    rw [scaled_entry _ _ _ one_ne_zero _ he]
    simp
  have e16 : si p1 p6 = 0 := by
    have he : (2:K) * dotNeg p1 p6 = -1 := by
      simp only [p1,p6,dotNeg,x,y,z]
      linear_combination (-3) * ht
    rw [scaled_entry _ _ _ h2 _ he]
    simp
  have e21 : si p2 p1 = 1 := (si_symm _ _).trans e12
  have e22 : si p2 p2 = 0 := by
    have he : ((2*2):K) * dotNeg p2 p2 = 1 := by
      simp only [p2,dotNeg,x,y,z]
      linear_combination (2*t + 1) * ht
    rw [scaled_entry _ _ _ (mul_ne_zero h2 h2) _ he]
    simp
  have e23 : si p2 p3 = 1 := by
    have he : (2:K) * dotNeg p2 p3 = 0 := by
      simp only [p2,p3,dotNeg,x,y,z]
      linear_combination (2) * ht
    rw [scaled_entry _ _ _ h2 _ he]
    simp
  have e24 : si p2 p4 = 0 := by
    have he : (2:K) * dotNeg p2 p4 = -1 := by
      simp only [p2,p4,dotNeg,x,y,z]
      linear_combination (1) * ht
    rw [scaled_entry _ _ _ h2 _ he]
    simp
  have e25 : si p2 p5 = 0 := by
    have he : (2:K) * dotNeg p2 p5 = 1 := by
      simp only [p2,p5,dotNeg,x,y,z]
      linear_combination (1) * ht
    rw [scaled_entry _ _ _ h2 _ he]
    simp
  have e26 : si p2 p6 = 1 := by
    have he : ((2*2):K) * dotNeg p2 p6 = 0 := by
      simp only [p2,p6,dotNeg,x,y,z]
      linear_combination (-4) * ht
    rw [scaled_entry _ _ _ (mul_ne_zero h2 h2) _ he]
    simp
  have e31 : si p3 p1 = 0 := (si_symm _ _).trans e13
  have e32 : si p3 p2 = 1 := (si_symm _ _).trans e23
  have e33 : si p3 p3 = 0 := by
    have he : (1:K) * dotNeg p3 p3 = 1 := by
      simp only [p3,dotNeg,x,y,z]
      ring
    rw [scaled_entry _ _ _ one_ne_zero _ he]
    simp
  have e34 : si p3 p4 = 1 := by
    have he : (1:K) * dotNeg p3 p4 = 0 := by
      simp only [p3,p4,dotNeg,x,y,z]
      ring
    rw [scaled_entry _ _ _ one_ne_zero _ he]
    simp
  have e35 : si p3 p5 = 0 := by
    have he : (1:K) * dotNeg p3 p5 = 1 := by
      simp only [p3,p5,dotNeg,x,y,z]
      ring
    rw [scaled_entry _ _ _ one_ne_zero _ he]
    simp
  have e36 : si p3 p6 = 1 := by
    have he : (2:K) * dotNeg p3 p6 = 0 := by
      simp only [p3,p6,dotNeg,x,y,z]
      linear_combination (-6) * ht
    rw [scaled_entry _ _ _ h2 _ he]
    simp
  have e41 : si p4 p1 = 0 := (si_symm _ _).trans e14
  have e42 : si p4 p2 = 0 := (si_symm _ _).trans e24
  have e43 : si p4 p3 = 1 := (si_symm _ _).trans e34
  have e44 : si p4 p4 = 1 := by
    have he : (1:K) * dotNeg p4 p4 = 0 := by
      simp only [p4,dotNeg,x,y,z]
      ring
    rw [scaled_entry _ _ _ one_ne_zero _ he]
    simp
  have e45 : si p4 p5 = 1 := by
    have he : (1:K) * dotNeg p4 p5 = 0 := by
      simp only [p4,p5,dotNeg,x,y,z]
      ring
    rw [scaled_entry _ _ _ one_ne_zero _ he]
    simp
  have e46 : si p4 p6 = 0 := by
    have he : (2:K) * dotNeg p4 p6 = -1 := by
      simp only [p4,p6,dotNeg,x,y,z]
      linear_combination (-3) * ht
    rw [scaled_entry _ _ _ h2 _ he]
    simp
  have e51 : si p5 p1 = 1 := (si_symm _ _).trans e15
  have e52 : si p5 p2 = 0 := (si_symm _ _).trans e25
  have e53 : si p5 p3 = 0 := (si_symm _ _).trans e35
  have e54 : si p5 p4 = 1 := (si_symm _ _).trans e45
  have e55 : si p5 p5 = 0 := by
    have he : (1:K) * dotNeg p5 p5 = 1 := by
      simp only [p5,dotNeg,x,y,z]
      ring
    rw [scaled_entry _ _ _ one_ne_zero _ he]
    simp
  have e56 : si p5 p6 = 0 := by
    have he : (2:K) * dotNeg p5 p6 = 1 := by
      simp only [p5,p6,dotNeg,x,y,z]
      linear_combination (-3) * ht
    rw [scaled_entry _ _ _ h2 _ he]
    simp
  have e61 : si p6 p1 = 0 := (si_symm _ _).trans e16
  have e62 : si p6 p2 = 1 := (si_symm _ _).trans e26
  have e63 : si p6 p3 = 1 := (si_symm _ _).trans e36
  have e64 : si p6 p4 = 0 := (si_symm _ _).trans e46
  have e65 : si p6 p5 = 0 := (si_symm _ _).trans e56
  have e66 : si p6 p6 = 0 := by
    have he : ((2*2):K) * dotNeg p6 p6 = -1 := by
      simp only [p6,dotNeg,x,y,z]
      linear_combination (-18*t - 9) * ht
    rw [scaled_entry _ _ _ (mul_ne_zero h2 h2) _ he]
    simp
  -- Distinct incidence rows certify distinct points.
  have ne12 : p1 ≠ p2 := by
    intro he
    have htst : si p1 p2 = si p2 p2 := congrArg (fun p => si p p2) he
    linarith only [htst,e12,e22]
  have ne13 : p1 ≠ p3 := by
    intro he
    have htst : si p1 p1 = si p3 p1 := congrArg (fun p => si p p1) he
    linarith only [htst,e11,e31]
  have ne14 : p1 ≠ p4 := by
    intro he
    have htst : si p1 p1 = si p4 p1 := congrArg (fun p => si p p1) he
    linarith only [htst,e11,e41]
  have ne15 : p1 ≠ p5 := by
    intro he
    have htst : si p1 p2 = si p5 p2 := congrArg (fun p => si p p2) he
    linarith only [htst,e12,e52]
  have ne16 : p1 ≠ p6 := by
    intro he
    have htst : si p1 p1 = si p6 p1 := congrArg (fun p => si p p1) he
    linarith only [htst,e11,e61]
  have ne23 : p2 ≠ p3 := by
    intro he
    have htst : si p2 p1 = si p3 p1 := congrArg (fun p => si p p1) he
    linarith only [htst,e21,e31]
  have ne24 : p2 ≠ p4 := by
    intro he
    have htst : si p2 p1 = si p4 p1 := congrArg (fun p => si p p1) he
    linarith only [htst,e21,e41]
  have ne25 : p2 ≠ p5 := by
    intro he
    have htst : si p2 p3 = si p5 p3 := congrArg (fun p => si p p3) he
    linarith only [htst,e23,e53]
  have ne26 : p2 ≠ p6 := by
    intro he
    have htst : si p2 p1 = si p6 p1 := congrArg (fun p => si p p1) he
    linarith only [htst,e21,e61]
  have ne34 : p3 ≠ p4 := by
    intro he
    have htst : si p3 p2 = si p4 p2 := congrArg (fun p => si p p2) he
    linarith only [htst,e32,e42]
  have ne35 : p3 ≠ p5 := by
    intro he
    have htst : si p3 p1 = si p5 p1 := congrArg (fun p => si p p1) he
    linarith only [htst,e31,e51]
  have ne36 : p3 ≠ p6 := by
    intro he
    have htst : si p3 p3 = si p6 p3 := congrArg (fun p => si p p3) he
    linarith only [htst,e33,e63]
  have ne45 : p4 ≠ p5 := by
    intro he
    have htst : si p4 p1 = si p5 p1 := congrArg (fun p => si p p1) he
    linarith only [htst,e41,e51]
  have ne46 : p4 ≠ p6 := by
    intro he
    have htst : si p4 p2 = si p6 p2 := congrArg (fun p => si p p2) he
    linarith only [htst,e42,e62]
  have ne56 : p5 ≠ p6 := by
    intro he
    have htst : si p5 p1 = si p6 p1 := congrArg (fun p => si p p1) he
    linarith only [htst,e51,e61]
  have hmem1 : p1 ∉ ({p2,p3,p4,p5,p6} : Finset (Pt K)) := by simp [ne12,ne13,ne14,ne15,ne16]
  have hmem2 : p2 ∉ ({p3,p4,p5,p6} : Finset (Pt K)) := by simp [ne23,ne24,ne25,ne26]
  have hmem3 : p3 ∉ ({p4,p5,p6} : Finset (Pt K)) := by simp [ne34,ne35,ne36]
  have hmem4 : p4 ∉ ({p5,p6} : Finset (Pt K)) := by simp [ne45,ne46]
  have hmem5 : p5 ∉ ({p6} : Finset (Pt K)) := by simp [ne56]
  let D : Finset (Pt K) := {p1,p2,p3,p4,p5,p6}
  refine ⟨D,?_,?_⟩
  · simp only [D,card_insert_of_notMem hmem1, card_insert_of_notMem hmem2, card_insert_of_notMem hmem3, card_insert_of_notMem hmem4, card_insert_of_notMem hmem5,card_singleton]
    <;> decide
  · simp only [D,sum_insert hmem1, sum_insert hmem2, sum_insert hmem3, sum_insert hmem4, sum_insert hmem5,sum_singleton,
      e11,e12,e13,e14,e15,e16,
      e21,e22,e23,e24,e25,e26,
      e31,e32,e33,e34,e35,e36,
      e41,e42,e43,e44,e45,e46,
      e51,e52,e53,e54,e55,e56,
      e61,e62,e63,e64,e65,e66]
    <;> norm_num

set_option maxHeartbeats 3000000 in
private theorem binarySix (K : Type*) [Field K] [Fintype K] (h2 : (2:K) = 0) :
    ∃ D : Finset (Pt K), D.card = 6 ∧ (∑ i ∈ D, ∑ j ∈ D, si i j) = 16 := by
  classical
  let p1 : Pt K := .inl (0,0)
  let p2 : Pt K := .inr (some 0)
  let p3 : Pt K := .inr none
  let p4 : Pt K := .inl (0,1)
  let p5 : Pt K := .inr (some 1)
  let p6 : Pt K := .inl (1,1)
  have e11 : si p1 p1 = 0 := by
    simp [p1,si,dotNeg,x,y,z,one_add_one_eq_two,h2]
  have e12 : si p1 p2 = 1 := by
    simp [p1,p2,si,dotNeg,x,y,z,one_add_one_eq_two,h2]
  have e13 : si p1 p3 = 1 := by
    simp [p1,p3,si,dotNeg,x,y,z,one_add_one_eq_two,h2]
  have e14 : si p1 p4 = 0 := by
    simp [p1,p4,si,dotNeg,x,y,z,one_add_one_eq_two,h2]
  have e15 : si p1 p5 = 1 := by
    simp [p1,p5,si,dotNeg,x,y,z,one_add_one_eq_two,h2]
  have e16 : si p1 p6 = 0 := by
    simp [p1,p6,si,dotNeg,x,y,z,one_add_one_eq_two,h2]
  have e21 : si p2 p1 = 1 := (si_symm _ _).trans e12
  have e22 : si p2 p2 = 0 := by
    simp [p2,si,dotNeg,x,y,z,one_add_one_eq_two,h2]
  have e23 : si p2 p3 = 1 := by
    simp [p2,p3,si,dotNeg,x,y,z,one_add_one_eq_two,h2]
  have e24 : si p2 p4 = 1 := by
    simp [p2,p4,si,dotNeg,x,y,z,one_add_one_eq_two,h2]
  have e25 : si p2 p5 = 0 := by
    simp [p2,p5,si,dotNeg,x,y,z,one_add_one_eq_two,h2]
  have e26 : si p2 p6 = 0 := by
    simp [p2,p6,si,dotNeg,x,y,z,one_add_one_eq_two,h2]
  have e31 : si p3 p1 = 1 := (si_symm _ _).trans e13
  have e32 : si p3 p2 = 1 := (si_symm _ _).trans e23
  have e33 : si p3 p3 = 0 := by
    simp [p3,si,dotNeg,x,y,z,one_add_one_eq_two,h2]
  have e34 : si p3 p4 = 0 := by
    simp [p3,p4,si,dotNeg,x,y,z,one_add_one_eq_two,h2]
  have e35 : si p3 p5 = 0 := by
    simp [p3,p5,si,dotNeg,x,y,z,one_add_one_eq_two,h2]
  have e36 : si p3 p6 = 0 := by
    simp [p3,p6,si,dotNeg,x,y,z,one_add_one_eq_two,h2]
  have e41 : si p4 p1 = 0 := (si_symm _ _).trans e14
  have e42 : si p4 p2 = 1 := (si_symm _ _).trans e24
  have e43 : si p4 p3 = 0 := (si_symm _ _).trans e34
  have e44 : si p4 p4 = 1 := by
    simp [p4,si,dotNeg,x,y,z,one_add_one_eq_two,h2]
  have e45 : si p4 p5 = 0 := by
    simp [p4,p5,si,dotNeg,x,y,z,one_add_one_eq_two,h2]
  have e46 : si p4 p6 = 1 := by
    simp [p4,p6,si,dotNeg,x,y,z,one_add_one_eq_two,h2]
  have e51 : si p5 p1 = 1 := (si_symm _ _).trans e15
  have e52 : si p5 p2 = 0 := (si_symm _ _).trans e25
  have e53 : si p5 p3 = 0 := (si_symm _ _).trans e35
  have e54 : si p5 p4 = 0 := (si_symm _ _).trans e45
  have e55 : si p5 p5 = 1 := by
    simp [p5,si,dotNeg,x,y,z,one_add_one_eq_two,h2]
  have e56 : si p5 p6 = 1 := by
    simp [p5,p6,si,dotNeg,x,y,z,one_add_one_eq_two,h2]
  have e61 : si p6 p1 = 0 := (si_symm _ _).trans e16
  have e62 : si p6 p2 = 0 := (si_symm _ _).trans e26
  have e63 : si p6 p3 = 0 := (si_symm _ _).trans e36
  have e64 : si p6 p4 = 1 := (si_symm _ _).trans e46
  have e65 : si p6 p5 = 1 := (si_symm _ _).trans e56
  have e66 : si p6 p6 = 0 := by
    simp [p6,si,dotNeg,x,y,z,one_add_one_eq_two,h2]
  -- Distinct incidence rows certify distinct points.
  have ne12 : p1 ≠ p2 := by
    intro he
    have htst : si p1 p1 = si p2 p1 := congrArg (fun p => si p p1) he
    linarith only [htst,e11,e21]
  have ne13 : p1 ≠ p3 := by
    intro he
    have htst : si p1 p1 = si p3 p1 := congrArg (fun p => si p p1) he
    linarith only [htst,e11,e31]
  have ne14 : p1 ≠ p4 := by
    intro he
    have htst : si p1 p3 = si p4 p3 := congrArg (fun p => si p p3) he
    linarith only [htst,e13,e43]
  have ne15 : p1 ≠ p5 := by
    intro he
    have htst : si p1 p1 = si p5 p1 := congrArg (fun p => si p p1) he
    linarith only [htst,e11,e51]
  have ne16 : p1 ≠ p6 := by
    intro he
    have htst : si p1 p2 = si p6 p2 := congrArg (fun p => si p p2) he
    linarith only [htst,e12,e62]
  have ne23 : p2 ≠ p3 := by
    intro he
    have htst : si p2 p2 = si p3 p2 := congrArg (fun p => si p p2) he
    linarith only [htst,e22,e32]
  have ne24 : p2 ≠ p4 := by
    intro he
    have htst : si p2 p1 = si p4 p1 := congrArg (fun p => si p p1) he
    linarith only [htst,e21,e41]
  have ne25 : p2 ≠ p5 := by
    intro he
    have htst : si p2 p3 = si p5 p3 := congrArg (fun p => si p p3) he
    linarith only [htst,e23,e53]
  have ne26 : p2 ≠ p6 := by
    intro he
    have htst : si p2 p1 = si p6 p1 := congrArg (fun p => si p p1) he
    linarith only [htst,e21,e61]
  have ne34 : p3 ≠ p4 := by
    intro he
    have htst : si p3 p1 = si p4 p1 := congrArg (fun p => si p p1) he
    linarith only [htst,e31,e41]
  have ne35 : p3 ≠ p5 := by
    intro he
    have htst : si p3 p2 = si p5 p2 := congrArg (fun p => si p p2) he
    linarith only [htst,e32,e52]
  have ne36 : p3 ≠ p6 := by
    intro he
    have htst : si p3 p1 = si p6 p1 := congrArg (fun p => si p p1) he
    linarith only [htst,e31,e61]
  have ne45 : p4 ≠ p5 := by
    intro he
    have htst : si p4 p1 = si p5 p1 := congrArg (fun p => si p p1) he
    linarith only [htst,e41,e51]
  have ne46 : p4 ≠ p6 := by
    intro he
    have htst : si p4 p2 = si p6 p2 := congrArg (fun p => si p p2) he
    linarith only [htst,e42,e62]
  have ne56 : p5 ≠ p6 := by
    intro he
    have htst : si p5 p1 = si p6 p1 := congrArg (fun p => si p p1) he
    linarith only [htst,e51,e61]
  have hmem1 : p1 ∉ ({p2,p3,p4,p5,p6} : Finset (Pt K)) := by simp [ne12,ne13,ne14,ne15,ne16]
  have hmem2 : p2 ∉ ({p3,p4,p5,p6} : Finset (Pt K)) := by simp [ne23,ne24,ne25,ne26]
  have hmem3 : p3 ∉ ({p4,p5,p6} : Finset (Pt K)) := by simp [ne34,ne35,ne36]
  have hmem4 : p4 ∉ ({p5,p6} : Finset (Pt K)) := by simp [ne45,ne46]
  have hmem5 : p5 ∉ ({p6} : Finset (Pt K)) := by simp [ne56]
  let D : Finset (Pt K) := {p1,p2,p3,p4,p5,p6}
  refine ⟨D,?_,?_⟩
  · simp only [D,card_insert_of_notMem hmem1, card_insert_of_notMem hmem2, card_insert_of_notMem hmem3, card_insert_of_notMem hmem4, card_insert_of_notMem hmem5,card_singleton]
    <;> decide
  · simp only [D,sum_insert hmem1, sum_insert hmem2, sum_insert hmem3, sum_insert hmem4, sum_insert hmem5,sum_singleton,
      e11,e12,e13,e14,e15,e16,
      e21,e22,e23,e24,e25,e26,
      e31,e32,e33,e34,e35,e36,
      e41,e42,e43,e44,e45,e46,
      e51,e52,e53,e54,e55,e56,
      e61,e62,e63,e64,e65,e66]
    <;> norm_num

set_option maxHeartbeats 3000000 in
private theorem binarySeven (K : Type*) [Field K] [Fintype K] (h2 : (2:K) = 0) :
    ∃ D : Finset (Pt K), D.card = 7 ∧ (∑ i ∈ D, ∑ j ∈ D, si i j) = 21 := by
  classical
  let p1 : Pt K := .inl (0,0)
  let p2 : Pt K := .inr (some 0)
  let p3 : Pt K := .inr none
  let p4 : Pt K := .inl (0,1)
  let p5 : Pt K := .inr (some 1)
  let p6 : Pt K := .inl (1,1)
  let p7 : Pt K := .inl (1,0)
  have e11 : si p1 p1 = 0 := by
    simp [p1,si,dotNeg,x,y,z,one_add_one_eq_two,h2]
  have e12 : si p1 p2 = 1 := by
    simp [p1,p2,si,dotNeg,x,y,z,one_add_one_eq_two,h2]
  have e13 : si p1 p3 = 1 := by
    simp [p1,p3,si,dotNeg,x,y,z,one_add_one_eq_two,h2]
  have e14 : si p1 p4 = 0 := by
    simp [p1,p4,si,dotNeg,x,y,z,one_add_one_eq_two,h2]
  have e15 : si p1 p5 = 1 := by
    simp [p1,p5,si,dotNeg,x,y,z,one_add_one_eq_two,h2]
  have e16 : si p1 p6 = 0 := by
    simp [p1,p6,si,dotNeg,x,y,z,one_add_one_eq_two,h2]
  have e17 : si p1 p7 = 0 := by
    simp [p1,p7,si,dotNeg,x,y,z,one_add_one_eq_two,h2]
  have e21 : si p2 p1 = 1 := (si_symm _ _).trans e12
  have e22 : si p2 p2 = 0 := by
    simp [p2,si,dotNeg,x,y,z,one_add_one_eq_two,h2]
  have e23 : si p2 p3 = 1 := by
    simp [p2,p3,si,dotNeg,x,y,z,one_add_one_eq_two,h2]
  have e24 : si p2 p4 = 1 := by
    simp [p2,p4,si,dotNeg,x,y,z,one_add_one_eq_two,h2]
  have e25 : si p2 p5 = 0 := by
    simp [p2,p5,si,dotNeg,x,y,z,one_add_one_eq_two,h2]
  have e26 : si p2 p6 = 0 := by
    simp [p2,p6,si,dotNeg,x,y,z,one_add_one_eq_two,h2]
  have e27 : si p2 p7 = 0 := by
    simp [p2,p7,si,dotNeg,x,y,z,one_add_one_eq_two,h2]
  have e31 : si p3 p1 = 1 := (si_symm _ _).trans e13
  have e32 : si p3 p2 = 1 := (si_symm _ _).trans e23
  have e33 : si p3 p3 = 0 := by
    simp [p3,si,dotNeg,x,y,z,one_add_one_eq_two,h2]
  have e34 : si p3 p4 = 0 := by
    simp [p3,p4,si,dotNeg,x,y,z,one_add_one_eq_two,h2]
  have e35 : si p3 p5 = 0 := by
    simp [p3,p5,si,dotNeg,x,y,z,one_add_one_eq_two,h2]
  have e36 : si p3 p6 = 0 := by
    simp [p3,p6,si,dotNeg,x,y,z,one_add_one_eq_two,h2]
  have e37 : si p3 p7 = 1 := by
    simp [p3,p7,si,dotNeg,x,y,z,one_add_one_eq_two,h2]
  have e41 : si p4 p1 = 0 := (si_symm _ _).trans e14
  have e42 : si p4 p2 = 1 := (si_symm _ _).trans e24
  have e43 : si p4 p3 = 0 := (si_symm _ _).trans e34
  have e44 : si p4 p4 = 1 := by
    simp [p4,si,dotNeg,x,y,z,one_add_one_eq_two,h2]
  have e45 : si p4 p5 = 0 := by
    simp [p4,p5,si,dotNeg,x,y,z,one_add_one_eq_two,h2]
  have e46 : si p4 p6 = 1 := by
    simp [p4,p6,si,dotNeg,x,y,z,one_add_one_eq_two,h2]
  have e47 : si p4 p7 = 0 := by
    simp [p4,p7,si,dotNeg,x,y,z,one_add_one_eq_two,h2]
  have e51 : si p5 p1 = 1 := (si_symm _ _).trans e15
  have e52 : si p5 p2 = 0 := (si_symm _ _).trans e25
  have e53 : si p5 p3 = 0 := (si_symm _ _).trans e35
  have e54 : si p5 p4 = 0 := (si_symm _ _).trans e45
  have e55 : si p5 p5 = 1 := by
    simp [p5,si,dotNeg,x,y,z,one_add_one_eq_two,h2]
  have e56 : si p5 p6 = 1 := by
    simp [p5,p6,si,dotNeg,x,y,z,one_add_one_eq_two,h2]
  have e57 : si p5 p7 = 0 := by
    simp [p5,p7,si,dotNeg,x,y,z,one_add_one_eq_two,h2]
  have e61 : si p6 p1 = 0 := (si_symm _ _).trans e16
  have e62 : si p6 p2 = 0 := (si_symm _ _).trans e26
  have e63 : si p6 p3 = 0 := (si_symm _ _).trans e36
  have e64 : si p6 p4 = 1 := (si_symm _ _).trans e46
  have e65 : si p6 p5 = 1 := (si_symm _ _).trans e56
  have e66 : si p6 p6 = 0 := by
    simp [p6,si,dotNeg,x,y,z,one_add_one_eq_two,h2]
  have e67 : si p6 p7 = 1 := by
    simp [p6,p7,si,dotNeg,x,y,z,one_add_one_eq_two,h2]
  have e71 : si p7 p1 = 0 := (si_symm _ _).trans e17
  have e72 : si p7 p2 = 0 := (si_symm _ _).trans e27
  have e73 : si p7 p3 = 1 := (si_symm _ _).trans e37
  have e74 : si p7 p4 = 0 := (si_symm _ _).trans e47
  have e75 : si p7 p5 = 0 := (si_symm _ _).trans e57
  have e76 : si p7 p6 = 1 := (si_symm _ _).trans e67
  have e77 : si p7 p7 = 1 := by
    simp [p7,si,dotNeg,x,y,z,one_add_one_eq_two,h2]
  -- Distinct incidence rows certify distinct points.
  have ne12 : p1 ≠ p2 := by
    intro he
    have htst : si p1 p1 = si p2 p1 := congrArg (fun p => si p p1) he
    linarith only [htst,e11,e21]
  have ne13 : p1 ≠ p3 := by
    intro he
    have htst : si p1 p1 = si p3 p1 := congrArg (fun p => si p p1) he
    linarith only [htst,e11,e31]
  have ne14 : p1 ≠ p4 := by
    intro he
    have htst : si p1 p3 = si p4 p3 := congrArg (fun p => si p p3) he
    linarith only [htst,e13,e43]
  have ne15 : p1 ≠ p5 := by
    intro he
    have htst : si p1 p1 = si p5 p1 := congrArg (fun p => si p p1) he
    linarith only [htst,e11,e51]
  have ne16 : p1 ≠ p6 := by
    intro he
    have htst : si p1 p2 = si p6 p2 := congrArg (fun p => si p p2) he
    linarith only [htst,e12,e62]
  have ne17 : p1 ≠ p7 := by
    intro he
    have htst : si p1 p2 = si p7 p2 := congrArg (fun p => si p p2) he
    linarith only [htst,e12,e72]
  have ne23 : p2 ≠ p3 := by
    intro he
    have htst : si p2 p2 = si p3 p2 := congrArg (fun p => si p p2) he
    linarith only [htst,e22,e32]
  have ne24 : p2 ≠ p4 := by
    intro he
    have htst : si p2 p1 = si p4 p1 := congrArg (fun p => si p p1) he
    linarith only [htst,e21,e41]
  have ne25 : p2 ≠ p5 := by
    intro he
    have htst : si p2 p3 = si p5 p3 := congrArg (fun p => si p p3) he
    linarith only [htst,e23,e53]
  have ne26 : p2 ≠ p6 := by
    intro he
    have htst : si p2 p1 = si p6 p1 := congrArg (fun p => si p p1) he
    linarith only [htst,e21,e61]
  have ne27 : p2 ≠ p7 := by
    intro he
    have htst : si p2 p1 = si p7 p1 := congrArg (fun p => si p p1) he
    linarith only [htst,e21,e71]
  have ne34 : p3 ≠ p4 := by
    intro he
    have htst : si p3 p1 = si p4 p1 := congrArg (fun p => si p p1) he
    linarith only [htst,e31,e41]
  have ne35 : p3 ≠ p5 := by
    intro he
    have htst : si p3 p2 = si p5 p2 := congrArg (fun p => si p p2) he
    linarith only [htst,e32,e52]
  have ne36 : p3 ≠ p6 := by
    intro he
    have htst : si p3 p1 = si p6 p1 := congrArg (fun p => si p p1) he
    linarith only [htst,e31,e61]
  have ne37 : p3 ≠ p7 := by
    intro he
    have htst : si p3 p1 = si p7 p1 := congrArg (fun p => si p p1) he
    linarith only [htst,e31,e71]
  have ne45 : p4 ≠ p5 := by
    intro he
    have htst : si p4 p1 = si p5 p1 := congrArg (fun p => si p p1) he
    linarith only [htst,e41,e51]
  have ne46 : p4 ≠ p6 := by
    intro he
    have htst : si p4 p2 = si p6 p2 := congrArg (fun p => si p p2) he
    linarith only [htst,e42,e62]
  have ne47 : p4 ≠ p7 := by
    intro he
    have htst : si p4 p2 = si p7 p2 := congrArg (fun p => si p p2) he
    linarith only [htst,e42,e72]
  have ne56 : p5 ≠ p6 := by
    intro he
    have htst : si p5 p1 = si p6 p1 := congrArg (fun p => si p p1) he
    linarith only [htst,e51,e61]
  have ne57 : p5 ≠ p7 := by
    intro he
    have htst : si p5 p1 = si p7 p1 := congrArg (fun p => si p p1) he
    linarith only [htst,e51,e71]
  have ne67 : p6 ≠ p7 := by
    intro he
    have htst : si p6 p3 = si p7 p3 := congrArg (fun p => si p p3) he
    linarith only [htst,e63,e73]
  have hmem1 : p1 ∉ ({p2,p3,p4,p5,p6,p7} : Finset (Pt K)) := by simp [ne12,ne13,ne14,ne15,ne16,ne17]
  have hmem2 : p2 ∉ ({p3,p4,p5,p6,p7} : Finset (Pt K)) := by simp [ne23,ne24,ne25,ne26,ne27]
  have hmem3 : p3 ∉ ({p4,p5,p6,p7} : Finset (Pt K)) := by simp [ne34,ne35,ne36,ne37]
  have hmem4 : p4 ∉ ({p5,p6,p7} : Finset (Pt K)) := by simp [ne45,ne46,ne47]
  have hmem5 : p5 ∉ ({p6,p7} : Finset (Pt K)) := by simp [ne56,ne57]
  have hmem6 : p6 ∉ ({p7} : Finset (Pt K)) := by simp [ne67]
  let D : Finset (Pt K) := {p1,p2,p3,p4,p5,p6,p7}
  refine ⟨D,?_,?_⟩
  · simp only [D,card_insert_of_notMem hmem1, card_insert_of_notMem hmem2, card_insert_of_notMem hmem3, card_insert_of_notMem hmem4, card_insert_of_notMem hmem5, card_insert_of_notMem hmem6,card_singleton]
    <;> decide
  · simp only [D,sum_insert hmem1, sum_insert hmem2, sum_insert hmem3, sum_insert hmem4, sum_insert hmem5, sum_insert hmem6,sum_singleton,
      e11,e12,e13,e14,e15,e16,e17,
      e21,e22,e23,e24,e25,e26,e27,
      e31,e32,e33,e34,e35,e36,e37,
      e41,e42,e43,e44,e45,e46,e47,
      e51,e52,e53,e54,e55,e56,e57,
      e61,e62,e63,e64,e65,e66,e67,
      e71,e72,e73,e74,e75,e76,e77]
    <;> norm_num


private theorem attain (K : Type*) [Field K] [Fintype K] (h I : ℕ)
    (hQ : (h=5 ∧ I=12 ∧ 16≤Fintype.card K) ∨
      (h=6 ∧ I=16 ∧ 25≤Fintype.card K) ∨ (h=7 ∧ I=21 ∧ 36≤Fintype.card K))
    (hD : ∃ D : Finset (Pt K), D.card = h ∧ (∑ i ∈ D, ∑ j ∈ D, si i j) = (I:ℤ)) :
    optimalAt (Fintype.card K*Fintype.card K+Fintype.card K+1-h) := by
  obtain ⟨D,hc,hi⟩ := hD
  let q := Fintype.card K
  let n := q*q+q+1-h
  obtain ⟨B,hs,hf,he⟩ := principal_projective D n (by rw [hc] <;> rfl)
  refine ⟨B,hs,hf,?_⟩
  intro A hA
  have hle : h ≤ q*q+q+1 := by unfold q; omega
  have hn : (n:ℤ) = (q:ℤ)*q+q+1-h := by
    unfold n
    rw [Nat.cast_sub hle]
    push_cast
    <;> rfl
  have hu := numerical_bound A hA q h I hn (by unfold q; omega)
  rw [hc,hi] at he
  apply Int.ofNat_le.mp
  change E A ≤ E B
  rw [he]
  exact hu

private theorem field_cases (K : Type*) [Field K] [Fintype K] (h : ℕ)
    (hs : (h=5 ∧ 16≤Fintype.card K) ∨ (h=6 ∧ 25≤Fintype.card K) ∨
      (h=7 ∧ 36≤Fintype.card K ∧ (2:K)=0)) :
    optimalAt (Fintype.card K*Fintype.card K+Fintype.card K+1-h) := by
  rcases hs with ⟨rfl,hq⟩ | ⟨rfl,hq⟩ | ⟨rfl,hq,ht⟩
  · apply attain K 5 12 (Or.inl ⟨rfl,rfl,hq⟩)
    simpa using five K (by omega)
  · apply attain K 6 16 (Or.inr (Or.inl ⟨rfl,rfl,hq⟩))
    by_cases ht : (2:K)=0
    · simpa using binarySix K ht
    · simpa using oddSix K ht
  · apply attain K 7 21 (Or.inr (Or.inr ⟨rfl,rfl,hq⟩))
    simpa using binarySeven K ht

private theorem prime_cases (p k h : ℕ) (hp : p.Prime) (hk : 0<k)
    (hs : (h=5 ∧ 16≤p^k) ∨ (h=6 ∧ 25≤p^k) ∨ (h=7 ∧ 36≤p^k ∧ p=2)) :
    optimalAt (p^k*p^k+p^k+1-h) := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  letI : Fintype (GaloisField p k) := Fintype.ofFinite _
  have hc : Fintype.card (GaloisField p k) = p^k := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p k (by omega)
  rw [← hc]
  apply field_cases
  rw [hc]
  rcases hs with h5 | h6 | ⟨hh,hq,hp2⟩
  · exact Or.inl h5
  · exact Or.inr (Or.inl h6)
  · refine Or.inr (Or.inr ⟨hh,hq,?_⟩)
    have hz : (p : GaloisField p k) = 0 := CharP.cast_eq_zero _ p
    have he := congrArg (fun m : ℕ => (m : GaloisField p k)) hp2
    simpa using he.symm.trans hz

end Helpers

theorem main : H1 → H2 → OMA.R_oeis_a072567_R1.H2 := by
  intro h1 h2 n hn hold
  by_cases hn2 : 2 < n
  · by_cases hc : ∃ p k h : ℕ, p.Prime ∧ 0 < k ∧
        (h ≤ 6 ∨ (p = 2 ∧ h = 7)) ∧ n = p^k*p^k+p^k+1-h
    · obtain ⟨p,k,h,hp,hk,hh,rfl⟩ := hc
      have hlarge : 4 < h := by
        by_contra! he
        exact hold ⟨p,k,h,hp,hk,he,rfl⟩
      rcases hh with hh | ⟨hp2,rfl⟩
      · rcases (show h=5 ∨ h=6 by omega) with rfl | rfl
        · by_cases hq : p^k < 16
          · exact h1 _ hn2 hold ⟨p,k,hp,hk,Or.inl ⟨hq,rfl⟩⟩
          · exact prime_cases p k 5 hp hk (Or.inl ⟨rfl,by omega⟩)
        · by_cases hq : p^k < 25
          · exact h1 _ hn2 hold ⟨p,k,hp,hk,Or.inr (Or.inl ⟨hq,rfl⟩)⟩
          · exact prime_cases p k 6 hp hk (Or.inr (Or.inl ⟨rfl,by omega⟩))
      · by_cases hq : p^k < 36
        · exact h1 _ hn2 hold ⟨p,k,hp,hk,Or.inr (Or.inr ⟨hp2,hq,rfl⟩)⟩
        · exact prime_cases p k 7 hp hk (Or.inr (Or.inr ⟨rfl,by omega,hp2⟩))
    · exact h2 n hn2 hc
  · rcases (show n=1 ∨ n=2 by omega) with rfl | rfl
    · exact oneBoard
    · exact twoBoard

end OMA.R_oeis_a072567_R1_H2_R1
