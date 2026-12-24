import OMAStatements.S_kagey_017_rook_moves
import Mathlib

-- Credit: @pankajarm
-- Peter Kagey's Problem 17, rook question. Statement by @eltociear.
-- Each oriented line loses its initial empty cells and its occupied cells.
-- K is a doubled demand from that end. The first rook covers the shortfall,
-- and the total charged to a rook is bounded by eight in doubled units.
open OMA.S_kagey_017_rook_moves
open Finset
namespace RookExtremum

def K (n i : ℕ) := min (min 8 (n+1)) (min (4+2*i) (4+2*(n-1-i)))
def charge (n i j : ℕ) := K n i - 2*j + (K n i - 2*(n-1-j))
lemma side_bound (n i j : ℕ) (hi : i < n) (hj : j < n) :
    charge n i j ≤ max (K n i - 2*min j (n-1-j)) 4 := by
  have h : K n i ≤ n+1 := by unfold K;omega
  unfold charge
  omega
lemma cap (n i j : ℕ) (hi : i < n) (hj : j < n) :
    charge n i j + charge n j i ≤ 8 := by
  have ah := side_bound n i j hi hj
  have bh := side_bound n j i hj hi
  have hu : K n i ≤ 4+2*(min i (n-1-i)) := by unfold K;omega
  have hv : K n j ≤ 4+2*(min j (n-1-j)) := by unfold K;omega
  have hi' : K n i ≤ 8 := by unfold K;omega
  have hj' : K n j ≤ 8 := by unfold K;omega
  have hx : K n i ≤ n+1 := by unfold K;omega
  have hy : K n j ≤ n+1 := by unfold K;omega
  unfold charge
  omega

variable {n : ℕ}
def gapL (A : Finset (Fin n)) := if h : A.Nonempty then (A.min' h).val else n
def gapR (A : Finset (Fin n)) := if h : A.Nonempty then n-1-(A.max' h).val else n
def score (A : Finset (Fin n)) := 2*n - (2*A.card + gapL A + gapR A)
def slide (A : Finset (Fin n)) (a b : Fin n) :=
  a ∈ A ∧ b ∉ A ∧ ∀ c, between a c b → c ∉ A
open Classical in
noncomputable def bit (P : Prop) : ℕ := if P then 1 else 0

-- Each reachable destination has exactly one closest rook on that side.
lemma leftCount (A : Finset (Fin n)) (b : Fin n) :
    (∑ a, bit (slide A a b ∧ a < b)) =
    bit (b ∉ A ∧ ∃ a ∈ A, a < b) := by
  classical
  let s := A.filter (fun a => a < b)
  by_cases h : b ∉ A ∧ ∃ a ∈ A, a < b
  · have hs : s.Nonempty := by obtain ⟨a,ha,hb⟩ := h.2; exact ⟨a,mem_filter.mpr ⟨ha,hb⟩⟩
    let m := s.max' hs
    have hm : m ∈ A ∧ m < b := mem_filter.mp (s.max'_mem hs)
    have hc : slide A m b := by
      refine ⟨hm.1,h.1,?_⟩
      intro c hc ha
      have ht : m < c ∧ c < b := by unfold between at hc;omega
      exact ht.1.not_ge (le_max' s c (mem_filter.mpr ⟨ha,ht.2⟩))
    rw [sum_eq_single m]
    · simp [bit,h,hc,hm.2]
    · intro a _ hn
      have hh : ¬(slide A a b ∧ a < b) := by
        rintro ⟨hk,hl⟩
        have hl' : a < m := lt_of_le_of_ne (le_max' s a (mem_filter.mpr ⟨hk.1,hl⟩)) hn
        exact hk.2.2 m (Or.inl ⟨hl',hm.2⟩) hm.1
      simp [bit,hh]
    · simp
  · have hz : ∀ a, ¬ (slide A a b ∧ a < b) := by
      rintro a ⟨ha,hl⟩
      exact h ⟨ha.2.1,a,ha.1,hl⟩
    simp [bit,hz,h]
lemma rightCount (A : Finset (Fin n)) (b : Fin n) :
    (∑ a, bit (slide A a b ∧ b < a)) =
    bit (b ∉ A ∧ ∃ a ∈ A, b < a) := by
  classical
  let s := A.filter (fun a => b < a)
  by_cases h : b ∉ A ∧ ∃ a ∈ A, b < a
  · have hs : s.Nonempty := by obtain ⟨a,ha,hb⟩ := h.2; exact ⟨a,mem_filter.mpr ⟨ha,hb⟩⟩
    let m := s.min' hs
    have hm : m ∈ A ∧ b < m := mem_filter.mp (s.min'_mem hs)
    have hc : slide A m b := by
      refine ⟨hm.1,h.1,?_⟩
      intro c hc ha
      have ht : b < c ∧ c < m := by unfold between at hc;omega
      exact ht.2.not_ge (min'_le s c (mem_filter.mpr ⟨ha,ht.1⟩))
    rw [sum_eq_single m]
    · simp [bit,h,hc,hm.2]
    · intro a _ hn
      have hh : ¬(slide A a b ∧ b < a) := by
        rintro ⟨hk,hl⟩
        have hl' : m < a := lt_of_le_of_ne (min'_le s a (mem_filter.mpr ⟨hk.1,hl⟩)) (Ne.symm hn)
        exact hk.2.2 m (Or.inr ⟨hm.2,hl'⟩) hm.1
      simp [bit,hh]
    · simp
  · have hz : ∀ a, ¬ (slide A a b ∧ b < a) := by
      rintro a ⟨ha,hl⟩
      exact h ⟨ha.2.1,a,ha.1,hl⟩
    simp [bit,hz,h]

lemma bit_sum (A : Finset (Fin n)) : (∑ b, bit (b ∈ A)) = A.card := by
  classical
  have hh : univ.filter (fun i => i ∈ A) = A := by ext;simp
  unfold bit
  convert (card_filter (fun i => i ∈ A) univ).symm.trans (congrArg card hh) using 1
  apply sum_congr rfl;intro i _;by_cases hi : i ∈ A <;> simp [hi]

lemma gap_l (A : Finset (Fin n)) :
    (∑ b, bit (b ∉ A ∧ ∃ a ∈ A, a < b)) + A.card + gapL A = n := by
  classical
  by_cases h : A.Nonempty
  · let m := A.min' h
    have hgap : gapL A = (Iio m).card := by rw [Fin.card_Iio];simp [gapL,h,m]
    rw [hgap,← bit_sum,← bit_sum,← sum_add_distrib,← sum_add_distrib]
    suffices hh : ∀ b : Fin n, bit (b ∉ A ∧ ∃ a ∈ A, a < b) + bit (b ∈ A) + bit (b ∈ Iio m) = 1 by
      simp only [hh];simp
    intro b
    have hiff : (∃ a ∈ A, a < b) ↔ m < b := by
      constructor
      · rintro ⟨a,ha,hb⟩;exact lt_of_le_of_lt (A.min'_le a ha) hb
      · exact fun hb => ⟨m,A.min'_mem h,hb⟩
    have hmin : b ∈ A → m ≤ b := fun ha => A.min'_le b ha
    have hmem : b = m → b ∈ A := by rintro rfl;exact A.min'_mem h
    simp only [bit,hiff,mem_Iio]
    by_cases ha : b ∈ A
    · have hb := hmin ha;simp [ha,not_lt.mpr hb]
    · have hb : b ≠ m := fun he => ha (hmem he)
      rcases lt_or_gt_of_ne hb with ht|ht <;> simp [ha,ht,ht.not_gt]
  · have he := not_nonempty_iff_eq_empty.mp h
    subst A;simp [gapL,bit]

lemma gap_r (A : Finset (Fin n)) :
    (∑ b, bit (b ∉ A ∧ ∃ a ∈ A, b < a)) + A.card + gapR A = n := by
  classical
  by_cases h : A.Nonempty
  · let m := A.max' h
    have hgap : gapR A = (Ioi m).card := by rw [Fin.card_Ioi];simp [gapR,h,m]
    rw [hgap,← bit_sum,← bit_sum,← sum_add_distrib,← sum_add_distrib]
    suffices hh : ∀ b : Fin n, bit (b ∉ A ∧ ∃ a ∈ A, b < a) + bit (b ∈ A) + bit (b ∈ Ioi m) = 1 by
      simp only [hh];simp
    intro b
    have hiff : (∃ a ∈ A, b < a) ↔ b < m := by
      constructor
      · rintro ⟨a,ha,hb⟩;exact lt_of_lt_of_le hb (A.le_max' a ha)
      · exact fun hb => ⟨m,A.max'_mem h,hb⟩
    have hmin : b ∈ A → b ≤ m := fun ha => A.le_max' b ha
    have hmem : b = m → b ∈ A := by rintro rfl;exact A.max'_mem h
    simp only [bit,hiff,mem_Ioi]
    by_cases ha : b ∈ A
    · have hb := hmin ha;simp [ha,not_lt.mpr hb]
    · have hb : b ≠ m := fun he => ha (hmem he)
      rcases lt_or_gt_of_ne hb with ht|ht <;> simp [ha,ht,ht.not_gt]
  · have he := not_nonempty_iff_eq_empty.mp h
    subst A;simp [gapR,bit]



lemma line_formula (A : Finset (Fin n)) :
    (∑ a, ∑ b, bit (slide A a b)) = score A ∧
    score A + 2*A.card+gapL A+gapR A = 2*n := by
  have h : ∀ a b, bit (slide A a b) = bit (slide A a b ∧ a < b)+bit (slide A a b ∧ b < a) := by
    intro a b
    rcases lt_trichotomy a b with h|h|h
    · simp [h,h.not_gt];simp [bit]
    · subst b;have hn : ¬slide A a a := fun k => k.2.1 k.1
      simp [bit,hn]
    · simp [h,h.not_gt];simp [bit]
  rw [sum_comm]
  simp only [h,sum_add_distrib,leftCount,rightCount,score]
  have h₁ := gap_l A
  have h₂ := gap_r A
  omega

def rows (S : Finset (Fin n × Fin n)) (i : Fin n) := univ.filter fun j => (i,j) ∈ S
def cols (S : Finset (Fin n × Fin n)) (i : Fin n) := univ.filter fun j => (j,i) ∈ S

lemma split_moves (S : Finset (Fin n × Fin n)) (i j k l : Fin n) :
    bit (LegalMove S (i,j) (k,l)) =
      (if i = k then bit (slide (rows S i) j l) else 0) +
      (if j = l then bit (slide (cols S j) i k) else 0) := by
  by_cases h : i = k <;> by_cases h' : j = l
  · subst k;subst l
    have hn : ¬LegalMove S (i,j) (i,j) := fun t => t.2.1 t.1
    have hm : ∀ A : Finset (Fin n), ∀ a, ¬slide A a a := fun _ _ t => t.2.1 t.1
    simp [bit,hn,hm]
  · subst k;simp [LegalMove,slide,rows,h']
  · subst l;simp [LegalMove,slide,cols,h]
  · simp [bit,LegalMove,h,h']

lemma score_formula (S : Finset (Fin n × Fin n)) :
    moveCount n S = (∑ i, score (rows S i)) + ∑ j, score (cols S j) := by
  classical
  have hh : moveCount n S = ∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n, bit (LegalMove S p q) := by
    rw [moveCount,card_filter,Fintype.sum_prod_type];rfl
  rw [hh]
  simp only [Fintype.sum_prod_type,split_moves,sum_add_distrib]
  congr 1
  · apply sum_congr rfl
    intro i _
    rw [← (line_formula (rows S i)).1]
    apply sum_congr rfl
    intro j _
    rw [sum_comm]
    simp
  · rw [sum_comm]
    simp only [sum_ite_eq,mem_univ,if_true]
    exact sum_congr rfl fun j _ => (line_formula (cols S j)).1


lemma line_bound (A : Finset (Fin n)) (i : Fin n) :
    2*score A + 4*A.card + 2*K n i ≤ 4*n + ∑ j ∈ A, charge n i j.val := by
  have h := (line_formula A).2
  have h₁ : K n i ≤ 2*gapL A + ∑ j ∈ A, (K n i - 2*j.val) := by
    by_cases he : A.Nonempty
    · have hh := single_le_sum (f:=fun j : Fin n => K n i - 2*j.val)
        (fun j _ => Nat.zero_le _) (A.min'_mem he)
      rw [gapL,dif_pos he]
      omega
    · rw [gapL,dif_neg he]
      unfold K;omega
  have h₂ : K n i ≤ 2*gapR A + ∑ j ∈ A, (K n i - 2*(n-1-j.val)) := by
    by_cases he : A.Nonempty
    · have hh := single_le_sum (f:=fun j : Fin n => K n i - 2*(n-1-j.val))
        (fun j _ => Nat.zero_le _) (A.max'_mem he)
      rw [gapR,dif_pos he]
      omega
    · rw [gapR,dif_neg he]
      unfold K;omega
  unfold charge
  rw [sum_add_distrib]
  omega

lemma line_total (A : Fin n → Finset (Fin n)) :
    2*(∑ i, score (A i)) + 4*(∑ i, (A i).card) + 2*(∑ i : Fin n, K n i)
 ≤ 4*n*n + ∑ i, ∑ j ∈ A i, charge n i j.val := by
  have h := sum_le_sum (s:=univ) (fun i _ => line_bound (A i) i)
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at h
  rw [show 4*n*n = 4*(n*n) by ring];exact h

lemma board_bound (S : Finset (Fin n × Fin n)) :
    2*moveCount n S + 4*(∑ i : Fin n, K n i) ≤ 8*n*n := by
  have hr := line_total (rows S)
  have hc := line_total (cols S)
  have h : (∑ i, ∑ j ∈ rows S i, charge n i j.val) + (∑ i, ∑ j ∈ cols S i, charge n i j.val)
 ≤ 4*(∑ i, (rows S i).card) + 4*(∑ i, (cols S i).card) := by
    unfold rows cols
    simp only [sum_filter,card_filter]
    rw [sum_comm (f:=fun i j => if (j,i) ∈ S then charge n i j.val else 0),
      sum_comm (f:=fun i j => if (j,i) ∈ S then (1:ℕ) else 0)]
    simp only [mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    by_cases hm : (i,j) ∈ S
    · simp only [if_pos hm];exact cap n i j i.isLt j.isLt
    · simp [hm]
  rw [score_formula]
  linarith


lemma cost_big (h : 7 ≤ n) : (∑ i : Fin n, K n i)+12 = 8*n := by
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  let c : Fin n := ⟨n-2,by omega⟩
  let d : Fin n := ⟨n-1,by omega⟩
  have eq : ∀ i : Fin n, K n i + (if i = a then 4 else 0) + (if i = b then 2 else 0)
      + (if i = c then 2 else 0) + (if i = d then 4 else 0) = 8 := by
    intro i
    simp only [K,a,b,c,d,Fin.ext_iff]
    split_ifs <;> omega
  have ht := sum_congr (s₁:=univ) rfl (fun i _ => eq i)
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,if_true,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at ht
  omega

lemma target_eq (h : 1 ≤ n) :
    2*answer n + 4*(∑ i : Fin n, K n i) = 8*n*n := by
  by_cases hl : 7 ≤ n
  · have hh : answer n = 4*(n-2)^2+8 := by unfold answer;split_ifs <;> omega
    rw [hh]
    have hk := cost_big hl
    have he : n = n-2+2 := by omega
    rw [he] at hk ⊢
    simp only [Nat.add_sub_cancel]
    rw [← he] at hk ⊢
    nlinarith [show n = n-2+2 by omega]
  · have hn : n ≤ 6 := by omega
    interval_cases n <;> decide

theorem upper (S : Finset (Fin n × Fin n)) (h : 1 ≤ n) : moveCount n S ≤ answer n := by
  have hh := board_bound S
  have he := target_eq h
  omega


lemma score_ge (A : Finset (Fin n)) (a b : Fin n) (ha : a ∈ A) (hb : b ∈ A) :
    2*n ≤ score A + 2*A.card + a.val + (n-1-b.val) := by
  have h := (line_formula A).2
  have he : A.Nonempty := ⟨a,ha⟩
  rw [gapL,gapR,dif_pos he,dif_pos he] at h
  have h₁ := A.min'_le a ha
  have h₂ := A.le_max' b hb
  omega

-- Occupy the border except for the four corners.
lemma attain_big (h : 7 ≤ n) : ∃ S, answer n ≤ moveCount n S := by
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  let c : Fin n := ⟨n-2,by omega⟩
  let d : Fin n := ⟨n-1,by omega⟩
  let E : Finset (Fin n) := {a,d}
  let I := univ \ E
  let S := (E ×ˢ I) ∪ (I ×ˢ E)
  have had : a ≠ d := by simp [a,d,Fin.ext_iff];omega
  have he : E.card = 2 := by simp [E,had]
  have hi : I.card = n-2 := by simp [I,card_sdiff_of_subset,he]
  have hb : b ∈ I := by simp [I,E,b,a,d,Fin.ext_iff];omega
  have hc : c ∈ I := by simp [I,E,c,a,d,Fin.ext_iff];omega
  have hs : 2 ≤ score I := by
    have ht := score_ge I b c hb hc
    dsimp [b,c] at ht
    omega
  have hf : 2*n ≤ score E + 4 := by
    have ht := score_ge E a d (by simp [E]) (by simp [E])
    dsimp [a,d] at ht
    omega
  have hr (i : Fin n) : rows S i = if i ∈ E then I else E := by
    ext j;by_cases hj : i ∈ E <;> simp [rows,S,I,hj]
  have ht (i : Fin n) : cols S i = rows S i := by
    ext j;simp [cols,rows,S];tauto
  have hb' : ∀ i : Fin n, 2*n-4 ≤ score (rows S i) + (if i ∈ E then 2*n-6 else 0) := by
    intro i;rw [hr];split <;> omega
  have hj := sum_le_sum (s:=univ) fun i _ => hb' i
  rw [sum_add_distrib,← sum_filter] at hj
  have he' : univ.filter (fun i => i ∈ E) = E := by ext;simp
  rw [he',sum_const,sum_const,card_univ,Fintype.card_fin,he,smul_eq_mul,smul_eq_mul] at hj
  refine ⟨S,?_⟩
  rw [score_formula]
  simp only [ht]
  have h0 : answer n = 4*(n-2)^2+8 := by unfold answer;split_ifs <;> omega
  rw [h0]
  have h1 : 2*n-4+4 = 2*n := by omega
  have h2 : 2*n-6+6 = 2*n := by omega
  have h3 : n-2+2 = n := by omega
  nlinarith [congrArg (fun t : ℕ => n*t) h1,congrArg (fun t : ℕ => t^2) h3]

-- Smaller boards use the exact line formula on specific placements.
lemma small1 : ∃ S, answer 1 ≤ moveCount 1 S := by
  refine ⟨∅,?_⟩;rw [score_formula];decide
lemma small2 : ∃ S, answer 2 ≤ moveCount 2 S := by
  refine ⟨{(0,0),(1,1)},?_⟩;rw [score_formula];decide
lemma small3 : ∃ S, answer 3 ≤ moveCount 3 S := by
  refine ⟨{(0,0),(1,1),(2,2)},?_⟩;rw [score_formula];decide
lemma small4 : ∃ S, answer 4 ≤ moveCount 4 S := by
  refine ⟨{(0,0),(0,3),(1,1),(2,2),(3,0),(3,3)},?_⟩;rw [score_formula];decide
lemma small5 : ∃ S, answer 5 ≤ moveCount 5 S := by
  refine ⟨{(0,0),(0,3),(1,1),(1,4),(2,2),(3,3),(4,0),(4,4)},?_⟩;rw [score_formula];decide
lemma small6 : ∃ S, answer 6 ≤ moveCount 6 S := by
  refine ⟨{(0,0),(0,4),(1,1),(1,5),(2,2),(3,3),(4,0),(4,4),(5,1),(5,5)},?_⟩
  rw [score_formula];decide

end RookExtremum

open RookExtremum in
theorem OMA.solution : type_of% @OMA.S_kagey_017_rook_moves.main := by
  intro n h
  have hex : ∃ S, answer n ≤ moveCount n S := by
    by_cases he : 7 ≤ n
    · exact attain_big he
    have hl : n ≤ 6 := by omega
    interval_cases n
    · exact small1
    · exact small2
    · exact small3
    · exact small4
    · exact small5
    · exact small6
  obtain ⟨S,hS⟩ := hex
  refine ⟨⟨S,le_antisymm (upper S h) hS⟩,?_⟩
  rintro _ ⟨T,rfl⟩
  exact upper T h
