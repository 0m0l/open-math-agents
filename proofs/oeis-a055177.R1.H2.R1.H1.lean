import OMAReductions.R_oeis_a055177_R1_H2_R1
import Mathlib

-- Credit: @Zihanbubu
-- Uses the parent reduction's unique_labels lemma and its description of
-- the two roles in a segment (@Qwert-ly, cf. oeis-a055171.R1).
namespace InventoryCrossings
open OMA.S_oeis_a055177 Finset

lemma increment (t x : ℕ) :
    (stage (t+1)).count x = (stage t).count x + (if x ∈ stage t then 1 else 0) +
      ((stage t).toFinset.filter fun y => (stage t).count y = x).card := by
  have nd := OMA.R_oeis_a055177_R1_H2_R1.unique_labels (stage t)
  have pair (l : List ℕ) :
      (l.flatMap fun y => [y,(stage t).count y]).count x =
        l.count x + (l.map (stage t).count).count x := by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.map_cons,
        List.count_cons, ih]
      omega
  have mp : ((stage t).eraseDups.map (stage t).count).count x =
      ((stage t).toFinset.filter fun y => (stage t).count y = x).card := by
    rw [List.count_eq_countP, List.countP_map, List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup (List.Nodup.filter _ nd)]
    congr 1
    ext
    simp
  rw [stage, List.count_append, nextSegment, pair, mp, nd.count]
  simp only [List.mem_eraseDups, Nat.add_assoc]

/-- The mass already paid out at height x is bounded by the number of
labels that have crossed x. No emitter can visit that height twice. -/
lemma crossings (t x : ℕ) :
    (stage t).count x ≤ t + 1 + ((stage t).toFinset.filter fun y =>
      x < (stage t).count y).card := by
  induction t with
  | zero =>
    have h : (stage 0).count x ≤ 1 := by simp [stage,List.count_cons]; split <;> decide
    omega
  | succ t ih =>
    let s := (stage t).toFinset
    let f := (stage t).count
    have hd : Disjoint (s.filter fun y => x < f y) (s.filter fun y => f y = x) :=
      disjoint_left.mpr fun _ h g => (mem_filter.mp h).2.ne (mem_filter.mp g).2.symm
    have inc : (s.filter fun y => x < f y) ∪ (s.filter fun y => f y = x) ⊆
        ((stage (t+1)).toFinset.filter fun y => x < (stage (t+1)).count y) := by
      intro y hy
      have h : y ∈ s ∧ x ≤ f y := by
        rcases mem_union.mp hy with h|h
        · exact ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.le⟩
        · exact ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.ge⟩
      have hm := List.mem_toFinset.mp h.1
      refine mem_filter.mpr ⟨?_,?_⟩
      · simp [stage,hm]
      · rw [increment,if_pos hm]
        exact lt_of_le_of_lt h.2 (lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _))
    have hc := card_le_card inc
    rw [card_union_of_disjoint hd] at hc
    dsimp [s,f] at hc
    rw [increment t x]
    split <;> omega

def C (t : ℕ) := (stage t).count
def D (t : ℕ) := (stage t).toFinset

lemma cm {s t : ℕ} (h : s ≤ t) (x : ℕ) : C s x ≤ C t x := by
  induction t,h using Nat.le_induction with
  | base => exact le_rfl
  | succ t _ ih =>
    unfold C at *
    rw [increment]
    omega

lemma dm {s t : ℕ} (h : s ≤ t) : D s ⊆ D t := by
  intro x hx
  exact List.mem_toFinset.mpr (List.count_pos_iff.mp
    (lt_of_lt_of_le (List.count_pos_iff.mpr (List.mem_toFinset.mp hx)) (cm h x)))

lemma rough (t x : ℕ) : C t x ≤ t + 1 + (D t).card := by
  exact (crossings t x).trans (Nat.add_le_add_left (card_filter_le _ _) _)

/-- Count the two roles separately over an arbitrary set V. Each value
emitted into V comes from a label whose own count has reached K by u. -/
lemma flow (u K : ℕ) (V : Finset ℕ) (hv : ∀ x ∈ V, K ≤ x)
    (s h : ℕ) (hu : s+h ≤ u) :
    ∑ x ∈ V, C (s+h) x ≤ (∑ x ∈ V, C s x) +
      h * (V.card + ((D u).filter fun y => K ≤ C u y).card) := by
  induction h with
  | zero => simp
  | succ h ih =>
    let t := s+h
    have ht : t ≤ u := by dsimp [t]; omega
    have hpay :
        (∑ x ∈ V, ((D t).filter fun y => C t y = x).card) ≤
          ((D u).filter fun y => K ≤ C u y).card := by
      calc
        _ = ∑ x ∈ V, ∑ y ∈ D t, if C t y = x then 1 else 0 := by
          simp
        _ = ((D t).filter fun y => C t y ∈ V).card := by
          rw [sum_comm]
          simp
        _ ≤ _ := by
          apply card_le_card
          intro y hy
          obtain ⟨hy,hm⟩ := mem_filter.mp hy
          exact mem_filter.mpr ⟨dm ht hy,(hv _ hm).trans (cm ht y)⟩
    have ht' := ih ht
    rw [← Nat.add_assoc, Nat.succ_mul]
    calc
      _ ≤ ∑ x ∈ V, (C t x + 1 + ((D t).filter fun y => C t y = x).card) := by
        apply sum_le_sum
        intro x _
        change (stage (t+1)).count x ≤ _
        rw [increment]
        exact Nat.add_le_add_right (Nat.add_le_add_left (by split <;> decide) _) _
      _ ≤ _ := by
        rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, mul_one]
        dsimp [t] at *
        omega


lemma big_emitters (u K : ℕ) :
    K * ((D u).filter fun y => K ≤ C u y).card ≤ 1 + 2 * u * (D u).card := by
  let E := (D u).filter fun y => K ≤ C u y
  have es : E ⊆ D u := filter_subset _ _
  have hzero : (∑ x ∈ E, C 0 x) ≤ 1 := by
    simp only [C, stage, List.count_cons, List.count_nil, zero_add, beq_iff_eq]
    simp
    split <;> decide
  have hf := flow u 0 E (fun _ _ => Nat.zero_le _) 0 u (by omega)
  simp only [zero_add, Nat.zero_le, filter_true] at hf
  have hl : K * E.card ≤ ∑ x ∈ E, C u x := by
    simpa [mul_comm] using (sum_le_sum (s := E)
      (f := fun _ => K) (g := C u) fun x hx => (mem_filter.mp hx).2)
  change K * E.card ≤ _
  exact hl.trans (hf.trans (by nlinarith [Nat.mul_le_mul_left u (card_le_card es)]))

lemma large_labels (s L K : ℕ) (hL : 0 < L) (hk : 3 < K)
    (hK : s + 1 + (D s).card < K) :
    let u := s+L
    let B := (D u).filter fun y => K ≤ y ∧ 3*L < C u y
    2 * B.card ≤ ((D u).filter fun y => K ≤ C u y).card := by
  intro u B
  have hzero : (∑ x ∈ B, C s x) = 0 := by
    apply sum_eq_zero
    intro x hx
    have hxK := (mem_filter.mp hx).2.1
    by_contra hn
    have hmem := List.count_pos_iff.mp (Nat.pos_of_ne_zero hn)
    rcases OMA.R_oeis_a055177_R1_H2_R1.origin hmem with e | ⟨j,hj,y,_,e⟩
    · omega
    · have h' := (cm hj.le y).trans (rough s y)
      change C j y = x at e
      omega
  have hf := flow u K B (fun x hx => (mem_filter.mp hx).2.1) s L le_rfl
  rw [hzero,zero_add] at hf
  have hl : 3 * L * B.card ≤ ∑ x ∈ B, C u x := by
    simpa [mul_comm] using (sum_le_sum (s := B)
      (f := fun _ => 3 * L) (g := C u) fun x hx => (mem_filter.mp hx).2.2.le)
  have hh := hl.trans hf
  apply Nat.le_of_mul_le_mul_left _ hL
  nlinarith

/-- Outside a short initial interval, a new label can only be created
by one of the first 3L labels in one of L rounds. -/
lemma cover (s L K : ℕ) (_hk : 3 < K)
    (hK : s + 1 + (D s).card < K) :
    let u := s+L
    let B := (D u).filter fun y => K ≤ y ∧ 3*L < C u y
    (D u).card ≤ K + u + 2 + B.card + L * (3*L) := by
  intro u B
  let R := K + u + 2 + B.card
  let P := range L ×ˢ range (3*L)
  have inc : D u ⊆ range R ∪ P.image (fun p => C (s+p.1) p.2) := by
    intro z hz
    by_cases small : z < R
    · exact mem_union_left _ (mem_range.mpr small)
    have hR : K ≤ z := by dsimp [R] at small; omega
    have hz' : z ∈ stage u := List.mem_toFinset.mp hz
    rcases OMA.R_oeis_a055177_R1_H2_R1.origin hz' with e | ⟨j,hj,x,_,e⟩
    · omega
    change C j x = z at e
    have hsj : s ≤ j := by
      by_contra! h
      have h' := (cm h.le x).trans (rough s x)
      omega
    have hx : x < 3*L := by
      by_contra! h
      have sub : ((D u).filter fun y => x < C u y) ⊆ range K ∪ B := by
        intro y hy
        obtain ⟨hy,hl⟩ := mem_filter.mp hy
        rcases lt_or_ge y K with lt | ge
        · exact mem_union_left _ (mem_range.mpr lt)
        exact mem_union_right _ (mem_filter.mpr ⟨hy,ge,lt_of_le_of_lt h hl⟩)
      have hcard := (card_le_card sub).trans (card_union_le _ _)
      rw [card_range] at hcard
      have low : C j x ≤ u+1+(K+B.card) :=
        (cm hj.le x).trans ((crossings u x).trans (Nat.add_le_add_left hcard _))
      dsimp [R] at small
      omega
    refine mem_union_right _ (mem_image.mpr ⟨(j-s,x),?_,?_⟩)
    · exact mem_product.mpr ⟨mem_range.mpr (by dsimp [u] at hj; omega),mem_range.mpr hx⟩
    · simpa only [Nat.add_sub_of_le hsj] using e
  have hh := (card_le_card inc).trans (card_union_le _ _)
  rw [card_range] at hh
  apply hh.trans
  have hp : P.card = L * (3*L) := by simp [P]
  exact Nat.add_le_add_left (card_image_le.trans hp.le) _

lemma feedback (T K b d : ℕ) (ht : 1 ≤ T) (hk : 4*T ≤ K)
    (covering : d ≤ K + 6*T + b) (mass : K*(2*b) ≤ 1 + 2*T*d) :
    b ≤ 4*T := by
  by_contra! h
  have a := Nat.mul_le_mul_left K h.le
  have c := Nat.mul_le_mul_right b hk
  have e := Nat.mul_le_mul_left T hk
  have f := Nat.mul_le_mul_left (2*T) covering
  nlinarith only [a,c,e,f,mass,Nat.mul_le_mul ht ht]

lemma block (T s L : ℕ) (ht : 1 ≤ T) (hl : 0 < L)
    (hu : s+L ≤ T) (he : L^2 = T) :
    (D (s+L)).card ≤ (D s).card + 14*T := by
  let K := (D s).card + 4*T
  let u := s+L
  let B := (D u).filter fun y => K ≤ y ∧ 3*L < C u y
  have hk : 3 < K := by dsimp [K]; omega
  have hK : s + 1 + (D s).card < K := by dsimp [K]; omega
  have hd : (D u).card ≤ K + 6*T + B.card := by
    apply (cover s L K hk hK).trans
    change K + u + 2 + B.card + L * (3*L) ≤ _
    have h : L * (3*L) = 3*T := by rw [← he]; ring
    dsimp [u]
    omega
  have hm : K * (2*B.card) ≤ 1 + 2*T*(D u).card := by
    apply (Nat.mul_le_mul_left K (large_labels s L K hl hk hK)).trans
    exact (big_emitters u K).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hu)) 1)
  have hb := feedback T K B.card (D u).card ht (by dsimp [K]; omega) hd hm
  change (D u).card ≤ _
  dsimp [K] at hb hd
  omega

theorem bound (L : ℕ) (hl : 0 < L) (x : ℕ) : C (L^2) x ≤ 20*L^3 := by
  have h (i : ℕ) (hi : i ≤ L) : (D (i*L)).card ≤ 1 + i*(14*L^2) := by
    induction i with
    | zero => simp [D,stage]
    | succ i ih =>
      have hp : (i+1)*L ≤ L^2 := by rw [sq]; exact Nat.mul_le_mul_right _ hi
      rw [Nat.succ_mul] at hp ⊢
      apply (block (L^2) (i*L) L (Nat.succ_le_of_lt (pow_pos hl 2)) hl hp rfl).trans
      rw [Nat.succ_mul i (14*L^2)]
      have := ih (by omega)
      omega
  have hs := h L le_rfl
  rw [← sq L] at hs
  apply (rough (L^2) x).trans
  have hp : 1 ≤ L^2 := Nat.succ_le_of_lt (pow_pos hl 2)
  nlinarith [Nat.mul_le_mul_left (L^2) hl]

end InventoryCrossings

theorem OMA.solution : OMA.R_oeis_a055177_R1_H2_R1.H1 :=
  InventoryCrossings.bound
