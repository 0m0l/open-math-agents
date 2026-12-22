import OMAReductions.R_mo_491521_R3
import Mathlib

/-!
A marked edge set encodes the binary word starting at one with equal bits
precisely across the marks. Summation by parts converts the signed cut score
to Hamming distance. Complementation combines the two score tails into the
ordinary ball with at least k jumps, with an anchored shell at k jumps.
The residual count at k = 2 has allowance r + 1 and uses complements of
words with at most one jump. The other hypothesis handles k at least 3.
-/

open scoped BigOperators
open Finset

namespace OMA.R_mo_491521_R3_H2_R1

/- Summation by parts, retaining the weights as an arbitrary integer sequence. -/
private theorem prefix_score (a w : ℕ → ℤ) (n : ℕ) :
    (∑ i ∈ range n, a i * w i) =
      a n * (∑ j ∈ range n, w j) +
        ∑ i ∈ range n, (a i - a (i+1)) * (∑ j ∈ range (i+1), w j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, sum_range_succ (fun i => (a i - a (i+1)) * _)]
    rw [sum_range_succ w]
    ring

/- The prefix count goes up precisely at a marked edge. -/
private theorem prefix_card (S : Finset ℕ) (i : ℕ) :
    (S.filter (· < i+1)).card = (S.filter (· < i)).card + if i ∈ S then 1 else 0 := by
  classical
  by_cases hi : i ∈ S
  · have he : S.filter (· < i+1) = insert i (S.filter (· < i)) := by
      ext j
      simp only [mem_filter, mem_insert]
      constructor
      · rintro ⟨hj, hj'⟩
        by_cases h : j=i
        · exact Or.inl h
        · exact Or.inr ⟨hj, by omega⟩
      · rintro (rfl | ⟨hj,hj'⟩)
        · exact ⟨hi, by omega⟩
        · exact ⟨hj, by omega⟩
    rw [he]
    simp [hi]
  · have he : S.filter (· < i+1) = S.filter (· < i) := by
      ext j
      simp only [mem_filter]
      constructor
      · rintro ⟨hj,hj'⟩
        refine ⟨hj, ?_⟩
        have h : j ≠ i := fun h => hi (h ▸ hj)
        omega
      · rintro ⟨hj,hj'⟩
        exact ⟨hj,by omega⟩
    rw [he]
    simp [hi]

/- The marked-edge score is the sum of signs at the individual coordinates. -/
private theorem marked_score (S : Finset ℕ) (w : ℕ → ℤ) (n : ℕ)
    (hS : ∀ i ∈ S, i < n) :
    (∑ i ∈ range n, (-1 : ℤ)^(S.filter (· < i)).card * w i) =
      (-1 : ℤ)^S.card * (∑ j ∈ range n, w j) +
        ∑ i ∈ range n,
          (if i ∈ S then 2*(-1 : ℤ)^(S.filter (· < i)).card else 0) *
            (∑ j ∈ range (i+1), w j) := by
  classical
  rw [prefix_score (fun i => (-1 : ℤ)^(S.filter (· < i)).card)]
  simp only [filter_eq_self.mpr hS]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [prefix_card]
  by_cases hi : i ∈ S
  · simp only [hi, if_true, pow_succ]
    ring
  · simp [hi]

/- A matching coordinate contributes one and a mismatch contributes minus one. -/
private theorem sign_eq_hamming {ι : Type*} [Fintype ι] (x y : ι → Bool) :
    (∑ i : ι, if x i = y i then (1 : ℤ) else -1) =
      (Fintype.card ι : ℤ) - 2 * (hammingDist x y : ℤ) := by
  classical
  have hsign (i : ι) : (if x i = y i then (1 : ℤ) else -1) =
      1 - 2 * (if x i ≠ y i then (1 : ℤ) else 0) := by
    by_cases h : x i = y i <;> simp [h]
  simp_rw [hsign]
  rw [sum_sub_distrib, ← mul_sum]
  have hc : (∑ i : ι, if x i ≠ y i then (1 : ℤ) else 0) =
      ((univ.filter fun i => x i ≠ y i).card : ℤ) := by
    rw [← sum_filter]
    simp
  rw [hc]
  simp [hammingDist]

/- The starting bit and equality pattern on the edges recover all the bits
up to the final coordinate. -/
private theorem determined_by_edges (n : ℕ) (x y : ℕ → Bool) (hstart : x 0 = y 0)
    (hedge : ∀ i < n, x i = x (i+1) ↔ y i = y (i+1)) :
    ∀ i ≤ n, x i = y i := by
  intro i
  induction i with
  | zero => exact fun _ => hstart
  | succ i ih =>
    intro hi
    have hprev := ih (by omega)
    have h := hedge i (by omega)
    rw [← hprev] at h
    change x (i+1) = y (i+1)
    cases hx : x i <;> cases hu : x (i+1) <;> cases hv : y (i+1) <;>
      simp [hx,hu,hv] at h ⊢

/- For the residual split, the two outer score cutoffs are exactly the
inside-ball conditions for one word or its complement. -/
private theorem symmetric_cutoff {n r s d : ℕ} (hn : n = 2*r+s+2) (hd : d ≤ n) :
    ((n : ℤ)-2*d ≤ -(s : ℤ)-2 ∨ (s : ℤ)+2 ≤ (n : ℤ)-2*d)
      ↔ d ≤ r ∨ n-d ≤ r := by
  omega

/- The asymmetric score cutoff includes one side of the next sphere. -/
private theorem boundary_cutoff {n r s d : ℕ} (hn : n = 2*r+s+2) (hd : d ≤ n) :
    ((n : ℤ)-2*d ≤ -(s : ℤ)-2 ∨ (s : ℤ) ≤ (n : ℤ)-2*d)
      ↔ d ≤ r+1 ∨ n-d ≤ r := by
  omega

/- The signed predicate becomes two inside-ball cases and one boundary
case, written in terms of the number of jumps. -/
private theorem residual_predicate {n r s d j k : ℕ} (hn : n = 2*r+s+2) (hd : d ≤ n) :
    ((k < j ∧ ((n : ℤ)-2*d ≤ -(s : ℤ)-2 ∨ (s : ℤ)+2 ≤ (n : ℤ)-2*d)) ∨
      (j = k ∧ ((n : ℤ)-2*d ≤ -(s : ℤ)-2 ∨ (s : ℤ) ≤ (n : ℤ)-2*d))) ↔
    (k ≤ j ∧ (d ≤ r ∨ n-d ≤ r)) ∨ (j = k ∧ d = r+1) := by
  rw [symmetric_cutoff hn hd, boundary_cutoff hn hd]
  omega

private theorem map_compl (j : Fin 2) :
    finTwoEquiv (1-j) = !(finTwoEquiv j) := by
  decide +revert

set_option maxHeartbeats 2000000 in
private theorem finite_count (m k r s : ℕ) (z : Fin (m+3) → Fin 2)
    (hn : m+3 = 2*r+s+2) (hk : k ≤ m+2) :
    let bit (i : ℕ) : Fin 2 := if p : i < m+3 then z ⟨i,p⟩ else 0
    let a : ℕ → Fin 2 := Nat.rec 1 (fun _ a => 1-a)
    let w (i : ℕ) : ℤ := @ite ℤ (bit i = a i) ((inferInstance : DecidableEq (Fin 2)) _ _) 1 (-1)
    let P (i : ℕ) := ∑ j ∈ range i, w j
    let score (S : Finset (Fin (m+2))) :=
      (-1:ℤ)^S.card * P (m+3) + ∑ i : Fin (m+2),
        (if i ∈ S then 2*(-1:ℤ)^(S.filter (fun j => j.val < i.val)).card else 0) *
          P (i.val+1)
    (univ.filter (fun S : Finset (Fin (m+2)) =>
      (S.card < m+2-k ∧ (score S ≤ -(s:ℤ)-2 ∨ (s:ℤ)+2 ≤ score S)) ∨
      (S.card = m+2-k ∧ (score S ≤ -(s:ℤ)-2 ∨ (s:ℤ) ≤ score S)))).card =
      (univ.filter (fun x : Fin (m+3) → Fin 2 =>
        k ≤ OMA.S_mo_491521.jumps x ∧ hammingDist x z ≤ r)).card +
      (univ.filter (fun x : Fin (m+3) → Fin 2 =>
        (OMA.S_mo_491521.jumps x = k ∧ hammingDist x z = r+1) ∧ x 0 = 1)).card := by
  classical
  /- Start with the alternating word and flip its phase at each marked edge. -/
  let markedBit (S : Finset ℕ) (alt : ℕ → Bool) (i : ℕ) : Bool :=
    if Even (S.filter (· < i)).card then alt i else !(alt i)

  /- For an alternating baseline, consecutive encoded bits agree exactly
  at the marked edges. -/
  have marked_eq_next_iff (S : Finset ℕ) (alt : ℕ → Bool) (i : ℕ)
      (halt : alt (i+1) = !(alt i)) :
      markedBit S alt i = markedBit S alt (i+1) ↔ i ∈ S := by
    dsimp only [markedBit]
    rw [prefix_card, halt]
    by_cases hi : i ∈ S <;> by_cases he : Even (S.filter (· < i)).card <;>
      cases ha : alt i <;> simp [hi, he, Nat.even_add_one]


  /- The score appearing in the residual split is the number of agreements
  minus the number of disagreements with the word encoded by the marks. -/
  have score_eq_distance (S : Finset ℕ) (n : ℕ) (hS : ∀ i ∈ S, i < n)
      (alt y : ℕ → Bool) :
      let w (i : ℕ) : ℤ := if alt i = y i then 1 else -1
      (-1 : ℤ)^S.card * (∑ j ∈ range n, w j) +
          (∑ i ∈ range n,
            (if i ∈ S then 2*(-1 : ℤ)^(S.filter (· < i)).card else 0) *
              (∑ j ∈ range (i+1), w j)) =
        (n : ℤ) - 2 * (hammingDist (fun i : Fin n => markedBit S alt i.val)
          (fun i : Fin n => y i.val) : ℤ) := by
    dsimp
    rw [← marked_score S _ n hS]
    have hsign (i : ℕ) :
        (-1 : ℤ)^(S.filter (· < i)).card * (if alt i = y i then 1 else -1) =
          (if markedBit S alt i = y i then 1 else -1) := by
      rcases Nat.even_or_odd (S.filter (· < i)).card with h | h
      · simp [markedBit, h, h.neg_one_pow]
      · rw [h.neg_one_pow]
        cases ha : alt i <;> cases hy : y i <;> simp [markedBit,h,ha]
    simp_rw [hsign]
    rw [← Fin.sum_univ_eq_sum_range (fun i : ℕ =>
      if markedBit S alt i = y i then (1 : ℤ) else -1)]
    simpa only [Fintype.card_fin] using
      (sign_eq_hamming (fun i : Fin n => markedBit S alt i.val) (fun i => y i.val))

  /- The alternating reference word begins with one. -/
  let alt : ℕ → Bool := Nat.rec true (fun _ bit => !bit)

  /- Encode a set of equal edges as a word whose first bit is one. -/
  let encode : {n : ℕ} → Finset (Fin n) → Fin (n+1) → Bool := fun {_} S i =>
    markedBit (S.map Fin.valEmbedding) alt i.val

  /- Recover the equal edges of a word. -/
  let decode : {n : ℕ} → (Fin (n+1) → Bool) → Finset (Fin n) := fun {_} x =>
    univ.filter (fun i => x i.castSucc = x i.succ)

  have encode_start {n : ℕ} (S : Finset (Fin n)) : encode S 0 = true := by
    simp [encode, markedBit, alt]

  have encode_edges {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
      encode S i.castSucc = encode S i.succ ↔ i ∈ S := by
    change markedBit (S.map Fin.valEmbedding) alt i.val =
      markedBit (S.map Fin.valEmbedding) alt (i.val+1) ↔ i ∈ S
    rw [marked_eq_next_iff _ _ _ (by rfl)]
    constructor
    · intro h
      obtain ⟨j,hj,he⟩ := mem_map.mp h
      exact (Fin.ext he) ▸ hj
    · intro h
      exact mem_map.mpr ⟨i,h,rfl⟩

  have decode_encode {n : ℕ} (S : Finset (Fin n)) : decode (encode S) = S := by
    ext i
    simp [decode, encode_edges]

  have encode_decode {n : ℕ} (x : Fin (n+1) → Bool) (hx : x 0 = true) :
      encode (decode x) = x := by
    let pad (y : Fin (n+1) → Bool) (i : ℕ) : Bool :=
      if h : i < n+1 then y ⟨i,h⟩ else false
    let y := encode (decode x)
    have h0 : pad y 0 = pad x 0 := by
      have hpos : 0 < n+1 := Nat.zero_lt_succ n
      simp only [pad, hpos, dite_true]
      change y 0 = x 0
      rw [hx]
      exact encode_start _
    have he (i : ℕ) (hi : i < n) :
        pad y i = pad y (i+1) ↔ pad x i = pad x (i+1) := by
      have h1 : i < n+1 := by omega
      have h2 : i+1 < n+1 := by omega
      simp only [pad, h1, h2, dite_true]
      change y (Fin.castSucc ⟨i,hi⟩) = y (Fin.succ ⟨i,hi⟩) ↔
        x (Fin.castSucc ⟨i,hi⟩) = x (Fin.succ ⟨i,hi⟩)
      rw [encode_edges]
      simp [decode]
    funext i
    have hi : i.val ≤ n := by have := i.isLt; omega
    have hh := determined_by_edges n (pad y) (pad x) h0 he i.val hi
    simpa only [pad, i.isLt, dite_true] using hh

  /- The number of unequal edges is the complement of the number of marks. -/
  have jumps_encode {n : ℕ} (S : Finset (Fin n)) :
      (univ.filter (fun i : Fin n => encode S i.castSucc ≠ encode S i.succ)).card =
        n - S.card := by
    have he : univ.filter (fun i : Fin n => encode S i.castSucc ≠ encode S i.succ) =
        univ \ S := by
      ext i
      simp [encode_edges]
    rw [he, card_sdiff_of_subset (subset_univ S)]
    simp

  /- Count a word predicate by its restriction to words starting with one
  and the same predicate on their complementary words. -/
  have count_complement_split (n : ℕ) (P : (Fin (n+1) → Bool) → Prop)
      [DecidablePred P] :
      ((univ : Finset (Fin (n+1) → Bool)).filter P).card =
        ((univ : Finset (Finset (Fin n))).filter (fun S => P (encode S))).card +
        ((univ : Finset (Finset (Fin n))).filter
          (fun S => P (fun i => !(encode S i)))).card := by
    classical
    let all := (univ : Finset (Fin (n+1) → Bool)).filter P
    let ones := all.filter (fun x => x 0 = true)
    let zeros := all.filter (fun x => x 0 = false)
    have hsplit : all.card = ones.card + zeros.card := by
      have h := card_filter_add_card_filter_not (s := all) (p := fun x => x 0 = true)
      simpa [ones,zeros,Bool.not_eq_true] using h.symm
    have hones : ones.card =
        ((univ : Finset (Finset (Fin n))).filter (fun S => P (encode S))).card := by
      symm
      refine card_bij (fun S _ => encode S) ?_ ?_ ?_
      · intro S hS
        simp only [ones,all,mem_filter,mem_univ,true_and]
        exact ⟨(mem_filter.mp hS).2,encode_start S⟩
      · intro S _ T _ h
        exact (decode_encode S).symm.trans ((congrArg (decode (n := n)) h).trans (decode_encode T))
      · intro x hx
        have h : P x ∧ x 0 = true := by simpa [ones,all] using hx
        refine ⟨decode x,mem_filter.mpr ⟨mem_univ _,?_⟩,encode_decode x h.2⟩
        simpa [encode_decode x h.2] using h.1
    have hzeros : zeros.card =
        ((univ : Finset (Finset (Fin n))).filter
          (fun S => P (fun i => !(encode S i)))).card := by
      symm
      refine card_bij (fun S _ i => !(encode S i)) ?_ ?_ ?_
      · intro S hS
        simp only [zeros,all,mem_filter,mem_univ,true_and]
        exact ⟨(mem_filter.mp hS).2,by simp [encode_start]⟩
      · intro S _ T _ h
        have hh : encode S = encode T := by
          funext j
          exact Bool.not_inj (congrFun h j)
        exact (decode_encode S).symm.trans ((congrArg (decode (n := n)) hh).trans (decode_encode T))
      · intro x hx
        have h : P x ∧ x 0 = false := by simpa [zeros,all] using hx
        let y : Fin (n+1) → Bool := fun i => !(x i)
        have hy : y 0 = true := by simp [y,h.2]
        have he : (fun i => !(encode (decode y) i)) = x := by
          rw [encode_decode y hy]
          funext i
          simp [y]
        refine ⟨decode y,mem_filter.mpr ⟨mem_univ _,?_⟩,he⟩
        simpa [he] using h.1
    exact hsplit.trans (congrArg₂ (· + ·) hones hzeros)


  /- The signed expression with a sum over the actual edge indices,
  as used in the project's H2 statement. -/
  have finite_score_eq_distance {n : ℕ} (S : Finset (Fin n)) (z : ℕ → Bool) :
      let w (i : ℕ) : ℤ := @ite ℤ (alt i = z i) ((inferInstance : DecidableEq Bool) _ _) 1 (-1)
      let P (t : ℕ) := ∑ j ∈ range t, w j
      (-1 : ℤ)^S.card * P (n+1) + (∑ i : Fin n,
        (if i ∈ S then 2*(-1 : ℤ)^(S.filter (fun j => j.val < i.val)).card else 0) *
          P (i.val+1)) =
        (n+1 : ℤ) - 2 * (hammingDist (encode S) (fun i => z i.val) : ℤ) := by
    classical
    let T := S.map Fin.valEmbedding
    have hT (j : ℕ) (hj : j ∈ T) : j < n := by
      obtain ⟨i, _, rfl⟩ := mem_map.mp hj
      exact i.isLt
    have hS (i : Fin n) : i.val ∈ T ↔ i ∈ S := by
      constructor
      · intro h
        obtain ⟨j,hj,he⟩ := mem_map.mp h
        exact (Fin.ext he) ▸ hj
      · intro h
        exact mem_map.mpr ⟨i,h,rfl⟩
    have hcard (i : Fin n) :
        (T.filter (· < i.val)).card = (S.filter (fun j => j.val < i.val)).card := by
      rw [show T.filter (· < i.val) =
        (S.filter (fun j => j.val < i.val)).map Fin.valEmbedding by
          ext j
          simp only [T, mem_filter, mem_map, Fin.valEmbedding_apply]
          constructor
          · rintro ⟨⟨a,ha,rfl⟩,hj⟩
            exact ⟨a,⟨ha,hj⟩,rfl⟩
          · rintro ⟨a,⟨ha,hj⟩,rfl⟩
            exact ⟨⟨a,ha,rfl⟩,hj⟩]
      exact card_map _
    have h := score_eq_distance T (n+1) (fun j hj => (hT j hj).trans (Nat.lt_succ_self _)) alt z
    dsimp only at h ⊢
    rw [sum_range_succ (n := n) (f := fun j : ℕ =>
      (if j ∈ T then (2:ℤ)*(-1)^(T.filter (· < j)).card else 0) *
        (∑ a ∈ range (j+1), @ite ℤ (alt a = z a) ((inferInstance : DecidableEq Bool) _ _) 1 (-1)))] at h
    have hlast : n ∉ T := fun hm => (Nat.lt_irrefl n) (hT n hm)
    -- Only the edge sum drops its final, unmarked term.
    simp only [if_neg hlast, zero_mul, add_zero] at h
    rw [← Fin.sum_univ_eq_sum_range (fun j : ℕ =>
      (if j ∈ T then (2:ℤ)*(-1)^(T.filter (· < j)).card else 0) *
        (∑ a ∈ range (j+1), @ite ℤ (alt a = z a) ((inferInstance : DecidableEq Bool) _ _) 1 (-1)))] at h
    simp only [hS,hcard,show T.card = S.card from card_map _] at h
    exact h


  let jumps : {n : ℕ} → (Fin (n+1) → Bool) → ℕ := fun {n} x =>
    (univ.filter (fun i : Fin n => x i.castSucc ≠ x i.succ)).card

  have jumps_complement {n : ℕ} (x : Fin (n+1) → Bool) :
      jumps (fun i => !(x i)) = jumps x := by
    dsimp only [jumps]
    congr 1
    ext i
    cases hx : x i.castSucc <;> cases hy : x i.succ <;> simp [hx,hy]

  have distance_complement {n : ℕ} (x z : Fin (n+1) → Bool) :
      hammingDist (fun i => !(x i)) z = n+1-hammingDist x z := by
    classical
    have he : (univ : Finset (Fin (n+1))).filter (fun i => (!(x i)) ≠ z i) =
        univ \ (univ.filter (fun i => x i ≠ z i)) := by
      ext i
      cases hx : x i <;> cases hz : z i <;> simp [hx,hz]
    unfold hammingDist
    rw [he, card_sdiff_of_subset (subset_univ _)]
    simp

  have anchor_count (n : ℕ) (Q : (Fin (n+1) → Bool) → Prop)
      [DecidablePred Q] :
      ((univ : Finset (Finset (Fin n))).filter (fun S => Q (encode S))).card =
        ((univ : Finset (Fin (n+1) → Bool)).filter
          (fun x => Q x ∧ x 0 = true)).card := by
    classical
    refine card_bij (fun S _ => encode S) ?_ ?_ ?_
    · intro S hS
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hS).2, encode_start S⟩
    · intro S _ T _ h
      exact (decode_encode S).symm.trans ((congrArg (decode (n := n)) h).trans (decode_encode T))
    · intro x hx
      have h := (mem_filter.mp hx).2
      refine ⟨decode x, mem_filter.mpr ⟨mem_univ _, ?_⟩,encode_decode x h.2⟩
      simpa only [encode_decode x h.2] using h.1

  /- The signed residual count is exactly an ordinary ball count and an
  anchored next-sphere count. The condition on n excludes double counting
  a word and its complement inside the ball. -/
  have residual_count (n k r s : ℕ) (z : Fin (n+1) → Bool)
      (hn : n+1 = 2*r+s+2) :
      ((univ : Finset (Finset (Fin n))).filter (fun S =>
        let d := hammingDist (encode S) z
        let j := n-S.card
        let score := (n+1 : ℤ)-2*d
        (k < j ∧ (score ≤ -(s : ℤ)-2 ∨ (s : ℤ)+2 ≤ score)) ∨
        (j = k ∧ (score ≤ -(s : ℤ)-2 ∨ (s : ℤ) ≤ score)))).card =
        ((univ : Finset (Fin (n+1) → Bool)).filter
          (fun x => k ≤ jumps x ∧ hammingDist x z ≤ r)).card +
        ((univ : Finset (Fin (n+1) → Bool)).filter
          (fun x => (jumps x = k ∧ hammingDist x z = r+1) ∧ x 0 = true)).card := by
    classical
    let P (x : Fin (n+1) → Bool) := k ≤ jumps x ∧ hammingDist x z ≤ r
    let Q (x : Fin (n+1) → Bool) := jumps x = k ∧ hammingDist x z = r+1
    let t0 := univ.filter (fun S : Finset (Fin n) => P (encode S))
    let t1 := univ.filter (fun S : Finset (Fin n) => P (fun i => !(encode S i)))
    let t2 := univ.filter (fun S : Finset (Fin n) => Q (encode S))
    have d0 (S : Finset (Fin n)) : hammingDist (encode S) z ≤ n+1 := by
      unfold hammingDist
      exact (card_le_univ _).trans_eq (Fintype.card_fin _)
    have hj (S : Finset (Fin n)) : jumps (encode S) = n-S.card := jumps_encode S
    have hsets :
        ((univ : Finset (Finset (Fin n))).filter (fun S =>
          let d := hammingDist (encode S) z
          let j := n-S.card
          let score := (n+1 : ℤ)-2*d
          (k < j ∧ (score ≤ -(s : ℤ)-2 ∨ (s : ℤ)+2 ≤ score)) ∨
          (j = k ∧ (score ≤ -(s : ℤ)-2 ∨ (s : ℤ) ≤ score)))) =
            (t0 ∪ t1) ∪ t2 := by
      ext S
      simp only [t0,t1,t2,mem_union,mem_filter,mem_univ,true_and,P,Q,
        jumps_complement,distance_complement,hj]
      have hp := residual_predicate (j := n-S.card) (k := k) hn (d0 S)
      push_cast at hp
      rw [hp]
      tauto
    rw [hsets]
    have h01 : Disjoint t0 t1 := by
      apply disjoint_left.mpr
      intro S h0 h1
      have h0' := ((mem_filter.mp h0).2).2
      have h1' := ((mem_filter.mp h1).2).2
      rw [distance_complement] at h1'
      have := d0 S
      omega
    have h02 : Disjoint (t0 ∪ t1) t2 := by
      apply disjoint_left.mpr
      intro S h01' h2
      have h2' := ((mem_filter.mp h2).2).2
      rcases mem_union.mp h01' with h0 | h1
      · have h0' := ((mem_filter.mp h0).2).2
        omega
      · have h1' := ((mem_filter.mp h1).2).2
        rw [distance_complement] at h1'
        omega
    rw [card_union_of_disjoint h02, card_union_of_disjoint h01]
    change t0.card + t1.card + t2.card = (univ.filter P).card +
      (univ.filter (fun x => Q x ∧ x 0 = true)).card
    rw [count_complement_split n P, ← anchor_count n Q]


  let asBool : {n : ℕ} → (Fin n → Fin 2) → Fin n → Bool := fun {_} x =>
    fun i => finTwoEquiv (x i)

  have dist_asBool {n : ℕ} (x y : Fin n → Fin 2) :
      hammingDist (asBool x) (asBool y) = hammingDist x y := by
    unfold hammingDist
    congr 1
    ext i
    simp [asBool]

  have jumps_asBool {n : ℕ} (x : Fin (n+1) → Fin 2) :
      jumps (asBool x) = OMA.S_mo_491521.jumps x := by
    dsimp only [jumps, OMA.S_mo_491521.jumps]
    refine card_bij (fun i _ => i.castSucc) ?_ ?_ ?_
    · intro i hi
      refine mem_filter.mpr ⟨mem_univ _, i.succ, rfl, ?_⟩
      exact fun h => (mem_filter.mp hi).2 (congrArg finTwoEquiv h)
    · exact fun _ _ _ _ h => Fin.castSucc_injective n h
    · intro i hi
      obtain ⟨j, hj, hd⟩ := (mem_filter.mp hi).2
      have hlt : i.val < n := by have := j.isLt; omega
      let a : Fin n := ⟨i.val,hlt⟩
      have ha : a.castSucc = i := Fin.ext rfl
      have hb : a.succ = j := Fin.ext hj.symm
      refine ⟨a,mem_filter.mpr ⟨mem_univ _,?_⟩,ha⟩
      simpa [asBool,ha,hb] using hd

  /- Transport a filtered cardinality from finite-two words to Boolean words. -/
  have count_asBool {n : ℕ} (P : (Fin n → Bool) → Prop) [DecidablePred P] :
      ((univ : Finset (Fin n → Fin 2)).filter (fun x => P (asBool x))).card =
        ((univ : Finset (Fin n → Bool)).filter P).card := by
    classical
    refine card_bij (fun x _ => asBool x) ?_ ?_ ?_
    · intro x hx
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
    · intro x _ y _ h
      funext i
      exact finTwoEquiv.injective (congrFun h i)
    · intro x hx
      let y : Fin n → Fin 2 := fun i => finTwoEquiv.symm (x i)
      have h : asBool y = x := by ext i; simp [asBool,y]
      refine ⟨y, mem_filter.mpr ⟨mem_univ _,?_⟩,h⟩
      rw [h]
      exact (mem_filter.mp hx).2


  have alt_agree (i : ℕ) :
      finTwoEquiv (Nat.rec (1 : Fin 2) (fun _ a => 1-a) i) = alt i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      change finTwoEquiv (1 - Nat.rec (1 : Fin 2) (fun _ a => 1-a) i) = !(alt i)
      rw [← ih, map_compl]
  dsimp only
  let digit (i : ℕ) : Fin 2 := if p : i < m+3 then z ⟨i,p⟩ else 0
  let b (i : ℕ) : Bool := finTwoEquiv (digit i)
  have hb : (fun i : Fin (m+3) => b i.val) = asBool z := by
    funext i
    simp [b,digit,i.isLt,asBool]
  have hw (i : ℕ) :
      (@ite ℤ (digit i = Nat.rec (1 : Fin 2) (fun _ a => 1-a) i) ((inferInstance : DecidableEq (Fin 2)) _ _) 1 (-1)) =
        (@ite ℤ (alt i = b i) ((inferInstance : DecidableEq Bool) _ _) 1 (-1)) := by
    have hiff : (digit i = Nat.rec (1 : Fin 2) (fun _ a => 1-a) i) ↔
        alt i = b i := by
      rw [← alt_agree i]
      constructor
      · intro h
        exact congrArg finTwoEquiv h.symm
      · intro h
        exact finTwoEquiv.injective h.symm
    by_cases h : digit i = Nat.rec (1 : Fin 2) (fun _ a => 1-a) i
    · simp only [if_pos h, if_pos (hiff.mp h)]
    · simp only [if_neg h, if_neg (fun he => h (hiff.mpr he))]
  have hscore (S : Finset (Fin (m+2))) :
      (-1:ℤ)^S.card *
        (∑ j ∈ range (m+3), @ite ℤ (digit j = Nat.rec (1 : Fin 2) (fun _ a => 1-a) j) ((inferInstance : DecidableEq (Fin 2)) _ _) 1 (-1)) +
        (∑ i : Fin (m+2), (if i ∈ S then 2*(-1:ℤ)^(S.filter (fun j => j.val < i.val)).card
           else 0) * (∑ j ∈ range (i.val+1),
             @ite ℤ (digit j = Nat.rec (1 : Fin 2) (fun _ a => 1-a) j) ((inferInstance : DecidableEq (Fin 2)) _ _) 1 (-1))) =
       (m+3 : ℤ) - 2 * (hammingDist (encode S) (asBool z) : ℤ) := by
    simp_rw [hw, ← hb]
    have hf := finite_score_eq_distance S b
    push_cast at hf
    convert hf using 1 <;> push_cast <;> try ring
  change (univ.filter (fun S : Finset (Fin (m+2)) =>
    let score := (-1:ℤ)^S.card *
        (∑ j ∈ range (m+3), @ite ℤ (digit j = Nat.rec (1 : Fin 2) (fun _ a => 1-a) j) ((inferInstance : DecidableEq (Fin 2)) _ _) 1 (-1)) +
        (∑ i : Fin (m+2), (if i ∈ S then 2*(-1:ℤ)^(S.filter (fun j => j.val < i.val)).card
           else 0) * (∑ j ∈ range (i.val+1),
             @ite ℤ (digit j = Nat.rec (1 : Fin 2) (fun _ a => 1-a) j) ((inferInstance : DecidableEq (Fin 2)) _ _) 1 (-1)))
    (S.card < m+2-k ∧ (score ≤ -(s:ℤ)-2 ∨ (s:ℤ)+2 ≤ score)) ∨
    (S.card = m+2-k ∧ (score ≤ -(s:ℤ)-2 ∨ (s:ℤ) ≤ score)))).card = _
  simp only [hscore]
  have hmap :
      (univ.filter (fun S : Finset (Fin (m+2)) =>
        let score := (m+3 : ℤ) - 2*(hammingDist (encode S) (asBool z):ℤ)
        (S.card < m+2-k ∧ (score ≤ -(s:ℤ)-2 ∨ (s:ℤ)+2 ≤ score)) ∨
        (S.card = m+2-k ∧ (score ≤ -(s:ℤ)-2 ∨ (s:ℤ) ≤ score)))) =
      (univ.filter (fun S : Finset (Fin (m+2)) =>
        let score := (m+3 : ℤ) - 2*(hammingDist (encode S) (asBool z):ℤ)
        (k < m+2-S.card ∧ (score ≤ -(s:ℤ)-2 ∨ (s:ℤ)+2 ≤ score)) ∨
        (m+2-S.card = k ∧ (score ≤ -(s:ℤ)-2 ∨ (s:ℤ) ≤ score)))) := by
    ext S
    simp only [mem_filter,mem_univ,true_and]
    have hS : S.card ≤ m+2 := (card_le_univ S).trans_eq (Fintype.card_fin _)
    omega
  -- The actual H2 hypotheses include k ≤ n. It is only needed at
  -- cutoff zero; for k > n the two equality cutoffs differ.
  rw [hmap]
  have he := residual_count (m+2) k r s (asBool z) (by omega)
  push_cast at he
  have hlen : (m : ℤ) + 2 + 1 = (m : ℤ) + 3 := by ring
  simp only [hlen] at he
  rw [he]
  congr 1
  · simpa only [jumps_asBool,dist_asBool] using
      (count_asBool (n := m+3) (fun x =>
        k ≤ jumps x ∧ hammingDist x (asBool z) ≤ r)).symm
  · have h (x : Fin (m+3) → Fin 2) : asBool x 0 = true ↔ x 0 = 1 := by
      change finTwoEquiv (x 0) = finTwoEquiv 1 ↔ _
      exact finTwoEquiv.apply_eq_iff_eq
    simpa only [jumps_asBool,dist_asBool,h] using
      (count_asBool (n := m+3) (fun x =>
        (jumps x = k ∧ hammingDist x (asBool z) = r+1) ∧
          x 0 = true)).symm

open OMA.S_mo_491521

/-- The first cutoff, where only constant and one-jump words are excluded. -/
def H1 : Prop :=
  ∀ (m k r s : ℕ),k = 2 → k ≤ 2*r+1 → 2*r+4 ≤ m+3 → m+3 ≤ (k+2*r-2)*(r+1-k/2+1) → m+3 < 3*r → m+3=2*r+s+2 → 2 ≤ s →
  ∀ z : Fin (m+3) → Fin 2, jumps z+2 < k+2*r →
  let bit (i : ℕ) : Fin 2 := if p : i < m+3 then z ⟨i,p⟩ else 0
  let L:=r+1-k/2+2
  (¬ ∃ a : ℕ, a+L ≤ m+3 ∧ ∀ j : ℕ, j < L → bit (a+j)=bit a) →
  let C:=Nat.choose
  let allowance (N k r : ℕ) := ∑ l ∈ range (k/2),C (N-r-2) l*
    (C (r+1) (l+1)+2*∑ j ∈ range (k-(2*l+2)),C (r+1) (l+2+j))
  let covered (N k r J : ℕ) := let q:=J+(J+(k-1))%2
    (∃ u : ℕ, u<r ∧ r<q ∧ q+2*u+1=k+2*r ∧
    (∑ j ∈ range (u+1), ∑ e ∈ Icc (r-u+j) r, ∑ a ∈ Icc (r-u+j) e,
      let A:=C (e-1) (a-1)
      let B:=C (q+j-e-1) (a-1)
      C (N-q) j*(if j=0 then A*C (q+j-e) a+C e a*B else 2*A*B)) ≤ allowance N k r) ∨ (∑ t ∈ range N,min
      (if t=0 then 1 else ∑ w ∈ range r,
        (C w (t/2)*C (N-1-w-1) ((t-1)/2)+C (N-1-w-1) (t/2)*C w ((t-1)/2)))
      (∑ a ∈ range (J+1),∑ b ∈ range (N-1-J+1),
        C J a*C (N-1-J) b*(if a+b=t ∧ J-a+b≤k-1 then 1 else 0))) ≤ allowance N k r
  (¬ covered (m+3) k r (jumps z)) →
  (∑ e ∈ range (r+1), (m+3).choose e) ≤ allowance (m+3) k r +
    (univ.filter (fun x : Fin (m+3) → Fin 2 => k ≤ jumps x ∧ hammingDist x z ≤ r)).card +
    (univ.filter (fun x : Fin (m+3) → Fin 2 =>
      (jumps x = k ∧ hammingDist x z = r+1) ∧ x 0 = 1)).card

/-- The higher cutoffs, where the excluded words may change direction repeatedly. -/
def H2 : Prop :=
  ∀ (m k r s : ℕ),3 ≤ k → k ≤ 2*r+1 → 2*r+4 ≤ m+3 → m+3 ≤ (k+2*r-2)*(r+1-k/2+1) → m+3 < 3*r → m+3=2*r+s+2 → 2 ≤ s →
  ∀ z : Fin (m+3) → Fin 2, jumps z+2 < k+2*r →
  let bit (i : ℕ) : Fin 2 := if p : i < m+3 then z ⟨i,p⟩ else 0
  let L:=r+1-k/2+2
  (¬ ∃ a : ℕ, a+L ≤ m+3 ∧ ∀ j : ℕ, j < L → bit (a+j)=bit a) →
  let C:=Nat.choose
  let allowance (N k r : ℕ) := ∑ l ∈ range (k/2),C (N-r-2) l*
    (C (r+1) (l+1)+2*∑ j ∈ range (k-(2*l+2)),C (r+1) (l+2+j))
  let covered (N k r J : ℕ) := let q:=J+(J+(k-1))%2
    (∃ u : ℕ, u<r ∧ r<q ∧ q+2*u+1=k+2*r ∧
    (∑ j ∈ range (u+1), ∑ e ∈ Icc (r-u+j) r, ∑ a ∈ Icc (r-u+j) e,
      let A:=C (e-1) (a-1)
      let B:=C (q+j-e-1) (a-1)
      C (N-q) j*(if j=0 then A*C (q+j-e) a+C e a*B else 2*A*B)) ≤ allowance N k r) ∨ (∑ t ∈ range N,min
      (if t=0 then 1 else ∑ w ∈ range r,
        (C w (t/2)*C (N-1-w-1) ((t-1)/2)+C (N-1-w-1) (t/2)*C w ((t-1)/2)))
      (∑ a ∈ range (J+1),∑ b ∈ range (N-1-J+1),
        C J a*C (N-1-J) b*(if a+b=t ∧ J-a+b≤k-1 then 1 else 0))) ≤ allowance N k r
  (¬ covered (m+3) k r (jumps z)) →
  (∑ e ∈ range (r+1), (m+3).choose e) ≤ allowance (m+3) k r +
    (univ.filter (fun x : Fin (m+3) → Fin 2 => k ≤ jumps x ∧ hammingDist x z ≤ r)).card +
    (univ.filter (fun x : Fin (m+3) → Fin 2 =>
      (jumps x = k ∧ hammingDist x z = r+1) ∧ x 0 = 1)).card

theorem main : H1 → H2 → OMA.R_mo_491521_R3.H2 := by
  intro hsmall hlarge
  unfold OMA.R_mo_491521_R3.H2
  dsimp only
  intro m k r s hlo hhi hlen hmax hdensity hs hsl z hj hrun hcovered
  have hk : k ≤ m+2 := by omega
  have he := finite_count m k r s z hs hk
  dsimp only at he ⊢
  rw [he, ← add_assoc]
  by_cases h : k = 2
  · exact hsmall m k r s h hhi hlen hmax hdensity hs hsl z hj hrun hcovered
  · exact hlarge m k r s (by omega) hhi hlen hmax hdensity hs hsl z hj hrun hcovered

end OMA.R_mo_491521_R3_H2_R1
