import OMAReductions.R_oeis_a178253_R1
import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Digits.Lemmas

open scoped BigOperators

namespace OMA.R_oeis_a178253_R1_H1_R2

/-!
For four nonzero binary digits at positions 0,a,b,c, a counterexample must
lie in one of finitely many thin affine slices in (a,b,c)-space. Indeed,
the multinomial terms of power 24 have coefficients below 2^42; when the
linear forms for their positions lie at distance at least 42 the terms do
not carry across blocks. Their coefficient popcounts total 39909.
The remaining slices split by whether the relation involves c.
-/

private theorem wt_shift (x k : ℕ) :
    (Nat.digits 2 (2^k*x)).sum = (Nat.digits 2 x).sum := by
  by_cases hx : x = 0
  · simp [hx]
  rw [Nat.digits_base_pow_mul (by decide) (Nat.pos_of_ne_zero hx)]
  simp

private theorem wt_pack_pair (x y w : ℕ) (hx : x < 2^w) :
    (Nat.digits 2 (x + 2^w*y)).sum = (Nat.digits 2 x).sum + (Nat.digits 2 y).sum := by
  by_cases hy : y = 0
  · simp [hy]
  have hlen : (Nat.digits 2 x).length ≤ w :=
    (Nat.digits_length_le_iff (by decide) x).mpr hx
  have he := Nat.digits_append_zeroes_append_digits (b := 2) (n := x) (m := y)
    (k := w - (Nat.digits 2 x).length) (by decide) (Nat.pos_of_ne_zero hy)
  rw [Nat.add_sub_of_le hlen] at he
  rw [← he]
  simp

private theorem wt_packed (w : ℕ) (xs : List (ℕ × ℕ))
    (hsmall : ∀ p ∈ xs, p.2 < 2^w)
    (hsep : xs.Pairwise fun p q => p.1 + w ≤ q.1) :
    (Nat.digits 2 ((xs.map fun p => 2^p.1 * p.2).sum)).sum =
      (xs.map fun p => (Nat.digits 2 p.2).sum).sum := by
  induction xs with
  | nil => simp
  | cons p xs ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hsep
    have hp : p.2 < 2^w := hsmall p (by simp)
    have hsmall' : ∀ q ∈ xs, q.2 < 2^w := fun q hq => hsmall q (by simp [hq])
    let z := (xs.map fun q => 2^(q.1 - (p.1 + w)) * q.2).sum
    have hz : (xs.map fun q => 2^q.1 * q.2).sum = 2^(p.1 + w) * z := by
      unfold z
      rw [← List.sum_map_mul_left]
      congr 1
      apply List.map_congr_left
      intro q hq
      have hh := hhead q hq
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hh]
    have hpow : (((p :: xs).map fun q => 2^q.1 * q.2).sum) = 2^p.1 * (p.2 + 2^w * z) := by
      change 2^p.1 * p.2 + (xs.map fun q => 2^q.1 * q.2).sum = _
      rw [hz, pow_add, mul_add, mul_assoc]
    rw [hpow, wt_shift, wt_pack_pair _ _ _ hp]
    have hzwt := congrArg (fun x => (Nat.digits 2 x).sum) hz
    rw [wt_shift] at hzwt
    rw [← hzwt, ih hsmall' htail]
    rfl

private theorem wt_packed_unordered (w : ℕ) (xs : List (ℕ × ℕ))
    (hw : 0 < w) (hsmall : ∀ p ∈ xs, p.2 < 2^w)
    (hsep : xs.Pairwise fun p q => p.1 + w ≤ q.1 ∨ q.1 + w ≤ p.1) :
    (Nat.digits 2 ((xs.map fun p => 2^p.1 * p.2).sum)).sum =
      (xs.map fun p => (Nat.digits 2 p.2).sum).sum := by
  let le : (ℕ × ℕ) → (ℕ × ℕ) → Bool := fun p q => decide (p.1 ≤ q.1)
  let ys := xs.mergeSort le
  have hp : ys.Perm xs := List.mergeSort_perm xs le
  have hsorted : ys.Pairwise fun p q => p.1 ≤ q.1 := by
    have hh := List.pairwise_mergeSort (le := le)
      (fun p q r hpq hqr => decide_eq_true (Nat.le_trans (of_decide_eq_true hpq) (of_decide_eq_true hqr)))
      (fun p q => by simpa [le] using le_total p.1 q.1) xs
    simpa [le, ys] using hh
  have hsep' := (hp.pairwise_iff (fun {x y} h => h.symm)).mpr hsep
  have hy : ys.Pairwise fun p q => p.1 + w ≤ q.1 := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    have h₁ := List.pairwise_iff_getElem.mp hsorted i j hi hj hij
    have h₂ := List.pairwise_iff_getElem.mp hsep' i j hi hj hij
    omega
  have hwt := wt_packed w ys (fun p h => hsmall p (hp.mem_iff.mp h)) hy
  rw [(hp.map (fun p => 2^p.1 * p.2)).sum_eq,
    (hp.map (fun p => (Nat.digits 2 p.2).sum)).sum_eq] at hwt
  exact hwt

private theorem sum_flatMap_map {α β : Type} (l : List α) (f : α → List β) (g : β → ℕ) :
    ((l.flatMap f).map g).sum = (l.map fun x => ((f x).map g).sum).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

private theorem sum_list_range (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  rw [← List.sum_toFinset f List.nodup_range, List.toFinset_range]

private theorem expansion_three (x y z n : ℕ) :
    (1+x+y+z)^n =
      ∑ k ∈ Finset.range (n+1), ∑ j ∈ Finset.range (n-k+1),
        ∑ i ∈ Finset.range (n-k-j+1),
          z^k*y^j*x^i*(n.choose k * (n-k).choose j * (n-k-j).choose i) := by
  have hx (m : ℕ) : (1+x)^m = ∑ i ∈ Finset.range (m+1), x^i * m.choose i := by
    rw [add_comm 1 x, add_pow]
    simp
  have hy (m : ℕ) : (1+x+y)^m =
      ∑ j ∈ Finset.range (m+1), y^j * (1+x)^(m-j) * m.choose j := by
    rw [add_comm (1+x) y, add_pow]
    rfl
  rw [add_comm (1+x+y) z, add_pow]
  simp_rw [hy, hx, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro j _
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Nat.cast_id]
  ac_rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem coefficients :
    let cs := (List.range 25).flatMap fun k =>
      (List.range (25-k)).flatMap fun j =>
        (List.range (25-k-j)).map fun i =>
          (24 : ℕ).choose k * (24-k).choose j * (24-k-j).choose i
    cs.all (fun c => decide (c < 2^42)) = true ∧
      (cs.map fun c => (Nat.digits 2 c).sum).sum = 39909 := by decide

private theorem separated_24 (a b c : ℕ)
    (h : ∀ i j k i' j' k' : ℕ, i+j+k ≤ 24 → i'+j'+k' ≤ 24 →
      (i ≠ i' ∨ j ≠ j' ∨ k ≠ k') →
      k*c+j*b+i*a+42 ≤ k'*c+j'*b+i'*a ∨ k'*c+j'*b+i'*a+42 ≤ k*c+j*b+i*a) :
    (Nat.digits 2 ((1+2^a+2^b+2^c)^24)).sum = 39909 := by
  let coeff (k j i : ℕ) := (24 : ℕ).choose k * (24-k).choose j * (24-k-j).choose i
  let bs : List (ℕ×ℕ) := (List.range 25).flatMap fun k =>
    (List.range (25-k)).flatMap fun j =>
      (List.range (25-k-j)).map fun i => (k*c+j*b+i*a, coeff k j i)
  have hc : (bs.map Prod.snd).all (fun c => decide (c < 2^42)) = true ∧
      ((bs.map Prod.snd).map fun c => (Nat.digits 2 c).sum).sum = 39909 := by
    simpa [bs, coeff, List.map_flatMap, List.map_map, Function.comp_def] using coefficients
  have hsmall (p : ℕ × ℕ) (hp : p ∈ bs) : p.2 < 2^42 :=
    of_decide_eq_true (List.all_eq_true.mp hc.1 p.2 (List.mem_map.mpr ⟨p,hp,rfl⟩))
  have hs : bs.Pairwise fun p q => p.1+42 ≤ q.1 ∨ q.1+42 ≤ p.1 := by
    unfold bs
    rw [List.pairwise_flatMap]
    constructor
    · intro k hk
      have hk' := List.mem_range.mp hk
      rw [List.pairwise_flatMap]
      constructor
      · intro j hj
        have hj' := List.mem_range.mp hj
        rw [List.pairwise_map]
        apply List.Pairwise.imp_of_mem _ List.pairwise_lt_range
        intro i i' hi hi' hlt
        have h₁ := List.mem_range.mp hi
        have h₂ := List.mem_range.mp hi'
        exact h i j k i' j k (by omega) (by omega) (.inl hlt.ne)
      · apply List.Pairwise.imp_of_mem _ List.pairwise_lt_range
        intro j j' hj hj' hlt x hx y hy
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
        obtain ⟨i', hi', rfl⟩ := List.mem_map.mp hy
        have h₁ := List.mem_range.mp hi
        have h₂ := List.mem_range.mp hi'
        have h₃ := List.mem_range.mp hj
        have h₄ := List.mem_range.mp hj'
        exact h i j k i' j' k (by omega) (by omega) (.inr (.inl hlt.ne))
    · apply List.Pairwise.imp_of_mem _ List.pairwise_lt_range
      intro k k' hk hk' hlt x hx y hy
      obtain ⟨j, hj, hjx⟩ := List.mem_flatMap.mp hx
      obtain ⟨j', hj', hjy⟩ := List.mem_flatMap.mp hy
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hjx
      obtain ⟨i', hi', rfl⟩ := List.mem_map.mp hjy
      have h₁ := List.mem_range.mp hi
      have h₂ := List.mem_range.mp hi'
      have h₃ := List.mem_range.mp hj
      have h₄ := List.mem_range.mp hj'
      have h₅ := List.mem_range.mp hk
      have h₆ := List.mem_range.mp hk'
      exact h i j k i' j' k' (by omega) (by omega) (.inr (.inr hlt.ne))
  have he : (bs.map fun p => 2^p.1 * p.2).sum = (1+2^a+2^b+2^c)^24 := by
    rw [expansion_three]
    unfold bs
    rw [sum_flatMap_map, sum_list_range]
    apply Finset.sum_congr rfl
    intro k hk
    rw [sum_flatMap_map, sum_list_range]
    have hkr : 25-k = 24-k+1 := by have := Finset.mem_range.mp hk; omega
    rw [hkr]
    apply Finset.sum_congr rfl
    intro j hj
    rw [List.map_map, sum_list_range]
    have hjr : 24-k+1-j = 24-k-j+1 := by
      have h1 := Finset.mem_range.mp hk
      have h2 := Finset.mem_range.mp hj
      omega
    rw [hjr]
    apply Finset.sum_congr rfl
    intro i _
    change 2^(k*c+j*b+i*a) * coeff k j i =
      (2^c)^k * (2^b)^j * (2^a)^i * coeff k j i
    rw [pow_add, pow_add, ← pow_mul, ← pow_mul, ← pow_mul,
      Nat.mul_comm k c, Nat.mul_comm j b, Nat.mul_comm i a]
  rw [← he, wt_packed_unordered 42 bs (by decide) hsmall hs]
  simpa only [List.map_map, Function.comp_def] using hc.2

private theorem wt_indices (x : ℕ) : (Nat.digits 2 x).sum = x.bitIndices.length := by
  induction x using Nat.binaryRec with
  | zero => simp
  | bit b n ih =>
    cases b
    · rw [Nat.bit_false, Nat.bitIndices_two_mul, List.length_map, ← ih]
      exact wt_shift n 1
    · rw [Nat.bit_true, Nat.bitIndices_two_mul_add_one, List.length_cons, List.length_map, ← ih]
      change (Nat.digits 2 (2*n+1)).sum = (Nat.digits 2 n).sum + 1
      rw [show 2*n+1 = 1+2^1*n by omega, wt_pack_pair 1 n 1 (by decide)]
      have h : (Nat.digits 2 1).sum = 1 := by decide
      omega

private theorem normal_four (x : ℕ) (hw : (Nat.digits 2 x).sum = 4) :
    ∃ r a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧
      x = 2^r * (1+2^a+2^b+2^c) := by
  have hl : x.bitIndices.length = 4 := (wt_indices x).symm.trans hw
  obtain ⟨r,s,t,u,he⟩ : ∃ r s t u : ℕ, x.bitIndices = [r,s,t,u] := by
    generalize x.bitIndices = y at hl ⊢
    rcases y with _ | ⟨r, _ | ⟨s, _ | ⟨t, _ | ⟨u, _ | ⟨v, vs⟩⟩⟩⟩⟩ <;> simp at hl ⊢
  have hp := Nat.bitIndices_sorted (n := x) |>.pairwise
  rw [he] at hp
  simp at hp
  have hr : r ≤ s := by omega
  have ht : r ≤ t := by omega
  have hu : r ≤ u := by omega
  refine ⟨r,s-r,t-r,u-r,by omega,by omega,by omega,?_⟩
  have hs := Nat.sum_map_two_pow_bitIndices x
  rw [he] at hs
  simp at hs
  rw [← hs]
  simp only [Nat.mul_add, Nat.mul_one, ← pow_add, Nat.add_sub_of_le hr,
    Nat.add_sub_of_le ht, Nat.add_sub_of_le hu]
  ac_rfl

/-- The two lower slots have a near-collision, independent of the highest slot. -/
def H1 : Prop :=
  ∀ a b c : ℕ, 0 < a → a < b → b < c → (a,b,c) ≠ (1,2,3) →
    (∃ i j i' j' : ℕ, i+j ≤ 24 ∧ i'+j' ≤ 24 ∧
      (i ≠ i' ∨ j ≠ j') ∧
      ((j*b+i*a : ℕ) : ℤ) - ((j'*b+i'*a : ℕ) : ℤ) < 42 ∧
      -42 < ((j*b+i*a : ℕ) : ℤ) - ((j'*b+i'*a : ℕ) : ℤ)) →
    ∃ m : ℕ, 0 < m ∧ Odd (Nat.digits 2 ((1+2^a+2^b+2^c)^m)).sum

/-- A near-collision involves the highest slot, and none omits it. -/
def H2 : Prop :=
  ∀ a b c : ℕ, 0 < a → a < b → b < c → (a,b,c) ≠ (1,2,3) →
    (∀ i j i' j' : ℕ, i+j ≤ 24 → i'+j' ≤ 24 →
      (i ≠ i' ∨ j ≠ j') → j*b+i*a+42 ≤ j'*b+i'*a ∨ j'*b+i'*a+42 ≤ j*b+i*a) →
    (∃ i j k i' j' k' : ℕ, i+j+k ≤ 24 ∧ i'+j'+k' ≤ 24 ∧ k ≠ k' ∧
      ((k*c+j*b+i*a : ℕ) : ℤ) - ((k'*c+j'*b+i'*a : ℕ) : ℤ) < 42 ∧
      -42 < ((k*c+j*b+i*a : ℕ) : ℤ) - ((k'*c+j'*b+i'*a : ℕ) : ℤ)) →
    ∃ m : ℕ, 0 < m ∧ Odd (Nat.digits 2 ((1+2^a+2^b+2^c)^m)).sum

theorem main : H1 → H2 → OMA.R_oeis_a178253_R1.H1 := by
  intro hlow hhigh x _ hw hx
  obtain ⟨r,a,b,c,ha,hb,hc,he⟩ := normal_four x hw
  have habc : (a,b,c) ≠ (1,2,3) := by
    intro ht
    simp only [Prod.mk.injEq] at ht
    obtain ⟨rfl,rfl,rfl⟩ := ht
    exact hx ⟨r,he⟩
  suffices hh : ∃ m : ℕ, 0 < m ∧ Odd (Nat.digits 2 ((1+2^a+2^b+2^c)^m)).sum by
    obtain ⟨m,hm,hm'⟩ := hh
    refine ⟨m,hm,?_⟩
    rwa [he, mul_pow, ← pow_mul, wt_shift]
  by_cases hlo :
    ∃ i j i' j' : ℕ, i+j ≤ 24 ∧ i'+j' ≤ 24 ∧
      (i ≠ i' ∨ j ≠ j') ∧
      ((j*b+i*a : ℕ) : ℤ) - ((j'*b+i'*a : ℕ) : ℤ) < 42 ∧
      -42 < ((j*b+i*a : ℕ) : ℤ) - ((j'*b+i'*a : ℕ) : ℤ)
  · exact hlow a b c ha hb hc habc hlo
  have hl : ∀ i j i' j' : ℕ, i+j ≤ 24 → i'+j' ≤ 24 →
      (i ≠ i' ∨ j ≠ j') → j*b+i*a+42 ≤ j'*b+i'*a ∨ j'*b+i'*a+42 ≤ j*b+i*a := by
    intro i j i' j' hi hi' hd
    by_contra hn
    exact hlo ⟨i,j,i',j',hi,hi',hd,by omega,by omega⟩
  by_cases hhi :
    ∃ i j k i' j' k' : ℕ, i+j+k ≤ 24 ∧ i'+j'+k' ≤ 24 ∧ k ≠ k' ∧
      ((k*c+j*b+i*a : ℕ) : ℤ) - ((k'*c+j'*b+i'*a : ℕ) : ℤ) < 42 ∧
      -42 < ((k*c+j*b+i*a : ℕ) : ℤ) - ((k'*c+j'*b+i'*a : ℕ) : ℤ)
  · exact hhigh a b c ha hb hc habc hl hhi
  have hs : ∀ i j k i' j' k' : ℕ, i+j+k ≤ 24 → i'+j'+k' ≤ 24 →
      (i ≠ i' ∨ j ≠ j' ∨ k ≠ k') →
      k*c+j*b+i*a+42 ≤ k'*c+j'*b+i'*a ∨ k'*c+j'*b+i'*a+42 ≤ k*c+j*b+i*a := by
    intro i j k i' j' k' hi hi' hd
    by_cases hk : k = k'
    · subst k'
      have h := hl i j i' j' (by omega) (by omega) (by simpa using hd)
      omega
    · by_contra hn
      exact hhi ⟨i,j,k,i',j',k',hi,hi',hk,by omega,by omega⟩
  exact ⟨24,by decide,by rw [separated_24 a b c hs]; decide⟩

end OMA.R_oeis_a178253_R1_H1_R2
