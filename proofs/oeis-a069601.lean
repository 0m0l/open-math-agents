import OMAStatements.S_oeis_a069601

-- Credit: @Cameron-Lyons
/-!
# Chai Wah Wu's exact-multiset conjecture for OEIS A069601

Source https://oeis.org/A069601, comment of 18 May 2020.
Statement formalized by @Dugongue.

We prove the assertion for every positive n other than 4. We use the
witness-to-minimum observation of @LDJAI and build on the sparse decimal
polynomials discussed by @ilpoli, @mariebks and @csjune in the problem
notes. The argument below uses extra exponents to absorb rounding errors
while leaving all ten digit counts unchanged.

## Outline

* One triangular number with the right counts suffices. The least
  triangular number containing the multiset has at least as many digits
  and is at most the witness, hence has exactly those counts.
* Write N = n+1 and let y be the vector of digit counts on [1,N).
  For N ≥ 5000 we seek an integer S = ∑ cᵢ 10^xᵢ such that
  9z = 2S² + 3S. This identity forces 3 ∣ S, so z is triangular.
* Fix the order of the pair sums xᵢ + xⱼ. Between consecutive sums
  separated by g positions, division by 9 gives a short word followed
  by a run of one digit. A local carry equation proves this even for
  signed coefficients and for coincident exponents. Hence the digit
  counts have the form b + Mx, provided the gaps fit the short words.
* The weighted sum of y is n(n+1)/2 modulo 9. It is either 0 modulo 3
  or 1 modulo 9. Write r = 3 or 9 accordingly. For each template we
  certify integer columns V with MV equal to a basis of the lattice
  of vectors of even total and weighted sum divisible by r, followed by
  zero columns. The top coefficient chooses the parity. Thus y-b lies
  in the lattice. Ten of the coordinates in our lift are integral.
  Rounding the remaining coordinates changes no digit count.
* It remains to show that every gap stays large enough. Before rounding
  a gap is a rational linear form in y-b. Twice the rounding error is
  at most the sum of the absolute coefficients on the free coordinates.
  To bound each linear form, interpolate at the leading decimal blocks
  and bound the loss separately for each possible final digit. This
  gives one finite test for a whole interval a·10^k ≤ N ≤ b·10^k,
  allowing k to run to infinity. See `envelope`, `region_bound` and
  `on_region`. The proof of `above` checks that these intervals cover
  all required N in each residue class.
* For n < 5000 we give individual triangular indices. The checker
  computes their digit counts by splitting decimal blocks in half,
  shortening the computation when a whole block is a repeated digit.
  It encodes the counts in base 65536 and proves that no carry between
  counts can occur.

The numerical searches only supplied integers. All identities,
inequalities and coverage checks are verified in Lean.
-/

/-! ## The multiset minimum and the digit-sum residue -/

namespace DecimalTriangles
open OMA.S_oeis_a069601 Finset

/-- The minimum preserves the full digit multiset of any exact witness.
This is the observation used by @LDJAI. -/
theorem exact_minimum {n m : ℕ} (ht : IsTriangular m)
    (hm : (Nat.digits 10 m : Multiset ℕ) = targetDigits n) :
    (Nat.digits 10 (a n) : Multiset ℕ) = targetDigits n := by
  let S := {t : ℕ | IsTriangular t ∧ targetDigits n ≤ (Nat.digits 10 t : Multiset ℕ)}
  have mem : m ∈ S := ⟨ht, hm.ge⟩
  have minmem : a n ∈ S := Nat.sInf_mem ⟨_, mem⟩
  have le : a n ≤ m := Nat.sInf_le mem
  refine (Multiset.eq_of_le_of_card_le minmem.2 ?_).symm
  rw [← hm, Multiset.coe_card, Multiset.coe_card]
  exact (Nat.digits_length_le_iff (by decide) _).2
    (le.trans_lt (Nat.lt_base_pow_length_digits (by decide)))

theorem target_lt {n d : ℕ} (hd : d ∈ targetDigits n) : d < 10 := by
  rw [targetDigits, Multiset.mem_coe, List.mem_flatMap] at hd
  obtain ⟨i, _, h⟩ := hd
  exact Nat.digits_lt_base (by decide) h

theorem count_range (n d : ℕ) :
    ((targetDigits n).count d : ℤ) =
      ∑ i ∈ range (n+1), ((Nat.digits 10 i).count d : ℤ) := by
  have he : Finset.Icc 1 n = Finset.Ico 1 (n+1) := by
    ext x
    simp only [mem_Icc, mem_Ico]
    omega
  simp only [targetDigits, Multiset.coe_count, List.count_flatMap,
    Finset.sum_map_toList, Function.comp_apply, Nat.cast_sum, he]
  rw [Finset.sum_Ico_eq_sub _ (by omega)]
  simp

theorem target_residue (n : ℕ) :
    (∑ d ∈ range 10, (targetDigits n).count d * d) % 9 = 1 ∨
    (∑ d ∈ range 10, (targetDigits n).count d * d) % 3 = 0 := by
  have hg : (targetDigits n).sum = ∑ i ∈ Finset.Icc 1 n, (Nat.digits 10 i).sum := by
    have flatten (l : List ℕ) : (l.flatMap (Nat.digits 10)).sum =
        (l.map fun x => (Nat.digits 10 x).sum).sum := by
      induction l with
      | nil => rfl
      | cons a l ih => simp [ih]
    rw [targetDigits, Multiset.sum_coe, flatten, Finset.sum_map_toList]
  have hs := Finset.sum_multiset_count_of_subset (targetDigits n) (range 10)
    (fun _ h => mem_range.mpr (target_lt (Multiset.mem_toFinset.mp h)))
  simp only [smul_eq_mul, hg] at hs
  have h₁ : (∑ i ∈ Finset.Icc 1 n, i) ≡ (∑ d ∈ range 10, (targetDigits n).count d * d) [MOD 9] := by
    rw [← hs]
    exact Nat.ModEq.sum fun i _ => Nat.modEq_nine_digits_sum i
  have h₂ : 2 * (∑ i ∈ Finset.Icc 1 n, i) = n * (n+1) := by
    clear hg hs h₁
    induction n with
    | zero => simp
    | succ n ih =>
      have h : Finset.Icc 1 (n+1) = insert (n+1) (Finset.Icc 1 n) := by
        ext t
        simp only [Finset.mem_insert, mem_Icc]
        omega
      rw [h, sum_insert (by simp), mul_add, ih]
      ring
  have h₃ : (2 * (∑ i ∈ Finset.Icc 1 n, i)) % 9 = (n%9 * ((n+1)%9)) % 9 := by
    rw [h₂, ← Nat.mul_mod]
  change _ % 9 = _ % 9 at h₁
  have cases : (n%9 * ((n+1)%9)) % 9 = 2 ∨ (n%9 * ((n+1)%9)) % 9 % 3 = 0 := by
    rw [show (n+1)%9 = (n%9 + 1)%9 by omega]
    have h : n%9 < 9 := Nat.mod_lt _ (by decide)
    generalize n%9 = z at *
    interval_cases z <;> decide
  omega


/-! ## Counting by the last decimal digit -/

open OMA.S_oeis_a069601 Finset

/-- Decimal recursion for digit counts on [0,N). The digit list of zero
is empty, so only the very first block needs a correction. -/
theorem count_rec (C : ℕ → ℕ → ℤ)
    (hc : ∀ N d, C N d = ∑ i ∈ range N, ((Nat.digits 10 i).count d : ℤ))
    (q r : ℕ) (hq : 0 < q) (hr : r < 10) (d : ℕ) (hd : d < 10) :
    C (10*q+r) d = (10-(r : ℤ)) * C q d + r * C (q+1) d +
      q + (if d < r then 1 else 0) - (if d = 0 then 1 else 0) := by
  have block (i k : ℕ) (hi : 0 < i) (hk : k ≤ 10) :
      C (10*i+k) d = C (10*i) d + (k : ℤ) * (C (i+1) d - C i d) +
        (if d < k then 1 else 0) := by
    have h (x : ℕ) (hx : x ∈ range k) :
        ((Nat.digits 10 (10*i+x)).count d : ℤ) =
          ((Nat.digits 10 i).count d : ℤ) + (if x = d then 1 else 0) := by
      rw [Nat.add_comm, Nat.digits_add 10 (by decide) x i
        (lt_of_lt_of_le (mem_range.mp hx) hk) (Or.inr hi.ne')]
      simp [List.count_cons]
    simp only [hc, sum_range_add _ (10*i) k, sum_range_succ _ i, sum_congr rfl h,
      Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_range, sum_const, card_range,
      nsmul_eq_mul]
    ring
  have whole (i : ℕ) (hi : 0 < i) :
      C (10*i) d = 10 * C i d + i - (if d = 0 then 1 else 0) := by
    induction i, hi using Nat.le_induction with
    | base =>
      have first : C 1 d = 0 := by simp [hc]
      have base (x : ℕ) (hx : x ∈ range 10) :
          ((Nat.digits 10 x).count d : ℤ) =
          (if x = d then (1:ℤ) else 0) - (if x = 0 ∧ d = 0 then (1:ℤ) else 0) := by
        by_cases h : x = 0
        · subst x
          by_cases h : d = 0 <;> simp [h, Ne.symm]
        · rw [Nat.digits_of_lt _ _ h (mem_range.mp hx)]
          simp [List.count_cons, h]
      rw [first, hc, show 10*1=10 by rfl, Finset.sum_congr rfl base,
        Finset.sum_sub_distrib, Finset.sum_ite_eq', if_pos (mem_range.mpr hd)]
      by_cases h : d = 0 <;> simp [h]
    | succ i hi ih =>
      rw [Nat.mul_succ, block i 10 hi le_rfl, ih, if_pos hd]
      push_cast
      ring
  rw [block q r hq hr.le, whole q hq]
  ring


open OMA.S_oeis_a069601 Finset

theorem low_count (C : ℕ → ℕ → ℤ)
    (hc : ∀ N d, C N d = ∑ i ∈ range N, ((Nat.digits 10 i).count d : ℤ))
    (r : ℕ) (hr : 0 < r) (hr' : r < 10) (d : ℕ) :
    C r d = (if d < r then 1 else 0) - (if d = 0 then 1 else 0) := by
  have base (x : ℕ) (hx : x ∈ range r) :
      ((Nat.digits 10 x).count d : ℤ) =
      (if x = d then (1:ℤ) else 0) - (if x = 0 ∧ d = 0 then (1:ℤ) else 0) := by
    by_cases h : x = 0
    · subst x
      by_cases h : d = 0 <;> simp [h, Ne.symm]
    · rw [Nat.digits_of_lt _ _ h ((mem_range.mp hx).trans hr')]
      simp [List.count_cons, h]
  rw [hc, sum_congr rfl base, Finset.sum_sub_distrib, Finset.sum_ite_eq']
  by_cases h : d = 0 <;> simp [h, hr]


/-! ## Signed coefficients and runs of equal digits -/

open OMA.S_oeis_a069601

theorem prepend (l : List ℕ) (hl : ∀ a ∈ l, a < 10) (m : ℕ) (hm : 0 < m) :
    0 < Nat.ofDigits 10 l + 10^l.length * m ∧
    Nat.digits 10 (Nat.ofDigits 10 l + 10^l.length * m) = l ++ Nat.digits 10 m := by
  induction l with
  | nil => simpa
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.forall_mem_cons.mp hl
    obtain ⟨hp, hd⟩ := ih hl
    rw [Nat.ofDigits_cons, List.length_cons, pow_succ', add_assoc, mul_assoc, ← mul_add]
    exact ⟨by omega, by rw [Nat.digits_add 10 (by decide) a _ ha (Or.inr hp.ne'), hd]; rfl⟩

/-- A block consists of low digits and an arbitrarily long run of a
single digit. Carry information at each end is certified locally. -/
theorem block (l : List ℕ) (r p m g : ℕ) (a : ℤ)
    (hl : ∀ b ∈ l, b < 10) (hr : r < 10) (hm : 0 < m) (hg : l.length ≤ g)
    (hc : 9 * ((Nat.ofDigits 10 l : ℕ) : ℤ) + p = (r : ℤ)*10^l.length + a) :
    ∃ t : ℕ, 0 < t ∧ 9 * (t:ℤ) + p = a + 10^g * (9 * (m:ℤ) + r) ∧
      ∀ d : ℕ, ((Nat.digits 10 t).count d : ℤ) =
        l.count d + (if r = d then (g:ℤ) - l.length else 0) + ((Nat.digits 10 m).count d : ℤ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hg
  let u := List.replicate k r
  have hu : ∀ b ∈ u, b < 10 := by
    intro b hb
    have := (List.mem_replicate.mp hb).2
    omega
  have val : 9 * ((Nat.ofDigits 10 u : ℕ) : ℤ) + r = (r:ℤ) * 10^k := by
    dsimp [u]
    clear hu u hg
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.replicate_succ, Nat.ofDigits_cons, pow_succ]
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      linarith
  have len : u.length = k := List.length_replicate
  obtain ⟨hp,hd⟩ := prepend (l ++ u) (List.forall_mem_append.mpr ⟨hl,hu⟩) m hm
  refine ⟨_, hp, ?_, ?_⟩
  · rw [Nat.ofDigits_append, List.length_append, len]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [pow_add]
    linear_combination hc + 10 ^ l.length * val
  · intro d
    rw [hd, List.count_append, List.count_append, show u = List.replicate k r from rfl,
      List.count_replicate]
    by_cases e : r = d <;> simp [e]


open OMA.S_oeis_a069601

/-- Read a sparse integer polynomial divided by nine from the units
place upwards. A vertex describes a term and the carry into it.
Edges describe the intervening digits. -/
theorem read_blocks {α β : Type} (src dst : α → β) (c : β → ℤ)
    (e r : β → ℕ) (low : α → List ℕ) (l : List α) (s t : β) (m : ℕ)
    (hp : 0 < m) (ht : 9*(m:ℤ) + r t = c t)
    (path : l.map src ++ [t] = s :: l.map dst)
    (edges : ∀ a ∈ l, (∀ d ∈ low a, d < 10) ∧ r (dst a) < 10 ∧
      e (src a) + (low a).length ≤ e (dst a) ∧
      9 * ((Nat.ofDigits 10 (low a) : ℕ) : ℤ) + r (src a) =
        (r (dst a) : ℤ) * 10^(low a).length + c (src a)) :
    ∃ z : ℕ, 0 < z ∧
      (9*(z:ℤ) + r s)*10^(e s) = (l.map fun a =>
        c (src a)*10^e (src a)).sum + c t*10^e t ∧
      ∀ d : ℕ, ((Nat.digits 10 z).count d : ℤ) =
        ((Nat.digits 10 m).count d : ℤ) +
        (l.map fun a => ((low a).count d : ℤ) +
          if r (dst a) = d then (e (dst a) : ℤ) - e (src a) - (low a).length else 0).sum := by
  induction l generalizing s with
  | nil =>
    simp only [List.map_nil, List.nil_append, List.cons.injEq, and_true] at path
    subst s
    exact ⟨m, hp, by simp [ht], fun _ => by simp⟩
  | cons a l ih =>
    simp only [List.map_cons, List.cons_append, List.cons.injEq] at path
    obtain ⟨rfl, path⟩ := path
    obtain ⟨⟨hd, hr, hg, hc⟩, hrest⟩ := List.forall_mem_cons.mp edges
    obtain ⟨y, hy, hyc, hyd⟩ := ih (dst a) path hrest
    obtain ⟨z,hz,hzc,hzd⟩ := block (low a) (r (dst a)) (r (src a)) y
      (e (dst a) - e (src a)) (c (src a)) hd hr hy (by omega) hc
    refine ⟨z,hz,?_,fun d => ?_⟩
    · rw [hzc, add_mul, mul_assoc, mul_left_comm (10 ^ _) (9 * _ + _), ← pow_add,
        Nat.sub_add_cancel (by omega : e (src a) ≤ e (dst a)), hyc, List.map_cons, List.sum_cons]
      ring
    · rw [hzd, hyd, List.map_cons, List.sum_cons, Nat.cast_sub (by omega : e (src a) ≤ e (dst a))]
      ring

theorem triangular {z : ℕ} {S : ℤ}
    (h : 9*(z:ℤ) = 2*S^2 + 3*S) : IsTriangular z := by
  have dvd : 3 ∣ S := by
    have hmod : ((S%3)*(S%3))%3 = 0 := by
      rw [← Int.mul_emod]
      rw [sq] at h
      omega
    rw [Int.dvd_iff_emod_eq_zero]
    have a := Int.emod_nonneg S (show (3:ℤ) ≠ 0 by decide)
    have b := Int.emod_lt_of_pos S (show (0:ℤ) < 3 by decide)
    generalize S % 3 = j at *
    interval_cases j <;> first | rfl | norm_num at hmod
  obtain ⟨u, rfl⟩ := dvd
  have claim (x : ℤ) (hx : 0 ≤ x) (he : 2*(z:ℤ) = x*(x+1)) : IsTriangular z := by
    refine ⟨x.toNat, ?_⟩
    have help : 2*z = x.toNat*(x.toNat+1) := by
      zify
      rw [Int.toNat_of_nonneg hx, he]
    omega
  by_cases hp : 0 ≤ u
  · apply claim (2*u) (by omega)
    linarith
  · apply claim (-2*u-1) (by omega)
    linarith


/-! ## Ordering the quadratic terms -/


/-- Expand the square with just the upper triangular pairs, putting
the linear term in the first row. -/
theorem square_expand (n : ℕ) (c : ℕ → ℤ) (x : ℕ → ℕ) (h0 : x 0 = 0) :
    let A := fun p : ℕ × ℕ =>
      ((if p.1 = p.2 then (2:ℤ) else 4) * c p.1 * c p.2 +
        if p.1 = 0 then 3*c p.2 else 0) * 10^(x p.1 + x p.2)
    let S := ((List.range n).map fun i => c i * 10^x i).sum
    (((List.range n).flatMap fun j => (List.range (j+1)).map fun i => (i,j)).map A).sum =
      2*S^2 + 3*S := by
  intro A S
  let y := fun i => c i * 10^x i
  have row (j : ℕ) :
      (((List.range (j+1)).map fun i => (i,j)).map A).sum =
        4 * ((List.range j).map y).sum * y j + 2 * (y j)^2 + 3*y j := by
    have eq (i : ℕ) : A (i,j) = (if i = j then 2 else 4)*y i*y j +
        if i = 0 then 3*y j else 0 := by
      dsimp [A, y]
      rw [pow_add]
      by_cases hi : i = 0
      · subst i
        rw [if_pos rfl, if_pos rfl, h0, pow_zero]
        ring
      · simp only [if_neg hi]
        ring
    have occ : (List.range (j+1)).count 0 = 1 := by
      rw [List.count_eq_one_of_mem List.nodup_range (List.mem_range.mpr (by omega))]
    rw [List.map_map]
    simp only [Function.comp_def, eq, List.sum_map_add]
    rw [List.sum_map_ite_eq, occ, List.sum_map_zero, List.range_succ, List.map_append, List.sum_append]
    have nz (i : ℕ) (hi : i ∈ List.range j) :
        (if i = j then (2:ℤ) else 4)*y i*y j = 4 * y i * y j := by
      rw [if_neg (List.mem_range.mp hi).ne]
    rw [List.map_congr_left nz, List.sum_map_mul_right, List.sum_map_mul_left]
    simp only [List.map_singleton, List.sum_singleton, if_true, one_smul]
    ring
  change _ = 2*((List.range n).map y).sum^2 + 3*((List.range n).map y).sum
  clear S
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.map_append,
      List.sum_append, row, ih, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    ring


theorem sum_diff {α : Type} (l : List α) (f g : α → ℤ) :
    (l.map fun i => f i - g i).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem sum_comm {α β : Type} (l : List α) (j : List β) (f : α → β → ℤ) :
    (l.map fun a => (j.map (f a)).sum).sum = (j.map fun b => (l.map fun a => f a b).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, List.sum_map_add]

theorem sum_mono {α : Type} (l : List α) {f g : α → ℤ} (h : ∀ i ∈ l, f i ≤ g i) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨h, hl⟩ := List.forall_mem_cons.mp h
    simpa only [List.map_cons, List.sum_cons] using add_le_add h (ih hl)

theorem path_nonneg {α β : Type} (src dst : α → β) (l : List α) (s t : β) (X : β → ℤ)
    (path : l.map src ++ [t] = s :: l.map dst) (h0 : 0 ≤ X s)
    (le : ∀ a ∈ l, X (src a) ≤ X (dst a)) :
    ∀ v ∈ l.map src ++ [t], 0 ≤ X v := by
  induction l generalizing s with
  | nil => rw [path]; simpa using h0
  | cons a l ih =>
    simp only [List.map_cons, List.cons_append, List.cons.injEq] at path
    obtain ⟨rfl, path⟩ := path
    obtain ⟨ha, hl⟩ := List.forall_mem_cons.mp le
    rw [List.map_cons, List.cons_append, List.forall_mem_cons]
    exact ⟨h0, ih (dst a) path (h0.trans ha) hl⟩

theorem count_linear {α β : Type} (l : List α) (J : List β) (w : β → ℤ)
    (D : α → β → ℤ) (r : α → ℕ) (low : α → List ℕ) (d : ℕ) :
    (l.map fun a => ((low a).count d : ℤ) +
      if r a = d then (J.map fun j => D a j * w j).sum - (low a).length else 0).sum =
    (l.map fun a => ((low a).count d : ℤ) -
      if r a = d then ((low a).length : ℤ) else 0).sum +
    (J.map fun j => ((l.filter (fun a => r a == d)).map fun a => D a j).sum * w j).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases h : r a = d
    · simp only [List.map_cons, List.sum_cons, ih, List.filter_cons, beq_iff_eq.mpr h,
        if_true, if_pos h, add_mul, List.sum_map_add]
      ring
    · simp only [List.map_cons, List.sum_cons, ih, List.filter_cons, beq_iff_eq, if_neg h]
      ring

theorem target_of_counts (n z : ℕ) (ht : OMA.S_oeis_a069601.IsTriangular z)
    (h : ∀ d < 10, ((Nat.digits 10 z).count d : ℤ) = (OMA.S_oeis_a069601.targetDigits n).count d) :
    (Nat.digits 10 (OMA.S_oeis_a069601.a n) : Multiset ℕ) = OMA.S_oeis_a069601.targetDigits n := by
  apply exact_minimum ht
  apply Multiset.ext.mpr
  intro d
  by_cases hd : d < 10
  · rw [Multiset.coe_count]
    exact_mod_cast h d hd
  · rw [Multiset.count_eq_zero.mpr (fun H => hd (Nat.digits_lt_base (by decide)
        (Multiset.mem_coe.mp H))), Multiset.count_eq_zero.mpr (fun H => hd (target_lt H))]


open OMA.S_oeis_a069601

set_option maxHeartbeats 800000 in
/-- A permutation witnesses the order of the quadratic terms, with
the incoming carries attached to their labels. In particular no
pair of terms may be omitted. -/
theorem read_square {β : Type} (idx : β → ℕ × ℕ) (R : β → ℕ)
    (l : List (β × β)) (s t : β) (low : β × β → List ℕ)
    (n m : ℕ) (c : ℕ → ℤ) (x : ℕ → ℤ) :
    let C := fun p : ℕ × ℕ =>
      ((if p.1 = p.2 then (2:ℤ) else 4) * c p.1 * c p.2 +
        if p.1 = 0 then 3*c p.2 else 0)
    let X := fun u => x (idx u).1 + x (idx u).2
    0 < m → 9*(m:ℤ) + R t = C (idx t) → idx s = (0,0) → R s = 0 → x 0 = 0 →
    l.map Prod.fst ++ [t] = s :: l.map Prod.snd →
    ((l.map Prod.fst ++ [t]).map idx).Perm
      ((List.range n).flatMap fun j => (List.range (j+1)).map fun i => (i,j)) →
    (∀ a ∈ l, (∀ d ∈ low a, d < 10) ∧ R a.2 < 10 ∧
      9 * ((Nat.ofDigits 10 (low a) : ℕ) : ℤ) + R a.1 =
        (R a.2 : ℤ) * 10^(low a).length + C (idx a.1)) →
    (∀ a ∈ l, ((low a).length : ℤ) ≤ X a.2 - X a.1) →
    ∃ z : ℕ, IsTriangular z ∧
      ∀ d : ℕ, ((Nat.digits 10 z).count d : ℤ) =
        ((Nat.digits 10 m).count d : ℤ) +
        (l.map fun a => ((low a).count d : ℤ) +
          if R a.2 = d then X a.2 - X a.1 - (low a).length else 0).sum := by
  intro C X hm ht hs hr hx hpath hperm hblocks hgaps
  let L := l.map Prod.fst ++ [t]
  let E := fun p : ℕ × ℕ => (x p.1).toNat + (x p.2).toNat
  have hs0 : X s = 0 := by simp [X, hs, hx]
  have nonneg : ∀ v ∈ L, 0 ≤ X v :=
    path_nonneg Prod.fst Prod.snd l s t X hpath hs0.ge
      (fun a ha => by have := hgaps a ha; omega)
  have hxpos (i : ℕ) (hi : i < n) : 0 ≤ x i := by
    have : (i,i) ∈ L.map idx := hperm.mem_iff.mpr
      (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_map.mpr
        ⟨i, List.mem_range.mpr (by omega), rfl⟩⟩)
    obtain ⟨u, hu, he⟩ := List.mem_map.mp this
    have := nonneg u hu
    simp only [X, he] at this
    omega
  have he (v : β) (hv : v ∈ L) : (E (idx v) : ℤ) = X v := by
    obtain ⟨j, hj, hp⟩ := List.mem_flatMap.mp (hperm.mem_iff.mp (List.mem_map.mpr ⟨v,hv,rfl⟩))
    obtain ⟨i, hi, hij⟩ := List.mem_map.mp hp
    have hj' := List.mem_range.mp hj
    have hi' := List.mem_range.mp hi
    simp only [E, X, ← hij, Nat.cast_add, Int.toNat_of_nonneg (hxpos j hj'),
      Int.toNat_of_nonneg (hxpos i (by omega))]
  have he1 (a : β × β) (ha : a ∈ l) : (E (idx a.1) : ℤ) = X a.1 :=
    he _ (List.mem_append_left _ (List.mem_map.mpr ⟨a,ha,rfl⟩))
  have he2 (a : β × β) (ha : a ∈ l) : (E (idx a.2) : ℤ) = X a.2 := by
    apply he
    rw [show L = s :: l.map Prod.snd from hpath]
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨a,ha,rfl⟩)
  obtain ⟨z, _, hval, hcount⟩ := read_blocks Prod.fst Prod.snd
    (fun v => C (idx v)) (fun v => E (idx v)) R low l s t m hm ht hpath
    (fun a ha => by
      obtain ⟨hd, hR, hc⟩ := hblocks a ha
      refine ⟨hd,hR,?_,hc⟩
      have := hgaps a ha
      have := he1 a ha
      have := he2 a ha
      omega)
  refine ⟨z, ?_, fun d => ?_⟩
  · have poly := square_expand n c (fun i => (x i).toNat) (by simp [hx])
    have eq := (hperm.map (fun p => C p * 10^E p)).sum_eq
    simp only [List.map_append, List.map_map, Function.comp_def, List.map_singleton,
      List.sum_append, List.sum_singleton] at eq
    have hstart : E (idx s) = 0 := by simp [E,hs,hx]
    rw [hstart, hr, pow_zero, mul_one, Nat.cast_zero, add_zero] at hval
    exact triangular (hval.trans (eq.trans poly))
  · rw [hcount]
    congr 2
    apply List.map_congr_left
    intro a ha
    rw [he1 a ha, he2 a ha]


/-! ## The affine map from exponents to counts -/

open OMA.S_oeis_a069601

set_option maxHeartbeats 1200000 in
/-- Each column of V is an exponent vector. Its contribution to the
digit counts is obtained by collecting gaps of each colour. The
constant b records the top and the ends of the blocks. -/
theorem template {β ι : Type} (idx : β → ℕ × ℕ) (R : β → ℕ)
    (l : List (β × β)) (s t : β) (low : β × β → List ℕ)
    (n m : ℕ) (c : ℕ → ℤ) (J : List ι) (V : ι → ℕ → ℤ) (B : ι → ℕ → ℤ) (b : ℕ → ℤ) :
    let C := fun p : ℕ × ℕ =>
      ((if p.1 = p.2 then (2:ℤ) else 4) * c p.1 * c p.2 +
        if p.1 = 0 then 3*c p.2 else 0)
    let F := fun j u => V j (idx u).1 + V j (idx u).2
    let D := fun a : β × β => fun j => F j a.2 - F j a.1
    (0 < m ∧ 9*(m:ℤ) + R t = C (idx t) ∧ idx s = (0,0) ∧ R s = 0 ∧
      l.map Prod.fst ++ [t] = s :: l.map Prod.snd ∧
      ((l.map Prod.fst ++ [t]).map idx).Perm
        ((List.range n).flatMap fun j => (List.range (j+1)).map fun i => (i,j)) ∧
      (∀ a ∈ l, (∀ d ∈ low a, d < 10) ∧ R a.2 < 10 ∧
        9 * ((Nat.ofDigits 10 (low a) : ℕ) : ℤ) + R a.1 =
          (R a.2 : ℤ) * 10^(low a).length + C (idx a.1)) ∧
      (∀ j ∈ J, V j 0 = 0) ∧
      (∀ d ∈ List.range 10, b d = ((Nat.digits 10 m).count d : ℤ) +
        (l.map fun a => ((low a).count d : ℤ) -
          if R a.2 = d then ((low a).length : ℤ) else 0).sum) ∧
      (∀ d ∈ List.range 10, ∀ j ∈ J, B j d =
        ((l.filter (fun a => R a.2 == d)).map fun a => D a j).sum)) →
    ∀ w : ι → ℤ, (∀ a ∈ l, ((low a).length : ℤ) ≤ (J.map fun j => D a j * w j).sum) →
    ∃ z : ℕ, IsTriangular z ∧
      ∀ d < 10, ((Nat.digits 10 z).count d : ℤ) =
        b d + (J.map fun j => B j d * w j).sum := by
  intro C F D h w hg
  obtain ⟨hp,ht,hs,hr,hpath,hperm,hblocks,hx,hb,hB⟩ := h
  let x := fun i => (J.map fun j => V j i * w j).sum
  have x0 : x 0 = 0 := List.sum_eq_zero (by
    intro v hv
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
    rw [hx j hj, zero_mul])
  let X := fun u => x (idx u).1 + x (idx u).2
  have eq (a : β × β) : X a.2 - X a.1 = (J.map fun j => D a j * w j).sum := by
    simp only [X, x, D, F, sub_mul, add_mul, sum_diff, List.sum_map_add]
  obtain ⟨z,hz,hc⟩ := read_square idx R l s t low n m c x hp ht hs hr x0
    hpath hperm hblocks (fun a ha => (eq a).symm ▸ hg a ha)
  refine ⟨z,hz,fun d hd => ?_⟩
  have hd' := List.mem_range.mpr hd
  have hB' (j : ι) (hj : j ∈ J) : B j d * w j =
      ((l.filter (fun a => R a.2 == d)).map fun a => D a j).sum * w j := by rw [hB d hd' j hj]
  rw [hc d, hb d hd', List.map_congr_left hB', add_assoc]
  congr 1
  change (l.map fun a => ((low a).count d : ℤ) +
    if R a.2 = d then X a.2 - X a.1 - (low a).length else 0).sum = _
  simp_rw [eq]
  exact count_linear l J w D (fun a => R a.2) low d


/-! ## Integral coordinates and rounding -/


theorem range_ten (f : ℕ → ℤ) :
    ((List.range 10).map f).sum =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  rw [show List.range 10 = [0,1,2,3,4,5,6,7,8,9] by decide]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,add_assoc]

theorem truncate (J : ℕ) (hJ : 10 ≤ J) (f : ℕ → ℤ) (hf : ∀ j, 10 ≤ j → f j = 0) :
    ((List.range J).map f).sum = ((List.range 10).map f).sum := by
  induction J, hJ using Nat.le_induction with
  | base => rfl
  | succ n hn ih => simp [List.range_succ, ih, hf n hn]

/-- We use nearest integer, breaking ties upwards. -/
theorem round_bounds (Q : ℤ) (hQ : 0 < Q) (s : ℤ) :
    -Q ≤ 2*(Q*((s+Q/2)/Q)-s) ∧ 2*(Q*((s+Q/2)/Q)-s) ≤ Q := by
  have l := Int.emod_nonneg (s+Q/2) hQ.ne'
  have u := Int.emod_lt_of_pos (s+Q/2) hQ
  have t := Int.emod_add_mul_ediv (s+Q/2) Q
  omega

set_option maxHeartbeats 1200000 in
/-- The first ten columns are coordinates for the lattice of digit
counts with even total and digit sum a multiple of r. Any extra
columns lie in the kernel. Hence rounding can affect only those
extra columns. -/
theorem grid (J : ℕ) (hJ : 10 ≤ J) (r Q : ℤ) (hr : r ≠ 0) (hQ : 0 < Q)
    (s y : ℕ → ℤ)
    (h1 : 2 ∣ ((List.range 10).map y).sum)
    (h2 : r ∣ ((List.range 10).map fun i => y i * i).sum) :
    let B := fun (j d : ℕ) =>
      if j = 0 then (if d = 0 then (2:ℤ) else 0)
      else if j = 1 then (if d = 0 then -r else if d = 1 then r else 0)
      else if j < 10 then (if d = 0 then (j:ℤ)-1 else if d = 1 then -(j:ℤ) else if d = j then 1 else 0)
      else 0
    let w := fun j => (s j + Q/2) / Q
    (∀ d < 10, Q*y d = ((List.range J).map fun j => B j d * s j).sum) →
    (∀ j < 10, Q * w j = s j) ∧
    (∀ d < 10, y d = ((List.range J).map fun j => B j d * w j).sum) := by
  intro B w he
  have zero (j d : ℕ) (hj : 10 ≤ j) : B j d = 0 := by
    simp only [B, if_neg (show j ≠ 0 by omega), if_neg (show j ≠ 1 by omega), if_neg (not_lt.mpr hj)]
  have eq (d : ℕ) (hd : d < 10) : Q*y d =
      B 0 d*s 0 + B 1 d*s 1 + B 2 d*s 2 + B 3 d*s 3 + B 4 d*s 4 +
      B 5 d*s 5 + B 6 d*s 6 + B 7 d*s 7 + B 8 d*s 8 + B 9 d*s 9 := by
    rw [he d hd, truncate J hJ _ (by intro j hj; rw [zero j d hj, zero_mul]), range_ten]
  have hdvd (j : ℕ) (hj : j < 10) : Q ∣ s j := by
    by_cases h : 2 ≤ j
    · refine ⟨y j, ?_⟩
      rw [eq j hj]
      interval_cases j <;> norm_num [B]
    obtain ⟨a,ha⟩ := h1
    obtain ⟨b,hb⟩ := h2
    have e0 := eq 0 (by decide)
    have e1 := eq 1 (by decide)
    have e2 := eq 2 (by decide)
    have e3 := eq 3 (by decide)
    have e4 := eq 4 (by decide)
    have e5 := eq 5 (by decide)
    have e6 := eq 6 (by decide)
    have e7 := eq 7 (by decide)
    have e8 := eq 8 (by decide)
    have e9 := eq 9 (by decide)
    rw [range_ten] at ha hb
    norm_num [B] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 hb
    interval_cases j
    · refine ⟨a, ?_⟩
      linarith [congrArg (fun z => Q*z) ha]
    · refine ⟨b, mul_left_cancel₀ hr ?_⟩
      linarith [congrArg (fun z => Q*z) hb]
  have exact_round (j : ℕ) (hj : j < 10) : Q * w j = s j := by
    obtain ⟨k,hk⟩ := hdvd j hj
    dsimp only [w]
    rw [hk, mul_comm Q k, Int.add_comm, Int.add_mul_ediv_right _ _ hQ.ne',
      Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add, mul_comm]
  refine ⟨exact_round, fun d hd => mul_left_cancel₀ hQ.ne' ?_⟩
  rw [he d hd, ← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro j _
  by_cases hj : j < 10
  · rw [mul_left_comm, exact_round j hj]
  · rw [zero j d (le_of_not_gt hj), zero_mul, zero_mul, mul_zero]


/-! ## Bounds on linear combinations of digit counts -/

open OMA.S_oeis_a069601 Finset

def mass (w : ℕ → ℤ) (N : ℕ) : ℤ := ((List.range 10).map fun d =>
  w d * (∑ i ∈ range N, ((Nat.digits 10 i).count d : ℤ))).sum

def total (w : ℕ → ℤ) := ((List.range 10).map w).sum

def part (w : ℕ → ℤ) (r : ℕ) := ((List.range r).map w).sum - w 0

theorem part_eq (w : ℕ → ℤ) (r : ℕ) (hr : r ≤ 10) :
    part w r = ((List.range 10).map fun d => w d *
      ((if d < r then (1:ℤ) else 0) - if d = 0 then 1 else 0)).sum := by
  have l (n : ℕ) (f : ℕ → ℤ) : ((List.range n).map f).sum = ∑ d ∈ range n, f d := by
    induction n with
    | zero => simp
    | succ n ih => simp [List.range_succ, sum_range_succ, ih]
  rw [part,l,l]
  simp only [mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    if_pos (by decide : 0 ∈ range 10), ← Finset.sum_filter]
  congr 2
  ext x
  simp only [mem_filter,mem_range]
  omega

theorem mass_rec (w : ℕ → ℤ) (q r : ℕ) (hq : 0 < q) (hr : r < 10) :
    mass w (10*q+r) = (10-(r:ℤ))*mass w q + r*mass w (q+1) + q*total w + part w r := by
  let C := fun N d : ℕ => ∑ i ∈ range N, ((Nat.digits 10 i).count d : ℤ)
  have hc : ∀ N d, C N d = ∑ i ∈ range N, ((Nat.digits 10 i).count d : ℤ) := fun _ _ => rfl
  have eq (d : ℕ) (hd : d ∈ List.range 10) :
      w d * C (10*q+r) d =
        (10-(r:ℤ))*(w d*C q d) + r*(w d*C (q+1) d) + q*w d +
        w d*((if d < r then (1:ℤ) else 0) - if d = 0 then 1 else 0) := by
    rw [count_rec C hc q r hq hr d (List.mem_range.mp hd)]
    ring
  dsimp only [C] at eq
  dsimp only [mass,total]
  rw [List.map_congr_left eq, List.sum_map_add, List.sum_map_add, List.sum_map_add,
    List.sum_map_mul_left, List.sum_map_mul_left, List.sum_map_mul_left, part_eq w r hr.le]

theorem mass_small (w : ℕ → ℤ) (t : ℕ) (hp : 0 < t) (ht : t ≤ 10) :
    mass w t = part w t := by
  let C := fun N d : ℕ => ∑ i ∈ range N, ((Nat.digits 10 i).count d : ℤ)
  have hc : ∀ N d, C N d = ∑ i ∈ range N, ((Nat.digits 10 i).count d : ℤ) := fun _ _ => rfl
  rw [mass,part_eq w t ht]
  congr 1
  apply List.map_congr_left
  intro d hd
  congr 1
  by_cases h : t < 10
  · exact low_count C hc t hp h d
  obtain rfl : t = 10 := by omega
  have h := count_rec C hc 1 0 (by decide) (by decide) d (List.mem_range.mp hd)
  have h1 : C 1 d = 0 := by simp [hc]
  simpa [h1,if_pos (List.mem_range.mp hd)] using h

def knot (w : ℕ → ℤ) (t : ℕ) :=
  if t < 10 then part w t else
  let q := t/10
  let r := t%10
  10*part w q + r*w q + q*total w + part w r

theorem knot_eq (w : ℕ → ℤ) (t : ℕ) (hp : 0 < t) (ht : t ≤ 100) :
    knot w t = mass w t := by
  unfold knot
  split
  · exact (mass_small w t hp (by omega)).symm
  · let q := t/10
    let r := t%10
    have hq : 0 < q := by dsimp [q]; omega
    have hr : r < 10 := Nat.mod_lt _ (by decide)
    have e : 10*q+r = t := by dsimp [q,r]; omega
    have h := mass_rec w q r hq hr
    rw [e, mass_small w q hq (by omega)] at h
    change 10*part w q + r*w q + q*total w + part w r = _
    rw [h]
    by_cases h0 : r = 0
    · simp [h0]
    rw [mass_small w (q+1) (by omega) (by omega)]
    simp only [part, List.range_succ, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton]
    ring


open OMA.S_oeis_a069601

set_option maxHeartbeats 800000 in
/-- Interpolate between consecutive leading blocks, charging at most
the largest loss from one final digit at each lower position. -/
theorem envelope (w : ℕ → ℤ) (a b k t N : ℕ) (p q : ℤ)
    (ha : 0 < a) (hb : b ≤ 100)
    (hlo : a * 10^k ≤ N) (hhi : N ≤ b * 10^k)
    (hp : ∀ i, a ≤ i → i ≤ b →
      p ≤ 90 * knot w i + 9 * (↑(t+k:ℕ) : ℤ) * i * total w)
    (hq : ∀ r < 10, q ≤ 10 * part w r - r * total w) :
    10^k * (p+q) - q ≤ 90 * mass w N + 9 * (t:ℤ) * N * total w := by
  induction k generalizing N t with
  | zero =>
    simp only [pow_zero,mul_one] at hlo hhi
    have h := hp N hlo hhi
    rw [knot_eq w N (by omega) (by omega)] at h
    simpa using h
  | succ k ih =>
    let m := N/10
    let r := N%10
    have hr : r < 10 := Nat.mod_lt _ (by decide)
    have he : 10*m+r=N := by dsimp [m,r]; omega
    rw [pow_succ, ← mul_assoc] at hlo hhi
    have hl : a*10^k ≤ m := by omega
    have hu : m ≤ b*10^k := by omega
    have hm : 0 < m := lt_of_lt_of_le (by positivity) hl
    have hp' : ∀ i, a ≤ i → i ≤ b →
        p ≤ 90*knot w i + 9 * (↑(t+1+k:ℕ) : ℤ) * i * total w := by
      rw [show t+1+k = t+k.succ by omega]
      exact hp
    have h1 := mul_le_mul_of_nonneg_left (ih (t+1) m hl hu hp') (show 0 ≤ 10-(r:ℤ) by omega)
    have h2 : (r:ℤ) * (10^k * (p+q)-q) ≤
        r * (90 * mass w (m+1) + 9 * (↑(t+1:ℕ) : ℤ) * (↑(m+1:ℕ) : ℤ) * total w) := by
      by_cases e : r = 0
      · simp [e]
      exact mul_le_mul_of_nonneg_left (ih (t+1) (m+1) (by omega) (by omega) hp') (Int.natCast_nonneg r)
    rw [← he, mass_rec w m r hm hr, pow_succ]
    push_cast at h1 h2 ⊢
    linear_combination h1 + h2 + 9 * hq r hr


/-! ## Uniform bounds over a range of decimal lengths -/


structure Region where
  lo : ℕ
  hi : ℕ
  first : ℕ
  last : ℕ

def Region.contains (z : Region) (N : ℕ) : Prop :=
  ∃ k : ℕ, z.first ≤ k ∧ (z.last = 100 ∨ k ≤ z.last) ∧
    z.lo*10^k ≤ N ∧ N ≤ z.hi*10^k

theorem lower_min (l : List ℕ) (f : ℕ → ℤ) (b : ℤ) (i : ℕ) (hi : i ∈ l) :
    (l.map f).foldr min b ≤ f i := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    rw [List.map_cons,List.foldr_cons]
    rcases List.mem_cons.mp hi with h|h
    · subst i; exact min_le_left _ _
    · exact le_trans (min_le_right _ _) (ih h)

def endpoint (z : Region) (w : ℕ → ℤ) : ℕ :=
  if 0 ≤ total w then z.first else z.last

def baseBound (z : Region) (w : ℕ → ℤ) : ℤ :=
  let f := fun i : ℕ => 90*knot w i + 9*(endpoint z w : ℤ)*i*total w
  ((List.range' (z.lo+1) (z.hi-z.lo)).map f).foldr min (f z.lo)

def lossBound (w : ℕ → ℤ) : ℤ :=
  let f := fun r : ℕ => 10*part w r - r*total w
  ((List.range' 1 9).map f).foldr min (f 0)

def soundBound (z : Region) (w : ℕ → ℤ) (p q : ℤ) :=
  (z.last ≠ 100 ∨ 0 ≤ total w) ∧ (z.first = z.last ∨ 0 ≤ p+q)

theorem region_bound (z : Region) (N : ℕ) (h : z.contains N)
    (ha : 0 < z.lo) (hb : z.hi ≤ 100) (hz : z.first < 100)
    (w : ℕ → ℤ) (hc : soundBound z w (baseBound z w) (lossBound w)) :
    10^z.first * (baseBound z w + lossBound w) - lossBound w ≤ 90 * mass w N := by
  obtain ⟨k,hk,hk',hl,hu⟩ := h
  have hq (r : ℕ) (hr : r < 10) : lossBound w ≤ 10*part w r - r * total w := by
    by_cases e : r = 0
    · subst r
      have h (l : List ℤ) (a : ℤ) : l.foldr min a ≤ a := by
        induction l with
        | nil => exact le_rfl
        | cons j l ih => exact le_trans (min_le_right _ _) ih
      exact h _ _
    · exact lower_min _ (fun i => 10*part w i - i*total w) _ r
        (List.mem_range'.mpr ⟨r-1,by omega,by simp; omega⟩)
  have hp (i : ℕ) (hi : z.lo ≤ i) (hi' : i ≤ z.hi) : baseBound z w ≤
      90 * knot w i + 9 * (↑(0+k:ℕ) : ℤ) * i * total w := by
    let F := fun i : ℕ => 90*knot w i + 9*(endpoint z w : ℤ)*i*total w
    have hm : baseBound z w ≤ F i := by
      by_cases e : i = z.lo
      · subst i
        have h (l : List ℤ) (a : ℤ) : l.foldr min a ≤ a := by
          induction l with
          | nil => exact le_rfl
          | cons j l ih => exact le_trans (min_le_right _ _) ih
        exact h _ _
      · exact lower_min _ F _ i
          (List.mem_range'.mpr ⟨i-(z.lo+1),by omega,by simp; omega⟩)
    apply hm.trans
    dsimp only [F,endpoint]
    rw [zero_add]
    split
    · exact add_le_add_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg i)) (by assumption)) _
    · have := hc.1
      exact add_le_add_right (mul_le_mul_of_nonpos_right
        (mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg i)) (by omega)) _
  have hbase := envelope w z.lo z.hi k 0 N _ _ ha hb hl hu hp hq
  simp only [Nat.cast_zero,mul_zero,zero_mul,add_zero] at hbase
  rcases hc.2 with he | hpos
  · have hk0 : z.first = k := by omega
    rw [hk0]; exact hbase
  · exact le_trans (sub_le_sub (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 10) hk) hpos) le_rfl) hbase


/-! ## Lifting a target vector and preserving every gap -/

open OMA.S_oeis_a069601

def lattice (r : ℤ) (j d : ℕ) : ℤ :=
  if j = 0 then (if d = 0 then 2 else 0)
  else if j = 1 then (if d = 0 then -r else if d = 1 then r else 0)
  else if j < 10 then (if d = 0 then (j:ℤ)-1 else if d = 1 then -(j:ℤ) else if d = j then 1 else 0)
  else 0

def invCoord (r : ℤ) (j d : ℕ) : ℤ :=
  if j = 0 then 9 else if j = 1 then (18/r)*d else if j = d then 18 else 0

set_option maxHeartbeats 900000 in
theorem lattice_inverse (r : ℤ) (hr : r = 3 ∨ r = 9) :
    ∀ d ∈ List.range 10, ∀ i ∈ List.range 10,
      ((List.range 10).map fun j => lattice r j d * invCoord r j i).sum =
      if d = i then 18 else 0 := by
  rcases hr with rfl | rfl <;> decide +kernel

def liftOf (r S : ℤ) (U : ℕ → ℕ → ℤ) (j d : ℕ) : ℤ :=
  if j < 10 then invCoord r j d * S else U j d

theorem dot_dot (J : ℕ) (D : ℕ → ℤ) (U : ℕ → ℕ → ℤ) (y : ℕ → ℤ) :
    ((List.range J).map fun j => D j * ((List.range 10).map fun i => U j i * y i).sum).sum =
    ((List.range 10).map fun i => ((List.range J).map fun j => D j * U j i).sum * y i).sum := by
  simp only [← List.sum_map_mul_left, ← List.sum_map_mul_right, mul_assoc]
  exact sum_comm _ _ (fun j i => D j * (U j i * y i))

theorem lift_image (J : ℕ) (hJ : 10 ≤ J) (r S : ℤ) (hr : r = 3 ∨ r = 9)
    (U : ℕ → ℕ → ℤ) (y : ℕ → ℤ) (d : ℕ) (hd : d < 10) :
    18*S*y d = ((List.range J).map fun j => lattice r j d *
        ((List.range 10).map fun i => liftOf r S U j i * y i).sum).sum := by
  rw [dot_dot J (fun j => lattice r j d) (liftOf r S U) y]
  have eq (i : ℕ) (hi : i ∈ List.range 10) :
      ((List.range J).map fun j => lattice r j d * liftOf r S U j i).sum * y i =
      if i = d then 18*S*y d else 0 := by
    have h0 (j : ℕ) (hj : 10 ≤ j) : lattice r j d * liftOf r S U j i = 0 := by
      simp [lattice, show j ≠ 0 by omega, show j ≠ 1 by omega,not_lt.mpr hj]
    have he (j : ℕ) (hj : j ∈ List.range 10) :
        lattice r j d * liftOf r S U j i = lattice r j d * invCoord r j i * S := by
      rw [liftOf, if_pos (List.mem_range.mp hj), mul_assoc]
    rw [truncate J hJ _ h0, List.map_congr_left he, List.sum_map_mul_right,
      lattice_inverse r hr d (List.mem_range.mpr hd) i hi]
    by_cases h : i = d <;> simp [h, Ne.symm]
  rw [List.map_congr_left eq, List.sum_map_ite_eq, List.sum_map_zero,
    List.count_eq_one_of_mem List.nodup_range (List.mem_range.mpr hd)]
  simp

/-- Sharp rounding estimate. As gaps are integral, strict inequality
at one less than the requested gap suffices. -/
theorem round_strict (J : ℕ) (Q : ℤ) (hQ : 0 < Q) (g : ℤ) (D s : ℕ → ℤ) :
    let w := fun j => (s j + Q/2) / Q
    (∀ j < 10, Q*w j = s j) →
    Q * (2*g-2 + ((List.range J).map fun j => if j < 10 then 0 else |D j|).sum) <
      2 * ((List.range J).map fun j => D j * s j).sum →
    g ≤ ((List.range J).map fun j => D j * w j).sum := by
  intro w hex h
  have step (j : ℕ) (_ : j ∈ List.range J) :
      2 * (D j*s j) ≤ 2*Q*(D j*w j) + Q*(if j < 10 then 0 else |D j|) := by
    by_cases hj : j < 10
    · rw [if_pos hj, ← hex j hj]
      exact le_of_eq (by ring)
    rw [if_neg hj]
    have hl : -Q ≤ 2*(Q*w j-s j) ∧ 2*(Q*w j-s j) ≤ Q := round_bounds Q hQ (s j)
    rcases le_total 0 (D j) with hpos | hneg
    · rw [abs_of_nonneg hpos]
      linarith only [mul_le_mul_of_nonneg_left hl.1 hpos]
    · rw [abs_of_nonpos hneg]
      linarith only [mul_le_mul_of_nonpos_left hl.2 hneg]
  have a := sum_mono (List.range J) step
  rw [List.sum_map_add,List.sum_map_mul_left,List.sum_map_mul_left,List.sum_map_mul_left] at a
  have : g-1 < ((List.range J).map fun j => D j * w j).sum := by
    apply lt_of_mul_lt_mul_left _ hQ.le
    linarith
  omega


open OMA.S_oeis_a069601

def boundGap (z : Region) (w : ℕ → ℤ) (b : ℕ → ℤ) (Q g err : ℤ) : Prop :=
  let p := baseBound z w
  let q := lossBound w
  soundBound z w p q ∧
  90*(Q*(2*g-2 + err) + 2*((List.range 10).map fun d => w d*b d).sum) <
    2*(10^z.first*(p+q)-q)

instance (z : Region) (w : ℕ → ℤ) (p q : ℤ) : Decidable (soundBound z w p q) := by
  unfold soundBound; infer_instance

set_option maxHeartbeats 1200000 in
theorem on_region {α : Type} (z : Region) (l : List α) (J : ℕ) (D : α → ℕ → ℤ)
    (g : α → ℤ) (r p a : ℤ) (b : ℕ → ℤ) (S : ℤ) (U : ℕ → ℕ → ℤ)
    (A : α → ℕ → ℤ) :
    let Q := 18*S
    (∀ w : ℕ → ℤ, (∀ e ∈ l, g e ≤ ((List.range J).map fun j => D e j * w j).sum) →
      ∃ t : ℕ, IsTriangular t ∧ ∀ d < 10, ((Nat.digits 10 t).count d : ℤ) =
        b d + ((List.range J).map fun j => lattice r j d * w j).sum) →
    (∀ e d, A e d = ((List.range J).map fun j => D e j * liftOf r S U j d).sum) →
    (0 < z.lo ∧ z.hi ≤ 100 ∧ z.first < 100 ∧ 10 ≤ J ∧ (r = 3 ∨ r = 9) ∧ 0 < Q ∧
     ((List.range 10).map b).sum % 2 = p ∧
     ((List.range 10).map fun i => b i*i).sum % r = a ∧
     ∀ e ∈ l, boundGap z (A e) b Q (g e)
       ((List.range J).map fun j => if j < 10 then 0 else |D e j|).sum) →
    ∀ n : ℕ, z.contains (n+1) →
      let y := fun d => ((targetDigits n).count d : ℤ)
      ((List.range 10).map y).sum % 2 = p →
      ((List.range 10).map fun i => y i*i).sum % r = a →
      (Nat.digits 10 (OMA.S_oeis_a069601.a n) : Multiset ℕ) = targetDigits n := by
  intro Q htemplate hA h n hn y hp ha
  obtain ⟨hlo,hhi,hf,hJ,hr,hQ,hb,hb',hgap⟩ := h
  let s := fun j => ((List.range 10).map fun d => liftOf r S U j d * (y d - b d)).sum
  let w := fun j => (s j + Q/2) / Q
  have even : 2 ∣ ((List.range 10).map fun d => y d - b d).sum := by
    rw [sum_diff, Int.dvd_iff_emod_eq_zero]
    omega
  have weighted : r ∣ ((List.range 10).map fun d => (y d - b d)*d).sum := by
    simp only [sub_mul, sum_diff]
    rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod, ha, hb', sub_self, Int.zero_emod]
  obtain ⟨hex,heq⟩ := grid J hJ r Q (by omega) hQ s (fun d => y d-b d)
    even weighted (lift_image J hJ r S hr U (fun d => y d-b d))
  have gaps (e : α) (he : e ∈ l) :
      g e ≤ ((List.range J).map fun j => D e j * w j).sum := by
    apply round_strict J Q hQ (g e) (D e) s hex
    have hsum : ((List.range J).map fun j => D e j * s j).sum =
        mass (A e) (n+1) - ((List.range 10).map fun d => A e d * b d).sum := by
      dsimp only [s]
      rw [dot_dot J (D e) (liftOf r S U) (fun d => y d-b d)]
      simp only [← hA e, mul_sub, sum_diff, y, count_range, mass]
    rw [hsum]
    obtain ⟨hs,hh⟩ := hgap e he
    have hmin := region_bound z (n+1) hn hlo hhi hf (A e) hs
    linarith only [hh,hmin]
  obtain ⟨t,ht,hc⟩ := htemplate w gaps
  apply target_of_counts n t ht
  intro d hd
  rw [hc d hd]
  change b d + _ = y d
  exact (congrArg (b d + ·) (heq d hd).symm).trans (by ring)


/-! ## Checking templates -/

open OMA.S_oeis_a069601

def diag (u : ℕ) := (u/320,u/10%32)
def carry (u : ℕ) := u%10

def coeff (c : ℕ → ℤ) (p : ℕ × ℕ) : ℤ :=
  (if p.1 = p.2 then (2:ℤ) else 4) * c p.1 * c p.2 +
    if p.1 = 0 then 3*c p.2 else 0

def ending (c : ℕ → ℤ) (e : ℕ × ℕ) : List ℕ :=
  let d := carry e.2
  let v := (1000 * (d : ℤ) + coeff c (diag e.1) - carry e.1).toNat / 9
  if v/100 ≠ d then [v%10,v/10%10,v/100] else
  if v/10%10 ≠ d then [v%10,v/10%10] else
  if v%10 ≠ d then [v%10] else []

def delta (V : ℕ → ℕ → ℤ) (e : ℕ × ℕ) (j : ℕ) :=
  let F := fun u => V j (diag u).1 + V j (diag u).2
  F e.2 - F e.1

def pattern (J : ℕ) (P : List ℕ) (t m : ℕ) (c : ℕ → ℤ)
    (V : ℕ → ℕ → ℤ) (r : ℤ) (b : ℕ → ℤ) : Prop :=
  let l := P.zip P.tail
  0 < m ∧ 9*(m:ℤ) + carry t = coeff c (diag t) ∧ diag 0 = (0,0) ∧ carry 0 = 0 ∧
  l.map Prod.fst ++ [t] = 0 :: l.map Prod.snd ∧
  ((l.map Prod.fst ++ [t]).map diag).Perm
    ((List.range (J+1)).flatMap fun j => (List.range (j+1)).map fun i => (i,j)) ∧
  (∀ e ∈ l, (∀ d ∈ ending c e, d < 10) ∧ carry e.2 < 10 ∧
    9 * ((Nat.ofDigits 10 (ending c e) : ℕ) : ℤ) + carry e.1 =
      (carry e.2 : ℤ) * 10^(ending c e).length + coeff c (diag e.1)) ∧
  (∀ j ∈ List.range J, V j 0 = 0) ∧
  (∀ d ∈ List.range 10, b d = ((Nat.digits 10 m).count d : ℤ) +
    (l.map fun e => ((ending c e).count d : ℤ) -
      if carry e.2 = d then ((ending c e).length : ℤ) else 0).sum) ∧
  (∀ d ∈ List.range 10, ∀ j ∈ List.range J, lattice r j d =
    ((l.filter (fun e => carry e.2 == d)).map fun e => delta V e j).sum)

def forward (J : ℕ) (V : ℕ → ℕ → ℤ) (r S : ℤ) (U : ℕ → ℕ → ℤ) (d i : ℕ) : ℤ :=
  ((List.range J).map fun j => V j i * liftOf r S U j d).sum

theorem forward_spec (J : ℕ) (V : ℕ → ℕ → ℤ) (r S : ℤ) (U : ℕ → ℕ → ℤ)
    (e : ℕ × ℕ) (d : ℕ) :
    delta (forward J V r S U) e d =
      ((List.range J).map fun j => delta V e j * liftOf r S U j d).sum := by
  simp only [delta,forward,sub_mul,add_mul,sum_diff,List.sum_map_add]

def margins (z : Region) (J : ℕ) (P : List ℕ) (c : ℕ → ℤ)
    (V : ℕ → ℕ → ℤ) (r p a : ℤ) (b : ℕ → ℤ) (S : ℤ) (U : ℕ → ℕ → ℤ) : Prop :=
  0 < z.lo ∧ z.hi ≤ 100 ∧ z.first < 100 ∧ 10 ≤ J ∧ (r = 3 ∨ r = 9) ∧ 0 < 18*S ∧
  ((List.range 10).map b).sum % 2 = p ∧
  ((List.range 10).map fun i => b i*i).sum % r = a ∧
  ∀ e ∈ P.zip P.tail, boundGap z (delta (forward J V r S U) e) b (18*S) (ending c e).length
    ((List.range J).map fun j => if j < 10 then 0 else |delta V e j|).sum

def covers (z : Region) (r p a : ℤ) : Prop :=
  ∀ n : ℕ, z.contains (n+1) →
    let y := fun d => ((targetDigits n).count d : ℤ)
    ((List.range 10).map y).sum % 2 = p →
    ((List.range 10).map fun i => y i*i).sum % r = a →
    (Nat.digits 10 (OMA.S_oeis_a069601.a n) : Multiset ℕ) = targetDigits n

theorem region_test (z : Region) (J : ℕ) (P : List ℕ) (t m : ℕ) (c : ℕ → ℤ)
    (V : ℕ → ℕ → ℤ) (r p a : ℤ) (b : ℕ → ℤ) (S : ℤ) (U : ℕ → ℕ → ℤ)
    (h : pattern J P t m c V r b) (g : margins z J P c V r p a b S U) :
    covers z r p a :=
  on_region z (P.zip P.tail) J (delta V) (fun e => (ending c e).length)
    r p a b S U (delta (forward J V r S U))
    (template diag carry _ 0 t (ending c) (J+1) m c (List.range J) V (lattice r) b h)
    (forward_spec J V r S U) g

end DecimalTriangles

/-! ## Reading the coefficient and exponent tables -/

/-
For the small signed entries we store x as x + floor(base/2). The
least significant field comes first. Table.J counts the variable
exponents, Table.S is a scale factor, and Table.path stores a sample
point that determines the order of the pair sums. Each row of vx gives
one column of V, omitting the initial zero. The rows of ux give the
free coordinates of the linear lift, scaled by 18 times Table.S.
Each EndData supplies the leading coefficient, the positive top block
and the ten constant offsets.
-/
namespace DecimalTriangles

def getInt (q v i : ℕ) : ℤ :=
  (↑(v / q^i % q) : ℤ) - ↑(q / 2)

structure Table where
  J : ℕ
  r : ℕ
  S : ℕ
  base : ℕ
  cs : ℕ
  path : ℕ
  vx : ℕ
  ux : ℕ

structure EndData where
  last : ℕ
  m : ℕ
  b : ℕ

namespace Table

def c (T : Table) (E : EndData) (i : ℕ) : ℤ :=
  if i = T.J then E.last else getInt 19 T.cs i

def V (T : Table) (j i : ℕ) : ℤ :=
  if i = 0 then 0 else getInt T.base T.vx (j*T.J+(i-1))

def U (T : Table) (j d : ℕ) : ℤ :=
  getInt (128*T.S) T.ux ((j-10)*10+d)

end Table


def memo (n : ℕ) (f : ℕ → ℤ) (i : ℕ) : ℤ :=
  ((List.range n).map f).getD i (f i)

theorem memo_eq (n : ℕ) (f : ℕ → ℤ) : memo n f = f := by
  funext i
  unfold memo List.getD
  by_cases h : i < n
  · rw [List.getElem?_eq_getElem (by simpa using h)]
    simp
  · rw [List.getElem?_eq_none (by simp; omega)]
    rfl

def cache (n : ℕ) (A : ℕ → ℕ → ℤ) (d i : ℕ) : ℤ :=
  let M := (List.range 10).map fun j => (List.range n).map (A j)
  ((M.getD d []).getD i (A d i))

theorem cache_eq (n : ℕ) (A : ℕ → ℕ → ℤ) : cache n A = A := by
  funext d i
  unfold cache List.getD
  dsimp only
  by_cases hd : d < 10
  · rw [List.getElem?_eq_getElem (i := d) (by simpa using hd)]
    simp only [List.getElem_map, List.getElem_range, Option.getD_some]
    by_cases hi : i < n
    · rw [List.getElem?_eq_getElem (by simpa using hi)]
      simp
    · rw [List.getElem?_eq_none (by simp; omega)]
      rfl
  · rw [List.getElem?_eq_none (i := d) (by simp; omega)]
    simp

end DecimalTriangles

/-
The sample point only suggests an ordering. We check the permutation,
every carry, and all gaps separately. For each position the state is
10 times the pair code (32i+j), plus the incoming carry.
-/
namespace DecimalTriangles

def Table.guess (T : Table) (i : ℕ) :=
  if i = 0 then 0 else T.path/4096^(i-1)%4096

def place (a : ℕ) : List ℕ → List ℕ
  | [] => [a]
  | b::l => if b ≤ a then a::b::l else b::place a l

def Table.order (T : Table) :=
  let X := fun v : ℕ => T.guess (v/32) + T.guess (v%32)
  let L := (List.range (T.J+1)).flatMap fun j => (List.range (j+1)).map fun i => i*32+j
  ((L.map fun v => X v * 1024 + v).foldr place []).map (· % 1024)

def steps (c : ℕ → ℤ) : List ℕ → ℕ → List ℕ → List ℕ
  | [], _, acc => acc
  | [v], _, acc => v*10 :: acc
  | v::u::L, d, acc =>
    let r := (((d : ℤ) + coeff c (v/32,v%32)) % 9).toNat
    let b := if r = 0 ∧ coeff c (u/32,u%32) < 0 then 9 else r
    steps c (u::L) r ((v*10+b) :: acc)

def Table.states (T : Table) (E : EndData) := steps (T.c E) T.order 0 []


/-! ## Checking both parities with the same order of terms -/


def bias (e : EndData) := getInt 128 e.b

def Table.valid (z : Region) (T : Table) (P : List ℕ) (a : ℤ)
    (L : List (ℤ × EndData)) : Prop :=
  let r : ℤ := T.r
  let S : ℤ := T.S
  let M := cache (T.J+1) (forward T.J T.V r S T.U)
  0 < z.lo ∧ z.hi ≤ 100 ∧ z.first < 100 ∧ 10 ≤ T.J ∧ (r = 3 ∨ r = 9) ∧ 0 < 18*S ∧
  (∀ f ∈ L,
    ((List.range 10).map (bias f.2)).sum % 2 = f.1 ∧
    ((List.range 10).map fun i => bias f.2 i*i).sum % r = a ∧
    pattern T.J P (P.getLastD 0) f.2.m (T.c f.2) T.V r (bias f.2)) ∧
  ∀ e ∈ P.zip P.tail,
    let D := memo 10 (delta M e)
    let E := ((List.range T.J).map fun j => if j < 10 then 0 else |delta T.V e j|).sum
    let u := baseBound z D
    let q := lossBound D
    soundBound z D u q ∧
    ∀ f ∈ L, 90*(18*S*(2*((ending (T.c f.2) e).length:ℤ)-2 + E) +
      2*((List.range 10).map fun d => D d*bias f.2 d).sum) < 2*(10^z.first*(u+q)-q)

theorem Table.valid_ok (z : Region) (T : Table) (P : List ℕ) (a : ℤ)
    (L : List (ℤ × EndData)) (h : Table.valid z T P a L) :
    ∀ f ∈ L, covers z T.r f.1 a := by
  intro f hf
  simp only [Table.valid,memo_eq,cache_eq] at h
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩ := h
  obtain ⟨hp,ha,hc⟩ := h7 f hf
  refine region_test z T.J P (P.getLastD 0) f.2.m (T.c f.2) T.V T.r f.1 a (bias f.2)
    T.S T.U hc ⟨h1,h2,h3,h4,h5,h6,hp,ha,?_⟩
  intro e he
  exact ⟨(h8 e he).1,(h8 e he).2 f hf⟩

theorem pair_ok (z : Region) (T : Table) (E F : EndData) (a : ℤ)
    (h : Table.valid z T (T.states E) a [(0,E),(1,F)]) :
    covers z T.r 0 a ∧ covers z T.r 1 a := by
  have v := Table.valid_ok z T _ a _ h
  exact ⟨v (0,E) (by simp),v (1,F) (by simp)⟩

theorem single_ok (z : Region) (T : Table) (F : EndData) (a : ℤ)
    (h : Table.valid z T (T.states F) a [(1,F)]) :
    covers z T.r 1 a :=
  Table.valid_ok z T _ a _ h (1,F) (by simp)


def checkGaps (z : Region) (T : Table) (P : List ℕ) (L : List (ℤ × EndData)) : Bool :=
  let r : ℤ := T.r
  let S : ℤ := T.S
  let M := cache (T.J+1) (forward T.J T.V r S T.U)
  (P.zip P.tail).all fun e =>
    let D := memo 10 (delta M e)
    let E := ((List.range T.J).map fun j => if j < 10 then 0 else |delta T.V e j|).sum
    let u := baseBound z D
    let q := lossBound D
    decide (soundBound z D u q) &&
      (L.all fun f => decide (90*(18*S*(2*((ending (T.c f.2) e).length:ℤ)-2 + E) +
        2*((List.range 10).map fun d => D d*bias f.2 d).sum) < 2*(10^z.first*(u+q)-q)))


/-! ## Verifying integer vectors in a single equality -/

open Finset

/-- Signed positional encoding. Equality can be read one field at
a time if the difference in each field has magnitude below the radix. -/
def code (m : ℕ) (f : ℕ → ℤ) : ℤ :=
  ((List.range m).map fun j => f j * 262144^j).sum

theorem code_next (m : ℕ) (f : ℕ → ℤ) :
    code (m+1) f = f 0 + 262144 * code m (fun i => f (i+1)) := by
  have eq (n : ℕ) (g : ℕ → ℤ) : ((List.range n).map g).sum = ∑ i ∈ range n, g i := by
    induction n with
    | zero => simp
    | succ n ih => simp [List.range_succ,sum_range_succ,ih]
  rw [code,code,eq,eq,sum_range_succ', Finset.mul_sum, pow_zero, mul_one, add_comm]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [pow_succ]; ring

theorem code_inj (m : ℕ) (f g : ℕ → ℤ)
    (h : ∀ i < m, |f i - g i| < 262144) (e : code m f = code m g) :
    ∀ i < m, f i = g i := by
  induction m generalizing f g with
  | zero => simp
  | succ m ih =>
    rw [code_next,code_next] at e
    have a := abs_lt.mp (h 0 (by omega))
    rintro (_|i) hi
    · omega
    · exact ih (fun i => f (i+1)) (fun i => g (i+1)) (fun i h' => h _ (by omega))
        (by omega) i (by omega)

theorem code_sum {α : Type} (l : List α) (m : ℕ) (f : α → ℕ → ℤ) :
    code m (fun j => (l.map fun e => f e j).sum) = (l.map fun e => code m (f e)).sum := by
  simp only [code,← List.sum_map_mul_right]
  exact sum_comm _ _ (fun j e => f e j * 262144^j)

theorem abs_sum {α : Type} (l : List α) (f : α → ℤ) (k : ℤ)
    (h : ∀ e ∈ l, |f e| ≤ k) : |(l.map f).sum| ≤ l.length*k := by
  induction l with
  | nil => simp
  | cons e l ih =>
    obtain ⟨h,hl⟩ := List.forall_mem_cons.mp h
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact (abs_add_le _ _).trans (by rw [add_comm]; exact add_le_add (ih hl) h)

def vcode (T : Table) := memo (T.J+1) fun i => code T.J (fun j => T.V j i)

def jump (T : Table) (e : ℕ × ℕ) : ℤ :=
  let X := fun v => vcode T (diag v).1 + vcode T (diag v).2
  X e.2 - X e.1

theorem jump_eq (T : Table) (e : ℕ × ℕ) : jump T e = code T.J (delta T.V e) := by
  simp only [jump,vcode,memo_eq,code,delta,sub_mul,add_mul,sum_diff,List.sum_map_add]

theorem field_bound (q v i : ℕ) (h : 0 < q) (hu : q ≤ 256) :
    |getInt q v i| ≤ 256 := by
  have := Nat.mod_lt (v/q^i) h
  rw [getInt,abs_le]; omega

theorem lattice_bound (r : ℕ) (hr : r ≤ 9) (j d : ℕ) : |lattice r j d| ≤ 9 := by
  unfold lattice
  split_ifs <;> rw [abs_le] <;> omega

def matrixTest (T : Table) (l : List (ℕ × ℕ)) : Bool :=
  decide (0 < T.base ∧ T.base ≤ 256 ∧ T.r ≤ 9 ∧ l.length ≤ 240) &&
  ((List.range 10).all fun d =>
    code T.J (fun j => lattice T.r j d) ==
    ((l.filter (fun e => carry e.2 == d)).map (jump T)).sum)

theorem matrixTest_ok (T : Table) (l : List (ℕ × ℕ)) (h : matrixTest T l = true) :
    ∀ d ∈ List.range 10, ∀ j ∈ List.range T.J, lattice T.r j d =
      ((l.filter (fun e => carry e.2 == d)).map fun e => delta T.V e j).sum := by
  simp only [matrixTest,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,beq_iff_eq] at h
  obtain ⟨⟨hp,hb,hr,hl⟩,hq⟩ := h
  intro d hd
  let L := l.filter fun e => carry e.2 == d
  have hlen : L.length ≤ 240 := le_trans (List.length_filter_le _ _) hl
  have hv (j i : ℕ) : |T.V j i| ≤ 256 := by
    rw [Table.V]; split
    · norm_num
    · exact field_bound _ _ _ hp hb
  have hdelta (j : ℕ) (e : ℕ × ℕ) (_ : e ∈ L) : |delta T.V e j| ≤ 1024 := by
    dsimp only [delta]
    have h1 := abs_le.mp (hv j (diag e.1).1)
    have h2 := abs_le.mp (hv j (diag e.1).2)
    have h3 := abs_le.mp (hv j (diag e.2).1)
    have h4 := abs_le.mp (hv j (diag e.2).2)
    rw [abs_le]; omega
  have he : code T.J (fun j => lattice T.r j d) =
      code T.J (fun j => (L.map (fun e => delta T.V e j)).sum) := by
    rw [code_sum L T.J (delta T.V), hq d hd]
    exact congrArg List.sum (List.map_congr_left fun e _ => jump_eq T e)
  intro j hj
  apply code_inj T.J _ _ _ he j (List.mem_range.mp hj)
  intro k _
  have a := abs_le.mp (lattice_bound T.r hr k d)
  have b := abs_le.mp (abs_sum L _ 1024 (hdelta k))
  rw [abs_lt]; omega


/-! ## Offsets from the terminal words -/

open Finset

def countsCode (l : List ℕ) := (l.map fun d => (262144:ℤ)^d).sum

theorem code_counts (l : List ℕ) (h : ∀ i ∈ l, i < 10) :
    code 10 (fun i => (l.count i : ℤ)) = countsCode l := by
  have eq (n : ℕ) (g : ℕ → ℤ) : ((List.range n).map g).sum = ∑ i ∈ range n, g i := by
    induction n with
    | zero => simp
    | succ n ih => simp [List.range_succ,sum_range_succ,ih]
  rw [code,eq,countsCode,Finset.sum_list_map_count,Finset.sum_subset (s₂ := range 10)
    (fun d hd => mem_range.mpr (h d (List.mem_toFinset.mp hd)))
    (by intro d _ hd
        rw [List.count_eq_zero_of_not_mem (fun h => hd (List.mem_toFinset.mpr h)), zero_smul])]
  simp only [nsmul_eq_mul]

def offset (c : ℕ → ℤ) (e : ℕ × ℕ) (d : ℕ) : ℤ :=
  ((ending c e).count d : ℤ) - if carry e.2 = d then ((ending c e).length : ℤ) else 0

def edgeCode (c : ℕ → ℤ) (e : ℕ × ℕ) :=
  countsCode (ending c e) - (ending c e).length * (262144:ℤ)^(carry e.2)

theorem code_offset (c : ℕ → ℤ) (e : ℕ × ℕ) (h : ∀ d ∈ ending c e, d < 10) :
    code 10 (offset c e) = edgeCode c e := by
  have hm : carry e.2 ∈ List.range 10 :=
    List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have aux : code 10 (fun d => if carry e.2 = d then ((ending c e).length : ℤ) else 0) =
      (ending c e).length * (262144:ℤ)^(carry e.2) := by
    simp only [code,ite_mul,zero_mul, @eq_comm ℕ (carry e.2)]
    rw [List.sum_map_ite_eq,List.sum_map_zero,List.count_eq_one_of_mem List.nodup_range hm]
    simp
  rw [edgeCode, ← code_counts _ h, ← aux]
  simp only [code,offset,sub_mul,sum_diff]

def offsetTest (l : List (ℕ × ℕ)) (c : ℕ → ℤ) (F : EndData) :=
  decide (l.length ≤ 240 ∧ (Nat.digits 10 F.m).length ≤ 8) &&
    (code 10 (bias F) == countsCode (Nat.digits 10 F.m) + (l.map (edgeCode c)).sum)

theorem offsetTest_ok (l : List (ℕ × ℕ)) (c : ℕ → ℤ) (F : EndData)
    (h : offsetTest l c F = true) (hl : ∀ e ∈ l, ∀ d ∈ ending c e, d < 10) :
    ∀ d ∈ List.range 10, bias F d = ((Nat.digits 10 F.m).count d : ℤ) +
      (l.map fun e => offset c e d).sum := by
  simp only [offsetTest,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨h1,h2⟩,he⟩ := h
  let y := fun d => ((Nat.digits 10 F.m).count d : ℤ) + (l.map fun e => offset c e d).sum
  have hcode : code 10 (bias F) = code 10 y := by
    have hadd (f g : ℕ → ℤ) : code 10 (fun d => f d + g d) = code 10 f + code 10 g := by
      simp only [code,add_mul,List.sum_map_add]
    dsimp only [y]
    rw [hadd,code_counts _ (fun _ h => Nat.digits_lt_base (by decide) h),
      code_sum l 10 (offset c),he,List.map_congr_left (l := l)
        (f := fun e => code 10 (offset c e)) (g := edgeCode c) (fun e h => code_offset c e (hl e h))]
  have hsmall (e : ℕ × ℕ) : (ending c e).length ≤ 3 := by
    dsimp only [ending]
    split_ifs <;> simp
  have hb (d : ℕ) (e : ℕ × ℕ) (_ : e ∈ l) : |offset c e d| ≤ 3 := by
    have := hsmall e
    have := List.count_le_length (a := d) (l := ending c e)
    rw [abs_le,offset]; split_ifs <;> omega
  intro d hd
  apply code_inj 10 _ _ _ hcode d (List.mem_range.mp hd)
  intro i _
  have h3 := abs_le.mp (abs_sum l _ 3 (hb i))
  have h4 : -256 ≤ bias F i ∧ bias F i ≤ 256 :=
    abs_le.mp (field_bound 128 F.b i (by decide) (by decide))
  have h5 := List.count_le_length (a := i) (l := Nat.digits 10 F.m)
  dsimp only [y]
  rw [abs_lt]; omega


/-! ## Verifying all the entries of a table -/


def pathTest (T : Table) (P : List ℕ) : Bool :=
  let l := P.zip P.tail
  let t := P.getLastD 0
  (l.map Prod.fst ++ [t] == 0 :: l.map Prod.snd) &&
  decide (((l.map Prod.fst ++ [t]).map diag).Perm
    ((List.range (T.J+1)).flatMap fun j => (List.range (j+1)).map fun i => (i,j))) &&
  matrixTest T l

def lowTest (P : List ℕ) (c : ℕ → ℤ) (F : EndData) : Bool :=
  let l := P.zip P.tail
  let t := P.getLastD 0
  decide (0 < F.m) && (9*(F.m:ℤ) + carry t == coeff c (diag t)) &&
  (l.all fun e =>
    let w := ending c e
    w.all (fun i => decide (i < 10)) &&
    (9 * ((Nat.ofDigits 10 w : ℕ) : ℤ) + carry e.1 ==
      (carry e.2 : ℤ) * 10^w.length + coeff c (diag e.1))) &&
  offsetTest l c F

def inspect (z : Region) (T : Table) (P : List ℕ) (a : ℤ) (L : List (ℤ × EndData)) : Bool :=
  decide (0 < z.lo ∧ z.hi ≤ 100 ∧ z.first < 100 ∧ 10 ≤ T.J ∧ (T.r = 3 ∨ T.r = 9) ∧ 0 < T.S) &&
  pathTest T P &&
  (L.all fun f =>
    (((List.range 10).map (bias f.2)).sum % 2 == f.1) &&
    (((List.range 10).map fun i => bias f.2 i*i).sum % (T.r:ℤ) == a) &&
    lowTest P (T.c f.2) f.2) &&
  checkGaps z T P L

theorem inspect_ok (z : Region) (T : Table) (P : List ℕ) (a : ℤ)
    (L : List (ℤ × EndData)) (h : inspect z T P a L = true) : Table.valid z T P a L := by
  simp only [inspect,pathTest,lowTest,checkGaps,Bool.and_eq_true,decide_eq_true_eq,
    beq_iff_eq,List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hlo,hhi,hf,hJ,hr,hS⟩,⟨⟨he,hperm⟩,hB⟩⟩,h0⟩,hg⟩ := h
  refine ⟨hlo,hhi,hf,hJ,by omega,by positivity,?_,hg⟩
  intro f hf'
  obtain ⟨⟨hp,ha⟩,⟨⟨⟨hm,ht⟩,hb⟩,hc⟩⟩ := h0 f hf'
  refine ⟨hp,ha,hm,ht,by decide,by decide,he,hperm,?_,?_,?_,matrixTest_ok T _ hB⟩
  · exact fun e he => ⟨(hb e he).1,Nat.mod_lt _ (by decide),(hb e he).2⟩
  · intro j _
    simp [Table.V]
  · exact offsetTest_ok _ _ _ hc (fun e he => (hb e he).1)


/-! ## Finite checks using packed decimal histograms -/


def weight (n : ℕ) : ℕ := 2^(16*n)

def pack : ℕ → ℕ → ℕ
  | 0, z => weight z
  | k+1, z =>
    let B := 10^(2^k)
    if z % ((B*B-1)/9) = 0 then 2^(k+1) * weight (z/((B*B-1)/9))
    else pack k (z%B) + pack k (z/B)


theorem rep_val (d n : ℕ) :
    9 * (Nat.ofDigits 10 (List.replicate n d) : ℕ) = (10^n - 1)*d := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, Nat.ofDigits_cons, pow_succ]
    have hp : 0 < (10:ℕ)^n := by positivity
    rw [Nat.sub_mul] at ih ⊢
    have hl : d ≤ 10^n*d := by simpa using Nat.mul_le_mul_right d hp
    rw [mul_right_comm (10^n) 10 d]
    omega

theorem pack_spec (k z : ℕ) (hz : z < 10^(2^k)) :
    ∃ l : List ℕ, l.length = 2^k ∧ (∀ d ∈ l, d < 10) ∧
      (Nat.ofDigits 10 l : ℕ) = z ∧ (l.map weight).sum = pack k z := by
  induction k generalizing z with
  | zero =>
    refine ⟨[z],rfl,?_,?_,?_⟩
    · simpa using hz
    · simp
    · simp [pack]
  | succ k ih =>
    let B := 10^(2^k)
    let R := (B*B-1)/9
    have e : (10:ℕ)^(2^(k+1)) = B*B := by rw [pow_succ, pow_mul, sq]
    rw [e] at hz
    rw [pack]
    by_cases h : z % R = 0
    · rw [if_pos h]
      have hR : 9 * R = B*B - 1 := by
        have hr : 9 ∣ (B*B-1) := by
          rw [← e]
          simpa using Nat.sub_dvd_pow_sub_pow 10 1 (2^(k+1))
        exact Nat.mul_div_cancel' hr
      have hB : 1 < B := Nat.one_lt_pow (by positivity) (by decide)
      have hB' : 1 < B*B := one_lt_mul_of_lt_of_le hB hB.le
      have hp : 0 < R := by omega
      have hv : z/R * R = z := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h)
      have hd : z/R < 10 := (Nat.div_lt_iff_lt_mul hp).mpr (by omega)
      refine ⟨List.replicate (2^(k+1)) (z/R),List.length_replicate,?_,?_,?_⟩
      · intro d h
        exact (List.mem_replicate.mp h).2 ▸ hd
      · apply Nat.eq_of_mul_eq_mul_left (show 0 < 9 by decide)
        rw [rep_val, e, ← hR, mul_assoc, mul_comm R, hv]
      · rw [List.map_replicate, List.sum_replicate, smul_eq_mul]
    · rw [if_neg h]
      have hB : 0 < B := by dsimp [B]; positivity
      obtain ⟨l,hl,hl',hlv,hlw⟩ := ih (z%B) (Nat.mod_lt _ hB)
      obtain ⟨u,hu,hu',huv,huw⟩ := ih (z/B) ((Nat.div_lt_iff_lt_mul hB).mpr hz)
      refine ⟨l++u, ?_, List.forall_mem_append.mpr ⟨hl',hu'⟩, ?_, ?_⟩
      · rw [List.length_append, hl, hu, pow_succ, mul_two]
      · rw [Nat.ofDigits_append, hl, hlv, huv]
        exact Nat.mod_add_div z B
      · rw [List.map_append, List.sum_append, hlw, huw]


theorem mass_pack (k z : ℕ) (hz : z < 10^(2^k)) :
    pack k z + (Nat.digits 10 z).length =
    ((Nat.digits 10 z).map weight).sum + 2^k := by
  obtain ⟨l,hl,hd,hval,hpack⟩ := pack_spec k z hz
  have h := (prepend l hd 1 (by decide)).2
  rw [hval,hl,mul_one] at h
  have hlen := (Nat.digits_length_le_iff (by decide : 1 < 10) z).mpr hz
  let e := 2^k - (Nat.digits 10 z).length
  have eq : z + 10^(2^k) =
      z + 10^(Nat.digits 10 z).length * (10^e * 1) := by
    rw [mul_one, ← pow_add, Nat.add_sub_of_le hlen]
  rw [eq, ← Nat.digits_append_digits (by decide), Nat.digits_base_pow_mul (by decide) (by decide),
      ← List.append_assoc] at h
  have eq' := List.append_cancel_right h
  rw [← eq', List.map_append, List.sum_append, List.map_replicate, List.sum_replicate,
    smul_eq_mul, show weight 0 = 1 by rfl, mul_one] at hpack
  dsimp only [e] at hpack
  omega

theorem encode_eq (B m : ℕ) (hB : 1 < B) (x y : ℕ → ℕ)
    (hx : ∀ d < m, x d < B) (hy : ∀ d < m, y d < B)
    (he : (∑ d ∈ Finset.range m, x d * B^d) = ∑ d ∈ Finset.range m, y d * B^d) :
    ∀ d < m, x d = y d := by
  induction m generalizing x y with
  | zero => simp
  | succ m ih =>
    have split (f : ℕ → ℕ) :
        (∑ d ∈ Finset.range (m+1), f d * B^d) =
        B*(∑ d ∈ Finset.range m, f (d+1)*B^d) + f 0 := by
      rw [Finset.sum_range_succ', Finset.mul_sum, pow_zero, mul_one]
      simp_rw [pow_succ]
      congr 1
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [split,split] at he
    have h0 : x 0 = y 0 := by
      have t := congrArg (· % B) he
      simpa only [Nat.mul_add_mod, Nat.mod_eq_of_lt (hx 0 (by omega)),
        Nat.mod_eq_of_lt (hy 0 (by omega))] using t
    rw [h0] at he
    have h := ih (fun d => x (d+1)) (fun d => y (d+1))
      (fun d hd => hx _ (by omega)) (fun d hd => hy _ (by omega))
      (Nat.eq_of_mul_eq_mul_left (by omega : 0 < B) (Nat.add_right_cancel he))
    rintro (_|d) hd
    · exact h0
    · exact h d (by omega)


open OMA.S_oeis_a069601 Finset

def freq : ℕ → ℕ → ℕ → ℕ
  | 0, N, d => if 0 < d ∧ d < N then 1 else 0
  | k+1, N, d =>
    if N < 10 then (if 0 < d ∧ d < N then 1 else 0) else
    let q := N / 10
    let r := N % 10
    (10-r)*freq k q d + r*freq k (q+1) d + q +
      (if d < r then 1 else 0) - (if d = 0 then 1 else 0)

theorem freq_ok (k N d : ℕ) (hp : 0 < N) (hn : N ≤ 7 * 10^k + 2) (hd : d < 10) :
    (freq k N d : ℤ) = ∑ i ∈ range N, ((Nat.digits 10 i).count d : ℤ) := by
  let C := fun M j : ℕ => ∑ i ∈ range M, ((Nat.digits 10 i).count j : ℤ)
  have hc : ∀ M j, C M j = ∑ i ∈ range M, ((Nat.digits 10 i).count j : ℤ) := fun _ _ => rfl
  change _ = C N d
  induction k generalizing N with
  | zero =>
    rw [freq, low_count C hc N hp (by norm_num at hn; omega)]
    split_ifs <;> omega
  | succ k ih =>
    by_cases h : N < 10
    · rw [freq, if_pos h, low_count C hc N hp h]
      split_ifs <;> omega
    rw [freq,if_neg h]
    let q := N/10
    let r := N%10
    have hq : 0 < q := by dsimp [q]; omega
    have hr : r < 10 := Nat.mod_lt _ (by decide)
    have he : 10*q+r = N := by dsimp [q,r]; omega
    rw [pow_succ] at hn
    have hrec := count_rec C hc q r hq hr d hd
    rw [he, ← ih q hq (by omega), ← ih (q+1) (by omega) (by omega)] at hrec
    change (↑((10-r)*freq k q d + r*freq k (q+1) d + q +
      (if d < r then 1 else 0) - (if d = 0 then 1 else 0) : ℕ) : ℤ) = _
    rw [Nat.cast_sub (by split_ifs <;> omega), Nat.cast_add, Nat.cast_add, Nat.cast_add,
      Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_mul]
    push_cast
    exact hrec.symm

theorem mass_count (l : List ℕ) (hl : ∀ d ∈ l, d < 10) :
    (l.map weight).sum = ∑ d ∈ range 10, l.count d * 65536^d := by
  rw [Finset.sum_list_map_count, Finset.sum_subset (s₂ := range 10)
    (fun d hd => mem_range.mpr (hl d (List.mem_toFinset.mp hd)))
    (by
      intro d _ hd
      rw [List.count_eq_zero_of_not_mem (fun h => hd (List.mem_toFinset.mpr h)), zero_smul])]
  refine sum_congr rfl fun d _ => ?_
  rw [smul_eq_mul,weight,pow_mul]
  rfl

def tally (f : ℕ → ℕ) : ℕ := ((List.range 10).map f).sum

theorem tally_eq (f : ℕ → ℕ) : tally f = ∑ d ∈ range 10, f d := by
  have eq (m : ℕ) : ((List.range m).map f).sum = ∑ d ∈ range m, f d := by
    induction m with
    | zero => simp
    | succ m ih => simp [List.range_succ, sum_range_succ, ih]
  exact eq 10

theorem target_freq (n d : ℕ) (hn : n < 65536) (hd : d < 10) :
    freq 4 (n+1) d = (targetDigits n).count d := by
  apply Int.ofNat_inj.mp
  rw [count_range, freq_ok 4 (n+1) d (by omega) (by norm_num; omega) hd]

theorem freq_length (n : ℕ) (hn : n < 65536) :
    tally (freq 4 (n+1)) = (targetDigits n).card := by
  rw [tally_eq]
  calc
    _ = ∑ d ∈ range 10, (targetDigits n).count d :=
      sum_congr rfl fun d hd => target_freq n d hn (mem_range.mp hd)
    _ = _ := Multiset.sum_count_eq_card (fun _ h => mem_range.mpr (target_lt h))


open OMA.S_oeis_a069601 Finset

/-- A finite check for any proposed triangular index. The digit counts
are encoded in base 65536. Their length bound excludes carries between
the ten coordinates. -/
def fitsIndex (n k : ℕ) : Prop :=
  let f := freq 4 (n+1)
  let m := tally f
  let t := k*(k+1)/2
  m ≤ 32768 ∧ 10^(m-1) ≤ t ∧ t < 10^m ∧
    pack 15 t + m = tally (fun d => f d * weight d) + 32768

instance (n k : ℕ) : Decidable (fitsIndex n k) := by unfold fitsIndex; infer_instance

theorem fitsIndex_ok (n k : ℕ) (hn : n < 65536) (h : fitsIndex n k) :
    (Nat.digits 10 (a n) : Multiset ℕ) = targetDigits n := by
  let t := k*(k+1)/2
  let m := tally (freq 4 (n+1))
  change m ≤ 32768 ∧ 10^(m-1) ≤ t ∧ t < 10^m ∧
    pack 15 t + m = tally (fun d => freq 4 (n+1) d * weight d) + 32768 at h
  obtain ⟨hm,hlo,hhi,he⟩ := h
  have len : (Nat.digits 10 t).length = m := by
    have hl := (Nat.digits_length_le_iff (by decide : 1 < 10) t).mpr hhi
    have hu := mt (Nat.digits_length_le_iff (by decide : 1 < 10) t (k := m-1)).mp (not_lt.mpr hlo)
    omega
  have ht : t < 10^(2^15) := (Nat.digits_length_le_iff (by decide) t).mp (by rw [len]; exact hm)
  have hmass := mass_pack 15 t ht
  rw [len,mass_count _ (fun _ hd => Nat.digits_lt_base (by decide) hd)] at hmass
  rw [tally_eq] at he
  have hwei (d : ℕ) : weight d = 65536^d := by rw [weight,pow_mul];rfl
  simp_rw [hwei] at he
  have hsum : (∑ d ∈ range 10, (Nat.digits 10 t).count d * 65536^d) =
      ∑ d ∈ range 10, freq 4 (n+1) d * 65536^d := by omega
  have hleft (d : ℕ) (_ : d < 10) : (Nat.digits 10 t).count d < 65536 := by
    have hle := List.count_le_length (a := d) (l := Nat.digits 10 t)
    omega
  have hright (d : ℕ) (hd : d < 10) : freq 4 (n+1) d < 65536 := by
    rw [target_freq n d hn hd]
    have hle := Multiset.count_le_card d (targetDigits n)
    have hh : m = (targetDigits n).card := freq_length n hn
    omega
  have hcount := encode_eq 65536 10 (by decide) _ _ hleft hright hsum
  refine target_of_counts n t ⟨k,rfl⟩ fun d hd => ?_
  rw [hcount d hd, target_freq n d hn hd]


/-! ## Fixed widths for fast reduction -/


/-- Value of a fixed-width block, with the low digit count in
the low field. If the block is uniform we can tally it in one step. -/
def halves (B n : ℕ) (f : ℕ → ℕ) (z : ℕ) : ℕ :=
  let R := Nat.div (Nat.sub (Nat.mul B B) 1) 9
  cond (Nat.beq (Nat.mod z R) 0)
    (Nat.mul n (weight (Nat.div z R)))
    (Nat.add (f (Nat.mod z B)) (f (Nat.div z B)))

def pairBlock (k : ℕ) := halves (Nat.pow 10 (Nat.pow 2 k)) (Nat.pow 2 (k+1))

def blocks : ℕ → ℕ → ℕ
  | 0 => weight
  | k+1 => pairBlock k (blocks k)

theorem blocks_eq (k : ℕ) : blocks k = pack k := by
  induction k with
  | zero =>
    funext z
    rw [blocks,pack]
  | succ k ih =>
    funext z
    rw [blocks,ih,pack]
    let B : ℕ := 10^(2^k)
    let R := (B*B-1)/9
    change (bif Nat.beq (z%R) 0 then 2^(k+1)*weight (z/R)
            else pack k (z%B) + pack k (z/B)) = _
    simp only [Bool.cond_eq_ite, Nat.beq_eq,R,B]

/-- The fifteen splittings, with each width fixed in advance. -/
def histogram15 :=
  pairBlock 14 (pairBlock 13 (pairBlock 12 (pairBlock 11 (pairBlock 10 (pairBlock 9
    (pairBlock 8 (pairBlock 7 (pairBlock 6 (pairBlock 5 (pairBlock 4 (pairBlock 3
      (pairBlock 2 (pairBlock 1 (pairBlock 0 weight))))))))))))))

theorem histogram15_eq : histogram15 = pack 15 := by
  rw [← blocks_eq]
  simp only [histogram15,blocks]


/-! ## Decoding individual witnesses -/

open OMA.S_oeis_a069601

/-- Small signed coefficients at sparse decimal positions. An even
token advances by M places. An odd one supplies the rest of the gap
and the next nonzero signed coefficient, of magnitude at most
three, or four when M = 32. Large literal indices are also allowed. -/
def decode : ℕ → ℕ → ℕ → ℤ
  | 0, _, _ => 0
  | r+1, M, v =>
    if v = 0 then 0 else
    if v % 2 = 0 then 10^M * decode r M (v/2) else
    let a := v/(2*M)
    let R := if M = 32 then 4 else 3
    let x := a%(2*R)
    let c := (↑x : ℤ) - (↑(if x < R then R else R-1) : ℤ)
    10^(v/2%M) * (c + decode r M (a/(2*R)))

def toIndex (M n v : ℕ) : ℕ :=
  if M = 0 ∨ 10^80 ≤ v then v else
  let e := ((if n < 10 then n else if n < 100 then 2*n-9 else
    if n < 1000 then 3*n-108 else 4*n-1107)-1)/2
  let S := (↑(v%19) : ℤ) - 9 + decode 64 M (v/190) +
    ((↑(v/19%10):ℤ)+3)*10^e
  2*S.toNat/3

def quick (n k : ℕ) : Bool :=
  let f := freq 4 (n+1)
  let m := tally f
  let t := k*(k+1)/2
  decide (m ≤ 32768) && decide (10^(m-1) ≤ t) && decide (t < 10^m) &&
    (histogram15 t + m == tally (fun d => f d * weight d) + 32768)

def quick_batch (M n : ℕ) (l : List ℕ) : Bool :=
  (l.zip (List.range' n l.length)).all fun p => quick p.2 (toIndex M p.2 p.1)

theorem fast_ok (M n m : ℕ) (l : List ℕ)
    (h : m = n+l.length ∧ m ≤ 65536 ∧ quick_batch M n l = true) :
    ∀ i, n ≤ i → i < m → (Nat.digits 10 (a i) : Multiset ℕ) = targetDigits i := by
  obtain ⟨rfl,hm,h⟩ := h
  intro i hi hi'
  have hs : i ∈ (l.zip (List.range' n l.length)).map Prod.snd := by
    rw [List.map_snd_zip, List.mem_range']
    · exact ⟨i-n, by omega, by simp; omega⟩
    · simp
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hs
  have hd := List.all_eq_true.mp h p hp
  apply fitsIndex_ok _ (toIndex M p.2 p.1) (by omega)
  simpa only [quick,histogram15_eq,fitsIndex,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,and_assoc] using hd


/-! ## Choosing the required residue and parity -/

open OMA.S_oeis_a069601 Finset

theorem digit_cases (n : ℕ) :
    let y := fun d => ((targetDigits n).count d : ℤ)
    (((List.range 10).map y).sum % 2 = 0 ∨ ((List.range 10).map y).sum % 2 = 1) ∧
    (((List.range 10).map fun i => y i * i).sum % 3 = 0 ∨
     ((List.range 10).map fun i => y i * i).sum % 9 = 1) := by
  intro y
  have he : ((List.range 10).map fun i => y i * i).sum =
      (↑(∑ d ∈ range 10, (targetDigits n).count d * d) : ℤ) := by
    rw [range_ten]
    norm_num [sum_range_succ, y]
  have h := target_residue n
  rw [he]
  omega

theorem odd_count (n : ℕ) (hl : 1000 ≤ n+1) (hu : n+1 ≤ 10000) :
    ((List.range 10).map fun d => ((targetDigits n).count d : ℤ)).sum % 2 = 1 := by
  have he : ((List.range 10).map fun d => ((targetDigits n).count d : ℤ)).sum =
      (↑(targetDigits n).card : ℤ) := by
    rw [← freq_length n (by omega), tally, Nat.cast_list_sum, List.map_map]
    apply congrArg
    apply List.map_congr_left
    intro d hd
    simp only [Function.comp_apply, target_freq n d (by omega) (List.mem_range.mp hd)]
  rw [he]
  clear he
  have hn : 999 ≤ n := by omega
  clear hl
  induction n, hn using Nat.le_induction with
  | base =>
    rw [← freq_length 999 (by decide)]
    decide +kernel
  | succ n hn ih =>
    have h := ih (by omega)
    have he : (targetDigits (n+1)).card =
        (targetDigits n).card + (Nat.digits 10 (n+1)).length := by
      simp only [targetDigits, Multiset.coe_card,List.length_flatMap,Finset.sum_map_toList]
      have eq : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
        ext i; simp only [mem_Icc,mem_insert]; omega
      rw [eq, sum_insert (by simp), add_comm]
    have hu' : (Nat.digits 10 (n+1)).length ≤ 4 :=
      (Nat.digits_length_le_iff (by decide) _).mpr (by norm_num; omega)
    have hl' : ¬ (Nat.digits 10 (n+1)).length ≤ 3 := by
      rw [Nat.digits_length_le_iff (by decide)]
      norm_num; omega
    rw [he]; omega


/-! ## Covering all sufficiently large inputs -/

open OMA.S_oeis_a069601

def residue (r : ℕ) : ℤ := if r = 3 then 0 else 1

noncomputable def digitSum (n : ℕ) : ℤ :=
  ((List.range 10).map fun i => ((targetDigits n).count i : ℤ) * i).sum

structure Piece (r : ℕ) where
  z : Region
  valid : ∀ n, 5000 ≤ n+1 → z.contains (n+1) → digitSum n % r = residue r →
    (Nat.digits 10 (a n) : Multiset ℕ) = targetDigits n

def both (z : Region) (T : Table) (E F : EndData)
    (h : inspect z T (T.states E) (residue T.r) [(0,E),(1,F)] = true) : Piece T.r := by
  have hr := pair_ok z T E F _ (inspect_ok z T _ _ _ h)
  refine ⟨z,fun n _ hn hd => ?_⟩
  rcases (digit_cases n).1 with hp|hp
  · exact hr.1 n hn hp hd
  · exact hr.2 n hn hp hd

def oddOnly (lo hi : ℕ) (T : Table) (F : EndData)
    (h : inspect ⟨lo,hi,2,2⟩ T (T.states F) (residue T.r) [(1,F)] = true) : Piece T.r := by
  have hh := inspect_ok _ _ _ _ _ h
  have hr := single_ok _ T F _ hh
  have hm : hi ≤ 100 := hh.2.1
  refine ⟨⟨lo,hi,2,2⟩,fun n hl hn hd => hr n hn (odd_count n (by omega) ?_) hd⟩
  obtain ⟨k,h1,h2,_,h4⟩ := hn
  change 2 ≤ k at h1
  change 2 = (100:ℕ) ∨ k ≤ 2 at h2
  change n+1 ≤ hi * 10^k at h4
  obtain rfl : k = 2 := by omega
  norm_num at h4; omega

def linked (cap : ℕ) (L : List Region) : Prop :=
  3 ≤ cap ∧ ∀ k ∈ List.range' 2 (cap-1),
    let low := if k = 2 then 50 else 10
    let K := L.filter (fun z => decide (z.first ≤ k ∧ (z.last = 100 ∨ k < cap ∧ k ≤ z.last)))
    ∀ j ∈ List.range' low (100-low), ∃ z ∈ K, z.lo ≤ j ∧ j < z.hi

instance (cap : ℕ) (L : List Region) : Decidable (linked cap L) := by
  unfold linked; dsimp only; infer_instance

theorem decade (N : ℕ) (hN : 5000 ≤ N) :
    ∃ k j : ℕ, 2 ≤ k ∧ (if k = 2 then 50 else 10) ≤ j ∧ j < 100 ∧
      j*10^k ≤ N ∧ N ≤ (j+1)*10^k := by
  let m := Nat.log 10 N
  have he : 10^m ≤ N := Nat.pow_log_le_self 10 (by omega)
  have hu : N < 10^(m+1) := Nat.lt_pow_succ_log_self (by decide) N
  have hm : 3 ≤ m := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by norm_num; omega)
  let k := m-1
  let B := 10^k
  have hp : 0 < B := by dsimp [B]; positivity
  have low : (if k = 2 then 50 else 10)*B ≤ N := by
    by_cases e : k = 2
    · simp [B,e]; omega
    rw [if_neg e, mul_comm]
    dsimp only [B]
    rw [← pow_succ,show k+1=m by dsimp [k]; omega]
    exact he
  have top : N < 100*B := by
    dsimp only [B]
    rw [show (100:ℕ) = 10^2 by decide, mul_comm, ← pow_add,
      show k+2=m+1 by dsimp [k]; omega]
    exact hu
  exact ⟨k,N/B,by dsimp [k]; omega,(Nat.le_div_iff_mul_le hp).mpr low,
    (Nat.div_lt_iff_lt_mul hp).mpr top,Nat.div_mul_le_self _ _,
    le_of_lt ((Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _))⟩


open OMA.S_oeis_a069601

theorem find_region (cap : ℕ) (L : List Region) (h : linked cap L)
    (N : ℕ) (hN : 5000 ≤ N) : ∃ z ∈ L, z.contains N := by
  obtain ⟨k,j,hk,hj,hj',hl,hu⟩ := decade N hN
  obtain ⟨hc,H⟩ := h
  let t := min k cap
  have ht : 2 ≤ t ∧ t ≤ cap ∧ t ≤ k := by dsimp [t]; omega
  have ht' : t ∈ List.range' 2 (cap-1) :=
    List.mem_range'.mpr ⟨t-2,by omega,by simp; omega⟩
  let low := if t = 2 then 50 else 10
  have hlow : low ≤ j := by
    dsimp [low,t]
    split_ifs at * <;> omega
  have hjl : j ∈ List.range' low (100-low) :=
    List.mem_range'.mpr ⟨j-low,by omega,by simp; omega⟩
  obtain ⟨z,hz,hz1,hz2⟩ := H t ht' j hjl
  obtain ⟨hm,hb⟩ := List.mem_filter.mp hz
  simp only [decide_eq_true_eq] at hb
  refine ⟨z,hm,k,hb.1.trans ht.2.2,?_,?_,?_⟩
  · dsimp [t] at hb; omega
  · exact le_trans (Nat.mul_le_mul_right _ hz1) hl
  · exact le_trans hu (Nat.mul_le_mul_right _ hz2)

theorem via_pieces (r cap : ℕ) (L : List (Piece r)) (h : linked cap (L.map Piece.z))
    (n : ℕ) (hn : 5000 ≤ n+1) (hr : digitSum n % r = residue r) :
    (Nat.digits 10 (a n) : Multiset ℕ) = targetDigits n := by
  obtain ⟨z,hz,hc⟩ := find_region cap _ h (n+1) hn
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp hz
  exact p.valid n hn hc hr

theorem complete_above (cap : ℕ) (L : List (Piece 3)) (M : List (Piece 9))
    (h : linked cap (L.map Piece.z)) (g : linked cap (M.map Piece.z))
    (n : ℕ) (hn : 5000 ≤ n+1) :
    (Nat.digits 10 (a n) : Multiset ℕ) = targetDigits n := by
  rcases (digit_cases n).2 with a|b
  · exact via_pieces 3 cap L h n hn a
  · exact via_pieces 9 cap M g n hn b

end DecimalTriangles

/-! ## Individual witnesses below 630 -/

namespace DecimalTriangles
open OMA.S_oeis_a069601

theorem join_ranges (l m r : ℕ)
    (hl : ∀ i, l ≤ i → i < m → (Nat.digits 10 (a i) : Multiset ℕ) = targetDigits i)
    (hr : ∀ i, m ≤ i → i < r → (Nat.digits 10 (a i) : Multiset ℕ) = targetDigits i) :
    ∀ i, l ≤ i → i < r → (Nat.digits 10 (a i) : Multiset ℕ) = targetDigits i := by
  intro i hi hi'
  rcases lt_or_ge i m with h|h
  · exact hl i hi h
  · exact hr i h hi'

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 21000 in
theorem batch1 : ∀ i, 1 ≤ i → i < 4 →
    (Nat.digits 10 (a i) : Multiset ℕ) = targetDigits i :=
  fast_ok 0 1 4 [1,6,21] (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 21000 in
theorem batch5 : ∀ i, 5 ≤ i → i < 90 →
    (Nat.digits 10 (a i) : Multiset ℕ) = targetDigits i :=
  fast_ok 0 5 90 [221,686,2221,5265,17532,144427,
  1426281,14220750,149070808,1490724867,14907129401,149071239289,
  1490712000831,14907119881598,149071198516612,1490711985071489,14907790722405153,149071869325678825,
  1491382722255549078,20553447940484893166,149807290958158740481,1562768135150644269855,15569984657745885008484,155634907531840176897622,
  1491456484193300975444883,20596660511943348589938395,205583127329614339735624633,1498874325693265800307777098,15704216766341657462642166290,257379995777147106208248269296,
  2055875546968353448012347199892,15692170807962308954820510933066,162616863289833710359542610909072,2577336656795620568241596517611895,24988481871939412843228105278846866,210875855954693500473975047017634554,
  2499325202187227660381826223751690153,15628252060511004767617035700405746365,286779466950244934770711558869128685679,2205195280351435140506186737457609489943,24988854480877046935395884767570533133713,216390120492194118161146572986372778669544,
  2112927975162638308387718575436346284338800,20603064007284519093650353845502540203985043,206015684511851738483877437786482336880047900,2108147637814351043674916745584271071040103043,15056780228351107410761809395741039452612818092,329001894290455757346072171322132468225995892081,
  2868558221202227027007510630197941167884202386369,17500926342531193769941258628933787156126432436349,168787039937451430693120523075371133180247080587513,2502964016982438420297505706679413291675976319626740,21970044252638842716852086891500083784215284355257063,155661319686841633903638767197805512638540266672266045,
  2543401400582079672112670434879391893759323340270736715,25749312698999766958118649438103520008113496979885858430,212350301884524954471475493698304745349413325287269055478,2661635407840651007908764795785008722585113460747213356304,26323423544118704220228542089829130218158148881522122092253,149747418377381936163431276459285540582308655165725293297745,
  1582732791246553551454314207955888513823024829916277156815904,21513370082552443002091890942683973999011410011574678829302574,230843341474869673807808563479845461181805801608543041738841281,2953688055070181626144604388231983663336716893485514382238791079,35338763743692623819709996167410119776691202541357493387699304995,301035753479692715930027360086004403293311088780764023061910949739,
  1504874367936820601186043077251303041933998865502198602595798610010,36372083914600259464813586265133595167196487297049073372541526964288,294096353647988082383059153617947120012987892956505269255871029591068,2197509778519512132119070755212226736544736512073207187645866200479717,30169906371565807948187721210059012210209857763228075917923586222370665,255199430020179950109640261423203218536406872072353848324637244192443028,
  3537619746567638559724746812338157893802970144345380918555277592995876669,18518502231294259436590470820539718302325944166420093799566326901150696556,297067243645852834836954818990884973904984777056655321138720423228635229256,1656771991419560678627715149386212722772845275322477112710584181175341906813,16860993526786808862288495136973933452526885469295758962078231662607965112945,155966174807946330825462953394350740353033333131814190927185615600956612248042,
  4184390606483040588115976726133453423908143210685992977012047332777508353456802,16208255015526893187612208619372601582515121963562317070040126834694199251980406,261772669019381705878047516957394717867516186801624704199955404521159318694623145,1879118204704343831206418418297057081358545377456944545559396079462439883386947591,30762827773897140633836823078957589202984680548494324196836021559138993618800620947,169556046029879787508918601843821583289019702873379737740452037254305277125835563546,
  2872688031531981122812609193765353441771027727577082229913607834126645727072189449323] (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 21000 in
theorem batch90 : ∀ i, 90 ≤ i → i < 166 →
    (Nat.digits 10 (a i) : Multiset ℕ) = targetDigits i :=
  fast_ok 16 90 166 [30172127246472140102832788149553694813794299981208954391220728879347159653519758802409,98493939040595792014991587620518,1983259092366082269551132020343109032641607912546426294539134846127615437130455743838087,25752042528122511153385439440016727794369510453261021676082390940284795938804221092710447,155485779142710572764210305923056,4410865885769764173064486117648377869492151837287584827779353915340667581222106902868799235,
  17604416762360230101111727553254342890729600909225715691141378770320175381675663991547515807,143717169496802379334779316716596,2970715447774723957055776310761404703421902423744135458279034527676457188525651601204606890142,43048480292230142381613820218102374179841188098722901988835725144813487752917092513591141516249,49576103524793308032856119522652,18864564052727081203962240324890755874200713475912775998574988944508656181376756458533206174275381,
  1277694893950810280001783367041008515593551902039016408793400944441598929730270884170090340576461657,159321722951242912256093778534156,991279336913198168318636565741959359665033679844793178391010251234872839144645717670691861250413066837,26936382533171732094893288345281864325428549456791277728871929427237785310499547538721230285689584121081,44757131996597996906106204433356,37930246103322436229725473864272009917489372252667771607353549719612256521980598541476541944059853432826730,
  448582566160884503878036380020933535238872315436361493786579515068948834942648557663011000885746724857124039,539807632505170704332690738127503,257076664435902621163462568786394,28907251035624613900482105076809264724599376272120992715022911915009431705689009304716527546126524778009371122623,170896380148516629915427467549797,224442015304533646466230052007917,
  478363171040458535655881981782842082861779342317974653604144002814862585532131036745119580671767873368665623357966262,193710151699895213135640644163521,460041715121685492747128402865901940695800290109598204937979870692453597278446556556156064836047951405048454754629494790,34904099477327567326529000336554406982720596668952797437680908448201421174086210880063327681100450446927319838293535022792,1158655958551554790197397667631433197079142633747049327678037550915925845228940539111903917501793845217185572679668307396963,75530432384385539023367339597,
  466988357099090446771936089694,553477539404616208494187142869178,471424631169573323447824248283413132416592855866155246279020182480006679173644071266870674779971774418340963625525031051878433594,40293203188903553568993654760194509837319730071324382221081971873421241319100672131004014955924309877041348348971678968723957257060,10293494315758107772575569729,25376614871341338468295851339928871324559787026927765023962187534429791068903383614019555518150288853523123465575076783808385466955359,
  460533084857365200087283129810639194101054648819327442185526810327090531799659289861816113723208976459037747914621074471696374616926585,28675922453208645860331555508707987097436095907293753330910949740379849139847429488232406736115391975757792657069432844383974404087586460,532396681434268743342366343247758086652767438465563412724985442991511481037928376185632228130175433547290442879121202163265955639860279204,32359054103493727398929410005472844835368416808671649643802832154351023230589722326373721842076341215634266394252590488420338156084392887153,895780299090922428964114411571296348376421811383222665679765193343987526106849875831803522560328065037647653695776278428460163721408589053557,16888526885499819940371590392099169145181871098440280400576423816724846595886681193983932500308783529571945767221544139435473758683164479352504,
  492298956958292605203025770092483731958522504083234137113640991119101906469836623401826540937301249351659926121308945206391146376681472991551040,26577137239559535043964491696415136827536086740785707503478335081758166511523509580450953149005297331501960487759129501699821739525532689266814235,910896218485180816177649641538834,14705057550184100847750505374114825279400420349584410061516843688127855532147962364326652405648332408389353467532746628788741503541401105413332381116,531817857651736551597322473642567266695449350532590637491585001772446647491404894452290530964955954605737432074086663867137220356636741172893421328182,28992848522044578906871032082992870370103797605371465095312397545407744463585819246573662788502268568734587167187187937427194638320157097849246955696923,
  472222771815616389027532465346013695230823109417559244716911501903748591532136497545368367397037219769232860692775575060764559161591962248596636089021248,16921993239580842987131075454394713568894217826213126525266788790933320496280286698367005363188730651395280396846301207228633125760616533470396699235649350,451506487479677995484628619450638843193538591500017233969641996387977800639829267757088601611202251310068846041672778054644023579400821846485730200513251112,1154707369078017950758763611060036,715069007975025758044251582650451,16571754108187661081692916268746093527462921739216643836839330431837768653439675012898254556131330661936243252712888241337250309432069494608947899189300529711618,
  487071188188095586601441876832266947173355366849471513906888992565979849959520990606816847677085492924026964373654218247172185197977687249202583579229408651845385,14909007823741199453211705863762538951500965703423439725810829940688464997501777079198986448787899602122076649159877504982443982512095665219002654209580050148302892,472258645691350359509519304541181920708750408242593863388168924254092604441824747843406655718281892935605521441197456295516815101692824778086459090375316206496642812,27903858428985810008788176054625899096995104444871273889036461521324419755043981977451065555428368308234017457494847053992237719836862943811275387635415051973477487874,178799044723563017499134477728043,14908261044228150629627879478336542487024305023877938014961100717320269997066046649717136662033074794038828305895171727286843436940993305233475931699988097018387238864958,
  20668192273308004440492102368156,14220487763816775009820595540815707184265555740325077896364399946514747396607788612078567246296842378810598095065373453157511018685040023606601009411775630687040386240629218,1276022087697868270572985208585144549238562862124646380174785660898543572100936304059168508540078289187454610727085463744675337276514476916870087043991990420301137050928613308,25732530812650906885888131479335302725435451723593480943383482268531052679348207504797161490803356650958633571459133775722461918195951987969767482852048757558128450391195224782,1197598641559863419871526416222119461420130685652233248453587962437844822076571897773207629030588406716767756931463404124615735302201188008882667025990839292420619918010108107759,14243252621162907634329024400131770473836226771535147474049340843199123004269200929931415729709096624115226388165091677960440240151918228714394520521756916396698907578876767244647,
  549857458314631104490135002197370207972332630858957041832157565202384077813205107577704336931208571798613934621051755161480378425140843343981256589099903823739782014575930869137007,1987423445862234288166533721594580,475691415985576328304066396648951498080594544480564239208343957091903933805015797526206846957232969005959504278483167160662931000853221165779154046409686828464028898590667039831791070,17556511966397321675528750661131788410407408452612380628523665902282784718234564957493825243533456180471221479602460620033780250066166608166189363531717290231649474742966967323786253215,531266997249244424268839959762452337041768374029721999396549226655491994685898772945480765928108824576389182971133825057247161754048358501336439338421708621780321302834586779696719219697,15564006625809154876441319000323791049917410892340974180352946288808726796864335986534891540992457335827908912825830117475703822838857389205694818044678910894581473614028921807192004689247,
  471368604435049598714725991596143860976501845107771675981280821057362241283067064758151766307648520525995008247566970827852825993230951481815403482098051214619351439412159086793613835592016,34735929318540233395728987311989430301381650218403377784458593953402727642895252997701954700918596606315871627854099778525109064609526843225222194539146633431796686758781617668162597403423163,471427184566972409254134688858621523253811824421359204709063785474254940171546767000451932365488831042292238475075533823257538759437938193733632836688730187265016210316315648796541813928212002,16811969629476119425020154761510341051823761749353155889370429365324262808363227317624252381455225258671974141036716859429491940755172598123844537013623718666095724540243448912778005251994763954] (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 21000 in
theorem batch166 : ∀ i, 166 ≤ i → i < 242 →
    (Nat.digits 10 (a i) : Multiset ℕ) = targetDigits i :=
  fast_ok 16 166 242 [479816864472586271789409679813207427156462595217247343235887520704708318037412365913776375985202252309693045825063771408289869214412667436773381324413255652579600743578084895758502718797038858933,14921740254552613753005660323170822471051338970027530393197458652178587300212268950529532986939897773216619051729494523419157805659316188796887940610188720510275325611983999676854265356504661906058,484999305692585780883301635184703702598813973223876816438137806181917001986117674521848065424656524476539835398796718532887023834997664940537012370476788498664435166061015347644724372250076514208985,6913268612309905641360098463486288,649977207649183974231872099968556807932676322881038229179567874485532211996403074420181964094229009329393222699972953018564116814534430057616911193825311912366100854636457783263003166483786921711230978,15330521381343585035998006271808368825397446353218700174191786578839360392563875807157519325156076828053836794484942035732791129529575807107404019383578272281005321057512590741775176336689474126440124492,
  472048972271121762155554183910580928224464654798430183077577417049341615550700631458087247748213160760413395309901863288063060254903658598269692800111621242099684208943465964229957026453558313539574251987,14954360645795877107843971149989396224663208592168383180185030168867719030833674111945111849817810331675348522872642095209691785410086963839022967603505427561143566802031552162274838350629645991142709658295,568615415773809628979124212611622877133762362426984032607833286623188420397687287337841336676354729935166347454676681394675712640469882595412900834564242914784328099064636965855848092724391578609903496277786,15077865468320198902672777566655016,1209829917574479021166496835547302808644678272178008808799443276924147320423936500018468235766440415141503721395960316556616653625364153568157145833927734042215801995603885950639640749335262909768484235080142923,15027582064694320951865039638444150757506703362548510326402292505973296319775447126138075616249504693042656188224910050368913996482274136089369362101823469794231140136821426563665611697463193051523403117345076448,
  484923522047803303327012537723678469595984380982303567435839779603873375957218665573783333633374870814726337032210073897265884016967832739423539718634312133571374162981032298405383213881411809214166417699633480785,33500558395770569947351005702281843704806917760032000197903931777753958522650788504309948866540975814562144826148594446109594535448780208832153729950708574313327022782579223129424076625225640010956483123558543599718,449913572391721509665840676426113151233684805948942291684737455464511429051992222763555843970649494908763441166429700300641713372830815641968956669942822467018836006780667456462781231948162428864546917178792680677180,5589060731644906646388054510775454,953091088103494048887986039005515115546139086145459104058369187495442932600694194016039243658809747805329623876657647140291774789726295634188376733585105226541564942391979792743719219683473111150530993169721159814830693,22983566142422784248057611032274109467574892369218870678937428946496497598951776009288224451170600616104245973847758432399704565686902240804300464186277921774240431741044737497317642810399860021255442805412602611276300712,
  601851163930969683093806426226445674293096997301244566233641607566946800308685480743633396163183581178343586011064289762381731746401630446333237914216349105894034195134613857670094279960105830062201741452654776470140017266,18117787846407476140066319491042319814249381599121378039977353790504448452683806704668947885479188068958783172836205029480714513385315930652908854573626501747660995405117951491865385668049573449912832365581821246746624654778,801391268052392892710516286169508856958467523537974352454882183219984081803147123396525825091633558643421526642510418152363503801786397075032840750387729721203431388973077049448262892440704100182805749742804037459518966058705,37876417760160993374635559052778276633144467879777435793252368102294500743916775113227161918889923529382579289996959519048345622163641459533692913528585558621350179991298055867938565385119399162560552738511188171954257202045431,736357809914108904620122886967686996441643114167463149763483364949570621426777839322231351880760186489748417495534872027444224202845189360232713744419293073441554506832334461084980217710228926725739854940844254864728216341094443,32022435301460479681567569941395315121676780617249179426720848907318515689096234141197584398826090418042521415228731284464464460164693765972150239888029451201059368440989820202102815735362886868358141428536054663522634040984288356,
  658257035190830592060447502363945429125993436880343629302713834800539844700717769147431220368837581995427191737599681402023088023088942160470096272614873294898331290437823402694875926024554016400719176885715067747129105885863055123,15627648513862757796543999581789313221087139747769558661306122702967360375824289334701246054371069979643534775251728858690140365193576048746382998508077908189822294433422829377469630973002635992086450566107140048537756066893035212140,460683018595462256307705971856724814799656512985702700764431310756862507738819983342480889824569983636900959383989702842935732368597556330054868111444650853862506430977773803948920090026738729400815791105335723791371327190431141989805,9645527873005176055554091147629060,492207540660943371161560916299475530095062470779519554509913729834966100486699657881361725133542752801583116926238227940116430499607925812095609671020219513149686924344380860729235310197940099760990981948081860161046641652941703205668656,35586827993545913507388767408122613110413396710465148386556654793679321629229539650796411431187246889402821608945958020940313934683632337065335479673437505956328739295761331581401456955019803494354686294226360133686185554667978370083629347,
  575693694825852913099335773814782820005436258170958105805676792145278407432023536043578463594625180637758418473619222006347759456542732935783720144946003882097657120286265971404521242622418140191315509234526240905661431522785510533027560555,17951443140823701423098783751817605701757235553041555155262118585887450998040803886301424277241951083043641573857953782482037247263660186755662118428700056744206314733128282106846872420260681755199873165380384508075243907937354874477142592692,492871953172247232860857452360132348058804353231950937652218645220102071081591883092298371354469086155180204768727023429845292743082560427849530496598169613235198951743702939027897503213041427901087797215586996173512502432712026877853855675142,99523849082083093007149982867733762,663121379285408217250951061817645200657588808638229745517242359001046735516964668505722240588790087507112852455606345647864926929335062366295800910477801909827290963872546579242831269966048721409952796762011341695673053272892475474725080065535638,15125273988336342139464112238056703626612184833480475025938033556657269517053530397138591032447298698746233077922017219309728738442878316502685833332610423092016884151351935936637176745678863845620794732862754011109063139431712085830600864944030950,
  42292900180685964882664137857362252,15338982431140675313904805159186497498197649429343895998293649191956327714607323210174278797489973221758338488205092922914852149219837712364301138176065528480226618010162256349064212220864267935691204945386078083300068597114638432756813243899230615730,662285711628057271507227404162755993162838330489970828827256771802771753813814739960304207763351235166140668118128630679309491294029819873000896564745928927372401555085418006052077386390328653492870865003754782401827477735541197167046359813006223163126,45247968323288686174536560493881747,545923277968141082657046922786060067675955376681262235812538530685867809881347060476291266743929434226345356967396126791176956002236648284229045991527537845174937182683071859909889496611122416842129483079533590283580117796651884257547135748773582362165379,14914339624109490629560181659158834922762970126529134492432765783798874434871722505808777382605045729016108808661773684292937645334321986271187386336780432172311652694248984152393121043274936456316554235744277519029428346725069426871752138209493374396854598,
  24262141267026035527464658474099218,15018063264723683478508370087339212431224922574830018168724720785761623536416876241318563558388263725393847506330781695009113137918684904771577545760663135181222743469845802500830358537220518247751502618703416069888708964258204066348899266355618621770636831969,789545484582264176362346795202159327378094066722523527315026352089564530542238658218660072812892850162924101730415281845191265830346379498739049617617479721334071694896109294967112115216321731390862112327414122484929852338855182559191872210710745379910810136717,13473230124332475853410639172742813,471405500693214636808269896656917330397624499114805084382264110399789870868170711625353770399579702998798245884453296573462165295124606831971573521837566660318636392261718651708456814112529310107955431671288083328277976484922165714403885330841185039710761135823120,15414742460461489538311602442095912118333701233421685331665131014246243593589210195712735658711104097374272670641169214920898538219008078496279149147292861745786651771806072954211151254372897964846749364348038650537930701122998150685225909692091045687845955109240461,
  651017579096158372103326099184231490042617655076207189633467477428207831313009280989806808427910278883363062634022436413122390128020466743638013279325592831467081045353535404896027641705839706640368394945236851746092600458015985415995362856668583036176769096057720483,11541841718723362608307183282096801,471443977175636662951169713267564173899751051499447184076454860544815228541111518208536932404855024654986461711527981042509544521706098654569897561892865147130259423032832925247153367058918652733236653766658860817786079934450283025816899791206345788509230485353377453025,15176405707919145649866209619208043080900417704238841030584669290737962508782577057292515591753857614887166329772307477924915765827987619397567494621352468078256645980749445081773800415387777972631320687870385861332488618375400248074952504258480668606182467843134714017489,486175505555785916147439634638147567953620509124503647649581396920597110074722680371263386093711290266641880373032974941319684588603269022476913419894089800343569597422474275436394666346694964666292991936803198678822534129645986076726400676190433489725460598078023294908917,14967772126206238543527038495868870716806790816283385402392593483539292689688686258046577290687800815539410786211338530895039080044368469178825059694934764206601416366554331356487017750876491645179581823251992340367194170072178665159682796026749200900476493932390601733111656,
  194818542960770145253793073101832271,27828622361455546228130016914971152294404278389545946545425084486667432170918718504264555673437712225985026999388249508828034494031409796767612186517354629633641420625560942579532761903556106294994759167116528630715347628601079461463750958016408463631949033046037459747898734649,471404527170268279597207746157082983675394091125525682192746218432879851342148004495958992938205592622489789669771415237313222610967451960946699772031437988551267039056723082766494102600130549569740826113282272236049130208534334347284311673900608631842440894818326326941571050580,29837932733941911388220422415164724858975862838312826648684928005584672399232853066973869992157722627014953629745630041886889786944609381422266128944058879142844404645587089937752517625838385675646261728766108519638545893480823166785830442477065754298082722129684937653210514507327,471406198752570735998116799880742142705332061054060531247621000575107885586131176053607569307653048390423317155559106682578127026860490877020337165902963546205273211480217345580696128464894878200483318705324567525936567231491982804495401145871567929836197157757424346182918629485194,32301746403905475561640999770489981955661514030280727851225061790348358219086700929936740462693614316059880830129640459343368356449463778798604221576770822813261051399588133532195113084344218095454527505639604672541218533933710371488618768186296632806434816860266812151583208104385996,
  74571287150636508617523960281851,20209963961001600268391201804116952733413284559129191995921580505468583586222346656455299979559117056175457815538363425408694434068723561539922690794725936373566952705459407151403082961580244369150327273030884819249381573401561085689696978068422423155323739047688045881498370797317271566,783738680878037318279636952181496,422935011011616462796788373536848,449694167454217985682131680735553683334507572764299013968298370064962533652231000246539006437044998706388188795395931148789343684480828964327703197115273952056682159916637086393616122361372227082344647659279982193946196527174221314147586079047691906611959844527201150494514621317799564076424,3336490841995846391302442695639530,
  1455951692112681077504349500765053,21242462715569134842498847134104908954287259901710388842839524967873151786738756465078290213068938575798978204077732747067639378925428647022308132493963082631272503508833329835605546774338174928400988650304611332124907605786286003223995277940106295727776643793552054643520040630683313767937612883,1011040181409375154647121402778367801707921210164426835420070604141869167016510823028269267617502181509268496088899310268639647785635696147873121147649425216225883502403257301673352808326533076121154321980165922986248197908419467054817391820293663389893970069347157288016931670120355685910396507315,3393179196538323876296561919931500,1655959970110908600694046265992142,19849772605325343233751780513237683025137576287576689840111456058255403034699450774759343727685251122770596911671984756508952625309435339453727135526023419037146829383338302559184785393193638098913564336597836377156509643235901202816549058600503735361840385228512136044062211987997722207573715567293340,
  73383189712400585069878759991517362,24978836131898625801162167296101793170907350958170168750476312343570747524624897299412686750908315127681870395851079819123041352383664639933344096422863768874975526469878299671581573815198864415574551299749885101804976018105989967253545913213292472900683557826053920055275530889514113266043417694031463090,449804226774741009371931457822237985579107050379605968806243128748413773707947365238291980000144704220390908681380423846763501652179742999755176086832632260314902183123294749287329341813075509871606922302725097847458504936142983425330080070766100946806451743648952234307483133678145826408900646978463168963,758382117696052279592910100862876] (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 21000 in
theorem batch242 : ∀ i, 242 ≤ i → i < 318 →
    (Nat.digits 10 (a i) : Multiset ℕ) = targetDigits i :=
  fast_ok 32 242 318 [348747947350424082598180894430280099422,461550138459575413481867180384143916,145871528944699367831684302194479674683,372339664710071502977028583232880980,1023201716952743577203821351561262432,823776181471263428951763352880477977,
  472887126302300835392214979799867837237950237502825138489406493728760277049413211446575130109624305123119804435784255695282775169894985087695876209842500134408724893798073281558413068901452439932929396341043304603775748819236982302034608385996159648525353499513983619988022812672005286728514359380795295969371029500781,437056408721958844693881790857125877895,1078881862265995738820399616178689902585,14149312647246318602472943623382860302829868550865805852142151355432998274839280524271172683685156207759369643003785131624429807197633285046376106959108136026807461902115877535349226480825904851222351486086411062779027014613948241110600465035018948417262693982698802063976666342522824157104794505234742181760728229076625732,36456460708604756130740989570919356883,1239398942546399120332738970600287839,
  589594966263096803461365455612655317615473204180196706216585376861662438174259562436689567388254043596112219911724775031776345179513639845652999351113953234242693117853326333730936160704153149246502498883225558691534943206148466442562919467559996884062008559214625313382205936488998119132958036159078965235015107744585433037770,15563488847434826520846645247749785154455217324064823125398846724112486377560807441866012482954863168257306147602892082971010544931293211152194562101914628584938023539929652646205041861949991465722069008165994086837375781826576069704547019356983142483937942749566737673699398737251694898246325416984394109964377115187532946190233,112106617877023829177300749307152387347,14913840693523189240591163282494661160623382913065902406877203700428878417919838656565240641914387115683455186929240863698543032739078985397069889249010081352621013914692433894367132768612140185872390864717899665690931003981324296926261630749819520518934568855823092789078391251959572379129039929553963995713425373601811215030991289,452219474477013630654351696911222409735840038992624421475005326428610428812877146481842876729184745535147877148904152182440065244802817187278340091277007220452485256685949464319320064837590852419521128625063137698098087376881140500840092286526478826355926793863815643216043899127224922344873696074831720404237604507908038708991812145,311381405834695090155311868968035926633,
  788810853908774665791771269129199391781250672378849535486781927972389054558362012500641280302329019645613161687225309982234953509802554846838464822857731276754622486848474051471704911434166227957736953621034458687649881146054759344344933874551661147893140162309942156130087031645476276932803757011061972212442892248481673063204149149613,4524604789728298330098286633764660837,1619328896564312259756076261677592892170,2122994872164694648726459396951073698,603874344400870555194173807224651027672522564249995414139272662967672268384681760137568965100293809369423508464629131421593981742166415737827435122486369568640277102265698542326969517127424944944492028950937856958204371902702124410123659094833037559984974401192159258758084456282933126214027474205949369020340809716648164939055028619665282008,376351150280133318966450864617953393577,
  551572517705906290586923071198499303306900205116387779925094476652738366454582720556854874993291415014068637910545918620067401959668639679481509579133299248034990668228650996642371244874627692797714261190872067003051613982695650296180463458658914215991099113430062607971081527021654345664638977924743353523906528544338568008968855053115871991726,4953054949625454443525992118208919796,131759600080889557149145624400522565078,2030474445643991200045520760875630167,494373568798001602490018951401212255291194494821860554148932172467121884696407819976545374282981945652328892012111425570064988673449381683666117200729266041611657336471035175600614676369533382146904652825721318805540803700935111477691087833563144931297676329121855671368531972993473131178240712097326145030886727807824561589061145924134013109240674643,395417803982529735134757545523656300,
  954094715024091867818621221375947493,1595207568721862269843826217197210780,271796819853666988552652473159535188582,606993083034281334300251345761802556,171978370325917767789517411761227257417,1651702224755607368583486726838806438556,
  526916863055550856975196419114008096,1624201963345089410579178001350601126937,1871039825823794668249168750004749777529,8298071266387338443136782779388108156,453780132068481966960911237205861278,488834880723211520815527758512999095767,
  899405985293874345423820224278928043,3123370606433362801671818742332887576,3214786044176855269321568929458857323911,944729627157305478504511798237142411296,3008915624034313849282361576815941304,1284912953779005693442849495470366713655,
  144410420287096246933092189805961697111,1442348424308593489986877828202157418,1858319461284679165426545245890756890131,2706078363021228055400294922760021207,13422735817233256112521974085930168351,861333082115333411893296912517492039807,
  2124410020234137573761393768110191433,3133843438444463477867498442210898293,2423775690980840905699414617362002802116,4035834179761723086133268253614536807,3901098615245731540770429681977204271,2065915939984999397264850927169755403120,
  7940775555482215006120855115843890553,3008909952110981554271350286739722762,1524242440302011205771609536154381104396,422196822176889472153672520261919220,4803450160952927589878376697284387603,3040715622878147120745000179663258431531,
  5321349822484685151085140740644903236,5690215649702071577507691306122087407,1032126844692793849790999210721953720173,4247797352942803501456595314740089948,4548539690673559427257002504741971633,5141479500760761205076066519229636776,
  895993605001379406068556599572028772331,2208078287811399296051242987928929728,827238463501718586804011616630051312669,4129265954346974304538345824182762976120] (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 21000 in
theorem batch318 : ∀ i, 318 ≤ i → i < 394 →
    (Nat.digits 10 (a i) : Multiset ℕ) = targetDigits i :=
  fast_ok 32 318 394 [8060378946452102818271263003269973494,2837425716114054269803592579635115615338,900593434233034097215476952967241337,813744361258827821958689024229141198679,4758097430383462714319928887531332770163,8433358426353215142136430297814528716,
  9219631215147475206998624276854113597,19438738345537681529164697842959347995,4333042973313399286252269254460331213,10229979633513756789641137279130283027,1259546109044171665423109786346157858171,18960859346407248888964523404641775114,
  4062935470712466999906590947764620276,8389706109498544281919996640604536613647,1162399800556640060114923613513130553,5032259317353380428296900938448069517,5354893173957151890914004361344330906248,33964513141212157738707699944638385958,
  7492795443966245882672300548505316275,43577135819854591898915818672864116780,9541603117804583550329302040479448732,23745118690081637201312072825154029277,5132444315173752541762926685721164249589,14260898215778298648560288346198151136,
  16860456979519751720213091480913391249,7182442336724703744333143653072560854473,1443053333497449622638308953580689093,5757462624533985033871425683412111676,7565813389991369470399682229241654814814,9102529531613006730558689576485352959,
  2248158604290626349767325573830411384,17331861036989437835129996721755731802199,18824465672770827005735469991272338174,10547922918968491140442290554398284323,3436823414133352648611707085417778585848,7073965339280029810360472314483717480,
  13759340436271025254165418016649251496,6418053071679069000301918511246226161508,3089817904965357060389829007905810138676,35938056861213380222486519996084234807,3051719562094516928794490138411276882893,14336939204525581684513144724849236823428,
  10770237145761910544678849068006155893,11734577811782563282734428862516963772933,16242360342440053609210563902030557043,32398236081312133331438287865326573856,34544347285215613254154963396971082246327,25321727311650668646650367439540132427,
  31020883052806379987654644135638963812,16231917975212141821033877058432756895,34721254290547762965946063871217838694,7380208168498812688577078357680864853,24010853888772640203600221882513563,56604262368393994244610766683148259258,
  5574060100752546931406212766912772172,2941128294987781725818592208305518512114,16094901939409486539929360375790287602,23479947345788401210234457808686613087,16859563660002217821343830451835630041329,34201565594144922000309958770932111515,
  18563862897006226121737407017047495803,19292596014636607652907253994517179309117,2722559112860071238359619802764206543,20111491777787676279304573590053574080,25556345392792295078814497966420745109,8828028100764666240223537632476058058,
  32958776632647198395126007036096138053,28337254627409508367610137827679583407,16994696710026843516423274742392766818636,8693588162283922880898843403044778158577,2696406130589021660548726143590760507448,31479711701731261280202114748854772828,
  167253738264417845757233727496566439088,24713144161330236400741070399063969432950,52243844935796756930825584485618718931,23945487376049496132823379057146000618] (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 21000 in
theorem batch394 : ∀ i, 394 ≤ i → i < 470 →
    (Nat.digits 10 (a i) : Multiset ℕ) = targetDigits i :=
  fast_ok 32 394 470 [26732965867058647676035959976744243066057,50500534542578245593310546776363705308,14147444266955147382803095555285139773,212002331065653207435119845940384582790,100187170172581141985682384556856041397,72476242595032646922324012825921551507,
  50403970190971884526808890672834974931503,19405316899091591691920397476919048681847,69574324621566340826084426106339607744,2689714404957061446695384772562225600241,96319901290815829888495599115141175722,47990714227480644583344343208536765017,
  7617770937226764613764246518655927175216,217594216391311387878674480331382862599,52619106329468194559455117658291722490,20155630871587900846031584283913662903865,107273416270191436892961673975693211003,37967711285196162317117737008387975507007,
  38563065915850574988648363156735123249922,19874416793567263732772664927922356058008,30771358594156701828734301802436944352,19276104475993646455677211956028100872880,52207690143362343389507255149268440697,35219569297838319843304975781370476581,
  60410226623843474152414127261440047233755,35588254122272625780266430081338099902501,63530053129538940156927597223430761012,27955160372794529419934454107374512207,71632344277757222325802321891023957913,200347539355166158362744444124878378655,
  25985146259435065700289046340405250876528,133351303025754455467827361951340492287,103283218657759514924557858590749399402,75181507441099117456907836939938591582987,198876213252190413577879754108218604814,90442491306637077907604160799464181260,
  32980221943836821344274626277844922352647,73803095828210640313615063492871464877,42199304839345134327669241769011333441,57943769348438940652670796081254347122610,95328657194978197674960863616674968533,62532859941414956453613903925303161108,
  80248382010006673488727169442641064363663,285666969255990567009682299298288575136,84065447570100642500489235630892521902,83136978899699958250845988127386566666356,198658377338530007295425542614122862035,89348335179809625013522133001043336453,
  240003237132498924058882980146845222048379,282371544421412448193527099191245745717,526984950513298094136670057872580140663,109867736993716417599714043542092666862853,34545921514659294837907993272329210661573,91334172921422035860222193422166088561,
  54330875573200286275667912887300982363437,816255808712728865107163841090485004391,1142818136385677026539855148611823301843,186772450084884257488131136182943960277500,791709356030190030261754051528712100594,169106420061741021520784493761913709054050,
  93656960489156428622399143837990138404077,137793995553257970523978329129646997246,277868219628168694866020796968248289002702,206990207950259154699099570836729275631997,52901651999367225337406932908902860645,78479129550776407156929264821049014285,
  241544160250477928360347754064236755092144,231060751661527655028507654285622334959,74453631997643940680893475559860671707635,71263136414280068540993205149111586881783,92091717013277858652682255719440348672,1535795117349916561773066869635474177648,
  268482516487303047675244230077898055086567,809864627820159063857971940604851307009,241781159024635097866660474518502194795,234017599135414920242144820443751554551548] (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 21000 in
theorem batch470 : ∀ i, 470 ≤ i → i < 546 →
    (Nat.digits 10 (a i) : Multiset ℕ) = targetDigits i :=
  fast_ok 36 470 546 [3026222181202565926089821123431662125,15976345879551891814542023952494830030,2385601603583494701924179686560015743659,33236754149730957269188160041937247926,21115881317346090290570648097602475087,3218782214576999913516238360739920145593,
  20020291576559314129071951013076389365,32173344732086303469935355814520478520,5631291268844509554633106937435485642552,2614438317665021483628232775038331571970,12676603378304628889487388657491749005725,8845264874376121392420155592751319191131,
  5065901883980733710647057457477007963,19268783251659018191693564325458311728,1628872757185049107346983780203928484417,13252915079619487279769253135307201798630,43463033544575268834176101470325332425,9250555520357554058728350140314196461595,
  9232394140986586203162789078230682933,17076285807308351317823885014001040948330,8780730305621689810823869637731988221074,2980595425161195263717017296805197640,19947659582431256063534026096463595240254,3413852279012945634547166718494702550373,
  15327449659744772509628248850400881956236,43104700923460069270630949356463012895,9676585899029797591194673014686512838785,8862810567090652614699163080663300580048,125462729629155369710381753118711228485,17845567780862476360419505265388254149223,
  1440200582670087450688754507044583362,79512196840104163513648646002621248090,21698114581007245913001237928498456687,24177084236922155223130103138347459068,28870518448576125803063215095258983217785,32280925528045020940891016748829277953890,
  13225979897349327149511341836465652065,135842562607127220841315415106190450569,4321273975838057083248768881968476552992,47766248360617719694155330188384493441876,50905676416195350853612524627791923292401,373645668544732105067481837881835053892,
  17745496960797104405698707790336125291491,99112694462859886773437946415037827719,2203605896076994150998109747977421869371,100736938339719226054243929165477677628,37505077006573785256351517270916184576,38085856504326472926079575635695369167684,
  23390263981183972148089677466331173313266,47083083610859244700236469116350781956,5241915309479410421713841400439955875342,46519229401454051433592154775848881750478,20735543465414118563932398752213054598927,4575318893984576190389660430836266171516,
  13793219635116018286277144320747803541,22854563410145365383289046773008997058,2399642687529665994715869318630235402611,23013571455528700276486092053562456191,53316444076422323586637504346176139312,29869063814465410153047230663689462762750,
  92941939570225670983437360278652486265,25126349968759817994616591515659004562627,35657055994160202135902818761598480728004,71079715144229458421865728260752631987,60839846416913845616246449885468050564,1286759824361293694374909348306517441523,
  11282597322341074246059697853760433157015,103371306463855887244743063232035303001,177510748037462856702026423531743526045561,80335348108412281313561497088500913750,19699963521398188955441963091554281677,195276527414075489428369661717096506057060,
  94622612736102159259550442285509755072,2555595867660833732660705210666829657,8612681392647147187255179485290701917186,3752170392983532758913063283186378699106] (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 21000 in
theorem batch546 : ∀ i, 546 ≤ i → i < 622 →
    (Nat.digits 10 (a i) : Multiset ℕ) = targetDigits i :=
  fast_ok 40 546 622 [102440779943689203432936971746358903273,93375993965995843867376695157400826412619,483162909698700193783485814863353431341,15542837633296186681367044244741617898030,106631813291014801995667472848397194,635573082318396704140905795162226030946,
  61754965009891224486811703903363787859671,64575874308028046159914097875158896112,16130217483255754698967844707912503956,336332139421399566990052205909054102626,725793033716103477294435454824430612,71602693722014221139277844837691631739,
  338241068035275863876980127955898026,140991381991443073567634113218989754,1332010387888390945501867258526988076,76200451148963437724928076186855084878,475869747107687573603922067308227906827,10462579861516597641949113823755710217,
  158314157425199285094368447124199859291,472196327889249683471948072272540633,20122841446555045418123644553861595977165,563932924178396836480119230761808508,106662709314729409459535292398596234553,69238269269138672281342693636930038579567,
  884315919075564830113353075061228213,32290607928814078729230411954434794858,309344481662967558151015695759931901,1719334258143434474364013887921828550,547962789687293892840372787572699886,1247342184708827503275276660905712527242,
  463045321478352372466510100633383322,366140818813553664080660919258524114,55229444880697638145713876330703636,134220659998428801054287635536882799,3411974203498217496660704222604978771,164493650951306471408316681030931403341,
  309729823432359506867877577365680317592,144578551293562625829470082753813056,2456491850593406349873982093314944182,798899600379884640017993155429092079,209011583834889944345486700070327448798,168141444722639613118573653714324958587298,
  414532250663480990754419650484583108694,633601209279288520462981477026182547,73387875086676232958491429164346939760966,57726390301316708198733756630723711512,796365371504791756583546499464920572,57385513574987881700609499993660557588979,
  35746430344393666297602018420627854581653,497994038186423857525636107441731518,414869592952890752729954930143713205,951437173621265238095112689751397858,85572155520846879443123869705730004,85412106454353342769986590199364276,
  196083853423264308376482282721483239868317,1495976211157194168288806236204792879,484348555946922002688763246524023497325,2646141715580378485484812558308608631,584674427935022902068856911005929443,146453910066166158688839432033417279530,
  387398761699330051092027958346585041932,6981492817820578339498330435478731216,312003818687863992913153247898663232211735,751578264713668660987382907189873964419,2151850244667413904672713139422016935,442953728276616982476592056729815695,
  524730304702731865705387578263338121,1496186188724969777014624149368999737869,421839165449729237410437063077988805322,280699401683304670774302925371580438567,3341024836729238392465498004397471312,407531686930540013418132722454573751206948,
  3408993327368151663344195556030628555,2142372793304464059926375860619275158,6913130917457375371543517084961069122,79167758484222384779645707558117994989981] (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 21000 in
theorem batch622 : ∀ i, 622 ≤ i → i < 630 →
    (Nat.digits 10 (a i) : Multiset ℕ) = targetDigits i :=
  fast_ok 56 622 630 [254232293551462782581645805784841542,876418270936711135579822948385168359190018,868581426302202426162766911903916520933,2889095166601634603525280361130179688,1969522164691357892391425248564391731,546665986306578155610902263637837390,
  835996384020320063515639314077755890,186305791449357066953970817056829206] (by decide +kernel)

theorem smallCases : ∀ i, 5 ≤ i → i < 630 →
    (Nat.digits 10 (a i) : Multiset ℕ) = targetDigits i :=
  (join_ranges 5 394 630 (join_ranges 5 242 394 (join_ranges 5 166 242 (join_ranges 5 90 166 batch5 batch90) batch166) (join_ranges 242 318 394 batch242 batch318)) (join_ranges 394 546 630 (join_ranges 394 470 546 batch394 batch470) (join_ranges 546 622 630 batch546 batch622)))

end DecimalTriangles

namespace DecimalTriangles
open OMA.S_oeis_a069601

/-! ## Individual witnesses from 630 through 4999 -/

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 21000 in
theorem batch630 : ∀ i, 630 ≤ i → i < 710 →
    (Nat.digits 10 (a i) : Multiset ℕ) = targetDigits i :=
  fast_ok 56 630 710 [1383306139751381868607781742013782295229,581029264936353976081131832637881971078,1397362548374927047021461363010367007942,291650071821468829366757070503959096150,308057328145123866123679404804267515572,316744432532939931406651741762562046454,
  1937222712614568079871895843074656874,143372478916055916795126798265049428955,1511241810095490555662525354540099778425,2549196337042284961987651990886140522259,181092506884374338791058249890275362959,1600652850414508485323448404334638147150,
  809139394016976896698378170349281508102,937024278866886936944578150408972963547,1207581480901809224862373856944111765729,1618648251246694982884395012497872688770,212091198465956689604655894522983931,474187055792384458074796632099999275228,
  246835256619249379472365678709768425395,985177167062092497524025703778389483,555158695540116593586832707667784661695,704911842407729332519257311414332184236,41842493191718265559833300342488073889,1309564997021291592121497039760135412290,
  1723669475171622773243038165451353020901,1210095427597395880821462346869700119,2080067398742808448525435133367166882036,1177549587574864388998345746830926499931,211902411794909355886808070547504534962,360242389149896524060643359609180293438,
  1263055561679773481382367020969445341774,1117319971110345231582928765610671646495,450620879636871542565290565573360184596,37981946694547693290044995604718804266,847264423813041506505026887763121498736,516910401718071653692110995898923115087,
  1428441300741800453325445285935860269435,3992178068143976446727113064754906761,1295850505773710827440249831671812381727,4516325614420510605881751638817641259,5870409441327886618166483772871605469144,3168173996122993311360500656520917632516,
  909861528885599521965853068126312609827,2156393108614366324186607312305572234,307000714643188717268438065942299811172,528463491221246873440448339635201699242,8171036921317957514210276006068511993,11295819876970645581687921192808984426670,
  1746486383588822033867805699348304201041,1863688176560452589324072881305594190,2382470488778374201236709734079091000175,2597814799737096814340111223038233360108,721724378816736147861168092049587921672,4466389632282508034852374980290642320,
  867439302845933460523652097045827358212,9661300838062921111146881666556721634,785010897885861923433596237965116992397,802243445049813337082269818839962783741,3277570212620055320574667156981953907158,2642551789994226342223138667860423895737,
  2278146109257170900735588816299591212085,499652044425902997772749741537929108,1466390300639849853258840392475463533571,130886254248140873248530525721015628674,1408663135355427517117258643116716952,2170562403591590783811180070831308305472,
  1380582117751213877512019101546792493395,127663449061380733222836949544640227393,1579246313832715095192276526903046672,852624498064578836248205794535573096,1907330124917544861747593728953196691,729627563358256733344618763836476604735,
  17228134375131541155073564855410173891,3644452515611991542040287241169227496481,1232760150864526421968221129710656964717,1302462010247124496538504963283429172155,5275994486336818376932651310181341250469,1030967190362675282455480140880750513682,
  2417383285667544552632484738274177215412,4017394242613157168349780787896332659519] (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 21000 in
theorem batch710 : ∀ i, 710 ≤ i → i < 790 →
    (Nat.digits 10 (a i) : Multiset ℕ) = targetDigits i :=
  fast_ok 64 710 790 [5883162505528379292703294904077007273571,4912553406483996492465650707684051817,20477893961625241015828565534275750789,2870014315800483032512501853593726595110,5814566933619007007344003906644300794999,1372971807786914411358219549135455330320,
  2204857227360661548295520986631452305992,4598588674804886515136872851787132994853,16649546682230353458084820095110111757,189073125587109820278397222807593387698,6466410564082857543732950479342791755930,2767004824557678279947670723799870249191,
  4000034096650585481491646660456740744012,1572597930798261350828195102181999811116,943402672976457235392724548312054304551,1707700950293724238090011623033610015,12567274421356594654133507524640886657934,2040641512118903143531597201259188825,
  2472262738726637885128035815745597806311,2764526340348434046414505323050285102817,2626565518848069647090469485777080415,4630741219416893294582365711228101692082,5732408702835299477250140560405944022,7201277363941009012610239083094085549,
  2076020648793113376338841931624765972,6770400373887600763121948687850473468,50353829352425013245883572931739180708,9036956629273401806885708203407294229547,7541397796767968555997365001053578149424,5923710366587227306675633225431287432,
  2815044200729715781897285697132260740047,1514349603009359067597157071284959750176,542087676905040782369065310796924116,8361327037378777015107674715476545637,1927275397775155352786825653550361016650,1374443931147465366986304965883997216,
  5033669390368488434485909598216301411514,303581775076019898673231111988955308136,3821128628765703967907843327921821032,14315799424854661105895393302904743588621,1772982611204508958166287813093666724175,1292929586008929644686950440990292831,
  8140100305764515470722519677688835482591,3658391801068334491511811099511762560,24372224660392307220277292293697585013203,3307153140307902812757130020738777290556,4505280922047320755977847060328923612289,3962257610935891425801866783454914415934,
  9277255909103856628362336756563877561,18529391886799819779284052529317848787,9703850714668532054066333225756982249,7715959989820462748174438584879438933108,9210731367604674773082412763855418256,4001470107224145187661257228107321038874,
  3773084217779819202514240432195867037,2886648905032404672863034534234415719,4323188074392986400353694789597646778,2082416243378148104137230553497454909876,2759263596290947942740741702135673237556,16365481696371283033940168313290643780,
  7825591101902907009164324036706498873,4087126160875256235374650035942664460,6460539253748994472950233386629273864,1761906909360483548457987731181403376,28267621153835262152734606829194354821371,2617791905673904924364741409112549997538,
  588259413112651590291826938893409176143,3038364386516016208823538085793934390,4971427547948049835813176552471922131,11806184476799125456712462425208400427,22665369569850771454195365158423958022033,91809783476294726250883808695895937358,
  6367168316458796674864709224559858513299,291131506176828007274242802389592104713,11887885273474752755859943214697649624136,4852127080221374339027555867699651195916,13424799050612690312328046135971816692,4735894972600019273686863380946321435638,
  27951321753809481289012586712023560672476,6887298502849092793997805604381152474021] (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 21000 in
theorem batch790 : ∀ i, 790 ≤ i → i < 870 →
    (Nat.digits 10 (a i) : Multiset ℕ) = targetDigits i :=
  fast_ok 72 790 870 [4726765192654090821931952184563597151,3917363604578984332359727524387114876232,2578840078853446096327409731725521522179,48280421969089966541625651202723297751,6969606258317235614640476079988581712,10752949343257083028605482422421703017275,
  18477342063441278343386783500815107301,21946363129127017135347683873707504861329,2235310351933361645650897556418810849799,11313951066324014094904390456655924131605,19165402544601892444995110063890219359841,9699098025439344050744335412202017456,
  5106996099865806834057060452365280168,14283134036502092285723733830190766693990,49990656516512209276111082992349494603651,4668524636714891645482320062056331746,9954611352276169185377550708995694093,2079318883694604923256388815312492169957,
  10541929153260287503095738947461224597,26474826542040453850587300593534766399636,9786249080637291602575911156426885990899,6801075942631660634090596491401932381,52897837100207534625822453877364903253906,13126494311569123587131929245161684941,
  48899383017285548068517504194062930831209,5480205312799066046474417980297829838,5586244365196001647950920441741266511791,9286990270248808486190811139033160190,10853506866629053100988169132284555394,15953806215585260216353967351935357970035,
  1296809376528247980055837551894698995,8777873249523552320991618691294501380,14884647692176527778518650896264584940375,39282418472365043737185332831002581491,36957336099202313463586968434186924424,9430472439197992261215574383413489802761,
  43767854473551375665831051576710091625,8683233901119992318381022157116531740489,4354062109397014411599189166251042791233,19281892200150142694736435901505805196,83194890590242340261286296976822145671,57105289247719878035616570958981461077,
  6008916545409900812276441687452063341,63835705348110425130674678027239776269185,12972698234632711839485731208095594852,22167771508772226953859376617541303810,2686912841496676207686415878820615099386,95273819263350868783858596925210548815358,
  39789052759496627705293722613552992296,41958361264664262069128437529467099345,28778472170520354846790702036440200666,14720499710216641101319022902173576585,7460112344076360655672664915528955285611,43177416586172108657238200945550417985,
  14913309863867507270807589429385869659197,10931788100130612308049976393368285438226,101922755524828947263201707360603379178126,91587746337148271761981554301286120188,4199547884844922103370728994116074278127,1699205819357251217582378989781288982365,
  2223663347461963528724136437223550986912,16524640168565741338104877509204446121,3402755872319207881786341987121289190446,18564966257606089779019483509771104745,68460193081801279537628387186119354990991,5155722898911197292498268255940643940909,
  19537960187667281585929907710613897181,81754094500798615248799024396149682997,10390468908440064604168711317237926102714,79271123856545701466042361277419847828,29810947500233188116281024109662961304,37106964393779619529444690067798281638,
  15096811273236583097977318071174737832,28664593265647083745418266316121333531341,3514715126108466193568695867680897787,277503092827749608192382360007552748551,12956122480642326215393252347683808287,28071866694690959284394842565677304096,
  17910799360910193447877523589129056668238,103441655511432620115221376904670808249] (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 21000 in
theorem batch870 : ∀ i, 870 ≤ i → i < 950 →
    (Nat.digits 10 (a i) : Multiset ℕ) = targetDigits i :=
  fast_ok 72 870 950 [5954590089133475848543239387806217957659,24694909823907218498696999183506882950,12811059419422465410804480329942409823,24300817824894277870907225042038045340555,6485256829853991446579412567475811911,9447475316944137645861028566844880016,
  55043314750174996766775740098027914314,24508761020542227732673424030639539984,13368650238744855309111690310142316259526,2506320355303105275107032492529548050,34154701340261151213968261847093559981,227738572745914210077721055451408093579,
  75181932460345456381546270524052825902925,1698821161410884530761121928433343599,31148177102372218344000752394656583433851,18326925591788928801690567873083017756,28021416195510810202826715166663018649627,131557790358170573201171902143156806717,
  50074754210011903661432441533401869802152,95924060484424777583468058124096395397,14407592757465632656107721016091571517,17915029653741894679479770096120076724129,28613540530733030948537502716720251811,103474890668619468442014930625616681860,
  862096309362763077799524926231063337,35828516920358522632189149030323880767,124574597095569356875531178743641700449973,63746432123618492431464479162128201045739,210250426724614960943647222186145270664,23969227919672236878852913014162833330232,
  82158529384586657944092467960785622153262,23947214698536471306820308747950296479,98759035439901034106644055128823141572,215478078910811393111348177211573091128,413496679592191352483530206062286210167,1719680933718657371921383649653517355,
  3395277092915044444479830529611766848,22880379777070190654044205151708334482,170057639512500126143732362312036323723406,182368354770745949364430025205252374255,115088929623986304616046552129535407628,157815614629015177693766814588973934580,
  53629327420989585722109014217258017392,13442911080644630171140942075022640272,59552202452559010855529147365984823083,46042214999109696243660328747401017142,114939853536927800361746839973038479710,11343222085096359017147662358236978470,
  11071833916475508840907008077629816069742,121853924479991637655801706504333303894,304182784872875862209589707441607578438,124118774260556327710319804797874561258,69072364320748003742257581767348361494,17203954199315761109371664225199042830,
  58426303915703138152669391316289822280,92734965148119734177119417338344899075,242153014271787324440675323738495490204,92582632669902055680573663015489916924,21619947747522047404769317453067769111,39875134975080657546452144232728683378,
  54739180424637256516612681857569486341,130929047913118825177410517152795224509,87253420817792881253976717395428643577,229253834955840841001221042565396198748,294132424212081588082743415273594300401,4497359716783589186739479586877970322,
  52627855282310381345526339644556452619893,32134475938742165971461417514668694668,255143683500200764226194411823121584926,11647060764555084864796417361553939319,2436872597641423725557707251227478252,66932883854813457207682097542907247084,
  112688437699219051129706459147510132149044,39150052094450536259415703286268200670,93279590777563268010068277161301083871,146415144750089803696481110480182156618,126208414515206523491565075732043124464,36753080375921131282304988935539107996,
  383606118087020983372872921770763336485,1298546060192786384094258192052972846] (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 21000 in
theorem batch950 : ∀ i, 950 ≤ i → i < 1030 →
    (Nat.digits 10 (a i) : Multiset ℕ) = targetDigits i :=
  fast_ok 96 950 1030 [28740238770480791923238498681130356445,94195223300647740853959789413464311581,424149083294865440229031984362147635075,577499787267596000051972149619536833766,332842688161286014193212484560279062003,341886508618972519795230110067853241261,
  96711992086837504221485733999781884690,99814214666212747524568587771372367288,24671223060254906459228268709812801419,312001699739802421505921267872125941330,2458961050694518662678808146334585853,842200047146524570310529000728500275819,
  137583395386729902406443369364830103544,1760800020932762359622869048156972887860,212371322324135382195416752173174436391,66064066393323152442272201539779219649,123561873197303790779683543934569625164,639390499726586697352577679279188354114,
  418850318262558729627954270813025314183,62792681397283339571330963762641676418,352297695462726434124519507995228845902,1247909080056987331840995300561701096227,58847422346429042559380324742668078913,349970983841587234188526403474838939478,
  480289295720852210189684212356189538998,480361629904928997302100908686281154890,290893268595467289435524732505404273085,158057775577483858465192281824631487448,5331990424914743030894602642927268593,207443735488159562303432197138336318770,
  54168258048390794718062371957630279167,144053804016160738991305142155076042155,18402991771510164670711131694289359748,114777417409535636776567112134389886868,72061276438318389146793895553281902574,86843779991511359846027123875120303678,
  35144485700242067235471657009687555081,140589625660730936829852274054315472348,445792792190976265775370422663247471998,194917604003561024676737146029983890483576,483106637941583623804337020201326805018,209212175014297154978287029721936572456,
  170978221924808388350116672556036203297,8165690836658890448923456455482517227,747576547439495759655865109331578153729,68292743762685785158807068363214009764,94059736867739511858497803682135797585,135812355793898028727283666131468521967,
  279398727483928730272939759774417005502201,393788873260743661124319059061280961826,7950781361386679854988172545949697512,60313997786792893483690480140350342644,649781742738350993788126147646610195512,210245618707166032189815215139167852468,
  158941628898514449720203432902015981990426,112420300100151551626689891521365724336084,341999532846359079525055963608412296692,268442339590494237742705792168547179083,695284197140931184525157435565940434517,205872715795345294137001347391325944311,
  59345408996038120829221400528360123905018,470199151246116923570803970728534547219,806952174707499203865399110130025506229,321520118963281975141406588214043080672,231737952354350949995211585142451324690168,1337525291486911094640762535278361828295,
  13760943680617241000533532774281912168,1001211761174349127309296782446425436033,300699825611409454647984204387382785014,113339574649184079014313351495496445061,1277079285862557801226523671830360254622,57245439950771250925534491035813358414,
  23240568068696487731680480488025951415,587419506676075336908721275029589111935,739415637051542406558669973507938672135,64010019635671183369364490770464532305845,56724556520335617848335460717071315075,700528907124598986813678607288225149695,
  665552708627284232013312544035439495001,287993729133654891479686840141047994347] (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 21000 in
theorem batch1030 : ∀ i, 1030 ≤ i → i < 1110 →
    (Nat.digits 10 (a i) : Multiset ℕ) = targetDigits i :=
  fast_ok 80 1030 1110 [292562683280224353352481226885335474014,1082457098499364492210982364133846354550,79828915016848077483160359116692208737,238542752535988034430367726617292244225,833484398434878690568963389977594600145,1798591364607460889544382982147832581227,
  19505824562274233515259019229505024042,949204156447850215576712253585012266007,1442622594185065906752956253885524264002,1898897424315678959413905070379230742636,779377751719465088041678214121877562003,394870261202942286087442969518238759002,
  255896758393866579621034357594677607257,233005979497460584713464868547267299668,471526535439082668199680240753637097042530,212920787260731585745446758921567925536,69513615322159539450146771468037558579,871957524702316482835372348443086892433,
  262732196295350640631889940839307172779,327658029527788179129974667690442598816,9797968658822574308961818052877493935,664396173594327656355385233776674470583,9572861935657522833514246362027134637,446366641962994096111434291785092696945,
  4382485452243961981872643780724592807832,358433508194597602485572091876292965723,86726498500754382027615696778606156474,634584370886491059585799583075715399973,371643149860581731513775930926726321490,29527770152874023158646741771993461287,
  483852365448303663676974702007315191935,376134761027197452454489745578111177001,119300708364286037070858005770061073675,664554003616330982095499332459347503404,75519474785821447761276068196040886705,159395159438153386656204582677617190768,
  34360949836235113484812497051212259815,120812330945972504079158373955744815250,88109388261082409453694817073002343796,347210545226752838406159964665351915319,3259113706629041379086648597227201000240,967989139682041835995245418472892539728,
  6847060779689875188462020832494713406751,1635901944430337364792628065159471331393,876869429324806725943189430334732866070,290214419240219859599935203060627644596,1968690045666021070875353242392802071651,1745547471017999087773550088223636628067,
  912693629678144181816423338707506327822,34211134073747020443103977299266273016,1719947105550943962289543769423304228628,909866748079483237488416598390775750325,1526027360833720284339718352233905382813,849001966538297477941241148887924638589,
  1237934853524405788983374453195845135608,7278148988841605730747192013780809987810,1162672411500030401381038865221419392764,619009685856562690782821079617734611903,6623013767681515554367266356605389833,1953104844649612370783545819563414424547,
  4264675199808438679443295977049613269782,169902864341085972069085352751016418005,905488523520513805820764765907255785503,25478381280995324464699540306988577811,663469042433990281517751249518012115580,237540746368349106998684613543413799630,
  478458891433042087913785258430482873965,1629215805651868203527188325306419539313,2945379532974406257318725909737961467415,166607461562734356387365015261656357649,478834052129762123079801420392207529621,1894189575257822231462375428591022951204,
  926528711363547846368353749091990082616,609545457385409775310981009878099603616,2812063825773087392714308072698342529433,1765612346352039104245221345149132062928,810865045702492317924819182551426155933,2267804448899768172879931878057585453874,
  3141695675585259358298763381019770510372,867143074984289190636995665304235556154] (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 21000 in
theorem batch1110 : ∀ i, 1110 ≤ i → i < 1190 →
    (Nat.digits 10 (a i) : Multiset ℕ) = targetDigits i :=
  fast_ok 96 1110 1190 [35243366325405383046093323969684856210,471791115181810140000375522919185541531,2796914046173781025374987267419871085677,3749048823791841636941029477085937091340,1042248503720575903995518384308133869960,188053494718607026058444436826779476245,
  3630053904453750793654121246172467640199,238003454706779580319316127506924162780,348581198405746223297026848295174452956,6483706703040148422291194664635692017953,2745638790055922471107209100986115000563,218388230115553340077751337849428169505,
  857950178447025077471906628528542690551,123920808619045719148448603703434634120,5248364263015091493521911310468550455234,7221478984557316959581150740453301020584,2809620879323531755676441501812369018365,1138142856380986838601411359711556464140,
  1215558262505605001667656413323773558960,139037959768948995923051811314545409128,175272504824694761619237206447166290048,1588690031032429719082656580357234435082,231548040356422403460999532500012576448,2237943436294271803263889602552503438118,
  863205747964130379913906384198175662298,174845886081583424408883998808202645156,1805853861002639097788225271343384418682,2438771304933482839592063569059127469868,2060398022307592260444436936523685755173,2619431289825338036641358207849193007202,
  1330832557543165920650133621260464211486,142095905399681387332157995953652512479,467412030995996833443132747356941846025,674998525870427089747352236015172886983,1145489565543259304748006565383578738132,2902523265583822748265453890746961073392,
  2713706759714061061614447144418398660524,874626841470589731738332469635718631748,468602592749753172926694749607988529797,2939075232149863146577268225836691166113,127907009122458692572736050713280381874,7121143461883079671994962992264168721991,
  889440601650227530812828023712172027305329,857390391514422685195932064684851231783,2840676166972731964023955171866475864774,1617838090246261327950628436174661604466,3057776757177847834616552480983943319734,940505356557307108988229298220221909920995,
  1607616530465489932929265507178719873255,2303476355454342710258159344113731717310,253448079068461072605328652708537791554,3138797348741673667472937382251057861058,168428622170502087017689647737295524390,5122986100077384869251465128724211156068,
  4279737676235342834654396515733683064348,3018485091554962787653061023091519468875,7043212639358595139437609390967327381787,413407136864475607635865664328972293637,6581405168070914440444745015888788213925,162390147740455379224897068872463773965,
  11240316417594941364582827237450822796848,11270658701576194394460069140593136359244,7285374208820113196150419697001743171105,113182073538587151981487262363544265905,5583021915473699925321794405059292139595,789070326407067423057984947944341896231,
  203941153720544472690934115470634063630,7375062772928524404209214424055303735095,1379576453315346809999606664883669669094,1081251484602289079335279961346253732197,25155411418276903680015811755152241822827,1028634851758376820423571102858845083994,
  5875981122677971641315874616341369362415,792726849724184213467594467621199727800,5454099634894820367937024326986560427099,509768977420181351037585066046960668898,4428368841518284929304141900197360826627,332903939565994334876441620275210122184,
  902404573535673577863534283866177724666,7220973795921886905016015775353296227604] (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 21000 in
theorem batch1190 : ∀ i, 1190 ≤ i → i < 1270 →
    (Nat.digits 10 (a i) : Multiset ℕ) = targetDigits i :=
  fast_ok 112 1190 1270 [2804822820250664595786693922822920445213,2233733441849052940667421740943432276237,15857130847156156590454671922875413290808,62652742539966576700524477438026028353,2181656205403269934186766940434808213047,7116591945877175738880838539357464628583,
  814016380458061771644044878195230433247,229708218638208134448454419125464180145,1029129097168688809393727462865306789018,4179340338286416958007261463636971400153,152174991511309983127877260500118949145,1696736752150236836853875514851268994327,
  2408921098157389146630196013987215244237,252007342814196144232863434364312435818,20929116838573522127705458322706648336579,481293478072545855566640522045250420866,2228231804890633045181421122367333765710,3141318673496869793124862008520851625417,
  1645410295551625775647619997746009758047,4126966787006811480009765693139136957235,5204385353819971762862130848970479063828,1847743805677875656180799388184944657212,18126413652038367468296292490760914595708,2356583674407329991439805215231822111319,
  137772135415761485661555996587959137838,5551875052687783948725964569046690741055,241790717168692295646775811519737195945,9278413053394940956390269691160618002260,1228275118747101749548980994071755782994,8588392087025148837849432215841738499047,
  845688019910791302198150636732882971121,7341485894289205231126464653578129825327,4351111420723670270731966274414757130358,3903954911528132400926793751334911526436,1006897022304835657346022174394571316581,206354630608188398194627535256245535663,
  464435102260761412332769430818194191889,7910617467774954141775114710766370806543,4007275780463878626172296011577778106156,3828486300215171036689539149078119116522,1417813248484971540409604960327227409771,2737030668585643600063783189603050541870,
  4774279416537905394039203743471628260278,6214805945062746840439845046880280383123,37694926120932378413082578252520711453413,1560334924418930052167903557220843283636,3940531281971420970811813662269869477114,609645877919656007408316718142560130588,
  171134638858413306328920997726324501290,4181337482984704601165031133741940875647,6757949264968856408750748087651921190331,8482018489294499106560873676460221768098,12289868801316455058831180640627184737220,139900707410346133732461156430819696893,
  16798206408443349871733176106590893275638,2896241699561953489609919480103025535477,2452707135944997621204048439994969649973,2399542283832005691551971434576247871137,7773784795910006444210626997778672091965,7540019271867486625514192854463290286255,
  19081780985361476840533687312304538071868,20922554312773571993618234188289046083754,53508194877825998883371964776250384688,90414494118958848607253305391949291775,1836630428623247818146310208719793431911,4835521320267937737505728878089523864825,
  10291598854838570546613425468034075687049,18004856870610972201073802145113073025520,1067212966612910224915569365872680277874,25972344158617872925774533634851546924536,27712500519670260758551849730292202017198,8935653432508293202724383579718074998996,
  762363115749873475222869598199007916468,1941088491649013127593915376060918502387,4621686782986261270316335166444880674250,2326306265883640267564659232774203540043,5798993115204227164953276370928913478357,9630858038397705738881263787114989354703,
  12737649062239591671968625267589721457481,186400960261313644020146012920281269370] (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 21000 in
theorem batch1270 : ∀ i, 1270 ≤ i → i < 1350 →
    (Nat.digits 10 (a i) : Multiset ℕ) = targetDigits i :=
  fast_ok 112 1270 1350 [9777296878201253724099301784293624393373,9286618861006967296717472349475864327227,2313707315953004517506250595167705949238,6802971526483434786854443799028656676785,4221743971498561069007380606909541612631,13374978163124547556975485064897606360898,
  947073820630983207485023372124199314380,15564547165192435135677742193189762678510,1926813805524199667142783662569410139455,35257421936881010262444538733203462588688,17885671976747570414870956612877640729901,10733900545064913451885100159178465619317,
  8157652795748853133633508352264363909972,32179760526307908007690827854931930812530,2208402379382162567970228411997421817949,525092015189325850474235096604665046585,11480113711131156905220442129369605499038,9961833115275621476750539641702892499475,
  18671146469870136267719568906010778432809,2891548219809886575879787531230601507079,8612024255196241524294827042794455947493,14696727878492983093131176410588628502884,2322996771958162474113827367886020515634,12266106198498832951178163874252390638734,
  2492773405231176766551201155410320404215,8729567071960762107958513442233140482393,13964101978970634541804204389627803656938,3662206205046702854847849274757060765421,27859836878454702904077048907900633941599,68200538444045005814174355977053217532571,
  50116263339234593178840680306295820121773,15111703903014206615386412371244263520481,6296968709695990068991540260014176063785,8758120597094747034446643965889104832620,1977455318332443107077739416198588926340,15610953437085491816421297461843526803821,
  67352272715276489658903468263829934736291,2907035731560209961732048489178334799170,76209068814955516104500060118459636431386,9325141992808157684910965680148301385459,12429800872300099359524775144743006611905,9953890283311535560127977697281778064337,
  34094024130313734553150654205836804607848,6724914857601992858767023290914386359930,35242284888994979410192246415526595009042,35291367903005400102538195230169233673736,8232301044334656073315356030179872410822,2171137730638316247371237034449674018942,
  1717860295071023626919268587407052826999,5103601584655216257415391864557826490827,12307488166792304189847399738022108144883,3129698911121870273190530468525967694607,53819106951159161809491530145995493137291,26620472592030326617467406425188375500079,
  8292704856468947678565265421333723946252,9414536295663164204508092692601095357596,867513565269925425286798069167159911950,15639508926775142808859207306989216386682,20430263366151768996390041840298092492775,7721162842133348487220897474572514074465,
  15919464949172597502298309502499092577397,25174262554157221082910156030264493131865,13785250556884342163119534701507017273008,27996293022400713607182219477233084544794,6516442165283340123780072279208593889016,18411743544042064493455697130734446626169,
  5177191012749156476955655104145888986802,94232939676210729405006121268275121733708,8799116076599926101436736092815808864014,2683092208387970003572268840735395307580,12061240504704152976755238227995818058874,3488141419694839110728848980380343219893,
  14124884398449441925802161724056578962594,9631676667766550238854990616957602633441,6959382410921565436740266057488100929767,78983648891490423922650029818503503509996,20397049203166076802381472589281012997057,506329449162405616498296313322599732238,
  47749927421185529634406729125851500811878,73221027130070876721340688057708456910240] (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 21000 in
theorem batch1350 : ∀ i, 1350 ≤ i → i < 1430 →
    (Nat.digits 10 (a i) : Multiset ℕ) = targetDigits i :=
  fast_ok 128 1350 1430 [29718625159552589566195637578926345279870,4655923912328847990675214795444513309495,17446607844035848295252791267480442594001,59473818553285888372475896151357728600998,38305370788002232546284075479709935666257,5856295654080293087826285914092699635065,
  11352557543979869110912069045475463758433,15984362205471265123898624187914409917920,50469940600892414316560761280056685290108,41564265956924720724605579698549854062455,110754324257860341240099790878552347758103,19945321879454474948906416983538554642865,
  87210656488405311159888114448924259045754,11882825943758159229404860761589956846074,2693826618786111323768997880988258342295,73336016212804556678012531010679142177206,4873131386884989527906599757913876632713,4520448779780159066655466116622477349395,
  82101251126781718754024017337924048271110,39396261920745447748113287034993411581153,11664148019130619568914552243623943255144,17693972658538071915315787031419851952293,41511188077016069795467343801899805734052,15744535343688514471205282488279210167345,
  9178108542218290125151812502679318070809,55922281855432572523433597450001302637475,86107843232738044254869480801237363532955,40433143139578308392097868463083942564874,73624562293196837117832147007887007041365,5229133018411561462268012940447815977590,
  39238714956452120610197018171194154965862,40143558099445236042220380097185300087744,152594542117509912505837803942192465451680,95470981777465461981449779818824289775645,85286658002675257076922655897640463546282,5095862570009565530092620224525005703573,
  65824227916424303180258968438792800284207,63216075435578560565208251366085908238918,20271250231903657990640951701777932810196,132555550729653609694940878605267618386467,6457786609050110325970281729198809417550,13865592484347012749137023707410419652541,
  47048153942118751430655897046896391766635,33524715842085183591720008515666882558416,31986683989198190206247284131798909827231,4751467325075832221434204499359425559819,30032703590402191631332147516364808503695,4696407613926556416044771487918467959687,
  146210690119892349689145341017330852494136,1264626953732961935937040161634225035227,32399592038166496006980192600429646581587,33167640920626765560690248686708405753026,81864748724394073597033348510692503127563,156360255904885502848455724815466919481863,
  7456383288809658008365726744094401490851,14491581080329679713719886968653532198217,13000474432911703341050702986856399960598,223633161095527416055096136462979757670,25883618321823742008346214954004202664639,8386029043037902155231777971735726490885,
  17778505248490315956776002958096682965999,41295742326419336428834480517344573845972,10638807248782586967761861799680536975705,29539404353326119847297441386582952170842,5284926113602702508058818359435659787013,7627418752972441799194158795372571621731,
  39492406898697252410837203650628668998401,32570130866981863361464560116522475762127,60940396148831326108495722985575809216095,74481961537322320161316110127069987083054,598312584306377288340000088998656585732,40914597882198759624572116687471191222648,
  4930853343990351997609332588214988832788,33479900382261644307865772881296949090377,21420724147277629645900397100527469954974,40830462261009693147539965249488640579555,2367962963471096456151086706272380763807,61649938194191515010315530786972157399740,
  5565445329625835689690786848375166797375,158743535205294682954698270355731583264002] (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 21000 in
theorem batch1430 : ∀ i, 1430 ≤ i → i < 1510 →
    (Nat.digits 10 (a i) : Multiset ℕ) = targetDigits i :=
  fast_ok 128 1430 1510 [165424163321104540282004136463761991742177,16537378274964538289045834563214883428427,67110771193774787974313403572598715120767,119355594338160749754619549057900737556174,156009427932327880877085014733394040956088,104437012773298101569050581217088569839173,
  12911234576889003685462974301681608697560,155539487016433632556528293872251325420389,31551314769253009811104402300918545038544,49117957505560305014576103761770315825975,191417086463963617463262622243559195331786,17499477570739350761989200647604533444752,
  28296013739117865176315153775827468809931,2069393005385252216109318862626993555410,37945383299961016784408582614547888605971,68617447696014012286385433102053660177712,4359586977117676734881058378050669851975,14085655139768316306624780681017765201116,
  64388965859174751683446790227515728271446,4877486490969972621189679657520670991352,56738856118623524245895332220812902903,147019118630442546957196943159260653575,166011865652021270302411696027485660041640,1467359836732357143985701558032200135,
  3581794694301952396480177509408214329859,95675210206916952390761037417206665117,7606912063992614710910118571260865348,89413391440087606375394471908864327510,2608080061342064001253200797487830431114,139423819894476768759570386650879701082,
  24757051246194376852888536327168920757782,43665095318857189121979517673160929444237,32632477957952301363158763553586451049268,74468791710225455174749634293805567707308,15418277573802643372965412650397019200816,6666815526195842076099668325930358178,
  15392092708613775549507873727819466482216,11927924101507012638257764568453586536585,2877235299447945789921652539601584529,63918388040814989307822864552414122452,160090351192076535766626326303403436959768,85471566611990691890846566593423803889497,
  7220558045684255381041774711790443997443,39504423183409712545607262181320821476393,56422700829697169765257735796679870156281,14212563143447956127525216149512091566609,35074123242746537736678422346760514054615,411443211961474700755718175664916418873,
  40184932803096446553726356093640175869973,9291482572754022502430104659613123780021,117701366699383161431870288683913183201875,162834822981754620734438306116451284329531,331093985894916468605983139841159077511076,303983522996232402574726505532617592827707,
  9606635632858036261197315193079413830363,17215824556246517684549877082278149005495,78577448580410611733091168689206224505367,1760563717160931486033748241921526628388,36574008300786544634697886271915757027551,30667525905124329404145159827300046580993,
  72269189224802830323782414238147865377076,234367241446760401827759192405458122154137,37035965562038247928558035312231218251705,164687866515551892374739079327447185825208,146130577468331607312686219352463175854846,327102247560934192740114737244213109859520,
  26602006086349241797688303627786999735699,171283830301963806006730590802245778715097,74473128651815397685338332862187515680487,39531965507444755508129227685324689090888,108313168171701927824150573521774903329735,139163705504399886634171355936475271003062,
  20300358264957783946088632390410168939411,101647237416093825552306786197361985538641,41586032381634685390739425831217358936587,74059228299113522260222460789569738084065,42734692413575256478839012864438409177928,161033229128756594476514943882817028870833,
  94324709024975869509473717583039873850641,340267746725788812816351499860577464017985] (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 21000 in
theorem batch1510 : ∀ i, 1510 ≤ i → i < 1590 →
    (Nat.digits 10 (a i) : Multiset ℕ) = targetDigits i :=
  fast_ok 144 1510 1590 [121337341629947804667402409494672552982938,194738664524855734531542678370823068661940,237829476475744748680785027731773310718668,435182215025787709957161395514815532483507,100958692620602539758730490138063296552716,63289177468218067879747318523817677485356,
  27223521189014618718650564740389100638208,71113484393136448927639045094905908044372,313241831543272422748189885463058360727030,160171837232959880953320911965605866397560,142541078999785418091735070626310627497358,13207844962228633805524312349774621479395,
  22097650979654231305019338391144756501179,10819703374406881289058844594496766351737,17583947534548624533414049618441811881530,112272181643941925116583407058029189906805,290798059623230910021022267149355887683310,50506503087346791038648095108384430302198,
  582687971433451528077912750220457852009803,586622658459842378236927044624475991479233,100962399090149348617130267333352209689697,15253915518032689527915799744246320048090,11728718277251721607020550355526256052253,170915575681885496625924590350108821682730,
  94826472170068749732203722710173228861779,108539389136189262365273356160923171878072,42907407394587287721107883242803298383934,83387402903164159210114726974140688701008,278102260084521869385121427855184129928588,30901201385728714081135404401538559592692,
  23161315430088194107675236813487177547569,30616241629574779547596400240004823758788,301460313218003981053000654297760190978199,62583984644732084203117942887700329450155,36500129246108293273093199956147686884961,275568114224959542197960232066460295975488,
  4047444013127217588995032018405464334713,559820832456547298770320312331945708871993,1757241060602354684692483350773308686277,40593901126316533056547626534546297142947,428992288255283396967598613792425282300774,87813191021339254851414689145057601290070,
  43859451778527606095377868611224673617977,244065486426159950803135781505200771234940,71434308549367142089143095673741155848818,132755309380516621138605884867906876831774,2059151562911910647555946033109508368988,283629785499643430110722846990910730383821,
  39536709053942769053454473947396814323272,312480441356530694225625094929731978677907,42309563471203138561475225015566388064270,142249429678457170227687438963975927383209,236659176052305377797230063410206982661250,535742423651076881628945743688013956450912,
  38531716234686239813172671646857931269137,293178118291731832522158515958544996562860,39192703302466538662174900636649908602370,138069781618270413147162870573306040945105,61660160030780046437524482003559854865877,185923821018910165000226956899260640082146,
  52372831426096992996983329728873675142585,123527664176642682735319239590827065082333,60747262417853346163848977854818473455099,78939498773198216768929565414160360258194,153331269509829639266692913979438481124415,226501926099619226644102905247917932021227,
  126700046121949798840112926290755528831438,26957010699414064115090418240852225587165,32482418308133588642434577699353702580798,148719385487075714267039431164372945551687,60195475687748945394757111859586187889301,65424642383159555346275294515870325139228,
  79577531172064521551810805064083279841665,54194411112488882330472472706414646053081,302913067882647132294776241549061285114106,270788316298036667908863766168439759336275,479216209965508425628290248182745313518660,536873685223053890282441382841080817267069,
  146079207446376965901507096343235515121968,310318549752865753845659671360799061452988] (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 21000 in
theorem batch1590 : ∀ i, 1590 ≤ i → i < 1670 →
    (Nat.digits 10 (a i) : Multiset ℕ) = targetDigits i :=
  fast_ok 176 1590 1670 [610754282294274552186080411884111503069243,180830522709179968667268128161415403817288,63843757296967279904795618484397150964753,113650001384864820740801611713615635597413,97523340381017513881640682420902106682941,76052946881241723799074472366789238086313,
  42038720176445394621441456113678507475917,57299671134506239928293555264789632961938,615334628925006684006325701593636201722096,427333571729009448725140083930043127128221,67998760227081819453035911926172832457118,60871437731718067925854341936945309104029,
  424347403480535679122927145792417721216978,7785389242577791740242231497682720991414,260676581144324880335481028237666864454886,209145310356604418146735530548552764499827,175673538811117052474385320517195276400117,279535316825442156036621024737724483859416,
  104803545245022444296455000763075079585255,175078190469142915365332852463054015964335,344469986191161345179122944460899079794765,365486027339934108117301409901542682832245,710137398252368200946321618801699861227882,295995402489531599843102284284095516142077,
  109909760021378285597955572692677091506291,283788622353524317103162540416822359217274,216623229745367991788974484583043987575,668243734374652144479861507710866826327362,50246837450468717521207951789053539744853,24799073741259076407252890870560798234514,
  93013567111812993193328881063316984712533,276576708697318392387882946733511674874127,102910895307911893814038875337532922438417,27781485830859818722682970132621943270159,76569508681021971102536935328397770066224,8294532905190992867153031653320158376196,
  634048201768386651944547012898893586363377,311162616317047716577009014188084947626270,154808896199898815561922277468079744493471,165800324957822906887600699916102185817293,76004665842993091985810841273917679644070,186589672736112663489081147998675622606413,
  59259063091504423108405589393221863102998,264401681591475358113357199864145977390162,238775450747162892799292532742857676184401,347857045466323867291960235399678924878485,419582055105348213436927061849452016149488,30562764643102877057771564782140198440498,
  45602125962047982872517717453358500410211,160118468227062448587544154788873177001110,150991142532104733446364664643666484896242,95364889537521477708058882004118747734032,312295810347356217720511176989623227347147,509525598474536639416086309278395781631826,
  466903300537859049367737563569053428037699,9215036095488025585493876710998492615967,1047838106813255978077415112752624400561575,962923873170466257328291272936705993361673,351439481456616313965870367801137046533215,343301261033596962297299561386305066967688,
  866446078656628105769626898464821644288990,67019489514756673066900838793605529014545,663485929919742140702790662435262855911421,1235212929013850177651847489201826870038156,354990893755393458508653103649136463517095,22961929222482102700177411910371519200605,
  185433542012836009429771659877547161415954,335552105499749787952570360481214198488414,42394008785293087659497211122244283000413,279462061984027747101732726266870899820690,926974610975817234659545427717885188231571,348016210698889792795104539349458346378430,
  44496076998859362558743697379043827490780,43160133402035381055226511961936510526053,435027407094463637446276644427617146305855,64836090657247011185357244158230422965220,1078129154064058420650091160034587737388896,33566481447133892684104163126674726413078,
  83813116601633697311977499929418923321998,24400236346693768404792632279400278248454] (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 21000 in
theorem batch1670 : ∀ i, 1670 ≤ i → i < 1750 →
    (Nat.digits 10 (a i) : Multiset ℕ) = targetDigits i :=
  fast_ok 160 1670 1750 [505244552760283686345055630988333894473899,890711293486496766539424582608031587128556,19818509883114530717973257968434389788415,67586181632305584362414725894358017549368,72470910311074941490014145447921818667768,535723692881673823304283358695491103520681,
  75156292774689083455690253408146847056235,1005132669480740193017824103316245548098554,685087374817199165742104534052690607705155,1894130814394902166950214827016947938389697,62866438073259197044058971939678102735570,589795181212696132933288273555948318714976,
  840225945651968821260832461646411482633675,115384422420253586449816472004514709128180,144500053982381711305718412722384857340997,461332278978602505480061372965342566776219,1552374494005410256527142445499806345022195,53511726068480542826702377268800030938435,
  86825514867832402631705042769498874206387,1717719010232083101038385399501816900449730,160984197529012944719101058644003257196010,134263250613648717014663613344688534959131,89580050902334797891845228652585783715618,231350623232007677914351576672015370990888,
  152334175285762182717638774933337369113486,216744620354405185998000116639904528678735,33497823485723484080040998312407598098693,898339193722156253344168201871351118765003,96750542951422935582869872396980951423133,21362703397069152162149041698846589470250,
  23664754910465562674656349753277429066901,380964123089212954607231734016695346954540,1409197735314151669689660021162668478829628,915112213687451917930918312872565155970525,893348574304722447996187508390736063766334,506793047525158713868924071437624288653937,
  50454874016568181575907386252153198499660,62424750485181079740251505800748380135198,184679416321364501012495850412521549386910,430477406532724651537937216080707406206293,319864796290680557336709708029726838313737,145802452728710191189182438293334260324265,
  2027669663553624964219144581697534061089327,189378405513336773796102225407057420051145,515917826565244130078328190941265046780797,1763155405149521380202996744934680676735679,1381674878228620407140598938334352537006474,986303174197028743789486172133708941813191,
  449250400681635463291235824918889431451419,473593379793557979709335705965394053259592,1143526360924265185007893484729658401683670,440553010071546508228412482784776318501240,433322900879416593481481319543781217519819,46524052580685503110088451799497985653532,
  881295880291490628951088713647029847030954,236037844353827818022386144761801750321016,329107029170293096062150232598460963921832,207574372471107617577038462867766565828700,58211310518408288542007700038321836820473,749225831575339120782022931369067108221110,
  183299709225538702513946373606280422615254,405629676950755121291059339773558100926015,1730393053418315877669393765969825017076611,762248587069521750282732693467997655464849,216992375764558786401378254253873601721058,165974967078344203898652997982655577896095,
  880738660880851536038083094349320975520275,1050237649647099038711945301541180640195390,960040918087844896672699258970809178769519,3266174144845145608838083570238153196108713,1826504756551508476519833738417573685485697,175380867201266675064611675110381989915332,
  960924487856716854430223779895812911397414,179625432445340822585421152890340394770870,763480972269759596592001762350456953110375,467606924092327909015315912825394267550936,3495146378228400037508937420045434506145277,119474016038140248567365325987223872833195,
  968051024239538066165064465084447753448675,1008099872118083284604165711996227470124973] (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 21000 in
theorem batch1750 : ∀ i, 1750 ≤ i → i < 1830 →
    (Nat.digits 10 (a i) : Multiset ℕ) = targetDigits i :=
  fast_ok 192 1750 1830 [1006019882161323206596587295110936662861902,192498392877426723763870812727914738462186,862765043798276540465956031406053263529218,306447767786162089102539617949091543377897,208108333219490152775538749604028106132353,68305369805324494326553778344722632097055,
  1274589832791870814754307960073208663884400,272799588994538831806204430211174507509832,158651294523214215756241065527268116760022,229095315217776019570429114779342949425288,374560959284109104478916804624943085519420,29998820024425199221272293636827769551577,
  1764199445500589882676509255011788982613522,701140223053375526111720231222001817885140,90854100722249268186334872471374019322076,185089107993506156296277550772146508778821,42313490862066590763013876488725016925211,421073145053852133458429666015141970180935,
  669043777382564791152608985737207445259611,905146059540984868905572569924416074325741,323561631812526719722835119223761540458578,271766539444923277476719356703606515742030,231428824768462231886378343738252128121278,1398410485504440309572696900781493477381586,
  1697679969656233491520772848134215869513592,737597885012446065640684000823766398538080,448024322721929262522711645418458143808464,248102733338737714191208075066553502455599,874790702492866066646650431311326831659631,892997037605582949174865224157736049760900,
  595065568815682670971806048324071594706039,765547854171706019339603500705119185057514,854558931871820834589825730711083832674594,44007093216412818037389207452633404300644,59680339008394353057095499492210498419368,974212436305377608329674382791920779135905,
  23698326634419756480098228061333833767907,8893520290949783856954058263065196428676,743015067665027502349245933508013003584550,86680096797610102515879119453058984080694,547828771186441056194640556344115968427243,780613446672214641567126372576519554989676,
  476857933852964681846704414844945844221540,773140866380777262302442970125223143406247,2140930200843049675462960483303720229511331,3380582331732210739217238969140814603439048,12028979139411301330854680763661844747047,3568907243201802251702674964073162691223171,
  3244690011419595726099720995839976036652046,1515021255299584274126755041231839823525216,457091231197818145207031402663183080828727,3440287230357439496709077822556239221009228,281653890758722733113506799935830738339668,260449408656118647604595128386457065317055,
  408854124039928084807637522789236719266242,36611005551911829794659679151855560374915,959843859933940367061210606592445896977950,159072996716998685108968504790602715636112,6577476496280819154820880839658292159782074,3482267060848726413004867171041749995585142,
  1960876425673520838515411002959363395246738,1399457842248195819823949166182098847213111,419590397614052127236822031939222228170661,1170331674350070923198980308016876337792174,484920297849263213257719171723493065058728,1684239257564752767320149124016935314029795,
  993743697133793950834361476231215794851728,343262578629671319262014639318945701977796,85044692590167914789710072480680150346375,1271445491934400590688157674544225508181972,430920064913586335983078466836235113100715,572297115272738127848682563762739247557119,
  849423635219459185104668618234330976193857,1411968780550540978718102602544921433410692,1354810149027594236515604083092525427344225,31755851575059921442057275794650853192636,6539378146007256702134900332615033537525636,1103887746846169408247120544592049624998109,
  832681496713699967580932800433108305925699,1278941201481576424689143874852776073400081] (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 21000 in
theorem batch1830 : ∀ i, 1830 ≤ i → i < 1910 →
    (Nat.digits 10 (a i) : Multiset ℕ) = targetDigits i :=
  fast_ok 160 1830 1910 [2439671204412205472485480067522726413840857,3738148796848676895753290456854435864034392,822825955564850452951902841031604950701620,1249444905079057579147354805733397639851794,971692542560877122062205126188646366446383,2524246964024558662410872732115631465814554,
  41282553711837494472356455740875355716369,5625205042883282263379972967473166922449608,73626710025148185696581801201058682472298,905039353801606539773559707928586441010003,123586576130850725465227642873114634504487,117822135398547609102321367874191190723693,
  15301464482325965528206816071008808416084237,1211432923750451524429233221380240031210478,1356099424941920200199967773613433035062890,601231275621479277394671927211605907981990,2274025985279541169754963381071036577448046,260231239897330056972051081015392721308804,
  5606969130335599282304818279551167554945845,3469596192808625038534351909989921282699599,2647792760522827761548956698288300601471294,82690532326870284960668861618619393612994,749045660614884522185271586227070537381395,914618155331683329601688171647195561149838,
  1727032855388728437075103538896803337000705,438133508767853277485663762230596730739651,586208747748973052845962382692815131977140,430756723042368200000835584580375293511104,582236037203846966517664299601905903923645,1541008169536438143954928774356917115794687,
  1671104993349761655927274143311092361969250,2384793380788397361010724820846223328009043,366991449454039858351545927563004518383981,624286470498091752305480152344863345859786,12453167961508470097673848710302435215012009,27143123238184577651520552020228908521022,
  6228291344973150153130687364703297862271464,1770464183122985093595443287908199629769965,1049045687727783658853967842947982270231519,2786840352840331623439553182951518513573694,4777596091350422965408410213131679082991259,45965219401300546669388509496591655160392,
  859656424851643220484946645222907600056643,91273883370094564673337706875537197712442,803068387083720491108585295525181238272289,3766836779990551978596274603663148277708154,55164529793284339893950418546806927589417,208763039432398150769078072656417331358608,
  63748756318346043439971377579248226315457,6230001261969862257739211807266743360055498,976340551953984340096845621333870317084609,1108361104721910602683397983237921747729543,36242647230221005006127857608443464731503,79782686893435371846802120426528960355426,
  446519546739281355775782137631167862183432,3571186501661760493616941420495811893046540,960033686911319544458530389635119961938592,1688868495114920984164793138809740805354007,742221673285887376635250697040831636088194,6312227410026513168823222285385474428394636,
  2194925480694416178079036284417656450213676,7931291142185178642618747076273262778155628,7032391259403857415749035810281189044815096,894993122801997557839570123742109885286184,3329554265229954326325359549040384991848477,617946774770758077279045121217954355250611,
  122929233424407214647568473357799992735067,785338073756311194587259164104241724380792,2901296884629064247324672336935471338468131,563210239310057511248470851868348839614405,18261126370180900556821650786601008686678985,2109190091828146020585179903131268738180650,
  1952939068868818153884105359918050856840428,55965165210191928220420690719385079652905,1536711300993805119131271270378371750764461,4046098842986406346572143323705595391650253,1732751224081348541741893029132871882517925,6571246238221752670596096792687941360865481,
  942108935598501359264986713786514715998108,596435921801333939250547045278251742306448] (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 21000 in
theorem batch1910 : ∀ i, 1910 ≤ i → i < 1990 →
    (Nat.digits 10 (a i) : Multiset ℕ) = targetDigits i :=
  fast_ok 208 1910 1990 [1638123583223011283413503547094837548093174,1153128165578120317562225346687557537851369,100186149920958612120072806160742787570595,6380568914353202569043586981564940137890117,3176303933227032103966340299859712937222659,1845272215411079309621448565400027034471949,
  2927758972288128314618868412993777758579485,1429858226850266527023654356155080708416839,185907232205612270807268886287509870965864,126983395689043542006809078267519078467815,998846814146418234904116452774392599682728,70891048204074533628319798050940136571238,
  1757562260982706106649154546157232559521236,1613943108823273235577372229752354876005667,8994930849811033270561428476100676876005373,7775453536804646653323963654503677382320857,4059511886167445535301251757512916618301339,3457154456024945567450026928174179754306710,
  440157698856754423783349968400689959744648,2815722896194210222742204509708758280727215,153308590876043003357932480798597591105708,5116746258417950651838916604836009024420208,6087292354201080633001251810342982653614178,97270038556330798166306726628085145685221,
  188748723449842913225847143824588837863820,430018177744011921052429170039502689949595,768884922089850783328773444784113791104609,2355092878412159780757306251324265726398256,8009182490881395439522439953069230666844746,57702558074985728131908654075614079440172,
  3774356884825481115166402601498331529677530,141482410760763425798067214875674741021169,1431179845544225297717362554971787325921085,903963040811280147143659449401152952435360,1713362616595301638378549207962071200819736,688393476373436632553790791020326987392974,
  126237579411268352307721857123025406458634,6145703790360804550258757281813764019919856,312154194678556086157475610753855025352820,16490116731048560921876778769447147753177904,5240062660764521063573567554014892160053422,984430679666352869132189483143790380186177,
  2274763668646453853705288442412242512444031,426361751528237348665234410470746675200353,218338545926392287190060053830064775966899,985836115635112055024880190055172312927121,2258698305294929284041229482684169612820101,9415293196344271332275407102577466600739142,
  430843312515225389686573598485137144008053,180422171241362401300530925666260725316399,7622064178889258195648754858614530283234153,6818314088464830086616422228856704525535157,3264861400549786785684993103396209675780630,1956367836847699647851813670378347941305500,
  1053879045088857653268918113041244511340208,2020685282589152503395360507595849795988016,1181653388956219072583159375368195396973604,7230341166773142744721279404226931643997933,1650683635689698105466488828533688216243386,4512156460260881317332731040780269801908031,
  4524686910512096034289534934599936804818515,1803828377918647861977550331534529955259800,2422569638425785649609855491276486169728248,5788478895250034894419982339629533840422613,1414040817806204455109071157482608107962225,6440275179592354929985671139383321228013450,
  3573666879676765430464095077234528668331160,3298515332660407308265401547476777873655312,6683270396632884166774747632053807446560282,3122212312765257274759509012058158169470558,6542418211971065296640955689933123508085279,9039623294569069935334959948285651433332422,
  2035001813787682415596864986219868236314222,3148125993822156996695906428074224705874741,3203702583499096988564951117451228879070805,265647229179860225896503346491768823295595,419554873364597442114860407497909356128468,6511689745641030145836762450023897678950935,
  1170674340942085575783273760013567348313216,590809502068160888767848676413042818779438] (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 21000 in
theorem batch1990 : ∀ i, 1990 ≤ i → i < 2070 →
    (Nat.digits 10 (a i) : Multiset ℕ) = targetDigits i :=
  fast_ok 208 1990 2070 [4413787398057792852941766771408832013418392,1941136536654335513453055266488738279541117,680130377793636177695493363737935900211016,661974921461534319728569245399250566414693,2084842740935221062533008432902904668828367,3760191900474892789558449549167376100909135,
  3490161004139103834578391137582371230067564,79094631091793320569563346507499166815970,3758160678531882728853945704342493171341872,2858347767914441784308256644271362074589428,15711962165140415019837451310672714254791158,9994839637473999601657407303706022297526,
  13929060710257563845090105059225907338648780,1096303811728550719785021081564989137925651,692070478670346725232946288023563895280904,13934868170978260357643443115489222890622835,4043270459621462553524340923040762516331777,1867824502609274977944151874451046525038477,
  1324532980887466503708230321162231484150180,13171565495975757694323289551076774194878706,10321666592545518701512707668129631506890833,346267064597805715895330120733122761874859,17600286224816254365792528209719088855139655,3435560736915067427802220776363017034875025,
  1684577681614057418337113664010582422418336,382035075387611438158661532849178152134868,417664281991197444848898382670294524095870,8601846589113470644720774957374364180229816,6992676485598852063866674691290423383026866,2091938933744357375780202274832447895250432,
  1201613981974949072627175643059551839191827,7979630787144178658953940886251117341299244,4002255838445276093433289117946974918253990,1318760592562358901244696690606451387486108,1048564972905354498189272924838822070494716,4320411734050462872792697123035296530858713,
  503930080447489557937695766816578863737995,7988354716627874098578264567660027986205359,4154631932427984949222690435430043281585167,18063551443755054455836744798898113488182201,17833065535453188281475626330799248437492134,15261619272082983113452472480055082909365322,
  3453003412457974953063506658966601046105385,1963306415030191376643386525807033022028327,705710199906807027748142202916340986519788,1865473846248701452099872073041112960516547,7765219843945302472897621272994636773241988,9083900687365378045140771929474985847299214,
  8973793105160268765764025177829121621572009,2914764056693467454719872601049557306863107,4585766201446231446338160763439907117133195,16836755715969069714501585952987969969164974,8797908605537431450768690854251708728036737,2076711107057454419365435155198661762320048,
  6011162538309422997208535761993794345624198,687509592467124998211364174724186510029814,3079424592611297280418705920862702607029019,2208041721663328155290664217010394435786323,15960956818818772217427552964587837238915340,7442168783255473723417713790938408687839207,
  259288752661056334934911651695415516835607,963936143562488393579530605186745747789405,7002790283221194898080145957145274830899738,1713685485767894699980043463404358122559180,5775366304936116237332789777893214878516447,8975974008965079535543792642230273478551167,
  5648838975386611295414618769612664851961947,282033771899668389880758327423116646076654,376356797609823273747613100921169389525350,7360100996609736116483639942860517962169227,8985627916570539475606553994418143606760315,6824431984774693935391843300279486997797322,
  3334257632519381739427002643791266527615905,1296720840943743926301635412600992735222350,598322092733394025259526563315337965623408,21003913294888876832271937714075792329687199,4464770547703587919582375042556732186821805,3533838597476048859689519972695213857025237,
  17733695575430337016191887592716467984308094,6202212864591839092533822752430680283740934] (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 21000 in
theorem batch2070 : ∀ i, 2070 ≤ i → i < 2150 →
    (Nat.digits 10 (a i) : Multiset ℕ) = targetDigits i :=
  fast_ok 208 2070 2150 [4665349052449821255357969679718161490689133,15828980376419835015507899225054124322408112,897911040198368724948135745540535538961713,431244069172441257038378610419242090847246,5387170666839568164525814084975841978125689,2317246522138385969580731654623883302719287,
  5061390938639704424650669899780595938294717,1488472370428230459345147485519190391949224,2128215970827137375006611639865742442025014,1655072350782812714715836958853368440754601,3159154700982497264828338215001625637410210,558179167157749250554737312480442724476347,
  4174692908413205957873859590994891221155965,14820385820952931329381653050939855846431935,4390804495436313961377763835088210139894368,1866485845807573974127285652813235127483113,3398359606216641418571691746051260257556186,7091056729499882241954974273856127681835797,
  1984300054914324256873105837974404281545345,806223014115643835065454369330846062837059,4345792451478277170742736819941941875080139,3006843692250311682327704364666152444251012,15433616206737241582645914159553300554158804,30994921755524064996943492448741719927212759,
  1059332104960080455557639180236540594692926,1276928687416185170310437248218038594455308,42570745997317486103593931823690522683145830,14939085398909476711883322725232160942136658,12468714885321218810021607386328878360404455,1786586505849476640539548029401613013219758,
  13005409613445588102903989100365431113057129842045,1878881706762715434218179228945679314438,5905730415305893235911438204482353080244,10881880460278073242328178561864919426354,2581502935972801841111113164179785604853,179223160649660666146350014798470759952,
  631954770588015786988043890467208493274,75426886524178165829024227926173619192,107112496819357547911878729622640663138,2106526458165328464922121991893709802530518021437,8505541156949944750508430620757360326129,1609146383426323373813238696279982992881,
  385343964671547244423203020007116429571243666897497,26279886940332919136874084374760658492530,64191807508184830934164624616255250946019923636505,125061160608450266152416206814767669255,232841440696393114401163681013216361134,119343020357976048524539852568048131898474061734947,
  474751582134011318118160482287194249684,974712611106855968488430434876189514630,13263306856854107658995325071320653801662193211260,5517089481764827380643624371469331508698,1437971986275042139220192532096585061258,46765520000108578892615356049199710395792750892994,
  32087909294493018737823395925493317078313923941178,870935799228439271063753313197910247080,13525408587589059008393844547008583577707,1111762450325832121795650376149997589438,2136232997357674480093871402673326443065,51373285446647850337212960567832808110452717463261,
  274655097754696728623526773353832738121,394204920795128652976642329132107269288,2393676895400414646971596437417752842310,52007600602051167085050564021196716537579918518946,3435260550631672303824210699887727359245,1671829635874155586811988818970069569025,
  16709128268247857726441429929481560533601508073307,818242190530492529032685177456567417475,326661332408566027677538477518012091937,7689365144291790680726219278864932077377,695584398547840159074796681333239619718,33462737045824694824099169251734784110978737688856,
  12544028224705219408825268449290921373137196470,768648667508014022504741164812233184225,448345479087044955645868887911806014790,3691632921256700304008897016814951357759,2050192622355254439032343769946475727873,12801191963104836347729526123210117776792,
  12299698609871672992622212127282304335693,24707021375219337764205723421631819217344998360725] (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 21000 in
theorem batch2150 : ∀ i, 2150 ≤ i → i < 2230 →
    (Nat.digits 10 (a i) : Multiset ℕ) = targetDigits i :=
  fast_ok 208 2150 2230 [35563462727949007542748961093955484556973365988496,6371824003921958995910819460295071636834,7127942896228694767655754798392528980221,884383303172379493327476326726612878625,8144330959435436143211725205549092321719,2957038863094190582262527346650240386635,
  13295369264855814523049430222582885213184,571808119792639389924143949757433010315,6272444936205033286322408239083891607270,4946935865259376087169791459410942538086939286840,74232987332291295131460754397882420163905676137360,8317817062673970849787496095428273472845,
  12865197574653080612118914667749389896586,97995314415084934364232036645698854816971580021266,5481328814265998126552215233045505209686,777772921127341627368818524621299605996440591553,14125572988460928280898301764426237715530138232376,13619019374757686807920856041773766134654,
  163544347433492310283917000857960642909752514277008,3798202160525595105622814491935875183689,4790390653879994155949343495713103580157,3525146273799690035929773881766535539452339307265,2078232372406822085360702384016581523577,46353258009192856972928389955445197854107168247901,
  1850911712603035923743988487648937982871,15236906435342183895209550802982612041289210754008,10775608464992687695409011484205985684814,149827819892293360588113706693088008214,110987788065508663971674325835686704118981685770340,720366024560997638066626915238627455624,
  25959598090644693317014535687605437114600,9629544792395546072934709229044881780261,28012690320892326647375259244951921130006,54857532719710821076125621571116037053679861036122,473475284259894306864418921320885912177,3468102297707343122576558624572533855843,
  2970962718856523393660804652909056674425,5620074133014237273363364801713493405298360824535,25131606805816899357049942379166988991833,2070130734685667754040120548839757561115,180358831015694175811419536367673399714,3634667375807585748637437114988252884759,
  14958432417911521052019124079301213194552895,1994171234864881787631246341291952070398375,290373118219425930414890386639088115872,20208853840882651387029475962661652180852198,276316589732963107327337654431377205629423,1743183923589609160927029316317227835645,
  14628150878769971104806297729959534058313693,8334862929416903499950396021523980572211419,17420724814868168396164808791988488746021910,25181698792689314085330342717960608342117,2212215030573341568615133186471822578007,5472253547658340493682579468044283075964,
  3155059556571984668262672155356213267880,5894227184023803165258815024213614008879,35834217155548593842454689603677092795784726,4506816636702291815152021971274251327946329,2187709266387628167371428171427785404927027,18121488105928265102807540506846471834699541,
  2214820165352291884209753320593475661368,6358930282160594841335202579490129344654,3313772727973687049312924432047958650427,10132474532785350283370403458816845259754,113855745007913315833280121986546687018416839601368,6939637846305296072189124825262550890493,
  41388620825200425601652761594780760193633967578125,6365180659315514748405058731995715257465,296145578823482128996430979364508122132,50534818299245836951729430338444516316690011962334,51283010133583974409790316611770931571647044941368,676415603876838222761146543942916421419,
  14024258853863048391147085615711306082869587272058,27197024881604623510759681513822717408170394084235,7155250595845527086605862448684385307368,58549255804859702298516253579897050551602814978388,3687733965987108606641114674254476224044220418523,12205376473172324819949988286626515166169,
  3319509130660758872619362816637899898592,56961570859573835615802341020131457096230] (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 21000 in
theorem batch2230 : ∀ i, 2230 ≤ i → i < 2310 →
    (Nat.digits 10 (a i) : Multiset ℕ) = targetDigits i :=
  fast_ok 240 2230 2310 [6956478288337114813132399386754618184703,2583267622390160304268604077696853366460,14009063408909869483853031878354174544779,15218233282006894038020136809977544932107,280215672900435500021507158172283982536784368937304,19708773609963699158036765066738538725923,
  2731886683625238452432286738907677615415,5763238783587506733793163912791038063591,6327970221964558310633049128152181249991217816865,14868378311173410128185501859772099960193,12194900247251718247207492206291014056316,12888889622653095748584165203222822475031,
  17327244077028687475586392495794157037758,834617888201672421388990691726809448176,546706350220907242599344637760203334260,5749673204336196328281721722505255441259,39128137300247510448830186375462922283890257064308,8150396622819827416310718791477926759794642084533,
  14444990552687292694978609215311698812653,17169738597425357500600890830009314250246988785733,14793697891322072713638842150727472902980,1182115663379310448097486275494849519929,24986786282622657034044911374792960807746413605655,367293900288825137608663808291086068317394671396127,
  2625099626368709740728224675002966698925,2051664821807056173363141198052545610567,52238727170738523994050411703039956913578024317915,7592568421489094552100350924044329742424,5282110668537831553442202586724700264235041854409,784390629925754155091919311525642743394,
  1218074115813813793232228396697303008158,94377808092993709463122212249609106652510219310514,80503755134637951008423204917754324691278150189457,13889867494590848964366404909043422452168,6468650372673234831944955281889731814300,15626972386153820069931226673611238402345,
  2684218811557217709918888995384496163774,7387146559891812446790745953831026336215,7547857673740478261377755039602794303579,13160201467612906929103279561732386359196,27983019357796900866844846486022001618610259539803,616718240942326161458268204657000404781858437017345,
  32016061031090802104595344140228106290374,11953114479441774339506628717708241599473,22064435384896741578917559122455477501410,271724942116156294829310110701705640940,18968910222944355364471334274657881978843204071575,3573373699935517027016724496261730052652,
  315798183964885082080414991743230051855,26916134208475079385768732777602911699353,18037365515666222240614685510827103136832052823527,8970161455409775655911577160930992034574,36809397637769911714529668043542244725115889979495,653851173923349459383253762528253811916,
  239376211983680669952519395281302529852,25586451049610679183575676319462923041207,163667076696746678047427291935569708818941604752172,43304045588490331384633751597265336277771,139977932543340834995809206300343704248,14593362675747152445812036161046350682978,
  15006014585276552325844647146872650695438,7020240824830453818146057802748007938168,83715879179671429230140760535526651396884224054748,9235105777818900282951400176144703335248,27681253430441994042406500728226688864825,3769655783168243596489379211199136988180,
  866113873679113203848005475362249647135,8513752563868734680191532312528425884264,34798487866811258329668275006611278250203839645798,6388441200600554766404583579729862073840,148029333251233073984500349997207729192,1202374836361797451750436306759694971427,
  68009677550541327771199280255142177945081028480810,1533561190728619349850458497931539098827,12173218656333741516551338832369686139654,14880678449134583519400336230945308017870,742553157518491693157017124098521108693,1054325624910614387222318581957218738853,
  6701915140624471169418994821022413357019,7593013702992392237922267190341367722526] (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 21000 in
theorem batch2310 : ∀ i, 2310 ≤ i → i < 2390 →
    (Nat.digits 10 (a i) : Multiset ℕ) = targetDigits i :=
  fast_ok 256 2310 2390 [162448681050785840560849593185533618065392806780741,3237070405705807143967455192557347070433,199265706576722316024675150638246537506802238167990,14360126247907724279565801494092765457200,55962649312969036169321736719316809380230,304165429694369900495809191340497864062095761758603,
  11006676575559110128364906844300684290345,758199712122105070142403709748002273957,25233420453115813142171361872990527101915,2842250641100656893381547435672017417968,5948699371028567491237568479547168820857,11585547634486696973662387692604470045196,
  3607341337823874824976939978229111723553,4688677952905121902895414142874422303596,44209141311995620040824240377795476343901,341671435289915032035195871771728541825,6966923573086805132961140973949679299288,12877554961278810068341831396717304757074,
  15045752643819630597629460647556052567516,18788066171643745440243334931531697683820,3043628088391432742744373685325486577841,2672115859454650672971925242154728186806,15415935324059080566341869765068092246675,108502726633415296241206113154333740791004404189142,
  21193067107638514892387710715351641330522,20062286649121610944267140850455729932113,24718267290004588736153539298579661187055,178011696247154322631500096090350447683816086933419,24764891475027396219579039987428016503590,165286978131021613847777448580677733483563,
  517762645786609359074224061412233394614133128407258,4706661008189398011912526037568186915708,389691366624061490691047359891871050044828038033059,19618758304541021080335808365617669920207,12662949060780410764386537678458047234968,26210492122333963114833561327307999357997605809033,
  6734428482849143579772167423476759929274,2451547452893651868447663601839691169524,8498194363175579885007164973668956346818208103748,287268906240706069595044928772070332437395847188643,26123952187676245787109874100803572053048,27033948772158736361566336232646070179650,
  45534061692506080621153553429442072591973654448147,638795388959359195049420021710942157915,18936153906633607404520194758711222025325,25005151620470679515590620145682781559945,8209786558815771428116781397528026315694,7767174886425957194835942296790336339821,
  14704305136897318034514588335886483887617,23106677576802957677041828674522184050008,2569024659280126595379660685712330569687,5753765600074373207342037871888955807745,7047364255966598589311947570121312354834,2020406508507956532962521666774820785910238104313,
  361877000435197393076044613245205233982914839599476,567859793579663283727089659583872344536640155764938,10720585058652738691838511351581573081936,652839881949912713267761888874168153807,49664151398254305615547551447419747453680,5528993847794902361029757159338414108060,
  3031965561492050202559241115109025592556,42131876027215552490257805013367471469717,10127666450425160167231377736426161994027142152533,44544739234128364033878314410862149636373,3626779759786807431390896305336923363753,50490064765769637069300263229537954195,
  35132306880724800459123280800084008595743797824007,180942968563839959989848023273593249074901733231292,86012039327472105774835628647194893415855080773881,2243011283353415988192540983287759847611,10245475059565135704410577204861370269213,450546645699703114580516799675158366212673147771000,
  449475626310065642742071463922437575059687790989808,26145349325577984397653577765565398649433,6720246936111015672952393882094082779287,198143931920609503321021209641660052122743684868240,6405350051964715333164934564754541481093,309225192896549071537793664724829637102362103440193,
  3764648001509615193956384627018315895765,10783422848109817636976023087263618728815] (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 21000 in
theorem batch2390 : ∀ i, 2390 ≤ i → i < 2470 →
    (Nat.digits 10 (a i) : Multiset ℕ) = targetDigits i :=
  fast_ok 240 2390 2470 [9137149305928104145671150108994411018527,5466566649542574903555636419023037237543698913373,18681372617103276913181285283215243212332,611082046077952274167444809498387859543711906974615,1043182460747942177021939403133245328107,3259648558310415711469692888860465542429,
  21639274798628873444084910046882069884625,116899755176901253817351058622741171438,4503354564375766387102852943088621647791,5824396240999383760931881620692327318278,10620221251688446265849921966080649138487,86369428897225785112199577216706268285523,
  28552181753761620937285210701773248941082,20786020062517183458097006857234407337276,25332654500731993213198342599628003277565,2379933477846563025066108607835023435336,11413388639025473419605651968293877699634,56505170428609153528336745286978020970335,
  89159284020165414654346278679944437672653285175295,130830343752220203054454551312813748136616889061612,10640985798619900971710730829420911171658,117110471055556762373870459913477620235627,360349526313030063683682460633944351226797796866405,29589732445238408821997187938232533625417,
  5660468126236089371491272172672166187253,25773365764369623250862149584333401206707,2253340956105101499575867336183501458648,30501654515297122526470807626987495649270,612119728831366203057266852151008690191470629410019,130509435634926622169572944026948122562,
  148809045456868235936560679764652957672369754551187,11831055186524657026288716427754359043149628413317,2816765959537229228851336159626125123105,2509883224039525649862411293447701887935,10890195536127084298043248304133064308192,538251239609158851758917191742590230785,
  24967288729098293843388494979227849035040,2277418696667320805334309964978940221234,822828235932225013198482258537660402575,1806463963571059786230271580426197468416,570459643349016203132078136489377494039587333849476,55911260509478514926993062362159424226035,
  33501527367144217268606195057455437530608,151212429323639075528602373904898768839083101772908,111475901137402017445426621918080442565710,308043587797298246248438225682371958490,1348700192976371895422780162250429851405133421641186,6824979958308278747243576002370733946513,
  23114606288887357223558201468717039024239,2203285215647697556102675827732873549721,19322498549219734151373212601858667557848,9801095051014733681440421892679637310280,37060153490881505294440803780710870099773,3471890709447330700910151126499597390452,
  16628670865780326153980243882546266708242,13177284059213257393141201873191319994113,11070484415788005643854221927442264104356,5087870104848869999974325498346837417536,63352962327212410144539704545761482531634,19786412355033447069198435773081944697598,
  7516769490200693408041286012271186217904,8183740147017416618977967625248169906625,14974262849107932199909566675902928684585,17963072771274235203427449287005928043955,49962482215693686992608377306785854414580,7800653787678070233436766465831024580163979860538,
  25135533647480889095248370343763506901896,34138531498232642038545311888356876728730,45467327220185319614621746486709209772377,3562266615841132549715852474836423699327,2286734116031297683604577252498937539430,308936028756308466864553295659010953141513611200316,
  227720453047416722225313277754603328111800480702028,54678092292239460737875239176150785617915,11920573588451329955664573432888954570217,37478193008037069362876378490179385567865,9066939296349453825164277349576835320192,18289976905382976241567659582903571608865,
  17624660050759437924182467949243952024267,368225615871513304284044872137944192297888451678365] (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 21000 in
theorem batch2470 : ∀ i, 2470 ≤ i → i < 2550 →
    (Nat.digits 10 (a i) : Multiset ℕ) = targetDigits i :=
  fast_ok 256 2470 2550 [955116394132965230687499780490071638763,2112031160408016661587657032094361828301,26637249980397125999103702238791478165893,855171634977185121652636155202363679251887476807299,47960262733088975723222734934312904438605,851638433113660823096889489475508105956501304454453,
  2439253326231303695481571229802728885760,9169181114967810823915618833842524724514,3785860026117272516766644071641551102610,9301651517964322471489177734179935186140,24301977949906502367132283126155273508998,17250712757828114400749297115197327323073,
  24234277540794767121852847059812977958846,176954685234232399446850724839643346464541521927597,1841057596837388952140929695721822044748,103288218726426821341152044043740156605735,11817105015243639757175252930572857028963,37074662680665752376368759284736521173193,
  48530096962216045422444425481389467323950,12559183402965236957873797572610994596605,4548343513666544625128899879233338764079,8488865308407707485107940143097778305568,39767985328739489191547711562554897526387,23777837507994590624285247805924922606834,
  23382105096945060549565955204267591016579,99192998568455823732822771509795165874005,34048042613674461278290244568954129688681,41935666517612982762919953011960723208531,5587717643908509913173934412559084248062,200355289660872403492697986989786095229251,
  197277190484320444222520309563678465500,26649533938210571968983393347215762235339,20215417235225027418244522398118266363546,50919707314488270777080666654268195688299305684687,18860089427063678329524276015553448456449,925533278312795437008337250239322078898964218783397,
  52533606241124330138323313518851624343919,21952508373187983244003243863316854579432,87346322895524238629632211581855241798159,21727354360441568855604486809989673843881,31043581358047196190442504915962426430220905938470,41230109776564325448934666074811784674085,
  13635123570880741885428563456814634858165,9448627773295084688897949966213318209906,4690424908259507095140264983272147604170,86715379125754422108334980603291321202274,4035994552098900917139429091053727642118,313772882104231876145214634673766091962588408519112,
  2803958156149026980411534143218812708427,3362145016974936272120398082152461976737,420719240546693184694928720450481048237658017755665,45721245258270392819802832158279702349021,22329772132235228583248336627625543640614,31062017872038878058372881480072624170295,
  134831502274135863636689181991392548648,345067651388286812274008557834653763135888813001130,776230717166476048261856303059157204762541872637074,16292341142361186597609731217184668677568,63658547706309327929818085588899813619467,51690008337203277809223762009576657317692,
  4741196401683808565318232471646329800909,27029157282326792122202826071663556416139,28196106282411197678776131720369262190524,5390480398149310934899465685256368061433,23950674686720719631865286645268156460495,5433936628863481583292074630758280160415,
  34654188512744147922056964118987122895137,4943495421497254027122099515530583604361,171079621196039997887410363138576114462793,18233040438345742280451434286955232169720,106415318934968440593197518929429684511019,50017953980093690865248795229706120140757,
  9698016410560869764905122694449658761830,39811775266786770565280914595591753917334,2677973441598699809295569869712413784685,12907556251434680234094167232693856309376,63829250286654599114289442582170462280951,91433917626475412387516121634908531190942289788193,
  7227998769758539990068597952634610332973,51805998379116019279941055759550158532457] (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 21000 in
theorem batch2550 : ∀ i, 2550 ≤ i → i < 2630 →
    (Nat.digits 10 (a i) : Multiset ℕ) = targetDigits i :=
  fast_ok 288 2550 2630 [365412640972113258357856137319098019941795326890089,1280357288575213683701815212084897474204,182751003409326824061353449809269072969269234943674,1386277163125450194446980706993560918370,48588497308913989080359827665444815189627,7268316833909865888272788109194255717301,
  354610167265225226463144174107280618846956467020448,45939039872355086376800498861393871916156,1880416693832956237506253120559315326216811937827506,17340887246706844403122642515453826283456,39497999792095166177042900676810235185603,25605703663626784109987667567991909370572,
  40155547502400368127045032390943595730145,21474127344381756693868839504185404892293,48652379562824059985172717084899878785851,37827391206314066409450757470693984704240384625418,50994291434905841041510287823818680709715,3444219141231160702576316716369540935916,
  30484389781542220202085223410124390259356,185739710979319415631581654323561870034229,35937255509622935791485351671830824478735,37844405794014509512585170049282602794732,36058546365465078969638328845734493988400,801546652159085744022259015887016174641470257333431,
  447129128295939982533382227071449473047365258019768,29026085269841736029387693969967144899553,7580526443942445913874669527696440627096,79351406674405215620375785925374018850963,6288766144109406411778530618055313498614,212295563338798113811717593629017554460361192795915,
  42301403744890845864505716077134054997990,34745701265245534805618469699749476152851,318375019759251508747701325642213032332,2889035338577909048766290219262272807241,11629470085214124598622302147231430217625,3310199747245023990566229758234720164796,
  24007432860545016480023921011739695953041,89202760030357957943009770687696993990216,50131436769509082008184458673600965812952,43832694860188190453844433267281582809795,168651692170560696597433565776422526091704,921110635878469485213496876868557373625,
  5827452324643379602778170427367137848389826793932932,71191109196429017433539054126160735501307,463155625907787750053894169089002496209792649424721,84714382047153239487563006498140596732855,17831396918244900883032617226716405074420,28312998928040629360379436531186897584009,
  1829047341535008350007307799320328135403913496394915,1738840474383107426865259660714049152175962263728962,433048842994385076988170550557154489322934422875933,762315954315808115998453592524311327522083543698006,167987408087469324514905393320021745843285,110187565939316177466222831685316998758020085877635,
  16664044299615762721247275074696627470005239441819,52849775313795868786861557114930905808030,20875079753284410154909575186542416289118,725604799762296837984087611463584908834,15384903170087165154955935900007037313405,27070713963961562395286740914221998137045,
  86133699682089188906548866125039598174667,163845394808566604946706777868410372039490,266809726863320179666328998961438431247210,84337054478498351489687146134656205734121,18137714902640877063499717711821920220258,427466617340070741227632959851158964798303171345754,
  4026546832171257961161724957043882466716,35388846440707165284467399994722081298460,24276646848947822990295236941878169008760,7505312833336356924142221141468784575518,68402411559528989930513244439202567251300,2666035012704313055207649139379782513904370018612560,
  45597360710595446697676043490079864721866,40822819712952889178506980201657587941794,11182707463773370599081512246962868940546,2997996584765119250125876911756309337516,5797133293286599491890846448165457399433,357838511569266290480383192170630462787,
  776519278811475204309496636462856790930899797980346,140430159474908945285006895155416547104316] (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 21000 in
theorem batch2630 : ∀ i, 2630 ≤ i → i < 2710 →
    (Nat.digits 10 (a i) : Multiset ℕ) = targetDigits i :=
  fast_ok 288 2630 2710 [23701349184772226283452876946191094870790,20183404205123014419951668214974176552928,46101946857566135584140285780253039484648,37966422895016423159100506069189329562456,848431046635527835766819774449367711064417835429882,38149608764132118495063059685460752422057,
  86348358416427100612336223762462938357574,328333230838234543259301382213503775321134668898319,52713779347644195728207205472324364455560305625912,17029469706499180095405363762826269622524,68086805434053778664496642940843026048998,18365533967494336141567414250625103076692,
  1422353578595080215655243659464435109529997021935770,110538755426734895797373549853478678811198,366924320880404673348581187609784624156966,70313007397016685259200344367242906643316,888922984465203132378055409844651085442706042678146,14950699469736002461819367013197472587001,
  23028211612797145348147068896054289980239,1361930820830517093461602243362416051172650486902695,88977688023876307768000494441680613598025,16725735802220310773826047330651447113581,3483351027366978062581537630259799906593,128810117988690384060391351365522999535855,
  525667129703786199940877520269610671989427225547207,63261219274904799476986660290236620186261,20076403693698444093121311971309284494653,25257507354906438902837006415188684139960,43055849761570629622321473740550367636276,120046520745235390508613594624584322160674,
  1454983712574272056545184241902344400603286182365227,6078474748294895469694379042838842927879,89796785519459868602016186691920033255427,89471797253091790258616355724010351623974,46923647658761071488799346936197227881510,34642793902207747448485321304425875995114,
  33915747866007490178651318791776290589983,32656665421367452727520279229755257591236,52702061444057339004323083315721311319093,172187452357832118486446353587293516029334,837742635397751659230306588850118048834404259058795,17545301601198715406187042665265327967574,
  177017468469451882252274907627678258377057280930655,112971339290767243536207223972820866272371,40231420975730609283487169916921727316210,22582989600501005349066617487080584970522,17996663500751566690409761264660611557628,94174983850040433819167801278227219880794,
  14395476927475938745970771823885920592392,169630033824869816395872478486169164826605,12061699055617518260980492920398149859008,4053099529102214445594204512722231070637476647693248,27125585519743465425304668437377187663910,9120559817863054189080191292714176092693,
  1291424398885866207375086514926812295945,39030016019438176771086634989351918499488,37435333094779326376184618744730318587106,403965168116651080301810497276423811023836,18543266017952118861674446441552410585300,39507616654307683742201992077741526801773,
  87745724743865839524893295473789043044990,2619903738369268708762984011643508888099,10790101046565792098836285893050624672594,89717301190363026039673316697879902666555,48547734693638249009830091735321880372598,65193421828142720970900791942482065851137,
  7265498699037906861534338304897401983933,135998441114621162404611235059047895353,168118297071743653487619834770475863664231,4263916575586317399842477093702823836419039270157801,9238303023821506908273362570732167756488,160765904156366937737701653350651684085120,
  53973800928118189124710765721484542208502388025514,69145070202738541285799351219764938666815,9760568002072746389779104747748160907465,841987394270626763178630831430686531519597448232155,126443564463463193371982802709658403180548,7746434803272823703644469560437828781130,
  41568064050173013878735251085628238190434,129720421281485458555348464010893909613728856458651] (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 21000 in
theorem batch2710 : ∀ i, 2710 ≤ i → i < 2790 →
    (Nat.digits 10 (a i) : Multiset ℕ) = targetDigits i :=
  fast_ok 320 2710 2790 [8396365096519242453877983048657642392158,15789106007338561518355709574685750471499638621965,2155169166324742607941055727922851346826615796865057,152830413828485254589257920515131649833738,95695970281250433216383161454061613979885,88332976318696348419912895043040282179052559693579,
  56202609520043189869003624945363851582128,58795987478733372172893831888757147466344,106368483242438203630949293671389604573125,102751357689891283515604691226842499416361,50435385037763438065273154169186707657775,247322839688214671385952157383666381121141289394228,
  14317945048071256833815355056728280316770,106719254662913440379660194961892229340415,849055196527714863989375731849928227228242322570899,75942994242151578762811388054624548496369,33452591777769971539356019848721776606233,245341209223019593558640217457679000853050,
  205664450420185049886344667896173058091486,3997199843752841248375299637733405298180,11000064483781541146303900105859926059485,67553065281345092606447986400293485982314,242880522737015574601263336364660989952007799034418,256363526754641800600184506171959834408364,
  188004159200635548944997955715765375635415,131588323839394561201882100466190045321713,5440198767728364862282629041830637049847,47591195158399658972023180209518901970413,25517905277139435116085029395077872316232,1076766396083121025513996599761574322420854682333798,
  3279312669731423336737596616171625014082717384626182,41557456364316080867661604842550505293684,150285137519827733557183429646405738036686,947213265849796554891814890687520345282058285816238,511031714424012801112230531536510383613411133455814,21440705604306285271825946256214508568845,
  64447526261668599901974462434590736180315,14796561345710097172206838923295977597499,9016452586491511826970846736193002144910,51882703034669561710298351357324004693935,236168364986210665193111484347421562157371,176738494788438442511548806363970634666396,
  107655429659722769199915828028720544047116,57386277995157911223548059661454280662954,287304036040054094436971390103823927825479,15488662277722561178569252032211594349135,109684228934538826250352604301452881045187704668251,78590569843778343738603292676147378993534,
  307330008303936014453857198522851441411935,233242445744635099797693713423830609736664787132708,103034660169207010058827423402291574503597,53450174445150115156659668378012838000463,96977433527568269168870190364981816842844,183757875715471681842435125827231967307460,
  10536456597257630573605468234540469201347,51763390316488150500547214898457351736696,3542720840007332348617461867250115051150390246436164,3790504877839682922891871220362322447200,130066829852792663423359744256642877721737,27036802388603485573592007597812542333220,
  67272896685660984941078973838733874844052,672986739990603979614105140541590922079137812221008,9946251665074314487674116867575804616754,7997796455539344612100270723499067358084,5867003037182523936472606795771785635471590153907928,76936050963415412479897155805221655213433,
  23137392915374795650111624362521159486756,30417893605956478111281294276276792701710,39326158519903631111465846663569436822449,116262154473722036312923846314554055780667,36823474756141928161915242021025937566163,123457312732680874433105466865725028243074,
  212625607287583987499086879743998289692517,441624989892185483597503831085630273593232282194025,543767928093216165707952284773636287238436198668217,92943921879302983306117792101077745649274,20020770616927624409213654770498606825548,273386924871562456679862590965216169650515,
  29928614236691260188816806681910759669281,16990268564236972855130729416141324103252] (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 21000 in
theorem batch2790 : ∀ i, 2790 ≤ i → i < 2870 →
    (Nat.digits 10 (a i) : Multiset ℕ) = targetDigits i :=
  fast_ok 320 2790 2870 [95745015241140088185446377013536972855097,323520092431112897072593680502778597241159,10801952994759116920115177328406443377440,14322966285579110528371877916035870744528,24171881484822511887770687087866573307567,430840126230811233546456840148833075766161,
  127781022682622549031590191162659821304114,60540449846281220974322470265954089607786,34582558347301102018177730827199193533675,115047857654237442330580914420128016290376,26693260171568030844125857115575640457742,32460778071319515587273667191158185183496,
  21425456914262226056202141706504884255515,124376504952383067965678521553559903848998,101304880714120264090187743460647342065867,10126804560666078322350087715623481644535,647733814593343847867629227878856411235,20803906275443902674369823288612125896481,
  111368539705205268930113371445474941656585,8153084972888794485940003215839999003243,24924084112967994397134603020034883515354,118643724880089489400730227440250359642865,38536565567414267531259760669796756847580,64747392202675350196988728100825909479648,
  909991986945479488117286905074851862150801777250057,33101765038760065108574171239631899941600,177021144591572703410341907327021158653882,22506493295631937481922706684063874478490,215703241841257973452043169883768641877888,16474344928248282423470719916401136337420,
  2609976813496275130384937801150994613759101608917794,406252957785038825614906335205239439770454,14872337441748989384702127666515659626441,5238258611677705198671252452991922716627109372185260,469024969253880539490279263895826651990739,13692130119578657447834619342659637152025,
  31403392779565491788913836342248670256944,2491307714302277627733556028574796122420,2924903935011706609991486844522559753491021260413940,181615350085790177935233741045801279896685,102363045027968484870400016417679471549097,58703421244392232139069142268121800365163,
  3178688114833140524618737364319980020912227232216020,19881509366103979902166171953208938115705,186472567201861607599470583420835889744605,209325097926286737037086754839911354543789295651121,14389707288323828749756541281743558359665,63755885046849427967087946208664930377415,
  12055253503698228554621783699281517989060,9727158404478509297976413119021992858020,524663990533106764301448504692063834545860,303698834295841559206883363786346605927066,233599285315246357868724411877081812036046,16264570095023325644654253636458788370301,
  2110138584894832786933808548968531814705,86411105364796843346845091433160408982667,67023632519947314860181908541708537417575,193222172929917734279717645343495980166830,24409578869679050811891652920745222174897,28537627815388314013203314860324039034205,
  1890966856545100524194300661003098453417906221197931,33582660895575877323991604747300759884687,201126038165303281332914796587227841856260,9136712979393815332641293486507128634724,537095185139165720899388178491199721597435,137477746217411628864614430746966044986660,
  3303437283677479956068261586068532035749841754058725,203728546937891102561428521205126968698729,54362548063233042470665379619985181983048,96217030754114571003905318488550387116570,6180715410378267821608407228500667981664,27482671288061001811157423145816741589035,
  137731820869723784963715840097033846775796,155273577916162136993684816773318483821636,151451111217453560209386163040478881607744,31973371350956117882773566321199421038634,82832990939138273623813094574380457567518,67800660237536206887449144312766270212635,
  23653804479196496936117328211536358034289,32145006590196980484207857181774267174355] (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 21000 in
theorem batch2870 : ∀ i, 2870 ≤ i → i < 2950 →
    (Nat.digits 10 (a i) : Multiset ℕ) = targetDigits i :=
  fast_ok 384 2870 2950 [218313482645557327857337552487430628261633,92084122760681496557027179998192528016914,32801024375733919296256179276305767698815,575757995534165936625066719049470565428356,17227137411456365688917255523006019757542,167408053873649920214002329455036773991899,
  6230276052949228288160487746243513165240,79419925326652116169589856646571112799275,3316055529996712857785352053597633708654,12671970853674837504152036120959727880014,777323620711016333935970986707985589743273,37973973615173336894030003873444827938123,
  85060955236458351070431211205668113245501,44956319601668893649673142766645243610405,370466756299167686943266253623360370497092,189794314379141061367281123505055575256639,185945407345900314935239044931935791922711,24006068272465241925607646260886503978756,
  439711901254280088297734136667570325199995200784760,367152374040559848669755846698546771594413,33138340008019883325406328511484962132103,13628576140815785219692677487397203546360,6326315076476262183612872864897998057430,940073259836741103372196614674177625614756,
  61541463206444162746110662649247718601317,21268016314016431569893473575182439574982,134585282625181310908652352887835617842540,3918859784561956724843397934716923759995579095206716,25480428669090815957670183929907647539593,75813858683282554849509096504482329978827,
  1479819977773954682994243794107553964968209659405205,426381463328797613784322232338584696638653,74653837333328710625672798309262514612481,16003079841765041117038111167118967188056,164279334217154508204255091085113519382248,1614070869725248600060452493432394746225,
  54733898742667791243837033412024049789718,1465707918249359736799823328409784623555944,52904570883094440385217733934294560326054,325236327309792051399761938596491023268479,25617370954804771526915463993822442235504,1143651252489577299633377363181174350838189,
  8895514635871518615571371165670673463317,22841204110540872357003317365537355078207,88259869653493413565802336940309698559362,73966803208287760973794264667480174906460,245587987982604488324372431899793134734170,733586235169175551134847477071545323002361,
  717311516612573985712399922467050494414067,61664650819285141395082566802969127885755,91719275098572373305164130154036349764591,86800975818098983639639683725120530276639,74311682022868745765459823855630548618919,220691679301742730491477018236626118430061,
  27121106862495109914150590492288823599765,187064290339566614049521722444741437369737,3879800451454577204858807401574264301001,33586918190195418177120734420411337381260,30879750515704524394040361175006286899575595600887334,12895689076024191107963626742267083728961,
  144678681303257668101988731596090916043555,26887370010941357753827305765714803446157,2120545246824606182509461640465220867868,21562483498557369203408716745208032905528,431416652710204393066233401967179907658100,92340410193139002330423575637418770555823,
  645104469676444941976849725195816847157375,85238161661287208842899661358610237672526,312202449955663115453768894717372697323083,8045501703137941928382849210660284298578967139397188,71778597907536230162726645855302565953775,307921490256076550161054529610649269754141,
  312195856541256158636233788367356795023962,422758463181992350698619903899652607538305,162467807108530452024352506841318678575087,6900050635415650151200104146669877460477830232510400,7147173885018382226586444934640301248513063538335401,372252569120496113230619992307071322258590,
  184394733287582715466795767977066008093551,2341386482514808385007990670557734094345] (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 21000 in
theorem batch2950 : ∀ i, 2950 ≤ i → i < 3030 →
    (Nat.digits 10 (a i) : Multiset ℕ) = targetDigits i :=
  fast_ok 320 2950 3030 [34367060068148925343593887906346610547437,513862045972162926013466489364296961236545,843476054415953645032895043837063374015448,825433132588677031722039199617800127774712,203721787116027605025181639620654739669269,35222328225868654448050374005962331024674,
  30553645471498961647805146806106475049542,16333755432393702685868172168390444854602,188521337709775159564319664093223699485963,75852357271779430990964099711527665597478,26154681433412036919013260486201080479379540858236292,120186530956519069372809417957882831147693,
  152159100719715869876328882814414446916381,7242013998446799212271854795033138979555791650529831,46719424178640237090048597657437133742978,23079828690246332996701385113380449229406,91215301601660609550464968823789233586072,130230008390958310944248429871170692140920,
  57518656827321604663860865585491636450134,240090481644144976074677102650465416330934,45402966329103617252621638876355948328317,55600514644028644697173733185964283257618,16886510920129423159388247673057695881562,182242556864686412988498360198595252669820,
  59245498438079625242108986058981804803082,316962046608809553082635109586386586079614,228032676522110090895139032841643380616961,75314824629981024285792005825064859560501,476934696616000984923646368249883817083771,97671672812860835082672840599135243905225,
  536053852525153121074722296928195334065808,274002016372828343808483603175948875573018,79074260045694045798093555489596871182617,117471073322404764112515311893404661566472,186289223952112116955750546066753218314859,13132005513042650989278059362983864812743867577784080,
  492665890541533454616600622439856177703880,44577616089236898024423401705084212775985,711244180613866604065542835399825940556355,371154895692530194215053075253386827311293,94807093904958861488416597775574031443912,10264412687567102850014919652150472267898,
  744690338441240746695987993160306157487394,172301518234545122730526712298652452449614,11081726128616899426905684059512945429080400797893879,507988423555218929137768733736451303602859,499443331495993302599362609543671414330803,73885765707226005216659234339574722856932,
  43756324351856193111938597350020764414259,133880812016810276258408385742230020918098,97366574937258069493021014276505596045300,35822148494797594168998917283520453125832,35925797692120929817920850677193769805563,255649607167448311014179919415972053456473,
  1519780342389104707831394935400959961563374,74720839911360320060876338718852987447032,907922022670434721978956110014600225522487,21345969884522364091038945321356981751756,5307321148476761157184994104879720883680943681074565,14894048342783305757193604880340378711071703427208985,
  562272452550931111336226783676745719741132119416893,34272041090130814148573310978307941543320,875465139596601199501279298090452551642310336375111,968980385824530452959497171018498998247795,34164061258721073607314377084744829367266,96531805526195903742814018490378390869708,
  376702951966670883028114746618807714759434,800155217336210087090791951579949530847805,56955000274495869352583652358270283724011104047316388,450773070090453053751293340456255258614792,10612266671550840680410531599027253097669473251370315,136602429308962003224461810380038146926621,
  735537305100765636412287117136589107735440,557159255202201034965258028869635153359045,910754356113336797233580758895918719856312,1072376524029082261974763218952634211155778,6551062356226598094102028083711588434446607068280968,12412638989600174937565485507179679117763,
  478013444823777738601243055288559437721321,972524686193085484590268762227678458611868] (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 21000 in
theorem batch3030 : ∀ i, 3030 ≤ i → i < 3110 →
    (Nat.digits 10 (a i) : Multiset ℕ) = targetDigits i :=
  fast_ok 320 3030 3110 [502009828922333608474911699719310804739733,961162327605303689902912200322429619175491,8924626942684943248368233132762834105298849137862921,213133787125988932892539271926737170413388,132919346183753020885377648811105675893968,475157779349045910060708131276897576736816,
  8245737376498948595004516343892450462158093344781563,268662505158672462702782699553920622769773,5130801814490482031251051577960167565285954932637055,1319394625490775946522891146448452637186645358377631,391638438522023278520700640705296847214270,2642147406964814029158212277863510861874898720029854,
  33381618713580105946567368499948948188130,260366942531327379126378665878169961487787,119144148380959447554618186294849141760505,462090964636074361898388167998911850317605907256522,473515692785327193666108231344812548776675,391842910322072294404448489870930741132025,
  42429792948568698756130422760727997843289,384508646204124787007773515959859850777073,2854835752811730566804055563861378981847965773067412,37426030153300775774566698741399375197163,583656434667766372345652739153587520193974,371695039574835401391556824278832962672706,
  3863764163960770611051305046359393598740142100028714,141827029254764565585643667548073244502888,804664110025225685667834313356336414335911,724999222231314442288386986302500932359992,111303716867788600948043966480242006370826,192363558602312990925025821938032212075808,
  26366671384524027460221466665131781493756296228673732,20156805150307319596106291700485837798177,984226614698713700304650593872096960777284,386836615156126457622653907565307386880774,1089093044095959277248175076934355674033078,188411050073994363427560675745124551443917,
  743075701296151149789997001416911619124828,44411208766329759294354861194921611293044,47872977727200520350445895504722649454700,1494961944323810401787678423506925794144492,91479329341594362618779939108751266921302,1978283469375653473947182442912715719660763486098741,
  10360373506275207893497728932309712636672047229459403,181833652123928863192068286389425136948840,4658316672374111757073708036005206214976357596977093,886616373501281465338197662593978948867025,554246147424900389521955725238437280252268,82468066196285937862147390735356950116988,
  193089716233055829854196397603983475778038,7644020861140390996379536160209531099045,176885314631919592809494790387433429896220,200793896513850665407283048186717224551115,305634003482377008926960291707103878446933,83795566603758931218776630796970535604574,
  8340679762354261092434572314737927880523072616281020,71358899835312863482239041818263117571552,64518699512838939546263175631590302127825,58386656490456218881740939565083081174742,134092652835048923593683813638980280012418,286415419989717204793689289342347707123953,
  440605550596821349442619233263615437688185,516240416402374492967070206231527558793310,284693267008074767298458582660154432203953,86760969698292830260839815967527486668254,453028933837313588503191164433953796845283,211547196600000091592412410697451113935421939,
  303316766558979384997309213261952662483588187,368135114544431310419743551754957239652406,1032400092552828985080053814085699956411706,823895335079018062458068663391617467334516210,181663187791628102086364094060412634273859,127523316151264373314902941505448894863418,
  131792056449495506405354861830101211868561,183580651122999487750969102727552796663433,948053727090699235639890427205643986290028,420677332801413171031483147970119689461198,91463667815103689663747020236741207955312,767317608507234495956051402472653954280773,
  349416532975466900268130048935913438272718,918889277726916776713478007860924315422895] (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 21000 in
theorem batch3110 : ∀ i, 3110 ≤ i → i < 3190 →
    (Nat.digits 10 (a i) : Multiset ℕ) = targetDigits i :=
  fast_ok 352 3110 3190 [365012611725211082526531933890981311888942,175896618739391151385010729574335932311041,293336264133611542484494782630531480244393,85769748885591167393859636243968294296508,558213303138882395408108363743519646475237,314307943151190237904137781510177393237179,
  958726610862307388266493328662190748834428,511303943839990160102959347289638594383558,53066750716035566567681512108538052139307,116593019719208406968105039447719803599320,1169104946090870927770153602058065701000523,214512104703965845725445589485035822686969,
  471478966923092766173383565002812307051525,355342077762321861238012497368000771924765,292186786461239311410487366531772373927013,12911415100850189721350730593264454529041772751737786,482046503097370861079634648420734455724324,232066859258718435614973032812915924136346,
  519882239479094775649997420793757871081197,1209713706016318725426446683885456371330753,475453448554709389459515096594182338960137,7422754979048266467609641657356432797595,588929224698396935402039719161931695085128,33515097697019366203753624423879860784753,
  238125729596172211789479950778685995019185,3019704113556478103424815015622150824932194807502056,299148368259887436965697473647977944899647,586057173882643245287369755173169139401392,382787549008227999737901795000573300017763,134327231382860004274957436801177843878287,
  11845223189186418906302979388203645863000904536915785,51966741455254147528488918313871609565580,7093083737239521003652176236883799355098,241004775931192896644887229188292930646205,42446221518559479245596856166009317532760,24662156678812181804628325505255139240105,
  476743868590130140202018510719940735611829,820834605900861347419306245004156218484715,591577181354691279437296240045886522845439,608847507441380043566161683999617300663600,629500660344976908088644194338812254133768,941526100834632986750900219242645075274445,
  1051015933823364807903564344950945402591910,150168926641989202095985968473581947487396,324730128074814806750734863284811192441118,49823091304343222148684016476853062554806,348008944566384443230339166790833820799942,555032277234755931900248631357095733957150,
  252456719744151800779020973836972926907868,9167431454171549217133120760404644742820,162672616524791154229898275628937883692913,237486977628595870224815456952555976371210,198181823947794706082146486632520064884432,155013834020878660038029957045526380558334,
  50553876708224951306797382307334318639495505198172960,510597219419897733979704078696792547194042,772112292457312123581791465921825305662198,2477701661192306874510861072969381608958,499048035875781148252975309128640396464678,319900915040441302760944977982628032752300,
  76465362372864349244722994538843868158272,3990172626985225200527414252129224095907041340063128,1005987276492486300606129293927568831108956,357684935307026019758055982818466847225513,146126944317788820720196625065857315188813,594260591036240778918507404731050861378116,
  1363562806066336035007285749636827263845882,508391218844493847750269004497161350638686,1883922994564935004658315230388190387612905,240788162343231909905356221882211626036541,123358517441408031270767768396120379247289,371454310408169629227323936240629152346720,
  478663569257560626015739452980498440541443,370963597358053773784333904821193774697688,402085190935023071334927569000582562909679,1414630759072022112444811476900964064868576,183367679220824487397686102383155980796140,3912252658274928648997823131223018454964115,
  15258962581427135260150811875578008744255,71461494583240270107993073925171740160037] (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 21000 in
theorem batch3190 : ∀ i, 3190 ≤ i → i < 3270 →
    (Nat.digits 10 (a i) : Multiset ℕ) = targetDigits i :=
  fast_ok 320 3190 3270 [880803674677326699596371225091979976172328,274284549464124073491529544539801050245050,219727355586624647212490404349599572452004,54556402882104903989026313515861335874962,2319221563468491111774756552912913873935006,1726497563562598649453920569995770721029966,
  937297560660253092151569748693054562493680,1502162473661604821825749671641644961670914,23251222367653076384495184395788507102358,128438262495095532881968522163204546625813,161801727554438352296768493057402460917975,3767321206538133399831558254779645808247355914339792,
  390244794861697532578345253743772482495218,161523341119029741026681521435572356601952,24436101393808202151469925866050633431587,616874159046842378453215836327487384054137,335337202789597647872385759635462328919354,14023616727160109648709288149304711357661,
  257233021371815477511208082121813063222765,273952769731566735307402022325064829309750,24533915383181963400465808240241123408191,254032345364152827566557711236376117556210,295285028236887922519674504070784969023551,66856919540417102701068231853438530447568,
  224511260934590284937990872324517636335899,1028383135159031158293540644155486840972048,536794588168519375089586456753890351856428,582472832351542607599465143922285655997250,855557658730076625669394673579294692828141,233584702734078794665229723820147799055723,
  133317245866837573415641610238127024381905,835614559696004606821251313787402085603455,938545579884655586826214964900345800613429,239820642728393570239548656640660891276901,771701200730130276906270225865693318794634,38500358647092683547383495750545561489481,
  957190953108030563194611920566192335329055,189167686085767269089842192001335448873185,539881868043776967294530638752224732852055,229876066703054648906347931231228938400385,777348663434860384203058917472502829801698,1863554721140374343337195245367629937083600,
  1271051532376167756008250627021830594421276,245013919514718767630300243794657970169153,355850631323905959719967230255808565383446,193120740892635008245768908008365264572026,767979164848225612342842464738113488926865,300101460862378134548429790738607506657457,
  473790884763533583957391204663890839983234,979856172032148422128490106257431398893301,809805595901402653585676345001978507036175,1903170994226173284775729642464163046675993,1856523442034553985822320896541958277107755,29287039973840640496141839117345674491889,
  2964126404454819777288717876439074348011636,3379453062889115261478423474764656690762905536424252,94010533463189500153973333137736457118518,18597689515294781693655688886644317943712,76052519308256829998347898464567162089974,442221025611039971060491649537651716116255,
  1784199906280023076972077303224530277444168,146175259454203846527035048536426607572390,66661079338878927726801165615055842172945,33468789076481897059500219988122457378625,228629172446209131944534179854588996416803,17852734621058792055218886508330418699264,
  874004746728566936823558827623820865795729,419756620129272679287303719165407033981713,728934609916202935564853287291208947599460,3103931731759126847900174876479379586939122,16282673609699074145232801549989737168829306127174483,1508741028915304638417659338781131313255009,
  240123462944533429192056602913598528525437,449794423065218154717179723304090411732886,203797291352106627146461360523860445347043,445916266955877118288585601533080882841028,168708561300608797065976327356937672741571,6342064234073482640927253519066114086160597528058222,
  78352954023626245313651305779930132873176,1320780235978199291293756591031911359234871] (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 21000 in
theorem batch3270 : ∀ i, 3270 ≤ i → i < 3350 →
    (Nat.digits 10 (a i) : Multiset ℕ) = targetDigits i :=
  fast_ok 352 3270 3350 [1440031194909103921840714489122938906971086,1308391548905464278847107744508972626833930,237583406987489930409788919475814447992255,740602077329379773770111551717322893781255,56566291446020988810133447060783502912874,494936542727360318844010767456366049813608,
  2480628939993264622476247661933042314418810,178087743719043638339479281921648188487162,528194308320028179535233505597060226703697,218846639924436263936103762413728239808657,413945906373900478355687786674803815141353,417816904280004275060063715259489401420219,
  94287967566756933257825119077044854230377,101147350586120620387546894964150907617012,689447406280664934913317900683366085276738,2270094167856847172870700337036973809926126,569376167783151967883074545126511458331969,329716427762456189820030181959999702476109,
  11210184163505686759780956600894131691648,5118612970904891679425384483493686481292365,330894766584194693432869214159688176823996,221106518430229511602204555512783095008990,1879712584512313558659641138219992702873165,76173722875979130698907063122767064208482,
  279406482343341440710404818699771009928215,289256608871436894391662511659000691465265,263092848477840195561271265868109913678277,8851704541744360617199227192862840486762756399087448,141092995756663117082348231505673903964847,2186745060892733775571635646281087252652793,
  19503180492369594798389763191077352005723048972939186,1894389137919035616674439092840780749713728,578512979168968319694265383574655542125790,661526797022215492709203222554776581366367,544196629499382233888962956012185405349818,403386234342159896842117107610515120083307,
  186066032668684468943552428844580126770195,278295501332693840416036697468174784604660,31619600671624195091685329818802181961963,348664875174174933229012969289749794793372,156849268431657902208454173152191126015850,841867534075786854724823403175428694315146,
  12269759357683558331203847593769019267827538253309969,1378303783175728443187934628747377249443420,143422729616797911635840330389445214751495,4807279152724455940552697002186170897448109394170045,17020970421072485478862896652962727303623605747303658,1343066343639543588795742331422287444390571,
  85825191533560858051352853047612295896895,604690867149051779263128442880759004718594,619018658642219012980149713526761777769136,36817470193860846674298160434372070862874,367489922083279747314142920864910513807689,37288074027479977657073714343539417968619473729734338,
  40819451013831799429915897033230097565152132712619286,333856570825347529367750739645612421559657,189590140847297239020448085001433991230297,10875104517645977661976754136390070738558014387432020,76545625418183908251786660892792484540469,12068992595287065715883284592140407070532411747604127,
  1383565256420105358210023084061474662824621,12890190707568438048002247029979351471312,772254307171603451849089432550182970950963,13495234609350365398163631593646399925263408303320002,604413044798739727579495262654586662935511,18477181216069473975322563476192894358501,
  2470709015019602096854237949242148581557586830009428,351682315645760632871928932345620723843357,174853439279456623268225728523277952045852,21113968972151012605193480725777328773400,483297603688920307864085291646806471136534,272855582649615231752621358303695404305159,
  346324631976056823622299199630663595178123,1164374906317659959193926332516846144269261,538985601921237382008192554844302092599322,105889111147062806431654347096154454549283061167746224,186032635149864991694274936872060408624830,682778986761319347131796783565737963322053,
  13025960626736565223620645827291710949356022338967022,339315680685565755071010094568019645652579] (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 21000 in
theorem batch3350 : ∀ i, 3350 ≤ i → i < 3430 →
    (Nat.digits 10 (a i) : Multiset ℕ) = targetDigits i :=
  fast_ok 384 3350 3430 [408191609586764214090906229633015764281274,22119782586624466981641724027223269738397,1434662046380328143279281243736390137530472,3152990360999683256423173528724923632776397,669041481182356554723371845287959502734565,369595762135496025946895540240570832681611,
  216434358944255571284920735867586052503966,2580594429230961275755866637320171793493917,80794681846958550982810674958278866219264948553721016,793674146120114070130858580806024904834297,1583331248170040262396386420501423213753303,437771838686871435825097530924018984925276,
  751136206074414776183774594109603895260178,238048447653701239690559351334627567620424,26791762441235010738326397839684313695415,266185750968967468651358030100861970059367,225138327975731551974454308181462181619186,99633122245924762182377671146322057482173,
  48483342552368529475534606750486353022482,535547744904082640476656405398708492037208,119311118706492836793756648458566372843197,193525714559436647668166067525955580965975,3008700834545584024416551046426643003265790,939521386971197524664456629719938684109456,
  212297674847045009945300347348856098856020,1452537467024064625918069211642506131703858,2973639929657795544561533029006756068137573,1371816742224415866109039105206748142215791,835633668265739656193013194733488499239218,1804390428521692007066775164442634840014313,
  787294786506777513259904145873068116028752,337721696778798473280696593573628108138914,578294802285771860743675376348975922561204,2884763650632463490894764562516936140731249,1579417457254006705219704132656106759386267,539416836932893787343860670117337658063075,
  2926180803543117371852610831059700808132670,1080216180968625395251470870372400092930865,1177757923388240110900635745146684004055938,1559105424033696341801506811307076150599280,2618423664144869003590147356120381020493164,925144782400687739464698689244397264417546,
  848293707530510522079882568026547686034939,38239507771992016402836486234795432622768,179907486522944103059510423713969074780809,337919618098188372319128040879106279339793,688363851750977851294603073216432727984445,281937187904968524127653401455802010177250,
  70588356200402686163108925596344124311383,97067243356111299549867498578074852714269,417398939049440854892880732387141621632315,76795892251928628945650035496516392679280,174138702570927822759269655006299783034092,2663109081598707706695546480881589910197919,
  147352884719937580828543476699218782001325,2285254284745614919590687078383177668470873,1631245722836242086275399737295632250511032,194461594251270525492034450081723523039515,946672680073094495914575961949734160822715,6196664530161283186907253378532842545964967826,
  841743639485348932132667720704852456206002,6037630382671135565968028272816460458997697,396991266769600031342901116717738459733158,402178166362919335888561359894385877625134,2825343527174225850680572519874535885926171,225986631035007110535333686858260385855820,
  2796648826515404737282171756941032904174534661,2244255784289901724226687397960421779797595,1180047865566185910858310298577232297062339,81115558651812212522367839240552264823538,744636697616037888080419898276331807818928,269796464381419765873415939610186457234345,
  406090449091444636251028331571174821175768,1578956327380413070975184532623836577558445,1363257566908827062862342692636021096083357,2426055297722161740838231655610718360251515,810550716688864227221092625796753558888188,827685326521681249592673672515485613257394,
  58061656358189816637095231611181373559933,929239599746269037951666552138245909046407] (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 21000 in
theorem batch3430 : ∀ i, 3430 ≤ i → i < 3510 →
    (Nat.digits 10 (a i) : Multiset ℕ) = targetDigits i :=
  fast_ok 448 3430 3510 [50721449663060311869493316202542006478674,119442127476577326993701660451930443001617,797346678575305664411032052130027274807497,1511602037342014455110799934577131722887655,867909163452051904401511907339139202162521,2773877553940298672077032023201194532009569,
  101970818541329510351072058103238120359618,10073902727614271683533783766137239190880088268,1111200623554066883689720537425463760850780,708415950141312882126563622887127404715697,210636418977022968389925921669134191013379,129788661653482415312353381378627593464991,
  2571258021787079641696773402771151204370375,814618989658124388623544432305354106106924,279931243262788275201893675990959058466403,1691350734150577602433738492041802832408335,686227635544628050502657027104362668912273,220227429721527123270852085442278180952795,
  2770982988939129034516640041761293782621923,663994053848088150333164141663047704615350,82676562977407826396536201832894031937261,1465352868577918539826690598556225270061367,6812904708717788286824866016603409562594,1386526892341014663422090145314104621240976,
  1880485394527964197961531196189002011913177,2007832922752274204039397444074545848328588,1385916599898427350534511631141309652216018,126135533866302569916618969152903889762751,4847973186496746039594614017124595168606097098,329355928065025561558555806041332687168535,
  1136652607366654067862675046217694639470958,2675149965674066642730515848936520214681656,380488365086093042812331847525304422316375,875470580972186809752643695199486243784158,2924244489307645653538020689683103600506112,7955530693534150687061398608969855757744213,
  990865390990586112043879812865912735926598,732334456901611860826107758040049794595511,1266271423170224157691657810335422433839819168,56619073055934814736450940460231920201877,5898162167254107751042052072277180820881240,5043260538106924539368920047517046898569551,
  34462121725802156981354252653097902264697,3353501709694442814969821118487385448956265,3369418910176313294785354478830437658904428,51834284156825841460384192891357925996879,274605914737843201860434587102287282033069,235642842925311482959532349208382088698198,
  44467047102584212019679727960833240740355,63511416193128003107529582773871504399558,1119014348133203861180284114009891233753325,553856511923596623377002673394174567923400,1379243518027257033109905121149670128469162,4351145961923953211590865295257010247457813,
  946011086030418908022863130800200158217525,735367905638796057152008719134376272293411,822550877803818878054566487480377666393180,1678419681517068665972142101787248227852910,722666901022512737801544473899585564219174,1351341550321712277670147603094680055786073,
  1621988686819349657137437120749460978539661,280994098293521762530059314440358865807830,5367021565883655055140187707657771075593124,3508087145665172485291349293850040308350660,324764546446952697879765807817966245023541,123491265053844994514459502990946844044745,
  207159527715126649905438980259794749876457,1257055235181918973013046924230034779003639,270232726884930353288762306993450290980817,3852526807975811828705004176588429324383684,2670308620147791986948173454403266579616530,1039903697650380000912023825425341339472502,
  1325105343313225161681513174255792855461918,764720375002621573274271087689759610100893,761598109701290151295002675423427336990123,1635430565016102241446127469693291198333608,678127552871839706445722916876322502483239,374013163600479470453676660209627152375420,
  505747655041340992174712387450553743727617,50270773845604365833954353624138936141204] (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 21000 in
theorem batch3510 : ∀ i, 3510 ≤ i → i < 3590 →
    (Nat.digits 10 (a i) : Multiset ℕ) = targetDigits i :=
  fast_ok 480 3510 3590 [2833372338805534744394940670179546852186928,1589950501305849392628708845185676611237705,901341229542230183845170071711083971216020,680193479522849243380985246387230081033152,193929757799938836047098523300111982585709,878351386400416918744386862534009392830049,
  861233591385885485116196866144765445638038,1983634877634967371854063398162180294838647,5259004642769718607049620462480263249963228,690899745993606875143760834098534258395394,956180025690515159040747095645967254584958,940492944734597625171110223123503758572788,
  1517210672584934875515664907223268802214081,1986046908940853774534716556243781612560232,2631382370820670310513483804639960634019105,1394155106215471215710821978270858664657937,472238999649424434007972967223525381138270,308780904263059443480812988411334156903510,
  3278617554614313306733663017314241625642482,6804459519972651821301413003797756868816988,7182246158159042494323493751143490206347076,508933659665843710486297627186506469732105,401750237347104941073174279858084400386022,731234320557156160744794376516162446077717,
  2057086675759231663221303252325996601448615,452571978675774170965916742921450101575930,6867000296030679096230381123095204828105188,37677185485109887828948311420173711756761313193,547752672684925896894550428662536679124216,815933644310626654344250946837877265456146,
  3367461869546718180290253299169851302673010,135349849279975302244520145085940439476355,405637270826978401655037063329225928687336,33319908367316670039989956735880741163199,301136482123246723135030195234033167114139,1078631034872208533786583312898366312987520,
  2209023103906950655524213215056269257089067,1375330014565049454541918887355352506688469,480303359470216300757357757122947982001177,985713724772440194848466059088166360029074,6867235503791516129248265059679280308152855,1951024461879048638806421555222360652151263,
  241413041955221670766747397776504995134330,1803602257946963257546148439291775166280574,1863385129053829074170172609593767978267867,856379070964112605105371531551735250627575,1220329692761824925468998049384607399938220,1581912861366924607414339554879225590676712,
  25573877012575473437147892271669268024593,673391687619392402650695366702833005901608,1883020442773673960957366704701866280442177,1043436710810221804566495049395407690271662,30600579688975860652758740554717828916680,3928633404291296298196160329113758983397733,
  2693779056866235355736204030955817286825289,188445115969997353690782335946394403256117,1613811463894840107292861481228647597564435,12957829021974723986319363395480313759691,102387138098704442561068871093234510704900,1308816838704580046902098667920097381893400,
  1796502346650642782617034326700998210123500,256414398781947308616302700113644742320461,2617460569365335457053721019641497296031037,2067921531078051801305188038309964252881687,2085021886057596062535773474508219299099976,2844752347167822934126686727128491193101819,
  223452039589638129600453975206961009761184,85231715223212734729535200194888681201379,345959960393563790986553097162057677762328,918940271248234981396442783677909675564417,3463932143413725385392819115958505941001519,5379143871991473194506986335098827548817815,
  3206893393990547930582171584195990727588540,2630452632600875471100332986855234998488555,5398007139063396683439708135184922597817155,1442991790809467848405654760000246137702667,528833520076859168701210150862236405379665,663355533876552269911934877972238952779713,
  2310425598554904110748988473917439467628196,648462202530860181479803128460562785721091] (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 21000 in
theorem batch3590 : ∀ i, 3590 ≤ i → i < 3670 →
    (Nat.digits 10 (a i) : Multiset ℕ) = targetDigits i :=
  fast_ok 448 3590 3670 [984341572769452614492936118079253242180592,1423798518906900363464903713574205512879053,1873374644976524035668294480149884538507735,1787288037546768670607470932777823049252390,164865574788191296346194243227437131586930,409300917142550536225889251421278032460392,
  213459550492525267019189796745009267653006682,3517223767488122443967339323437841761319194,495240548409315250660418046967041814408916,23723480146658768358478446978004768238591,317611048808208277917647019294269379163814,889477119706130233128765429941428014406856,
  2890795174955874508725037120373805134880535,787458442569380764458409028892680655244600,754777122313473901480900651132027164896520,6919460518885995505253497276674322651604466688,462336922448273715882746652703068735843432,3226824591041720096914618725151020828117685,
  22116738717816435979596866358638370062492,8908133759681380861513603918466696369664724359,802137410355636426659387621079149769324021,1450180123287388728141212986448747736331218,5257517440120421340916978150188386346786100,5829295639809694387103691215352922092456613,
  702791047963236411382795289772274928034335,843435890220297143821733561679306180673428,3622403147810771419955766020412513576556078,154832184186285042207870184335886356663613,3223889891914515447746957325246723056471688,2048979695296161164071163062599682371049731,
  3385817902136642833637259316010085589342452,1321541116858456465513613710434002860900518,1970175552743971596432993815022036627035383,657334010066484275541422612475615806959648,6117062306872523535870416969255223492613009,2757954144569223350606870976052985587326515,
  2298419303163406523556042531660794176268641,5696917622011578817136155195800923244900159,737579377506811746498516924934486806861607,1031568141790336222922841505932258836358839,33751139678288619785570751684901554065958439509,666709451214052956627087012505882030516658,
  642596739664823328602370999308332020144995,249083056982542396031272914888258321181331,2631948952389731976119886022771366086683677,1025348196101805285349483028076693720104151,129851323459895935454195594405503223066147,1549091376024423096731986603808012067022337,
  2178381432289058954131833173989830268190775,2277938442313723791011856625878787172180856,2724583072691588127171061319497759214724038,2718864862076499611559839126195588530741377,4110166365244958163711588226713175540056097968,2711553315270794386725571182960885614802663,
  820191974796254696531970601529597514824071,1311840772669152799991305998278111140116056,2471952355659357225652443635820187444087533,672510591968612732042139650951219208422722,215877279065915200482180963464357434269566529,5947764411760459168656723180510373479272490,
  3286185549954953404955508298665401739317853,1391765665222135809468204781724920923596213,47658384495155150015883100754712605307363,5927947743404231673064130811735810355410493,256699254866211566905896550283973896336498,474752679532375294792795076347788060560579,
  3016860879418152531032274263143471980796981,1008141277560187691106529065001941445886245,3436523384091486811747208439992615074519352,1510576969530688643730462684984748569300688,1845406389583452614906554676904245037043359,1487518275022274139884602974142165837221862,
  707401000772984544616200485949144625366753,3445312300633189544855802503656660882358041,3420784293376534259684198235157579750589451,1694923492919090116926784507519698011601018,1383619333311955974881208462653827620233247,548091396050074657562780427868521468277360,
  492094568314887966297273777844730043512445,7398929952736695261291013513128719804958553] (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 21000 in
theorem batch3670 : ∀ i, 3670 ≤ i → i < 3750 →
    (Nat.digits 10 (a i) : Multiset ℕ) = targetDigits i :=
  fast_ok 448 3670 3750 [830288907558282232569931451612173419601155,5396145759069611942527148943443598233540348,345469029051474852716613076120933382291613,3055589882182803657546699983435761682809774,190925080381743441286150204980593991153738,479581542905089856372931877497601623236195,
  169552996346641921349043326893263566312058,973841507281384801019618011317110533929332,136068064470286736599875475439394115245457,137570873398835082436615332691326771069953,2390124203710725219098309333218240401327037,2569783752941303129899949479145635484252985,
  502431928581692008312252141408354946843115,645913817019227949639708845107835226558915,1806067876272414817566013927538177957371333,7100830118311612379255730885381127354740775,663863097690176878486341482167262921500655,3502455928464229068400202039900769450203120,
  552861044046169994655745621512919324109619,638072853906037630533082473588659451340081,582008690291687584682634316661901534769277,968401794623277027090695328989075805106113,767224081407685075532415660139323970149121,1647707921794156972359900904585143092535516,
  5353330643600540611203709480810271247711763,3057632223007030532146695060787593956861788,137677956100683415257493127599940045073981,183353736137571061589468587072535256330387,340867208791947112275293767012834439090799,731974333837408348600877333715226777577716,
  421907666086028102439004490011898911068875,7486505105686481830249713608724809524530288,2550053099142990409946655837250568183651753,334663970754028835161939819305789898116465,2788775274571656940797292702172018439226872028,712681959885289612222782925944390107196133,
  3978557018837352786861888161194243395427187,490285179775113495723112753399482585901408,1313160437345695088688741845790651487565214,6810112259756511991982965982831923378412454,3414946599927881161905605491275839336649480,2047674372077051448494210277210263706632366,
  1251072989178339515761099218537687796482516,3661717313962927390456749689122377906964503019,3720540312042685675977324517777089948725742,3092208188549987834049467670659159056611987,3524786883299746833149318124284433964567763,6703755286766896477982365051916592546145321,
  1744256151211115656645866697641190928219712,2222041968818872199458454665147086675445249,7188543712904238008525997372789516556820322,2716349983678240159196496137671904849502547,445534269654575076655765284758224520966134,3756149908981633197085544190778380359728157,
  27831544774925194772689935188469266289318455,1114447736175827992766988108402765083985568,5250935372475161531042981086873825003599348,430991449934273062478251444783865125970232,3971490794177463349464422314692297432122451,1087847488003416047257049650335739711407093,
  365459324060782055145709792739188883986990,3375198215426315504195982904806300803331850,558277289900250462801818866780930628263102,12229867994708338778122198497971249118502242,1091433273762942211427241950093131533951215,3359490755530277783559369349554149108959201,
  270289995546174851001794738509484703037600,2455886035277814528113524704142543498986996,403846487195534644668710509086083164705335,3781346209172141533557754896065017637124938,30857359837945379043881834195376528575282,1613089686566309523338865199902723071211688,
  3085355396560516561664089544321049753371068,3408823229218973744612901375329843181231456,4117680603469452472312047169977936725430889,973244980153340132641427065467896293303034,3955065583042381143300489846831793267975325,1457535448287473743518050889684118913297012,
  639932049226506676750454338014924253810169,355542509811703529079093732864156619412479] (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 21000 in
theorem batch3750 : ∀ i, 3750 ≤ i → i < 3830 →
    (Nat.digits 10 (a i) : Multiset ℕ) = targetDigits i :=
  fast_ok 448 3750 3830 [204577653845064566623154257573110933832415,225591813625607868846795883908428069375790,13600267254006456387357364495825652709796760,7077387621329937847818582004973459132577468,27749966513797319394964974474745446899497796,2339604960042278247966619462163650018896035,
  317111092254532119683964869700639922386556,679571731813527997945588409074237838077513,1767775248398526502736919020778131175733834,263693055842938389278723185425838752990613,318546066891843795382833725069994135470975,33954041522407743162183307098471384155030,
  3483105452388116283456223126485664140614568,4193890249653662275321553370379429257719999,5941701537849845051296535966296407664262042,10943746314926001749577177534974995814616628,1018085224569703669060976827163187480807020,5770847096573335128630338117680642332134292,
  5267601859984716644003448231137482120120367,2634112852504605199347773047822609737594053,6660354360889094151667114913915950320810520,1935892643837649255206121987599366129008315,32967215715957105766823248658037313384501,9036548232435088167536099069055612518939755,
  10827054068099427687129439119199990509025568,4325932078358611960045829086083998543298072,3598307003900897523545873872320367220001091,3233582522951515727278366531367629466544810,12018146344755722771549843603591716727988517,13798776490620765916008630780011484956756450,
  13057200484107287694676556223673241398171708,5475454105581183748533398436929641777478287,3983854964447701441280252645366244195760351,6162585794077973295710935062731943240948033,171940601134226854196532975082673998825682,7288613951746433218684610638641328908278275,
  3137961825192599565494896873642820736335289,3150514646846570457378837836807917591449310,671202658012196167312707811047041001668340,689806074692622261581834881826912028081017,4045129725831900960281116714199555629695715,2999837252032698077634359768220655200738752,
  3074876333052218773982640285260812730693705,15032847203733987140143308619973430778642220,666650284413499233486079334209348421647227,439571336468308036703655172337930256152917,2633831575083104982429249863680178168373281,3784751786888921395438174107703667329661840,
  379053189996333425690999701208422531771065,3534505360343556392867532245215815412265541,308668821880921009954056063870271711121779,694572997325454968025789565700496731649368,910087100258354119492517097625851176895572,3019425458224687925316492163064138927983117,
  1231247907423444549438350768912797551981487,2754936747181528267838305297231580686644832,5632962293158741353899564021369642129462013,899496077890376810996302172663999119225988,3581161083017939459802449340692841733814765,4529027407629427817984809993234556510625399,
  5536192386814821277518159202016100147076098,135685634739080957044430191334042204771790,80271127533458353610014295781406835787470,3710654262008010130328446024525494356384817,2328602438232500002908107724350048698860441,2741924926790968287396893458306066468562748,
  72835185255615853439700690150513039855182964022,718489840717282608845328839706892727422768,6292091156544597742535386212454549073350939,3300145292300382426834766892529916588424074,1239106893813705336494550270735644826676125,9000878422138205451350108789609020253754367,
  292745961368998733632786204371866148389227,74498457796389121916314083012997342247938,5329442871393861571744838963747122819015912,6015098846318170290452137405633004951651454,2898607195133386023030168370643243464414193,3731976119516337850556019783159961898284617,
  5532040132738159965535699947473371289092682,240002540537779053937130064145754789995162] (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 21000 in
theorem batch3830 : ∀ i, 3830 ≤ i → i < 3910 →
    (Nat.digits 10 (a i) : Multiset ℕ) = targetDigits i :=
  fast_ok 480 3830 3910 [6576143365989498495915168957395088488922926,9774967679929403262109907613806406621703498,6416252102606498252857152146848886523423866,822140758344280991030730534932060137794015,864843897574680483325000506660008350966678,4339188862861176102859418438652739516261574,
  3047745439247363127408191787038958789417887,6050228135703468320478571182325283025375157,3806997443695141651439365720681892657166580,1087339983135700038255733644247772529151228,3937124649061524784173039177192255917387550,6619911355127888062365246377031733624928745,
  1574679846207146837204960365720977580817476,1576647002922817789544063566493920825518090,523674220743307602763141999066073739313056,839653207387950922319347727829242048232779,1324446571305758042928326870384936089318180,1077139163713007649100719035584330372970695,
  4501563028159376880309589136828449186091073,13929575922590859989695642165856315533371855,2798615623421306283488853147100367187608649,4493435701629644157735289515410350738158798,2693460162569452914249412866827443751299129,942020354572636771325420065926397432350486,
  522419656632498619817736390581614308970362,14728782534598589817606202193145484117947379,1666405874194653436198518769634178368588508,7350383839875847554361439832745212174751510,6818900848453228504229407496009041075580596,782897402333853022892747643465630782776076,
  2217694801486394727427078128152636772692608,5810410338191855181994546365881413613140254,1074787996562619798108003322646325360177912,368664613492093320845973576537844014577015,3035560661689250897866448742561521176219188,284651967024815443006430970204505309022428,
  1513439377276170123670177858115688259939729,986258900934578840411024182352445984161459,900754354352901261942656309639273124275159,490421717570772234027434908852796595901200,430500480415541791572288860436922471700150,6859209261502336595504101901343160056192518,
  5972060694824330042067682066971480146565206,1185676180450573111822450908313770475970158,4295064220317620536522582919376088934326230,1973579544389346947169942088193478934967278,3895660112076745190695801039762406697971663,87415547743740577206494545505357414882033,
  330979931184156595267036156212490586773068,196645033289977121032375252004378322845800,1393686431925520901315712906345709718798720,788593543903362907536304025532400985931060,956716833135902406242654301196303993396280,1432591875218706276579535471578933965630414,
  2964058886935946682346434098121554240172326,643608327585402917942821394547346773762154,7077035329549281459270797608630232756769,2937140190159988360159649942102318703755558,424445876560286068336952815513664223093790,5944325440533975057266404232700212220449516,
  421480023082046744116101260420776984406246,363812409985119451790913460940567572936798,7149298251241336422643347679749722673642705,4582427655550182507089612343848560461179457,647121558208551622911473386169248000518117,7456114231753239921499989801379813714418791,
  11206226815909109693498104790788823755502967064,433548954511929270090041228521730924030918,1721153761661009822727845940080855155106597,10133568122763995940756305873584600133444212,550596778291544405175866254292294177887525348,871465322801256762315675847203940608195814,
  6570854702405786667371769201251436983908375,682678343715208351556267115383759945880707,4551352609590021467512122990470777049718148,2098417122625154881004126828993279939463412,3385852404128442250106037554413700934378990,6737914326001090919211233052828226296819343,
  13521980104126479544552130231050562243609236,4220212536640015517466783655051504441696450] (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 21000 in
theorem batch3910 : ∀ i, 3910 ≤ i → i < 3990 →
    (Nat.digits 10 (a i) : Multiset ℕ) = targetDigits i :=
  fast_ok 480 3910 3990 [12056739324856425026899421443066252054267218,28923815244481579773169344623124691607425,7565561462455314793521111648939017302348015,1194846870253327298620623360618913776574124,1389173323804793189786477735639871711664828,3517571702568529291000505261057081161245247,
  488821702890093259876390652054362208626660,1618178972015555358359306782096806957286106,10708744511432436205335272810484479454152425,144469604162972122234176133767360480976156,1685279365948254362357518332014754800617672,13711817430823561180994026771820518676751668,
  2825869019979471499489309226536576336149112,2900381741924289164056373436414001396685485,5472209609642394066276997495600074454849820,97177425849792124560915700321600662680289,29781103156780139773041193996332639738136008942,197713671233579656197399990920981167217085,
  1965708119665092816708307940076697335416917,89785198043309177231167103287241178755736006118,3540685141728702247539523572935865458943261,772843325709202084749818109835800668735458,2100704622648139810414812069949926265060177,7635321895557136480612469714447860050000974,
  583355013129903181046558269114154492151620,7038604565495300245190439520329052583573587,14560155901397943293378541977833673355964768,226167115246391484036377873478571849912983,133343927359606285606379359061747782856384,623301048789559963280094574008787188989107,
  2670735944317922596774774680432829072062740,398067801088285675276878642672336111918173,853634093645420297934297201921722865460053,1558794374089765832550920807358566084660405,526971392079789373693794206179486202084458,80683699686206579827134122333952188915780,
  726127609381131365028364255677906994280551,110720411922935469202384827445528594347741,1997101026860779832708634782960794017905713,531130669785270786248287708732877101159533,2151664738671638307293435935150010493823155,2523494293574582111469655739885170967681675,
  8483788238845757811982293018394512795609760,2496343876041149077438875065679427075105330,1453818825616416915895442144890370772275397,7489693227632289347745756754919102308121136,15065165601898921875025233765386616563501167,5120510129239107921670618180167256295846556,
  6363444778459732324783520711154537360730557,629753351790683475955958214584765570108361,1572895378761770009502148321352565488818728,10317659214336315538834476182964472156227274,6076052132509021395119739015438929580751068,18968075230003917682732681570617213206479689995,
  7234396568992169974800068995024307215206478,4034034545083528106843249704846321690341490,1678288910637330063503711760380384816000142,23191623390373002434444753984107610905618015,26341446761684614168452091473092780203434,6674941963884717665126698473946868184891355,
  2157736459936174834994613139866059128307441,2856556285049612419076963413742790935472157,131293425537506333543515805179050728869545,832067536800921227367928070506564504371517,5714084193684369985701310430601227078128008040,5845769780311898631684285508822718684228619,
  8296271276184690319152275624339355535306411333,706824511989827206076578748690874398605340,3469137322979318402923625549119484489501837,6871230149338923351475059070669826096603668827,2492826282952665254743135717728942089144861,6743305284090372702433818455105574809471506,
  6448675647291719431772042681392943427124593,89262967749549004449192314388918054570273,759868355217991145740143633024749304693465,455673560643122956302017244522666165172268,5413288728550037906006186954496554039551994,6959089770335660508845858753013815189139110,
  6818444871844259203120867509799670673401314,6644032448431057808957656314148825568762015] (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 21000 in
theorem batch3990 : ∀ i, 3990 ≤ i → i < 4070 →
    (Nat.digits 10 (a i) : Multiset ℕ) = targetDigits i :=
  fast_ok 480 3990 4070 [11857124164198320184015142132516293114051875,2631738456181914820571145915783685503898199,1078477352969007792935337087293198881810874,7201069572936063450283367225598428499039394,421911750610954540431835170912808377847938,15260304095512894002731980989124079650843833959,
  528437488530863821772922387118835662796888,660891375557558765905919700240469241627116,13152487731845216251017536323182530024551154,1351412513159125700152279690812381635432960,3888306137957864202422245259948300052321536,13282689590983524297927421773246652643012923,
  1564229131739692684061808616099376714622192,1000130702673873936899563644450383719496585,664707224632013418190219820126749451144483,944920523006953596218683085046164083710577,3029575033037838147240904972068014408159357,6649691669625673662447892585122218794455944,
  4505961247251252543583665865163431888245555,1019880989008782210278638039168505748570171,6531366930169003880155758427588242294230897,14157172856245092403987453717500228530236525,9242967092571590447927020709530436074139335,13397863847254810296504215057029716321720104,
  1090781017474073365081724907408085227730918,492051993216227040612061440223078973423313,623316998707134888353039944078962602095235,5363189625864194089195584795855518648929155,78341585823415568824191851878454253440631,7352250953699053777495226760965551966843161,
  3897772646632111903984783569731935967753992,13128667282235664857086120409875404113653,24686400229818028322102726230525736188710683,21426121433040831268810446867112233338726916830,26196433136085747872686097420917064800672388,85558165856270656748386750073960449043795,
  2019602484526418842183848511052676228793367,12702581002439652713996466634581657328440906,5908308578843884688004999434024097157809334,130144390921992118808609689124196121974253,1808268272448489348475015350726452238640005,1445133524903566231058657017438442906625343,
  7369931056797358680437410357261494492303820,2471767542639147033909984024399627033719351,1628695924794013132507095678876335498369534,6362544948701101536370533607311434565049876,4360302559436326279787164152251403087334878,6683514878325953773453688107084530443702240,
  26750127949375954500615730575295971517728748,4397234358229338127895360072234166799418472,1927278757815083202009885314679315147953306,10660032950580294740059160690636467593020068,1595207823108354863790344512554534007281150,42661306916721688823130883810539385844832971,
  21179668419360385744227528490806977202820165,2631009607506534258229780433763671018819484,13852975274367704514318239259406500656429794,241843429414453792196884647785243221493659,3008348238743743771069180726403853581895697,21689921872059418889480778225313544261795535,
  3187846555754272999981918553790956905352777,28673160599229274100569184042651940849578458,1916294094591716906811241091690671213856668,2849225244250593602292152661420095362309774,9562175780205391880743003490222393756347464,1295149709001739302337706796470002901653885,
  5264798528460423459386929910804140724595625,7105923462600039895747681636772938148223014,3341934722525398017906184429457701597366100,1031033070711604574950897735655645245617098,360951698722794562038914785655348569776747,2627597239487935112050107666446996396012931,
  25186280125564833978874464245600952797453211,704146653969483960911628049939560863552231,2203859683596886738517765515335929745699113,783881389276239585527477666689430927346855,14418778633415176711436365956938106910856040,3672422662197426900051927678612914823637217,
  1402771785616341288948820806594960784571478,5272378969966264581324940180154919629003710] (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 21000 in
theorem batch4070 : ∀ i, 4070 ≤ i → i < 4150 →
    (Nat.digits 10 (a i) : Multiset ℕ) = targetDigits i :=
  fast_ok 512 4070 4150 [55079644020173177688186269322161574629559,43390500428881887144105355613201502929506161,1492149970731229721091616733646004482630381,640219696334901619727897474772597918674257,1443320336137615646564423061286336910232602,6580501239275893782955967073516923443586131,
  5460185271225728301508179642313421221181397,2681860484654026786269403827627787814997655,2353308306430149464361789669249472000133419,2201765287865582281894501537056689617693469,1400976207941818644226127467904131265682015,39998325521944461541211338774866778484399440,
  613990722812999980185196953989447254344717,180855263351506104750380929537315663532679,771766066124771596644978248766508654407830,7591760086544965826321228729429255514235328,2965221281959688934200313239326190727151895,4570839896438464737388959998103175204725072,
  3461085038762716177430986301523176619824512,425182936066161629294448315667893233094765,3239908015051020116721225119565260292106605,1819316575766110031084431293741859810838596,1305398627548892290098462627985988353715619,2289403085232543241954569785059900903789185,
  1098833660836380402658646190631306325717470,25103636412799104857252708551288826553934398,999297405801508287769995595221836866126736,20405794533692860671258643726596662043696629,11274989108876289932136247392205361356130924,10326396880059453099126133536608201038047723,
  2555966836870860305678388183600368365712714,6309745479466757282567003277674278059043434,5089224291462207408581443771468029063632880,3697925098648427944904477433738010810389200,3684502595453596274495476103997235518885888,7147211000076494678284284105425213268804062,
  10925499101904615687342222938480188410828593,8790141939991614226087875745345632520741,10324002241114899266045794345218706000955447,538673925305326392493503563827114130429945,13100944548005786208148568167875257715335007,203639723215193911409706056191835931376758,
  2082234379341934941844547450590356514173295,6238531702809908777500761226640983999450026,341114562422927993936630259415055572378510,487883782024582201368457692430035914420885,2561767682915324258786964085257470115590950,9412225637145208318821417471381610641845468,
  5356023942272341459746680191529340419458851,283533281157120369636951779612589019543233,80293454694045663168631715933533619485885426,1974702529017536038305769424733755117288765,1771364294168591700432491437876235428086564,6566413509339968323651174047824840090453777,
  2722473696381458145412946857658981788842220,2895202094335186257410442273122646176959138,2721435474757758075052856852896869213789581,5404773108863866972593023126148266349665322,6005021894016686192909537576413812564486690207,1176721535989951348397510009561148602305718,
  11391185804308984056716038493257708550721907,761899362282285627067424460217021840849051,7772674835636768072321901650322992948455165,20744939755361091925628225726449813274230707,3044823824554228039177360890621263233683574,22335754746630278684319690427765817902297491,
  1905629896804752807640735054629253327660774,2946051764536454513033905517020390043415781,547424037121918729870285936321470545234156,9683169423633217365379879142208638030696391,20743589872017468184394521040932932970677353,148846134151026160922306065786861360049105,
  7064605786261406053360923763436354008693140,154566286813619712385860837290093381494811,5531782927810905182134475735041515072619338,10532939464779287456737183244868671366664746,3803376125161127939102313950956981198331696,1393015483687803047647874202028232404088102,
  469282778974515895644258283400118313724355,25442545207979580285177928037445662951326041] (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 21000 in
theorem batch4150 : ∀ i, 4150 ≤ i → i < 4230 →
    (Nat.digits 10 (a i) : Multiset ℕ) = targetDigits i :=
  fast_ok 448 4150 4230 [11066189745349078412553652826991331841058139,3317697216936964978694796140888753663176792,755456447368702417835430036430793752673258,9508860509278734097730851977345392395825019,55914190582434505420228903020423424878686927945,7484276407982107525709991191438347310827994,
  2188075701447015867868314076729469771125525,13647249260880129110515363622986574710913448,18677669438114918558606264388211135060201537,3902123894624655620753709199243880109053566,353596832747825311446419509025193529368344,3236335073596239474770689585150626845538318,
  991126285142947337173458796258901108976166,846233610633899374011293032846784533683488846,11008283377225213069678188992745696959554667,1948141182066358449488459201749605904451597,1945602923004290022323901006411938643016598,11346196777249191130622508567446335904789219,
  1968972671769223344512073333123642019277877,1080000763745084474928273636257794653491707,1298526059030507590377805752987949491184399,22880493513857880528283512810987282127691012,3546855036412364643688872625307945843285755,17626520653214990499496741827855449419917526,
  3229587012223799105315889953392895724945432,5151234523434660427747477320602131455388157,2233136734225530028991533501505255778592794,32266780670251886434957168500376508478019403,477693604152468765536584899041992370476678,3774534023045131607403304317482104901212200,
  14879751887666693069836227136861019424440655,43733957441815875558856446912702412958649488,3569118324073789003138514738005594139207037,16633422085313809330191044015841325353568788,225026688888159989509984582485167389177137,3972120080187426624923427196505392638895113,
  2007497029765696918880510035736268031733028,5492981256494416826864251434458335471034497,34743020237292911068969262272216321171834249,4010061178167606499150751961464739383884291,1250958559845725269356822157144874567479364,122926805689964567614179726564448455506882,
  14253912197044723776006848430710627528096943,4621154767468781582719130007938916740277643,1097112358099171626547134409757051945825061,6557385427428825934324281393180251592411918,13723192172152776905874276135446590010921636,61613881709780176643394048370939294851604946314,
  2274984746249658637727247227009673083798147,7550645523923257942195334286540007083212258261,2579749711407878259492290173352254861193643,17662443680606177561465220244296070061195159,13387112566529373399082768898189729554423831,132145459599632182864100863452178307324468,
  23289170805454038067715013836965513102978705,27516774361596503756996142538252563746510836,6873564766193342140180328245616585034432583,26896624123876061354654091257682806719781590,2491770251934876840995009674611302382843101,632569567712408618495180516820163986731685,
  9081452136041869400129770598757542530660900,2261209682503121208673012241125350973402435,164821155439230396872273055149961872519960739119,6254955777631757187686559032320184025547815,15620324341897552104359762044932936185290660,3252600467442679023086698695813322021405924,
  2299626041164520160972883659277204502268090,2611571758377041511975548370347989282648759,555019127816160838680985072520563279115163,624462358966778401940481077179283432155935,25240393452903688918332145538257746932035406,12735195910631475437382218896391265869862700,
  13375136417124309406905216499645162396108368,55204331850245156955546737586020484890655580,10505073229928402674494753399240208671414027,26371498873367652751274107750063007345352,13320939114273791080099057503448886072702162,1755196013324175402565955565625906684919972,
  31300732936566412079544791263108612282471427,2214228638190594261443609484402964112534107] (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 21000 in
theorem batch4230 : ∀ i, 4230 ≤ i → i < 4310 →
    (Nat.digits 10 (a i) : Multiset ℕ) = targetDigits i :=
  fast_ok 480 4230 4310 [784081073864635378962701125925085780520895,3114874295366169419189708622236921958653757,7567153804129155093124085174912541802921199,1592878249869150925280159516464602288647036,2843139789917760514551446503028671527331407,5382088877151631569766665109512791070648670,
  3473556918730190298755180451378109340579417,6942951711355993604976006014536291659157408,6384332777650146132351035677457076850920260,10564600716641535211671731758177921805505683,1058709266189063879341813088753582906952193,12104482206143407909764826836826736985752429,
  16920873210041799568359853670921519915862776,6362189495983135514077079037188400169095763,601630788749045935890372802905102198657097,2837934443998017467541147768985560379553585,351228473575753404790896423721389984252539,5277504588069740745720046079778279196722774,
  15899109226067617729099078979815385602063107,1001256598995471105460832516808987920795941,26684729399585044723628187249722094700071500,2198077209971335285192394977471425569735014,1032929671063938787160131662211148838625877,9760322521175049601540064394844439240330615,
  3562716867863436684218941487763578411153994,2541845576882054877798508905524201322153979,4309412343203881617337349632113415292982604,8337051362328467914201207466837888700992415,8341790527841733199827910081269957669268920,964826481359506118175503255467655142621955,
  15004880039612697569149012250447342429109993,8709897587503371862342291257427892401036790,886175146361595969982778085567868497228090,12112165169066783670054729036714591660145680,8076477424907425934582428073204830037550439,844076572148578013144361641649023351849317,
  8407010322472897055416022424461322353175028,535989264264133910469589744434562935057513,2226449811533770105974855893130745175665470,24134793286098327209051909272589341370032336,3274392450571027148327919342637850300550665,15286981911856598129613382587662958957364408,
  5163116016641763734694602492474189171610488,9999531093276470257334174761394308756015140,5623866698952392763103046257316777265250693,4294099135832144976031335139892863246149242,51045416291343461247148595884457588312173106,6650865192873421770513280074405628836733153,
  5526587289259016874572080240837726581689085,14490716848069105469081462423185530425293525,7346926006866920386133740643435951401321132,7692531378010401651377750024742411548993046,389377766655707891211656032830246113146146,30313928519214140816722958975840272496182756,
  15301333185174316160768180178443272363447155,10141441790823645443833798744252730718184928,1866877674248733075655708005692787098787978,5090890171887915921921649153573284339853257,2805669240964511746318479273872874578510582,9011448861102728826146503360016292878680457,
  710798539707268793400983829654907539272287,6851671360194537478336821255966158523130620,25321238927831933479054711446705778134936698,3477001762207937361134791416823816409268545,1006929250078959751336186830552747357389058,959791908935467452281365962630668389533175,
  1148537489838894721721605249629283776844573,1272047103878448973143641862347568179580291,1930684482425828014503396436375408405225438,21058665882280862118906286621020683471061146,4754338581645332556441500409896364975419365,2897944079695742597966546166884498313851135,
  12346793364291860048366590149429359618791128,21060762114960289865429274813575705528676249,4017645165663904256738760509526807766073551,3985070644840467079819834256116474411172772,10786620919229226310859096831809124255801532,13271437970703685769113675533751804722625152,
  15575050545778839277371952418550121789360737,16195704623390586446776715113509605202237802] (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 21000 in
theorem batch4310 : ∀ i, 4310 ≤ i → i < 4390 →
    (Nat.digits 10 (a i) : Multiset ℕ) = targetDigits i :=
  fast_ok 576 4310 4390 [40393604507042522181197533379413521784691996,10003125666209950993492720811000373737600512,9367968557238832309174966217918370496454437,8227261407986454994401569078870058229828239,11797451017285802010149721779907851582244695,4902777984964843751714617618140214619948889,
  3224437582194186884525173707976796012606066,7174184964390638309846201301097479280993443,843817823530104932501890271896873232789415,5005748948923662684206721138740585930628125,10192278810532157887941781561674563323169007,2888440621211285730192313691554616440088546,
  1512779048829340101994798158204873136008834,4678673319473179487089148430171160321337499,24954095113231575810299726473742810189443793,16412268498683917198451372377592838726376139,3375965580255137364971205216168701160724210,17151070864274894576623297642562602661134537,
  20381136361797479497226350361338103495032963,5530923601785335360534483977477521978452513,16398245958273583035556614702601176651205931,401356031901285766061241746353929967499976,10004879125019236413013127794959111487684756,1018689637531791186967744676247106616422,
  28899586315154221102389602495764333964456158592,21786078497097830629112540979370790185102465,65034755975239503950622234719336773128924563,17934010627655791392052138690163567707910701,4719502796759496301067109789110035970667363,11457769115565521716952235231135050003236273,
  8922960176895348982561104100809735549975816,6281884197445349296053219593449704523339316,4083396507504329183672316111063485843474499,45912870766534733898733972978933381423677396,4776797804390347023638248204126482710426358,9520964683191583857665505258786569720554837,
  4666152631626216667400926325306618139195918,44357314971041550309779889176894364136327112,10429171195928656434387460199405234925372537,4846149815863953229754768679330665276191199,10605915345275206394411316026985511810906916,134058514946721965482506602208122533694150131,
  8867159243623397758394749369103244688235695,86364460547782748543538017565016661083347160,3071536031592196433259232334993093988834668,44080854316065277812349371183675268770011327,21501396598171575500048127308007905975136987,4837659057673287598723774074970641394209829,
  8291620998565167561552453731712748272625275,11381745798243039106623106667511310264543335,4153092593658164013090134724863039060155810,2589517300567946010481457095935620792299204,75623543485418106287020717922753235275582474760,10128284289207937715508792225584410861543437,
  14535513583838221661476743115907416832373267,9588878974432777452823165840046611583001647,1651250215269127014708276720875716316884740,1216771894807495980929107149336548821569879,14478811192024755702336954190438570051860414,2079524788440302553467232542601437911169699,
  18921676313577114775211752120595589695873582,10499916060495947901362890217535257768060055,8742515301984803771546363225751431657634877,4640162368263228686196646651049074185627940,45353016567504936689196484622270444450015712,12412897293587823400706339174220637670536348,
  18269226156590249163177988458319100142041396,8923925899387841496470732574973237713079968,9113929883934821179011487541607462355716555,83810393845430492692841231277854364768427792,9317720604836493676491503083974327761653515,11277013590138286846936057809959683105168373,
  23705800154991525895984516211919433728766361,22208275756018514649938342354817127218143382,6602134402082162085049025808124298637739675,7647498736926215688986385891407783534371653,47651564409177523396152713118560263713615575,20877728255704282851827923022119685564479440,
  2477386773379320955137632882460561324124261,6436439308977199387998200166010023091304772] (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 21000 in
theorem batch4390 : ∀ i, 4390 ≤ i → i < 4470 →
    (Nat.digits 10 (a i) : Multiset ℕ) = targetDigits i :=
  fast_ok 576 4390 4470 [4645089590074438390379001895646688014713533,16140516825143567853448302693773564932349900,18604192531865189086233497330307241820120878,11097015631253595508513894844262062968793170,11470261164329995179066928488549002928354796,4979132087978354285172908707073650474871926,
  89724832736255354918780383100881330799712394,35109953643891080496353199581911821184587995,43099357751318956982822566727964981907308444,5167339231859003812070171207002020226588520,3597915733077462285673217957365217645513777,12979532143617680727544987359486189455374880,
  546012090284998924690503915337055996560247,93145153770049527741467098409206402685448735,2254434515372374645397918220902321888353116,5722233431137662178380147467825856592912075,114843825171075703742443916693287025296588729078,11738533655441234848567848120649269540572395,
  16713535053540936743761045789708115947470431,14655173050411602841686027273170065354287017,14990671251844304302542760324713315266911670,1896686840588495000462239136954212408134723,579267788189926359456930451720814293955518,8126130426275794242947130936813224393581285,
  151315423305279968482164656686777541936357,5004469107678988943294777467093277793413303,3102851159091056045898698060213888826600550,2657875994090451962267488713095950469293155,3923148708119476843830545675012148145999381687,9072363107836250302143418228423950854830140,
  6847465000768238957259317035185083884220451,23223624202446452121117659882605341466978963,4383887941880723065243184498497507903462300,5560698659645884446845200311704174124507079,21683401105792573429127216508381600049543439,1132873332535717650286107639907718315747134,
  7626989842077863835670263476933350008354273,3827375641006057190004676447675531054060542,991855939622032217752223565706246755926809,11479825571130149538220444755617856207735334,5152972430942515854832214245637194652096285,919772023379503655701671377656411563266237,
  20286979317646230675906390277925131635357109,1298554428564578041537820295067164034790018,5897337071738163776653294570910463281079008,16465735281122267277325083290340665374098908,4282689100581982681611237266207286608179617,47623578103233673024629186499669911537657080,
  3885768109491785572992503181773591424945077,2686684112205550070716470996266146090509636,10032671492939491820508020656187524816840337,67442395992729218913752435582105867882306655,877271656844108463500014573169668886914662,13203327205191494108136333061707102324375471,
  4984770826744904684374666076575608292958125,4390072622000439957377433499131087168809895,5994337988687718274349148608694170053253655,9610120156871663280138178565274056016451538,7412589660312549638377651359503752206413210,41825355823780729187307756251113515700681225,
  7900919935083221321181606126764698781737826,36351668842210658449723795438195677775158587,6836537357072686229254541446139702387359283,17077019588138067294856310265089303490820397,16239294788758125777094986605163465755430980935,943808202241450893908164479337619808612285,
  19811986777327423647044069654214965096803014,42381248326011732054876193517572799642912419,19578333889288968337658385075175402771968760,10822467769947368573377139369799471100599765,3569747966683430241482854513469723230784176,51384175724059526169630237778466014770585561,
  34534541812785946735031850473239456543883847,78233048147667500362510438851400778559819566,13210871577975625040673803508384791721086153,16737731892025934536539847892542792206471075,41988810012088426225636061517117654531377973,19945560446166687011794282837206944987434272,
  20596478225696767601079436838555936513611339,14034741532912870989015935389359935748662933428] (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 21000 in
theorem batch4470 : ∀ i, 4470 ≤ i → i < 4550 →
    (Nat.digits 10 (a i) : Multiset ℕ) = targetDigits i :=
  fast_ok 480 4470 4550 [57193706358215070507164310183744972126674474,26689986049962112981693687775230502850710161,8522463680649003124340033560279582944095316,645199455377074415011217957100411190751193,13137714088207985086977285917089514795966953,45907903305246455438224983015721066188115499,
  32992896174244832913973253345885319359896673,3508013241981555188441908055598598098067351,27752166092764290529840899938841599460667916,7120623260932837539009324171955970629240138,823520188246158460684742677748083258385148,1769471372366462558170367207845509418927370,
  54482155795171778691864640111104398114969385,754711276622606044946133464642487757475037,29446960645491886420289928450077385355652855,4032881297483498302322492565370683508750452,28195821642349585464924537006306015456954352,1280295901786891419105230664538759731115152,
  48116435660676400218273978074629268247036591,12507519497475517226069747828212761442810284,2982268318511802186607846245795805669652669,44463451411877541916904176652434270108074672,2610633986910071972156611958331480801143210,1614650845781000516148006539403892211575093,
  7647273540342236697896413077604558421547798,816077304679438077691161933413509005720314,3703159398438589784485572489107610302055957,33581424194075920376452636419023511278010896,5328584190682191776693513185250373048943316,25320450804965590007885207267450987505562164,
  45753070408237858252713361855678200001706894,3255169009651569922780516406131882924020513,679927578670572652355642287360850734552814,27883528001586341491516940776592504253580338,53895554354291205488147301404015324868719410,30086445091925721540146913673504072367157030,
  58846322403368299188402001258906805910937884,17311962033080119946713432269968325751542715,646466944308490904951002377935204322038354,24497131552616691814585318829660972866171609,50125224499296134929170428016818805128549351,4502622233294309114094453101625629117930349,
  770769657134314744271602051379638337127734,8665557916062458089493929189493632278195877,19128147322297294518760981285429281683065267,5118976190580472956515015948836616256866049,9252643752218244222276110068110675131401339,11922383021203190473889428421540717081842837,
  5502800057279312313365417862548769951868856,10210414875380612394834394939028413012126058,5196807604394498704170771846424626728711848,54329186093075154651134888902779700495067938,20151713979820531273726385524659543761357401,35554488192666876475280495089109182365317073,
  28782572459481605398838004600673851759059688,4670771525506431022101189691556459393453740,159286313397991697373346570412440502996440880210,9702394931218917862733522220245068699320879760,32478418028483062047504455704454050926429078,7585201354965715763793604268823382711012951,
  2902073992721288298748008279803556220480663,5531210925336760110644536450453863350830635,1982989323030250343556927674671102695876021,52783411737310024011209602822030131877843773,84452304923895324568977457732796173690334725,24266806598185322983636760887553801589923369,
  12357611438844709177674729632695213708466880,4022137669412795007527441867417063100340522,2697022445735049886335608908555825984203615,84232325737927479368463098095822469904597212,3384592184300659570802236162402580525640167,10194166442108359991904343536114888910411748,
  5554669714729374229421094835617526792858775,11034079349754691877008256420904647263158060,7400654564558219385741341127048814321303208,27771549631280345809364450048889523869320059,7072846051395286661669360561001376589261282,7425449799307001317402599414882075539768033,
  25067154104326152549490491273299983733763754,9901132883649253816366924893465640760536919] (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 21000 in
theorem batch4550 : ∀ i, 4550 ≤ i → i < 4630 →
    (Nat.digits 10 (a i) : Multiset ℕ) = targetDigits i :=
  fast_ok 512 4550 4630 [4792862767588514314183318251486738604526878,4849768230378402613342572162353549114056007,14587634856615468985018540708579712120159042,80093646265088612956951918705604260286355087301,43719748770364491065696309082341655309373434,410593423245822073639474816012592070843277,
  1843803226656006784693786401099401093153092,27308904017898953879756353963192250269357110,21824659815708676470008172722468494709236697,4754396810843513772782270126547748196196224,9073934896396384055002762611959872475336996,13595356314299459433727034464444667721959073,
  2232763222715085066606646513292103569310610,8750538941718494566931223899312875607552494,26367251148973085171547251371298667459403154,13293560083013682841888360675317450492581697,11677552290870267380798482564021207640330552,26843015190006065671235010171215246229236633,
  4410428903161111791263716806515646338974187,65112198937671288232543049386298647548560834,6630934097549855733145892848187726440324338,382881459746724865828920936749991766658124,23170718968951939479494264692886604566039250,497309374685131925959850657136827162857684,
  21438417390289847852675681482826302171060346640,29006931378410496736104581125457506290915325,4708780715370910000749532881991231284934326,13193727547102569524778942027622530699147390,2897284606637763561002782911217367287535657,1148834393370710773304626204923113917742872,
  10655445715235245900638275602915372954983678,305722887511806433810281885185922997567988428358,19299018875260133807041686953181246324526773,2801507474976078327738396341952562895586005,57083323308795535508107281888918621484712205,105073733375785758508968394822977429284505125,
  6201547031557731100250678088513550478456878,55782467515598229064465719415568316141661438,2957953272150726089893518786047380420041035,3714971992069090069201018087341783645904035,20210307039774485374819916801484868650557245,26001010214817553377156466212456941696660180,
  1848114056491724156342035232448775008838820,20176757753571262506812694982942239145594931,13779962440708365880053907958334989588849923,15706721731319447226690465425639468298600741,22871460859883929093337446521517292620344437,3426021171089272951495844744005405003823325,
  146332307026133124149008344409361371936458,25860325289813075309011527832921423393681586,4578462402880922987772135702094921614616260,6199314708078618662157806474789220248339345,45859802152998220775191941210422947744435724,33534030547562176145597608447343335256995356,
  9074895285402491964580621414022591044645361,7066922698057907761580082649620387117405267,9316160676825075723192569711176795815692420,2841088589881310331232009057889043940910378,3296758385758052452585226185980121324575165,40049984622084137197080153199407475436281142,
  41107213629123332064776950344744735866055151,51024136286757169185972387830862070749818684,7214486679787938535113991230654865980140588,26900393471602872359362388252550691108440974,22026041766486639927521834030858412330481105,10112649367871217620809335567834228584954108,
  11687188219082245022086924288925644823593420,15356068290971073605340140875902507787027329,8587754784122936465625215669960771952371055,296335601367503436751162181696503459030818912700,7295309045212822694577142775666668158133415,1491801265076144992234511157947361617943911,
  4016330262966182304928065542062039047687614,6407411403808485042288868618042355803164867,23661298070580051487537320652855204338608442,1098766054552166141849506133182065276760175,4653251906592457788842394301596113792779541,52291663003891349228841059531345619599758465,
  50905560835114772630275474903976782246508173,5856388972711977894664865758233830862036474] (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 21000 in
theorem batch4630 : ∀ i, 4630 ≤ i → i < 4710 →
    (Nat.digits 10 (a i) : Multiset ℕ) = targetDigits i :=
  fast_ok 576 4630 4710 [41051285099651234046983992217845124127945872,18887507884605806102708809579116358118251114,1145559923403682552980593022187819842858229,30395983367568321696357178895214505941721382,17342138847609352549984877949238371431586057,88434623952949645005758475620747589959259031,
  35186273939931223179334500957209833719784770,5136427903546123559297153654919831857532851,20928325597848735806329982704013926826399569,20736022765519963709948383545212454246029048,11987483371836035458448539079220055895770260,22894589453441937740618400726584433662794092,
  34597430357699096480324940292724736393725611,3472718534428931561843256087367431236617101,94915989252676117327123358196330372987960710347,41134591367502319763790060694376248291748985,22304767881472247571693710469991258875959129,13094735511114551875932747736197356125702925,
  37182801989142760480343768242389802857351049,41905259099673994605858918419794989497055175,9900531262156973115603336896676089300877440,8031038935050405288824761740245952665466888,54534845508366874309829197999810208176880639,17681467538653746382270833818559824484827998,
  16331941420807117635122432655652268741099185,834364024137238236047820994180191394149036,695171302813007195486803762449565746153225,13701086739864550897330911840844298566209336,5790952094861898703108443687830393955088071,3319352675809680711824829570542111191755007,
  18466462464570910509847448866459944182929827,5485137889221887124630797455051918849056753,164041792436062664994531686799504984806693021,46539745269255226446135632392308322552829011,35066525051302325094747679657601143533249775,2050083750589933826292756988197290238624839,
  2909413620387235392089176397751419573420397,10024869012260420300038842219679291186994657,15157625091654932052110672802177084624001152,9343292096055189035280282815446295534895729,55142611086110561300632181898598941575990688,44581798447066846502175446063767553111086531,
  28781177205342724978776776776626404939405377,4498540969935241389056342457405061299503882,89895956067010886346954594378285862167494033,22217460007967504009084642353643904033851483,40173802784573262144373299030496592099753128,41208792812645391302279997745463253851604839,
  13736365477955905417043278377969936218741035,3666451900223232700394694156213593689639942,243486974237692159113881365395306218095573,6827946364436676015475646959082177221424962,36312450916888825489833684347104639505104196,155021481339879470298269327847499021896343630,
  18966288839041404395083198678246936265595647,44373040387472982478989776554492149079471036,11581962013473937363248388826160504112372768,516960889269994805851377925516207574119959,1082807846128151094145565340691361280437087,21738401752297616375322047661102365919285375,
  2772581994175722525171617322459654553861448,59457659463826313278574048360160964331087145,7355834739615789445270546583558365815711635,21909433793317472877555513312438576616090993,2351865829590086853182251586367004031939392,19306355288079605173527800817031710490666278,
  741387613556399212327481247942597981173735,65181761258567408556456528731593142006688122459,36707468480597211557749448575842293580492782,11163489322716590664494845079764504539238504,2330117973065334445793619792481119184075920,15929406522016022760059350686286085911191283,
  17761497341042235009858563699376597067371230,15085526979624606368793874956004601512433440,6955433294862468993436130056331288436945673,40826362580492236033408406555132677933407011,14650582992245231754641130628655667395807098,11066624723882666708819854314342962474736197,
  843657270728646620926037962713688666600340,84433219220336803357172532691692029174391958] (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 21000 in
theorem batch4710 : ∀ i, 4710 ≤ i → i < 4790 →
    (Nat.digits 10 (a i) : Multiset ℕ) = targetDigits i :=
  fast_ok 576 4710 4790 [59259226365542546369225334733787501459691653,844271543589683075815289811273358658666897,1625061624089434754392443027687472725397891,19587056792748914514757126093997881442425100,9737989654305248263801495523957003466676994,48553967183076991406417621021900929676183041,
  8859739443901443853991805703092561623615112,5740460970623553362372465071317215666733497,69240831979754967916556312023955339446493205,19432608555890988581204583067366929575422808,1909550077870896525767600612076099704501641,38178614522106960882490762957026848372294552,
  32470035464554334205813706918466745529679017,3557518160998099359348233845259604986215358,1989009776743170345163814188472105615367543,18206218292238595109507689424207498614711235,12699512011200957914510018929758607226872605,34010894340756187011910374824470853119260773,
  44683021592752787264833943684291549423954193,22887540976028454778951446742385059634635226,18017224376087190638843412189088051328543975,75065522604820579186272213028139873399615233,44329233661461626958459812446186097816221534,42331832800141458907562035756197832950462172,
  89057331800485956841314118018725361579903320,18577900011221796071798498602969731740551028,11770093902872086298666925758100199689203420,45594769039670541137698978769087702996584205,68227285924296378442553515628367778347336637,77649401934853225697040623175965713362233146,
  8866632164836426696806186468013245317848268,204191845386373881680412925937614060904107655,42736993741428186078767922827790001518080373,56204603585073954657892946578921835455263321,3422734996932811824962798362892758890008803,20135572044573504360919499528634578877616442,
  31327531541931358877567279735255345678985695,18560110406210426985490619736602554938320527,171222436180979658564355437011041377416362244816,3941135147161860668774945128429891891890448,43251168072499409385041000833176634760626477,54944753199673288455946648179605108443276588,
  50715282964763398723126082175608116525422030,28612003782717982265149528445350581723393446,27251257750611435521553587708194891315092357,6074931862389980491576986893352215866648106,36261205036381394124833781937250162313946752,84241967946385832175161392549687730448428115,
  25246430058428160962068198724866199938152844,183043107265993449492927870971004810600848328,84180794895443698923977721177130251162512198,22048565654788037584596891430738462083417975,4656449542707409460309997811773181738000817,22574429001885384773741544666832835252727499,
  49321884816763020218056350108019935947808366,44302091657901136969633521794260787982209282,19443305160532601846970779155177341882722195,11768738632284994985815520843697096697504931,65889926889818902430441113978683425093327998,4945946351926413227944706062460113066739807,
  10997417480154969490532631732735078860641472,6313704155844181751455537529933731357044694,45045437766730664584409080929220749134113448,90007294960326254503132879916612754677179520,13180170909535314377303416775725710124208185,41727554164173995243710571655093378553645270,
  3540413888622782407138330601902512541916678,45843913922327178990568784362099949603508470,10324500989790933734159482034061983562073689,5783737035148843707539878510720854710359445,6043253029632542899169594913434098329962541,47234740341125416860631669060717773144092418,
  8792967802492997978660267769201619454147488,3164562668879895477346936127180096849645815,9575207210470055037480086251293874166404050,42009561736831216315676530896435497632371981,7620370695942665248276096150914956147933506,2985545211516406714768287831563958186635740,
  66452632918677795194323869369826564216826465,18232947038936162521531048313046406425060413] (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 21000 in
theorem batch4790 : ∀ i, 4790 ≤ i → i < 4870 →
    (Nat.digits 10 (a i) : Multiset ℕ) = targetDigits i :=
  fast_ok 640 4790 4870 [7866870215636222660288790238307081405321124,20493647741510464034024036027329163554713671,15327153715933925109929270216359724948356369,288121096795308366113176102530859454480105,47770568762480055674936976048976435853062882,10768536961367940969395045734322369514167757,
  60326880196171501826845085076806081210850795,60592764871687610542257905498172564050972187,2891469568468525810778630776328270962580716,137000735386489362569741706501435383217052302,8351284182784616038236081034647048838799210,27179659498256104749161706132573875363489450,
  6282338020511505188899469020074997118891560,21890242341188219784131349452021674297311672,8524354946489446626852824878877450146349193,6834811577453118870997964991153034436967210,33842669831541268062069954242023403689492190,52696656301071526226733357391778184902777769,
  7509739153618238709723764215430200963266135,54952220701014641141949686701211249465303523,27461732469032011342848961522425191682359178,120983742888783053192517439661773943355305647,30756296132201016845747245139196506649759094,105132977094106869597781703835765132642929158,
  35291850042084297353948922238997824538835460,65531866165177889021318586931448664725153701,85132981214984661487410956933464462520111484,16911457451917728496571871047837661751829814,58694301566003958185070542502509308645391375,23374496270209721446071163969055860470216815,
  8314665532236612337068688050722647933621474,13316639001375313768569167176188977222690622,14283626292119867129906923598606802585725832,9408474617166837744722047605436129545220570,698790047659042748308113417814451210503113,5693638642312643005577635854696034684507301,
  9455443914091013389230707283891458355915828,2943946869784846250797656727069075882284975,841152556701422271640990589377726539738879,25242328532214726732206960263003655326029797,67034032101271931925110912611770185620182610,5563223544480545521119823874331431046182443,
  1625498071636063504528088687902346356034350,14332099765065370325940641556685480679922277,10422180708504072183902212622003864717823196,504680749236020767436405974364082849863140155118,13974859714126491296997147753871108164862818,14316483335644601006599357500237294261864418,
  193786807732343954452199327656392681758984358,7473733442075766016311492956397546258113572,4259010680422777425081464030157434436859415,4207784170636590549348740129125817958524759,49454252190124255201903433052403019959277148,130883014585776340354623186676361505641489914,
  27512784519158096893335491692565964488331737,3124200551187498474511346355329014590889756,7196020223325972549934300107382959494610593,23762832688516046119463645217423483678481953,13852082235635218676415012375376271455785636,10848532179392942250924010299441640109702417,
  36627090712668104389908941795994615663769501,53956776087676968140131570153769709400606988,14615006485064574331988339766438564344189018,118804254283476056236443303122030144112191695,3306386691710571150237178399095208572803194,52753305011062874171621923424859865674062868,
  15616542089216580500184615261776543726042666,66243083414494118381262843324278073918154708,7879184339676357415445512922939657798646873,33126986238772987106875267289981608930065280,9674827544677991512530081171063829188080213,2559036301336752586911163206299742144161895,
  11277597807817186611312499465392602457819897,25074293482521332416666253307900246617060700,9683792056617324722964200675602710822749998,32797741901056163626575921429908224592398657,11065373097084087012528166913950838684388656,34248881947692028567079082035018000288276694,
  3659454457486537880602802581415260957523537,43556759576912846256406182690133099820418901] (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 21000 in
theorem batch4870 : ∀ i, 4870 ≤ i → i < 4950 →
    (Nat.digits 10 (a i) : Multiset ℕ) = targetDigits i :=
  fast_ok 704 4870 4950 [61948750044723111746660734610930542610840350,77906847623366287719890073647784835583916209,81045848733063916549178080659738544773570325,174985849580689801400546529250642418452007417,69582378153423138666285952697930699493202095,11481819320321453128471002364472629364079712,
  21742732162527017810575500246685276750237397,12605727327661659040495940291762314435667600,20123360400542352627033620257867124514412580,36946148147605943646735885055491679336747500,80114305542597310798333688036003668388407817,33676923956099933369945673804653952842038295,
  12478994653756485008905284347606231325101790,5157359679705887274547299693056377520635442,25679544245725374251512895283844237984639118,56181033618928442471766797898399727918850465,66667405352031580254126454848022558165114739,85211736743851109874045069481367592111940285,
  40678726613522895042081228552093010958951319,47429531618971804480693091760104712886100974,10393813219321498550642294203781072908002327,30335720222494602149318822674353205156872212,2223593143903986253166246206461548914340733,15454874260963835710359891803193251648427165,
  60551300348199296543089376479248530513218969,74276756096113982240752782903064745277889905,16615040142483010438274705216562980239594759,60247367444563441966804166582417035819129832,76404566305291960108502935270052260405092401,5043707548873004533868505995106416789714014,
  19137951345325374032827904318333734375494885,34475458363751064941837337356731723317210790,43037650006358918759161964440181165646882740,10037574644875191916147435506082158314393263,52252533589553629409366832116735553853703043,44334287422556371667122172841800711958070028,
  66478948499191355916338904883874680726764995,5381550531679569804577184139913629540882139,75493726225069408448203441691766905898870855,9313479361723202002141731492605750786660201,20485284020125088643562792447801509195864760,24246822623588806147972398720065548286803980,
  18816683788045857408616144253915920316100916,57706454317838342482090950636374809913933745,9360023050817758565648130302897353950320108,40835905171430337021580387133473804367755084,80356080509574529512987980955634853126782457,43226169081782911344087871105523173137758792,
  42614500534819388317690391406802581747252824,42533100843562911850863785920681517420909232,139043962667069401047120283120816401290267447,16225086146318578442790090142987580923684616,65904969475190560130874034207387323574680720,56984683520013024125470857941207055772363283,
  21763467089030007545563091505920414892306547,168561763733229230376765283616859328459521892,66689450387076572636255035881671245857769155,36072062650793139205943633872197408452736022,30511040257492173679444020657138958878087631,30999848455843947314220370854175581210030414,
  51567286838610183813600387207679993793750398,66725040665694608008776588467218471779164900,19079518071808583351787838185121002547475782,42350682888199536416966465928320985085153287,10308794182850676953065648395302213916185131,19003060198143911529543447982981902286952573,
  12881953641521612958467109817179639385877035,40122169967733986803587583509814101116033017,92811853444823841551231013492829635574025137277,34603027553261746043938304613183882230260265,77773380899534754533498314887709692342338726,34831296298565735541669262386202950533851597,
  7141727356473712921604667044413186986746885,2320157258332524678062640572186092271221705,78134437404885034839906895852876065451351018,19029625959510022138396567206720567095732177,86981259622705998228287187659129043159721818,20703273089854138828648027976458545769586934,
  12946213517712203011507833525090184927013147,3865248447800910035422223645882288970732229] (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 21000 in
theorem batch4950 : ∀ i, 4950 ≤ i → i < 5000 →
    (Nat.digits 10 (a i) : Multiset ℕ) = targetDigits i :=
  fast_ok 512 4950 5000 [166414409674963453538250419463646728172009707,54516303378693283406331550021778610728011948,13057730917864156641102596407843501110204003,27594297816812193124169430710898239763466675,42851561926275881557231081391063880964461016,230514401404342373824672599651302109449913015,
  113577841189551075259473466910691046399849588,15121706826555783307864814767984469556317022,33145334021249570557500418408319602912015349,12767992075537760696402160356645552013065456,57914525210513023922402841717626726805887755,90201152026058708148412674971789034585759730,
  402267039269092610432546821640958661031234239,67244723762792571873592889418546319133314500,2069430245448473524827544803861443576935627,250532391428507619084328004320281562523659987,28962405066233652300366909582239041707671917,205268654298073027964283062297663466720912221,
  50253734545960359926609513970178473193155598,7998298332380621766375438577413481747523402,95789374471620199789100313769873480479677890,40611017585007050388985542343043141829398948,48574611456202968924699305330256421475504256,7248349149567209982791744048934856415584076,
  27950996999347181034643127196896769750892120,11716972607083625424687920517879439034452438,84612726887419280737155780981168259841388647,11915096484321027099175638642908253892559818,22826131141935936434553012195591430741609050,53833134171020906282376337831664309419727,
  23291446136881268472620464893124471290594204,24014478117656339887071761730175913377873070,113205391684229258378001250915248613316844293,222104844730832397729733185435160125930081593,4758805218349905557572404368197396530079547,62819202730286915024853972817724019900708198,
  16309216484843294724682447496742794271655217,5415426126766694963818106788953612067178527,16363494494201082777460045409512133572609362,12267730615088291433359390958301380498556355,106297920890873001091860344111364354854025954,2989443144883668534989129393743296073185363,
  24148837290656560051081712277355671034855885,17332812793472693740603532490800380535055248,109981127464279661611056725167558596166822907,52609169722464357742353682652923897435075497,27516617503486672317729676112142223396939599,19191301020411960697294683916004639494727150,
  537752212130080856277354270585358352383300,42469780293626990343834926675212757624373839] (by decide +kernel)

theorem middleCases : ∀ i, 630 ≤ i → i < 5000 →
    (Nat.digits 10 (a i) : Multiset ℕ) = targetDigits i :=
  (join_ranges 630 2870 5000 (join_ranges 630 1750 2870 (join_ranges 630 1190 1750 (join_ranges 630 950 1190 (join_ranges 630 790 950 (join_ranges 630 710 790 batch630 batch710) (join_ranges 790 870 950 batch790 batch870)) (join_ranges 950 1110 1190 (join_ranges 950 1030 1110 batch950 batch1030) batch1110)) (join_ranges 1190 1510 1750 (join_ranges 1190 1350 1510 (join_ranges 1190 1270 1350 batch1190 batch1270) (join_ranges 1350 1430 1510 batch1350 batch1430)) (join_ranges 1510 1670 1750 (join_ranges 1510 1590 1670 batch1510 batch1590) batch1670))) (join_ranges 1750 2310 2870 (join_ranges 1750 2070 2310 (join_ranges 1750 1910 2070 (join_ranges 1750 1830 1910 batch1750 batch1830) (join_ranges 1910 1990 2070 batch1910 batch1990)) (join_ranges 2070 2230 2310 (join_ranges 2070 2150 2230 batch2070 batch2150) batch2230)) (join_ranges 2310 2630 2870 (join_ranges 2310 2470 2630 (join_ranges 2310 2390 2470 batch2310 batch2390) (join_ranges 2470 2550 2630 batch2470 batch2550)) (join_ranges 2630 2790 2870 (join_ranges 2630 2710 2790 batch2630 batch2710) batch2790)))) (join_ranges 2870 3990 5000 (join_ranges 2870 3430 3990 (join_ranges 2870 3190 3430 (join_ranges 2870 3030 3190 (join_ranges 2870 2950 3030 batch2870 batch2950) (join_ranges 3030 3110 3190 batch3030 batch3110)) (join_ranges 3190 3350 3430 (join_ranges 3190 3270 3350 batch3190 batch3270) batch3350)) (join_ranges 3430 3750 3990 (join_ranges 3430 3590 3750 (join_ranges 3430 3510 3590 batch3430 batch3510) (join_ranges 3590 3670 3750 batch3590 batch3670)) (join_ranges 3750 3910 3990 (join_ranges 3750 3830 3910 batch3750 batch3830) batch3910))) (join_ranges 3990 4550 5000 (join_ranges 3990 4310 4550 (join_ranges 3990 4150 4310 (join_ranges 3990 4070 4150 batch3990 batch4070) (join_ranges 4150 4230 4310 batch4150 batch4230)) (join_ranges 4310 4470 4550 (join_ranges 4310 4390 4470 batch4310 batch4390) batch4470)) (join_ranges 4550 4790 5000 (join_ranges 4550 4710 4790 (join_ranges 4550 4630 4710 batch4550 batch4630) batch4710) (join_ranges 4790 4950 5000 (join_ranges 4790 4870 4950 batch4790 batch4870) batch4950)))))

end DecimalTriangles

/-! ## Certificates for the infinite family -/

/-
The four numbers specifying a region are lo, hi, first and last in
lo·10^k ≤ n+1 ≤ hi·10^k. The sentinel last = 100 permits every k ≥ first.
The two arguments of oddOnly specify lo and hi at k = 2. In that
range odd_count gives the parity independently of the template.
-/

namespace DecimalTriangles
open OMA.S_oeis_a069601

set_option maxRecDepth 21000 in
set_option maxHeartbeats 50000000 in
def c0 : Piece 3 :=
  oddOnly 50 52 ⟨15,3,512,15,9910202121879198698,267949988462024689891056461959286553303295149956325405,2186268624032835220364065177466331950600792565441973164670965449688289185194609160648661777991637098762088446710353404178119930219267956698574135663841264880667425859678689615217422124927551407235367752343851253801597781602229705086196052910680967692690519267241147,1642920996200966305819238192246801255789893014393005952575617613313603569449591435963570731261239693363155496821155874303413871450291520464087710915364093581192160177425102158299848638508433039618233124327889368241371864239285907336317732142⟩ ⟨25,138,751450093105020116807⟩ (by decide +kernel)

set_option maxRecDepth 21000 in
set_option maxHeartbeats 50000000 in
def c1 : Piece 3 :=
  oddOnly 52 54 ⟨14,3,1024,37,97858535518345237,24303219641643669924607637181512842058120319504391,11638315083775024622175743167206471236881772447217235547323162303195390009952718784408276815810510642991588394524331269957691643920707884777449644212211917257228951673567930136361448087708853297443707833311307867130485079334167650465197423726678993745703390436910168925763205210226623193047451473769581762079,2277311045115415488372257652048576358463011263682089332782759692732202378949757596349026498656784472229275457625758506829051407044341668510853634584792742709488821652633568367182577809370374249564653289766⟩ ⟨5,5,677232455496168809030⟩ (by decide +kernel)

set_option maxRecDepth 21000 in
set_option maxHeartbeats 50000000 in
def c2 : Piece 3 :=
  oddOnly 54 56 ⟨14,3,2048,31,56704005930806724,28871371495297774245197466753396570837078954336278,10118177563993862425768899624503435155428190665319198774063158808191294575035643945982199814387313563179748060571139153485415399409807915904881728000878163709659482159125408217484606649417546216290498597200755043758992618067165882219512517148369144860049641774578376831053890767668522283889064,1778523472263050613743487870530831975566875834542222968125708155586475013246103295108643475416581861836518121658448901815653289494219821529585213706230697587266599967099242841791934395126429176146343505915337379290942⟩ ⟨6,7,603811343994910089164⟩ (by decide +kernel)

set_option maxRecDepth 21000 in
set_option maxHeartbeats 50000000 in
def c3 : Piece 3 :=
  oddOnly 56 58 ⟨14,3,32768,43,328859302410504778,26496029730644740020489473303943084552364606205957,71605596485325249583453891035887257911995001895575011408460041873708064342097783609209430609332768365777329662545995275744822030064297164161776320281664695777397478069745408379853278935547102163719195242151683661624766925765651440542076473008495878609671847017907140070130199279692777347578912225248271339573866725844999,2432205414651989052567652322526179629576879320239027249101644423759233096301933151723275664490043291299318177879169285447121878270447542684670786242399107821118606217231004270249880535492215460453547754216932326148710346479751101819118160859929330386122383273456301⟩ ⟨26,150,751742254753065720393⟩ (by decide +kernel)

set_option maxRecDepth 21000 in
set_option maxHeartbeats 50000000 in
def c4 : Piece 3 :=
  oddOnly 58 62 ⟨14,3,1024,29,161702487712650839,30515672324706096367652593328574986761413534580747,20925867241626167509493816888209389469696732771033466159728572541869696735048776775316277584488537374530352259238762770778666614063110000271800890880351949930817409606841195245095455375505211404069487760931559918490647054535483601392439968648946912180391660668986225820349419842915677849,3256631211531486174031727944032734913927075747617309484965643200265390763396553767129721440242886626563614799489333784795240276762580619688211592643195049750982853606111038059043457761486005028406456807716⟩ ⟨4,3,760530466441297567439⟩ (by decide +kernel)

set_option maxRecDepth 21000 in
set_option maxHeartbeats 50000000 in
def c5 : Piece 3 :=
  oddOnly 62 66 ⟨14,3,1024,29,220653008173099182,24211541141991642512817753685074177878656486006796,21018476013158446895525768971015938123555888372701406633361114692753339381475855305323621246968559670816978935020484956568016781998555657876075742166702369084893513519602980204361861141697620947545546144444412361308883469143482092763997447052349676459398452324686855527436035901546792724,3173965662528866808002559772949462229458893925543534517433223264126573132494167980067691936291657720039097842293688884363184097772362253342456681511784348518247557831035778728604066496980920796719700836182⟩ ⟨6,7,742159135911621631437⟩ (by decide +kernel)

set_option maxRecDepth 21000 in
set_option maxHeartbeats 50000000 in
def c6 : Piece 3 :=
  oddOnly 66 70 ⟨14,3,1024,35,276973349242044064,21836489499346437677861836294620729092146573963268,221658591417942366952484723520240614781995412742885098836217953637997179471561905208154100565418426774070800567647059309923045834515295875225457469065936359770801446419024451038289390632307164135944629515050260487102405776804974893259895141728048303064488598400423370869599626387413022214699979683950148,1547603339085754073924901437902151421916776903012523894556124424876661371324775212045915330792751600918944828929316995998567659411035664084292586645352992244937661367062758793143643256670768305817475940350⟩ ⟨5,5,640705430072905784651⟩ (by decide +kernel)

set_option maxRecDepth 21000 in
set_option maxHeartbeats 50000000 in
def c7 : Piece 3 :=
  oddOnly 70 75 ⟨14,3,8192,55,740287277878260397,25399501969360535880143159335678620669460344774664,64351278231976170643270200718268545987621247186676092220215625695151777095472716417543138410552577538505662864676038672570770268428510007309330985104121322019779038686676224134256253550069888499903729218833380365274524542451572783809904362553924891935643240877038491037290795696733015156197323745001757713859329305747758913013982573207323620,3533572138904243974928050007791659143817285241943017009343290002843116446181153699320141720079960986819071602981375581666164414505102667934145221041001586912766194478014449564872904187277203962604685040051615634982866296031433644221785414833⟩ ⟨5,5,640559647749508652498⟩ (by decide +kernel)

set_option maxRecDepth 21000 in
set_option maxHeartbeats 50000000 in
def c8 : Piece 3 :=
  oddOnly 75 80 ⟨14,3,512,43,331349055436628707,24851260454902877224812977328535089046950200250375,71532698009681855689718121705185702644160577957636653327428176534431058541034951138425112254425356043218768664615509946122466694004346525523798228074713132403423058766914600745057842548138317249623658840117523712662753297580358963827967594679534050442620880534614550968312300365333641129434976411157387637080441985622608,1862641752376009201473716990652097485932284347086890989098495371632657267187258406596679276061532807212857173817891891059756790574615454744318046089698510275038589632037877464552952838031967079⟩ ⟨26,150,678316679372831874631⟩ (by decide +kernel)

set_option maxRecDepth 21000 in
set_option maxHeartbeats 50000000 in
def c9 : Piece 3 :=
  oddOnly 80 90 ⟨14,3,16384,37,745570140131536579,78756736024448067271165334454033693880544968077337,11532521541069227277465468150544275020341812953779149464810644237222169233936444721872105778816188413350185722960591364474875841527277810385997967399024363622190935963867850707062512135707177717355732007265707621017581437068621810447469292523394032151117501670001205215672079068869175968037482496956613557978,3549806257499426580467931564591433071116026643175607575793549092036341867832565289647891672926428801139829798844504163000620457249881249056848676587417271330686116012810181643228391004517900467776773191197936790538845807016990983057924697917987746787407⟩ ⟨26,150,677233532879861064643⟩ (by decide +kernel)

set_option maxRecDepth 21000 in
set_option maxHeartbeats 50000000 in
def c10 : Piece 3 :=
  oddOnly 90 100 ⟨14,3,2048,29,290634277284686902,31977999187657195747119549184060341113020792098834,20676268511545494960303343946758195634448530748942777380360345456236694768563955812757491458819893842699139811255294836413395264084181144913440417439259199584604221243689425895960142897101375682419793469959735124040313853635940015437976770888031541385854651642032866527238650693962228980,1988444047248520339219982621516251146323963467599696146291267621646393424823427422717564548881009400279287997878510961678762155098581687433652046053091720060000837025055691401363003378463052807556010873281751447627367⟩ ⟨5,5,677594423242854784853⟩ (by decide +kernel)

set_option maxRecDepth 21000 in
set_option maxHeartbeats 50000000 in
def c11 : Piece 3 :=
  both ⟨10,11,3,3⟩ ⟨14,3,8192,27,679091279872645831,68798159566890624569453692516904424579569088102432,17857683706444237449108418857276603680327992108130257276351687475736624232073858221947497592230563737901419442196904935987940269648212549650781160386798745442383823587726421665432008701162258879893400202216337295498378119629202915014238971294614242645461473334140349453631168797377,2186716494944552432711998655308619033641155358667711487902286877709900017364145019184480820807512208790013997888169572248757307818885276962839116488768628074019858304580129626315209463848321777083867270473525968197897723294962151871283192091⟩ ⟨8,14,732864810502335715651⟩ ⟨26,150,705123767062128187590⟩ (by decide +kernel)

set_option maxRecDepth 21000 in
set_option maxHeartbeats 50000000 in
def c12 : Piece 3 :=
  both ⟨11,12,3,3⟩ ⟨15,3,16384,21,9806251503236984160,155307576762685685071860158648701019334542340342837267,1594551594111558666733768445001606132043313201186296269495174006232936179977725427845423974960432907018571982447380221000274595307173382699779500517882404656318816884319156701345840264228894135540821233426413791252731550878013894616606982389613326128348748789306012106045554262394831546904312683557,7273763212043847321339423741814494827126250590630776650173027199206662735997005107418369302818073845937866952856044941715091978853704327786969041067894402328551863493570661375421478303837892746675721603484971670393870882369468247978357678695839470389785488365613824029770513092994421813709783339412602714648711455298⟩ ⟨15,50,613248095884160310470⟩ ⟨6,8,613463147095694335170⟩ (by decide +kernel)

set_option maxRecDepth 21000 in
set_option maxHeartbeats 50000000 in
def c13 : Piece 3 :=
  both ⟨12,14,3,3⟩ ⟨15,3,4096,47,10688881052533678385,227533621469967921365297664432116253889926206348066820,8352077109882369287050442013859929029433730689635789714836683803151293169262357935449421319179962306518583923131121848449647899634339585808747542955529452213810694573969827578710066728235242802746640954047938550515116506614405536993123860593520868785840843353318506292715180604370700793487203330834907063406411899307737916705168140647347807157999583880668159558527361503147689,3778976548130742217135309351591226564815783026653812845987375592910223109453337914567585444308325252013664962826631577944818156022803274432096237001718989105604966149019597966133652209605528962709558490909502382910089596914186610320833312484148372739489584293362702990992001239595363582⟩ ⟨7,10,622259262036447976906⟩ ⟨25,138,576287062501637595079⟩ (by decide +kernel)

set_option maxRecDepth 21000 in
set_option maxHeartbeats 50000000 in
def c14 : Piece 3 :=
  both ⟨14,16,3,3⟩ ⟨14,3,2048,31,733255157825994317,33896130731189480280991600503234571597695223361540,10138528324385431531765756184743260539189816067963887387245924220042543051253131686276480886796295978594111997179146132505683501138645869614874234214044954149603195850971451801718098306618287381854743968213398032839715086012179665739923208129482297760495169101903215907976612701962521475377502,2819947749467064003503537661398393898714339483030809868745613213525028134951547856054739524703260385364502609724130014364112850465577926431145920681454772744876557431522012654507575884795950015999052440419843522815863⟩ ⟨13,37,678459650795281228609⟩ ⟨4,3,641710291167243821887⟩ (by decide +kernel)

set_option maxRecDepth 21000 in
set_option maxHeartbeats 50000000 in
def c15 : Piece 3 :=
  both ⟨16,19,3,3⟩ ⟨14,3,1024,45,107910912251364215,28962603745914281338918424712239316348078236332059,541653367329807297367308658470487045969441637016205016602902920264537090717899709321290036296148367619422152196942326284233796835884503181303440868494296986336036298452723661501701401385369031179828283059377268358905501613682806447642456611735806851648773029453040766574889243933893370860679887176138377734437612017009206525,1831737961409287936440369419461256615401544960692076097867542347798078357487946156003383095497396276757608312776647083320091858569950802154940657915759971257277183044267070954324168029452055943230454429715⟩ ⟨13,37,815796411326715223112⟩ ⟨4,3,806499855865438378824⟩ (by decide +kernel)

set_option maxRecDepth 21000 in
set_option maxHeartbeats 50000000 in
def c16 : Piece 3 :=
  both ⟨19,22,3,3⟩ ⟨14,3,16384,53,308619893950091861,30241551581069943445140163180548139802188937515028,45264332663450424853189184171308955684750548950704770451889865696659315613550168769376319409383402540082095421414705108394342122789035864960944354059031286342740859800709060094965549658928224642713672062943139476023728957885074786622017957950047552963034690633391687424244729640017016325806417028413334994992758900961792544933729947236039,3109122656378136448332271890693478721348756049168270297092001760215840627244558605271553703219891743046701323237826193874280596121645698331500667176911933220901163662979401533575181210038005252726720524633346099946137609693972521551102193180195016454835⟩ ⟨7,10,696834319891328670914⟩ ⟨25,138,696474594905187966148⟩ (by decide +kernel)

set_option maxRecDepth 21000 in
set_option maxHeartbeats 50000000 in
def c17 : Piece 3 :=
  both ⟨20,23,3,3⟩ ⟨15,3,16384,21,2759641077420013441,197593205420032425409661369165126731227161340911108100,1630903019278155576845970264075352279021886946943728246794778007954540520547830262802288153369380015934403770918835928755522823666854012963490197760431733630591810069428818057132432640160410841279149029269994106195575223894651021431084419837014787278699293105356977075167564100736960100868623459266,5821192511576387339620559213404565857420557603273870072283371148424100169807845912052367588132373921401436749132930011149790908567543132181532064173071696584697823817601696231144233483129706818363418245383920797664751966021183260189795989900139403400258825209322745465424017296541075248055514538642693382581343195297⟩ ⟨8,14,678096557078112819667⟩ ⟨26,150,678098254826608449871⟩ (by decide +kernel)

set_option maxRecDepth 21000 in
set_option maxHeartbeats 50000000 in
def c18 : Piece 3 :=
  both ⟨23,26,3,3⟩ ⟨15,3,256,27,9474627176149236837,126865656900104021068461325555265183731860933913493513,5622649741338269372871488328400222255378192797239578846940245612755852866110379858627565256675225607608258191366686139301035446094792351630960235796501046378248070014876075539552470722777391139828073755460779985224859322109717707793949862453023846996478624799016966665947898815791569730435527225993900452218724852780213943,3862826625345726349925441403496220105987169164351220576526634461264820006874576760517234078557176058503076025381955560891713986700171594893172885356718597769954388420778335705791417439964638017603739414441256846176126326226816⟩ ⟨15,50,677735196189394983367⟩ ⟨6,8,696038383696720418633⟩ (by decide +kernel)

set_option maxRecDepth 21000 in
set_option maxHeartbeats 50000000 in
def c19 : Piece 3 :=
  both ⟨26,30,3,3⟩ ⟨14,3,512,33,435833908668598862,28779938412797102384452732698445698452078974795782,2163725679967767923730767489272268163572126178590220076450251189267956793999112458396872322246709937284411566298774206729522656865902285503538915990600379381960210789820315151264281832441483847132255385062163936371393687651985001819455857372457809589192905013086720582478007536825364105022174056284,2527633323394698394635972428669855586765950086014723912680887891676703566706690425279915757956366511792888687893141799991335855265838553172711921609089729961251848183083447341613597448066728846⟩ ⟨7,10,668085631595215477834⟩ ⟨25,138,649853925676616162120⟩ (by decide +kernel)

set_option maxRecDepth 21000 in
set_option maxHeartbeats 50000000 in
def c20 : Piece 3 :=
  both ⟨30,35,3,3⟩ ⟨14,3,1024,47,86451734756428493,29328358224332635090568721786777502426880087793670,2674776626853522677323273494202875604265415909187579163445037778717584069833084493864307528162781182658867333531988645722044722449587613159015272743692715045581679765751309476511564577161261162031632960915075934228923911893198825543656615219721933553804689982609154126798107912936056041932924133862102613147356766419096217744395,1728515473730315724239602654469278365227834423894993359277577581045022262567102021022128768980966922562805516159027615438121021453343814795592558089361816650711994662990262066127652494803577798165581073863⟩ ⟨7,10,742085943624555322826⟩ ⟨25,138,733007236359258907209⟩ (by decide +kernel)

set_option maxRecDepth 21000 in
set_option maxHeartbeats 50000000 in
def c21 : Piece 3 :=
  both ⟨35,40,3,3⟩ ⟨14,3,512,59,486571798699781322,28597540596030949210291729918582764894641260154888,61229271297498131033814255871424709829794167140729019216727068062876097857559696445248631445710402046897721627436743902466465142561573598280942728498562038287481776959252685990674655860401739622808972727186501731553472460854817293682653229179802358000698589439309803545963743925957575998107790792629399699983767445656180850624770881554243567460613,2808894080169874670344121434915480476764635926348802024630408459424481376938785503670622069430106195035839259421616237337491789011597616328546571520140546637752025280851695791575353237799010215⟩ ⟨15,50,714843669649305870528⟩ ⟨6,8,742583578498203377213⟩ (by decide +kernel)

set_option maxRecDepth 21000 in
set_option maxHeartbeats 50000000 in
def c22 : Piece 3 :=
  both ⟨40,50,3,3⟩ ⟨15,3,4096,25,6827650179575310237,154556455194263656973238262255421804344875553311027210,173208208420013796025334641903062626346862997378715560593619302057494863598690549110539214176275882677230958794511517469529261151402888817275968542161676031139039138300399985749945362444138478071991752816022343654451131502209831178513802047019189710569803837273778348418483507405644482208027979863565885988149790137,3545940583071380745112279002854314424094990344942840112313394848518617066503530615346422699864766612561973708552854779152194036790920287810378523470139670936294133876355197010544296656073331827068775208904535892785301695281441868094986819429966253754725057722458500910122665131954658260⟩ ⟨15,49,686816669346780996300⟩ ⟨6,7,677595544643240256457⟩ (by decide +kernel)

set_option maxRecDepth 21000 in
set_option maxHeartbeats 50000000 in
def c23 : Piece 3 :=
  both ⟨50,65,3,3⟩ ⟨14,3,4096,35,740162106028729230,41936486768954146702609202912673271471035002449955,222875332042769924546541966705723370626756455777485766572758964985892323761054972889051072011886955023444760392824321879691954586021253247652883673056133652303676176617021678333421032002365608621737505656654273332179659942688891387967277944857670124333140868337667114169624307501740293614948271985753094,2920784310635731774922852616383628000956002717325571470572513732644690220469472202765776983181371701563796381002681463157519366845129169729453792004711226528354651626101493655953462943769197432134066690939482073209919518275280112⟩ ⟨15,50,659795656622857790669⟩ ⟨6,8,669235218725305312844⟩ (by decide +kernel)

set_option maxRecDepth 21000 in
set_option maxHeartbeats 50000000 in
def c24 : Piece 3 :=
  both ⟨65,80,3,3⟩ ⟨14,3,8192,47,219950315506835750,40292007179598845989621364120432638496274639052827,2694083376124339804130878640307951064366992944664081703029229332897373461944148598278216958765283252492095412392820417972834429382430896113633510704866587502269032240426535238353784217089463892175335055848191457540936821357130308270282007823959472548188856381556727632437711326268109223154740360651685868542267579313886804855184,2921907874822725313892907917479657946053175952403481310183836276201391394792307043476214612414327114053498047914895533868698203393219723702665254588096386053866877685669465617898131308431022302055694603398490414813414360542268159726581207134⟩ ⟨7,10,678311032452637858637⟩ ⟨25,138,659792217489026374731⟩ (by decide +kernel)

set_option maxRecDepth 21000 in
set_option maxHeartbeats 50000000 in
def c25 : Piece 3 :=
  both ⟨79,100,3,100⟩ ⟨14,3,512,33,222160446296313724,33713309385343592308225639413285057203899753058307,2107765375972597061946372207302773974898826961644337618737289419757490450001364542093313475761441280856063577144234274728040536893598144309872952166060531705907797362556729462273641014925421202089456210439441641258920375057237371896384842532633202939998220748996137512578042886299949375493322024847,3002150861026584578977485499605784581669047699968067162397659722160383046369500092181555495278693563052770207698769706354037274603266213290971149011033203089883609574940026407426767076667324870⟩ ⟨8,14,668365391059437610182⟩ ⟨26,150,649990137403300455496⟩ (by decide +kernel)

set_option maxRecDepth 21000 in
set_option maxHeartbeats 50000000 in
def c26 : Piece 3 :=
  both ⟨10,11,4,100⟩ ⟨15,3,512,21,9049740585981665342,172895835908361812321779327213165760799142303196536842,1578425074361828799819300271533493525169747721392266120461385142656258721960755975351116632492602959261215868848737685732883922471443674439503566611349629067763326028536128555620120026197750403625342004370644370471369452035392315367732204006953427101071636586965926022047316616990043437665106836033,3273011417590931571520344806913105732126960451456254211816058189267440292748671454425377806918150326690225085370189262382186778417801658377828196384627558537708787443070197087396564725163880469572962572714428345125602639143661486201818937255⟩ ⟨13,37,659866614430920990914⟩ ⟨4,3,678239594469089435971⟩ (by decide +kernel)

set_option maxRecDepth 21000 in
set_option maxHeartbeats 50000000 in
def c27 : Piece 3 :=
  both ⟨11,13,4,100⟩ ⟨15,3,8192,21,8070573010881561331,160545597180890078934869296211927890882713068624830478,1566499566691036607670700564785510170571791536213325244373468004580623651547792387742249667103102419156993344712079414422106704238560624279822580479322570422939767410177187318834184664149960621157019359301920790913192233263654402236988854280951866016619503450383845877130888703414208957248257709997,7043635367888476106754470572917296017274974041822462605690513006043625184412075489794503322787880911081685701212130746256677487830582209272329053299574422376899777154347224492063250042887425436838041927052896761467323579204022265448103613235490762533221132617559578037235959521368289131188667170705645⟩ ⟨14,43,751661753355341912395⟩ ⟨5,5,733214442036172724555⟩ (by decide +kernel)

set_option maxRecDepth 21000 in
set_option maxHeartbeats 50000000 in
def c28 : Piece 3 :=
  both ⟨13,16,4,5⟩ ⟨14,3,1024,39,583313302506855182,70076995713166811195850830650597665741289527074866,358181951394535811252105478393202932384924209718726202116384955381174721634899949664900685435182936149526199041852135754991444477140752075615226423004684800420594395759292297226444114684604778047439446461321317909423768092031711754928584107214100460118087015929147259053372449820499478944150122197929692930431142,2699418501639706400957562154693431069925417283500112436208077994786536263050992518046699398446591724770958467902235022580844371783885701756025316266391073016346931288283453157455030053650250187151403842592⟩ ⟨13,37,631770877645477075911⟩ ⟨4,3,641207040332331440965⟩ (by decide +kernel)

set_option maxRecDepth 21000 in
set_option maxHeartbeats 50000000 in
def c29 : Piece 3 :=
  both ⟨16,21,4,5⟩ ⟨14,3,2048,37,243147893249427531,41022758286912817802915071536689159103873642913845,11847689300976833661845887115814824607373415440328366195376061383517936388338338301373965385397121859029920225507223039876559094454480415405484769262399362747959849346513984169313867118063598111055436058960254813114942011238448235695877648320988757981608679004399669185100403512008705768233231392261678566121,1916295906601556644070571071080597131605370860770404260240972249953805459442593291747954333872502699797751413193267977312303671941624305802643334321250132049557757345652200755594494243808112959036437954484309130599867⟩ ⟨15,49,622398332699015110474⟩ ⟨6,7,576568581423931317960⟩ (by decide +kernel)

set_option maxRecDepth 21000 in
set_option maxHeartbeats 50000000 in
def c30 : Piece 3 :=
  both ⟨20,25,4,5⟩ ⟨14,3,8192,37,433178629958398863,33074013933678207126937264691051288178223525097493,11485254857654398186505003256420941945750857705993453607125616124324799951415745988769862028049191367974684737772048336700060971133075673417244009400803245823299191097904643778029173792832104568333652600259901193420286081505383481511727938965858189346685030442366474314825325516841421453394492146257499072825,3260257208620041619387045297143516744844643874030792093165735222238049020558068036069284052428088308059188120675323504070677723940502731834312794755228088256249082104974552027284540059784970897550796221358008391011958712766405671176940025968⟩ ⟨15,50,724071571430071736787⟩ ⟨6,8,724286072988334200785⟩ (by decide +kernel)

set_option maxRecDepth 21000 in
set_option maxHeartbeats 50000000 in
def c31 : Piece 3 :=
  both ⟨25,30,4,5⟩ ⟨14,3,512,29,667769523443581601,27683700626615782670567044846394537220959558021134,22038295376597125196873976142296275754011787963113223088779178818548625270251990505627192026297319186805336422978168740195674763291691624628736255736532340075496072407915611468701467076888580166798330543884109381740968393068900339665860640368148189100463778994020373002423807780849751563,1658104543546237685467736312877568967455332188585540344035365146496055552740481898356055943080321874927032434680998770213911911578585452461988830325715995878608635280101726415476085269769585249⟩ ⟨7,10,751954473862090874698⟩ ⟨25,138,752028783220777378122⟩ (by decide +kernel)

set_option maxRecDepth 21000 in
set_option maxHeartbeats 50000000 in
def c32 : Piece 3 :=
  both ⟨30,35,4,5⟩ ⟨15,3,512,19,5334288423701266778,151189793914222191877034340009897914781227982732156929,261642262635421000431084956788723616542599389467978951833332238832312884999961848424737354263478891468829966345818600931236385653769074184206642598447563869706411804783414074663479810486811674831882867834516994692678350973723697117205115294170921503785563769531540176108882150851745183570,2119907204650593345810637458514151834475946999473785305456938549745303790074595923209371752661061675146928623328514175765177155173990118219277140685430247343120735622665355987528405004951645379779939184360698518885943995113271791821342341907⟩ ⟨13,37,640702043882565738440⟩ ⟨4,3,622185502708176330569⟩ (by decide +kernel)

set_option maxRecDepth 21000 in
set_option maxHeartbeats 50000000 in
def c33 : Piece 3 :=
  both ⟨35,40,4,5⟩ ⟨15,3,128,21,7131937359974587844,162790464231276981444005003958822782413626565978066968,1506721135310196505350608296710630637132717795094630518191343765769547713146710273737545003877581426008989115636132002471257000426312980725499340094539023412336439263292865732354541115810207056734418268079683124786041177566233088631809652616915674604503739602898546121548090788693346035721760361985,1762999021067656877144385539830952903287762398025473500314894620361689320568904195511354711799077733509032875907614989512922589132801500546032955077178343159983856622135187625230191290675855429808846019550289351⟩ ⟨13,37,640056929419929837520⟩ ⟨4,3,630903358915882262611⟩ (by decide +kernel)

set_option maxRecDepth 21000 in
set_option maxHeartbeats 50000000 in
def c34 : Piece 3 :=
  both ⟨40,50,4,5⟩ ⟨14,3,1024,33,702504647195859635,27409356761127634055764009743418330484096207224833,2131308094617834116760211071769724738619621733567439006733633366850119404229744362145733540509755875046327603576877776074817273010794304683781056584208594299277455893966555264155771291755357933008721275123933532544394122730716116839292172355141972350898863458406872025619815403498345867360604325663,3475016929030651990196081315169105646974209259912231846631893725891684148745029740939113982660049263581201915962195910604437373358373508960494927961980460310107152085872728239563964176392306156273553961035⟩ ⟨13,37,640776370697886751308⟩ ⟨4,3,641064596641892292940⟩ (by decide +kernel)

set_option maxRecDepth 21000 in
set_option maxHeartbeats 50000000 in
def c35 : Piece 3 :=
  both ⟨50,60,4,5⟩ ⟨14,3,2048,37,481855143168008831,33896376333450461924914553234985844149492067164180,11771456269314957093210599999856089801074389045915213988926439875449142474707368137576599441115396123553731491758181545762118818984495037516516010876583742844719343983817640999848595764504278248330606221833048506802207035346434810228268298571525686908867088906291797239571275094937200137620613674214532054306,2005360606500664793002174288631251304512189511277449689297544311792427590635334823645742670289328597168809794218907481854735987504758970445558979297432134254541541118634934038614171613604438463334821399587793311493878⟩ ⟨7,10,621824638422369756235⟩ ⟨25,138,584863618236425413319⟩ (by decide +kernel)

set_option maxRecDepth 21000 in
set_option maxHeartbeats 50000000 in
def c36 : Piece 3 :=
  both ⟨60,70,4,4⟩ ⟨15,3,128,31,1441367445675110879,142583285785080700866031937761861196883303952313102344,175115329364361524081450269593942664030192726710802179919601898568955130176819805829769383688175530977406908668854423789887163954325181528445051765941832669913150398705359099859125778661528551267310353187913249897539354730710302376682479161504447795222096990407462141959693246955133687232332447049663955720751771462495763789413353374701,2531014459481891887143255116128466118820768158288913789785044604211363953190793354367422563193482583641392342181810881676920498631307052254569987400071416365984674609401072970465285696807505316603012655265554419⟩ ⟨7,10,622327898125594696915⟩ ⟨25,138,613393319413504958161⟩ (by decide +kernel)

set_option maxRecDepth 21000 in
set_option maxHeartbeats 50000000 in
def c37 : Piece 3 :=
  both ⟨70,81,4,100⟩ ⟨15,3,1024,27,13674078433527414991,156429004925487978496023611532989500368337650233475078,5794786196676294541372558923622285592861119946299520537800089637243538657064555587404258713531987165143228386135827768154158072074440247908548175298428544639422756476351853634473582400275384499214643522614397795568999247590251504576150050592617949444177972562472045503216617752204231287243005209150953814670469627926520910,3071085696041302232343775713802306313074931965800739089389875675629963487788380425479669974313422332348035108107543697346587829405959167056634466420733898935688392442200783854542883073900502541091418304394299011148044505984781362052482055091489030232146869⟩ ⟨14,43,714914020558896177106⟩ ⟨5,5,705618595360147611597⟩ (by decide +kernel)

set_option maxRecDepth 21000 in
set_option maxHeartbeats 50000000 in
def c38 : Piece 3 :=
  both ⟨60,70,5,100⟩ ⟨15,3,2048,27,4321144451332364296,162417964625877689931313378208369367987194340453785609,5741471162623674818996091816517367522038825642208795786294513360208250188100086826996263659417461325431759219010017198143505306531757675860869695874900796329556009646483499383947621956991340603720570591414106415268254300025303807133418930641205265975309992712188401056531001176446601234957996974880938601900289254301440546,3164201689772083015006726850581104768353941935142449329770336534486956689547160801800981775914787920697620083157119907949922714424804313174148005292390758359021088683190463593342322582330438309546361833579524667074235978305192104783252917023831065355372331171856153186700⟩ ⟨14,43,605098300192928569804⟩ ⟨5,5,605099430523897404106⟩ (by decide +kernel)

set_option maxRecDepth 21000 in
set_option maxHeartbeats 50000000 in
def c39 : Piece 3 :=
  both ⟨13,16,6,10⟩ ⟨15,3,1024,25,6730987579594325023,133601535459689447520132957046288107508523937579585561,169214932756502125978672005558883795477356447396681767704514385339331747517004092133474056073472125093163578995521748470149882637749033527203490169487510758733595728223463892032767749338956109206754978246766903292949623693491723381942096089255352158869089341657387791244041096797390745556323965586214772884390460888,4681864298008523684900563199919423906375030477741401018972099500832704756321031456503494192497692221699935035719254140362090126580358859562583412254272271093134508600207217519956214892682301964791842068186668112823572300277610014155529296831865104853175686⟩ ⟨8,14,649638856563652222671⟩ ⟨26,150,631120076749237296975⟩ (by decide +kernel)

set_option maxRecDepth 21000 in
set_option maxHeartbeats 50000000 in
def c40 : Piece 3 :=
  both ⟨15,20,6,9⟩ ⟨14,3,1024,65,581084756581819090,28780094365531098344874203901702396618969154936846,10822540278677486731760106633231801000603135481169097249016294351901982359449374297992737565247782635343238932564329191375275506517897653770934053653966411531136553305328425647599207085774202045871146629658523975182832328262359437299238151151131487718576174558451495236540342121116827265931044983882241986533851500885926776628382891262609401945498937466979,2536072683998164077583000337355851511235293283504982389858464099521706545560307043859916049655880837070456451917903089524693012290199054255446197221949178880730141030452215897838780478824345831244429720233⟩ ⟨8,14,639915065998689965895⟩ ⟨26,150,658577415472682129096⟩ (by decide +kernel)

set_option maxRecDepth 21000 in
set_option maxHeartbeats 50000000 in
def c41 : Piece 3 :=
  both ⟨20,25,6,9⟩ ⟨14,3,8192,45,156589067041575942,32617339289850872146482301789407358166937280712718,527913503859655413409438624950363285926756685485660556671858076109589192190292071876059953015685492366518819394113402530323903445206601476376381400132793408982045472917488592124694443001509183694064228487808305007605303500943293427645758015013971709748922313441004828101892157837530227120393361574598597285602653382560472829,2735235331991902317813634822443678464598969873857352902458025256820861905303498236107208443702508416584329625291632200596743903927616881542747039850442568440990198880780344276195006509327236374613353073666343255484450759951209421493370358401⟩ ⟨15,49,622678677826606930504⟩ ⟨6,7,613455859977699613770⟩ (by decide +kernel)

set_option maxRecDepth 21000 in
set_option maxHeartbeats 50000000 in
def c42 : Piece 3 :=
  both ⟨25,30,6,10⟩ ⟨15,3,512,23,12176278195278960365,113392437744039838187967179834030088124345402439942157,1248362982130697057587076759182300749276079169249838810049432580842084163026477495772083756836184812237744598317951265591019984968809434724082333488537378036894055499322031043447433506571955884128570388992650250097505787794459233121116326320049265776711623509526865704584037509544726608442265255164426841479,3766375904787182501143936029629349919259736272205283587533078423775612503051840589137179895052548756699111922501852565193869093713808200424124538399203577337551768167551339169312768692012895723493943625880932860109769440186889553615545664627⟩ ⟨7,10,723707343189207686988⟩ ⟨25,138,714485664399198445643⟩ (by decide +kernel)

set_option maxRecDepth 21000 in
set_option maxHeartbeats 50000000 in
def c43 : Piece 3 :=
  both ⟨30,40,6,10⟩ ⟨14,3,2048,53,725214961478999287,28140397582056093687567362714903658097904179118093,45369354099694903478459906340714689932690059399905340119933355251774159261702583303280026915136476063871267799766190661312334394386974366690399485887110060903353975321932823065639128095694871471813326888780468554325707937321975496305895069672599748594523813389039150324835709590274821079049300823109373255697846801429534431003233981554218,2446560047427385373613011610495614130755077264849437245254461702919547649412394811109605932305928214287075185399567297021597053253456901169958413727455351244644357683437875236959734173280158715865747579979164136644277⟩ ⟨8,14,686964729615867583182⟩ ⟨26,150,687036804835113311051⟩ (by decide +kernel)

set_option maxRecDepth 21000 in
set_option maxHeartbeats 50000000 in
def c44 : Piece 3 :=
  both ⟨40,55,6,9⟩ ⟨14,3,1024,53,516616785721432127,67243707677521728078594698402571459912208486596621,45536883445193665453034681265947111300925701137104795878280141176181677400771876241700594428541381769338754758957979823898837114210112909485785734065062006556436724724446886958177816359007903897431918750977531988549027568677287682588850318245945239799873672724891849957384005807177292002014267450406496210520933189525450786993384253323548,2179212952075719378716310941070494085924373279526582026463889093475268963209431750751544795855495087532767306703532439116080503087965496746771041431355467290101061534642838237782792890898580286816063262455⟩ ⟨7,10,714987780538406853448⟩ ⟨25,138,696400299183580355137⟩ (by decide +kernel)

set_option maxRecDepth 21000 in
set_option maxHeartbeats 50000000 in
def c45 : Piece 3 :=
  both ⟨50,60,6,100⟩ ⟨14,3,1024,43,434582582285210518,30698426986082476224145773606729323344916543410192,73438051747299669543592506962993771879698519963052188096032487471009349675901917104165548945683388963786678718459057362725136083626705892170509649812049047907756951774372247867912826310920132121288328451240143896377685734202082874864509610246696304384148473826977198488971678132829322007381665277457880418778809963962930,3176720793855440703207161652590743021759912584205413116272597567729963888769986016526540260138755554059074344017649739816380309422100572561337573923740514699082963917171713463242436141175732351699657486410⟩ ⟨8,14,622473754561326685890⟩ ⟨26,150,622402822866667101635⟩ (by decide +kernel)

set_option maxRecDepth 21000 in
set_option maxHeartbeats 50000000 in
def c46 : Piece 3 :=
  both ⟨10,20,10,100⟩ ⟨14,3,1024,29,79515560856136904,32891504602294361577537418987355816174929114751001,21845952491388026433789334712945244091870010343552624833535150589815095001383624890304325696028627316454238804015273351850951087011096869274056412173189355285671023207756937066529566395835747356890980285876777154064384832787565502013588712550032805515865757310490434974861046941288277763,3353272969173718242979889899278543361670486640256526516963591624466106002837625233919317536720697872885293941285875212686240246092810799218072209084769747606487132936122442513525598698174907089195162729668⟩ ⟨13,37,741795510132294032458⟩ ⟨4,3,714123150983655660362⟩ (by decide +kernel)

set_option maxRecDepth 21000 in
set_option maxHeartbeats 50000000 in
def c47 : Piece 3 :=
  both ⟨20,25,10,100⟩ ⟨14,3,8192,57,107620012447123550,29419657475184743533866071667692188404233481146395,70765704366887072999701891478254568750520349299002703261891262377866309661139416326914591387916122168667194833945735147453733001748888163260540213011871040410808556035925181369183499216714034119496351647441461022883596746331513606242974673683418227384152621176339647695739453018360870714815087271944069717685848678841153492447923984473752897970,2690759835089489782546163524021488052058305254270421214116268838789641194340858699624739066615859547120097480363936827773882665851039287795224338704608163325652530920425180282068286083960429380066323143072306575270122048488942872283325136529⟩ ⟨7,10,732644186516238735951⟩ ⟨25,138,742009971731263020488⟩ (by decide +kernel)

set_option maxRecDepth 21000 in
set_option maxHeartbeats 50000000 in
def c48 : Piece 3 :=
  both ⟨25,30,10,100⟩ ⟨15,3,1024,25,1106106038200079767,147446980680201422397021295727592610554830110897471527,172457440997052116381830087659897383475570104879953103815040085348485871395161736120183767926174830808710927587609010745167224777963701556135006592667183496808517660841104245949756023836833212768264947361497398945666088711447333763287585536513154706127883571614110956862987640046326244458854394536345911959634197891,4814581777838481305702382915650577153166017095856924225936450479694648964298298588787019422792511885564886309807182681824315550959550940556139901837737427994060659428372996475812682236045442146818648608326878306804658129603280656557876699536863783963920293⟩ ⟨8,14,751161822909171555668⟩ ⟨26,150,741793790360835366101⟩ (by decide +kernel)

set_option maxRecDepth 21000 in
set_option maxHeartbeats 50000000 in
def c49 : Piece 3 :=
  both ⟨30,50,10,100⟩ ⟨14,3,16384,31,50603642037288203,38830081800918495443152794460858417247084401946626,10189651427488387173403912399927129491246172894118746752423143580863127156947692426551678974082880307912333036236359722407827998444872142874789868115016488273386900767316783072170751793059247484893706007951382514687257153332893189213982113278122537790382773909379482360550245361492857724071749,3761494112667070616566438477210418590185697380086047265541257456177037724407267410688113261748284843956919969231881384771827708625892001200015446342095299113341198273764091645979939201142850798974375313057196221269618164695746895877702632935891494000184⟩ ⟨7,10,641349484125551976773⟩ ⟨25,138,632197035056259998659⟩ (by decide +kernel)

set_option maxRecDepth 21000 in
set_option maxHeartbeats 50000000 in
def c50 : Piece 9 :=
  oddOnly 50 52 ⟨14,9,512,31,598149360514659724,23572156547208563534316178074112096001506989375498,10052804156112433953086249177919345270431735618178442527114829636115200084559071596584241084039797387650332337807433989688543203218834212550319136675734657899683634972148154094014440690122274754693462627216367090238109436344019934890133726553827558007232830165700693539976191741270905786986693,2351213301179845158723042933574808752231760632992501527138157522549349482911233681667342144133207797642305842653507463085901779266378007163920507796263720375002307107260012288013523256470961468⟩ ⟨26,150,732861489836555443147⟩ (by decide +kernel)

set_option maxRecDepth 21000 in
set_option maxHeartbeats 50000000 in
def c51 : Piece 9 :=
  oddOnly 52 54 ⟨14,9,256,31,233730654688813357,27409825038649231586497503804571443575668089077770,10152767320774369986488169630228620711540823555139454076464705885395475980852757541442755114311369465151901839911010198681291148121156580837771969708525745039439906295764908061260985546183663695363885052428598414505466601298699079845358056024664150889107867308785545306958268365354633145410966,2430290794309179635460701680906944023302223670444192915754414799617349599927640606942522813525947698814402657451377570214768090822421193661303694022423554242099380980290351681355099⟩ ⟨5,5,668734712477587135303⟩ (by decide +kernel)

set_option maxRecDepth 21000 in
set_option maxHeartbeats 50000000 in
def c52 : Piece 9 :=
  oddOnly 54 58 ⟨15,9,2048,15,8506612781534565025,173644490612875267383549054548332402270711651269664818,2064075673930414644592935070856331505689482548473324529905769919241385736377121776624751075417297127575062557376422874342656592575691251804237358659350858742176684091543997168063447755049442294436935141362216397603125939060678448524224280427195251451523093925962680,3717458892790035819051265362333311390014083004890230428471882449216447831160843202927614059911885262922159460121073689086031196201770201096110304050492281669286932252505533949863684234322436899481569362641177576918426437987171649644236760579756254319989251713707539828607⟩ ⟨26,150,677162632073270189648⟩ (by decide +kernel)

set_option maxRecDepth 21000 in
set_option maxHeartbeats 50000000 in
def c53 : Piece 9 :=
  oddOnly 58 62 ⟨14,9,2048,33,341637113286836874,29693778382220243642243084321864212139857397571615,2115261149087697960670986569418916515686824066723887018039514662626109206803723107032640620880979670194812819208854955816506909242985996740754724354346057346051075750485419813443086164374847344462132788260863963065136339271640976439430013170749789286439597508475608227341361357618311378169934111955,2938322497521350271094265055190966342936864604923282593546584067743235655987533863324116932966371043480659085576511060400307762871033080852070072614912675111019658295567558504547728979103768020725020103258130648531019⟩ ⟨6,7,696472387014171172302⟩ (by decide +kernel)

set_option maxRecDepth 21000 in
set_option maxHeartbeats 50000000 in
def c54 : Piece 9 :=
  oddOnly 62 66 ⟨14,9,1024,33,200004004242897066,27866410631998111111480498443719933297109980258327,2090136805388947556235297263879652452191394896276863877132639235493003222730855979311469054268060270453792661648777833668439154864014924799483834902640206186956145018021232337871981040833581232126909314850717976552622597419941012212989847872560824012708960058613324477095417443490072285084158721343,2689547212133915168602727835070396194447982828038119110164618631095634593050304676661172381126106726064352570320776786964994289626230326323643636895469854330169263121047080235820572434581839509701700030831⟩ ⟨6,7,714414740886451560265⟩ (by decide +kernel)

set_option maxRecDepth 21000 in
set_option maxHeartbeats 50000000 in
def c55 : Piece 9 :=
  oddOnly 66 70 ⟨14,9,1024,21,346002889931262198,32160686946776703272298747171233820737310313013259,6998551498702411240163224419983977541805258288117503385557566602447482362949997069149446549552521897216801220034549872184707098082532385143455962278056957868936506580379824026462057589749422409052505855990408261543260824742517512880772792019892056092527899334,2091690394347273840541944857808905678747712696031780099083600750783415615369724723777622621199591065049512664355780881294068731039778334924724215450318848470710564016464915256330685511679173940148977208303⟩ ⟨6,7,696833224741766568652⟩ (by decide +kernel)

set_option maxRecDepth 21000 in
set_option maxHeartbeats 50000000 in
def c56 : Piece 9 :=
  oddOnly 70 75 ⟨14,9,512,25,235227800988165726,23389669630938023157593845680588329771313735495681,5049552700704479077664540649602591342456568015420186917726453562963732503108905487401204620195142901152276501692331095006545549993215011136198134449629569534683925188335865764617012141653536448920643619059428243165269821658780187250047818336989954120604639497797019640867189,1973059011939705690058736282666438943578475185673814589623377789923099104713494649960417185989407891820478342864106937395463930558793489160840397789629003561821761231938780692564785374192304247⟩ ⟨6,7,640987503116302507079⟩ (by decide +kernel)

set_option maxRecDepth 21000 in
set_option maxHeartbeats 50000000 in
def c57 : Piece 9 :=
  oddOnly 75 80 ⟨14,9,1024,25,444209173239276532,33073946977008055615041522670154386901991279452167,4888207157829705753030143129434603931245819714976383892121680967804568507334369565766053659568342158398123937758142682560437576038283208751991034661734317607336866007025823975686135566554696455270369742909593029326543062263820122712987946409046001991178451103552352424383359,2174739180237561711173374732625162602875464795495798665419014755841364156884862837025018232389992119619071843489959639883322020217855224316080211759963773654880217602448500255599007238696751894902119139603⟩ ⟨5,5,687315482655327165128⟩ (by decide +kernel)

set_option maxRecDepth 21000 in
set_option maxHeartbeats 50000000 in
def c58 : Piece 9 :=
  oddOnly 80 90 ⟨14,9,32768,21,470170290756955516,29510756139118731136692090125268527063618071646228,7062233803809404590803144065771583504141313601251539232459191270965593486933182815075805240841286757065959211063184489032529537502128543419509657671724535989357168692048758011255907090149283954308774208694739281278729809057995551241044239049604179097176048369,4215843678652477513311742976509758396992134731701397691864945600544354447166027863826799151849616443245324527349256487255125062795902307665961158335913850406957448021259829563713738817647094834912968096683903566923529766863903274763808964189523004556262917682468906⟩ ⟨26,150,751024533075592569676⟩ (by decide +kernel)

set_option maxRecDepth 21000 in
set_option maxHeartbeats 50000000 in
def c59 : Piece 9 :=
  oddOnly 90 100 ⟨14,9,512,23,617013783026146631,37916398100093822149965440336987045206005549158423,386484501156294596501709265815659572904366962178213730884216916764946439897562013661497881069600637953647489065976321560354121410899178800084156540949102063685019367405005455807243367203105315187471194271473583986061779360817790786739754975660650999109625484442370491,2279236729924636354829378902190868702390759315429393151630020113665842337281216544668242492426134172336002589734950827361515516181908549708398136938960339145387173133208340439001956130904377532⟩ ⟨4,3,641129867914087768388⟩ (by decide +kernel)

set_option maxRecDepth 21000 in
set_option maxHeartbeats 50000000 in
def c60 : Piece 9 :=
  both ⟨10,11,3,3⟩ ⟨15,9,8192,19,5730781672119690586,134724699780254029375562746140798746413801372540604423,266427734220207618153877830463749600637302822516246703352941073411756844176603164122999184020195021069255561801017237125574227457859305328956435758446886270170206380545331042579846804796954009243859546497986023703407313115626210656914480344132459756423668355384671707824101100175572708357,5430132060994862516763781450343889481123906353888967266180589053983488055638883441301224132271278435736398062103489371201764309838212900190336965557813317015994801129722919267931677408755907290446518054382937285107943646122498237160658892466217648398485496058181698489362727517949104147322130899950003⟩ ⟨14,43,557838651362961679049⟩ ⟨5,5,585506520174831723464⟩ (by decide +kernel)

set_option maxRecDepth 21000 in
set_option maxHeartbeats 50000000 in
def c61 : Piece 9 :=
  both ⟨11,12,3,3⟩ ⟨15,9,512,25,12335353879887568640,115264073657731637287408125410031408488688844686823438,171320865161626332926834848475795079445659830987848438579844846774722466136204840822649775576616257313223673063204378288049022988545571170291321415142403215773582477531298624772212737578381084654685002816225079157227121927202400712698655828721330553060075968094285646522186623258446714846437297334648469796731867189,4119544526152956258440723687668034550902366456862249406413611134113483489331762849453770038324091207378484225552983041209149745195394754841037735103446300901691094459577096386116076554611049053898433350911592030960811506001968184203524932723⟩ ⟨13,37,742158022657463688911⟩ ⟨4,3,806646745845342248270⟩ (by decide +kernel)

set_option maxRecDepth 21000 in
set_option maxHeartbeats 50000000 in
def c62 : Piece 9 :=
  both ⟨12,14,3,3⟩ ⟨14,9,2048,25,467226224269867431,30333386120605473721852193876370610630548477005825,4997243646221981525799842259424250185150762651178786450724019082371892090178750673844384635198245306153938233169578138173967637805203291998694184639818962098865812080229864689206876008682008658798885382934990738270745078400141543927289597137567275164963213277368540163918385,2415254732918024711738697777717514311623265723797284063370047123506360574282297942380536928471044196492528305186904502084945308066641568320666676064415043422655331247504039895583606812375907079676377478269745603683001⟩ ⟨15,50,686601653627801966027⟩ ⟨6,8,723567190435456521675⟩ (by decide +kernel)

set_option maxRecDepth 21000 in
set_option maxHeartbeats 50000000 in
def c63 : Piece 9 :=
  both ⟨14,16,3,3⟩ ⟨14,9,512,21,97526490087522113,28597384403673025028356082034323216756774027788296,7155676072629472922779945669193486321262059645757349839233742568982625119752422511462962603489176686613357256554626235145317993436883415221173568805302899678102164077503886697621054587662021098880112372471603764537612238113604013913247514648765430954007154596,2727153964442735288766717809476542476024125538996406798970281450045445240740677549525152825576804122985681374697368886981277383835673266506665041475151492486524086483954439045791480903265978068⟩ ⟨7,10,695611082206231109076⟩ ⟨25,138,667940961560470708048⟩ (by decide +kernel)

set_option maxRecDepth 21000 in
set_option maxHeartbeats 50000000 in
def c64 : Piece 9 :=
  both ⟨16,19,3,3⟩ ⟨14,9,4096,45,249263544778712198,36454004144295809544632316293749822049963588321285,523549036420865149190379397839464327832834174485133040086329552265692258737250155182989803424547790126352899136501407106391007891499933804709169244408828486551269050200469462750764992069739862755546953170401398246399208859007405646677595637887857136565385917772356912074678390108254597853775080710975028386568093727078509975,2567661655133289225992954632899873032136362705181095760463238714915021879836003327727639073019558209172388186541119628638567609131143056172736177458018560993020991515962397138948160833202567547930094412783770673602040961258222275⟩ ⟨7,10,706268318803470341827⟩ ⟨25,138,678597063599666977349⟩ (by decide +kernel)

set_option maxRecDepth 21000 in
set_option maxHeartbeats 50000000 in
def c65 : Piece 9 :=
  both ⟨19,22,3,3⟩ ⟨14,9,1024,29,634572659233777922,29054036850251514280159722999503725171677660876803,20919763872253141706716068677371780661206350409599187481037364916479796320065513504141002259419739397914290082483433655982985040756963248396533738820607464462221749095636709248415720909498787950460565137863351250919685875165601994925632189342262554379142050856692627977185755954001126370,2250290309898624142378415359815585495344382206049732878577905282146128916470131345543983210889948279553099966651214547760648469093684639300291166821137222566698134352200726930437818213253766833882378602917⟩ ⟨7,10,733284841324016541007⟩ ⟨25,138,696609786658498207304⟩ (by decide +kernel)

set_option maxRecDepth 21000 in
set_option maxHeartbeats 50000000 in
def c66 : Piece 9 :=
  both ⟨22,26,3,3⟩ ⟨14,9,2048,27,704641961576480228,30790127617645144963001564857952156950479409152003,18023674288366489438796695763763218790844568965435071642940623807178781402123040870385850274144304244072813500928027494376180269244784772074221689220883318449005696921978088790641496807727204857246153746718047014164044554416233431548736029433120436312550156839617231911777416176691,3175911315121698757449050091014095250339985440254398179821580330247328261809226459468331826893637716429025501800097617671639527413084284505774333247992478577058584766838115929137257627857020950096378942783989744790326⟩ ⟨7,10,650066803872003563213⟩ ⟨25,138,668658793192031591882⟩ (by decide +kernel)

set_option maxRecDepth 21000 in
set_option maxHeartbeats 50000000 in
def c67 : Piece 9 :=
  both ⟨26,30,3,3⟩ ⟨14,9,1024,31,494977689679617965,29876265309375816827325780112404375708160741199877,10198977307355705780165216766199978915132452457099598356112299804557368393693854845499561788876222101220411597785717629511853392810224866793670869870814895103475909674795485672028223502125305723779591415193703594155422460499099433131419096610165278859520262750169786251982449368405943424228760,2178300006992182107922088466274558363126250024109857429293637543508849798565312130723363666714121502448946955234827465751569366796153833992478566199480538974411858296944448308779641873501941287318286437014⟩ ⟨13,37,723997842650287708111⟩ ⟨4,3,714845947665335670478⟩ (by decide +kernel)

set_option maxRecDepth 21000 in
set_option maxHeartbeats 50000000 in
def c68 : Piece 9 :=
  both ⟨30,40,3,3⟩ ⟨14,9,8192,27,240852371351372170,30150140597790194198833172409040213881626336247809,17729721858895375682100058294740182114092591112711663236728989182954403032285739328822557231350622556052544107050338489120208445894501450758903191709252281594836155296240287471975594416771753887604718037665041344190182942868570512994646289860435251174820059550829269088071015262148,3938132982107040254295147184931016856024435499761770102945536825668125913308254261140441561575465138827865643122385382767452431944163167474931038068277414772443972980561944430504996906838609399102197143619108341711737815549361554123897938794⟩ ⟨8,14,714701863431869390026⟩ ⟨26,150,714630901021463895628⟩ (by decide +kernel)

set_option maxRecDepth 21000 in
set_option maxHeartbeats 50000000 in
def c69 : Piece 9 :=
  both ⟨40,50,3,3⟩ ⟨14,9,512,43,246580747590986532,26130275094291490186658081576300324713754049687553,72573089894871561137377476586075965950498456774077316402006170924786300700624316140385214780251454402672399472946204692907617873929029677209198593827695153235826366009448995878199038402285725804160148922451658570449760789817728199481873128639371592018298414548886614524533885742414818588222480194236704009471960299726331,2261901273797370944975923591415082580781615431811541816341622598511308635142720583065617540988021066341126271472178543179712818600213584948000516085246031008026165439746153711878745314903293621⟩ ⟨15,49,650282325918511734853⟩ ⟨6,7,650355504979509125449⟩ (by decide +kernel)

set_option maxRecDepth 21000 in
set_option maxHeartbeats 50000000 in
def c70 : Piece 9 :=
  both ⟨50,65,3,3⟩ ⟨14,9,4096,47,521516666437450487,49337591580740469786883261753632319921133820674080,2715031978368910780761699655655043165541606192380592870617422547036148093526652271025309999198396742370357657811899754764949228589791221315585857279468452344782618916474811317498728500463277794243255218549326127199110896346772099543893297811121743481803463167169524022390378836551280685026749337132336025030222726265668707374592,3432641708105142224904293936300817651126633088870545225803460128109547509262708980133893234950895909694084281829647203031986658736373285981740178642652597284218898017368724603955465280904278282815673332291742498782278596639847855⟩ ⟨7,10,641347206281058607434⟩ ⟨25,138,631693164404424876744⟩ (by decide +kernel)

set_option maxRecDepth 21000 in
set_option maxHeartbeats 50000000 in
def c71 : Piece 9 :=
  both ⟨65,80,3,3⟩ ⟨14,9,256,39,353172222584180009,23937866456816938231003570473589683293273800687635,355619150915044952650294957060667883731632310432098877164239382360528534808828483956367655373180650302253326567520276945160031286298319628990685465722907346803530417263596339082522031712063293112533861745727107245783768805613822623389851827020524599093090070512191772260127662509353346411682544216477262890612224,1978710677047655697653778219870399365277669171327373542409719851803632167967902446131843959764806564744188961821155563313464172007363444010533593520877859491433624658418396513878609⟩ ⟨7,10,742446231626670170177⟩ ⟨25,138,714708565987660160576⟩ (by decide +kernel)

set_option maxRecDepth 21000 in
set_option maxHeartbeats 50000000 in
def c72 : Piece 9 :=
  both ⟨80,100,3,100⟩ ⟨15,9,1024,31,9255110364061763137,262711419712999253501759095375312267666427134838255663,181582812980023812465444068276745614714338932211707300455993252963775053133389215554584744378071861510082263854724651079600351613668413164851031475849433368117577752808690885794783088205802058188521094270608388437581638021061387551475837110336908283967792787283023459160827935746664981768399760877558668224470642905380658504453629572724,3131804432648985353239856008305124640987221417548701054270514648657074769234540993508905879341549110713023106174918222572214283686813394260370871667566551699476928525142885521501243729263031032042185980184515110912156793767639102633604700533708062686511233⟩ ⟨8,14,687752283782617489350⟩ ⟨26,150,687679663238619897801⟩ (by decide +kernel)

set_option maxRecDepth 21000 in
set_option maxHeartbeats 50000000 in
def c73 : Piece 9 :=
  both ⟨10,11,4,100⟩ ⟨15,9,512,21,6221379176731904852,191607716629746529268461181335677778950314552237260818,1593914133533107836755745245308065447294048547659979366157286829202074566727855860801516140620860805268197521046972662803478817036515542596863345618648043121981656487176560613347572132039762561075319407341848504716464423602479187571756121498683336149142995166343480839515823231496786718383269996183,2445807067738235185039686586893465859442714915384190568248102544437367875983661803770458903450952886481915225684812963373697000285756506656889470326424148249547941860224008976819511923556602443844851612723905196446971735445419936216102371318⟩ ⟨13,37,760534943685667790534⟩ ⟨4,3,733009518941086752582⟩ (by decide +kernel)

set_option maxRecDepth 21000 in
set_option maxHeartbeats 50000000 in
def c74 : Piece 9 :=
  both ⟨11,12,4,6⟩ ⟨14,9,256,37,195711629339354914,33439969260427305175753452162485061991130644836385,11841689455200820842245312911550236297163166249264179267166932957809021550605611900657480174526332132025218656314964699492406492173739136067026647523937876653793683651675039155011952149404585178577488733941721897200519322639186299400769510984167754022163833820912807155339430039207335297226712313818285991143,2067734410535728012223975943728543917228471524764631735093911834180603775968788550504924706554918471153684587552499698568676644880611550842384055992547841173839185464162624305708314⟩ ⟨14,43,668731884875403008844⟩ ⟨5,5,686962451768945974477⟩ (by decide +kernel)

set_option maxRecDepth 21000 in
set_option maxHeartbeats 50000000 in
def c75 : Piece 9 :=
  both ⟨12,15,4,5⟩ ⟨15,9,512,29,4865382200007296192,160918281102313261544551008895900164545404262284378115,55674580931872403509690381902601212764465284603363503973363904551615091156996716279585717154662003368957767786661501355164228841870473013282730171743896980353912968871915405171447447131408228890703323216401770805557324412341715022634894082861165655007243093055872004017604442825996658295978200250747372450484092427038874737276563,3743994883269969854072014232508740569459319424436549940487131357401368758303401255978308755233195294603600256423645249039243139681776716237742924676168381742082228036546002361429755802323227781152412427129971028036317988970257018290715459554⟩ ⟨13,37,613391670213182857019⟩ ⟨4,3,650209155822455463867⟩ (by decide +kernel)

set_option maxRecDepth 21000 in
set_option maxHeartbeats 50000000 in
def c76 : Piece 9 :=
  both ⟨13,16,4,5⟩ ⟨14,9,512,21,347831989119160469,50616673100583947745415652168578079689998944309250,7207672162340529728408004181559465833741938957949997477510807753208213124115246846449077300558768436574214892970849262346402622763086015779131012046096592454752033432707629508402678660813743582124813403824492811281680708459881681116419381784634070152794598635,2185672030465536947712294476113383827568091811637577589355973464144307801999711204243991131046997279357731038826601873055346306703176394904597133030404438276304824621195217301767081311675775655⟩ ⟨7,10,696539954135595752530⟩ ⟨25,138,696327726367106964431⟩ (by decide +kernel)

set_option maxRecDepth 21000 in
set_option maxHeartbeats 50000000 in
def c77 : Piece 9 :=
  both ⟨16,20,4,5⟩ ⟨14,9,8192,21,559688840441700653,37551067281365113275356321519423436851681568124962,7071721375623496523728476163546965381274083363142367206889455459010181874134763277009883773315040512661191682003225109651099567308715335151078225171224138494656767200530065742484065446877386595306977140469070218515935430544222582411275909369743481486320691829,3677599873401297665541940912140879649170612902880948354050392380721028882321977546692610419992556755141903975770593754885589705680307862820233492534440789111479093278771670260858145542873197549325990735778389283473265266427236418559442126071⟩ ⟨13,37,659363843187915416005⟩ ⟨4,3,696111522935047528644⟩ (by decide +kernel)

set_option maxRecDepth 21000 in
set_option maxHeartbeats 50000000 in
def c78 : Piece 9 :=
  both ⟨20,23,4,5⟩ ⟨15,9,1024,25,4511001095526534812,160920656711316624428699168151784871867969326630879243,171474945536201982348605961671650516972699583566856409164496323756446265290684486841222867005057146878827144005184107238201529028216055865367888276916354025651880066878962015803336856216839476431551744364598278704519146880532156595996314128336289285881276533523926687326129502650088298591587421057435288938804522189,3362920844370039155778488844925037083583952179419742195824852438593822906751456022248299912312069644548687767330770508276429459056091703268901466834031989498134746774572829464455078368516923463596921486771967937597926826311254810295133365029730896025158977⟩ ⟨7,10,742160301391543868227⟩ ⟨25,138,705050649293271129282⟩ (by decide +kernel)

set_option maxRecDepth 21000 in
set_option maxHeartbeats 50000000 in
def c79 : Piece 9 :=
  both ⟨23,26,4,5⟩ ⟨15,9,256,25,4262579243937971002,144079589452211672514398618651177778488000036139536392,174717727835671207122146067577283534911518472919416658552681423058967309835840635961488522101015928777763021618262052528339254916721092745391852193141383732352025288436778860967243487765812521421778323243103680690065145207095831261979206667128289050220957798586786762678253315793559377983351875595168354838296238563,2580457815541183900987497436815586049223883456109539923035032751574282107462996968719735344604002536601316232845805609097246116104000765421121904722272468328362574159843330051269780283644219564190809785417961638218056055505911⟩ ⟨14,43,779988272993453101013⟩ ⟨5,5,733654685907034214614⟩ (by decide +kernel)

set_option maxRecDepth 21000 in
set_option maxHeartbeats 50000000 in
def c80 : Piece 9 :=
  both ⟨26,30,4,5⟩ ⟨14,9,2048,117,215523023397587641,34262086210302651966957381340170840006490496987140,1153622478027907898987053071298035372678601887119093018778495857376405801776689400273206519049422812762285120946706608992905298082789347557982803757806596561294588025507593093834004445336792979783406112630314278590646294018293920156508865807870062575437352137755498677381713138534019816555551689915496776575497120687031704455007128629666302612244284831589272882608147251254026042627823291923853758046535500,2607397438568397717321671298878887780960821166250018834745060455384709379134666330063862112198587092049697740484836928672204970074512727501690095384165595367996707233737342778368666760871811911738972223345216482583145⟩ ⟨14,43,751311598039793145031⟩ ⟨5,5,742016181705838220486⟩ (by decide +kernel)

set_option maxRecDepth 21000 in
set_option maxHeartbeats 50000000 in
def c81 : Piece 9 :=
  both ⟨30,35,4,5⟩ ⟨15,9,256,15,3089457294988520446,164662831007138748074969532091854742531024987845931019,2107124782624606503629560916140807236526954844060214764401090034949768060410824338258501618067244803481281354289826661287583182744858832479583941548338801814627148503341705684939978416646064317882856648932539992259464059151666408492223028638767121705958765338198038,2725403988413866854081711331396009149627307411650446545224453361062592497349523713822312248159979658280328409111614928170409548151690181535413804770193391429395904069312244264483862839100961612044085178696979414139683218998080⟩ ⟨8,14,760961738952789481034⟩ ⟨26,150,760962310834936845771⟩ (by decide +kernel)

set_option maxRecDepth 21000 in
set_option maxHeartbeats 50000000 in
def c82 : Piece 9 :=
  both ⟨35,40,4,5⟩ ⟨15,9,256,21,4189238683861097135,175140976923572298711430188314481679832450117589504003,1615597846763957010995172908928800810000748572639215425629112717442493942504029582384417344925868849283533065923898038423089293812662357811674957590111780612347442032077610044186055941655730342355983877291000278080827242403808112292618459086543711988652378334903366136898740413853237018445665015043,3249219268085693607535840550945625824292653129480127999015109181125642620436310509599096250131246058702484730135785237963377670029386725025774401239061639577764223131292685261827533400353026064787289998463484573601101661223833⟩ ⟨13,37,585363552704840785991⟩ ⟨4,3,594874579146354073031⟩ (by decide +kernel)

set_option maxRecDepth 21000 in
set_option maxHeartbeats 50000000 in
def c83 : Piece 9 :=
  both ⟨40,50,4,5⟩ ⟨14,9,2048,27,426261230412146912,36545838711061912991410092639804428690102773997597,17190327616590121605065466494360411367599236150547847588422342436902783398452604565238104664051260839040696245530545691328169080032025931588819761754953438289623678979946682517196268800961568925183354682764492820193347214194210731008049632863371031246557245546437366963162917299109,2743212826333645552739799248436081375325288064639750420071192763470349688098005943599616397954089110029091102564038842166342805635996005160741824371870590831552671839971014589404711498699076654294765564814896526651996⟩ ⟨13,37,732646997143099235275⟩ ⟨4,3,751166920347326733135⟩ (by decide +kernel)

set_option maxRecDepth 21000 in
set_option maxHeartbeats 50000000 in
def c84 : Piece 9 :=
  both ⟨50,61,4,5⟩ ⟨14,9,1024,51,107080463187027686,28049343639446388477237379979051942816868265582604,24251743983164799646289090470176055764143960300061971290069879005601367720588831164598702230730934198091085173142796880670931593738474494693229320588875162237740262992610197689955424901277273193726888142473925832687763432625991977626152720723607905483662781869219645941709268015242817799211159091955667345992651087725038828830561416948,2580348935544013689002863062412996089180939887988300740487487955762600910460258297681403153273060867867355372247310779115873446437365729562625431896491197721224806883851561640297197407077606133734530018855⟩ ⟨13,37,631405536284687457995⟩ ⟨4,3,640701511205435498183⟩ (by decide +kernel)

set_option maxRecDepth 21000 in
set_option maxHeartbeats 50000000 in
def c85 : Piece 9 :=
  both ⟨60,72,4,100⟩ ⟨15,9,1024,39,12580677692075999198,126117276896458580674397609843010132991316818611224584,4886884627000608355209810723121365098267011059417632029603404589924643095719868608188933332285039425044575110714789468574555101526229981250904012948484956371051292163362171828426211616716532340055554840507342224843535743507531707120652780201392508081044592665740444462190936033564125903298678424563672288158630135557649165012296888537916913364057074359316663,4184286782830147911691387261659633747081834778245477195202796734105994932512523829942641000835826243547171618658913521952903156283309841825645080787705870082201050475666145527999532014926222109866006038962376251227147539973353632530966903179449403380922007⟩ ⟨13,37,705980031016736038604⟩ ⟨4,3,715060985511195647434⟩ (by decide +kernel)

set_option maxRecDepth 21000 in
set_option maxHeartbeats 50000000 in
def c86 : Piece 9 :=
  both ⟨70,80,4,100⟩ ⟨15,9,512,27,11937188495237593808,150816655459641980798509909091714332922878636394147850,5735839465945842214974701734741937700118242329097748086794384921144011132790225692447566241271071727411978891308944447793155037790057117815506156485163532705730021042035442776529422143246935046721829996756066161437308949675836800132378532638997371418806316614790805088284706879737566482900620187611808899656644962234097958,3005822752571709553997638480328771845273760538769593055822448400263056787889399829068775090793523991112868566434552507855011160613945921723356523322545754064123155877074195358894592753114913417388156424314891796503561012360165496076380632968⟩ ⟨13,37,631976895614943191747⟩ ⟨4,3,631976328300493530306⟩ (by decide +kernel)

set_option maxRecDepth 21000 in
set_option maxHeartbeats 50000000 in
def c87 : Piece 9 :=
  both ⟨10,15,6,11⟩ ⟨15,9,2048,19,13398164527135060800,160545232876194236684375986912546924698862013284331555,267461130719654898966032351270232658948026635581125270352333260092492518311862713368793657643195813709127528892039550341145732815384605567267272629757390026072826755472472491749747249508336172886990404330286202868982743595346640486828175884433362590532189534721364197902943878327714103568,4005723749825027844651078245743583236935463331326204381946273533286954104015228422856604689296947049207832860212355789987235065046590606847858169801665000218467186058046600662326601280987336236366883613402878823778899992683693096408659250585414507064508882020747464007063⟩ ⟨15,50,741941833142134397639⟩ ⟨6,8,742227811649755061061⟩ (by decide +kernel)

set_option maxRecDepth 21000 in
set_option maxHeartbeats 50000000 in
def c88 : Piece 9 :=
  both ⟨15,21,6,9⟩ ⟨14,9,512,25,243313811994248596,37002981844830794533953092264251618991858117591045,4796954162292088752190216729849270324426314663055095540566364517707049228514961381565640869653141030710810963577161470278356793048683357761646815480937195381051431194314192697559250933595302050681768877618779509530420660392526672744386434254622040118701254700529098774806663,2350246991140347012127329983833132069065914285069570059904344665457219170736907842865346558470844114293636714933487243492765494561518290408631358807835894324756828887901744474043569978168081485⟩ ⟨14,43,622611655651675397326⟩ ⟨5,5,640987476930684017867⟩ (by decide +kernel)

set_option maxRecDepth 21000 in
set_option maxHeartbeats 50000000 in
def c89 : Piece 9 :=
  both ⟨20,25,6,9⟩ ⟨15,9,1024,21,11260732774579235756,152686920479150496299960726691809120629773715655118850,1630577503993583122224466416153529404542157147249665820018386529643219365730261839104843929880812195581451717363057856130303023400914135685674367939783084913518388482261182970805591352088332864019292080686836679745416268617266327918237791592152151936586840151809921800663192735116261842274597280269,3703325373427011885617209254488831348284420118910102040927518750155753749068919893723248597336776115973735641107172508296454647355321206413278907654532642822805409123631029920570180188087960269797165907912099991089958956843718677710210106061398080250512183⟩ ⟨7,10,658575735178405172681⟩ ⟨25,138,658793042690339493831⟩ (by decide +kernel)

set_option maxRecDepth 21000 in
set_option maxHeartbeats 50000000 in
def c90 : Piece 9 :=
  both ⟨25,30,6,10⟩ ⟨15,9,512,19,11893824967629153439,147820667599423354434260659608863757510013571668553737,257555710585431548570023054498479290156694824037200869818644143723722083931715808388691495011102719692127499917892639519842355743812869638557801819122952312286760018785259759849216432657222335388832930455703339150158799559646003592734346903399698156190929282852042237514579220485187037636,2986287720116167321603644444273667615689860259837882688166721721090283317514946213767784657951791291851229917595213619860496603312039402697484437388612866915618595800851718468369880771324316192137964126376606214145377860220362141200279698920⟩ ⟨14,43,641776723902711422534⟩ ⟨5,5,660007853745406729546⟩ (by decide +kernel)

set_option maxRecDepth 21000 in
set_option maxHeartbeats 50000000 in
def c91 : Piece 9 :=
  both ⟨30,40,6,10⟩ ⟨14,9,1024,39,346748024059737950,27957732020227950954556305794026951811316523810829,346507208067855797126438278279745001681520247032495823284172300131716772851248426720460244830685330405972918549091643400648508648185423340775666755030708265787206752050453914072572414198686787891248248403923665998219338404563291984555362782389253604331789937299464665842429030216411694873393040630536804497656531,3085399398230518104407851491854988089691934267586609047841560508285756194140967714659037071896441380569435600933100807047100124196429229778163817428562380990205895582566487337871682362264251076194680109871⟩ ⟨13,37,613897757550525259327⟩ ⟨4,3,632125527319783628736⟩ (by decide +kernel)

set_option maxRecDepth 21000 in
set_option maxHeartbeats 50000000 in
def c92 : Piece 9 :=
  both ⟨40,55,6,10⟩ ⟨14,9,2048,43,136695958829971382,30881471546185621630434239306963087942407614980113,72716175067838517873034757674958640102202670573288371841744560533731207506129328392066017908049047239704461629268306098522124279892100174573437966580388331784724592047022828131160632638824214763972714000196573221044872531300918069438732661313284558205597255162046666122388464866443779507565870529948125845550964311901821,2556773546159531708701546205770615165540013833145088924050066445570796234562945576735962387042327185746707730729259761706140972728990279000455379770729028844128706589887985303062826909219969103799787104011520878173609⟩ ⟨13,37,649494222027334049869⟩ ⟨4,3,658862826357686951500⟩ (by decide +kernel)

set_option maxRecDepth 21000 in
set_option maxHeartbeats 50000000 in
def c93 : Piece 9 :=
  both ⟨50,61,6,100⟩ ⟨14,9,512,35,308439027678077200,35541257145545543859188436583162871846643062566964,215884522996066259479517419128503476366645038187238944612929728878409762664746239087035427087353698496337678946175253600616910777091130193289389919724361494432996266243550110980308115034675080360915882819545948802957269241715573251564363165573124168934845081555201105217090939037131021400672420903051654,2336879167818394600000015796752225688321116752746992782387767653422252260296617771343103081143186325175199157930132093842805880254155596019834113856427715529368007158783852562819139120787128123⟩ ⟨14,43,659724715757635805385⟩ ⟨5,5,641207581052861587785⟩ (by decide +kernel)

set_option maxRecDepth 21000 in
set_option maxHeartbeats 50000000 in
def c94 : Piece 9 :=
  both ⟨10,20,9,100⟩ ⟨14,9,4096,49,494195155200919449,31520900807839847107706018302140226548633541214231,9563617248433767939756974767451344927852804310644963238804006299574201918960446014297818964128547799872753695298482329674302218781844329215996570563105902841765628227991781437995522449809328581673118935494829849718161032900073005098103966443535622865603898167273466231116376375812903455840780640584853287275343258453970985818462108,3139599254338275003930198790771928248480749383303418343061759608009975741155473191499978483205442841458353635307856966399154553747543367983618557461768206153015932684667660244129089101283814525501270621423683468037251409035144727⟩ ⟨15,50,733295502261482429756⟩ ⟨6,8,733581467643943099329⟩ (by decide +kernel)

set_option maxRecDepth 21000 in
set_option maxHeartbeats 50000000 in
def c95 : Piece 9 :=
  both ⟨20,31,10,100⟩ ⟨14,9,65536,35,53514635130120565,36545905286570593183218107925005303237795226345503,214085099932315252463826326247402238976311235157064949498530953362157594256534491979972033916040480394767638959605700004983247093165656860688528854125248121799849486321309312075436413557582550936290806098789169174546509541475047366816970973426247848458883282103282466278177535185588575770840852752135723,3635206762077154063389319621351478273498519726020494279233890419561155657839206946785297848223479774781553636787789236367599466999993029377740290854736885213844905535760883270585019034859333352598470593494269162678875306605828112119895286891981642115295532748575807530636398231⟩ ⟨14,43,705262305764791326913⟩ ⟨5,5,714629216674369313088⟩ (by decide +kernel)

set_option maxRecDepth 21000 in
set_option maxHeartbeats 50000000 in
def c96 : Piece 9 :=
  both ⟨30,50,10,100⟩ ⟨15,9,4096,25,10160809970391891812,174017172571255661883918269290789913096232218577215509,174273130395935679133587679786656323255450361908331803937823537245454532006143869236182535748583313211141949713772882497637175680263343318303481153877568062283144299336359242626420374104799922114317869086318245324833133455518215271369590798073421994010082109434655716237681173067512290205640891144372236429545146591,4240238929457025203419413965761236878980508101938789151943852102527617071377700951184003087702982792619332230832828228130588181825504592306884044000801993533349039009375462170508147987225733662209100642821767491213180201826948497692263955652663196521554011062529164496754882057486472420⟩ ⟨13,37,724074342404722680135⟩ ⟨4,3,696545548826045145289⟩ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 45000000 in
theorem above : ∀ n, 5000 ≤ n+1 →
    (Nat.digits 10 (a n) : Multiset ℕ) = targetDigits n :=
  complete_above 12
    [c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31,c32,c33,c34,c35,c36,c37,c38,c39,c40,c41,c42,c43,c44,c45,c46,c47,c48,c49]
    [c50,c51,c52,c53,c54,c55,c56,c57,c58,c59,c60,c61,c62,c63,c64,c65,c66,c67,c68,c69,c70,c71,c72,c73,c74,c75,c76,c77,c78,c79,c80,c81,c82,c83,c84,c85,c86,c87,c88,c89,c90,c91,c92,c93,c94,c95,c96]
    (by decide +kernel) (by decide +kernel)

end DecimalTriangles

open DecimalTriangles
theorem OMA.solution : type_of% @OMA.S_oeis_a069601.main := by
  intro n hn h4
  by_cases h : n < 5
  · exact batch1 n hn (by omega)
  by_cases h' : n < 630
  · exact smallCases n (by omega) h'
  by_cases h'' : n < 5000
  · exact middleCases n (by omega) h''
  exact above n (by omega)
