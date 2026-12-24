import OMAReductions.R_oeis_a234615_R1

-- Credit: @damred
-- The coefficient of X^n in the product of (1 + X^i) for 1 ≤ i ≤ k
-- counts partitions into distinct parts at most k. Evaluate this product
-- at 2^24. There are at most 2^k subsets, so no digit carries for k ≤ 23.

private def radix : Nat := 2 ^ 24

private def packed : Nat → Nat
  | 0 => 1
  | k+1 => packed k * (1 + radix ^ (k+1))

private def coeff (x i : Nat) := x / radix ^ i % radix

private theorem noCarry (x y : Nat) (h : ∀ i, coeff x i + coeff y i < radix) (i : Nat) :
    coeff (x+y) i = coeff x i + coeff y i := by
  have divsum (j : Nat) : (x+y) / radix^j = x / radix^j + y / radix^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, ih, ← Nat.div_div_eq_div_mul x,
        ← Nat.div_div_eq_div_mul y]
      generalize hx : x / radix ^ j = a
      generalize hy : y / radix ^ j = b
      have small := h j
      unfold coeff at small
      rw [hx, hy] at small
      have eq : a + b = a % radix + b % radix + radix * (a / radix + b / radix) := by
        rw [Nat.mul_add]
        have := Nat.mod_add_div a radix
        have := Nat.mod_add_div b radix
        omega
      rw [eq, Nat.add_mul_div_left _ _ (by decide : 0 < radix), Nat.div_eq_of_lt small, Nat.zero_add]
  unfold coeff
  rw [divsum, Nat.add_mod]
  exact Nat.mod_eq_of_lt (h i)

private theorem shift (x k i : Nat) :
    coeff (radix ^ k * x) i = if k ≤ i then coeff x (i-k) else 0 := by
  have pos : 0 < radix := by decide
  unfold coeff
  split
  next h =>
    rw [show radix^i = radix^k * radix^(i-k) by rw [← Nat.pow_add, Nat.add_sub_of_le h],
      Nat.mul_div_mul_left _ _ (Nat.pow_pos pos)]
  next h =>
    obtain ⟨z, hz⟩ := Nat.pow_dvd_pow radix (show i+1 ≤ k by omega)
    rw [hz, Nat.pow_succ, Nat.mul_assoc, Nat.mul_assoc]
    simp [Nat.mul_div_cancel_left _ (Nat.pow_pos pos : 0 < radix^i)]

private theorem packed_step (k i : Nat) (hk : k < 23) :
    coeff (packed (k+1)) i = coeff (packed k) i +
      if k+1 ≤ i then coeff (packed k) (i-(k+1)) else 0 := by
  have bound (j : Nat) (hj : j ≤ 23) : ∀ t, coeff (packed j) t ≤ 2 ^ j := by
    induction j with
    | zero =>
      intro t
      unfold coeff
      exact Nat.le_trans (Nat.mod_le _ _) (Nat.div_le_self _ _)
    | succ j ih =>
      have h := ih (by omega)
      have est (t : Nat) :
          coeff (packed j) t + coeff (radix ^ (j+1) * packed j) t ≤ 2 ^ (j+1) := by
        rw [shift, Nat.pow_succ]
        have := h t
        have := h (t-(j+1))
        split <;> omega
      intro t
      rw [packed, Nat.mul_add, Nat.mul_one, Nat.mul_comm (packed j),
        noCarry _ _ (fun u => Nat.lt_of_le_of_lt (est u)
          (Nat.pow_lt_pow_right (by decide : 1 < 2) (show j+1 < 24 by omega)))]
      exact est t
  have small (t : Nat) :
      coeff (packed k) t + coeff (radix ^ (k+1) * packed k) t < radix := by
    rw [shift]
    have := bound k (by omega) t
    have := bound k (by omega) (t-(k+1))
    have top : 2^(k+1) < radix := Nat.pow_lt_pow_right (by decide) (by omega)
    rw [Nat.pow_succ] at top
    split <;> omega
  rw [packed, Nat.mul_add, Nat.mul_one, Nat.mul_comm (packed k), noCarry _ _ small, shift]

open OMA.S_oeis_a234615

-- Partitions using each of the parts 1,...,k at most once.
private def choices (k n : ℕ) : Finset (Nat.Partition n) :=
  (Nat.Partition.distincts n).filter fun p => ∀ i ∈ p.parts, i ≤ k

private theorem memChoices {n k : ℕ} (p : Nat.Partition n) :
    p ∈ choices k n ↔ p.parts.Nodup ∧ ∀ i ∈ p.parts, i ≤ k := by
  simp [choices, Nat.Partition.distincts]

private theorem splitChoices (k n : ℕ) :
    (choices (k+1) n).card = (choices k n).card +
      if k+1 ≤ n then (choices k (n-(k+1))).card else 0 := by
  let S := choices (k+1) n
  let P := fun p : Nat.Partition n => k+1 ∈ p.parts
  have absent : S.filter (fun p => ¬ P p) = choices k n := by
    ext p
    simp only [S, P, Finset.mem_filter, memChoices]
    constructor
    · rintro ⟨⟨nd, le⟩, miss⟩
      refine ⟨nd, fun i hi => ?_⟩
      have ne : i ≠ k+1 := fun e => miss (e ▸ hi)
      have := le i hi
      omega
    · rintro ⟨nd, le⟩
      exact ⟨⟨nd, fun i hi => Nat.le.step (le i hi)⟩, fun h => Nat.not_succ_le_self k (le _ h)⟩
  have splitting := Finset.card_filter_add_card_filter_not (s := S) P
  rw [absent, Nat.add_comm] at splitting
  change S.card = _
  rw [← splitting]
  congr 1
  split
  next h =>
    let e := Nat.Partition.partitionWithPartEquiv (Nat.succ_pos k) h
    have parts (p : Nat.Partition (n-(k+1))) :
        (e.symm p).val.parts = (k+1) ::ₘ p.parts :=
      Nat.Partition.partitionWithPartEquiv_symm_apply_parts _ _ _
    have equiv (p : Nat.Partition (n-(k+1))) :
        (e.symm p).val ∈ S.filter P ↔ p ∈ choices k (n-(k+1)) := by
      rw [Finset.mem_filter, and_iff_left (show P (e.symm p).val from (e.symm p).property)]
      unfold S
      rw [memChoices, memChoices, parts, Multiset.nodup_cons]
      constructor
      · rintro ⟨⟨miss, nd⟩, le⟩
        refine ⟨nd, fun i hi => ?_⟩
        have ne : i ≠ k+1 := fun eq => miss (eq ▸ hi)
        have hi' := le i (Multiset.mem_cons_of_mem hi)
        omega
      · rintro ⟨nd, le⟩
        refine ⟨⟨fun h => Nat.not_succ_le_self k (le _ h), nd⟩, fun i hi => ?_⟩
        rcases Multiset.mem_cons.mp hi with rfl | hi
        · exact le_rfl
        · exact Nat.le.step (le _ hi)
    symm
    refine Finset.card_bij (fun p _ => (e.symm p).val) (fun p hp => (equiv p).mpr hp) ?_ ?_
    · intro p _ q' _ eq
      exact e.symm.injective (Subtype.ext eq)
    · intro p hp
      let z : {p : Nat.Partition n // k+1 ∈ p.parts} := ⟨p, (Finset.mem_filter.mp hp).2⟩
      refine ⟨e z, (equiv _).mp ?_, ?_⟩ <;> rw [e.symm_apply_apply]
      · exact hp
  next h =>
    apply Finset.card_eq_zero.mpr
    exact Finset.eq_empty_of_forall_notMem fun p hp =>
      h (Nat.Partition.le_of_mem_parts (p := p) (Finset.mem_filter.mp hp).2)

private theorem countPacked (k : ℕ) (hk : k ≤ 23) (n : ℕ) :
    (choices k n).card = coeff (packed k) n := by
  induction k generalizing n with
  | zero =>
    cases n with
    | zero =>
      have h : choices 0 0 = Finset.univ := by ext p; simp only [memChoices, Finset.mem_univ, iff_true]; simp
      rw [h, Finset.card_univ, Fintype.card_unique]
      decide
    | succ n =>
      have h : choices 0 (n+1) = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro p hp
        have he : p.parts = 0 := Multiset.eq_zero_of_forall_notMem fun _ hi =>
          Nat.not_le_of_lt (p.parts_pos hi) ((memChoices p).mp hp |>.2 _ hi)
        have eq := p.parts_sum
        simp [he] at eq
      have gt : 1 < radix^(n+1) := Nat.one_lt_pow (by omega) (by decide)
      simp [h, packed, coeff, Nat.div_eq_of_lt gt]
  | succ k ih =>
    rw [splitChoices, packed_step k n (by omega), ih (by omega), ih (by omega)]

private theorem qPacked {n : ℕ} (h : n ≤ 23) : q n = coeff (packed 23) n := by
  have eq : choices 23 n = Nat.Partition.distincts n := by
    apply Finset.filter_true_of_mem
    intro p _ i hi
    exact (Nat.Partition.le_of_mem_parts (p := p) hi).trans h
  rw [← countPacked 23 (by decide), eq]
  rfl

-- The resulting six q(p) - 1 values are 2, 11, 17, 37, 53 and 103.
theorem OMA.solution : OMA.R_oeis_a234615_R1.H1 := by
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  have h : p ≤ 23 := by omega
  rw [qPacked h]
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
