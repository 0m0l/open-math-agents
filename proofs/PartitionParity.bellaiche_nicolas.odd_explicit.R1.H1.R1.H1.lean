import OMAReductions.R_PartitionParity_bellaiche_nicolas_odd_explicit_R1_H1_R1

/-!
We certify six prefix counts and use nine explicit intervals to prove the
finite part of Nicolas's bound (Bellaïche–Nicolas, equation (1.14)).

Credit: @connoranderson, with the Euler-product inverse and byte-counting
argument of @csjune (PR 146025), which credits PR 34634 and its Kolberg proof.
-/
open PowerSeries PowerSeries.WithPiTopology Finset

namespace OddParityCertificate
/-- The Euler inverse from merged PR 34634 and its credited Kolberg proof. -/
theorem prod_eq_one :
    (PowerSeries.mk fun n => (Nat.partitionNumber n : ZMod 2)) * pentagonalSeries (ZMod 2) = 1 := by
  let _ : TopologicalSpace (ZMod 2) := ⊥
  have _ : DiscreteTopology (ZMod 2) := ⟨rfl⟩
  have h1 : (PowerSeries.mk fun n => (Nat.partitionNumber n : ZMod 2)) =
      ∏' i, ∑' j : ℕ, (X ^ ((i + 1) * j) : (ZMod 2)⟦X⟧) := by
    have := Nat.Partition.powerSeriesMk_card_restricted_eq_tprod (ZMod 2) (fun _ => True)
    simpa [Nat.Partition.restricted, Nat.partitionNumber] using this
  have hm : Multipliable (fun i : ℕ => ∑' j : ℕ, (X ^ ((i + 1) * j) : (ZMod 2)⟦X⟧)) := by
    simpa using Nat.Partition.multipliable_powerSeriesMk_card_restricted (ZMod 2) (fun _ => True)
  rw [← tprod_one_sub_X_pow, h1, ← hm.tprod_mul (multipliable_one_sub_X_pow _)]
  have h2 : ∀ i : ℕ, (∑' j : ℕ, (X ^ ((i + 1) * j) : (ZMod 2)⟦X⟧)) * (1 - X ^ (i + 1)) = 1 := by
    intro i
    have := tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (R := ZMod 2)
      (f := (X ^ (i+1) : (ZMod 2)⟦X⟧)) (by simp)
    simpa [pow_mul] using this
  simp_rw [h2]
  exact tprod_one

/-- The bound from the transfer theorem in merged PR 34634. -/
theorem z_square (z : ℤ) : z^2 ≤ (pentagonal z : ℤ) := by
  have hh := two_mul_natCast_pentagonal z
  rcases le_or_gt z 0 with hn|hp
  · nlinarith [mul_nonneg_of_nonpos_of_nonpos hn (show z-1≤0 by omega)]
  · nlinarith [mul_nonneg hp.le (show 0≤z-1 by omega)]

lemma mk_bits_xor (a b : ℕ) :
    (mk fun n ↦ if (a ^^^ b).testBit n then (1 : ZMod 2) else 0) =
    (mk fun n ↦ if a.testBit n then (1 : ZMod 2) else 0) +
    (mk fun n ↦ if b.testBit n then (1 : ZMod 2) else 0) := by
  ext n
  simp only [coeff_mk, map_add, Nat.testBit_xor]
  cases a.testBit n <;> cases b.testBit n <;> decide

lemma mk_bits_shift (b g : ℕ) :
    (mk fun n ↦ if (b <<< g).testBit n then (1 : ZMod 2) else 0) =
    (mk fun n ↦ if b.testBit n then (1 : ZMod 2) else 0) * X ^ g := by
  ext n
  rw [coeff_mk, coeff_mul_X_pow', Nat.testBit_shiftLeft]
  by_cases h : g ≤ n <;> simp [h, coeff_mk]

lemma xor_product (b J : ℕ) (g : ℕ → ℕ) :
    (mk fun n ↦ if (Nat.rec (motive := fun _ ↦ ℕ) 0 (fun i acc ↦ acc ^^^ (b <<< g i)) J).testBit n
      then (1 : ZMod 2) else 0) =
    (mk fun n ↦ if b.testBit n then (1 : ZMod 2) else 0) * ∑ i ∈ Finset.range J, X ^ g i := by
  induction J with
  | zero => ext n; simp
  | succ J ih =>
    rw [Finset.sum_range_succ, mul_add, ← ih, ← mk_bits_shift, ← mk_bits_xor]

lemma prefix_mul {N : ℕ} (F G U : (ZMod 2)⟦X⟧)
    (eqc : ∀ n < N, coeff n F = coeff n G) :
    ∀ n < N, coeff n (F*U) = coeff n (G*U) := by
  intro n hn
  simp only [coeff_mul]
  apply Finset.sum_congr rfl
  intro ij hij
  have hs : ij.1 + ij.2 = n := by simpa using hij
  rw [eqc ij.1 (by omega)]

lemma neg_one_two (z : ℤ) : (Int.negOnePow z : ZMod 2) = 1 := by
  rcases z.even_or_odd with h | h
  · rw [Int.negOnePow_even _ h]; decide
  · rw [Int.negOnePow_odd _ h]; decide

lemma pentagonal_prefix (K N : ℕ) (hKN : N ≤ (K+1)^2) (n : ℕ) (hn : n < N) :
    coeff n (∑ i ∈ Finset.range (2*K+1), (X : (ZMod 2)⟦X⟧) ^ pentagonal ((i:ℤ)-K)) =
      coeff n (pentagonalSeries (ZMod 2)) := by
  rw [map_sum]
  by_cases hit : n ∈ Set.range pentagonal
  · obtain ⟨z, rfl⟩ := hit
    have hz := z_square z
    have bound : (pentagonal z : ℤ) < ((K:ℤ)+1)^2 := by exact_mod_cast (lt_of_lt_of_le hn hKN)
    have hzK : -(K:ℤ) ≤ z ∧ z ≤ K := by
      constructor
      · by_contra! h
        have := mul_nonneg (show 0 ≤ -z-(K+1:ℤ) by omega) (show 0 ≤ -z+(K+1:ℤ) by omega)
        nlinarith
      · by_contra! h
        have := mul_nonneg (show 0 ≤ z-(K+1:ℤ) by omega) (show 0 ≤ z+(K+1:ℤ) by omega)
        nlinarith
    have hcast : (((z+K).toNat : ℕ) : ℤ) = z+K := Int.toNat_of_nonneg (by omega)
    rw [Finset.sum_eq_single (z+K).toNat]
    · rw [show (((z+K).toNat : ℕ) : ℤ)-K=z by omega, coeff_X_pow, if_pos rfl,
        coeff_pentagonalSeries_pentagonal, neg_one_two]
    · intro i _ hi
      have hd : pentagonal z ≠ pentagonal ((i:ℤ)-K) := by
        intro he
        have := pentagonal_injective he
        omega
      simp [coeff_X_pow, hd]
    · intro h
      exact False.elim (h (Finset.mem_range.mpr (by omega)))
  · rw [coeff_pentagonalSeries_eq_zero _ hit]
    apply Finset.sum_eq_zero
    intro i _
    have hd : n ≠ pentagonal ((i:ℤ)-K) := fun h ↦ hit ⟨_, h.symm⟩
    simp [coeff_X_pow, hd]

lemma certificate {b N K : ℕ} (hKN : N ≤ (K+1)^2)
    (check : (Nat.rec (motive := fun _ ↦ ℕ) 0 (fun i acc ↦ acc ^^^ (b <<< pentagonal ((i:ℤ)-K))) (2*K+1)) % 2^N = 1) :
    ∀ n < N, b.testBit n = true ↔ Odd (Nat.partitionNumber n) := by
  let B : (ZMod 2)⟦X⟧ := mk fun n ↦ if b.testBit n then 1 else 0
  let E := pentagonalSeries (ZMod 2)
  let P := mk fun n ↦ (Nat.partitionNumber n : ZMod 2)
  let T := ∑ i ∈ Finset.range (2*K+1), (X : (ZMod 2)⟦X⟧) ^ pentagonal ((i:ℤ)-K)
  have finiteE : ∀ i < N, coeff i T = coeff i E := pentagonal_prefix K N hKN
  have inverse : ∀ i < N, coeff i (B*E) = coeff i 1 := by
    intro i hi
    have emul := prefix_mul T E B finiteE i hi
    rw [mul_comm T B, mul_comm E B] at emul
    rw [← emul]
    change coeff i ((mk fun n ↦ if b.testBit n then (1 : ZMod 2) else 0) * T) = _
    dsimp only [T]
    rw [← xor_product, coeff_mk, coeff_one]
    have hbit := congrArg (fun q : ℕ ↦ q.testBit i) check
    simp only [Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and] at hbit
    rw [hbit]
    cases i with
    | zero => decide
    | succ j => simp [Nat.testBit_add_one]
  have hEP : E*P=1 := by rw [mul_comm]; exact prod_eq_one
  intro n hn
  have hp := prefix_mul (B*E) 1 P inverse n hn
  rw [mul_assoc, hEP, mul_one, one_mul] at hp
  simp only [B, P, coeff_mk] at hp
  have oddEq : Odd (Nat.partitionNumber n) ↔ (Nat.partitionNumber n : ZMod 2) = 1 := by
    rw [Nat.odd_iff]
    change _ ↔ (Nat.partitionNumber n : ZMod 2) = ((1:ℕ) : ZMod 2)
    rw [ZMod.natCast_eq_natCast_iff]
    rfl
  rw [oddEq, ←hp]
  cases b.testBit n <;> decide

lemma byte_count (b : ℕ) :
    (∑ i ∈ Finset.range 8, if b.testBit i then 1 else 0) =
    (let x := b % 256
     let u := x - ((x >>> 1) &&& 85)
     let v := (u &&& 51) + ((u >>> 2) &&& 51)
     (v + (v >>> 4)) &&& 15) := by
  have table : ∀ a : Fin 256,
      (∑ i ∈ Finset.range 8, if a.val.testBit i then 1 else 0) =
      (let u := a.val - ((a.val >>> 1) &&& 85)
       let v := (u &&& 51) + ((u >>> 2) &&& 51)
       (v + (v >>> 4)) &&& 15) := by decide +kernel
  rw [← table ⟨b%256, Nat.mod_lt _ (by decide)⟩]
  apply Finset.sum_congr rfl
  intro i hi
  have h := Nat.testBit_mod_two_pow b 8 i
  simp only [decide_eq_true (Finset.mem_range.mp hi), Bool.true_and] at h
  rw [h]

/-- Split into bytes before evaluating their Hamming weights. -/
lemma byte_tree (d b : ℕ) :
    (∑ i ∈ Finset.range (2^(d+3)), if b.testBit i then 1 else 0) =
    Nat.rec (motive := fun _ ↦ ℕ → ℕ)
      (fun n ↦ let x := n % 256
               let u := x - ((x >>> 1) &&& 85)
               let v := (u &&& 51) + ((u >>> 2) &&& 51)
               (v + (v >>> 4)) &&& 15)
      (fun j f x ↦ f (x % 2^(2^(j+3))) + f (x >>> 2^(j+3))) d b := by
  induction d generalizing b with
  | zero => exact byte_count b
  | succ d ih =>
    rw [show d+1+3=(d+3)+1 by omega, pow_succ, Nat.mul_two, Finset.sum_range_add]
    change _ + _ = _ + _
    congr 1
    · rw [← ih]
      apply Finset.sum_congr rfl
      intro i hi
      simp [Nat.testBit_mod_two_pow, Finset.mem_range.mp hi]
    · simpa only [Nat.testBit_shiftRight] using ih (b >>> 2^(d+3))

lemma count_from_certificate (b m : ℕ) (hc : ∀ i < m, b.testBit i = true ↔ Odd (Nat.partitionNumber i)) :
    ((Finset.range m).filter fun i ↦ Odd (Nat.partitionNumber i)).card =
    ∑ i ∈ Finset.range m, if b.testBit i then 1 else 0 := by
  symm
  calc
    _ = ∑ i ∈ Finset.range m, if Odd (Nat.partitionNumber i) then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      simp only [hc i (Finset.mem_range.mp hi)]
    _ = _ := by simp

lemma count_le {K : ℕ} {x : ℝ} (hx : 0 ≤ x) (hk : ∀ n < K, (n:ℝ) ≤ x) :
    ((Finset.range K).filter fun n ↦ Odd (Nat.partitionNumber n)).card ≤
      {n : ℕ | n ≤ x ∧ Odd (Nat.partitionNumber n)}.ncard := by
  have ht : {n : ℕ | n ≤ x ∧ Odd (Nat.partitionNumber n)}.Finite := by
    refine (Set.finite_Iic ⌊x⌋₊).subset ?_
    intro n hn
    exact (Nat.le_floor_iff hx).2 hn.1
  rw [← Set.ncard_coe_finset]
  apply Set.ncard_le_ncard _ ht
  intro n hn
  obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hn
  exact ⟨hk n (Finset.mem_range.mp ha), hb⟩


/-- Multiply the sixteen polynomials E(X^(2^j)) in F₂[X]/(X^65536).
The inverse-product certificate below checks every coefficient independently. -/
private def bits : ℕ :=
  Nat.rec (motive := fun _ ↦ ℕ) 1 (fun j acc ↦
    let stride := 2^j
    let K := 256 >>> (j/2)
    (Nat.rec (motive := fun _ ↦ ℕ) 0 (fun i product ↦
      let shift := stride * pentagonal ((i:ℤ)-K)
      if shift < 65536 then product ^^^ (acc <<< shift) else product) (2*K+1)) % 2^65536) 16

set_option maxRecDepth 100000 in
private theorem valid : ∀ i < 65536, bits.testBit i = true ↔ Odd (Nat.partitionNumber i) := by
  apply @certificate bits 65536 256 (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
private theorem prefix8 :
    ((Finset.range 8).filter fun i ↦ Odd (Nat.partitionNumber i)).card = 7 := by
  rw [count_from_certificate bits 8 (fun i hi ↦ valid i (by omega))]
  rw [show (8:ℕ) = 2^(0+3) by decide, byte_tree 0 bits]
  decide +kernel

set_option maxRecDepth 100000 in
private theorem prefix13 :
    ((Finset.range 13).filter fun i ↦ Odd (Nat.partitionNumber i)).card = 8 := by
  rw [count_from_certificate bits 13 (fun i hi ↦ valid i (by omega))]
  decide +kernel

set_option maxRecDepth 100000 in
private theorem prefix19 :
    ((Finset.range 19).filter fun i ↦ Odd (Nat.partitionNumber i)).card = 13 := by
  rw [count_from_certificate bits 19 (fun i hi ↦ valid i (by omega))]
  decide +kernel

set_option maxRecDepth 100000 in
private theorem prefix64 :
    ((Finset.range 64).filter fun i ↦ Odd (Nat.partitionNumber i)).card = 37 := by
  rw [count_from_certificate bits 64 (fun i hi ↦ valid i (by omega))]
  rw [show (64:ℕ) = 2^(3+3) by decide, byte_tree 3 bits]
  decide +kernel

set_option maxRecDepth 100000 in
private theorem prefix1024 :
    ((Finset.range 1024).filter fun i ↦ Odd (Nat.partitionNumber i)).card = 537 := by
  rw [count_from_certificate bits 1024 (fun i hi ↦ valid i (by omega))]
  rw [show (1024:ℕ) = 2^(7+3) by decide, byte_tree 7 bits]
  decide +kernel

set_option maxRecDepth 100000 in
private theorem prefix65536 :
    ((Finset.range 65536).filter fun i ↦ Odd (Nat.partitionNumber i)).card = 32995 := by
  rw [count_from_certificate bits 65536 (fun i hi ↦ valid i (by omega))]
  rw [show (65536:ℕ) = 2^(13+3) by decide, byte_tree 13 bits]
  decide +kernel

private theorem interval_bound (A B J C : ℕ) {x : ℝ} (hx : 1 < x)
    (lo : (A:ℝ) ≤ x) (hi : x ≤ (B:ℝ))
    (powBound : (2:ℕ)^J ≤ A^10)
    (sqBound : 45700^2*B ≤ (693*J*C)^2) :
    4.57 * Real.sqrt x / Real.log x ≤ C := by
  have x0 : 0 ≤ x := by linarith
  have hp : (2:ℝ)^J ≤ (A:ℝ)^10 := by exact_mod_cast powBound
  have hh := Real.log_le_log (pow_pos (by norm_num : (0:ℝ)<2) J)
    (hp.trans (pow_le_pow_left₀ (by positivity) lo 10))
  rw [Real.log_pow, Real.log_pow] at hh
  have hlog : (0.693:ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hj := mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg J : 0 ≤ (J:ℝ))
  have lg : (0.693:ℝ) * J ≤ 10 * Real.log x := by
    norm_num at hh
    nlinarith only [hh, hj]
  have bnd : (45700:ℝ)^2 * (B:ℝ) ≤ (693*(J:ℝ)*C)^2 := by exact_mod_cast sqBound
  have u : (45700:ℝ)*Real.sqrt x ≤ 693*J*C := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt x0]
    exact (mul_le_mul_of_nonneg_left hi (by positivity)).trans bnd
  apply (div_le_iff₀ (Real.log_pos hx)).2
  have l := mul_le_mul_of_nonneg_right lg (Nat.cast_nonneg C : 0 ≤ (C:ℝ))
  nlinarith only [u, l]

private theorem lift_count (A M C : ℕ) {x : ℝ} (hlo : (A:ℝ) ≤ x)
    (hM : M ≤ A+1)
    (hcard : ((Finset.range M).filter fun n ↦ Odd (Nat.partitionNumber n)).card = C) :
    (C:ℝ) ≤ ({n : ℕ | n ≤ x ∧ Odd (Nat.partitionNumber n)}.ncard : ℝ) := by
  have h := @count_le M x ((Nat.cast_nonneg A).trans hlo) (by
    intro n hn
    exact (Nat.cast_le.mpr (show n ≤ A by omega)).trans hlo)
  rw [hcard] at h
  exact_mod_cast h

theorem finite_range : OMA.R_PartitionParity_bellaiche_nicolas_odd_explicit_R1_H1_R1.H1 := by
  intro x h7 hmax
  have xpos : 1 < x := by linarith
  norm_num at hmax
  by_cases high8 : x ≤ 8
  · exact (interval_bound 7 8 28 7 xpos h7 high8 (by decide) (by decide)).trans
      (lift_count 7 8 7 h7 (by decide) prefix8)
  have h8 : 8 ≤ x := (lt_of_not_ge high8).le
  by_cases high10 : x ≤ 10
  · exact (interval_bound 8 10 30 7 xpos h8 high10 (by decide) (by decide)).trans
      (lift_count 8 8 7 h8 (by decide) prefix8)
  have h10 : 10 ≤ x := (lt_of_not_ge high10).le
  by_cases high12 : x ≤ 12
  · exact (interval_bound 10 12 33 7 xpos h10 high12 (by decide) (by decide)).trans
      (lift_count 10 8 7 h10 (by decide) prefix8)
  have h12 : 12 ≤ x := (lt_of_not_ge high12).le
  by_cases high18 : x ≤ 18
  · exact (interval_bound 12 18 35 8 xpos h12 high18 (by decide) (by decide)).trans
      (lift_count 12 13 8 h12 (by decide) prefix13)
  have h18 : 18 ≤ x := (lt_of_not_ge high18).le
  by_cases high64 : x ≤ 64
  · exact (interval_bound 18 64 41 13 xpos h18 high64 (by decide) (by decide)).trans
      (lift_count 18 19 13 h18 (by decide) prefix19)
  have h64 : 64 ≤ x := (lt_of_not_ge high64).le
  by_cases high1024 : x ≤ 1024
  · exact (interval_bound 64 1024 60 37 xpos h64 high1024 (by decide) (by decide)).trans
      (lift_count 64 64 37 h64 (by decide) prefix64)
  have h1024 : 1024 ≤ x := (lt_of_not_ge high1024).le
  by_cases high100000 : x ≤ 100000
  · exact (interval_bound 1024 100000 100 537 xpos h1024 high100000 (by decide) (by decide)).trans
      (lift_count 1024 1024 537 h1024 (by decide) prefix1024)
  have h100000 : 100000 ≤ x := (lt_of_not_ge high100000).le
  by_cases high100000000 : x ≤ 100000000
  · exact (interval_bound 100000 100000000 166 32995 xpos h100000 high100000000 (by decide) (by decide)).trans
      (lift_count 100000 65536 32995 h100000 (by decide) prefix65536)
  have h100000000 : 100000000 ≤ x := (lt_of_not_ge high100000000).le
  exact (interval_bound 100000000 10000000000 255 32995 xpos h100000000 hmax (by decide) (by decide)).trans
    (lift_count 100000000 65536 32995 h100000000 (by decide) prefix65536)

end OddParityCertificate

theorem OMA.solution : OMA.R_PartitionParity_bellaiche_nicolas_odd_explicit_R1_H1_R1.H1 := OddParityCertificate.finite_range
