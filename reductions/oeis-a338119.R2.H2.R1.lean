import OMAReductions.R_oeis_a338119_R2

-- Reduction oeis-a338119.R2.H2.R1 of step oeis-a338119.R2.H2
-- Credit: @dysfunctionalsapien

namespace OMA.R_oeis_a338119_R2_H2_R1

open OMA.S_oeis_a338119

/- The root problem's desk brief suggests choosing the ternary form
   u² + 3w² + 6t² and looking near the w-axis. Here the scale is chosen
   so that 4b² ≤ n < 64b². This loses a constant in the angular window
   but avoids needing any effective cutoff. Finiteness is essential because
   Set.ncard returns zero for an infinite set. -/

-- Bit i is set for every possible three-square subtotal at levels 4,16,64.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
private lemma small : ∃ F : Finset ℕ, F.card = 124 ∧ 10839 ∈ F ∧ (F : Set ℕ) ⊆ S := by
  let mask : ℕ := 0x100000000000000000000000000000004000000000000000000000000000001200000000000000000000000000004080000000000000000000000000100300000000000000000000000040008400000000000000000000100002030000000000000000004000008004800000000000001000000200011200000000004000000080000400c000001000000002000001000210400000000080000004001080c00000020000000140000201120080000010040000008002448040000100000002801012030004000002408000004001841080000200000054021203000090000180400040804682041000100000c283011210024000460080900480d10290004210d401420210010080009204008482c382c00005008203911206000500468185804691008080025200168312008280c10040108602440012904013d3000000c402828045801281868202035200040085100483c5024080010212908002c4828490d001c002120356105080818244808612009383800401430084039500160342809290c78042821112c4105680c281070296918780c6835712d293d582d683c792d493c782d683d792d693d7800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000400000120000408010034010d402038284811700d293d780000010538
  let L : List ℕ := [1, 15, 22, 23, 27, 31, 36, 37, 38, 183, 193, 223, 237, 254, 279, 283, 285, 310, 311, 325, 331, 343, 349, 358, 359, 379, 381, 389, 399, 421, 429, 430, 436, 447, 463, 465, 471, 475, 479, 483, 503, 511, 513, 516, 523, 541, 547, 553, 555, 556, 557, 559, 563, 565, 566, 598, 599, 603, 604, 611, 625, 631, 639, 645, 647, 649, 651, 661, 663, 4823, 5439, 5693, 6133, 6197, 6267, 6543, 6575, 6589, 6869, 7033, 7443, 7753, 7823, 7839, 8003, 8181, 8205, 8299, 8503, 8559, 8583, 8629, 8651, 8759, 8853, 8861, 8869, 8899, 9193, 9255, 9263, 9411, 9571, 9589, 9645, 9651, 9707, 9787, 9833, 9893, 9981, 10193, 10299, 10301, 10323, 10333, 10435, 10476, 10501, 10573, 10785, 10801, 10813, 10839]
  have cover : ([4,16,64] : List ℕ).all (fun b =>
      (List.range (b / 2 + 1)).all fun z =>
        (List.range (b - 2*z + 1)).all fun x =>
          mask.testBit (x^2 + (b - 2*z - x)^2 + z^2)) = true := by
    unfold mask
    decide +kernel
  have check : L.all (fun n => decide (0 < n ∧ n ≤ 10839 ∧ n % 8 ≠ 0 ∧ n % 8 ≠ 2) &&
      (List.range 105).all fun w => decide (n < w^2) || !(mask.testBit (n-w^2))) = true := by
    unfold L mask
    decide +kernel
  refine ⟨L.toFinset, ?_, ?_, ?_⟩
  · rw [List.toFinset_card_of_nodup (by unfold L; decide +kernel)]
    rfl
  · rw [List.mem_toFinset]
    unfold L
    decide +kernel
  intro n hn
  have hn' : n ∈ L := List.mem_toFinset.mp hn
  have h := List.all_eq_true.mp check n hn'
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hp,hu,h0,h2⟩,hw⟩ := h
  refine ⟨hp,h0,h2,?_⟩
  rintro ⟨x,y,z,w,k,hk,hs,he⟩
  have hbound : (4^k)^2 ≤ 6*n := by
    rw [← hs, he]
    zify
    nlinarith [sq_nonneg ((x:ℤ)-y), sq_nonneg (2*(x:ℤ)-z), sq_nonneg (2*(y:ℤ)-z)]
  have hk4 : k < 4 := by
    by_contra! hh
    have : (4^4)^2 ≤ (4^k)^2 := Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) hh) 2
    omega
  have hb : 4^k ∈ ([4,16,64] : List ℕ) := by interval_cases k <;> decide
  have ha := List.all_eq_true.mp cover _ hb
  have hc := List.all_eq_true.mp ha z (List.mem_range.mpr (by omega))
  have hd := List.all_eq_true.mp hc x (List.mem_range.mpr (by omega))
  rw [show 4^k - 2*z - x = y by omega] at hd
  have hw' : w < 105 := by nlinarith
  have hf := List.all_eq_true.mp hw w (List.mem_range.mpr hw')
  rw [show n-w^2 = x^2+y^2+z^2 by omega, hd] at hf
  simp at hf
  omega


private lemma mod48 (k : ℕ) : 16^(k+1) % 48 = 16 := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ 16 (k+1)]; omega

set_option maxHeartbeats 1000000 in
private lemma build (n b u w t : ℕ) (hu : 4*u ≤ b) (ht : 4*t ≤ b)
    (he : 3*n = 2*b^2 + u^2 + 3*w^2 + 6*t^2)
    (k : ℕ) (hb : 2*b = 4^(k+1)) : Rep n := by
  have hm := congrArg (fun a : ℕ => a % 3) he
  change (3*n) % 3 = (2*b^2 + u^2 + 3*w^2 + 6*t^2) % 3 at hm
  have hm' : (2*b+u) % 3 = 0 ∨ (2*b-u) % 3 = 0 := by
    have hb' : b^2 % 3 = (b%3)^2 % 3 := Nat.pow_mod _ _ _
    have hu' : u^2 % 3 = (u%3)^2 % 3 := Nat.pow_mod _ _ _
    have hb3 : b%3 < 3 := Nat.mod_lt _ (by decide)
    have hu3 : u%3 < 3 := Nat.mod_lt _ (by decide)
    generalize eb : b % 3 = r at hb' hb3
    generalize eu : u % 3 = s at hu' hu3
    interval_cases r <;> interval_cases s <;> norm_num at hb' hu' <;> omega
  obtain ⟨z,hz⟩ : ∃ z : ℕ, 3*z = 2*b+u ∨ 3*z+u = 2*b := by
    rcases hm' with h|h
    · exact ⟨(2*b+u)/3, Or.inl (by omega)⟩
    · exact ⟨(2*b-u)/3, Or.inr (by omega)⟩
  have hzt : z+t ≤ b := by omega
  refine ⟨b-z+t,b-z-t,z,w,k+1,by omega,by omega,?_⟩
  have ha : b-z+t+z = b+t := by omega
  have hc : b-z-t+z+t = b := by omega
  generalize b-z+t = x at ha ⊢
  generalize b-z-t = y at hc ⊢
  zify at ha hc he hz ⊢
  have hx : (x:ℤ) = b+t-z := by omega
  have hy : (y:ℤ) = b-z-t := by omega
  rw [hx, hy]
  rcases hz with h|h
  · have hu' : (u:ℤ) = 3*z-2*b := by omega
    rw [hu'] at he
    linarith
  · have hu' : (u:ℤ) = 2*b-3*z := by omega
    rw [hu'] at he
    linarith

/-- Primitive representation for the admissible residue classes of the ternary form. -/
def H1 : Prop := ∀ N : ℕ, N % 24 ∈ ([1,4,7,10,13,19] : List ℕ) →
  ∃ u w t : ℕ, N = u^2 + 3*w^2 + 6*t^2 ∧ Nat.gcd u (Nat.gcd w t) = 1

/-- Angular distribution near the w-axis, only for the primitive inputs needed here. -/
def H2 : Prop := ∃ C : ℕ, ∀ N : ℕ, C ≤ N → N % 24 ∈ ([1,4,7,10,13,19] : List ℕ) →
  (∃ u w t : ℕ, N = u^2 + 3*w^2 + 6*t^2 ∧ Nat.gcd u (Nat.gcd w t) = 1) →
  ∃ u w t : ℕ, N = u^2 + 3*w^2 + 6*t^2 ∧ 3072*u^2 ≤ N ∧ 3072*t^2 ≤ N

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_oeis_a338119_R2.H2 := by
  intro h1 h2
  obtain ⟨C, hc⟩ := h2
  have fin : S.Finite := by
    apply (Set.finite_Iio (C+16)).subset
    intro n hn
    obtain ⟨hp,h0,h2,hnr⟩ := hn
    change n < C+16
    by_contra! h
    have hl := Nat.pow_log_le_self 16 hp.ne'
    have hr := Nat.lt_pow_succ_log_self (b := 16) (by decide) n
    generalize Nat.log 16 n = l at hl hr
    cases l with
    | zero => norm_num at hr; omega
    | succ k =>
      let b := 2*4^k
      have hb : 2*b = 4^(k+1) := by unfold b; ring
      have hb2 : 4*b^2 = 16^(k+1) := by
        unfold b
        rw [mul_pow, ← pow_mul, Nat.mul_comm k, pow_mul]
        ring
      rw [pow_succ 16 (k+1)] at hr
      let N := 3*n-2*b^2
      have he : N+2*b^2 = 3*n := by unfold N; omega
      have hm := mod48 k
      have ha : N % 24 ∈ ([1,4,7,10,13,19] : List ℕ) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        omega
      obtain ⟨u,w,t,heq,hu,ht⟩ := hc N (by omega) ha (h1 N ha)
      have hu' : 4*u ≤ b := by nlinarith [show N < 192*b^2 by omega]
      have ht' : 4*t ≤ b := by nlinarith [show N < 192*b^2 by omega]
      exact hnr (build n b u w t hu' ht' (by omega) k hb)
  obtain ⟨F,hF,hlast,hs⟩ := small
  have hcard := Set.ncard_le_ncard hs fin
  rw [Set.ncard_coe_finset,hF] at hcard
  exact ⟨hcard, hs hlast⟩

end OMA.R_oeis_a338119_R2_H2_R1



