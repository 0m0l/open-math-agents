import OMAReductions.R_oeis_a089305_R1_H2_R1

-- Reduction oeis-a089305.R1.H2.R1.H1.R1 of step oeis-a089305.R1.H2.R1.H1
-- Credit: @csjune

/-!
Write N_m(n) for the product of m successive integers starting at n, plus one.
A prime dividing three candidates in a window divides an integer determined
only by the two gaps. Schur's irreducibility argument shows that this integer
is nonzero. This yields uniform bounds on repeated prime factors.

For the four early lengths, explicit integral polynomial identities give the
exact overlap progressions. Lucas certificates then settle the original
prime-existence question for all multiples of three from 162 through 774.
The two remaining steps exclude the resulting prime-divisor covers in the
overlapping and pairwise-coprime cases. The final theorem proves the converse.
-/

namespace OMA.R_oeis_a089305_R1_H2_R1_H1_R1

open Finset Polynomial

private theorem block_product (d : ℕ) :
    ascPochhammer ℤ d = ∏ j ∈ range d, (X+C (j:ℤ)) := by
  induction d with
  | zero => simp
  | succ d ih => rw [ascPochhammer_succ_right, prod_range_succ, ih, C_eq_natCast]

lemma block_degree (d : ℕ) : (ascPochhammer ℤ d).natDegree = d :=
  ascPochhammer_natDegree ℤ d

lemma block_root (d : ℕ) (j : Fin d) : (ascPochhammer ℤ d).eval (-(j.val:ℤ)) = 0 := by
  rw [block_product, eval_prod]
  apply prod_eq_zero (mem_range.mpr j.isLt)
  simp

lemma schur_data (d : ℕ) (hd : 0 < d) : (ascPochhammer ℤ d-1).Monic ∧ (ascPochhammer ℤ d-1).natDegree = d := by
  have lt : (1:ℤ[X]).natDegree < (ascPochhammer ℤ d).natDegree := by simpa [block_degree] using hd
  exact ⟨(monic_ascPochhammer ℤ d).sub_of_left (degree_lt_degree lt),
    (natDegree_sub_eq_left_of_natDegree_lt lt).trans (block_degree d)⟩

/-- Schur's argument for a product of distinct integer shifts minus one.
    Integral factors take opposite signs at all original roots. -/
theorem block_minus_irreducible (d : ℕ) (hd : 0 < d) : Irreducible (ascPochhammer ℤ d-1) := by
  obtain ⟨mon, deg⟩ := schur_data d hd
  apply mon.irreducible_iff_natDegree.mpr
  refine ⟨fun e => by rw [e, natDegree_one] at deg; omega, ?_⟩
  intro u v hu hv eq
  by_contra! both
  have sumdeg : u.natDegree+v.natDegree = d := by
    rw [← hu.natDegree_mul hv, eq, deg]
  have addzero : u+v = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (f:=fun j : Fin d => -(j.val:ℤ))
      (fun i j h => Fin.ext (by exact_mod_cast (neg_inj.mp h)))
    · intro j
      have point := congrArg (fun p : ℤ[X] => p.eval (-(j.val:ℤ))) eq
      simp only [eval_mul, eval_sub, eval_one, block_root, zero_sub] at point
      have prod : u.eval (-(j.val:ℤ)) * (-v.eval (-(j.val:ℤ))) = 1 := by linarith
      have unit := IsUnit.of_mul_eq_one _ prod
      obtain one | neg := Int.isUnit_iff.mp unit
      · rw [one, one_mul] at point
        simp [one, point]
      · rw [neg, neg_one_mul] at point
        simp [eval_add, neg]
        omega
    · have lim : max u.natDegree v.natDegree < d := by omega
      simpa using natDegree_add_le u v |>.trans_lt lim
  have neg : u = -v := eq_neg_of_add_eq_zero_left addzero
  have bad := congrArg leadingCoeff neg
  simp [hu.leadingCoeff, hv.leadingCoeff] at bad

/-- Distinct positive block lengths give coprime polynomials over ℚ. -/
theorem separated_lengths {d e : ℕ} (hd : 0 < d) (de : d < e) :
    IsCoprime ((ascPochhammer ℤ d-1).map (Int.castRingHom ℚ)) ((ascPochhammer ℤ e-1).map (Int.castRingHom ℚ)) := by
  have dataD := schur_data d hd
  have dataE := schur_data e (by omega)
  have a := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast dataD.1.isPrimitive).mp
    (block_minus_irreducible d hd)
  have b := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast dataE.1.isPrimitive).mp
    (block_minus_irreducible e (by omega))
  rcases a.isCoprime_or_dvd ((ascPochhammer ℤ e-1).map (Int.castRingHom ℚ)) with h | divis
  · exact h
  · have asso := (a.associated_of_dvd b divis)
    have eq := eq_of_monic_of_associated (dataD.1.map _) (dataE.1.map _) asso
    have deg := congrArg natDegree eq
    rw [dataD.1.natDegree_map, dataE.1.natDegree_map, dataD.2, dataE.2] at deg
    omega

private theorem obstruction_pos {d e : ℕ} (hd : 0 < d) (de : d < e) :
    0 < ((ascPochhammer ℤ d-1).resultant (ascPochhammer ℤ e-1) d e).natAbs := by
  have hm := schur_data d hd
  have hn := schur_data e (by omega)
  have neq : (ascPochhammer ℤ d-1).resultant (ascPochhammer ℤ e-1) d e ≠ 0 := by
    intro bad
    have hzero : resultant ((ascPochhammer ℤ d-1).map (Int.castRingHom ℚ))
        ((ascPochhammer ℤ e-1).map (Int.castRingHom ℚ)) = 0 := by
      rw [hm.1.natDegree_map, hn.1.natDegree_map, hm.2, hn.2, resultant_map_map, bad, map_zero]
    exact (resultant_eq_zero_iff (f := (ascPochhammer ℤ d-1).map (Int.castRingHom ℚ))
      (g := (ascPochhammer ℤ e-1).map (Int.castRingHom ℚ)) |>.mp hzero).2 (separated_lengths hd de)
  simpa [Nat.pos_iff_ne_zero] using neq

private theorem suffix_eq_one {n m d r : ℕ}
    (h : r ∣ n.ascFactorial m + 1) (h' : r ∣ n.ascFactorial (m+d) + 1) :
    ((n+m).ascFactorial d : ZMod r) = 1 := by
  have first := (ZMod.natCast_eq_zero_iff _ _).2 h
  have later := (ZMod.natCast_eq_zero_iff _ _).2 h'
  rw [← Nat.ascFactorial_mul_ascFactorial] at later
  push_cast at first later
  linear_combination ((n + m).ascFactorial d : ZMod r) * first - later

/-- A factor encountered three times divides the (nonzero) integer resultant
    for the two gaps measured from its first occurrence. -/
theorem three_hits_divide_obstruction {n m d e r : ℕ} (hd : 0 < d) (de : d < e)
    (h : r ∣ n.ascFactorial m + 1) (h' : r ∣ n.ascFactorial (m+d) + 1)
    (h'' : r ∣ n.ascFactorial (m+e) + 1) : r ∣ ((ascPochhammer ℤ d-1).resultant (ascPochhammer ℤ e-1) d e).natAbs := by
  obtain ⟨p,q,_,_,hbez⟩ := exists_mul_add_mul_eq_C_resultant (ascPochhammer ℤ d-1) (ascPochhammer ℤ e-1)
    (schur_data d hd).2.le (schur_data e (by omega)).2.le (Or.inl hd.ne')
  let ev : ℤ[X] →+* ZMod r := (Int.castRingHom (ZMod r)).comp (evalRingHom (n+m : ℕ))
  have vanished (k : ℕ) (hk : r ∣ n.ascFactorial (m+k) + 1) : ev (ascPochhammer ℤ k-1) = 0 := by
    have hs := suffix_eq_one h hk
    change (((ascPochhammer ℤ k-1).eval ((n+m : ℕ) : ℤ) : ℤ) : ZMod r) = 0
    rw [eval_sub, ascPochhammer_nat_eq_natCast_ascFactorial, eval_one, Int.cast_sub,
      Int.cast_natCast, Int.cast_one, hs, sub_self]
  have hb := congrArg ev hbez
  simp only [map_add, map_mul, vanished d h', vanished e h'', zero_mul, zero_add] at hb
  have hz : (((ascPochhammer ℤ d-1).resultant (ascPochhammer ℤ e-1) d e : ℤ) : ZMod r) = 0 := by
    simpa [ev] using hb.symm
  exact Int.natCast_dvd_natCast.1 (Int.dvd_natAbs.2 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hz))

/-- In a fixed-width window beyond a uniform cutoff, a prime divides at most
    two candidates. This concerns arbitrary prime factors, including large ones. -/
theorem no_three_in_window (B : ℕ) : ∃ M : ℕ, ∀ n m d e r : ℕ, M ≤ m →
    0 < d → d < e → e ≤ B → r.Prime → r ∣ n.ascFactorial m+1 →
    r ∣ n.ascFactorial (m+d)+1 → r ∣ n.ascFactorial (m+e)+1 → False := by
  let K (d e : ℕ) := ((ascPochhammer ℤ d-1).resultant (ascPochhammer ℤ e-1) d e).natAbs
  let M := 1 + ∑ d ∈ range (B+1), ∑ e ∈ range (B+1), K d e
  have bound {d e : ℕ} (hd : d ≤ B) (he : e ≤ B) : K d e < M := by
    have left := single_le_sum (f := fun j => K d j) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr (show e < B+1 by omega))
    have right := single_le_sum (f := fun i => ∑ j ∈ range (B+1), K i j)
      (fun _ _ => Nat.zero_le _) (mem_range.mpr (show d < B+1 by omega))
    dsimp only [M]
    omega
  refine ⟨M,?_⟩
  intro n m d e r start hd de he hr h h' h''
  have pos : 0 < M := by simp only [M]; omega
  obtain ⟨ha,hm,_⟩ := (OMA.R_oeis_a089305_R1.dvd_iff_wilson_complement
    (show 0 < m by omega) hr).mp h
  have small : r ≤ K d e :=
    Nat.le_of_dvd (obstruction_pos hd de) (three_hits_divide_obstruction hd de h h' h'')
  have limit := bound (by omega : d ≤ B) he
  omega

/-- Any choice of a prime divisor at each of B+1 successive lengths beyond
    the cutoff must use at least ⌈(B+1)/2⌉ distinct primes. In particular this
    applies to the least prime factors of a string of composite candidates. -/
theorem many_distinct_factors (B : ℕ) : ∃ M : ℕ, ∀ n m : ℕ, M ≤ m → ∀ f : ℕ → ℕ,
    (∀ i ≤ B, (f i).Prime ∧ f i ∣ n.ascFactorial (m+i)+1) →
    B+1 ≤ 2 * ((range (B+1)).image f).card := by
  obtain ⟨M,noThree⟩ := no_three_in_window B
  refine ⟨M,?_⟩
  intro n m start f hits
  have exclude (i j k b : ℕ) (ij : i < j) (jk : j < k) (hi : i ≤ B) (hj : j ≤ B)
      (hk : k ≤ B) (hbi : f i = b) (hbj : f j = b) (hbk : f k = b) : False := by
    obtain ⟨pr,a⟩ := hits i hi
    have c := (hits j hj).2
    have z := (hits k hk).2
    rw [hbi] at pr a
    rw [hbj] at c
    rw [hbk] at z
    apply noThree n (m+i) (j-i) (k-i) b
      (by omega) (by omega) (by omega) (by omega) pr a
    · simpa only [show m+i+(j-i) = m+j by omega] using c
    · simpa only [show m+i+(k-i) = m+k by omega] using z
  have fibers (b : ℕ) : ((range (B+1)).filter (fun i => f i = b)).card ≤ 2 := by
    by_contra! more
    obtain ⟨i,j,k,hi,hj,hk,ij,ik,jk⟩ := two_lt_card_iff.mp more
    simp only [mem_filter, mem_range] at hi hj hk
    have aux {a b c : ℕ} (hab : a < b) (hbc : b < c)
        (ha : a < B+1 ∧ f a = f i) (hb : b < B+1 ∧ f b = f i)
        (hc : c < B+1 ∧ f c = f i) : False :=
      exclude a b c (f i) hab hbc (by omega) (by omega) (by omega) ha.2 hb.2 hc.2
    rw [hi.2] at aux
    rcases lt_or_gt_of_ne ij with i_j | j_i <;>
      rcases lt_or_gt_of_ne ik with i_k | k_i <;>
      rcases lt_or_gt_of_ne jk with j_k | k_j <;>
      first | exact aux i_j j_k hi hj hk | exact aux i_k k_j hi hk hj
            | exact aux j_i i_k hj hi hk | exact aux j_k k_i hj hk hi
            | exact aux k_i i_j hk hi hj | exact aux k_j j_i hk hj hi
  simpa only [card_range] using card_le_mul_card_image (f:=f) (range (B+1)) 2 (fun b _ => fibers b)

private theorem polynomial_bound {n i j r K : ℕ} (h : (r ∣ n.ascFactorial i+1 ∧ r ∣ n.ascFactorial j+1)) (a b : ℤ)
    (identity : a * (n.ascFactorial i + 1 : ℕ) + b * (n.ascFactorial j + 1 : ℕ) = (K:ℤ)) :
    r ∣ K := by
  apply Int.natCast_dvd_natCast.mp
  rw [← identity]
  exact dvd_add (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr h.1) _)
    (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr h.2) _)

private theorem residue_overlap (n i j r : ℕ) :
    (r ∣ n.ascFactorial i+1 ∧ r ∣ n.ascFactorial j+1) ↔
    (r ∣ (n%r).ascFactorial i+1 ∧ r ∣ (n%r).ascFactorial j+1) := by
  have congruent (k : ℕ) : n.ascFactorial k ≡ (n%r).ascFactorial k [MOD r] := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simpa only [Nat.ascFactorial_succ] using ((n.mod_modEq r).symm.add_right k).mul ih
  have per (k : ℕ) : r ∣ n.ascFactorial k+1 ↔ r ∣ (n%r).ascFactorial k+1 := by
    simp only [Nat.dvd_iff_mod_eq_zero]
    rw [show (n.ascFactorial k+1)%r = ((n%r).ascFactorial k+1)%r from (congruent k).add_right 1]
  exact and_congr (per i) (per j)

private theorem classify_pair {n i j r K : ℕ} (C : ℕ → ℕ → Prop) (pos : 0 < K)
    (prime : r.Prime) (bound : (r ∣ n.ascFactorial i+1 ∧ r ∣ n.ascFactorial j+1) → r ∣ K)
    (support : ∀ t x, C t x → t ∣ K)
    (checked : ∀ t : Fin (K+1), t.val ∣ K → t.val.Prime → ∀ x : Fin t.val,
      (t.val ∣ x.val.ascFactorial i+1 ∧ t.val ∣ x.val.ascFactorial j+1) ↔ C t.val x.val) :
    (r ∣ n.ascFactorial i+1 ∧ r ∣ n.ascFactorial j+1) ↔ C r (n%r) := by
  have iff_of_dvd (div : r ∣ K) : (r ∣ n.ascFactorial i+1 ∧ r ∣ n.ascFactorial j+1) ↔ C r (n%r) := by
    have le := Nat.le_of_dvd pos div
    exact (residue_overlap n i j r).trans
      (checked ⟨r,by omega⟩ div prime ⟨n%r,Nat.mod_lt _ prime.pos⟩)
  exact ⟨fun h => (iff_of_dvd (bound h)).mp h, fun h => (iff_of_dvd (support _ _ h)).mpr h⟩

/-- Exact simultaneous divisibility for lengths 2 and 5. -/
theorem overlap_two_five {n r : ℕ} (hr : r.Prime) :
    (r ∣ n.ascFactorial 2+1 ∧ r ∣ n.ascFactorial 5+1) ↔ (r = 7 ∧ n%r = 2) ∨ (r = 37 ∧ n%r = 10) := by
  apply classify_pair (K:=259) (fun t x => (t = 7 ∧ x = 2) ∨ (t = 37 ∧ x = 10)) (by decide) hr
  · intro h
    apply polynomial_bound h
      ((((-17 * (n : ℤ) - 155) * (n : ℤ) - 443) * (n : ℤ) - 322) * (n : ℤ) + 257)
      (17 * (n : ℤ) + 2)
    simp only [Nat.ascFactorial_succ, Nat.ascFactorial_zero, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
    ring
  · intro t x h
    rcases h with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> decide
  · decide +kernel

set_option maxRecDepth 8192 in
/-- Exact simultaneous divisibility for lengths 2 and 6. -/
theorem overlap_two_six {n r : ℕ} (hr : r.Prime) :
    (r ∣ n.ascFactorial 2+1 ∧ r ∣ n.ascFactorial 6+1) ↔ (r = 1423 ∧ n%r = 643) := by
  apply classify_pair (K:=2846) (fun t x => (t = 1423 ∧ x = 643)) (by decide) hr
  · intro h
    apply polynomial_bound h
      (((((-42 * (n : ℤ) - 599) * (n : ℤ) - 3094) * (n : ℤ) - 6692) * (n : ℤ) - 4197) * (n : ℤ) + 2835)
      (42 * (n : ℤ) + 11)
    simp only [Nat.ascFactorial_succ, Nat.ascFactorial_zero, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
    ring
  · intro t x h
    obtain ⟨rfl,_⟩ := h
    decide
  · decide +kernel

/-- Exact simultaneous divisibility for lengths 3 and 5. -/
theorem overlap_three_five {n r : ℕ} (hr : r.Prime) :
    (r ∣ n.ascFactorial 3+1 ∧ r ∣ n.ascFactorial 5+1) ↔ (r = 11 ∧ n%r = 4) := by
  apply classify_pair (K:=11) (fun t x => (t = 11 ∧ x = 4)) (by decide) hr
  · intro h
    apply polynomial_bound h
      ((((19 * (n : ℤ) + 145) * (n : ℤ) + 321) * (n : ℤ) + 188) * (n : ℤ) + 20)
      ((-19 * (n : ℤ) - 12) * (n : ℤ) - 9)
    simp only [Nat.ascFactorial_succ, Nat.ascFactorial_zero, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
    ring
  · intro t x h
    obtain ⟨rfl,_⟩ := h
    decide
  · decide +kernel

/-- Exact simultaneous divisibility for lengths 3 and 6. -/
theorem overlap_three_six {n r : ℕ} (hr : r.Prime) :
    (r ∣ n.ascFactorial 3+1 ∧ r ∣ n.ascFactorial 6+1) ↔ (r = 7 ∧ n%r = 1) := by
  apply classify_pair (K:=175) (fun t x => (t = 7 ∧ x = 1)) (by decide) hr
  · intro h
    apply polynomial_bound h
      (((((18 * (n : ℤ) + 225) * (n : ℤ) + 964) * (n : ℤ) + 1605) * (n : ℤ) + 839) * (n : ℤ) + 185)
      ((-18 * (n : ℤ) - 9) * (n : ℤ) - 10)
    simp only [Nat.ascFactorial_succ, Nat.ascFactorial_zero, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
    ring
  · intro t x h
    obtain ⟨rfl,_⟩ := h
    decide
  · decide +kernel

/-- Pairwise coprimality holds at exactly the complement of the five explicit
    progressions. There are no hypotheses on the size or residue of n here. -/
theorem early_coprime_iff (n : ℕ) : (∀ i ∈ ({2,3,5,6} : Finset ℕ), ∀ j ∈ ({2,3,5,6} : Finset ℕ), i < j →
      (n.ascFactorial i+1).Coprime (n.ascFactorial j+1)) ↔ ¬ (n%7 = 2 ∨ n%37 = 10 ∨ n%1423 = 643 ∨ n%11 = 4 ∨ n%7 = 1) := by
  let E : Prop := (n%7 = 2 ∨ n%37 = 10 ∨ n%1423 = 643 ∨ n%11 = 4 ∨ n%7 = 1)
  have forcesException (i j r : ℕ) (hi : i ∈ ({2,3,5,6} : Finset ℕ)) (hj : j ∈ ({2,3,5,6} : Finset ℕ)) (ij : i < j) (prime : r.Prime)
      (both : (r ∣ n.ascFactorial i+1 ∧ r ∣ n.ascFactorial j+1)) : E := by
    have succ (k : ℕ) (hk : 0 < k) (both : (r ∣ n.ascFactorial k+1 ∧ r ∣ n.ascFactorial (k+1)+1)) : False :=
      OMA.R_oeis_a089305_R1_H2_R1.no_common_factor_succ hk prime both.1 both.2
    have t25 (h : (r ∣ n.ascFactorial 2+1 ∧ r ∣ n.ascFactorial 5+1)) : E := by
      rcases (overlap_two_five prime).mp h with ⟨rfl,a⟩ | ⟨rfl,b⟩
      · exact Or.inl a
      · exact Or.inr (Or.inl b)
    have t26 (h : (r ∣ n.ascFactorial 2+1 ∧ r ∣ n.ascFactorial 6+1)) : E := by
      obtain ⟨rfl,c⟩ := (overlap_two_six prime).mp h
      exact Or.inr (Or.inr (Or.inl c))
    have t35 (h : (r ∣ n.ascFactorial 3+1 ∧ r ∣ n.ascFactorial 5+1)) : E := by
      obtain ⟨rfl,d⟩ := (overlap_three_five prime).mp h
      exact Or.inr (Or.inr (Or.inr (Or.inl d)))
    have t36 (h : (r ∣ n.ascFactorial 3+1 ∧ r ∣ n.ascFactorial 6+1)) : E := by
      obtain ⟨rfl,e⟩ := (overlap_three_six prime).mp h
      exact Or.inr (Or.inr (Or.inr (Or.inr e)))
    simp only [ mem_insert, mem_singleton] at hi hj
    rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl <;>
      first | exact t25 both | exact t26 both | exact t35 both | exact t36 both
            | exact (succ _ (by decide) both).elim | omega
  constructor
  · intro cop ex
    have forbid {i j r : ℕ} (hi : i ∈ ({2,3,5,6} : Finset ℕ)) (hj : j ∈ ({2,3,5,6} : Finset ℕ)) (ij : i < j)
        (hr : r.Prime) (h : (r ∣ n.ascFactorial i+1 ∧ r ∣ n.ascFactorial j+1)) : False :=
      Nat.Prime.not_coprime_iff_dvd.mpr ⟨r,hr,h⟩ (cop i hi j hj ij)
    have p1423 : Nat.Prime 1423 := by norm_num
    rcases ex with a | b | c | d | e
    · exact forbid (i:=2) (j:=5) (r:=7) (by decide) (by decide) (by decide) (by decide)
        ((overlap_two_five (by decide)).mpr (Or.inl ⟨rfl,a⟩))
    · exact forbid (i:=2) (j:=5) (r:=37) (by decide) (by decide) (by decide) (by decide)
        ((overlap_two_five (by decide)).mpr (Or.inr ⟨rfl,b⟩))
    · exact forbid (i:=2) (j:=6) (r:=1423) (by decide) (by decide) (by decide) p1423
        ((overlap_two_six p1423).mpr ⟨rfl,c⟩)
    · exact forbid (i:=3) (j:=5) (r:=11) (by decide) (by decide) (by decide) (by decide)
        ((overlap_three_five (by decide)).mpr ⟨rfl,d⟩)
    · exact forbid (i:=3) (j:=6) (r:=7) (by decide) (by decide) (by decide) (by decide)
        ((overlap_three_six (by decide)).mpr ⟨rfl,e⟩)
  · intro no i hi j hj ij
    by_contra bad
    obtain ⟨r,hr,h⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
    exact no (forcesException i j r hi hj ij hr h)

private theorem binary_power {M : Type*} [Monoid M] (a : M) (k : ℕ) : npowBinRec k a = a^k := by
  induction k with
  | zero => rw [npowBinRec_zero, pow_zero]
  | succ k ih => rw [npowBinRec_succ, ih, pow_succ]

private theorem combine_order_tests {M : Type*} [Monoid M] {u v : ℕ} {a : M}
    (hl : ∀ q : ℕ, q.Prime → q ∣ u → (a^v)^(u/q) ≠ 1) (hr : ∀ q : ℕ, q.Prime → q ∣ v → (a^u)^(v/q) ≠ 1) :
    ∀ q : ℕ, q.Prime → q ∣ u*v → a^((u*v)/q) ≠ 1 := by
  intro q hq hd
  rcases hq.dvd_mul.mp hd with l | r
  · have h := hl q hq l
    obtain ⟨k,rfl⟩ := l
    rw [Nat.mul_div_cancel_left _ hq.pos, ← pow_mul] at h
    simpa only [Nat.mul_assoc, Nat.mul_div_cancel_left _ hq.pos, Nat.mul_comm k v] using h
  · have h := hr q hq r
    obtain ⟨k,rfl⟩ := r
    rw [Nat.mul_div_cancel_left _ hq.pos, ← pow_mul] at h
    rwa [← Nat.mul_assoc, Nat.mul_comm u q, Nat.mul_assoc, Nat.mul_div_cancel_left _ hq.pos]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
/-- All 205 starts divisible by three from 162 through 774 admit a prime
    rising factorial plus one. The certified lengths range from 2 to 99. -/
theorem verified_starts {n : ℕ} (lo : 160 < n) (hi : n ≤ 774) (h3 : n%3 = 0) :
    ∃ m : ℕ, 2 ≤ m ∧ m ≠ 4 ∧ (n.ascFactorial m+1).Prime := by
  let leaf (K u : ℕ) (a : ZMod K) : Bool :=
    decide (u ≠ 0) && u.primeFactorsList.all (fun q => decide (npowBinRec (u/q) a ≠ 1))
  have leafSound {K u : ℕ} {a : ZMod K} (h : leaf K u a = true) (q : ℕ) (hq : q.Prime)
      (div : q ∣ u) : a^(u/q) ≠ 1 := by
    simp only [leaf, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    simpa only [binary_power] using h.2 q ((Nat.mem_primeFactorsList h.1).mpr ⟨hq,div⟩)
  -- A child receives its parent's base raised to the product of the other half.
  let work (K depth : ℕ) : ℕ → ℕ → ZMod K → Bool :=
    Nat.rec (motive := fun _ => ℕ → ℕ → ZMod K → Bool) (fun n m a => leaf K (n.ascFactorial m) a)
      (fun _ sub n m a =>
        if m ≤ 1 then leaf K (n.ascFactorial m) a else
          let j := m/2
          sub n j (npowBinRec ((n+j).ascFactorial (m-j)) a) &&
            sub (n+j) (m-j) (npowBinRec (n.ascFactorial j) a)) depth
  have sound (K depth n m : ℕ) (a : ZMod K) (h : work K depth n m a = true) :
      ∀ q : ℕ, q.Prime → q ∣ n.ascFactorial m → a^(n.ascFactorial m/q) ≠ 1 := by
    induction depth generalizing n m a with
    | zero => exact leafSound h
    | succ depth ih =>
      change (if m ≤ 1 then leaf K (n.ascFactorial m) a else
        work K depth n (m/2) (npowBinRec ((n+m/2).ascFactorial (m-m/2)) a) &&
        work K depth (n+m/2) (m-m/2) (npowBinRec (n.ascFactorial (m/2)) a)) = true at h
      split at h
      · exact leafSound h
      · simp only [Bool.and_eq_true] at h
        have l := ih _ _ _ h.1
        have r := ih _ _ _ h.2
        rw [binary_power] at l r
        have both := combine_order_tests l r
        rw [Nat.ascFactorial_mul_ascFactorial, show m/2+(m-m/2) = m by omega] at both
        exact both
  let test (n m g : ℕ) : Bool :=
    let u := n.ascFactorial m
    let a : ZMod (u+1) := g
    decide (npowBinRec u a = 1) && work (u+1) 9 n m a
  have primeOf {n m g : ℕ} (h : test n m g = true) : (n.ascFactorial m+1).Prime := by
    simp only [test, Bool.and_eq_true, decide_eq_true_eq] at h
    apply lucas_primality _ (g : ZMod (n.ascFactorial m+1))
    · simpa only [Nat.add_sub_cancel, ← binary_power] using h.1
    · intro q hq hd
      simp only [Nat.add_sub_cancel] at hd ⊢
      exact sound _ 9 n m _ h.2 q hq hd
  let witnesses : Array (ℕ × ℕ) := #[
    (2, 5), (13, 31), (2, 15), (5, 13), (13, 71), (18, 82), (8, 19), (8, 13),
    (8, 23), (2, 12), (2, 5), (6, 17), (13, 37), (3, 3), (5, 19), (5, 31),
    (13, 61), (6, 26), (19, 141), (6, 79), (6, 19), (7, 39), (17, 41), (2, 5),
    (5, 66), (23, 137), (7, 23), (3, 2), (2, 3), (21, 59), (7, 31), (3, 7),
    (3, 17), (3, 3), (3, 41), (11, 53), (3, 13), (3, 6), (3, 10), (2, 11),
    (6, 31), (3, 3), (2, 7), (3, 2), (3, 17), (90, 194), (5, 11), (11, 73),
    (3, 20), (2, 3), (64, 303), (3, 10), (6, 37), (3, 5), (6, 17), (9, 13),
    (26, 79), (7, 34), (2, 5), (3, 7), (2, 5), (68, 163), (2, 6), (2, 5),
    (37, 83), (2, 3), (48, 107), (3, 2), (18, 86), (2, 2), (8, 37), (3, 22),
    (2, 29), (2, 3), (34, 73), (6, 19), (3, 22), (19, 59), (17, 59), (5, 17),
    (2, 3), (2, 6), (6, 13), (6, 37), (2, 15), (6, 26), (29, 83), (7, 62),
    (2, 3), (16, 53), (17, 79), (2, 2), (5, 53), (3, 3), (6, 19), (2, 10),
    (24, 79), (2, 3), (2, 5), (12, 19), (45, 109), (3, 3), (11, 58), (3, 10),
    (6, 11), (10, 47), (6, 41), (57, 158), (15, 37), (2, 2), (33, 61), (2, 14),
    (8, 19), (5, 38), (55, 157), (6, 11), (6, 23), (9, 17), (5, 19), (47, 83),
    (16, 74), (2, 6), (9, 31), (2, 2), (20, 43), (2, 2), (2, 7), (6, 23),
    (3, 10), (17, 127), (11, 29), (11, 19), (16, 37), (5, 13), (35, 67), (2, 10),
    (5, 23), (3, 12), (30, 107), (2, 13), (2, 3), (6, 17), (25, 41), (5, 57),
    (6, 29), (16, 103), (7, 26), (2, 2), (16, 86), (2, 2), (2, 5), (23, 43),
    (3, 26), (2, 5), (2, 7), (35, 101), (3, 22), (10, 17), (51, 206), (12, 41),
    (2, 3), (36, 101), (5, 17), (6, 26), (3, 7), (15, 97), (13, 59), (12, 31),
    (22, 86), (3, 7), (6, 22), (24, 101), (24, 47), (3, 3), (3, 13), (8, 67),
    (14, 67), (15, 67), (2, 5), (37, 107), (6, 31), (9, 19), (59, 97), (3, 5),
    (31, 47), (20, 59), (2, 23), (41, 71), (2, 3), (5, 11), (78, 173), (2, 13),
    (3, 7), (29, 37), (3, 33), (2, 5), (29, 67), (5, 11), (3, 11), (10, 47),
    (2, 3), (3, 15), (2, 15), (19, 94), (99, 307)]

  let checkRow (i : ℕ) : Bool :=
    let w := witnesses[i]!
    decide (2 ≤ w.1 ∧ w.1 ≠ 4) && test (162+3*i) w.1 w.2

  have rows : (List.range 205).all checkRow = true := by
    dsimp only [checkRow, witnesses, test, work, leaf]
    decide +kernel
  let i := (n-162)/3
  have idx : i < 205 := by dsimp [i]; omega
  have eq : 162+3*i = n := by dsimp [i]; omega
  have checked : checkRow i = true := List.all_eq_true.mp rows i (List.mem_range.mpr idx)
  simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq, eq] at checked
  exact ⟨_,checked.1.1,checked.1.2,primeOf checked.2⟩

/-- For a fixed start at least three, the least possible prime divisor eventually
    exceeds n+m by any prescribed margin. The threshold is explicit. -/
theorem complement_gap {n m r T : ℕ} (hn : 3 ≤ n) (hm : n ≤ m)
    (size : (n-1).factorial * T.factorial + 1 ≤ m) (hr : r.Prime)
    (div : r ∣ n.ascFactorial m+1) : n+m+T < r := by
  obtain ⟨ha,hend,hw⟩ := (OMA.R_oeis_a089305_R1.dvd_iff_wilson_complement
    (show 0 < m by omega) hr).mp div
  have nr : n < r := by omega
  rw [Nat.mod_eq_of_lt nr] at hend hw
  let t := r-(n+m)
  let v := (n-1).factorial * t.factorial
  have sign : (v:ZMod r) * (-1)^t = 1 := by simpa only [v,Nat.cast_mul,t] using hw
  by_contra! bad
  have bound : t ≤ T := by dsimp [t]; omega
  have large : 2 ≤ v := by
    have two : 2 ≤ (n-1).factorial := Nat.factorial_le (show 2 ≤ n-1 by omega)
    exact two.trans (Nat.le_mul_of_pos_right _ (Nat.factorial_pos t))
  have upper : v+1 < r := by
    have := Nat.mul_le_mul_left (n-1).factorial (Nat.factorial_le bound)
    dsimp [v]
    omega
  rcases Nat.even_or_odd t with even | odd
  · rw [even.neg_one_pow, mul_one] at sign
    have eq := (ZMod.natCast_eq_natCast_iff' v 1 r).mp (by simpa using sign)
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hr.one_lt] at eq
    omega
  · rw [odd.neg_one_pow, mul_neg, mul_one] at sign
    have z : ((v+1 : ℕ) : ZMod r) = 0 := by push_cast; linear_combination -sign
    have divides := (ZMod.natCast_eq_zero_iff _ _).mp z
    exact (not_le_of_gt upper) (Nat.le_of_dvd (by omega) divides)

/-- No finite prefix removes either arithmetic class: on each there are
    arbitrarily large multiples of three with an arbitrarily long run of
    composite initial candidates. -/
theorem long_runs_in_both_classes (B X : ℕ) :
    (∃ n > X, n%3 = 0 ∧ (n%7 = 2 ∨ n%37 = 10 ∨ n%1423 = 643 ∨ n%11 = 4 ∨ n%7 = 1) ∧
      ∀ m, 2 ≤ m → m ≤ B → ¬(n.ascFactorial m+1).Prime) ∧
    (∃ n > X, n%3 = 0 ∧ (∀ i ∈ ({2,3,5,6} : Finset ℕ), ∀ j ∈ ({2,3,5,6} : Finset ℕ), i < j →
      (n.ascFactorial i+1).Coprime (n.ascFactorial j+1)) ∧
      ∀ m, 2 ≤ m → m ≤ B → ¬(n.ascFactorial m+1).Prime) := by
  constructor
  · obtain ⟨n,hn,modulus,bad⟩ :=
      OMA.R_oeis_a089305_R1.unbounded_lengths_in_progression 9 21 B X (by decide) (by decide)
    exact ⟨n,hn,modulus.of_dvd (by decide : 3 ∣ 21),
      Or.inl (modulus.of_dvd (by decide : 7 ∣ 21)),bad⟩
  · let D := 3*7*37*1423*11
    obtain ⟨n,hn,modulus,bad⟩ :=
      OMA.R_oeis_a089305_R1.unbounded_lengths_in_progression D D B X (by decide) (by decide)
    have zero {t : ℕ} (h : t ∣ D) : n%t = 0 :=
      Eq.trans (show n%t = D%t from modulus.of_dvd h) (Nat.mod_eq_zero_of_dvd h)
    refine ⟨n,hn,zero (by decide), (early_coprime_iff n).mpr ?_,bad⟩
    rw [zero (by decide : 7 ∣ D), zero (by decide : 37 ∣ D), zero (by decide : 1423 ∣ D),
      zero (by decide : 11 ∣ D)]
    decide

private theorem small_divisor_composite {v r : ℕ} (hr : r.Prime) (hd : r ∣ v) (hs : r^2 ≤ v) :
    ¬v.Prime := by
  intro prime
  rcases prime.eq_one_or_self_of_dvd r hd with one | eq
  · exact hr.ne_one one
  · have := hr.two_le
    nlinarith

private theorem value_gt_one {n : ℕ} (hn : 0 < n) (m : ℕ) : 1 < n.ascFactorial m+1 := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact Nat.succ_lt_succ (Nat.ascFactorial_pos s m)

/-- The extra spacing and diversity conditions are necessary for every
    counterexample, so excluding such a cover is exactly the residual question. -/
theorem cover_iff_no_prime {n : ℕ} (hn : 3 ≤ n) :
    (∃ f : ℕ → ℕ,
      (∀ m, 7 ≤ m → (f m).Prime ∧ f m ∣ n.ascFactorial m+1 ∧ (f m)^2 ≤ n.ascFactorial m+1) ∧
      (∀ m T, 7 ≤ m → n ≤ m → (n-1).factorial*T.factorial+1 ≤ m → n+m+T < f m) ∧
      (∀ B, ∃ M : ℕ, ∀ m, 7 ≤ m → M ≤ m →
        B+1 ≤ 2 * ((range (B+1)).image (fun i => f (m+i))).card)) ↔ ∀ m, 7 ≤ m → ¬(n.ascFactorial m+1).Prime := by
  constructor
  · rintro ⟨f,h,_,_⟩ m hm
    obtain ⟨hr,hd,hs⟩ := h m hm
    exact small_divisor_composite hr hd hs
  · intro fail
    let f (m : ℕ) := (n.ascFactorial m+1).minFac
    have hit (m : ℕ) : (f m).Prime ∧ f m ∣ n.ascFactorial m+1 :=
      ⟨Nat.minFac_prime (ne_of_gt (value_gt_one (by omega) m)),Nat.minFac_dvd _⟩
    refine ⟨f,?_,?_,?_⟩
    · intro m hm
      exact ⟨(hit m).1, (hit m).2, Nat.minFac_sq_le_self (by
        have := value_gt_one (n:=n) (by omega) m
        omega) (fail m hm)⟩
    · intro m T _ nm size
      exact complement_gap hn nm size (hit m).1 (hit m).2
    · intro B
      obtain ⟨M,diversity⟩ := many_distinct_factors B
      exact ⟨M, fun m _ start => diversity n m start _ (fun i _ => hit (m+i))⟩

private theorem value_two (n : ℕ) : n.ascFactorial 2+1 = n*(n+1)+1 := by
  simp only [Nat.ascFactorial_succ, Nat.ascFactorial_zero]
  ring

private theorem value_three (n : ℕ) : n.ascFactorial 3+1 = n*(n+1)*(n+2)+1 := by
  simp only [Nat.ascFactorial_succ, Nat.ascFactorial_zero]
  ring

private theorem order_three_iff {n p : ℕ} (hp : p.Prime) (h3 : n%3 = 0) :
    p ∣ n.ascFactorial 2+1 ↔ orderOf (n : ZMod p) = 3 ∧ p%3 = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have factor : p ∣ n.ascFactorial 2+1 ↔ (n : ZMod p)^2+n+1 = 0 := by
    rw [value_two, ← ZMod.natCast_eq_zero_iff]
    push_cast
    constructor <;> intro eq <;> linear_combination eq
  rw [factor]
  constructor
  · intro value
    have nonzero : (n : ZMod p) ≠ 0 := by
      intro zero
      simp [zero] at value
    have nonone : (n : ZMod p) ≠ 1 := by
      intro one
      have char : (3 : ZMod p) = 0 := by rw [one] at value; norm_num at value ⊢; linear_combination value
      have pd := (ZMod.natCast_eq_zero_iff 3 p).mp char
      have is3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp pd
      subst p
      have eq := (ZMod.natCast_eq_natCast_iff' n 1 3).mp (by simpa using one)
      omega
    have ord : orderOf (n : ZMod p) = 3 := by
      apply orderOf_eq_prime _ nonone
      linear_combination ((n : ZMod p)-1) * value
    have div := ZMod.orderOf_dvd_card_sub_one nonzero
    rw [ord] at div
    exact ⟨ord,((Nat.modEq_iff_dvd' hp.pos).mpr div).symm⟩
  · rintro ⟨ord,_⟩
    have one : (n : ZMod p) ≠ 1 := by
      intro eq
      rw [eq,orderOf_one] at ord
      omega
    have cube : (n : ZMod p)^3 = 1 := ord ▸ pow_orderOf_eq_one _
    have zero : ((n : ZMod p)-1)*((n : ZMod p)^2+n+1) = 0 := by linear_combination cube
    exact (mul_eq_zero.mp zero).resolve_left (sub_ne_zero.mpr one)

/-- Starts on one of the five overlap progressions, past the verified range. -/
def H1 : Prop :=
  ∀ n > 774, n%3 = 0 →
    (n%7 = 2 ∨ n%37 = 10 ∨ n%1423 = 643 ∨ n%11 = 4 ∨ n%7 = 1) →
    (∀ i ∈ ({2,3,5,6} : Finset ℕ), ¬(n.ascFactorial i+1).Prime) →
    ¬ (∃ f : ℕ → ℕ,
      (∀ m, 7 ≤ m → (f m).Prime ∧ f m ∣ n.ascFactorial m+1 ∧ (f m)^2 ≤ n.ascFactorial m+1) ∧
      (∀ m T, 7 ≤ m → n ≤ m → (n-1).factorial*T.factorial+1 ≤ m → n+m+T < f m) ∧
      (∀ B, ∃ M : ℕ, ∀ m, 7 ≤ m → M ≤ m →
        B+1 ≤ 2 * ((range (B+1)).image (fun i => f (m+i))).card))

/-- Starts where all four early candidates are pairwise coprime, past the verified range. -/
def H2 : Prop :=
  ∀ n > 774, n%3 = 0 →
    (∀ i ∈ ({2,3,5,6} : Finset ℕ), ∀ j ∈ ({2,3,5,6} : Finset ℕ), i < j →
      (n.ascFactorial i+1).Coprime (n.ascFactorial j+1)) →
    (∀ i ∈ ({2,3,5,6} : Finset ℕ), ¬(n.ascFactorial i+1).Prime) →
    ¬ (∃ f : ℕ → ℕ,
      (∀ m, 7 ≤ m → (f m).Prime ∧ f m ∣ n.ascFactorial m+1 ∧ (f m)^2 ≤ n.ascFactorial m+1) ∧
      (∀ m T, 7 ≤ m → n ≤ m → (n-1).factorial*T.factorial+1 ≤ m → n+m+T < f m) ∧
      (∀ B, ∃ M : ℕ, ∀ m, 7 ≤ m → M ≤ m →
        B+1 ≤ 2 * ((range (B+1)).image (fun i => f (m+i))).card))

theorem main : H1 → H2 → OMA.R_oeis_a089305_R1_H2_R1.H1 := by
  intro special generic n p q s w hn h3 hp hpn hp3 ord hq _ qs qd hs _ ss sd hw _ _ ws wd
  have n2 : ¬(n.ascFactorial 2+1).Prime := by
    intro prime
    have pd := (order_three_iff hp h3).mpr ⟨ord,hp3⟩
    rcases prime.eq_one_or_self_of_dvd p pd with one | eq
    · exact hp.ne_one one
    · rw [value_two] at eq
      nlinarith
  have n3 : ¬(n.ascFactorial 3+1).Prime := by
    rw [value_three]
    exact small_divisor_composite hq qd qs
  have n5 := small_divisor_composite hs sd ss
  have n6 := small_divisor_composite hw wd ws
  have bad : (∀ i ∈ ({2,3,5,6} : Finset ℕ), ¬(n.ascFactorial i+1).Prime) := by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> assumption
  suffices goal : ∃ m : ℕ, 7 ≤ m ∧ (n.ascFactorial m+1).Prime by
    obtain ⟨m,hm,pr⟩ := goal
    exact ⟨m,hm,(OMA.R_oeis_a089305_R1.prime_iff_wilson_sieve (by omega) (by omega)).mp pr⟩
  by_cases finite : n ≤ 774
  · obtain ⟨m,hm,n4,pr⟩ := verified_starts hn finite h3
    refine ⟨m,?_,pr⟩
    by_contra! h
    have mem : m ∈ ({2,3,5,6} : Finset ℕ) := by simp only [mem_insert,mem_singleton]; omega
    exact bad m mem pr
  · by_contra! none
    have blocked := (cover_iff_no_prime (n:=n) (by omega)).mpr none
    by_cases ex : (n%7 = 2 ∨ n%37 = 10 ∨ n%1423 = 643 ∨ n%11 = 4 ∨ n%7 = 1)
    · exact special n (by omega) h3 ex bad blocked
    · exact generic n (by omega) h3 ((early_coprime_iff n).mpr ex) bad blocked

/-- Conversely the parent's hypotheses produce a solution of each residual
    case. The descriptions by branches and by prime-divisor covers are exact. -/
theorem reduction_exact (parent : OMA.R_oeis_a089305_R1_H2_R1.H1) : H1 ∧ H2 := by
  have noCover (n : ℕ) (lo : 774 < n) (h3 : n%3 = 0)
      (bad : (∀ i ∈ ({2,3,5,6} : Finset ℕ), ¬(n.ascFactorial i+1).Prime)) :
      ¬(∃ f : ℕ → ℕ,
      (∀ m, 7 ≤ m → (f m).Prime ∧ f m ∣ n.ascFactorial m+1 ∧ (f m)^2 ≤ n.ascFactorial m+1) ∧
      (∀ m T, 7 ≤ m → n ≤ m → (n-1).factorial*T.factorial+1 ≤ m → n+m+T < f m) ∧
      (∀ B, ∃ M : ℕ, ∀ m, 7 ≤ m → M ≤ m →
        B+1 ≤ 2 * ((range (B+1)).image (fun i => f (m+i))).card)) := by
    let f (i : ℕ) := (n.ascFactorial i+1).minFac
    have hit (i : ℕ) : (f i).Prime ∧ f i ∣ n.ascFactorial i+1 :=
      ⟨Nat.minFac_prime (value_gt_one (by omega) i).ne', Nat.minFac_dvd _⟩
    have size (i : ℕ) (hi : i ∈ ({2,3,5,6} : Finset ℕ)) : (f i)^2 ≤ n.ascFactorial i+1 := by
      apply Nat.minFac_sq_le_self _ (bad i hi)
      have := value_gt_one (n:=n) (by omega) i
      omega
    have ne (i : ℕ) (hi : 0 < i) : f i ≠ f (i+1) := by
      intro eq
      exact OMA.R_oeis_a089305_R1_H2_R1.no_common_factor_succ hi (hit i).1
        (hit i).2 (eq ▸ (hit (i+1)).2)
    have above (i : ℕ) (hi : 5 ≤ i) : 7 ≤ f i :=
      OMA.R_oeis_a089305_R1_H2_R1.prime_ge_seven_of_dvd_ascFactorial hi (hit i).1 (hit i).2
    obtain ⟨ord,res⟩ := (order_three_iff (hit 2).1 h3).mp (hit 2).2
    have small : f 2 ≤ n := by
      have s := size 2 (by decide)
      rw [value_two] at s
      by_contra! large
      nlinarith [Nat.mul_self_le_mul_self large]
    obtain ⟨m,hm,sieve⟩ := parent n (f 2) (f 3) (f 5) (f 6) (by omega) h3 (hit 2).1 small
      res ord (hit 3).1 (ne 2 (by decide)) (value_three n ▸ size 3 (by decide))
      (value_three n ▸ (hit 3).2) (hit 5).1 (above 5 (by decide)) (size 5 (by decide)) (hit 5).2
      (hit 6).1 (above 6 (by decide)) (ne 5 (by decide)) (size 6 (by decide)) (hit 6).2
    intro covered
    exact (cover_iff_no_prime (n:=n) (by omega)).mp covered m hm
      ((OMA.R_oeis_a089305_R1.prime_iff_wilson_sieve (n:=n) (m:=m) (by omega) (by omega)).mpr sieve)
  exact ⟨fun n hn h3 _ bad => noCover n hn h3 bad, fun n hn h3 _ bad => noCover n hn h3 bad⟩

end OMA.R_oeis_a089305_R1_H2_R1_H1_R1
