import OMAReductions.R_PollocksConjecture_pollock_tetrahedral_R2_H2_R1
import Mathlib

-- Reduction PollocksConjecture.pollock_tetrahedral.R2.H2.R1.H2.R1 of step PollocksConjecture.pollock_tetrahedral.R2.H2.R1.H2
-- Credit: @connoranderson

/-! # Four-term exceptions for tetrahedral numbers

Congruence coverage, finite interval certificates and the remaining global bounds.
-/

namespace OMA.R_PollocksConjecture_pollock_tetrahedral_R2_H2_R1_H2_R1

open Finset PollocksConjecture
open scoped Classical

set_option maxHeartbeats 650000 in
lemma collision_bound {p : ℕ} [Fact p.Prime] (h3 : (3 : ZMod p) ≠ 0) :
    #{z : ZMod p × ZMod p | z.1^3-z.1 = z.2^3-z.2} ≤ 2*p+2 := by
  let C (x y : ZMod p) := x^2+x*y+y^2 = 1
  have conic (x y : ZMod p) (hne : x ≠ y) (h : x^3-x = y^3-y) : C x y := by
    have : (x-y)*(x^2+x*y+y^2-1) = 0 := by linear_combination h
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne))
  have point (x : ZMod p) (hc : C x 0) : x = 1 ∨ x = -1 := by
    unfold C at hc
    have e : (x-1)*(x+1) = 0 := by linear_combination hc
    exact (mul_eq_zero.mp e).imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left
  have chord (x y t : ZMod p) (hc : C x y) (hy : y ≠ 0) (ht : (x-1)/y = t) :
      (t^2+t+1)*y = -(2*t+1) := by
    have hx : x = 1+t*y := by linear_combination (div_eq_iff hy).mp ht
    unfold C at hc
    rw [hx] at hc
    apply mul_left_cancel₀ hy
    linear_combination hc
  let code (z : ZMod p × ZMod p) : ZMod p ⊕ Option (Option (ZMod p)) :=
    if z.1 = z.2 then .inl z.1 else if z.2 = 0 then
      (if z.1 = 1 then .inr none else .inr (some none))
    else .inr (some (some ((z.1-1)/z.2)))
  apply le_trans (b := (univ : Finset (ZMod p ⊕ Option (Option (ZMod p)))).card)
  · apply card_le_card_of_injOn code (fun _ _ => mem_univ _)
    rintro ⟨x,y⟩ hx ⟨u,v⟩ hu eq
    have fx : x^3-x = y^3-y := (mem_filter.mp hx).2
    have fu : u^3-u = v^3-v := (mem_filter.mp hu).2
    simp only [code] at eq
    by_cases hxy : x = y
    · rw [if_pos hxy] at eq
      by_cases huv : u = v
      · rw [if_pos huv,Sum.inl.injEq] at eq
        exact Prod.ext eq (hxy.symm.trans (eq.trans huv))
      · rw [if_neg huv] at eq
        split_ifs at eq
    by_cases huv : u = v
    · rw [if_neg hxy,if_pos huv] at eq
      split_ifs at eq
    have a := conic _ _ hxy fx
    have b := conic _ _ huv fu
    rw [if_neg hxy,if_neg huv] at eq
    by_cases hy : y = 0
    · subst y
      by_cases hv : v = 0
      · subst v
        have px := point _ a
        have pu := point _ b
        rw [if_pos rfl,if_pos rfl] at eq
        split_ifs at eq with h g g
        · exact Prod.ext (h.trans g.symm) rfl
        · simp at eq
        · simp at eq
        · exact Prod.ext ((px.resolve_left h).trans (pu.resolve_left g).symm) rfl
      · rw [if_pos rfl,if_neg hv] at eq
        split_ifs at eq <;> simp at eq
    by_cases hv : v = 0
    · rw [if_neg hy,if_pos hv] at eq
      split_ifs at eq <;> simp at eq
    simp only [if_neg hy,if_neg hv,Sum.inr.injEq,Option.some.injEq] at eq
    let t := (u-1)/v
    have e := chord x y t a hy eq
    have e' := chord u v t b hv rfl
    have nt : t^2+t+1 ≠ 0 := by
      intro ht
      rw [ht,zero_mul] at e
      apply h3
      linear_combination 4*ht - (2*t+1)*e
    have ev := mul_left_cancel₀ nt (e.trans e'.symm)
    subst v
    have ex := (div_eq_div_iff hy hy).mp eq
    have : x-1 = u-1 := mul_right_cancel₀ hy ex
    exact Prod.ext (sub_left_inj.mp this) rfl
  · simp [ZMod.card]
    omega

lemma cubic_image {p : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p) :
    p < 2 * (univ.image (fun x : ZMod p => x^3-x)).card := by
  let f := fun x : ZMod p => x^3-x
  let I := univ.image f
  let S := fun v => univ.filter (fun x => f x = v)
  have h3 : (3 : ZMod p) ≠ 0 := by
    change ((3 : ℕ) : ZMod p) ≠ 0
    exact mt (ZMod.natCast_eq_zero_iff _ _).mp (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have h2 : (2 : ZMod p) ≠ 0 := by
    change ((2 : ℕ) : ZMod p) ≠ 0
    exact mt (ZMod.natCast_eq_zero_iff _ _).mp (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have hi : (0 : ZMod p) ∈ I := mem_image.mpr ⟨0,mem_univ _,by simp [f]⟩
  have hs : 3 ≤ (S 0).card := by
    have sub : ({0,1,-1} : Finset (ZMod p)) ⊆ S 0 := by
      intro x hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl|rfl <;> simp [S,f]
      ring
    have hn : (1 : ZMod p) ≠ -1 := by
      intro h
      apply h2
      linear_combination h
    simpa [hn] using card_le_card sub
  have total : (∑ v ∈ I, (S v).card) = p := by
    have hh := sum_fiberwise_of_maps_to (s := univ) (t := I) (g := f)
      (fun x h => mem_image_of_mem f h) (fun _ => (1 : ℕ))
    simpa [S,ZMod.card] using hh
  let B := fun v => (S v) ×ˢ (S v)
  have hd : (I : Set (ZMod p)).PairwiseDisjoint B := by
    intro v _ w _ h
    apply disjoint_left.mpr
    intro z hz hw
    have hv : f z.1 = v := (mem_filter.mp (mem_product.mp hz).1).2
    have hw' : f z.1 = w := (mem_filter.mp (mem_product.mp hw).1).2
    exact h (hv.symm.trans hw')
  have count : (∑ v ∈ I, (S v).card * (S v).card) ≤ 2*p+2 := by
    have sub : I.biUnion B ⊆ (univ.filter fun z : ZMod p × ZMod p => f z.1 = f z.2) := by
      intro z hz
      obtain ⟨v,_,h⟩ := mem_biUnion.mp hz
      obtain ⟨a,b⟩ := mem_product.mp h
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp a).2.trans (mem_filter.mp b).2.symm⟩
    have le := (card_le_card sub).trans (collision_bound h3)
    rw [card_biUnion hd] at le
    simpa only [B,card_product] using le
  have each (v : ZMod p) (_ : v ∈ I) :
      4*(S v).card + (if v = 0 then 1 else 0) ≤ (S v).card * (S v).card + 4 := by
    split
    · subst v
      nlinarith
    · nlinarith [sq_nonneg (((S v).card : ℤ) - 2)]
  have h := sum_le_sum each
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,total,sum_const,smul_eq_mul,
    sum_ite_eq',if_pos hi] at h
  obtain ⟨k,hk⟩ := hp.out.odd_of_ne_two (by omega)
  change p < 2*I.card
  omega

lemma nonsingular_pair {p : ℕ} [hp : Fact p.Prime] (N : ℕ) :
    ∃ x y : ZMod p, (x^3-x)+(y^3-y) = 6*N ∧ 3*x^2-1 ≠ 0 := by
  by_cases h : p ≤ 3
  · have h6 : (6 : ZMod p) = 0 := by
      change ((6 : ℕ) : ZMod p) = 0
      apply (ZMod.natCast_eq_zero_iff _ _).mpr
      have := hp.out.two_le
      interval_cases p <;> decide
    exact ⟨0,0,by simp [h6],by simp⟩
  have hp5 : 5 ≤ p := by
    by_contra! hh
    have e : p = 4 := by omega
    exact (by decide : ¬ Nat.Prime 4) (e ▸ hp.out)
  let f := fun x : ZMod p => x^3-x
  let I := univ.image f
  let t := (6 : ZMod p)*N
  let J := I.image (fun z => t-z)
  have hj : J.card = I.card := card_image_of_injective _ (by
    intro a b eq
    exact sub_right_inj.mp eq)
  have hI : p < 2*I.card := cubic_image hp5
  have non : (I ∩ J).Nonempty := by
    have hu : (I ∪ J).card ≤ p := by simpa [ZMod.card] using card_le_univ (I ∪ J)
    have ht := card_union_add_card_inter I J
    exact card_pos.mp (by omega)
  obtain ⟨w,hw⟩ := non
  obtain ⟨u,v⟩ := mem_inter.mp hw
  obtain ⟨x,_,rfl⟩ := mem_image.mp u
  obtain ⟨z,hz,he⟩ := mem_image.mp v
  obtain ⟨y,_,rfl⟩ := mem_image.mp hz
  have sum : (x^3-x)+(y^3-y) = 6*N := by
    change f x + f y = t
    exact (eq_sub_iff_add_eq.mp he.symm)
  by_cases hx : 3*x^2-1 = 0
  · refine ⟨-2*x,y,?_,?_⟩
    · linear_combination sum - 3*x*hx
    · have h3 : (3 : ZMod p) ≠ 0 := by
        change ((3 : ℕ) : ZMod p) ≠ 0
        exact mt (ZMod.natCast_eq_zero_iff _ _).mp (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
      intro hbad
      apply h3
      linear_combination hbad - 4*hx
  exact ⟨x,y,sum,hx⟩

lemma lift_pair {p : ℕ} [Fact p.Prime] (N k : ℕ) :
    ∃ x y : ℤ, (p : ℤ)^(k+1) ∣ (x^3-x)+(y^3-y)-6*N ∧
      3*(x : ZMod p)^2-1 ≠ 0 := by
  induction k with
  | zero =>
    obtain ⟨x,y,he,hx⟩ := nonsingular_pair (p := p) N
    refine ⟨x.val,y.val,?_,?_⟩
    · rw [pow_one,← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,he,sub_self]
    · simpa only [Int.cast_natCast,ZMod.natCast_zmod_val] using hx
  | succ k ih =>
    obtain ⟨x,y,⟨z,hz⟩,hx⟩ := ih
    let D := (p : ℤ)^(k+1)
    let t : ℤ := (-(z : ZMod p)/(3*(x : ZMod p)^2-1)).val
    have hd : (D : ZMod p) = 0 := by simp [D]
    have ht : (t : ZMod p)*(3*(x : ZMod p)^2-1) = -z := by
      dsimp [t]
      rw [Int.cast_natCast,ZMod.natCast_zmod_val,div_mul_cancel₀ _ hx]
    refine ⟨x+D*t,y,?_,?_⟩
    · have hdiv : (p : ℤ) ∣ z + t*(3*x^2-1) + 3*x*D*t^2 + D^2*t^3 := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [hd,ht]
        ring
      rw [pow_succ]
      change _ = D*z at hz
      calc
        _ ∣ D * (z + t*(3*x^2-1) + 3*x*D*t^2 + D^2*t^3) := mul_dvd_mul_left D hdiv
        _ = _ := by linear_combination -hz
    · push_cast
      simpa only [hd,zero_mul,add_zero] using hx

theorem pair_modulus (N m : ℕ) (hm : 0 < m) :
    ∃ x y : ZMod m, (x^3-x)+(y^3-y) = 6*N := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => exact ⟨0,0,Subsingleton.elim _ _⟩
  | prime_pow p k hp hk =>
    let _ : Fact p.Prime := ⟨hp⟩
    obtain ⟨x,y,h,_⟩ := lift_pair (p := p) N (k-1)
    rw [Nat.sub_add_cancel hk] at h
    refine ⟨x,y,?_⟩
    have hz : ((x^3-x+(y^3-y)-6*N : ℤ) : ZMod (p^k)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by simpa using h)
    push_cast at hz
    exact sub_eq_zero.mp hz
  | coprime a b ha hb hab ia ib =>
    obtain ⟨x,y,hx⟩ := ia (by omega)
    obtain ⟨u,v,hu⟩ := ib (by omega)
    let e := ZMod.chineseRemainder hab
    refine ⟨e.symm (x,u), e.symm (y,v), e.injective ?_⟩
    simp only [map_add,map_sub,map_mul,map_pow,map_ofNat,map_natCast,
      RingEquiv.apply_symm_apply]
    exact Prod.ext hx hu

lemma six_tet (a : ℕ) : 6*tetrahedral a = a*(a+1)*(a+2) := by
  have h : ∀ b : ZMod 6, b*(b+1)*(b+2) = 0 := by decide
  apply Nat.mul_div_cancel'
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  exact h _

/-- Two summands suffice simultaneously at all prime factors of
an arbitrary positive modulus. Representatives have index below 6m. -/
theorem modular_coverage (N m : ℕ) (hm : 0 < m) :
    ∃ a b : ℕ, a < 6*m ∧ b < 6*m ∧ tetrahedral a + tetrahedral b ≡ N [MOD m] := by
  let _ : NeZero (6*m) := ⟨by positivity⟩
  obtain ⟨x,y,h⟩ := pair_modulus N (6*m) (by positivity)
  let a := (x-1).val
  let b := (y-1).val
  refine ⟨a,b,ZMod.val_lt _,ZMod.val_lt _,?_⟩
  have eval (u : ZMod (6*m)) :
      ((6*tetrahedral (u-1).val : ℕ) : ZMod (6*m)) = u^3-u := by
    rw [six_tet]
    push_cast
    rw [ZMod.natCast_zmod_val]
    ring
  have he : ((6*(tetrahedral a + tetrahedral b) : ℕ) : ZMod (6*m)) = ↑(6*N : ℕ) := by
    rw [mul_add,Nat.cast_add,eval x,eval y,h]
    norm_num
  have hd := congrArg ZMod.val he
  rw [ZMod.val_natCast, ZMod.val_natCast] at hd
  rw [Nat.mul_mod_mul_left,Nat.mul_mod_mul_left] at hd
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 6) hd

/-
Shift-and-OR bitset construction adapted from Left to Solve (https://lefttosolve.com).
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Original construction credited to GitHub @Genbox, using Claude Opus 5.5 in Claude Code.
https://github.com/lefttosolve2/open-math-agents/pull/275
https://github.com/lefttosolve2/open-math-agents/blob/a67f78214a5b7e2ae04f896a9794dafe8aa42944/proofs/PollocksConjecture.pollock_tetrahedral.ncard_exceptions.lean
Adapted from @alexbesp18, PR 171805, for four rounds over a larger index range.
The added low mask ignores exactly the inputs below 343868.
-/

set_option maxRecDepth 2048 in
theorem checked_interval : ∀ n : ℕ, 343868 ≤ n → n < 4194304 →
    ∃ f : Fin 4 → ℕ, n = ∑ i, tetrahedral (f i) := by
  let extend (bits bound : ℕ) : ℕ :=
    Nat.rec 0 (fun k acc => acc ||| (bits <<< tetrahedral k)) bound
  have extend_bit (bits bound n : ℕ) :
      (extend bits bound).testBit n = true ↔
        ∃ k < bound, tetrahedral k ≤ n ∧
          bits.testBit (n - tetrahedral k) = true := by
    induction bound with
    | zero => simp [extend]
    | succ bound ih =>
      change ((extend bits bound) ||| (bits <<< tetrahedral bound)).testBit n = true ↔ _
      simp only [Nat.testBit_lor, Bool.or_eq_true, ih,
        Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro (⟨k, hk, h⟩ | ⟨hle, hbit⟩)
        · exact ⟨k, by omega, h⟩
        · exact ⟨bound, by omega, hle, hbit⟩
      · rintro ⟨k, hk, h⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
        · exact Or.inl ⟨k, hk, h⟩
        · exact Or.inr h
  let mask (rounds : ℕ) : ℕ := Nat.rec 1 (fun _ acc => extend acc 294) rounds
  have mask_succ (r : ℕ) : mask (r + 1) = extend (mask r) 294 := rfl
  have mask_sound (r n : ℕ) (h : (mask r).testBit n = true) :
      ∃ f : Fin r → ℕ, n = ∑ i, tetrahedral (f i) := by
    induction r generalizing n with
    | zero =>
      refine ⟨Fin.elim0, ?_⟩
      change (1 : ℕ).testBit n = true at h
      rw [show (1 : ℕ) = 2 ^ 0 from rfl, Nat.testBit_two_pow, decide_eq_true_eq] at h
      simpa using h.symm
    | succ r ih =>
      rw [mask_succ, extend_bit] at h
      obtain ⟨k, _, hk, hrest⟩ := h
      obtain ⟨f, hf⟩ := ih _ hrest
      refine ⟨Fin.snoc f k, ?_⟩
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      omega
  have covered : (mask 4 ||| (2 ^ 343868 - 1)) &&& (2 ^ 4194304 - 1) =
      2 ^ 4194304 - 1 := by
    decide +kernel
  intro n hn hu
  apply mask_sound 4 n
  have h := congrArg (fun m : ℕ => m.testBit n) covered
  simpa only [Nat.testBit_land, Nat.testBit_lor, Nat.testBit_two_pow_sub_one,
    hu,not_lt.mpr hn,decide_false,decide_true,Bool.or_false,Bool.and_true] using h

lemma residue_cover (f : ℕ → ℕ) (m : ℕ) (hm : 0 < m)
    (h : ∀ i j, i < j → j < m → f i ≡ f j [MOD m] → False) (r : ℕ) :
    ∃ i < m, f i ≡ r [MOD m] := by
  let g : Fin m → Fin m := fun x => ⟨f x.val % m, Nat.mod_lt _ hm⟩
  have hg : Function.Injective g := by
    intro a b hab
    have he : f a.val ≡ f b.val [MOD m] := congrArg Fin.val hab
    rcases lt_trichotomy a.val b.val with hl|hl|hl
    · exact (h _ _ hl b.isLt he).elim
    · exact Fin.ext hl
    · exact (h _ _ hl a.isLt he.symm).elim
  obtain ⟨i,hi⟩ := Finite.surjective_of_injective hg ⟨r % m,Nat.mod_lt _ hm⟩
  exact ⟨i.val,i.isLt,congrArg Fin.val hi⟩

lemma twice_triangle (i : ℕ) : 2 * (i*(i+1)/2) = i*(i+1) := by
  apply Nat.mul_div_cancel'
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  exact (by decide : ∀ z : ZMod 2, z*(z+1) = 0) _

/-- Triangular numbers permute the residues in a dyadic interval. -/
lemma dyadic_triangles (k r : ℕ) :
    ∃ i < 2^k, i*(i+1)/2 ≡ r [MOD 2^k] := by
  refine residue_cover (fun i => i*(i+1)/2) _ (by positivity) ?_ r
  intro i j hij hj he
  have hd := he.mul_left' 2
  rw [twice_triangle, twice_triangle, mul_comm 2, ← pow_succ] at hd
  have hf : j*(j+1) = i*(i+1)+(j-i)*(i+j+1) := by
    have hj' : i+(j-i) = j := by omega
    nlinarith [congrArg (fun x => x*(i+j+1)) hj']
  rw [hf] at hd
  have dv := (Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mp hd
  rw [Nat.add_sub_cancel_left] at dv
  by_cases ho : (j-i) % 2 = 1
  · have hc := (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr ho)).pow_left (k+1)
    have hl := Nat.le_of_dvd (by omega) (hc.dvd_of_dvd_mul_left dv)
    rw [pow_succ] at hl
    omega
  · have ho' : (i+j+1) % 2 = 1 := by omega
    have hc := (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr ho')).pow_left (k+1)
    have hl := Nat.le_of_dvd (by omega) (hc.dvd_of_dvd_mul_right dv)
    rw [pow_succ] at hl
    omega

/-- The odd-index tetrahedra also permute dyadic residues. -/
lemma dyadic_odd (k r : ℕ) :
    ∃ i < 2^k, tetrahedral (2*i+1) ≡ r [MOD 2^k] := by
  refine residue_cover (fun i => tetrahedral (2*i+1)) _ (by positivity) ?_ r
  intro i j hij hj he
  let c := 4*(i^2+i*j+j^2+3*i+3*j+2)+3
  have ho : c % 2 = 1 := by unfold c; omega
  have hc := (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr ho)).pow_left k
  have hf : 3*tetrahedral (2*j+1) + c*i = 3*tetrahedral (2*i+1) + c*j := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    unfold c
    linear_combination six_tet (2*j+1) - six_tet (2*i+1)
  have hmod : 3*tetrahedral (2*j+1) ≡ 3*tetrahedral (2*i+1) [MOD 2^k] :=
    he.symm.mul_left 3
  have heq : c*i ≡ c*j [MOD 2^k] := hmod.add_left_cancel (by rw [hf])
  have := (heq.cancel_left_of_coprime hc).eq_of_lt_of_lt (hij.trans hj) hj
  omega

lemma residue_shift (m b r : ℕ) (hm : 0 < m) :
    ∃ s : ℕ, s + b ≡ r [MOD m] := by
  have hb : b ≤ m*b + r := by
    have := Nat.le_mul_of_pos_left b hm
    omega
  exact ⟨m*b+r-b, by rw [Nat.sub_add_cancel hb]; exact Nat.ModEq.modulus_mul_add⟩

lemma dyadic_lift (k a r : ℕ) (h : a ≡ r [MOD 16*2^k]) :
    ∃ i < 2^k, a + 16*2^k*(i*(i+1)/2) ≡ r [MOD 16*2^k*2^k] := by
  let q := 16*2^k*2^k
  have hu : a ≤ q*a+r := by
    have := Nat.le_mul_of_pos_left a (show 0 < q by unfold q; positivity)
    omega
  have hv : q*a+r ≡ r [MOD q] := Nat.ModEq.modulus_mul_add
  have he := h.trans (hv.of_dvd (dvd_mul_right _ _)).symm
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' hu).mp he
  obtain ⟨i,hi,hi'⟩ := dyadic_triangles k t
  refine ⟨i,hi,((hi'.mul_left' (16*2^k)).add_left a).trans ?_⟩
  rw [← ht, Nat.add_sub_of_le hu]
  exact hv

lemma symmetric_pair (m i : ℕ) (hi : i < m) :
    tetrahedral (2*m+2*i) + tetrahedral (2*m-(2*i+2)) =
      2*tetrahedral (2*m-1)+2*m+16*m*(i*(i+1)/2) := by
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ m by omega)
  rw [hd, show 2*(i+1+d)-(2*i+2) = 2*d by omega,
    show 2*(i+1+d)-1 = 2*i+2*d+1 by omega]
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 6)
  linear_combination six_tet (2*(i+1+d)+2*i) + six_tet (2*d) -
    2*six_tet (2*i+2*d+1) - 48*(i+1+d)*twice_triangle i

/-- For the square dyadic progression of moduli, three terms cover
all residue classes with indices bounded by eight times the square root. -/
theorem short_coverage (k r : ℕ) :
    ∃ a b c : ℕ, a < 32*2^k ∧ b < 32*2^k ∧ c < 32*2^k ∧
      tetrahedral a + tetrahedral b + tetrahedral c ≡ r [MOD 16*2^k*2^k] := by
  let z := 2*tetrahedral (2*2^k-1)+2*2^k
  obtain ⟨s,hs⟩ := residue_shift (16*2^k) z r (by positivity)
  obtain ⟨u,hu,hu'⟩ := dyadic_odd (4+k) s
  rw [pow_add, show 2^4 = (16 : ℕ) by decide] at hu hu'
  obtain ⟨i,hi,h⟩ := dyadic_lift k _ r ((hu'.add_right z).trans hs)
  refine ⟨2*u+1,2*2^k+2*i,2*2^k-(2*i+2),by omega,by omega,by omega,?_⟩
  rw [add_assoc, symmetric_pair _ _ hi, ← add_assoc]
  exact h

lemma coarse_fibers (K x : ℕ) (hk : 0 < K) :
    (6*K)^2 ≤ #{f : Fin 4 → Fin (6*K) |
      (∑ i, tetrahedral (f i).val) ≡ x [MOD K]} := by
  let S := ({f : Fin 4 → Fin (6*K) |
    (∑ i, tetrahedral (f i).val) ≡ x [MOD K]} : Finset (Fin 4 → Fin (6*K)))
  let p : S → Fin (6*K) × Fin (6*K) := fun f => (f.val 2, f.val 3)
  have hp : Function.Surjective p := by
    rintro ⟨u,v⟩
    obtain ⟨r,hr⟩ := residue_shift K (tetrahedral u.val + tetrahedral v.val) x hk
    obtain ⟨a,b,ha,hb,h⟩ := modular_coverage r K hk
    refine ⟨⟨![⟨a,ha⟩,⟨b,hb⟩,u,v],?_⟩,rfl⟩
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rw [Fin.sum_univ_four, add_assoc]
    exact (h.add_right _).trans hr
  simpa only [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,sq] using
    Fintype.card_le_of_surjective p hp

lemma fine_fibers (k x L : ℕ) (hl : 32*2^k ≤ L) :
    L ≤ #{f : Fin 4 → Fin L |
      (∑ i, tetrahedral (f i).val) ≡ x [MOD 16*2^k*2^k]} := by
  let S := ({f : Fin 4 → Fin L |
    (∑ i, tetrahedral (f i).val) ≡ x [MOD 16*2^k*2^k]} : Finset (Fin 4 → Fin L))
  let p : S → Fin L := fun f => f.val 3
  have hp : Function.Surjective p := by
    intro u
    obtain ⟨r,hr⟩ := residue_shift (16*2^k*2^k) (tetrahedral u.val) x (by positivity)
    obtain ⟨a,b,c,ha,hb,hc,h⟩ := short_coverage k r
    refine ⟨⟨![⟨a,ha.trans_le hl⟩,⟨b,hb.trans_le hl⟩,⟨c,hc.trans_le hl⟩,u],?_⟩,rfl⟩
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rw [Fin.sum_univ_four]
    exact (h.add_right _).trans hr
  simpa only [Fintype.card_fin,Fintype.card_coe] using Fintype.card_le_of_surjective p hp

/-- A weighted comparison of the two modular counts with the exact
count. The two error terms use natural subtraction, hence only losses
of representations in the indicated direction enter the bound. -/
lemma weighted_loss (K L : ℕ) (hl : 0 < L) (I E : Finset ℕ)
    (P Q R : ℕ → ℕ) (hs : E ⊆ I)
    (hp : ∀ x, L^2 ≤ P x) (hq : ∀ x, L ≤ Q x)
    (hr : ∀ x ∈ E, R x = 0)
    (h₁ : 4*(∑ x ∈ I, Q x * (P x - K*Q x)) ≤ K*L^3)
    (h₂ : 4*(∑ x ∈ I, Q x * (Q x - 262144*K*R x)) ≤ L^3) :
    2 * E.card ≤ K := by
  let D x := Q x * (P x - K*Q x)
  let F x := Q x * (Q x - 262144*K*R x)
  have h : E.card * L^3 ≤ (∑ x ∈ I, D x) + K * ∑ x ∈ I, F x := by
    calc
      _ = ∑ _x ∈ E, L^3 := by simp
      _ ≤ ∑ x ∈ E, (D x + K*F x) := by
        apply sum_le_sum
        intro x hx
        calc
          L^3 = L * L^2 := by ring
          _ ≤ Q x * P x := Nat.mul_le_mul (hq x) (hp x)
          _ ≤ Q x * (P x - K*Q x + K*Q x) := Nat.mul_le_mul_left _ (by omega)
          _ = D x + K*F x := by
            simp only [D,F,hr x hx,mul_zero,tsub_zero]
            ring
      _ ≤ ∑ x ∈ I, (D x + K*F x) := sum_le_sum_of_subset hs
      _ = _ := by rw [sum_add_distrib, ← Finset.mul_sum]
  change 4*(∑ x ∈ I, D x) ≤ _ at h₁
  change 4*(∑ x ∈ I, F x) ≤ _ at h₂
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2*L^3 by positivity)
  have hf := Nat.mul_le_mul_left K h₂
  linarith only [h,h₁,hf]

/-- Control the loss from the modulus K to q = K²/4.
The ratio of the moduli is K/4, so the comparison allows a factor of four
over the uniform ratio. This bound involves only congruences. -/
def H1 : Prop :=
  ∀ j : ℕ,
    let K := 256 * 2^j
    let L := 6*K
    let q := 16*2^(5+j)*2^(5+j)
    let I := Finset.Ico (343868 + tetrahedral K) (343868 + tetrahedral (2*K))
    let S (f : Fin 4 → Fin L) := ∑ i, tetrahedral (f i).val
    let P (x : ℕ) := #{f : Fin 4 → Fin L | S f ≡ x [MOD K]}
    let Q (x : ℕ) := #{f : Fin 4 → Fin L | S f ≡ x [MOD q]}
    4*(∑ x ∈ I, Q x * (P x - K*Q x)) ≤ K*L^3

/-- Control the loss from q to equality in the same box.
The last coefficient allows slack in the comparison at scale K,
since the sum of four tetrahedra has range of order K³. -/
def H2 : Prop :=
  ∀ j : ℕ,
    let K := 256 * 2^j
    let L := 6*K
    let q := 16*2^(5+j)*2^(5+j)
    let I := Finset.Ico (343868 + tetrahedral K) (343868 + tetrahedral (2*K))
    let S (f : Fin 4 → Fin L) := ∑ i, tetrahedral (f i).val
    let Q (x : ℕ) := #{f : Fin 4 → Fin L | S f ≡ x [MOD q]}
    let R (x : ℕ) := #{f : Fin 4 → Fin L | S f = x}
    4*(∑ x ∈ I, Q x * (Q x - 262144*K*R x)) ≤ L^3

lemma scale_bound (h₁ : H1) (h₂ : H2) (j : ℕ) :
    let K := 256 * 2^j
    2 * #{x ∈ Finset.Ico (343868 + tetrahedral K) (343868 + tetrahedral (2*K)) |
      x ∈ NotSumOfFourTetrahedral} ≤ K := by
  intro K
  let L := 6*K
  let q := 16*2^(5+j)*2^(5+j)
  let I := Finset.Ico (343868 + tetrahedral K) (343868 + tetrahedral (2*K))
  let S (f : Fin 4 → Fin L) := ∑ i, tetrahedral (f i).val
  let P (x : ℕ) := #{f : Fin 4 → Fin L | S f ≡ x [MOD K]}
  let Q (x : ℕ) := #{f : Fin 4 → Fin L | S f ≡ x [MOD q]}
  let R (x : ℕ) := #{f : Fin 4 → Fin L | S f = x}
  refine weighted_loss K L (by unfold L K; positivity) I _ P Q R
    (filter_subset _ _) (fun x => coarse_fibers K x (by unfold K; positivity)) ?_ ?_
    (h₁ j) (h₂ j)
  · intro x
    apply fine_fibers (5+j) x L
    unfold L K
    rw [pow_add]
    norm_num
    omega
  · intro x hx
    have h := (mem_filter.mp hx).2
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro f hf
    exact h (fun i => (f i).val) (mem_filter.mp hf).2.symm

lemma tet_grows (k : ℕ) : k ≤ tetrahedral k := by
  cases k with
  | zero => exact Nat.zero_le _
  | succ n =>
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 6 by decide)
    rw [six_tet,mul_comm 6,mul_assoc]
    apply Nat.mul_le_mul_left
    exact (show 6 = 2*3 by decide).le.trans (Nat.mul_le_mul (by omega) (by omega))

lemma tet_mono : Monotone tetrahedral := by
  intro a b hab
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 6 by decide)
  rw [six_tet,six_tet]
  exact Nat.mul_le_mul (Nat.mul_le_mul hab (by omega)) (by omega)

theorem main : H1 → H2 → OMA.R_PollocksConjecture_pollock_tetrahedral_R2_H2_R1.H2 := by
  intro h₁ h₂ n hn
  let K (j : ℕ) := 256 * 2^j
  let B (j : ℕ) := 343868 + tetrahedral (K j)
  let E (j : ℕ) := (Finset.Ico 343868 (B j)).filter (· ∈ NotSumOfFourTetrahedral)
  have hbase : (E 0).card = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨h,hx'⟩ := mem_filter.mp hx
    obtain ⟨hl,hu⟩ := mem_Ico.mp h
    obtain ⟨f,hf⟩ := checked_interval x hl (hu.trans_le (by decide : B 0 ≤ 4194304))
    exact hx' f hf
  have hdouble (j : ℕ) : K (j+1) = 2*K j := by unfold K; rw [pow_succ]; ring
  have htotal (j : ℕ) : 2 * (E j).card ≤ K j := by
    induction j with
    | zero => rw [hbase,mul_zero]; exact Nat.zero_le _
    | succ j ih =>
      let T := (Finset.Ico (B j) (B (j+1))).filter (· ∈ NotSumOfFourTetrahedral)
      have ht : 2*T.card ≤ K j := by
        unfold T B
        rw [hdouble]
        exact scale_bound h₁ h₂ j
      have hs : E (j+1) ⊆ E j ∪ T := by
        intro x hx
        obtain ⟨h,hx'⟩ := mem_filter.mp hx
        obtain ⟨hl,hu⟩ := mem_Ico.mp h
        apply mem_union.mpr
        rcases lt_or_ge x (B j) with h|h
        · exact Or.inl (mem_filter.mpr ⟨mem_Ico.mpr ⟨hl,h⟩,hx'⟩)
        · exact Or.inr (mem_filter.mpr ⟨mem_Ico.mpr ⟨h,hu⟩,hx'⟩)
      have := (card_le_card hs).trans (card_union_le _ _)
      rw [hdouble]
      omega
  have hex : ∃ j, n < B j := by
    refine ⟨n,?_⟩
    have h : n < 2^n := Nat.lt_two_pow_self
    have ht := tet_grows (K n)
    unfold B K
    unfold K at ht
    omega
  have hu := Nat.find_spec hex
  have hs : Set.Icc 343868 n ∩ NotSumOfFourTetrahedral ⊆ (E (Nat.find hex) : Set ℕ) := by
    rintro x ⟨⟨hl,hx⟩,he⟩
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hl,hx.trans_lt hu⟩,he⟩
  have hc := Set.ncard_le_ncard hs (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at hc
  generalize hj : Nat.find hex = j at hc
  cases j with
  | zero =>
    rw [hbase] at hc
    rw [Nat.eq_zero_of_le_zero hc]
    simpa [tetrahedral] using hn
  | succ j =>
    have hl : B j ≤ n := le_of_not_gt (Nat.find_min hex (show j < Nat.find hex by omega))
    have ht := htotal (j+1)
    rw [hdouble] at ht
    exact le_trans (Nat.add_le_add_left (tet_mono (hc.trans (by omega : (E (j+1)).card ≤ K j))) _) hl

end OMA.R_PollocksConjecture_pollock_tetrahedral_R2_H2_R1_H2_R1
