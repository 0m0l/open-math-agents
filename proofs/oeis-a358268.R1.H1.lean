import OMAReductions.R_oeis_a358268_R1

/-!
A positive witness for every exponent in OEIS A358268 (Robert Israel).
Chai Wah Wu extended the numerical table. The Lean statement is by @max-otc
and the H1 reduction is by Devin Watson. The separated digit-block method
builds on work of K. G. Hare, S. Laishram and T. Stoll (arXiv:1001.4169).
John Charles Saunders treated exact ratios for squares (arXiv:1311.0515).
The support polynomial and finite-state scalar construction here give the
exact ratio n at every exponent n ≥ 3. Proof by @loredan1994.
-/

namespace BinaryWeight358268
open OMA.S_oeis_a358268

@[simp] theorem weight_zero : binWeight 0=0 := rfl
@[simp] theorem weight_one : binWeight 1=1 := by decide

theorem split_block {L x : ℕ} (bound : x < 2^L) (y : ℕ) :
    binWeight (x+2^L*y) = binWeight x + binWeight y := by
  by_cases pos : y=0
  · simp [pos]
  have len : (Nat.digits 2 x).length ≤ L := (Nat.digits_length_le_iff (by decide) x).mpr bound
  have dl := Nat.digits_append_zeroes_append_digits (b:=2) (k:=L-(Nat.digits 2 x).length) (n:=x)
    (by decide) (Nat.pos_of_ne_zero pos)
  rw [Nat.add_sub_of_le len] at dl
  simp [binWeight,← dl]

theorem ones_complement (L x : ℕ) (bound : x < 2^L) :
    binWeight (2^L-1-x) + binWeight x = L := by
  induction L generalizing x with
  | zero =>
    obtain rfl : x=0 := by simpa using bound
    rfl
  | succ L ih =>
    rw [pow_succ] at bound ⊢
    have bp : 0 < 2^L := by positivity
    by_cases lt : x < 2^L
    · have low : 2^L-1-x < 2^L := by omega
      rw [show 2^L*2-1-x=(2^L-1-x)+2^L*1 by omega,split_block low,weight_one]
      have := ih x lt
      omega
    · let y := x-2^L
      have yl : y < 2^L := by dsimp [y]; omega
      have ex : x=y+2^L*1 := by dsimp [y]; omega
      have comp : 2^L*2-1-x=2^L-1-y := by dsimp [y]; omega
      rw [comp,ex,split_block yl,weight_one]
      have := ih y yl
      omega

theorem repdigit_multiple {L c : ℕ} (pos : 0 < c) (bound : c ≤ 2^L) :
    binWeight (c*(2^L-1)) = L := by
  have bp : 0 < 2^L := by positivity
  have e : c*(2^L-1) = (2^L-c)+2^L*(c-1) := by
    rw [Nat.mul_sub, Nat.mul_sub]
    simp only [Nat.mul_one,mul_comm c]
    have cap : c ≤ 2^L*c := Nat.le_mul_of_pos_left c bp
    have cap' : 2^L ≤ 2^L*c := Nat.le_mul_of_pos_right _ pos
    omega
  rw [e,split_block (by omega)]
  have cp : c-1 < 2^L := by omega
  simpa only [show 2^L-1-(c-1)=2^L-c by omega] using ones_complement L (c-1) cp

end BinaryWeight358268


namespace BinaryWeight358268
open Polynomial

noncomputable def P : Polynomial ℤ :=
  3 + 3*X^2 + 3*X^3 - X^4 + 3*X^5 + 3*X^6

private structure PositiveShape (f : Polynomial ℤ) (m : ℕ) : Prop where
  nonnegative : ∀ j, 0 ≤ f.coeff j
  positive : ∀ j, 0 < f.coeff j ↔ j=0 ∨ 2 ≤ j ∧ j ≤ m

private theorem power2 : P^2 = Polynomial.C 9 + Polynomial.C 18 * X^2 + Polynomial.C 18 * X^3 + Polynomial.C 3 * X^4 + Polynomial.C 36 * X^5 + Polynomial.C 21 * X^6 + Polynomial.C 12 * X^7 + Polynomial.C 37 * X^8 + Polynomial.C 12 * X^9 + Polynomial.C 3 * X^10 + Polynomial.C 18 * X^11 + Polynomial.C 9 * X^12 := by
  simp only [P,Polynomial.C_ofNat]
  ring

private theorem base2 : PositiveShape (P^2) 12 := by
  have h (j : ℕ) : (0 ≤ (P^2).coeff j) ∧
      (0 < (P^2).coeff j ↔ j=0 ∨ 2 ≤ j ∧ j ≤ 12) := by
    rw [power2]
    simp only [Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,Polynomial.coeff_C]
    by_cases bound : j ≤ 12
    · interval_cases j <;> norm_num
    · have outside (k : ℕ) (hk : k ≤ 12) : j ≠ k := by omega
      simp (disch := decide) [outside, bound]
  exact ⟨fun j => (h j).1, fun j => (h j).2⟩

private theorem power3 : P^3 = Polynomial.C 27 + Polynomial.C 81 * X^2 + Polynomial.C 81 * X^3 + Polynomial.C 54 * X^4 + Polynomial.C 243 * X^5 + Polynomial.C 135 * X^6 + Polynomial.C 189 * X^7 + Polynomial.C 387 * X^8 + Polynomial.C 162 * X^9 + Polynomial.C 252 * X^10 + Polynomial.C 360 * X^11 + Polynomial.C 134 * X^12 + Polynomial.C 198 * X^13 + Polynomial.C 225 * X^14 + Polynomial.C 54 * X^15 + Polynomial.C 54 * X^16 + Polynomial.C 81 * X^17 + Polynomial.C 27 * X^18 := by
  simp only [P,Polynomial.C_ofNat]
  ring

private theorem base3 : PositiveShape (P^3) 18 := by
  have h (j : ℕ) : (0 ≤ (P^3).coeff j) ∧
      (0 < (P^3).coeff j ↔ j=0 ∨ 2 ≤ j ∧ j ≤ 18) := by
    rw [power3]
    simp only [Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,Polynomial.coeff_C]
    by_cases bound : j ≤ 18
    · interval_cases j <;> norm_num
    · have outside (k : ℕ) (hk : k ≤ 18) : j ≠ k := by omega
      simp (disch := decide) [outside, bound]
  exact ⟨fun j => (h j).1, fun j => (h j).2⟩


private theorem multiply_shape {f g : Polynomial ℤ} {m n : ℕ}
    (hf : PositiveShape f m) (hg : PositiveShape g n) (m3 : 3 ≤ m) (n2 : 2 ≤ n) :
    PositiveShape (f*g) (m+n) := by
  have nonneg (ij : ℕ × ℕ) : 0 ≤ f.coeff ij.1 * g.coeff ij.2 :=
    mul_nonneg (hf.nonnegative _) (hg.nonnegative _)
  constructor
  · intro j
    rw [Polynomial.coeff_mul]
    exact Finset.sum_nonneg (fun ij _ => nonneg ij)
  · intro j
    rw [Polynomial.coeff_mul, Finset.sum_pos_iff_of_nonneg (fun ij _ => nonneg ij)]
    constructor
    · rintro ⟨⟨x,y⟩,mem,pos⟩
      have add := Finset.HasAntidiagonal.mem_antidiagonal.mp mem
      have fx := (hf.positive x).mp (pos_of_mul_pos_left pos (hg.nonnegative y))
      have gy := (hg.positive y).mp (pos_of_mul_pos_right pos (hf.nonnegative x))
      omega
    · intro allowed
      have witness : ∃ x y, x+y=j ∧ (x=0 ∨ 2 ≤ x ∧ x ≤ m) ∧ (y=0 ∨ 2 ≤ y ∧ y ≤ n) := by
        by_cases low : j ≤ m
        · exact ⟨j,0,by omega,by omega,Or.inl rfl⟩
        by_cases edge : j=m+1
        · exact ⟨m-1,2,by omega,by omega,by omega⟩
        · exact ⟨m,j-m,by omega,by omega,by omega⟩
      obtain ⟨x,y,add,fx,gy⟩ := witness
      exact ⟨(x,y),Finset.HasAntidiagonal.mem_antidiagonal.mpr add,mul_pos ((hf.positive x).mpr fx) ((hg.positive y).mpr gy)⟩

private theorem powers_shape (n : ℕ) (hn : 2 ≤ n) : PositiveShape (P^n) (6*n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases n2 : n=2
    · simpa only [n2] using base2
    by_cases n3 : n=3
    · simpa only [n3] using base3
    obtain ⟨k,rfl⟩ : ∃ k, n=k+2 := ⟨n-2,by omega⟩
    have prev := ih k (by omega) (by omega)
    rw [pow_add,show 6*(k+2)=6*k+12 by omega]
    exact multiply_shape prev base2 (by omega) (by decide)

theorem coeff_nonneg {n : ℕ} (hn : 2 ≤ n) (i : ℕ) : 0 ≤ (P^n).coeff i :=
  (powers_shape n hn).nonnegative i

theorem coeff_pos_iff {n : ℕ} (hn : 2 ≤ n) (i : ℕ) :
    0 < (P^n).coeff i ↔ i=0 ∨ 2 ≤ i ∧ i ≤ 6*n := (powers_shape n hn).positive i

theorem coeff_eq_zero_iff {n : ℕ} (hn : 2 ≤ n) (i : ℕ) :
    (P^n).coeff i = 0 ↔ i=1 ∨ 6*n < i := by
  have := coeff_nonneg hn i
  have := coeff_pos_iff hn i
  omega

theorem support_eq {n : ℕ} (hn : 2 ≤ n) :
    (P^n).support = (Finset.range (6*n+1)).erase 1 := by
  ext i
  rw [Polynomial.mem_support_iff, Finset.mem_erase, Finset.mem_range]
  have := coeff_eq_zero_iff hn i
  omega

theorem support_card {n : ℕ} (hn : 2 ≤ n) : (P^n).support.card = 6*n := by
  rw [support_eq hn,Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)),Finset.card_range]
  omega

end BinaryWeight358268


namespace BinaryWeight358268

open OMA.S_oeis_a358268
open scoped BigOperators

/-- Separated coefficients, starting with the highest place. -/
theorem weight_reverse_blocks (L j : ℕ) (f : ℕ → ℕ)
    (hf : ∀ i ≤ j, f i < 2 ^ L) :
    binWeight (∑ i ∈ Finset.range (j+1), f i * (2^L)^(j-i)) =
      ∑ i ∈ Finset.range (j+1), binWeight (f i) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have regroup :
        ∑ i ∈ Finset.range (j+1), f i * (2^L)^(j+1-i) =
        2^L * ∑ i ∈ Finset.range (j+1), f i * (2^L)^(j-i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have le : i ≤ j := by simpa using hi
      rw [show j+1-i=(j-i)+1 by omega, pow_succ]
      ring
    rw [Finset.sum_range_succ, Finset.sum_range_succ (f := fun i => binWeight (f i)),
      regroup]
    simp only [Nat.sub_self, pow_zero, mul_one]
    rw [add_comm _ (f (j+1)), split_block (hf _ (by omega)), ih (by
      intro i hi; exact hf _ (by omega)), add_comm]

private def scalarCap (n M j : ℕ) : ℕ := M * (2^n)^(n-j)

private abbrev ScalarState (n M : ℕ) :=
  (j : Fin (n+1)) → Fin (scalarCap n M j + 1) → ZMod n

private def weightState (n M s : ℕ) : ScalarState n M :=
  fun j d => (binWeight (d.val * s ^ j.val) : ℕ)

private theorem choose_index {n M : ℕ} (j : Fin (n+1))
    (d : Fin (scalarCap n M j + 1)) (i : Fin j.val) :
    d.val * j.val.choose i.val < scalarCap n M i.val + 1 := by
  have hj : j.val ≤ n := by omega
  have hi : i.val < j.val := i.isLt
  have hd : d.val ≤ scalarCap n M j := by omega
  have hq : j.val.choose i.val ≤ 2^n :=
    (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) hj)
  apply Nat.lt_succ_of_le
  calc
    _ ≤ scalarCap n M j * 2^n := Nat.mul_le_mul hd hq
    _ = M * (2^n)^(n-j.val+1) := by simp [scalarCap, pow_succ, Nat.mul_assoc]
    _ ≤ scalarCap n M i := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by positivity) (by omega))

private def advance (n M : ℕ) (v : ScalarState n M) : ScalarState n M :=
  fun j d => v j d + ∑ i : Fin j.val,
    v ⟨i.val, by omega⟩ ⟨d.val * j.val.choose i.val, choose_index j d i⟩

private theorem advance_injective (n M : ℕ) : Function.Injective (advance n M) := by
  intro u v heq
  have rows : ∀ k, ∀ (h : k < n+1) (d : Fin (scalarCap n M k + 1)),
      u ⟨k,h⟩ d = v ⟨k,h⟩ d := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk d
      have e := congrFun (congrFun heq ⟨k,hk⟩) d
      let j : Fin (n+1) := ⟨k,hk⟩
      have hsum : (∑ i : Fin j.val, u ⟨i.val, by omega⟩
          ⟨d.val * j.val.choose i.val, choose_index j d i⟩) =
          ∑ i : Fin j.val, v ⟨i.val, by omega⟩
          ⟨d.val * j.val.choose i.val, choose_index j d i⟩ := by
        apply Finset.sum_congr rfl
        intro i _
        exact ih i.val i.isLt _ _
      unfold advance at e
      rw [hsum] at e
      exact add_right_cancel e
  funext j d
  exact rows j j.isLt d

private theorem realize_advance (n M s : ℕ) : ∃ L : ℕ, 0 < L ∧
    weightState n M (s+2^L) = advance n M (weightState n M s) := by
  let bound := M * (2^n)^n * 2^n * (s+1)^n
  let L := bound+1
  refine ⟨L, by dsimp [L]; omega, ?_⟩
  funext j d
  let f := fun i => d.val * j.val.choose i * s^i
  have hj : j.val ≤ n := by omega
  have hd : d.val ≤ M*(2^n)^n := by
    have h : d.val ≤ scalarCap n M j := by omega
    exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by positivity) (Nat.sub_le _ _)))
  have hf : ∀ i ≤ j.val, f i < 2^L := by
    intro i hi
    have hc : j.val.choose i ≤ 2^n :=
      (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) hj)
    have hp : s^i ≤ (s+1)^n :=
      (Nat.pow_le_pow_left (by omega : s ≤ s+1) i).trans
        (Nat.pow_le_pow_right (by omega) (hi.trans hj))
    have hfb : f i ≤ bound := Nat.mul_le_mul (Nat.mul_le_mul hd hc) hp
    exact lt_of_le_of_lt hfb ((Nat.lt_succ_self _).trans (Nat.lt_two_pow_self))
  have hex : d.val * (s+2^L)^j.val =
      ∑ i ∈ Finset.range (j.val+1), f i * (2^L)^(j.val-i) := by
    rw [add_pow, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [f]
    ring
  simp only [weightState, advance]
  rw [hex, weight_reverse_blocks L j.val f hf, Finset.sum_range_succ]
  simp only [Nat.cast_add, Nat.cast_sum, f, Nat.choose_self, mul_one]
  rw [add_comm]
  congr 1
  exact (Fin.sum_univ_eq_sum_range (fun i => (binWeight (d.val * j.val.choose i * s^i) : ZMod n)) j.val).symm

private theorem state_pow_two (n M L : ℕ) :
    weightState n M (2^L) = weightState n M 1 := by
  funext j d
  simp only [weightState, one_pow, mul_one, ← pow_mul]
  have h : binWeight (2^(L*j.val)*d.val) = binWeight d.val := by
    simpa using split_block (L:=L*j.val) (x:=0) (by positivity) d.val
  rw [mul_comm, h]

private theorem realize_positive_iterate (n M t : ℕ) :
    ∃ S : ℕ, Odd S ∧ (advance n M)^[t+1] (weightState n M 0) = weightState n M S := by
  induction t with
  | zero =>
    obtain ⟨L, _, h⟩ := realize_advance n M 0
    refine ⟨1, by decide, ?_⟩
    simpa [state_pow_two] using h.symm
  | succ t ih =>
    obtain ⟨s, hs, ht⟩ := ih
    obtain ⟨L, hl, hv⟩ := realize_advance n M s
    refine ⟨s+2^L, hs.add_even (Even.pow_of_ne_zero (by decide : Even 2) (by omega)), ?_⟩
    rw [Function.iterate_succ_apply', ht, hv]

/-- Simultaneous divisibility of the weights of bounded multiples of an odd power. -/
theorem exists_odd_scalar (n M : ℕ) (hn : 0 < n) :
    ∃ S : ℕ, Odd S ∧ ∀ d ≤ M, n ∣ binWeight (d*S^n) := by
  let : NeZero n := ⟨by omega⟩
  let v := weightState n M 0
  have hper := (advance_injective n M).mem_periodicPts v
  obtain ⟨m, hm, he⟩ := hper
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  obtain ⟨S, hS, hs⟩ := realize_positive_iterate n M t
  have eq : weightState n M S = v := hs.symm.trans he
  refine ⟨S, hS, ?_⟩
  intro d hd
  let j : Fin (n+1) := ⟨n,by omega⟩
  let e : Fin (scalarCap n M j+1) := ⟨d,by simpa [j, scalarCap] using hd⟩
  have hr := congrFun (congrFun eq j) e
  simpa [v, weightState, j, e, zero_pow (by omega : n ≠ 0), ZMod.natCast_eq_zero_iff] using hr

end BinaryWeight358268


namespace BinaryWeight358268
open OMA.S_oeis_a358268
open scoped BigOperators

theorem borrow_pair_weight {L a b : ℕ} (ap : 0<a) (bp : 0<b) (lo : a<2^L) :
    (binWeight (2^L*b-a) : ℤ) = L + (binWeight (b-1) : ℤ) - binWeight (a-1) := by
  have yb : 2^L ≤ 2^L*b := Nat.le_mul_of_pos_right _ bp
  have eq : 2^L*b-a = (2^L-a)+2^L*(b-1) := by
    rw [Nat.mul_sub,Nat.mul_one]
    omega
  have cp := ones_complement L (a-1) (by omega)
  rw [show 2^L-1-(a-1)=2^L-a by omega] at cp
  rw [eq,split_block (by omega)]
  omega

def pairNum (Y : ℕ) (F : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | r+1 => (Y*F 1-F 0) + Y^2 * pairNum Y (fun j => F (j+2)) r

theorem pair_weight (L r : ℕ) (F : ℕ → ℕ)
    (bounds : ∀ i<2*r, 0<F i ∧ F i<2^L) :
    (binWeight (pairNum (2^L) F r) : ℤ) = (r:ℤ)*L +
    ∑ i ∈ Finset.range r, ((binWeight (F (2*i+1)-1):ℤ)-binWeight (F (2*i)-1)) := by
  induction r generalizing F with
  | zero => simp [pairNum]
  | succ r ih =>
    have a := bounds 0 (by omega)
    have b := bounds 1 (by omega)
    have lo : 2^L*F 1-F 0 < 2^(2*L) := by
      have yl : 0 < 2^L := by positivity
      have lb := Nat.mul_lt_mul_of_pos_left b.2 yl
      rw [show 2*L=L+L by omega,pow_add]
      omega
    have ihTail := ih (fun j => F (j+2)) (fun i hi => bounds (i+2) (by omega))
    rw [pairNum,show (2^L)^2=2^(2*L) by rw [←pow_mul,Nat.mul_comm L],split_block lo]
    rw [Nat.cast_add,borrow_pair_weight a.1 b.1 a.2,ihTail,Finset.sum_range_succ']
    simp only [Nat.mul_zero,Nat.zero_add,Nat.cast_succ]
    simp_rw [Nat.mul_succ,show ∀ i, 2*i+2+1=2*i+1+2 by omega]
    ring

/-- An even-length prefix of an alternating power sum is the negative
of the concatenated borrow pairs. -/
theorem pair_int (Y r : ℕ) (F : ℕ → ℕ) (_yp : 0<Y)
    (bounds : ∀ i<2*r, 0<F i ∧ F i<Y) :
    (∑ i ∈ Finset.range (2*r), (F i:ℤ)*(-(Y:ℤ))^i) = -(pairNum Y F r : ℤ) := by
  induction r generalizing F with
  | zero => simp [pairNum]
  | succ r ih =>
    have a := bounds 0 (by omega)
    have b := bounds 1 (by omega)
    have hle : F 0 ≤ Y*F 1 := a.2.le.trans (Nat.le_mul_of_pos_right _ b.1)
    have ihTail := ih (fun i => F (i+2)) (fun i hi => bounds (i+2) (by omega))
    rw [show 2*(r+1)=2*r+1+1 by omega,Finset.sum_range_succ',Finset.sum_range_succ']
    simp only [pow_zero,pow_one,mul_one,Nat.zero_add]
    have inside : (∑ i ∈ Finset.range (2*r), (F (i+1+1):ℤ)*(-(Y:ℤ))^(i+1+1)) =
        (∑ i ∈ Finset.range (2*r), (F (i+2):ℤ)*(-(Y:ℤ))^i)*(Y:ℤ)^2 := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [pow_succ,pow_succ]
      ring
    rw [inside,ihTail,pairNum,Nat.cast_add,Nat.cast_sub hle,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow]
    ring

private theorem alternating_binomial (A Y n : ℕ) :
    (∑ i ∈ Finset.range (n+1), ((A*n.choose i:ℕ):ℤ)*(-(Y:ℤ))^i) =
    (A:ℤ)*(1-(Y:ℤ))^n := by
  rw [sub_eq_add_neg,add_comm (1:ℤ),add_pow,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Nat.cast_mul,one_pow,mul_one]
  ring

private theorem scaled_bound {A L n : ℕ} (ap : 0<A) (h : A*2^n < 2^L) {i : ℕ} (hi : i ≤ n) :
    0 < A*n.choose i ∧ A*n.choose i < 2^L :=
  ⟨Nat.mul_pos ap (Nat.choose_pos hi),lt_of_le_of_lt
    (Nat.mul_le_mul_left A (Nat.choose_le_two_pow _ _)) h⟩

theorem odd_pair_value (r A L : ℕ) (ap : 0<A) (h : A*2^(2*r+1)<2^L) :
    A*(2^L-1)^(2*r+1) = pairNum (2^L) (fun i => A*(2*r+1).choose i) (r+1) := by
  let n := 2*r+1
  let Y := 2^L
  have yp : 0<Y := by dsimp [Y]; positivity
  have pair := pair_int Y (r+1) (fun i => A*n.choose i) yp
    (fun i hi => scaled_bound ap h (by omega))
  rw [show 2*(r+1)=n+1 by omega,alternating_binomial] at pair
  have sign : (1-(Y:ℤ))^n = -((Y:ℤ)-1)^n := by
    have := (show Odd n from ⟨r,by omega⟩).neg_pow ((Y:ℤ)-1)
    simpa only [neg_sub] using this
  rw [sign,mul_neg,neg_inj] at pair
  have result : ((A*(Y-1)^n:ℕ):ℤ) = (pairNum Y (fun i => A*n.choose i) (r+1):ℤ) := by
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_sub yp,Nat.cast_one]; exact pair
  exact_mod_cast result

theorem even_pair_value (r A L : ℕ) (ap : 0<A) (h : A*2^(2*r)<2^L) :
    A*(2^L-1)^(2*r) = A+2^L*pairNum (2^L) (fun i => A*(2*r).choose (i+1)) r := by
  let n := 2*r
  let Y := 2^L
  have yp : 0<Y := by dsimp [Y]; positivity
  have pair := pair_int Y r (fun i => A*n.choose (i+1)) yp
    (fun i hi => scaled_bound ap h (by omega))
  have total := alternating_binomial A Y n
  rw [Finset.sum_range_succ'] at total
  simp only [pow_zero,Nat.choose_zero_right,mul_one] at total
  have inside : (∑ i ∈ Finset.range n, ((A*n.choose (i+1):ℕ):ℤ)*(-(Y:ℤ))^(i+1)) =
      (∑ i ∈ Finset.range n, ((A*n.choose (i+1):ℕ):ℤ)*(-(Y:ℤ))^i)*(-(Y:ℤ)) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_succ,mul_assoc]
  rw [inside,pair,neg_mul_neg] at total
  have sign : (1-(Y:ℤ))^n = ((Y:ℤ)-1)^n := by
    have := (show Even n from ⟨r,by omega⟩).neg_pow ((Y:ℤ)-1)
    simpa only [neg_sub] using this
  rw [sign] at total
  have result : ((A*(Y-1)^n:ℕ):ℤ) =
      ((A+Y*pairNum Y (fun i => A*n.choose (i+1)) r:ℕ):ℤ) := by
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_sub yp,Nat.cast_one,Nat.cast_add,Nat.cast_mul,←total]
    ring
  exact_mod_cast result

/-- Binomial symmetry pairs all odd-index weights with the same even-index
weights in reverse order. -/
theorem repPower_odd (r A L : ℕ) (ap : 0 < A) (h : A*2^(2*r+1) < 2^L) :
    binWeight (A*(2^L-1)^(2*r+1)) = (r+1)*L := by
  let n := 2*r+1
  let F := fun i => A*n.choose i
  let W := fun i => (binWeight (F i-1):ℤ)
  have pair := pair_weight L (r+1) F (fun i hi => scaled_bound ap h (by omega))
  have refl := Finset.sum_range_reflect (fun i => W (2*i)) (r+1)
  have eqsum : (∑ i ∈ Finset.range (r+1), W (2*i+1)) = ∑ i ∈ Finset.range (r+1), W (2*i) := by
    rw [← refl]
    apply Finset.sum_congr rfl
    intro i mem
    have ir := Finset.mem_range.mp mem
    have eq : 2*(r+1-1-i)=n-(2*i+1) := by dsimp [n]; omega
    simp only [eq, W, F, Nat.choose_symm (show 2*i+1 ≤ n by dsimp [n]; omega)]
  change (binWeight (pairNum (2^L) F (r+1)):ℤ) = _ +
      ∑ i ∈ Finset.range (r+1), (W (2*i+1)-W (2*i)) at pair
  rw [Finset.sum_sub_distrib,eqsum,sub_self,add_zero] at pair
  rw [odd_pair_value r A L ap h]
  exact_mod_cast pair

def evenOffset (r A : ℕ) : ℤ :=
  (binWeight A:ℤ) + ∑ i ∈ Finset.range r,
    ((binWeight (A*(2*r).choose (2*i+2)-1):ℤ)-binWeight (A*(2*r).choose (2*i+1)-1))

theorem repPower_even (r A L : ℕ) (ap : 0 < A) (h : A*2^(2*r) < 2^L) :
    (binWeight (A*(2^L-1)^(2*r)):ℤ) = (r:ℤ)*L + evenOffset r A := by
  have cap := Nat.le_mul_of_pos_right A (show 0 < 2^(2*r) by positivity)
  have pair := pair_weight L r (fun i => A*(2*r).choose (i+1))
    (fun i hi => scaled_bound ap h (by omega))
  rw [even_pair_value r A L ap h,split_block (lt_of_le_of_lt cap h),Nat.cast_add,pair,evenOffset]
  ring

end BinaryWeight358268


namespace BinaryWeight358268
open OMA.S_oeis_a358268

private theorem weight_double (k : ℕ) : binWeight (2*k) = binWeight k := by
  simpa using split_block (L:=1) (x:=0) (by decide) k

private theorem weight_double_one (k : ℕ) : binWeight (2*k+1) = 1+binWeight k := by
  simpa [Nat.add_comm] using split_block (L:=1) (x:=1) (by decide) k

/-- Decrementing a positive integer removes one set bit and fills the bit
positions below it. -/
theorem weight_decrement (x : ℕ) (positive : 0 < x) :
    (binWeight (x-1):ℤ) = (binWeight x:ℤ)-1+x.factorization 2 := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    let k := x/2
    by_cases binary : x%2=0
    · have eq : x=2*k := by dsimp [k]; omega
      have kp : 0<k := by omega
      have prev := ih k (by omega) kp
      rw [eq,weight_double,show 2*k-1=2*(k-1)+1 by omega,weight_double_one,
        Nat.factorization_mul (by decide : (2:ℕ)≠0) kp.ne',Finsupp.add_apply,
        Nat.Prime.factorization_self Nat.prime_two]
      omega
    · have eq : x=2*k+1 := by dsimp [k]; omega
      have no : ¬2 ∣ x := by omega
      rw [Nat.factorization_eq_zero_of_not_dvd no,eq,weight_double_one,
        show 2*k+1-1=2*k by omega,weight_double]
      omega

def evenResidue (r : ℕ) : ℤ :=
  ∑ i ∈ Finset.range r, ((((2*r).choose (2*i+2)).factorization 2 : ℤ) -
    ((2*r).choose (2*i+1)).factorization 2)

theorem evenOffset_residue (r A : ℕ) (positive : 0 < A)
    (weights : ∀ i ≤ 2*r, 2*r ∣ binWeight (A*(2*r).choose i)) :
    ((2*r:ℕ):ℤ) ∣ evenOffset r A - evenResidue r := by
  let n := 2*r
  let F := fun i => A*n.choose i
  have dec {i : ℕ} (hi : i ≤ n) :
      (binWeight (F i-1):ℤ) = (binWeight (F i):ℤ)-1+
        A.factorization 2+(n.choose i).factorization 2 := by
    have pos := Nat.choose_pos hi
    rw [weight_decrement (F i) (Nat.mul_pos positive pos)]
    simp [F,Nat.factorization_mul positive.ne' pos.ne',add_assoc]
  have div (i : ℕ) (hi : i ≤ n) : (n:ℤ) ∣ (binWeight (F i):ℤ) := by
    exact_mod_cast (weights i hi)
  have zer : (n:ℤ) ∣ (binWeight A:ℤ) := by simpa [F] using div 0 (Nat.zero_le _)
  unfold evenOffset evenResidue
  rw [add_sub_assoc,←Finset.sum_sub_distrib]
  apply dvd_add zer
  apply Finset.dvd_sum
  intro i hi
  have bound := Finset.mem_range.mp hi
  have he : 2*i+2 ≤ n := by dsimp [n]; omega
  have ho : 2*i+1 ≤ n := by dsimp [n]; omega
  change (n:ℤ) ∣ ((binWeight (F (2*i+2)-1):ℤ)-binWeight (F (2*i+1)-1)) -
    (((n.choose (2*i+2)).factorization 2:ℤ)-(n.choose (2*i+1)).factorization 2)
  rw [dec he,dec ho]
  obtain ⟨u,eu⟩ := div _ he
  obtain ⟨v,ev⟩ := div _ ho
  refine ⟨u-v,?_⟩
  rw [eu,ev]
  ring

end BinaryWeight358268

namespace BinaryWeight358268
open OMA.S_oeis_a358268 Polynomial

def pack (H : ℕ) : List ℕ → ℕ
  | [] => 0
  | b::bs => b+2^H*pack H bs

theorem weight_pack {H : ℕ} (bs : List ℕ) (bound : ∀ x ∈ bs, x < 2^H) :
    binWeight (pack H bs) = (bs.map binWeight).sum := by
  induction bs with
  | nil => rfl
  | cons x bs ih =>
    rw [pack, split_block (bound x (by simp)),ih (fun d mem => bound d (by simp [mem]))]
    rfl

theorem weight_odd_pred {u : ℕ} (odd : Odd u) : binWeight (u-1)+1=binWeight u := by
  obtain ⟨t,rfl⟩ := odd
  rw [show 2*t+1-1=0+2^1*t by omega,show 2*t+1=1+2^1*t by omega,
    split_block (by decide : 0 < 2^1),split_block (by decide : 1 < 2^1)]
  simp [add_comm]

def witness (H W : ℕ) : ℕ := pack H [3*W,0,3*W,3*W,2^H-W,3*W-1,3*W]

theorem witness_pos {H W : ℕ} (wp : 0 < W) : 0 < witness H W := by
  unfold witness
  rw [pack]
  positivity

theorem witness_eval {H W : ℕ} (wp : 0 < W) (cap : 3*W < 2^H) :
    (witness H W : ℤ) = W*P.eval (2^H : ℤ) := by
  have v : W ≤ 2^H := by omega
  have b : 1 ≤ 3*W := by omega
  simp [witness,pack,Int.natCast_sub v,Int.natCast_sub b,P]
  ring

theorem witness_weight {H L W : ℕ} (odd : Odd W) (cap : 3*W < 2^H)
    (w : binWeight W=L) (w3 : binWeight (3*W)=L) :
    binWeight (witness H W)=H+4*L := by
  have wp : 0 < W := by obtain ⟨t,ht⟩ := odd; omega
  have comp := ones_complement H (W-1) (by omega)
  rw [show 2^H-1-(W-1)=2^H-W by omega] at comp
  have m := weight_odd_pred odd
  have m3 := weight_odd_pred ((show Odd 3 by decide).mul odd)
  unfold witness
  rw [weight_pack _ (by intro x mem; simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem; omega)]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,weight_zero] 
  omega

/-- Independent radix blocks with a uniform gap exponent. -/
theorem weight_radix_sum {H : ℕ} (N : ℕ) (f : ℕ → ℕ) (small : ∀ i < N, f i < 2^H) :
    binWeight (∑ i ∈ Finset.range N, f i*(2^H)^i) =
      ∑ i ∈ Finset.range N, binWeight (f i) := by
  induction N generalizing f with
  | zero => simp
  | succ N ih =>
    have form : (∑ i ∈ Finset.range (N+1), f i*(2^H)^i) =
        f 0+2^H*∑ i ∈ Finset.range N, f (i+1)*(2^H)^i := by
      rw [Finset.sum_range_succ',Finset.mul_sum]
      simp only [pow_zero,mul_one]
      rw [add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [pow_succ]; ring
    rw [form,split_block (small 0 (by omega)),ih (fun i => f (i+1)) (fun i hi => small _ (by omega)),
      Finset.sum_range_succ']
    omega

/-- Evaluate the numerator using exactly the support of the positive power;
the width assumption prevents any binary carries between its blocks. -/
theorem witness_power_weight {n H W : ℕ} (hn : 2 ≤ n) (wp : 0 < W) (cap : 3*W < 2^H)
    (small : ∀ i ∈ (P^n).support, ((P^n).coeff i).toNat*W^n < 2^H) :
    binWeight ((witness H W)^n) =
      ∑ i ∈ (P^n).support, binWeight (((P^n).coeff i).toNat*W^n) := by
  let N := (P^n).natDegree+1
  let f := fun i => ((P^n).coeff i).toNat*W^n
  have full (i : ℕ) : f i < 2^H := by
    by_cases mem : i ∈ (P^n).support
    · exact small i mem
    · have z : (P^n).coeff i=0 := by simpa using mem
      simp [f,z]
  have encode : (witness H W)^n = ∑ i ∈ Finset.range N, f i*(2^H)^i := by
    apply Int.ofNat_inj.mp
    push_cast
    rw [witness_eval wp cap,mul_pow,← Polynomial.eval_pow, Polynomial.eval_eq_sum_range, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [f,Nat.cast_mul,Nat.cast_pow,Int.toNat_of_nonneg (coeff_nonneg hn i)]
    ring
  rw [encode,weight_radix_sum N f (fun i _ => full i)]
  symm
  apply Finset.sum_subset
  · intro i mem
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp mem)))
  · intro i _ absent
    have z : (P^n).coeff i=0 := by simpa using absent
    simp [f,z]

end BinaryWeight358268



namespace BinaryWeight358268
open OMA.S_oeis_a358268
open scoped BigOperators

private theorem total_offset_dvd {I : Finset ℕ} {e : ℕ → ℤ} {n : ℕ} {t : ℤ}
    (card : I.card = 6*n) (same : ∀ i ∈ I, (n:ℤ) ∣ e i - t) :
    (n:ℤ) ∣ ∑ i ∈ I, e i := by
  have sumdiff := Finset.dvd_sum same
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, card] at sumdiff
  have multiple : (n:ℤ) ∣ ((6*n:ℕ):ℤ)*t := ⟨6*t,by push_cast; ring⟩
  exact (dvd_sub_left multiple).mp sumdiff

/-- For one odd scalar, the total weight is eventually affine in the block width,
with both its slope and its constant term divisible by the exponent. -/
theorem total_weight_affine
    {n : ℕ} (hn : 3 ≤ n) :
    ∃ S : ℕ, Odd S ∧ ∃ z : ℤ, ∃ L₀ : ℕ, ∀ L ≥ L₀,
      (∑ i ∈ (P^n).support, (binWeight (((P^n).coeff i).toNat*(S*(2^L-1))^n) : ℤ)) =
        (n : ℤ)*(6*(((n+1)/2 : ℕ) : ℤ)*L+z) := by
  let I := (P^n).support
  let c := fun i => ((P^n).coeff i).toNat
  let U := I.sup c
  obtain ⟨S,hS,hweight⟩ := exists_odd_scalar n (U*2^n) (by omega)
  refine ⟨S,hS,?_⟩
  have hSp : 0 < S := by obtain ⟨k,hk⟩ := hS; omega
  let A := fun i => c i * S^n
  have cap (i) (hi : i ∈ I) : c i ≤ U := Finset.le_sup hi
  have positive (i) (hi : i ∈ I) : 0 < A i := by
    have hc := coeff_nonneg (n:=n) (by omega) i
    have hne := Polynomial.mem_support_iff.mp hi
    have hc' : 0 < c i := by dsimp [c]; omega
    exact Nat.mul_pos hc' (pow_pos hSp n)
  let L₀ := U*2^n*S^n+1
  have bound (i) (hi : i ∈ I) (L) (hL : L₀ ≤ L) : A i * 2^n < 2^L := by
    have hle := Nat.mul_le_mul_right (2^n*S^n) (cap i hi)
    have he : A i*2^n ≤ U*2^n*S^n := by dsimp [A]; simpa only [mul_assoc, Nat.mul_comm (S^n) (2^n)] using hle
    exact (show A i*2^n < L by dsimp [L₀] at hL; omega).trans (Nat.lt_two_pow_self)
  have eqval (i L : ℕ) :
      ((P^n).coeff i).toNat * (S*(2^L-1))^n = A i*(2^L-1)^n := by
    simp only [A,c,mul_pow,mul_assoc]
  have hcard : I.card = 6*n := support_card (by omega)
  let r := n/2
  by_cases even : n%2=0
  · have ne : 2*r=n := by dsimp [r]; omega
    have nh : (n+1)/2 = r := by dsimp [r]; omega
    have cong (i) (hi : i ∈ I) : (n:ℤ) ∣ evenOffset r (A i) - evenResidue r := by
      rw [← ne]
      apply evenOffset_residue r (A i) (positive i hi)
      intro j _
      rw [ne]
      have h := hweight (c i * n.choose j) (Nat.mul_le_mul (cap i hi) (Nat.choose_le_two_pow _ _))
      simpa only [A, mul_assoc, Nat.mul_comm (S^n) (n.choose j)] using h
    obtain ⟨z,hz⟩ := total_offset_dvd hcard cong
    refine ⟨z,L₀,?_⟩
    intro L hL
    have row (i) (hi : i ∈ I) :
        (binWeight (((P^n).coeff i).toNat*(S*(2^L-1))^n):ℤ) = (r:ℤ)*L + evenOffset r (A i) := by
      rw [eqval, ← ne]
      apply repPower_even r (A i) L (positive i hi)
      simpa only [ne] using bound i hi L hL
    calc
      _ = ∑ i ∈ I, ((r:ℤ)*L + evenOffset r (A i)) := Finset.sum_congr rfl row
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard, hz, nh]
        push_cast
        ring
  · have ne : 2*r+1=n := by dsimp [r]; omega
    have nh : (n+1)/2=r+1 := by dsimp [r]; omega
    refine ⟨0,L₀,?_⟩
    intro L hL
    have row (i) (hi : i ∈ I) :
        (binWeight (((P^n).coeff i).toNat*(S*(2^L-1))^n):ℤ) = ((r+1:ℕ):ℤ)*L := by
      rw [eqval, ← ne]
      exact_mod_cast repPower_odd r (A i) L (positive i hi) (by simpa only [ne] using bound i hi L hL)
    calc
      _ = ∑ _i ∈ I, ((r+1:ℕ):ℤ)*L := Finset.sum_congr rfl row
      _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard, nh]
        push_cast
        ring

end BinaryWeight358268


namespace BinaryWeight358268
open OMA.S_oeis_a358268 Polynomial

/-- Once the coefficient weight sum is affine with an offset divisible by
the exponent, choose the gap H so the signed digit block absorbs it exactly. -/
theorem build_from_affine {n S : ℕ} (hn : 3 ≤ n) (so : Odd S) (z : ℤ) (L₀ : ℕ)
    (formula : ∀ L ≥ L₀,
      (∑ i ∈ (P^n).support, (binWeight (((P^n).coeff i).toNat*(S*(2^L-1))^n) : ℤ)) =
        (n : ℤ)*(6*(((n+1)/2 : ℕ) : ℤ)*L+z)) :
    ∃ k : ℕ, 0 < k ∧ binWeight (k^n)=n*binWeight k := by
  classical
  let r := (n+1)/2
  let A := (P^n).support.sup (fun i => ((P^n).coeff i).toNat*S^n)
  let K := A+3*S+1
  let L := K+z.natAbs+L₀+1
  let h : ℤ := (6*(r : ℤ)-4)*L+z
  let H := h.toNat
  let W := S*(2^L-1)
  have sp : 0 < S := by obtain ⟨s,eq⟩ := so; omega
  have lp : 0 < L := by dsimp [L]; omega
  have kp : 0 < K := by dsimp [K]; omega
  have slope : n+1 ≤ 6*r-4 := by dsimp [r]; omega
  have iz : -(z.natAbs : ℤ) ≤ z := by omega
  have largel : (K : ℤ)+z.natAbs ≤ L := by dsimp [L]; push_cast; omega
  have slopeZ : (n : ℤ)+1 ≤ 6*(r : ℤ)-4 := by omega
  have minH : (n : ℤ)*L+K ≤ h := by
    have a := mul_le_mul_of_nonneg_right slopeZ (by positivity : 0 ≤ (L : ℤ))
    dsimp [h]; nlinarith
  have nonneg : 0 ≤ h := le_trans (by positivity) minH
  have castH : (H : ℤ)=h := Int.toNat_of_nonneg nonneg
  have exp : n*L+K ≤ H := by exact_mod_cast minH.trans_eq castH.symm
  have kl : K ≤ L := by dsimp [L]; omega
  have twok : K < 2^K := Nat.lt_two_pow_self
  have pos2 : 1 < 2^L := by exact one_lt_pow₀ (by decide) lp.ne'
  have wp : 0 < W := Nat.mul_pos sp (by omega)
  have growth : W ≤ S*2^L := Nat.mul_le_mul_left _ (Nat.sub_le ..)
  have Hsmall : L+K ≤ H := by
    have := Nat.le_mul_of_pos_left L (show 0 < n by omega)
    omega
  have cap : 3*W < 2^H := calc
    3*W ≤ 3*(S*2^L) := Nat.mul_le_mul_left 3 growth
    _ = (3*S)*2^L := by ring
    _ < 2^K*2^L := Nat.mul_lt_mul_of_pos_right (by dsimp [K] at twok ⊢; omega) (by positivity)
    _ = 2^(K+L) := (pow_add ..).symm
    _ ≤ 2^H := Nat.pow_le_pow_right (by decide) (by omega)
  have small (i : ℕ) (hi : i ∈ (P^n).support) :
      ((P^n).coeff i).toNat*W^n < 2^H := by
    let c := ((P^n).coeff i).toNat
    have cm : c*S^n ≤ A := Finset.le_sup (f:=fun i => ((P^n).coeff i).toNat*S^n) hi
    have ck : c*S^n < 2^K := by have ak : A ≤ K := by dsimp [K]; omega
                                omega
    calc
      c*W^n ≤ c*(S*2^L)^n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left growth _)
      _ = (c*S^n)*2^(L*n) := by rw [mul_pow, pow_mul]; ring
      _ < 2^K*2^(L*n) := Nat.mul_lt_mul_of_pos_right ck (by positivity)
      _ = 2^(K+L*n) := (pow_add ..).symm
      _ ≤ 2^H := Nat.pow_le_pow_right (by decide) (by rw [Nat.mul_comm L n]; omega)
  have sb : 3*S ≤ 2^L := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) kl
    have : 3*S ≤ K := by dsimp [K]; omega
    omega
  have repodd : Odd (2^L-1) := by
    obtain ⟨l,el⟩ : ∃ l,L=l+1 := ⟨L-1,by omega⟩
    rw [el,pow_succ]
    refine ⟨2^l-1,?_⟩
    have pl : 0 < 2^l := by positivity
    omega
  have weight := witness_weight (H:=H) (W:=W) (so.mul repodd) cap
    (repdigit_multiple sp (by omega : S ≤ 2^L))
    (by dsimp [W]; rw [←Nat.mul_assoc]; exact repdigit_multiple (by omega) sb)
  refine ⟨witness H W,witness_pos wp,?_⟩
  rw [weight,witness_power_weight (by omega) wp cap small]
  apply Int.ofNat_inj.mp
  push_cast
  have result := formula L (by dsimp [L]; omega)
  change (∑ i ∈ (P^n).support, (binWeight (((P^n).coeff i).toNat*W^n) : ℤ)) = _ at result ⊢
  rw [result,castH]
  dsimp [h,r]
  ring

end BinaryWeight358268

theorem OMA.solution : OMA.R_oeis_a358268_R1.H1 := by
  intro n hn
  obtain ⟨S, hS, z, L₀, formula⟩ := BinaryWeight358268.total_weight_affine hn
  exact BinaryWeight358268.build_from_affine hn hS z L₀ formula
