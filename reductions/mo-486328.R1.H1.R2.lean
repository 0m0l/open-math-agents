import OMAReductions.R_mo_486328_R1
import Mathlib

/-!
# Separating products of linearly scaled factorials
Credit: @connoranderson
-/

namespace OMA.R_mo_486328_R1_H1_R2

open Polynomial Finset Filter OMA.S_mo_486328
open scoped BigOperators

lemma impossible_zeros {P : ℚ[X]} (hp : P ≠ 0) (z : ℕ → ℚ)
    (hz : Function.Injective z) (h : ∀ i, eval (z i) P = 0) : False := by
  apply hp
  apply eq_zero_of_infinite_isRoot
  exact (Set.infinite_range_of_injective hz).mono (by rintro _ ⟨i,rfl⟩; exact h i)

/-- A root on one side whose entire integer orbit avoids the other side
obstructs a rational shift quotient. Cancel common roots before propagation. -/
theorem orbit_obstruction {F G : ℚ[X]} {x : ℚ} (hf : eval x F = 0)
    (hg : ∀ i : ℤ, eval (x + i) G ≠ 0) (d : ℕ) :
    ∀ P Q : ℚ[X], P ≠ 0 → Q ≠ 0 → P.natDegree ≤ d →
      taylor 1 P * Q * F ≠ taylor 1 Q * P * G := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro P Q hp hq hd he
    have sep (a : ℚ) (hp' : eval a P = 0) (hq' : eval a Q = 0) : False := by
      obtain ⟨U,hU⟩ := (dvd_iff_isRoot.mpr (show P.IsRoot a from hp'))
      obtain ⟨V,hV⟩ := (dvd_iff_isRoot.mpr (show Q.IsRoot a from hq'))
      have hu : U ≠ 0 := fun h => hp (by rw [hU,h,mul_zero])
      have hv : V ≠ 0 := fun h => hq (by rw [hV,h,mul_zero])
      have hb : X - C a ≠ (0 : ℚ[X]) := X_sub_C_ne_zero a
      have ht : taylor 1 (X-C a) ≠ 0 := (taylor_eq_zero _ _).not.mpr hb
      rw [hU,natDegree_mul hb hu,natDegree_X_sub_C] at hd
      apply ih U.natDegree (by omega) U V hu hv le_rfl
      apply mul_left_cancel₀ (mul_ne_zero ht hb)
      rw [hU,hV,taylor_mul,taylor_mul] at he
      calc
        _ = taylor 1 (X-C a) * taylor 1 U * ((X-C a)*V) * F := by ring
        _ = _ := he.trans (by ring)
    have e (z : ℚ) : eval (z+1) P * eval z Q * eval z F =
        eval (z+1) Q * eval z P * eval z G := by
      simpa only [eval_mul,taylor_eval] using congrArg (eval z) he
    have g : eval x G ≠ 0 := by simpa using hg 0
    have ex := e x
    rw [hf,mul_zero,eq_comm] at ex
    rcases mul_eq_zero.mp ((mul_eq_zero.mp ex).resolve_right g) with ha|ha
    · apply impossible_zeros hq (fun i => x+1+i) (by intro i j h; simpa using h)
      intro i
      induction i with
      | zero => simpa using ha
      | succ i hi =>
        let z : ℚ := x + 1 + i
        have ez := e z
        have hz : eval z Q = 0 := hi
        have gn : eval z G ≠ 0 := by
          have h := hg ((i : ℤ)+1)
          push_cast at h
          rwa [show z = x + (i+1) by dsimp [z];ring]
        rw [hz,mul_zero,zero_mul,eq_comm] at ez
        have r := (mul_eq_zero.mp ((mul_eq_zero.mp ez).resolve_right gn)).resolve_right
          (fun h => sep z h hz)
        simpa only [z,Nat.cast_succ,← add_assoc] using r
    · apply impossible_zeros hp (fun i => x-i) (by intro i j h; simpa using h)
      intro i
      induction i with
      | zero => simpa using ha
      | succ i hi =>
        let z : ℚ := x - (i+1 : ℕ)
        have h₀ : z+1 = x-i := by dsimp [z];push_cast;ring
        have ez := e z
        have gn : eval z G ≠ 0 := by
          simpa only [z,sub_eq_add_neg,Int.cast_neg,Int.cast_natCast] using hg (-((i+1 : ℕ) : ℤ))
        rw [h₀,hi,zero_mul,zero_mul,eq_comm] at ez
        exact (mul_eq_zero.mp ((mul_eq_zero.mp ez).resolve_right gn)).resolve_left
          (sep _ hi)

/-- Shift factors for positive slopes. Every slope a contributes a zero at
-1/a, and smaller slopes have no zero anywhere on that integer orbit. -/
theorem shift_factors :
    ∃ R : ℕ → ℚ[X], (∀ a, R a ≠ 0) ∧
      (∀ a n : ℕ, (((a*(n+1)).factorial : ℕ) : ℚ) =
        eval (n : ℚ) (R a) * (a*n).factorial) ∧
      (∀ a : ℕ, 0 < a → eval (-(1:ℚ) / a) (R a) = 0) ∧
      ∀ a b : ℕ, 0 < b → b < a → ∀ i : ℤ, eval (-(1:ℚ) / a + i) (R b) ≠ 0 := by
  let R (a : ℕ) : ℚ[X] := ∏ j ∈ range a, (C (a : ℚ)*X + C (1+(j:ℚ)))
  have shift (a n : ℕ) : (((a*(n+1)).factorial : ℕ) : ℚ) =
      eval (n : ℚ) (R a) * (a*n).factorial := by
    rw [Nat.mul_add a n,Nat.mul_one,← Nat.factorial_mul_ascFactorial,
      Nat.ascFactorial_eq_prod_range,Nat.cast_mul,mul_comm]
    congr 1
    dsimp only [R]
    rw [Nat.cast_prod,eval_prod]
    apply prod_congr rfl
    intro i _
    simp only [eval_add,eval_mul,eval_C,eval_X,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
    ring
  refine ⟨R,?_,shift,?_,?_⟩
  · intro a h
    have e := shift a 0
    simp [h] at e
    exact (Nat.factorial_pos a).ne' e
  · intro a ha
    dsimp only [R]
    rw [eval_prod]
    apply prod_eq_zero (mem_range.mpr ha)
    have ha' : (a:ℚ) ≠ 0 := by positivity
    simp only [eval_add,eval_mul,eval_C,eval_X,Nat.cast_zero]
    field_simp
    ring
  · intro a b hb hlt i
    dsimp only [R]
    rw [eval_prod]
    apply prod_ne_zero_iff.mpr
    intro j hj
    have hj' := mem_range.mp hj
    simp only [eval_add,eval_mul,eval_C,eval_X]
    have bp : 0 < (b:ℚ) := by positivity
    have ap : 0 < (a:ℚ) := by exact_mod_cast (show 0 < a by omega)
    have le : (j:ℚ)+1 ≤ b := by exact_mod_cast hj'
    have lo : 0 < (b:ℚ)/a := by positivity
    have hi : (b:ℚ)/a < 1 := (div_lt_one ap).mpr (by exact_mod_cast hlt)
    rw [mul_add,← mul_div_assoc,mul_neg_one,neg_div]
    by_cases h : 0 ≤ i
    · have e := mul_nonneg bp.le (show 0 ≤ (i:ℚ) by exact_mod_cast h)
      have : (0:ℚ) ≤ j := by positivity
      linarith
    · have e := mul_le_mul_of_nonneg_left (show (i:ℚ) ≤ -1 by
        exact_mod_cast (show i ≤ -1 by omega)) bp.le
      linarith

lemma largest_difference {R : ℕ → ℚ[X]} (hr : ∀ a, R a ≠ 0)
    (hz : ∀ a : ℕ, 0 < a → eval (-(1:ℚ) / a) (R a) = 0)
    (hn : ∀ a b : ℕ, 0 < b → b < a → ∀ i : ℤ, eval (-(1:ℚ) / a + i) (R b) ≠ 0)
    {s : Finset ℕ} (hs : ∀ a ∈ s, 0 < a)
    (u v : ℕ → ℕ) (a : ℕ) (ha : a ∈ s) (hu : v a < u a)
    (ht : ∀ b ∈ s, u b ≠ v b → b ≤ a)
    (P Q : ℚ[X]) (hp : P ≠ 0) (hq : Q ≠ 0) :
    taylor 1 P * Q * (∏ b ∈ s, R b ^ u b) ≠
      taylor 1 Q * P * (∏ b ∈ s, R b ^ v b) := by
  let D := ∏ b ∈ s, R b ^ min (u b) (v b)
  let F := ∏ b ∈ s, R b ^ (u b - v b)
  let G := ∏ b ∈ s, R b ^ (v b - u b)
  have d : D ≠ 0 := prod_ne_zero_iff.mpr (fun b _ => pow_ne_zero _ (hr b))
  have f : (∏ b ∈ s, R b ^ u b) = F*D := by
    dsimp only [F,D]
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun b _ => by rw [← pow_add,show u b - v b + min (u b) (v b) = u b by omega]
  have g : (∏ b ∈ s, R b ^ v b) = G*D := by
    dsimp only [G,D]
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun b _ => by rw [← pow_add,show v b - u b + min (u b) (v b) = v b by omega]
  have hF : eval (-(1:ℚ)/a) F = 0 := by
    dsimp only [F]
    rw [eval_prod]
    apply prod_eq_zero ha
    rw [eval_pow,hz _ (hs a ha),zero_pow (by omega : u a - v a ≠ 0)]
  have hG (i : ℤ) : eval (-(1:ℚ)/a + i) G ≠ 0 := by
    dsimp only [G]
    rw [eval_prod]
    apply prod_ne_zero_iff.mpr
    intro b hb
    rw [eval_pow]
    by_cases h : v b ≤ u b
    · rw [Nat.sub_eq_zero_of_le h,pow_zero]
      exact one_ne_zero
    · have hle := ht b hb (by omega)
      have hne : b ≠ a := by intro e; subst b; omega
      exact pow_ne_zero _ (hn a b (hs b hb) (by omega) i)
  intro h
  rw [f,g,← mul_assoc (taylor 1 P * Q),← mul_assoc (taylor 1 Q * P)] at h
  exact orbit_obstruction hF hG _ P Q hp hq le_rfl (mul_right_cancel₀ d h)

/-- Eliminate one summand using the adjacent equation. A nonzero coefficient
cannot disappear on any other term because of the pairwise shift test. -/
theorem shift_independence {I : Type} (s : Finset I) (f : I → ℕ → ℚ) (R : I → ℚ[X])
    (P : I → ℚ[X]) (hs : s.Nonempty) (hp : ∀ i ∈ s, P i ≠ 0)
    (hf : ∀ i ∈ s, ∀ n, f i n ≠ 0)
    (shift : ∀ i ∈ s, ∀ n : ℕ, f i (n+1) = eval (n:ℚ) (R i) * f i n)
    (sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ A B : ℚ[X], A ≠ 0 → B ≠ 0 →
      taylor 1 A * B * R i ≠ taylor 1 B * A * R j) :
    ¬ (∀ᶠ n : ℕ in atTop, ∑ i ∈ s, eval (n:ℚ) (P i) * f i n = 0) := by
  classical
  induction s using Finset.induction_on generalizing P with
  | empty => simp at hs
  | @insert a s ha ih =>
    intro he
    have h₀ := mem_insert_self a s
    have h₁ (i) (hi : i ∈ s) : i ∈ insert a s := mem_insert_of_mem hi
    obtain ⟨N,hN⟩ := eventually_atTop.1 he
    by_cases h : s.Nonempty
    · let Q (i) := taylor 1 (P i) * P a * R i - taylor 1 (P a) * P i * R a
      have hQ (i) (hi : i ∈ s) : Q i ≠ 0 := sub_ne_zero.mpr
        (sep i (h₁ i hi) a h₀ (by rintro rfl;contradiction) _ _ (hp _ (h₁ i hi)) (hp _ h₀))
      apply ih Q h hQ (fun i hi => hf i (h₁ i hi)) (fun i hi => shift i (h₁ i hi))
        (fun i hi j hj => sep i (h₁ i hi) j (h₁ j hj))
      apply eventually_atTop.2
      refine ⟨N,fun n hn => ?_⟩
      have e := hN n hn
      have e' := hN (n+1) (by omega)
      rw [sum_insert ha] at e e'
      calc
        _ = ∑ i ∈ s, (eval (n:ℚ) (P a) * (eval ((n+1:ℕ):ℚ) (P i) * f i (n+1)) -
              (eval ((n+1:ℕ):ℚ) (P a) * eval (n:ℚ) (R a)) * (eval (n:ℚ) (P i) * f i n)) := by
          refine sum_congr rfl fun i hi => ?_
          rw [shift i (h₁ i hi)]
          simp only [Q,eval_sub,eval_mul,taylor_eval,Nat.cast_succ]
          ring
        _ = 0 := by
          rw [sum_sub_distrib,← mul_sum,← mul_sum,
              (eq_neg_of_add_eq_zero_right e'),
              (eq_neg_of_add_eq_zero_right e),shift a h₀]
          ring
    · rw [not_nonempty_iff_eq_empty.mp h] at hN
      apply impossible_zeros (hp a h₀) (fun i => ((N+i:ℕ) : ℚ))
        (by intro i j hij; exact Nat.add_left_cancel (Nat.cast_injective hij))
      intro i
      have e := hN (N+i) (by omega)
      rw [sum_insert (notMem_empty _),sum_empty,add_zero] at e
      exact (mul_eq_zero.mp e).resolve_right (hf a h₀ _)

/-- Products of (a n)! for distinct exponent vectors and positive slopes
are independent over rational polynomials, even on any tail. -/
theorem affine_independence {I : Type} (s : Finset I) (A : Finset ℕ)
    (u : I → ℕ → ℕ) (P : I → ℚ[X]) (hs : s.Nonempty)
    (ha : ∀ a ∈ A, 0 < a) (hp : ∀ i ∈ s, P i ≠ 0)
    (hu : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∃ a ∈ A, u i a ≠ u j a) :
    ¬ (∀ᶠ n : ℕ in atTop, ∑ i ∈ s, eval (n:ℚ) (P i) *
        (∏ a ∈ A, ((a*n).factorial:ℚ) ^ u i a) = 0) := by
  obtain ⟨R,hr,hstep,hz,hn⟩ := shift_factors
  apply shift_independence s _ (fun i => ∏ a ∈ A, R a ^ u i a) P hs hp
  · intro i _ n
    exact prod_ne_zero_iff.mpr (fun a _ => pow_ne_zero _ (by
      exact_mod_cast (Nat.factorial_pos (a*n)).ne'))
  · intro i hi n
    rw [eval_prod,← prod_mul_distrib]
    refine prod_congr rfl fun a _ => ?_
    rw [hstep,mul_pow,eval_pow]
  · intro i hi j hj hij B D hb hd
    let T := A.filter (fun a => u i a ≠ u j a)
    have ht : T.Nonempty := by
      obtain ⟨a,h,h'⟩ := hu i hi j hj hij
      exact ⟨a,mem_filter.mpr ⟨h,h'⟩⟩
    let a := T.max' ht
    have hm : a ∈ T := max'_mem T ht
    obtain ⟨ha',hne⟩ := mem_filter.mp hm
    have hmax (b) (h : b ∈ A) (hdiff : u i b ≠ u j b) : b ≤ a :=
      T.le_max' b (mem_filter.mpr ⟨h,hdiff⟩)
    rcases lt_or_gt_of_ne hne with hl|hl
    · exact Ne.symm (largest_difference hr hz hn ha (u j) (u i) a ha' hl
        (fun b h e => hmax b h (Ne.symm e)) D B hd hb)
    · exact largest_difference hr hz hn ha (u i) (u j) a ha' hl hmax B D hb hd

section Growth

lemma product_estimate {x y a b n : ℕ}
    (hx : x ≤ (a*n).factorial) (hy : y ≤ (b*n).factorial) :
    x*y ≤ ((a+b)*n).factorial := by
  rw [add_mul]
  exact (Nat.mul_le_mul hx hy).trans (Nat.le_of_dvd (Nat.factorial_pos _)
    (Nat.factorial_mul_factorial_dvd_factorial_add _ _))

lemma add_estimate {x y : ℤ} {a b n : ℕ} (hn : 1 ≤ n)
    (hx : x.natAbs ≤ (a*n).factorial) (hy : y.natAbs ≤ (b*n).factorial) :
    (x+y).natAbs ≤ ((a+b+2)*n).factorial := by
  have h₁ := Nat.factorial_le (show a*n ≤ (a+b)*n by rw [add_mul];omega)
  have h₂ := Nat.factorial_le (show b*n ≤ (a+b)*n by rw [add_mul];omega)
  have h₃ : 2 ≤ (2*n).factorial := (show 2 ≤ 2*n by omega).trans (Nat.self_le_factorial _)
  exact (Int.natAbs_add_le _ _).trans (le_trans (show x.natAbs+y.natAbs ≤
    ((a+b)*n).factorial * 2 by omega) (product_estimate le_rfl h₃))

lemma power_estimate {x a n : ℕ} (hx : x ≤ (a*n).factorial) (j : ℕ) :
    x^j ≤ ((j*a)*n).factorial := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,add_mul,one_mul]
    exact product_estimate ih hx

lemma polynomial_bound (P : ℤ[X]) :
    ∃ a : ℕ, ∀ n : ℕ, 1 ≤ n → (eval (n:ℤ) P).natAbs ≤ (a*n).factorial := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
    obtain ⟨a,ha⟩ := hp
    obtain ⟨b,hb⟩ := hq
    exact ⟨a+b+2,fun n hn => by rw [eval_add];exact add_estimate hn (ha n hn) (hb n hn)⟩
  | monomial j c =>
    refine ⟨c.natAbs+j*1,fun n hn => ?_⟩
    rw [eval_monomial,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
    exact product_estimate ((Nat.le_mul_of_pos_right _ hn).trans (Nat.self_le_factorial _))
      (power_estimate (by rw [one_mul];exact Nat.self_le_factorial n) j)

lemma factorial_word_bound (A : Finset ℕ) (v : ℕ → ℕ) (n : ℕ) :
    (∏ a ∈ A, ((a*n).factorial : ℤ) ^ v a).natAbs ≤
      ((∑ a ∈ A, v a*a)*n).factorial := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a s h ih =>
    rw [prod_insert h,sum_insert h,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
    exact product_estimate (power_estimate le_rfl (v a)) ih

lemma affine_bound {I : Type} (s : Finset I) (A : Finset ℕ) (u : I → ℕ → ℕ)
    (P : I → ℤ[X]) :
    ∃ k : ℕ, ∀ n : ℕ, 1 ≤ n →
      (∑ i ∈ s, eval (n:ℤ) (P i) * ∏ a ∈ A, ((a*n).factorial:ℤ) ^ u i a).natAbs ≤
        (k*n).factorial := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨b,hb⟩ := ih
    obtain ⟨a,ha⟩ := polynomial_bound (P i)
    refine ⟨a+(∑ j ∈ A, u i j*j)+b+2,fun n hn => ?_⟩
    rw [sum_insert hi]
    exact add_estimate hn (by rw [Int.natAbs_mul]; exact product_estimate (ha n hn) (factorial_word_bound A (u i) n))
      (hb n hn)
end Growth

/-- Even divisibility by (n²)! on a tail is impossible for a nonempty
sum of distinct linear-factorial words with nonzero polynomial coefficients. -/
theorem affine_residue {I : Type} (s : Finset I) (A : Finset ℕ)
    (u : I → ℕ → ℕ) (P : I → ℤ[X]) (hs : s.Nonempty)
    (ha : ∀ a ∈ A, 0 < a) (hp : ∀ i ∈ s, P i ≠ 0)
    (hu : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∃ a ∈ A, u i a ≠ u j a) :
    ¬ (∀ᶠ n : ℕ in atTop, ((n^2).factorial:ℤ) ∣
        ∑ i ∈ s, eval (n:ℤ) (P i) * ∏ a ∈ A, ((a*n).factorial:ℤ) ^ u i a) := by
  intro hd
  let φ := Int.castRingHom ℚ
  have hinj : Function.Injective (Polynomial.map φ) := Polynomial.map_injective φ Int.cast_injective
  have hP (i) (hi : i ∈ s) : (P i).map φ ≠ 0 := fun h =>
    hp i hi (hinj (h.trans (Polynomial.map_zero φ).symm))
  apply affine_independence s A u (fun i => (P i).map φ) hs ha hP hu
  obtain ⟨k,hk⟩ := affine_bound s A u P
  filter_upwards [hd,eventually_ge_atTop (k+2)] with n h hn
  have h₁ := hk n (by omega)
  have h₂ : (k*n).factorial < (n^2).factorial := by
    apply lt_of_le_of_lt (Nat.factorial_le (show k*n ≤ (k+1)*n by gcongr;omega))
    exact (Nat.factorial_lt (Nat.mul_pos (by omega) (by omega))).mpr
      (by rw [sq]; exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega))
  have e := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h (by
    rw [Int.natAbs_natCast]; exact h₁.trans_lt h₂)
  have he (i) : eval (n:ℚ) ((P i).map φ) = ((eval (n:ℤ) (P i) : ℤ) : ℚ) := by
    rw [eval_map,← map_natCast φ n,eval₂_at_apply]; rfl
  simp only [he]
  exact_mod_cast e

/-- There is no purely affine term in a relation of distinct mixed words,
because the other terms are divisible by (n²)! for large n. -/
theorem no_affine_part {I : Type} (s : Finset I) (A B : Finset ℕ)
    (u v : I → ℕ → ℕ) (P : I → ℤ[X]) (g : ℕ → ℕ → ℕ)
    (_hs : s.Nonempty) (ha : ∀ a ∈ A, 0 < a) (hp : ∀ i ∈ s, P i ≠ 0)
    (hg : ∀ b ∈ B, ∀ᶠ n : ℕ in atTop, n^2 ≤ g b n)
    (sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      (∃ a ∈ A, u i a ≠ u j a) ∨ (∃ b ∈ B, v i b ≠ v j b))
    (he : ∀ᶠ n : ℕ in atTop, (∑ i ∈ s, (eval (n:ℤ) (P i) * ∏ a ∈ A, ((a*n).factorial:ℤ) ^ u i a) *
          ∏ b ∈ B, ((g b n).factorial:ℤ) ^ v i b) = 0) :
    ∀ i ∈ s, ∃ b ∈ B, 0 < v i b := by
  classical
  let pure (i) := ∀ b ∈ B, v i b = 0
  let T := s.filter pure
  intro i hi
  by_contra! h
  have ht : T.Nonempty := ⟨i,mem_filter.mpr ⟨hi,fun b hb => Nat.eq_zero_of_le_zero (h b hb)⟩⟩
  have diff (j) (hj : j ∈ T) (l) (hl : l ∈ T) (hne : j ≠ l) :
      ∃ a ∈ A, u j a ≠ u l a := by
    obtain ⟨hj',hz⟩ := mem_filter.mp hj
    obtain ⟨hl',hw⟩ := mem_filter.mp hl
    rcases sep j hj' l hl' hne with ha'|⟨b,hb,h'⟩
    · exact ha'
    · exact (h' ((hz b hb).trans (hw b hb).symm)).elim
  apply affine_residue T A u P ht ha (fun j hj => hp j (mem_filter.mp hj).1) diff
  have hG : ∀ᶠ n : ℕ in atTop, ∀ b ∈ B, n^2 ≤ g b n := (eventually_all_finset B).mpr hg
  filter_upwards [he,hG] with n he' hg'
  let f (j : I) := eval (n:ℤ) (P j) * ∏ a ∈ A, ((a*n).factorial:ℤ) ^ u j a
  let r (j : I) := ∏ b ∈ B, ((g b n).factorial:ℤ) ^ v j b
  have e : (∑ j ∈ T, f j) + (∑ j ∈ s with ¬ pure j, f j * r j) = 0 := by
    have h₁ : ∑ j ∈ T, f j = ∑ j ∈ s with pure j, f j * r j := by
      refine sum_congr rfl fun j hj => ?_
      have hr : r j = 1 := prod_eq_one (fun b hb => by
        rw [(mem_filter.mp hj).2 b hb,pow_zero])
      rw [hr,mul_one]
    rw [h₁,sum_filter_add_sum_filter_not]
    exact he'
  change ((n^2).factorial:ℤ) ∣ ∑ j ∈ T, f j
  rw [eq_neg_of_add_eq_zero_left e,dvd_neg]
  refine dvd_sum fun j hj => dvd_mul_of_dvd_right ?_ _
  have hm : ¬ (∀ b ∈ B, v j b = 0) := (mem_filter.mp hj).2
  push Not at hm
  obtain ⟨b,hb,hv⟩ := hm
  exact (Nat.cast_dvd_cast (α := ℤ) (Nat.factorial_dvd_factorial (hg' b hb))).trans
    ((dvd_pow_self _ hv).trans (dvd_prod_of_mem (fun t => ((g t n).factorial:ℤ) ^ v j t) hb))

/-- After removing the lowest exponent in each high column, a relation would
require a genuinely high factor in every row and a zero in every column. -/
theorem primitive_relation {I : Type} (s : Finset I) (A B : Finset ℕ)
    (u v : I → ℕ → ℕ) (P : I → ℤ[X]) (g : ℕ → ℕ → ℕ)
    (hs : s.Nonempty) (ha : ∀ a ∈ A, 0 < a) (hp : ∀ i ∈ s, P i ≠ 0)
    (hg : ∀ b ∈ B, ∀ᶠ n : ℕ in atTop, n^2 ≤ g b n)
    (sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      (∃ a ∈ A, u i a ≠ u j a) ∨ (∃ b ∈ B, v i b ≠ v j b))
    (he : ∀ n : ℕ, (∑ i ∈ s, (eval (n:ℤ) (P i) * ∏ a ∈ A, ((a*n).factorial:ℤ) ^ u i a) *
          ∏ b ∈ B, ((g b n).factorial:ℤ) ^ v i b) = 0) :
    ∃ w : I → ℕ → ℕ,
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j →
        (∃ a ∈ A, u i a ≠ u j a) ∨ (∃ b ∈ B, w i b ≠ w j b)) ∧
      (∀ i ∈ s, ∃ b ∈ B, 0 < w i b) ∧ (∀ b ∈ B, ∃ i ∈ s, w i b = 0) ∧
      ∀ n : ℕ, (∑ i ∈ s, (eval (n:ℤ) (P i) * ∏ a ∈ A, ((a*n).factorial:ℤ) ^ u i a) *
          ∏ b ∈ B, ((g b n).factorial:ℤ) ^ w i b) = 0 := by
  classical
  choose j hj hmin using (fun b : ℕ => exists_min_image s (fun i => v i b) hs)
  let w (i : I) (b : ℕ) := v i b - v (j b) b
  have diff : ∀ i ∈ s, ∀ l ∈ s, i ≠ l →
      (∃ a ∈ A, u i a ≠ u l a) ∨ (∃ b ∈ B, w i b ≠ w l b) := by
    intro i hi l hl hne
    rcases sep i hi l hl hne with h|⟨b,hb,h⟩
    · exact Or.inl h
    · have hi' := hmin b i hi
      have hl' := hmin b l hl
      exact Or.inr ⟨b,hb,by dsimp [w];omega⟩
  have eqn (n : ℕ) : (∑ i ∈ s, (eval (n:ℤ) (P i) * ∏ a ∈ A, ((a*n).factorial:ℤ) ^ u i a) *
          ∏ b ∈ B, ((g b n).factorial:ℤ) ^ w i b) = 0 := by
    let C₀ := ∏ b ∈ B, ((g b n).factorial:ℤ) ^ v (j b) b
    have hc : C₀ ≠ 0 := prod_ne_zero_iff.mpr (fun b _ =>
      pow_ne_zero _ (by exact_mod_cast (Nat.factorial_pos (g b n)).ne'))
    apply mul_right_cancel₀ hc
    rw [zero_mul,sum_mul]
    refine Eq.trans ?_ (he n)
    refine sum_congr rfl fun i hi => ?_
    rw [mul_assoc]
    congr 1
    dsimp only [C₀]
    rw [← prod_mul_distrib]
    exact prod_congr rfl (fun b _ => by
      rw [← pow_add,show w i b + v (j b) b = v i b from Nat.sub_add_cancel (hmin b i hi)])
  exact ⟨w,diff,no_affine_part s A B u w P g hs ha hp hg diff (Eventually.of_forall eqn),
    fun b _ => ⟨j b,hj b,Nat.sub_self _⟩,eqn⟩
-- The next two abbreviations of the normalizer use the definitions from
-- @deetilya's parent reduction. The slope and high indices can be arbitrary
-- natural labels, and polynomial coefficients may have either sign.

/-- Group the expanded difference by its factorial exponent vectors. -/
def H1 : Prop :=
  let L := List ℕ
  let T := ℕ × L
  let P := List T
  let e : L → ℕ := List.rec (motive := fun _ => ℕ) 0 fun i _ n => Nat.pair i n + 1
  let f : P → ℕ := List.rec (motive := fun _ => ℕ) 0 fun t _ n => Nat.pair (Nat.pair t.1 (e t.2)) n + 1
  let i (x : ℕ) : L → L := List.rec (motive := fun _ => L) [x] fun y l r =>
    if x ≤ y then x::y::l else y::r
  let j (x : T) (p : P) := @ite P (x.1 = 0) (Nat.decEq x.1 0) p
    (@List.rec T (fun _ => P) [x] (fun y l r =>
      @ite P (e x.2 = e y.2) (Nat.decEq _ _) ((x.1+y.1,y.2)::l)
        (@ite P (e x.2 ≤ e y.2) (Nat.decLe _ _) (x::y::l) (y::r))) p)
  let a (p q : P) := p.foldl (flip j) q
  let m (p q : P) := p.foldl (fun l x =>
    a l (q.foldl (fun r y => j (x.1*y.1,x.2.foldl (flip i) y.2) r) [])) []
  let F (p : P) :=
    let c := (p.filter fun x => x.2.isEmpty).foldl (fun n x => n+x.1) 0
    let r := p.filter fun x => !x.2.isEmpty
    List.casesOn (motive := fun _ => P) r [(c.factorial,[])] fun _ _ =>
      Nat.rec [(1,[2*f r+1])] (fun k => m (j (k+1,[]) r)) c
  let N : Term → P := Term.rec [] [(1,[])] (fun x => [(1,[2*x])])
    (fun _ _ => a) (fun _ _ => m) fun _ => F
  let V : Term → Prop := Term.rec True True (·=0) (fun _ _ => And) (fun _ _ => And) fun _ => id
  ∀ x y, V x → V y → N x ≠ N y →
  ∃(s A B : Finset ℕ) (u v : ℕ → ℕ → ℕ) (p : ℕ → ℤ[X]) (t : ℕ → Term),
    let g b n := (t b).eval (fun _ => n)
    s.Nonempty ∧ (∀ a ∈ A, 0 < a) ∧ (∀ k ∈ s, p k ≠ 0) ∧
    (∀ b ∈ B, V (t b) ∧ (∀ c, (c,[]) ∉ N (t b)) ∧ ∀ᶠ n in atTop, n^2 ≤ g b n) ∧
    Set.InjOn (N ∘ t) ↑B ∧
    (∀ k ∈ s, ∀ l ∈ s, k ≠ l →
      (∃ a ∈ A, u k a ≠ u l a) ∨ ∃ b ∈ B, v k b ≠ v l b) ∧
    ∀ n : ℕ, (∑ k ∈ s, (eval (n:ℤ) (p k) * ∏ a ∈ A, ((a*n).factorial:ℤ)^u k a) *
      ∏ b ∈ B, ((g b n).factorial:ℤ)^v k b) =
      (x.eval (fun _ => n):ℤ) - y.eval (fun _ => n)

/-- Exclude primitive relations in which every row has a high factor. -/
def H2 : Prop :=
  let L := List ℕ
  let T := ℕ × L
  let P := List T
  let e : L → ℕ := List.rec (motive := fun _ => ℕ) 0 fun i _ n => Nat.pair i n + 1
  let f : P → ℕ := List.rec (motive := fun _ => ℕ) 0 fun t _ n => Nat.pair (Nat.pair t.1 (e t.2)) n + 1
  let i (x : ℕ) : L → L := List.rec (motive := fun _ => L) [x] fun y l r =>
    if x ≤ y then x::y::l else y::r
  let j (x : T) (p : P) := @ite P (x.1 = 0) (Nat.decEq x.1 0) p
    (@List.rec T (fun _ => P) [x] (fun y l r =>
      @ite P (e x.2 = e y.2) (Nat.decEq _ _) ((x.1+y.1,y.2)::l)
        (@ite P (e x.2 ≤ e y.2) (Nat.decLe _ _) (x::y::l) (y::r))) p)
  let a (p q : P) := p.foldl (flip j) q
  let m (p q : P) := p.foldl (fun l x =>
    a l (q.foldl (fun r y => j (x.1*y.1,x.2.foldl (flip i) y.2) r) [])) []
  let F (p : P) :=
    let c := (p.filter fun x => x.2.isEmpty).foldl (fun n x => n+x.1) 0
    let r := p.filter fun x => !x.2.isEmpty
    List.casesOn (motive := fun _ => P) r [(c.factorial,[])] fun _ _ =>
      Nat.rec [(1,[2*f r+1])] (fun k => m (j (k+1,[]) r)) c
  let N : Term → P := Term.rec [] [(1,[])] (fun x => [(1,[2*x])])
    (fun _ _ => a) (fun _ _ => m) fun _ => F
  let V : Term → Prop := Term.rec True True (·=0) (fun _ _ => And) (fun _ _ => And) fun _ => id
  ¬ ∃(s A B : Finset ℕ) (u v : ℕ → ℕ → ℕ) (p : ℕ → ℤ[X]) (t : ℕ → Term),
    let g b n := (t b).eval (fun _ => n)
    s.Nonempty ∧ (∀ a ∈ A, 0 < a) ∧ (∀ k ∈ s, p k ≠ 0) ∧
    (∀ b ∈ B, V (t b) ∧ (∀ c, (c,[]) ∉ N (t b)) ∧ ∀ᶠ n in atTop, n^2 ≤ g b n) ∧
    Set.InjOn (N ∘ t) ↑B ∧
    (∀ k ∈ s, ∀ l ∈ s, k ≠ l →
      (∃ a ∈ A, u k a ≠ u l a) ∨ ∃ b ∈ B, v k b ≠ v l b) ∧
    (∀ k ∈ s, ∃ b ∈ B, 0 < v k b) ∧ (∀ b ∈ B, ∃ k ∈ s, v k b = 0) ∧
    ∀ n : ℕ, (∑ k ∈ s, (eval (n:ℤ) (p k) * ∏ a ∈ A, ((a*n).factorial:ℤ)^u k a) *
      ∏ b ∈ B, ((g b n).factorial:ℤ)^v k b) = 0

theorem main : H1 → H2 → OMA.R_mo_486328_R1.H1 := by
  intro expand exclude x y hx hy he
  by_contra hne
  obtain ⟨s,A,B,u,v,p,t,hs,ha,hp,ht,hi,hd,heq⟩ := expand x y hx hy hne
  let g (b n : ℕ) := (t b).eval (fun _ => n)
  obtain ⟨w,hw,hr,hc,hz⟩ := primitive_relation s A B u v p g hs ha hp
    (fun b hb => (ht b hb).2.2) hd (fun n => by
      have eqn := heq n
      rw [he n,sub_self] at eqn
      exact eqn)
  exact exclude ⟨s,A,B,u,w,p,t,hs,ha,hp,ht,hi,hw,hr,hc,hz⟩

end OMA.R_mo_486328_R1_H1_R2
