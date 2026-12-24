import OMAReductions.R_Erdos647_erdos_647_R1_H2_R5
import Mathlib

/-! A uniform version of the subpolynomial divisor bound, using
integer powers throughout. Put t = floor(r/3)+1 and bound τ(m) at
the slightly higher power 3t. The prime factors are split at 2^t
and 2^(2t). Small and medium primes contribute a bounded overhead.
At the large primes, each binary layer contributes at most the
primorial at its endpoint. The spare exponent 3t-r absorbs the
overhead when the upper bound on m is at least 2^(2^(r+4)). -/
namespace BinaryHorizon647
open Finset ArithmeticFunction.sigma

/-! Local inequalities for a prime with exponent a. -/

private theorem cube (v : ℕ) : v^3 ≤ 4*2^v := by
  by_cases small : v<4
  · interval_cases v <;> norm_num
  have ge : 4 ≤ v := by omega
  clear small
  induction v, ge using Nat.le_induction with
  | base => norm_num
  | succ j jl ih =>
    have h := Nat.pow_le_pow_left (show 4*(j+1) ≤ 5*j by omega) 3
    rw [mul_pow, mul_pow] at h
    norm_num only [Nat.reducePow] at h
    rw [pow_succ 2]
    omega

private theorem cube_succ (j : ℕ) : (j+1)^3 ≤ 8*2^j := by
  have h := cube (j+1)
  rw [pow_succ 2] at h
  omega

private theorem twice (t : ℕ) (tp : 0 < t) : 2*t ≤ 2^t := by
  have h := Nat.lt_two_pow_self (n := t-1)
  rw [show t=t-1+1 by omega, pow_succ]
  omega

private theorem uniform (t a p : ℕ) (tp : 0 < t) (pp : 2 ≤ p) :
    (a+1)^(3*t) ≤ 2^(3*t^2)*p^a := by
  let j := a/t
  have part := Nat.mod_lt a tp
  have eq := Nat.mod_add_div a t
  have le : a+1 ≤ t*(j+1) := by rw [Nat.mul_add, Nat.mul_one]; dsimp [j]; omega
  have remain : j*t ≤ a := Nat.div_mul_le_self ..
  calc
    _ ≤ (t*(j+1))^(3*t) := Nat.pow_le_pow_left le _
    _ = (t^3*(j+1)^3)^t := by rw [pow_mul, mul_pow]
    _ ≤ (t^3*(8*2^j))^t := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (cube_succ j)) _
    _ = (2*t)^(3*t)*2^(j*t) := by rw [show t^3*(8*2^j)=(2*t)^3*2^j by ring, mul_pow, ←pow_mul, ←pow_mul]
    _ ≤ (2^t)^(3*t)*p^a := Nat.mul_le_mul (Nat.pow_le_pow_left (twice t tp) _)
      ((Nat.pow_le_pow_right (by decide) remain).trans (Nat.pow_le_pow_left pp a))
    _ = _ := by rw [←pow_mul, show t*(3*t)=3*t^2 by ring]

private theorem local_cube {a : ℕ} (ap : 0 < a) : (a+1)^3 ≤ 8*2^(2*(a-1)) := by
  by_cases eq : a=1
  · subst a; decide
  exact (cube_succ a).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))

private theorem high (t a p : ℕ) (ap : 0 < a) (pp : 2^(2*t) ≤ p) :
    (a+1)^(3*t) ≤ 2^(3*t)*p^(a-1) := by
  calc
    _ = ((a+1)^3)^t := pow_mul ..
    _ ≤ (8*2^(2*(a-1)))^t := Nat.pow_le_pow_left (local_cube ap) _
    _ = 2^(3*t)*(2^(2*t))^(a-1) := by
      rw [mul_pow, show (8 : ℕ)=2^3 by decide, ←pow_mul, ←pow_mul, ←pow_mul, show 2*(a-1)*t=2*t*(a-1) by ring]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left pp _)

private theorem medium (t a p : ℕ) (hi : 2^t ≤ p) : (a+1)^(3*t) ≤ 2^(3*t)*p^a := by
  have h := Nat.pow_le_pow_left (cube_succ a) t
  rw [←pow_mul, mul_pow, show (8 : ℕ)=2^3 by decide, ←pow_mul, ←pow_mul, Nat.mul_comm a t, pow_mul 2 t a] at h
  exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hi a))

private theorem medium2 (t a p : ℕ) (ap : 0 < a) (hi : 2^t ≤ p) :
    (a+1)^(3*t) ≤ 2^(4*t)*p^(a-1) := by
  have h := Nat.pow_le_pow_left (cube_succ a) t
  rw [←pow_mul, mul_pow, show (8 : ℕ)=2^3 by decide, ←pow_mul, ←pow_mul, Nat.mul_comm a t, pow_mul 2 t a] at h
  rw [show (2^t)^a=(2^t)*(2^t)^(a-1) by rw [←pow_succ', Nat.sub_add_cancel ap],
      ←mul_assoc, ←pow_add, show 3*t+t=4*t by omega] at h
  exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hi _))

/-! The product of the dyadic layers is bounded using primorials. -/

private def layer (p j : ℕ) := if p < 2^(j+1) then p else 1

private def layers (p r : ℕ) := ∏j∈range r, layer p j

private theorem positive {p : ℕ} (hp : 0 < p) (r : ℕ) : 0 < layers p r :=
  prod_pos (fun j _ => by unfold layer; split_ifs <;> omega)

private theorem price {t p : ℕ} (high : 2^t ≤ p) (r : ℕ) : (2^r)^t ≤ p^t*layers p r := by
  have hp : 0 < p := lt_of_lt_of_le (by positivity) high
  induction r with
  | zero => simpa [layers] using (show 1 ≤ p^t from pow_pos hp t)
  | succ r ih =>
    by_cases sm : p < 2^(r+1)
    · have := Nat.mul_le_mul ih high
      rw [pow_succ 2, mul_pow]
      rw [layers, prod_range_succ, show layer p r=p by simp [layer, sm], ←mul_assoc]
      exact this
    · exact (Nat.pow_le_pow_left (by omega) t).trans (Nat.le_mul_of_pos_right _ (positive hp _))

private theorem last_layer (S : Finset ℕ) (pr : ∀p∈S, p.Prime) (j : ℕ) :
    (∏p∈S, layer p j) ≤ primorial (2^(j+1)) := by
  let x := 2^(j+1)
  have sub : S.filter (fun p => p < x) ⊆ (range (x+1)).filter Nat.Prime := by
    intro p pm
    obtain ⟨mem, lt⟩ := mem_filter.mp pm
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), pr p mem⟩
  have dv : (∏p∈S, layer p j) ∣ primorial x := by
    unfold layer
    rw [←prod_filter]
    exact prod_dvd_prod_of_subset _ _ _ sub
  exact Nat.le_of_dvd (primorial_pos _) dv

private theorem layer_bound (S : Finset ℕ) (pr : ∀p∈S, p.Prime) (j : ℕ) :
    (∏p∈S, layer p j) ≤ 4^(2^(j+1)) :=
  (last_layer S pr j).trans (primorial_le_four_pow _)

private theorem all_layers (S : Finset ℕ) (pr : ∀p∈S, p.Prime) (r : ℕ) :
    (∏p∈S, layers p r) ≤ 2^(4*2^r) := by
  induction r with
  | zero => simp [layers]
  | succ r ih =>
    have eq (p : ℕ) : layers p (r+1)=layers p r*layer p r := prod_range_succ ..
    simp_rw [eq]
    rw [prod_mul_distrib]
    have le := Nat.mul_le_mul ih (layer_bound S pr r)
    rw [show (4 : ℕ)^(2^(r+1))=2^(2*2^(r+1)) by rw [pow_mul]; rfl, ←pow_add,
      show 4*2^r+2*2^(r+1)=4*2^(r+1) by rw [pow_succ]; omega] at le
    exact le

private def fee (t p : ℕ) := if p < 2^t then 6*t^3 else if p < 2^(2*t) then 4*t^2 else 0

private theorem factor (t a p : ℕ) (tp : 0 < t) (ap : 0 < a) (pp : 2 ≤ p) :
    (a+1)^(3*t*(2*t)) ≤ (p^a)^(2*t)*2^fee t p*layers p (3*t) := by
  by_cases sm : p < 2^t
  · have h := Nat.pow_le_pow_left (uniform t a p tp pp) (2*t)
    rw [←pow_mul, mul_pow, ←pow_mul 2, show (3*t^2)*(2*t)=6*t^3 by ring, mul_comm (2^(6*t^3))] at h
    rw [fee, if_pos sm]
    exact h.trans (Nat.le_mul_of_pos_right _ (positive (by omega) _))
  by_cases large : 2^(2*t) ≤ p
  · rw [fee, if_neg sm, if_neg (not_lt.mpr large), pow_zero, mul_one]
    have h := Nat.pow_le_pow_left (high t a p ap large) (2*t)
    rw [←pow_mul, mul_pow] at h
    have bound := h.trans (Nat.mul_le_mul_right _ (price large (3*t)))
    rw [mul_right_comm (p^(2*t)), ←mul_pow, ←pow_succ', Nat.sub_add_cancel ap] at bound
    exact bound
  rw [fee, if_neg sm, if_pos (by omega)]
  have hi : 2^t ≤ p := by omega
  have u := Nat.pow_le_pow_left (medium t a p hi) t
  rw [mul_pow] at u
  have v := u.trans (Nat.mul_le_mul_right _ (price hi (3*t)))
  have w := Nat.pow_le_pow_left (medium2 t a p ap hi) t
  rw [mul_pow, ←pow_mul 2, show 4*t*t=4*t^2 by ring] at w
  have eq : p^t*(p^(a-1))^t=(p^a)^t := by rw [←mul_pow, ←pow_succ', Nat.sub_add_cancel ap]
  calc
    _ = ((a+1)^(3*t))^t*((a+1)^(3*t))^t := by rw [pow_mul, show 2*t=t+t by omega, pow_add]
    _ ≤ (p^t*layers p (3*t)*(p^a)^t)*(2^(4*t^2)*(p^(a-1))^t) := Nat.mul_le_mul v w
    _ = (p^t*(p^(a-1))^t)*(p^a)^t*2^(4*t^2)*layers p (3*t) := by ring
    _ = _ := by rw [eq, ←pow_add, show t+t=2*t by omega]

/-! Count the primes that incur each extra cost. The wheel is only used at the three small parameters 5, 6 and 7. -/

private def count (S : Finset ℕ) (t : ℕ) := (S.filter (fun p => p < 2^t)).card

private theorem half (S : Finset ℕ) (pr : ∀p∈S, p.Prime) (t : ℕ) (tp : 0 < t) :
    2*count S t ≤ 2^t := by
  let b := 2^(t-1)
  have pow : 2^t=2*b := by rw [show t=(t-1)+1 by omega, pow_succ']
  let f (p : ℕ) := if p=2 then 0 else p/2
  have le : count S t ≤ (range b).card := by
    apply card_le_card_of_injOn f
    · intro p pm
      obtain ⟨_, pl⟩ := mem_filter.mp pm
      apply mem_range.mpr
      unfold f
      split_ifs <;> omega
    · intro p pm q qm eq
      have pp := pr p (mem_filter.mp pm).1
      have qp := pr q (mem_filter.mp qm).1
      have hp := pp.two_le
      have hq := qp.two_le
      have h := pp.eq_two_or_odd
      have g := qp.eq_two_or_odd
      unfold f at eq
      split_ifs at eq <;> omega
  rw [card_range] at le
  omega

private def pc (t : ℕ) := ((range (2^t)).filter Nat.Prime).card

private def middle (S : Finset ℕ) (t : ℕ) := S.filter (fun p => 2^t ≤ p ∧ p < 2^(2*t))

private def total (S : Finset ℕ) (t : ℕ) := 6*t^3*count S t+4*t^2*(middle S t).card

private theorem fee_sum (S : Finset ℕ) (t : ℕ) : (∑p∈S, fee t p)=total S t := by
  unfold total count middle
  have e (p) : fee t p=(if p < 2^t then 6*t^3 else 0)+(if 2^t ≤ p ∧ p < 2^(2*t) then 4*t^2 else 0) := by
    unfold fee; split_ifs <;> omega
  simp_rw [e]
  rw [sum_add_distrib, ←sum_filter, ←sum_filter, sum_const, sum_const]
  simp [mul_comm]

private def units := (range 210).filter (fun i => i%2≠0 ∧ i%3≠0 ∧ i%5≠0 ∧ i%7≠0)

set_option maxRecDepth 20000 in
private theorem num_units : units.card=48 := by decide +kernel

private theorem wheel (S : Finset ℕ) (pr : ∀p∈S, p.Prime) (t b : ℕ) (low : 7 < 2^t) (upper : 2^(2*t) ≤ 210*b) :
    (middle S t).card ≤ b*48 := by
  have le : (middle S t).card ≤ (range b ×ˢ units).card := by
    apply card_le_card_of_injOn (fun i => (i/210, i%210))
    · intro p pm
      obtain ⟨mem, sm, hi⟩ := mem_filter.mp pm
      have pp := pr p mem
      have nd (q : ℕ) (q2 : 2 ≤ q) (qt : q ≤ 7) (dv : q∣210) : (p%210)%q≠0 := by
        rw [Nat.mod_mod_of_dvd _ dv]
        intro eq
        have := (Nat.dvd_prime pp).mp (Nat.dvd_of_mod_eq_zero eq)
        omega
      apply mem_product.mpr
      exact ⟨mem_range.mpr (by dsimp; omega), mem_filter.mpr ⟨mem_range.mpr (by dsimp; omega),
        nd 2 (by decide) (by decide) (by decide), nd 3 (by decide) (by decide) (by decide),
        nd 5 (by decide) (by decide) (by decide), nd 7 (by decide) (by decide) (by decide)⟩⟩
    · intro a am b bm eq
      obtain ⟨e, f⟩ := Prod.mk.inj eq
      omega
  rwa [card_product, card_range, num_units] at le

private def midcount (t : ℕ) := ((range (2^(2*t))).filter (fun p => p.Prime ∧ 2^t ≤ p)).card

private theorem low (S : Finset ℕ) (pr : ∀p∈S, p.Prime) (t : ℕ) : count S t ≤ pc t := by
  apply card_le_card
  intro p pm
  exact mem_filter.mpr ⟨mem_range.mpr (mem_filter.mp pm).2, pr p (mem_filter.mp pm).1⟩

private theorem upper (S : Finset ℕ) (pr : ∀p∈S, p.Prime) (t : ℕ) : (middle S t).card ≤ midcount t := by
  apply card_le_card
  intro p pm
  obtain ⟨mem, sm, hi⟩ := mem_filter.mp pm
  exact mem_filter.mpr ⟨mem_range.mpr hi, pr p mem, sm⟩

private theorem rough (S : Finset ℕ) (pr : ∀p∈S, p.Prime) (t : ℕ) (tp : 0 < t) : 2*(middle S t).card ≤ 2^(2*t) := by
  have le : (middle S t).card ≤ count S (2*t) := by
    apply card_le_card
    intro p pm
    obtain ⟨mem, _, hi⟩ := mem_filter.mp pm
    exact mem_filter.mpr ⟨mem, hi⟩
  exact (Nat.mul_le_mul_left _ le).trans (half S pr (2*t) (by omega))

private def tab (t : ℕ) := match t with
  | 1 => 8
  | 2 => 160
  | 3 => 1152
  | 4 => 5376
  | 5 => 32250
  | 6 => 179712
  | _ => 1000000

set_option maxRecDepth 20000 in
private theorem initial (t : ℕ) (tp : 0 < t) (te : t ≤ 4) : 6*t^3*pc t+4*t^2*midcount t ≤ tab t := by
  interval_cases t <;> decide +kernel

private theorem finite (S : Finset ℕ) (pr : ∀p∈S, p.Prime) (t : ℕ) (tp : 0 < t) (lim : t < 8) :
    total S t ≤ tab t := by
  unfold total
  by_cases te : t ≤ 4
  · exact (Nat.add_le_add (Nat.mul_le_mul_left _ (low S pr t)) (Nat.mul_le_mul_left _ (upper S pr t))).trans (initial t tp te)
  rcases (show t=5 ∨ t=6 ∨ t=7 by omega) with rfl|rfl|rfl
  · have a := (low S pr 5).trans (by decide +kernel : pc 5 ≤ 11)
    have b := wheel S pr 5 5 (by decide) (by decide)
    simp only [tab, Nat.reducePow, Nat.reduceMul] at *
    omega
  · have a := half S pr 6 (by decide)
    have b := wheel S pr 6 20 (by decide) (by decide)
    simp only [tab, Nat.reducePow, Nat.reduceMul] at *
    omega
  · have a := half S pr 7 (by decide)
    have b := wheel S pr 7 79 (by decide) (by decide)
    simp only [tab, Nat.reducePow, Nat.reduceMul] at *
    omega

/-! Pay for the extra costs with the difference between 3t and the requested exponent. -/

private theorem poly (t : ℕ) (ht : 8 ≤ t) :
    6*t^3*(t-1) ≤ 2^(2*t) ∧ 4*t^2*(t-1) ≤ 7*2^t := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    have sq : (j+1)^2 ≤ 2*j*(j-1) := by
      have eq : j-1+1=j := by omega
      have e := congrArg (j*·) eq
      nlinarith only [hj, e]
    have h := Nat.mul_le_mul_right j sq
    have g := Nat.mul_le_mul h (show j+1 ≤ 2*j by omega)
    rw [show (j+1)^2*j*(j+1)=(j+1)^3*j by ring, show 2*j*(j-1)*j*(2*j)=4*(j^3*(j-1)) by ring] at g
    rw [show 2*j*(j-1)*j=2*(j^2*(j-1)) by ring] at h
    rw [Nat.add_sub_cancel, pow_succ 2, show 2*(j+1)=2*j+2 by omega, pow_add]
    simp only [Nat.reducePow, mul_assoc] at *
    omega

private theorem large_total (S : Finset ℕ) (pr : ∀p∈S, p.Prime) (t : ℕ) (ht : 8 ≤ t) :
    total S t*(t-1) ≤ 4*2^(3*t) := by
  obtain ⟨cu, sq⟩ := poly t ht
  have a := Nat.mul_le_mul cu (half S pr t (by omega))
  have b := Nat.mul_le_mul sq (rough S pr t (by omega))
  have h := Nat.add_le_add a b
  rw [show 6*t^3*(t-1)*(2*count S t)+4*t^2*(t-1)*(2*(middle S t).card)=2*(total S t*(t-1)) by unfold total; ring,
    show 2^(2*t)*2^t+7*2^t*2^(2*t)=8*2^(3*t) by rw [show 3*t=2*t+t by omega, pow_add]; ring] at h
  omega

private def save (t : ℕ) := if t=2 then 16 else if t=3 then 128 else 0

private def ceiling (t : ℕ) := 4*2^(3*t)-save t

private def cost (S : Finset ℕ) (t : ℕ) := ceiling t+total S t

set_option maxRecDepth 20000 in
private theorem numeric (t k : ℕ) (tp : 0 < t) (sm : t < 8) (l : k < 3*t) (u : 3*t ≤ k+3) :
    (ceiling t+tab t)*k ≤ 2^(k+4)*(2*t*(3*t-k)) := by
  have b : k < 21 := by omega
  have ar : (List.range 8).all (fun t => (List.range 21).all (fun k => decide
    (0 < t → k < 3*t → 3*t ≤ k+3 → (ceiling t+tab t)*k ≤ 2^(k+4)*(2*t*(3*t-k)))))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp ar t (List.mem_range.mpr sm)) k (List.mem_range.mpr b)) tp l u

private theorem spare4 (S : Finset ℕ) (pr : ∀p∈S, p.Prime) (k t : ℕ) (lo : k < 3*t) (hi : 3*t ≤ k+3) :
    cost S t*k ≤ 2^(k+4)*(2*t*(3*t-k)) := by
  by_cases sm : t < 8
  · exact (Nat.mul_le_mul_right _ (Nat.add_le_add_left (finite S pr t (by omega) sm) _)).trans (numeric t k (by omega) sm lo hi)
  have c : cost S t*(t-1) ≤ 4*2^(3*t)*t := by
    have le := large_total S pr t (by omega)
    rw [cost, ceiling, save, if_neg (by omega), if_neg (by omega), Nat.sub_zero, Nat.add_mul]
    calc
      _ ≤ 4*2^(3*t)*(t-1)+4*2^(3*t) := Nat.add_le_add_left le _
      _ = _ := by rw [←Nat.mul_succ, show (t-1).succ=t by omega]
  let d := 3*t-k
  have e : k+d=3*t := by omega
  have g : k*2^d ≤ 8*(t-1)*d := by
    have dp : 0 < d := by omega
    have dl : d ≤ 3 := by omega
    interval_cases d <;> simp only [Nat.reducePow] <;> omega
  have h : (cost S t*k)*(t-1) ≤ (2^(k+4)*(2*t*(3*t-k)))*(t-1) := calc
    _ = cost S t*(t-1)*k := by ring
    _ ≤ 4*2^(3*t)*t*k := Nat.mul_le_mul_right _ c
    _ = (4*2^k*t)*(k*2^d) := by rw [show 2^(3*t)=2^k*2^d by rw [←pow_add, e]]; ring
    _ ≤ (4*2^k*t)*(8*(t-1)*d) := Nat.mul_le_mul_left _ g
    _ = _ := by rw [pow_add]; dsimp [d]; ring
  exact Nat.le_of_mul_le_mul_right h (by omega)

/-! At two small parameters we use the actual final primorial to tighten the layer estimate. -/

set_option maxRecDepth 20000 in
private theorem p64 : primorial 64 ≤ 2^112 := by decide +kernel

set_option maxRecDepth 20000 in
private theorem p512 : primorial 512 ≤ 2^896 := by decide +kernel

private theorem rebate (t : ℕ) : primorial (2^(3*t)) ≤ 2^(2*2^(3*t)-save t) := by
  by_cases h : t=2
  · subst t; exact p64
  by_cases j : t=3
  · subst t; exact p512
  rw [save, if_neg h, if_neg j, Nat.sub_zero, pow_mul 2 2]
  exact primorial_le_four_pow _

private theorem layer_total (S : Finset ℕ) (pr : ∀p∈S, p.Prime) (t : ℕ) (tp : 0 < t) :
    (∏p∈S, layers p (3*t)) ≤ 2^ceiling t := by
  let j := 3*t-1
  have eq : j+1=3*t := by omega
  have form (p : ℕ) : layers p (3*t)=layers p j*layer p j := by rw [←eq]; exact prod_range_succ ..
  simp_rw [form]
  rw [prod_mul_distrib]
  have right := last_layer S pr j
  rw [eq] at right
  have bound := Nat.mul_le_mul (all_layers S pr j) (right.trans (rebate t))
  have sub : save t ≤ 2*2^(3*t) := by unfold save; split_ifs with a b <;> simp_all
  have e : 2^j*2=2^(3*t) := by rw [←pow_succ, eq]
  rw [←pow_add, show 4*2^j+(2*2^(3*t)-save t)=ceiling t by unfold ceiling; omega] at bound
  exact bound

/-! Multiply the local inequalities and absorb the resulting power of two. -/

private theorem product_four {m t : ℕ} (mp : 0 < m) (tp : 0 < t) :
    (σ 0 m)^(3*t*(2*t)) ≤ m^(2*t)*2^cost m.primeFactors t := by
  let S := m.primeFactors
  have pr : ∀p∈S, p.Prime := fun _ h => Nat.prime_of_mem_primeFactors h
  have pos (p) (pm : p∈S) : 0 < m.factorization p := by
    have h := (pr p pm).pow_dvd_iff_le_factorization (k := 1) mp.ne'
    exact h.mp (by simpa using Nat.dvd_of_mem_primeFactors pm)
  have h := prod_le_prod' (fun p pm => factor t _ p tp (pos p pm) (pr p pm).two_le)
  rw [prod_mul_distrib, prod_mul_distrib, prod_pow, prod_pow, ←Nat.prod_primeFactors_pow_factorization mp.ne',
    ←Nat.card_divisors mp.ne', ←ArithmeticFunction.sigma_zero_apply, mul_assoc (m^(2*t))] at h
  have pen : (∏p∈S, 2^fee t p)=2^total S t := by rw [prod_pow_eq_pow_sum, fee_sum]
  have z := Nat.mul_le_mul pen.le (layer_total S pr t tp)
  rw [←pow_add, add_comm (total S t)] at z
  exact h.trans (Nat.mul_le_mul_left _ z)

theorem cutoff_four {m k X : ℕ} (mp : 0 < m) (up : m ≤ X) (huge : 2^(2^(k+4)) ≤ X) :
    (σ 0 m)^k ≤ X := by
  let t := k/3+1
  have tp : 0 < t := by omega
  have low : k < 3*t := by omega
  have size : 3*t ≤ k+3 := by omega
  have h := product_four mp tp
  have b := spare4 m.primeFactors (fun _ h => Nat.prime_of_mem_primeFactors h) k t low size
  have factor : (2^cost m.primeFactors t)^k ≤ X^((2*t)*(3*t-k)) := by
    rw [←pow_mul]
    exact (Nat.pow_le_pow_right (by decide : 0<2) b).trans (by rw [pow_mul]; exact Nat.pow_le_pow_left huge _)
  have bound : ((σ 0 m)^k)^(3*t*(2*t)) ≤ X^(3*t*(2*t)) := calc
    _ = ((σ 0 m)^(3*t*(2*t)))^k := by rw [←pow_mul, ←pow_mul, mul_comm k]
    _ ≤ (m^(2*t)*2^cost m.primeFactors t)^k := Nat.pow_le_pow_left h _
    _ ≤ X^((2*t)*k)*X^((2*t)*(3*t-k)) := by rw [mul_pow, ←pow_mul]; exact Nat.mul_le_mul (Nat.pow_le_pow_left up _) factor
    _ = _ := by rw [←pow_add, ←Nat.mul_add, show k+(3*t-k)=3*t by omega, mul_comm (2*t)]
  exact (Nat.pow_le_pow_iff_left (by positivity)).mp bound
end BinaryHorizon647

theorem OMA.solution : OMA.R_Erdos647_erdos_647_R1_H2_R5.H1 := by
  intro m r mp
  exact BinaryHorizon647.cutoff_four mp (le_max_left ..) (le_max_right ..)
