import OMAStatements.S_oeis_a066049

namespace OMA.R_oeis_a066049_R1

open Finset

/-- A lower estimate, on arbitrarily large dyadic intervals, for values having
no prime factor at most the left endpoint. -/
def H1 : Prop := ∃ D : ℕ, ∀ B : ℕ, ∃ t > B,
  let X := 2^t
  X ≤ D*(t+1)*((Ioc X (2*X)).filter (fun k : ℕ => X < (2*k^2-1).minFac)).card

/-- Upper estimate for distinct balanced prime pairs on the conic
2(pq+1) = z². The diagonal p=q is excluded. -/
def H2 : Prop := ∃ C T : ℕ, ∀ t ≥ T,
  let X := 2^t
  (t+1)^2 * (((Ioc X (8*X)) ×ˢ (Ioc X (8*X))).filter (fun z : ℕ × ℕ =>
    z.1 < z.2 ∧ z.1.Prime ∧ z.2.Prime ∧ IsSquare (2*(z.1*z.2+1)))).card ≤ C*X

/-- If two points of the negative Pell equation were within a factor of two
in the second coordinate, their positive integer determinant would be < 1. -/
lemma pell_spacing {a b u v : ℕ} (ha : 0<a) (hab : a<b)
    (hu : u^2+1=2*a^2) (hv : v^2+1=2*b^2) : 2*a<b := by
  by_contra! close
  have ua : a ≤ u := by nlinarith [Nat.le_mul_self a]
  have vb : b ≤ v := by nlinarith [Nat.le_mul_self b]
  zify at ha hab hu hv close ua vb
  have ident : ((v:ℤ)*a-u*b)*(v*a+u*b) = b^2-(a:ℤ)^2 := by
    linear_combination (a:ℤ)^2*hv-(b:ℤ)^2*hu
  have rhs : (0:ℤ) < b^2-(a:ℤ)^2 := by nlinarith [mul_pos (sub_pos.mpr hab) (by positivity : 0<(b:ℤ)+a)]
  have plus : (0:ℤ) ≤ v*a+u*b := by positivity
  have det : (0:ℤ) < v*a-u*b := pos_of_mul_pos_left (ident ▸ rhs) plus
  have lb := mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ v*a-u*b by omega) plus
  nlinarith only [lb, ident, mul_le_mul_of_nonneg_right vb (Int.natCast_nonneg a),
    mul_le_mul_of_nonneg_right ua (Int.natCast_nonneg b),
    mul_le_mul_of_nonneg_right close (Int.natCast_nonneg b), sq_pos_of_pos ha]

lemma at_most_one_square (X : ℕ) :
    ((Ioc X (2*X)).filter (fun k => IsSquare (2*k^2-1))).card ≤ 1 := by
  apply card_le_one.mpr
  have noPair {a b : ℕ} (ha : a ∈ Ioc X (2*X)) (hb : b ∈ Ioc X (2*X))
      (sa : IsSquare (2*a^2-1)) (sb : IsSquare (2*b^2-1)) : ¬ a<b := by
    intro lt
    obtain ⟨u,hu⟩ := sa
    obtain ⟨v,hv⟩ := sb
    have lo := (mem_Ioc.mp ha).1
    have hi := (mem_Ioc.mp hb).2
    have aa : 0 < a^2 := pow_pos (by omega) _
    have bb : 0 < b^2 := pow_pos (by omega) _
    have gap := pell_spacing (by omega : 0<a) lt
      (u:=u) (v:=v) (by rw [pow_two]; omega) (by rw [pow_two]; omega)
    omega
  intro a ah b bh
  obtain ⟨ha,sa⟩ := mem_filter.mp ah
  obtain ⟨hb,sb⟩ := mem_filter.mp bh
  exact le_antisymm (le_of_not_gt (noPair hb ha sb sa)) (le_of_not_gt (noPair ha hb sa sb))

/-- Above the cutoff a third prime factor would already exceed 2k²-1.
The two factors must be distinct off the negative Pell diagonal. -/
lemma rough_composite {X k : ℕ} (hx : 8 ≤ X) (hk : k ∈ Ioc X (2*X))
    (rough : X < (2*k^2-1).minFac) (comp : ¬ (2*k^2-1).Prime)
    (ns : ¬ IsSquare (2*k^2-1)) :
    let m := 2*k^2-1
    let p := m.minFac
    let q := m/p
    p ∈ Ioc X (8*X) ∧ q ∈ Ioc X (8*X) ∧ p < q ∧
    p.Prime ∧ q.Prime ∧ IsSquare (2*(p*q+1)) := by
  let m := 2*k^2-1
  let p := m.minFac
  let q := m/p
  have lo := (mem_Ioc.mp hk).1
  have hi := (mem_Ioc.mp hk).2
  have k2 : 1 < k^2 := one_lt_pow₀ (by omega) (by decide)
  have me : m+1 = 2*k^2 := by dsimp [m]; omega
  have mp : 1 < m := by omega
  have small : m < 8*X^2 := by nlinarith [Nat.pow_le_pow_left hi 2]
  have pp : p.Prime := Nat.minFac_prime mp.ne'
  have product : p*q=m := Nat.mul_div_cancel' (Nat.minFac_dvd _)
  have lp : X < p := rough
  have pq : p ≤ q := Nat.minFac_le_div (show 0 < m by omega) comp
  have qs : q ≤ 8*X := by
    by_contra! big
    have := Nat.mul_le_mul lp.le big.le
    nlinarith only [small, product, this]
  have qp : q.Prime := by
    by_contra bad
    have qbig : 1 < q := by omega
    have rprime := Nat.minFac_prime qbig.ne'
    have divides : q.minFac ∣ m := (Nat.minFac_dvd q).trans (product ▸ dvd_mul_left q p)
    have rlarge : p ≤ q.minFac := Nat.minFac_le_of_dvd rprime.two_le divides
    have cube : X^3 ≤ m := calc
      X^3 = X * X^2 := by ring
      _ ≤ p * q.minFac^2 := Nat.mul_le_mul lp.le (Nat.pow_le_pow_left (lp.le.trans rlarge) 2)
      _ ≤ p*q := Nat.mul_le_mul_left _ (Nat.minFac_sq_le_self (by omega) bad)
      _ = m := product
    nlinarith only [small, cube, Nat.mul_le_mul_right (X^2) hx]
  have neq : p ≠ q := by
    intro eq
    apply ns
    exact ⟨p, by change m=_; simpa [eq] using product.symm⟩
  refine ⟨mem_Ioc.mpr ⟨lp,pq.trans qs⟩, mem_Ioc.mpr ⟨lp.trans_le pq,qs⟩,
    lt_of_le_of_ne pq neq, pp, qp, 2*k, ?_⟩
  change 2*(p*q+1) = _
  rw [product, me]
  ring

lemma index_square_le {t : ℕ} (ht : 6≤t) : (t+1)^2 ≤ 2^t := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ t ht ih =>
    rw [pow_succ 2]
    nlinarith [Nat.mul_le_mul_right t ht]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a066049.main := by
  classical
  rintro ⟨D,low⟩ ⟨C,T,high⟩
  apply Set.infinite_of_forall_exists_gt
  intro b
  obtain ⟨t,ht,hl⟩ := low (b+T+D*(C+1)+8)
  let X := 2^t
  have big : t<X := t.lt_two_pow_self
  have hx : 8≤X := by omega
  let R := (Ioc X (2*X)).filter (fun k : ℕ => X < (2*k^2-1).minFac)
  let P := (((Ioc X (8*X)) ×ˢ (Ioc X (8*X))).filter (fun z : ℕ × ℕ =>
    z.1 < z.2 ∧ z.1.Prime ∧ z.2.Prime ∧ IsSquare (2*(z.1*z.2+1))))
  change X ≤ D*(t+1)*R.card at hl
  have hh : (t+1)^2*P.card ≤ C*X := high t (by omega)
  by_contra! none
  have composite (k : ℕ) (h : k ∈ R) : ¬ (2*k^2-1).Prime := by
    intro prime
    have lo := (mem_Ioc.mp (mem_filter.mp h).1).1
    exact (Nat.not_le_of_lt (show b<k by omega)) (none k prime)
  let f (k : ℕ) := ((2*k^2-1).minFac, (2*k^2-1)/(2*k^2-1).minFac)
  have prod (k : ℕ) : (f k).1*(f k).2=2*k^2-1 := Nat.mul_div_cancel' (Nat.minFac_dvd _)
  have off := card_le_card_of_injOn (s:=R.filter (fun k => ¬ IsSquare (2*k^2-1))) (t:=P) f (by
    intro k hk
    obtain ⟨r,ns⟩ := mem_filter.mp hk
    obtain ⟨inRange,rough⟩ := mem_filter.mp r
    obtain ⟨hp,hq,rest⟩ := rough_composite hx inRange rough (composite k r) ns
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hp,hq⟩,rest⟩) (by
    intro a ha b hb eq
    have same := calc
      2*a^2-1 = (f a).1*(f a).2 := (prod a).symm
      _ = (f b).1*(f b).2 := by rw [eq]
      _ = 2*b^2-1 := prod b
    have alo := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp ha).1).1).1
    have blo := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hb).1).1).1
    have aa : 0 < a^2 := pow_pos (by omega) _
    have bb : 0 < b^2 := pow_pos (by omega) _
    exact (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp (by omega : a^2=b^2))
  have diag : (R.filter (fun k => IsSquare (2*k^2-1))).card ≤ 1 :=
    (card_le_card (fun k hk => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hk).1).1,
      (mem_filter.mp hk).2⟩)).trans (at_most_one_square X)
  have total := card_filter_add_card_filter_not (s:=R) (fun k => IsSquare (2*k^2-1))
  have rb : R.card ≤ P.card+1 := by omega
  have err : (t+1)^2 ≤ X := index_square_le (by omega)
  have budget : (t+1)^2*R.card ≤ (C+1)*X := calc
    _ ≤ (t+1)^2*(P.card+1) := Nat.mul_le_mul_left _ rb
    _ ≤ _ := by nlinarith only [hh,err]
  have cmp : (t+1)*X ≤ (D*(C+1))*X := calc
    _ ≤ (t+1)*(D*(t+1)*R.card) := Nat.mul_le_mul_left _ hl
    _ = D*((t+1)^2*R.card) := by ring
    _ ≤ D*((C+1)*X) := Nat.mul_le_mul_left _ budget
    _ = _ := by ring
  have := Nat.le_of_mul_le_mul_right cmp (by omega : 0<X)
  omega

end OMA.R_oeis_a066049_R1
