import OMAReductions.R_oeis_a220849_R1

/-!
# Separation of inputs with two prime factors for OEIS A220849

For an input p^A q^B, list the divisors as grid points (i,j). Each unordered
pair of divisors, including a repeated divisor, contributes its smaller member
to the product of all divisor prefixes. We count the two output valuations by
grouping pairs according to their q-exponents j and k.

For j < k, the higher row supplies the smaller divisor precisely when its
p-exponent l satisfies l + floor(log_p(q^(k-j))) < i. This triangular region
gives explicit formulas for both valuations. Extending the p-exponent range
strictly increases their ratio. Exchanging p and q gives the opposite
monotonicity in B, which separates incomparable inputs on the same two primes.
-/

namespace DivisorWeights
open Finset
def leftScale (t : ℚ) := (t+1)^2*(2*t+1)
def rightScale (t : ℚ) := 2*t^3
def switches (K : ℚ) := K*(K+1)/2
def own (t K : ℚ) := t^2*(t-1)/2-t*switches K+K*(K+1)*(2*K+1)/6
def diag (t : ℚ) := t*(t-1)*(t+1)/6

theorem own_active (u s : ℚ) (hu : 0 ≤ u) (hs : 0 ≤ s) :
    0 < rightScale (u+s+1)*own (u+s+1+1) (u+1)-leftScale (u+s+1)*own (u+s+1) u := by
  have eq : 6*(rightScale (u+s+1)*own (u+s+1+1) (u+1)-leftScale (u+s+1)*own (u+s+1) u) = 3*s^5 + 3*s^4*u + 12*s^4 + 3*s^3*u^2 + 21*s^3*u + 27*s^3 + 11*s^2*u^3 + 51*s^2*u^2 + 79*s^2*u + 42*s^2 + 10*s*u^4 + 59*s*u^3 + 125*s*u^2 + 112*s*u + 36*s + 2*u^5 + 17*u^4 + 53*u^3 + 76*u^2 + 50*u + 12 := by
    unfold leftScale rightScale own switches
    ring
  have pos : 0 < 3*s^5 + 3*s^4*u + 12*s^4 + 3*s^3*u^2 + 21*s^3*u + 27*s^3 + 11*s^2*u^3 + 51*s^2*u^2 + 79*s^2*u + 42*s^2 + 10*s*u^4 + 59*s*u^3 + 125*s*u^2 + 112*s*u + 36*s + 2*u^5 + 17*u^4 + 53*u^3 + 76*u^2 + 50*u + 12 := by positivity
  linarith only [eq,pos]

theorem own_inactive (s : ℚ) (hs : 0 ≤ s) :
    0 < rightScale (s+1)*own (s+1+1) 0-leftScale (s+1)*own (s+1) 0 := by
  have eq : 6*(rightScale (s+1)*own (s+1+1) 0-leftScale (s+1)*own (s+1) 0) = 3*s^5 + 24*s^4 + 75*s^3 + 114*s^2 + 84*s + 24 := by
    unfold leftScale rightScale own switches
    ring
  have pos : 0 < 3*s^5 + 24*s^4 + 75*s^3 + 114*s^2 + 84*s + 24 := by positivity
  linarith only [eq,pos]

theorem diag_gap (s : ℚ) (hs : 0 ≤ s) :
    0 < rightScale (s+1)*diag (s+1+1)-leftScale (s+1)*diag (s+1) := by
  have eq : 6*(rightScale (s+1)*diag (s+1+1)-leftScale (s+1)*diag (s+1)) = s^5 + 7*s^4 + 22*s^3 + 38*s^2 + 34*s + 12 := by
    unfold leftScale rightScale diag
    ring
  have pos : 0 < s^5 + 7*s^4 + 22*s^3 + 38*s^2 + 34*s + 12 := by positivity
  linarith only [eq,pos]

theorem switch_low (u v : ℚ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 ≤ (2*u + v + 1)*((2*u + v + 1)+1)^2-4*((2*u + v + 1)^2*switches ((u)+1)-((2*u + v + 1)+1)^2*switches (u)) := by
  have eq : 1*((2*u + v + 1)*((2*u + v + 1)+1)^2-4*((2*u + v + 1)^2*switches ((u)+1)-((2*u + v + 1)+1)^2*switches (u))) = 2*u^2 + 2*u*v^2 + 2*u + v^3 + v^2 := by
    unfold switches
    ring
  have pos : 0 ≤ 2*u^2 + 2*u*v^2 + 2*u + v^3 + v^2 := by positivity
  linarith only [eq,pos]

theorem switch_high (u v : ℚ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 ≤ (2*u + v + 1)*((2*u + v + 1)+1)^2-4*((2*u + v + 1)^2*switches ((u + v)+1)-((2*u + v + 1)+1)^2*switches (u + v)) := by
  have eq : 1*((2*u + v + 1)*((2*u + v + 1)+1)^2-4*((2*u + v + 1)^2*switches ((u + v)+1)-((2*u + v + 1)+1)^2*switches (u + v))) = 2*u^2 + 2*u*v^2 + 4*u*v + 2*u + v^3 + 3*v^2 + 2*v := by
    unfold switches
    ring
  have pos : 0 ≤ 2*u^2 + 2*u*v^2 + 4*u*v + 2*u + v^3 + 3*v^2 + 2*v := by positivity
  linarith only [eq,pos]

end DivisorWeights

namespace DivisorWeights
open Finset

def sw (t h : ℕ) : ℚ := switches (t-(h+1) : ℕ)
def ow (t h : ℕ) : ℚ := own t (t-(h+1) : ℕ)
theorem sw_nonneg (t h : ℕ) : 0 ≤ sw t h := by unfold sw switches; positivity

theorem ow_rate {t : ℕ} (ht : 0<t) (h : ℕ) :
    leftScale t * ow t h < rightScale t * ow (t+1) h := by
  unfold ow
  by_cases active : h<t
  · let u := t-(h+1)
    have A : t=u+h+1 := by dsimp [u]; omega
    have B : t+1-(h+1)=u+1 := by omega
    change _*own _ (u:ℚ) < _
    rw [B]
    have e : (t:ℚ)=(u:ℚ)+h+1 := by exact_mod_cast A
    push_cast
    rw [e]
    linarith only [own_active (u:ℚ) h (by positivity) (by positivity)]
  · have a : t-(h+1)=0 := by omega
    have b : t+1-(h+1)=0 := by omega
    obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
    rw [a,b]
    push_cast
    linarith only [own_inactive (s:ℚ) (by positivity)]

theorem diag_rate {t : ℕ} (ht : 0<t) :
    leftScale t * diag t < rightScale t * diag (t+1 : ℕ) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  push_cast
  linarith only [diag_gap (s:ℚ) (by positivity)]

theorem sw_rate {t : ℕ} (ht : 0<t) (h : ℕ) :
    4*((t:ℚ)^2 * sw (t+1) h - (t+1:ℚ)^2 * sw t h) ≤ t*(t+1:ℚ)^2 := by
  unfold sw
  by_cases active : h<t
  · let u := t-(h+1)
    have a : t=u+h+1 := by dsimp [u]; omega
    have b : t+1-(h+1)=u+1 := by omega
    change 4*(_*switches _ - _*switches (u:ℚ)) ≤ _
    rw [b]
    push_cast
    rcases le_total u h with low | high
    · obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le low
      have e : (t:ℚ)=2*(u:ℚ)+v+1 := by exact_mod_cast (by omega : t=2*u+v+1)
      rw [e]
      linarith only [switch_low (u:ℚ) v (by positivity) (by positivity)]
    · obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le high
      have e : (t:ℚ)=2*(h:ℚ)+v+1 := by exact_mod_cast (by omega : t=2*h+v+1)
      have f : (u:ℚ)=h+(v:ℚ) := by exact_mod_cast hv
      rw [e,f]
      linarith only [switch_high (h:ℚ) v (by positivity) (by positivity)]
  · have a : t-(h+1)=0 := by omega
    have b : t+1-(h+1)=0 := by omega
    simp only [a,b,Nat.cast_zero,switches,zero_mul,zero_div,mul_zero,sub_self]
    positivity

def ownTotal (t z : ℕ) (h : ℕ → ℕ → ℕ) : ℚ :=
  ∑ k ∈ range z, (diag t + ∑ j ∈ range k, ow t (h j k))
def otherTotal (t z : ℕ) (h : ℕ → ℕ → ℕ) : ℚ :=
  ∑ k ∈ range z, ((k:ℚ)*t*(t+1)/2 +
    ∑ j ∈ range k, ((j:ℚ)*t^2+((k:ℚ)-j)*sw t (h j k)))

theorem ownTotal_rate {t z : ℕ} (ht : 0<t) (hz : 0<z) (h : ℕ → ℕ → ℕ) :
    leftScale t * ownTotal t z h < rightScale t * ownTotal (t+1) z h := by
  simp only [ownTotal,mul_sum,mul_add]
  apply sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hz.ne')
  intro k _
  apply add_lt_add_of_lt_of_le (diag_rate ht)
  exact sum_le_sum (fun j _ => (ow_rate ht (h j k)).le)

private theorem index_sum (k : ℕ) : 2*(∑ j ∈ range k,(j:ℚ)) = k*((k:ℚ)-1) := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ]; push_cast; linarith only [ih]

/- Within each upper row k the diagonal and the lower q-exponents pay for every possible switch. -/
set_option maxHeartbeats 1400000 in
theorem otherTotal_rate {t : ℕ} (ht : 0<t) (z : ℕ) (h : ℕ → ℕ → ℕ) :
    rightScale t * otherTotal (t+1) z h ≤ leftScale t * otherTotal t z h := by
  unfold otherTotal
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro k _
  rw [mul_add (rightScale _),mul_add (leftScale _),mul_sum,mul_sum]
  let T : ℚ := t
  let L := leftScale T
  let R := rightScale T
  let D := T^2*(T+1)^2
  have bound (j : ℕ) (hj : j ∈ range k) :
      R*((j:ℚ)*(T+1)^2+((k:ℚ)-j)*sw (t+1) (h j k)) ≤
      L*((j:ℚ)*T^2+((k:ℚ)-j)*sw t (h j k)) +
      D*(((k:ℚ)-j)/2-j) := by
    have diff : 0 ≤ (k:ℚ)-j := sub_nonneg.mpr (by exact_mod_cast (mem_range.mp hj).le)
    have hb := sw_rate ht (h j k)
    have swpos := sw_nonneg t (h j k)
    have tpos : 0 ≤ T := by dsimp [T]; positivity
    change 4*(T^2*_-(T+1)^2*_) ≤ T*(T+1)^2 at hb
    have aux := mul_nonneg (sq_nonneg (T+1)) swpos
    have bnd : R*sw (t+1) (h j k) ≤ L*sw t (h j k)+D/2 := by
      dsimp [R,L,D,rightScale,leftScale]
      nlinarith only [mul_nonneg tpos (sub_nonneg.mpr hb),aux]
    have bj := mul_le_mul_of_nonneg_left bnd diff
    dsimp [R,L,D,rightScale,leftScale] at bj ⊢
    linarith only [bj]
  have bs := sum_le_sum bound
  rw [sum_add_distrib,←mul_sum (range k) (fun j : ℕ => (((k:ℚ)-j)/2-j)) D] at bs
  have sj : (∑ j ∈ range k, (((k:ℚ)-j)/2-j)) = ((k:ℚ)*(3-k))/4 := by
    simp_rw [show ∀ j : ℕ, (((k:ℚ)-j)/2-j) = (k:ℚ)/2-3/2*j from fun j => by ring]
    rw [sum_sub_distrib,←mul_sum]
    simp only [sum_const,card_range,nsmul_eq_mul]
    linarith only [index_sum k]
  rw [sj] at bs
  push_cast
  change R*(_*(T+1)*(T+1+1)/2)+_ ≤ L*(_*T*(T+1)/2)+_
  dsimp [R,L,D,rightScale,leftScale] at bs ⊢
  have kpos : 0 ≤ (k:ℚ)*((k:ℚ)-1) := by
    by_cases he : k=0
    · simp [he]
    · have : (1:ℚ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr he
      exact mul_nonneg (by positivity) (sub_nonneg.mpr this)
  have tp : 0 ≤ T := by dsimp [T]; positivity
  have e := mul_nonneg (mul_nonneg (sq_nonneg T) (sq_nonneg (T+1))) kpos
  nlinarith only [bs,e,mul_nonneg (show 0 ≤ (k:ℚ) by positivity)
    (show 0 ≤ T*(T+1)*(3*T+1) by positivity)]

end DivisorWeights

namespace DivisorWeights
open Finset

theorem first_sum (k : ℕ) : ∑ i ∈ range k, (i:ℚ) = (k:ℚ)*(k-1)/2 := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ,ih]; push_cast; ring

theorem cut_sum (f : ℕ → ℚ) {r t : ℕ} (hr : r ≤ t) :
    (∑ i ∈ range t, if i < r then f i else 0) = ∑ i ∈ range r, f i := by
  rw [← sum_filter]
  have eq : (range t).filter (· < r)=range r := by ext i; simp; omega
  rw [eq]

theorem switch_subsum (t i h : ℕ) (hi : i < t) :
    (∑ l ∈ range t, if l+h < i then (1:ℚ) else 0) = (i-h : ℕ) := by
  simp_rw [show ∀ l, l+h < i ↔ l < i-h from by intro; omega]
  rw [cut_sum (fun _ => 1) (by omega)]
  simp

theorem loss_subsum (t i h : ℕ) (hi : i < t) :
    (∑ l ∈ range t, if l+h < i then (i:ℚ)-l else 0) =
      (i-h : ℕ)*(i:ℚ)-(i-h : ℕ)*(((i-h : ℕ):ℚ)-1)/2 := by
  simp_rw [show ∀ l, l+h < i ↔ l < i-h from by intro; omega]
  rw [cut_sum (fun l => (i:ℚ)-l) (by omega),sum_sub_distrib,first_sum]
  simp

def loss (t K : ℚ) := t*switches K-K*(K+1)*(2*K+1)/6

theorem triangular_switch (t h : ℕ) :
    (∑ i ∈ range t, ((i-h : ℕ):ℚ))=switches ((t-(h+1):ℕ):ℚ) := by
  induction t with
  | zero => simp [switches]
  | succ t ih =>
    rw [sum_range_succ,ih]
    by_cases hi : h < t
    · have a : t-h=t-(h+1)+1 := by omega
      have b : t+1-(h+1)=t-h := by omega
      rw [b,a]
      push_cast
      unfold switches
      ring
    · simp [show t-h=0 by omega, show t+1-(h+1)=0 by omega,
        show t-(h+1)=0 by omega,switches]

theorem triangular_loss (t h : ℕ) :
    (∑ i ∈ range t, (((i-h : ℕ):ℚ)*i-((i-h : ℕ):ℚ)*(((i-h : ℕ):ℚ)-1)/2)) =
      loss t ((t-(h+1):ℕ):ℚ) := by
  induction t with
  | zero => simp [loss,switches]
  | succ t ih =>
    rw [sum_range_succ,ih]
    by_cases hi : h < t
    · have a : t-h=t-(h+1)+1 := by omega
      have b : t+1-(h+1)=t-h := by omega
      rw [b,a]
      push_cast
      unfold loss switches
      ring
    · simp [show t-h=0 by omega,show t+1-(h+1)=0 by omega,
        show t-(h+1)=0 by omega,loss,switches]

theorem pair_own (t h : ℕ) :
    (∑ i ∈ range t, ∑ l ∈ range t, if l+h < i then (l:ℚ) else i) =
    own t ((t-(h+1):ℕ):ℚ) := by
  have eq (i l : ℕ) : (if l+h < i then (l:ℚ) else i) =
      i-(if l+h < i then (i:ℚ)-l else 0) := by split <;> ring
  simp_rw [eq,sum_sub_distrib]
  rw [sum_congr rfl (g:=fun i => ((i-h : ℕ):ℚ)*i-((i-h : ℕ):ℚ)*(((i-h : ℕ):ℚ)-1)/2)
    (fun i hi => loss_subsum t i h (mem_range.mp hi)),triangular_loss]
  simp only [sum_const,card_range,nsmul_eq_mul]
  rw [←mul_sum,first_sum]
  unfold own loss
  ring

theorem pair_other (t h j k : ℕ) :
    (∑ i ∈ range t, ∑ l ∈ range t, if l+h < i then (k:ℚ) else j) =
      j*(t:ℚ)^2+((k:ℚ)-j)*switches ((t-(h+1):ℕ):ℚ) := by
  have eq (i l : ℕ) : (if l+h < i then (k:ℚ) else j) =
      (j:ℚ)+((k:ℚ)-j)*(if l+h < i then (1:ℚ) else 0) := by split <;> ring
  simp_rw [eq,sum_add_distrib,←mul_sum]
  rw [sum_congr rfl (g:=fun i => ((i-h : ℕ):ℚ))
    (fun i hi => switch_subsum t i h (mem_range.mp hi)),triangular_switch]
  simp only [sum_const,card_range,nsmul_eq_mul]
  ring

theorem same_own (t : ℕ) :
    (∑ l ∈ range t, ∑ i ∈ range t, if i ≤ l then (i:ℚ) else 0)=diag t := by
  have g (l : ℕ) (hl : l∈range t) : (∑ i ∈ range t, if i ≤ l then (i:ℚ) else 0) =
      (l:ℚ)*(l+1)/2 := by
    simp_rw [← Nat.lt_succ_iff]
    rw [cut_sum (fun i => (i:ℚ)) (by have := mem_range.mp hl; omega),first_sum]
    push_cast
    ring
  rw [sum_congr rfl g]
  clear g
  induction t with
  | zero => simp [diag]
  | succ t ih => rw [sum_range_succ,ih]; unfold diag; push_cast; ring

theorem same_other (t k : ℕ) :
    (∑ l ∈ range t, ∑ i ∈ range t, if i ≤ l then (k:ℚ) else 0) = (k:ℚ)*t*(t+1)/2 := by
  have g (l : ℕ) (hl : l∈range t) : (∑ i ∈ range t, if i ≤ l then (k:ℚ) else 0) =
      (l+1:ℚ)*k := by
    simp_rw [← Nat.lt_succ_iff]
    rw [cut_sum (fun _ => (k:ℚ)) (by have := mem_range.mp hl; omega)]
    simp
  rw [sum_congr rfl g]
  clear g
  induction t with
  | zero => simp
  | succ t ih => rw [sum_range_succ,ih]; push_cast; ring

end DivisorWeights

namespace DivisorWeights
open Finset OMA.S_oeis_a220849

def cell (p q i j : ℕ) := p^i*q^j

theorem coordP {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p≠q) (i j : ℕ) :
    (cell p q i j).factorization p=i := by
  simp [cell,Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero),
    hp.factorization,hq.factorization,hne]

theorem coordQ {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p≠q) (i j : ℕ) :
    (cell p q i j).factorization q=j := by
  simpa [cell,mul_comm] using coordP hq hp hne.symm j i

theorem cell_inj {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p≠q) {i j k l : ℕ}
    (eq : cell p q i j=cell p q k l) : i=k ∧ j=l := by
  have e := congrArg (fun n : ℕ => n.factorization p) eq
  have f := congrArg (fun n : ℕ => n.factorization q) eq
  exact ⟨by simpa only [coordP hp hq hne] using e,by simpa only [coordQ hp hq hne] using f⟩

theorem sum_grid {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p≠q)
    (A B : ℕ) (f : ℕ → ℚ) :
    ∑ d ∈ (cell p q A B).divisors, f d =
      ∑ j ∈ range (B+1), ∑ i ∈ range (A+1), f (cell p q i j) := by
  let box := range (B+1) ×ˢ range (A+1)
  let val (z : ℕ × ℕ) := cell p q z.2 z.1
  have e : (cell p q A B).divisors = box.image val := by
    ext d
    simp only [cell,Nat.divisors_mul, Finset.mem_mul, Nat.mem_divisors_prime_pow hp,
      Nat.mem_divisors_prime_pow hq, box, Finset.mem_image,Finset.mem_product,Finset.mem_range,val]
    constructor
    · rintro ⟨x,⟨i,hi,rx⟩,y,⟨j,hj,ry⟩,eq⟩
      exact ⟨(j,i),⟨by omega,by omega⟩,by simpa [cell,rx,ry] using eq⟩
    · rintro ⟨⟨j,i⟩,⟨hj,hi⟩,eq⟩
      exact ⟨p^i,⟨i,by omega,rfl⟩,q^j,⟨j,by omega,rfl⟩,eq⟩
  rw [e, sum_image]
  · exact sum_product _ _ _
  · rintro ⟨j,i⟩ _ ⟨l,k⟩ _ he
    obtain ⟨rfl,rfl⟩ := cell_inj hp hq hne he
    rfl

theorem valprod {ι : Type*} (S : Finset ι) (f : ι → ℕ)
    (hf : ∀ x ∈ S, f x ≠ 0) (p : ℕ) :
    (((∏ x ∈ S,f x).factorization p:ℕ):ℚ) =
      ∑ x ∈ S, ((f x).factorization p:ℚ) := by
  rw [Nat.factorization_prod hf,Finset.sum_apply']
  push_cast
  rfl

noncomputable def gridSum (p q t z : ℕ) (w : ℕ → ℕ → ℚ) : ℚ :=
  ∑ k ∈ range z, ∑ l ∈ range t, ∑ j ∈ range z, ∑ i ∈ range t,
    if cell p q i j ≤ cell p q l k then w i j else 0

theorem grid_val {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p≠q)
    (A B r : ℕ) :
    ((a (cell p q A B)).factorization r:ℚ) =
     gridSum p q (A+1) (B+1) (fun i j => (cell p q i j).factorization r) := by
  let n := cell p q A B
  unfold a
  rw [valprod _ _ (fun d _ => (OMA.R_oeis_a220849_R1.prefix_pos _ _).ne') r]
  simp_rw [valprod _ _ (fun x hx => (Nat.pos_of_mem_divisors (mem_filter.mp hx).1).ne') r,
    sum_filter]
  rw [sum_grid hp hq hne]
  unfold gridSum
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro l _
  exact sum_grid hp hq hne _ _ _

end DivisorWeights

namespace DivisorWeights
open Finset OMA.S_oeis_a220849

theorem triangle (z : ℕ) (f : ℕ → ℕ → ℚ) :
    (∑ k ∈ range z, ∑ j ∈ range z, f k j) =
    ∑ k ∈ range z, (f k k + ∑ j ∈ range k, (f k j+f j k)) := by
  induction z with
  | zero => simp
  | succ z ih =>
    conv_lhs => rw [sum_range_succ]
    simp_rw [sum_range_succ (n:=z),sum_add_distrib]
    rw [ih]
    simp only [sum_add_distrib]
    ring

noncomputable def layer (p q t : ℕ) (w : ℕ → ℕ → ℚ) (k j : ℕ) : ℚ :=
  ∑ l ∈ range t, ∑ i ∈ range t, if cell p q i j ≤ cell p q l k then w i j else 0

theorem group_grid (p q t z : ℕ) (w : ℕ → ℕ → ℚ) :
    gridSum p q t z w = ∑ k ∈ range z, (layer p q t w k k+
      ∑ j ∈ range k, (layer p q t w k j + layer p q t w j k)) := by
  rw [←triangle]
  unfold gridSum layer
  exact sum_congr rfl (fun k _ => sum_comm)

def cutoff (p q j k : ℕ) := Nat.log p (q^(k-j))

theorem switch_cmp {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {j k : ℕ} (hjk : j ≤ k)
    (i l : ℕ) :
    cell p q l k < cell p q i j ↔ l+cutoff p q j k < i := by
  have qj := pow_pos hq.pos j
  have pl := pow_pos hp.pos l
  unfold cell cutoff
  have eq : q^k = q^(k-j)*q^j := by rw [←pow_add,Nat.sub_add_cancel hjk]
  rw [eq,←mul_assoc,Nat.mul_lt_mul_right qj]
  by_cases hli : l ≤ i
  · have eqi : p^i=p^l*p^(i-l) := by rw [←pow_add,Nat.add_sub_of_le hli]
    rw [eqi,Nat.mul_lt_mul_left pl,←Nat.log_lt_iff_lt_pow hp.one_lt (pow_ne_zero _ hq.ne_zero)]
    omega
  · have le : p^i ≤ p^l := pow_le_pow_right₀ hp.one_lt.le (by omega)
    have hqpow : 0 < q^(k-j) := pow_pos hq.pos _
    have : p^i ≤ p^l*q^(k-j) := by nlinarith
    omega

theorem cross_layers {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p≠q)
    (t : ℕ) (w : ℕ → ℕ → ℚ) {j k : ℕ} (hjk : j < k) :
    layer p q t w k j + layer p q t w j k =
    ∑ i ∈ range t, ∑ l ∈ range t, if l+cutoff p q j k < i then w l k else w i j := by
  unfold layer
  conv_lhs => lhs; rw [sum_comm]
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro l _
  have ne : cell p q i j ≠ cell p q l k := fun e => hjk.ne (cell_inj hp hq hne e).2
  have eq := switch_cmp hp hq hjk.le i l
  by_cases lt : cell p q l k < cell p q i j
  · simp [lt.le,lt.not_ge,eq.mp lt]
  · have rev := lt_of_le_of_ne (le_of_not_gt lt) ne
    have hh : ¬ l+cutoff p q j k < i := fun v => lt (eq.mpr v)
    simp only [if_pos rev.le, if_neg rev.not_ge, if_neg hh, add_zero]

theorem same_layer {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (t k : ℕ) (w : ℕ → ℕ → ℚ) :
    layer p q t w k k = ∑ l ∈ range t, ∑ i ∈ range t, if i ≤ l then w i k else 0 := by
  unfold layer cell
  simp_rw [mul_le_mul_iff_left₀ (pow_pos hq.pos k),pow_le_pow_iff_right₀ hp.one_lt]

theorem actual_weights {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p≠q)
    (A B : ℕ) : (↑((a (cell p q A B)).factorization p) : ℚ) =
      ownTotal (A+1) (B+1) (cutoff p q) ∧
    (↑((a (cell p q A B)).factorization q) : ℚ) =
      otherTotal (A+1) (B+1) (cutoff p q) := by
  constructor
  · rw [grid_val hp hq hne]
    simp_rw [coordP hp hq hne]
    rw [group_grid]
    unfold ownTotal
    apply sum_congr rfl
    intro k _
    rw [same_layer hp hq,same_own]
    congr 1
    apply sum_congr rfl
    intro j hj
    rw [cross_layers hp hq hne _ _ (mem_range.mp hj),pair_own]
    rfl
  · rw [grid_val hp hq hne]
    simp_rw [coordQ hp hq hne]
    rw [group_grid]
    unfold otherTotal
    apply sum_congr rfl
    intro k _
    rw [same_layer hp hq,same_other]
    congr 1
    apply sum_congr rfl
    intro j hj
    rw [cross_layers hp hq hne _ _ (mem_range.mp hj),pair_other]
    rfl

end DivisorWeights

namespace DivisorWeights
open Finset OMA.S_oeis_a220849 OMA.R_oeis_a220849_R1

noncomputable def ratio (p q A B : ℕ) : ℚ :=
  ((a (cell p q A B)).factorization p : ℚ) / ((a (cell p q A B)).factorization q : ℚ)

theorem denominator_pos {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (A : ℕ) {B : ℕ} (hB : 0 < B) : 0 < ((a (cell p q A B)).factorization q : ℚ) := by
  have hn : 0 < cell p q A B := mul_pos (pow_pos hp.pos A) (pow_pos hq.pos B)
  have mem : q ∈ (a (cell p q A B)).primeFactors := by
    rw [support hn, ←Nat.support_factorization, Finsupp.mem_support_iff, coordQ hp hq hne]
    exact hB.ne'
  rw [← Nat.support_factorization, Finsupp.mem_support_iff] at mem
  exact_mod_cast Nat.pos_of_ne_zero mem

theorem compare_ratios {L R x y X Y : ℚ} (hr : 0 < R) (hx : 0 ≤ x)
    (hy : 0 < y) (hY : 0 < Y) (grow : L*x < R*X) (bound : R*Y ≤ L*y) : x/y < X/Y := by
  apply (div_lt_div_iff₀ hy hY).mpr
  apply (mul_lt_mul_iff_right₀ hr).mp
  linarith only [mul_lt_mul_of_pos_right grow hy, mul_le_mul_of_nonneg_left bound hx]

theorem ratio_rise {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    {B : ℕ} (hB : 0 < B) : StrictMono (fun A => ratio p q A B) := by
  apply strictMono_nat_of_lt_succ
  intro A
  obtain ⟨beforeP,beforeQ⟩ := actual_weights hp hq hne A B
  obtain ⟨afterP,afterQ⟩ := actual_weights hp hq hne (A+1) B
  have grow := ownTotal_rate (t:=A+1) (z:=B+1) (by omega) (by omega) (cutoff p q)
  have bound := otherTotal_rate (t:=A+1) (by omega) (B+1) (cutoff p q)
  rw [←beforeP,←afterP] at grow
  rw [←beforeQ,←afterQ] at bound
  exact compare_ratios (by unfold rightScale; positivity) (by positivity)
    (denominator_pos hp hq hne A hB) (denominator_pos hp hq hne (A+1) hB) grow bound

theorem ratio_fall {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    {A B D : ℕ} (hA : 0 < A) (hB : 0 < B) (lt : B < D) :
    ratio p q A D < ratio p q A B := by
  have swapped := ratio_rise hq hp hne.symm hA lt
  change ratio q p B A < ratio q p D A at swapped
  unfold ratio at swapped ⊢
  have cross := (div_lt_div_iff₀ (denominator_pos hq hp hne.symm B hA)
      (denominator_pos hq hp hne.symm D hA)).mp swapped
  have flip (j : ℕ) : cell q p j A = cell p q A j := mul_comm _ _
  rw [flip,flip] at cross
  apply (div_lt_div_iff₀ (denominator_pos hp hq hne A (hB.trans lt))
      (denominator_pos hp hq hne A hB)).mpr
  linarith only [cross]

theorem pair_decomp {m p q : ℕ} (hm : 0 < m) (hne : p ≠ q) (hs : m.primeFactors = {p,q}) :
    m = cell p q (m.factorization p) (m.factorization q) := by
  have e := Nat.prod_primeFactors_pow_factorization hm.ne'
  rw [hs] at e
  simpa [cell,hne] using e

theorem cell_dvd {p q A B C D : ℕ} (h : A ≤ C) (k : B ≤ D) :
    cell p q A B ∣ cell p q C D := Nat.mul_dvd_mul (pow_dvd_pow p h) (pow_dvd_pow q k)

theorem two_primes : H1 := by
  intro m n hm hlt hnd hs hc _ _ eq
  obtain ⟨p,q,hne,sm⟩ := card_eq_two.mp hc
  have sn := hs.symm.trans sm
  have hn := hm.trans hlt
  have mp : p ∈ m.primeFactors := by simp [sm]
  have mq : q ∈ m.primeFactors := by simp [sm]
  have np : p ∈ n.primeFactors := hs ▸ mp
  have nq : q ∈ n.primeFactors := hs ▸ mq
  have hp := Nat.prime_of_mem_primeFactors mp
  have hq := Nat.prime_of_mem_primeFactors mq
  rw [←Nat.support_factorization,Finsupp.mem_support_iff] at mp mq np nq
  let A := m.factorization p
  let B := m.factorization q
  let C := n.factorization p
  let D := n.factorization q
  have hA : 0 < A := Nat.pos_of_ne_zero mp
  have hB : 0 < B := Nat.pos_of_ne_zero mq
  have hC : 0 < C := Nat.pos_of_ne_zero np
  have hD : 0 < D := Nat.pos_of_ne_zero nq
  have em : m = cell p q A B := pair_decomp hm hne sm
  have en : n = cell p q C D := pair_decomp hn hne sn
  have notUp (ha : A ≤ C) (hb : B ≤ D) := hnd (em ▸ en ▸ cell_dvd ha hb)
  have notDown (ha : C ≤ A) (hb : D ≤ B) :=
    hlt.not_ge (Nat.le_of_dvd hm (en ▸ em ▸ cell_dvd ha hb))
  have equal : ratio p q A B = ratio p q C D := by unfold ratio; rw [←em,←en,eq]
  by_cases h : A ≤ C
  · have db : D < B := by by_contra! e; exact notUp h e
    have ac : A < C := by by_contra! e; exact notDown e db.le
    exact ((ratio_rise hp hq hne hB ac).trans (ratio_fall hp hq hne hC hD db)).ne equal
  · have ca : C < A := by omega
    have bd : B < D := by by_contra! e; exact notDown ca.le e
    exact ((ratio_rise hp hq hne hD ca).trans (ratio_fall hp hq hne hA hB bd)).ne equal.symm

end DivisorWeights

theorem OMA.solution : OMA.R_oeis_a220849_R1.H1 := DivisorWeights.two_primes
