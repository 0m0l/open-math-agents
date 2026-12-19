import OMAStatements.S_oeis_a220849

/-!
# Injectivity of the product of initial divisor products

Source: https://oeis.org/A220849
Credit: @kelanok

A220849 preserves the set of prime divisors and strictly increases along proper
divisibility. In particular a prime power or a squarefree number cannot collide
with a different input. It suffices to separate incomparable nonsquarefree inputs
having the same two prime divisors, and those having three or more.
-/

namespace OMA.R_oeis_a220849_R1

open Finset OMA.S_oeis_a220849

/-- Incomparable inputs on the same pair of primes. -/
def H1 : Prop := ∀ m n : ℕ, 0 < m → m < n → ¬m ∣ n →
    m.primeFactors = n.primeFactors → m.primeFactors.card = 2 →
    ¬Squarefree m → ¬Squarefree n → a m ≠ a n

/-- Incomparable inputs on at least three common primes. -/
def H2 : Prop := ∀ m n : ℕ, 0 < m → m < n → ¬m ∣ n →
    m.primeFactors = n.primeFactors → 3 ≤ m.primeFactors.card →
    ¬Squarefree m → ¬Squarefree n → a m ≠ a n

lemma prefix_pos (n d : ℕ) : 0 < (∏ e ∈ n.divisors.filter (· ≤ d), e) :=
  prod_pos fun _ he => Nat.pos_of_mem_divisors (mem_filter.mp he).1

lemma value_pos (n : ℕ) : 0 < a n :=
  prod_pos fun d _ => prefix_pos n d

lemma self_dvd_prefix {n : ℕ} (hn : 0 < n) : n ∣ (∏ e ∈ n.divisors.filter (· ≤ n), e) :=
  dvd_prod_of_mem id (mem_filter.mpr ⟨Nat.mem_divisors_self n hn.ne', le_rfl⟩)

lemma support {n : ℕ} (hn : 0 < n) : (a n).primeFactors = n.primeFactors := by
  ext p
  rw [Nat.mem_primeFactors_of_ne_zero (value_pos n).ne', Nat.mem_primeFactors_of_ne_zero hn.ne']
  refine and_congr_right fun hp => ⟨fun hd => ?_, fun hd => ?_⟩
  · obtain ⟨d, _, hd⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd
    obtain ⟨e, he, hpe⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd
    exact hpe.trans (Nat.dvd_of_mem_divisors (mem_filter.mp he).1)
  · exact hd.trans ((self_dvd_prefix hn).trans
      (dvd_prod_of_mem (fun d => ∏ e ∈ n.divisors.filter (· ≤ d), e) (Nat.mem_divisors_self n hn.ne')))

lemma strict_of_dvd {m n : ℕ} (hm : 0 < m) (hlt : m < n) (hd : m ∣ n) : a m < a n := by
  let divisorPrefix (k d : ℕ) := ∏ e ∈ k.divisors.filter (· ≤ d), e
  have hn : 0 < n := by omega
  have incl := Nat.divisors_subset_of_dvd hn.ne' hd
  have hnot : n ∉ m.divisors := fun h => hlt.not_ge (Nat.le_of_dvd hm (Nat.dvd_of_mem_divisors h))
  have hpref (d : ℕ) : divisorPrefix m d ≤ divisorPrefix n d := by
    apply Nat.le_of_dvd (prefix_pos n d)
    exact prod_dvd_prod_of_subset _ _ id (filter_subset_filter _ incl)
  have compare : a m ≤ ∏ d ∈ m.divisors, divisorPrefix n d :=
    prod_le_prod' fun d _ => hpref d
  have add_last : divisorPrefix n n * (∏ d ∈ m.divisors, divisorPrefix n d) ≤ a n := by
    rw [← prod_insert hnot]
    apply Nat.le_of_dvd (value_pos n)
    exact prod_dvd_prod_of_subset _ _ (divisorPrefix n)
      (insert_subset (Nat.mem_divisors_self n hn.ne') incl)
  have hn_le := Nat.le_of_dvd (prefix_pos n n) (self_dvd_prefix hn)
  have hprod := (value_pos m).trans_le compare
  change n ≤ divisorPrefix n n at hn_le
  have hlarge : 1 < divisorPrefix n n := by omega
  exact (compare.trans_lt (by simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hlarge hprod)).trans_le add_last

lemma comparable_singleton {m n p : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hs : m.primeFactors = {p}) (ht : n.primeFactors = {p}) : m ∣ n ∨ n ∣ m := by
  have power {k : ℕ} (hk : 0 < k) (h : k.primeFactors = {p}) :
      k = p ^ k.primeFactorsList.length := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd hk.ne'
    intro d hd hdk
    have mem := hd.mem_primeFactors hdk hk.ne'
    simpa [h] using mem
  rcases le_total m.primeFactorsList.length n.primeFactorsList.length with hab | hba
  · exact Or.inl (by simpa only [← power hm hs, ← power hn ht] using pow_dvd_pow p hab)
  · exact Or.inr (by simpa only [← power hm hs, ← power hn ht] using pow_dvd_pow p hba)

lemma separate (h1 : H1) (h2 : H2) {m n : ℕ} (hm : 0 < m) (hlt : m < n) : a m ≠ a n := by
  intro eq
  have hn : 0 < n := by omega
  have hs : m.primeFactors = n.primeFactors := by rw [← support hm, eq, support hn]
  have hmn : ¬m ∣ n := fun hd => (strict_of_dvd hm hlt hd).ne eq
  have hnm : ¬n ∣ m := fun hd => hlt.not_ge (Nat.le_of_dvd hm hd)
  have nsm : ¬Squarefree m := fun h => hmn (by
    rw [← Nat.prod_primeFactors_of_squarefree h, hs]
    exact Nat.prod_primeFactors_dvd n)
  have nsn : ¬Squarefree n := fun h => hnm (by
    rw [← Nat.prod_primeFactors_of_squarefree h, ← hs]
    exact Nat.prod_primeFactors_dvd m)
  have atleast : 2 ≤ m.primeFactors.card := by
    by_contra! hc
    by_cases hz : m.primeFactors.card = 0
    · have h := Nat.primeFactors_eq_empty.mp (card_eq_zero.mp hz)
      rcases h with h | h
      · omega
      · exact nsm (h ▸ squarefree_one)
    · obtain ⟨p, hp⟩ := card_eq_one.mp (show m.primeFactors.card = 1 by omega)
      exact (comparable_singleton hm hn hp (hs ▸ hp)).elim hmn hnm
  by_cases hc : m.primeFactors.card = 2
  · exact h1 m n hm hlt hmn hs hc nsm nsn eq
  · exact h2 m n hm hlt hmn hs (by omega) nsm nsn eq

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a220849.main := by
  intro h1 h2 m n hm hn eq
  rcases lt_trichotomy m n with h | h | h
  · exact (separate h1 h2 hm h eq).elim
  · exact h
  · exact (separate h1 h2 hn h eq.symm).elim

end OMA.R_oeis_a220849_R1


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

theorem OMA_h1_proof : OMA.R_oeis_a220849_R1.H1 := DivisorWeights.two_primes


/-!
# OEIS A220849, remaining case: injectivity of the divisor prefix product
Source: https://oeis.org/A220849
Credit: @damred (Lean formalization).

This proof formalizes the finite-difference and rank-projection argument
proposed by @NotAnonymous33 on the Left to Solve desk (notes 2462729,
2462738, 2462747, 2462751 and 2462759, December 12, 2026), including
the supplied rational certificates. The rank idea also builds on earlier
work by @mariebks on that desk.

The weights are logs of the common primes. An input is a box of side
lengths one more than its prime exponents. The output exponents are
obtained by ordering the points of the box and summing their coordinates
over all initial segments. The resulting formula involves the projection
of rank onto each centered coordinate, here called the bias.

A collision forces comparable side lengths. We control changes in the
bias by diagonal estimates and off-diagonal quadratic certificates.
Rather than integrate a vector field, we use a test vector fixed for the
whole segment and compare a scalar potential at the two boxes. Its cost
has an explicit primitive on each unit cell. A strict inequality in the
changed coordinates then rules out a collision.
-/

/- Finite averages and their second moments. -/
noncomputable section
namespace DBox
open Finset
open scoped Classical

variable {α β ι : Type*}

def av (s : Finset α) (f : α → ℝ) : ℝ := (∑ x ∈ s, f x) / s.card

lemma av_congr {s : Finset α} {f g : α → ℝ}
    (h : ∀ x ∈ s, f x = g x) : av s f = av s g := by
  unfold av
  rw [sum_congr rfl h]

lemma av_mono {s : Finset α} {f g : α → ℝ}
    (h : ∀ x ∈ s, f x ≤ g x) : av s f ≤ av s g :=
  div_le_div_of_nonneg_right (sum_le_sum h) (by positivity)

lemma av_nonneg {s : Finset α} {f : α → ℝ}
    (h : ∀ x ∈ s, 0 ≤ f x) : 0 ≤ av s f :=
  div_nonneg (sum_nonneg h) (by positivity)

lemma av_const {s : Finset α} (hs : s.Nonempty) (x : ℝ) :
    av s (fun _ => x) = x := by
  have hn : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  simp only [av, sum_const, nsmul_eq_mul]
  field_simp

lemma av_zero (s : Finset α) : av s (fun _ => 0) = 0 := by simp [av]

lemma av_add (s : Finset α) (f g : α → ℝ) :
    av s (fun x => f x + g x) = av s f + av s g := by
  simp only [av, sum_add_distrib, add_div]

lemma av_sub (s : Finset α) (f g : α → ℝ) :
    av s (fun x => f x - g x) = av s f - av s g := by
  simp only [av, sum_sub_distrib, sub_div]

lemma av_mul (s : Finset α) (f : α → ℝ) (c : ℝ) :
    av s (fun x => f x * c) = av s f * c := by
  simp only [av, ← sum_mul]
  ring

lemma mul_av (s : Finset α) (c : ℝ) (f : α → ℝ) :
    av s (fun x => c * f x) = c * av s f := by
  simp only [av, ← mul_sum]
  ring

lemma av_neg (s : Finset α) (f : α → ℝ) :
    av s (fun x => - f x) = -av s f := by
  simp only [av, sum_neg_distrib, neg_div]

lemma av_comm (s : Finset α) (t : Finset β) (f : α → β → ℝ) :
    av s (fun x => av t (f x)) = av t (fun y => av s (fun x => f x y)) := by
  simp only [av, ← sum_div]
  rw [sum_comm]
  ring

lemma av_sum (s : Finset α) (t : Finset β) (f : α → β → ℝ) :
    av s (fun x => ∑ y ∈ t, f x y) = ∑ y ∈ t, av s (fun x => f x y) := by
  simp only [av, ← sum_div]
  rw [sum_comm]

def pair (s : Finset α) (f : α → α → ℝ) : ℝ := av s (fun x => av s (f x))

lemma pair_congr {s : Finset α} {f g : α → α → ℝ}
    (h : ∀ x ∈ s, ∀ y ∈ s, f x y = g x y) : pair s f = pair s g :=
  av_congr fun x hx => av_congr fun y hy => h x hx y hy

lemma pair_mono {s : Finset α} {f g : α → α → ℝ}
    (h : ∀ x ∈ s, ∀ y ∈ s, f x y ≤ g x y) : pair s f ≤ pair s g :=
  av_mono fun x hx => av_mono fun y hy => h x hx y hy

lemma pair_nonneg {s : Finset α} {f : α → α → ℝ}
    (h : ∀ x ∈ s, ∀ y ∈ s, 0 ≤ f x y) : 0 ≤ pair s f :=
  av_nonneg fun x hx => av_nonneg fun y hy => h x hx y hy

lemma pair_const {s : Finset α} (hs : s.Nonempty) (c : ℝ) :
    pair s (fun _ _ => c) = c := by simp only [pair, av_const hs]

lemma pair_flip (s : Finset α) (f : α → α → ℝ) :
    pair s (fun x y => f y x) = pair s f := by
  exact av_comm s s (fun x y => f y x)

lemma pair_add (s : Finset α) (f g : α → α → ℝ) :
    pair s (fun x y => f x y + g x y) = pair s f + pair s g := by
  simp only [pair, av_add]

lemma pair_sub (s : Finset α) (f g : α → α → ℝ) :
    pair s (fun x y => f x y - g x y) = pair s f - pair s g := by
  simp only [pair, av_sub]

lemma pair_mul (s : Finset α) (f : α → α → ℝ) (c : ℝ) :
    pair s (fun x y => f x y * c) = pair s f * c := by
  simp only [pair, av_mul]

lemma mul_pair (s : Finset α) (c : ℝ) (f : α → α → ℝ) :
    pair s (fun x y => c * f x y) = c * pair s f := by
  simp only [pair, mul_av]

lemma pair_sum (s : Finset α) (t : Finset β) (f : α → α → β → ℝ) :
    pair s (fun x y => ∑ j ∈ t, f x y j) = ∑ j ∈ t, pair s (fun x y => f x y j) := by
  simp only [pair, av_sum]

def sg (x : ℝ) : ℝ := if x < 0 then -1 else if 0 < x then 1 else 0

lemma sg_neg (x : ℝ) : sg (-x) = - sg x := by
  unfold sg
  split_ifs <;> first | norm_num1; linarith | linarith

lemma sg_tri (x y z : ℝ) :
    sg (x-y) * sg (x-z) + sg (y-z) * sg (y-x) + sg (z-x) * sg (z-y) ≤ 1 := by
  rw [show y-x= -(x-y) by ring, show z-x= -(x-z) by ring, show z-y= -(y-z) by ring,
      sg_neg, sg_neg, sg_neg]
  unfold sg
  split_ifs <;> first | norm_num1; linarith | linarith

def rankF (s : Finset α) (w : α → ℝ) (x : α) : ℝ :=
  av s (fun y => sg (w x - w y))

lemma rankF_sq (s : Finset α) (hs : s.Nonempty) (w : α → ℝ) :
    av s (fun x => rankF s w x ^ 2) ≤ 1/3 := by
  let f := fun x y z => sg (w x - w y) * sg (w x - w z)
  have hc : ∀ g : α → α → α → ℝ,
      av s (fun x => av s (fun y => av s (fun z => g y z x))) =
      av s (fun x => av s (fun y => av s (fun z => g x y z))) := by
    intro g
    rw [av_comm]
    exact av_congr fun y _ => av_comm s s (fun x z => g y z x)
  have h : av s (fun x => av s (fun y => av s (fun z =>
      f x y z + f y z x + f z x y))) ≤ av s (fun _ => av s (fun _ => av s (fun _ => 1))) :=
    av_mono fun x _ => av_mono fun y _ => av_mono fun z _ => sg_tri _ _ _
  simp only [av_add, av_const hs] at h
  rw [hc f, hc (fun x y z => f y z x), hc f] at h
  have he : av s (fun x => av s (fun y => av s (fun z => f x y z))) =
      av s (fun x => rankF s w x ^ 2) := by
    simp only [f, rankF, sq, mul_av, av_mul]
  rw [he] at h
  linarith

end DBox
end

noncomputable section
namespace DBox
open Finset
open scoped Classical

lemma sum_first (n : ℕ) :
    ∑ i ∈ range n, (i : ℝ) = n * (n - 1 : ℝ) / 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

lemma sum_second (n : ℕ) :
    ∑ i ∈ range n, (i : ℝ)^2 = n * (n - 1 : ℝ) * (2*n - 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

lemma sum_center (n : ℕ) :
    ∑ i ∈ range n, (2*(i:ℝ) - (n-1 : ℝ)) = 0 := by
  rw [sum_sub_distrib, ← mul_sum, sum_first, sum_const, nsmul_eq_mul, card_range]; ring

lemma sum_center_sq (n : ℕ) :
    ∑ i ∈ range n, (2*(i:ℝ) - (n-1 : ℝ))^2 = n*((n:ℝ)^2-1)/3 := by
  conv_lhs =>
    arg 2; ext i
    rw [show (2*(i:ℝ) - (n-1 : ℝ))^2 =
      4*(i:ℝ)^2 - (4*(n-1 : ℝ))*i + (n-1 : ℝ)^2 by ring]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
    sum_first, sum_second, sum_const, nsmul_eq_mul, card_range]
  ring

lemma sum_rect (n : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ x ∈ range n, ∑ y ∈ range n, f x y) =
      (∑ d ∈ range n, ∑ a ∈ range (n-d), (f (a+d) a + f a (a+d))) -
        ∑ a ∈ range n, f a a := by
  induction n with
  | zero => simp
  | succ n ih =>
    let g : ℕ → ℕ → ℝ := fun d a => f (a+d) a + f a (a+d)
    have h :
        (∑ d ∈ range (n+1), ∑ a ∈ range (n+1-d), g d a) =
        (∑ d ∈ range n, ∑ a ∈ range (n-d), g d a) +
        ∑ a ∈ range (n+1), (f n a + f a n) := by
      calc
        _ = ∑ d ∈ range (n+1),
              ((∑ a ∈ range (n-d), g d a) + (f n (n-d) + f (n-d) n)) := by
          refine sum_congr rfl fun d hd => ?_
          have hd' := mem_range.mp hd
          rw [show n+1-d = n-d+1 by omega, sum_range_succ]
          simp only [g, Nat.sub_add_cancel (show d ≤ n by omega)]
        _ = _ := by
          rw [sum_add_distrib, sum_range_succ (fun d => ∑ a ∈ range (n-d), g d a)]
          simp only [Nat.sub_self, range_zero, sum_empty, add_zero]
          congr 1
          simpa using sum_range_reflect (fun a => f n a + f a n) (n+1)
    change _ = (∑ d ∈ range (n+1), ∑ a ∈ range (n+1-d), g d a) - _
    rw [h, sum_range_succ, sum_range_succ (fun a => f a a)]
    simp_rw [sum_range_succ (f _)]
    rw [sum_add_distrib, ih, sum_add_distrib (f := f n) (g := fun a => f a n),
      sum_range_succ (f n) n, sum_range_succ (fun a => f a n) n]
    unfold g
    ring

lemma pair_range (n : ℕ) (f : ℕ → ℕ → ℝ) :
    pair (range n) f = (∑ x ∈ range n, ∑ y ∈ range n, f x y) / (n:ℝ)^2 := by
  simp only [pair, av, card_range, ← sum_div, sq]
  ring

lemma pair_diag_bound {n : ℕ} {f : ℕ → ℕ → ℝ}
    (h : ∀ d < n, (∑ a ∈ range (n-d), f (a+d) a) ≤ 0 ∧
                  (∑ a ∈ range (n-d), f a (a+d)) ≤ 0) :
    pair (range n) f ≤ 0 := by
  rw [pair_range, sum_rect]
  apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
  rw [sub_nonpos]
  by_cases hn : n=0
  · simp [hn]
  have h0 := (h 0 (Nat.pos_of_ne_zero hn)).1
  simp only [Nat.sub_zero, add_zero] at h0
  calc
    _ ≤ ∑ d ∈ range n, (if d=0 then (∑ a ∈ range n, f a a) else 0) := by
      refine sum_le_sum fun d hd => ?_
      rw [sum_add_distrib]
      split
      · subst d; simp only [Nat.sub_zero, add_zero]; linarith
      · exact add_nonpos (h d (mem_range.mp hd)).1 (h d (mem_range.mp hd)).2
    _ = _ := by simp [Nat.pos_of_ne_zero hn]

lemma pair_diag_zero {n : ℕ} {f : ℕ → ℕ → ℝ}
    (h : ∀ d < n, (∑ a ∈ range (n-d), f (a+d) a) = 0 ∧
                  (∑ a ∈ range (n-d), f a (a+d)) = 0) :
    pair (range n) f = 0 := by
  refine le_antisymm (pair_diag_bound fun d hd =>
    ⟨(h d hd).1.le, (h d hd).2.le⟩) ?_
  have h' := pair_diag_bound (n := n) (f := fun a b => -f a b)
    (fun d hd => by simp only [sum_neg_distrib, (h d hd).1, (h d hd).2, neg_zero, le_refl, and_self])
  simpa only [pair, av_neg, neg_nonpos] using h'

end DBox
end

/- Uniform lattice boxes, product coordinates and orthogonality. -/
noncomputable section
namespace DBox
open Finset
open scoped Classical

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def box (r : ι → ℕ) : Finset (ι → ℕ) := Fintype.piFinset (fun i => range (r i))

def vol (r : ι → ℕ) : ℕ := ∏ i, r i

lemma box_mem {r x : ι → ℕ} : x ∈ box r ↔ ∀ i, x i < r i := by
  simp [box, Fintype.mem_piFinset]

lemma box_card (r : ι → ℕ) : (box r).card = vol r := by
  simp [box, Fintype.card_piFinset, vol]

lemma box_ne {r : ι → ℕ} (hr : ∀ i, 0 < r i) : (box r).Nonempty :=
  ⟨fun _ => 0, box_mem.mpr hr⟩

lemma vol_pos {r : ι → ℕ} (hr : ∀ i, 0 < r i) : 0 < vol r := by
  rw [← box_card]; exact (box_ne hr).card_pos

def drop (r : ι → ℕ) (j : ι) := Function.update r j 1

lemma drop_pos {r : ι → ℕ} (hr : ∀ i, 0 < r i) (j : ι) :
    ∀ i, 0 < drop r j i := by
  intro i
  by_cases h : i = j
  · simp [drop, h]
  · simpa [drop,h] using hr i

lemma drop_mem {r x : ι → ℕ} {j : ι} (hx : x ∈ box (drop r j)) : x j = 0 := by
  have := box_mem.mp hx j
  simpa [drop] using this

lemma mem_put {r x : ι → ℕ} {j : ι} {d : ℕ} (hx : x ∈ box (drop r j)) (hd : d < r j) :
    Function.update x j d ∈ box r := by
  refine box_mem.mpr fun i => ?_
  by_cases h : i = j
  · simpa [h] using hd
  · simpa [drop,h] using box_mem.mp hx i

lemma av_box (r : ι → ℕ) (j : ι) (f : (ι → ℕ) → ℝ) :
    av (box r) f =
      av (box (drop r j)) (fun x => av (range (r j)) (fun d => f (Function.update x j d))) := by
  let s := box (drop r j) ×ˢ range (r j)
  let a := fun p : (ι → ℕ) × ℕ => Function.update p.1 j p.2
  let b := fun x : ι → ℕ => (Function.update x j 0, x j)
  have ha : ∀ p ∈ s, a p ∈ box r := by
    intro p hp
    exact mem_put (mem_product.mp hp).1 (mem_range.mp (mem_product.mp hp).2)
  have hb : ∀ x ∈ box r, b x ∈ s := by
    intro x hx
    refine mem_product.mpr ⟨box_mem.mpr fun i => ?_, mem_range.mpr (box_mem.mp hx j)⟩
    by_cases h : i=j
    · simp [b,drop,h]
    · simpa [b,drop,h] using box_mem.mp hx i
  have hab : ∀ p ∈ s, b (a p) = p := by
    rintro ⟨x,d⟩ hp
    have hz : x j=0 := drop_mem (mem_product.mp hp).1
    simp only [a,b,Function.update_idem,Function.update_self]
    rw [← hz, Function.update_eq_self]
  have hba : ∀ x ∈ box r, a (b x) = x := by
    intros; simp only [a,b,Function.update_idem,Function.update_eq_self]
  have hsum : ∑ p ∈ s, f (a p) = ∑ x ∈ box r, f x := by
    refine sum_bij' (fun p _ => a p) (fun x _ => b x) ha hb hab hba (fun _ _ => rfl)
  have hcard : s.card = (box r).card := by
    refine card_bij' (fun p _ => a p) (fun x _ => b x) ha hb hab hba
  unfold av
  rw [← hsum, ← hcard]
  simp only [s, a, sum_product, card_product, Nat.cast_mul, div_eq_mul_inv, ← sum_mul]
  ring

lemma pair_box (r : ι → ℕ) (j : ι) (f : (ι → ℕ) → (ι → ℕ) → ℝ) :
    pair (box r) f =
      pair (box (drop r j)) (fun x y => pair (range (r j))
        (fun a b => f (Function.update x j a) (Function.update y j b))) := by
  unfold pair
  rw [av_box r j]
  refine av_congr fun x _ => ?_
  simp_rw [av_box r j]
  rw [av_comm]

def cen (r : ι → ℕ) (i : ι) (x : ι → ℕ) : ℝ := x i - ((r i : ℝ)-1)/2

def diff (i : ι) (x y : ι → ℕ) : ℝ := (x i : ℝ) - y i

def plus (r : ι → ℕ) (i : ι) (x y : ι → ℕ) : ℝ := cen r i x + cen r i y

lemma av_cen (r : ι → ℕ) (i : ι) (f : (ι → ℕ) → ℝ)
    (hf : ∀ x d, f (Function.update x i d) = f x) :
    av (box r) (fun x => cen r i x * f x) = 0 := by
  rw [av_box r i]
  refine (av_congr (g := fun _ => 0) ?_).trans (av_zero _)
  intro x _
  simp only [cen, Function.update_self, hf, av, ← sum_mul, sum_sub_distrib,
    sum_const, nsmul_eq_mul, card_range, sum_first]
  ring

lemma av_orth {r : ι → ℕ} (hr : ∀ i, 0 < r i) (i j : ι) :
    av (box r) (fun x => cen r i x * cen r j x) =
      if i=j then ((r i:ℝ)^2-1)/12 else 0 := by
  split
  next h =>
    subst j
    rw [av_box r i]
    refine (av_congr (g := fun _ => ((r i:ℝ)^2-1)/12) ?_).trans
      (av_const (box_ne (drop_pos hr i)) _)
    intro x _
    have hi : (r i:ℝ) ≠ 0 := by exact_mod_cast (hr i).ne'
    simp only [cen, Function.update_self, av, card_range]
    rw [show (∑ d ∈ range (r i), ((d : ℝ)-((r i:ℝ)-1)/2)*((d : ℝ)-((r i:ℝ)-1)/2)) =
        (∑ d ∈ range (r i), (2*(d:ℝ)-((r i:ℝ)-1))^2) / 4 by
          rw [sum_div]; exact sum_congr rfl fun d _ => by ring, sum_center_sq]
    field_simp
    <;> ring
  next h =>
    exact av_cen r i (cen r j) (fun x d => by simp [cen,Ne.symm h])

def score (w : ι → ℝ) (x : ι → ℕ) : ℝ := ∑ i, w i * x i

lemma score_put (w : ι → ℝ) (x : ι → ℕ) (j : ι) (d : ℕ) :
    score w (Function.update x j d) = score w x + w j * ((d:ℝ) - x j) := by
  unfold score
  rw [← add_sum_erase _ _ (mem_univ j), ← add_sum_erase univ (fun i => w i * (x i:ℝ)) (mem_univ j)]
  have he : (∑ i ∈ univ.erase j, w i * (Function.update x j d i : ℝ)) =
      (∑ i ∈ univ.erase j, w i * (x i:ℝ)) := by
    exact sum_congr rfl fun i hi => by simp [(mem_erase.mp hi).1]
  rw [he, Function.update_self]
  ring

def bias (w : ι → ℝ) (r : ι → ℕ) (i : ι) : ℝ :=
  pair (box r) (fun x y => diff i x y * sg (score w x - score w y))

lemma bias_rank (w : ι → ℝ) (r : ι → ℕ) (i : ι) :
    bias w r i = 2 * av (box r) (fun x => cen r i x * rankF (box r) (score w) x) := by
  let f := fun (x y : ι → ℕ) => cen r i x * sg (score w x - score w y)
  have h : bias w r i = pair (box r) (fun x y => f x y + f y x) := by
    refine pair_congr fun x _ y _ => ?_
    unfold f
    rw [show score w y - score w x = -(score w x - score w y) by ring, sg_neg]
    unfold diff cen
    ring
  rw [h, pair_add, pair_flip _ f]
  simp only [pair, f, mul_av, rankF, two_mul]

end DBox
end

/- Bessel inequality for the projections of a normalized rank. -/
noncomputable section
namespace DBox
open Finset
open scoped Classical

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def test (r : ι → ℕ) (v : ι → ℝ) (x : ι → ℕ) := ∑ i, v i * cen r i x

lemma test_sq {r : ι → ℕ} (hr : ∀ i, 0 < r i) (v : ι → ℝ) :
    av (box r) (fun x => test r v x ^ 2) =
      ∑ i, v i^2 * (((r i:ℝ)^2-1)/12) := by
  simp only [test, sq, sum_mul]
  simp only [mul_sum, av_sum]
  refine sum_congr rfl fun i _ => ?_
  have h : ∀ j, av (box r) (fun x => v i * cen r i x * (v j * cen r j x)) =
      v i * v j * (if i=j then ((r i:ℝ)^2-1)/12 else 0) := by
    intro j
    rw [← av_orth hr, ← mul_av]
    exact av_congr fun x _ => by ring
  simp_rw [h]
  rw [sum_eq_single i]
  · simp [sq]
  · intro j _ hj
    simp [hj.symm]
  · simp

lemma test_rank (w : ι → ℝ) (r : ι → ℕ) (v : ι → ℝ) :
    av (box r) (fun x => test r v x * rankF (box r) (score w) x) =
      ∑ i, v i * bias w r i / 2 := by
  simp only [test, sum_mul, av_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [mul_assoc, mul_av, bias_rank]
  ring

lemma bessel {r : ι → ℕ} (hr : ∀ i, 2 ≤ r i) (w : ι → ℝ) :
    ∑ i, 9 * bias w r i ^ 2 / ((r i:ℝ)^2-1) ≤ 1 := by
  let v : ι → ℝ := fun i => 6 * bias w r i / ((r i:ℝ)^2-1)
  have hr' : ∀ i, 0 < r i := fun i => lt_of_lt_of_le (by decide : 0 < 2) (hr i)
  have h := rankF_sq (box r) (box_ne hr') (score w)
  have h' : av (box r) (fun x =>
      2 * (test r v x * rankF (box r) (score w) x) - test r v x ^ 2) ≤ 1/3 := by
    refine le_trans (av_mono fun x _ => ?_) h
    nlinarith [sq_nonneg (test r v x - rankF (box r) (score w) x)]
  rw [av_sub, mul_av, test_sq hr', test_rank, mul_sum, ← sum_sub_distrib] at h'
  suffices hh : (∑ i, 9 * bias w r i ^ 2 / ((r i:ℝ)^2-1)) =
      3 * ∑ i, (2 * (v i * bias w r i / 2) - v i ^ 2 * (((r i:ℝ)^2-1)/12)) by
    linarith
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have hr2 : (2:ℝ) ≤ r i := by exact_mod_cast hr i
  have hn : (r i:ℝ)^2-1 ≠ 0 := by nlinarith
  unfold v
  field_simp
  <;> ring

end DBox
end

/- Condition on the difference of two points: the centered sum has zero mean and bounded variance. -/
noncomputable section
namespace DBox
open Finset
open scoped Classical

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def Shifted (f : (ι → ℕ) → (ι → ℕ) → ℝ) (i : ι) : Prop :=
  ∀ x y (a b c d : ℕ), (a : ℝ) - (b : ℕ) = (c:ℝ) - (d:ℕ) →
    f (Function.update x i a) (Function.update y i b) =
    f (Function.update x i c) (Function.update y i d)

lemma pair_plus_zero (r : ι → ℕ) (i : ι) {f : (ι → ℕ) → (ι → ℕ) → ℝ} (hf : Shifted f i) :
    pair (box r) (fun x y => plus r i x y * f x y) = 0 := by
  rw [pair_box r i]
  have z : pair (box (drop r i)) (fun _ _ => 0) = 0 := by simp [pair,av_zero]
  refine Eq.trans ?_ z
  refine pair_congr fun x _ y _ => pair_diag_zero fun d hd => ?_
  have hd' := Nat.cast_sub (R:=ℝ) hd.le
  let g := fun a b => f (Function.update x i a) (Function.update y i b)
  have he : ∀ a : ℕ, g (a+d) a = g d 0 := fun a => hf x y _ _ _ _ (by push_cast; ring)
  have he' : ∀ a : ℕ, g a (a+d) = g 0 d := fun a => hf x y _ _ _ _ (by push_cast; ring)
  have hp : ∀ a : ℕ, plus r i (Function.update x i (a+d)) (Function.update y i a) =
      2*(a:ℝ) - ((↑(r i-d):ℝ)-1) := by
    intro a; simp only [plus,cen,Function.update_self,Nat.cast_add,hd']; ring
  have hp' : ∀ a : ℕ, plus r i (Function.update x i a) (Function.update y i (a+d)) =
      2*(a:ℝ) - ((↑(r i-d):ℝ)-1) := by
    intro a; simp only [plus,cen,Function.update_self,Nat.cast_add,hd']; ring
  change (∑ a ∈ range (r i-d), plus r i (Function.update x i (a+d)) (Function.update y i a) *
      g (a+d) a) = 0 ∧
    (∑ a ∈ range (r i-d), plus r i (Function.update x i a) (Function.update y i (a+d)) *
      g a (a+d)) = 0
  simp only [hp, hp', he, he', ← sum_mul, sum_center, zero_mul, and_self]

lemma pair_plus_bound (r : ι → ℕ) (i : ι) {f : (ι → ℕ) → (ι → ℕ) → ℝ}
    (hf : Shifted f i) (hpos : ∀ x y, 0 ≤ f x y) :
    pair (box r) (fun x y => plus r i x y ^ 2 * f x y) ≤
      (r i:ℝ)^2/3 * pair (box r) f := by
  rw [← mul_pair, ← sub_nonpos, ← pair_sub, pair_box r i]
  refine le_trans (b := pair (box (drop r i)) (fun _ _ => 0)) ?_ (by simp [pair,av_zero])
  refine pair_mono fun x _ y _ => pair_diag_bound fun d hd => ?_
  have hd' := Nat.cast_sub (R:=ℝ) hd.le
  let g := fun a b => f (Function.update x i a) (Function.update y i b)
  have he : ∀ a : ℕ, g (a+d) a = g d 0 := fun a => hf x y _ _ _ _ (by push_cast; ring)
  have he' : ∀ a : ℕ, g a (a+d) = g 0 d := fun a => hf x y _ _ _ _ (by push_cast; ring)
  have hp : ∀ a : ℕ, plus r i (Function.update x i (a+d)) (Function.update y i a) =
      2*(a:ℝ) - ((↑(r i-d):ℝ)-1) := by
    intro a; simp only [plus,cen,Function.update_self,Nat.cast_add,hd']; ring
  have hp' : ∀ a : ℕ, plus r i (Function.update x i a) (Function.update y i (a+d)) =
      2*(a:ℝ) - ((↑(r i-d):ℝ)-1) := by
    intro a; simp only [plus,cen,Function.update_self,Nat.cast_add,hd']; ring
  have sum_le : ∀ c : ℝ, 0 ≤ c → (∑ a ∈ range (r i-d),
      ((2*(a:ℝ) - ((↑(r i-d):ℝ)-1))^2*c - (r i:ℝ)^2/3*c)) ≤ 0 := by
    intro c hc
    rw [sum_sub_distrib, ← sum_mul, sum_center_sq, sum_const, nsmul_eq_mul, card_range,
      sub_nonpos]
    have h : (↑(r i-d):ℝ)^2 - 1 ≤ (r i:ℝ)^2 := by
      have hh : (↑(r i-d):ℝ) ≤ (r i:ℝ) := by exact_mod_cast Nat.sub_le _ _
      nlinarith
    rw [mul_div_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right h (by norm_num)) hc) (by positivity)
  unfold g at he he'
  simp only [hp,hp',he,he']
  exact ⟨sum_le _ (hpos _ _), sum_le _ (hpos _ _)⟩

lemma test_plus_zero (r : ι → ℕ) (v : ι → ℝ) {f : (ι → ℕ) → (ι → ℕ) → ℝ}
    (hf : ∀ i, Shifted f i) :
    pair (box r) (fun x y => (test r v x + test r v y) * f x y) = 0 := by
  have hp (x y) : test r v x + test r v y = ∑ i, v i * plus r i x y := by
    simp only [test,plus,mul_add,sum_add_distrib]
  simp only [hp,sum_mul,pair_sum]
  exact sum_eq_zero fun i _ => by
    simp only [mul_assoc, mul_pair, pair_plus_zero r i (hf i), mul_zero]

lemma test_plus_sq (r : ι → ℕ) (v : ι → ℝ) {f : (ι → ℕ) → (ι → ℕ) → ℝ}
    (hf : ∀ i, Shifted f i) (hpos : ∀ x y, 0 ≤ f x y) :
    pair (box r) (fun x y => (test r v x + test r v y)^2 * f x y) ≤
      (∑ i, (v i * (r i:ℝ))^2)/3 * pair (box r) f := by
  have hp (x y) : test r v x + test r v y = ∑ i, v i * plus r i x y := by
    simp only [test,plus,mul_add,sum_add_distrib]
  simp only [hp,sq,sum_mul]
  simp only [mul_sum,pair_sum]
  rw [sum_div, sum_mul]
  refine sum_le_sum fun i _ => ?_
  simp only [sum_mul, pair_sum]
  rw [sum_eq_single i]
  · have hh : pair (box r) (fun x y =>
        v i * plus r i x y * (v i * plus r i x y) * f x y) =
        v i ^ 2 * pair (box r) (fun x y => plus r i x y ^ 2 * f x y) := by
      rw [← mul_pair]
      exact pair_congr fun x _ y _ => by ring
    rw [hh]
    exact (mul_le_mul_of_nonneg_left (pair_plus_bound r i (hf i) hpos)
      (sq_nonneg (v i))).trans_eq (by ring)
  · intro j _ hj
    have hu : Shifted (fun x y => (v i * v j * plus r j x y) * f x y) i := by
      intro x y a b c d e
      simp only [plus,cen,Function.update_of_ne hj,hf i x y _ _ _ _ e]
    refine Eq.trans ?_ (pair_plus_zero r i hu)
    exact pair_congr fun x _ y _ => by ring
  · simp

end DBox
end

/- One-dimensional sign and bias sums over a pair of digits. -/
noncomputable section
namespace DBox
open Finset
open scoped Classical

def cq (n l : ℕ) : ℝ := (↑(n-l) : ℝ) * ((↑(n-l) : ℝ)-1)
def cb (n l : ℕ) : ℝ := cq n l * (n + 2*(l:ℝ) + 1) / 3
def qv (n l : ℕ) : ℝ := cq n l / (n:ℝ)^2
def bv (n l : ℕ) : ℝ := cb n l / (n:ℝ)^2
def gap (m l : ℕ) := qv (m+1) l - qv m l

lemma qv_of_le {n l : ℕ} (h : l ≤ n) :
    qv n l = ((n:ℝ)-l) * (n-l-1) / (n:ℝ)^2 := by
  simp only [qv, cq, Nat.cast_sub h]

lemma bv_of_le {n l : ℕ} (h : l ≤ n) :
    bv n l = ((n:ℝ)-l) * (n-l-1) * (n+2*(l:ℝ)+1) / (3*(n:ℝ)^2) := by
  simp only [bv, cb, cq, Nat.cast_sub h, div_div]

lemma tail_sums (n l : ℕ) :
    (∑ d ∈ range n, (if l < d then 2*((n:ℝ)-d) else 0)) = cq n l ∧
    (∑ d ∈ range n, (if l < d then 2*(d:ℝ)*((n:ℝ)-d) else 0)) = cb n l := by
  by_cases h : l < n
  · have hh : l+1 ≤ n := h
    have split_tail : ∀ f : ℕ → ℝ, (∑ d ∈ range n, (if l < d then f d else 0)) =
        ∑ i ∈ range (n-(l+1)), f (l+1+i) := by
      intro f
      have hh' := sum_range_add (fun d => if l < d then f d else 0) (l+1) (n-(l+1))
      rw [Nat.add_sub_of_le hh] at hh'
      rw [hh', sum_eq_zero (s := range (l+1)) (f := fun d => if l < d then f d else 0)
          (fun d hd => if_neg (by have := mem_range.mp hd; omega)), zero_add]
      exact sum_congr rfl fun i _ => if_pos (by omega)
    rw [split_tail (fun d => 2*((n:ℝ)-d)), split_tail (fun d => 2*(d:ℝ)*((n:ℝ)-d))]
    have h1 : (∑ i ∈ range (n-(l+1)), 2*((n:ℝ)-(↑(l+1+i):ℝ))) =
        ∑ i ∈ range (n-(l+1)), (2*((n:ℝ)-l-1)-2*(i:ℝ)) := by
      refine sum_congr rfl fun i _ => ?_
      push_cast; ring
    have h2 : (∑ i ∈ range (n-(l+1)), 2*(↑(l+1+i):ℝ)*((n:ℝ)-(↑(l+1+i):ℝ))) =
        ∑ i ∈ range (n-(l+1)), (2*((l:ℝ)+1)*(n-l-1)+
          (2*((n:ℝ)-2*l-2))*i - 2*(i:ℝ)^2) := by
      refine sum_congr rfl fun i _ => ?_
      push_cast; ring
    rw [h1,h2]
    simp only [sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, card_range,
      ← mul_sum, sum_first, sum_second, cb, cq, Nat.cast_sub hh, Nat.cast_sub h.le,
      Nat.cast_add, Nat.cast_one]
    constructor <;> ring
  · have hm : ∀ d ∈ range n, ¬ l < d := fun d hd => by have := mem_range.mp hd; omega
    constructor
    · rw [sum_eq_zero (fun d hd => if_neg (hm d hd))]
      simp [cq,Nat.sub_eq_zero_of_le (not_lt.mp h)]
    · rw [sum_eq_zero (fun d hd => if_neg (hm d hd))]
      simp [cb,cq,Nat.sub_eq_zero_of_le (not_lt.mp h)]

lemma sg_scale {c : ℝ} (hc : 0 < c) (x : ℝ) : sg (c*x) = sg x := by
  have hm : c*x < 0 ↔ x < 0 := by rw [← mul_zero c, mul_lt_mul_iff_right₀ hc, mul_zero]
  simp [sg, hm, mul_pos_iff_of_pos_left hc]

def free (x : ℝ) := ∀ d : ℕ, 0 < d → |x| ≠ (d:ℝ)

lemma sg_shift {x : ℝ} (hx : free x) (d : ℕ) :
    sg (x+d) + sg (x-d) = 2*sg x -
        (if ⌊|x|⌋₊ < d then 2*sg x else 0) ∧
    (d:ℝ) * sg (x+d) + (-(d:ℝ)) * sg (x-d) =
        (if ⌊|x|⌋₊ < d then 2*(d:ℝ) else 0) := by
  by_cases hd : d=0
  · subst d
    simp [two_mul]
  have dp : (0:ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd
  simp only [Nat.floor_lt (abs_nonneg x)]
  rcases lt_or_gt_of_ne (hx d (Nat.pos_of_ne_zero hd)) with h|h
  · obtain ⟨hl,hu⟩ := abs_lt.mp h
    have h₁ : sg (x+d) = 1 := by unfold sg; split_ifs <;> linarith
    have h₂ : sg (x-d) = -1 := by unfold sg; split_ifs <;> linarith
    rw [if_pos h, if_pos h, h₁,h₂]
    constructor <;> ring
  · rw [if_neg h.not_gt, if_neg h.not_gt]
    have hn : x < -(d:ℝ) ∨ (d:ℝ) < x := by
      rcases le_total 0 x with hp|hp
      · right; rwa [abs_of_nonneg hp] at h
      · left; rw [abs_of_nonpos hp] at h; linarith
    rcases hn with h|h <;> unfold sg <;> split_ifs <;> constructor <;>
      first | norm_num1; linarith | linarith

lemma pair_sign (n : ℕ) (hn : 0 < n) {x : ℝ} (hx : free x) :
    pair (range n) (fun u v => sg (x + ((u:ℝ)-v))) =
      sg x * (1-qv n ⌊|x|⌋₊) := by
  let l := ⌊|x|⌋₊
  let f := fun u v : ℕ => sg (x + ((u:ℝ)-v))
  have hd : ∀ d ∈ range n, (∑ a ∈ range (n-d), (f (a+d) a + f a (a+d))) =
      sg x * (2*((n:ℝ)-d) - (if l < d then 2*((n:ℝ)-d) else 0)) := by
    intro d dh
    have e : ∀ a : ℕ, f (a+d) a + f a (a+d) =
        2*sg x - (if l < d then 2*sg x else 0) := by
      intro a
      unfold f
      rw [Nat.cast_add, add_sub_cancel_left, sub_add_cancel_left, ← sub_eq_add_neg]
      exact (sg_shift hx d).1
    simp only [e, sum_const, nsmul_eq_mul, card_range, Nat.cast_sub (mem_range.mp dh).le]
    split <;> ring
  change pair (range n) f = _
  rw [pair_range, sum_rect, sum_congr rfl hd, ← mul_sum, sum_sub_distrib,
      (tail_sums n l).1, ← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul, card_range,
      sum_first]
  have hdiag : (∑ a ∈ range n, f a a) = n * sg x := by simp [f]
  rw [hdiag]
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold qv
  change _ = sg x * (1-cq n l / (n:ℝ)^2)
  field_simp
  <;> ring

lemma pair_bias (n : ℕ) {x : ℝ} (hx : free x) :
    pair (range n) (fun u v => ((u:ℝ)-v)*sg (x+((u:ℝ)-v))) =
      bv n ⌊|x|⌋₊ := by
  let l := ⌊|x|⌋₊
  let f := fun u v : ℕ => ((u:ℝ)-v)*sg (x+((u:ℝ)-v))
  have hd : ∀ d ∈ range n, (∑ a ∈ range (n-d), (f (a+d) a + f a (a+d))) =
      (if l < d then 2*(d:ℝ)*((n:ℝ)-d) else 0) := by
    intro d dh
    have e : ∀ a : ℕ, f (a+d) a + f a (a+d) =
        (if l < d then 2*(d:ℝ) else 0) := by
      intro a
      unfold f
      rw [Nat.cast_add, add_sub_cancel_left, sub_add_cancel_left, ← sub_eq_add_neg]
      exact (sg_shift hx d).2
    simp only [e, sum_const, nsmul_eq_mul, card_range, Nat.cast_sub (mem_range.mp dh).le]
    split <;> ring
  change pair (range n) f = _
  rw [pair_range, sum_rect, sum_congr rfl hd, (tail_sums n l).2]
  have hdiag : (∑ a ∈ range n, f a a) = 0 := by simp [f]
  rw [hdiag, sub_zero]; rfl

end DBox
end

/- Condition on all coordinates but one. Good weights preclude nonzero integral ties. -/
noncomputable section
namespace DBox
open Finset
open scoped Classical

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def Good (w : ι → ℝ) : Prop := (∀ i, 0 < w i) ∧ Function.Injective (score w)

def scale (w : ι → ℝ) (j : ι) (x : ι → ℕ) := score w x / w j

def level (w : ι → ℝ) (j : ι) (x y : ι → ℕ) : ℕ := ⌊|scale w j x - scale w j y|⌋₊

lemma scale_shift {w : ι → ℝ} (j i : ι) (f : ℝ → ℝ) :
    Shifted (fun x y => f (scale w j x - scale w j y)) i := by
  intro x y a b c d h
  simp only [scale,score_put]
  congr 1
  rw [← sub_div, ← sub_div]
  congr 1
  linear_combination w i * h

lemma scale_sg {w : ι → ℝ} (hw : Good w) (j : ι) (x y : ι → ℕ)
    (hx : x j = 0) (hy : y j = 0) (a b : ℕ) :
    sg (score w (Function.update x j a) - score w (Function.update y j b)) =
      sg ((scale w j x - scale w j y) + ((a:ℝ)-b)) := by
  rw [← sg_scale (hw.1 j) ((scale w j x - scale w j y) + ((a:ℝ)-b))]
  congr 1
  rw [score_put,score_put,hx,hy]
  have hn := (hw.1 j).ne'
  unfold scale
  field_simp
  <;> push_cast <;> ring

lemma scale_free {w : ι → ℝ} (hw : Good w) (j : ι) (x y : ι → ℕ)
    (hx : x j = 0) (hy : y j = 0) : free (scale w j x - scale w j y) := by
  intro d hd h
  have hn := (hw.1 j).ne'
  unfold scale at h
  rcases le_total (score w y / w j) (score w x / w j) with hxy|hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr hxy), ← sub_div, div_eq_iff hn] at h
    have e : x = Function.update y j d := by
      apply hw.2
      rw [score_put,hy]; push_cast; linarith
    have hz := congrFun e j
    rw [hx, Function.update_self] at hz
    omega
  · rw [abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub, ← sub_div, div_eq_iff hn] at h
    have e : y = Function.update x j d := by
      apply hw.2
      rw [score_put,hx]; push_cast; linarith
    have hz := congrFun e j
    rw [hy, Function.update_self] at hz
    omega

lemma bias_own {w : ι → ℝ} (hw : Good w) (r : ι → ℕ) (j : ι) :
    bias w r j = pair (box (drop r j)) (fun x y => bv (r j) (level w j x y)) := by
  rw [bias,pair_box r j]
  refine pair_congr fun x hx y hy => ?_
  have h := drop_mem hx
  have k := drop_mem hy
  simp only [diff,Function.update_self, scale_sg hw j x y h k]
  exact pair_bias _ (scale_free hw j x y h k)

lemma bias_other {w : ι → ℝ} (hw : Good w) (r : ι → ℕ) {j i : ι}
    (hj : 0 < r j) (hij : i ≠ j) :
    bias w r i = pair (box (drop r j)) (fun x y =>
      diff i x y * sg (scale w j x - scale w j y) * (1-qv (r j) (level w j x y))) := by
  rw [bias,pair_box r j]
  refine pair_congr fun x hx y hy => ?_
  have h := drop_mem hx
  have k := drop_mem hy
  simp only [diff,Function.update_of_ne hij, scale_sg hw j x y h k]
  rw [mul_pair, pair_sign _ hj (scale_free hw j x y h k)]
  unfold level
  ring

def delta (w : ι → ℝ) (r : ι → ℕ) (j : ι) (m : ℕ) (i : ι) :=
  bias w (Function.update r j (m+1)) i - bias w (Function.update r j m) i


lemma delta_other {w : ι → ℝ} (hw : Good w) (r : ι → ℕ) {j i : ι}
    {m : ℕ} (hm : 0 < m) (hij : i ≠ j) :
    delta w r j m i = -pair (box (drop r j)) (fun x y =>
      diff i x y * sg (scale w j x - scale w j y) * gap m (level w j x y)) := by
  unfold delta
  rw [bias_other hw _ (by simp : 0 < Function.update r j (m+1) j) hij,
      bias_other hw _ (by simpa using hm : 0 < Function.update r j m j) hij]
  simp only [Function.update_self,drop,Function.update_idem]
  rw [← pair_sub]
  rw [← neg_neg (pair _ _), neg_inj]
  unfold pair
  simp only [← av_neg]
  refine av_congr fun x _ => av_congr fun y _ => ?_
  unfold gap; ring

lemma delta_own {w : ι → ℝ} (hw : Good w) (r : ι → ℕ) (j : ι) (m : ℕ) :
    delta w r j m j = pair (box (drop r j)) (fun x y =>
      bv (m+1) (level w j x y) - bv m (level w j x y)) := by
  rw [delta,bias_own hw,bias_own hw]
  simp only [Function.update_self,drop,Function.update_idem,pair_sub]

end DBox
end

/- Bounds on the bias and its diagonal finite difference. -/
noncomputable section
namespace DBox
open Finset
open scoped Classical

set_option maxHeartbeats 1600000 in
lemma dpoly_0 (m l x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hm : m = x + 3) (hl : l = 0) :
    (m+1-l) * (m+1-l-1) * (m+1+2*l+1) / (3*(m+1)^2) -
    (m-l) * (m-l-1) * (m+2*l+1) / (3*m^2) ≤ 431/1000 := by
  have hp : 0 < m := by linarith
  rw [← sub_nonneg]
  have he : 431/1000 - ((m+1-l) * (m+1-l-1) * (m+1+2*l+1) / (3*(m+1)^2) -
      (m-l)*(m-l-1)*(m+2*l+1)/(3*m^2)) =
      (293*x^4 + 4102*x^3 + 20389*x^2 + 42224*x + 30192) / (3000*m^2*(m+1)^2) := by
    field_simp; rw [hm,hl]; ring
  rw [he]; positivity

set_option maxHeartbeats 1600000 in
lemma dpoly_1 (m l x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hm : m = 2*x + y + 3) (hl : l = x + 1) :
    (m+1-l) * (m+1-l-1) * (m+1+2*l+1) / (3*(m+1)^2) -
    (m-l) * (m-l-1) * (m+2*l+1) / (3*m^2) ≤ 431/1000 := by
  have hp : 0 < m := by linarith
  rw [← sub_nonneg]
  have he : 431/1000 - ((m+1-l) * (m+1-l-1) * (m+1+2*l+1) / (3*(m+1)^2) -
      (m-l)*(m-l-1)*(m+2*l+1)/(3*m^2)) =
      (688*x^4 + 1376*x^3*y + 4816*x^3 + 4032*x^2*y^2 + 10224*x^2*y + 10556*x^2 + 2344*x*y^3 + 15612*x*y^2 + 20556*x*y + 7448*x + 293*y^4 + 4102*y^3 + 14389*y^2 + 12224*y + 192) / (3000*m^2*(m+1)^2) := by
    field_simp; rw [hm,hl]; ring
  rw [he]; positivity

set_option maxHeartbeats 1600000 in
lemma dpoly_2 (m l x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hm : m = x + 2*y + 4) (hl : l = x + y + 2) :
    (m+1-l) * (m+1-l-1) * (m+1+2*l+1) / (3*(m+1)^2) -
    (m-l) * (m-l-1) * (m+2*l+1) / (3*m^2) ≤ 431/1000 := by
  have hp : 0 < m := by linarith
  rw [← sub_nonneg]
  have he : 431/1000 - ((m+1-l) * (m+1-l-1) * (m+1+2*l+1) / (3*(m+1)^2) -
      (m-l)*(m-l-1)*(m+2*l+1)/(3*m^2)) =
      (1293*x^4 + 4344*x^3*y + 11274*x^3 + 4032*x^2*y^2 + 22644*x^2*y + 30453*x^2 + 1376*x*y^3 + 12288*x*y^2 + 32812*x*y + 27480*x + 688*y^4 + 6192*y^3 + 18812*y^2 + 21960*y + 7200) / (3000*m^2*(m+1)^2) := by
    field_simp; rw [hm,hl]; ring
  rw [he]; positivity

set_option maxHeartbeats 1600000 in
lemma dpoly_3 (m l x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hm : m = x + 3) (hl : l = x + 2) :
    (m+1-l) * (m+1-l-1) * (m+1+2*l+1) / (3*(m+1)^2) -
    (m-l) * (m-l-1) * (m+2*l+1) / (3*m^2) ≤ 431/1000 := by
  have hp : 0 < m := by linarith
  rw [← sub_nonneg]
  have he : 431/1000 - ((m+1-l) * (m+1-l-1) * (m+1+2*l+1) / (3*(m+1)^2) -
      (m-l)*(m-l-1)*(m+2*l+1)/(3*m^2)) =
      (1293*x^4 + 12102*x^3 + 40389*x^2 + 55224*x + 24192) / (3000*m^2*(m+1)^2) := by
    field_simp; rw [hm,hl]; ring
  rw [he]; positivity

lemma bv_zero {n l : ℕ} (h : n ≤ l) : bv n l = 0 := by
  simp [bv, cb, cq, Nat.sub_eq_zero_of_le h]

lemma bv_bound {n : ℕ} (hn : 0 < n) (l : ℕ) :
    0 ≤ bv n l ∧ bv n l ≤ ((n:ℝ)^2-1)/(3*n) := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  rcases le_or_gt n l with h|h
  · rw [bv_zero h]
    exact ⟨le_rfl, div_nonneg (by nlinarith) (by positivity)⟩
  rw [bv_of_le h.le]
  have hl : (l:ℝ) + 1 ≤ n := by exact_mod_cast h
  have hl0 : (0:ℝ) ≤ l := by positivity
  constructor
  · exact div_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith))
      (by positivity)) (by positivity)
  · field_simp
    nlinarith [show 0 ≤ (l:ℝ)*(l+1)*(3*n-2*(l:ℝ)-1) from
      mul_nonneg (by positivity) (by linarith)]

lemma bv_step {m : ℕ} (hm : 3 ≤ m) (l : ℕ) :
    bv (m+1) l - bv m l ≤ 431/1000 := by
  rcases lt_or_ge l m with h|h
  · rw [bv_of_le (Nat.le_succ_of_le h.le), bv_of_le h.le, Nat.cast_succ]
    have hm' : (3:ℝ) ≤ m := by exact_mod_cast hm
    have hl : (l:ℝ)+1 ≤ m := by exact_mod_cast h
    by_cases h0 : l = 0
    · subst l; rw [Nat.cast_zero]
      exact dpoly_0 _ _ ((m:ℝ)-3) 0 (by linarith) le_rfl (by ring) rfl
    have h1 : (1:ℝ) ≤ l := by exact_mod_cast Nat.pos_of_ne_zero h0
    by_cases h2 : 2*l < m
    · have h2' : 2*(l:ℝ)+1 ≤ m := by exact_mod_cast h2
      exact dpoly_1 _ _ ((l:ℝ)-1) (m-2*(l:ℝ)-1) (by linarith) (by linarith) (by ring) (by ring)
    have h2' : (m:ℝ) ≤ 2*l := by exact_mod_cast not_lt.mp h2
    by_cases h3 : l+2 ≤ m
    · have h3' : (l:ℝ) + 2 ≤ m := by exact_mod_cast h3
      exact dpoly_2 _ _ (2*(l:ℝ)-m) (m-(l:ℝ)-2)
        (by linarith) (by linarith) (by ring) (by ring)
    have h3' : (m:ℝ) = l+1 := by exact_mod_cast (show m=l+1 by omega)
    exact dpoly_3 _ _ ((m:ℝ)-3) 0 (by linarith) le_rfl (by ring) (by linarith)
  · rw [bv_zero h]
    rcases eq_or_lt_of_le h with e|e
    · subst l; norm_num [bv,cb,cq]
    · rw [bv_zero e]; norm_num

def lower (t : ℝ) : ℝ := (t-1)*(2*t-1)/(3*t)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma bias_bound {w : ι → ℝ} (hw : Good w) {r : ι → ℕ} (hr : ∀ i, 0 < r i) (j : ι) :
    lower (r j) ≤ (r j:ℝ)-1-bias w r j ∧ (r j:ℝ)-1-bias w r j ≤ r j-1 := by
  rw [bias_own hw]
  have h := pair_mono (s := box (drop r j)) (fun x _ y _ =>
    (bv_bound (hr j) (level w j x y)).2)
  rw [pair_const (box_ne (drop_pos hr j))] at h
  have h' := pair_nonneg (s := box (drop r j)) (fun x _ y _ =>
    (bv_bound (hr j) (level w j x y)).1)
  have hn : (r j : ℝ) ≠ 0 := by exact_mod_cast (hr j).ne'
  have he : lower (r j) = (r j:ℝ)-1-((r j:ℝ)^2-1)/(3*r j) := by
    unfold lower; field_simp; ring
  rw [he]; constructor <;> linarith

lemma delta_bound {w : ι → ℝ} (hw : Good w) {r : ι → ℕ} (hr : ∀ i, 0 < r i) (j : ι)
    {m : ℕ} (hm : 3 ≤ m) : delta w r j m j ≤ 431/1000 := by
  rw [delta_own hw]
  exact (pair_mono (s := box (drop r j)) (fun x _ y _ =>
    bv_step hm (level w j x y))).trans_eq (pair_const (box_ne (drop_pos hr j)) _)

end DBox
end

/- Recover the output formula from prime factorizations of the divisor product. -/
noncomputable section
namespace DBox
open Finset
open scoped Classical
open OMA.S_oeis_a220849

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def pay (w : ι → ℝ) (i : ι) (x y : ι → ℕ) : ℝ :=
  if score w x ≤ score w y then x i else 0

def output (w : ι → ℝ) (r : ι → ℕ) (i : ι) :=
  (vol r:ℝ)^2 * ((r i:ℝ) - 1 - bias w r i) + vol r * ((r i:ℝ) - 1)

lemma sum_coord {r : ι → ℕ} (hr : ∀ i, 0 < r i) (i : ι) :
    (∑ x ∈ box r, (x i:ℝ)) = vol r * ((r i:ℝ)-1)/2 := by
  have h := av_cen r i (fun _ => 1) (fun _ _ => rfl)
  have hn : (vol r:ℝ) ≠ 0 := by exact_mod_cast (vol_pos hr).ne'
  simp only [av, cen, mul_one, sum_sub_distrib, sum_const, nsmul_eq_mul, box_card] at h
  have h' := (div_eq_zero_iff.mp h).resolve_right hn
  linarith

lemma pair_pay {w : ι → ℝ} (hw : Good w) (i : ι) (x y : ι → ℕ) :
    2 * (pay w i x y + pay w i y x) =
    ((x i:ℝ) + y i - diff i x y * sg (score w x - score w y)) +
      (if x=y then 2*(x i:ℝ) else 0) := by
  rcases lt_trichotomy (score w x) (score w y) with h|h|h
  · have hn : x ≠ y := fun e => h.ne (congrArg (score w) e)
    simp only [pay, diff, sg, if_pos h.le, if_neg h.not_ge, if_neg hn, if_pos (sub_neg.mpr h)]
    push_cast; ring
  · have := hw.2 h
    subst y; simp [pay,diff,sg] <;> ring
  · have hn : x ≠ y := fun e => h.ne' (congrArg (score w) e)
    simp only [pay, diff, sg, if_pos h.le, if_neg h.not_ge, if_neg hn,
      if_neg (not_lt.mpr (sub_nonneg.mpr h.le)), if_pos (sub_pos.mpr h)]
    push_cast; ring

lemma output_eq {w : ι → ℝ} (hw : Good w) {r : ι → ℕ} (hr : ∀ i, 0 < r i) (i : ι) :
    output w r i = 4 * (∑ x ∈ box r, ∑ y ∈ box r, pay w i x y) := by
  have hn : (vol r:ℝ) ≠ 0 := by exact_mod_cast (vol_pos hr).ne'
  have hb : (vol r:ℝ)^2 * bias w r i =
      ∑ x ∈ box r, ∑ y ∈ box r, diff i x y * sg (score w x - score w y) := by
    simp only [bias,pair,av,← sum_div,box_card]
    field_simp
  have hd : (∑ x ∈ box r, ∑ y ∈ box r, (if x=y then 2*(x i:ℝ) else 0)) =
      vol r * ((r i:ℝ)-1) := by
    calc
      _ = ∑ x ∈ box r, 2*(x i:ℝ) := sum_congr rfl fun x hx => by simp [hx]
      _ = _ := by rw [← mul_sum, sum_coord hr]; ring
  have hp := sum_congr (s₁:=box r) rfl (fun x _ => sum_congr (s₁:=box r) rfl
    (fun y _ => pair_pay hw i x y))
  have hs : (∑ x ∈ box r, ∑ y ∈ box r, pay w i y x) =
      ∑ x ∈ box r, ∑ y ∈ box r, pay w i x y := sum_comm
  simp only [← mul_sum, sum_add_distrib, sum_sub_distrib] at hp
  rw [hs,hd,← hb] at hp
  simp only [sum_const, nsmul_eq_mul, box_card, ← mul_sum, sum_coord hr] at hp
  unfold output
  linarith

variable {p : Finset ℕ}
def build (p : Finset ℕ) (x : p → ℕ) : ℕ := ∏ i : p, (i:ℕ)^x i
def sizes (p : Finset ℕ) (n : ℕ) (i : p) := n.factorization i + 1
def wt (p : Finset ℕ) (i : p) := Real.log (i:ℕ)

def Primes (p : Finset ℕ) := ∀ i : p, Nat.Prime (i:ℕ)

lemma primes_mem (n : ℕ) : Primes n.primeFactors :=
  fun i => (Nat.mem_primeFactors.mp i.property).1

lemma build_pos (hp : Primes p) (x : p → ℕ) : 0 < build p x :=
  prod_pos fun i _ => pow_pos (hp i).pos _

lemma build_factor (hp : Primes p) (x : p → ℕ) (i : p) :
    (build p x).factorization i = x i := by
  rw [build, Nat.factorization_prod_apply (fun j _ => (pow_pos (hp j).pos _).ne')]
  rw [sum_eq_single i]
  · exact Nat.factorization_pow_self (hp i)
  · intro j _ hj
    rw [(hp j).factorization_pow, Finsupp.single_eq_of_ne]
    exact fun h => hj (Subtype.ext h.symm)
  · simp

lemma build_inj (hp : Primes p) : Function.Injective (build p) := by
  intro x y he
  funext i
  rw [← build_factor hp x i, ← build_factor hp y i, he]

lemma build_log (hp : Primes p) (x : p → ℕ) :
    Real.log (build p x : ℝ) = score (wt p) x := by
  rw [build, Nat.cast_prod, Real.log_prod (fun (i:p) _ =>
    (show (↑((i:ℕ)^x i) : ℝ) ≠ 0 by exact_mod_cast (pow_pos (hp i).pos _).ne'))]
  unfold score wt
  exact sum_congr rfl fun i _ => by rw [Nat.cast_pow, Real.log_pow,mul_comm]

lemma build_cmp (hp : Primes p) (x y : p → ℕ) :
    score (wt p) x ≤ score (wt p) y ↔ build p x ≤ build p y := by
  have hx : (0:ℝ) < build p x := by exact_mod_cast build_pos hp x
  have hy : (0:ℝ) < build p y := by exact_mod_cast build_pos hp y
  rw [← build_log hp x, ← build_log hp y, Real.log_le_log_iff hx hy]
  exact_mod_cast Iff.rfl

lemma wt_good (hp : Primes p) : Good (wt p) := by
  refine ⟨fun i => Real.log_pos (by exact_mod_cast (hp i).one_lt), fun x y h => ?_⟩
  exact build_inj hp (le_antisymm ((build_cmp hp x y).mp h.le) ((build_cmp hp y x).mp h.ge))

lemma expand_build {n : ℕ} (hn : 0 < n) (hp : n.primeFactors ⊆ p) :
    build p (fun i => n.factorization i) = n := by
  change (∏ i : p, (i:ℕ) ^ n.factorization (i:ℕ)) = n
  rw [prod_coe_sort p (fun i => i ^ n.factorization i)]
  refine Eq.trans (prod_subset hp ?_).symm (Nat.prod_factorization_pow_eq_self hn.ne')
  intro i _ hi
  have h : n.factorization i = 0 := by
    exact not_ne_iff.mp (fun hn => hi (Finsupp.mem_support_iff.mpr hn))
  rw [h,pow_zero]

lemma sizes_ge {n : ℕ} (hp : n.primeFactors = p) :
    ∀ i, 2 ≤ sizes p n i := by
  intro i
  have hm : (i:ℕ) ∈ n.primeFactors := hp.symm ▸ i.property
  have hs : n.factorization (i:ℕ) ≠ 0 := Finsupp.mem_support_iff.mp (by simpa using hm)
  unfold sizes; omega

lemma sum_div_box {n : ℕ} (hn : 0 < n) (hp : n.primeFactors = p) (f : ℕ → ℝ) :
    (∑ x ∈ box (sizes p n), f (build p x)) = ∑ d ∈ n.divisors, f d := by
  have hp' : Primes p := hp ▸ primes_mem n
  refine sum_bij' (fun x _ => build p x) (fun d _ (i:p) => d.factorization i) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro x hx
    refine Nat.mem_divisors.mpr ⟨?_,hn.ne'⟩
    rw [← expand_build hn hp.le]
    exact prod_dvd_prod_of_dvd _ _ (fun i _ => pow_dvd_pow _ (Nat.lt_succ_iff.mp (box_mem.mp hx i)))
  · intro d hd
    have hh := (Nat.factorization_le_iff_dvd (Nat.pos_of_mem_divisors hd).ne' hn.ne').mpr
      (Nat.mem_divisors.mp hd).1
    exact box_mem.mpr fun i => Nat.lt_succ_of_le (hh i)
  · intro x _
    funext i; exact build_factor hp' x i
  · intro d hd
    exact expand_build (Nat.pos_of_mem_divisors hd)
      ((Nat.primeFactors_mono (Nat.mem_divisors.mp hd).1 hn.ne').trans hp.le)

lemma a_factor {n : ℕ} (p₀ : ℕ) :
    (↑((a n).factorization p₀) : ℝ) =
    ∑ d ∈ n.divisors, ∑ e ∈ n.divisors, if e ≤ d then (e.factorization p₀ : ℝ) else 0 := by
  have hn : ∀ d ∈ n.divisors, (∏ e ∈ n.divisors.filter (· ≤ d), e) ≠ 0 :=
    fun d _ => (prod_pos (fun e he => Nat.pos_of_mem_divisors (mem_filter.mp he).1)).ne'
  rw [a, Nat.factorization_prod_apply hn, Nat.cast_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [Nat.factorization_prod_apply (fun e he => (Nat.pos_of_mem_divisors (mem_filter.mp he).1).ne'),
      Nat.cast_sum, ← sum_filter]

lemma output_factor {n : ℕ} (hn : 0 < n) (hp : n.primeFactors = p) (i : p) :
    output (wt p) (sizes p n) i = 4 * (↑((a n).factorization i) : ℝ) := by
  have hp' : Primes p := hp ▸ primes_mem n
  have hr : ∀ i, 0 < sizes p n i := fun i => Nat.succ_pos _
  rw [output_eq (wt_good hp') hr, sum_comm, a_factor, ← sum_div_box hn hp]
  congr 1
  refine sum_congr rfl fun y _ => ?_
  rw [← sum_div_box hn hp]
  refine sum_congr rfl fun x _ => ?_
  unfold pay
  simp only [build_cmp hp',build_factor hp']

end DBox
end

/- Volumes and changed side lengths of putative collisions must be comparable. -/
noncomputable section
namespace DBox
open Finset
open scoped Classical

structure Balance (D E : ℝ) (a b : ℕ) (u v : ℝ) : Prop where
  ha : 2 ≤ a
  hb : 2 ≤ b
  hD : (a:ℝ) ≤ D
  hE : (b:ℝ) ≤ E
  hd : D ≤ E
  hU : lower a ≤ u ∧ u ≤ a-1
  hV : lower b ≤ v ∧ v ≤ b-1
  he : D^2 * u + D * (a-1) = E^2 * v + E * (b-1)

variable {D E u v : ℝ} {a b : ℕ}

lemma low_lin {x : ℝ} (hx : 0 < x) : 2*x/3 - 1 < lower x := by
  unfold lower
  rw [lt_div_iff₀ (by positivity)]
  linarith

lemma Balance.pos (h : Balance D E a b u v) : 0 < D ∧ 0 < E := by
  have ha : (2:ℝ) ≤ a := by exact_mod_cast h.ha
  exact ⟨by linarith [h.hD],by linarith [h.hD,h.hd]⟩

lemma Balance.rise (h : Balance D E a b u v) (hab : a < b) :
    E^2 * v < D^2 * u ∧ v < u := by
  have ha : (2:ℝ) ≤ a := by exact_mod_cast h.ha
  have he : (a:ℝ) < b := by exact_mod_cast hab
  have hh : D*((a:ℝ)-1) < E*((b:ℝ)-1) :=
    (mul_lt_mul_of_pos_left (sub_lt_sub_right he 1) h.pos.1).trans_le
      (mul_le_mul_of_nonneg_right h.hd (by linarith))
  have hs : E^2*v < D^2*u := by linarith only [hh,h.he]
  have hv : 0 ≤ v := by linarith [h.hV.1,low_lin (x := b) (by linarith)]
  exact ⟨hs,lt_of_mul_lt_mul_left ((mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ h.pos.1.le h.hd 2) hv).trans_lt hs) (sq_nonneg D)⟩

lemma Balance.rise_bounds (h : Balance D E a b u v) (hab : a < b) :
    3 ≤ a ∧ 2*b < 3*a ∧ 2*E^2 < 3*D^2 := by
  obtain ⟨hx,hy⟩ := h.rise hab
  have ha : (2:ℝ) ≤ a := by exact_mod_cast h.ha
  have hb : (a:ℝ)+1 ≤ b := by exact_mod_cast hab
  have hl := low_lin (x := b) (by linarith)
  have hz : (2:ℝ)*b < 3*a := by linarith [h.hU.2,h.hV.1]
  have hz' : 2*b < 3*a := by exact_mod_cast hz
  refine ⟨by omega,hz',?_⟩
  have h1 : 2*u ≤ 3*v := by linarith [h.hU.2,h.hV.1]
  have hp : 0 < v := by linarith [h.hV.1]
  apply lt_of_mul_lt_mul_right _ hp.le
  linarith only [hx,mul_le_mul_of_nonneg_left h1 (sq_nonneg D)]

lemma Balance.bad_drop (h : Balance D E a b u v) (hab : b < a)
    (hbad : b=2 ∨ 5*b ≤ 3*a) (hs : 2*E^2 < 3*D^2) :
    3*b ≤ 2*a ∧ 10*D^2 < 9*E^2 := by
  have hb : (2:ℝ) ≤ b := by exact_mod_cast h.hb
  have ha : (b:ℝ)+1 ≤ a := by exact_mod_cast hab
  have hu : 10*((b:ℝ)-1) ≤ 9*u := by
    rcases hbad with hh|hh
    · subst b
      norm_num
      by_cases h3 : a=3
      · subst a
        have := h.hU.1
        norm_num [lower] at this
        linarith
      · have hx : (4:ℝ) ≤ a := by exact_mod_cast (show 4 ≤ a by omega)
        linarith [h.hU.1,low_lin (x:=a) (by linarith)]
    · have hx : 5*(b:ℝ) ≤ 3*a := by exact_mod_cast hh
      linarith [h.hU.1,low_lin (x:=a) (by linarith)]
  have he : 2*E < 3*D := by nlinarith [h.pos.1]
  have hh : 3*b ≤ 2*a := by omega
  have hh' : (3:ℝ)*b ≤ 2*a := by exact_mod_cast hh
  have hd : E*((b:ℝ)-1) < D*((a:ℝ)-1) := by
    linarith only [mul_lt_mul_of_pos_right he (show 0 < (b:ℝ)-1 by linarith),
      mul_le_mul_of_nonneg_left hh' h.pos.1.le,h.pos.1]
  have hv : E^2*v > D^2*u := by linarith only [hd,h.he]
  refine ⟨hh,lt_of_mul_lt_mul_right ?_ (show 0 ≤ (b:ℝ)-1 by linarith)⟩
  linarith only [hv,mul_le_mul_of_nonneg_left hu (sq_nonneg D),
    mul_le_mul_of_nonneg_left h.hV.2 (sq_nonneg E)]

def jump (a b : ℕ) := max 0 (((b:ℝ)-a)/b)

lemma Balance.jump_bound (h : Balance D E a b u v) (hs : 10*D^2 < 9*E^2) :
    (72/25) * jump a b ≤ 9 * ((b:ℝ)-1-v)^2 / ((b:ℝ)^2-1) := by
  have ha : (2:ℝ) ≤ a := by exact_mod_cast h.ha
  have hb : (2:ℝ) ≤ b := by exact_mod_cast h.hb
  have hp : 0 < (b:ℝ) := by linarith
  have hpp : 0 < (b:ℝ)^2-1 := by nlinarith
  unfold jump
  rcases le_or_gt b a with hab|hab
  · rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (by exact_mod_cast hab)) hp.le),mul_zero]
    positivity
  have hj : (a:ℝ)+1 ≤ b := by exact_mod_cast hab
  rw [max_eq_right (div_nonneg (by linarith) hp.le)]
  have hv : 10*v < 9*((a:ℝ)-1) := by
    apply lt_of_mul_lt_mul_left _ (sq_nonneg E)
    linarith only [(h.rise hab).1,mul_le_mul_of_nonneg_left h.hU.2 (sq_nonneg D),
      mul_lt_mul_of_pos_right hs (show 0 < (a:ℝ)-1 by linarith)]
  have hm : 3/10*(b:ℝ)+12/5*((b:ℝ)-a) < 3*((b:ℝ)-1-v) := by linarith
  have hh := pow_le_pow_left₀ (show 0 ≤ 3/10*(b:ℝ)+12/5*((b:ℝ)-a) by linarith) hm.le 2
  calc
    _ ≤ 9*((b:ℝ)-1-v)^2/(b:ℝ)^2 := by
      field_simp
      linarith only [hh,sq_nonneg (3/10*(b:ℝ)-12/5*((b:ℝ)-a))]
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hpp (by linarith)

end DBox
end

noncomputable section
namespace DBox
open Finset
open scoped Classical

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma prod_jump {y : ι → ℝ} (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1) (s : Finset ι) :
    1 - ∑ i ∈ s, y i ≤ ∏ i ∈ s, (1-y i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi,prod_insert hi]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (hy i).2))
    linarith only [mul_nonneg (hy i).1 (sum_nonneg (s:=s) (fun j _ => (hy j).1))]

lemma side_vol {r : ι → ℕ} (hr : ∀ i, 2 ≤ r i) (i : ι) : (r i:ℝ) ≤ vol r := by
  suffices h : r i ≤ vol r by exact_mod_cast h
  have hh : ∏ j ∈ ({i}:Finset ι), r j ≤ ∏ j, r j :=
    prod_le_prod_of_subset_of_one_le (subset_univ _)
      (fun j _ => Nat.zero_le _) (fun j _ _ => by have := hr j; omega)
  simpa [vol] using hh

def netBias (w : ι → ℝ) (r : ι → ℕ) (i : ι) := (r i:ℝ)-1-bias w r i

structure Collision (w : ι → ℝ) (a b : ι → ℕ) : Prop where
  hw : Good w
  ha : ∀ i, 2 ≤ a i
  hb : ∀ i, 2 ≤ b i
  hd : vol a ≤ vol b
  hne : a ≠ b
  he : ∀ i, output w a i = output w b i

variable {w : ι → ℝ} {a b : ι → ℕ}

lemma Collision.bal (h : Collision w a b) (i : ι) :
    Balance (vol a) (vol b) (a i) (b i) (netBias w a i) (netBias w b i) :=
  ⟨h.ha i,h.hb i,side_vol h.ha i,side_vol h.hb i,by exact_mod_cast h.hd,
    bias_bound h.hw (fun i => by have := h.ha i; omega) i,
    bias_bound h.hw (fun i => by have := h.hb i; omega) i,h.he i⟩

lemma Collision.inc (h : Collision w a b) : ∃ i, a i < b i := by
  by_contra! hle
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h.hne
  exact h.hd.not_gt (prod_lt_prod (fun j _ => by have := h.hb j; omega)
    (fun j _ => hle j) ⟨i,mem_univ _,lt_of_le_of_ne (hle i) hi.symm⟩)

lemma Collision.large (h : Collision w a b)
    (hs : 10*(vol a:ℝ)^2 < 9*(vol b:ℝ)^2) {j : ι} (hj : 3*b j ≤ 2*a j) : False := by
  let y := fun i => jump (a i) (b i)
  have hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1 := by
    intro i
    have hp : (0:ℝ) < b i := by exact_mod_cast (show 0 < b i by have := h.hb i; omega)
    exact ⟨le_max_left _ _,max_le zero_le_one
      ((div_le_iff₀ hp).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) (a i)]))⟩
  have hsum : (72/25) * ∑ i, y i ≤ 1 := by
    rw [mul_sum]
    refine (sum_le_sum (fun i _ => (h.bal i).jump_bound hs)).trans ?_
    simpa only [netBias,sub_sub_cancel] using (show (∑ i, 9 * ((b i:ℝ)-1-netBias w b i)^2 /
      ((b i:ℝ)^2-1)) ≤ 1 by simpa only [netBias,sub_sub_cancel] using bessel h.hb w)
  let c := fun i => if i=j then (3:ℝ)/2 else 1
  have hratio : (∏ i, c i*(1-y i)) ≤ ∏ i, (a i:ℝ)/(b i:ℝ) := by
    refine prod_le_prod (fun i _ => mul_nonneg (by unfold c; split <;> norm_num)
      (sub_nonneg.mpr (hy i).2)) (fun i _ => ?_)
    have hp : (0:ℝ) < b i := by exact_mod_cast (show 0 < b i by have := h.hb i; omega)
    by_cases e : i=j
    · subst i
      have hh : 3*(b j:ℝ) ≤ 2*a j := by exact_mod_cast hj
      rw [show c j = 3/2 by simp [c]]
      exact (mul_le_mul_of_nonneg_left (sub_le_self 1 (hy j).1) (by norm_num)).trans
        ((le_div_iff₀ hp).mpr (by linarith))
    · rw [show c i = 1 by simp [c,e],one_mul]
      refine (sub_le_sub_left (le_max_right (0:ℝ) (((b i:ℝ)-a i)/b i)) 1).trans_eq ?_
      field_simp; ring
  have hp : (0:ℝ) < vol b := (h.bal j).pos.2
  rw [prod_mul_distrib,show ∏ i, c i = 3/2 by simp [c],prod_div_distrib,
      ← Nat.cast_prod,← Nat.cast_prod,← vol,← vol,le_div_iff₀ hp] at hratio
  have hh : 47/72 ≤ ∏ i, (1-y i) := by linarith [prod_jump hy univ]
  have h' : (47:ℝ) * vol b ≤ 48 * vol a := by
    linarith only [hratio,mul_le_mul_of_nonneg_right hh hp.le]
  linarith only [hs,pow_le_pow_left₀ (by positivity) h' 2,sq_nonneg (vol b:ℝ)]

lemma Collision.compare (h : Collision w a b) (i : ι) (hi : a i ≠ b i) :
    3 ≤ min (a i) (b i) ∧ 3*max (a i) (b i) < 5*min (a i) (b i) ∧
    (a i < b i → 2*b i < 3*a i) := by
  obtain ⟨j,hj⟩ := h.inc
  have hs := ((h.bal j).rise_bounds hj).2.2
  rcases lt_or_gt_of_ne hi with hab|hab
  · have := (h.bal i).rise_bounds hab
    omega
  · have hh : ¬ (b i=2 ∨ 5*b i ≤ 3*a i) := by
      intro hx
      obtain ⟨hy,hz⟩ := (h.bal i).bad_drop hab hx hs
      exact h.large hz hy
    have := h.hb i
    omega

end DBox
end

/- Exact finite quadrature: split at the fractional parts; no measure-theoretic averaging is needed. -/
noncomputable section
namespace DBox
open Finset
open scoped Classical

structure Quad (s : Finset ℝ) (a b : ℝ) where
  ev : (ℝ → ℝ) → ℝ
  pos : ∀ f, (∀ t, a ≤ t → t < b → 0 ≤ f t) → 0 ≤ ev f
  const : ∀ c, ev (fun _ => c) = (b-a)*c
  add : ∀ f g, ev (fun t => f t + g t) = ev f + ev g
  mul : ∀ c f, ev (fun t => c*f t) = c*ev f
  cut : ∀ x ∈ s, ev (fun t => if t < x then 1 else 0) = x-a

lemma Quad.congr {s a b} (q : Quad s a b) {f g : ℝ → ℝ}
    (h : ∀ t, a ≤ t → t < b → f t = g t) : q.ev f = q.ev g := by
  have h1 := q.pos (fun t => f t + (-1)*g t)
    (fun t ha hb => by rw [h t ha hb]; ring_nf; exact le_rfl)
  have h2 := q.pos (fun t => g t + (-1)*f t)
    (fun t ha hb => by rw [h t ha hb]; ring_nf; exact le_rfl)
  rw [q.add,q.mul] at h1 h2
  linarith

lemma quadrature (s : Finset ℝ) (a b : ℝ) (hab : a ≤ b)
    (hs : ∀ x ∈ s, a ≤ x ∧ x < b) : Nonempty (Quad s a b) := by
  induction s using Finset.strongInductionOn generalizing a with
  | _ s ih =>
    by_cases h : s.Nonempty
    · let r := s.min' h
      have hr : r ∈ s := min'_mem s h
      have hr' : ∀ x ∈ s, r ≤ x := fun x hx => min'_le _ _ hx
      obtain ⟨hl,hu⟩ := hs r hr
      obtain ⟨q⟩ := ih (s.erase r) (erase_ssubset hr) r hu.le (fun x hx =>
        ⟨hr' _ (mem_erase.mp hx).2,(hs _ (mem_erase.mp hx).2).2⟩)
      refine ⟨⟨fun f => (r-a)*f a + q.ev f, ?_, ?_, ?_, ?_, ?_⟩⟩
      · intro f hf
        exact add_nonneg (mul_nonneg (sub_nonneg.mpr hl) (hf a le_rfl (hl.trans_lt hu)))
          (q.pos _ (fun t ht ht' => hf t (hl.trans ht) ht'))
      · intro c; rw [q.const]; ring
      · intro f g; rw [q.add]; ring
      · intro c f; rw [q.mul]; ring
      · intro x hx
        have h1 : q.ev (fun t => if t < x then 1 else 0) = x-r := by
          by_cases hxr : x=r
          · subst x
            rw [q.congr (g := fun _ => 0) (fun t ht _ => if_neg (not_lt.mpr ht)), q.const]
            ring
          · exact q.cut x (mem_erase.mpr ⟨hxr,hx⟩)
        rw [h1]
        dsimp only
        split
        · ring
        · have := hr' x hx; linarith
    · rw [not_nonempty_iff_eq_empty.mp h]
      refine ⟨⟨fun f => (b-a)*f a, ?_, (fun _ => rfl), ?_, ?_, ?_⟩⟩
      · intro f hf
        rcases hab.eq_or_lt with he|hl
        · rw [he]; simp
        · exact mul_nonneg (sub_nonneg.mpr hab) (hf a le_rfl hl)
      · intros; ring
      · intros; ring
      · simp

lemma Quad.sum {s a b} (q : Quad s a b) {α : Type*} (I : Finset α) (f : ℝ → α → ℝ) :
    q.ev (fun t => ∑ i ∈ I, f t i) = ∑ i ∈ I, q.ev (fun t => f t i) := by
  induction I using Finset.induction_on with
  | empty => simp [q.const]
  | insert i I hi ih =>
    simp only [sum_insert hi, q.add, ih]

lemma Quad.sub {s a b} (q : Quad s a b) (f g : ℝ → ℝ) :
    q.ev (fun t => f t - g t) = q.ev f - q.ev g := by
  simpa only [neg_one_mul, sub_eq_add_neg, ← neg_eq_neg_one_mul] using
    (q.add f (fun t => (-1)*g t)).trans (by rw [q.mul] :
      q.ev f + q.ev (fun t => (-1)*g t) = q.ev f + (-1)*q.ev g)

def frac (x : ℝ) := x-⌊x⌋₊
def bin (x t : ℝ) : ℕ := ⌊x⌋₊ + if t < frac x then 1 else 0

lemma frac_bounds {x : ℝ} (hx : 0 ≤ x) : 0 ≤ frac x ∧ frac x < 1 := by
  unfold frac
  exact ⟨sub_nonneg.mpr (Nat.floor_le hx), by linarith [Nat.lt_floor_add_one x]⟩

lemma bin_bounds {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) (hu : t < 1) :
    (bin x t:ℝ) + t - 1 < x ∧ x ≤ (bin x t:ℝ) + t := by
  unfold bin frac
  have h := Nat.floor_le hx
  have k := Nat.lt_floor_add_one x
  split <;> push_cast <;> constructor <;> linarith

lemma bin_order {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : y ≤ x)
    (ht : 0 ≤ t) (hu : t < 1) :
    bin x t = bin y t + ⌊x-y⌋₊ ∨ bin x t = bin y t + (⌊x-y⌋₊+1) := by
  obtain ⟨a,b⟩ := bin_bounds hx ht hu
  obtain ⟨c,d⟩ := bin_bounds hy ht hu
  have e := Nat.floor_le (sub_nonneg.mpr hxy)
  have h := Nat.lt_floor_add_one (x-y)
  have h1 : bin y t + ⌊x-y⌋₊ < bin x t + 1 := by
    exact_mod_cast (show (bin y t:ℝ) + ⌊x-y⌋₊ < (bin x t:ℝ) + 1 by linarith)
  have h2 : bin x t < bin y t + ⌊x-y⌋₊ + 2 := by
    exact_mod_cast (show (bin x t:ℝ) < (bin y t:ℝ) + ⌊x-y⌋₊ + 2 by linarith)
  omega

lemma Quad.bin_ev {s} (q : Quad s 0 1) {x : ℝ} (hx : frac x ∈ s) :
    q.ev (fun t => (bin x t:ℝ)) = x := by
  simp only [bin,Nat.cast_add,Nat.cast_ite,Nat.cast_zero,Nat.cast_one]
  rw [q.add, q.const, q.cut _ hx]
  unfold frac; ring

end DBox
end

/- Energy of a finite collection of pairs of signals, evaluated by correlations. -/
noncomputable section
namespace DBox
open Finset
open scoped Classical

structure Row where
  F : ℕ → ℝ
  G : ℕ → ℝ
  w : ℝ
  pos : 0 ≤ w

def corr (m : ℕ) (F G : ℕ → ℝ) (t : ℕ) :=
  ∑ i ∈ range (m+1-t), F i * G (i+t)

def cv (m : ℕ) (R S : Row → ℕ → ℝ) (rows : List Row) (t : ℕ) : ℝ :=
  (rows.map (fun p => p.w * corr m (R p) (S p) t)).sum

def K (m : ℕ) (rows : List Row) (t : ℕ) := cv m Row.F Row.F rows t
def H (m : ℕ) (rows : List Row) (t : ℕ) := cv m Row.G Row.G rows t
def U (m : ℕ) (rows : List Row) (t : ℕ) :=
  (cv m Row.F Row.G rows t + cv m Row.G Row.F rows t)/2
def L (m : ℕ) (rows : List Row) (t : ℕ) :=
  (cv m Row.F Row.G rows t - cv m Row.G Row.F rows t)/2

def sectionAt (m : ℕ) (F : ℕ → ℝ) (n k : ℕ) : ℝ :=
  if n ≤ k ∧ k ≤ n+m then F (k-n) else 0

def signal (m : ℕ) (p : Row) (u : ℝ) (n k : ℕ) :=
  2*u*sectionAt m p.F n k + sectionAt m p.G n k

def energy (m : ℕ) (rows : List Row) (N : ℕ) (u v : ℝ) (a b : ℕ) :=
  (rows.map (fun p => p.w * ∑ k ∈ range N, signal m p u a k * signal m p v b k)).sum

lemma corr_shift {N m a b t : ℕ} (ht : a=b+t) (hN : a+m < N) (F G : ℕ → ℝ) :
    (∑ k ∈ range N, sectionAt m F a k * sectionAt m G b k) = corr m F G t := by
  let s := (range N).filter (fun k => a ≤ k ∧ k ≤ b+m)
  have he :
      (∑ k ∈ range N, sectionAt m F a k * sectionAt m G b k) =
        ∑ k ∈ s, sectionAt m F a k * sectionAt m G b k := by
    refine (sum_subset (filter_subset _ _) ?_).symm
    intro k hk he'
    have h : ¬ (a ≤ k ∧ k ≤ b+m) := by
      exact fun q => he' (mem_filter.mpr ⟨hk,q⟩)
    unfold sectionAt
    split_ifs <;> first | ring1 | omega
  rw [he, corr]
  refine sum_bij' (fun k _ => k-a) (fun i _ => a+i) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    have := (mem_filter.mp hk).2
    exact mem_range.mpr (by omega)
  · intro i hi
    have := mem_range.mp hi
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩
  · intro k hk
    exact Nat.add_sub_of_le (mem_filter.mp hk).2.1
  · intro i _
    omega
  · intro k hk
    have := (mem_filter.mp hk).2
    unfold sectionAt
    rw [if_pos (by omega), if_pos (by omega), show k-b = k-a+t by omega]

lemma signal_shift {N m a b t : ℕ} (ht : a=b+t) (hN : a+m < N) (p : Row) (u v : ℝ) :
    (∑ k ∈ range N, signal m p u a k * signal m p v b k) =
      4*u*v*corr m p.F p.F t + 2*u*corr m p.F p.G t +
        2*v*corr m p.G p.F t + corr m p.G p.G t := by
  rw [← corr_shift ht hN, ← corr_shift ht hN p.F p.G,
      ← corr_shift ht hN p.G p.F, ← corr_shift ht hN p.G p.G]
  simp only [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun k _ => by unfold signal; ring

lemma energy_shift {N m a b t : ℕ} (ht : a=b+t) (hN : a+m < N)
    (rows : List Row) (u v : ℝ) :
    energy m rows N u v a b =
      4*u*v*K m rows t + 2*(u+v)*U m rows t +
        2*(u-v)*L m rows t + H m rows t := by
  unfold energy K U L H cv
  induction rows with
  | nil => simp
  | cons p rows ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [signal_shift ht hN p u v, ih]
    ring

lemma energy_symm (N m a b : ℕ) (rows : List Row) (u v : ℝ) :
    energy m rows N u v a b = energy m rows N v u b a := by
  unfold energy
  congr 1
  exact List.map_congr_left fun p _ => by
    congr 1; exact sum_congr rfl fun _ _ => mul_comm _ _

lemma energy_nonneg {α : Type*} (s : Finset α) (m : ℕ) (rows : List Row) (N : ℕ)
    (v : α → ℝ) (a : α → ℕ) :
    0 ≤ pair s (fun x y => energy m rows N (v x) (v y) (a x) (a y)) := by
  unfold energy
  induction rows with
  | nil => simp [pair,av_zero]
  | cons p rows ih =>
    simp only [List.map_cons, List.sum_cons, pair_add]
    refine add_nonneg ?_ ih
    rw [mul_pair, pair_sum]
    refine mul_nonneg p.pos (sum_nonneg fun k _ => ?_)
    let f := fun x => signal m p (v x) (a x) k
    change 0 ≤ pair s (fun x y => f x * f y)
    simp only [pair,mul_av,av_mul]
    exact mul_self_nonneg _

end DBox
end

/- Shift both bins by the same uniform amount. Pair energy becomes piecewise linear in their separation. -/
noncomputable section
namespace DBox
open Finset
open scoped Classical

def mix (k : ℕ → ℝ) (x : ℝ) :=
  k ⌊|x|⌋₊ + frac |x| * (k (⌊|x|⌋₊+1) - k ⌊|x|⌋₊)

lemma mix_nonneg {k : ℕ → ℝ} (hk : ∀ i, 0 ≤ k i) (x : ℝ) : 0 ≤ mix k x := by
  obtain ⟨hl,hu⟩ := frac_bounds (abs_nonneg x)
  unfold mix
  nlinarith only [mul_nonneg hl (hk (⌊|x|⌋₊+1)),
    mul_nonneg (sub_nonneg.mpr hu.le) (hk ⌊|x|⌋₊)]

lemma mix_neg (k : ℕ → ℝ) (x : ℝ) : mix k (-x) = mix k x := by simp [mix]

lemma Quad.bin_pair {s} (q : Quad s 0 1) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : y ≤ x) (h1 : frac x ∈ s) (h2 : frac y ∈ s)
    (g : ℝ → ℝ) (k : ℕ → ℝ)
    (hg : ∀ t, 0 ≤ t → t < 1 → ∀ i : ℕ, bin x t = bin y t + i → g t = k i) :
    q.ev g = mix k (x-y) := by
  let l := ⌊x-y⌋₊
  let h := fun t => k l + (k (l+1)-k l) *
    (((bin x t:ℝ) - bin y t) - l)
  have he : q.ev g = q.ev h := by
    refine q.congr fun t ht hu => ?_
    rcases bin_order hx hy hxy ht hu with e|e
    · rw [hg t ht hu l e]
      unfold h; rw [e]; push_cast; unfold l; ring
    · rw [hg t ht hu (l+1) e]
      unfold h; rw [e]; push_cast; unfold l; ring
  rw [he]
  unfold h
  rw [q.add,q.const,q.mul,q.sub,q.sub,q.const,q.bin_ev h1,q.bin_ev h2]
  unfold mix frac l
  rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
  ring

lemma L_zero (m : ℕ) (rows : List Row) : L m rows 0 = 0 := by
  have he : cv m Row.F Row.G rows 0 = cv m Row.G Row.F rows 0 := by
    unfold cv
    congr 1
    exact List.map_congr_left fun p _ => by
      congr 1; unfold corr
      exact sum_congr rfl fun i _ => by simp [mul_comm]
  unfold L; rw [he]; ring

def form (m : ℕ) (rows : List Row) (u v x : ℝ) :=
  4*u*v*mix (K m rows) x + 2*(u+v)*mix (U m rows) x +
    2*(u-v)*sg x*mix (L m rows) x + mix (H m rows) x

lemma energy_floor {s} (q : Quad s 0 1) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : y ≤ x) (h1 : frac x ∈ s) (h2 : frac y ∈ s)
    {N m : ℕ} (hN : ∀ t, 0 ≤ t → t < 1 → bin x t + m < N)
    (rows : List Row) (u v : ℝ) :
    q.ev (fun t => energy m rows N u v (bin x t) (bin y t)) =
      form m rows u v (x-y) := by
  let k := fun i => 4*u*v*K m rows i + 2*(u+v)*U m rows i +
    2*(u-v)*L m rows i + H m rows i
  rw [q.bin_pair hx hy hxy h1 h2 _ k
    (fun t ht hu i he => energy_shift he (hN _ ht hu) rows u v)]
  rcases hxy.eq_or_lt with he|hl
  · subst y
    simp [form,mix,frac,k,L_zero,sg]
  · have h : sg (x-y) = 1 := by
      have hp := sub_pos.mpr hl
      simp [sg,hp,not_lt.mpr hp.le]
    unfold form mix k
    rw [h]; ring

lemma form_eq {s} (q : Quad s 0 1) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h1 : frac x ∈ s) (h2 : frac y ∈ s)
    {N m : ℕ} (hN : ∀ t, 0 ≤ t → t < 1 → bin x t + m < N)
    (hM : ∀ t, 0 ≤ t → t < 1 → bin y t + m < N)
    (rows : List Row) (u v : ℝ) :
    q.ev (fun t => energy m rows N u v (bin x t) (bin y t)) =
      form m rows u v (x-y) := by
  rcases le_total y x with h|h
  · exact energy_floor q hx hy h h1 h2 hN rows u v
  · rw [q.congr (g := fun t => energy m rows N v u (bin y t) (bin x t))
      (fun t _ _ => energy_symm _ _ _ _ _ _ _), energy_floor q hy hx h h2 h1 hM]
    unfold form
    rw [show y-x= -(x-y) by ring, sg_neg]
    simp only [mix_neg]
    ring

lemma Quad.pair_comm {s} (q : Quad s 0 1) {α : Type*} (I : Finset α)
    (f : ℝ → α → α → ℝ) :
    q.ev (fun t => pair I (f t)) = pair I (fun x y => q.ev (fun t => f t x y)) := by
  simp only [pair,av,div_eq_inv_mul,q.mul,q.sum]

lemma form_nonneg {α : Type*} (I : Finset α) (m : ℕ) (rows : List Row)
    (v : α → ℝ) (w : α → ℝ) (hw : ∀ x ∈ I, 0 ≤ w x) :
    0 ≤ pair I (fun x y => form m rows (v x) (v y) (w x-w y)) := by
  let s := I.image (fun i => frac (w i))
  have hs : ∀ x ∈ s, 0 ≤ x ∧ x < 1 := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact frac_bounds (hw i hi)
  obtain ⟨q⟩ := quadrature s 0 1 (by norm_num) hs
  let N := I.sup (fun i => ⌊w i⌋₊) + m + 2
  have hN : ∀ i ∈ I, ∀ t, 0 ≤ t → t < 1 → bin (w i) t + m < N := by
    intro i hi t _ _
    have hb := Finset.le_sup (f:=fun i => ⌊w i⌋₊) hi
    unfold N bin
    split <;> omega
  have hp := q.pos (fun t => pair I (fun x y =>
        energy m rows N (v x) (v y) (bin (w x) t) (bin (w y) t)))
      (fun t _ _ => energy_nonneg I m rows N v (fun x => bin (w x) t))
  rw [q.pair_comm] at hp
  refine hp.trans_eq (pair_congr fun x hx y hy => ?_)
  exact form_eq q (hw x hx) (hw y hy) (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
    (hN _ hx) (hN _ hy) rows (v x) (v y)

end DBox
end

/- A quadratic certificate on both endpoints of every interval controls the interpolated energy. -/
noncomputable section
namespace DBox
open Finset
open scoped Classical

def coeff (m r : ℕ) : ℝ :=
  if m = 3 then (if r=3 then 479/1000 else 453/1000)
  else if m = 4 then 405/1000 else 39/100

def Certified (m r : ℕ) (rows : List Row) : Prop :=
  ∀ t ≤ m, 0 < K m rows t ∧
   ∀ l, l ≤ t → t ≤ l+1 →
    0 ≤ K m rows t * (6*coeff m r*bv r l/r - K m rows t/3-H m rows t) -
      (L m rows t+(r:ℝ)*gap m l)^2

lemma corr_tail {m t : ℕ} (ht : m < t) (f g : ℕ → ℝ) : corr m f g t = 0 := by
  simp [corr, Nat.sub_eq_zero_of_le ht]

lemma cv_tail {m t : ℕ} (ht : m < t) (rows : List Row) (F G : Row → ℕ → ℝ) :
    cv m F G rows t = 0 := by
  induction rows with
  | nil => simp [cv]
  | cons p rows ih =>
    unfold cv at *
    simp [corr_tail ht]

lemma cert_nn {m r : ℕ} {rows : List Row} (hc : Certified m r rows) :
    ∀ t, 0 ≤ K m rows t := by
  intro t
  rcases le_or_gt t m with ht|ht
  · exact (hc t ht).1.le
  · exact (cv_tail ht _ _ _).ge

lemma cert_cut {m r : ℕ} {rows : List Row} (hc : Certified m r rows)
    (hr : r = m ∨ r = m+1) (t l : ℕ) (h : l ≤ t) (h' : t ≤ l+1) (z : ℝ) :
    (1/3-z^2)*K m rows t + 2*z*(L m rows t + r * gap m l) + H m rows t ≤
      6*coeff m r*bv r l/r := by
  rcases le_or_gt t m with ht|ht
  · obtain ⟨hp,he⟩ := hc t ht
    apply (mul_le_mul_iff_right₀ hp).mp
    nlinarith only [he l h h', sq_nonneg (z*K m rows t-(L m rows t + r*gap m l))]
  · have hb : ∀ n ≤ m+1, qv n l = 0 ∧ bv n l = 0 := by
      intro n hn
      have hh : n-l = 0 ∨ n-l=1 := by omega
      rcases hh with hh|hh <;> simp [qv,bv,cb,cq,hh]
    have hr' : r ≤ m+1 := by omega
    simp [K,H,L,cv_tail ht,gap,(hb r hr').2,(hb m (by omega)).1,(hb (m+1) le_rfl).1]

lemma cert_mix {m r : ℕ} {rows : List Row} (hc : Certified m r rows)
    (hr : r = m ∨ r = m+1) (x z : ℝ) :
    (1/3-z^2)*mix (K m rows) x + 2*z*(mix (L m rows) x + r * gap m ⌊|x|⌋₊) +
    mix (H m rows) x ≤ 6*coeff m r*bv r ⌊|x|⌋₊/r := by
  obtain ⟨hl,hu⟩ := frac_bounds (abs_nonneg x)
  have he := cert_cut hc hr ⌊|x|⌋₊ ⌊|x|⌋₊ le_rfl (Nat.le_succ _) z
  have he' := cert_cut hc hr (⌊|x|⌋₊+1) ⌊|x|⌋₊ (Nat.le_succ _) le_rfl z
  unfold mix
  linarith only [mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hu.le),
    mul_le_mul_of_nonneg_left he' hl]

end DBox
end

/- Project the off-diagonal finite difference onto one arbitrary test vector. -/
noncomputable section
namespace DBox
open Finset
open scoped Classical

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma weighted {w : ι → ℝ} (hw : Good w) (j : ι) (q : ι → ℕ)
    (v : ι → ℝ) (hv : (∑ i, (v i * (q i:ℝ))^2) ≤ 1) (m : ℕ) (rows : List Row)
    (hk : ∀ t, 0 ≤ K m rows t) :
    0 ≤ pair (box q) (fun x y =>
       (1/3-(test q v x-test q v y)^2)*mix (K m rows) (scale w j x-scale w j y) +
       2*(test q v x-test q v y)*sg (scale w j x-scale w j y)*
         mix (L m rows) (scale w j x-scale w j y) +
       mix (H m rows) (scale w j x-scale w j y)) := by
  let k := fun x y => mix (K m rows) (scale w j x-scale w j y)
  let u := fun x y => mix (U m rows) (scale w j x-scale w j y)
  have kp : ∀ x y, 0 ≤ k x y := fun x y => mix_nonneg hk _
  have ks : ∀ i, Shifted k i := fun i => scale_shift (w:=w) j i _
  have us : ∀ i, Shifted u i := fun i => scale_shift (w:=w) j i _
  have h1 := test_plus_zero q v us
  have h2 := (test_plus_sq q v ks kp).trans
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hv (by norm_num))
      (pair_nonneg (fun x _ y _ => kp x y)))
  have hp := form_nonneg (box q) m rows (test q v) (scale w j) (fun x _ =>
    div_nonneg (sum_nonneg fun i _ => mul_nonneg (hw.1 i).le (by positivity)) (hw.1 j).le)
  refine le_trans (b := pair (box q) (fun x y =>
    form m rows (test q v x) (test q v y) (scale w j x - scale w j y) +
    ((1/3)*k x y - (test q v x + test q v y)^2*k x y) -
    2*((test q v x + test q v y)*u x y))) ?_ ?_
  · rw [pair_sub,pair_add,pair_sub,mul_pair,mul_pair,h1]
    linarith
  · exact le_of_eq (pair_congr fun x _ y _ => by unfold form k u; ring)

lemma scale_sq {w : ι → ℝ} (hw : Good w) (j : ι) (x y : ι → ℕ)
    (f : (ι → ℕ) → ℝ) :
    ((f x-f y)*sg (scale w j x-scale w j y))^2=(f x-f y)^2 := by
  rcases lt_trichotomy (scale w j x) (scale w j y) with h|h|h
  · have hs : sg (scale w j x-scale w j y) = -1 := if_pos (sub_neg.mpr h)
    rw [hs]; ring
  · have e := hw.2 ((div_left_inj' (hw.1 j).ne').mp h)
    subst y; simp
  · have hs : sg (scale w j x-scale w j y) = 1 := by
      have hh := sub_pos.mpr h
      simp [sg,hh,not_lt.mpr hh.le]
    rw [hs]; ring

lemma dual_pair {w : ι → ℝ} (hw : Good w) (j : ι) (q : ι → ℕ)
    (v : ι → ℝ) (hv : (∑ i, (v i * (q i:ℝ))^2) ≤ 1)
    {m r : ℕ} {rows : List Row} (hc : Certified m r rows) (hr : r = m ∨ r = m+1) :
    2*(r:ℝ)*pair (box q) (fun x y =>
        (test q v x-test q v y) * sg (scale w j x-scale w j y) * gap m (level w j x y)) ≤
      (6 * coeff m r / r)*pair (box q) (fun x y => bv r (level w j x y)) := by
  have he := weighted hw j q v hv m rows (cert_nn hc)
  refine le_trans (le_add_of_nonneg_right he) ?_
  rw [← mul_pair, ← pair_add, ← mul_pair]
  refine pair_mono fun x _ y _ => ?_
  have h := cert_mix hc hr (scale w j x-scale w j y)
    ((test q v x-test q v y)*sg (scale w j x-scale w j y))
  rw [scale_sq hw j x y (test q v)] at h
  unfold level
  rw [div_mul_eq_mul_div]
  linarith only [h]

def off (w : ι → ℝ) (r : ι → ℕ) (j : ι) (m : ℕ) (i : ι) :=
  if i=j then 0 else delta w r j m i

lemma test_delta {w : ι → ℝ} (hw : Good w) (j : ι) (r : ι → ℕ) (v : ι → ℝ)
    {m : ℕ} (hm : 0 < m) :
    pair (box (drop r j)) (fun x y =>
      (test (drop r j) v x-test (drop r j) v y) * sg (scale w j x-scale w j y) *
      gap m (level w j x y)) = -∑ i, v i * off w r j m i := by
  unfold test
  simp only [← sum_sub_distrib,sum_mul,pair_sum]
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i=j
  · subst i
    simp only [off,if_true,mul_zero,neg_zero]
    have hz : pair (box (drop r j)) (fun _ _ => 0) = 0 := by simp [pair,av_zero]
    refine Eq.trans ?_ hz
    refine pair_congr fun x hx y hy => ?_
    simp only [cen,drop_mem hx,drop_mem hy,sub_self,zero_mul]
  · rw [off, if_neg hi,delta_other hw r hm hi, mul_neg,neg_neg,← mul_pair]
    exact pair_congr fun x _ y _ => by unfold cen diff; ring

lemma off_proj {w : ι → ℝ} (hw : Good w) (j : ι) {r : ι → ℕ} (hr : ∀ i, 0 < r i)
    (v : ι → ℝ) (hv : (∑ i, (v i * (drop r j i:ℝ))^2) ≤ 1)
    {m : ℕ} (hm : 0 < m) {rows : List Row} (hc : Certified m (r j) rows)
    (hj : r j = m ∨ r j = m+1) :
    (∑ i, v i * off w r j m i) ≤ coeff m (r j)*3*bias w r j / (r j:ℝ)^2 := by
  have hv' : (∑ i, ((-v) i * (drop r j i:ℝ))^2) ≤ 1 := by
    simpa [neg_mul] using hv
  have h := dual_pair hw j (drop r j) (-v) hv' hc hj
  rw [test_delta hw j r (-v) hm,← bias_own hw] at h
  simp only [Pi.neg_apply,neg_mul,sum_neg_distrib,neg_neg] at h
  have hp : (0:ℝ) < r j := by exact_mod_cast hr j
  field_simp at h ⊢
  linarith only [h]

end DBox
end

/- Integer reflection of the small-side certificate inequalities, including the scale factors. -/
noncomputable section
namespace DBox
open Finset
open scoped Classical

def rline (d : ℕ) (u : List ℤ) (m : ℕ) : Row :=
  ⟨fun i => (u[i]?.getD 0 : ℤ), fun i => (u[m+1+i]?.getD 0 : ℤ),
    1/(d:ℝ)^2, by positivity⟩

def stack (d m : ℕ) (w : List (List ℤ)) := w.map (fun u => rline d u m)

def dotZ (w : List ℤ) (s t : ℕ) : ℕ → ℤ
  | 0 => 0
  | n+1 => dotZ w s t n + w[s+n]?.getD 0 * w[t+n]?.getD 0

def cvZ (m t a b : ℕ) (w : List (List ℤ)) : ℤ :=
  (w.map (fun u => dotZ u a (b+t) (m+1-t))).sum

lemma dotZ_sum (w : List ℤ) (s t n : ℕ) :
    (dotZ w s t n:ℝ) = ∑ i ∈ range n, (↑(w[s+i]?.getD 0 : ℤ) : ℝ) * (w[t+i]?.getD 0 : ℤ) := by
  induction n with
  | zero => simp [dotZ]
  | succ n ih =>
    rw [dotZ, Int.cast_add, ih, sum_range_succ, Int.cast_mul]

lemma cvZ_eq (d m t a b : ℕ) (w : List (List ℤ)) (f g : Row → ℕ → ℝ)
    (hf : ∀ u i, f (rline d u m) i = (u[a+i]?.getD 0 : ℤ))
    (hg : ∀ u i, g (rline d u m) i = (u[b+i]?.getD 0 : ℤ)) :
    cv m f g (stack d m w) t = (cvZ m t a b w:ℝ) / (d:ℝ)^2 := by
  induction w with
  | nil => simp [cv,stack,cvZ]
  | cons u w ih =>
    simp only [cv,stack,cvZ,List.map_cons,List.sum_cons,Int.cast_add,add_div] at *
    rw [ih, dotZ_sum]
    congr 1
    rw [show (rline d u m).w = 1/(d:ℝ)^2 by rfl, one_div, inv_mul_eq_div, corr]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [hf,hg,show b+t+i=b+(i+t) by omega]

def kc (m t : ℕ) (w : List (List ℤ)) := cvZ m t 0 0 w
def hcZ (m t : ℕ) (w : List (List ℤ)) := cvZ m t (m+1) (m+1) w
def lc (m t : ℕ) (w : List (List ℤ)) := cvZ m t 0 (m+1) w - cvZ m t (m+1) 0 w

lemma cvZ_K (d m t : ℕ) (w : List (List ℤ)) :
    K m (stack d m w) t = (kc m t w:ℝ)/(d:ℝ)^2 :=
  cvZ_eq _ _ _ _ _ _ _ _ (by intros; simp [rline]) (by intros; simp [rline])

lemma cvZ_H (d m t : ℕ) (w : List (List ℤ)) :
    H m (stack d m w) t = (hcZ m t w:ℝ)/(d:ℝ)^2 :=
  cvZ_eq _ _ _ _ _ _ _ _ (by intros; rfl) (by intros; rfl)

lemma cvZ_L (d m t : ℕ) (w : List (List ℤ)) :
    L m (stack d m w) t = (lc m t w:ℝ)/(2*(d:ℝ)^2) := by
  unfold L lc
  rw [cvZ_eq d m t 0 (m+1) _ _ _ (by intros; simp [rline]) (by intros; rfl),
    cvZ_eq d m t (m+1) 0 _ _ _ (by intros; rfl) (by intros; simp [rline]),
    Int.cast_sub]
  ring

def goodZ (m r c d l k h z : ℤ) : Bool :=
  let T := m^2*(m+1)^2
  let G := (m-l)*((2*m+1)*l+(m+1))
  let V := (r-l)*(r-l-1)*(r+2*l+1)
  decide (3000*r^3*(z*T+2*d^2*r*G)^2 ≤ 4*k*(6*c*V*d^2-1000*r^3*(k+3*h))*T^2)

def runZ (m r c d : ℕ) (w : List (List ℤ)) : ℕ → Bool
  | 0 => true
  | t+1 =>
    let k := kc m t w
    let h := hcZ m t w
    let z := lc m t w
    runZ m r c d w t && decide (0 < k) &&
      goodZ m r c d t k h z && goodZ m r c d (↑(t-1:ℕ)) k h z

lemma runZ_at {m r c d n : ℕ} {w : List (List ℤ)} (he : runZ m r c d w n = true)
    (t : ℕ) (ht : t < n) :
    0 < kc m t w ∧ ∀ l : ℕ, l ≤ t → t ≤ l+1 →
    goodZ m r c d l (kc m t w) (hcZ m t w) (lc m t w) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [runZ,Bool.and_eq_true,decide_eq_true_eq] at he
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ ht) with hh|hh
    · exact ih he.1.1.1 hh
    · subst t
      refine ⟨he.1.1.2,fun l hl hu => ?_⟩
      rcases (show l=n ∨ l=n-1 by omega) with e|e
      · rw [e]; exact he.1.2
      · rw [e]; exact he.2

lemma gap_eq {m l : ℕ} (h : l ≤ m) :
    gap m l = ((m:ℝ)-l)*((2*m+1)*(l:ℝ)+(m+1)) / ((m:ℝ)^2*(m+1)^2) := by
  rcases Nat.eq_zero_or_pos m with e|p
  · subst m; simp [gap,qv,cq, show l=0 by omega]
  rw [gap,qv_of_le (Nat.le_succ_of_le h),qv_of_le h,Nat.cast_succ]
  have hm : (0:ℝ) < m := by exact_mod_cast p
  field_simp
  ring

set_option maxHeartbeats 2600000 in
lemma goodZ_real {m r c d l : ℕ} (hm : 0 < m) (hr : m ≤ r) (hd : 0 < d)
    (hl : l ≤ m) (hc : coeff m r = (c:ℝ)/1000) {k h z : ℤ}
    (he : goodZ m r c d l k h z = true) :
    0 ≤ ((k:ℝ)/(d:ℝ)^2) *
      (6*coeff m r*bv r l/r - ((k:ℝ)/(d:ℝ)^2)/3-(h:ℝ)/(d:ℝ)^2) -
      ((z:ℝ)/(2*(d:ℝ)^2)+(r:ℝ)*gap m l)^2 := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hr' : (0:ℝ) < r := by exact_mod_cast hm.trans_le hr
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  simp only [goodZ,decide_eq_true_eq] at he
  have he' := (Int.cast_le (R:=ℝ)).mpr he
  push_cast at he'
  rw [hc,bv_of_le (hl.trans hr),gap_eq hl]
  field_simp
  linarith only [he']

lemma cert_small (m r c d : ℕ) (w : List (List ℤ)) (hm : 0 < m)
    (hr : m ≤ r) (hd : 0 < d) (hc : coeff m r = (c:ℝ)/1000)
    (he : runZ m r c d w (m+1) = true) : Certified m r (stack d m w) := by
  intro t ht
  obtain ⟨hk,hu⟩ := runZ_at he t (Nat.lt_succ_iff.mpr ht)
  rw [cvZ_K]
  refine ⟨by positivity, fun l h1 h2 => ?_⟩
  rw [cvZ_H,cvZ_L]
  exact goodZ_real hm hr hd (h1.trans ht) hc (hu l h1 h2)

end DBox
end

noncomputable section
namespace DBox

/- Exact rational packet data, note 2462759 by @NotAnonymous33.
   Every integer inequality is checked here. -/

def table_3_0 : List (List ℤ) := [[-212, 129, 129, -212, 83, 19, -19, -83], [-435, -393, -393, -435, -471, -150, 150, 471]]

set_option maxHeartbeats 3000000 in
lemma finite_3_0 : ∃ rows, Certified 3 3 rows := by
  exact ⟨_, cert_small 3 3 479 1000 table_3_0 (by decide)
    (by decide) (by decide) (by norm_num [coeff]) (by decide +kernel)⟩

def table_3_1 : List (List ℤ) := [[-213, 86, 86, -213, 182, 7, -7, -182], [-516, -407, -407, -516, -406, -86, 86, 406]]

set_option maxHeartbeats 3000000 in
lemma finite_3_1 : ∃ rows, Certified 3 4 rows := by
  exact ⟨_, cert_small 3 4 453 1000 table_3_1 (by decide)
    (by decide) (by decide) (by norm_num [coeff]) (by decide +kernel)⟩

def table_4_0 : List (List ℤ) := [[-174, 11, 111, 11, -174, 108, -2, 0, 2, -108], [-415, -292, -416, -292, -415, -431, -169, 0, 169, 431]]

set_option maxHeartbeats 3000000 in
lemma finite_4_0 : ∃ rows, Certified 4 4 rows := by
  exact ⟨_, cert_small 4 4 405 1000 table_4_0 (by decide)
    (by decide) (by decide) (by norm_num [coeff]) (by decide +kernel)⟩

def table_4_1 : List (List ℤ) := [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [-180, 8, 94, 8, -180, 158, -3, 0, 3, -158], [-463, -371, -413, -371, -463, -390, -143, 0, 143, 390]]

set_option maxHeartbeats 3000000 in
lemma finite_4_1 : ∃ rows, Certified 4 5 rows := by
  exact ⟨_, cert_small 4 5 405 1000 table_4_1 (by decide)
    (by decide) (by decide) (by norm_num [coeff]) (by decide +kernel)⟩

def table_5_0 : List (List ℤ) := [[-18, 1, 6, 6, 1, -18, 12, 0, 0, 0, 0, -12], [-39, -33, -31, -31, -33, -39, -41, -18, -8, 8, 18, 41]]

set_option maxHeartbeats 3000000 in
lemma finite_5_0 : ∃ rows, Certified 5 5 rows := by
  exact ⟨_, cert_small 5 5 390 100 table_5_0 (by decide)
    (by decide) (by decide) (by norm_num [coeff]) (by decide +kernel)⟩

def table_5_1 : List (List ℤ) := [[-18, 1, 5, 5, 1, -18, 14, 0, 0, 0, 0, -14], [-42, -38, -33, -33, -38, -42, -38, -17, -6, 6, 17, 38]]

set_option maxHeartbeats 3000000 in
lemma finite_5_1 : ∃ rows, Certified 5 6 rows := by
  exact ⟨_, cert_small 5 6 390 100 table_5_1 (by decide)
    (by decide) (by decide) (by norm_num [coeff]) (by decide +kernel)⟩

def table_6_0 : List (List ℤ) := [[-19, 2, 3, 4, 3, 2, -19, 12, 0, 0, 0, 0, 0, -12], [-37, -35, -24, -29, -24, -35, -37, -40, -19, -13, 0, 13, 19, 40]]

set_option maxHeartbeats 3000000 in
lemma finite_6_0 : ∃ rows, Certified 6 6 rows := by
  exact ⟨_, cert_small 6 6 390 100 table_6_0 (by decide)
    (by decide) (by decide) (by norm_num [coeff]) (by decide +kernel)⟩

def table_6_1 : List (List ℤ) := [[-19, 2, 3, 4, 3, 2, -19, 14, 0, 0, 0, 0, 0, -14], [-39, -38, -26, -33, -26, -38, -39, -37, -18, -11, 0, 11, 18, 37]]

set_option maxHeartbeats 3000000 in
lemma finite_6_1 : ∃ rows, Certified 6 7 rows := by
  exact ⟨_, cert_small 6 7 390 100 table_6_1 (by decide)
    (by decide) (by decide) (by norm_num [coeff]) (by decide +kernel)⟩

def table_7_0 : List (List ℤ) := [[-20, 3, 2, 3, 3, 2, 3, -20, 13, 0, 0, 0, 0, 0, 0, -13], [-35, -35, -24, -26, -26, -24, -35, -35, -39, -19, -13, -6, 6, 13, 19, 39]]

set_option maxHeartbeats 3000000 in
lemma finite_7_0 : ∃ rows, Certified 7 7 rows := by
  exact ⟨_, cert_small 7 7 390 100 table_7_0 (by decide)
    (by decide) (by decide) (by norm_num [coeff]) (by decide +kernel)⟩

def table_7_1 : List (List ℤ) := [[-20, 2, 1, 3, 3, 1, 2, -20, 15, 0, 0, 0, 0, 0, 0, -15], [-37, -38, -27, -28, -28, -27, -38, -37, -37, -18, -13, -5, 5, 13, 18, 37]]

set_option maxHeartbeats 3000000 in
lemma finite_7_1 : ∃ rows, Certified 7 8 rows := by
  exact ⟨_, cert_small 7 8 390 100 table_7_1 (by decide)
    (by decide) (by decide) (by norm_num [coeff]) (by decide +kernel)⟩

def table_8_0 : List (List ℤ) := [[-20, 3, 1, 2, 2, 2, 1, 3, -20, 13, 0, 0, 0, 0, 0, 0, 0, -13], [-33, -35, -26, -22, -24, -22, -26, -35, -33, -38, -19, -14, -10, 0, 10, 14, 19, 38]]

set_option maxHeartbeats 3000000 in
lemma finite_8_0 : ∃ rows, Certified 8 8 rows := by
  exact ⟨_, cert_small 8 8 390 100 table_8_0 (by decide)
    (by decide) (by decide) (by norm_num [coeff]) (by decide +kernel)⟩

def table_8_1 : List (List ℤ) := [[-20, 2, 1, 2, 3, 2, 1, 2, -20, 14, 0, 0, 0, 0, 0, 0, 0, -14], [-35, -37, -28, -23, -26, -23, -28, -37, -35, -36, -18, -14, -9, 0, 9, 14, 18, 36]]

set_option maxHeartbeats 3000000 in
lemma finite_8_1 : ∃ rows, Certified 8 9 rows := by
  exact ⟨_, cert_small 8 9 390 100 table_8_1 (by decide)
    (by decide) (by decide) (by norm_num [coeff]) (by decide +kernel)⟩

def table_9_0 : List (List ℤ) := [[-21, 3, 1, 2, 1, 1, 2, 1, 3, -21, 12, 0, 0, 0, 0, 0, 0, 0, 0, -12], [-31, -34, -27, -20, -22, -22, -20, -27, -34, -31, -37, -19, -15, -11, -4, 4, 11, 15, 19, 37]]

set_option maxHeartbeats 3000000 in
lemma finite_9_0 : ∃ rows, Certified 9 9 rows := by
  exact ⟨_, cert_small 9 9 390 100 table_9_0 (by decide)
    (by decide) (by decide) (by norm_num [coeff]) (by decide +kernel)⟩

def table_9_1 : List (List ℤ) := [[-21, 2, 1, 1, 2, 2, 1, 1, 2, -21, 14, 0, 0, 0, 0, 0, 0, 0, 0, -14], [-33, -36, -29, -21, -24, -24, -21, -29, -36, -33, -35, -18, -14, -11, -4, 4, 11, 14, 18, 35]]

set_option maxHeartbeats 3000000 in
lemma finite_9_1 : ∃ rows, Certified 9 10 rows := by
  exact ⟨_, cert_small 9 10 390 100 table_9_1 (by decide)
    (by decide) (by decide) (by norm_num [coeff]) (by decide +kernel)⟩

def table_10_0 : List (List ℤ) := [[-21, 2, 2, 1, 1, 1, 1, 1, 2, 2, -21, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, -12], [-30, -33, -27, -20, -20, -20, -20, -20, -27, -33, -30, -36, -19, -15, -11, -8, 0, 8, 11, 15, 19, 36]]

set_option maxHeartbeats 3000000 in
lemma finite_10_0 : ∃ rows, Certified 10 10 rows := by
  exact ⟨_, cert_small 10 10 390 100 table_10_0 (by decide)
    (by decide) (by decide) (by norm_num [coeff]) (by decide +kernel)⟩

def table_10_1 : List (List ℤ) := [[-21, 2, 2, 1, 1, 2, 1, 1, 2, 2, -21, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, -14], [-31, -35, -29, -22, -21, -22, -21, -22, -29, -35, -31, -35, -18, -14, -11, -7, 0, 7, 11, 14, 18, 35]]

set_option maxHeartbeats 3000000 in
lemma finite_10_1 : ∃ rows, Certified 10 11 rows := by
  exact ⟨_, cert_small 10 11 390 100 table_10_1 (by decide)
    (by decide) (by decide) (by norm_num [coeff]) (by decide +kernel)⟩

def table_11_0 : List (List ℤ) := [[-21, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, -21, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -12], [-29, -32, -28, -22, -18, -19, -19, -18, -22, -28, -32, -29, -35, -19, -15, -11, -9, -3, 3, 9, 11, 15, 19, 35]]

set_option maxHeartbeats 3000000 in
lemma finite_11_0 : ∃ rows, Certified 11 11 rows := by
  exact ⟨_, cert_small 11 11 390 100 table_11_0 (by decide)
    (by decide) (by decide) (by norm_num [coeff]) (by decide +kernel)⟩

def table_11_1 : List (List ℤ) := [[-21, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, -21, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -13], [-30, -34, -29, -23, -19, -21, -21, -19, -23, -29, -34, -30, -34, -18, -15, -11, -9, -3, 3, 9, 11, 15, 18, 34]]

set_option maxHeartbeats 3000000 in
lemma finite_11_1 : ∃ rows, Certified 11 12 rows := by
  exact ⟨_, cert_small 11 12 390 100 table_11_1 (by decide)
    (by decide) (by decide) (by norm_num [coeff]) (by decide +kernel)⟩

lemma table_small {m r : ℕ} (hm : 3 ≤ m) (hM : m < 12)
    (hr : r = m ∨ r = m+1) : ∃ rows, Certified m r rows := by
  interval_cases m
  · rcases hr with e|e <;> subst r
    · exact finite_3_0
    · exact finite_3_1
  · rcases hr with e|e <;> subst r
    · exact finite_4_0
    · exact finite_4_1
  · rcases hr with e|e <;> subst r
    · exact finite_5_0
    · exact finite_5_1
  · rcases hr with e|e <;> subst r
    · exact finite_6_0
    · exact finite_6_1
  · rcases hr with e|e <;> subst r
    · exact finite_7_0
    · exact finite_7_1
  · rcases hr with e|e <;> subst r
    · exact finite_8_0
    · exact finite_8_1
  · rcases hr with e|e <;> subst r
    · exact finite_9_0
    · exact finite_9_1
  · rcases hr with e|e <;> subst r
    · exact finite_10_0
    · exact finite_10_1
  · rcases hr with e|e <;> subst r
    · exact finite_11_0
    · exact finite_11_1

end DBox
end

/- The two analytic rows for all sides m ≥ 12, and their exact correlations. -/
noncomputable section
namespace DBox
open Finset
open scoped Classical

def flatG (m i : ℕ) := (5:ℝ)/(4*((m:ℝ)+1))*((m:ℝ)-2*i)
def spike (m i : ℕ) : ℝ := (if i=0 then 1 else 0) - (if i=m then 1 else 0)

def longRows (m : ℕ) : List Row :=
  [⟨fun _ => 1, flatG m, 17/(20*((m:ℝ)+1)),by positivity⟩,
   ⟨fun _ => 0, spike m, 17/(60*((m:ℝ)+1)),by positivity⟩]

def kval (m t : ℝ) := 17*(m+1-t)/(20*(m+1))
def lval (m t : ℝ) := -5*t*kval m t/(4*(m+1))
def hval (m t s : ℝ) :=
  25*kval m t*((m+1-t)^2-1-3*t^2)/(48*(m+1)^2) + 17*s/(60*(m+1))
def spikeVal (m t : ℕ) : ℝ := if t=0 then 2 else if t=m then -1 else 0

lemma long_K {m t : ℕ} (ht : t ≤ m) :
    K m (longRows m) t = kval m t := by
  simp [K,cv,longRows,corr,Nat.cast_sub (Nat.le_succ_of_le ht),kval]
  ring

lemma flat_diff (m t : ℕ) :
    corr m (fun _ => 1) (flatG m) t - corr m (flatG m) (fun _ => 1) t =
    (↑(m+1-t):ℝ)*(-(5:ℝ)*t/(2*((m:ℝ)+1))) := by
  unfold corr
  rw [← sum_sub_distrib]
  calc
    _ = ∑ _i ∈ range (m+1-t), (-(5:ℝ)*t/(2*((m:ℝ)+1))) := by
      refine sum_congr rfl fun i _ => ?_
      unfold flatG; push_cast; field_simp; ring
    _ = _ := by simp

lemma long_L {m t : ℕ} (ht : t ≤ m) :
    L m (longRows m) t = lval m t := by
  have h := flat_diff m t
  rw [Nat.cast_sub (Nat.le_succ_of_le ht),Nat.cast_succ] at h
  have h0 : ∀ f : ℕ → ℝ, corr m (fun _ => 0) f t = 0 := by intro f; simp [corr]
  have h1 : ∀ f : ℕ → ℝ, corr m f (fun _ => 0) t = 0 := by intro f; simp [corr]
  simp only [L,cv,longRows,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    h0,h1,mul_zero,add_zero,← mul_sub,h]
  unfold lval kval; field_simp; ring

lemma flat_square {m t : ℕ} (ht : t ≤ m) :
    corr m (flatG m) (flatG m) t =
      (5/(4*((m:ℝ)+1)))^2 * (((m:ℝ)+1-t)*(((m:ℝ)+1-t)^2-1)/3 -
        ((m:ℝ)+1-t)*t^2) := by
  have h : ∀ i : ℕ, flatG m i * flatG m (i+t) =
      (5/(4*((m:ℝ)+1)))^2 *
        ((2*(i:ℝ)-((↑(m+1-t):ℝ)-1))^2 - (t:ℝ)^2) := by
    intro i
    unfold flatG
    rw [Nat.cast_sub (Nat.le_succ_of_le ht)]
    push_cast; ring
  unfold corr
  simp only [h, ← mul_sum,sum_sub_distrib,sum_center_sq,sum_const,card_range,nsmul_eq_mul]
  rw [Nat.cast_sub (Nat.le_succ_of_le ht),Nat.cast_succ]

lemma spike_square {m t : ℕ} (hm : 0 < m) (ht : t ≤ m) :
    corr m (spike m) (spike m) t = spikeVal m t := by
  unfold corr spikeVal
  split
  next h =>
    subst t
    have hh : ∀ i, spike m i * spike m (i+0) =
        (if i=0 then (1:ℝ) else 0)+(if i=m then 1 else 0) := by
      intro i
      unfold spike
      simp only [add_zero]
      split_ifs <;> first | ring1 | omega
    simp only [hh,sum_add_distrib]
    simp
    <;> ring
  next ht0 =>
    rw [sum_eq_single 0]
    · simp [spike,hm.ne,ht0]; split <;> ring
    · intro i hi hi0
      have hh := mem_range.mp hi
      have him : i ≠ m := by omega
      simp [spike,hi0,him]
    · intro hh
      exact False.elim (hh (mem_range.mpr (by omega)))

lemma long_H {m t : ℕ} (hm : 0 < m) (ht : t ≤ m) :
    H m (longRows m) t = hval m t (spikeVal m t) := by
  simp only [H,cv,longRows,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    flat_square ht,spike_square hm ht,add_zero]
  unfold hval kval
  field_simp
  ring

def pr (m r t l s : ℝ) :=
  kval m t * (6*(39/100)*((r-l)*(r-l-1)*(r+2*l+1)/(3*r^2))/r -
    kval m t/3-hval m t s) -
    (lval m t + r*((m-l)*((2*m+1)*l+(m+1))/(m^2*(m+1)^2)))^2

end DBox
end

noncomputable section
namespace DBox

/- Polynomial numerators, after substituting nonnegative variables.
   Rows 0,1,2,m are separated. For 3 ≤ t < m write t=x+3, m=x+y+4. -/

set_option maxHeartbeats 6000000 in
lemma poly000 (m t y : ℝ) (hy : 0 ≤ y)
    (hm : m = y + 12) (ht : t = 0) :
    0 ≤ pr m (m) t (t) (2) := by
  have hp : 0 < m := by linarith
  have he : pr m (m) t (t) (2) =
      (4403*y^7 + 341224*y^6 + 11017631*y^5 + 189812010*y^4 + 1842284400*y^3 + 9582511104*y^2 + 21199662432*y + 2457157248) / (96000*m^3*(m + 1)^4) := by
    unfold pr hval lval kval
    field_simp
    rw [hm,ht]
    ring
  rw [he]
  positivity

set_option maxHeartbeats 6000000 in
lemma poly001 (m t y : ℝ) (hy : 0 ≤ y)
    (hm : m = y + 12) (ht : t = 1) :
    0 ≤ pr m (m) t (t) (0) := by
  have hp : 0 < m := by linarith
  have he : pr m (m) t (t) (0) =
      (4403*y^7 + 514556*y^6 + 23239773*y^5 + 548719788*y^4 + 7461267840*y^3 + 59055593952*y^2 + 253515034560*y + 457102851840) / (96000*m^3*(m + 1)^4) := by
    unfold pr hval lval kval
    field_simp
    rw [hm,ht]
    ring
  rw [he]
  positivity

set_option maxHeartbeats 6000000 in
lemma poly002 (m t y : ℝ) (hy : 0 ≤ y)
    (hm : m = y + 12) (ht : t = 2) :
    0 ≤ pr m (m) t (t) (0) := by
  have hp : 0 < m := by linarith
  have he : pr m (m) t (t) (0) =
      (4403*y^7 + 641648*y^6 + 31180287*y^5 + 752410750*y^4 + 10201132432*y^3 + 79379600832*y^2 + 332050409568*y + 579977979840) / (96000*m^3*(m + 1)^4) := by
    unfold pr hval lval kval
    field_simp
    rw [hm,ht]
    ring
  rw [he]
  positivity

set_option maxHeartbeats 6000000 in
lemma poly003 (m t x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hm : m = x + y + 4) (ht : t = x + 3) :
    0 ≤ pr m (m) t (t) (0) := by
  have hp : 0 < m := by linarith
  have he : pr m (m) t (t) (0) =
      (880*x^5*y^2 + 363520*x^5*y + 339520*x^5 + 147344*x^4*y^3 + 1041792*x^4*y^2 + 7076928*x^4*y + 5789440*x^4 + 441155*x^3*y^4 + 3701368*x^3*y^3 + 14589749*x^3*y^2 + 51770196*x^3*y + 37781860*x^3 + 448201*x^2*y^5 + 6253612*x^2*y^4 + 28297279*x^2*y^3 + 72759448*x^2*y^2 + 174103900*x^2*y + 114888880*x^2 + 157913*x*y^6 + 3752688*x*y^5 + 27770223*x*y^4 + 85246068*x*y^3 + 147245820*x*y^2 + 254249760*x*y + 153092800*x + 4403*y^7 + 522172*y^6 + 7325285*y^5 + 38515376*y^4 + 86735780*y^3 + 92332880*y^2 + 105052800*y + 57760000) / (96000*m^3*(m + 1)^4) := by
    unfold pr hval lval kval
    field_simp
    rw [hm,ht]
    ring
  rw [he]
  positivity

set_option maxHeartbeats 6000000 in
lemma poly004 (m t y : ℝ) (hy : 0 ≤ y)
    (hm : m = y + 12) (ht : t = y + 12) :
    0 ≤ pr m (m) t (t) (-1) := by
  have hp : 0 < m := by linarith
  have he : pr m (m) t (t) (-1) =
      (0) / (96000*m^3*(m + 1)^4) := by
    unfold pr hval lval kval
    field_simp
    rw [hm,ht]
    ring
  rw [he]
  positivity

set_option maxHeartbeats 6000000 in
lemma poly011 (m t y : ℝ) (hy : 0 ≤ y)
    (hm : m = y + 12) (ht : t = 1) :
    0 ≤ pr m (m) t (t - 1) (0) := by
  have hp : 0 < m := by linarith
  have he : pr m (m) t (t - 1) (0) =
      (4403*y^7 + 514556*y^6 + 23981661*y^5 + 593636844*y^4 + 8548223808*y^3 + 72197117280*y^2 + 332894361600*y + 648740731392) / (96000*m^3*(m + 1)^4) := by
    unfold pr hval lval kval
    field_simp
    rw [hm,ht]
    ring
  rw [he]
  positivity

set_option maxHeartbeats 6000000 in
lemma poly012 (m t y : ℝ) (hy : 0 ≤ y)
    (hm : m = y + 12) (ht : t = 2) :
    0 ≤ pr m (m) t (t - 1) (0) := by
  have hp : 0 < m := by linarith
  have he : pr m (m) t (t - 1) (0) =
      (4403*y^7 + 641648*y^6 + 32664063*y^5 + 838557310*y^4 + 12195658768*y^3 + 102396090816*y^2 + 464423282400*y + 883496813760) / (96000*m^3*(m + 1)^4) := by
    unfold pr hval lval kval
    field_simp
    rw [hm,ht]
    ring
  rw [he]
  positivity

set_option maxHeartbeats 6000000 in
lemma poly013 (m t x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hm : m = x + y + 4) (ht : t = x + 3) :
    0 ≤ pr m (m) t (t - 1) (0) := by
  have hp : 0 < m := by linarith
  have he : pr m (m) t (t - 1) (0) =
      (880*x^5*y^2 + 3520*x^5*y + 3520*x^5 + 147344*x^4*y^3 + 703680*x^4*y^2 + 1046592*x^4*y + 457216*x^4 + 441155*x^3*y^4 + 4847032*x^3*y^3 + 16236725*x^3*y^2 + 20899476*x^3*y + 8569828*x^3 + 448201*x^2*y^5 + 8119276*x^2*y^4 + 50563903*x^2*y^3 + 134286232*x^2*y^2 + 154338844*x^2*y + 60478000*x^2 + 157913*x*y^6 + 4494576*x*y^5 + 44921199*x*y^4 + 206973300*x*y^3 + 465807804*x*y^2 + 487783200*x*y + 183102400*x + 4403*y^7 + 522172*y^6 + 9550949*y^5 + 73177328*y^4 + 282450788*y^3 + 566133200*y^2 + 551006400*y + 199024000) / (96000*m^3*(m + 1)^4) := by
    unfold pr hval lval kval
    field_simp
    rw [hm,ht]
    ring
  rw [he]
  positivity

set_option maxHeartbeats 6000000 in
lemma poly014 (m t y : ℝ) (hy : 0 ≤ y)
    (hm : m = y + 12) (ht : t = y + 12) :
    0 ≤ pr m (m) t (t - 1) (-1) := by
  have hp : 0 < m := by linarith
  have he : pr m (m) t (t - 1) (-1) =
      (24000*y^5 + 1440000*y^4 + 34560000*y^3 + 414720000*y^2 + 2488320000*y + 5971968000) / (96000*m^3*(m + 1)^4) := by
    unfold pr hval lval kval
    field_simp
    rw [hm,ht]
    ring
  rw [he]
  positivity

set_option maxHeartbeats 6000000 in
lemma poly100 (m t y : ℝ) (hy : 0 ≤ y)
    (hm : m = y + 12) (ht : t = 0) :
    0 ≤ pr m (m + 1) t (t) (2) := by
  have hp : 0 < m := by linarith
  have he : pr m (m + 1) t (t) (2) =
      (4403*y^8 + 394060*y^7 + 15112319*y^6 + 321958878*y^5 + 4115984520*y^4 + 31588856256*y^3 + 134927258880*y^2 + 248969829888*y + 9802930176) / (96000*m^4*(m + 1)^4) := by
    unfold pr hval lval kval
    field_simp
    rw [hm,ht]
    ring
  rw [he]
  positivity

set_option maxHeartbeats 6000000 in
lemma poly101 (m t y : ℝ) (hy : 0 ≤ y)
    (hm : m = y + 12) (ht : t = 1) :
    0 ≤ pr m (m + 1) t (t) (0) := by
  have hp : 0 < m := by linarith
  have he : pr m (m + 1) t (t) (0) =
      (4403*y^8 + 567392*y^7 + 29414445*y^6 + 827372136*y^5 + 14032684560*y^4 + 148281688896*y^3 + 958589739264*y^2 + 3478542243840*y + 5437668467712) / (96000*m^4*(m + 1)^4) := by
    unfold pr hval lval kval
    field_simp
    rw [hm,ht]
    ring
  rw [he]
  positivity

set_option maxHeartbeats 6000000 in
lemma poly102 (m t y : ℝ) (hy : 0 ≤ y)
    (hm : m = y + 12) (ht : t = 2) :
    0 ≤ pr m (m + 1) t (t) (0) := by
  have hp : 0 < m := by linarith
  have he : pr m (m + 1) t (t) (0) =
      (4403*y^8 + 694484*y^7 + 38880063*y^6 + 1126232818*y^5 + 19211203864*y^4 + 201386429568*y^3 + 1280346190464*y^2 + 4543114397184*y + 6918671324160) / (96000*m^4*(m + 1)^4) := by
    unfold pr hval lval kval
    field_simp
    rw [hm,ht]
    ring
  rw [he]
  positivity

set_option maxHeartbeats 6000000 in
lemma poly103 (m t x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hm : m = x + y + 4) (ht : t = x + 3) :
    0 ≤ pr m (m + 1) t (t) (0) := by
  have hp : 0 < m := by linarith
  have he : pr m (m + 1) t (t) (0) =
      (880*x^6*y^2 + 363520*x^6*y + 339520*x^6 + 148224*x^5*y^3 + 1430720*x^5*y^2 + 9704192*x^5*y + 7959296*x^5 + 588499*x^4*y^4 + 5398200*x^4*y^3 + 27980597*x^4*y^2 + 102983956*x^4*y + 75975140*x^4 + 889356*x^3*y^5 + 11785264*x^3*y^4 + 59434228*x^3*y^3 + 210740256*x^3*y^2 + 555826256*x^3*y + 376700480*x^3 + 606114*x^2*y^6 + 11820992*x^2*y^5 + 81459806*x^2*y^4 + 282308072*x^2*y^3 + 752267480*x^2*y^2 + 1599013376*x^2*y + 1016984960*x^2 + 162316*x*y^7 + 4906512*x*y^6 + 50055476*x*y^5 + 233994944*x*y^4 + 597914192*x*y^3 + 1240733504*x*y^2 + 2288440576*x*y + 1402004480*x + 4403*y^8 + 539784*y^7 + 9413973*y^6 + 67402468*y^5 + 236142052*y^4 + 448384384*y^3 + 712354688*y^2 + 1226650624*y + 755098624) / (96000*m^4*(m + 1)^4) := by
    unfold pr hval lval kval
    field_simp
    rw [hm,ht]
    ring
  rw [he]
  positivity

set_option maxHeartbeats 6000000 in
lemma poly104 (m t y : ℝ) (hy : 0 ≤ y)
    (hm : m = y + 12) (ht : t = y + 12) :
    0 ≤ pr m (m + 1) t (t) (-1) := by
  have hp : 0 < m := by linarith
  have he : pr m (m + 1) t (t) (-1) =
      (0) / (96000*m^4*(m + 1)^4) := by
    unfold pr hval lval kval
    field_simp
    rw [hm,ht]
    ring
  rw [he]
  positivity

set_option maxHeartbeats 6000000 in
lemma poly111 (m t y : ℝ) (hy : 0 ≤ y)
    (hm : m = y + 12) (ht : t = 1) :
    0 ≤ pr m (m + 1) t (t - 1) (0) := by
  have hp : 0 < m := by linarith
  have he : pr m (m + 1) t (t - 1) (0) =
      (4403*y^8 + 567392*y^7 + 30156333*y^6 + 881556072*y^5 + 15680138640*y^4 + 174971986176*y^3 + 1201581686784*y^2 + 4657186676736*y + 7817218965504) / (96000*m^4*(m + 1)^4) := by
    unfold pr hval lval kval
    field_simp
    rw [hm,ht]
    ring
  rw [he]
  positivity

set_option maxHeartbeats 6000000 in
lemma poly112 (m t y : ℝ) (hy : 0 ≤ y)
    (hm : m = y + 12) (ht : t = 2) :
    0 ≤ pr m (m + 1) t (t - 1) (0) := by
  have hp : 0 < m := by linarith
  have he : pr m (m + 1) t (t - 1) (0) =
      (4403*y^8 + 694484*y^7 + 40363839*y^6 + 1230913138*y^5 + 22279526680*y^4 + 249204650496*y^3 + 1698150273408*y^2 + 6483212195328*y + 10658485871616) / (96000*m^4*(m + 1)^4) := by
    unfold pr hval lval kval
    field_simp
    rw [hm,ht]
    ring
  rw [he]
  positivity

set_option maxHeartbeats 6000000 in
lemma poly113 (m t x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hm : m = x + y + 4) (ht : t = x + 3) :
    0 ≤ pr m (m + 1) t (t - 1) (0) := by
  have hp : 0 < m := by linarith
  have he : pr m (m + 1) t (t - 1) (0) =
      (880*x^6*y^2 + 3520*x^6*y + 3520*x^6 + 148224*x^5*y^3 + 732608*x^5*y^2 + 1151744*x^5*y + 558848*x^5 + 588499*x^4*y^4 + 6205752*x^4*y^3 + 20370677*x^4*y^2 + 25845652*x^4*y + 10438628*x^4 + 889356*x^3*y^5 + 14796592*x^3*y^4 + 86784820*x^3*y^3 + 219358560*x^3*y^2 + 238358864*x^3*y + 85275968*x^3 + 606114*x^2*y^6 + 14428544*x^2*y^5 + 128686622*x^2*y^4 + 546015080*x^2*y^3 + 1143722456*x^2*y^2 + 1102771136*x^2*y + 362709248*x^2 + 162316*x*y^7 + 5648400*x*y^6 + 72763892*x*y^5 + 464003072*x*y^4 + 1587588944*x*y^3 + 2886234560*x*y^2 + 2532633088*x*y + 784713728*x + 4403*y^8 + 539784*y^7 + 11639637*y^6 + 112059748*y^5 + 582430948*y^4 + 1717099840*y^3 + 2805219584*y^2 + 2286186496*y + 678338560) / (96000*m^4*(m + 1)^4) := by
    unfold pr hval lval kval
    field_simp
    rw [hm,ht]
    ring
  rw [he]
  positivity

set_option maxHeartbeats 6000000 in
lemma poly114 (m t y : ℝ) (hy : 0 ≤ y)
    (hm : m = y + 12) (ht : t = y + 12) :
    0 ≤ pr m (m + 1) t (t - 1) (-1) := by
  have hp : 0 < m := by linarith
  have he : pr m (m + 1) t (t - 1) (-1) =
      (24000*y^6 + 1749888*y^5 + 52769280*y^4 + 842526720*y^3 + 7511408640*y^2 + 35446947840*y + 69147426816) / (96000*m^4*(m + 1)^4) := by
    unfold pr hval lval kval
    field_simp
    rw [hm,ht]
    ring
  rw [he]
  positivity

end DBox
end

/- Exhaust the possible t and l using the polynomial certificates. -/
noncomputable section
namespace DBox

lemma positive_pr {m r t l : ℕ} (hm : 12 ≤ m) (hr : r = m ∨ r = m+1)
    (ht : t ≤ m) (hl : l ≤ t) (hk : t ≤ l+1) :
    0 ≤ pr m r t l (spikeVal m t) := by
  have hm' : (12:ℝ) ≤ m := by exact_mod_cast hm
  have hy : 0 ≤ (m:ℝ)-12 := by linarith
  by_cases h0 : t=0
  · have hl0 : l=0 := by omega
    subst t; subst l
    rw [spikeVal,if_pos rfl]
    rcases hr with hr|hr <;> subst r <;> push_cast
    · exact poly000 _ _ _ hy (by ring) rfl
    · exact poly100 _ _ _ hy (by ring) rfl
  rcases eq_or_lt_of_le ht with he|he
  · subst t
    rw [spikeVal, if_neg h0, if_pos rfl]
    rcases hr with hr|hr <;> subst r <;>
      rcases (show l=m ∨ l=m-1 by omega) with h|h <;> subst l
    · exact poly004 _ _ _ hy (by ring) (by linarith)
    · rw [Nat.cast_sub (show 1 ≤ m by omega)]; push_cast; exact poly014 _ _ _ hy (by ring) (by linarith)
    · push_cast; exact poly104 _ _ _ hy (by ring) (by linarith)
    · rw [Nat.cast_sub (show 1 ≤ m by omega)]; push_cast; exact poly114 _ _ _ hy (by ring) (by linarith)
  rw [spikeVal,if_neg h0,if_neg he.ne]
  rcases (show t=1 ∨ t=2 ∨ 3 ≤ t by omega) with h|h|h
  · subst t
    rcases hr with hr|hr <;> subst r <;>
      rcases (show l=1 ∨ l=0 by omega) with hh|hh <;>
      subst l <;> push_cast
    · exact poly001 _ _ _ hy (by ring) rfl
    · simpa only [sub_self] using poly011 (m:ℝ) 1 _ hy (by ring) rfl
    · exact poly101 _ _ _ hy (by ring) rfl
    · simpa only [sub_self] using poly111 (m:ℝ) 1 _ hy (by ring) rfl
  · subst t
    rcases hr with hr|hr <;> subst r <;>
      rcases (show l=2 ∨ l=1 by omega) with hh|hh <;>
      subst l <;> push_cast
    · exact poly002 _ _ _ hy (by ring) rfl
    · rw [show (1:ℝ) = 2-1 by norm_num]; exact poly012 _ _ _ hy (by ring) rfl
    · exact poly102 _ _ _ hy (by ring) rfl
    · simpa only [show (2:ℝ)-1=1 by norm_num] using poly112 (m:ℝ) 2 _ hy (by ring) rfl
  · have hx : 0 ≤ (t:ℝ)-3 := sub_nonneg.mpr (by exact_mod_cast h)
    have hy' : 0 ≤ (m:ℝ)-t-1 := by
      have hh : (t:ℝ)+1 ≤ m := by exact_mod_cast he
      linarith
    rcases hr with hr|hr <;> subst r <;>
      rcases (show l=t ∨ l=t-1 by omega) with hh|hh <;> subst l
    · exact poly003 _ _ _ _ hx hy' (by ring) (by ring)
    · rw [Nat.cast_sub (show 1 ≤ t by omega)]; push_cast; exact poly013 _ _ _ _ hx hy' (by ring) (by ring)
    · push_cast; exact poly103 _ _ _ _ hx hy' (by ring) (by ring)
    · rw [Nat.cast_sub (show 1 ≤ t by omega)]; push_cast; exact poly113 _ _ _ _ hx hy' (by ring) (by ring)

lemma table_long {m r : ℕ} (hm : 12 ≤ m) (hr : r = m ∨ r = m+1) :
    Certified m r (longRows m) := by
  intro t ht
  rw [long_K ht]
  refine ⟨?_,fun l hl hk => ?_⟩
  · unfold kval
    have hh : (t:ℝ) ≤ m := by exact_mod_cast ht
    exact div_pos (mul_pos (by norm_num) (by linarith)) (by positivity)
  · have hm' : 0 < m := by omega
    have hc : coeff m r = 39/100 := by
      simp [coeff,show m ≠ 3 by omega,show m ≠ 4 by omega]
    rw [hc,long_L ht,long_H hm' ht,bv_of_le (show l ≤ r by omega),gap_eq (hl.trans ht)]
    exact positive_pr hm hr ht hl hk

lemma all_cert {m r : ℕ} (hm : 3 ≤ m) (hr : r = m ∨ r = m+1) :
    ∃ rows, Certified m r rows := by
  rcases lt_or_ge m 12 with h|h
  · exact table_small hm h hr
  · exact ⟨_,table_long h hr⟩

end DBox
end

/- Dualize the squared norm before interpolating, so the estimate to integrate is scalar. -/
noncomputable section
namespace DBox
open Finset
open scoped Classical

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def cost (m r : ℕ) := (coeff m r)^2*((r:ℝ)^2-1)/(r:ℝ)^4
def sqBias (w : ι → ℝ) (r : ι → ℕ) (j : ι) :=
  9 * bias w r j ^ 2 / ((r j:ℝ)^2-1)
def func (w v : ι → ℝ) (r : ι → ℕ) := 2 * ∑ i, v i * bias w r i
def slope (f : (ι → ℕ) → ℝ) (r : ι → ℕ) (j : ι) (m : ℕ) :=
  f (Function.update r j (m+1)) - f (Function.update r j m)

lemma slope_off (w v : ι → ℝ) (r : ι → ℕ) (j : ι) (m : ℕ) :
    slope (func w v) r j m =
    2 * (v j * delta w r j m j + ∑ i, v i * off w r j m i) := by
  unfold slope func
  rw [← mul_sub, ← sum_sub_distrib]
  congr 1
  calc
    _ = ∑ i, ((if i=j then v j*delta w r j m j else 0) + v i * off w r j m i) := by
      refine sum_congr rfl fun i _ => ?_
      by_cases h : i=j
      · subst i; simp [off,delta,mul_sub]
      · simp [off,delta,h,mul_sub]
    _ = _ := by rw [sum_add_distrib]; simp

lemma scaled_off {w : ι → ℝ} (hw : Good w) (j : ι) {r : ι → ℕ} (hr : ∀ i, 2 ≤ r i)
    (v : ι → ℝ) {N : ℝ} (hN : 0 < N) (hv : (∑ i, (v i * (r i:ℝ))^2) ≤ N^2)
    {m : ℕ} (hm : 3 ≤ m) {rows : List Row} (hc : Certified m (r j) rows)
    (hj : r j = m ∨ r j = m+1) (d : ℝ) :
    2*d*(∑ i, v i * off w r j m i) ≤ N^2 * sqBias w r j + d^2 * cost m (r j) := by
  have hr' : ∀ i, 0 < r i := fun i => lt_of_lt_of_le (by decide : 0 < 2) (hr i)
  have he : ∀ s : ℝ, s^2 = 1 →
      s * (∑ i, v i * off w r j m i) ≤ N * (coeff m (r j)*3*bias w r j/(r j:ℝ)^2) := by
    intro s hs
    let u := fun i => s * v i / N
    have hu : (∑ i, (u i * (drop r j i:ℝ))^2) ≤ 1 := by
      calc
        _ ≤ ∑ i, (v i * (r i:ℝ))^2 / N^2 := by
          refine sum_le_sum fun i _ => ?_
          unfold u
          rw [div_mul_eq_mul_div, mul_assoc, div_pow, mul_pow, hs, one_mul]
          apply div_le_div_of_nonneg_right _ (sq_nonneg _)
          rw [mul_pow,mul_pow]
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
          apply pow_le_pow_left₀ (by positivity)
          exact_mod_cast (show drop r j i ≤ r i from by
            by_cases h : i=j
            · subst i; simpa [drop] using (show 1 ≤ r j by have := hr j; omega)
            · simp [drop,h])
        _ ≤ 1 := by rw [← sum_div]; exact (div_le_one (by positivity)).mpr hv
    have h := off_proj hw j hr' u hu (by omega) hc hj
    unfold u at h
    simp only [div_mul_eq_mul_div,mul_assoc,← sum_div,← mul_sum] at h
    exact ((div_le_iff₀ hN).mp h).trans_eq (by ring)
  let a := (∑ i, v i * off w r j m i)
  let b := N * (coeff m (r j)*3*bias w r j/(r j:ℝ)^2)
  have h : d*a ≤ |d| *b := by
    rcases le_total 0 d with hd|hd
    · rw [abs_of_nonneg hd]
      exact mul_le_mul_of_nonneg_left (by simpa [a,b] using he 1 (by norm_num)) hd
    · rw [abs_of_nonpos hd]
      have h := he (-1) (by norm_num)
      unfold a b
      nlinarith only [mul_le_mul_of_nonpos_left h hd]
  have h1 : (1:ℝ) < r j := by exact_mod_cast (show 1 < r j from hr j)
  let t := (r j:ℝ)^2-1
  have hp : 0 < t := by unfold t; nlinarith
  have hd : (0:ℝ) < r j := by linarith
  have h2 : 2*|d| *b ≤ N^2 * sqBias w r j + d^2 * cost m (r j) := by
    have hh := sq_nonneg (N * 3 * bias w r j - |d| * coeff m (r j) * t / (r j:ℝ)^2)
    have hh' := div_nonneg hh hp.le
    unfold b sqBias cost
    unfold t at hh' hp
    field_simp [hp] at hh' ⊢
    rw [show d^2=|d|^2 by simp]
    linarith only [hh']
  change 2*d*a ≤ _
  linarith

def baseCost (M : ι → ℕ) (d v : ι → ℝ) :=
  (∑ i, (v i * (M i:ℝ))^2) + (2*(431/1000)) * ∑ i, d i * v i

lemma corner_bound {w : ι → ℝ} (hw : Good w)
    (allC : ∀ {m r : ℕ}, 3 ≤ m → r=m ∨ r=m+1 → ∃ rows, Certified m r rows)
    {r M k : ι → ℕ} (hr : ∀ i, 2 ≤ r i) (hM : ∀ i, r i ≤ M i)
    {d v : ι → ℝ} (hv : ∀ i, 0 ≤ d i * v i)
    (hk : ∀ i, d i ≠ 0 → 3 ≤ k i ∧ (r i=k i ∨ r i=k i+1)) :
    (∑ i, d i * slope (func w v) r i (k i)) ≤
      baseCost M d v + ∑ i, d i^2 * cost (k i) (r i) := by
  let N := Real.sqrt (∑ i, (v i * (M i:ℝ))^2)
  have hN : N^2 = ∑ i, (v i * (M i:ℝ))^2 := Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
  have hN' : (∑ i, (v i * (r i:ℝ))^2) ≤ N^2 := by
    rw [hN]
    refine sum_le_sum fun i _ => ?_
    rw [mul_pow,mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast hM i) _) (sq_nonneg _)
  have hpos : ∀ j, 0 ≤ sqBias w r j := by
    intro j
    have hh : (1:ℝ) < r j := by exact_mod_cast (show 1 < r j from hr j)
    exact div_nonneg (by positivity) (by nlinarith)
  have hp : ∀ j, d j * slope (func w v) r j (k j) ≤
      2*(431/1000)*(d j*v j) + N^2*sqBias w r j + d j^2*cost (k j) (r j) := by
    intro j
    by_cases hz : d j=0
    · simpa [hz] using mul_nonneg (sq_nonneg N) (hpos j)
    obtain ⟨hl,hu⟩ := hk j hz
    obtain ⟨rows,hc⟩ := allC hl hu
    have hb : 2*d j*(∑ i, v i * off w r j (k j) i) ≤ N^2 * sqBias w r j + d j^2 * cost (k j) (r j) := by
      rcases lt_or_ge 0 N with hn|hn
      · exact scaled_off hw j hr v hn hN' hl hc hu _
      · have h0 : N=0 := le_antisymm hn (Real.sqrt_nonneg _)
        have h1 : ∀ i, v i = 0 := by
          intro i
          have h := (single_le_sum (f:=fun i => (v i*(r i:ℝ))^2)
            (fun _ _ => sq_nonneg _) (mem_univ i)).trans hN'
          rw [h0] at h
          have hi : (1:ℝ)<r i := by exact_mod_cast (show 1 < r i from hr i)
          exact (mul_eq_zero.mp (show v i*(r i:ℝ) =0 by nlinarith)).resolve_right (by linarith)
        have hh : (1:ℝ)<r j := by exact_mod_cast (show 1 < r j from hr j)
        have hh' : 0 ≤ cost (k j) (r j) :=
          div_nonneg (mul_nonneg (sq_nonneg _) (by nlinarith)) (by positivity)
        simpa [h1,h0] using mul_nonneg (sq_nonneg (d j)) hh'
    rw [slope_off]
    have hd := delta_bound hw (fun i => lt_of_lt_of_le (by decide : 0 < 2) (hr i)) j hl
    linarith only [hb,mul_le_mul_of_nonneg_left hd (hv j)]
  have he : (∑ j, sqBias w r j) ≤ 1 := bessel hr w
  refine (sum_le_sum (fun j _ => hp j)).trans ?_
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,baseCost,← hN]
  linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg N)]

end DBox
end

noncomputable section
namespace DBox
open Finset
open scoped Classical

variable {ι : Type*} [DecidableEq ι]

/-- Multiaffine extension within one unit box. -/
def rnd (k : ι → ℕ) (p : ι → ℝ) (f : (ι → ℕ) → ℝ) :
    List ι → (ι → ℕ) → ℝ
  | [], r => f r
  | i::s, r =>
    (1-p i)*rnd k p f s (Function.update r i (k i)) +
       p i *rnd k p f s (Function.update r i (k i+1))

lemma rnd_const (k : ι → ℕ) (p : ι → ℝ) (s : List ι) (r : ι → ℕ) (c : ℝ) :
    rnd k p (fun _ => c) s r = c := by
  induction s generalizing r with
  | nil => rfl
  | cons i s ih => rw [rnd, ih, ih]; ring

lemma rnd_add (k : ι → ℕ) (p : ι → ℝ) (s : List ι) (r : ι → ℕ)
    (f g : (ι → ℕ) → ℝ) :
    rnd k p (fun z => f z+g z) s r = rnd k p f s r + rnd k p g s r := by
  induction s generalizing r with
  | nil => rfl
  | cons i s ih => simp only [rnd,ih]; ring

lemma rnd_sub (k : ι → ℕ) (p : ι → ℝ) (s : List ι) (r : ι → ℕ)
    (f g : (ι → ℕ) → ℝ) :
    rnd k p (fun z => f z-g z) s r = rnd k p f s r - rnd k p g s r := by
  induction s generalizing r with
  | nil => rfl
  | cons i s ih => simp only [rnd,ih]; ring

lemma rnd_smul (k : ι → ℕ) (p : ι → ℝ) (s : List ι) (r : ι → ℕ)
    (c : ℝ) (f : (ι → ℕ) → ℝ) :
    rnd k p (fun z => c*f z) s r = c*rnd k p f s r := by
  induction s generalizing r with
  | nil => rfl
  | cons i s ih => simp only [rnd,ih]; ring

lemma rnd_sum (k : ι → ℕ) (p : ι → ℝ) (s : List ι) (r : ι → ℕ)
    (I : Finset ι) (f : (ι → ℕ) → ι → ℝ) :
    rnd k p (fun z => ∑ i ∈ I, f z i) s r = ∑ i ∈ I, rnd k p (fun z => f z i) s r := by
  induction I using Finset.induction_on with
  | empty => simp [rnd_const]
  | insert i I hi ih =>
    simp only [sum_insert hi, rnd_add, ih]

lemma rnd_le (k : ι → ℕ) (p : ι → ℝ) (s : List ι) (r : ι → ℕ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (f g : (ι → ℕ) → ℝ)
    (h : ∀ z, (∀ i ∈ s, z i=k i ∨ z i=k i+1) →
      (∀ i, i ∉ s → z i=r i) → f z ≤ g z) :
    rnd k p f s r ≤ rnd k p g s r := by
  induction s generalizing r with
  | nil => exact h r (by simp) (by simp)
  | cons j s ih =>
    have hu : ∀ b : ℕ, (b=k j ∨ b=k j+1) →
        rnd k p f s (Function.update r j b) ≤ rnd k p g s (Function.update r j b) := by
      intro b hb
      refine ih _ fun z hi ho => h z ?_ ?_
      · intro i hil
        rcases List.mem_cons.mp hil with e|e
        · subst i
          by_cases hj : j ∈ s
          · exact hi _ hj
          · simpa only [ho j hj,Function.update_self] using hb
        · exact hi i e
      · intro i hio
        simp only [List.mem_cons,not_or] at hio
        rw [ho i hio.2, Function.update_of_ne hio.1]
    rw [rnd,rnd]
    exact add_le_add (mul_le_mul_of_nonneg_left (hu _ (Or.inl rfl)) (sub_nonneg.mpr (hp j).2))
      (mul_le_mul_of_nonneg_left (hu _ (Or.inr rfl)) (hp j).1)

lemma rnd_congr_cells (k l : ι → ℕ) (p q : ι → ℝ) (s : List ι) (r : ι → ℕ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    (he : ∀ i, (k i:ℝ)+p i=(l i:ℝ)+q i) (f : (ι → ℕ) → ℝ) :
    rnd k p f s r = rnd l q f s r := by
  induction s generalizing r with
  | nil => rfl
  | cons i s ih =>
    simp only [rnd, ih]
    have a := hp i
    have b := hq i
    have c := he i
    rcases lt_trichotomy (k i) (l i) with h|h|h
    · have h' : (k i:ℝ)+1 ≤ l i := by exact_mod_cast h
      have h1 : p i = 1 := by linarith
      have h2 : q i = 0 := by linarith
      have h3 : k i+1 = l i := by exact_mod_cast (show (k i:ℝ)+1 = l i by linarith)
      rw [h1,h2,h3]; ring
    · have h' : p i = q i := by rw [h] at c; linarith
      rw [h,h']
    · have h' : (l i:ℝ)+1 ≤ k i := by exact_mod_cast h
      have h1 : q i = 1 := by linarith
      have h2 : p i = 0 := by linarith
      have h3 : l i+1 = k i := by exact_mod_cast (show (l i:ℝ)+1 = k i by linarith)
      rw [h1,h2,h3]; ring

lemma rnd_exact (k : ι → ℕ) (f : (ι → ℕ) → ℝ) (s : List ι) (r : ι → ℕ)
    (h : ∀ i, i ∉ s → r i = k i) : rnd k (fun _ => 0) f s r = f k := by
  induction s generalizing r with
  | nil =>
    have hr : r=k := funext fun i => h i (by simp)
    rw [hr]; rfl
  | cons j s ih =>
    simp only [rnd,sub_zero,zero_mul,add_zero,one_mul]
    refine ih _ fun i hi => ?_
    by_cases hj : i=j
    · subst i; simp
    · rw [Function.update_of_ne hj]
      exact h i (by simp [hj,hi])

lemma rnd_shift (k : ι → ℕ) (p : ι → ℝ) (s : List ι) (r : ι → ℕ)
    (f : (ι → ℕ) → ℝ) {j : ι} (hj : j ∉ s) (x : ℕ) :
    rnd k p (fun z => f (Function.update z j x)) s r =
      rnd k p f s (Function.update r j x) := by
  induction s generalizing r with
  | nil => rfl
  | cons i s ih =>
    simp only [List.mem_cons,not_or] at hj
    rw [rnd,rnd,ih _ hj.2,ih _ hj.2,Function.update_comm hj.1,Function.update_comm hj.1]

lemma rnd_single (k : ι → ℕ) (p : ι → ℝ) (s : List ι) (r : ι → ℕ)
    (f : ℕ → ℝ) (j : ι) :
    rnd k p (fun z => f (z j)) s r =
      if j ∈ s then (1-p j)*f (k j) + p j * f (k j+1) else f (r j) := by
  induction s generalizing r with
  | nil => simp [rnd]
  | cons i s ih =>
    rw [rnd,ih,ih]
    by_cases hj : j=i
    · subst j
      simp only [Function.update_self,List.mem_cons, true_or,if_true]
      split <;> ring
    · simp only [List.mem_cons,hj,false_or,Function.update_of_ne hj]
      ring

end DBox
end

/- Directional derivative as the interpolated finite difference; agreement on shared faces. -/
noncomputable section
namespace DBox
open Finset
open scoped Classical

variable {ι : Type*} [DecidableEq ι]

lemma rnd_grad (k : ι → ℕ) (p d : ι → ℝ) (s : List ι) (r : ι → ℕ)
    (f : (ι → ℕ) → ℝ) {j : ι} (hj : j ∉ s) :
    rnd k p (fun z => ∑ i ∈ (j::s).toFinset, d i * slope f z i (k i)) (j::s) r =
      d j * (rnd k p f s (Function.update r j (k j+1)) -
        rnd k p f s (Function.update r j (k j))) +
      (1-p j) * rnd k p (fun z => ∑ i ∈ s.toFinset, d i * slope f z i (k i))
        s (Function.update r j (k j)) +
      p j * rnd k p (fun z => ∑ i ∈ s.toFinset, d i * slope f z i (k i))
        s (Function.update r j (k j+1)) := by
  have hh : j ∉ s.toFinset := by simpa using hj
  have hd : ∀ b, rnd k p (fun z => d j * slope f z j (k j))
      s (Function.update r j b) =
      d j * (rnd k p f s (Function.update r j (k j+1)) -
        rnd k p f s (Function.update r j (k j))) := by
    intro b
    rw [rnd_smul]
    unfold slope
    rw [rnd_sub, rnd_shift _ _ _ _ _ hj, rnd_shift _ _ _ _ _ hj,
      Function.update_idem,Function.update_idem]
  simp only [List.toFinset_cons,sum_insert hh,rnd,rnd_add,hd]
  ring

def line (a d : ι → ℝ) (t : ℝ) (i : ι) := a i + t*d i

def wtLine (a d : ι → ℝ) (k : ι → ℕ) (t : ℝ) (i : ι) := line a d t i - k i

lemma rnd_deriv (k : ι → ℕ) (a d : ι → ℝ) (s : List ι) (hs : s.Nodup)
    (r : ι → ℕ) (f : (ι → ℕ) → ℝ) (t : ℝ) :
    HasDerivAt (fun u => rnd k (wtLine a d k u) f s r)
      (rnd k (wtLine a d k t)
        (fun z => ∑ i ∈ s.toFinset, d i * slope f z i (k i)) s r) t := by
  induction s generalizing r with
  | nil => simpa [rnd] using hasDerivAt_const t (f r)
  | cons j s ih =>
    obtain ⟨hj,hs'⟩ := List.nodup_cons.mp hs
    have hp : HasDerivAt (fun u => wtLine a d k u j) (d j) t := by
      simpa only [one_mul,wtLine,line] using
        (((hasDerivAt_id' t).mul_const (d j)).const_add (a j)).sub_const (k j:ℝ)
    have h := ((hp.const_sub 1).mul (ih hs' (Function.update r j (k j)))).add
      (hp.mul (ih hs' (Function.update r j (k j+1))))
    rw [rnd_grad k _ _ s r f hj]
    convert! h using 1 <;> first | rfl | ring

variable [Fintype ι]

def blend (k : ι → ℕ) (p : ι → ℝ) (f : (ι → ℕ) → ℝ) :=
  rnd k p f (univ : Finset ι).toList (fun _ => 0)

def boundF (k : ι → ℕ) (x : ι → ℝ) (f : (ι → ℕ) → ℝ) :=
  blend k (fun i => x i - k i) f

def extension (f : (ι → ℕ) → ℝ) (x : ι → ℝ) :=
  boundF (fun i => ⌊x i⌋₊) x f

def Cell (k : ι → ℕ) (x : ι → ℝ) :=
  ∀ i, (k i:ℝ) ≤ x i ∧ x i ≤ (k i:ℝ)+1

lemma on_cell {k : ι → ℕ} {x : ι → ℝ} (hc : Cell k x)
    (f : (ι → ℕ) → ℝ) : extension f x = boundF k x f := by
  unfold extension boundF blend
  refine rnd_congr_cells _ _ _ _ _ _ ?_ ?_ ?_ _
  · intro i
    have := hc i
    have hn : 0 ≤ x i := (Nat.cast_nonneg (k i)).trans this.1
    exact ⟨sub_nonneg.mpr (Nat.floor_le hn), by linarith [Nat.lt_floor_add_one (x i)]⟩
  · intro i; have := hc i; constructor <;> linarith
  · intro i; ring

lemma extension_int (k : ι → ℕ) (f : (ι → ℕ) → ℝ) :
    extension f (fun i => (k i:ℝ)) = f k := by
  rw [on_cell (k:=k) (by intro i; dsimp; constructor <;> linarith)]
  unfold boundF blend
  simp only [sub_self]
  exact rnd_exact _ _ _ _ (by simp)

lemma blend_corner {w : ι → ℝ} (hw : Good w)
    (allC : ∀ {m r : ℕ}, 3 ≤ m → r=m ∨ r=m+1 → ∃ rows, Certified m r rows)
    {k M : ι → ℕ} {p d v : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hv : ∀ i, 0 ≤ d i * v i)
    (hk : ∀ i, 2 ≤ k i ∧ k i+1 ≤ M i ∧ (d i ≠ 0 → 3 ≤ k i)) :
    blend k p (fun z => ∑ i, d i * slope (func w v) z i (k i)) ≤
      baseCost M d v + ∑ i, d i^2 *
         ((1-p i)*cost (k i) (k i)+p i*cost (k i) (k i+1)) := by
  unfold blend
  let f := fun z : ι → ℕ => baseCost M d v + ∑ i, d i^2 * cost (k i) (z i)
  apply le_trans (b := rnd k p f (univ : Finset ι).toList (fun _ => 0))
  · refine rnd_le _ _ _ _ hp _ _ fun z hz _ => ?_
    have he : ∀ i, z i=k i ∨ z i=k i+1 := fun i => hz i (by simp)
    exact corner_bound hw allC (fun i => by have := hk i; have := he i; omega)
      (fun i => by have := hk i; have := he i; omega)
      hv (fun i hi => ⟨(hk i).2.2 hi, he i⟩)
  · unfold f
    simp only [rnd_add,rnd_const,rnd_sum,rnd_smul]
    apply le_of_eq
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [rnd_single k p _ _ (cost (k i)) i, if_pos (by simp)]

end DBox
end

/- The cost in a coordinate has a quadratic primitive on each unit interval. -/
noncomputable section
namespace DBox
open Finset
open scoped Classical

def fare (k : ℕ) := (cost k k + cost k (k+1))/2
def fares (n : ℕ) := ∑ k ∈ range n, fare k
def primitive (k : ℕ) (x : ℝ) :=
  fares k + (x-k)*cost k k + (x-k)^2/2*(cost k (k+1)-cost k k)
def cum (x : ℝ) := primitive ⌊x⌋₊ x

lemma cum_int (n : ℕ) : cum (n:ℝ) = fares n := by simp [cum,primitive]

lemma cum_cell {k : ℕ} {x : ℝ} (hl : (k:ℝ) ≤ x) (hu : x ≤ (k:ℝ)+1) :
    cum x = primitive k x := by
  rcases hu.eq_or_lt with he|he
  · rw [he, ← Nat.cast_add_one, cum_int, primitive, Nat.cast_add_one]
    rw [fares, sum_range_succ, ← fares, fare]
    ring
  · rw [cum,Nat.floor_eq_iff (by exact (Nat.cast_nonneg k).trans hl) |>.mpr ⟨hl,he⟩]

lemma primitive_deriv (k : ℕ) (a d t : ℝ) :
    HasDerivAt (fun u => d*primitive k (a+u*d))
      (d^2 * ((1-(a+t*d-k))*cost k k + (a+t*d-k)*cost k (k+1))) t := by
  have hp : HasDerivAt (fun u => a+u*d-k) d t := by
    simpa only [one_mul] using (((hasDerivAt_id' t).mul_const d).const_add a).sub_const (k:ℝ)
  let c := cost k (k+1) - cost k k
  have h := ((((hp.mul_const (cost k k)).const_add (fares k)).add
    (((hp.pow 2).div_const 2).mul_const c))).const_mul d
  unfold primitive
  unfold c at h
  convert! h using 1 <;> first | rfl | (push_cast; ring)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def potential (f : (ι → ℕ) → ℝ) (a d : ι → ℝ) (B t : ℝ) :=
  extension f (line a d t) - t*B - ∑ i, d i * cum (line a d t i)

lemma one_cell {w : ι → ℝ} (hw : Good w)
    (allC : ∀ {m r : ℕ}, 3 ≤ m → r=m ∨ r=m+1 → ∃ rows, Certified m r rows)
    {k M : ι → ℕ} {a d v : ι → ℝ}
    (hv : ∀ i, 0 ≤ d i * v i)
    (hk : ∀ i, 2 ≤ k i ∧ k i+1 ≤ M i ∧ (d i ≠ 0 → 3 ≤ k i))
    {l u : ℝ} (hlu : l ≤ u)
    (hc : ∀ t ∈ Set.Icc l u, Cell k (line a d t)) :
    potential (func w v) a d (baseCost M d v) u ≤
      potential (func w v) a d (baseCost M d v) l := by
  let f := func w v
  let B := baseCost M d v
  let g := fun t => blend k (wtLine a d k t) f -
    t*B - ∑ i, d i * primitive (k i) (line a d t i)
  let g' := fun t => blend k (wtLine a d k t)
      (fun z => ∑ i, d i * slope f z i (k i)) - B -
      ∑ i, d i^2 * ((1-wtLine a d k t i)*cost (k i) (k i) +
        wtLine a d k t i*cost (k i) (k i+1))
  have hd : ∀ t, HasDerivAt g (g' t) t := by
    intro t
    have hf : HasDerivAt (fun x => blend k (wtLine a d k x) f)
        (blend k (wtLine a d k t) (fun z => ∑ i, d i * slope f z i (k i))) t := by
      simpa only [blend,Finset.toList_toFinset] using rnd_deriv k a d
        (univ : Finset ι).toList (Finset.nodup_toList _) (fun _ => 0) f t
    have hb : HasDerivAt (fun x => x*B) B t := by
      simpa only [one_mul] using (hasDerivAt_id' t).mul_const B
    exact (hf.sub hb).sub (HasDerivAt.fun_sum (fun i _ => primitive_deriv (k i) (a i) (d i) t))
  have hmono : AntitoneOn g (Set.Icc l u) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc l u)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [(hd x).deriv]
    have hcell := hc x (interior_subset hx)
    have hp : ∀ i, 0 ≤ wtLine a d k x i ∧ wtLine a d k x i ≤ 1 := by
      intro i
      unfold wtLine
      constructor <;> linarith [hcell i]
    exact sub_nonpos.mpr (sub_le_iff_le_add'.mpr (blend_corner hw allC hp hv hk))
  have e : ∀ t ∈ Set.Icc l u, potential f a d B t = g t := by
    intro t ht
    unfold potential g
    rw [on_cell (hc t ht)]
    have he : ∀ i, cum (line a d t i) = primitive (k i) (line a d t i) :=
      fun i => cum_cell (hc t ht i).1 (hc t ht i).2
    simp only [he,boundF]
    rfl
  rw [e u ⟨hlu,le_rfl⟩, e l ⟨le_rfl,hlu⟩]
  exact hmono ⟨le_rfl,hlu⟩ ⟨hlu,le_rfl⟩ hlu

end DBox
end

/- Break the segment from a to b at lattice crossings. Unchanged coordinates may have zero slope. -/
noncomputable section
namespace DBox
open Finset
open scoped Classical

lemma cut_interval (s : Finset ℝ) (g : ℝ → ℝ) (l u : ℝ) (hlu : l ≤ u)
    (h : ∀ x y, l ≤ x → x ≤ y → y ≤ u →
      (∀ t ∈ s, t ∉ Set.Ioo x y) → g y ≤ g x) : g u ≤ g l := by
  induction s using Finset.induction_on generalizing l u with
  | empty => exact h l u le_rfl hlu le_rfl (by simp)
  | insert p s _ ih =>
    by_cases hm : p ∈ Set.Ioo l u
    · have hp : g p ≤ g l := by
        refine ih _ _ hm.1.le fun x y hx hxy hy k => h x y hx hxy (hy.trans hm.2.le) ?_
        intro t ht
        rcases mem_insert.mp ht with e|e
        · subst t; exact fun h => hy.not_gt h.2
        · exact k t e
      refine le_trans (ih _ _ hm.2.le ?_) hp
      intro x y hx hxy hy k
      refine h x y (hm.1.le.trans hx) hxy hy ?_
      intro t ht
      rcases mem_insert.mp ht with e|e
      · subst t; exact fun h => hx.not_gt h.1
      · exact k t e
    · refine ih _ _ hlu fun x y hx hxy hy k => h x y hx hxy hy ?_
      intro t ht
      rcases mem_insert.mp ht with e|e
      · subst t; exact fun h' => hm ⟨hx.trans_lt h'.1,h'.2.trans_le hy⟩
      · exact k t e

def top (a b : ℕ) := if a=b then a+1 else max a b

variable {ι : Type*}

def shift (a b : ι → ℕ) (i : ι) := (b i:ℝ)-a i
def liftN (a : ι → ℕ) (i : ι) := (a i:ℝ)
def caps (a b : ι → ℕ) (i : ι) := top (a i) (b i)

lemma line_order (a d : ι → ℝ) (i : ι) {x y t : ℝ} (ht : t ∈ Set.Icc x y) :
    min (line a d x i) (line a d y i) ≤ line a d t i ∧
    line a d t i ≤ max (line a d x i) (line a d y i) := by
  unfold line
  rcases le_total 0 (d i) with h|h
  · exact ⟨min_le_of_left_le (add_le_add_right (mul_le_mul_of_nonneg_right ht.1 h) _),
      le_max_of_le_right (add_le_add_right (mul_le_mul_of_nonneg_right ht.2 h) _)⟩
  · exact ⟨min_le_of_right_le (add_le_add_right (mul_le_mul_of_nonpos_right ht.2 h) _),
      le_max_of_le_left (add_le_add_right (mul_le_mul_of_nonpos_right ht.1 h) _)⟩

lemma line_bound (a b : ι → ℕ) (i : ι) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (↑(min (a i) (b i)):ℝ) ≤ line (liftN a) (shift a b) t i ∧
    line (liftN a) (shift a b) t i ≤ caps a b i := by
  have h := line_order (liftN a) (shift a b) i ht
  have e0 : line (liftN a) (shift a b) 0 i = a i := by simp [line,liftN]
  have e1 : line (liftN a) (shift a b) 1 i = b i := by unfold line liftN shift; ring
  rw [e0,e1,← Nat.cast_min,← Nat.cast_max] at h
  refine ⟨h.1,h.2.trans ?_⟩
  exact_mod_cast (show max (a i) (b i) ≤ caps a b i by unfold caps top; split <;> omega)

variable [Fintype ι] [DecidableEq ι]

def cuts (a b : ι → ℕ) : Finset ℝ :=
  univ.biUnion (fun i => (range (caps a b i+1)).image (fun n : ℕ =>
    ((n:ℝ)-a i)/shift a b i))

lemma cell_coord (a b : ι → ℕ) (i : ι)
    {l u : ℝ} (hl : 0 ≤ l) (hlu : l ≤ u) (hu : u ≤ 1)
    (he : ∀ t ∈ cuts a b, t ∉ Set.Ioo l u) :
    ∃ k : ℕ, min (a i) (b i) ≤ k ∧ k+1 ≤ caps a b i ∧
      ∀ t ∈ Set.Icc l u, (k:ℝ) ≤ line (liftN a) (shift a b) t i ∧
        line (liftN a) (shift a b) t i ≤ (k:ℝ)+1 := by
  let f := fun t => line (liftN a) (shift a b) t i
  have hbounds : ∀ t ∈ Set.Icc l u, (↑(min (a i) (b i)):ℝ) ≤ f t ∧ f t ≤ caps a b i :=
    fun t ht => line_bound a b i ⟨hl.trans ht.1,ht.2.trans hu⟩
  obtain ⟨al,bl⟩ := hbounds l ⟨le_rfl,hlu⟩
  obtain ⟨au,bu⟩ := hbounds u ⟨hlu,le_rfl⟩
  let h := min (f l) (f u)
  have hlo : (↑(min (a i) (b i)):ℝ) ≤ h := le_min al au
  have hn := (Nat.cast_nonneg _).trans hlo
  let k := min ⌊h⌋₊ (caps a b i-1)
  have hhi : min (a i) (b i) < caps a b i := by unfold caps top; split <;> omega
  have hk : min (a i) (b i) ≤ k := le_min (Nat.le_floor hlo) (by omega)
  have hk' : k+1 ≤ caps a b i := by unfold k; omega
  refine ⟨k,hk,hk',fun t ht => ?_⟩
  obtain ⟨a1,a2⟩ := line_order (liftN a) (shift a b) i ht
  have hkl : (k:ℝ) ≤ h := le_trans (Nat.cast_le.mpr (min_le_left _ _)) (Nat.floor_le hn)
  refine ⟨hkl.trans a1, ?_⟩
  by_cases hkhi : k+1=caps a b i
  · simpa only [← hkhi,Nat.cast_add_one] using (hbounds t ht).2
  have hke : k=⌊h⌋₊ := by unfold k at *; omega
  have ham : h < (k:ℝ)+1 := hke.symm ▸ Nat.lt_floor_add_one h
  by_contra! hbad
  have hm : (k:ℝ)+1 < max (f l) (f u) := hbad.trans_le a2
  have hc : ContinuousOn f (Set.Icc l u) := by unfold f line; fun_prop
  have hx : (k:ℝ)+1 ∈ f '' Set.Ioo l u := by
    rcases le_total (f l) (f u) with e|e
    · exact intermediate_value_Ioo hlu hc ⟨(min_eq_left e) ▸ ham,(max_eq_right e) ▸ hm⟩
    · exact intermediate_value_Ioo' hlu hc ⟨(min_eq_right e) ▸ ham,(max_eq_left e) ▸ hm⟩
  obtain ⟨x,hx,heq⟩ := hx
  refine he x (mem_biUnion.mpr ⟨i,mem_univ _,mem_image.mpr
    ⟨k+1,mem_range.mpr (by omega),?_⟩⟩) hx
  have hne : shift a b i ≠ 0 := by
    intro ez
    have e : f l = f u := by simp [f,line,ez]
    unfold h at ham; rw [e,min_self] at ham; rw [e,max_self] at hm
    linarith
  rw [div_eq_iff hne,Nat.cast_add_one]
  unfold f line liftN at heq
  linarith

end DBox
end

/- Summing the changes of potential gives the global bound for any sign-compatible test vector. -/
noncomputable section
namespace DBox
open Finset
open scoped Classical

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def residual (a b : ℕ) (u v : ℝ) :=
  2 * v * u - (v * (top a b:ℝ))^2 -
  2 * (431/1000) * (((b:ℝ)-a) * v) - ((b:ℝ)-a) * (fares b - fares a)

lemma global_bound {w : ι → ℝ} (hw : Good w) {a b : ι → ℕ}
    (ha : ∀ i, 2 ≤ a i) (hb : ∀ i, 2 ≤ b i)
    (hc : ∀ i, a i ≠ b i → 3 ≤ min (a i) (b i))
    {v : ι → ℝ} (hv : ∀ i, 0 ≤ shift a b i * v i) :
    (∑ i, residual (a i) (b i) (bias w b i - bias w a i) (v i)) ≤ 0 := by
  let g := potential (func w v) (liftN a) (shift a b) (baseCost (caps a b) (shift a b) v)
  have he : g 1 ≤ g 0 := by
    refine cut_interval (cuts a b) g 0 1 (by norm_num) ?_
    intro l u hl hlu hu he
    choose k hk using (fun i => cell_coord a b i hl hlu hu he)
    have hh : ∀ i, 2 ≤ k i ∧ k i+1 ≤ caps a b i ∧ (shift a b i ≠ 0 → 3 ≤ k i) := by
      intro i
      refine ⟨le_trans (le_min (ha i) (hb i)) (hk i).1, (hk i).2.1, fun hn => ?_⟩
      exact (hc i (fun e => hn (by simp [shift,e]))).trans (hk i).1
    exact one_cell hw all_cert hv hh hlu (fun t ht i => (hk i).2.2 t ht)
  have e0 : line (liftN a) (shift a b) 0 = liftN a := by funext i; simp [line]
  have e1 : line (liftN a) (shift a b) 1 = liftN b := by funext i; unfold line liftN shift; ring
  unfold g potential at he
  rw [e0,e1] at he
  have hext (r : ι → ℕ) : extension (func w v) (liftN r) = func w v r := extension_int r _
  rw [hext,hext] at he
  simp only [liftN,cum_int,one_mul,zero_mul,sub_zero,func,baseCost,
    shift,caps] at he
  simp only [residual,mul_sub,sum_sub_distrib,← mul_sum,mul_assoc]
  linarith

end DBox
end

/- Telescope the integrated coordinate costs. -/
noncomputable section
namespace DBox
open Finset
open scoped Classical

def allowance (m M : ℕ) : ℝ :=
  if m=3 then 278/1000 else if m=4 then 24/100 else (155/1000)*(M:ℝ)/m

lemma fare_bound {k : ℕ} (hk : 5 ≤ k) :
    fare k ≤ (155/1000) / ((k:ℝ)*((k:ℝ)+1)) := by
  have hx : (5:ℝ) ≤ k := by exact_mod_cast hk
  have h : ∀ r : ℕ, 0 < r → cost k r ≤ (39/100)^2/(r:ℝ)^2 := by
    intro r hr
    have hh : (0:ℝ) < r := by exact_mod_cast hr
    simp only [cost,coeff,if_neg (show k ≠ 3 by omega),if_neg (show k ≠ 4 by omega)]
    field_simp
    linarith
  refine le_trans (div_le_div_of_nonneg_right
    (add_le_add (h k (by omega)) (h (k+1) (by omega))) (by norm_num : (0:ℝ) ≤ 2)) ?_
  have hp : (0:ℝ) < k := by linarith
  push_cast
  field_simp
  nlinarith

lemma fare_four : fare 4 ≤ (16/100) / ((4:ℝ)*((4:ℝ)+1)) := by
  norm_num [fare,cost,coeff]

lemma fares_diff {c : ℝ} {m M : ℕ} (hm : 0 < m) (h : m ≤ M)
    (hc : ∀ k ≥ m, fare k ≤ c / ((k:ℝ)*((k:ℝ)+1))) :
    fares M - fares m ≤ c * (1/(m:ℝ) - 1/(M:ℝ)) := by
  induction M, h using Nat.le_induction with
  | base => simp
  | succ n h ih =>
    have he : fares (n+1) = fares n + fare n := sum_range_succ _ _
    rw [he,add_sub_right_comm]
    refine le_trans (add_le_add ih (hc n h)) ?_
    have hp : (0:ℝ) < m := by exact_mod_cast hm
    have hn : (0:ℝ) < n := by exact_mod_cast hm.trans_le h
    apply le_of_eq
    push_cast; field_simp; ring

lemma fares_step {c : ℝ} {m M : ℕ} (hm : 0 < m) (h : m < M)
    (hc : ∀ k ≥ m, fare k ≤ c / ((k:ℝ)*((k:ℝ)+1)))
    (ha : c * (M:ℝ) / m ≤ allowance m M) :
    ((M:ℝ)-m) * (fares M - fares m) ≤ allowance m M * (((M:ℝ)-m)/M)^2 := by
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  have hn : (m:ℝ) < M := by exact_mod_cast h
  have hM : (0:ℝ) < M := by linarith
  refine le_trans (mul_le_mul_of_nonneg_left (fares_diff hm h.le hc) (sub_nonneg.mpr hn.le))
    (le_trans ?_ (mul_le_mul_of_nonneg_right ha (sq_nonneg _)))
  apply le_of_eq
  field_simp

lemma fares_order {m M : ℕ} (hm : 3 ≤ m) (h : m < M) (hM : 3*M < 5*m) :
    ((M:ℝ)-m) * (fares M - fares m) ≤ allowance m M * (((M:ℝ)-m)/M)^2 := by
  rcases (show m=3 ∨ m=4 ∨ 5 ≤ m by omega) with hh|hh|hh
  · have hh' : M=4 := by omega
    subst m; subst M
    have he : fares 4 = fares 3 + fare 3 := sum_range_succ _ _
    rw [he,add_sub_cancel_left]
    norm_num [allowance,fare,cost,coeff]
  · subst m
    refine fares_step (c:=16/100) (by decide) h ?_ ?_
    · intro k hk
      rcases eq_or_lt_of_le hk with he|he
      · subst k; exact fare_four
      · exact (fare_bound he).trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))
    · have hh : (M:ℝ) ≤ 6 := by exact_mod_cast (show M ≤ 6 by omega)
      norm_num [allowance]
      linarith
  · exact fares_step (by omega) h (fun k hk => fare_bound (hh.trans hk))
      (by simp [allowance,show m ≠ 3 by omega,show m ≠ 4 by omega])

lemma fares_all {a b : ℕ} (h : a ≠ b) (hm : 3 ≤ min a b)
    (hM : 3*max a b < 5*min a b) :
    ((b:ℝ)-a) * (fares b - fares a) ≤
      allowance (min a b) (max a b) * (((b:ℝ)-a)/↑(max a b))^2 := by
  rcases lt_or_gt_of_ne h with hh|hh
  · simp only [min_eq_left hh.le,max_eq_right hh.le] at *
    exact fares_order hm hh hM
  · simp only [min_eq_right hh.le,max_eq_left hh.le] at *
    rw [← neg_sub (a:ℝ), ← neg_sub (fares a),neg_mul_neg, neg_div,neg_sq]
    exact fares_order hm hh hM

end DBox
end

/- Two-sided bounds on the radius R = V a / M². -/
noncomputable section
namespace DBox

def V (D E : ℝ) (a b : ℕ) (u v : ℝ) :=
  (u+v+((a:ℝ)+b-2)/(D+E))/2

def radius (a b : ℕ) (T : ℝ) := T * a / (↑(max a b):ℝ)^2

variable {D E u v : ℝ} {a b : ℕ}

lemma Balance.V_bounds (h : Balance D E a b u v) :
    (lower a + lower b)/2 ≤ V D E a b u v ∧
    V D E a b u v ≤ (((a:ℝ)+b-2)+((a:ℝ)+b-2)/((a:ℝ)+b))/2 ∧
    (a < b → lower b ≤ V D E a b u v) := by
  have ha : (2:ℝ) ≤ a := by exact_mod_cast h.ha
  have hb : (2:ℝ) ≤ b := by exact_mod_cast h.hb
  have hx : 0 ≤ ((a:ℝ)+b-2)/(D+E) := div_nonneg (by linarith) (by linarith [h.pos.1,h.pos.2])
  have hy : ((a:ℝ)+b-2)/(D+E) ≤ ((a:ℝ)+b-2)/((a:ℝ)+b) :=
    div_le_div_of_nonneg_left (by linarith) (by linarith) (add_le_add h.hD h.hE)
  unfold V
  exact ⟨by linarith [h.hU.1,h.hV.1],by linarith [h.hU.2,h.hV.2],
    fun hh => by linarith [h.hV.1,(h.rise hh).2]⟩

lemma Balance.small_radius (h : Balance D E a b u v) (hm : min a b = 3) (hM : max a b = 4) :
    21/64 ≤ radius a b (V D E a b u v) ∧ radius a b (V D E a b u v) ≤ 5/7 := by
  obtain ⟨hl,hu,hi⟩ := h.V_bounds
  rcases (show (a=3 ∧ b=4) ∨ (a=4 ∧ b=3) by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · specialize hi (by decide)
    norm_num [lower,radius] at hi hu ⊢
    constructor <;> linarith
  · norm_num [lower,radius] at hl hu ⊢
    constructor <;> linarith

lemma Balance.large_radius (h : Balance D E a b u v) (hn : a ≠ b)
    (hm : 4 ≤ min a b) (hM : 3*max a b < 5*min a b) (ht : a < b → 2*b < 3*a) :
    33/100 ≤ radius a b (V D E a b u v) ∧
    radius a b (V D E a b u v) ≤ (1+(↑(min a b):ℝ)/↑(max a b))/2 := by
  obtain ⟨hl,hu,hi⟩ := h.V_bounds
  have ha : (4:ℝ) ≤ a := by exact_mod_cast (show 4 ≤ a by omega)
  have hb : (4:ℝ) ≤ b := by exact_mod_cast (show 4 ≤ b by omega)
  have hpa : (0:ℝ) < a := by linarith
  have hpb : (0:ℝ) < b := by linarith
  have hp : (0:ℝ) < max a b := by exact_mod_cast (show 0 < max a b by omega)
  unfold radius
  constructor
  · rw [le_div_iff₀ (by positivity)]
    rcases lt_or_gt_of_ne hn with he|he
    · rw [max_eq_right he.le]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (hi he) hpa.le)
      rcases (show b=5 ∨ 6 ≤ b by omega) with he'|he'
      · have : a=4 := by omega
        subst a; subst b; norm_num [lower]
      have h6 : (6:ℝ) ≤ b := by exact_mod_cast he'
      have h3 : 2*(b:ℝ) < 3*a := by exact_mod_cast ht he
      have hh := low_lin hpb
      linarith only [mul_le_mul_of_nonneg_right hh.le hpa.le,
        mul_le_mul_of_nonneg_right h3.le (show 0 ≤ 2*(b:ℝ)/3-1 by linarith),
        mul_le_mul_of_nonneg_right h6 hpb.le,sq_nonneg (b:ℝ)]
    · rw [max_eq_left he.le]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hl hpa.le)
      rcases (show a=5 ∨ 6 ≤ a by omega) with he'|he'
      · have : b=4 := by omega
        subst a; subst b; norm_num [lower]
      have h6 : (6:ℝ) ≤ a := by exact_mod_cast he'
      have h3 : 3*(a:ℝ) < 5*b := by exact_mod_cast (show 3*a < 5*b by omega)
      have hh : 33/100*(a:ℝ) ≤ (lower a+lower b)/2 := by
        linarith [low_lin hpa,low_lin hpb]
      linarith only [mul_le_mul_of_nonneg_right hh hpa.le]
  · have hx : ((a:ℝ)+b-2)/((a:ℝ)+b) ≤ 1 :=
      (div_le_one (by linarith)).mpr (by linarith)
    have hy : V D E a b u v ≤ ((a:ℝ)+b)/2 := by linarith
    have hm' : (a:ℝ) ≤ ↑(max a b) := by exact_mod_cast (le_max_left a b)
    have he : (↑(min a b):ℝ)+↑(max a b)=(a:ℝ)+b := by
      exact_mod_cast (min_add_max a b)
    rw [div_le_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_right hy hpa.le).trans
      ((mul_le_mul_of_nonneg_left hm' (by positivity)).trans_eq ?_)
    rw [← he]
    field_simp; ring

end DBox
end

/- A strict endpoint inequality, expressed as a concave quadratic in R. -/
noncomputable section
namespace DBox

def lam : ℝ := 256/1000
def margin (g r : ℝ) := 1138/1000*lam*r - lam^2 - g*r^2

lemma endpoints {g l r u : ℝ} (hg : 0 ≤ g) (hl : l ≤ r) (hu : r ≤ u)
    (hx : 0 < margin g l) (hy : 0 < margin g u) : 0 < margin g r := by
  unfold margin at *
  rcases le_total (g*(r+l)) (1138/1000*lam) with h|h
  · linarith only [hx,mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hl)]
  · have hh := h.trans (mul_le_mul_of_nonneg_left (add_le_add_right (hl.trans hu) _) hg)
    linarith only [hy,mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hu)]

lemma sharp_interval {m M : ℕ} (hm : 4 ≤ m) (h : m < M) (hM : 3*M < 5*m)
    {r : ℝ} (hl : 33/100 ≤ r) (hu : r ≤ (1+(m:ℝ)/M)/2) :
    0 < margin (allowance m M) r := by
  have hp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have he : (m:ℝ) < M := by exact_mod_cast h
  have hM' : (0:ℝ) < M := hp.trans he
  rcases eq_or_lt_of_le hm with hh|hh
  · subst m
    have hh : (5:ℝ) ≤ M := by exact_mod_cast h
    have hf : r ≤ 9/10 := by
      refine hu.trans ?_
      norm_num
      field_simp; linarith
    exact endpoints (by norm_num [allowance]) hl hf (by norm_num [margin,lam,allowance])
      (by norm_num [margin,lam,allowance])
  rw [allowance,if_neg (show m ≠ 3 by omega),if_neg (show m ≠ 4 by omega)]
  have hs : (3:ℝ)*M < 5*m := by exact_mod_cast hM
  refine endpoints (by positivity) hl hu ?_ ?_
  · unfold margin lam
    field_simp; linarith
  · unfold margin lam
    field_simp
    linarith only [pow_le_pow_left₀ (by positivity) hs.le 2,
      mul_le_mul_of_nonneg_right he.le hp.le,sq_pos_of_pos hp]

lemma sharp {D E u v : ℝ} {a b : ℕ} (h : Balance D E a b u v) (hn : a ≠ b)
    (hm : 3 ≤ min a b) (hM : 3*max a b < 5*min a b) (ht : a < b → 2*b < 3*a) :
    let r := radius a b (V D E a b u v)
    0 < r ∧ allowance (min a b) (max a b) < 1138/1000*(lam/r) - (lam/r)^2 := by
  intro r
  have hh : 0 < r ∧ 0 < margin (allowance (min a b) (max a b)) r := by
    rcases eq_or_lt_of_le hm with hs|hs
    · obtain ⟨hl,hu⟩ := h.small_radius hs.symm (by omega)
      exact ⟨lt_of_lt_of_le (by norm_num) hl,endpoints (by norm_num [allowance,hs.symm])
        hl hu (by norm_num [margin,lam,allowance,hs.symm]) (by norm_num [margin,lam,allowance,hs.symm])⟩
    · obtain ⟨hl,hu⟩ := h.large_radius hn hs hM ht
      exact ⟨lt_of_lt_of_le (by norm_num) hl,sharp_interval hs (by omega) hM hl hu⟩
  obtain ⟨hp,hq⟩ := hh
  refine ⟨hp,?_⟩
  field_simp
  unfold margin at hq
  linarith

end DBox
end

/- Choose the test vector proportional to (b-a)/(R M²) in every changed coordinate. -/
noncomputable section
namespace DBox

def rho (D E : ℝ) := (E^2-D^2)/(E^2+D^2)
def quot (D E : ℝ) := (E+D)/(E^2+D^2)

variable {D E u v : ℝ} {a b : ℕ}

lemma Balance.identity (h : Balance D E a b u v) :
    ((b:ℝ)-1-v) - ((a:ℝ)-1-u) =
    (1+quot D E)*((b:ℝ)-a) + 2*rho D E * V D E a b u v := by
  obtain ⟨hd,he⟩ := h.pos
  have hh : 0 < E^2+D^2 := by positivity
  have hp : 0 < D+E := by positivity
  unfold quot rho V
  field_simp
  linarith only [congrArg (fun x => (D+E)*x) h.he]

lemma residual_test {x t d M T a r q : ℝ} (hM : 0 < M) (ha : 0 < a) (hq : 0 ≤ q)
    (hx : x = (1+q)*d + 2*r*T) (ht : t*(T*a/M^2) = lam) (hp : 0 ≤ t) :
    4*r*lam*(d/a) + (1138/1000*t-t^2)*(d/M)^2 ≤
    2*(t*d/M^2)*x - (t*d/M^2*M)^2 - 2*(431/1000)*(d*(t*d/M^2)) := by
  have he : 4*r*lam*(d/a) = 4*r*T*(t*d/M^2) := by
    rw [← ht]; field_simp
  rw [he,hx]
  have hh : 0 ≤ q*t*(d/M)^2 := by positivity
  rw [div_pow] at hh
  simp only [div_pow]
  field_simp at hh ⊢
  linarith only [hh]

lemma Balance.residual_pos (h : Balance D E a b u v) (hn : a ≠ b)
    (hm : 3 ≤ min a b) (hM : 3*max a b < 5*min a b) (ht : a < b → 2*b < 3*a) :
    ∃ z : ℝ, 0 ≤ ((b:ℝ)-a)*z ∧
      4*rho D E*lam*(((b:ℝ)-a)/a) <
        residual a b (((b:ℝ)-1-v)-((a:ℝ)-1-u)) z := by
  let T := V D E a b u v
  let R := radius a b T
  let t := lam/R
  let d := (b:ℝ)-a
  let M := (↑(max a b):ℝ)
  have ha : (0:ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have hp : 0 < M := by unfold M; exact_mod_cast (show 0 < max a b by omega)
  have he : d ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hn.symm)
  obtain ⟨hr,hs⟩ := sharp h hn hm hM ht
  have hn' : 0 < R := hr
  have h1 : t*(T*a/M^2) = lam := div_mul_cancel₀ _ hn'.ne'
  have h2 : 0 ≤ t := div_nonneg (by norm_num [lam]) hn'.le
  have h3 : 0 ≤ quot D E := by
    obtain ⟨hd,he⟩ := h.pos
    unfold quot; positivity
  have h4 := residual_test hp ha h3 h.identity h1 h2
  have h5 := mul_lt_mul_of_pos_right hs (show 0 < (d/M)^2 from
    sq_pos_of_ne_zero (div_ne_zero he hp.ne'))
  have h6 := fares_all hn hm hM
  refine ⟨t*d/M^2,?_,?_⟩
  · change 0 ≤ d*(t*d/M^2)
    rw [← mul_div_assoc, mul_left_comm d,← sq]
    positivity
  · unfold residual
    rw [top,if_neg hn]
    change 4*rho D E*lam*(d/a) < 2*(t*d/M^2)*_ - (t*d/M^2*M)^2 -
      2*(431/1000)*(d*(t*d/M^2)) - d*(fares b-fares a)
    change allowance (min a b) (max a b) * (d/M)^2 <
      (1138/1000*t-t^2)*(d/M)^2 at h5
    change d*(fares b-fares a) ≤ allowance (min a b) (max a b) * (d/M)^2 at h6
    change 4*rho D E*lam*(d/a) + (1138/1000*t-t^2)*(d/M)^2 ≤
      2*(t*d/M^2)*_ - (t*d/M^2*M)^2 - 2*(431/1000)*(d*(t*d/M^2)) at h4
    linarith only [h4,h5,h6]

end DBox
end

/- The sum of relative side changes dominates the logarithmic volume change. The inequalities contradict. -/
noncomputable section
namespace DBox
open Finset
open scoped Classical

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {w : ι → ℝ} {a b : ι → ℕ}

lemma Collision.sum_sides (h : Collision w a b) :
    0 ≤ ∑ i, shift a b i / (a i:ℝ) := by
  have ha : ∀ i, (0:ℝ) < a i := fun i =>
    by exact_mod_cast (show 0 < a i by have := h.ha i; omega)
  have hb : ∀ i, (0:ℝ) < b i := fun i =>
    by exact_mod_cast (show 0 < b i by have := h.hb i; omega)
  have hp : (0:ℝ) < vol a :=
    by exact_mod_cast vol_pos (r:=a) (fun i => by have := h.ha i; omega)
  have he : (vol a:ℝ) ≤ vol b := by exact_mod_cast h.hd
  have hg := Real.log_le_log hp he
  rw [vol,vol,Nat.cast_prod,Nat.cast_prod,Real.log_prod (fun i _ => (ha i).ne'),
    Real.log_prod (fun i _ => (hb i).ne')] at hg
  refine le_trans (sub_nonneg.mpr hg) ?_
  rw [← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← Real.log_div (hb i).ne' (ha i).ne',shift,sub_div,div_self (ha i).ne']
  exact Real.log_le_sub_one_of_pos (div_pos (hb i) (ha i))

lemma Collision.impossible (h : Collision w a b) : False := by
  let k := 4 * rho (vol a) (vol b) * lam
  have hp : 0 ≤ k := by
    have hh : (vol a:ℝ) ≤ vol b := by exact_mod_cast h.hd
    have hx : 0 ≤ (vol b:ℝ)^2 - (vol a:ℝ)^2 :=
      sub_nonneg.mpr (pow_le_pow_left₀ (by positivity) hh _)
    unfold k rho lam
    positivity
  have hs : ∀ i, ∃ z : ℝ, 0 ≤ shift a b i*z ∧
      k*(shift a b i/a i) ≤ residual (a i) (b i) (bias w b i-bias w a i) z ∧
      (a i ≠ b i → k*(shift a b i/a i) < residual (a i) (b i) (bias w b i-bias w a i) z) := by
    intro i
    by_cases hn : a i = b i
    · exact ⟨0,by simp [shift,hn,residual]⟩
    obtain ⟨hm,hM,ht⟩ := h.compare i hn
    obtain ⟨z,hz,hz'⟩ := (h.bal i).residual_pos hn hm hM ht
    simp only [netBias,sub_sub_cancel] at hz'
    exact ⟨z,hz,hz'.le,fun _ => hz'⟩
  choose v hv using hs
  obtain ⟨i,hi⟩ := h.inc
  have hh : (∑ i, k*(shift a b i/a i)) <
      ∑ i, residual (a i) (b i) (bias w b i-bias w a i) (v i) :=
    sum_lt_sum (fun j _ => (hv j).2.1) ⟨i,mem_univ _,(hv i).2.2 hi.ne⟩
  rw [← mul_sum] at hh
  exact (global_bound h.hw h.ha h.hb (fun i hi => (h.compare i hi).1)
    (fun i => (hv i).1)).not_gt ((mul_nonneg hp h.sum_sides).trans_lt hh)

lemma injective_output (hw : Good w) (ha : ∀ i, 2 ≤ a i) (hb : ∀ i, 2 ≤ b i)
    (he : ∀ i, output w a i = output w b i) : a = b := by
  by_contra hn
  rcases le_total (vol a) (vol b) with h|h
  · exact Collision.impossible ⟨hw,ha,hb,h,hn,he⟩
  · exact Collision.impossible ⟨hw,hb,ha,h,Ne.symm hn,fun i => (he i).symm⟩

end DBox
end

open DBox in
theorem OMA_h2_proof : OMA.R_oeis_a220849_R1.H2 := by
  intro m n hm hlt _ hs _ _ _ he
  have hn := hm.trans hlt
  have heq : sizes m.primeFactors m = sizes m.primeFactors n := by
    refine injective_output (wt_good (primes_mem m)) (sizes_ge rfl) (sizes_ge hs.symm) ?_
    intro i
    rw [output_factor hm rfl i,output_factor hn hs.symm i,he]
  have hu : (fun i : m.primeFactors => m.factorization (i:ℕ)) =
      (fun i : m.primeFactors => n.factorization (i:ℕ)) :=
    funext fun i => Nat.succ.inj (congrFun heq i)
  exact hlt.ne ((expand_build hm (Finset.Subset.refl _)).symm.trans
    ((congrArg (build m.primeFactors) hu).trans (expand_build hn hs.symm.le)))


theorem OMA.solution : type_of% @OMA.S_oeis_a220849.main :=
  OMA.R_oeis_a220849_R1.main OMA_h1_proof OMA_h2_proof
