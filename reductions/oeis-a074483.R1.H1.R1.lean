import OMAReductions.R_oeis_a074483_R1

/-!
# Dyadic growth on rows of A074483 that miss their exact rays

At denominator t = k+n, use the shifted quotient p = b(n,k)/(t+1).
It is nondecreasing, with jumps of size one. On a plateau the positive
remainder doubles before a wrap, while the complementary gap plus one
doubles during consecutive wraps. When 4p+4 ≤ t this bounds the length
of a plateau by twice a binary logarithm. Counting disjoint windows
gives a lower bound on jumps on each dilute dyadic interval.

Source: https://oeis.org/A074483 and the parent reduction's fixed_ray.
-/

namespace OMA.R_oeis_a074483_R1_H1_R1


open OMA.S_oeis_a074483

theorem size_bound (n k : Nat) (hk : 0 < k) :
    2*b n k ≤ (k+n)*(k+n+1) := by
  cases k with
  | zero => omega
  | succ j =>
    induction j with
    | zero =>
      change 2 ≤ (1+n)*(1+n+1)
      exact Nat.mul_le_mul (by omega : 1 ≤ 1+n) (by omega : 2 ≤ 1+n+1)
    | succ j ih =>
      let t := j+1+n
      have hi : 2*b n (j+1) ≤ t*(t+1) := ih (by omega)
      have hr := Nat.mod_lt (b n (j+1)) (show 0<t by dsimp [t]; omega)
      change 2*(b n (j+1) + b n (j+1)%t) ≤ (j+1+1+n)*(j+1+1+n+1)
      rw [show j+1+1+n = t+1 by dsimp [t]; omega]
      have he : (t+1)*(t+1+1) = t*(t+1)+2*t+2 := by
        simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one,Nat.two_mul]
        omega
      rw [he,Nat.mul_add]
      omega

/-- The full excess relative to the old ray, before taking a new quotient. -/
theorem excess_step (t v : Nat) (ht : 0<t) (hsize : 2*v ≤ t*(t+1)) :
    let p := v/(t+1)
    let u := v%(t+1)
    v+v%t = p*(t+2)+(if p+u < t then 2*u else 2*u-t) := by
  let p := v/(t+1)
  let u := v%(t+1)
  have hquot : p*(t+1) ≤ v := Nat.div_mul_le_self .. 
  have hp : 2*p ≤ t := by
    apply Nat.le_of_mul_le_mul_right (c:=t+1) _ (by omega)
    rw [Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left 2 hquot) hsize
  have hu : u < t+1 := Nat.mod_lt v (by omega)
  have hv : (p+u)+t*p = v := by
    have h : u+(t+1)*p=v := Nat.mod_add_div .. 
    rw [Nat.add_mul,Nat.one_mul] at h
    omega
  have hr : v%t = (p+u)%t := by
    calc v%t = ((p+u)+t*p)%t := congrArg (fun x => x%t) hv.symm
         _ = _ := Nat.add_mul_mod_self_left .. 
  change v+v%t = p*(t+2)+(if p+u<t then 2*u else 2*u-t)
  rw [hr,Nat.mul_add,Nat.mul_comm p t,Nat.mul_two]
  by_cases h : p+u<t
  · rw [if_pos h,Nat.mod_eq_of_lt h]
    omega
  · have hlt : p+u-t < t := by omega
    rw [if_neg h,Nat.mod_eq_sub_mod (by omega : t ≤ p+u),Nat.mod_eq_of_lt hlt]
    omega

theorem quotient_step (t v : Nat) (ht : 0<t) (hv : 2*v ≤ t*(t+1)) :
    v/(t+1) ≤ (v+v%t)/(t+2) ∧ (v+v%t)/(t+2) ≤ v/(t+1)+1 := by
  let p := v/(t+1)
  let u := v%(t+1)
  let z := if p+u<t then 2*u else 2*u-t
  have he : v+v%t = p*(t+2)+z := excess_step t v ht hv
  have hu : u<t+1 := Nat.mod_lt v (by omega)
  have hz : z < 2*(t+2) := by dsimp [z]; split <;> omega
  refine ⟨(Nat.le_div_iff_mul_le (by omega)).mpr (by change p*(t+2) ≤ _; omega),?_⟩
  have hmax : v+v%t < (p+2)*(t+2) := by rw [Nat.add_mul]; omega
  have h := (Nat.div_lt_iff_lt_mul (by omega : 0<t+2)).mpr hmax
  change (v+v%t)/(t+2) ≤ p+1
  omega

theorem shift_bounds (n k : Nat) (hk : 0<k) :
    b n k/(k+n+1) ≤ b n (k+1)/(k+1+n+1) ∧
    b n (k+1)/(k+1+n+1) ≤ b n k/(k+n+1)+1 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [show b n (j.succ+1) = b n j.succ+b n j.succ%(j.succ+n) by rfl,
    show j.succ+1+n+1=j.succ+n+2 by omega]
  exact quotient_step _ _ (by omega) (size_bound n j.succ (by omega))

theorem shift_mono (n k : Nat) (hk : 0<k) :
    b n k/(k+n+1) ≤ b n (k+1)/(k+1+n+1) := (shift_bounds n k hk).1

private theorem plateau_digits {u : Nat → Nat} {t p L : Nat}
    (ht : 4*p+4 ≤ t) (cap : t+(2*L+4) ≤ 2^L) (hpos : 0 < u 0)
    (bounded : ∀ i, i ≤ 2*L+4 → u i ≤ t+i)
    (low : ∀ i, i < 2*L+4 → p+u i < t+i → u (i+1) = 2*u i)
    (high : ∀ i, i < 2*L+4 → t+i ≤ p+u i → u (i+1)+(t+i) = 2*u i) : False := by
  have doubled : 2^(L+1) = 2^L*2 := Nat.pow_succ _ _
  have powpos : 0 < 2^L := Nat.two_pow_pos L
  have found : ∃ i, i ≤ L ∧ t+i ≤ p+u i := by
    apply Classical.byContradiction
    intro none
    have growth : ∀ j, j ≤ L+1 → 2^j ≤ u j := by
      intro j
      induction j with
      | zero => intro _; simp only [Nat.pow_zero]; omega
      | succ j ih =>
        intro hj
        have small : p+u j < t+j := by
          have ne : ¬ t+j ≤ p+u j := fun h => none ⟨j,by omega,h⟩
          omega
        have update := low j (by omega) small
        have prev := ih (by omega)
        rw [Nat.pow_succ]
        omega
    have g := growth (L+1) (by omega)
    have bound := bounded (L+1) (by omega)
    omega
  obtain ⟨a,ha,first⟩ := found
  have advance (i : Nat) (hi : i+2 ≤ 2*L+4) (atop : t+i ≤ p+u i) :
      t+(i+1) ≤ p+u (i+1) := by
    by_cases next : t+(i+1) ≤ p+u (i+1)
    · exact next
    have update := high i (by omega) atop
    have update' := low (i+1) (by omega) (by omega)
    have bound := bounded (i+2) hi
    change u (i+2) = 2*u (i+1) at update'
    omega
  have run : ∀ j, j ≤ L+1 →
      (t+(a+j) ≤ p+u (a+j)) ∧ 2^j ≤ t+(a+j)-u (a+j)+1 := by
    intro j
    induction j with
    | zero =>
      intro _
      exact ⟨first, by simp⟩
    | succ j ih =>
      intro hj
      obtain ⟨top,g⟩ := ih (by omega)
      have nxt := advance (a+j) (by omega) top
      have update := high (a+j) (by omega) top
      have curr := bounded (a+j) (by omega)
      have later := bounded (a+j+1) (by omega)
      refine ⟨nxt,?_⟩
      rw [Nat.pow_succ]
      change 2^j*2 ≤ t+(a+j+1)-u (a+j+1)+1
      have d0 := Nat.sub_add_cancel curr
      have d1 := Nat.sub_add_cancel later
      omega
  have last := (run (L+1) (by omega)).2
  omega

theorem plateau_escape {v : Nat → Nat} {t p L : Nat}
    (step : ∀ i, v (i+1) = v i + v i % (t+i))
    (ht : 4*p+4 ≤ t) (cap : t+(2*L+4) ≤ 2^L)
    (nonray : v 0 ≠ p*(t+1))
    (flat : ∀ i, i ≤ 2*L+4 → v i / (t+i+1) = p) : False := by
  let u (i : Nat) := v i % (t+i+1)
  have form (i : Nat) (hi : i ≤ 2*L+4) : v i = p*(t+i+1)+u i := by
    have h := Nat.div_add_mod (v i) (t+i+1)
    rw [flat i hi, Nat.mul_comm (t+i+1) p] at h
    exact h.symm
  have bounded (i : Nat) : u i ≤ t+i := by
    have h := Nat.mod_lt (v i) (by omega : 0 < t+i+1)
    dsimp [u]; omega
  have positive : 0 < u 0 := by
    have h := form 0 (by omega)
    simp only [Nat.add_zero] at h
    omega
  apply plateau_digits (u := u) ht cap positive (fun i _ => bounded i)
  · intro i hi small
    have cur := form i (by omega)
    have nxt := form (i+1) (by omega)
    have e : v i = p*(t+i)+(p+u i) := by
      rw [cur,Nat.mul_add,Nat.mul_one,Nat.add_assoc]
    have rem : v i % (t+i) = p+u i := by
      rw [e,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt small]
    have update := step i
    rw [rem] at update
    rw [show t+(i+1)+1 = (t+i)+2 by omega,Nat.mul_add] at nxt
    omega
  · intro i hi top
    have cur := form i (by omega)
    have nxt := form (i+1) (by omega)
    have e : v i = p*(t+i)+(p+u i) := by
      rw [cur,Nat.mul_add,Nat.mul_one,Nat.add_assoc]
    let r := p+u i-(t+i)
    have hrlt : r < t+i := by dsimp [r]; have := bounded i; omega
    have e' : v i = (p+1)*(t+i)+r := by dsimp [r]; rw [Nat.add_mul,Nat.one_mul]; omega
    have rem : v i % (t+i) = r := by
      rw [e',Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hrlt]
    have update := step i
    rw [rem] at update
    rw [show t+(i+1)+1 = (t+i)+2 by omega,Nat.mul_add] at nxt
    dsimp [r] at update
    omega

open OMA.S_oeis_a074483

theorem row_plateau_escape {n K p L : Nat} (hk : 0 < K)
    (ht : 4*p+4 ≤ K+n) (cap : K+n+(2*L+4) ≤ 2^L)
    (nonray : b n K ≠ p*(K+n+1))
    (flat : ∀ i, i ≤ 2*L+4 → b n (K+i) / (K+i+n+1) = p) : False := by
  apply plateau_escape (v := fun i => b n (K+i)) (t := K+n) (p := p) (L := L) _ ht cap
  · exact nonray
  · intro i hi
    simpa only [show K+n+i = K+i+n by omega] using flat i hi
  · intro i
    cases K with
    | zero => omega
    | succ K =>
      have morph : K+1+i = (K+i)+1 := by omega
      simp only [show K+1+(i+1) = (K+i)+2 by omega, morph,
        show (K+1+n)+i = (K+i)+1+n by omega]
      rfl

/-- Pointwise monotonicity on the block follows from the adjacent-step version. -/
theorem mono_on_block (f : Nat → Nat) (K T : Nat)
    (step : ∀ x, K ≤ x → x < K+T → f x ≤ f (x+1)) :
    ∀ x y, K ≤ x → x ≤ y → y ≤ K+T → f x ≤ f y := by
  intro x y hx hxy
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hxy
  clear hxy
  induction d with
  | zero => simp
  | succ d ih =>
    intro hend
    exact Nat.le_trans (ih (by omega)) (step (x+d) (by omega) (by omega))

/-- Every complete block contributes at least one integer increase. -/
theorem complete_blocks (f : Nat → Nat) (K T D : Nat)
    (rise : ∀ x, K ≤ x → x+D ≤ K+T → f x < f (x+D)) :
    ∀ b : Nat, D*b ≤ T → f K + b ≤ f (K+D*b) := by
  intro b
  induction b with
  | zero => simp
  | succ b ih =>
    intro hb
    rw [Nat.mul_succ] at hb ⊢
    have hprev := ih (by omega)
    have hnext := rise (K+D*b) (by omega) (by omega)
    rw [Nat.add_assoc] at hnext
    omega





/-- A dilute dyadic interval forces logarithmically frequent increases,
unless the orbit hits an exact ray in that very interval. -/
theorem dyadic_jumps {n j : Nat} (hn : n ≤ 2^j)
    (small : 4*(b n (2^j+2^j)/(2^j+2^j+n+1))+4 ≤ 2^j)
    (miss : ∀ k, 2^j ≤ k → k ≤ 2^j+2^j → ∀ q, q < k+n → b n k ≠ q*(k+n+1)) :
    2^j < (2*(j+2)+4)*((b n (2^j+2^j)/(2^j+2^j+n+1))-(b n (2^j)/(2^j+n+1))+1) := by
  let p (n k : Nat) := b n k / (k+n+1)
  let T := 2^j
  let D := 2*(j+2)+4
  have tpos : 0 < T := Nat.two_pow_pos j
  have dpos : 0 < D := by dsimp [D]; omega
  have cap : 2^(j+2) = 4*T := by
    dsimp [T]
    rw [Nat.pow_succ,Nat.pow_succ]; omega
  have monotone := mono_on_block (p n) T T
    (fun x hx _ => shift_mono n x (by omega))
  have rise (x : Nat) (hx : T ≤ x) (he : x+D ≤ T+T) : p n x < p n (x+D) := by
    apply Classical.byContradiction
    intro noRise
    have last := monotone x (T+T) hx (by omega) (by omega)
    change 4*p n (T+T)+4 ≤ T at small
    apply row_plateau_escape (n:=n) (K:=x) (p:=p n x) (L:=j+2)
      (by omega) (by omega) (by change x+n+D ≤ _; rw [cap]; change n ≤ T at hn; omega)
      (miss x hx (by omega) (p n x) (by omega))
    intro i hi
    change p n (x+i) = p n x
    change i ≤ D at hi
    have lo := monotone x (x+i) hx (by omega) (by omega)
    have up := monotone (x+i) (x+D) (by omega) (by omega) he
    omega
  have div := Nat.mod_add_div T D
  have rem := Nat.mod_lt T dpos
  have num := complete_blocks (p n) T T D rise (T/D) (by omega)
  have finalBlock := monotone (T+D*(T/D)) (T+T) (by omega) (by omega) (by omega)
  have mult := Nat.mul_le_mul_left D (show T/D ≤ p n (T+T)-p n T by omega)
  change T < D*(p n (T+T)-p n T+1)
  rw [Nat.mul_succ]; omega

/-- Every row missing the fixed rays satisfies the dyadic lower bound. -/
theorem dyadic_growth {n j : Nat} (hn : n ≤ 2^j)
    (miss : ∀ k, 2^j ≤ k → k ≤ 2^j+2^j → ∀ q, q < k+n → b n k ≠ q*(k+n+1)) :
    2^j < (2*(j+2)+4)*((b n (2^j+2^j)/(2^j+2^j+n+1))+1) := by
  let p (n k : Nat) := b n k / (k+n+1)
  let T := 2^j
  let D := 2*(j+2)+4
  by_cases low : 4*p n (T+T)+4 ≤ T
  · have h := dyadic_jumps hn low miss
    exact Nat.lt_of_lt_of_le h (Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.sub_le _ _)))
  · have hd : 4 ≤ D := by dsimp [D]; omega
    have hm := Nat.mul_le_mul_right (p n (T+T)+1) hd
    change T < D*(p n (T+T)+1)
    omega

/-- An eventually nondecreasing ordinary quotient eventually stays in the
dilute regime at dyadic endpoints. -/
def H1 : Prop := ∀ n : Nat, ¬ (∃ j : Nat, 3 ≤ j ∧ n+j+2 = 2^j) →
    (∃ K : Nat, ∀ k ≥ K, b n k / (k+n) ≤ b n (k+1) / (k+1+n)) →
    ∃ J : Nat, ∀ j ≥ J, let T := 2^j
      4*(b n (T+T)/(T+T+n+1))+4 ≤ T

/-- On arbitrarily late dyadic intervals, the shifted quotient has at
most T/D−1 increases in the sense D*(increases+1) ≤ T. -/
def H2 : Prop := ∀ n : Nat, ¬ (∃ j : Nat, 3 ≤ j ∧ n+j+2 = 2^j) →
    (∃ K : Nat, ∀ k ≥ K, b n k / (k+n) ≤ b n (k+1) / (k+1+n)) →
    ∀ J : Nat, ∃ j ≥ J, let T := 2^j
      (2*(j+2)+4)*(b n (T+T)/(T+T+n+1)-b n T/(T+n+1)+1) ≤ T

theorem main : H1 → H2 → OMA.R_oeis_a074483_R1.H1 := by
  intro dilute sparse n hn hm
  obtain ⟨J,hJ⟩ := dilute n hn hm
  obtain ⟨j,hj,slow⟩ := sparse n hn hm (J+n)
  let T := 2^j
  have big : n ≤ T := Nat.le_trans (by omega : n ≤ j) (Nat.le_of_lt (Nat.lt_two_pow_self))
  have pos : 0 < T := Nat.two_pow_pos j
  have low := hJ j (by omega)
  have hit : ∃ k, T ≤ k ∧ k ≤ T+T ∧ ∃ q, q < k+n ∧ b n k = q*(k+n+1) := by
    apply Classical.byContradiction
    intro none
    have fast := dyadic_jumps big low (fun k a b' q c e => none ⟨k,a,b',q,c,e⟩)
    exact Nat.not_lt_of_ge slow fast
  obtain ⟨k,hk,_,q,hq,e⟩ := hit
  refine ⟨q,k,?_⟩
  intro m hm'
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hm'
  rw [OMA.R_oeis_a074483_R1.fixed_ray (by omega : 0 < k) hq e d]
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
  rw [Nat.mul_add,Nat.mul_one,Nat.succ_mul]
  omega

end OMA.R_oeis_a074483_R1_H1_R1
