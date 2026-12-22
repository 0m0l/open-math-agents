import OMAStatements.S_oeis_a335898

/-!
# Growth and a finite occurrence test for the Booker–Alkan recursion

The sequence starts 1, 1. To compute the next term, divide each of the two
preceding indices by its own term, round down, and add the terms at those
two new indices. Altug Alkan, following a suggestion of Andrew Booker,
asks whether this visits every positive integer.

We prove that the values tend to infinity but grow more slowly than every
positive power of the index. For n at least eight the two children can be
ordered so that 2u ≤ n and 3v ≤ n. An affine majorant therefore improves
its slope by a factor of 5/6 at each iteration. Both child indices escape
to infinity, hence so do the values. Now both denominators eventually
exceed 2^k, giving a(n)^k ≤ C_k n for every k and every positive n.

Two explicit uniform estimates are 11 a(n)^2 ≤ 16 n (equality at n=11)
and 5 n ≤ 2·5^a(n). For the second, we bound each parent index by a
multiple of the product of its child indices and induct along the two
branches. Thus each positive v occurs only at indices n ≤ 2·5^(v-1).
Testing that entire finite prefix decides membership, including absence.
Every interval [t,2t−2] with t≥2 contains a term. The first eight
positive integers occur.

The two remaining assertions separate coverage modulo powers of two
from uniform control of the first visit to each nonzero residue.
Together they are equivalent to exact surjectivity. For sufficiency
one binary modulus 8^v suffices at target v. The general surjectivity
conjecture remains open.

Source: OEIS A335898 (2020), statement contributed by @eltociear.
-/

namespace BookerAlkan
open OMA.S_oeis_a335898

private theorem plen (j : ℕ) : (pref j).length=j+3 := by
  induction j with
  | zero => rfl
  | succ j ih => simp [pref,ih,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

private theorem next_agree (j i : ℕ) (hi : i < j+3) :
    (pref (j+1)).getD i 0=(pref j).getD i 0 := by
  rw [pref, List.getD_append _ _ _ _ (by rwa [plen])]

private theorem agree {j k i : ℕ} (hj : j ≤ k) (hi : i < j+3) :
    (pref k).getD i 0=(pref j).getD i 0 := by
  induction k, hj using Nat.le_induction with
  | base => rfl
  | succ k hk ih => rw [next_agree k i (by omega),ih]

private theorem read_at {i j : ℕ} (hi : i < j+3) : (pref j).getD i 0=a i := by
  unfold a
  rcases le_total i j with h|h
  · exact agree h (by omega)
  · exact (agree h hi).symm


theorem recurrence (k : ℕ) : a (k+3)=a (((k+2) / a (k+2)))+a (((k+1) / a (k+1))) := by
  rw [←read_at (j:=k+1) (by omega : k+3 < k+1+3),pref,
      List.getD_append_right _ _ _ _ (by rw [plen]),plen,Nat.sub_self]
  simp only [List.getD_cons_zero, Nat.reduceSubDiff]
  rw [read_at (by omega : k+2 < k+3),read_at (by omega : k+1 < k+3),
      read_at (by have := Nat.div_le_self (k+2) (a (k+2)); omega),
      read_at (by have := Nat.div_le_self (k+1) (a (k+1)); omega)]

theorem basic (n : ℕ) : a n ≤ n ∧ (0 < n → 0 < a n) ∧ (3 ≤ n → 2 ≤ a n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n < 5
    · interval_cases n <;> decide
    obtain ⟨k,rfl⟩ : ∃ k, n=k+3 := ⟨n-3,by omega⟩
    have h1 := ih (k+2) (by omega)
    have h2 := ih (k+1) (by omega)
    have c1 : 0 < ((k+2) / a (k+2)) := Nat.div_pos h1.1 (h1.2.1 (by omega))
    have c2 : 0 < ((k+1) / a (k+1)) := Nat.div_pos h2.1 (h2.2.1 (by omega))
    have l1 : ((k+2) / a (k+2)) ≤ (k+2)/2 := Nat.div_le_div_left (h1.2.2 (by omega)) (by decide)
    have l2 : ((k+1) / a (k+1)) ≤ (k+1)/2 := Nat.div_le_div_left (h2.2.2 (by omega)) (by decide)
    have b1 := ih (((k+2) / a (k+2))) (by omega)
    have b2 := ih (((k+1) / a (k+1))) (by omega)
    have := b1.2.1 c1
    have := b2.2.1 c2
    rw [recurrence]
    exact ⟨by omega,by omega,by omega⟩

theorem child_pos {j : ℕ} (h : 0 < j) : 0 < (j / a j) := Nat.div_pos (basic j).1 ((basic j).2.1 h)

theorem no_adjacent_twos {j : ℕ} (h : 6 ≤ j) (hj : a j=2) : 3 ≤ a (j+1) := by
  have lo : 3 ≤ (j / a j) := by rw [hj];omega
  obtain ⟨k,rfl⟩ : ∃ k,j=k+2 := ⟨j-2,by omega⟩
  rw [show k+2+1=k+3 by omega,recurrence]
  have := (basic _).2.2 lo
  have := (basic _).2.1 (child_pos (by omega : 0 < k+1))
  omega

/-- At least one of the two predecessor denominators is at least three. -/
theorem asymmetric_children {n : ℕ} (hn : 8 ≤ n) :
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ 2*u ≤ n ∧ 3*v ≤ n ∧ a n=a u+a v := by
  obtain ⟨k,rfl⟩ : ∃ k,n=k+3 := ⟨n-3,by omega⟩
  have ub (j m : ℕ) (h : m ≤ a j) : m*(j / a j) ≤ j :=
    (Nat.mul_le_mul_right ((j / a j)) h).trans (Nat.mul_div_le j (a j))
  have h1 := (basic (k+1)).2.2 (by omega)
  have h2 := (basic (k+2)).2.2 (by omega)
  have p1 := child_pos (by omega : 0 < k+1)
  have p2 := child_pos (by omega : 0 < k+2)
  by_cases big : 3 ≤ a (k+1)
  · exact ⟨_,_,p2,p1,(ub _ _ h2).trans (by omega),(ub _ _ big).trans (by omega),recurrence k⟩
  · have b := no_adjacent_twos (by omega : 6 ≤ k+1) (by omega : a (k+1)=2)
    exact ⟨_,_,p1,p2,(ub _ _ h1).trans (by omega),(ub _ _ b).trans (by omega),(recurrence k).trans (Nat.add_comm ..)⟩

/-- An affine majorant whose slope drops by a factor of 5/6 at each iteration. -/
theorem affine (j : ℕ) : ∃ C : ℕ, ∀ n, 6^j * a n ≤ 5^j*n + C := by
  induction j with
  | zero => exact ⟨0,fun n => by simpa using (basic n).1⟩
  | succ j ih =>
    obtain ⟨C,H⟩ := ih
    refine ⟨12*C+7*6^(j+1),fun n => ?_⟩
    by_cases h : 8 ≤ n
    · obtain ⟨u,v,_,_,hu,hv,he⟩ := asymmetric_children h
      have huv : 6*(u+v) ≤ 5*n := by omega
      have hmul := Nat.mul_le_mul_left (5^j) huv
      have hadd := Nat.add_le_add (H u) (H v)
      have h6 := Nat.mul_le_mul_left 6 hadd
      rw [he,pow_succ,pow_succ]
      nlinarith only [hmul,h6,Nat.zero_le (7*(6^j*6))]
    · have hb : a n ≤ 7 := (basic n).1.trans (by omega)
      have hm := Nat.mul_le_mul_left (6^(j+1)) hb
      omega

private theorem bernoulli (j : ℕ) : (5+j)*5^j ≤ 5*6^j := by
  induction j with
  | zero => decide
  | succ j ih =>
    have h := Nat.mul_le_mul_left 6 ih
    rw [pow_succ,pow_succ]
    nlinarith only [h,Nat.zero_le (j*5^j)]

/-- The sequence grows more slowly than any positive linear function. -/
theorem sublinear (D : ℕ) : ∃ N : ℕ, ∀ n ≥ N, D*a n ≤ n := by
  let j := 10*D
  obtain ⟨C,H⟩ := affine j
  refine ⟨C,fun n hn => ?_⟩
  have h := bernoulli j
  have hcoeff : 5*(2*D*5^j) ≤ 5*6^j := by
    dsimp [j] at h ⊢
    nlinarith only [h,Nat.zero_le (5^(10*D))]
  have hsmall : 2*D*5^j ≤ 6^j := by omega
  have lower := Nat.mul_le_mul_right (a n) hsmall
  have hpow : 1 ≤ 5^j := Nat.one_le_pow _ _ (by decide)
  have hcn := Nat.mul_le_mul_right n hpow
  have hub := H n
  by_contra! bad
  have hbad := Nat.mul_lt_mul_of_pos_right bad (by positivity : 0 < 5^j)
  nlinarith only [lower,hcn,hub,hn,hbad]

theorem child_escapes (D : ℕ) : ∃ N : ℕ, ∀ n ≥ N, D ≤ (n / a n) := by
  obtain ⟨N,H⟩ := sublinear D
  refine ⟨N+1, fun n hn => ?_⟩
  exact (Nat.le_div_iff_mul_le ((basic n).2.1 (by omega))).2 (H _ (by omega))

/-- Every fixed value disappears permanently after a finite index. -/
theorem escapes (t : ℕ) : ∃ N : ℕ, ∀ n ≥ N, t ≤ a n := by
  induction t with
  | zero => exact ⟨0,fun _ _ => Nat.zero_le _⟩
  | succ t ih =>
    obtain ⟨M,H⟩ := ih
    obtain ⟨N,hN⟩ := child_escapes M
    refine ⟨N+3,fun n hn => ?_⟩
    obtain ⟨k,rfl⟩ : ∃ k,n=k+3 := ⟨n-3,by omega⟩
    have h1 := H _ (hN (k+1) (by omega))
    have h2 := (basic _).2.1 (child_pos (by omega : 0 < k+2))
    rw [recurrence]
    omega

/-- For every k the kth power still admits a linear majorant. -/
theorem subpower (k : ℕ) : ∃ C : ℕ, 0 < C ∧ ∀ n, 0 < n → (a n)^k ≤ C*n := by
  obtain ⟨M,H⟩ := escapes (2^k)
  let C := (M+3)^k+1
  refine ⟨C,by dsimp [C];omega,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases small : n ≤ M+3
    · have hb := Nat.pow_le_pow_left ((basic n).1.trans small) k
      have hmul := Nat.mul_le_mul_left C hn
      dsimp [C] at *
      omega
    obtain ⟨j,rfl⟩ : ∃ j,n=j+3 := ⟨n-3,by omega⟩
    have bound (i : ℕ) (hi : M ≤ i) : 2^k*(i / a i) ≤ i :=
      (Nat.mul_le_mul_right ((i / a i)) (H i hi)).trans (Nat.mul_div_le i (a i))
    have aux (i : ℕ) (hi : 0 < i) (hm : M ≤ i) (hlt : i < j+3) :
        (2*a ((i / a i)))^k ≤ C*(j+3) := by
      have less : (i / a i) < j+3 := (Nat.div_le_self ..).trans_lt hlt
      have hchild := ih ((i / a i)) less (child_pos hi)
      rw [mul_pow]
      calc
        2^k*a ((i / a i))^k ≤ 2^k*(C*(i / a i)) := Nat.mul_le_mul_left _ hchild
        _ = C*(2^k*(i / a i)) := by ring
        _ ≤ C*(j+3) := Nat.mul_le_mul_left _ ((bound i hm).trans hlt.le)
    rw [recurrence]
    rcases le_total (a (((j+1) / a (j+1)))) (a (((j+2) / a (j+2)))) with h|h
    · exact (Nat.pow_le_pow_left (by omega : _ ≤ 2*a (((j+2) / a (j+2)))) k).trans
        (aux _ (by omega) (by omega) (by omega))
    · exact (Nat.pow_le_pow_left (by omega : _ ≤ 2*a (((j+1) / a (j+1)))) k).trans
        (aux _ (by omega) (by omega) (by omega))

end BookerAlkan

namespace BookerAlkan
open OMA.S_oeis_a335898

/-- The constant 16/11 is attained at index 11. -/
theorem sharp_square (n : ℕ) : 11*(a n)^2 ≤ 16*n ∧ (14 ≤ n → 4 ≤ a n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases sm : n < 16
    · interval_cases n <;> decide
    obtain ⟨j,rfl⟩ : ∃ j,n=j+3 := ⟨n-3,by omega⟩
    have aux (i : ℕ) (hi : 14 ≤ i) (hil : i < j+3) :
        11*(2*a ((i / a i)))^2 ≤ 16*(j+3) ∧ 3 ≤ (i / a i) := by
      obtain ⟨hpow,hfour⟩ := ih i hil
      have hu := (Nat.mul_le_mul_right ((i / a i)) (hfour hi)).trans (Nat.mul_div_le i (a i))
      have hloc := (ih ((i / a i)) ((Nat.div_le_self ..).trans_lt hil)).1
      constructor
      · nlinarith only [hu,hloc,hil.le]
      · apply (Nat.le_div_iff_mul_le ((basic i).2.1 (by omega))).2
        by_contra! bad
        have h5 : 5 ≤ a i := by omega
        have cross := Nat.mul_le_mul_right (a i) h5
        nlinarith only [hpow,cross,bad,(basic i).2.1 (by omega : 0 < i)]
    have h1 := aux (j+1) (by omega) (by omega)
    have h2 := aux (j+2) (by omega) (by omega)
    rw [recurrence]
    constructor
    · rcases le_total (a (((j+1) / a (j+1)))) (a (((j+2) / a (j+2)))) with h|h
      · exact (Nat.mul_le_mul_left 11 (Nat.pow_le_pow_left (by omega : _ ≤ 2*a (((j+2) / a (j+2)))) 2)).trans h2.1
      · exact (Nat.mul_le_mul_left 11 (Nat.pow_le_pow_left (by omega : _ ≤ 2*a (((j+1) / a (j+1)))) 2)).trans h1.1
    · have b1 := (basic _).2.2 h1.2
      have b2 := (basic _).2.2 h2.2
      omega

theorem square_equality : 11*(a 11)^2 = 16*11 := by decide

private theorem backward_product (j : ℕ) : 2*(j+3) ≤ 5*((j+2) / a (j+2))*((j+1) / a (j+1)) := by
  by_cases sm : j < 20
  · interval_cases j <;> decide
  have aux (i : ℕ) (hi : 20 ≤ i) : 2*(i+2) ≤ 5*((i / a i))^2 := by
    have h := (sharp_square i).1
    have hp := (basic i).2.1 (by omega : 0 < i)
    have hq : i < ((i / a i)+1)*a i :=
      (Nat.div_lt_iff_lt_mul hp).1 (by omega)
    have hupper : 11*a i < 16*((i / a i)+1) := by
      suffices hh : (11*a i)*a i < (16*((i / a i)+1))*a i from Nat.lt_of_mul_lt_mul_right hh
      nlinarith only [h,hq]
    have hc : 4 ≤ (i / a i) := by
      by_contra! bad
      have : a i ≤ 5 := by omega
      have bound := Nat.mul_le_mul (by omega : (i / a i)+1 ≤ 4) this
      omega
    have scale := Nat.mul_lt_mul_of_pos_left hupper (by omega : 0 < (i / a i)+1)
    have diff : (i / a i)=(i / a i)-4+4 := by omega
    rw [diff] at scale hq ⊢
    nlinarith only [scale,hq,Nat.zero_le (((i / a i)-4)^2),Nat.zero_le ((i / a i)-4)]
  have h1 := aux (j+1) (by omega)
  have h2 := aux (j+2) (by omega)
  rcases le_total (((j+1) / a (j+1))) (((j+2) / a (j+2))) with h|h
  · have hs := Nat.mul_le_mul_right (((j+1) / a (j+1))) h
    nlinarith only [hs,h1]
  · have hs := Nat.mul_le_mul_left (((j+2) / a (j+2))) h
    nlinarith only [hs,h2]

/-- An explicit finite cutoff for all occurrences of every value. -/
theorem index_bound (n : ℕ) : 5*n ≤ 2*5^(a n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n < 3
    · interval_cases n <;> decide
    obtain ⟨j,rfl⟩ : ∃ j,n=j+3 := ⟨n-3,by omega⟩
    have h1 := ih (((j+1) / a (j+1))) ((Nat.div_le_self ..).trans_lt (by omega : j+1 < j+3))
    have h2 := ih (((j+2) / a (j+2))) ((Nat.div_le_self ..).trans_lt (by omega : j+2 < j+3))
    have prod := Nat.mul_le_mul h2 h1
    have ind := backward_product j
    rw [recurrence,pow_add]
    nlinarith only [prod,ind]

theorem finite_test {v : ℕ} : (∃ n, 0<n ∧ a n=v) ↔
    ∃ n, 0<n ∧ 5*n ≤ 2*5^v ∧ a n=v := by
  constructor
  · rintro ⟨n,h,rfl⟩
    exact ⟨n,h,index_bound n,rfl⟩
  · rintro ⟨n,h,_,e⟩
    exact ⟨n,h,e⟩

end BookerAlkan

namespace BookerAlkan
open OMA.S_oeis_a335898

/-- A terminating test for each individual target, including a negative answer. -/
theorem bool_test (v : ℕ) : (∃ n : ℕ, 0<n ∧ a n=v) ↔
    ((List.range (2*5^v/5+1)).any (fun n => decide (0<n ∧ a n=v))) = true := by
  rw [finite_test,List.any_eq_true]
  simp only [List.mem_range,decide_eq_true_eq]
  constructor
  · rintro ⟨n,pos,cap,eqn⟩
    exact ⟨n,by omega,pos,eqn⟩
  · rintro ⟨n,cap,pos,eqn⟩
    exact ⟨n,pos,by omega,eqn⟩

/-- At first passage of a level t ≥ 2, both summands are at most t-1. -/
theorem window (t : ℕ) (ht : 2≤t) : ∃ n, 0<n ∧ t ≤ a n ∧ a n ≤ 2*t-2 := by
  classical
  obtain ⟨N,H⟩ := escapes t
  let P := fun n : ℕ => t ≤ a n
  have existsP : ∃ n, P n := ⟨N,H _ le_rfl⟩
  let n := Nat.find existsP
  have hn : t ≤ a n := Nat.find_spec existsP
  have h3 : 3≤n := by
    by_contra! small
    have hbase : ∀ k, k<3 → a k ≤ 1 := by intro k hk; interval_cases k <;> decide
    have := hbase n small
    omega
  obtain ⟨j,hj⟩ : ∃ j,n=j+3 := ⟨n-3,by omega⟩
  have aux (i : ℕ) (h : i<n) : a ((i / a i))<t := by
    have lt : (i / a i) < n := (Nat.div_le_self ..).trans_lt h
    exact Nat.lt_of_not_ge (Nat.find_min existsP lt)
  have h1 := aux (j+1) (by omega)
  have h2 := aux (j+2) (by omega)
  exact ⟨n,by omega,hn,by rw [hj,recurrence];omega⟩

set_option maxRecDepth 3500 in
/-- The first eight positive integers occur, so every nonzero residue class modulo eight occurs. -/
theorem small_values {v : ℕ} (hv : 0<v) (ht : v≤8) : ∃ n, 0<n ∧ a n=v := by
  interval_cases v
  exacts [⟨1,by decide,by decide⟩, ⟨3,by decide,by decide⟩,
    ⟨7,by decide,by decide⟩, ⟨11,by decide,by decide⟩,
    ⟨29,by decide,by decide⟩, ⟨36,by decide,by decide⟩,
    ⟨67,by decide,by decide⟩, ⟨70,by decide,by decide⟩]

end BookerAlkan

namespace OMA.R_oeis_a335898_R1
open OMA.S_oeis_a335898 BookerAlkan

/-- Does the sequence visit all nonzero residue classes modulo every power of two? -/
def H1 : Prop := ∀ k r : ℕ, 0 < r → r < 2^k →
    ∃ n : ℕ, 0 < n ∧ a n % 2^k = r

/-- Is the first visit to a nonzero residue r always early enough in terms of
r alone, uniformly over the binary precision? -/
def H2 : Prop := ∀ k n : ℕ, 0 < n → 0 < a n % 2^k →
    (∀ m, 0 < m → m < n → a m % 2^k ≠ a n % 2^k) →
    5*n ≤ 2*5^(a n % 2^k)

theorem necessary (S : type_of% @OMA.S_oeis_a335898.main) : H1 ∧ H2 := by
  constructor
  · intro k r hr lt
    obtain ⟨n,pos,e⟩ := S r hr
    exact ⟨n,pos,by rw [e,Nat.mod_eq_of_lt lt]⟩
  · intro k n hn hr first
    obtain ⟨m,pos,hit⟩ := S _ hr
    have hmod := Nat.mod_lt (a n) (by positivity : 0 < 2^k)
    have eqmod : a m % 2^k = a n % 2^k := by rw [hit,Nat.mod_eq_of_lt hmod]
    have hle : n ≤ m := by
      by_contra! h
      exact first m pos h eqmod
    have hb := index_bound m
    rw [hit] at hb
    omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a335898.main := by
  classical
  intro cover early v hv
  let k := 3*v
  have big : 5^v < 2^k := by
    change 5^v < 2^(3*v)
    rw [pow_mul]
    exact Nat.pow_lt_pow_left (by decide : 5 < 2^3) (by omega)
  have vsmall : v < 2^k := by
    have b : v < 2^v := Nat.lt_two_pow_self
    exact b.trans_le (Nat.pow_le_pow_right (by decide) (by dsimp [k];omega))
  let P := fun n : ℕ => 0<n ∧ a n % 2^k = v
  have existsP : ∃ n, P n := cover k v hv vsmall
  let m := Nat.find existsP
  obtain ⟨pos,cong⟩ := Nat.find_spec existsP
  have hm : 5*m ≤ 2*5^v := by
    rw [←cong]
    apply early _ _ pos (by omega)
    intro u hpos hlt eqn
    exact Nat.find_min existsP hlt ⟨hpos,eqn.trans cong⟩
  have bound := (basic m).1
  have lt : a m < 2^k := by omega
  exact ⟨m,pos,by rwa [Nat.mod_eq_of_lt lt] at cong⟩

end OMA.R_oeis_a335898_R1
