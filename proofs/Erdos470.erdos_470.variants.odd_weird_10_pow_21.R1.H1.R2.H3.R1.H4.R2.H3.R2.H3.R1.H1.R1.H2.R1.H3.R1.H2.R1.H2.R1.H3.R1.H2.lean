import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1
/-
Erdős 470, a case of Fang's bound (arXiv:2207.12906).
Astra 6.3 Medium, extending the team's maximal subset-sum band argument.
Grow the represented interval by the smaller remaining prime. Bound the
larger prime using the size cutoff and monotonicity of abundancy. To
exclude excesses 2 and 6, certify the exponent cases and test the allowed
progressions for the product or for the final prime power. The sum of
the proper divisors of a prime power divides the power minus one.
-/
open Finset
private def wt (s : Finset ℕ) := ∑ x ∈ s, x
private def hits (s : Finset ℕ) (i : ℕ) := ∃ t ⊆ s, wt t = i
private def band (s : Finset ℕ) (a : ℕ) :=
  ∀ i, a ≤ i → i + a ≤ wt s → hits s i

private lemma add_hit {s : Finset ℕ} {d i : ℕ} (hd : d ∉ s) (h : hits s i) :
    hits (insert d s) (d+i) := by
  obtain ⟨t,ht,rfl⟩ := h
  exact ⟨insert d t, insert_subset_insert d ht, sum_insert (fun h => hd (ht h))⟩

private lemma old_hit {s : Finset ℕ} {d i : ℕ} (h : hits s i) :
    hits (insert d s) i := by
  obtain ⟨t,ht,rfl⟩ := h
  exact ⟨t,ht.trans (subset_insert _ _), rfl⟩

private lemma add_band {s : Finset ℕ} {d a : ℕ} (hd : d ∉ s) (h : band s a)
    (hb : d + 2*a ≤ wt s + 1) : band (insert d s) a := by
  intro i hi hu
  rw [show wt (insert d s) = d + wt s from sum_insert hd] at hu
  by_cases lo : i+a ≤ wt s
  · exact old_hit (h _ hi lo)
  · rw [show i=d+(i-d) by omega]
    exact add_hit hd (h _ (by omega) (by omega))

private def sig (n : ℕ) := ∑ d ∈ n.divisors, d

private lemma sig_mul {a b : ℕ} (h : a.Coprime b) :
    sig (a*b) = sig a * sig b := h.sum_divisors_mul

private lemma sig_prime {p : ℕ} (h : p.Prime) : sig p = 1+p := by
  simpa [sig, Finset.sum_range_succ] using
    (Nat.sum_divisors_prime_pow (k := 1) (f := fun i => i) h)

private def geomSum (x : ℕ) : ℕ → ℕ
  | 0 => 1
  | e+1 => geomSum x e + x^(e+1)

private lemma geomEq (x e : ℕ) : x*geomSum x e+1 = geomSum x e+x*x^e := by
  induction e with
  | zero => simp [geomSum,add_comm]
  | succ e ih =>
    rw [geomSum,pow_succ]
    nlinarith only [ih]

private lemma geomBig (x e : ℕ) : x^e ≤ geomSum x e := by
  cases e with
  | zero => simp [geomSum]
  | succ e => rw [geomSum]; omega

private lemma sigSum {x : ℕ} (X : x.Prime) (e : ℕ) : sig (x^e) = geomSum x e := by
  unfold sig
  rw [Nat.sum_divisors_prime_pow (f:=fun i => i) X]
  induction e with
  | zero => simp [geomSum]
  | succ e ih => rw [Finset.sum_range_succ,ih,geomSum]

private lemma geomRate {x u : ℕ} (h : u+1 ≤ x) (e : ℕ) :
    u*geomSum x e ≤ (u+1)*x^e := by
  have aux := Nat.mul_le_mul_left (x-(u+1)) (geomBig x e)
  have t := Nat.sub_add_cancel h
  nlinarith only [geomEq x e,aux,congrArg (fun i => i*geomSum x e) t,congrArg (fun i => i*x^e) t]

private lemma singlePower {x a : ℕ} (b : 0<a) (h : 1<x) :
    x^a < geomSum x a ∧ geomSum x a-x^a ∣ x^a-1 := by
  have low : 1 ≤ x^a := Nat.one_le_pow _ _ (by omega)
  have eq : (geomSum x a-x^a)*(x-1) = x^a-1 := by
    have lt := geomBig x a
    have ht : 1 ≤ x := by omega
    have e := Nat.sub_add_cancel ht
    have l := Nat.sub_add_cancel lt
    have f := Nat.sub_add_cancel low
    nlinarith only [geomEq x a,f,congrArg (fun i => i*x) l,l,congrArg (fun i => (geomSum x a-x^a)*i) e]
  have pos : 0 < geomSum x a - x^a := Nat.pos_of_mul_pos_right
    (show 0 < (geomSum x a-x^a)*(x-1) by rw [eq]; have := Nat.le_self_pow b.ne' x;omega)
  exact ⟨by omega, x-1,eq.symm⟩
private def period (M : ℕ) := if 3 ∣ M then M/3 else M

private lemma progression {A M x m v : ℕ}
    (eq : A*m+3=M*v) (inv : A*x%M=3) : period M ∣ m+x := by
  have splitA : A*x = 3+M*(A*x/M) := by rw [← inv,Nat.mod_add_div]
  have d : M ∣ 3*(m+x) := by
    have witness : x*(A*m+3) = M*((A*x/M)*m)+3*(m+x) := by
      calc
        _ = (A*x)*m+3*x := by ring
        _ = _ := by nth_rw 1 [splitA]; ring
    rw [eq] at witness
    exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp
      (witness ▸ dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  unfold period
  split
  next h =>
    have e := Nat.mul_div_cancel' h
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0<3) (by rw [e]; exact d)
  next h =>
    exact ((show Nat.Prime 3 by decide).coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_left d

private def progress (A M : ℕ) : ℕ → ℕ → Bool
  | n,0 => decide (10^21 ≤ 1*A*n)
  | n,k+1 =>
    let v := (A*n+3)/M
    decide (¬ (n < v ∧ v-n ∣ n-1)) && progress A M (n+period M) k

private lemma progress_sound {A M m v : ℕ} (pos : 0 < M) (top : 1*A*m < 10^21)
    (eq : A*m+3=M*v) (ad : m < v ∧ v-m ∣ m-1)
    (n k : ℕ) (h : progress A M n k = true)
    (j : ℕ) (hj : m=n+period M*j) : False := by
  induction k generalizing n j with
  | zero =>
    have big : 10^21 ≤ 1*A*n := of_decide_eq_true h
    exact top.not_ge (big.trans (Nat.mul_le_mul_left _ (by omega)))
  | succ k ih =>
    obtain ⟨cmp,nxt⟩ := Bool.and_eq_true_iff.mp h
    cases j with
    | zero =>
      simp only [mul_zero,add_zero] at hj
      subst n
      have c := of_decide_eq_true cmp
      rw [eq,Nat.mul_div_cancel_left _ pos] at c
      exact c ad
    | succ j =>
      apply ih (n+period M) nxt j
      rw [mul_add,mul_one] at hj
      omega

private def checkP (N D a p x k : ℕ) : Bool :=
  let A := N*p^a
  let M := D*geomSum p a
  decide (1 < x ∧ x < p ∧ x ∣ p) ||
  decide (A ≤ M) ||
  decide (¬ x ∣ 3 ∧ x ∣ A ∧ x ∣ M) ||
  (decide (0 < x ∧ x < period M ∧ A*x%M = 3 ∧ 0 < M) && progress A M (period M-x) k)

private def suspect (N D a p : ℕ) : Prop :=
  p.Prime ∧ D*geomSum p a < N*p^a ∧ ∃ m v : ℕ, 1*(N*p^a)*m < 10^21 ∧
    N*p^a*m+3=D*geomSum p a*v ∧ (m<v ∧ v-m ∣ m-1)

private lemma checkP_sound {N D a p x k : ℕ}
    (h : checkP N D a p x k = true) : ¬ suspect N D a p := by
  rintro ⟨P,defic,m,v,top,eq,ad⟩
  let A := N*p^a
  let M := D*geomSum p a
  change A*m+3=M*v at eq
  unfold checkP at h
  rcases Bool.or_eq_true_iff.mp h with small|big
  · rcases Bool.or_eq_true_iff.mp small with comp|gcd
    · rcases Bool.or_eq_true_iff.mp comp with d|l
      · obtain ⟨lo,hi,d⟩ := of_decide_eq_true d
        rcases (Nat.dvd_prime P).mp d with e|e <;> omega
      · exact defic.not_ge (of_decide_eq_true l)
    · obtain ⟨lo,da,dm⟩ := of_decide_eq_true gcd
      have d : x ∣ A*m+3 := eq ▸ dvd_mul_of_dvd_left dm _
      exact lo ((Nat.dvd_add_right (dvd_mul_of_dvd_left da m)).mp d)
  obtain ⟨a1,run⟩ := Bool.and_eq_true_iff.mp big
  obtain ⟨lo,hi,inv,mp⟩ := of_decide_eq_true a1
  change A*x%M=3 at inv
  change x<period M at hi
  obtain ⟨j,hj⟩ := progression eq inv
  cases j with
  | zero => rw [mul_zero] at hj; omega
  | succ j =>
    apply progress_sound (A:=A) (M:=M) mp top eq ad (period M-x) k run j
    rw [mul_add,mul_one] at hj
    omega
private def scan (N D a : ℕ) : ℕ → List (ℕ × ℕ) → Bool
  | _,[] => true
  | p,(x,rs)::xs => checkP N D a p x rs && scan N D a (p+2) xs
private def safe (N D a p n : ℕ) := ∀ i : ℕ, i < n → ¬ suspect N D a (p+2*i)
private lemma scan_sound (N D a p : ℕ) (xs : List (ℕ × ℕ))
    (h : scan N D a p xs = true) : safe N D a p xs.length := by
  induction xs generalizing p with
  | nil => intro i hi; simp at hi
  | cons z xs ih =>
    obtain ⟨x,rs⟩ := z
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    intro i hi
    cases i with
    | zero => simpa using (checkP_sound (N:=N) (D:=D) (a:=a) (p:=p) (x:=x) (k:=rs) ha)
    | succ i =>
      rw [show p+2*(i+1)=p+2+2*i by omega]
      exact ih (p+2) hb i (Nat.lt_of_succ_lt_succ hi)
private lemma join {N D a p b c : ℕ} (hb : safe N D a p b) (hc : safe N D a (p+2*b) c) :
    safe N D a p (b+c) := by
  intro i hi
  by_cases h : i < b
  · exact hb i h
  · rw [show p+2*i=p+2*b+2*(i-b) by omega]
    exact hc (i-b) (by omega)

private def limit (N D : ℕ) := max 43 (D/(N-D)+1)
private def withinRange (N D : ℕ) : Prop :=
  10^21 ≤ 1*N*43*(4000000*43) ∨ N≤D ∨
  let u := limit N D
  10^21 ≤ 1*N*u*(4000000*43) ∨
  D*(u+1)*(4000000*43+1) ≤ N*u*(4000000*43) ∧
  (N*u^2 ≤ D*(1+u+u^2) ∨ D*(1+u+u^2)*(4000000*43+1) ≤ N*u^2*(4000000*43))

private instance (N D : ℕ) : Decidable (withinRange N D) := by unfold withinRange; infer_instance

set_option maxRecDepth 4500 in
private lemma boundQ {N D p q a b : ℕ} (ok : withinRange N D) (lo : 43 ≤ p) (pl : p<q)
    (aa : 0<a) (bb : 0<b) (dt : D<N) (defic : D*geomSum p a < N*p^a)
    (top : 1*N*(p^a*q^b)<10^21) (ab : N*(p^a*q^b)<D*(geomSum p a*geomSum q b))
    (B : ℕ) (low : B ≤ 1*N) (sz : 10^21 ≤ B*43^3*(4000000*43)) :
    q ≤ 4000000*p := by
  by_contra! h
  have tq : 4000000*43 ≤ q := by omega
  have pp : 43 ≤ p^a := lo.trans (Nat.le_self_pow aa.ne' p)
  have qq : 4000000*43 ≤ q^b := tq.trans (Nat.le_self_pow bb.ne' q)
  rcases ok with size|opp|checks
  · rw [mul_assoc] at size
    exact top.not_ge (size.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul pp qq)))
  · exact dt.not_ge opp
  have sm : a+b ≤ 3 := by
    by_contra! bad
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero bb.ne'
    have le : 43^3 ≤ p^a*q^k := by
      refine (Nat.pow_le_pow_right (by decide : 0<43) (show 3≤a+k by omega)).trans ?_
      rw [pow_add]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left lo _) (Nat.pow_le_pow_left (by omega) _)
    rw [pow_succ,← mul_assoc (p^a)]
      at top
    rw [← mul_assoc] at top
    exact top.not_ge (sz.trans (Nat.mul_le_mul (Nat.mul_le_mul low le) tq))
  have one : b=1 := by
    by_contra! hb
    have le : 43^3 ≤ p^a*q^(b-1) := by
      have l : 43^2 ≤ q^(b-1) :=
        le_trans (by rw [sq]; omega) (Nat.le_self_pow (by omega) q)
      rw [show 43^3=43*43^2 by decide]; exact Nat.mul_le_mul pp l
    conv_rhs at sz => rw [mul_assoc]
    have eq : q^b = q^(b-1)*q := by rw [← pow_succ,Nat.sub_add_cancel bb]
    rw [eq,← mul_assoc (p^a)] at top
    exact top.not_ge (sz.trans (Nat.mul_le_mul low (Nat.mul_le_mul le tq)))
  subst b
  norm_num [geomSum] at ab
  let u := limit N D
  have ul : 43 ≤ u := le_max_left _ _
  have pu : u ≤ p := by
    apply max_le lo
    apply Nat.succ_le_of_lt
    apply (Nat.div_lt_iff_lt_mul (by omega : 0<N-D)).mpr
    have e := Nat.sub_add_cancel dt.le
    rcases show a=1 ∨ a=2 by omega with rfl|rfl
    · norm_num [geomSum] at defic
      nlinarith only [defic,congrArg (fun x => p*x) e]
    · norm_num [geomSum] at defic
      by_contra! nh
      nlinarith only [defic,Nat.mul_le_mul_left p nh,congrArg (fun x => p^2*x) e,Nat.zero_le D]
  rcases checks with size|checks
  · rw [mul_assoc] at size
    exact top.not_ge (size.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul (pu.trans (Nat.le_self_pow aa.ne' p)) qq)))
  have upper : D*geomSum p a*(4000000*43+1) ≤ N*p^a*(4000000*43) := by
    have t : D*(u+1)*(4000000*43+1) ≤ N*u*(4000000*43) := checks.1
    rcases pu.eq_or_lt with eu|lu
    · rw [← eu] at defic ⊢
      rcases show a=1 ∨ a=2 by omega with rfl|rfl
      · simpa [geomSum,add_comm] using t
      · norm_num [geomSum] at defic ⊢
        exact checks.2.resolve_left defic.not_ge
    have rate := geomRate lu a
    have z := Nat.mul_le_mul_left (D*(4000000*43+1)) rate
    have w := Nat.mul_le_mul_right (p^a) t
    apply Nat.le_of_mul_le_mul_left _ (show 0<u by omega)
    nlinarith only [z,w]
  have z := Nat.mul_le_mul defic.le (show q-4000000*43 ≤ q-4000000*43 from le_rfl)
  have e := Nat.sub_add_cancel tq
  nlinarith only [ab,upper,z,congrArg (fun x => D*geomSum p a*x) e,congrArg (fun x => N*p^a*x) e]

private def barrier (N D a : ℕ) := ∀ p m v : ℕ,
    43 ≤ p → p.Prime → p ≤ m → D*geomSum p a < N*p^a →
    (∀ u : ℕ, u+1 ≤ p → u^2*(geomSum p a*v) ≤ (u+1)^2*(p^a*m)) →
    1*(N*p^a)*m < 10^21 → N*p^a*m+3 = D*geomSum p a*v → m < v ∧ v-m ∣ m-1 → False

private lemma block {N D a n : ℕ} (s : safe N D a 43 n)
    (cap : 10^21 ≤ 1*(N*(43+2*n)^a)*(43+2*n) ∨
      D*(43+2*n)^2 ≤ N*(42+2*n)^2) : barrier N D a := by
  intro p m v hp P pm df rt top eq ad
  have le : p < 43+2*n := by
    by_contra! h
    rcases cap with size|ratio
    · exact top.not_ge (size.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 1 (Nat.mul_le_mul_left N
        (Nat.pow_le_pow_left h _))) (h.trans pm)))
    · have b := rt (42+2*n) (by omega)
      rw [show 42+2*n+1 = 43+2*n by omega] at b
      have z := Nat.mul_le_mul_left D b
      have w := Nat.mul_le_mul_right (p^a*m) ratio
      have e := congrArg (fun x => (42+2*n)^2*x) eq
      have pos : 0 < (42+2*n)^2 := by positivity
      nlinarith only [z,w,e,pos]
  obtain ⟨k,hk⟩ := P.odd_of_ne_two (by omega)
  have bad := s (k-21) (by omega)
  rw [show 43+2*(k-21)=p by omega] at bad
  exact bad ⟨P,df,m,v,top,eq,ad⟩

private def shield (N D : ℕ) := D<N → withinRange N D ∧ (N*42^2 < D*43^2 → 1<Nat.gcd N D) ∧ ∀ a : ℕ, 0<a → a≤6 → barrier N D a

private lemma quick {N D : ℕ} (x : ℕ) (h : withinRange N D ∧ (D<N → N*42^2 < D*43^2 → 1<Nat.gcd N D) ∧
    (N≤D ∨ D*43^2≤N*42^2 ∨ (¬ x ∣ 3 ∧ x ∣ N ∧ x ∣ D) ∨
    (0<x ∧ x<period D ∧ N*x%D=3 ∧ 10^21 ≤ 1*N*(period D-x)))) : shield N D := by
  intro dt
  refine ⟨h.1,h.2.1 dt,?_⟩
  intro a _ _
  rcases h.2.2 with opp|low|⟨lo,hn,hd⟩|⟨lo,hi,inv,cap⟩
  · exact False.elim (dt.not_ge opp)
  · exact block (n:=0) (by intro i hi; omega) (Or.inr low)
  · intro p m v _ _ _ _ _ _ eq _
    have dn : x ∣ N*p^a*m := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hn _) _
    have dz : x ∣ N*p^a*m+3 := eq ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _
    exact lo ((Nat.dvd_add_right dn).mp dz)
  · intro p m v _ _ _ _ _ top eq _
    rw [mul_assoc N,mul_assoc D] at eq
    obtain ⟨k,hk⟩ := progression eq inv
    have le : 1 ≤ k := by
      by_contra! h
      rw [show k=0 by omega,mul_zero] at hk
      omega
    have l := Nat.mul_le_mul_left (period D) le
    rw [mul_one,← hk] at l
    rw [mul_assoc 1,mul_assoc N,← mul_assoc 1] at top
    exact top.not_ge (cap.trans (Nat.mul_le_mul_left _ (by omega)))
private def certified (N D : ℕ) : List ℕ → Prop
  | [] => 1*N*43^2 < 10^21 → shield N D
  | x::xs => ∀ e : ℕ, 1≤e → 0<x → certified (N*x^e) (D*geomSum x e) xs

private def above (N D x k : ℕ) (xs : List ℕ) :=
  ∀ e : ℕ, k≤e → 0<x → certified (N*x^e) (D*geomSum x e) xs

private lemma vacant {N D : ℕ} (xs : List ℕ) (size : 10^21 ≤ N*xs.prod*43^2) : certified N D xs := by
  induction xs generalizing N D with
  | nil =>
    intro h
    simp only [List.prod_nil, mul_one] at size
    simp only [one_mul] at h
    exact False.elim (size.not_gt h)
  | cons x xs ih =>
    intro e h hx
    apply ih
    rw [List.prod_cons,← mul_assoc] at size
    exact size.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega : e ≠ 0) x))))

private lemma capEnd {N D x k : ℕ} {xs : List ℕ} (size : 10^21 ≤ (N*x^k)*xs.prod*43^2) :
    above N D x k xs := by
  intro e h hx
  apply vacant
  exact size.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left N (Nat.pow_le_pow_right hx h))))

private lemma takeCase {N D x k : ℕ} {xs : List ℕ}
    (here : certified (N*x^k) (D*geomSum x k) xs) (rest : above N D x (k+1) xs) :
    above N D x k xs := by
  intro e he hx
  rcases he.eq_or_lt with rfl|lt
  · exact here
  · exact rest _ lt hx

private lemma branch {N D x : ℕ} {xs : List ℕ}
    (h : above N D x 1 xs) : certified N D (x::xs) := h


set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_1_21_43 : safe 4706717631 4573200384 1 43 14 :=
  scan_sound 4706717631 4573200384 1 43 [(33,0),(3,0),(14917560019,0),(7,0),(3,0),(81395351401,1),(5,0),(3,0),(1031818087,0),(93,0),(3,0),(5,0),(51,0),(3,0)] (by decide)
private lemma b_1_1_1_1_1_21 : barrier 4706717631 4573200384 1 := block (n:=14) z_1_1_1_1_1_21_43 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_1_22_43 : safe 4706717631 4573200384 2 43 14 :=
  scan_sound 4706717631 4573200384 2 43 [(894846730661,0),(3,0),(324074034845,0),(7,0),(3,0),(21,0),(5,0),(3,0),(810223237829,0),(306935747477,0),(3,0),(5,0),(651,0),(3,0)] (by decide)
private lemma b_1_1_1_1_1_22 : barrier 4706717631 4573200384 2 := block (n:=14) z_1_1_1_1_1_22_43 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_1_23_43 : safe 4706717631 4573200384 3 43 14 :=
  scan_sound 4706717631 4573200384 3 43 [(33,0),(3,0),(51,0),(7,0),(3,0),(17179030733809,0),(5,0),(3,0),(262384646275327,0),(93,0),(3,0),(5,0),(51,0),(3,0)] (by decide)
private lemma b_1_1_1_1_1_23 : barrier 4706717631 4573200384 3 := block (n:=14) z_1_1_1_1_1_23_43 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_1_24_43 : safe 4706717631 4573200384 4 43 14 :=
  scan_sound 4706717631 4573200384 4 43 [(655911458832845,0),(3,0),(1023,0),(7,0),(3,0),(33,0),(5,0),(3,0),(1353,0),(8401844665924013,0),(3,0),(5,0),(14993307386813357,0),(3,0)] (by decide)
private lemma b_1_1_1_1_1_24 : barrier 4706717631 4573200384 4 := block (n:=14) z_1_1_1_1_1_24_43 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_1_25_43 : safe 4706717631 4573200384 5 43 14 :=
  scan_sound 4706717631 4573200384 5 43 [(33,0),(3,0),(21,0),(7,0),(3,0),(21,0),(5,0),(3,0),(21,0),(651,0),(3,0),(5,0),(11067,0),(3,0)] (by decide)
private lemma b_1_1_1_1_1_25 : barrier 4706717631 4573200384 5 := block (n:=14) z_1_1_1_1_1_25_43 (by decide)
private lemma b_1_1_1_1_1_26 : barrier 4706717631 4573200384 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_1_1_1_2 : certified 4706717631 4573200384 [] := by
  intro _ _
  refine ⟨by decide,by decide,?_⟩
  intro a lo hi
  interval_cases a
  · exact b_1_1_1_1_1_21
  · exact b_1_1_1_1_1_22
  · exact b_1_1_1_1_1_23
  · exact b_1_1_1_1_1_24
  · exact b_1_1_1_1_1_25
  · exact b_1_1_1_1_1_26

private lemma row_1_1_1_1_1 : certified 2799951 2654208 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase row_1_1_1_1_1_2 (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 1746330436973 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 2768301307500317 (by decide)) (capEnd (by decide))))))))

private lemma row_1_1_1_1_2 : certified 86798481 82363392 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 38014616483 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 38179487068403 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 34350773458151747 (by decide)) (capEnd (by decide))))))))

private lemma row_1_1_1_1_3 : certified 2690752911 2553348096 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 471780322301 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 1394201729449133 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))))

private lemma row_1_1_1_1_4 : certified 83413340241 79153873920 [41] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_1_1_5 : certified 2585813547471 2453770174464 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_1_1_6 : certified 80160219971601 76066875491328 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 7578127516691747 (by decide)) (capEnd (by decide))))

private lemma row_1_1_1_1_7 : certified 2484966819119631 2358073140314112 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_1_1_1 : certified 90321 82944 [31, 41] := branch (takeCase row_1_1_1_1_1 (takeCase row_1_1_1_1_2 (takeCase row_1_1_1_1_3 (takeCase row_1_1_1_1_4 (takeCase row_1_1_1_1_5 (takeCase row_1_1_1_1_6 (takeCase row_1_1_1_1_7 (capEnd (by decide)))))))))

private lemma row_1_1_1_2_1 : certified 64398873 61157376 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))))))

private lemma row_1_1_1_2_2 : certified 1996365063 1897789824 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))))

private lemma row_1_1_1_2_3 : certified 61887316953 58833395712 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_1_2_4 : certified 1918506825543 1823837178240 [41] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_1_2_5 : certified 59473711591833 56538954436608 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_1_1_2_6 : certified 1843685059346823 1752707589446016 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_1_1_2 : certified 2077383 1911168 [31, 41] := branch (takeCase row_1_1_1_2_1 (takeCase row_1_1_1_2_2 (takeCase row_1_1_1_2_3 (takeCase row_1_1_1_2_4 (takeCase row_1_1_1_2_5 (takeCase row_1_1_1_2_6 (capEnd (by decide))))))))

private lemma row_1_1_1_3_1 : certified 1481174079 1406730240 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 152353376237 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 301793660596637 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))))

private lemma row_1_1_1_3_2 : certified 45916396449 43652597760 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 12580800773747 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 36215752733445827 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_1_3_3 : certified 1423408289919 1353274490880 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 513743226543917 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_1_3_4 : certified 44125656987489 41951553177600 [41] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide))))

private lemma row_1_1_1_3_5 : certified 1367895366612159 1300498192465920 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_1_1_3 : certified 47779809 43960320 [31, 41] := branch (takeCase row_1_1_1_3_1 (takeCase row_1_1_1_3_2 (takeCase row_1_1_1_3_3 (takeCase row_1_1_1_3_4 (takeCase row_1_1_1_3_5 (capEnd (by decide)))))))

private lemma row_1_1_1_4_1 : certified 34067003817 32354906112 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 14685661111963 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 5404460708022379 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_1_4_2 : certified 1056077118327 1004013180288 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 342545356171909 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_1_4_3 : certified 32738390668137 31125419679744 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 15594368971612507 (by decide)) (capEnd (by decide))))

private lemma row_1_1_1_4_4 : certified 1014890110712247 964889021162880 [41] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_1_1_1_4 : certified 1098935607 1011090816 [31, 41] := branch (takeCase row_1_1_1_4_1 (takeCase row_1_1_1_4_2 (takeCase row_1_1_1_4_3 (takeCase row_1_1_1_4_4 (capEnd (by decide))))))

private lemma row_1_1_1_5_1 : certified 783541087791 744162951168 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_1_5_2 : certified 24289773721521 23092306578432 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_1_1_5_3 : certified 752982985367151 715884759023616 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_1_1_5 : certified 25275518961 23255092224 [31, 41] := branch (takeCase row_1_1_1_5_1 (takeCase row_1_1_1_5_2 (takeCase row_1_1_1_5_3 (capEnd (by decide)))))

private lemma row_1_1_1_6_1 : certified 18021445019193 17115747987456 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 1383494513328619 (by decide)) (capEnd (by decide))))

private lemma row_1_1_1_6_2 : certified 558664795594983 531123054735744 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_1_1_6 : certified 581336936103 534867124608 [31, 41] := branch (takeCase row_1_1_1_6_1 (takeCase row_1_1_1_6_2 (capEnd (by decide))))

private lemma row_1_1_1_7_1 : certified 414493235441439 393662203822080 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_1_1_7_2 : certified 12849290298684609 12215830262353920 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_1_1_7 : certified 13370749530369 12301943869440 [31, 41] := branch (takeCase row_1_1_1_7_1 (takeCase row_1_1_1_7_2 (capEnd (by decide))))

private lemma row_1_1_1_8_1 : certified 9533344415153097 9054230688018432 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_1_1_8 : certified 307527239198487 282944709000576 [31, 41] := branch (takeCase row_1_1_1_8_1 (capEnd (by decide)))

private lemma row_1_1_1 : certified 3927 3456 [23, 31, 41] := branch (takeCase row_1_1_1_1 (takeCase row_1_1_1_2 (takeCase row_1_1_1_3 (takeCase row_1_1_1_4 (takeCase row_1_1_1_5 (takeCase row_1_1_1_6 (takeCase row_1_1_1_7 (takeCase row_1_1_1_8 (capEnd (by decide))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_1_21_43 : safe 80014199727 77998473216 1 43 18 :=
  scan_sound 80014199727 77998473216 1 43 [(33,0),(3,0),(759849426083,0),(7,0),(3,0),(1327249908185,0),(5,0),(3,0),(1409084656631,0),(93,0),(3,0),(5,0),(51,0),(3,0),(1636723202603,0),(784828775557,0),(3,0),(7,0)] (by decide)
private lemma b_1_1_2_1_1_21 : barrier 80014199727 77998473216 1 := block (n:=18) z_1_1_2_1_1_21_43 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_1_22_43 : safe 80014199727 77998473216 2 43 18 :=
  scan_sound 80014199727 77998473216 2 43 [(19658351606869,0),(3,0),(839853013453,0),(7,0),(3,0),(21,0),(5,0),(3,0),(24391134626677,0),(64451743391557,0),(3,0),(5,0),(651,0),(3,0),(36365580487933,0),(52427149709917,0),(3,0),(7,0)] (by decide)
private lemma b_1_1_2_1_1_22 : barrier 80014199727 77998473216 2 := block (n:=18) z_1_1_2_1_1_22_43 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_1_23_43 : safe 80014199727 77998473216 3 43 18 :=
  scan_sound 80014199727 77998473216 3 43 [(33,0),(3,0),(51,0),(7,0),(3,0),(484801329489377,0),(5,0),(3,0),(4623993684279311,0),(93,0),(3,0),(5,0),(51,0),(3,0),(7038894108348059,0),(123,0),(3,0),(7,0)] (by decide)
private lemma b_1_1_2_1_1_23 : barrier 80014199727 77998473216 3 := block (n:=18) z_1_1_2_1_1_23_43 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_1_24_43 : safe 80014199727 77998473216 4 43 18 :=
  scan_sound 80014199727 77998473216 4 43 [(12941926395601405,0),(3,0),(1023,0),(7,0),(3,0),(33,0),(5,0),(3,0),(1353,0),(72933784827116509,0),(3,0),(5,0),(352362124652379613,0),(3,0),(33,0),(538660167282718669,0),(3,0),(7,0)] (by decide)
private lemma b_1_1_2_1_1_24 : barrier 80014199727 77998473216 4 := block (n:=18) z_1_1_2_1_1_24_43 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_1_25_43 : safe 80014199727 77998473216 5 43 3 :=
  scan_sound 80014199727 77998473216 5 43 [(33,0),(3,0),(21,0)] (by decide)
private lemma b_1_1_2_1_1_25 : barrier 80014199727 77998473216 5 := block (n:=3) z_1_1_2_1_1_25_43 (by decide)
private lemma b_1_1_2_1_1_26 : barrier 80014199727 77998473216 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_2_1_1_2 : certified 80014199727 77998473216 [] := by
  intro _ _
  refine ⟨by decide,by decide,?_⟩
  intro a lo hi
  interval_cases a
  · exact b_1_1_2_1_1_21
  · exact b_1_1_2_1_1_22
  · exact b_1_1_2_1_1_23
  · exact b_1_1_2_1_1_24
  · exact b_1_1_2_1_1_25
  · exact b_1_1_2_1_1_26

private lemma row_1_1_2_1_1 : certified 47599167 45268992 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase row_1_1_2_1_1_2 (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 17420899191709 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 13353268693611085 (by decide)) (capEnd (by decide))))))))

private lemma row_1_1_2_1_2 : certified 1475574177 1404753408 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 187742198899 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 631123555646659 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))))

private lemma row_1_1_2_1_3 : certified 45742799487 43548770304 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 13901735811373 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 37631648276991709 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_2_1_4 : certified 1418026784097 1350013294080 [41] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_2_1_5 : certified 43958830307007 41850413531136 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_1_2_1_6 : certified 1362723739517217 1297362820879872 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_1_2_1 : certified 1535457 1414656 [31, 41] := branch (takeCase row_1_1_2_1_1 (takeCase row_1_1_2_1_2 (takeCase row_1_1_2_1_3 (takeCase row_1_1_2_1_4 (takeCase row_1_1_2_1_5 (takeCase row_1_1_2_1_6 (capEnd (by decide))))))))

private lemma row_1_1_2_2_1 : certified 1094780841 1043073024 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))))

private lemma row_1_1_2_2_2 : certified 33938206071 32367859776 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_2_2_3 : certified 1052084388201 1003436249088 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_2_2_4 : certified 32614616034231 31106556317760 [41] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide))))

private lemma row_1_1_2_2_5 : certified 1011053097061161 964303278446592 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_1_2_2 : certified 35315511 32596032 [31, 41] := branch (takeCase row_1_1_2_2_1 (takeCase row_1_1_2_2_2 (takeCase row_1_1_2_2_3 (takeCase row_1_1_2_2_4 (takeCase row_1_1_2_2_5 (capEnd (by decide)))))))

private lemma row_1_1_2_3_1 : certified 25179959343 23992565760 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 11032218117661 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 1966214616032461 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_2_3_2 : certified 780578739633 744519306240 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 106759843582531 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_2_3_3 : certified 24197940928623 23080848261120 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 11170526162553181 (by decide)) (capEnd (by decide))))

private lemma row_1_1_2_3_4 : certified 750136168787313 715507045862400 [41] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_1_1_2_3 : certified 812256753 749767680 [31, 41] := branch (takeCase row_1_1_2_3_1 (takeCase row_1_1_2_3_2 (takeCase row_1_1_2_3_3 (takeCase row_1_1_2_3_4 (capEnd (by decide))))))

private lemma row_1_1_2_4_1 : certified 579139064889 551830898688 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 177215441266667 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_2_4_2 : certified 17953311011559 17124002574912 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 6802244541627509 (by decide)) (capEnd (by decide))))

private lemma row_1_1_2_4_3 : certified 556552641358329 530861324537856 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_1_2_4 : certified 18681905319 17244715584 [31, 41] := branch (takeCase row_1_1_2_4_1 (takeCase row_1_1_2_4_2 (takeCase row_1_1_2_4_3 (capEnd (by decide)))))

private lemma row_1_1_2_5_1 : certified 13320198492447 12692112556032 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_1_2_5_2 : certified 412926153265857 393852117754368 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_1_2_5_3 : certified 12800710751241567 12209812278902784 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_1_2_5 : certified 429683822337 396628517376 [31, 41] := branch (takeCase row_1_1_2_5_1 (takeCase row_1_1_2_5_2 (takeCase row_1_1_2_5_3 (capEnd (by decide)))))

private lemma row_1_1_2_6_1 : certified 306364565326281 291918590674944 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 105000507011976763 (by decide)) (capEnd (by decide))))

private lemma row_1_1_2_6_2 : certified 9497301525114711 9058598766881856 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_1_2_6 : certified 9882727913751 9122455958592 [31, 41] := branch (takeCase row_1_1_2_6_1 (takeCase row_1_1_2_6_2 (capEnd (by decide))))

private lemma row_1_1_2_7_1 : certified 7046385002504463 6714127587409920 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_1_2_7 : certified 227302742016273 209816487106560 [31, 41] := branch (takeCase row_1_1_2_7_1 (capEnd (by decide)))

private lemma row_1_1_2 : certified 66759 58944 [23, 31, 41] := branch (takeCase row_1_1_2_1 (takeCase row_1_1_2_2 (takeCase row_1_1_2_3 (takeCase row_1_1_2_4 (takeCase row_1_1_2_5 (takeCase row_1_1_2_6 (takeCase row_1_1_2_7 (capEnd (by decide)))))))))

private lemma row_1_1_3_1_1 : certified 809185839 769720320 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 2109554717 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 596575654846157 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))))

private lemma row_1_1_3_1_2 : certified 25084761009 23885383680 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 11076479242307 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 3669023585964947 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_3_1_3 : certified 777627591279 740470947840 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 110530051875677 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_3_1_4 : certified 24106455329649 22954623436800 [41] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide))))

private lemma row_1_1_3_1_5 : certified 747300115219119 711593350594560 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_1_3_1 : certified 26102769 24053760 [31, 41] := branch (takeCase row_1_1_3_1_1 (takeCase row_1_1_3_1_2 (takeCase row_1_1_3_1_3 (takeCase row_1_1_3_1_4 (takeCase row_1_1_3_1_5 (capEnd (by decide)))))))

private lemma row_1_1_3_2_1 : certified 18611274297 17735639040 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_3_2_2 : certified 576949503207 550359048960 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_3_2_3 : certified 17885434599417 17061684756480 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_1_3_2_4 : certified 554448472581927 528912781689600 [41] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_1_1_3_2 : certified 600363687 554238720 [31, 41] := branch (takeCase row_1_1_3_2_1 (takeCase row_1_1_3_2_2 (takeCase row_1_1_3_2_3 (takeCase row_1_1_3_2_4 (capEnd (by decide))))))

private lemma row_1_1_3_3_1 : certified 428059308831 407951769600 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 34104206397773 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_3_3_2 : certified 13269838573761 12659253350400 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 1358483020996883 (by decide)) (capEnd (by decide))))

private lemma row_1_1_3_3_3 : certified 411364995786591 392449602355200 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_1_3_3_4 : certified 12752314869384321 12165950421504000 [41] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_1_1_3_3 : certified 13808364801 12748492800 [31, 41] := branch (takeCase row_1_1_3_3_1 (takeCase row_1_1_3_3_2 (takeCase row_1_1_3_3_3 (takeCase row_1_1_3_3_4 (capEnd (by decide))))))

private lemma row_1_1_3_4_1 : certified 9845364103113 9382922772480 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 2424327763899451 (by decide)) (capEnd (by decide))))

private lemma row_1_1_3_4_2 : certified 305206287196503 291163822283520 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 113283662371009381 (by decide)) (capEnd (by decide))))

private lemma row_1_1_3_4_3 : certified 9461394903091593 9026371707125760 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_1_3_4 : certified 317592390423 293216336640 [31, 41] := branch (takeCase row_1_1_3_4_1 (takeCase row_1_1_3_4_2 (takeCase row_1_1_3_4_3 (capEnd (by decide)))))

private lemma row_1_1_3_5_1 : certified 226443374371599 215807255838720 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_1_3_5_2 : certified 7019744605519569 6696768907745280 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_1_3_5 : certified 7304624979729 6743976744960 [31, 41] := branch (takeCase row_1_1_3_5_1 (takeCase row_1_1_3_5_2 (capEnd (by decide))))

private lemma row_1_1_3_6_1 : certified 5208197610546777 4963566916362240 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_1_3_6 : certified 168006374533767 155111466136320 [31, 41] := branch (takeCase row_1_1_3_6_1 (capEnd (by decide)))

private lemma row_1_1_3 : certified 1134903 1002240 [23, 31, 41] := branch (takeCase row_1_1_3_1 (takeCase row_1_1_3_2 (takeCase row_1_1_3_3 (takeCase row_1_1_3_4 (takeCase row_1_1_3_5 (takeCase row_1_1_3_6 (capEnd (by decide))))))))

private lemma row_1_1_4_1_1 : certified 13756159263 13085392896 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 1462890629965 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 6699047272509181 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_4_1_2 : certified 426440937153 406056098304 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 143551501708051 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_4_1_3 : certified 13219669051743 12588147965952 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 548631886985869 (by decide)) (capEnd (by decide))))

private lemma row_1_1_4_1_4 : certified 409809740604033 390232995863040 [41] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_1_1_4_1_5 : certified 12704101958725023 12097223280672768 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_1_4_1 : certified 443747073 408918528 [31, 41] := branch (takeCase row_1_1_4_1_1 (takeCase row_1_1_4_1_2 (takeCase row_1_1_4_1_3 (takeCase row_1_1_4_1_4 (takeCase row_1_1_4_1_5 (capEnd (by decide)))))))

private lemma row_1_1_4_2_1 : certified 316391663049 301509261312 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_4_2_2 : certified 9808141554519 9356209265088 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_1_4_2_3 : certified 304052388190089 290051909382144 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_1_4_2_4 : certified 9425624033892759 8991618613010880 [41] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_1_1_4_2 : certified 10206182679 9422164416 [31, 41] := branch (takeCase row_1_1_4_2_1 (takeCase row_1_1_4_2_2 (takeCase row_1_1_4_2_3 (takeCase row_1_1_4_2_4 (capEnd (by decide))))))

private lemma row_1_1_4_3_1 : certified 7277008250127 6935258234880 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 1595649493301629 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_4_3_2 : certified 225587255753937 215209732101120 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 93073282621363939 (by decide)) (capEnd (by decide))))

private lemma row_1_1_4_3_3 : certified 6993204928372047 6671718421954560 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_1_4_3 : certified 234742201617 216726819840 [31, 41] := branch (takeCase row_1_1_4_3_1 (takeCase row_1_1_4_3_2 (takeCase row_1_1_4_3_3 (capEnd (by decide)))))

private lemma row_1_1_4_4_1 : certified 167371189752921 159511484626944 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 75317690532600715 (by decide)) (capEnd (by decide))))

private lemma row_1_1_4_4_2 : certified 5188506882340551 4949840757329856 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_1_4_4 : certified 5399070637191 4984733894592 [31, 41] := branch (takeCase row_1_1_4_4_1 (takeCase row_1_1_4_4_2 (capEnd (by decide))))

private lemma row_1_1_4_5_1 : certified 3849537364317183 3668764691644416 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_1_4_5 : certified 124178624655393 114648896613888 [31, 41] := branch (takeCase row_1_1_4_5_1 (capEnd (by decide)))

private lemma row_1_1_4 : certified 19293351 17038272 [23, 31, 41] := branch (takeCase row_1_1_4_1 (takeCase row_1_1_4_2 (takeCase row_1_1_4_3 (takeCase row_1_1_4_4 (takeCase row_1_1_4_5 (capEnd (by decide)))))))

private lemma row_1_1_5_1_1 : certified 233854707471 222451826688 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_5_1_2 : certified 7249495931601 6902958246912 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_5_1_3 : certified 224734373879631 213998657273856 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_1_5_1_4 : certified 6966765590268561 6633965327109120 [41] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_1_1_5_1 : certified 7543700241 6951619584 [31, 41] := branch (takeCase row_1_1_5_1_1 (takeCase row_1_1_5_1_2 (takeCase row_1_1_5_1_3 (takeCase row_1_1_5_1_4 (capEnd (by decide))))))

private lemma row_1_1_5_2_1 : certified 5378658271833 5125660839936 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_5_2_2 : certified 166738406426823 159055662939264 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_1_5_2_3 : certified 5168890599231513 4930885728018432 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_1_5_2 : certified 173505105543 160176901248 [31, 41] := branch (takeCase row_1_1_5_2_1 (takeCase row_1_1_5_2_2 (takeCase row_1_1_5_2_3 (capEnd (by decide)))))

private lemma row_1_1_5_3_1 : certified 123709140252159 117899468144640 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_1_5_3_2 : certified 3834983347816929 3658567870863360 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_1_5_3 : certified 3990617427489 3684358379520 [31, 41] := branch (takeCase row_1_1_5_3_1 (takeCase row_1_1_5_3_2 (capEnd (by decide))))

private lemma row_1_1_5_4_1 : certified 2845310225799657 2711697036152832 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_1_5_4 : certified 91784200832247 84740532379776 [31, 41] := branch (takeCase row_1_1_5_4_1 (capEnd (by decide)))

private lemma row_1_1_5 : certified 327986967 289650816 [23, 31, 41] := branch (takeCase row_1_1_5_1 (takeCase row_1_1_5_2 (takeCase row_1_1_5_3 (takeCase row_1_1_5_4 (capEnd (by decide))))))

private lemma row_1_1_6_1_1 : certified 3975530027007 3781681201152 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 1032682779527341 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_6_1_2 : certified 123241430837217 117350294773248 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 62511778861407667 (by decide)) (capEnd (by decide))))

private lemma row_1_1_6_1_3 : certified 3820484355953727 3637977315508224 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_1_6_1 : certified 128242904097 118177537536 [31, 41] := branch (takeCase row_1_1_6_1_1 (takeCase row_1_1_6_1_2 (takeCase row_1_1_6_1_3 (capEnd (by decide)))))

private lemma row_1_1_6_2_1 : certified 91437190621161 87136237676544 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_1_6_2_2 : certified 2834552909255991 2703946375400256 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_1_6_2 : certified 2949586794231 2723007427392 [31, 41] := branch (takeCase row_1_1_6_2_1 (takeCase row_1_1_6_2_2 (capEnd (by decide))))

private lemma row_1_1_6_3_1 : certified 2103055384286703 2004291036610560 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_1_6_3 : certified 67840496267313 62634094894080 [31, 41] := branch (takeCase row_1_1_6_3_1 (capEnd (by decide)))

private lemma row_1_1_6 : certified 5575778439 4924064064 [23, 31, 41] := branch (takeCase row_1_1_6_1 (takeCase row_1_1_6_2 (takeCase row_1_1_6_3 (capEnd (by decide)))))

private lemma row_1_1_7_1_1 : certified 67584010459119 64288580567040 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 4099629628463837 (by decide)) (capEnd (by decide))))

private lemma row_1_1_7_1_2 : certified 2095104324232689 1994955015720960 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_1_7_1 : certified 2180129369649 2009018142720 [31, 41] := branch (takeCase row_1_1_7_1_1 (takeCase row_1_1_7_1_2 (capEnd (by decide))))

private lemma row_1_1_7_2_1 : certified 1554432240559737 1481316043898880 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_1_7_2 : certified 50142975501927 46291126371840 [31, 41] := branch (takeCase row_1_1_7_2_1 (capEnd (by decide)))

private lemma row_1_1_7 : certified 94788233463 83709089280 [23, 31, 41] := branch (takeCase row_1_1_7_1 (takeCase row_1_1_7_2 (capEnd (by decide))))

private lemma row_1_1_8_1_1 : certified 1148928177805023 1092905869787136 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_1_8_1 : certified 37062199284033 34153308430848 [31, 41] := branch (takeCase row_1_1_8_1_1 (capEnd (by decide)))

private lemma row_1_1_8 : certified 1611399968871 1423054517952 [23, 31, 41] := branch (takeCase row_1_1_8_1 (capEnd (by decide)))

private lemma row_1_1 : certified 231 192 [17, 23, 31, 41] := branch (takeCase row_1_1_1 (takeCase row_1_1_2 (takeCase row_1_1_3 (takeCase row_1_1_4 (takeCase row_1_1_5 (takeCase row_1_1_6 (takeCase row_1_1_7 (takeCase row_1_1_8 (capEnd (by decide))))))))))

private lemma row_1_2_1_1_1 : certified 30799461 29417472 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))))))

private lemma row_1_2_1_1_2 : certified 954783291 912860928 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))))

private lemma row_1_2_1_1_3 : certified 29598282021 28299608064 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))))

private lemma row_1_2_1_1_4 : certified 917546742651 877288769280 [41] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_1_1_5 : certified 28443949022181 27195952766976 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_2_1_1_6 : certified 881762419687611 843074536695552 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_2_1_1 : certified 993531 919296 [31, 41] := branch (takeCase row_1_2_1_1_1 (takeCase row_1_2_1_1_2 (takeCase row_1_2_1_1_3 (takeCase row_1_2_1_1_4 (takeCase row_1_2_1_1_5 (takeCase row_1_2_1_1_6 (capEnd (by decide))))))))

private lemma row_1_2_1_2_1 : certified 708387603 677827584 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))))

private lemma row_1_2_1_2_2 : certified 21960015693 21033837216 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))))

private lemma row_1_2_1_2_3 : certified 680760486483 652070135808 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_1_2_4 : certified 21103575080973 20214195392160 [41] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide))))

private lemma row_1_2_1_2_5 : certified 654210827510163 626640078339072 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_2_1_2 : certified 22851213 21182112 [31, 41] := branch (takeCase row_1_2_1_2_1 (takeCase row_1_2_1_2_2 (takeCase row_1_2_1_2_3 (takeCase row_1_2_1_2_4 (takeCase row_1_2_1_2_5 (capEnd (by decide)))))))

private lemma row_1_2_1_3_1 : certified 16292914869 15591260160 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))))

private lemma row_1_2_1_3_2 : certified 505080360939 483816291840 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_1_3_3 : certified 15657491189109 14998792273920 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_2_1_3_4 : certified 485382226862379 464963047718400 [41] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_1_2_1_3 : certified 525577899 487226880 [31, 41] := branch (takeCase row_1_2_1_3_1 (takeCase row_1_2_1_3_2 (takeCase row_1_2_1_3_3 (takeCase row_1_2_1_3_4 (capEnd (by decide))))))

private lemma row_1_2_1_4_1 : certified 374737041987 358600209408 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_1_4_2 : certified 11616848301597 11127812748192 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_2_1_4_3 : certified 360122297349507 344973401450496 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_2_1_4_4 : certified 11163791217834717 10694186651221920 [41] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_1_2_1_4 : certified 12088291677 11206256544 [31, 41] := branch (takeCase row_1_2_1_4_1 (takeCase row_1_2_1_4_2 (takeCase row_1_2_1_4_3 (takeCase row_1_2_1_4_4 (capEnd (by decide))))))

private lemma row_1_2_1_5_1 : certified 8618951965701 8247806042112 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_2_1_5_2 : certified 267187510936731 255939731244288 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_2_1_5_3 : certified 8282812839038661 7934389412511744 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_2_1_5 : certified 278030708571 257743938816 [31, 41] := branch (takeCase row_1_2_1_5_1 (takeCase row_1_2_1_5_2 (takeCase row_1_2_1_5_3 (capEnd (by decide)))))

private lemma row_1_2_1_6_1 : certified 198235895211123 189699540194304 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_2_1_6_2 : certified 6145312751544813 5886613856654496 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_2_1_6 : certified 6394706297133 5928110631072 [31, 41] := branch (takeCase row_1_2_1_6_1 (takeCase row_1_2_1_6_2 (capEnd (by decide))))

private lemma row_1_2_1_7_1 : certified 4559425589855829 4363089425694720 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_2_1_7 : certified 147078244834059 136346544552960 [31, 41] := branch (takeCase row_1_2_1_7_1 (capEnd (by decide)))

private lemma row_1_2_1 : certified 43197 38304 [23, 31, 41] := branch (takeCase row_1_2_1_1 (takeCase row_1_2_1_2 (takeCase row_1_2_1_3 (takeCase row_1_2_1_4 (takeCase row_1_2_1_5 (takeCase row_1_2_1_6 (takeCase row_1_2_1_7 (capEnd (by decide)))))))))

private lemma row_1_2_2_1_1 : certified 523590837 501731328 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))))

private lemma row_1_2_2_1_2 : certified 16231315947 15569350272 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))))

private lemma row_1_2_2_1_3 : certified 503170794357 482665537536 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_2_1_4 : certified 15598294625067 14962647342720 [41] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide))))

private lemma row_1_2_2_1_5 : certified 483547133377077 463842083303424 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_2_2_1 : certified 16890027 15679104 [31, 41] := branch (takeCase row_1_2_2_1_1 (takeCase row_1_2_2_1_2 (takeCase row_1_2_2_1_3 (takeCase row_1_2_2_1_4 (takeCase row_1_2_2_1_5 (capEnd (by decide)))))))

private lemma row_1_2_2_2_1 : certified 12042589251 11560726016 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 7 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 7 (by decide)) (capEnd (by decide))))))

private lemma row_1_2_2_2_2 : certified 373320266781 358743779184 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_2_2_3 : certified 11572928270211 11121418427392 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 7 (by decide)) (capEnd (by decide))))

private lemma row_1_2_2_2_4 : certified 358760776376541 344764332521840 [41] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_1_2_2_2_5 : certified 11121584067672771 10687694669449728 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_2_2_2 : certified 388470621 361272688 [31, 41] := branch (takeCase row_1_2_2_2_1 (takeCase row_1_2_2_2_2 (takeCase row_1_2_2_2_3 (takeCase row_1_2_2_2_4 (takeCase row_1_2_2_2_5 (capEnd (by decide)))))))

private lemma row_1_2_2_3_1 : certified 276979552773 265917603840 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_2_3_2 : certified 8586366135963 8251755644160 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_2_2_3_3 : certified 266177350214853 255812734894080 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_2_2_3_4 : certified 8251497856660443 7930203091641600 [41] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_1_2_2_3 : certified 8934824283 8309925120 [31, 41] := branch (takeCase row_1_2_2_3_1 (takeCase row_1_2_2_3_2 (takeCase row_1_2_2_3_3 (takeCase row_1_2_2_3_4 (capEnd (by decide))))))

private lemma row_1_2_2_4_1 : certified 6370529713779 6116125793792 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 7 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_2_4_2 : certified 197486421127149 189791028538608 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_2_2_4_3 : certified 6122079054941619 5883713013627904 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_2_2_4 : certified 205500958509 191128931056 [31, 41] := branch (takeCase row_1_2_2_4_1 (takeCase row_1_2_2_4_2 (takeCase row_1_2_2_4_3 (capEnd (by decide)))))

private lemma row_1_2_2_5_1 : certified 146522183416917 140670914162688 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_2_2_5_2 : certified 4542187685924427 4365194305110912 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_2_2_5 : certified 4726522045707 4395966067584 [31, 41] := branch (takeCase row_1_2_2_5_1 (takeCase row_1_2_2_5_2 (capEnd (by decide))))

private lemma row_1_2_2_6_1 : certified 3370010218589091 3235431046647296 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_2_2_6 : certified 108710007051261 101107220207728 [31, 41] := branch (takeCase row_1_2_2_6_1 (capEnd (by decide)))

private lemma row_1_2_2 : certified 734349 653296 [23, 31, 41] := branch (takeCase row_1_2_2_1 (takeCase row_1_2_2_2 (takeCase row_1_2_2_3 (takeCase row_1_2_2_4 (takeCase row_1_2_2_5 (takeCase row_1_2_2_6 (capEnd (by decide))))))))

private lemma row_1_2_3_1_1 : certified 8901044229 8531066880 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))))

private lemma row_1_2_3_1_2 : certified 275932371099 264729669120 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_3_1_3 : certified 8553903504069 8206886338560 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_2_3_1_4 : certified 265171008626139 254413743091200 [41] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide))))

private lemma row_1_2_3_1_5 : certified 8220301267410309 7886826302423040 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_2_3_1 : certified 287130459 266595840 [31, 41] := branch (takeCase row_1_2_3_1_1 (takeCase row_1_2_3_1_2 (takeCase row_1_2_3_1_3 (takeCase row_1_2_3_1_4 (takeCase row_1_2_3_1_5 (capEnd (by decide)))))))

private lemma row_1_2_3_2_1 : certified 204724017267 196569999360 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_3_2_2 : certified 6346444535277 6099812792640 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_3_2_3 : certified 196739780593587 189100339384320 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_2_3_2_4 : certified 6098933198401197 5862116663726400 [41] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_1_2_3_2 : certified 6604000557 6142812480 [31, 41] := branch (takeCase row_1_2_3_2_1 (takeCase row_1_2_3_2_2 (takeCase row_1_2_3_2_3 (takeCase row_1_2_3_2_4 (capEnd (by decide))))))

private lemma row_1_2_3_3_1 : certified 4708652397141 4521465446400 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_3_3_2 : certified 145968224311371 140306724633600 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_2_3_3_3 : certified 4525014953652501 4349649759436800 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_2_3_3 : certified 151892012811 141295795200 [31, 41] := branch (takeCase row_1_2_3_3_1 (takeCase row_1_2_3_3_2 (takeCase row_1_2_3_3_3 (capEnd (by decide)))))

private lemma row_1_2_3_4_1 : certified 108299005134243 103994060728320 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_2_3_4_2 : certified 3357269159161533 3227065696975680 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_2_3_4 : certified 3493516294653 3249814397760 [31, 41] := branch (takeCase row_1_2_3_4_1 (takeCase row_1_2_3_4_2 (capEnd (by decide))))

private lemma row_1_2_3_5_1 : certified 2490877118087589 2391863752212480 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_2_3_5 : certified 80350874777019 74745742256640 [31, 41] := branch (takeCase row_1_2_3_5_1 (capEnd (by decide)))

private lemma row_1_2_3 : certified 12483933 11108160 [23, 31, 41] := branch (takeCase row_1_2_3_1 (takeCase row_1_2_3_2 (takeCase row_1_2_3_3 (takeCase row_1_2_3_4 (takeCase row_1_2_3_5 (capEnd (by decide)))))))

private lemma row_1_2_4_1_1 : certified 151317751893 145029771264 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))))

private lemma row_1_2_4_1_2 : certified 4690850308683 4500455089536 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_4_1_3 : certified 145416359569173 139518639955968 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_2_4_1_4 : certified 4507907146644363 4325082370815360 [41] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_1_2_4_1 : certified 4881217803 4532180352 [31, 41] := branch (takeCase row_1_2_4_1_1 (takeCase row_1_2_4_1_2 (takeCase row_1_2_4_1_3 (takeCase row_1_2_4_1_4 (capEnd (by decide))))))

private lemma row_1_2_4_2_1 : certified 3480308293539 3341727646208 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 7 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_4_2_2 : certified 107889557099709 103697986021392 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_2_4_2_3 : certified 3344576270090979 3214741995652096 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_2_4_2 : certified 112268009469 104428988944 [31, 41] := branch (takeCase row_1_2_4_2_1 (takeCase row_1_2_4_2_2 (takeCase row_1_2_4_2_3 (capEnd (by decide)))))

private lemma row_1_2_4_3_1 : certified 80047090751397 76865778769920 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_2_4_3_2 : certified 2481459813293307 2385241197454080 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_2_4_3 : certified 2582164217787 2402055586560 [31, 41] := branch (takeCase row_1_2_4_3_1 (takeCase row_1_2_4_3_2 (capEnd (by decide))))

private lemma row_1_2_4_4_1 : certified 1841083087282131 1767918954615296 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_2_4_4 : certified 59389777009101 55247467331728 [31, 41] := branch (takeCase row_1_2_4_4_1 (capEnd (by decide)))

private lemma row_1_2_4 : certified 212226861 188840848 [23, 31, 41] := branch (takeCase row_1_2_4_1 (takeCase row_1_2_4_2 (takeCase row_1_2_4_3 (takeCase row_1_2_4_4 (capEnd (by decide))))))

private lemma row_1_2_5_1_1 : certified 2572401782181 2465507745792 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_5_1_2 : certified 79744455247611 76507787236608 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_2_5_1_3 : certified 2472078112675941 2371818451451904 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_2_5_1 : certified 82980702651 77047117056 [31, 41] := branch (takeCase row_1_2_5_1_1 (takeCase row_1_2_5_1_2 (takeCase row_1_2_5_1_3 (capEnd (by decide)))))

private lemma row_1_2_5_2_1 : certified 59165240990163 56809407642624 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_2_5_2_2 : certified 1834122470695053 1762866930910176 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_2_5_2 : certified 1908556160973 1775293988832 [31, 41] := branch (takeCase row_1_2_5_2_1 (takeCase row_1_2_5_2_2 (capEnd (by decide))))

private lemma row_1_2_5_3_1 : certified 1360800542773749 1306719105269760 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_2_5_3 : certified 43896791702379 40834972039680 [31, 41] := branch (takeCase row_1_2_5_3_1 (capEnd (by decide)))

private lemma row_1_2_5 : certified 3607856637 3210296544 [23, 31, 41] := branch (takeCase row_1_2_5_1 (takeCase row_1_2_5_2 (takeCase row_1_2_5_3 (capEnd (by decide)))))

private lemma row_1_2_6_1_1 : certified 43730830297077 41913633312768 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_2_6_1_2 : certified 1355655739209387 1300632433736832 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_2_6_1 : certified 1410671945067 1309801041024 [31, 41] := branch (takeCase row_1_2_6_1_1 (takeCase row_1_2_6_1_2 (capEnd (by decide))))

private lemma row_1_2_6_2_1 : certified 1005809096832771 965759967581696 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_2_6_2 : certified 32445454736541 30179998986928 [31, 41] := branch (takeCase row_1_2_6_2_1 (capEnd (by decide)))

private lemma row_1_2_6 : certified 61333562829 54575043376 [23, 31, 41] := branch (takeCase row_1_2_6_1 (takeCase row_1_2_6_2 (capEnd (by decide))))

private lemma row_1_2_7_1_1 : certified 743424115050309 712531767951360 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_2_7_1 : certified 23981423066139 22266617748480 [31, 41] := branch (takeCase row_1_2_7_1_1 (capEnd (by decide)))

private lemma row_1_2_7 : certified 1042670568093 927775739520 [23, 31, 41] := branch (takeCase row_1_2_7_1 (capEnd (by decide)))

private lemma row_1_2_8_1_1 : certified 12638209955855253 12113040056807424 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_2_8_1 : certified 407684192124363 378532501775232 [31, 41] := branch (takeCase row_1_2_8_1_1 (capEnd (by decide)))

private lemma row_1_2_8 : certified 17725399657581 15772187573968 [23, 31, 41] := branch (takeCase row_1_2_8_1 (capEnd (by decide)))

private lemma row_1_2 : certified 2541 2128 [17, 23, 31, 41] := branch (takeCase row_1_2_1 (takeCase row_1_2_2 (takeCase row_1_2_3 (takeCase row_1_2_4 (takeCase row_1_2_5 (takeCase row_1_2_6 (takeCase row_1_2_7 (takeCase row_1_2_8 (capEnd (by decide))))))))))

private lemma row_1_3_1_1_1 : certified 338794071 323813376 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 32729692517 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 117807193569173 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))))

private lemma row_1_3_1_1_2 : certified 10502616201 10048333824 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 458498770427 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 8823666008674763 (by decide)) (capEnd (by decide))))))

private lemma row_1_3_1_1_3 : certified 325581102231 311508467712 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 4245762838181 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_1_1_4 : certified 10093014169161 9656772618240 [41] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide))))

private lemma row_1_3_1_1_5 : certified 312883439243991 299359961284608 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_3_1_1_6 : certified 9699386616563721 9280158809942016 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_3_1_1 : certified 10928841 10119168 [31, 41] := branch (takeCase row_1_3_1_1_1 (takeCase row_1_3_1_1_2 (takeCase row_1_3_1_1_3 (takeCase row_1_3_1_1_4 (takeCase row_1_3_1_1_5 (takeCase row_1_3_1_1_6 (capEnd (by decide))))))))

private lemma row_1_3_1_2_1 : certified 7792263633 7461199872 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))))

private lemma row_1_3_1_2_2 : certified 241560172623 231530358528 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_1_2_3 : certified 7488365351313 7177674276864 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_1_2_4 : certified 232139325890703 222508135745280 [41] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide))))

private lemma row_1_3_1_2_5 : certified 7196319102611793 6897752441266176 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_3_1_2 : certified 251363343 233162496 [31, 41] := branch (takeCase row_1_3_1_2_1 (takeCase row_1_3_1_2_2 (takeCase row_1_3_1_2_3 (takeCase row_1_3_1_2_4 (takeCase row_1_3_1_2_5 (capEnd (by decide)))))))

private lemma row_1_3_1_3_1 : certified 179222063559 171621089280 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 45091881053717 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 114828199184668997 (by decide)) (capEnd (by decide))))))

private lemma row_1_3_1_3_2 : certified 5555883970329 5325616926720 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 2052000825043787 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_1_3_3 : certified 172232403080199 165099487887360 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 40857030351515477 (by decide)) (capEnd (by decide))))

private lemma row_1_3_1_3_4 : certified 5339204495486169 5118089487667200 [41] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_1_3_1_3 : certified 5781356889 5363159040 [31, 41] := branch (takeCase row_1_3_1_3_1 (takeCase row_1_3_1_3_2 (takeCase row_1_3_1_3_3 (takeCase row_1_3_1_3_4 (capEnd (by decide))))))

private lemma row_1_3_1_4_1 : certified 4122107461857 3947298545664 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 564200100139699 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_1_4_2 : certified 127785331317567 122489607995136 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 23120782073040877 (by decide)) (capEnd (by decide))))

private lemma row_1_3_1_4_3 : certified 3961345270844577 3797301200928768 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_3_1_4 : certified 132971208447 123353079552 [31, 41] := branch (takeCase row_1_3_1_4_1 (takeCase row_1_3_1_4_2 (takeCase row_1_3_1_4_3 (capEnd (by decide)))))

private lemma row_1_3_1_5_1 : certified 94808471622711 90787880042496 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_3_1_5_2 : certified 2939062620304041 2817261402568704 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_3_1_5 : certified 3058337794281 2837121251328 [31, 41] := branch (takeCase row_1_3_1_5_1 (takeCase row_1_3_1_5_2 (capEnd (by decide))))

private lemma row_1_3_1_6_1 : certified 2180594847322353 2088121254469632 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_3_1_6 : certified 70341769268463 65253789202176 [31, 41] := branch (takeCase row_1_3_1_6_1 (capEnd (by decide)))

private lemma row_1_3_1 : certified 475167 421632 [23, 31, 41] := branch (takeCase row_1_3_1_1 (takeCase row_1_3_1_2 (takeCase row_1_3_1_3 (takeCase row_1_3_1_4 (takeCase row_1_3_1_5 (takeCase row_1_3_1_6 (capEnd (by decide))))))))

private lemma row_1_3_2_1_1 : certified 5759499207 5522817024 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 3051094177813 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 3175133981705029 (by decide)) (capEnd (by decide))))))

private lemma row_1_3_2_1_2 : certified 178544475417 171379915776 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 3855506107723 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 22489739308076059 (by decide)) (capEnd (by decide))))))

private lemma row_1_3_2_1_3 : certified 5534878737927 5312949977088 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 786633874798933 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_2_1_4 : certified 171581240875737 164701621877760 [41] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide))))

private lemma row_1_3_2_1_5 : certified 5319018467147847 5105750450798592 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_3_2_1 : certified 185790297 172588032 [31, 41] := branch (takeCase row_1_3_2_1_1 (takeCase row_1_3_2_1_2 (takeCase row_1_3_2_1_3 (takeCase row_1_3_2_1_4 (takeCase row_1_3_2_1_5 (capEnd (by decide)))))))

private lemma row_1_3_2_2_1 : certified 132468481761 127254908928 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))))

private lemma row_1_3_2_2_2 : certified 4106522934591 3948878892672 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_2_2_3 : certified 127302210972321 122419222388736 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_3_2_2_4 : certified 3946368540141951 3794999870766720 [41] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_1_3_2_2 : certified 4273176831 3976715904 [31, 41] := branch (takeCase row_1_3_2_2_1 (takeCase row_1_3_2_2_2 (takeCase row_1_3_2_2_3 (takeCase row_1_3_2_2_4 (capEnd (by decide))))))

private lemma row_1_3_2_3_1 : certified 3046775080503 2927093022720 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 1404826488230341 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_2_3_2 : certified 94450027495593 90831355361280 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 51058711887647131 (by decide)) (capEnd (by decide))))

private lemma row_1_3_2_3_3 : certified 2927950852363383 2815863487856640 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_3_2_3 : certified 98283067113 91471656960 [31, 41] := branch (takeCase row_1_3_2_3_1 (takeCase row_1_3_2_3_2 (takeCase row_1_3_2_3_3 (capEnd (by decide)))))

private lemma row_1_3_2_4_1 : certified 70075826851569 67323369639936 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 38358442897054339 (by decide)) (capEnd (by decide))))

private lemma row_1_3_2_4_2 : certified 2172350632398639 2089128314139264 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_3_2_4 : certified 2260510543599 2103855301248 [31, 41] := branch (takeCase row_1_3_2_4_1 (takeCase row_1_3_2_4_2 (capEnd (by decide))))

private lemma row_1_3_2_5_1 : certified 1611744017586087 1548437731835904 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_3_2_5 : certified 51991742502777 48388679119872 [31, 41] := branch (takeCase row_1_3_2_5_1 (capEnd (by decide)))

private lemma row_1_3_2 : certified 8077839 7191168 [23, 31, 41] := branch (takeCase row_1_3_2_1 (takeCase row_1_3_2_2 (takeCase row_1_3_2_3 (takeCase row_1_3_2_4 (takeCase row_1_3_2_5 (capEnd (by decide)))))))

private lemma row_1_3_3_1_1 : certified 97911486519 93905879040 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 10361402899397 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 27519557346608117 (by decide)) (capEnd (by decide))))))

private lemma row_1_3_3_1_2 : certified 3035256082089 2914016808960 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 1376557050062747 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_3_1_3 : certified 94092938544759 90337455636480 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 26122068527507717 (by decide)) (capEnd (by decide))))

private lemma row_1_3_3_1_4 : certified 2916881094887529 2800464059289600 [41] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_1_3_3_1 : certified 3158435049 2934558720 [31, 41] := branch (takeCase row_1_3_3_1_1 (takeCase row_1_3_3_1_2 (takeCase row_1_3_3_1_3 (takeCase row_1_3_3_1_4 (capEnd (by decide))))))

private lemma row_1_3_3_2_1 : certified 2251964189937 2163747962880 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_3_2_2 : certified 69810889888047 67143803973120 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_3_3_2_3 : certified 2164137586529457 2081525540290560 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_3_3_2 : certified 72644006127 67617123840 [31, 41] := branch (takeCase row_1_3_3_2_1 (takeCase row_1_3_3_2_2 (takeCase row_1_3_3_2_3 (capEnd (by decide)))))

private lemma row_1_3_3_3_1 : certified 51795176368551 49770115891200 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 6239253469047413 (by decide)) (capEnd (by decide))))

private lemma row_1_3_3_3_2 : certified 1605650467425081 1544428908748800 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_3_3_3 : certified 1670812140921 1555316121600 [31, 41] := branch (takeCase row_1_3_3_3_1 (takeCase row_1_3_3_3_2 (capEnd (by decide))))

private lemma row_1_3_3_4_1 : certified 1191289056476673 1144716578242560 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_3_3_4 : certified 38428679241183 35772393070080 [31, 41] := branch (takeCase row_1_3_3_4_1 (capEnd (by decide)))

private lemma row_1_3_3 : certified 137323263 122273280 [23, 31, 41] := branch (takeCase row_1_3_3_1 (takeCase row_1_3_3_2 (takeCase row_1_3_3_3 (takeCase row_1_3_3_4 (capEnd (by decide))))))

private lemma row_1_3_4_1_1 : certified 1664495270823 1596417933312 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 157648682054773 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_4_1_2 : certified 51599353395513 49538843993088 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 23734798417232107 (by decide)) (capEnd (by decide))))

private lemma row_1_3_4_1_3 : certified 1599579955260903 1535754051846144 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_3_4_1 : certified 53693395833 49888060416 [31, 41] := branch (takeCase row_1_3_4_1_1 (takeCase row_1_3_4_1_2 (takeCase row_1_3_4_1_3 (capEnd (by decide)))))

private lemma row_1_3_4_2_1 : certified 38283391228929 36784129880064 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_3_4_2_2 : certified 1186785128096799 1141457530340736 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_3_4_2 : certified 1234948104159 1149504058752 [31, 41] := branch (takeCase row_1_3_4_2_1 (takeCase row_1_3_4_2_2 (capEnd (by decide))))

private lemma row_1_3_4_3_1 : certified 880517998265367 846101504655360 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_3_4_3 : certified 28403806395657 26440672020480 [31, 41] := branch (takeCase row_1_3_4_3_1 (capEnd (by decide)))

private lemma row_1_3_4 : certified 2334495471 2078669184 [23, 31, 41] := branch (takeCase row_1_3_4_1 (takeCase row_1_3_4_2 (takeCase row_1_3_4_3 (capEnd (by decide)))))

private lemma row_1_3_5_1_1 : certified 28296419603991 27139122855936 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_3_5_1_2 : certified 877189007723721 842160906123264 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_3_5_1 : certified 912787729161 848097589248 [31, 41] := branch (takeCase row_1_3_5_1_1 (takeCase row_1_3_5_1_2 (capEnd (by decide))))

private lemma row_1_3_5_2_1 : certified 650817650891793 625330622472192 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_3_5_2 : certified 20994117770703 19541581952256 [31, 41] := branch (takeCase row_1_3_5_2_1 (capEnd (by decide)))

private lemma row_1_3_5 : certified 39686423007 35337399552 [23, 31, 41] := branch (takeCase row_1_3_5_1 (takeCase row_1_3_5_2 (capEnd (by decide))))

private lemma row_1_3_6_1_1 : certified 481039133267847 461365106540544 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_3_6_1 : certified 15517391395737 14417659579392 [31, 41] := branch (takeCase row_1_3_6_1_1 (capEnd (by decide)))

private lemma row_1_3_6_2_1 : certified 11063900065160481 10630620996538368 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_3_6_2 : certified 356900002101951 332206906141824 [31, 41] := branch (takeCase row_1_3_6_2_1 (capEnd (by decide)))

private lemma row_1_3_6 : certified 674669191119 600735815808 [23, 31, 41] := branch (takeCase row_1_3_6_1 (takeCase row_1_3_6_2 (capEnd (by decide))))

private lemma row_1_3_7_1_1 : certified 8177665265553399 7843206829178880 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_3_7_1 : certified 263795653727529 245100213411840 [31, 41] := branch (takeCase row_1_3_7_1_1 (capEnd (by decide)))

private lemma row_1_3_7 : certified 11469376249023 10212508892160 [23, 31, 41] := branch (takeCase row_1_3_7_1 (capEnd (by decide)))

private lemma row_1_3 : certified 27951 23424 [17, 23, 31, 41] := branch (takeCase row_1_3_1 (takeCase row_1_3_2 (takeCase row_1_3_3 (takeCase row_1_3_4 (takeCase row_1_3_5 (takeCase row_1_3_6 (takeCase row_1_3_7 (capEnd (by decide)))))))))

private lemma row_1_4_1_1_1 : certified 3726734781 3562168320 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 1588570980943 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 2531350234114783 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))))

private lemma row_1_4_1_1_2 : certified 115528778211 110538535680 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 49849253736913 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 84448567649980993 (by decide)) (capEnd (by decide))))))

private lemma row_1_4_1_1_3 : certified 3581392124541 3426805923840 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 844874408585743 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))

private lemma row_1_4_1_1_4 : certified 111023155860771 106231094956800 [41] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide))))

private lemma row_1_4_1_1_5 : certified 3441717831683901 3293164054978560 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_4_1_1 : certified 120217251 111317760 [31, 41] := branch (takeCase row_1_4_1_1_1 (takeCase row_1_4_1_1_2 (takeCase row_1_4_1_1_3 (takeCase row_1_4_1_1_4 (takeCase row_1_4_1_1_5 (capEnd (by decide)))))))

private lemma row_1_4_1_2_1 : certified 85714899963 82078295040 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))))

private lemma row_1_4_1_2_2 : certified 2657161898853 2546992092960 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))

private lemma row_1_4_1_2_3 : certified 82372018864443 78959319828480 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_4_1_2_4 : certified 2553532584797733 2447741479629600 [41] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_1_4_1_2 : certified 2764996773 2564946720 [31, 41] := branch (takeCase row_1_4_1_2_1 (takeCase row_1_4_1_2_2 (takeCase row_1_4_1_2_3 (takeCase row_1_4_1_2_4 (capEnd (by decide))))))

private lemma row_1_4_1_3_1 : certified 1971442699149 1887949209600 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 886685476961887 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))

private lemma row_1_4_1_3_2 : certified 61114723673619 58585423910400 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 4174566500438977 (by decide)) (capEnd (by decide))))

private lemma row_1_4_1_3_3 : certified 1894556433882189 1816207139635200 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_4_1_3 : certified 63594925779 58998412800 [31, 41] := branch (takeCase row_1_4_1_3_1 (takeCase row_1_4_1_3_2 (takeCase row_1_4_1_3_3 (capEnd (by decide)))))

private lemma row_1_4_1_4_1 : certified 45343182080427 43422980244480 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 5714026568361209 (by decide)) (capEnd (by decide))))

private lemma row_1_4_1_4_2 : certified 1405638644493237 1347469355711520 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_4_1_4 : certified 1462683292917 1356968132640 [31, 41] := branch (takeCase row_1_4_1_4_1 (takeCase row_1_4_1_4_2 (capEnd (by decide))))

private lemma row_1_4_1_5_1 : certified 1042893187849821 998728694046720 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_4_1_5 : certified 33641715737091 31210271688960 [31, 41] := branch (takeCase row_1_4_1_5_1 (capEnd (by decide)))

private lemma row_1_4_1 : certified 5226837 4638240 [23, 31, 41] := branch (takeCase row_1_4_1_1 (takeCase row_1_4_1_2 (takeCase row_1_4_1_3 (takeCase row_1_4_1_4 (takeCase row_1_4_1_5 (capEnd (by decide)))))))

private lemma row_1_4_2_1_1 : certified 63354491277 60754759680 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 14026769726559 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 18479854326127599 (by decide)) (capEnd (by decide))))))

private lemma row_1_4_2_1_2 : certified 1963989229587 1885296136320 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 1050035801462849 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))

private lemma row_1_4_2_1_3 : certified 60883666117197 58446078812160 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 12032130137786399 (by decide)) (capEnd (by decide))))

private lemma row_1_4_2_1_4 : certified 1887393649633107 1811830341763200 [41] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_1_4_2_1 : certified 2043693267 1898586240 [31, 41] := branch (takeCase row_1_4_2_1_1 (takeCase row_1_4_2_1_2 (takeCase row_1_4_2_1_3 (takeCase row_1_4_2_1_4 (capEnd (by decide))))))

private lemma row_1_4_2_2_1 : certified 1457153299371 1399890920960 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 7 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))

private lemma row_1_4_2_2_2 : certified 45171752280501 43440365141040 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_4_2_2_3 : certified 1400324320695531 1346695065963520 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_4_2_2 : certified 47004945141 43746591280 [31, 41] := branch (takeCase row_1_4_2_2_1 (takeCase row_1_4_2_2_2 (takeCase row_1_4_2_2_3 (capEnd (by decide)))))

private lemma row_1_4_2_3_1 : certified 33514525885533 32200022630400 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 1529799053715311 (by decide)) (capEnd (by decide))))

private lemma row_1_4_2_3_2 : certified 1038950302451523 999206952249600 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_4_2_3 : certified 1081113738243 1006250707200 [31, 41] := branch (takeCase row_1_4_2_3_1 (takeCase row_1_4_2_3_2 (capEnd (by decide))))

private lemma row_1_4_2_4_1 : certified 770834095367259 740603051947520 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_4_2_4 : certified 24865615979589 23143845373360 [31, 41] := branch (takeCase row_1_4_2_4_1 (capEnd (by decide)))

private lemma row_1_4_2 : certified 88856229 79107760 [23, 31, 41] := branch (takeCase row_1_4_2_1 (takeCase row_1_4_2_2 (takeCase row_1_4_2_3 (takeCase row_1_4_2_4 (capEnd (by decide))))))

private lemma row_1_4_3_1_1 : certified 1077026351709 1033028812800 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 530438519178607 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))

private lemma row_1_4_3_1_2 : certified 33387816902979 32056175347200 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 14631380989611697 (by decide)) (capEnd (by decide))))

private lemma row_1_4_3_1_3 : certified 1035022323992349 993773717913600 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_4_3_1 : certified 34742785539 32282150400 [31, 41] := branch (takeCase row_1_4_3_1_1 (takeCase row_1_4_3_1_2 (takeCase row_1_4_3_1_3 (capEnd (by decide)))))

private lemma row_1_4_3_2_1 : certified 24771606089307 23802705561600 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_4_3_2_2 : certified 767919788768517 738627706958400 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_4_3_2 : certified 799084067397 743834548800 [31, 41] := branch (takeCase row_1_4_3_2_1 (takeCase row_1_4_3_2_2 (capEnd (by decide))))

private lemma row_1_4_3_3_1 : certified 569746940054061 547505270784000 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_4_3_3 : certified 18378933550131 17109539712000 [31, 41] := branch (takeCase row_1_4_3_3_1 (capEnd (by decide)))

private lemma row_1_4_3_4_1 : certified 13104179621243403 12592664270899200 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_4_3_4 : certified 422715471653013 393520758465600 [31, 41] := branch (takeCase row_1_4_3_4_1 (capEnd (by decide)))

private lemma row_1_4_3 : certified 1510555893 1345089600 [23, 31, 41] := branch (takeCase row_1_4_3_1 (takeCase row_1_4_3_2 (takeCase row_1_4_3_3 (takeCase row_1_4_3_4 (capEnd (by decide))))))

private lemma row_1_4_4_1_1 : certified 18309447979053 17561687715840 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 7989798140444031 (by decide)) (capEnd (by decide))))

private lemma row_1_4_4_1_2 : certified 567592887350643 544961121932160 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_4_4_1 : certified 590627354163 548802741120 [31, 41] := branch (takeCase row_1_4_4_1_1 (takeCase row_1_4_4_1_2 (capEnd (by decide))))

private lemma row_1_4_4_2_1 : certified 421117303518219 404650554452480 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_4_4_2_2 : certified 13054636409064789 12556812517853520 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_4_4_2 : certified 13584429145749 12645329826640 [31, 41] := branch (takeCase row_1_4_4_2_1 (takeCase row_1_4_4_2_2 (capEnd (by decide))))

private lemma row_1_4_4_3_1 : certified 9685697980919037 9307694489395200 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_4_4_3 : certified 312441870352227 290865452793600 [31, 41] := branch (takeCase row_1_4_4_3_1 (capEnd (by decide)))

private lemma row_1_4_4 : certified 25679450181 22866780880 [23, 31, 41] := branch (takeCase row_1_4_4_1 (takeCase row_1_4_4_2 (takeCase row_1_4_4_3 (capEnd (by decide)))))

private lemma row_1_4_5_1_1 : certified 311260615643901 298548889067520 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_4_5_1_2 : certified 9649079084960931 9264345213876480 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_4_5_1 : certified 10040665020771 9329652783360 [31, 41] := branch (takeCase row_1_4_5_1_1 (takeCase row_1_4_5_1_2 (capEnd (by decide))))

private lemma row_1_4_5_2_1 : certified 7158994159809723 6879063985597440 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_4_5_2 : certified 230935295477733 214970749549920 [31, 41] := branch (takeCase row_1_4_5_2_1 (capEnd (by decide)))

private lemma row_1_4_5 : certified 436550653077 388735532640 [23, 31, 41] := branch (takeCase row_1_4_5_1 (takeCase row_1_4_5_2 (capEnd (by decide))))

private lemma row_1_4_6_1_1 : certified 5291430465946317 5075331312046080 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_4_6_1 : certified 170691305353107 158604103501440 [31, 41] := branch (takeCase row_1_4_6_1_1 (capEnd (by decide)))

private lemma row_1_4_6 : certified 7421361102309 6608504312560 [23, 31, 41] := branch (takeCase row_1_4_6_1 (capEnd (by decide)))

private lemma row_1_4 : certified 307461 257680 [17, 23, 31, 41] := branch (takeCase row_1_4_1 (takeCase row_1_4_2 (takeCase row_1_4_3 (takeCase row_1_4_4 (takeCase row_1_4_5 (takeCase row_1_4_6 (capEnd (by decide))))))))

private lemma row_1_5_1_1_1 : certified 40994082591 39184072704 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))))

private lemma row_1_5_1_1_2 : certified 1270816560321 1215930756096 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))

private lemma row_1_5_1_1_3 : certified 39395313369951 37695077941248 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_5_1_1_4 : certified 1221254714468481 1168548640680960 [41] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_1_5_1_1 : certified 1322389761 1224502272 [31, 41] := branch (takeCase row_1_5_1_1_1 (takeCase row_1_5_1_1_2 (takeCase row_1_5_1_1_3 (takeCase row_1_5_1_1_4 (capEnd (by decide))))))

private lemma row_1_5_1_2_1 : certified 942863899593 902866341888 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))

private lemma row_1_5_1_2_2 : certified 29228780887383 28017071171712 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_5_1_2_3 : certified 906092207508873 868557420896256 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_5_1_2 : certified 30414964503 28214573184 [31, 41] := branch (takeCase row_1_5_1_2_1 (takeCase row_1_5_1_2_2 (takeCase row_1_5_1_2_3 (capEnd (by decide)))))

private lemma row_1_5_1_3_1 : certified 21685869690639 20767558533120 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_5_1_3_2 : certified 672261960409809 644443300730880 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_5_1_3 : certified 699544183569 648986204160 [31, 41] := branch (takeCase row_1_5_1_3_1 (takeCase row_1_5_1_3_2 (capEnd (by decide))))

private lemma row_1_5_1_4_1 : certified 498775002884697 477655478931456 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_5_1_4 : certified 16089516222087 14926733716608 [31, 41] := branch (takeCase row_1_5_1_4_1 (capEnd (by decide)))

private lemma row_1_5_1_5_1 : certified 11471825066348031 10986077648093184 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_5_1_5 : certified 370058873108001 343314926502912 [31, 41] := branch (takeCase row_1_5_1_5_1 (capEnd (by decide)))

private lemma row_1_5_1 : certified 57495207 51020928 [23, 31, 41] := branch (takeCase row_1_5_1_1 (takeCase row_1_5_1_2 (takeCase row_1_5_1_3 (takeCase row_1_5_1_4 (takeCase row_1_5_1_5 (capEnd (by decide)))))))

private lemma row_1_5_2_1_1 : certified 696899404047 668306128896 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))

private lemma row_1_5_2_1_2 : certified 21603881525457 20738374562304 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_5_2_1_3 : certified 669720327289167 642910495997952 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_5_2_1 : certified 22480625937 20884566528 [31, 41] := branch (takeCase row_1_5_2_1_1 (takeCase row_1_5_2_1_2 (takeCase row_1_5_2_1_3 (capEnd (by decide)))))

private lemma row_1_5_2_2_1 : certified 16028686293081 15398887053312 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_5_2_2_2 : certified 496889275085511 477846713873088 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_5_2_2 : certified 517054396551 481215220416 [31, 41] := branch (takeCase row_1_5_2_2_1 (takeCase row_1_5_2_2_2 (capEnd (by decide))))

private lemma row_1_5_2_3_1 : certified 368659784740863 354202248314880 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_5_2_3_2 : certified 11428453326966753 10991338518021120 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_5_2_3 : certified 11892251120673 11068820259840 [31, 41] := branch (takeCase row_1_5_2_3_1 (takeCase row_1_5_2_3_2 (capEnd (by decide))))

private lemma row_1_5_2_4_1 : certified 8479175049039849 8146679557330944 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_5_2_4 : certified 273521775775479 254583736166592 [31, 41] := branch (takeCase row_1_5_2_4_1 (capEnd (by decide)))

private lemma row_1_5_2 : certified 977418519 870190272 [23, 31, 41] := branch (takeCase row_1_5_2_1 (takeCase row_1_5_2_2 (takeCase row_1_5_2_3 (takeCase row_1_5_2_4 (capEnd (by decide))))))

private lemma row_1_5_3_1_1 : certified 11847289868799 11363381084160 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_5_3_1_2 : certified 367265985932769 352619919267840 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_5_3_1_3 : certified 11385245563915839 10931572602961920 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_5_3_1 : certified 382170640929 355105658880 [31, 41] := branch (takeCase row_1_5_3_1_1 (takeCase row_1_5_3_1_2 (takeCase row_1_5_3_1_3 (capEnd (by decide)))))

private lemma row_1_5_3_2_1 : certified 272487666982377 261831239147520 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_5_3_2_2 : certified 8447117676453687 8124950639796480 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_5_3_2 : certified 8789924741367 8182226223360 [31, 41] := branch (takeCase row_1_5_3_2_1 (takeCase row_1_5_3_2_2 (capEnd (by decide))))

private lemma row_1_5_3_3_1 : certified 6267216340594671 6022591974604800 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_5_3_3 : certified 202168269051441 188205999206400 [31, 41] := branch (takeCase row_1_5_3_3_1 (capEnd (by decide)))

private lemma row_1_5_3 : certified 16616114823 14796069120 [23, 31, 41] := branch (takeCase row_1_5_3_1 (takeCase row_1_5_3_2 (takeCase row_1_5_3_3 (capEnd (by decide)))))

private lemma row_1_5_4_1_1 : certified 201403927769583 193179655323648 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_5_4_1_2 : certified 6243521760857073 5994606179261952 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_5_4_1 : certified 6496900895793 6036864228864 [31, 41] := branch (takeCase row_1_5_4_1_1 (takeCase row_1_5_4_1_2 (capEnd (by decide))))

private lemma row_1_5_4_2_1 : certified 4632290338700409 4451181224749056 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_5_4_2 : certified 149428720603239 139099413273408 [31, 41] := branch (takeCase row_1_5_4_2_1 (capEnd (by decide)))

private lemma row_1_5_4 : certified 282473951991 251536009536 [23, 31, 41] := branch (takeCase row_1_5_4_1 (takeCase row_1_5_4_2 (capEnd (by decide))))

private lemma row_1_5_5_1_1 : certified 3423866772082911 3284056317394944 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_5_5_1 : certified 110447315228481 102626759918592 [31, 41] := branch (takeCase row_1_5_5_1_1 (capEnd (by decide)))

private lemma row_1_5_5 : certified 4802057183847 4276114996608 [23, 31, 41] := branch (takeCase row_1_5_5_1 (capEnd (by decide)))

private lemma row_1_5 : certified 3382071 2834496 [17, 23, 31, 41] := branch (takeCase row_1_5_1 (takeCase row_1_5_2 (takeCase row_1_5_3 (takeCase row_1_5_4 (takeCase row_1_5_5 (capEnd (by decide)))))))

private lemma row_1_6_1_1_1 : certified 450934908501 431025020928 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 119759719339783 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))

private lemma row_1_6_1_1_2 : certified 13978982163531 13375245180672 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 1452242272057369 (by decide)) (capEnd (by decide))))

private lemma row_1_6_1_1_3 : certified 433348447069461 414646070132736 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_6_1_1 : certified 14546287371 13469531904 [31, 41] := branch (takeCase row_1_6_1_1_1 (takeCase row_1_6_1_1_2 (takeCase row_1_6_1_1_3 (capEnd (by decide)))))

private lemma row_1_6_1_2_1 : certified 10371502895523 9931534857216 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_6_1_2_2 : certified 321516589761213 308187941037984 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_6_1_2_3 : certified 9967014282597603 9554136532641792 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_6_1_2 : certified 334564609533 310360464288 [31, 41] := branch (takeCase row_1_6_1_2_1 (takeCase row_1_6_1_2_2 (takeCase row_1_6_1_2_3 (capEnd (by decide)))))

private lemma row_1_6_1_3_1 : certified 238544566597029 228443261091840 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 5919949013266327 (by decide)) (capEnd (by decide))))

private lemma row_1_6_1_3_2 : certified 7394881564507899 7088879945756160 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_6_1_3 : certified 7694986019259 7138851909120 [31, 41] := branch (takeCase row_1_6_1_3_1 (takeCase row_1_6_1_3_2 (capEnd (by decide))))

private lemma row_1_6_1_4_1 : certified 5486525031731667 5254212964488192 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_6_1_4 : certified 176984678442957 164194155140256 [31, 41] := branch (takeCase row_1_6_1_4_1 (capEnd (by decide)))

private lemma row_1_6_1 : certified 632447277 561230496 [23, 31, 41] := branch (takeCase row_1_6_1_1 (takeCase row_1_6_1_2 (takeCase row_1_6_1_3 (takeCase row_1_6_1_4 (capEnd (by decide))))))

private lemma row_1_6_2_1_1 : certified 7665893444517 7351371190272 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 2306204458032535 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))

private lemma row_1_6_2_1_2 : certified 237642696780027 228122237248128 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 43164031046337929 (by decide)) (capEnd (by decide))))

private lemma row_1_6_2_1_3 : certified 7366923600180837 7072019085041664 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_6_2_1 : certified 247286885307 229730349696 [31, 41] := branch (takeCase row_1_6_2_1_1 (takeCase row_1_6_2_1_2 (takeCase row_1_6_2_1_3 (capEnd (by decide)))))

private lemma row_1_6_2_2_1 : certified 176315549223891 169387844509184 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 7 (by decide)) (capEnd (by decide))))

private lemma row_1_6_2_2_2 : certified 5465782025940621 5256316549925616 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_6_2_2 : certified 5687598362061 5293370140912 [31, 41] := branch (takeCase row_1_6_2_2_1 (takeCase row_1_6_2_2_2 (capEnd (by decide))))

private lemma row_1_6_2_3_1 : certified 4055257632149493 3896226730844160 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_6_2_3 : certified 130814762327403 121757085338880 [31, 41] := branch (takeCase row_1_6_2_3_1 (capEnd (by decide)))

private lemma row_1_6_2 : certified 10751603709 9572097904 [23, 31, 41] := branch (takeCase row_1_6_2_1 (takeCase row_1_6_2_2 (takeCase row_1_6_2_3 (capEnd (by decide)))))

private lemma row_1_6_3_1_1 : certified 130320188556789 124997256069120 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 27539507785124647 (by decide)) (capEnd (by decide))))

private lemma row_1_6_3_1_2 : certified 4039925845260459 3878821102394880 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_6_3_1 : certified 4203877050219 3906164252160 [31, 41] := branch (takeCase row_1_6_3_1_1 (takeCase row_1_6_3_1_2 (capEnd (by decide))))

private lemma row_1_6_3_2_1 : certified 2997364336806147 2880145108592640 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_6_3_2 : certified 96689172155037 90004534643520 [31, 41] := branch (takeCase row_1_6_3_2_1 (capEnd (by decide)))

private lemma row_1_6_3 : certified 182777263053 162756843840 [23, 31, 41] := branch (takeCase row_1_6_3_1 (takeCase row_1_6_3_2 (capEnd (by decide))))

private lemma row_1_6_4_1_1 : certified 2215443205465413 2124977299009536 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_6_4_1 : certified 71465909853723 66405540594048 [31, 41] := branch (takeCase row_1_6_4_1_1 (capEnd (by decide)))

private lemma row_1_6_4 : certified 3107213471901 2766897524752 [23, 31, 41] := branch (takeCase row_1_6_4_1 (capEnd (by decide)))

private lemma row_1_6 : certified 37202781 31179472 [17, 23, 31, 41] := branch (takeCase row_1_6_1 (takeCase row_1_6_2 (takeCase row_1_6_3 (takeCase row_1_6_4 (capEnd (by decide))))))

private lemma row_1_7_1_1_1 : certified 4960283993511 4741275451392 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 453021881349749 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))

private lemma row_1_7_1_1_2 : certified 153768803798841 147127703851008 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 61190414514603755 (by decide)) (capEnd (by decide))))

private lemma row_1_7_1_1_3 : certified 4766832917764071 4561106984239104 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_7_1_1 : certified 160009161081 148164857856 [31, 41] := branch (takeCase row_1_7_1_1_1 (takeCase row_1_7_1_1_2 (takeCase row_1_7_1_1_3 (capEnd (by decide)))))

private lemma row_1_7_1_2_1 : certified 114086531850753 109246888525824 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_7_1_2_2 : certified 3536682487373343 3390067509566976 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_7_1_2 : certified 3680210704863 3413965266432 [31, 41] := branch (takeCase row_1_7_1_2_1 (takeCase row_1_7_1_2_2 (capEnd (by decide))))

private lemma row_1_7_1_3_1 : certified 2623990232567319 2512875989237760 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_7_1_3 : certified 84644846211849 78527374663680 [31, 41] := branch (takeCase row_1_7_1_3_1 (capEnd (by decide)))

private lemma row_1_7_1 : certified 6956920047 6173535744 [23, 31, 41] := branch (takeCase row_1_7_1_1 (takeCase row_1_7_1_2 (takeCase row_1_7_1_3 (capEnd (by decide)))))

private lemma row_1_7_2_1_1 : certified 84324827889687 80865086865408 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 29206239325713445 (by decide)) (capEnd (by decide))))

private lemma row_1_7_2_1_2 : certified 2614069664580297 2509344726792192 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_7_2_1 : certified 2720155738377 2527033964544 [31, 41] := branch (takeCase row_1_7_2_1_1 (takeCase row_1_7_2_1_2 (capEnd (by decide))))

private lemma row_1_7_2_2_1 : certified 1939471041462801 1863266376523776 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_7_2_2 : certified 62563581982671 58227074266368 [31, 41] := branch (takeCase row_1_7_2_2_1 (capEnd (by decide)))

private lemma row_1_7_2 : certified 118267640799 105293081856 [23, 31, 41] := branch (takeCase row_1_7_2_1 (takeCase row_1_7_2_2 (capEnd (by decide))))

private lemma row_1_7_3_1_1 : certified 1433522074124679 1374969880903680 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_7_3_1 : certified 46242647552409 42967808778240 [31, 41] := branch (takeCase row_1_7_3_1_1 (capEnd (by decide)))

private lemma row_1_7_3 : certified 2010549893583 1790325365760 [23, 31, 41] := branch (takeCase row_1_7_3_1 (capEnd (by decide)))

private lemma row_1_7 : certified 409230591 342974208 [17, 23, 31, 41] := branch (takeCase row_1_7_1 (takeCase row_1_7_2 (takeCase row_1_7_3 (capEnd (by decide)))))

private lemma row_1_8_1_1_1 : certified 54563123928621 52154030186496 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_1_8_1_1_2 : certified 1691456841787251 1618404749224704 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_8_1_1 : certified 1760100771891 1629813443328 [31, 41] := branch (takeCase row_1_8_1_1_1 (takeCase row_1_8_1_1_2 (capEnd (by decide))))

private lemma row_1_8_1_2_1 : certified 1254951850358283 1201715778880512 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_8_1_2 : certified 40482317753493 37553618090016 [31, 41] := branch (takeCase row_1_8_1_2_1 (capEnd (by decide)))

private lemma row_1_8_1 : certified 76526120517 67908893472 [23, 31, 41] := branch (takeCase row_1_8_1_1 (takeCase row_1_8_1_2 (capEnd (by decide))))

private lemma row_1_8_2_1_1 : certified 927573106786557 889515959291904 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_8_2_1 : certified 29921713122147 27797373727872 [31, 41] := branch (takeCase row_1_8_2_1_1 (capEnd (by decide)))

private lemma row_1_8_2 : certified 1300944048789 1158223905328 [23, 31, 41] := branch (takeCase row_1_8_2_1 (capEnd (by decide)))

private lemma row_1_8 : certified 4501536501 3772716304 [17, 23, 31, 41] := branch (takeCase row_1_8_1 (takeCase row_1_8_2 (capEnd (by decide))))

private lemma row_1_9_1_1_1 : certified 600194363214831 573694332272640 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_9_1_1 : certified 19361108490801 17927947883520 [31, 41] := branch (takeCase row_1_9_1_1_1 (capEnd (by decide)))

private lemma row_1_9_1 : certified 841787325687 746997828480 [23, 31, 41] := branch (takeCase row_1_9_1_1 (capEnd (by decide)))

private lemma row_1_9_2_1_1 : certified 10203304174652127 9784675555983360 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_9_2_1 : certified 329138844343617 305771111124480 [31, 41] := branch (takeCase row_1_9_2_1_1 (capEnd (by decide)))

private lemma row_1_9_2 : certified 14310384536679 12740462963520 [23, 31, 41] := branch (takeCase row_1_9_2_1 (capEnd (by decide)))

private lemma row_1_9 : certified 49516901511 41499879360 [17, 23, 31, 41] := branch (takeCase row_1_9_1 (takeCase row_1_9_2 (capEnd (by decide))))

private lemma row_1_10_1_1_1 : certified 6602137995363141 6310637655220224 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_1_10_1_1 : certified 212972193398811 197207426725632 [31, 41] := branch (takeCase row_1_10_1_1_1 (capEnd (by decide)))

private lemma row_1_10_1 : certified 9259660582557 8216976113568 [23, 31, 41] := branch (takeCase row_1_10_1_1 (capEnd (by decide)))

private lemma row_1_10 : certified 544685916621 456498672976 [17, 23, 31, 41] := branch (takeCase row_1_10_1 (capEnd (by decide)))

private lemma row_1 : certified 21 16 [11, 17, 23, 31, 41] := branch (takeCase row_1_1 (takeCase row_1_2 (takeCase row_1_3 (takeCase row_1_4 (takeCase row_1_5 (takeCase row_1_6 (takeCase row_1_7 (takeCase row_1_8 (takeCase row_1_9 (takeCase row_1_10 (capEnd (by decide))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_1_21_43 : safe 32947023417 32584052736 1 43 48 :=
  scan_sound 32947023417 32584052736 1 43 [(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(147,0),(3,0),(51,0),(122755301933,0),(3,0),(43456465681,0),(33,0),(3,0),(871609855819,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(603113624165,0),(3,0),(33,0),(7,0),(3,0),(69,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_1_21_139 : safe 32947023417 32584052736 1 139 22 :=
  scan_sound 32947023417 32584052736 1 139 [(21,0),(3,0),(11,0),(5,0),(3,0),(200031748591,0),(466398562589,0),(3,0),(5,0),(994962627095,0),(3,0),(7,0),(123,0),(3,0),(21,0),(13,0),(3,0),(1761178031335,0),(5,0),(3,0),(596106675961,0),(21,0)] (by decide)
private lemma b_2_1_1_1_1_21 : barrier 32947023417 32584052736 1 := block (n:=70) (join z_2_1_1_1_1_21_43 z_2_1_1_1_1_21_139) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_1_22_43 : safe 32947023417 32584052736 2 43 48 :=
  scan_sound 32947023417 32584052736 2 43 [(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(31669222133723,0),(3,0),(81355823166227,0),(21942491491403,0),(3,0),(21,0),(21,0),(3,0),(91110129621371,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(141981933419291,0),(3,0),(43831852240643,0),(7,0),(3,0),(21,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_1_22_139 : safe 32947023417 32584052736 2 139 22 :=
  scan_sound 32947023417 32584052736 2 139 [(24838358617907,0),(3,0),(11,0),(5,0),(3,0),(651,0),(21,0),(3,0),(5,0),(254195916346691,0),(3,0),(7,0),(21,0),(3,0),(160450524782027,0),(13,0),(3,0),(202164782512739,0),(5,0),(3,0),(21,0),(48224867204531,0)] (by decide)
private lemma b_2_1_1_1_1_22 : barrier 32947023417 32584052736 2 := block (n:=70) (join z_2_1_1_1_1_22_43 z_2_1_1_1_1_22_139) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_1_23_43 : safe 32947023417 32584052736 3 43 48 :=
  scan_sound 32947023417 32584052736 3 43 [(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(147,0),(3,0),(51,0),(1052474313303677,0),(3,0),(5762625331500313,0),(33,0),(3,0),(1945112570584747,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(7356515459381093,0),(3,0),(33,0),(7,0),(3,0),(69,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_1_23_139 : safe 32947023417 32584052736 3 139 22 :=
  scan_sound 32947023417 32584052736 3 139 [(21,0),(3,0),(11,0),(5,0),(3,0),(51,0),(11287954938400589,0),(3,0),(5,0),(51,0),(3,0),(7,0),(123,0),(3,0),(21,0),(13,0),(3,0),(123,0),(5,0),(3,0),(26272498471855441,0),(21,0)] (by decide)
private lemma b_2_1_1_1_1_23 : barrier 32947023417 32584052736 3 := block (n:=70) (join z_2_1_1_1_1_23_43 z_2_1_1_1_1_23_139) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_1_24_43 : safe 32947023417 32584052736 4 43 41 :=
  scan_sound 32947023417 32584052736 4 43 [(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(1023,0),(3,0),(93,0),(33,0),(3,0),(1341895419986092427,0),(93,0),(3,0),(33,0),(5,0),(3,0),(7,0),(11,0),(3,0)] (by decide)
private lemma b_2_1_1_1_1_24 : barrier 32947023417 32584052736 4 := block (n:=41) z_2_1_1_1_1_24_43 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_1_25_43 : safe 32947023417 32584052736 5 43 7 :=
  scan_sound 32947023417 32584052736 5 43 [(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0)] (by decide)
private lemma b_2_1_1_1_1_25 : barrier 32947023417 32584052736 5 := block (n:=7) z_2_1_1_1_1_25_43 (by decide)
private lemma b_2_1_1_1_1_26 : barrier 32947023417 32584052736 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_1_1_1_1_2 : certified 32947023417 32584052736 [] := by
  intro _ _
  refine ⟨by decide,by decide,?_⟩
  intro a lo hi
  interval_cases a
  · exact b_2_1_1_1_1_21
  · exact b_2_1_1_1_1_22
  · exact b_2_1_1_1_1_23
  · exact b_2_1_1_1_1_24
  · exact b_2_1_1_1_1_25
  · exact b_2_1_1_1_1_26

private lemma row_2_1_1_1_1 : certified 19599657 18911232 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase row_2_1_1_1_1_2 (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 1668032330219 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 8010786619059899 (by decide)) (capEnd (by decide))))))))

private lemma row_2_1_1_1_2 : certified 607589367 586839168 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 204783405701 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 143192907791669 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))))

private lemma row_2_1_1_1_3 : certified 18835270377 18192605184 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 1298186963675 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 1783928145348779 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_1_1_4 : certified 583893381687 563971351680 [41] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_1_1_5 : certified 18100694832297 17483112493056 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide))))

private lemma row_2_1_1_1_6 : certified 561121539801207 541976487875712 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_2_1_1_1 : certified 632247 590976 [31, 41] := branch (takeCase row_2_1_1_1_1 (takeCase row_2_1_1_1_2 (takeCase row_2_1_1_1_3 (takeCase row_2_1_1_1_4 (takeCase row_2_1_1_1_5 (takeCase row_2_1_1_1_6 (capEnd (by decide))))))))

private lemma row_2_1_1_2_1 : certified 450792111 435746304 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))))))

private lemma row_2_1_1_2_2 : certified 13974555441 13521752496 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_1_2_3 : certified 433211218671 419187944448 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_1_2_4 : certified 13429547778801 12994839894960 [41] := branch (takeCase (fun _ => quick 1617 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide))))

private lemma row_2_1_1_2_5 : certified 416315981142831 402840050360832 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_2_1_1_2_6 : certified 12905795415427761 12488041574802864 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_2_1_1_2 : certified 14541681 13617072 [31, 41] := branch (takeCase row_2_1_1_2_1 (takeCase row_2_1_1_2_2 (takeCase row_2_1_1_2_3 (takeCase row_2_1_1_2_4 (takeCase row_2_1_1_2_5 (takeCase row_2_1_1_2_6 (capEnd (by decide))))))))

private lemma row_2_1_1_3_1 : certified 10368218553 10022952960 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 3917151523691 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 9647198846226491 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_1_3_2 : certified 321414775143 311024759040 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 132973053685301 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_1_3_3 : certified 9963858029433 9642080747520 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 2585512380871211 (by decide)) (capEnd (by decide))))

private lemma row_2_1_1_3_4 : certified 308879598912423 298904816390400 [41] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide))))

private lemma row_2_1_1_3_5 : certified 9575267566285113 9266049621319680 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_2_1_1_3 : certified 334458663 313217280 [31, 41] := branch (takeCase row_2_1_1_3_1 (takeCase row_2_1_1_3_2 (takeCase row_2_1_1_3_3 (takeCase row_2_1_1_3_4 (takeCase row_2_1_1_3_5 (capEnd (by decide)))))))

private lemma row_2_1_1_4_1 : certified 238469026719 230528706048 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 74768804013517 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_1_4_2 : certified 7392539828289 7153593909552 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 831515514764755 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_1_4_3 : certified 229168734676959 221768615218176 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 29680757694189325 (by decide)) (capEnd (by decide))))

private lemma row_2_1_1_4_4 : certified 7104230774985729 6874834275785520 [41] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_2_1_1_4 : certified 7692549249 7204022064 [31, 41] := branch (takeCase row_2_1_1_4_1 (takeCase row_2_1_1_4_2 (takeCase row_2_1_1_4_3 (takeCase row_2_1_1_4_4 (capEnd (by decide))))))

private lemma row_2_1_1_5_1 : certified 5484787614537 5302161027072 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_1_5_2 : certified 170028416050647 164532684371328 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_2_1_1_5_3 : certified 5270880897570057 5100678908043264 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_2_1_1_5 : certified 176928632727 165692532096 [31, 41] := branch (takeCase row_2_1_1_5_1 (takeCase row_2_1_1_5_2 (takeCase row_2_1_1_5_3 (capEnd (by decide)))))

private lemma row_2_1_1_6_1 : certified 126150115134351 121949704410624 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 37762837486610941 (by decide)) (capEnd (by decide))))

private lemma row_2_1_1_6_2 : certified 3910653569164881 3784251764992176 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_2_1_1_6 : certified 4069358552721 3810928262832 [31, 41] := branch (takeCase row_2_1_1_6_1 (takeCase row_2_1_1_6_2 (capEnd (by decide))))

private lemma row_2_1_1_7_1 : certified 2901452648090073 2804843202232320 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_2_1_1_7 : certified 93595246712583 87651350069760 [31, 41] := branch (takeCase row_2_1_1_7_1 (capEnd (by decide)))

private lemma row_2_1_1 : certified 27489 24624 [23, 31, 41] := branch (takeCase row_2_1_1_1 (takeCase row_2_1_1_2 (takeCase row_2_1_1_3 (takeCase row_2_1_1_4 (takeCase row_2_1_1_5 (takeCase row_2_1_1_6 (takeCase row_2_1_1_7 (capEnd (by decide)))))))))

private lemma row_2_1_2_1_1 : certified 333194169 322541568 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 112729520491 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 60242764011067 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))))

private lemma row_2_1_2_1_2 : certified 10329019239 10008868032 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 1928555409973 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 1858122650883877 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_2_1_3 : certified 320199596409 310284988416 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 169473755191339 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_2_1_4 : certified 9926187488679 9618844720320 [41] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide))))

private lemma row_2_1_2_1_5 : certified 307711812149049 298184196409344 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide))))

private lemma row_2_1_2_1_6 : certified 9539066176620519 9243710098769088 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_2_1_2_1 : certified 10748199 10079424 [31, 41] := branch (takeCase row_2_1_2_1_1 (takeCase row_2_1_2_1_2 (takeCase row_2_1_2_1_3 (takeCase row_2_1_2_1_4 (takeCase row_2_1_2_1_5 (takeCase row_2_1_2_1_6 (capEnd (by decide))))))))

private lemma row_2_1_2_2_1 : certified 7663465887 7431895296 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_2_2_2 : certified 237567442497 230621000904 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_2_2_3 : certified 7364590717407 7149483274752 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_2_2_4 : certified 228302312239617 221634213764040 [41] := branch (takeCase (fun _ => quick 1617 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide))))

private lemma row_2_1_2_2_5 : certified 7077371679428127 6870660858931968 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_2_1_2_2 : certified 247208577 232246728 [31, 41] := branch (takeCase row_2_1_2_2_1 (takeCase row_2_1_2_2_2 (takeCase row_2_1_2_2_3 (takeCase row_2_1_2_2_4 (takeCase row_2_1_2_2_5 (capEnd (by decide)))))))

private lemma row_2_1_2_3_1 : certified 176259715401 170947031040 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 88929678395323 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 47022656728483723 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_2_3_2 : certified 5464051177431 5304700056960 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 2802301817522533 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_2_3_3 : certified 169385586500361 164451043860480 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 79001947833510523 (by decide)) (capEnd (by decide))))

private lemma row_2_1_2_3_4 : certified 5250953181511191 5097987701769600 [41] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_2_1_2_3 : certified 5685797271 5342094720 [31, 41] := branch (takeCase row_2_1_2_3_1 (takeCase row_2_1_2_3_2 (takeCase row_2_1_2_3_3 (takeCase row_2_1_2_3_4 (capEnd (by decide))))))

private lemma row_2_1_2_4_1 : certified 4053973454223 3931795153152 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 1553395374815741 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_2_4_2 : certified 125673177080913 122008518346248 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 60683553913297667 (by decide)) (capEnd (by decide))))

private lemma row_2_1_2_4_3 : certified 3895868489508303 3782386937332224 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_2_1_2_4 : certified 130773337233 122868598536 [31, 41] := branch (takeCase row_2_1_2_4_1 (takeCase row_2_1_2_4_2 (takeCase row_2_1_2_4_3 (capEnd (by decide)))))

private lemma row_2_1_2_5_1 : certified 93241389447129 90431301961728 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_2_1_2_5_2 : certified 2890483072860999 2806196338999872 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_2_1_2_5 : certified 3007786756359 2825978186304 [31, 41] := branch (takeCase row_2_1_2_5_1 (takeCase row_2_1_2_5_2 (capEnd (by decide))))

private lemma row_2_1_2_6_1 : certified 2144551957283967 2079919958558976 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_2_1_2_6 : certified 69179095396257 64997498704968 [31, 41] := branch (takeCase row_2_1_2_6_1 (capEnd (by decide)))

private lemma row_2_1_2 : certified 467313 419976 [23, 31, 41] := branch (takeCase row_2_1_2_1 (takeCase row_2_1_2_2 (takeCase row_2_1_2_3 (takeCase row_2_1_2_4 (takeCase row_2_1_2_5 (takeCase row_2_1_2_6 (capEnd (by decide))))))))

private lemma row_2_1_3_1_1 : certified 5664300873 5484257280 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 2534344363451 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 642580539411851 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_3_1_2 : certified 175593327063 170183358720 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 602484746981 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 147535353751616021 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_3_1_3 : certified 5443393138953 5275855503360 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 2195335389421691 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_3_1_4 : certified 168745187307543 163551691987200 [41] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide))))

private lemma row_2_1_3_1_5 : certified 5231100806533833 5070102622986240 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_2_1_3_1 : certified 182719383 171383040 [31, 41] := branch (takeCase row_2_1_3_1_1 (takeCase row_2_1_3_1_2 (takeCase row_2_1_3_1_3 (takeCase row_2_1_3_1_4 (takeCase row_2_1_3_1_5 (capEnd (by decide)))))))

private lemma row_2_1_3_2_1 : certified 130278920079 126366428160 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_3_2_2 : certified 4038646522449 3921308223840 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_3_2_3 : certified 125198042195919 121564503889920 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_2_1_3_2_4 : certified 3881139308073489 3768503569538400 [41] := branch (takeCase (fun _ => quick 1617 (by decide)) (capEnd (by decide)))

private lemma row_2_1_3_2 : certified 4202545809 3948950880 [31, 41] := branch (takeCase row_2_1_3_2_1 (takeCase row_2_1_3_2_2 (takeCase row_2_1_3_2_3 (takeCase row_2_1_3_2_4 (capEnd (by decide))))))

private lemma row_2_1_3_3_1 : certified 2996415161817 2906656358400 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 1180557461776139 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_3_3_2 : certified 92888870016327 90197180121600 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 20318137431717269 (by decide)) (capEnd (by decide))))

private lemma row_2_1_3_3_3 : certified 2879554970506137 2796203416780800 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_2_1_3_3 : certified 96658553607 90833011200 [31, 41] := branch (takeCase row_2_1_3_3_1 (takeCase row_2_1_3_3_2 (takeCase row_2_1_3_3_3 (capEnd (by decide)))))

private lemma row_2_1_3_4_1 : certified 68917548721791 66853324753920 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 37972578914844973 (by decide)) (capEnd (by decide))))

private lemma row_2_1_3_4_2 : certified 2136444010375521 2074542233770080 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_2_1_3_4 : certified 2223146732961 2089166398560 [31, 41] := branch (takeCase row_2_1_3_4_1 (takeCase row_2_1_3_4_2 (capEnd (by decide))))

private lemma row_2_1_3_5_1 : certified 1585103620601193 1537626697850880 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_2_1_3_5 : certified 51132374858103 48050834307840 [31, 41] := branch (takeCase row_2_1_3_5_1 (capEnd (by decide)))

private lemma row_2_1_3 : certified 7944321 7140960 [23, 31, 41] := branch (takeCase row_2_1_3_1 (takeCase row_2_1_3_2 (takeCase row_2_1_3_3 (takeCase row_2_1_3_4 (takeCase row_2_1_3_5 (capEnd (by decide)))))))

private lemma row_2_1_4_1_1 : certified 96293114841 93233424384 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 33625572816139 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 31864041546659803 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_4_1_2 : certified 2985086560071 2893149700416 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 357831210051157 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_4_1_3 : certified 92537683362201 89690554257408 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 50170513071891403 (by decide)) (capEnd (by decide))))

private lemma row_2_1_4_1_4 : certified 2868668184228231 2780410095524160 [41] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_2_1_4_1 : certified 3106229511 2913544512 [31, 41] := branch (takeCase row_2_1_4_1_1 (takeCase row_2_1_4_1_2 (takeCase row_2_1_4_1_3 (takeCase row_2_1_4_1_4 (capEnd (by decide))))))

private lemma row_2_1_4_2_1 : certified 2214741641343 2148253486848 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_4_2_2 : certified 68656990881633 66662991013752 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_2_1_4_2_3 : certified 2128366717330623 2066619854347776 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_2_1_4_2 : certified 71443278753 67132921464 [31, 41] := branch (takeCase row_2_1_4_2_1 (takeCase row_2_1_4_2_2 (takeCase row_2_1_4_2_3 (capEnd (by decide)))))

private lemma row_2_1_4_3_1 : certified 50939057750889 49413714923520 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 4993504367452507 (by decide)) (capEnd (by decide))))

private lemma row_2_1_4_3_2 : certified 1579110790277559 1533369341220480 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_2_1_4_3 : certified 1643195411319 1544178591360 [31, 41] := branch (takeCase row_2_1_4_3_1 (takeCase row_2_1_4_3_2 (capEnd (by decide))))

private lemma row_2_1_4_4_1 : certified 1171598328270447 1136519327966976 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_2_1_4_4 : certified 37793494460337 35516228998968 [31, 41] := branch (takeCase row_2_1_4_4_1 (capEnd (by decide)))

private lemma row_2_1_4 : certified 135053457 121397688 [23, 31, 41] := branch (takeCase row_2_1_4_1 (takeCase row_2_1_4_2 (takeCase row_2_1_4_3 (takeCase row_2_1_4_4 (capEnd (by decide))))))

private lemma row_2_1_5_1_1 : certified 1636982952297 1584969265152 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_5_1_2 : certified 50746471521207 49183577509248 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_2_1_5_1_3 : certified 1573140617157417 1524740433076224 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_2_1_5_1 : certified 52805901687 49530289536 [31, 41] := branch (takeCase row_2_1_5_1_1 (takeCase row_2_1_5_1_2 (takeCase row_2_1_5_1_3 (capEnd (by decide)))))

private lemma row_2_1_5_2_1 : certified 37650607902831 36520333484544 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide))))

private lemma row_2_1_5_2_2 : certified 1167168844987761 1133271598442256 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_2_1_5_2 : certified 1214535738801 1141260421392 [31, 41] := branch (takeCase row_2_1_5_2_1 (takeCase row_2_1_5_2_2 (capEnd (by decide))))

private lemma row_2_1_5_3_1 : certified 865963981765113 840033710530560 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_2_1_5_3 : certified 27934321992423 26251053454080 [31, 41] := branch (takeCase row_2_1_5_3_1 (capEnd (by decide)))

private lemma row_2_1_5 : certified 2295908769 2063762064 [23, 31, 41] := branch (takeCase row_2_1_5_1 (takeCase row_2_1_5_2 (takeCase row_2_1_5_3 (capEnd (by decide)))))

private lemma row_2_1_6_1_1 : certified 27828710189049 26944478558208 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 1194714153972907 (by decide)) (capEnd (by decide))))

private lemma row_2_1_6_1_2 : certified 862690015860519 836120850259392 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_2_1_6_1 : certified 897700328679 842014954944 [31, 41] := branch (takeCase row_2_1_6_1_1 (takeCase row_2_1_6_1_2 (capEnd (by decide))))

private lemma row_2_1_6_2_1 : certified 640060334348127 620845693445376 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_2_1_6_2 : certified 20647107559617 19401427920168 [31, 41] := branch (takeCase row_2_1_6_2_1 (capEnd (by decide)))

private lemma row_2_1_6 : certified 39030449073 35083956456 [23, 31, 41] := branch (takeCase row_2_1_6_1 (takeCase row_2_1_6_2 (capEnd (by decide))))

private lemma row_2_1_7_1_1 : certified 473088073213833 458056136540160 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_2_1_7_1 : certified 15260905587543 14314254266880 [31, 41] := branch (takeCase row_2_1_7_1_1 (capEnd (by decide)))

private lemma row_2_1_7_2_1 : certified 10881025683918159 10554376812779520 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_2_1_7_2 : certified 351000828513489 329824275399360 [31, 41] := branch (takeCase row_2_1_7_2_1 (capEnd (by decide)))

private lemma row_2_1_7 : certified 663517634241 596427261120 [23, 31, 41] := branch (takeCase row_2_1_7_1 (takeCase row_2_1_7_2 (capEnd (by decide))))

private lemma row_2_1_8_1_1 : certified 8042497244635161 7786954322233344 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_2_1_8_1 : certified 259435394988231 243342322569792 [31, 41] := branch (takeCase row_2_1_8_1_1 (capEnd (by decide)))

private lemma row_2_1_8 : certified 11279799782097 10139263440408 [23, 31, 41] := branch (takeCase row_2_1_8_1 (capEnd (by decide)))

private lemma row_2_1 : certified 1617 1368 [17, 23, 31, 41] := branch (takeCase row_2_1_1 (takeCase row_2_1_2 (takeCase row_2_1_3 (takeCase row_2_1_4 (takeCase row_2_1_5 (takeCase row_2_1_6 (takeCase row_2_1_7 (takeCase row_2_1_8 (capEnd (by decide))))))))))

private lemma row_2_2_1_1_1 : certified 215596227 209599488 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))))))

private lemma row_2_2_1_1_2 : certified 6683483037 6504134112 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))))

private lemma row_2_2_1_1_3 : certified 207187974147 201634707456 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_1_1_4 : certified 6422827198557 6250682481120 [41] := branch (takeCase (fun _ => quick 1617 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 1617 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_1_1_5 : certified 199107643155267 193771163464704 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide))))

private lemma row_2_2_1_1_6 : certified 6172336937813277 6006906073955808 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_2_2_1_1 : certified 6954717 6549984 [31, 41] := branch (takeCase row_2_2_1_1_1 (takeCase row_2_2_1_1_2 (takeCase row_2_2_1_1_3 (takeCase row_2_2_1_1_4 (takeCase row_2_2_1_1_5 (takeCase row_2_2_1_1_6 (capEnd (by decide))))))))

private lemma row_2_2_1_2_1 : certified 4958713221 4829521536 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide))))))

private lemma row_2_2_1_2_2 : certified 153720109851 149866090164 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide))))))

private lemma row_2_2_1_2_3 : certified 4765323405381 4645999717632 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_1_2_4 : certified 147725025566811 144026142169140 [41] := branch (takeCase (fun _ => quick 1617 (by decide)) (takeCase (fun _ => quick 1617 (by decide)) (capEnd (by decide))))

private lemma row_2_2_1_2_5 : certified 4579475792571141 4464810558165888 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_2_2_1_2 : certified 159958491 150922548 [31, 41] := branch (takeCase row_2_2_1_2_1 (takeCase row_2_2_1_2_2 (takeCase row_2_2_1_2_3 (takeCase row_2_2_1_2_4 (takeCase row_2_2_1_2_5 (capEnd (by decide)))))))

private lemma row_2_2_1_3_1 : certified 114050404083 111087728640 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))))

private lemma row_2_2_1_3_2 : certified 3535562526573 3447191079360 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_1_3_3 : certified 109602438323763 106866394951680 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_2_2_1_3_4 : certified 3397675588036653 3312861714993600 [41] := branch (takeCase (fun _ => quick 1617 (by decide)) (capEnd (by decide)))

private lemma row_2_2_1_3 : certified 3679045293 3471491520 [31, 41] := branch (takeCase row_2_2_1_3_1 (takeCase row_2_2_1_3_2 (takeCase row_2_2_1_3_3 (takeCase row_2_2_1_3_4 (capEnd (by decide))))))

private lemma row_2_2_1_4_1 : certified 2623159293909 2555026492032 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_1_4_2 : certified 81317938111179 79285665830868 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_2_2_1_4_3 : certified 2520856081446549 2457935485334784 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_2_2_1_4 : certified 84618041739 79844577876 [31, 41] := branch (takeCase row_2_2_1_4_1 (takeCase row_2_2_1_4_2 (takeCase row_2_2_1_4_3 (capEnd (by decide)))))

private lemma row_2_2_1_5_1 : certified 60332663759907 58765618050048 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide))))

private lemma row_2_2_1_5_2 : certified 1870312576557117 1823570585115552 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_2_2_1_5 : certified 1946214959997 1836425564064 [31, 41] := branch (takeCase row_2_2_1_5_1 (takeCase row_2_2_1_5_2 (capEnd (by decide))))

private lemma row_2_2_1_6_1 : certified 1387651266477861 1351609223884416 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_2_2_1_6 : certified 44762944079931 42237788246388 [31, 41] := branch (takeCase row_2_2_1_6_1 (capEnd (by decide)))

private lemma row_2_2_1 : certified 302379 272916 [23, 31, 41] := branch (takeCase row_2_2_1_1 (takeCase row_2_2_1_2 (takeCase row_2_2_1_3 (takeCase row_2_2_1_4 (takeCase row_2_2_1_5 (takeCase row_2_2_1_6 (capEnd (by decide))))))))

private lemma row_2_2_2_1_1 : certified 3665135859 3574835712 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))))))

private lemma row_2_2_2_1_2 : certified 113619211629 110931620688 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_2_2_2_1_3 : certified 3522195560499 3438991954944 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_2_1_4 : certified 109188062375469 106608862316880 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_2_2_1_5 : certified 3384829933639539 3304874843536896 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_2_1 : certified 118230189 111713616 [31, 41] := branch (takeCase row_2_2_2_1_1 (takeCase row_2_2_2_1_2 (takeCase row_2_2_2_1_3 (takeCase row_2_2_2_1_4 (takeCase row_2_2_2_1_5 (capEnd (by decide)))))))

private lemma row_2_2_2_2_1 : certified 84298124757 82370172864 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_2_2_2_2_2 : certified 2613241867467 2556049426686 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_2_2_3 : certified 81010497891477 79240106295168 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_2_2_2_4 : certified 2511325434635787 2456445869218110 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_2_2 : certified 2719294347 2574067902 [31, 41] := branch (takeCase row_2_2_2_2_1 (takeCase row_2_2_2_2_2 (takeCase row_2_2_2_2_3 (takeCase row_2_2_2_2_4 (capEnd (by decide))))))

private lemma row_2_2_2_3_1 : certified 1938856869411 1894662927360 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_2_3_2 : certified 60104562951741 58793758964640 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_2_2_3_3 : certified 1863241451503971 1822665736120320 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_2_3 : certified 62543769981 59208216480 [31, 41] := branch (takeCase row_2_2_2_3_1 (takeCase row_2_2_2_3_2 (takeCase row_2_2_2_3_3 (capEnd (by decide)))))

private lemma row_2_2_2_4_1 : certified 44593707996453 43577396280768 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_2_2_4_2 : certified 1382404947890043 1352261078337582 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_2_4 : certified 1438506709563 1361793633774 [31, 41] := branch (takeCase row_2_2_2_4_1 (takeCase row_2_2_2_4_2 (capEnd (by decide))))

private lemma row_2_2_2_5_1 : certified 1025655283918419 1002280263409152 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_2_5 : certified 33085654319949 31321258231536 [31, 41] := branch (takeCase row_2_2_2_5_1 (capEnd (by decide)))

private lemma row_2_2_2 : certified 5140443 4654734 [23, 31, 41] := branch (takeCase row_2_2_2_1 (takeCase row_2_2_2_2 (takeCase row_2_2_2_3 (takeCase row_2_2_2_4 (takeCase row_2_2_2_5 (capEnd (by decide)))))))

private lemma row_2_2_3_1_1 : certified 62307309603 60783851520 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))))

private lemma row_2_2_3_1_2 : certified 1931526597693 1886198892480 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_3_1_3 : certified 59877324528483 58474065162240 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_2_3_1_4 : certified 1856197060382973 1812697919524800 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_3_1 : certified 2009913213 1899495360 [31, 41] := branch (takeCase row_2_2_3_1_1 (takeCase row_2_2_3_1_2 (takeCase row_2_2_3_1_3 (takeCase row_2_2_3_1_4 (capEnd (by decide))))))

private lemma row_2_2_3_2_1 : certified 1433068120869 1400561245440 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_3_2_2 : certified 44425111746939 43461166147560 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_2_3_2_3 : certified 1377178464155109 1347339918113280 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_3_2 : certified 46228003899 43767538920 [31, 41] := branch (takeCase row_2_2_3_2_1 (takeCase row_2_2_3_2_2 (takeCase row_2_2_3_2_3 (capEnd (by decide)))))

private lemma row_2_2_3_3_1 : certified 32960566779987 32215441305600 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_2_3_3_2 : certified 1021777570179597 999685413014400 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_3_3 : certified 1063244089677 1006732540800 [31, 41] := branch (takeCase row_2_2_3_3_1 (takeCase row_2_2_3_3_2 (capEnd (by decide))))

private lemma row_2_2_3_4_1 : certified 758093035939701 740957682689280 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_3_4 : certified 24454614062571 23154927584040 [31, 41] := branch (takeCase row_2_2_3_4_1 (capEnd (by decide)))

private lemma row_2_2_3 : certified 87387531 79145640 [23, 31, 41] := branch (takeCase row_2_2_3_1 (takeCase row_2_2_3_2 (takeCase row_2_2_3_3 (takeCase row_2_2_3_4 (capEnd (by decide))))))

private lemma row_2_2_4_1_1 : certified 1059224263251 1033337120256 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_4_1_2 : certified 32835952160781 32065742512944 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_2_4_1_3 : certified 1017914516984211 994070309686272 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_4_1 : certified 34168524621 32291785008 [31, 41] := branch (takeCase row_2_2_4_1_1 (takeCase row_2_2_4_1_2 (takeCase row_2_2_4_1_3 (capEnd (by decide)))))

private lemma row_2_2_4_2_1 : certified 24362158054773 23809809479232 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_2_4_2_2 : certified 755226899697963 738848150402418 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_4_2 : certified 785876066283 744056546226 [31, 41] := branch (takeCase row_2_2_4_2_1 (takeCase row_2_2_4_2_2 (capEnd (by decide))))

private lemma row_2_2_4_3_1 : certified 560329635259779 547668673735680 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_4_3 : certified 18075149524509 17114646054240 [31, 41] := branch (takeCase row_2_2_4_3_1 (capEnd (by decide)))

private lemma row_2_2_4_4_1 : certified 12887581610974917 12596422551633984 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_4_4 : certified 415728439063707 393638204738562 [31, 41] := branch (takeCase row_2_2_4_4_1 (capEnd (by decide)))

private lemma row_2_2_4 : certified 1485588027 1345491042 [23, 31, 41] := branch (takeCase row_2_2_4_1 (takeCase row_2_2_4_2 (takeCase row_2_2_4_3 (takeCase row_2_2_4_4 (capEnd (by decide))))))

private lemma row_2_2_5_1_1 : certified 18006812475267 17566742688768 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide))))

private lemma row_2_2_5_1_2 : certified 558211186733277 545117984060832 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_5_1 : certified 580864918557 548960709024 [31, 41] := branch (takeCase row_2_2_5_1_1 (takeCase row_2_2_5_1_2 (capEnd (by decide))))

private lemma row_2_2_5_2_1 : certified 414156686931141 404767029453696 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_5_2_2 : certified 12838857294865371 12560426882735004 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_5_2 : certified 13359893126811 12648969670428 [31, 41] := branch (takeCase row_2_2_5_2_1 (takeCase row_2_2_5_2_2 (capEnd (by decide))))

private lemma row_2_2_5_3_1 : certified 9525603799416243 9310373625047040 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_5_3 : certified 307277541916653 290949175782720 [31, 41] := branch (takeCase row_2_2_5_3_1 (capEnd (by decide)))

private lemma row_2_2_5 : certified 25254996459 22873362876 [23, 31, 41] := branch (takeCase row_2_2_5_1 (takeCase row_2_2_5_2 (takeCase row_2_2_5_3 (capEnd (by decide)))))

private lemma row_2_2_6_1_1 : certified 306115812079539 298634637353472 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_2_2_6_1_2 : certified 9489590174465709 9267006090374928 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_6_1 : certified 9874703615469 9332332417296 [31, 41] := branch (takeCase row_2_2_6_1_1 (takeCase row_2_2_6_1_2 (capEnd (by decide))))

private lemma row_2_2_6_2_1 : certified 7040663677829397 6881039769019584 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_6_2 : certified 227118183155787 215032492781862 [31, 41] := branch (takeCase row_2_2_6_2_1 (capEnd (by decide)))

private lemma row_2_2_6 : certified 429334939803 388847184054 [23, 31, 41] := branch (takeCase row_2_2_6_1 (takeCase row_2_2_6_2 (capEnd (by decide))))

private lemma row_2_2_7_1_1 : certified 5203968805352163 5076788846653440 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_2_2_7_1 : certified 167869961462973 158649651457920 [31, 41] := branch (takeCase row_2_2_7_1_1 (capEnd (by decide)))

private lemma row_2_2_7 : certified 7298693976651 6610402144080 [23, 31, 41] := branch (takeCase row_2_2_7_1 (capEnd (by decide)))

private lemma row_2_2 : certified 17787 15162 [17, 23, 31, 41] := branch (takeCase row_2_2_1 (takeCase row_2_2_2 (takeCase row_2_2_3 (takeCase row_2_2_4 (takeCase row_2_2_5 (takeCase row_2_2_6 (takeCase row_2_2_7 (capEnd (by decide)))))))))

private lemma row_2_3_1_1_1 : certified 2371558497 2307170304 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 1303192365107 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 999385931885699 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))))

private lemma row_2_3_1_1_2 : certified 73518313407 71594378496 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 37371494245229 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 66917861816010269 (by decide)) (capEnd (by decide))))))

private lemma row_2_3_1_1_3 : certified 2279067715617 2219497832448 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 1147545485539571 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))

private lemma row_2_3_1_1_4 : certified 70651099184127 68804504904960 [41] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide))))

private lemma row_2_3_1_1_5 : certified 2190184074707937 2132939724152832 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_2_3_1_1 : certified 76501887 72099072 [31, 41] := branch (takeCase row_2_3_1_1_1 (takeCase row_2_3_1_1_2 (takeCase row_2_3_1_1_3 (takeCase row_2_3_1_1_4 (takeCase row_2_3_1_1_5 (capEnd (by decide)))))))

private lemma row_2_3_1_2_1 : certified 54545845431 53161049088 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))))

private lemma row_2_3_1_2_2 : certified 1690921208361 1649653804512 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))))

private lemma row_2_3_1_2_3 : certified 52418557459191 51140929222656 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_3_1_2_4 : certified 1624975281234921 1585370467185120 [41] := branch (takeCase (fun _ => quick 1617 (by decide)) (capEnd (by decide)))

private lemma row_2_3_1_2 : certified 1759543401 1661282784 [31, 41] := branch (takeCase row_2_3_1_2_1 (takeCase row_2_3_1_2_2 (takeCase row_2_3_1_2_3 (takeCase row_2_3_1_2_4 (capEnd (by decide))))))

private lemma row_2_3_1_3_1 : certified 1254554444913 1222800261120 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 513361360429571 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))

private lemma row_2_3_1_3_2 : certified 38891187792303 37945020602880 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_3_1_3_3 : certified 1205626821561393 1176333851197440 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_2_3_1_3 : certified 40469498223 38212508160 [31, 41] := branch (takeCase row_2_3_1_3_1 (takeCase row_2_3_1_3_2 (takeCase row_2_3_1_3_3 (capEnd (by decide)))))

private lemma row_2_3_1_4_1 : certified 28854752232999 28124502137856 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 1618965639179509 (by decide)) (capEnd (by decide))))

private lemma row_2_3_1_4_2 : certified 894497319222969 872738456965344 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_2_3_1_4 : certified 930798459129 878890691808 [31, 41] := branch (takeCase row_2_3_1_4_1 (takeCase row_2_3_1_4_2 (capEnd (by decide))))

private lemma row_2_3_1_5_1 : certified 663659301358977 646863645302784 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_2_3_1_5 : certified 21408364559967 20214488915712 [31, 41] := branch (takeCase row_2_3_1_5_1 (capEnd (by decide)))

private lemma row_2_3_1 : certified 3326169 3004128 [23, 31, 41] := branch (takeCase row_2_3_1_1 (takeCase row_2_3_1_2 (takeCase row_2_3_1_3 (takeCase row_2_3_1_4 (takeCase row_2_3_1_5 (capEnd (by decide)))))))

private lemma row_2_3_2_1_1 : certified 40316494449 39350071296 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_2_3_2_1_2 : certified 1249811327919 1221081899904 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_3_2_1_3 : certified 38744151165489 37854768586752 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_3_2_1_4 : certified 1201068686130159 1173499055879040 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_2_1 : certified 1300532079 1229689728 [31, 41] := branch (takeCase row_2_3_2_1_1 (takeCase row_2_3_2_1_2 (takeCase row_2_3_2_1_3 (takeCase row_2_3_2_1_4 (capEnd (by decide))))))

private lemma row_2_3_2_2_1 : certified 927279372327 906691226112 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_3_2_2_2 : certified 28745660542137 28135762110288 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_3_2_2_3 : certified 891115476806247 872236959519744 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_2_2 : certified 29912237817 28334100816 [31, 41] := branch (takeCase row_2_3_2_2_1 (takeCase row_2_3_2_2_2 (takeCase row_2_3_2_2_3 (capEnd (by decide)))))

private lemma row_2_3_2_3_1 : certified 21327425563521 20855537786880 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_3_2_3_2 : certified 661150192469151 647173406949120 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_2_3 : certified 687981469791 651735555840 [31, 41] := branch (takeCase row_2_3_2_3_1 (takeCase row_2_3_2_3_2 (capEnd (by decide))))

private lemma row_2_3_2_4_1 : certified 490530787960983 479679008684544 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_2_4 : certified 15823573805193 14989969021392 [31, 41] := branch (takeCase row_2_3_2_4_1 (capEnd (by decide)))

private lemma row_2_3_2_5_1 : certified 11282208123102609 11032618839330816 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_2_5 : certified 363942197519439 344769338729088 [31, 41] := branch (takeCase row_2_3_2_5_1 (capEnd (by decide)))

private lemma row_2_3_2 : certified 56544873 51237072 [23, 31, 41] := branch (takeCase row_2_3_2_1 (takeCase row_2_3_2_2 (takeCase row_2_3_2_3 (takeCase row_2_3_2_4 (takeCase row_2_3_2_5 (capEnd (by decide)))))))

private lemma row_2_3_3_1_1 : certified 685380405633 669079388160 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_3_3_1_2 : certified 21246792574623 20762369763840 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_3_3_1_3 : certified 658650569813313 643654371409920 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_3_1 : certified 22109045343 20908730880 [31, 41] := branch (takeCase row_2_3_3_1_1 (takeCase row_2_3_3_1_2 (takeCase row_2_3_3_1_3 (capEnd (by decide)))))

private lemma row_2_3_3_2_1 : certified 15763749329559 15416704235520 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_3_3_2_2 : certified 488676229216329 478399603308480 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_3_2 : certified 508508042889 481772007360 [31, 41] := branch (takeCase row_2_3_3_2_1 (takeCase row_2_3_3_2_2 (capEnd (by decide))))

private lemma row_2_3_3_3_1 : certified 362566234579857 354612075724800 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_3_3_2 : certified 11239553271975567 11004055974835200 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_3_3 : certified 11695684986447 11081627366400 [31, 41] := branch (takeCase row_2_3_3_3_1 (takeCase row_2_3_3_3_2 (capEnd (by decide))))

private lemma row_2_3_3_4_1 : certified 8339023395336711 8156105619978240 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_3_4 : certified 269000754688281 254878300624320 [31, 41] := branch (takeCase row_2_3_3_4_1 (capEnd (by decide)))

private lemma row_2_3_3 : certified 961262841 871197120 [23, 31, 41] := branch (takeCase row_2_3_3_1 (takeCase row_2_3_3_2 (takeCase row_2_3_3_3 (takeCase row_2_3_3_4 (capEnd (by decide))))))

private lemma row_2_3_4_1_1 : certified 11651466895761 11374477774848 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_3_4_1_2 : certified 361195473768591 352964263450752 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_4_1_3 : certified 11197059686826321 10942247619403776 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_4_1 : certified 375853770831 355452430464 [31, 41] := branch (takeCase row_2_3_4_1_1 (takeCase row_2_3_4_1_2 (takeCase row_2_3_4_1_3 (capEnd (by decide)))))

private lemma row_2_3_4_2_1 : certified 267983738602503 262086925395456 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_3_4_2_2 : certified 8307495896677593 8132884903677744 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_4_2 : certified 8644636729113 8190216418608 [31, 41] := branch (takeCase row_2_3_4_2_1 (takeCase row_2_3_4_2_2 (capEnd (by decide))))

private lemma row_2_3_4_3_1 : certified 6163625987857569 6028473220669440 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_4_3 : certified 198826644769599 188389788145920 [31, 41] := branch (takeCase row_2_3_4_3_1 (capEnd (by decide)))

private lemma row_2_3_4 : certified 16341468297 14810517936 [23, 31, 41] := branch (takeCase row_2_3_4_1 (takeCase row_2_3_4_2 (takeCase row_2_3_4_3 (capEnd (by decide)))))

private lemma row_2_3_5_1_1 : certified 198074937227937 193366250348544 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_3_5_1_2 : certified 6140323054066047 6000396456128256 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_5_1 : certified 6389514104127 6042695323392 [31, 41] := branch (takeCase row_2_3_5_1_1 (takeCase row_2_3_5_1_2 (capEnd (by decide))))

private lemma row_2_3_5_2_1 : certified 4555723556242551 4455480685114368 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_5_2 : certified 146958824394921 139233771409824 [31, 41] := branch (takeCase row_2_3_5_2_1 (capEnd (by decide)))

private lemma row_2_3_5 : certified 277804961049 251778971808 [23, 31, 41] := branch (takeCase row_2_3_5_1 (takeCase row_2_3_5_2 (capEnd (by decide))))

private lemma row_2_3_6_1_1 : certified 3367273932874929 3287226384101376 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_6_1 : certified 108621739770159 102725824503168 [31, 41] := branch (takeCase row_2_3_6_1_1 (capEnd (by decide)))

private lemma row_2_3_6 : certified 4722684337833 4280242687632 [23, 31, 41] := branch (takeCase row_2_3_6_1 (capEnd (by decide)))

private lemma row_2_3 : certified 195657 166896 [17, 23, 31, 41] := branch (takeCase row_2_3_1 (takeCase row_2_3_2 (takeCase row_2_3_3 (takeCase row_2_3_4 (takeCase row_2_3_5 (takeCase row_2_3_6 (capEnd (by decide))))))))

private lemma row_2_4_1_1_1 : certified 26087143467 25380449280 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 3368813576569 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 13934023553496169 (by decide)) (capEnd (by decide))))))

private lemma row_2_4_1_1_2 : certified 808701447477 787587066720 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 208915998520999 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))

private lemma row_2_4_1_1_3 : certified 25069744871787 24415992207360 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 12140340507878329 (by decide)) (capEnd (by decide))))

private lemma row_2_4_1_1_4 : certified 777162091025397 756896551567200 [41] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_2_4_1_1 : certified 841520757 793139040 [31, 41] := branch (takeCase row_2_4_1_1_1 (takeCase row_2_4_1_1_2 (takeCase row_2_4_1_1_3 (takeCase row_2_4_1_1_4 (capEnd (by decide))))))

private lemma row_2_4_1_2_1 : certified 600004299741 584807852160 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))))

private lemma row_2_4_1_2_2 : certified 18600133291971 18147318662340 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_4_1_2_3 : certified 576604132051101 562585153777920 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_2_4_1_2 : certified 19354977411 18275245380 [31, 41] := branch (takeCase row_2_4_1_2_1 (takeCase row_2_4_1_2_2 (takeCase row_2_4_1_2_3 (capEnd (by decide)))))

private lemma row_2_4_1_3_1 : certified 13800098894043 13451638118400 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 3573233013905641 (by decide)) (capEnd (by decide))))

private lemma row_2_4_1_3_2 : certified 427803065715333 417421145361600 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_2_4_1_3 : certified 445164480453 420363691200 [31, 41] := branch (takeCase row_2_4_1_3_1 (takeCase row_2_4_1_3_2 (capEnd (by decide))))

private lemma row_2_4_1_4_1 : certified 317402274562989 309388734241920 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 16403330126690687 (by decide)) (capEnd (by decide))))

private lemma row_2_4_1_4_2 : certified 9839470511452659 9600719159444580 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_2_4_1_4 : certified 10238783050419 9668397945060 [31, 41] := branch (takeCase row_2_4_1_4_1 (takeCase row_2_4_1_4_2 (capEnd (by decide))))

private lemma row_2_4_1_5_1 : certified 7300252314948747 7115941945082880 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_2_4_1_5 : certified 235492010159637 222373185783840 [31, 41] := branch (takeCase row_2_4_1_5_1 (capEnd (by decide)))

private lemma row_2_4_1 : certified 36587859 33047460 [23, 31, 41] := branch (takeCase row_2_4_1_1 (takeCase row_2_4_1_2 (takeCase row_2_4_1_3 (takeCase row_2_4_1_4 (takeCase row_2_4_1_5 (capEnd (by decide)))))))

private lemma row_2_4_2_1_1 : certified 443481438939 432877662720 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_4_2_1_2 : certified 13747924607109 13432734971280 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_4_2_1_3 : certified 426185662820379 416428311536640 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_4_2_1 : certified 14305852869 13527426960 [31, 41] := branch (takeCase row_2_4_2_1_1 (takeCase row_2_4_2_1_2 (takeCase row_2_4_2_1_3 (capEnd (by decide)))))

private lemma row_2_4_2_2_1 : certified 10200073095597 9974222811840 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_4_2_2_2 : certified 316202265963507 309512601629910 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_4_2_2_3 : certified 9802270244868717 9595202344990080 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_4_2_2 : certified 329034615987 311694462870 [31, 41] := branch (takeCase row_2_4_2_2_1 (takeCase row_2_4_2_2_2 (takeCase row_2_4_2_2_3 (capEnd (by decide)))))

private lemma row_2_4_2_3_1 : certified 234601681198731 229425161241600 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_4_2_3_2 : certified 7272652117160661 7119349534778400 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_4_2_3 : certified 7567796167701 7169536288800 [31, 41] := branch (takeCase row_2_4_2_3_1 (takeCase row_2_4_2_3_2 (capEnd (by decide))))

private lemma row_2_4_2_4_1 : certified 5395838667570813 5276796745126080 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_4_2_4 : certified 174059311857123 164899898285190 [31, 41] := branch (takeCase row_2_4_2_4_1 (capEnd (by decide)))

private lemma row_2_4_2 : certified 621993603 563642790 [23, 31, 41] := branch (takeCase row_2_4_2_1 (takeCase row_2_4_2_2 (takeCase row_2_4_2_3 (takeCase row_2_4_2_4 (capEnd (by decide))))))

private lemma row_2_4_3_1_1 : certified 7539184461963 7360330291200 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_4_3_1_2 : certified 233714718320853 228400249348800 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_4_3_1_3 : certified 7245156267946443 7080637740134400 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_4_3_1 : certified 243199498773 230010321600 [31, 41] := branch (takeCase row_2_4_3_1_1 (takeCase row_2_4_3_1_2 (takeCase row_2_4_3_1_3 (capEnd (by decide)))))

private lemma row_2_4_3_2_1 : certified 173401242625149 169594277126400 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_4_3_2_2 : certified 5375438521379619 5262722412078600 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_4_3_2 : certified 5593588471779 5299821160200 [31, 41] := branch (takeCase row_2_4_3_2_1 (takeCase row_2_4_3_2_2 (capEnd (by decide))))

private lemma row_2_4_3_3_1 : certified 3988228580378427 3900975054336000 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_4_3_3 : certified 128652534850917 121905470448000 [31, 41] := branch (takeCase row_2_4_3_3_1 (capEnd (by decide)))

private lemma row_2_4_3 : certified 10573891251 9583763400 [23, 31, 41] := branch (takeCase row_2_4_3_1 (takeCase row_2_4_3_2 (takeCase row_2_4_3_3 (capEnd (by decide)))))

private lemma row_2_4_4_1_1 : certified 128166135853371 125127024975360 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_4_4_1_2 : certified 3973150211454501 3882847993766640 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_4_4_1 : certified 4134391479141 3910219530480 [31, 41] := branch (takeCase row_2_4_4_1_1 (takeCase row_2_4_4_1_2 (capEnd (by decide))))

private lemma row_2_4_4_2_1 : certified 2947821124627533 2883135200473920 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_4_4_2 : certified 95091004020243 90097975014810 [31, 41] := branch (takeCase row_2_4_4_2_1 (capEnd (by decide)))

private lemma row_2_4_4 : certified 179756151267 162925813770 [23, 31, 41] := branch (takeCase row_2_4_4_1 (takeCase row_2_4_4_2 (capEnd (by decide))))

private lemma row_2_4_5_1_1 : certified 2178824309507307 2127160834606080 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_4_5_1 : certified 70284655145397 66473776081440 [31, 41] := branch (takeCase row_2_4_5_1_1 (capEnd (by decide)))

private lemma row_2_4_5 : certified 3055854571539 2769740670060 [23, 31, 41] := branch (takeCase row_2_4_5_1 (capEnd (by decide)))

private lemma row_2_4 : certified 2152227 1835970 [17, 23, 31, 41] := branch (takeCase row_2_4_1 (takeCase row_2_4_2 (takeCase row_2_4_3 (takeCase row_2_4_4 (takeCase row_2_4_5 (capEnd (by decide)))))))

private lemma row_2_5_1_1_1 : certified 286958578137 279186518016 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))))

private lemma row_2_5_1_1_2 : certified 8895715922247 8663506637184 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_2_5_1_1_3 : certified 275767193589657 268577430331392 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_2_5_1_1_4 : certified 8548783001279367 8325909064851840 [41] := branch (takeCase (fun _ => quick 1617 (by decide)) (capEnd (by decide)))

private lemma row_2_5_1_1 : certified 9256728327 8724578688 [31, 41] := branch (takeCase row_2_5_1_1_1 (takeCase row_2_5_1_1_2 (takeCase row_2_5_1_1_3 (takeCase row_2_5_1_1_4 (capEnd (by decide))))))

private lemma row_2_5_1_2_1 : certified 6600047297151 6432922685952 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))))

private lemma row_2_5_1_2_2 : certified 204601466211681 199621632098448 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_5_1_2_3 : certified 6342645452562111 6188471623885824 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_2_5_1_2 : certified 212904751521 201028833936 [31, 41] := branch (takeCase row_2_5_1_2_1 (takeCase row_2_5_1_2_2 (takeCase row_2_5_1_2_3 (capEnd (by decide)))))

private lemma row_2_5_1_3_1 : certified 151801087834473 147968854548480 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_2_5_1_3_2 : certified 4705833722868663 4591658517707520 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_2_5_1_3 : certified 4896809284983 4624026704640 [31, 41] := branch (takeCase row_2_5_1_3_1 (takeCase row_2_5_1_3_2 (capEnd (by decide))))

private lemma row_2_5_1_4_1 : certified 3491425020192879 3403295287386624 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_2_5_1_4 : certified 112626613554609 106352977730832 [31, 41] := branch (takeCase row_2_5_1_4_1 (capEnd (by decide)))

private lemma row_2_5_1 : certified 402466449 363524112 [23, 31, 41] := branch (takeCase row_2_5_1_1 (takeCase row_2_5_1_2 (takeCase row_2_5_1_3 (takeCase row_2_5_1_4 (capEnd (by decide))))))

private lemma row_2_5_2_1_1 : certified 4878295828329 4761681168384 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_5_2_1_2 : certified 151227170678199 147760918756416 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_5_2_1_3 : certified 4688042291024169 4580737283985408 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_5_2_1 : certified 157364381559 148802536512 [31, 41] := branch (takeCase row_2_5_2_1_1 (takeCase row_2_5_2_1_2 (takeCase row_2_5_2_1_3 (capEnd (by decide)))))

private lemma row_2_5_2_2_1 : certified 112200804051567 109717070254848 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_5_2_2_2 : certified 3478224925598577 3404657836345752 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_5_2_2 : certified 3619380775857 3428658445464 [31, 41] := branch (takeCase row_2_5_2_2_1 (takeCase row_2_5_2_2_2 (capEnd (by decide))))

private lemma row_2_5_2_3_1 : certified 2580618493186041 2523691019243520 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_5_2_3 : certified 83245757844711 78865344351360 [31, 41] := branch (takeCase row_2_5_2_3_1 (capEnd (by decide)))

private lemma row_2_5_2 : certified 6841929633 6200105688 [23, 31, 41] := branch (takeCase row_2_5_2_1 (takeCase row_2_5_2_2 (takeCase row_2_5_2_3 (capEnd (by decide)))))

private lemma row_2_5_3_1_1 : certified 82931029081593 80964090224640 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_5_3_1_2 : certified 2570861901529383 2512416924783360 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_5_3_1 : certified 2675194486503 2530127819520 [31, 41] := branch (takeCase row_2_5_3_1_1 (takeCase row_2_5_3_1_2 (capEnd (by decide))))

private lemma row_2_5_3_2_1 : certified 1907413668876639 1865547578926080 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_5_3_2 : certified 61529473189569 58298361841440 [31, 41] := branch (takeCase row_2_5_3_2_1 (capEnd (by decide)))

private lemma row_2_5_3 : certified 116312803761 105421992480 [23, 31, 41] := branch (takeCase row_2_5_3_1 (takeCase row_2_5_3_2 (capEnd (by decide))))

private lemma row_2_5_4_1_1 : certified 1409827494387081 1376405044180992 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_5_4_1 : certified 45478306270551 43012657630656 [31, 41] := branch (takeCase row_2_5_4_1_1 (capEnd (by decide)))

private lemma row_2_5_4 : certified 1977317663937 1792194067944 [23, 31, 41] := branch (takeCase row_2_5_4_1 (capEnd (by decide)))

private lemma row_2_5 : certified 23674497 20195784 [17, 23, 31, 41] := branch (takeCase row_2_5_1 (takeCase row_2_5_2 (takeCase row_2_5_3 (takeCase row_2_5_4 (capEnd (by decide))))))

private lemma row_2_6_1_1_1 : certified 3156544359507 3071053274112 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 1365383018673409 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))

private lemma row_2_6_1_1_2 : certified 97852875144717 95298621912288 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 33129673819290847 (by decide)) (capEnd (by decide))))

private lemma row_2_6_1_1_3 : certified 3033439129486227 2954353249695744 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_2_6_1_1 : certified 101824011597 95970414816 [31, 41] := branch (takeCase row_2_6_1_1_1 (takeCase row_2_6_1_1_2 (takeCase row_2_6_1_1_3 (capEnd (by decide)))))

private lemma row_2_6_1_2_1 : certified 72600520268661 70762185857664 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_2_6_1_2_2 : certified 2250616128328491 2195839079895636 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_2_6_1_2 : certified 2341952266731 2211318308052 [31, 41] := branch (takeCase row_2_6_1_2_1 (takeCase row_2_6_1_2_2 (capEnd (by decide))))

private lemma row_2_6_1_3_1 : certified 1669811966179203 1627658235279360 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_2_6_1_3 : certified 53864902134813 50864319852480 [31, 41] := branch (takeCase row_2_6_1_3_1 (capEnd (by decide)))

private lemma row_2_6_1 : certified 4427130939 3998767284 [23, 31, 41] := branch (takeCase row_2_6_1_1 (takeCase row_2_6_1_2 (takeCase row_2_6_1_3 (capEnd (by decide)))))

private lemma row_2_6_2_1_1 : certified 53661254111619 52378519730688 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_6_2_1_2 : certified 1663498877460189 1625370940392912 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_6_2_1 : certified 1731008197149 1636828741584 [31, 41] := branch (takeCase row_2_6_2_1_1 (takeCase row_2_6_2_1_2 (capEnd (by decide))))

private lemma row_2_6_2_2_1 : certified 1234208844567237 1206888392127936 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_6_2_2 : certified 39813188534427 37715262253998 [31, 41] := branch (takeCase row_2_6_2_2_1 (capEnd (by decide)))

private lemma row_2_6_2 : certified 75261225963 68201197566 [23, 31, 41] := branch (takeCase row_2_6_2_1 (takeCase row_2_6_2_2 (capEnd (by decide))))

private lemma row_2_6_3_1_1 : certified 912241319897523 890605449492480 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_6_3_1 : certified 29427139351533 27831420296640 [31, 41] := branch (takeCase row_2_6_3_1_1 (capEnd (by decide)))

private lemma row_2_6_3 : certified 1279440841371 1159642512360 [23, 31, 41] := branch (takeCase row_2_6_3_1 (capEnd (by decide)))

private lemma row_2_6 : certified 260419467 222153738 [17, 23, 31, 41] := branch (takeCase row_2_6_1 (takeCase row_2_6_2 (takeCase row_2_6_3 (capEnd (by decide)))))

private lemma row_2_7_1_1_1 : certified 34721987954577 33781587591168 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 8477066490642083 (by decide)) (capEnd (by decide))))

private lemma row_2_7_1_1_2 : certified 1076381626591887 1048284889938432 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_2_7_1_1 : certified 1120064127567 1055674612224 [31, 41] := branch (takeCase row_2_7_1_1_1 (takeCase row_2_7_1_1_2 (capEnd (by decide))))

private lemma row_2_7_1_2_1 : certified 798605722955271 778384080746496 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_2_7_1_2 : certified 25761474934041 24324502523328 [31, 41] := branch (takeCase row_2_7_1_2_1 (capEnd (by decide)))

private lemma row_2_7_1 : certified 48698440329 43986442176 [23, 31, 41] := branch (takeCase row_2_7_1_1 (takeCase row_2_7_1_2 (capEnd (by decide))))

private lemma row_2_7_2_1_1 : certified 590273795227809 576163743916032 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_2_7_2_1 : certified 19041090168639 18005116997376 [31, 41] := branch (takeCase row_2_7_2_1_1 (capEnd (by decide)))

private lemma row_2_7_2 : certified 827873485593 750213208224 [23, 31, 41] := branch (takeCase row_2_7_2_1 (capEnd (by decide)))

private lemma row_2_7_3_1_1 : certified 10034654518872753 9796660401438720 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_7_3_1 : certified 323698532866863 306145637544960 [31, 41] := branch (takeCase row_2_7_3_1_1 (capEnd (by decide)))

private lemma row_2_7_3 : certified 14073849255081 12756068231040 [23, 31, 41] := branch (takeCase row_2_7_3_1 (capEnd (by decide)))

private lemma row_2_7 : certified 2864614137 2443691232 [17, 23, 31, 41] := branch (takeCase row_2_7_1 (takeCase row_2_7_2 (takeCase row_2_7_3 (capEnd (by decide)))))

private lemma row_2_8_1_1_1 : certified 381941867500347 371597465078784 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_2_8_1_1_2 : certified 11840197892510757 11531133838226016 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_2_8_1_1 : certified 12320705403237 11612420783712 [31, 41] := branch (takeCase row_2_8_1_1_1 (takeCase row_2_8_1_1_2 (capEnd (by decide))))

private lemma row_2_8_1_2_1 : certified 8784662952507981 8562224924523648 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_2_8_1_2 : certified 283376224274451 267569528891364 [31, 41] := branch (takeCase row_2_8_1_2_1 (capEnd (by decide)))

private lemma row_2_8_1 : certified 535682843619 483850865988 [23, 31, 41] := branch (takeCase row_2_8_1_1 (takeCase row_2_8_1_2 (capEnd (by decide))))

private lemma row_2_8_2_1_1 : certified 6493011747505899 6337801209954816 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_2_8_2_1 : certified 209451991855029 198056287811088 [31, 41] := branch (takeCase row_2_8_2_1_1 (capEnd (by decide)))

private lemma row_2_8_2 : certified 9106608341523 8252345325462 [23, 31, 41] := branch (takeCase row_2_8_2_1 (capEnd (by decide)))

private lemma row_2_8 : certified 31510755507 26880603666 [17, 23, 31, 41] := branch (takeCase row_2_8_1 (takeCase row_2_8_2 (capEnd (by decide))))

private lemma row_2_9_1_1_1 : certified 4201360542503817 4087572117442560 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_2_9_1_1 : certified 135527759435607 127736628670080 [31, 41] := branch (takeCase row_2_9_1_1_1 (capEnd (by decide)))

private lemma row_2_9_1 : certified 5892511279809 5322359527920 [23, 31, 41] := branch (takeCase row_2_9_1_1 (capEnd (by decide)))

private lemma row_2_9 : certified 346618310577 295686640440 [17, 23, 31, 41] := branch (takeCase row_2_9_1 (capEnd (by decide)))

private lemma row_2 : certified 147 114 [11, 17, 23, 31, 41] := branch (takeCase row_2_1 (takeCase row_2_2 (takeCase row_2_3 (takeCase row_2_4 (takeCase row_2_5 (takeCase row_2_6 (takeCase row_2_7 (takeCase row_2_8 (takeCase row_2_9 (capEnd (by decide)))))))))))

private lemma row_3_1_1_1_1 : certified 137197599 132710400 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 35774722637 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 106721551623677 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))))

private lemma row_3_1_1_1_2 : certified 4253125569 4118169600 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 1661244203027 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 3463923513517667 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))))

private lemma row_3_1_1_1_3 : certified 131846892639 127667404800 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 368764395917 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 75794905267568957 (by decide)) (capEnd (by decide))))))

private lemma row_3_1_1_1_4 : certified 4087253671809 3957693696000 [41] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_1_1_5 : certified 126704863826079 122688508723200 [41] := branch (takeCase (fun _ => quick 1029 (by decide)) (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide))))

private lemma row_3_1_1_1_6 : certified 3927850778608449 3803343774566400 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_3_1_1_1 : certified 4425729 4147200 [31, 41] := branch (takeCase row_3_1_1_1_1 (takeCase row_3_1_1_1_2 (takeCase row_3_1_1_1_3 (takeCase row_3_1_1_1_4 (takeCase row_3_1_1_1_5 (takeCase row_3_1_1_1_6 (capEnd (by decide))))))))

private lemma row_3_1_1_2_1 : certified 3155544777 3057868800 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))))))

private lemma row_3_1_1_2_2 : certified 97821888087 94889491200 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))))

private lemma row_3_1_1_2_3 : certified 3032478530697 2941669785600 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_1_2_4 : certified 94006834451607 91191858912000 [41] := branch (takeCase (fun _ => quick 1617 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide))))

private lemma row_3_1_1_2_5 : certified 2914211867999817 2826947721830400 [41] := branch (takeCase (fun _ => quick 1029 (by decide)) (capEnd (by decide)))

private lemma row_3_1_1_2 : certified 101791767 95558400 [31, 41] := branch (takeCase row_3_1_1_2_1 (takeCase row_3_1_1_2_2 (takeCase row_3_1_1_2_3 (takeCase row_3_1_1_2_4 (takeCase row_3_1_1_2_5 (capEnd (by decide)))))))

private lemma row_3_1_1_3_1 : certified 72577529871 70336512000 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 14496421245053 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 66860572169255213 (by decide)) (capEnd (by decide))))))

private lemma row_3_1_1_3_2 : certified 2249903426001 2182629888000 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 608615686024163 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_1_3_3 : certified 69747006206031 67663724544000 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 20979850235734973 (by decide)) (capEnd (by decide))))

private lemma row_3_1_1_3_4 : certified 2162157192386961 2097577658880000 [41] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_3_1_1_3 : certified 2341210641 2198016000 [31, 41] := branch (takeCase row_3_1_1_3_1 (takeCase row_3_1_1_3_2 (takeCase row_3_1_1_3_3 (takeCase row_3_1_1_3_4 (capEnd (by decide))))))

private lemma row_3_1_1_4_1 : certified 1669283187033 1617745305600 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 778868579024011 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_1_4_2 : certified 51747778798023 50200659014400 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 18777153727471381 (by decide)) (capEnd (by decide))))

private lemma row_3_1_1_4_3 : certified 1604181142738713 1556270983987200 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_3_1_1_4 : certified 53847844743 50554540800 [31, 41] := branch (takeCase row_3_1_1_4_1 (takeCase row_3_1_1_4_2 (takeCase row_3_1_1_4_3 (capEnd (by decide)))))

private lemma row_3_1_1_5_1 : certified 38393513301759 37208147558400 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_3_1_1_5_2 : certified 1190198912354529 1154615328921600 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_3_1_1_5 : certified 1238500429089 1162754611200 [31, 41] := branch (takeCase row_3_1_1_5_1 (takeCase row_3_1_1_5_2 (capEnd (by decide))))

private lemma row_3_1_1_6_1 : certified 883050805940457 855787399372800 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_3_1_1_6 : certified 28485509869047 26743356230400 [31, 41] := branch (takeCase row_3_1_1_6_1 (capEnd (by decide)))

private lemma row_3_1_1 : certified 192423 172800 [23, 31, 41] := branch (takeCase row_3_1_1_1 (takeCase row_3_1_1_2 (takeCase row_3_1_1_3 (takeCase row_3_1_1_4 (takeCase row_3_1_1_5 (takeCase row_3_1_1_6 (capEnd (by decide))))))))

private lemma row_3_1_2_1_1 : certified 2332359183 2263449600 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 412596456061 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 453468494983981 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))))

private lemma row_3_1_2_1_2 : certified 72303134673 70237670400 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 36062704719331 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 47564488081350451 (by decide)) (capEnd (by decide))))))

private lemma row_3_1_2_1_3 : certified 2241397174863 2177438515200 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 591882495968701 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_2_1_4 : certified 69483312420753 67500664704000 [41] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide))))

private lemma row_3_1_2_1_5 : certified 2153982685043343 2092520676556800 [41] := branch (takeCase (fun _ => quick 1029 (by decide)) (capEnd (by decide)))

private lemma row_3_1_2_1 : certified 75237393 70732800 [31, 41] := branch (takeCase row_3_1_2_1_1 (takeCase row_3_1_2_1_2 (takeCase row_3_1_2_1_3 (takeCase row_3_1_2_1_4 (takeCase row_3_1_2_1_5 (capEnd (by decide)))))))

private lemma row_3_1_2_2_1 : certified 53644261209 52153651200 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))))

private lemma row_3_1_2_2_2 : certified 1662972097479 1618392988800 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_2_2_3 : certified 51552135021849 50171812454400 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_3_1_2_2_4 : certified 1598116185677319 1555327815888000 [41] := branch (takeCase (fun _ => quick 1617 (by decide)) (capEnd (by decide)))

private lemma row_3_1_2_2 : certified 1730460039 1629801600 [31, 41] := branch (takeCase row_3_1_2_2_1 (takeCase row_3_1_2_2_2 (takeCase row_3_1_2_2_3 (takeCase row_3_1_2_2_4 (capEnd (by decide))))))

private lemma row_3_1_2_3_1 : certified 1233818007807 1199628288000 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 88246689633709 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_2_3_2 : certified 38248358242017 37225965312000 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 2026744550543539 (by decide)) (capEnd (by decide))))

private lemma row_3_1_2_3_3 : certified 1185699105502527 1154042413056000 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_3_1_2_3 : certified 39800580897 37488384000 [31, 41] := branch (takeCase row_3_1_2_3_1 (takeCase row_3_1_2_3_2 (takeCase row_3_1_2_3_3 (capEnd (by decide)))))

private lemma row_3_1_2_4_1 : certified 28377814179561 27591544934400 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 12616331233201883 (by decide)) (capEnd (by decide))))

private lemma row_3_1_2_4_2 : certified 879712239566391 856200128745600 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_3_1_2_4 : certified 915413360631 862235779200 [31, 41] := branch (takeCase row_3_1_2_4_1 (takeCase row_3_1_2_4_2 (capEnd (by decide))))

private lemma row_3_1_2_5_1 : certified 652689726129903 634605627801600 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_3_1_2_5 : certified 21054507294513 19831425868800 [31, 41] := branch (takeCase row_3_1_2_5_1 (capEnd (by decide)))

private lemma row_3_1_2 : certified 3271191 2947200 [23, 31, 41] := branch (takeCase row_3_1_2_1 (takeCase row_3_1_2_2 (takeCase row_3_1_2_3 (takeCase row_3_1_2_4 (takeCase row_3_1_2_5 (capEnd (by decide)))))))

private lemma row_3_1_3_1_1 : certified 39650106111 38486016000 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 19126598127533 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 4046366811987293 (by decide)) (capEnd (by decide))))))

private lemma row_3_1_3_1_2 : certified 1229153289441 1194269184000 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 208798257944243 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_3_1_3 : certified 38103751972671 37023547392000 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 15433740789372653 (by decide)) (capEnd (by decide))))

private lemma row_3_1_3_1_4 : certified 1181216311152801 1147731171840000 [41] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_3_1_3_1 : certified 1279035681 1202688000 [31, 41] := branch (takeCase row_3_1_3_1_1 (takeCase row_3_1_3_1_2 (takeCase row_3_1_3_1_3 (takeCase row_3_1_3_1_4 (capEnd (by decide))))))

private lemma row_3_1_3_2_1 : certified 911952440553 886781952000 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_3_2_2 : certified 28270525657143 27517952448000 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_3_1_3_2_3 : certified 876386295371433 853084237824000 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_3_1_3_2 : certified 29417820663 27711936000 [31, 41] := branch (takeCase row_3_1_3_2_1 (takeCase row_3_1_3_2_2 (takeCase row_3_1_3_2_3 (capEnd (by decide)))))

private lemma row_3_1_3_3_1 : certified 20974906132719 20397588480000 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 3386096252557277 (by decide)) (capEnd (by decide))))

private lemma row_3_1_3_3_2 : certified 650222090114289 632962667520000 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_3_1_3_3 : certified 676609875249 637424640000 [31, 41] := branch (takeCase row_3_1_3_3_1 (takeCase row_3_1_3_3_2 (capEnd (by decide))))

private lemma row_3_1_3_4_1 : certified 482422841052537 469146138624000 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_3_1_3_4 : certified 15562027130727 14660816832000 [31, 41] := branch (takeCase row_3_1_3_4_1 (capEnd (by decide)))

private lemma row_3_1_3_5_1 : certified 11095725344208351 10790362791936000 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_3_1_3_5 : certified 357926624006721 337198837248000 [31, 41] := branch (takeCase row_3_1_3_5_1 (capEnd (by decide)))

private lemma row_3_1_3 : certified 55610247 50112000 [23, 31, 41] := branch (takeCase row_3_1_3_1 (takeCase row_3_1_3_2 (takeCase row_3_1_3_3 (takeCase row_3_1_3_4 (takeCase row_3_1_3_5 (capEnd (by decide)))))))

private lemma row_3_1_4_1_1 : certified 674051803887 654269644800 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 318436453200349 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_4_1_2 : certified 20895605920497 20302804915200 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 621654149416579 (by decide)) (capEnd (by decide))))

private lemma row_3_1_4_1_3 : certified 647763783535407 629407398297600 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_3_1_4_1 : certified 21743606577 20445926400 [31, 41] := branch (takeCase row_3_1_4_1_1 (takeCase row_3_1_4_1_2 (takeCase row_3_1_4_1_3 (capEnd (by decide)))))

private lemma row_3_1_4_2_1 : certified 15503191489401 15075463065600 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_3_1_4_2_2 : certified 480598936171431 467810463254400 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_3_1_4_2 : certified 500102951271 471108220800 [31, 41] := branch (takeCase row_3_1_4_2_1 (takeCase row_3_1_4_2_2 (capEnd (by decide))))

private lemma row_3_1_4_3_1 : certified 356573404256223 346762911744000 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_3_1_4_3_2 : certified 11053775531942913 10760486605056000 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_3_1_4_3 : certified 11502367879233 10836340992000 [31, 41] := branch (takeCase row_3_1_4_3_1 (takeCase row_3_1_4_3_2 (capEnd (by decide))))

private lemma row_3_1_4_4_1 : certified 8201188297893129 7975574231347200 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_3_1_4_4 : certified 264554461222359 249236694729600 [31, 41] := branch (takeCase row_3_1_4_4_1 (capEnd (by decide)))

private lemma row_3_1_4 : certified 945374199 851913600 [23, 31, 41] := branch (takeCase row_3_1_4_1 (takeCase row_3_1_4_2 (takeCase row_3_1_4_3 (takeCase row_3_1_4_4 (capEnd (by decide))))))

private lemma row_3_1_5_1_1 : certified 11458880666079 11122591334400 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_3_1_5_1_2 : certified 355225300648449 345147912345600 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_3_1_5_1_3 : certified 11011984320101919 10699932863692800 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_3_1_5_1 : certified 369641311809 347580979200 [31, 41] := branch (takeCase row_3_1_5_1_1 (takeCase row_3_1_5_1_2 (takeCase row_3_1_5_1_3 (capEnd (by decide)))))

private lemma row_3_1_5_2_1 : certified 263554255319817 256283041996800 [41] := branch (takeCase (fun _ => quick 1029 (by decide)) (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide))))

private lemma row_3_1_5_2_2 : certified 8170181914914327 7952783146963200 [41] := branch (takeCase (fun _ => quick 1029 (by decide)) (capEnd (by decide)))

private lemma row_3_1_5_2 : certified 8501750171607 8008845062400 [31, 41] := branch (takeCase row_3_1_5_2_1 (takeCase row_3_1_5_2_2 (capEnd (by decide))))

private lemma row_3_1_5_3_1 : certified 6061747872355791 5894973407232000 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_3_1_5_3 : certified 195540253946961 184217918976000 [31, 41] := branch (takeCase row_3_1_5_3_1 (capEnd (by decide)))

private lemma row_3_1_5 : certified 16071361383 14482540800 [23, 31, 41] := branch (takeCase row_3_1_5_1 (takeCase row_3_1_5_2 (takeCase row_3_1_5_3 (capEnd (by decide)))))

private lemma row_3_1_6_1_1 : certified 194800971323343 189084060057600 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 85303182840679741 (by decide)) (capEnd (by decide))))

private lemma row_3_1_6_1_2 : certified 6038830111023633 5867514738662400 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_3_1_6_1 : certified 6283902300753 5908876876800 [31, 41] := branch (takeCase row_3_1_6_1_1 (takeCase row_3_1_6_1_2 (capEnd (by decide))))

private lemma row_3_1_6_2_1 : certified 4480422340436889 4356811883827200 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_3_1_6_2 : certified 144529752917319 136150371369600 [31, 41] := branch (takeCase row_3_1_6_2_1 (capEnd (by decide)))

private lemma row_3_1_6 : certified 273213143511 246203203200 [23, 31, 41] := branch (takeCase row_3_1_6_1 (takeCase row_3_1_6_2 (capEnd (by decide))))

private lemma row_3_1_7_1_1 : certified 3311616512496831 3214429028352000 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_3_1_7_1 : certified 106826339112801 100450907136000 [31, 41] := branch (takeCase row_3_1_7_1_1 (capEnd (by decide)))

private lemma row_3_1_7 : certified 4644623439687 4185454464000 [23, 31, 41] := branch (takeCase row_3_1_7_1 (capEnd (by decide)))

private lemma row_3_1 : certified 11319 9600 [17, 23, 31, 41] := branch (takeCase row_3_1_1 (takeCase row_3_1_2 (takeCase row_3_1_3 (takeCase row_3_1_4 (takeCase row_3_1_5 (takeCase row_3_1_6 (takeCase row_3_1_7 (capEnd (by decide)))))))))

private lemma row_3_2_1_1_1 : certified 1509173589 1470873600 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))))))

private lemma row_3_2_1_1_2 : certified 46784381259 45643046400 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))))

private lemma row_3_2_1_1_3 : certified 1450315819029 1414980403200 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_3_2_1_1_4 : certified 44959790389899 43864438464000 [41] := branch (takeCase (fun _ => quick 1617 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_2_1_1_5 : certified 1393753502086869 1359797638348800 [41] := branch (takeCase (fun _ => quick 1029 (by decide)) (capEnd (by decide)))

private lemma row_3_2_1_1 : certified 48683019 45964800 [31, 41] := branch (takeCase row_3_2_1_1_1 (takeCase row_3_2_1_1_2 (takeCase row_3_2_1_1_3 (takeCase row_3_2_1_1_4 (takeCase row_3_2_1_1_5 (capEnd (by decide)))))))

private lemma row_3_2_1_2_1 : certified 34710992547 33891379200 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_3_2_1_2_2 : certified 1076040768957 1051691860800 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_3_2_1_2_3 : certified 33357263837667 32603506790400 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_2_1_2_4 : certified 1034075178967677 1010709769608000 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_1_2 : certified 1119709437 1059105600 [31, 41] := branch (takeCase row_3_2_1_2_1 (takeCase row_3_2_1_2_2 (takeCase row_3_2_1_2_3 (takeCase row_3_2_1_2_4 (capEnd (by decide))))))

private lemma row_3_2_1_3_1 : certified 798352828581 779563008000 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_3_2_1_3_2 : certified 24748937686011 24190814592000 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_2_1_3_3 : certified 767217068266341 749939613696000 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_1_3 : certified 25753317051 24361344000 [31, 41] := branch (takeCase row_3_2_1_3_1 (takeCase row_3_2_1_3_2 (takeCase row_3_2_1_3_3 (capEnd (by decide)))))

private lemma row_3_2_1_4_1 : certified 18362115057363 17930010470400 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_2_1_4_2 : certified 569225566778253 556390637409600 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_1_4 : certified 592326292173 560312827200 [31, 41] := branch (takeCase row_3_2_1_4_1 (takeCase row_3_2_1_4_2 (capEnd (by decide))))

private lemma row_3_2_1_5_1 : certified 422328646319349 412390302105600 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_1_5_2 : certified 13092188035899819 12796986562214400 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_1_5 : certified 13623504719979 12887196940800 [31, 41] := branch (takeCase row_3_2_1_5_1 (takeCase row_3_2_1_5_2 (capEnd (by decide))))

private lemma row_3_2_1_6_1 : certified 9713558865345027 9484977009715200 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_1_6 : certified 313340608559517 296405531553600 [31, 41] := branch (takeCase row_3_2_1_6_1 (capEnd (by decide)))

private lemma row_3_2_1 : certified 2116653 1915200 [23, 31, 41] := branch (takeCase row_3_2_1_1 (takeCase row_3_2_1_2 (takeCase row_3_2_1_3 (takeCase row_3_2_1_4 (takeCase row_3_2_1_5 (takeCase row_3_2_1_6 (capEnd (by decide))))))))

private lemma row_3_2_2_1_1 : certified 25655951013 25086566400 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_3_2_2_1_2 : certified 795334481403 778467513600 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_3_2_2_1_3 : certified 24655368923493 24133276876800 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_2_2_1_4 : certified 764316436628283 748132367136000 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_2_1 : certified 827611323 783955200 [31, 41] := branch (takeCase row_3_2_2_1_1 (takeCase row_3_2_2_1_2 (takeCase row_3_2_2_1_3 (takeCase row_3_2_2_1_4 (capEnd (by decide))))))

private lemma row_3_2_2_2_1 : certified 590086873299 578036300800 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_3_2_2_2_2 : certified 18292693072269 17937188959200 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_2_2_2_3 : certified 567073485240339 556070921369600 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_2_2 : certified 19035060429 18063634400 [31, 41] := branch (takeCase row_3_2_2_2_1 (takeCase row_3_2_2_2_2 (takeCase row_3_2_2_2_3 (capEnd (by decide)))))

private lemma row_3_2_2_3_1 : certified 13571998085877 13295880192000 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_2_2_3_2 : certified 420731940662187 412587782208000 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_2_3_3 : certified 13042690160527797 12790636744704000 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_2_3 : certified 437806389867 415496256000 [31, 41] := branch (takeCase row_3_2_2_3_1 (takeCase row_3_2_2_3_2 (takeCase row_3_2_2_3_3 (capEnd (by decide)))))

private lemma row_3_2_2_4_1 : certified 312155955975171 305806289689600 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_2_2_4_2 : certified 9676834635230301 9489551426930400 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_2_4 : certified 10069546966941 9556446552800 [31, 41] := branch (takeCase row_3_2_2_4_1 (takeCase row_3_2_2_4_2 (capEnd (by decide))))

private lemma row_3_2_2_5_1 : certified 7179586987428933 7033545708134400 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_2_5 : certified 231599580239643 219798303379200 [31, 41] := branch (takeCase row_3_2_2_5_1 (capEnd (by decide)))

private lemma row_3_2_2 : certified 35983101 32664800 [23, 31, 41] := branch (takeCase row_3_2_2_1 (takeCase row_3_2_2_2 (takeCase row_3_2_2_3 (takeCase row_3_2_2_4 (takeCase row_3_2_2_5 (capEnd (by decide)))))))

private lemma row_3_2_3_1_1 : certified 436151167221 426553344000 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_3_2_3_1_2 : certified 13520686183851 13236483456000 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_2_3_1_3 : certified 419141271699381 410344316928000 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_3_1_4 : certified 12993379422680811 12720687154560000 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_3_1 : certified 14069392491 13329792000 [31, 41] := branch (takeCase row_3_2_3_1_1 (takeCase row_3_2_3_1_2 (takeCase row_3_2_3_1_3 (takeCase row_3_2_3_1_4 (capEnd (by decide))))))

private lemma row_3_2_3_2_1 : certified 10031476846083 9828499968000 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_2_3_2_2 : certified 310975782228573 304990639632000 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_2_3_2_3 : certified 9640249249085763 9455016969216000 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_3_2 : certified 323596027293 307140624000 [31, 41] := branch (takeCase row_3_2_3_2_1 (takeCase row_3_2_3_2_2 (takeCase row_3_2_3_2_3 (capEnd (by decide)))))

private lemma row_3_2_3_3_1 : certified 230723967459909 226073272320000 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_2_3_3_2 : certified 7152442991257179 7015336231680000 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_3_3 : certified 7442708627739 7064789760000 [31, 41] := branch (takeCase row_3_2_3_3_1 (takeCase row_3_2_3_3_2 (capEnd (by decide))))

private lemma row_3_2_3_4_1 : certified 5306651251577907 5199703036416000 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_3_4 : certified 171182298437997 162490719888000 [31, 41] := branch (takeCase row_3_2_3_4_1 (capEnd (by decide)))

private lemma row_3_2_3 : certified 611712717 555408000 [23, 31, 41] := branch (takeCase row_3_2_3_1 (takeCase row_3_2_3_2 (takeCase row_3_2_3_3 (takeCase row_3_2_3_4 (capEnd (by decide))))))

private lemma row_3_2_4_1_1 : certified 7414569842757 7251488563200 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_3_2_4_1_2 : certified 229851665125467 225022754476800 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_2_4_1_3 : certified 7125401618889477 6975931997798400 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_4_1 : certified 239179672347 226609017600 [31, 41] := branch (takeCase row_3_2_4_1_1 (takeCase row_3_2_4_1_2 (takeCase row_3_2_4_1_3 (capEnd (by decide)))))

private lemma row_3_2_4_2_1 : certified 170535106383411 167086382310400 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_2_4_2_2 : certified 5286588297885741 5184899301069600 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_4_2 : certified 5501132463981 5221449447200 [31, 41] := branch (takeCase row_3_2_4_2_1 (takeCase row_3_2_4_2_2 (capEnd (by decide))))

private lemma row_3_2_4_3_1 : certified 3922307446818453 3843288938496000 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_4_3 : certified 126526046671563 120102779328000 [31, 41] := branch (takeCase row_3_2_4_3_1 (capEnd (by decide)))

private lemma row_3_2_4 : certified 10399116189 9442042400 [23, 31, 41] := branch (takeCase row_3_2_4_1 (takeCase row_3_2_4_2 (takeCase row_3_2_4_3 (capEnd (by decide)))))

private lemma row_3_2_5_1_1 : certified 126047687326869 123275387289600 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_2_5_1_2 : certified 3907478307132939 3825389361830400 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_5_1 : certified 4066054429899 3852355852800 [31, 41] := branch (takeCase row_3_2_5_1_1 (takeCase row_3_2_5_1_2 (capEnd (by decide))))

private lemma row_3_2_5_2_1 : certified 2899096808517987 2840470382131200 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_5_2 : certified 93519251887677 88764699441600 [31, 41] := branch (takeCase row_3_2_5_2_1 (capEnd (by decide)))

private lemma row_3_2_5 : certified 176784975213 160514827200 [23, 31, 41] := branch (takeCase row_3_2_5_1 (takeCase row_3_2_5_2 (capEnd (by decide))))

private lemma row_3_2_6_1_1 : certified 2142810684556773 2095681665638400 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_6_1 : certified 69122925308283 65490052051200 [31, 41] := branch (takeCase row_3_2_6_1_1 (capEnd (by decide)))

private lemma row_3_2_6 : certified 3005344578621 2728752168800 [23, 31, 41] := branch (takeCase row_3_2_6_1 (capEnd (by decide)))

private lemma row_3_2 : certified 124509 106400 [17, 23, 31, 41] := branch (takeCase row_3_2_1 (takeCase row_3_2_2 (takeCase row_3_2_3 (takeCase row_3_2_4 (takeCase row_3_2_5 (takeCase row_3_2_6 (capEnd (by decide))))))))

private lemma row_3_3_1_1_1 : certified 16600909479 16190668800 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 7861034996597 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 12246076972931237 (by decide)) (capEnd (by decide))))))

private lemma row_3_3_1_1_2 : certified 514628193849 502416691200 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_3_3_1_1_3 : certified 15953474009319 15575423385600 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_3_1_1_4 : certified 494557694288889 482838630912000 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_3_1_1 : certified 535513209 505958400 [31, 41] := branch (takeCase row_3_3_1_1_1 (takeCase row_3_3_1_1_2 (takeCase row_3_3_1_1_3 (takeCase row_3_3_1_1_4 (capEnd (by decide))))))

private lemma row_3_3_1_2_1 : certified 381820918017 373059993600 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_3_3_1_2_2 : certified 11836448458527 11576517926400 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_3_1_2_3 : certified 366929902214337 358883713843200 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_3_1_2_4 : certified 11374826968644447 11125406787264000 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_3_1_2 : certified 12316803807 11658124800 [31, 41] := branch (takeCase row_3_3_1_2_1 (takeCase row_3_3_1_2_2 (takeCase row_3_3_1_2_3 (takeCase row_3_3_1_2_4 (capEnd (by decide))))))

private lemma row_3_3_1_3_1 : certified 8781881114391 8581054464000 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_3_1_3_2 : certified 272238314546121 266280846336000 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_3_1_3_3 : certified 8439387750929751 8254974394368000 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_3_1_3 : certified 283286487561 268157952000 [31, 41] := branch (takeCase row_3_3_1_3_1 (takeCase row_3_3_1_3_2 (takeCase row_3_3_1_3_3 (capEnd (by decide)))))

private lemma row_3_3_1_4_1 : certified 201983265630993 197364927283200 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_3_1_4_2 : certified 6261481234560783 6124480399756800 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_3_1_4 : certified 6515589213903 6167653977600 [31, 41] := branch (takeCase row_3_3_1_4_1 (takeCase row_3_3_1_4_2 (capEnd (by decide))))

private lemma row_3_3_1_5_1 : certified 4645615109512839 4539394002124800 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_3_1_5 : certified 149858551919769 141856062566400 [31, 41] := branch (takeCase row_3_3_1_5_1 (capEnd (by decide)))

private lemma row_3_3_1 : certified 23283183 21081600 [23, 31, 41] := branch (takeCase row_3_3_1_1 (takeCase row_3_3_1_2 (takeCase row_3_3_1_3 (takeCase row_3_3_1_4 (takeCase row_3_3_1_5 (capEnd (by decide)))))))

private lemma row_3_3_2_1_1 : certified 282215461143 276140851200 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_3_3_2_1_2 : certified 8748679295433 8568995788800 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_3_2_1_3 : certified 271209058158423 265647498854400 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_3_2_1_4 : certified 8407480802911113 8235081093888000 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_3_2_1 : certified 9103724553 8629401600 [31, 41] := branch (takeCase row_3_3_2_1_1 (takeCase row_3_3_2_1_2 (takeCase row_3_3_2_1_3 (takeCase row_3_3_2_1_4 (capEnd (by decide))))))

private lemma row_3_3_2_2_1 : certified 6490955606289 6362745446400 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_3_3_2_2_2 : certified 201219623794959 197443944633600 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_3_2_2_3 : certified 6237808337643729 6120961119436800 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_3_2_2 : certified 209385664719 198835795200 [31, 41] := branch (takeCase row_3_3_2_2_1 (takeCase row_3_3_2_2_2 (takeCase row_3_3_2_2_3 (capEnd (by decide)))))

private lemma row_3_3_2_3_1 : certified 149291978944647 146354651136000 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_3_2_3_2 : certified 4628051347284057 4541567768064000 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_3_2_3 : certified 4815870288537 4573582848000 [31, 41] := branch (takeCase row_3_3_2_3_1 (takeCase row_3_3_2_3_2 (capEnd (by decide))))

private lemma row_3_3_2_4_1 : certified 3433715515726881 3366168481996800 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_3_2_4 : certified 110765016636351 105192765062400 [31, 41] := branch (takeCase row_3_3_2_4_1 (capEnd (by decide)))

private lemma row_3_3_2 : certified 395814111 359558400 [23, 31, 41] := branch (takeCase row_3_3_2_1 (takeCase row_3_3_2_2 (takeCase row_3_3_2_3 (takeCase row_3_3_2_4 (capEnd (by decide))))))

private lemma row_3_3_3_1_1 : certified 4797662839431 4695293952000 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_3_3_3_1_2 : certified 148727548022361 145700840448000 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_3_3_1_3 : certified 4610553988693191 4516872781824000 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_3_3_1 : certified 154763317401 146727936000 [31, 41] := branch (takeCase row_3_3_3_1_1 (takeCase row_3_3_3_1_2 (takeCase row_3_3_3_1_3 (capEnd (by decide)))))

private lemma row_3_3_3_2_1 : certified 110346245306913 108187398144000 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_3_3_2_2 : certified 3420733604514303 3357190198656000 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_3_3_2 : certified 3559556300223 3380856192000 [31, 41] := branch (takeCase row_3_3_3_2_1 (takeCase row_3_3_3_2_2 (capEnd (by decide))))

private lemma row_3_3_3_3_1 : certified 2537963642058999 2488505794560000 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_3_3_3 : certified 81869794905129 77765806080000 [31, 41] := branch (takeCase row_3_3_3_3_1 (capEnd (by decide)))

private lemma row_3_3_3 : certified 6728839887 6113664000 [23, 31, 41] := branch (takeCase row_3_3_3_1 (takeCase row_3_3_3_2 (takeCase row_3_3_3_3 (capEnd (by decide)))))

private lemma row_3_3_4_1_1 : certified 81560268270327 79820896665600 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_3_4_1_2 : certified 2528368316380137 2476942199654400 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_3_4_1 : certified 2630976395817 2494403020800 [31, 41] := branch (takeCase row_3_3_4_1_1 (takeCase row_3_3_4_1_2 (capEnd (by decide))))

private lemma row_3_3_4_2_1 : certified 1875886170217521 1839206494003200 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_3_4_2 : certified 60512457103791 57475202937600 [31, 41] := branch (takeCase row_3_3_4_2_1 (capEnd (by decide)))

private lemma row_3_3_4 : certified 114390278079 103933459200 [23, 31, 41] := branch (takeCase row_3_3_4_1 (takeCase row_3_3_4_2 (capEnd (by decide))))

private lemma row_3_3_5_1_1 : certified 1386524560595559 1356956142796800 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_3_5_1 : certified 44726598728889 42404879462400 [31, 41] := branch (takeCase row_3_3_5_1_1 (capEnd (by decide)))

private lemma row_3_3_5 : certified 1944634727343 1766869977600 [23, 31, 41] := branch (takeCase row_3_3_5_1 (capEnd (by decide)))

private lemma row_3_3 : certified 1369599 1171200 [17, 23, 31, 41] := branch (takeCase row_3_3_1 (takeCase row_3_3_2 (takeCase row_3_3_3 (takeCase row_3_3_4 (takeCase row_3_3_5 (capEnd (by decide)))))))

private lemma row_3_4_1_1_1 : certified 182610004269 178108416000 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 9176215104127 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 1806334040983567 (by decide)) (capEnd (by decide))))))

private lemma row_3_4_1_1_2 : certified 5660910132339 5526926784000 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_3_4_1_1_3 : certified 175488214102509 171340296192000 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_4_1_1_4 : certified 5440134637177779 5311554747840000 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_4_1_1 : certified 5890645299 5565888000 [31, 41] := branch (takeCase row_3_4_1_1_1 (takeCase row_3_4_1_1_2 (takeCase row_3_4_1_1_3 (takeCase row_3_4_1_1_4 (capEnd (by decide))))))

private lemma row_3_4_1_2_1 : certified 4200030098187 4103914752000 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_3_4_1_2_2 : certified 130200933043797 127349604648000 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_4_1_2_3 : certified 4036228924357707 3947965991424000 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_4_1_2 : certified 135484841877 128247336000 [31, 41] := branch (takeCase row_3_4_1_2_1 (takeCase row_3_4_1_2_2 (takeCase row_3_4_1_2_3 (capEnd (by decide)))))

private lemma row_3_4_1_3_1 : certified 96600692258301 94397460480000 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_4_1_3_2 : certified 2994621460007331 2929271195520000 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_4_1_3 : certified 3116151363171 2949920640000 [31, 41] := branch (takeCase row_3_4_1_3_1 (takeCase row_3_4_1_3_2 (capEnd (by decide))))

private lemma row_3_4_1_4_1 : certified 2221815921940923 2171149012224000 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_4_1_4 : certified 71671481352933 67848406632000 [31, 41] := branch (takeCase row_3_4_1_4_1 (capEnd (by decide)))

private lemma row_3_4_1 : certified 256115013 231912000 [23, 31, 41] := branch (takeCase row_3_4_1_1 (takeCase row_3_4_1_2 (takeCase row_3_4_1_3 (takeCase row_3_4_1_4 (capEnd (by decide))))))

private lemma row_3_4_2_1_1 : certified 3104370072573 3037737984000 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_3_4_2_1_2 : certified 96235472249763 94264806816000 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_4_2_1_3 : certified 2983299639742653 2922303940608000 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_4_2_1 : certified 100140970083 94929312000 [31, 41] := branch (takeCase row_3_4_2_1_1 (takeCase row_3_4_2_1_2 (takeCase row_3_4_2_1_3 (capEnd (by decide)))))

private lemma row_3_4_2_2_1 : certified 71400511669179 69994546048000 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_4_2_2_2 : certified 2213415861744549 2172018257052000 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_4_2_2 : certified 2303242311909 2187329564000 [31, 41] := branch (takeCase row_3_4_2_2_1 (takeCase row_3_4_2_2_2 (capEnd (by decide))))

private lemma row_3_4_2_3_1 : certified 1642211768391117 1610001131520000 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_4_2_3 : certified 52974573173907 50312535360000 [31, 41] := branch (takeCase row_3_4_2_3_1 (capEnd (by decide)))

private lemma row_3_4_2 : certified 4353955221 3955388000 [23, 31, 41] := branch (takeCase row_3_4_2_1 (takeCase row_3_4_2_2 (takeCase row_3_4_2_3 (capEnd (by decide)))))

private lemma row_3_4_3_1_1 : certified 52774291233741 51651440640000 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_4_3_1_2 : certified 1636003028245971 1602808767360000 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_4_3_1 : certified 1702396491411 1614107520000 [31, 41] := branch (takeCase row_3_4_3_1_1 (takeCase row_3_4_3_1_2 (capEnd (by decide))))

private lemma row_3_4_3_2_1 : certified 1213808698376043 1190135278080000 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_4_3_2 : certified 39155119302453 37191727440000 [31, 41] := branch (takeCase row_3_4_3_2_1 (capEnd (by decide)))

private lemma row_3_4_3 : certified 74017238757 67254480000 [23, 31, 41] := branch (takeCase row_3_4_3_1 (takeCase row_3_4_3_2 (capEnd (by decide))))

private lemma row_3_4_4_1_1 : certified 897162950973597 878084385792000 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_4_4_1 : certified 28940740353987 27440137056000 [31, 41] := branch (takeCase row_3_4_4_1_1 (capEnd (by decide)))

private lemma row_3_4_4 : certified 1258293058869 1143339044000 [23, 31, 41] := branch (takeCase row_3_4_4_1 (capEnd (by decide)))

private lemma row_3_4 : certified 15065589 12884000 [17, 23, 31, 41] := branch (takeCase row_3_4_1 (takeCase row_3_4_2 (takeCase row_3_4_3 (takeCase row_3_4_4 (capEnd (by decide))))))

private lemma row_3_5_1_1_1 : certified 2008710046959 1959203635200 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))))

private lemma row_3_5_1_1_2 : certified 62270011455729 60796537804800 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_5_1_1_3 : certified 1930370355127599 1884753897062400 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_5_1_1 : certified 64797098289 61225113600 [31, 41] := branch (takeCase row_3_5_1_1_1 (takeCase row_3_5_1_1_2 (takeCase row_3_5_1_1_3 (capEnd (by decide)))))

private lemma row_3_5_1_2_1 : certified 46200331080057 45143317094400 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_5_1_2_2 : certified 1432210263481767 1400853558585600 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_5_1_2 : certified 1490333260647 1410728659200 [31, 41] := branch (takeCase row_3_5_1_2_1 (takeCase row_3_5_1_2_2 (capEnd (by decide))))

private lemma row_3_5_1_3_1 : certified 1062607614841311 1038377926656000 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_5_1_3 : certified 34277664994881 32449310208000 [31, 41] := branch (takeCase row_3_5_1_3_1 (capEnd (by decide)))

private lemma row_3_5_1 : certified 2817265143 2551046400 [23, 31, 41] := branch (takeCase row_3_5_1_1 (takeCase row_3_5_1_2 (takeCase row_3_5_1_3 (capEnd (by decide)))))

private lemma row_3_5_2_1_1 : certified 34148070798303 33415306444800 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_5_2_1_2 : certified 1058590194747393 1036918728115200 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_5_2_1 : certified 1101550670913 1044228326400 [31, 41] := branch (takeCase row_3_5_2_1_1 (takeCase row_3_5_2_1_2 (capEnd (by decide))))

private lemma row_3_5_2_2_1 : certified 785405628360969 769944352665600 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_5_2_2 : certified 25335665430999 24060761020800 [31, 41] := branch (takeCase row_3_5_2_2_1 (capEnd (by decide)))

private lemma row_3_5_2 : certified 47893507431 43509513600 [23, 31, 41] := branch (takeCase row_3_5_2_1 (takeCase row_3_5_2_2 (capEnd (by decide))))

private lemma row_3_5_3_1_1 : certified 580517203571151 568169054208000 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_5_3_1 : certified 18726361405521 17755282944000 [31, 41] := branch (takeCase row_3_5_3_1_1 (capEnd (by decide)))

private lemma row_3_5_3 : certified 814189626327 739803456000 [23, 31, 41] := branch (takeCase row_3_5_3_1 (capEnd (by decide)))

private lemma row_3_5_4_1_1 : certified 9868792460709567 9658982766182400 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_5_4_1 : certified 318348143893857 301843211443200 [31, 41] := branch (takeCase row_3_5_4_1_1 (capEnd (by decide)))

private lemma row_3_5_4 : certified 13841223647559 12576800476800 [23, 31, 41] := branch (takeCase row_3_5_4_1 (capEnd (by decide)))

private lemma row_3_5 : certified 165721479 141724800 [17, 23, 31, 41] := branch (takeCase row_3_5_1 (takeCase row_3_5_2 (takeCase row_3_5_3 (takeCase row_3_5_4 (capEnd (by decide))))))

private lemma row_3_6_1_1_1 : certified 22095810516549 21551251046400 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 2073797855048887 (by decide)) (capEnd (by decide))))

private lemma row_3_6_1_1_2 : certified 684970126013019 668762259033600 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_6_1_1 : certified 712768081179 673476595200 [31, 41] := branch (takeCase row_3_6_1_1_1 (takeCase row_3_6_1_1_2 (capEnd (by decide))))

private lemma row_3_6_1_2_1 : certified 508203641880627 496576742860800 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_6_1_2 : certified 16393665867117 15518023214400 [31, 41] := branch (takeCase row_3_6_1_2_1 (capEnd (by decide)))

private lemma row_3_6_1_3_1 : certified 11688683763254421 11422163054592000 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_6_1_3 : certified 377054314943691 356942595456000 [31, 41] := branch (takeCase row_3_6_1_3_1 (capEnd (by decide)))

private lemma row_3_6_1 : certified 30989916573 28061524800 [23, 31, 41] := branch (takeCase row_3_6_1_1 (takeCase row_3_6_1_2 (takeCase row_3_6_1_3 (capEnd (by decide)))))

private lemma row_3_6_2_1_1 : certified 375628778781333 367568559513600 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_6_2_1_2 : certified 11644492142221323 11406111862406400 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_6_2_1 : certified 12117057380043 11486517484800 [31, 41] := branch (takeCase row_3_6_2_1_1 (takeCase row_3_6_2_1_2 (capEnd (by decide))))

private lemma row_3_6_2_2_1 : certified 8639461911970659 8469392225459200 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_6_2_2 : certified 278692319740989 264668507045600 [31, 41] := branch (takeCase row_3_6_2_2_1 (capEnd (by decide)))

private lemma row_3_6_2 : certified 526828581741 478604895200 [23, 31, 41] := branch (takeCase row_3_6_2_1 (takeCase row_3_6_2_2 (capEnd (by decide))))

private lemma row_3_6_3_1_1 : certified 6385689239282661 6249862803456000 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_6_3_1 : certified 205989975460731 195308212608000 [31, 41] := branch (takeCase row_3_6_3_1_1 (capEnd (by decide)))

private lemma row_3_6_3 : certified 8956085889597 8137842192000 [23, 31, 41] := branch (takeCase row_3_6_3_1 (capEnd (by decide)))

private lemma row_3_6 : certified 1822936269 1558973600 [17, 23, 31, 41] := branch (takeCase row_3_6_1 (takeCase row_3_6_2 (takeCase row_3_6_3 (capEnd (by decide)))))

private lemma row_3_7_1_1_1 : certified 243053915682039 237063772569600 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 12346431111933317 (by decide)) (capEnd (by decide))))

private lemma row_3_7_1_1_2 : certified 7534671386143209 7356385192550400 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_7_1_1 : certified 7840448892969 7408242892800 [31, 41] := branch (takeCase row_3_7_1_1_1 (takeCase row_3_7_1_1_2 (capEnd (by decide))))

private lemma row_3_7_1_2_1 : certified 5590240060686897 5462344426291200 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_7_1_2 : certified 180330324538287 170698263321600 [31, 41] := branch (takeCase row_3_7_1_2_1 (capEnd (by decide)))

private lemma row_3_7_1 : certified 340889082303 308676787200 [23, 31, 41] := branch (takeCase row_3_7_1_1 (takeCase row_3_7_1_2 (capEnd (by decide))))

private lemma row_3_7_2_1_1 : certified 4131916566594663 4043254343270400 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_7_2_1 : certified 133287631180473 126351698227200 [31, 41] := branch (takeCase row_3_7_2_1_1 (capEnd (by decide)))

private lemma row_3_7_2 : certified 5795114399151 5264654092800 [23, 31, 41] := branch (takeCase row_3_7_2_1 (capEnd (by decide)))

private lemma row_3_7 : certified 20052298959 17148710400 [17, 23, 31, 41] := branch (takeCase row_3_7_1 (takeCase row_3_7_2 (capEnd (by decide))))

private lemma row_3_8_1_1_1 : certified 2673593072502429 2607701509324800 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_3_8_1_1 : certified 86244937822659 81490672166400 [31, 41] := branch (takeCase row_3_8_1_1_1 (capEnd (by decide)))

private lemma row_3_8_1 : certified 3749779905333 3395444673600 [23, 31, 41] := branch (takeCase row_3_8_1_1 (capEnd (by decide)))

private lemma row_3_8 : certified 220575288549 188635815200 [17, 23, 31, 41] := branch (takeCase row_3_8_1 (capEnd (by decide)))

private lemma row_3 : certified 1029 800 [11, 17, 23, 31, 41] := branch (takeCase row_3_1 (takeCase row_3_2 (takeCase row_3_3 (takeCase row_3_4 (takeCase row_3_5 (takeCase row_3_6 (takeCase row_3_7 (takeCase row_3_8 (capEnd (by decide))))))))))

private lemma row_4_1_1_1_1 : certified 960383193 929304576 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 106374397451 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 350803200684251 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))))

private lemma row_4_1_1_1_2 : certified 29771878983 28837482624 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 150314952725 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21842924009432261 (by decide)) (capEnd (by decide))))))

private lemma row_4_1_1_1_3 : certified 922928248473 893991002112 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 255533213451467 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))

private lemma row_4_1_1_1_4 : certified 28610775702663 27713750106240 [41] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide))))

private lemma row_4_1_1_1_5 : certified 886934046782553 859126282334208 [41] := branch (takeCase (fun _ => quick 1029 (by decide)) (capEnd (by decide)))

private lemma row_4_1_1_1 : certified 30980103 29040768 [31, 41] := branch (takeCase row_4_1_1_1_1 (takeCase row_4_1_1_1_2 (takeCase row_4_1_1_1_3 (takeCase row_4_1_1_1_4 (takeCase row_4_1_1_1_5 (capEnd (by decide)))))))

private lemma row_4_1_1_2_1 : certified 22088813439 21412726272 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))))

private lemma row_4_1_1_2_2 : certified 684753216609 664463662128 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))))

private lemma row_4_1_1_2_3 : certified 21227349714879 20599042673664 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_4_1_1_2_4 : certified 658047841161249 638570992031280 [41] := branch (takeCase (fun _ => quick 1617 (by decide)) (capEnd (by decide)))

private lemma row_4_1_1_2 : certified 712542369 669147696 [31, 41] := branch (takeCase row_4_1_1_2_1 (takeCase row_4_1_1_2_2 (takeCase row_4_1_1_2_3 (takeCase row_4_1_1_2_4 (capEnd (by decide))))))

private lemma row_4_1_1_3_1 : certified 508042709097 492531425280 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 65450302571099 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))

private lemma row_4_1_1_3_2 : certified 15749323982007 15283865790720 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 2705984037002309 (by decide)) (capEnd (by decide))))

private lemma row_4_1_1_3_3 : certified 488229043442217 473815231119360 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_4_1_1_3 : certified 16388474487 15391607040 [31, 41] := branch (takeCase row_4_1_1_3_1 (takeCase row_4_1_1_3_2 (takeCase row_4_1_1_3_3 (capEnd (by decide)))))

private lemma row_4_1_1_4_1 : certified 11684982309231 11328261502464 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 6317822299575901 (by decide)) (capEnd (by decide))))

private lemma row_4_1_1_4_2 : certified 362234451586161 351530114748336 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_4_1_1_4_3 : certified 11229267999170991 10897787565370368 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_4_1_1_4 : certified 376934913201 354008171952 [31, 41] := branch (takeCase row_4_1_1_4_1 (takeCase row_4_1_1_4_2 (takeCase row_4_1_1_4_3 (capEnd (by decide)))))

private lemma row_4_1_1_5_1 : certified 268754593112313 260550053277696 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_4_1_1_5_2 : certified 8331392386481703 8085193840773504 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_4_1_1_5 : certified 8669503003623 8142189164928 [31, 41] := branch (takeCase row_4_1_1_5_1 (takeCase row_4_1_1_5_2 (capEnd (by decide))))

private lemma row_4_1_1_6_1 : certified 6181355641583199 5992651264108032 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_4_1_1_6 : certified 199398569083329 187270352003376 [31, 41] := branch (takeCase row_4_1_1_6_1 (capEnd (by decide)))

private lemma row_4_1_1 : certified 1346961 1210032 [23, 31, 41] := branch (takeCase row_4_1_1_1 (takeCase row_4_1_1_2 (takeCase row_4_1_1_3 (takeCase row_4_1_1_4 (takeCase row_4_1_1_5 (takeCase row_4_1_1_6 (capEnd (by decide))))))))

private lemma row_4_1_2_1_1 : certified 16326514281 15849805824 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 4392964657243 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 9250799250992683 (by decide)) (capEnd (by decide))))))

private lemma row_4_1_2_1_2 : certified 506121942711 491839286976 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 221056376674501 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))

private lemma row_4_1_2_1_3 : certified 15689780224041 15247513202688 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 7525478989632283 (by decide)) (capEnd (by decide))))

private lemma row_4_1_2_1_4 : certified 486383186945271 472673404589760 [41] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_4_1_2_1 : certified 526661751 495306432 [31, 41] := branch (takeCase row_4_1_2_1_1 (takeCase row_4_1_2_1_2 (takeCase row_4_1_2_1_3 (takeCase row_4_1_2_1_4 (capEnd (by decide))))))

private lemma row_4_1_2_2_1 : certified 375509828463 365205942528 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))))

private lemma row_4_1_2_2_2 : certified 11640804682353 11332796904072 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_4_1_2_2_3 : certified 360864945152943 351328116711936 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_4_1_2_2_4 : certified 11186813299741233 10891183030755720 [41] := branch (takeCase (fun _ => quick 1617 (by decide)) (capEnd (by decide)))

private lemma row_4_1_2_2 : certified 12113220273 11412685704 [31, 41] := branch (takeCase row_4_1_2_2_1 (takeCase row_4_1_2_2_2 (takeCase row_4_1_2_2_3 (takeCase row_4_1_2_2_4 (capEnd (by decide))))))

private lemma row_4_1_2_3_1 : certified 8636726054649 8400397086720 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 1263855391618987 (by decide)) (capEnd (by decide))))

private lemma row_4_1_2_3_2 : certified 267738507694119 260674822097280 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 14072071901244277 (by decide)) (capEnd (by decide))))

private lemma row_4_1_2_3_3 : certified 8299893738517689 8081181997424640 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_4_1_2_3 : certified 278604066279 262512408960 [31, 41] := branch (takeCase row_4_1_2_3_1 (takeCase row_4_1_2_3_2 (takeCase row_4_1_2_3_3 (capEnd (by decide)))))

private lemma row_4_1_2_4_1 : certified 198644699256927 193209793403136 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 70345160272242317 (by decide)) (capEnd (by decide))))

private lemma row_4_1_2_4_2 : certified 6157985676964737 5995541401541064 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_4_1_2_4 : certified 6407893524417 6037806043848 [31, 41] := branch (takeCase row_4_1_2_4_1 (takeCase row_4_1_2_4_2 (capEnd (by decide))))

private lemma row_4_1_2_5_1 : certified 4568828082909321 4443825908680704 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_4_1_2_5 : certified 147381551061591 138869559646272 [31, 41] := branch (takeCase row_4_1_2_5_1 (capEnd (by decide)))

private lemma row_4_1_2 : certified 22898337 20637768 [23, 31, 41] := branch (takeCase row_4_1_2_1 (takeCase row_4_1_2_2 (takeCase row_4_1_2_3 (takeCase row_4_1_2_4 (takeCase row_4_1_2_5 (capEnd (by decide)))))))

private lemma row_4_1_3_1_1 : certified 277550742777 269498327040 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 122850745818539 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))

private lemma row_4_1_3_1_2 : certified 8604073026087 8362869960960 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 3960574542979829 (by decide)) (capEnd (by decide))))

private lemma row_4_1_3_1_3 : certified 266726263808697 259257390612480 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 131724494294633579 (by decide)) (capEnd (by decide))))

private lemma row_4_1_3_1_4 : certified 8268514178069607 8036987530809600 [41] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_4_1_3_1 : certified 8953249767 8421822720 [31, 41] := branch (takeCase row_4_1_3_1_1 (takeCase row_4_1_3_1_2 (takeCase row_4_1_3_1_3 (takeCase row_4_1_3_1_4 (capEnd (by decide))))))

private lemma row_4_1_3_2_1 : certified 6383667083871 6209690618880 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))))

private lemma row_4_1_3_2_2 : certified 197893679600001 192694462017120 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_4_1_3_2_3 : certified 6134704067600031 5973722375362560 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_4_1_3_2 : certified 205924744641 194052831840 [31, 41] := branch (takeCase row_4_1_3_2_1 (takeCase row_4_1_3_2_2 (takeCase row_4_1_3_2_3 (capEnd (by decide)))))

private lemma row_4_1_3_3_1 : certified 146824342929033 142834113331200 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 27691850335676411 (by decide)) (capEnd (by decide))))

private lemma row_4_1_3_3_2 : certified 4551554630800023 4432321079308800 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_4_1_3_3 : certified 4736269126743 4463566041600 [31, 41] := branch (takeCase row_4_1_3_3_1 (takeCase row_4_1_3_3_2 (capEnd (by decide))))

private lemma row_4_1_3_4_1 : certified 3376959887367759 3285195835714560 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_4_1_3_4 : certified 108934189915089 102662369866080 [31, 41] := branch (takeCase row_4_1_3_4_1 (capEnd (by decide)))

private lemma row_4_1_3 : certified 389271729 350909280 [23, 31, 41] := branch (takeCase row_4_1_3_1 (takeCase row_4_1_3_2 (takeCase row_4_1_3_3 (takeCase row_4_1_3_4 (capEnd (by decide))))))

private lemma row_4_1_4_1_1 : certified 4718362627209 4581523187712 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 63608349353467 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))

private lemma row_4_1_4_1_2 : certified 146269241443479 142170391418688 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 27145512312913765 (by decide)) (capEnd (by decide))))

private lemma row_4_1_4_1_3 : certified 4534346484747849 4407425306578944 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_4_1_4_1 : certified 152205246039 143172599616 [31, 41] := branch (takeCase row_4_1_4_1_1 (takeCase row_4_1_4_1_2 (takeCase row_4_1_4_1_3 (capEnd (by decide)))))

private lemma row_4_1_4_2_1 : certified 108522340425807 105565930116864 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_4_1_4_2_2 : certified 3364192553200017 3275842768938936 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_4_1_4_2 : certified 3500720658897 3298935316152 [31, 41] := branch (takeCase row_4_1_4_2_1 (takeCase row_4_1_4_2_2 (capEnd (by decide))))

private lemma row_4_1_4_3_1 : certified 2496013829793561 2428207289487360 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_4_1_4_3 : certified 80516575154631 75881477796480 [31, 41] := branch (takeCase row_4_1_4_3_1 (capEnd (by decide)))

private lemma row_4_1_4 : certified 6617619393 5965524984 [23, 31, 41] := branch (takeCase row_4_1_4_1 (takeCase row_4_1_4_2 (takeCase row_4_1_4_3 (capEnd (by decide)))))

private lemma row_4_1_5_1_1 : certified 80212164662553 77885945819136 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_4_1_5_1_2 : certified 2486577104539143 2416898256200064 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_4_1_5_1 : certified 2587489182663 2433935806848 [31, 41] := branch (takeCase row_4_1_5_1_1 (takeCase row_4_1_5_1_2 (capEnd (by decide))))

private lemma row_4_1_5_2_1 : certified 1844879787238719 1794622001582592 [41] := branch (takeCase (fun _ => quick 1029 (by decide)) (capEnd (by decide)))

private lemma row_4_1_5_2 : certified 59512251201249 56081937549456 [31, 41] := branch (takeCase row_4_1_5_2_1 (capEnd (by decide)))

private lemma row_4_1_5 : certified 112499529681 101413991952 [23, 31, 41] := branch (takeCase row_4_1_5_1 (takeCase row_4_1_5_2 (capEnd (by decide))))

private lemma row_4_1_6_1_1 : certified 1363606799263401 1324061130553344 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_4_1_6_1 : certified 43987316105271 41376910329792 [31, 41] := branch (takeCase row_4_1_6_1_1 (capEnd (by decide)))

private lemma row_4_1_6 : certified 1912492004577 1724037930408 [23, 31, 41] := branch (takeCase row_4_1_6_1 (capEnd (by decide)))

private lemma row_4_1 : certified 79233 67224 [17, 23, 31, 41] := branch (takeCase row_4_1_1 (takeCase row_4_1_2 (takeCase row_4_1_3 (takeCase row_4_1_4 (takeCase row_4_1_5 (takeCase row_4_1_6 (capEnd (by decide))))))))

private lemma row_4_2_1_1_1 : certified 10564215123 10299792384 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))))

private lemma row_4_2_1_1_2 : certified 327490668813 319615432416 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_4_2_1_1_3 : certified 10152210733203 9908400273408 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_2_1_1_4 : certified 314718532729293 307160730344160 [41] := branch (takeCase (fun _ => quick 1617 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_2_1_1_5 : certified 9756274514608083 9521982962537472 [41] := branch (takeCase (fun _ => quick 7203 (by decide)) (capEnd (by decide)))

private lemma row_4_2_1_1 : certified 340781133 321868512 [31, 41] := branch (takeCase row_4_2_1_1_1 (takeCase row_4_2_1_1_2 (takeCase row_4_2_1_1_3 (takeCase row_4_2_1_1_4 (takeCase row_4_2_1_1_5 (capEnd (by decide)))))))

private lemma row_4_2_1_2_1 : certified 242976947829 237324382848 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_4_2_1_2_2 : certified 7532285382699 7364472255252 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_4_2_1_2_3 : certified 233500846863669 228306056299776 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_2_1_2_4 : certified 7238526252773739 7077495161680020 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_2_1_2 : certified 7837966059 7416386964 [31, 41] := branch (takeCase row_4_2_1_2_1 (takeCase row_4_2_1_2_2 (takeCase row_4_2_1_2_3 (takeCase row_4_2_1_2_4 (capEnd (by decide))))))

private lemma row_4_2_1_3_1 : certified 5588469800067 5458889963520 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_4_2_1_3_2 : certified 173242563802077 169396179180480 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_2_1_3_3 : certified 5370519477864387 5251452144906240 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_2_1_3 : certified 180273219357 170590311360 [31, 41] := branch (takeCase row_4_2_1_3_1 (takeCase row_4_2_1_3_2 (takeCase row_4_2_1_3_3 (capEnd (by decide)))))

private lemma row_4_2_1_4_1 : certified 128534805401541 125554898318976 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_2_1_4_2 : certified 3984578967447771 3896125438460724 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_2_1_4 : certified 4146284045211 3923590572468 [31, 41] := branch (takeCase row_4_2_1_4_1 (takeCase row_4_2_1_4_2 (capEnd (by decide))))

private lemma row_4_2_1_5_1 : certified 2956300524235443 2887763090494464 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_2_1_5 : certified 95364533039853 90242596577952 [31, 41] := branch (takeCase row_4_2_1_5_1 (capEnd (by decide)))

private lemma row_4_2_1 : certified 14816571 13411188 [23, 31, 41] := branch (takeCase row_4_2_1_1 (takeCase row_4_2_1_2 (takeCase row_4_2_1_3 (takeCase row_4_2_1_4 (takeCase row_4_2_1_5 (capEnd (by decide)))))))

private lemma row_4_2_2_1_1 : certified 179591657091 175668681216 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_4_2_2_1_2 : certified 5567341369821 5451218763984 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_4_2_2_1_3 : certified 172587582464451 168993271329792 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_2_2_1_4 : certified 5350215056397981 5238796900869840 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_2_2_1 : certified 5793279261 5489646288 [31, 41] := branch (takeCase row_4_2_2_1_1 (takeCase row_4_2_2_1_2 (takeCase row_4_2_2_1_3 (takeCase row_4_2_2_1_4 (capEnd (by decide))))))

private lemma row_4_2_2_2_1 : certified 4130608113093 4047699196352 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_4_2_2_2_2 : certified 128048851505883 125605165686798 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_2_2_2_3 : certified 3969514396682373 3893886626890624 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_2_2_2 : certified 133245423003 126490599886 [31, 41] := branch (takeCase row_4_2_2_2_1 (takeCase row_4_2_2_2_2 (takeCase row_4_2_2_2_3 (capEnd (by decide)))))

private lemma row_4_2_2_3_1 : certified 95003986601139 93104401044480 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_2_2_3_2 : certified 2945123584635309 2889145944911520 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_2_2_3 : certified 3064644729069 2909512532640 [31, 41] := branch (takeCase row_4_2_2_3_1 (takeCase row_4_2_2_3_2 (capEnd (by decide))))

private lemma row_4_2_2_4_1 : certified 2185091691826197 2141408543551424 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_2_2_4 : certified 70486828768587 66919016985982 [31, 41] := branch (takeCase row_4_2_2_4_1 (capEnd (by decide)))

private lemma row_4_2_2 : certified 251881707 228735262 [23, 31, 41] := branch (takeCase row_4_2_2_1 (takeCase row_4_2_2_2 (takeCase row_4_2_2_3 (takeCase row_4_2_2_4 (capEnd (by decide))))))

private lemma row_4_2_3_1_1 : certified 3053058170547 2986939791360 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_4_2_3_1_2 : certified 94644803286957 92688475400640 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_2_3_1_3 : certified 2933988901895667 2873436079288320 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_2_3_1 : certified 98485747437 93341868480 [31, 41] := branch (takeCase row_4_2_3_1_1 (takeCase row_4_2_3_1_2 (takeCase row_4_2_3_1_3 (capEnd (by decide)))))

private lemma row_4_2_3_2_1 : certified 70220337922581 68824071025920 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_2_3_2_2 : certified 2176830475600011 2135696954023080 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_2_3_2 : certified 2265172191051 2150752219560 [31, 41] := branch (takeCase row_4_2_3_2_1 (takeCase row_4_2_3_2_2 (capEnd (by decide))))

private lemma row_4_2_3_3_1 : certified 1615067772219363 1583078089420800 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_2_3_3 : certified 52098960394173 49471190294400 [31, 41] := branch (takeCase row_4_2_3_3_1 (capEnd (by decide)))

private lemma row_4_2_3 : certified 4281989019 3889244520 [23, 31, 41] := branch (takeCase row_4_2_3_1 (takeCase row_4_2_3_2 (takeCase row_4_2_3_3 (capEnd (by decide)))))

private lemma row_4_2_4_1_1 : certified 51901988899299 50778548663808 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_2_4_1_2 : certified 1608961655878269 1575721838223792 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_2_4_1 : certified 1674257706429 1586829645744 [31, 41] := branch (takeCase row_4_2_4_1_1 (takeCase row_4_2_4_1_2 (capEnd (by decide))))

private lemma row_4_2_4_2_1 : certified 1193745744683877 1170022392128576 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_2_4_2 : certified 38507927247867 36563199754018 [31, 41] := branch (takeCase row_4_2_4_2_1 (capEnd (by decide)))

private lemma row_4_2_4 : certified 72793813323 66117901906 [23, 31, 41] := branch (takeCase row_4_2_4_1 (takeCase row_4_2_4_2 (capEnd (by decide))))

private lemma row_4_2_5_1_1 : certified 882333811288083 863235899495424 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_2_5_1 : certified 28462381009293 26976121859232 [31, 41] := branch (takeCase row_4_2_5_1_1 (capEnd (by decide)))

private lemma row_4_2_5 : certified 1237494826491 1124005077468 [23, 31, 41] := branch (takeCase row_4_2_5_1 (capEnd (by decide)))

private lemma row_4_2 : certified 871563 745066 [17, 23, 31, 41] := branch (takeCase row_4_2_1 (takeCase row_4_2_2 (takeCase row_4_2_3 (takeCase row_4_2_4 (takeCase row_4_2_5 (capEnd (by decide)))))))

private lemma row_4_3_1_1_1 : certified 116206366353 113375158272 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))))

private lemma row_4_3_1_1_2 : certified 3602397356943 3518172880128 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_4_3_1_1_3 : certified 111674318065233 109066902257664 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_3_1_1_4 : certified 3461903860022223 3381077512961280 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_3_1_1 : certified 3748592463 3542973696 [31, 41] := branch (takeCase row_4_3_1_1_1 (takeCase row_4_3_1_1_2 (takeCase row_4_3_1_1_3 (takeCase row_4_3_1_1_4 (capEnd (by decide))))))

private lemma row_4_3_1_2_1 : certified 2672746426119 2612352605184 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_4_3_1_2_2 : certified 82855139209689 81064566779616 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_3_1_2_3 : certified 2568509315500359 2513083206187008 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_3_1_2 : certified 86217626649 81636018912 [31, 41] := branch (takeCase row_4_3_1_2_1 (takeCase row_4_3_1_2_2 (takeCase row_4_3_1_2_3 (capEnd (by decide)))))

private lemma row_4_3_1_3_1 : certified 61473167800737 60088833884160 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_3_1_3_2 : certified 1905668201822847 1864631626467840 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_3_1_3 : certified 1983005412927 1877776058880 [31, 41] := branch (takeCase row_4_3_1_3_1 (takeCase row_4_3_1_3_2 (capEnd (by decide))))

private lemma row_4_3_1_4_1 : certified 1413882859416951 1382047903300608 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_3_1_4 : certified 45609124497321 43188996978144 [31, 41] := branch (takeCase row_4_3_1_4_1 (capEnd (by decide)))

private lemma row_4_3_1 : certified 162982281 147623904 [23, 31, 41] := branch (takeCase row_4_3_1_1 (takeCase row_4_3_1_2 (takeCase row_4_3_1_3 (takeCase row_4_3_1_4 (capEnd (by decide))))))

private lemma row_4_3_2_1_1 : certified 1975508228001 1933676310528 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_4_3_2_1_2 : certified 61240755068031 60004393011072 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_3_2_1_3 : certified 1898463407108961 1860196610727936 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_3_2_1 : certified 63726071871 60427384704 [31, 41] := branch (takeCase row_4_3_2_1_1 (takeCase row_4_3_2_1_2 (takeCase row_4_3_2_1_3 (capEnd (by decide)))))

private lemma row_4_3_2_2_1 : certified 45436689244023 44555124988416 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_3_2_2_2 : certified 1408537366564713 1382601222296784 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_3_2_2 : certified 1465699653033 1392347655888 [31, 41] := branch (takeCase row_4_3_2_2_1 (takeCase row_4_3_2_2_2 (capEnd (by decide))))

private lemma row_4_3_2_3_1 : certified 1045043852612529 1024848444579840 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_3_2_3 : certified 33711092019759 32026513893120 [31, 41] := branch (takeCase row_4_3_2_3_1 (capEnd (by decide)))

private lemma row_4_3_2 : certified 2770698777 2517807696 [23, 31, 41] := branch (takeCase row_4_3_2_1 (takeCase row_4_3_2_2 (takeCase row_4_3_2_3 (capEnd (by decide)))))

private lemma row_4_3_3_1_1 : certified 33583639876017 32878795898880 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_3_3_1_2 : certified 1041092836156527 1020270135237120 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_3_3_1 : certified 1083343221807 1027462371840 [31, 41] := branch (takeCase row_4_3_3_1_1 (takeCase row_4_3_3_1_2 (capEnd (by decide))))

private lemma row_4_3_3_2_1 : certified 772423717148391 757582255503360 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_3_3_2 : certified 24916894101561 23674445484480 [31, 41] := branch (takeCase row_4_3_3_2_1 (capEnd (by decide)))

private lemma row_4_3_3 : certified 47101879209 42810932160 [23, 31, 41] := branch (takeCase row_4_3_3_1 (takeCase row_4_3_3_2 (capEnd (by decide))))

private lemma row_4_3_4_1_1 : certified 570921877892289 558945828900864 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_3_4_1 : certified 18416834770719 17467057153152 [31, 41] := branch (takeCase row_4_3_4_1_1 (capEnd (by decide)))

private lemma row_4_3_4_2_1 : certified 13131203191522647 12879043474257408 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_3_4_2 : certified 423587199726537 402470108570544 [31, 41] := branch (takeCase row_4_3_4_2_1 (capEnd (by decide)))

private lemma row_4_3_4 : certified 800731946553 727794048048 [23, 31, 41] := branch (takeCase row_4_3_4_1 (takeCase row_4_3_4_2 (capEnd (by decide))))

private lemma row_4_3_5_1_1 : certified 9705671924168913 9502085389934592 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_3_5_1 : certified 313086191102223 296940168435456 [31, 41] := branch (takeCase row_4_3_5_1_1 (capEnd (by decide)))

private lemma row_4_3_5 : certified 13612443091401 12372507018144 [23, 31, 41] := branch (takeCase row_4_3_5_1 (capEnd (by decide)))

private lemma row_4_3 : certified 9587193 8201328 [17, 23, 31, 41] := branch (takeCase row_4_3_1 (takeCase row_4_3_2 (takeCase row_4_3_3 (takeCase row_4_3_4 (takeCase row_4_3_5 (capEnd (by decide)))))))

private lemma row_4_4_1_1_1 : certified 1278270029883 1247204183040 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_4_4_1_1_2 : certified 39626370926373 38702304804960 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_4_1_1_3 : certified 1228417498717563 1199810424084480 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_4_1_1 : certified 41234517093 38975130720 [31, 41] := branch (takeCase row_4_4_1_1_1 (takeCase row_4_4_1_1_2 (takeCase row_4_4_1_1_3 (capEnd (by decide)))))

private lemma row_4_4_1_2_1 : certified 29400210687309 28737663050880 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_4_1_2_2 : certified 911406531306579 891765606547620 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_4_1_2 : certified 948393893139 898051970340 [31, 41] := branch (takeCase row_4_4_1_2_1 (takeCase row_4_4_1_2_2 (capEnd (by decide))))

private lemma row_4_4_1_3_1 : certified 676204845808107 661018217011200 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_4_1_3 : certified 21813059542197 20656819281600 [31, 41] := branch (takeCase row_4_4_1_3_1 (capEnd (by decide)))

private lemma row_4_4_1 : certified 1792805091 1623963780 [23, 31, 41] := branch (takeCase row_4_4_1_1 (takeCase row_4_4_1_2 (takeCase row_4_4_1_3 (capEnd (by decide)))))

private lemma row_4_4_2_1_1 : certified 21730590508011 21271760232960 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_4_2_1_2 : certified 673648305748341 660089309729040 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_4_2_1 : certified 700986790581 664742507280 [31, 41] := branch (takeCase row_4_4_2_1_1 (takeCase row_4_4_2_1_2 (capEnd (by decide))))

private lemma row_4_4_2_2_1 : certified 499803581684253 490136808701120 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_4_2_2 : certified 16122696183363 15316775271910 [31, 41] := branch (takeCase row_4_4_2_2_1 (capEnd (by decide)))

private lemma row_4_4_2_3_1 : certified 11495482378737819 11274032923468800 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_4_2_3 : certified 370822012217349 352313528858400 [31, 41] := branch (takeCase row_4_4_2_3_1 (capEnd (by decide)))

private lemma row_4_4_2 : certified 30477686547 27697604470 [23, 31, 41] := branch (takeCase row_4_4_2_1 (takeCase row_4_4_2_2 (takeCase row_4_4_2_3 (capEnd (by decide)))))

private lemma row_4_4_3_1_1 : certified 369420038636187 361689213081600 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_4_3_1_2 : certified 11452021197721797 11223668393438400 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_4_3_1 : certified 11916775439877 11302787908800 [31, 41] := branch (takeCase row_4_4_3_1_1 (takeCase row_4_4_3_1_2 (capEnd (by decide))))

private lemma row_4_4_3_2_1 : certified 8496660888632301 8333922284755200 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_4_3_2 : certified 274085835117171 260435071398600 [31, 41] := branch (takeCase row_4_4_3_2_1 (capEnd (by decide)))

private lemma row_4_4_3 : certified 518120671299 470949496200 [23, 31, 41] := branch (takeCase row_4_4_3_1 (takeCase row_4_4_3_2 (capEnd (by decide))))

private lemma row_4_4_4_1_1 : certified 6280140656815179 6148785911508480 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_4_4_1 : certified 202585182477909 192149559734640 [31, 41] := branch (takeCase row_4_4_4_1_1 (capEnd (by decide)))

private lemma row_4_4_4 : certified 8808051412083 8006231655610 [23, 31, 41] := branch (takeCase row_4_4_4_1 (capEnd (by decide)))

private lemma row_4_4 : certified 105459123 90220210 [17, 23, 31, 41] := branch (takeCase row_4_4_1 (takeCase row_4_4_2 (takeCase row_4_4_3 (takeCase row_4_4_4 (capEnd (by decide))))))

private lemma row_4_5_1_1_1 : certified 14060970328713 13719323455488 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_5_1_1_2 : certified 435890080190103 425727755978112 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_5_1_1 : certified 453579688023 428728857984 [31, 41] := branch (takeCase row_4_5_1_1_1 (takeCase row_4_5_1_1_2 (capEnd (by decide))))

private lemma row_4_5_1_2_1 : certified 323402317560399 316116077953536 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_5_1_2_2 : certified 10025471844372369 9809477043995664 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_5_1_2 : certified 10432332824529 9878627436048 [31, 41] := branch (takeCase row_4_5_1_2_1 (takeCase row_4_5_1_2_2 (capEnd (by decide))))

private lemma row_4_5_1_3_1 : certified 7438253303889177 7271241431408640 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_5_1_3 : certified 239943654964167 227226294731520 [31, 41] := branch (takeCase row_4_5_1_3_1 (capEnd (by decide)))

private lemma row_4_5_1 : certified 19720856001 17863702416 [23, 31, 41] := branch (takeCase row_4_5_1_1 (takeCase row_4_5_1_2 (takeCase row_4_5_1_3 (capEnd (by decide)))))

private lemma row_4_5_2_1_1 : certified 239036495588121 233990683379712 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_5_2_1_2 : certified 7410131363231751 7261023393626688 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_5_2_1 : certified 7710854696391 7312208855616 [31, 41] := branch (takeCase row_4_5_2_1_1 (takeCase row_4_5_2_1_2 (capEnd (by decide))))

private lemma row_4_5_2_2_1 : certified 5497839398526783 5391535329540864 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_5_2_2 : certified 177349658016993 168485479048152 [31, 41] := branch (takeCase row_4_5_2_2_1 (capEnd (by decide)))

private lemma row_4_5_2 : certified 335254552017 304675368984 [23, 31, 41] := branch (takeCase row_4_5_2_1 (takeCase row_4_5_2_2 (capEnd (by decide))))

private lemma row_4_5_3_1_1 : certified 4063620424998057 3978603802091520 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_5_3_1 : certified 131084529838647 124331368815360 [31, 41] := branch (takeCase row_4_5_3_1_1 (capEnd (by decide)))

private lemma row_4_5_3 : certified 5699327384289 5180473700640 [23, 31, 41] := branch (takeCase row_4_5_3_1 (capEnd (by decide)))

private lemma row_4_5 : certified 1160050353 992427912 [17, 23, 31, 41] := branch (takeCase row_4_5_1 (takeCase row_4_5_2 (takeCase row_4_5_3 (capEnd (by decide)))))

private lemma row_4_6_1_1_1 : certified 154670673615843 150912635452416 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_6_1_1_2 : certified 4794790882091133 4683007718882784 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_6_1_1 : certified 4989376568253 4716019857888 [31, 41] := branch (takeCase row_4_6_1_1_1 (takeCase row_4_6_1_1_2 (capEnd (by decide))))

private lemma row_4_6_1_2_1 : certified 3557425493164389 3477278641882752 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_6_1_2 : certified 114755661069819 108664957558836 [31, 41] := branch (takeCase row_4_6_1_2_1 (capEnd (by decide)))

private lemma row_4_6_1 : certified 216929416011 196500827412 [23, 31, 41] := branch (takeCase row_4_6_1_1 (takeCase row_4_6_1_2 (capEnd (by decide))))

private lemma row_4_6_2_1_1 : certified 2629401451469331 2573898837993984 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_6_2_1 : certified 84819401660301 80434338687312 [31, 41] := branch (takeCase row_4_6_2_1_1 (capEnd (by decide)))

private lemma row_4_6_2 : certified 3687800072187 3351430778638 [23, 31, 41] := branch (takeCase row_4_6_2_1 (capEnd (by decide)))

private lemma row_4_6 : certified 12760553883 10916712634 [17, 23, 31, 41] := branch (takeCase row_4_6_1 (takeCase row_4_6_2 (capEnd (by decide))))

private lemma row_4_7_1_1_1 : certified 1701377409774273 1660039067418624 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_4_7_1_1 : certified 54883142250783 51876220856832 [31, 41] := branch (takeCase row_4_7_1_1_1 (capEnd (by decide)))

private lemma row_4_7_1 : certified 2386223576121 2161509202368 [23, 31, 41] := branch (takeCase row_4_7_1_1 (capEnd (by decide)))

private lemma row_4_7 : certified 140366092713 120083844576 [17, 23, 31, 41] := branch (takeCase row_4_7_1 (capEnd (by decide)))

private lemma row_4 : certified 7203 5602 [11, 17, 23, 31, 41] := branch (takeCase row_4_1 (takeCase row_4_2 (takeCase row_4_3 (takeCase row_4_4 (takeCase row_4_5 (takeCase row_4_6 (takeCase row_4_7 (capEnd (by decide)))))))))

private lemma row_5_1_1_1_1 : certified 6722682351 6505463808 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 756054804701 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 4133223862729613 (by decide)) (capEnd (by decide))))))

private lemma row_5_1_1_1_2 : certified 208403152881 201872673792 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 63639496339331 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))

private lemma row_5_1_1_1_3 : certified 6460497739311 6258256183296 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 2552239044418589 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))

private lemma row_5_1_1_1_4 : certified 200275429918641 194006144977920 [41] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide))))

private lemma row_5_1_1_1_5 : certified 6208538327477871 6014190697611264 [41] := branch (takeCase (fun _ => quick 1029 (by decide)) (capEnd (by decide)))

private lemma row_5_1_1_1 : certified 216860721 203295744 [31, 41] := branch (takeCase row_5_1_1_1_1 (takeCase row_5_1_1_1_2 (takeCase row_5_1_1_1_3 (takeCase row_5_1_1_1_4 (takeCase row_5_1_1_1_5 (capEnd (by decide)))))))

private lemma row_5_1_1_2_1 : certified 154621694073 149896728576 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))))

private lemma row_5_1_1_2_2 : certified 4793272516263 4651482858624 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))))

private lemma row_5_1_1_2_3 : certified 148591448004153 144200652890112 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_5_1_1_2_4 : certified 4606334888128743 4470224923866240 [41] := branch (takeCase (fun _ => quick 1617 (by decide)) (capEnd (by decide)))

private lemma row_5_1_1_2 : certified 4987796583 4684272768 [31, 41] := branch (takeCase row_5_1_1_2_1 (takeCase row_5_1_1_2_2 (takeCase row_5_1_1_2_3 (takeCase row_5_1_1_2_4 (capEnd (by decide))))))

private lemma row_5_1_1_3_1 : certified 3556298963679 3447895818240 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 289716898123277 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))

private lemma row_5_1_1_3_2 : certified 110245267874049 106992517109760 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 11010465562235987 (by decide)) (capEnd (by decide))))

private lemma row_5_1_1_3_3 : certified 3417603304095519 3316875777146880 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_5_1_1_3 : certified 114719321409 107746744320 [31, 41] := branch (takeCase row_5_1_1_3_1 (takeCase row_5_1_1_3_2 (takeCase row_5_1_1_3_3 (capEnd (by decide)))))

private lemma row_5_1_1_4_1 : certified 81794876164617 79301874880512 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 21515849023202683 (by decide)) (capEnd (by decide))))

private lemma row_5_1_1_4_2 : certified 2535641161103127 2460836304885888 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_5_1_1_4 : certified 2638544392407 2478183590016 [31, 41] := branch (takeCase row_5_1_1_4_1 (takeCase row_5_1_1_4_2 (capEnd (by decide))))

private lemma row_5_1_1_5_1 : certified 1881282151786191 1823943393312768 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_5_1_1_5 : certified 60686521025361 56998231041024 [31, 41] := branch (takeCase row_5_1_1_5_1 (capEnd (by decide)))

private lemma row_5_1_1 : certified 9428727 8470656 [23, 31, 41] := branch (takeCase row_5_1_1_1 (takeCase row_5_1_1_2 (takeCase row_5_1_1_3 (takeCase row_5_1_1_4 (takeCase row_5_1_1_5 (capEnd (by decide)))))))

private lemma row_5_1_2_1_1 : certified 114285599967 110954299392 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 61766762465293 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 62086622814519229 (by decide)) (capEnd (by decide))))))

private lemma row_5_1_2_1_2 : certified 3542853598977 3443050603008 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 429243816590419 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))

private lemma row_5_1_2_1_3 : certified 109828461568287 106738036015104 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 53090077400229709 (by decide)) (capEnd (by decide))))

private lemma row_5_1_2_1_4 : certified 3404682308616897 3308882583790080 [41] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_5_1_2_1 : certified 3686632257 3467321856 [31, 41] := branch (takeCase row_5_1_2_1_1 (takeCase row_5_1_2_1_2 (takeCase row_5_1_2_1_3 (takeCase row_5_1_2_1_4 (capEnd (by decide))))))

private lemma row_5_1_2_2_1 : certified 2628568799241 2556571981824 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))))

private lemma row_5_1_2_2_2 : certified 81485632776471 79333624310976 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_5_1_2_2_3 : certified 2526054616070601 2459422246514688 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_5_1_2_2 : certified 84792541911 79892874432 [31, 41] := branch (takeCase row_5_1_2_2_1 (takeCase row_5_1_2_2_2 (takeCase row_5_1_2_2_3 (capEnd (by decide)))))

private lemma row_5_1_2_3_1 : certified 60457082382543 58805778677760 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 29325910620449341 (by decide)) (capEnd (by decide))))

private lemma row_5_1_2_3_2 : certified 1874169553858833 1824816819594240 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_5_1_2_3 : certified 1950228463953 1837680583680 [31, 41] := branch (takeCase row_5_1_2_3_1 (takeCase row_5_1_2_3_2 (capEnd (by decide))))

private lemma row_5_1_2_4_1 : certified 1390512894798489 1352537532684288 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_5_1_2_4 : certified 44855254670919 42266797896384 [31, 41] := branch (takeCase row_5_1_2_4_1 (capEnd (by decide)))

private lemma row_5_1_2 : certified 160288359 144471744 [23, 31, 41] := branch (takeCase row_5_1_2_1 (takeCase row_5_1_2_2 (takeCase row_5_1_2_3 (takeCase row_5_1_2_4 (capEnd (by decide))))))

private lemma row_5_1_3_1_1 : certified 1942855199439 1886584504320 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 551514805666877 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))

private lemma row_5_1_3_1_2 : certified 60228511182609 58543075399680 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 8014273839163427 (by decide)) (capEnd (by decide))))

private lemma row_5_1_3_1_3 : certified 1867083846660879 1814894293155840 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_5_1_3_1 : certified 62672748369 58955765760 [31, 41] := branch (takeCase row_5_1_3_1_1 (takeCase row_5_1_3_1_2 (takeCase row_5_1_3_1_3 (capEnd (by decide)))))

private lemma row_5_1_3_2_1 : certified 44685669587097 43470051287040 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_5_1_3_2_2 : certified 1385255757200007 1348930029000960 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_5_1_3_2 : certified 1441473212487 1358439102720 [31, 41] := branch (takeCase row_5_1_3_2_1 (takeCase row_5_1_3_2_2 (capEnd (by decide))))

private lemma row_5_1_3_3_1 : certified 1027770400503231 999889787289600 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_5_1_3_3 : certified 33153883887201 31246555852800 [31, 41] := branch (takeCase row_5_1_3_3_1 (capEnd (by decide)))

private lemma row_5_1_3 : certified 2724902103 2456490240 [23, 31, 41] := branch (takeCase row_5_1_3_1 (takeCase row_5_1_3_2 (takeCase row_5_1_3_3 (capEnd (by decide)))))

private lemma row_5_1_4_1_1 : certified 33028538390463 32072297988096 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 329966677978477 (by decide)) (capEnd (by decide))))

private lemma row_5_1_4_1_2 : certified 1023884690104353 995243496943104 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_5_1_4_1 : certified 1065436722273 1002259312128 [31, 41] := branch (takeCase row_5_1_4_1_1 (takeCase row_5_1_4_1_2 (capEnd (by decide))))

private lemma row_5_1_4_2_1 : certified 759656382980649 738999199475712 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_5_1_4_2 : certified 24505044612279 23093724983616 [31, 41] := branch (takeCase row_5_1_4_2_1 (capEnd (by decide)))

private lemma row_5_1_4 : certified 46323335751 41760804672 [23, 31, 41] := branch (takeCase row_5_1_4_1 (takeCase row_5_1_4_2 (capEnd (by decide))))

private lemma row_5_1_5_1_1 : certified 561485152637871 545229427212288 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_5_1_5_1 : certified 18112424278641 17038419600384 [31, 41] := branch (takeCase row_5_1_5_1_1 (capEnd (by decide)))

private lemma row_5_1_5_2_1 : certified 12914158510671033 12562994718683136 [41] := branch (takeCase (fun _ => quick 1029 (by decide)) (capEnd (by decide)))

private lemma row_5_1_5_2 : certified 416585758408743 392593584958848 [31, 41] := branch (takeCase row_5_1_5_2_1 (capEnd (by decide)))

private lemma row_5_1_5 : certified 787496707767 709934150016 [23, 31, 41] := branch (takeCase row_5_1_5_1 (takeCase row_5_1_5_2 (capEnd (by decide))))

private lemma row_5_1_6_1_1 : certified 9545247594843807 9268900624023552 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_5_1_6_1 : certified 307911212736897 289653144500736 [31, 41] := branch (takeCase row_5_1_6_1_1 (capEnd (by decide)))

private lemma row_5_1_6 : certified 13387444032039 12068881020864 [23, 31, 41] := branch (takeCase row_5_1_6_1 (capEnd (by decide)))

private lemma row_5_1 : certified 554631 470592 [17, 23, 31, 41] := branch (takeCase row_5_1_1 (takeCase row_5_1_2 (takeCase row_5_1_3 (takeCase row_5_1_4 (takeCase row_5_1_5 (takeCase row_5_1_6 (capEnd (by decide))))))))

private lemma row_5_2_1_1_1 : certified 73949505861 72102223872 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))))

private lemma row_5_2_1_1_2 : certified 2292434681691 2237422134528 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_5_2_1_1_3 : certified 71065475132421 69362339364864 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_5_2_1_1_4 : certified 2203029729105051 2150234773505280 [41] := branch (takeCase (fun _ => quick 1617 (by decide)) (capEnd (by decide)))

private lemma row_5_2_1_1 : certified 2385467931 2253194496 [31, 41] := branch (takeCase row_5_2_1_1_1 (takeCase row_5_2_1_1_2 (takeCase row_5_2_1_1_3 (takeCase row_5_2_1_1_4 (capEnd (by decide))))))

private lemma row_5_2_1_2_1 : certified 1700838634803 1661355408384 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_5_2_1_2_2 : certified 52725997678893 51553935016416 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_5_2_1_2_3 : certified 1634505928045683 1598223902865408 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_2_1_2 : certified 54865762413 51917356512 [31, 41] := branch (takeCase row_5_2_1_2_1 (takeCase row_5_2_1_2_2 (takeCase row_5_2_1_2_3 (capEnd (by decide)))))

private lemma row_5_2_1_3_1 : certified 39119288600469 38214178652160 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_5_2_1_3_2 : certified 1212697946614539 1185833731299840 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_2_1_3 : certified 1261912535499 1194193082880 [31, 41] := branch (takeCase row_5_2_1_3_1 (takeCase row_5_2_1_3_2 (capEnd (by decide))))

private lemma row_5_2_1_4_1 : certified 899743637810787 878929113259008 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_2_1_4 : certified 29023988316477 27466534789344 [31, 41] := branch (takeCase row_5_2_1_4_1 (capEnd (by decide)))

private lemma row_5_2_1 : certified 103715997 93883104 [23, 31, 41] := branch (takeCase row_5_2_1_1 (takeCase row_5_2_1_2 (takeCase row_5_2_1_3 (takeCase row_5_2_1_4 (capEnd (by decide))))))

private lemma row_5_2_2_1_1 : certified 1257141599637 1229743484928 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_5_2_2_1_2 : certified 38971389588747 38160477516672 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_5_2_2_1_3 : certified 1208113077251157 1183013232500736 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_2_2_1 : certified 40552954827 38429483904 [31, 41] := branch (takeCase row_5_2_2_1_1 (takeCase row_5_2_2_1_2 (takeCase row_5_2_2_1_3 (capEnd (by decide)))))

private lemma row_5_2_2_2_1 : certified 28914256791651 28335339465216 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_5_2_2_2_2 : certified 896341960541181 879281002779984 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_2_2_2 : certified 932717961021 885479358288 [31, 41] := branch (takeCase row_5_2_2_2_1 (takeCase row_5_2_2_2_2 (capEnd (by decide))))

private lemma row_5_2_2_3_1 : certified 665027906207973 651764047011840 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_2_2_3 : certified 21452513103483 20367626469120 [31, 41] := branch (takeCase row_5_2_2_3_1 (capEnd (by decide)))

private lemma row_5_2_2 : certified 1763171949 1601228496 [23, 31, 41] := branch (takeCase row_5_2_2_1 (takeCase row_5_2_2_2 (takeCase row_5_2_2_3 (capEnd (by decide)))))

private lemma row_5_2_3_1_1 : certified 21371407193829 20909644922880 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_5_2_3_1_2 : certified 662513623008699 648852419013120 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_2_3_1 : certified 689400232059 653426403840 [31, 41] := branch (takeCase row_5_2_3_1_1 (takeCase row_5_2_3_1_2 (capEnd (by decide))))

private lemma row_5_2_3_2_1 : certified 491542365458067 481793068431360 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_2_3_2 : certified 15856205337357 15056033388480 [31, 41] := branch (takeCase row_5_2_3_2_1 (capEnd (by decide)))

private lemma row_5_2_3_3_1 : certified 11305474405535541 11082111809126400 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_2_3_3 : certified 364692722759211 346315994035200 [31, 41] := branch (takeCase row_5_2_3_3_1 (capEnd (by decide)))

private lemma row_5_2_3 : certified 29973923133 27226100160 [23, 31, 41] := branch (takeCase row_5_2_3_1 (takeCase row_5_2_3_2 (takeCase row_5_2_3_3 (capEnd (by decide)))))

private lemma row_5_2_4_1_1 : certified 363313922295093 355467969368064 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_2_4_1_2 : certified 11262731591147883 11030615424452736 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_2_4_1 : certified 11719803945003 11108374042752 [31, 41] := branch (takeCase row_5_2_4_1_1 (takeCase row_5_2_4_1_2 (capEnd (by decide))))

private lemma row_5_2_4_2_1 : certified 8356220212787139 8190574460855808 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_2_4_2 : certified 269555490735069 255955451901744 [31, 41] := branch (takeCase row_5_2_4_2_1 (capEnd (by decide)))

private lemma row_5_2_4 : certified 509556693261 462848918448 [23, 31, 41] := branch (takeCase row_5_2_4_1 (takeCase row_5_2_4_2 (capEnd (by decide))))

private lemma row_5_2_5_1_1 : certified 6176336679016581 6042959484936192 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_2_5_1 : certified 199236667065051 188842483904256 [31, 41] := branch (takeCase row_5_2_5_1_1 (capEnd (by decide)))

private lemma row_5_2_5 : certified 8662463785437 7868436829344 [23, 31, 41] := branch (takeCase row_5_2_5_1 (capEnd (by decide)))

private lemma row_5_2 : certified 6100941 5215728 [17, 23, 31, 41] := branch (takeCase row_5_2_1 (takeCase row_5_2_2 (takeCase row_5_2_3 (takeCase row_5_2_4 (takeCase row_5_2_5 (capEnd (by decide)))))))

private lemma row_5_3_1_1_1 : certified 813444564471 793666584576 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_5_3_1_1_2 : certified 25216781498601 24628466202624 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_5_3_1_1_3 : certified 781720226456631 763507254362112 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_3_1_1 : certified 26240147241 24802080768 [31, 41] := branch (takeCase row_5_3_1_1_1 (takeCase row_5_3_1_1_2 (takeCase row_5_3_1_1_3 (capEnd (by decide)))))

private lemma row_5_3_1_2_1 : certified 18709224982833 18287400886272 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_5_3_1_2_2 : certified 579985974467823 567480908752128 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_3_1_2 : certified 603523386543 571481277696 [31, 41] := branch (takeCase row_5_3_1_2_1 (takeCase row_5_3_1_2_2 (capEnd (by decide))))

private lemma row_5_3_1_3_1 : certified 430312174605159 420643289825280 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_3_1_3 : certified 13881037890489 13145102807040 [31, 41] := branch (takeCase row_5_3_1_3_1 (capEnd (by decide)))

private lemma row_5_3_1_4_1 : certified 9897180015918657 9674828735422464 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_3_1_4 : certified 319263871481247 302338397981952 [31, 41] := branch (takeCase row_5_3_1_4_1 (capEnd (by decide)))

private lemma row_5_3_1 : certified 1140875967 1033420032 [23, 31, 41] := branch (takeCase row_5_3_1_1 (takeCase row_5_3_1_2 (takeCase row_5_3_1_3 (takeCase row_5_3_1_4 (capEnd (by decide))))))

private lemma row_5_3_2_1_1 : certified 13828557596007 13536424525824 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_5_3_2_1_2 : certified 428685285476217 420052173566976 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_3_2_1 : certified 446082503097 423013266432 [31, 41] := branch (takeCase row_5_3_2_1_1 (takeCase row_5_3_2_1_2 (capEnd (by decide))))

private lemma row_5_3_2_2_1 : certified 318056824708161 311901781782528 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_5_3_2_2_2 : certified 9859761565952991 9678702165939072 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_3_2_2 : certified 10259897571231 9746930680704 [31, 41] := branch (takeCase row_5_3_2_2_1 (takeCase row_5_3_2_2_2 (capEnd (by decide))))

private lemma row_5_3_2_3_1 : certified 7315306968287703 7174304998686720 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_3_2_3 : certified 235977644138313 224197031208960 [31, 41] := branch (takeCase row_5_3_2_3_1 (capEnd (by decide)))

private lemma row_5_3_2 : certified 19394891439 17625552768 [23, 31, 41] := branch (takeCase row_5_3_2_1 (takeCase row_5_3_2_2 (takeCase row_5_3_2_3 (capEnd (by decide)))))

private lemma row_5_3_3_1_1 : certified 235085479132119 230163309527040 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_5_3_3_1_2 : certified 7287649853095689 7142255198760960 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_3_3_1 : certified 7583402552649 7192603422720 [31, 41] := branch (takeCase row_5_3_3_1_1 (takeCase row_5_3_3_1_2 (capEnd (by decide))))

private lemma row_5_3_3_2_1 : certified 5406966020038737 5303346257018880 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_3_3_2 : certified 174418258710927 165729570531840 [31, 41] := branch (takeCase row_5_3_3_2_1 (capEnd (by decide)))

private lemma row_5_3_3 : certified 329713154463 299691809280 [23, 31, 41] := branch (takeCase row_5_3_3_1 (takeCase row_5_3_3_2 (capEnd (by decide))))

private lemma row_5_3_4_1_1 : certified 3996453145246023 3912820354547712 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_3_4_1 : certified 128917843395033 122275636079616 [31, 41] := branch (takeCase row_5_3_4_1_1 (capEnd (by decide)))

private lemma row_5_3_4 : certified 5605123625871 5094818169984 [23, 31, 41] := branch (takeCase row_5_3_4_1 (capEnd (by decide)))

private lemma row_5_3 : certified 67110351 57412224 [17, 23, 31, 41] := branch (takeCase row_5_3_1 (takeCase row_5_3_2 (takeCase row_5_3_3 (takeCase row_5_3_4 (capEnd (by decide))))))

private lemma row_5_4_1_1_1 : certified 8947890209181 8730874552320 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_5_4_1_1_2 : certified 277384596484611 270929950951680 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_5_4_1_1_3 : certified 8598922491022941 8399101319331840 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_4_1_1 : certified 288641619651 272839829760 [31, 41] := branch (takeCase row_5_4_1_1_1 (takeCase row_5_4_1_1_2 (takeCase row_5_4_1_1_3 (capEnd (by decide)))))

private lemma row_5_4_1_2_1 : certified 205801474811163 201173901143040 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_5_4_1_2_2 : certified 6379845719146053 6242677619844960 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_4_1_2 : certified 6638757251973 6286684410720 [31, 41] := branch (takeCase row_5_4_1_2_1 (takeCase row_5_4_1_2_2 (capEnd (by decide))))

private lemma row_5_4_1_3_1 : certified 4733433920656749 4627363512729600 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_4_1_3 : certified 152691416795379 144605109772800 [31, 41] := branch (takeCase row_5_4_1_3_1 (capEnd (by decide)))

private lemma row_5_4_1 : certified 12549635637 11368326240 [23, 31, 41] := branch (takeCase row_5_4_1_1 (takeCase row_5_4_1_2 (takeCase row_5_4_1_3 (capEnd (by decide)))))

private lemma row_5_4_2_1_1 : certified 152114133556077 148909915975680 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_5_4_2_1_2 : certified 4715538140238387 4620860830120320 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_4_2_1 : certified 4906907534067 4653434874240 [31, 41] := branch (takeCase row_5_4_2_1_1 (takeCase row_5_4_2_1_2 (capEnd (by decide))))

private lemma row_5_4_2_2_1 : certified 3498625071789771 3431132647272960 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_4_2_2 : certified 112858873283541 107222895227280 [31, 41] := branch (takeCase row_5_4_2_2_1 (capEnd (by decide)))

private lemma row_5_4_2 : certified 213343805829 193893119760 [23, 31, 41] := branch (takeCase row_5_4_2_1 (takeCase row_5_4_2_2 (capEnd (by decide))))

private lemma row_5_4_3_1_1 : certified 2585940270453309 2531953620172800 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_4_3_1 : certified 83417428079139 79123550630400 [31, 41] := branch (takeCase row_5_4_3_1_1 (capEnd (by decide)))

private lemma row_5_4_3 : certified 3626844699093 3296814609600 [23, 31, 41] := branch (takeCase row_5_4_3_1 (capEnd (by decide)))

private lemma row_5_4 : certified 738213861 631573680 [17, 23, 31, 41] := branch (takeCase row_5_4_1 (takeCase row_5_4_2 (takeCase row_5_4_3 (capEnd (by decide)))))

private lemma row_5_5_1_1_1 : certified 98426792300991 96040162197504 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_5_5_1_1_2 : certified 3051230561330721 2980246283191296 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_5_1_1 : certified 3175057816161 3001255068672 [31, 41] := branch (takeCase row_5_5_1_1_1 (takeCase row_5_5_1_1_2 (capEnd (by decide))))

private lemma row_5_5_1_2_1 : certified 2263816222922793 2212925403967488 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_5_1_2 : certified 73026329771703 69153918873984 [31, 41] := branch (takeCase row_5_5_1_2_1 (capEnd (by decide)))

private lemma row_5_5_1 : certified 138045992007 125052294528 [23, 31, 41] := branch (takeCase row_5_5_1_1 (takeCase row_5_5_1_2 (capEnd (by decide))))

private lemma row_5_5_2_1_1 : certified 1673255469116847 1638018321924096 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_5_2_1 : certified 53975982874737 51188072560128 [31, 41] := branch (takeCase row_5_5_2_1_1 (capEnd (by decide)))

private lemma row_5_5_2 : certified 2346781864119 2132836356672 [23, 31, 41] := branch (takeCase row_5_5_2_1 (capEnd (by decide)))

private lemma row_5_5 : certified 8120352471 6947349696 [17, 23, 31, 41] := branch (takeCase row_5_5_1 (takeCase row_5_5_2 (capEnd (by decide))))

private lemma row_5_6_1_1_1 : certified 1082694715310901 1056442326294528 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_5_6_1_1 : certified 34925635977771 33013822696704 [31, 41] := branch (takeCase row_5_6_1_1_1 (capEnd (by decide)))

private lemma row_5_6_1 : certified 1518505912077 1375575945696 [23, 31, 41] := branch (takeCase row_5_6_1_1 (capEnd (by decide)))

private lemma row_5_6 : certified 89323877181 76420885872 [17, 23, 31, 41] := branch (takeCase row_5_6_1 (capEnd (by decide)))

private lemma row_5_7_1_1_1 : certified 11909641868419911 11620866131361792 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_5_7_1_1 : certified 384181995755481 363152066605056 [31, 41] := branch (takeCase row_5_7_1_1_1 (capEnd (by decide)))

private lemma row_5_7_1 : certified 16703565032847 15131336108544 [23, 31, 41] := branch (takeCase row_5_7_1_1 (capEnd (by decide)))

private lemma row_5_7 : certified 982562648991 840629783808 [17, 23, 31, 41] := branch (takeCase row_5_7_1 (capEnd (by decide)))

private lemma row_5 : certified 50421 39216 [11, 17, 23, 31, 41] := branch (takeCase row_5_1 (takeCase row_5_2 (takeCase row_5_3 (takeCase row_5_4 (takeCase row_5_5 (takeCase row_5_6 (takeCase row_5_7 (capEnd (by decide)))))))))

private lemma row_6_1_1_1_1 : certified 47058776457 45538578432 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 4904532831995 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 33682044473289419 (by decide)) (capEnd (by decide))))))

private lemma row_6_1_1_1_2 : certified 1458822070167 1413119011968 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 157769648396453 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))

private lemma row_6_1_1_1_3 : certified 45223484175177 43808112451584 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 19334663628313019 (by decide)) (capEnd (by decide))))

private lemma row_6_1_1_1_4 : certified 1401928009430487 1358052909079680 [41] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_6_1_1_1 : certified 1518025047 1423080576 [31, 41] := branch (takeCase row_6_1_1_1_1 (takeCase row_6_1_1_1_2 (takeCase row_6_1_1_1_3 (takeCase row_6_1_1_1_4 (capEnd (by decide))))))

private lemma row_6_1_1_2_1 : certified 1082351858511 1049284744704 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))))

private lemma row_6_1_1_2_2 : certified 33552907613841 32560617234096 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_6_1_1_2_3 : certified 1040140136029071 1009411924405248 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_6_1_1_2 : certified 34914576081 32790148272 [31, 41] := branch (takeCase row_6_1_1_2_1 (takeCase row_6_1_1_2_2 (takeCase row_6_1_1_2_3 (capEnd (by decide)))))

private lemma row_6_1_1_3_1 : certified 24894092745753 24135446568960 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 8263193397810251 (by decide)) (capEnd (by decide))))

private lemma row_6_1_1_3_2 : certified 771716875118343 748953076343040 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_6_1_1_3 : certified 803035249863 754232705280 [31, 41] := branch (takeCase row_6_1_1_3_1 (takeCase row_6_1_1_3_2 (capEnd (by decide))))

private lemma row_6_1_1_4_1 : certified 572564133152319 555117168526848 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_6_1_1_4 : certified 18469810746849 17347411516464 [31, 41] := branch (takeCase row_6_1_1_4_1 (capEnd (by decide)))

private lemma row_6_1_1_5_1 : certified 13168975062503337 12767696773558272 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_6_1_1_5 : certified 424805647177527 398990524173696 [31, 41] := branch (takeCase row_6_1_1_5_1 (capEnd (by decide)))

private lemma row_6_1_1 : certified 66001089 59295024 [23, 31, 41] := branch (takeCase row_6_1_1_1 (takeCase row_6_1_1_2 (takeCase row_6_1_1_3 (takeCase row_6_1_1_4 (takeCase row_6_1_1_5 (capEnd (by decide)))))))

private lemma row_6_1_2_1_1 : certified 799999199769 776685754368 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 195505740425803 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))

private lemma row_6_1_2_1_2 : certified 24799975192839 24101529815232 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 13111603056275029 (by decide)) (capEnd (by decide))))

private lemma row_6_1_2_1_3 : certified 768799230978009 747171695702016 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_6_1_2_1 : certified 25806425799 24271429824 [31, 41] := branch (takeCase row_6_1_2_1_1 (takeCase row_6_1_2_1_2 (takeCase row_6_1_2_1_3 (capEnd (by decide)))))

private lemma row_6_1_2_2_1 : certified 18399981594687 17896134256896 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_6_1_2_2_2 : certified 570399429435297 555339416159304 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_6_1_2_2 : certified 593547793377 559254195528 [31, 41] := branch (takeCase row_6_1_2_2_1 (takeCase row_6_1_2_2_2 (capEnd (by decide))))

private lemma row_6_1_2_3_1 : certified 423199576677801 411643449815040 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_6_1_2_3_2 : certified 13119186877011831 12773810802072960 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_6_1_2_3 : certified 13651599247671 12863857806720 [31, 41] := branch (takeCase row_6_1_2_3_1 (takeCase row_6_1_2_3_2 (capEnd (by decide))))

private lemma row_6_1_2_4_1 : certified 9733590263589423 9467831707652352 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_6_1_2_4 : certified 313986782696433 295869740864136 [31, 41] := branch (takeCase row_6_1_2_4_1 (capEnd (by decide)))

private lemma row_6_1_2 : certified 1122018513 1011309576 [23, 31, 41] := branch (takeCase row_6_1_2_1 (takeCase row_6_1_2_2 (takeCase row_6_1_2_3 (takeCase row_6_1_2_4 (capEnd (by decide))))))

private lemma row_6_1_3_1_1 : certified 13599986396073 13206187745280 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 1920595013247131 (by decide)) (capEnd (by decide))))

private lemma row_6_1_3_1_2 : certified 421599578278263 409804513470720 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_6_1_3_1_3 : certified 13069586926626153 12704352610959360 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_6_1_3_1 : certified 438709238583 412693367040 [31, 41] := branch (takeCase row_6_1_3_1_1 (takeCase row_6_1_3_1_2 (takeCase row_6_1_3_1_3 (capEnd (by decide)))))

private lemma row_6_1_3_2_1 : certified 312799687109679 304292575964160 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_6_1_3_2_2 : certified 9696790300400049 9442578997887840 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_6_1_3_2 : certified 10090312487409 9509142998880 [31, 41] := branch (takeCase row_6_1_3_2_1 (takeCase row_6_1_3_2_2 (capEnd (by decide))))

private lemma row_6_1_3_3_1 : certified 7194392803522617 6999279504998400 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_6_1_3_3 : certified 232077187210407 218727484531200 [31, 41] := branch (takeCase row_6_1_3_3_1 (capEnd (by decide)))

private lemma row_6_1_3 : certified 19074314721 17195556960 [23, 31, 41] := branch (takeCase row_6_1_3_1 (takeCase row_6_1_3_2 (takeCase row_6_1_3_3 (capEnd (by decide)))))

private lemma row_6_1_4_1_1 : certified 231199768733241 224507721590784 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 69534585203315179 (by decide)) (capEnd (by decide))))

private lemma row_6_1_4_1_2 : certified 7167192830730471 6966755235614016 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_6_1_4_1 : certified 7458057055911 7015866299712 [31, 41] := branch (takeCase row_6_1_4_1_1 (takeCase row_6_1_4_1_2 (capEnd (by decide))))

private lemma row_6_1_4_2_1 : certified 5317594680864543 5173032084987648 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_6_1_4_2 : certified 171535312285953 161657252655864 [31, 41] := branch (takeCase row_6_1_4_2_1 (capEnd (by decide)))

private lemma row_6_1_4 : certified 324263350257 292327762488 [23, 31, 41] := branch (takeCase row_6_1_4_1 (takeCase row_6_1_4_2 (capEnd (by decide))))

private lemma row_6_1_5_1_1 : certified 3930396068465097 3816633796964352 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_6_1_5_1 : certified 126786969950487 119269806155136 [31, 41] := branch (takeCase row_6_1_5_1_1 (capEnd (by decide)))

private lemma row_6_1_5 : certified 5512476954369 4969575256464 [23, 31, 41] := branch (takeCase row_6_1_5_1 (capEnd (by decide)))

private lemma row_6_1 : certified 3882417 3294168 [17, 23, 31, 41] := branch (takeCase row_6_1_1 (takeCase row_6_1_2 (takeCase row_6_1_3 (takeCase row_6_1_4 (takeCase row_6_1_5 (capEnd (by decide)))))))

private lemma row_6_2_1_1_1 : certified 517646541027 504719244288 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))))

private lemma row_6_2_1_1_2 : certified 16047042771837 15662069049312 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_6_2_1_1_3 : certified 497458325926947 485539913005056 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_6_2_1_1 : certified 16698275517 15772476384 [31, 41] := branch (takeCase row_6_2_1_1_1 (takeCase row_6_2_1_1_2 (takeCase row_6_2_1_1_3 (capEnd (by decide)))))

private lemma row_6_2_1_2_1 : certified 11905870443621 11629572587136 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_6_2_1_2_2 : certified 369081983752251 360880174344564 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_2_1_2_3 : certified 11441541496319781 11187648828824832 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_2_1_2 : certified 384060336891 363424143348 [31, 41] := branch (takeCase row_6_2_1_2_1 (takeCase row_6_2_1_2_2 (takeCase row_6_2_1_2_3 (capEnd (by decide)))))

private lemma row_6_2_1_3_1 : certified 273835020203283 267501199472640 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_6_2_1_3_2 : certified 8488885626301773 8300896596135360 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_2_1_3 : certified 8833387748493 8359412483520 [31, 41] := branch (takeCase row_6_2_1_3_1 (takeCase row_6_2_1_3_2 (capEnd (by decide))))

private lemma row_6_2_1_4_1 : certified 6298205464675509 6152548617839232 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_2_1_4 : certified 203167918215339 192267144307476 [31, 41] := branch (takeCase row_6_2_1_4_1 (capEnd (by decide)))

private lemma row_6_2_1 : certified 726011979 657186516 [23, 31, 41] := branch (takeCase row_6_2_1_1 (takeCase row_6_2_1_2 (takeCase row_6_2_1_3 (takeCase row_6_2_1_4 (capEnd (by decide))))))

private lemma row_6_2_2_1_1 : certified 8799991197459 8608267110912 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_6_2_2_1_2 : certified 272799727121229 267125288785488 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_6_2_2_1_3 : certified 8456791540758099 8281152960697344 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_2_2_1 : certified 283870683789 269008347216 [31, 41] := branch (takeCase row_6_2_2_1_1 (takeCase row_6_2_2_1_2 (takeCase row_6_2_2_1_3 (capEnd (by decide)))))

private lemma row_6_2_2_2_1 : certified 202399797541557 198348821347264 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_6_2_2_2_2 : certified 6274393723788267 6155011862432286 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_2_2_2 : certified 6529025727147 6198400667102 [31, 41] := branch (takeCase row_6_2_2_2_1 (takeCase row_6_2_2_2_2 (capEnd (by decide))))

private lemma row_6_2_2_3_1 : certified 4655195343455811 4562381568783360 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_2_2_3 : certified 150167591724381 142574424024480 [31, 41] := branch (takeCase row_6_2_2_3_1 (capEnd (by decide)))

private lemma row_6_2_2 : certified 12342203643 11208681134 [23, 31, 41] := branch (takeCase row_6_2_2_1 (takeCase row_6_2_2_2 (takeCase row_6_2_2_3 (capEnd (by decide)))))

private lemma row_6_2_3_1_1 : certified 149599850356803 146368580843520 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_6_2_3_1_2 : certified 4637595361060893 4542000024300480 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_2_3_1 : certified 4825801624413 4574018151360 [31, 41] := branch (takeCase row_6_2_3_1_1 (takeCase row_6_2_3_1_2 (capEnd (by decide))))

private lemma row_6_2_3_2_1 : certified 3440796558206469 3372576050269440 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_2_3_2 : certified 110993437361499 105393001570920 [31, 41] := branch (takeCase row_6_2_3_2_1 (capEnd (by decide)))

private lemma row_6_2_3 : certified 209817461931 190584089640 [23, 31, 41] := branch (takeCase row_6_2_3_1 (takeCase row_6_2_3_2 (capEnd (by decide))))

private lemma row_6_2_4_1_1 : certified 2543197456065651 2488293914297856 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_2_4_1 : certified 82038627615021 77759184821808 [31, 41] := branch (takeCase row_6_2_4_1_1 (capEnd (by decide)))

private lemma row_6_2_4 : certified 3566896852827 3239966034242 [23, 31, 41] := branch (takeCase row_6_2_4_1 (capEnd (by decide)))

private lemma row_6_2 : certified 42706587 36510362 [17, 23, 31, 41] := branch (takeCase row_6_2_1 (takeCase row_6_2_2 (takeCase row_6_2_3 (takeCase row_6_2_4 (capEnd (by decide))))))

private lemma row_6_3_1_1_1 : certified 5694111951297 5555706568704 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_6_3_1_1_2 : certified 176517470490207 172400519460096 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_6_3_1_1_3 : certified 5472041585196417 5344589719093248 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_3_1_1 : certified 183681030687 173615830272 [31, 41] := branch (takeCase row_6_3_1_1_1 (takeCase row_6_3_1_1_2 (takeCase row_6_3_1_1_3 (capEnd (by decide)))))

private lemma row_6_3_1_2_1 : certified 130964574879831 128012738853888 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_6_3_1_2_2 : certified 4059901821274761 3972395302559712 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_3_1_2 : certified 4224663705801 4000398089184 [31, 41] := branch (takeCase row_6_3_1_2_1 (takeCase row_6_3_1_2_2 (capEnd (by decide))))

private lemma row_6_3_1_3_1 : certified 3012185222236113 2944524481413120 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_3_1_3 : certified 97167265233423 92016390044160 [31, 41] := branch (takeCase row_6_3_1_3_1 (capEnd (by decide)))

private lemma row_6_3_1 : certified 7986131769 7233992928 [23, 31, 41] := branch (takeCase row_6_3_1_1 (takeCase row_6_3_1_2 (takeCase row_6_3_1_3 (capEnd (by decide)))))

private lemma row_6_3_2_1_1 : certified 96799903172049 94755662032896 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_6_3_2_1_2 : certified 3000796998333519 2940386637458304 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_3_2_1 : certified 3122577521679 2961114438528 [31, 41] := branch (takeCase row_6_3_2_1_1 (takeCase row_6_3_2_1_2 (capEnd (by decide))))

private lemma row_6_3_2_2_1 : certified 2226397772957127 2183328379341312 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_3_2_2 : certified 71819282998617 68229011854416 [31, 41] := branch (takeCase row_6_3_2_2_1 (capEnd (by decide)))

private lemma row_6_3_2 : certified 135764240073 123379768272 [23, 31, 41] := branch (takeCase row_6_3_2_1 (takeCase row_6_3_2_2 (capEnd (by decide))))

private lemma row_6_3_3_1_1 : certified 1645598353924833 1611154904924160 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_3_3_1 : certified 53083817868543 50348590778880 [31, 41] := branch (takeCase row_6_3_3_1_1 (capEnd (by decide)))

private lemma row_6_3_3 : certified 2307992081241 2097857949120 [23, 31, 41] := branch (takeCase row_6_3_3_1 (capEnd (by decide)))

private lemma row_6_3 : certified 469772457 401888496 [17, 23, 31, 41] := branch (takeCase row_6_3_1 (takeCase row_6_3_2 (takeCase row_6_3_3 (capEnd (by decide)))))

private lemma row_6_4_1_1_1 : certified 62635231464267 61116567137280 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_6_4_1_1_2 : certified 1941692175392277 1896523473978720 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_4_1_1 : certified 2020491337557 1909892723040 [31, 41] := branch (takeCase row_6_4_1_1_1 (takeCase row_6_4_1_1_2 (capEnd (by decide))))

private lemma row_6_4_1_2_1 : certified 1440610323678141 1408227567788160 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_4_1_2 : certified 46471300763811 44007111493380 [31, 41] := branch (takeCase row_6_4_1_2_1 (capEnd (by decide)))

private lemma row_6_4_1 : certified 87847449459 79578863460 [23, 31, 41] := branch (takeCase row_6_4_1_1 (takeCase row_6_4_1_2 (capEnd (by decide))))

private lemma row_6_4_2_1_1 : certified 1064798934892539 1042377006174720 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_4_2_1 : certified 34348352738469 32574281442960 [31, 41] := branch (takeCase row_6_4_2_1_1 (capEnd (by decide)))

private lemma row_6_4_2 : certified 1493406640803 1357261726790 [23, 31, 41] := branch (takeCase row_6_4_2_1 (capEnd (by decide)))

private lemma row_6_4 : certified 5167497027 4421047970 [17, 23, 31, 41] := branch (takeCase row_6_4_1 (takeCase row_6_4_2 (capEnd (by decide))))

private lemma row_6_5_1_1_1 : certified 688987546106937 672286033391616 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_6_5_1_1 : certified 22225404713127 21008938543488 [31, 41] := branch (takeCase row_6_5_1_1_1 (capEnd (by decide)))

private lemma row_6_5_1 : certified 966321944049 875372439312 [23, 31, 41] := branch (takeCase row_6_5_1_1 (capEnd (by decide)))

private lemma row_6_5_2_1_1 : certified 11712788283817929 11466211791734784 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_5_2_1 : certified 377831880123159 358319118491712 [31, 41] := branch (takeCase row_6_5_2_1_1 (capEnd (by decide)))

private lemma row_6_5_2 : certified 16427473048833 14929963270488 [23, 31, 41] := branch (takeCase row_6_5_2_1 (capEnd (by decide)))

private lemma row_6_5 : certified 56842467297 48631802184 [17, 23, 31, 41] := branch (takeCase row_6_5_1 (takeCase row_6_5_2 (capEnd (by decide))))

private lemma row_6_6_1_1_1 : certified 7578863007176307 7395150162189312 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_6_6_1_1 : certified 244479451844397 231098442568416 [31, 41] := branch (takeCase row_6_6_1_1_1 (capEnd (by decide)))

private lemma row_6_6_1 : certified 10629541384539 9629101773684 [23, 31, 41] := branch (takeCase row_6_6_1_1 (capEnd (by decide)))

private lemma row_6_6 : certified 625267140267 534950098538 [17, 23, 31, 41] := branch (takeCase row_6_6_1 (capEnd (by decide)))

private lemma row_6 : certified 352947 274514 [11, 17, 23, 31, 41] := branch (takeCase row_6_1 (takeCase row_6_2 (takeCase row_6_3 (takeCase row_6_4 (takeCase row_6_5 (takeCase row_6_6 (capEnd (by decide))))))))

private lemma row_7_1_1_1_1 : certified 329411435199 318770380800 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 140586245321837 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))

private lemma row_7_1_1_1_2 : certified 10211754491169 9891843379200 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 4028983033981427 (by decide)) (capEnd (by decide))))

private lemma row_7_1_1_1_3 : certified 316564389226239 306657106329600 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 146591009468492717 (by decide)) (capEnd (by decide))))

private lemma row_7_1_1_1_4 : certified 9813496066013409 9506380257792000 [41] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_7_1_1_1 : certified 10626175329 9961574400 [31, 41] := branch (takeCase row_7_1_1_1_1 (takeCase row_7_1_1_1_2 (takeCase row_7_1_1_1_3 (takeCase row_7_1_1_1_4 (capEnd (by decide))))))

private lemma row_7_1_1_2_1 : certified 7576463009577 7345000857600 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))))

private lemma row_7_1_1_2_2 : certified 234870353296887 227924557862400 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_7_1_1_2_3 : certified 7280980952203497 7065890825011200 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_7_1_1_2 : certified 244402032567 229531276800 [31, 41] := branch (takeCase row_7_1_1_2_1 (takeCase row_7_1_1_2_2 (takeCase row_7_1_1_2_3 (capEnd (by decide)))))

private lemma row_7_1_1_3_1 : certified 174258649220271 168948301824000 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 59928140033437853 (by decide)) (capEnd (by decide))))

private lemma row_7_1_1_3_2 : certified 5402018125828401 5242676990976000 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_7_1_1_3 : certified 5621246749041 5279634432000 [31, 41] := branch (takeCase row_7_1_1_3_1 (takeCase row_7_1_1_3_2 (capEnd (by decide))))

private lemma row_7_1_1_4_1 : certified 4007948932066233 3885824224051200 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_7_1_1_4 : certified 129288675227943 121432007001600 [31, 41] := branch (takeCase row_7_1_1_4_1 (capEnd (by decide)))

private lemma row_7_1_1 : certified 462007623 415065600 [23, 31, 41] := branch (takeCase row_7_1_1_1 (takeCase row_7_1_1_2 (takeCase row_7_1_1_3 (takeCase row_7_1_1_4 (capEnd (by decide))))))

private lemma row_7_1_2_1_1 : certified 5599994398383 5436805939200 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 2186089575074461 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))

private lemma row_7_1_2_1_2 : certified 173599826349873 168710884300800 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 16092417090862531 (by decide)) (capEnd (by decide))))

private lemma row_7_1_2_1_3 : certified 5381594616846063 5230207313510400 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_7_1_2_1 : certified 180644980593 169900185600 [31, 41] := branch (takeCase row_7_1_2_1_1 (takeCase row_7_1_2_1_2 (takeCase row_7_1_2_1_3 (capEnd (by decide)))))

private lemma row_7_1_2_2_1 : certified 128799871162809 125273070182400 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_7_1_2_2_2 : certified 3992796006047079 3887379959097600 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_7_1_2_2 : certified 4154834553639 3914783443200 [31, 41] := branch (takeCase row_7_1_2_2_1 (takeCase row_7_1_2_2_2 (capEnd (by decide))))

private lemma row_7_1_2_3_1 : certified 2962397036744607 2881507147776000 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_7_1_2_3 : certified 95561194733697 90047098368000 [31, 41] := branch (takeCase row_7_1_2_3_1 (capEnd (by decide)))

private lemma row_7_1_2 : certified 7854129591 7079174400 [23, 31, 41] := branch (takeCase row_7_1_2_1 (takeCase row_7_1_2_2 (takeCase row_7_1_2_3 (capEnd (by decide)))))

private lemma row_7_1_3_1_1 : certified 95199904772511 92443410432000 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 1811019126992333 (by decide)) (capEnd (by decide))))

private lemma row_7_1_3_1_2 : certified 2951197047947841 2868634579968000 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_7_1_3_1 : certified 3070964670081 2888856576000 [31, 41] := branch (takeCase row_7_1_3_1_1 (takeCase row_7_1_3_1_2 (capEnd (by decide))))

private lemma row_7_1_3_2_1 : certified 2189597809767753 2130050248704000 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_7_1_3_2 : certified 70632187411863 66564070272000 [31, 41] := branch (takeCase row_7_1_3_2_1 (capEnd (by decide)))

private lemma row_7_1_3 : certified 133520203047 120369024000 [23, 31, 41] := branch (takeCase row_7_1_3_1 (takeCase row_7_1_3_2 (capEnd (by decide))))

private lemma row_7_1_4_1_1 : certified 1618398381132687 1571555686809600 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_7_1_4_1 : certified 52206399391377 49111115212800 [31, 41] := branch (takeCase row_7_1_4_1_1 (capEnd (by decide)))

private lemma row_7_1_4 : certified 2269843451799 2046296467200 [23, 31, 41] := branch (takeCase row_7_1_4_1 (capEnd (by decide)))

private lemma row_7_1 : certified 27176919 23059200 [17, 23, 31, 41] := branch (takeCase row_7_1_1 (takeCase row_7_1_2 (takeCase row_7_1_3 (takeCase row_7_1_4 (capEnd (by decide))))))

private lemma row_7_2_1_1_1 : certified 3623525787189 3533038387200 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))))

private lemma row_7_2_1_1_2 : certified 112329299402859 109634597452800 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_7_2_1_1_3 : certified 3482208281488629 3398782928486400 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_7_2_1_1 : certified 116887928619 110407449600 [31, 41] := branch (takeCase row_7_2_1_1_1 (takeCase row_7_2_1_1_2 (takeCase row_7_2_1_1_3 (capEnd (by decide)))))

private lemma row_7_2_1_2_1 : certified 83341093105347 81407092838400 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_7_2_1_2_2 : certified 2583573886265757 2526163849641600 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_7_2_1_2 : certified 2688422358237 2543971651200 [31, 41] := branch (takeCase row_7_2_1_2_1 (takeCase row_7_2_1_2_2 (capEnd (by decide))))

private lemma row_7_2_1_3_1 : certified 1916845141422981 1872510345216000 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_7_2_1_3 : certified 61833714239451 58515948288000 [31, 41] := branch (takeCase row_7_2_1_3_1 (capEnd (by decide)))

private lemma row_7_2_1 : certified 5082083853 4600310400 [23, 31, 41] := branch (takeCase row_7_2_1_1 (takeCase row_7_2_1_2 (takeCase row_7_2_1_3 (capEnd (by decide)))))

private lemma row_7_2_2_1_1 : certified 61599938382213 60257932492800 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_7_2_2_1_2 : certified 1909598089848603 1869878967667200 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_7_2_2_1 : certified 1987094786523 1883060390400 [31, 41] := branch (takeCase row_7_2_2_1_1 (takeCase row_7_2_2_1_2 (capEnd (by decide))))

private lemma row_7_2_2_2_1 : certified 1416798582790899 1388443194521600 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_7_2_2_2 : certified 45703180090029 43388849828800 [31, 41] := branch (takeCase row_7_2_2_2_1 (capEnd (by decide)))

private lemma row_7_2_2 : certified 86395425501 78460849600 [23, 31, 41] := branch (takeCase row_7_2_2_1 (takeCase row_7_2_2_2 (capEnd (by decide))))

private lemma row_7_2_3_1_1 : certified 1047198952497621 1024581132288000 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_7_2_3_1 : certified 33780611370891 32018160384000 [31, 41] := branch (takeCase row_7_2_3_1_1 (capEnd (by decide)))

private lemma row_7_2_3 : certified 1468722233517 1334090016000 [23, 31, 41] := branch (takeCase row_7_2_3_1 (capEnd (by decide)))

private lemma row_7_2 : certified 298946109 255572800 [17, 23, 31, 41] := branch (takeCase row_7_2_1 (takeCase row_7_2_2 (takeCase row_7_2_3 (capEnd (by decide)))))

private lemma row_7_3_1_1_1 : certified 39858783659079 38889986457600 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_7_3_1_1_2 : certified 1235622293431449 1206804892262400 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_7_3_1_1 : certified 1285767214809 1215312076800 [31, 41] := branch (takeCase row_7_3_1_1_1 (takeCase row_7_3_1_1_2 (capEnd (by decide))))

private lemma row_7_3_1_2_1 : certified 916752024158817 896090104627200 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_7_3_1_2 : certified 29572645940607 28002815769600 [31, 41] := branch (takeCase row_7_3_1_2_1 (capEnd (by decide)))

private lemma row_7_3_1 : certified 55902922383 50638003200 [23, 31, 41] := branch (takeCase row_7_3_1_1 (takeCase row_7_3_1_2 (capEnd (by decide))))

private lemma row_7_3_2_1_1 : certified 677599322204343 663290324582400 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_7_3_2_1 : certified 21858042651753 20727822643200 [31, 41] := branch (takeCase row_7_3_2_1_1 (capEnd (by decide)))

private lemma row_7_3_2 : certified 950349680511 863659276800 [23, 31, 41] := branch (takeCase row_7_3_2_1 (capEnd (by decide)))

private lemma row_7_3_3_1_1 : certified 11519188477473831 11278096072704000 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_7_3_3_1 : certified 371586725079801 352440502272000 [31, 41] := branch (takeCase row_7_3_3_1_1 (capEnd (by decide)))

private lemma row_7_3_3 : certified 16155944568687 14685020928000 [23, 31, 41] := branch (takeCase row_7_3_3_1 (capEnd (by decide)))

private lemma row_7_3 : certified 3288407199 2813222400 [17, 23, 31, 41] := branch (takeCase row_7_3_1 (takeCase row_7_3_2 (takeCase row_7_3_3 (capEnd (by decide)))))

private lemma row_7_4_1_1_1 : certified 438446620249869 427816415232000 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_7_4_1_1 : certified 14143439362899 13369262976000 [31, 41] := branch (takeCase row_7_4_1_1_1 (capEnd (by decide)))

private lemma row_7_4_1_2_1 : certified 10084272265746987 9857603234304000 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_7_4_1_2 : certified 325299105346677 308050101072000 [31, 41] := branch (takeCase row_7_4_1_2_1 (capEnd (by decide)))

private lemma row_7_4_1 : certified 614932146213 557052624000 [23, 31, 41] := branch (takeCase row_7_4_1_1 (takeCase row_7_4_1_2 (capEnd (by decide))))

private lemma row_7_4_2_1_1 : certified 7453592544247773 7296646637568000 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_7_4_2_1 : certified 240438469169283 228020207424000 [31, 41] := branch (takeCase row_7_4_2_1_1 (capEnd (by decide)))

private lemma row_7_4_2 : certified 10453846485621 9500841976000 [23, 31, 41] := branch (takeCase row_7_4_2_1 (capEnd (by decide)))

private lemma row_7_4 : certified 36172479189 30947368000 [17, 23, 31, 41] := branch (takeCase row_7_4_1 (takeCase row_7_4_2 (capEnd (by decide))))

private lemma row_7_5_1_1_1 : certified 4822912822748559 4706007131750400 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_7_5_1_1 : certified 155577832991889 147062722867200 [31, 41] := branch (takeCase row_7_5_1_1_1 (capEnd (by decide)))

private lemma row_7_5_1 : certified 6764253608343 6127613452800 [23, 31, 41] := branch (takeCase row_7_5_1_1 (capEnd (by decide)))

private lemma row_7_5 : certified 397897271079 340422969600 [17, 23, 31, 41] := branch (takeCase row_7_5_1 (capEnd (by decide)))

private lemma row_7 : certified 2470629 1921600 [11, 17, 23, 31, 41] := branch (takeCase row_7_1 (takeCase row_7_2 (takeCase row_7_3 (takeCase row_7_4 (takeCase row_7_5 (capEnd (by decide)))))))

private lemma row_8_1_1_1_1 : certified 2305880046393 2231392997376 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 999631068631787 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))))

private lemma row_8_1_1_1_2 : certified 71482281438183 69242913949824 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 7888281347565365 (by decide)) (capEnd (by decide))))

private lemma row_8_1_1_1_3 : certified 2215950724583673 2146600063475712 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_8_1_1_1 : certified 74383227303 69731031168 [31, 41] := branch (takeCase row_8_1_1_1_1 (takeCase row_8_1_1_1_2 (takeCase row_8_1_1_1_3 (capEnd (by decide)))))

private lemma row_8_1_1_2_1 : certified 53035241067039 51415013647872 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_8_1_1_2_2 : certified 1644092473078209 1595472142260528 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_8_1_1_2 : certified 1710814227969 1606719176496 [31, 41] := branch (takeCase row_8_1_1_2_1 (takeCase row_8_1_1_2_2 (capEnd (by decide))))

private lemma row_8_1_1_3_1 : certified 1219810544541897 1182638288609280 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_8_1_1_3 : certified 39348727243287 36957446519040 [31, 41] := branch (takeCase row_8_1_1_3_1 (capEnd (by decide)))

private lemma row_8_1_1 : certified 3234053361 2905459632 [23, 31, 41] := branch (takeCase row_8_1_1_1 (takeCase row_8_1_1_2 (takeCase row_8_1_1_3 (capEnd (by decide)))))

private lemma row_8_1_2_1_1 : certified 39199960788681 38057647233024 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 4682481466416955 (by decide)) (capEnd (by decide))))

private lemma row_8_1_2_1_2 : certified 1215198784449111 1180976365699776 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_8_1_2_1 : certified 1264514864151 1189301476032 [31, 41] := branch (takeCase row_8_1_2_1_1 (takeCase row_8_1_2_1_2 (capEnd (by decide))))

private lemma row_8_1_2_2_1 : certified 901599098139663 876911621660928 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_8_1_2_2 : certified 29083841875473 27403488176904 [31, 41] := branch (takeCase row_8_1_2_2_1 (capEnd (by decide)))

private lemma row_8_1_2 : certified 54978907137 49554228168 [23, 31, 41] := branch (takeCase row_8_1_2_1 (takeCase row_8_1_2_2 (capEnd (by decide))))

private lemma row_8_1_3_1_1 : certified 666399333407577 647103969239040 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_8_1_3_1 : certified 21496752690567 20221999038720 [31, 41] := branch (takeCase row_8_1_3_1_1 (capEnd (by decide)))

private lemma row_8_1_3 : certified 934641421329 842583293280 [23, 31, 41] := branch (takeCase row_8_1_3_1 (capEnd (by decide)))

private lemma row_8_1_4_1_1 : certified 11328788667928809 11000891443341312 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_8_1_4_1 : certified 365444795739639 343777857604416 [31, 41] := branch (takeCase row_8_1_4_1_1 (capEnd (by decide)))

private lemma row_8_1_4 : certified 15888904162593 14324077400184 [23, 31, 41] := branch (takeCase row_8_1_4_1 (capEnd (by decide)))

private lemma row_8_1 : certified 190238433 161414424 [17, 23, 31, 41] := branch (takeCase row_8_1_1 (takeCase row_8_1_2 (takeCase row_8_1_3 (takeCase row_8_1_4 (capEnd (by decide))))))

private lemma row_8_2_1_1_1 : certified 25364680510323 24731272387584 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide))))

private lemma row_8_2_1_1_2 : certified 786305095820013 767442296277216 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_8_2_1_1 : certified 818215500333 772852262112 [31, 41] := branch (takeCase row_8_2_1_1_1 (takeCase row_8_2_1_1_2 (capEnd (by decide))))

private lemma row_8_2_1_2_1 : certified 583387651737429 569849734597248 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_8_2_1_2 : certified 18818956507659 17807804206164 [31, 41] := branch (takeCase row_8_2_1_2_1 (capEnd (by decide)))

private lemma row_8_2_1 : certified 35574586971 32202177588 [23, 31, 41] := branch (takeCase row_8_2_1_1 (takeCase row_8_2_1_2 (capEnd (by decide))))

private lemma row_8_2_2_1_1 : certified 431199568675491 421805590166016 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_8_2_2_1 : certified 13909663505661 13181424692688 [31, 41] := branch (takeCase row_8_2_2_1_1 (capEnd (by decide)))

private lemma row_8_2_2_2_1 : certified 9917590079536293 9719103806741952 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_8_2_2_2 : certified 319922260630203 303721993960686 [31, 41] := branch (takeCase row_8_2_2_2_1 (capEnd (by decide)))

private lemma row_8_2_2 : certified 604767978507 549226028862 [23, 31, 41] := branch (takeCase row_8_2_2_1 (takeCase row_8_2_2_2 (capEnd (by decide))))

private lemma row_8_2_3_1_1 : certified 7330392667483347 7172068992399360 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_8_2_3_1 : certified 236464279596237 224127156012480 [31, 41] := branch (takeCase row_8_2_3_1_1 (capEnd (by decide)))

private lemma row_8_2_3 : certified 10281055634619 9338631500520 [23, 31, 41] := branch (takeCase row_8_2_3_1 (capEnd (by decide)))

private lemma row_8_2 : certified 2092622763 1789009866 [17, 23, 31, 41] := branch (takeCase row_8_2_1 (takeCase row_8_2_2 (takeCase row_8_2_3 (capEnd (by decide)))))

private lemma row_8_3_1_1_1 : certified 279011485613553 272229945679872 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_8_3_1_1_2 : certified 8649356054020143 8447635501878528 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_8_3_1_1 : certified 9000370503663 8507185802496 [31, 41] := branch (takeCase row_8_3_1_1_1 (takeCase row_8_3_1_1_2 (capEnd (by decide))))

private lemma row_8_3_1_2_1 : certified 6417264169111719 6272631665040384 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_8_3_1_2 : certified 207008521584249 196019739532512 [31, 41] := branch (takeCase row_8_3_1_2_1 (capEnd (by decide)))

private lemma row_8_3_1 : certified 391320456681 354466075104 [23, 31, 41] := branch (takeCase row_8_3_1_1 (takeCase row_8_3_1_2 (capEnd (by decide))))

private lemma row_8_3_2_1_1 : certified 4743195255430401 4643032962428928 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_8_3_2_1 : certified 153006298562271 145094780075904 [31, 41] := branch (takeCase row_8_3_2_1_1 (capEnd (by decide)))

private lemma row_8_3_2 : certified 6652447763577 6045615836496 [23, 31, 41] := branch (takeCase row_8_3_2_1 (capEnd (by decide)))

private lemma row_8_3 : certified 23018850393 19692559728 [17, 23, 31, 41] := branch (takeCase row_8_3_1 (takeCase row_8_3_2 (capEnd (by decide))))

private lemma row_8_4_1_1_1 : certified 3069126341749083 2994715351895040 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_8_4_1_1 : certified 99004075540293 93584854746720 [31, 41] := branch (takeCase row_8_4_1_1_1 (capEnd (by decide)))

private lemma row_8_4_1 : certified 4304525023491 3899368947780 [23, 31, 41] := branch (takeCase row_8_4_1_1 (capEnd (by decide)))

private lemma row_8_4 : certified 253207354323 216631608210 [17, 23, 31, 41] := branch (takeCase row_8_4_1 (capEnd (by decide)))

private lemma row_8 : certified 17294403 13451202 [11, 17, 23, 31, 41] := branch (takeCase row_8_1 (takeCase row_8_2 (takeCase row_8_3 (takeCase row_8_4 (capEnd (by decide))))))

private lemma row_9_1_1_1_1 : certified 16141160324751 15619751313408 [41] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide))))

private lemma row_9_1_1_1_2 : certified 500375970067281 484700407944192 [41] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_9_1_1_1 : certified 520682591121 488117228544 [31, 41] := branch (takeCase row_9_1_1_1_1 (takeCase row_9_1_1_1_2 (capEnd (by decide))))

private lemma row_9_1_1_2_1 : certified 371246687469273 359905103179776 [41] := branch (takeCase (fun _ => quick 1617 (by decide)) (capEnd (by decide)))

private lemma row_9_1_1_2_2 : certified 11508647311547463 11168305233047424 [41] := branch (takeCase (fun _ => quick 1617 (by decide)) (capEnd (by decide)))

private lemma row_9_1_1_2 : certified 11975699595783 11247034474368 [31, 41] := branch (takeCase row_9_1_1_2_1 (takeCase row_9_1_1_2_2 (capEnd (by decide))))

private lemma row_9_1_1_3_1 : certified 8538673811793279 8278468196106240 [41] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_9_1_1_3 : certified 275441090703009 258702131128320 [31, 41] := branch (takeCase row_9_1_1_3_1 (capEnd (by decide)))

private lemma row_9_1_1 : certified 22638373527 20338217856 [23, 31, 41] := branch (takeCase row_9_1_1_1 (takeCase row_9_1_1_2 (takeCase row_9_1_1_3 (capEnd (by decide)))))

private lemma row_9_1_2_1_1 : certified 274399725520767 266403536289792 [41] := branch (takeCase (fun _ => quick 231 (by decide)) (takeCase (fun _ => quick 33 (by decide)) (capEnd (by decide))))

private lemma row_9_1_2_1_2 : certified 8506391491143777 8266834735492608 [41] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_9_1_2_1 : certified 8851604049057 8325110509056 [31, 41] := branch (takeCase row_9_1_2_1_1 (takeCase row_9_1_2_1_2 (capEnd (by decide))))

private lemma row_9_1_2_2_1 : certified 6311193686977641 6138381482010624 [41] := branch (takeCase (fun _ => quick 1617 (by decide)) (capEnd (by decide)))

private lemma row_9_1_2_2 : certified 203586893128311 191824421312832 [31, 41] := branch (takeCase row_9_1_2_2_1 (capEnd (by decide)))

private lemma row_9_1_2 : certified 384852349959 346879604544 [23, 31, 41] := branch (takeCase row_9_1_2_1 (takeCase row_9_1_2_2 (capEnd (by decide))))

private lemma row_9_1_3_1_1 : certified 4664795333853039 4529727880888320 [41] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_9_1_3_1 : certified 150477268833969 141553996277760 [31, 41] := branch (takeCase row_9_1_3_1_1 (capEnd (by decide)))

private lemma row_9_1_3 : certified 6542489949303 5898083178240 [23, 31, 41] := branch (takeCase row_9_1_3_1 (capEnd (by decide)))

private lemma row_9_1 : certified 1331669031 1129900992 [17, 23, 31, 41] := branch (takeCase row_9_1_1 (takeCase row_9_1_2 (takeCase row_9_1_3 (capEnd (by decide)))))

private lemma row_9_2_1_1_1 : certified 177552763572261 173118910390272 [41] := branch (takeCase (fun _ => quick 1617 (by decide)) (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide))))

private lemma row_9_2_1_1_2 : certified 5504135670740091 5372096188048128 [41] := branch (takeCase (fun _ => quick 1617 (by decide)) (capEnd (by decide)))

private lemma row_9_2_1_1 : certified 5727508502331 5409965949696 [31, 41] := branch (takeCase row_9_2_1_1_1 (takeCase row_9_2_1_1_2 (capEnd (by decide))))

private lemma row_9_2_1_2_1 : certified 4083713562162003 3988948226909184 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_9_2_1_2 : certified 131732695553613 124654632090912 [31, 41] := branch (takeCase row_9_2_1_2_1 (capEnd (by decide)))

private lemma row_9_2_1 : certified 249022108797 225415247904 [23, 31, 41] := branch (takeCase row_9_2_1_1 (takeCase row_9_2_1_2 (capEnd (by decide))))

private lemma row_9_2_2_1_1 : certified 3018396980728437 2952639193878528 [41] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_9_2_2_1 : certified 97367644539627 92269974808704 [31, 41] := branch (takeCase row_9_2_2_1_1 (capEnd (by decide)))

private lemma row_9_2_2 : certified 4233375849549 3844582283696 [23, 31, 41] := branch (takeCase row_9_2_2_1 (capEnd (by decide)))

private lemma row_9_2 : certified 14648359341 12523069328 [17, 23, 31, 41] := branch (takeCase row_9_2_1 (takeCase row_9_2_2 (capEnd (by decide))))

private lemma row_9_3_1_1_1 : certified 1953080399294871 1905609660235776 [41] := branch (takeCase (fun _ => quick 231 (by decide)) (capEnd (by decide)))

private lemma row_9_3_1_1 : certified 63002593525641 59550301882368 [31, 41] := branch (takeCase row_9_3_1_1_1 (capEnd (by decide)))

private lemma row_9_3_1 : certified 2739243196767 2481262578432 [23, 31, 41] := branch (takeCase row_9_3_1_1 (capEnd (by decide)))

private lemma row_9_3 : certified 161131952751 137847921024 [17, 23, 31, 41] := branch (takeCase row_9_3_1 (capEnd (by decide)))

private lemma row_9 : certified 121060821 94158416 [11, 17, 23, 31, 41] := branch (takeCase row_9_1 (takeCase row_9_2 (takeCase row_9_3 (capEnd (by decide)))))

private lemma row_10_1_1_1_1 : certified 112988122273257 109338259525632 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (takeCase (fun _ => quick 49797568920463835 (by decide)) (capEnd (by decide))))

private lemma row_10_1_1_1_2 : certified 3502631790470967 3392902865904768 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_10_1_1_1 : certified 3644778137847 3416820610176 [31, 41] := branch (takeCase row_10_1_1_1_1 (takeCase row_10_1_1_1_2 (capEnd (by decide))))

private lemma row_10_1_1_2_1 : certified 2598726812284911 2519335729903104 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_10_1_1_2 : certified 83829897170481 78729241559472 [31, 41] := branch (takeCase row_10_1_1_2_1 (capEnd (by decide)))

private lemma row_10_1_1 : certified 158468614689 142367525424 [23, 31, 41] := branch (takeCase row_10_1_1_1 (takeCase row_10_1_1_2 (capEnd (by decide))))

private lemma row_10_1_2_1_1 : certified 1920798078645369 1864824759687168 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_10_1_2_1 : certified 61961228343399 58275773740224 [31, 41] := branch (takeCase row_10_1_2_1_1 (capEnd (by decide)))

private lemma row_10_1_2 : certified 2693966449713 2428157239176 [23, 31, 41] := branch (takeCase row_10_1_2_1 (capEnd (by decide)))

private lemma row_10_1 : certified 9321683217 7909306968 [17, 23, 31, 41] := branch (takeCase row_10_1_1 (takeCase row_10_1_2 (capEnd (by decide))))

private lemma row_10_2_1_1_1 : certified 1242869345005827 1211832376409088 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_10_2_1_1 : certified 40092559516317 37869761762784 [31, 41] := branch (takeCase row_10_2_1_1_1 (capEnd (by decide)))

private lemma row_10_2_1 : certified 1743154761579 1577906740116 [23, 31, 41] := branch (takeCase row_10_2_1_1 (capEnd (by decide)))

private lemma row_10_2 : certified 102538515387 87661485562 [17, 23, 31, 41] := branch (takeCase row_10_2_1 (capEnd (by decide)))

private lemma row_10 : certified 847425747 659108914 [11, 17, 23, 31, 41] := branch (takeCase row_10_1 (takeCase row_10_2 (capEnd (by decide))))

private lemma row_11_1_1_1_1 : certified 790916855912799 765367817011200 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_11_1_1_1 : certified 25513446964929 23917744281600 [31, 41] := branch (takeCase row_11_1_1_1_1 (capEnd (by decide)))

private lemma row_11_1_1 : certified 1109280302823 996572678400 [23, 31, 41] := branch (takeCase row_11_1_1_1 (capEnd (by decide)))

private lemma row_11_1 : certified 65251782519 55365148800 [17, 23, 31, 41] := branch (takeCase row_11_1_1 (capEnd (by decide)))

private lemma row_11_2_1_1_1 : certified 8700085415040789 8482826638540800 [41] := branch (takeCase (fun _ => quick 147 (by decide)) (capEnd (by decide)))

private lemma row_11_2_1_1 : certified 280647916614219 265088332454400 [31, 41] := branch (takeCase row_11_2_1_1_1 (capEnd (by decide)))

private lemma row_11_2_1 : certified 12202083331053 11045347185600 [23, 31, 41] := branch (takeCase row_11_2_1_1 (capEnd (by decide)))

private lemma row_11_2 : certified 717769607709 613630399200 [17, 23, 31, 41] := branch (takeCase row_11_2_1 (capEnd (by decide)))

private lemma row_11 : certified 5931980229 4613762400 [11, 17, 23, 31, 41] := branch (takeCase row_11_1 (takeCase row_11_2 (capEnd (by decide))))

private lemma row_12_1_1_1_1 : certified 5536417991389593 5357574719410176 [41] := branch (takeCase (fun _ => quick 21 (by decide)) (capEnd (by decide)))

private lemma row_12_1_1_1 : certified 178594128754503 167424209981568 [31, 41] := branch (takeCase row_12_1_1_1_1 (capEnd (by decide)))

private lemma row_12_1_1 : certified 7764962119761 6976008749232 [23, 31, 41] := branch (takeCase row_12_1_1_1 (capEnd (by decide)))

private lemma row_12_1 : certified 456762477633 387556041624 [17, 23, 31, 41] := branch (takeCase row_12_1_1 (capEnd (by decide)))

private lemma row_12 : certified 41523861603 32296336802 [11, 17, 23, 31, 41] := branch (takeCase row_12_1 (capEnd (by decide)))

private lemma row : certified 3 2 [7, 11, 17, 23, 31, 41] := branch (takeCase row_1 (takeCase row_2 (takeCase row_3 (takeCase row_4 (takeCase row_5 (takeCase row_6 (takeCase row_7 (takeCase row_8 (takeCase row_9 (takeCase row_10 (takeCase row_11 (takeCase row_12 (capEnd (by decide))))))))))))))

private lemma sig_def {n d z : ℕ} (hn : 0 < n) (hz : 1 < z)
    (hd : d*z ∣ n) (h : ∀ k ∈ n.properDivisors, k.Deficient) : sig d < 2*d := by
  have hp : 0 < d := Nat.pos_of_dvd_of_pos (dvd_trans (dvd_mul_right d z) hd) hn
  have hlt : d < n := lt_of_lt_of_le (by simpa using Nat.mul_lt_mul_of_pos_left hz hp)
    (Nat.le_of_dvd hn hd)
  have hh := h d (Nat.mem_properDivisors.mpr ⟨dvd_trans (dvd_mul_right d z) hd, hlt⟩)
  unfold Nat.Deficient at hh
  unfold sig
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

private def testChain (B K L S : ℕ) : ℕ → ℕ → List ℕ → Bool
  | _,u,[] => decide (S ≤ u)
  | p,u,d::ds => decide (p < d ∧ d ∣ B ∧ (d ≤ K ∨ d+2*L ≤ u)) && testChain B K L S d (u+d) ds

private lemma chain {B K L S M v : ℕ} {z : Finset ℕ}
    (includeCoin : ∀ x, x ∣ B*M → x+2*L ≤ wt z → x ∈ z)
    (dvd : v ∣ M) (pos : 0 < v) (init : K*v+2*L ≤ wt z)
    (ds : List ℕ) (cert : testChain B K L S 0 0 ds) : S*v ≤ wt z := by
  suffices ∀ ds p u, testChain B K L S p u ds →
      ∀ t ⊆ z, wt t = u*v → (∀ a ∈ t, a ≤ p*v) → S*v ≤ wt z by
    exact this ds 0 0 cert ∅ (empty_subset _) (by simp [wt]) (by simp)
  intro xs
  induction xs with
  | nil =>
    intro p u h t sub e _
    have le : S ≤ u := by simpa [testChain] using h
    exact (Nat.mul_le_mul_right _ le).trans (e ▸ (show wt t ≤ wt z from sum_le_sum_of_subset sub))
  | cons d ds ih =>
    intro p u h t sub e small
    simp only [testChain, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨lt,div,grow⟩,rest⟩ := h
    have w : wt t ≤ wt z := sum_le_sum_of_subset sub
    have bound : d*v+2*L ≤ wt z := by
      rcases grow with a|a
      · have := Nat.mul_le_mul_right v a; omega
      · have a1 := Nat.mul_le_mul_right v a
        rw [add_mul] at a1
        have a2 := Nat.mul_le_mul_left (2*L) (show 1 ≤ v from pos)
        rw [mul_one] at a2
        omega
    have mem := includeCoin _ (Nat.mul_dvd_mul div dvd) bound
    have no : d*v ∉ t := fun h => (Nat.not_le_of_gt (Nat.mul_lt_mul_of_pos_right lt pos)) (small _ h)
    refine ih _ _ rest (insert (d*v) t) (insert_subset mem sub) ?_ ?_
    · rw [show wt (insert (d*v) t) = d*v+wt t from sum_insert no,e,add_mul,add_comm]
    · intro a ha
      rcases mem_insert.mp ha with rfl | hh
      · exact le_rfl
      · exact (small _ hh).trans (Nat.mul_le_mul_right _ lt.le)

private def bounded (W v : ℕ) := ∀ p : ℕ, p.Prime → p ∣ v → p ≤ W

private lemma bound_prod {W x y : ℕ} (hx : bounded W x) (hy : bounded W y) :
    bounded W (x*y) := by
  intro p hp hd
  exact (hp.dvd_mul.mp hd).elim (hx p hp) (hy p hp)
private lemma bound_pwr {W x : ℕ} (hx : x.Prime) (hl : x ≤ W) (e : ℕ) :
    bounded W (x^e) := by
  intro p hp hd
  rw [(Nat.prime_dvd_prime_iff_eq hp hx).mp (hp.dvd_of_dvd_pow hd)]
  exact hl

private lemma extendChain {B K L S M W p : ℕ} {z : Finset ℕ}
    (includeCoin : ∀ x, x ∣ B*M → x+2*L ≤ wt z → x ∈ z)
    (init : K+2*L ≤ wt z) (step : K*W+2*L ≤ S)
    (ds : List ℕ) (cert : testChain B K L S 0 0 ds)
    (mx : bounded (W*p) M) (small : M < W*W)
    (dp : p ∣ M) (pp : 0 < p) (pw : p ≤ W) (hp : 0 < M) : S*M ≤ wt z := by
  have first : S*1 ≤ wt z := chain includeCoin (one_dvd _) (by decide) (by simpa using init) ds cert
  have second : S*p ≤ wt z := by
    apply chain includeCoin dp pp _ ds cert
    have h := Nat.mul_le_mul_left K pw
    omega
  suffices ∀ v, v ∣ M → S*v ≤ wt z from this M (dvd_refl _)
  intro v
  induction v using Nat.strong_induction_on with
  | h v ih =>
    intro hv
    have vp := Nat.pos_of_dvd_of_pos hv hp
    refine chain includeCoin hv vp ?_ ds cert
    by_cases little : v ≤ W*p
    · have b := Nat.mul_le_mul_right p step
      rw [add_mul,mul_assoc] at b
      have l := Nat.mul_le_mul_left K little
      have a := Nat.mul_le_mul_left (2*L) (show 1 ≤ p from pp)
      rw [mul_one] at a
      omega
    have pick : ∃ x, x.Prime ∧ x ∣ v ∧ x ≤ W := by
      have wp : 1 ≤ W*p := Nat.mul_pos (by omega) pp
      obtain ⟨x,X,d⟩ := Nat.exists_prime_and_dvd (show v ≠ 1 by omega)
      by_cases ok : x ≤ W
      · exact ⟨x,X,d,ok⟩
      have ux := mx x X (dvd_trans d hv)
      obtain ⟨u,rfl⟩ := d
      have un : u ≠ 1 := by intro e; rw [e,mul_one] at little; exact little ux
      have us : u < W := by
        by_contra! high
        exact small.not_ge (le_trans (Nat.mul_le_mul (by omega : W ≤ x) high) (Nat.le_of_dvd hp hv))
      obtain ⟨y,Y,dy⟩ := Nat.exists_prime_and_dvd un
      exact ⟨y,Y,dvd_mul_of_dvd_right dy _,(Nat.le_of_dvd (Nat.pos_of_mul_pos_left vp) dy).trans us.le⟩
    obtain ⟨x,X,dx,lim⟩ := pick
    obtain ⟨u,rfl⟩ := dx
    have up := Nat.pos_of_mul_pos_left vp
    have ul : u < x*u := by simpa using Nat.mul_lt_mul_of_pos_right X.one_lt up
    have sm := ih u ul (dvd_trans (dvd_mul_left _ _) hv)
    have t := Nat.mul_le_mul_right u ((Nat.add_le_add_right (Nat.mul_le_mul_left K lim) (2*L)).trans step)
    rw [add_mul,mul_assoc] at t
    have extra := Nat.mul_le_mul_left (2*L) (show 1 ≤ u from up)
    rw [mul_one] at extra
    omega
private lemma concludeBand {B K L S M W A p : ℕ}
    (rel : B*M = A*3) (cop : A.Coprime 3)
    (mx : bounded (W*p) M) (smallM : M < W*W) (dp : p ∣ M) (pp : 0 < p) (pw : p ≤ W) (step : K*W+2*L ≤ S)
    (ds : List ℕ) (cert : testChain B K L S 0 0 ds)
    (b : Finset ℕ) (sb : ∀ d ∈ b, d ∣ B) (hb : band b L) (wi : K+2*L ≤ wt b)
    (cap : 2*B+3*L ≤ 3*S)
    (small : ∀ E : ℕ, 0 < E → 2 ∣ E → E < L → 2*A*3+E = sig (A*3) → hits b E)
    (hw : (B*M).Weird) (defi : ∀ d ∈ (B*M).properDivisors, d.Deficient) : False := by
  have np := hw.1.pos
  have mp := Nat.pos_of_mul_pos_left np
  have sub : b ⊆ (B*M).divisors := by
    intro d hd
    exact Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left (sb _ hd) M,np.ne'⟩
  classical
  let family := (B*M).divisors.powerset.filter (fun u => band u L)
  have hmc : b ∈ family := mem_filter.mpr ⟨mem_powerset.mpr sub,hb⟩
  obtain ⟨z,hz,maxz⟩ := exists_max_image family wt ⟨b,hmc⟩
  obtain ⟨hz',bz⟩ := mem_filter.mp hz
  have hsub := mem_powerset.mp hz'
  have closed (x) (hx : x ∣ B*M) (bound : x + 2*L ≤ wt z) : x ∈ z := by
    by_contra hnz
    have hxi : x ∈ (B*M).divisors := Nat.mem_divisors.mpr ⟨hx,np.ne'⟩
    have hh := maxz (insert x z) (mem_filter.mpr ⟨mem_powerset.mpr
      (insert_subset hxi hsub),add_band hnz bz (by omega)⟩)
    have pos := Nat.pos_of_dvd_of_pos hx np
    rw [show wt (insert x z) = x + wt z from sum_insert hnz] at hh
    omega
  have full := extendChain closed (wi.trans (maxz b hmc)) step ds cert mx smallM dp pp pw mp
  have abundant : B*M < wt (B*M).properDivisors := hw.1
  obtain ⟨E,hE⟩ := Nat.exists_eq_add_of_le abundant.le
  have he : 2*A*3+E = sig (A*3) := by
    unfold sig; rw [mul_assoc,Nat.sum_divisors_eq_sum_properDivisors_add_self,← rel]
    unfold wt at hE
    omega
  have val := he
  rw [sig_mul cop,show sig 3 = 4 by decide] at val
  have defA := sig_def np (by decide : 1 < 3) (show A*3 ∣ B*M by rw [rel]) defi
  have h6 : 2 ∣ E := by omega
  have hcap := Nat.mul_le_mul_right M cap
  rw [add_mul,mul_assoc,mul_assoc,mul_assoc] at hcap
  have lm := Nat.mul_le_mul_left L (show 1 ≤ M from mp)
  rw [mul_one] at lm
  have rep : ∃ w ⊆ (B*M).divisors, wt w = E := by
    by_cases big : L ≤ E
    · obtain ⟨w,hw',e⟩ := bz E big (by omega)
      exact ⟨w,hw'.trans hsub,e⟩
    · obtain ⟨w,hw',e⟩ := small E (by omega) h6 (by omega) he
      exact ⟨w,hw'.trans sub,e⟩
  obtain ⟨w,hw',e⟩ := rep
  have sp : w ⊆ (B*M).properDivisors := by
    intro x hx
    apply Nat.mem_properDivisors.mpr
    have le : x ≤ wt w := single_le_sum (f := fun i => i) (fun i _ => Nat.zero_le _) hx
    exact ⟨(Nat.mem_divisors.mp (hw' hx)).1,by omega⟩
  apply hw.2
  refine ⟨np,(B*M).properDivisors \ w,sdiff_subset,?_⟩
  have eq := sum_sdiff (f := fun i => i) sp
  unfold wt at e hE
  omega

private def start : Finset ℕ := {1,3,7,11,17,21,23}
private lemma initial : band start 17 := by
  intro i lo hi
  change i+17 ≤ 83 at hi
  have u : i ≤ 66 := by omega
  interval_cases i
  · exact ⟨{17},by decide,by decide⟩
  · exact ⟨{1,17},by decide,by decide⟩
  · exact ⟨{1,7,11},by decide,by decide⟩
  · exact ⟨{3,17},by decide,by decide⟩
  · exact ⟨{21},by decide,by decide⟩
  · exact ⟨{1,21},by decide,by decide⟩
  · exact ⟨{23},by decide,by decide⟩
  · exact ⟨{1,23},by decide,by decide⟩
  · exact ⟨{1,3,21},by decide,by decide⟩
  · exact ⟨{3,23},by decide,by decide⟩
  · exact ⟨{1,3,23},by decide,by decide⟩
  · exact ⟨{7,21},by decide,by decide⟩
  · exact ⟨{1,7,21},by decide,by decide⟩
  · exact ⟨{7,23},by decide,by decide⟩
  · exact ⟨{1,7,23},by decide,by decide⟩
  · exact ⟨{11,21},by decide,by decide⟩
  · exact ⟨{1,11,21},by decide,by decide⟩
  · exact ⟨{11,23},by decide,by decide⟩
  · exact ⟨{1,11,23},by decide,by decide⟩
  · exact ⟨{1,3,11,21},by decide,by decide⟩
  · exact ⟨{3,11,23},by decide,by decide⟩
  · exact ⟨{17,21},by decide,by decide⟩
  · exact ⟨{1,17,21},by decide,by decide⟩
  · exact ⟨{17,23},by decide,by decide⟩
  · exact ⟨{1,17,23},by decide,by decide⟩
  · exact ⟨{1,3,17,21},by decide,by decide⟩
  · exact ⟨{3,17,23},by decide,by decide⟩
  · exact ⟨{21,23},by decide,by decide⟩
  · exact ⟨{1,21,23},by decide,by decide⟩
  · exact ⟨{1,7,17,21},by decide,by decide⟩
  · exact ⟨{3,21,23},by decide,by decide⟩
  · exact ⟨{1,3,21,23},by decide,by decide⟩
  · exact ⟨{11,17,21},by decide,by decide⟩
  · exact ⟨{1,11,17,21},by decide,by decide⟩
  · exact ⟨{7,21,23},by decide,by decide⟩
  · exact ⟨{1,7,21,23},by decide,by decide⟩
  · exact ⟨{1,3,11,17,21},by decide,by decide⟩
  · exact ⟨{3,7,21,23},by decide,by decide⟩
  · exact ⟨{11,21,23},by decide,by decide⟩
  · exact ⟨{1,11,21,23},by decide,by decide⟩
  · exact ⟨{1,7,11,17,21},by decide,by decide⟩
  · exact ⟨{3,11,21,23},by decide,by decide⟩
  · exact ⟨{1,3,11,21,23},by decide,by decide⟩
  · exact ⟨{1,3,7,11,17,21},by decide,by decide⟩
  · exact ⟨{17,21,23},by decide,by decide⟩
  · exact ⟨{1,17,21,23},by decide,by decide⟩
  · exact ⟨{1,7,11,21,23},by decide,by decide⟩
  · exact ⟨{3,17,21,23},by decide,by decide⟩
  · exact ⟨{1,3,17,21,23},by decide,by decide⟩
  · exact ⟨{1,3,7,11,21,23},by decide,by decide⟩

private def coinsK : List ℕ := [1, 3, 7, 11, 17, 21, 23, 31, 33, 41, 51, 69, 77, 93, 119, 123, 161, 187, 217, 231, 253, 287, 341, 357, 391, 451, 483, 527, 561, 651, 697, 713, 759, 861, 943, 1023, 1173, 1271, 1309, 1353, 1581, 1771, 2091, 2139, 2387, 2737, 2829, 3157, 3689, 3813, 3927, 4301, 4879, 4991, 5313, 5797, 6601, 7161, 7667, 7843, 8211, 8897, 9471, 10373, 11067, 12121, 12903, 13981, 14637, 14973, 16031, 17391, 19803, 21607, 23001, 23529, 26691, 29233, 30107, 31119, 36363, 40579, 41943, 48093, 53669, 54901, 64821, 72611, 84847, 87699, 90321, 97867, 112217, 121737, 133331, 151249, 161007, 164703, 176341, 204631, 217833, 237677, 254541, 293601, 321563, 336651, 399993, 453747, 496961, 529023, 613893, 713031, 933317, 964689, 1234387, 1490883, 1663739, 2250941, 2799951, 3478727, 3703161, 4991217, 5466571, 6752823, 10436181, 16399713, 38265997]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
private lemma certK : testChain 114797991 21 17 108155481 0 0 coinsK := by decide
private lemma smallB {A E : ℕ} (hE : 0 < E) (lo : E < 17)
    (he : 2*A*3+E = sig (A*3)) (ho : Odd A) (mult : 4 ∣ sig (A*3))
    (ne : sig (A*3) ≠ 2*(A*3)+6) (tiny : sig (A*3) ≠ 2*(A*3)+2) : E=10 ∨ E=14 := by
  obtain ⟨v,hv⟩ := ho
  omega

set_option maxHeartbeats 1300000 in
private lemma boxK (p q : ℕ) (P : p.Prime) (Q : q.Prime)
    (hp : 43 ≤ p) (hq : p+2 ≤ q)
    (c d e f g h a b : ℕ) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h)
    (ha : 0 < a) (hb : 0 < b) :
    let n := 3*7^c*11^d*17^e*23^f*31^g*41^h*p^a*q^b
    n < 10^21 → n.Weird → (∀ z ∈ n.properDivisors, z.Deficient) → False := by
  intro n top hw defi
  let N := 3*7^c*11^d*17^e*23^f*31^g*41^h
  let D := 2*geomSum 7 c*geomSum 11 d*geomSum 17 e*geomSum 23 f*geomSum 31 g*geomSum 41 h
  let m := p^a*q^b
  have em : n = 1*N*m := by unfold n N m; ring
  rw [em] at top hw defi
  have vl : 114797991 ≤ 1*N := Nat.mul_le_mul_left 1 (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3 (Nat.le_self_pow hc.ne' 7)) (Nat.le_self_pow hd.ne' 11))
      (Nat.le_self_pow he.ne' 17)) (Nat.le_self_pow hf.ne' 23)) (Nat.le_self_pow hg.ne' 31)) (Nat.le_self_pow hh.ne' 41))
  have pm : p ≤ q^b := (show p≤q by omega).trans (Nat.le_self_pow hb.ne' _)
  have ml : 43^2 ≤ m := by rw [sq]; exact Nat.mul_le_mul (hp.trans (Nat.le_self_pow ha.ne' _)) (hp.trans pm)
  have ah : a ≤ 6 := by
    by_contra! high
    have low : 43^8 ≤ m := by
      rw [show 43^8=43^7*43 by decide]
      exact Nat.mul_le_mul ((Nat.pow_le_pow_right (by decide) high).trans (Nat.pow_le_pow_left hp _)) (hp.trans pm)
    exact (by decide : (10:ℕ)^21 ≤ 114797991*43^8).not_gt (lt_of_le_of_lt (Nat.mul_le_mul vl low) top)
  have cop {x : ℕ} (X : x.Prime) (lo : 43 ≤ x) : (1*N).Coprime x := by
    have sm {i : ℕ} (l : 0 < i) (u : i < 43) : i.Coprime x :=
      (X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd l h; omega)).symm
    exact (sm (i:=1) (by decide) (by decide)).mul_left
      (((((((sm (i:=3) (by decide) (by decide)).mul_left ((sm (i:=7) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=11) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=17) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=23) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=31) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=41) (by decide) (by decide)).pow_left _))
  have sv : sig (1*N) = 2*D := by
    have base : sig 3 = 4 := by decide
    rw [show 1*N = 3*7^c*11^d*17^e*23^f*31^g*41^h by unfold N;ring]
    unfold D
    rw [sig_mul (show Nat.Coprime (3*7^c*11^d*17^e*23^f*31^g) (41^h) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (3*7^c*11^d*17^e*23^f) (31^g) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (3*7^c*11^d*17^e) (23^f) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (3*7^c*11^d) (17^e) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (3*7^c) (11^d) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (3) (7^c) by apply Nat.Coprime.pow_right; exact (by decide)),
      base,
      sigSum (by norm_num : Nat.Prime 7),
      sigSum (by norm_num : Nat.Prime 11),
      sigSum (by norm_num : Nat.Prime 17),
      sigSum (by norm_num : Nat.Prime 23),
      sigSum (by norm_num : Nat.Prime 31),
      sigSum (by norm_num : Nat.Prime 41)]
    ring
  have sys : sig (1*N*m) = 2*D*(geomSum p a*geomSum q b) := by
    have cm : (1*N).Coprime m := ((cop P hp).pow_right _).mul_right ((cop Q (by omega)).pow_right _)
    rw [sig_mul cm,sv]
    unfold m
    rw [sig_mul ((((Nat.coprime_primes P Q).mpr (by omega)).pow_left a).pow_right b),sigSum P,sigSum Q]
  have dt : D<N := by
    have lo : 1 < p^a := lt_of_lt_of_le (by omega) (Nat.le_self_pow ha.ne' _)
    have s := sig_def hw.1.pos lo (show 1*N*p^a ∣ 1*N*m from Nat.mul_dvd_mul_left _ (dvd_mul_right _ _)) defi
    rw [sv] at s
    clear * - s; omega
  have df : D*geomSum p a < N*p^a := by
    have lo : 1<q^b := by omega
    have ss := sig_def hw.1.pos lo (show 1*N*p^a*q^b ∣ 1*N*m by rw [mul_assoc]) defi
    rw [sig_mul ((cop P hp).pow_right _),sv,sigSum P] at ss
    nlinarith only [ss]
  have cert : certified N D [] := row c hc (by decide) d hd (by decide) e he (by decide) f hf (by decide) g hg (by decide) h hh (by decide)
  have lim : 1*N*43^2 < 10^21 := lt_of_le_of_lt (Nat.mul_le_mul_left _ ml) top
  obtain ⟨ctrl,gap,bar⟩ := cert lim dt
  have ab : N*(p^a*q^b) < D*(geomSum p a*geomSum q b) := by
    have huge : 2*(1*N*m) < sig (1*N*m) := by
      have up : 1*N*m < wt (1*N*m).properDivisors := hw.1
      unfold sig; rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
      unfold wt at up; clear * - up; omega
    rw [sys] at huge
    unfold m at huge
    nlinarith only [huge]
  have le := boundQ ctrl hp (by omega : p<q) ha hb dt df top ab 114797991 vl (by decide)
  have ratio : N*42^2 < D*43^2 := by
    have t := Nat.mul_le_mul (geomRate (show 42+1≤p by omega) a) (geomRate (show 42+1≤q by omega) b)
    have r : 42^2*(geomSum p a * geomSum q b) ≤ 43^2*(p^a*q^b) := by convert t using 1 <;> ring
    have act := Nat.mul_lt_mul_of_pos_left ab (by decide : 0<42^2)
    by_contra! hbad
    nlinarith only [act,Nat.mul_le_mul_left D r,Nat.mul_le_mul_right (p^a*q^b) hbad]
  have mult : 4 ∣ sig (1*N*m) := by
    rw [sys]
    have x : 2 ∣ D := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl 2) _) _) _) _) _) _
    exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul (dvd_refl 2) x) _
  have tiny : sig (1*N*m) ≠ 2*(1*N*m)+2 := by
    intro eq
    rw [sys] at eq
    have e : N*m+1 = D*(geomSum p a*geomSum q b) := by nlinarith only [eq]
    have div : Nat.gcd N D ∣ N*m+1 := by rw [e]; exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
    exact (gap ratio).not_ge (Nat.le_of_dvd (by decide : 0<1)
      ((Nat.dvd_add_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _)).mp div))
  have ne : sig (1*N*m) ≠ 2*(1*N*m)+6 := by
    intro eq
    rw [sys] at eq
    unfold m at eq top
    refine bar a ha ah p (q^b) (geomSum q b) hp P pm df ?_ ?_ ?_ (singlePower hb Q.one_lt)
    · intro u lu
      have t := Nat.mul_le_mul (geomRate lu a) (geomRate (show u+1≤q by omega) b)
      convert t using 1 <;> ring
    · convert top using 1 <;> ring
    · nlinarith only [eq]
  let M := 7^(c-1)*11^(d-1)*17^(e-1)*23^(f-1)*31^(g-1)*41^(h-1)*m
  have en : 1*N*m = 114797991*M := by
    unfold N M
    conv_lhs => rw [← Nat.sub_add_cancel hc,← Nat.sub_add_cancel hd,← Nat.sub_add_cancel he,← Nat.sub_add_cancel hf,← Nat.sub_add_cancel hg,← Nat.sub_add_cancel hh,pow_succ,pow_succ,pow_succ,pow_succ,pow_succ,pow_succ]
    ring
  rw [en] at hw defi top mult ne tiny
  have small : M < 4000000*4000000 := by clear * - top; omega
  have dm : m ≤ M := Nat.le_mul_of_pos_left _ (by positivity)
  have pw : p ≤ 4000000 := by
    have lc : p*p ≤ m := Nat.mul_le_mul (Nat.le_self_pow ha.ne' _) pm
    by_contra! high
    exact small.not_ge ((Nat.mul_le_mul high.le high.le).trans (lc.trans dm))
  have bound : bounded (4000000*p) M := bound_prod
    (bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_pwr (by norm_num : Nat.Prime 7) (by omega) _) (bound_pwr (by norm_num : Nat.Prime 11) (by omega) _))
      (bound_pwr (by norm_num : Nat.Prime 17) (by omega) _)) (bound_pwr (by norm_num : Nat.Prime 23) (by omega) _))
      (bound_pwr (by norm_num : Nat.Prime 31) (by omega) _)) (bound_pwr (by norm_num : Nat.Prime 41) (by omega) _))
    (bound_prod (bound_pwr P (by omega) _) (bound_pwr Q le _))
  have dp : p ∣ M := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self _ ha.ne') _) _
  have cp {x : ℕ} (X : x.Prime) (lo : 3 < x) : x.Coprime 3 :=
    X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide : 0 < 3) h; omega)
  have co : (38265997*M).Coprime 3 := Nat.Coprime.mul_left (by decide)
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (by decide)) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (((cp P (by omega)).pow_left _).mul_left ((cp Q (by omega)).pow_left _)))
  have rel : 114797991*M = 38265997*M*3 := by ring
  rw [rel] at ne mult tiny
  refine concludeBand rel co bound small dp P.pos pw (by decide)
    coinsK certK start (by decide) initial (by decide) (by decide) ?_ hw defi
  intro E pos h6 lo hE
  have oddN : Odd (38265997*M) := (show Odd 38265997 by decide).mul
    (((((((show Odd 7 by decide).pow.mul (show Odd 11 by decide).pow).mul (show Odd 17 by decide).pow).mul (show Odd 23 by decide).pow).mul (show Odd 31 by decide).pow).mul (show Odd 41 by decide).pow).mul ((P.odd_of_ne_two (by omega)).pow.mul (Q.odd_of_ne_two (by omega)).pow))
  rcases smallB pos lo hE oddN mult ne tiny with rfl|rfl
  · exact ⟨{3,7},by decide,by decide⟩
  · exact ⟨{3,11},by decide,by decide⟩

private lemma caseK :
  let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  closes [(3, 1, true), (7, 1, false), (11, 1, false), (17, 1, false), (23, 1, false), (31, 1, false), (41, 1, false)] 43 2 (10 ^ 21) := by
  intro closes xs ys h _
  rcases h with ⟨hs0, ht, hl0⟩
  obtain ⟨⟨p0,e0⟩, _, ⟨_, rfl, he0, g0⟩, hs1, rfl⟩ := List.forall₂_cons_left_iff.mp hs0
  obtain ⟨⟨p1,e1⟩, _, ⟨_, rfl, he1, g1⟩, hs2, rfl⟩ := List.forall₂_cons_left_iff.mp hs1
  obtain ⟨⟨p2,e2⟩, _, ⟨_, rfl, he2, g2⟩, hs3, rfl⟩ := List.forall₂_cons_left_iff.mp hs2
  obtain ⟨⟨p3,e3⟩, _, ⟨_, rfl, he3, g3⟩, hs4, rfl⟩ := List.forall₂_cons_left_iff.mp hs3
  obtain ⟨⟨p4,e4⟩, _, ⟨_, rfl, he4, g4⟩, hs5, rfl⟩ := List.forall₂_cons_left_iff.mp hs4
  obtain ⟨⟨p5,e5⟩, _, ⟨_, rfl, he5, g5⟩, hs6, rfl⟩ := List.forall₂_cons_left_iff.mp hs5
  obtain ⟨⟨p6,e6⟩, _, ⟨_, rfl, he6, g6⟩, hs7, rfl⟩ := List.forall₂_cons_left_iff.mp hs6
  obtain rfl := List.forall₂_nil_left_iff.mp hs7
  obtain ⟨⟨p,a⟩, _, rfl, hl1⟩ := List.length_eq_succ_iff.mp hl0
  obtain ⟨⟨q,b⟩, _, rfl, hl2⟩ := List.length_eq_succ_iff.mp hl1
  obtain rfl := List.length_eq_zero_iff.mp hl2
  simp only [List.foldr_cons, List.foldr_nil] at ht
  rcases ht with ⟨hp,_,P,_,ha,hq,_,Q,_,hb,_⟩
  have eq0 : 1 = e0 := g0 rfl
  subst e0
  intro n top hw hd
  have en : n = 3*7^e1*11^e2*17^e3*23^e4*31^e5*41^e6*p^a*q^b := by simp [n]; ring
  rw [en] at top hw hd
  exact boxK p q P Q hp hq e1 e2 e3 e4 e5 e6 a b he1 he2 he3 he4 he5 he6 ha hb top hw hd

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1.H2 := caseK
