import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1
/-
Erdős 470, a case of Fang's bound (arXiv:2207.12906).
Astra 6.3 Medium, extending the team's maximal subset-sum band argument.
Grow the represented interval by the smaller remaining prime. Bound the
larger prime using the size cutoff and monotonicity of abundancy. To
exclude excess 30, certify the exponent cases and test the allowed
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
private def period (M : ℕ) := if 5 ∣ M then M/5 else M

private lemma progression {A M x m v : ℕ}
    (eq : A*m+5=M*v) (inv : A*x%M=5) : period M ∣ m+x := by
  have splitA : A*x = 5+M*(A*x/M) := by rw [← inv,Nat.mod_add_div]
  have d : M ∣ 5*(m+x) := by
    have witness : x*(A*m+5) = M*((A*x/M)*m)+5*(m+x) := by
      calc
        _ = (A*x)*m+5*x := by ring
        _ = _ := by nth_rw 1 [splitA]; ring
    rw [eq] at witness
    exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp
      (witness ▸ dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  unfold period
  split
  next h =>
    have e := Nat.mul_div_cancel' h
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0<5) (by rw [e]; exact d)
  next h =>
    exact ((show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_left d

private def progress (A M : ℕ) : ℕ → ℕ → Bool
  | n,0 => decide (10^21 ≤ 3*A*n)
  | n,k+1 =>
    let v := (A*n+5)/M
    decide (¬ (n < v ∧ v-n ∣ n-1)) && progress A M (n+period M) k

private lemma progress_sound {A M m v : ℕ} (pos : 0 < M) (top : 3*A*m < 10^21)
    (eq : A*m+5=M*v) (ad : m < v ∧ v-m ∣ m-1)
    (n k : ℕ) (h : progress A M n k = true)
    (j : ℕ) (hj : m=n+period M*j) : False := by
  induction k generalizing n j with
  | zero =>
    have big : 10^21 ≤ 3*A*n := of_decide_eq_true h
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
  decide (¬ x ∣ 5 ∧ x ∣ A ∧ x ∣ M) ||
  (decide (0 < x ∧ x < period M ∧ A*x%M = 5 ∧ 0 < M) && progress A M (period M-x) k)

private def suspect (N D a p : ℕ) : Prop :=
  p.Prime ∧ D*geomSum p a < N*p^a ∧ ∃ m v : ℕ, 3*(N*p^a)*m < 10^21 ∧
    N*p^a*m+5=D*geomSum p a*v ∧ (m<v ∧ v-m ∣ m-1)

private lemma checkP_sound {N D a p x k : ℕ}
    (h : checkP N D a p x k = true) : ¬ suspect N D a p := by
  rintro ⟨P,defic,m,v,top,eq,ad⟩
  let A := N*p^a
  let M := D*geomSum p a
  change A*m+5=M*v at eq
  unfold checkP at h
  rcases Bool.or_eq_true_iff.mp h with small|big
  · rcases Bool.or_eq_true_iff.mp small with comp|gcd
    · rcases Bool.or_eq_true_iff.mp comp with d|l
      · obtain ⟨lo,hi,d⟩ := of_decide_eq_true d
        rcases (Nat.dvd_prime P).mp d with e|e <;> omega
      · exact defic.not_ge (of_decide_eq_true l)
    · obtain ⟨lo,da,dm⟩ := of_decide_eq_true gcd
      have d : x ∣ A*m+5 := eq ▸ dvd_mul_of_dvd_left dm _
      exact lo ((Nat.dvd_add_right (dvd_mul_of_dvd_left da m)).mp d)
  obtain ⟨a1,run⟩ := Bool.and_eq_true_iff.mp big
  obtain ⟨lo,hi,inv,mp⟩ := of_decide_eq_true a1
  change A*x%M=5 at inv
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

private def limit (N D : ℕ) := max 75 (D/(N-D)+1)
private def withinRange (N D : ℕ) : Prop :=
  10^21 ≤ 3*N*75*(3000000*75) ∨ N≤D ∨
  let u := limit N D
  D*(u+1)*(3000000*75+1) ≤ N*u*(3000000*75) ∧
  (N*u^2 ≤ D*(1+u+u^2) ∨ D*(1+u+u^2)*(3000000*75+1) ≤ N*u^2*(3000000*75))

private instance (N D : ℕ) : Decidable (withinRange N D) := by unfold withinRange; infer_instance

set_option maxRecDepth 4500 in
private lemma boundQ {N D p q a b : ℕ} (ok : withinRange N D) (lo : 75 ≤ p) (pl : p<q)
    (aa : 0<a) (bb : 0<b) (dt : D<N) (defic : D*geomSum p a < N*p^a)
    (top : 3*N*(p^a*q^b)<10^21) (ab : N*(p^a*q^b)<D*(geomSum p a*geomSum q b))
    (B : ℕ) (low : B ≤ 3*N) (sz : 10^21 ≤ B*75^3*(3000000*75)) :
    q ≤ 3000000*p := by
  by_contra! h
  have tq : 3000000*75 ≤ q := by omega
  have pp : 75 ≤ p^a := lo.trans (Nat.le_self_pow aa.ne' p)
  have qq : 3000000*75 ≤ q^b := tq.trans (Nat.le_self_pow bb.ne' q)
  rcases ok with size|opp|checks
  · rw [mul_assoc] at size
    exact top.not_ge (size.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul pp qq)))
  · exact dt.not_ge opp
  have sm : a+b ≤ 3 := by
    by_contra! bad
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero bb.ne'
    have le : 75^3 ≤ p^a*q^k := by
      refine (Nat.pow_le_pow_right (by decide : 0<75) (show 3≤a+k by omega)).trans ?_
      rw [pow_add]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left lo _) (Nat.pow_le_pow_left (by omega) _)
    rw [pow_succ,← mul_assoc (p^a)]
      at top
    rw [← mul_assoc] at top
    exact top.not_ge (sz.trans (Nat.mul_le_mul (Nat.mul_le_mul low le) tq))
  have one : b=1 := by
    by_contra! hb
    have le : 75^3 ≤ p^a*q^(b-1) := by
      have l : 75^2 ≤ q^(b-1) :=
        le_trans (by rw [sq]; omega) (Nat.le_self_pow (by omega) q)
      rw [show 75^3=75*75^2 by decide]; exact Nat.mul_le_mul pp l
    conv_rhs at sz => rw [mul_assoc]
    have eq : q^b = q^(b-1)*q := by rw [← pow_succ,Nat.sub_add_cancel bb]
    rw [eq,← mul_assoc (p^a)] at top
    exact top.not_ge (sz.trans (Nat.mul_le_mul low (Nat.mul_le_mul le tq)))
  subst b
  norm_num [geomSum] at ab
  let u := limit N D
  have ul : 75 ≤ u := le_max_left _ _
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
  have upper : D*geomSum p a*(3000000*75+1) ≤ N*p^a*(3000000*75) := by
    have t : D*(u+1)*(3000000*75+1) ≤ N*u*(3000000*75) := checks.1
    rcases pu.eq_or_lt with eu|lu
    · rw [← eu] at defic ⊢
      rcases show a=1 ∨ a=2 by omega with rfl|rfl
      · simpa [geomSum,add_comm] using t
      · norm_num [geomSum] at defic ⊢
        exact checks.2.resolve_left defic.not_ge
    have rate := geomRate lu a
    have z := Nat.mul_le_mul_left (D*(3000000*75+1)) rate
    have w := Nat.mul_le_mul_right (p^a) t
    apply Nat.le_of_mul_le_mul_left _ (show 0<u by omega)
    nlinarith only [z,w]
  have z := Nat.mul_le_mul defic.le (show q-3000000*75 ≤ q-3000000*75 from le_rfl)
  have e := Nat.sub_add_cancel tq
  nlinarith only [ab,upper,z,congrArg (fun x => D*geomSum p a*x) e,congrArg (fun x => N*p^a*x) e]

private def barrier (N D a : ℕ) := ∀ p m v : ℕ,
    75 ≤ p → p.Prime → p ≤ m → D*geomSum p a < N*p^a →
    (∀ u : ℕ, u+1 ≤ p → u^2*(geomSum p a*v) ≤ (u+1)^2*(p^a*m)) →
    3*(N*p^a)*m < 10^21 → N*p^a*m+5 = D*geomSum p a*v → m < v ∧ v-m ∣ m-1 → False

private lemma block {N D a n : ℕ} (s : safe N D a 75 n)
    (cap : 10^21 ≤ 3*(N*(75+2*n)^a)*(75+2*n) ∨
      D*(75+2*n)^2 ≤ N*(74+2*n)^2) : barrier N D a := by
  intro p m v hp P pm df rt top eq ad
  have le : p < 75+2*n := by
    by_contra! h
    rcases cap with size|ratio
    · exact top.not_ge (size.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left N
        (Nat.pow_le_pow_left h _))) (h.trans pm)))
    · have b := rt (74+2*n) (by omega)
      rw [show 74+2*n+1 = 75+2*n by omega] at b
      have z := Nat.mul_le_mul_left D b
      have w := Nat.mul_le_mul_right (p^a*m) ratio
      have e := congrArg (fun x => (74+2*n)^2*x) eq
      have pos : 0 < (74+2*n)^2 := by positivity
      nlinarith only [z,w,e,pos]
  obtain ⟨k,hk⟩ := P.odd_of_ne_two (by omega)
  have bad := s (k-37) (by omega)
  rw [show 75+2*(k-37)=p by omega] at bad
  exact bad ⟨P,df,m,v,top,eq,ad⟩

private def shield (N D : ℕ) := D<N → withinRange N D ∧ ∀ a : ℕ, 0<a → a≤6 → barrier N D a

private lemma quick {N D : ℕ} (x : ℕ) (h : withinRange N D ∧
    (N≤D ∨ D*75^2≤N*74^2 ∨ (¬ x ∣ 5 ∧ x ∣ N ∧ x ∣ D) ∨
    (0<x ∧ x<period D ∧ N*x%D=5 ∧ 10^21 ≤ 3*N*(period D-x)))) : shield N D := by
  intro dt
  refine ⟨h.1,?_⟩
  intro a _ _
  rcases h.2 with opp|low|⟨lo,hn,hd⟩|⟨lo,hi,inv,cap⟩
  · exact False.elim (dt.not_ge opp)
  · exact block (n:=0) (by intro i hi; omega) (Or.inr low)
  · intro p m v _ _ _ _ _ _ eq _
    have dn : x ∣ N*p^a*m := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hn _) _
    have dz : x ∣ N*p^a*m+5 := eq ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _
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
    rw [mul_assoc 3,mul_assoc N,← mul_assoc 3] at top
    exact top.not_ge (cap.trans (Nat.mul_le_mul_left _ (by omega)))
private def certified (N D : ℕ) : List ℕ → Prop
  | [] => 3*N*75^2 < 10^21 → shield N D
  | x::xs => ∀ e : ℕ, 1≤e → 0<x → certified (N*x^e) (D*geomSum x e) xs

private def above (N D x k : ℕ) (xs : List ℕ) :=
  ∀ e : ℕ, k≤e → 0<x → certified (N*x^e) (D*geomSum x e) xs

private lemma vacant {N D : ℕ} (xs : List ℕ) (size : 10^21 ≤ 3*N*75^2) : certified N D xs := by
  induction xs generalizing N D with
  | nil => exact fun h => False.elim (size.not_gt h)
  | cons x xs ih =>
    intro e h hx
    apply ih
    exact size.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (pow_pos hx e))))

private lemma capEnd {N D x k : ℕ} {xs : List ℕ} (size : 10^21 ≤ 3*(N*x^k)*75^2) :
    above N D x k xs := by
  intro e h hx
  apply vacant
  exact size.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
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
private lemma z_1_1_1_1_11_75 : safe 64280515 63651840 1 75 48 :=
  scan_sound 64280515 63651840 1 75 [(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(65,0),(3,0),(1079203717,36),(243723923,34),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(214392809,25),(3,0),(510654301,23),(7,0),(3,0),(115,0),(1290146213,21),(3,0),(11,0),(5,0),(3,0),(867785083,18),(95,0),(3,0),(5,0),(1374945731,17),(3,0),(7,0),(682817405,15),(3,0),(824105617,14),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_11_171 : safe 64280515 63651840 1 171 17 :=
  scan_sound 64280515 63651840 1 171 [(3,0),(1198186195,14),(5,0),(3,0),(775685773,12),(65,0),(3,0),(5,0),(11,0),(3,0),(2147420713,11),(63771479,10),(3,0),(2258820523,11),(1158323633,10),(3,0),(7,0)] (by decide)
private lemma b_1_1_1_1_11 : barrier 64280515 63651840 1 := block (n:=65) (join z_1_1_1_1_11_75 z_1_1_1_1_11_171) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_12_75 : safe 64280515 63651840 2 75 48 :=
  scan_sound 64280515 63651840 2 75 [(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(114814999175,0),(3,0),(65,0),(39761627903,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(166845590423,0),(3,0),(106021528223,0),(7,0),(3,0),(365,0),(65,0),(3,0),(11,0),(5,0),(3,0),(155,0),(134699602727,0),(3,0),(5,0),(30727622111,0),(3,0),(7,0),(95,0),(3,0),(217435732487,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_12_171 : safe 64280515 63651840 2 171 17 :=
  scan_sound 64280515 63651840 2 171 [(3,0),(109827689855,0),(5,0),(3,0),(83815742399,0),(202308877583,0),(3,0),(5,0),(11,0),(3,0),(2015,0),(315781857815,0),(3,0),(95,0),(107924284871,0),(3,0),(7,0)] (by decide)
private lemma b_1_1_1_1_12 : barrier 64280515 63651840 2 := block (n:=65) (join z_1_1_1_1_12_75 z_1_1_1_1_12_171) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_13_75 : safe 64280515 63651840 3 75 48 :=
  scan_sound 64280515 63651840 3 75 [(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(65,0),(3,0),(13288248365869,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(5602266188009,0),(3,0),(19799316988597,0),(7,0),(3,0),(115,0),(19628948160653,0),(3,0),(11,0),(5,0),(3,0),(33439680944083,0),(1235,0),(3,0),(5,0),(47003518216619,0),(3,0),(7,0),(13259749053461,0),(3,0),(55788622301089,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_13_171 : safe 64280515 63651840 3 171 17 :=
  scan_sound 64280515 63651840 3 171 [(3,0),(365,0),(5,0),(3,0),(34016247727813,0),(65,0),(3,0),(5,0),(11,0),(3,0),(5746205095849,0),(29539510051031,0),(3,0),(41152891427299,0),(19601456165633,0),(3,0),(7,0)] (by decide)
private lemma b_1_1_1_1_13 : barrier 64280515 63651840 3 := block (n:=65) (join z_1_1_1_1_13_75 z_1_1_1_1_13_171) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_14_75 : safe 64280515 63651840 4 75 48 :=
  scan_sound 64280515 63651840 4 75 [(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(187581689792375,0),(3,0),(942742429401287,0),(155,0),(3,0),(688842225930839,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(1803800281678487,0),(3,0),(3646187908586087,0),(7,0),(3,0),(2239153187435831,0),(1878363696287303,0),(3,0),(11,0),(5,0),(3,0),(5705974283932871,0),(4470511686478007,0),(3,0),(5,0),(155,0),(3,0),(7,0),(155,0),(3,0),(6956482908993143,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_14_171 : safe 64280515 63651840 4 171 17 :=
  scan_sound 64280515 63651840 4 171 [(3,0),(7275099074399783,0),(5,0),(3,0),(12853081814116007,0),(5098530139912007,0),(3,0),(5,0),(11,0),(3,0),(15486474797414807,0),(16563710284378007,0),(3,0),(4160518430558855,0),(550069335881207,0),(3,0),(7,0)] (by decide)
private lemma b_1_1_1_1_14 : barrier 64280515 63651840 4 := block (n:=65) (join z_1_1_1_1_14_75 z_1_1_1_1_14_171) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_15_75 : safe 64280515 63651840 5 75 29 :=
  scan_sound 64280515 63651840 5 75 [(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(1235,0),(3,0),(1235,0),(9516859291591523,0),(3,0),(1235,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(65,0),(3,0),(205321754705318221,0)] (by decide)
private lemma b_1_1_1_1_15 : barrier 64280515 63651840 5 := block (n:=29) z_1_1_1_1_15_75 (by decide)
private lemma b_1_1_1_1_16 : barrier 64280515 63651840 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_1_1_1 : certified 64280515 63651840 [] := by
  intro _ _
  refine ⟨by decide,?_⟩
  intro a lo hi
  interval_cases a
  · exact b_1_1_1_1_11
  · exact b_1_1_1_1_12
  · exact b_1_1_1_1_13
  · exact b_1_1_1_1_14
  · exact b_1_1_1_1_15
  · exact b_1_1_1_1_16

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_21_75 : safe 4692477595 4647444480 1 75 48 :=
  scan_sound 4692477595 4647444480 1 75 [(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(70713431389,0),(82684604411,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(44529984161,0),(3,0),(71296198261,0),(7,0),(3,0),(115,0),(108839272061,0),(3,0),(11,0),(5,0),(3,0),(111827620771,0),(95,0),(3,0),(5,0),(60981103019,0),(3,0),(7,0),(143040472469,0),(3,0),(21396723721,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_21_171 : safe 4692477595 4647444480 1 171 19 :=
  scan_sound 4692477595 4647444480 1 171 [(3,0),(147344514619,0),(5,0),(3,0),(38718250021,0),(65,0),(3,0),(5,0),(11,0),(3,0),(69163317985,0),(9672079007,0),(3,0),(19383948883,0),(62011015721,0),(3,0),(7,0),(5,0),(3,0)] (by decide)
private lemma b_1_1_1_1_21 : barrier 4692477595 4647444480 1 := block (n:=67) (join z_1_1_1_1_21_75 z_1_1_1_1_21_171) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_22_75 : safe 4692477595 4647444480 2 75 48 :=
  scan_sound 4692477595 4647444480 2 75 [(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(65,0),(435972563207,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(12357063838943,0),(3,0),(4871974263719,0),(7,0),(3,0),(365,0),(65,0),(3,0),(11,0),(5,0),(3,0),(155,0),(5076780636143,0),(3,0),(5,0),(11474822270183,0),(3,0),(7,0),(95,0),(3,0),(12688608872399,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_22_171 : safe 4692477595 4647444480 2 171 19 :=
  scan_sound 4692477595 4647444480 2 171 [(3,0),(22666739306375,0),(5,0),(3,0),(13929448623047,0),(25153406567063,0),(3,0),(5,0),(11,0),(3,0),(2015,0),(4405827481439,0),(3,0),(95,0),(35335985681807,0),(3,0),(7,0),(5,0),(3,0)] (by decide)
private lemma b_1_1_1_1_22 : barrier 4692477595 4647444480 2 := block (n:=67) (join z_1_1_1_1_22_75 z_1_1_1_1_22_171) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_23_75 : safe 4692477595 4647444480 3 75 48 :=
  scan_sound 4692477595 4647444480 3 75 [(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(48443682112453,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(1152245465678753,0),(3,0),(493478721390349,0),(7,0),(3,0),(115,0),(2350880376538661,0),(3,0),(11,0),(5,0),(3,0),(1108136497286971,0),(1235,0),(3,0),(5,0),(2090781656056403,0),(3,0),(7,0),(1712953822743917,0),(3,0),(787036502932633,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_23_171 : safe 4692477595 4647444480 3 171 19 :=
  scan_sound 4692477595 4647444480 3 171 [(3,0),(365,0),(5,0),(3,0),(2155371877354141,0),(65,0),(3,0),(5,0),(11,0),(3,0),(3708194926918753,0),(3432475504777247,0),(3,0),(5931416250245323,0),(3602771118083321,0),(3,0),(7,0),(5,0),(3,0)] (by decide)
private lemma b_1_1_1_1_23 : barrier 4692477595 4647444480 3 := block (n:=67) (join z_1_1_1_1_23_75 z_1_1_1_1_23_171) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_24_75 : safe 4692477595 4647444480 4 75 37 :=
  scan_sound 4692477595 4647444480 4 75 [(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(104801418170062991,0),(155,0),(3,0),(20040270316715423,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(182570936821910495,0),(3,0),(86510170050815279,0),(7,0),(3,0),(290223912250165631,0),(214473623654677007,0),(3,0),(11,0),(5,0),(3,0)] (by decide)
private lemma b_1_1_1_1_24 : barrier 4692477595 4647444480 4 := block (n:=37) z_1_1_1_1_24_75 (by decide)
private lemma b_1_1_1_1_25 : barrier 4692477595 4647444480 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_1_1_1_26 : barrier 4692477595 4647444480 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_1_1_2 : certified 4692477595 4647444480 [] := by
  intro _ _
  refine ⟨by decide,?_⟩
  intro a lo hi
  interval_cases a
  · exact b_1_1_1_1_21
  · exact b_1_1_1_1_22
  · exact b_1_1_1_1_23
  · exact b_1_1_1_1_24
  · exact b_1_1_1_1_25
  · exact b_1_1_1_1_26

private lemma row_1_1_1_1 : certified 880555 860160 [73] := branch (takeCase row_1_1_1_1_1 (takeCase row_1_1_1_1_2 (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 3183741608879 (by decide)) (takeCase (fun _ => quick 201286540727351 (by decide)) (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_11_75 : safe 1992695965 1975196160 1 75 48 :=
  scan_sound 1992695965 1975196160 1 75 [(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(10063085303,0),(3,0),(16004069635,0),(7,0),(3,0),(115,0),(30532132283,0),(3,0),(11,0),(5,0),(3,0),(29437453093,0),(95,0),(3,0),(5,0),(2242292189,0),(3,0),(7,0),(15789819107,0),(3,0),(45879316303,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_11_171 : safe 1992695965 1975196160 1 171 29 :=
  scan_sound 1992695965 1975196160 1 171 [(3,0),(44932062925,0),(5,0),(3,0),(54694509523,0),(65,0),(3,0),(5,0),(11,0),(3,0),(23634414775,0),(10580402633,0),(3,0),(37244282101,0),(50825373743,0),(3,0),(7,0),(5,0),(3,0),(11,0),(32200661939,0),(3,0),(5,0),(7,0),(3,0),(13,0),(87927498647,1),(3,0),(95,0)] (by decide)
private lemma b_1_1_1_2_11 : barrier 1992695965 1975196160 1 := block (n:=77) (join z_1_1_1_2_11_75 z_1_1_1_2_11_171) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_12_75 : safe 1992695965 1975196160 2 75 48 :=
  scan_sound 1992695965 1975196160 2 75 [(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(4337513577353,0),(3,0),(1137883405697,0),(7,0),(3,0),(365,0),(65,0),(3,0),(11,0),(5,0),(3,0),(155,0),(5640390930425,0),(3,0),(5,0),(3678559222337,0),(3,0),(7,0),(95,0),(3,0),(2509045882649,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_12_171 : safe 1992695965 1975196160 2 171 29 :=
  scan_sound 1992695965 1975196160 2 171 [(3,0),(9643978005665,0),(5,0),(3,0),(360788786273,0),(8908130788625,0),(3,0),(5,0),(11,0),(3,0),(2015,0),(6154432421129,0),(3,0),(95,0),(426907700057,0),(3,0),(7,0),(5,0),(3,0),(11,0),(2015,0),(3,0),(5,0),(7,0),(3,0),(13,0),(9723594113609,0),(3,0),(365,0)] (by decide)
private lemma b_1_1_1_2_12 : barrier 1992695965 1975196160 2 := block (n:=77) (join z_1_1_1_2_12_75 z_1_1_1_2_12_171) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_13_75 : safe 1992695965 1975196160 3 75 48 :=
  scan_sound 1992695965 1975196160 3 75 [(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(45965100758519,0),(3,0),(539105566110379,0),(7,0),(3,0),(115,0),(411339008649683,0),(3,0),(11,0),(5,0),(3,0),(478033075577293,0),(1235,0),(3,0),(5,0),(1443212728188149,0),(3,0),(7,0),(185577798968651,0),(3,0),(1563060264902719,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_13_171 : safe 1992695965 1975196160 3 171 29 :=
  scan_sound 1992695965 1975196160 3 171 [(3,0),(365,0),(5,0),(3,0),(334388120050843,0),(65,0),(3,0),(5,0),(11,0),(3,0),(2224412117069623,0),(2062238359933001,0),(3,0),(451993019280829,0),(147404434155743,0),(3,0),(7,0),(5,0),(3,0),(11,0),(2474093323085627,0),(3,0),(5,0),(7,0),(3,0),(13,0),(2191064234509271,0),(3,0),(95,0)] (by decide)
private lemma b_1_1_1_2_13 : barrier 1992695965 1975196160 3 := block (n:=77) (join z_1_1_1_2_13_75 z_1_1_1_2_13_171) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_14_75 : safe 1992695965 1975196160 4 75 48 :=
  scan_sound 1992695965 1975196160 4 75 [(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(78757407601546889,0),(3,0),(64947990582001337,0),(7,0),(3,0),(77435616071151593,0),(137369291616025817,0),(3,0),(11,0),(5,0),(3,0),(161413917933539417,0),(21300198304213097,0),(3,0),(5,0),(155,0),(3,0),(7,0),(155,0),(3,0),(34908139872125609,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_14_171 : safe 1992695965 1975196160 4 171 3 :=
  scan_sound 1992695965 1975196160 4 171 [(3,0),(125462238270929657,0),(5,0)] (by decide)
private lemma b_1_1_1_2_14 : barrier 1992695965 1975196160 4 := block (n:=51) (join z_1_1_1_2_14_75 z_1_1_1_2_14_171) (by decide)
private lemma b_1_1_1_2_15 : barrier 1992695965 1975196160 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_1_1_2_16 : barrier 1992695965 1975196160 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_1_2_1 : certified 1992695965 1975196160 [] := by
  intro _ _
  refine ⟨by decide,?_⟩
  intro a lo hi
  interval_cases a
  · exact b_1_1_1_2_11
  · exact b_1_1_1_2_12
  · exact b_1_1_1_2_13
  · exact b_1_1_1_2_14
  · exact b_1_1_1_2_15
  · exact b_1_1_1_2_16

private lemma row_1_1_1_2 : certified 27297205 26691840 [73] := branch (takeCase row_1_1_1_2_1 (takeCase (fun _ => quick 8792893505 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 2010105535601 (by decide)) (takeCase (fun _ => quick 4696929851289833 (by decide)) (capEnd (by decide)))))))

private lemma row_1_1_1_3 : certified 846213355 827473920 [73] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_1_4 : certified 26232614005 25651718400 [73] := branch (takeCase (fun _ => quick 269370254537 (by decide)) (takeCase (fun _ => quick 8309997536129 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_1_5 : certified 813211034155 795203297280 [73] := branch (takeCase (fun _ => quick 95 (by decide)) (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide))))

private lemma row_1_1_1_6 : certified 25209542058805 24651302242560 [73] := branch (takeCase (fun _ => quick 61620135785225 (by decide)) (capEnd (by decide)))

private lemma row_1_1_1_7 : certified 781495803822955 764190369546240 [73] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_1_1 : certified 28405 26880 [31, 73] := branch (takeCase row_1_1_1_1 (takeCase row_1_1_1_2 (takeCase row_1_1_1_3 (takeCase row_1_1_1_4 (takeCase row_1_1_1_5 (takeCase row_1_1_1_6 (takeCase row_1_1_1_7 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_11_75 : safe 1478451845 1466644480 1 75 48 :=
  scan_sound 1478451845 1466644480 1 75 [(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(26650845183,0),(3,0),(7556642987,0),(7,0),(3,0),(115,0),(7020434851,0),(3,0),(11,0),(5,0),(3,0),(1411087421,0),(95,0),(3,0),(5,0),(16282143541,0),(3,0),(7,0),(10003377547,0),(3,0),(26056702871,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_11_171 : safe 1478451845 1466644480 1 171 40 :=
  scan_sound 1478451845 1466644480 1 171 [(3,0),(2985476261,0),(5,0),(3,0),(50483343611,0),(65,0),(3,0),(5,0),(11,0),(3,0),(36198903743,0),(27066474177,0),(3,0),(44825388941,0),(36064388471,0),(3,0),(7,0),(5,0),(3,0),(11,0),(29876144603,0),(3,0),(5,0),(7,0),(3,0),(13,0),(36013394847,0),(3,0),(95,0),(115,0),(3,0),(65,0),(5,0),(3,0),(12551505551,0),(43630274449,0),(3,0),(5,0),(13,0),(3,0)] (by decide)
private lemma b_1_1_2_1_11 : barrier 1478451845 1466644480 1 := block (n:=88) (join z_1_1_2_1_11_75 z_1_1_2_1_11_171) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_12_75 : safe 1478451845 1466644480 2 75 48 :=
  scan_sound 1478451845 1466644480 2 75 [(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(3356067954817,0),(3,0),(1388101215929,0),(7,0),(3,0),(365,0),(65,0),(3,0),(11,0),(5,0),(3,0),(155,0),(840638416753,0),(3,0),(5,0),(3425387433337,0),(3,0),(7,0),(95,0),(3,0),(7687442213777,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_12_171 : safe 1478451845 1466644480 2 171 40 :=
  scan_sound 1478451845 1466644480 2 171 [(3,0),(2100001212121,0),(5,0),(3,0),(5882965181081,0),(9072494951881,0),(3,0),(5,0),(11,0),(3,0),(2015,0),(7299249858049,0),(3,0),(95,0),(4190321124817,0),(3,0),(7,0),(5,0),(3,0),(11,0),(2015,0),(3,0),(5,0),(7,0),(3,0),(13,0),(6217443706177,0),(3,0),(365,0),(13277288851177,0),(3,0),(10135034176625,0),(5,0),(3,0),(95,0),(15182416099489,0),(3,0),(5,0),(13,0),(3,0)] (by decide)
private lemma b_1_1_2_1_12 : barrier 1478451845 1466644480 2 := block (n:=88) (join z_1_1_2_1_12_75 z_1_1_2_1_12_171) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_13_75 : safe 1478451845 1466644480 3 75 48 :=
  scan_sound 1478451845 1466644480 3 75 [(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(592720335134463,0),(3,0),(149549759178515,0),(7,0),(3,0),(115,0),(719656405542651,0),(3,0),(11,0),(5,0),(3,0),(493308299354021,0),(1235,0),(3,0),(5,0),(339230116359053,0),(3,0),(7,0),(61073501805747,0),(3,0),(138471476121863,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_13_171 : safe 1478451845 1466644480 3 171 40 :=
  scan_sound 1478451845 1466644480 3 171 [(3,0),(365,0),(5,0),(3,0),(900513653833091,0),(65,0),(3,0),(5,0),(11,0),(3,0),(1356221807681087,0),(286605267557697,0),(3,0),(1652585882273813,0),(747027859324071,0),(3,0),(7,0),(5,0),(3,0),(11,0),(1628495733885731,0),(3,0),(5,0),(7,0),(3,0),(13,0),(673805958469087,0),(3,0),(95,0),(1495,0),(3,0),(65,0),(5,0),(3,0),(65,0),(3489110192777905,0),(3,0),(5,0),(13,0),(3,0)] (by decide)
private lemma b_1_1_2_1_13 : barrier 1478451845 1466644480 3 := block (n:=88) (join z_1_1_2_1_13_75 z_1_1_2_1_13_171) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_14_75 : safe 1478451845 1466644480 4 75 48 :=
  scan_sound 1478451845 1466644480 4 75 [(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(30840221382572417,0),(3,0),(38150011777200689,0),(7,0),(3,0),(84973655045660641,0),(18768860932819281,0),(3,0),(11,0),(5,0),(3,0),(15628597231537873,0),(45769439971090529,0),(3,0),(5,0),(155,0),(3,0),(7,0),(155,0),(3,0),(202992885229426849,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_14_171 : safe 1478451845 1466644480 4 171 8 :=
  scan_sound 1478451845 1466644480 4 171 [(3,0),(101276658815693937,0),(5,0),(3,0),(242413924997810161,0),(112450001195972689,0),(3,0),(5,0)] (by decide)
private lemma b_1_1_2_1_14 : barrier 1478451845 1466644480 4 := block (n:=56) (join z_1_1_2_1_14_75 z_1_1_2_1_14_171) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_15_75 : safe 1478451845 1466644480 5 75 2 :=
  scan_sound 1478451845 1466644480 5 75 [(3,0),(7,0)] (by decide)
private lemma b_1_1_2_1_15 : barrier 1478451845 1466644480 5 := block (n:=2) z_1_1_2_1_15_75 (by decide)
private lemma b_1_1_2_1_16 : barrier 1478451845 1466644480 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_2_1_1 : certified 1478451845 1466644480 [] := by
  intro _ _
  refine ⟨by decide,?_⟩
  intro a lo hi
  interval_cases a
  · exact b_1_1_2_1_11
  · exact b_1_1_2_1_12
  · exact b_1_1_2_1_13
  · exact b_1_1_2_1_14
  · exact b_1_1_2_1_15
  · exact b_1_1_2_1_16

private lemma row_1_1_2_1 : certified 20252765 19819520 [73] := branch (takeCase row_1_1_2_1_1 (takeCase (fun _ => quick 16390126969 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 110276651206697 (by decide)) (takeCase (fun _ => quick 6700748150849761 (by decide)) (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_11_75 : safe 45832007195 45511811520 1 75 48 :=
  scan_sound 45832007195 45511811520 1 75 [(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(602641241891,0),(95,0),(3,0),(5,0),(1321805726635,0),(3,0),(7,0),(444332747029,0),(3,0),(440230666121,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_11_171 : safe 45832007195 45511811520 1 171 48 :=
  scan_sound 45832007195 45511811520 1 171 [(3,0),(716343373883,0),(5,0),(3,0),(489435631781,0),(65,0),(3,0),(5,0),(11,0),(3,0),(445532597345,0),(504019102879,0),(3,0),(1266423295955,0),(355168764841,0),(3,0),(7,0),(5,0),(3,0),(11,0),(1688503809733,0),(3,0),(5,0),(7,0),(3,0),(13,0),(1612010472577,0),(3,0),(95,0),(115,0),(3,0),(65,0),(5,0),(3,0),(405411663761,0),(808367640271,0),(3,0),(5,0),(13,0),(3,0),(1115378877677,0),(11,0),(3,0),(832631036255,0),(7,0),(3,0),(1702413841385,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_11_267 : safe 45832007195 45511811520 1 267 10 :=
  scan_sound 45832007195 45511811520 1 267 [(3,0),(2119424549531,0),(1855298625457,0),(3,0),(5,0),(2474096394019,0),(3,0),(861610234295,0),(1389762239245,0),(3,0)] (by decide)
private lemma b_1_1_2_2_11 : barrier 45832007195 45511811520 1 := block (n:=106) (join z_1_1_2_2_11_75 (join z_1_1_2_2_11_171 z_1_1_2_2_11_267)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_12_75 : safe 45832007195 45511811520 2 75 48 :=
  scan_sound 45832007195 45511811520 2 75 [(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(155,0),(124970376401839,0),(3,0),(5,0),(152677240108711,0),(3,0),(7,0),(95,0),(3,0),(149075293874191,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_12_171 : safe 45832007195 45511811520 2 171 48 :=
  scan_sound 45832007195 45511811520 2 171 [(3,0),(245796755837575,0),(5,0),(3,0),(109937862560263,0),(250949676732439,0),(3,0),(5,0),(11,0),(3,0),(2015,0),(61041166608607,0),(3,0),(95,0),(207350807881423,0),(3,0),(7,0),(5,0),(3,0),(11,0),(2015,0),(3,0),(5,0),(7,0),(3,0),(13,0),(415467535103263,0),(3,0),(365,0),(30128913973303,0),(3,0),(104685604378927,0),(5,0),(3,0),(95,0),(361150909375231,0),(3,0),(5,0),(13,0),(3,0),(259107067013815,0),(11,0),(3,0),(363582403675615,0),(7,0),(3,0),(65,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_12_267 : safe 45832007195 45511811520 2 267 10 :=
  scan_sound 45832007195 45511811520 2 267 [(3,0),(65,0),(364143323346367,0),(3,0),(5,0),(95,0),(3,0),(594641186649103,0),(365,0),(3,0)] (by decide)
private lemma b_1_1_2_2_12 : barrier 45832007195 45511811520 2 := block (n:=106) (join z_1_1_2_2_12_75 (join z_1_1_2_2_12_171 z_1_1_2_2_12_267)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_13_75 : safe 45832007195 45511811520 3 75 48 :=
  scan_sound 45832007195 45511811520 3 75 [(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(29869631526517691,0),(1235,0),(3,0),(5,0),(3067398600548563,0),(3,0),(7,0),(38449004175285997,0),(3,0),(27933018358409753,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_13_171 : safe 45832007195 45511811520 3 171 48 :=
  scan_sound 45832007195 45511811520 3 171 [(3,0),(365,0),(5,0),(3,0),(30752469204114461,0),(65,0),(3,0),(5,0),(11,0),(3,0),(39537482157448673,0),(41173253160253087,0),(3,0),(15131817747653963,0),(17022466745080441,0),(3,0),(7,0),(5,0),(3,0),(11,0),(20027436958860925,0),(3,0),(5,0),(7,0),(3,0),(13,0),(71189615006454337,0),(3,0),(95,0),(1495,0),(3,0),(65,0),(5,0),(3,0),(65,0),(116570258982395695,0),(3,0),(5,0),(13,0),(3,0),(78072909311311349,0),(11,0),(3,0),(103277578687872863,0),(7,0),(3,0),(150049231631517497,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_13_267 : safe 45832007195 45511811520 3 267 10 :=
  scan_sound 45832007195 45511811520 3 267 [(3,0),(2590899246928931,0),(10010101980273361,0),(3,0),(5,0),(107096580562056763,0),(3,0),(65,0),(192575659935547477,0),(3,0)] (by decide)
private lemma b_1_1_2_2_13 : barrier 45832007195 45511811520 3 := block (n:=106) (join z_1_1_2_2_13_75 (join z_1_1_2_2_13_171 z_1_1_2_2_13_267)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_14_75 : safe 45832007195 45511811520 4 75 10 :=
  scan_sound 45832007195 45511811520 4 75 [(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0)] (by decide)
private lemma b_1_1_2_2_14 : barrier 45832007195 45511811520 4 := block (n:=10) z_1_1_2_2_14_75 (by decide)
private lemma b_1_1_2_2_15 : barrier 45832007195 45511811520 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_1_2_2_16 : barrier 45832007195 45511811520 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_2_2_1 : certified 45832007195 45511811520 [] := by
  intro _ _
  refine ⟨by decide,?_⟩
  intro a lo hi
  interval_cases a
  · exact b_1_1_2_2_11
  · exact b_1_1_2_2_12
  · exact b_1_1_2_2_13
  · exact b_1_1_2_2_14
  · exact b_1_1_2_2_15
  · exact b_1_1_2_2_16

private lemma row_1_1_2_2 : certified 627835715 615024480 [73] := branch (takeCase row_1_1_2_2_1 (takeCase (fun _ => quick 608127383047 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 3001806129342007 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_2_3 : certified 19462907165 19066378240 [73] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_2_4 : certified 603350122115 591058344800 [73] := branch (takeCase (fun _ => quick 1248998222559 (by decide)) (takeCase (fun _ => quick 390690482098183 (by decide)) (capEnd (by decide))))

private lemma row_1_1_2_5 : certified 18703853785565 18322809308160 [73] := branch (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide)))

private lemma row_1_1_2_6 : certified 579819467352515 568007089172320 [73] := branch (takeCase (fun _ => quick 2281602712350687 (by decide)) (capEnd (by decide)))

private lemma row_1_1_2 : certified 653315 619360 [31, 73] := branch (takeCase row_1_1_2_1 (takeCase row_1_1_2_2 (takeCase row_1_1_2_3 (takeCase row_1_1_2_4 (takeCase row_1_1_2_5 (takeCase row_1_1_2_6 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_11_75 : safe 34004392435 33735475200 1 75 48 :=
  scan_sound 34004392435 33735475200 1 75 [(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(110762403929,0),(3,0),(509939848333,0),(7,0),(3,0),(115,0),(369919017557,0),(3,0),(11,0),(5,0),(3,0),(317922727627,0),(95,0),(3,0),(5,0),(950131569299,0),(3,0),(7,0),(69411107501,0),(3,0),(491159081089,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_11_171 : safe 34004392435 33735475200 1 171 41 :=
  scan_sound 34004392435 33735475200 1 171 [(3,0),(463126507171,0),(5,0),(3,0),(927287247037,0),(65,0),(3,0),(5,0),(11,0),(3,0),(218339929753,0),(592726054631,0),(3,0),(558360520699,0),(1194163650977,0),(3,0),(7,0),(5,0),(3,0),(11,0),(339748895453,0),(3,0),(5,0),(7,0),(3,0),(13,0),(40811494841,0),(3,0),(95,0),(115,0),(3,0),(65,0),(5,0),(3,0),(1224664694857,0),(628260132503,0),(3,0),(5,0),(13,0),(3,0),(859673221573,0)] (by decide)
private lemma b_1_1_3_1_11 : barrier 34004392435 33735475200 1 := block (n:=89) (join z_1_1_3_1_11_75 z_1_1_3_1_11_171) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_12_75 : safe 34004392435 33735475200 2 75 48 :=
  scan_sound 34004392435 33735475200 2 75 [(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(92315529636647,0),(3,0),(3396445366703,0),(7,0),(3,0),(365,0),(65,0),(3,0),(11,0),(5,0),(3,0),(155,0),(49287623625143,0),(3,0),(5,0),(167021235806447,0),(3,0),(7,0),(95,0),(3,0),(151892009345687,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_12_171 : safe 34004392435 33735475200 2 171 41 :=
  scan_sound 34004392435 33735475200 2 171 [(3,0),(15899222951567,0),(5,0),(3,0),(78416865775823,0),(96469664787743,0),(3,0),(5,0),(11,0),(3,0),(2015,0),(180030599174567,0),(3,0),(95,0),(138175759356503,0),(3,0),(7,0),(5,0),(3,0),(11,0),(2015,0),(3,0),(5,0),(7,0),(3,0),(13,0),(309036015606887,0),(3,0),(365,0),(111906874308863,0),(3,0),(83827960392887,0),(5,0),(3,0),(95,0),(214544859222023,0),(3,0),(5,0),(13,0),(3,0),(198803220239423,0)] (by decide)
private lemma b_1_1_3_1_12 : barrier 34004392435 33735475200 2 := block (n:=89) (join z_1_1_3_1_12_75 z_1_1_3_1_12_171) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_13_75 : safe 34004392435 33735475200 3 75 48 :=
  scan_sound 34004392435 33735475200 3 75 [(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(13660640025461081,0),(3,0),(1331327748772453,0),(7,0),(3,0),(115,0),(14491818512112317,0),(3,0),(11,0),(5,0),(3,0),(5300357717432227,0),(1235,0),(3,0),(5,0),(9647288570377211,0),(3,0),(7,0),(4189810894663109,0),(3,0),(689275561368721,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_13_171 : safe 34004392435 33735475200 3 171 41 :=
  scan_sound 34004392435 33735475200 3 171 [(3,0),(365,0),(5,0),(3,0),(32727223969219957,0),(65,0),(3,0),(5,0),(11,0),(3,0),(15255738545538073,0),(9093400020929639,0),(3,0),(50779751659907251,0),(8051538464993777,0),(3,0),(7,0),(5,0),(3,0),(11,0),(27390565118167253,0),(3,0),(5,0),(7,0),(3,0),(13,0),(23189057746824569,0),(3,0),(95,0),(1495,0),(3,0),(65,0),(5,0),(3,0),(65,0),(10640854873104503,0),(3,0),(5,0),(13,0),(3,0),(74237644568592013,0)] (by decide)
private lemma b_1_1_3_1_13 : barrier 34004392435 33735475200 3 := block (n:=89) (join z_1_1_3_1_13_75 z_1_1_3_1_13_171) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_14_75 : safe 34004392435 33735475200 4 75 13 :=
  scan_sound 34004392435 33735475200 4 75 [(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0)] (by decide)
private lemma b_1_1_3_1_14 : barrier 34004392435 33735475200 4 := block (n:=13) z_1_1_3_1_14_75 (by decide)
private lemma b_1_1_3_1_15 : barrier 34004392435 33735475200 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_1_3_1_16 : barrier 34004392435 33735475200 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_3_1_1 : certified 34004392435 33735475200 [] := by
  intro _ _
  refine ⟨by decide,?_⟩
  intro a lo hi
  interval_cases a
  · exact b_1_1_3_1_11
  · exact b_1_1_3_1_12
  · exact b_1_1_3_1_13
  · exact b_1_1_3_1_14
  · exact b_1_1_3_1_15
  · exact b_1_1_3_1_16

private lemma row_1_1_3_1 : certified 465813595 455884800 [73] := branch (takeCase row_1_1_3_1_1 (takeCase (fun _ => quick 351301681391 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 543282093566399 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_3_2 : certified 14440221445 14146675200 [73] := branch (takeCase (fun _ => quick 23450807033 (by decide)) (takeCase (fun _ => quick 10723035949361 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_3_3 : certified 447646864795 438561177600 [73] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_1_3_4 : certified 13877052808645 13595410752000 [73] := branch (takeCase (fun _ => quick 183389347671353 (by decide)) (capEnd (by decide)))

private lemma row_1_1_3_5 : certified 430188637067995 421457747558400 [73] := branch (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide)))

private lemma row_1_1_3 : certified 15026245 14246400 [31, 73] := branch (takeCase row_1_1_3_1 (takeCase row_1_1_3_2 (takeCase row_1_1_3_3 (takeCase row_1_1_3_4 (takeCase row_1_1_3_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_1_1_4_1 : certified 10713712685 10485386240 [73] := branch (takeCase (fun _ => quick 100568520305 (by decide)) (takeCase (fun _ => quick 10716609302761 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_4_2 : certified 332125093235 325374641760 [73] := branch (takeCase (fun _ => quick 4516399606255 (by decide)) (takeCase (fun _ => quick 288120050306071 (by decide)) (capEnd (by decide))))

private lemma row_1_1_4_3 : certified 10295877890285 10086941562880 [73] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_1_4_4 : certified 319172214598835 312695516117600 [73] := branch (takeCase (fun _ => quick 1493329326216111 (by decide)) (capEnd (by decide)))

private lemma row_1_1_4 : certified 345603635 327668320 [31, 73] := branch (takeCase row_1_1_4_1 (takeCase row_1_1_4_2 (takeCase row_1_1_4_3 (takeCase row_1_1_4_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_1_5_1 : certified 246415391755 241163919360 [73] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_1_5_2 : certified 7638877144405 7483617872640 [73] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_1_5_3 : certified 236805191476555 231999690424320 [73] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_1_5 : certified 7948883605 7536372480 [31, 73] := branch (takeCase row_1_1_5_1 (takeCase row_1_1_5_2 (takeCase row_1_1_5_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_1_6_1 : certified 5667554010365 5546770181120 [73] := branch (takeCase (fun _ => quick 37825806321249 (by decide)) (takeCase (fun _ => quick 301517824682329 (by decide)) (capEnd (by decide))))

private lemma row_1_1_6_2 : certified 175694174321315 172123212182880 [73] := branch (takeCase (fun _ => quick 1074790846053823 (by decide)) (capEnd (by decide)))

private lemma row_1_1_6 : certified 182824322915 173336568160 [31, 73] := branch (takeCase row_1_1_6_1 (takeCase row_1_1_6_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_1_7_1 : certified 130353742238395 127575714201600 [73] := branch (takeCase (fun _ => quick 1631535134595143 (by decide)) (capEnd (by decide)))

private lemma row_1_1_7 : certified 4204959427045 3986741068800 [31, 73] := branch (takeCase row_1_1_7_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_1_8 : certified 96714066822035 91695044583520 [31, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_1_9 : certified 2224423536906805 2108986025422080 [31, 73] := branch (capEnd (by decide))

private lemma row_1_1_10 : certified 51161741348856515 48506678584708960 [31, 73] := branch (capEnd (by decide))

private lemma row_1_1 : certified 1235 1120 [23, 31, 73] := branch (takeCase row_1_1_1 (takeCase row_1_1_2 (takeCase row_1_1_3 (takeCase row_1_1_4 (takeCase row_1_1_5 (takeCase row_1_1_6 (takeCase row_1_1_7 (takeCase row_1_1_8 (takeCase row_1_1_9 (takeCase row_1_1_10 (capEnd (by decide))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_11_75 : safe 1221329785 1212567552 1 75 48 :=
  scan_sound 1221329785 1212567552 1 75 [(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(31895162471,0),(3,0),(11,0),(5,0),(3,0),(15854779897,0),(19,0),(3,0),(5,0),(89685446033,0),(3,0),(7,0),(19045727279,0),(3,0),(89165330251,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_11_171 : safe 1221329785 1212567552 1 171 48 :=
  scan_sound 1221329785 1212567552 1 171 [(3,0),(149785255489,0),(5,0),(3,0),(10352423647,0),(13,0),(3,0),(5,0),(11,0),(3,0),(198481636435,0),(182175592493,0),(3,0),(49735159561,0),(14674086827,0),(3,0),(7,0),(5,0),(3,0),(11,0),(144888785471,0),(3,0),(5,0),(7,0),(3,0),(13,0),(204104108723,0),(3,0),(19,0),(115,0),(3,0),(13,0),(5,0),(3,0),(21025776355,0),(253956079805,0),(3,0),(5,0),(13,0),(3,0),(105992082487,0),(11,0),(3,0),(263095223533,0),(7,0),(3,0),(239305653355,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_11_267 : safe 1221329785 1212567552 1 267 6 :=
  scan_sound 1221329785 1212567552 1 267 [(3,0),(36423146593,0),(104022328643,0),(3,0),(5,0),(245228573561,0)] (by decide)
private lemma b_1_2_1_1_11 : barrier 1221329785 1212567552 1 := block (n:=102) (join z_1_2_1_1_11_75 (join z_1_2_1_1_11_171 z_1_2_1_1_11_267)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_12_75 : safe 1221329785 1212567552 2 75 48 :=
  scan_sound 1221329785 1212567552 2 75 [(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(31,0),(15082309663517,0),(3,0),(5,0),(26371104197765,0),(3,0),(7,0),(19,0),(3,0),(31207942096061,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_12_171 : safe 1221329785 1212567552 2 171 48 :=
  scan_sound 1221329785 1212567552 2 171 [(3,0),(15865201253,0),(5,0),(3,0),(34173916893989,0),(36551585588885,0),(3,0),(5,0),(11,0),(3,0),(403,0),(29776708742765,0),(3,0),(19,0),(31139917455869,0),(3,0),(7,0),(5,0),(3,0),(11,0),(403,0),(3,0),(5,0),(7,0),(3,0),(13,0),(57681785834669,0),(3,0),(73,0),(47911972081973,0),(3,0),(60977346948125,0),(5,0),(3,0),(19,0),(26062335454349,0),(3,0),(5,0),(13,0),(3,0),(3216996842741,0),(11,0),(3,0),(60636648413165,0),(7,0),(3,0),(13,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_12_267 : safe 1221329785 1212567552 2 267 6 :=
  scan_sound 1221329785 1212567552 2 267 [(3,0),(13,0),(69082719776909,0),(3,0),(5,0),(19,0)] (by decide)
private lemma b_1_2_1_1_12 : barrier 1221329785 1212567552 2 := block (n:=102) (join z_1_2_1_1_12_75 (join z_1_2_1_1_12_171 z_1_2_1_1_12_267)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_13_75 : safe 1221329785 1212567552 3 75 48 :=
  scan_sound 1221329785 1212567552 3 75 [(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(149030106382657,0),(247,0),(3,0),(5,0),(176268196696841,0),(3,0),(7,0),(819498579030071,0),(3,0),(1018685603125243,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_13_171 : safe 1221329785 1212567552 3 171 48 :=
  scan_sound 1221329785 1212567552 3 171 [(3,0),(365,0),(5,0),(3,0),(239449508702407,0),(13,0),(3,0),(5,0),(11,0),(3,0),(7392061163305171,0),(1228248800664749,0),(3,0),(85059744946417,0),(1468367774247707,0),(3,0),(7,0),(5,0),(3,0),(11,0),(10577366275241447,0),(3,0),(5,0),(7,0),(3,0),(13,0),(2184128167766003,0),(3,0),(95,0),(1495,0),(3,0),(65,0),(5,0),(3,0),(65,0),(3590320207910237,0),(3,0),(5,0),(13,0),(3,0),(9515513776932559,0),(11,0),(3,0),(781973362461421,0),(7,0),(3,0),(3651290709573979,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_13_267 : safe 1221329785 1212567552 3 267 6 :=
  scan_sound 1221329785 1212567552 3 267 [(3,0),(3687163313258233,0),(757724184485027,0),(3,0),(5,0),(3410430458840513,0)] (by decide)
private lemma b_1_2_1_1_13 : barrier 1221329785 1212567552 3 := block (n:=102) (join z_1_2_1_1_13_75 (join z_1_2_1_1_13_171 z_1_2_1_1_13_267)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_14_75 : safe 1221329785 1212567552 4 75 48 :=
  scan_sound 1221329785 1212567552 4 75 [(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(376410916700448509,0),(108482687651582285,0),(3,0),(5,0),(31,0),(3,0),(7,0),(31,0),(3,0),(291995762009363597,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_14_171 : safe 1221329785 1212567552 4 171 12 :=
  scan_sound 1221329785 1212567552 4 171 [(3,0),(757216443082626077,0),(5,0),(3,0),(196088357501614493,0),(39208118355085949,0),(3,0),(5,0),(11,0),(3,0),(275247144306329837,0),(1524083512638450413,0)] (by decide)
private lemma b_1_2_1_1_14 : barrier 1221329785 1212567552 4 := block (n:=60) (join z_1_2_1_1_14_75 z_1_2_1_1_14_171) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_15_75 : safe 1221329785 1212567552 5 75 3 :=
  scan_sound 1221329785 1212567552 5 75 [(3,0),(7,0),(0,0)] (by decide)
private lemma b_1_2_1_1_15 : barrier 1221329785 1212567552 5 := block (n:=3) z_1_2_1_1_15_75 (by decide)
private lemma b_1_2_1_1_16 : barrier 1221329785 1212567552 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_2_1_1_1 : certified 1221329785 1212567552 [] := by
  intro _ _
  refine ⟨by decide,?_⟩
  intro a lo hi
  interval_cases a
  · exact b_1_2_1_1_11
  · exact b_1_2_1_1_12
  · exact b_1_2_1_1_13
  · exact b_1_2_1_1_14
  · exact b_1_2_1_1_15
  · exact b_1_2_1_1_16

private lemma row_1_2_1_1 : certified 16730545 16386048 [73] := branch (takeCase row_1_2_1_1_1 (takeCase (fun _ => quick 77444531333 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 176268959721845 (by decide)) (takeCase (fun _ => quick 27752950752769997 (by decide)) (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_2_11_75 : safe 37861223335 37627486848 1 75 48 :=
  scan_sound 37861223335 37627486848 1 75 [(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(61355211761,0),(3,0),(93232141141,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_2_11_171 : safe 37861223335 37627486848 1 171 48 :=
  scan_sound 37861223335 37627486848 1 171 [(3,0),(3835347347359,0),(5,0),(3,0),(467881417537,0),(13,0),(3,0),(5,0),(11,0),(3,0),(4809578282317,0),(2511447013427,0),(3,0),(3038044638679,0),(916255222517,0),(3,0),(7,0),(5,0),(3,0),(11,0),(5780328657377,0),(3,0),(5,0),(7,0),(3,0),(13,0),(1052521304813,0),(3,0),(19,0),(115,0),(3,0),(13,0),(5,0),(3,0),(1523643538621,0),(5337761445539,0),(3,0),(5,0),(13,0),(3,0),(4305691893481,0),(11,0),(3,0),(8577278900851,0),(7,0),(3,0),(1048102496821,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_2_11_267 : safe 37861223335 37627486848 1 267 29 :=
  scan_sound 37861223335 37627486848 1 267 [(3,0),(467446279039,0),(2156816858717,0),(3,0),(5,0),(7999275933287,0),(3,0),(351875528299,0),(7146003166601,0),(3,0),(7,0),(17,0),(3,0),(6708966402487,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(2871674282945,0),(3,0),(13,0),(5705647823627,0),(3,0),(9144522317935,0),(11,0),(3,0),(17,0)] (by decide)
private lemma b_1_2_1_2_11 : barrier 37861223335 37627486848 1 := block (n:=125) (join z_1_2_1_2_11_75 (join z_1_2_1_2_11_171 z_1_2_1_2_11_267)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_2_12_75 : safe 37861223335 37627486848 2 75 48 :=
  scan_sound 37861223335 37627486848 2 75 [(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(19,0),(3,0),(964260786700835,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_2_12_171 : safe 37861223335 37627486848 2 171 48 :=
  scan_sound 37861223335 37627486848 2 171 [(3,0),(47762097951227,0),(5,0),(3,0),(1054814583300923,0),(800816160305099,0),(3,0),(5,0),(11,0),(3,0),(403,0),(952621078611059,0),(3,0),(19,0),(493640549670755,0),(3,0),(7,0),(5,0),(3,0),(11,0),(403,0),(3,0),(5,0),(7,0),(3,0),(13,0),(827756448281267,0),(3,0),(73,0),(866520446896043,0),(3,0),(1208525987829827,0),(5,0),(3,0),(19,0),(113765513340371,0),(3,0),(5,0),(13,0),(3,0),(1096923756663659,0),(11,0),(3,0),(1851033404102003,0),(7,0),(3,0),(13,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_2_12_267 : safe 37861223335 37627486848 2 267 29 :=
  scan_sound 37861223335 37627486848 2 267 [(3,0),(13,0),(2274441250297043,0),(3,0),(5,0),(19,0),(3,0),(2042907315834659,0),(73,0),(3,0),(7,0),(17,0),(3,0),(74557426819499,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(2860666005929915,0),(3,0),(19,0),(3502050986177123,0),(3,0),(795303349013147,0),(11,0),(3,0),(17,0)] (by decide)
private lemma b_1_2_1_2_12 : barrier 37861223335 37627486848 2 := block (n:=125) (join z_1_2_1_2_12_75 (join z_1_2_1_2_12_171 z_1_2_1_2_12_267)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_2_13_75 : safe 37861223335 37627486848 3 75 48 :=
  scan_sound 37861223335 37627486848 3 75 [(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(9318785043910889,0),(3,0),(16677621870380197,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_2_13_171 : safe 37861223335 37627486848 3 171 48 :=
  scan_sound 37861223335 37627486848 3 171 [(3,0),(365,0),(5,0),(3,0),(17621333639148121,0),(13,0),(3,0),(5,0),(11,0),(3,0),(6634251599929549,0),(15050906647852979,0),(3,0),(47116021017723631,0),(54277162917793157,0),(3,0),(7,0),(5,0),(3,0),(11,0),(165613260365262137,0),(3,0),(5,0),(7,0),(3,0),(13,0),(12390530410204589,0),(3,0),(95,0),(1495,0),(3,0),(65,0),(5,0),(3,0),(65,0),(191839814613382403,0),(3,0),(5,0),(13,0),(3,0),(290105504974124881,0),(11,0),(3,0),(22017413780465011,0),(7,0),(3,0),(77371178212990789,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_2_13_267 : safe 37861223335 37627486848 3 267 20 :=
  scan_sound 37861223335 37627486848 3 267 [(3,0),(29178417982645735,0),(84559087694766845,0),(3,0),(5,0),(23967537286331423,0),(3,0),(13,0),(83869812061743665,0),(3,0),(7,0),(17,0),(3,0),(173234107155389839,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0)] (by decide)
private lemma b_1_2_1_2_13 : barrier 37861223335 37627486848 3 := block (n:=116) (join z_1_2_1_2_13_75 (join z_1_2_1_2_13_171 z_1_2_1_2_13_267)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_2_14_75 : safe 37861223335 37627486848 4 75 12 :=
  scan_sound 37861223335 37627486848 4 75 [(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0)] (by decide)
private lemma b_1_2_1_2_14 : barrier 37861223335 37627486848 4 := block (n:=12) z_1_2_1_2_14_75 (by decide)
private lemma b_1_2_1_2_15 : barrier 37861223335 37627486848 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_2_1_2_16 : barrier 37861223335 37627486848 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_2_1_2_1 : certified 37861223335 37627486848 [] := by
  intro _ _
  refine ⟨by decide,?_⟩
  intro a lo hi
  interval_cases a
  · exact b_1_2_1_2_11
  · exact b_1_2_1_2_12
  · exact b_1_2_1_2_13
  · exact b_1_2_1_2_14
  · exact b_1_2_1_2_15
  · exact b_1_2_1_2_16

private lemma row_1_2_1_2 : certified 518646895 508479552 [73] := branch (takeCase row_1_2_1_2_1 (takeCase (fun _ => quick 327984936347 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 14414071321023275 (by decide)) (capEnd (by decide))))))

private lemma row_1_2_1_3 : certified 16078053745 15763378176 [73] := branch (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_1_4 : certified 498419666095 488665235520 [73] := branch (takeCase (fun _ => quick 3173227005491 (by decide)) (takeCase (fun _ => quick 301482978735707 (by decide)) (capEnd (by decide))))

private lemma row_1_2_1_5 : certified 15451009648945 15148622813184 [73] := branch (takeCase (fun _ => quick 19 (by decide)) (capEnd (by decide)))

private lemma row_1_2_1_6 : certified 478981299117295 469607307720768 [73] := branch (takeCase (fun _ => quick 8461753682943731 (by decide)) (capEnd (by decide)))

private lemma row_1_2_1 : certified 539695 512064 [31, 73] := branch (takeCase row_1_2_1_1 (takeCase row_1_2_1_2 (takeCase row_1_2_1_3 (takeCase row_1_2_1_4 (takeCase row_1_2_1_5 (takeCase row_1_2_1_6 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))))

private lemma row_1_2_2_1 : certified 384802535 377561856 [73] := branch (takeCase (fun _ => quick 11065896091 (by decide)) (takeCase (fun _ => quick 1733946662851 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 9040200957392467 (by decide)) (capEnd (by decide))))))

private lemma row_1_2_2_2 : certified 11928878585 11716216344 [73] := branch (takeCase (fun _ => quick 189765893461 (by decide)) (takeCase (fun _ => quick 29886334031245 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_2_3 : certified 369795236135 363214505472 [73] := branch (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide))))

private lemma row_1_2_2_4 : certified 11463652320185 11259661468440 [73] := branch (takeCase (fun _ => quick 147049503766741 (by decide)) (capEnd (by decide)))

private lemma row_1_2_2_5 : certified 355373221925735 349049517320448 [73] := branch (takeCase (fun _ => quick 19 (by decide)) (capEnd (by decide)))

private lemma row_1_2_2 : certified 12412985 11798808 [31, 73] := branch (takeCase row_1_2_2_1 (takeCase row_1_2_2_2 (takeCase row_1_2_2_3 (takeCase row_1_2_2_4 (takeCase row_1_2_2_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_1_2_3_1 : certified 8850458305 8684605440 [73] := branch (takeCase (fun _ => quick 102740989469 (by decide)) (takeCase (fun _ => quick 5035528179509 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_3_2 : certified 274364207455 269494162560 [73] := branch (takeCase (fun _ => quick 186913087811 (by decide)) (takeCase (fun _ => quick 80981495431595 (by decide)) (capEnd (by decide))))

private lemma row_1_2_3_3 : certified 8505290431105 8354590433280 [73] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_2_3_4 : certified 263664003364255 258992574825600 [73] := branch (takeCase (fun _ => quick 3735782073127427 (by decide)) (capEnd (by decide)))

private lemma row_1_2_3 : certified 285498655 271393920 [31, 73] := branch (takeCase row_1_2_3_1 (takeCase row_1_2_3_2 (takeCase row_1_2_3_3 (takeCase row_1_2_3_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_2_4_1 : certified 203560541015 199746607872 [73] := branch (takeCase (fun _ => quick 7670551911403 (by decide)) (takeCase (fun _ => quick 626127362653843 (by decide)) (capEnd (by decide))))

private lemma row_1_2_4_2 : certified 6310376771465 6198386925528 [73] := branch (takeCase (fun _ => quick 330039154628485 (by decide)) (takeCase (fun _ => quick 17733945517158589 (by decide)) (capEnd (by decide))))

private lemma row_1_2_4_3 : certified 195621679915415 192156236772864 [73] := branch (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide)))

private lemma row_1_2_4 : certified 6566469065 6242081496 [31, 73] := branch (takeCase row_1_2_4_1 (takeCase row_1_2_4_2 (takeCase row_1_2_4_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_2_5_1 : certified 4681892443345 4594172663808 [73] := branch (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide))))

private lemma row_1_2_5_2 : certified 145138665743695 142562920473792 [73] := branch (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide)))

private lemma row_1_2_5 : certified 151028788495 143567895744 [31, 73] := branch (takeCase row_1_2_5_1 (takeCase row_1_2_5_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_2_6_1 : certified 107683526196935 105665971950336 [73] := branch (takeCase (fun _ => quick 3053444269709371 (by decide)) (capEnd (by decide)))

private lemma row_1_2_6 : certified 3473662135385 3302061623448 [31, 73] := branch (takeCase row_1_2_6_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_2_7 : certified 79894229113855 75947417360640 [31, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_2_8 : certified 1837567269618665 1746790599316056 [31, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_2_9 : certified 42264047201229295 40176183784290624 [31, 73] := branch (capEnd (by decide))

private lemma row_1_2 : certified 23465 21336 [23, 31, 73] := branch (takeCase row_1_2_1 (takeCase row_1_2_2 (takeCase row_1_2_3 (takeCase row_1_2_4 (takeCase row_1_2_5 (takeCase row_1_2_6 (takeCase row_1_2_7 (takeCase row_1_2_8 (takeCase row_1_2_9 (capEnd (by decide)))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_11_75 : safe 23205265915 23041966080 1 75 48 :=
  scan_sound 23205265915 23041966080 1 75 [(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(524685755203,0),(95,0),(3,0),(5,0),(360578963531,0),(3,0),(7,0),(684255997685,0),(3,0),(592807772905,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_11_171 : safe 23205265915 23041966080 1 171 48 :=
  scan_sound 23205265915 23041966080 1 171 [(3,0),(503042153179,0),(5,0),(3,0),(483863335813,0),(11765,0),(3,0),(5,0),(11,0),(3,0),(784109726401,0),(147046012607,0),(3,0),(451021402099,0),(891904780553,0),(3,0),(7,0),(5,0),(3,0),(11,0),(604601592485,0),(3,0),(5,0),(7,0),(3,0),(13,0),(49313996513,0),(3,0),(95,0),(115,0),(3,0),(65,0),(5,0),(3,0),(443375684593,0),(1053970175471,0),(3,0),(5,0),(13,0),(3,0),(932663560141,0),(11,0),(3,0),(865164011263,0),(7,0),(3,0),(209468165449,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_11_267 : safe 23205265915 23041966080 1 267 9 :=
  scan_sound 23205265915 23041966080 1 267 [(3,0),(402151737403,0),(652764490769,0),(3,0),(5,0),(880624060355,0),(3,0),(1173062437591,0),(1266547712237,0)] (by decide)
private lemma b_1_3_1_1_11 : barrier 23205265915 23041966080 1 := block (n:=105) (join z_1_3_1_1_11_75 (join z_1_3_1_1_11_171 z_1_3_1_1_11_267)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_12_75 : safe 23205265915 23041966080 2 75 48 :=
  scan_sound 23205265915 23041966080 2 75 [(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(155,0),(69803019636239,0),(3,0),(5,0),(25746278179847,0),(3,0),(7,0),(95,0),(3,0),(67785866805743,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_12_171 : safe 23205265915 23041966080 2 171 48 :=
  scan_sound 23205265915 23041966080 2 171 [(3,0),(22863068730023,0),(5,0),(3,0),(115889478190823,0),(905,0),(3,0),(5,0),(11,0),(3,0),(2015,0),(160728790464383,0),(3,0),(95,0),(157843477993391,0),(3,0),(7,0),(5,0),(3,0),(11,0),(2015,0),(3,0),(5,0),(7,0),(3,0),(13,0),(44571505055807,0),(3,0),(365,0),(3368656904855,0),(3,0),(141827981879567,0),(5,0),(3,0),(95,0),(89227780326623,0),(3,0),(5,0),(13,0),(3,0),(12152468475863,0),(11,0),(3,0),(37511240165375,0),(7,0),(3,0),(65,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_12_267 : safe 23205265915 23041966080 2 267 9 :=
  scan_sound 23205265915 23041966080 2 267 [(3,0),(65,0),(240777877307615,0),(3,0),(5,0),(95,0),(3,0),(60211798767983,0),(365,0)] (by decide)
private lemma b_1_3_1_1_12 : barrier 23205265915 23041966080 2 := block (n:=105) (join z_1_3_1_1_12_75 (join z_1_3_1_1_12_171 z_1_3_1_1_12_267)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_13_75 : safe 23205265915 23041966080 3 75 48 :=
  scan_sound 23205265915 23041966080 3 75 [(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(4620076183792603,0),(1235,0),(3,0),(5,0),(17338085231188979,0),(3,0),(7,0),(5363949229816781,0),(3,0),(10446719785997689,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_13_171 : safe 23205265915 23041966080 3 171 48 :=
  scan_sound 23205265915 23041966080 3 171 [(3,0),(365,0),(5,0),(3,0),(15642075012272893,0),(11765,0),(3,0),(5,0),(11,0),(3,0),(16022038920215617,0),(3092523690641471,0),(3,0),(23076242166156139,0),(9865714597140953,0),(3,0),(7,0),(5,0),(3,0),(11,0),(25886255716627805,0),(3,0),(5,0),(7,0),(3,0),(13,0),(33698592333542561,0),(3,0),(95,0),(1495,0),(3,0),(65,0),(5,0),(3,0),(65,0),(64596530535162575,0),(3,0),(5,0),(13,0),(3,0),(15664665682677205,0),(11,0),(3,0),(499578474932479,0),(7,0),(3,0),(8178662974141081,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_13_267 : safe 23205265915 23041966080 3 267 9 :=
  scan_sound 23205265915 23041966080 3 267 [(3,0),(42512251435408963,0),(36813675794539313,0),(3,0),(5,0),(33864648050845019,0),(3,0),(65,0),(8211503607118901,0)] (by decide)
private lemma b_1_3_1_1_13 : barrier 23205265915 23041966080 3 := block (n:=105) (join z_1_3_1_1_13_75 (join z_1_3_1_1_13_171 z_1_3_1_1_13_267)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_14_75 : safe 23205265915 23041966080 4 75 17 :=
  scan_sound 23205265915 23041966080 4 75 [(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0)] (by decide)
private lemma b_1_3_1_1_14 : barrier 23205265915 23041966080 4 := block (n:=17) z_1_3_1_1_14_75 (by decide)
private lemma b_1_3_1_1_15 : barrier 23205265915 23041966080 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_3_1_1_16 : barrier 23205265915 23041966080 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_3_1_1_1 : certified 23205265915 23041966080 [] := by
  intro _ _
  refine ⟨by decide,?_⟩
  intro a lo hi
  interval_cases a
  · exact b_1_3_1_1_11
  · exact b_1_3_1_1_12
  · exact b_1_3_1_1_13
  · exact b_1_3_1_1_14
  · exact b_1_3_1_1_15
  · exact b_1_3_1_1_16

private lemma row_1_3_1_1 : certified 317880355 311377920 [73] := branch (takeCase row_1_3_1_1_1 (takeCase (fun _ => quick 191624872967 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 337886947434839 (by decide)) (capEnd (by decide))))))

private lemma row_1_3_1_2 : certified 9854291005 9662446080 [73] := branch (takeCase (fun _ => quick 120699424289 (by decide)) (takeCase (fun _ => quick 9466826762009 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_1_3 : certified 305483021155 299545559040 [73] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_3_1_4 : certified 9469973655805 9285922060800 [73] := branch (takeCase (fun _ => quick 23487232161377 (by decide)) (takeCase (fun _ => quick 7162108212960089 (by decide)) (capEnd (by decide))))

private lemma row_1_3_1_5 : certified 293569183329955 287863593615360 [73] := branch (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide)))

private lemma row_1_3_1 : certified 10254205 9730560 [31, 73] := branch (takeCase row_1_3_1_1 (takeCase row_1_3_1_2 (takeCase row_1_3_1_3 (takeCase row_1_3_1_4 (takeCase row_1_3_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_1_3_2_1 : certified 7311248165 7174666240 [73] := branch (takeCase (fun _ => quick 60637647449 (by decide)) (takeCase (fun _ => quick 271050205585 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_2_2 : certified 226648693115 222638861760 [73] := branch (takeCase (fun _ => quick 2719736982919 (by decide)) (takeCase (fun _ => quick 234128905467727 (by decide)) (capEnd (by decide))))

private lemma row_1_3_2_3 : certified 7026109486565 6902028922880 [73] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_3_2_4 : certified 217809394083515 213963120817600 [73] := branch (takeCase (fun _ => quick 125257400679879 (by decide)) (capEnd (by decide)))

private lemma row_1_3_2 : certified 235846715 224208320 [31, 73] := branch (takeCase row_1_3_2_1 (takeCase row_1_3_2_2 (takeCase row_1_3_2_3 (takeCase row_1_3_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_3_3_1 : certified 168158707795 165030297600 [73] := branch (takeCase (fun _ => quick 1166422677263 (by decide)) (takeCase (fun _ => quick 12490008202391 (by decide)) (capEnd (by decide))))

private lemma row_1_3_3_2 : certified 5212919941645 5121096422400 [73] := branch (takeCase (fun _ => quick 51006501962513 (by decide)) (takeCase (fun _ => quick 2499204496487561 (by decide)) (capEnd (by decide))))

private lemma row_1_3_3_3 : certified 161600518190995 158759146291200 [73] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_3_3 : certified 5424474445 5157196800 [31, 73] := branch (takeCase row_1_3_3_1 (takeCase row_1_3_3_2 (takeCase row_1_3_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_3_4_1 : certified 3867650279285 3795709818880 [73] := branch (takeCase (fun _ => quick 41016925340617 (by decide)) (takeCase (fun _ => quick 2660439328685953 (by decide)) (capEnd (by decide))))

private lemma row_1_3_4_2 : certified 119897158657835 117785620317120 [73] := branch (takeCase (fun _ => quick 1101691750476439 (by decide)) (capEnd (by decide)))

private lemma row_1_3_4 : certified 124762912235 118615931840 [31, 73] := branch (takeCase row_1_3_4_1 (takeCase row_1_3_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_3_5_1 : certified 88955956423555 87301338808320 [73] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_3_5 : certified 2869546981405 2728166837760 [31, 73] := branch (takeCase row_1_3_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_3_6 : certified 65999580572315 62747837673920 [31, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_3_7 : certified 1517990353163245 1443200266905600 [31, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_3_8 : certified 34913778122754635 33193606139234240 [31, 73] := branch (capEnd (by decide))

private lemma row_1_3 : certified 445835 405440 [23, 31, 73] := branch (takeCase row_1_3_1 (takeCase row_1_3_2 (takeCase row_1_3_3 (takeCase row_1_3_4 (takeCase row_1_3_5 (takeCase row_1_3_6 (takeCase row_1_3_7 (takeCase row_1_3_8 (capEnd (by decide))))))))))

private lemma row_1_4_1_1 : certified 6039726745 5916223488 [73] := branch (takeCase (fun _ => quick 121348769765 (by decide)) (takeCase (fun _ => quick 3509415531197 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_4_1_2 : certified 187231529095 183587810112 [73] := branch (takeCase (fun _ => quick 1856622802043 (by decide)) (takeCase (fun _ => quick 370518208502627 (by decide)) (capEnd (by decide))))

private lemma row_1_4_1_3 : certified 5804177401945 5691406995456 [73] := branch (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide))))

private lemma row_1_4_1_4 : certified 179929499460295 176433801741120 [73] := branch (takeCase (fun _ => quick 669528022760507 (by decide)) (capEnd (by decide)))

private lemma row_1_4_1 : certified 194829895 184881984 [31, 73] := branch (takeCase row_1_4_1_1 (takeCase row_1_4_1_2 (takeCase row_1_4_1_3 (takeCase row_1_4_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_4_2_1 : certified 138913715135 136319649536 [73] := branch (takeCase (fun _ => quick 6195553569635 (by decide)) (takeCase (fun _ => quick 542579186583883 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_4_2_2 : certified 4306325169185 4230169124664 [73] := branch (takeCase (fun _ => quick 92890347301165 (by decide)) (takeCase (fun _ => quick 16183407798018445 (by decide)) (capEnd (by decide))))

private lemma row_1_4_2_3 : certified 133496080244735 131139502853632 [73] := branch (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide)))

private lemma row_1_4_2 : certified 4481087585 4259989048 [31, 73] := branch (takeCase row_1_4_2_1 (takeCase row_1_4_2_2 (takeCase row_1_4_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_4_3_1 : certified 3195015448105 3135598448640 [73] := branch (takeCase (fun _ => quick 21040310830229 (by decide)) (takeCase (fun _ => quick 1826563848092141 (by decide)) (capEnd (by decide))))

private lemma row_1_4_3_2 : certified 99045478891255 97301539359360 [73] := branch (takeCase (fun _ => quick 1376838511581131 (by decide)) (capEnd (by decide)))

private lemma row_1_4_3 : certified 103065014455 97987451520 [31, 73] := branch (takeCase row_1_4_3_1 (takeCase row_1_4_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_4_4_1 : certified 73485355306415 72119010828032 [73] := branch (takeCase (fun _ => quick 229929685219891 (by decide)) (capEnd (by decide)))

private lemma row_1_4_4 : certified 2370495332465 2253719088376 [31, 73] := branch (takeCase row_1_4_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_4_5 : certified 54521392646695 51835546736064 [31, 73] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_4_6 : certified 1253992030873985 1192217582632888 [31, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_4_7 : certified 28841816710101655 27421004408259840 [31, 73] := branch (capEnd (by decide))

private lemma row_1_4 : certified 8470865 7703416 [23, 31, 73] := branch (takeCase row_1_4_1 (takeCase row_1_4_2 (takeCase row_1_4_3 (takeCase row_1_4_4 (takeCase row_1_4_5 (takeCase row_1_4_6 (takeCase row_1_4_7 (capEnd (by decide)))))))))

private lemma row_1_5_1_1 : certified 114754808155 112408289280 [73] := branch (takeCase (fun _ => quick 904319096615 (by decide)) (takeCase (fun _ => quick 21413694340079 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_5_1_2 : certified 3557399052805 3488169726720 [73] := branch (takeCase (fun _ => quick 9714188201465 (by decide)) (takeCase (fun _ => quick 2160428257549361 (by decide)) (capEnd (by decide))))

private lemma row_1_5_1_3 : certified 110279370636955 108136774287360 [73] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_5_1 : certified 3701768005 3512759040 [31, 73] := branch (takeCase row_1_5_1_1 (takeCase row_1_5_1_2 (takeCase row_1_5_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_5_2_1 : certified 2639360587565 2590074332160 [73] := branch (takeCase (fun _ => quick 21639548470129 (by decide)) (takeCase (fun _ => quick 659104900861417 (by decide)) (capEnd (by decide))))

private lemma row_1_5_2_2 : certified 81820178214515 80373244119840 [73] := branch (takeCase (fun _ => quick 510311884960111 (by decide)) (capEnd (by decide)))

private lemma row_1_5_2 : certified 85140664115 80939822880 [31, 73] := branch (takeCase row_1_5_2_1 (takeCase row_1_5_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_5_3_1 : certified 60705293513995 59576393318400 [73] := branch (takeCase (fun _ => quick 869696866438583 (by decide)) (capEnd (by decide)))

private lemma row_1_5_3 : certified 1958235274645 1861762291200 [31, 73] := branch (takeCase row_1_5_3_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_5_4 : certified 45039411316835 42820679062560 [31, 73] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_5_5 : certified 1035906460287205 984875764803840 [31, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_5_6 : certified 23825848586605715 22652142736853280 [31, 73] := branch (capEnd (by decide))

private lemma row_1_5 : certified 160946435 146364960 [23, 31, 73] := branch (takeCase row_1_5_1 (takeCase row_1_5_2 (takeCase row_1_5_3 (takeCase row_1_5_4 (takeCase row_1_5_5 (takeCase row_1_5_6 (capEnd (by decide))))))))

private lemma row_1_6_1_1 : certified 2180341354945 2135757539328 [73] := branch (takeCase (fun _ => quick 156157537711901 (by decide)) (takeCase (fun _ => quick 10250937408725045 (by decide)) (capEnd (by decide))))

private lemma row_1_6_1_2 : certified 67590582003295 66275226142272 [73] := branch (takeCase (fun _ => quick 4231494824042819 (by decide)) (capEnd (by decide)))

private lemma row_1_6_1 : certified 70333592095 66742423104 [31, 73] := branch (takeCase row_1_6_1_1 (takeCase row_1_6_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_6_2_1 : certified 50147851163735 49211413302016 [73] := branch (takeCase (fun _ => quick 1119697115946219 (by decide)) (capEnd (by decide)))

private lemma row_1_6_2 : certified 1617672618185 1537856665688 [31, 73] := branch (takeCase row_1_6_2_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_6_3 : certified 37206470218255 35373484245120 [31, 73] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_6_4 : certified 855748815019865 813592918572056 [31, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_6_5 : certified 19682222745456895 18712639908091584 [31, 73] := branch (capEnd (by decide))

private lemma row_1_6 : certified 3057982265 2780934296 [23, 31, 73] := branch (takeCase row_1_6_1 (takeCase row_1_6_2 (takeCase row_1_6_3 (takeCase row_1_6_4 (takeCase row_1_6_5 (capEnd (by decide)))))))

private lemma row_1_7_1_1 : certified 41426485743955 40579393290240 [73] := branch (takeCase (fun _ => quick 98563434099215 (by decide)) (capEnd (by decide)))

private lemma row_1_7_1 : certified 1336338249805 1268106040320 [31, 73] := branch (takeCase row_1_7_1_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_7_2 : certified 30735779745515 29219276679040 [31, 73] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_7_3 : certified 706922934146845 672096201369600 [31, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_7_4 : certified 16259227485377435 15458265469252480 [31, 73] := branch (capEnd (by decide))

private lemma row_1_7 : certified 58101663035 52837751680 [23, 31, 73] := branch (takeCase row_1_7_1 (takeCase row_1_7_2 (takeCase row_1_7_3 (takeCase row_1_7_4 (capEnd (by decide))))))

private lemma row_1_8_1_1 : certified 787103229135145 771008472557568 [73] := branch (takeCase (fun _ => quick 13016803545083285 (by decide)) (capEnd (by decide)))

private lemma row_1_8_1 : certified 25390426746295 24094014767424 [31, 73] := branch (takeCase row_1_8_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_8_2 : certified 583979815164785 555166256932728 [31, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_8_3 : certified 13431535748790055 12769827826734720 [31, 73] := branch (capEnd (by decide))

private lemma row_1_8 : certified 1103931597665 1003917281976 [23, 31, 73] := branch (takeCase row_1_8_1 (takeCase row_1_8_2 (takeCase row_1_8_3 (capEnd (by decide)))))

private lemma row_1_9_1 : certified 482418108179605 457786280582400 [31, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_9_2 : certified 11095616488130915 10548158881752800 [31, 73] := branch (capEnd (by decide))

private lemma row_1_9 : certified 20974700355635 19074428357600 [23, 31, 73] := branch (takeCase row_1_9_1 (takeCase row_1_9_2 (capEnd (by decide))))

private lemma row_1_10_1 : certified 9165944055412495 8697939331066944 [31, 73] := branch (capEnd (by decide))

private lemma row_1_10 : certified 398519306757065 362414138794456 [23, 31, 73] := branch (takeCase row_1_10_1 (capEnd (by decide)))

private lemma row_1_11 : certified 7571866828384235 6885868637094720 [23, 31, 73] := branch (capEnd (by decide))

private lemma row_1 : certified 65 56 [19, 23, 31, 73] := branch (takeCase row_1_1 (takeCase row_1_2 (takeCase row_1_3 (takeCase row_1_4 (takeCase row_1_5 (takeCase row_1_6 (takeCase row_1_7 (takeCase row_1_8 (takeCase row_1_9 (takeCase row_1_10 (takeCase row_1_11 (capEnd (by decide)))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_11_75 : safe 835646695 832020480 1 75 48 :=
  scan_sound 835646695 832020480 1 75 [(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_11_171 : safe 835646695 832020480 1 171 48 :=
  scan_sound 835646695 832020480 1 171 [(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(65,0),(5,0),(3,0),(8857809661,0),(15517797731,0),(3,0),(5,0),(13,0),(3,0),(1162933801,0),(11,0),(3,0),(42067306291,1),(7,0),(3,0),(11936894581,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_11_267 : safe 835646695 832020480 1 267 48 :=
  scan_sound 835646695 832020480 1 267 [(3,0),(39511472191,0),(25407720605,0),(3,0),(5,0),(37388742695,0),(3,0),(24958329643,0),(39399634121,0),(3,0),(7,0),(17,0),(3,0),(15093443191,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(39560889089,0),(3,0),(65,0),(45551203019,0),(3,0),(37793226799,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(48699662777,0),(3,0),(5,0),(845,0),(3,0),(11,0),(7,0),(3,0),(37952670217,0),(10729078991,0),(3,0),(27116863507,0),(5,0),(3,0),(35154437461,0),(19,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_11_363 : safe 835646695 832020480 1 363 48 :=
  scan_sound 835646695 832020480 1 363 [(3,0),(5,0),(115,0),(3,0),(7,0),(35387478023,0),(3,0),(13,0),(95,0),(3,0),(52242258253,0),(5,0),(3,0),(65,0),(17,0),(3,0),(5,0),(34366487231,0),(3,0),(45873642883,0),(13,0),(3,0),(11,0),(35816403371,0),(3,0),(7,0),(5,0),(3,0),(24949550641,0),(18762216695,0),(3,0),(5,0),(7,0),(3,0),(45905192125,0),(155,0),(3,0),(19,0),(69094521701,0),(3,0),(67799016937,0),(5,0),(3,0),(47587176691,0),(11,0),(3,0),(5,0),(26160814619,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_11_459 : safe 835646695 832020480 1 459 1 :=
  scan_sound 835646695 832020480 1 459 [(3,0)] (by decide)
private lemma b_2_1_1_1_11 : barrier 835646695 832020480 1 := block (n:=193) (join (join z_2_1_1_1_11_75 z_2_1_1_1_11_171) (join z_2_1_1_1_11_267 (join z_2_1_1_1_11_363 z_2_1_1_1_11_459))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_12_75 : safe 835646695 832020480 2 75 48 :=
  scan_sound 835646695 832020480 2 75 [(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_12_171 : safe 835646695 832020480 2 171 48 :=
  scan_sound 835646695 832020480 2 171 [(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(543173189123,0),(5,0),(3,0),(95,0),(3045960176531,0),(3,0),(5,0),(13,0),(3,0),(7787757429803,0),(11,0),(3,0),(10509920703539,0),(7,0),(3,0),(65,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_12_267 : safe 835646695 832020480 2 267 48 :=
  scan_sound 835646695 832020480 2 267 [(3,0),(65,0),(84582211475,0),(3,0),(5,0),(95,0),(3,0),(5781638060771,0),(365,0),(3,0),(7,0),(17,0),(3,0),(8884773974123,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(8682162295547,0),(3,0),(95,0),(8635866851363,0),(3,0),(3873945159131,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(6897087138443,0),(3,0),(5,0),(5408121341267,0),(3,0),(11,0),(7,0),(3,0),(65,0),(95,0),(3,0),(95,0),(5,0),(3,0),(16305220420067,0),(19,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_12_363 : safe 835646695 832020480 2 363 48 :=
  scan_sound 835646695 832020480 2 363 [(3,0),(5,0),(65,0),(3,0),(7,0),(4745,0),(3,0),(13,0),(10057890009899,0),(3,0),(11924735603507,0),(5,0),(3,0),(3470657526059,0),(17,0),(3,0),(5,0),(155,0),(3,0),(17125086086099,0),(13,0),(3,0),(11,0),(13170335039459,0),(3,0),(7,0),(5,0),(3,0),(65,0),(19572741374315,0),(3,0),(5,0),(7,0),(3,0),(11540813559635,0),(30332951527187,0),(3,0),(19,0),(155,0),(3,0),(2112820574891,0),(5,0),(3,0),(11419131221939,0),(11,0),(3,0),(5,0),(4814336020163,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_12_459 : safe 835646695 832020480 2 459 1 :=
  scan_sound 835646695 832020480 2 459 [(3,0)] (by decide)
private lemma b_2_1_1_1_12 : barrier 835646695 832020480 2 := block (n:=193) (join (join z_2_1_1_1_12_75 z_2_1_1_1_12_171) (join z_2_1_1_1_12_267 (join z_2_1_1_1_12_363 z_2_1_1_1_12_459))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_13_75 : safe 835646695 832020480 3 75 48 :=
  scan_sound 835646695 832020480 3 75 [(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_13_171 : safe 835646695 832020480 3 171 48 :=
  scan_sound 835646695 832020480 3 171 [(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(65,0),(5,0),(3,0),(845,0),(1890865075223747,0),(3,0),(5,0),(13,0),(3,0),(531135630500497,0),(11,0),(3,0),(1751857093165363,0),(7,0),(3,0),(1046705950842757,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_13_267 : safe 835646695 832020480 3 267 48 :=
  scan_sound 835646695 832020480 3 267 [(3,0),(1889321735189671,0),(2000303985512765,0),(3,0),(5,0),(699942121024223,0),(3,0),(65,0),(328485145208177,0),(3,0),(7,0),(17,0),(3,0),(216395322859087,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(65,0),(3,0),(65,0),(3141755319533627,0),(3,0),(65,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(1595996788708289,0),(3,0),(5,0),(845,0),(3,0),(11,0),(7,0),(3,0),(1144429430962993,0),(1272564205867991,0),(3,0),(4984467021647827,0),(5,0),(3,0),(65,0),(19,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_13_363 : safe 835646695 832020480 3 363 48 :=
  scan_sound 835646695 832020480 3 363 [(3,0),(5,0),(115,0),(3,0),(7,0),(7659216445623167,0),(3,0),(13,0),(95,0),(3,0),(5183207182254157,0),(5,0),(3,0),(65,0),(17,0),(3,0),(5,0),(3474891944013863,0),(3,0),(1369633926987043,0),(13,0),(3,0),(11,0),(4640682047754971,0),(3,0),(7,0),(5,0),(3,0),(3246193586950441,0),(65,0),(3,0),(5,0),(7,0),(3,0),(3316054313075101,0),(155,0),(3,0),(19,0),(6873239076660821,0),(3,0),(5465608783709137,0),(5,0),(3,0),(7297518346661491,0),(11,0),(3,0),(5,0),(9310640176837163,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_13_459 : safe 835646695 832020480 3 459 1 :=
  scan_sound 835646695 832020480 3 459 [(3,0)] (by decide)
private lemma b_2_1_1_1_13 : barrier 835646695 832020480 3 := block (n:=193) (join (join z_2_1_1_1_13_75 z_2_1_1_1_13_171) (join z_2_1_1_1_13_267 (join z_2_1_1_1_13_363 z_2_1_1_1_13_459))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_14_75 : safe 835646695 832020480 4 75 48 :=
  scan_sound 835646695 832020480 4 75 [(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_14_171 : safe 835646695 832020480 4 171 20 :=
  scan_sound 835646695 832020480 4 171 [(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0)] (by decide)
private lemma b_2_1_1_1_14 : barrier 835646695 832020480 4 := block (n:=68) (join z_2_1_1_1_14_75 z_2_1_1_1_14_171) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_15_75 : safe 835646695 832020480 5 75 6 :=
  scan_sound 835646695 832020480 5 75 [(3,0),(7,0),(0,0),(3,0),(0,0),(5,0)] (by decide)
private lemma b_2_1_1_1_15 : barrier 835646695 832020480 5 := block (n:=6) z_2_1_1_1_15_75 (by decide)
private lemma b_2_1_1_1_16 : barrier 835646695 832020480 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_1_1_1_1 : certified 835646695 832020480 [] := by
  intro _ _
  refine ⟨by decide,?_⟩
  intro a lo hi
  interval_cases a
  · exact b_2_1_1_1_11
  · exact b_2_1_1_1_12
  · exact b_2_1_1_1_13
  · exact b_2_1_1_1_14
  · exact b_2_1_1_1_15
  · exact b_2_1_1_1_16

private lemma row_2_1_1_1 : certified 11447215 11243520 [73] := branch (takeCase row_2_1_1_1_1 (takeCase (fun _ => quick 354848411 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 10151421314987 (by decide)) (takeCase (fun _ => quick 1459848478666835 (by decide)) (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_75 : safe 25905047545 25818635520 1 75 48 :=
  scan_sound 25905047545 25818635520 1 75 [(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_171 : safe 25905047545 25818635520 1 171 48 :=
  scan_sound 25905047545 25818635520 1 171 [(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_267 : safe 25905047545 25818635520 1 267 48 :=
  scan_sound 25905047545 25818635520 1 267 [(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(520827320543,0),(3,0),(65,0),(1145932351445,0),(3,0),(1347762758641,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(1655,0),(3,0),(5,0),(845,0),(3,0),(11,0),(7,0),(3,0),(1209366327511,0),(317914561361,0),(3,0),(295588133773,0),(5,0),(3,0),(903822556171,0),(19,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_363 : safe 25905047545 25818635520 1 363 48 :=
  scan_sound 25905047545 25818635520 1 363 [(3,0),(5,0),(115,0),(3,0),(7,0),(878205184793,0),(3,0),(13,0),(95,0),(3,0),(1361024190739,0),(5,0),(3,0),(65,0),(17,0),(3,0),(5,0),(1574310365537,0),(3,0),(411950053405,0),(13,0),(3,0),(11,0),(967938003701,0),(3,0),(7,0),(5,0),(3,0),(405418396591,0),(1285422664745,0),(3,0),(5,0),(7,0),(3,0),(1696540032931,0),(155,0),(3,0),(19,0),(513277305851,0),(3,0),(1780528180471,0),(5,0),(3,0),(453543615661,0),(11,0),(3,0),(5,0),(752218779269,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_459 : safe 25905047545 25818635520 1 459 48 :=
  scan_sound 25905047545 25818635520 1 459 [(3,0),(957483154465,0),(1739527397891,0),(3,0),(65,0),(7,0),(3,0),(11,0),(5,0),(3,0),(1463920307251,0),(13,0),(3,0),(5,0),(1349788093835,0),(3,0),(1812676873735,0),(17,0),(3,0),(7,0),(1923067598111,0),(3,0),(2401275190459,0),(5,0),(3,0),(296907620401,0),(7,0),(3,0),(5,0),(11,0),(3,0),(2455861085509,0),(832642018151,0),(3,0),(17,0),(23,0),(3,0),(13,0),(5,0),(3,0),(7,0),(513536390033,0),(3,0),(5,0),(1106801392943,0),(3,0),(19,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_555 : safe 25905047545 25818635520 1 555 23 :=
  scan_sound 25905047545 25818635520 1 555 [(3,0),(155,0),(13,0),(3,0),(2625125502943,0),(5,0),(3,0),(95,0),(65,0),(3,0),(5,0),(1454675090477,0),(3,0),(7,0),(11,0),(3,0),(176330642983,0),(19,0),(3,0),(1073661999709,0),(5,0),(3,0),(2512354446811,0)] (by decide)
private lemma b_2_1_1_2_11 : barrier 25905047545 25818635520 1 := block (n:=263) (join (join z_2_1_1_2_11_75 (join z_2_1_1_2_11_171 z_2_1_1_2_11_267)) (join z_2_1_1_2_11_363 (join z_2_1_1_2_11_459 z_2_1_1_2_11_555))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_12_75 : safe 25905047545 25818635520 2 75 48 :=
  scan_sound 25905047545 25818635520 2 75 [(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_12_171 : safe 25905047545 25818635520 2 171 48 :=
  scan_sound 25905047545 25818635520 2 171 [(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_12_267 : safe 25905047545 25818635520 2 267 48 :=
  scan_sound 25905047545 25818635520 2 267 [(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(367507013890469,0),(3,0),(95,0),(256430670161021,0),(3,0),(466891075614149,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(1655,0),(3,0),(5,0),(87915870385229,0),(3,0),(11,0),(7,0),(3,0),(65,0),(95,0),(3,0),(95,0),(5,0),(3,0),(638450238829757,0),(19,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_12_363 : safe 25905047545 25818635520 2 363 48 :=
  scan_sound 25905047545 25818635520 2 363 [(3,0),(5,0),(65,0),(3,0),(7,0),(4745,0),(3,0),(13,0),(228481628129141,0),(3,0),(672272421013613,0),(5,0),(3,0),(263610107443061,0),(17,0),(3,0),(5,0),(155,0),(3,0),(662141658927053,0),(13,0),(3,0),(11,0),(72914584687805,0),(3,0),(7,0),(5,0),(3,0),(65,0),(477080254218293,0),(3,0),(5,0),(7,0),(3,0),(461779505706317,0),(954937908813965,0),(3,0),(19,0),(4805,0),(3,0),(521413881331445,0),(5,0),(3,0),(15111927207149,0),(11,0),(3,0),(5,0),(414598764067037,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_12_459 : safe 25905047545 25818635520 2 459 48 :=
  scan_sound 25905047545 25818635520 2 459 [(3,0),(1018511863821989,0),(95,0),(3,0),(95,0),(7,0),(3,0),(11,0),(5,0),(3,0),(980899223644205,0),(13,0),(3,0),(5,0),(837495381602237,0),(3,0),(167507542680149,0),(17,0),(3,0),(7,0),(421225154742053,0),(3,0),(65,0),(5,0),(3,0),(1219130926686533,0),(7,0),(3,0),(5,0),(11,0),(3,0),(4805,0),(65,0),(3,0),(17,0),(23,0),(3,0),(13,0),(5,0),(3,0),(7,0),(398393509987589,0),(3,0),(5,0),(1271468285196677,0),(3,0),(19,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_12_555 : safe 25905047545 25818635520 2 555 23 :=
  scan_sound 25905047545 25818635520 2 555 [(3,0),(1428324870189029,0),(13,0),(3,0),(155,0),(5,0),(3,0),(833233667401853,0),(830499493391093,0),(3,0),(5,0),(95,0),(3,0),(7,0),(11,0),(3,0),(1733980161007637,0),(19,0),(3,0),(1260734499512141,0),(5,0),(3,0),(1659792229901597,0)] (by decide)
private lemma b_2_1_1_2_12 : barrier 25905047545 25818635520 2 := block (n:=263) (join (join z_2_1_1_2_12_75 (join z_2_1_1_2_12_171 z_2_1_1_2_12_267)) (join z_2_1_1_2_12_363 (join z_2_1_1_2_12_459 z_2_1_1_2_12_555))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_13_75 : safe 25905047545 25818635520 3 75 48 :=
  scan_sound 25905047545 25818635520 3 75 [(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_13_171 : safe 25905047545 25818635520 3 171 48 :=
  scan_sound 25905047545 25818635520 3 171 [(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_13_267 : safe 25905047545 25818635520 3 267 35 :=
  scan_sound 25905047545 25818635520 3 267 [(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(65,0),(3,0),(65,0),(133495146649814117,0),(3,0),(65,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(1655,0),(3,0),(5,0)] (by decide)
private lemma b_2_1_1_2_13 : barrier 25905047545 25818635520 3 := block (n:=131) (join z_2_1_1_2_13_75 (join z_2_1_1_2_13_171 z_2_1_1_2_13_267)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_14_75 : safe 25905047545 25818635520 4 75 16 :=
  scan_sound 25905047545 25818635520 4 75 [(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0)] (by decide)
private lemma b_2_1_1_2_14 : barrier 25905047545 25818635520 4 := block (n:=16) z_2_1_1_2_14_75 (by decide)
private lemma b_2_1_1_2_15 : barrier 25905047545 25818635520 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_2_1_1_2_16 : barrier 25905047545 25818635520 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_1_1_2_1 : certified 25905047545 25818635520 [] := by
  intro _ _
  refine ⟨by decide,?_⟩
  intro a lo hi
  interval_cases a
  · exact b_2_1_1_2_11
  · exact b_2_1_1_2_12
  · exact b_2_1_1_2_13
  · exact b_2_1_1_2_14
  · exact b_2_1_1_2_15
  · exact b_2_1_1_2_16

private lemma row_2_1_1_2 : certified 354863665 348900480 [73] := branch (takeCase row_2_1_1_2_1 (takeCase (fun _ => quick 278965734917 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 1804931203670645 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_1_3 : certified 11000773615 10816266240 [73] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_1_4 : certified 341023982065 335304604800 [73] := branch (takeCase (fun _ => quick 502578452909 (by decide)) (takeCase (fun _ => quick 112886950181573 (by decide)) (capEnd (by decide))))

private lemma row_2_1_1_5 : certified 10571743444015 10394443100160 [73] := branch (takeCase (fun _ => quick 95 (by decide)) (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide))))

private lemma row_2_1_1_6 : certified 327724046764465 322227736456320 [73] := branch (takeCase (fun _ => quick 610132650573293 (by decide)) (capEnd (by decide)))

private lemma row_2_1_1 : certified 369265 351360 [31, 73] := branch (takeCase row_2_1_1_1 (takeCase row_2_1_1_2 (takeCase row_2_1_1_3 (takeCase row_2_1_1_4 (takeCase row_2_1_1_5 (takeCase row_2_1_1_6 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_75 : safe 19219873985 19171138560 1 75 48 :=
  scan_sound 19219873985 19171138560 1 75 [(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_171 : safe 19219873985 19171138560 1 171 48 :=
  scan_sound 19219873985 19171138560 1 171 [(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_267 : safe 19219873985 19171138560 1 267 48 :=
  scan_sound 19219873985 19171138560 1 267 [(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(11,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(19,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_363 : safe 19219873985 19171138560 1 363 48 :=
  scan_sound 19219873985 19171138560 1 363 [(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(17,0),(3,0),(5,0),(1146701050777,0),(3,0),(1479004497269,0),(13,0),(3,0),(11,0),(244796613517,0),(3,0),(7,0),(5,0),(3,0),(1148187781367,0),(52592141857,0),(3,0),(5,0),(7,0),(3,0),(1044481364555,0),(155,0),(3,0),(19,0),(1131513278947,0),(3,0),(269838248447,0),(5,0),(3,0),(1430385904517,0),(11,0),(3,0),(5,0),(100131585181,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_459 : safe 19219873985 19171138560 1 459 48 :=
  scan_sound 19219873985 19171138560 1 459 [(3,0),(384758860889,0),(862979832235,0),(3,0),(65,0),(7,0),(3,0),(11,0),(5,0),(3,0),(1140763926107,0),(13,0),(3,0),(5,0),(481968263923,0),(3,0),(1706150444687,0),(17,0),(3,0),(7,0),(1619386011367,0),(3,0),(176547067043,0),(5,0),(3,0),(1748774248937,0),(7,0),(3,0),(5,0),(11,0),(3,0),(1368757782365,0),(197302480111,0),(3,0),(17,0),(23,0),(3,0),(13,0),(5,0),(3,0),(7,0),(430203480649,0),(3,0),(5,0),(412783295095,0),(3,0),(19,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_555 : safe 19219873985 19171138560 1 555 48 :=
  scan_sound 19219873985 19171138560 1 555 [(3,0),(155,0),(13,0),(3,0),(2050056282023,0),(5,0),(3,0),(95,0),(65,0),(3,0),(5,0),(842059147525,0),(3,0),(7,0),(11,0),(3,0),(2105681056175,0),(19,0),(3,0),(2122588643765,0),(5,0),(3,0),(38103145667,0),(754575004621,0),(3,0),(5,0),(95,0),(3,0),(13,0),(1260395351137,0),(3,0),(692961415037,0),(155,0),(3,0),(7,0),(5,0),(3,0),(17,0),(1692994689571,0),(3,0),(5,0),(7,0),(3,0),(1960663994309,0),(115,0),(3,0),(339928535507,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_651 : safe 19219873985 19171138560 1 651 48 :=
  scan_sound 19219873985 19171138560 1 651 [(3,0),(1655720765081,0),(5,0),(3,0),(903531640007,0),(846457345777,0),(3,0),(5,0),(23,0),(3,0),(11,0),(993199670053,0),(3,0),(1891438926113,0),(7,0),(3,0),(95,0),(5,0),(3,0),(13,0),(2339381858599,0),(3,0),(5,0),(17,0),(3,0),(65,0),(19,0),(3,0),(7,0),(2010090589057,0),(3,0),(23,0),(5,0),(3,0),(1517653677227,0),(7,0),(3,0),(5,0),(65,0),(3,0),(17,0),(1543068161161,0),(3,0),(11,0),(858226975927,0),(3,0),(155,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_747 : safe 19219873985 19171138560 1 747 21 :=
  scan_sound 19219873985 19171138560 1 747 [(3,0),(7,0),(2269212578827,0),(3,0),(5,0),(2027463850513,0),(3,0),(1978222889645,0),(7,0),(3,0),(13,0),(724378064197,0),(3,0),(103363645505,0),(5,0),(3,0),(19,0),(11,0),(3,0),(5,0),(2913431553607,0)] (by decide)
private lemma b_2_1_2_1_11 : barrier 19219873985 19171138560 1 := block (n:=357) (join (join (join z_2_1_2_1_11_75 z_2_1_2_1_11_171) (join z_2_1_2_1_11_267 z_2_1_2_1_11_363)) (join (join z_2_1_2_1_11_459 z_2_1_2_1_11_555) (join z_2_1_2_1_11_651 z_2_1_2_1_11_747))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_75 : safe 19219873985 19171138560 2 75 48 :=
  scan_sound 19219873985 19171138560 2 75 [(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_171 : safe 19219873985 19171138560 2 171 48 :=
  scan_sound 19219873985 19171138560 2 171 [(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_267 : safe 19219873985 19171138560 2 267 48 :=
  scan_sound 19219873985 19171138560 2 267 [(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(11,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(19,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_363 : safe 19219873985 19171138560 2 363 48 :=
  scan_sound 19219873985 19171138560 2 363 [(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(17,0),(3,0),(5,0),(155,0),(3,0),(324392088863653,0),(13,0),(3,0),(11,0),(320462988284437,0),(3,0),(7,0),(5,0),(3,0),(65,0),(484959047368141,0),(3,0),(5,0),(7,0),(3,0),(319090696707109,0),(106972279920229,0),(3,0),(19,0),(155,0),(3,0),(31932966291085,0),(5,0),(3,0),(96246417316549,0),(11,0),(3,0),(5,0),(451731426604597,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_459 : safe 19219873985 19171138560 2 459 48 :=
  scan_sound 19219873985 19171138560 2 459 [(3,0),(655332446789821,0),(95,0),(3,0),(95,0),(7,0),(3,0),(11,0),(5,0),(3,0),(212686096216837,0),(13,0),(3,0),(5,0),(95683913899285,0),(3,0),(713526631109869,0),(17,0),(3,0),(7,0),(406555192175677,0),(3,0),(65,0),(5,0),(3,0),(874707995707741,0),(7,0),(3,0),(5,0),(11,0),(3,0),(155,0),(65,0),(3,0),(17,0),(23,0),(3,0),(13,0),(5,0),(3,0),(7,0),(44742972442909,0),(3,0),(5,0),(81613167675805,0),(3,0),(19,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_555 : safe 19219873985 19171138560 2 555 48 :=
  scan_sound 19219873985 19171138560 2 555 [(3,0),(229233290156029,0),(13,0),(3,0),(155,0),(5,0),(3,0),(671715225327061,0),(446643147923341,0),(3,0),(5,0),(95,0),(3,0),(7,0),(11,0),(3,0),(441054598413229,0),(19,0),(3,0),(1065240722906149,0),(5,0),(3,0),(223026406269301,0),(65,0),(3,0),(5,0),(65,0),(3,0),(13,0),(1104651747934285,0),(3,0),(929424687883765,0),(95,0),(3,0),(7,0),(5,0),(3,0),(17,0),(1402223817511093,0),(3,0),(5,0),(7,0),(3,0),(846876524201797,0),(1481786636224093,0),(3,0),(1046977903075669,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_651 : safe 19219873985 19171138560 2 651 48 :=
  scan_sound 19219873985 19171138560 2 651 [(3,0),(16055,0),(5,0),(3,0),(65,0),(1234938367858669,0),(3,0),(5,0),(23,0),(3,0),(11,0),(1145591820773893,0),(3,0),(1378112568036301,0),(7,0),(3,0),(1186407979015789,0),(5,0),(3,0),(13,0),(95,0),(3,0),(5,0),(17,0),(3,0),(1451200294539229,0),(19,0),(3,0),(7,0),(657161354484109,0),(3,0),(23,0),(5,0),(3,0),(1228479188127589,0),(7,0),(3,0),(5,0),(19089975370357,0),(3,0),(17,0),(95,0),(3,0),(11,0),(16139731890973,0),(3,0),(101877179349781,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_747 : safe 19219873985 19171138560 2 747 21 :=
  scan_sound 19219873985 19171138560 2 747 [(3,0),(7,0),(22879749775525,0),(3,0),(5,0),(65,0),(3,0),(1356028147994197,0),(7,0),(3,0),(13,0),(155,0),(3,0),(818290937864461,0),(5,0),(3,0),(19,0),(11,0),(3,0),(5,0),(577865714449021,0)] (by decide)
private lemma b_2_1_2_1_12 : barrier 19219873985 19171138560 2 := block (n:=357) (join (join (join z_2_1_2_1_12_75 z_2_1_2_1_12_171) (join z_2_1_2_1_12_267 z_2_1_2_1_12_363)) (join (join z_2_1_2_1_12_459 z_2_1_2_1_12_555) (join z_2_1_2_1_12_651 z_2_1_2_1_12_747))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_13_75 : safe 19219873985 19171138560 3 75 48 :=
  scan_sound 19219873985 19171138560 3 75 [(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_13_171 : safe 19219873985 19171138560 3 171 48 :=
  scan_sound 19219873985 19171138560 3 171 [(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_13_267 : safe 19219873985 19171138560 3 267 48 :=
  scan_sound 19219873985 19171138560 3 267 [(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(11,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(19,0)] (by decide)
private lemma b_2_1_2_1_13 : barrier 19219873985 19171138560 3 := block (n:=144) (join z_2_1_2_1_13_75 (join z_2_1_2_1_13_171 z_2_1_2_1_13_267)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_14_75 : safe 19219873985 19171138560 4 75 19 :=
  scan_sound 19219873985 19171138560 4 75 [(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0)] (by decide)
private lemma b_2_1_2_1_14 : barrier 19219873985 19171138560 4 := block (n:=19) z_2_1_2_1_14_75 (by decide)
private lemma b_2_1_2_1_15 : barrier 19219873985 19171138560 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_2_1_2_1_16 : barrier 19219873985 19171138560 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_1_2_1_1 : certified 19219873985 19171138560 [] := by
  intro _ _
  refine ⟨by decide,?_⟩
  intro a lo hi
  interval_cases a
  · exact b_2_1_2_1_11
  · exact b_2_1_2_1_12
  · exact b_2_1_2_1_13
  · exact b_2_1_2_1_14
  · exact b_2_1_2_1_15
  · exact b_2_1_2_1_16

private lemma row_2_1_2_1 : certified 263285945 259069440 [73] := branch (takeCase row_2_1_2_1_1 (takeCase (fun _ => quick 257911431709 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 1441395573653389 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_2_2 : certified 8161864295 8039248560 [73] := branch (takeCase (fun _ => quick 53116957531 (by decide)) (takeCase (fun _ => quick 4045306618099 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_2_3 : certified 253017793145 249224801280 [73] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_2_1_2_4 : certified 7843551587495 7725976935600 [73] := branch (takeCase (fun _ => quick 108576717041083 (by decide)) (takeCase (fun _ => quick 4525501939874131 (by decide)) (capEnd (by decide))))

private lemma row_2_1_2_5 : certified 243150099212345 239505293099520 [73] := branch (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide)))

private lemma row_2_1_2 : certified 8493095 8095920 [31, 73] := branch (takeCase row_2_1_2_1 (takeCase row_2_1_2_2 (takeCase row_2_1_2_3 (takeCase row_2_1_2_4 (takeCase row_2_1_2_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_3_1_11_75 : safe 442057101655 440970854400 1 75 48 :=
  scan_sound 442057101655 440970854400 1 75 [(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_3_1_11_171 : safe 442057101655 440970854400 1 171 48 :=
  scan_sound 442057101655 440970854400 1 171 [(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_3_1_11_267 : safe 442057101655 440970854400 1 267 48 :=
  scan_sound 442057101655 440970854400 1 267 [(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(11,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(19,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_3_1_11_363 : safe 442057101655 440970854400 1 363 48 :=
  scan_sound 442057101655 440970854400 1 363 [(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(17,0),(3,0),(5,0),(0,0),(3,0),(0,0),(13,0),(3,0),(11,0),(30050706586619,0),(3,0),(7,0),(5,0),(3,0),(11397884709409,0),(18434046557831,0),(3,0),(5,0),(7,0),(3,0),(13086703815661,0),(155,0),(3,0),(19,0),(37923491975189,0),(3,0),(38167967026777,0),(5,0),(3,0),(19198435638979,0),(11,0),(3,0),(5,0),(14958270295403,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_3_1_11_459 : safe 442057101655 440970854400 1 459 48 :=
  scan_sound 442057101655 440970854400 1 459 [(3,0),(15389403110671,0),(37637003860877,0),(3,0),(65,0),(7,0),(3,0),(11,0),(5,0),(3,0),(789879609949,0),(13,0),(3,0),(5,0),(24258647445893,0),(3,0),(15826451601481,0),(17,0),(3,0),(7,0),(22002588522929,0),(3,0),(15253206842197,0),(5,0),(3,0),(12366242270719,0),(7,0),(3,0),(5,0),(11,0),(3,0),(3138424699051,0),(11536740624617,0),(3,0),(17,0),(23,0),(3,0),(13,0),(5,0),(3,0),(7,0),(27114897216671,0),(3,0),(5,0),(8565635945633,0),(3,0),(19,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_3_1_11_555 : safe 442057101655 440970854400 1 555 48 :=
  scan_sound 442057101655 440970854400 1 555 [(3,0),(155,0),(13,0),(3,0),(40847215228657,0),(5,0),(3,0),(95,0),(65,0),(3,0),(5,0),(48186114555203,0),(3,0),(7,0),(11,0),(3,0),(30751969075753,0),(19,0),(3,0),(10403044190227,0),(5,0),(3,0),(42240442443829,0),(48917974361531,0),(3,0),(5,0),(95,0),(3,0),(13,0),(47270348038727,0),(3,0),(21648594664843,0),(155,0),(3,0),(7,0),(5,0),(3,0),(17,0),(48949580788181,0),(3,0),(5,0),(7,0),(3,0),(52300655774851,0),(115,0),(3,0),(37660682007973,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_3_1_11_651 : safe 442057101655 440970854400 1 651 48 :=
  scan_sound 442057101655 440970854400 1 651 [(3,0),(30676983977167,0),(5,0),(3,0),(3681670684369,0),(6016149024311,0),(3,0),(5,0),(23,0),(3,0),(11,0),(53196154386467,0),(3,0),(49221725963143,0),(7,0),(3,0),(95,0),(5,0),(3,0),(13,0),(24089132798321,0),(3,0),(5,0),(17,0),(3,0),(65,0),(19,0),(3,0),(7,0),(30784616007719,0),(3,0),(23,0),(5,0),(3,0),(40327673018509,0),(7,0),(3,0),(5,0),(65,0),(3,0),(17,0),(64713103660127,0),(3,0),(11,0),(27631387989089,0),(3,0),(155,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_3_1_11_747 : safe 442057101655 440970854400 1 747 34 :=
  scan_sound 442057101655 440970854400 1 747 [(3,0),(7,0),(24969870995501,0),(3,0),(5,0),(37659492618263,0),(3,0),(40939014722011,0),(7,0),(3,0),(13,0),(30366777510659,0),(3,0),(14258703300967,0),(5,0),(3,0),(19,0),(11,0),(3,0),(5,0),(66377823410513,0),(3,0),(7,0),(13,0),(3,0),(95,0),(17,0),(3,0),(11,0),(5,0),(3,0),(1844554649419,0),(41380356171401,0),(3,0)] (by decide)
private lemma b_2_1_3_1_11 : barrier 442057101655 440970854400 1 := block (n:=370) (join (join (join z_2_1_3_1_11_75 z_2_1_3_1_11_171) (join z_2_1_3_1_11_267 z_2_1_3_1_11_363)) (join (join z_2_1_3_1_11_459 z_2_1_3_1_11_555) (join z_2_1_3_1_11_651 z_2_1_3_1_11_747))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_3_1_12_75 : safe 442057101655 440970854400 2 75 48 :=
  scan_sound 442057101655 440970854400 2 75 [(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_3_1_12_171 : safe 442057101655 440970854400 2 171 48 :=
  scan_sound 442057101655 440970854400 2 171 [(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_3_1_12_267 : safe 442057101655 440970854400 2 267 48 :=
  scan_sound 442057101655 440970854400 2 267 [(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(11,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(19,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_3_1_12_363 : safe 442057101655 440970854400 2 363 48 :=
  scan_sound 442057101655 440970854400 2 363 [(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(17,0),(3,0),(5,0),(0,0),(3,0),(0,0),(13,0),(3,0),(11,0),(7672698954419891,0),(3,0),(7,0),(5,0),(3,0),(65,0),(4011723029196731,0),(3,0),(5,0),(7,0),(3,0),(15304121125814051,0),(10587501612575459,0),(3,0),(19,0),(155,0),(3,0),(739070291924219,0),(5,0),(3,0),(17760315396921731,0),(11,0),(3,0),(5,0),(6916142224846739,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_3_1_12_459 : safe 442057101655 440970854400 2 459 48 :=
  scan_sound 442057101655 440970854400 2 459 [(3,0),(7067046643560011,0),(95,0),(3,0),(95,0),(7,0),(3,0),(11,0),(5,0),(3,0),(155771151057731,0),(13,0),(3,0),(5,0),(14492153639566259,0),(3,0),(15446874295946651,0),(17,0),(3,0),(7,0),(7073402707081931,0),(3,0),(65,0),(5,0),(3,0),(15701092881728171,0),(7,0),(3,0),(5,0),(11,0),(3,0),(155,0),(65,0),(3,0),(17,0),(23,0),(3,0),(13,0),(5,0),(3,0),(7,0),(3864941537146091,0),(3,0),(5,0),(2917237305741419,0),(3,0),(19,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_3_1_12_555 : safe 442057101655 440970854400 2 555 48 :=
  scan_sound 442057101655 440970854400 2 555 [(3,0),(18088013425498379,0),(13,0),(3,0),(155,0),(5,0),(3,0),(26031895651785971,0),(6448934552605691,0),(3,0),(5,0),(95,0),(3,0),(7,0),(11,0),(3,0),(7283003067008219,0),(19,0),(3,0),(23746395318937379,0),(5,0),(3,0),(17690652734458451,0),(65,0),(3,0),(5,0),(65,0),(3,0),(13,0),(1290563571544379,0),(3,0),(32039393303058899,0),(95,0),(3,0),(7,0),(5,0),(3,0),(17,0),(697524904989971,0),(3,0),(5,0),(7,0),(3,0),(35418067833275651,0),(17809417095381419,0),(3,0),(35206741430228339,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_3_1_12_651 : safe 442057101655 440970854400 2 651 48 :=
  scan_sound 442057101655 440970854400 2 651 [(3,0),(16055,0),(5,0),(3,0),(65,0),(8315625727796891,0),(3,0),(5,0),(23,0),(3,0),(11,0),(33064304871934019,0),(3,0),(24580180509290939,0),(7,0),(3,0),(30750799132132379,0),(5,0),(3,0),(13,0),(95,0),(3,0),(5,0),(17,0),(3,0),(38420926865532971,0),(19,0),(3,0),(7,0),(22324679049043451,0),(3,0),(23,0),(5,0),(3,0),(18150880977671651,0),(7,0),(3,0),(5,0),(40246829740959059,0),(3,0),(17,0),(95,0),(3,0),(11,0),(9709007379790571,0),(3,0),(31608802989461939,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_3_1_12_747 : safe 442057101655 440970854400 2 747 34 :=
  scan_sound 442057101655 440970854400 2 747 [(3,0),(7,0),(18933317110271651,0),(3,0),(5,0),(65,0),(3,0),(39238686698085491,0),(7,0),(3,0),(13,0),(155,0),(3,0),(2665803407822459,0),(5,0),(3,0),(19,0),(11,0),(3,0),(5,0),(42295002026498699,0),(3,0),(7,0),(13,0),(3,0),(53327255239059179,0),(17,0),(3,0),(11,0),(5,0),(3,0),(1235,0),(11315,0),(3,0)] (by decide)
private lemma b_2_1_3_1_12 : barrier 442057101655 440970854400 2 := block (n:=370) (join (join (join z_2_1_3_1_12_75 z_2_1_3_1_12_171) (join z_2_1_3_1_12_267 z_2_1_3_1_12_363)) (join (join z_2_1_3_1_12_459 z_2_1_3_1_12_555) (join z_2_1_3_1_12_651 z_2_1_3_1_12_747))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_3_1_13_75 : safe 442057101655 440970854400 3 75 46 :=
  scan_sound 442057101655 440970854400 3 75 [(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0)] (by decide)
private lemma b_2_1_3_1_13 : barrier 442057101655 440970854400 3 := block (n:=46) z_2_1_3_1_13_75 (by decide)
private lemma b_2_1_3_1_14 : barrier 442057101655 440970854400 4 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_2_1_3_1_15 : barrier 442057101655 440970854400 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_2_1_3_1_16 : barrier 442057101655 440970854400 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_1_3_1_1 : certified 442057101655 440970854400 [] := by
  intro _ _
  refine ⟨by decide,?_⟩
  intro a lo hi
  interval_cases a
  · exact b_2_1_3_1_11
  · exact b_2_1_3_1_12
  · exact b_2_1_3_1_13
  · exact b_2_1_3_1_14
  · exact b_2_1_3_1_15
  · exact b_2_1_3_1_16

private lemma row_2_1_3_1 : certified 6055576735 5959065600 [73] := branch (takeCase row_2_1_3_1_1 (takeCase (fun _ => quick 6385186892267 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_3_2 : certified 187722878785 184917254400 [73] := branch (takeCase (fun _ => quick 1152192880541 (by decide)) (takeCase (fun _ => quick 194178900584117 (by decide)) (capEnd (by decide))))

private lemma row_2_1_3_3 : certified 5819409242335 5732621107200 [73] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_2_1_3_4 : certified 180401686512385 177711440544000 [73] := branch (takeCase (fun _ => quick 1677975988777181 (by decide)) (capEnd (by decide)))

private lemma row_2_1_3 : certified 195341185 186220800 [31, 73] := branch (takeCase row_2_1_3_1 (takeCase row_2_1_3_2 (takeCase row_2_1_3_3 (takeCase row_2_1_3_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_1_4_1 : certified 139278264905 137058977280 [73] := branch (takeCase (fun _ => quick 293376397045 (by decide)) (takeCase (fun _ => quick 79702124374861 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_4_2 : certified 4317626212055 4253111388720 [73] := branch (takeCase (fun _ => quick 903055127179 (by decide)) (takeCase (fun _ => quick 2742232156305331 (by decide)) (capEnd (by decide))))

private lemma row_2_1_4_3 : certified 133846412573705 131850736143360 [73] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_2_1_4 : certified 4492847255 4283093040 [31, 73] := branch (takeCase row_2_1_4_1 (takeCase row_2_1_4_2 (takeCase row_2_1_4_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_1_5_1 : certified 3203400092815 3152356945920 [73] := branch (takeCase (fun _ => quick 845 (by decide)) (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide))))

private lemma row_2_1_5_2 : certified 99305402877265 97821576478080 [73] := branch (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide)))

private lemma row_2_1_5 : certified 103335486865 98511154560 [31, 73] := branch (takeCase row_2_1_5_1 (takeCase row_2_1_5_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_1_6_1 : certified 73678202134745 72504210224640 [73] := branch (takeCase (fun _ => quick 663706771184293 (by decide)) (capEnd (by decide)))

private lemma row_2_1_6 : certified 2376716197895 2265756569520 [31, 73] := branch (takeCase row_2_1_6_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_1_7 : certified 54664472551585 52112401113600 [31, 73] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_1_8 : certified 1257282868686455 1198585225627440 [31, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_1_9 : certified 28917505979788465 27567460189445760 [31, 73] := branch (capEnd (by decide))

private lemma row_2_1 : certified 16055 14640 [23, 31, 73] := branch (takeCase row_2_1_1 (takeCase row_2_1_2 (takeCase row_2_1_3 (takeCase row_2_1_4 (takeCase row_2_1_5 (takeCase row_2_1_6 (takeCase row_2_1_7 (takeCase row_2_1_8 (takeCase row_2_1_9 (capEnd (by decide)))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_75 : safe 15877287205 15849990144 1 75 48 :=
  scan_sound 15877287205 15849990144 1 75 [(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_171 : safe 15877287205 15849990144 1 171 48 :=
  scan_sound 15877287205 15849990144 1 171 [(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_267 : safe 15877287205 15849990144 1 267 48 :=
  scan_sound 15877287205 15849990144 1 267 [(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(11,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(19,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_363 : safe 15877287205 15849990144 1 363 48 :=
  scan_sound 15877287205 15849990144 1 363 [(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(17,0),(3,0),(5,0),(0,0),(3,0),(0,0),(13,0),(3,0),(11,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0),(0,0),(3,0),(19,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(11,0),(3,0),(5,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_459 : safe 15877287205 15849990144 1 459 48 :=
  scan_sound 15877287205 15849990144 1 459 [(3,0),(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(11,0),(5,0),(3,0),(0,0),(13,0),(3,0),(5,0),(0,0),(3,0),(0,0),(17,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(17,0),(23,0),(3,0),(13,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(19,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_555 : safe 15877287205 15849990144 1 555 48 :=
  scan_sound 15877287205 15849990144 1 555 [(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(11,0),(3,0),(5699782582147,0),(19,0),(3,0),(5890045336081,0),(5,0),(3,0),(1855900776199,0),(8801356351049,0),(3,0),(5,0),(19,0),(3,0),(13,0),(894111933773,0),(3,0),(4433883719737,0),(155,0),(3,0),(7,0),(5,0),(3,0),(17,0),(2910818564327,0),(3,0),(5,0),(7,0),(3,0),(1807884766945,0),(23,0),(3,0),(4580913467095,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_651 : safe 15877287205 15849990144 1 651 48 :=
  scan_sound 15877287205 15849990144 1 651 [(3,0),(5471762992933,0),(5,0),(3,0),(1315762544827,0),(3141364243613,0),(3,0),(5,0),(23,0),(3,0),(11,0),(9238445156033,0),(3,0),(7162506855181,0),(7,0),(3,0),(19,0),(5,0),(3,0),(13,0),(3283903972763,0),(3,0),(5,0),(17,0),(3,0),(13,0),(19,0),(3,0),(7,0),(1537423805933,0),(3,0),(23,0),(5,0),(3,0),(846197048527,0),(7,0),(3,0),(5,0),(13,0),(3,0),(17,0),(6232308479573,0),(3,0),(11,0),(1482260859371,0),(3,0),(31,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_747 : safe 15877287205 15849990144 1 747 48 :=
  scan_sound 15877287205 15849990144 1 747 [(3,0),(7,0),(6541632225455,0),(3,0),(5,0),(4949046798653,0),(3,0),(7188061569961,0),(7,0),(3,0),(13,0),(510412369505,0),(3,0),(10937556790189,0),(5,0),(3,0),(19,0),(11,0),(3,0),(5,0),(6080875324475,0),(3,0),(7,0),(13,0),(3,0),(19,0),(17,0),(3,0),(11,0),(5,0),(3,0),(2324205546361,0),(8374147266467,0),(3,0),(5,0),(19,0),(3,0),(12113560014589,0),(7065241361447,0),(3,0),(23,0),(354203707637,0),(3,0),(7,0),(5,0),(3,0),(233232341527,0),(29,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_843 : safe 15877287205 15849990144 1 843 48 :=
  scan_sound 15877287205 15849990144 1 843 [(3,0),(5,0),(7,0),(3,0),(23,0),(11701601230301,0),(3,0),(13,0),(1876570027763,0),(3,0),(5711467197247,0),(5,0),(3,0),(11,0),(13,0),(3,0),(5,0),(9398047811909,0),(3,0),(10277124093169,0),(13,0),(3,0),(1470312114151,0),(7,0),(3,0),(19,0),(5,0),(3,0),(29,0),(17,0),(3,0),(5,0),(2758804741187,0),(3,0),(19,0),(11,0),(3,0),(7,0),(115,0),(3,0),(13,0),(5,0),(3,0),(155,0),(7,0),(3,0),(5,0),(13079504413433,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_939 : safe 15877287205 15849990144 1 939 48 :=
  scan_sound 15877287205 15849990144 1 939 [(3,0),(14773401393925,0),(23,0),(3,0),(1685653499035,0),(13,0),(3,0),(2770835586793,0),(5,0),(3,0),(7,0),(31,0),(3,0),(5,0),(13472948453783,0),(3,0),(6135723328003,0),(7,0),(3,0),(10788406450321,0),(11,0),(3,0),(11813448662407,0),(5,0),(3,0),(23,0),(31,0),(3,0),(5,0),(1695326885837,0),(3,0),(7,0),(17,0),(3,0),(19,0),(486556542065,0),(3,0),(169,0),(5,0),(3,0),(735194887507,0),(73,0),(3,0),(5,0),(13,0),(3,0),(10302676092247,0),(12089934743705,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_1035 : safe 15877287205 15849990144 1 1035 48 :=
  scan_sound 15877287205 15849990144 1 1035 [(3,0),(17,0),(65,0),(3,0),(7,0),(5,0),(3,0),(3261832343689,0),(4639023239219,0),(3,0),(5,0),(7,0),(3,0),(12305416529293,0),(19,0),(3,0),(11,0),(900022505093,0),(3,0),(29,0),(5,0),(3,0),(13,0),(23,0),(3,0),(5,0),(4591887536735,0),(3,0),(13,0),(13063725322349,0),(3,0),(11647761450073,0),(7,0),(3,0),(23,0),(5,0),(3,0),(312967574749,0),(11,0),(3,0),(5,0),(13,0),(3,0),(19,0),(12403892782187,0),(3,0),(7,0),(2381764556345,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_1131 : safe 15877287205 15849990144 1 1131 16 :=
  scan_sound 15877287205 15849990144 1 1131 [(3,0),(11,0),(5,0),(3,0),(17,0),(7,0),(3,0),(5,0),(31,0),(3,0),(9846573943327,0),(4834451422433,0),(3,0),(13,0),(19,0),(3,0)] (by decide)
private lemma b_2_2_1_1_11 : barrier 15877287205 15849990144 1 := block (n:=544) (join (join (join z_2_2_1_1_11_75 (join z_2_2_1_1_11_171 z_2_2_1_1_11_267)) (join z_2_2_1_1_11_363 (join z_2_2_1_1_11_459 z_2_2_1_1_11_555))) (join (join z_2_2_1_1_11_651 (join z_2_2_1_1_11_747 z_2_2_1_1_11_843)) (join z_2_2_1_1_11_939 (join z_2_2_1_1_11_1035 z_2_2_1_1_11_1131)))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_75 : safe 15877287205 15849990144 2 75 48 :=
  scan_sound 15877287205 15849990144 2 75 [(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_171 : safe 15877287205 15849990144 2 171 48 :=
  scan_sound 15877287205 15849990144 2 171 [(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_267 : safe 15877287205 15849990144 2 267 48 :=
  scan_sound 15877287205 15849990144 2 267 [(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(11,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(19,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_363 : safe 15877287205 15849990144 2 363 48 :=
  scan_sound 15877287205 15849990144 2 363 [(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(17,0),(3,0),(5,0),(0,0),(3,0),(0,0),(13,0),(3,0),(11,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0),(0,0),(3,0),(19,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(11,0),(3,0),(5,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_459 : safe 15877287205 15849990144 2 459 48 :=
  scan_sound 15877287205 15849990144 2 459 [(3,0),(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(11,0),(5,0),(3,0),(0,0),(13,0),(3,0),(5,0),(0,0),(3,0),(0,0),(17,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(17,0),(23,0),(3,0),(13,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(19,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_555 : safe 15877287205 15849990144 2 555 48 :=
  scan_sound 15877287205 15849990144 2 555 [(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(11,0),(3,0),(2854631439361193,0),(19,0),(3,0),(1318038020959169,0),(5,0),(3,0),(4574554142636753,0),(13,0),(3,0),(5,0),(13,0),(3,0),(13,0),(4268399770760393,0),(3,0),(1314193859839313,0),(19,0),(3,0),(7,0),(5,0),(3,0),(17,0),(5937970543677713,0),(3,0),(5,0),(7,0),(3,0),(6321635242630241,0),(4819292979525017,0),(3,0),(1654932649995569,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_651 : safe 15877287205 15849990144 2 651 48 :=
  scan_sound 15877287205 15849990144 2 651 [(3,0),(61009,0),(5,0),(3,0),(13,0),(1687822868715497,0),(3,0),(5,0),(23,0),(3,0),(11,0),(170624693307425,0),(3,0),(6287763033006665,0),(7,0),(3,0),(2806166299053161,0),(5,0),(3,0),(13,0),(19,0),(3,0),(5,0),(17,0),(3,0),(4874384532464921,0),(19,0),(3,0),(7,0),(2978211694919945,0),(3,0),(23,0),(5,0),(3,0),(7157135297875457,0),(7,0),(3,0),(5,0),(8288219386092497,0),(3,0),(17,0),(19,0),(3,0),(11,0),(8293345207917401,0),(3,0),(5902974335482865,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_747 : safe 15877287205 15849990144 2 747 48 :=
  scan_sound 15877287205 15849990144 2 747 [(3,0),(7,0),(2629381472742977,0),(3,0),(5,0),(13,0),(3,0),(127214884844081,0),(7,0),(3,0),(13,0),(31,0),(3,0),(5834291112507017,0),(5,0),(3,0),(19,0),(11,0),(3,0),(5,0),(7553047535345465,0),(3,0),(7,0),(13,0),(3,0),(308809294163801,0),(17,0),(3,0),(11,0),(5,0),(3,0),(247,0),(2263,0),(3,0),(5,0),(19,0),(3,0),(10540837719285161,0),(3101199880445585,0),(3,0),(5151258191666441,0),(7154134555389977,0),(3,0),(7,0),(5,0),(3,0),(4482699629009585,0),(29,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_843 : safe 15877287205 15849990144 2 843 48 :=
  scan_sound 15877287205 15849990144 2 843 [(3,0),(5,0),(7,0),(3,0),(23,0),(7313681025179753,0),(3,0),(3116439896120177,0),(2695798639877705,0),(3,0),(2063465795462177,0),(5,0),(3,0),(11,0),(13,0),(3,0),(5,0),(685840639092281,0),(3,0),(19,0),(12203922363865337,0),(3,0),(13,0),(7,0),(3,0),(19,0),(5,0),(3,0),(29,0),(17,0),(3,0),(5,0),(10682524876366121,0),(3,0),(82954479814529,0),(11,0),(3,0),(7,0),(247,0),(3,0),(13,0),(5,0),(3,0),(8130032981573153,0),(7,0),(3,0),(5,0),(7939792673644241,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_939 : safe 15877287205 15849990144 2 939 48 :=
  scan_sound 15877287205 15849990144 2 939 [(3,0),(1178168863086521,0),(23,0),(3,0),(8843793833983865,0),(13,0),(3,0),(6294796389838001,0),(5,0),(3,0),(7,0),(31,0),(3,0),(5,0),(7053640503862193,0),(3,0),(13,0),(7,0),(3,0),(9324099118078145,0),(11,0),(3,0),(5895638009658833,0),(5,0),(3,0),(23,0),(169,0),(3,0),(5,0),(403,0),(3,0),(7,0),(17,0),(3,0),(19,0),(2806750337638529,0),(3,0),(73,0),(5,0),(3,0),(11459615783826569,0),(1998910556896409,0),(3,0),(5,0),(13,0),(3,0),(8871907520118833,0),(19,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_1035 : safe 15877287205 15849990144 2 1035 48 :=
  scan_sound 15877287205 15849990144 2 1035 [(3,0),(17,0),(3227753923377281,0),(3,0),(7,0),(5,0),(3,0),(13,0),(1096495496830409,0),(3,0),(5,0),(7,0),(3,0),(14218921428251465,0),(9253690571291249,0),(3,0),(11,0),(13,0),(3,0),(29,0),(5,0),(3,0),(13,0),(23,0),(3,0),(5,0),(18157038517264865,0),(3,0),(13480226386402073,0),(11501961351653897,0),(3,0),(4889940216461201,0),(7,0),(3,0),(73,0),(5,0),(3,0),(19,0),(11,0),(3,0),(5,0),(17076180542809817,0),(3,0),(19,0),(13130700015524441,0),(3,0),(7,0),(10068227668517201,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_1131 : safe 15877287205 15849990144 2 1131 16 :=
  scan_sound 15877287205 15849990144 2 1131 [(3,0),(11,0),(5,0),(3,0),(17,0),(7,0),(3,0),(5,0),(31,0),(3,0),(361,0),(13,0),(3,0),(13,0),(19,0),(3,0)] (by decide)
private lemma b_2_2_1_1_12 : barrier 15877287205 15849990144 2 := block (n:=544) (join (join (join z_2_2_1_1_12_75 (join z_2_2_1_1_12_171 z_2_2_1_1_12_267)) (join z_2_2_1_1_12_363 (join z_2_2_1_1_12_459 z_2_2_1_1_12_555))) (join (join z_2_2_1_1_12_651 (join z_2_2_1_1_12_747 z_2_2_1_1_12_843)) (join z_2_2_1_1_12_939 (join z_2_2_1_1_12_1035 z_2_2_1_1_12_1131)))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_13_75 : safe 15877287205 15849990144 3 75 48 :=
  scan_sound 15877287205 15849990144 3 75 [(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_13_171 : safe 15877287205 15849990144 3 171 48 :=
  scan_sound 15877287205 15849990144 3 171 [(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_13_267 : safe 15877287205 15849990144 3 267 48 :=
  scan_sound 15877287205 15849990144 3 267 [(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(11,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(19,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_13_363 : safe 15877287205 15849990144 3 363 9 :=
  scan_sound 15877287205 15849990144 3 363 [(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(13,0),(0,0)] (by decide)
private lemma b_2_2_1_1_13 : barrier 15877287205 15849990144 3 := block (n:=153) (join (join z_2_2_1_1_13_75 z_2_2_1_1_13_171) (join z_2_2_1_1_13_267 z_2_2_1_1_13_363)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_14_75 : safe 15877287205 15849990144 4 75 21 :=
  scan_sound 15877287205 15849990144 4 75 [(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0)] (by decide)
private lemma b_2_2_1_1_14 : barrier 15877287205 15849990144 4 := block (n:=21) z_2_2_1_1_14_75 (by decide)
private lemma b_2_2_1_1_15 : barrier 15877287205 15849990144 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_2_2_1_1_16 : barrier 15877287205 15849990144 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_2_1_1_1 : certified 15877287205 15849990144 [] := by
  intro _ _
  refine ⟨by decide,?_⟩
  intro a lo hi
  interval_cases a
  · exact b_2_2_1_1_11
  · exact b_2_2_1_1_12
  · exact b_2_2_1_1_13
  · exact b_2_2_1_1_14
  · exact b_2_2_1_1_15
  · exact b_2_2_1_1_16

private lemma row_2_2_1_1 : certified 217497085 214189056 [73] := branch (takeCase row_2_2_1_1_1 (takeCase (fun _ => quick 265234879577 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 5739941660379401 (by decide)) (capEnd (by decide))))))

private lemma row_2_2_1_2 : certified 6742409635 6646554144 [73] := branch (takeCase (fun _ => quick 223287914687 (by decide)) (takeCase (fun _ => quick 14063707457159 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_1_3 : certified 209014698685 206049871872 [73] := branch (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide))))

private lemma row_2_2_1_4 : certified 6479455659235 6387552721440 [73] := branch (takeCase (fun _ => quick 12602491890815 (by decide)) (takeCase (fun _ => quick 1505797563968615 (by decide)) (capEnd (by decide))))

private lemma row_2_2_1_5 : certified 200863125436285 198014141058048 [73] := branch (takeCase (fun _ => quick 19 (by decide)) (capEnd (by decide)))

private lemma row_2_2_1 : certified 7016035 6693408 [31, 73] := branch (takeCase row_2_2_1_1 (takeCase row_2_2_1_2 (takeCase row_2_2_1_3 (takeCase row_2_2_1_4 (takeCase row_2_2_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_2_2_2_1 : certified 5002432955 4935272832 [73] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_2_2 : certified 155075421605 153147685068 [73] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_2_2_3 : certified 4807338069755 4747732464384 [73] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_2_2_4 : certified 149027480162405 147179860623180 [73] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_2 : certified 161368805 154227276 [31, 73] := branch (takeCase row_2_2_2_1 (takeCase row_2_2_2_2 (takeCase row_2_2_2_3 (takeCase row_2_2_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_2_3_1 : certified 115055957965 113520199680 [73] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_3_2 : certified 3566734696915 3522673696320 [73] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_2_3_3 : certified 110568775604365 109206432092160 [73] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_3 : certified 3711482515 3547506240 [31, 73] := branch (takeCase row_2_2_3_1 (takeCase row_2_2_3_2 (takeCase row_2_2_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_2_4_1 : certified 2646287033195 2610973517184 [73] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_2_4_2 : certified 82034898029045 81021771955116 [73] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_4 : certified 85364097845 81592922412 [31, 73] := branch (takeCase row_2_2_4_1 (takeCase row_2_2_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_2_5_1 : certified 60864601763485 60052399819776 [73] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_5 : certified 1963374250435 1876637494368 [31, 73] := branch (takeCase row_2_2_5_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_2_6 : certified 45157607760005 43162662649356 [31, 73] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_2_7 : certified 1038624978480115 992741241214080 [31, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_2_8 : certified 23888374505042645 22833048548202732 [31, 73] := branch (capEnd (by decide))

private lemma row_2_2 : certified 305045 278892 [23, 31, 73] := branch (takeCase row_2_2_1 (takeCase row_2_2_2 (takeCase row_2_2_3 (takeCase row_2_2_4 (takeCase row_2_2_5 (takeCase row_2_2_6 (takeCase row_2_2_7 (takeCase row_2_2_8 (capEnd (by decide))))))))))

private lemma row_2_3_1_1 : certified 4132444615 4070154240 [73] := branch (takeCase (fun _ => quick 27327213371 (by decide)) (takeCase (fun _ => quick 1092569570147 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_2_3_1_2 : certified 128105783065 126301973760 [73] := branch (takeCase (fun _ => quick 1078673136485 (by decide)) (takeCase (fun _ => quick 95789390030141 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_2_3_1_3 : certified 3971279275015 3915488378880 [73] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_2_3_1_4 : certified 123109657525465 121380266937600 [73] := branch (takeCase (fun _ => quick 898132888162469 (by decide)) (capEnd (by decide)))

private lemma row_2_3_1 : certified 133304665 127192320 [31, 73] := branch (takeCase row_2_3_1_1 (takeCase row_2_3_1_2 (takeCase row_2_3_1_3 (takeCase row_2_3_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_3_2_1 : certified 95046226145 93783137280 [73] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_3_2_2 : certified 2946433010495 2910207978720 [73] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_3_2_3 : certified 91339423325345 90219378063360 [73] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_2 : certified 3066007295 2930723040 [31, 73] := branch (takeCase row_2_3_2_1 (takeCase row_2_3_2_2 (takeCase row_2_3_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_3_3_1 : certified 2186063201335 2157181747200 [73] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_3_3_2 : certified 67767959241385 66940046092800 [73] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_3 : certified 70518167785 67411929600 [31, 73] := branch (takeCase row_2_3_3_1 (takeCase row_2_3_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_3_4_1 : certified 50279453630705 49615349775360 [73] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_4 : certified 1621917859055 1550479680480 [31, 73] := branch (takeCase row_2_3_4_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_3_5 : certified 37304110758265 35661037950720 [31, 73] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_3_6 : certified 857994547440095 820203878166240 [31, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_3_7 : certified 19733874591122185 18864689203123200 [31, 73] := branch (capEnd (by decide))

private lemma row_2_3 : certified 5795855 5299680 [23, 31, 73] := branch (takeCase row_2_3_1 (takeCase row_2_3_2 (takeCase row_2_3_3 (takeCase row_2_3_4 (takeCase row_2_3_5 (takeCase row_2_3_6 (takeCase row_2_3_7 (capEnd (by decide)))))))))

private lemma row_2_4_1_1 : certified 78516447685 77333492736 [73] := branch (takeCase (fun _ => quick 1007615967545 (by decide)) (takeCase (fun _ => quick 413711970756977 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_2_4_1_2 : certified 2434009878235 2399754946464 [73] := branch (takeCase (fun _ => quick 28657433711399 (by decide)) (takeCase (fun _ => quick 5609441711357231 (by decide)) (capEnd (by decide))))

private lemma row_2_4_1_3 : certified 75454306225285 74394820012032 [73] := branch (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide)))

private lemma row_2_4_1 : certified 2532788635 2416671648 [31, 73] := branch (takeCase row_2_4_1_1 (takeCase row_2_4_1_2 (takeCase row_2_4_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_4_2_1 : certified 1805878296755 1781892561792 [73] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_4_2_2 : certified 55982227199405 55294353558108 [73] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_4_2 : certified 58254138605 55684142556 [31, 73] := branch (takeCase row_2_4_2_1 (takeCase row_2_4_2_2 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_4_3_1 : certified 41535200825365 40986751150080 [73] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_4_3 : certified 1339845187915 1280835973440 [31, 73] := branch (takeCase row_2_4_3_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_4_4 : certified 30816439322045 29459328083772 [31, 73] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_4_5 : certified 708778104407035 677564646621408 [31, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_4_6 : certified 16301896401361805 15583986972987036 [31, 73] := branch (capEnd (by decide))

private lemma row_2_4 : certified 110121245 100694652 [23, 31, 73] := branch (takeCase row_2_4_1 (takeCase row_2_4_2 (takeCase row_2_4_3 (takeCase row_2_4_4 (takeCase row_2_4_5 (takeCase row_2_4_6 (capEnd (by decide))))))))

private lemma row_2_5_1_1 : certified 1491812506015 1469336924160 [73] := branch (takeCase (fun _ => quick 6267089040131 (by decide)) (takeCase (fun _ => quick 254595133702379 (by decide)) (capEnd (by decide))))

private lemma row_2_5_1_2 : certified 46246187686465 45595361427840 [73] := branch (takeCase (fun _ => quick 614005814739101 (by decide)) (capEnd (by decide)))

private lemma row_2_5_1 : certified 48122984065 45916778880 [31, 73] := branch (takeCase row_2_5_1_1 (takeCase row_2_5_1_2 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_5_2_1 : certified 34311687638345 33855971627520 [73] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_5_2 : certified 1106828633495 1057999113360 [31, 73] := branch (takeCase row_2_5_2_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_5_3_1 : certified 789168815681935 778748569804800 [73] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_5_3 : certified 25457058570385 24335892806400 [31, 73] := branch (takeCase row_2_5_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_5_4 : certified 585512347118855 559727447746320 [31, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_5_5 : certified 13466783983733665 12873733211364480 [31, 73] := branch (capEnd (by decide))

private lemma row_2_5 : certified 2092303655 1913199120 [23, 31, 73] := branch (takeCase row_2_5_1 (takeCase row_2_5_2 (takeCase row_2_5_3 (takeCase row_2_5_4 (takeCase row_2_5_5 (capEnd (by decide)))))))

private lemma row_2_6_1_1 : certified 28344437614285 27917402121216 [73] := branch (takeCase (fun _ => quick 1918117047478097 (by decide)) (capEnd (by decide)))

private lemma row_2_6_1 : certified 914336697235 872418816288 [31, 73] := branch (takeCase row_2_6_1_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_6_2_1 : certified 651922065128555 643263473876352 [73] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_6_2 : certified 21029744036405 20101983558636 [31, 73] := branch (takeCase row_2_6_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_6_3 : certified 483684112837315 462381972632640 [31, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_6_4 : certified 11124734595258245 10634821721334732 [31, 73] := branch (capEnd (by decide))

private lemma row_2_6 : certified 39753769445 36350784012 [23, 31, 73] := branch (takeCase row_2_6_1 (takeCase row_2_6_2 (takeCase row_2_6_3 (takeCase row_2_6_4 (capEnd (by decide))))))

private lemma row_2_7_1_1 : certified 538544314671415 530430640865280 [73] := branch (takeCase (fun _ => quick 5201565772814219 (by decide)) (capEnd (by decide)))

private lemma row_2_7_1 : certified 17372397247465 16575957527040 [31, 73] := branch (takeCase row_2_7_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_7_2 : certified 399565136691695 381937688018880 [31, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_7_3 : certified 9189998143908985 8785257489331200 [31, 73] := branch (capEnd (by decide))

private lemma row_2_7 : certified 755321619455 690664896960 [23, 31, 73] := branch (takeCase row_2_7_1 (takeCase row_2_7_2 (takeCase row_2_7_3 (capEnd (by decide)))))

private lemma row_2_8_1 : certified 330075547701835 314943193031328 [31, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_8_2 : certified 7591737597142205 7256816072763516 [31, 73] := branch (capEnd (by decide))

private lemma row_2_8 : certified 14351110769645 13122633042972 [23, 31, 73] := branch (takeCase row_2_8_1 (takeCase row_2_8_2 (capEnd (by decide))))

private lemma row_2_9_1 : certified 6271435406334865 5983920667612800 [31, 73] := branch (capEnd (by decide))

private lemma row_2_9 : certified 272671104623255 249330027817200 [23, 31, 73] := branch (takeCase row_2_9_1 (capEnd (by decide)))

private lemma row_2_10 : certified 5180750987841845 4737270528527532 [23, 31, 73] := branch (capEnd (by decide))

private lemma row_2 : certified 845 732 [19, 23, 31, 73] := branch (takeCase row_2_1 (takeCase row_2_2 (takeCase row_2_3 (takeCase row_2_4 (takeCase row_2_5 (takeCase row_2_6 (takeCase row_2_7 (takeCase row_2_8 (takeCase row_2_9 (takeCase row_2_10 (capEnd (by decide))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_75 : safe 10863407035 10820812800 1 75 48 :=
  scan_sound 10863407035 10820812800 1 75 [(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_171 : safe 10863407035 10820812800 1 171 48 :=
  scan_sound 10863407035 10820812800 1 171 [(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(460097238079,0),(7,0),(3,0),(259516483081,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_267 : safe 10863407035 10820812800 1 267 48 :=
  scan_sound 10863407035 10820812800 1 267 [(3,0),(177411111547,0),(16432925393,0),(3,0),(5,0),(15748837379,0),(3,0),(506566208023,0),(139284569261,0),(3,0),(7,0),(17,0),(3,0),(212337274771,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(356316732869,0),(3,0),(65,0),(339170308151,0),(3,0),(491433924139,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(247419081053,0),(3,0),(5,0),(845,0),(3,0),(11,0),(7,0),(3,0),(205076281069,0),(32504344907,0),(3,0),(646794975391,0),(5,0),(3,0),(648897667177,0),(19,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_363 : safe 10863407035 10820812800 1 363 48 :=
  scan_sound 10863407035 10820812800 1 363 [(3,0),(5,0),(115,0),(3,0),(7,0),(665098549091,0),(3,0),(13,0),(95,0),(3,0),(662752226881,0),(5,0),(3,0),(65,0),(17,0),(3,0),(5,0),(369171015419,0),(3,0),(660494630863,0),(13,0),(3,0),(11,0),(798262514327,0),(3,0),(7,0),(5,0),(3,0),(586037442997,0),(720227943443,0),(3,0),(5,0),(7,0),(3,0),(644617952113,0),(155,0),(3,0),(19,0),(382360484537,0),(3,0),(956382800461,0),(5,0),(3,0),(635954148607,0),(11,0),(3,0),(5,0),(116636324039,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_459 : safe 10863407035 10820812800 1 459 26 :=
  scan_sound 10863407035 10820812800 1 459 [(3,0),(707928829243,0),(198157632401,0),(3,0),(65,0),(7,0),(3,0),(11,0),(5,0),(3,0),(12477856417,0),(13,0),(3,0),(5,0),(223765334249,0),(3,0),(243522317053,0),(17,0),(3,0),(7,0),(70874189957,0),(3,0),(310717630201,0),(5,0),(3,0),(947094331627,0)] (by decide)
private lemma b_3_1_1_1_11 : barrier 10863407035 10820812800 1 := block (n:=218) (join (join z_3_1_1_1_11_75 z_3_1_1_1_11_171) (join z_3_1_1_1_11_267 (join z_3_1_1_1_11_363 z_3_1_1_1_11_459))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_75 : safe 10863407035 10820812800 2 75 48 :=
  scan_sound 10863407035 10820812800 2 75 [(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_171 : safe 10863407035 10820812800 2 171 48 :=
  scan_sound 10863407035 10820812800 2 171 [(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(106290053444927,0),(7,0),(3,0),(65,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_267 : safe 10863407035 10820812800 2 267 48 :=
  scan_sound 10863407035 10820812800 2 267 [(3,0),(65,0),(128128171013663,0),(3,0),(5,0),(95,0),(3,0),(72185411680943,0),(365,0),(3,0),(7,0),(17,0),(3,0),(51526200089687,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(22335275963687,0),(3,0),(95,0),(6597084638447,0),(3,0),(45954224298887,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(33091381475063,0),(3,0),(5,0),(26557251142367,0),(3,0),(11,0),(7,0),(3,0),(65,0),(95,0),(3,0),(95,0),(5,0),(3,0),(156887407107503,0),(19,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_363 : safe 10863407035 10820812800 2 363 48 :=
  scan_sound 10863407035 10820812800 2 363 [(3,0),(5,0),(65,0),(3,0),(7,0),(4745,0),(3,0),(13,0),(98389270632983,0),(3,0),(134487933907007,0),(5,0),(3,0),(110257668986903,0),(17,0),(3,0),(5,0),(155,0),(3,0),(331018157783903,0),(13,0),(3,0),(11,0),(358586766193583,0),(3,0),(7,0),(5,0),(3,0),(65,0),(178826565898583,0),(3,0),(5,0),(7,0),(3,0),(284074132987103,0),(318317894759327,0),(3,0),(19,0),(155,0),(3,0),(283648183426967,0),(5,0),(3,0),(131254183552703,0),(11,0),(3,0),(5,0),(166129087596047,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_459 : safe 10863407035 10820812800 2 459 26 :=
  scan_sound 10863407035 10820812800 2 459 [(3,0),(229675240227623,0),(95,0),(3,0),(95,0),(7,0),(3,0),(11,0),(5,0),(3,0),(208918249444223,0),(13,0),(3,0),(5,0),(472065759143087,0),(3,0),(437425722352823,0),(17,0),(3,0),(7,0),(186368878807463,0),(3,0),(65,0),(5,0),(3,0),(144926379855623,0)] (by decide)
private lemma b_3_1_1_1_12 : barrier 10863407035 10820812800 2 := block (n:=218) (join (join z_3_1_1_1_12_75 z_3_1_1_1_12_171) (join z_3_1_1_1_12_267 (join z_3_1_1_1_12_363 z_3_1_1_1_12_459))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_13_75 : safe 10863407035 10820812800 3 75 48 :=
  scan_sound 10863407035 10820812800 3 75 [(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_13_171 : safe 10863407035 10820812800 3 171 48 :=
  scan_sound 10863407035 10820812800 3 171 [(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(15030696643737151,0),(7,0),(3,0),(17137515649959769,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_13_267 : safe 10863407035 10820812800 3 267 48 :=
  scan_sound 10863407035 10820812800 3 267 [(3,0),(34216231569860227,0),(3462624970316273,0),(3,0),(5,0),(31110589796380571,0),(3,0),(65,0),(42908689502502389,0),(3,0),(7,0),(17,0),(3,0),(29865231128093899,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(65,0),(3,0),(65,0),(13834294342018919,0),(3,0),(65,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(64073644547457413,0),(3,0),(5,0),(845,0),(3,0),(11,0),(7,0),(3,0),(50365892091394741,0),(3825255619528307,0),(3,0),(31772224862238559,0),(5,0),(3,0),(65,0),(19,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_13_363 : safe 10863407035 10820812800 3 363 28 :=
  scan_sound 10863407035 10820812800 3 363 [(3,0),(5,0),(115,0),(3,0),(7,0),(107300642554235579,0),(3,0),(13,0),(95,0),(3,0),(41237286051770689,0),(5,0),(3,0),(65,0),(17,0),(3,0),(5,0),(84585630350962691,0),(3,0),(138699821386053103,0),(13,0),(3,0),(11,0),(51233016922668167,0),(3,0),(7,0),(5,0),(3,0)] (by decide)
private lemma b_3_1_1_1_13 : barrier 10863407035 10820812800 3 := block (n:=172) (join (join z_3_1_1_1_13_75 z_3_1_1_1_13_171) (join z_3_1_1_1_13_267 z_3_1_1_1_13_363)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_14_75 : safe 10863407035 10820812800 4 75 26 :=
  scan_sound 10863407035 10820812800 4 75 [(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0)] (by decide)
private lemma b_3_1_1_1_14 : barrier 10863407035 10820812800 4 := block (n:=26) z_3_1_1_1_14_75 (by decide)
private lemma b_3_1_1_1_15 : barrier 10863407035 10820812800 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_3_1_1_1_16 : barrier 10863407035 10820812800 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_3_1_1_1_1 : certified 10863407035 10820812800 [] := by
  intro _ _
  refine ⟨by decide,?_⟩
  intro a lo hi
  interval_cases a
  · exact b_3_1_1_1_11
  · exact b_3_1_1_1_12
  · exact b_3_1_1_1_13
  · exact b_3_1_1_1_14
  · exact b_3_1_1_1_15
  · exact b_3_1_1_1_16

private lemma row_3_1_1_1 : certified 148813795 146227200 [73] := branch (takeCase row_3_1_1_1_1 (takeCase (fun _ => quick 29459408711 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 269399927431319 (by decide)) (capEnd (by decide))))))

private lemma row_3_1_1_2 : certified 4613227645 4537612800 [73] := branch (takeCase (fun _ => quick 46453695713 (by decide)) (takeCase (fun _ => quick 388496575961 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_1_3 : certified 143010056995 140670566400 [73] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_1_4 : certified 4433311766845 4360792128000 [73] := branch (takeCase (fun _ => quick 17692172483873 (by decide)) (takeCase (fun _ => quick 2099659110079001 (by decide)) (capEnd (by decide))))

private lemma row_3_1_1_5 : certified 137432664772195 135184560537600 [73] := branch (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide)))

private lemma row_3_1_1 : certified 4800445 4569600 [31, 73] := branch (takeCase row_3_1_1_1 (takeCase row_3_1_1_2 (takeCase row_3_1_1_3 (takeCase row_3_1_1_4 (takeCase row_3_1_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_3_1_2_1 : certified 3422717285 3369318400 [73] := branch (takeCase (fun _ => quick 36027000601 (by decide)) (takeCase (fun _ => quick 3549991991377 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_2_2 : certified 106104235835 104554161600 [73] := branch (takeCase (fun _ => quick 1385544444871 (by decide)) (takeCase (fun _ => quick 95001423003727 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_2_3 : certified 3289231310885 3241284300800 [73] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_3_1_2_4 : certified 101966170637435 100479918616000 [73] := branch (takeCase (fun _ => quick 1451860725414151 (by decide)) (capEnd (by decide)))

private lemma row_3_1_2 : certified 110410235 105291200 [31, 73] := branch (takeCase row_3_1_2_1 (takeCase row_3_1_2_2 (takeCase row_3_1_2_3 (takeCase row_3_1_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_3_1_3_1 : certified 78722497555 77500416000 [73] := branch (takeCase (fun _ => quick 855199141967 (by decide)) (takeCase (fun _ => quick 44023882808279 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_3_2 : certified 2440397424205 2404934784000 [73] := branch (takeCase (fun _ => quick 24752969787857 (by decide)) (takeCase (fun _ => quick 645731333729609 (by decide)) (capEnd (by decide))))

private lemma row_3_1_3_3 : certified 75652320150355 74555400192000 [73] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_3_1_3 : certified 2539435405 2421888000 [31, 73] := branch (takeCase row_3_1_3_1 (takeCase row_3_1_3_2 (takeCase row_3_1_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_1_4_1 : certified 1810617443765 1782515660800 [73] := branch (takeCase (fun _ => quick 4975656471689 (by decide)) (takeCase (fun _ => quick 201800096434753 (by decide)) (capEnd (by decide))))

private lemma row_3_1_4_2 : certified 56129140756715 55313689099200 [73] := branch (takeCase (fun _ => quick 29147947224919 (by decide)) (capEnd (by decide)))

private lemma row_3_1_4 : certified 58407014315 55703614400 [31, 73] := branch (takeCase row_3_1_4_1 (takeCase row_3_1_4_2 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_1_5_1 : certified 41644201206595 40997866291200 [73] := branch (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide)))

private lemma row_3_1_5 : certified 1343361329245 1281183321600 [31, 73] := branch (takeCase row_3_1_5_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_1_6 : certified 30897310572635 29467216587200 [31, 73] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_1_7 : certified 710638143170605 677745981696000 [31, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_1_8 : certified 16344677292923915 15588157579198400 [31, 73] := branch (capEnd (by decide))

private lemma row_3_1 : certified 208715 190400 [23, 31, 73] := branch (takeCase row_3_1_1 (takeCase row_3_1_2 (takeCase row_3_1_3 (takeCase row_3_1_4 (takeCase row_3_1_5 (takeCase row_3_1_6 (takeCase row_3_1_7 (takeCase row_3_1_8 (capEnd (by decide))))))))))

private lemma row_3_2_1_1 : certified 2827462105 2785628160 [73] := branch (takeCase (fun _ => quick 27998338469 (by decide)) (takeCase (fun _ => quick 606574385789 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_3_2_1_2 : certified 87651325255 86441523840 [73] := branch (takeCase (fun _ => quick 1089145879739 (by decide)) (takeCase (fun _ => quick 64783303772003 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_3_2_1_3 : certified 2717191082905 2679774289920 [73] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_3_2_1_4 : certified 84232923570055 83073090038400 [73] := branch (takeCase (fun _ => quick 835022172449147 (by decide)) (capEnd (by decide)))

private lemma row_3_2_1 : certified 91208455 87050880 [31, 73] := branch (takeCase row_3_2_1_1 (takeCase row_3_2_1_2 (takeCase row_3_2_1_3 (takeCase row_3_2_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_3_2_2_1 : certified 65031628415 64185515520 [73] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_3_2_2_2 : certified 2015980480865 1991756778480 [73] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_2_2_3 : certified 62495394906815 61746465930240 [73] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_2 : certified 2097794465 2005797360 [31, 73] := branch (takeCase row_3_2_2_1 (takeCase row_3_2_2_2 (takeCase row_3_2_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_2_3_1 : certified 1495727453545 1476382924800 [73] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_2_3_2 : certified 46367551059895 45814007635200 [73] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_3 : certified 48249272695 46136966400 [31, 73] := branch (takeCase row_3_2_3_1 (takeCase row_3_2_3_2 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_2_4_1 : certified 34401731431535 33956923338240 [73] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_4 : certified 1109733271985 1061153854320 [31, 73] := branch (takeCase row_3_2_4_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_2_5_1 : certified 791239822925305 781009352847360 [73] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_5 : certified 25523865255655 24406542276480 [31, 73] := branch (takeCase row_3_2_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_2_6 : certified 587048900880065 561350475986160 [31, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_2_7 : certified 13502124720241495 12911060951308800 [31, 73] := branch (capEnd (by decide))

private lemma row_3_2 : certified 3965585 3627120 [23, 31, 73] := branch (takeCase row_3_2_1 (takeCase row_3_2_2 (takeCase row_3_2_3 (takeCase row_3_2_4 (takeCase row_3_2_5 (takeCase row_3_2_6 (takeCase row_3_2_7 (capEnd (by decide)))))))))

private lemma row_3_3_1_1 : certified 53721779995 52934246400 [73] := branch (takeCase (fun _ => quick 65834652263 (by decide)) (takeCase (fun _ => quick 45188330052911 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_3_3_1_2 : certified 1665375179845 1642615833600 [73] := branch (takeCase (fun _ => quick 1999388310713 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_3_1_3 : certified 51626630575195 50922745036800 [73] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_3_3_1 : certified 1732960645 1654195200 [31, 73] := branch (takeCase row_3_3_1_1 (takeCase row_3_3_1_2 (takeCase row_3_3_1_3 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_3_3_2_1 : certified 1235600939885 1219693260800 [73] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_3_2_2 : certified 38303629136435 37848606499200 [73] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_3_2 : certified 39858094835 38115414400 [31, 73] := branch (takeCase row_3_3_2_1 (takeCase row_3_3_2_2 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_3_3_1 : certified 28418821617355 28055150592000 [73] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_3_3 : certified 916736181205 876723456000 [31, 73] := branch (takeCase row_3_3_3_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_3_4_1 : certified 653632897199165 645270669209600 [73] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_3_4 : certified 21084932167715 20164708412800 [31, 73] := branch (takeCase row_3_3_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_3_5 : certified 484953439857445 463788362419200 [31, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_3_6 : certified 11153929116721235 10667132404566400 [31, 73] := branch (capEnd (by decide))

private lemma row_3_3 : certified 75346115 68924800 [23, 31, 73] := branch (takeCase row_3_3_1 (takeCase row_3_3_2 (takeCase row_3_3_3 (takeCase row_3_3_4 (takeCase row_3_3_5 (takeCase row_3_3_6 (capEnd (by decide))))))))

private lemma row_3_4_1_1 : certified 1020713819905 1005757992960 [73] := branch (takeCase (fun _ => quick 13064789718749 (by decide)) (takeCase (fun _ => quick 440348266465781 (by decide)) (capEnd (by decide))))

private lemma row_3_4_1_2 : certified 31642128417055 31209927719040 [73] := branch (takeCase (fun _ => quick 36989264372867 (by decide)) (capEnd (by decide)))

private lemma row_3_4_1 : certified 32926252255 31429937280 [31, 73] := branch (takeCase row_3_4_1_1 (takeCase row_3_4_1_2 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_4_2_1 : certified 23476417857815 23174340421120 [73] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_4_2_2 : certified 727768953592265 719128751192880 [73] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_4_2 : certified 757303801865 724198138160 [31, 73] := branch (takeCase row_3_4_2_1 (takeCase row_3_4_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_4_3_1 : certified 539957610729745 533051736268800 [73] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_4_3 : certified 17417987442895 16657866758400 [31, 73] := branch (takeCase row_3_4_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_4_4 : certified 400613711186585 383132245023920 [31, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_4_5 : certified 9214115357291455 8812042945130880 [31, 73] := branch (capEnd (by decide))

private lemma row_3_4 : certified 1431576185 1309580720 [23, 31, 73] := branch (takeCase row_3_4_1 (takeCase row_3_4_2 (takeCase row_3_4_3 (takeCase row_3_4_4 (takeCase row_3_4_5 (capEnd (by decide)))))))

private lemma row_3_5_1_1 : certified 19393562578195 19109409177600 [73] := branch (takeCase (fun _ => quick 268383400831823 (by decide)) (capEnd (by decide)))

private lemma row_3_5_1_2 : certified 601200439924045 592988853542400 [73] := branch (takeCase (fun _ => quick 958325816523473 (by decide)) (capEnd (by decide)))

private lemma row_3_5_1 : certified 625598792845 597169036800 [31, 73] := branch (takeCase row_3_5_1_1 (takeCase row_3_5_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_5_2_1 : certified 446051939298485 440312636467200 [73] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_5_2 : certified 14388772235435 13759769889600 [31, 73] := branch (takeCase row_3_5_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_5_3 : certified 330941761415005 316499589504000 [31, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_5_4 : certified 7611660512545115 7279515440635200 [31, 73] := branch (capEnd (by decide))

private lemma row_3_5 : certified 27199947515 24882043200 [23, 31, 73] := branch (takeCase row_3_5_1 (takeCase row_3_5_2 (takeCase row_3_5_3 (takeCase row_3_5_4 (capEnd (by decide))))))

private lemma row_3_6_1_1 : certified 368477688985705 363078781685760 [73] := branch (takeCase (fun _ => quick 2527790568114005 (by decide)) (capEnd (by decide)))

private lemma row_3_6_1 : certified 11886377064055 11346211927680 [31, 73] := branch (takeCase row_3_6_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_6_2 : certified 273386672473265 261435633166960 [31, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_6_3 : certified 6287893466885095 6013492321670400 [31, 73] := branch (capEnd (by decide))

private lemma row_3_6 : certified 516799002785 472758830320 [23, 31, 73] := branch (takeCase row_3_6_1 (takeCase row_3_6_2 (takeCase row_3_6_3 (capEnd (by decide)))))

private lemma row_3_7_1 : certified 225841164217045 215578026854400 [31, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_7_2 : certified 5194346776992035 4967277035436800 [31, 73] := branch (capEnd (by decide))

private lemma row_3_7 : certified 9819181052915 8982417785600 [23, 31, 73] := branch (takeCase row_3_7_1 (takeCase row_3_7_2 (capEnd (by decide))))

private lemma row_3_8_1 : certified 4290982120123855 4095982510462080 [31, 73] := branch (capEnd (by decide))

private lemma row_3_8 : certified 186564440005385 170665937935920 [23, 31, 73] := branch (takeCase row_3_8_1 (capEnd (by decide)))

private lemma row_3_9 : certified 3544724360102315 3242652820792000 [23, 31, 73] := branch (capEnd (by decide))

private lemma row_3 : certified 10985 9520 [19, 23, 31, 73] := branch (takeCase row_3_1 (takeCase row_3_2 (takeCase row_3_3 (takeCase row_3_4 (takeCase row_3_5 (takeCase row_3_6 (takeCase row_3_7 (takeCase row_3_8 (takeCase row_3_9 (capEnd (by decide)))))))))))

private lemma row_4_1_1_1 : certified 1934579335 1901015040 [73] := branch (takeCase (fun _ => quick 19581264251 (by decide)) (takeCase (fun _ => quick 1611058174883 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 3995985621796403 (by decide)) (capEnd (by decide))))))

private lemma row_4_1_1_2 : certified 59971959385 58990872960 [73] := branch (takeCase (fun _ => quick 138896003621 (by decide)) (takeCase (fun _ => quick 8637520011005 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_4_1_1_3 : certified 1859130740935 1828776468480 [73] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_4_1_1_4 : certified 57633052968985 56692129929600 [73] := branch (takeCase (fun _ => quick 654897602480741 (by decide)) (capEnd (by decide)))

private lemma row_4_1_1 : certified 62405785 59406720 [31, 73] := branch (takeCase row_4_1_1_1 (takeCase row_4_1_1_2 (takeCase row_4_1_1_3 (takeCase row_4_1_1_4 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_4_1_2_1 : certified 44495324705 43802554880 [73] := branch (takeCase (fun _ => quick 165634924605 (by decide)) (takeCase (fun _ => quick 15808030877269 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_4_1_2_2 : certified 1379355065855 1359248031120 [73] := branch (takeCase (fun _ => quick 12896399638627 (by decide)) (takeCase (fun _ => quick 436431973555723 (by decide)) (capEnd (by decide))))

private lemma row_4_1_2_3 : certified 42760007041505 42138057794560 [73] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_4_1_2 : certified 1435333055 1368829840 [31, 73] := branch (takeCase row_4_1_2_1 (takeCase row_4_1_2_2 (takeCase row_4_1_2_3 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_4_1_3_1 : certified 1023392468215 1007537971200 [73] := branch (takeCase (fun _ => quick 12550171762379 (by decide)) (takeCase (fun _ => quick 50275541298803 (by decide)) (capEnd (by decide))))

private lemma row_4_1_3_2 : certified 31725166514665 31265162668800 [73] := branch (takeCase (fun _ => quick 44387939346389 (by decide)) (capEnd (by decide)))

private lemma row_4_1_3 : certified 33012660265 31485561600 [31, 73] := branch (takeCase row_4_1_3_1 (takeCase row_4_1_3_2 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_1_4_1 : certified 23538026768945 23173452546560 [73] := branch (takeCase (fun _ => quick 308724260619117 (by decide)) (capEnd (by decide)))

private lemma row_4_1_4_2 : certified 729678829837295 719101199335440 [73] := branch (takeCase (fun _ => quick 9980897453319667 (by decide)) (capEnd (by decide)))

private lemma row_4_1_4 : certified 759291186095 724170392080 [31, 73] := branch (takeCase row_4_1_4_1 (takeCase row_4_1_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_1_5_1 : certified 541374615685735 532989487779840 [73] := branch (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide)))

private lemma row_4_1_5 : certified 17463697280185 16655921493120 [31, 73] := branch (takeCase row_4_1_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_1_6 : certified 401665037444255 383086196817040 [31, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_1_7 : certified 9238295861217865 8810982529267200 [31, 73] := branch (capEnd (by decide))

private lemma row_4_1 : certified 2713295 2475280 [23, 31, 73] := branch (takeCase row_4_1_1 (takeCase row_4_1_2 (takeCase row_4_1_3 (takeCase row_4_1_4 (takeCase row_4_1_5 (takeCase row_4_1_6 (takeCase row_4_1_7 (capEnd (by decide)))))))))

private lemma row_4_2_1_1 : certified 36757007365 36214336512 [73] := branch (takeCase (fun _ => quick 1640265856505 (by decide)) (takeCase (fun _ => quick 117906087783473 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_4_2_1_2 : certified 1139467228315 1123776129888 [73] := branch (takeCase (fun _ => quick 78973734773351 (by decide)) (takeCase (fun _ => quick 784692466773455 (by decide)) (capEnd (by decide))))

private lemma row_4_2_1_3 : certified 35323484077765 34838191724544 [73] := branch (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide)))

private lemma row_4_2_1 : certified 1185709915 1131698016 [31, 73] := branch (takeCase row_4_2_1_1 (takeCase row_4_2_1_2 (takeCase row_4_2_1_3 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_4_2_2_1 : certified 845411169395 834438670464 [73] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_2_2_2 : certified 26207746251245 25893674992836 [73] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_2_2 : certified 27271328045 26076208452 [31, 73] := branch (takeCase row_4_2_2_1 (takeCase row_4_2_2_2 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_2_3_1 : certified 19444456896085 19193598351360 [73] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_2_3_2 : certified 602778163778635 595601348840640 [73] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_2_3 : certified 627240545035 599799948480 [31, 73] := branch (takeCase row_4_2_3_1 (takeCase row_4_2_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_2_4_1 : certified 447222508609955 441454271011968 [73] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_2_4 : certified 14426532535805 13795445969124 [31, 73] := branch (takeCase row_4_2_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_2_5 : certified 331810248323515 317295304443936 [31, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_2_6 : certified 7631635711440845 7297792049364612 [31, 73] := branch (capEnd (by decide))

private lemma row_4_2 : certified 51552605 47154084 [23, 31, 73] := branch (takeCase row_4_2_1 (takeCase row_4_2_2 (takeCase row_4_2_3 (takeCase row_4_2_4 (takeCase row_4_2_5 (takeCase row_4_2_6 (capEnd (by decide))))))))

private lemma row_4_3_1_1 : certified 698383139935 688167444480 [73] := branch (takeCase (fun _ => quick 3920096807747 (by decide)) (takeCase (fun _ => quick 568498862999339 (by decide)) (capEnd (by decide))))

private lemma row_4_3_1_2 : certified 21649877337985 21354696011520 [73] := branch (takeCase (fun _ => quick 281216772039773 (by decide)) (capEnd (by decide)))

private lemma row_4_3_1_3 : certified 671146197477535 662017081589760 [73] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_4_3_1 : certified 22528488385 21505232640 [31, 73] := branch (takeCase row_4_3_1_1 (takeCase row_4_3_1_2 (takeCase row_4_3_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_3_2_1 : certified 16062812218505 15856524866560 [73] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_3_2_2 : certified 497947178773655 492047787265440 [73] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_3_2 : certified 518155232855 495516402080 [31, 73] := branch (takeCase row_4_3_2_1 (takeCase row_4_3_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_3_3_1 : certified 369444681025615 364728745574400 [73] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_3_3 : certified 11917570355665 11397773299200 [31, 73] := branch (takeCase row_4_3_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_3_4 : certified 274104118180295 262149681932960 [31, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_3_5 : certified 6304394718146785 6029443580509440 [31, 73] := branch (capEnd (by decide))

private lemma row_4_3 : certified 979499495 896051360 [23, 31, 73] := branch (takeCase row_4_3_1 (takeCase row_4_3_2 (takeCase row_4_3_3 (takeCase row_4_3_4 (takeCase row_4_3_5 (capEnd (by decide)))))))

private lemma row_4_4_1_1 : certified 13269279658765 13075276495872 [73] := branch (takeCase (fun _ => quick 628026763304465 (by decide)) (capEnd (by decide)))

private lemma row_4_4_1_2 : certified 411347669421715 405742173762528 [73] := branch (takeCase (fun _ => quick 1960276716478991 (by decide)) (capEnd (by decide)))

private lemma row_4_4_1 : certified 428041279315 408602390496 [31, 73] := branch (takeCase row_4_4_1_1 (takeCase row_4_4_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_4_2_1 : certified 305193432151595 301276162592384 [73] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_4_2 : certified 9844949424245 9414880081012 [31, 73] := branch (takeCase row_4_4_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_4_3 : certified 226433836757635 216559266962880 [31, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_4_4 : certified 5207978245425605 4980880165245844 [31, 73] := branch (capEnd (by decide))

private lemma row_4_4 : certified 18610490405 17025099604 [23, 31, 73] := branch (takeCase row_4_4_1 (takeCase row_4_4_2 (takeCase row_4_4_3 (takeCase row_4_4_4 (capEnd (by decide))))))

private lemma row_4_5_1_1 : certified 252116313516535 248430348472320 [73] := branch (takeCase (fun _ => quick 1296466854806987 (by decide)) (capEnd (by decide)))

private lemma row_4_5_1 : certified 8132784306985 7763448389760 [31, 73] := branch (takeCase row_4_5_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_5_2 : certified 187054039060655 178882789980720 [31, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_5_3 : certified 4302242898395065 4114627646572800 [31, 73] := branch (capEnd (by decide))

private lemma row_4_5 : certified 353599317695 323477016240 [23, 31, 73] := branch (takeCase row_4_5_1 (takeCase row_4_5_2 (takeCase row_4_5_3 (capEnd (by decide)))))

private lemma row_4_6_1 : certified 154522901832715 147505522375776 [31, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_6_2 : certified 3554026742152445 3398773078075172 [31, 73] := branch (capEnd (by decide))

private lemma row_4_6 : certified 6718387036205 6146063432324 [23, 31, 73] := branch (takeCase row_4_6_1 (takeCase row_4_6_2 (capEnd (by decide))))

private lemma row_4_7_1 : certified 2935935134821585 2802604928110080 [31, 73] := branch (capEnd (by decide))

private lemma row_4_7 : certified 127649353687895 116775205337920 [23, 31, 73] := branch (takeCase row_4_7_1 (capEnd (by decide)))

private lemma row_4_8_1 : certified 55782767561610115 53249493637061856 [31, 73] := branch (capEnd (by decide))

private lemma row_4_8 : certified 2425337720070005 2218728901544244 [23, 31, 73] := branch (takeCase row_4_8_1 (capEnd (by decide)))

private lemma row_4_9 : certified 46081416681330095 42155849129464400 [23, 31, 73] := branch (capEnd (by decide))

private lemma row_4 : certified 142805 123764 [19, 23, 31, 73] := branch (takeCase row_4_1 (takeCase row_4_2 (takeCase row_4_3 (takeCase row_4_4 (takeCase row_4_5 (takeCase row_4_6 (takeCase row_4_7 (takeCase row_4_8 (takeCase row_4_9 (capEnd (by decide)))))))))))

private lemma row_5_1_1_1 : certified 25149531355 24713256960 [73] := branch (takeCase (fun _ => quick 300397804967 (by decide)) (takeCase (fun _ => quick 20500816408175 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_5_1_1_2 : certified 779635472005 766883255040 [73] := branch (takeCase (fun _ => quick 4928594994041 (by decide)) (takeCase (fun _ => quick 119300002233521 (by decide)) (capEnd (by decide))))

private lemma row_5_1_1_3 : certified 24168699632155 23774153195520 [73] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_5_1_1_4 : certified 749229688596805 736999521350400 [73] := branch (takeCase (fun _ => quick 1083442023129017 (by decide)) (capEnd (by decide)))

private lemma row_5_1_1 : certified 811275205 772289280 [31, 73] := branch (takeCase row_5_1_1_1 (takeCase row_5_1_1_2 (takeCase row_5_1_1_3 (takeCase row_5_1_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_5_1_2_1 : certified 578439221165 569434629120 [73] := branch (takeCase (fun _ => quick 8394973759729 (by decide)) (takeCase (fun _ => quick 173071797690217 (by decide)) (capEnd (by decide))))

private lemma row_5_1_2_2 : certified 17931615856115 17670268334880 [73] := branch (takeCase (fun _ => quick 176240112258223 (by decide)) (capEnd (by decide)))

private lemma row_5_1_2_3 : certified 555880091539565 547796113213440 [73] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_5_1_2 : certified 18659329715 17794832160 [31, 73] := branch (takeCase row_5_1_2_1 (takeCase row_5_1_2_2 (takeCase row_5_1_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_5_1_3_1 : certified 13304102086795 13098026188800 [73] := branch (takeCase (fun _ => quick 103604987972663 (by decide)) (capEnd (by decide)))

private lemma row_5_1_3_2 : certified 412427164690645 406448125171200 [73] := branch (takeCase (fun _ => quick 2509918762183913 (by decide)) (capEnd (by decide)))

private lemma row_5_1_3 : certified 429164583445 409313318400 [31, 73] := branch (takeCase row_5_1_3_1 (takeCase row_5_1_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_1_4_1 : certified 305994347996285 301255632061440 [73] := branch (takeCase (fun _ => quick 4438572977176801 (by decide)) (capEnd (by decide)))

private lemma row_5_1_4 : certified 9870785419235 9414238501920 [31, 73] := branch (takeCase row_5_1_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_1_5 : certified 227028064642405 216527517722880 [31, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_1_6 : certified 5221645486775315 4980132939804960 [31, 73] := branch (capEnd (by decide))

private lemma row_5_1 : certified 35272835 32178720 [23, 31, 73] := branch (takeCase row_5_1_1 (takeCase row_5_1_2 (takeCase row_5_1_3 (takeCase row_5_1_4 (takeCase row_5_1_5 (takeCase row_5_1_6 (capEnd (by decide))))))))

private lemma row_5_2_1_1 : certified 477841095745 470787545088 [73] := branch (takeCase (fun _ => quick 9847914657437 (by decide)) (takeCase (fun _ => quick 416414279109557 (by decide)) (capEnd (by decide))))

private lemma row_5_2_1_2 : certified 14813073968095 14609126008512 [73] := branch (takeCase (fun _ => quick 887640195281603 (by decide)) (capEnd (by decide)))

private lemma row_5_2_1_3 : certified 459205293010945 452897618374656 [73] := branch (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide)))

private lemma row_5_2_1 : certified 15414228895 14712110784 [31, 73] := branch (takeCase row_5_2_1_1 (takeCase row_5_2_1_2 (takeCase row_5_2_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_5_2_2_1 : certified 10990345202135 10847729684736 [73] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_5_2_2_2 : certified 340700701266185 336618611779464 [73] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_2_2 : certified 354527264585 338991552648 [31, 73] := branch (takeCase row_5_2_2_1 (takeCase row_5_2_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_2_3_1 : certified 252777939649105 249517398896640 [73] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_2_3 : certified 8154127085455 7797418715520 [31, 73] := branch (takeCase row_5_2_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_2_4 : certified 187544922965465 179341243461576 [31, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_2_5 : certified 4313533228205695 4124849212620864 [31, 73] := branch (capEnd (by decide))

private lemma row_5_2 : certified 670183865 613004616 [23, 31, 73] := branch (takeCase row_5_2_1 (takeCase row_5_2_2 (takeCase row_5_2_3 (takeCase row_5_2_4 (takeCase row_5_2_5 (capEnd (by decide)))))))

private lemma row_5_3_1_1 : certified 9078980819155 8946199019520 [73] := branch (takeCase (fun _ => quick 8502384202895 (by decide)) (takeCase (fun _ => quick 3419794918694423 (by decide)) (capEnd (by decide))))

private lemma row_5_3_1_2 : certified 281448405393805 277611738324480 [73] := branch (takeCase (fun _ => quick 614510194591121 (by decide)) (capEnd (by decide)))

private lemma row_5_3_1 : certified 292870349005 279568719360 [31, 73] := branch (takeCase row_5_3_1_1 (takeCase row_5_3_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_3_2_1 : certified 208816558840565 206135335741440 [73] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_3_2 : certified 6736018027115 6441729241920 [31, 73] := branch (takeCase row_5_3_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_3_3 : certified 154928414623645 148171421260800 [31, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_3_4 : certified 3563353536343835 3407954337695040 [31, 73] := branch (capEnd (by decide))

private lemma row_5_3 : certified 12733493435 11648696640 [23, 31, 73] := branch (takeCase row_5_3_1 (takeCase row_5_3_2 (takeCase row_5_3_3 (takeCase row_5_3_4 (capEnd (by decide))))))

private lemma row_5_4_1_1 : certified 172500635563945 169979017033728 [73] := branch (takeCase (fun _ => quick 8602754258919701 (by decide)) (capEnd (by decide)))

private lemma row_5_4_1 : certified 5564536631095 5311844282304 [31, 73] := branch (takeCase row_5_4_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_4_2 : certified 127984342515185 122393745338088 [31, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_4_3 : certified 2943639877849255 2815277469621120 [31, 73] := branch (capEnd (by decide))

private lemma row_5_4 : certified 241936375265 221326845096 [23, 31, 73] := branch (takeCase row_5_4_1 (takeCase row_5_4_2 (takeCase row_5_4_3 (capEnd (by decide)))))

private lemma row_5_5_1 : certified 105726195990805 100925079978240 [31, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_5_2 : certified 2431702507788515 2325482051165280 [31, 73] := branch (capEnd (by decide))

private lemma row_5_5_3 : certified 55929157679135845 53490292388467200 [31, 73] := branch (capEnd (by decide))

private lemma row_5_5 : certified 4596791130035 4205211665760 [23, 31, 73] := branch (takeCase row_5_5_1 (takeCase row_5_5_2 (takeCase row_5_5_3 (capEnd (by decide)))))

private lemma row_5_6_1 : certified 2008797723825295 1917576558201024 [31, 73] := branch (capEnd (by decide))

private lemma row_5_6_2 : certified 46202347647981785 44184159861881928 [31, 73] := branch (capEnd (by decide))

private lemma row_5_6 : certified 87339031470665 79899023258376 [23, 31, 73] := branch (takeCase row_5_6_1 (takeCase row_5_6_2 (capEnd (by decide))))

private lemma row_5_7_1 : certified 38167156752680605 36433954644433920 [31, 73] := branch (capEnd (by decide))

private lemma row_5_7 : certified 1659441597942635 1518081443518080 [23, 31, 73] := branch (takeCase row_5_7_1 (capEnd (by decide)))

private lemma row_5_8 : certified 31529390360910065 28843547428452456 [23, 31, 73] := branch (capEnd (by decide))

private lemma row_5 : certified 1856465 1608936 [19, 23, 31, 73] := branch (takeCase row_5_1 (takeCase row_5_2 (takeCase row_5_3 (takeCase row_5_4 (takeCase row_5_5 (takeCase row_5_6 (takeCase row_5_7 (takeCase row_5_8 (capEnd (by decide))))))))))

private lemma row_6_1_1_1 : certified 326943907615 321272401920 [73] := branch (takeCase (fun _ => quick 4110673195907 (by decide)) (takeCase (fun _ => quick 84366990839147 (by decide)) (capEnd (by decide))))

private lemma row_6_1_1_2 : certified 10135261136065 9969484222080 [73] := branch (takeCase (fun _ => quick 132922776975389 (by decide)) (takeCase (fun _ => quick 8233938089167157 (by decide)) (capEnd (by decide))))

private lemma row_6_1_1_3 : certified 314193095218015 309064050647040 [73] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_6_1_1 : certified 10546577665 10039762560 [31, 73] := branch (takeCase row_6_1_1_1 (takeCase row_6_1_1_2 (takeCase row_6_1_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_6_1_2_1 : certified 7519709875145 7402651594240 [73] := branch (takeCase (fun _ => quick 54342458212213 (by decide)) (takeCase (fun _ => quick 2086040949477325 (by decide)) (capEnd (by decide))))

private lemma row_6_1_2_2 : certified 233111006129495 229713532283760 [73] := branch (takeCase (fun _ => quick 2329666023339691 (by decide)) (capEnd (by decide)))

private lemma row_6_1_2 : certified 242571286295 231332862320 [31, 73] := branch (takeCase row_6_1_2_1 (takeCase row_6_1_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_6_1_3_1 : certified 172953327128335 170274373017600 [73] := branch (takeCase (fun _ => quick 1283066256549971 (by decide)) (capEnd (by decide)))

private lemma row_6_1_3 : certified 5579139584785 5321074156800 [31, 73] := branch (takeCase row_6_1_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_1_4 : certified 128320210450055 122385123929840 [31, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_1_5 : certified 2951364840351265 2814858268709760 [31, 73] := branch (capEnd (by decide))

private lemma row_6_1 : certified 458546855 418323440 [23, 31, 73] := branch (takeCase row_6_1_1 (takeCase row_6_1_2 (takeCase row_6_1_3 (takeCase row_6_1_4 (takeCase row_6_1_5 (capEnd (by decide)))))))

private lemma row_6_2_1_1 : certified 6211934244685 6120239256576 [73] := branch (takeCase (fun _ => quick 302648663129297 (by decide)) (takeCase (fun _ => quick 31523545721251913 (by decide)) (capEnd (by decide))))

private lemma row_6_2_1_2 : certified 192569961585235 189918674430624 [73] := branch (takeCase (fun _ => quick 3315185626333967 (by decide)) (capEnd (by decide)))

private lemma row_6_2_1 : certified 200384975635 191257476768 [31, 73] := branch (takeCase row_6_2_1_1 (takeCase row_6_2_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_6_2_2_1 : certified 142874487627755 141020512870272 [73] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_2_2 : certified 4608854439605 4406891027196 [31, 73] := branch (takeCase row_6_2_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_2_3 : certified 106003652110915 101366462687040 [31, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_2_4 : certified 2438083998551045 2331436610863452 [31, 73] := branch (capEnd (by decide))

private lemma row_6_2_5 : certified 56075931966674035 53623050018920928 [31, 73] := branch (capEnd (by decide))

private lemma row_6_2 : certified 8712390245 7969061532 [23, 31, 73] := branch (takeCase row_6_2_1 (takeCase row_6_2_2 (takeCase row_6_2_3 (takeCase row_6_2_4 (takeCase row_6_2_5 (capEnd (by decide)))))))

private lemma row_6_3_1_1 : certified 118026750649015 116300609495040 [73] := branch (takeCase (fun _ => quick 156446661977099 (by decide)) (capEnd (by decide)))

private lemma row_6_3_1 : certified 3807314537065 3634394046720 [31, 73] := branch (takeCase row_6_3_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_3_2 : certified 87568234352495 83742496159840 [31, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_3_3 : certified 2014069390107385 1926228844761600 [31, 73] := branch (capEnd (by decide))

private lemma row_6_3_4 : certified 46323595972469855 44303414862602080 [31, 73] := branch (capEnd (by decide))

private lemma row_6_3 : certified 165535414655 151433085280 [23, 31, 73] := branch (takeCase row_6_3_1 (takeCase row_6_3_2 (takeCase row_6_3_3 (takeCase row_6_3_4 (capEnd (by decide))))))

private lemma row_6_4_1 : certified 72338976204235 69053988875808 [31, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_4_2 : certified 1663796452697405 1591118993680076 [31, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_4_3 : certified 38267318412040315 36598614104178240 [31, 73] := branch (capEnd (by decide))

private lemma row_6_4 : certified 3145172878445 2877249536492 [23, 31, 73] := branch (takeCase row_6_4_1 (takeCase row_6_4_2 (takeCase row_6_4_3 (capEnd (by decide)))))

private lemma row_6_5_1 : certified 1374440547880465 1312026290628480 [31, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_5_2 : certified 31612132601250695 30231272446564560 [31, 73] := branch (capEnd (by decide))

private lemma row_6_5 : certified 59758284690455 54667762109520 [23, 31, 73] := branch (takeCase row_6_5_1 (takeCase row_6_5_2 (capEnd (by decide))))

private lemma row_6_6_1 : certified 26114370409728835 24928500023929248 [31, 73] := branch (capEnd (by decide))

private lemma row_6_6 : certified 1135407409118645 1038687500997052 [23, 31, 73] := branch (takeCase row_6_6_1 (capEnd (by decide)))

private lemma row_6_7 : certified 21572740773254255 19735062539860160 [23, 31, 73] := branch (capEnd (by decide))

private lemma row_6 : certified 24134045 20916172 [19, 23, 31, 73] := branch (takeCase row_6_1 (takeCase row_6_2 (takeCase row_6_3 (takeCase row_6_4 (takeCase row_6_5 (takeCase row_6_6 (takeCase row_6_7 (capEnd (by decide)))))))))

private lemma row_7_1_1_1 : certified 4250270798995 4176541286400 [73] := branch (takeCase (fun _ => quick 13467368320463 (by decide)) (takeCase (fun _ => quick 600588040219991 (by decide)) (capEnd (by decide))))

private lemma row_7_1_1_2 : certified 131758394768845 129603296793600 [73] := branch (takeCase (fun _ => quick 651213663583313 (by decide)) (capEnd (by decide)))

private lemma row_7_1_1 : certified 137105509645 130516915200 [31, 73] := branch (takeCase row_7_1_1_1 (takeCase row_7_1_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_7_1_2_1 : certified 97756228376885 96234472140800 [73] := branch (takeCase (fun _ => quick 394530228394761 (by decide)) (capEnd (by decide)))

private lemma row_7_1_2 : certified 3153426721835 3007327254400 [31, 73] := branch (takeCase row_7_1_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_7_1_3 : certified 72528814602205 69173965056000 [31, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_1_4 : certified 1668162735850715 1591006634492800 [31, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_1_5 : certified 38367742924566445 36593158031539200 [31, 73] := branch (capEnd (by decide))

private lemma row_7_1 : certified 5961109115 5438204800 [23, 31, 73] := branch (takeCase row_7_1_1 (takeCase row_7_1_2 (takeCase row_7_1_3 (takeCase row_7_1_4 (takeCase row_7_1_5 (capEnd (by decide)))))))

private lemma row_7_2_1_1 : certified 80755145180905 79563111505920 [73] := branch (takeCase (fun _ => quick 796304753044181 (by decide)) (capEnd (by decide)))

private lemma row_7_2_1 : certified 2605004683255 2486347234560 [31, 73] := branch (takeCase row_7_2_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_7_2_2 : certified 59915107714865 57289584196320 [31, 73] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_7_2_3 : certified 1378047477441895 1317764034316800 [31, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_2_4 : certified 31695091981163585 30308676387087840 [31, 73] := branch (capEnd (by decide))

private lemma row_7_2 : certified 113261073185 103597801440 [23, 31, 73] := branch (takeCase row_7_2_1 (takeCase row_7_2_2 (takeCase row_7_2_3 (takeCase row_7_2_4 (capEnd (by decide))))))

private lemma row_7_3_1 : certified 49495088981845 47247123302400 [31, 73] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_7_3_2 : certified 1138387046582435 1088652466092800 [31, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_3_3 : certified 26182902071396005 25040975350272000 [31, 73] := branch (capEnd (by decide))

private lemma row_7_3 : certified 2151960390515 1968630137600 [23, 31, 73] := branch (takeCase row_7_3_1 (takeCase row_7_3_2 (takeCase row_7_3_3 (capEnd (by decide)))))

private lemma row_7_4_1 : certified 940406690655055 897701868591360 [31, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_4_2 : certified 21629353885066265 20684547222125920 [31, 73] := branch (capEnd (by decide))

private lemma row_7_4 : certified 40887247419785 37404244524640 [23, 31, 73] := branch (takeCase row_7_4_1 (takeCase row_7_4_2 (capEnd (by decide))))

private lemma row_7_5_1 : certified 17867727122446045 17056342029081600 [31, 73] := branch (capEnd (by decide))

private lemma row_7_5 : certified 776857700975915 710680917878400 [23, 31, 73] := branch (takeCase row_7_5_1 (capEnd (by decide)))

private lemma row_7_6 : certified 14760296318542385 13502937711599840 [23, 31, 73] := branch (capEnd (by decide))

private lemma row_7 : certified 313742585 271910240 [19, 23, 31, 73] := branch (takeCase row_7_1 (takeCase row_7_2 (takeCase row_7_3 (takeCase row_7_4 (takeCase row_7_5 (takeCase row_7_6 (capEnd (by decide))))))))

private lemma row_8_1_1_1 : certified 55253520386935 54295036784640 [73] := branch (takeCase (fun _ => quick 50490012635723 (by decide)) (capEnd (by decide)))

private lemma row_8_1_1 : certified 1782371625385 1696719899520 [31, 73] := branch (takeCase row_8_1_1_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_8_1_2 : certified 40994547383855 39095254351440 [31, 73] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_8_1_3 : certified 942874589828665 899261546745600 [31, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_1_4 : certified 21686115566059295 20683086271811280 [31, 73] := branch (capEnd (by decide))

private lemma row_8_1 : certified 77494418495 70696662480 [23, 31, 73] := branch (takeCase row_8_1_1 (takeCase row_8_1_2 (takeCase row_8_1_3 (takeCase row_8_1_4 (capEnd (by decide))))))

private lemma row_8_2_1 : certified 33865060882315 32322514085856 [31, 73] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_8_2_2 : certified 778896400293245 744764595394932 [31, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_2_3 : certified 17914617206744635 17130932465503680 [31, 73] := branch (capEnd (by decide))

private lemma row_8_2 : certified 1472393951405 1346771420244 [23, 31, 73] := branch (takeCase row_8_2_1 (takeCase row_8_2_2 (takeCase row_8_2_3 (capEnd (by decide)))))

private lemma row_8_3_1 : certified 643436156763985 614212603626240 [31, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_3_2 : certified 14799031605571655 14152482075221280 [31, 73] := branch (capEnd (by decide))

private lemma row_8_3 : certified 27975485076695 25592191817760 [23, 31, 73] := branch (takeCase row_8_3_1 (takeCase row_8_3_2 (capEnd (by decide))))

private lemma row_8_4_1 : certified 12225286978515715 11670124304893536 [31, 73] := branch (capEnd (by decide))

private lemma row_8_4 : certified 531534216457205 486255179370564 [23, 31, 73] := branch (takeCase row_8_4_1 (capEnd (by decide)))

private lemma row_8_5 : certified 10099150112686895 9238851942873840 [23, 31, 73] := branch (capEnd (by decide))

private lemma row_8 : certified 4078653605 3534833124 [19, 23, 31, 73] := branch (takeCase row_8_1 (takeCase row_8_2 (takeCase row_8_3 (takeCase row_8_4 (takeCase row_8_5 (capEnd (by decide)))))))

private lemma row_9_1_1_1 : certified 718295765030155 705835478261760 [73] := branch (takeCase (fun _ => quick 7953597542100407 (by decide)) (capEnd (by decide)))

private lemma row_9_1_1 : certified 23170831130005 22057358695680 [31, 73] := branch (takeCase row_9_1_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_9_1_2 : certified 532929115990115 508238306612960 [31, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_9_1_3 : certified 12257369667772645 11690400108710400 [31, 73] := branch (capEnd (by decide))

private lemma row_9_1 : certified 1007427440435 919056612320 [23, 31, 73] := branch (takeCase row_9_1_1 (takeCase row_9_1_2 (takeCase row_9_1_3 (capEnd (by decide)))))

private lemma row_9_2_1 : certified 440245791470095 420192683152704 [31, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_9_2_2 : certified 10125653203812185 9681939740976888 [31, 73] := branch (capEnd (by decide))

private lemma row_9_2 : certified 19141121368265 17508028464696 [23, 31, 73] := branch (takeCase row_9_2_1 (takeCase row_9_2_2 (capEnd (by decide))))

private lemma row_9_3_1 : certified 8364670037931805 7984763847836160 [31, 73] := branch (capEnd (by decide))

private lemma row_9_3 : certified 363681305997035 332698493659840 [23, 31, 73] := branch (takeCase row_9_3_1 (capEnd (by decide)))

private lemma row_9_4 : certified 6909944813943665 6321317332367576 [23, 31, 73] := branch (capEnd (by decide))

private lemma row_9 : certified 53022496865 45952830616 [19, 23, 31, 73] := branch (takeCase row_9_1 (takeCase row_9_2 (takeCase row_9_3 (takeCase row_9_4 (capEnd (by decide))))))

private lemma row_10_1_1 : certified 301220804690065 286745663045760 [31, 73] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_10_1_2 : certified 6928078507871495 6607097986012720 [31, 73] := branch (capEnd (by decide))

private lemma row_10_1 : certified 13096556725655 11947735960240 [23, 31, 73] := branch (takeCase row_10_1_1 (takeCase row_10_1_2 (capEnd (by decide))))

private lemma row_10_2_1 : certified 5723195289111235 5462504881021728 [31, 73] := branch (capEnd (by decide))

private lemma row_10_2 : certified 248834577787445 227604370042572 [23, 31, 73] := branch (takeCase row_10_2_1 (capEnd (by decide)))

private lemma row_10_3 : certified 4727856977961455 4325080417606880 [23, 31, 73] := branch (capEnd (by decide))

private lemma row_10 : certified 689292459245 597386798012 [19, 23, 31, 73] := branch (takeCase row_10_1 (takeCase row_10_2 (takeCase row_10_3 (capEnd (by decide)))))

private lemma row_11_1_1 : certified 3915870460970845 3727693619596800 [31, 73] := branch (capEnd (by decide))

private lemma row_11_1 : certified 170255237433515 155320567483200 [23, 31, 73] := branch (takeCase row_11_1_1 (capEnd (by decide)))

private lemma row_11_2 : certified 3234849511236785 2958856810554960 [23, 31, 73] := branch (capEnd (by decide))

private lemma row_11 : certified 8960801970185 7766028374160 [19, 23, 31, 73] := branch (takeCase row_11_1 (takeCase row_11_2 (capEnd (by decide))))

private lemma row_12_1_1 : certified 50906315992620985 48460017054760320 [31, 73] := branch (capEnd (by decide))

private lemma row_12_1 : certified 2213318086635695 2019167377281680 [23, 31, 73] := branch (takeCase row_12_1_1 (capEnd (by decide)))

private lemma row_12_2 : certified 42053043646078205 38465138537216004 [23, 31, 73] := branch (capEnd (by decide))

private lemma row_12 : certified 116490425612405 100958368864084 [19, 23, 31, 73] := branch (takeCase row_12_1 (takeCase row_12_2 (capEnd (by decide))))

private lemma row_13_1 : certified 28773135126264035 26249175904661920 [23, 31, 73] := branch (capEnd (by decide))

private lemma row_13 : certified 1514375532961265 1312458795233096 [19, 23, 31, 73] := branch (takeCase row_13_1 (capEnd (by decide)))

private lemma row_14 : certified 19686881928496445 17061964338030252 [19, 23, 31, 73] := branch (capEnd (by decide))

private lemma row : certified 5 4 [13, 19, 23, 31, 73] := branch (takeCase row_1 (takeCase row_2 (takeCase row_3 (takeCase row_4 (takeCase row_5 (takeCase row_6 (takeCase row_7 (takeCase row_8 (takeCase row_9 (takeCase row_10 (takeCase row_11 (takeCase row_12 (takeCase row_13 (takeCase row_14 (capEnd (by decide))))))))))))))))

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
    (rel : B*M = A*5) (cop : A.Coprime 5) (d3 : 3 ∣ A)
    (mx : bounded (W*p) M) (smallM : M < W*W) (dp : p ∣ M) (pp : 0 < p) (pw : p ≤ W) (step : K*W+2*L ≤ S)
    (ds : List ℕ) (cert : testChain B K L S 0 0 ds)
    (b : Finset ℕ) (sb : ∀ d ∈ b, d ∣ B) (hb : band b L) (wi : K+2*L ≤ wt b)
    (cap : 2*B+5*L ≤ 5*S)
    (small : ∀ E : ℕ, 0 < E → 6 ∣ E → E < L → 2*A*5+E = sig (A*5) → hits b E)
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
  have he : 2*A*5+E = sig (A*5) := by
    unfold sig; rw [mul_assoc,Nat.sum_divisors_eq_sum_properDivisors_add_self,← rel]
    unfold wt at hE
    omega
  have val := he
  rw [sig_mul cop,show sig 5 = 6 by decide] at val
  have defA := sig_def np (by decide : 1 < 5) (show A*5 ∣ B*M by rw [rel]) defi
  have h6 : 6 ∣ E := by omega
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

private def start : Finset ℕ := {1,3,5,13,15,19,23,39,31}
private lemma initial : band start 31 := by
  intro i lo hi
  change i+31 ≤ 149 at hi
  have u : i ≤ 118 := by omega
  interval_cases i
  · exact ⟨{31},by decide,by decide⟩
  · exact ⟨{1,31},by decide,by decide⟩
  · exact ⟨{1,13,19},by decide,by decide⟩
  · exact ⟨{3,31},by decide,by decide⟩
  · exact ⟨{1,3,31},by decide,by decide⟩
  · exact ⟨{5,31},by decide,by decide⟩
  · exact ⟨{1,5,31},by decide,by decide⟩
  · exact ⟨{15,23},by decide,by decide⟩
  · exact ⟨{39},by decide,by decide⟩
  · exact ⟨{1,39},by decide,by decide⟩
  · exact ⟨{3,15,23},by decide,by decide⟩
  · exact ⟨{3,39},by decide,by decide⟩
  · exact ⟨{1,3,39},by decide,by decide⟩
  · exact ⟨{5,39},by decide,by decide⟩
  · exact ⟨{1,5,39},by decide,by decide⟩
  · exact ⟨{15,31},by decide,by decide⟩
  · exact ⟨{1,15,31},by decide,by decide⟩
  · exact ⟨{1,3,5,39},by decide,by decide⟩
  · exact ⟨{3,15,31},by decide,by decide⟩
  · exact ⟨{19,31},by decide,by decide⟩
  · exact ⟨{1,19,31},by decide,by decide⟩
  · exact ⟨{13,39},by decide,by decide⟩
  · exact ⟨{1,13,39},by decide,by decide⟩
  · exact ⟨{15,39},by decide,by decide⟩
  · exact ⟨{1,15,39},by decide,by decide⟩
  · exact ⟨{1,3,13,39},by decide,by decide⟩
  · exact ⟨{3,15,39},by decide,by decide⟩
  · exact ⟨{19,39},by decide,by decide⟩
  · exact ⟨{1,19,39},by decide,by decide⟩
  · exact ⟨{1,5,15,39},by decide,by decide⟩
  · exact ⟨{3,19,39},by decide,by decide⟩
  · exact ⟨{23,39},by decide,by decide⟩
  · exact ⟨{1,23,39},by decide,by decide⟩
  · exact ⟨{1,5,19,39},by decide,by decide⟩
  · exact ⟨{3,23,39},by decide,by decide⟩
  · exact ⟨{1,3,23,39},by decide,by decide⟩
  · exact ⟨{5,23,39},by decide,by decide⟩
  · exact ⟨{1,5,23,39},by decide,by decide⟩
  · exact ⟨{15,23,31},by decide,by decide⟩
  · exact ⟨{39,31},by decide,by decide⟩
  · exact ⟨{1,39,31},by decide,by decide⟩
  · exact ⟨{1,13,19,39},by decide,by decide⟩
  · exact ⟨{3,39,31},by decide,by decide⟩
  · exact ⟨{1,3,39,31},by decide,by decide⟩
  · exact ⟨{5,39,31},by decide,by decide⟩
  · exact ⟨{1,5,39,31},by decide,by decide⟩
  · exact ⟨{15,23,39},by decide,by decide⟩
  · exact ⟨{1,15,23,39},by decide,by decide⟩
  · exact ⟨{1,3,5,39,31},by decide,by decide⟩
  · exact ⟨{3,15,23,39},by decide,by decide⟩
  · exact ⟨{19,23,39},by decide,by decide⟩
  · exact ⟨{1,19,23,39},by decide,by decide⟩
  · exact ⟨{13,39,31},by decide,by decide⟩
  · exact ⟨{1,13,39,31},by decide,by decide⟩
  · exact ⟨{15,39,31},by decide,by decide⟩
  · exact ⟨{1,15,39,31},by decide,by decide⟩
  · exact ⟨{1,3,13,39,31},by decide,by decide⟩
  · exact ⟨{3,15,39,31},by decide,by decide⟩
  · exact ⟨{19,39,31},by decide,by decide⟩
  · exact ⟨{1,19,39,31},by decide,by decide⟩
  · exact ⟨{1,5,15,39,31},by decide,by decide⟩
  · exact ⟨{3,19,39,31},by decide,by decide⟩
  · exact ⟨{23,39,31},by decide,by decide⟩
  · exact ⟨{1,23,39,31},by decide,by decide⟩
  · exact ⟨{1,5,19,39,31},by decide,by decide⟩
  · exact ⟨{3,23,39,31},by decide,by decide⟩
  · exact ⟨{1,3,23,39,31},by decide,by decide⟩
  · exact ⟨{5,23,39,31},by decide,by decide⟩
  · exact ⟨{1,5,23,39,31},by decide,by decide⟩
  · exact ⟨{1,3,15,19,23,39},by decide,by decide⟩
  · exact ⟨{3,5,23,39,31},by decide,by decide⟩
  · exact ⟨{13,19,39,31},by decide,by decide⟩
  · exact ⟨{1,13,19,39,31},by decide,by decide⟩
  · exact ⟨{15,19,39,31},by decide,by decide⟩
  · exact ⟨{1,15,19,39,31},by decide,by decide⟩
  · exact ⟨{13,23,39,31},by decide,by decide⟩
  · exact ⟨{1,13,23,39,31},by decide,by decide⟩
  · exact ⟨{15,23,39,31},by decide,by decide⟩
  · exact ⟨{1,15,23,39,31},by decide,by decide⟩
  · exact ⟨{1,3,13,23,39,31},by decide,by decide⟩
  · exact ⟨{3,15,23,39,31},by decide,by decide⟩
  · exact ⟨{19,23,39,31},by decide,by decide⟩
  · exact ⟨{1,19,23,39,31},by decide,by decide⟩
  · exact ⟨{1,5,15,23,39,31},by decide,by decide⟩
  · exact ⟨{3,19,23,39,31},by decide,by decide⟩
  · exact ⟨{1,3,19,23,39,31},by decide,by decide⟩
  · exact ⟨{5,19,23,39,31},by decide,by decide⟩
  · exact ⟨{1,5,19,23,39,31},by decide,by decide⟩

private def coinsK : List ℕ := [1, 3, 5, 13, 15, 19, 23, 31, 39, 57, 65, 69, 73, 93, 95, 115, 155, 195, 219, 247, 285, 299, 345, 365, 403, 437, 465, 589, 713, 741, 897, 949, 1095, 1209, 1235, 1311, 1387, 1495, 1679, 1767, 2015, 2139, 2185, 2263, 2847, 2945, 3565, 3705, 4161, 4485, 4745, 5037, 5681, 6045, 6555, 6789, 6935, 7657, 8395, 8835, 9269, 10695, 11315, 13547, 14235, 17043, 18031, 20805, 21827, 22971, 25185, 27807, 28405, 29419, 31901, 33945, 38285, 40641, 42997, 46345, 52049, 54093, 65481, 67735, 85215, 88257, 90155, 95703, 109135, 114855, 128991, 139035, 147095, 156147, 159505, 176111, 203205, 214985, 260245, 270465, 327405, 414713, 441285, 478515, 528333, 558961, 644955, 676637, 780735, 880555, 988931, 1244139, 1676883, 2029911, 2073565, 2641665, 2794805, 2966793, 3383185, 4944655, 6220695, 8384415, 10149555, 12856103, 14833965, 38568309, 64280515]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
private lemma certK : testChain 192841545 31 31 189069495 0 0 coinsK := by decide
private lemma smallB {A E : ℕ} (hE : 0 < E) (h6 : 6 ∣ E) (lo : E < 50)
    (he : 2*A*5+E = sig (A*5)) (ho : Odd A) (mult : 12 ∣ sig (A*5))
    (ne : sig (A*5) ≠ 2*(A*5)+30) : E=6 ∨ E=18 ∨ E=42 := by
  obtain ⟨v,hv⟩ := ho
  omega


set_option maxHeartbeats 1300000 in
private lemma boxK (p q : ℕ) (P : p.Prime) (Q : q.Prime)
    (hp : 75 ≤ p) (hq : p+2 ≤ q)
    (d e f g h a b : ℕ) (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h)
    (ha : 0 < a) (hb : 0 < b) :
    let n := 15*13^d*19^e*23^f*31^g*73^h*p^a*q^b
    n < 10^21 → n.Weird → (∀ z ∈ n.properDivisors, z.Deficient) → False := by
  intro n top hw defi
  let N := 5*13^d*19^e*23^f*31^g*73^h
  let D := 4*geomSum 13 d*geomSum 19 e*geomSum 23 f*geomSum 31 g*geomSum 73 h
  let m := p^a*q^b
  have em : n = 3*N*m := by unfold n N m; ring
  rw [em] at top hw defi
  have vl : 192841545 ≤ 3*N := Nat.mul_le_mul_left 3 (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 5 (Nat.le_self_pow hd.ne' 13))
      (Nat.le_self_pow he.ne' 19)) (Nat.le_self_pow hf.ne' 23)) (Nat.le_self_pow hg.ne' 31)) (Nat.le_self_pow hh.ne' 73))
  have pm : p ≤ q^b := (show p≤q by omega).trans (Nat.le_self_pow hb.ne' _)
  have ml : 75^2 ≤ m := by rw [sq]; exact Nat.mul_le_mul (hp.trans (Nat.le_self_pow ha.ne' _)) (hp.trans pm)
  have ah : a ≤ 6 := by
    by_contra! high
    have low : 75^8 ≤ m := by
      rw [show 75^8=75^7*75 by decide]
      exact Nat.mul_le_mul ((Nat.pow_le_pow_right (by decide) high).trans (Nat.pow_le_pow_left hp _)) (hp.trans pm)
    exact (by decide : (10:ℕ)^21 ≤ 192841545*75^8).not_gt (lt_of_le_of_lt (Nat.mul_le_mul vl low) top)
  have cop {x : ℕ} (X : x.Prime) (lo : 75 ≤ x) : (3*N).Coprime x := by
    have sm {i : ℕ} (l : 0 < i) (u : i < 75) : i.Coprime x :=
      (X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd l h; omega)).symm
    exact (sm (i:=3) (by decide) (by decide)).mul_left
      ((((((sm (i:=5) (by decide) (by decide)).mul_left ((sm (i:=13) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=19) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=23) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=31) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=73) (by decide) (by decide)).pow_left _))
  have sv : sig (3*N) = 6*D := by
    have base : sig 15 = 24 := by decide
    rw [show 3*N = 15*13^d*19^e*23^f*31^g*73^h by unfold N;ring]
    unfold D
    rw [sig_mul (show Nat.Coprime (15*13^d*19^e*23^f*31^g) (73^h) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15*13^d*19^e*23^f) (31^g) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15*13^d*19^e) (23^f) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15*13^d) (19^e) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15) (13^d) by apply Nat.Coprime.pow_right; exact (by decide)),
      base,
      sigSum (by norm_num : Nat.Prime 13),
      sigSum (by norm_num : Nat.Prime 19),
      sigSum (by norm_num : Nat.Prime 23),
      sigSum (by norm_num : Nat.Prime 31),
      sigSum (by norm_num : Nat.Prime 73)]
    ring
  have sys : sig (3*N*m) = 6*D*(geomSum p a*geomSum q b) := by
    have cm : (3*N).Coprime m := ((cop P hp).pow_right _).mul_right ((cop Q (by omega)).pow_right _)
    rw [sig_mul cm,sv]
    unfold m
    rw [sig_mul ((((Nat.coprime_primes P Q).mpr (by omega)).pow_left a).pow_right b),sigSum P,sigSum Q]
  have dt : D<N := by
    have lo : 1 < p^a := lt_of_lt_of_le (by omega) (Nat.le_self_pow ha.ne' _)
    have s := sig_def hw.1.pos lo (show 3*N*p^a ∣ 3*N*m from Nat.mul_dvd_mul_left _ (dvd_mul_right _ _)) defi
    rw [sv] at s
    clear * - s; omega
  have df : D*geomSum p a < N*p^a := by
    have lo : 1<q^b := by omega
    have ss := sig_def hw.1.pos lo (show 3*N*p^a*q^b ∣ 3*N*m by rw [mul_assoc]) defi
    rw [sig_mul ((cop P hp).pow_right _),sv,sigSum P] at ss
    nlinarith only [ss]
  have cert : certified N D [] := row d hd (by decide) e he (by decide) f hf (by decide) g hg (by decide) h hh (by decide)
  have lim : 3*N*75^2 < 10^21 := lt_of_le_of_lt (Nat.mul_le_mul_left _ ml) top
  obtain ⟨ctrl,bar⟩ := cert lim dt
  have ab : N*(p^a*q^b) < D*(geomSum p a*geomSum q b) := by
    have huge : 2*(3*N*m) < sig (3*N*m) := by
      have up : 3*N*m < wt (3*N*m).properDivisors := hw.1
      unfold sig; rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
      unfold wt at up; clear * - up; omega
    rw [sys] at huge
    unfold m at huge
    nlinarith only [huge]
  have le := boundQ ctrl hp (by omega : p<q) ha hb dt df top ab 192841545 vl (by decide)
  have mult : 12 ∣ sig (3*N*m) := by
    rw [sys]
    have x : 2 ∣ D := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) _) _) _
    exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul (dvd_refl 6) x) _
  have ne : sig (3*N*m) ≠ 2*(3*N*m)+30 := by
    intro eq
    rw [sys] at eq
    unfold m at eq top
    refine bar a ha ah p (q^b) (geomSum q b) hp P pm df ?_ ?_ ?_ (singlePower hb Q.one_lt)
    · intro u lu
      have t := Nat.mul_le_mul (geomRate lu a) (geomRate (show u+1≤q by omega) b)
      convert t using 1 <;> ring
    · convert top using 1 <;> ring
    · nlinarith only [eq]
  let M := 13^(d-1)*19^(e-1)*23^(f-1)*31^(g-1)*73^(h-1)*m
  have en : 3*N*m = 192841545*M := by
    unfold N M
    conv_lhs => rw [← Nat.sub_add_cancel hd,← Nat.sub_add_cancel he,← Nat.sub_add_cancel hf,← Nat.sub_add_cancel hg,← Nat.sub_add_cancel hh,pow_succ,pow_succ,pow_succ,pow_succ,pow_succ]
    ring
  rw [en] at hw defi top mult ne
  have small : M < 3000000*3000000 := by clear * - top; omega
  have dm : m ≤ M := Nat.le_mul_of_pos_left _ (by positivity)
  have pw : p ≤ 3000000 := by
    have lc : p*p ≤ m := Nat.mul_le_mul (Nat.le_self_pow ha.ne' _) pm
    by_contra! high
    exact small.not_ge ((Nat.mul_le_mul high.le high.le).trans (lc.trans dm))
  have bound : bounded (3000000*p) M := bound_prod
    (bound_prod (bound_prod (bound_prod (bound_prod (bound_pwr (by norm_num : Nat.Prime 13) (by omega) _)
      (bound_pwr (by norm_num : Nat.Prime 19) (by omega) _)) (bound_pwr (by norm_num : Nat.Prime 23) (by omega) _))
      (bound_pwr (by norm_num : Nat.Prime 31) (by omega) _)) (bound_pwr (by norm_num : Nat.Prime 73) (by omega) _))
    (bound_prod (bound_pwr P (by omega) _) (bound_pwr Q le _))
  have dp : p ∣ M := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self _ ha.ne') _) _
  have cp {x : ℕ} (X : x.Prime) (lo : 5 < x) : x.Coprime 5 :=
    X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide : 0 < 5) h; omega)
  have co : (38568309*M).Coprime 5 := Nat.Coprime.mul_left (by decide)
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.pow_left _ (by decide)) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (((cp P (by omega)).pow_left _).mul_left ((cp Q (by omega)).pow_left _)))
  have rel : 192841545*M = 38568309*M*5 := by ring
  rw [rel] at ne mult
  refine concludeBand rel co (dvd_mul_of_dvd_left (by decide) _) bound small dp P.pos pw (by decide)
    coinsK certK start (by decide) initial (by decide) (by decide) ?_ hw defi
  intro E pos h6 lo hE
  have oddN : Odd (38568309*M) := (show Odd 38568309 by decide).mul
    (((((((show Odd 13 by decide).pow).mul (show Odd 19 by decide).pow).mul (show Odd 23 by decide).pow).mul
      (show Odd 31 by decide).pow).mul (show Odd 73 by decide).pow).mul
      ((P.odd_of_ne_two (by omega)).pow.mul (Q.odd_of_ne_two (by omega)).pow))
  have tight : E < 50 := by omega
  rcases smallB pos h6 tight hE oddN mult ne with rfl|rfl|rfl
  · exact ⟨{1,5},by decide,by decide⟩
  · exact ⟨{5,13},by decide,by decide⟩
  · exact ⟨{3,39},by decide,by decide⟩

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
  closes [(3, 1, true), (5, 1, true), (13, 1, false), (19, 1, false), (23, 1, false), (31, 1, false), (73, 1, false)] 75 2 (10 ^ 21) := by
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
  have eq1 : 1 = e1 := g1 rfl
  subst e0 e1
  intro n top hw hd
  have en : n = 15*13^e2*19^e3*23^e4*31^e5*73^e6*p^a*q^b := by simp [n]; ring
  rw [en] at top hw hd
  exact boxK p q P Q hp hq e2 e3 e4 e5 e6 a b he2 he3 he4 he5 he6 ha hb top hw hd

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1.H1 := caseK
