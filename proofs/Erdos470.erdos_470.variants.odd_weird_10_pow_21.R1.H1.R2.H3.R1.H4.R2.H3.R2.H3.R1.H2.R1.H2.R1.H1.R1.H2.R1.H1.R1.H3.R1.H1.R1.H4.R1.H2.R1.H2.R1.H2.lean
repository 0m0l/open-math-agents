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

private def limit (N D : ℕ) := max 81 (D/(N-D)+1)
private def withinRange (N D : ℕ) : Prop :=
  10^21 ≤ 3*N*81*(3000000*81) ∨ N≤D ∨
  let u := limit N D
  D*(u+1)*(3000000*81+1) ≤ N*u*(3000000*81) ∧
  (N*u^2 ≤ D*(1+u+u^2) ∨ D*(1+u+u^2)*(3000000*81+1) ≤ N*u^2*(3000000*81))

private instance (N D : ℕ) : Decidable (withinRange N D) := by unfold withinRange; infer_instance

set_option maxRecDepth 4500 in
private lemma boundQ {N D p q a b : ℕ} (ok : withinRange N D) (lo : 81 ≤ p) (pl : p<q)
    (aa : 0<a) (bb : 0<b) (dt : D<N) (defic : D*geomSum p a < N*p^a)
    (top : 3*N*(p^a*q^b)<10^21) (ab : N*(p^a*q^b)<D*(geomSum p a*geomSum q b))
    (B : ℕ) (low : B ≤ 3*N) (sz : 10^21 ≤ B*81^3*(3000000*81)) :
    q ≤ 3000000*p := by
  by_contra! h
  have tq : 3000000*81 ≤ q := by omega
  have pp : 81 ≤ p^a := lo.trans (Nat.le_self_pow aa.ne' p)
  have qq : 3000000*81 ≤ q^b := tq.trans (Nat.le_self_pow bb.ne' q)
  rcases ok with size|opp|checks
  · rw [mul_assoc] at size
    exact top.not_ge (size.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul pp qq)))
  · exact dt.not_ge opp
  have sm : a+b ≤ 3 := by
    by_contra! bad
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero bb.ne'
    have le : 81^3 ≤ p^a*q^k := by
      refine (Nat.pow_le_pow_right (by decide : 0<81) (show 3≤a+k by omega)).trans ?_
      rw [pow_add]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left lo _) (Nat.pow_le_pow_left (by omega) _)
    rw [pow_succ,← mul_assoc (p^a)]
      at top
    rw [← mul_assoc] at top
    exact top.not_ge (sz.trans (Nat.mul_le_mul (Nat.mul_le_mul low le) tq))
  have one : b=1 := by
    by_contra! hb
    have le : 81^3 ≤ p^a*q^(b-1) := by
      have l : 81^2 ≤ q^(b-1) :=
        le_trans (by rw [sq]; omega) (Nat.le_self_pow (by omega) q)
      rw [show 81^3=81*81^2 by decide]; exact Nat.mul_le_mul pp l
    conv_rhs at sz => rw [mul_assoc]
    have eq : q^b = q^(b-1)*q := by rw [← pow_succ,Nat.sub_add_cancel bb]
    rw [eq,← mul_assoc (p^a)] at top
    exact top.not_ge (sz.trans (Nat.mul_le_mul low (Nat.mul_le_mul le tq)))
  subst b
  norm_num [geomSum] at ab
  let u := limit N D
  have ul : 81 ≤ u := le_max_left _ _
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
  have upper : D*geomSum p a*(3000000*81+1) ≤ N*p^a*(3000000*81) := by
    have t : D*(u+1)*(3000000*81+1) ≤ N*u*(3000000*81) := checks.1
    rcases pu.eq_or_lt with eu|lu
    · rw [← eu] at defic ⊢
      rcases show a=1 ∨ a=2 by omega with rfl|rfl
      · simpa [geomSum,add_comm] using t
      · norm_num [geomSum] at defic ⊢
        exact checks.2.resolve_left defic.not_ge
    have rate := geomRate lu a
    have z := Nat.mul_le_mul_left (D*(3000000*81+1)) rate
    have w := Nat.mul_le_mul_right (p^a) t
    apply Nat.le_of_mul_le_mul_left _ (show 0<u by omega)
    nlinarith only [z,w]
  have z := Nat.mul_le_mul defic.le (show q-3000000*81 ≤ q-3000000*81 from le_rfl)
  have e := Nat.sub_add_cancel tq
  nlinarith only [ab,upper,z,congrArg (fun x => D*geomSum p a*x) e,congrArg (fun x => N*p^a*x) e]

private def barrier (N D a : ℕ) := ∀ p m v : ℕ,
    81 ≤ p → p.Prime → p ≤ m → D*geomSum p a < N*p^a →
    (∀ u : ℕ, u+1 ≤ p → u^2*(geomSum p a*v) ≤ (u+1)^2*(p^a*m)) →
    3*(N*p^a)*m < 10^21 → N*p^a*m+5 = D*geomSum p a*v → m < v ∧ v-m ∣ m-1 → False

private lemma block {N D a n : ℕ} (s : safe N D a 81 n)
    (cap : 10^21 ≤ 3*(N*(81+2*n)^a)*(81+2*n) ∨
      D*(81+2*n)^2 ≤ N*(80+2*n)^2) : barrier N D a := by
  intro p m v hp P pm df rt top eq ad
  have le : p < 81+2*n := by
    by_contra! h
    rcases cap with size|ratio
    · exact top.not_ge (size.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left N
        (Nat.pow_le_pow_left h _))) (h.trans pm)))
    · have b := rt (80+2*n) (by omega)
      rw [show 80+2*n+1 = 81+2*n by omega] at b
      have z := Nat.mul_le_mul_left D b
      have w := Nat.mul_le_mul_right (p^a*m) ratio
      have e := congrArg (fun x => (80+2*n)^2*x) eq
      have pos : 0 < (80+2*n)^2 := by positivity
      nlinarith only [z,w,e,pos]
  obtain ⟨k,hk⟩ := P.odd_of_ne_two (by omega)
  have bad := s (k-40) (by omega)
  rw [show 81+2*(k-40)=p by omega] at bad
  exact bad ⟨P,df,m,v,top,eq,ad⟩

private def shield (N D : ℕ) := D<N → withinRange N D ∧ ∀ a : ℕ, 0<a → a≤6 → barrier N D a

private lemma quick {N D : ℕ} (x : ℕ) (h : withinRange N D ∧
    (N≤D ∨ D*81^2≤N*80^2 ∨ (¬ x ∣ 5 ∧ x ∣ N ∧ x ∣ D) ∨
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
  | [] => 3*N*81^2 < 10^21 → shield N D
  | x::xs => ∀ e : ℕ, 1≤e → 0<x → certified (N*x^e) (D*geomSum x e) xs

private def above (N D x k : ℕ) (xs : List ℕ) :=
  ∀ e : ℕ, k≤e → 0<x → certified (N*x^e) (D*geomSum x e) xs

private lemma vacant {N D : ℕ} (xs : List ℕ) (size : 10^21 ≤ 3*N*81^2) : certified N D xs := by
  induction xs generalizing N D with
  | nil => exact fun h => False.elim (size.not_gt h)
  | cons x xs ih =>
    intro e h hx
    apply ih
    exact size.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (pow_pos hx e))))

private lemma capEnd {N D x k : ℕ} {xs : List ℕ} (size : 10^21 ≤ 3*(N*x^k)*81^2) :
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
private lemma z_1_1_1_1_11_81 : safe 69563845 68812800 1 81 48 :=
  scan_sound 69563845 68812800 1 81 [(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(1346957537,37),(3,0),(738749869,34),(65,0),(3,0),(936561667,30),(779983781,29),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(1161419327,22),(3,0),(524185579,20),(7,0),(3,0),(115,0),(324509411,18),(3,0),(11,0),(5,0),(3,0),(1385261821,16),(95,0),(3,0),(5,0),(395,0),(3,0),(7,0),(364539083,13),(3,0),(1285398487,12),(13,0),(3,0),(1919559013,12),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_11_177 : safe 69563845 68812800 1 177 4 :=
  scan_sound 69563845 68812800 1 177 [(3,0),(936277051,11),(65,0),(3,0)] (by decide)
private lemma b_1_1_1_1_11 : barrier 69563845 68812800 1 := block (n:=52) (join z_1_1_1_1_11_81 z_1_1_1_1_11_177) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_12_81 : safe 69563845 68812800 2 81 48 :=
  scan_sound 69563845 68812800 2 81 [(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(117226913921,0),(3,0),(86652440489,0),(77260419281,0),(3,0),(65,0),(20447966489,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(220374713921,0),(3,0),(175619204729,0),(7,0),(3,0),(203483791601,0),(65,0),(3,0),(11,0),(5,0),(3,0),(155,0),(511617329,0),(3,0),(5,0),(25908948281,0),(3,0),(7,0),(95,0),(3,0),(377004596561,0),(13,0),(3,0),(86671390361,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_12_177 : safe 69563845 68812800 2 177 4 :=
  scan_sound 69563845 68812800 2 177 [(3,0),(296505438809,0),(395,0),(3,0)] (by decide)
private lemma b_1_1_1_1_12 : barrier 69563845 68812800 2 := block (n:=52) (join z_1_1_1_1_12_81 z_1_1_1_1_12_177) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_13_81 : safe 69563845 68812800 3 81 48 :=
  scan_sound 69563845 68812800 3 81 [(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(1701470090273,0),(3,0),(4947018040309,0),(65,0),(3,0),(4959861045403,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(7173002451263,0),(3,0),(5962706195539,0),(7,0),(3,0),(115,0),(4542551788091,0),(3,0),(11,0),(5,0),(3,0),(6460284523621,0),(1235,0),(3,0),(5,0),(395,0),(3,0),(7,0),(9880445329907,0),(3,0),(63224067782983,0),(13,0),(3,0),(50361228939037,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_13_177 : safe 69563845 68812800 3 177 4 :=
  scan_sound 69563845 68812800 3 177 [(3,0),(7644937187011,0),(65,0),(3,0)] (by decide)
private lemma b_1_1_1_1_13 : barrier 69563845 68812800 3 := block (n:=52) (join z_1_1_1_1_13_81 z_1_1_1_1_13_177) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_14_81 : safe 69563845 68812800 4 81 48 :=
  scan_sound 69563845 68812800 4 81 [(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(155,0),(3,0),(155,0),(1071250290380129,0),(3,0),(1551139014882449,0),(155,0),(3,0),(1314287497821569,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(3408329126594369,0),(3,0),(307366991934449,0),(7,0),(3,0),(1113956391622049,0),(4205199572312849,0),(3,0),(11,0),(5,0),(3,0),(4401671999094929,0),(6339641855069729,0),(3,0),(5,0),(155,0),(3,0),(7,0),(155,0),(3,0),(3371259176269409,0),(13,0),(3,0),(3163613084362289,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_14_177 : safe 69563845 68812800 4 177 4 :=
  scan_sound 69563845 68812800 4 177 [(3,0),(2052437302460849,0),(7334109278495249,0),(3,0)] (by decide)
private lemma b_1_1_1_1_14 : barrier 69563845 68812800 4 := block (n:=52) (join z_1_1_1_1_14_81 z_1_1_1_1_14_177) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_15_81 : safe 69563845 68812800 5 81 25 :=
  scan_sound 69563845 68812800 5 81 [(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(17940059417347937,0),(3,0),(65,0),(97565,0),(3,0),(1235,0),(52686737110971221,0),(3,0),(1235,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(65,0),(3,0)] (by decide)
private lemma b_1_1_1_1_15 : barrier 69563845 68812800 5 := block (n:=25) z_1_1_1_1_15_81 (by decide)
private lemma b_1_1_1_1_16 : barrier 69563845 68812800 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_1_1_1 : certified 69563845 68812800 [] := by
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
private lemma z_1_1_1_1_21_81 : safe 5495543755 5437071360 1 81 48 :=
  scan_sound 5495543755 5437071360 1 81 [(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(12925599695,0),(3,0),(17775400771,0),(65,0),(3,0),(56474351629,0),(23055127499,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(8913328913,0),(3,0),(73421173669,0),(7,0),(3,0),(115,0),(131905658669,0),(3,0),(11,0),(5,0),(3,0),(5042938099,0),(95,0),(3,0),(5,0),(395,0),(3,0),(7,0),(91723026629,0),(3,0),(93927816697,0),(13,0),(3,0),(110281375243,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_21_177 : safe 5495543755 5437071360 1 177 6 :=
  scan_sound 5495543755 5437071360 1 177 [(3,0),(8389461589,0),(65,0),(3,0),(5,0),(11,0)] (by decide)
private lemma b_1_1_1_1_21 : barrier 5495543755 5437071360 1 := block (n:=54) (join z_1_1_1_1_21_81 z_1_1_1_1_21_177) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_22_81 : safe 5495543755 5437071360 2 81 48 :=
  scan_sound 5495543755 5437071360 2 81 [(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(4848095129135,0),(3,0),(7778094987911,0),(2838745437407,0),(3,0),(65,0),(12679831048727,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(15760949894255,0),(3,0),(18220850664119,0),(7,0),(3,0),(3340246670015,0),(65,0),(3,0),(11,0),(5,0),(3,0),(155,0),(18360581504639,0),(3,0),(5,0),(12985439694839,0),(3,0),(7,0),(95,0),(3,0),(19506847088735,0),(13,0),(3,0),(10900840413335,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_22_177 : safe 5495543755 5437071360 2 177 6 :=
  scan_sound 5495543755 5437071360 2 177 [(3,0),(29808836161751,0),(395,0),(3,0),(5,0),(11,0)] (by decide)
private lemma b_1_1_1_1_22 : barrier 5495543755 5437071360 2 := block (n:=54) (join z_1_1_1_1_22_81 z_1_1_1_1_22_177) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_23_81 : safe 5495543755 5437071360 3 81 48 :=
  scan_sound 5495543755 5437071360 3 81 [(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(165411409557647,0),(3,0),(760226248884859,0),(65,0),(3,0),(1343881404269557,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(1911745836641297,0),(3,0),(1215040292652733,0),(7,0),(3,0),(115,0),(2785150671622229,0),(3,0),(11,0),(5,0),(3,0),(2544694199967499,0),(1235,0),(3,0),(5,0),(395,0),(3,0),(7,0),(4180618466498333,0),(3,0),(2431610099237257,0),(13,0),(3,0),(4935920128430803,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_23_177 : safe 5495543755 5437071360 3 177 6 :=
  scan_sound 5495543755 5437071360 3 177 [(3,0),(2699974171949389,0),(65,0),(3,0),(5,0),(11,0)] (by decide)
private lemma b_1_1_1_1_23 : barrier 5495543755 5437071360 3 := block (n:=54) (join z_1_1_1_1_23_81 z_1_1_1_1_23_177) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_24_81 : safe 5495543755 5437071360 4 81 32 :=
  scan_sound 5495543755 5437071360 4 81 [(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(155,0),(3,0),(155,0),(123187345157946191,0),(3,0),(63063738084836639,0),(155,0),(3,0),(148206591802990895,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(266289973419002735,0),(3,0),(15838761843644351,0),(7,0),(3,0),(90887887124274959,0),(195100869233766047,0),(3,0),(11,0)] (by decide)
private lemma b_1_1_1_1_24 : barrier 5495543755 5437071360 4 := block (n:=32) z_1_1_1_1_24_81 (by decide)
private lemma b_1_1_1_1_25 : barrier 5495543755 5437071360 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_1_1_1_26 : barrier 5495543755 5437071360 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_1_1_2 : certified 5495543755 5437071360 [] := by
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

private lemma row_1_1_1_1 : certified 880555 860160 [79] := branch (takeCase row_1_1_1_1_1 (takeCase row_1_1_1_1_2 (takeCase (fun _ => quick 40065358049 (by decide)) (takeCase (fun _ => quick 2230474880975 (by decide)) (takeCase (fun _ => quick 41036149330049 (by decide)) (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_11_81 : safe 2156479195 2135347200 1 81 48 :=
  scan_sound 2156479195 2135347200 1 81 [(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(65,0),(3,0),(18605172637,0),(11681438651,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(4766458337,0),(3,0),(45437019829,0),(7,0),(3,0),(115,0),(56045729981,0),(3,0),(11,0),(5,0),(3,0),(49217397091,0),(95,0),(3,0),(5,0),(395,0),(3,0),(7,0),(67873721813,0),(3,0),(35764963657,0),(13,0),(3,0),(56875350523,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_11_177 : safe 2156479195 2135347200 1 177 14 :=
  scan_sound 2156479195 2135347200 1 177 [(3,0),(63944530021,0),(65,0),(3,0),(5,0),(11,0),(3,0),(8034781729,0),(78915856223,0),(3,0),(37225340947,0),(14853921641,0),(3,0),(7,0)] (by decide)
private lemma b_1_1_1_2_11 : barrier 2156479195 2135347200 1 := block (n:=62) (join z_1_1_1_2_11_81 z_1_1_1_2_11_177) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_12_81 : safe 2156479195 2135347200 2 81 48 :=
  scan_sound 2156479195 2135347200 2 81 [(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(217556009231,0),(3,0),(65,0),(2901938226119,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(6348004412831,0),(3,0),(1331916760679,0),(7,0),(3,0),(1098811088111,0),(65,0),(3,0),(11,0),(5,0),(3,0),(155,0),(9126812621999,0),(3,0),(5,0),(9782582978471,0),(3,0),(7,0),(95,0),(3,0),(4445720614031,0),(13,0),(3,0),(3960309158471,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_12_177 : safe 2156479195 2135347200 2 177 14 :=
  scan_sound 2156479195 2135347200 2 177 [(3,0),(4870902869639,0),(395,0),(3,0),(5,0),(11,0),(3,0),(2015,0),(4062629232671,0),(3,0),(95,0),(8489951142479,0),(3,0),(7,0)] (by decide)
private lemma b_1_1_1_2_12 : barrier 2156479195 2135347200 2 := block (n:=62) (join z_1_1_1_2_12_81 z_1_1_1_2_12_177) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_13_81 : safe 2156479195 2135347200 3 81 48 :=
  scan_sound 2156479195 2135347200 3 81 [(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(65,0),(3,0),(131678121003013,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(687598646133473,0),(3,0),(346916130559309,0),(7,0),(3,0),(115,0),(185239849321061,0),(3,0),(11,0),(5,0),(3,0),(1233876787120891,0),(1235,0),(3,0),(5,0),(395,0),(3,0),(7,0),(1727964837729197,0),(3,0),(1997166452818393,0),(13,0),(3,0),(1511235753826627,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_13_177 : safe 2156479195 2135347200 3 177 14 :=
  scan_sound 2156479195 2135347200 3 177 [(3,0),(1564729663401181,0),(65,0),(3,0),(5,0),(11,0),(3,0),(1873711853988769,0),(1951515260913887,0),(3,0),(2347258504556683,0),(1870306782186041,0),(3,0),(7,0)] (by decide)
private lemma b_1_1_1_2_13 : barrier 2156479195 2135347200 3 := block (n:=62) (join z_1_1_1_2_13_81 z_1_1_1_2_13_177) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_14_81 : safe 2156479195 2135347200 4 81 46 :=
  scan_sound 2156479195 2135347200 4 81 [(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(15759870383452799,0),(3,0),(45894689091032399,0),(155,0),(3,0),(40887686572260959,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(74335069402434719,0),(3,0),(105055845066205679,0),(7,0),(3,0),(131599819935597119,0),(63923491879450319,0),(3,0),(11,0),(5,0),(3,0),(162231859679975759,0),(161567244297562559,0),(3,0),(5,0),(155,0),(3,0),(7,0),(155,0),(3,0),(80267975156300159,0),(13,0),(3,0)] (by decide)
private lemma b_1_1_1_2_14 : barrier 2156479195 2135347200 4 := block (n:=46) z_1_1_1_2_14_81 (by decide)
private lemma b_1_1_1_2_15 : barrier 2156479195 2135347200 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_1_1_2_16 : barrier 2156479195 2135347200 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_1_2_1 : certified 2156479195 2135347200 [] := by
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

private lemma row_1_1_1_2 : certified 27297205 26691840 [79] := branch (takeCase row_1_1_1_2_1 (takeCase (fun _ => quick 9009357233 (by decide)) (takeCase (fun _ => quick 74295125759 (by decide)) (takeCase (fun _ => quick 116524501646417 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_1_3 : certified 846213355 827473920 [79] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_1_4 : certified 26232614005 25651718400 [79] := branch (takeCase (fun _ => quick 323593972319 (by decide)) (takeCase (fun _ => quick 22530655932401 (by decide)) (takeCase (fun _ => quick 2295140983085759 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_1_5 : certified 813211034155 795203297280 [79] := branch (takeCase (fun _ => quick 95 (by decide)) (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide))))

private lemma row_1_1_1_6 : certified 25209542058805 24651302242560 [79] := branch (takeCase (fun _ => quick 226566048245279 (by decide)) (capEnd (by decide)))

private lemma row_1_1_1 : certified 28405 26880 [31, 79] := branch (takeCase row_1_1_1_1 (takeCase row_1_1_1_2 (takeCase row_1_1_1_3 (takeCase row_1_1_1_4 (takeCase row_1_1_1_5 (takeCase row_1_1_1_6 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))))

private lemma row_1_1_2_1 : certified 20252765 19819520 [79] := branch (takeCase (fun _ => quick 395 (by decide)) (takeCase (fun _ => quick 395 (by decide)) (takeCase (fun _ => quick 395 (by decide)) (takeCase (fun _ => quick 395 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_2_2 : certified 627835715 615024480 [79] := branch (takeCase (fun _ => quick 395 (by decide)) (takeCase (fun _ => quick 395 (by decide)) (takeCase (fun _ => quick 395 (by decide)) (takeCase (fun _ => quick 395 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_2_3 : certified 19462907165 19066378240 [79] := branch (takeCase (fun _ => quick 5135 (by decide)) (takeCase (fun _ => quick 5135 (by decide)) (takeCase (fun _ => quick 5135 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_2_4 : certified 603350122115 591058344800 [79] := branch (takeCase (fun _ => quick 395 (by decide)) (takeCase (fun _ => quick 395 (by decide)) (capEnd (by decide))))

private lemma row_1_1_2_5 : certified 18703853785565 18322809308160 [79] := branch (takeCase (fun _ => quick 7505 (by decide)) (capEnd (by decide)))

private lemma row_1_1_2_6 : certified 579819467352515 568007089172320 [79] := branch (takeCase (fun _ => quick 395 (by decide)) (capEnd (by decide)))

private lemma row_1_1_2 : certified 653315 619360 [31, 79] := branch (takeCase row_1_1_2_1 (takeCase row_1_1_2_2 (takeCase row_1_1_2_3 (takeCase row_1_1_2_4 (takeCase row_1_1_2_5 (takeCase row_1_1_2_6 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_11_81 : safe 36799274005 36470784000 1 81 48 :=
  scan_sound 36799274005 36470784000 1 81 [(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(256284477263,0),(3,0),(72062899771,0),(7,0),(3,0),(115,0),(432308379059,0),(3,0),(11,0),(5,0),(3,0),(223143407149,0),(95,0),(3,0),(5,0),(395,0),(3,0),(7,0),(64896492827,0),(3,0),(849014496103,0),(13,0),(3,0),(485386902037,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_11_177 : safe 36799274005 36470784000 1 177 24 :=
  scan_sound 36799274005 36470784000 1 177 [(3,0),(1239526606219,0),(65,0),(3,0),(5,0),(11,0),(3,0),(126414973711,0),(884906675057,0),(3,0),(238530756733,0),(511625334599,0),(3,0),(7,0),(5,0),(3,0),(11,0),(158819702891,0),(3,0),(5,0),(7,0),(3,0),(13,0),(818980712687,0)] (by decide)
private lemma b_1_1_3_1_11 : barrier 36799274005 36470784000 1 := block (n:=72) (join z_1_1_3_1_11_81 z_1_1_3_1_11_177) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_12_81 : safe 36799274005 36470784000 2 81 48 :=
  scan_sound 36799274005 36470784000 2 81 [(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(110934254014769,0),(3,0),(77264434968041,0),(7,0),(3,0),(89458569212129,0),(65,0),(3,0),(11,0),(5,0),(3,0),(155,0),(41782545421601,0),(3,0),(5,0),(39011540193449,0),(3,0),(7,0),(95,0),(3,0),(119243058227009,0),(13,0),(3,0),(72782047093769,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_12_177 : safe 36799274005 36470784000 2 177 24 :=
  scan_sound 36799274005 36470784000 2 177 [(3,0),(127275535573961,0),(395,0),(3,0),(5,0),(11,0),(3,0),(2015,0),(23576956585649,0),(3,0),(95,0),(206966719446401,0),(3,0),(7,0),(5,0),(3,0),(11,0),(2015,0),(3,0),(5,0),(7,0),(3,0),(13,0),(313238218064369,0)] (by decide)
private lemma b_1_1_3_1_12 : barrier 36799274005 36470784000 2 := block (n:=72) (join z_1_1_3_1_12_81 z_1_1_3_1_12_177) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_13_81 : safe 36799274005 36470784000 3 81 48 :=
  scan_sound 36799274005 36470784000 3 81 [(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(13137825356666447,0),(3,0),(8472566008319011,0),(7,0),(3,0),(115,0),(2770002128976779,0),(3,0),(11,0),(5,0),(3,0),(12554306330499349,0),(1235,0),(3,0),(5,0),(395,0),(3,0),(7,0),(26100380524191683,0),(3,0),(23933469963283927,0),(13,0),(3,0),(10907117187608653,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_13_177 : safe 36799274005 36470784000 3 177 24 :=
  scan_sound 36799274005 36470784000 3 177 [(3,0),(14265857467731859,0),(65,0),(3,0),(5,0),(11,0),(3,0),(46902821542777231,0),(15859064949559793,0),(3,0),(31367115237256837,0),(18080433075214199,0),(3,0),(7,0),(5,0),(3,0),(11,0),(22979054100888371,0),(3,0),(5,0),(7,0),(3,0),(13,0),(41689788670707503,0)] (by decide)
private lemma b_1_1_3_1_13 : barrier 36799274005 36470784000 3 := block (n:=72) (join z_1_1_3_1_13_81 z_1_1_3_1_13_177) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_14_81 : safe 36799274005 36470784000 4 81 9 :=
  scan_sound 36799274005 36470784000 4 81 [(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0)] (by decide)
private lemma b_1_1_3_1_14 : barrier 36799274005 36470784000 4 := block (n:=9) z_1_1_3_1_14_81 (by decide)
private lemma b_1_1_3_1_15 : barrier 36799274005 36470784000 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_1_3_1_16 : barrier 36799274005 36470784000 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_3_1_1 : certified 36799274005 36470784000 [] := by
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

private lemma row_1_1_3_1 : certified 465813595 455884800 [79] := branch (takeCase row_1_1_3_1_1 (takeCase (fun _ => quick 183773001599 (by decide)) (takeCase (fun _ => quick 21157610756561 (by decide)) (takeCase (fun _ => quick 3003964222856159 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_3_2 : certified 14440221445 14146675200 [79] := branch (takeCase (fun _ => quick 206471869871 (by decide)) (takeCase (fun _ => quick 4722302558369 (by decide)) (takeCase (fun _ => quick 1367871430486031 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_3_3 : certified 447646864795 438561177600 [79] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_1_3_4 : certified 13877052808645 13595410752000 [79] := branch (takeCase (fun _ => quick 60835431814511 (by decide)) (capEnd (by decide)))

private lemma row_1_1_3_5 : certified 430188637067995 421457747558400 [79] := branch (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide)))

private lemma row_1_1_3 : certified 15026245 14246400 [31, 79] := branch (takeCase row_1_1_3_1 (takeCase row_1_1_3_2 (takeCase row_1_1_3_3 (takeCase row_1_1_3_4 (takeCase row_1_1_3_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_1_1_4_1 : certified 10713712685 10485386240 [79] := branch (takeCase (fun _ => quick 80613394167 (by decide)) (takeCase (fun _ => quick 5112155127001 (by decide)) (takeCase (fun _ => quick 182311447969367 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_4_2 : certified 332125093235 325374641760 [79] := branch (takeCase (fun _ => quick 1145338413097 (by decide)) (takeCase (fun _ => quick 257193086001511 (by decide)) (capEnd (by decide))))

private lemma row_1_1_4_3 : certified 10295877890285 10086941562880 [79] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_1_4_4 : certified 319172214598835 312695516117600 [79] := branch (takeCase (fun _ => quick 2092382705252457 (by decide)) (capEnd (by decide)))

private lemma row_1_1_4 : certified 345603635 327668320 [31, 79] := branch (takeCase row_1_1_4_1 (takeCase row_1_1_4_2 (takeCase row_1_1_4_3 (takeCase row_1_1_4_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_1_5_1 : certified 246415391755 241163919360 [79] := branch (takeCase (fun _ => quick 5135 (by decide)) (takeCase (fun _ => quick 5135 (by decide)) (capEnd (by decide))))

private lemma row_1_1_5_2 : certified 7638877144405 7483617872640 [79] := branch (takeCase (fun _ => quick 5135 (by decide)) (takeCase (fun _ => quick 5135 (by decide)) (capEnd (by decide))))

private lemma row_1_1_5_3 : certified 236805191476555 231999690424320 [79] := branch (takeCase (fun _ => quick 5135 (by decide)) (capEnd (by decide)))

private lemma row_1_1_5 : certified 7948883605 7536372480 [31, 79] := branch (takeCase row_1_1_5_1 (takeCase row_1_1_5_2 (takeCase row_1_1_5_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_1_6_1 : certified 5667554010365 5546770181120 [79] := branch (takeCase (fun _ => quick 20208381309063 (by decide)) (takeCase (fun _ => quick 2207364805959241 (by decide)) (capEnd (by decide))))

private lemma row_1_1_6_2 : certified 175694174321315 172123212182880 [79] := branch (takeCase (fun _ => quick 2186258262699673 (by decide)) (capEnd (by decide)))

private lemma row_1_1_6 : certified 182824322915 173336568160 [31, 79] := branch (takeCase row_1_1_6_1 (takeCase row_1_1_6_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_1_7_1 : certified 130353742238395 127575714201600 [79] := branch (takeCase (fun _ => quick 788675403327761 (by decide)) (capEnd (by decide)))

private lemma row_1_1_7 : certified 4204959427045 3986741068800 [31, 79] := branch (takeCase row_1_1_7_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_1_8 : certified 96714066822035 91695044583520 [31, 79] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_1_9 : certified 2224423536906805 2108986025422080 [31, 79] := branch (capEnd (by decide))

private lemma row_1_1 : certified 1235 1120 [23, 31, 79] := branch (takeCase row_1_1_1 (takeCase row_1_1_2 (takeCase row_1_1_3 (takeCase row_1_1_4 (takeCase row_1_1_5 (takeCase row_1_1_6 (takeCase row_1_1_7 (takeCase row_1_1_8 (takeCase row_1_1_9 (capEnd (by decide)))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_11_81 : safe 1321713055 1310883840 1 81 48 :=
  scan_sound 1321713055 1310883840 1 81 [(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(635,0),(3,0),(17716100041,0),(7,0),(3,0),(115,0),(25825501169,0),(3,0),(11,0),(5,0),(3,0),(6760426159,0),(95,0),(3,0),(5,0),(395,0),(3,0),(7,0),(41002641257,0),(3,0),(12352258477,0),(13,0),(3,0),(35983500199,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_11_177 : safe 1321713055 1310883840 1 177 34 :=
  scan_sound 1321713055 1310883840 1 177 [(3,0),(14195740729,0),(65,0),(3,0),(5,0),(11,0),(3,0),(48322991077,0),(36194083739,0),(3,0),(32158679071,0),(28842181709,0),(3,0),(7,0),(5,0),(3,0),(11,0),(27206838233,0),(3,0),(5,0),(7,0),(3,0),(13,0),(3127401605,0),(3,0),(95,0),(115,0),(3,0),(65,0),(5,0),(3,0),(37090967509,0),(21740086667,0),(3,0)] (by decide)
private lemma b_1_2_1_1_11 : barrier 1321713055 1310883840 1 := block (n:=82) (join z_1_2_1_1_11_81 z_1_2_1_1_11_177) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_12_81 : safe 1321713055 1310883840 2 81 48 :=
  scan_sound 1321713055 1310883840 2 81 [(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(635,0),(3,0),(1066446178499,0),(7,0),(3,0),(123695039339,0),(65,0),(3,0),(11,0),(5,0),(3,0),(155,0),(1415722041899,0),(3,0),(5,0),(2448718675715,0),(3,0),(7,0),(95,0),(3,0),(7258878935435,0),(13,0),(3,0),(4984815762467,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_12_177 : safe 1321713055 1310883840 2 177 34 :=
  scan_sound 1321713055 1310883840 2 177 [(3,0),(4671761729891,0),(395,0),(3,0),(5,0),(11,0),(3,0),(2015,0),(7151778848603,0),(3,0),(95,0),(7739956209227,0),(3,0),(7,0),(5,0),(3,0),(11,0),(2015,0),(3,0),(5,0),(7,0),(3,0),(13,0),(12270666242843,0),(3,0),(8492373367811,0),(6166929451475,0),(3,0),(7717156940075,0),(5,0),(3,0),(95,0),(493262114363,0),(3,0)] (by decide)
private lemma b_1_2_1_1_12 : barrier 1321713055 1310883840 2 := block (n:=82) (join z_1_2_1_1_12_81 z_1_2_1_1_12_177) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_13_81 : safe 1321713055 1310883840 3 81 48 :=
  scan_sound 1321713055 1310883840 3 81 [(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(635,0),(3,0),(102543153210049,0),(7,0),(3,0),(115,0),(94290852127289,0),(3,0),(11,0),(5,0),(3,0),(496909300078759,0),(1235,0),(3,0),(5,0),(395,0),(3,0),(7,0),(196527495271073,0),(3,0),(168103088771197,0),(13,0),(3,0),(391193345079823,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_13_177 : safe 1321713055 1310883840 3 177 34 :=
  scan_sound 1321713055 1310883840 3 177 [(3,0),(551441623747729,0),(65,0),(3,0),(5,0),(11,0),(3,0),(1239991909260133,0),(1414960199764763,0),(3,0),(526161368926327,0),(863995330966109,0),(3,0),(7,0),(5,0),(3,0),(11,0),(396390323782769,0),(3,0),(5,0),(7,0),(3,0),(13,0),(1641164785697093,0),(3,0),(95,0),(1495,0),(3,0),(65,0),(5,0),(3,0),(65,0),(262256879223275,0),(3,0)] (by decide)
private lemma b_1_2_1_1_13 : barrier 1321713055 1310883840 3 := block (n:=82) (join z_1_2_1_1_13_81 z_1_2_1_1_13_177) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_14_81 : safe 1321713055 1310883840 4 81 48 :=
  scan_sound 1321713055 1310883840 4 81 [(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(635,0),(3,0),(5132238132225131,0),(7,0),(3,0),(65283856809611771,0),(92550773946621131,0),(3,0),(11,0),(5,0),(3,0),(95247190515349835,0),(82614538564061051,0),(3,0),(5,0),(155,0),(3,0),(7,0),(155,0),(3,0),(2671297559643707,0),(13,0),(3,0),(202994877231673643,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_14_177 : safe 1321713055 1310883840 4 177 7 :=
  scan_sound 1321713055 1310883840 4 177 [(3,0),(238584362173765547,0),(105804532959199691,0),(3,0),(5,0),(11,0),(3,0)] (by decide)
private lemma b_1_2_1_1_14 : barrier 1321713055 1310883840 4 := block (n:=55) (join z_1_2_1_1_14_81 z_1_2_1_1_14_177) (by decide)
private lemma b_1_2_1_1_15 : barrier 1321713055 1310883840 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_2_1_1_16 : barrier 1321713055 1310883840 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_2_1_1_1 : certified 1321713055 1310883840 [] := by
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

private lemma row_1_2_1_1 : certified 16730545 16386048 [79] := branch (takeCase row_1_2_1_1_1 (takeCase (fun _ => quick 10487535797 (by decide)) (takeCase (fun _ => quick 647759358395 (by decide)) (takeCase (fun _ => quick 203446489665749 (by decide)) (capEnd (by decide))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_2_11_81 : safe 40973104705 40678364160 1 81 48 :=
  scan_sound 40973104705 40678364160 1 81 [(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(979725016559,0),(3,0),(11,0),(5,0),(3,0),(173024811889,0),(95,0),(3,0),(5,0),(395,0),(3,0),(7,0),(687930849143,0),(3,0),(760897148083,0),(13,0),(3,0),(466453691257,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_2_11_177 : safe 40973104705 40678364160 1 177 48 :=
  scan_sound 40973104705 40678364160 1 177 [(3,0),(990772524199,0),(65,0),(3,0),(5,0),(11,0),(3,0),(1008774290299,0),(737388987653,0),(3,0),(854900066305,0),(761190161939,0),(3,0),(7,0),(5,0),(3,0),(11,0),(1214985480455,0),(3,0),(5,0),(7,0),(3,0),(13,0),(684230016731,0),(3,0),(95,0),(115,0),(3,0),(65,0),(5,0),(3,0),(498994049419,0),(412145972501,0),(3,0),(5,0),(13,0),(3,0),(1990123211071,0),(11,0),(3,0),(217315734469,0),(7,0),(3,0),(1593813768403,0),(5,0),(3,0),(1533040408729,0),(1968497981675,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_2_11_273 : safe 40973104705 40678364160 1 273 3 :=
  scan_sound 40973104705 40678364160 1 273 [(3,0),(5,0),(2127517988081,0)] (by decide)
private lemma b_1_2_1_2_11 : barrier 40973104705 40678364160 1 := block (n:=99) (join z_1_2_1_2_11_81 (join z_1_2_1_2_11_177 z_1_2_1_2_11_273)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_2_12_81 : safe 40973104705 40678364160 2 81 48 :=
  scan_sound 40973104705 40678364160 2 81 [(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(155,0),(4194999557237,0),(3,0),(5,0),(35810658270365,0),(3,0),(7,0),(95,0),(3,0),(218879195785493,0),(13,0),(3,0),(131712514551677,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_2_12_177 : safe 40973104705 40678364160 2 177 48 :=
  scan_sound 40973104705 40678364160 2 177 [(3,0),(119430440063549,0),(395,0),(3,0),(5,0),(11,0),(3,0),(2015,0),(123048115963205,0),(3,0),(95,0),(94426730143829,0),(3,0),(7,0),(5,0),(3,0),(11,0),(2015,0),(3,0),(5,0),(7,0),(3,0),(13,0),(377778804240773,0),(3,0),(201107767218077,0),(295577521052621,0),(3,0),(369950450197877,0),(5,0),(3,0),(95,0),(315345216508517,0),(3,0),(5,0),(13,0),(3,0),(18600145285517,0),(11,0),(3,0),(431810639881925,0),(7,0),(3,0),(65,0),(5,0),(3,0),(65,0),(289299721321061,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_2_12_273 : safe 40973104705 40678364160 2 273 3 :=
  scan_sound 40973104705 40678364160 2 273 [(3,0),(5,0),(95,0)] (by decide)
private lemma b_1_2_1_2_12 : barrier 40973104705 40678364160 2 := block (n:=99) (join z_1_2_1_2_12_81 (join z_1_2_1_2_12_177 z_1_2_1_2_12_273)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_2_13_81 : safe 40973104705 40678364160 3 81 48 :=
  scan_sound 40973104705 40678364160 3 81 [(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(1524638380512889,0),(1235,0),(3,0),(5,0),(395,0),(3,0),(7,0),(15061770736743743,0),(3,0),(15012879922523107,0),(13,0),(3,0),(39697796931885073,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_2_13_177 : safe 40973104705 40678364160 3 177 48 :=
  scan_sound 40973104705 40678364160 3 177 [(3,0),(31072653006470479,0),(65,0),(3,0),(5,0),(11,0),(3,0),(50763937821877243,0),(4772645414237573,0),(3,0),(16532359238028457,0),(16121093584948739,0),(3,0),(7,0),(5,0),(3,0),(11,0),(62758325194393967,0),(3,0),(5,0),(7,0),(3,0),(13,0),(34966737589469723,0),(3,0),(95,0),(1495,0),(3,0),(65,0),(5,0),(3,0),(65,0),(106884246359717045,0),(3,0),(5,0),(13,0),(3,0),(29564625929651479,0),(11,0),(3,0),(29953427287220677,0),(7,0),(3,0),(122505181024436803,0),(5,0),(3,0),(74648133759220849,0),(36478265042308427,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_2_13_273 : safe 40973104705 40678364160 3 273 3 :=
  scan_sound 40973104705 40678364160 3 273 [(3,0),(5,0),(58777665216808697,0)] (by decide)
private lemma b_1_2_1_2_13 : barrier 40973104705 40678364160 3 := block (n:=99) (join z_1_2_1_2_13_81 (join z_1_2_1_2_13_177 z_1_2_1_2_13_273)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_2_14_81 : safe 40973104705 40678364160 4 81 8 :=
  scan_sound 40973104705 40678364160 4 81 [(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0)] (by decide)
private lemma b_1_2_1_2_14 : barrier 40973104705 40678364160 4 := block (n:=8) z_1_2_1_2_14_81 (by decide)
private lemma b_1_2_1_2_15 : barrier 40973104705 40678364160 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_2_1_2_16 : barrier 40973104705 40678364160 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_2_1_2_1 : certified 40973104705 40678364160 [] := by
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

private lemma row_1_2_1_2 : certified 518646895 508479552 [79] := branch (takeCase row_1_2_1_2_1 (takeCase (fun _ => quick 2925530931371 (by decide)) (takeCase (fun _ => quick 19274602822373 (by decide)) (takeCase (fun _ => quick 3680472473214731 (by decide)) (capEnd (by decide))))))

private lemma row_1_2_1_3 : certified 16078053745 15763378176 [79] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_1_4 : certified 498419666095 488665235520 [79] := branch (takeCase (fun _ => quick 3382536715781 (by decide)) (takeCase (fun _ => quick 431380816114475 (by decide)) (capEnd (by decide))))

private lemma row_1_2_1_5 : certified 15451009648945 15148622813184 [79] := branch (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide)))

private lemma row_1_2_1_6 : certified 478981299117295 469607307720768 [79] := branch (takeCase (fun _ => quick 2564242516832069 (by decide)) (capEnd (by decide)))

private lemma row_1_2_1 : certified 539695 512064 [31, 79] := branch (takeCase row_1_2_1_1 (takeCase row_1_2_1_2 (takeCase row_1_2_1_3 (takeCase row_1_2_1_4 (takeCase row_1_2_1_5 (takeCase row_1_2_1_6 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))))

private lemma row_1_2_2_1 : certified 384802535 377561856 [79] := branch (takeCase (fun _ => quick 395 (by decide)) (takeCase (fun _ => quick 79 (by decide)) (takeCase (fun _ => quick 395 (by decide)) (takeCase (fun _ => quick 79 (by decide)) (capEnd (by decide))))))

private lemma row_1_2_2_2 : certified 11928878585 11716216344 [79] := branch (takeCase (fun _ => quick 395 (by decide)) (takeCase (fun _ => quick 79 (by decide)) (takeCase (fun _ => quick 395 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_2_3 : certified 369795236135 363214505472 [79] := branch (takeCase (fun _ => quick 5135 (by decide)) (takeCase (fun _ => quick 1027 (by decide)) (capEnd (by decide))))

private lemma row_1_2_2_4 : certified 11463652320185 11259661468440 [79] := branch (takeCase (fun _ => quick 395 (by decide)) (capEnd (by decide)))

private lemma row_1_2_2_5 : certified 355373221925735 349049517320448 [79] := branch (takeCase (fun _ => quick 7505 (by decide)) (capEnd (by decide)))

private lemma row_1_2_2 : certified 12412985 11798808 [31, 79] := branch (takeCase row_1_2_2_1 (takeCase row_1_2_2_2 (takeCase row_1_2_2_3 (takeCase row_1_2_2_4 (takeCase row_1_2_2_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_1_2_3_1 : certified 8850458305 8684605440 [79] := branch (takeCase (fun _ => quick 129632325419 (by decide)) (takeCase (fun _ => quick 4109195452517 (by decide)) (takeCase (fun _ => quick 207197290046219 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_3_2 : certified 274364207455 269494162560 [79] := branch (takeCase (fun _ => quick 2078961942389 (by decide)) (takeCase (fun _ => quick 138898363600379 (by decide)) (capEnd (by decide))))

private lemma row_1_2_3_3 : certified 8505290431105 8354590433280 [79] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_2_3_4 : certified 263664003364255 258992574825600 [79] := branch (takeCase (fun _ => quick 1585993895538869 (by decide)) (capEnd (by decide)))

private lemma row_1_2_3 : certified 285498655 271393920 [31, 79] := branch (takeCase row_1_2_3_1 (takeCase row_1_2_3_2 (takeCase row_1_2_3_3 (takeCase row_1_2_3_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_2_4_1 : certified 203560541015 199746607872 [79] := branch (takeCase (fun _ => quick 1474845823501 (by decide)) (takeCase (fun _ => quick 641422725877987 (by decide)) (capEnd (by decide))))

private lemma row_1_2_4_2 : certified 6310376771465 6198386925528 [79] := branch (takeCase (fun _ => quick 27693150545107 (by decide)) (takeCase (fun _ => quick 5967121798267069 (by decide)) (capEnd (by decide))))

private lemma row_1_2_4_3 : certified 195621679915415 192156236772864 [79] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_2_4 : certified 6566469065 6242081496 [31, 79] := branch (takeCase row_1_2_4_1 (takeCase row_1_2_4_2 (takeCase row_1_2_4_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_2_5_1 : certified 4681892443345 4594172663808 [79] := branch (takeCase (fun _ => quick 5135 (by decide)) (takeCase (fun _ => quick 1027 (by decide)) (capEnd (by decide))))

private lemma row_1_2_5_2 : certified 145138665743695 142562920473792 [79] := branch (takeCase (fun _ => quick 5135 (by decide)) (capEnd (by decide)))

private lemma row_1_2_5 : certified 151028788495 143567895744 [31, 79] := branch (takeCase row_1_2_5_1 (takeCase row_1_2_5_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_2_6_1 : certified 107683526196935 105665971950336 [79] := branch (takeCase (fun _ => quick 1604372116632637 (by decide)) (capEnd (by decide)))

private lemma row_1_2_6 : certified 3473662135385 3302061623448 [31, 79] := branch (takeCase row_1_2_6_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_2_7 : certified 79894229113855 75947417360640 [31, 79] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_2_8 : certified 1837567269618665 1746790599316056 [31, 79] := branch (capEnd (by decide))

private lemma row_1_2_9 : certified 42264047201229295 40176183784290624 [31, 79] := branch (capEnd (by decide))

private lemma row_1_2 : certified 23465 21336 [23, 31, 79] := branch (takeCase row_1_2_1 (takeCase row_1_2_2 (takeCase row_1_2_3 (takeCase row_1_2_4 (takeCase row_1_2_5 (takeCase row_1_2_6 (takeCase row_1_2_7 (takeCase row_1_2_8 (takeCase row_1_2_9 (capEnd (by decide)))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_11_81 : safe 25112548045 24910233600 1 81 48 :=
  scan_sound 25112548045 24910233600 1 81 [(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(251634966887,0),(3,0),(187665737779,0),(7,0),(3,0),(115,0),(474784057451,0),(3,0),(11,0),(5,0),(3,0),(612777055861,0),(95,0),(3,0),(5,0),(395,0),(3,0),(7,0),(551098745363,0),(3,0),(814506782527,0),(13,0),(3,0),(504613963933,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_11_177 : safe 25112548045 24910233600 1 177 36 :=
  scan_sound 25112548045 24910233600 1 177 [(3,0),(74217484291,0),(11765,0),(3,0),(5,0),(11,0),(3,0),(601355488039,0),(263727370073,0),(3,0),(410211121477,0),(513890874911,0),(3,0),(7,0),(5,0),(3,0),(11,0),(664301874659,0),(3,0),(5,0),(7,0),(3,0),(13,0),(913983517703,0),(3,0),(95,0),(115,0),(3,0),(65,0),(5,0),(3,0),(599649996151,0),(507684217769,0),(3,0),(5,0),(13,0)] (by decide)
private lemma b_1_3_1_1_11 : barrier 25112548045 24910233600 1 := block (n:=84) (join z_1_3_1_1_11_81 z_1_3_1_1_11_177) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_12_81 : safe 25112548045 24910233600 2 81 48 :=
  scan_sound 25112548045 24910233600 2 81 [(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(11416203471641,0),(3,0),(10896217967249,0),(7,0),(3,0),(57255852886601,0),(65,0),(3,0),(11,0),(5,0),(3,0),(155,0),(4466242332809,0),(3,0),(5,0),(7481726370641,0),(3,0),(7,0),(95,0),(3,0),(111959134066601,0),(13,0),(3,0),(26109964776881,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_12_177 : safe 25112548045 24910233600 2 177 36 :=
  scan_sound 25112548045 24910233600 2 177 [(3,0),(50903461092209,0),(71495,0),(3,0),(5,0),(11,0),(3,0),(2015,0),(132877921737881,0),(3,0),(95,0),(126779323267049,0),(3,0),(7,0),(5,0),(3,0),(11,0),(2015,0),(3,0),(5,0),(7,0),(3,0),(13,0),(205549584181721,0),(3,0),(151780724380241,0),(136559606425409,0),(3,0),(263177988605321,0),(5,0),(3,0),(95,0),(285940476350009,0),(3,0),(5,0),(13,0)] (by decide)
private lemma b_1_3_1_1_12 : barrier 25112548045 24910233600 2 := block (n:=84) (join z_1_3_1_1_12_81 z_1_3_1_1_12_177) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_13_81 : safe 25112548045 24910233600 3 81 48 :=
  scan_sound 25112548045 24910233600 3 81 [(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(5525858752890983,0),(3,0),(6968313563870299,0),(7,0),(3,0),(115,0),(10142959766640131,0),(3,0),(11,0),(5,0),(3,0),(3523607471349661,0),(1235,0),(3,0),(5,0),(395,0),(3,0),(7,0),(20441518526939387,0),(3,0),(20985227658534703,0),(13,0),(3,0),(18930927242048917,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_13_177 : safe 25112548045 24910233600 3 177 36 :=
  scan_sound 25112548045 24910233600 3 177 [(3,0),(17391146480287051,0),(11765,0),(3,0),(5,0),(11,0),(3,0),(283178502133159,0),(16894167804770777,0),(3,0),(15205454853540493,0),(21728571991503311,0),(3,0),(7,0),(5,0),(3,0),(11,0),(20244611402539499,0),(3,0),(5,0),(7,0),(3,0),(13,0),(34985400633578567,0),(3,0),(95,0),(1495,0),(3,0),(65,0),(5,0),(3,0),(65,0),(43469050388242889,0),(3,0),(5,0),(13,0)] (by decide)
private lemma b_1_3_1_1_13 : barrier 25112548045 24910233600 3 := block (n:=84) (join z_1_3_1_1_13_81 z_1_3_1_1_13_177) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_14_81 : safe 25112548045 24910233600 4 81 13 :=
  scan_sound 25112548045 24910233600 4 81 [(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0)] (by decide)
private lemma b_1_3_1_1_14 : barrier 25112548045 24910233600 4 := block (n:=13) z_1_3_1_1_14_81 (by decide)
private lemma b_1_3_1_1_15 : barrier 25112548045 24910233600 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_3_1_1_16 : barrier 25112548045 24910233600 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_3_1_1_1 : certified 25112548045 24910233600 [] := by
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

private lemma row_1_3_1_1 : certified 317880355 311377920 [79] := branch (takeCase row_1_3_1_1_1 (takeCase (fun _ => quick 221425845527 (by decide)) (takeCase (fun _ => quick 14903951668409 (by decide)) (takeCase (fun _ => quick 1839955200847991 (by decide)) (capEnd (by decide))))))

private lemma row_1_3_1_2 : certified 9854291005 9662446080 [79] := branch (takeCase (fun _ => quick 47540078279 (by decide)) (takeCase (fun _ => quick 6263383470089 (by decide)) (takeCase (fun _ => quick 937870360432679 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_1_3 : certified 305483021155 299545559040 [79] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_3_1_4 : certified 9469973655805 9285922060800 [79] := branch (takeCase (fun _ => quick 107792117279879 (by decide)) (capEnd (by decide)))

private lemma row_1_3_1_5 : certified 293569183329955 287863593615360 [79] := branch (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide)))

private lemma row_1_3_1 : certified 10254205 9730560 [31, 79] := branch (takeCase row_1_3_1_1 (takeCase row_1_3_1_2 (takeCase row_1_3_1_3 (takeCase row_1_3_1_4 (takeCase row_1_3_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_1_3_2_1 : certified 7311248165 7174666240 [79] := branch (takeCase (fun _ => quick 395 (by decide)) (takeCase (fun _ => quick 395 (by decide)) (takeCase (fun _ => quick 395 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_2_2 : certified 226648693115 222638861760 [79] := branch (takeCase (fun _ => quick 395 (by decide)) (takeCase (fun _ => quick 395 (by decide)) (capEnd (by decide))))

private lemma row_1_3_2_3 : certified 7026109486565 6902028922880 [79] := branch (takeCase (fun _ => quick 5135 (by decide)) (takeCase (fun _ => quick 5135 (by decide)) (capEnd (by decide))))

private lemma row_1_3_2_4 : certified 217809394083515 213963120817600 [79] := branch (takeCase (fun _ => quick 395 (by decide)) (capEnd (by decide)))

private lemma row_1_3_2 : certified 235846715 224208320 [31, 79] := branch (takeCase row_1_3_2_1 (takeCase row_1_3_2_2 (takeCase row_1_3_2_3 (takeCase row_1_3_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_3_3_1 : certified 168158707795 165030297600 [79] := branch (takeCase (fun _ => quick 2453225359241 (by decide)) (takeCase (fun _ => quick 146851197791399 (by decide)) (capEnd (by decide))))

private lemma row_1_3_3_2 : certified 5212919941645 5121096422400 [79] := branch (takeCase (fun _ => quick 53796498170711 (by decide)) (takeCase (fun _ => quick 4673493464155769 (by decide)) (capEnd (by decide))))

private lemma row_1_3_3_3 : certified 161600518190995 158759146291200 [79] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_3_3 : certified 5424474445 5157196800 [31, 79] := branch (takeCase row_1_3_3_1 (takeCase row_1_3_3_2 (takeCase row_1_3_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_3_4_1 : certified 3867650279285 3795709818880 [79] := branch (takeCase (fun _ => quick 14377924335967 (by decide)) (takeCase (fun _ => quick 3471152026481137 (by decide)) (capEnd (by decide))))

private lemma row_1_3_4_2 : certified 119897158657835 117785620317120 [79] := branch (takeCase (fun _ => quick 1034121297268417 (by decide)) (capEnd (by decide)))

private lemma row_1_3_4 : certified 124762912235 118615931840 [31, 79] := branch (takeCase row_1_3_4_1 (takeCase row_1_3_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_3_5_1 : certified 88955956423555 87301338808320 [79] := branch (takeCase (fun _ => quick 5135 (by decide)) (capEnd (by decide)))

private lemma row_1_3_5 : certified 2869546981405 2728166837760 [31, 79] := branch (takeCase row_1_3_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_3_6 : certified 65999580572315 62747837673920 [31, 79] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_3_7 : certified 1517990353163245 1443200266905600 [31, 79] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_3_8 : certified 34913778122754635 33193606139234240 [31, 79] := branch (capEnd (by decide))

private lemma row_1_3 : certified 445835 405440 [23, 31, 79] := branch (takeCase row_1_3_1 (takeCase row_1_3_2 (takeCase row_1_3_3 (takeCase row_1_3_4 (takeCase row_1_3_5 (takeCase row_1_3_6 (takeCase row_1_3_7 (takeCase row_1_3_8 (capEnd (by decide))))))))))

private lemma row_1_4_1_1 : certified 6039726745 5916223488 [79] := branch (takeCase (fun _ => quick 20318610083 (by decide)) (takeCase (fun _ => quick 10546337453933 (by decide)) (takeCase (fun _ => quick 222558862641539 (by decide)) (capEnd (by decide)))))

private lemma row_1_4_1_2 : certified 187231529095 183587810112 [79] := branch (takeCase (fun _ => quick 2115323644157 (by decide)) (takeCase (fun _ => quick 131680151165939 (by decide)) (capEnd (by decide))))

private lemma row_1_4_1_3 : certified 5804177401945 5691406995456 [79] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide))))

private lemma row_1_4_1_4 : certified 179929499460295 176433801741120 [79] := branch (takeCase (fun _ => quick 329237024757821 (by decide)) (capEnd (by decide)))

private lemma row_1_4_1 : certified 194829895 184881984 [31, 79] := branch (takeCase row_1_4_1_1 (takeCase row_1_4_1_2 (takeCase row_1_4_1_3 (takeCase row_1_4_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_4_2_1 : certified 138913715135 136319649536 [79] := branch (takeCase (fun _ => quick 395 (by decide)) (takeCase (fun _ => quick 79 (by decide)) (capEnd (by decide))))

private lemma row_1_4_2_2 : certified 4306325169185 4230169124664 [79] := branch (takeCase (fun _ => quick 395 (by decide)) (takeCase (fun _ => quick 79 (by decide)) (capEnd (by decide))))

private lemma row_1_4_2_3 : certified 133496080244735 131139502853632 [79] := branch (takeCase (fun _ => quick 5135 (by decide)) (capEnd (by decide)))

private lemma row_1_4_2 : certified 4481087585 4259989048 [31, 79] := branch (takeCase row_1_4_2_1 (takeCase row_1_4_2_2 (takeCase row_1_4_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_4_3_1 : certified 3195015448105 3135598448640 [79] := branch (takeCase (fun _ => quick 45225663833459 (by decide)) (takeCase (fun _ => quick 3611781673376669 (by decide)) (capEnd (by decide))))

private lemma row_1_4_3_2 : certified 99045478891255 97301539359360 [79] := branch (takeCase (fun _ => quick 1467856908806189 (by decide)) (capEnd (by decide)))

private lemma row_1_4_3 : certified 103065014455 97987451520 [31, 79] := branch (takeCase row_1_4_3_1 (takeCase row_1_4_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_4_4_1 : certified 73485355306415 72119010828032 [79] := branch (takeCase (fun _ => quick 732819027759877 (by decide)) (capEnd (by decide)))

private lemma row_1_4_4 : certified 2370495332465 2253719088376 [31, 79] := branch (takeCase row_1_4_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_4_5 : certified 54521392646695 51835546736064 [31, 79] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_4_6 : certified 1253992030873985 1192217582632888 [31, 79] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_4_7 : certified 28841816710101655 27421004408259840 [31, 79] := branch (capEnd (by decide))

private lemma row_1_4 : certified 8470865 7703416 [23, 31, 79] := branch (takeCase row_1_4_1 (takeCase row_1_4_2 (takeCase row_1_4_3 (takeCase row_1_4_4 (takeCase row_1_4_5 (takeCase row_1_4_6 (takeCase row_1_4_7 (capEnd (by decide)))))))))

private lemma row_1_5_1_1 : certified 114754808155 112408289280 [79] := branch (takeCase (fun _ => quick 598298625329 (by decide)) (takeCase (fun _ => quick 117267916685951 (by decide)) (capEnd (by decide))))

private lemma row_1_5_1_2 : certified 3557399052805 3488169726720 [79] := branch (takeCase (fun _ => quick 43363573694639 (by decide)) (takeCase (fun _ => quick 2887314017782433 (by decide)) (capEnd (by decide))))

private lemma row_1_5_1_3 : certified 110279370636955 108136774287360 [79] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_5_1 : certified 3701768005 3512759040 [31, 79] := branch (takeCase row_1_5_1_1 (takeCase row_1_5_1_2 (takeCase row_1_5_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_5_2_1 : certified 2639360587565 2590074332160 [79] := branch (takeCase (fun _ => quick 395 (by decide)) (takeCase (fun _ => quick 395 (by decide)) (capEnd (by decide))))

private lemma row_1_5_2_2 : certified 81820178214515 80373244119840 [79] := branch (takeCase (fun _ => quick 395 (by decide)) (capEnd (by decide)))

private lemma row_1_5_2 : certified 85140664115 80939822880 [31, 79] := branch (takeCase row_1_5_2_1 (takeCase row_1_5_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_5_3_1 : certified 60705293513995 59576393318400 [79] := branch (takeCase (fun _ => quick 361421192507681 (by decide)) (capEnd (by decide)))

private lemma row_1_5_3 : certified 1958235274645 1861762291200 [31, 79] := branch (takeCase row_1_5_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_5_4 : certified 45039411316835 42820679062560 [31, 79] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_5_5 : certified 1035906460287205 984875764803840 [31, 79] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_5_6 : certified 23825848586605715 22652142736853280 [31, 79] := branch (capEnd (by decide))

private lemma row_1_5 : certified 160946435 146364960 [23, 31, 79] := branch (takeCase row_1_5_1 (takeCase row_1_5_2 (takeCase row_1_5_3 (takeCase row_1_5_4 (takeCase row_1_5_5 (takeCase row_1_5_6 (capEnd (by decide))))))))

private lemma row_1_6_1_1 : certified 2180341354945 2135757539328 [79] := branch (takeCase (fun _ => quick 14313645618731 (by decide)) (takeCase (fun _ => quick 1605351668173157 (by decide)) (capEnd (by decide))))

private lemma row_1_6_1_2 : certified 67590582003295 66275226142272 [79] := branch (takeCase (fun _ => quick 742327446100085 (by decide)) (capEnd (by decide)))

private lemma row_1_6_1 : certified 70333592095 66742423104 [31, 79] := branch (takeCase row_1_6_1_1 (takeCase row_1_6_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_6_2_1 : certified 50147851163735 49211413302016 [79] := branch (takeCase (fun _ => quick 395 (by decide)) (capEnd (by decide)))

private lemma row_1_6_2 : certified 1617672618185 1537856665688 [31, 79] := branch (takeCase row_1_6_2_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_6_3 : certified 37206470218255 35373484245120 [31, 79] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_6_4 : certified 855748815019865 813592918572056 [31, 79] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_6_5 : certified 19682222745456895 18712639908091584 [31, 79] := branch (capEnd (by decide))

private lemma row_1_6 : certified 3057982265 2780934296 [23, 31, 79] := branch (takeCase row_1_6_1 (takeCase row_1_6_2 (takeCase row_1_6_3 (takeCase row_1_6_4 (takeCase row_1_6_5 (capEnd (by decide)))))))

private lemma row_1_7_1_1 : certified 41426485743955 40579393290240 [79] := branch (takeCase (fun _ => quick 503240960320649 (by decide)) (capEnd (by decide)))

private lemma row_1_7_1 : certified 1336338249805 1268106040320 [31, 79] := branch (takeCase row_1_7_1_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_7_2 : certified 30735779745515 29219276679040 [31, 79] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_7_3 : certified 706922934146845 672096201369600 [31, 79] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_7_4 : certified 16259227485377435 15458265469252480 [31, 79] := branch (capEnd (by decide))

private lemma row_1_7 : certified 58101663035 52837751680 [23, 31, 79] := branch (takeCase row_1_7_1 (takeCase row_1_7_2 (takeCase row_1_7_3 (takeCase row_1_7_4 (capEnd (by decide))))))

private lemma row_1_8_1 : certified 25390426746295 24094014767424 [31, 79] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_8_2 : certified 583979815164785 555166256932728 [31, 79] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_8_3 : certified 13431535748790055 12769827826734720 [31, 79] := branch (capEnd (by decide))

private lemma row_1_8 : certified 1103931597665 1003917281976 [23, 31, 79] := branch (takeCase row_1_8_1 (takeCase row_1_8_2 (takeCase row_1_8_3 (capEnd (by decide)))))

private lemma row_1_9_1 : certified 482418108179605 457786280582400 [31, 79] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_9_2 : certified 11095616488130915 10548158881752800 [31, 79] := branch (capEnd (by decide))

private lemma row_1_9 : certified 20974700355635 19074428357600 [23, 31, 79] := branch (takeCase row_1_9_1 (takeCase row_1_9_2 (capEnd (by decide))))

private lemma row_1_10_1 : certified 9165944055412495 8697939331066944 [31, 79] := branch (capEnd (by decide))

private lemma row_1_10 : certified 398519306757065 362414138794456 [23, 31, 79] := branch (takeCase row_1_10_1 (capEnd (by decide)))

private lemma row_1_11 : certified 7571866828384235 6885868637094720 [23, 31, 79] := branch (capEnd (by decide))

private lemma row_1 : certified 65 56 [19, 23, 31, 79] := branch (takeCase row_1_1 (takeCase row_1_2 (takeCase row_1_3 (takeCase row_1_4 (takeCase row_1_5 (takeCase row_1_6 (takeCase row_1_7 (takeCase row_1_8 (takeCase row_1_9 (takeCase row_1_10 (takeCase row_1_11 (capEnd (by decide)))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_11_81 : safe 904329985 899481600 1 81 48 :=
  scan_sound 904329985 899481600 1 81 [(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_11_177 : safe 904329985 899481600 1 177 48 :=
  scan_sound 904329985 899481600 1 177 [(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(1040470843,0),(4461700421,0),(3,0),(10115005249,0),(23034586067,0),(3,0),(7,0),(5,0),(3,0),(11,0),(24340305863,0),(3,0),(5,0),(7,0),(3,0),(13,0),(13824339611,0),(3,0),(95,0),(115,0),(3,0),(65,0),(5,0),(3,0),(31794748747,0),(43050228053,1),(3,0),(5,0),(13,0),(3,0),(16195464703,0),(11,0),(3,0),(20248269829,0),(7,0),(3,0),(5138804371,0),(5,0),(3,0),(43135453657,0),(4695022763,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_11_273 : safe 904329985 899481600 1 273 48 :=
  scan_sound 904329985 899481600 1 273 [(3,0),(5,0),(46165611569,0),(3,0),(10990123213,0),(25623269471,0),(3,0),(7,0),(17,0),(3,0),(45463233121,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(44727200999,0),(3,0),(65,0),(49259803181,0),(3,0),(43992703849,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(49366969583,0),(3,0),(5,0),(845,0),(3,0),(11,0),(7,0),(3,0),(59537227039,0),(30995100617,0),(3,0),(38338143781,0),(5,0),(3,0),(28262609587,0),(19,0),(3,0),(5,0),(115,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_11_369 : safe 904329985 899481600 1 369 2 :=
  scan_sound 904329985 899481600 1 369 [(3,0),(7,0)] (by decide)
private lemma b_2_1_1_1_11 : barrier 904329985 899481600 1 := block (n:=146) (join (join z_2_1_1_1_11_81 z_2_1_1_1_11_177) (join z_2_1_1_1_11_273 z_2_1_1_1_11_369)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_12_81 : safe 904329985 899481600 2 81 48 :=
  scan_sound 904329985 899481600 2 81 [(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_12_177 : safe 904329985 899481600 2 177 48 :=
  scan_sound 904329985 899481600 2 177 [(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(26195,0),(4879590556037,0),(3,0),(95,0),(1793796870293,0),(3,0),(7,0),(5,0),(3,0),(11,0),(2015,0),(3,0),(5,0),(7,0),(3,0),(13,0),(5444935507397,0),(3,0),(1073304612317,0),(7444340277773,0),(3,0),(1001655736757,0),(5,0),(3,0),(95,0),(1788654100133,0),(3,0),(5,0),(13,0),(3,0),(8859918147533,0),(11,0),(3,0),(6997613743877,0),(7,0),(3,0),(65,0),(5,0),(3,0),(65,0),(4538956149413,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_12_273 : safe 904329985 899481600 2 273 48 :=
  scan_sound 904329985 899481600 2 273 [(3,0),(5,0),(95,0),(3,0),(2459842799573,0),(7734924158477,0),(3,0),(7,0),(17,0),(3,0),(5787378642317,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(13470410034557,0),(3,0),(95,0),(7985573403797,0),(3,0),(9117724652957,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(1443433406573,0),(3,0),(5,0),(7247546680037,0),(3,0),(11,0),(7,0),(3,0),(65,0),(95,0),(3,0),(95,0),(5,0),(3,0),(21924121917653,0),(19,0),(3,0),(5,0),(65,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_12_369 : safe 904329985 899481600 2 369 2 :=
  scan_sound 904329985 899481600 2 369 [(3,0),(7,0)] (by decide)
private lemma b_2_1_1_1_12 : barrier 904329985 899481600 2 := block (n:=146) (join (join z_2_1_1_1_12_81 z_2_1_1_1_12_177) (join z_2_1_1_1_12_273 z_2_1_1_1_12_369)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_13_81 : safe 904329985 899481600 3 81 48 :=
  scan_sound 904329985 899481600 3 81 [(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_13_177 : safe 904329985 899481600 3 177 48 :=
  scan_sound 904329985 899481600 3 177 [(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(618784054623163,0),(1099970510499269,0),(3,0),(311578119596521,0),(252789340028867,0),(3,0),(7,0),(5,0),(3,0),(11,0),(1607335466113583,0),(3,0),(5,0),(7,0),(3,0),(13,0),(170516571111899,0),(3,0),(95,0),(1495,0),(3,0),(65,0),(5,0),(3,0),(845,0),(521366796515573,0),(3,0),(5,0),(13,0),(3,0),(2432237903960023,0),(11,0),(3,0),(2335727077362181,0),(7,0),(3,0),(2337372529755139,0),(5,0),(3,0),(2276380878857137,0),(2844596305013003,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_13_273 : safe 904329985 899481600 3 273 48 :=
  scan_sound 904329985 899481600 3 273 [(3,0),(5,0),(3591589618079801,0),(3,0),(65,0),(1621731750023159,0),(3,0),(7,0),(17,0),(3,0),(1391140137079369,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(65,0),(3,0),(65,0),(694764885795389,0),(3,0),(65,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(5543857704487463,0),(3,0),(5,0),(845,0),(3,0),(11,0),(7,0),(3,0),(3629065388322871,0),(6296740900182017,0),(3,0),(6491854757731429,0),(5,0),(3,0),(65,0),(19,0),(3,0),(5,0),(115,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_13_369 : safe 904329985 899481600 3 369 2 :=
  scan_sound 904329985 899481600 3 369 [(3,0),(7,0)] (by decide)
private lemma b_2_1_1_1_13 : barrier 904329985 899481600 3 := block (n:=146) (join (join z_2_1_1_1_13_81 z_2_1_1_1_13_177) (join z_2_1_1_1_13_273 z_2_1_1_1_13_369)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_14_81 : safe 904329985 899481600 4 81 48 :=
  scan_sound 904329985 899481600 4 81 [(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_14_177 : safe 904329985 899481600 4 177 15 :=
  scan_sound 904329985 899481600 4 177 [(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(239574837205813253,0),(142315788418165253,0),(3,0),(24815260573437653,0),(18959243843159333,0),(3,0),(7,0),(5,0)] (by decide)
private lemma b_2_1_1_1_14 : barrier 904329985 899481600 4 := block (n:=63) (join z_2_1_1_1_14_81 z_2_1_1_1_14_177) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_15_81 : safe 904329985 899481600 5 81 2 :=
  scan_sound 904329985 899481600 5 81 [(3,0),(0,0)] (by decide)
private lemma b_2_1_1_1_15 : barrier 904329985 899481600 5 := block (n:=2) z_2_1_1_1_15_81 (by decide)
private lemma b_2_1_1_1_16 : barrier 904329985 899481600 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_1_1_1_1 : certified 904329985 899481600 [] := by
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

private lemma row_2_1_1_1 : certified 11447215 11243520 [79] := branch (takeCase row_2_1_1_1_1 (takeCase (fun _ => quick 2144532587 (by decide)) (takeCase (fun _ => quick 875357238053 (by decide)) (takeCase (fun _ => quick 61921869956171 (by decide)) (takeCase (fun _ => quick 1157916974154053 (by decide)) (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_81 : safe 28034229535 27912038400 1 81 48 :=
  scan_sound 28034229535 27912038400 1 81 [(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_177 : safe 28034229535 27912038400 1 177 48 :=
  scan_sound 28034229535 27912038400 1 177 [(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(115,0),(3,0),(65,0),(5,0),(3,0),(946569399637,0),(1001857800203,0),(3,0),(5,0),(13,0),(3,0),(1103616202273,0),(11,0),(3,0),(1203748255579,0),(7,0),(3,0),(1095033631501,0),(5,0),(3,0),(648006301447,0),(430721688053,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_273 : safe 28034229535 27912038400 1 273 48 :=
  scan_sound 28034229535 27912038400 1 273 [(3,0),(5,0),(1142066700719,0),(3,0),(739888343443,0),(1412872669121,0),(3,0),(7,0),(17,0),(3,0),(1233493757311,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(520446597689,0),(3,0),(65,0),(1440538342451,0),(3,0),(426896403319,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(1655,0),(3,0),(5,0),(845,0),(3,0),(11,0),(7,0),(3,0),(925707019009,0),(1622505840407,0),(3,0),(1933498372411,0),(5,0),(3,0),(1865450007277,0),(19,0),(3,0),(5,0),(115,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_369 : safe 28034229535 27912038400 1 369 45 :=
  scan_sound 28034229535 27912038400 1 369 [(3,0),(7,0),(1141857397391,0),(3,0),(13,0),(95,0),(3,0),(483636774181,0),(5,0),(3,0),(65,0),(17,0),(3,0),(5,0),(596959618439,0),(3,0),(2115600817963,0),(13,0),(3,0),(11,0),(2265523115027,0),(3,0),(7,0),(5,0),(3,0),(376853022697,0),(977564980223,0),(3,0),(5,0),(7,0),(3,0),(1331871031573,0),(155,0),(3,0),(19,0),(272196928637,0),(3,0),(780145129441,0),(5,0),(3,0),(1013729678107,0),(11,0),(3,0),(5,0),(601233126659,0)] (by decide)
private lemma b_2_1_1_2_11 : barrier 28034229535 27912038400 1 := block (n:=189) (join (join z_2_1_1_2_11_81 z_2_1_1_2_11_177) (join z_2_1_1_2_11_273 z_2_1_1_2_11_369)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_12_81 : safe 28034229535 27912038400 2 81 48 :=
  scan_sound 28034229535 27912038400 2 81 [(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_12_177 : safe 28034229535 27912038400 2 177 48 :=
  scan_sound 28034229535 27912038400 2 177 [(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(105137369336747,0),(5,0),(3,0),(95,0),(163594737903803,0),(3,0),(5,0),(13,0),(3,0),(130444380371603,0),(11,0),(3,0),(339186669945947,0),(7,0),(3,0),(65,0),(5,0),(3,0),(65,0),(6656457911483,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_12_273 : safe 28034229535 27912038400 2 273 48 :=
  scan_sound 28034229535 27912038400 2 273 [(3,0),(5,0),(95,0),(3,0),(406591714019723,0),(156803994737747,0),(3,0),(7,0),(17,0),(3,0),(238668828261587,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(62971963061987,0),(3,0),(95,0),(154482931713227,0),(3,0),(203305255742147,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(1655,0),(3,0),(5,0),(351686949469307,0),(3,0),(11,0),(7,0),(3,0),(65,0),(95,0),(3,0),(95,0),(5,0),(3,0),(8441598183563,0),(19,0),(3,0),(5,0),(65,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_12_369 : safe 28034229535 27912038400 2 369 45 :=
  scan_sound 28034229535 27912038400 2 369 [(3,0),(7,0),(65,0),(3,0),(13,0),(234535720346003,0),(3,0),(359837941762907,0),(5,0),(3,0),(769425359511443,0),(17,0),(3,0),(5,0),(155,0),(3,0),(81594377529083,0),(13,0),(3,0),(11,0),(926770042085003,0),(3,0),(7,0),(5,0),(3,0),(65,0),(661487598468563,0),(3,0),(5,0),(7,0),(3,0),(598077937702523,0),(616161496639547,0),(3,0),(19,0),(4805,0),(3,0),(347340061596947,0),(5,0),(3,0),(804586744427483,0),(11,0),(3,0),(5,0),(585737933360747,0)] (by decide)
private lemma b_2_1_1_2_12 : barrier 28034229535 27912038400 2 := block (n:=189) (join (join z_2_1_1_2_12_81 z_2_1_1_2_12_177) (join z_2_1_1_2_12_273 z_2_1_1_2_12_369)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_13_81 : safe 28034229535 27912038400 3 81 48 :=
  scan_sound 28034229535 27912038400 3 81 [(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_13_177 : safe 28034229535 27912038400 3 177 48 :=
  scan_sound 28034229535 27912038400 3 177 [(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(65,0),(5,0),(3,0),(845,0),(27900181630350443,0),(3,0),(5,0),(13,0),(3,0),(3913497619779913,0),(11,0),(3,0),(34217176441954651,0),(7,0),(3,0),(5002996781805469,0),(5,0),(3,0),(98593215773319727,0),(87317451774691733,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_13_273 : safe 28034229535 27912038400 3 273 29 :=
  scan_sound 28034229535 27912038400 3 273 [(3,0),(5,0),(107213723393916071,0),(3,0),(65,0),(115630366326920489,0),(3,0),(7,0),(17,0),(3,0),(84168914270773399,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(65,0),(3,0),(65,0),(18253618312733219,0),(3,0),(65,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0)] (by decide)
private lemma b_2_1_1_2_13 : barrier 28034229535 27912038400 3 := block (n:=125) (join z_2_1_1_2_13_81 (join z_2_1_1_2_13_177 z_2_1_1_2_13_273)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_14_81 : safe 28034229535 27912038400 4 81 12 :=
  scan_sound 28034229535 27912038400 4 81 [(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0)] (by decide)
private lemma b_2_1_1_2_14 : barrier 28034229535 27912038400 4 := block (n:=12) z_2_1_1_2_14_81 (by decide)
private lemma b_2_1_1_2_15 : barrier 28034229535 27912038400 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_2_1_1_2_16 : barrier 28034229535 27912038400 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_1_1_2_1 : certified 28034229535 27912038400 [] := by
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

private lemma row_2_1_1_2 : certified 354863665 348900480 [79] := branch (takeCase row_2_1_1_2_1 (takeCase (fun _ => quick 238197635765 (by decide)) (takeCase (fun _ => quick 3418483221563 (by decide)) (takeCase (fun _ => quick 1574545247714261 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_1_3 : certified 11000773615 10816266240 [79] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_1_4 : certified 341023982065 335304604800 [79] := branch (takeCase (fun _ => quick 4846287355163 (by decide)) (takeCase (fun _ => quick 387850882893557 (by decide)) (capEnd (by decide))))

private lemma row_2_1_1_5 : certified 10571743444015 10394443100160 [79] := branch (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide)))

private lemma row_2_1_1_6 : certified 327724046764465 322227736456320 [79] := branch (takeCase (fun _ => quick 3363503820195803 (by decide)) (capEnd (by decide)))

private lemma row_2_1_1 : certified 369265 351360 [31, 79] := branch (takeCase row_2_1_1_1 (takeCase row_2_1_1_2 (takeCase row_2_1_1_3 (takeCase row_2_1_1_4 (takeCase row_2_1_1_5 (takeCase row_2_1_1_6 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))))

private lemma row_2_1_2_1 : certified 263285945 259069440 [79] := branch (takeCase (fun _ => quick 395 (by decide)) (takeCase (fun _ => quick 395 (by decide)) (takeCase (fun _ => quick 395 (by decide)) (takeCase (fun _ => quick 395 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_2_2 : certified 8161864295 8039248560 [79] := branch (takeCase (fun _ => quick 395 (by decide)) (takeCase (fun _ => quick 395 (by decide)) (takeCase (fun _ => quick 395 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_2_3 : certified 253017793145 249224801280 [79] := branch (takeCase (fun _ => quick 5135 (by decide)) (takeCase (fun _ => quick 5135 (by decide)) (capEnd (by decide))))

private lemma row_2_1_2_4 : certified 7843551587495 7725976935600 [79] := branch (takeCase (fun _ => quick 395 (by decide)) (takeCase (fun _ => quick 395 (by decide)) (capEnd (by decide))))

private lemma row_2_1_2_5 : certified 243150099212345 239505293099520 [79] := branch (takeCase (fun _ => quick 7505 (by decide)) (capEnd (by decide)))

private lemma row_2_1_2 : certified 8493095 8095920 [31, 79] := branch (takeCase row_2_1_2_1 (takeCase row_2_1_2_2 (takeCase row_2_1_2_3 (takeCase row_2_1_2_4 (takeCase row_2_1_2_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_2_1_3_1 : certified 6055576735 5959065600 [79] := branch (takeCase (fun _ => quick 39519613877 (by decide)) (takeCase (fun _ => quick 6369594820283 (by decide)) (takeCase (fun _ => quick 586514521328597 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_3_2 : certified 187722878785 184917254400 [79] := branch (takeCase (fun _ => quick 1289394135467 (by decide)) (takeCase (fun _ => quick 170459938492133 (by decide)) (capEnd (by decide))))

private lemma row_2_1_3_3 : certified 5819409242335 5732621107200 [79] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_2_1_3_4 : certified 180401686512385 177711440544000 [79] := branch (takeCase (fun _ => quick 2771569836810347 (by decide)) (capEnd (by decide)))

private lemma row_2_1_3 : certified 195341185 186220800 [31, 79] := branch (takeCase row_2_1_3_1 (takeCase row_2_1_3_2 (takeCase row_2_1_3_3 (takeCase row_2_1_3_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_1_4_1 : certified 139278264905 137058977280 [79] := branch (takeCase (fun _ => quick 120503262739 (by decide)) (takeCase (fun _ => quick 90342128561917 (by decide)) (capEnd (by decide))))

private lemma row_2_1_4_2 : certified 4317626212055 4253111388720 [79] := branch (takeCase (fun _ => quick 54951273319309 (by decide)) (takeCase (fun _ => quick 713635495564339 (by decide)) (capEnd (by decide))))

private lemma row_2_1_4_3 : certified 133846412573705 131850736143360 [79] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_2_1_4 : certified 4492847255 4283093040 [31, 79] := branch (takeCase row_2_1_4_1 (takeCase row_2_1_4_2 (takeCase row_2_1_4_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_1_5_1 : certified 3203400092815 3152356945920 [79] := branch (takeCase (fun _ => quick 66755 (by decide)) (takeCase (fun _ => quick 66755 (by decide)) (capEnd (by decide))))

private lemma row_2_1_5_2 : certified 99305402877265 97821576478080 [79] := branch (takeCase (fun _ => quick 66755 (by decide)) (capEnd (by decide)))

private lemma row_2_1_5 : certified 103335486865 98511154560 [31, 79] := branch (takeCase row_2_1_5_1 (takeCase row_2_1_5_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_1_6_1 : certified 73678202134745 72504210224640 [79] := branch (takeCase (fun _ => quick 383854958737891 (by decide)) (capEnd (by decide)))

private lemma row_2_1_6 : certified 2376716197895 2265756569520 [31, 79] := branch (takeCase row_2_1_6_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_1_7 : certified 54664472551585 52112401113600 [31, 79] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_1_8 : certified 1257282868686455 1198585225627440 [31, 79] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_1_9 : certified 28917505979788465 27567460189445760 [31, 79] := branch (capEnd (by decide))

private lemma row_2_1 : certified 16055 14640 [23, 31, 79] := branch (takeCase row_2_1_1 (takeCase row_2_1_2 (takeCase row_2_1_3 (takeCase row_2_1_4 (takeCase row_2_1_5 (takeCase row_2_1_6 (takeCase row_2_1_7 (takeCase row_2_1_8 (takeCase row_2_1_9 (capEnd (by decide)))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_81 : safe 17182269715 17135124480 1 81 48 :=
  scan_sound 17182269715 17135124480 1 81 [(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_177 : safe 17182269715 17135124480 1 177 48 :=
  scan_sound 17182269715 17135124480 1 177 [(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_273 : safe 17182269715 17135124480 1 273 48 :=
  scan_sound 17182269715 17135124480 1 273 [(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(11,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(19,0),(3,0),(5,0),(115,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_369 : safe 17182269715 17135124480 1 369 48 :=
  scan_sound 17182269715 17135124480 1 369 [(3,0),(7,0),(1240302927755,0),(3,0),(13,0),(95,0),(3,0),(272421773305,0),(5,0),(3,0),(65,0),(17,0),(3,0),(5,0),(1039273487459,0),(3,0),(411973818775,0),(13,0),(3,0),(11,0),(772526113823,0),(3,0),(7,0),(5,0),(3,0),(888061690573,0),(227807738555,0),(3,0),(5,0),(7,0),(3,0),(387878115241,0),(155,0),(3,0),(19,0),(282885802673,0),(3,0),(1447067183269,0),(5,0),(3,0),(150724335943,0),(11,0),(3,0),(5,0),(496442541263,0),(3,0),(1487800971427,0),(1108117141193,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_465 : safe 17182269715 17135124480 1 465 48 :=
  scan_sound 17182269715 17135124480 1 465 [(3,0),(65,0),(7,0),(3,0),(11,0),(5,0),(3,0),(202026447193,0),(13,0),(3,0),(5,0),(1351032544097,0),(3,0),(1203252279253,0),(17,0),(3,0),(7,0),(483475025693,0),(3,0),(1404204819697,0),(5,0),(3,0),(727603272403,0),(7,0),(3,0),(5,0),(11,0),(3,0),(1772577750799,0),(1576441381877,0),(3,0),(17,0),(23,0),(3,0),(13,0),(5,0),(3,0),(7,0),(164633486579,0),(3,0),(5,0),(1821783350093,0),(3,0),(19,0),(7,0),(3,0),(155,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_561 : safe 17182269715 17135124480 1 561 48 :=
  scan_sound 17182269715 17135124480 1 561 [(3,0),(1130525692765,0),(5,0),(3,0),(95,0),(65,0),(3,0),(5,0),(1224246826439,0),(3,0),(7,0),(11,0),(3,0),(841340539957,0),(19,0),(3,0),(1841656106071,0),(5,0),(3,0),(1996699789393,0),(481263295199,0),(3,0),(5,0),(95,0),(3,0),(13,0),(1055934661499,0),(3,0),(1298956384879,0),(155,0),(3,0),(7,0),(5,0),(3,0),(17,0),(395,0),(3,0),(5,0),(7,0),(3,0),(1823752061959,0),(115,0),(3,0),(1766318904577,0),(11,0),(3,0),(1942517038435,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_657 : safe 17182269715 17135124480 1 657 36 :=
  scan_sound 17182269715 17135124480 1 657 [(3,0),(646077478333,0),(626909736107,0),(3,0),(5,0),(23,0),(3,0),(11,0),(328177176359,0),(3,0),(1357504371643,0),(7,0),(3,0),(95,0),(5,0),(3,0),(13,0),(1965066566621,0),(3,0),(5,0),(17,0),(3,0),(65,0),(19,0),(3,0),(7,0),(2296143006683,0),(3,0),(23,0),(5,0),(3,0),(1669745266633,0),(7,0),(3,0),(5,0),(65,0)] (by decide)
private lemma b_2_2_1_1_11 : barrier 17182269715 17135124480 1 := block (n:=324) (join (join z_2_2_1_1_11_81 (join z_2_2_1_1_11_177 z_2_2_1_1_11_273)) (join (join z_2_2_1_1_11_369 z_2_2_1_1_11_465) (join z_2_2_1_1_11_561 z_2_2_1_1_11_657))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_81 : safe 17182269715 17135124480 2 81 48 :=
  scan_sound 17182269715 17135124480 2 81 [(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_177 : safe 17182269715 17135124480 2 177 48 :=
  scan_sound 17182269715 17135124480 2 177 [(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_273 : safe 17182269715 17135124480 2 273 48 :=
  scan_sound 17182269715 17135124480 2 273 [(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(11,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(19,0),(3,0),(5,0),(65,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_369 : safe 17182269715 17135124480 2 369 48 :=
  scan_sound 17182269715 17135124480 2 369 [(3,0),(7,0),(65,0),(3,0),(13,0),(360905225072543,0),(3,0),(407024986417799,0),(5,0),(3,0),(503189427174815,0),(17,0),(3,0),(5,0),(155,0),(3,0),(228426440463527,0),(13,0),(3,0),(11,0),(445109781149303,0),(3,0),(7,0),(5,0),(3,0),(65,0),(193268383440095,0),(3,0),(5,0),(7,0),(3,0),(188547436972583,0),(452577298152167,0),(3,0),(19,0),(155,0),(3,0),(91642956589343,0),(5,0),(3,0),(365134054198535,0),(11,0),(3,0),(5,0),(667442163424727,0),(3,0),(641072748284975,0),(95,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_465 : safe 17182269715 17135124480 2 465 48 :=
  scan_sound 17182269715 17135124480 2 465 [(3,0),(95,0),(7,0),(3,0),(11,0),(5,0),(3,0),(170843622646727,0),(13,0),(3,0),(5,0),(35765313052535,0),(3,0),(203347541343551,0),(17,0),(3,0),(7,0),(107171193618095,0),(3,0),(65,0),(5,0),(3,0),(536740843307279,0),(7,0),(3,0),(5,0),(11,0),(3,0),(155,0),(65,0),(3,0),(17,0),(23,0),(3,0),(13,0),(5,0),(3,0),(7,0),(962227641046607,0),(3,0),(5,0),(257432500349903,0),(3,0),(19,0),(7,0),(3,0),(301743566540783,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_561 : safe 17182269715 17135124480 2 561 48 :=
  scan_sound 17182269715 17135124480 2 561 [(3,0),(155,0),(5,0),(3,0),(87801899906999,0),(1023947068275743,0),(3,0),(5,0),(95,0),(3,0),(7,0),(11,0),(3,0),(418086811710335,0),(19,0),(3,0),(339315285185063,0),(5,0),(3,0),(432699536806295,0),(65,0),(3,0),(5,0),(65,0),(3,0),(13,0),(143987726327903,0),(3,0),(1179231785208599,0),(95,0),(3,0),(7,0),(5,0),(3,0),(17,0),(1255054874998103,0),(3,0),(5,0),(7,0),(3,0),(1075055550837383,0),(216158469641231,0),(3,0),(340240637847095,0),(11,0),(3,0),(305045,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_657 : safe 17182269715 17135124480 2 657 36 :=
  scan_sound 17182269715 17135124480 2 657 [(3,0),(65,0),(800338683716159,0),(3,0),(5,0),(23,0),(3,0),(11,0),(1217781807662279,0),(3,0),(322034735806175,0),(7,0),(3,0),(662703845446079,0),(5,0),(3,0),(13,0),(95,0),(3,0),(5,0),(17,0),(3,0),(63906715588751,0),(19,0),(3,0),(7,0),(994129213046303,0),(3,0),(23,0),(5,0),(3,0),(1431594837920231,0),(7,0),(3,0),(5,0),(581560519217303,0)] (by decide)
private lemma b_2_2_1_1_12 : barrier 17182269715 17135124480 2 := block (n:=324) (join (join z_2_2_1_1_12_81 (join z_2_2_1_1_12_177 z_2_2_1_1_12_273)) (join (join z_2_2_1_1_12_369 z_2_2_1_1_12_465) (join z_2_2_1_1_12_561 z_2_2_1_1_12_657))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_13_81 : safe 17182269715 17135124480 3 81 48 :=
  scan_sound 17182269715 17135124480 3 81 [(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_13_177 : safe 17182269715 17135124480 3 177 48 :=
  scan_sound 17182269715 17135124480 3 177 [(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_13_273 : safe 17182269715 17135124480 3 273 48 :=
  scan_sound 17182269715 17135124480 3 273 [(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(11,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(19,0),(3,0),(5,0),(115,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_13_369 : safe 17182269715 17135124480 3 369 3 :=
  scan_sound 17182269715 17135124480 3 369 [(3,0),(7,0),(89400698513588771,0)] (by decide)
private lemma b_2_2_1_1_13 : barrier 17182269715 17135124480 3 := block (n:=147) (join (join z_2_2_1_1_13_81 z_2_2_1_1_13_177) (join z_2_2_1_1_13_273 z_2_2_1_1_13_369)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_14_81 : safe 17182269715 17135124480 4 81 17 :=
  scan_sound 17182269715 17135124480 4 81 [(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0)] (by decide)
private lemma b_2_2_1_1_14 : barrier 17182269715 17135124480 4 := block (n:=17) z_2_2_1_1_14_81 (by decide)
private lemma b_2_2_1_1_15 : barrier 17182269715 17135124480 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_2_2_1_1_16 : barrier 17182269715 17135124480 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_2_1_1_1 : certified 17182269715 17135124480 [] := by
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

private lemma row_2_2_1_1 : certified 217497085 214189056 [79] := branch (takeCase row_2_2_1_1_1 (takeCase (fun _ => quick 1039983427913 (by decide)) (takeCase (fun _ => quick 14463681156839 (by decide)) (takeCase (fun _ => quick 5432084683511273 (by decide)) (capEnd (by decide))))))

private lemma row_2_2_1_2 : certified 6742409635 6646554144 [79] := branch (takeCase (fun _ => quick 51355253657 (by decide)) (takeCase (fun _ => quick 27156366958967 (by decide)) (takeCase (fun _ => quick 117278766009401 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_1_3 : certified 209014698685 206049871872 [79] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide))))

private lemma row_2_2_1_4 : certified 6479455659235 6387552721440 [79] := branch (takeCase (fun _ => quick 88069578991577 (by decide)) (takeCase (fun _ => quick 1818608033830487 (by decide)) (capEnd (by decide))))

private lemma row_2_2_1_5 : certified 200863125436285 198014141058048 [79] := branch (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide)))

private lemma row_2_2_1 : certified 7016035 6693408 [31, 79] := branch (takeCase row_2_2_1_1 (takeCase row_2_2_1_2 (takeCase row_2_2_1_3 (takeCase row_2_2_1_4 (takeCase row_2_2_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_2_2_2_1 : certified 5002432955 4935272832 [79] := branch (takeCase (fun _ => quick 395 (by decide)) (takeCase (fun _ => quick 79 (by decide)) (takeCase (fun _ => quick 395 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_2_2 : certified 155075421605 153147685068 [79] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_2_2_3 : certified 4807338069755 4747732464384 [79] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_2_2_4 : certified 149027480162405 147179860623180 [79] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_2 : certified 161368805 154227276 [31, 79] := branch (takeCase row_2_2_2_1 (takeCase row_2_2_2_2 (takeCase row_2_2_2_3 (takeCase row_2_2_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_2_3_1 : certified 115055957965 113520199680 [79] := branch (takeCase (fun _ => quick 803229304343 (by decide)) (takeCase (fun _ => quick 77652236182457 (by decide)) (capEnd (by decide))))

private lemma row_2_2_3_2 : certified 3566734696915 3522673696320 [79] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_2_3_3 : certified 110568775604365 109206432092160 [79] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_3 : certified 3711482515 3547506240 [31, 79] := branch (takeCase row_2_2_3_1 (takeCase row_2_2_3_2 (takeCase row_2_2_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_2_4_1 : certified 2646287033195 2610973517184 [79] := branch (takeCase (fun _ => quick 11351940143617 (by decide)) (takeCase (fun _ => quick 5946090550919599 (by decide)) (capEnd (by decide))))

private lemma row_2_2_4_2 : certified 82034898029045 81021771955116 [79] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_4 : certified 85364097845 81592922412 [31, 79] := branch (takeCase row_2_2_4_1 (takeCase row_2_2_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_2_5_1 : certified 60864601763485 60052399819776 [79] := branch (takeCase (fun _ => quick 66755 (by decide)) (capEnd (by decide)))

private lemma row_2_2_5 : certified 1963374250435 1876637494368 [31, 79] := branch (takeCase row_2_2_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_2_6 : certified 45157607760005 43162662649356 [31, 79] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_2_7 : certified 1038624978480115 992741241214080 [31, 79] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_2_8 : certified 23888374505042645 22833048548202732 [31, 79] := branch (capEnd (by decide))

private lemma row_2_2 : certified 305045 278892 [23, 31, 79] := branch (takeCase row_2_2_1 (takeCase row_2_2_2 (takeCase row_2_2_3 (takeCase row_2_2_4 (takeCase row_2_2_5 (takeCase row_2_2_6 (takeCase row_2_2_7 (takeCase row_2_2_8 (capEnd (by decide))))))))))

private lemma row_2_3_1_1 : certified 4132444615 4070154240 [79] := branch (takeCase (fun _ => quick 62326197053 (by decide)) (takeCase (fun _ => quick 3724207254707 (by decide)) (takeCase (fun _ => quick 67955759083613 (by decide)) (capEnd (by decide)))))

private lemma row_2_3_1_2 : certified 128105783065 126301973760 [79] := branch (takeCase (fun _ => quick 1478294853923 (by decide)) (takeCase (fun _ => quick 135453757939181 (by decide)) (capEnd (by decide))))

private lemma row_2_3_1_3 : certified 3971279275015 3915488378880 [79] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_2_3_1_4 : certified 123109657525465 121380266937600 [79] := branch (takeCase (fun _ => quick 997701594752483 (by decide)) (capEnd (by decide)))

private lemma row_2_3_1 : certified 133304665 127192320 [31, 79] := branch (takeCase row_2_3_1_1 (takeCase row_2_3_1_2 (takeCase row_2_3_1_3 (takeCase row_2_3_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_3_2_1 : certified 95046226145 93783137280 [79] := branch (takeCase (fun _ => quick 395 (by decide)) (takeCase (fun _ => quick 395 (by decide)) (takeCase (fun _ => quick 395 (by decide)) (capEnd (by decide)))))

private lemma row_2_3_2_2 : certified 2946433010495 2910207978720 [79] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_3_2_3 : certified 91339423325345 90219378063360 [79] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_2 : certified 3066007295 2930723040 [31, 79] := branch (takeCase row_2_3_2_1 (takeCase row_2_3_2_2 (takeCase row_2_3_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_3_3_1 : certified 2186063201335 2157181747200 [79] := branch (takeCase (fun _ => quick 11853268699757 (by decide)) (takeCase (fun _ => quick 2076975403187843 (by decide)) (capEnd (by decide))))

private lemma row_2_3_3_2 : certified 67767959241385 66940046092800 [79] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_3 : certified 70518167785 67411929600 [31, 79] := branch (takeCase row_2_3_3_1 (takeCase row_2_3_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_3_4_1 : certified 50279453630705 49615349775360 [79] := branch (takeCase (fun _ => quick 580723396851739 (by decide)) (capEnd (by decide)))

private lemma row_2_3_4 : certified 1621917859055 1550479680480 [31, 79] := branch (takeCase row_2_3_4_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_3_5 : certified 37304110758265 35661037950720 [31, 79] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_3_6 : certified 857994547440095 820203878166240 [31, 79] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_3_7 : certified 19733874591122185 18864689203123200 [31, 79] := branch (capEnd (by decide))

private lemma row_2_3 : certified 5795855 5299680 [23, 31, 79] := branch (takeCase row_2_3_1 (takeCase row_2_3_2 (takeCase row_2_3_3 (takeCase row_2_3_4 (takeCase row_2_3_5 (takeCase row_2_3_6 (takeCase row_2_3_7 (capEnd (by decide)))))))))

private lemma row_2_4_1_1 : certified 78516447685 77333492736 [79] := branch (takeCase (fun _ => quick 940877222255 (by decide)) (takeCase (fun _ => quick 321557720299745 (by decide)) (takeCase (fun _ => quick 4471333533662159 (by decide)) (capEnd (by decide)))))

private lemma row_2_4_1_2 : certified 2434009878235 2399754946464 [79] := branch (takeCase (fun _ => quick 12993689426609 (by decide)) (takeCase (fun _ => quick 800771329853567 (by decide)) (capEnd (by decide))))

private lemma row_2_4_1_3 : certified 75454306225285 74394820012032 [79] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_2_4_1 : certified 2532788635 2416671648 [31, 79] := branch (takeCase row_2_4_1_1 (takeCase row_2_4_1_2 (takeCase row_2_4_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_4_2_1 : certified 1805878296755 1781892561792 [79] := branch (takeCase (fun _ => quick 395 (by decide)) (takeCase (fun _ => quick 79 (by decide)) (capEnd (by decide))))

private lemma row_2_4_2_2 : certified 55982227199405 55294353558108 [79] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_4_2 : certified 58254138605 55684142556 [31, 79] := branch (takeCase row_2_4_2_1 (takeCase row_2_4_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_4_3_1 : certified 41535200825365 40986751150080 [79] := branch (takeCase (fun _ => quick 134967289305983 (by decide)) (capEnd (by decide)))

private lemma row_2_4_3 : certified 1339845187915 1280835973440 [31, 79] := branch (takeCase row_2_4_3_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_4_4 : certified 30816439322045 29459328083772 [31, 79] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_4_5 : certified 708778104407035 677564646621408 [31, 79] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_4_6 : certified 16301896401361805 15583986972987036 [31, 79] := branch (capEnd (by decide))

private lemma row_2_4 : certified 110121245 100694652 [23, 31, 79] := branch (takeCase row_2_4_1 (takeCase row_2_4_2 (takeCase row_2_4_3 (takeCase row_2_4_4 (takeCase row_2_4_5 (takeCase row_2_4_6 (capEnd (by decide))))))))

private lemma row_2_5_1_1 : certified 1491812506015 1469336924160 [79] := branch (takeCase (fun _ => quick 15284140076213 (by decide)) (takeCase (fun _ => quick 523571282513339 (by decide)) (capEnd (by decide))))

private lemma row_2_5_1_2 : certified 46246187686465 45595361427840 [79] := branch (takeCase (fun _ => quick 702196213993643 (by decide)) (capEnd (by decide)))

private lemma row_2_5_1 : certified 48122984065 45916778880 [31, 79] := branch (takeCase row_2_5_1_1 (takeCase row_2_5_1_2 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_5_2_1 : certified 34311687638345 33855971627520 [79] := branch (takeCase (fun _ => quick 395 (by decide)) (capEnd (by decide)))

private lemma row_2_5_2 : certified 1106828633495 1057999113360 [31, 79] := branch (takeCase row_2_5_2_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_5_3 : certified 25457058570385 24335892806400 [31, 79] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_5_4 : certified 585512347118855 559727447746320 [31, 79] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_5_5 : certified 13466783983733665 12873733211364480 [31, 79] := branch (capEnd (by decide))

private lemma row_2_5 : certified 2092303655 1913199120 [23, 31, 79] := branch (takeCase row_2_5_1 (takeCase row_2_5_2 (takeCase row_2_5_3 (takeCase row_2_5_4 (takeCase row_2_5_5 (capEnd (by decide)))))))

private lemma row_2_6_1_1 : certified 28344437614285 27917402121216 [79] := branch (takeCase (fun _ => quick 315784973699351 (by decide)) (capEnd (by decide)))

private lemma row_2_6_1 : certified 914336697235 872418816288 [31, 79] := branch (takeCase row_2_6_1_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_6_2 : certified 21029744036405 20101983558636 [31, 79] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_6_3 : certified 483684112837315 462381972632640 [31, 79] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_6_4 : certified 11124734595258245 10634821721334732 [31, 79] := branch (capEnd (by decide))

private lemma row_2_6 : certified 39753769445 36350784012 [23, 31, 79] := branch (takeCase row_2_6_1 (takeCase row_2_6_2 (takeCase row_2_6_3 (takeCase row_2_6_4 (capEnd (by decide))))))

private lemma row_2_7_1_1 : certified 538544314671415 530430640865280 [79] := branch (takeCase (fun _ => quick 106491807718253 (by decide)) (capEnd (by decide)))

private lemma row_2_7_1 : certified 17372397247465 16575957527040 [31, 79] := branch (takeCase row_2_7_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_7_2 : certified 399565136691695 381937688018880 [31, 79] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_7_3 : certified 9189998143908985 8785257489331200 [31, 79] := branch (capEnd (by decide))

private lemma row_2_7 : certified 755321619455 690664896960 [23, 31, 79] := branch (takeCase row_2_7_1 (takeCase row_2_7_2 (takeCase row_2_7_3 (capEnd (by decide)))))

private lemma row_2_8_1 : certified 330075547701835 314943193031328 [31, 79] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_8_2 : certified 7591737597142205 7256816072763516 [31, 79] := branch (capEnd (by decide))

private lemma row_2_8 : certified 14351110769645 13122633042972 [23, 31, 79] := branch (takeCase row_2_8_1 (takeCase row_2_8_2 (capEnd (by decide))))

private lemma row_2_9_1 : certified 6271435406334865 5983920667612800 [31, 79] := branch (capEnd (by decide))

private lemma row_2_9 : certified 272671104623255 249330027817200 [23, 31, 79] := branch (takeCase row_2_9_1 (capEnd (by decide)))

private lemma row_2_10 : certified 5180750987841845 4737270528527532 [23, 31, 79] := branch (capEnd (by decide))

private lemma row_2 : certified 845 732 [19, 23, 31, 79] := branch (takeCase row_2_1 (takeCase row_2_2 (takeCase row_2_3 (takeCase row_2_4 (takeCase row_2_5 (takeCase row_2_6 (takeCase row_2_7 (takeCase row_2_8 (takeCase row_2_9 (takeCase row_2_10 (capEnd (by decide))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_81 : safe 11756289805 11698176000 1 81 48 :=
  scan_sound 11756289805 11698176000 1 81 [(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_177 : safe 11756289805 11698176000 1 177 48 :=
  scan_sound 11756289805 11698176000 1 177 [(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(292724829731,0),(3,0),(5,0),(7,0),(3,0),(13,0),(474173642567,0),(3,0),(95,0),(115,0),(3,0),(65,0),(5,0),(3,0),(163004916919,0),(306573649001,0),(3,0),(5,0),(13,0),(3,0),(396483237691,0),(11,0),(3,0),(45785738713,0),(7,0),(3,0),(67212370207,0),(5,0),(3,0),(622320251389,0),(317667109271,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_273 : safe 11756289805 11698176000 1 273 48 :=
  scan_sound 11756289805 11698176000 1 273 [(3,0),(5,0),(226762078133,0),(3,0),(128599911361,0),(46490028827,0),(3,0),(7,0),(17,0),(3,0),(47538422437,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(70656896963,0),(3,0),(65,0),(488772257,0),(3,0),(379473984973,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(491644216811,0),(3,0),(5,0),(845,0),(3,0),(11,0),(7,0),(3,0),(630092675803,0),(409411950509,0),(3,0),(558618648697,0),(5,0),(3,0),(612941335999,0),(19,0),(3,0),(5,0),(115,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_369 : safe 11756289805 11698176000 1 369 18 :=
  scan_sound 11756289805 11698176000 1 369 [(3,0),(7,0),(103692812117,0),(3,0),(13,0),(95,0),(3,0),(852942959527,0),(5,0),(3,0),(65,0),(17,0),(3,0),(5,0),(718317443453,0),(3,0),(101073341641,0),(13,0)] (by decide)
private lemma b_3_1_1_1_11 : barrier 11756289805 11698176000 1 := block (n:=162) (join (join z_3_1_1_1_11_81 z_3_1_1_1_11_177) (join z_3_1_1_1_11_273 z_3_1_1_1_11_369)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_81 : safe 11756289805 11698176000 2 81 48 :=
  scan_sound 11756289805 11698176000 2 81 [(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_177 : safe 11756289805 11698176000 2 177 48 :=
  scan_sound 11756289805 11698176000 2 177 [(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(2015,0),(3,0),(5,0),(7,0),(3,0),(13,0),(49218671423129,0),(3,0),(27408606765329,0),(108732273625601,0),(3,0),(92748493712969,0),(5,0),(3,0),(95,0),(95479357594361,0),(3,0),(5,0),(13,0),(3,0),(101939643739841,0),(11,0),(3,0),(100132021998809,0),(7,0),(3,0),(65,0),(5,0),(3,0),(65,0),(66931340836601,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_273 : safe 11756289805 11698176000 2 273 48 :=
  scan_sound 11756289805 11698176000 2 273 [(3,0),(5,0),(95,0),(3,0),(15014004968681,0),(74292973485569,0),(3,0),(7,0),(17,0),(3,0),(12789215118209,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(126072692258609,0),(3,0),(95,0),(208026789176489,0),(3,0),(157031186569169,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(134723744819681,0),(3,0),(5,0),(210416137797689,0),(3,0),(11,0),(7,0),(3,0),(65,0),(95,0),(3,0),(95,0),(5,0),(3,0),(94735257117161,0),(19,0),(3,0),(5,0),(65,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_369 : safe 11756289805 11698176000 2 369 18 :=
  scan_sound 11756289805 11698176000 2 369 [(3,0),(7,0),(65,0),(3,0),(13,0),(178248141323201,0),(3,0),(148883141431769,0),(5,0),(3,0),(107275290013121,0),(17,0),(3,0),(5,0),(155,0),(3,0),(350993059904441,0),(13,0)] (by decide)
private lemma b_3_1_1_1_12 : barrier 11756289805 11698176000 2 := block (n:=162) (join (join z_3_1_1_1_12_81 z_3_1_1_1_12_177) (join z_3_1_1_1_12_273 z_3_1_1_1_12_369)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_13_81 : safe 11756289805 11698176000 3 81 48 :=
  scan_sound 11756289805 11698176000 3 81 [(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_13_177 : safe 11756289805 11698176000 3 177 48 :=
  scan_sound 11756289805 11698176000 3 177 [(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(12043767012948011,0),(3,0),(5,0),(7,0),(3,0),(13,0),(6407421050578823,0),(3,0),(95,0),(1495,0),(3,0),(65,0),(5,0),(3,0),(10985,0),(27217979951184521,0),(3,0),(5,0),(13,0),(3,0),(13904657301183091,0),(11,0),(3,0),(23250884618238937,0),(7,0),(3,0),(25543427973709903,0),(5,0),(3,0),(32384205363389749,0),(20075275183648631,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_13_273 : safe 11756289805 11698176000 3 273 48 :=
  scan_sound 11756289805 11698176000 3 273 [(3,0),(5,0),(43577606511411677,0),(3,0),(65,0),(32223094744877843,0),(3,0),(7,0),(17,0),(3,0),(30119783635898413,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(65,0),(3,0),(65,0),(59725612536704753,0),(3,0),(65,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(72780722678133251,0),(3,0),(5,0),(845,0),(3,0),(11,0),(7,0),(3,0),(74896901674179667,0),(97719861009434309,0),(3,0),(4472164795490233,0),(5,0),(3,0),(65,0),(19,0),(3,0),(5,0),(115,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_13_369 : safe 11756289805 11698176000 3 369 18 :=
  scan_sound 11756289805 11698176000 3 369 [(3,0),(7,0),(74956924783549373,0),(3,0),(13,0),(95,0),(3,0),(101163978568165543,0),(5,0),(3,0),(65,0),(17,0),(3,0),(5,0),(119078408043886517,0),(3,0),(132760279826940841,0),(13,0)] (by decide)
private lemma b_3_1_1_1_13 : barrier 11756289805 11698176000 3 := block (n:=162) (join (join z_3_1_1_1_13_81 z_3_1_1_1_13_177) (join z_3_1_1_1_13_273 z_3_1_1_1_13_369)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_14_81 : safe 11756289805 11698176000 4 81 22 :=
  scan_sound 11756289805 11698176000 4 81 [(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0)] (by decide)
private lemma b_3_1_1_1_14 : barrier 11756289805 11698176000 4 := block (n:=22) z_3_1_1_1_14_81 (by decide)
private lemma b_3_1_1_1_15 : barrier 11756289805 11698176000 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_3_1_1_1_16 : barrier 11756289805 11698176000 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_3_1_1_1_1 : certified 11756289805 11698176000 [] := by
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

private lemma row_3_1_1_1 : certified 148813795 146227200 [79] := branch (takeCase row_3_1_1_1_1 (takeCase (fun _ => quick 62034056279 (by decide)) (takeCase (fun _ => quick 12345270657401 (by decide)) (takeCase (fun _ => quick 483626317350839 (by decide)) (capEnd (by decide))))))

private lemma row_3_1_1_2 : certified 4613227645 4537612800 [79] := branch (takeCase (fun _ => quick 4350114311 (by decide)) (takeCase (fun _ => quick 4460827125449 (by decide)) (takeCase (fun _ => quick 48788715981671 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_1_3 : certified 143010056995 140670566400 [79] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_3_1_1_4 : certified 4433311766845 4360792128000 [79] := branch (takeCase (fun _ => quick 61833181073351 (by decide)) (takeCase (fun _ => quick 1563436677628169 (by decide)) (capEnd (by decide))))

private lemma row_3_1_1_5 : certified 137432664772195 135184560537600 [79] := branch (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide)))

private lemma row_3_1_1 : certified 4800445 4569600 [31, 79] := branch (takeCase row_3_1_1_1 (takeCase row_3_1_1_2 (takeCase row_3_1_1_3 (takeCase row_3_1_1_4 (takeCase row_3_1_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_3_1_2_1 : certified 3422717285 3369318400 [79] := branch (takeCase (fun _ => quick 395 (by decide)) (takeCase (fun _ => quick 395 (by decide)) (takeCase (fun _ => quick 395 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_2_2 : certified 106104235835 104554161600 [79] := branch (takeCase (fun _ => quick 395 (by decide)) (takeCase (fun _ => quick 395 (by decide)) (capEnd (by decide))))

private lemma row_3_1_2_3 : certified 3289231310885 3241284300800 [79] := branch (takeCase (fun _ => quick 5135 (by decide)) (takeCase (fun _ => quick 5135 (by decide)) (capEnd (by decide))))

private lemma row_3_1_2_4 : certified 101966170637435 100479918616000 [79] := branch (takeCase (fun _ => quick 395 (by decide)) (capEnd (by decide)))

private lemma row_3_1_2 : certified 110410235 105291200 [31, 79] := branch (takeCase row_3_1_2_1 (takeCase row_3_1_2_2 (takeCase row_3_1_2_3 (takeCase row_3_1_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_3_1_3_1 : certified 78722497555 77500416000 [79] := branch (takeCase (fun _ => quick 656828870729 (by decide)) (takeCase (fun _ => quick 86423240165351 (by decide)) (takeCase (fun _ => quick 6247720691368169 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_3_2 : certified 2440397424205 2404934784000 [79] := branch (takeCase (fun _ => quick 27646336311959 (by decide)) (takeCase (fun _ => quick 1320920953067321 (by decide)) (capEnd (by decide))))

private lemma row_3_1_3_3 : certified 75652320150355 74555400192000 [79] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_3_1_3 : certified 2539435405 2421888000 [31, 79] := branch (takeCase row_3_1_3_1 (takeCase row_3_1_3_2 (takeCase row_3_1_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_1_4_1 : certified 1810617443765 1782515660800 [79] := branch (takeCase (fun _ => quick 10292783230623 (by decide)) (takeCase (fun _ => quick 1558076052121777 (by decide)) (capEnd (by decide))))

private lemma row_3_1_4_2 : certified 56129140756715 55313689099200 [79] := branch (takeCase (fun _ => quick 249309212725633 (by decide)) (capEnd (by decide)))

private lemma row_3_1_4 : certified 58407014315 55703614400 [31, 79] := branch (takeCase row_3_1_4_1 (takeCase row_3_1_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_1_5_1 : certified 41644201206595 40997866291200 [79] := branch (takeCase (fun _ => quick 66755 (by decide)) (capEnd (by decide)))

private lemma row_3_1_5 : certified 1343361329245 1281183321600 [31, 79] := branch (takeCase row_3_1_5_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_1_6 : certified 30897310572635 29467216587200 [31, 79] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_1_7 : certified 710638143170605 677745981696000 [31, 79] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_1_8 : certified 16344677292923915 15588157579198400 [31, 79] := branch (capEnd (by decide))

private lemma row_3_1 : certified 208715 190400 [23, 31, 79] := branch (takeCase row_3_1_1 (takeCase row_3_1_2 (takeCase row_3_1_3 (takeCase row_3_1_4 (takeCase row_3_1_5 (takeCase row_3_1_6 (takeCase row_3_1_7 (takeCase row_3_1_8 (capEnd (by decide))))))))))

private lemma row_3_2_1_1 : certified 2827462105 2785628160 [79] := branch (takeCase (fun _ => quick 32938210019 (by decide)) (takeCase (fun _ => quick 426011556653 (by decide)) (takeCase (fun _ => quick 99995402518979 (by decide)) (capEnd (by decide)))))

private lemma row_3_2_1_2 : certified 87651325255 86441523840 [79] := branch (takeCase (fun _ => quick 966597186749 (by decide)) (takeCase (fun _ => quick 53991356197043 (by decide)) (takeCase (fun _ => quick 4554646345705949 (by decide)) (capEnd (by decide)))))

private lemma row_3_2_1_3 : certified 2717191082905 2679774289920 [79] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_3_2_1_4 : certified 84232923570055 83073090038400 [79] := branch (takeCase (fun _ => quick 355606381893629 (by decide)) (capEnd (by decide)))

private lemma row_3_2_1 : certified 91208455 87050880 [31, 79] := branch (takeCase row_3_2_1_1 (takeCase row_3_2_1_2 (takeCase row_3_2_1_3 (takeCase row_3_2_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_3_2_2_1 : certified 65031628415 64185515520 [79] := branch (takeCase (fun _ => quick 395 (by decide)) (takeCase (fun _ => quick 395 (by decide)) (takeCase (fun _ => quick 395 (by decide)) (capEnd (by decide)))))

private lemma row_3_2_2_2 : certified 2015980480865 1991756778480 [79] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_2_2_3 : certified 62495394906815 61746465930240 [79] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_2 : certified 2097794465 2005797360 [31, 79] := branch (takeCase row_3_2_2_1 (takeCase row_3_2_2_2 (takeCase row_3_2_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_2_3_1 : certified 1495727453545 1476382924800 [79] := branch (takeCase (fun _ => quick 11543789613491 (by decide)) (takeCase (fun _ => quick 1727637489318749 (by decide)) (capEnd (by decide))))

private lemma row_3_2_3_2 : certified 46367551059895 45814007635200 [79] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_3 : certified 48249272695 46136966400 [31, 79] := branch (takeCase row_3_2_3_1 (takeCase row_3_2_3_2 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_2_4_1 : certified 34401731431535 33956923338240 [79] := branch (takeCase (fun _ => quick 85126784368837 (by decide)) (capEnd (by decide)))

private lemma row_3_2_4 : certified 1109733271985 1061153854320 [31, 79] := branch (takeCase row_3_2_4_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_2_5 : certified 25523865255655 24406542276480 [31, 79] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_2_6 : certified 587048900880065 561350475986160 [31, 79] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_2_7 : certified 13502124720241495 12911060951308800 [31, 79] := branch (capEnd (by decide))

private lemma row_3_2 : certified 3965585 3627120 [23, 31, 79] := branch (takeCase row_3_2_1 (takeCase row_3_2_2 (takeCase row_3_2_3 (takeCase row_3_2_4 (takeCase row_3_2_5 (takeCase row_3_2_6 (takeCase row_3_2_7 (capEnd (by decide)))))))))

private lemma row_3_3_1_1 : certified 53721779995 52934246400 [79] := branch (takeCase (fun _ => quick 127839927281 (by decide)) (takeCase (fun _ => quick 48324018663359 (by decide)) (takeCase (fun _ => quick 165330474225041 (by decide)) (capEnd (by decide)))))

private lemma row_3_3_1_2 : certified 1665375179845 1642615833600 [79] := branch (takeCase (fun _ => quick 24112257991151 (by decide)) (takeCase (fun _ => quick 1007037432481889 (by decide)) (capEnd (by decide))))

private lemma row_3_3_1_3 : certified 51626630575195 50922745036800 [79] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_3_3_1 : certified 1732960645 1654195200 [31, 79] := branch (takeCase row_3_3_1_1 (takeCase row_3_3_1_2 (takeCase row_3_3_1_3 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_3_3_2_1 : certified 1235600939885 1219693260800 [79] := branch (takeCase (fun _ => quick 395 (by decide)) (takeCase (fun _ => quick 395 (by decide)) (capEnd (by decide))))

private lemma row_3_3_2_2 : certified 38303629136435 37848606499200 [79] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_3_2 : certified 39858094835 38115414400 [31, 79] := branch (takeCase row_3_3_2_1 (takeCase row_3_3_2_2 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_3_3_1 : certified 28418821617355 28055150592000 [79] := branch (takeCase (fun _ => quick 168161835678689 (by decide)) (capEnd (by decide)))

private lemma row_3_3_3 : certified 916736181205 876723456000 [31, 79] := branch (takeCase row_3_3_3_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_3_4 : certified 21084932167715 20164708412800 [31, 79] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_3_5 : certified 484953439857445 463788362419200 [31, 79] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_3_6 : certified 11153929116721235 10667132404566400 [31, 79] := branch (capEnd (by decide))

private lemma row_3_3 : certified 75346115 68924800 [23, 31, 79] := branch (takeCase row_3_3_1 (takeCase row_3_3_2 (takeCase row_3_3_3 (takeCase row_3_3_4 (takeCase row_3_3_5 (takeCase row_3_3_6 (capEnd (by decide))))))))

private lemma row_3_4_1_1 : certified 1020713819905 1005757992960 [79] := branch (takeCase (fun _ => quick 13936362273899 (by decide)) (takeCase (fun _ => quick 518080666677029 (by decide)) (capEnd (by decide))))

private lemma row_3_4_1_2 : certified 31642128417055 31209927719040 [79] := branch (takeCase (fun _ => quick 423711456078389 (by decide)) (capEnd (by decide)))

private lemma row_3_4_1 : certified 32926252255 31429937280 [31, 79] := branch (takeCase row_3_4_1_1 (takeCase row_3_4_1_2 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_4_2_1 : certified 23476417857815 23174340421120 [79] := branch (takeCase (fun _ => quick 395 (by decide)) (capEnd (by decide)))

private lemma row_3_4_2 : certified 757303801865 724198138160 [31, 79] := branch (takeCase row_3_4_2_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_4_3_1 : certified 539957610729745 533051736268800 [79] := branch (takeCase (fun _ => quick 6335883426732731 (by decide)) (capEnd (by decide)))

private lemma row_3_4_3 : certified 17417987442895 16657866758400 [31, 79] := branch (takeCase row_3_4_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_4_4 : certified 400613711186585 383132245023920 [31, 79] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_4_5 : certified 9214115357291455 8812042945130880 [31, 79] := branch (capEnd (by decide))

private lemma row_3_4 : certified 1431576185 1309580720 [23, 31, 79] := branch (takeCase row_3_4_1 (takeCase row_3_4_2 (takeCase row_3_4_3 (takeCase row_3_4_4 (takeCase row_3_4_5 (capEnd (by decide)))))))

private lemma row_3_5_1_1 : certified 19393562578195 19109409177600 [79] := branch (takeCase (fun _ => quick 145631472110921 (by decide)) (capEnd (by decide)))

private lemma row_3_5_1_2 : certified 601200439924045 592988853542400 [79] := branch (takeCase (fun _ => quick 3740895499920791 (by decide)) (capEnd (by decide)))

private lemma row_3_5_1 : certified 625598792845 597169036800 [31, 79] := branch (takeCase row_3_5_1_1 (takeCase row_3_5_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_5_2_1 : certified 446051939298485 440312636467200 [79] := branch (takeCase (fun _ => quick 395 (by decide)) (capEnd (by decide)))

private lemma row_3_5_2 : certified 14388772235435 13759769889600 [31, 79] := branch (takeCase row_3_5_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_5_3 : certified 330941761415005 316499589504000 [31, 79] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_5_4 : certified 7611660512545115 7279515440635200 [31, 79] := branch (capEnd (by decide))

private lemma row_3_5 : certified 27199947515 24882043200 [23, 31, 79] := branch (takeCase row_3_5_1 (takeCase row_3_5_2 (takeCase row_3_5_3 (takeCase row_3_5_4 (capEnd (by decide))))))

private lemma row_3_6_1_1 : certified 368477688985705 363078781685760 [79] := branch (takeCase (fun _ => quick 2186898214502579 (by decide)) (capEnd (by decide)))

private lemma row_3_6_1 : certified 11886377064055 11346211927680 [31, 79] := branch (takeCase row_3_6_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_6_2 : certified 273386672473265 261435633166960 [31, 79] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_6_3 : certified 6287893466885095 6013492321670400 [31, 79] := branch (capEnd (by decide))

private lemma row_3_6 : certified 516799002785 472758830320 [23, 31, 79] := branch (takeCase row_3_6_1 (takeCase row_3_6_2 (takeCase row_3_6_3 (capEnd (by decide)))))

private lemma row_3_7_1 : certified 225841164217045 215578026854400 [31, 79] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_7_2 : certified 5194346776992035 4967277035436800 [31, 79] := branch (capEnd (by decide))

private lemma row_3_7 : certified 9819181052915 8982417785600 [23, 31, 79] := branch (takeCase row_3_7_1 (takeCase row_3_7_2 (capEnd (by decide))))

private lemma row_3_8_1 : certified 4290982120123855 4095982510462080 [31, 79] := branch (capEnd (by decide))

private lemma row_3_8 : certified 186564440005385 170665937935920 [23, 31, 79] := branch (takeCase row_3_8_1 (capEnd (by decide)))

private lemma row_3_9 : certified 3544724360102315 3242652820792000 [23, 31, 79] := branch (capEnd (by decide))

private lemma row_3 : certified 10985 9520 [19, 23, 31, 79] := branch (takeCase row_3_1 (takeCase row_3_2 (takeCase row_3_3 (takeCase row_3_4 (takeCase row_3_5 (takeCase row_3_6 (takeCase row_3_7 (takeCase row_3_8 (takeCase row_3_9 (capEnd (by decide)))))))))))

private lemma row_4_1_1_1 : certified 1934579335 1901015040 [79] := branch (takeCase (fun _ => quick 13858906877 (by decide)) (takeCase (fun _ => quick 1896406649075 (by decide)) (takeCase (fun _ => quick 79464324292637 (by decide)) (capEnd (by decide)))))

private lemma row_4_1_1_2 : certified 59971959385 58990872960 [79] := branch (takeCase (fun _ => quick 323987556707 (by decide)) (takeCase (fun _ => quick 39012450565037 (by decide)) (takeCase (fun _ => quick 499409957939267 (by decide)) (capEnd (by decide)))))

private lemma row_4_1_1_3 : certified 1859130740935 1828776468480 [79] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_4_1_1_4 : certified 57633052968985 56692129929600 [79] := branch (takeCase (fun _ => quick 635585712533027 (by decide)) (capEnd (by decide)))

private lemma row_4_1_1 : certified 62405785 59406720 [31, 79] := branch (takeCase row_4_1_1_1 (takeCase row_4_1_1_2 (takeCase row_4_1_1_3 (takeCase row_4_1_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_4_1_2_1 : certified 44495324705 43802554880 [79] := branch (takeCase (fun _ => quick 395 (by decide)) (takeCase (fun _ => quick 395 (by decide)) (takeCase (fun _ => quick 395 (by decide)) (capEnd (by decide)))))

private lemma row_4_1_2_2 : certified 1379355065855 1359248031120 [79] := branch (takeCase (fun _ => quick 395 (by decide)) (takeCase (fun _ => quick 395 (by decide)) (capEnd (by decide))))

private lemma row_4_1_2_3 : certified 42760007041505 42138057794560 [79] := branch (takeCase (fun _ => quick 5135 (by decide)) (capEnd (by decide)))

private lemma row_4_1_2 : certified 1435333055 1368829840 [31, 79] := branch (takeCase row_4_1_2_1 (takeCase row_4_1_2_2 (takeCase row_4_1_2_3 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_4_1_3_1 : certified 1023392468215 1007537971200 [79] := branch (takeCase (fun _ => quick 10387948594733 (by decide)) (takeCase (fun _ => quick 764350319539907 (by decide)) (capEnd (by decide))))

private lemma row_4_1_3_2 : certified 31725166514665 31265162668800 [79] := branch (takeCase (fun _ => quick 20437102702643 (by decide)) (capEnd (by decide)))

private lemma row_4_1_3 : certified 33012660265 31485561600 [31, 79] := branch (takeCase row_4_1_3_1 (takeCase row_4_1_3_2 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_1_4_1 : certified 23538026768945 23173452546560 [79] := branch (takeCase (fun _ => quick 23856836907611 (by decide)) (capEnd (by decide)))

private lemma row_4_1_4 : certified 759291186095 724170392080 [31, 79] := branch (takeCase row_4_1_4_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_1_5_1 : certified 541374615685735 532989487779840 [79] := branch (takeCase (fun _ => quick 66755 (by decide)) (capEnd (by decide)))

private lemma row_4_1_5 : certified 17463697280185 16655921493120 [31, 79] := branch (takeCase row_4_1_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_1_6 : certified 401665037444255 383086196817040 [31, 79] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_1_7 : certified 9238295861217865 8810982529267200 [31, 79] := branch (capEnd (by decide))

private lemma row_4_1 : certified 2713295 2475280 [23, 31, 79] := branch (takeCase row_4_1_1 (takeCase row_4_1_2 (takeCase row_4_1_3 (takeCase row_4_1_4 (takeCase row_4_1_5 (takeCase row_4_1_6 (takeCase row_4_1_7 (capEnd (by decide)))))))))

private lemma row_4_2_1_1 : certified 36757007365 36214336512 [79] := branch (takeCase (fun _ => quick 294486266543 (by decide)) (takeCase (fun _ => quick 197104150620065 (by decide)) (takeCase (fun _ => quick 299961382995215 (by decide)) (capEnd (by decide)))))

private lemma row_4_2_1_2 : certified 1139467228315 1123776129888 [79] := branch (takeCase (fun _ => quick 16246372562801 (by decide)) (takeCase (fun _ => quick 6345941855534303 (by decide)) (capEnd (by decide))))

private lemma row_4_2_1_3 : certified 35323484077765 34838191724544 [79] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_4_2_1 : certified 1185709915 1131698016 [31, 79] := branch (takeCase row_4_2_1_1 (takeCase row_4_2_1_2 (takeCase row_4_2_1_3 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_4_2_2_1 : certified 845411169395 834438670464 [79] := branch (takeCase (fun _ => quick 395 (by decide)) (takeCase (fun _ => quick 79 (by decide)) (capEnd (by decide))))

private lemma row_4_2_2_2 : certified 26207746251245 25893674992836 [79] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_2_2 : certified 27271328045 26076208452 [31, 79] := branch (takeCase row_4_2_2_1 (takeCase row_4_2_2_2 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_2_3_1 : certified 19444456896085 19193598351360 [79] := branch (takeCase (fun _ => quick 155219721210047 (by decide)) (capEnd (by decide)))

private lemma row_4_2_3_2 : certified 602778163778635 595601348840640 [79] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_2_3 : certified 627240545035 599799948480 [31, 79] := branch (takeCase row_4_2_3_1 (takeCase row_4_2_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_2_4_1 : certified 447222508609955 441454271011968 [79] := branch (takeCase (fun _ => quick 6030256182371737 (by decide)) (capEnd (by decide)))

private lemma row_4_2_4 : certified 14426532535805 13795445969124 [31, 79] := branch (takeCase row_4_2_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_2_5 : certified 331810248323515 317295304443936 [31, 79] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_2_6 : certified 7631635711440845 7297792049364612 [31, 79] := branch (capEnd (by decide))

private lemma row_4_2 : certified 51552605 47154084 [23, 31, 79] := branch (takeCase row_4_2_1 (takeCase row_4_2_2 (takeCase row_4_2_3 (takeCase row_4_2_4 (takeCase row_4_2_5 (takeCase row_4_2_6 (capEnd (by decide))))))))

private lemma row_4_3_1_1 : certified 698383139935 688167444480 [79] := branch (takeCase (fun _ => quick 9096347962997 (by decide)) (takeCase (fun _ => quick 649072723554299 (by decide)) (capEnd (by decide))))

private lemma row_4_3_1_2 : certified 21649877337985 21354696011520 [79] := branch (takeCase (fun _ => quick 106104724905707 (by decide)) (capEnd (by decide)))

private lemma row_4_3_1 : certified 22528488385 21505232640 [31, 79] := branch (takeCase row_4_3_1_1 (takeCase row_4_3_1_2 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_3_2_1 : certified 16062812218505 15856524866560 [79] := branch (takeCase (fun _ => quick 395 (by decide)) (capEnd (by decide)))

private lemma row_4_3_2_2 : certified 497947178773655 492047787265440 [79] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_3_2 : certified 518155232855 495516402080 [31, 79] := branch (takeCase row_4_3_2_1 (takeCase row_4_3_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_3_3_1 : certified 369444681025615 364728745574400 [79] := branch (takeCase (fun _ => quick 907784205001253 (by decide)) (capEnd (by decide)))

private lemma row_4_3_3 : certified 11917570355665 11397773299200 [31, 79] := branch (takeCase row_4_3_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_3_4 : certified 274104118180295 262149681932960 [31, 79] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_3_5 : certified 6304394718146785 6029443580509440 [31, 79] := branch (capEnd (by decide))

private lemma row_4_3 : certified 979499495 896051360 [23, 31, 79] := branch (takeCase row_4_3_1 (takeCase row_4_3_2 (takeCase row_4_3_3 (takeCase row_4_3_4 (takeCase row_4_3_5 (capEnd (by decide)))))))

private lemma row_4_4_1_1 : certified 13269279658765 13075276495872 [79] := branch (takeCase (fun _ => quick 170526191360087 (by decide)) (capEnd (by decide)))

private lemma row_4_4_1_2 : certified 411347669421715 405742173762528 [79] := branch (takeCase (fun _ => quick 342505551985865 (by decide)) (capEnd (by decide)))

private lemma row_4_4_1 : certified 428041279315 408602390496 [31, 79] := branch (takeCase row_4_4_1_1 (takeCase row_4_4_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_4_2_1 : certified 305193432151595 301276162592384 [79] := branch (takeCase (fun _ => quick 395 (by decide)) (capEnd (by decide)))

private lemma row_4_4_2 : certified 9844949424245 9414880081012 [31, 79] := branch (takeCase row_4_4_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_4_3 : certified 226433836757635 216559266962880 [31, 79] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_4_4 : certified 5207978245425605 4980880165245844 [31, 79] := branch (capEnd (by decide))

private lemma row_4_4 : certified 18610490405 17025099604 [23, 31, 79] := branch (takeCase row_4_4_1 (takeCase row_4_4_2 (takeCase row_4_4_3 (takeCase row_4_4_4 (capEnd (by decide))))))

private lemma row_4_5_1_1 : certified 252116313516535 248430348472320 [79] := branch (takeCase (fun _ => quick 190442996840237 (by decide)) (capEnd (by decide)))

private lemma row_4_5_1 : certified 8132784306985 7763448389760 [31, 79] := branch (takeCase row_4_5_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_5_2 : certified 187054039060655 178882789980720 [31, 79] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_5_3 : certified 4302242898395065 4114627646572800 [31, 79] := branch (capEnd (by decide))

private lemma row_4_5 : certified 353599317695 323477016240 [23, 31, 79] := branch (takeCase row_4_5_1 (takeCase row_4_5_2 (takeCase row_4_5_3 (capEnd (by decide)))))

private lemma row_4_6_1 : certified 154522901832715 147505522375776 [31, 79] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_6_2 : certified 3554026742152445 3398773078075172 [31, 79] := branch (capEnd (by decide))

private lemma row_4_6 : certified 6718387036205 6146063432324 [23, 31, 79] := branch (takeCase row_4_6_1 (takeCase row_4_6_2 (capEnd (by decide))))

private lemma row_4_7_1 : certified 2935935134821585 2802604928110080 [31, 79] := branch (capEnd (by decide))

private lemma row_4_7 : certified 127649353687895 116775205337920 [23, 31, 79] := branch (takeCase row_4_7_1 (capEnd (by decide)))

private lemma row_4_8 : certified 2425337720070005 2218728901544244 [23, 31, 79] := branch (capEnd (by decide))

private lemma row_4_9 : certified 46081416681330095 42155849129464400 [23, 31, 79] := branch (capEnd (by decide))

private lemma row_4 : certified 142805 123764 [19, 23, 31, 79] := branch (takeCase row_4_1 (takeCase row_4_2 (takeCase row_4_3 (takeCase row_4_4 (takeCase row_4_5 (takeCase row_4_6 (takeCase row_4_7 (takeCase row_4_8 (takeCase row_4_9 (capEnd (by decide)))))))))))

private lemma row_5_1_1_1 : certified 25149531355 24713256960 [79] := branch (takeCase (fun _ => quick 385820590769 (by decide)) (takeCase (fun _ => quick 22147398954239 (by decide)) (takeCase (fun _ => quick 110689856703569 (by decide)) (capEnd (by decide)))))

private lemma row_5_1_1_2 : certified 779635472005 766883255040 [79] := branch (takeCase (fun _ => quick 8720680096559 (by decide)) (takeCase (fun _ => quick 871410137629985 (by decide)) (capEnd (by decide))))

private lemma row_5_1_1_3 : certified 24168699632155 23774153195520 [79] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_5_1_1 : certified 811275205 772289280 [31, 79] := branch (takeCase row_5_1_1_1 (takeCase row_5_1_1_2 (takeCase row_5_1_1_3 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_5_1_2_1 : certified 578439221165 569434629120 [79] := branch (takeCase (fun _ => quick 395 (by decide)) (takeCase (fun _ => quick 395 (by decide)) (capEnd (by decide))))

private lemma row_5_1_2_2 : certified 17931615856115 17670268334880 [79] := branch (takeCase (fun _ => quick 395 (by decide)) (capEnd (by decide)))

private lemma row_5_1_2_3 : certified 555880091539565 547796113213440 [79] := branch (takeCase (fun _ => quick 5135 (by decide)) (capEnd (by decide)))

private lemma row_5_1_2 : certified 18659329715 17794832160 [31, 79] := branch (takeCase row_5_1_2_1 (takeCase row_5_1_2_2 (takeCase row_5_1_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_5_1_3_1 : certified 13304102086795 13098026188800 [79] := branch (takeCase (fun _ => quick 193357999265441 (by decide)) (capEnd (by decide)))

private lemma row_5_1_3_2 : certified 412427164690645 406448125171200 [79] := branch (takeCase (fun _ => quick 917817725858111 (by decide)) (capEnd (by decide)))

private lemma row_5_1_3 : certified 429164583445 409313318400 [31, 79] := branch (takeCase row_5_1_3_1 (takeCase row_5_1_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_1_4_1 : certified 305994347996285 301255632061440 [79] := branch (takeCase (fun _ => quick 997389149821447 (by decide)) (capEnd (by decide)))

private lemma row_5_1_4 : certified 9870785419235 9414238501920 [31, 79] := branch (takeCase row_5_1_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_1_5 : certified 227028064642405 216527517722880 [31, 79] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_1_6 : certified 5221645486775315 4980132939804960 [31, 79] := branch (capEnd (by decide))

private lemma row_5_1 : certified 35272835 32178720 [23, 31, 79] := branch (takeCase row_5_1_1 (takeCase row_5_1_2 (takeCase row_5_1_3 (takeCase row_5_1_4 (takeCase row_5_1_5 (takeCase row_5_1_6 (capEnd (by decide))))))))

private lemma row_5_2_1_1 : certified 477841095745 470787545088 [79] := branch (takeCase (fun _ => quick 77537047211 (by decide)) (takeCase (fun _ => quick 709877087442149 (by decide)) (capEnd (by decide))))

private lemma row_5_2_1_2 : certified 14813073968095 14609126008512 [79] := branch (takeCase (fun _ => quick 205531638015989 (by decide)) (capEnd (by decide)))

private lemma row_5_2_1_3 : certified 459205293010945 452897618374656 [79] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_5_2_1 : certified 15414228895 14712110784 [31, 79] := branch (takeCase row_5_2_1_1 (takeCase row_5_2_1_2 (takeCase row_5_2_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_5_2_2_1 : certified 10990345202135 10847729684736 [79] := branch (takeCase (fun _ => quick 395 (by decide)) (capEnd (by decide)))

private lemma row_5_2_2_2 : certified 340700701266185 336618611779464 [79] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_2_2 : certified 354527264585 338991552648 [31, 79] := branch (takeCase row_5_2_2_1 (takeCase row_5_2_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_2_3_1 : certified 252777939649105 249517398896640 [79] := branch (takeCase (fun _ => quick 1873681178569979 (by decide)) (capEnd (by decide)))

private lemma row_5_2_3 : certified 8154127085455 7797418715520 [31, 79] := branch (takeCase row_5_2_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_2_4 : certified 187544922965465 179341243461576 [31, 79] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_2_5 : certified 4313533228205695 4124849212620864 [31, 79] := branch (capEnd (by decide))

private lemma row_5_2 : certified 670183865 613004616 [23, 31, 79] := branch (takeCase row_5_2_1 (takeCase row_5_2_2 (takeCase row_5_2_3 (takeCase row_5_2_4 (takeCase row_5_2_5 (capEnd (by decide)))))))

private lemma row_5_3_1_1 : certified 9078980819155 8946199019520 [79] := branch (takeCase (fun _ => quick 13609379202569 (by decide)) (capEnd (by decide)))

private lemma row_5_3_1_2 : certified 281448405393805 277611738324480 [79] := branch (takeCase (fun _ => quick 1515232517182679 (by decide)) (capEnd (by decide)))

private lemma row_5_3_1 : certified 292870349005 279568719360 [31, 79] := branch (takeCase row_5_3_1_1 (takeCase row_5_3_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_3_2_1 : certified 208816558840565 206135335741440 [79] := branch (takeCase (fun _ => quick 395 (by decide)) (capEnd (by decide)))

private lemma row_5_3_2 : certified 6736018027115 6441729241920 [31, 79] := branch (takeCase row_5_3_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_3_3 : certified 154928414623645 148171421260800 [31, 79] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_3_4 : certified 3563353536343835 3407954337695040 [31, 79] := branch (capEnd (by decide))

private lemma row_5_3 : certified 12733493435 11648696640 [23, 31, 79] := branch (takeCase row_5_3_1 (takeCase row_5_3_2 (takeCase row_5_3_3 (takeCase row_5_3_4 (capEnd (by decide))))))

private lemma row_5_4_1_1 : certified 172500635563945 169979017033728 [79] := branch (takeCase (fun _ => quick 917843458669811 (by decide)) (capEnd (by decide)))

private lemma row_5_4_1 : certified 5564536631095 5311844282304 [31, 79] := branch (takeCase row_5_4_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_4_2 : certified 127984342515185 122393745338088 [31, 79] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_4_3 : certified 2943639877849255 2815277469621120 [31, 79] := branch (capEnd (by decide))

private lemma row_5_4 : certified 241936375265 221326845096 [23, 31, 79] := branch (takeCase row_5_4_1 (takeCase row_5_4_2 (takeCase row_5_4_3 (capEnd (by decide)))))

private lemma row_5_5_1 : certified 105726195990805 100925079978240 [31, 79] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_5_2 : certified 2431702507788515 2325482051165280 [31, 79] := branch (capEnd (by decide))

private lemma row_5_5 : certified 4596791130035 4205211665760 [23, 31, 79] := branch (takeCase row_5_5_1 (takeCase row_5_5_2 (capEnd (by decide))))

private lemma row_5_6_1 : certified 2008797723825295 1917576558201024 [31, 79] := branch (capEnd (by decide))

private lemma row_5_6_2 : certified 46202347647981785 44184159861881928 [31, 79] := branch (capEnd (by decide))

private lemma row_5_6 : certified 87339031470665 79899023258376 [23, 31, 79] := branch (takeCase row_5_6_1 (takeCase row_5_6_2 (capEnd (by decide))))

private lemma row_5_7_1 : certified 38167156752680605 36433954644433920 [31, 79] := branch (capEnd (by decide))

private lemma row_5_7 : certified 1659441597942635 1518081443518080 [23, 31, 79] := branch (takeCase row_5_7_1 (capEnd (by decide)))

private lemma row_5_8 : certified 31529390360910065 28843547428452456 [23, 31, 79] := branch (capEnd (by decide))

private lemma row_5 : certified 1856465 1608936 [19, 23, 31, 79] := branch (takeCase row_5_1 (takeCase row_5_2 (takeCase row_5_3 (takeCase row_5_4 (takeCase row_5_5 (takeCase row_5_6 (takeCase row_5_7 (takeCase row_5_8 (capEnd (by decide))))))))))

private lemma row_6_1_1_1 : certified 326943907615 321272401920 [79] := branch (takeCase (fun _ => quick 1630084792373 (by decide)) (takeCase (fun _ => quick 166559300313659 (by decide)) (capEnd (by decide))))

private lemma row_6_1_1_2 : certified 10135261136065 9969484222080 [79] := branch (takeCase (fun _ => quick 60234158798123 (by decide)) (capEnd (by decide)))

private lemma row_6_1_1_3 : certified 314193095218015 309064050647040 [79] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_6_1_1 : certified 10546577665 10039762560 [31, 79] := branch (takeCase row_6_1_1_1 (takeCase row_6_1_1_2 (takeCase row_6_1_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_6_1_2_1 : certified 7519709875145 7402651594240 [79] := branch (takeCase (fun _ => quick 395 (by decide)) (takeCase (fun _ => quick 395 (by decide)) (capEnd (by decide))))

private lemma row_6_1_2_2 : certified 233111006129495 229713532283760 [79] := branch (takeCase (fun _ => quick 395 (by decide)) (capEnd (by decide)))

private lemma row_6_1_2 : certified 242571286295 231332862320 [31, 79] := branch (takeCase row_6_1_2_1 (takeCase row_6_1_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_6_1_3_1 : certified 172953327128335 170274373017600 [79] := branch (takeCase (fun _ => quick 1235622812432357 (by decide)) (capEnd (by decide)))

private lemma row_6_1_3 : certified 5579139584785 5321074156800 [31, 79] := branch (takeCase row_6_1_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_1_4 : certified 128320210450055 122385123929840 [31, 79] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_1_5 : certified 2951364840351265 2814858268709760 [31, 79] := branch (capEnd (by decide))

private lemma row_6_1 : certified 458546855 418323440 [23, 31, 79] := branch (takeCase row_6_1_1 (takeCase row_6_1_2 (takeCase row_6_1_3 (takeCase row_6_1_4 (takeCase row_6_1_5 (capEnd (by decide)))))))

private lemma row_6_2_1_1 : certified 6211934244685 6120239256576 [79] := branch (takeCase (fun _ => quick 62432930797463 (by decide)) (takeCase (fun _ => quick 26665200774887993 (by decide)) (capEnd (by decide))))

private lemma row_6_2_1_2 : certified 192569961585235 189918674430624 [79] := branch (takeCase (fun _ => quick 2255644001439113 (by decide)) (capEnd (by decide)))

private lemma row_6_2_1 : certified 200384975635 191257476768 [31, 79] := branch (takeCase row_6_2_1_1 (takeCase row_6_2_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_6_2_2_1 : certified 142874487627755 141020512870272 [79] := branch (takeCase (fun _ => quick 395 (by decide)) (capEnd (by decide)))

private lemma row_6_2_2 : certified 4608854439605 4406891027196 [31, 79] := branch (takeCase row_6_2_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_2_3 : certified 106003652110915 101366462687040 [31, 79] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_2_4 : certified 2438083998551045 2331436610863452 [31, 79] := branch (capEnd (by decide))

private lemma row_6_2 : certified 8712390245 7969061532 [23, 31, 79] := branch (takeCase row_6_2_1 (takeCase row_6_2_2 (takeCase row_6_2_3 (takeCase row_6_2_4 (capEnd (by decide))))))

private lemma row_6_3_1_1 : certified 118026750649015 116300609495040 [79] := branch (takeCase (fun _ => quick 1772773169947373 (by decide)) (capEnd (by decide)))

private lemma row_6_3_1 : certified 3807314537065 3634394046720 [31, 79] := branch (takeCase row_6_3_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_3_2 : certified 87568234352495 83742496159840 [31, 79] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_3_3 : certified 2014069390107385 1926228844761600 [31, 79] := branch (capEnd (by decide))

private lemma row_6_3_4 : certified 46323595972469855 44303414862602080 [31, 79] := branch (capEnd (by decide))

private lemma row_6_3 : certified 165535414655 151433085280 [23, 31, 79] := branch (takeCase row_6_3_1 (takeCase row_6_3_2 (takeCase row_6_3_3 (takeCase row_6_3_4 (capEnd (by decide))))))

private lemma row_6_4_1 : certified 72338976204235 69053988875808 [31, 79] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_4_2 : certified 1663796452697405 1591118993680076 [31, 79] := branch (capEnd (by decide))

private lemma row_6_4_3 : certified 38267318412040315 36598614104178240 [31, 79] := branch (capEnd (by decide))

private lemma row_6_4 : certified 3145172878445 2877249536492 [23, 31, 79] := branch (takeCase row_6_4_1 (takeCase row_6_4_2 (takeCase row_6_4_3 (capEnd (by decide)))))

private lemma row_6_5_1 : certified 1374440547880465 1312026290628480 [31, 79] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_5_2 : certified 31612132601250695 30231272446564560 [31, 79] := branch (capEnd (by decide))

private lemma row_6_5 : certified 59758284690455 54667762109520 [23, 31, 79] := branch (takeCase row_6_5_1 (takeCase row_6_5_2 (capEnd (by decide))))

private lemma row_6_6_1 : certified 26114370409728835 24928500023929248 [31, 79] := branch (capEnd (by decide))

private lemma row_6_6 : certified 1135407409118645 1038687500997052 [23, 31, 79] := branch (takeCase row_6_6_1 (capEnd (by decide)))

private lemma row_6_7 : certified 21572740773254255 19735062539860160 [23, 31, 79] := branch (capEnd (by decide))

private lemma row_6 : certified 24134045 20916172 [19, 23, 31, 79] := branch (takeCase row_6_1 (takeCase row_6_2 (takeCase row_6_3 (takeCase row_6_4 (takeCase row_6_5 (takeCase row_6_6 (takeCase row_6_7 (capEnd (by decide)))))))))

private lemma row_7_1_1_1 : certified 4250270798995 4176541286400 [79] := branch (takeCase (fun _ => quick 34648926932681 (by decide)) (takeCase (fun _ => quick 31535322931559 (by decide)) (capEnd (by decide))))

private lemma row_7_1_1_2 : certified 131758394768845 129603296793600 [79] := branch (takeCase (fun _ => quick 320892570006551 (by decide)) (capEnd (by decide)))

private lemma row_7_1_1 : certified 137105509645 130516915200 [31, 79] := branch (takeCase row_7_1_1_1 (takeCase row_7_1_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_7_1_2_1 : certified 97756228376885 96234472140800 [79] := branch (takeCase (fun _ => quick 395 (by decide)) (capEnd (by decide)))

private lemma row_7_1_2 : certified 3153426721835 3007327254400 [31, 79] := branch (takeCase row_7_1_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_7_1_3 : certified 72528814602205 69173965056000 [31, 79] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_1_4 : certified 1668162735850715 1591006634492800 [31, 79] := branch (capEnd (by decide))

private lemma row_7_1_5 : certified 38367742924566445 36593158031539200 [31, 79] := branch (capEnd (by decide))

private lemma row_7_1 : certified 5961109115 5438204800 [23, 31, 79] := branch (takeCase row_7_1_1 (takeCase row_7_1_2 (takeCase row_7_1_3 (takeCase row_7_1_4 (takeCase row_7_1_5 (capEnd (by decide)))))))

private lemma row_7_2_1_1 : certified 80755145180905 79563111505920 [79] := branch (takeCase (fun _ => quick 877226681362739 (by decide)) (capEnd (by decide)))

private lemma row_7_2_1 : certified 2605004683255 2486347234560 [31, 79] := branch (takeCase row_7_2_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_7_2_2 : certified 59915107714865 57289584196320 [31, 79] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_2_3 : certified 1378047477441895 1317764034316800 [31, 79] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_2_4 : certified 31695091981163585 30308676387087840 [31, 79] := branch (capEnd (by decide))

private lemma row_7_2 : certified 113261073185 103597801440 [23, 31, 79] := branch (takeCase row_7_2_1 (takeCase row_7_2_2 (takeCase row_7_2_3 (takeCase row_7_2_4 (capEnd (by decide))))))

private lemma row_7_3_1 : certified 49495088981845 47247123302400 [31, 79] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_7_3_2 : certified 1138387046582435 1088652466092800 [31, 79] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_3_3 : certified 26182902071396005 25040975350272000 [31, 79] := branch (capEnd (by decide))

private lemma row_7_3 : certified 2151960390515 1968630137600 [23, 31, 79] := branch (takeCase row_7_3_1 (takeCase row_7_3_2 (takeCase row_7_3_3 (capEnd (by decide)))))

private lemma row_7_4_1 : certified 940406690655055 897701868591360 [31, 79] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_4_2 : certified 21629353885066265 20684547222125920 [31, 79] := branch (capEnd (by decide))

private lemma row_7_4 : certified 40887247419785 37404244524640 [23, 31, 79] := branch (takeCase row_7_4_1 (takeCase row_7_4_2 (capEnd (by decide))))

private lemma row_7_5_1 : certified 17867727122446045 17056342029081600 [31, 79] := branch (capEnd (by decide))

private lemma row_7_5 : certified 776857700975915 710680917878400 [23, 31, 79] := branch (takeCase row_7_5_1 (capEnd (by decide)))

private lemma row_7_6 : certified 14760296318542385 13502937711599840 [23, 31, 79] := branch (capEnd (by decide))

private lemma row_7 : certified 313742585 271910240 [19, 23, 31, 79] := branch (takeCase row_7_1 (takeCase row_7_2 (takeCase row_7_3 (takeCase row_7_4 (takeCase row_7_5 (takeCase row_7_6 (capEnd (by decide))))))))

private lemma row_8_1_1_1 : certified 55253520386935 54295036784640 [79] := branch (takeCase (fun _ => quick 229196616359597 (by decide)) (capEnd (by decide)))

private lemma row_8_1_1 : certified 1782371625385 1696719899520 [31, 79] := branch (takeCase row_8_1_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_8_1_2 : certified 40994547383855 39095254351440 [31, 79] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_8_1_3 : certified 942874589828665 899261546745600 [31, 79] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_1_4 : certified 21686115566059295 20683086271811280 [31, 79] := branch (capEnd (by decide))

private lemma row_8_1 : certified 77494418495 70696662480 [23, 31, 79] := branch (takeCase row_8_1_1 (takeCase row_8_1_2 (takeCase row_8_1_3 (takeCase row_8_1_4 (capEnd (by decide))))))

private lemma row_8_2_1 : certified 33865060882315 32322514085856 [31, 79] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_8_2_2 : certified 778896400293245 744764595394932 [31, 79] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_2_3 : certified 17914617206744635 17130932465503680 [31, 79] := branch (capEnd (by decide))

private lemma row_8_2 : certified 1472393951405 1346771420244 [23, 31, 79] := branch (takeCase row_8_2_1 (takeCase row_8_2_2 (takeCase row_8_2_3 (capEnd (by decide)))))

private lemma row_8_3_1 : certified 643436156763985 614212603626240 [31, 79] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_3_2 : certified 14799031605571655 14152482075221280 [31, 79] := branch (capEnd (by decide))

private lemma row_8_3 : certified 27975485076695 25592191817760 [23, 31, 79] := branch (takeCase row_8_3_1 (takeCase row_8_3_2 (capEnd (by decide))))

private lemma row_8_4_1 : certified 12225286978515715 11670124304893536 [31, 79] := branch (capEnd (by decide))

private lemma row_8_4 : certified 531534216457205 486255179370564 [23, 31, 79] := branch (takeCase row_8_4_1 (capEnd (by decide)))

private lemma row_8_5 : certified 10099150112686895 9238851942873840 [23, 31, 79] := branch (capEnd (by decide))

private lemma row_8 : certified 4078653605 3534833124 [19, 23, 31, 79] := branch (takeCase row_8_1 (takeCase row_8_2 (takeCase row_8_3 (takeCase row_8_4 (takeCase row_8_5 (capEnd (by decide)))))))

private lemma row_9_1_1 : certified 23170831130005 22057358695680 [31, 79] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_9_1_2 : certified 532929115990115 508238306612960 [31, 79] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_9_1_3 : certified 12257369667772645 11690400108710400 [31, 79] := branch (capEnd (by decide))

private lemma row_9_1 : certified 1007427440435 919056612320 [23, 31, 79] := branch (takeCase row_9_1_1 (takeCase row_9_1_2 (takeCase row_9_1_3 (capEnd (by decide)))))

private lemma row_9_2_1 : certified 440245791470095 420192683152704 [31, 79] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_9_2_2 : certified 10125653203812185 9681939740976888 [31, 79] := branch (capEnd (by decide))

private lemma row_9_2 : certified 19141121368265 17508028464696 [23, 31, 79] := branch (takeCase row_9_2_1 (takeCase row_9_2_2 (capEnd (by decide))))

private lemma row_9_3_1 : certified 8364670037931805 7984763847836160 [31, 79] := branch (capEnd (by decide))

private lemma row_9_3 : certified 363681305997035 332698493659840 [23, 31, 79] := branch (takeCase row_9_3_1 (capEnd (by decide)))

private lemma row_9_4 : certified 6909944813943665 6321317332367576 [23, 31, 79] := branch (capEnd (by decide))

private lemma row_9 : certified 53022496865 45952830616 [19, 23, 31, 79] := branch (takeCase row_9_1 (takeCase row_9_2 (takeCase row_9_3 (takeCase row_9_4 (capEnd (by decide))))))

private lemma row_10_1_1 : certified 301220804690065 286745663045760 [31, 79] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_10_1_2 : certified 6928078507871495 6607097986012720 [31, 79] := branch (capEnd (by decide))

private lemma row_10_1 : certified 13096556725655 11947735960240 [23, 31, 79] := branch (takeCase row_10_1_1 (takeCase row_10_1_2 (capEnd (by decide))))

private lemma row_10_2_1 : certified 5723195289111235 5462504881021728 [31, 79] := branch (capEnd (by decide))

private lemma row_10_2 : certified 248834577787445 227604370042572 [23, 31, 79] := branch (takeCase row_10_2_1 (capEnd (by decide)))

private lemma row_10_3 : certified 4727856977961455 4325080417606880 [23, 31, 79] := branch (capEnd (by decide))

private lemma row_10 : certified 689292459245 597386798012 [19, 23, 31, 79] := branch (takeCase row_10_1 (takeCase row_10_2 (takeCase row_10_3 (capEnd (by decide)))))

private lemma row_11_1_1 : certified 3915870460970845 3727693619596800 [31, 79] := branch (capEnd (by decide))

private lemma row_11_1 : certified 170255237433515 155320567483200 [23, 31, 79] := branch (takeCase row_11_1_1 (capEnd (by decide)))

private lemma row_11_2 : certified 3234849511236785 2958856810554960 [23, 31, 79] := branch (capEnd (by decide))

private lemma row_11 : certified 8960801970185 7766028374160 [19, 23, 31, 79] := branch (takeCase row_11_1 (takeCase row_11_2 (capEnd (by decide))))

private lemma row_12_1 : certified 2213318086635695 2019167377281680 [23, 31, 79] := branch (capEnd (by decide))

private lemma row_12_2 : certified 42053043646078205 38465138537216004 [23, 31, 79] := branch (capEnd (by decide))

private lemma row_12 : certified 116490425612405 100958368864084 [19, 23, 31, 79] := branch (takeCase row_12_1 (takeCase row_12_2 (capEnd (by decide))))

private lemma row_13_1 : certified 28773135126264035 26249175904661920 [23, 31, 79] := branch (capEnd (by decide))

private lemma row_13 : certified 1514375532961265 1312458795233096 [19, 23, 31, 79] := branch (takeCase row_13_1 (capEnd (by decide)))

private lemma row_14 : certified 19686881928496445 17061964338030252 [19, 23, 31, 79] := branch (capEnd (by decide))

private lemma row : certified 5 4 [13, 19, 23, 31, 79] := branch (takeCase row_1 (takeCase row_2 (takeCase row_3 (takeCase row_4 (takeCase row_5 (takeCase row_6 (takeCase row_7 (takeCase row_8 (takeCase row_9 (takeCase row_10 (takeCase row_11 (takeCase row_12 (takeCase row_13 (takeCase row_14 (capEnd (by decide))))))))))))))))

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

private def coinsK : List ℕ := [1, 3, 5, 13, 15, 19, 23, 31, 39, 57, 65, 69, 79, 93, 95, 115, 155, 195, 237, 247, 285, 299, 345, 395, 403, 437, 465, 589, 713, 741, 897, 1027, 1185, 1209, 1235, 1311, 1495, 1501, 1767, 1817, 2015, 2139, 2185, 2449, 2945, 3081, 3565, 3705, 4485, 4503, 5135, 5451, 5681, 6045, 6555, 7347, 7505, 7657, 8835, 9085, 9269, 10695, 12245, 13547, 15405, 17043, 19513, 22515, 22971, 23621, 27255, 27807, 28405, 31837, 34523, 36735, 38285, 40641, 46345, 46531, 56327, 58539, 67735, 70863, 85215, 95511, 97565, 103569, 114855, 118105, 139035, 139593, 159185, 168981, 172615, 176111, 203205, 232655, 281635, 292695, 354315, 448799, 477555, 517845, 528333, 604903, 697965, 732251, 844905, 880555, 1070213, 1346397, 1814709, 2196753, 2243995, 2641665, 3024515, 3210639, 3661255, 5351065, 6731985, 9073545, 10983765, 13912769, 16053195, 41738307, 69563845]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
private lemma certK : testChain 208691535 31 31 204185265 0 0 coinsK := by decide
private lemma smallB {A E : ℕ} (hE : 0 < E) (h6 : 6 ∣ E) (lo : E < 50)
    (he : 2*A*5+E = sig (A*5)) (ho : Odd A) (mult : 12 ∣ sig (A*5))
    (ne : sig (A*5) ≠ 2*(A*5)+30) : E=6 ∨ E=18 ∨ E=42 := by
  obtain ⟨v,hv⟩ := ho
  omega


set_option maxHeartbeats 1300000 in
private lemma boxK (p q : ℕ) (P : p.Prime) (Q : q.Prime)
    (hp : 81 ≤ p) (hq : p+2 ≤ q)
    (d e f g h a b : ℕ) (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h)
    (ha : 0 < a) (hb : 0 < b) :
    let n := 15*13^d*19^e*23^f*31^g*79^h*p^a*q^b
    n < 10^21 → n.Weird → (∀ z ∈ n.properDivisors, z.Deficient) → False := by
  intro n top hw defi
  let N := 5*13^d*19^e*23^f*31^g*79^h
  let D := 4*geomSum 13 d*geomSum 19 e*geomSum 23 f*geomSum 31 g*geomSum 79 h
  let m := p^a*q^b
  have em : n = 3*N*m := by unfold n N m; ring
  rw [em] at top hw defi
  have vl : 208691535 ≤ 3*N := Nat.mul_le_mul_left 3 (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 5 (Nat.le_self_pow hd.ne' 13))
      (Nat.le_self_pow he.ne' 19)) (Nat.le_self_pow hf.ne' 23)) (Nat.le_self_pow hg.ne' 31)) (Nat.le_self_pow hh.ne' 79))
  have pm : p ≤ q^b := (show p≤q by omega).trans (Nat.le_self_pow hb.ne' _)
  have ml : 81^2 ≤ m := by rw [sq]; exact Nat.mul_le_mul (hp.trans (Nat.le_self_pow ha.ne' _)) (hp.trans pm)
  have ah : a ≤ 6 := by
    by_contra! high
    have low : 81^8 ≤ m := by
      rw [show 81^8=81^7*81 by decide]
      exact Nat.mul_le_mul ((Nat.pow_le_pow_right (by decide) high).trans (Nat.pow_le_pow_left hp _)) (hp.trans pm)
    exact (by decide : (10:ℕ)^21 ≤ 208691535*81^8).not_gt (lt_of_le_of_lt (Nat.mul_le_mul vl low) top)
  have cop {x : ℕ} (X : x.Prime) (lo : 81 ≤ x) : (3*N).Coprime x := by
    have sm {i : ℕ} (l : 0 < i) (u : i < 81) : i.Coprime x :=
      (X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd l h; omega)).symm
    exact (sm (i:=3) (by decide) (by decide)).mul_left
      ((((((sm (i:=5) (by decide) (by decide)).mul_left ((sm (i:=13) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=19) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=23) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=31) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=79) (by decide) (by decide)).pow_left _))
  have sv : sig (3*N) = 6*D := by
    have base : sig 15 = 24 := by decide
    rw [show 3*N = 15*13^d*19^e*23^f*31^g*79^h by unfold N;ring]
    unfold D
    rw [sig_mul (show Nat.Coprime (15*13^d*19^e*23^f*31^g) (79^h) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15*13^d*19^e*23^f) (31^g) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15*13^d*19^e) (23^f) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15*13^d) (19^e) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15) (13^d) by apply Nat.Coprime.pow_right; exact (by decide)),
      base,
      sigSum (by norm_num : Nat.Prime 13),
      sigSum (by norm_num : Nat.Prime 19),
      sigSum (by norm_num : Nat.Prime 23),
      sigSum (by norm_num : Nat.Prime 31),
      sigSum (by norm_num : Nat.Prime 79)]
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
  have lim : 3*N*81^2 < 10^21 := lt_of_le_of_lt (Nat.mul_le_mul_left _ ml) top
  obtain ⟨ctrl,bar⟩ := cert lim dt
  have ab : N*(p^a*q^b) < D*(geomSum p a*geomSum q b) := by
    have huge : 2*(3*N*m) < sig (3*N*m) := by
      have up : 3*N*m < wt (3*N*m).properDivisors := hw.1
      unfold sig; rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
      unfold wt at up; clear * - up; omega
    rw [sys] at huge
    unfold m at huge
    nlinarith only [huge]
  have le := boundQ ctrl hp (by omega : p<q) ha hb dt df top ab 208691535 vl (by decide)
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
  let M := 13^(d-1)*19^(e-1)*23^(f-1)*31^(g-1)*79^(h-1)*m
  have en : 3*N*m = 208691535*M := by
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
      (bound_pwr (by norm_num : Nat.Prime 31) (by omega) _)) (bound_pwr (by norm_num : Nat.Prime 79) (by omega) _))
    (bound_prod (bound_pwr P (by omega) _) (bound_pwr Q le _))
  have dp : p ∣ M := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self _ ha.ne') _) _
  have cp {x : ℕ} (X : x.Prime) (lo : 5 < x) : x.Coprime 5 :=
    X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide : 0 < 5) h; omega)
  have co : (41738307*M).Coprime 5 := Nat.Coprime.mul_left (by decide)
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.pow_left _ (by decide)) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (((cp P (by omega)).pow_left _).mul_left ((cp Q (by omega)).pow_left _)))
  have rel : 208691535*M = 41738307*M*5 := by ring
  rw [rel] at ne mult
  refine concludeBand rel co (dvd_mul_of_dvd_left (by decide) _) bound small dp P.pos pw (by decide)
    coinsK certK start (by decide) initial (by decide) (by decide) ?_ hw defi
  intro E pos h6 lo hE
  have oddN : Odd (41738307*M) := (show Odd 41738307 by decide).mul
    (((((((show Odd 13 by decide).pow).mul (show Odd 19 by decide).pow).mul (show Odd 23 by decide).pow).mul
      (show Odd 31 by decide).pow).mul (show Odd 79 by decide).pow).mul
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
  closes [(3, 1, true), (5, 1, true), (13, 1, false), (19, 1, false), (23, 1, false), (31, 1, false), (79, 1, false)] 81 2 (10 ^ 21) := by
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
  have en : n = 15*13^e2*19^e3*23^e4*31^e5*79^e6*p^a*q^b := by simp [n]; ring
  rw [en] at top hw hd
  exact boxK p q P Q hp hq e2 e3 e4 e5 e6 a b he2 he3 he4 he5 he6 ha hb top hw hd

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1.H2 := caseK
