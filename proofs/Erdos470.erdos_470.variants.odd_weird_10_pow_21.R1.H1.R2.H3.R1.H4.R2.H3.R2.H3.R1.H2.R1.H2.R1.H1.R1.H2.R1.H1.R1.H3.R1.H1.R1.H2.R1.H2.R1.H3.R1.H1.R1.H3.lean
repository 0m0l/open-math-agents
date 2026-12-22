import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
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

private def limit (N D : ℕ) := max 63 (D/(N-D)+1)
private def withinRange (N D : ℕ) : Prop :=
  10^21 ≤ 3*N*63*(3000000*63) ∨ N≤D ∨
  let u := limit N D
  D*(u+1)*(3000000*63+1) ≤ N*u*(3000000*63) ∧
  (N*u^2 ≤ D*(1+u+u^2) ∨ D*(1+u+u^2)*(3000000*63+1) ≤ N*u^2*(3000000*63))

private instance (N D : ℕ) : Decidable (withinRange N D) := by unfold withinRange; infer_instance

set_option maxRecDepth 4500 in
private lemma boundQ {N D p q a b : ℕ} (ok : withinRange N D) (lo : 63 ≤ p) (pl : p<q)
    (aa : 0<a) (bb : 0<b) (dt : D<N) (defic : D*geomSum p a < N*p^a)
    (top : 3*N*(p^a*q^b)<10^21) (ab : N*(p^a*q^b)<D*(geomSum p a*geomSum q b))
    (B : ℕ) (low : B ≤ 3*N) (sz : 10^21 ≤ B*63^3*(3000000*63)) :
    q ≤ 3000000*p := by
  by_contra! h
  have tq : 3000000*63 ≤ q := by omega
  have pp : 63 ≤ p^a := lo.trans (Nat.le_self_pow aa.ne' p)
  have qq : 3000000*63 ≤ q^b := tq.trans (Nat.le_self_pow bb.ne' q)
  rcases ok with size|opp|checks
  · rw [mul_assoc] at size
    exact top.not_ge (size.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul pp qq)))
  · exact dt.not_ge opp
  have sm : a+b ≤ 3 := by
    by_contra! bad
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero bb.ne'
    have le : 63^3 ≤ p^a*q^k := by
      refine (Nat.pow_le_pow_right (by decide : 0<63) (show 3≤a+k by omega)).trans ?_
      rw [pow_add]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left lo _) (Nat.pow_le_pow_left (by omega) _)
    rw [pow_succ,← mul_assoc (p^a)]
      at top
    rw [← mul_assoc] at top
    exact top.not_ge (sz.trans (Nat.mul_le_mul (Nat.mul_le_mul low le) tq))
  have one : b=1 := by
    by_contra! hb
    have le : 63^3 ≤ p^a*q^(b-1) := by
      have l : 63^2 ≤ q^(b-1) :=
        le_trans (by rw [sq]; omega) (Nat.le_self_pow (by omega) q)
      rw [show 63^3=63*63^2 by decide]; exact Nat.mul_le_mul pp l
    conv_rhs at sz => rw [mul_assoc]
    have eq : q^b = q^(b-1)*q := by rw [← pow_succ,Nat.sub_add_cancel bb]
    rw [eq,← mul_assoc (p^a)] at top
    exact top.not_ge (sz.trans (Nat.mul_le_mul low (Nat.mul_le_mul le tq)))
  subst b
  norm_num [geomSum] at ab
  let u := limit N D
  have ul : 63 ≤ u := le_max_left _ _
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
  have upper : D*geomSum p a*(3000000*63+1) ≤ N*p^a*(3000000*63) := by
    have t : D*(u+1)*(3000000*63+1) ≤ N*u*(3000000*63) := checks.1
    rcases pu.eq_or_lt with eu|lu
    · rw [← eu] at defic ⊢
      rcases show a=1 ∨ a=2 by omega with rfl|rfl
      · simpa [geomSum,add_comm] using t
      · norm_num [geomSum] at defic ⊢
        exact checks.2.resolve_left defic.not_ge
    have rate := geomRate lu a
    have z := Nat.mul_le_mul_left (D*(3000000*63+1)) rate
    have w := Nat.mul_le_mul_right (p^a) t
    apply Nat.le_of_mul_le_mul_left _ (show 0<u by omega)
    nlinarith only [z,w]
  have z := Nat.mul_le_mul defic.le (show q-3000000*63 ≤ q-3000000*63 from le_rfl)
  have e := Nat.sub_add_cancel tq
  nlinarith only [ab,upper,z,congrArg (fun x => D*geomSum p a*x) e,congrArg (fun x => N*p^a*x) e]

private def barrier (N D a : ℕ) := ∀ p m v : ℕ,
    63 ≤ p → p.Prime → p ≤ m → D*geomSum p a < N*p^a →
    (∀ u : ℕ, u+1 ≤ p → u^2*(geomSum p a*v) ≤ (u+1)^2*(p^a*m)) →
    3*(N*p^a)*m < 10^21 → N*p^a*m+5 = D*geomSum p a*v → m < v ∧ v-m ∣ m-1 → False

private lemma block {N D a n : ℕ} (s : safe N D a 63 n)
    (cap : 10^21 ≤ 3*(N*(63+2*n)^a)*(63+2*n) ∨
      D*(63+2*n)^2 ≤ N*(62+2*n)^2) : barrier N D a := by
  intro p m v hp P pm df rt top eq ad
  have le : p < 63+2*n := by
    by_contra! h
    rcases cap with size|ratio
    · exact top.not_ge (size.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left N
        (Nat.pow_le_pow_left h _))) (h.trans pm)))
    · have b := rt (62+2*n) (by omega)
      rw [show 62+2*n+1 = 63+2*n by omega] at b
      have z := Nat.mul_le_mul_left D b
      have w := Nat.mul_le_mul_right (p^a*m) ratio
      have e := congrArg (fun x => (62+2*n)^2*x) eq
      have pos : 0 < (62+2*n)^2 := by positivity
      nlinarith only [z,w,e,pos]
  obtain ⟨k,hk⟩ := P.odd_of_ne_two (by omega)
  have bad := s (k-31) (by omega)
  rw [show 63+2*(k-31)=p by omega] at bad
  exact bad ⟨P,df,m,v,top,eq,ad⟩

private def shield (N D : ℕ) := D<N → withinRange N D ∧ ∀ a : ℕ, 0<a → a≤6 → barrier N D a

private lemma quick {N D : ℕ} (x : ℕ) (h : withinRange N D ∧
    (N≤D ∨ D*63^2≤N*62^2 ∨ (¬ x ∣ 5 ∧ x ∣ N ∧ x ∣ D) ∨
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
  | [] => 3*N*63^2 < 10^21 → shield N D
  | x::xs => ∀ e : ℕ, 1≤e → 0<x → certified (N*x^e) (D*geomSum x e) xs

private def above (N D x k : ℕ) (xs : List ℕ) :=
  ∀ e : ℕ, k≤e → 0<x → certified (N*x^e) (D*geomSum x e) xs

private lemma vacant {N D : ℕ} (xs : List ℕ) (size : 10^21 ≤ 3*N*63^2) : certified N D xs := by
  induction xs generalizing N D with
  | nil => exact fun h => False.elim (size.not_gt h)
  | cons x xs ih =>
    intro e h hx
    apply ih
    exact size.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (pow_pos hx e))))

private lemma capEnd {N D x k : ℕ} {xs : List ℕ} (size : 10^21 ≤ 3*(N*x^k)*63^2) :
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
private lemma z_1_1_1_1_11_63 : safe 91833365 89994240 1 63 19 :=
  scan_sound 91833365 89994240 1 63 [(3,0),(5,0),(1114519675,45),(3,0),(987846599,40),(778328233,37),(3,0),(7,0),(727416703,32),(3,0),(1370678507,29),(5,0),(3,0),(1450576793,26),(7,0),(3,0),(5,0),(131142097,21),(3,0)] (by decide)
private lemma b_1_1_1_1_11 : barrier 91833365 89994240 1 := block (n:=19) z_1_1_1_1_11_63 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_12_63 : safe 91833365 89994240 2 63 19 :=
  scan_sound 91833365 89994240 2 63 [(3,0),(5,0),(26180780905,0),(3,0),(85673980033,0),(66722036065,0),(3,0),(7,0),(77081869777,0),(3,0),(95,0),(5,0),(3,0),(56147627329,0),(7,0),(3,0),(5,0),(18167199601,0),(3,0)] (by decide)
private lemma b_1_1_1_1_12 : barrier 91833365 89994240 2 := block (n:=19) z_1_1_1_1_12_63 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_13_63 : safe 91833365 89994240 3 63 19 :=
  scan_sound 91833365 89994240 3 63 [(3,0),(5,0),(5437969267939,0),(3,0),(4267075361015,0),(65,0),(3,0),(7,0),(8530088682463,0),(3,0),(3445,0),(5,0),(3,0),(11691039581993,0),(7,0),(3,0),(5,0),(11733527566609,0),(3,0)] (by decide)
private lemma b_1_1_1_1_13 : barrier 91833365 89994240 3 := block (n:=19) z_1_1_1_1_13_63 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_14_63 : safe 91833365 89994240 4 63 19 :=
  scan_sound 91833365 89994240 4 63 [(3,0),(5,0),(116172689387233,0),(3,0),(136186621392337,0),(347962887359377,0),(3,0),(7,0),(182038541985649,0),(3,0),(54834821095969,0),(5,0),(3,0),(308257403700049,0),(7,0),(3,0),(5,0),(584988107298481,0),(3,0)] (by decide)
private lemma b_1_1_1_1_14 : barrier 91833365 89994240 4 := block (n:=19) z_1_1_1_1_14_63 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_15_63 : safe 91833365 89994240 5 63 19 :=
  scan_sound 91833365 89994240 5 63 [(3,0),(5,0),(11414153332579339,0),(3,0),(19854746929850663,0),(34287297652752649,0),(3,0),(7,0),(7783256450606143,0),(3,0),(95,0),(5,0),(3,0),(49037059281286073,0),(7,0),(3,0),(5,0),(10947801968250961,0),(3,0)] (by decide)
private lemma b_1_1_1_1_15 : barrier 91833365 89994240 5 := block (n:=19) z_1_1_1_1_15_63 (by decide)
private lemma b_1_1_1_1_16 : barrier 91833365 89994240 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_1_1_1 : certified 91833365 89994240 [] := by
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

private lemma row_1_1_1_1 : certified 1505465 1451520 [61] := branch (takeCase row_1_1_1_1_1 (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 31318821481 (by decide)) (takeCase (fun _ => quick 1911586863517 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 14207066756117365 (by decide)) (capEnd (by decide))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_11_63 : safe 4867168345 4771361280 1 63 20 :=
  scan_sound 4867168345 4771361280 1 63 [(3,0),(5,0),(53570808815,0),(3,0),(52810731403,0),(69142084901,0),(3,0),(7,0),(44757024611,0),(3,0),(78563476639,0),(5,0),(3,0),(69535750741,0),(7,0),(3,0),(5,0),(54690986669,0),(3,0),(28791027721,0)] (by decide)
private lemma b_1_1_1_2_11 : barrier 4867168345 4771361280 1 := block (n:=20) z_1_1_1_2_11_63 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_12_63 : safe 4867168345 4771361280 2 63 20 :=
  scan_sound 4867168345 4771361280 2 63 [(3,0),(5,0),(3199847752421,0),(3,0),(3831394255517,0),(1987532833277,0),(3,0),(7,0),(5376743164589,0),(3,0),(95,0),(5,0),(3,0),(2894306335325,0),(7,0),(3,0),(5,0),(8363874741197,0),(3,0),(5383608854741,0)] (by decide)
private lemma b_1_1_1_2_12 : barrier 4867168345 4771361280 2 := block (n:=20) z_1_1_1_2_12_63 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_13_63 : safe 4867168345 4771361280 3 63 20 :=
  scan_sound 4867168345 4771361280 3 63 [(3,0),(5,0),(236950475406263,0),(3,0),(96067958813179,0),(65,0),(3,0),(7,0),(144802774695491,0),(3,0),(3445,0),(5,0),(3,0),(53273664000421,0),(7,0),(3,0),(5,0),(568479891409133,0),(3,0),(509615677902769,0)] (by decide)
private lemma b_1_1_1_2_13 : barrier 4867168345 4771361280 3 := block (n:=20) z_1_1_1_2_13_63 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_14_63 : safe 4867168345 4771361280 4 63 20 :=
  scan_sound 4867168345 4771361280 4 63 [(3,0),(5,0),(6706071921567101,0),(3,0),(2213216916143789,0),(12522785088679277,0),(3,0),(7,0),(16186097911026125,0),(3,0),(10932547385249213,0),(5,0),(3,0),(28538884922137133,0),(7,0),(3,0),(5,0),(81294147008487437,0),(3,0),(3706420473119069,0)] (by decide)
private lemma b_1_1_1_2_14 : barrier 4867168345 4771361280 4 := block (n:=20) z_1_1_1_2_14_63 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_15_63 : safe 4867168345 4771361280 5 63 1 :=
  scan_sound 4867168345 4771361280 5 63 [(3,0)] (by decide)
private lemma b_1_1_1_2_15 : barrier 4867168345 4771361280 5 := block (n:=1) z_1_1_1_2_15_63 (by decide)
private lemma b_1_1_1_2_16 : barrier 4867168345 4771361280 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_1_2_1 : certified 4867168345 4771361280 [] := by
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

private lemma row_1_1_1_2 : certified 79789645 76957440 [61] := branch (takeCase row_1_1_1_2_1 (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 1645258523621 (by decide)) (takeCase (fun _ => quick 92734674027209 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))))

private lemma row_1_1_1_3 : certified 4228851185 4078771200 [61] := branch (takeCase (fun _ => quick 48851928313 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 52849794412273 (by decide)) (takeCase (fun _ => quick 11048721532384453 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_1_4 : certified 224129112805 216174900480 [61] := branch (takeCase (fun _ => quick 1348867158581 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 188239540055885 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_1_5 : certified 11878842978665 11457269752320 [61] := branch (takeCase (fun _ => quick 137259260118529 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_1_1_6 : certified 629578677869245 607235296899840 [61] := branch (takeCase (fun _ => quick 4458140892103709 (by decide)) (capEnd (by decide)))

private lemma row_1_1_1 : certified 28405 26880 [53, 61] := branch (takeCase row_1_1_1_1 (takeCase row_1_1_1_2 (takeCase row_1_1_1_3 (takeCase row_1_1_1_4 (takeCase row_1_1_1_5 (takeCase row_1_1_1_6 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_11_63 : safe 2112167395 2073617280 1 63 24 :=
  scan_sound 2112167395 2073617280 1 63 [(3,0),(5,0),(5855433533,0),(3,0),(14988254161,0),(2533593407,0),(3,0),(7,0),(395,0),(3,0),(22954520653,0),(5,0),(3,0),(5330666191,0),(7,0),(3,0),(5,0),(36820454231,0),(3,0),(9329082667,0),(65,0),(3,0),(12457073317,0),(22996093811,0)] (by decide)
private lemma b_1_1_2_1_11 : barrier 2112167395 2073617280 1 := block (n:=24) z_1_1_2_1_11_63 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_12_63 : safe 2112167395 2073617280 2 63 24 :=
  scan_sound 2112167395 2073617280 2 63 [(3,0),(5,0),(37839608831,0),(3,0),(657758062247,0),(752343055943,0),(3,0),(7,0),(395,0),(3,0),(95,0),(5,0),(3,0),(1024561966055,0),(7,0),(3,0),(5,0),(2262174433847,0),(3,0),(3450472442063,0),(742441025639,0),(3,0),(65,0),(3944135919839,0)] (by decide)
private lemma b_1_1_2_1_12 : barrier 2112167395 2073617280 2 := block (n:=24) z_1_1_2_1_12_63 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_13_63 : safe 2112167395 2073617280 3 63 24 :=
  scan_sound 2112167395 2073617280 3 63 [(3,0),(5,0),(103992130917653,0),(3,0),(3878663248417,0),(65,0),(3,0),(7,0),(395,0),(3,0),(3445,0),(5,0),(3,0),(260814593008831,0),(7,0),(3,0),(5,0),(45643966145303,0),(3,0),(262198955534755,0),(65,0),(3,0),(410540948032333,0),(65,0)] (by decide)
private lemma b_1_1_2_1_13 : barrier 2112167395 2073617280 3 := block (n:=24) z_1_1_2_1_13_63 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_14_63 : safe 2112167395 2073617280 4 63 24 :=
  scan_sound 2112167395 2073617280 4 63 [(3,0),(5,0),(1506502127395655,0),(3,0),(738772385449559,0),(8888020890762263,0),(3,0),(7,0),(395,0),(3,0),(15621790016654471,0),(5,0),(3,0),(9537283654373975,0),(7,0),(3,0),(5,0),(25237465012422263,0),(3,0),(9484445808388199,0),(8830192435387991,0),(3,0),(866885498149415,0),(21421209683526791,0)] (by decide)
private lemma b_1_1_2_1_14 : barrier 2112167395 2073617280 4 := block (n:=24) z_1_1_2_1_14_63 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_15_63 : safe 2112167395 2073617280 5 63 6 :=
  scan_sound 2112167395 2073617280 5 63 [(3,0),(5,0),(407801075375461421,0),(3,0),(115251073425679729,0),(52891751018026463,0)] (by decide)
private lemma b_1_1_2_1_15 : barrier 2112167395 2073617280 5 := block (n:=6) z_1_1_2_1_15_63 (by decide)
private lemma b_1_1_2_1_16 : barrier 2112167395 2073617280 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_2_1_1 : certified 2112167395 2073617280 [] := by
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

private lemma row_1_1_2_1 : certified 34625695 33445440 [61] := branch (takeCase row_1_1_2_1_1 (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 119568078719 (by decide)) (takeCase (fun _ => quick 76216286176619 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))))

private lemma row_1_1_2_2 : certified 1835161835 1773227680 [61] := branch (takeCase (fun _ => quick 12939188155 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 1493540398563 (by decide)) (takeCase (fun _ => quick 4012632535519743 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_2_3 : certified 97263577255 93981686400 [61] := branch (takeCase (fun _ => quick 661271156591 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 2404148521255991 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_2_4 : certified 5154969594515 4981029998560 [61] := branch (takeCase (fun _ => quick 46788923997395 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_1_2_5 : certified 273213388509295 263994590543040 [61] := branch (takeCase (fun _ => quick 2699123584741799 (by decide)) (capEnd (by decide)))

private lemma row_1_1_2 : certified 653315 619360 [53, 61] := branch (takeCase row_1_1_2_1 (takeCase row_1_1_2_2 (takeCase row_1_1_2_3 (takeCase row_1_1_2_4 (takeCase row_1_1_2_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_1_1_3_1 : certified 796390985 769305600 [61] := branch (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 3445 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_3_2 : certified 42208722205 40787443200 [61] := branch (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 3445 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_3_3 : certified 2237062276865 2161748736000 [61] := branch (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 3445 (by decide)) (capEnd (by decide))))

private lemma row_1_1_3_4 : certified 118564300673845 114572697254400 [61] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_1_1_3 : certified 15026245 14246400 [53, 61] := branch (takeCase row_1_1_3_1 (takeCase row_1_1_3_2 (takeCase row_1_1_3_3 (takeCase row_1_1_3_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_1_4_1 : certified 18316992655 17694089280 [61] := branch (takeCase (fun _ => quick 108953053319 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 745590012179855 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_4_2 : certified 970800610715 938114400160 [61] := branch (takeCase (fun _ => quick 7936958309003 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_1_4_3 : certified 51452432367895 49720390876800 [61] := branch (takeCase (fun _ => quick 474828958450559 (by decide)) (capEnd (by decide)))

private lemma row_1_1_4 : certified 345603635 327668320 [53, 61] := branch (takeCase row_1_1_4_1 (takeCase row_1_1_4_2 (takeCase row_1_1_4_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_1_5_1 : certified 421290831065 406964113920 [61] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_1_5_2 : certified 22328414046445 21576634410240 [61] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_1_5_3 : certified 1183405944461585 1143569160115200 [61] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_1_5 : certified 7948883605 7536372480 [53, 61] := branch (takeCase row_1_1_5_1 (takeCase row_1_1_5_2 (takeCase row_1_1_5_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_1_6_1 : certified 9689689114495 9360174680640 [61] := branch (takeCase (fun _ => quick 60300611747351 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_1_6_2 : certified 513553523068235 496262594642080 [61] := branch (takeCase (fun _ => quick 3986522211138011 (by decide)) (capEnd (by decide)))

private lemma row_1_1_6 : certified 182824322915 173336568160 [53, 61] := branch (takeCase row_1_1_6_1 (takeCase row_1_1_6_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_1_7_1 : certified 222862849633385 215284017715200 [61] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_1_1_7 : certified 4204959427045 3986741068800 [53, 61] := branch (takeCase row_1_1_7_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_1_8 : certified 96714066822035 91695044583520 [53, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_1_9 : certified 2224423536906805 2108986025422080 [53, 61] := branch (capEnd (by decide))

private lemma row_1_1_10 : certified 51161741348856515 48506678584708960 [53, 61] := branch (capEnd (by decide))

private lemma row_1_1 : certified 1235 1120 [23, 53, 61] := branch (takeCase row_1_1_1 (takeCase row_1_1_2 (takeCase row_1_1_3 (takeCase row_1_1_4 (takeCase row_1_1_5 (takeCase row_1_1_6 (takeCase row_1_1_7 (takeCase row_1_1_8 (takeCase row_1_1_9 (takeCase row_1_1_10 (capEnd (by decide))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_11_63 : safe 1744833935 1714390272 1 63 26 :=
  scan_sound 1744833935 1714390272 1 63 [(3,0),(5,0),(19287112441,0),(3,0),(86776125437,0),(55841182675,0),(3,0),(7,0),(15142160485,0),(3,0),(140161911497,0),(5,0),(3,0),(10281692963,0),(7,0),(3,0),(5,0),(52134407947,0),(3,0),(162846005327,0),(13,0),(3,0),(87574238273,0),(1474669303,0),(3,0),(19,0)] (by decide)
private lemma b_1_2_1_1_11 : barrier 1744833935 1714390272 1 := block (n:=26) z_1_2_1_1_11_63 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_12_63 : safe 1744833935 1714390272 2 63 26 :=
  scan_sound 1744833935 1714390272 2 63 [(3,0),(5,0),(7785794674963,0),(3,0),(2683011511195,0),(3565851260731,0),(3,0),(7,0),(8387162492683,0),(3,0),(19,0),(5,0),(3,0),(7565276750299,0),(7,0),(3,0),(5,0),(6485315879659,0),(3,0),(1071952013731,0),(6647451524443,0),(3,0),(13,0),(5663808495475,0),(3,0),(13,0)] (by decide)
private lemma b_1_2_1_1_12 : barrier 1744833935 1714390272 2 := block (n:=26) z_1_2_1_1_12_63 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_13_63 : safe 1744833935 1714390272 3 63 26 :=
  scan_sound 1744833935 1714390272 3 63 [(3,0),(5,0),(47835952056817,0),(3,0),(16989486733325,0),(65,0),(3,0),(7,0),(18543023414917,0),(3,0),(3445,0),(5,0),(3,0),(196619737418579,0),(7,0),(3,0),(5,0),(193462170710731,0),(3,0),(1003373017483367,0),(65,0),(3,0),(154636567873481,0),(65,0),(3,0),(95,0)] (by decide)
private lemma b_1_2_1_1_13 : barrier 1744833935 1714390272 3 := block (n:=26) z_1_2_1_1_13_63 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_14_63 : safe 1744833935 1714390272 4 63 26 :=
  scan_sound 1744833935 1714390272 4 63 [(3,0),(5,0),(31641590540693947,0),(3,0),(7394403638266891,0),(2814053820786763,0),(3,0),(7,0),(32279234610244843,0),(3,0),(6658124066641531,0),(5,0),(3,0),(75711788026480267,0),(7,0),(3,0),(5,0),(150589147231431595,0),(3,0),(8391399452784091,0),(18705783206375563,0),(3,0),(214374716094196123,0),(178141492753746811,0),(3,0),(37111979526836971,0)] (by decide)
private lemma b_1_2_1_1_14 : barrier 1744833935 1714390272 4 := block (n:=26) z_1_2_1_1_14_63 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_15_63 : safe 1744833935 1714390272 5 63 7 :=
  scan_sound 1744833935 1714390272 5 63 [(3,0),(5,0),(2227941744948255529,0),(3,0),(2307135919987696925,0),(3529557954286681075,0),(3,0)] (by decide)
private lemma b_1_2_1_1_15 : barrier 1744833935 1714390272 5 := block (n:=7) z_1_2_1_1_15_63 (by decide)
private lemma b_1_2_1_1_16 : barrier 1744833935 1714390272 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_2_1_1_1 : certified 1744833935 1714390272 [] := by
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

private lemma row_1_2_1_1 : certified 28603835 27651456 [61] := branch (takeCase row_1_2_1_1_1 (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 5827282915603 (by decide)) (takeCase (fun _ => quick 15489488703247 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide)))))))

private lemma row_1_2_1_2 : certified 1516003255 1466039232 [61] := branch (takeCase (fun _ => quick 8098108895 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 236328115681319 (by decide)) (takeCase (fun _ => quick 811083651976883 (by decide)) (capEnd (by decide))))))

private lemma row_1_2_1_3 : certified 80348172515 77700591360 [61] := branch (takeCase (fun _ => quick 392411518531 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 166754361512299 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_1_4 : certified 4258453143295 4118131854144 [61] := branch (takeCase (fun _ => quick 208837920977687 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide))))

private lemma row_1_2_1_5 : certified 225698016594635 218260988781696 [61] := branch (takeCase (fun _ => quick 9281039816211739 (by decide)) (capEnd (by decide)))

private lemma row_1_2_1 : certified 539695 512064 [53, 61] := branch (takeCase row_1_2_1_1 (takeCase row_1_2_1_2 (takeCase row_1_2_1_3 (takeCase row_1_2_1_4 (takeCase row_1_2_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_1_2_2_1 : certified 657888205 637135632 [61] := branch (takeCase (fun _ => quick 10858451405 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 135802533870053 (by decide)) (takeCase (fun _ => quick 855165058032281 (by decide)) (capEnd (by decide))))))

private lemma row_1_2_2_2 : certified 34868074865 33779987304 [61] := branch (takeCase (fun _ => quick 557903809177 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 1326738719000305 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_2_3 : certified 1848007967845 1790351125920 [61] := branch (takeCase (fun _ => quick 7836668709557 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_2_2_4 : certified 97944422295785 94888621472568 [61] := branch (takeCase (fun _ => quick 4616941197507937 (by decide)) (capEnd (by decide)))

private lemma row_1_2_2 : certified 12412985 11798808 [53, 61] := branch (takeCase row_1_2_2_1 (takeCase row_1_2_2_2 (takeCase row_1_2_2_3 (takeCase row_1_2_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_2_3_1 : certified 15131428715 14655271680 [61] := branch (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 3445 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_3_2 : certified 801965721895 777000792960 [61] := branch (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 3445 (by decide)) (capEnd (by decide))))

private lemma row_1_2_3_3 : certified 42504183260435 41181313420800 [61] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_1_2_3 : certified 285498655 271393920 [53, 61] := branch (takeCase row_1_2_3_1 (takeCase row_1_2_3_2 (takeCase row_1_2_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_2_4_1 : certified 348022860445 337072400784 [61] := branch (takeCase (fun _ => quick 577346581757 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 64563896068410965 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_4_2 : certified 18445211603585 17871079323048 [61] := branch (takeCase (fun _ => quick 1043986068274249 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide))))

private lemma row_1_2_4_3 : certified 977596214990005 947173446203040 [61] := branch (takeCase (fun _ => quick 763207959199781 (by decide)) (capEnd (by decide)))

private lemma row_1_2_4 : certified 6566469065 6242081496 [53, 61] := branch (takeCase row_1_2_4_1 (takeCase row_1_2_4_2 (takeCase row_1_2_4_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_2_5_1 : certified 8004525790235 7752666370176 [61] := branch (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide))))

private lemma row_1_2_5_2 : certified 424239866882455 411034885515072 [61] := branch (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide)))

private lemma row_1_2_5 : certified 151028788495 143567895744 [53, 61] := branch (takeCase row_1_2_5_1 (takeCase row_1_2_5_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_2_6_1 : certified 184104093175405 178311327666192 [61] := branch (takeCase (fun _ => quick 4992491669729741 (by decide)) (capEnd (by decide)))

private lemma row_1_2_6 : certified 3473662135385 3302061623448 [53, 61] := branch (takeCase row_1_2_6_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_2_7 : certified 79894229113855 75947417360640 [53, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_2_8 : certified 1837567269618665 1746790599316056 [53, 61] := branch (capEnd (by decide))

private lemma row_1_2_9 : certified 42264047201229295 40176183784290624 [53, 61] := branch (capEnd (by decide))

private lemma row_1_2 : certified 23465 21336 [23, 53, 61] := branch (takeCase row_1_2_1 (takeCase row_1_2_2 (takeCase row_1_2_3 (takeCase row_1_2_4 (takeCase row_1_2_5 (takeCase row_1_2_6 (takeCase row_1_2_7 (takeCase row_1_2_8 (takeCase row_1_2_9 (capEnd (by decide)))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_11_63 : safe 33151844765 32577914880 1 63 27 :=
  scan_sound 33151844765 32577914880 1 63 [(3,0),(5,0),(165246073411,0),(3,0),(46548056495,0),(320355325249,0),(3,0),(7,0),(354582312103,0),(3,0),(454303495475,0),(5,0),(3,0),(292778963633,0),(7,0),(3,0),(5,0),(234509398057,0),(3,0),(568031876693,0),(65,0),(3,0),(370671635675,0),(221125255693,0),(3,0),(95,0),(5,0)] (by decide)
private lemma b_1_3_1_1_11 : barrier 33151844765 32577914880 1 := block (n:=27) z_1_3_1_1_11_63 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_12_63 : safe 33151844765 32577914880 2 63 27 :=
  scan_sound 33151844765 32577914880 2 63 [(3,0),(5,0),(21179375248897,0),(3,0),(17616864829273,0),(32816864296249,0),(3,0),(7,0),(14638817650729,0),(3,0),(95,0),(5,0),(3,0),(12164735089177,0),(7,0),(3,0),(5,0),(19200011908297,0),(3,0),(60552033691441,0),(52612146738073,0),(3,0),(65,0),(60981608848417,0),(3,0),(65,0),(5,0)] (by decide)
private lemma b_1_3_1_1_12 : barrier 33151844765 32577914880 2 := block (n:=27) z_1_3_1_1_12_63 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_13_63 : safe 33151844765 32577914880 3 63 27 :=
  scan_sound 33151844765 32577914880 3 63 [(3,0),(5,0),(533663352714859,0),(3,0),(2136742930127711,0),(65,0),(3,0),(7,0),(450489447369223,0),(3,0),(3445,0),(5,0),(3,0),(3174786403291073,0),(7,0),(3,0),(5,0),(5896201769622889,0),(3,0),(2575893243936989,0),(65,0),(3,0),(2410002436564019,0),(65,0),(3,0),(95,0),(5,0)] (by decide)
private lemma b_1_3_1_1_13 : barrier 33151844765 32577914880 3 := block (n:=27) z_1_3_1_1_13_63 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_14_63 : safe 33151844765 32577914880 4 63 19 :=
  scan_sound 33151844765 32577914880 4 63 [(3,0),(5,0),(38339244994278073,0),(3,0),(3137265084809257,0),(77405995963223017,0),(3,0),(7,0),(239806721944351945,0),(3,0),(176742676391376889,0),(5,0),(3,0),(391840064232996265,0),(7,0),(3,0),(5,0),(198904160354300425,0),(3,0)] (by decide)
private lemma b_1_3_1_1_14 : barrier 33151844765 32577914880 4 := block (n:=19) z_1_3_1_1_14_63 (by decide)
private lemma b_1_3_1_1_15 : barrier 33151844765 32577914880 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_3_1_1_16 : barrier 33151844765 32577914880 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_3_1_1_1 : certified 33151844765 32577914880 [] := by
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

private lemma row_1_3_1_1 : certified 543472865 525450240 [61] := branch (takeCase row_1_3_1_1_1 (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 16667661879553 (by decide)) (takeCase (fun _ => quick 501636674246677 (by decide)) (capEnd (by decide))))))

private lemma row_1_3_1_2 : certified 28804061845 27858593280 [61] := branch (takeCase (fun _ => quick 242409570437 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 674148257775389 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_1_3 : certified 1526615277785 1476515174400 [61] := branch (takeCase (fun _ => quick 6873671511313 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_3_1_4 : certified 80910609722605 78255313973760 [61] := branch (takeCase (fun _ => quick 862953818756333 (by decide)) (capEnd (by decide)))

private lemma row_1_3_1 : certified 10254205 9730560 [53, 61] := branch (takeCase row_1_3_1_1 (takeCase row_1_3_1_2 (takeCase row_1_3_1_3 (takeCase row_1_3_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_3_2_1 : certified 12499875895 12107249280 [61] := branch (takeCase (fun _ => quick 86255546207 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 225485759147687 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_2_2 : certified 662493422435 641908420160 [61] := branch (takeCase (fun _ => quick 636348526019 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_3_2_3 : certified 35112151389055 34021370476800 [61] := branch (takeCase (fun _ => quick 187068395397911 (by decide)) (capEnd (by decide)))

private lemma row_1_3_2 : certified 235846715 224208320 [53, 61] := branch (takeCase row_1_3_2_1 (takeCase row_1_3_2_2 (takeCase row_1_3_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_3_3_1 : certified 287497145585 278488627200 [61] := branch (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 3445 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_3_2 : certified 15237348716005 14765054438400 [61] := branch (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 3445 (by decide)) (capEnd (by decide))))

private lemma row_1_3_3_3 : certified 807579481948265 782553042432000 [61] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_1_3_3 : certified 5424474445 5157196800 [53, 61] := branch (takeCase row_1_3_3_1 (takeCase row_1_3_3_2 (takeCase row_1_3_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_3_4_1 : certified 6612434348455 6405260319360 [61] := branch (takeCase (fun _ => quick 41734982588015 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_3_4_2 : certified 350459020468115 339597412857920 [61] := branch (takeCase (fun _ => quick 995045887905299 (by decide)) (capEnd (by decide)))

private lemma row_1_3_4 : certified 124762912235 118615931840 [53, 61] := branch (takeCase row_1_3_4_1 (takeCase row_1_3_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_3_5_1 : certified 152085990014465 147321009239040 [61] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_3_5 : certified 2869546981405 2728166837760 [53, 61] := branch (takeCase row_1_3_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_3_6 : certified 65999580572315 62747837673920 [53, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_3_7 : certified 1517990353163245 1443200266905600 [53, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_3_8 : certified 34913778122754635 33193606139234240 [53, 61] := branch (capEnd (by decide))

private lemma row_1_3 : certified 445835 405440 [23, 53, 61] := branch (takeCase row_1_3_1 (takeCase row_1_3_2 (takeCase row_1_3_3 (takeCase row_1_3_4 (takeCase row_1_3_5 (takeCase row_1_3_6 (takeCase row_1_3_7 (takeCase row_1_3_8 (capEnd (by decide))))))))))

private lemma row_1_4_1_1 : certified 10325984435 9983627136 [61] := branch (takeCase (fun _ => quick 245743220851 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 1056911679148315 (by decide)) (capEnd (by decide)))))

private lemma row_1_4_1_2 : certified 547277175055 529317120192 [61] := branch (takeCase (fun _ => quick 27001850472839 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide))))

private lemma row_1_4_1_3 : certified 29005690277915 28053992252160 [61] := branch (takeCase (fun _ => quick 45422207395531 (by decide)) (capEnd (by decide)))

private lemma row_1_4_1 : certified 194829895 184881984 [53, 61] := branch (takeCase row_1_4_1_1 (takeCase row_1_4_1_2 (takeCase row_1_4_1_3 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_4_2_1 : certified 237497642005 230039408592 [61] := branch (takeCase (fun _ => quick 8157288058277 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 32671472903194589 (by decide)) (capEnd (by decide)))))

private lemma row_1_4_2_2 : certified 12587375026265 12196348644424 [61] := branch (takeCase (fun _ => quick 389635225250161 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide))))

private lemma row_1_4_2_3 : certified 667130876392045 646410738143520 [61] := branch (takeCase (fun _ => quick 7892688752979629 (by decide)) (capEnd (by decide)))

private lemma row_1_4_2 : certified 4481087585 4259989048 [53, 61] := branch (takeCase row_1_4_2_1 (takeCase row_1_4_2_2 (takeCase row_1_4_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_4_3_1 : certified 5462445766115 5291322382080 [61] := branch (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 3445 (by decide)) (capEnd (by decide))))

private lemma row_1_4_3_2 : certified 289509625604095 280538073701760 [61] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_1_4_3 : certified 103065014455 97987451520 [53, 61] := branch (takeCase row_1_4_3_1 (takeCase row_1_4_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_4_4_1 : certified 125636252620645 121700830772304 [61] := branch (takeCase (fun _ => quick 4019709487270997 (by decide)) (capEnd (by decide)))

private lemma row_1_4_4 : certified 2370495332465 2253719088376 [53, 61] := branch (takeCase row_1_4_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_4_5 : certified 54521392646695 51835546736064 [53, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_4_6 : certified 1253992030873985 1192217582632888 [53, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_4_7 : certified 28841816710101655 27421004408259840 [53, 61] := branch (capEnd (by decide))

private lemma row_1_4 : certified 8470865 7703416 [23, 53, 61] := branch (takeCase row_1_4_1 (takeCase row_1_4_2 (takeCase row_1_4_3 (takeCase row_1_4_4 (takeCase row_1_4_5 (takeCase row_1_4_6 (takeCase row_1_4_7 (capEnd (by decide)))))))))

private lemma row_1_5_1_1 : certified 196193704265 189688988160 [61] := branch (takeCase (fun _ => quick 365220805921 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 7935951953084377 (by decide)) (capEnd (by decide)))))

private lemma row_1_5_1_2 : certified 10398266326045 10057029131520 [61] := branch (takeCase (fun _ => quick 64054721653949 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_5_1_3 : certified 551108115280385 533026056729600 [61] := branch (takeCase (fun _ => quick 5215829251909993 (by decide)) (capEnd (by decide)))

private lemma row_1_5_1 : certified 3701768005 3512759040 [53, 61] := branch (takeCase row_1_5_1_1 (takeCase row_1_5_1_2 (takeCase row_1_5_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_5_2_1 : certified 4512455198095 4370750435520 [61] := branch (takeCase (fun _ => quick 52453338105479 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_5_2_2 : certified 239160125499035 231730712905440 [61] := branch (takeCase (fun _ => quick 1915639216415371 (by decide)) (capEnd (by decide)))

private lemma row_1_5_2 : certified 85140664115 80939822880 [53, 61] := branch (takeCase row_1_5_2_1 (takeCase row_1_5_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_5_3_1 : certified 103786469556185 100535163724800 [61] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_1_5_3 : certified 1958235274645 1861762291200 [53, 61] := branch (takeCase row_1_5_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_5_4 : certified 45039411316835 42820679062560 [53, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_5_5 : certified 1035906460287205 984875764803840 [53, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_5_6 : certified 23825848586605715 22652142736853280 [53, 61] := branch (capEnd (by decide))

private lemma row_1_5 : certified 160946435 146364960 [23, 53, 61] := branch (takeCase row_1_5_1 (takeCase row_1_5_2 (takeCase row_1_5_3 (takeCase row_1_5_4 (takeCase row_1_5_5 (takeCase row_1_5_6 (capEnd (by decide))))))))

private lemma row_1_6_1_1 : certified 3727680381035 3604090847616 [61] := branch (takeCase (fun _ => quick 125532794001787 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide))))

private lemma row_1_6_1_2 : certified 197567060194855 191083557346752 [61] := branch (takeCase (fun _ => quick 7615329182439791 (by decide)) (capEnd (by decide)))

private lemma row_1_6_1 : certified 70333592095 66742423104 [53, 61] := branch (takeCase row_1_6_1_1 (takeCase row_1_6_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_6_2_1 : certified 85736648763805 83044259947152 [61] := branch (takeCase (fun _ => quick 1853403296479709 (by decide)) (capEnd (by decide)))

private lemma row_1_6_2 : certified 1617672618185 1537856665688 [53, 61] := branch (takeCase row_1_6_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_6_3 : certified 37206470218255 35373484245120 [53, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_6_4 : certified 855748815019865 813592918572056 [53, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_6_5 : certified 19682222745456895 18712639908091584 [53, 61] := branch (capEnd (by decide))

private lemma row_1_6 : certified 3057982265 2780934296 [23, 53, 61] := branch (takeCase row_1_6_1 (takeCase row_1_6_2 (takeCase row_1_6_3 (takeCase row_1_6_4 (takeCase row_1_6_5 (capEnd (by decide)))))))

private lemma row_1_7_1_1 : certified 70825927239665 68477726177280 [61] := branch (takeCase (fun _ => quick 69961281776377 (by decide)) (capEnd (by decide)))

private lemma row_1_7_1 : certified 1336338249805 1268106040320 [53, 61] := branch (takeCase row_1_7_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_7_2 : certified 30735779745515 29219276679040 [53, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_7_3 : certified 706922934146845 672096201369600 [53, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_7_4 : certified 16259227485377435 15458265469252480 [53, 61] := branch (capEnd (by decide))

private lemma row_1_7 : certified 58101663035 52837751680 [23, 53, 61] := branch (takeCase row_1_7_1 (takeCase row_1_7_2 (takeCase row_1_7_3 (takeCase row_1_7_4 (capEnd (by decide))))))

private lemma row_1_8_1_1 : certified 1345692617553635 1301076797440896 [61] := branch (takeCase (fun _ => quick 38155610318175043 (by decide)) (capEnd (by decide)))

private lemma row_1_8_1 : certified 25390426746295 24094014767424 [53, 61] := branch (takeCase row_1_8_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_8_2 : certified 583979815164785 555166256932728 [53, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_8_3 : certified 13431535748790055 12769827826734720 [53, 61] := branch (capEnd (by decide))

private lemma row_1_8 : certified 1103931597665 1003917281976 [23, 53, 61] := branch (takeCase row_1_8_1 (takeCase row_1_8_2 (takeCase row_1_8_3 (capEnd (by decide)))))

private lemma row_1_9_1 : certified 482418108179605 457786280582400 [53, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_9_2 : certified 11095616488130915 10548158881752800 [53, 61] := branch (capEnd (by decide))

private lemma row_1_9 : certified 20974700355635 19074428357600 [23, 53, 61] := branch (takeCase row_1_9_1 (takeCase row_1_9_2 (capEnd (by decide))))

private lemma row_1_10_1 : certified 9165944055412495 8697939331066944 [53, 61] := branch (capEnd (by decide))

private lemma row_1_10 : certified 398519306757065 362414138794456 [23, 53, 61] := branch (takeCase row_1_10_1 (capEnd (by decide)))

private lemma row_1_11 : certified 7571866828384235 6885868637094720 [23, 53, 61] := branch (capEnd (by decide))

private lemma row_1 : certified 65 56 [19, 23, 53, 61] := branch (takeCase row_1_1 (takeCase row_1_2 (takeCase row_1_3 (takeCase row_1_4 (takeCase row_1_5 (takeCase row_1_6 (takeCase row_1_7 (takeCase row_1_8 (takeCase row_1_9 (takeCase row_1_10 (takeCase row_1_11 (capEnd (by decide)))))))))))))

private lemma row_2_1_1_1 : certified 19571045 18973440 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (capEnd (by decide)))))))

private lemma row_2_1_1_2 : certified 1037265385 1005943680 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_1_3 : certified 54975065405 53315366400 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_1_4 : certified 2913678466465 2825714770560 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (capEnd (by decide))))

private lemma row_2_1_1_5 : certified 154424958722645 149762883191040 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))

private lemma row_2_1_1 : certified 369265 351360 [53, 61] := branch (takeCase row_2_1_1_1 (takeCase row_2_1_1_2 (takeCase row_2_1_1_3 (takeCase row_2_1_1_4 (takeCase row_2_1_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_2_1_2_1 : certified 450134035 437179680 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_2_2 : certified 23857103855 23178618960 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_2_3 : certified 1264426504315 1228474900800 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (capEnd (by decide))))

private lemma row_2_1_2_4 : certified 67014604728695 65109177838320 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))

private lemma row_2_1_2 : certified 8493095 8095920 [53, 61] := branch (takeCase row_2_1_2_1 (takeCase row_2_1_2_2 (takeCase row_2_1_2_3 (takeCase row_2_1_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_1_3_1 : certified 10353082805 10055923200 [61] := branch (takeCase (fun _ => quick 16165 (by decide)) (takeCase (fun _ => quick 210145 (by decide)) (takeCase (fun _ => quick 16165 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_3_2 : certified 548713388665 533150150400 [61] := branch (takeCase (fun _ => quick 16165 (by decide)) (takeCase (fun _ => quick 210145 (by decide)) (capEnd (by decide))))

private lemma row_2_1_3_3 : certified 29081809599245 28257144192000 [61] := branch (takeCase (fun _ => quick 16165 (by decide)) (capEnd (by decide)))

private lemma row_2_1_3 : certified 195341185 186220800 [53, 61] := branch (takeCase row_2_1_3_1 (takeCase row_2_1_3_2 (takeCase row_2_1_3_3 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_1_4_1 : certified 238120904515 231287024160 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_4_2 : certified 12620407939295 12262495373520 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (capEnd (by decide))))

private lemma row_2_1_4_3 : certified 668881620782635 649916537889600 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))

private lemma row_2_1_4 : certified 4492847255 4283093040 [53, 61] := branch (takeCase row_2_1_4_1 (takeCase row_2_1_4_2 (takeCase row_2_1_4_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_1_5_1 : certified 5476780803845 5319602346240 [61] := branch (takeCase (fun _ => quick 51545 (by decide)) (takeCase (fun _ => quick 51545 (by decide)) (capEnd (by decide))))

private lemma row_2_1_5_2 : certified 290269382603785 282037435505280 [61] := branch (takeCase (fun _ => quick 51545 (by decide)) (capEnd (by decide)))

private lemma row_2_1_5 : certified 103335486865 98511154560 [53, 61] := branch (takeCase row_2_1_5_1 (takeCase row_2_1_5_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_1_6_1 : certified 125965958488435 122350854754080 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))

private lemma row_2_1_6 : certified 2376716197895 2265756569520 [53, 61] := branch (takeCase row_2_1_6_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_1_7 : certified 54664472551585 52112401113600 [53, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_1_8 : certified 1257282868686455 1198585225627440 [53, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_1_9 : certified 28917505979788465 27567460189445760 [53, 61] := branch (capEnd (by decide))

private lemma row_2_1 : certified 16055 14640 [23, 53, 61] := branch (takeCase row_2_1_1 (takeCase row_2_1_2 (takeCase row_2_1_3 (takeCase row_2_1_4 (takeCase row_2_1_5 (takeCase row_2_1_6 (takeCase row_2_1_7 (takeCase row_2_1_8 (takeCase row_2_1_9 (capEnd (by decide)))))))))))

private lemma row_2_2_1_1 : certified 371849855 361444032 [61] := branch (takeCase (fun _ => quick 61 (by decide)) (takeCase (fun _ => quick 793 (by decide)) (takeCase (fun _ => quick 61 (by decide)) (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide))))))

private lemma row_2_2_1_2 : certified 19708042315 19163227104 [61] := branch (takeCase (fun _ => quick 61 (by decide)) (takeCase (fun _ => quick 793 (by decide)) (takeCase (fun _ => quick 61 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_1_3 : certified 1044526242695 1015657729920 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (capEnd (by decide))))

private lemma row_2_2_1_4 : certified 55359890862835 53829866379168 [61] := branch (takeCase (fun _ => quick 61 (by decide)) (capEnd (by decide)))

private lemma row_2_2_1 : certified 7016035 6693408 [53, 61] := branch (takeCase row_2_2_1_1 (takeCase row_2_2_1_2 (takeCase row_2_2_1_3 (takeCase row_2_2_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_2_2_1 : certified 8552546665 8328272904 [61] := branch (takeCase (fun _ => quick 61 (by decide)) (takeCase (fun _ => quick 793 (by decide)) (takeCase (fun _ => quick 61 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_2_2 : certified 453284973245 441552691188 [61] := branch (takeCase (fun _ => quick 61 (by decide)) (takeCase (fun _ => quick 793 (by decide)) (capEnd (by decide))))

private lemma row_2_2_2_3 : certified 24024103581985 23402446860240 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))

private lemma row_2_2_2_4 : certified 1273277489845205 1240329837819996 [61] := branch (takeCase (fun _ => quick 61 (by decide)) (capEnd (by decide)))

private lemma row_2_2_2 : certified 161368805 154227276 [53, 61] := branch (takeCase row_2_2_2_1 (takeCase row_2_2_2_2 (takeCase row_2_2_2_3 (takeCase row_2_2_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_2_3_1 : certified 196708573295 191565336960 [61] := branch (takeCase (fun _ => quick 16165 (by decide)) (takeCase (fun _ => quick 210145 (by decide)) (takeCase (fun _ => quick 16165 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_3_2 : certified 10425554384635 10156510365120 [61] := branch (takeCase (fun _ => quick 16165 (by decide)) (takeCase (fun _ => quick 210145 (by decide)) (capEnd (by decide))))

private lemma row_2_2_3_3 : certified 552554382385655 538298596857600 [61] := branch (takeCase (fun _ => quick 16165 (by decide)) (capEnd (by decide)))

private lemma row_2_2_3 : certified 3711482515 3547506240 [53, 61] := branch (takeCase row_2_2_3_1 (takeCase row_2_2_3_2 (takeCase row_2_2_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_2_4_1 : certified 4524297185785 4406017810248 [61] := branch (takeCase (fun _ => quick 61 (by decide)) (takeCase (fun _ => quick 793 (by decide)) (capEnd (by decide))))

private lemma row_2_2_4_2 : certified 239787750846605 233600536865556 [61] := branch (takeCase (fun _ => quick 61 (by decide)) (capEnd (by decide)))

private lemma row_2_2_4 : certified 85364097845 81592922412 [53, 61] := branch (takeCase row_2_2_4_1 (takeCase row_2_2_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_2_5_1 : certified 104058835273055 101338424695872 [61] := branch (takeCase (fun _ => quick 10309 (by decide)) (capEnd (by decide)))

private lemma row_2_2_5 : certified 1963374250435 1876637494368 [53, 61] := branch (takeCase row_2_2_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_2_6 : certified 45157607760005 43162662649356 [53, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_2_7 : certified 1038624978480115 992741241214080 [53, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_2_8 : certified 23888374505042645 22833048548202732 [53, 61] := branch (capEnd (by decide))

private lemma row_2_2 : certified 305045 278892 [23, 53, 61] := branch (takeCase row_2_2_1 (takeCase row_2_2_2 (takeCase row_2_2_3 (takeCase row_2_2_4 (takeCase row_2_2_5 (takeCase row_2_2_6 (takeCase row_2_2_7 (takeCase row_2_2_8 (capEnd (by decide))))))))))

private lemma row_2_3_1_1 : certified 7065147245 6868385280 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))))

private lemma row_2_3_1_2 : certified 374452803985 364151612160 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (capEnd (by decide))))

private lemma row_2_3_1_3 : certified 19845998611205 19300162636800 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (capEnd (by decide))))

private lemma row_2_3_1_4 : certified 1051837926393865 1022908746942720 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))

private lemma row_2_3_1 : certified 133304665 127192320 [53, 61] := branch (takeCase row_2_3_1_1 (takeCase row_2_3_1_2 (takeCase row_2_3_1_3 (takeCase row_2_3_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_3_2_1 : certified 162498386635 158259044160 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))))

private lemma row_2_3_2_2 : certified 8612414491655 8390660063520 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (capEnd (by decide))))

private lemma row_2_3_2_3 : certified 456457968057715 444707914089600 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))

private lemma row_2_3_2 : certified 3066007295 2930723040 [53, 61] := branch (takeCase row_2_3_2_1 (takeCase row_2_3_2_2 (takeCase row_2_3_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_3_3_1 : certified 3737462892605 3640244198400 [61] := branch (takeCase (fun _ => quick 16165 (by decide)) (takeCase (fun _ => quick 210145 (by decide)) (capEnd (by decide))))

private lemma row_2_3_3_2 : certified 198085533308065 193000354444800 [61] := branch (takeCase (fun _ => quick 16165 (by decide)) (capEnd (by decide)))

private lemma row_2_3_3 : certified 70518167785 67411929600 [53, 61] := branch (takeCase row_2_3_3_1 (takeCase row_2_3_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_3_4_1 : certified 85961646529915 83725902745920 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))

private lemma row_2_3_4 : certified 1621917859055 1550479680480 [53, 61] := branch (takeCase row_2_3_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_3_5 : certified 37304110758265 35661037950720 [53, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_3_6 : certified 857994547440095 820203878166240 [53, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_3_7 : certified 19733874591122185 18864689203123200 [53, 61] := branch (capEnd (by decide))

private lemma row_2_3 : certified 5795855 5299680 [23, 53, 61] := branch (takeCase row_2_3_1 (takeCase row_2_3_2 (takeCase row_2_3_3 (takeCase row_2_3_4 (takeCase row_2_3_5 (takeCase row_2_3_6 (takeCase row_2_3_7 (capEnd (by decide)))))))))

private lemma row_2_4_1_1 : certified 134237797655 130500268992 [61] := branch (takeCase (fun _ => quick 61 (by decide)) (takeCase (fun _ => quick 793 (by decide)) (takeCase (fun _ => quick 61 (by decide)) (capEnd (by decide)))))

private lemma row_2_4_1_2 : certified 7114603275715 6918930928224 [61] := branch (takeCase (fun _ => quick 61 (by decide)) (takeCase (fun _ => quick 793 (by decide)) (capEnd (by decide))))

private lemma row_2_4_1_3 : certified 377073973612895 366705755867520 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))

private lemma row_2_4_1 : certified 2532788635 2416671648 [53, 61] := branch (takeCase row_2_4_1_1 (takeCase row_2_4_1_2 (takeCase row_2_4_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_4_2_1 : certified 3087469346065 3006943698024 [61] := branch (takeCase (fun _ => quick 61 (by decide)) (takeCase (fun _ => quick 793 (by decide)) (capEnd (by decide))))

private lemma row_2_4_2_2 : certified 163635875341445 159423700137828 [61] := branch (takeCase (fun _ => quick 61 (by decide)) (capEnd (by decide)))

private lemma row_2_4_2 : certified 58254138605 55684142556 [53, 61] := branch (takeCase row_2_4_2_1 (takeCase row_2_4_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_4_3_1 : certified 71011794959495 69165142565760 [61] := branch (takeCase (fun _ => quick 16165 (by decide)) (capEnd (by decide)))

private lemma row_2_4_3 : certified 1339845187915 1280835973440 [53, 61] := branch (takeCase row_2_4_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_4_4 : certified 30816439322045 29459328083772 [53, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_4_5 : certified 708778104407035 677564646621408 [53, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_4_6 : certified 16301896401361805 15583986972987036 [53, 61] := branch (capEnd (by decide))

private lemma row_2_4 : certified 110121245 100694652 [23, 53, 61] := branch (takeCase row_2_4_1 (takeCase row_2_4_2 (takeCase row_2_4_3 (takeCase row_2_4_4 (takeCase row_2_4_5 (takeCase row_2_4_6 (capEnd (by decide))))))))

private lemma row_2_5_1_1 : certified 2550518155445 2479506059520 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (capEnd (by decide))))

private lemma row_2_5_1_2 : certified 135177462238585 131459737933440 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))

private lemma row_2_5_1 : certified 48122984065 45916778880 [53, 61] := branch (takeCase row_2_5_1_1 (takeCase row_2_5_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_5_2_1 : certified 58661917575235 57131952121440 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))

private lemma row_2_5_2 : certified 1106828633495 1057999113360 [53, 61] := branch (takeCase row_2_5_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_5_3_1 : certified 1349224104230405 1314138211545600 [61] := branch (takeCase (fun _ => quick 16165 (by decide)) (capEnd (by decide)))

private lemma row_2_5_3 : certified 25457058570385 24335892806400 [53, 61] := branch (takeCase row_2_5_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_5_4 : certified 585512347118855 559727447746320 [53, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_5_5 : certified 13466783983733665 12873733211364480 [53, 61] := branch (capEnd (by decide))

private lemma row_2_5 : certified 2092303655 1913199120 [23, 53, 61] := branch (takeCase row_2_5_1 (takeCase row_2_5_2 (takeCase row_2_5_3 (takeCase row_2_5_4 (takeCase row_2_5_5 (capEnd (by decide)))))))

private lemma row_2_6_1_1 : certified 48459844953455 47110616079552 [61] := branch (takeCase (fun _ => quick 61 (by decide)) (capEnd (by decide)))

private lemma row_2_6_1 : certified 914336697235 872418816288 [53, 61] := branch (takeCase row_2_6_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_6_2_1 : certified 1114576433929465 1085507112166344 [61] := branch (takeCase (fun _ => quick 61 (by decide)) (capEnd (by decide)))

private lemma row_2_6_2 : certified 21029744036405 20101983558636 [53, 61] := branch (takeCase row_2_6_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_6_3 : certified 483684112837315 462381972632640 [53, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_6_4 : certified 11124734595258245 10634821721334732 [53, 61] := branch (capEnd (by decide))

private lemma row_2_6 : certified 39753769445 36350784012 [23, 53, 61] := branch (takeCase row_2_6_1 (takeCase row_2_6_2 (takeCase row_2_6_3 (takeCase row_2_6_4 (capEnd (by decide))))))

private lemma row_2_7_1_1 : certified 920737054115645 895101706460160 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))

private lemma row_2_7_1 : certified 17372397247465 16575957527040 [53, 61] := branch (takeCase row_2_7_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_7_2 : certified 399565136691695 381937688018880 [53, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_7_3 : certified 9189998143908985 8785257489331200 [53, 61] := branch (capEnd (by decide))

private lemma row_2_7 : certified 755321619455 690664896960 [23, 53, 61] := branch (takeCase row_2_7_1 (takeCase row_2_7_2 (takeCase row_2_7_3 (capEnd (by decide)))))

private lemma row_2_8_1 : certified 330075547701835 314943193031328 [53, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_8_2 : certified 7591737597142205 7256816072763516 [53, 61] := branch (capEnd (by decide))

private lemma row_2_8 : certified 14351110769645 13122633042972 [23, 53, 61] := branch (takeCase row_2_8_1 (takeCase row_2_8_2 (capEnd (by decide))))

private lemma row_2_9_1 : certified 6271435406334865 5983920667612800 [53, 61] := branch (capEnd (by decide))

private lemma row_2_9 : certified 272671104623255 249330027817200 [23, 53, 61] := branch (takeCase row_2_9_1 (capEnd (by decide)))

private lemma row_2_10 : certified 5180750987841845 4737270528527532 [23, 53, 61] := branch (capEnd (by decide))

private lemma row_2 : certified 845 732 [19, 23, 53, 61] := branch (takeCase row_2_1 (takeCase row_2_2 (takeCase row_2_3 (takeCase row_2_4 (takeCase row_2_5 (takeCase row_2_6 (takeCase row_2_7 (takeCase row_2_8 (takeCase row_2_9 (takeCase row_2_10 (capEnd (by decide))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_63 : safe 15519838685 15299020800 1 63 39 :=
  scan_sound 15519838685 15299020800 1 63 [(3,0),(5,0),(0,0),(3,0),(215388793583,0),(193392322561,0),(3,0),(7,0),(125719334887,0),(3,0),(239103529331,0),(5,0),(3,0),(42490124657,0),(7,0),(3,0),(5,0),(154690543849,0),(3,0),(53982912533,0),(65,0),(3,0),(88359794459,0),(155963073997,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(108656849719,0),(3,0),(377965298243,0),(7,0),(3,0),(115,0),(152019501307,0)] (by decide)
private lemma b_3_1_1_1_11 : barrier 15519838685 15299020800 1 := block (n:=39) z_3_1_1_1_11_63 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_63 : safe 15519838685 15299020800 2 63 39 :=
  scan_sound 15519838685 15299020800 2 63 [(3,0),(5,0),(0,0),(3,0),(4259393614873,0),(4302889593337,0),(3,0),(7,0),(986693396713,0),(3,0),(95,0),(5,0),(3,0),(14987432572633,0),(7,0),(3,0),(5,0),(3799064065417,0),(3,0),(8394910279153,0),(32734349017177,0),(3,0),(65,0),(22082212822753,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(16330211207497,0),(3,0),(11161664000833,0),(7,0),(3,0),(6723113062777,0),(65,0)] (by decide)
private lemma b_3_1_1_1_12 : barrier 15519838685 15299020800 2 := block (n:=39) z_3_1_1_1_12_63 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_13_63 : safe 15519838685 15299020800 3 63 39 :=
  scan_sound 15519838685 15299020800 3 63 [(3,0),(5,0),(0,0),(3,0),(1088035203068063,0),(65,0),(3,0),(7,0),(250488600571207,0),(3,0),(3445,0),(5,0),(3,0),(721972177023617,0),(7,0),(3,0),(5,0),(2703313462300201,0),(3,0),(1929749792936093,0),(65,0),(3,0),(1296018714935411,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(6263687173925431,0),(3,0),(3812445977752043,0),(7,0),(3,0),(115,0),(6944602911637267,0)] (by decide)
private lemma b_3_1_1_1_13 : barrier 15519838685 15299020800 3 := block (n:=39) z_3_1_1_1_13_63 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_14_63 : safe 15519838685 15299020800 4 63 27 :=
  scan_sound 15519838685 15299020800 4 63 [(3,0),(5,0),(0,0),(3,0),(20811099307520233,0),(80159785651743913,0),(3,0),(7,0),(98802297740539273,0),(3,0),(137371330471482553,0),(5,0),(3,0),(158114605381017193,0),(7,0),(3,0),(5,0),(42035547732193993,0),(3,0),(63156177553702873,0),(135675283142326633,0),(3,0),(211312826872416793,0),(361602399596281273,0),(3,0),(322373578896790153,0),(5,0)] (by decide)
private lemma b_3_1_1_1_14 : barrier 15519838685 15299020800 4 := block (n:=27) z_3_1_1_1_14_63 (by decide)
private lemma b_3_1_1_1_15 : barrier 15519838685 15299020800 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_3_1_1_1_16 : barrier 15519838685 15299020800 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_3_1_1_1_1 : certified 15519838685 15299020800 [] := by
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

private lemma row_3_1_1_1 : certified 254423585 246758400 [61] := branch (takeCase row_3_1_1_1_1 (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 10616191507393 (by decide)) (takeCase (fun _ => quick 469063529662933 (by decide)) (capEnd (by decide))))))

private lemma row_3_1_1_2 : certified 13484450005 13082764800 [61] := branch (takeCase (fun _ => quick 84784758341 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 446380792020701 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_1_3 : certified 714675850265 693391104000 [61] := branch (takeCase (fun _ => quick 3151909714897 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_3_1_1_4 : certified 37877820064045 36749733081600 [61] := branch (takeCase (fun _ => quick 192088974099629 (by decide)) (capEnd (by decide)))

private lemma row_3_1_1 : certified 4800445 4569600 [53, 61] := branch (takeCase row_3_1_1_1 (takeCase row_3_1_1_2 (takeCase row_3_1_1_3 (takeCase row_3_1_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_3_1_2_1 : certified 5851742455 5685724800 [61] := branch (takeCase (fun _ => quick 3739788191 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 145501057813991 (by decide)) (takeCase (fun _ => quick 11885738824022771 (by decide)) (capEnd (by decide))))))

private lemma row_3_1_2_2 : certified 310142350115 301448705600 [61] := branch (takeCase (fun _ => quick 1360861977347 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 13614892640653867 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_2_3 : certified 16437544556095 15976886688000 [61] := branch (takeCase (fun _ => quick 100198400433239 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_3_1_2_4 : certified 871189861473035 846775099755200 [61] := branch (takeCase (fun _ => quick 5191076008203483 (by decide)) (capEnd (by decide)))

private lemma row_3_1_2 : certified 110410235 105291200 [53, 61] := branch (takeCase row_3_1_2_1 (takeCase row_3_1_2_2 (takeCase row_3_1_2_3 (takeCase row_3_1_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_3_1_3_1 : certified 134590076465 130781952000 [61] := branch (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 3445 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_3_2 : certified 7133274052645 6933865344000 [61] := branch (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 3445 (by decide)) (capEnd (by decide))))

private lemma row_3_1_3_3 : certified 378063524790185 367497285120000 [61] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_3_1_3 : certified 2539435405 2421888000 [53, 61] := branch (takeCase row_3_1_3_1 (takeCase row_3_1_3_2 (takeCase row_3_1_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_1_4_1 : certified 3095571758695 3007995177600 [61] := branch (takeCase (fun _ => quick 34853854503599 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_3_1_4_2 : certified 164065303210835 159479448027200 [61] := branch (takeCase (fun _ => quick 1852386598105683 (by decide)) (capEnd (by decide)))

private lemma row_3_1_4 : certified 58407014315 55703614400 [53, 61] := branch (takeCase row_3_1_4_1 (takeCase row_3_1_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_1_5_1 : certified 71198150449985 69183899366400 [61] := branch (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide)))

private lemma row_3_1_5 : certified 1343361329245 1281183321600 [53, 61] := branch (takeCase row_3_1_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_1_6 : certified 30897310572635 29467216587200 [53, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_1_7 : certified 710638143170605 677745981696000 [53, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_1_8 : certified 16344677292923915 15588157579198400 [53, 61] := branch (capEnd (by decide))

private lemma row_3_1 : certified 208715 190400 [23, 53, 61] := branch (takeCase row_3_1_1 (takeCase row_3_1_2 (takeCase row_3_1_3 (takeCase row_3_1_4 (takeCase row_3_1_5 (takeCase row_3_1_6 (takeCase row_3_1_7 (takeCase row_3_1_8 (capEnd (by decide))))))))))

private lemma row_3_2_1_1 : certified 4834048115 4700747520 [61] := branch (takeCase (fun _ => quick 48345386419 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 73925249480539 (by decide)) (takeCase (fun _ => quick 8245962191541367 (by decide)) (capEnd (by decide))))))

private lemma row_3_2_1_2 : certified 256204550095 249226669440 [61] := branch (takeCase (fun _ => quick 1222013304647 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 3290403208131407 (by decide)) (capEnd (by decide)))))

private lemma row_3_2_1_3 : certified 13578841155035 13209100531200 [61] := branch (takeCase (fun _ => quick 68067856086283 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_3_2_1_4 : certified 719678581216855 700082415204480 [61] := branch (takeCase (fun _ => quick 2713110840051263 (by decide)) (capEnd (by decide)))

private lemma row_3_2_1 : certified 91208455 87050880 [53, 61] := branch (takeCase row_3_2_1_1 (takeCase row_3_2_1_2 (takeCase row_3_2_1_3 (takeCase row_3_2_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_3_2_2_1 : certified 111183106645 108313057440 [61] := branch (takeCase (fun _ => quick 623220599621 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 1011729586792541 (by decide)) (capEnd (by decide)))))

private lemma row_3_2_2_2 : certified 5892704652185 5742597841680 [61] := branch (takeCase (fun _ => quick 39635021695249 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_3_2_2_3 : certified 312313346565805 304359691406400 [61] := branch (takeCase (fun _ => quick 1972331071273901 (by decide)) (capEnd (by decide)))

private lemma row_3_2_2 : certified 2097794465 2005797360 [53, 61] := branch (takeCase row_3_2_2_1 (takeCase row_3_2_2_2 (takeCase row_3_2_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_2_3_1 : certified 2557211452835 2491396185600 [61] := branch (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 3445 (by decide)) (capEnd (by decide))))

private lemma row_3_2_3_2 : certified 135532207000255 132090134803200 [61] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_3_2_3 : certified 48249272695 46136966400 [53, 61] := branch (takeCase row_3_2_3_1 (takeCase row_3_2_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_2_4_1 : certified 58815863415205 57302308133280 [61] := branch (takeCase (fun _ => quick 196869654399797 (by decide)) (capEnd (by decide)))

private lemma row_3_2_4 : certified 1109733271985 1061153854320 [53, 61] := branch (takeCase row_3_2_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_2_5_1 : certified 1352764858549715 1317953282929920 [61] := branch (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide)))

private lemma row_3_2_5 : certified 25523865255655 24406542276480 [53, 61] := branch (takeCase row_3_2_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_2_6 : certified 587048900880065 561350475986160 [53, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_2_7 : certified 13502124720241495 12911060951308800 [53, 61] := branch (capEnd (by decide))

private lemma row_3_2 : certified 3965585 3627120 [23, 53, 61] := branch (takeCase row_3_2_1 (takeCase row_3_2_2 (takeCase row_3_2_3 (takeCase row_3_2_4 (takeCase row_3_2_5 (takeCase row_3_2_6 (takeCase row_3_2_7 (capEnd (by decide)))))))))

private lemma row_3_3_1_1 : certified 91846914185 89326540800 [61] := branch (takeCase (fun _ => quick 58957620193 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 1283249160955033 (by decide)) (capEnd (by decide)))))

private lemma row_3_3_1_2 : certified 4867886451805 4735960857600 [61] := branch (takeCase (fun _ => quick 33035527881341 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_3_3_1_3 : certified 257997981945665 251007579648000 [61] := branch (takeCase (fun _ => quick 2193845171380777 (by decide)) (capEnd (by decide)))

private lemma row_3_3_1 : certified 1732960645 1654195200 [53, 61] := branch (takeCase row_3_3_1_1 (takeCase row_3_3_1_2 (takeCase row_3_3_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_3_2_1 : certified 2112479026255 2058232377600 [61] := branch (takeCase (fun _ => quick 19940247281351 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_3_3_2_2 : certified 111961388391515 109124431427200 [61] := branch (takeCase (fun _ => quick 421347894439307 (by decide)) (capEnd (by decide)))

private lemma row_3_3_2 : certified 39858094835 38115414400 [53, 61] := branch (takeCase row_3_3_2_1 (takeCase row_3_3_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_3_3_1 : certified 48587017603865 47343066624000 [61] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_3_3_3 : certified 916736181205 876723456000 [53, 61] := branch (takeCase row_3_3_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_3_4_1 : certified 1117501404888895 1088894254291200 [61] := branch (takeCase (fun _ => quick 3813597838168919 (by decide)) (capEnd (by decide)))

private lemma row_3_3_4 : certified 21084932167715 20164708412800 [53, 61] := branch (takeCase row_3_3_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_3_5 : certified 484953439857445 463788362419200 [53, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_3_6 : certified 11153929116721235 10667132404566400 [53, 61] := branch (capEnd (by decide))

private lemma row_3_3 : certified 75346115 68924800 [23, 53, 61] := branch (takeCase row_3_3_1 (takeCase row_3_3_2 (takeCase row_3_3_3 (takeCase row_3_3_4 (takeCase row_3_3_5 (takeCase row_3_3_6 (capEnd (by decide))))))))

private lemma row_3_4_1_1 : certified 1745091369515 1697216613120 [61] := branch (takeCase (fun _ => quick 9015192537787 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_3_4_1_2 : certified 92489842584295 89983910432640 [61] := branch (takeCase (fun _ => quick 890897129765423 (by decide)) (capEnd (by decide)))

private lemma row_3_4_1 : certified 32926252255 31429937280 [53, 61] := branch (takeCase row_3_4_1_1 (takeCase row_3_4_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_4_2_1 : certified 40137101498845 39106699460640 [61] := branch (takeCase (fun _ => quick 38784726495677 (by decide)) (capEnd (by decide)))

private lemma row_3_4_2 : certified 757303801865 724198138160 [53, 61] := branch (takeCase row_3_4_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_4_3_1 : certified 923153334473435 899524804953600 [61] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_3_4_3 : certified 17417987442895 16657866758400 [53, 61] := branch (takeCase row_3_4_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_4_4 : certified 400613711186585 383132245023920 [53, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_4_5 : certified 9214115357291455 8812042945130880 [53, 61] := branch (capEnd (by decide))

private lemma row_3_4 : certified 1431576185 1309580720 [23, 53, 61] := branch (takeCase row_3_4_1 (takeCase row_3_4_2 (takeCase row_3_4_3 (takeCase row_3_4_4 (takeCase row_3_4_5 (capEnd (by decide)))))))

private lemma row_3_5_1_1 : certified 33156736020785 32247127987200 [61] := branch (takeCase (fun _ => quick 269023349274553 (by decide)) (capEnd (by decide)))

private lemma row_3_5_1 : certified 625598792845 597169036800 [53, 61] := branch (takeCase row_3_5_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_5_2_1 : certified 762604928478055 743027574038400 [61] := branch (takeCase (fun _ => quick 298555901541551 (by decide)) (capEnd (by decide)))

private lemma row_3_5_2 : certified 14388772235435 13759769889600 [53, 61] := branch (takeCase row_3_5_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_5_3 : certified 330941761415005 316499589504000 [53, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_5_4 : certified 7611660512545115 7279515440635200 [53, 61] := branch (capEnd (by decide))

private lemma row_3_5 : certified 27199947515 24882043200 [23, 53, 61] := branch (takeCase row_3_5_1 (takeCase row_3_5_2 (takeCase row_3_5_3 (takeCase row_3_5_4 (capEnd (by decide))))))

private lemma row_3_6_1_1 : certified 629977984394915 612695444094720 [61] := branch (takeCase (fun _ => quick 7253069274217603 (by decide)) (capEnd (by decide)))

private lemma row_3_6_1 : certified 11886377064055 11346211927680 [53, 61] := branch (takeCase row_3_6_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_6_2 : certified 273386672473265 261435633166960 [53, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_6_3 : certified 6287893466885095 6013492321670400 [53, 61] := branch (capEnd (by decide))

private lemma row_3_6 : certified 516799002785 472758830320 [23, 53, 61] := branch (takeCase row_3_6_1 (takeCase row_3_6_2 (takeCase row_3_6_3 (capEnd (by decide)))))

private lemma row_3_7_1 : certified 225841164217045 215578026854400 [53, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_7_2 : certified 5194346776992035 4967277035436800 [53, 61] := branch (capEnd (by decide))

private lemma row_3_7 : certified 9819181052915 8982417785600 [23, 53, 61] := branch (takeCase row_3_7_1 (takeCase row_3_7_2 (capEnd (by decide))))

private lemma row_3_8_1 : certified 4290982120123855 4095982510462080 [53, 61] := branch (capEnd (by decide))

private lemma row_3_8 : certified 186564440005385 170665937935920 [23, 53, 61] := branch (takeCase row_3_8_1 (capEnd (by decide)))

private lemma row_3_9_1 : certified 81528660282353245 77823667699008000 [53, 61] := branch (capEnd (by decide))

private lemma row_3_9 : certified 3544724360102315 3242652820792000 [23, 53, 61] := branch (takeCase row_3_9_1 (capEnd (by decide)))

private lemma row_3_10 : certified 67349762841943985 61610403595057520 [23, 53, 61] := branch (capEnd (by decide))

private lemma row_3 : certified 10985 9520 [19, 23, 53, 61] := branch (takeCase row_3_1 (takeCase row_3_2 (takeCase row_3_3 (takeCase row_3_4 (takeCase row_3_5 (takeCase row_3_6 (takeCase row_3_7 (takeCase row_3_8 (takeCase row_3_9 (takeCase row_3_10 (capEnd (by decide))))))))))))

private lemma row_4_1_1_1 : certified 3307506605 3207962880 [61] := branch (takeCase (fun _ => quick 36127555117 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 138746308183429 (by decide)) (takeCase (fun _ => quick 1161888657003241 (by decide)) (capEnd (by decide))))))

private lemma row_4_1_1_2 : certified 175297850065 170081439360 [61] := branch (takeCase (fun _ => quick 755463084569 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 6387514290604049 (by decide)) (capEnd (by decide)))))

private lemma row_4_1_1_3 : certified 9290786053445 9014375692800 [61] := branch (takeCase (fun _ => quick 110535090248149 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_4_1_1_4 : certified 492411660832585 477761971125120 [61] := branch (takeCase (fun _ => quick 4963238572476449 (by decide)) (capEnd (by decide)))

private lemma row_4_1_1 : certified 62405785 59406720 [53, 61] := branch (takeCase row_4_1_1_1 (takeCase row_4_1_1_2 (takeCase row_4_1_1_3 (takeCase row_4_1_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_4_1_2_1 : certified 76072651915 73916811360 [61] := branch (takeCase (fun _ => quick 611799690587 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 1346050781811395 (by decide)) (capEnd (by decide)))))

private lemma row_4_1_2_2 : certified 4031850551495 3918959831920 [61] := branch (takeCase (fun _ => quick 30781598498639 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_4_1_2_3 : certified 213688079229235 207706239921600 [61] := branch (takeCase (fun _ => quick 1541959425956723 (by decide)) (capEnd (by decide)))

private lemma row_4_1_2 : certified 1435333055 1368829840 [53, 61] := branch (takeCase row_4_1_2_1 (takeCase row_4_1_2_2 (takeCase row_4_1_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_1_3_1 : certified 1749670994045 1700220326400 [61] := branch (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 3445 (by decide)) (capEnd (by decide))))

private lemma row_4_1_3_2 : certified 92732562684385 90143162860800 [61] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_4_1_3 : certified 33012660265 31485561600 [53, 61] := branch (takeCase row_4_1_3_1 (takeCase row_4_1_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_1_4_1 : certified 40242432863035 39105201172320 [61] := branch (takeCase (fun _ => quick 297326190358379 (by decide)) (capEnd (by decide)))

private lemma row_4_1_4 : certified 759291186095 724170392080 [53, 61] := branch (takeCase row_4_1_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_1_5_1 : certified 925575955849805 899419760628480 [61] := branch (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide)))

private lemma row_4_1_5 : certified 17463697280185 16655921493120 [53, 61] := branch (takeCase row_4_1_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_1_6 : certified 401665037444255 383086196817040 [53, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_1_7 : certified 9238295861217865 8810982529267200 [53, 61] := branch (capEnd (by decide))

private lemma row_4_1 : certified 2713295 2475280 [23, 53, 61] := branch (takeCase row_4_1_1 (takeCase row_4_1_2 (takeCase row_4_1_3 (takeCase row_4_1_4 (takeCase row_4_1_5 (takeCase row_4_1_6 (takeCase row_4_1_7 (capEnd (by decide)))))))))

private lemma row_4_2_1_1 : certified 62842625495 61111692864 [61] := branch (takeCase (fun _ => quick 3673060402111 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 11397910009108999 (by decide)) (capEnd (by decide)))))

private lemma row_4_2_1_2 : certified 3330659151235 3240051419808 [61] := branch (takeCase (fun _ => quick 87341668872995 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide))))

private lemma row_4_2_1_3 : certified 176524935015455 171723856947840 [61] := branch (takeCase (fun _ => quick 1315388181712759 (by decide)) (capEnd (by decide)))

private lemma row_4_2_1 : certified 1185709915 1131698016 [53, 61] := branch (takeCase row_4_2_1_1 (takeCase row_4_2_1_2 (takeCase row_4_2_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_2_2_1 : certified 1445380386385 1408115256408 [61] := branch (takeCase (fun _ => quick 45317918017193 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide))))

private lemma row_4_2_2_2 : certified 76605160478405 74656184798076 [61] := branch (takeCase (fun _ => quick 912138835817173 (by decide)) (capEnd (by decide)))

private lemma row_4_2_2 : certified 27271328045 26076208452 [53, 61] := branch (takeCase row_4_2_2_1 (takeCase row_4_2_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_2_3_1 : certified 33243748886855 32389197217920 [61] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_4_2_3 : certified 627240545035 599799948480 [53, 61] := branch (takeCase row_4_2_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_2_4_1 : certified 764606224397665 744954082332696 [61] := branch (takeCase (fun _ => quick 12891139141271465 (by decide)) (capEnd (by decide)))

private lemma row_4_2_4 : certified 14426532535805 13795445969124 [53, 61] := branch (takeCase row_4_2_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_2_5 : certified 331810248323515 317295304443936 [53, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_2_6 : certified 7631635711440845 7297792049364612 [53, 61] := branch (capEnd (by decide))

private lemma row_4_2 : certified 51552605 47154084 [23, 53, 61] := branch (takeCase row_4_2_1 (takeCase row_4_2_2 (takeCase row_4_2_3 (takeCase row_4_2_4 (takeCase row_4_2_5 (takeCase row_4_2_6 (capEnd (by decide))))))))

private lemma row_4_3_1_1 : certified 1194009884405 1161282562560 [61] := branch (takeCase (fun _ => quick 4186895073829 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_4_3_1_2 : certified 63282523873465 61569481048320 [61] := branch (takeCase (fun _ => quick 203232357472817 (by decide)) (capEnd (by decide)))

private lemma row_4_3_1 : certified 22528488385 21505232640 [53, 61] := branch (takeCase row_4_3_1_1 (takeCase row_4_3_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_3_2_1 : certified 27462227341315 26757885712320 [61] := branch (takeCase (fun _ => quick 120755146255907 (by decide)) (capEnd (by decide)))

private lemma row_4_3_2 : certified 518155232855 495516402080 [53, 61] := branch (takeCase row_4_3_2_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_3_3_1 : certified 631631228850245 615479758156800 [61] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_4_3_3 : certified 11917570355665 11397773299200 [53, 61] := branch (takeCase row_4_3_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_3_4 : certified 274104118180295 262149681932960 [53, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_3_5 : certified 6304394718146785 6029443580509440 [53, 61] := branch (capEnd (by decide))

private lemma row_4_3 : certified 979499495 896051360 [23, 53, 61] := branch (takeCase row_4_3_1 (takeCase row_4_3_2 (takeCase row_4_3_3 (takeCase row_4_3_4 (takeCase row_4_3_5 (capEnd (by decide)))))))

private lemma row_4_4_1_1 : certified 22686187803695 22064529086784 [61] := branch (takeCase (fun _ => quick 1291804113674599 (by decide)) (capEnd (by decide)))

private lemma row_4_4_1_2 : certified 1202367953595835 1169828643990048 [61] := branch (takeCase (fun _ => quick 49037710622498027 (by decide)) (capEnd (by decide)))

private lemma row_4_4_1 : certified 428041279315 408602390496 [53, 61] := branch (takeCase row_4_4_1_1 (takeCase row_4_4_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_4_2_1 : certified 521782319484985 508403524374648 [61] := branch (takeCase (fun _ => quick 17758393183470785 (by decide)) (capEnd (by decide)))

private lemma row_4_4_2 : certified 9844949424245 9414880081012 [53, 61] := branch (takeCase row_4_4_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_4_3 : certified 226433836757635 216559266962880 [53, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_4_4 : certified 5207978245425605 4980880165245844 [53, 61] := branch (capEnd (by decide))

private lemma row_4_4 : certified 18610490405 17025099604 [23, 53, 61] := branch (takeCase row_4_4_1 (takeCase row_4_4_2 (takeCase row_4_4_3 (takeCase row_4_4_4 (capEnd (by decide))))))

private lemma row_4_5_1_1 : certified 431037568270205 419226213047040 [61] := branch (takeCase (fun _ => quick 1683349352428381 (by decide)) (capEnd (by decide)))

private lemma row_4_5_1 : certified 8132784306985 7763448389760 [53, 61] := branch (takeCase row_4_5_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_5_2 : certified 187054039060655 178882789980720 [53, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_5_3 : certified 4302242898395065 4114627646572800 [53, 61] := branch (capEnd (by decide))

private lemma row_4_5 : certified 353599317695 323477016240 [23, 53, 61] := branch (takeCase row_4_5_1 (takeCase row_4_5_2 (takeCase row_4_5_3 (capEnd (by decide)))))

private lemma row_4_6_1 : certified 154522901832715 147505522375776 [53, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_6_2 : certified 3554026742152445 3398773078075172 [53, 61] := branch (capEnd (by decide))

private lemma row_4_6_3 : certified 81742615069506235 78177926859161280 [53, 61] := branch (capEnd (by decide))

private lemma row_4_6 : certified 6718387036205 6146063432324 [23, 53, 61] := branch (takeCase row_4_6_1 (takeCase row_4_6_2 (takeCase row_4_6_3 (capEnd (by decide)))))

private lemma row_4_7_1 : certified 2935935134821585 2802604928110080 [53, 61] := branch (capEnd (by decide))

private lemma row_4_7_2 : certified 67526508100896455 64576688551869760 [53, 61] := branch (capEnd (by decide))

private lemma row_4_7 : certified 127649353687895 116775205337920 [23, 53, 61] := branch (takeCase row_4_7_1 (takeCase row_4_7_2 (capEnd (by decide))))

private lemma row_4_8_1 : certified 55782767561610115 53249493637061856 [53, 61] := branch (capEnd (by decide))

private lemma row_4_8 : certified 2425337720070005 2218728901544244 [23, 53, 61] := branch (takeCase row_4_8_1 (capEnd (by decide)))

private lemma row_4_9 : certified 46081416681330095 42155849129464400 [23, 53, 61] := branch (capEnd (by decide))

private lemma row_4 : certified 142805 123764 [19, 23, 53, 61] := branch (takeCase row_4_1 (takeCase row_4_2 (takeCase row_4_3 (takeCase row_4_4 (takeCase row_4_5 (takeCase row_4_6 (takeCase row_4_7 (takeCase row_4_8 (takeCase row_4_9 (capEnd (by decide)))))))))))

private lemma row_5_1_1_1 : certified 42997585865 41703621120 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))))

private lemma row_5_1_1_2 : certified 2278872050845 2211064208640 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (capEnd (by decide))))

private lemma row_5_1_1_3 : certified 120780218694785 117187175347200 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))

private lemma row_5_1_1 : certified 811275205 772289280 [53, 61] := branch (takeCase row_5_1_1_1 (takeCase row_5_1_1_2 (takeCase row_5_1_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_5_1_2_1 : certified 988944474895 960920936640 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (capEnd (by decide))))

private lemma row_5_1_2_2 : certified 52414057169435 50946604474080 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))

private lemma row_5_1_2 : certified 18659329715 17794832160 [53, 61] := branch (takeCase row_5_1_2_1 (takeCase row_5_1_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_1_3_1 : certified 22745722922585 22102919193600 [61] := branch (takeCase (fun _ => quick 16165 (by decide)) (capEnd (by decide)))

private lemma row_5_1_3_2 : certified 1205523314897005 1171864030579200 [61] := branch (takeCase (fun _ => quick 16165 (by decide)) (capEnd (by decide)))

private lemma row_5_1_3 : certified 429164583445 409313318400 [53, 61] := branch (takeCase row_5_1_3_1 (takeCase row_5_1_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_1_4_1 : certified 523151627219455 508368879103680 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))

private lemma row_5_1_4 : certified 9870785419235 9414238501920 [53, 61] := branch (takeCase row_5_1_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_1_5 : certified 227028064642405 216527517722880 [53, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_1_6 : certified 5221645486775315 4980132939804960 [53, 61] := branch (capEnd (by decide))

private lemma row_5_1 : certified 35272835 32178720 [23, 53, 61] := branch (takeCase row_5_1_1 (takeCase row_5_1_2 (takeCase row_5_1_3 (takeCase row_5_1_4 (takeCase row_5_1_5 (takeCase row_5_1_6 (capEnd (by decide))))))))

private lemma row_5_2_1_1 : certified 816954131435 794453982336 [61] := branch (takeCase (fun _ => quick 61 (by decide)) (takeCase (fun _ => quick 793 (by decide)) (capEnd (by decide))))

private lemma row_5_2_1_2 : certified 43298568966055 42120773174592 [61] := branch (takeCase (fun _ => quick 61 (by decide)) (capEnd (by decide)))

private lemma row_5_2_1 : certified 15414228895 14712110784 [53, 61] := branch (takeCase row_5_2_1_1 (takeCase row_5_2_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_2_2_1 : certified 18789945023005 18305543842992 [61] := branch (takeCase (fun _ => quick 61 (by decide)) (takeCase (fun _ => quick 793 (by decide)) (capEnd (by decide))))

private lemma row_5_2_2_2 : certified 995867086219265 970532815231224 [61] := branch (takeCase (fun _ => quick 61 (by decide)) (capEnd (by decide)))

private lemma row_5_2_2 : certified 354527264585 338991552648 [53, 61] := branch (takeCase row_5_2_2_1 (takeCase row_5_2_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_2_3_1 : certified 432168735529115 421060610638080 [61] := branch (takeCase (fun _ => quick 16165 (by decide)) (capEnd (by decide)))

private lemma row_5_2_3 : certified 8154127085455 7797418715520 [53, 61] := branch (takeCase row_5_2_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_2_4 : certified 187544922965465 179341243461576 [53, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_2_5 : certified 4313533228205695 4124849212620864 [53, 61] := branch (capEnd (by decide))

private lemma row_5_2 : certified 670183865 613004616 [23, 53, 61] := branch (takeCase row_5_2_1 (takeCase row_5_2_2 (takeCase row_5_2_3 (takeCase row_5_2_4 (takeCase row_5_2_5 (capEnd (by decide)))))))

private lemma row_5_3_1_1 : certified 15522128497265 15096710845440 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (capEnd (by decide))))

private lemma row_5_3_1_2 : certified 822672810355045 800405243527680 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))

private lemma row_5_3_1 : certified 292870349005 279568719360 [53, 61] := branch (takeCase row_5_3_1_1 (takeCase row_5_3_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_3_2_1 : certified 357008955437095 347853379063680 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))

private lemma row_5_3_2 : certified 6736018027115 6441729241920 [53, 61] := branch (takeCase row_5_3_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_3_3 : certified 154928414623645 148171421260800 [53, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_3_4 : certified 3563353536343835 3407954337695040 [53, 61] := branch (capEnd (by decide))

private lemma row_5_3_5 : certified 81957131335908205 78382961415682560 [53, 61] := branch (capEnd (by decide))

private lemma row_5_3 : certified 12733493435 11648696640 [23, 53, 61] := branch (takeCase row_5_3_1 (takeCase row_5_3_2 (takeCase row_5_3_3 (takeCase row_5_3_4 (takeCase row_5_3_5 (capEnd (by decide)))))))

private lemma row_5_4_1_1 : certified 294920441448035 286839591244416 [61] := branch (takeCase (fun _ => quick 61 (by decide)) (capEnd (by decide)))

private lemma row_5_4_1 : certified 5564536631095 5311844282304 [53, 61] := branch (takeCase row_5_4_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_4_2 : certified 127984342515185 122393745338088 [53, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_4_3 : certified 2943639877849255 2815277469621120 [53, 61] := branch (capEnd (by decide))

private lemma row_5_4_4 : certified 67703717190532865 64751603128130856 [53, 61] := branch (capEnd (by decide))

private lemma row_5_4 : certified 241936375265 221326845096 [23, 53, 61] := branch (takeCase row_5_4_1 (takeCase row_5_4_2 (takeCase row_5_4_3 (takeCase row_5_4_4 (capEnd (by decide))))))

private lemma row_5_5_1 : certified 105726195990805 100925079978240 [53, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_5_2 : certified 2431702507788515 2325482051165280 [53, 61] := branch (capEnd (by decide))

private lemma row_5_5_3 : certified 55929157679135845 53490292388467200 [53, 61] := branch (capEnd (by decide))

private lemma row_5_5 : certified 4596791130035 4205211665760 [23, 53, 61] := branch (takeCase row_5_5_1 (takeCase row_5_5_2 (takeCase row_5_5_3 (capEnd (by decide)))))

private lemma row_5_6_1 : certified 2008797723825295 1917576558201024 [53, 61] := branch (capEnd (by decide))

private lemma row_5_6_2 : certified 46202347647981785 44184159861881928 [53, 61] := branch (capEnd (by decide))

private lemma row_5_6 : certified 87339031470665 79899023258376 [23, 53, 61] := branch (takeCase row_5_6_1 (takeCase row_5_6_2 (capEnd (by decide))))

private lemma row_5_7_1 : certified 38167156752680605 36433954644433920 [53, 61] := branch (capEnd (by decide))

private lemma row_5_7 : certified 1659441597942635 1518081443518080 [23, 53, 61] := branch (takeCase row_5_7_1 (capEnd (by decide)))

private lemma row_5_8 : certified 31529390360910065 28843547428452456 [23, 53, 61] := branch (capEnd (by decide))

private lemma row_5 : certified 1856465 1608936 [19, 23, 53, 61] := branch (takeCase row_5_1 (takeCase row_5_2 (takeCase row_5_3 (takeCase row_5_4 (takeCase row_5_5 (takeCase row_5_6 (takeCase row_5_7 (takeCase row_5_8 (capEnd (by decide))))))))))

private lemma row_6_1_1_1 : certified 558968616245 542147178240 [61] := branch (takeCase (fun _ => quick 5200509744613 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_6_1_1_2 : certified 29625336660985 28743840209280 [61] := branch (takeCase (fun _ => quick 175475953410545 (by decide)) (capEnd (by decide)))

private lemma row_6_1_1 : certified 10546577665 10039762560 [53, 61] := branch (takeCase row_6_1_1_1 (takeCase row_6_1_1_2 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_6_1_2_1 : certified 12856278173635 12491974565280 [61] := branch (takeCase (fun _ => quick 506218494755 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_6_1_2_2 : certified 681382743202655 662305984822160 [61] := branch (takeCase (fun _ => quick 7497690939465015 (by decide)) (capEnd (by decide)))

private lemma row_6_1_2 : certified 242571286295 231332862320 [53, 61] := branch (takeCase row_6_1_2_1 (takeCase row_6_1_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_6_1_3_1 : certified 295694397993605 287338004467200 [61] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_6_1_3 : certified 5579139584785 5321074156800 [53, 61] := branch (takeCase row_6_1_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_1_4 : certified 128320210450055 122385123929840 [53, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_1_5 : certified 2951364840351265 2814858268709760 [53, 61] := branch (capEnd (by decide))

private lemma row_6_1_6 : certified 67881391328079095 64741740598647920 [53, 61] := branch (capEnd (by decide))

private lemma row_6_1 : certified 458546855 418323440 [23, 53, 61] := branch (takeCase row_6_1_1 (takeCase row_6_1_2 (takeCase row_6_1_3 (takeCase row_6_1_4 (takeCase row_6_1_5 (takeCase row_6_1_6 (capEnd (by decide))))))))

private lemma row_6_2_1_1 : certified 10620403708655 10327903745472 [61] := branch (takeCase (fun _ => quick 106066599357223 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide))))

private lemma row_6_2_1_2 : certified 562881396558715 547570155986784 [61] := branch (takeCase (fun _ => quick 12174536453279723 (by decide)) (capEnd (by decide)))

private lemma row_6_2_1 : certified 200384975635 191257476768 [53, 61] := branch (takeCase row_6_2_1_1 (takeCase row_6_2_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_6_2_2_1 : certified 244269285299065 237972115468584 [61] := branch (takeCase (fun _ => quick 13504903103899217 (by decide)) (capEnd (by decide)))

private lemma row_6_2_2 : certified 4608854439605 4406891027196 [53, 61] := branch (takeCase row_6_2_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_2_3 : certified 106003652110915 101366462687040 [53, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_2_4 : certified 2438083998551045 2331436610863452 [53, 61] := branch (capEnd (by decide))

private lemma row_6_2_5 : certified 56075931966674035 53623050018920928 [53, 61] := branch (capEnd (by decide))

private lemma row_6_2 : certified 8712390245 7969061532 [23, 53, 61] := branch (takeCase row_6_2_1 (takeCase row_6_2_2 (takeCase row_6_2_3 (takeCase row_6_2_4 (takeCase row_6_2_5 (capEnd (by decide)))))))

private lemma row_6_3_1_1 : certified 201787670464445 196257278522880 [61] := branch (takeCase (fun _ => quick 1426533086327581 (by decide)) (capEnd (by decide)))

private lemma row_6_3_1 : certified 3807314537065 3634394046720 [53, 61] := branch (takeCase row_6_3_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_3_2 : certified 87568234352495 83742496159840 [53, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_3_3 : certified 2014069390107385 1926228844761600 [53, 61] := branch (capEnd (by decide))

private lemma row_6_3_4 : certified 46323595972469855 44303414862602080 [53, 61] := branch (capEnd (by decide))

private lemma row_6_3 : certified 165535414655 151433085280 [23, 53, 61] := branch (takeCase row_6_3_1 (takeCase row_6_3_2 (takeCase row_6_3_3 (takeCase row_6_3_4 (capEnd (by decide))))))

private lemma row_6_4_1 : certified 72338976204235 69053988875808 [53, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_4_2 : certified 1663796452697405 1591118993680076 [53, 61] := branch (capEnd (by decide))

private lemma row_6_4_3 : certified 38267318412040315 36598614104178240 [53, 61] := branch (capEnd (by decide))

private lemma row_6_4 : certified 3145172878445 2877249536492 [23, 53, 61] := branch (takeCase row_6_4_1 (takeCase row_6_4_2 (takeCase row_6_4_3 (capEnd (by decide)))))

private lemma row_6_5_1 : certified 1374440547880465 1312026290628480 [53, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_5_2 : certified 31612132601250695 30231272446564560 [53, 61] := branch (capEnd (by decide))

private lemma row_6_5 : certified 59758284690455 54667762109520 [23, 53, 61] := branch (takeCase row_6_5_1 (takeCase row_6_5_2 (capEnd (by decide))))

private lemma row_6_6_1 : certified 26114370409728835 24928500023929248 [53, 61] := branch (capEnd (by decide))

private lemma row_6_6 : certified 1135407409118645 1038687500997052 [23, 53, 61] := branch (takeCase row_6_6_1 (capEnd (by decide)))

private lemma row_6_7 : certified 21572740773254255 19735062539860160 [23, 53, 61] := branch (capEnd (by decide))

private lemma row_6 : certified 24134045 20916172 [19, 23, 53, 61] := branch (takeCase row_6_1 (takeCase row_6_2 (takeCase row_6_3 (takeCase row_6_4 (takeCase row_6_5 (takeCase row_6_6 (takeCase row_6_7 (capEnd (by decide)))))))))

private lemma row_7_1_1_1 : certified 7266592011185 7047913420800 [61] := branch (takeCase (fun _ => quick 83328624046393 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_7_1_1_2 : certified 385129376592805 373669928217600 [61] := branch (takeCase (fun _ => quick 3917543644884341 (by decide)) (capEnd (by decide)))

private lemma row_7_1_1 : certified 137105509645 130516915200 [53, 61] := branch (takeCase row_7_1_1_1 (takeCase row_7_1_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_7_1_2_1 : certified 167131616257255 162395671737600 [61] := branch (takeCase (fun _ => quick 1536661617901871 (by decide)) (capEnd (by decide)))

private lemma row_7_1_2 : certified 3153426721835 3007327254400 [53, 61] := branch (takeCase row_7_1_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_7_1_3 : certified 72528814602205 69173965056000 [53, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_1_4 : certified 1668162735850715 1591006634492800 [53, 61] := branch (capEnd (by decide))

private lemma row_7_1_5 : certified 38367742924566445 36593158031539200 [53, 61] := branch (capEnd (by decide))

private lemma row_7_1 : certified 5961109115 5438204800 [23, 53, 61] := branch (takeCase row_7_1_1 (takeCase row_7_1_2 (takeCase row_7_1_3 (takeCase row_7_1_4 (takeCase row_7_1_5 (capEnd (by decide)))))))

private lemma row_7_2_1_1 : certified 138065248212515 134262750666240 [61] := branch (takeCase (fun _ => quick 1121650627945219 (by decide)) (capEnd (by decide)))

private lemma row_7_2_1 : certified 2605004683255 2486347234560 [53, 61] := branch (takeCase row_7_2_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_7_2_2 : certified 59915107714865 57289584196320 [53, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_2_3 : certified 1378047477441895 1317764034316800 [53, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_2_4 : certified 31695091981163585 30308676387087840 [53, 61] := branch (capEnd (by decide))

private lemma row_7_2 : certified 113261073185 103597801440 [23, 53, 61] := branch (takeCase row_7_2_1 (takeCase row_7_2_2 (takeCase row_7_2_3 (takeCase row_7_2_4 (capEnd (by decide))))))

private lemma row_7_3_1 : certified 49495088981845 47247123302400 [53, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_3_2 : certified 1138387046582435 1088652466092800 [53, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_3_3 : certified 26182902071396005 25040975350272000 [53, 61] := branch (capEnd (by decide))

private lemma row_7_3 : certified 2151960390515 1968630137600 [23, 53, 61] := branch (takeCase row_7_3_1 (takeCase row_7_3_2 (takeCase row_7_3_3 (capEnd (by decide)))))

private lemma row_7_4_1 : certified 940406690655055 897701868591360 [53, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_4_2 : certified 21629353885066265 20684547222125920 [53, 61] := branch (capEnd (by decide))

private lemma row_7_4 : certified 40887247419785 37404244524640 [23, 53, 61] := branch (takeCase row_7_4_1 (takeCase row_7_4_2 (capEnd (by decide))))

private lemma row_7_5_1 : certified 17867727122446045 17056342029081600 [53, 61] := branch (capEnd (by decide))

private lemma row_7_5 : certified 776857700975915 710680917878400 [23, 53, 61] := branch (takeCase row_7_5_1 (capEnd (by decide)))

private lemma row_7_6 : certified 14760296318542385 13502937711599840 [23, 53, 61] := branch (capEnd (by decide))

private lemma row_7 : certified 313742585 271910240 [19, 23, 53, 61] := branch (takeCase row_7_1 (takeCase row_7_2 (takeCase row_7_3 (takeCase row_7_4 (takeCase row_7_5 (takeCase row_7_6 (capEnd (by decide))))))))

private lemma row_8_1_1_1 : certified 94465696145405 91622874574080 [61] := branch (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))

private lemma row_8_1_1 : certified 1782371625385 1696719899520 [53, 61] := branch (takeCase row_8_1_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_8_1_2 : certified 40994547383855 39095254351440 [53, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_1_3 : certified 942874589828665 899261546745600 [53, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_1_4 : certified 21686115566059295 20683086271811280 [53, 61] := branch (capEnd (by decide))

private lemma row_8_1 : certified 77494418495 70696662480 [23, 53, 61] := branch (takeCase row_8_1_1 (takeCase row_8_1_2 (takeCase row_8_1_3 (takeCase row_8_1_4 (capEnd (by decide))))))

private lemma row_8_2_1 : certified 33865060882315 32322514085856 [53, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_2_2 : certified 778896400293245 744764595394932 [53, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_2_3 : certified 17914617206744635 17130932465503680 [53, 61] := branch (capEnd (by decide))

private lemma row_8_2 : certified 1472393951405 1346771420244 [23, 53, 61] := branch (takeCase row_8_2_1 (takeCase row_8_2_2 (takeCase row_8_2_3 (capEnd (by decide)))))

private lemma row_8_3_1 : certified 643436156763985 614212603626240 [53, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_3_2 : certified 14799031605571655 14152482075221280 [53, 61] := branch (capEnd (by decide))

private lemma row_8_3 : certified 27975485076695 25592191817760 [23, 53, 61] := branch (takeCase row_8_3_1 (takeCase row_8_3_2 (capEnd (by decide))))

private lemma row_8_4_1 : certified 12225286978515715 11670124304893536 [53, 61] := branch (capEnd (by decide))

private lemma row_8_4 : certified 531534216457205 486255179370564 [23, 53, 61] := branch (takeCase row_8_4_1 (capEnd (by decide)))

private lemma row_8_5 : certified 10099150112686895 9238851942873840 [23, 53, 61] := branch (capEnd (by decide))

private lemma row_8 : certified 4078653605 3534833124 [19, 23, 53, 61] := branch (takeCase row_8_1 (takeCase row_8_2 (takeCase row_8_3 (takeCase row_8_4 (takeCase row_8_5 (capEnd (by decide)))))))

private lemma row_9_1_1_1 : certified 1228054049890265 1191097369566720 [61] := branch (takeCase (fun _ => quick 13076576887167505 (by decide)) (capEnd (by decide)))

private lemma row_9_1_1 : certified 23170831130005 22057358695680 [53, 61] := branch (takeCase row_9_1_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_9_1_2 : certified 532929115990115 508238306612960 [53, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_9_1_3 : certified 12257369667772645 11690400108710400 [53, 61] := branch (capEnd (by decide))

private lemma row_9_1 : certified 1007427440435 919056612320 [23, 53, 61] := branch (takeCase row_9_1_1 (takeCase row_9_1_2 (takeCase row_9_1_3 (capEnd (by decide)))))

private lemma row_9_2_1 : certified 440245791470095 420192683152704 [53, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_9_2_2 : certified 10125653203812185 9681939740976888 [53, 61] := branch (capEnd (by decide))

private lemma row_9_2 : certified 19141121368265 17508028464696 [23, 53, 61] := branch (takeCase row_9_2_1 (takeCase row_9_2_2 (capEnd (by decide))))

private lemma row_9_3_1 : certified 8364670037931805 7984763847836160 [53, 61] := branch (capEnd (by decide))

private lemma row_9_3 : certified 363681305997035 332698493659840 [23, 53, 61] := branch (takeCase row_9_3_1 (capEnd (by decide)))

private lemma row_9_4 : certified 6909944813943665 6321317332367576 [23, 53, 61] := branch (capEnd (by decide))

private lemma row_9 : certified 53022496865 45952830616 [19, 23, 53, 61] := branch (takeCase row_9_1 (takeCase row_9_2 (takeCase row_9_3 (takeCase row_9_4 (capEnd (by decide))))))

private lemma row_10_1_1 : certified 301220804690065 286745663045760 [53, 61] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_10_1_2 : certified 6928078507871495 6607097986012720 [53, 61] := branch (capEnd (by decide))

private lemma row_10_1 : certified 13096556725655 11947735960240 [23, 53, 61] := branch (takeCase row_10_1_1 (takeCase row_10_1_2 (capEnd (by decide))))

private lemma row_10_2_1 : certified 5723195289111235 5462504881021728 [53, 61] := branch (capEnd (by decide))

private lemma row_10_2 : certified 248834577787445 227604370042572 [23, 53, 61] := branch (takeCase row_10_2_1 (capEnd (by decide)))

private lemma row_10_3 : certified 4727856977961455 4325080417606880 [23, 53, 61] := branch (capEnd (by decide))

private lemma row_10 : certified 689292459245 597386798012 [19, 23, 53, 61] := branch (takeCase row_10_1 (takeCase row_10_2 (takeCase row_10_3 (capEnd (by decide)))))

private lemma row_11_1_1 : certified 3915870460970845 3727693619596800 [53, 61] := branch (capEnd (by decide))

private lemma row_11_1 : certified 170255237433515 155320567483200 [23, 53, 61] := branch (takeCase row_11_1_1 (capEnd (by decide)))

private lemma row_11_2_1 : certified 74401538758446055 71012563453319040 [53, 61] := branch (capEnd (by decide))

private lemma row_11_2 : certified 3234849511236785 2958856810554960 [23, 53, 61] := branch (takeCase row_11_2_1 (capEnd (by decide)))

private lemma row_11_3 : certified 61462140713498915 56226045428918400 [23, 53, 61] := branch (capEnd (by decide))

private lemma row_11 : certified 8960801970185 7766028374160 [19, 23, 53, 61] := branch (takeCase row_11_1 (takeCase row_11_2 (takeCase row_11_3 (capEnd (by decide)))))

private lemma row_12_1_1 : certified 50906315992620985 48460017054760320 [53, 61] := branch (capEnd (by decide))

private lemma row_12_1 : certified 2213318086635695 2019167377281680 [23, 53, 61] := branch (takeCase row_12_1_1 (capEnd (by decide)))

private lemma row_12_2 : certified 42053043646078205 38465138537216004 [23, 53, 61] := branch (capEnd (by decide))

private lemma row_12 : certified 116490425612405 100958368864084 [19, 23, 53, 61] := branch (takeCase row_12_1 (takeCase row_12_2 (capEnd (by decide))))

private lemma row_13_1 : certified 28773135126264035 26249175904661920 [23, 53, 61] := branch (capEnd (by decide))

private lemma row_13 : certified 1514375532961265 1312458795233096 [19, 23, 53, 61] := branch (takeCase row_13_1 (capEnd (by decide)))

private lemma row_14 : certified 19686881928496445 17061964338030252 [19, 23, 53, 61] := branch (capEnd (by decide))

private lemma row : certified 5 4 [13, 19, 23, 53, 61] := branch (takeCase row_1 (takeCase row_2 (takeCase row_3 (takeCase row_4 (takeCase row_5 (takeCase row_6 (takeCase row_7 (takeCase row_8 (takeCase row_9 (takeCase row_10 (takeCase row_11 (takeCase row_12 (takeCase row_13 (takeCase row_14 (capEnd (by decide))))))))))))))))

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

private def start : Finset ℕ := {1,3,5,13,15,19,23,39,53}
private lemma initial : band start 50 := by
  intro i lo hi
  change i+50 ≤ 171 at hi
  have u : i ≤ 121 := by omega
  interval_cases i
  · exact ⟨{3,5,19,23},by decide,by decide⟩
  · exact ⟨{13,15,23},by decide,by decide⟩
  · exact ⟨{13,39},by decide,by decide⟩
  · exact ⟨{53},by decide,by decide⟩
  · exact ⟨{1,53},by decide,by decide⟩
  · exact ⟨{1,15,39},by decide,by decide⟩
  · exact ⟨{3,53},by decide,by decide⟩
  · exact ⟨{1,3,53},by decide,by decide⟩
  · exact ⟨{5,53},by decide,by decide⟩
  · exact ⟨{1,5,53},by decide,by decide⟩
  · exact ⟨{1,5,15,39},by decide,by decide⟩
  · exact ⟨{3,5,53},by decide,by decide⟩
  · exact ⟨{23,39},by decide,by decide⟩
  · exact ⟨{1,23,39},by decide,by decide⟩
  · exact ⟨{1,5,19,39},by decide,by decide⟩
  · exact ⟨{3,23,39},by decide,by decide⟩
  · exact ⟨{13,53},by decide,by decide⟩
  · exact ⟨{1,13,53},by decide,by decide⟩
  · exact ⟨{15,53},by decide,by decide⟩
  · exact ⟨{1,15,53},by decide,by decide⟩
  · exact ⟨{1,3,13,53},by decide,by decide⟩
  · exact ⟨{3,15,53},by decide,by decide⟩
  · exact ⟨{19,53},by decide,by decide⟩
  · exact ⟨{1,19,53},by decide,by decide⟩
  · exact ⟨{1,5,15,53},by decide,by decide⟩
  · exact ⟨{3,19,53},by decide,by decide⟩
  · exact ⟨{23,53},by decide,by decide⟩
  · exact ⟨{1,23,53},by decide,by decide⟩
  · exact ⟨{1,5,19,53},by decide,by decide⟩
  · exact ⟨{3,23,53},by decide,by decide⟩
  · exact ⟨{1,3,23,53},by decide,by decide⟩
  · exact ⟨{5,23,53},by decide,by decide⟩
  · exact ⟨{1,5,23,53},by decide,by decide⟩
  · exact ⟨{1,5,15,23,39},by decide,by decide⟩
  · exact ⟨{3,5,23,53},by decide,by decide⟩
  · exact ⟨{13,19,53},by decide,by decide⟩
  · exact ⟨{1,13,19,53},by decide,by decide⟩
  · exact ⟨{15,19,53},by decide,by decide⟩
  · exact ⟨{1,15,19,53},by decide,by decide⟩
  · exact ⟨{13,23,53},by decide,by decide⟩
  · exact ⟨{1,13,23,53},by decide,by decide⟩
  · exact ⟨{15,23,53},by decide,by decide⟩
  · exact ⟨{39,53},by decide,by decide⟩
  · exact ⟨{1,39,53},by decide,by decide⟩
  · exact ⟨{3,15,23,53},by decide,by decide⟩
  · exact ⟨{3,39,53},by decide,by decide⟩
  · exact ⟨{1,3,39,53},by decide,by decide⟩
  · exact ⟨{5,39,53},by decide,by decide⟩
  · exact ⟨{1,5,39,53},by decide,by decide⟩
  · exact ⟨{1,3,19,23,53},by decide,by decide⟩
  · exact ⟨{3,5,39,53},by decide,by decide⟩
  · exact ⟨{1,3,5,39,53},by decide,by decide⟩
  · exact ⟨{1,5,15,19,23,39},by decide,by decide⟩
  · exact ⟨{3,5,19,23,53},by decide,by decide⟩
  · exact ⟨{13,15,23,53},by decide,by decide⟩
  · exact ⟨{13,39,53},by decide,by decide⟩
  · exact ⟨{1,13,39,53},by decide,by decide⟩
  · exact ⟨{15,39,53},by decide,by decide⟩
  · exact ⟨{1,15,39,53},by decide,by decide⟩
  · exact ⟨{1,3,13,39,53},by decide,by decide⟩
  · exact ⟨{3,15,39,53},by decide,by decide⟩
  · exact ⟨{19,39,53},by decide,by decide⟩
  · exact ⟨{1,19,39,53},by decide,by decide⟩
  · exact ⟨{1,5,15,39,53},by decide,by decide⟩
  · exact ⟨{3,19,39,53},by decide,by decide⟩
  · exact ⟨{23,39,53},by decide,by decide⟩
  · exact ⟨{1,23,39,53},by decide,by decide⟩
  · exact ⟨{1,5,19,39,53},by decide,by decide⟩
  · exact ⟨{3,23,39,53},by decide,by decide⟩
  · exact ⟨{1,3,23,39,53},by decide,by decide⟩
  · exact ⟨{5,23,39,53},by decide,by decide⟩
  · exact ⟨{1,5,23,39,53},by decide,by decide⟩

private def coinsK : List ℕ := [1, 3, 5, 13, 15, 19, 23, 39, 53, 57, 61, 65, 69, 95, 115, 159, 183, 195, 247, 265, 285, 299, 305, 345, 437, 689, 741, 793, 795, 897, 915, 1007, 1159, 1219, 1235, 1311, 1403, 1495, 2067, 2185, 2379, 3021, 3233, 3445, 3477, 3657, 3705, 3965, 4209, 4485, 5035, 5681, 5795, 6095, 6555, 7015, 9699, 10335, 11895, 13091, 15067, 15105, 15847, 16165, 17043, 17385, 18239, 18285, 21045, 23161, 26657, 28405, 39273, 42029, 45201, 47541, 48495, 54717, 61427, 65455, 69483, 74359, 75335, 79235, 79971, 85215, 91195, 115805, 126087, 133285, 184281, 196365, 210145, 223077, 226005, 237705, 273585, 301093, 307135, 346541, 347415, 371795, 399855, 630435, 798551, 903279, 921405, 966667, 1039623, 1115385, 1412821, 1505465, 1732705, 2395653, 2900001, 3992755, 4238463, 4516395, 4833335, 5198115, 7064105, 11978265, 14500005, 18366673, 21192315, 55100019, 91833365]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
private lemma certK : testChain 275500095 53 50 264465345 0 0 coinsK := by decide
private lemma smallB {A E : ℕ} (hE : 0 < E) (h6 : 6 ∣ E) (lo : E < 50)
    (he : 2*A*5+E = sig (A*5)) (ho : Odd A) (mult : 12 ∣ sig (A*5))
    (ne : sig (A*5) ≠ 2*(A*5)+30) : E=6 ∨ E=18 ∨ E=42 := by
  obtain ⟨v,hv⟩ := ho
  omega


set_option maxHeartbeats 1300000 in
private lemma boxK (p q : ℕ) (P : p.Prime) (Q : q.Prime)
    (hp : 63 ≤ p) (hq : p+2 ≤ q)
    (d e f g h a b : ℕ) (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h)
    (ha : 0 < a) (hb : 0 < b) :
    let n := 15*13^d*19^e*23^f*53^g*61^h*p^a*q^b
    n < 10^21 → n.Weird → (∀ z ∈ n.properDivisors, z.Deficient) → False := by
  intro n top hw defi
  let N := 5*13^d*19^e*23^f*53^g*61^h
  let D := 4*geomSum 13 d*geomSum 19 e*geomSum 23 f*geomSum 53 g*geomSum 61 h
  let m := p^a*q^b
  have em : n = 3*N*m := by unfold n N m; ring
  rw [em] at top hw defi
  have vl : 275500095 ≤ 3*N := Nat.mul_le_mul_left 3 (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 5 (Nat.le_self_pow hd.ne' 13))
      (Nat.le_self_pow he.ne' 19)) (Nat.le_self_pow hf.ne' 23)) (Nat.le_self_pow hg.ne' 53)) (Nat.le_self_pow hh.ne' 61))
  have pm : p ≤ q^b := (show p≤q by omega).trans (Nat.le_self_pow hb.ne' _)
  have ml : 63^2 ≤ m := by rw [sq]; exact Nat.mul_le_mul (hp.trans (Nat.le_self_pow ha.ne' _)) (hp.trans pm)
  have ah : a ≤ 6 := by
    by_contra! high
    have low : 63^8 ≤ m := by
      rw [show 63^8=63^7*63 by decide]
      exact Nat.mul_le_mul ((Nat.pow_le_pow_right (by decide) high).trans (Nat.pow_le_pow_left hp _)) (hp.trans pm)
    exact (by decide : (10:ℕ)^21 ≤ 275500095*63^8).not_gt (lt_of_le_of_lt (Nat.mul_le_mul vl low) top)
  have cop {x : ℕ} (X : x.Prime) (lo : 63 ≤ x) : (3*N).Coprime x := by
    have sm {i : ℕ} (l : 0 < i) (u : i < 63) : i.Coprime x :=
      (X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd l h; omega)).symm
    exact (sm (i:=3) (by decide) (by decide)).mul_left
      ((((((sm (i:=5) (by decide) (by decide)).mul_left ((sm (i:=13) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=19) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=23) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=53) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=61) (by decide) (by decide)).pow_left _))
  have sv : sig (3*N) = 6*D := by
    have base : sig 15 = 24 := by decide
    rw [show 3*N = 15*13^d*19^e*23^f*53^g*61^h by unfold N;ring]
    unfold D
    rw [sig_mul (show Nat.Coprime (15*13^d*19^e*23^f*53^g) (61^h) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15*13^d*19^e*23^f) (53^g) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15*13^d*19^e) (23^f) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15*13^d) (19^e) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15) (13^d) by apply Nat.Coprime.pow_right; exact (by decide)),
      base,
      sigSum (by norm_num : Nat.Prime 13),
      sigSum (by norm_num : Nat.Prime 19),
      sigSum (by norm_num : Nat.Prime 23),
      sigSum (by norm_num : Nat.Prime 53),
      sigSum (by norm_num : Nat.Prime 61)]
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
  have lim : 3*N*63^2 < 10^21 := lt_of_le_of_lt (Nat.mul_le_mul_left _ ml) top
  obtain ⟨ctrl,bar⟩ := cert lim dt
  have ab : N*(p^a*q^b) < D*(geomSum p a*geomSum q b) := by
    have huge : 2*(3*N*m) < sig (3*N*m) := by
      have up : 3*N*m < wt (3*N*m).properDivisors := hw.1
      unfold sig; rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
      unfold wt at up; clear * - up; omega
    rw [sys] at huge
    unfold m at huge
    nlinarith only [huge]
  have le := boundQ ctrl hp (by omega : p<q) ha hb dt df top ab 275500095 vl (by decide)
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
  let M := 13^(d-1)*19^(e-1)*23^(f-1)*53^(g-1)*61^(h-1)*m
  have en : 3*N*m = 275500095*M := by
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
      (bound_pwr (by norm_num : Nat.Prime 53) (by omega) _)) (bound_pwr (by norm_num : Nat.Prime 61) (by omega) _))
    (bound_prod (bound_pwr P (by omega) _) (bound_pwr Q le _))
  have dp : p ∣ M := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self _ ha.ne') _) _
  have cp {x : ℕ} (X : x.Prime) (lo : 5 < x) : x.Coprime 5 :=
    X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide : 0 < 5) h; omega)
  have co : (55100019*M).Coprime 5 := Nat.Coprime.mul_left (by decide)
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.pow_left _ (by decide)) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (((cp P (by omega)).pow_left _).mul_left ((cp Q (by omega)).pow_left _)))
  have rel : 275500095*M = 55100019*M*5 := by ring
  rw [rel] at ne mult
  refine concludeBand rel co (dvd_mul_of_dvd_left (by decide) _) bound small dp P.pos pw (by decide)
    coinsK certK start (by decide) initial (by decide) (by decide) ?_ hw defi
  intro E pos h6 lo hE
  have oddN : Odd (55100019*M) := (show Odd 55100019 by decide).mul
    (((((((show Odd 13 by decide).pow).mul (show Odd 19 by decide).pow).mul (show Odd 23 by decide).pow).mul
      (show Odd 53 by decide).pow).mul (show Odd 61 by decide).pow).mul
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
  closes [(3, 1, true), (5, 1, true), (13, 1, false), (19, 1, false), (23, 1, false), (53, 1, false), (61, 1, false)] 63 2 (10 ^ 21) := by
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
  have en : n = 15*13^e2*19^e3*23^e4*53^e5*61^e6*p^a*q^b := by simp [n]; ring
  rw [en] at top hw hd
  exact boxK p q P Q hp hq e2 e3 e4 e5 e6 a b he2 he3 he4 he5 he6 ha hb top hw hd

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H3 := caseK
